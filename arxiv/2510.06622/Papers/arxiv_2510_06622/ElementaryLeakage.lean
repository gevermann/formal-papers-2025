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
import Mathlib.Analysis.MeanInequalities

/-!
# $Y$-Elementary $\alpha$-Leakage, Arimoto Mutual Information, and Pointwise Maximal Leakage

This module formalizes Section II-C of Ding, Farokhi, Guo, Xu, and Zhang,
*"$\alpha$-leakage Interpretation of Rényi Capacity"* (`arXiv:2510.06622v1`), covering:

* Markov-chain $U - X - Y$ attribute carriers (`attrPriorPMF`, `attrPosteriorPMF`, `attrChannel`)
  and Bayes consistency identities.
* Arimoto conditional entropy `pmfArimotoCondEntropy` and Arimoto mutual information
  `pmfArimotoMutualInfo` (and order-$\infty$ `pmfArimotoMutualInfoTop`), together with Verdú's
  identity $I_\alpha^{\mathrm{A}}(P_U; V) = I_\alpha^{\mathrm{S}}(P_{U_\alpha}; V)$.
* $Y$-elementary $\alpha$-leakage `elemLeakage` and order-$\infty$ `elemLeakageTop`, including
  the variational cross-entropy representation (eq. (10), `eq:PML1`), all five segmented cases of
  eq. (11) (`eq:PML2`), and the closed-form power-sum formula.
* Sharp repair of eq. (9) (`eq:FmeanAlphaLeak`) expressing $I_\alpha^{\mathrm{A}}(P_U; V)$ as the
  $\tilde{f}$-mean of $\mathcal{L}_\alpha(U \to y)$ with exponent $(\alpha - 1)/\alpha$, paired
  with a counterexample refuting the literal printed sign $(1 - \alpha)/\alpha$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_06622

variable {X Y U : Type*}

/-! ### Section II-C: Markov-chain $U - X - Y$ attribute carriers and Bayes identities -/

/-- Prior distribution $P_U = P_X \circ P_{U|X}$ of a sensitive attribute $U$ generated from input
distribution `p : PMF X` via attribute kernel `K : DiscreteChannel X U`. -/
def attrPriorPMF (p : PMF X) (K : DiscreteChannel X U) : PMF U :=
  channelOutputPMF p K

/-- Definitional unfolding of `attrPriorPMF`. -/
theorem attrPriorPMF_def (p : PMF X) (K : DiscreteChannel X U) :
    attrPriorPMF p K = channelOutputPMF p K := by rfl

/-- Real probability mass of `attrPriorPMF p K` at `u : U`. -/
@[simp, grind =]
theorem toReal_attrPriorPMF_apply [Fintype X] (p : PMF X) (K : DiscreteChannel X U) (u : U) :
    (attrPriorPMF p K u).toReal = ∑ x : X, (p x).toReal * (K x u).toReal :=
  toReal_channelOutputPMF_apply p K u

/-- Posterior attribute distribution $P_{U|Y=y} = P_{X|Y=y} \circ P_{U|X}$ induced by the Markov
chain $U - X - Y$ given prior `p : PMF X`, channel `W : DiscreteChannel X Y`, attribute kernel
`K : DiscreteChannel X U`, and output `y : Y`. -/
def attrPosteriorPMF [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (K : DiscreteChannel X U)
    (y : Y) : PMF U :=
  channelOutputPMF (posteriorPMF p W y) K

/-- Definitional unfolding of `attrPosteriorPMF`. -/
theorem attrPosteriorPMF_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (K : DiscreteChannel X U) (y : Y) :
    attrPosteriorPMF p W K y = channelOutputPMF (posteriorPMF p W y) K := by rfl

/-- Real probability mass of `attrPosteriorPMF p W K y` at `u : U`. -/
@[simp, grind =]
theorem toReal_attrPosteriorPMF_apply [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (K : DiscreteChannel X U) (y : Y) (u : U) :
    (attrPosteriorPMF p W K y u).toReal =
      ∑ x : X, (posteriorPMF p W y x).toReal * (K x u).toReal :=
  toReal_channelOutputPMF_apply (posteriorPMF p W y) K u

/-- Effective attribute-to-output channel $P_{Y|U}(y|u) = \sum_x P_{X|U}(x|u) P_{Y|X}(y|x)$
induced by the Markov chain $U - X - Y$. -/
def attrChannel [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (K : DiscreteChannel X U) :
    DiscreteChannel U Y :=
  fun u ↦ channelOutputPMF (posteriorPMF p K u) W

/-- Definitional unfolding of `attrChannel`. -/
theorem attrChannel_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (K : DiscreteChannel X U) :
    attrChannel p W K = fun u ↦ channelOutputPMF (posteriorPMF p K u) W := by rfl

/-- Pointwise evaluation of `attrChannel p W K u`. -/
@[simp, grind =]
theorem attrChannel_apply [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (K : DiscreteChannel X U) (u : U) :
    attrChannel p W K u = channelOutputPMF (posteriorPMF p K u) W := by rfl

private lemma mul_posteriorPMF_apply_ennreal [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (x : X) (y : Y) :
    channelOutputPMF p W y * posteriorPMF p W y x = p x * W x y := by
  by_cases hy : channelOutputPMF p W y = 0
  · have hsum : ∑ x' : X, p x' * W x' y = 0 := by
      simpa [channelOutputPMF_apply_fintype] using hy
    have hterm : p x * W x y = 0 :=
      (Finset.sum_eq_zero_iff.1 hsum) x (Finset.mem_univ x)
    simp [hy, hterm]
  · rw [posteriorPMF_apply_of_ne_zero hy, div_eq_mul_inv, mul_comm (p x * W x y), ← mul_assoc,
      ENNReal.mul_inv_cancel hy (PMF.apply_ne_top _ y), one_mul]

/-- Output marginal consistency for the Markov chain $U - X - Y$:
$P_U \circ P_{Y|U} = P_X \circ P_{Y|X} = P_Y$. -/
theorem channelOutputPMF_attrChannel [Fintype X] [Finite U] (p : PMF X)
    (W : DiscreteChannel X Y) (K : DiscreteChannel X U) :
    channelOutputPMF (attrPriorPMF p K) (attrChannel p W K) = channelOutputPMF p W := by
  have : Fintype U := Fintype.ofFinite U
  ext y
  rw [channelOutputPMF_apply_fintype, channelOutputPMF_apply_fintype]
  calc
    ∑ u : U, attrPriorPMF p K u * attrChannel p W K u y
        = ∑ u : U, ∑ x : X,
            (channelOutputPMF p K u * posteriorPMF p K u x) * W x y := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [attrPriorPMF_def, attrChannel_apply,
            channelOutputPMF_apply_fintype (posteriorPMF p K u) W y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by rw [mul_assoc]
    _ = ∑ u : U, ∑ x : X, (p x * K x u) * W x y := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_posteriorPMF_apply_ennreal]
    _ = ∑ x : X, ∑ u : U, (p x * W x y) * K x u := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ∑ x : X, p x * W x y := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum]
          have hsum : ∑ u : U, K x u = 1 := by
            simpa [tsum_fintype] using (K x).tsum_coe
          rw [hsum, mul_one]

/-- Posterior consistency for the Markov chain $U - X - Y$: the Bayes posterior of
`attrPriorPMF p K` through `attrChannel p W K` equals `attrPosteriorPMF p W K y`. -/
theorem posteriorPMF_attrChannel [Fintype X] [Fintype U] (p : PMF X) (W : DiscreteChannel X Y)
    (K : DiscreteChannel X U) (y : Y) :
    posteriorPMF (attrPriorPMF p K) (attrChannel p W K) y = attrPosteriorPMF p W K y := by
  by_cases hy : channelOutputPMF p W y = 0
  · have hy' : channelOutputPMF (attrPriorPMF p K) (attrChannel p W K) y = 0 := by
      rw [channelOutputPMF_attrChannel, hy]
    rw [posteriorPMF_of_eq_zero hy', attrPosteriorPMF_def, posteriorPMF_of_eq_zero hy,
      attrPriorPMF_def]
  · have hy' : channelOutputPMF (attrPriorPMF p K) (attrChannel p W K) y ≠ 0 := by
      rw [channelOutputPMF_attrChannel]
      exact hy
    ext u
    rw [posteriorPMF_apply_of_ne_zero hy', channelOutputPMF_attrChannel, attrPosteriorPMF_def,
      channelOutputPMF_apply_fintype (posteriorPMF p W y) K u, attrPriorPMF_def, attrChannel_apply,
      channelOutputPMF_apply_fintype (posteriorPMF p K u) W y, Finset.mul_sum, ENNReal.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_posteriorPMF_apply_ennreal, posteriorPMF_apply_of_ne_zero hy]
    simp only [div_eq_mul_inv]
    ring

/-- The support of `attrPosteriorPMF p W K y` is always contained in
`(attrPriorPMF p K).support`. -/
theorem support_attrPosteriorPMF_subset [Fintype X] [Finite U] (p : PMF X)
    (W : DiscreteChannel X Y) (K : DiscreteChannel X U) (y : Y) :
    (attrPosteriorPMF p W K y).support ⊆ (attrPriorPMF p K).support := by
  have : Fintype U := Fintype.ofFinite U
  rw [← posteriorPMF_attrChannel]
  exact support_posteriorPMF_subset (attrPriorPMF p K) (attrChannel p W K) y

/-! ### Section II-C: Arimoto conditional entropy and Arimoto mutual information -/

/-- Arimoto conditional entropy $H_\alpha^{\mathrm{A}}(U \mid Y)$ of order $\alpha \in [0, \infty)$
for prior `pU : PMF U` and channel `V : DiscreteChannel U Y` (Section II-C, lines 279–290):
- $\max_{y \in \mathrm{supp}(P_Y)} H_0(P_{U|Y=y})$ at $\alpha = 0$,
- $\sum_y P_Y(y) H_1(P_{U|Y=y})$ at $\alpha = 1$,
- $\frac{\alpha}{1 - \alpha} \log \sum_y P_Y(y) (\sum_u P_{U|Y}^\alpha(u|y))^{1/\alpha}$ for
  $\alpha \ne 0, 1$. -/
def pmfArimotoCondEntropy [Fintype U] [Fintype Y] (α : ℝ) (pU : PMF U)
    (V : DiscreteChannel U Y) : ℝ :=
  if α = 0 then
    Finset.sup' (suppFinset (channelOutputPMF pU V)) (suppFinset_nonempty _)
      (fun y ↦ pmfRenyiEntropyReal 0 (posteriorPMF pU V y))
  else if α = 1 then
    ∑ y : Y, (channelOutputPMF pU V y).toReal * pmfRenyiEntropyReal 1 (posteriorPMF pU V y)
  else
    (α / (1 - α)) * Real.log (∑ y : Y, (channelOutputPMF pU V y).toReal *
      (escortPartition α (posteriorPMF pU V y)) ^ α⁻¹)

/-- Definitional unfolding of `pmfArimotoCondEntropy`. -/
theorem pmfArimotoCondEntropy_def [Fintype U] [Fintype Y] (α : ℝ) (pU : PMF U)
    (V : DiscreteChannel U Y) :
    pmfArimotoCondEntropy α pU V =
      if α = 0 then
        Finset.sup' (suppFinset (channelOutputPMF pU V)) (suppFinset_nonempty _)
          (fun y ↦ pmfRenyiEntropyReal 0 (posteriorPMF pU V y))
      else if α = 1 then
        ∑ y : Y, (channelOutputPMF pU V y).toReal * pmfRenyiEntropyReal 1 (posteriorPMF pU V y)
      else
        (α / (1 - α)) * Real.log (∑ y : Y, (channelOutputPMF pU V y).toReal *
          (escortPartition α (posteriorPMF pU V y)) ^ α⁻¹) := by rfl

/-- At $\alpha = 0$, $H_0^{\mathrm{A}}(U \mid Y) = \max_{y \in \mathrm{supp}(P_Y)}
H_0(P_{U|Y=y})$. -/
@[simp, grind =]
theorem pmfArimotoCondEntropy_zero [Fintype U] [Fintype Y] (pU : PMF U)
    (V : DiscreteChannel U Y) :
    pmfArimotoCondEntropy 0 pU V =
      Finset.sup' (suppFinset (channelOutputPMF pU V)) (suppFinset_nonempty _)
        (fun y ↦ pmfRenyiEntropyReal 0 (posteriorPMF pU V y)) := by
  simp [pmfArimotoCondEntropy_def]

/-- At $\alpha = 1$, $H_1^{\mathrm{A}}(U \mid Y) = \sum_y P_Y(y) H_1(P_{U|Y=y})$. -/
@[simp, grind =]
theorem pmfArimotoCondEntropy_one [Fintype U] [Fintype Y] (pU : PMF U)
    (V : DiscreteChannel U Y) :
    pmfArimotoCondEntropy 1 pU V =
      ∑ y : Y, (channelOutputPMF pU V y).toReal * pmfRenyiEntropyReal 1 (posteriorPMF pU V y) := by
  simp [pmfArimotoCondEntropy_def]

/-- For $\alpha \ne 0, 1$,
$H_\alpha^{\mathrm{A}}(U \mid Y) = \frac{\alpha}{1 - \alpha} \log \sum_y P_Y(y)
(\sum_u P_{U|Y}^\alpha(u|y))^{1/\alpha}$. -/
theorem pmfArimotoCondEntropy_of_ne [Fintype U] [Fintype Y] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (pU : PMF U) (V : DiscreteChannel U Y) :
    pmfArimotoCondEntropy α pU V =
      (α / (1 - α)) * Real.log (∑ y : Y, (channelOutputPMF pU V y).toReal *
        (escortPartition α (posteriorPMF pU V y)) ^ α⁻¹) := by
  simp [pmfArimotoCondEntropy_def, hα₀, hα₁]

/-- Arimoto mutual information $I_\alpha^{\mathrm{A}}(P_U; V) = H_\alpha(P_U) -
H_\alpha^{\mathrm{A}}(U \mid Y)$ of order $\alpha \in [0, \infty)$ (Section II-C, line 285). -/
def pmfArimotoMutualInfo [Fintype U] [Fintype Y] (α : ℝ) (pU : PMF U)
    (V : DiscreteChannel U Y) : ℝ :=
  pmfRenyiEntropyReal α pU - pmfArimotoCondEntropy α pU V

/-- Definitional unfolding of `pmfArimotoMutualInfo`. -/
theorem pmfArimotoMutualInfo_def [Fintype U] [Fintype Y] (α : ℝ) (pU : PMF U)
    (V : DiscreteChannel U Y) :
    pmfArimotoMutualInfo α pU V =
      pmfRenyiEntropyReal α pU - pmfArimotoCondEntropy α pU V := by rfl

/-- Order-$\infty$ Arimoto mutual information
$I_\infty^{\mathrm{A}}(P_U; V) = \log \frac{\sum_y P_Y(y) \max_u P_{U|Y}(u|y)}{\max_u P_U(u)}$. -/
def pmfArimotoMutualInfoTop [Fintype U] [Fintype Y] (pU : PMF U)
    (V : DiscreteChannel U Y) : ℝ :=
  Real.log ((∑ y : Y, (channelOutputPMF pU V y).toReal *
    Finset.sup' Finset.univ ⟨(suppFinset_nonempty (posteriorPMF pU V y)).choose, Finset.mem_univ _⟩
      (fun u : U ↦ (posteriorPMF pU V y u).toReal)) /
    Finset.sup' Finset.univ ⟨(suppFinset_nonempty pU).choose, Finset.mem_univ _⟩
      (fun u : U ↦ (pU u).toReal))

/-- Definitional unfolding of `pmfArimotoMutualInfoTop`. -/
theorem pmfArimotoMutualInfoTop_def [Fintype U] [Fintype Y] (pU : PMF U)
    (V : DiscreteChannel U Y) :
    pmfArimotoMutualInfoTop pU V =
      Real.log ((∑ y : Y, (channelOutputPMF pU V y).toReal *
        Finset.sup' Finset.univ
          ⟨(suppFinset_nonempty (posteriorPMF pU V y)).choose, Finset.mem_univ _⟩
          (fun u : U ↦ (posteriorPMF pU V y u).toReal)) /
        Finset.sup' Finset.univ ⟨(suppFinset_nonempty pU).choose, Finset.mem_univ _⟩
          (fun u : U ↦ (pU u).toReal)) := by rfl

/-! ### Section II-C: $Y$-elementary $\alpha$-leakage (Equations (10)–(12)) -/

/-- $Y$-elementary $\alpha$-leakage $\mathcal{L}_\alpha(U \to y) = H_\alpha(P_U) -
H_\alpha(P_{U|Y=y})$ of order $\alpha \in [0, \infty)$ (Section II-C, lines 294–308). -/
def elemLeakage [Fintype U] (α : ℝ) (pU pU_y : PMF U) : ℝ :=
  pmfRenyiEntropyReal α pU - pmfRenyiEntropyReal α pU_y

/-- Definitional unfolding of `elemLeakage`. -/
theorem elemLeakage_def [Fintype U] (α : ℝ) (pU pU_y : PMF U) :
    elemLeakage α pU pU_y = pmfRenyiEntropyReal α pU - pmfRenyiEntropyReal α pU_y := by rfl

/-- Self elementary $\alpha$-leakage vanishes. -/
@[simp]
theorem elemLeakage_self [Fintype U] (α : ℝ) (pU : PMF U) : elemLeakage α pU pU = 0 := by
  simp [elemLeakage_def]

/-- Order-$\infty$ $Y$-elementary leakage $\mathcal{L}_\infty(U \to y) = H_\infty(P_U) -
H_\infty(P_{U|Y=y})$ (Section II-C, lines 304 and 340–342). -/
def elemLeakageTop [Fintype U] (pU pU_y : PMF U) : ℝ :=
  pmfMinEntropyReal pU - pmfMinEntropyReal pU_y

/-- Definitional unfolding of `elemLeakageTop`. -/
theorem elemLeakageTop_def [Fintype U] (pU pU_y : PMF U) :
    elemLeakageTop pU pU_y = pmfMinEntropyReal pU - pmfMinEntropyReal pU_y := by rfl

/-- Self order-$\infty$ elementary leakage vanishes. -/
@[simp]
theorem elemLeakageTop_self [Fintype U] (pU : PMF U) : elemLeakageTop pU pU = 0 := by
  simp [elemLeakageTop_def]

private lemma sup_toReal_pos [Fintype U] (p : PMF U) :
    0 < Finset.sup' Finset.univ ⟨(suppFinset_nonempty p).choose, Finset.mem_univ _⟩
      (fun u : U ↦ (p u).toReal) :=
  (mem_suppFinset_iff.1 (suppFinset_nonempty p).choose_spec).trans_le
    (Finset.le_sup' (fun u : U ↦ (p u).toReal) (Finset.mem_univ _))

private lemma sInf_pmfRenyiCrossEntropy_eq [Fintype U] {α : ℝ} (hα : 0 ≤ α) (p : PMF U) :
    sInf {pmfRenyiCrossEntropy α p q | (q : PMF U) (_ : p.support ⊆ q.support)} =
      pmfRenyiEntropyReal α p := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · exact ⟨escortPMF α p, by simp [support_escortPMF], pmfRenyiCrossEntropy_escortPMF_self hα p⟩
  · rintro _ ⟨q, hsupp, rfl⟩
    exact pmfRenyiEntropyReal_le_pmfRenyiCrossEntropy hα hsupp

/-- **Equation (10) (`eq:PML1`, Section II-C, line 296)**: for all $\alpha \ge 0$,
$$\mathcal{L}_\alpha(U \to y) = \min_{P_{\hat{U}}} H_\alpha(P_U, P_{\hat{U}}) -
  \min_{P_{\hat{U}|Y=y}} H_\alpha(P_{U|Y=y}, P_{\hat{U}|Y=y}).$$ -/
theorem elemLeakage_eq_sInf_crossEntropy_sub [Fintype U] {α : ℝ} (hα : 0 ≤ α)
    (pU pU_y : PMF U) :
    elemLeakage α pU pU_y =
      sInf {pmfRenyiCrossEntropy α pU q | (q : PMF U) (_ : pU.support ⊆ q.support)} -
        sInf {pmfRenyiCrossEntropy α pU_y q | (q : PMF U) (_ : pU_y.support ⊆ q.support)} := by
  rw [elemLeakage_def, sInf_pmfRenyiCrossEntropy_eq hα pU, sInf_pmfRenyiCrossEntropy_eq hα pU_y]

/-- **Power-sum closed form (Section II-C, line 307)**: for $\alpha \ne 0$ and $\alpha \ne 1$,
$$\mathcal{L}_\alpha(U \to y) =
  \frac{1}{\alpha - 1} \log \frac{\sum_u P_{U|Y}^\alpha(u|y)}{\sum_u P_U^\alpha(u)}.$$ -/
theorem elemLeakage_of_ne [Fintype U] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (pU pU_y : PMF U) :
    elemLeakage α pU pU_y =
      (α - 1)⁻¹ * Real.log ((∑ u : U, (pU_y u).toReal ^ α) / (∑ u : U, (pU u).toReal ^ α)) := by
  rw [elemLeakage_def, pmfRenyiEntropyReal_of_ne hα₀ hα₁, pmfRenyiEntropyReal_of_ne hα₀ hα₁]
  have hZ : 0 < ∑ u : U, (pU u).toReal ^ α := by
    simpa [escortPartition_of_ne_zero hα₀] using escortPartition_pos α pU
  have hZy : 0 < ∑ u : U, (pU_y u).toReal ^ α := by
    simpa [escortPartition_of_ne_zero hα₀] using escortPartition_pos α pU_y
  rw [Real.log_div hZy.ne' hZ.ne']
  have hsub : 1 - α = -(α - 1) := by ring
  rw [hsub, inv_neg]
  ring

/-! #### Equation (11) (`eq:PML2`): all five segmented variational forms -/

/-- Closed form of `elemLeakage` at $\alpha = 0$:
$\mathcal{L}_0(U \to y) = \log (|\mathrm{supp}(P_U)| / |\mathrm{supp}(P_{U|Y=y})|)$. -/
theorem elemLeakage_zero_eq_log_card_div [Fintype U] (pU pU_y : PMF U) :
    elemLeakage 0 pU pU_y =
      Real.log (((suppFinset pU).card : ℝ) / ((suppFinset pU_y).card : ℝ)) := by
  have hcU : (0 : ℝ) < (suppFinset pU).card := Nat.cast_pos.2 (suppFinset_nonempty pU).card_pos
  have hcUy : (0 : ℝ) < (suppFinset pU_y).card :=
    Nat.cast_pos.2 (suppFinset_nonempty pU_y).card_pos
  rw [elemLeakage_def, pmfRenyiEntropyReal_zero, pmfRenyiEntropyReal_zero,
    Real.log_div hcU.ne' hcUy.ne']

private lemma isGreatest_inf_toReal [Fintype U] (p : PMF U) :
    IsGreatest
      {Finset.inf' (suppFinset p) (suppFinset_nonempty p) (fun u ↦ (q u).toReal) | q : PMF U}
      (((suppFinset p).card : ℝ)⁻¹) := by
  have hcard : (0 : ℝ) < (suppFinset p).card := Nat.cast_pos.2 (suppFinset_nonempty p).card_pos
  refine ⟨⟨escortPMF 0 p, ?_⟩, ?_⟩
  · apply le_antisymm
    · obtain ⟨u₀, hu₀⟩ := suppFinset_nonempty p
      refine (Finset.inf'_le (fun u ↦ (escortPMF 0 p u).toReal) hu₀).trans_eq ?_
      have hne : p u₀ ≠ 0 := mem_suppFinset_iff_ne_zero.1 hu₀
      simp [toReal_escortPMF_apply, escortWeight_def, hne, one_div]
    · refine Finset.le_inf' _ _ fun u hu ↦ ?_
      have hne : p u ≠ 0 := mem_suppFinset_iff_ne_zero.1 hu
      simp [toReal_escortPMF_apply, escortWeight_def, hne, one_div]
  · rintro _ ⟨q, rfl⟩
    set m := Finset.inf' (suppFinset p) (suppFinset_nonempty p) (fun u ↦ (q u).toReal)
    have hmul : m * (suppFinset p).card ≤ 1 := by
      calc
        m * (suppFinset p).card = ∑ _u ∈ suppFinset p, m := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ suppFinset p, (q u).toReal :=
          Finset.sum_le_sum fun u hu ↦ Finset.inf'_le (fun u ↦ (q u).toReal) hu
        _ ≤ ∑ u : U, (q u).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
        _ = 1 := sum_toReal_pmf q
    rw [← one_div]
    exact (le_div_iff₀ hcard).2 hmul

private lemma isLeast_sup_inv_toReal [Fintype U] (p : PMF U) :
    IsLeast
      {Finset.sup' (suppFinset p) (suppFinset_nonempty p) (fun u ↦ (q u).toReal⁻¹) |
        (q : PMF U) (_ : p.support ⊆ q.support)}
      ((suppFinset p).card : ℝ) := by
  have hcard : (0 : ℝ) < (suppFinset p).card := Nat.cast_pos.2 (suppFinset_nonempty p).card_pos
  refine ⟨⟨escortPMF 0 p, by simp [support_escortPMF], ?_⟩, ?_⟩
  · apply le_antisymm
    · refine Finset.sup'_le _ _ fun u hu ↦ ?_
      have hne : p u ≠ 0 := mem_suppFinset_iff_ne_zero.1 hu
      simp [toReal_escortPMF_apply, escortWeight_def, hne]
    · obtain ⟨u₀, hu₀⟩ := suppFinset_nonempty p
      refine le_trans ?_ (Finset.le_sup' (fun u ↦ (escortPMF 0 p u).toReal⁻¹) hu₀)
      have hne : p u₀ ≠ 0 := mem_suppFinset_iff_ne_zero.1 hu₀
      simp [toReal_escortPMF_apply, escortWeight_def, hne]
  · rintro _ ⟨q, hsupp, rfl⟩
    set M := Finset.sup' (suppFinset p) (suppFinset_nonempty p) (fun u ↦ (q u).toReal⁻¹)
    obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_mem_eq_inf' (suppFinset_nonempty p)
      (fun u ↦ (q u).toReal)
    have hq₀ : 0 < (q u₀).toReal :=
      ENNReal.toReal_pos (hsupp (mem_suppFinset_iff_ne_zero.1 hu₀)) (q.apply_ne_top u₀)
    have hmin_le : (q u₀).toReal ≤ ((suppFinset p).card : ℝ)⁻¹ := by
      rw [← hmin]
      exact (isGreatest_inf_toReal p).2 ⟨q, rfl⟩
    have hinv_le : ((suppFinset p).card : ℝ) ≤ (q u₀).toReal⁻¹ := by
      rw [← inv_inv ((suppFinset p).card : ℝ)]
      exact inv_anti₀ hq₀ hmin_le
    exact hinv_le.trans (Finset.le_sup' (fun u ↦ (q u).toReal⁻¹) hu₀)

/-- **Equation (11), case $\alpha = 0$ (`eq:PML2`, Section II-C, line 299)**:
$$\mathcal{L}_0(U \to y) =
  -\log \frac{\min_{P_{\hat{U}|Y=y}} \max_{u \in \mathrm{supp}(P_{U|Y=y})}
    P_{\hat{U}|Y}^{-1}(u|y)}{\min_{P_{\hat{U}}} \max_{u \in \mathrm{supp}(P_U)}
    P_{\hat{U}}^{-1}(u)}.$$ -/
theorem elemLeakage_zero_eq_neg_log_sInf_sup_inv_div [Fintype U] (pU pU_y : PMF U) :
    elemLeakage 0 pU pU_y =
      -Real.log (sInf {Finset.sup' (suppFinset pU_y) (suppFinset_nonempty pU_y)
          (fun u ↦ (q u).toReal⁻¹) | (q : PMF U) (_ : pU_y.support ⊆ q.support)} /
        sInf {Finset.sup' (suppFinset pU) (suppFinset_nonempty pU)
          (fun u ↦ (q u).toReal⁻¹) | (q : PMF U) (_ : pU.support ⊆ q.support)}) := by
  rw [(isLeast_sup_inv_toReal pU_y).csInf_eq, (isLeast_sup_inv_toReal pU).csInf_eq,
    elemLeakage_zero_eq_log_card_div, ← Real.log_inv, inv_div]

/-- **Equation (11), simplified $\alpha = 0$ form (Section II-C, line 312)**:
$$\mathcal{L}_0(U \to y) =
  \log \frac{\max_{P_{\hat{U}|Y=y}} \min_{u \in \mathrm{supp}(P_{U|Y=y})}
    P_{\hat{U}|Y}(u|y)}{\max_{P_{\hat{U}}} \min_{u \in \mathrm{supp}(P_U)} P_{\hat{U}}(u)}.$$ -/
theorem elemLeakage_zero_eq_log_sSup_inf_div [Fintype U] (pU pU_y : PMF U) :
    elemLeakage 0 pU pU_y =
      Real.log (sSup {Finset.inf' (suppFinset pU_y) (suppFinset_nonempty pU_y)
          (fun u ↦ (q u).toReal) | q : PMF U} /
        sSup {Finset.inf' (suppFinset pU) (suppFinset_nonempty pU)
          (fun u ↦ (q u).toReal) | q : PMF U}) := by
  rw [(isGreatest_inf_toReal pU_y).csSup_eq, (isGreatest_inf_toReal pU).csSup_eq,
    elemLeakage_zero_eq_log_card_div, inv_div_inv]

private lemma pmfExpect_rpow_escortPMF [Fintype U] {α : ℝ} (hα : 0 < α) (p : PMF U) :
    pmfExpect p (fun u ↦ (escortPMF α p u).toReal ^ ((α - 1) / α)) =
      (escortPartition α p) ^ α⁻¹ := by
  set Z := escortPartition α p
  have hZ : 0 < Z := escortPartition_pos α p
  rw [pmfExpect_def, ← sum_suppFinset_toReal_mul]
  calc
    ∑ u ∈ suppFinset p, (p u).toReal * (escortPMF α p u).toReal ^ ((α - 1) / α)
        = ∑ u ∈ suppFinset p, (p u).toReal ^ α / Z ^ ((α - 1) / α) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hp_pos : 0 < (p u).toReal := mem_suppFinset_iff.1 hu
          rw [toReal_escortPMF_apply, escortWeight_of_ne_zero hα.ne',
            Real.div_rpow (Real.rpow_nonneg hp_pos.le α) hZ.le,
            ← Real.rpow_mul hp_pos.le, mul_div_cancel₀ _ hα.ne', mul_div_assoc']
          congr 1
          nth_rw 1 [← Real.rpow_one (p u).toReal]
          rw [← Real.rpow_add hp_pos, add_sub_cancel]
    _ = Z / Z ^ ((α - 1) / α) := by
          rw [← Finset.sum_div, ← escortPartition_eq_sum_suppFinset]
    _ = Z ^ α⁻¹ := by
          nth_rw 1 [← Real.rpow_one Z]
          rw [← Real.rpow_sub hZ]
          congr 1
          field_simp [hα.ne']
          ring

private lemma isLeast_expect_rpow_of_lt_one [Fintype U] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (p : PMF U) :
    IsLeast
      {pmfExpect p (fun u ↦ (q u).toReal ^ ((α - 1) / α)) |
        (q : PMF U) (_ : p.support ⊆ q.support)}
      ((escortPartition α p) ^ α⁻¹) := by
  refine ⟨⟨escortPMF α p, by simp [support_escortPMF], pmfExpect_rpow_escortPMF hα₀ p⟩, ?_⟩
  rintro _ ⟨q, hsupp, rfl⟩
  have hle := pmfRenyiEntropyReal_le_pmfRenyiCrossEntropy hα₀.le hsupp
  rw [← pmfRenyiCrossEntropy_escortPMF_self hα₀.le p,
    pmfRenyiCrossEntropy_of_ne hα₀.ne' hα₁.ne,
    pmfRenyiCrossEntropy_of_ne hα₀.ne' hα₁.ne] at hle
  simp_rw [← pmfExpect_def] at hle
  have hcoef : 0 < α / (1 - α) := div_pos hα₀ (sub_pos.2 hα₁)
  have hlog : Real.log (pmfExpect p (fun u ↦ (escortPMF α p u).toReal ^ ((α - 1) / α))) ≤
      Real.log (pmfExpect p (fun u ↦ (q u).toReal ^ ((α - 1) / α))) :=
    le_of_mul_le_mul_left hle hcoef
  have hpos_lhs : 0 < pmfExpect p (fun u ↦ (escortPMF α p u).toReal ^ ((α - 1) / α)) := by
    rw [pmfExpect_rpow_escortPMF hα₀]
    exact Real.rpow_pos_of_pos (escortPartition_pos α p) α⁻¹
  have hpos_rhs : 0 < pmfExpect p (fun u ↦ (q u).toReal ^ ((α - 1) / α)) := by
    refine pmfExpect_pos p fun u hu ↦ Real.rpow_pos_of_pos ?_ _
    exact ENNReal.toReal_pos (hsupp (mem_suppFinset_iff_ne_zero.1 hu)) (q.apply_ne_top u)
  rw [← pmfExpect_rpow_escortPMF hα₀ p]
  exact (Real.log_le_log_iff hpos_lhs hpos_rhs).1 hlog

/-- **Equation (11), case $\alpha \in (0, 1)$ (`eq:PML2`, Section II-C, line 300)**:
$$\mathcal{L}_\alpha(U \to y) = \frac{\alpha}{\alpha - 1} \log
  \frac{\min_{P_{\hat{U}|Y=y}} \mathbb{E}_{P_{U|Y=y}}[P_{\hat{U}|Y}^{(\alpha-1)/\alpha}]}
    {\min_{P_{\hat{U}}} \mathbb{E}_{P_U}[P_{\hat{U}}^{(\alpha-1)/\alpha}]}.$$ -/
theorem elemLeakage_eq_fMean_sInf_div_of_lt_one [Fintype U] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (pU pU_y : PMF U) :
    elemLeakage α pU pU_y =
      (α / (α - 1)) * Real.log (
        sInf {pmfExpect pU_y (fun u ↦ (q u).toReal ^ ((α - 1) / α)) |
          (q : PMF U) (_ : pU_y.support ⊆ q.support)} /
        sInf {pmfExpect pU (fun u ↦ (q u).toReal ^ ((α - 1) / α)) |
          (q : PMF U) (_ : pU.support ⊆ q.support)}) := by
  rw [(isLeast_expect_rpow_of_lt_one hα₀ hα₁ pU_y).csInf_eq,
    (isLeast_expect_rpow_of_lt_one hα₀ hα₁ pU).csInf_eq,
    elemLeakage_of_ne hα₀.ne' hα₁.ne,
    ← escortPartition_of_ne_zero hα₀.ne' pU_y, ← escortPartition_of_ne_zero hα₀.ne' pU,
    ← Real.div_rpow (escortPartition_pos α pU_y).le (escortPartition_pos α pU).le,
    Real.log_rpow (div_pos (escortPartition_pos α pU_y) (escortPartition_pos α pU))]
  have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne
  field_simp [hα₀.ne', hsub]

private lemma isGreatest_prod_rpow [Fintype U] (p : PMF U) :
    IsGreatest
      {∏ u : U, (q u).toReal ^ (p u).toReal | q : PMF U}
      (Real.exp (-pmfRenyiEntropyReal 1 p)) := by
  refine ⟨⟨p, ?_⟩, ?_⟩
  · have hprod : ∏ u : U, (p u).toReal ^ (p u).toReal =
        ∏ u ∈ suppFinset p, Real.exp ((p u).toReal * Real.log (p u).toReal) := by
      rw [← Finset.prod_subset (Finset.subset_univ (suppFinset p))]
      · refine Finset.prod_congr rfl fun u hu ↦ ?_
        rw [Real.rpow_def_of_pos (mem_suppFinset_iff.1 hu), mul_comm]
      · intro u _ hu
        rw [mem_suppFinset_iff, not_lt] at hu
        have h0 : (p u).toReal = 0 := le_antisymm hu ENNReal.toReal_nonneg
        simp [h0]
    rw [hprod, ← Real.exp_sum, pmfRenyiEntropyReal_one, pmfShannonEntropyReal_def,
      ← Finset.sum_neg_distrib]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (suppFinset p))]
    · refine Finset.sum_congr rfl fun u _ ↦ by rw [Real.negMulLog]; ring
    · intro u _ hu
      rw [mem_suppFinset_iff, not_lt] at hu
      have h0 : (p u).toReal = 0 := le_antisymm hu ENNReal.toReal_nonneg
      simp [h0, Real.negMulLog]
  · rintro _ ⟨q, rfl⟩
    by_cases hsupp : p.support ⊆ q.support
    · have hprod : ∏ u : U, (q u).toReal ^ (p u).toReal =
          Real.exp (-pmfRenyiCrossEntropy 1 p q) := by
        rw [pmfRenyiCrossEntropy_one, neg_neg, ← sum_suppFinset_toReal_mul, Real.exp_sum]
        rw [← Finset.prod_subset (Finset.subset_univ (suppFinset p))]
        · refine Finset.prod_congr rfl fun u hu ↦ ?_
          have hq_pos : 0 < (q u).toReal :=
            ENNReal.toReal_pos (hsupp (mem_suppFinset_iff_ne_zero.1 hu)) (q.apply_ne_top u)
          rw [Real.rpow_def_of_pos hq_pos, mul_comm]
        · intro u _ hu
          rw [mem_suppFinset_iff, not_lt] at hu
          have h0 : (p u).toReal = 0 := le_antisymm hu ENNReal.toReal_nonneg
          simp [h0]
      rw [hprod]
      exact Real.exp_le_exp.2
        (neg_le_neg (pmfRenyiEntropyReal_le_pmfRenyiCrossEntropy zero_le_one hsupp))
    · rw [Set.not_subset] at hsupp
      obtain ⟨u₀, hpu₀, hqu₀⟩ := hsupp
      rw [PMF.mem_support_iff, not_not] at hqu₀
      have hp₀ : (p u₀).toReal ≠ 0 := (ENNReal.toReal_pos hpu₀ (p.apply_ne_top u₀)).ne'
      have hzero : ∏ u : U, (q u).toReal ^ (p u).toReal = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
        simp [hqu₀, Real.zero_rpow hp₀]
      rw [hzero]
      exact (Real.exp_pos _).le

/-- **Equation (11), case $\alpha = 1$ (`eq:PML2`, Section II-C, line 301)**:
$$\mathcal{L}_1(U \to y) =
  \log \frac{\max_{P_{\hat{U}|Y=y}} \prod_u P_{\hat{U}|Y}(u|y)^{P_{U|Y}(u|y)}}
    {\max_{P_{\hat{U}}} \prod_u P_{\hat{U}}(u)^{P_U(u)}}.$$ -/
theorem elemLeakage_one_eq_log_sSup_prod_div [Fintype U] (pU pU_y : PMF U) :
    elemLeakage 1 pU pU_y =
      Real.log (sSup {∏ u : U, (q u).toReal ^ (pU_y u).toReal | q : PMF U} /
        sSup {∏ u : U, (q u).toReal ^ (pU u).toReal | q : PMF U}) := by
  rw [(isGreatest_prod_rpow pU_y).csSup_eq, (isGreatest_prod_rpow pU).csSup_eq,
    ← Real.exp_sub, Real.log_exp, elemLeakage_def]
  ring

/-- **Equation (11), simplified $\alpha = 1$ form (Section II-C, line 312)**:
$$\mathcal{L}_1(U \to y) =
  \max_{P_{\hat{U}|Y=y}} \mathbb{E}_{P_{U|Y=y}}[\log P_{\hat{U}|Y}(\cdot|y)] -
  \max_{P_{\hat{U}}} \mathbb{E}_{P_U}[\log P_{\hat{U}}(\cdot)].$$ -/
theorem elemLeakage_one_eq_sSup_expect_log_sub [Fintype U] (pU pU_y : PMF U) :
    elemLeakage 1 pU pU_y =
      sSup {pmfExpect pU_y (fun u ↦ Real.log (q u).toReal) |
        (q : PMF U) (_ : pU_y.support ⊆ q.support)} -
      sSup {pmfExpect pU (fun u ↦ Real.log (q u).toReal) |
        (q : PMF U) (_ : pU.support ⊆ q.support)} := by
  have hmax : ∀ p : PMF U,
      sSup {pmfExpect p (fun u ↦ Real.log (q u).toReal) |
        (q : PMF U) (_ : p.support ⊆ q.support)} = -pmfRenyiEntropyReal 1 p := fun p ↦ by
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · refine ⟨p, Subset.rfl, ?_⟩
      have h := pmfRenyiCrossEntropy_escortPMF_self zero_le_one p
      rw [escortPMF_one, pmfRenyiCrossEntropy_one] at h
      rw [pmfExpect_def]
      linarith
    · rintro _ ⟨q, hsupp, rfl⟩
      have h := pmfRenyiEntropyReal_le_pmfRenyiCrossEntropy zero_le_one hsupp
      rw [pmfRenyiCrossEntropy_one, ← pmfExpect_def] at h
      linarith
  rw [hmax pU_y, hmax pU, elemLeakage_def]
  ring

private lemma isGreatest_expect_rpow_of_one_lt [Fintype U] {α : ℝ} (hα₁ : 1 < α) (p : PMF U) :
    IsGreatest
      {pmfExpect p (fun u ↦ (q u).toReal ^ ((α - 1) / α)) | q : PMF U}
      ((escortPartition α p) ^ α⁻¹) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα₁
  refine ⟨⟨escortPMF α p, pmfExpect_rpow_escortPMF hα₀ p⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  rw [pmfExpect_def]
  have hconj : α.HolderConjugate (α / (α - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hα₁, ?_⟩
    have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne'
    field_simp [hα₀.ne', hsub]
    ring
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun u : U ↦ (p u).toReal) (fun u : U ↦ (q u).toReal ^ ((α - 1) / α)) hconj
  simp only [abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at hholder
  have hq_sum : ∑ u : U, ((q u).toReal ^ ((α - 1) / α)) ^ (α / (α - 1)) = 1 := by
    calc
      ∑ u : U, ((q u).toReal ^ ((α - 1) / α)) ^ (α / (α - 1))
          = ∑ u : U, (q u).toReal := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Real.rpow_mul ENNReal.toReal_nonneg]
            have hmul : (α - 1) / α * (α / (α - 1)) = 1 := by
              have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne'
              field_simp [hα₀.ne', hsub]
            rw [hmul, Real.rpow_one]
      _ = 1 := sum_toReal_pmf q
  rw [hq_sum, Real.one_rpow, mul_one, one_div, ← escortPartition_of_ne_zero hα₀.ne'] at hholder
  exact hholder

/-- **Equation (11), case $\alpha \in (1, \infty)$ (`eq:PML2`, Section II-C, line 303)**:
$$\mathcal{L}_\alpha(U \to y) = \frac{\alpha}{\alpha - 1} \log
  \frac{\max_{P_{\hat{U}|Y=y}} \mathbb{E}_{P_{U|Y=y}}[P_{\hat{U}|Y}^{(\alpha-1)/\alpha}]}
    {\max_{P_{\hat{U}}} \mathbb{E}_{P_U}[P_{\hat{U}}^{(\alpha-1)/\alpha}]}.$$ -/
theorem elemLeakage_eq_fMean_sSup_div_of_one_lt [Fintype U] {α : ℝ} (hα₁ : 1 < α)
    (pU pU_y : PMF U) :
    elemLeakage α pU pU_y =
      (α / (α - 1)) * Real.log (
        sSup {pmfExpect pU_y (fun u ↦ (q u).toReal ^ ((α - 1) / α)) | q : PMF U} /
        sSup {pmfExpect pU (fun u ↦ (q u).toReal ^ ((α - 1) / α)) | q : PMF U}) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα₁
  rw [(isGreatest_expect_rpow_of_one_lt hα₁ pU_y).csSup_eq,
    (isGreatest_expect_rpow_of_one_lt hα₁ pU).csSup_eq,
    elemLeakage_of_ne hα₀.ne' hα₁.ne',
    ← escortPartition_of_ne_zero hα₀.ne' pU_y, ← escortPartition_of_ne_zero hα₀.ne' pU,
    ← Real.div_rpow (escortPartition_pos α pU_y).le (escortPartition_pos α pU).le,
    Real.log_rpow (div_pos (escortPartition_pos α pU_y) (escortPartition_pos α pU))]
  have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne'
  field_simp [hα₀.ne', hsub]

/-- **Equation (11), case $\alpha = \infty$ closed form (Section II-C, lines 304 and 340–342)**:
$$\mathcal{L}_\infty(U \to y) = \log \frac{\max_u P_{U|Y}(u|y)}{\max_u P_U(u)}.$$ -/
theorem elemLeakageTop_eq_log_sup_div [Fintype U] (pU pU_y : PMF U) :
    elemLeakageTop pU pU_y =
      Real.log (
        Finset.sup' Finset.univ ⟨(suppFinset_nonempty pU_y).choose, Finset.mem_univ _⟩
          (fun u : U ↦ (pU_y u).toReal) /
        Finset.sup' Finset.univ ⟨(suppFinset_nonempty pU).choose, Finset.mem_univ _⟩
          (fun u : U ↦ (pU u).toReal)) := by
  rw [elemLeakageTop_def, pmfMinEntropyReal_def, pmfMinEntropyReal_def,
    Real.log_div (sup_toReal_pos pU_y).ne' (sup_toReal_pos pU).ne']
  ring

private lemma isGreatest_expect_toReal [Fintype U] (p : PMF U) :
    IsGreatest
      {pmfExpect p (fun u ↦ (q u).toReal) | q : PMF U}
      (Finset.sup' Finset.univ ⟨(suppFinset_nonempty p).choose, Finset.mem_univ _⟩
        (fun u : U ↦ (p u).toReal)) := by
  classical
  have hne : (Finset.univ : Finset U).Nonempty :=
    ⟨(suppFinset_nonempty p).choose, Finset.mem_univ _⟩
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' hne (fun u : U ↦ (p u).toReal)
  refine ⟨⟨PMF.pure u₀, ?_⟩, ?_⟩
  · rw [pmfExpect_def, hu₀]
    rw [Finset.sum_eq_single u₀]
    · simp
    · intro u _ hne_u
      simp [PMF.pure_apply, hne_u]
    · intro hnot
      exact absurd (Finset.mem_univ u₀) hnot
  · rintro _ ⟨q, rfl⟩
    rw [pmfExpect_def]
    exact sum_toReal_mul_le_sup_toReal p q

/-- **Equation (11), case $\alpha = \infty$ variational form (`eq:PML2`, Section II-C, lines 304
and 340–342)**:
$$\mathcal{L}_\infty(U \to y) =
  \log \frac{\max_{P_{\hat{U}|Y=y}} \mathbb{E}_{P_{U|Y=y}}[P_{\hat{U}|Y}(\cdot|y)]}
    {\max_{P_{\hat{U}}} \mathbb{E}_{P_U}[P_{\hat{U}}(\cdot)]}.$$ -/
theorem elemLeakageTop_eq_log_sSup_expect_div [Fintype U] (pU pU_y : PMF U) :
    elemLeakageTop pU pU_y =
      Real.log (
        sSup {pmfExpect pU_y (fun u ↦ (q u).toReal) | q : PMF U} /
        sSup {pmfExpect pU (fun u ↦ (q u).toReal) | q : PMF U}) := by
  rw [(isGreatest_expect_toReal pU_y).csSup_eq, (isGreatest_expect_toReal pU).csSup_eq,
    elemLeakageTop_eq_log_sup_div]

/-! ### Section II-C: Equation (9) sharp repair, Verdú identity, and literal-sign counterexample -/

/-- **Equation (9) sharp repair (`eq:FmeanAlphaLeak`, Section II-C, lines 281–291)**:
for all $\alpha > 0$ with $\alpha \ne 1$, Arimoto mutual information is the $\tilde{f}$-mean of
$Y$-elementary $\alpha$-leakage with $\tilde{f}(t) = \exp(\frac{\alpha - 1}{\alpha} t)$:
$$I_\alpha^{\mathrm{A}}(P_U; V) =
  \frac{\alpha}{\alpha - 1} \log \mathbb{E}_{P_Y}\left[\exp\left(\frac{\alpha - 1}{\alpha}
    \mathcal{L}_\alpha(U \to y)\right)\right].$$ -/
theorem pmfArimotoMutualInfo_eq_fMean_elemLeakage [Fintype U] [Fintype Y] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (pU : PMF U) (V : DiscreteChannel U Y) :
    pmfArimotoMutualInfo α pU V =
      (α / (α - 1)) * Real.log (pmfExpect (channelOutputPMF pU V)
        (fun y ↦ Real.exp (((α - 1) / α) * elemLeakage α pU (posteriorPMF pU V y)))) := by
  set Z := escortPartition α pU
  have hZ : 0 < Z := escortPartition_pos α pU
  have hZ_rpow : 0 < Z ^ α⁻¹ := Real.rpow_pos_of_pos hZ α⁻¹
  set S := ∑ y : Y, (channelOutputPMF pU V y).toReal *
    (escortPartition α (posteriorPMF pU V y)) ^ α⁻¹
  have hS : 0 < S := by
    have h := pmfExpect_pos (channelOutputPMF pU V) (f := fun y ↦
      (escortPartition α (posteriorPMF pU V y)) ^ α⁻¹) fun y _ ↦
        Real.rpow_pos_of_pos (escortPartition_pos α _) α⁻¹
    simpa [pmfExpect_def, S] using h
  have hexpect :
      pmfExpect (channelOutputPMF pU V)
        (fun y ↦ Real.exp (((α - 1) / α) * elemLeakage α pU (posteriorPMF pU V y))) =
      S / Z ^ α⁻¹ := by
    rw [pmfExpect_def]
    dsimp only [S]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [elemLeakage_of_ne hα₀.ne' hα₁, ← escortPartition_of_ne_zero hα₀.ne' pU,
      ← escortPartition_of_ne_zero hα₀.ne' (posteriorPMF pU V y)]
    have hZy : 0 < escortPartition α (posteriorPMF pU V y) := escortPartition_pos α _
    have harg : ((α - 1) / α) * ((α - 1)⁻¹ *
        Real.log (escortPartition α (posteriorPMF pU V y) / Z)) =
        Real.log (escortPartition α (posteriorPMF pU V y) / Z) * α⁻¹ := by
      have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα₁
      field_simp [hα₀.ne', hsub]
    rw [harg, ← Real.rpow_def_of_pos (div_pos hZy hZ), Real.div_rpow hZy.le hZ.le, mul_div_assoc]
  rw [hexpect, Real.log_div hS.ne' hZ_rpow.ne', Real.log_rpow hZ, pmfArimotoMutualInfo_def,
    pmfRenyiEntropyReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hα₁),
    pmfArimotoCondEntropy_of_ne hα₀.ne' hα₁]
  have hsub1 : α - 1 ≠ 0 := sub_ne_zero.2 hα₁
  have hsub2 : 1 - α ≠ 0 := sub_ne_zero.2 hα₁.symm
  dsimp only [S, Z]
  field_simp [hα₀.ne', hsub1, hsub2]
  ring

/-- **Equation (9) at order $\alpha = 1$**:
$I_1^{\mathrm{A}}(P_U; V) = \mathbb{E}_{P_Y}[\mathcal{L}_1(U \to y)]$. -/
theorem pmfArimotoMutualInfo_one_eq_expect_elemLeakage [Fintype U] [Fintype Y]
    (pU : PMF U) (V : DiscreteChannel U Y) :
    pmfArimotoMutualInfo 1 pU V =
      pmfExpect (channelOutputPMF pU V) (fun y ↦ elemLeakage 1 pU (posteriorPMF pU V y)) := by
  rw [pmfArimotoMutualInfo_def, pmfArimotoCondEntropy_one, pmfExpect_def]
  simp_rw [elemLeakage_def, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul]

/-- **Equation (9) at order $\alpha = 0$**:
$I_0^{\mathrm{A}}(P_U; V) = \min_{y \in \mathrm{supp}(P_Y)} \mathcal{L}_0(U \to y)$. -/
theorem pmfArimotoMutualInfo_zero_eq_inf_elemLeakage [Fintype U] [Fintype Y]
    (pU : PMF U) (V : DiscreteChannel U Y) :
    pmfArimotoMutualInfo 0 pU V =
      Finset.inf' (suppFinset (channelOutputPMF pU V)) (suppFinset_nonempty _)
        (fun y ↦ elemLeakage 0 pU (posteriorPMF pU V y)) := by
  rw [pmfArimotoMutualInfo_def, pmfArimotoCondEntropy_zero]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun y hy ↦ ?_
    rw [elemLeakage_def]
    exact sub_le_sub_left
      (Finset.le_sup' (fun y ↦ pmfRenyiEntropyReal 0 (posteriorPMF pU V y)) hy) _
  · obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_mem_eq_sup'
      (suppFinset_nonempty (channelOutputPMF pU V))
      (fun y ↦ pmfRenyiEntropyReal 0 (posteriorPMF pU V y))
    rw [hmax]
    exact Finset.inf'_le (fun y ↦ elemLeakage 0 pU (posteriorPMF pU V y)) hy₀

/-- **Equation (9) at order $\alpha = \infty$**:
$I_\infty^{\mathrm{A}}(P_U; V) = \log \mathbb{E}_{P_Y}[\exp(\mathcal{L}_\infty(U \to y))]$. -/
theorem pmfArimotoMutualInfoTop_eq_log_expect_exp [Fintype U] [Fintype Y]
    (pU : PMF U) (V : DiscreteChannel U Y) :
    pmfArimotoMutualInfoTop pU V =
      Real.log (pmfExpect (channelOutputPMF pU V)
        (fun y ↦ Real.exp (elemLeakageTop pU (posteriorPMF pU V y)))) := by
  rw [pmfArimotoMutualInfoTop_def, pmfExpect_def, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [elemLeakageTop_eq_log_sup_div,
    Real.exp_log (div_pos (sup_toReal_pos (posteriorPMF pU V y)) (sup_toReal_pos pU)),
    mul_div_assoc']

/-- **Verdú's identity (Section II-C, Remark 2, line 355)**: for all $\alpha > 0$ with
$\alpha \ne 1$, Arimoto mutual information equals Sibson mutual information at the $\alpha$-escort
input distribution:
$$I_\alpha^{\mathrm{A}}(P_U; V) = I_\alpha^{\mathrm{S}}(P_{U_\alpha}; V).$$ -/
theorem pmfArimotoMutualInfo_eq_pmfSibsonMutualInfo_escortPMF [Fintype U] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (pU : PMF U) (V : DiscreteChannel U Y) :
    pmfArimotoMutualInfo α pU V = pmfSibsonMutualInfo α (escortPMF α pU) V := by
  set Z := escortPartition α pU
  have hZ : 0 < Z := escortPartition_pos α pU
  have hZ_rpow : 0 < Z ^ α⁻¹ := Real.rpow_pos_of_pos hZ α⁻¹
  rw [pmfArimotoMutualInfo_def, pmfRenyiEntropyReal_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hα₁), pmfArimotoCondEntropy_of_ne hα₀.ne' hα₁,
    pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁, pmfSibsonPartition_def]
  set S := ∑ y : Y, (channelOutputPMF pU V y).toReal *
    (escortPartition α (posteriorPMF pU V y)) ^ α⁻¹
  have hS : 0 < S := by
    have h := pmfExpect_pos (channelOutputPMF pU V) (f := fun y ↦
      (escortPartition α (posteriorPMF pU V y)) ^ α⁻¹) fun y _ ↦
        Real.rpow_pos_of_pos (escortPartition_pos α _) α⁻¹
    simpa [pmfExpect_def, S] using h
  have hpart : (∑ y : Y, (∑ u : U, (escortPMF α pU u).toReal * (V u y).toReal ^ α) ^ α⁻¹) =
      S / Z ^ α⁻¹ := by
    rw [div_eq_mul_inv]
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hinner : ∑ u : U, (escortPMF α pU u).toReal * (V u y).toReal ^ α =
        (∑ u : U, ((pU u).toReal * (V u y).toReal) ^ α) / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [toReal_escortPMF_apply, escortWeight_of_ne_zero hα₀.ne',
        Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg, div_mul_eq_mul_div]
    rw [hinner, Real.div_rpow (Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) α) hZ.le, div_eq_mul_inv]
    congr 1
    by_cases hy : channelOutputPMF pU V y = 0
    · have hsum0 : ∑ u : U, pU u * V u y = 0 := by
        simpa [channelOutputPMF_apply_fintype] using hy
      have hterm0 : ∑ u : U, ((pU u).toReal * (V u y).toReal) ^ α = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have h0 : pU u * V u y = 0 := (Finset.sum_eq_zero_iff.1 hsum0) u (Finset.mem_univ u)
        have htr0 : (pU u).toReal * (V u y).toReal = 0 := by
          rw [← ENNReal.toReal_mul, h0, ENNReal.toReal_zero]
        simp [htr0, Real.zero_rpow hα₀.ne']
      simp [hy, hterm0, Real.zero_rpow (inv_ne_zero hα₀.ne')]
    · have hy_pos : 0 < (channelOutputPMF pU V y).toReal :=
        ENNReal.toReal_pos hy (PMF.apply_ne_top _ y)
      rw [escortPartition_of_ne_zero hα₀.ne']
      have hsum_eq : ∑ u : U, ((pU u).toReal * (V u y).toReal) ^ α =
          (channelOutputPMF pU V y).toReal ^ α *
            ∑ u : U, (posteriorPMF pU V y u).toReal ^ α := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Real.mul_rpow hy_pos.le ENNReal.toReal_nonneg, mul_toReal_posteriorPMF_apply]
      rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg hy_pos.le α)
        (Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α),
        ← Real.rpow_mul hy_pos.le, mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
  rw [hpart, Real.log_div hS.ne' hZ_rpow.ne', Real.log_rpow hZ]
  have hsub1 : α - 1 ≠ 0 := sub_ne_zero.2 hα₁
  have hsub2 : 1 - α ≠ 0 := sub_ne_zero.2 hα₁.symm
  dsimp only [S, Z]
  field_simp [hα₀.ne', hsub1, hsub2]
  ring

private def becUniform : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fin.sum_univ_two, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

private def becChannel : DiscreteChannel (Fin 2) (Fin 3)
  | 0 => PMF.ofFintype ![((2 : ℝ≥0∞)⁻¹), 0, ((2 : ℝ≥0∞)⁻¹)] (by
      rw [Fin.sum_univ_three]
      simp [← two_mul, ENNReal.mul_inv_cancel])
  | 1 => PMF.ofFintype ![0, ((2 : ℝ≥0∞)⁻¹), ((2 : ℝ≥0∞)⁻¹)] (by
      rw [Fin.sum_univ_three]
      simp [← two_mul, ENNReal.mul_inv_cancel])

/-- **Disproof of the literal printed sign in Equation (9)** (`eq:FmeanAlphaLeak`, Section II-C,
lines 283–285): for the binary erasure channel with uniform input on `Fin 2` and erasure
probability `1/2` at order $\alpha = 2$, the literal printed formula with factor
$(1 - \alpha)/\alpha$ is strictly smaller than $I_2^{\mathrm{A}}(P_U; V)$. -/
theorem not_eq_FmeanAlphaLeak_literal_sign :
    ∃ (pU : PMF (Fin 2)) (V : DiscreteChannel (Fin 2) (Fin 3)),
      (2 / (1 - 2 : ℝ)) * Real.log (pmfExpect (channelOutputPMF pU V)
        (fun y ↦ Real.exp (((1 - 2 : ℝ) / 2) * elemLeakage 2 pU (posteriorPMF pU V y)))) <
        pmfArimotoMutualInfo 2 pU V := by
  refine ⟨becUniform, becChannel, ?_⟩
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h4inv : ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl h2ne) (Or.inl h2top)]
    norm_num
  have hpy0 : channelOutputPMF becUniform becChannel 0 = (4 : ℝ≥0∞)⁻¹ := by
    rw [channelOutputPMF_apply_fintype, Fin.sum_univ_two]
    simp [becUniform, becChannel, h4inv]
  have hpy1 : channelOutputPMF becUniform becChannel 1 = (4 : ℝ≥0∞)⁻¹ := by
    rw [channelOutputPMF_apply_fintype, Fin.sum_univ_two]
    simp [becUniform, becChannel, h4inv]
  have hpy2 : channelOutputPMF becUniform becChannel 2 = (2 : ℝ≥0∞)⁻¹ := by
    rw [channelOutputPMF_apply_fintype, Fin.sum_univ_two]
    simp only [becUniform, becChannel, PMF.ofFintype_apply, Fin.isValue, Matrix.cons_val_two,
      Matrix.vecTail, Matrix.vecHead, Function.comp_apply, Fin.succ_zero_eq_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h4inv, ← two_mul]
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl h2ne) (Or.inl h2top), ← mul_assoc,
      ENNReal.mul_inv_cancel h2ne h2top, one_mul]
  have hpy0_ne : channelOutputPMF becUniform becChannel 0 ≠ 0 := by rw [hpy0]; norm_num
  have hpy1_ne : channelOutputPMF becUniform becChannel 1 ≠ 0 := by rw [hpy1]; norm_num
  have hpy2_ne : channelOutputPMF becUniform becChannel 2 ≠ 0 := by rw [hpy2]; norm_num
  have hZp : ∑ u : Fin 2, (becUniform u).toReal ^ (2 : ℝ) = 1 / 2 := by
    rw [Fin.sum_univ_two]
    simp [becUniform]
    norm_num
  have hZ0 : ∑ u : Fin 2, (posteriorPMF becUniform becChannel 0 u).toReal ^ (2 : ℝ) = 1 := by
    rw [Fin.sum_univ_two, toReal_posteriorPMF_apply_of_ne_zero hpy0_ne,
      toReal_posteriorPMF_apply_of_ne_zero hpy0_ne, hpy0]
    simp [becUniform, becChannel]
    norm_num
  have hZ1 : ∑ u : Fin 2, (posteriorPMF becUniform becChannel 1 u).toReal ^ (2 : ℝ) = 1 := by
    rw [Fin.sum_univ_two, toReal_posteriorPMF_apply_of_ne_zero hpy1_ne,
      toReal_posteriorPMF_apply_of_ne_zero hpy1_ne, hpy1]
    simp [becUniform, becChannel]
    norm_num
  have hZ2 : ∑ u : Fin 2, (posteriorPMF becUniform becChannel 2 u).toReal ^ (2 : ℝ) = 1 / 2 := by
    rw [Fin.sum_univ_two, toReal_posteriorPMF_apply_of_ne_zero hpy2_ne,
      toReal_posteriorPMF_apply_of_ne_zero hpy2_ne, hpy2]
    simp [becUniform, becChannel]
    norm_num
  have hL0 : elemLeakage 2 becUniform (posteriorPMF becUniform becChannel 0) = Real.log 2 := by
    rw [elemLeakage_of_ne (by norm_num) (by norm_num), hZ0, hZp]
    norm_num
  have hL1 : elemLeakage 2 becUniform (posteriorPMF becUniform becChannel 1) = Real.log 2 := by
    rw [elemLeakage_of_ne (by norm_num) (by norm_num), hZ1, hZp]
    norm_num
  have hL2 : elemLeakage 2 becUniform (posteriorPMF becUniform becChannel 2) = 0 := by
    rw [elemLeakage_of_ne (by norm_num) (by norm_num), hZ2, hZp]
    norm_num
  set s := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hexp_pos : Real.exp ((2 - 1 : ℝ) / 2 * Real.log 2) = s := by
    rw [show (2 - 1 : ℝ) / 2 * Real.log 2 = Real.log 2 * (1 / 2) by ring,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow]
  have hexp_neg : Real.exp ((1 - 2 : ℝ) / 2 * Real.log 2) = s⁻¹ := by
    rw [show (1 - 2 : ℝ) / 2 * Real.log 2 = -((2 - 1 : ℝ) / 2 * Real.log 2) by ring,
      Real.exp_neg, hexp_pos]
  rw [pmfArimotoMutualInfo_eq_fMean_elemLeakage (by norm_num) (by norm_num),
    pmfExpect_def, pmfExpect_def, Fin.sum_univ_three, Fin.sum_univ_three,
    hpy0, hpy1, hpy2, hL0, hL1, hL2]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, mul_zero, Real.exp_zero, mul_one,
    hexp_pos, hexp_neg]
  have hlhs_val : (4 : ℝ)⁻¹ * s⁻¹ + (4 : ℝ)⁻¹ * s⁻¹ + (2 : ℝ)⁻¹ = (s + 1) / (2 * s) := by
    field_simp [hs_pos.ne']
    ring
  have hrhs_val : (4 : ℝ)⁻¹ * s + (4 : ℝ)⁻¹ * s + (2 : ℝ)⁻¹ = (s + 1) / 2 := by ring
  rw [hlhs_val, hrhs_val]
  have h1 : (2 / (1 - 2 : ℝ)) * Real.log ((s + 1) / (2 * s)) =
      2 * Real.log ((2 * s) / (s + 1)) := by
    rw [show (2 / (1 - 2 : ℝ)) = -2 by norm_num, neg_mul, ← mul_neg, ← Real.log_inv, inv_div]
  have h2 : (2 / (2 - 1 : ℝ)) * Real.log ((s + 1) / 2) = 2 * Real.log ((s + 1) / 2) := by
    norm_num
  rw [h1, h2]
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_) (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hs_ne1 : s ≠ 1 := fun h ↦ by rw [h] at hs_sq; norm_num at hs_sq
  have hsq_pos : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hs_ne1)
  nlinarith

/-- Universal refutation of the literal printed sign in Equation (9). -/
theorem not_forall_FmeanAlphaLeak_literal_sign :
    ¬ ∀ (U Y : Type) [Fintype U] [Fintype Y] (α : ℝ), 0 < α → α ≠ 1 →
      ∀ (pU : PMF U) (V : DiscreteChannel U Y),
        (α / (1 - α)) * Real.log (pmfExpect (channelOutputPMF pU V)
          (fun y ↦ Real.exp (((1 - α) / α) * elemLeakage α pU (posteriorPMF pU V y)))) =
          pmfArimotoMutualInfo α pU V := by
  intro hall
  obtain ⟨pU, V, hlt⟩ := not_eq_FmeanAlphaLeak_literal_sign
  exact hlt.ne (hall (Fin 2) (Fin 3) 2 (by norm_num) (by norm_num) pU V)

end Papers.arxiv_2510_06622
