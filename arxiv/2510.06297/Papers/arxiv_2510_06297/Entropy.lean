module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Chen, J. W. Sanders, "Consciousness
   As Entropy Reduction (Short Version)", arXiv:2510.06297 (v1),
   https://arxiv.org/abs/2510.06297. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Finite.RealShannon
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2510_06297.Distributions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refusal Entropy, Shannon Entropy, and Weighted General Entropy

Analytic, variational, and algebraic properties of refusal entropy, Shannon entropy, and weighted
general entropy for the Consciousness as Entropy Reduction (CER) model of Yifeng Chen and
J. W. Sanders (`arXiv:2510.06297v1`), proved unconditionally under standard Lean axioms.

## Main results

- **Refusal entropy calculus and strict concavity**: `refusalEntropy_eq_negMulLog`,
  `continuous_refusalEntropy`, `hasDerivAt_refusalEntropy`, `deriv_refusalEntropy`,
  `deriv2_refusalEntropy`, `deriv2_refusalEntropy_neg`, `deriv2_refusalEntropy_nonpos`,
  `strictMonoOn_refusalEntropy_Icc`, `monotoneOn_refusalEntropy_Icc`, `refusalEntropy_nonneg`,
  `refusalEntropy_pos`, `refusalEntropy_eq_zero_iff`, `strictConcaveOn_refusalEntropy_Ici`,
  `strictConcaveOn_refusalEntropy_Icc`, `concaveOn_refusalEntropy_Icc`,
  `not_convexOn_refusalEntropy_Icc`, `binary_shannon_eq_refusalEntropy`,
  `deriv_binary_refusal_shannon_left`, `deriv_binary_refusal_shannon_right`,
  `deriv_binary_shannon_left`, `deriv_binary_shannon_right`,
  `deriv_binary_shannon_left_ne_deriv_refusalEntropy`, `deriv_constrained_binary_shannon`, and
  `deriv_constrained_binary_shannon_eq_zero_iff`.
- **Shannon entropy and product additivity**: `shannonEntropy_eq_sum_mul_logb`,
  `shannonEntropy_eq_sum_negMulLog_div`, `shannonEntropy_eq_simplexShannonEntropyBits`,
  `shannonEntropy_eq_pmfShannonEntropyReal`, `shannonEntropy_nonneg`, `shannonEntropy_single`,
  `shannonEntropy_eq_zero_iff`, `shannonEntropy_prodDist`, `shannonEntropy_channelProd`, and
  `shannonEntropy_productDist`.
- **Weighted general entropy and S2C concavity**: `refusalEntropy_subsetProb_single_of_notMem`,
  `refusalEntropy_subsetProb_single_of_mem`, `refusalEntropy_subsetProb_eq_zero_iff`,
  `refusalEntropy_subsetProb_pos_iff`, `weightedEntropy_nonneg`, `concaveOn_weightedEntropy`,
  `weightedEntropy_eq_shannonEntropy_add_logb_exp`, `weightedEntropy_shannonWeights`,
  `not_convexOn_weightedEntropy_shannonWeights`, `exists_single_le_weightedEntropy`,
  `s2cEntropy_eq_s2cEntropyGeneral`, and `concaveOn_s2cEntropy`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.06297v1`, Section 2):
- Subsection 2.3 (`main.tex:129-151`): refusal entropy calculus, strict concavity, binary entropy
  relations, and Proposition 1 (`shannonEntropy_prodDist`, `shannonEntropy_channelProd`,
  `shannonEntropy_productDist`).
- Subsection 2.4 (`main.tex:152-175`): prohibited-subset refusal entropy, weighted general entropy
  concavity and global minimum at determined distributions, Proposition 2
  (`weightedEntropy_eq_shannonEntropy_add_logb_exp`, `weightedEntropy_shannonWeights`), and S2C
  entropy functional concavity.
- Subsection 2.5 (`main.tex:177`): characterization of $0$-entropic distributions as determined
  distributions (`shannonEntropy_eq_zero_iff`).
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2510_06297

open Convexity

/-! ### 1. Analytic calculus and strict concavity of refusal entropy -/

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma log_two_ne_zero : Real.log 2 ≠ 0 := log_two_pos.ne'

private lemma logb_two_exp_one : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
  rw [← Real.log_div_log, Real.log_exp, one_div]

private lemma logb_two_exp_one_pos : 0 < Real.logb 2 (Real.exp 1) := by
  rw [logb_two_exp_one]
  exact inv_pos.mpr log_two_pos

private lemma negMulLog_apply (a : ℝ) : Real.negMulLog a = -a * Real.log a :=
  congr_fun Real.negMulLog_def a

/-- Representation of refusal entropy $R(a) = a \log_2(e / a)$ in terms of `Real.negMulLog`. -/
theorem refusalEntropy_eq_negMulLog (a : ℝ) :
    refusalEntropy a = (a + Real.negMulLog a) / Real.log 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [refusalEntropy_def, ← Real.log_div_log, Real.log_div (Real.exp_ne_zero 1) ha,
      Real.log_exp, negMulLog_apply]
    ring

private lemma refusalEntropy_fun_eq :
    refusalEntropy = fun a ↦ (a + Real.negMulLog a) / Real.log 2 :=
  funext refusalEntropy_eq_negMulLog

/-- Refusal entropy is continuous on all of $\mathbb{R}$ (including at $a = 0$). -/
theorem continuous_refusalEntropy : Continuous refusalEntropy := by
  rw [refusalEntropy_fun_eq]
  exact (continuous_id.add Real.continuous_negMulLog).div_const _

/-- At every nonzero real $a$, refusal entropy has derivative $\log_2(1 / a)$. -/
theorem hasDerivAt_refusalEntropy {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt refusalEntropy (Real.logb 2 (1 / a)) a := by
  rw [refusalEntropy_fun_eq]
  refine (((hasDerivAt_id a).add (Real.hasDerivAt_negMulLog ha)).div_const
    (Real.log 2)).congr_deriv ?_
  rw [← Real.log_div_log, one_div, Real.log_inv]
  ring

/-- First derivative $R'(a) = \log_2(1 / a)$ of refusal entropy for $a \neq 0$. -/
theorem deriv_refusalEntropy {a : ℝ} (ha : a ≠ 0) :
    deriv refusalEntropy a = Real.logb 2 (1 / a) :=
  (hasDerivAt_refusalEntropy ha).deriv

/-- Second derivative $R''(a) = -(\log_2 e) / a$ of refusal entropy for $a \neq 0$. -/
theorem deriv2_refusalEntropy {a : ℝ} (ha : a ≠ 0) :
    deriv^[2] refusalEntropy a = -Real.logb 2 (Real.exp 1) / a := by
  change deriv (deriv refusalEntropy) a = -Real.logb 2 (Real.exp 1) / a
  have hev : deriv refusalEntropy =ᶠ[𝓝 a] fun x ↦ -Real.log x / Real.log 2 := by
    filter_upwards [compl_singleton_mem_nhds ha] with x hx
    rw [deriv_refusalEntropy hx, ← Real.log_div_log, one_div, Real.log_inv]
  have hd : HasDerivAt (fun x ↦ -Real.log x / Real.log 2) (-a⁻¹ / Real.log 2) a :=
    ((Real.hasDerivAt_log ha).neg).div_const (Real.log 2)
  rw [hev.deriv_eq, hd.deriv, logb_two_exp_one]
  ring

/-- For $a > 0$, the second derivative of refusal entropy is strictly negative. -/
theorem deriv2_refusalEntropy_neg {a : ℝ} (ha : 0 < a) :
    deriv^[2] refusalEntropy a < 0 := by
  rw [deriv2_refusalEntropy ha.ne']
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr logb_two_exp_one_pos) ha

/-- For $a > 0$, the second derivative of refusal entropy is nonpositive. -/
theorem deriv2_refusalEntropy_nonpos {a : ℝ} (ha : 0 < a) :
    deriv^[2] refusalEntropy a ≤ 0 :=
  (deriv2_refusalEntropy_neg ha).le

/-- Refusal entropy is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_refusalEntropy_Icc :
    StrictMonoOn refusalEntropy (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_refusalEntropy.continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rcases hx with ⟨hx0, hx1⟩
  rw [deriv_refusalEntropy hx0.ne', ← Real.log_div_log, one_div, Real.log_inv]
  exact div_pos (neg_pos.mpr (Real.log_neg hx0 hx1)) log_two_pos

/-- Refusal entropy is monotone nondecreasing on $[0, 1]$. -/
theorem monotoneOn_refusalEntropy_Icc :
    MonotoneOn refusalEntropy (Set.Icc 0 1) :=
  strictMonoOn_refusalEntropy_Icc.monotoneOn

/-- Refusal entropy is strictly positive on $(0, 1]$. -/
theorem refusalEntropy_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    0 < refusalEntropy a := by
  rw [← refusalEntropy_zero]
  exact strictMonoOn_refusalEntropy_Icc ⟨le_rfl, zero_le_one⟩ ⟨ha0.le, ha1⟩ ha0

/-- Refusal entropy is nonnegative on $[0, 1]$. -/
theorem refusalEntropy_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ refusalEntropy a := by
  rw [← refusalEntropy_zero]
  exact monotoneOn_refusalEntropy_Icc ⟨le_rfl, zero_le_one⟩ ⟨ha0, ha1⟩ ha0

/-- On $[0, 1]$, refusal entropy vanishes if and only if $a = 0$. -/
theorem refusalEntropy_eq_zero_iff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    refusalEntropy a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ refusalEntropy_zero⟩
  rcases ha0.eq_or_lt with rfl | hpos
  · rfl
  · linarith [refusalEntropy_pos hpos ha1]

/-- Refusal entropy is strictly concave on $[0, \infty)$. -/
theorem strictConcaveOn_refusalEntropy_Ici :
    StrictConcaveOn ℝ (Set.Ici 0) refusalEntropy := by
  have hsum : StrictConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x + Real.negMulLog x) :=
    (concaveOn_id (convex_Ici (0 : ℝ))).add_strictConcaveOn Real.strictConcaveOn_negMulLog
  refine ⟨convex_Ici 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  simp only [refusalEntropy_eq_negMulLog, smul_eq_mul]
  have hlt := hsum.2 hx hy hxy hu hv huv
  simp only [smul_eq_mul] at hlt
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_lt_div_of_pos_right hlt log_two_pos

/-- Refusal entropy is strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_refusalEntropy_Icc :
    StrictConcaveOn ℝ (Set.Icc 0 1) refusalEntropy :=
  strictConcaveOn_refusalEntropy_Ici.subset Set.Icc_subset_Ici_self (convex_Icc 0 1)

/-- Refusal entropy is concave on $[0, 1]$. -/
theorem concaveOn_refusalEntropy_Icc :
    ConcaveOn ℝ (Set.Icc 0 1) refusalEntropy :=
  strictConcaveOn_refusalEntropy_Icc.concaveOn

/-- Refusal entropy is not convex on $[0, 1]$ (disproving convexity at the midpoint of $0$ and
$1$). -/
theorem not_convexOn_refusalEntropy_Icc :
    ¬ ConvexOn ℝ (Set.Icc 0 1) refusalEntropy := by
  intro hconv
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hle := hconv.2 h0 h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hlt := strictConcaveOn_refusalEntropy_Icc.2 h0 h1 zero_ne_one
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  exact (hlt.trans_le hle).false

private lemma mul_logb_one_div_eq_refusalEntropy_sub (a : ℝ) :
    a * Real.logb 2 (1 / a) = refusalEntropy a - a * Real.logb 2 (Real.exp 1) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [refusalEntropy_def, Real.logb_div (Real.exp_ne_zero 1) ha, one_div, Real.logb_inv]
    ring

private lemma mul_logb_one_div_eq_negMulLog_div (a : ℝ) :
    a * Real.logb 2 (1 / a) = Real.negMulLog a / Real.log 2 := by
  rw [← Real.log_div_log, one_div, Real.log_inv, negMulLog_apply]
  ring

/-- Binary Shannon entropy $a \log_2(1/a) + b \log_2(1/b)$ equals $R(a) + R(b) - \log_2 e$
whenever $a + b = 1$. -/
theorem binary_shannon_eq_refusalEntropy {a b : ℝ} (hab : a + b = 1) :
    a * Real.logb 2 (1 / a) + b * Real.logb 2 (1 / b) =
      refusalEntropy a + refusalEntropy b - Real.logb 2 (Real.exp 1) := by
  rw [mul_logb_one_div_eq_refusalEntropy_sub a, mul_logb_one_div_eq_refusalEntropy_sub b,
    show refusalEntropy a - a * Real.logb 2 (Real.exp 1) +
        (refusalEntropy b - b * Real.logb 2 (Real.exp 1)) =
      refusalEntropy a + refusalEntropy b - (a + b) * Real.logb 2 (Real.exp 1) by ring,
    hab, one_mul]

/-- Partial derivative with respect to the first coordinate of the binary refusal-entropy sum
$R(u) + R(b) - \log_2 e$ equals $R'(a)$. -/
theorem deriv_binary_refusal_shannon_left {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    deriv (fun u ↦ refusalEntropy u + refusalEntropy b - Real.logb 2 (Real.exp 1)) a =
      deriv refusalEntropy a := by
  simp_rw [add_sub_assoc]
  rw [((hasDerivAt_refusalEntropy ha).add_const _).deriv, deriv_refusalEntropy ha]

/-- Partial derivative with respect to the second coordinate of the binary refusal-entropy sum
$R(a) + R(v) - \log_2 e$ equals $R'(b)$. -/
theorem deriv_binary_refusal_shannon_right (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    deriv (fun v ↦ refusalEntropy a + refusalEntropy v - Real.logb 2 (Real.exp 1)) b =
      deriv refusalEntropy b := by
  rw [show (fun v ↦ refusalEntropy a + refusalEntropy v - Real.logb 2 (Real.exp 1)) =
      fun v ↦ refusalEntropy v + refusalEntropy a - Real.logb 2 (Real.exp 1) by ext v; ring]
  exact deriv_binary_refusal_shannon_left hb a

/-- Unconstrained partial derivative with respect to the first coordinate of
$u \log_2(1/u) + b \log_2(1/b)$ equals $R'(a) - \log_2 e$. -/
theorem deriv_binary_shannon_left {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    deriv (fun u ↦ u * Real.logb 2 (1 / u) + b * Real.logb 2 (1 / b)) a =
      deriv refusalEntropy a - Real.logb 2 (Real.exp 1) := by
  simp_rw [mul_logb_one_div_eq_negMulLog_div]
  rw [(((Real.hasDerivAt_negMulLog ha).div_const (Real.log 2)).add_const _).deriv,
    deriv_refusalEntropy ha, ← Real.log_div_log, one_div, Real.log_inv, logb_two_exp_one]
  ring

/-- Unconstrained partial derivative with respect to the second coordinate of
$a \log_2(1/a) + v \log_2(1/v)$ equals $R'(b) - \log_2 e$. -/
theorem deriv_binary_shannon_right (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    deriv (fun v ↦ a * Real.logb 2 (1 / a) + v * Real.logb 2 (1 / v)) b =
      deriv refusalEntropy b - Real.logb 2 (Real.exp 1) := by
  rw [show (fun v ↦ a * Real.logb 2 (1 / a) + v * Real.logb 2 (1 / v)) =
      fun v ↦ v * Real.logb 2 (1 / v) + a * Real.logb 2 (1 / a) by ext v; ring]
  exact deriv_binary_shannon_left hb a

/-- For every $a \neq 0$, the unconstrained partial derivative of
$u \log_2(1/u) + b \log_2(1/b)$ differs from $R'(a)$ by $-\log_2 e \neq 0$. -/
theorem deriv_binary_shannon_left_ne_deriv_refusalEntropy {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    deriv (fun u ↦ u * Real.logb 2 (1 / u) + b * Real.logb 2 (1 / b)) a ≠
      deriv refusalEntropy a := by
  rw [deriv_binary_shannon_left ha b]
  linarith [logb_two_exp_one_pos]

/-- Along the constrained binary simplex $b = 1 - a$, both $u \log_2(1/u) + (1-u) \log_2(1/(1-u))$
and $R(u) + R(1-u) - \log_2 e$ have tangential derivative $R'(a) - R'(1-a)$. -/
theorem deriv_constrained_binary_shannon {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    deriv (fun u ↦ u * Real.logb 2 (1 / u) + (1 - u) * Real.logb 2 (1 / (1 - u))) a =
      deriv refusalEntropy a - deriv refusalEntropy (1 - a) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  simp_rw [fun u ↦ binary_shannon_eq_refusalEntropy (add_sub_cancel u 1)]
  have hd2 : HasDerivAt (fun u ↦ refusalEntropy (1 - u)) (-Real.logb 2 (1 / (1 - a))) a :=
    ((hasDerivAt_refusalEntropy h1a).scomp a
      ((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a))).congr_deriv
      (by rw [smul_eq_mul]; ring)
  have hd : HasDerivAt
      (fun u ↦ refusalEntropy u + refusalEntropy (1 - u) - Real.logb 2 (Real.exp 1))
      (Real.logb 2 (1 / a) - Real.logb 2 (1 / (1 - a))) a := by
    simpa [sub_eq_add_neg] using
      ((hasDerivAt_refusalEntropy ha0).add hd2).sub_const (Real.logb 2 (Real.exp 1))
  rw [hd.deriv, deriv_refusalEntropy ha0, deriv_refusalEntropy h1a]

/-- On the open binary simplex $(0, 1)$, the constrained binary entropy has zero derivative if and
only if $a = 1 / 2$. -/
theorem deriv_constrained_binary_shannon_eq_zero_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    deriv (fun u ↦ refusalEntropy u + refusalEntropy (1 - u) - Real.logb 2 (Real.exp 1)) a =
      0 ↔ a = 1 / 2 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  simp_rw [fun u ↦ (binary_shannon_eq_refusalEntropy (add_sub_cancel u 1)).symm]
  rw [deriv_constrained_binary_shannon ha0.ne' ha1.ne, deriv_refusalEntropy ha0.ne',
    deriv_refusalEntropy h1a.ne', ← Real.log_div_log, ← Real.log_div_log, one_div, one_div,
    Real.log_inv, Real.log_inv,
    show -Real.log a / Real.log 2 - -Real.log (1 - a) / Real.log 2 =
      (Real.log (1 - a) - Real.log a) / Real.log 2 by ring,
    div_eq_zero_iff, or_iff_left log_two_ne_zero, sub_eq_zero]
  exact ⟨fun h ↦ by linarith [Real.log_injOn_pos h1a ha0 h], by rintro rfl; norm_num⟩

/-! ### 2. Shannon entropy properties and product additivity -/

/-- Equivalence between refusal-based Shannon entropy and the classical sum
$\sum_r x(r) \log_2(1 / x(r))$. -/
theorem shannonEntropy_eq_sum_mul_logb {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) :
    shannonEntropy x = ∑ r : Ω, x.weights r * Real.logb 2 (1 / x.weights r) := by
  rw [shannonEntropy_def]
  simp_rw [subsetProb_singleton, mul_logb_one_div_eq_refusalEntropy_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, x.total_of_fintype, one_mul]

/-- Base-2 `Real.negMulLog` sum formula for `shannonEntropy`:
$\mathbf{H}(x) = \bigl(\sum_r \mathrm{negMulLog}(x(r))\bigr) / \ln 2$. -/
theorem shannonEntropy_eq_sum_negMulLog_div {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) :
    shannonEntropy x = (∑ r : Ω, Real.negMulLog (x.weights r)) / Real.log 2 := by
  rw [shannonEntropy_eq_sum_mul_logb, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ ↦ mul_logb_one_div_eq_negMulLog_div (x.weights r)

/-- Exact identification between `shannonEntropy` and
`InformationTheory.simplexShannonEntropyBits`. -/
theorem shannonEntropy_eq_simplexShannonEntropyBits {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) :
    shannonEntropy x = InformationTheory.simplexShannonEntropyBits x := by
  rw [shannonEntropy_eq_sum_negMulLog_div, InformationTheory.simplexShannonEntropyBits_def,
    InformationTheory.finShannonEntropyBits_def, InformationTheory.finShannonEntropy_def]

/-- Bridge from `shannonEntropy` on `StdSimplex ℝ Ω` to
`InformationTheory.pmfShannonEntropyReal (toPMF x)` divided by $\ln 2$. -/
theorem shannonEntropy_eq_pmfShannonEntropyReal {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) :
    shannonEntropy x = InformationTheory.pmfShannonEntropyReal (toPMF x) / Real.log 2 := by
  rw [shannonEntropy_eq_sum_negMulLog_div, InformationTheory.pmfShannonEntropyReal_def]
  simp_rw [toPMF_apply_toReal]

/-- Shannon entropy of any finite scenario distribution is nonnegative. -/
theorem shannonEntropy_nonneg {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) :
    0 ≤ shannonEntropy x := by
  rw [shannonEntropy_eq_pmfShannonEntropyReal]
  exact div_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg (toPMF x)) log_two_pos.le

private lemma toPMF_injective {Ω : Type*} [Fintype Ω] :
    Function.Injective (toPMF (Ω := Ω)) := by
  intro x y hxy
  ext r
  rw [← toPMF_apply_toReal x r, ← toPMF_apply_toReal y r, hxy]

private lemma toPMF_single {Ω : Type*} [Fintype Ω] (r : Ω) :
    toPMF (StdSimplex.single r) = PMF.pure r := by
  ext s
  rw [toPMF_apply, PMF.pure_apply, StdSimplex.weights_single]
  rcases eq_or_ne s r with rfl | hne
  · simp
  · simp [hne]

/-- Every point-mass distribution `StdSimplex.single r` has zero Shannon entropy. -/
@[simp]
theorem shannonEntropy_single {Ω : Type*} [Fintype Ω] (r : Ω) :
    shannonEntropy (StdSimplex.single r) = 0 := by
  rw [shannonEntropy_eq_pmfShannonEntropyReal, toPMF_single,
    InformationTheory.pmfShannonEntropyReal_pure, zero_div]

/-- A finite scenario distribution has zero Shannon entropy if and only if it is determined. -/
theorem shannonEntropy_eq_zero_iff {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) :
    shannonEntropy x = 0 ↔ IsDetermined x := by
  rw [shannonEntropy_eq_pmfShannonEntropyReal, div_eq_zero_iff, or_iff_left log_two_ne_zero,
    InformationTheory.pmfShannonEntropyReal_eq_zero_iff, isDetermined_iff_exists_single]
  refine exists_congr fun r ↦ ?_
  rw [← toPMF_single r]
  exact toPMF_injective.eq_iff

/-- Additivity of Shannon entropy for Cartesian product distributions:
$\mathbf{H}(x \times y) = \mathbf{H}(x) + \mathbf{H}(y)$. -/
theorem shannonEntropy_prodDist {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (x : StdSimplex ℝ Ω₁) (y : StdSimplex ℝ Ω₂) :
    shannonEntropy (prodDist x y) = shannonEntropy x + shannonEntropy y := by
  rw [shannonEntropy_eq_sum_negMulLog_div (prodDist x y),
    shannonEntropy_eq_sum_negMulLog_div x, shannonEntropy_eq_sum_negMulLog_div y, ← add_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [prodDist_weights_apply, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, y.total_of_fintype, one_mul]
  rw [← Finset.sum_mul, x.total_of_fintype, one_mul]

/-- Additivity of Shannon entropy for independent multi-channel concatenation on $P^{n + m}$. -/
theorem shannonEntropy_channelProd {n m : ℕ} {P : Type*} [Fintype P]
    (x : StdSimplex ℝ (Fin n → P)) (y : StdSimplex ℝ (Fin m → P)) :
    shannonEntropy (channelProd x y) = shannonEntropy x + shannonEntropy y := by
  rw [← shannonEntropy_prodDist x y, shannonEntropy_eq_sum_negMulLog_div,
    shannonEntropy_eq_sum_negMulLog_div]
  congr 1
  rw [← (Fin.appendEquiv n m (α := P)).sum_comp
    (fun z ↦ Real.negMulLog ((channelProd x y).weights z))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change Real.negMulLog ((channelProd x y).weights (Fin.append p.1 p.2)) =
    Real.negMulLog ((prodDist x y).weights p)
  rw [channelProd_weights_append, prodDist_weights_apply]

/-- Additivity of Shannon entropy for an $n$-channel unintegrated product distribution. -/
theorem shannonEntropy_productDist {n : ℕ} {P : Type*} [Fintype P]
    (f : Fin n → StdSimplex ℝ P) :
    shannonEntropy (productDist f) = ∑ i : Fin n, shannonEntropy (f i) := by
  induction n with
  | zero =>
    have hdet : IsDetermined (productDist f) :=
      ⟨Fin.elim0, by simp, fun s hs ↦ (hs (Subsingleton.elim s Fin.elim0)).elim⟩
    rw [(shannonEntropy_eq_zero_iff (productDist f)).mpr hdet, Finset.univ_eq_empty,
      Finset.sum_empty]
  | succ n ih =>
    let tail : Fin n → StdSimplex ℝ P := fun i ↦ f i.succ
    have hsum : shannonEntropy (productDist f) =
        shannonEntropy (prodDist (f 0) (productDist tail)) := by
      rw [shannonEntropy_eq_sum_negMulLog_div, shannonEntropy_eq_sum_negMulLog_div]
      congr 1
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ P)).sum_comp
        (fun r ↦ Real.negMulLog ((productDist f).weights r))]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      change Real.negMulLog ((productDist f).weights (Fin.cons pq.1 pq.2)) =
        Real.negMulLog ((prodDist (f 0) (productDist tail)).weights pq)
      rw [productDist_weights_apply, prodDist_weights_apply, productDist_weights_apply,
        Fin.prod_univ_succ]
      simp [tail]
    rw [hsum, shannonEntropy_prodDist, ih tail, Fin.sum_univ_succ]

/-! ### 3. Weighted general entropy, concavity, variational minimum, and Shannon specialization -/

/-- For a determined scenario `r ∉ S`, the refusal entropy of `subsetProb (StdSimplex.single r) S`
is $0$. -/
theorem refusalEntropy_subsetProb_single_of_notMem {Ω : Type*} {S : Finset Ω} {r : Ω}
    (hr : r ∉ S) :
    refusalEntropy (subsetProb (StdSimplex.single r) S) = 0 := by
  rw [subsetProb_def]
  have hsum : ∑ s ∈ S, (StdSimplex.single (R := ℝ) r).weights s = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hne : s ≠ r := fun hsr ↦ hr (hsr ▸ hs)
    rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne hne]
  rw [hsum, refusalEntropy_zero]

/-- For a determined scenario `r ∈ S`, the refusal entropy of `subsetProb (StdSimplex.single r) S`
is $\log_2 e$. -/
theorem refusalEntropy_subsetProb_single_of_mem {Ω : Type*} {S : Finset Ω} {r : Ω}
    (hr : r ∈ S) :
    refusalEntropy (subsetProb (StdSimplex.single r) S) = Real.logb 2 (Real.exp 1) := by
  classical
  rw [subsetProb_def, Finset.sum_eq_single r
    (fun s _ hne ↦ by rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne hne])
    (fun hnot ↦ (hnot hr).elim)]
  simp

/-- On a finite scenario space, the prohibited-subset refusal entropy
`refusalEntropy (subsetProb x S)` vanishes if and only if `x` assigns probability $0$ to every
scenario in $S$. -/
theorem refusalEntropy_subsetProb_eq_zero_iff {Ω : Type*} [Finite Ω]
    (x : StdSimplex ℝ Ω) (S : Finset Ω) :
    refusalEntropy (subsetProb x S) = 0 ↔ ∀ r ∈ S, x.weights r = 0 := by
  rw [refusalEntropy_eq_zero_iff (subsetProb_nonneg x S) (subsetProb_le_one x S), subsetProb_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ x.weights_nonneg r)]

/-- On a finite scenario space, the prohibited-subset refusal entropy
`refusalEntropy (subsetProb x S)` is strictly positive if and only if `x` assigns strictly
positive probability to at least one scenario in $S$. -/
theorem refusalEntropy_subsetProb_pos_iff {Ω : Type*} [Finite Ω]
    (x : StdSimplex ℝ Ω) (S : Finset Ω) :
    0 < refusalEntropy (subsetProb x S) ↔ ∃ r ∈ S, 0 < x.weights r := by
  have hnonneg : 0 ≤ refusalEntropy (subsetProb x S) :=
    refusalEntropy_nonneg (subsetProb_nonneg x S) (subsetProb_le_one x S)
  rw [lt_iff_le_and_ne, and_iff_right hnonneg, ne_comm, ne_eq,
    (refusalEntropy_subsetProb_eq_zero_iff x S).not]
  push Not
  exact exists_congr fun r ↦ and_congr_right fun _ ↦
    ⟨fun hne ↦ lt_of_le_of_ne (x.weights_nonneg r) hne.symm, ne_of_gt⟩

/-- Weighted general entropy is nonnegative whenever all subset weights are nonnegative. -/
theorem weightedEntropy_nonneg {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) (x : StdSimplex ℝ Ω) :
    0 ≤ weightedEntropy w x := by
  rw [weightedEntropy_def]
  exact Finset.sum_nonneg fun S _ ↦
    mul_nonneg (hw S) (refusalEntropy_nonneg (subsetProb_nonneg x S) (subsetProb_le_one x S))

/-- Weighted general entropy is concave on the canonical standard simplex
`Set.range (fun t : StdSimplex ℝ Ω ↦ ⇑t.weights)` for any nonnegative weight function. -/
theorem concaveOn_weightedEntropy {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) :
    ConcaveOn ℝ (Set.range fun t : StdSimplex ℝ Ω ↦ (t.weights : Ω → ℝ))
      (fun z : Ω → ℝ ↦ ∑ S : Finset Ω, w S * refusalEntropy (∑ r ∈ S, z r)) := by
  refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ Ω,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨hx0, -⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
  obtain ⟨hy0, -⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hy
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hsx : (∑ r ∈ S, x r) ∈ Set.Ici (0 : ℝ) := Finset.sum_nonneg fun r _ ↦ hx0 r
  have hsy : (∑ r ∈ S, y r) ∈ Set.Ici (0 : ℝ) := Finset.sum_nonneg fun r _ ↦ hy0 r
  have hconc := strictConcaveOn_refusalEntropy_Ici.concaveOn.2 hsx hsy ha hb hab
  rw [show ∑ r ∈ S, (a • x + b • y) r = a • (∑ r ∈ S, x r) + b • (∑ r ∈ S, y r) by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]]
  simpa [smul_eq_mul, mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left hconc (hw S)

/-- When singleton weights are $1$ and all other subset weights are $0$, weighted general entropy
equals $\mathbf{H}(x) + \log_2 e$. -/
theorem weightedEntropy_eq_shannonEntropy_add_logb_exp {Ω : Type*} [Fintype Ω]
    {w : Finset Ω → ℝ} (h1 : ∀ r : Ω, w {r} = 1)
    (h0 : ∀ S : Finset Ω, (∀ r : Ω, S ≠ {r}) → w S = 0) (x : StdSimplex ℝ Ω) :
    weightedEntropy w x = shannonEntropy x + Real.logb 2 (Real.exp 1) := by
  classical
  rw [weightedEntropy_def, shannonEntropy_def, sub_add_cancel,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun r : Ω ↦ ({r} : Finset Ω))))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [h1 r, one_mul]
  · intro S _ hS
    rw [h0 S (fun r hr ↦ hS (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩)), zero_mul]

/-- Evaluating `weightedEntropy` with `shannonWeights` yields Shannon entropy plus $\log_2 e$. -/
@[simp]
theorem weightedEntropy_shannonWeights {Ω : Type*} [Fintype Ω] (x : StdSimplex ℝ Ω) :
    weightedEntropy shannonWeights x = shannonEntropy x + Real.logb 2 (Real.exp 1) := by
  refine weightedEntropy_eq_shannonEntropy_add_logb_exp shannonWeights_singleton (fun S hS ↦ ?_) x
  exact shannonWeights_of_card_ne_one fun hcard ↦ by
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
    exact hS r hr

/-- On any nontrivial finite scenario space, `weightedEntropy shannonWeights` is not convex on
the canonical standard simplex `Set.range (fun t : StdSimplex ℝ Ω ↦ ⇑t.weights)`. -/
theorem not_convexOn_weightedEntropy_shannonWeights {Ω : Type*} [Fintype Ω] [Nontrivial Ω] :
    ¬ ConvexOn ℝ (Set.range fun t : StdSimplex ℝ Ω ↦ (t.weights : Ω → ℝ))
      (fun z : Ω → ℝ ↦ ∑ S : Finset Ω, shannonWeights S * refusalEntropy (∑ r ∈ S, z r)) := by
  classical
  intro hconv
  obtain ⟨r₁, r₂, hne⟩ := exists_pair_ne Ω
  let x₁ : StdSimplex ℝ Ω := StdSimplex.single r₁
  let x₂ : StdSimplex ℝ Ω := StdSimplex.single r₂
  let m : StdSimplex ℝ Ω := trackDist (1 / 2) (by norm_num) (by norm_num) x₁ x₂
  have hle := hconv.2 ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hm_eq : ((1 / 2 : ℝ) • (x₁.weights : Ω → ℝ) + (1 / 2 : ℝ) • (x₂.weights : Ω → ℝ)) =
      (m.weights : Ω → ℝ) := by
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m, trackDist_weights_apply]; ring
  have hf_eq : ∀ t : StdSimplex ℝ Ω,
      (∑ S : Finset Ω, shannonWeights S * refusalEntropy (∑ r ∈ S, t.weights r)) =
        shannonEntropy t + Real.logb 2 (Real.exp 1) := fun t ↦ by
    rw [← weightedEntropy_shannonWeights t, weightedEntropy_def]
    simp_rw [subsetProb_def]
  rw [hm_eq] at hle
  dsimp only at hle
  rw [hf_eq m, hf_eq x₁, hf_eq x₂, shannonEntropy_single, shannonEntropy_single] at hle
  have hnot_det : ¬ IsDetermined m := by
    rw [isDetermined_iff]
    rintro ⟨r, hr1, hr0⟩
    rcases eq_or_ne r₁ r with rfl | hne_r
    · simp only [m, trackDist_weights_apply, x₁, x₂, StdSimplex.weights_single,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hr1
      norm_num at hr1
    · have := hr0 r₁ hne_r
      simp only [m, trackDist_weights_apply, x₁, x₂, StdSimplex.weights_single,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
      norm_num at this
  have hm_pos : 0 < shannonEntropy m :=
    lt_of_le_of_ne (shannonEntropy_nonneg m)
      (Ne.symm (mt (shannonEntropy_eq_zero_iff m).mp hnot_det))
  simp only [smul_eq_mul, zero_add] at hle
  linarith

/-- On any nonempty finite scenario space, `weightedEntropy w` with nonnegative weights attains
its global minimum over `StdSimplex ℝ Ω` at a determined point-mass distribution. -/
theorem exists_single_le_weightedEntropy {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {w : Finset Ω → ℝ} (hw : ∀ S, 0 ≤ w S) :
    ∃ r₀ : Ω, ∀ x : StdSimplex ℝ Ω,
      weightedEntropy w (StdSimplex.single r₀) ≤ weightedEntropy w x := by
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_min_image Finset.univ
    (fun r : Ω ↦ weightedEntropy w (StdSimplex.single r)) Finset.univ_nonempty
  refine ⟨r₀, fun x ↦ ?_⟩
  have hF : ∀ t : StdSimplex ℝ Ω,
      (∑ S : Finset Ω, w S * refusalEntropy (∑ r ∈ S, t.weights r)) = weightedEntropy w t :=
    fun t ↦ by rw [weightedEntropy_def]; simp_rw [subsetProb_def]
  have hdecomp : ∑ r : Ω, x.weights r • ((StdSimplex.single (R := ℝ) r).weights : Ω → ℝ) =
      (x.weights : Ω → ℝ) := by
    classical
    ext s
    rw [Finset.sum_apply, Finset.sum_eq_single s
      (fun r _ hrs ↦ by simp [hrs.symm]) (fun hs ↦ (hs (Finset.mem_univ s)).elim)]
    simp
  have hjensen := (concaveOn_weightedEntropy hw).le_map_sum
    (t := Finset.univ) (w := fun r ↦ x.weights r)
    (p := fun r ↦ ((StdSimplex.single (R := ℝ) r).weights : Ω → ℝ))
    (fun r _ ↦ x.weights_nonneg r) x.total_of_fintype (fun r _ ↦ ⟨StdSimplex.single r, rfl⟩)
  rw [hdecomp, hF x] at hjensen
  calc
    weightedEntropy w (StdSimplex.single r₀)
      = ∑ r : Ω, x.weights r * weightedEntropy w (StdSimplex.single r₀) := by
          rw [← Finset.sum_mul, x.total_of_fintype, one_mul]
    _ ≤ ∑ r : Ω, x.weights r •
          (∑ S : Finset Ω, w S * refusalEntropy (∑ s ∈ S, (StdSimplex.single r).weights s)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [smul_eq_mul, hF (StdSimplex.single r)]
          exact mul_le_mul_of_nonneg_left (hr₀ r hr) (x.weights_nonneg r)
    _ ≤ weightedEntropy w x := hjensen

/-- Equivalence between `s2cEntropy` and `s2cEntropyGeneral` specialized to the linear
perturbation functional $z \mapsto \sum_r \varepsilon_r z_r$. -/
theorem s2cEntropy_eq_s2cEntropyGeneral {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (x : StdSimplex ℝ Ω) :
    s2cEntropy w ε x = s2cEntropyGeneral w (fun z ↦ ∑ r : Ω, ε r * z r) x := by
  rw [s2cEntropy_def, s2cEntropyGeneral_def]

/-- The linearly perturbed S2C entropy functional is concave on the canonical standard simplex
`Set.range (fun t : StdSimplex ℝ Ω ↦ ⇑t.weights)` whenever all subset weights are nonnegative. -/
theorem concaveOn_s2cEntropy {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) (ε : Ω → ℝ) :
    ConcaveOn ℝ (Set.range fun t : StdSimplex ℝ Ω ↦ (t.weights : Ω → ℝ))
      (fun z : Ω → ℝ ↦
        (∑ S : Finset Ω, w S * refusalEntropy (∑ r ∈ S, z r)) + ∑ r : Ω, ε r * z r) := by
  have hlin : ConcaveOn ℝ (Set.range fun t : StdSimplex ℝ Ω ↦ (t.weights : Ω → ℝ))
      (fun z : Ω → ℝ ↦ ∑ r : Ω, ε r * z r) := by
    refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ Ω,
      fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
    ring
  exact (concaveOn_weightedEntropy hw).add hlin

end Papers.arxiv_2510_06297
