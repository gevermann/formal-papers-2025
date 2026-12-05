module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Maximilien Dreveton,
   "Robust estimation of a Markov chain transition matrix from multiple sample paths",
   arXiv:2506.20325v2, https://arxiv.org/abs/2506.20325v2, DOI: https://doi.org/10.1111/stan.70023
   (Statistica Neerlandica 80(1):e70023, 2026). Original paper copyright (c) 2026 The Author(s).
   Statistica Neerlandica published by John Wiley & Sons Ltd on behalf of Netherlands Society for
   Statistics and Operations Research; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.MarkovChain.WeightedLp
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Auxiliary Information-Theoretic, Linear-Algebraic, and Spectral MGF Results

This module establishes the information-theoretic change-of-measure inequality via Rényi
divergence, the Euclidean spectral-norm bound for diagonal-minus-rank-one matrices, and the
non-reversible stationary Paulin modulo-$k$ moment-generating-function bound used in the
concentration analysis of `arXiv:2506.20325v2`.

## Main declarations

* `Papers.arxiv_2506_20325.renyi_measure_bound_ennreal`: `[0, ∞]`-valued Rényi change-of-measure
  bound $P(A) \le \exp((1 - \alpha^{-1}) D_\alpha(P \Vert Q))\, Q(A)^{1 - \alpha^{-1}}$ for
  probability measures $P \ll Q$ and $\alpha > 1$.
* `Papers.arxiv_2506_20325.renyi_measure_bound`: real-valued Rényi change-of-measure bound when
  $P \ll Q$ and $D_\alpha(P \Vert Q) < \infty$.
* `Papers.arxiv_2506_20325.not_renyi_measure_bound_without_ac`: concrete `Fin 2` counterexample
  showing that absolute continuity $P \ll Q$ cannot be omitted under $\infty \cdot 0 = 0$.
* `Papers.arxiv_2506_20325.spectralNorm_diag_sub_outer_sq_le`: Euclidean operator-norm bound
  $\Vert \mathrm{diag}(u) - u u^\top \Vert_2^2 \le \sum_i u_i^2 (1 - 2 u_i + \Vert u \Vert_2^2)$.
* `Papers.arxiv_2506_20325.spectralNorm_diag_sub_outer_le_sqrt_two`: uniform $\sqrt{2}$ spectral
  norm bound when $u$ is a finite probability distribution.
* `Papers.arxiv_2506_20325.nonreversible_paulin_modulo_mgf_bound`: stationary non-reversible
  Markov chain moment-generating-function bound via singular-value decomposition of the
  symmetrized $k$-step kernel and modulo-$k$ subchain splitting.

## Source correspondence

* `\label{the:RenyiBound}`: `renyi_measure_bound_ennreal`,
  `renyi_measure_bound`, `not_renyi_measure_bound_without_ac`.
* `\label{the:SpectralNorm}`: `spectralNorm_diag_sub_outer_sq_le`,
  `spectralNorm_diag_sub_outer_le_sqrt_two`.
* `\label{sec:PaulinParallelMarkov}` (`\label{the:StateFrequencies}`, stationary MGF step citing
  Paulin 2015): `nonreversible_paulin_modulo_mgf_bound`.

## Formalization Notes

* `\label{the:RenyiBound}` in `arXiv:2506.20325v2`: the statement omits $P \ll Q$, noting in the
  proof that when $P \not\ll Q$ one has $D_\alpha(P \Vert Q) = \infty$. However, for a measurable
  event $A$ with $Q(A) = 0 < P(A)$, the product $\exp((1 - \alpha^{-1}) D_\alpha(P \Vert Q))\,
  Q(A)^{1 - \alpha^{-1}} = \infty \cdot 0$ evaluates to $0$ under the standard measure-theoretic
  convention $\infty \cdot 0 = 0$ in $[0, \infty]$. Making $P \ll Q$ explicit gives the valid
  inequality (`renyi_measure_bound_ennreal`, `renyi_measure_bound`), and
  `not_renyi_measure_bound_without_ac` records the singular Dirac witness on `Fin 2`.
-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2506_20325

/-! ### Part 1: Rényi Divergence Event-Probability Bound and Singular Counterexample -/

section RenyiMeasureBound

/-- Extended-nonnegative-real Rényi change-of-measure bound for probability measures $P \ll Q$ of
order $\alpha > 1$: for every measurable event $A$,
$P(A) \le \exp((1 - \alpha^{-1}) D_\alpha(P \Vert Q))\, Q(A)^{1 - \alpha^{-1}}$. -/
theorem renyi_measure_bound_ennreal {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 < α) (hPQ : P ≪ Q)
    {A : Set X} (hA : MeasurableSet A) :
    P A ≤ EReal.exp (((1 - α⁻¹ : ℝ) : EReal) *
      (InformationTheory.renyiDiv (ENNReal.ofReal α) P Q : EReal)) * (Q A) ^ (1 - α⁻¹) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hq_pos : 0 < 1 - α⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hα)
  have hLHS : P A = ∫⁻ x, (P.rnDeriv Q x ^ α) ^ α⁻¹ * (A.indicator 1 x) ^ (1 - α⁻¹) ∂Q := by
    rw [← Measure.setLIntegral_rnDeriv' hPQ hA, ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one]
    by_cases hx : x ∈ A <;> simp [hx, ENNReal.zero_rpow_of_pos hq_pos]
  have hholder : P A ≤ (InformationTheory.hellingerIntegral α P Q) ^ α⁻¹ * (Q A) ^ (1 - α⁻¹) := by
    rw [hLHS, InformationTheory.hellingerIntegral_of_one_lt_of_ac hα hPQ,
      ← lintegral_indicator_one hA]
    exact ENNReal.lintegral_mul_norm_pow_le
      ((Measure.measurable_rnDeriv P Q).pow_const α).aemeasurable
      (measurable_one.indicator hA).aemeasurable
      (inv_nonneg.mpr hα₀.le) hq_pos.le (add_sub_cancel α⁻¹ 1)
  refine hholder.trans_eq ?_
  congr 1
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα.ne' (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  have hexp := InformationTheory.exp_mul_renyiDiv (μ := P) (ν := Q) h0 h1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα₀.le] at hexp
  rw [← hexp, ← EReal.exp_mul]
  congr 1
  set D : ℝ≥0∞ := InformationTheory.renyiDiv (ENNReal.ofReal α) P Q
  rcases eq_or_ne D ∞ with hDtop | hDfin
  · rw [hDtop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (sub_pos.mpr hα),
      EReal.top_mul_coe_of_pos (inv_pos.mpr hα₀), EReal.coe_mul_top_of_pos hq_pos]
  · have hcoe : (D : EReal) = (D.toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hDfin]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hcoe, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul]
    congr 1; field_simp [hα₀.ne']

/-- Real-valued Rényi change-of-measure bound for probability measures $P \ll Q$ of order
$\alpha > 1$ with finite Rényi divergence $D_\alpha(P \Vert Q) < \infty$:
$P(A) \le \exp((1 - \alpha^{-1}) D_\alpha(P \Vert Q))\, Q(A)^{1 - \alpha^{-1}}$. -/
theorem renyi_measure_bound {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 < α) (hPQ : P ≪ Q)
    (hfin : InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≠ ∞) {A : Set X}
    (hA : MeasurableSet A) :
    P.real A ≤ Real.exp ((1 - α⁻¹) * (InformationTheory.renyiDiv (ENNReal.ofReal α) P Q).toReal) *
      (Q.real A) ^ (1 - α⁻¹) := by
  have hq_pos : 0 < 1 - α⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hα)
  have hbound := renyi_measure_bound_ennreal hα hPQ hA
  set D : ℝ≥0∞ := InformationTheory.renyiDiv (ENNReal.ofReal α) P Q
  have hcoe : (D : EReal) = (D.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [hcoe, ← EReal.coe_mul, EReal.exp_coe] at hbound
  have hrhs_ne_top :
      ENNReal.ofReal (Real.exp ((1 - α⁻¹) * D.toReal)) * (Q A) ^ (1 - α⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (measure_ne_top Q A))
  have htr := (ENNReal.toReal_le_toReal (measure_ne_top P A) hrhs_ne_top).mpr hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← ENNReal.toReal_rpow] at htr
  exact htr

/-- Counterexample on `Fin 2` (`P = δ_0`, `Q = δ_1`, `A = {0}`) showing that for every $\alpha > 1$
the `[0, ∞]`-valued Rényi event bound fails when $P \not\ll Q$, because $Q(A) = 0$ forces the
right-hand side $\infty \cdot 0$ to vanish while $P(A) = 1$. -/
theorem not_renyi_measure_bound_without_ac {α : ℝ} (hα : 1 < α) :
    let P : Measure (Fin 2) := Measure.dirac 0
    let Q : Measure (Fin 2) := Measure.dirac 1
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      MeasurableSet ({0} : Set (Fin 2)) ∧
      ¬ (P {0} ≤ EReal.exp (((1 - α⁻¹ : ℝ) : EReal) *
        (InformationTheory.renyiDiv (ENNReal.ofReal α) P Q : EReal)) *
          (Q {0}) ^ (1 - α⁻¹)) := by
  dsimp only
  refine ⟨inferInstance, inferInstance, MeasurableSet.singleton 0, ?_⟩
  have hP0 : (Measure.dirac (0 : Fin 2)) ({0} : Set (Fin 2)) = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_singleton (0 : Fin 2))
  have hQ0 : (Measure.dirac (1 : Fin 2)) ({0} : Set (Fin 2)) = 0 := by
    rw [Measure.dirac_apply' (1 : Fin 2) (MeasurableSet.singleton 0)]; simp
  have hpow : (0 : ℝ≥0∞) ^ (1 - α⁻¹) = 0 :=
    ENNReal.zero_rpow_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hα))
  rw [hP0, hQ0, hpow, mul_zero]
  exact not_le.mpr zero_lt_one

end RenyiMeasureBound

/-! ### Part 2: Euclidean Spectral Norm of Diagonal-Minus-Outer-Product Matrices -/

section SpectralNorm

/-- Squared Euclidean operator-norm bound for $U = \mathrm{diag}(u) - u u^\top$:
$\Vert U \Vert_2^2 \le \sum_i u_i^2 (1 - 2 u_i + \sum_j u_j^2)$. -/
theorem spectralNorm_diag_sub_outer_sq_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (u : Ω → ℝ) :
    ‖Matrix.diagonal u - Matrix.vecMulVec u u‖ ^ 2 ≤
      ∑ i : Ω, (u i) ^ 2 * (1 - 2 * u i + ∑ j : Ω, (u j) ^ 2) := by
  let U : Matrix Ω Ω ℝ := Matrix.diagonal u - Matrix.vecMulVec u u
  let T := Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℝ) U
  have hrow_sq (i : Ω) :
      ∑ j : Ω, ((if j = i then (1 : ℝ) else 0) - u j) ^ 2 =
        1 - 2 * u i + ∑ j : Ω, (u j) ^ 2 := by
    have hpt : ∀ j : Ω, ((if j = i then (1 : ℝ) else 0) - u j) ^ 2 =
        (if j = i then 1 - 2 * u i else 0) + (u j) ^ 2 := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji <;> [ (simp; ring); simp [hji] ]
    simp_rw [hpt]
    simp [sum_add_distrib]
  set B : ℝ := ∑ i : Ω, (u i) ^ 2 * (1 - 2 * u i + ∑ j : Ω, (u j) ^ 2)
  have hB_eq : B = ∑ i : Ω, (u i) ^ 2 * ∑ j : Ω, ((if j = i then (1 : ℝ) else 0) - u j) ^ 2 :=
    sum_congr rfl fun i _ ↦ by rw [hrow_sq i]
  have hB_nn : 0 ≤ B := by
    rw [hB_eq]
    exact sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sum_nonneg fun j _ ↦ sq_nonneg _)
  have hT_le : ‖T‖ ≤ Real.sqrt B := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg B) fun x ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg x))
    rw [mul_pow, Real.sq_sqrt hB_nn, EuclideanSpace.norm_sq_eq (T x), EuclideanSpace.norm_sq_eq x,
      hB_eq, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    have hcoord : (T x).ofLp i =
        u i * ∑ j : Ω, ((if j = i then (1 : ℝ) else 0) - u j) * x.ofLp j := by
      have hdiag : u i * x.ofLp i =
          ∑ j : Ω, u i * ((if j = i then (1 : ℝ) else 0) * x.ofLp j) := by
        rw [← mul_sum]; simp
      simp only [T, U, Matrix.ofLp_toEuclideanCLM, Matrix.sub_mulVec, Pi.sub_apply,
        Matrix.mulVec_diagonal]
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
      rw [hdiag, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [Real.norm_eq_abs, sq_abs, hcoord, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (u i))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun j : Ω ↦ (if j = i then (1 : ℝ) else 0) - u j) (fun j : Ω ↦ x.ofLp j)
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  calc ‖U‖ ^ 2 = ‖T‖ ^ 2 := by rw [Matrix.cstar_norm_def]
    _ ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hT_le 2
    _ = B := Real.sq_sqrt hB_nn

/-- For any finite probability distribution $u$, the Euclidean operator norm of
$\mathrm{diag}(u) - u u^\top$ is at most $\sqrt{2}$. -/
theorem spectralNorm_diag_sub_outer_le_sqrt_two {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {u : Ω → ℝ} (hu : ProbabilityTheory.IsProbDist u) :
    ‖Matrix.diagonal u - Matrix.vecMulVec u u‖ ≤ Real.sqrt 2 := by
  have hu_le_one (i : Ω) : u i ≤ 1 :=
    (single_le_sum (fun j _ ↦ hu.nonneg j) (mem_univ i)).trans_eq hu.sum_eq_one
  have hsq_le_one : ∑ j : Ω, (u j) ^ 2 ≤ 1 :=
    (sum_le_sum fun j _ ↦ by nlinarith [hu.nonneg j, hu_le_one j]).trans_eq hu.sum_eq_one
  refine Real.le_sqrt_of_sq_le ((spectralNorm_diag_sub_outer_sq_le u).trans ?_)
  calc ∑ i : Ω, (u i) ^ 2 * (1 - 2 * u i + ∑ j : Ω, (u j) ^ 2)
      ≤ ∑ i : Ω, (u i) ^ 2 * 2 := sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (by linarith [hu.nonneg i, hsq_le_one]) (sq_nonneg (u i))
    _ = (∑ i : Ω, (u i) ^ 2) * 2 := (sum_mul ..).symm
    _ ≤ 2 := by linarith

end SpectralNorm

/-! ### Part 3: Non-Reversible Paulin SVD and Modulo-$k$ Stationary MGF Bound -/

section NonreversiblePaulinMGF

/-! #### 3.1. Exponential and Schur-complement quadratic inequalities -/

private lemma exp_sub_one_le_div {t : ℝ} (ht : t < 1) : Real.exp t - 1 ≤ t / (1 - t) := by
  have h1 : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos t) (sub_pos.mpr ht), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-t)]
  linarith [show (1 - t)⁻¹ - 1 = t / (1 - t) by field_simp [(sub_pos.mpr ht).ne']; ring]

private lemma exp_sub_one_sq_le_sq_div {u t : ℝ} (hut : |u| ≤ t) (ht : t < 1) :
    (Real.exp u - 1) ^ 2 ≤ u ^ 2 / (1 - t) ^ 2 := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht
  have habs : |Real.exp u - 1| ≤ |u| / (1 - t) := by
    by_cases hu : u ≤ 0
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu)), abs_of_nonpos hu,
        le_div_iff₀ h1]
      nlinarith [Real.add_one_le_exp u, abs_nonneg u]
    · push Not at hu
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu.le)), abs_of_pos hu]
      exact (exp_sub_one_le_div (lt_of_le_of_lt ((le_abs_self u).trans hut) ht)).trans
        (div_le_div_of_nonneg_left hu.le h1 (by linarith [le_abs_self u]))
  simpa [div_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma exp_sub_one_sub_le_sq_div {u t : ℝ} (hut : |u| ≤ t) (ht : t < 1) :
    Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - t)) := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht
  have hderiv : ∀ (c x : ℝ),
      deriv (fun y : ℝ ↦ y ^ 2 / (2 * c) - Real.exp y + 1 + y) x = x / c - Real.exp x + 1 :=
    fun c x ↦ (by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * c)) (x / c) x :=
        ((hasDerivAt_pow 2 x).div_const (2 * c)).congr_deriv (by
          by_cases hc : c = 0 <;> [simp [hc]; (field_simp [hc]; ring)])
      simpa [Pi.add_def, Pi.sub_def] using
        ((hsq.sub (Real.hasDerivAt_exp x)).add_const 1).add (hasDerivAt_id' x) :
        HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * c) - Real.exp y + 1 + y)
          (x / c - Real.exp x + 1) x).deriv
  by_cases hu : u ≤ 0
  · have h0 := (antitone_of_deriv_nonpos (f := fun y : ℝ ↦ y ^ 2 / (2 * 1) - Real.exp y + 1 + y)
      (by fun_prop) fun x ↦ by rw [hderiv 1 x, div_one]; linarith [Real.add_one_le_exp x]) hu
    simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, add_zero] at h0
    have hle : u ^ 2 / (2 * 1) ≤ u ^ 2 / (2 * (1 - t)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg u, (abs_nonneg u).trans hut]
    linarith
  · push Not at hu
    have hge := (monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (f := fun y : ℝ ↦ y ^ 2 / (2 * (1 - t)) - Real.exp y + 1 + y) (by fun_prop) (by fun_prop)
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [hderiv (1 - t) x]
        linarith [(exp_sub_one_le_div (hx.2.trans ht)).trans
          (div_le_div_of_nonneg_left hx.1.le h1 (by linarith [hx.2]))])
      ⟨le_rfl, (abs_nonneg u).trans hut⟩ ⟨hu.le, (le_abs_self u).trans hut⟩ hu.le
    simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, zero_sub, neg_add_cancel,
      add_zero] at hge
    linarith

private lemma schur_coeff_ineq {lam t : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (ht0 : 0 ≤ t) (ht : 5 * t < 1 - lam ^ 2) :
    (1 - lam + lam * t) / (1 - lam) *
      (1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t))) ≤
      2 / (1 - lam ^ 2 - 5 * t) := by
  set α : ℝ := 1 - lam ^ 2; set u : ℝ := 1 - lam; set c : ℝ := t / α
  have hu0 : 0 < u := sub_pos.mpr hlam1
  have hα_eq : α = u * (2 - u) := by simp only [α, u]; ring
  have hα_pos : 0 < α := by simp only [α]; nlinarith
  have hc0 : 0 ≤ c := div_nonneg ht0 hα_pos.le
  have ht_eq : t = c * α := (div_mul_cancel₀ t hα_pos.ne').symm
  have hc5 : 5 * c < 1 := by
    rw [show 5 * c = 5 * t / α by simp only [c]; ring, div_lt_one hα_pos]; exact ht
  have ht_le_c : t ≤ c := by rw [ht_eq]; simp only [α]; nlinarith
  have h1t : 0 < 1 - t := by linarith
  have h12c : 0 < 1 - 2 * c := by linarith
  have h15c : 0 < 1 - 5 * c := by linarith
  have h1_lam_t : u * (1 - 2 * c) ≤ 1 - lam - t := by
    rw [ht_eq, hα_eq, show 1 - lam - c * (u * (2 - u)) = u * (1 - c * (2 - u)) by
      simp only [u]; ring]
    nlinarith
  have h1_lam_t_pos : 0 < 1 - lam - t := lt_of_lt_of_le (mul_pos hu0 h12c) h1_lam_t
  rw [show (1 - lam + lam * t) / (1 - lam) *
      (1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t))) =
      ((1 - lam + lam * t) * (1 + lam - t)) / (2 * (1 - lam) * (1 - t) * (1 - lam - t)) by
        field_simp [hu0.ne', h1t.ne', h1_lam_t_pos.ne']; ring,
    div_le_div_iff₀ (by positivity) (sub_pos.mpr ht)]
  have hbound1 : 1 - lam + lam * t ≤ u * (1 + 2 * c) := by
    have h1 : 1 - lam + lam * t ≤ u + t := by simp only [u]; nlinarith
    have h2 : u + t = u * (1 + c * (2 - u)) := by rw [ht_eq, hα_eq]; ring
    nlinarith
  calc (1 - lam + lam * t) * (1 + lam - t) * (α - 5 * t)
      ≤ u ^ 2 * (2 - u) ^ 2 * (1 - 5 * c) * (1 + 2 * c) := by
        rw [show α - 5 * t = u * (2 - u) * (1 - 5 * c) by rw [ht_eq, hα_eq]; ring]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul hbound1 (show 1 + lam - t ≤ 2 - u by
            simp only [u]; linarith) (by linarith) (by nlinarith))
          (mul_nonneg (mul_nonneg hu0.le (by simp only [u]; linarith)) h15c.le)).trans_eq (by ring)
    _ ≤ 4 * u ^ 2 * (1 - c) * (1 - 2 * c) := by
        have h1 := mul_le_mul_of_nonneg_right (show (2 - u) ^ 2 ≤ 4 by simp only [u]; nlinarith)
          (mul_nonneg (sq_nonneg u) (mul_nonneg h15c.le (show 0 ≤ 1 + 2 * c by linarith)))
        have h2 := mul_le_mul_of_nonneg_left
          (show (1 - 5 * c) * (1 + 2 * c) ≤ (1 - c) * (1 - 2 * c) by nlinarith)
          (by positivity : 0 ≤ 4 * u ^ 2)
        linarith
    _ ≤ 2 * (2 * (1 - lam) * (1 - t) * (1 - lam - t)) := by
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul (show 1 - c ≤ 1 - t by linarith) h1_lam_t (mul_pos hu0 h12c).le h1t.le)
          (by positivity : 0 ≤ 4 * u)
        simp only [u] at this ⊢; linarith

private lemma schur_sum_le_one {Ω : Type*} [Fintype Ω] {w g : Ω → ℝ} {lam r : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hw_norm : ∑ s : Ω, (w s) ^ 2 = 1)
    (hmean : ∑ s : Ω, (w s) ^ 2 * g s = 0) (hbound : ∀ s : Ω, |g s| ≤ 1)
    (hr : 0 ≤ r) (ht : 5 * r < 1 - lam ^ 2) :
    let σ_sq : ℝ := ∑ s : Ω, (w s) ^ 2 * (g s) ^ 2
    let δ : ℝ := 2 * σ_sq * r ^ 2 / (1 - lam ^ 2 - 5 * r)
    (∀ s : Ω, 0 < (1 + δ) - lam * Real.exp (r * g s)) ∧
      (1 - lam) * ∑ s : Ω, (w s) ^ 2 * Real.exp (r * g s) /
        ((1 + δ) - lam * Real.exp (r * g s)) ≤ 1 := by
  intro σ_sq δ; set K : ℝ := 1 + δ; set D0 : ℝ := 1 - lam + δ
  have hr_lt1 : r < 1 := by nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1lam_r : 0 < 1 - lam - r := by nlinarith
  have hσ_nonneg : 0 ≤ σ_sq := sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hδ_nonneg : 0 ≤ δ := div_nonneg (by positivity) (sub_pos.mpr ht).le
  have hD0_pos : 0 < D0 := by positivity
  have hu_le : ∀ s : Ω, |r * g s| ≤ r := fun s ↦ by
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (hbound s) hr).trans_eq (mul_one r)
  have hDs_ge : ∀ s : Ω, (1 - lam - r) / (1 - r) ≤ K - lam * Real.exp (r * g s) := fun s ↦ by
    have hx := (sub_le_sub_right
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hu_le s))) 1).trans (exp_sub_one_le_div hr_lt1)
    rw [show (1 - lam - r) / (1 - r) = (1 - lam) - lam * (r / (1 - r)) by
      field_simp [h1r.ne']; ring]
    have := mul_le_mul_of_nonneg_left hx hlam0
    linarith [show K - lam * Real.exp (r * g s) = (1 - lam) + δ - lam * (Real.exp (r * g s) - 1) by
      simp only [K]; ring]
  have hDs_pos : ∀ s : Ω, 0 < K - lam * Real.exp (r * g s) := fun s ↦
    lt_of_lt_of_le (div_pos h1lam_r h1r) (hDs_ge s)
  refine ⟨hDs_pos, ?_⟩
  suffices hsum_le : ∑ s : Ω, (w s) ^ 2 *
      ((1 - lam) * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) - 1) ≤ 0 by
    have hexp : ∑ s : Ω, (w s) ^ 2 *
        ((1 - lam) * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) - 1) =
        (1 - lam) * (∑ s : Ω, (w s) ^ 2 * Real.exp (r * g s) /
          (K - lam * Real.exp (r * g s))) - 1 := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, hw_norm, mul_sum]
      congr 1; exact sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsplit : ∀ s : Ω, (1 - lam) * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) - 1 =
      (1 / D0) * ((Real.exp (r * g s) - 1) +
        lam * (Real.exp (r * g s) - 1) ^ 2 / (K - lam * Real.exp (r * g s)) -
        δ * (D0 / (K - lam * Real.exp (r * g s)))) := fun s ↦ by
    field_simp [hD0_pos.ne', (hDs_pos s).ne']
    rw [show K - lam * Real.exp (r * g s) = D0 - lam * (Real.exp (r * g s) - 1) by
      simp only [K, D0]; ring]
    simp only [D0]; ring
  simp_rw [hsplit, ← mul_assoc, mul_comm _ (1 / D0), mul_assoc, ← mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hD0_pos.le) ?_
  simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  have hterm1 : ∑ s : Ω, (w s) ^ 2 * (Real.exp (r * g s) - 1) ≤ r ^ 2 * σ_sq / (2 * (1 - r)) := by
    rw [show ∑ s : Ω, (w s) ^ 2 * (Real.exp (r * g s) - 1) =
        ∑ s : Ω, (w s) ^ 2 * (Real.exp (r * g s) - 1 - r * g s) from by
      simp_rw [mul_sub, sum_sub_distrib]
      rw [show ∑ s : Ω, (w s) ^ 2 * (r * g s) = r * ∑ s : Ω, (w s) ^ 2 * g s from by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hmean, mul_zero, sub_zero]]
    exact (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (exp_sub_one_sub_le_sq_div (hu_le s) hr_lt1) (sq_nonneg _)).trans_eq (by
        simp only [σ_sq]; rw [mul_sum, sum_div]
        exact sum_congr rfl fun _ _ ↦ by ring)
  have hterm2 : ∑ s : Ω, (w s) ^ 2 * (lam * (Real.exp (r * g s) - 1) ^ 2 /
      (K - lam * Real.exp (r * g s))) ≤ r ^ 2 * σ_sq * (lam / ((1 - r) * (1 - lam - r))) :=
    (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (exp_sub_one_sq_le_sq_div (hu_le s) hr_lt1) hlam0)
      (div_pos h1lam_r h1r) (hDs_ge s)) (sq_nonneg _)).trans_eq (by
        simp only [σ_sq]; rw [mul_sum, sum_mul]
        exact sum_congr rfl fun _ _ ↦ by field_simp [h1r.ne', h1lam_r.ne'])
  have hterm3 : δ * ((1 - lam) / (1 - lam + lam * r)) ≤
      ∑ s : Ω, (w s) ^ 2 * (δ * (D0 / (K - lam * Real.exp (r * g s)))) := by
    rw [show δ * ((1 - lam) / (1 - lam + lam * r)) =
        ∑ s : Ω, (w s) ^ 2 * (δ * ((1 - lam) / (1 - lam + lam * r))) from by
      rw [← sum_mul, hw_norm, one_mul]]
    refine sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ hδ_nonneg) (sq_nonneg _)
    have hDs_le : K - lam * Real.exp (r * g s) ≤ D0 + lam * r := by
      have : -r ≤ Real.exp (r * g s) - 1 := by
        linarith [neg_le.mp (abs_le.mp (hu_le s)).1, Real.add_one_le_exp (r * g s)]
      rw [show K - lam * Real.exp (r * g s) = D0 - lam * (Real.exp (r * g s) - 1) by
        simp only [K, D0]; ring]
      nlinarith
    refine le_trans ?_ (div_le_div_of_nonneg_left hD0_pos.le (hDs_pos s) hDs_le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hltδ : 0 ≤ lam * r * δ := by positivity
    simp only [D0]; nlinarith
  have hpos : 0 < 1 - lam + lam * r := by positivity
  have h1' : 1 / (2 * (1 - r)) + lam / ((1 - r) * (1 - lam - r)) ≤
      ((1 - lam) / (1 - lam + lam * r)) * (2 / (1 - lam ^ 2 - 5 * r)) := by
    have hmul := mul_le_mul_of_nonneg_left (schur_coeff_ineq hlam0 hlam1 hr ht)
      (div_nonneg h1lam.le hpos.le)
    rwa [show (1 - lam) / (1 - lam + lam * r) * ((1 - lam + lam * r) / (1 - lam) *
        (1 / (2 * (1 - r)) + lam / ((1 - r) * (1 - lam - r)))) =
        1 / (2 * (1 - r)) + lam / ((1 - r) * (1 - lam - r)) by
      field_simp [h1lam.ne', hpos.ne']] at hmul
  have hfinal := (mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ r ^ 2 * σ_sq)).trans_eq
    (by simp only [δ]; ring : r ^ 2 * σ_sq * (((1 - lam) / (1 - lam + lam * r)) *
      (2 / (1 - lam ^ 2 - 5 * r))) = δ * ((1 - lam) / (1 - lam + lam * r)))
  linarith [show r ^ 2 * σ_sq / (2 * (1 - r)) + r ^ 2 * σ_sq * (lam / ((1 - r) * (1 - lam - r))) =
    r ^ 2 * σ_sq * (1 / (2 * (1 - r)) + lam / ((1 - r) * (1 - lam - r))) by ring]

private lemma dotProduct_self_nonneg {Ω : Type*} [Fintype Ω] (x : Ω → ℝ) : 0 ≤ dotProduct x x :=
  sum_nonneg fun s _ ↦ mul_self_nonneg (x s)

private lemma dotProduct_mulVec_symm {Ω : Type*} [Fintype Ω] {M : Matrix Ω Ω ℝ} (hM : Mᵀ = M)
    (x y : Ω → ℝ) : dotProduct x (M *ᵥ y) = dotProduct (M *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]

private lemma abs_dotProduct_le_sqrt {Ω : Type*} [Fintype Ω] (x y : Ω → ℝ) :
    |dotProduct x y| ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (dotProduct_self_nonneg x), Real.sq_sqrt (dotProduct_self_nonneg y)]
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq univ x y

private lemma schur_one_step_quad_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {A_abs : Matrix Ω Ω ℝ} {w g : Ω → ℝ} {lam r : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hw_norm : ∑ s : Ω, (w s) ^ 2 = 1)
    (hA_quad : ∀ z : Ω → ℝ,
      dotProduct z (A_abs *ᵥ z) ≤ (1 - lam) * (dotProduct w z) ^ 2 + lam * dotProduct z z)
    (hmean : ∑ s : Ω, (w s) ^ 2 * g s = 0) (hbound : ∀ s : Ω, |g s| ≤ 1)
    (hr : 0 ≤ r) (ht : 5 * r < 1 - lam ^ 2) (y : Ω → ℝ) :
    let σ_sq : ℝ := ∑ s : Ω, (w s) ^ 2 * (g s) ^ 2
    let δ : ℝ := 2 * σ_sq * r ^ 2 / (1 - lam ^ 2 - 5 * r)
    dotProduct y ((Matrix.diagonal (fun s ↦ Real.exp (r * g s / 2)) * A_abs *
        Matrix.diagonal (fun s ↦ Real.exp (r * g s / 2))) *ᵥ y) ≤
      Real.exp δ * dotProduct y y := by
  intro σ_sq δ
  obtain ⟨hDs_pos, hschur⟩ := schur_sum_le_one hlam0 hlam1 hw_norm hmean hbound hr ht
  set K : ℝ := 1 + δ
  set D_half : Matrix Ω Ω ℝ := Matrix.diagonal (fun s ↦ Real.exp (r * g s / 2))
  set z : Ω → ℝ := D_half *ᵥ y
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_symm (Matrix.diagonal_transpose _)]
  have hexp_sq : ∀ s : Ω, Real.exp (r * g s / 2) ^ 2 = Real.exp (r * g s) := fun s ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hz_norm : dotProduct z z = ∑ s : Ω, Real.exp (r * g s) * (y s) ^ 2 := by
    simp only [dotProduct, z, D_half, Matrix.mulVec_diagonal]
    exact sum_congr rfl fun s _ ↦ by rw [← hexp_sq s]; ring
  have hcs_z : (dotProduct w z) ^ 2 ≤
      (∑ s : Ω, (w s) ^ 2 * Real.exp (r * g s) / (K - lam * Real.exp (r * g s))) *
      (∑ s : Ω, (K - lam * Real.exp (r * g s)) * (y s) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun s : Ω ↦ w s * Real.exp (r * g s / 2) / Real.sqrt (K - lam * Real.exp (r * g s)))
      (fun s : Ω ↦ Real.sqrt (K - lam * Real.exp (r * g s)) * y s)
    rwa [show (∑ s : Ω, (w s * Real.exp (r * g s / 2) / Real.sqrt (K - lam * Real.exp (r * g s))) *
            (Real.sqrt (K - lam * Real.exp (r * g s)) * y s)) = dotProduct w z from by
          simp only [dotProduct, z, D_half, Matrix.mulVec_diagonal]
          exact sum_congr rfl fun s _ ↦ by field_simp [(Real.sqrt_pos.mpr (hDs_pos s)).ne'],
        show (∑ s : Ω, (w s * Real.exp (r * g s / 2) /
            Real.sqrt (K - lam * Real.exp (r * g s))) ^ 2) =
            ∑ s : Ω, (w s) ^ 2 * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) from
          sum_congr rfl fun s _ ↦ by
            rw [div_pow, mul_pow, Real.sq_sqrt (hDs_pos s).le, hexp_sq s],
        show (∑ s : Ω, (Real.sqrt (K - lam * Real.exp (r * g s)) * y s) ^ 2) =
            ∑ s : Ω, (K - lam * Real.exp (r * g s)) * (y s) ^ 2 from
          sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hDs_pos s).le]] at hcs
  have hmul : (1 - lam) * (dotProduct w z) ^ 2 ≤
      ∑ s : Ω, (K - lam * Real.exp (r * g s)) * (y s) ^ 2 :=
    le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs_z (sub_pos.mpr hlam1).le)
      ((mul_le_mul_of_nonneg_right hschur
        (sum_nonneg fun s _ ↦ mul_nonneg (hDs_pos s).le (sq_nonneg _))).trans_eq (one_mul _))
  have hrew : (∑ s : Ω, (K - lam * Real.exp (r * g s)) * (y s) ^ 2) +
      lam * dotProduct z z = K * dotProduct y y := by
    rw [hz_norm, mul_sum, ← sum_add_distrib]
    simp only [dotProduct, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  exact (hA_quad z).trans <|
    (by linarith : (1 - lam) * (dotProduct w z) ^ 2 + lam * dotProduct z z ≤ K * dotProduct y y
      ).trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp δ])
        (dotProduct_self_nonneg y))

/-! #### 3.2. Non-reversible SVD factorization and $Q$-chain MGF bound -/

private lemma dotProduct_orth_mulVec {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {U : Matrix Ω Ω ℝ} (hU : Uᵀ * U = 1) (x y : Ω → ℝ) :
    dotProduct (U *ᵥ x) (U *ᵥ y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]

private lemma dotProduct_transpose_mul_mulVec {Ω : Type*} [Fintype Ω]
    (B : Matrix Ω Ω ℝ) (x y : Ω → ℝ) :
    dotProduct (B *ᵥ x) (B *ᵥ y) = dotProduct x ((Bᵀ * B) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma mulVec_norm_sq_of_transpose_bound {Ω : Type*} [Fintype Ω]
    {T : Matrix Ω Ω ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hTt : ∀ y : Ω → ℝ, dotProduct (Tᵀ *ᵥ y) (Tᵀ *ᵥ y) ≤ C * dotProduct y y)
    (z : Ω → ℝ) : dotProduct (T *ᵥ z) (T *ᵥ z) ≤ C * dotProduct z z := by
  by_cases h0 : dotProduct (T *ᵥ z) (T *ᵥ z) = 0
  · rw [h0]; exact mul_nonneg hC (dotProduct_self_nonneg z)
  have hpos : 0 < dotProduct (T *ᵥ z) (T *ᵥ z) :=
    lt_of_le_of_ne (dotProduct_self_nonneg _) (Ne.symm h0)
  have hsq1 := pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_sqrt z (Tᵀ *ᵥ (T *ᵥ z))) 2
  rw [sq_abs, show dotProduct z (Tᵀ *ᵥ (T *ᵥ z)) = dotProduct (T *ᵥ z) (T *ᵥ z) from by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm], mul_pow, Real.sq_sqrt (dotProduct_self_nonneg _),
    Real.sq_sqrt (dotProduct_self_nonneg _)] at hsq1
  have := hsq1.trans (mul_le_mul_of_nonneg_left (hTt (T *ᵥ z)) (dotProduct_self_nonneg z))
  nlinarith

private lemma svd_decomp_of_gap {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {B : Matrix Ω Ω ℝ} {w : Ω → ℝ} {lam : ℝ}
    (hB_w : B *ᵥ w = w) (hBt_w : Bᵀ *ᵥ w = w) (hw_norm : ∑ s : Ω, (w s) ^ 2 = 1)
    (hlam0 : 0 ≤ lam) (hB_gap : ∀ x : Ω → ℝ, dotProduct w x = 0 →
      dotProduct (B *ᵥ x) (B *ᵥ x) ≤ lam ^ 2 * dotProduct x x) :
    ∃ L_abs L_sqrt R_abs R_sqrt W_orth : Matrix Ω Ω ℝ,
      L_sqrtᵀ = L_sqrt ∧ R_sqrtᵀ = R_sqrt ∧
      L_sqrt * L_sqrt = L_abs ∧ R_sqrt * R_sqrt = R_abs ∧
      L_sqrt * W_orth * R_sqrt = B ∧ W_orthᵀ * W_orth = 1 ∧
      L_sqrt *ᵥ w = w ∧ R_sqrt *ᵥ w = w ∧
      (∀ x : Ω → ℝ,
        dotProduct x (R_abs *ᵥ x) ≤ (1 - lam) * (dotProduct w x) ^ 2 + lam * dotProduct x x) ∧
      (∀ x : Ω → ℝ,
        dotProduct x (L_abs *ᵥ x) ≤ (1 - lam) * (dotProduct w x) ^ 2 + lam * dotProduct x x) := by
  have hH_herm : (Bᵀ * B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  let V : Matrix Ω Ω ℝ := (hH_herm.eigenvectorUnitary : Matrix Ω Ω ℝ)
  let μ : Ω → ℝ := hH_herm.eigenvalues
  have hV_left : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary
  have hV_right : V * Vᵀ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH_herm.eigenvectorUnitary
  have hH_spec : Bᵀ * B = V * Matrix.diagonal μ * Vᵀ := by
    simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH_herm.spectral_theorem
  let colV : Ω → Ω → ℝ := fun j ↦ V *ᵥ Pi.single j 1
  have hVt_colV (j : Ω) : Vᵀ *ᵥ colV j = Pi.single j 1 := by
    simp only [colV, Matrix.mulVec_mulVec, hV_left, Matrix.one_mulVec]
  have hH_colV (j : Ω) : (Bᵀ * B) *ᵥ colV j = μ j • colV j := by
    simp only [hH_spec, ← Matrix.mulVec_mulVec, hVt_colV j]
    have hdiag : Matrix.diagonal μ *ᵥ (Pi.single j (1 : ℝ)) = μ j • Pi.single j 1 := by
      ext k; by_cases hkj : k = j <;> simp [Matrix.mulVec_diagonal, hkj]
    rw [hdiag, Matrix.mulVec_smul]
  have hBv_dot (i j : Ω) :
      dotProduct (B *ᵥ colV i) (B *ᵥ colV j) = if i = j then μ j else 0 := by
    rw [dotProduct_transpose_mul_mulVec, hH_colV j, dotProduct_smul, smul_eq_mul,
      dotProduct_orth_mulVec hV_left]
    simp [dotProduct, Pi.single_apply, eq_comm]
  have hμ_nn (j : Ω) : 0 ≤ μ j := by
    simpa [hBv_dot j j] using dotProduct_self_nonneg (B *ᵥ colV j)
  let σ : Ω → ℝ := fun j ↦ Real.sqrt (μ j)
  have hσ_nn (j : Ω) : 0 ≤ σ j := Real.sqrt_nonneg (μ j)
  have hσ_sq (j : Ω) : (σ j) ^ 2 = μ j := Real.sq_sqrt (hμ_nn j)
  let sPos : Set Ω := {j : Ω | 0 < σ j}
  let uCand : Ω → EuclideanSpace ℝ Ω := fun j ↦ WithLp.toLp 2 ((σ j)⁻¹ • (B *ᵥ colV j))
  have hu_orth : Orthonormal ℝ (sPos.domRestrict uCand) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hσj : 0 < σ j := hj
    simp only [Set.domRestrict_apply, uCand, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_smul, smul_dotProduct, smul_eq_mul, hBv_dot, Subtype.mk.injEq]
    rcases eq_or_ne j i with rfl | hne
    · simp only [↓reduceIte]; rw [← hσ_sq j]; field_simp [hσj.ne']
    · simp [hne, Ne.symm hne]
  obtain ⟨bU, hbU⟩ := hu_orth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Ω))
  let U : Matrix Ω Ω ℝ := Matrix.of fun x j ↦ (bU j).ofLp x
  have hU_left : Uᵀ * U = 1 := by
    ext i j
    have hij := orthonormal_iff_ite.mp bU.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hij
    simpa [U, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hij
  have hU_right : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_left
  have hB_svd : B = U * Matrix.diagonal σ * Vᵀ := by
    have hmulV : B * V = U * Matrix.diagonal σ := by
      ext x j
      have hcol_lhs : (B * V) x j = (B *ᵥ colV j) x := by
        simp [colV, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hcol_rhs : (U * Matrix.diagonal σ) x j = (σ j • (bU j).ofLp) x := by
        simp [U, Matrix.mul_diagonal, mul_comm]
      rw [hcol_lhs, hcol_rhs]
      by_cases hj : 0 < σ j
      · have hbj : (bU j).ofLp = (σ j)⁻¹ • (B *ᵥ colV j) :=
          congrArg WithLp.ofLp (hbU j hj)
        rw [hbj, smul_smul, mul_inv_cancel₀ hj.ne', one_smul]
      · have hσ0 : σ j = 0 := le_antisymm (not_lt.mp hj) (hσ_nn j)
        have hμ0 : μ j = 0 := by rw [← hσ_sq j, hσ0, sq, zero_mul]
        have hdot0 : dotProduct (B *ᵥ colV j) (B *ᵥ colV j) = 0 := by simp [hBv_dot j j, hμ0]
        have hvec0 : (B *ᵥ colV j) x = 0 := by
          have hle : ((B *ᵥ colV j) x) ^ 2 ≤ dotProduct (B *ᵥ colV j) (B *ᵥ colV j) := by
            simpa [dotProduct, sq] using
              single_le_sum (fun z _ ↦ sq_nonneg ((B *ᵥ colV j) z)) (mem_univ x)
          nlinarith [sq_nonneg ((B *ᵥ colV j) x)]
        rw [hσ0, zero_smul, Pi.zero_apply, hvec0]
    calc B = B * (V * Vᵀ) := by rw [hV_right, Matrix.mul_one]
      _ = (B * V) * Vᵀ := (Matrix.mul_assoc ..).symm
      _ = U * Matrix.diagonal σ * Vᵀ := by rw [hmulV]
  have hHw : (Bᵀ * B) *ᵥ w = w := by rw [← Matrix.mulVec_mulVec, hB_w, hBt_w]
  have hdiag_Vw (j : Ω) (hj : (Vᵀ *ᵥ w) j ≠ 0) : σ j = 1 := by
    have hmul : Vᵀ *ᵥ ((Bᵀ * B) *ᵥ w) = Vᵀ *ᵥ w := congrArg (Vᵀ *ᵥ ·) hHw
    rw [hH_spec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV_left,
      Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
    have hmulj : μ j * (Vᵀ *ᵥ w) j = (Vᵀ *ᵥ w) j := by
      simpa [Matrix.mulVec_diagonal] using congrFun hmul j
    have hμ1 : μ j = 1 := mul_right_cancel₀ hj (hmulj.trans (one_mul _).symm)
    simp [σ, hμ1]
  have hUt_eq_Vt : Uᵀ *ᵥ w = Vᵀ *ᵥ w := by
    have hmul : Uᵀ *ᵥ (B *ᵥ w) = Uᵀ *ᵥ w := congrArg (Uᵀ *ᵥ ·) hB_w
    rw [hB_svd, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_left,
      Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
    ext j
    have hj_eq : σ j * (Vᵀ *ᵥ w) j = (Uᵀ *ᵥ w) j := by
      simpa [Matrix.mulVec_diagonal] using congrFun hmul j
    by_cases hj : (Vᵀ *ᵥ w) j = 0 <;>
      [rw [← hj_eq, hj, mul_zero]; rw [← hj_eq, hdiag_Vw j hj, one_mul]]
  let σ_sqrt : Ω → ℝ := fun j ↦ Real.sqrt (σ j)
  have hσ_sqrt_sq : (fun i ↦ σ_sqrt i * σ_sqrt i) = σ :=
    funext fun j ↦ Real.mul_self_sqrt (hσ_nn j)
  let L_abs : Matrix Ω Ω ℝ := U * Matrix.diagonal σ * Uᵀ
  let L_sqrt : Matrix Ω Ω ℝ := U * Matrix.diagonal σ_sqrt * Uᵀ
  let R_abs : Matrix Ω Ω ℝ := V * Matrix.diagonal σ * Vᵀ
  let R_sqrt : Matrix Ω Ω ℝ := V * Matrix.diagonal σ_sqrt * Vᵀ
  let W_orth : Matrix Ω Ω ℝ := U * Vᵀ
  have hL_symm : L_sqrtᵀ = L_sqrt := by
    simp only [L_sqrt, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hR_symm : R_sqrtᵀ = R_sqrt := by
    simp only [R_sqrt, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hR_abs_symm : R_absᵀ = R_abs := by
    simp only [R_abs, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hL_sq : L_sqrt * L_sqrt = L_abs := by
    simp only [L_sqrt, L_abs, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU_left, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal σ_sqrt), Matrix.diagonal_mul_diagonal, hσ_sqrt_sq]
  have hR_sq : R_sqrt * R_sqrt = R_abs := by
    simp only [R_sqrt, R_abs, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV_left, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal σ_sqrt), Matrix.diagonal_mul_diagonal, hσ_sqrt_sq]
  have hfac : L_sqrt * W_orth * R_sqrt = B := by
    simp only [L_sqrt, R_sqrt, W_orth, hB_svd, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU_left,
      Matrix.one_mul, ← Matrix.mul_assoc Vᵀ V, hV_left,
      ← Matrix.mul_assoc (Matrix.diagonal σ_sqrt), Matrix.diagonal_mul_diagonal, hσ_sqrt_sq]
  have hW_orth : W_orthᵀ * W_orth = 1 := by
    simp only [W_orth, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ U, hU_left, Matrix.one_mul, hV_right]
  have hW_orth_right : W_orth * W_orthᵀ = 1 := mul_eq_one_comm.mp hW_orth
  have hR_fix (d : Ω → ℝ) (hd : ∀ j, σ j = 1 → d j = 1) :
      (V * Matrix.diagonal d * Vᵀ) *ᵥ w = w := by
    have h1 : Matrix.diagonal d *ᵥ (Vᵀ *ᵥ w) = Vᵀ *ᵥ w := by
      ext j; simp only [Matrix.mulVec_diagonal]
      by_cases hj : (Vᵀ *ᵥ w) j = 0 <;> [simp [hj]; simp [hd j (hdiag_Vw j hj)]]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1,
      Matrix.mulVec_mulVec, hV_right, Matrix.one_mulVec]
  have hR_sqrt_w : R_sqrt *ᵥ w = w := hR_fix σ_sqrt fun j hj ↦ by simp [σ_sqrt, hj]
  have hR_abs_w : R_abs *ᵥ w = w := hR_fix σ fun _ hj ↦ hj
  have hL_sqrt_w : L_sqrt *ᵥ w = w := by
    have h1 : Matrix.diagonal σ_sqrt *ᵥ (Uᵀ *ᵥ w) = Uᵀ *ᵥ w := by
      rw [hUt_eq_Vt]; ext j; simp only [Matrix.mulVec_diagonal]
      by_cases hj : (Vᵀ *ᵥ w) j = 0 <;> [simp [hj]; simp [σ_sqrt, hdiag_Vw j hj]]
    rw [show L_sqrt = U * (Matrix.diagonal σ_sqrt * Uᵀ) from Matrix.mul_assoc ..,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec, hU_right,
      Matrix.one_mulVec]
  have hww : dotProduct w w = 1 := by simpa [dotProduct, sq] using hw_norm
  have hR_quad (x : Ω → ℝ) :
      dotProduct x (R_abs *ᵥ x) ≤ (1 - lam) * (dotProduct w x) ^ 2 + lam * dotProduct x x := by
    let a := dotProduct w x; let y := x - a • w
    have hwy : dotProduct w y = 0 := by
      simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hww, mul_one, a, sub_self]
    have hx_norm : dotProduct x x = a ^ 2 + dotProduct y y := by
      conv_lhs => rw [show x = a • w + y by simp [y]]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, hww, hwy, dotProduct_comm y w, hwy]
      simp only [smul_eq_mul]; ring
    have hx_quad : dotProduct x (R_abs *ᵥ x) = a ^ 2 + dotProduct y (R_abs *ᵥ y) := by
      conv_lhs => rw [show x = a • w + y by simp [y]]
      have hwy' : dotProduct w (R_abs *ᵥ y) = 0 := by
        rw [dotProduct_mulVec_symm hR_abs_symm, hR_abs_w, hwy]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hR_abs_w, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
        hww, hwy', dotProduct_comm y w, hwy]
      simp only [smul_eq_mul]; ring
    let z := Vᵀ *ᵥ y
    have hzz : dotProduct z z = dotProduct y y :=
      dotProduct_orth_mulVec (by rw [Matrix.transpose_transpose]; exact hV_right) y y
    have hy_abs : dotProduct y (R_abs *ᵥ y) = ∑ j : Ω, σ j * (z j) ^ 2 := by
      rw [show dotProduct y (R_abs *ᵥ y) = dotProduct z (Matrix.diagonal σ *ᵥ z) from by
        simp only [R_abs, z, ← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]]
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact sum_congr rfl fun _ _ ↦ by ring
    have hBy_norm : dotProduct (B *ᵥ y) (B *ᵥ y) = ∑ j : Ω, (σ j) ^ 2 * (z j) ^ 2 := by
      rw [show B *ᵥ y = U *ᵥ (Matrix.diagonal σ *ᵥ z) from by
        simp only [hB_svd, z, ← Matrix.mulVec_mulVec], dotProduct_orth_mulVec hU_left]
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact sum_congr rfl fun _ _ ↦ by ring
    have hy_le : dotProduct y (R_abs *ᵥ y) ≤ lam * dotProduct y y := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j : Ω ↦ σ j * z j) (fun j : Ω ↦ z j)
      rw [show (∑ j : Ω, σ j * z j * z j) = dotProduct y (R_abs *ᵥ y) from by
            rw [hy_abs]; exact sum_congr rfl fun _ _ ↦ by ring,
          show (∑ j : Ω, (σ j * z j) ^ 2) = dotProduct (B *ᵥ y) (B *ᵥ y) from by
            rw [hBy_norm]; exact sum_congr rfl fun _ _ ↦ by ring,
          show (∑ j : Ω, (z j) ^ 2) = dotProduct y y from by rw [← hzz]; simp [dotProduct, sq]]
        at hcs
      exact le_of_sq_le_sq ((hcs.trans (mul_le_mul_of_nonneg_right (hB_gap y hwy)
        (dotProduct_self_nonneg y))).trans_eq (by ring))
        (mul_nonneg hlam0 (dotProduct_self_nonneg y))
    rw [hx_quad]; nlinarith
  have hW_w : W_orth *ᵥ w = w := by
    dsimp only [W_orth]
    rw [← Matrix.mulVec_mulVec, ← hUt_eq_Vt, Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
  have hL_eq_conj : L_abs = W_orth * R_abs * W_orthᵀ := by
    simp only [L_abs, R_abs, W_orth, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV_left, Matrix.one_mul]
  have hL_quad (x : Ω → ℝ) :
      dotProduct x (L_abs *ᵥ x) ≤ (1 - lam) * (dotProduct w x) ^ 2 + lam * dotProduct x x := by
    have hRx := hR_quad (W_orthᵀ *ᵥ x)
    have h1 : dotProduct (W_orthᵀ *ᵥ x) (R_abs *ᵥ (W_orthᵀ *ᵥ x)) = dotProduct x (L_abs *ᵥ x) := by
      simp only [hL_eq_conj, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec x, ← Matrix.mulVec_transpose]
    have h2 : dotProduct w (W_orthᵀ *ᵥ x) = dotProduct w x := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hW_w]
    have h3 : dotProduct (W_orthᵀ *ᵥ x) (W_orthᵀ *ᵥ x) = dotProduct x x :=
      dotProduct_orth_mulVec (by rw [Matrix.transpose_transpose]; exact hW_orth_right) x x
    rwa [h1, h2, h3] at hRx
  exact ⟨L_abs, L_sqrt, R_abs, R_sqrt, W_orth, hL_symm, hR_symm, hL_sq, hR_sq, hfac, hW_orth,
    hL_sqrt_w, hR_sqrt_w, hR_quad, hL_quad⟩

private def chainMatrixHom {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Matrix Ω Ω ℝ) (d : Ω → ℝ) : ℕ → Matrix Ω Ω ℝ
  | 0 => Matrix.diagonal d
  | m + 1 => Matrix.diagonal d * B * chainMatrixHom B d m

private def nonrevFactoredChainHom {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (R_sqrt L_sqrt W_orth : Matrix Ω Ω ℝ) (d : Ω → ℝ) : ℕ → Matrix Ω Ω ℝ
  | 0 => R_sqrt * Matrix.diagonal d * L_sqrt
  | m + 1 => (R_sqrt * Matrix.diagonal d * L_sqrt) * W_orth *
      nonrevFactoredChainHom R_sqrt L_sqrt W_orth d m

private lemma mul_chainMatrixHom_mul {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {B R_sqrt L_sqrt W_orth : Matrix Ω Ω ℝ} (hfac : L_sqrt * W_orth * R_sqrt = B) (d : Ω → ℝ) :
    ∀ m : ℕ, R_sqrt * chainMatrixHom B d m * L_sqrt =
      nonrevFactoredChainHom R_sqrt L_sqrt W_orth d m
  | 0 => rfl
  | m + 1 => by
      dsimp only [chainMatrixHom, nonrevFactoredChainHom]
      rw [← mul_chainMatrixHom_mul hfac d m, ← hfac]; simp only [Matrix.mul_assoc]

private lemma dotProduct_nonrevFactoredChainHom_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {R_sqrt L_sqrt W_orth : Matrix Ω Ω ℝ} (hW : W_orthᵀ * W_orth = 1) {d : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hstep : ∀ x : Ω → ℝ,
      dotProduct ((R_sqrt * Matrix.diagonal d * L_sqrt) *ᵥ x)
        ((R_sqrt * Matrix.diagonal d * L_sqrt) *ᵥ x) ≤ C ^ 2 * dotProduct x x) :
    ∀ (m : ℕ) (x : Ω → ℝ),
      dotProduct (nonrevFactoredChainHom R_sqrt L_sqrt W_orth d m *ᵥ x)
        (nonrevFactoredChainHom R_sqrt L_sqrt W_orth d m *ᵥ x) ≤
        (C ^ (m + 1)) ^ 2 * dotProduct x x
  | 0, x => by dsimp only [nonrevFactoredChainHom]; simpa using hstep x
  | m + 1, x => by
      let tail := nonrevFactoredChainHom R_sqrt L_sqrt W_orth d m
      rw [show nonrevFactoredChainHom R_sqrt L_sqrt W_orth d (m + 1) *ᵥ x =
          (R_sqrt * Matrix.diagonal d * L_sqrt) *ᵥ (W_orth *ᵥ (tail *ᵥ x)) from by
        dsimp only [nonrevFactoredChainHom, tail]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]]
      have h1 := hstep (W_orth *ᵥ (tail *ᵥ x))
      rw [dotProduct_orth_mulVec hW] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left
        (dotProduct_nonrevFactoredChainHom_le hW hC hstep m x) (sq_nonneg C))).trans_eq
        (by rw [pow_succ' C (m + 1)]; ring)

private lemma chainMatrixHom_mulVec_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Matrix Ω Ω ℝ) (w d : Ω → ℝ) :
    ∀ (m : ℕ) (s : Ω),
      (chainMatrixHom B d m *ᵥ w) s =
        ∑ p : Fin (m + 1) → Ω, if p 0 = s then
          (∏ i : Fin m, B (p i.castSucc) (p i.succ)) * w (p (Fin.last m)) *
            ∏ i : Fin (m + 1), d (p i) else 0
  | 0, s => by
      have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Ω)
        (fun p : Fin 1 → Ω ↦ if p 0 = s then w (p 0) * d (p 0) else 0)
        (fun x : Ω ↦ if x = s then w x * d x else 0) (fun _ ↦ rfl)
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, one_mul, mul_one, Fin.last_zero]
      rw [heq]; dsimp only [chainMatrixHom]; simp [Matrix.mulVec_diagonal, mul_comm]
  | m + 1, s => by
      have hih := chainMatrixHom_mulVec_eq_sum B w d m
      dsimp only [chainMatrixHom]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
        show (∑ t : Ω, B s t * (chainMatrixHom B d m *ᵥ w) t) =
            ∑ q : Fin (m + 1) → Ω, B s (q 0) * ((∏ i : Fin m, B (q i.castSucc) (q i.succ)) *
              w (q (Fin.last m)) * ∏ i : Fin (m + 1), d (q i)) from by
          simp_rw [hih, mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ by
            simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte],
        mul_sum]
      symm
      rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Ω)).symm _
        (fun x : Ω × (Fin (m + 1) → Ω) ↦ if x.1 = s then
          (B x.1 (x.2 0) * ∏ i : Fin m, B (x.2 i.castSucc) (x.2 i.succ)) *
            w (x.2 (Fin.last m)) * (d x.1 * ∏ i : Fin (m + 1), d (x.2 i)) else 0)
        (fun p ↦ by
          simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
            Fin.succ_zero_eq_one, Fin.castSucc_succ, Fin.tail, Fin.succ_last]),
        Fintype.sum_prod_type, sum_comm]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      exact sum_congr rfl fun _ _ ↦ by ring

private lemma symmetrizedMarkov_mul_apply {Ω : Type*} [Fintype Ω] {π : Ω → ℝ}
    (hπ : ∀ x : Ω, 0 < π x) (A C : Matrix Ω Ω ℝ) :
    Matrix.symmetrizedMarkov (A * C) π =
      Matrix.symmetrizedMarkov A π * Matrix.symmetrizedMarkov C π := by
  ext x y
  simp only [Matrix.symmetrizedMarkov_apply, Matrix.mul_apply, mul_sum, sum_div]
  refine sum_congr rfl fun z _ ↦ ?_
  have hsz : √(π z) ≠ 0 := (Real.sqrt_pos.mpr (hπ z)).ne'
  field_simp [hsz]

private lemma secondEigenvalue_multRev_nonneg_and_gap {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nontrivial Ω] {π : Ω → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_pos : ∀ x : Ω, 0 < π x) {Q : Matrix Ω Ω ℝ} (hQ : ProbabilityTheory.IsStochasticMatrix Q)
    (hstatQ : ProbabilityTheory.IsStationaryMeasure Q π) :
    let M : Matrix Ω Ω ℝ := ProbabilityTheory.weightedAdjoint π Q * Q
    let B : Matrix Ω Ω ℝ := Matrix.symmetrizedMarkov Q π
    0 ≤ M.secondEigenvalue ∧
      ∀ y : Ω → ℝ, dotProduct (fun x ↦ √(π x)) y = 0 →
        dotProduct (B *ᵥ y) (B *ᵥ y) ≤ M.secondEigenvalue * dotProduct y y := by
  intro M B
  have hQ_adj : ProbabilityTheory.IsStochasticMatrix (ProbabilityTheory.weightedAdjoint π Q) :=
    ProbabilityTheory.isStochasticMatrix_weightedAdjoint hQ hstatQ hπ_pos
  have hM_stoch : ProbabilityTheory.IsStochasticMatrix M := hQ_adj.mul hQ
  have hπ_ne : ∀ x : Ω, π x ≠ 0 := fun x ↦ (hπ_pos x).ne'
  have hM_rev : ProbabilityTheory.IsReversibleMeasure M π := by
    rw [ProbabilityTheory.isReversibleMeasure_iff_weightedAdjoint_eq hπ_pos]
    dsimp only [M]
    rw [ProbabilityTheory.weightedAdjoint_mul hπ_ne,
      ProbabilityTheory.weightedAdjoint_involutive hπ_ne]
  have hsymmM : Matrix.symmetrizedMarkov M π = Bᵀ * B := by
    dsimp only [M, B]
    rw [symmetrizedMarkov_mul_apply hπ_pos,
      ProbabilityTheory.symmetrizedMarkov_weightedAdjoint hπ_pos]
  have hspec_nn : ∀ r ∈ spectrum ℝ M, 0 ≤ r := by
    intro r hr
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hM_stoch hM_rev hπ_prob hπ_pos,
      Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, prod_eq_zero_iff, sub_eq_zero] at hr
    rcases hr with rfl | ⟨j, _, hrj⟩
    · exact zero_le_one
    · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hrj
      subst hrj
      let u := (Matrix.meanZeroEigenvectorBasis hM_stoch hM_rev hπ_pos j : EuclideanSpace ℝ Ω)
      have heig := Matrix.mulVec_meanZeroEigenvectorBasis hM_stoch hM_rev hπ_pos j
      rw [hsymmM] at heig
      have hdot : dotProduct u.ofLp ((Bᵀ * B) *ᵥ u.ofLp) =
          Matrix.meanZeroEigenvalues hM_stoch hM_rev hπ_pos j * dotProduct u.ofLp u.ofLp := by
        rw [heig, dotProduct_smul, smul_eq_mul]
      have hlhs : 0 ≤ dotProduct u.ofLp ((Bᵀ * B) *ᵥ u.ofLp) := by
        rw [← dotProduct_transpose_mul_mulVec]
        exact dotProduct_self_nonneg (B *ᵥ u.ofLp)
      have hnorm1 : dotProduct u.ofLp u.ofLp = 1 := by
        have hu1 : ‖u‖ = 1 :=
          (Matrix.meanZeroEigenvectorBasis hM_stoch hM_rev hπ_pos).orthonormal.norm_eq_one j
        have hsq : ‖u‖ ^ 2 = dotProduct u.ofLp u.ofLp := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        nlinarith
      rw [hnorm1, mul_one] at hdot; linarith
  have hM_eq_abs : M.secondEigenvalue = M.secondEigenvalueAbs :=
    (Matrix.secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg hM_stoch hM_rev
      hπ_prob hπ_pos hspec_nn).symm
  refine ⟨hM_eq_abs ▸ Matrix.secondEigenvalueAbs_nonneg M, fun y hwy ↦ ?_⟩
  let v : EuclideanSpace ℝ Ω := WithLp.toLp 2 y
  have hv_mem : v ∈ Matrix.meanZeroSubmodule π := by
    rw [Matrix.mem_meanZeroSubmodule_iff_sum]; simpa [v, dotProduct] using hwy
  have hpow1 := Matrix.norm_sq_symmetrizedMarkov_pow_le hM_stoch hM_rev hπ_prob hπ_pos 1 hv_mem
  simp only [pow_one, Nat.mul_one] at hpow1
  have hnorm_le : ‖(Matrix.symmetrizedMarkov M π).toEuclideanLin v‖ ≤
      M.secondEigenvalueAbs * ‖v‖ :=
    le_of_sq_le_sq (hpow1.trans_eq (mul_pow _ _ 2).symm)
      (mul_nonneg (Matrix.secondEigenvalueAbs_nonneg M) (norm_nonneg v))
  have hBy_eq : dotProduct (B *ᵥ y) (B *ᵥ y) =
      ⟪v, (Matrix.symmetrizedMarkov M π).toEuclideanLin v⟫ := by
    rw [hsymmM, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, dotProduct_comm ((Bᵀ * B) *ᵥ v.ofLp), WithLp.ofLp_toLp,
      ← dotProduct_transpose_mul_mulVec]
  have hv_sq : ‖v‖ ^ 2 = dotProduct y y := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hBy_eq, hM_eq_abs]
  calc ⟪v, (Matrix.symmetrizedMarkov M π).toEuclideanLin v⟫
      ≤ ‖v‖ * ‖(Matrix.symmetrizedMarkov M π).toEuclideanLin v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (M.secondEigenvalueAbs * ‖v‖) := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg v)
    _ = M.secondEigenvalueAbs * dotProduct y y := by rw [← hv_sq]; ring

private lemma nonreversible_single_chain_mgf_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nontrivial Ω] {π : Ω → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_pos : ∀ x : Ω, 0 < π x) {Q : Matrix Ω Ω ℝ} (hQ : ProbabilityTheory.IsStochasticMatrix Q)
    (hstatQ : ProbabilityTheory.IsStationaryMeasure Q π)
    {g : Ω → ℝ} (hg_mean : ∑ x : Ω, π x * g x = 0) (hg_bdd : ∀ x : Ω, |g x| ≤ 1)
    {r : ℝ} (hr_nn : 0 ≤ r)
    (hr_lt : 5 * r < 1 - (ProbabilityTheory.weightedAdjoint π Q * Q).secondEigenvalue) (m : ℕ) :
    ∑ q : Fin (m + 1) → Ω,
      (π (q 0) * ∏ i : Fin m, Q (q i.castSucc) (q i.succ)) *
        Real.exp (r * ∑ i : Fin (m + 1), g (q i)) ≤
      Real.exp (2 * ((m + 1 : ℕ) : ℝ) * (∑ x : Ω, π x * (g x) ^ 2) * r ^ 2 /
        (1 - (ProbabilityTheory.weightedAdjoint π Q * Q).secondEigenvalue - 5 * r)) := by
  let M : Matrix Ω Ω ℝ := ProbabilityTheory.weightedAdjoint π Q * Q
  let B : Matrix Ω Ω ℝ := Matrix.symmetrizedMarkov Q π
  let w : Ω → ℝ := fun x ↦ √(π x)
  have hw_pos : ∀ x : Ω, 0 < w x := fun x ↦ Real.sqrt_pos.mpr (hπ_pos x)
  have hw_sq : ∀ x : Ω, (w x) ^ 2 = π x := fun x ↦ Real.sq_sqrt (hπ_pos x).le
  have hw_norm : ∑ x : Ω, (w x) ^ 2 = 1 := by simp_rw [hw_sq]; exact hπ_prob.sum_eq_one
  have hww : dotProduct w w = 1 := by simpa [dotProduct, sq] using hw_norm
  obtain ⟨hM_nn, hM_gap⟩ := secondEigenvalue_multRev_nonneg_and_gap hπ_prob hπ_pos hQ hstatQ
  let lam : ℝ := Real.sqrt M.secondEigenvalue
  have hlam0 : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam_sq : lam ^ 2 = M.secondEigenvalue := Real.sq_sqrt hM_nn
  have hlam1 : lam < 1 := by nlinarith [show lam ^ 2 < 1 by linarith]
  have hB_w : B *ᵥ w = w := Matrix.symmetrizedMarkov_mulVec_sqrt hQ hπ_pos
  have hBt_w : Bᵀ *ᵥ w = w := by
    have hQ_adj := ProbabilityTheory.isStochasticMatrix_weightedAdjoint hQ hstatQ hπ_pos
    rw [← ProbabilityTheory.symmetrizedMarkov_weightedAdjoint hπ_pos Q]
    exact Matrix.symmetrizedMarkov_mulVec_sqrt hQ_adj hπ_pos
  have hB_gap : ∀ y : Ω → ℝ, dotProduct w y = 0 →
      dotProduct (B *ᵥ y) (B *ᵥ y) ≤ lam ^ 2 * dotProduct y y := fun y hy ↦ by
    rw [hlam_sq]; exact hM_gap y hy
  obtain ⟨L_abs, L_sqrt, R_abs, R_sqrt, W_orth, hLs, hRs, hL_sq, hR_sq, hfac, hW_orth,
    hL_w, hR_w, hR_quad, hL_quad⟩ := svd_decomp_of_gap hB_w hBt_w hw_norm hlam0 hB_gap
  have hmean_w : ∑ s : Ω, (w s) ^ 2 * g s = 0 := by simp_rw [hw_sq]; exact hg_mean
  have hσ_w : ∑ s : Ω, (w s) ^ 2 * (g s) ^ 2 = ∑ x : Ω, π x * (g x) ^ 2 := by simp_rw [hw_sq]
  have ht_lam : 5 * r < 1 - lam ^ 2 := by rwa [hlam_sq]
  let δ : ℝ := 2 * (∑ s : Ω, (w s) ^ 2 * (g s) ^ 2) * r ^ 2 / (1 - lam ^ 2 - 5 * r)
  let C : ℝ := Real.exp δ
  let d : Ω → ℝ := fun s ↦ Real.exp (r * g s)
  let D_half : Matrix Ω Ω ℝ := Matrix.diagonal (fun s ↦ Real.exp (r * g s / 2))
  have hstep (x : Ω → ℝ) :
      dotProduct ((R_sqrt * Matrix.diagonal d * L_sqrt) *ᵥ x)
        ((R_sqrt * Matrix.diagonal d * L_sqrt) *ᵥ x) ≤ C ^ 2 * dotProduct x x := by
    have hd_eq : Matrix.diagonal d = D_half * D_half := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext s; dsimp only [d]; rw [← Real.exp_add]; congr 1; ring
    have hR_half (y : Ω → ℝ) :
        dotProduct ((R_sqrt * D_half) *ᵥ y) ((R_sqrt * D_half) *ᵥ y) ≤ C * dotProduct y y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
        Matrix.diagonal_transpose, hRs, show (D_half * R_sqrt) *ᵥ ((R_sqrt * D_half) *ᵥ y) =
          (D_half * R_abs * D_half) *ᵥ y from by
          rw [← hR_sq]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc], dotProduct_comm]
      exact schur_one_step_quad_le hlam0 hlam1 hw_norm hR_quad hmean_w hg_bdd hr_nn ht_lam y
    have hLt_half (y : Ω → ℝ) :
        dotProduct ((D_half * L_sqrt)ᵀ *ᵥ y) ((D_half * L_sqrt)ᵀ *ᵥ y) ≤ C * dotProduct y y := by
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hLs, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.diagonal_transpose, hLs,
        show (D_half * L_sqrt) *ᵥ ((L_sqrt * D_half) *ᵥ y) =
          (D_half * L_abs * D_half) *ᵥ y from by
          rw [← hL_sq]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc], dotProduct_comm]
      exact schur_one_step_quad_le hlam0 hlam1 hw_norm hL_quad hmean_w hg_bdd hr_nn ht_lam y
    have hL_half := mulVec_norm_sq_of_transpose_bound (Real.exp_pos δ).le hLt_half
    rw [hd_eq, show (R_sqrt * (D_half * D_half) * L_sqrt) *ᵥ x =
        (R_sqrt * D_half) *ᵥ ((D_half * L_sqrt) *ᵥ x) by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]]
    exact ((hR_half _).trans
      (mul_le_mul_of_nonneg_left (hL_half x) (Real.exp_pos δ).le)).trans_eq (by ring)
  have hprod_B (n : ℕ) : ∀ q : Fin (n + 1) → Ω,
      (∏ i : Fin n, B (q i.castSucc) (q i.succ)) =
        (∏ i : Fin n, Q (q i.castSucc) (q i.succ)) * (w (q 0) / w (q (Fin.last n))) := by
    induction n with
    | zero => intro q; simp [div_self (hw_pos (q 0)).ne']
    | succ n ih =>
        intro q
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hih := ih (fun i ↦ q i.castSucc)
        simp only [Fin.succ_castSucc] at hih ⊢
        rw [hih]
        simp only [B, w, Matrix.symmetrizedMarkov_apply, Fin.castSucc_zero, Fin.succ_last]
        field_simp [(Real.sqrt_pos.mpr (hπ_pos (q (Fin.last n).castSucc))).ne',
          (Real.sqrt_pos.mpr (hπ_pos (q (Fin.last n.succ)))).ne']
  have hpath_eq :
      ∑ q : Fin (m + 1) → Ω,
        (π (q 0) * ∏ i : Fin m, Q (q i.castSucc) (q i.succ)) *
          Real.exp (r * ∑ i : Fin (m + 1), g (q i)) =
        dotProduct w (chainMatrixHom B d m *ᵥ w) := by
    simp only [dotProduct, chainMatrixHom_mulVec_eq_sum B w d m, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [hprod_B m q, Real.exp_sum]
    have hlast : w (q (Fin.last m)) ≠ 0 := (hw_pos (q (Fin.last m))).ne'
    rw [(hw_sq (q 0)).symm]
    dsimp only [d]; field_simp [hlast]
  have hsand : dotProduct w (chainMatrixHom B d m *ᵥ w) =
      dotProduct w (nonrevFactoredChainHom R_sqrt L_sqrt W_orth d m *ᵥ w) := by
    rw [← mul_chainMatrixHom_mul hfac d m]
    calc dotProduct w (chainMatrixHom B d m *ᵥ w)
        = dotProduct (R_sqrt *ᵥ w) (chainMatrixHom B d m *ᵥ (L_sqrt *ᵥ w)) := by rw [hR_w, hL_w]
      _ = dotProduct w ((R_sqrt * chainMatrixHom B d m * L_sqrt) *ᵥ w) := by
          rw [← dotProduct_mulVec_symm hRs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hnorm := dotProduct_nonrevFactoredChainHom_le hW_orth (Real.exp_pos δ).le hstep m w
  rw [hww, mul_one] at hnorm
  have hdot_le : dotProduct w (nonrevFactoredChainHom R_sqrt L_sqrt W_orth d m *ᵥ w) ≤
      C ^ (m + 1) :=
    calc _ ≤ |dotProduct w _| := le_abs_self _
      _ ≤ Real.sqrt (dotProduct w w) * Real.sqrt _ := abs_dotProduct_le_sqrt _ _
      _ ≤ 1 * Real.sqrt ((C ^ (m + 1)) ^ 2) := by
          rw [hww, Real.sqrt_one]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) zero_le_one
      _ = C ^ (m + 1) := by
          rw [one_mul, Real.sqrt_sq (pow_nonneg (Real.exp_pos δ).le (m + 1))]
  rw [hpath_eq, hsand]
  refine hdot_le.trans_eq ?_
  dsimp only [C, δ]
  rw [← Real.exp_nat_mul, hσ_w, hlam_sq]
  congr 1; ring

/-! #### 3.3. Markov path marginalization and modulo-$k$ subchain splitting -/

private noncomputable def pathExpect {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) (P : Matrix Ω Ω ℝ) (N : ℕ) (F : (Fin (N + 1) → Ω) → ℝ) : ℝ :=
  ∑ p : Fin (N + 1) → Ω, (π (p 0) * ∏ t : Fin N, P (p t.castSucc) (p t.succ)) * F p

private lemma pathExpect_congr_len {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) (P : Matrix Ω Ω ℝ) {M₁ M₂ : ℕ} (hM : M₁ = M₂)
    {F₁ : (Fin (M₁ + 1) → Ω) → ℝ} {F₂ : (Fin (M₂ + 1) → Ω) → ℝ}
    (hF : ∀ p : Fin (M₂ + 1) → Ω, F₁ (fun i ↦ p ⟨i.1, by omega⟩) = F₂ p) :
    pathExpect π P M₁ F₁ = pathExpect π P M₂ F₂ := by
  subst hM
  exact sum_congr rfl fun p _ ↦ by rw [← hF p]

private lemma pathExpect_castSucc {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) {P : Matrix Ω Ω ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    (N : ℕ) (F : (Fin (N + 1) → Ω) → ℝ) :
    pathExpect π P (N + 1) (fun p ↦ F (fun i ↦ p i.castSucc)) = pathExpect π P N F := by
  dsimp only [pathExpect]
  rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (N + 2) ↦ Ω)).symm _
    (fun x : Ω × (Fin (N + 1) → Ω) ↦
      ((π (x.2 0) * ∏ t : Fin N, P (x.2 t.castSucc) (x.2 t.succ)) * F x.2) *
        P (x.2 (Fin.last N)) x.1)
    (fun p ↦ by
      simp only [Fin.snocEquiv_symm_apply, Fin.prod_univ_castSucc, Fin.init_def,
        Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
      ring),
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_
  dsimp only
  rw [← mul_sum, hP.row_sum, mul_one]

private lemma pathExpect_const_one {Ω : Type*} [Fintype Ω]
    {π : Ω → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    {P : Matrix Ω Ω ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) :
    ∀ N : ℕ, pathExpect π P N (fun _ ↦ 1) = 1
  | 0 => by
      simp only [pathExpect, Fin.prod_univ_zero, mul_one]
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Ω) (fun p : Fin 1 → Ω ↦ π (p 0)) π
        (fun _ ↦ rfl)]
      exact hπ_prob.sum_eq_one
  | N + 1 => (pathExpect_castSucc π hP N (fun _ ↦ 1)).trans (pathExpect_const_one hπ_prob hP N)

private lemma pathExpect_drop_right {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) {P : Matrix Ω Ω ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    (N : ℕ) : ∀ (r : ℕ) (F : (Fin (N + 1) → Ω) → ℝ),
      pathExpect π P (N + r) (fun p ↦ F (fun i ↦ p ⟨i.1, by omega⟩)) = pathExpect π P N F
  | 0, _ => rfl
  | r + 1, F =>
      (pathExpect_congr_len π P (show N + (r + 1) = (N + r) + 1 by omega)
        (F₂ := fun p ↦ (fun q : Fin (N + r + 1) → Ω ↦ F (fun i ↦ q ⟨i.1, by omega⟩))
          (fun j ↦ p j.castSucc)) (fun _ ↦ rfl)).trans <|
        (pathExpect_castSucc π hP (N + r) _).trans (pathExpect_drop_right π hP N r F)

private lemma pathExpect_succ {Ω : Type*} [Fintype Ω]
    {π : Ω → ℝ} {P : Matrix Ω Ω ℝ} (hstat : ProbabilityTheory.IsStationaryMeasure P π)
    (N : ℕ) (F : (Fin (N + 1) → Ω) → ℝ) :
    pathExpect π P (N + 1) (fun p ↦ F (fun i ↦ p i.succ)) = pathExpect π P N F := by
  dsimp only [pathExpect]
  rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 2) ↦ Ω)).symm _
    (fun x : Ω × (Fin (N + 1) → Ω) ↦
      (π x.1 * P x.1 (x.2 0)) *
        ((∏ t : Fin N, P (x.2 t.castSucc) (x.2 t.succ)) * F x.2))
    (fun p ↦ by
      simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
        Fin.succ_zero_eq_one, Fin.castSucc_succ, Fin.tail_def]
      ring),
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_
  dsimp only
  rw [← sum_mul]
  have h0 : ∑ x : Ω, π x * P x (q 0) = π (q 0) := by
    have := congrFun ((ProbabilityTheory.isStationaryMeasure_iff P π).mp hstat) (q 0)
    simpa [Matrix.vecMul, dotProduct] using this
  rw [h0, mul_assoc]

private lemma pathExpect_drop_left {Ω : Type*} [Fintype Ω]
    {π : Ω → ℝ} {P : Matrix Ω Ω ℝ} (hstat : ProbabilityTheory.IsStationaryMeasure P π) :
    ∀ (a N : ℕ) (F : (Fin (N + 1) → Ω) → ℝ),
      pathExpect π P (a + N) (fun p ↦ F (fun i ↦ p ⟨a + i.1, by omega⟩)) = pathExpect π P N F
  | 0, N, F => pathExpect_congr_len π P (Nat.zero_add N) (fun p ↦ by
      congr 1; ext i; simp)
  | a + 1, N, F =>
      (pathExpect_congr_len π P (show a + 1 + N = (a + N) + 1 by omega)
        (F₂ := fun p ↦ (fun q : Fin (a + N + 1) → Ω ↦ F (fun i ↦ q ⟨a + i.1, by omega⟩))
          (fun j ↦ p j.succ))
        (fun p ↦ by
          dsimp only
          congr 1; ext i; congr 1
          simp only [Fin.ext_iff, Fin.val_succ]; omega)).trans <|
        (pathExpect_succ hstat (a + N) _).trans (pathExpect_drop_left hstat a N F)

private lemma pathExpect_bridge_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (P : Matrix Ω Ω ℝ) (N : ℕ) :
    ∀ (k : ℕ) (Φ : (Fin (N + 1) → Ω) → Ω → ℝ),
      pathExpect π P (N + k) (fun p ↦ Φ (fun i ↦ p ⟨i.1, by omega⟩) (p (Fin.last (N + k)))) =
        ∑ q : Fin (N + 1) → Ω, ∑ y : Ω,
          (π (q 0) * ∏ t : Fin N, P (q t.castSucc) (q t.succ)) *
            (P ^ k) (q (Fin.last N)) y * Φ q y
  | 0, Φ => by
      simp only [Nat.add_zero, pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      dsimp only [pathExpect]
      exact sum_congr rfl fun _ _ ↦ by simp [sum_ite_eq]
  | k + 1, Φ => by
      have hlen : pathExpect π P (N + (k + 1))
            (fun p ↦ Φ (fun i ↦ p ⟨i.1, by omega⟩) (p (Fin.last (N + (k + 1))))) =
          pathExpect π P ((N + k) + 1)
            (fun p ↦ Φ (fun i ↦ p ⟨i.1, by omega⟩) (p (Fin.last ((N + k) + 1)))) :=
        pathExpect_congr_len π P (by omega) fun _ ↦ by congr 2
      rw [hlen]
      dsimp only [pathExpect]
      rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (N + k + 2) ↦ Ω)).symm _
        (fun x : Ω × (Fin (N + k + 1) → Ω) ↦
          (π (x.2 0) * ∏ t : Fin (N + k), P (x.2 t.castSucc) (x.2 t.succ)) *
            (P (x.2 (Fin.last (N + k))) x.1 * Φ (fun i ↦ x.2 ⟨i.1, by omega⟩) x.1))
        (fun p ↦ by
          simp only [Fin.snocEquiv_symm_apply, Fin.prod_univ_castSucc, Fin.init_def,
            Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
          have harg : (fun i : Fin (N + 1) ↦
              p (⟨i.1, by omega⟩ : Fin (N + k + 1)).castSucc) =
              (fun i : Fin (N + 1) ↦ p ⟨i.1, by omega⟩) := by
            ext i; congr 1
          rw [harg]; ring),
        Fintype.sum_prod_type]
      dsimp only
      have hih (y : Ω) := pathExpect_bridge_pow π P N k (fun q z ↦ P z y * Φ q y)
      dsimp only [pathExpect] at hih
      simp_rw [hih]
      rw [sum_comm]
      refine sum_congr rfl fun q _ ↦ sum_congr rfl fun y _ ↦ ?_
      rw [pow_succ, Matrix.mul_apply, mul_sum, sum_mul]
      exact sum_congr rfl fun z _ ↦ by ring

private lemma mul_lt_mul_succ {m k : ℕ} (j : Fin (m + 1)) : j.1 * k < m * k + 1 :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_right k (Nat.lt_succ_iff.mp j.2))

private lemma pathExpect_stride {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (P : Matrix Ω Ω ℝ) (k : ℕ) :
    ∀ (m : ℕ) (H : (Fin (m + 1) → Ω) → ℝ),
      pathExpect π P (m * k) (fun p ↦ H (fun j : Fin (m + 1) ↦ p ⟨j.1 * k, mul_lt_mul_succ j⟩)) =
        pathExpect π (P ^ k) m H
  | 0, H =>
      pathExpect_congr_len π P (Nat.zero_mul k) fun p ↦ by
        congr 1; ext j; dsimp only; congr 1; apply Fin.ext; simp
  | m + 1, H => by
      have hstep1 :
          pathExpect π P ((m + 1) * k)
            (fun p ↦ H (fun j : Fin (m + 2) ↦ p ⟨j.1 * k, mul_lt_mul_succ j⟩)) =
          pathExpect π P (m * k + k)
            (fun p ↦ H (Fin.snoc (fun j : Fin (m + 1) ↦
                p ⟨j.1 * k, Nat.lt_of_lt_of_le (mul_lt_mul_succ j) (by omega)⟩)
              (p (Fin.last (m * k + k))))) :=
        pathExpect_congr_len π P (Nat.succ_mul m k) fun p ↦ by
          congr 1; ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [Fin.snoc_last]; congr 1; simp [Fin.ext_iff, Nat.succ_mul]
          · simp [Fin.snoc_castSucc]
      rw [hstep1, pathExpect_bridge_pow π P (m * k) k
        (fun q y ↦ H (Fin.snoc (fun j : Fin (m + 1) ↦ q ⟨j.1 * k, mul_lt_mul_succ j⟩) y))]
      have hswap :
          (∑ q : Fin (m * k + 1) → Ω, ∑ y : Ω,
            (π (q 0) * ∏ t : Fin (m * k), P (q t.castSucc) (q t.succ)) *
              (P ^ k) (q (Fin.last (m * k))) y *
              H (Fin.snoc (fun j : Fin (m + 1) ↦ q ⟨j.1 * k, mul_lt_mul_succ j⟩) y)) =
          ∑ y : Ω, pathExpect π (P ^ k) m
            (fun r ↦ (P ^ k) (r (Fin.last m)) y * H (Fin.snoc r y)) := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← pathExpect_stride π P k m (fun r ↦ (P ^ k) (r (Fin.last m)) y * H (Fin.snoc r y))]
        dsimp only [pathExpect]
        exact sum_congr rfl fun q _ ↦ by dsimp only [Fin.last]; ring
      rw [hswap]
      dsimp only [pathExpect]
      symm
      rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m + 2) ↦ Ω)).symm _
        (fun x : Ω × (Fin (m + 1) → Ω) ↦
          (π (x.2 0) * ∏ t : Fin m, (P ^ k) (x.2 t.castSucc) (x.2 t.succ)) *
            ((P ^ k) (x.2 (Fin.last m)) x.1 * H (Fin.snoc x.2 x.1)))
        (fun p ↦ by
          simp only [Fin.snocEquiv_symm_apply]
          rw [Fin.snoc_init_self p]
          simp only [Fin.prod_univ_castSucc, Fin.init_def, Fin.castSucc_zero, Fin.succ_castSucc,
            Fin.succ_last]
          ring),
        Fintype.sum_prod_type]

/-- Stationary non-reversible Markov chain moment-generating-function bound via modulo-$k$
subchain splitting and singular-value decomposition of the $k$-step symmetrized transition
operator: if $\pi > 0$ is stationary for row-stochastic $P$,
$\gamma = (1 - \lambda_2((P^*)^k P^k)) / k > 0$, $\sum_x \pi(x) g(x) = 0$, and $|g| \le 1$, then
for all $T \in \mathbb{N}$ and $0 < \theta < \gamma / 10$,
$\mathbb{E}_\pi[\exp(\theta \sum_{t=0}^{T-1} g(X_t))] \le
\exp(2 \mathrm{Var}_\pi(g) \frac{T + 1/\gamma}{\gamma} \frac{\theta^2}{1 - 10 \theta / \gamma})$. -/
theorem nonreversible_paulin_modulo_mgf_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {π : Ω → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_pos : ∀ x : Ω, 0 < π x) {P : Matrix Ω Ω ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hstat : ProbabilityTheory.IsStationaryMeasure P π) {k : ℕ} (hk : 0 < k) {γ : ℝ}
    (hγ_pos : 0 < γ)
    (hγ_eq : (1 - ((ProbabilityTheory.weightedAdjoint π P) ^ k * P ^ k).secondEigenvalue) /
      (k : ℝ) = γ)
    {g : Ω → ℝ} (hg_mean : ∑ x : Ω, π x * g x = 0) (hg_bdd : ∀ x : Ω, |g x| ≤ 1)
    (T : ℕ) {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < γ / 10) :
    ∑ p : Fin (T + 1) → Ω,
      (π (p 0) * ∏ t : Fin T, P (p t.castSucc) (p t.succ)) *
        Real.exp (θ * ∑ t : Fin T, g (p t.castSucc)) ≤
      Real.exp (2 * (∑ x : Ω, π x * (g x) ^ 2) * (((T : ℝ) + 1 / γ) / γ) *
        (θ ^ 2 / (1 - 10 * θ / γ))) := by
  by_cases hsub : Subsingleton Ω
  · have : Subsingleton Ω := hsub
    obtain ⟨x₀⟩ := ‹Nonempty Ω›
    have hg0 : ∀ x : Ω, g x = 0 := fun x ↦ by
      rw [Subsingleton.elim x x₀]
      have hsum : ∑ y : Ω, π y * g y = π x₀ * g x₀ := Fintype.sum_subsingleton _ x₀
      rw [hsum] at hg_mean
      exact (mul_eq_zero.mp hg_mean).resolve_left (hπ_pos x₀).ne'
    simp_rw [hg0, sum_const_zero, mul_zero, Real.exp_zero, mul_one, sq, zero_mul, mul_zero]
    have h1 := pathExpect_const_one hπ_prob hP T
    simp only [pathExpect, mul_one] at h1
    rw [h1]; simp
  have : Nontrivial Ω := not_subsingleton_iff_nontrivial.mp hsub
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let Q : Matrix Ω Ω ℝ := P ^ k
  have hQ : ProbabilityTheory.IsStochasticMatrix Q := hP.pow k
  have hstatQ : ProbabilityTheory.IsStationaryMeasure Q π := hstat.pow k
  have hπ_ne : ∀ x : Ω, π x ≠ 0 := fun x ↦ (hπ_pos x).ne'
  have hadj_pow : (ProbabilityTheory.weightedAdjoint π P) ^ k =
      ProbabilityTheory.weightedAdjoint π Q :=
    ProbabilityTheory.weightedAdjoint_pow hπ_ne P k
  have hgapQ : 1 - (ProbabilityTheory.weightedAdjoint π Q * Q).secondEigenvalue = (k : ℝ) * γ := by
    rw [← hadj_pow, ← hγ_eq]; exact (mul_div_cancel₀ _ hk_pos.ne').symm
  have hγ5_pos : 0 < γ - 5 * θ := by linarith
  have hγ10_pos : 0 < γ - 10 * θ := by linarith
  let V_g : ℝ := ∑ x : Ω, π x * (g x) ^ 2
  have hVg_nn : 0 ≤ V_g := sum_nonneg fun x _ ↦ mul_nonneg (hπ_pos x).le (sq_nonneg _)
  let resSet : Fin k → Finset (Fin T) := fun a ↦ univ.filter fun t : Fin T ↦ t.1 % k = a.1
  let n_a : Fin k → ℕ := fun a ↦ (resSet a).card
  let S_a : Fin k → (Fin (T + 1) → Ω) → ℝ :=
    fun a p ↦ ∑ t ∈ resSet a, g (p t.castSucc)
  have hpart_sum (p : Fin (T + 1) → Ω) :
      ∑ a : Fin k, S_a a p = ∑ t : Fin T, g (p t.castSucc) := by
    dsimp only [S_a, resSet]
    have h := Finset.sum_fiberwise_of_maps_to
      (g := fun t : Fin T ↦ (⟨t.1 % k, Nat.mod_lt t.1 hk⟩ : Fin k))
      (f := fun t : Fin T ↦ g (p t.castSucc)) (s := univ) (t := univ) (fun _ _ ↦ mem_univ _)
    simpa [Fin.ext_iff] using h
  have hpart_card : ∑ a : Fin k, n_a a = T := by
    dsimp only [n_a, resSet]
    have h := Finset.sum_fiberwise_of_maps_to
      (g := fun t : Fin T ↦ (⟨t.1 % k, Nat.mod_lt t.1 hk⟩ : Fin k))
      (f := fun _ : Fin T ↦ (1 : ℕ)) (s := univ) (t := univ) (fun _ _ ↦ mem_univ _)
    simpa [Fin.ext_iff] using h
  let E_a : Fin k → ℝ := fun a ↦ 2 * (n_a a : ℝ) * V_g * (k : ℝ) * θ ^ 2 / (γ - 5 * θ)
  let C_a : Fin k → ℝ := fun a ↦ Real.exp (E_a a)
  have hsubchain_mgf (a : Fin k) :
      pathExpect π P T (fun p ↦ Real.exp ((k : ℝ) * θ * S_a a p)) ≤ C_a a := by
    by_cases haT : T ≤ a.1
    · have hempty : resSet a = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        simp only [resSet, mem_filter, mem_univ, true_and] at ht
        have ht_lt : t.1 < a.1 := lt_of_lt_of_le t.2 haT
        have hmod : t.1 % k = t.1 := Nat.mod_eq_of_lt (ht_lt.trans a.2)
        omega
      have hn0 : n_a a = 0 := by simp [n_a, hempty]
      have hS0 : ∀ p, S_a a p = 0 := fun p ↦ by simp [S_a, hempty]
      simp_rw [hS0, mul_zero, Real.exp_zero]
      rw [pathExpect_const_one hπ_prob hP T]
      dsimp only [C_a, E_a]
      rw [hn0, Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul, zero_div, Real.exp_zero]
    · push Not at haT
      let m : ℕ := (T - 1 - a.1) / k
      have hm_bound : a.1 + m * k < T := by
        have h1 : m * k ≤ T - 1 - a.1 := Nat.div_mul_le_self (T - 1 - a.1) k
        omega
      have hij_lt (j : Fin (m + 1)) : a.1 + j.1 * k < T := by
        have hjk : j.1 * k ≤ m * k := Nat.mul_le_mul_right k (Nat.lt_succ_iff.mp j.2)
        omega
      let emb : Fin (m + 1) ↪ Fin T :=
        ⟨fun j ↦ ⟨a.1 + j.1 * k, hij_lt j⟩,
          fun j₁ j₂ h ↦ Fin.ext (Nat.mul_right_cancel hk (Nat.add_left_cancel (Fin.ext_iff.mp h)))⟩
      have hemb_val (j : Fin (m + 1)) : (emb j).1 = a.1 + j.1 * k := rfl
      have hres_eq : resSet a = univ.map emb := by
        ext t
        simp only [resSet, mem_filter, mem_univ, true_and, mem_map, Fin.ext_iff, hemb_val]
        refine ⟨fun ht ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
        · have hdecomp : a.1 + (t.1 / k) * k = t.1 := by
            have := Nat.mod_add_div t.1 k
            rw [ht, mul_comm k (t.1 / k)] at this
            exact this
          have hdiv_le : t.1 / k ≤ m := by
            dsimp only [m]; rw [Nat.le_div_iff_mul_le hk]; omega
          exact ⟨⟨t.1 / k, Nat.lt_succ_of_le hdiv_le⟩, hdecomp⟩
        · rw [← hj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
      have hn_eq : n_a a = m + 1 := by simp [n_a, hres_eq]
      have hSa_eq (p : Fin (T + 1) → Ω) :
          S_a a p = ∑ j : Fin (m + 1), g (p ⟨a.1 + j.1 * k, Nat.lt_succ_of_lt (hij_lt j)⟩) := by
        dsimp only [S_a]; rw [hres_eq, sum_map]; rfl
      simp_rw [hSa_eq]
      let r : ℝ := (k : ℝ) * θ
      have hr_nn : 0 ≤ r := mul_nonneg hk_pos.le hθ_pos.le
      have hr_lt : 5 * r < 1 - (ProbabilityTheory.weightedAdjoint π Q * Q).secondEigenvalue := by
        rw [hgapQ]; dsimp only [r]; nlinarith
      have hpath_red :
          pathExpect π P T (fun p ↦
            Real.exp (r * ∑ j : Fin (m + 1), g (p ⟨a.1 + j.1 * k,
              Nat.lt_succ_of_lt (hij_lt j)⟩))) =
          pathExpect π Q m (fun q ↦ Real.exp (r * ∑ j : Fin (m + 1), g (q j))) := by
        let Hq : (Fin (m + 1) → Ω) → ℝ :=
          fun q ↦ Real.exp (r * ∑ j : Fin (m + 1), g (q j))
        let Fmk : (Fin (m * k + 1) → Ω) → ℝ :=
          fun q' ↦ Hq (fun j : Fin (m + 1) ↦ q' ⟨j.1 * k, mul_lt_mul_succ j⟩)
        let Famk : (Fin (a.1 + m * k + 1) → Ω) → ℝ :=
          fun q ↦ Real.exp (r * ∑ j : Fin (m + 1), g (q ⟨a.1 + j.1 * k,
            Nat.add_lt_add_left (mul_lt_mul_succ j) a.1⟩))
        have hs1 :
            pathExpect π P T (fun p ↦
              Real.exp (r * ∑ j : Fin (m + 1), g (p ⟨a.1 + j.1 * k,
                Nat.lt_succ_of_lt (hij_lt j)⟩))) =
            pathExpect π P ((a.1 + m * k) + (T - (a.1 + m * k)))
              (fun p ↦ Famk (fun i ↦ p ⟨i.1, by omega⟩)) :=
          pathExpect_congr_len π P (by omega) fun _ ↦ rfl
        have hs2 :
            pathExpect π P (a.1 + m * k) Famk =
            pathExpect π P (a.1 + m * k) (fun q ↦ Fmk (fun i ↦ q ⟨a.1 + i.1, by omega⟩)) := rfl
        exact hs1.trans <|
          (pathExpect_drop_right π hP (a.1 + m * k) (T - (a.1 + m * k)) Famk).trans <|
          hs2.trans <| (pathExpect_drop_left hstat a.1 (m * k) Fmk).trans
            (pathExpect_stride π P k m Hq)
      change pathExpect π P T (fun p ↦
          Real.exp (r * ∑ j : Fin (m + 1), g (p ⟨a.1 + j.1 * k,
            Nat.lt_succ_of_lt (hij_lt j)⟩))) ≤ C_a a
      rw [hpath_red]
      refine (nonreversible_single_chain_mgf_bound hπ_prob hπ_pos hQ hstatQ hg_mean hg_bdd hr_nn
        hr_lt m).trans_eq ?_
      dsimp only [C_a, E_a, r, V_g]
      rw [hn_eq, hgapQ]
      congr 1
      have hden : (k : ℝ) * γ - 5 * ((k : ℝ) * θ) = (k : ℝ) * (γ - 5 * θ) := by ring
      rw [hden]
      field_simp [hk_pos.ne', hγ5_pos.ne']
  let E_tot : ℝ := 2 * (T : ℝ) * V_g * θ ^ 2 / (γ - 5 * θ)
  have hcardR : ∑ a : Fin k, (n_a a : ℝ) = (T : ℝ) := by exact_mod_cast hpart_card
  have hE_sum : (∑ a : Fin k, E_a a) * (k : ℝ)⁻¹ = E_tot := by
    rw [sum_mul]
    calc ∑ a : Fin k, E_a a * (k : ℝ)⁻¹
        = ∑ a : Fin k, (n_a a : ℝ) * (2 * V_g * θ ^ 2 / (γ - 5 * θ)) :=
          sum_congr rfl fun a _ ↦ by dsimp only [E_a]; field_simp [hk_pos.ne', hγ5_pos.ne']
      _ = (∑ a : Fin k, (n_a a : ℝ)) * (2 * V_g * θ ^ 2 / (γ - 5 * θ)) := (sum_mul ..).symm
      _ = E_tot := by rw [hcardR]; dsimp only [E_tot]; ring
  have hpt_amgm (p : Fin (T + 1) → Ω) :
      Real.exp (θ * ∑ t : Fin T, g (p t.castSucc)) / Real.exp E_tot ≤
        ∑ a : Fin k, (k : ℝ)⁻¹ * (Real.exp ((k : ℝ) * θ * S_a a p) / C_a a) := by
    let wt : Fin k → ℝ := fun _ ↦ (k : ℝ)⁻¹
    let z : Fin k → ℝ := fun a ↦ Real.exp ((k : ℝ) * θ * S_a a p - E_a a)
    have hwt_nn : ∀ a ∈ (univ : Finset (Fin k)), 0 ≤ wt a := fun _ _ ↦ inv_nonneg.mpr hk_pos.le
    have hwt_sum : ∑ a ∈ (univ : Finset (Fin k)), wt a = 1 := by simp [wt, hk_pos.ne']
    have hz_nn : ∀ a ∈ (univ : Finset (Fin k)), 0 ≤ z a := fun _ _ ↦ (Real.exp_pos _).le
    have hamgm := Real.geom_mean_le_arith_mean_weighted univ wt z hwt_nn hwt_sum hz_nn
    have hlhs : ∏ a : Fin k, (z a) ^ (wt a) =
        Real.exp (θ * ∑ t : Fin T, g (p t.castSucc)) / Real.exp E_tot := by
      have hterm : ∀ a : Fin k, (z a) ^ (wt a) = Real.exp (θ * S_a a p - E_a a * (k : ℝ)⁻¹) :=
        fun a ↦ by dsimp only [z, wt]; rw [← Real.exp_mul]; congr 1; field_simp [hk_pos.ne']
      simp_rw [hterm]
      rw [← Real.exp_sum, sum_sub_distrib, ← mul_sum, hpart_sum p, ← sum_mul, hE_sum,
        Real.exp_sub]
    have hrhs : ∑ a : Fin k, wt a * z a =
        ∑ a : Fin k, (k : ℝ)⁻¹ * (Real.exp ((k : ℝ) * θ * S_a a p) / C_a a) :=
      sum_congr rfl fun a _ ↦ by dsimp only [wt, z, C_a]; rw [Real.exp_sub]
    rwa [hlhs, hrhs] at hamgm
  have hdiv_le_one :
      (∑ p : Fin (T + 1) → Ω,
        (π (p 0) * ∏ t : Fin T, P (p t.castSucc) (p t.succ)) *
          Real.exp (θ * ∑ t : Fin T, g (p t.castSucc))) / Real.exp E_tot ≤ 1 := by
    rw [sum_div]
    calc ∑ p : Fin (T + 1) → Ω,
          ((π (p 0) * ∏ t : Fin T, P (p t.castSucc) (p t.succ)) *
            Real.exp (θ * ∑ t : Fin T, g (p t.castSucc))) / Real.exp E_tot
        = ∑ p : Fin (T + 1) → Ω,
            (π (p 0) * ∏ t : Fin T, P (p t.castSucc) (p t.succ)) *
              (Real.exp (θ * ∑ t : Fin T, g (p t.castSucc)) / Real.exp E_tot) :=
          sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _
      _ ≤ ∑ p : Fin (T + 1) → Ω,
            (π (p 0) * ∏ t : Fin T, P (p t.castSucc) (p t.succ)) *
              ∑ a : Fin k, (k : ℝ)⁻¹ * (Real.exp ((k : ℝ) * θ * S_a a p) / C_a a) :=
          sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpt_amgm p)
            (mul_nonneg (hπ_pos (p 0)).le (prod_nonneg fun _ _ ↦ hP.nonneg _ _))
      _ = ∑ a : Fin k, (k : ℝ)⁻¹ *
            (pathExpect π P T (fun p ↦ Real.exp ((k : ℝ) * θ * S_a a p)) / C_a a) := by
          simp_rw [mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun a _ ↦ ?_
          dsimp only [pathExpect]; rw [sum_div, mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ a : Fin k, (k : ℝ)⁻¹ * (C_a a / C_a a) :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hsubchain_mgf a) (Real.exp_pos _).le)
            (inv_nonneg.mpr hk_pos.le)
      _ = ∑ _a : Fin k, (k : ℝ)⁻¹ :=
          sum_congr rfl fun a _ ↦ by rw [div_self (Real.exp_pos _).ne', mul_one]
      _ = 1 := by simp [hk_pos.ne']
  have hle_Etot :
      ∑ p : Fin (T + 1) → Ω,
        (π (p 0) * ∏ t : Fin T, P (p t.castSucc) (p t.succ)) *
          Real.exp (θ * ∑ t : Fin T, g (p t.castSucc)) ≤ Real.exp E_tot :=
    (div_le_one (Real.exp_pos E_tot)).mp hdiv_le_one
  refine hle_Etot.trans (Real.exp_le_exp.mpr ?_)
  have hrhs_eq :
      2 * V_g * (((T : ℝ) + 1 / γ) / γ) * (θ ^ 2 / (1 - 10 * θ / γ)) =
        2 * ((T : ℝ) + 1 / γ) * V_g * θ ^ 2 / (γ - 10 * θ) := by
    have h1 : 1 - 10 * θ / γ = (γ - 10 * θ) / γ := by field_simp [hγ_pos.ne']
    rw [h1]; field_simp [hγ_pos.ne', hγ10_pos.ne']
  rw [hrhs_eq]
  dsimp only [E_tot]
  refine div_le_div₀ (by positivity) ?_ hγ10_pos (by linarith)
  have h1γ : 0 ≤ 1 / γ := div_nonneg zero_le_one hγ_pos.le
  nlinarith [mul_nonneg hVg_nn (sq_nonneg θ)]

end NonreversiblePaulinMGF

end Papers.arxiv_2506_20325
