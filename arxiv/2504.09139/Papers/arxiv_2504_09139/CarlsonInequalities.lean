module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Exact inequalities and
   optimal recovery by inaccurate information", arXiv:2504.09139,
   https://arxiv.org/abs/2504.09139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09139.FourierOperators
public import Papers.arxiv_2504_09139.GeneralResult
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exact Carlson-Type Inequalities, Boundary-Norm Counterexample, and Concrete Multipliers

This module formalizes the multiplicative Carlson-type inequalities on weighted $L_p(\mathbb{R}^d)$
spaces under standard Lean axioms, including the unconditional upper bound for all convex
combinations of exponent vectors, an explicit counterexample showing that unconditional exactness
across all $N$ operators can fail at boundary norm tuples when a weight component vanishes on a set
of positive Lebesgue measure, two sharp exactness theorems (under almost-everywhere nonvanishing of
each weight component, and unconditionally on any affinely independent active simplex), and the
unconditional concrete exact inequalities for the Weyl symbol $i \xi$ and the anisotropic symbol
$\psi_\theta(\xi)$.

## Main declarations

* `Papers.arxiv_2504_09139.norm_weightTargetOp_le_prod`,
  `Papers.arxiv_2504_09139.norm_weightTargetOp_le_sInf_convexComboProds`, and
  `Papers.arxiv_2504_09139.isLeast_carlsonBound_weightOp`: unconditional multiplicative
  Carlson-type upper bound $\|\varphi^{\alpha^0} x\|_{L_p} \le \min_\theta \prod_{j=1}^N
  \|\varphi^{\alpha^j} x\|_{L_p}^{\theta_j}$ and attainment of the minimum for all $1 \le p \le
  \infty$ and continuous $\varphi$.
* `Papers.arxiv_2504_09139.carlsonCounterexamplePhi`,
  `Papers.arxiv_2504_09139.carlsonCounterexampleAlpha`,
  `Papers.arxiv_2504_09139.carlsonCounterexampleAlphaZero`,
  `Papers.arxiv_2504_09139.carlsonCounterexampleElem`, and
  `Papers.arxiv_2504_09139.not_isExactInequalityReal_carlsonCounterexample`: explicit example on
  $d = 2$, $k = 2$, $N = 3$, $p = 2$ satisfying continuity, full positive modulus range,
  nonnegative exponents, and convex-hull membership where exactness fails at a boundary norm tuple.
* `Papers.arxiv_2504_09139.isExactInequalityReal_carlson_of_ae_ne_zero` and
  `Papers.arxiv_2504_09139.isExactInequalityReal_simplex_weightOp`: sharp exactness of the
  $N$-operator Carlson inequality when each $\varphi_r$ is nonzero almost everywhere, and
  unconditional exactness on any affinely independent active simplex without any nonvanishing
  assumption.
* `Papers.arxiv_2504_09139.isExactInequalityReal_weyl_carlson` and
  `Papers.arxiv_2504_09139.isExactInequalityReal_anisotropic_carlson`: unconditional exactness of
  the general Weyl Carlson inequality and the two-point anisotropic $\psi_\theta$ Carlson
  inequality across $1 \le p \le \infty$.

## Source correspondence

* Section 3 (`lines 424–431` of `main.tex`): general multiplicative Carlson-type inequality
  (`norm_weightTargetOp_le_prod`, `norm_weightTargetOp_le_sInf_convexComboProds`,
  `isLeast_carlsonBound_weightOp`) and exactness (`isExactInequalityReal_carlson_of_ae_ne_zero`,
  `isExactInequalityReal_simplex_weightOp`).
* Section 3 (`lines 433–438` of `main.tex`): exact Carlson-type inequality for $\varphi(\xi) =
  i \xi$ (`isExactInequalityReal_weyl_carlson`, `norm_weyl_weightTargetOp_le_sInf`).
* Section 3 (`lines 440–451` of `main.tex`): two-point exact Carlson-type inequality for
  $\psi_\theta(\xi) = (\sum_{r=1}^d |\xi_r|^\theta)^{2/\theta}$
  (`isExactInequalityReal_anisotropic_carlson`,
  `norm_anisotropic_weightTargetOp_le_sInf_twoPoint`).

## Formalization Notes

* Section 3 (`lines 426–431` of `main.tex`, `arXiv:2504.09139v1`): the general Carlson-type upper
  bound holds unconditionally (`norm_weightTargetOp_le_sInf_convexComboProds`), and both concrete
  examples in `lines 433–451` are unconditionally exact (`isExactInequalityReal_weyl_carlson`,
  `isExactInequalityReal_anisotropic_carlson`). However, deducing exactness of the general
  $N$-operator inequality solely from continuity of $\varphi$ and full positive modulus range uses
  the extremal identity from Section 2 (`\eqref{EI}`, proved for strictly positive tolerances
  $\delta_j > 0$) at $\delta_j = \|\varphi^{\alpha^j} x_0\|_{L_p}$. When a component $\varphi_r$
  vanishes on a set of positive Lebesgue measure, a nonzero $x_0 \in
  \mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d)$ supported on $\{\varphi_r = 0\}$ can produce
  $\|\varphi^{\alpha^j} x_0\|_{L_p} = 0$ for an inactive vertex $\alpha^j$ ($\theta_j = 0$),
  forcing every admissible $x$ to vanish almost everywhere outside $\{\varphi_r = 0\}$ where the
  remaining components of $\varphi$ need not attain full modulus range. The declaration
  `not_isExactInequalityReal_carlsonCounterexample` exhibits an explicit counterexample on
  $d = 2, k = 2, N = 3, p = 2$, while `isExactInequalityReal_carlson_of_ae_ne_zero` (assuming each
  $\varphi_r \ne 0$ almost everywhere) and `isExactInequalityReal_simplex_weightOp` (restricting to
  an affinely independent active simplex with positive weights) establish the sharp exactness
  statements.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_09139

/-! ### Unconditional General Carlson-Type Upper Bounds -/

section GeneralCarlsonUpperBound

private lemma ae_norm_le_norm_lp_top {d : ℕ} (f : LpRd ∞ d) :
    ∀ᵐ ξ ∂volume, ‖f ξ‖ ≤ ‖f‖ := by
  have h1 : eLpNorm f ∞ volume = eLpNormEssSup f volume :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)
  have hfin : eLpNormEssSup f volume ≠ ∞ := h1 ▸ Lp.eLpNorm_ne_top f
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with ξ hξ
  rw [Lp.norm_def, h1]
  have h2 : ENNReal.ofReal ‖f ξ‖ ≤ eLpNormEssSup f volume := by rwa [ofReal_norm]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h2

private lemma norm_weightProd_mul_eq_prod {k d N : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r) {α₀ : Fin k → ℝ}
    {S : Finset (Fin N)} {w : Fin N → ℝ} (hwS : ∀ j ∈ S, 0 ≤ w j)
    (hsum : ∑ j ∈ S, w j = 1) (hcomb : ∑ j ∈ S, w j • α j = α₀)
    (ξ : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    ‖weightProd φ α₀ ξ * z‖ =
      ∏ j ∈ S, ‖weightProd φ (α j) ξ * z‖ ^ w j := by
  have hβ_nn : ∀ j ∈ S, ∀ r, 0 ≤ (w j • α j) r :=
    fun j hj r ↦ mul_nonneg (hwS j hj) (hα j r)
  have h_abs : weightAbsProd φ α₀ ξ = ∏ j ∈ S, weightAbsProd φ (α j) ξ ^ w j := by
    rw [← hcomb, weightAbsProd_sum φ S hβ_nn ξ]
    exact Finset.prod_congr rfl fun j _ ↦ (weightAbsProd_rpow φ (α j) (w j) ξ).symm
  have h_z : ‖z‖ = ∏ j ∈ S, ‖z‖ ^ w j := by
    calc
      ‖z‖ = ‖z‖ ^ (1 : ℝ) := (Real.rpow_one ‖z‖).symm
      _ = ‖z‖ ^ (∑ j ∈ S, w j) := by rw [hsum]
      _ = ∏ j ∈ S, ‖z‖ ^ w j := Real.rpow_sum_of_nonneg (norm_nonneg z) hwS
  rw [norm_mul, norm_weightProd, h_abs, h_z, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.mul_rpow (weightAbsProd_nonneg φ (α j) ξ) (norm_nonneg z),
    norm_mul, norm_weightProd]

private lemma rpow_prod_le_mul_sum_div {ι : Type*} (S : Finset ι) {w u d_x : ι → ℝ}
    (hw₀ : ∀ j ∈ S, 0 ≤ w j) (hw₁ : ∑ j ∈ S, w j = 1)
    (hu : ∀ j ∈ S, 0 ≤ u j) (hd : ∀ j ∈ S, 0 < d_x j) (q : ℝ) :
    (∏ j ∈ S, u j ^ w j) ^ q ≤
      (∏ j ∈ S, d_x j ^ w j) ^ q * ∑ j ∈ S, (w j / d_x j ^ q) * u j ^ q := by
  set P : ℝ := ∏ j ∈ S, d_x j ^ w j
  have hP_pos : 0 < P := Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos (hd j hj) (w j)
  have hquot : (∏ j ∈ S, u j ^ w j) / P = ∏ j ∈ S, (u j / d_x j) ^ w j := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact (Real.div_rpow (hu j hj) (hd j hj).le (w j)).symm
  have hpow_quot : ((∏ j ∈ S, u j ^ w j) / P) ^ q =
      ∏ j ∈ S, ((u j / d_x j) ^ q) ^ w j := by
    rw [hquot, ← Real.finsetProd_rpow S _
      (fun j hj ↦ Real.rpow_nonneg (div_nonneg (hu j hj) (hd j hj).le) (w j)) q]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hbase : 0 ≤ u j / d_x j := div_nonneg (hu j hj) (hd j hj).le
    rw [← Real.rpow_mul hbase, mul_comm, Real.rpow_mul hbase]
  have hamgm : ∏ j ∈ S, ((u j / d_x j) ^ q) ^ w j ≤
      ∑ j ∈ S, (w j / d_x j ^ q) * u j ^ q := by
    refine (Real.geom_mean_le_arith_mean_weighted S w (fun j ↦ (u j / d_x j) ^ q) hw₀ hw₁
      fun j hj ↦ Real.rpow_nonneg (div_nonneg (hu j hj) (hd j hj).le) q).trans_eq ?_
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Real.div_rpow (hu j hj) (hd j hj).le q]
    ring
  have hdiv_le : (∏ j ∈ S, u j ^ w j) ^ q / P ^ q ≤
      ∑ j ∈ S, (w j / d_x j ^ q) * u j ^ q := by
    rw [← Real.div_rpow (Finset.prod_nonneg fun j hj ↦ Real.rpow_nonneg (hu j hj) (w j))
      hP_pos.le q, hpow_quot]
    exact hamgm
  have hPq_pos : 0 < P ^ q := Real.rpow_pos_of_pos hP_pos q
  have hmul := mul_le_mul_of_nonneg_left hdiv_le hPq_pos.le
  rwa [mul_div_cancel₀ _ hPq_pos.ne'] at hmul

/-- Unconditional multiplicative Carlson-type upper bound on $\mathcal{W}_p^{\mathcal{A}}$: for
any $1 \le p \le \infty$, continuous weight functions $\varphi_r$, nonnegative exponent vectors
$\alpha^j$, and any convex combination $\alpha^0 = \sum_{j=1}^N w_j \alpha^j$, every
$x \in \mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d)$ satisfies
$\|\varphi^{\alpha^0} x\|_{L_p} \le \prod_{j=1}^N \|\varphi^{\alpha^j} x\|_{L_p}^{w_j}$. -/
theorem norm_weightTargetOp_le_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ r, Continuous (φ r))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    {w : Fin N → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (hw_α : ∑ j, w j • α j = α₀) (x : WeightedDomain p φ α) :
    ‖weightTargetOp p hφ hα hα₀ x‖ ≤ ∏ j : Fin N, ‖weightOp p φ α j x‖ ^ w j := by
  classical
  set d_x : Fin N → ℝ := fun j ↦ ‖weightOp p φ α j x‖
  let S : Finset (Fin N) := Finset.univ.filter fun j ↦ 0 < w j
  have hw_zero_of_notMem : ∀ j : Fin N, j ∉ S → w j = 0 := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact le_antisymm hj (hw₀ j)
  have hwS_pos : ∀ j ∈ S, 0 < w j := fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hwS_nn : ∀ j ∈ S, 0 ≤ w j := fun j hj ↦ (hwS_pos j hj).le
  have hS_sum : ∑ j ∈ S, w j = 1 := by
    rw [← hw₁]
    exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ hw_zero_of_notMem j hj
  have hS_α : ∑ j ∈ S, w j • α j = α₀ := by
    rw [← hw_α]
    exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
      rw [hw_zero_of_notMem j hj, zero_smul]
  have hS_prod : ∏ j ∈ S, d_x j ^ w j = ∏ j : Fin N, d_x j ^ w j :=
    Finset.prod_subset (Finset.subset_univ S) fun j _ hj ↦ by
      rw [hw_zero_of_notMem j hj, Real.rpow_zero]
  rw [← hS_prod]
  by_cases hzero : ∃ j₀ ∈ S, d_x j₀ = 0
  · obtain ⟨j₀, hj₀S, hdj₀⟩ := hzero
    have hprod0 : ∏ j ∈ S, d_x j ^ w j = 0 :=
      Finset.prod_eq_zero hj₀S (by rw [hdj₀, Real.zero_rpow (hwS_pos j₀ hj₀S).ne'])
    have hop0 : weightOp p φ α j₀ x = 0 := norm_eq_zero.mp hdj₀
    have hae_j₀ : ∀ᵐ ξ ∂volume, weightProd φ (α j₀) ξ * (x : LpRd p d) ξ = 0 := by
      filter_upwards [(coeFn_weightOp p φ α j₀ x).symm,
        hop0 ▸ Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ h1 h2
      rw [h1, h2, Pi.zero_apply]
    have htarget0 : weightTargetOp p hφ hα hα₀ x = 0 := by
      apply Lp.ext
      filter_upwards [coeFn_weightTargetOp p hφ hα hα₀ x,
        Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))), hae_j₀]
        with ξ h1 h2 hj₀_ξ
      rw [h1, h2, Pi.zero_apply]
      have hnorm0 : ‖weightProd φ α₀ ξ * (x : LpRd p d) ξ‖ = 0 := by
        rw [norm_weightProd_mul_eq_prod φ hα hwS_nn hS_sum hS_α ξ ((x : LpRd p d) ξ)]
        exact Finset.prod_eq_zero hj₀S
          (by rw [hj₀_ξ, norm_zero, Real.zero_rpow (hwS_pos j₀ hj₀S).ne'])
      exact norm_eq_zero.mp hnorm0
    rw [htarget0, norm_zero, hprod0]
  · push Not at hzero
    have hd_pos : ∀ j ∈ S, 0 < d_x j := fun j hj ↦
      lt_of_le_of_ne (norm_nonneg _) (hzero j hj).symm
    set P : ℝ := ∏ j ∈ S, d_x j ^ w j
    have hP_pos : 0 < P := Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos (hd_pos j hj) (w j)
    set f₀ : LpRd p d := weightTargetOp p hφ hα hα₀ x
    let f : Fin N → LpRd p d := fun j ↦ weightOp p φ α j x
    have hf_ae : ∀ᵐ ξ ∂volume, ∀ j : Fin N,
        (f j : EuclideanSpace ℝ (Fin d) → ℂ) ξ = weightProd φ (α j) ξ * (x : LpRd p d) ξ :=
      eventually_all.mpr fun j ↦ coeFn_weightOp p φ α j x
    rcases eq_or_ne p ∞ with rfl | hp_top
    · have htop_all : ∀ᵐ ξ ∂volume, ∀ j : Fin N, ‖(f j : LpRd ∞ d) ξ‖ ≤ d_x j :=
        eventually_all.mpr fun j ↦ ae_norm_le_norm_lp_top (f j)
      have hae_le : ∀ᵐ ξ ∂volume, ‖f₀ ξ‖ ≤ P := by
        filter_upwards [coeFn_weightTargetOp ∞ hφ hα hα₀ x, hf_ae, htop_all]
          with ξ h0ξ hfξ hleξ
        rw [h0ξ, norm_weightProd_mul_eq_prod φ hα hwS_nn hS_sum hS_α ξ ((x : LpRd ∞ d) ξ)]
        refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (w j))
          (fun j hj ↦ ?_)
        rw [← hfξ j]
        exact Real.rpow_le_rpow (norm_nonneg _) (hleξ j) (hwS_nn j hj)
      have heLp : eLpNorm f₀ ∞ volume ≤ ENNReal.ofReal P := by
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f₀)]
        exact eLpNormEssSup_le_of_ae_bound hae_le
      rw [Lp.norm_def]
      exact ENNReal.toReal_le_of_le_ofReal hP_pos.le heLp
    · have hp_ge : 1 ≤ p := Fact.out
      have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp_ge).ne'
      set q : ℝ := p.toReal
      have hq_pos : 0 < q := ENNReal.toReal_pos hp_ne_zero hp_top
      have hf_lint : ∀ j ∈ S,
          ∫⁻ ξ, ‖f j ξ‖ₑ ^ q ∂volume = ENNReal.ofReal (d_x j ^ q) := by
        intro j hj
        have heLp : (∫⁻ ξ, ‖f j ξ‖ₑ ^ q ∂volume) ^ (1 / q) = ENNReal.ofReal (d_x j) := by
          rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top
            (Lp.aestronglyMeasurable (f j))]
          change eLpNorm (f j) p volume = ENNReal.ofReal ‖f j‖
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (f j))]
        have hpow := congrArg (fun t : ℝ≥0∞ ↦ t ^ q) heLp
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (hd_pos j hj).le hq_pos.le] at hpow
      have hae_rpow : ∀ᵐ ξ ∂volume,
          ‖f₀ ξ‖ ^ q ≤ P ^ q * ∑ j ∈ S, (w j / d_x j ^ q) * ‖f j ξ‖ ^ q := by
        filter_upwards [coeFn_weightTargetOp p hφ hα hα₀ x, hf_ae] with ξ h0ξ hfξ
        rw [h0ξ, norm_weightProd_mul_eq_prod φ hα hwS_nn hS_sum hS_α ξ ((x : LpRd p d) ξ)]
        have h_eq_prod : ∏ j ∈ S, ‖weightProd φ (α j) ξ * (x : LpRd p d) ξ‖ ^ w j =
            ∏ j ∈ S, ‖f j ξ‖ ^ w j :=
          Finset.prod_congr rfl fun j _ ↦ by rw [hfξ j]
        rw [h_eq_prod]
        exact rpow_prod_le_mul_sum_div S hwS_nn hS_sum (fun j _ ↦ norm_nonneg _) hd_pos q
      have hae_enn : ∀ᵐ ξ ∂volume,
          ‖f₀ ξ‖ₑ ^ q ≤
            ∑ j ∈ S, ENNReal.ofReal (P ^ q * (w j / d_x j ^ q)) * ‖f j ξ‖ₑ ^ q := by
        filter_upwards [hae_rpow] with ξ hξ
        have h1 := ENNReal.ofReal_le_ofReal hξ
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm] at h1
        refine h1.trans_eq ?_
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j hj ↦
          mul_nonneg (Real.rpow_nonneg hP_pos.le q)
            (mul_nonneg (div_nonneg (hwS_nn j hj) (Real.rpow_nonneg (hd_pos j hj).le q))
              (Real.rpow_nonneg (norm_nonneg _) q))]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hcoeff_nn : 0 ≤ P ^ q * (w j / d_x j ^ q) :=
          mul_nonneg (Real.rpow_nonneg hP_pos.le q)
            (div_nonneg (hwS_nn j hj) (Real.rpow_nonneg (hd_pos j hj).le q))
        rw [← mul_assoc, ENNReal.ofReal_mul hcoeff_nn,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]
      have haem : ∀ j : Fin N, AEMeasurable (fun ξ ↦ ‖f j ξ‖ₑ ^ q) volume :=
        fun j ↦ ((Lp.aestronglyMeasurable (f j)).eNorm).pow_const q
      have hlint_le : ∫⁻ ξ, ‖f₀ ξ‖ₑ ^ q ∂volume ≤ (ENNReal.ofReal P) ^ q := by
        calc
          ∫⁻ ξ, ‖f₀ ξ‖ₑ ^ q ∂volume
              ≤ ∫⁻ ξ, ∑ j ∈ S,
                  ENNReal.ofReal (P ^ q * (w j / d_x j ^ q)) * ‖f j ξ‖ₑ ^ q ∂volume :=
                lintegral_mono_ae hae_enn
          _ = ∑ j ∈ S, ∫⁻ ξ,
                ENNReal.ofReal (P ^ q * (w j / d_x j ^ q)) * ‖f j ξ‖ₑ ^ q ∂volume :=
                lintegral_finsetSum' S fun j _ ↦ (haem j).const_mul _
          _ = ∑ j ∈ S, ENNReal.ofReal (P ^ q * (w j / d_x j ^ q)) *
                ∫⁻ ξ, ‖f j ξ‖ₑ ^ q ∂volume :=
                Finset.sum_congr rfl fun j _ ↦ lintegral_const_mul'' _ (haem j)
          _ = ∑ j ∈ S, ENNReal.ofReal (P ^ q * (w j / d_x j ^ q)) *
                ENNReal.ofReal (d_x j ^ q) :=
                Finset.sum_congr rfl fun j hj ↦ by rw [hf_lint j hj]
          _ = ENNReal.ofReal (∑ j ∈ S, P ^ q * (w j / d_x j ^ q) * d_x j ^ q) := by
                rw [ENNReal.ofReal_sum_of_nonneg fun j hj ↦
                  mul_nonneg (mul_nonneg (Real.rpow_nonneg hP_pos.le q)
                    (div_nonneg (hwS_nn j hj) (Real.rpow_nonneg (hd_pos j hj).le q)))
                    (Real.rpow_nonneg (hd_pos j hj).le q)]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                exact (ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hP_pos.le q)
                  (div_nonneg (hwS_nn j hj) (Real.rpow_nonneg (hd_pos j hj).le q)))).symm
          _ = ENNReal.ofReal (P ^ q) := by
                congr 1
                calc
                  ∑ j ∈ S, P ^ q * (w j / d_x j ^ q) * d_x j ^ q
                      = ∑ j ∈ S, P ^ q * w j := by
                        refine Finset.sum_congr rfl fun j hj ↦ ?_
                        have hne : d_x j ^ q ≠ 0 := (Real.rpow_pos_of_pos (hd_pos j hj) q).ne'
                        field_simp [hne]
                  _ = P ^ q * ∑ j ∈ S, w j := (Finset.mul_sum _ _ _).symm
                  _ = P ^ q := by rw [hS_sum, mul_one]
          _ = (ENNReal.ofReal P) ^ q :=
                (ENNReal.ofReal_rpow_of_nonneg hP_pos.le hq_pos.le).symm
      have heLp_f0 : ENNReal.ofReal ‖f₀‖ ≤ ENNReal.ofReal P := by
        calc
          ENNReal.ofReal ‖f₀‖
              = eLpNorm f₀ p volume := by
                rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f₀)]
          _ = (∫⁻ ξ, ‖f₀ ξ‖ₑ ^ q ∂volume) ^ (1 / q) :=
                eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top
                  (Lp.aestronglyMeasurable f₀)
          _ ≤ ((ENNReal.ofReal P) ^ q) ^ (1 / q) :=
                ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.mpr hq_pos.le)
          _ = ENNReal.ofReal P := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
      exact (ENNReal.ofReal_le_ofReal_iff hP_pos.le).mp heLp_f0

/-- Subfamily multiplicative Carlson-type upper bound along an embedding `idx : Fin l ↪ Fin N`. -/
theorem norm_weightTargetOp_le_simplex_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ r, Continuous (φ r))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (idx : Fin l ↪ Fin N) {θ : Fin l → ℝ} (hθ₀ : ∀ s, 0 ≤ θ s) (hθ₁ : ∑ s, θ s = 1)
    (hcomb : ∑ s, θ s • α (idx s) = α₀) (x : WeightedDomain p φ α) :
    ‖weightTargetOp p hφ hα hα₀ x‖ ≤
      ∏ s : Fin l, ‖weightOp p φ α (idx s) x‖ ^ θ s := by
  classical
  let z0 : Fin N → ℝ := 0
  let w : Fin N → ℝ := Function.extend idx θ z0
  have hw_idx : ∀ s : Fin l, w (idx s) = θ s := fun s ↦ idx.injective.extend_apply θ z0 s
  have hw_not : ∀ j : Fin N, j ∉ Finset.univ.map idx → w j = 0 := by
    intro j hj
    refine Function.extend_apply' θ z0 j fun ⟨s, hs⟩ ↦ hj ?_
    exact Finset.mem_map.mpr ⟨s, Finset.mem_univ s, hs⟩
  have hw₀ : ∀ j : Fin N, 0 ≤ w j := by
    intro j
    by_cases hj : j ∈ Finset.univ.map idx
    · obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hj
      rw [hw_idx s]
      exact hθ₀ s
    · rw [hw_not j hj]
  have hw₁ : ∑ j : Fin N, w j = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map idx)) fun j _ hj ↦ hw_not j hj,
      Finset.sum_map]
    simpa [hw_idx] using hθ₁
  have hw_α : ∑ j : Fin N, w j • α j = α₀ := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map idx))
      fun j _ hj ↦ by simp [hw_not j hj], Finset.sum_map]
    simpa [hw_idx] using hcomb
  have hw_prod : ∏ j : Fin N, ‖weightOp p φ α j x‖ ^ w j =
      ∏ s : Fin l, ‖weightOp p φ α (idx s) x‖ ^ θ s := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map idx))
      fun j _ hj ↦ by simp [hw_not j hj], Finset.prod_map]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [hw_idx s]
  rw [← hw_prod]
  exact norm_weightTargetOp_le_prod p hφ hα hα₀ hw₀ hw₁ hw_α x

/-- Unconditional Carlson-type minimum upper bound: for every $x \in \mathcal{W}_p^{\mathcal{A}}$,
$\|\varphi^{\alpha^0} x\|_{L_p}$ is bounded above by the infimum of
$\prod_{j=1}^N \|\varphi^{\alpha^j} x\|_{L_p}^{w_j}$ over all convex combinations $w$ of $\alpha$
equal to $\alpha^0$. -/
theorem norm_weightTargetOp_le_sInf_convexComboProds (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ r, Continuous (φ r))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (x : WeightedDomain p φ α) :
    ‖weightTargetOp p hφ hα hα₀ x‖ ≤
      sInf (convexComboProds α (opNormTuple (weightOp p φ α) x) α₀) := by
  rw [le_sInf_convexComboProds_iff (opNormTuple_nonneg (weightOp p φ α) x) hα₀]
  intro w hw₀ hw₁ hw_α
  exact norm_weightTargetOp_le_prod p hφ hα hα₀ hw₀ hw₁ hw_α x

/-- Attainment of the minimum in the general Carlson-type bound together with the unconditional
inequality $\|\varphi^{\alpha^0} x\|_{L_p} \le \min_w \prod_{j=1}^N \|\varphi^{\alpha^j} x\|^{w_j}$.
-/
theorem isLeast_carlsonBound_weightOp (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ r, Continuous (φ r))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (x : WeightedDomain p φ α) :
    IsLeast (convexComboProds α (opNormTuple (weightOp p φ α) x) α₀)
      (sInf (convexComboProds α (opNormTuple (weightOp p φ α) x) α₀)) ∧
    ‖weightTargetOp p hφ hα hα₀ x‖ ≤
      sInf (convexComboProds α (opNormTuple (weightOp p φ α) x) α₀) :=
  ⟨isLeast_sInf_convexComboProds (opNormTuple_nonneg (weightOp p φ α) x) hα₀,
    norm_weightTargetOp_le_sInf_convexComboProds p hφ hα hα₀ x⟩

/-- Unconditional upper bound on `supTargetNorm` by `sInf (convexComboProds α δ α₀)` for any
nonnegative tolerance tuple `δ`. -/
theorem supTargetNorm_weightOp_le_sInf_convexComboProds (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ r, Continuous (φ r))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    supTargetNorm (weightTargetOp p hφ hα hα₀) (weightOp p φ α) δ ≤
      ENNReal.ofReal (sInf (convexComboProds α δ α₀)) := by
  rw [supTargetNorm_def]
  refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  rw [le_sInf_convexComboProds_iff hδ hα₀]
  intro w hw₀ hw₁ hw_α
  refine (norm_weightTargetOp_le_prod p hφ hα hα₀ hw₀ hw₁ hw_α x).trans ?_
  refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (w j)) (fun j _ ↦ ?_)
  exact Real.rpow_le_rpow (norm_nonneg _) (hx j) (hw₀ j)

end GeneralCarlsonUpperBound

/-! ### Counterexample to Unconditional General Exactness at Boundary Norms -/

section BoundaryNormCounterexample

/-- Explicit two-component continuous symbol $\varphi : \mathrm{Fin}\,2 \to \mathbb{R}^2 \to
\mathbb{C}$ whose first component vanishes on the strips $[-2, -1] \times \mathbb{R}$ and
$[1, 2] \times \mathbb{R}$, while its second component takes constant values $e^{-1}$ and $e$ on
those strips and achieves full positive modulus range on $\{ \xi_0 > 2 \}$. -/
def carlsonCounterexamplePhi : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ :=
  ![fun ξ ↦ ((max 0 (|ξ 0| - 2) + max 0 (1 - |ξ 0|) : ℝ) : ℂ),
    fun ξ ↦ ((Real.exp (max (-1) (min 1 (ξ 0)) + max 0 (ξ 0 - 2) * ξ 1) : ℝ) : ℂ)]

/-- Definitional expansion of `carlsonCounterexamplePhi`. -/
theorem carlsonCounterexamplePhi_def :
    carlsonCounterexamplePhi =
      ![fun ξ ↦ ((max 0 (|ξ 0| - 2) + max 0 (1 - |ξ 0|) : ℝ) : ℂ),
        fun ξ ↦ ((Real.exp (max (-1) (min 1 (ξ 0)) + max 0 (ξ 0 - 2) * ξ 1) : ℝ) : ℂ)] := by
  rfl

/-- Evaluation of the first component of `carlsonCounterexamplePhi`. -/
@[simp, grind =]
theorem carlsonCounterexamplePhi_zero_apply (ξ : EuclideanSpace ℝ (Fin 2)) :
    carlsonCounterexamplePhi 0 ξ = ((max 0 (|ξ 0| - 2) + max 0 (1 - |ξ 0|) : ℝ) : ℂ) := by
  rfl

/-- Evaluation of the second component of `carlsonCounterexamplePhi`. -/
@[simp, grind =]
theorem carlsonCounterexamplePhi_one_apply (ξ : EuclideanSpace ℝ (Fin 2)) :
    carlsonCounterexamplePhi 1 ξ =
      ((Real.exp (max (-1) (min 1 (ξ 0)) + max 0 (ξ 0 - 2) * ξ 1) : ℝ) : ℂ) := by
  rfl

/-- Exponent family $\alpha^0_{\mathrm{fam}} = (1, 0)$, $\alpha^1_{\mathrm{fam}} = (0, 0)$,
$\alpha^2_{\mathrm{fam}} = (0, 2)$ in $\mathbb{R}_+^2$ for the boundary-norm counterexample. -/
def carlsonCounterexampleAlpha : Fin 3 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 0], ![0, 2]]

/-- Definitional expansion of `carlsonCounterexampleAlpha`. -/
theorem carlsonCounterexampleAlpha_def :
    carlsonCounterexampleAlpha = ![![1, 0], ![0, 0], ![0, 2]] := by
  rfl

/-- Target exponent $\alpha^0 = (0, 1) = \frac{1}{2}(0, 0) + \frac{1}{2}(0, 2)$ lying on the face
$w_0 = 0$ of the convex hull of `carlsonCounterexampleAlpha`. -/
def carlsonCounterexampleAlphaZero : Fin 2 → ℝ :=
  ![0, 1]

/-- Definitional expansion of `carlsonCounterexampleAlphaZero`. -/
theorem carlsonCounterexampleAlphaZero_def :
    carlsonCounterexampleAlphaZero = ![0, 1] := by
  rfl

/-- Both components of `carlsonCounterexamplePhi` are continuous on $\mathbb{R}^2$. -/
theorem continuous_carlsonCounterexamplePhi (s : Fin 2) :
    Continuous (carlsonCounterexamplePhi s) := by
  revert s
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · change Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ((max 0 (|ξ 0| - 2) + max 0 (1 - |ξ 0|) : ℝ) : ℂ)
    have hc0 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ |ξ 0| :=
      (PiLp.continuous_apply 2 _ 0).abs
    exact Complex.continuous_ofReal.comp
      ((continuous_const.max (hc0.sub continuous_const)).add
        (continuous_const.max (continuous_const.sub hc0)))
  · change Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ((Real.exp (max (-1) (min 1 (ξ 0)) + max 0 (ξ 0 - 2) * ξ 1) : ℝ) : ℂ)
    have hc0 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1 := PiLp.continuous_apply 2 _ 1
    exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.max (continuous_const.min hc0)).add
        ((continuous_const.max (hc0.sub continuous_const)).mul hc1)))

/-- `carlsonCounterexamplePhi` satisfies `HasFullModulusRange` on $\mathbb{R}^2$. -/
theorem hasFullModulusRange_carlsonCounterexamplePhi :
    HasFullModulusRange carlsonCounterexamplePhi := by
  rw [hasFullModulusRange_iff]
  intro a ha
  have ha0 : 0 < a 0 := ha 0
  have ha1 : 0 < a 1 := ha 1
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 + a 0, (Real.log (a 1) - 1) / a 0]
  have hξ0 : ξ 0 = 2 + a 0 := rfl
  have hξ1 : ξ 1 = (Real.log (a 1) - 1) / a 0 := rfl
  refine ⟨ξ, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [carlsonCounterexamplePhi_zero_apply, hξ0, abs_of_pos (by linarith)]
    have hm1 : max 0 (2 + a 0 - 2) = a 0 := by
      rw [show 2 + a 0 - 2 = a 0 by ring]
      exact max_eq_right ha0.le
    have hm2 : max 0 (1 - (2 + a 0)) = 0 := max_eq_left (by linarith)
    rw [hm1, hm2, add_zero, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  · rw [carlsonCounterexamplePhi_one_apply, hξ0, hξ1]
    have hmin : min 1 (2 + a 0) = 1 := min_eq_left (by linarith)
    have hmax1 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
    have hmax2 : max 0 (2 + a 0 - 2) = a 0 := by
      rw [show 2 + a 0 - 2 = a 0 by ring]
      exact max_eq_right ha0.le
    rw [hmin, hmax1, hmax2, mul_div_cancel₀ _ ha0.ne',
      show 1 + (Real.log (a 1) - 1) = Real.log (a 1) by ring,
      Real.exp_log ha1, Complex.norm_real, Real.norm_of_nonneg ha1.le]

/-- Every coordinate of `carlsonCounterexampleAlpha` is nonnegative. -/
theorem nonneg_carlsonCounterexampleAlpha (j : Fin 3) (s : Fin 2) :
    0 ≤ carlsonCounterexampleAlpha j s := by
  revert j s
  simp only [Fin.forall_fin_succ]
  norm_num [carlsonCounterexampleAlpha]

/-- `carlsonCounterexampleAlphaZero` lies in the convex hull of `carlsonCounterexampleAlpha`. -/
theorem mem_convexHull_carlsonCounterexampleAlphaZero :
    carlsonCounterexampleAlphaZero ∈ convexHull ℝ (Set.range carlsonCounterexampleAlpha) := by
  rw [mem_convexHull_range_iff]
  refine ⟨![0, 1 / 2, 1 / 2], ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    norm_num
  · rw [Fin.sum_univ_three]
    norm_num
  · ext s
    revert s
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [Fin.sum_univ_three, carlsonCounterexampleAlpha, carlsonCounterexampleAlphaZero]

/-- Because `![0, 1 / 2, 1 / 2]` is the unique convex combination of `carlsonCounterexampleAlpha`
equal to `carlsonCounterexampleAlphaZero`, the Carlson minimum reduces to
`d_norm 1 ^ (1 / 2) * d_norm 2 ^ (1 / 2)`. -/
theorem sInf_convexComboProds_carlsonCounterexample (d_norm : Fin 3 → ℝ) :
    sInf (convexComboProds carlsonCounterexampleAlpha d_norm carlsonCounterexampleAlphaZero) =
      d_norm 1 ^ ((1 : ℝ) / 2) * d_norm 2 ^ ((1 : ℝ) / 2) := by
  have hset : convexComboProds carlsonCounterexampleAlpha d_norm carlsonCounterexampleAlphaZero =
      {d_norm 1 ^ ((1 : ℝ) / 2) * d_norm 2 ^ ((1 : ℝ) / 2)} := by
    ext val
    rw [mem_convexComboProds, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, -, hw₁, hw_α, rfl⟩
      have hc0 := congrFun hw_α 0
      have hc1 := congrFun hw_α 1
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        carlsonCounterexampleAlpha, carlsonCounterexampleAlphaZero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hc0 hc1
      rw [Fin.sum_univ_three] at hw₁
      have hw0_eq : w 0 = 0 := by linarith
      have hw2_eq : w 2 = 1 / 2 := by linarith
      have hw1_eq : w 1 = 1 / 2 := by linarith
      rw [Fin.prod_univ_three, hw0_eq, hw1_eq, hw2_eq, Real.rpow_zero, one_mul]
    · rintro rfl
      refine ⟨![0, 1 / 2, 1 / 2], ?_, ?_, ?_, ?_⟩
      · rw [Fin.forall_fin_succ, Fin.forall_fin_two]; norm_num
      · rw [Fin.sum_univ_three]; norm_num
      · ext s
        revert s
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
          simp [Fin.sum_univ_three, carlsonCounterexampleAlpha, carlsonCounterexampleAlphaZero]
      · rw [Fin.prod_univ_three]
        simp
  rw [hset, csInf_singleton]

private lemma carlsonCounterexamplePhi_zero_eq_zero_iff (ξ : EuclideanSpace ℝ (Fin 2)) :
    carlsonCounterexamplePhi 0 ξ = 0 ↔ 1 ≤ |ξ 0| ∧ |ξ 0| ≤ 2 := by
  rw [carlsonCounterexamplePhi_zero_apply, Complex.ofReal_eq_zero]
  constructor
  · intro h
    have h1 : 0 ≤ max 0 (|ξ 0| - 2) := le_max_left _ _
    have h2 : 0 ≤ max 0 (1 - |ξ 0|) := le_max_left _ _
    have h3 : |ξ 0| - 2 ≤ max 0 (|ξ 0| - 2) := le_max_right _ _
    have h4 : 1 - |ξ 0| ≤ max 0 (1 - |ξ 0|) := le_max_right _ _
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]

private lemma norm_carlsonCounterexamplePhi_one_of_abs_mem {ξ : EuclideanSpace ℝ (Fin 2)}
    (h1 : 1 ≤ |ξ 0|) (h2 : |ξ 0| ≤ 2) :
    ‖carlsonCounterexamplePhi 1 ξ‖ = Real.exp 1 ∨
      ‖carlsonCounterexamplePhi 1 ξ‖ = Real.exp (-1) := by
  have hξ_le_two : ξ 0 ≤ 2 := (le_abs_self (ξ 0)).trans h2
  have hmax0 : max 0 (ξ 0 - 2) = 0 := max_eq_left (by linarith)
  rw [carlsonCounterexamplePhi_one_apply, hmax0, zero_mul, add_zero, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  rcases le_abs.mp h1 with hpos | hneg
  · left
    rw [min_eq_left hpos, max_eq_right (by norm_num)]
  · right
    have hle : ξ 0 ≤ -1 := by linarith
    rw [min_eq_right (by linarith), max_eq_left hle]

private lemma exp_sq_identity_of_or {t : ℝ}
    (ht : t = Real.exp 1 ∨ t = Real.exp (-1)) :
    (Real.exp 2 + Real.exp (-2)) * t ^ (2 : ℝ) = 1 + t ^ (4 : ℝ) := by
  rcases ht with rfl | rfl
  · rw [← Real.exp_mul, ← Real.exp_mul, show (1 : ℝ) * 2 = 2 by ring,
      show (1 : ℝ) * 4 = 4 by ring]
    calc
      (Real.exp 2 + Real.exp (-2)) * Real.exp 2
          = Real.exp 2 * Real.exp 2 + Real.exp (-2) * Real.exp 2 := by ring
      _ = Real.exp (2 + 2) + Real.exp (-2 + 2) := by rw [← Real.exp_add, ← Real.exp_add]
      _ = 1 + Real.exp 4 := by
          rw [show (2 : ℝ) + 2 = 4 by ring, show (-2 : ℝ) + 2 = 0 by ring, Real.exp_zero]
          ring
  · rw [← Real.exp_mul, ← Real.exp_mul, show (-1 : ℝ) * 2 = -2 by ring,
      show (-1 : ℝ) * 4 = -4 by ring]
    calc
      (Real.exp 2 + Real.exp (-2)) * Real.exp (-2)
          = Real.exp 2 * Real.exp (-2) + Real.exp (-2) * Real.exp (-2) := by ring
      _ = Real.exp (2 + -2) + Real.exp (-2 + -2) := by rw [← Real.exp_add, ← Real.exp_add]
      _ = 1 + Real.exp (-4) := by
          rw [show (2 : ℝ) + -2 = 0 by ring, show (-2 : ℝ) + -2 = -4 by ring, Real.exp_zero]

private lemma weightProd_carlsonCounterexample_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    weightProd carlsonCounterexamplePhi (carlsonCounterexampleAlpha 0) ξ =
      carlsonCounterexamplePhi 0 ξ := by
  rw [weightProd_def, Fin.prod_univ_two]
  simp [carlsonCounterexampleAlpha]

private lemma weightProd_carlsonCounterexample_one (ξ : EuclideanSpace ℝ (Fin 2)) :
    weightProd carlsonCounterexamplePhi (carlsonCounterexampleAlpha 1) ξ = 1 := by
  rw [weightProd_def, Fin.prod_univ_two]
  simp [carlsonCounterexampleAlpha]

private lemma weightProd_carlsonCounterexample_two (ξ : EuclideanSpace ℝ (Fin 2)) :
    weightProd carlsonCounterexamplePhi (carlsonCounterexampleAlpha 2) ξ =
      carlsonCounterexamplePhi 1 ξ ^ (2 : ℕ) := by
  rw [weightProd_def, Fin.prod_univ_two]
  simp [carlsonCounterexampleAlpha]

private lemma weightProd_carlsonCounterexample_target (ξ : EuclideanSpace ℝ (Fin 2)) :
    weightProd carlsonCounterexamplePhi carlsonCounterexampleAlphaZero ξ =
      carlsonCounterexamplePhi 1 ξ := by
  rw [weightProd_def, Fin.prod_univ_two]
  simp [carlsonCounterexampleAlphaZero]

private def rect2D (a b c d_hi : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | ξ 0 ∈ Set.Icc a b ∧ ξ 1 ∈ Set.Icc c d_hi}

private lemma measurableSet_rect2D (a b c d_hi : ℝ) :
    MeasurableSet (rect2D a b c d_hi) :=
  (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)

private lemma volume_rect2D (a b c d_hi : ℝ) :
    volume (rect2D a b c d_hi) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d_hi - c) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    (measurableSet_rect2D a b c d_hi).nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' rect2D a b c d_hi =
      Set.univ.pi ![Set.Icc a b, Set.Icc c d_hi] := by
    ext y
    simp only [Set.mem_preimage, rect2D, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hpre, volume_pi_pi, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, Real.volume_Icc, Real.volume_Icc]

private def stripRectMinus : Set (EuclideanSpace ℝ (Fin 2)) := rect2D (-2) (-1) 0 1
private def stripRectPlus : Set (EuclideanSpace ℝ (Fin 2)) := rect2D 1 2 0 1

private lemma measurableSet_stripRectMinus : MeasurableSet stripRectMinus :=
  measurableSet_rect2D (-2) (-1) 0 1

private lemma measurableSet_stripRectPlus : MeasurableSet stripRectPlus :=
  measurableSet_rect2D 1 2 0 1

private lemma volume_stripRectMinus : volume stripRectMinus = 1 := by
  rw [stripRectMinus, volume_rect2D]
  norm_num

private lemma volume_stripRectPlus : volume stripRectPlus = 1 := by
  rw [stripRectPlus, volume_rect2D]
  norm_num

private lemma disjoint_stripRectMinus_stripRectPlus :
    Disjoint stripRectMinus stripRectPlus := by
  rw [Set.disjoint_left]
  intro ξ hminus hplus
  have h1 : ξ 0 ≤ -1 := hminus.1.2
  have h2 : 1 ≤ ξ 0 := hplus.1.1
  linarith

private lemma phi_on_stripRectMinus {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ stripRectMinus) :
    carlsonCounterexamplePhi 0 ξ = 0 ∧ carlsonCounterexamplePhi 1 ξ = (Real.exp (-1) : ℂ) := by
  have hlo : -2 ≤ ξ 0 := hξ.1.1
  have hhi : ξ 0 ≤ -1 := hξ.1.2
  have habs : |ξ 0| = -ξ 0 := abs_of_neg (by linarith)
  refine ⟨(carlsonCounterexamplePhi_zero_eq_zero_iff ξ).mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [carlsonCounterexamplePhi_one_apply, max_eq_left (by linarith : ξ 0 - 2 ≤ 0), zero_mul,
    add_zero, min_eq_right (by linarith : ξ 0 ≤ 1), max_eq_left hhi]

private lemma phi_on_stripRectPlus {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ stripRectPlus) :
    carlsonCounterexamplePhi 0 ξ = 0 ∧ carlsonCounterexamplePhi 1 ξ = (Real.exp 1 : ℂ) := by
  have hlo : 1 ≤ ξ 0 := hξ.1.1
  have hhi : ξ 0 ≤ 2 := hξ.1.2
  have habs : |ξ 0| = ξ 0 := abs_of_pos (by linarith)
  refine ⟨(carlsonCounterexamplePhi_zero_eq_zero_iff ξ).mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [carlsonCounterexamplePhi_one_apply, max_eq_left (by linarith : ξ 0 - 2 ≤ 0), zero_mul,
    add_zero, min_eq_left hlo, max_eq_right (by norm_num)]

private def stripPairLp (c₁ c₂ : ℝ) : LpRd 2 2 :=
  indicatorConstLp 2 measurableSet_stripRectMinus
    (by rw [volume_stripRectMinus]; exact ENNReal.one_ne_top) (c₁ : ℂ) +
  indicatorConstLp 2 measurableSet_stripRectPlus
    (by rw [volume_stripRectPlus]; exact ENNReal.one_ne_top) (c₂ : ℂ)

private lemma coeFn_stripPairLp (c₁ c₂ : ℝ) :
    ∀ᵐ ξ ∂volume, (stripPairLp c₁ c₂ : LpRd 2 2) ξ =
      stripRectMinus.indicator (fun _ ↦ (c₁ : ℂ)) ξ +
        stripRectPlus.indicator (fun _ ↦ (c₂ : ℂ)) ξ := by
  have hfin_m : volume stripRectMinus ≠ ∞ := by
    rw [volume_stripRectMinus]; exact ENNReal.one_ne_top
  have hfin_p : volume stripRectPlus ≠ ∞ := by
    rw [volume_stripRectPlus]; exact ENNReal.one_ne_top
  filter_upwards [Lp.coeFn_add
      (indicatorConstLp 2 measurableSet_stripRectMinus hfin_m (c₁ : ℂ))
      (indicatorConstLp 2 measurableSet_stripRectPlus hfin_p (c₂ : ℂ)),
    indicatorConstLp_coeFn (p := 2) (s := stripRectMinus)
      (hs := measurableSet_stripRectMinus) (hμs := hfin_m) (c := (c₁ : ℂ)),
    indicatorConstLp_coeFn (p := 2) (s := stripRectPlus)
      (hs := measurableSet_stripRectPlus) (hμs := hfin_p) (c := (c₂ : ℂ))]
    with ξ hadd hm hp
  change (indicatorConstLp 2 measurableSet_stripRectMinus hfin_m (c₁ : ℂ) +
    indicatorConstLp 2 measurableSet_stripRectPlus hfin_p (c₂ : ℂ) : LpRd 2 2) ξ = _
  rw [hadd, Pi.add_apply, hm, hp]

private lemma norm_stripPairLp {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ‖stripPairLp c₁ c₂‖ = (c₁ ^ (2 : ℝ) + c₂ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  set g : LpRd 2 2 := stripPairLp c₁ c₂
  have hae : ∀ᵐ ξ ∂volume,
      ‖g ξ‖ₑ ^ (2 : ℝ) =
        stripRectMinus.indicator (fun _ ↦ ENNReal.ofReal (c₁ ^ (2 : ℝ))) ξ +
          stripRectPlus.indicator (fun _ ↦ ENNReal.ofReal (c₂ ^ (2 : ℝ))) ξ := by
    filter_upwards [coeFn_stripPairLp c₁ c₂] with ξ hξ
    rw [show g ξ = (stripPairLp c₁ c₂ : LpRd 2 2) ξ from rfl, hξ]
    by_cases hξm : ξ ∈ stripRectMinus
    · have hξp : ξ ∉ stripRectPlus :=
        Set.disjoint_left.mp disjoint_stripRectMinus_stripRectPlus hξm
      simp [Set.indicator_of_mem hξm, Set.indicator_of_notMem hξp, ← ofReal_norm,
        abs_of_nonneg hc₁, ENNReal.ofReal_rpow_of_nonneg hc₁ zero_le_two]
    · by_cases hξp : ξ ∈ stripRectPlus
      · simp [Set.indicator_of_notMem hξm, Set.indicator_of_mem hξp, ← ofReal_norm,
          abs_of_nonneg hc₂, ENNReal.ofReal_rpow_of_nonneg hc₂ zero_le_two]
      · simp [Set.indicator_of_notMem hξm, Set.indicator_of_notMem hξp,
          ENNReal.zero_rpow_of_pos zero_lt_two]
  have hlint : ∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (c₁ ^ (2 : ℝ) + c₂ ^ (2 : ℝ)) := by
    rw [lintegral_congr_ae hae,
      lintegral_add_left (measurable_const.indicator measurableSet_stripRectMinus),
      lintegral_indicator_const measurableSet_stripRectMinus,
      lintegral_indicator_const measurableSet_stripRectPlus,
      volume_stripRectMinus, volume_stripRectPlus, mul_one, mul_one,
      ← ENNReal.ofReal_add (Real.rpow_nonneg hc₁ 2) (Real.rpow_nonneg hc₂ 2)]
  have heLp : ENNReal.ofReal ‖g‖ =
      ENNReal.ofReal ((c₁ ^ (2 : ℝ) + c₂ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
    calc
      ENNReal.ofReal ‖g‖ = eLpNorm g 2 volume := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
      _ = (∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
        simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable g)
      _ = ENNReal.ofReal ((c₁ ^ (2 : ℝ) + c₂ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
        rw [hlint, ENNReal.ofReal_rpow_of_nonneg
          (add_nonneg (Real.rpow_nonneg hc₁ 2) (Real.rpow_nonneg hc₂ 2)) (by norm_num)]
  have hnn : 0 ≤ (c₁ ^ (2 : ℝ) + c₂ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hc₁ 2) (Real.rpow_nonneg hc₂ 2)) _
  have htr := congrArg ENNReal.toReal heLp
  rwa [ENNReal.toReal_ofReal (norm_nonneg g), ENNReal.toReal_ofReal hnn] at htr

/-- Explicit function $x_0 = \mathbf{1}_{[-2,-1]\times[0,1]} + \mathbf{1}_{[1,2]\times[0,1]} \in
\mathcal{W}_2^{\mathcal{A}}(\mathbb{R}^2)$ witnessing the failure of unconditional exactness in the
boundary-norm regime. -/
def carlsonCounterexampleElem :
    WeightedDomain 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha := by
  refine ⟨stripPairLp 1 1, ?_⟩
  simp only [mem_weightedDomain_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  refine ⟨?_, ?_, ?_⟩
  · refine (MemLp.zero (p := 2) (μ := volume)).ae_eq ?_
    filter_upwards [coeFn_stripPairLp 1 1] with ξ hξ
    change 0 = weightProd carlsonCounterexamplePhi (carlsonCounterexampleAlpha 0) ξ *
      (stripPairLp 1 1 : LpRd 2 2) ξ
    rw [weightProd_carlsonCounterexample_zero, hξ]
    by_cases hξm : ξ ∈ stripRectMinus
    · rw [(phi_on_stripRectMinus hξm).1, zero_mul]
    · by_cases hξp : ξ ∈ stripRectPlus
      · rw [(phi_on_stripRectPlus hξp).1, zero_mul]
      · simp [Set.indicator_of_notMem hξm, Set.indicator_of_notMem hξp]
  · refine (Lp.memLp (stripPairLp 1 1)).ae_eq ?_
    filter_upwards [] with ξ
    rw [weightProd_carlsonCounterexample_one, one_mul]
  · refine (Lp.memLp (stripPairLp (Real.exp (-2)) (Real.exp 2))).ae_eq ?_
    filter_upwards [coeFn_stripPairLp (Real.exp (-2)) (Real.exp 2), coeFn_stripPairLp 1 1]
      with ξ hh h1
    change (stripPairLp (Real.exp (-2)) (Real.exp 2) : LpRd 2 2) ξ =
      weightProd carlsonCounterexamplePhi (carlsonCounterexampleAlpha 2) ξ *
        (stripPairLp 1 1 : LpRd 2 2) ξ
    rw [hh, h1, weightProd_carlsonCounterexample_two]
    by_cases hξm : ξ ∈ stripRectMinus
    · have hξp : ξ ∉ stripRectPlus :=
        Set.disjoint_left.mp disjoint_stripRectMinus_stripRectPlus hξm
      simp only [Set.indicator_of_mem hξm, Set.indicator_of_notMem hξp,
        (phi_on_stripRectMinus hξm).2, add_zero, Complex.ofReal_one, mul_one,
        ← Complex.ofReal_pow, ← Real.rpow_two, ← Real.exp_mul]
      ring_nf
    · by_cases hξp : ξ ∈ stripRectPlus
      · simp only [Set.indicator_of_notMem hξm, Set.indicator_of_mem hξp,
          (phi_on_stripRectPlus hξp).2, zero_add, Complex.ofReal_one, mul_one,
          ← Complex.ofReal_pow, ← Real.rpow_two, ← Real.exp_mul]
        ring_nf
      · simp [Set.indicator_of_notMem hξm, Set.indicator_of_notMem hξp]

private lemma coe_carlsonCounterexampleElem :
    (carlsonCounterexampleElem : LpRd 2 2) = stripPairLp 1 1 :=
  rfl

/-- At `carlsonCounterexampleElem`, the first operator norm vanishes (`‖Λ_0_op x₀‖ = 0`). -/
theorem norm_weightOp_zero_carlsonCounterexampleElem :
    ‖weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 0
      carlsonCounterexampleElem‖ = 0 := by
  have hop0 : weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 0
      carlsonCounterexampleElem = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 0
        carlsonCounterexampleElem,
      Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      coeFn_stripPairLp 1 1] with ξ hop h0 hξ
    rw [hop, h0, Pi.zero_apply, weightProd_carlsonCounterexample_zero,
      coe_carlsonCounterexampleElem, hξ]
    by_cases hξm : ξ ∈ stripRectMinus
    · rw [(phi_on_stripRectMinus hξm).1, zero_mul]
    · by_cases hξp : ξ ∈ stripRectPlus
      · rw [(phi_on_stripRectPlus hξp).1, zero_mul]
      · simp [Set.indicator_of_notMem hξm, Set.indicator_of_notMem hξp]
  rw [hop0, norm_zero]

/-- At `carlsonCounterexampleElem`, the second operator norm equals $\sqrt{2}$. -/
theorem norm_weightOp_one_carlsonCounterexampleElem :
    ‖weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 1
      carlsonCounterexampleElem‖ = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
  have heq : weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 1
      carlsonCounterexampleElem = stripPairLp 1 1 := by
    apply Lp.ext
    filter_upwards [coeFn_weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 1
      carlsonCounterexampleElem] with ξ hop
    rw [hop, weightProd_carlsonCounterexample_one, one_mul, coe_carlsonCounterexampleElem]
  rw [heq]
  exact (norm_stripPairLp zero_le_one zero_le_one).trans (by norm_num)

/-- At `carlsonCounterexampleElem`, the third operator norm equals $(e^{-4} + e^4)^{1/2}$. -/
theorem norm_weightOp_two_carlsonCounterexampleElem :
    ‖weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 2
      carlsonCounterexampleElem‖ = (Real.exp (-4) + Real.exp 4) ^ ((1 : ℝ) / 2) := by
  have heq : weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 2
      carlsonCounterexampleElem = stripPairLp (Real.exp (-2)) (Real.exp 2) := by
    apply Lp.ext
    filter_upwards [coeFn_weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 2
        carlsonCounterexampleElem,
      coeFn_stripPairLp 1 1, coeFn_stripPairLp (Real.exp (-2)) (Real.exp 2)] with ξ hop h1 hh
    rw [hop, weightProd_carlsonCounterexample_two, coe_carlsonCounterexampleElem, h1, hh]
    by_cases hξm : ξ ∈ stripRectMinus
    · have hξp : ξ ∉ stripRectPlus :=
        Set.disjoint_left.mp disjoint_stripRectMinus_stripRectPlus hξm
      simp only [Set.indicator_of_mem hξm, Set.indicator_of_notMem hξp,
        (phi_on_stripRectMinus hξm).2, add_zero, Complex.ofReal_one, mul_one,
        ← Complex.ofReal_pow, ← Real.rpow_two, ← Real.exp_mul]
      ring_nf
    · by_cases hξp : ξ ∈ stripRectPlus
      · simp only [Set.indicator_of_notMem hξm, Set.indicator_of_mem hξp,
          (phi_on_stripRectPlus hξp).2, zero_add, Complex.ofReal_one, mul_one,
          ← Complex.ofReal_pow, ← Real.rpow_two, ← Real.exp_mul]
        ring_nf
      · simp [Set.indicator_of_notMem hξm, Set.indicator_of_notMem hξp]
  rw [heq, norm_stripPairLp (Real.exp_nonneg _) (Real.exp_nonneg _),
    ← Real.exp_mul, ← Real.exp_mul]
  ring_nf

/-- Value of the general Carlson convex-combination minimum at `carlsonCounterexampleElem`. -/
theorem sInf_carlsonCounterexampleElem_eq :
    sInf (convexComboProds carlsonCounterexampleAlpha
      (opNormTuple (weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha)
        carlsonCounterexampleElem)
      carlsonCounterexampleAlphaZero) =
      (2 * (Real.exp (-4) + Real.exp 4)) ^ ((1 : ℝ) / 4) := by
  have he4_nn : 0 ≤ Real.exp (-4) + Real.exp 4 :=
    add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  rw [sInf_convexComboProds_carlsonCounterexample, opNormTuple_apply, opNormTuple_apply,
    norm_weightOp_one_carlsonCounterexampleElem, norm_weightOp_two_carlsonCounterexampleElem,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul he4_nn,
    show ((1 : ℝ) / 2) * ((1 : ℝ) / 2) = (1 : ℝ) / 4 by norm_num,
    ← Real.mul_rpow zero_le_two he4_nn]

/-- Exact value of the extremal target norm `supTargetNorm` at `carlsonCounterexampleElem`:
every admissible element is forced to vanish outside `|ξ 0| ∈ [1, 2]`, yielding
$\sup_{\|\Lambda_j x\| \le \|\Lambda_j x_0\|} \|\Lambda_0 x\| = (e^{-2} + e^2)^{1/2}$. -/
theorem supTargetNorm_carlsonCounterexampleElem_eq :
    supTargetNorm
      (weightTargetOp 2 continuous_carlsonCounterexamplePhi nonneg_carlsonCounterexampleAlpha
        mem_convexHull_carlsonCounterexampleAlphaZero)
      (weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha)
      (opNormTuple (weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha)
        carlsonCounterexampleElem) =
      ENNReal.ofReal ((Real.exp (-2) + Real.exp 2) ^ ((1 : ℝ) / 2)) := by
  set Λ₀ := weightTargetOp 2 continuous_carlsonCounterexamplePhi
    nonneg_carlsonCounterexampleAlpha mem_convexHull_carlsonCounterexampleAlphaZero
  set Λ := weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha
  set δ₀ := opNormTuple Λ carlsonCounterexampleElem
  apply le_antisymm
  · rw [supTargetNorm_def]
    refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    have hx0_zero : Λ 0 x = 0 := by
      have hle : ‖Λ 0 x‖ ≤ 0 := by
        have h0 := hx 0
        dsimp only [δ₀, Λ] at h0 ⊢
        rwa [opNormTuple_apply, norm_weightOp_zero_carlsonCounterexampleElem] at h0
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hx1_le : ‖Λ 1 x‖ ^ (2 : ℝ) ≤ 2 := by
      have hle : ‖Λ 1 x‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 := hx 1
        dsimp only [δ₀, Λ] at h1 ⊢
        rwa [opNormTuple_apply, norm_weightOp_one_carlsonCounterexampleElem] at h1
      calc
        ‖Λ 1 x‖ ^ (2 : ℝ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hle zero_le_two
        _ = 2 := by rw [← Real.rpow_mul zero_le_two]; norm_num
    have hx2_le : ‖Λ 2 x‖ ^ (2 : ℝ) ≤ Real.exp (-4) + Real.exp 4 := by
      have he4_nn : 0 ≤ Real.exp (-4) + Real.exp 4 :=
        add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
      have hle : ‖Λ 2 x‖ ≤ (Real.exp (-4) + Real.exp 4) ^ ((1 : ℝ) / 2) := by
        have h2 := hx 2
        dsimp only [δ₀, Λ] at h2 ⊢
        rwa [opNormTuple_apply, norm_weightOp_two_carlsonCounterexampleElem] at h2
      calc
        ‖Λ 2 x‖ ^ (2 : ℝ) ≤ ((Real.exp (-4) + Real.exp 4) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hle zero_le_two
        _ = Real.exp (-4) + Real.exp 4 := by
          rw [← Real.rpow_mul he4_nn, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, Real.rpow_one]
    set C_exp : ℝ := Real.exp 2 + Real.exp (-2)
    have hC_pos : 0 < C_exp := add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hae_ident : ∀ᵐ ξ ∂volume,
        ENNReal.ofReal C_exp * ‖(Λ₀ x : LpRd 2 2) ξ‖ₑ ^ (2 : ℝ) =
          ‖(Λ 1 x : LpRd 2 2) ξ‖ₑ ^ (2 : ℝ) + ‖(Λ 2 x : LpRd 2 2) ξ‖ₑ ^ (2 : ℝ) := by
      filter_upwards [coeFn_weightTargetOp 2 continuous_carlsonCounterexamplePhi
          nonneg_carlsonCounterexampleAlpha mem_convexHull_carlsonCounterexampleAlphaZero x,
        coeFn_weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 0 x,
        hx0_zero ▸ Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
        coeFn_weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 1 x,
        coeFn_weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha 2 x]
        with ξ htarget h0 h0z h1 h2
      have hreal : C_exp * ‖(Λ₀ x : LpRd 2 2) ξ‖ ^ (2 : ℝ) =
          ‖(Λ 1 x : LpRd 2 2) ξ‖ ^ (2 : ℝ) + ‖(Λ 2 x : LpRd 2 2) ξ‖ ^ (2 : ℝ) := by
        rw [htarget, h1, h2, weightProd_carlsonCounterexample_target,
          weightProd_carlsonCounterexample_one, weightProd_carlsonCounterexample_two, one_mul,
          norm_mul, norm_mul, norm_pow, ← Real.rpow_two ‖carlsonCounterexamplePhi 1 ξ‖,
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) 2) (norm_nonneg _),
          ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * 2 = 4 by norm_num]
        have hmul0 : carlsonCounterexamplePhi 0 ξ * (x : LpRd 2 2) ξ = 0 := by
          rw [← weightProd_carlsonCounterexample_zero, ← h0, h0z, Pi.zero_apply]
        rcases mul_eq_zero.mp hmul0 with hφ0 | hx0
        · obtain ⟨ha1, ha2⟩ := (carlsonCounterexamplePhi_zero_eq_zero_iff ξ).mp hφ0
          have hid := exp_sq_identity_of_or (norm_carlsonCounterexamplePhi_one_of_abs_mem ha1 ha2)
          calc
            C_exp * (‖carlsonCounterexamplePhi 1 ξ‖ ^ (2 : ℝ) * ‖(x : LpRd 2 2) ξ‖ ^ (2 : ℝ))
                = (C_exp * ‖carlsonCounterexamplePhi 1 ξ‖ ^ (2 : ℝ)) *
                    ‖(x : LpRd 2 2) ξ‖ ^ (2 : ℝ) := by ring
            _ = (1 + ‖carlsonCounterexamplePhi 1 ξ‖ ^ (4 : ℝ)) *
                  ‖(x : LpRd 2 2) ξ‖ ^ (2 : ℝ) := by rw [hid]
            _ = ‖(x : LpRd 2 2) ξ‖ ^ (2 : ℝ) +
                  ‖carlsonCounterexamplePhi 1 ξ‖ ^ (4 : ℝ) * ‖(x : LpRd 2 2) ξ‖ ^ (2 : ℝ) := by
                ring
        · rw [hx0, norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
          ring
      have h_enn := congrArg ENNReal.ofReal hreal
      rwa [ENNReal.ofReal_mul hC_pos.le,
        ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) 2)
          (Real.rpow_nonneg (norm_nonneg _) 2),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        ofReal_norm, ofReal_norm, ofReal_norm] at h_enn
    have hlint_sq : ∀ f : LpRd 2 2,
        ∫⁻ ξ, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume = ENNReal.ofReal (‖f‖ ^ (2 : ℝ)) := by
      intro f
      have heLp : (∫⁻ ξ, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) = ENNReal.ofReal ‖f‖ := by
        calc
          (∫⁻ ξ, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2)
              = eLpNorm f 2 volume := by
                simpa using (eLpNorm_eq_lintegral_rpow_eNorm_toReal
                  (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
                  (Lp.aestronglyMeasurable f)).symm
          _ = ENNReal.ofReal ‖f‖ := by
                rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
      have hpow := congrArg (fun t : ℝ≥0∞ ↦ t ^ (2 : ℝ)) heLp
      rwa [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg f) zero_le_two] at hpow
    have h_int_eq : ENNReal.ofReal (C_exp * ‖Λ₀ x‖ ^ (2 : ℝ)) =
        ENNReal.ofReal (‖Λ 1 x‖ ^ (2 : ℝ) + ‖Λ 2 x‖ ^ (2 : ℝ)) := by
      have hlhs : ∫⁻ ξ, ENNReal.ofReal C_exp * ‖(Λ₀ x : LpRd 2 2) ξ‖ₑ ^ (2 : ℝ) ∂volume =
          ENNReal.ofReal (C_exp * ‖Λ₀ x‖ ^ (2 : ℝ)) := by
        rw [lintegral_const_mul'' _ (((Lp.aestronglyMeasurable (Λ₀ x)).eNorm).pow_const 2),
          hlint_sq (Λ₀ x), ← ENNReal.ofReal_mul hC_pos.le]
      have hrhs : ∫⁻ ξ, (‖(Λ 1 x : LpRd 2 2) ξ‖ₑ ^ (2 : ℝ) +
          ‖(Λ 2 x : LpRd 2 2) ξ‖ₑ ^ (2 : ℝ)) ∂volume =
          ENNReal.ofReal (‖Λ 1 x‖ ^ (2 : ℝ) + ‖Λ 2 x‖ ^ (2 : ℝ)) := by
        rw [lintegral_add_left' (((Lp.aestronglyMeasurable (Λ 1 x)).eNorm).pow_const 2),
          hlint_sq (Λ 1 x), hlint_sq (Λ 2 x),
          ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) 2)
            (Real.rpow_nonneg (norm_nonneg _) 2)]
      rw [← hlhs, ← hrhs]
      exact lintegral_congr_ae hae_ident
    have hreal_eq : C_exp * ‖Λ₀ x‖ ^ (2 : ℝ) = ‖Λ 1 x‖ ^ (2 : ℝ) + ‖Λ 2 x‖ ^ (2 : ℝ) := by
      have htr := congrArg ENNReal.toReal h_int_eq
      rwa [ENNReal.toReal_ofReal (mul_nonneg hC_pos.le (Real.rpow_nonneg (norm_nonneg _) 2)),
        ENNReal.toReal_ofReal
          (add_nonneg (Real.rpow_nonneg (norm_nonneg _) 2)
            (Real.rpow_nonneg (norm_nonneg _) 2))] at htr
    have hC_sq : C_exp * (Real.exp (-2) + Real.exp 2) =
        2 + (Real.exp (-4) + Real.exp 4) := by
      dsimp only [C_exp]
      have h1 : Real.exp 2 * Real.exp (-2) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by
        rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (-2) * Real.exp (-2) = Real.exp (-4) := by
        rw [← Real.exp_add]; ring_nf
      linarith
    have hsq_le : ‖Λ₀ x‖ ^ (2 : ℝ) ≤ Real.exp (-2) + Real.exp 2 := by
      have hmul_le : C_exp * ‖Λ₀ x‖ ^ (2 : ℝ) ≤ C_exp * (Real.exp (-2) + Real.exp 2) := by
        linarith
      exact le_of_mul_le_mul_left hmul_le hC_pos
    have hhalf := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) 2) hsq_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_one] at hhalf
  · have hnorm_x₀ : ‖Λ₀ carlsonCounterexampleElem‖ =
        (Real.exp (-2) + Real.exp 2) ^ ((1 : ℝ) / 2) := by
      have heq : Λ₀ carlsonCounterexampleElem = stripPairLp (Real.exp (-1)) (Real.exp 1) := by
        apply Lp.ext
        filter_upwards [coeFn_weightTargetOp 2 continuous_carlsonCounterexamplePhi
            nonneg_carlsonCounterexampleAlpha mem_convexHull_carlsonCounterexampleAlphaZero
            carlsonCounterexampleElem,
          coeFn_stripPairLp 1 1, coeFn_stripPairLp (Real.exp (-1)) (Real.exp 1)]
          with ξ hop h1 hh
        rw [hop, weightProd_carlsonCounterexample_target, coe_carlsonCounterexampleElem, h1, hh]
        by_cases hξm : ξ ∈ stripRectMinus
        · have hξp : ξ ∉ stripRectPlus :=
            Set.disjoint_left.mp disjoint_stripRectMinus_stripRectPlus hξm
          simp [Set.indicator_of_mem hξm, Set.indicator_of_notMem hξp,
            (phi_on_stripRectMinus hξm).2]
        · by_cases hξp : ξ ∈ stripRectPlus
          · simp [Set.indicator_of_notMem hξm, Set.indicator_of_mem hξp,
              (phi_on_stripRectPlus hξp).2]
          · simp [Set.indicator_of_notMem hξm, Set.indicator_of_notMem hξp]
      rw [heq, norm_stripPairLp (Real.exp_nonneg _) (Real.exp_nonneg _),
        ← Real.exp_mul, ← Real.exp_mul]
      ring_nf
    rw [← hnorm_x₀]
    exact le_supTargetNorm_opNormTuple Λ₀ Λ carlsonCounterexampleElem

/-- Strict gap between `supTargetNorm` and `sInf (convexComboProds ...)` at
`carlsonCounterexampleElem`. -/
theorem supTargetNorm_carlsonCounterexampleElem_lt :
    supTargetNorm
      (weightTargetOp 2 continuous_carlsonCounterexamplePhi nonneg_carlsonCounterexampleAlpha
        mem_convexHull_carlsonCounterexampleAlphaZero)
      (weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha)
      (opNormTuple (weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha)
        carlsonCounterexampleElem) <
      ENNReal.ofReal
        (sInf (convexComboProds carlsonCounterexampleAlpha
          (opNormTuple (weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha)
            carlsonCounterexampleElem)
          carlsonCounterexampleAlphaZero)) := by
  rw [supTargetNorm_carlsonCounterexampleElem_eq, sInf_carlsonCounterexampleElem_eq]
  set A : ℝ := Real.exp (-2) + Real.exp 2
  set B : ℝ := 2 * (Real.exp (-4) + Real.exp 4)
  have hA_pos : 0 < A := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hB_pos : 0 < B := mul_pos zero_lt_two (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have hsq_lt : A ^ (2 : ℕ) < B := by
    have hdiff : B - A ^ (2 : ℕ) = (Real.exp 2 - Real.exp (-2)) ^ (2 : ℕ) := by
      dsimp only [A, B]
      have h1 : Real.exp (-2) * Real.exp 2 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by
        rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (-2) * Real.exp (-2) = Real.exp (-4) := by
        rw [← Real.exp_add]; ring_nf
      linarith
    have hexp_gt : Real.exp (-2) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    have hpos_sq : 0 < (Real.exp 2 - Real.exp (-2)) ^ (2 : ℕ) := sq_pos_of_pos (by linarith)
    linarith
  have hreal_lt : A ^ ((1 : ℝ) / 2) < B ^ ((1 : ℝ) / 4) := by
    have h1 : A ^ ((1 : ℝ) / 2) = (A ^ (2 : ℕ)) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hA_pos.le]
      norm_num
    rw [h1]
    exact Real.rpow_lt_rpow (sq_nonneg A) hsq_lt (by norm_num)
  exact ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hB_pos _) |>.mpr hreal_lt

/-- **Counterexample to unconditional general Carlson exactness**: continuity of $\varphi$,
`HasFullModulusRange φ`, nonnegative exponents, and convex-hull membership alone do not suffice for
exactness of the $N$-operator Carlson inequality when a component of $\varphi$ vanishes on a set of
positive Lebesgue measure. -/
theorem not_isExactInequalityReal_carlsonCounterexample :
    ¬IsExactInequalityReal
      (weightTargetOp 2 continuous_carlsonCounterexamplePhi nonneg_carlsonCounterexampleAlpha
        mem_convexHull_carlsonCounterexampleAlphaZero)
      (weightOp 2 carlsonCounterexamplePhi carlsonCounterexampleAlpha)
      (fun d ↦ sInf (convexComboProds carlsonCounterexampleAlpha d
        carlsonCounterexampleAlphaZero)) := by
  rw [isExactInequalityReal_def]
  rintro ⟨-, hno⟩
  exact hno ⟨carlsonCounterexampleElem, supTargetNorm_carlsonCounterexampleElem_lt⟩

end BoundaryNormCounterexample

/-! ### Repaired General Exactness and Unconditional Active-Simplex Exactness -/

section RepairedAndSimplexExactness

/-- At the zero norm tuple `0 : Fin N → ℝ`, `sInf (convexComboProds α 0 α₀)` equals `0` whenever
`α₀ ∈ convexHull ℝ (Set.range α)`. -/
theorem sInf_convexComboProds_zero {k N : ℕ} {α : Fin N → Fin k → ℝ} {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    sInf (convexComboProds α 0 α₀) = 0 := by
  obtain ⟨w, hw₀, hw₁, hw_α⟩ := mem_convexHull_range_iff.mp hα₀
  have hex_pos : ∃ j₀ : Fin N, 0 < w j₀ := by
    by_contra hall
    push Not at hall
    have hw_zero : ∀ j : Fin N, w j = 0 := fun j ↦ le_antisymm (hall j) (hw₀ j)
    simp [hw_zero] at hw₁
  obtain ⟨j₀, hj₀_pos⟩ := hex_pos
  have hprod0 : ∏ j : Fin N, (0 : Fin N → ℝ) j ^ w j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀)
      (by rw [Pi.zero_apply, Real.zero_rpow hj₀_pos.ne'])
  have hleast := isLeast_sInf_convexComboProds (d := (0 : Fin N → ℝ)) (fun _ ↦ le_rfl) hα₀
  have hle0 : sInf (convexComboProds α 0 α₀) ≤ 0 :=
    hprod0 ▸ hleast.2 (mem_convexComboProds.mpr ⟨w, hw₀, hw₁, hw_α, rfl⟩)
  obtain ⟨w', -, -, -, hw'_eq⟩ := mem_convexComboProds.mp hleast.1
  have hge0 : 0 ≤ sInf (convexComboProds α 0 α₀) := by
    rw [hw'_eq]
    exact Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg le_rfl (w' j)
  exact le_antisymm hle0 hge0

/-- When every component $\varphi_r$ is nonzero almost everywhere and $x \ne 0$, every coordinate
of `opNormTuple (weightOp p φ α) x` is strictly positive. -/
theorem opNormTuple_weightOp_pos_of_ae_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_nz : ∀ r, ∀ᵐ ξ ∂volume, φ r ξ ≠ 0)
    (α : Fin N → Fin k → ℝ) {x : WeightedDomain p φ α} (hx : x ≠ 0) (j : Fin N) :
    0 < opNormTuple (weightOp p φ α) x j := by
  rw [opNormTuple_apply, norm_pos_iff]
  intro hop0
  apply hx
  ext1
  apply Lp.ext
  have hφ_all : ∀ᵐ ξ ∂volume, ∀ r : Fin k, φ r ξ ≠ 0 := eventually_all.mpr hφ_nz
  filter_upwards [hφ_all, coeFn_weightOp p φ α j x,
    hop0 ▸ Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
    Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ hnz hop h0 h0x
  rw [Submodule.coe_zero, h0x, Pi.zero_apply]
  have hmul0 : weightProd φ (α j) ξ * (x : LpRd p d) ξ = 0 := by
    rw [← hop, h0, Pi.zero_apply]
  have hw_ne : weightProd φ (α j) ξ ≠ 0 := by
    rw [← norm_pos_iff, norm_weightProd]
    exact weightAbsProd_pos_of_pos (α j) fun r ↦ norm_pos_iff.mpr (hnz r)
  exact (mul_eq_zero.mp hmul0).resolve_left hw_ne

/-- Under almost-everywhere nonvanishing of each component $\varphi_r$, `supTargetNorm` at
`opNormTuple (weightOp p φ α) x` equals `sInf (convexComboProds ...)` for every $x$ (including
$x = 0$). -/
theorem supTargetNorm_weightOp_opNormTuple_eq_of_ae_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {k d N : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) (hφ_nz : ∀ r, ∀ᵐ ξ ∂volume, φ r ξ ≠ 0)
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (x : WeightedDomain p φ α) :
    supTargetNorm (weightTargetOp p hφ_cont hα hα₀) (weightOp p φ α)
      (opNormTuple (weightOp p φ α) x) =
      ENNReal.ofReal (sInf (convexComboProds α (opNormTuple (weightOp p φ α) x) α₀)) := by
  by_cases hx : x = 0
  · subst hx
    rw [opNormTuple_zero]
    have hle := supTargetNorm_weightOp_le_sInf_convexComboProds p hφ_cont hα
      (δ := (0 : Fin N → ℝ)) (fun _ ↦ le_rfl) hα₀
    rw [sInf_convexComboProds_zero hα₀, ENNReal.ofReal_zero] at hle ⊢
    exact le_bot_iff.mp hle
  · exact supTargetNorm_weightOp_eq_sInf_convexComboProds p hφ_cont hφ_range hα
      (opNormTuple_weightOp_pos_of_ae_ne_zero p hφ_nz α hx) hα₀

/-- **Sharp general Carlson exactness theorem**: when each continuous weight component $\varphi_r$
is nonzero almost everywhere on $\mathbb{R}^d$ and $\varphi$ satisfies `HasFullModulusRange`, the
general multiplicative Carlson-type inequality
$\|\varphi^{\alpha^0} x\|_{L_p} \le \min_\theta \prod_{j=1}^N \|\varphi^{\alpha^j} x\|^{\theta_j}$
is exact on $\mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d)$ for all $1 \le p \le \infty$. -/
theorem isExactInequalityReal_carlson_of_ae_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) (hφ_nz : ∀ r, ∀ᵐ ξ ∂volume, φ r ξ ≠ 0)
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    IsExactInequalityReal
      (weightTargetOp p hφ_cont hα hα₀)
      (weightOp p φ α)
      (fun d_norm ↦ sInf (convexComboProds α d_norm α₀)) := by
  refine isExactInequalityReal_of_supTargetNorm_eq
    (weightTargetOp p hφ_cont hα hα₀) (weightOp p φ α)
    (fun x ↦ (norm_nonneg _).trans (norm_weightTargetOp_le_sInf_convexComboProds p hφ_cont hα
      hα₀ x))
    (supTargetNorm_weightOp_opNormTuple_eq_of_ae_ne_zero p hφ_cont hφ_range hφ_nz hα hα₀)

/-- Single-component (`k = 1`) two-point Carlson exactness under almost-everywhere nonvanishing of
$\varphi_0$. -/
theorem isExactInequalityReal_twoPoint_of_ae_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] {d N : ℕ}
    {φ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) (hφ_nz : ∀ r, ∀ᵐ ξ ∂volume, φ r ξ ≠ 0)
    {α : Fin N → Fin 1 → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    IsExactInequalityReal
      (weightTargetOp p hφ_cont hα hα₀)
      (weightOp p φ α)
      (fun d_norm ↦ sInf (twoPointComboProds α d_norm α₀)) := by
  have hgen := isExactInequalityReal_carlson_of_ae_ne_zero p hφ_cont hφ_range hφ_nz hα hα₀
  rw [isExactInequalityReal_def] at hgen ⊢
  refine ⟨fun x ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ hgen.2 ⟨x₀, ?_⟩⟩
  · rw [sInf_twoPointComboProds_eq (opNormTuple_nonneg _ x) hα₀]
    exact hgen.1 x
  · rwa [← sInf_twoPointComboProds_eq (opNormTuple_nonneg _ x₀) hα₀]

/-- Extremal norm identity on any affinely independent active simplex `(idx, θ)` with positive
weights summing to `1` and `∑ s, θ s • α (idx s) = α₀`, requiring no nonvanishing assumption on
$\varphi$. -/
theorem supTargetNorm_subfamily_weightOp_opNormTuple_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {k d N l : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (idx : Fin l ↪ Fin N) {θ : Fin l → ℝ} (hθ_pos : ∀ s, 0 < θ s)
    (hθ_sum : ∑ s, θ s = 1) (hcomb : ∑ s, θ s • α (idx s) = α₀)
    (haff : AffineIndependent ℝ (fun s ↦ α (idx s)))
    (x : WeightedDomain p φ α) :
    supTargetNorm (weightTargetOp p hφ_cont hα hα₀) (fun s ↦ weightOp p φ α (idx s))
      (opNormTuple (fun s ↦ weightOp p φ α (idx s)) x) =
      ENNReal.ofReal
        (∏ s : Fin l, opNormTuple (fun s ↦ weightOp p φ α (idx s)) x s ^ θ s) := by
  set Λ₀ := weightTargetOp p hφ_cont hα hα₀
  set Λ_sub : Fin l → WeightedDomain p φ α →ₗ[ℂ] LpRd p d := fun s ↦ weightOp p φ α (idx s)
  set d_sub : Fin l → ℝ := opNormTuple Λ_sub x
  apply le_antisymm
  · rw [supTargetNorm_def]
    refine iSup₂_le fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
    refine (norm_weightTargetOp_le_simplex_prod p hφ_cont hα hα₀ idx (fun s ↦ (hθ_pos s).le)
      hθ_sum hcomb z).trans ?_
    refine Finset.prod_le_prod₀ (fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) (θ s)) (fun s _ ↦ ?_)
    exact Real.rpow_le_rpow (norm_nonneg _) (hz s) (hθ_pos s).le
  · by_cases hzero : ∃ s₀ : Fin l, d_sub s₀ = 0
    · obtain ⟨s₀, hs₀⟩ := hzero
      have hprod0 : ∏ s : Fin l, d_sub s ^ θ s = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s₀)
          (by rw [hs₀, Real.zero_rpow (hθ_pos s₀).ne'])
      simp [hprod0]
    · push Not at hzero
      have hd_pos : ∀ s : Fin l, 0 < d_sub s := fun s ↦
        lt_of_le_of_ne (opNormTuple_nonneg Λ_sub x s) (hzero s).symm
      have hα₀_sub : α₀ ∈ convexHull ℝ (Set.range (α ∘ idx)) :=
        mem_convexHull_range_iff.mpr ⟨θ, fun s ↦ (hθ_pos s).le, hθ_sum, hcomb⟩
      have hleast := isLeast_sInf_convexComboProds (fun s ↦ (hd_pos s).le) hα₀_sub
      obtain ⟨w', -, hw'₁, hw'_α, hw'_eq⟩ := mem_convexComboProds.mp hleast.1
      have hw'_eq_θ : w' = θ := by
        refine (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
          (fun s ↦ α (idx s))).mp haff w' θ hw'₁ hθ_sum ?_
        rw [Finset.affineCombination_eq_linear_combination Finset.univ _ w' hw'₁,
          Finset.affineCombination_eq_linear_combination Finset.univ _ θ hθ_sum]
        exact hw'_α.trans hcomb.symm
      have hexp_eq : Real.exp (-upperEnvelope (α ∘ idx) d_sub α₀) =
          ∏ s : Fin l, d_sub s ^ θ s := by
        rw [← sInf_convexComboProds_eq_exp_neg_upperEnvelope hd_pos hα₀_sub, hw'_eq, hw'_eq_θ]
      rw [← hexp_eq]
      exact le_supTargetNorm_subfamily_weightOp p hφ_cont hφ_range hα hα₀ idx hd_pos

/-- **Unconditional active-simplex Carlson exactness**: for any continuous $\varphi$ satisfying
`HasFullModulusRange` (even when components of $\varphi$ vanish on sets of positive measure) and
any affinely independent active simplex `idx : Fin l ↪ Fin N` with positive weights `θ` summing to
`1` and `∑ s, θ s • α (idx s) = α₀`, the multiplicative inequality
$\|\varphi^{\alpha^0} x\|_{L_p} \le \prod_{s=1}^l \|\varphi^{\alpha^{j_s}} x\|_{L_p}^{\theta_s}$
is exact on $\mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d)$. -/
theorem isExactInequalityReal_simplex_weightOp (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (idx : Fin l ↪ Fin N) {θ : Fin l → ℝ} (hθ_pos : ∀ s, 0 < θ s)
    (hθ_sum : ∑ s, θ s = 1) (hcomb : ∑ s, θ s • α (idx s) = α₀)
    (haff : AffineIndependent ℝ (fun s ↦ α (idx s))) :
    IsExactInequalityReal
      (weightTargetOp p hφ_cont hα hα₀)
      (fun s ↦ weightOp p φ α (idx s))
      (fun d_sub ↦ ∏ s : Fin l, d_sub s ^ θ s) := by
  refine isExactInequalityReal_of_supTargetNorm_eq
    (weightTargetOp p hφ_cont hα hα₀) (fun s ↦ weightOp p φ α (idx s))
    (fun x ↦ Finset.prod_nonneg fun s _ ↦
      Real.rpow_nonneg (opNormTuple_nonneg _ x s) (θ s))
    (supTargetNorm_subfamily_weightOp_opNormTuple_eq p hφ_cont hφ_range hα hα₀ idx
      hθ_pos hθ_sum hcomb haff)

end RepairedAndSimplexExactness

/-! ### Unconditional Concrete Examples: Weyl and Anisotropic Symbols -/

section ConcreteCarlsonExamples

/-- Unconditional Weyl Carlson-type inequality and attained minimum for $\varphi(\xi) = i \xi$:
$\||\xi|^{\alpha^0} x\|_{L_p} \le \min_\theta \prod_{j=1}^N \||\xi|^{\alpha^j} x\|_{L_p}^{\theta_j}$
for all $1 \le p \le \infty$ and all dimensions $d \ge 0$. -/
theorem norm_weyl_weightTargetOp_le_sInf (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) {N : ℕ}
    {α : Fin N → Fin d → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin d → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (x : WeightedDomain p (weylSymbol d) α) :
    IsLeast (convexComboProds α (opNormTuple (weightOp p (weylSymbol d) α) x) α₀)
      (sInf (convexComboProds α (opNormTuple (weightOp p (weylSymbol d) α) x) α₀)) ∧
    ‖weightTargetOp p (continuous_weylSymbol d) hα hα₀ x‖ ≤
      sInf (convexComboProds α (opNormTuple (weightOp p (weylSymbol d) α) x) α₀) :=
  isLeast_carlsonBound_weightOp p (continuous_weylSymbol d) hα hα₀ x

/-- **Unconditional Weyl Carlson exact inequality**: for $\varphi(\xi) = i \xi$ (`weylSymbol d`),
any $1 \le p \le \infty$, any dimension $d \in \mathbb{N}$, nonnegative multi-exponents
$\alpha^1, \ldots, \alpha^N \in \mathbb{R}_+^d$, and $\alpha^0 \in \mathrm{co}\{\alpha^1, \ldots,
\alpha^N\}$, the multiplicative Carlson-type inequality is exact on
$\mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d)$. -/
theorem isExactInequalityReal_weyl_carlson (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) {N : ℕ}
    {α : Fin N → Fin d → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin d → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    IsExactInequalityReal
      (weightTargetOp p (continuous_weylSymbol d) hα hα₀)
      (weightOp p (weylSymbol d) α)
      (fun d_norm ↦ sInf (convexComboProds α d_norm α₀)) :=
  isExactInequalityReal_carlson_of_ae_ne_zero p (continuous_weylSymbol d)
    (hasFullModulusRange_weylSymbol d) (ae_ne_zero_weylSymbol d) hα hα₀

/-- Unconditional two-point Carlson-type inequality and attained minimum for the anisotropic symbol
$\psi_\theta(\xi) = (\sum_{r=1}^d |\xi_r|^\theta)^{2/\theta}$ ($\theta > 0$):
$\|\psi_\theta^{\alpha^0} x\|_{L_p} \le \min_{j_1, j_2, \lambda}
\|\psi_\theta^{\alpha^{j_1}} x\|_{L_p}^\lambda \|\psi_\theta^{\alpha^{j_2}} x\|_{L_p}^{1-\lambda}$.
-/
theorem norm_anisotropic_weightTargetOp_le_sInf_twoPoint (p : ℝ≥0∞) [Fact (1 ≤ p)] {d N : ℕ}
    {θ : ℝ} (hθ : 0 < θ) {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (x : WeightedDomain p (anisotropicSymbol d θ) α) :
    IsLeast (twoPointComboProds α (opNormTuple (weightOp p (anisotropicSymbol d θ) α) x) α₀)
      (sInf (twoPointComboProds α (opNormTuple (weightOp p (anisotropicSymbol d θ) α) x) α₀)) ∧
    ‖weightTargetOp p (continuous_anisotropicSymbol d hθ) hα hα₀ x‖ ≤
      sInf (twoPointComboProds α (opNormTuple (weightOp p (anisotropicSymbol d θ) α) x) α₀) := by
  have hd_nn := opNormTuple_nonneg (weightOp p (anisotropicSymbol d θ) α) x
  have heq := sInf_twoPointComboProds_eq hd_nn hα₀
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact isLeast_twoPointComboProds hd_nn hα₀
  · rw [heq]
    exact norm_weightTargetOp_le_sInf_convexComboProds p (continuous_anisotropicSymbol d hθ)
      hα hα₀ x

/-- **Unconditional anisotropic two-point Carlson exact inequality**: for $d \ge 1$, $\theta > 0$,
$1 \le p \le \infty$, nonnegative exponents $\alpha^1, \ldots, \alpha^N \in \mathbb{R}_+^1$, and
$\alpha^0 \in \mathrm{co}\{\alpha^1, \ldots, \alpha^N\}$, the two-point multiplicative Carlson-type
inequality for $\psi_\theta(\xi) = (\sum_{r=1}^d |\xi_r|^\theta)^{2/\theta}$ is exact on
$\mathcal{W}_p^{\mathcal{A}}(\mathbb{R}^d)$. -/
theorem isExactInequalityReal_anisotropic_carlson (p : ℝ≥0∞) [Fact (1 ≤ p)] {d N : ℕ}
    (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 < θ) {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    IsExactInequalityReal
      (weightTargetOp p (continuous_anisotropicSymbol d hθ) hα hα₀)
      (weightOp p (anisotropicSymbol d θ) α)
      (fun d_norm ↦ sInf (twoPointComboProds α d_norm α₀)) :=
  isExactInequalityReal_twoPoint_of_ae_ne_zero p (continuous_anisotropicSymbol d hθ)
    (hasFullModulusRange_anisotropicSymbol hd hθ) (ae_ne_zero_anisotropicSymbol hd hθ) hα hα₀

end ConcreteCarlsonExamples

end Papers.arxiv_2504_09139
