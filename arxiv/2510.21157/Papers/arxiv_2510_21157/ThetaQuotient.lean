module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.QSeriesIdentities
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Jacobi Theta Quotient Identity for Bilateral Alternating $q$-Series

Formalization of the Jacobi theta quotient identity (`eq:thetaid`, Section 2 `subsec:someqids`)
from Frank Garvan and Avi Mukhopadhyay, *Transformation of third order mock theta functions and
new $q$-series identities* (`arXiv:2510.21157`):

$$
\sum_{n = -\infty}^{\infty} (-1)^n q^{n^2} z^n \frac{1 - z q^{2n}}{1 + z q^{2n}}
= \frac{\Theta(z, q^2)\,\Theta(-z q, q^2)\,\Theta_3(q)}{\Theta(-z, q^2)},
$$

where $\Theta(z, q) = (z; q)_\infty (z^{-1} q; q)_\infty (q; q)_\infty$ and
$\Theta_3(q) = \sum_{n = -\infty}^{\infty} q^{n^2}$.

## Main declarations

* `Papers.arxiv_2510_21157.jacobiThetaProd`: Jacobi triple product
  $\Theta(z, q) = (z; q)_\infty (z^{-1} q; q)_\infty (q; q)_\infty$.
* `Papers.arxiv_2510_21157.thetaThree`: classical Jacobi theta function
  $\Theta_3(q) = \sum_{n = -\infty}^{\infty} q^{n^2}$.
* `Papers.arxiv_2510_21157.theta_quotient_identity`: the bilateral series identity `eq:thetaid`.

## Source correspondence

Corresponds to Section 2 (`subsec:someqids`, `eq:thetaid`, lines 504–583) of
`MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

None.
-/

public section

open Complex Filter Topology
open scoped Real

namespace Papers.arxiv_2510_21157

/-! ### 1. Jacobi Theta Products $\Theta(z, q)$ and $\Theta_3(q)$ -/

/-- Jacobi theta triple product
$\Theta(z, q) = (z; q)_\infty (z^{-1} q; q)_\infty (q; q)_\infty$. -/
noncomputable def jacobiThetaProd (z q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (z⁻¹ * q) q * eulerProd q

lemma jacobiThetaProd_def (z q : ℂ) :
    jacobiThetaProd z q =
      TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (z⁻¹ * q) q * eulerProd q := by
  rfl

/-- Classical Jacobi theta constant $\Theta_3(q) = \sum_{n = -\infty}^{\infty} q^{n^2}$. -/
noncomputable def thetaThree (q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (n ^ 2)

lemma thetaThree_def (q : ℂ) : thetaThree q = ∑' n : ℤ, q ^ (n ^ 2) := by
  rfl

private lemma norm_pow_lt_one_of_pos' {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma neg_one_zpow_neg (m : ℤ) : (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m := by
  rw [zpow_neg, ← inv_zpow, show (-1 : ℂ)⁻¹ = -1 by norm_num]

private lemma qPochhammerInf_one_left {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf 1 q = 0 := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq 1]
  simp

private lemma jacobiThetaProd_eq_eulerProd_mul_qTheta {z q : ℂ} (hq : ‖q‖ < 1) :
    jacobiThetaProd z q = eulerProd q * TauCeti.qTheta q z := by
  rw [jacobiThetaProd_def, eulerProd_def, TauCeti.qTheta_eq_qPochhammerInf_mul hq z,
    mul_comm q z⁻¹]
  ring

private lemma jacobiThetaProd_ne_zero {z q : ℂ} (hq : ‖q‖ < 1)
    (hzq : ∀ m : ℤ, z ≠ q ^ m) : jacobiThetaProd z q ≠ 0 := by
  rw [jacobiThetaProd_eq_eulerProd_mul_qTheta hq]
  exact mul_ne_zero (eulerProd_ne_zero hq) (TauCeti.qTheta_ne_zero hq hzq)

private lemma jacobiThetaProd_one {q : ℂ} (hq : ‖q‖ < 1) : jacobiThetaProd 1 q = 0 := by
  simp [jacobiThetaProd_def, qPochhammerInf_one_left hq]

private lemma jacobiThetaProd_self {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    jacobiThetaProd q q = 0 := by
  simp [jacobiThetaProd_def, inv_mul_cancel₀ hq0, qPochhammerInf_one_left hq]

private lemma jacobiThetaProd_mul_self {z q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jacobiThetaProd (z * q) q = -z⁻¹ * jacobiThetaProd z q := by
  rw [jacobiThetaProd_def, jacobiThetaProd_def,
    show (z * q)⁻¹ * q = z⁻¹ by field_simp [hq0],
    TauCeti.qPochhammerInf_eq_mul_shift hq z,
    TauCeti.qPochhammerInf_eq_mul_shift hq z⁻¹]
  have hfac : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by field_simp [hz]; ring
  rw [hfac]
  ring

/-- Jacobi triple product representation $\Theta_3(q) = \Theta(-q, q^2)$ for
$\lVert q \rVert < 1$. -/
lemma thetaThree_eq_jacobiThetaProd {q : ℂ} (hq : ‖q‖ < 1) :
    thetaThree q = jacobiThetaProd (-q) (q ^ 2) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [thetaThree_def, tsum_eq_single (0 : ℤ)]
    · simp [jacobiThetaProd_def, eulerProd_def, TauCeti.qPochhammerInf_zero_right]
    · intro n hn
      have hpow : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
      exact zero_zpow _ hpow
  · have hjtp := jacobi_triple_product_qPochhammer hq (by norm_num : (-1 : ℂ) ≠ 0)
    rw [thetaThree_def, jacobiThetaProd_def, eulerProd_def]
    have hrhs : (∑' n : ℤ, (-1 : ℂ) ^ n * (-1 : ℂ) ^ n * q ^ (n ^ 2)) = ∑' n : ℤ, q ^ (n ^ 2) := by
      refine tsum_congr fun n ↦ ?_
      rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
    rw [hrhs] at hjtp
    rw [← hjtp]
    have hinv : (-q)⁻¹ * q ^ 2 = q / (-1 : ℂ) := by field_simp [hq0]
    have hmul : (-q) = q * (-1 : ℂ) := by ring
    rw [hinv, hmul]
    ring

private lemma jacobiThetaProd_neg_one_mul {q : ℂ} (hq : ‖q‖ < 1) :
    jacobiThetaProd (-1) (q ^ 2) * jacobiThetaProd q (q ^ 2) * thetaThree q =
      2 * eulerProd (q ^ 2) ^ 3 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos' hq two_pos
  rw [thetaThree_eq_jacobiThetaProd hq]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [jacobiThetaProd_def, eulerProd_def, TauCeti.qPochhammerInf_zero_right]
    norm_num
  · have h1 : jacobiThetaProd (-1) (q ^ 2) =
        2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 * eulerProd (q ^ 2) := by
      rw [jacobiThetaProd_def, TauCeti.qPochhammerInf_eq_mul_shift hq2 (-1),
        show (-1 : ℂ)⁻¹ * q ^ 2 = -q ^ 2 by norm_num,
        show (-1 : ℂ) * q ^ 2 = -q ^ 2 by ring,
        show (1 - (-1 : ℂ)) = 2 by norm_num]
      ring
    have h2 : jacobiThetaProd q (q ^ 2) =
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2 * eulerProd (q ^ 2) := by
      rw [jacobiThetaProd_def, show q⁻¹ * q ^ 2 = q by field_simp [hq0]]
      ring
    have h3 : jacobiThetaProd (-q) (q ^ 2) =
        TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * eulerProd (q ^ 2) := by
      rw [jacobiThetaProd_def, show (-q)⁻¹ * q ^ 2 = -q by field_simp [hq0]]
      ring
    rw [h1, h2, h3]
    have hprod_one : TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) = 1 := by
      have hne1 := eulerProd_ne_zero hq
      have hne2 := eulerProd_ne_zero hq2
      have hne4 := eulerProd_ne_zero (norm_pow_lt_one_of_pos' hq (by decide : 0 < 4))
      have hnq : ‖-q‖ < 1 := by simpa using hq
      have h_pos : TauCeti.qPochhammerInf q (q ^ 2) = eulerProd q / eulerProd (q ^ 2) := by
        rw [eq_div_iff hne2, eulerProd_def, eulerProd_def]
        have hstep := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
        rw [show q * q = q ^ 2 by ring] at hstep
        rw [hstep, mul_comm]
      have h_neg : TauCeti.qPochhammerInf (-q) (q ^ 2) =
          eulerProd (q ^ 2) ^ 2 / (eulerProd q * eulerProd (q ^ 4)) := by
        have hstep := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hnq
        rw [neg_sq] at hstep
        have hdiv : TauCeti.qPochhammerInf (-q) (q ^ 2) = eulerProd (-q) / eulerProd (q ^ 2) := by
          rw [eq_div_iff hne2, eulerProd_def, eulerProd_def]
          rw [hstep, show (-q) * (-q) = q ^ 2 by ring]
        rw [hdiv, eulerProd_neg_eq hq]
        field_simp [hne1, hne2, hne4]
      have h_nsq : TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) =
          eulerProd (q ^ 4) / eulerProd (q ^ 2) := by
        rw [eq_div_iff hne2, eulerProd_def, eulerProd_def]
        have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
        rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq
        rw [mul_comm, ← hsq]
      rw [h_nsq, h_neg, h_pos]
      field_simp [hne1, hne2, hne4]
    calc 2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 * eulerProd (q ^ 2) *
          (TauCeti.qPochhammerInf q (q ^ 2) ^ 2 * eulerProd (q ^ 2)) *
          (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * eulerProd (q ^ 2))
        = 2 * eulerProd (q ^ 2) ^ 3 *
            (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
              TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2)) ^ 2 := by
          ring
      _ = 2 * eulerProd (q ^ 2) ^ 3 := by rw [hprod_one, one_pow, mul_one]

/-! ### 2. Bilateral Series $F(z, q)$: Convergence, Quasi-Periodicity, and Zeros -/

private noncomputable def thetaQuotientTerm (q z : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n ^ 2) * z ^ n * (1 - z * q ^ (2 * n)) / (1 + z * q ^ (2 * n))

private noncomputable def thetaQuotientSeries (q z : ℂ) : ℂ :=
  ∑' n : ℤ, thetaQuotientTerm q z n

private lemma thetaQuotientSeries_mul_sq {q z : ℂ} (hq0 : q ≠ 0) (hz : z ≠ 0) :
    thetaQuotientSeries q (z * q ^ 2) = -(z * q)⁻¹ * thetaQuotientSeries q z := by
  rw [thetaQuotientSeries, thetaQuotientSeries, ← (Equiv.addRight (-1 : ℤ)).tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, thetaQuotientTerm]
  have h1 : (z * q ^ 2) ^ (n + -1) = z⁻¹ * z ^ n * q ^ (2 * n - 2) := by
    rw [mul_zpow, ← zpow_natCast q 2, ← zpow_mul, zpow_add₀ hz, zpow_neg_one,
      show ((2 : ℕ) : ℤ) * (n + -1) = 2 * n - 2 by push_cast; ring]
    ring
  have h2 : (z * q ^ 2) * q ^ (2 * (n + -1)) = z * q ^ (2 * n) := by
    rw [← zpow_natCast q 2, mul_assoc, ← zpow_add₀ hq0]
    congr 2; push_cast; ring
  have h3 : (-1 : ℂ) ^ (n + -1) = -((-1 : ℂ) ^ n) := by
    rw [zpow_add₀ (by norm_num), zpow_neg_one]; ring
  have h4 : q ^ ((n + -1) ^ 2) * q ^ (2 * n - 2) = q⁻¹ * q ^ (n ^ 2) := by
    rw [← zpow_add₀ hq0, ← zpow_neg_one, ← zpow_add₀ hq0]
    congr 1; ring
  rw [h1, h2, h3]
  calc -((-1 : ℂ) ^ n) * q ^ ((n + -1) ^ 2) * (z⁻¹ * z ^ n * q ^ (2 * n - 2)) *
        (1 - z * q ^ (2 * n)) / (1 + z * q ^ (2 * n))
      = -((-1 : ℂ) ^ n) * (q ^ ((n + -1) ^ 2) * q ^ (2 * n - 2)) * (z⁻¹ * z ^ n) *
          (1 - z * q ^ (2 * n)) / (1 + z * q ^ (2 * n)) := by ring
    _ = -((-1 : ℂ) ^ n) * (q⁻¹ * q ^ (n ^ 2)) * (z⁻¹ * z ^ n) *
          (1 - z * q ^ (2 * n)) / (1 + z * q ^ (2 * n)) := by rw [h4]
    _ = -(z * q)⁻¹ * ((-1 : ℂ) ^ n * q ^ (n ^ 2) * z ^ n *
          (1 - z * q ^ (2 * n)) / (1 + z * q ^ (2 * n))) := by
        rw [mul_inv]; ring

private lemma thetaQuotientSeries_one {q : ℂ} (hq0 : q ≠ 0) :
    thetaQuotientSeries q 1 = 0 := by
  have hneg : thetaQuotientSeries q 1 = -thetaQuotientSeries q 1 := by
    rw [thetaQuotientSeries]
    nth_rw 1 [← (Equiv.neg ℤ).tsum_eq]
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, thetaQuotientTerm, one_zpow, mul_one, neg_sq,
      neg_one_zpow_neg, one_mul]
    have hq_ne : q ^ (2 * n) ≠ 0 := zpow_ne_zero _ hq0
    rw [mul_neg, zpow_neg]
    have hfrac : (1 - (q ^ (2 * n))⁻¹) / (1 + (q ^ (2 * n))⁻¹) =
        -((1 - q ^ (2 * n)) / (1 + q ^ (2 * n))) := by
      have hnum : 1 - (q ^ (2 * n))⁻¹ = -(1 - q ^ (2 * n)) / q ^ (2 * n) := by
        field_simp [hq_ne]; ring
      have hden : 1 + (q ^ (2 * n))⁻¹ = (1 + q ^ (2 * n)) / q ^ (2 * n) := by
        field_simp [hq_ne]; ring
      rw [hnum, hden, div_div_div_cancel_right₀ hq_ne, neg_div]
    calc (-1 : ℂ) ^ n * q ^ (n ^ 2) * (1 - (q ^ (2 * n))⁻¹) / (1 + (q ^ (2 * n))⁻¹)
        = (-1 : ℂ) ^ n * q ^ (n ^ 2) * ((1 - (q ^ (2 * n))⁻¹) / (1 + (q ^ (2 * n))⁻¹)) := by ring
      _ = (-1 : ℂ) ^ n * q ^ (n ^ 2) * -((1 - q ^ (2 * n)) / (1 + q ^ (2 * n))) := by rw [hfrac]
      _ = -((-1 : ℂ) ^ n * q ^ (n ^ 2) * (1 - q ^ (2 * n)) / (1 + q ^ (2 * n))) := by ring
  linear_combination (1 / 2 : ℂ) * hneg

private lemma thetaQuotientSeries_neg_self {q : ℂ} (hq0 : q ≠ 0) :
    thetaQuotientSeries q (-q) = 0 := by
  have hneg : thetaQuotientSeries q (-q) = -thetaQuotientSeries q (-q) := by
    rw [thetaQuotientSeries]
    nth_rw 1 [← ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq]
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight, thetaQuotientTerm]
    set m : ℤ := -n + -1
    have hnum_m : (-1 : ℂ) ^ m * q ^ (m ^ 2) * (-q) ^ m = q ^ (n ^ 2 + n) := by
      have hm_eq : (-q) ^ m = (-1 : ℂ) ^ m * q ^ m := by rw [neg_eq_neg_one_mul, mul_zpow]
      have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two]; norm_num
      have hexp : m ^ 2 + m = n ^ 2 + n := by dsimp only [m]; ring
      calc (-1 : ℂ) ^ m * q ^ (m ^ 2) * (-q) ^ m
          = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (q ^ (m ^ 2) * q ^ m) := by rw [hm_eq]; ring
        _ = q ^ (n ^ 2 + n) := by rw [hsign, one_mul, ← zpow_add₀ hq0, hexp]
    have hnum_n : (-1 : ℂ) ^ n * q ^ (n ^ 2) * (-q) ^ n = q ^ (n ^ 2 + n) := by
      have hn_eq : (-q) ^ n = (-1 : ℂ) ^ n * q ^ n := by rw [neg_eq_neg_one_mul, mul_zpow]
      have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two]; norm_num
      calc (-1 : ℂ) ^ n * q ^ (n ^ 2) * (-q) ^ n
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (q ^ (n ^ 2) * q ^ n) := by rw [hn_eq]; ring
        _ = q ^ (n ^ 2 + n) := by rw [hsign, one_mul, ← zpow_add₀ hq0]
    have hden_m : -q * q ^ (2 * m) = -((q ^ (2 * n + 1))⁻¹) := by
      nth_rw 1 [← zpow_one q]
      rw [neg_mul, ← zpow_add₀ hq0, ← zpow_neg]
      congr 2; dsimp only [m]; ring
    have hden_n : -q * q ^ (2 * n) = -(q ^ (2 * n + 1)) := by
      nth_rw 1 [← zpow_one q]
      rw [neg_mul, ← zpow_add₀ hq0, add_comm 1 (2 * n)]
    have hq_ne : q ^ (2 * n + 1) ≠ 0 := zpow_ne_zero _ hq0
    have hfrac : (1 + (q ^ (2 * n + 1))⁻¹) / (1 - (q ^ (2 * n + 1))⁻¹) =
        -((1 + q ^ (2 * n + 1)) / (1 - q ^ (2 * n + 1))) := by
      have hnum : 1 + (q ^ (2 * n + 1))⁻¹ = (1 + q ^ (2 * n + 1)) / q ^ (2 * n + 1) := by
        field_simp [hq_ne]; ring
      have hden : 1 - (q ^ (2 * n + 1))⁻¹ = -(1 - q ^ (2 * n + 1)) / q ^ (2 * n + 1) := by
        field_simp [hq_ne]; ring
      rw [hnum, hden, div_div_div_cancel_right₀ hq_ne, div_neg]
    calc (-1 : ℂ) ^ m * q ^ (m ^ 2) * (-q) ^ m * (1 - -q * q ^ (2 * m)) / (1 + -q * q ^ (2 * m))
        = q ^ (n ^ 2 + n) * ((1 + (q ^ (2 * n + 1))⁻¹) / (1 - (q ^ (2 * n + 1))⁻¹)) := by
          rw [hnum_m, hden_m]; ring
      _ = q ^ (n ^ 2 + n) * -((1 + q ^ (2 * n + 1)) / (1 - q ^ (2 * n + 1))) := by rw [hfrac]
      _ = -((-1 : ℂ) ^ n * q ^ (n ^ 2) * (-q) ^ n *
            (1 - -q * q ^ (2 * n)) / (1 + -q * q ^ (2 * n))) := by
          rw [hnum_n, hden_n]; ring
  linear_combination (1 / 2 : ℂ) * hneg

/-! ### 3. Regularized Series and Main Jacobi Theta Quotient Identity (`eq:thetaid`) -/

private noncomputable def thetaNegDivAdd (q w : ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then
    TauCeti.qPochhammer (-w) (q ^ 2) n.toNat *
      TauCeti.qPochhammerInf (-w * (q ^ 2) ^ (n.toNat + 1)) (q ^ 2) *
      TauCeti.qPochhammerInf (-w⁻¹ * q ^ 2) (q ^ 2) * eulerProd (q ^ 2)
  else
    let k := (-n - 1).toNat
    w⁻¹ * q ^ (2 * (k + 1)) * TauCeti.qPochhammerInf (-w) (q ^ 2) *
      TauCeti.qPochhammer (-w⁻¹ * q ^ 2) (q ^ 2) k *
      TauCeti.qPochhammerInf (-w⁻¹ * q ^ 2 * (q ^ 2) ^ (k + 1)) (q ^ 2) * eulerProd (q ^ 2)

private noncomputable def regThetaTerm (q w : ℂ) (n : ℤ) : ℂ :=
  thetaNegDivAdd q w n * (-1 : ℂ) ^ n * q ^ (n ^ 2) * w ^ n * (1 - w * q ^ (2 * n))

private noncomputable def regThetaF (q w : ℂ) : ℂ :=
  ∑' n : ℤ, regThetaTerm q w n

private lemma mul_thetaNegDivAdd {q w : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw : w ≠ 0) (n : ℤ) :
    (1 + w * q ^ (2 * n)) * thetaNegDivAdd q w n = jacobiThetaProd (-w) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos' hq two_pos
  have hinv_neg : (-w)⁻¹ * q ^ 2 = -w⁻¹ * q ^ 2 := by field_simp [hw]
  dsimp only [thetaNegDivAdd]
  split_ifs with hn
  · set m : ℕ := n.toNat
    have hm : (m : ℤ) = n := Int.toNat_of_nonneg hn
    have hqpow : q ^ (2 * n) = (q ^ 2) ^ m := by
      rw [← hm, show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_mul]
    have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-w) (m + 1)
    rw [TauCeti.qPochhammer_succ] at hsplit
    rw [jacobiThetaProd_def, hinv_neg, hsplit, hqpow]
    ring
  · set k : ℕ := (-n - 1).toNat
    have hk : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
    have hn_eq : n = -((k + 1 : ℕ) : ℤ) := by dsimp only [k] at hk ⊢; push_cast; omega
    have hqpow : q ^ (2 * n) = (q ^ (2 * (k + 1)))⁻¹ := by
      rw [hn_eq, mul_neg, zpow_neg, show (2 : ℤ) * ((k + 1 : ℕ) : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) by
        push_cast; ring, zpow_natCast]
    have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-w⁻¹ * q ^ 2) (k + 1)
    rw [TauCeti.qPochhammer_succ] at hsplit
    have hfac : (1 + w * q ^ (2 * n)) * (w⁻¹ * q ^ (2 * (k + 1))) =
        1 - (-w⁻¹ * q ^ 2) * (q ^ 2) ^ k := by
      rw [hqpow]
      have hne1 : q ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ hq0
      have hpow_k : q ^ 2 * (q ^ 2) ^ k = q ^ (2 * (k + 1)) := by
        rw [← pow_succ', pow_mul]
      field_simp [hw, hne1]
      linear_combination -hpow_k
    rw [jacobiThetaProd_def, hinv_neg, hsplit]
    calc (1 + w * q ^ (2 * n)) *
          (w⁻¹ * q ^ (2 * (k + 1)) * TauCeti.qPochhammerInf (-w) (q ^ 2) *
            TauCeti.qPochhammer (-w⁻¹ * q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammerInf (-w⁻¹ * q ^ 2 * (q ^ 2) ^ (k + 1)) (q ^ 2) * eulerProd (q ^ 2))
        = ((1 + w * q ^ (2 * n)) * (w⁻¹ * q ^ (2 * (k + 1)))) *
            TauCeti.qPochhammerInf (-w) (q ^ 2) *
            TauCeti.qPochhammer (-w⁻¹ * q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammerInf (-w⁻¹ * q ^ 2 * (q ^ 2) ^ (k + 1)) (q ^ 2) *
            eulerProd (q ^ 2) := by
          ring
      _ = (1 - (-w⁻¹ * q ^ 2) * (q ^ 2) ^ k) *
            TauCeti.qPochhammerInf (-w) (q ^ 2) *
            TauCeti.qPochhammer (-w⁻¹ * q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammerInf (-w⁻¹ * q ^ 2 * (q ^ 2) ^ (k + 1)) (q ^ 2) *
            eulerProd (q ^ 2) := by
          rw [hfac]
      _ = _ := by ring

private lemma regThetaF_eq_mul {q w : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw : w ≠ 0)
    (hwq : ∀ n : ℤ, w * q ^ (2 * n) ≠ -1) :
    regThetaF q w = thetaQuotientSeries q w * jacobiThetaProd (-w) (q ^ 2) := by
  rw [regThetaF, thetaQuotientSeries, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  have h1n : 1 + w * q ^ (2 * n) ≠ 0 := fun h ↦ hwq n (eq_neg_of_add_eq_zero_right h)
  have hmul := mul_thetaNegDivAdd hq0 hq hw n
  have hdiv : thetaNegDivAdd q w n = jacobiThetaProd (-w) (q ^ 2) / (1 + w * q ^ (2 * n)) :=
    (eq_div_iff h1n).mpr (by rw [mul_comm]; exact hmul)
  simp only [regThetaTerm, thetaQuotientTerm, hdiv]
  ring

private lemma regThetaF_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    regThetaF q (-1) = 2 * eulerProd (q ^ 2) ^ 3 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos' hq two_pos
  rw [regThetaF, tsum_eq_single (0 : ℤ)]
  · simp only [regThetaTerm, thetaNegDivAdd, le_rfl, ↓reduceIte, Int.toNat_zero,
      TauCeti.qPochhammer_zero, zero_add, pow_one, inv_neg, inv_one, neg_neg, one_mul,
      zpow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      eulerProd_def]
    norm_num
    ring
  · intro n hn
    simp only [regThetaTerm, thetaNegDivAdd]
    split_ifs with hnonneg
    · have hm : 1 ≤ n.toNat := by omega
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
      rw [hk, neg_neg, TauCeti.qPochhammer_one_left_succ]
      simp
    · rw [neg_neg, qPochhammerInf_one_left hq2]
      simp

private lemma norm_qPochhammer_le_exp {a Q : ℂ} {B : ℝ} (hB : 0 ≤ B) (hQ : ‖Q‖ < 1)
    (ha : ‖a‖ ≤ B) (m : ℕ) :
    ‖TauCeti.qPochhammer a Q m‖ ≤ Real.exp (B * (1 - ‖Q‖)⁻¹) := by
  rw [TauCeti.qPochhammer_def]
  calc ‖∏ k ∈ Finset.range m, (1 - a * Q ^ k)‖
      = ∏ k ∈ Finset.range m, ‖1 - a * Q ^ k‖ := norm_prod _ _
    _ ≤ ∏ k ∈ Finset.range m, Real.exp (B * ‖Q‖ ^ k) := by
        clear hQ
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          refine mul_le_mul ih ?_ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          calc ‖1 - a * Q ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖a * Q ^ m‖ := norm_sub_le _ _
            _ ≤ 1 + B * ‖Q‖ ^ m := by
                rw [norm_one, norm_mul, norm_pow]; gcongr
            _ = B * ‖Q‖ ^ m + 1 := by ring
            _ ≤ Real.exp (B * ‖Q‖ ^ m) := Real.add_one_le_exp _
    _ = Real.exp (∑ k ∈ Finset.range m, B * ‖Q‖ ^ k) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (B * (1 - ‖Q‖)⁻¹) := by
        refine Real.exp_le_exp.mpr ?_
        rw [← Finset.mul_sum]
        gcongr
        calc ∑ k ∈ Finset.range m, ‖Q‖ ^ k
            ≤ ∑' k : ℕ, ‖Q‖ ^ k :=
              (summable_geometric_of_lt_one (norm_nonneg Q) hQ).sum_le_tsum _
                (fun _ _ ↦ by positivity)
          _ = (1 - ‖Q‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg Q) hQ

private lemma norm_qPochhammerInf_le_of_norm_le {a Q : ℂ} {B : ℝ} (hQ : ‖Q‖ < 1) (ha : ‖a‖ ≤ B) :
    ‖TauCeti.qPochhammerInf a Q‖ ≤ (1 + B) * Real.exp (‖Q‖ * B / (1 - ‖Q‖)) := by
  refine (TauCeti.norm_qPochhammerInf_le hQ a).trans ?_
  have h1 : ‖1 - a‖ ≤ 1 + B := by
    calc ‖1 - a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ 1 + B := by rw [norm_one]; linarith
  have h1q : 0 < 1 - ‖Q‖ := sub_pos.mpr hQ
  have h2 : Real.exp (‖Q‖ * ‖a‖ / (1 - ‖Q‖)) ≤ Real.exp (‖Q‖ * B / (1 - ‖Q‖)) :=
    Real.exp_le_exp.mpr (by gcongr)
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith [norm_nonneg a])

private lemma differentiableOn_regThetaF {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (regThetaF q) {0}ᶜ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos' hq two_pos
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h_inf := TauCeti.differentiable_qPochhammerInf_left hq2
  have h_term_diff : ∀ n : ℤ, DifferentiableOn ℂ (fun w ↦ regThetaTerm q w n) {0}ᶜ := by
    intro n w hw
    have hw0 : w ≠ 0 := hw
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ TauCeti.qPochhammer (-z) (q ^ 2) n.toNat) w := by
      simp only [TauCeti.qPochhammer_def]
      fun_prop
    have h2 : DifferentiableAt ℂ
        (fun z : ℂ ↦ TauCeti.qPochhammerInf (-z * (q ^ 2) ^ (n.toNat + 1)) (q ^ 2)) w :=
      (h_inf.differentiableAt).comp w (by fun_prop)
    have h3 : DifferentiableAt ℂ
        (fun z : ℂ ↦ TauCeti.qPochhammerInf (-z⁻¹ * q ^ 2) (q ^ 2)) w :=
      (h_inf.differentiableAt).comp w ((differentiableAt_inv hw0).neg.mul_const _)
    have h4 : DifferentiableAt ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf (-z) (q ^ 2)) w :=
      (h_inf.differentiableAt).comp w (differentiableAt_id.neg)
    have h5 : DifferentiableAt ℂ
        (fun z : ℂ ↦ TauCeti.qPochhammer (-z⁻¹ * q ^ 2) (q ^ 2) (-n - 1).toNat) w := by
      induction (-n - 1).toNat with
      | zero =>
        simp only [TauCeti.qPochhammer_zero]
        exact differentiableAt_const 1
      | succ m ih =>
        simp only [TauCeti.qPochhammer_succ]
        exact ih.mul ((differentiableAt_const _).sub
          (((differentiableAt_inv hw0).neg.mul_const _).mul_const _))
    have h6 : DifferentiableAt ℂ
        (fun z : ℂ ↦
          TauCeti.qPochhammerInf (-z⁻¹ * q ^ 2 * (q ^ 2) ^ ((-n - 1).toNat + 1)) (q ^ 2)) w :=
      (h_inf.differentiableAt).comp w
        ((((differentiableAt_inv hw0).neg.mul_const _).mul_const _))
    have hcoeff : DifferentiableAt ℂ (fun z : ℂ ↦ thetaNegDivAdd q z n) w := by
      dsimp only [thetaNegDivAdd]
      split_ifs
      · exact ((h1.mul h2).mul h3).mul_const _
      · exact (((((differentiableAt_inv hw0).mul_const _).mul h4).mul h5).mul h6).mul_const _
    have hrest : DifferentiableAt ℂ
        (fun z : ℂ ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2) * z ^ n * (1 - z * q ^ (2 * n))) w :=
      ((differentiableAt_const _).mul (differentiableAt_zpow.mpr (Or.inl hw0))).mul
        ((differentiableAt_const _).sub (differentiableAt_id.mul_const _))
    have hprod := hcoeff.mul hrest
    have hfun : (fun z : ℂ ↦ regThetaTerm q z n) =
        (fun z ↦ thetaNegDivAdd q z n *
          ((-1 : ℂ) ^ n * q ^ (n ^ 2) * z ^ n * (1 - z * q ^ (2 * n)))) := by
      ext z; dsimp only [regThetaTerm]; ring
    rw [hfun]
    exact hprod.differentiableWithinAt
  have h_loc : SummableLocallyUniformlyOn (fun n w ↦ regThetaTerm q w n) {0}ᶜ := by
    refine SummableLocallyUniformlyOn_of_locally_bounded isOpen_compl_singleton fun K hK hKc ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ 0, summable_zero, fun _ _ h ↦ False.elim h⟩
    obtain ⟨w₁, hw₁, hmax1⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
    obtain ⟨w₂, hw₂, hmax2⟩ := hKc.exists_isMaxOn hne
      (continuousOn_inv₀.mono hK).norm
    let B : ℝ := max (max ‖w₁‖ ‖w₂⁻¹‖) 1
    have hB1 : 1 ≤ B := le_max_right _ _
    have hB0 : 0 ≤ B := zero_le_one.trans hB1
    have hw_le : ∀ w ∈ K, ‖w‖ ≤ B := fun w hw ↦
      (hmax1 hw).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hwinv_le : ∀ w ∈ K, ‖w⁻¹‖ ≤ B := fun w hw ↦
      (hmax2 hw).trans ((le_max_right _ _).trans (le_max_left _ _))
    let E₁ : ℝ := Real.exp (B * (1 - ‖q ^ 2‖)⁻¹)
    let E₂ : ℝ := (1 + B) * Real.exp (‖q ^ 2‖ * B / (1 - ‖q ^ 2‖))
    let C_K : ℝ := max (E₁ * E₂ * E₂ * ‖eulerProd (q ^ 2)‖)
      (B * 1 * E₂ * E₁ * E₂ * ‖eulerProd (q ^ 2)‖)
    have hcoeff_le : ∀ n : ℤ, ∀ w ∈ K, ‖thetaNegDivAdd q w n‖ ≤ C_K := by
      intro n w hw
      have h1 : ‖TauCeti.qPochhammer (-w) (q ^ 2) n.toNat‖ ≤ E₁ :=
        norm_qPochhammer_le_exp hB0 hq2 (by simpa using hw_le w hw) _
      have h2 : ‖TauCeti.qPochhammerInf (-w * (q ^ 2) ^ (n.toNat + 1)) (q ^ 2)‖ ≤ E₂ :=
        norm_qPochhammerInf_le_of_norm_le hq2 (by
          rw [norm_mul, norm_neg, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) hq2.le) |>.trans (hw_le w hw))
      have h3 : ‖TauCeti.qPochhammerInf (-w⁻¹ * q ^ 2) (q ^ 2)‖ ≤ E₂ :=
        norm_qPochhammerInf_le_of_norm_le hq2 (by
          rw [norm_mul, norm_neg]
          exact mul_le_of_le_one_right (norm_nonneg _) hq2.le |>.trans (hwinv_le w hw))
      have h4 : ‖TauCeti.qPochhammerInf (-w) (q ^ 2)‖ ≤ E₂ :=
        norm_qPochhammerInf_le_of_norm_le hq2 (by simpa using hw_le w hw)
      have h5 : ‖TauCeti.qPochhammer (-w⁻¹ * q ^ 2) (q ^ 2) (-n - 1).toNat‖ ≤ E₁ :=
        norm_qPochhammer_le_exp hB0 hq2 (by
          rw [norm_mul, norm_neg]
          exact mul_le_of_le_one_right (norm_nonneg _) hq2.le |>.trans (hwinv_le w hw)) _
      have h6 : ‖TauCeti.qPochhammerInf
          (-w⁻¹ * q ^ 2 * (q ^ 2) ^ ((-n - 1).toNat + 1)) (q ^ 2)‖ ≤ E₂ :=
        norm_qPochhammerInf_le_of_norm_le hq2 (by
          rw [norm_mul, norm_mul, norm_neg]
          have hqle1 : ‖q ^ 2‖ * ‖(q ^ 2) ^ ((-n - 1).toNat + 1)‖ ≤ 1 := by
            have hpow : ‖(q ^ 2) ^ ((-n - 1).toNat + 1)‖ ≤ 1 := by
              rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq2.le
            exact (mul_le_of_le_one_right (norm_nonneg _) hpow).trans hq2.le
          calc ‖w⁻¹‖ * ‖q ^ 2‖ * ‖(q ^ 2) ^ ((-n - 1).toNat + 1)‖
              = ‖w⁻¹‖ * (‖q ^ 2‖ * ‖(q ^ 2) ^ ((-n - 1).toNat + 1)‖) := by ring
            _ ≤ B * 1 := mul_le_mul (hwinv_le w hw) hqle1 (by positivity) hB0
            _ = B := mul_one B)
      dsimp only [thetaNegDivAdd]
      split_ifs
      · refine (le_max_left _ _).trans' ?_
        rw [norm_mul, norm_mul, norm_mul]
        gcongr
      · refine (le_max_right _ _).trans' ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
        have hqp1 : ‖q‖ ^ (2 * ((-n - 1).toNat + 1)) ≤ 1 :=
          pow_le_one₀ (norm_nonneg q) hq.le
        have hw1' : ‖w⁻¹‖ ≤ B := hwinv_le w hw
        gcongr
    have hB_pos : 0 < B := zero_lt_one.trans_le hB1
    have hgeo := summable_geometric_of_lt_one (norm_nonneg q) hq
    have hsum_pos : Summable fun n : ℕ ↦ ‖q‖ ^ ((n : ℤ) ^ 2) * B ^ n := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)) ((B + 1)⁻¹) (by positivity)
      let sN := Finset.range (N + 2)
      have hsN : sN.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      let gB : ℕ → ℝ := fun k ↦ ‖q‖ ^ ((k : ℤ) ^ 2) * B ^ k / ‖q‖ ^ k
      let CB : ℝ := sN.sup' hsN gB + 1
      have hCB_ge1 : 1 ≤ CB := by
        have h0 : 0 ≤ sN.sup' hsN gB :=
          (Finset.le_sup' gB (Finset.mem_range.mpr (Nat.succ_pos _))).trans'
            (by dsimp only [gB]; positivity)
        linarith
      refine (hgeo.mul_left CB).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      by_cases hn : n ≤ N + 1
      · have hmem : n ∈ sN := Finset.mem_range.mpr (by omega)
        have hle : gB n ≤ CB :=
          (Finset.le_sup' gB hmem).trans (le_add_of_nonneg_right zero_le_one)
        dsimp only [gB] at hle
        rw [div_le_iff₀ (pow_pos hq_pos n)] at hle
        linarith
      · have h := hN (n - 1) (by omega)
        rw [Real.dist_eq, abs_lt] at h
        have hpow_le : ‖q‖ ^ ((n : ℤ) ^ 2) ≤ ‖q‖ ^ n * (‖q‖ ^ (n - 1)) ^ n := by
          rw [← zpow_natCast ‖q‖ n, ← zpow_natCast ‖q‖ (n - 1),
            ← zpow_natCast (‖q‖ ^ ((n - 1 : ℕ) : ℤ)) n, ← zpow_mul, ← zpow_add₀ hq_pos.ne']
          refine zpow_le_zpow_right_of_le_one₀ hq_pos hq.le ?_
          have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          rw [hsub]
          nlinarith
        have hBn : (‖q‖ ^ (n - 1) * B) ^ n ≤ 1 ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have hle_B : B ≤ B + 1 := by linarith
          have hle_q : ‖q‖ ^ (n - 1) ≤ (B + 1)⁻¹ := by linarith
          calc ‖q‖ ^ (n - 1) * B ≤ (B + 1)⁻¹ * (B + 1) := by gcongr
            _ = 1 := inv_mul_cancel₀ (by positivity)
        calc ‖q‖ ^ ((n : ℤ) ^ 2) * B ^ n
            ≤ ‖q‖ ^ n * (‖q‖ ^ (n - 1)) ^ n * B ^ n := by gcongr
          _ = ‖q‖ ^ n * (‖q‖ ^ (n - 1) * B) ^ n := by rw [mul_pow]; ring
          _ ≤ ‖q‖ ^ n * 1 ^ n := by gcongr
          _ ≤ CB * ‖q‖ ^ n := by
              rw [one_pow, mul_one]
              exact le_mul_of_one_le_left (pow_nonneg (norm_nonneg q) n) hCB_ge1
    have hsum_int1 : Summable fun n : ℤ ↦ ‖q‖ ^ (n ^ 2) * B ^ n.natAbs := by
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨hsum_pos, ?_⟩
      simpa [neg_sq, Int.natAbs_neg] using hsum_pos
    have hsum_pos2 : Summable fun n : ℕ ↦ ‖q‖ ^ ((n : ℤ) ^ 2 + 2 * n) * B ^ n := by
      refine hsum_pos.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      rw [zpow_add₀ hq_pos.ne']
      have hle1 : ‖q‖ ^ (2 * (n : ℤ)) ≤ 1 := by
        rw [show (2 : ℤ) * n = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      calc ‖q‖ ^ ((n : ℤ) ^ 2) * ‖q‖ ^ (2 * (n : ℤ)) * B ^ n
          ≤ ‖q‖ ^ ((n : ℤ) ^ 2) * 1 * B ^ n := by gcongr
        _ = ‖q‖ ^ ((n : ℤ) ^ 2) * B ^ n := by ring
    have hsum_neg2 : Summable fun n : ℕ ↦
        ‖q‖ ^ ((-(n : ℤ)) ^ 2 + 2 * (-(n : ℤ))) * B ^ (-(n : ℤ)).natAbs := by
      have hshift : Summable fun n : ℕ ↦ ‖q‖ ^ (((n - 1 : ℕ) : ℤ) ^ 2) * B ^ (n - 1) := by
        rw [← summable_nat_add_iff 1]
        simpa using hsum_pos
      refine (hshift.mul_left (‖q‖⁻¹ * B)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      rcases n with _ | n
      · simp only [Nat.cast_zero, neg_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero,
          zpow_zero, Int.natAbs_zero, pow_zero, mul_one, Nat.zero_sub]
        have hinv1 : 1 ≤ ‖q‖⁻¹ := (one_le_inv₀ hq_pos).mpr hq.le
        nlinarith [hB1]
      · have hexp1 : (-((n + 1 : ℕ) : ℤ)) ^ 2 + 2 * (-((n + 1 : ℕ) : ℤ)) =
            ((n : ℤ)) ^ 2 + (-1 : ℤ) := by push_cast; ring
        have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
        rw [hexp1, hsub, zpow_add₀ hq_pos.ne', zpow_neg_one, Int.natAbs_neg, Int.natAbs_natCast,
          pow_succ]
        have heq : ‖q‖ ^ (n : ℤ) ^ 2 * ‖q‖⁻¹ * (B ^ n * B) =
            ‖q‖⁻¹ * B * (‖q‖ ^ (n : ℤ) ^ 2 * B ^ n) := by ring
        exact le_of_eq heq
    have hsum_int2 : Summable fun n : ℤ ↦ ‖q‖ ^ (n ^ 2 + 2 * n) * B ^ n.natAbs :=
      summable_int_iff_summable_nat_and_neg.mpr ⟨hsum_pos2, hsum_neg2⟩
    have hsum_int : Summable fun n : ℤ ↦
        C_K * (‖q‖ ^ (n ^ 2) * B ^ n.natAbs + B * (‖q‖ ^ (n ^ 2 + 2 * n) * B ^ n.natAbs)) :=
      (hsum_int1.add (hsum_int2.mul_left B)).mul_left C_K
    refine ⟨_, hsum_int, fun n w hw ↦ ?_⟩
    dsimp only [regThetaTerm]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      mul_one, norm_zpow, norm_zpow]
    have hwn : ‖w‖ ^ n ≤ B ^ n.natAbs := by
      rcases le_or_gt 0 n with hn | hn
      · rw [← zpow_natCast B, Int.ofNat_natAbs_of_nonneg hn]
        exact zpow_le_zpow_left₀ hn (norm_nonneg w) (hw_le w hw)
      · have hneg : n = -((n.natAbs : ℕ) : ℤ) := by omega
        rw [hneg, zpow_neg, zpow_natCast, ← inv_pow, Int.natAbs_neg, Int.natAbs_natCast]
        have hw_inv : ‖w‖⁻¹ ≤ B := by simpa [norm_inv] using hwinv_le w hw
        exact pow_le_pow_left₀ (by positivity) hw_inv _
    have h1w : ‖q‖ ^ (n ^ 2) * ‖w‖ ^ n * ‖1 - w * q ^ (2 * n)‖ ≤
        ‖q‖ ^ (n ^ 2) * B ^ n.natAbs + B * (‖q‖ ^ (n ^ 2 + 2 * n) * B ^ n.natAbs) := by
      calc ‖q‖ ^ (n ^ 2) * ‖w‖ ^ n * ‖1 - w * q ^ (2 * n)‖
          ≤ ‖q‖ ^ (n ^ 2) * ‖w‖ ^ n * (‖(1 : ℂ)‖ + ‖w * q ^ (2 * n)‖) := by
            gcongr; exact norm_sub_le _ _
        _ = ‖q‖ ^ (n ^ 2) * ‖w‖ ^ n +
              ‖w‖ * ((‖q‖ ^ (n ^ 2) * ‖q‖ ^ (2 * n)) * ‖w‖ ^ n) := by
            rw [norm_one, norm_mul, norm_zpow]; ring
        _ = ‖q‖ ^ (n ^ 2) * ‖w‖ ^ n + ‖w‖ * (‖q‖ ^ (n ^ 2 + 2 * n) * ‖w‖ ^ n) := by
            rw [← zpow_add₀ hq_pos.ne']
        _ ≤ ‖q‖ ^ (n ^ 2) * B ^ n.natAbs + B * (‖q‖ ^ (n ^ 2 + 2 * n) * B ^ n.natAbs) := by
            have hwB := hw_le w hw
            gcongr
    have hc1 := hcoeff_le n w hw
    calc ‖thetaNegDivAdd q w n‖ * ‖q‖ ^ (n ^ 2) * ‖w‖ ^ n * ‖1 - w * q ^ (2 * n)‖
        = ‖thetaNegDivAdd q w n‖ * (‖q‖ ^ (n ^ 2) * ‖w‖ ^ n * ‖1 - w * q ^ (2 * n)‖) := by ring
      _ ≤ C_K * (‖q‖ ^ (n ^ 2) * B ^ n.natAbs + B * (‖q‖ ^ (n ^ 2 + 2 * n) * B ^ n.natAbs)) := by
          gcongr
  exact h_loc.differentiableOn isOpen_compl_singleton fun n r hr ↦
    (h_term_diff n r hr).differentiableAt (isOpen_compl_singleton.mem_nhds hr)

private lemma differentiableOn_jacobiThetaProd {Q : ℂ} (hQ : ‖Q‖ < 1) :
    DifferentiableOn ℂ (fun w : ℂ ↦ jacobiThetaProd w Q) {0}ᶜ := by
  have h_eq : (fun w : ℂ ↦ jacobiThetaProd w Q) = fun w ↦ eulerProd Q * TauCeti.qTheta Q w :=
    funext fun w ↦ jacobiThetaProd_eq_eulerProd_mul_qTheta hQ
  rw [h_eq]
  exact (TauCeti.differentiableOn_qTheta hQ).const_mul _

private lemma hasDerivAt_jacobiThetaProd_one {Q : ℂ} (hQ : ‖Q‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ jacobiThetaProd w Q) (-eulerProd Q ^ 3) 1 := by
  have h_eq : (fun w : ℂ ↦ jacobiThetaProd w Q) = fun w ↦ eulerProd Q * TauCeti.qTheta Q w :=
    funext fun w ↦ jacobiThetaProd_eq_eulerProd_mul_qTheta hQ
  rw [h_eq]
  convert (TauCeti.hasDerivAt_qTheta_one hQ).const_mul (eulerProd Q) using 1
  rw [eulerProd_def, QSeries.qPochhammerInf_self_eq_tprod hQ]
  ring

private lemma eqOn_of_open_dense_inter {U S : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hS : Dense S) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : ∀ u ∈ U, u ∈ S → f u = g u) : ∀ w ∈ U, f w = g w := by
  have hcl : IsClosed {u : U | f (u : ℂ) = g (u : ℂ)} :=
    isClosed_eq hf.domRestrict hg.domRestrict
  have hden : Dense ((Subtype.val : U → ℂ) ⁻¹' S) :=
    hS.preimage hU.isOpenMap_subtype_val
  have hsub : (Subtype.val : U → ℂ) ⁻¹' S ⊆ {u : U | f (u : ℂ) = g (u : ℂ)} :=
    fun u hu ↦ heq u.1 u.2 hu
  intro w hw
  have hmem : (⟨w, hw⟩ : U) ∈ closure ((Subtype.val : U → ℂ) ⁻¹' S) := by
    rw [hden.closure_eq]; exact Set.mem_univ _
  exact hcl.closure_subset_iff.mpr hsub hmem

/-- Jacobi theta quotient identity (`eq:thetaid`, Section 2 `subsec:someqids`): for
$0 < \lVert q \rVert < 1$, $z \ne 0$, and $z q^{2n} \ne -1$ for all $n \in \mathbb{Z}$,
$\sum_{n = -\infty}^{\infty} (-1)^n q^{n^2} z^n \frac{1 - z q^{2n}}{1 + z q^{2n}} =
\frac{\Theta(z, q^2)\,\Theta(-z q, q^2)\,\Theta_3(q)}{\Theta(-z, q^2)}$. -/
theorem theta_quotient_identity {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0)
    (hzq : ∀ n : ℤ, z * q ^ (2 * n) ≠ -1) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2) * z ^ n *
        (1 - z * q ^ (2 * n)) / (1 + z * q ^ (2 * n))) =
      jacobiThetaProd z (q ^ 2) * jacobiThetaProd (-z * q) (q ^ 2) * thetaThree q /
        jacobiThetaProd (-z) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos' hq two_pos
  have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq2_pos : 0 < ‖q ^ 2‖ := norm_pos_iff.mpr hq2_ne
  have hden_ne : jacobiThetaProd (-z) (q ^ 2) ≠ 0 := by
    refine jacobiThetaProd_ne_zero hq2 fun m hm ↦ ?_
    have h1 : z * q ^ (2 * (-m)) = -1 := by
      have hmul := congrArg (· * q ^ (2 * (-m))) hm
      rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0] at hmul
      have hexp : ((2 : ℕ) : ℤ) * m + 2 * -m = 0 := by push_cast; ring
      rw [hexp, zpow_zero] at hmul
      linear_combination -hmul
    exact hzq (-m) h1
  rw [eq_div_iff hden_ne]
  change thetaQuotientSeries q z * jacobiThetaProd (-z) (q ^ 2) =
    jacobiThetaProd z (q ^ 2) * jacobiThetaProd (-z * q) (q ^ 2) * thetaThree q
  have hq_even : ∀ n : ℤ, q ^ (2 * n) ≠ -1 := fun n h ↦ by
    have hnorm := congrArg norm h
    rw [norm_neg, norm_one] at hnorm
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hlt : ‖q‖ ^ (0 : ℤ) < ‖q‖ ^ (2 * n) :=
        (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr (by omega)
      rw [norm_zpow] at hnorm
      rw [zpow_zero] at hlt
      linarith
    · rw [mul_zero, zpow_zero] at h
      norm_num at h
    · have hlt : ‖q‖ ^ (2 * n) < ‖q‖ ^ (0 : ℤ) :=
        (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr (by omega)
      rw [norm_zpow] at hnorm
      rw [zpow_zero] at hlt
      linarith
  have hq_odd : ∀ n : ℤ, q ^ (2 * n + 1) ≠ 1 := fun n h ↦ by
    have hnorm := congrArg norm h
    rw [norm_one] at hnorm
    rcases lt_trichotomy (2 * n + 1) 0 with hn | hn | hn
    · have hlt : ‖q‖ ^ (0 : ℤ) < ‖q‖ ^ (2 * n + 1) :=
        (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr hn
      rw [norm_zpow] at hnorm
      rw [zpow_zero] at hlt
      linarith
    · omega
    · have hlt : ‖q‖ ^ (2 * n + 1) < ‖q‖ ^ (0 : ℤ) :=
        (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr hn
      rw [norm_zpow] at hnorm
      rw [zpow_zero] at hlt
      linarith
  let regNum : ℂ → ℂ := fun w ↦
    regThetaF q w - jacobiThetaProd w (q ^ 2) * jacobiThetaProd (-w * q) (q ^ 2) * thetaThree q
  let den : ℂ → ℂ := fun w ↦
    jacobiThetaProd w (q ^ 2) * jacobiThetaProd (-w * q) (q ^ 2)
  have hregNum_diff : DifferentiableOn ℂ regNum {0}ᶜ := by
    refine (differentiableOn_regThetaF hq0 hq).sub
      (((differentiableOn_jacobiThetaProd hq2).mul ?_).mul_const _)
    exact (differentiableOn_jacobiThetaProd hq2).comp
      (differentiableOn_id.neg.mul_const q) fun w hw ↦
        mul_ne_zero (neg_ne_zero.mpr hw) hq0
  have hden_diff : DifferentiableOn ℂ den {0}ᶜ := by
    refine (differentiableOn_jacobiThetaProd hq2).mul ?_
    exact (differentiableOn_jacobiThetaProd hq2).comp
      (differentiableOn_id.neg.mul_const q) fun w hw ↦
        mul_ne_zero (neg_ne_zero.mpr hw) hq0
  have hregNum_1 : regNum 1 = 0 := by
    dsimp only [regNum]
    rw [regThetaF_eq_mul hq0 hq one_ne_zero (by simpa using hq_even),
      thetaQuotientSeries_one hq0, jacobiThetaProd_one hq2]
    ring
  have hregNum_neg_q : regNum (-q) = 0 := by
    have hzq1 : ∀ n : ℤ, -q * q ^ (2 * n) ≠ -1 := fun n h ↦ hq_odd n (by
      have h1 : q * q ^ (2 * n) = 1 := by linear_combination -h
      nth_rw 1 [← zpow_one q] at h1
      rw [← zpow_add₀ hq0, add_comm 1 (2 * n)] at h1
      exact h1)
    dsimp only [regNum]
    rw [regThetaF_eq_mul hq0 hq (neg_ne_zero.mpr hq0) hzq1,
      thetaQuotientSeries_neg_self hq0,
      show -(-q) * q = q ^ 2 by ring, jacobiThetaProd_self hq2_ne hq2]
    ring
  have hregNum_neg1 : regNum (-1) = 0 := by
    dsimp only [regNum]
    rw [regThetaF_neg_one hq, show -(-1 : ℂ) * q = q by ring,
      jacobiThetaProd_neg_one_mul hq, sub_self]
  have hden_1 : den 1 = 0 := by
    simp [den, jacobiThetaProd_one hq2]
  have hden_neg_q : den (-q) = 0 := by
    dsimp only [den]
    rw [show -(-q) * q = q ^ 2 by ring, jacobiThetaProd_self hq2_ne hq2, mul_zero]
  let g : ℂ → ℂ := dslope (dslope regNum 1) (-q)
  let D : ℂ → ℂ := dslope (dslope den 1) (-q)
  have hg_diff : DifferentiableOn ℂ g {0}ᶜ :=
    (Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds
      (neg_ne_zero.mpr hq0))).mpr
      ((Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds one_ne_zero)).mpr
        hregNum_diff)
  have hD_diff : DifferentiableOn ℂ D {0}ᶜ :=
    (Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds
      (neg_ne_zero.mpr hq0))).mpr
      ((Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds one_ne_zero)).mpr
        hden_diff)
  have hg_mul : ∀ w : ℂ, (w - 1) * (w + q) * g w = regNum w := by
    intro w
    dsimp only [g]
    have h1 := sub_smul_dslope (dslope regNum 1) (-q) w
    have h2 := sub_smul_dslope regNum 1 w
    have hval : dslope regNum 1 (-q) = 0 := by
      rw [dslope_of_ne _ (fun h ↦ by
        have hnorm := congrArg norm h
        rw [norm_neg, norm_one] at hnorm; linarith), slope_def_field, hregNum_neg_q, hregNum_1]
      simp
    rw [hval, sub_zero, smul_eq_mul, sub_neg_eq_add] at h1
    rw [smul_eq_mul] at h2
    calc (w - 1) * (w + q) * dslope (dslope regNum 1) (-q) w
        = (w - 1) * ((w + q) * dslope (dslope regNum 1) (-q) w) := by ring
      _ = (w - 1) * dslope regNum 1 w := by rw [h1]
      _ = regNum w - regNum 1 := h2
      _ = regNum w := by rw [hregNum_1, sub_zero]
  have hD_mul : ∀ w : ℂ, (w - 1) * (w + q) * D w = den w := by
    intro w
    dsimp only [D]
    have h1 := sub_smul_dslope (dslope den 1) (-q) w
    have h2 := sub_smul_dslope den 1 w
    have hval : dslope den 1 (-q) = 0 := by
      rw [dslope_of_ne _ (fun h ↦ by
        have hnorm := congrArg norm h
        rw [norm_neg, norm_one] at hnorm; linarith), slope_def_field, hden_neg_q, hden_1]
      simp
    rw [hval, sub_zero, smul_eq_mul, sub_neg_eq_add] at h1
    rw [smul_eq_mul] at h2
    calc (w - 1) * (w + q) * dslope (dslope den 1) (-q) w
        = (w - 1) * ((w + q) * dslope (dslope den 1) (-q) w) := by ring
      _ = (w - 1) * dslope den 1 w := by rw [h1]
      _ = den w - den 1 := h2
      _ = den w := by rw [hden_1, sub_zero]
  have hnegq_ne_pow : ∀ m : ℤ, (-q : ℂ) ≠ (q ^ 2) ^ m := fun m h ↦ by
    have hnorm := congrArg norm h
    rw [norm_neg, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ 2, ← zpow_mul] at hnorm
    nth_rw 1 [← zpow_one ‖q‖] at hnorm
    have hinj := zpow_right_injective₀ (norm_pos_iff.mpr hq0) hq.ne hnorm
    omega
  have hjt_neg_q_ne : jacobiThetaProd (-q) (q ^ 2) ≠ 0 :=
    jacobiThetaProd_ne_zero hq2 hnegq_ne_pow
  have h1q_ne : (1 : ℂ) + q ≠ 0 := fun h ↦ by
    have : q = -1 := by linear_combination h
    have hnorm := congrArg norm this
    rw [norm_neg, norm_one] at hnorm; linarith
  have hD_1_ne : D 1 ≠ 0 := by
    dsimp only [D]
    rw [dslope_of_ne _ (fun h ↦ by
      have hnorm := congrArg norm h
      rw [norm_neg, norm_one] at hnorm; linarith), slope_def_field, sub_neg_eq_add]
    have hval : dslope den 1 (-q) = 0 := by
      rw [dslope_of_ne _ (fun h ↦ by
        have hnorm := congrArg norm h
        rw [norm_neg, norm_one] at hnorm; linarith), slope_def_field, hden_neg_q, hden_1]
      simp
    rw [hval, sub_zero, dslope_same]
    have hderiv : HasDerivAt den (-eulerProd (q ^ 2) ^ 3 * jacobiThetaProd (-q) (q ^ 2)) 1 := by
      have h1 := hasDerivAt_jacobiThetaProd_one hq2
      have h2 := ((differentiableOn_jacobiThetaProd hq2).comp
        (differentiableOn_id.neg.mul_const q)
        (fun w hw ↦ mul_ne_zero (neg_ne_zero.mpr hw) hq0)).differentiableAt
        (isOpen_compl_singleton.mem_nhds one_ne_zero) |>.hasDerivAt
      convert h1.mul h2 using 1
      · ext w
        simp [den]
      · simp [jacobiThetaProd_one hq2]
    rw [hderiv.deriv]
    exact div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (eulerProd_ne_zero hq2))) hjt_neg_q_ne)
      h1q_ne
  have hD_neg_q_ne : D (-q) ≠ 0 := by
    have hd1_diff : DifferentiableAt ℂ (dslope den 1) (-q) :=
      ((Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds one_ne_zero)).mpr
        hden_diff).differentiableAt (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hq0))
    have hderiv_den : HasDerivAt den
        (-q⁻¹ * jacobiThetaProd (-q) (q ^ 2) * eulerProd (q ^ 2) ^ 3) (-q) := by
      have hpre : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiThetaProd w (q ^ 2) * (q * w⁻¹)) (-q) :=
        ((differentiableOn_jacobiThetaProd hq2).differentiableAt
          (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hq0))).mul
          ((differentiableAt_inv (neg_ne_zero.mpr hq0)).const_mul q)
      have harg : HasDerivAt (fun w : ℂ ↦ -w * q⁻¹) (-q⁻¹) (-q) := by
        simpa using (hasDerivAt_id (-q)).neg.mul_const q⁻¹
      have harg_val : -(-q) * q⁻¹ = 1 := by field_simp [hq0]
      have hjt_shift : HasDerivAt (fun w : ℂ ↦ jacobiThetaProd (-w * q⁻¹) (q ^ 2))
          (-eulerProd (q ^ 2) ^ 3 * -q⁻¹) (-q) :=
        (hasDerivAt_jacobiThetaProd_one hq2).comp_of_eq (-q) harg harg_val.symm
      have hprod := hpre.hasDerivAt.mul hjt_shift
      have hprod' : HasDerivAt
          (fun w : ℂ ↦
            jacobiThetaProd w (q ^ 2) * (q * w⁻¹) * jacobiThetaProd (-w * q⁻¹) (q ^ 2))
          (-q⁻¹ * jacobiThetaProd (-q) (q ^ 2) * eulerProd (q ^ 2) ^ 3) (-q) := by
        convert hprod using 1
        rw [harg_val, jacobiThetaProd_one hq2, mul_zero, zero_add]
        field_simp [hq0]
      refine hprod'.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hq0)] with w hw
      have hw0 : w ≠ 0 := hw
      have hnegwq : -w * q⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hw0) (inv_ne_zero hq0)
      have hmul_eq : (-w * q⁻¹) * q ^ 2 = -w * q := by field_simp [hq0]
      dsimp only [den]
      rw [← hmul_eq, jacobiThetaProd_mul_self hq2_ne hq2 hnegwq]
      have hinv_eq : -(-w * q⁻¹)⁻¹ = q * w⁻¹ := by field_simp [hq0, hw0]
      rw [hinv_eq]
      ring
    have hderiv_eq : HasDerivAt den ((-q - 1) * deriv (dslope den 1) (-q)) (-q) := by
      have hprod := ((hasDerivAt_id (-q)).sub_const (1 : ℂ)).mul hd1_diff.hasDerivAt
      have hval : dslope den 1 (-q) = 0 := by
        rw [dslope_of_ne _ (fun h ↦ by
          have hnorm := congrArg norm h
          rw [norm_neg, norm_one] at hnorm; linarith), slope_def_field, hden_neg_q, hden_1]
        simp
      have heq_fn : ((fun x : ℂ ↦ id x - 1) * dslope den 1) = den := funext fun w ↦ by
        have h := sub_smul_dslope den 1 w
        rw [hden_1, sub_zero, smul_eq_mul] at h
        exact h
      rw [heq_fn, hval, mul_zero, zero_add] at hprod
      exact hprod
    have hderiv_ne : deriv (dslope den 1) (-q) ≠ 0 := by
      intro hd0
      have heq := hderiv_den.unique hderiv_eq
      rw [hd0, mul_zero] at heq
      exact mul_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hq0)) hjt_neg_q_ne)
        (pow_ne_zero 3 (eulerProd_ne_zero hq2)) heq
    dsimp only [D]
    rwa [dslope_same]
  let r : ℝ := (1 + ‖q‖⁻¹) / 2
  have h1_lt_qinv : 1 < ‖q‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hq
  have h1_lt_r : 1 < r := by dsimp only [r]; linarith
  have hr_lt_qinv : r < ‖q‖⁻¹ := by dsimp only [r]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans h1_lt_r
  have hq2r_lt_q : ‖q ^ 2‖ * r < ‖q‖ := by
    rw [norm_pow, sq]
    have hmul : ‖q‖ * r < 1 := by
      have := mul_lt_mul_of_pos_left hr_lt_qinv (norm_pos_iff.mpr hq0)
      rwa [mul_inv_cancel₀ (norm_pos_iff.mpr hq0).ne'] at this
    nlinarith [norm_pos_iff.mpr hq0]
  let A : Set ℂ := {w : ℂ | ‖q ^ 2‖ * r ≤ ‖w‖ ∧ ‖w‖ ≤ r}
  have hD_A_ne : ∀ w ∈ A, D w ≠ 0 := by
    intro w ⟨hw_low, hw_high⟩
    by_cases hw1 : w = 1
    · rwa [hw1]
    · by_cases hwq : w = -q
      · rwa [hwq]
      · intro hD0
        have hden0 : den w = 0 := by rw [← hD_mul w, hD0, mul_zero]
        have hw0 : w ≠ 0 := fun h ↦ by
          rw [h, norm_zero] at hw_low
          linarith [mul_pos hq2_pos hr_pos]
        rcases mul_eq_zero.mp hden0 with hjt1 | hjt2
        · refine jacobiThetaProd_ne_zero hq2 (fun m hm ↦ ?_) hjt1
          have hnorm := congrArg norm hm
          rw [norm_zpow] at hnorm
          rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
          · have hge : ‖q ^ 2‖ ^ (-1 : ℤ) ≤ ‖q ^ 2‖ ^ m :=
              (zpow_le_zpow_iff_right_of_lt_one₀ hq2_pos hq2).mpr (by omega)
            rw [← hnorm, zpow_neg_one, norm_pow, sq, mul_inv] at hge
            have : ‖q‖⁻¹ < ‖q‖⁻¹ * ‖q‖⁻¹ := lt_mul_of_one_lt_right (by positivity) h1_lt_qinv
            linarith
          · rw [zpow_zero] at hm; exact hw1 hm
          · have hle : ‖q ^ 2‖ ^ m ≤ ‖q ^ 2‖ ^ (1 : ℤ) :=
              (zpow_le_zpow_iff_right_of_lt_one₀ hq2_pos hq2).mpr (by omega)
            rw [zpow_one] at hle
            have : ‖q ^ 2‖ < ‖q ^ 2‖ * r := lt_mul_of_one_lt_right hq2_pos h1_lt_r
            linarith
        · refine jacobiThetaProd_ne_zero hq2 (fun m hm ↦ ?_) hjt2
          have hnorm := congrArg norm hm
          rw [norm_mul, norm_neg, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ 2, ← zpow_mul] at hnorm
          have h1 : ‖q‖ ^ (2 * m) < ‖q‖ ^ (0 : ℤ) := by
            rw [zpow_zero]
            have hmul : ‖q‖ * r < 1 := by
              have := mul_lt_mul_of_pos_left hr_lt_qinv (norm_pos_iff.mpr hq0)
              rwa [mul_inv_cancel₀ (norm_pos_iff.mpr hq0).ne'] at this
            calc ‖q‖ ^ (2 * m) = ‖w‖ * ‖q‖ := by simpa using hnorm.symm
              _ ≤ r * ‖q‖ := mul_le_mul_of_nonneg_right hw_high (norm_nonneg q)
              _ < 1 := by linarith
          have h2 : ‖q‖ ^ (3 : ℤ) < ‖q‖ ^ (2 * m) := by
            have h3 : ‖q‖ ^ (3 : ℤ) = ‖q ^ 2‖ * ‖q‖ := by
              rw [norm_pow, show (3 : ℤ) = 2 + 1 by norm_num,
                zpow_add₀ (norm_pos_iff.mpr hq0).ne', zpow_two, zpow_one, sq]
            calc ‖q‖ ^ (3 : ℤ) = ‖q ^ 2‖ * ‖q‖ := h3
              _ < (‖q ^ 2‖ * r) * ‖q‖ := by
                have : ‖q ^ 2‖ < ‖q ^ 2‖ * r := lt_mul_of_one_lt_right hq2_pos h1_lt_r
                exact mul_lt_mul_of_pos_right this (norm_pos_iff.mpr hq0)
              _ ≤ ‖w‖ * ‖q‖ := mul_le_mul_of_nonneg_right hw_low (norm_nonneg q)
              _ = ‖q‖ ^ (2 * m) := by simpa using hnorm
          have hgt0 : (0 : ℤ) < 2 * m :=
            (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mp h1
          have hlt3 : 2 * m < 3 :=
            (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mp h2
          have hm1 : m = 1 := by omega
          subst hm1
          have hw_eq : w = -q := by
            have hmul := congrArg (· * (-q⁻¹)) hm
            simp only [zpow_one] at hmul
            field_simp [hq0] at hmul ⊢
            exact hmul
          exact hwq hw_eq
  have hregNum_quasi : ∀ w : ℂ, w ≠ 0 → regNum (w * q ^ 2) = -(w ^ 2 * q)⁻¹ * regNum w := by
    let S_good : Set ℂ := {u : ℂ | u ≠ 0 ∧ ∀ n : ℤ, u * q ^ (2 * n) ≠ -1}
    have hcont_lhs : ContinuousOn (fun w : ℂ ↦ regNum (w * q ^ 2)) {0}ᶜ :=
      hregNum_diff.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
        fun w (hw : w ∈ ({0}ᶜ : Set ℂ)) ↦ mul_ne_zero hw hq2_ne
    have hcont_rhs : ContinuousOn (fun w : ℂ ↦ -(w ^ 2 * q)⁻¹ * regNum w) {0}ᶜ :=
      (((continuousOn_id.pow 2 |>.mul continuousOn_const).inv₀
        (fun w (hw : w ∈ ({0}ᶜ : Set ℂ)) ↦ mul_ne_zero (pow_ne_zero 2 hw) hq0)).neg.mul
        hregNum_diff.continuousOn)
    have hdense : Dense S_good := by
      have hcount : Set.Countable (S_goodᶜ : Set ℂ) := by
        have hsub : S_goodᶜ ⊆ {0} ∪ ⋃ n : ℤ, {-(q ^ (2 * n))⁻¹} := by
          intro w hw
          simp only [S_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall,
            not_ne_iff] at hw
          rcases hw with rfl | ⟨n, hn⟩
          · exact Set.mem_union_left _ rfl
          · refine Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨n, ?_⟩)
            simp only [Set.mem_singleton_iff]
            have hq_ne : q ^ (2 * n) ≠ 0 := zpow_ne_zero _ hq0
            field_simp [hq_ne]
            linear_combination hn
        exact Set.Countable.mono hsub
          ((Set.countable_singleton 0).union
            (Set.countable_iUnion fun _ ↦ Set.countable_singleton _))
      simpa using hcount.dense_compl ℂ
    refine eqOn_of_open_dense_inter isOpen_compl_singleton hdense hcont_lhs hcont_rhs ?_
    rintro u _ ⟨hu0, huq⟩
    have huq2 : ∀ n : ℤ, (u * q ^ 2) * q ^ (2 * n) ≠ -1 := fun n h ↦ huq (n + 1) (by
      rw [← zpow_natCast q 2, mul_assoc, ← zpow_add₀ hq0] at h
      convert h using 3; ring)
    dsimp only [regNum]
    rw [regThetaF_eq_mul hq0 hq (mul_ne_zero hu0 hq2_ne) huq2,
      regThetaF_eq_mul hq0 hq hu0 huq,
      thetaQuotientSeries_mul_sq hq0 hu0,
      show -(u * q ^ 2) = (-u) * q ^ 2 by ring,
      jacobiThetaProd_mul_self hq2_ne hq2 (neg_ne_zero.mpr hu0),
      jacobiThetaProd_mul_self hq2_ne hq2 hu0,
      show -(-u)⁻¹ = u⁻¹ by ring,
      show -u * q ^ 2 * q = (-u * q) * q ^ 2 by ring,
      jacobiThetaProd_mul_self hq2_ne hq2 (mul_ne_zero (neg_ne_zero.mpr hu0) hq0)]
    field_simp [hu0, hq0]
    ring
  have hden_quasi : ∀ w : ℂ, w ≠ 0 → den (w * q ^ 2) = -(w ^ 2 * q)⁻¹ * den w := by
    intro w hw
    dsimp only [den]
    rw [jacobiThetaProd_mul_self hq2_ne hq2 hw,
      show -(w * q ^ 2) * q = (-w * q) * q ^ 2 by ring,
      jacobiThetaProd_mul_self hq2_ne hq2 (mul_ne_zero (neg_ne_zero.mpr hw) hq0)]
    field_simp [hw, hq0]
  have hexists_shift : ∀ w : ℂ, w ≠ 0 → ∃ k : ℤ, w * (q ^ 2) ^ k ∈ A := by
    intro w hw
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (q ^ 2)) hq2).const_mul ‖w‖))
      r hr_pos
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (q ^ 2)) hq2).const_mul ‖w⁻¹‖))
      ((2 * r)⁻¹) (by positivity)
    let S : Finset ℤ := Finset.Icc (-(N₂ : ℤ)) (N₁ : ℤ)
    let S' : Finset ℤ := S.filter fun m ↦ ‖w * (q ^ 2) ^ m‖ ≤ r
    have hN₁_mem : (N₁ : ℤ) ∈ S' := by
      simp only [S', S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, le_rfl⟩, ?_⟩
      have h := hN₁ N₁ le_rfl
      rw [Real.dist_eq, abs_lt] at h
      rw [norm_mul, norm_zpow, zpow_natCast]
      linarith
    have hS'_ne : S'.Nonempty := ⟨(N₁ : ℤ), hN₁_mem⟩
    let k : ℤ := S'.min' hS'_ne
    have hk_mem : k ∈ S' := Finset.min'_mem S' hS'_ne
    have hk_bound : -(N₂ : ℤ) ≤ k ∧ k ≤ (N₁ : ℤ) :=
      Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1
    have hk_norm : ‖w * (q ^ 2) ^ k‖ ≤ r := (Finset.mem_filter.mp hk_mem).2
    refine ⟨k, ?_, hk_norm⟩
    have hprev : r < ‖w * (q ^ 2) ^ (k - 1)‖ := by
      by_cases hk_eq : k = -(N₂ : ℤ)
      · rw [hk_eq]
        have h := hN₂ N₂ le_rfl
        rw [Real.dist_eq, abs_lt] at h
        have hinv : 2 * r < ‖w * (q ^ 2) ^ (-(N₂ : ℤ))‖ := by
          have hpos : 0 < ‖w * (q ^ 2) ^ (-(N₂ : ℤ))‖ :=
            norm_pos_iff.mpr (mul_ne_zero hw (zpow_ne_zero _ hq2_ne))
          rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast] at hpos ⊢
          have hinv' : ‖w⁻¹‖ * ‖q ^ 2‖ ^ N₂ < (2 * r)⁻¹ := by linarith
          rw [norm_inv] at hinv'
          have hmul_lt : (‖w‖ * (‖q ^ 2‖ ^ N₂)⁻¹)⁻¹ < (2 * r)⁻¹ := by
            rw [mul_inv, inv_inv]; exact hinv'
          rw [inv_lt_comm₀ hpos (by positivity)] at hmul_lt
          simpa [inv_inv] using hmul_lt
        have hstep : ‖w * (q ^ 2) ^ (-(N₂ : ℤ) - 1)‖ =
            ‖w * (q ^ 2) ^ (-(N₂ : ℤ))‖ * ‖q ^ 2‖⁻¹ := by
          rw [sub_eq_add_neg, zpow_add₀ hq2_ne, ← mul_assoc, norm_mul, zpow_neg_one, norm_inv]
        rw [hstep]
        have hinv_gt1 : 1 < ‖q ^ 2‖⁻¹ := (one_lt_inv₀ hq2_pos).mpr hq2
        nlinarith
      · by_contra hle_r
        push Not at hle_r
        have hmem' : k - 1 ∈ S' :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle_r⟩
        have hle_k : k ≤ k - 1 := Finset.min'_le S' (k - 1) hmem'
        omega
    have hstep : ‖w * (q ^ 2) ^ (k - 1)‖ = ‖w * (q ^ 2) ^ k‖ * ‖q ^ 2‖⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hq2_ne, ← mul_assoc, norm_mul, zpow_neg_one, norm_inv]
    rw [hstep, ← div_eq_mul_inv, lt_div_iff₀ hq2_pos] at hprev
    linarith
  -- Define W₀ = g / D on the open neighborhood V = {w ≠ 0 | D w ≠ 0} of the compact annulus A.
  let V : Set ℂ := {w : ℂ | w ≠ 0 ∧ D w ≠ 0}
  have hV_open : IsOpen V :=
    hD_diff.continuousOn.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hA_sub_V : A ⊆ V := fun w hw ↦
    ⟨fun hw0 ↦ by
      simp only [A, Set.mem_ofPred_eq, hw0, norm_zero] at hw
      linarith [mul_pos hq2_pos hr_pos, hw.1], hD_A_ne w hw⟩
  let W₀ : ℂ → ℂ := fun w ↦ g w / D w
  have hW₀_diff : DifferentiableOn ℂ W₀ V :=
    (hg_diff.mono fun w (hw : w ∈ V) ↦ hw.1).div
      (hD_diff.mono fun w (hw : w ∈ V) ↦ hw.1) fun w (hw : w ∈ V) ↦ hw.2
  have hW₀_quasi_dense : ∀ u : ℂ, u ≠ 0 → u ≠ 1 → u ≠ -q → u * q ^ 2 ≠ 1 → u * q ^ 2 ≠ -q →
      D u ≠ 0 → D (u * q ^ 2) ≠ 0 → W₀ (u * q ^ 2) = W₀ u := by
    intro u hu0 hu1 huq huq2 huq3 hDu1 hDu2
    dsimp only [W₀]
    rw [div_eq_div_iff hDu2 hDu1]
    have hfac1 : (u * q ^ 2 - 1) * (u * q ^ 2 + q) * (u - 1) * (u + q) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (sub_ne_zero.mpr huq2) (fun h ↦ huq3 (eq_neg_of_add_eq_zero_left h)))
          (sub_ne_zero.mpr hu1))
        (fun h ↦ huq (eq_neg_of_add_eq_zero_left h))
    have hrel_u : (u * q ^ 2 - 1) * (u * q ^ 2 + q) * (u - 1) * (u + q) *
        (g (u * q ^ 2) * D u) =
        (u * q ^ 2 - 1) * (u * q ^ 2 + q) * (u - 1) * (u + q) *
        (g u * D (u * q ^ 2)) := by
      calc (u * q ^ 2 - 1) * (u * q ^ 2 + q) * (u - 1) * (u + q) * (g (u * q ^ 2) * D u)
          = ((u * q ^ 2 - 1) * (u * q ^ 2 + q) * g (u * q ^ 2)) * ((u - 1) * (u + q) * D u) := by
            ring
        _ = regNum (u * q ^ 2) * den u := by rw [hg_mul, hD_mul]
        _ = (-(u ^ 2 * q)⁻¹ * regNum u) * den u := by rw [hregNum_quasi u hu0]
        _ = regNum u * (-(u ^ 2 * q)⁻¹ * den u) := by ring
        _ = regNum u * den (u * q ^ 2) := by rw [hden_quasi u hu0]
        _ = ((u - 1) * (u + q) * g u) * ((u * q ^ 2 - 1) * (u * q ^ 2 + q) * D (u * q ^ 2)) := by
            rw [hg_mul, hD_mul]
        _ = _ := by ring
    exact mul_left_cancel₀ hfac1 hrel_u
  -- On the dense set Ω avoiding all lattice zeros of den, D(u * (q^2)^m) ≠ 0 and W₀ is invariant.
  let Ω : Set ℂ := {u : ℂ | u ≠ 0 ∧ ∀ m : ℤ, u ≠ (q ^ 2) ^ m ∧ u ≠ -q * (q ^ 2) ^ m}
  have hΩ_dense : Dense Ω := by
    have hcount : Set.Countable (Ωᶜ : Set ℂ) := by
      have hsub : Ωᶜ ⊆ {0} ∪ ⋃ m : ℤ, {(q ^ 2) ^ m, -q * (q ^ 2) ^ m} := by
        intro u hu
        simp only [Ω, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall,
          not_ne_iff] at hu
        rcases hu with rfl | ⟨m, hm | hm⟩
        · exact Set.mem_union_left _ rfl
        · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨m, Or.inl hm⟩)
        · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)
      exact Set.Countable.mono hsub
        ((Set.countable_singleton 0).union (Set.countable_iUnion fun _ ↦
          (Set.countable_singleton _).insert _))
    simpa using hcount.dense_compl ℂ
  have hΩ_D_ne : ∀ u ∈ Ω, ∀ m : ℤ, D (u * (q ^ 2) ^ m) ≠ 0 := by
    rintro u ⟨hu0, hu_avoid⟩ m hD0
    have hden0 : den (u * (q ^ 2) ^ m) = 0 := by rw [← hD_mul _, hD0, mul_zero]
    rcases mul_eq_zero.mp hden0 with hjt1 | hjt2
    · refine jacobiThetaProd_ne_zero hq2 (fun l hl ↦ ?_) hjt1
      apply (hu_avoid (l - m)).1
      have hmul := congrArg (· * (q ^ 2) ^ (-m)) hl
      rw [mul_assoc, ← zpow_add₀ hq2_ne, add_neg_cancel, zpow_zero, mul_one,
        ← zpow_add₀ hq2_ne, ← sub_eq_add_neg] at hmul
      exact hmul
    · refine jacobiThetaProd_ne_zero hq2 (fun l hl ↦ ?_) hjt2
      apply (hu_avoid (l - m - 1)).2
      have hmul := congrArg (· * (-(q ^ 2) ^ (-m) * q⁻¹)) hl
      have hlhs : -(u * (q ^ 2) ^ m) * q * (-(q ^ 2) ^ (-m) * q⁻¹) = u := by
        calc -(u * (q ^ 2) ^ m) * q * (-(q ^ 2) ^ (-m) * q⁻¹)
            = u * ((q ^ 2) ^ m * (q ^ 2) ^ (-m)) * (q * q⁻¹) := by ring
          _ = u := by
            rw [← zpow_add₀ hq2_ne, add_neg_cancel, zpow_zero, mul_one, mul_inv_cancel₀ hq0,
              mul_one]
      have hrhs : (q ^ 2) ^ l * (-(q ^ 2) ^ (-m) * q⁻¹) = -q * (q ^ 2) ^ (l - m - 1) := by
        have hsplit : (q ^ 2) ^ (l - m - 1) = (q ^ 2) ^ l * (q ^ 2) ^ (-m) * (q ^ 2)⁻¹ := by
          rw [show l - m - 1 = l + -m + (-1 : ℤ) by ring, zpow_add₀ hq2_ne, zpow_add₀ hq2_ne,
            zpow_neg_one]
        rw [hsplit]
        field_simp [hq0, hq2_ne]
      rw [hlhs, hrhs] at hmul
      exact hmul
  have hΩ_W₀_shift : ∀ u ∈ Ω, ∀ m : ℤ, W₀ (u * (q ^ 2) ^ m) = W₀ u := by
    intro u hu m
    have hu0 := hu.1
    have hstep_u : ∀ k : ℤ, W₀ (u * (q ^ 2) ^ (k + 1)) = W₀ (u * (q ^ 2) ^ k) := by
      intro k
      have hk_eq : u * (q ^ 2) ^ (k + 1) = (u * (q ^ 2) ^ k) * q ^ 2 := by
        rw [zpow_add₀ hq2_ne, zpow_one]; ring
      rw [hk_eq]
      refine hW₀_quasi_dense _ (mul_ne_zero hu0 (zpow_ne_zero _ hq2_ne))
        (fun h ↦ (hu.2 (-k)).1 (by
          have := congrArg (· * (q ^ 2) ^ (-k)) h
          rw [mul_assoc, ← zpow_add₀ hq2_ne, add_neg_cancel, zpow_zero, mul_one, one_mul] at this
          exact this))
        (fun h ↦ (hu.2 (-k)).2 (by
          have := congrArg (· * (q ^ 2) ^ (-k)) h
          rw [mul_assoc, ← zpow_add₀ hq2_ne, add_neg_cancel, zpow_zero, mul_one] at this
          exact this))
        (fun h ↦ (hu.2 (-(k + 1))).1 (by
          rw [← hk_eq] at h
          have := congrArg (· * (q ^ 2) ^ (-(k + 1))) h
          rw [mul_assoc, ← zpow_add₀ hq2_ne, add_neg_cancel, zpow_zero, mul_one, one_mul] at this
          exact this))
        (fun h ↦ (hu.2 (-(k + 1))).2 (by
          rw [← hk_eq] at h
          have := congrArg (· * (q ^ 2) ^ (-(k + 1))) h
          rw [mul_assoc, ← zpow_add₀ hq2_ne, add_neg_cancel, zpow_zero, mul_one] at this
          exact this))
        (hΩ_D_ne u hu k)
        (hk_eq ▸ hΩ_D_ne u hu (k + 1))
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih => rw [hstep_u k, ih]
    | pred k ih =>
      have h := hstep_u (-k - 1)
      rw [show (-k - 1 : ℤ) + 1 = -k by ring] at h
      rw [← h, ih]
  -- Local charts V_k = {w ≠ 0 | w * (q^2)^k ∈ V} agree on overlaps by density of Ω.
  let chart : ℤ → Set ℂ := fun k ↦ {w : ℂ | w ≠ 0 ∧ w * (q ^ 2) ^ k ∈ V}
  have hchart_open : ∀ k : ℤ, IsOpen (chart k) := fun k ↦
    isOpen_compl_singleton.inter (hV_open.preimage (continuous_id.mul continuous_const))
  have hchart_agree : ∀ j k : ℤ, ∀ w ∈ chart j ∩ chart k,
      W₀ (w * (q ^ 2) ^ j) = W₀ (w * (q ^ 2) ^ k) := by
    intro j k w hw
    let U : Set ℂ := chart j ∩ chart k
    have hU_open : IsOpen U := (hchart_open j).inter (hchart_open k)
    have hcont1 : ContinuousOn (fun u : ℂ ↦ W₀ (u * (q ^ 2) ^ j)) U :=
      hW₀_diff.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
        fun _ hu ↦ hu.1.2
    have hcont2 : ContinuousOn (fun u : ℂ ↦ W₀ (u * (q ^ 2) ^ k)) U :=
      hW₀_diff.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
        fun _ hu ↦ hu.2.2
    exact eqOn_of_open_dense_inter hU_open hΩ_dense hcont1 hcont2
      (fun u _ hu ↦ (hΩ_W₀_shift u hu j).trans (hΩ_W₀_shift u hu k).symm) w hw
  -- Glue the local charts into a holomorphic bounded function W_ext on {0}ᶜ.
  let W_ext : ℂ → ℂ := fun w ↦
    if hw : w = 0 then 0 else W₀ (w * (q ^ 2) ^ (Classical.choose (hexists_shift w hw)))
  have hW_ext_chart : ∀ (k : ℤ) (w : ℂ), w ∈ chart k → W_ext w = W₀ (w * (q ^ 2) ^ k) := by
    intro k w hwk
    dsimp only [W_ext]
    rw [dite_eq_right (fun hw0 ↦ (hwk.1 hw0).elim)]
    have hk0 : w ∈ chart (Classical.choose (hexists_shift w hwk.1)) :=
      ⟨hwk.1, hA_sub_V (Classical.choose_spec (hexists_shift w hwk.1))⟩
    exact hchart_agree _ k w ⟨hk0, hwk⟩
  have hW_ext_diff : DifferentiableOn ℂ W_ext {0}ᶜ := by
    intro w hw
    let k₀ : ℤ := Classical.choose (hexists_shift w hw)
    have hwk₀ : w ∈ chart k₀ := ⟨hw, hA_sub_V (Classical.choose_spec (hexists_shift w hw))⟩
    have hdiff_k₀ : DifferentiableAt ℂ (fun u : ℂ ↦ W₀ (u * (q ^ 2) ^ k₀)) w :=
      (hW₀_diff.comp (differentiableOn_id.mul (differentiableOn_const _))
        fun u (hu : u ∈ chart k₀) ↦ hu.2).differentiableAt ((hchart_open k₀).mem_nhds hwk₀)
    refine (hdiff_k₀.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(hchart_open k₀).mem_nhds hwk₀] with u hu
    exact hW_ext_chart k₀ u hu
  have hA_compact : IsCompact A := by
    have hA_eq : A = Metric.closedBall (0 : ℂ) r ∩ {w : ℂ | ‖q ^ 2‖ * r ≤ ‖w‖} := by
      ext w; simp [A, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [hA_eq]
    exact (isCompact_closedBall (0 : ℂ) r).inter_right
      (isClosed_le continuous_const continuous_norm)
  obtain ⟨M, hM⟩ := hA_compact.exists_bound_of_continuousOn (hW₀_diff.continuousOn.mono hA_sub_V)
  have hW_ext_bdd : ∀ w : ℂ, w ≠ 0 → ‖W_ext w‖ ≤ max M 0 := by
    intro w hw
    dsimp only [W_ext]
    rw [dite_eq_right (fun hw0 ↦ (hw hw0).elim)]
    exact (hM _ (Classical.choose_spec (hexists_shift w hw))).trans (le_max_left _ _)
  let W_entire : ℂ → ℂ := Function.update W_ext 0 (limUnder (𝓝[≠] 0) W_ext)
  have hW_entire_diff : Differentiable ℂ W_entire := by
    rw [← differentiableOn_univ]
    refine Complex.differentiableOn_update_limUnder_of_bddAbove Filter.univ_mem
      (by simpa [Set.compl_eq_univ_sdiff] using hW_ext_diff)
      ⟨max M 0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hw
    exact hW_ext_bdd w hw
  have hneg1_A : (-1 : ℂ) ∈ A := by
    simp only [A, Set.mem_ofPred_eq, norm_neg, norm_one]
    exact ⟨(hq2r_lt_q.trans hq).le, h1_lt_r.le⟩
  have hW_neg1 : W_ext (-1) = 0 := by
    rw [hW_ext_chart 0 (-1) ⟨by norm_num, by simpa using hA_sub_V hneg1_A⟩]
    simp only [zpow_zero, mul_one, W₀]
    have hfac : ((-1 : ℂ) - 1) * (-1 + q) ≠ 0 := by
      refine mul_ne_zero (by norm_num) fun h ↦ ?_
      have : q = 1 := by linear_combination h
      have hnorm := congrArg norm this
      rw [norm_one] at hnorm; linarith
    have hmul := hg_mul (-1)
    rw [hregNum_neg1] at hmul
    have hg_neg1 : g (-1) = 0 := (mul_eq_zero.mp hmul).resolve_left hfac
    rw [hg_neg1, zero_div]
  obtain ⟨kz, hkzA⟩ := hexists_shift z hz
  have hW_entire_bdd : Bornology.IsBounded (Set.range W_entire) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max (max M 0) ‖W_entire 0‖, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hw : w = 0
    · subst hw; exact le_max_right _ _
    · dsimp only [W_entire]
      rw [Function.update_of_ne hw]
      exact (hW_ext_bdd w hw).trans (le_max_left _ _)
  have hW_const := hW_entire_diff.apply_eq_apply_of_bounded hW_entire_bdd z (-1)
  dsimp only [W_entire] at hW_const
  rw [Function.update_of_ne hz, Function.update_of_ne (by norm_num), hW_neg1] at hW_const
  rw [hW_ext_chart kz z ⟨hz, hA_sub_V hkzA⟩] at hW_const
  have hgz : g (z * (q ^ 2) ^ kz) = 0 := by
    dsimp only [W₀] at hW_const
    exact (div_eq_zero_iff.mp hW_const).resolve_right (hD_A_ne _ hkzA)
  have hregNum_zk : regNum (z * (q ^ 2) ^ kz) = 0 := by
    rw [← hg_mul _, hgz, mul_zero]
  have hregNum_z : regNum z = 0 := by
    have hpos_r : ∀ (n : ℕ) (w : ℂ), w ≠ 0 → regNum (w * (q ^ 2) ^ (n : ℤ)) = 0 → regNum w = 0 := by
      intro n
      induction n with
      | zero => intro w _ h; simpa using h
      | succ n ih =>
        intro w hw h
        rw [show w * (q ^ 2) ^ ((n + 1 : ℕ) : ℤ) = (w * q ^ 2) * (q ^ 2) ^ (n : ℤ) by
          push_cast; rw [zpow_add₀ hq2_ne, zpow_one]; ring] at h
        have h1 := ih (w * q ^ 2) (mul_ne_zero hw hq2_ne) h
        rw [hregNum_quasi w hw] at h1
        have hfac : -(w ^ 2 * q)⁻¹ ≠ 0 :=
          neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hw) hq0))
        exact (mul_eq_zero.mp h1).resolve_left hfac
    have hneg_r : ∀ (n : ℕ) (w : ℂ), w ≠ 0 →
        regNum (w * (q ^ 2) ^ (-(n : ℤ))) = 0 → regNum w = 0 := by
      intro n
      induction n with
      | zero => intro w _ h; simpa using h
      | succ n ih =>
        intro w hw h
        let u : ℂ := w * (q ^ 2) ^ (-((n + 1 : ℕ) : ℤ))
        have hu0 : u ≠ 0 := mul_ne_zero hw (zpow_ne_zero _ hq2_ne)
        have h1 : regNum (u * q ^ 2) = 0 := by
          rw [hregNum_quasi u hu0, h, mul_zero]
        rw [show u * q ^ 2 = w * (q ^ 2) ^ (-(n : ℤ)) by
          dsimp only [u]; push_cast
          rw [show -((n : ℤ) + 1) = -(n : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hq2_ne, zpow_neg_one]
          field_simp [hq2_ne]] at h1
        exact ih w hw h1
    rcases Int.eq_nat_or_neg kz with ⟨n, rfl | rfl⟩
    · exact hpos_r n z hz hregNum_zk
    · exact hneg_r n z hz hregNum_zk
  dsimp only [regNum] at hregNum_z
  rw [regThetaF_eq_mul hq0 hq hz hzq] at hregNum_z
  exact sub_eq_zero.mp hregNum_z

end Papers.arxiv_2510_21157
