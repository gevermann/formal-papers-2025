module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "$q$-analogues of
   $\pi$-formulas due to Ramanujan and Guillera", arXiv:2509.05897,
   https://arxiv.org/abs/2509.05897v1. Original paper copyright (c) 2025 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.Carlson
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGamma

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Shared Definitions, WZ Normalization, and Analytic Continuation Framework

Foundational definitions and analytic tools for the formalization of John M. Campbell's paper
*$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897`):

1. **Half-order $q$-Pochhammer symbols and right-hand side products** (Section 1.1):
   `qPochhammerHalf`, `rhsRatioTwo`, and `rhsRatioThree`, representing $(a; q^2)_{1/2}$ under
   the $q \mapsto q^2$ substitution and the two right-hand side $q$-Pochhammer ratios
   $\left[\begin{smallmatrix} q, q \\ q^2, q^3 \end{smallmatrix} \mid q^2\right]_{1/2}$ and
   $\left[\begin{smallmatrix} q, q, q \\ q^2, q^2, q^3 \end{smallmatrix} \mid q^2\right]_{1/2}$,
   together with their infinite-product simplifications, `QCalculus.complexQPochhammer` and
   `QCalculus.qGamma` bridges, and holomorphy on the open unit disk.
2. **Negative-exponent $q$-Pochhammer reversal identities**:
   `qPochhammer_one_sub_two_mul` and `qPochhammer_three_sub_four_mul` reducing
   $(q^{1-2n}; q^2)_n$ and $(q^{3-4n}; q^2)_n$ to positive-exponent $(q; q^2)_m$ products.
3. **Wilf--Zeilberger pairs and `EKHAD`-normalization** (Sections 1 & 2.2):
   `IsWZPair`, `wzCompanionH`, `ekhadNormalizeF`, `ekhadNormalizeG`, the general normalization
   theorem `isWZPair_ekhadNormalize`, and the triangular WZ telescoping identity
   `sum_wzCompanionH_sub_sum_G` / `hasSum_wzCompanionH_of_hasSum_G`.
4. **Carlson right-half-plane specialization and punctured-disk analytic continuation**:
   `hasSum_G_zero_eq_G_zero_one_half_of_wz` and `eqOn_puncturedUnitDisk_of_eqOn_Ioo`.

## Main declarations

* `Papers.arxiv_2509_05897.qPochhammerHalf`, `Papers.arxiv_2509_05897.rhsRatioTwo`,
  `Papers.arxiv_2509_05897.rhsRatioThree`,
  `Papers.arxiv_2509_05897.norm_sq_lt_one_of_norm_lt_one`: half-order $q$-Pochhammer ratio
  symbols and unit-disk norm helper.
* `Papers.arxiv_2509_05897.rhsRatioTwo_eq_qPochhammerInf`,
  `Papers.arxiv_2509_05897.rhsRatioThree_eq_qPochhammerInf`,
  `Papers.arxiv_2509_05897.rhsRatioTwo_ofReal_eq_inv_qGamma_sq`,
  `Papers.arxiv_2509_05897.rhsRatioThree_ofReal_eq_qGamma`: closed-form infinite-product and
  $q$-Gamma reductions.
* `Papers.arxiv_2509_05897.qPochhammer_one_sub_two_mul`,
  `Papers.arxiv_2509_05897.qPochhammer_three_sub_four_mul`: negative-exponent reversal identities.
* `Papers.arxiv_2509_05897.IsWZPair`, `Papers.arxiv_2509_05897.wzCompanionH`,
  `Papers.arxiv_2509_05897.ekhadNormalizeF`, `Papers.arxiv_2509_05897.ekhadNormalizeG`,
  `Papers.arxiv_2509_05897.isWZPair_ekhadNormalize`,
  `Papers.arxiv_2509_05897.hasSum_wzCompanionH_of_hasSum_G`,
  `Papers.arxiv_2509_05897.wz_seeds_identity`: WZ pair, `EKHAD`-normalization, and WZ seeds.
* `Papers.arxiv_2509_05897.hasSum_G_zero_eq_tsum_one_half_of_wz`,
  `Papers.arxiv_2509_05897.hasSum_G_zero_eq_G_zero_one_half_of_wz`,
  `Papers.arxiv_2509_05897.hasSum_G_zero_eq_G_zero_add_one_one_half_of_wz`,
  `Papers.arxiv_2509_05897.eqOn_puncturedUnitDisk_of_eqOn_Ioo`: Carlson specialization and
  analytic continuation across the punctured open unit disk.

## Source correspondence

* Section 1 (`\eqref{WZdifference}`, `\eqref{definitionH}`, `\eqref{mainGH}`):
  `IsWZPair`, `wzCompanionH`, `sum_wzCompanionH_sub_sum_G`, `hasSum_wzCompanionH_of_hasSum_G`.
* Section 1.1 (`\label{sectionPrelim}`, `\eqref{ChuqPochhammer}`):
  `qPochhammerHalf`, `rhsRatioTwo`, `rhsRatioThree`.
* Section 2.2 (`\label{EKHADoutline}`, `\eqref{lettingoverlinescrF}`):
  `ekhadNormalizeF`, `ekhadNormalizeG`, `isWZPair_ekhadNormalize`.
* Section 2.4 (`\eqref{displayWZseeds}`): `wz_seeds_identity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Set Topology

/-! ### Half-order $q$-Pochhammer symbols and right-hand side products -/

section HalfOrderQPochhammer

/-- Half-order $q$-Pochhammer symbol $(a; q^2)_{1/2} = (a; q^2)_\infty / (a q; q^2)_\infty$
obtained under the $q \mapsto q^2$ substitution of $(a; q)_{1/2} = (a; q)_\infty /
(a q^{1/2}; q)_\infty$. -/
noncomputable def qPochhammerHalf (a q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf a (q ^ 2) / TauCeti.qPochhammerInf (a * q) (q ^ 2)

/-- Definitional expansion of `qPochhammerHalf`. -/
theorem qPochhammerHalf_def (a q : ℂ) :
    qPochhammerHalf a q =
      TauCeti.qPochhammerInf a (q ^ 2) / TauCeti.qPochhammerInf (a * q) (q ^ 2) := by
  rfl

/-- For `0 < q.re`, the principal complex square root `(q ^ 2) ^ (1 / 2 : ℂ)` equals `q`. -/
theorem sq_cpow_one_half_of_re_pos {q : ℂ} (hq : 0 < q.re) :
    (q ^ 2) ^ ((1 / 2 : ℂ)) = q := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
  have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hsq : ((q ^ 2) ^ ((1 / 2 : ℂ))) ^ 2 = q ^ 2 := by
    rw [← Complex.cpow_mul_nat, show ((1 / 2 : ℂ) * (2 : ℕ)) = 1 by norm_num,
      Complex.cpow_one]
  have hre : 0 < ((q ^ 2) ^ ((1 / 2 : ℂ))).re := by
    rw [Complex.cpow_def_of_ne_zero hq2_ne, Complex.exp_re, Complex.mul_re]
    norm_num
    rw [Complex.log_im]
    have hcos_pos : 0 < Real.cos q.arg := by
      rw [Complex.cos_arg hq0]
      exact div_pos hq (norm_pos_iff.mpr hq0)
    have hpi1 : -Real.pi < q.arg := Complex.neg_pi_lt_arg q
    have hpi2 : q.arg ≤ Real.pi := Complex.arg_le_pi q
    have hlt1 : -(Real.pi / 2) < q.arg := by
      by_contra hle
      push Not at hle
      have hnonpos : Real.cos q.arg ≤ 0 := by
        have hshift : Real.cos q.arg = -Real.cos (q.arg + Real.pi) := by
          rw [Real.cos_add_pi, neg_neg]
        rw [hshift]
        have hmem : q.arg + Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], by linarith⟩
        linarith [Real.cos_nonneg_of_mem_Icc hmem]
      linarith
    have hlt2 : q.arg < Real.pi / 2 := by
      by_contra hle
      push Not at hle
      have hnonpos : Real.cos q.arg ≤ 0 := by
        have hshift : Real.cos q.arg = -Real.cos (q.arg - Real.pi) := by
          rw [Real.cos_sub_pi, neg_neg]
        rw [hshift]
        have hmem : q.arg - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith, by linarith [Real.pi_pos]⟩
        linarith [Real.cos_nonneg_of_mem_Icc hmem]
      linarith
    have harg : (q ^ 2).arg = 2 * q.arg := by
      rw [sq, Complex.arg_mul hq0 hq0]
      · ring
      · constructor <;> linarith
    have hcos : 0 < Real.cos ((q ^ 2).arg * (1 / 2)) := by
      rw [harg, show 2 * q.arg * (1 / 2) = q.arg by ring]
      exact hcos_pos
    exact mul_pos (Real.exp_pos _) hcos
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hre' := congrArg Complex.re h
    rw [Complex.neg_re] at hre'
    linarith

/-- Agreement of `qPochhammerHalf a q` with `QCalculus.complexQPochhammer a (q ^ 2) (1 / 2)`
for `0 < q.re`. -/
theorem qPochhammerHalf_eq_complexQPochhammer (a : ℂ) {q : ℂ} (hq : 0 < q.re) :
    qPochhammerHalf a q = QCalculus.complexQPochhammer a (q ^ 2) (1 / 2) := by
  rw [qPochhammerHalf_def, QCalculus.complexQPochhammer_def, sq_cpow_one_half_of_re_pos hq]

/-- The right-hand side half-order $q$-Pochhammer product
$\left[\begin{smallmatrix} q, q \\ q^2, q^3 \end{smallmatrix} \mid q^2\right]_{1/2}$
appearing in Theorems 1, 2, 5, and 6. -/
noncomputable def rhsRatioTwo (q : ℂ) : ℂ :=
  (qPochhammerHalf q q * qPochhammerHalf q q) /
    (qPochhammerHalf (q ^ 2) q * qPochhammerHalf (q ^ 3) q)

/-- Definitional expansion of `rhsRatioTwo`. -/
theorem rhsRatioTwo_def (q : ℂ) :
    rhsRatioTwo q =
      (qPochhammerHalf q q * qPochhammerHalf q q) /
        (qPochhammerHalf (q ^ 2) q * qPochhammerHalf (q ^ 3) q) := by
  rfl

/-- The right-hand side half-order $q$-Pochhammer product
$\left[\begin{smallmatrix} q, q, q \\ q^2, q^2, q^3 \end{smallmatrix} \mid q^2\right]_{1/2}$
appearing in Theorems 3 and 4. -/
noncomputable def rhsRatioThree (q : ℂ) : ℂ :=
  (qPochhammerHalf q q ^ 3) /
    (qPochhammerHalf (q ^ 2) q ^ 2 * qPochhammerHalf (q ^ 3) q)

/-- Definitional expansion of `rhsRatioThree`. -/
theorem rhsRatioThree_def (q : ℂ) :
    rhsRatioThree q =
      (qPochhammerHalf q q ^ 3) /
        (qPochhammerHalf (q ^ 2) q ^ 2 * qPochhammerHalf (q ^ 3) q) := by
  rfl

@[simp]
theorem qPochhammerHalf_zero_right (a : ℂ) : qPochhammerHalf a 0 = 1 - a := by
  rw [qPochhammerHalf_def, zero_pow two_ne_zero, mul_zero, TauCeti.qPochhammerInf_zero_left,
    div_one, TauCeti.qPochhammerInf_zero_right]

@[simp]
theorem rhsRatioTwo_zero : rhsRatioTwo 0 = 1 := by
  simp [rhsRatioTwo_def]

@[simp]
theorem rhsRatioThree_zero : rhsRatioThree 0 = 1 := by
  simp [rhsRatioThree_def]

/-- Auxiliary norm bound `‖q ^ 2‖ < 1` from `‖q‖ < 1`. -/
theorem norm_sq_lt_one_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma norm_pow_three_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 3‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private lemma norm_pow_four_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 4‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- Telescoping infinite-product simplification of `rhsRatioTwo q` for `‖q‖ < 1`:
$\left[\begin{smallmatrix} q, q \\ q^2, q^3 \end{smallmatrix} \mid q^2\right]_{1/2} =
\frac{(q; q^2)_\infty^2}{(1 - q^2)(q^2; q^2)_\infty^2}$. -/
theorem rhsRatioTwo_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    rhsRatioTwo q =
      TauCeti.qPochhammerInf q (q ^ 2) ^ 2 /
        ((1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq
  have hp2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hp3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (norm_pow_three_lt_one hq)
  have hp4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (norm_pow_four_lt_one hq)
  have h1q2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq2; exact lt_irrefl 1 hq2
  have hshift2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      (1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ 2)]
    congr 2; ring
  have hqq : q * q = q ^ 2 := by ring
  have hq2q : q ^ 2 * q = q ^ 3 := by ring
  have hq3q : q ^ 3 * q = q ^ 4 := by ring
  rw [rhsRatioTwo, qPochhammerHalf_def, qPochhammerHalf_def, qPochhammerHalf_def,
    hqq, hq2q, hq3q, hshift2]
  field_simp [hp2, hp3, hp4, h1q2]

/-- Telescoping infinite-product simplification of `rhsRatioThree q` for `‖q‖ < 1`:
$\left[\begin{smallmatrix} q, q, q \\ q^2, q^2, q^3 \end{smallmatrix} \mid q^2\right]_{1/2} =
\frac{(q; q^2)_\infty^4}{(1 - q)(1 - q^2)(q^2; q^2)_\infty^4}$. -/
theorem rhsRatioThree_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    rhsRatioThree q =
      TauCeti.qPochhammerInf q (q ^ 2) ^ 4 /
        ((1 - q) * (1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq
  have hp1 : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hp2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hp3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (norm_pow_three_lt_one hq)
  have hp4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (norm_pow_four_lt_one hq)
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq; exact lt_irrefl 1 hq
  have h1q2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq2; exact lt_irrefl 1 hq2
  have hshift1 : TauCeti.qPochhammerInf q (q ^ 2) =
      (1 - q) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 q]
    congr 2; ring
  have hshift2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      (1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ 2)]
    congr 2; ring
  have hqq : q * q = q ^ 2 := by ring
  have hq2q : q ^ 2 * q = q ^ 3 := by ring
  have hq3q : q ^ 3 * q = q ^ 4 := by ring
  rw [rhsRatioThree, qPochhammerHalf_def, qPochhammerHalf_def, qPochhammerHalf_def,
    hqq, hq2q, hq3q, hshift1, hshift2]
  field_simp [hp1, hp2, hp3, hp4, h1q, h1q2]

/-- Expression of `rhsRatioTwo (q : ℂ)` in terms of `QCalculus.qGamma (q ^ 2) (1 / 2)` for
`q : ℝ` with `0 < q < 1`. -/
theorem rhsRatioTwo_ofReal_eq_inv_qGamma_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    rhsRatioTwo (q : ℂ) = (QCalculus.qGamma (q ^ 2) (1 / 2))⁻¹ ^ 2 := by
  have hqC : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hq2_norm : ‖((q ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg hq2_pos.le]; exact hq2_lt
  have h1q2_ne : ((1 - q ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq2_lt).ne'
  have hp2 : TauCeti.qPochhammerInf ((q ^ 2 : ℝ) : ℂ) ((q ^ 2 : ℝ) : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2_norm hq2_norm
  have hp1 : TauCeti.qPochhammerInf (q : ℂ) ((q ^ 2 : ℝ) : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2_norm hqC
  have hpow_half : (((1 - q ^ 2 : ℝ) : ℂ) ^ (1 - (1 / 2 : ℂ))) ^ 2 = ((1 - q ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.cpow_mul_nat, show (1 - (1 / 2 : ℂ)) * (2 : ℕ) = 1 by norm_num,
      Complex.cpow_one]
  have hq_cpow : (((q ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (q : ℂ) := by
    rw [Complex.ofReal_pow, sq_cpow_one_half_of_re_pos (by simpa using hq0)]
  rw [rhsRatioTwo_eq_qPochhammerInf hqC, QCalculus.qGamma_def, hq_cpow]
  have h1q2_ne' : (1 : ℂ) - (q : ℂ) ^ 2 ≠ 0 := by simpa using h1q2_ne
  rw [inv_div, div_pow, mul_pow, hpow_half]
  push_cast
  field_simp [hp1, hp2, h1q2_ne']

/-- Expression of `rhsRatioThree (q : ℂ)` in terms of `QCalculus.qGamma (q ^ 2) (1 / 2)` for
`q : ℝ` with `0 < q < 1`. -/
theorem rhsRatioThree_ofReal_eq_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    rhsRatioThree (q : ℂ) = (1 + (q : ℂ)) * (QCalculus.qGamma (q ^ 2) (1 / 2))⁻¹ ^ 4 := by
  have hqC : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm
  have hpow4 : (QCalculus.qGamma (q ^ 2) (1 / 2))⁻¹ ^ 4 =
      ((QCalculus.qGamma (q ^ 2) (1 / 2))⁻¹ ^ 2) ^ 2 := by ring
  rw [rhsRatioThree_eq_qPochhammerInf hqC, hpow4, ← rhsRatioTwo_ofReal_eq_inv_qGamma_sq hq0 hq1,
    rhsRatioTwo_eq_qPochhammerInf hqC]
  have hsq : (1 : ℂ) - (q : ℂ) ^ 2 = (1 - (q : ℂ)) * (1 + (q : ℂ)) := by ring
  rw [hsq]
  field_simp [h1q]

/-- Holomorphy of `q ↦ TauCeti.qPochhammerInf (w q) (q ^ 2)` on any open set `U ⊆ {q | ‖q‖ < 1}`
whenever `w` is holomorphic on `U`. -/
theorem differentiableOn_qPochhammerInf_sq {U : Set ℂ} (hU : IsOpen U)
    (hU1 : ∀ q ∈ U, ‖q‖ < 1) {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U) :
    DifferentiableOn ℂ (fun q ↦ TauCeti.qPochhammerInf (w q) (q ^ 2)) U := by
  have hq2 : DifferentiableOn ℂ (fun q : ℂ ↦ q ^ 2) U := differentiableOn_id.pow 2
  have hq2_norm : ∀ q ∈ U, ‖q ^ 2‖ < 1 := fun q hq ↦ norm_sq_lt_one_of_norm_lt_one (hU1 q hq)
  have htprod := TauCeti.differentiableOn_tprod_one_sub_pow_mul hU hq2 hq2_norm hw
  exact ((differentiableOn_const 1).sub hw).mul htprod

/-- Holomorphy of `rhsRatioTwo` on the open unit disk `Metric.ball 0 1`. -/
theorem differentiableOn_rhsRatioTwo :
    DifferentiableOn ℂ rhsRatioTwo (Metric.ball (0 : ℂ) 1) := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have hnorm : ∀ q ∈ Metric.ball (0 : ℂ) 1, ‖q‖ < 1 := fun q hq ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using hq
  have hnum : DifferentiableOn ℂ (fun q ↦ TauCeti.qPochhammerInf q (q ^ 2) ^ 2)
      (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_qPochhammerInf_sq hopen hnorm differentiableOn_id).pow 2
  have hden : DifferentiableOn ℂ
      (fun q ↦ (1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2)
      (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).mul
      ((differentiableOn_qPochhammerInf_sq hopen hnorm (differentiableOn_id.pow 2)).pow 2)
  have hdiv := hnum.div hden fun q hq ↦ by
    have hq1 := hnorm q hq
    have hq2 := norm_sq_lt_one_of_norm_lt_one hq1
    refine mul_ne_zero ?_ (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2))
    exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hq2; exact lt_irrefl 1 hq2
  exact hdiv.congr fun q hq ↦ rhsRatioTwo_eq_qPochhammerInf (hnorm q hq)

/-- Holomorphy of `rhsRatioThree` on the open unit disk `Metric.ball 0 1`. -/
theorem differentiableOn_rhsRatioThree :
    DifferentiableOn ℂ rhsRatioThree (Metric.ball (0 : ℂ) 1) := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have hnorm : ∀ q ∈ Metric.ball (0 : ℂ) 1, ‖q‖ < 1 := fun q hq ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using hq
  have hnum : DifferentiableOn ℂ (fun q ↦ TauCeti.qPochhammerInf q (q ^ 2) ^ 4)
      (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_qPochhammerInf_sq hopen hnorm differentiableOn_id).pow 4
  have hden : DifferentiableOn ℂ
      (fun q ↦ (1 - q) * (1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 4)
      (Metric.ball (0 : ℂ) 1) :=
    (((differentiableOn_const 1).sub differentiableOn_id).mul
      ((differentiableOn_const 1).sub (differentiableOn_id.pow 2))).mul
      ((differentiableOn_qPochhammerInf_sq hopen hnorm (differentiableOn_id.pow 2)).pow 4)
  have hdiv := hnum.div hden fun q hq ↦ by
    have hq1 := hnorm q hq
    have hq2 := norm_sq_lt_one_of_norm_lt_one hq1
    refine mul_ne_zero (mul_ne_zero ?_ ?_)
      (pow_ne_zero 4 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2))
    · exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hq1; exact lt_irrefl 1 hq1
    · exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hq2; exact lt_irrefl 1 hq2
  exact hdiv.congr fun q hq ↦ rhsRatioThree_eq_qPochhammerInf (hnorm q hq)

end HalfOrderQPochhammer

/-! ### Negative-exponent $q$-Pochhammer reversal identities -/

section NegativeExponentReversal

private lemma sq_pow_eq_zpow {K : Type*} [Field K] (q : K) (m : ℕ) :
    (q ^ 2) ^ m = q ^ (2 * (m : ℤ)) := by
  rw [← pow_mul, ← zpow_natCast q (2 * m), Nat.cast_mul]
  rfl

/-- Product reversal identity $(q^{1 - 2n}; q^2)_n = (-1)^n q^{-n^2} (q; q^2)_n$ for any nonzero
element `q` of a field `K`. -/
theorem qPochhammer_one_sub_two_mul {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n =
      (-1 : K) ^ n * q ^ (-(n : ℤ) ^ 2) * TauCeti.qPochhammer q (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : TauCeti.qPochhammer (q ^ (1 - 2 * ((n + 1 : ℕ) : ℤ))) (q ^ 2) (n + 1) =
        (1 - q ^ (1 - 2 * ((n + 1 : ℕ) : ℤ))) *
          TauCeti.qPochhammer (q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n := by
      rw [TauCeti.qPochhammer_succ_left]
      congr 2
      rw [← zpow_natCast q 2, ← zpow_add₀ hq]
      congr 1; push_cast; ring
    have hfac : 1 - q ^ (1 - 2 * ((n + 1 : ℕ) : ℤ)) =
        (-1 : K) * q ^ (-(2 * (n : ℤ) + 1)) * (1 - q * (q ^ 2) ^ n) := by
      have hexp1 : q ^ (1 - 2 * ((n + 1 : ℕ) : ℤ)) = q ^ (-(2 * (n : ℤ) + 1)) := by
        congr 1
      have hexp2 : q * (q ^ 2) ^ n = q ^ (2 * (n : ℤ) + 1) := by
        rw [sq_pow_eq_zpow q n, ← zpow_one_add₀ hq]; congr 1; ring
      rw [hexp1, hexp2, zpow_neg, zpow_add₀ hq, zpow_one]
      field_simp [hq]
      ring
    rw [h1, ih, hfac, TauCeti.qPochhammer_succ, pow_succ (-1 : K) n]
    have hpow : q ^ (-(2 * (n : ℤ) + 1)) * q ^ (-(n : ℤ) ^ 2) =
        q ^ (-((n + 1 : ℕ) : ℤ) ^ 2) := by
      rw [← zpow_add₀ hq]
      congr 1; push_cast; ring
    calc
      (-1 : K) * q ^ (-(2 * (n : ℤ) + 1)) * (1 - q * (q ^ 2) ^ n) *
          ((-1 : K) ^ n * q ^ (-(n : ℤ) ^ 2) * TauCeti.qPochhammer q (q ^ 2) n)
          = (-1 : K) ^ n * (-1 : K) * (q ^ (-(2 * (n : ℤ) + 1)) * q ^ (-(n : ℤ) ^ 2)) *
              (TauCeti.qPochhammer q (q ^ 2) n * (1 - q * (q ^ 2) ^ n)) := by ring
      _ = (-1 : K) ^ n * (-1 : K) * q ^ (-((n + 1 : ℕ) : ℤ) ^ 2) *
            (TauCeti.qPochhammer q (q ^ 2) n * (1 - q * (q ^ 2) ^ n)) := by rw [hpow]

/-- Product reversal identity $(q^{3 - 4(m+1)}; q^2)_{m+1} (q; q^2)_m =
(-1)^{m+1} q^{-(3m^2 + 4m + 1)} (q; q^2)_{2m+1}$ for any nonzero element `q` of a field `K`. -/
theorem qPochhammer_three_sub_four_mul {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (q ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) (q ^ 2) (m + 1) *
        TauCeti.qPochhammer q (q ^ 2) m =
      (-1 : K) ^ (m + 1) * q ^ (-(3 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 1)) *
        TauCeti.qPochhammer q (q ^ 2) (2 * m + 1) := by
  induction m with
  | zero =>
    have hexp : q ^ (3 - 4 * ((0 + 1 : ℕ) : ℤ)) = q⁻¹ := by
      rw [← zpow_neg_one]; congr 1
    simp only [zero_add, TauCeti.qPochhammer_one, TauCeti.qPochhammer_zero, mul_one,
      pow_one, CharP.cast_eq_zero, sq, mul_zero, add_zero, zpow_neg_one, hexp]
    field_simp [hq]
    ring
  | succ m ih =>
    set P := TauCeti.qPochhammer (q ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) (q ^ 2) m
    have hsplit_m :
        TauCeti.qPochhammer (q ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) (q ^ 2) (m + 1) =
          P * (1 - q ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * (q ^ 2) ^ m) :=
      TauCeti.qPochhammer_succ _ _ m
    have hsplit_m1 :
        TauCeti.qPochhammer (q ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ))) (q ^ 2) (m + 1 + 1) =
          (1 - q ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ))) *
            (1 - q ^ (5 - 4 * ((m + 1 + 1 : ℕ) : ℤ))) * P := by
      rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left]
      have ha1 : q ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) * q ^ 2 =
          q ^ (5 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) := by
        rw [← zpow_natCast q 2, ← zpow_add₀ hq]; congr 1
      have ha2 : q ^ (5 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) * q ^ 2 =
          q ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) := by
        rw [← zpow_natCast q 2, ← zpow_add₀ hq]; congr 1
      rw [ha1, ha2]
      dsimp only [P]
      ring
    have he1 : q ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * (q ^ 2) ^ m = q ^ (-(2 * (m : ℤ) + 1)) := by
      rw [sq_pow_eq_zpow q m, ← zpow_add₀ hq]; congr 1; push_cast; ring
    have he3 : q ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) = q ^ (-(4 * (m : ℤ) + 5)) := by
      congr 1
    have he4 : q ^ (5 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) = q ^ (-(4 * (m : ℤ) + 3)) := by
      congr 1
    have hp1 : q * (q ^ 2) ^ m = q ^ (2 * (m : ℤ) + 1) := by
      rw [sq_pow_eq_zpow q m, ← zpow_one_add₀ hq]; congr 1; ring
    have hp2 : q * (q ^ 2) ^ (2 * m + 1) = q ^ (4 * (m : ℤ) + 3) := by
      rw [sq_pow_eq_zpow q (2 * m + 1), ← zpow_one_add₀ hq]; congr 1; push_cast; ring
    have hp3 : q * (q ^ 2) ^ (2 * m + 2) = q ^ (4 * (m : ℤ) + 5) := by
      rw [sq_pow_eq_zpow q (2 * m + 2), ← zpow_one_add₀ hq]; congr 1; push_cast; ring
    have hq_step :
        (1 - q ^ (-(4 * (m : ℤ) + 5))) * (1 - q ^ (-(4 * (m : ℤ) + 3))) *
            (1 - q ^ (2 * (m : ℤ) + 1)) =
          (-1 : K) * q ^ (-(6 * (m : ℤ) + 7)) *
            ((1 - q ^ (-(2 * (m : ℤ) + 1))) *
              ((1 - q ^ (4 * (m : ℤ) + 3)) * (1 - q ^ (4 * (m : ℤ) + 5)))) := by
      set X : K := q ^ (2 * (m : ℤ) + 1)
      have hX : X ≠ 0 := zpow_ne_zero _ hq
      have hq3 : q ^ (4 : ℤ) ≠ 0 := zpow_ne_zero _ hq
      have he45 : q ^ (4 * (m : ℤ) + 5) = q ^ (3 : ℤ) * X ^ 2 := by
        dsimp only [X]; rw [sq, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; ring
      have he43 : q ^ (4 * (m : ℤ) + 3) = q * X ^ 2 := by
        dsimp only [X]; rw [sq, ← zpow_add₀ hq, ← zpow_one_add₀ hq]; congr 1; ring
      have he67 : q ^ (6 * (m : ℤ) + 7) = q ^ (4 : ℤ) * X ^ 3 := by
        dsimp only [X]
        rw [show X ^ 3 = X * X * X by ring]
        dsimp only [X]
        rw [← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq]
        congr 1; ring
      rw [zpow_neg, zpow_neg, zpow_neg, zpow_neg, he45, he43, he67]
      change (1 - (q ^ (3 : ℤ) * X ^ 2)⁻¹) * (1 - (q * X ^ 2)⁻¹) * (1 - X) =
        (-1 : K) * (q ^ (4 : ℤ) * X ^ 3)⁻¹ * ((1 - X⁻¹) * ((1 - q * X ^ 2) *
          (1 - q ^ (3 : ℤ) * X ^ 2)))
      field_simp [hq, hX, hq3]
      ring
    have h2m3 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hsplit_m1, he3, he4, TauCeti.qPochhammer_succ _ _ m, hp1,
      h2m3, TauCeti.qPochhammer_succ _ _ (2 * m + 1 + 1),
      TauCeti.qPochhammer_succ _ _ (2 * m + 1), hp2, hp3]
    rw [hsplit_m, he1] at ih
    have hexp_tot :
        q ^ (-(6 * (m : ℤ) + 7)) * q ^ (-(3 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 1)) =
          q ^ (-(3 * ((m + 1 : ℕ) : ℤ) ^ 2 + 4 * ((m + 1 : ℕ) : ℤ) + 1)) := by
      rw [← zpow_add₀ hq]; congr 1; push_cast; ring
    calc
      (1 - q ^ (-(4 * (m : ℤ) + 5))) * (1 - q ^ (-(4 * (m : ℤ) + 3))) * P *
          (TauCeti.qPochhammer q (q ^ 2) m * (1 - q ^ (2 * (m : ℤ) + 1)))
          = ((1 - q ^ (-(4 * (m : ℤ) + 5))) * (1 - q ^ (-(4 * (m : ℤ) + 3))) *
              (1 - q ^ (2 * (m : ℤ) + 1))) * (P * TauCeti.qPochhammer q (q ^ 2) m) := by ring
      _ = ((-1 : K) * q ^ (-(6 * (m : ℤ) + 7)) *
            ((1 - q ^ (-(2 * (m : ℤ) + 1))) *
              ((1 - q ^ (4 * (m : ℤ) + 3)) * (1 - q ^ (4 * (m : ℤ) + 5))))) *
            (P * TauCeti.qPochhammer q (q ^ 2) m) := by rw [hq_step]
      _ = (-1 : K) * q ^ (-(6 * (m : ℤ) + 7)) *
            ((1 - q ^ (4 * (m : ℤ) + 3)) * (1 - q ^ (4 * (m : ℤ) + 5))) *
            (P * (1 - q ^ (-(2 * (m : ℤ) + 1))) * TauCeti.qPochhammer q (q ^ 2) m) := by ring
      _ = (-1 : K) * q ^ (-(6 * (m : ℤ) + 7)) *
            ((1 - q ^ (4 * (m : ℤ) + 3)) * (1 - q ^ (4 * (m : ℤ) + 5))) *
            ((-1 : K) ^ (m + 1) * q ^ (-(3 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 1)) *
              TauCeti.qPochhammer q (q ^ 2) (2 * m + 1)) := by rw [ih]
      _ = (-1 : K) ^ (m + 1 + 1) *
            (q ^ (-(6 * (m : ℤ) + 7)) * q ^ (-(3 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 1))) *
            (TauCeti.qPochhammer q (q ^ 2) (2 * m + 1) *
              (1 - q ^ (4 * (m : ℤ) + 3)) * (1 - q ^ (4 * (m : ℤ) + 5))) := by
            rw [pow_succ (-1 : K) (m + 1)]; ring
      _ = (-1 : K) ^ (m + 1 + 1) *
            q ^ (-(3 * ((m + 1 : ℕ) : ℤ) ^ 2 + 4 * ((m + 1 : ℕ) : ℤ) + 1)) *
            (TauCeti.qPochhammer q (q ^ 2) (2 * m + 1) *
              (1 - q ^ (4 * (m : ℤ) + 3)) * (1 - q ^ (4 * (m : ℤ) + 5))) := by
            rw [hexp_tot]

end NegativeExponentReversal

/-! ### Wilf--Zeilberger pairs and `EKHAD`-normalization -/

section WZNormalization

/-- A bivariate function pair `(F, G)` on `ℕ × ℕ` is a Wilf--Zeilberger (WZ) pair when it
satisfies the discrete difference equation `F (n + 1) k - F n k = G n (k + 1) - G n k`. -/
@[expose] def IsWZPair (F G : ℕ → ℕ → ℂ) : Prop :=
  ∀ n k : ℕ, F (n + 1) k - F n k = G n (k + 1) - G n k

/-- Definitional characterization of `IsWZPair`. -/
theorem isWZPair_iff (F G : ℕ → ℕ → ℂ) :
    IsWZPair F G ↔ ∀ n k : ℕ, F (n + 1) k - F n k = G n (k + 1) - G n k := by
  rfl

/-- Companion diagonal sum `H(n, k) = F(n + 1, n + k) + G(n, n + k)` associated with a WZ pair
`(F, G)`. -/
def wzCompanionH (F G : ℕ → ℕ → ℂ) (n k : ℕ) : ℂ :=
  F (n + 1) (n + k) + G n (n + k)

/-- Definitional expansion of `wzCompanionH`. -/
theorem wzCompanionH_def (F G : ℕ → ℕ → ℂ) (n k : ℕ) :
    wzCompanionH F G n k = F (n + 1) (n + k) + G n (n + k) := by
  rfl

/-- `EKHAD`-normalization operator on the `F`-component:
$\overline{\mathscr{F}}(n, k) = (-1)^n \left(\prod_{i=1}^{n-1} \frac{p_1(i)}{p_2(i)}\right)
\mathscr{F}(n, k)$. -/
noncomputable def ekhadNormalizeF (p₁ p₂ : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (n k : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (∏ i ∈ Finset.Ico 1 n, p₁ i / p₂ i) * F n k

/-- Definitional expansion of `ekhadNormalizeF`. -/
theorem ekhadNormalizeF_def (p₁ p₂ : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (n k : ℕ) :
    ekhadNormalizeF p₁ p₂ F n k =
      (-1 : ℂ) ^ n * (∏ i ∈ Finset.Ico 1 n, p₁ i / p₂ i) * F n k := by
  rfl

/-- `EKHAD`-normalization operator on the companion `G`-component:
$\overline{\mathscr{G}}(n, k) = (-1)^{n+1} \left(\prod_{i=1}^{n-1} \frac{p_1(i)}{p_2(i)}\right)
\frac{\mathscr{G}(n, k)}{p_2(n)}$. -/
noncomputable def ekhadNormalizeG (p₁ p₂ : ℕ → ℂ) (G : ℕ → ℕ → ℂ) (n k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) * (∏ i ∈ Finset.Ico 1 n, p₁ i / p₂ i) * (G n k / p₂ n)

/-- Definitional expansion of `ekhadNormalizeG`. -/
theorem ekhadNormalizeG_def (p₁ p₂ : ℕ → ℂ) (G : ℕ → ℕ → ℂ) (n k : ℕ) :
    ekhadNormalizeG p₁ p₂ G n k =
      (-1 : ℂ) ^ (n + 1) * (∏ i ∈ Finset.Ico 1 n, p₁ i / p₂ i) * (G n k / p₂ n) := by
  rfl

/-- General `EKHAD`-normalization theorem (Section 2.2): if `(F, G)` satisfies the first-order
Zeilberger recurrence `p₁ n * F (n + 1) k + p₂ n * F n k = G n (k + 1) - G n k` with
`p₂ n ≠ 0` for `1 ≤ n`, then `(ekhadNormalizeF p₁ p₂ F, ekhadNormalizeG p₁ p₂ G)` satisfies the
exact WZ difference equation for all `1 ≤ n` and `k : ℕ`. -/
theorem isWZPair_ekhadNormalize {p₁ p₂ : ℕ → ℂ} {F G : ℕ → ℕ → ℂ}
    (hrec : ∀ n k : ℕ, p₁ n * F (n + 1) k + p₂ n * F n k = G n (k + 1) - G n k)
    (hp₂ : ∀ n : ℕ, 1 ≤ n → p₂ n ≠ 0) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF p₁ p₂ F (n + 1) k - ekhadNormalizeF p₁ p₂ F n k =
      ekhadNormalizeG p₁ p₂ G n (k + 1) - ekhadNormalizeG p₁ p₂ G n k := by
  have hprod : (∏ i ∈ Finset.Ico 1 (n + 1), p₁ i / p₂ i) =
      (∏ i ∈ Finset.Ico 1 n, p₁ i / p₂ i) * (p₁ n / p₂ n) :=
    Finset.prod_Ico_succ_top hn (fun i ↦ p₁ i / p₂ i)
  have hpn : p₂ n ≠ 0 := hp₂ n hn
  simp only [ekhadNormalizeF_def, ekhadNormalizeG_def, hprod, pow_succ (-1 : ℂ) n]
  set P := ∏ i ∈ Finset.Ico 1 n, p₁ i / p₂ i
  have hcore :
      (-1 : ℂ) ^ n * -1 * (P * (p₁ n / p₂ n)) * F (n + 1) k - (-1 : ℂ) ^ n * P * F n k =
        (-1 : ℂ) ^ n * -1 * P * ((p₁ n * F (n + 1) k + p₂ n * F n k) / p₂ n) := by
    field_simp [hpn]
    ring
  rw [hcore, hrec n k]
  ring

/-- Exact finite triangular telescoping identity for any WZ pair `(F, G)`:
$\sum_{n=0}^{N-1} H(n, 0) - \sum_{n=0}^{N-1} G(n, 0) = \sum_{k=0}^{N-1} F(N, k)$. -/
theorem sum_wzCompanionH_sub_sum_G {F G : ℕ → ℕ → ℂ} (hWZ : IsWZPair F G) (N : ℕ) :
    (∑ n ∈ Finset.range N, wzCompanionH F G n 0) - (∑ n ∈ Finset.range N, G n 0) =
      ∑ k ∈ Finset.range N, F N k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit : ∑ k ∈ Finset.range N, F (N + 1) k =
        (∑ k ∈ Finset.range N, F N k) + (∑ k ∈ Finset.range N, (G N (k + 1) - G N k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h := hWZ N k
      linear_combination h
    have htel : ∑ k ∈ Finset.range N, (G N (k + 1) - G N k) = G N N - G N 0 :=
      Finset.sum_range_sub (fun k ↦ G N k) N
    rw [hsplit, htel]
    simp only [wzCompanionH_def, add_zero] at ih ⊢
    linear_combination ih

/-- Infinite-series diagonal identity for a WZ pair `(F, G)`: if `∑' n, G n 0` converges to `L`,
`Summable (fun n ↦ wzCompanionH F G n 0)`, and the boundary row sums
`∑ k ∈ Finset.range N, F N k` tend to `0` as `N → ∞`, then `∑' n, wzCompanionH F G n 0` also
converges to `L`. -/
theorem hasSum_wzCompanionH_of_hasSum_G {F G : ℕ → ℕ → ℂ} (hWZ : IsWZPair F G) {L : ℂ}
    (hG : HasSum (fun n ↦ G n 0) L)
    (hH_sum : Summable (fun n ↦ wzCompanionH F G n 0))
    (hF : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, F N k) atTop (nhds 0)) :
    HasSum (fun n ↦ wzCompanionH F G n 0) L := by
  rw [hH_sum.hasSum_iff_tendsto_nat]
  have hlim : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, G n 0) + (∑ k ∈ Finset.range N, F N k))
      atTop (nhds (L + 0)) := hG.tendsto_sum_nat.add hF
  rw [add_zero] at hlim
  refine hlim.congr fun N ↦ ?_
  have hsub := sum_wzCompanionH_sub_sum_G hWZ N
  linear_combination -hsub

/-- Au's WZ seeds identity (Section 2.4, `\eqref{displayWZseeds}`): for any WZ pair `(F, G)`,
if the improper series `∑_{k=0}^∞ F(0, k)` converges to `S₀`, `∑_{n=0}^∞ G(n, 0)` converges to
`SG`, `lim_{k→∞} G(n, k) = g(n)` for every `n : ℕ`, and `∑_{n=0}^∞ g(n)` converges to `Sg`, then
for every `n : ℕ` the improper series `∑_{k=0}^∞ F(n, k)` converges to a finite value `SF n`,
`lim_{n→∞} SF n` exists and equals `S₀ + Sg - SG`, and `S₀ + Sg = SG + (S₀ + Sg - SG)`. -/
theorem wz_seeds_identity {F G : ℕ → ℕ → ℂ} (hWZ : IsWZPair F G) {S₀ SG Sg : ℂ} {g : ℕ → ℂ}
    (hF0 : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, F 0 k) atTop (nhds S₀))
    (hG0 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, G n 0) atTop (nhds SG))
    (hg_lim : ∀ n : ℕ, Tendsto (fun K ↦ G n K) atTop (nhds (g n)))
    (hg_sum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, g n) atTop (nhds Sg)) :
    ∃ SF : ℕ → ℂ,
      (∀ n : ℕ, Tendsto (fun K ↦ ∑ k ∈ Finset.range K, F n k) atTop (nhds (SF n))) ∧
      ∃ L : ℂ, Tendsto SF atTop (nhds L) ∧ S₀ + Sg = SG + L := by
  let SF : ℕ → ℂ := fun n ↦
    S₀ + (∑ i ∈ Finset.range n, g i) - (∑ i ∈ Finset.range n, G i 0)
  have hSF : ∀ n : ℕ, Tendsto (fun K ↦ ∑ k ∈ Finset.range K, F n k) atTop (nhds (SF n)) := by
    intro n
    induction n with
    | zero => simpa [SF] using hF0
    | succ n ih =>
      have hstep : ∀ K : ℕ,
          ∑ k ∈ Finset.range K, F (n + 1) k =
            (∑ k ∈ Finset.range K, F n k) + (G n K - G n 0) := by
        intro K
        have hcongr : ∑ k ∈ Finset.range K, F (n + 1) k =
            ∑ k ∈ Finset.range K, (F n k + (G n (k + 1) - G n k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          linear_combination hWZ n k
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_range_sub (fun k ↦ G n k) K]
      have hlim := ih.add ((hg_lim n).sub_const (G n 0))
      have hval : SF n + (g n - G n 0) = SF (n + 1) := by
        simp only [SF, Finset.sum_range_succ]; ring
      rw [hval] at hlim
      exact hlim.congr fun K ↦ (hstep K).symm
  refine ⟨SF, hSF, S₀ + Sg - SG, ?_, by ring⟩
  exact ((tendsto_const_nhds.add hg_sum).sub hG0)

end WZNormalization

/-! ### Carlson right-half-plane specialization and analytic continuation -/

section CarlsonAndAnalyticContinuation

/-- Right-half-plane Carlson specialization theorem for analytic WZ pairs (general form):
if `F(n, k)` and `G(n, k)` satisfy the WZ difference equation on `{k : ℂ | 0 ≤ k.re}`,
`F(0, k) = 0`, `F(N, k) → 0` as `N → ∞`, and `k ↦ G(n, k)` is holomorphic on `{0 < k.re}` and
continuous on `{0 ≤ k.re}` with a uniform summable bound `‖G(n, k)‖ ≤ M n`, then
`HasSum (fun n ↦ G n 0) (∑' n, G n (1 / 2))`. -/
theorem hasSum_G_zero_eq_tsum_one_half_of_wz {F G : ℕ → ℂ → ℂ}
    (hWZ : ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → F (n + 1) k - F n k = G n (k + 1) - G n k)
    (hF0 : ∀ {k : ℂ}, 0 ≤ k.re → F 0 k = 0)
    (hFinf : ∀ {k : ℂ}, 0 ≤ k.re → Tendsto (fun N : ℕ ↦ F N k) atTop (nhds 0))
    {M : ℕ → ℝ} (hM : Summable M)
    (hG_bound : ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖G n k‖ ≤ M n)
    (hG_diff : ∀ n : ℕ, DifferentiableOn ℂ (G n) {k : ℂ | 0 < k.re})
    (hG_cont : ∀ n : ℕ, ContinuousOn (G n) {k : ℂ | 0 ≤ k.re}) :
    HasSum (fun n : ℕ ↦ G n 0) (∑' n : ℕ, G n (1 / 2)) := by
  let S : ℂ → ℂ := fun k ↦ ∑' n : ℕ, G n k
  have hS_shift : ∀ {k : ℂ}, 0 ≤ k.re → S (k + 1) = S k := by
    intro k hk
    have hsum_k : Summable (fun n : ℕ ↦ G n k) :=
      Summable.of_norm_bounded hM fun n ↦ hG_bound n hk
    have hk1 : 0 ≤ (k + 1).re := by simp; linarith
    have hsum_k1 : Summable (fun n : ℕ ↦ G n (k + 1)) :=
      Summable.of_norm_bounded hM fun n ↦ hG_bound n hk1
    have hdiff_sum : HasSum (fun n : ℕ ↦ G n (k + 1) - G n k) (S (k + 1) - S k) :=
      hsum_k1.hasSum.sub hsum_k.hasSum
    have htel : HasSum (fun n : ℕ ↦ F (n + 1) k - F n k) (0 - F 0 k) :=
      hasSum_iff_tendsto_nat_of_summable_norm
        ((hsum_k1.sub hsum_k).norm.congr fun n ↦ by rw [hWZ n hk]) |>.mpr <| by
          refine (hFinf hk).sub_const (F 0 k) |>.congr fun N ↦ ?_
          exact (Finset.sum_range_sub (fun n ↦ F n k) N).symm
    have htel' : HasSum (fun n : ℕ ↦ G n (k + 1) - G n k) 0 := by
      rw [hF0 hk, sub_zero] at htel
      exact htel.congr_fun fun n ↦ (hWZ n hk).symm
    exact sub_eq_zero.mp (hdiff_sum.unique htel')
  have hS_nat : ∀ n : ℕ, S (n : ℂ) = S 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, hS_shift (by simp), ih]
  have hfin_cont :
      ∀ s : Finset ℕ, ContinuousOn (fun k : ℂ ↦ ∑ n ∈ s, G n k) {k : ℂ | 0 ≤ k.re} := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      have hsum_ins : (fun k : ℂ ↦ ∑ n ∈ insert a s, G n k) = fun k ↦ G a k + ∑ n ∈ s, G n k :=
        funext fun k ↦ Finset.sum_insert ha
      rw [hsum_ins]
      exact (hG_cont a).add ih
  have hS_cont : ContinuousOn S {k : ℂ | 0 ≤ k.re} :=
    (tendstoUniformlyOn_tsum hM fun n k hk ↦ hG_bound n hk).continuousOn
      (Eventually.of_forall hfin_cont).frequently
  have hS_diff : DifferentiableOn ℂ S {k : ℂ | 0 < k.re} :=
    Complex.differentiableOn_tsum_of_summable_norm hM hG_diff
      (isOpen_lt continuous_const Complex.continuous_re)
      fun n k hk ↦ hG_bound n (le_of_lt hk)
  have hS_poly : ∃ (C : ℝ) (deg : ℕ), ∀ k : ℂ, 0 ≤ k.re → ‖S k‖ ≤ C * (1 + ‖k‖) ^ deg := by
    refine ⟨∑' n : ℕ, M n, 0, fun k hk ↦ ?_⟩
    simp only [pow_zero, mul_one]
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖G n k‖) :=
      hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hG_bound n hk
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum (fun n ↦ hG_bound n hk) hM)
  have hconst_poly :
      ∃ (C : ℝ) (deg : ℕ), ∀ _k : ℂ, 0 ≤ _k.re → ‖S 0‖ ≤ C * (1 + ‖_k‖) ^ deg :=
    ⟨‖S 0‖, 0, fun _ _ ↦ by simp⟩
  have hEq : Set.EqOn S (fun _ ↦ S 0) {k : ℂ | 0 ≤ k.re} :=
    Complex.eqOn_of_polyGrowth_halfPlane_of_eq_shift (x₀ := 0) (N₀ := 0)
      hS_cont hS_diff hS_poly continuousOn_const (differentiableOn_const (S 0)) hconst_poly
      fun n _ ↦ by simpa using hS_nat n
  have hhalf_eq : S (1 / 2) = S 0 := hEq (show 0 ≤ ((1 / 2 : ℂ)).re by norm_num)
  have hsum0 : Summable (fun n : ℕ ↦ G n 0) :=
    Summable.of_norm_bounded hM fun n ↦ hG_bound n (by simp)
  dsimp only [S] at hhalf_eq
  rw [hhalf_eq]
  exact hsum0.hasSum

/-- Right-half-plane Carlson specialization theorem for analytic WZ pairs when `G(n + 1, 1 / 2) = 0`
for all `n : ℕ`, yielding `HasSum (fun n ↦ G n 0) (G 0 (1 / 2))`. -/
theorem hasSum_G_zero_eq_G_zero_one_half_of_wz {F G : ℕ → ℂ → ℂ}
    (hWZ : ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → F (n + 1) k - F n k = G n (k + 1) - G n k)
    (hF0 : ∀ {k : ℂ}, 0 ≤ k.re → F 0 k = 0)
    (hFinf : ∀ {k : ℂ}, 0 ≤ k.re → Tendsto (fun N : ℕ ↦ F N k) atTop (nhds 0))
    {M : ℕ → ℝ} (hM : Summable M)
    (hG_bound : ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖G n k‖ ≤ M n)
    (hG_diff : ∀ n : ℕ, DifferentiableOn ℂ (G n) {k : ℂ | 0 < k.re})
    (hG_cont : ∀ n : ℕ, ContinuousOn (G n) {k : ℂ | 0 ≤ k.re})
    (hG_half : ∀ n : ℕ, G (n + 1) (1 / 2) = 0) :
    HasSum (fun n : ℕ ↦ G n 0) (G 0 (1 / 2)) := by
  have h := hasSum_G_zero_eq_tsum_one_half_of_wz hWZ hF0 hFinf hM hG_bound hG_diff hG_cont
  have hval : (∑' n : ℕ, G n (1 / 2)) = G 0 (1 / 2) := by
    rw [tsum_eq_single 0]
    intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ n => exact hG_half n
  rwa [hval] at h

/-- Two-term right-half-plane Carlson specialization when `G(n + 2, 1 / 2) = 0` for all `n : ℕ`,
yielding `HasSum (fun n ↦ G n 0) (G 0 (1 / 2) + G 1 (1 / 2))`. -/
theorem hasSum_G_zero_eq_G_zero_add_one_one_half_of_wz {F G : ℕ → ℂ → ℂ}
    (hWZ : ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → F (n + 1) k - F n k = G n (k + 1) - G n k)
    (hF0 : ∀ {k : ℂ}, 0 ≤ k.re → F 0 k = 0)
    (hFinf : ∀ {k : ℂ}, 0 ≤ k.re → Tendsto (fun N : ℕ ↦ F N k) atTop (nhds 0))
    {M : ℕ → ℝ} (hM : Summable M)
    (hG_bound : ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖G n k‖ ≤ M n)
    (hG_diff : ∀ n : ℕ, DifferentiableOn ℂ (G n) {k : ℂ | 0 < k.re})
    (hG_cont : ∀ n : ℕ, ContinuousOn (G n) {k : ℂ | 0 ≤ k.re})
    (hG_half : ∀ n : ℕ, G (n + 2) (1 / 2) = 0) :
    HasSum (fun n : ℕ ↦ G n 0) (G 0 (1 / 2) + G 1 (1 / 2)) := by
  have h := hasSum_G_zero_eq_tsum_one_half_of_wz hWZ hF0 hFinf hM hG_bound hG_diff hG_cont
  have hsum : Summable (fun n : ℕ ↦ G n (1 / 2)) :=
    Summable.of_norm_bounded hM fun n ↦ hG_bound n (by norm_num)
  have hval : (∑' n : ℕ, G n (1 / 2)) = G 0 (1 / 2) + G 1 (1 / 2) := by
    rw [← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    have htail : (∑' n : ℕ, G (n + 2) (1 / 2)) = 0 := by simp only [hG_half, tsum_zero]
    rw [htail, add_zero]
  rwa [hval] at h

private lemma sub_half_norm_lt_half_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ}
    (hz : z ∈ Metric.ball ((1 / 2 : ℂ) * u) (1 / 2)) :
    0 < ‖z‖ ∧ ‖z‖ < 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hhalf : ‖(1 / 2 : ℂ) * u‖ = 1 / 2 := by
    rw [norm_mul, hu, mul_one]; norm_num
  constructor
  · have htri := norm_le_norm_add_norm_sub' ((1 / 2 : ℂ) * u) z
    rw [hhalf, norm_sub_rev] at htri
    linarith
  · have htri := norm_le_norm_sub_add z ((1 / 2 : ℂ) * u)
    rw [hhalf] at htri
    linarith

private lemma mid_mem_ball_of_ne_neg {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ -v) :
    (1 / 4 : ℂ) * (u + v) ∈ Metric.ball ((1 / 2 : ℂ) * u) (1 / 2) := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : (1 / 4 : ℂ) * (u + v) - (1 / 2 : ℂ) * u = (1 / 4 : ℂ) * (v - u) := by ring
  rw [hdiff, norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
  have hlt2 : ‖v - u‖ < 2 := by
    have htri := norm_add_le v (-u)
    rw [norm_neg, hu, hv] at htri
    rw [sub_eq_add_neg]
    refine lt_of_le_of_ne (by linarith) fun heq ↦ huv ?_
    have hsq : ‖v + -u‖ ^ 2 = (‖v‖ + ‖-u‖) ^ 2 := by rw [heq, norm_neg, hu, hv]; norm_num
    have hre : inner ℝ v (-u) = 1 := by
      have h1 := norm_add_sq_real v (-u)
      rw [norm_neg, hu, hv] at h1 hsq
      linarith
    have hmul : ‖v - (-u)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_neg, hu, hv, hre]
      norm_num
    have hzero : v - (-u) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hmul)
    linear_combination hzero
  linarith

private lemma eqOn_unit_ball_of_eqOn_open {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1})
    (hg : DifferentiableOn ℂ g {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1})
    {u : ℂ} (hu : ‖u‖ = 1) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball ((1 / 2 : ℂ) * u) (1 / 2))
    (heq : ∀ᶠ z in 𝓝 z₀, f z = g z) :
    Set.EqOn f g (Metric.ball ((1 / 2 : ℂ) * u) (1 / 2)) := by
  let B := Metric.ball ((1 / 2 : ℂ) * u) (1 / 2)
  have hsub : B ⊆ {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} :=
    fun z hz ↦ sub_half_norm_lt_half_of_norm_eq_one hu hz
  have hf_an : AnalyticOnNhd ℂ f B := (hf.mono hsub).analyticOnNhd Metric.isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g B := (hg.mono hsub).analyticOnNhd Metric.isOpen_ball
  have hev : ∀ᶠ z in 𝓝[≠] z₀, f z = g z := nhdsWithin_le_nhds heq
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = g z := hev.frequently
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
    (convex_ball _ _).isPreconnected hz₀ hfreq

/-- Analytic continuation across the punctured open unit disk `{q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}`
from agreement on the real open interval `(0, 1)`. -/
theorem eqOn_puncturedUnitDisk_of_eqOn_Ioo {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1})
    (hg : DifferentiableOn ℂ g {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1})
    (heq : ∀ q : ℝ, 0 < q → q < 1 → f (q : ℂ) = g (q : ℂ)) :
    ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 → f q = g q := by
  have h1 : (‖(1 : ℂ)‖) = 1 := norm_one
  have hz1 : (1 / 2 : ℂ) ∈ Metric.ball ((1 / 2 : ℂ) * 1) (1 / 2) := by
    rw [mul_one]; exact Metric.mem_ball_self (by norm_num)
  have hfreq1 : ∀ᶠ z in 𝓝 (1 / 2 : ℂ), f z = g z := by
    have hB1 : Metric.ball ((1 / 2 : ℂ) * 1) (1 / 2) ⊆ {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} :=
      fun z hz ↦ sub_half_norm_lt_half_of_norm_eq_one h1 hz
    have hf_an : AnalyticOnNhd ℂ f (Metric.ball ((1 / 2 : ℂ) * 1) (1 / 2)) :=
      (hf.mono hB1).analyticOnNhd Metric.isOpen_ball
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball ((1 / 2 : ℂ) * 1) (1 / 2)) :=
      (hg.mono hB1).analyticOnNhd Metric.isOpen_ball
    have hmap : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (1 / 2 : ℝ)) (𝓝[≠] (1 / 2 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact fun h ↦ ht (Complex.ofReal_injective (by simpa using h))
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (1 / 2 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    have hfreq_real : ∃ᶠ t : ℝ in 𝓝[≠] (1 / 2 : ℝ), f (t : ℂ) = g (t : ℂ) :=
      (hev.mono fun t ht ↦ heq t ht.1 ht.2).frequently
    have hfreqC : ∃ᶠ z in 𝓝[≠] (1 / 2 : ℂ), f z = g z :=
      fun hevC ↦ hfreq_real (hmap hevC)
    have hEq1 := hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
      (convex_ball _ _).isPreconnected hz1 hfreqC
    exact Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz1) hEq1
  have hEqB1 : Set.EqOn f g (Metric.ball ((1 / 2 : ℂ) * 1) (1 / 2)) :=
    eqOn_unit_ball_of_eqOn_open hf hg h1 hz1 hfreq1
  have htransfer : ∀ {u v : ℂ}, ‖u‖ = 1 → ‖v‖ = 1 → v ≠ -u →
      Set.EqOn f g (Metric.ball ((1 / 2 : ℂ) * u) (1 / 2)) →
      Set.EqOn f g (Metric.ball ((1 / 2 : ℂ) * v) (1 / 2)) := by
    intro u v hu hv hvu hEqu
    have hm_u : (1 / 4 : ℂ) * (u + v) ∈ Metric.ball ((1 / 2 : ℂ) * u) (1 / 2) :=
      mid_mem_ball_of_ne_neg hu hv fun huv ↦ hvu (by linear_combination huv)
    have hm_v : (1 / 4 : ℂ) * (v + u) ∈ Metric.ball ((1 / 2 : ℂ) * v) (1 / 2) :=
      mid_mem_ball_of_ne_neg hv hu hvu
    rw [add_comm v u] at hm_v
    have hev_m : ∀ᶠ z in 𝓝 ((1 / 4 : ℂ) * (u + v)), f z = g z :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hm_u) hEqu
    exact eqOn_unit_ball_of_eqOn_open hf hg hv hm_v hev_m
  intro q hq0 hq1
  let u : ℂ := q / (‖q‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q), div_self hq0.ne']
  have hq_mem : q ∈ Metric.ball ((1 / 2 : ℂ) * u) (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hq_eq : q = (‖q‖ : ℂ) * u := by
      dsimp only [u]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hq0.ne')]
    have hdiff : q - (1 / 2 : ℂ) * u = (((‖q‖ - 1 / 2 : ℝ) : ℂ)) * u := by
      conv_lhs => rw [hq_eq]
      rw [Complex.ofReal_sub]; push_cast; ring
    rw [hdiff, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  by_cases hu_neg1 : u = -1
  · have hI : ‖Complex.I‖ = 1 := Complex.norm_I
    have hEqI := htransfer h1 hI (by intro h; have := congrArg Complex.im h; simp at this) hEqB1
    have hEqNeg1 := htransfer hI hu
      (by rw [hu_neg1]; intro h; have := congrArg Complex.re h; simp at this) hEqI
    exact hEqNeg1 hq_mem
  · exact htransfer h1 hu hu_neg1 hEqB1 hq_mem

end CarlsonAndAnalyticContinuation

end Papers.arxiv_2509_05897
