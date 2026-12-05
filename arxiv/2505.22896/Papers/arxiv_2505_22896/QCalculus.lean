module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.QExponential
public import PaperLib.Analysis.QCalculus.QRolle
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2505_22896.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# $q$-Calculus, Jackson Integration by $q$-Differentiation, and Cohen Eigenfunctions

Formalizes Sections 7.1, 7.2, and 8 of R. D. George and C. Vignat, "Exploring Integration by
Differentiation" (`arXiv:2505.22896`, `paper2.tex:781-840` and
`892-913`):

1. **Noncommutative $q$-binomial theorem and $q \to 1$ limits** (`paper2.tex:784`):
   `noncomm_add_pow`, `noncomm_add_pow_one` for operators satisfying `A * B = q • (B * A)`,
   together with `tendsto_qInt_div_nhdsLT_one` and `tendsto_qFactorial_prod_nhdsLT_one`.
2. **Jackson $q$-derivative and little $q$-exponential** (`paper2.tex:786-806`, `L792` erratum):
   `qDeriv_eq_paper`, `qDeriv_littleQExp_mul` (including `a = 0` or `x = 0`),
   `qDeriv_littleQExp_mul_factorization`, `not_littleQExp_eq_tprod_succ` refuting the `n ≥ 1`
   Euler product at `L792`, and the repaired `n ≥ 0` products `littleQExp_eq_tprod` and
   `littleQExp_eq_mul_tprod_succ`.
3. **Jackson's integral and integration by $q$-differentiation** (`paper2.tex:807-840`,
   `L826-827` erratum, `\eqref{q-integration}`): `qDeriv_jacksonIntegral_eq`,
   `jacksonIntegral_one_eq`, `jacksonIntegral_const_one`, `not_jacksonIntegral_one_eq_scaling`,
   `qPseudoDiffOp` (`qPseudoDiffOp_def`, `qPseudoDiffOp_apply`), `hasSum_littleQExp_sub_div`,
   `jacksonIntegral_pow`, `jacksonIntegralInterval_pow`,
   `tendsto_iterated_qDeriv_littleQExp_sub_div`, `tendsto_iterated_qDeriv_littleQExp_sub_one_div`,
   `jacksonIntegralInterval_tsum`, and `jacksonIntegralInterval_eq_tendsto_qDeriv_series`.
4. **Section 8 Cohen eigenfunctions** (`paper2.tex:898-911`, `L910` erratum):
   `cohenKernel₁` (`cohenKernel₁_def`, `cohenKernel₁_zero_left`, `norm_cohenKernel₁`),
   `cohenOp₁` (`cohenOp₁_def`, `cohenOp₁_cohenKernel₁`, `iterated_cohenOp₁_cohenKernel₁`,
   `cohenOp₁_integral_pow`), `cohenKernel₂` (`cohenKernel₂_def`, `cohenKernel₂_zero_left`,
   `norm_cohenKernel₂`), `cohenOp₂Paper` (`cohenOp₂Paper_cohenKernel₂`,
   `not_cohenOp₂Paper_eigenfunction`), and the repaired quadratic operator `cohenOp₂`
   (`cohenOp₂_def`, `cohenOp₂_cohenKernel₂`, `iterated_cohenOp₂_cohenKernel₂`,
   `cohenOp₂_integral_pow`).

## Source correspondence

* `paper2.tex` Section 7.1 (`L782-806`), Section 7.2 (`L807-840`), `\eqref{q-integration}`
  (`L837`), and Section 8 (`L892-913`).
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators Nat

/-! ### Section 7.1: Noncommutative `q`-binomial theorem and `q → 1` limits -/

section NoncommQBinomial

private lemma mul_pow_eq_qpow_smul {K R : Type*} [CommRing K] [Ring R] [Algebra K R]
    {q : K} {A B : R} (hAB : A * B = q • (B * A)) (k : ℕ) :
    A * B ^ k = q ^ k • (B ^ k * A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      A * B ^ (k + 1) = (A * B) * B ^ k := by rw [pow_succ', mul_assoc]
      _ = q • (B * (A * B ^ k)) := by rw [hAB, smul_mul_assoc, mul_assoc]
      _ = q • (B * (q ^ k • (B ^ k * A))) := by rw [ih]
      _ = q ^ (k + 1) • (B ^ (k + 1) * A) := by
        rw [mul_smul_comm, smul_smul, ← pow_succ' q k, ← mul_assoc, ← pow_succ' B k]

/-- Noncommutative `q`-binomial theorem (`paper2.tex:784`): if `A * B = q • (B * A)`, then
`(A + B)^n = ∑_{k=0}^n \binom{n}{k}_q • (B^k A^{n-k})`. -/
theorem noncomm_add_pow {K R : Type*} [CommRing K] [Ring R] [Algebra K R]
    (q : K) (A B : R) (hAB : A * B = q • (B * A)) (n : ℕ) :
    (A + B) ^ n =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k • (B ^ k * A ^ (n - k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hA :
        (∑ k ∈ Finset.range (n + 1), A * (QAnalogue.qBinom q n k • (B ^ k * A ^ (n - k)))) =
        (∑ j ∈ Finset.range n,
            (q ^ (j + 1) * QAnalogue.qBinom q n (j + 1)) • (B ^ (j + 1) * A ^ (n - j))) +
          A ^ (n + 1) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, QAnalogue.qBinom_zero_right, one_smul]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j < n := Finset.mem_range.mp hj
        have hsub : n - (j + 1) + 1 = n - j := by omega
        rw [mul_smul_comm, ← mul_assoc, mul_pow_eq_qpow_smul hAB (j + 1), smul_mul_assoc,
          smul_smul, mul_comm (QAnalogue.qBinom q n (j + 1)), mul_assoc (B ^ (j + 1)),
          ← pow_succ' A (n - (j + 1)), hsub]
      · exact (pow_succ' A n).symm
    have hB :
        (∑ k ∈ Finset.range (n + 1), B * (QAnalogue.qBinom q n k • (B ^ k * A ^ (n - k)))) =
        (∑ j ∈ Finset.range n, QAnalogue.qBinom q n j • (B ^ (j + 1) * A ^ (n - j))) +
          B ^ (n + 1) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, QAnalogue.qBinom_self, one_smul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul_comm, ← mul_assoc, ← pow_succ' B j]
      · exact (pow_succ' B n).symm
    rw [hA, hB, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, pow_zero, mul_one, QAnalogue.qBinom_self, one_smul,
      QAnalogue.qBinom_zero_right, one_mul, Nat.sub_zero]
    rw [add_assoc _ (A ^ (n + 1)), add_left_comm (A ^ (n + 1)), ← add_assoc, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hsub : n + 1 - (j + 1) = n - j := by omega
    rw [hsub, ← add_smul, ← QAnalogue.qBinom_succ_succ]

/-- Classical `q = 1` specialization of `noncomm_add_pow` when `A` and `B` commute. -/
theorem noncomm_add_pow_one {K R : Type*} [CommRing K] [Ring R] [Algebra K R]
    (A B : R) (hAB : A * B = B * A) (n : ℕ) :
    (A + B) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : K) • (B ^ k * A ^ (n - k)) := by
  simpa only [QAnalogue.qBinom_one_left] using noncomm_add_pow (1 : K) A B (by simpa using hAB) n

/-- Classical `q → 1⁻` limit of `[j]_q = (1 - q^j) / (1 - q)` (`paper2.tex:784`), connecting
`QCalculus.qInt_eq_one_sub_pow_div` and `QCalculus.tendsto_qInt_nhdsLT_one`. -/
theorem tendsto_qInt_div_nhdsLT_one (j : ℕ) :
    Tendsto (fun q : ℝ ↦ (1 - (q : ℂ) ^ j) / (1 - (q : ℂ))) (𝓝[<] 1) (𝓝 (j : ℂ)) := by
  refine (QCalculus.tendsto_qInt_nhdsLT_one j).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact QCalculus.qInt_eq_one_sub_pow_div (Complex.ofReal_ne_one.mpr hq.ne) j

/-- Classical `q → 1⁻` limit of `[j]!_q = ∏_{k=1}^j (1 - q^k) / (1 - q)` (`paper2.tex:784`),
connecting `QAnalogue.qFactorial` and `QCalculus.tendsto_qFactorial_nhdsLT_one`. -/
theorem tendsto_qFactorial_prod_nhdsLT_one (j : ℕ) :
    Tendsto (fun q : ℝ ↦ ∏ k ∈ Finset.Icc 1 j, (1 - (q : ℂ) ^ k) / (1 - (q : ℂ)))
      (𝓝[<] 1) (𝓝 (j ! : ℂ)) := by
  refine (QCalculus.tendsto_qFactorial_nhdsLT_one j).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [QAnalogue.qFactorial_eq_prod_Icc]
  exact Finset.prod_congr rfl fun k _ ↦
    QCalculus.qInt_eq_one_sub_pow_div (Complex.ofReal_ne_one.mpr hq.ne) k

end NoncommQBinomial

/-! ### Section 7.1: `q`-derivative, little `q`-exponential, and `L792` erratum -/

section QDerivAndLittleQExp

/-- Away from `x = 0`, `QCalculus.qDeriv` equals the paper's `L788` quotient
`(f (q * x) - f x) / ((q - 1) * x)`. -/
theorem qDeriv_eq_paper {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    QCalculus.qDeriv q f x = (f (q * x) - f x) / ((q - 1) * x) := by
  rw [QCalculus.qDeriv_of_ne_zero hx]
  by_cases hq : q = 1
  · subst hq; simp
  · field_simp [sub_ne_zero.mpr hq, sub_ne_zero.mpr (Ne.symm hq)]; ring

/-- Repaired Euler product for `e_q(x)` (`paper2.tex:792` repair): the product starts at
`n = 0`, not `n = 1`. -/
theorem littleQExp_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖(1 - q) * x‖ < 1) :
    QCalculus.littleQExp q x = ∏' n : ℕ, (1 - x * (1 - q) * q ^ n)⁻¹ := by
  rw [← QCalculus.tprod_littleQExp hq hx]
  exact tprod_congr fun n ↦ by ring_nf

/-- Splitting out the missing `n = 0` factor `(1 - x * (1 - q))⁻¹` from the Euler product for
`e_q(x)`. -/
theorem littleQExp_eq_mul_tprod_succ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖(1 - q) * x‖ < 1) :
    QCalculus.littleQExp q x =
      (1 - x * (1 - q))⁻¹ * ∏' n : ℕ, (1 - x * (1 - q) * q ^ (n + 1))⁻¹ := by
  have hqx : ‖(1 - q) * (q * x)‖ < 1 := by
    rw [show (1 - q) * (q * x) = q * ((1 - q) * x) by ring, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt hx
  rw [QCalculus.littleQExp_eq_inv_qPochhammerInf hq hx,
    TauCeti.qPochhammerInf_eq_mul_shift hq ((1 - q) * x), mul_inv_rev, mul_comm _ (_⁻¹),
    show (1 - q) * x * q = (1 - q) * (q * x) by ring,
    ← QCalculus.littleQExp_eq_inv_qPochhammerInf hq hqx, ← QCalculus.tprod_littleQExp hq hqx,
    show 1 - (1 - q) * x = 1 - x * (1 - q) by ring]
  congr 1
  exact tprod_congr fun n ↦ by
    rw [show (1 - q) * q ^ n * (q * x) = x * (1 - q) * q ^ (n + 1) by rw [pow_succ]; ring]

/-- Counterexample at `paper2.tex:792`: starting the Euler product for `e_q(x)` at `n ≥ 1`
misses the `n = 0` factor `(1 - x * (1 - q))⁻¹` (which equals `2` at `q = 1/2, x = 1`). -/
theorem not_littleQExp_eq_tprod_succ :
    QCalculus.littleQExp (1 / 2 : ℝ) 1 ≠
      ∏' n : ℕ, (1 - 1 * (1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1))⁻¹ := by
  intro heq
  have hsplit := littleQExp_eq_mul_tprod_succ (q := (1 / 2 : ℝ)) (x := 1)
    (by norm_num) (by norm_num)
  rw [← heq] at hsplit
  have hfac : (1 - (1 : ℝ) * (1 - 1 / 2))⁻¹ = 2 := by norm_num
  rw [hfac] at hsplit
  have hpos : (1 : ℝ) < QCalculus.littleQExp (1 / 2 : ℝ) 1 :=
    QCalculus.littleQExp_one_half_one_gt_one
  linarith

/-- Eigenfunction equation `D_q e_q(a x) = a e_q(a x)` (`paper2.tex:796, 800`), valid for all
`a, x` with `‖q‖ < 1` and `‖(1 - q) * (a * x)‖ < 1` (including `a = 0` or `x = 0`). -/
theorem qDeriv_littleQExp_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q a x : 𝕜} (hq : ‖q‖ < 1) (hax : ‖(1 - q) * (a * x)‖ < 1) :
    QCalculus.qDeriv q (fun t ↦ QCalculus.littleQExp q (a * t)) x =
      a * QCalculus.littleQExp q (a * x) := by
  by_cases hx : x = 0
  · subst hx
    rw [QCalculus.qDeriv_zero, mul_zero, QCalculus.littleQExp_zero_right, mul_one]
    have hcomp : HasDerivAt (fun t : 𝕜 ↦ QCalculus.littleQExp q (a * t)) (1 * a) 0 := by
      have hlin : HasDerivAt (fun t : 𝕜 ↦ a * t) a 0 := by
        simpa using (hasDerivAt_id (0 : 𝕜)).const_mul a
      have hexp := QCalculus.hasDerivAt_littleQExp_zero hq
      rw [show (0 : 𝕜) = a * 0 by ring] at hexp
      exact hexp.comp (0 : 𝕜) hlin
    simpa using hcomp.deriv
  · rw [QCalculus.qDeriv_comp_mul_left q a (QCalculus.littleQExp q) hx,
      QCalculus.qDeriv_littleQExp hq hax]

/-- Algebraic factorization step at `paper2.tex:805` for `q ≠ 1`, `a ≠ 0`, and `x ≠ 0`. -/
theorem qDeriv_littleQExp_mul_factorization {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q a x : 𝕜} (hq : q ≠ 1) (ha : a ≠ 0) (hx : x ≠ 0) :
    QCalculus.qDeriv q (fun t ↦ QCalculus.littleQExp q (a * t)) x =
      ((QCalculus.littleQExp q (q * (a * x)) - QCalculus.littleQExp q (a * x)) /
          ((q - 1) * (a * x))) *
        ((q * (a * x) - a * x) / ((q - 1) * x)) := by
  rw [qDeriv_eq_paper q (fun t ↦ QCalculus.littleQExp q (a * t)) hx]
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  rw [show q * (a * x) = a * (q * x) by ring]
  field_simp [hq1, ha, hx]

end QDerivAndLittleQExp

/-! ### Section 7.2: Jackson's integral, `L826-827` erratum, and `\eqref{q-integration}` -/

section JacksonIntegration

/-- Fundamental theorem of `q`-calculus (`paper2.tex:832`): `D_q ∫_0^x f(t) d_q t = f(x)`. -/
theorem qDeriv_jacksonIntegral_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} (hq : q ≠ 1) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hs : Summable fun n : ℕ ↦ q ^ n * f (x * q ^ n)) :
    QCalculus.qDeriv q (QCalculus.jacksonIntegral q f) x = f x :=
  QCalculus.qDeriv_jacksonIntegral hq f hx hs

/-- Exact identity for `paper2.tex:827`: `(1 - q) ∑_{n ≥ 0} q^n f(q^n)` is `∫_0^1 f(x) d_q x`. -/
theorem jacksonIntegral_one_eq {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜) :
    QCalculus.jacksonIntegral q f 1 = (1 - q) * ∑' n : ℕ, q ^ n * f (q ^ n) := by
  simp [QCalculus.jacksonIntegral_def]

/-- Jackson integral of the constant function `1` on `[0, b]` equals `b` for `‖q‖ < 1`. -/
theorem jacksonIntegral_const_one {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (b : 𝕜) :
    QCalculus.jacksonIntegral q (fun _ : 𝕜 ↦ (1 : 𝕜)) b = b := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  rw [QCalculus.jacksonIntegral_def]
  simp only [mul_one]
  rw [tsum_geometric_of_norm_lt_one hq]
  field_simp [h1q]

/-- Counterexample at `paper2.tex:826-827`: `(1 - q) ∑_{n ≥ 0} q^n f(q^n)` equals
`∫_0^1 1 d_q x = 1` for `f ≡ 1`, whereas `∫_0^2 1 d_q x = 2`, so it is not `∫_0^∞`. -/
theorem not_jacksonIntegral_one_eq_scaling :
    (1 - (1 / 2 : ℝ)) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 : ℝ) ≠
      QCalculus.jacksonIntegral (1 / 2 : ℝ) (fun _ ↦ 1) 2 := by
  have h1 : (1 - (1 / 2 : ℝ)) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 : ℝ) =
      QCalculus.jacksonIntegral (1 / 2 : ℝ) (fun _ ↦ 1) 1 := by
    rw [jacksonIntegral_one_eq]
  rw [h1, jacksonIntegral_const_one (by norm_num), jacksonIntegral_const_one (by norm_num)]
  norm_num

/-- Power-series `q`-pseudo-differential operator `f(D_q) Φ(y) = ∑' k, c k * D_q^k Φ(y)`. -/
noncomputable def qPseudoDiffOp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (c : ℕ → 𝕜) (Φ : 𝕜 → 𝕜) (y : 𝕜) : 𝕜 :=
  ∑' k : ℕ, c k * (QCalculus.qDeriv q)^[k] Φ y

theorem qPseudoDiffOp_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (c : ℕ → 𝕜) (Φ : 𝕜 → 𝕜) (y : 𝕜) :
    qPseudoDiffOp q c Φ y = ∑' k : ℕ, c k * (QCalculus.qDeriv q)^[k] Φ y := by rfl

@[simp]
theorem qPseudoDiffOp_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (c : ℕ → 𝕜) (Φ : 𝕜 → 𝕜) (y : 𝕜) :
    qPseudoDiffOp q c Φ y = ∑' k : ℕ, c k * (QCalculus.qDeriv q)^[k] Φ y := by rfl

/-- Power-series expansion of `(e_q(by) - e_q(ay)) / y` for `y ≠ 0` inside the common
convergence disk of `e_q(ay)` and `e_q(by)`. -/
theorem hasSum_littleQExp_sub_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q a b y : 𝕜} (hq : ‖q‖ < 1) (hy : y ≠ 0)
    (hay : ‖(1 - q) * (a * y)‖ < 1) (hby : ‖(1 - q) * (b * y)‖ < 1) :
    HasSum
      (fun m : ℕ ↦ ((b ^ (m + 1) - a ^ (m + 1)) / QAnalogue.qFactorial q (m + 1)) * y ^ m)
      ((QCalculus.littleQExp q (b * y) - QCalculus.littleQExp q (a * y)) / y) := by
  have hb := QCalculus.hasSum_littleQExp hq hby
  have ha := QCalculus.hasSum_littleQExp hq hay
  rw [← QCalculus.littleQExp_eq_inv_qPochhammerInf hq hby] at hb
  rw [← QCalculus.littleQExp_eq_inv_qPochhammerInf hq hay] at ha
  have hsub : HasSum
      (fun n : ℕ ↦ ((b * y) ^ n - (a * y) ^ n) / QAnalogue.qFactorial q n)
      (QCalculus.littleQExp q (b * y) - QCalculus.littleQExp q (a * y)) := by
    refine (hb.sub ha).congr_fun fun n ↦ ?_
    ring
  have hshift : HasSum
      (fun m : ℕ ↦ ((b * y) ^ (m + 1) - (a * y) ^ (m + 1)) / QAnalogue.qFactorial q (m + 1))
      (QCalculus.littleQExp q (b * y) - QCalculus.littleQExp q (a * y)) := by
    rw [← hasSum_nat_add_iff' 1] at hsub
    simpa using hsub
  refine (hshift.div_const y).congr_fun fun m ↦ ?_
  rw [mul_pow, mul_pow, pow_succ y m]
  field_simp [hy]

/-- Jackson integral of a monomial `x ↦ x^k` on `[0, b]` when `‖q‖ < 1`. -/
theorem jacksonIntegral_pow {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) (b : 𝕜) :
    QCalculus.jacksonIntegral q (fun x ↦ x ^ k) b =
      b ^ (k + 1) / QAnalogue.qInt q (k + 1) := by
  have hqk1 : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  have hterm : (fun n : ℕ ↦ q ^ n * (b * q ^ n) ^ k) =
      fun n : ℕ ↦ b ^ k * (q ^ (k + 1)) ^ n := by
    ext n
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_left_comm (q ^ n), ← pow_add]
    congr 2; ring
  rw [QCalculus.jacksonIntegral_def, hterm, tsum_mul_left,
    tsum_geometric_of_norm_lt_one hqk1, QCalculus.qInt_eq_one_sub_pow_div hq1]
  have hden : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hqk1; exact lt_irrefl 1 hqk1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  field_simp [hden, h1q]
  rw [pow_succ' b k]

/-- Interval Jackson integral of a monomial `x ↦ x^k` on `[a, b]` when `‖q‖ < 1`. -/
theorem jacksonIntegralInterval_pow {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) (a b : 𝕜) :
    QCalculus.jacksonIntegralInterval q (fun x ↦ x ^ k) a b =
      (b ^ (k + 1) - a ^ (k + 1)) / QAnalogue.qInt q (k + 1) := by
  rw [QCalculus.jacksonIntegralInterval_def, jacksonIntegral_pow hq k b,
    jacksonIntegral_pow hq k a, sub_div]

private lemma qInt_norm_lower_bound {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (j : ℕ) (hj : 1 ≤ j) :
    (1 - ‖q‖) / ‖1 - q‖ ≤ ‖QAnalogue.qInt q j‖ := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  have h1q_pos : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq1.symm)
  rw [QCalculus.qInt_eq_one_sub_pow_div hq1, norm_div]
  refine div_le_div_of_nonneg_right ?_ h1q_pos.le
  have hpow : ‖q ^ j‖ ≤ ‖q‖ := by
    rw [norm_pow]; simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le hj
  have hrev := norm_sub_norm_le (1 : 𝕜) (q ^ j)
  rw [norm_one] at hrev
  linarith

private def qDerivCoeff {𝕜 : Type*} [CommRing 𝕜] (q : 𝕜) (c : ℕ → 𝕜) (m : ℕ) : 𝕜 :=
  c (m + 1) * QAnalogue.qInt q (m + 1)

private lemma qDerivCoeff_iter_sub {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq1 : ‖q‖ < 1) (a b : 𝕜) (k m : ℕ) :
    (qDerivCoeff q)^[k]
        (fun j ↦ (b ^ (j + 1) - a ^ (j + 1)) / QAnalogue.qFactorial q (j + 1)) m =
      (b ^ (m + k + 1) - a ^ (m + k + 1)) /
        (QAnalogue.qFactorial q m * QAnalogue.qInt q (m + k + 1)) := by
  induction k generalizing m with
  | zero => simp [QAnalogue.qFactorial_succ]
  | succ k ih =>
    rw [Function.iterate_succ_apply', qDerivCoeff, ih (m + 1)]
    have hne : QAnalogue.qInt q (m + 1) ≠ 0 :=
      QCalculus.qInt_ne_zero_of_norm_lt_one hq1 (Nat.succ_ne_zero m)
    have hfac : QAnalogue.qFactorial q (m + 1) =
        QAnalogue.qFactorial q m * QAnalogue.qInt q (m + 1) := QAnalogue.qFactorial_succ q m
    have hexp : m + 1 + k + 1 = m + (k + 1) + 1 := by omega
    rw [hfac, hexp]
    field_simp [hne]

private lemma qDeriv_power_series_of_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq1 : ‖q‖ < 1) {c : ℕ → 𝕜} {y : 𝕜} (hy : y ≠ 0)
    (hs : Summable fun m : ℕ ↦ ‖c m * y ^ m‖) :
    QCalculus.qDeriv q (fun t ↦ ∑' m : ℕ, c m * t ^ m) y =
      ∑' m : ℕ, qDerivCoeff q c m * y ^ m := by
  have hqne1 : q ≠ 1 := fun h ↦ by simp [h] at hq1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hqne1.symm
  have hsq : Summable fun m : ℕ ↦ ‖c m * (q * y) ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hs
    calc
      ‖c m * (q * y) ^ m‖ = (‖c m‖ * ‖y‖ ^ m) * ‖q‖ ^ m := by
        rw [norm_mul, norm_pow, norm_mul, mul_pow]; ring
      _ ≤ (‖c m‖ * ‖y‖ ^ m) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq1.le) (by positivity)
      _ = ‖c m * y ^ m‖ := by rw [mul_one, norm_mul, norm_pow]
  have hsub : HasSum (fun m : ℕ ↦ c m * (y ^ m - (q * y) ^ m))
      ((∑' m : ℕ, c m * y ^ m) - ∑' m : ℕ, c m * (q * y) ^ m) :=
    (hs.of_norm.hasSum.sub hsq.of_norm.hasSum).congr_fun fun m ↦ by ring
  have hdiv := hsub.div_const ((1 - q) * y)
  rw [← hasSum_nat_add_iff' 1] at hdiv
  have hshift : HasSum
      (fun m : ℕ ↦ c (m + 1) * (y ^ (m + 1) - (q * y) ^ (m + 1)) / ((1 - q) * y))
      (((∑' m : ℕ, c m * y ^ m) - ∑' m : ℕ, c m * (q * y) ^ m) / ((1 - q) * y)) := by
    simpa using hdiv
  rw [QCalculus.qDeriv_of_ne_zero hy, ← hshift.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [qDerivCoeff, QCalculus.qInt_eq_one_sub_pow_div hqne1, mul_pow, pow_succ y m]
  field_simp [h1q, hy]

private lemma exists_radius_littleQExp_pair {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q a b : 𝕜) :
    ∃ R : ℝ, 0 < R ∧ ‖1 - q‖ * ‖a‖ * R < 1 ∧ ‖1 - q‖ * ‖b‖ * R < 1 := by
  let M : ℝ := (‖1 - q‖ + 1) * (max ‖a‖ ‖b‖ + 1)
  have hM : 0 < M := by positivity
  refine ⟨1 / (2 * M), by positivity, ?_, ?_⟩
  · have h : ‖1 - q‖ * ‖a‖ ≤ M :=
      mul_le_mul (by linarith) ((le_max_left ‖a‖ ‖b‖).trans (by linarith)) (norm_nonneg a)
        (by positivity)
    calc ‖1 - q‖ * ‖a‖ * (1 / (2 * M)) ≤ M * (1 / (2 * M)) := by gcongr
      _ = 1 / 2 := by field_simp [hM.ne']
      _ < 1 := by norm_num
  · have h : ‖1 - q‖ * ‖b‖ ≤ M :=
      mul_le_mul (by linarith) ((le_max_right ‖a‖ ‖b‖).trans (by linarith)) (norm_nonneg b)
        (by positivity)
    calc ‖1 - q‖ * ‖b‖ * (1 / (2 * M)) ≤ M * (1 / (2 * M)) := by gcongr
      _ = 1 / 2 := by field_simp [hM.ne']
      _ < 1 := by norm_num

private lemma qDerivCoeff_iter_sub_term_norm_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q a b y y₀ : 𝕜} (hq1 : ‖q‖ < 1) (hy : ‖y‖ ≤ ‖y₀‖) (k m : ℕ) :
    ‖(qDerivCoeff q)^[k]
        (fun j ↦ (b ^ (j + 1) - a ^ (j + 1)) / QAnalogue.qFactorial q (j + 1)) m * y ^ m‖ ≤
      ((1 - ‖q‖) / ‖1 - q‖)⁻¹ * ‖b‖ ^ (k + 1) * ‖(b * y₀) ^ m / QAnalogue.qFactorial q m‖ +
        ((1 - ‖q‖) / ‖1 - q‖)⁻¹ * ‖a‖ ^ (k + 1) *
          ‖(a * y₀) ^ m / QAnalogue.qFactorial q m‖ := by
  have h1q_pos : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by simp [← h] at hq1)
  have hden : 0 < (1 - ‖q‖) / ‖1 - q‖ := div_pos (sub_pos.mpr hq1) h1q_pos
  rw [qDerivCoeff_iter_sub hq1 a b k m, norm_mul, norm_div, norm_mul, norm_pow]
  have hqint := qInt_norm_lower_bound hq1 (m + k + 1) (by omega)
  have hqfac_pos : 0 < ‖QAnalogue.qFactorial q m‖ :=
    norm_pos_iff.mpr (QCalculus.qFactorial_ne_zero_of_norm_lt_one hq1 m)
  have hnum : ‖b ^ (m + k + 1) - a ^ (m + k + 1)‖ ≤
      ‖b‖ ^ (k + 1) * ‖b‖ ^ m + ‖a‖ ^ (k + 1) * ‖a‖ ^ m := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, show m + k + 1 = (k + 1) + m by omega, pow_add ‖b‖, pow_add ‖a‖]
  calc
    ‖b ^ (m + k + 1) - a ^ (m + k + 1)‖ /
        (‖QAnalogue.qFactorial q m‖ * ‖QAnalogue.qInt q (m + k + 1)‖) * ‖y‖ ^ m
        ≤ (‖b‖ ^ (k + 1) * ‖b‖ ^ m + ‖a‖ ^ (k + 1) * ‖a‖ ^ m) /
            (‖QAnalogue.qFactorial q m‖ * ((1 - ‖q‖) / ‖1 - q‖)) * ‖y₀‖ ^ m := by
          refine mul_le_mul (div_le_div₀ (by positivity) hnum (mul_pos hqfac_pos hden)
            (mul_le_mul_of_nonneg_left hqint hqfac_pos.le))
            (pow_le_pow_left₀ (norm_nonneg y) hy m) (pow_nonneg (norm_nonneg y) m) (by positivity)
    _ = ((1 - ‖q‖) / ‖1 - q‖)⁻¹ * ‖b‖ ^ (k + 1) *
            ‖(b * y₀) ^ m / QAnalogue.qFactorial q m‖ +
          ((1 - ‖q‖) / ‖1 - q‖)⁻¹ * ‖a‖ ^ (k + 1) *
            ‖(a * y₀) ^ m / QAnalogue.qFactorial q m‖ := by
          rw [norm_div, norm_div, norm_pow, norm_pow, norm_mul, norm_mul]
          field_simp [hden.ne', hqfac_pos.ne']
          ring

private lemma qDerivCoeff_iter_sub_summable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q a b y : 𝕜} (hq1 : ‖q‖ < 1)
    (hay : ‖(1 - q) * (a * y)‖ < 1) (hby : ‖(1 - q) * (b * y)‖ < 1) (k : ℕ) :
    Summable fun m : ℕ ↦
      ‖(qDerivCoeff q)^[k]
          (fun j ↦ (b ^ (j + 1) - a ^ (j + 1)) / QAnalogue.qFactorial q (j + 1)) m * y ^ m‖ := by
  let C : ℝ := ((1 - ‖q‖) / ‖1 - q‖)⁻¹
  have hsb := (QCalculus.summable_norm_littleQExp_term hq1 hby).mul_left (C * ‖b‖ ^ (k + 1))
  have hsa := (QCalculus.summable_norm_littleQExp_term hq1 hay).mul_left (C * ‖a‖ ^ (k + 1))
  exact (hsb.add hsa).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
    qDerivCoeff_iter_sub_term_norm_le hq1 le_rfl k m

private lemma norm_mul_mul_lt_one_of_lt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q c y : 𝕜} {R : ℝ} (hc : ‖1 - q‖ * ‖c‖ * R < 1) (hy : ‖y‖ < R) :
    ‖(1 - q) * (c * y)‖ < 1 := by
  rw [norm_mul, norm_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hy.le (by positivity)).trans_lt hc

private lemma iterated_qDeriv_littleQExp_sub_div_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (a b : 𝕜) (k : ℕ) :
    ∀ {y : 𝕜}, y ≠ 0 → ‖(1 - q) * (a * y)‖ < 1 → ‖(1 - q) * (b * y)‖ < 1 →
      (QCalculus.qDeriv q)^[k]
          (fun t ↦ (QCalculus.littleQExp q (b * t) - QCalculus.littleQExp q (a * t)) / t) y =
        ∑' m : ℕ, (qDerivCoeff q)^[k]
          (fun j ↦ (b ^ (j + 1) - a ^ (j + 1)) / QAnalogue.qFactorial q (j + 1)) m * y ^ m := by
  let d : ℕ → 𝕜 := fun j ↦ (b ^ (j + 1) - a ^ (j + 1)) / QAnalogue.qFactorial q (j + 1)
  induction k with
  | zero =>
    intro y hy hay hby
    exact (hasSum_littleQExp_sub_div hq1 hy hay hby).tsum_eq.symm
  | succ k ih =>
    intro y hy hay hby
    rw [Function.iterate_succ_apply', QCalculus.qDeriv_of_ne_zero hy]
    have hqy0 : q * y ≠ 0 := mul_ne_zero hq0 hy
    have hqay : ‖(1 - q) * (a * (q * y))‖ < 1 := by
      rw [show (1 - q) * (a * (q * y)) = q * ((1 - q) * (a * y)) by ring, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq1.le).trans_lt hay
    have hqby : ‖(1 - q) * (b * (q * y))‖ < 1 := by
      rw [show (1 - q) * (b * (q * y)) = q * ((1 - q) * (b * y)) by ring, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq1.le).trans_lt hby
    rw [ih hy hay hby, ih hqy0 hqay hqby,
      ← QCalculus.qDeriv_of_ne_zero hy (f := fun t ↦ ∑' m : ℕ, (qDerivCoeff q)^[k] d m * t ^ m),
      qDeriv_power_series_of_ne_zero hq1 hy (qDerivCoeff_iter_sub_summable hq1 hay hby k),
      Function.iterate_succ_apply']

/-- Punctured-limit differentiation rule for monomials (`paper2.tex:837`):
`lim_{y → 0, y ≠ 0} D_q^k ((e_q(by) - e_q(ay)) / y) = ∫_a^b x^k d_q x`. -/
theorem tendsto_iterated_qDeriv_littleQExp_sub_div {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (a b : 𝕜) (k : ℕ) :
    Tendsto
      (fun y : 𝕜 ↦ (QCalculus.qDeriv q)^[k]
        (fun t ↦ (QCalculus.littleQExp q (b * t) - QCalculus.littleQExp q (a * t)) / t) y)
      (𝓝[≠] 0) (𝓝 (QCalculus.jacksonIntegralInterval q (fun x ↦ x ^ k) a b)) := by
  obtain ⟨R, hR, hRa, hRb⟩ := exists_radius_littleQExp_pair q a b
  obtain ⟨y₀, hy0_pos, hy0R⟩ := NormedField.exists_norm_lt 𝕜 hR
  have hay0 : ‖(1 - q) * (a * y₀)‖ < 1 := norm_mul_mul_lt_one_of_lt hRa hy0R
  have hby0 : ‖(1 - q) * (b * y₀)‖ < 1 := norm_mul_mul_lt_one_of_lt hRb hy0R
  let d : ℕ → 𝕜 := fun j ↦ (b ^ (j + 1) - a ^ (j + 1)) / QAnalogue.qFactorial q (j + 1)
  have hmaj : Summable fun m : ℕ ↦ ‖(qDerivCoeff q)^[k] d m * y₀ ^ m‖ :=
    qDerivCoeff_iter_sub_summable hq1 hay0 hby0 k
  have hlim_series : Tendsto
      (fun y : 𝕜 ↦ ∑' m : ℕ, (qDerivCoeff q)^[k] d m * y ^ m)
      (𝓝 0) (𝓝 (∑' m : ℕ, (qDerivCoeff q)^[k] d m * (0 : 𝕜) ^ m)) := by
    refine tendsto_tsum_of_dominated_convergence hmaj (fun m ↦ ?_) ?_
    · exact tendsto_const_nhds.mul ((continuous_pow m).tendsto 0)
    · filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) hy0_pos] with y hy m
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg y) hy.le m) (norm_nonneg _)
  have hval : (∑' m : ℕ, (qDerivCoeff q)^[k] d m * (0 : 𝕜) ^ m) =
      QCalculus.jacksonIntegralInterval q (fun x ↦ x ^ k) a b := by
    have hsingle : (fun m : ℕ ↦ (qDerivCoeff q)^[k] d m * (0 : 𝕜) ^ m) =
        fun m ↦ if m = 0 then (qDerivCoeff q)^[k] d 0 else 0 := by
      ext m; cases m <;> simp
    rw [hsingle, tsum_ite_eq, qDerivCoeff_iter_sub hq1 a b k 0, QAnalogue.qFactorial_zero,
      one_mul, zero_add, jacksonIntegralInterval_pow hq1 k a b]
  rw [hval] at hlim_series
  refine (hlim_series.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) hR)] with y hy hyR
  rw [Metric.mem_ball, dist_zero_right] at hyR
  exact (iterated_qDeriv_littleQExp_sub_div_eq hq0 hq1 a b k hy
    (norm_mul_mul_lt_one_of_lt hRa hyR) (norm_mul_mul_lt_one_of_lt hRb hyR)).symm

/-- Specialization of `tendsto_iterated_qDeriv_littleQExp_sub_div` at `a = 0, b = 1`
(`paper2.tex:879-881`): `lim_{y → 0, y ≠ 0} D_q^k ((e_q(y) - 1)/y) = 1 / [k + 1]_q`. -/
theorem tendsto_iterated_qDeriv_littleQExp_sub_one_div {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (k : ℕ) :
    Tendsto
      (fun y : 𝕜 ↦ (QCalculus.qDeriv q)^[k]
        (fun t ↦ (QCalculus.littleQExp q t - 1) / t) y)
      (𝓝[≠] 0) (𝓝 (1 / QAnalogue.qInt q (k + 1))) := by
  have h := tendsto_iterated_qDeriv_littleQExp_sub_div hq0 hq1 (0 : 𝕜) 1 k
  rw [jacksonIntegralInterval_pow hq1 k 0 1, one_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero] at h
  simpa only [one_mul, zero_mul, QCalculus.littleQExp_zero_right] using h

private lemma summable_mul_div_qInt {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq1 : ‖q‖ < 1) {c : ℕ → 𝕜} {x : 𝕜} (hx : Summable fun k : ℕ ↦ ‖c k‖ * ‖x‖ ^ k) :
    Summable fun k : ℕ ↦ c k * (x ^ (k + 1) / QAnalogue.qInt q (k + 1)) := by
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq1
  have hden : 0 < (1 - ‖q‖) / ‖1 - q‖ := div_pos (sub_pos.mpr hq1) (norm_pos_iff.mpr h1q_ne)
  have hnorm : Summable fun k : ℕ ↦ ‖c k * (x ^ (k + 1) / QAnalogue.qInt q (k + 1))‖ := by
    refine (hx.mul_left (‖x‖ / ((1 - ‖q‖) / ‖1 - q‖))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul, norm_div, norm_pow, pow_succ]
    have hqint := qInt_norm_lower_bound hq1 (k + 1) (Nat.succ_pos k)
    calc
      ‖c k‖ * (‖x‖ ^ k * ‖x‖ / ‖QAnalogue.qInt q (k + 1)‖)
          ≤ ‖c k‖ * (‖x‖ ^ k * ‖x‖ / ((1 - ‖q‖) / ‖1 - q‖)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hden hqint) (norm_nonneg _)
      _ = ‖x‖ / ((1 - ‖q‖) / ‖1 - q‖) * (‖c k‖ * ‖x‖ ^ k) := by ring
  exact hnorm.of_norm

private lemma jacksonIntegral_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq1 : ‖q‖ < 1) {c : ℕ → 𝕜} {b : 𝕜}
    (hb : Summable fun k : ℕ ↦ ‖c k‖ * ‖b‖ ^ k) :
    QCalculus.jacksonIntegral q (fun x ↦ ∑' k : ℕ, c k * x ^ k) b =
      ∑' k : ℕ, c k * (b ^ (k + 1) / QAnalogue.qInt q (k + 1)) := by
  have hq_norm : Summable fun n : ℕ ↦ ‖q‖ ^ n := summable_geometric_of_lt_one (norm_nonneg q) hq1
  have hle : ∀ n k : ℕ, ‖q ^ n * (c k * (b * q ^ n) ^ k)‖ ≤ ‖q‖ ^ n * (‖c k‖ * ‖b‖ ^ k) := by
    intro n k
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, norm_pow, mul_pow]
    have hqk : (‖q‖ ^ n) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg q) hq1.le)
    calc
      ‖q‖ ^ n * (‖c k‖ * (‖b‖ ^ k * (‖q‖ ^ n) ^ k))
          = ‖q‖ ^ n * (‖c k‖ * ‖b‖ ^ k) * (‖q‖ ^ n) ^ k := by ring
      _ ≤ ‖q‖ ^ n * (‖c k‖ * ‖b‖ ^ k) * 1 := mul_le_mul_of_nonneg_left hqk (by positivity)
      _ = ‖q‖ ^ n * (‖c k‖ * ‖b‖ ^ k) := mul_one _
  have hprod : Summable (Function.uncurry fun n k : ℕ ↦ ‖q ^ n * (c k * (b * q ^ n) ^ k)‖) := by
    have hmaj : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * (‖c p.2‖ * ‖b‖ ^ p.2) := by
      rw [summable_prod_of_nonneg fun _ ↦ by positivity]
      exact ⟨fun n ↦ hb.mul_left (‖q‖ ^ n),
        by simpa only [tsum_mul_left] using hq_norm.mul_right (∑' k : ℕ, ‖c k‖ * ‖b‖ ^ k)⟩
    exact hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨n, k⟩ ↦ hle n k
  have hF : Summable (Function.uncurry fun n k : ℕ ↦ q ^ n * (c k * (b * q ^ n) ^ k)) :=
    hprod.of_norm
  have h1 : ∀ n : ℕ, Summable fun k : ℕ ↦ q ^ n * (c k * (b * q ^ n) ^ k) := fun n ↦
    ((hb.mul_left (‖q‖ ^ n)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle n)).of_norm
  have h2 : ∀ k : ℕ, Summable fun n : ℕ ↦ q ^ n * (c k * (b * q ^ n) ^ k) := fun k ↦
    ((hq_norm.mul_right (‖c k‖ * ‖b‖ ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ hle n k)).of_norm
  have hcomm := hF.tsum_comm' h1 h2
  have hinner : (fun n : ℕ ↦ q ^ n * ∑' k : ℕ, c k * (b * q ^ n) ^ k) =
      fun n : ℕ ↦ ∑' k : ℕ, q ^ n * (c k * (b * q ^ n) ^ k) := funext fun n ↦ (tsum_mul_left).symm
  rw [QCalculus.jacksonIntegral_def, hinner, ← hcomm, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have htsum_k : (∑' n : ℕ, q ^ n * (c k * (b * q ^ n) ^ k)) =
      c k * ∑' n : ℕ, q ^ n * (b * q ^ n) ^ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  have hj := jacksonIntegral_pow hq1 k b
  rw [QCalculus.jacksonIntegral_def] at hj
  rw [htsum_k, mul_left_comm, hj]

/-- Termwise Jackson interval integral of an absolutely convergent power series on `[a, b]`
(`paper2.tex:837`). -/
theorem jacksonIntegralInterval_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq1 : ‖q‖ < 1) {c : ℕ → 𝕜} {a b : 𝕜}
    (habs : Summable fun k : ℕ ↦ ‖c k‖ * (max ‖a‖ ‖b‖) ^ k) :
    QCalculus.jacksonIntegralInterval q (fun x ↦ ∑' k : ℕ, c k * x ^ k) a b =
      ∑' k : ℕ, c k * ((b ^ (k + 1) - a ^ (k + 1)) / QAnalogue.qInt q (k + 1)) := by
  have ha : Summable fun k : ℕ ↦ ‖c k‖ * ‖a‖ ^ k :=
    habs.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) (le_max_left _ _) k)
        (norm_nonneg _)
  have hb : Summable fun k : ℕ ↦ ‖c k‖ * ‖b‖ ^ k :=
    habs.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) (le_max_right _ _) k)
        (norm_nonneg _)
  rw [QCalculus.jacksonIntegralInterval_def, jacksonIntegral_tsum hq1 hb,
    jacksonIntegral_tsum hq1 ha, ← (summable_mul_div_qInt hq1 hb).tsum_sub
      (summable_mul_div_qInt hq1 ha)]
  refine tsum_congr fun k ↦ ?_
  ring

/-- Jackson integration by `q`-differentiation `\eqref{q-integration}` (`paper2.tex:837`):
for `q ≠ 0`, `‖q‖ < 1`, and a power series `f(x) = ∑' k, c k * x^k` converging absolutely on
`max ‖a‖ ‖b‖`, both `∫_a^b f(x) d_q x` equals `∑' k, c k * ((b^{k+1} - a^{k+1}) / [k+1]_q)` and
equals `lim_{y → 0, y ≠ 0} f(D_q) ((e_q(by) - e_q(ay)) / y)`. -/
theorem jacksonIntegralInterval_eq_tendsto_qDeriv_series {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {c : ℕ → 𝕜} {a b : 𝕜}
    (habs : Summable fun k : ℕ ↦ ‖c k‖ * (max ‖a‖ ‖b‖) ^ k) :
    QCalculus.jacksonIntegralInterval q (fun x ↦ ∑' k : ℕ, c k * x ^ k) a b =
        ∑' k : ℕ, c k * ((b ^ (k + 1) - a ^ (k + 1)) / QAnalogue.qInt q (k + 1)) ∧
      Tendsto
        (fun y : 𝕜 ↦ qPseudoDiffOp q c
          (fun t ↦ (QCalculus.littleQExp q (b * t) - QCalculus.littleQExp q (a * t)) / t) y)
        (𝓝[≠] 0)
        (𝓝 (QCalculus.jacksonIntegralInterval q (fun x ↦ ∑' k : ℕ, c k * x ^ k) a b)) := by
  have hint := jacksonIntegralInterval_tsum hq1 habs
  refine ⟨hint, ?_⟩
  rw [hint]
  obtain ⟨R, hR, hRa, hRb⟩ := exists_radius_littleQExp_pair q a b
  obtain ⟨y₀, hy0_pos, hy0R⟩ := NormedField.exists_norm_lt 𝕜 hR
  have hay0 : ‖(1 - q) * (a * y₀)‖ < 1 := norm_mul_mul_lt_one_of_lt hRa hy0R
  have hby0 : ‖(1 - q) * (b * y₀)‖ < 1 := norm_mul_mul_lt_one_of_lt hRb hy0R
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq1
  let C : ℝ := ((1 - ‖q‖) / ‖1 - q‖)⁻¹
  let Sb : ℝ := ∑' m : ℕ, ‖(b * y₀) ^ m / QAnalogue.qFactorial q m‖
  let Sa : ℝ := ∑' m : ℕ, ‖(a * y₀) ^ m / QAnalogue.qFactorial q m‖
  have hsb_sum := QCalculus.summable_norm_littleQExp_term hq1 hby0
  have hsa_sum := QCalculus.summable_norm_littleQExp_term hq1 hay0
  have ha : Summable fun k : ℕ ↦ ‖c k‖ * ‖a‖ ^ k :=
    habs.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) (le_max_left _ _) k)
        (norm_nonneg _)
  have hb : Summable fun k : ℕ ↦ ‖c k‖ * ‖b‖ ^ k :=
    habs.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) (le_max_right _ _) k)
        (norm_nonneg _)
  let u : ℕ → ℝ := fun k ↦ C * (‖b‖ * Sb * (‖c k‖ * ‖b‖ ^ k) + ‖a‖ * Sa * (‖c k‖ * ‖a‖ ^ k))
  have hu : Summable u := ((hb.mul_left (‖b‖ * Sb)).add (ha.mul_left (‖a‖ * Sa))).mul_left C
  have hterm : ∀ k : ℕ, Tendsto
      (fun y : 𝕜 ↦ c k * (QCalculus.qDeriv q)^[k]
        (fun t ↦ (QCalculus.littleQExp q (b * t) - QCalculus.littleQExp q (a * t)) / t) y)
      (𝓝[≠] 0) (𝓝 (c k * ((b ^ (k + 1) - a ^ (k + 1)) / QAnalogue.qInt q (k + 1)))) := fun k ↦ by
    have ht := tendsto_iterated_qDeriv_littleQExp_sub_div hq0 hq1 a b k
    rw [jacksonIntegralInterval_pow hq1 k a b] at ht
    exact tendsto_const_nhds.mul ht
  have hdom : ∀ᶠ y : 𝕜 in 𝓝[≠] 0, ∀ k : ℕ,
      ‖c k * (QCalculus.qDeriv q)^[k]
          (fun t ↦ (QCalculus.littleQExp q (b * t) - QCalculus.littleQExp q (a * t)) / t) y‖ ≤
        u k := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) hy0_pos)] with y hy hy_ball k
    rw [Metric.mem_ball, dist_zero_right] at hy_ball
    have hyR : ‖y‖ < R := hy_ball.trans hy0R
    have hay : ‖(1 - q) * (a * y)‖ < 1 := norm_mul_mul_lt_one_of_lt hRa hyR
    have hby : ‖(1 - q) * (b * y)‖ < 1 := norm_mul_mul_lt_one_of_lt hRb hyR
    rw [iterated_qDeriv_littleQExp_sub_div_eq hq0 hq1 a b k hy hay hby, norm_mul]
    let g : ℕ → ℝ := fun m ↦
      C * ‖b‖ ^ (k + 1) * ‖(b * y₀) ^ m / QAnalogue.qFactorial q m‖ +
        C * ‖a‖ ^ (k + 1) * ‖(a * y₀) ^ m / QAnalogue.qFactorial q m‖
    have hg : Summable g := (hsb_sum.mul_left (C * ‖b‖ ^ (k + 1))).add
      (hsa_sum.mul_left (C * ‖a‖ ^ (k + 1)))
    have hnorm_sum := qDerivCoeff_iter_sub_summable hq1 hay hby k
    have hsum_le : ‖∑' m : ℕ, (qDerivCoeff q)^[k]
        (fun j ↦ (b ^ (j + 1) - a ^ (j + 1)) / QAnalogue.qFactorial q (j + 1)) m * y ^ m‖ ≤
        ∑' m : ℕ, g m :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans
        (hnorm_sum.tsum_le_tsum (fun m ↦ qDerivCoeff_iter_sub_term_norm_le hq1 hy_ball.le k m) hg)
    have hg_eq : (∑' m : ℕ, g m) = C * (‖b‖ * Sb * ‖b‖ ^ k + ‖a‖ * Sa * ‖a‖ ^ k) := by
      dsimp only [g, Sb, Sa]
      rw [(hsb_sum.mul_left (C * ‖b‖ ^ (k + 1))).tsum_add
        (hsa_sum.mul_left (C * ‖a‖ ^ (k + 1))), tsum_mul_left, tsum_mul_left, pow_succ']
      ring
    rw [hg_eq] at hsum_le
    calc
      ‖c k‖ * ‖∑' m : ℕ, (qDerivCoeff q)^[k]
          (fun j ↦ (b ^ (j + 1) - a ^ (j + 1)) / QAnalogue.qFactorial q (j + 1)) m * y ^ m‖
          ≤ ‖c k‖ * (C * (‖b‖ * Sb * ‖b‖ ^ k + ‖a‖ * Sa * ‖a‖ ^ k)) :=
        mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = u k := by dsimp only [u]; ring
  simpa only [qPseudoDiffOp_apply] using
    tendsto_tsum_of_dominated_convergence hu hterm hdom

end JacksonIntegration

/-! ### Section 8: Cohen eigenfunctions and `L910` erratum -/

section CohenEigenfunctions

/-- First Cohen kernel `u₁(x, y) = exp(i (x y - x^2 / 2))` (`paper2.tex:909`). -/
noncomputable def cohenKernel₁ (x y : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((x : ℂ) * (y : ℂ) - (x : ℂ) ^ 2 / 2))

theorem cohenKernel₁_def (x y : ℝ) :
    cohenKernel₁ x y =
      Complex.exp (Complex.I * ((x : ℂ) * (y : ℂ) - (x : ℂ) ^ 2 / 2)) := by rfl

@[simp]
theorem cohenKernel₁_zero_left (y : ℝ) : cohenKernel₁ 0 y = 1 := by
  simp [cohenKernel₁_def]

theorem norm_cohenKernel₁ (x y : ℝ) : ‖cohenKernel₁ x y‖ = 1 := by
  have heq : Complex.I * ((x : ℂ) * (y : ℂ) - (x : ℂ) ^ 2 / 2) =
      ((x * y - x ^ 2 / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [cohenKernel₁_def, heq, Complex.norm_exp_ofReal_mul_I]

/-- Associated Cohen operator `D_x u(x) = x u(x) - i ∂_x u(x)` (`paper2.tex:909`). -/
noncomputable def cohenOp₁ (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * u x - Complex.I * deriv u x

theorem cohenOp₁_def (u : ℝ → ℂ) (x : ℝ) :
    cohenOp₁ u x = (x : ℂ) * u x - Complex.I * deriv u x := by rfl

private lemma hasDerivAt_cohenKernel₁ (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cohenKernel₁ t y)
      (Complex.I * ((y : ℂ) - (x : ℂ)) * cohenKernel₁ x y) x := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t : ℂ) * (y : ℂ) - (t : ℂ) ^ 2 / 2))
      (Complex.I * ((y : ℂ) - (x : ℂ))) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (y : ℂ)) (y : ℂ) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (y : ℂ)
    have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 / 2) (x : ℂ) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).div_const (2 : ℂ)
    simpa using (hlin.sub hsq).const_mul Complex.I
  convert hpoly.cexp using 1
  · ext t; rfl
  · rw [cohenKernel₁_def, mul_comm]

/-- Eigenfunction identity for the first Cohen kernel (`paper2.tex:909`):
`(x - i ∂_x) u₁(x, y) = y u₁(x, y)`. -/
theorem cohenOp₁_cohenKernel₁ (x y : ℝ) :
    cohenOp₁ (fun t ↦ cohenKernel₁ t y) x = (y : ℂ) * cohenKernel₁ x y := by
  rw [cohenOp₁_def, (hasDerivAt_cohenKernel₁ x y).deriv]
  calc
    (x : ℂ) * cohenKernel₁ x y - Complex.I * (Complex.I * ((y : ℂ) - x) * cohenKernel₁ x y)
        = ((x : ℂ) - (Complex.I * Complex.I) * ((y : ℂ) - x)) * cohenKernel₁ x y := by ring
    _ = (y : ℂ) * cohenKernel₁ x y := by rw [Complex.I_mul_I]; ring

/-- Iterated eigenfunction identity for the first Cohen kernel. -/
theorem iterated_cohenOp₁_cohenKernel₁ (k : ℕ) (x y : ℝ) :
    cohenOp₁^[k] (fun t ↦ cohenKernel₁ t y) x = (y : ℂ) ^ k * cohenKernel₁ x y := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cohenOp₁_def,
      show cohenOp₁^[k] (fun t ↦ cohenKernel₁ t y) =
        fun t ↦ (y : ℂ) ^ k * cohenKernel₁ t y from funext ih,
      ((hasDerivAt_cohenKernel₁ x y).const_mul ((y : ℂ) ^ k)).deriv]
    calc
      (x : ℂ) * ((y : ℂ) ^ k * cohenKernel₁ x y) -
          Complex.I * ((y : ℂ) ^ k * (Complex.I * ((y : ℂ) - x) * cohenKernel₁ x y))
          = (y : ℂ) ^ k * ((x : ℂ) - (Complex.I * Complex.I) * ((y : ℂ) - x)) *
              cohenKernel₁ x y := by ring
      _ = (y : ℂ) ^ (k + 1) * cohenKernel₁ x y := by rw [Complex.I_mul_I, pow_succ]; ring

/-- Second Cohen kernel `u₂(x, y) = exp(-i x y) exp(i x^3 / 3)` (`paper2.tex:910`). -/
noncomputable def cohenKernel₂ (x y : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (x : ℂ) * (y : ℂ))) *
    Complex.exp (Complex.I * (x : ℂ) ^ 3 / 3)

theorem cohenKernel₂_def (x y : ℝ) :
    cohenKernel₂ x y = Complex.exp (-(Complex.I * (x : ℂ) * (y : ℂ))) *
      Complex.exp (Complex.I * (x : ℂ) ^ 3 / 3) := by rfl

@[simp]
theorem cohenKernel₂_zero_left (y : ℝ) : cohenKernel₂ 0 y = 1 := by
  simp [cohenKernel₂_def]

theorem norm_cohenKernel₂ (x y : ℝ) : ‖cohenKernel₂ x y‖ = 1 := by
  have heq1 : -(Complex.I * (x : ℂ) * (y : ℂ)) = ((-(x * y) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have heq2 : Complex.I * (x : ℂ) ^ 3 / 3 = ((x ^ 3 / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [cohenKernel₂_def, norm_mul, heq1, heq2,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Paper's misstated operator at `paper2.tex:910`: `D_x = i ∂_x + x^3`. -/
noncomputable def cohenOp₂Paper (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.I * deriv u x + (x : ℂ) ^ 3 * u x

/-- Repaired second Cohen operator (`paper2.tex:910` repair): `D_x = i ∂_x + x^2`. -/
noncomputable def cohenOp₂ (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.I * deriv u x + (x : ℂ) ^ 2 * u x

theorem cohenOp₂_def (u : ℝ → ℂ) (x : ℝ) :
    cohenOp₂ u x = Complex.I * deriv u x + (x : ℂ) ^ 2 * u x := by rfl

private lemma hasDerivAt_cohenKernel₂ (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cohenKernel₂ t y)
      (Complex.I * ((x : ℂ) ^ 2 - y) * cohenKernel₂ x y) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))
      (-(Complex.I * (y : ℂ)) * Complex.exp (-(Complex.I * (x : ℂ) * (y : ℂ)))) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(Complex.I * (t : ℂ) * (y : ℂ)))
        (-(Complex.I * (y : ℂ))) x := by
      convert (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(Complex.I * (y : ℂ))) using 1
      · ext t; simp; ring
      · simp
    convert hlin.cexp using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) ^ 3 / 3))
      (Complex.I * (x : ℂ) ^ 2 * Complex.exp (Complex.I * (x : ℂ) ^ 3 / 3)) x := by
    have hcub : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) ^ 3 / 3)
        (Complex.I * (x : ℂ) ^ 2) x := by
      have h0 := (((Complex.ofRealCLM.hasDerivAt (x := x)).pow 3).const_mul Complex.I).div_const 3
      convert h0 using 1
      · ext t; simp
      · simp; ring
    convert hcub.cexp using 1; ring
  convert h1.mul h2 using 1
  · ext t; rfl
  · rw [cohenKernel₂_def]; ring

/-- Action of the paper's cubic operator `i ∂_x + x^3` on `cohenKernel₂`: produces an extra
`(x^3 - x^2)` term (`paper2.tex:910`). -/
theorem cohenOp₂Paper_cohenKernel₂ (x y : ℝ) :
    cohenOp₂Paper (fun t ↦ cohenKernel₂ t y) x =
      ((x : ℂ) ^ 3 - (x : ℂ) ^ 2 + (y : ℂ)) * cohenKernel₂ x y := by
  rw [cohenOp₂Paper, (hasDerivAt_cohenKernel₂ x y).deriv]
  calc
    Complex.I * (Complex.I * ((x : ℂ) ^ 2 - y) * cohenKernel₂ x y) +
        (x : ℂ) ^ 3 * cohenKernel₂ x y
        = ((Complex.I * Complex.I) * ((x : ℂ) ^ 2 - y) + (x : ℂ) ^ 3) * cohenKernel₂ x y := by
      ring
    _ = ((x : ℂ) ^ 3 - (x : ℂ) ^ 2 + y) * cohenKernel₂ x y := by rw [Complex.I_mul_I]; ring

/-- Counterexample at `paper2.tex:910`: `D_x = i ∂_x + x^3` fails the eigenfunction equation
`D_x u₂(x, y) = y u₂(x, y)` whenever `x ∉ {0, 1}`. -/
theorem not_cohenOp₂Paper_eigenfunction {x y : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Complex.I * deriv (fun t ↦ cohenKernel₂ t y) x + (x : ℂ) ^ 3 * cohenKernel₂ x y ≠
      (y : ℂ) * cohenKernel₂ x y := by
  change cohenOp₂Paper (fun t ↦ cohenKernel₂ t y) x ≠ (y : ℂ) * cohenKernel₂ x y
  rw [cohenOp₂Paper_cohenKernel₂]
  intro heq
  have hne : cohenKernel₂ x y ≠ 0 := by
    rw [cohenKernel₂_def]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hcoeff := mul_right_cancel₀ hne heq
  have hpoly : (x : ℂ) ^ 2 * ((x : ℂ) - 1) = 0 := by linear_combination hcoeff
  rcases mul_eq_zero.mp hpoly with hx2 | hx1c
  · exact hx0 (Complex.ofReal_eq_zero.mp (eq_zero_of_pow_eq_zero hx2))
  · exact hx1 (Complex.ofReal_injective (by simpa using sub_eq_zero.mp hx1c))

/-- Repaired eigenfunction identity (`paper2.tex:910` repair):
`(i ∂_x + x^2) u₂(x, y) = y u₂(x, y)`. -/
theorem cohenOp₂_cohenKernel₂ (x y : ℝ) :
    cohenOp₂ (fun t ↦ cohenKernel₂ t y) x = (y : ℂ) * cohenKernel₂ x y := by
  rw [cohenOp₂_def, (hasDerivAt_cohenKernel₂ x y).deriv]
  calc
    Complex.I * (Complex.I * ((x : ℂ) ^ 2 - y) * cohenKernel₂ x y) +
        (x : ℂ) ^ 2 * cohenKernel₂ x y
        = ((Complex.I * Complex.I) * ((x : ℂ) ^ 2 - y) + (x : ℂ) ^ 2) * cohenKernel₂ x y := by
      ring
    _ = (y : ℂ) * cohenKernel₂ x y := by rw [Complex.I_mul_I]; ring

/-- Iterated eigenfunction identity for the repaired second Cohen operator. -/
theorem iterated_cohenOp₂_cohenKernel₂ (k : ℕ) (x y : ℝ) :
    cohenOp₂^[k] (fun t ↦ cohenKernel₂ t y) x = (y : ℂ) ^ k * cohenKernel₂ x y := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cohenOp₂_def,
      show cohenOp₂^[k] (fun t ↦ cohenKernel₂ t y) =
        fun t ↦ (y : ℂ) ^ k * cohenKernel₂ t y from funext ih,
      ((hasDerivAt_cohenKernel₂ x y).const_mul ((y : ℂ) ^ k)).deriv]
    calc
      Complex.I * ((y : ℂ) ^ k * (Complex.I * ((x : ℂ) ^ 2 - y) * cohenKernel₂ x y)) +
          (x : ℂ) ^ 2 * ((y : ℂ) ^ k * cohenKernel₂ x y)
          = (y : ℂ) ^ k * ((Complex.I * Complex.I) * ((x : ℂ) ^ 2 - y) + (x : ℂ) ^ 2) *
              cohenKernel₂ x y := by ring
      _ = (y : ℂ) ^ (k + 1) * cohenKernel₂ x y := by rw [Complex.I_mul_I, pow_succ]; ring

private lemma cohen_integral_pow {K : ℝ → ℝ → ℂ} {op : (ℝ → ℂ) → ℝ → ℂ}
    {c₁ β : ℝ → ℂ} {c₂ α : ℂ}
    (hK0 : ∀ y : ℝ, K 0 y = 1) (hKnorm : ∀ x y : ℝ, ‖K x y‖ = 1)
    (hKcont : ∀ y : ℝ, Continuous fun t : ℝ ↦ K t y)
    (hKint : ∀ t : ℝ, Continuous fun y : ℝ ↦ K t y)
    (hKderiv : ∀ t y : ℝ, HasDerivAt (fun u : ℝ ↦ K u y) ((α * (y : ℂ) + β t) * K t y) t)
    (hβ : ∀ x : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Metric.ball x 1, ‖β t‖ ≤ B)
    (hop : ∀ (u : ℝ → ℂ) (x : ℝ), op u x = c₁ x * u x + c₂ * deriv u x)
    (hcancel : ∀ x y : ℝ, c₁ x + c₂ * (α * (y : ℂ) + β x) = (y : ℂ))
    {g : ℝ → ℂ} (hg : ∀ m : ℕ, Integrable (fun y : ℝ ↦ (y : ℂ) ^ m * g y)) (k : ℕ) :
    (∀ x : ℝ, op^[k] (fun t ↦ ∫ y : ℝ, K t y * g y) x =
        ∫ y : ℝ, (y : ℂ) ^ k * K x y * g y) ∧
      Tendsto (fun x : ℝ ↦ op^[k] (fun t ↦ ∫ y : ℝ, K t y * g y) x)
        (𝓝 0) (𝓝 (∫ y : ℝ, (y : ℂ) ^ k * g y)) := by
  have hint : ∀ m : ℕ, ∀ t : ℝ, Integrable (fun y : ℝ ↦ (y : ℂ) ^ m * K t y * g y) :=
    fun m t ↦ (hg m).mono
      ((((Complex.continuous_ofReal.pow m).mul (hKint t)).aestronglyMeasurable).mul
        ((hg 0).congr (.of_forall fun y ↦ by simp)).aestronglyMeasurable)
      (.of_forall fun y ↦ by rw [norm_mul, norm_mul, hKnorm t y, mul_one, norm_mul])
  have hstep : ∀ m : ℕ, ∀ x : ℝ,
      op (fun t ↦ ∫ y : ℝ, (y : ℂ) ^ m * K t y * g y) x =
        ∫ y : ℝ, (y : ℂ) ^ (m + 1) * K x y * g y := by
    intro m x
    obtain ⟨B, hB0, hBbd⟩ := hβ x
    have hball : Metric.ball x 1 ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)
    have hB_int : Integrable (fun y : ℝ ↦
        ‖α‖ * ‖(y : ℂ) ^ (m + 1) * g y‖ + B * ‖(y : ℂ) ^ m * g y‖) :=
      ((hg (m + 1)).norm.const_mul ‖α‖).add ((hg m).norm.const_mul B)
    have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun t y : ℝ ↦ (y : ℂ) ^ m * K t y * g y)
      (F' := fun t y : ℝ ↦ (α * (y : ℂ) + β t) * ((y : ℂ) ^ m * K t y * g y))
      hball (.of_forall fun t ↦ (hint m t).aestronglyMeasurable) (hint m x)
      (by
        have heq : (fun y : ℝ ↦ (α * (y : ℂ) + β x) * ((y : ℂ) ^ m * K x y * g y)) =
            fun y : ℝ ↦ α * ((y : ℂ) ^ (m + 1) * K x y * g y) +
              β x * ((y : ℂ) ^ m * K x y * g y) := by
          ext y; rw [pow_succ]; ring
        rw [heq]
        exact ((hint (m + 1) x).const_mul α).aestronglyMeasurable.add
          ((hint m x).const_mul (β x)).aestronglyMeasurable)
      (.of_forall fun y t ht ↦ by
        have hnorm : ‖α * (y : ℂ) + β t‖ ≤ ‖α‖ * |y| + B := by
          calc ‖α * (y : ℂ) + β t‖ ≤ ‖α * (y : ℂ)‖ + ‖β t‖ := norm_add_le _ _
            _ = ‖α‖ * |y| + ‖β t‖ := by simp
            _ ≤ ‖α‖ * |y| + B := by gcongr; exact hBbd t ht
        calc
          ‖(α * (y : ℂ) + β t) * ((y : ℂ) ^ m * K t y * g y)‖
              = ‖α * (y : ℂ) + β t‖ * (‖(y : ℂ) ^ m‖ * ‖g y‖) := by
            rw [norm_mul, norm_mul, norm_mul, hKnorm t y, mul_one]
          _ ≤ (‖α‖ * |y| + B) * (‖(y : ℂ) ^ m‖ * ‖g y‖) := by gcongr
          _ = ‖α‖ * ‖(y : ℂ) ^ (m + 1) * g y‖ + B * ‖(y : ℂ) ^ m * g y‖ := by
            rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              pow_succ']
            ring)
      hB_int (.of_forall fun y t _ ↦ by
        convert ((hKderiv t y).const_mul ((y : ℂ) ^ m)).mul_const (g y) using 1
        ring)
    rw [hop _ x, hd_int.2.deriv, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (.of_forall fun y ↦ ?_)
      calc
        c₁ x * ((y : ℂ) ^ m * K x y * g y) +
            c₂ * ((α * (y : ℂ) + β x) * ((y : ℂ) ^ m * K x y * g y))
            = (c₁ x + c₂ * (α * (y : ℂ) + β x)) * ((y : ℂ) ^ m * K x y * g y) := by ring
        _ = (y : ℂ) ^ (m + 1) * K x y * g y := by rw [hcancel x y, pow_succ]; ring
    · exact (hint m x).const_mul (c₁ x)
    · have heq : (fun y : ℝ ↦ c₂ * ((α * (y : ℂ) + β x) * ((y : ℂ) ^ m * K x y * g y))) =
          fun y : ℝ ↦ (c₂ * α) * ((y : ℂ) ^ (m + 1) * K x y * g y) +
            (c₂ * β x) * ((y : ℂ) ^ m * K x y * g y) := by
        ext y; rw [pow_succ]; ring
      rw [heq]
      exact ((hint (m + 1) x).const_mul (c₂ * α)).add ((hint m x).const_mul (c₂ * β x))
  have hmain : ∀ m : ℕ, ∀ x : ℝ,
      op^[m] (fun t ↦ ∫ y : ℝ, K t y * g y) x = ∫ y : ℝ, (y : ℂ) ^ m * K x y * g y := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply',
        show op^[m] (fun t ↦ ∫ y : ℝ, K t y * g y) =
          fun t ↦ ∫ y : ℝ, (y : ℂ) ^ m * K t y * g y from funext ih]
      exact hstep m x
  refine ⟨hmain k, ?_⟩
  simp_rw [hmain k]
  exact tendsto_integral_filter_of_dominated_convergence (fun y : ℝ ↦ ‖(y : ℂ) ^ k * g y‖)
    (.of_forall fun x ↦ (hint k x).aestronglyMeasurable)
    (.of_forall fun x ↦ .of_forall fun y ↦ by
      rw [norm_mul, norm_mul, hKnorm x y, mul_one, norm_mul])
    (hg k).norm
    (.of_forall fun y ↦ by
      simpa [hK0 y] using (((hKcont y).const_mul ((y : ℂ) ^ k)).mul_const (g y)).tendsto 0)

/-- Cohen symbolic integration on polynomial moments (`paper2.tex:905, 909`):
`D_x^k ∫ u₁(x, y) g(y) dy = ∫ y^k u₁(x, y) g(y) dy` and its `x → 0` limit equals
`∫ y^k g(y) dy`. -/
theorem cohenOp₁_integral_pow {g : ℝ → ℂ}
    (hg : ∀ m : ℕ, Integrable (fun y : ℝ ↦ (y : ℂ) ^ m * g y)) (k : ℕ) :
    (∀ x : ℝ, cohenOp₁^[k] (fun t ↦ ∫ y : ℝ, cohenKernel₁ t y * g y) x =
        ∫ y : ℝ, (y : ℂ) ^ k * cohenKernel₁ x y * g y) ∧
      Tendsto (fun x : ℝ ↦ cohenOp₁^[k] (fun t ↦ ∫ y : ℝ, cohenKernel₁ t y * g y) x)
        (𝓝 0) (𝓝 (∫ y : ℝ, (y : ℂ) ^ k * g y)) :=
  cohen_integral_pow (c₁ := fun x ↦ (x : ℂ)) (β := fun t ↦ -Complex.I * (t : ℂ))
    (c₂ := -Complex.I) (α := Complex.I)
    cohenKernel₁_zero_left norm_cohenKernel₁ (fun y ↦ by unfold cohenKernel₁; fun_prop)
    (fun t ↦ by unfold cohenKernel₁; fun_prop)
    (fun t y ↦ by convert hasDerivAt_cohenKernel₁ t y using 2; ring)
    (fun x ↦ ⟨|x| + 1, by positivity, fun t ht ↦ by
      have hdist : |t - x| < 1 := by simpa [Real.dist_eq] using ht
      have ht_abs : |t| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub t x]
      simpa [norm_mul] using ht_abs⟩)
    (fun u x ↦ by rw [cohenOp₁_def]; ring)
    (fun x y ↦ by
      calc (x : ℂ) + (-Complex.I) * (Complex.I * (y : ℂ) + -Complex.I * x)
          = (x : ℂ) - (Complex.I * Complex.I) * ((y : ℂ) - x) := by ring
        _ = (y : ℂ) := by rw [Complex.I_mul_I]; ring)
    hg k

/-- Cohen symbolic integration on polynomial moments for the repaired second Cohen kernel
(`paper2.tex:905, 910`). -/
theorem cohenOp₂_integral_pow {g : ℝ → ℂ}
    (hg : ∀ m : ℕ, Integrable (fun y : ℝ ↦ (y : ℂ) ^ m * g y)) (k : ℕ) :
    (∀ x : ℝ, cohenOp₂^[k] (fun t ↦ ∫ y : ℝ, cohenKernel₂ t y * g y) x =
        ∫ y : ℝ, (y : ℂ) ^ k * cohenKernel₂ x y * g y) ∧
      Tendsto (fun x : ℝ ↦ cohenOp₂^[k] (fun t ↦ ∫ y : ℝ, cohenKernel₂ t y * g y) x)
        (𝓝 0) (𝓝 (∫ y : ℝ, (y : ℂ) ^ k * g y)) :=
  cohen_integral_pow (c₁ := fun x ↦ (x : ℂ) ^ 2) (β := fun t ↦ Complex.I * (t : ℂ) ^ 2)
    (c₂ := Complex.I) (α := -Complex.I)
    cohenKernel₂_zero_left norm_cohenKernel₂ (fun y ↦ by unfold cohenKernel₂; fun_prop)
    (fun t ↦ by unfold cohenKernel₂; fun_prop)
    (fun t y ↦ by convert hasDerivAt_cohenKernel₂ t y using 2; ring)
    (fun x ↦ ⟨(|x| + 1) ^ 2, by positivity, fun t ht ↦ by
      have hdist : |t - x| < 1 := by simpa [Real.dist_eq] using ht
      have ht_abs : |t| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub t x]
      simpa using pow_le_pow_left₀ (abs_nonneg t) ht_abs 2⟩)
    (fun u x ↦ by rw [cohenOp₂_def]; ring)
    (fun x y ↦ by
      calc (x : ℂ) ^ 2 + Complex.I * (-Complex.I * (y : ℂ) + Complex.I * (x : ℂ) ^ 2)
          = (x : ℂ) ^ 2 + (Complex.I * Complex.I) * ((x : ℂ) ^ 2 - y) := by ring
        _ = (y : ℂ) := by rw [Complex.I_mul_I]; ring)
    hg k

end CohenEigenfunctions

end Papers.arxiv_2505_22896
