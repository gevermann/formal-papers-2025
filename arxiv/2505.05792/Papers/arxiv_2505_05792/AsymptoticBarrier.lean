module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "On the Stability Barrier of
   Hermite Type Discretizations of Advection Equations", arXiv:2505.05792 (v1),
   https://arxiv.org/abs/2505.05792. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable
public import Papers.arxiv_2505_05792.BinomialCosineSums
public import Papers.arxiv_2505_05792.Preliminaries
public import Papers.arxiv_2505_05792.CombinatorialReH
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Stability Barrier for Symmetric Hybrid-Variable Stencils

This module formalizes Section 3.4 (Theorem 3.3) of Xianyi Zeng,
*"On the Stability Barrier of Hermite Type Discretizations of Advection Equations"*
(`arXiv:2505.05792`, `arXiv:2505.05792v1`), establishing the large-$t$ asymptotic behavior of
$\mathrm{Re}\,H(\pi)$ on symmetric stencils $(l, r, l', r') = (t + m, t, t + m, t)$ for fixed
$m \ge 1$ and the resulting sign dichotomy for $m \equiv 1 \pmod{4}$ and $m \equiv 3 \pmod{4}$.

## Main declarations

1. **Asymptotics of even-polynomial coefficients**:
   `tendsto_mul_coeff_symmEvenPoly`.
2. **Higher even derivatives and $Z$-function asymptotics**:
   `iteratedDeriv_two_mul_symmBinomialCosSum_even`,
   `iteratedDeriv_two_mul_symmBinomialCosSum_even_pi`,
   `tendsto_orderedTupleSqDiffSum_nat`.
3. **Asymptotic limit of $\mathrm{Re}\,H(\pi)$ (Section 3.4)**:
   `tendsto_mul_choose_re_hvSymbolH_pi`.
4. **Asymptotic stability barrier (Theorem 3.3)**:
   `thm_bar_asymp_pos`, `exists_forall_re_hvSymbolH_pi_pos`, `thm_bar_asymp_neg`,
   `exists_forall_re_hvSymbolH_pi_neg`, `thm_bar_asymp`, `thm_bar_asymp_exists`.

## Source correspondence

Source file: `section_bar.tex` (Section 3.4):

- Even-polynomial coefficient asymptotics (lines 520–537): `tendsto_mul_coeff_symmEvenPoly`.
- Index sets, $Z$-functions, and higher even derivatives (lines 541–575):
  `iteratedDeriv_two_mul_symmBinomialCosSum_even`,
  `iteratedDeriv_two_mul_symmBinomialCosSum_even_pi`.
- $Z$-function asymptotic limit (lines 576–579): `tendsto_orderedTupleSqDiffSum_nat`.
- Asymptotic $\mathrm{Re}\,H(\pi)$ limit (lines 580–600): `tendsto_mul_choose_re_hvSymbolH_pi`.
- Theorem 3.3 (lines 25–28, 600–601): `thm_bar_asymp_pos`,
  `exists_forall_re_hvSymbolH_pi_pos`, `thm_bar_asymp_neg`,
  `exists_forall_re_hvSymbolH_pi_neg`, `thm_bar_asymp`, `thm_bar_asymp_exists`.
-/

@[expose] public section

open Filter Finset NumericalAnalysis Polynomial
open scoped Polynomial

namespace Papers.arxiv_2505_05792

/-! ### 1. Asymptotics of the Even-Polynomial Coefficients `q_{t, m; j}` -/

section EvenPolyAsymptotics

private noncomputable def scaledRisingPoly (t : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => scaledRisingPoly t m * (X + C (1 + ((m + 1 : ℕ) : ℝ) / t))

private lemma natDegree_risingBinomPoly_le (t m : ℕ) :
    (risingBinomPoly t m).natDegree ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [risingBinomPoly_succ]
    refine (natDegree_mul_le).trans ?_
    have h1 : (X + C ((t + m + 1 : ℕ) : ℝ) : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
    omega

private lemma natDegree_scaledRisingPoly_le (t : ℝ) (m : ℕ) :
    (scaledRisingPoly t m).natDegree ≤ m := by
  induction m with
  | zero => simp [scaledRisingPoly]
  | succ m ih =>
    rw [scaledRisingPoly]
    refine (natDegree_mul_le).trans ?_
    have h1 : (X + C (1 + ((m + 1 : ℕ) : ℝ) / t) : Polynomial ℝ).natDegree ≤ 1 := by
      compute_degree!
    omega

private lemma coeff_risingBinomPoly_eq (t m k : ℕ) (ht : 1 ≤ t) (hkm : k ≤ m) :
    (risingBinomPoly t m).coeff k =
      (t : ℝ) ^ (m - k) * (scaledRisingPoly (t : ℝ) m).coeff k := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [scaledRisingPoly]
  | succ m ih =>
    rw [risingBinomPoly_succ, scaledRisingPoly]
    rcases k with _ | k
    · simp only [mul_coeff_zero, coeff_add, coeff_X_zero, coeff_C_zero, zero_add, Nat.sub_zero]
      rw [ih 0 (Nat.zero_le m), Nat.sub_zero]
      have hlin : ((t + m + 1 : ℕ) : ℝ) =
          (t : ℝ) * (1 + ((m + 1 : ℕ) : ℝ) / (t : ℝ)) := by
        push_cast; field_simp [ht0]; ring
      rw [hlin, pow_succ]; ring
    · rw [mul_add, coeff_add, coeff_mul_X, coeff_mul_C,
        mul_add (scaledRisingPoly (t : ℝ) m), coeff_add, coeff_mul_X, coeff_mul_C,
        ih k (by omega)]
      rcases eq_or_lt_of_le (by omega : k ≤ m) with rfl | hk1m
      · have h1 : (risingBinomPoly t k).coeff (k + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt ((natDegree_risingBinomPoly_le t k).trans_lt (by omega))
        have h2 : (scaledRisingPoly (t : ℝ) k).coeff (k + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt
            ((natDegree_scaledRisingPoly_le (t : ℝ) k).trans_lt (by omega))
        simp [h1, h2]
      · rw [ih (k + 1) hk1m]
        have hsub1 : m - k = (m + 1) - (k + 1) := by omega
        have hsub2 : m - (k + 1) + 1 = (m + 1) - (k + 1) := by omega
        have hlin : ((t + m + 1 : ℕ) : ℝ) =
            (t : ℝ) * (1 + ((m + 1 : ℕ) : ℝ) / (t : ℝ)) := by
          push_cast; field_simp [ht0]; ring
        have hpow : (t : ℝ) ^ (m - (k + 1)) * (t : ℝ) = (t : ℝ) ^ ((m + 1) - (k + 1)) := by
          rw [← pow_succ, hsub2]
        rw [hsub1, hlin]
        linear_combination
          (scaledRisingPoly (t : ℝ) m).coeff (k + 1) *
            (1 + ((m + 1 : ℕ) : ℝ) / (t : ℝ)) * hpow

private lemma tendsto_coeff_scaledRisingPoly (m k : ℕ) :
    Tendsto (fun t : ℝ ↦ (scaledRisingPoly t m).coeff k) atTop (nhds (m.choose k : ℝ)) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [scaledRisingPoly]
    | succ k => simp [scaledRisingPoly, Polynomial.coeff_one]
  | succ m ih =>
    simp_rw [scaledRisingPoly]
    have hdiv : Tendsto (fun t : ℝ ↦ 1 + ((m + 1 : ℕ) : ℝ) / t) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hdiv
    cases k with
    | zero =>
      simp only [mul_coeff_zero, coeff_add, coeff_X_zero, coeff_C_zero, zero_add,
        Nat.choose_zero_right, Nat.cast_one]
      simpa using (ih 0).mul hdiv
    | succ k =>
      have hcoeff : ∀ t : ℝ,
          (scaledRisingPoly t m * (X + C (1 + ((m + 1 : ℕ) : ℝ) / t))).coeff (k + 1) =
            (scaledRisingPoly t m).coeff k +
              (scaledRisingPoly t m).coeff (k + 1) * (1 + ((m + 1 : ℕ) : ℝ) / t) := fun t ↦ by
        rw [mul_add, coeff_add, coeff_mul_X, coeff_mul_C]
      simp_rw [hcoeff]
      have hsum := (ih k).add ((ih (k + 1)).mul hdiv)
      have hch : (m.choose k : ℝ) + (m.choose (k + 1) : ℝ) * 1 =
          ((m + 1).choose (k + 1) : ℝ) := by
        exact_mod_cast (by simpa using (Nat.choose_succ_succ m k).symm)
      rwa [hch] at hsum

private lemma tendsto_factorial_add_div_factorial_mul_pow (a b k : ℕ) :
    Tendsto
      (fun t : ℕ ↦
        ((a * t + b + k).factorial : ℝ) / (((a * t + b).factorial : ℝ) * (t : ℝ) ^ k))
      atTop (nhds ((a : ℝ) ^ k)) := by
  induction k with
  | zero =>
    have hev : (fun t : ℕ ↦
        ((a * t + b + 0).factorial : ℝ) /
          (((a * t + b).factorial : ℝ) * (t : ℝ) ^ 0)) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).congr' hev.symm
  | succ k ih =>
    have hdiv : Tendsto (fun t : ℕ ↦ (a : ℝ) + ((b + k + 1 : ℕ) : ℝ) / (t : ℝ))
        atTop (nhds ((a : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hdiv
    have hev : (fun t : ℕ ↦
        ((a * t + b + (k + 1)).factorial : ℝ) /
          (((a * t + b).factorial : ℝ) * (t : ℝ) ^ (k + 1))) =ᶠ[atTop]
        fun t : ℕ ↦
          (((a * t + b + k).factorial : ℝ) / (((a * t + b).factorial : ℝ) * (t : ℝ) ^ k)) *
            ((a : ℝ) + ((b + k + 1 : ℕ) : ℝ) / (t : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf0 : ((a * t + b).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac : ((a * t + b + (k + 1)).factorial : ℝ) =
          ((a * t + b + k + 1 : ℕ) : ℝ) * ((a * t + b + k).factorial : ℝ) := by
        rw [show a * t + b + (k + 1) = (a * t + b + k) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      rw [hfac, pow_succ]; push_cast; field_simp [ht0, hf0]; ring
    simpa [pow_succ] using (ih.mul hdiv).congr' hev.symm

private lemma tendsto_factorial_mul_pow_div_factorial_add (m : ℕ) :
    Tendsto (fun t : ℕ ↦ ((t.factorial : ℝ) * (t : ℝ) ^ m) / ((t + m).factorial : ℝ))
      atTop (nhds (1 : ℝ)) := by
  have h := (tendsto_factorial_add_div_factorial_mul_pow 1 0 m).inv₀ (by simp)
  rw [show ((1 : ℕ) : ℝ) ^ m = 1 by simp, inv_one] at h
  exact h.congr fun t ↦ by simp only [one_mul, Nat.add_zero, inv_div]

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma coeff_two_mul_symmEvenPoly (t m j : ℕ) (hj : j < m) :
    (symmEvenPoly t m).coeff (2 * j) =
      2 * ((t.factorial : ℝ) / ((t + m).factorial : ℝ)) ^ 2 *
        (risingBinomPoly t m ^ 2).coeff (2 * j + 1) := by
  rw [symmEvenPoly_def, coeff_C_mul, oddPartEvenPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]; ring
  · intro i _ hij; simp [show ¬(2 * j = 2 * i) by omega]
  · intro hj_mem; exact absurd (Finset.mem_range.mpr (by omega)) hj_mem

/-- Asymptotic limit of the rescaled even-polynomial coefficient $t^{2j + 1} q_{t, m; j}$
for $0 \le j < m$:
$\lim_{t \to \infty} t^{2j + 1} [E_{t, m}]_{2j} = 2 \binom{2m}{2j + 1}$. -/
theorem tendsto_mul_coeff_symmEvenPoly (m j : ℕ) (hj : j < m) :
    Filter.Tendsto
      (fun t : ℕ ↦ (t : ℝ) ^ (2 * j + 1) * (symmEvenPoly t m).coeff (2 * j))
      Filter.atTop (nhds (2 * ((2 * m).choose (2 * j + 1) : ℝ))) := by
  have hev : (fun t : ℕ ↦ (t : ℝ) ^ (2 * j + 1) * (symmEvenPoly t m).coeff (2 * j)) =ᶠ[atTop]
      fun t : ℕ ↦
        2 * (((t.factorial : ℝ) * (t : ℝ) ^ m) / ((t + m).factorial : ℝ)) ^ 2 *
          ∑ i ∈ Finset.range (2 * j + 2),
            (scaledRisingPoly (t : ℝ) m).coeff i *
              (scaledRisingPoly (t : ℝ) m).coeff (2 * j + 1 - i) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [coeff_two_mul_symmEvenPoly t m j hj, sq (risingBinomPoly t m), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
      show 2 * j + 1 + 1 = 2 * j + 2 by omega]
    dsimp only
    have hterm : ∀ i ∈ Finset.range (2 * j + 2),
        (t : ℝ) ^ (2 * j + 1) *
          ((risingBinomPoly t m).coeff i * (risingBinomPoly t m).coeff (2 * j + 1 - i)) =
        (t : ℝ) ^ (2 * m) *
          ((scaledRisingPoly (t : ℝ) m).coeff i *
            (scaledRisingPoly (t : ℝ) m).coeff (2 * j + 1 - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases him : i ≤ m
      · by_cases hjim : 2 * j + 1 - i ≤ m
        · rw [coeff_risingBinomPoly_eq t m i ht him,
            coeff_risingBinomPoly_eq t m (2 * j + 1 - i) ht hjim]
          have hexp : (2 * j + 1) + (m - i) + (m - (2 * j + 1 - i)) = 2 * m := by omega
          have hpow : (t : ℝ) ^ (2 * j + 1) *
              ((t : ℝ) ^ (m - i) * (t : ℝ) ^ (m - (2 * j + 1 - i))) = (t : ℝ) ^ (2 * m) := by
            rw [← mul_assoc, ← pow_add, ← pow_add, hexp]
          linear_combination
            ((scaledRisingPoly (t : ℝ) m).coeff i *
              (scaledRisingPoly (t : ℝ) m).coeff (2 * j + 1 - i)) * hpow
        · have h1 : (risingBinomPoly t m).coeff (2 * j + 1 - i) = 0 :=
            coeff_eq_zero_of_natDegree_lt ((natDegree_risingBinomPoly_le t m).trans_lt (by omega))
          have h2 : (scaledRisingPoly (t : ℝ) m).coeff (2 * j + 1 - i) = 0 :=
            coeff_eq_zero_of_natDegree_lt
              ((natDegree_scaledRisingPoly_le (t : ℝ) m).trans_lt (by omega))
          simp [h1, h2]
      · have h1 : (risingBinomPoly t m).coeff i = 0 :=
          coeff_eq_zero_of_natDegree_lt ((natDegree_risingBinomPoly_le t m).trans_lt (by omega))
        have h2 : (scaledRisingPoly (t : ℝ) m).coeff i = 0 :=
          coeff_eq_zero_of_natDegree_lt
            ((natDegree_scaledRisingPoly_le (t : ℝ) m).trans_lt (by omega))
        simp [h1, h2]
    have hpow2m : (t : ℝ) ^ (2 * m) = ((t : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [← mul_assoc, Finset.mul_sum]
    have hsum_eq : (∑ i ∈ Finset.range (2 * j + 2),
        ((t : ℝ) ^ (2 * j + 1) * (2 * ((t.factorial : ℝ) / ((t + m).factorial : ℝ)) ^ 2)) *
          ((risingBinomPoly t m).coeff i * (risingBinomPoly t m).coeff (2 * j + 1 - i))) =
        ∑ i ∈ Finset.range (2 * j + 2),
          (2 * (((t.factorial : ℝ) * (t : ℝ) ^ m) / ((t + m).factorial : ℝ)) ^ 2) *
            ((scaledRisingPoly (t : ℝ) m).coeff i *
              (scaledRisingPoly (t : ℝ) m).coeff (2 * j + 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_assoc, mul_left_comm, hterm i hi, hpow2m]; ring
    rw [hsum_eq, ← Finset.mul_sum]
  have hfac : Tendsto
      (fun t : ℕ ↦ 2 * (((t.factorial : ℝ) * (t : ℝ) ^ m) / ((t + m).factorial : ℝ)) ^ 2)
      atTop (nhds (2 * (1 : ℝ) ^ 2)) :=
    tendsto_const_nhds.mul ((tendsto_factorial_mul_pow_div_factorial_add m).pow 2)
  have hsum : Tendsto
      (fun t : ℕ ↦ ∑ i ∈ Finset.range (2 * j + 2),
        (scaledRisingPoly (t : ℝ) m).coeff i *
          (scaledRisingPoly (t : ℝ) m).coeff (2 * j + 1 - i))
      atTop
      (nhds (∑ i ∈ Finset.range (2 * j + 2),
        (m.choose i : ℝ) * (m.choose (2 * j + 1 - i) : ℝ))) := by
    refine tendsto_finset_sum (Finset.range (2 * j + 2)) _ _ fun i _ ↦ ?_
    exact ((tendsto_coeff_scaledRisingPoly m i).comp tendsto_natCast_atTop_atTop).mul
      ((tendsto_coeff_scaledRisingPoly m (2 * j + 1 - i)).comp tendsto_natCast_atTop_atTop)
  have hvand : (∑ i ∈ Finset.range (2 * j + 2),
      (m.choose i : ℝ) * (m.choose (2 * j + 1 - i) : ℝ)) =
      ((2 * m).choose (2 * j + 1) : ℝ) := by
    have hn : (m + m).choose (2 * j + 1) =
        ∑ i ∈ Finset.range (2 * j + 2), m.choose i * m.choose (2 * j + 1 - i) := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [show m + m = 2 * m by omega] at hn
    exact_mod_cast hn.symm
  rw [hvand] at hsum
  have hlim := hfac.mul hsum
  rw [one_pow, mul_one] at hlim
  exact hlim.congr' hev.symm

end EvenPolyAsymptotics

/-! ### 2. Higher Even Derivatives and `Z`-Function Asymptotics -/

section HigherDerivativesAndZ

private lemma descFactorial_eq_factorial_div_cast (m k : ℕ) (hkm : k ≤ m) :
    (m.descFactorial k : ℝ) = (m.factorial : ℝ) / ((m - k).factorial : ℝ) := by
  induction k with
  | zero => simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega)]
    have hfac : ((m - k).factorial : ℝ) =
        ((m - k : ℕ) : ℝ) * ((m - (k + 1)).factorial : ℝ) := by
      rw [show m - k = (m - (k + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have h1 : ((m - (k + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac, Nat.cast_sub (by omega)]
    field_simp [h1, h2]
    exact div_self (sub_ne_zero.mpr (Nat.cast_injective.ne (by omega)))

/-- Factorial-ratio form of the $2j$-th derivative of the symmetric binomial cosine sum
$C_{2n, n}(\theta)$ for $j \le n$:
$\frac{d^{2j}}{d\theta^{2j}} C_{2n, n}(\theta) =
\sum_{k=0}^j (-1)^k \left(\frac{(2n)!}{(2n - j + k)!}\right)^2
W_{j - k, k}(n) C_{2n - j + k, n - j + k}(\theta)$. -/
theorem iteratedDeriv_two_mul_symmBinomialCosSum_even (n j : ℕ) (hjn : j ≤ n) (θ : ℝ) :
    iteratedDeriv (2 * j) (symmBinomialCosSum (2 * n) n) θ =
      ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k *
          (((2 * n).factorial : ℝ) / ((2 * n - (j - k)).factorial : ℝ)) ^ 2 *
          orderedTupleSqDiffSum (j - k) k n *
          symmBinomialCosSum (2 * n - (j - k)) (n - (j - k)) θ := by
  rw [iteratedDeriv_two_mul_symmBinomialCosSum (2 * n) n j hjn θ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [descFactorial_eq_factorial_div_cast (2 * n) (j - k) (by omega)]

/-- Evaluation of $\frac{d^{2j}}{d\theta^{2j}} C_{2n, n}(\pi)$ for $j \le n$:
$\frac{d^{2j}}{d\theta^{2j}} C_{2n, n}(\pi) =
\sum_{k=0}^j (-1)^k \left(\frac{(2n)!}{(2n - j + k)!}\right)^2
W_{j - k, k}(n) \binom{2n - j + k}{n - j + k}$. -/
theorem iteratedDeriv_two_mul_symmBinomialCosSum_even_pi (n j : ℕ) (hjn : j ≤ n) :
    iteratedDeriv (2 * j) (symmBinomialCosSum (2 * n) n) Real.pi =
      ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k *
          (((2 * n).factorial : ℝ) / ((2 * n - (j - k)).factorial : ℝ)) ^ 2 *
          orderedTupleSqDiffSum (j - k) k n *
          ((2 * n - (j - k)).choose (n - (j - k)) : ℝ) := by
  rw [iteratedDeriv_two_mul_symmBinomialCosSum_even n j hjn Real.pi]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [symmBinomialCosSum_at_pi]

/-- Natural-number polynomial-growth limit for the ordered-tuple square-distance sum
$W_{j - k, k}(t + m)$ when $k \le j$:
$\lim_{t \to \infty} t^{-2k} W_{j - k, k}(t + m) = \binom{j}{k}$. -/
theorem tendsto_orderedTupleSqDiffSum_nat (j k m : ℕ) (hkj : k ≤ j) :
    Filter.Tendsto
      (fun t : ℕ ↦ orderedTupleSqDiffSum (j - k) k (t + m) / (t : ℝ) ^ (2 * k))
      Filter.atTop (nhds (j.choose k : ℝ)) :=
  (tendsto_orderedTupleSqDiffSum_div_pow j k hkj (m : ℝ)).comp tendsto_natCast_atTop_atTop

end HigherDerivativesAndZ

/-! ### 3. Asymptotic Formula for `Re H(π)` on `(t + m, t, t + m, t)` -/

section ReHAsymptotics

private lemma tendsto_descFactorial_div_pow (a m k : ℕ) (hkm : k ≤ a * m) :
    Tendsto (fun t : ℕ ↦ ((a * t + a * m).descFactorial k : ℝ) / (t : ℝ) ^ k)
      atTop (nhds ((a : ℝ) ^ k)) := by
  have h := tendsto_factorial_add_div_factorial_mul_pow a (a * m - k) k
  refine h.congr fun t ↦ ?_
  rw [descFactorial_eq_factorial_div_cast (a * t + a * m) k (by omega),
    show a * t + a * m - k = a * t + (a * m - k) by omega,
    show a * t + (a * m - k) + k = a * t + a * m by omega, div_div]

private lemma choose_sub_mul_descFactorial (n k : ℕ) (hkn : k ≤ n) :
    (2 * n - k).choose (n - k) * (2 * n).descFactorial k =
      (2 * n).choose n * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ n := by omega
    have hch := Nat.add_one_mul_choose_eq (2 * n - (k + 1)) (n - (k + 1))
    rw [show (2 * n - (k + 1)) + 1 = 2 * n - k by omega,
      show (n - (k + 1)) + 1 = n - k by omega] at hch
    calc (2 * n - (k + 1)).choose (n - (k + 1)) * (2 * n).descFactorial (k + 1)
        = ((2 * n - k) * (2 * n - (k + 1)).choose (n - (k + 1))) *
            (2 * n).descFactorial k := by rw [Nat.descFactorial_succ]; ring
      _ = ((2 * n - k).choose (n - k) * (n - k)) * (2 * n).descFactorial k := by rw [hch]
      _ = ((2 * n - k).choose (n - k) * (2 * n).descFactorial k) * (n - k) := by ring
      _ = ((2 * n).choose n * n.descFactorial k) * (n - k) := by rw [ih hk]
      _ = (2 * n).choose n * ((n - k) * n.descFactorial k) := by ring
      _ = (2 * n).choose n * n.descFactorial (k + 1) := by rw [← Nat.descFactorial_succ]

private lemma mul_choose_re_hvSymbolH_pi_eq (t m : ℕ) (hm : 1 ≤ m) (ht : 1 ≤ t) :
    ((2 * t + 2 * m).choose (t + m) : ℝ) * (t : ℝ) *
        (hvSymbolH (t + m) t (t + m) t Real.pi).re =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k *
          (((2 * t + 2 * m).descFactorial k : ℝ) / (t : ℝ) ^ k) *
          (((t + m).descFactorial k : ℝ) / (t : ℝ) ^ k) *
          ((t : ℝ) ^ (2 * j + 1) * (symmEvenPoly t m).coeff (2 * j)) *
          (orderedTupleSqDiffSum k (j - k) (t + m) / (t : ℝ) ^ (2 * (j - k))) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : ((2 * (t + m)).choose (t + m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [re_hvSymbolH_even_even t hm Real.pi, show 2 * t + 2 * m = 2 * (t + m) by omega]
  have hj_eq : ∀ j ∈ Finset.range m,
      ((2 * (t + m)).choose (t + m) : ℝ) * (t : ℝ) *
        ((((2 * (t + m)).choose (t + m) : ℝ) ^ 2)⁻¹ *
          ((-1 : ℝ) ^ j * (symmEvenPoly t m).coeff (2 * j) *
            iteratedDeriv (2 * j) (symmBinomialCosSum (2 * (t + m)) (t + m)) Real.pi)) =
      ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k *
          (((2 * (t + m)).descFactorial k : ℝ) / (t : ℝ) ^ k) *
          (((t + m).descFactorial k : ℝ) / (t : ℝ) ^ k) *
          ((t : ℝ) ^ (2 * j + 1) * (symmEvenPoly t m).coeff (2 * j)) *
          (orderedTupleSqDiffSum k (j - k) (t + m) / (t : ℝ) ^ (2 * (j - k))) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [iteratedDeriv_two_mul_symmBinomialCosSum (2 * (t + m)) (t + m) j (by omega) Real.pi]
    have hrefl : (∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k * (((2 * (t + m)).descFactorial (j - k) : ℕ) : ℝ) ^ 2 *
          orderedTupleSqDiffSum (j - k) k ((t + m : ℕ) : ℝ) *
          symmBinomialCosSum (2 * (t + m) - (j - k)) ((t + m) - (j - k)) Real.pi) =
        ∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (j - k) * (((2 * (t + m)).descFactorial k : ℕ) : ℝ) ^ 2 *
            orderedTupleSqDiffSum k (j - k) (t + m) *
            ((2 * (t + m) - k).choose ((t + m) - k) : ℝ) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show j + 1 - 1 - k = j - k by omega, show j - (j - k) = k by omega,
        symmBinomialCosSum_at_pi, Nat.cast_add]
    rw [hrefl, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hneg1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - k) = (-1 : ℝ) ^ k := by
      have hj_split : (-1 : ℝ) ^ j = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (j - k) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hsq : (-1 : ℝ) ^ (j - k) * (-1 : ℝ) ^ (j - k) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (-1 : ℝ) ^ (j - k) * hj_split + (-1 : ℝ) ^ k * hsq
    let F : ℝ := ((2 * (t + m)).choose (t + m) : ℝ)
    let D : ℝ := ((2 * (t + m)).descFactorial k : ℝ)
    let E : ℝ := ((t + m).descFactorial k : ℝ)
    let Q : ℝ := (symmEvenPoly t m).coeff (2 * j)
    let Z : ℝ := orderedTupleSqDiffSum k (j - k) (t + m)
    have hch_rel : ((2 * (t + m) - k).choose ((t + m) - k) : ℝ) * D = F * E := by
      dsimp only [F, D, E]
      exact_mod_cast choose_sub_mul_descFactorial (t + m) k (by omega)
    have hpow_t : (t : ℝ) ^ (2 * j + 1) =
        (t : ℝ) * ((t : ℝ) ^ k * (t : ℝ) ^ k * (t : ℝ) ^ (2 * (j - k))) := by
      have hexp : 2 * j + 1 = 1 + (k + k + 2 * (j - k)) := by omega
      rw [hexp, pow_add, pow_one, pow_add, pow_add]
    have hcancel : F * (F ^ 2)⁻¹ * (D * (F * E)) = D * E := by
      dsimp only [F]; field_simp [hch_ne]
    have hmid : F * (t : ℝ) * ((F ^ 2)⁻¹ * ((-1 : ℝ) ^ j * Q *
        ((-1 : ℝ) ^ (j - k) * D ^ 2 * Z * ((2 * (t + m) - k).choose ((t + m) - k) : ℝ)))) =
        (-1 : ℝ) ^ k * (D * E) * (t : ℝ) * Q * Z := by
      have hre : F * (t : ℝ) * ((F ^ 2)⁻¹ * ((-1 : ℝ) ^ j * Q *
          ((-1 : ℝ) ^ (j - k) * D ^ 2 * Z * ((2 * (t + m) - k).choose ((t + m) - k) : ℝ)))) =
          ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - k)) *
            (F * (F ^ 2)⁻¹ * (D * (((2 * (t + m) - k).choose ((t + m) - k) : ℝ) * D))) *
            (t : ℝ) * Q * Z := by ring
      rw [hre, hneg1, hch_rel, hcancel]
    change F * (t : ℝ) * ((F ^ 2)⁻¹ * ((-1 : ℝ) ^ j * Q *
      ((-1 : ℝ) ^ (j - k) * D ^ 2 * Z * ((2 * (t + m) - k).choose ((t + m) - k) : ℝ)))) =
      (-1 : ℝ) ^ k * (D / (t : ℝ) ^ k) * (E / (t : ℝ) ^ k) *
        ((t : ℝ) ^ (2 * j + 1) * Q) * (Z / (t : ℝ) ^ (2 * (j - k)))
    rw [hmid, hpow_t]
    field_simp [pow_ne_zero k ht0, pow_ne_zero (2 * (j - k)) ht0]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hj_eq

private lemma sum_range_two_mul_add_one_of_even_eq_zero (f : ℕ → ℝ)
    (hf : ∀ j : ℕ, f (2 * j) = 0) (m : ℕ) :
    ∑ r ∈ Finset.range (2 * m + 1), f r = ∑ j ∈ Finset.range m, f (2 * j + 1) := by
  induction m with
  | zero => simp [hf 0]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hf (m + 1), add_zero,
      Finset.sum_range_succ]

private lemma two_mul_sum_alternating_choose_odd (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * ((2 * m).choose (2 * j + 1) : ℝ) =
      2 ^ (m + 1) * Real.sin ((m : ℝ) * Real.pi / 2) := by
  have hI_even : ∀ j : ℕ, Complex.I ^ (2 * j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := fun j ↦ by
    rw [pow_mul, Complex.I_sq]; norm_cast
  have hI_odd : ∀ j : ℕ,
      Complex.I ^ (2 * j + 1) = (((-1 : ℝ) ^ j : ℝ) : ℂ) * Complex.I := fun j ↦ by
    rw [pow_succ, hI_even]
  have him_sum : ((1 + Complex.I) ^ (2 * m)).im =
      ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * ((2 * m).choose (2 * j + 1) : ℝ) := by
    have hbin : (1 + Complex.I) ^ (2 * m) =
        ∑ r ∈ Finset.range (2 * m + 1), ((2 * m).choose r : ℂ) * Complex.I ^ r := by
      rw [add_comm 1 Complex.I, add_pow]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
    rw [hbin, Complex.im_sum]
    have hsplit := sum_range_two_mul_add_one_of_even_eq_zero
      (fun r ↦ (((2 * m).choose r : ℂ) * Complex.I ^ r).im)
      (fun j ↦ by
        rw [hI_even, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_im]) m
    rw [hsplit]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hI_odd, ← Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.mul_I_im, Complex.ofReal_re]
    ring
  have him_polar : ((1 + Complex.I) ^ (2 * m)).im =
      2 ^ m * Real.sin ((m : ℝ) * Real.pi / 2) := by
    have hsq : (1 + Complex.I) ^ 2 = (2 : ℂ) * Complex.I := by linear_combination Complex.I_sq
    have hI_exp : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]; simp
    have hIm : Complex.I ^ m =
        (Real.cos ((m : ℝ) * Real.pi / 2) : ℂ) +
          (Real.sin ((m : ℝ) * Real.pi / 2) : ℂ) * Complex.I := by
      conv_lhs => rw [hI_exp, ← Complex.exp_nat_mul]
      rw [show (m : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          (((m : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have hpow : (1 + Complex.I) ^ (2 * m) =
        ((2 ^ m * Real.cos ((m : ℝ) * Real.pi / 2) : ℝ) : ℂ) +
          ((2 ^ m * Real.sin ((m : ℝ) * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      rw [pow_mul, hsq, mul_pow, hIm]; push_cast; ring
    rw [hpow, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im, Complex.ofReal_re]
  rw [← him_sum, him_polar, pow_succ']; ring

/-- Asymptotic limit of $\binom{2t + 2m}{t + m} \cdot t \cdot \mathrm{Re}\,H(\pi)$ on the
symmetric stencil $(t + m, t, t + m, t)$ for fixed $m \ge 1$ as $t \to \infty$:
$\lim_{t \to \infty} \binom{2t + 2m}{t + m} t\,\mathrm{Re}\,H(\pi) =
2^{m + 1} \sin\left(\frac{m \pi}{2}\right)$. -/
theorem tendsto_mul_choose_re_hvSymbolH_pi (m : ℕ) (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun t : ℕ ↦
        ((2 * t + 2 * m).choose (t + m) : ℝ) * (t : ℝ) *
          (hvSymbolH (t + m) t (t + m) t Real.pi).re)
      Filter.atTop (nhds (2 ^ (m + 1) * Real.sin ((m : ℝ) * Real.pi / 2))) := by
  have hev : (fun t : ℕ ↦
      ((2 * t + 2 * m).choose (t + m) : ℝ) * (t : ℝ) *
        (hvSymbolH (t + m) t (t + m) t Real.pi).re) =ᶠ[atTop]
      fun t : ℕ ↦
        ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ k *
            (((2 * t + 2 * m).descFactorial k : ℝ) / (t : ℝ) ^ k) *
            (((t + m).descFactorial k : ℝ) / (t : ℝ) ^ k) *
            ((t : ℝ) ^ (2 * j + 1) * (symmEvenPoly t m).coeff (2 * j)) *
            (orderedTupleSqDiffSum k (j - k) (t + m) / (t : ℝ) ^ (2 * (j - k))) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact mul_choose_re_hvSymbolH_pi_eq t m hm ht
  have hlim : Tendsto
      (fun t : ℕ ↦
        ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ k *
            (((2 * t + 2 * m).descFactorial k : ℝ) / (t : ℝ) ^ k) *
            (((t + m).descFactorial k : ℝ) / (t : ℝ) ^ k) *
            ((t : ℝ) ^ (2 * j + 1) * (symmEvenPoly t m).coeff (2 * j)) *
            (orderedTupleSqDiffSum k (j - k) (t + m) / (t : ℝ) ^ (2 * (j - k))))
      atTop
      (nhds (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k * (2 : ℝ) ^ k * (1 : ℝ) ^ k *
          (2 * ((2 * m).choose (2 * j + 1) : ℝ)) * (j.choose k : ℝ))) := by
    refine tendsto_finset_sum (Finset.range m) _ _ fun j hj ↦
      tendsto_finset_sum (Finset.range (j + 1)) _ _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hj hk
    have h1 := tendsto_descFactorial_div_pow 2 m k (by omega)
    have h2 := tendsto_descFactorial_div_pow 1 m k (by omega)
    simp only [one_mul, Nat.cast_one] at h2
    have h3 := tendsto_mul_coeff_symmEvenPoly m j hj
    have h4 := tendsto_orderedTupleSqDiffSum_nat j (j - k) m (by omega)
    rw [show j - (j - k) = k by omega, Nat.choose_symm (by omega)] at h4
    exact (((tendsto_const_nhds.mul h1).mul h2).mul h3).mul h4
  have hsum_eq : (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ k * (2 : ℝ) ^ k * (1 : ℝ) ^ k *
        (2 * ((2 * m).choose (2 * j + 1) : ℝ)) * (j.choose k : ℝ)) =
      2 ^ (m + 1) * Real.sin ((m : ℝ) * Real.pi / 2) := by
    rw [← two_mul_sum_alternating_choose_odd m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbin : ∑ k ∈ Finset.range (j + 1),
        (-2 : ℝ) ^ k * (1 : ℝ) ^ (j - k) * (j.choose k : ℝ) = (-1 : ℝ) ^ j := by
      rw [← add_pow (-2 : ℝ) (1 : ℝ) j]; norm_num
    have hterm : (∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k * (2 : ℝ) ^ k * (1 : ℝ) ^ k *
          (2 * ((2 * m).choose (2 * j + 1) : ℝ)) * (j.choose k : ℝ)) =
        2 * ((2 * m).choose (2 * j + 1) : ℝ) *
          ∑ k ∈ Finset.range (j + 1),
            (-2 : ℝ) ^ k * (1 : ℝ) ^ (j - k) * (j.choose k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (-2 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
      simp only [one_pow, mul_one]; ring
    rw [hterm, hbin]; ring
  rw [hsum_eq] at hlim
  exact hlim.congr' hev.symm

end ReHAsymptotics

/-! ### 4. Asymptotic Stability Barrier (`thm:bar_asymp`) -/

section AsymptoticBarrier

private lemma sin_nat_mul_pi_div_two_of_mod_four_eq_one {m : ℕ} (hm : m % 4 = 1) :
    Real.sin ((m : ℝ) * Real.pi / 2) = 1 := by
  have hm_eq : 4 * (m / 4) + 1 = m := by omega
  have harg : (m : ℝ) * Real.pi / 2 = Real.pi / 2 + ((m / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
    have hcast : (m : ℝ) = 4 * ((m / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast hm_eq.symm
    rw [hcast]; ring
  rw [harg, Real.sin_periodic.nat_mul (m / 4) (Real.pi / 2), Real.sin_pi_div_two]

private lemma sin_nat_mul_pi_div_two_of_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    Real.sin ((m : ℝ) * Real.pi / 2) = -1 := by
  have hm_eq : 4 * (m / 4) + 3 = m := by omega
  have harg : (m : ℝ) * Real.pi / 2 =
      -(Real.pi / 2) + ((m / 4 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    have hcast : (m : ℝ) = 4 * ((m / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hm_eq.symm
    rw [hcast]; push_cast; ring
  rw [harg, Real.sin_periodic.nat_mul (m / 4 + 1) (-(Real.pi / 2)),
    Real.sin_neg, Real.sin_pi_div_two]

/-- Positive-sign branch of the asymptotic stability barrier: for fixed $m \equiv 1 \pmod{4}$,
$\mathrm{Re}\,H(\pi) > 0$ on $(t + m, t, t + m, t)$ for all sufficiently large $t$. -/
theorem thm_bar_asymp_pos {m : ℕ} (hm : m % 4 = 1) :
    ∀ᶠ t : ℕ in Filter.atTop, 0 < (hvSymbolH (t + m) t (t + m) t Real.pi).re := by
  have hm1 : 1 ≤ m := by omega
  have ht := tendsto_mul_choose_re_hvSymbolH_pi m hm1
  rw [sin_nat_mul_pi_div_two_of_mod_four_eq_one hm, mul_one] at ht
  have hev_pos := (tendsto_order.1 ht).1 0 (by positivity)
  filter_upwards [hev_pos, eventually_ge_atTop 1] with t ht_prod ht1
  have hfac_pos : 0 < ((2 * t + 2 * m).choose (t + m) : ℝ) * (t : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (by omega))
  exact pos_of_mul_pos_right ht_prod hfac_pos.le

/-- Explicit threshold form of the positive-sign asymptotic barrier: for fixed
$m \equiv 1 \pmod{4}$, there exists $T \in \mathbb{N}$ such that $\mathrm{Re}\,H(\pi) > 0$
on $(t + m, t, t + m, t)$ for all $t \ge T$. -/
theorem exists_forall_re_hvSymbolH_pi_pos {m : ℕ} (hm : m % 4 = 1) :
    ∃ T : ℕ, ∀ t ≥ T, 0 < (hvSymbolH (t + m) t (t + m) t Real.pi).re :=
  Filter.eventually_atTop.mp (thm_bar_asymp_pos hm)

/-- Negative-sign and instability branch of the asymptotic stability barrier: for fixed
$m \equiv 3 \pmod{4}$, $\mathrm{Re}\,H(\pi) < 0$ and the semi-discretized HV method on
$(t + m, t, t + m, t)$ is unstable for all sufficiently large $t$. -/
theorem thm_bar_asymp_neg {m : ℕ} (hm : m % 4 = 3) :
    ∀ᶠ t : ℕ in Filter.atTop,
      (hvSymbolH (t + m) t (t + m) t Real.pi).re < 0 ∧
        ¬ IsHvStable (t + m) t (t + m) t := by
  have hm1 : 1 ≤ m := by omega
  have ht := tendsto_mul_choose_re_hvSymbolH_pi m hm1
  rw [sin_nat_mul_pi_div_two_of_mod_four_eq_three hm, mul_neg_one] at ht
  have hneg_lim : -(2 : ℝ) ^ (m + 1) < 0 := neg_lt_zero.mpr (by positivity)
  have hev_neg := (tendsto_order.1 ht).2 0 hneg_lim
  filter_upwards [hev_neg, eventually_ge_atTop 1] with t ht_prod ht1
  have hfac_pos : 0 < ((2 * t + 2 * m).choose (t + m) : ℝ) * (t : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (by omega))
  have hre_neg : (hvSymbolH (t + m) t (t + m) t Real.pi).re < 0 :=
    neg_of_mul_neg_right ht_prod hfac_pos.le
  exact ⟨hre_neg, (not_isHvStable_of_re_H_pi_neg (t + m) t (t + m) t hre_neg).1⟩

/-- Explicit threshold form of the negative-sign asymptotic barrier: for fixed
$m \equiv 3 \pmod{4}$, there exists $T \in \mathbb{N}$ such that $\mathrm{Re}\,H(\pi) < 0$
and the semi-discretized HV method on $(t + m, t, t + m, t)$ is unstable for all $t \ge T$. -/
theorem exists_forall_re_hvSymbolH_pi_neg {m : ℕ} (hm : m % 4 = 3) :
    ∃ T : ℕ, ∀ t ≥ T,
      (hvSymbolH (t + m) t (t + m) t Real.pi).re < 0 ∧
        ¬ IsHvStable (t + m) t (t + m) t :=
  Filter.eventually_atTop.mp (thm_bar_asymp_neg hm)

/-- **Asymptotic Stability Barrier**: for fixed $m \in \mathbb{N}$ on the symmetric
stencil $(t + m, t, t + m, t)$, if $m \equiv 1 \pmod{4}$ then $\mathrm{Re}\,H(\pi) > 0$ for
sufficiently large $t$, whereas if $m \equiv 3 \pmod{4}$ then $\mathrm{Re}\,H(\pi) < 0$ and
the semi-discretized HV method is unstable for sufficiently large $t$. -/
theorem thm_bar_asymp (m : ℕ) :
    (m % 4 = 1 →
      ∀ᶠ t : ℕ in Filter.atTop, 0 < (hvSymbolH (t + m) t (t + m) t Real.pi).re) ∧
    (m % 4 = 3 →
      ∀ᶠ t : ℕ in Filter.atTop,
        (hvSymbolH (t + m) t (t + m) t Real.pi).re < 0 ∧
          ¬ IsHvStable (t + m) t (t + m) t) :=
  ⟨fun hm ↦ thm_bar_asymp_pos hm, fun hm ↦ thm_bar_asymp_neg hm⟩

/-- Threshold form of the asymptotic stability barrier for fixed $m \in \mathbb{N}$ on the
symmetric stencil $(t + m, t, t + m, t)$, yielding explicit cutoff thresholds $T \in \mathbb{N}$
for both $m \equiv 1 \pmod{4}$ and $m \equiv 3 \pmod{4}$. -/
theorem thm_bar_asymp_exists (m : ℕ) :
    (m % 4 = 1 →
      ∃ T : ℕ, ∀ t ≥ T, 0 < (hvSymbolH (t + m) t (t + m) t Real.pi).re) ∧
    (m % 4 = 3 →
      ∃ T : ℕ, ∀ t ≥ T,
        (hvSymbolH (t + m) t (t + m) t Real.pi).re < 0 ∧
          ¬ IsHvStable (t + m) t (t + m) t) :=
  ⟨fun hm ↦ exists_forall_re_hvSymbolH_pi_pos hm,
    fun hm ↦ exists_forall_re_hvSymbolH_pi_neg hm⟩

end AsymptoticBarrier

end Papers.arxiv_2505_05792
