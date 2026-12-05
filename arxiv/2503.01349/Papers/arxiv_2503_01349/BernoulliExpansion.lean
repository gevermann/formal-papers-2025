module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "Hecke's inverse cotangent
   numbers", arXiv:2503.01349, https://arxiv.org/abs/2503.01349, DOI:
   https://doi.org/10.1007/s00605-026-02178-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01349.CyclotomicGalois
public import Mathlib.NumberTheory.BernoulliPolynomials

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier
import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.ZMod.Basic
import TauCeti.NumberTheory.ZetaValues

/-!
# Reduced Cyclotomic Expansion and Generalized Bernoulli Coefficients

This module formalizes the first half of Section 3 of Kurt Girstmair's
*"Hecke's inverse cotangent numbers"* (`arXiv:2503.01349`), proving the Bernoulli-polynomial
formula (`3.2`) for $\mathrm{ct}_1^{(r)}$, the reduced cyclotomic expansion (`3.4`, Proposition 3)
in terms of $\widetilde{B}_j^{(r)}$, the cyclotomic sine/cosine root identities (`3.16`),
Corollary 1 (`3.18`–`3.20`), and the repaired prime-modulus specialization from the Section 3
Remark with its $p = 3, r = 2$ counterexample.

## Main declarations

* `Papers.arxiv_2503_01349.cotangentNum_one_eq_sum_bernoulli`: Bernoulli-polynomial formula
  (`3.2`) for $\mathrm{ct}_1^{(r)}$.
* `Papers.arxiv_2503_01349.bernoulliBound`, `Papers.arxiv_2503_01349.bernoulliTildeCoeff`,
  `Papers.arxiv_2503_01349.cotangentNum_one_eq_sum_bernoulliTildeCoeff`: truncation bound
  $\widetilde{n}$, coefficients $\widetilde{B}_j^{(r)}$, and Proposition 3 (`p2`, eq. `3.4`).
* `Papers.arxiv_2503_01349.sinRoot`, `Papers.arxiv_2503_01349.cosRoot`,
  `Papers.arxiv_2503_01349.cotangentNum_one_eq_sum_sinRoot`,
  `Papers.arxiv_2503_01349.cotangentNum_one_eq_sum_cosRoot`: cyclotomic root differences/sums
  $s_j, c_j$ and Corollary 1 (`c1`, eqs. `3.18`–`3.20`).
* `Papers.arxiv_2503_01349.bernoulliTildeCoeff_prime_odd`,
  `Papers.arxiv_2503_01349.bernoulliTildeCoeff_prime_even`,
  `Papers.arxiv_2503_01349.bernoulliTildeCoeff_prime_even_paper_counterexample`: Section 3
  Remark prime specialization and repaired even-$r$ sign.

## Source correspondence

* `main.tex` (`arXiv:2503.01349`):
  - Eq. `(3.2)`: `cotangentNum_one_eq_sum_bernoulli`.
  - Proposition 3 (`p2`, eq. `(3.4)`): `bernoulliBound`, `bernoulliTildeCoeff`,
    `cotangentNum_one_eq_sum_bernoulliTildeCoeff`.
  - Corollary 1 (`c1`, `main.tex:453–475`, eqs. `(3.18)`, `(3.20)`): `sinRoot`, `cosRoot`,
    `bernoulliTildeCoeff_sub`, `cotangentNum_one_eq_sum_sinRoot`, `cotangentNum_one_eq_sum_cosRoot`.
  - Section 3 Remark (`main.tex`:598–602): `bernoulliTildeCoeff_prime_odd`,
    `bernoulliTildeCoeff_prime_even`, `bernoulliTildeCoeff_prime_even_paper_counterexample`
    (see `README.md#formalization-notes`).
-/

@[expose] public section

open Complex Filter Finset IntermediateField Matrix
open scoped Topology ArithmeticFunction.Moebius Cyclotomic Real

namespace Papers.arxiv_2503_01349

/-! ### Cyclotomic Root Powers and Bernoulli Polynomial Expansion (`3.2`) -/

/-- For `0 < n`, `(zetaCyc n) ^ (n : ℤ) = 1`. -/
theorem zetaCyc_zpow_n {n : ℕ} (hn : 0 < n) : (zetaCyc n) ^ (n : ℤ) = 1 := by
  rw [zpow_natCast]
  exact (isPrimitiveRoot_zetaCyc hn.ne').pow_eq_one

/-- For `0 < n`, `zetaCyc n ≠ 0`. -/
theorem zetaCyc_ne_zero {n : ℕ} (hn : 0 < n) : zetaCyc n ≠ 0 :=
  (isPrimitiveRoot_zetaCyc hn.ne').ne_zero hn.ne'

/-- Periodicity of `(zetaCyc n) ^ a` modulo `n`. -/
theorem zetaCyc_zpow_congr {n : ℕ} (hn : 0 < n) {a b : ℤ} (h : a ≡ b [ZMOD n]) :
    (zetaCyc n) ^ a = (zetaCyc n) ^ b := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h
  have hb : b = a + (n : ℤ) * q := by linarith
  rw [hb, zpow_add₀ (zetaCyc_ne_zero hn), _root_.zpow_mul, zetaCyc_zpow_n hn,
    _root_.one_zpow, mul_one]

/-- Exponential evaluation of `(zetaCyc n) ^ j`. -/
theorem zetaCyc_zpow_eq_exp {n : ℕ} (hn : 0 < n) (j : ℤ) :
    (zetaCyc n) ^ j = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ)) := by
  rw [zetaCyc_def, ← Complex.exp_int_mul]
  congr 1
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]

private lemma sum_Icc_zetaCyc_zpow_mul {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (zetaCyc n) ^ (m * (k : ℤ)) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  have hprim := isPrimitiveRoot_zetaCyc hn.ne'
  have hbij : ∑ k ∈ Finset.Icc 1 n, (zetaCyc n) ^ (m * (k : ℤ)) =
      ((zetaCyc n) ^ m) * ∑ k ∈ Finset.range n, ((zetaCyc n) ^ m) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
        by omega⟩)
      (fun k hk ↦ ?_)
    have hk1 : (k : ℤ) = 1 + ((k - 1 : ℕ) : ℤ) := by
      have := (Finset.mem_Icc.mp hk).1; omega
    rw [hk1, mul_add, mul_one, zpow_add₀ (zetaCyc_ne_zero hn), ← zpow_natCast, ← _root_.zpow_mul]
  rw [hbij]
  by_cases hdvd : (n : ℤ) ∣ m
  · rw [ite_eq_left hdvd]
    have h1 : (zetaCyc n) ^ m = 1 := (hprim.zpow_eq_one_iff_dvd m).mpr hdvd
    simp [h1]
  · rw [ite_eq_right hdvd]
    have hne1 : (zetaCyc n) ^ m ≠ 1 := fun h1 ↦ hdvd ((hprim.zpow_eq_one_iff_dvd m).mp h1)
    have hpow : ((zetaCyc n) ^ m) ^ n = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zetaCyc_zpow_n hn,
        _root_.one_zpow]
    have hgeom : (∑ k ∈ Finset.range n, ((zetaCyc n) ^ m) ^ k) * ((zetaCyc n) ^ m - 1) = 0 := by
      rw [geom_sum_mul, hpow, sub_self]
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1), mul_zero]

private lemma sum_Icc_nat_mul_zetaCyc_neg {n : ℕ} (hn : 3 ≤ n) :
    (1 - zetaCyc n) * ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ)) = (n : ℂ) := by
  have hn0 : 0 < n := by omega
  have hz0 : zetaCyc n ≠ 0 := zetaCyc_ne_zero hn0
  have h1 : ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ)) =
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * (zetaCyc n) ^ (-((k + 1 : ℕ) : ℤ)) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
        by omega⟩)
      (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])
  have h2 : zetaCyc n * ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ)) =
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * (zetaCyc n) ^ (-(k : ℤ)) := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : 1 + -((k + 1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
    calc zetaCyc n * (((k + 1 : ℕ) : ℂ) * (zetaCyc n) ^ (-((k + 1 : ℕ) : ℤ)))
        = ((k + 1 : ℕ) : ℂ) * ((zetaCyc n) ^ (1 : ℤ) * (zetaCyc n) ^ (-((k + 1 : ℕ) : ℤ))) := by
          rw [zpow_one]; ring
      _ = ((k + 1 : ℕ) : ℂ) * (zetaCyc n) ^ (-(k : ℤ)) := by
          rw [← zpow_add₀ hz0, hexp]
  have h0 : ∑ k ∈ Finset.Icc 1 n, (zetaCyc n) ^ (-(k : ℤ)) = 0 := by
    have hs := sum_Icc_zetaCyc_zpow_mul hn0 (-1)
    have hndvd : ¬ (n : ℤ) ∣ (-1 : ℤ) := fun hd ↦ by
      have := Int.le_of_dvd zero_lt_one (dvd_neg.mp hd); omega
    rw [ite_eq_right hndvd] at hs
    simpa [neg_one_mul] using hs
  have hsplit : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * (zetaCyc n) ^ (-(k : ℤ)) =
      (∑ k ∈ Finset.range n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ))) +
        ∑ k ∈ Finset.range n, (zetaCyc n) ^ (-(k : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  have hzn : (zetaCyc n) ^ (-(n : ℤ)) = 1 := by
    rw [_root_.zpow_neg, zetaCyc_zpow_n hn0, inv_one]
  have h1n : (Finset.Icc 1 n).erase n = Finset.Ioc 0 (n - 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have h0n : (Finset.Ico 0 n).erase 0 = Finset.Ioc 0 (n - 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Ioc]; omega
  have hrange0 : ∑ k ∈ Finset.range n, (zetaCyc n) ^ (-(k : ℤ)) = 0 := by
    rw [Finset.range_eq_Ico, ← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hn0⟩), h0n,
      Nat.cast_zero, neg_zero, _root_.zpow_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), h1n, hzn] at h0
    exact h0
  have htail : (∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ))) -
      (∑ k ∈ Finset.range n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ))) = (n : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), h1n,
      Finset.range_eq_Ico, ← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hn0⟩), h0n]
    simp [hzn]
  calc (1 - zetaCyc n) * ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ))
      = (∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ))) -
          zetaCyc n * ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ)) := by ring
    _ = (n : ℂ) := by rw [h2, hsplit, hrange0, add_zero, htail]

/-- For $n \ge 3$ and $r \ge 1$,
$\mathrm{ct}_1^{(r)} = \frac{2^r n^{r-1}}{r} \sum_{k=1}^n B_r(k/n) \zeta_n^{-k} -
\delta_{r, 1}$. -/
theorem cotangentNum_one_eq_sum_bernoulli {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    cotangentNum n r 1 =
      (2 ^ r * (n : ℂ) ^ (r - 1) / (r : ℂ)) *
        ∑ k ∈ Finset.Icc 1 n,
          (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
            (zetaCyc n) ^ (-(k : ℤ)) -
      if r = 1 then 1 else 0 := by
  have hn0 : 0 < n := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  by_cases hr1 : r = 1
  · subst hr1
    rw [ite_eq_left rfl, cotangentNum_one_eq_div_zetaCyc hn0
      (not_dvd_of_isCoprime hn isCoprime_one_left)]
    have hsub1 : 1 - zetaCyc n ≠ 0 := by
      intro h0
      have h1 : (zetaCyc n) ^ (1 : ℤ) = 1 := by rw [zpow_one]; exact (sub_eq_zero.mp h0).symm
      exact not_dvd_of_isCoprime hn isCoprime_one_left
        ((isPrimitiveRoot_zetaCyc hn0.ne').zpow_eq_one_iff_dvd 1 |>.mp h1)
    have h0 : ∑ k ∈ Finset.Icc 1 n, (zetaCyc n) ^ (-(k : ℤ)) = 0 := by
      have hs := sum_Icc_zetaCyc_zpow_mul hn0 (-1)
      have hndvd : ¬ (n : ℤ) ∣ (-1 : ℤ) := fun hd ↦ by
        have := Int.le_of_dvd zero_lt_one (dvd_neg.mp hd); omega
      rw [ite_eq_right hndvd] at hs
      simpa [neg_one_mul] using hs
    have hsum : ∑ k ∈ Finset.Icc 1 n,
          (((Polynomial.bernoulli 1).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
            (zetaCyc n) ^ (-(k : ℤ)) =
        (1 / (n : ℂ)) * ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ)) := by
      have hterm : ∑ k ∈ Finset.Icc 1 n,
            (((Polynomial.bernoulli 1).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
              (zetaCyc n) ^ (-(k : ℤ)) =
          (1 / (n : ℂ)) * (∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ))) -
            (1 / 2 : ℂ) * ∑ k ∈ Finset.Icc 1 n, (zetaCyc n) ^ (-(k : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_inv,
          Rat.cast_ofNat]
        ring
      rw [hterm, h0, mul_zero, sub_zero]
    rw [hsum]
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, div_one, zpow_one]
    have hmul := sum_Icc_nat_mul_zetaCyc_neg hn
    symm
    rw [eq_div_iff hsub1]
    calc (2 * (1 / (n : ℂ) * ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ))) - 1) *
          (1 - zetaCyc n)
        = (2 / (n : ℂ)) * ((1 - zetaCyc n) *
            ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * (zetaCyc n) ^ (-(k : ℤ))) - (1 - zetaCyc n) := by ring
      _ = (2 / (n : ℂ)) * (n : ℂ) - (1 - zetaCyc n) := by rw [hmul]
      _ = 1 + zetaCyc n := by field_simp [hnC]; ring
  · have hr2 : 2 ≤ r := by omega
    rw [ite_eq_right hr1, sub_zero]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hB_eval (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
        (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) =
          (bernoulliFun r (Int.fract ((k : ℝ) / (n : ℝ))) : ℂ) := by
      rcases Finset.mem_Icc.mp hk with ⟨_, hkn⟩
      rcases lt_or_eq_of_le hkn with hlt | hkeq
      · have hfr : Int.fract ((k : ℝ) / (n : ℝ)) = (k : ℝ) / (n : ℝ) :=
          Int.fract_eq_self.mpr
            ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)⟩
        have hcast : ((k : ℝ) / (n : ℝ)) = (((k : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
          push_cast; rfl
        rw [hfr, hcast, TauCeti.bernoulliFun_ratCast, Complex.ofReal_ratCast]
      · rw [hkeq]
        have hdiv1 : ((n : ℝ) / (n : ℝ)) = 1 := div_self (Nat.cast_ne_zero.mpr hn0.ne')
        have hdiv1Q : ((n : ℚ) / (n : ℚ)) = 1 := div_self (Nat.cast_ne_zero.mpr hn0.ne')
        rw [hdiv1, Int.fract_one, bernoulliFun_eval_zero, hdiv1Q, Polynomial.bernoulli_eval_one,
          bernoulli_eq_bernoulli'_of_ne_one hr1]
        simp
    have hFourier (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
        HasSum (fun m : {m : ℤ // m ≠ 0} ↦
            (-(r.factorial : ℂ) / (2 * Real.pi * Complex.I) ^ r) *
              ((zetaCyc n) ^ ((m.1 - 1) * (k : ℤ)) / (m.1 : ℂ) ^ r))
          ((((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
            (zetaCyc n) ^ (-(k : ℤ))) := by
      have hs := ((Bernoulli.hasSum_exp_div_intCast_pow hr2 ((k : ℝ) / (n : ℝ))).mul_left
        (-(r.factorial : ℂ) / (2 * Real.pi * Complex.I) ^ r)).mul_right ((zetaCyc n) ^ (-(k : ℤ)))
      have hlim : -(r.factorial : ℂ) / (2 * Real.pi * Complex.I) ^ r *
            (-(2 * Real.pi * Complex.I) ^ r / (r.factorial : ℂ) *
              (bernoulliFun r (Int.fract ((k : ℝ) / (n : ℝ))) : ℂ)) *
            (zetaCyc n) ^ (-(k : ℤ)) =
          (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
            (zetaCyc n) ^ (-(k : ℤ)) := by
        rw [hB_eval k hk]
        have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ r ≠ 0 := pow_ne_zero r h2piI
        field_simp [hfac, hpow]
      rw [hlim] at hs
      refine hs.congr_fun fun m ↦ ?_
      have hexp_eq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) *
            (((k : ℝ) / (n : ℝ) : ℝ) : ℂ)) * (zetaCyc n) ^ (-(k : ℤ)) =
          (zetaCyc n) ^ ((m.1 - 1) * (k : ℤ)) := by
        rw [zetaCyc_zpow_eq_exp hn0, zetaCyc_zpow_eq_exp hn0, ← Complex.exp_add]
        congr 1; push_cast; field_simp [hnC]; ring
      rw [← hexp_eq]; ring
    have hsum_all := hasSum_sum fun k hk ↦ hFourier k hk
    have hinner (m : {m : ℤ // m ≠ 0}) :
        (∑ k ∈ Finset.Icc 1 n,
            (-(r.factorial : ℂ) / (2 * Real.pi * Complex.I) ^ r) *
              ((zetaCyc n) ^ ((m.1 - 1) * (k : ℤ)) / (m.1 : ℂ) ^ r)) =
          (-(r.factorial : ℂ) * (n : ℂ) / (2 * Real.pi * Complex.I) ^ r) *
            (if m.1 ≡ (1 : ℤ) [ZMOD n] then (1 : ℂ) / (m.1 : ℂ) ^ r else 0) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_div]
      rw [sum_Icc_zetaCyc_zpow_mul hn0 (m.1 - 1)]
      have hdvd_iff : (n : ℤ) ∣ (m.1 - 1) ↔ m.1 ≡ (1 : ℤ) [ZMOD n] :=
        (Int.modEq_comm.trans Int.modEq_iff_dvd).symm
      by_cases hm1 : m.1 ≡ (1 : ℤ) [ZMOD n]
      · rw [ite_eq_left (hdvd_iff.mpr hm1), ite_eq_left hm1]; ring
      · rw [ite_eq_right (mt hdvd_iff.mp hm1), ite_eq_right hm1]; ring
    have htsum_sub :
        (∑' m : {m : ℤ // m ≠ 0},
            if m.1 ≡ (1 : ℤ) [ZMOD n] then (1 : ℂ) / (m.1 : ℂ) ^ r else 0) =
          ∑' m : ℤ, if m ≡ (1 : ℤ) [ZMOD n] then (1 : ℂ) / (m : ℂ) ^ r else 0 := by
      change (∑' m : {m : ℤ | m ≠ 0},
          if m.1 ≡ (1 : ℤ) [ZMOD n] then (1 : ℂ) / (m.1 : ℂ) ^ r else 0) = _
      rw [tsum_subtype {m : ℤ | m ≠ 0}
        (fun m : ℤ ↦ if m ≡ (1 : ℤ) [ZMOD n] then (1 : ℂ) / (m : ℂ) ^ r else 0)]
      refine tsum_congr fun m ↦ ?_
      by_cases hm0 : m = 0
      · subst hm0
        have hnot1 : ¬ ((0 : ℤ) ≡ (1 : ℤ) [ZMOD n]) := fun h01 ↦ by
          have := Int.le_of_dvd zero_lt_one (Int.modEq_iff_dvd.mp h01); omega
        simp [hnot1]
      · exact Set.indicator_of_mem hm0 _
    have hsum_val :
        (∑ k ∈ Finset.Icc 1 n,
            (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
              (zetaCyc n) ^ (-(k : ℤ))) =
          (-(r.factorial : ℂ) * (n : ℂ) / (2 * Real.pi * Complex.I) ^ r) *
            ∑' m : ℤ, if m ≡ (1 : ℤ) [ZMOD n] then (1 : ℂ) / (m : ℂ) ^ r else 0 := by
      rw [← hsum_all.tsum_eq]
      simp_rw [hinner]
      rw [tsum_mul_left, htsum_sub]
    have hct := cotangentNum_eq_complex (n := n) (r := r) hn0
      (not_dvd_of_isCoprime hn isCoprime_one_left)
    have hpf := Complex.iteratedDeriv_cot_pi_mul_div_eq_tsum (k := r - 1) (by omega) hn0
      (not_dvd_of_isCoprime hn isCoprime_one_left)
    rw [Nat.sub_add_cancel hr] at hpf
    rw [hct, hpf, hsum_val]
    have hnr : (n : ℂ) ^ (r - 1) * (n : ℂ) = (n : ℂ) ^ r := by
      conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    have hfac_r : (r.factorial : ℂ) = (r : ℂ) * ((r - 1).factorial : ℂ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, Nat.factorial_succ, Nat.cast_mul,
        Nat.sub_add_cancel hr]
    have hsign : Complex.I ^ r * (-1 : ℂ) ^ (r - 1) * (2 * (Real.pi : ℂ) * Complex.I) ^ r =
        -(2 ^ r * (Real.pi : ℂ) ^ r) := by
      have hI2 : Complex.I ^ r * Complex.I ^ r = (-1 : ℂ) ^ r := by
        rw [← mul_pow, Complex.I_mul_I]
      have hpow1 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ (r - 1) = -1 := by
        rw [← pow_add, show r + (r - 1) = 2 * (r - 1) + 1 by omega, pow_succ, pow_mul,
          neg_one_sq, one_pow, one_mul]
      calc Complex.I ^ r * (-1 : ℂ) ^ (r - 1) * (2 * (Real.pi : ℂ) * Complex.I) ^ r
          = 2 ^ r * (Real.pi : ℂ) ^ r * ((Complex.I ^ r * Complex.I ^ r) *
              (-1 : ℂ) ^ (r - 1)) := by ring
        _ = 2 ^ r * (Real.pi : ℂ) ^ r * (-1) := by rw [hI2, hpow1]
        _ = -(2 ^ r * (Real.pi : ℂ) ^ r) := by ring
    have hpow2pi : (2 * (Real.pi : ℂ) * Complex.I) ^ r ≠ 0 := pow_ne_zero r h2piI
    rw [div_pow, hfac_r]
    have hpref_eq : Complex.I ^ r * ((-1 : ℂ) ^ (r - 1) * ((r - 1).factorial : ℂ) *
          ((n : ℂ) ^ r / (Real.pi : ℂ) ^ r)) =
        (2 ^ r * (n : ℂ) ^ (r - 1) / (r : ℂ)) *
          (-((r : ℂ) * ((r - 1).factorial : ℂ)) * (n : ℂ) /
            (2 * Real.pi * Complex.I) ^ r) := by
      symm
      rw [mul_div_assoc', div_eq_iff hpow2pi]
      calc (2 ^ r * (n : ℂ) ^ (r - 1) / (r : ℂ)) * (-((r : ℂ) * ((r - 1).factorial : ℂ)) *
            (n : ℂ))
          = -(2 ^ r * ((r - 1).factorial : ℂ) * (n : ℂ) ^ r) := by
            rw [← hnr]; field_simp [hrC]
        _ = (-(2 ^ r * (Real.pi : ℂ) ^ r) / (Real.pi : ℂ) ^ r) *
              ((r - 1).factorial : ℂ) * (n : ℂ) ^ r := by
            field_simp [pow_ne_zero r hpi]
        _ = ((Complex.I ^ r * (-1 : ℂ) ^ (r - 1) * (2 * (Real.pi : ℂ) * Complex.I) ^ r) /
              (Real.pi : ℂ) ^ r) * ((r - 1).factorial : ℂ) * (n : ℂ) ^ r := by rw [hsign]
        _ = Complex.I ^ r * ((-1 : ℂ) ^ (r - 1) * ((r - 1).factorial : ℂ) *
              ((n : ℂ) ^ r / (Real.pi : ℂ) ^ r)) * (2 * (Real.pi : ℂ) * Complex.I) ^ r := by ring
    rw [← mul_assoc, hpref_eq, mul_assoc]

/-! ### Reduced Cyclotomic Expansion (`bernoulliTildeCoeff`, Proposition 2) -/

/-- Upper summation bound $\widetilde{n} = n - 1$ for odd $r$ and $n$ for even $r$. -/
def bernoulliBound (n r : ℕ) : ℕ :=
  if Odd r then n - 1 else n

/-- Definitional unfolding of `bernoulliBound`. -/
theorem bernoulliBound_def (n r : ℕ) :
    bernoulliBound n r = if Odd r then n - 1 else n := rfl

/-- Reduced Bernoulli coefficient $\widetilde{B}_j^{(r)}$. -/
noncomputable def bernoulliTildeCoeff (n r j : ℕ) : ℚ :=
  ((-1 : ℚ) ^ r * 2 ^ r * (n : ℚ) ^ (r - 1) / (r : ℚ)) *
    ∑ d ∈ n.divisors, (μ d : ℚ) *
      ∑ k ∈ (Finset.Icc 1 (bernoulliBound n r)).filter
          (fun k ↦ Nat.gcd k n = d ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]),
        (Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ))

/-- Definitional unfolding of `bernoulliTildeCoeff`. -/
theorem bernoulliTildeCoeff_def (n r j : ℕ) :
    bernoulliTildeCoeff n r j =
      ((-1 : ℚ) ^ r * 2 ^ r * (n : ℚ) ^ (r - 1) / (r : ℚ)) *
        ∑ d ∈ n.divisors, (μ d : ℚ) *
          ∑ k ∈ (Finset.Icc 1 (bernoulliBound n r)).filter
              (fun k ↦ Nat.gcd k n = d ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]),
            (Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) := rfl

/-- Truncated Bernoulli-polynomial sum over $1 \le k \le \widetilde{n}$ for
$\mathrm{ct}_1^{(r)}$. -/
theorem cotangentNum_one_eq_sum_bernoulliBound {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    cotangentNum n r 1 =
      ((-1 : ℂ) ^ r * 2 ^ r * (n : ℂ) ^ (r - 1) / (r : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (bernoulliBound n r),
          (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
            (zetaCyc n) ^ (k : ℤ) := by
  have hn0 : 0 < n := by omega
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  rw [cotangentNum_one_eq_sum_bernoulli hn hr]
  have hrefl : ∑ k ∈ Finset.Icc 1 n,
        (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
          (zetaCyc n) ^ (-(k : ℤ)) =
      (-1 : ℂ) ^ r * ∑ k ∈ Finset.range n,
        (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
          (zetaCyc n) ^ (k : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ n - k)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun k hk ↦ ⟨n - k, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hk; omega, by omega⟩,
        by rw [Finset.mem_range] at hk; omega⟩)
      (fun k hk ↦ ?_)
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hdiv : ((k : ℚ) / (n : ℚ)) = 1 - (((n - k : ℕ) : ℚ) / (n : ℚ)) := by
      rw [Nat.cast_sub hkn]; field_simp [hnQ]; ring
    have hB : ((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) =
        (-1 : ℚ) ^ r * ((Polynomial.bernoulli r).eval (((n - k : ℕ) : ℚ) / (n : ℚ)) : ℚ) := by
      rw [hdiv, Polynomial.bernoulli_eval_one_sub]
    have hz : (zetaCyc n) ^ (-(k : ℤ)) = (zetaCyc n) ^ ((n - k : ℕ) : ℤ) :=
      zetaCyc_zpow_congr hn0 (Int.modEq_iff_dvd.mpr ⟨1, by rw [Nat.cast_sub hkn]; ring⟩)
    rw [hB, hz]; push_cast; ring
  rw [hrefl, Finset.range_eq_Ico,
    ← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hn0⟩)]
  have herase : (Finset.Ico 0 n).erase 0 = Finset.Icc 1 (n - 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [herase]
  simp only [Nat.cast_zero, zero_div, _root_.zpow_zero, mul_one, Polynomial.bernoulli_eval_zero]
  by_cases hodd : Odd r
  · rw [bernoulliBound_def, ite_eq_left hodd]
    by_cases hr1 : r = 1
    · subst hr1
      rw [ite_eq_left rfl, bernoulli_one]
      simp only [pow_one, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, div_one]
      push_cast; ring
    · rw [ite_eq_right hr1, bernoulli_eq_zero_of_odd hodd (by omega)]
      simp; ring
  · have hr1 : r ≠ 1 := by rintro rfl; exact hodd odd_one
    rw [ite_eq_right hr1, sub_zero, bernoulliBound_def, ite_eq_right hodd]
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), div_self hnQ, Polynomial.bernoulli_eval_one,
      bernoulli_eq_bernoulli'_of_ne_one hr1, zetaCyc_zpow_n hn0, mul_one, add_comm]
    ring

/-- For square-free `n` and `d ∣ n`, `d` is coprime to `n / d`. -/
theorem squarefree_coprime_div {n d : ℕ} (hsq : Squarefree n) (hd : d ∣ n) :
    d.Coprime (n / d) := by
  refine Nat.coprime_of_dvd fun p hp hpd hpm ↦ ?_
  have hp2 : p * p ∣ n := Nat.mul_div_cancel' hd ▸ mul_dvd_mul hpd hpm
  exact hp.not_isUnit (hsq p hp2)

/-- For square-free $n \ge 3$, $d \mid n$, and $\gcd(k, n) = d$,
$\zeta_n^k = \mu(d) \sum_{1 \le j \le n,\, (j, n) = 1,\, j \equiv k \pmod{n/d}} \zeta_n^j$. -/
theorem zetaCyc_pow_eq_moebius_mul_sum {n d k : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hd : d ∣ n) (hkd : Nat.gcd k n = d) :
    (zetaCyc n) ^ (k : ℤ) =
      (μ d : ℂ) * ∑ j ∈ (Finset.Icc 1 n).filter
        (fun j ↦ Nat.Coprime j n ∧ (j : ℤ) ≡ (k : ℤ) [ZMOD (n / d : ℕ)]),
          (zetaCyc n) ^ (j : ℤ) := by
  have hn0 : 0 < n := by omega
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn0
  set m : ℕ := n / d
  have hdm_eq : d * m = n := Nat.mul_div_cancel' hd
  have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hn0 hd) hd0
  have hcop_dm : d.Coprime m := squarefree_coprime_div hsq hd
  have hdk : d ∣ k := hkd ▸ Nat.gcd_dvd_left k n
  have hcop_km : k.Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd k (d * m) = d := hdm_eq.symm ▸ hkd
    have h3 : Nat.gcd k m ∣ d :=
      h1 ▸ Nat.dvd_gcd (Nat.gcd_dvd_left k m) ((Nat.gcd_dvd_right k m).trans (dvd_mul_left m d))
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd h3 (Nat.gcd_dvd_right k m)).trans
      (by rw [hcop_dm.gcd_eq_one]))
  have : NeZero n := ⟨hn0.ne'⟩
  have : NeZero d := ⟨hd0.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let crt := ZMod.chineseRemainder hcop_dm
  let equivN : ZMod n ≃+* ZMod d × ZMod m := (ZMod.ringEquivCongr hdm_eq.symm).trans crt
  have hprod_unit (u : (ZMod d)ˣ) :
      IsUnit (equivN.symm (((u : ZMod d) * (m : ZMod d)), (k : ZMod m))) :=
    equivN.symm.toRingHom.isUnit_map (Prod.isUnit_iff.mpr
      ⟨u.isUnit.mul ((ZMod.isUnit_iff_coprime m d).mpr hcop_dm.symm),
       (ZMod.isUnit_iff_coprime k m).mpr hcop_km⟩)
  let mkUnit : (ZMod d)ˣ → (ZMod n)ˣ := fun u ↦ (hprod_unit u).unit
  have hm_unit : IsUnit (m : ZMod d) := (ZMod.isUnit_iff_coprime m d).mpr hcop_dm.symm
  have hmkUnit_inj : Function.Injective mkUnit := fun u₁ u₂ h ↦ by
    have hval : ((mkUnit u₁ : (ZMod n)ˣ) : ZMod n) = ((mkUnit u₂ : (ZMod n)ˣ) : ZMod n) :=
      congrArg Units.val h
    have heq : equivN.symm (((u₁ : ZMod d) * (m : ZMod d)), (k : ZMod m)) =
        equivN.symm (((u₂ : ZMod d) * (m : ZMod d)), (k : ZMod m)) := by
      rw [← (hprod_unit u₁).unit_spec, ← (hprod_unit u₂).unit_spec]
      exact hval
    have hfst := congrArg Prod.fst (equivN.symm.injective heq)
    have hfst' : (u₁ : ZMod d) = (u₂ : ZMod d) := by
      have hm := congrArg (· * (m : ZMod d)⁻¹) hfst
      simpa [mul_assoc, ZMod.mul_inv_of_unit _ hm_unit] using hm
    exact Units.ext hfst'
  have hmkUnit_spec (u : (ZMod d)ˣ) :
      ((mkUnit u : (ZMod n)ˣ) : ZMod n).val ∈
        (Finset.Icc 1 n).filter
          (fun j ↦ Nat.Coprime j n ∧ (j : ℤ) ≡ (k : ℤ) [ZMOD (n / d : ℕ)]) ∧
      (zetaCyc n) ^ (((mkUnit u : (ZMod n)ˣ) : ZMod n).val : ℤ) =
        (zetaCyc n) ^ (k : ℤ) * (zetaCyc d) ^ ((u : ZMod d).val : ℤ) := by
    set v : (ZMod n)ˣ := mkUnit u
    set j : ℕ := (v : ZMod n).val
    have hj_pos : 0 < j :=
      Nat.pos_of_ne_zero fun h0 ↦ Units.ne_zero v ((ZMod.val_eq_zero _).mp h0)
    have hcrt_v : equivN (v : ZMod n) = (((u : ZMod d) * (m : ZMod d)), (k : ZMod m)) := by
      change equivN ((hprod_unit u).unit : ZMod n) = _
      rw [(hprod_unit u).unit_spec, RingEquiv.apply_symm_apply]
    have hequiv_j : equivN (v : ZMod n) = ((j : ZMod d), (j : ZMod m)) := by
      have hv_nat : (v : ZMod n) = (j : ZMod n) := (ZMod.natCast_zmod_val _).symm
      rw [hv_nat, map_natCast]
      rfl
    have hpair : ((j : ZMod d), (j : ZMod m)) = (((u : ZMod d) * (m : ZMod d)), (k : ZMod m)) :=
      hequiv_j.symm.trans hcrt_v
    have hmod_d : (j : ZMod d) = (u : ZMod d) * (m : ZMod d) := congrArg Prod.fst hpair
    have hmod_m_zmod : (j : ZMod m) = (k : ZMod m) := congrArg Prod.snd hpair
    have hmod_m : (j : ℤ) ≡ (k : ℤ) [ZMOD m] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast]
      exact hmod_m_zmod
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod_m.symm
    have hjk : (j : ℤ) = (k : ℤ) + (m : ℤ) * t := by linarith
    have ht_d : (t : ZMod d) = (u : ZMod d) := by
      have hk0 : (k : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff k d).mpr hdk
      have hj_cast : ((j : ℤ) : ZMod d) = (u : ZMod d) * (m : ZMod d) := by simpa using hmod_d
      rw [hjk, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hk0,
        zero_add] at hj_cast
      calc (t : ZMod d)
          = (m : ZMod d)⁻¹ * ((m : ZMod d) * (t : ZMod d)) := by
            rw [← mul_assoc, ZMod.inv_mul_of_unit _ hm_unit, one_mul]
        _ = (m : ZMod d)⁻¹ * ((u : ZMod d) * (m : ZMod d)) := by rw [hj_cast]
        _ = (u : ZMod d) * ((m : ZMod d)⁻¹ * (m : ZMod d)) := by ring
        _ = (u : ZMod d) := by rw [ZMod.inv_mul_of_unit _ hm_unit, mul_one]
    have hz_eq : (zetaCyc n) ^ (j : ℤ) = (zetaCyc n) ^ (k : ℤ) * (zetaCyc d) ^ t := by
      rw [hjk, zpow_add₀ (zetaCyc_ne_zero hn0)]
      congr 1
      rw [zetaCyc_zpow_eq_exp hn0, zetaCyc_zpow_eq_exp hd0]
      congr 1
      have hdmC : (d : ℂ) * (m : ℂ) = (n : ℂ) := by exact_mod_cast hdm_eq
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
      rw [← hdmC]; push_cast; field_simp [hdC, hmC]
    have hz_d_congr : (zetaCyc d) ^ t = (zetaCyc d) ^ ((u : ZMod d).val : ℤ) := by
      refine zetaCyc_zpow_congr hd0 ?_
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val, ht_d]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj_pos, (ZMod.val_lt _).le⟩,
      ZMod.val_coe_unit_coprime v, hmod_m⟩, hz_eq.trans (by rw [hz_d_congr])⟩
  have hsum_bij :
      ∑ j ∈ (Finset.Icc 1 n).filter
          (fun j ↦ Nat.Coprime j n ∧ (j : ℤ) ≡ (k : ℤ) [ZMOD (n / d : ℕ)]),
        (zetaCyc n) ^ (j : ℤ) =
      ∑ u : (ZMod d)ˣ, (zetaCyc n) ^ (k : ℤ) * (zetaCyc d) ^ ((u : ZMod d).val : ℤ) := by
    symm
    refine Finset.sum_bij (fun (u : (ZMod d)ˣ) _ ↦ ((mkUnit u : (ZMod n)ˣ) : ZMod n).val)
      (fun u _ ↦ (hmkUnit_spec u).1)
      (fun u₁ _ u₂ _ hval ↦ hmkUnit_inj (Units.ext (by
        rw [← ZMod.natCast_zmod_val (mkUnit u₁ : ZMod n),
          ← ZMod.natCast_zmod_val (mkUnit u₂ : ZMod n), hval])))
      (fun j hj ↦ ?_)
      (fun u _ ↦ (hmkUnit_spec u).2.symm)
    rcases Finset.mem_filter.mp hj with ⟨hj_icc, hj_cop, hmod_m⟩
    rcases Finset.mem_Icc.mp hj_icc with ⟨_, hjn⟩
    let vj : (ZMod n)ˣ := ZMod.unitOfCoprime j hj_cop
    have hequiv_j : equivN (vj : ZMod n) = ((j : ZMod d), (j : ZMod m)) := by
      have hv_nat : (vj : ZMod n) = (j : ZMod n) := by simp [vj]
      rw [hv_nat, map_natCast]
      rfl
    have hcrt_j : (equivN (vj : ZMod n)).2 = (k : ZMod m) := by
      rw [hequiv_j]
      dsimp only
      exact (ZMod.natCast_eq_natCast_iff j k m).mpr (Int.natCast_modEq_iff.mp hmod_m)
    have hunit_d : IsUnit ((equivN (vj : ZMod n)).1 * (m : ZMod d)⁻¹) :=
      (Prod.isUnit_iff.mp (vj.isUnit.map equivN.toMonoidHom)).1.mul
        (isUnit_iff_exists_inv.mpr ⟨(m : ZMod d), ZMod.inv_mul_of_unit _ hm_unit⟩)
    refine ⟨hunit_d.unit, Finset.mem_univ _, ?_⟩
    have hvj_eq : mkUnit hunit_d.unit = vj := by
      apply Units.ext; apply equivN.injective
      change equivN ((hprod_unit hunit_d.unit).unit : ZMod n) = equivN (vj : ZMod n)
      rw [(hprod_unit hunit_d.unit).unit_spec, RingEquiv.apply_symm_apply]
      refine Prod.ext ?_ hcrt_j.symm
      rw [IsUnit.unit_spec, mul_assoc, ZMod.inv_mul_of_unit _ hm_unit, mul_one]
    rw [hvj_eq]
    by_cases hj_eq_n : j = n
    · subst hj_eq_n; rw [Nat.coprime_self] at hj_cop; omega
    · simp [vj, ZMod.val_natCast_of_lt (lt_of_le_of_ne hjn hj_eq_n)]
  have hram : ∑ u : (ZMod d)ˣ, (zetaCyc d) ^ ((u : ZMod d).val : ℤ) = (μ d : ℂ) := by
    have hr1 := ZMod.ramanujanSum_eq_sum_units (N := d) 1
    rw [ZMod.ramanujanSum_one] at hr1
    rw [hr1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [one_mul, zetaCyc_zpow_eq_exp hd0]
    conv_rhs =>
      rw [← ZMod.natCast_zmod_val (u : ZMod d), ← Int.cast_natCast, ZMod.stdAddChar_coe]
  have hmu_sq : (μ d : ℂ) * (μ d : ℂ) = 1 := by
    exact_mod_cast (by
      rw [← sq]
      exact ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hsq.squarefree_of_dvd hd))
  rw [hsum_bij, ← Finset.mul_sum, hram]
  calc (zetaCyc n) ^ (k : ℤ) = ((μ d : ℂ) * (μ d : ℂ)) * (zetaCyc n) ^ (k : ℤ) := by
        rw [hmu_sq, one_mul]
    _ = (μ d : ℂ) * ((zetaCyc n) ^ (k : ℤ) * (μ d : ℂ)) := by ring

/-- For square-free $n \ge 3$ and $r \ge 1$,
$\mathrm{ct}_1^{(r)} = \sum_{1 \le j \le n,\, (j, n) = 1} \widetilde{B}_j^{(r)} \zeta_n^j$. -/
theorem cotangentNum_one_eq_sum_bernoulliTildeCoeff {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hr : 1 ≤ r) :
    cotangentNum n r 1 =
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ Nat.Coprime j n),
        (bernoulliTildeCoeff n r j : ℂ) * (zetaCyc n) ^ (j : ℤ) := by
  have hn0 : 0 < n := by omega
  let S_k := Finset.Icc 1 (bernoulliBound n r)
  let S_j := (Finset.Icc 1 n).filter (fun j ↦ Nat.Coprime j n)
  have hfib : ∑ k ∈ S_k,
        (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
          (zetaCyc n) ^ (k : ℤ) =
      ∑ d ∈ n.divisors, ∑ k ∈ S_k.filter (fun k ↦ Nat.gcd k n = d),
        (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
          (zetaCyc n) ^ (k : ℤ) :=
    (Finset.sum_fiberwise_of_maps_to
      (fun k _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, hn0.ne'⟩) _).symm
  have hexpand : ∑ d ∈ n.divisors, ∑ k ∈ S_k.filter (fun k ↦ Nat.gcd k n = d),
        (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
          (zetaCyc n) ^ (k : ℤ) =
      ∑ j ∈ S_j, (zetaCyc n) ^ (j : ℤ) *
        ∑ d ∈ n.divisors, (μ d : ℂ) *
          ∑ k ∈ S_k.filter (fun k ↦ Nat.gcd k n = d ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]),
            (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) := by
    have h1 : ∀ d ∈ n.divisors,
        (∑ k ∈ S_k.filter (fun k ↦ Nat.gcd k n = d),
          (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
            (zetaCyc n) ^ (k : ℤ)) =
        (μ d : ℂ) * ∑ j ∈ S_j, (zetaCyc n) ^ (j : ℤ) *
          ∑ k ∈ S_k.filter (fun k ↦ Nat.gcd k n = d ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]),
            (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) := by
      intro d hd
      rw [Finset.mul_sum]
      have hterm : ∑ k ∈ S_k.filter (fun k ↦ Nat.gcd k n = d),
            (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ) *
              (zetaCyc n) ^ (k : ℤ) =
          ∑ k ∈ S_k.filter (fun k ↦ Nat.gcd k n = d), ∑ j ∈ S_j,
            if (j : ℤ) ≡ (k : ℤ) [ZMOD (n / d : ℕ)] then
              (μ d : ℂ) * (zetaCyc n) ^ (j : ℤ) *
                (((Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) : ℚ) : ℂ)
            else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hfilt_j :
            (Finset.Icc 1 n).filter
                (fun j ↦ Nat.Coprime j n ∧ (j : ℤ) ≡ (k : ℤ) [ZMOD (n / d : ℕ)]) =
              S_j.filter (fun j : ℕ ↦ (j : ℤ) ≡ (k : ℤ) [ZMOD (n / d : ℕ)]) := by
          ext j; simp only [S_j, Finset.mem_filter]; tauto
        rw [zetaCyc_pow_eq_moebius_mul_sum hn hsq (Nat.dvd_of_mem_divisors hd)
          (Finset.mem_filter.mp hk).2, hfilt_j, Finset.sum_filter, Finset.mul_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfilt_k :
          S_k.filter (fun k ↦ Nat.gcd k n = d ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]) =
            (S_k.filter (fun k ↦ Nat.gcd k n = d)).filter
              (fun k : ℕ ↦ (k : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]) := by
        ext k; simp only [Finset.mem_filter]; tauto
      conv_rhs => rw [hfilt_k, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hmod : (j : ℤ) ≡ (k : ℤ) [ZMOD (n / d : ℕ)]
      · rw [ite_eq_left hmod, ite_eq_left hmod.symm]; ring
      · rw [ite_eq_right hmod, ite_eq_right (fun h ↦ hmod h.symm)]; ring
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [cotangentNum_one_eq_sum_bernoulliBound hn hr, hfib, hexpand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bernoulliTildeCoeff_def]; push_cast; ring

/-! ### Cyclotomic Sine and Cosine Roots (`s_j`, `c_j`) and Corollary 1 -/

/-- Cyclotomic root difference $s_j = \zeta_n^j - \zeta_n^{-j}$. -/
noncomputable def sinRoot (n : ℕ) (j : ℤ) : ℂ :=
  (zetaCyc n) ^ j - (zetaCyc n) ^ (-j)

/-- Definitional unfolding of `sinRoot`. -/
theorem sinRoot_def (n : ℕ) (j : ℤ) :
    sinRoot n j = (zetaCyc n) ^ j - (zetaCyc n) ^ (-j) := rfl

/-- Cyclotomic root sum $c_j = \zeta_n^j + \zeta_n^{-j}$. -/
noncomputable def cosRoot (n : ℕ) (j : ℤ) : ℂ :=
  (zetaCyc n) ^ j + (zetaCyc n) ^ (-j)

/-- Definitional unfolding of `cosRoot`. -/
theorem cosRoot_def (n : ℕ) (j : ℤ) :
    cosRoot n j = (zetaCyc n) ^ j + (zetaCyc n) ^ (-j) := rfl

/-- Trigonometric identity $s_j = 2 i \sin(2\pi j / n)$. -/
theorem sinRoot_eq_two_mul_I_mul_sin {n : ℕ} (hn : 0 < n) (j : ℤ) :
    sinRoot n j = 2 * Complex.I * Complex.sin (2 * Real.pi * (j : ℂ) / (n : ℂ)) := by
  rw [sinRoot_def, zetaCyc_zpow_eq_exp hn, zetaCyc_zpow_eq_exp hn, Complex.sin]
  have h1 : (2 * (Real.pi : ℂ) * (j : ℂ) / (n : ℂ)) * Complex.I =
      2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ) := by ring
  have h2 : -(2 * (Real.pi : ℂ) * (j : ℂ) / (n : ℂ)) * Complex.I =
      2 * Real.pi * Complex.I * ((-j : ℤ) : ℂ) / (n : ℂ) := by push_cast; ring
  rw [h1, h2]
  calc Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * ((-j : ℤ) : ℂ) / (n : ℂ))
      = (Complex.exp (2 * Real.pi * Complex.I * ((-j : ℤ) : ℂ) / (n : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ))) * (Complex.I * Complex.I) := by
        rw [Complex.I_mul_I]; ring
    _ = 2 * Complex.I * ((Complex.exp (2 * Real.pi * Complex.I * ((-j : ℤ) : ℂ) / (n : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ))) * Complex.I / 2) := by ring

/-- Trigonometric identity $c_j = 2 \cos(2\pi j / n)$. -/
theorem cosRoot_eq_two_mul_cos {n : ℕ} (hn : 0 < n) (j : ℤ) :
    cosRoot n j = 2 * Complex.cos (2 * Real.pi * (j : ℂ) / (n : ℂ)) := by
  rw [cosRoot_def, zetaCyc_zpow_eq_exp hn, zetaCyc_zpow_eq_exp hn, Complex.cos]
  have h1 : (2 * (Real.pi : ℂ) * (j : ℂ) / (n : ℂ)) * Complex.I =
      2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ) := by ring
  have h2 : -(2 * (Real.pi : ℂ) * (j : ℂ) / (n : ℂ)) * Complex.I =
      2 * Real.pi * Complex.I * ((-j : ℤ) : ℂ) / (n : ℂ) := by push_cast; ring
  rw [h1, h2]; ring

/-- Negation symmetry `sinRoot n (-j) = -sinRoot n j`. -/
theorem sinRoot_neg (n : ℕ) (j : ℤ) : sinRoot n (-j) = -sinRoot n j := by
  simp only [sinRoot_def, neg_neg]; ring

/-- Even symmetry `cosRoot n (-j) = cosRoot n j`. -/
theorem cosRoot_neg (n : ℕ) (j : ℤ) : cosRoot n (-j) = cosRoot n j := by
  simp only [cosRoot_def, neg_neg]; ring

/-- Congruence invariance of `sinRoot n`. -/
theorem sinRoot_congr {n : ℕ} (hn : 0 < n) {a b : ℤ} (h : a ≡ b [ZMOD n]) :
    sinRoot n a = sinRoot n b := by
  rw [sinRoot_def, sinRoot_def, zetaCyc_zpow_congr hn h, zetaCyc_zpow_congr hn h.neg]

/-- Congruence invariance of `cosRoot n`. -/
theorem cosRoot_congr {n : ℕ} (hn : 0 < n) {a b : ℤ} (h : a ≡ b [ZMOD n]) :
    cosRoot n a = cosRoot n b := by
  rw [cosRoot_def, cosRoot_def, zetaCyc_zpow_congr hn h, zetaCyc_zpow_congr hn h.neg]

/-- Membership of `sinRoot n j` in `cycField n`. -/
theorem sinRoot_mem_cycField (n : ℕ) (j : ℤ) : sinRoot n j ∈ cycField n :=
  sub_mem (zpow_mem (zetaCyc_mem_cycField n) j) (zpow_mem (zetaCyc_mem_cycField n) (-j))

/-- Membership of `cosRoot n j` in `cycField n`. -/
theorem cosRoot_mem_cycField (n : ℕ) (j : ℤ) : cosRoot n j ∈ cycField n :=
  add_mem (zpow_mem (zetaCyc_mem_cycField n) j) (zpow_mem (zetaCyc_mem_cycField n) (-j))

/-- Galois action $\sigma_k(s_j) = s_{k j}$ for $\gcd(k, n) = 1$. -/
theorem galAut_sinRoot (n : ℕ) [NeZero n] {k : ℤ} (hk : IsCoprime k n) (j : ℤ) :
    ((galAut n hk ⟨sinRoot n j, sinRoot_mem_cycField n j⟩ : cycField n) : ℂ) =
      sinRoot n (k * j) := by
  have hsub : (⟨sinRoot n j, sinRoot_mem_cycField n j⟩ : cycField n) =
      ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ ^ j - ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ ^ (-j) := by
    ext; rfl
  rw [hsub, map_sub, map_zpow₀, map_zpow₀]
  change ((galAut n hk ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ : cycField n) : ℂ) ^ j -
    ((galAut n hk ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ : cycField n) : ℂ) ^ (-j) = _
  rw [galAut_zetaCyc, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_neg, sinRoot_def]

/-- Galois action $\sigma_k(c_j) = c_{k j}$ for $\gcd(k, n) = 1$. -/
theorem galAut_cosRoot (n : ℕ) [NeZero n] {k : ℤ} (hk : IsCoprime k n) (j : ℤ) :
    ((galAut n hk ⟨cosRoot n j, cosRoot_mem_cycField n j⟩ : cycField n) : ℂ) =
      cosRoot n (k * j) := by
  have hsub : (⟨cosRoot n j, cosRoot_mem_cycField n j⟩ : cycField n) =
      ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ ^ j + ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ ^ (-j) := by
    ext; rfl
  rw [hsub, map_add, map_zpow₀, map_zpow₀]
  change ((galAut n hk ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ : cycField n) : ℂ) ^ j +
    ((galAut n hk ⟨zetaCyc n, zetaCyc_mem_cycField n⟩ : cycField n) : ℂ) ^ (-j) = _
  rw [galAut_zetaCyc, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_neg, cosRoot_def]

/-- Reflection identity $\widetilde{B}_{n - j}^{(r)} = (-1)^r \widetilde{B}_j^{(r)}$. -/
theorem bernoulliTildeCoeff_sub {n r j : ℕ} (hn : 3 ≤ n)
    (hjn : j ≤ n - 1) :
    bernoulliTildeCoeff n r (n - j) = (-1 : ℚ) ^ r * bernoulliTildeCoeff n r j := by
  have hn0 : 0 < n := by omega
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  rw [bernoulliTildeCoeff_def, bernoulliTildeCoeff_def]
  have hdiv_eq : ∀ d ∈ n.divisors,
      (∑ k ∈ (Finset.Icc 1 (bernoulliBound n r)).filter
          (fun k ↦ Nat.gcd k n = d ∧ (k : ℤ) ≡ ((n - j : ℕ) : ℤ) [ZMOD (n / d : ℕ)]),
        (Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ))) =
      (-1 : ℚ) ^ r *
        ∑ k ∈ (Finset.Icc 1 (bernoulliBound n r)).filter
          (fun k ↦ Nat.gcd k n = d ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]),
        (Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    by_cases hdn_eq : d = n
    · rw [hdn_eq]
      have hdiv_self : ((n / n : ℕ) : ℤ) = 1 := by rw [Nat.div_self hn0]; rfl
      by_cases hodd : Odd r
      · have hzero (m : ℕ) : (Finset.Icc 1 (bernoulliBound n r)).filter
            (fun k ↦ Nat.gcd k n = n ∧ (k : ℤ) ≡ (m : ℤ) [ZMOD (n / n : ℕ)]) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, bernoulliBound_def, ite_eq_left hodd,
            Finset.notMem_empty, iff_false, not_and]
          intro hk1 hkd _
          have := Nat.le_of_dvd (by omega) (hkd ▸ Nat.gcd_dvd_left k n)
          omega
        rw [hzero (n - j), hzero j, Finset.sum_empty, mul_zero]
      · have heven : Even r := Nat.not_odd_iff_even.mp hodd
        have hsing (m : ℕ) : (Finset.Icc 1 (bernoulliBound n r)).filter
            (fun k ↦ Nat.gcd k n = n ∧ (k : ℤ) ≡ (m : ℤ) [ZMOD (n / n : ℕ)]) = {n} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, bernoulliBound_def, ite_eq_right hodd,
            hdiv_self, Int.modEq_one, and_true, Finset.mem_singleton]
          refine ⟨fun ⟨⟨hk1, hkn⟩, hgcd⟩ ↦ ?_, ?_⟩
          · exact le_antisymm hkn (Nat.le_of_dvd (by omega) (hgcd ▸ Nat.gcd_dvd_left k n))
          · intro h; rw [h]; exact ⟨⟨by omega, le_rfl⟩, Nat.gcd_self n⟩
        rw [hsing (n - j), hsing j, Finset.sum_singleton, heven.neg_one_pow, one_mul]
    · have hgcd_sub (k : ℕ) (hk : k ≤ n) : Nat.gcd (n - k) n = Nat.gcd k n := by
        refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
          (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
        · have h1 := Nat.gcd_dvd_left (n - k) n
          have h2 := Nat.gcd_dvd_right (n - k) n
          have hadd : n - k + k = n := Nat.sub_add_cancel hk
          exact (Nat.dvd_add_right h1).mp (by rw [hadd]; exact h2)
        · exact Nat.dvd_sub (Nat.gcd_dvd_right k n) (Nat.gcd_dvd_left k n)
      have hmod_iff (k : ℕ) (hk : k ≤ n) :
          (((n - k : ℕ) : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]) ↔
            ((k : ℤ) ≡ ((n - j : ℕ) : ℤ) [ZMOD (n / d : ℕ)]) := by
        have hsub : (j : ℤ) - ((n - k : ℕ) : ℤ) = -(((n - j : ℕ) : ℤ) - (k : ℤ)) := by
          rw [Nat.cast_sub hk, Nat.cast_sub (by omega : j ≤ n)]; ring
        rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, hsub, dvd_neg]
      have hlt_n {k : ℕ} (hk_le : k ≤ bernoulliBound n r) (hkd : Nat.gcd k n = d) :
          k ≤ n - 1 := by
        have hkn_le : k ≤ n := hk_le.trans (by rw [bernoulliBound_def]; split_ifs <;> omega)
        by_contra hge
        have hkeq : k = n := by omega
        subst hkeq; rw [Nat.gcd_self] at hkd; exact hdn_eq hkd.symm
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ n - k)
        (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · rcases Finset.mem_filter.mp hk with ⟨hk_icc, hgcd, hmod⟩
        rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hkb⟩
        have hkn1 : k ≤ n - 1 := hlt_n hkb hgcd
        have hsub_b : n - k ≤ bernoulliBound n r := by
          rw [bernoulliBound_def]; split_ifs <;> omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hsub_b⟩, (hgcd_sub k (by omega)).trans hgcd,
            (hmod_iff k (by omega)).mpr hmod⟩
      · have ha1 := hlt_n (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
          (Finset.mem_filter.mp ha).2.1
        have hb1 := hlt_n (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
          (Finset.mem_filter.mp hb).2.1
        omega
      · rcases Finset.mem_filter.mp hk with ⟨hk_icc, hgcd, hmod⟩
        rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hkb⟩
        have hkn1 : k ≤ n - 1 := hlt_n hkb hgcd
        have hsub_b : n - k ≤ bernoulliBound n r := by
          rw [bernoulliBound_def]; split_ifs <;> omega
        refine ⟨n - k, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hsub_b⟩, (hgcd_sub k (by omega)).trans hgcd,
            (hmod_iff (n - k) (by omega)).mp
              (by rwa [Nat.sub_sub_self (by omega)])⟩, by omega⟩
      · have hkn1 := hlt_n (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          (Finset.mem_filter.mp hk).2.1
        have hdiv : ((k : ℚ) / (n : ℚ)) = 1 - (((n - k : ℕ) : ℚ) / (n : ℚ)) := by
          rw [Nat.cast_sub (by omega)]; field_simp [hnQ]; ring
        rw [hdiv, Polynomial.bernoulli_eval_one_sub]
  have houter : (∑ d ∈ n.divisors, (μ d : ℚ) *
      ∑ k ∈ (Finset.Icc 1 (bernoulliBound n r)).filter
          (fun k ↦ Nat.gcd k n = d ∧ (k : ℤ) ≡ ((n - j : ℕ) : ℤ) [ZMOD (n / d : ℕ)]),
        (Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ))) =
      (-1 : ℚ) ^ r * ∑ d ∈ n.divisors, (μ d : ℚ) *
      ∑ k ∈ (Finset.Icc 1 (bernoulliBound n r)).filter
          (fun k ↦ Nat.gcd k n = d ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]),
        (Polynomial.bernoulli r).eval ((k : ℚ) / (n : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hdiv_eq d hd]; ring
  rw [houter]; ring

private lemma sum_coprime_Icc_eq_sum_halfResidues {n : ℕ} (hn : 3 ≤ n) {M : Type*}
    [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ Nat.Coprime j n), f j =
      ∑ j ∈ halfResidues n, (f j + f (n - j)) := by
  have hsub_mem {j : ℕ} (hj : j ∈ halfResidues n) :
      (n - j) ∈ (Finset.Icc 1 n).filter (fun j ↦ Nat.Coprime j n) ∧ ¬ (n - j ≤ n / 2) := by
    have h2j := two_mul_lt_of_mem_halfResidues hn hj
    rw [mem_halfResidues_iff] at hj
    have hcop : Nat.Coprime (n - j) n := by
      rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      exact ((ZMod.isUnit_iff_coprime j n).mpr hj.2.2).neg
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop⟩, by omega⟩
  have hpart : (Finset.Icc 1 n).filter (fun j ↦ Nat.Coprime j n) =
      halfResidues n ∪ (halfResidues n).image (fun j ↦ n - j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_halfResidues_iff, Finset.mem_union,
      Finset.mem_image]
    refine ⟨fun ⟨⟨hj1, hjn⟩, hcop⟩ ↦ ?_, ?_⟩
    · by_cases hle : j ≤ n / 2
      · exact Or.inl ⟨hj1, hle, hcop⟩
      · refine Or.inr ⟨n - j, ⟨?_, ?_, ?_⟩, by omega⟩
        · by_contra h0; have heq : j = n := by omega
          subst heq; rw [Nat.coprime_self] at hcop; omega
        · by_contra hgt
          have hgcd : j.gcd n = j := Nat.gcd_eq_left ⟨2, by omega⟩
          rw [hcop.gcd_eq_one] at hgcd; omega
        · rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub hjn, ZMod.natCast_self, zero_sub]
          exact ((ZMod.isUnit_iff_coprime j n).mpr hcop).neg
    · rintro (⟨hj1, hle, hcop⟩ | ⟨a, ⟨ha1, hale, hacop⟩, rfl⟩)
      · exact ⟨⟨hj1, by omega⟩, hcop⟩
      · have hm := Finset.mem_filter.mp
          (hsub_mem (mem_halfResidues_iff.mpr ⟨ha1, hale, hacop⟩)).1
        exact ⟨Finset.mem_Icc.mp hm.1, hm.2⟩
  have hdisj : Disjoint (halfResidues n) ((halfResidues n).image (fun j ↦ n - j)) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himg
    exact (hsub_mem hj).2 (mem_halfResidues_iff.mp hx).2.1
  have hinj : Set.InjOn (fun j ↦ n - j) (halfResidues n) := fun a ha b hb hab ↦ by
    dsimp only at hab
    have ha_lt := (pos_and_lt_of_mem_halfResidues hn ha).2
    have hb_lt := (pos_and_lt_of_mem_halfResidues hn hb).2
    omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]

/-- For square-free $n \ge 3$ and odd $r$,
$\mathrm{ct}_1^{(r)} = \sum_{j \in \mathcal{R}} \widetilde{B}_j^{(r)} s_j$. -/
theorem cotangentNum_one_eq_sum_sinRoot {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hodd : Odd r) :
    cotangentNum n r 1 =
      ∑ j ∈ halfResidues n, (bernoulliTildeCoeff n r j : ℂ) * sinRoot n (j : ℤ) := by
  have hr : 1 ≤ r := hodd.pos
  rw [cotangentNum_one_eq_sum_bernoulliTildeCoeff hn hsq hr,
    sum_coprime_Icc_eq_sum_halfResidues hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have ⟨_, hjlt⟩ := pos_and_lt_of_mem_halfResidues hn hj
  rw [bernoulliTildeCoeff_sub hn (by omega),
    hodd.neg_one_pow]
  have hz_sub : (zetaCyc n) ^ ((n - j : ℕ) : ℤ) = (zetaCyc n) ^ (-(j : ℤ)) :=
    zetaCyc_zpow_congr (by omega)
      (Int.modEq_iff_dvd.mpr ⟨-1, by rw [Nat.cast_sub hjlt.le]; ring⟩)
  rw [hz_sub, sinRoot_def]; push_cast; ring

/-- For square-free $n \ge 3$ and even $r \ge 2$,
$\mathrm{ct}_1^{(r)} = \sum_{j \in \mathcal{R}} \widetilde{B}_j^{(r)} c_j$. -/
theorem cotangentNum_one_eq_sum_cosRoot {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hr : 1 ≤ r) (heven : Even r) :
    cotangentNum n r 1 =
      ∑ j ∈ halfResidues n, (bernoulliTildeCoeff n r j : ℂ) * cosRoot n (j : ℤ) := by
  rw [cotangentNum_one_eq_sum_bernoulliTildeCoeff hn hsq hr,
    sum_coprime_Icc_eq_sum_halfResidues hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have ⟨_, hjlt⟩ := pos_and_lt_of_mem_halfResidues hn hj
  rw [bernoulliTildeCoeff_sub hn (by omega),
    heven.neg_one_pow]
  have hz_sub : (zetaCyc n) ^ ((n - j : ℕ) : ℤ) = (zetaCyc n) ^ (-(j : ℤ)) :=
    zetaCyc_zpow_congr (by omega)
      (Int.modEq_iff_dvd.mpr ⟨-1, by rw [Nat.cast_sub hjlt.le]; ring⟩)
  rw [hz_sub, cosRoot_def]; push_cast; ring


/-! ### Prime Specialization (Repaired Even-$r$ Sign) -/

/-- Prime specialization for odd $r$: when $n = p \ge 3$ is prime, $r$ is odd, and
$1 \le j \le p - 1$, $\widetilde{B}_j^{(r)} = (-1)^r \frac{2^r p^{r-1}}{r} B_r(j / p)$. -/
theorem bernoulliTildeCoeff_prime_odd {p r j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd : Odd r)
    (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) :
    bernoulliTildeCoeff p r j =
      ((-1 : ℚ) ^ r * 2 ^ r * (p : ℚ) ^ (r - 1) / (r : ℚ)) *
        (Polynomial.bernoulli r).eval ((j : ℚ) / (p : ℚ)) := by
  have hp0 : 0 < p := hp.pos
  have hjcop : Nat.Coprime j p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have hle := Nat.le_of_dvd (by omega) hd; omega).symm
  rw [bernoulliTildeCoeff_def, hp.divisors, Finset.sum_insert
    (Finset.notMem_singleton.mpr hp.ne_one.symm), Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
    Int.cast_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul]
  have hd1 : (Finset.Icc 1 (bernoulliBound p r)).filter
      (fun k ↦ Nat.gcd k p = 1 ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (p / 1 : ℕ)]) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, bernoulliBound_def, ite_eq_left hodd,
      Nat.div_one, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hk1, hkp⟩, _, hmod⟩ ↦ ?_, ?_⟩
    · exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.mp hmod) (by omega) (by omega)
    · intro h; rw [h]; exact ⟨⟨hj1, hjp⟩, hjcop.gcd_eq_one, Int.ModEq.rfl⟩
  have hdp : (Finset.Icc 1 (bernoulliBound p r)).filter
      (fun k ↦ Nat.gcd k p = p ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (p / p : ℕ)]) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, bernoulliBound_def, ite_eq_left hodd,
      Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hk1, hkp⟩ hgcd _
    have := Nat.le_of_dvd (by omega) (hgcd ▸ Nat.gcd_dvd_left k p)
    omega
  rw [hd1, hdp, Finset.sum_singleton, Finset.sum_empty, neg_zero, add_zero]

/-- Prime specialization for even $r \ge 2$: when $n = p \ge 3$ is prime and $1 \le j \le p - 1$,
the $d = p$ Möbius term carries $\mu(p) = -1$, giving
$\widetilde{B}_j^{(r)} = (-1)^r \frac{2^r p^{r-1}}{r} (B_r(j / p) - B_r(1))$. -/
theorem bernoulliTildeCoeff_prime_even {p r j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    (heven : Even r) (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) :
    bernoulliTildeCoeff p r j =
      ((-1 : ℚ) ^ r * 2 ^ r * (p : ℚ) ^ ((r : ℤ) - 1) / (r : ℚ)) *
        ((Polynomial.bernoulli r).eval ((j : ℚ) / (p : ℚ)) -
          (Polynomial.bernoulli r).eval (1 : ℚ)) := by
  have hp0 : 0 < p := hp.pos
  have hnotodd : ¬ Odd r := Nat.not_odd_iff_even.mpr heven
  have hjcop : Nat.Coprime j p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have hle := Nat.le_of_dvd (by omega) hd; omega).symm
  have hpow : (p : ℚ) ^ (r - 1) = (p : ℚ) ^ ((r : ℤ) - 1) := by
    rw [show ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [bernoulliTildeCoeff_def, hpow, hp.divisors, Finset.sum_insert
    (Finset.notMem_singleton.mpr hp.ne_one.symm), Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
    Int.cast_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul]
  have hd1 : (Finset.Icc 1 (bernoulliBound p r)).filter
      (fun k ↦ Nat.gcd k p = 1 ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (p / 1 : ℕ)]) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, bernoulliBound_def, ite_eq_right hnotodd,
      Nat.div_one, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hk1, hkp⟩, hgcd, hmod⟩ ↦ ?_, ?_⟩
    · have hknep : k ≠ p := by rintro rfl; rw [Nat.gcd_self] at hgcd; omega
      exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.mp hmod) (by omega) (by omega)
    · intro h; rw [h]; exact ⟨⟨hj1, by omega⟩, hjcop.gcd_eq_one, Int.ModEq.rfl⟩
  have hdiv_self : ((p / p : ℕ) : ℤ) = 1 := by rw [Nat.div_self hp0]; rfl
  have hdp : (Finset.Icc 1 (bernoulliBound p r)).filter
      (fun k ↦ Nat.gcd k p = p ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (p / p : ℕ)]) = {p} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, bernoulliBound_def, ite_eq_right hnotodd,
      hdiv_self, Int.modEq_one, and_true, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hk1, hkp⟩, hgcd⟩ ↦ ?_, ?_⟩
    · exact le_antisymm hkp (Nat.le_of_dvd (by omega) (hgcd ▸ Nat.gcd_dvd_left k p))
    · intro h; rw [h]; exact ⟨⟨by omega, le_rfl⟩, Nat.gcd_self p⟩
  rw [hd1, hdp, Finset.sum_singleton, Finset.sum_singleton,
    div_self (Nat.cast_ne_zero.mpr hp0.ne'), ← sub_eq_add_neg]

/-- Concrete counterexample at $p = 3$, $r = 2$, $j = 1$ comparing the true coefficient
$\widetilde{B}_1^{(2)} = -4/3$ with the $+B_2(1)$ expression $2/3$:
$\mathrm{ct}_1^{(2)} = \widetilde{B}_1^{(2)} c_1$ holds for $-4/3$ and fails for $2/3$. -/
theorem bernoulliTildeCoeff_prime_even_paper_counterexample :
    let paperFormula : ℚ :=
      ((-1 : ℚ) ^ 2 * 2 ^ 2 * (3 : ℚ) ^ (2 - 1) / (2 : ℚ)) *
        ((Polynomial.bernoulli 2).eval ((1 : ℚ) / (3 : ℚ)) +
          (Polynomial.bernoulli 2).eval (1 : ℚ))
    bernoulliTildeCoeff 3 2 1 = (-4 / 3 : ℚ) ∧
      paperFormula = (2 / 3 : ℚ) ∧
      bernoulliTildeCoeff 3 2 1 ≠ paperFormula ∧
      cotangentNum 3 2 1 = (bernoulliTildeCoeff 3 2 1 : ℂ) * cosRoot 3 1 ∧
      cotangentNum 3 2 1 ≠ (paperFormula : ℂ) * cosRoot 3 1 := by
  intro paperFormula
  have hB2 (x : ℚ) : (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
    rw [Polynomial.bernoulli_def]
    simp [Finset.sum_range_succ, bernoulli_eq_bernoulli'_of_ne_one]
    ring
  have htrue : bernoulliTildeCoeff 3 2 1 = (-4 / 3 : ℚ) := by
    rw [bernoulliTildeCoeff_prime_even (by decide) (by omega) (by omega) (by decide)
      (by omega) (by omega), hB2, hB2]
    norm_num
  have hpaper : paperFormula = (2 / 3 : ℚ) := by
    dsimp only [paperFormula]
    rw [hB2, hB2]
    norm_num
  have hcos : cosRoot 3 1 = (-1 : ℂ) := by
    rw [cosRoot_eq_two_mul_cos (by omega)]
    have hpi : (2 * (Real.pi : ℂ) * ((1 : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) =
        ((2 * Real.pi / 3 : ℝ) : ℂ) := by
      push_cast; ring
    have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hpi, ← Complex.ofReal_cos, h23, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hct : cotangentNum 3 2 1 = (bernoulliTildeCoeff 3 2 1 : ℂ) * cosRoot 3 1 := by
    have hR : halfResidues 3 = {1} := by decide
    have hsq3 : Squarefree 3 := Nat.prime_three.squarefree
    have hc1 := cotangentNum_one_eq_sum_cosRoot (n := 3) (r := 2) (by omega) hsq3 (by omega)
      (by decide)
    rw [hc1, hR, Finset.sum_singleton]
    rfl
  refine ⟨htrue, hpaper, ?_, hct, ?_⟩
  · rw [htrue, hpaper]; norm_num
  · rw [hct, htrue, hpaper, hcos]
    norm_num

end Papers.arxiv_2503_01349
