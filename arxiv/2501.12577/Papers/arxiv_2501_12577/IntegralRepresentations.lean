module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achariya Nilsrakoo, Weerayuth Nilsrakoo,
   "On the Integral Representations of the $k$-Pell and $k$-Pell-Lucas Numbers",
   arXiv:2501.12577, https://arxiv.org/abs/2501.12577. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12577.Binet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Integral Representations for $P_{k,\ell n}$ and $Q_{k,\ell n}$

This module formalizes Theorems 3.1 and 3.5 and Corollaries 3.2, 3.3, 3.4, 3.6, and 3.7 of
Achariya Nilsrakoo and Weerayuth Nilsrakoo, *On the Integral Representations of the $k$-Pell and
$k$-Pell-Lucas Numbers* (`arXiv:2501.12577`, Thai Journal of Mathematics 23 No. 1 (2025) 9-19).

## Main declarations

* `Papers.arxiv_2501_12577.kPell_mul_eq_integral`: Theorem 3.1,
  integral representation of $P_{k,\ell n}$.
* `Papers.arxiv_2501_12577.kPell_two_mul_eq_integral`,
  `Papers.arxiv_2501_12577.kPell_two_mul_add_one_eq_integral`: Corollary 3.2, integral
  representations of $P_{k,2n}$ and $P_{k,2n+1}$.
* `Papers.arxiv_2501_12577.pell_mul_eq_integral`: Corollary 3.3 ($k = 1$ specialization to
  Pell numbers $P_{\ell n}$).
* `Papers.arxiv_2501_12577.fib_mul_eq_integral`: Corollary 3.4 ($k = 4$ specialization to
  Fibonacci numbers $F_{\ell n}$).
* `Papers.arxiv_2501_12577.kPellLucas_mul_eq_integral`: Theorem 3.5, integral representation of
  $Q_{k,\ell n}$.
* `Papers.arxiv_2501_12577.pellLucas_mul_eq_integral`: Corollary 3.6 ($k = 1$ specialization
  to Pell-Lucas numbers $Q_{\ell n}$).
* `Papers.arxiv_2501_12577.lucas_mul_eq_integral`: Corollary 3.7 ($k = 4$ specialization to
  Lucas numbers $L_{\ell n}$).

## Source correspondence

* `main.tex` (`arXiv:2501.12577`):
  * `\label{C-k-Pell-Theorem1}` (Theorem 3.1, `\eqref{ckPell}`, lines 243-247):
    `kPell_mul_eq_integral`.
  * Corollary 3.2 (`\eqref{ckPelleven}`, lines 268-279):
    `kPell_two_mul_eq_integral`, `kPell_two_mul_add_one_eq_integral`.
  * Corollary 3.3 (lines 302-306): `pell_mul_eq_integral`.
  * Corollary 3.4 (lines 310-314): `fib_mul_eq_integral`.
  * `\label{C-k-Pell-Lucas-Theorem1}` (Theorem 3.5, `\eqref{ckPell-Lucas}`, lines 325-329):
    `kPellLucas_mul_eq_integral`.
  * Corollary 3.6 (lines 363-367): `pellLucas_mul_eq_integral`.
  * Corollary 3.7 (lines 369-373): `lucas_mul_eq_integral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_12577

/-! ### Elementary affine-power interval integrals -/

private lemma hasDerivAt_affine_pow (a b : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ (a + b * t) ^ (m + 1))
      (((m : ℝ) + 1) * b * (a + b * x) ^ m) x := by
  have hlin : HasDerivAt (fun t ↦ a + b * t) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add a
  induction m with
  | zero =>
    simpa using hlin
  | succ m ih =>
    have hmul := ih.mul hlin
    convert hmul using 1
    · funext t
      simp only [Pi.mul_apply]
      ring
    · push_cast
      ring

private lemma integral_affine_pow (a b : ℝ) (hb : b ≠ 0) (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (a + b * x) ^ m =
      ((a + b) ^ (m + 1) - (a - b) ^ (m + 1)) / (((m : ℝ) + 1) * b) := by
  have hden : ((m : ℝ) + 1) * b ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ (a + b * t) ^ (m + 1) / (((m : ℝ) + 1) * b))
        ((a + b * x) ^ m) x := by
    intro x _
    have h := (hasDerivAt_affine_pow a b m x).div_const (((m : ℝ) + 1) * b)
    convert h using 1
    field_simp [hden]
  have hint : IntervalIntegrable (fun x ↦ (a + b * x) ^ m) MeasureTheory.volume (-1 : ℝ) 1 :=
    (Continuous.pow (continuous_const.add (continuous_const.mul continuous_id))
      m).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_affine_mul_zpow_neg_one (a b : ℝ) (hb : b ≠ 0) :
    ∫ x in (-1 : ℝ)..1, (a + b * x) * (a + b * x) ^ (-1 : ℤ) = 2 := by
  have hne : ∀ x : ℝ, x ≠ -a / b → a + b * x ≠ 0 := by
    intro x hx h0
    apply hx
    rw [eq_div_iff hb]
    linarith
  have hae : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.uIoc (-1 : ℝ) 1 → (a + b * x) * (a + b * x) ^ (-1 : ℤ) = 1 := by
    have hcompl : ∀ᵐ x ∂MeasureTheory.volume, x ∈ ({-a / b} : Set ℝ)ᶜ := by
      rw [MeasureTheory.ae_iff]
      simp only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq]
      exact MeasureTheory.measure_singleton (-a / b)
    filter_upwards [hcompl] with x hx _
    have hx' : x ≠ -a / b := by simpa using hx
    rw [zpow_neg_one, mul_inv_cancel₀ (hne x hx')]
  rw [intervalIntegral.integral_congr_ae hae]
  simp [sub_neg_eq_add]
  norm_num

private lemma integral_affine_by_parts (a b : ℝ) (hb : b ≠ 0) (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (a + ((m : ℝ) + 2) * b * x) * (a + b * x) ^ m =
      ((a + b) ^ (m + 1) * (a + ((m : ℝ) + 2) * b) -
          (a - b) ^ (m + 1) * (a - ((m : ℝ) + 2) * b)) / (((m : ℝ) + 1) * b) -
        (((m : ℝ) + 2) / ((m : ℝ) + 1)) * ∫ x in (-1 : ℝ)..1, (a + b * x) ^ (m + 1) := by
  have hden : ((m : ℝ) + 1) * b ≠ 0 := by positivity
  let u : ℝ → ℝ := fun x ↦ a + ((m : ℝ) + 2) * b * x
  let u' : ℝ → ℝ := fun _ ↦ ((m : ℝ) + 2) * b
  let v : ℝ → ℝ := fun x ↦ (a + b * x) ^ (m + 1) / (((m : ℝ) + 1) * b)
  let v' : ℝ → ℝ := fun x ↦ (a + b * x) ^ m
  have hu_cont : ContinuousOn u (Set.uIcc (-1 : ℝ) 1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hv_cont : ContinuousOn v (Set.uIcc (-1 : ℝ) 1) :=
    ((Continuous.pow (continuous_const.add (continuous_const.mul continuous_id))
      (m + 1)).div_const (((m : ℝ) + 1) * b)).continuousOn
  have hu_deriv : ∀ x ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt u (u' x) x := by
    intro x _
    simpa [u, u'] using ((hasDerivAt_id x).const_mul (((m : ℝ) + 2) * b)).const_add a
  have hv_deriv : ∀ x ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt v (v' x) x := by
    intro x _
    dsimp [v, v']
    have h := (hasDerivAt_affine_pow a b m x).div_const (((m : ℝ) + 1) * b)
    convert h using 1
    field_simp [hden]
  have hu'_int : IntervalIntegrable u' MeasureTheory.volume (-1 : ℝ) 1 :=
    continuous_const.intervalIntegrable (-1) 1
  have hv'_int : IntervalIntegrable v' MeasureTheory.volume (-1 : ℝ) 1 :=
    (Continuous.pow (continuous_const.add (continuous_const.mul continuous_id))
      m).intervalIntegrable (-1) 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hprod :
      (∫ x in (-1 : ℝ)..1, u' x * v x) =
        (((m : ℝ) + 2) / ((m : ℝ) + 1)) * ∫ x in (-1 : ℝ)..1, (a + b * x) ^ (m + 1) := by
    have hfun : (fun x ↦ u' x * v x) =
        (fun x ↦ (((m : ℝ) + 2) / ((m : ℝ) + 1)) * (a + b * x) ^ (m + 1)) := by
      funext x
      dsimp [u', v]
      field_simp [hb]
    rw [hfun, intervalIntegral.integral_const_mul]
  change ∫ x in (-1 : ℝ)..1, u x * v' x = _
  rw [hibp, hprod]
  dsimp [u, v]
  ring

/-! ### Theorem 3.1 and Corollaries 3.2, 3.3, and 3.4 -/

/-- **Theorem 3.1** (`\label{C-k-Pell-Theorem1}`, `\eqref{ckPell}`):
For non-negative integers $k, \ell, n$ with $k \neq 0$,
$$P_{k,\ell n} = \frac{n P_{k,\ell}}{2^n} \int_{-1}^{1}
  \left(Q_{k,\ell} + 2\sqrt{1+k}\, P_{k,\ell} x\right)^{n-1}\,dx.$$ -/
theorem kPell_mul_eq_integral {k : ℕ} (hk : k ≠ 0) (ℓ n : ℕ) :
    (kPell k (ℓ * n) : ℝ) =
      ((n : ℝ) * (kPell k ℓ : ℝ) / (2 : ℝ) ^ n) *
        ∫ x in (-1 : ℝ)..1,
          ((kPellLucas k ℓ : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) ^
            ((n : ℤ) - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    cases ℓ with
    | zero => simp
    | succ l =>
      have hP_pos : (0 : ℝ) < (kPell k (l + 1) : ℝ) := by
        exact_mod_cast kPell_pos hk (Nat.succ_ne_zero l)
      have hsqrt_pos : 0 < Real.sqrt (1 + (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hb : 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k (l + 1) : ℝ) ≠ 0 := by positivity
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      simp only [hexp, zpow_natCast]
      rw [integral_affine_pow (kPellLucas k (l + 1) : ℝ)
        (2 * Real.sqrt (1 + (k : ℝ)) * (kPell k (l + 1) : ℝ)) hb m]
      rw [kPellLucas_add_two_mul_sqrt_mul_kPell, kPellLucas_sub_two_mul_sqrt_mul_kPell]
      have hbinet := kPell_binet k ((l + 1) * (m + 1))
      have hden : 2 * Real.sqrt (1 + (k : ℝ)) ≠ 0 := by positivity
      have hphi : phiK k ^ ((l + 1) * (m + 1)) ≠ 0 := pow_ne_zero _ (phiK_ne_zero k)
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hbinet, hm1, mul_pow, mul_pow, ← pow_mul, div_pow, ← pow_mul, ← pow_mul]
      field_simp [hden, hP_pos.ne', hphi]

/-- **Corollary 3.2 (i)** (`\eqref{ckPelleven}`):
For non-negative integers $k, n$ with $k \neq 0$,
$$P_{k,2n} = n \int_{-1}^{1} \left(k + 2 + 2\sqrt{1+k}\,x\right)^{n-1}\,dx.$$ -/
theorem kPell_two_mul_eq_integral {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    (kPell k (2 * n) : ℝ) =
      (n : ℝ) *
        ∫ x in (-1 : ℝ)..1,
          ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) ^ ((n : ℤ) - 1) := by
  have h := kPell_mul_eq_integral hk 2 n
  have hP2 : (kPell k 2 : ℝ) = 2 := by
    simp [kPell_add_two]
  have hQ2 : (kPellLucas k 2 : ℝ) = 2 * ((k : ℝ) + 2) := by
    have hnat : kPellLucas k 2 = 2 * (k + 2) := by
      simp only [kPellLucas_add_two, Nat.zero_add, kPellLucas_one, kPellLucas_zero]
      ring
    exact_mod_cast hnat
  rw [h, hP2, hQ2]
  have hfun :
      (fun x : ℝ ↦
        (2 * ((k : ℝ) + 2) + 2 * Real.sqrt (1 + (k : ℝ)) * 2 * x) ^ ((n : ℤ) - 1)) =
      (fun x : ℝ ↦
        (2 : ℝ) ^ ((n : ℤ) - 1) *
          ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) ^ ((n : ℤ) - 1)) := by
    funext x
    have hlin : 2 * ((k : ℝ) + 2) + 2 * Real.sqrt (1 + (k : ℝ)) * 2 * x =
        2 * ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) := by ring
    rw [hlin, mul_zpow]
  rw [hfun, intervalIntegral.integral_const_mul]
  have hpow : (2 : ℝ) ^ ((n : ℤ) - 1) / (2 : ℝ) ^ n = (1 / 2 : ℝ) := by
    have hz : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℤ) := (zpow_natCast (2 : ℝ) n).symm
    rw [hz, ← zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
    have hsub : (n : ℤ) - 1 - (n : ℤ) = -1 := by omega
    rw [hsub, zpow_neg_one]
    norm_num
  calc
    (n : ℝ) * 2 / (2 : ℝ) ^ n *
        ((2 : ℝ) ^ ((n : ℤ) - 1) *
          ∫ x in (-1 : ℝ)..1,
            ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) ^ ((n : ℤ) - 1))
      = (n : ℝ) * 2 * ((2 : ℝ) ^ ((n : ℤ) - 1) / (2 : ℝ) ^ n) *
          ∫ x in (-1 : ℝ)..1,
            ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) ^ ((n : ℤ) - 1) := by ring
    _ = (n : ℝ) *
          ∫ x in (-1 : ℝ)..1,
            ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) ^ ((n : ℤ) - 1) := by
        rw [hpow]
        ring

/-- **Corollary 3.2 (ii)**:
For non-negative integers $k, n$ with $k \neq 0$,
$$P_{k,2n+1} = \frac{1}{2} \int_{-1}^{1}
  \left(2n + k + 2 + 2(n+1)\sqrt{1+k}\,x\right)
  \left(k + 2 + 2\sqrt{1+k}\,x\right)^{n-1}\,dx.$$ -/
theorem kPell_two_mul_add_one_eq_integral {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    (kPell k (2 * n + 1) : ℝ) =
      (1 / 2 : ℝ) *
        ∫ x in (-1 : ℝ)..1,
          (2 * (n : ℝ) + (k : ℝ) + 2 + 2 * ((n : ℝ) + 1) * Real.sqrt (1 + (k : ℝ)) * x) *
            ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) ^ ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    have hsqrt_pos : 0 < Real.sqrt (1 + (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hb : 2 * Real.sqrt (1 + (k : ℝ)) ≠ 0 := by positivity
    have h0 : ((0 : ℤ) - 1) = -1 := by omega
    simp only [kPell_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_add, h0]
    have hfun :
        (fun x : ℝ ↦
          ((k : ℝ) + 2 + 2 * 1 * Real.sqrt (1 + (k : ℝ)) * x) *
            ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) ^ (-1 : ℤ)) =
        (fun x : ℝ ↦
          ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) *
            ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) ^ (-1 : ℤ)) := by
      funext x
      ring
    rw [hfun, integral_affine_mul_zpow_neg_one ((k : ℝ) + 2) (2 * Real.sqrt (1 + (k : ℝ))) hb]
    norm_num
  | succ m =>
    have hrec : (kPell k (2 * (m + 1) + 1) : ℝ) =
        (1 / 2 : ℝ) * ((kPell k (2 * (m + 2)) : ℝ) - (k : ℝ) * (kPell k (2 * (m + 1)) : ℝ)) := by
      have h2 := kPell_add_two k (2 * (m + 1))
      have hidx : 2 * (m + 1) + 2 = 2 * (m + 2) := by omega
      rw [hidx] at h2
      have h2r : (kPell k (2 * (m + 2)) : ℝ) =
          2 * (kPell k (2 * (m + 1) + 1) : ℝ) + (k : ℝ) * (kPell k (2 * (m + 1)) : ℝ) := by
        exact_mod_cast h2
      linarith
    have hev1 := kPell_two_mul_eq_integral hk (m + 1)
    have hev2 := kPell_two_mul_eq_integral hk (m + 2)
    have hexp1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    have hexp2 : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
    simp only [hexp1, hexp2, zpow_natCast] at hev1 hev2 ⊢
    rw [hrec, hev2, hev1]
    have hint1 : IntervalIntegrable
        (fun x ↦ ((m + 2 : ℕ) : ℝ) * ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) ^ (m + 1))
        MeasureTheory.volume (-1 : ℝ) 1 :=
      (Continuous.mul continuous_const
        (Continuous.pow (continuous_const.add (continuous_const.mul continuous_id))
          (m + 1))).intervalIntegrable (-1) 1
    have hint2 : IntervalIntegrable
        (fun x ↦ (k : ℝ) * (((m + 1 : ℕ) : ℝ) *
          ((k : ℝ) + 2 + 2 * Real.sqrt (1 + (k : ℝ)) * x) ^ m))
        MeasureTheory.volume (-1 : ℝ) 1 :=
      (Continuous.mul continuous_const (Continuous.mul continuous_const
        (Continuous.pow (continuous_const.add (continuous_const.mul continuous_id))
          m))).intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    push_cast
    rw [pow_succ]
    ring

/-- **Corollary 3.3** (\cite{ANil2024}, Theorem 3.1):
For non-negative integers $\ell, n$,
$$P_{\ell n} = \frac{n P_\ell}{2^n} \int_{-1}^{1} (Q_\ell + 2\sqrt{2}\, P_\ell x)^{n-1}\,dx.$$ -/
theorem pell_mul_eq_integral (ℓ n : ℕ) :
    (pell (ℓ * n) : ℝ) =
      ((n : ℝ) * (pell ℓ : ℝ) / (2 : ℝ) ^ n) *
        ∫ x in (-1 : ℝ)..1,
          ((pellLucas ℓ : ℝ) + 2 * Real.sqrt 2 * (pell ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by
  have h := kPell_mul_eq_integral (by decide : (1 : ℕ) ≠ 0) ℓ n
  simp only [pell_def, pellLucas_def]
  rw [h]
  norm_num

/-- **Corollary 3.4** (\cite{Ste2022}, Theorem 2.1):
For non-negative integers $\ell, n$,
$$F_{\ell n} = \frac{n F_\ell}{2^n} \int_{-1}^{1} (L_\ell + \sqrt{5}\, F_\ell x)^{n-1}\,dx.$$ -/
theorem fib_mul_eq_integral (ℓ n : ℕ) :
    (Nat.fib (ℓ * n) : ℝ) =
      ((n : ℝ) * (Nat.fib ℓ : ℝ) / (2 : ℝ) ^ n) *
        ∫ x in (-1 : ℝ)..1,
          ((lucas ℓ : ℝ) + Real.sqrt 5 * (Nat.fib ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    cases ℓ with
    | zero => simp
    | succ l =>
      have h := kPell_mul_eq_integral (by decide : (4 : ℕ) ≠ 0) (l + 1) (m + 1)
      have hP_ln : (kPell 4 ((l + 1) * (m + 1)) : ℝ) =
          (2 : ℝ) ^ ((l + 1) * (m + 1) - 1) * (Nat.fib ((l + 1) * (m + 1)) : ℝ) := by
        exact_mod_cast kPell_four_eq_two_pow_mul_fib ((l + 1) * (m + 1))
      have hP_l : (kPell 4 (l + 1) : ℝ) = (2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ) := by
        simpa using (by exact_mod_cast kPell_four_eq_two_pow_mul_fib (l + 1) :
          (kPell 4 (l + 1) : ℝ) = (2 : ℝ) ^ (l + 1 - 1) * (Nat.fib (l + 1) : ℝ))
      have hQ_l : (kPellLucas 4 (l + 1) : ℝ) = (2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) := by
        exact_mod_cast kPellLucas_four_eq_two_pow_mul_lucas (l + 1)
      have h5 : (1 : ℝ) + ((4 : ℕ) : ℝ) = 5 := by norm_num
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      simp only [hexp, zpow_natCast] at h ⊢
      rw [hP_ln, hP_l, hQ_l, h5] at h
      have hfun :
          (fun x : ℝ ↦
            ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) +
              2 * Real.sqrt 5 * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) * x) ^ m) =
          (fun x : ℝ ↦
            ((2 : ℝ) ^ (l + 1)) ^ m *
              ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^ m) := by
        funext x
        have hlin :
            (2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) +
              2 * Real.sqrt 5 * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) * x =
            (2 : ℝ) ^ (l + 1) *
              ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) := by ring
        rw [hlin, mul_pow]
      rw [hfun, intervalIntegral.integral_const_mul] at h
      have hpow_ne : (2 : ℝ) ^ ((l + 1) * (m + 1) - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hpow_eq :
          (2 : ℝ) ^ ((l + 1) * (m + 1) - 1) =
            (2 : ℝ) ^ l * ((2 : ℝ) ^ (l + 1)) ^ m := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have hmul : (l + 1) * (m + 1) = l + (l + 1) * m + 1 := by ring
        rw [hmul, Nat.add_sub_cancel]
      apply mul_left_cancel₀ hpow_ne
      rw [h, hpow_eq]
      ring

/-! ### Theorem 3.5 and Corollaries 3.6 and 3.7 -/

/-- **Theorem 3.5** (`\label{C-k-Pell-Lucas-Theorem1}`, `\eqref{ckPell-Lucas}`):
For non-negative integers $k, \ell, n$ with $k \neq 0$,
$$Q_{k,\ell n} = \frac{1}{2^n} \int_{-1}^{1}
  \left(Q_{k,\ell} + 2(n+1)\sqrt{1+k}\, P_{k,\ell} x\right)
  \left(Q_{k,\ell} + 2\sqrt{1+k}\, P_{k,\ell} x\right)^{n-1}\,dx.$$ -/
theorem kPellLucas_mul_eq_integral {k : ℕ} (hk : k ≠ 0) (ℓ n : ℕ) :
    (kPellLucas k (ℓ * n) : ℝ) =
      (1 / (2 : ℝ) ^ n) *
        ∫ x in (-1 : ℝ)..1,
          ((kPellLucas k ℓ : ℝ) +
              2 * ((n : ℝ) + 1) * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) *
            ((kPellLucas k ℓ : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) ^
              ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    cases ℓ with
    | zero =>
      simp [sub_neg_eq_add]
      norm_num
    | succ l =>
      have hP_pos : (0 : ℝ) < (kPell k (l + 1) : ℝ) := by
        exact_mod_cast kPell_pos hk (Nat.succ_ne_zero l)
      have hsqrt_pos : 0 < Real.sqrt (1 + (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hb : 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k (l + 1) : ℝ) ≠ 0 := by positivity
      simp only [Nat.mul_zero, kPellLucas_zero, Nat.cast_ofNat, pow_zero, div_one, one_mul,
        Nat.cast_zero, zero_add, mul_one]
      exact (integral_affine_mul_zpow_neg_one (kPellLucas k (l + 1) : ℝ)
        (2 * Real.sqrt (1 + (k : ℝ)) * (kPell k (l + 1) : ℝ)) hb).symm
  | succ m =>
    cases ℓ with
    | zero =>
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      simp only [kPellLucas_zero, kPell_zero, Nat.cast_ofNat, Nat.cast_zero,
        mul_zero, zero_mul, add_zero, hexp, zpow_natCast, intervalIntegral.integral_const,
        smul_eq_mul]
      have htwo : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
      rw [htwo]
      have hpow : (2 : ℝ) * ((2 : ℝ) * (2 : ℝ) ^ m) = (2 : ℝ) * (2 : ℝ) ^ (m + 1) := by ring
      rw [hpow, one_div_mul_eq_div, mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)]
    | succ l =>
      have hP_pos : (0 : ℝ) < (kPell k (l + 1) : ℝ) := by
        exact_mod_cast kPell_pos hk (Nat.succ_ne_zero l)
      have hsqrt_pos : 0 < Real.sqrt (1 + (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      set a : ℝ := (kPellLucas k (l + 1) : ℝ)
      set b : ℝ := 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k (l + 1) : ℝ)
      have hb : b ≠ 0 := by dsimp [b]; positivity
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      have hlin_rewrite :
          (fun x : ℝ ↦
            (a + 2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt (1 + (k : ℝ)) *
                (kPell k (l + 1) : ℝ) * x) *
              (a + b * x) ^ (((m + 1 : ℕ) : ℤ) - 1)) =
          (fun x : ℝ ↦ (a + ((m : ℝ) + 2) * b * x) * (a + b * x) ^ m) := by
        funext x
        rw [hexp, zpow_natCast]
        dsimp [b]
        push_cast
        ring
      change (kPellLucas k ((l + 1) * (m + 1)) : ℝ) =
        (1 / (2 : ℝ) ^ (m + 1)) *
          ∫ x in (-1 : ℝ)..1,
            (a + 2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt (1 + (k : ℝ)) *
                (kPell k (l + 1) : ℝ) * x) *
              (a + b * x) ^ (((m + 1 : ℕ) : ℤ) - 1)
      rw [hlin_rewrite, integral_affine_by_parts a b hb m]
      have hnext := kPell_mul_eq_integral hk (l + 1) (m + 2)
      have hexp2 : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
      simp only [hexp2, zpow_natCast] at hnext
      have hint_next :
          ∫ x in (-1 : ℝ)..1, (a + b * x) ^ (m + 1) =
            (2 : ℝ) ^ (m + 2) * (kPell k ((l + 1) * (m + 2)) : ℝ) /
              (((m + 2 : ℕ) : ℝ) * (kPell k (l + 1) : ℝ)) := by
        have hP_ne : (kPell k (l + 1) : ℝ) ≠ 0 := hP_pos.ne'
        have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        change ∫ x in (-1 : ℝ)..1,
          ((kPellLucas k (l + 1) : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k (l + 1) : ℝ) * x) ^
            (m + 1) = _
        rw [hnext]
        field_simp [hP_ne, hm2_ne]
      rw [hint_next]
      have hab_plus : a + b = 2 * phiK k ^ (l + 1) :=
        kPellLucas_add_two_mul_sqrt_mul_kPell k (l + 1)
      have hab_minus : a - b = 2 * ((-(k : ℝ)) ^ (l + 1) / phiK k ^ (l + 1)) :=
        kPellLucas_sub_two_mul_sqrt_mul_kPell k (l + 1)
      rw [hab_plus, hab_minus]
      have hadd_lem := two_mul_kPell_add k ((l + 1) * (m + 1)) (l + 1)
      have hidx_add : (l + 1) * (m + 1) + (l + 1) = (l + 1) * (m + 2) := by ring
      rw [hidx_add] at hadd_lem
      have hbinet_P := kPell_binet k ((l + 1) * (m + 1))
      have hbinet_Q := kPellLucas_binet k ((l + 1) * (m + 1))
      have hden : 2 * Real.sqrt (1 + (k : ℝ)) ≠ 0 := by positivity
      have hphi_l : phiK k ^ (l + 1) ≠ 0 := pow_ne_zero _ (phiK_ne_zero k)
      have hphi_lm : phiK k ^ ((l + 1) * (m + 1)) ≠ 0 := pow_ne_zero _ (phiK_ne_zero k)
      have hP_ne : (kPell k (l + 1) : ℝ) ≠ 0 := hP_pos.ne'
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [a, b] at *
      rw [mul_pow, mul_pow, ← pow_mul, div_pow, ← pow_mul, ← pow_mul]
      have hP_express :
          phiK k ^ ((l + 1) * (m + 1)) - (-(k : ℝ)) ^ ((l + 1) * (m + 1)) /
              phiK k ^ ((l + 1) * (m + 1)) =
            2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ((l + 1) * (m + 1)) : ℝ) := by
        rw [hbinet_P]
        field_simp [hden]
      have hQ_express :
          phiK k ^ ((l + 1) * (m + 1)) + (-(k : ℝ)) ^ ((l + 1) * (m + 1)) /
              phiK k ^ ((l + 1) * (m + 1)) =
            (kPellLucas k ((l + 1) * (m + 1)) : ℝ) :=
        hbinet_Q.symm
      have hphi_eq : phiK k ^ ((l + 1) * (m + 1)) =
          ((kPellLucas k ((l + 1) * (m + 1)) : ℝ) +
            2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ((l + 1) * (m + 1)) : ℝ)) / 2 := by
        linarith
      have hneg_eq : (-(k : ℝ)) ^ ((l + 1) * (m + 1)) / phiK k ^ ((l + 1) * (m + 1)) =
          ((kPellLucas k ((l + 1) * (m + 1)) : ℝ) -
            2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ((l + 1) * (m + 1)) : ℝ)) / 2 := by
        linarith
      rw [hneg_eq, hphi_eq]
      push_cast
      field_simp [hden, hP_ne, hm1_ne, hm2_ne]
      linear_combination 8 * Real.sqrt (1 + (k : ℝ)) * (2 : ℝ) ^ m * hadd_lem

/-- **Corollary 3.6** (\cite{ANil2024}, Theorem 3.4):
For non-negative integers $\ell, n$,
$$Q_{\ell n} = \frac{1}{2^n} \int_{-1}^{1}
  \left(Q_\ell + 2\sqrt{2}(n+1) P_\ell x\right)
  \left(Q_\ell + 2\sqrt{2}\, P_\ell x\right)^{n-1}\,dx.$$ -/
theorem pellLucas_mul_eq_integral (ℓ n : ℕ) :
    (pellLucas (ℓ * n) : ℝ) =
      (1 / (2 : ℝ) ^ n) *
        ∫ x in (-1 : ℝ)..1,
          ((pellLucas ℓ : ℝ) + 2 * Real.sqrt 2 * ((n : ℝ) + 1) * (pell ℓ : ℝ) * x) *
            ((pellLucas ℓ : ℝ) + 2 * Real.sqrt 2 * (pell ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by
  have h := kPellLucas_mul_eq_integral (by decide : (1 : ℕ) ≠ 0) ℓ n
  simp only [pell_def, pellLucas_def]
  rw [h]
  norm_num
  congr 1
  ext x
  ring

/-- **Corollary 3.7** (\cite{Ste2022}, Theorem 2.2):
For non-negative integers $\ell, n$,
$$L_{\ell n} = \frac{1}{2^n} \int_{-1}^{1}
  \left(L_\ell + \sqrt{5}(n+1) F_\ell x\right)
  \left(L_\ell + \sqrt{5}\, F_\ell x\right)^{n-1}\,dx.$$ -/
theorem lucas_mul_eq_integral (ℓ n : ℕ) :
    (lucas (ℓ * n) : ℝ) =
      (1 / (2 : ℝ) ^ n) *
        ∫ x in (-1 : ℝ)..1,
          ((lucas ℓ : ℝ) + Real.sqrt 5 * ((n : ℝ) + 1) * (Nat.fib ℓ : ℝ) * x) *
            ((lucas ℓ : ℝ) + Real.sqrt 5 * (Nat.fib ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    cases ℓ with
    | zero =>
      simp [sub_neg_eq_add]
      norm_num
    | succ l =>
      have hF_pos : (0 : ℝ) < (Nat.fib (l + 1) : ℝ) := by
        exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos l)
      have hb : Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) ≠ 0 := by positivity
      simp only [Nat.mul_zero, lucas_zero, Nat.cast_ofNat, pow_zero, div_one, one_mul,
        Nat.cast_zero, zero_add, mul_one]
      exact (integral_affine_mul_zpow_neg_one (lucas (l + 1) : ℝ)
        (Real.sqrt 5 * (Nat.fib (l + 1) : ℝ)) hb).symm
  | succ m =>
    cases ℓ with
    | zero =>
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      simp only [lucas_zero, Nat.fib_zero, Nat.cast_ofNat, Nat.cast_zero,
        mul_zero, zero_mul, add_zero, hexp, zpow_natCast, intervalIntegral.integral_const,
        smul_eq_mul]
      have htwo : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
      rw [htwo]
      have hpow : (2 : ℝ) * ((2 : ℝ) * (2 : ℝ) ^ m) = (2 : ℝ) * (2 : ℝ) ^ (m + 1) := by ring
      rw [hpow, one_div_mul_eq_div, mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)]
    | succ l =>
      have h := kPellLucas_mul_eq_integral (by decide : (4 : ℕ) ≠ 0) (l + 1) (m + 1)
      have hQ_ln : (kPellLucas 4 ((l + 1) * (m + 1)) : ℝ) =
          (2 : ℝ) ^ ((l + 1) * (m + 1)) * (lucas ((l + 1) * (m + 1)) : ℝ) := by
        exact_mod_cast kPellLucas_four_eq_two_pow_mul_lucas ((l + 1) * (m + 1))
      have hP_l : (kPell 4 (l + 1) : ℝ) = (2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ) := by
        simpa using (by exact_mod_cast kPell_four_eq_two_pow_mul_fib (l + 1) :
          (kPell 4 (l + 1) : ℝ) = (2 : ℝ) ^ (l + 1 - 1) * (Nat.fib (l + 1) : ℝ))
      have hQ_l : (kPellLucas 4 (l + 1) : ℝ) = (2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) := by
        exact_mod_cast kPellLucas_four_eq_two_pow_mul_lucas (l + 1)
      have h5 : (1 : ℝ) + ((4 : ℕ) : ℝ) = 5 := by norm_num
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      simp only [hexp, zpow_natCast] at h ⊢
      rw [hQ_ln, hP_l, hQ_l, h5] at h
      have hfun :
          (fun x : ℝ ↦
            ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) +
                2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt 5 *
                  ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) * x) *
              ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) +
                2 * Real.sqrt 5 * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) * x) ^ m) =
          (fun x : ℝ ↦
            ((2 : ℝ) ^ (l + 1)) ^ (m + 1) *
              (((lucas (l + 1) : ℝ) +
                  Real.sqrt 5 * (((m + 1 : ℕ) : ℝ) + 1) * (Nat.fib (l + 1) : ℝ) * x) *
                ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^ m)) := by
        funext x
        have hlin1 :
            (2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) +
              2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt 5 *
                ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) * x =
            (2 : ℝ) ^ (l + 1) *
              ((lucas (l + 1) : ℝ) +
                Real.sqrt 5 * (((m + 1 : ℕ) : ℝ) + 1) * (Nat.fib (l + 1) : ℝ) * x) := by ring
        have hlin2 :
            (2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) +
              2 * Real.sqrt 5 * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) * x =
            (2 : ℝ) ^ (l + 1) *
              ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) := by ring
        rw [hlin1, hlin2, mul_pow, pow_succ]
        ring
      rw [hfun, intervalIntegral.integral_const_mul] at h
      have hpow_ne : (2 : ℝ) ^ ((l + 1) * (m + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hpow_eq : ((2 : ℝ) ^ (l + 1)) ^ (m + 1) = (2 : ℝ) ^ ((l + 1) * (m + 1)) := by
        rw [← pow_mul]
      rw [hpow_eq] at h
      apply mul_left_cancel₀ hpow_ne
      rw [h]
      ring

end Papers.arxiv_2501_12577
