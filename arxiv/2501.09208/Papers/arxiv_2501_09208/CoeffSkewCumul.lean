module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.LagrangeInversion

/-!
# Cumulative Skew-Shape Coefficient Extractions (Section 9: Lemmas 29–36)

This file formalizes Section 9 (Lemmas 29–36) of Christian Krattenthaler's
*Refined enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths*
(`arXiv:2501.09208v2`), extracting `[z^n]` from each summand of the `x = y = α = 1`
specializations `(9.1)` (`t < f`) and `(9.2)` (`f ≤ t`) of Proposition 10 via Lagrange inversion
(`Theorem 11`) and the `1 + z + z^2 = 1 + z (1 + z)` expansion (`coeff_trinom_pow_mul`).

Every formal sum `\sum_{k ≥ L}` in Section 9 is finitely supported on `k ≤ n` because all lower
binomial indices have the form `n - k - s` with `s ≥ 1`, which are negative for `k > n` (and even
for `k ≥ n`). We therefore express each sum over `Finset.Icc L n` and verify upper-bound
invariance (`zchoose_sub_sub_eq_zero_of_lt`, `sum_Icc_eq_of_gt_zero`).

## Main declarations

* `Papers.arxiv_2501_09208.zchoose_sub_sub_eq_zero_of_lt`,
  `Papers.arxiv_2501_09208.sum_Icc_eq_of_gt_zero`: finite-support / upper-bound invariance
  helpers connecting `Finset.Icc L n` to the paper's infinite sums over `k ≥ L`.
* `Papers.arxiv_2501_09208.coeff_skew_cumul_lt_term2`: Lemma 29 (`\TTC`).
* `Papers.arxiv_2501_09208.coeff_skew_cumul_lt_term3`: repaired Lemma 30 (`\TTD`), retaining
  `n - k - 2 * t - 1` from `(1 - (z^2)^t) = 1 - z^(2*t)`.
* `Papers.arxiv_2501_09208.lemma30_printed_counterexample`: explicit counterexample over `ℚ`
  at `f = 2, t = 1, n = 4` showing that the LHS equals `5` while the printed RHS equals `4 ≠ 5`.
* `Papers.arxiv_2501_09208.coeff_skew_cumul_lt_term4`: Lemma 31 (`\TTE`).
* `Papers.arxiv_2501_09208.coeff_skew_cumul_lt_term5`: Lemma 32 (`\TTF`).
* `Papers.arxiv_2501_09208.coeff_skew_cumul_term6`: Lemma 33 (`\TTG`).
* `Papers.arxiv_2501_09208.coeff_skew_cumul_lt_term7`: Lemma 34 (`\TTH`).
* `Papers.arxiv_2501_09208.coeff_skew_cumul_ge_term2`: Lemma 35 (`\TTI`).
* `Papers.arxiv_2501_09208.coeff_skew_cumul_ge_term4`,
  `Papers.arxiv_2501_09208.coeff_skew_cumul_ge_term4_zpow`: Lemma 36 (`\TTJ`).

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`), Section 9:
* Lemma 29 (`\TTC`, lines 4826–4869): `coeff_skew_cumul_lt_term2`.
* Lemma 30 (`\TTD`, lines 4871–4921): `coeff_skew_cumul_lt_term3`,
  `lemma30_printed_counterexample`.
* Lemma 31 (`\TTE`, lines 4923–4983): `coeff_skew_cumul_lt_term4`.
* Lemma 32 (`\TTF`, lines 4985–5050): `coeff_skew_cumul_lt_term5`.
* Lemma 33 (`\TTG`, lines 5052–5081): `coeff_skew_cumul_term6`.
* Lemma 34 (`\TTH`, lines 5083–5122): `coeff_skew_cumul_lt_term7`.
* Lemma 35 (`\TTI`, lines 5146–5181): `coeff_skew_cumul_ge_term2`.
* Lemma 36 (`\TTJ`, lines 5183–5225): `coeff_skew_cumul_ge_term4`,
  `coeff_skew_cumul_ge_term4_zpow`.

## Formalization notes

* Section 9, Lemma 30 (`arXiv:2501.09208v2`, lines 4871–4921): in line 4902 of the proof,
  substituting `z ↦ z M(z)` into `(1 - (z^2 M^2(z))^t) / (1 - z^2 M^2(z))` pulls back to
  `(1 - z^(2t)) / (1 - z^2)`, which is printed as `(1 - z^t) / (1 - z^2)`. Consequently the
  second binomial coefficient in the statement should have lower index `n - k - 2t - 1` rather
  than `n - k - t - 1`. At `f = 2, t = 1, n = 4` (within the standing assumptions `n ≥ 1`,
  `f ≥ 1`, `0 ≤ t < f`), the left-hand side equals `5` whereas the printed right-hand side
  evaluates to `4` (`lemma30_printed_counterexample`). The repaired identity holds for all
  `n, f, t : ℕ` (`coeff_skew_cumul_lt_term3`).
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Finite-support helpers for Section 9 binomial sums -/

/-- For any integer upper index `a` and natural numbers `n < k`, `s`, the binomial coefficient
`zchoose a ((n : ℤ) - k - s)` vanishes. -/
theorem zchoose_sub_sub_eq_zero_of_lt (a : ℤ) {n k : ℕ} (s : ℕ) (h : n < k) :
    zchoose a ((n : ℤ) - k - s) = 0 :=
  zchoose_of_neg (by omega)

/-- Any sum over `Finset.Icc L N` whose summands vanish for `k > M` (with `M ≤ N`) agrees with
the truncated sum over `Finset.Icc L M`. -/
theorem sum_Icc_eq_of_gt_zero {α : Type*} [AddCommMonoid α] {L M N : ℕ} (hMN : M ≤ N)
    {f : ℕ → α} (hf : ∀ k, M < k → f k = 0) :
    ∑ k ∈ Finset.Icc L M, f k = ∑ k ∈ Finset.Icc L N, f k := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hMN) fun k hk hnot ↦ ?_
  simp only [Finset.mem_Icc] at hk hnot
  exact hf k (by omega)

/-! ### Laurent-series algebra and `x = y = α = 1` Lagrange-inversion helpers -/

private theorem one_add_single_ne_zero {K : Type*} [Field K] :
    (1 + single 1 (1 : K) : K⸨X⸩) ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  simp at hc

private theorem one_sub_single_ne_zero {K : Type*} [Field K] :
    (1 - single 1 (1 : K) : K⸨X⸩) ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  simp at hc

private theorem one_sub_single_sq_ne_zero {K : Type*} [Field K] :
    (1 - single 1 (1 : K) ^ 2 : K⸨X⸩) ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  simp [pow_two, single_mul_single] at hc

private theorem single_one_pow {K : Type*} [Field K] (k : ℕ) :
    (single 1 (1 : K) : K⸨X⸩) ^ k = single (k : ℤ) 1 := by
  induction k with
  | zero => simp [HahnSeries.single_zero_one]
  | succ k ih =>
    rw [pow_succ, ih, single_mul_single, mul_one, Nat.cast_succ]

private theorem coeff_one_add_single_zpow {K : Type*} [Field K] (m k : ℤ) :
    ((1 + single 1 (1 : K) : K⸨X⸩) ^ m).coeff k = (zchoose m k : K) := by
  have h := coeff_one_add_C_mul_X_zpow (1 : K) m k
  simp only [HahnSeries.C_one, one_mul, one_pow, mul_one] at h
  rw [h]
  split_ifs with hk
  · rw [zchoose_of_neg hk, Int.cast_zero]
  · rfl

private theorem coeff_one_add_single_zpow_neg {K : Type*} [Field K] (m : ℤ) {r : ℤ} (hr : r < 0) :
    ((1 + single 1 (1 : K) : K⸨X⸩) ^ m).coeff r = 0 := by
  rw [coeff_one_add_single_zpow, zchoose_of_neg hr, Int.cast_zero]

private theorem coeff_one_sub_pow_mul_one_add_single_zpow {K : Type*} [Field K] (d : ℕ)
    (m k : ℤ) :
    ((1 - single 1 (1 : K) ^ d : K⸨X⸩) * (1 + single 1 1) ^ m).coeff k =
      (zchoose m k - zchoose m (k - d) : K) := by
  rw [sub_mul, one_mul, single_one_pow, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
    one_mul, coeff_one_add_single_zpow, coeff_one_add_single_zpow]

private theorem coeff_one_sub_pow_mul_one_add_single_zpow_neg {K : Type*} [Field K] (d : ℕ)
    (m : ℤ) {r : ℤ} (hr : r < 0) :
    ((1 - single 1 (1 : K) ^ d : K⸨X⸩) * (1 + single 1 1) ^ m).coeff r = 0 := by
  rw [coeff_one_sub_pow_mul_one_add_single_zpow, zchoose_of_neg hr,
    zchoose_of_neg (by omega : r - d < 0), Int.cast_zero, sub_self]

private theorem coeff_trinom_pow_mul_neg {K : Type*} [Field K] (m : ℕ) {F : K⸨X⸩}
    (hF : ∀ r : ℤ, r < 0 → F.coeff r = 0) {r : ℤ} (hr : r < 0) :
    ((single 1 (1 : K) / (1 + single 1 1 + single 1 1 ^ 2)) ^ m * F).coeff r = 0 := by
  let d : K⟦X⟧ := 1 + PowerSeries.X + PowerSeries.X ^ 2
  have hd : IsUnit d := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [d])
  let invD : K⟦X⟧ := (hd.unit⁻¹ : K⟦X⟧ˣ).val
  have hinvD_mul : invD * d = 1 := by
    have hspec : (hd.unit : K⟦X⟧ˣ).val = d := hd.unit_spec
    change (hd.unit⁻¹ : K⟦X⟧ˣ).val * d = 1
    conv_lhs => rhs; rw [← hspec]
    exact Units.inv_mul _
  have hd_coe : (d : K⸨X⸩) = 1 + single 1 1 + single 1 1 ^ 2 := by simp [d]
  have hinv_coe : (invD : K⸨X⸩) = (1 + single 1 1 + single 1 1 ^ 2)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hd_coe, ← PowerSeries.coe_mul, hinvD_mul, PowerSeries.coe_one]
  have hpow_coe : (single 1 (1 : K) / (1 + single 1 1 + single 1 1 ^ 2)) ^ m =
      (((PowerSeries.X * invD) ^ m : K⟦X⟧) : K⸨X⸩) := by
    rw [PowerSeries.coe_pow, PowerSeries.coe_mul, PowerSeries.coe_X, hinv_coe, div_eq_mul_inv]
  rw [hpow_coe, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hij' := Finset.mem_antidiagonal.mp hij
  by_cases h1 : ij.1 < 0
  · rw [PowerSeries.coeff_coe, ite_eq_left h1, zero_mul]
  · rw [hF ij.2 (by omega), mul_zero]

private theorem motzkinCoord_one_subst_trinom {K : Type*} [Field K] :
    TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)
      (single 1 1 / (1 + single 1 1 + single 1 1 ^ 2)) =
      single 1 1 / (1 - single 1 1) := by
  simpa only [HahnSeries.C_one, one_mul] using
    motzkinCoord_laurentSubst_div_one_sub_x (1 : K) 1 1

/-- Specialization of `coeff_subst_z_mul_motzkinGF` at `x = y = α = 1`:
`[z^n] g(z M(z)) = [z^n] (g(z) * ((1 - z) * (1 + z)^(2n - 1)))`. -/
private theorem coeff_subst_motzkin_one {K : Type*} [Field K] (g : K⸨X⸩) (n : ℕ) :
    (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1) g).coeff (n : ℤ) =
      (g * ((1 - single 1 1) * (1 + single 1 1) ^ (2 * (n : ℤ) - 1))).coeff (n : ℤ) := by
  rw [coeff_subst_z_mul_motzkinGF]
  let z : K⸨X⸩ := single 1 1
  have h1z : (1 + z : K⸨X⸩) ≠ 0 := one_add_single_ne_zero
  have hquad : (1 + HahnSeries.C (1 + 1 : K) * z + HahnSeries.C (1 : K) * z ^ 2 : K⸨X⸩) =
      (1 + z) ^ 2 := by
    rw [map_add, HahnSeries.C_one]; ring
  have hsq : (1 - HahnSeries.C (1 : K) * z ^ 2 : K⸨X⸩) = (1 - z) * (1 + z) := by
    rw [HahnSeries.C_one]; ring
  have hpow : ((1 + z) ^ 2) ^ ((n : ℤ) - 1) = (1 + z) ^ (2 * (n : ℤ) - 2) := by
    rw [← zpow_natCast (1 + z) 2, ← zpow_mul]; congr 1; omega
  have hcomb : (1 + z) ^ (2 * (n : ℤ) - 2) * (1 + z) = (1 + z) ^ (2 * (n : ℤ) - 1) := by
    rw [← zpow_add_one₀ h1z]; congr 1; omega
  congr 1
  change g * (1 + HahnSeries.C (1 + 1 : K) * z + HahnSeries.C (1 : K) * z ^ 2) ^ ((n : ℤ) - 1) *
      (1 - HahnSeries.C (1 : K) * z ^ 2) = g * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 1))
  rw [hquad, hpow, hsq]
  calc g * (1 + z) ^ (2 * (n : ℤ) - 2) * ((1 - z) * (1 + z))
      = g * ((1 - z) * ((1 + z) ^ (2 * (n : ℤ) - 2) * (1 + z))) := by ring
    _ = g * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 1)) := by rw [hcomb]

private theorem zpow_div_sq {K : Type*} [Field K] {a : K⸨X⸩} (ha : a ≠ 0) (m : ℤ) :
    a ^ m / a ^ 2 = a ^ (m - 2) := by
  rw [div_eq_mul_inv, ← zpow_natCast a 2, ← zpow_neg, ← zpow_add₀ ha,
    show m + -((2 : ℕ) : ℤ) = m - 2 by omega]

/-- Simplification for integrands with denominator `(1 + z)^2`. -/
private theorem div_one_add_sq_mul_kernel {K : Type*} [Field K] (A : K⸨X⸩) (n : ℕ) :
    A / (1 + single 1 1) ^ 2 * ((1 - single 1 1) * (1 + single 1 1) ^ (2 * (n : ℤ) - 1)) =
      A * ((1 - single 1 1) * (1 + single 1 1) ^ (2 * (n : ℤ) - 3)) := by
  let z : K⸨X⸩ := single 1 1
  have hdiv := zpow_div_sq (one_add_single_ne_zero (K := K)) (2 * (n : ℤ) - 1)
  rw [show 2 * (n : ℤ) - 1 - 2 = 2 * (n : ℤ) - 3 by omega] at hdiv
  calc A / (1 + z) ^ 2 * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 1))
      = A * ((1 - z) * ((1 + z) ^ (2 * (n : ℤ) - 1) / (1 + z) ^ 2)) := by ring
    _ = A * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 3)) := by rw [hdiv]

/-- Simplification for integrands with denominator `(1 + z) * (1 - z^2)`. -/
private theorem div_one_add_mul_one_sub_sq_mul_kernel {K : Type*} [Field K] (A : K⸨X⸩) (n : ℕ) :
    A / ((1 + single 1 1) * (1 - single 1 1 ^ 2)) *
        ((1 - single 1 1) * (1 + single 1 1) ^ (2 * (n : ℤ) - 1)) =
      A * (1 + single 1 1) ^ (2 * (n : ℤ) - 3) := by
  let z : K⸨X⸩ := single 1 1
  have h1z : (1 + z : K⸨X⸩) ≠ 0 := one_add_single_ne_zero
  have h1mz : (1 - z : K⸨X⸩) ≠ 0 := one_sub_single_ne_zero
  have hfac : (1 + z) * (1 - z ^ 2) = (1 - z) * (1 + z) ^ 2 := by ring
  have hdiv := zpow_div_sq h1z (2 * (n : ℤ) - 1)
  rw [show 2 * (n : ℤ) - 1 - 2 = 2 * (n : ℤ) - 3 by omega] at hdiv
  change A / ((1 + z) * (1 - z ^ 2)) * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 1)) =
    A * (1 + z) ^ (2 * (n : ℤ) - 3)
  rw [hfac]
  calc A / ((1 - z) * (1 + z) ^ 2) * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 1))
      = A * ((1 - z) / (1 - z)) * ((1 + z) ^ (2 * (n : ℤ) - 1) / (1 + z) ^ 2) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = A * 1 * (1 + z) ^ (2 * (n : ℤ) - 3) := by rw [div_self h1mz, hdiv]
    _ = A * (1 + z) ^ (2 * (n : ℤ) - 3) := by ring

/-! ### Reusable trinomial-power extraction templates -/

/-- Template 1 (Lemmas 31–32): for `m ≥ 1`, `s n : ℕ`, and `M : ℤ`,
`[z^n] (z^s * (z / (1 + z + z^2))^m * (1 + z)^M)` equals the finite sum over `k ∈ Icc m n` of
`(-1)^(k - m) * C(k - 1, m - 1) * C(M + k - m, n - k - s)`. -/
private theorem coeff_pow_mul_trinom_pow_mul_one_add_zpow {K : Type*} [Field K] {m : ℕ}
    (hm : 1 ≤ m) (s n : ℕ) (M : ℤ) :
    ((single 1 (1 : K) : K⸨X⸩) ^ s * (single 1 1 / (1 + single 1 1 + single 1 1 ^ 2)) ^ m *
        (1 + single 1 1) ^ M).coeff (n : ℤ) =
      ∑ k ∈ Finset.Icc m n,
        ((-1 : ℤ) ^ (k - m) * zchoose ((k : ℤ) - 1) ((m : ℤ) - 1) *
          zchoose (M + k - m) ((n : ℤ) - k - s) : K) := by
  let z : K⸨X⸩ := single 1 1
  let T : K⸨X⸩ := z / (1 + z + z ^ 2)
  change (z ^ s * T ^ m * (1 + z) ^ M).coeff (n : ℤ) = _
  rw [mul_assoc, single_one_pow, HahnSeries.coeff_single_mul, one_mul]
  by_cases hns : n < s
  · rw [coeff_trinom_pow_mul_neg m (fun r hr ↦ coeff_one_add_single_zpow_neg M hr) (by omega)]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [zchoose_of_neg (by omega : (n : ℤ) - k - s < 0), Int.cast_zero, mul_zero]
  · set N : ℕ := n - s with hN_def
    have hN_cast : (n : ℤ) - (s : ℤ) = (N : ℤ) := by omega
    rw [hN_cast, coeff_trinom_pow_mul hm N ((1 + z) ^ M)
      (fun r hr ↦ coeff_one_add_single_zpow_neg M hr)]
    have hterm : ∀ k ∈ Finset.Icc m N,
        ((-1 : ℤ) ^ (k - m) * zchoose ((k : ℤ) - 1) ((m : ℤ) - 1) : K) *
            (z ^ k * (1 + z) ^ (k - m) * (1 + z) ^ M).coeff (N : ℤ) =
          ((-1 : ℤ) ^ (k - m) * zchoose ((k : ℤ) - 1) ((m : ℤ) - 1) *
            zchoose (M + k - m) ((n : ℤ) - k - s) : K) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hpow : (1 + z) ^ (k - m) * (1 + z) ^ M = (1 + z) ^ (M + (k : ℤ) - m) := by
        rw [← zpow_natCast (1 + z) (k - m), ← zpow_add₀ one_add_single_ne_zero]
        congr 1; omega
      have hmul : z ^ k * (1 + z) ^ (k - m) * (1 + z) ^ M =
          single (k : ℤ) 1 * (1 + z) ^ (M + (k : ℤ) - m) := by
        rw [mul_assoc, hpow, single_one_pow]
      rw [hmul, HahnSeries.coeff_single_mul, one_mul, coeff_one_add_single_zpow,
        show (N : ℤ) - k = (n : ℤ) - k - s by omega]
    rw [Finset.sum_congr rfl hterm]
    exact sum_Icc_eq_of_gt_zero (by omega : N ≤ n) fun k hk ↦ by
      rw [zchoose_of_neg (by omega : (n : ℤ) - k - s < 0), Int.cast_zero, mul_zero]

/-- Template 2 (Lemmas 29, 30, 36): for `m ≥ 1`, `s d n : ℕ`, and `M : ℤ`,
`[z^n] (z^s * (z^m - (z / (1 + z + z^2))^m) * ((1 - z^d) * (1 + z)^M))` equals the finite sum
over `k ∈ Icc (m + 1) n` of
`(-1)^(k - m + 1) * C(k - 1, m - 1) * (C(M + k - m, n - k - s) - C(M + k - m, n - k - s - d))`. -/
private theorem coeff_pow_mul_sub_trinom_pow_mul_diff_zpow {K : Type*} [Field K] {m : ℕ}
    (hm : 1 ≤ m) (s d n : ℕ) (M : ℤ) :
    ((single 1 (1 : K) : K⸨X⸩) ^ s *
        (single 1 1 ^ m - (single 1 1 / (1 + single 1 1 + single 1 1 ^ 2)) ^ m) *
        ((1 - single 1 1 ^ d) * (1 + single 1 1) ^ M)).coeff (n : ℤ) =
      ∑ k ∈ Finset.Icc (m + 1) n,
        ((-1 : ℤ) ^ (k - m + 1) * zchoose ((k : ℤ) - 1) ((m : ℤ) - 1) *
          (zchoose (M + k - m) ((n : ℤ) - k - s) -
            zchoose (M + k - m) ((n : ℤ) - k - s - d)) : K) := by
  let z : K⸨X⸩ := single 1 1
  let T : K⸨X⸩ := z / (1 + z + z ^ 2)
  let F : K⸨X⸩ := (1 - z ^ d) * (1 + z) ^ M
  have hF : ∀ r : ℤ, r < 0 → F.coeff r = 0 := fun r hr ↦
    coeff_one_sub_pow_mul_one_add_single_zpow_neg d M hr
  change (z ^ s * (z ^ m - T ^ m) * F).coeff (n : ℤ) = _
  rw [mul_assoc, single_one_pow, HahnSeries.coeff_single_mul, one_mul, sub_mul,
    HahnSeries.coeff_sub]
  by_cases hns : n < s
  · have h1 : (z ^ m * F).coeff ((n : ℤ) - s) = 0 := by
      rw [single_one_pow, HahnSeries.coeff_single_mul, one_mul, hF _ (by omega)]
    have h2 : (T ^ m * F).coeff ((n : ℤ) - s) = 0 :=
      coeff_trinom_pow_mul_neg m hF (by omega)
    rw [h1, h2, sub_self]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [zchoose_of_neg (by omega : (n : ℤ) - k - s < 0),
      zchoose_of_neg (by omega : (n : ℤ) - k - s - d < 0),
      Int.cast_zero, sub_self, mul_zero]
  · set N : ℕ := n - s with hN_def
    have hN_cast : (n : ℤ) - (s : ℤ) = (N : ℤ) := by omega
    rw [hN_cast, coeff_trinom_pow_mul hm N F hF]
    by_cases hNm : N < m
    · have h1 : (z ^ m * F).coeff (N : ℤ) = 0 := by
        rw [single_one_pow, HahnSeries.coeff_single_mul, one_mul, hF _ (by omega)]
      rw [h1, Finset.Icc_eq_empty (by omega : ¬m ≤ N), Finset.sum_empty, sub_self]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      rw [zchoose_of_neg (by omega : (n : ℤ) - k - s < 0),
        zchoose_of_neg (by omega : (n : ℤ) - k - s - d < 0),
        Int.cast_zero, sub_self, mul_zero]
    · have hIcc : Finset.Icc m N = insert m (Finset.Icc (m + 1) N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Icc (m + 1) N := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hkm : ((-1 : ℤ) ^ (m - m) * zchoose ((m : ℤ) - 1) ((m : ℤ) - 1) : K) *
          (z ^ m * (1 + z) ^ (m - m) * F).coeff (N : ℤ) = (z ^ m * F).coeff (N : ℤ) := by
        have hzc : zchoose ((m : ℤ) - 1) ((m : ℤ) - 1) = 1 := by
          rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, zchoose_natCast_natCast,
            Nat.choose_self, Nat.cast_one]
        simp [hzc]
      rw [hkm, sub_add_cancel_left, ← Finset.sum_neg_distrib]
      have hterm : ∀ k ∈ Finset.Icc (m + 1) N,
          -(((-1 : ℤ) ^ (k - m) * zchoose ((k : ℤ) - 1) ((m : ℤ) - 1) : K) *
              (z ^ k * (1 + z) ^ (k - m) * F).coeff (N : ℤ)) =
            ((-1 : ℤ) ^ (k - m + 1) * zchoose ((k : ℤ) - 1) ((m : ℤ) - 1) *
              (zchoose (M + k - m) ((n : ℤ) - k - s) -
                zchoose (M + k - m) ((n : ℤ) - k - s - d)) : K) := by
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        have hpow : (1 + z) ^ (k - m) * (1 + z) ^ M = (1 + z) ^ (M + (k : ℤ) - m) := by
          rw [← zpow_natCast (1 + z) (k - m), ← zpow_add₀ one_add_single_ne_zero]
          congr 1; omega
        have hFmul : z ^ k * (1 + z) ^ (k - m) * F =
            single (k : ℤ) 1 * ((1 - z ^ d) * (1 + z) ^ (M + (k : ℤ) - m)) := by
          dsimp only [F]
          rw [← single_one_pow k, ← hpow]
          ring
        rw [hFmul, HahnSeries.coeff_single_mul, one_mul,
          coeff_one_sub_pow_mul_one_add_single_zpow,
          show (N : ℤ) - k = (n : ℤ) - k - s by omega,
          show (n : ℤ) - k - s - d = (n : ℤ) - k - s - d by rfl,
          pow_succ]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      exact sum_Icc_eq_of_gt_zero (by omega : N ≤ n) fun k hk ↦ by
        rw [zchoose_of_neg (by omega : (n : ℤ) - k - s < 0),
          zchoose_of_neg (by omega : (n : ℤ) - k - s - d < 0),
          Int.cast_zero, sub_self, mul_zero]

/-! ### Section 9 (`t < f`): Lemmas 29–34 -/

/-- **Lemma 29 (`\TTC`)**: `[z^n]` coefficient of the second term of Eq. `(9.1)` (`x = y = α = 1`).
Holds over any field `K` and for all `n, f, t : ℕ`. -/
theorem coeff_skew_cumul_lt_term2 {K : Type*} [Field K] (n f t : ℕ) :
    (((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t + 1) *
        ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ f -
          (single 1 1 / (1 - single 1 1)) ^ f)) /
      (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2).coeff (n : ℤ) =
      ∑ k ∈ Finset.Icc (f + 1) n,
        ((-1 : ℤ) ^ (k - f + 1) * zchoose ((k : ℤ) - 1) ((f : ℤ) - 1) *
          (zchoose (2 * (n : ℤ) - 3 + k - f) ((n : ℤ) - k - t - 1) -
            zchoose (2 * (n : ℤ) - 3 + k - f) ((n : ℤ) - k - t - 2)) : K) := by
  by_cases hf : f = 0
  · subst hf
    simp only [pow_zero, sub_self, mul_zero, zero_div, HahnSeries.coeff_zero, Nat.cast_zero,
      zero_sub]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [zchoose_of_neg (by omega : (-1 : ℤ) < 0), Int.cast_zero, mul_zero, zero_mul]
  · let φ := TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)
    let z : K⸨X⸩ := single 1 1
    let T : K⸨X⸩ := z / (1 + z + z ^ 2)
    let g : K⸨X⸩ := (z ^ (t + 1) * (z ^ f - T ^ f)) / (1 + z) ^ 2
    have hg : φ g =
        ((z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t + 1) *
          ((z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ f - (z / (1 - z)) ^ f)) /
        (1 + z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 := by
      simp only [g, z, T]
      rw [map_div₀, map_mul, map_sub, map_pow, map_pow, map_pow, map_pow, map_add, map_one φ,
        motzkinCoord_laurentSubst_single, motzkinCoord_one_subst_trinom]
    rw [← hg, coeff_subst_motzkin_one]
    dsimp only [g]
    rw [div_one_add_sq_mul_kernel]
    have h := coeff_pow_mul_sub_trinom_pow_mul_diff_zpow (K := K) (by omega : 1 ≤ f) (t + 1) 1 n
      (2 * (n : ℤ) - 3)
    simp only [pow_one] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (n : ℤ) - k - ((t + 1 : ℕ) : ℤ) = (n : ℤ) - k - t - 1 by omega,
      show (n : ℤ) - k - t - 1 - ((1 : ℕ) : ℤ) = (n : ℤ) - k - t - 2 by omega]

/-- **Lemma 30 (`\TTD`, repaired form)**: `[z^n]` coefficient of the third term of Eq. `(9.1)`
(`x = y = α = 1`), retaining `n - k - 2 * t - 1` from `1 - (z^2)^t = 1 - z^(2*t)` rather than
the printed `n - k - t - 1`. Holds over any field `K` and for all `n, f, t : ℕ`. -/
theorem coeff_skew_cumul_lt_term3 {K : Type*} [Field K] (n f t : ℕ) :
    ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
        ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f - t) -
          (single 1 1 / (1 - single 1 1)) ^ (f - t)) /
        (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩))) *
      ((1 - (single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2) ^ t) /
        (1 - single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2))).coeff (n : ℤ) =
      ∑ k ∈ Finset.Icc (f - t + 1) n,
        ((-1 : ℤ) ^ (k - (f - t) + 1) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
          (zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 1) -
            zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2 * t - 1)) : K) := by
  by_cases htf : t < f
  · let φ := TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)
    let z : K⸨X⸩ := single 1 1
    let T : K⸨X⸩ := z / (1 + z + z ^ 2)
    let g : K⸨X⸩ := (z * (z ^ (f - t) - T ^ (f - t)) / (1 + z)) *
      ((1 - (z ^ 2) ^ t) / (1 - z ^ 2))
    have hz : φ z = z * (motzkinGF (1 : K) 1 1 : K⸨X⸩) := motzkinCoord_laurentSubst_single 1 1 1
    have hT : φ T = z / (1 - z) := motzkinCoord_one_subst_trinom
    have hg : φ g =
        ((z * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
          ((z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f - t) - (z / (1 - z)) ^ (f - t)) /
          (1 + z * (motzkinGF (1 : K) 1 1 : K⸨X⸩))) *
        ((1 - (z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2) ^ t) /
          (1 - z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2))) := by
      simp only [g, map_mul, map_div₀, map_sub, map_add, map_pow, map_one, hz, hT]
      rw [show (z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 =
        z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2 by ring]
    rw [← hg, coeff_subst_motzkin_one]
    have hrew : g * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 1)) =
        z ^ 1 * (z ^ (f - t) - T ^ (f - t)) *
          ((1 - z ^ (2 * t)) * (1 + z) ^ (2 * (n : ℤ) - 3)) := by
      have hker := div_one_add_mul_one_sub_sq_mul_kernel
        (z * (z ^ (f - t) - T ^ (f - t)) * (1 - (z ^ 2) ^ t)) n
      have halg : g = (z * (z ^ (f - t) - T ^ (f - t)) * (1 - (z ^ 2) ^ t)) /
          ((1 + z) * (1 - z ^ 2)) := by
        simp only [g, div_eq_mul_inv, mul_inv]; ring
      rw [halg, hker, ← pow_mul, pow_one]
      ring
    rw [hrew]
    have h := coeff_pow_mul_sub_trinom_pow_mul_diff_zpow (K := K) (by omega : 1 ≤ f - t) 1
      (2 * t) n (2 * (n : ℤ) - 3)
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((f - t : ℕ) : ℤ) - 1 = (f : ℤ) - t - 1 by omega,
      show 2 * (n : ℤ) - 3 + k - ((f - t : ℕ) : ℤ) = 2 * (n : ℤ) + k - f + t - 3 by omega,
      show (n : ℤ) - k - ((1 : ℕ) : ℤ) = (n : ℤ) - k - 1 by omega,
      show (n : ℤ) - k - 1 - ((2 * t : ℕ) : ℤ) = (n : ℤ) - k - 2 * t - 1 by push_cast; omega]
  · have hft0 : f - t = 0 := by omega
    rw [hft0]
    simp only [pow_zero, sub_self, mul_zero, zero_div, zero_mul, HahnSeries.coeff_zero]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [zchoose_of_neg (by omega : (f : ℤ) - t - 1 < 0), Int.cast_zero, mul_zero, zero_mul]

/-- **Explicit counterexample for printed Lemma 30 at `f = 2, t = 1, n = 4`**: over `ℚ`, the
left-hand side equals `5`, whereas the printed right-hand side (with lower index `n - k - t - 1`)
evaluates to `4 ≠ 5`. -/
theorem lemma30_printed_counterexample :
    ((single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) *
        ((single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)) ^ (2 - 1) -
          (single 1 1 / (1 - single 1 1)) ^ (2 - 1)) /
        (1 + single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩))) *
      ((1 - (single 1 1 ^ 2 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) ^ 2) ^ 1) /
        (1 - single 1 1 ^ 2 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) ^ 2))).coeff (4 : ℤ) = 5 ∧
    (∑ k ∈ Finset.Icc (2 - 1 + 1) 4,
      ((-1 : ℤ) ^ (k - (2 - 1) + 1) * zchoose ((k : ℤ) - 1) ((2 : ℤ) - 1 - 1) *
        (zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 1) -
          zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 1 - 1)) : ℚ)) = 4 ∧
    ((single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) *
        ((single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)) ^ (2 - 1) -
          (single 1 1 / (1 - single 1 1)) ^ (2 - 1)) /
        (1 + single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩))) *
      ((1 - (single 1 1 ^ 2 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) ^ 2) ^ 1) /
        (1 - single 1 1 ^ 2 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) ^ 2))).coeff (4 : ℤ) ≠
    (∑ k ∈ Finset.Icc (2 - 1 + 1) 4,
      ((-1 : ℤ) ^ (k - (2 - 1) + 1) * zchoose ((k : ℤ) - 1) ((2 : ℤ) - 1 - 1) *
        (zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 1) -
          zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 1 - 1)) : ℚ)) := by
  have hIccNat : (Finset.Icc (2 - 1 + 1) 4 : Finset ℕ) = {2, 3, 4} := by decide
  have hIccInt : (Finset.Icc (2 - 1 + 1) 4 : Finset ℤ) = {2, 3, 4} := by decide
  have hlhs :
      ((single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) *
          ((single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)) ^ (2 - 1) -
            (single 1 1 / (1 - single 1 1)) ^ (2 - 1)) /
          (1 + single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩))) *
        ((1 - (single 1 1 ^ 2 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) ^ 2) ^ 1) /
          (1 - single 1 1 ^ 2 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) ^ 2))).coeff (4 : ℤ) = 5 := by
    have h3 := coeff_skew_cumul_lt_term3 (K := ℚ) 4 2 1
    rw [show ((4 : ℕ) : ℤ) = (4 : ℤ) by rfl] at h3
    rw [h3, hIccNat]
    norm_num [Finset.sum_insert, Finset.sum_singleton, zchoose_def]
  have hrhs :
      (∑ k ∈ Finset.Icc (2 - 1 + 1) 4,
        ((-1 : ℤ) ^ (k - (2 - 1) + 1) * zchoose ((k : ℤ) - 1) ((2 : ℤ) - 1 - 1) *
          (zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 1) -
            zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 1 - 1)) : ℚ)) = 4 := by
    rw [hIccInt]
    norm_num [Finset.sum_insert, Finset.sum_singleton, zchoose_def]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- **Lemma 31 (`\TTE`)**: `[z^n]` coefficient of the fourth term of Eq. `(9.1)` (`x = y = α = 1`).
Holds over any field `K`, for all `n : ℕ` and `t < f`. -/
theorem coeff_skew_cumul_lt_term4 {K : Type*} [Field K] (n : ℕ) {f t : ℕ} (htf : t < f) :
    (((single 1 1 / (1 - single 1 1)) ^ (f - t) *
        ((1 - (single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) / (1 - single 1 1)) ^ t) /
          (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)))) *
      ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 /
        (1 - single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2))).coeff (n : ℤ) =
      (∑ k ∈ Finset.Icc (f - t) n,
        ((-1 : ℤ) ^ (k - (f - t)) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
          zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2) : K)) -
      (∑ k ∈ Finset.Icc f n,
        ((-1 : ℤ) ^ (k - f) * zchoose ((k : ℤ) - 1) ((f : ℤ) - 1) *
          zchoose (2 * (n : ℤ) + k - f - 3) ((n : ℤ) - k - t - 2) : K)) := by
  let φ := TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)
  let z : K⸨X⸩ := single 1 1
  let T : K⸨X⸩ := z / (1 + z + z ^ 2)
  let g : K⸨X⸩ := (T ^ (f - t) * ((1 - (z * T) ^ t) / (1 + z))) * (z ^ 2 / (1 - z ^ 2))
  have hz : φ z = z * (motzkinGF (1 : K) 1 1 : K⸨X⸩) := motzkinCoord_laurentSubst_single 1 1 1
  have hT : φ T = z / (1 - z) := motzkinCoord_one_subst_trinom
  have hg : φ g =
      (((z / (1 - z)) ^ (f - t) *
        ((1 - (z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) / (1 - z)) ^ t) /
          (1 + z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)))) *
      ((z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 /
        (1 - z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2))) := by
    simp only [g, map_mul, map_div₀, map_sub, map_add, map_pow, map_one, hz, hT]
    rw [show z * (motzkinGF (1 : K) 1 1 : K⸨X⸩) * (z / (1 - z)) =
        z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) / (1 - z) by ring,
      show 1 - (z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 =
        1 - z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2 by ring]
  rw [← hg, coeff_subst_motzkin_one]
  have hpowT : T ^ (f - t) * T ^ t = T ^ f := by
    rw [← pow_add]; congr 1; omega
  have hrew : g * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 1)) =
      z ^ 2 * T ^ (f - t) * (1 + z) ^ (2 * (n : ℤ) - 3) -
        z ^ (t + 2) * T ^ f * (1 + z) ^ (2 * (n : ℤ) - 3) := by
    have hker := div_one_add_mul_one_sub_sq_mul_kernel
      (T ^ (f - t) * (1 - (z * T) ^ t) * z ^ 2) n
    have halg : g = (T ^ (f - t) * (1 - (z * T) ^ t) * z ^ 2) / ((1 + z) * (1 - z ^ 2)) := by
      simp only [g, div_eq_mul_inv, mul_inv]; ring
    rw [halg, hker, mul_pow, mul_sub, mul_one,
      show T ^ (f - t) * (z ^ t * T ^ t) = z ^ t * (T ^ (f - t) * T ^ t) by ring, hpowT,
      sub_mul, sub_mul, show z ^ (t + 2) = z ^ t * z ^ 2 by rw [pow_add]]
    ring
  rw [hrew, HahnSeries.coeff_sub,
    coeff_pow_mul_trinom_pow_mul_one_add_zpow (by omega : 1 ≤ f - t) 2 n (2 * (n : ℤ) - 3),
    coeff_pow_mul_trinom_pow_mul_one_add_zpow (by omega : 1 ≤ f) (t + 2) n (2 * (n : ℤ) - 3)]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((f - t : ℕ) : ℤ) - 1 = (f : ℤ) - t - 1 by omega,
      show 2 * (n : ℤ) - 3 + k - ((f - t : ℕ) : ℤ) = 2 * (n : ℤ) + k - f + t - 3 by omega,
      show (n : ℤ) - k - ((2 : ℕ) : ℤ) = (n : ℤ) - k - 2 by omega]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * (n : ℤ) - 3 + k - (f : ℤ) = 2 * (n : ℤ) + k - f - 3 by omega,
      show (n : ℤ) - k - ((t + 2 : ℕ) : ℤ) = (n : ℤ) - k - t - 2 by omega]

/-- **Lemma 32 (`\TTF`)**: `[z^n]` coefficient of the negated fifth term of Eq. `(9.1)`
(`x = y = α = 1`). Holds over any field `K`, for all `n : ℕ` and `t < f`. -/
theorem coeff_skew_cumul_lt_term5 {K : Type*} [Field K] (n : ℕ) {f t : ℕ} (htf : t < f) :
    (-((single 1 1 / (1 - single 1 1)) ^ (f - t) *
        (((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ t -
          (single 1 1 / (1 - single 1 1)) ^ t) /
          (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩))) *
        ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t + 1) /
          (1 - single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2)))).coeff (n : ℤ) =
      (∑ k ∈ Finset.Icc f n,
        ((-1 : ℤ) ^ (k - f) * zchoose ((k : ℤ) - 1) ((f : ℤ) - 1) *
          zchoose (2 * (n : ℤ) + k - f - 3) ((n : ℤ) - k - t - 1) : K)) -
      (∑ k ∈ Finset.Icc (f - t) n,
        ((-1 : ℤ) ^ (k - (f - t)) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
          zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2 * t - 1) : K)) := by
  let φ := TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)
  let z : K⸨X⸩ := single 1 1
  let T : K⸨X⸩ := z / (1 + z + z ^ 2)
  let g : K⸨X⸩ := -(T ^ (f - t) * ((z ^ t - T ^ t) / (1 + z)) * (z ^ (t + 1) / (1 - z ^ 2)))
  have hz : φ z = z * (motzkinGF (1 : K) 1 1 : K⸨X⸩) := motzkinCoord_laurentSubst_single 1 1 1
  have hT : φ T = z / (1 - z) := motzkinCoord_one_subst_trinom
  have hg : φ g =
      -((z / (1 - z)) ^ (f - t) *
        (((z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ t - (z / (1 - z)) ^ t) /
          (1 + z * (motzkinGF (1 : K) 1 1 : K⸨X⸩))) *
        ((z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t + 1) /
          (1 - z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2))) := by
    simp only [g, map_neg, map_mul, map_div₀, map_sub, map_add, map_pow, map_one, hz, hT]
    rw [show (z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 =
      z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2 by ring]
  rw [← hg, coeff_subst_motzkin_one]
  have hpowT : T ^ (f - t) * T ^ t = T ^ f := by
    rw [← pow_add]; congr 1; omega
  have hpowz : z ^ t * z ^ (t + 1) = z ^ (2 * t + 1) := by
    rw [← pow_add]; congr 1; omega
  have hrew : g * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 1)) =
      z ^ (t + 1) * T ^ f * (1 + z) ^ (2 * (n : ℤ) - 3) -
        z ^ (2 * t + 1) * T ^ (f - t) * (1 + z) ^ (2 * (n : ℤ) - 3) := by
    have hker := div_one_add_mul_one_sub_sq_mul_kernel
      (T ^ (f - t) * (T ^ t - z ^ t) * z ^ (t + 1)) n
    have halg : g = (T ^ (f - t) * (T ^ t - z ^ t) * z ^ (t + 1)) / ((1 + z) * (1 - z ^ 2)) := by
      simp only [g, div_eq_mul_inv, mul_inv]; ring
    rw [halg, hker, mul_sub, hpowT, sub_mul, sub_mul,
      show T ^ (f - t) * z ^ t * z ^ (t + 1) = (z ^ t * z ^ (t + 1)) * T ^ (f - t) by ring,
      hpowz]
    ring
  rw [hrew, HahnSeries.coeff_sub,
    coeff_pow_mul_trinom_pow_mul_one_add_zpow (by omega : 1 ≤ f) (t + 1) n (2 * (n : ℤ) - 3),
    coeff_pow_mul_trinom_pow_mul_one_add_zpow (by omega : 1 ≤ f - t) (2 * t + 1) n
      (2 * (n : ℤ) - 3)]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * (n : ℤ) - 3 + k - (f : ℤ) = 2 * (n : ℤ) + k - f - 3 by omega,
      show (n : ℤ) - k - ((t + 1 : ℕ) : ℤ) = (n : ℤ) - k - t - 1 by omega]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((f - t : ℕ) : ℤ) - 1 = (f : ℤ) - t - 1 by omega,
      show 2 * (n : ℤ) - 3 + k - ((f - t : ℕ) : ℤ) = 2 * (n : ℤ) + k - f + t - 3 by omega,
      show (n : ℤ) - k - ((2 * t + 1 : ℕ) : ℤ) = (n : ℤ) - k - 2 * t - 1 by push_cast; omega]

/-- **Lemma 33 (`\TTG`)**: `[z^n]` coefficient of the sixth term of Eq. `(9.1)` and third term
of Eq. `(9.2)` (`x = y = α = 1`). Holds over any field `K` and for all `n, f, t : ℕ`. -/
theorem coeff_skew_cumul_term6 {K : Type*} [Field K] (n f t : ℕ) :
    ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f + t + 2) /
      (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2).coeff (n : ℤ) =
      (zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 2) -
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 3) : K) := by
  let φ := TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)
  let z : K⸨X⸩ := single 1 1
  let g : K⸨X⸩ := z ^ (f + t + 2) / (1 + z) ^ 2
  have hg : φ g =
      (z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f + t + 2) /
        (1 + z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 := by
    simp only [g, z]
    rw [map_div₀, map_pow, map_pow, map_add, map_one φ, motzkinCoord_laurentSubst_single]
  rw [← hg, coeff_subst_motzkin_one]
  dsimp only [g]
  rw [div_one_add_sq_mul_kernel, single_one_pow, HahnSeries.coeff_single_mul, one_mul,
    show 1 - z = 1 - z ^ 1 by rw [pow_one],
    coeff_one_sub_pow_mul_one_add_single_zpow,
    show (n : ℤ) - ((f + t + 2 : ℕ) : ℤ) = (n : ℤ) - f - t - 2 by omega,
    show (n : ℤ) - f - t - 2 - ((1 : ℕ) : ℤ) = (n : ℤ) - f - t - 3 by omega]

/-- **Lemma 34 (`\TTH`)**: `[z^n]` coefficient of the seventh term of Eq. `(9.1)`
(`x = y = α = 1`). Holds over any field `K`, for all `n : ℕ` and `t ≤ f`. -/
theorem coeff_skew_cumul_lt_term7 {K : Type*} [Field K] (n : ℕ) {f t : ℕ} (htf : t ≤ f) :
    (((1 - (single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2) ^ t) /
        (1 - single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2)) *
      ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f - t + 2) /
        (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)))).coeff (n : ℤ) =
      (zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f + t - 2) -
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 2) : K) := by
  let φ := TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)
  let z : K⸨X⸩ := single 1 1
  let g : K⸨X⸩ := ((1 - (z ^ 2) ^ t) / (1 - z ^ 2)) * (z ^ (f - t + 2) / (1 + z))
  have hg : φ g =
      (((1 - (z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2) ^ t) /
          (1 - z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2)) *
        ((z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f - t + 2) /
          (1 + z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)))) := by
    simp only [g, z]
    rw [map_mul, map_div₀, map_sub, map_pow, map_pow, map_sub, map_pow, map_div₀, map_pow,
      map_add, map_one φ, motzkinCoord_laurentSubst_single, mul_pow]
  rw [← hg, coeff_subst_motzkin_one]
  have hrew : g * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 1)) =
      single ((f - t + 2 : ℕ) : ℤ) 1 * ((1 - z ^ (2 * t)) * (1 + z) ^ (2 * (n : ℤ) - 3)) := by
    have hker := div_one_add_mul_one_sub_sq_mul_kernel ((1 - (z ^ 2) ^ t) * z ^ (f - t + 2)) n
    have halg : g = ((1 - (z ^ 2) ^ t) * z ^ (f - t + 2)) / ((1 + z) * (1 - z ^ 2)) := by
      simp only [g, div_eq_mul_inv, mul_inv]; ring
    rw [halg, hker, ← pow_mul, ← single_one_pow (f - t + 2)]
    ring
  rw [hrew, HahnSeries.coeff_single_mul, one_mul, coeff_one_sub_pow_mul_one_add_single_zpow,
    show (n : ℤ) - ((f - t + 2 : ℕ) : ℤ) = (n : ℤ) - f + t - 2 by omega,
    show (n : ℤ) - f + t - 2 - ((2 * t : ℕ) : ℤ) = (n : ℤ) - f - t - 2 by push_cast; omega]

/-! ### Section 9 (`f ≤ t`): Lemmas 35–36 -/

/-- **Lemma 35 (`\TTI`)**: `[z^n]` coefficient of the second term (without factor `2`) of
Eq. `(9.2)` (`x = y = α = 1`). Holds over any field `K`, for all `n : ℕ` and `f ≤ t`. -/
theorem coeff_skew_cumul_ge_term2 {K : Type*} [Field K] (n : ℕ) {f t : ℕ} (hft : f ≤ t) :
    ((1 / (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩))) *
      (((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t - f + 2) -
        (single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f + t + 2)) /
        (1 - single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2))).coeff (n : ℤ) =
      (zchoose (2 * (n : ℤ) - 3) ((n : ℤ) + f - t - 2) -
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 2) : K) := by
  let φ := TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)
  let z : K⸨X⸩ := single 1 1
  let g : K⸨X⸩ := (1 / (1 + z)) * ((z ^ (t - f + 2) - z ^ (f + t + 2)) / (1 - z ^ 2))
  have hz : φ z = z * (motzkinGF (1 : K) 1 1 : K⸨X⸩) := motzkinCoord_laurentSubst_single 1 1 1
  have hg : φ g =
      ((1 / (1 + z * (motzkinGF (1 : K) 1 1 : K⸨X⸩))) *
        (((z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t - f + 2) -
          (z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f + t + 2)) /
          (1 - z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2))) := by
    simp only [g, map_mul, map_div₀, map_sub, map_add, map_pow, map_one, hz]
    rw [show (z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 =
      z ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2 by ring]
  rw [← hg, coeff_subst_motzkin_one]
  have hrew : g * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 1)) =
      single ((t - f + 2 : ℕ) : ℤ) 1 * (1 + z) ^ (2 * (n : ℤ) - 3) -
        single ((f + t + 2 : ℕ) : ℤ) 1 * (1 + z) ^ (2 * (n : ℤ) - 3) := by
    have hker := div_one_add_mul_one_sub_sq_mul_kernel (z ^ (t - f + 2) - z ^ (f + t + 2)) n
    have halg : g = (z ^ (t - f + 2) - z ^ (f + t + 2)) / ((1 + z) * (1 - z ^ 2)) := by
      simp only [g, div_eq_mul_inv, mul_inv]; ring
    rw [halg, hker, sub_mul, single_one_pow, single_one_pow]
  rw [hrew, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    one_mul, one_mul, coeff_one_add_single_zpow, coeff_one_add_single_zpow,
    show (n : ℤ) - ((t - f + 2 : ℕ) : ℤ) = (n : ℤ) + f - t - 2 by omega,
    show (n : ℤ) - ((f + t + 2 : ℕ) : ℤ) = (n : ℤ) - f - t - 2 by omega]

/-- **Lemma 36 (`\TTJ`)**: `[z^n]` coefficient of the fourth term of Eq. `(9.2)`
(`x = y = α = 1`), with integer sign `(-1 : ℤ) ^ (k - (t - f) - 1)`. When `t ≤ f`, both sides
vanish identically (since `zchoose (k - 1) ((t : ℤ) - f - 1) = 0`). Holds over any field `K` and
for all `n, f, t : ℕ`. -/
theorem coeff_skew_cumul_ge_term4 {K : Type*} [Field K] (n f t : ℕ) :
    ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
        ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t - f) -
          (single 1 1 / (1 - single 1 1)) ^ (t - f))) /
      (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2).coeff (n : ℤ) =
      ∑ k ∈ Finset.Icc (t - f + 1) n,
        ((-1 : ℤ) ^ (k - (t - f) - 1) * zchoose ((k : ℤ) - 1) ((t : ℤ) - f - 1) *
          (zchoose (2 * (n : ℤ) + k + f - t - 3) ((n : ℤ) - k - 1) -
            zchoose (2 * (n : ℤ) + k + f - t - 3) ((n : ℤ) - k - 2)) : K) := by
  by_cases hft : f < t
  · let φ := TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)
    let z : K⸨X⸩ := single 1 1
    let T : K⸨X⸩ := z / (1 + z + z ^ 2)
    let g : K⸨X⸩ := (z * (z ^ (t - f) - T ^ (t - f))) / (1 + z) ^ 2
    have hg : φ g =
        (z * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
          ((z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t - f) - (z / (1 - z)) ^ (t - f))) /
        (1 + z * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 := by
      simp only [g, z, T]
      rw [map_div₀, map_mul, map_sub, map_pow, map_pow, map_pow, map_add, map_one φ,
        motzkinCoord_laurentSubst_single, motzkinCoord_one_subst_trinom]
    rw [← hg, coeff_subst_motzkin_one]
    dsimp only [g]
    rw [div_one_add_sq_mul_kernel]
    have h := coeff_pow_mul_sub_trinom_pow_mul_diff_zpow (K := K) (by omega : 1 ≤ t - f) 1 1 n
      (2 * (n : ℤ) - 3)
    simp only [pow_one] at h
    rw [h]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    have hsign : ((-1 : ℤ) : K) ^ (k - (t - f) + 1) = ((-1 : ℤ) : K) ^ (k - (t - f) - 1) := by
      rw [show k - (t - f) + 1 = (k - (t - f) - 1) + 2 by omega, pow_add]
      push_cast; ring
    rw [hsign, show ((t - f : ℕ) : ℤ) - 1 = (t : ℤ) - f - 1 by omega,
      show 2 * (n : ℤ) - 3 + k - ((t - f : ℕ) : ℤ) = 2 * (n : ℤ) + k + f - t - 3 by omega,
      show (n : ℤ) - k - ((1 : ℕ) : ℤ) = (n : ℤ) - k - 1 by omega,
      show (n : ℤ) - k - 1 - ((1 : ℕ) : ℤ) = (n : ℤ) - k - 2 by omega]
  · have htf0 : t - f = 0 := by omega
    rw [htf0]
    simp only [pow_zero, sub_self, mul_zero, zero_div, HahnSeries.coeff_zero]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [zchoose_of_neg (by omega : (t : ℤ) - f - 1 < 0), Int.cast_zero, mul_zero, zero_mul]

/-- **Lemma 36 (`\TTJ`, `zpow` sign form)**: equivalent form of `coeff_skew_cumul_ge_term4`
displaying the exact printed sign `(-1 : K) ^ ((k : ℤ) - t - f - 1)` from line 5191 of
`arXiv:2501.09208v2`. -/
theorem coeff_skew_cumul_ge_term4_zpow {K : Type*} [Field K] (n f t : ℕ) :
    ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
        ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t - f) -
          (single 1 1 / (1 - single 1 1)) ^ (t - f))) /
      (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2).coeff (n : ℤ) =
      ∑ k ∈ Finset.Icc (t - f + 1) n,
        (-1 : K) ^ ((k : ℤ) - t - f - 1) *
          (zchoose ((k : ℤ) - 1) ((t : ℤ) - f - 1) *
            (zchoose (2 * (n : ℤ) + k + f - t - 3) ((n : ℤ) - k - 1) -
              zchoose (2 * (n : ℤ) + k + f - t - 3) ((n : ℤ) - k - 2)) : K) := by
  rw [coeff_skew_cumul_ge_term4]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  by_cases hft : f < t
  · have hk' := Finset.mem_Icc.mp hk
    have hsign : (((-1 : ℤ) ^ (k - (t - f) - 1) : ℤ) : K) = (-1 : K) ^ ((k : ℤ) - t - f - 1) := by
      push_cast
      rw [← zpow_natCast (-1 : K) (k - (t - f) - 1),
        show ((k - (t - f) - 1 : ℕ) : ℤ) = ((k : ℤ) - t - f - 1) + 2 * (f : ℤ) by omega,
        zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul,
        show (-1 : K) ^ (2 : ℤ) = 1 by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; ring,
        one_zpow, mul_one]
    push_cast
    have hcast : (-1 : K) ^ (k - (t - f) - 1) =
        (((-1 : ℤ) ^ (k - (t - f) - 1) : ℤ) : K) := by
      push_cast; rfl
    rw [hcast, hsign]
    ring
  · simp [zchoose_of_neg (by omega : (t : ℤ) - f - 1 < 0)]

end Papers.arxiv_2501_09208
