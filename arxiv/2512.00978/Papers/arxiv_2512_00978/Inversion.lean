module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mircea Merca,
"MacMahon-type q-series", arXiv:2512.00978 (v1), https://arxiv.org/abs/2512.00978v1.
Original paper copyright (c) 2025 Mircea Merca, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.RingTheory.Binomial

/-!
# Chebyshev–Catalan Binomial Inversion and Formal-to-Analytic Series Bridge

This module formalizes the inverse binomial kernel $B_{k,j}$
(`Papers.arxiv_2512_00978.invCoeffB`), its closed-form rational, binomial,
polynomial-coefficient, and polynomial-growth properties, its bidirectional upper-triangular matrix
orthogonality against signed central-shifted binomial coefficients, the resulting finite-support and
formal-power-series inversion theorems, and a reusable formal-to-analytic evaluation Fubini bridge
over complete normed fields.

## Main declarations

* `Papers.arxiv_2512_00978.invCoeffB`, `Papers.arxiv_2512_00978.invCoeffB_def`,
  `Papers.arxiv_2512_00978.invCoeffB_zero_zero`,
  `Papers.arxiv_2512_00978.invCoeffB_pos_zero`,
  `Papers.arxiv_2512_00978.invCoeffB_zero_right`,
  `Papers.arxiv_2512_00978.invCoeffB_eq_zero_of_lt`,
  `Papers.arxiv_2512_00978.invCoeffB_self`, `Papers.arxiv_2512_00978.invCoeffB_one_right`,
  `Papers.arxiv_2512_00978.invCoeffB_pos`.
* `Papers.arxiv_2512_00978.add_mul_invCoeffB`,
  `Papers.arxiv_2512_00978.cast_invCoeffB_eq_div_mul_choose`,
  `Papers.arxiv_2512_00978.invCoeffB_eq_two_mul_choose_add`,
  `Papers.arxiv_2512_00978.invCoeffB_eq_coeff_poly`,
  `Papers.arxiv_2512_00978.invCoeffB_le`,
  `Papers.arxiv_2512_00978.summable_norm_invCoeffB_mul_pow`.
* `Papers.arxiv_2512_00978.sum_invCoeffB_mul_choose`,
  `Papers.arxiv_2512_00978.sum_choose_mul_invCoeffB`.
* `Papers.arxiv_2512_00978.eq_sum_invCoeffB_smul_of_eq_sum_choose_smul`,
  `Papers.arxiv_2512_00978.eq_sum_choose_smul_of_eq_sum_invCoeffB_smul`,
  `Papers.arxiv_2512_00978.macMahonInversion_finset_iff`.
* `Papers.arxiv_2512_00978.macMahonInversion_series`,
  `Papers.arxiv_2512_00978.eq_tsum_invCoeffB_smul_of_hasSum_choose_smul`,
  `Papers.arxiv_2512_00978.eq_tsum_subtype_invCoeffB_smul_of_hasSum_choose_smul`,
  `Papers.arxiv_2512_00978.hasSum_choose_smul_of_hasSum_invCoeffB_smul`,
  `Papers.arxiv_2512_00978.macMahonInversion_series_int`,
  `Papers.arxiv_2512_00978.eq_tsum_invCoeffB_mul_of_hasSum_choose_mul`,
  `Papers.arxiv_2512_00978.eq_tsum_subtype_invCoeffB_mul_of_hasSum_choose_mul`.
* `Papers.arxiv_2512_00978.hasSum_eval_intPowerSeries`,
  `Papers.arxiv_2512_00978.hasSum_eval_intPowerSeries_of_hasSum`.

## Source correspondence

* Section 1 (`elsarticle-template-num-names_1.tex`, lines 338–345): definition and rational closed
  form $B_{k,j} = \frac{2k}{k+j}\binom{k+j}{2j}$ (`invCoeffB`, `add_mul_invCoeffB`,
  `cast_invCoeffB_eq_div_mul_choose`), plus specialization $B_{k,1} = k^2$ (`invCoeffB_one_right`,
  Section 5, line 792).
* Section 3 (`elsarticle-template-num-names_1.tex`, lines 584–666): polynomial coefficient
  extraction $B_{k,j} = [z^{2j}](2 + z)(1 + z)^{j+k-1}$ (`invCoeffB_eq_coeff_poly`), binomial
  expansion $B_{k,j} = 2\binom{j+k-1}{2j} + \binom{j+k-1}{2j-1}$
  (`invCoeffB_eq_two_mul_choose_add`), and bidirectional sequence and generating-series inversion
  (`sum_invCoeffB_mul_choose`, `sum_choose_mul_invCoeffB`, `macMahonInversion_finset_iff`,
  `macMahonInversion_series`, `macMahonInversion_series_int`, `hasSum_eval_intPowerSeries`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_00978

open scoped Polynomial PowerSeries PowerSeries.WithPiTopology

/-! ### Inverse binomial coefficients $B_{k,j}$ -/

/-- The Chebyshev–Catalan inverse coefficient $B_{k,j}$ for $k, j \in \mathbb{N}$, equal to $0$
for $k < j$, $1$ at $(0, 0)$, $2$ at $(k, 0)$ for $k \ge 1$, and
$\binom{k+j}{2j} + \binom{k+j-1}{2j}$ for $1 \le j \le k$. -/
def invCoeffB (k j : ℕ) : ℕ :=
  if k < j then 0
  else if j = 0 then (if k = 0 then 1 else 2)
  else (k + j).choose (2 * j) + (k + j - 1).choose (2 * j)

lemma invCoeffB_def (k j : ℕ) :
    invCoeffB k j =
      if k < j then 0
      else if j = 0 then (if k = 0 then 1 else 2)
      else (k + j).choose (2 * j) + (k + j - 1).choose (2 * j) := rfl

@[simp, grind =]
theorem invCoeffB_zero_zero : invCoeffB 0 0 = 1 := rfl

/-- For $k \ge 1$, the boundary inverse coefficient $B_{k,0}$ equals $2$. -/
theorem invCoeffB_pos_zero {k : ℕ} (hk : 1 ≤ k) : invCoeffB k 0 = 2 := by
  have hk0 : k ≠ 0 := by omega
  simp [invCoeffB_def, hk0]

/-- Evaluation of $B_{k,0}$ across all $k \in \mathbb{N}$. -/
theorem invCoeffB_zero_right (k : ℕ) : invCoeffB k 0 = if k = 0 then 1 else 2 := by
  simp [invCoeffB_def]

/-- Upper-triangular vanishing: $B_{k,j} = 0$ whenever $k < j$. -/
theorem invCoeffB_eq_zero_of_lt {k j : ℕ} (h : k < j) : invCoeffB k j = 0 := by
  simp [invCoeffB_def, h]

@[simp, grind =]
theorem invCoeffB_self (j : ℕ) : invCoeffB j j = 1 := by
  rcases j with _ | j
  · rfl
  · have hlt : 2 * (j + 1) - 1 < 2 * (j + 1) := by omega
    have heq : j + 1 + (j + 1) = 2 * (j + 1) := by omega
    simp [invCoeffB_def, heq, Nat.choose_eq_zero_of_lt hlt]

private lemma choose_two_succ_add (m : ℕ) :
    (m + 2).choose 2 + (m + 1).choose 2 = (m + 1) ^ 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : (m + 1 + 2).choose 2 = m + 2 + (m + 2).choose 2 := by
      simpa using Nat.choose_succ_succ (m + 2) 1
    have h2 : (m + 1 + 1).choose 2 = m + 1 + (m + 1).choose 2 := by
      simpa using Nat.choose_succ_succ (m + 1) 1
    calc
      (m + 1 + 2).choose 2 + (m + 1 + 1).choose 2
          = (m + 2 + (m + 2).choose 2) + (m + 1 + (m + 1).choose 2) :=
            congrArg₂ (· + ·) h1 h2
      _ = ((m + 2).choose 2 + (m + 1).choose 2) + 2 * m + 3 := by ring
      _ = (m + 1) ^ 2 + 2 * m + 3 := by rw [ih]
      _ = (m + 1 + 1) ^ 2 := by ring

@[simp, grind =]
theorem invCoeffB_one_right (k : ℕ) : invCoeffB k 1 = k ^ 2 := by
  rcases k with _ | m
  · rfl
  · simpa [invCoeffB_def] using choose_two_succ_add m

/-- Every inverse coefficient on or above the diagonal ($j \le k$) is strictly positive. -/
theorem invCoeffB_pos {k j : ℕ} (h : j ≤ k) : 0 < invCoeffB k j := by
  rcases j with _ | j
  · rcases k with _ | k <;> simp [invCoeffB_def]
  · have hnotlt : ¬ k < j + 1 := by omega
    have hpos : 0 < (k + (j + 1)).choose (2 * (j + 1)) := Nat.choose_pos (by omega)
    simp only [invCoeffB_def, hnotlt, ↓reduceIte, Nat.succ_ne_zero]
    omega

/-- Binomial decomposition $B_{k,j} = 2\binom{j+k-1}{2j} + \binom{j+k-1}{2j-1}$ for
$1 \le j \le k$. -/
theorem invCoeffB_eq_two_mul_choose_add {k j : ℕ} (hj : 1 ≤ j) (hkj : j ≤ k) :
    invCoeffB k j = 2 * (j + k - 1).choose (2 * j) + (j + k - 1).choose (2 * j - 1) := by
  have hnotlt : ¬ k < j := by omega
  have hj0 : j ≠ 0 := by omega
  have hpasc : (k + j).choose (2 * j) =
      (j + k - 1).choose (2 * j - 1) + (j + k - 1).choose (2 * j) := by
    have h1 : k + j = (j + k - 1) + 1 := by omega
    have h2 : 2 * j = (2 * j - 1) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ, Nat.succ_eq_add_one, ← h2]
  simp only [invCoeffB_def, hnotlt, hj0, ↓reduceIte]
  rw [hpasc, show k + j - 1 = j + k - 1 by omega]
  omega

/-- Cleared-denominator closed form $(k + j) B_{k,j} = 2 k \binom{k+j}{2j}$ for $1 \le j \le k$. -/
theorem add_mul_invCoeffB {k j : ℕ} (hj : 1 ≤ j) (hkj : j ≤ k) :
    (k + j) * invCoeffB k j = 2 * k * (k + j).choose (2 * j) := by
  have hnotlt : ¬ k < j := by omega
  have hj0 : j ≠ 0 := by omega
  set n : ℕ := k + j - 1
  set r : ℕ := 2 * j - 1
  have hn : k + j = n + 1 := by omega
  have hr : 2 * j = r + 1 := by omega
  have habsorb : (n + 1) * n.choose r = (n + 1).choose (r + 1) * (r + 1) :=
    Nat.add_one_mul_choose_eq n r
  have hpascal : (n + 1).choose (r + 1) = n.choose r + n.choose (r + 1) :=
    Nat.choose_succ_succ n r
  simp only [invCoeffB_def, hnotlt, hj0, ↓reduceIte]
  rw [hn, hr]
  apply Nat.add_right_cancel (m := (n + 1).choose (r + 1) * (r + 1))
  calc
    (n + 1) * ((n + 1).choose (r + 1) + n.choose (r + 1)) + (n + 1).choose (r + 1) * (r + 1)
        = (n + 1) * (n + 1).choose (r + 1) + (n + 1) * (n.choose r + n.choose (r + 1)) := by
          rw [← habsorb]; ring
    _ = 2 * (n + 1) * (n + 1).choose (r + 1) := by rw [← hpascal]; ring
    _ = 2 * k * (n + 1).choose (r + 1) + (n + 1).choose (r + 1) * (r + 1) := by
          have h2 : 2 * (n + 1) = 2 * k + (r + 1) := by omega
          rw [h2]; ring

/-- Closed form $B_{k,j} = \frac{2k}{k+j} \binom{k+j}{2j}$ in any characteristic-zero division
ring `K` for $1 \le j \le k$. -/
theorem cast_invCoeffB_eq_div_mul_choose {K : Type*} [DivisionRing K] [CharZero K]
    {k j : ℕ} (hj : 1 ≤ j) (hkj : j ≤ k) :
    (invCoeffB k j : K) = (2 * (k : K)) / ((k : K) + (j : K)) * ((k + j).choose (2 * j) : K) := by
  have hne : ((k + j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkj_cast : (k : K) + (j : K) = ((k + j : ℕ) : K) := (Nat.cast_add k j).symm
  have h2k_cast : (2 : K) * (k : K) = ((2 * k : ℕ) : K) := by push_cast; rfl
  have hmul : ((k + j : ℕ) : K) * (invCoeffB k j : K) =
      ((2 * k : ℕ) : K) * ((k + j).choose (2 * j) : K) := by
    exact_mod_cast add_mul_invCoeffB hj hkj
  rw [hkj_cast, h2k_cast, div_eq_mul_inv]
  apply mul_left_cancel₀ hne
  rw [hmul, ← mul_assoc, ← mul_assoc, (Nat.cast_commute (k + j) ((2 * k : ℕ) : K)).eq,
    mul_assoc ((2 * k : ℕ) : K), mul_inv_cancel₀ hne, mul_one]

/-- Polynomial coefficient representation $B_{k,j} = [X^{2j}]((2 + X)(1 + X)^{j+k-1})$ in
$\mathbb{Z}[X]$ for $j \le k$ and $1 \le j + k$. -/
theorem invCoeffB_eq_coeff_poly {k j : ℕ} (hkj : j ≤ k) (hjk : 1 ≤ j + k) :
    (invCoeffB k j : ℤ) =
      (((2 : ℤ[X]) + Polynomial.X) * (1 + Polynomial.X) ^ (j + k - 1)).coeff (2 * j) := by
  set p : ℤ[X] := (Polynomial.X + 1) ^ (j + k - 1)
  have hp_eq : (1 + Polynomial.X : ℤ[X]) ^ (j + k - 1) = p := by
    rw [add_comm]
  have hp_coeff : ∀ m : ℕ, p.coeff m = ((j + k - 1).choose m : ℤ) :=
    fun m ↦ Polynomial.coeff_X_add_one_pow ℤ (j + k - 1) m
  have hexpand : (((2 : ℤ[X]) + Polynomial.X) * p).coeff (2 * j) =
      2 * p.coeff (2 * j) + (Polynomial.X * p).coeff (2 * j) := by
    rw [add_mul, Polynomial.coeff_add, show (2 : ℤ[X]) = Polynomial.C 2 from rfl,
      Polynomial.coeff_C_mul]
  rw [hp_eq, hexpand, hp_coeff]
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · have hk : 1 ≤ k := by omega
    rw [invCoeffB_pos_zero hk, mul_zero, Nat.choose_zero_right, Polynomial.coeff_X_mul_zero]
    norm_num
  · have hj2 : 2 * j = (2 * j - 1) + 1 := by omega
    rw [hj2, Polynomial.coeff_X_mul, hp_coeff, ← hj2, invCoeffB_eq_two_mul_choose_add hj hkj]
    push_cast
    ring

/-- Polynomial upper bound $B_{k,j} \le 2 (k + j + 1)^{2j}$ valid for all $k, j \in \mathbb{N}$. -/
theorem invCoeffB_le (k j : ℕ) : invCoeffB k j ≤ 2 * (k + j + 1) ^ (2 * j) := by
  by_cases hlt : k < j
  · rw [invCoeffB_eq_zero_of_lt hlt]
    exact Nat.zero_le _
  · rcases j with _ | j
    · rcases k with _ | k <;> simp [invCoeffB_def]
    · simp only [invCoeffB_def, hlt, ↓reduceIte, Nat.succ_ne_zero]
      have h1 : (k + (j + 1)).choose (2 * (j + 1)) ≤ (k + (j + 1) + 1) ^ (2 * (j + 1)) :=
        (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
      have h2 : (k + (j + 1) - 1).choose (2 * (j + 1)) ≤ (k + (j + 1) + 1) ^ (2 * (j + 1)) :=
        (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
      omega

/-- On the open unit disk $\lVert q \rVert < 1$ of any normed field `𝕜`, the series
$\sum_{k=0}^{\infty} \lVert B_{k,j} q^k \rVert$ is summable for every fixed $j \in \mathbb{N}$. -/
theorem summable_norm_invCoeffB_mul_pow {𝕜 : Type*} [NormedField 𝕜] (j : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) : Summable fun k : ℕ ↦ ‖(invCoeffB k j : 𝕜) * q ^ k‖ := by
  refine summable_norm_mul_geometric_of_norm_lt_one (k := 2 * j) hq ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * 2 ^ (2 * j) : ℕ), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (j + 1)] with k hk
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast calc
    invCoeffB k j ≤ 2 * (k + j + 1) ^ (2 * j) := invCoeffB_le k j
    _ ≤ 2 * (2 * k) ^ (2 * j) :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) (2 * j))
    _ = (2 * 2 ^ (2 * j)) * k ^ (2 * j) := by rw [Nat.mul_pow, Nat.mul_assoc]

/-! ### Exact finite upper-triangular matrix orthogonality -/

private lemma alternating_sum_choose_sub (N : ℕ) (g : ℕ → ℤ) :
    (∑ r ∈ Finset.range (N + 2), (-1 : ℤ) ^ r * ((N + 1).choose r : ℤ) * g r) =
      ∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ r * (N.choose r : ℤ) * (g r - g (r + 1)) := by
  rw [Finset.sum_range_succ' _ (N + 1)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsplit :
      (∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ (r + 1) * ((N + 1).choose (r + 1) : ℤ) * g (r + 1)) =
        (∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ (r + 1) * (N.choose (r + 1) : ℤ) * g (r + 1)) -
          ∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ r * (N.choose r : ℤ) * g (r + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  have hshift :
      (∑ r ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (r + 1) * (N.choose (r + 1) : ℤ) * g (r + 1)) + g 0 =
        ∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ r * (N.choose r : ℤ) * g r := by
    rw [Finset.sum_range_succ _ N, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have h0 := Finset.sum_range_succ' (fun r ↦ (-1 : ℤ) ^ r * (N.choose r : ℤ) * g r) N
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at h0
    exact h0.symm
  calc
    (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ (k + 1) * ((N + 1).choose (k + 1) : ℤ) * g (k + 1)) +
        g 0
        = ((∑ r ∈ Finset.range (N + 1),
              (-1 : ℤ) ^ (r + 1) * (N.choose (r + 1) : ℤ) * g (r + 1)) + g 0) -
            ∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ r * (N.choose r : ℤ) * g (r + 1) := by
          rw [hsplit]; ring
    _ = ∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ r * (N.choose r : ℤ) * (g r - g (r + 1)) := by
          rw [hshift, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma alternating_sum_ringChoose :
    ∀ (N : ℕ) (A : ℤ) (B : ℕ),
      (∑ r ∈ Finset.range (N + 1), (-1 : ℤ) ^ r * (N.choose r : ℤ) * Ring.choose (A - r) B) =
        if N ≤ B then Ring.choose (A - N) (B - N) else 0
  | 0, A, B => by simp
  | N + 1, A, 0 => by
    rw [alternating_sum_choose_sub]
    simp
  | N + 1, A, B + 1 => by
    rw [alternating_sum_choose_sub]
    have hdiff : ∀ r : ℕ,
        Ring.choose (A - (r : ℤ)) (B + 1) - Ring.choose (A - ((r + 1 : ℕ) : ℤ)) (B + 1) =
          Ring.choose ((A - 1) - (r : ℤ)) B := by
      intro r
      have harg : A - (r : ℤ) = (A - 1 - (r : ℤ)) + 1 := by ring
      have harg2 : A - ((r + 1 : ℕ) : ℤ) = A - 1 - (r : ℤ) := by push_cast; ring
      rw [harg, harg2, Ring.choose_succ_succ]
      ring
    simp_rw [hdiff]
    rw [alternating_sum_ringChoose N (A - 1) B]
    by_cases hNB : N ≤ B
    · have hNB' : N + 1 ≤ B + 1 := Nat.succ_le_succ hNB
      simp only [hNB, hNB', ↓reduceIte, Nat.succ_sub_succ_eq_sub]
      congr 1
      push_cast
      ring
    · have hNB' : ¬ N + 1 ≤ B + 1 := by omega
      simp [hNB, hNB']

private lemma ringChoose_neg_two_mul (a : ℤ) (i : ℕ) :
    Ring.choose (-a) (2 * i) = Ring.choose (a + (2 * i : ℕ) - 1) (2 * i) := by
  rw [Ring.choose_neg]
  simp

private def symKernel (i : ℕ) (z : ℤ) : ℤ :=
  Ring.choose (z + i) (2 * i) + Ring.choose (z + i - 1) (2 * i)

private lemma symKernel_neg (i : ℕ) (z : ℤ) : symKernel i (-z) = symKernel i z := by
  dsimp only [symKernel]
  have h1 : Ring.choose (-z + (i : ℤ)) (2 * i) = Ring.choose (z + (i : ℤ) - 1) (2 * i) := by
    rw [show -z + (i : ℤ) = -(z - (i : ℤ)) by ring, ringChoose_neg_two_mul]
    congr 1
    push_cast
    ring
  have h2 : Ring.choose (-z + (i : ℤ) - 1) (2 * i) = Ring.choose (z + (i : ℤ)) (2 * i) := by
    rw [show -z + (i : ℤ) - 1 = -(z - (i : ℤ) + 1) by ring, ringChoose_neg_two_mul]
    congr 1
    push_cast
    ring
  rw [h1, h2, add_comm]

private lemma symKernel_natCast_eq_zero {i k : ℕ} (hi : 1 ≤ i) (hk : k < i) :
    symKernel i (k : ℤ) = 0 := by
  dsimp only [symKernel]
  have h1 : (k : ℤ) + (i : ℤ) = ((k + i : ℕ) : ℤ) := (Nat.cast_add k i).symm
  have h2 : ((k + i : ℕ) : ℤ) - 1 = ((k + i - 1 : ℕ) : ℤ) := by omega
  rw [h1, h2, Ring.choose_natCast, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  rfl

private lemma symKernel_natCast_eq_invCoeffB {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    symKernel i (k : ℤ) = (invCoeffB k i : ℤ) := by
  dsimp only [symKernel]
  have hnotlt : ¬ k < i := by omega
  have hi0 : i ≠ 0 := by omega
  have h1 : (k : ℤ) + (i : ℤ) = ((k + i : ℕ) : ℤ) := (Nat.cast_add k i).symm
  have h2 : ((k + i : ℕ) : ℤ) - 1 = ((k + i - 1 : ℕ) : ℤ) := by omega
  rw [h1, h2, Ring.choose_natCast, Ring.choose_natCast]
  simp only [invCoeffB_def, hnotlt, hi0, ↓reduceIte]
  push_cast
  rfl

private lemma neg_one_pow_two_mul_sub {m r : ℕ} (hr : r ≤ 2 * m) :
    (-1 : ℤ) ^ (2 * m - r) = (-1 : ℤ) ^ r := by
  have heq : 2 * m - r + r = 2 * m := Nat.sub_add_cancel hr
  have hmul : (-1 : ℤ) ^ (2 * m - r) * (-1 : ℤ) ^ r = 1 := by
    rw [← pow_add, heq, pow_mul]
    norm_num
  calc
    (-1 : ℤ) ^ (2 * m - r) = ((-1 : ℤ) ^ (2 * m - r) * (-1 : ℤ) ^ r) * (-1 : ℤ) ^ r := by
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : ℤ) ^ r := by rw [hmul, one_mul]

/-- First orthogonality relation:
$\sum_{k=i}^{m} (-1)^{m-k} B_{k,i} \binom{2m}{m-k} = \delta_{i,m}$ for $i \le m$. -/
theorem sum_invCoeffB_mul_choose {i m : ℕ} (him : i ≤ m) :
    (∑ k ∈ Finset.Icc i m, (-1 : ℤ) ^ (m - k) * (invCoeffB k i : ℤ) *
      ((2 * m).choose (m - k) : ℤ)) = if i = m then 1 else 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
  · rcases eq_or_lt_of_le him with rfl | hm
    · simp
    · have hzero : (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ r * ((2 * m).choose r : ℤ)) = 0 := by
        have hpos : 2 * m ≠ 0 := by omega
        simpa [hpos] using Int.alternating_sum_range_choose (n := 2 * m)
      set g : ℕ → ℤ := fun r ↦ (-1 : ℤ) ^ r * ((2 * m).choose r : ℤ)
      have hrefl : ∀ r ≤ 2 * m, g (2 * m - r) = g r := by
        intro r hr
        dsimp only [g]
        rw [neg_one_pow_two_mul_sub hr, Nat.choose_symm hr]
      have hsplit : (∑ r ∈ Finset.range (2 * m + 1), g r) =
          g m + 2 * ∑ r ∈ Finset.range m, g r := by
        rw [show 2 * m + 1 = m + (m + 1) by omega, Finset.sum_range_add g m (m + 1),
          Finset.sum_range_succ' (fun t ↦ g (m + t)) m, add_zero,
          ← Finset.sum_range_reflect (fun t ↦ g (m + (t + 1))) m]
        have htail : (∑ t ∈ Finset.range m, g (m + (m - 1 - t + 1))) =
            ∑ t ∈ Finset.range m, g t := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_range] at ht
          rw [show m + (m - 1 - t + 1) = 2 * m - t by omega, hrefl t (by omega)]
        rw [htail]
        ring
      have hIcc : (∑ k ∈ Finset.Icc 0 m,
          (-1 : ℤ) ^ (m - k) * (invCoeffB k 0 : ℤ) * ((2 * m).choose (m - k) : ℤ)) =
          g m + 2 * ∑ r ∈ Finset.range m, g r := by
        have heq_range : Finset.Icc 0 m = Finset.range (m + 1) := by
          ext k; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range]; omega
        rw [heq_range, ← Finset.sum_range_reflect
          (fun k ↦ (-1 : ℤ) ^ (m - k) * (invCoeffB k 0 : ℤ) * ((2 * m).choose (m - k) : ℤ))
          (m + 1),
          Finset.sum_range_succ _ m]
        have hlast : (-1 : ℤ) ^ (m - (m + 1 - 1 - m)) * (invCoeffB (m + 1 - 1 - m) 0 : ℤ) *
            ((2 * m).choose (m - (m + 1 - 1 - m)) : ℤ) = g m := by
          simp [g]
        have hbody : (∑ r ∈ Finset.range m,
            (-1 : ℤ) ^ (m - (m + 1 - 1 - r)) * (invCoeffB (m + 1 - 1 - r) 0 : ℤ) *
              ((2 * m).choose (m - (m + 1 - 1 - r)) : ℤ)) = 2 * ∑ r ∈ Finset.range m, g r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hm1 : m + 1 - 1 - r = m - r := by omega
          rw [hm1, show m - (m - r) = r by omega, invCoeffB_pos_zero (by omega)]
          dsimp only [g]
          push_cast
          ring
        rw [hlast, hbody, add_comm]
      simp only [hm.ne, ↓reduceIte]
      rw [hIcc, ← hsplit, hzero]
  · set g : ℕ → ℤ := fun r ↦ (-1 : ℤ) ^ r * ((2 * m).choose r : ℤ) * symKernel i ((m : ℤ) - r)
    have htotal : (∑ r ∈ Finset.range (2 * m + 1), g r) = if i = m then 2 else 0 := by
      have hsum_split : (∑ r ∈ Finset.range (2 * m + 1), g r) =
          (∑ r ∈ Finset.range (2 * m + 1),
              (-1 : ℤ) ^ r * ((2 * m).choose r : ℤ) * Ring.choose ((m + i : ℤ) - r) (2 * i)) +
            ∑ r ∈ Finset.range (2 * m + 1),
              (-1 : ℤ) ^ r * ((2 * m).choose r : ℤ) *
                Ring.choose ((m + i - 1 : ℤ) - r) (2 * i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [g, symKernel]
        have ha1 : (m : ℤ) - (r : ℤ) + (i : ℤ) = (m + i : ℤ) - (r : ℤ) := by ring
        have ha2 : (m + i : ℤ) - (r : ℤ) - 1 = (m + i - 1 : ℤ) - (r : ℤ) := by ring
        rw [ha1, ha2]
        ring
      rw [hsum_split, alternating_sum_ringChoose (2 * m) (m + i) (2 * i),
        alternating_sum_ringChoose (2 * m) (m + i - 1) (2 * i)]
      by_cases heq : i = m
      · subst heq
        simp
      · have hnotle : ¬ 2 * m ≤ 2 * i := by omega
        simp [heq, hnotle]
    have hrefl : ∀ r ≤ 2 * m, g (2 * m - r) = g r := by
      intro r hr
      dsimp only [g]
      rw [neg_one_pow_two_mul_sub hr, Nat.choose_symm hr]
      have harg : (m : ℤ) - ((2 * m - r : ℕ) : ℤ) = -((m : ℤ) - (r : ℤ)) := by omega
      rw [harg, symKernel_neg]
    have hgm : g m = 0 := by
      dsimp only [g]
      have h0 : symKernel i ((m : ℤ) - (m : ℤ)) = 0 := by
        simpa using symKernel_natCast_eq_zero hi hi
      rw [h0, mul_zero]
    have hsplit : (∑ r ∈ Finset.range (2 * m + 1), g r) = 2 * ∑ r ∈ Finset.range (m + 1), g r := by
      rw [show 2 * m + 1 = m + (m + 1) by omega, Finset.sum_range_add g m (m + 1),
        Finset.sum_range_succ' (fun t ↦ g (m + t)) m, add_zero, hgm, add_zero,
        ← Finset.sum_range_reflect (fun t ↦ g (m + (t + 1))) m]
      have htail : (∑ t ∈ Finset.range m, g (m + (m - 1 - t + 1))) =
          ∑ t ∈ Finset.range m, g t := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        rw [show m + (m - 1 - t + 1) = 2 * m - t by omega, hrefl t (by omega)]
      rw [htail, Finset.sum_range_succ g m, hgm, add_zero]
      ring
    have hhalf : (∑ r ∈ Finset.range (m + 1), g r) =
        ∑ k ∈ Finset.Icc i m,
          (-1 : ℤ) ^ (m - k) * (invCoeffB k i : ℤ) * ((2 * m).choose (m - k) : ℤ) := by
      rw [← Finset.sum_range_reflect g (m + 1)]
      simp only [Nat.add_sub_cancel]
      have hsub : Finset.Icc i m ⊆ Finset.range (m + 1) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        dsimp only [g]
        have harg : (m : ℤ) - ((m - k : ℕ) : ℤ) = (k : ℤ) := by omega
        rw [harg, symKernel_natCast_eq_invCoeffB hi hk.1]
        ring
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc] at hnot
        have hki : k < i := by omega
        dsimp only [g]
        have harg : (m : ℤ) - ((m - k : ℕ) : ℤ) = (k : ℤ) := by omega
        rw [harg, symKernel_natCast_eq_zero hi hki, mul_zero]
    rw [hsplit, hhalf] at htotal
    by_cases heq : i = m
    · simp only [heq, ↓reduceIte] at htotal ⊢
      omega
    · simp only [heq, ↓reduceIte] at htotal ⊢
      omega

private lemma sum_Icc_Icc_swap {M : Type*} [AddCommMonoid M] (a c : ℕ) (F : ℕ → ℕ → M) :
    (∑ k ∈ Finset.Icc a c, ∑ j ∈ Finset.Icc k c, F k j) =
      ∑ j ∈ Finset.Icc a c, ∑ k ∈ Finset.Icc a j, F k j := by
  calc
    (∑ k ∈ Finset.Icc a c, ∑ j ∈ Finset.Icc k c, F k j)
        = ∑ k ∈ Finset.Icc a c, ∑ j ∈ Finset.Icc a c, if k ≤ j then F k j else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun j _ ↦ rfl
          ext j
          simp only [Finset.mem_Icc, Finset.mem_filter]
          omega
    _ = ∑ j ∈ Finset.Icc a c, ∑ k ∈ Finset.Icc a c, if k ≤ j then F k j else 0 :=
          Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc a c, ∑ k ∈ Finset.Icc a j, F k j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun k _ ↦ rfl
          ext k
          simp only [Finset.mem_Icc, Finset.mem_filter]
          omega

/-- Second orthogonality relation:
$\sum_{j=i}^{m} (-1)^{j-i} \binom{2j}{j-i} B_{m,j} = \delta_{i,m}$ for $i \le m$. -/
theorem sum_choose_mul_invCoeffB {i m : ℕ} (him : i ≤ m) :
    (∑ j ∈ Finset.Icc i m, (-1 : ℤ) ^ (j - i) * ((2 * j).choose (j - i) : ℤ) *
      (invCoeffB m j : ℤ)) = if i = m then 1 else 0 := by
  set U : ℕ → ℕ → ℤ := fun a b ↦ (-1 : ℤ) ^ (b - a) * ((2 * b).choose (b - a) : ℤ)
  suffices h : ∀ d : ℕ, ∀ m', i ≤ m' → m' - i = d →
      (∑ j ∈ Finset.Icc i m', U i j * (invCoeffB m' j : ℤ)) = if i = m' then 1 else 0 by
    simpa [U, mul_assoc] using h (m - i) m him rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro m' him' hd
    rcases eq_or_lt_of_le him' with rfl | hlt
    · simp [U]
    · simp only [hlt.ne, ↓reduceIte]
      have hconv : (∑ r ∈ Finset.Icc i m',
          (∑ j ∈ Finset.Icc i r, U i j * (invCoeffB r j : ℤ)) * U r m') = U i m' := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [← sum_Icc_Icc_swap i m' (fun j r ↦ U i j * ((invCoeffB r j : ℤ) * U r m'))]
        have hinner : ∀ j ∈ Finset.Icc i m',
            (∑ r ∈ Finset.Icc j m', U i j * ((invCoeffB r j : ℤ) * U r m')) =
              if j = m' then U i m' else 0 := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [← Finset.mul_sum]
          have horth := sum_invCoeffB_mul_choose hj.2
          have hrew : (∑ r ∈ Finset.Icc j m', (invCoeffB r j : ℤ) * U r m') =
              ∑ r ∈ Finset.Icc j m',
                (-1 : ℤ) ^ (m' - r) * (invCoeffB r j : ℤ) * ((2 * m').choose (m' - r) : ℤ) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only [U]
            ring
          rw [hrew, horth]
          by_cases hjm : j = m'
          · subst hjm; simp
          · simp [hjm]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
        simp [Finset.mem_Icc, him']
      have hsplit : (∑ r ∈ Finset.Icc i m',
          (∑ j ∈ Finset.Icc i r, U i j * (invCoeffB r j : ℤ)) * U r m') =
          U i m' + ∑ j ∈ Finset.Icc i m', U i j * (invCoeffB m' j : ℤ) := by
        have hmem_m : m' ∈ Finset.Icc i m' := Finset.mem_Icc.mpr ⟨him', le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hmem_m]
        have hdiag_m : U m' m' = 1 := by simp [U]
        rw [hdiag_m, mul_one]
        have herase : (∑ r ∈ (Finset.Icc i m').erase m',
            (∑ j ∈ Finset.Icc i r, U i j * (invCoeffB r j : ℤ)) * U r m') = U i m' := by
          have hmem_i : i ∈ (Finset.Icc i m').erase m' :=
            Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_Icc.mpr ⟨le_rfl, him'⟩⟩
          rw [← Finset.add_sum_erase _ _ hmem_i]
          have hdiag_i : (∑ j ∈ Finset.Icc i i, U i j * (invCoeffB i j : ℤ)) = 1 := by
            simp [U]
          rw [hdiag_i, one_mul]
          have hrest : (∑ r ∈ ((Finset.Icc i m').erase m').erase i,
              (∑ j ∈ Finset.Icc i r, U i j * (invCoeffB r j : ℤ)) * U r m') = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            simp only [Finset.mem_erase, Finset.mem_Icc] at hr
            have hrd : r - i < d := by omega
            have hne : i ≠ r := fun h ↦ hr.1 h.symm
            rw [ih (r - i) hrd r hr.2.2.1 rfl]
            simp [hne]
          rw [hrest, add_zero]
        rw [herase, add_comm]
      linarith

/-! ### Finite-support sequence inversion over an additive commutative group -/

private lemma sgn_pow_mul_neg_sgn_pow {R : Type*} [CommRing R] (sgn : R) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    sgn ^ (b - a) * (-sgn) ^ (c - b) = (-1 : R) ^ (c - b) * sgn ^ (c - a) := by
  rw [show (-sgn : R) = (-1 : R) * sgn by ring, mul_pow, ← mul_assoc,
    mul_comm (sgn ^ (b - a)) ((-1 : R) ^ (c - b)), mul_assoc, ← pow_add,
    show b - a + (c - b) = c - a by omega]

private lemma neg_sgn_pow_mul_sgn_pow {R : Type*} [CommRing R] (sgn : R) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (-sgn) ^ (b - a) * sgn ^ (c - b) = (-1 : R) ^ (b - a) * sgn ^ (c - a) := by
  rw [show (-sgn : R) = (-1 : R) * sgn by ring, mul_pow, mul_assoc, ← pow_add,
    show b - a + (c - b) = c - a by omega]

private lemma sum_scalar_invCoeffB_choose {R : Type*} [CommRing R] (sgn : R) {j m : ℕ}
    (hjm : j ≤ m) :
    (∑ k ∈ Finset.Icc j m,
        (sgn ^ (k - j) * (invCoeffB k j : R)) *
          ((-sgn) ^ (m - k) * ((2 * m).choose (m - k) : R))) =
      if j = m then 1 else 0 := by
  have hscalar : (∑ k ∈ Finset.Icc j m,
      (sgn ^ (k - j) * (invCoeffB k j : R)) *
        ((-sgn) ^ (m - k) * ((2 * m).choose (m - k) : R))) =
      sgn ^ (m - j) * ((∑ k ∈ Finset.Icc j m,
        (-1 : ℤ) ^ (m - k) * (invCoeffB k j : ℤ) * ((2 * m).choose (m - k) : ℤ) : ℤ) : R) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    calc
      sgn ^ (k - j) * (invCoeffB k j : R) * ((-sgn) ^ (m - k) * ((2 * m).choose (m - k) : R))
          = (sgn ^ (k - j) * (-sgn) ^ (m - k)) *
              ((invCoeffB k j : R) * ((2 * m).choose (m - k) : R)) := by ring
      _ = ((-1 : R) ^ (m - k) * sgn ^ (m - j)) *
            ((invCoeffB k j : R) * ((2 * m).choose (m - k) : R)) := by
          rw [sgn_pow_mul_neg_sgn_pow sgn hk.1 hk.2]
      _ = sgn ^ (m - j) *
            ((-1 : R) ^ (m - k) * (invCoeffB k j : R) * ((2 * m).choose (m - k) : R)) := by ring
  rw [hscalar, sum_invCoeffB_mul_choose hjm]
  by_cases heq : j = m
  · subst heq; simp
  · simp [heq]

private lemma sum_scalar_choose_invCoeffB {R : Type*} [CommRing R] (sgn : R) {k m : ℕ}
    (hkm : k ≤ m) :
    (∑ j ∈ Finset.Icc k m,
        ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R)) *
          (sgn ^ (m - j) * (invCoeffB m j : R))) =
      if k = m then 1 else 0 := by
  have hscalar : (∑ j ∈ Finset.Icc k m,
      ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R)) *
        (sgn ^ (m - j) * (invCoeffB m j : R))) =
      sgn ^ (m - k) * ((∑ j ∈ Finset.Icc k m,
        (-1 : ℤ) ^ (j - k) * ((2 * j).choose (j - k) : ℤ) * (invCoeffB m j : ℤ) : ℤ) : R) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    calc
      (-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R) * (sgn ^ (m - j) * (invCoeffB m j : R))
          = ((-sgn) ^ (j - k) * sgn ^ (m - j)) *
              (((2 * j).choose (j - k) : R) * (invCoeffB m j : R)) := by ring
      _ = ((-1 : R) ^ (j - k) * sgn ^ (m - k)) *
            (((2 * j).choose (j - k) : R) * (invCoeffB m j : R)) := by
          rw [neg_sgn_pow_mul_sgn_pow sgn hj.1 hj.2]
      _ = sgn ^ (m - k) *
            ((-1 : R) ^ (j - k) * ((2 * j).choose (j - k) : R) * (invCoeffB m j : R)) := by ring
  rw [hscalar, sum_choose_mul_invCoeffB hkm]
  by_cases heq : k = m
  · subst heq; simp
  · simp [heq]

/-- Forward finite-support sequence inversion: if
$R_k = \sum_{j=k}^{N} (-s)^{j-k} \binom{2j}{j-k} V_j$ for all $k \le N$ in an additive
commutative group `M`, then $V_j = \sum_{k=j}^{N} s^{k-j} B_{k,j} R_k$ for all $j \le N$. -/
theorem eq_sum_invCoeffB_smul_of_eq_sum_choose_smul {M : Type*} [AddCommGroup M]
    {V Rseq : ℕ → M} {sgn : ℤ} {N : ℕ}
    (hR : ∀ k ≤ N, Rseq k =
      ∑ j ∈ Finset.Icc k N, ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : ℤ)) • V j)
    {j : ℕ} (hj : j ≤ N) :
    V j = ∑ k ∈ Finset.Icc j N, (sgn ^ (k - j) * (invCoeffB k j : ℤ)) • Rseq k := by
  have hexp : (∑ k ∈ Finset.Icc j N, (sgn ^ (k - j) * (invCoeffB k j : ℤ)) • Rseq k) =
      ∑ k ∈ Finset.Icc j N, ∑ m ∈ Finset.Icc k N,
        ((sgn ^ (k - j) * (invCoeffB k j : ℤ)) *
          ((-sgn) ^ (m - k) * ((2 * m).choose (m - k) : ℤ))) • V m := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hR k hk.2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ smul_smul _ _ _
  rw [hexp, sum_Icc_Icc_swap j N]
  have hinner : ∀ m ∈ Finset.Icc j N,
      (∑ k ∈ Finset.Icc j m,
        ((sgn ^ (k - j) * (invCoeffB k j : ℤ)) *
          ((-sgn) ^ (m - k) * ((2 * m).choose (m - k) : ℤ))) • V m) =
        if j = m then V m else 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [← Finset.sum_smul, sum_scalar_invCoeffB_choose sgn hm.1]
    by_cases hjm : j = m <;> simp [hjm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]
  simp [Finset.mem_Icc, hj]

/-- Converse finite-support sequence inversion: if
$V_j = \sum_{k=j}^{N} s^{k-j} B_{k,j} R_k$ for all $j \le N$ in an additive commutative group `M`,
then $R_k = \sum_{j=k}^{N} (-s)^{j-k} \binom{2j}{j-k} V_j$ for all $k \le N$. -/
theorem eq_sum_choose_smul_of_eq_sum_invCoeffB_smul {M : Type*} [AddCommGroup M]
    {V Rseq : ℕ → M} {sgn : ℤ} {N : ℕ}
    (hV : ∀ j ≤ N, V j =
      ∑ k ∈ Finset.Icc j N, (sgn ^ (k - j) * (invCoeffB k j : ℤ)) • Rseq k)
    {k : ℕ} (hk : k ≤ N) :
    Rseq k = ∑ j ∈ Finset.Icc k N, ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : ℤ)) • V j := by
  have hexp : (∑ j ∈ Finset.Icc k N, ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : ℤ)) • V j) =
      ∑ j ∈ Finset.Icc k N, ∑ m ∈ Finset.Icc j N,
        (((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : ℤ)) *
          (sgn ^ (m - j) * (invCoeffB m j : ℤ))) • Rseq m := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [hV j hj.2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ smul_smul _ _ _
  rw [hexp, sum_Icc_Icc_swap k N]
  have hinner : ∀ m ∈ Finset.Icc k N,
      (∑ j ∈ Finset.Icc k m,
        (((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : ℤ)) *
          (sgn ^ (m - j) * (invCoeffB m j : ℤ))) • Rseq m) =
        if k = m then Rseq m else 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [← Finset.sum_smul, sum_scalar_choose_invCoeffB sgn hm.1]
    by_cases hkm : k = m <;> simp [hkm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]
  simp [Finset.mem_Icc, hk]

/-- Bidirectional finite-support sequence inversion equivalence over any additive commutative
group `M`. -/
theorem macMahonInversion_finset_iff {M : Type*} [AddCommGroup M]
    {V Rseq : ℕ → M} (sgn : ℤ) (N : ℕ) :
    (∀ k ≤ N, Rseq k =
        ∑ j ∈ Finset.Icc k N, ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : ℤ)) • V j) ↔
      (∀ j ≤ N, V j =
        ∑ k ∈ Finset.Icc j N, (sgn ^ (k - j) * (invCoeffB k j : ℤ)) • Rseq k) :=
  ⟨fun hR _ hj ↦ eq_sum_invCoeffB_smul_of_eq_sum_choose_smul hR hj,
   fun hV _ hk ↦ eq_sum_choose_smul_of_eq_sum_invCoeffB_smul hV hk⟩

/-! ### Formal power series inversion in `R⟦X⟧` -/

private lemma hasSum_coeff_upper_triangular {R : Type*} [CommRing R] [TopologicalSpace R]
    (w : ℕ → R) {F : ℕ → R⟦X⟧} (hF : ∀ j, (PowerSeries.X : R⟦X⟧) ^ j ∣ F j) (k n : ℕ) :
    HasSum (fun j : ℕ ↦ (if k ≤ j then w j • F j else 0).coeff n)
      (∑ j ∈ Finset.Icc k n, w j * (F j).coeff n) := by
  have hfin : HasSum (fun j : ℕ ↦ (if k ≤ j then w j • F j else 0).coeff n)
      (∑ j ∈ Finset.Icc k n, (if k ≤ j then w j • F j else 0).coeff n) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    by_cases hkj : k ≤ j
    · simp only [hkj, ↓reduceIte, map_smul, smul_eq_mul]
      rw [PowerSeries.X_pow_dvd_iff.mp (hF j) n (by omega), mul_zero]
    · simp [hkj]
  have heq : (∑ j ∈ Finset.Icc k n, (if k ≤ j then w j • F j else 0).coeff n) =
      ∑ j ∈ Finset.Icc k n, w j * (F j).coeff n := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    simp [hj.1]
  rwa [heq] at hfin

private lemma sum_Icc_convolve_delta {R : Type*} [CommRing R] {A B : ℕ → ℕ → R}
    (hAB : ∀ {a b : ℕ}, a ≤ b → (∑ k ∈ Finset.Icc a b, A a k * B k b) = if a = b then 1 else 0)
    {x y : ℕ → R} {j n : ℕ} (hjn : j ≤ n)
    (hx : ∀ k ≤ n, x k = ∑ m ∈ Finset.Icc k n, B k m * y m) :
    (∑ k ∈ Finset.Icc j n, A j k * x k) = y j := by
  have hexp : (∑ k ∈ Finset.Icc j n, A j k * x k) =
      ∑ k ∈ Finset.Icc j n, ∑ m ∈ Finset.Icc k n, (A j k * B k m) * y m := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hx k hk.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hexp, sum_Icc_Icc_swap j n]
  have hinner : ∀ m ∈ Finset.Icc j n,
      (∑ k ∈ Finset.Icc j m, (A j k * B k m) * y m) = if j = m then y m else 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [← Finset.sum_mul, hAB hm.1]
    by_cases hjm : j = m <;> simp [hjm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]
  simp [Finset.mem_Icc, hjn]

private lemma eq_tsum_subtype_of_hasSum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [T2Space α] {j : ℕ} {f : ℕ → α} {v : α}
    (h : HasSum (fun k : ℕ ↦ if j ≤ k then f k else 0) v) :
    v = ∑' k : {k : ℕ // j ≤ k}, f k := by
  let g : ℕ → α := fun k ↦ if j ≤ k then f k else 0
  have hinj : HasSum (g ∘ (Subtype.val : {k : ℕ // j ≤ k} → ℕ)) v := by
    refine ((Subtype.val_injective (p := fun k : ℕ ↦ j ≤ k)).hasSum_iff ?_).mpr h
    intro k hk
    have hnot : ¬ j ≤ k := fun hjk ↦ hk ⟨⟨k, hjk⟩, rfl⟩
    simp [g, hnot]
  exact (hinj.congr_fun fun k ↦ by simp [g, k.2]).tsum_eq.symm

/-- Formal power series Chebyshev–Catalan inversion in `R⟦X⟧` equipped with the coefficientwise
product topology: if $X^j \mid V_j$ for all $j$ and
$R_k = \sum_{j \ge k} (-s)^{j-k} \binom{2j}{j-k} V_j$ for all $k$, then $X^k \mid R_k$ for all $k$
and $V_j = \sum_{k \ge j} s^{k-j} B_{k,j} R_k$ for all $j$. -/
theorem macMahonInversion_series {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {sgn : R} {V Rseq : ℕ → R⟦X⟧}
    (hV : ∀ j, (PowerSeries.X : R⟦X⟧) ^ j ∣ V j)
    (hR : ∀ k, HasSum (fun j : ℕ ↦
      if k ≤ j then ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R)) • V j else 0) (Rseq k)) :
    (∀ k, (PowerSeries.X : R⟦X⟧) ^ k ∣ Rseq k) ∧
      ∀ j, HasSum (fun k : ℕ ↦
        if j ≤ k then (sgn ^ (k - j) * (invCoeffB k j : R)) • Rseq k else 0) (V j) := by
  have hR_coeff : ∀ k n : ℕ, (Rseq k).coeff n =
      ∑ j ∈ Finset.Icc k n, ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R)) * (V j).coeff n :=
    fun k n ↦ ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp (hR k) n).unique
      (hasSum_coeff_upper_triangular
        (fun j ↦ (-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R)) hV k n)
  have hdvdR : ∀ k, (PowerSeries.X : R⟦X⟧) ^ k ∣ Rseq k := by
    intro k
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [hR_coeff k n, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  refine ⟨hdvdR, fun j ↦ (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mpr fun n ↦ ?_⟩
  have hfin := hasSum_coeff_upper_triangular
    (fun k ↦ sgn ^ (k - j) * (invCoeffB k j : R)) hdvdR j n
  suffices hsum_eq : (∑ k ∈ Finset.Icc j n,
      (sgn ^ (k - j) * (invCoeffB k j : R)) * (Rseq k).coeff n) = (V j).coeff n by
    rwa [hsum_eq] at hfin
  by_cases hjn : j ≤ n
  · exact sum_Icc_convolve_delta (fun hab ↦ sum_scalar_invCoeffB_choose sgn hab) hjn
      fun k _ ↦ hR_coeff k n
  · rw [Finset.Icc_eq_empty hjn, Finset.sum_empty,
      PowerSeries.X_pow_dvd_iff.mp (hV j) n (by omega)]

/-- `tsum` form of formal power series Chebyshev–Catalan inversion in `R⟦X⟧`. -/
theorem eq_tsum_invCoeffB_smul_of_hasSum_choose_smul {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {sgn : R} {V Rseq : ℕ → R⟦X⟧}
    (hV : ∀ j, (PowerSeries.X : R⟦X⟧) ^ j ∣ V j)
    (hR : ∀ k, HasSum (fun j : ℕ ↦
      if k ≤ j then ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R)) • V j else 0) (Rseq k))
    (j : ℕ) :
    V j = ∑' k : ℕ, if j ≤ k then (sgn ^ (k - j) * (invCoeffB k j : R)) • Rseq k else 0 :=
  ((macMahonInversion_series hV hR).2 j).tsum_eq.symm

/-- Subtype `tsum` form $V_j = \sum'_{k \ge j} s^{k-j} B_{k,j} R_k$ of formal power series
inversion in `R⟦X⟧`. -/
theorem eq_tsum_subtype_invCoeffB_smul_of_hasSum_choose_smul {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {sgn : R} {V Rseq : ℕ → R⟦X⟧}
    (hV : ∀ j, (PowerSeries.X : R⟦X⟧) ^ j ∣ V j)
    (hR : ∀ k, HasSum (fun j : ℕ ↦
      if k ≤ j then ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R)) • V j else 0) (Rseq k))
    (j : ℕ) :
    V j = ∑' k : {k : ℕ // j ≤ k},
      (sgn ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : R)) • Rseq k :=
  eq_tsum_subtype_of_hasSum ((macMahonInversion_series hV hR).2 j)

/-- Converse formal power series inversion in `R⟦X⟧`: if $X^k \mid R_k$ for all $k$ and
$V_j = \sum_{k \ge j} s^{k-j} B_{k,j} R_k$ for all $j$, then $X^j \mid V_j$ for all $j$ and
$R_k = \sum_{j \ge k} (-s)^{j-k} \binom{2j}{j-k} V_j$ for all $k$. -/
theorem hasSum_choose_smul_of_hasSum_invCoeffB_smul {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {sgn : R} {V Rseq : ℕ → R⟦X⟧}
    (hR : ∀ k, (PowerSeries.X : R⟦X⟧) ^ k ∣ Rseq k)
    (hV : ∀ j, HasSum (fun k : ℕ ↦
      if j ≤ k then (sgn ^ (k - j) * (invCoeffB k j : R)) • Rseq k else 0) (V j)) :
    (∀ j, (PowerSeries.X : R⟦X⟧) ^ j ∣ V j) ∧
      ∀ k, HasSum (fun j : ℕ ↦
        if k ≤ j then ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R)) • V j else 0) (Rseq k) := by
  have hV_coeff : ∀ j n : ℕ, (V j).coeff n =
      ∑ k ∈ Finset.Icc j n, (sgn ^ (k - j) * (invCoeffB k j : R)) * (Rseq k).coeff n :=
    fun j n ↦ ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp (hV j) n).unique
      (hasSum_coeff_upper_triangular (fun k ↦ sgn ^ (k - j) * (invCoeffB k j : R)) hR j n)
  have hdvdV : ∀ j, (PowerSeries.X : R⟦X⟧) ^ j ∣ V j := by
    intro j
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [hV_coeff j n, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  refine ⟨hdvdV, fun k ↦ (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mpr fun n ↦ ?_⟩
  have hfin := hasSum_coeff_upper_triangular
    (fun j ↦ (-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R)) hdvdV k n
  suffices hsum_eq : (∑ j ∈ Finset.Icc k n,
      ((-sgn) ^ (j - k) * ((2 * j).choose (j - k) : R)) * (V j).coeff n) = (Rseq k).coeff n by
    rwa [hsum_eq] at hfin
  by_cases hkn : k ≤ n
  · exact sum_Icc_convolve_delta (fun hab ↦ sum_scalar_choose_invCoeffB sgn hab) hkn
      fun j _ ↦ hV_coeff j n
  · rw [Finset.Icc_eq_empty hkn, Finset.sum_empty,
      PowerSeries.X_pow_dvd_iff.mp (hR k) n (by omega)]

private lemma int_scalar_mul_eq_smul {R : Type*} [CommRing R] (s : ℤ) (d m : ℕ) (f : R⟦X⟧) :
    (s : R⟦X⟧) ^ d * (m : R⟦X⟧) * f = ((s : R) ^ d * (m : R)) • f := by
  rw [Algebra.smul_def]
  simp

/-- Ring-multiplication specialization of `macMahonInversion_series` for integer sign weights
`sgn : ℤ` (such as `sgn = 1` or `sgn = -1`), written directly with `*` in `R⟦X⟧`. -/
theorem macMahonInversion_series_int {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {sgn : ℤ} {V Rseq : ℕ → R⟦X⟧}
    (hV : ∀ j, (PowerSeries.X : R⟦X⟧) ^ j ∣ V j)
    (hR : ∀ k, HasSum (fun j : ℕ ↦
      if k ≤ j then (-sgn : R⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : R⟦X⟧) * V j else 0)
      (Rseq k)) :
    (∀ k, (PowerSeries.X : R⟦X⟧) ^ k ∣ Rseq k) ∧
      ∀ j, HasSum (fun k : ℕ ↦
        if j ≤ k then (sgn : R⟦X⟧) ^ (k - j) * (invCoeffB k j : R⟦X⟧) * Rseq k else 0) (V j) := by
  have hR' : ∀ k, HasSum (fun j : ℕ ↦
      if k ≤ j then ((-(sgn : R)) ^ (j - k) * ((2 * j).choose (j - k) : R)) • V j else 0)
      (Rseq k) := by
    intro k
    refine (hR k).congr_fun fun j ↦ ?_
    by_cases hkj : k ≤ j
    · simp only [hkj, ↓reduceIte]
      have hcast : (-sgn : R⟦X⟧) = ((-sgn : ℤ) : R⟦X⟧) := by push_cast; rfl
      rw [hcast, int_scalar_mul_eq_smul, Int.cast_neg]
    · simp [hkj]
  obtain ⟨hdvd, hinv⟩ := macMahonInversion_series hV hR'
  refine ⟨hdvd, fun j ↦ (hinv j).congr_fun fun k ↦ ?_⟩
  by_cases hjk : j ≤ k
  · simp only [hjk, ↓reduceIte]
    exact int_scalar_mul_eq_smul sgn (k - j) (invCoeffB k j) (Rseq k)
  · simp [hjk]

/-- `tsum` corollary of `macMahonInversion_series_int` written with `*` in `R⟦X⟧`. -/
theorem eq_tsum_invCoeffB_mul_of_hasSum_choose_mul {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {sgn : ℤ} {V Rseq : ℕ → R⟦X⟧}
    (hV : ∀ j, (PowerSeries.X : R⟦X⟧) ^ j ∣ V j)
    (hR : ∀ k, HasSum (fun j : ℕ ↦
      if k ≤ j then (-sgn : R⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : R⟦X⟧) * V j else 0)
      (Rseq k))
    (j : ℕ) :
    V j = ∑' k : ℕ,
      if j ≤ k then (sgn : R⟦X⟧) ^ (k - j) * (invCoeffB k j : R⟦X⟧) * Rseq k else 0 :=
  ((macMahonInversion_series_int hV hR).2 j).tsum_eq.symm

/-- Subtype `tsum` corollary of `macMahonInversion_series_int` written with `*` in `R⟦X⟧`. -/
theorem eq_tsum_subtype_invCoeffB_mul_of_hasSum_choose_mul {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {sgn : ℤ} {V Rseq : ℕ → R⟦X⟧}
    (hV : ∀ j, (PowerSeries.X : R⟦X⟧) ^ j ∣ V j)
    (hR : ∀ k, HasSum (fun j : ℕ ↦
      if k ≤ j then (-sgn : R⟦X⟧) ^ (j - k) * ((2 * j).choose (j - k) : R⟦X⟧) * V j else 0)
      (Rseq k))
    (j : ℕ) :
    V j = ∑' k : {k : ℕ // j ≤ k},
      (sgn : R⟦X⟧) ^ ((k : ℕ) - j) * (invCoeffB (k : ℕ) j : R⟦X⟧) * Rseq k :=
  eq_tsum_subtype_of_hasSum ((macMahonInversion_series_int hV hR).2 j)

/-! ### Formal-to-analytic evaluation Fubini bridge -/

/-- Formal-to-analytic evaluation Fubini bridge: if a family `f : ℕ → ℤ⟦X⟧` is coefficientwise
finitely supported with coefficientwise sum `g : ℤ⟦X⟧`, and the double family
`(k, n) ↦ ‖((f k).coeff n : 𝕜) * q ^ n‖` is summable in a complete normed field `𝕜`, then each
power series `f k` and `g` is summable at `q` and the series of analytic evaluations converges to
the analytic evaluation of `g`. -/
theorem hasSum_eval_intPowerSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f : ℕ → ℤ⟦X⟧} {g : ℤ⟦X⟧}
    (hfg : ∀ n : ℕ, ∃ B : ℕ,
      (∀ k, B ≤ k → (f k).coeff n = 0) ∧ (∑ k ∈ Finset.range B, (f k).coeff n) = g.coeff n)
    {q : 𝕜}
    (hsum : Summable (fun p : ℕ × ℕ ↦ ‖((f p.1).coeff p.2 : 𝕜) * q ^ p.2‖)) :
    (∀ k : ℕ, Summable (fun n : ℕ ↦ ((f k).coeff n : 𝕜) * q ^ n)) ∧
      Summable (fun n : ℕ ↦ (g.coeff n : 𝕜) * q ^ n) ∧
      HasSum (fun k : ℕ ↦ ∑' n : ℕ, ((f k).coeff n : 𝕜) * q ^ n)
        (∑' n : ℕ, (g.coeff n : 𝕜) * q ^ n) := by
  let F : ℕ × ℕ → 𝕜 := fun p ↦ ((f p.1).coeff p.2 : 𝕜) * q ^ p.2
  have hF : Summable F := hsum.of_norm
  have hcol : ∀ n : ℕ, (∑' k : ℕ, F (k, n)) = (g.coeff n : 𝕜) * q ^ n := by
    intro n
    obtain ⟨B, hB0, hBsum⟩ := hfg n
    have hfin : HasSum (fun k : ℕ ↦ F (k, n)) (∑ k ∈ Finset.range B, F (k, n)) := by
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      simp [F, hB0 k hk]
    rw [hfin.tsum_eq]
    calc
      (∑ k ∈ Finset.range B, ((f k).coeff n : 𝕜) * q ^ n)
          = (∑ k ∈ Finset.range B, ((f k).coeff n : 𝕜)) * q ^ n := (Finset.sum_mul _ _ _).symm
      _ = ((∑ k ∈ Finset.range B, (f k).coeff n : ℤ) : 𝕜) * q ^ n := by push_cast; rfl
      _ = (g.coeff n : 𝕜) * q ^ n := by rw [hBsum]
  have hg_sum : Summable (fun n : ℕ ↦ (g.coeff n : 𝕜) * q ^ n) := by
    have hswap := hF.prod_symm.prod
    refine hswap.congr fun n ↦ ?_
    rw [← hcol n]
    rfl
  have hrow := hF.prod.hasSum
  have hcomm : (∑' k : ℕ, ∑' n : ℕ, F (k, n)) = ∑' n : ℕ, (g.coeff n : 𝕜) * q ^ n := by
    have hc : (∑' k : ℕ, ∑' n : ℕ, F (k, n)) = ∑' n : ℕ, ∑' k : ℕ, F (k, n) :=
      (Summable.tsum_comm (f := fun k n ↦ F (k, n)) hF).symm
    rw [hc]
    simp_rw [hcol]
  rw [hcomm] at hrow
  exact ⟨fun k ↦ hF.prod_factor k, hg_sum, hrow⟩

/-- Formal-to-analytic evaluation bridge directly from `HasSum f g` in `ℤ⟦X⟧` (equipped with the
coefficientwise discrete topology) and absolute double summability at `q`. -/
theorem hasSum_eval_intPowerSeries_of_hasSum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {f : ℕ → ℤ⟦X⟧} {g : ℤ⟦X⟧} (hfg : HasSum f g) {q : 𝕜}
    (hsum : Summable (fun p : ℕ × ℕ ↦ ‖((f p.1).coeff p.2 : 𝕜) * q ^ p.2‖)) :
    (∀ k : ℕ, Summable (fun n : ℕ ↦ ((f k).coeff n : 𝕜) * q ^ n)) ∧
      Summable (fun n : ℕ ↦ (g.coeff n : 𝕜) * q ^ n) ∧
      HasSum (fun k : ℕ ↦ ∑' n : ℕ, ((f k).coeff n : 𝕜) * q ^ n)
        (∑' n : ℕ, (g.coeff n : 𝕜) * q ^ n) := by
  refine hasSum_eval_intPowerSeries (fun n ↦ ?_) hsum
  have hn := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hfg n
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop, (∑ k ∈ s, (f k).coeff n) = g.coeff n := by
    have hmem : ({g.coeff n} : Set ℤ) ∈ nhds (g.coeff n) := isOpen_discrete _ |>.mem_nhds rfl
    simpa using hn.eventually hmem
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hev
  let B : ℕ := s₀.sup id + 1
  have hsub : s₀ ⊆ Finset.range B := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  refine ⟨B, fun k hk ↦ ?_, hs₀ (Finset.range B) hsub⟩
  have hk_not : k ∉ Finset.range B := by simp [hk]
  have hins := hs₀ (insert k (Finset.range B)) (hsub.trans (Finset.subset_insert _ _))
  rw [Finset.sum_insert hk_not, hs₀ (Finset.range B) hsub] at hins
  omega

end Papers.arxiv_2512_00978
