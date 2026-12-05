module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, Luca Sabatini,
   "Probabilistic construction of some extremal p-groups", arXiv:2502.05821,
   https://arxiv.org/abs/2502.05821, DOI: https://doi.org/10.1016/j.jalgebra.2025.06.013.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05821.PoissonBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

/-!
# Section 4 Exponent Inequalities and Asymptotic Tail Bounds

This module formalizes the polynomial exponent inequalities, finite-sum bounds, strict `< 1`
thresholds, and $n, p \to \infty$ asymptotic decay estimates used in Propositions 4.1, 4.4, and 4.5
of Eberhard and Sabatini's *"Probabilistic construction of some extremal $p$-groups"*.

## Main declarations

- **Proposition 4.1 high-dimension ($\dim H \ge 4$) bounds**:
  - `prop41_high_dim_exponent_le`, `pow_high_dim_mul_inv_le`, `sum_high_dim_bound_le`,
    `tendsto_high_dim_bound_atTop_n`, `tendsto_high_dim_bound_atTop_p`.
- **Proposition 4.1 three-dimensional moment error bounds**:
  - `four_mul_mul_sub_le_nine_mul_sq`, `sum_prop41_error_zpow_bound_le`,
    `sum_prop41_error_bound_le`, `sum_prop41_qBinom_error_bound_le`,
    `tendsto_prop41_error_bound_atTop`.
- **Proposition 4.4 ($p \ne 2$ $d$-maximality) bounds**:
  - `prop43_exponent_le`, `sum_prop43_bound_le`, `prop43_bound_lt_one`,
    `tendsto_prop43_bound_atTop_n`, `tendsto_prop43_bound_atTop_p`.
- **Proposition 4.5 ($p = 2$ $d$-maximality) bounds**:
  - `prop44_exponent_eq`, `sum_prop44_bound_le`, `prop44_bound_lt_one`,
    `tendsto_prop44_bound_atTop_n`.

## Source correspondence

- `main.tex` (`arXiv:2502.05821`):
  - Section 4 (`\label{prop:alt-1}`, ll. 579–590, 626–636): `prop41_high_dim_exponent_le`,
    `pow_high_dim_mul_inv_le`, `sum_high_dim_bound_le`, `tendsto_high_dim_bound_atTop_n`,
    `tendsto_high_dim_bound_atTop_p`, `four_mul_mul_sub_le_nine_mul_sq`,
    `sum_prop41_error_zpow_bound_le`, `sum_prop41_error_bound_le`,
    `sum_prop41_qBinom_error_bound_le`, `tendsto_prop41_error_bound_atTop`.
  - Section 4 (`\label{prop:alt-2}`, ll. 722–740): `prop43_exponent_le`, `sum_prop43_bound_le`,
    `prop43_bound_lt_one`, `tendsto_prop43_bound_atTop_n`, `tendsto_prop43_bound_atTop_p`.
  - Section 4 (`\label{prop:alt-3}`, ll. 763–772): `prop44_exponent_eq`, `sum_prop44_bound_le`,
    `prop44_bound_lt_one`, `tendsto_prop44_bound_atTop_n`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

open Filter Topology

section SectionFourBounds

/-- Exponent inequality for $h$-dimensional subspaces ($4 \le h \le n - 1$, $n \ge 5$) in the
bounding of bad subspaces of dimension at least $4$:
$h(n - h) + (h - 3)(n - h) + (n - 4) \le \binom{h}{2}(n - h)$. -/
theorem prop41_high_dim_exponent_le {n h : ℕ} (hn : 5 ≤ n) (hh4 : 4 ≤ h) (hhn : h ≤ n - 1) :
    h * (n - h) + (h - 3) * (n - h) + (n - 4) ≤ h.choose 2 * (n - h) := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [show 2 * (h.choose 2 * (n - h)) = (2 * h.choose 2) * (n - h) by ring,
    two_mul_choose_two_nat]
  zify [show 1 ≤ h by omega, show 3 ≤ h by omega, show 4 ≤ n by omega, show h ≤ n by omega]
  have h1 : (0 : ℤ) ≤ (h : ℤ) - 4 := by omega
  have h2 : (0 : ℤ) ≤ (n : ℤ) - 1 - (h : ℤ) := by omega
  have h3 : (0 : ℤ) ≤ ((h : ℤ) - 1) * ((n : ℤ) - (h : ℤ)) - 2 := by nlinarith
  have hid : (h : ℤ) * ((h : ℤ) - 1) * ((n : ℤ) - (h : ℤ)) -
      2 * ((h : ℤ) * ((n : ℤ) - (h : ℤ)) + ((h : ℤ) - 3) * ((n : ℤ) - (h : ℤ)) +
        ((n : ℤ) - 4)) =
      ((h : ℤ) - 4) * (((h : ℤ) - 1) * ((n : ℤ) - (h : ℤ)) - 2) := by ring
  nlinarith

/-- Real power bound for $h$-dimensional subspaces ($p \ge 2$, $n \ge 5$, $4 \le h \le n - 1$):
$p^{h(n-h)} p^{(h-3)(n-h)} p^{-\binom{h}{2}(n-h)} \le p^{-(n-4)}$. -/
theorem pow_high_dim_mul_inv_le {p n h : ℕ} (hp : 2 ≤ p) (hn : 5 ≤ n) (hh4 : 4 ≤ h)
    (hhn : h ≤ n - 1) :
    (p : ℝ) ^ (h * (n - h)) * (p : ℝ) ^ ((h - 3) * (n - h)) *
        ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹ ≤
      ((p : ℝ) ^ (n - 4))⁻¹ :=
  inv_pow_add_le_inv_pow hp (prop41_high_dim_exponent_le hn hh4 hhn)

/-- Summing the $h$-dimensional upper bound over $4 \le h \le n - 1$ for $p \ge 2$ and $n \ge 5$
gives at most $16(n - 4) p^{-(n - 4)}$. -/
theorem sum_high_dim_bound_le {p n : ℕ} (hp : 2 ≤ p) (hn : 5 ≤ n) :
    ∑ h ∈ Finset.Icc 4 (n - 1),
        16 * ((p : ℝ) ^ (h * (n - h)) * (p : ℝ) ^ ((h - 3) * (n - h)) *
          ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹) ≤
      16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ := by
  have hle : ∑ h ∈ Finset.Icc 4 (n - 1),
      16 * ((p : ℝ) ^ (h * (n - h)) * (p : ℝ) ^ ((h - 3) * (n - h)) *
        ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹) ≤
      ∑ _h ∈ Finset.Icc 4 (n - 1), (16 : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ := by
    refine Finset.sum_le_sum fun h hh ↦ ?_
    rw [Finset.mem_Icc] at hh
    exact mul_le_mul_of_nonneg_left (pow_high_dim_mul_inv_le hp hn hh.1 hh.2) (by norm_num)
  refine hle.trans_eq ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show n - 1 + 1 - 4 = n - 4 by omega]
  ring

/-- For fixed $p \ge 2$, $\lim_{n \to \infty} 16 (n - 4) p^{-(n - 4)} = 0$. -/
theorem tendsto_high_dim_bound_atTop_n {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun n : ℕ ↦ 16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹) atTop (𝓝 0) := by
  have hbase : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((p : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_natCast_of_two_le hp)
  simpa [mul_assoc] using
    (hbase.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 4, fun n hn ↦ by omega⟩)).const_mul 16

/-- For fixed $n \ge 5$, $\lim_{p \to \infty} 16 (n - 4) p^{-(n - 4)} = 0$. -/
theorem tendsto_high_dim_bound_atTop_p {n : ℕ} (hn : 5 ≤ n) :
    Tendsto (fun p : ℕ ↦ 16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹) atTop (𝓝 0) := by
  have hpow : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (n - 4)) atTop atTop :=
    (tendsto_pow_atTop (by omega : n - 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  simpa using (tendsto_inv_atTop_zero.comp hpow).const_mul (16 * ((n - 4 : ℕ) : ℝ))

/-- Quadratic maximization identity in $\mathbb{Z}$: $4 d (3k + 3 - d) \le 9 (k + 1)^2$ for all
$d, k \in \mathbb{Z}$. -/
theorem four_mul_mul_sub_le_nine_mul_sq (d k : ℤ) :
    4 * d * (3 * k + 3 - d) ≤ 9 * (k + 1) ^ 2 := by
  have hsq : 0 ≤ (2 * d - 3 * (k + 1)) ^ 2 := sq_nonneg _
  have hid : 9 * (k + 1) ^ 2 - 4 * d * (3 * k + 3 - d) = (2 * d - 3 * (k + 1)) ^ 2 := by ring
  linarith

private lemma prop41_zpow_exponent_le (n d k : ℕ) :
    (d : ℤ) * ((n : ℤ) - (d : ℤ)) + 3 * ((d : ℤ) - 3) * (k : ℤ) -
        ((n : ℤ) - 3) * ((d : ℤ) + 1) ≤
      -(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ) := by
  have hid : (d : ℤ) * ((n : ℤ) - (d : ℤ)) + 3 * ((d : ℤ) - 3) * (k : ℤ) -
      ((n : ℤ) - 3) * ((d : ℤ) + 1) =
      -(n : ℤ) + 3 - 9 * (k : ℤ) + (d : ℤ) * (3 * (k : ℤ) + 3 - (d : ℤ)) := by ring
  have h4 := four_mul_mul_sub_le_nine_mul_sq (d : ℤ) (k : ℤ)
  have hdiv : (d : ℤ) * (3 * (k : ℤ) + 3 - (d : ℤ)) ≤ 9 * ((k : ℤ) + 1) ^ 2 / 4 :=
    Int.le_ediv_of_mul_le (by norm_num) (by linarith)
  linarith

/-- Integer-exponent error sum bound for the $3$-dimensional subspace moments ($p \ge 2$,
$n \ge 3$, $k \ge 2$). -/
theorem sum_prop41_error_zpow_bound_le {p n k : ℕ} (hp : 2 ≤ p) (hn : 3 ≤ n) (hk : 2 ≤ k) :
    ∑ d ∈ Finset.Icc 3 (3 * k - 1),
        (p : ℝ) ^ ((d : ℤ) * ((n : ℤ) - (d : ℤ))) * (p : ℝ) ^ (3 * (d - 3) * k) *
          ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ ≤
      ((3 * k - 3 : ℕ) : ℝ) *
        (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ)) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hle : ∑ d ∈ Finset.Icc 3 (3 * k - 1),
      (p : ℝ) ^ ((d : ℤ) * ((n : ℤ) - (d : ℤ))) * (p : ℝ) ^ (3 * (d - 3) * k) *
        ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ ≤
      ∑ _d ∈ Finset.Icc 3 (3 * k - 1),
        (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have h1 : (p : ℝ) ^ (3 * (d - 3) * k) = (p : ℝ) ^ (3 * ((d : ℤ) - 3) * (k : ℤ)) := by
      rw [← zpow_natCast]; congr 1; zify [hd.1]
    have h2 : ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ =
        (p : ℝ) ^ (-(((n : ℤ) - 3) * ((d : ℤ) + 1))) := by
      rw [← zpow_natCast, ← zpow_neg]; congr 1; zify [hn]
    rw [h1, h2, ← zpow_add₀ hp0, ← zpow_add₀ hp0, sub_eq_add_neg]
    exact zpow_le_zpow_right₀ hp1 (prop41_zpow_exponent_le n d k)
  refine hle.trans_eq ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show 3 * k - 1 + 1 - 3 = 3 * k - 3 by omega]

/-- Natural-number subtraction form of the error sum bound for the $3$-dimensional subspace moments
when $p \ge 2$, $k \ge 2$, and $3k - 1 \le n$. -/
theorem sum_prop41_error_bound_le {p n k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) (hkn : 3 * k - 1 ≤ n) :
    ∑ d ∈ Finset.Icc 3 (3 * k - 1),
        (p : ℝ) ^ (d * (n - d)) * (p : ℝ) ^ (3 * (d - 3) * k) *
          ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ ≤
      ((3 * k - 3 : ℕ) : ℝ) *
        (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ)) := by
  have heq : ∑ d ∈ Finset.Icc 3 (3 * k - 1),
      (p : ℝ) ^ (d * (n - d)) * (p : ℝ) ^ (3 * (d - 3) * k) *
        ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ =
      ∑ d ∈ Finset.Icc 3 (3 * k - 1),
        (p : ℝ) ^ ((d : ℤ) * ((n : ℤ) - (d : ℤ))) * (p : ℝ) ^ (3 * (d - 3) * k) *
          ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    rw [← zpow_natCast]; congr 3; zify [show d ≤ n by omega]
  rw [heq]
  exact sum_prop41_error_zpow_bound_le hp (by omega) hk

/-- Gaussian binomial error sum bound for the $3$-dimensional subspace moments ($p \ge 2$,
$n \ge 3$, $k \ge 2$). -/
theorem sum_prop41_qBinom_error_bound_le {p n k : ℕ} (hp : 2 ≤ p) (hn : 3 ≤ n) (hk : 2 ≤ k) :
    ∑ d ∈ Finset.Icc 3 (3 * k - 1),
        qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ k * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ ≤
      (4 : ℝ) ^ (k + 1) * ((3 * k - 3 : ℕ) : ℝ) *
        (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ)) := by
  have hsum : ∑ d ∈ Finset.Icc 3 (3 * k - 1),
      qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ k * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ ≤
      (4 : ℝ) ^ (k + 1) * ∑ d ∈ Finset.Icc 3 (3 * k - 1),
        (p : ℝ) ^ ((d : ℤ) * ((n : ℤ) - (d : ℤ))) * (p : ℝ) ^ (3 * (d - 3) * k) *
          ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    rcases lt_or_ge n d with hnd | hdn
    · rw [qBinom_eq_zero_of_lt _ hnd, zero_mul, zero_mul]; positivity
    · have hnd_cast : (p : ℝ) ^ (d * (n - d)) = (p : ℝ) ^ ((d : ℤ) * ((n : ℤ) - (d : ℤ))) := by
        rw [← zpow_natCast]; congr 1; zify [hdn]
      have h1 : qBinom (p : ℝ) n d ≤ 4 * (p : ℝ) ^ ((d : ℤ) * ((n : ℤ) - (d : ℤ))) := by
        simpa [hnd_cast] using qBinom_le_four_mul_pow hp n d
      have h2 : qBinom (p : ℝ) d 3 ^ k ≤ (4 : ℝ) ^ k * (p : ℝ) ^ (3 * (d - 3) * k) := by
        have hpow := pow_le_pow_left₀ (qBinom_nonneg (Nat.cast_nonneg p) d 3)
          (qBinom_le_four_mul_pow hp d 3) k
        simpa [mul_pow, ← pow_mul] using hpow
      have h0b := pow_nonneg (qBinom_nonneg (Nat.cast_nonneg p) d 3) k
      have hprod := mul_le_mul h1 h2 h0b (by positivity)
      calc qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ k * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹
          ≤ (4 * (p : ℝ) ^ ((d : ℤ) * ((n : ℤ) - (d : ℤ)))) *
              ((4 : ℝ) ^ k * (p : ℝ) ^ (3 * (d - 3) * k)) *
              ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = (4 : ℝ) ^ (k + 1) *
              ((p : ℝ) ^ ((d : ℤ) * ((n : ℤ) - (d : ℤ))) * (p : ℝ) ^ (3 * (d - 3) * k) *
                ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹) := by rw [pow_succ']; ring
  calc ∑ d ∈ Finset.Icc 3 (3 * k - 1),
        qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ k * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹
      ≤ (4 : ℝ) ^ (k + 1) * ∑ d ∈ Finset.Icc 3 (3 * k - 1),
          (p : ℝ) ^ ((d : ℤ) * ((n : ℤ) - (d : ℤ))) * (p : ℝ) ^ (3 * (d - 3) * k) *
            ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := hsum
    _ ≤ (4 : ℝ) ^ (k + 1) * (((3 * k - 3 : ℕ) : ℝ) *
          (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ))) :=
        mul_le_mul_of_nonneg_left (sum_prop41_error_zpow_bound_le hp hn hk) (by positivity)
    _ = (4 : ℝ) ^ (k + 1) * ((3 * k - 3 : ℕ) : ℝ) *
          (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ)) := by ring

/-- For fixed $p \ge 2$ and $k \in \mathbb{N}$, the upper bound on the $3$-dimensional moment
error sum converges to $0$ as $n \to \infty$. -/
theorem tendsto_prop41_error_bound_atTop {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (k + 1) * ((3 * k - 3 : ℕ) : ℝ) *
        (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ)))
      atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := one_lt_natCast_of_two_le hp
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  let c : ℝ := (4 : ℝ) ^ (k + 1) * ((3 * k - 3 : ℕ) : ℝ) *
    (p : ℝ) ^ (3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ))
  have hinv : Tendsto (fun n : ℕ ↦ ((p : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hconst : Tendsto (fun n : ℕ ↦ c * ((p : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul c
  refine hconst.congr fun n ↦ ?_
  dsimp only [c]
  rw [mul_assoc, show ((p : ℝ) ^ n)⁻¹ = (p : ℝ) ^ (-(n : ℤ)) by rw [zpow_neg, zpow_natCast],
    ← zpow_add₀ hp0]
  congr 2
  ring

/-- Exponent inequality for $p \ne 2$ $d$-maximality ($n \ge 4$, $3 \le h \le n - 1$):
$(h - 2)(n - h) + 2(n - 3) \le \binom{h}{2}(n - h)$. -/
theorem prop43_exponent_le {n h : ℕ} (hn : 4 ≤ n) (hh3 : 3 ≤ h) (hhn : h ≤ n - 1) :
    (h - 2) * (n - h) + 2 * (n - 3) ≤ h.choose 2 * (n - h) := by
  rcases eq_or_lt_of_le hh3 with rfl | hh4
  · norm_num [Nat.choose]; omega
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [show 2 * (h.choose 2 * (n - h)) = (2 * h.choose 2) * (n - h) by ring,
      two_mul_choose_two_nat]
    zify [show 1 ≤ h by omega, show 2 ≤ h by omega, show 3 ≤ n by omega, show h ≤ n by omega]
    have h1 : (0 : ℤ) ≤ (h : ℤ) - 3 := by omega
    have h2 : (4 : ℤ) ≤ (h : ℤ) := by omega
    have h3 : (1 : ℤ) ≤ (n : ℤ) - (h : ℤ) := by omega
    have h4 : (0 : ℤ) ≤ (h : ℤ) * ((n : ℤ) - (h : ℤ)) - 4 := by nlinarith
    have hid : (h : ℤ) * ((h : ℤ) - 1) * ((n : ℤ) - (h : ℤ)) -
        2 * (((h : ℤ) - 2) * ((n : ℤ) - (h : ℤ)) + 2 * ((n : ℤ) - 3)) =
        ((h : ℤ) - 3) * ((h : ℤ) * ((n : ℤ) - (h : ℤ)) - 4) := by ring
    nlinarith

/-- Exponent identity for the $p = 2$ quadratic-map count ($2 \le h \le n$):
$h(n - h) + (h - 2)(n - h) = \frac{h(h + 1)}{2}(n - h) - (\binom{h}{2} - (h - 2))(n - h)$. -/
theorem prop44_exponent_eq {n h : ℕ} (hh2 : 2 ≤ h) (hhn : h ≤ n) :
    h * (n - h) + (h - 2) * (n - h) =
      h * (h + 1) / 2 * (n - h) - (h.choose 2 - (h - 2)) * (n - h) := by
  have hch_ge : h - 2 ≤ h.choose 2 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [two_mul_choose_two_nat]
    zify [show 1 ≤ h by omega, hh2]
    nlinarith [sq_nonneg ((h : ℤ) - 2)]
  have hge : 2 * (h - 2) ≤ h * (h - 1) := by
    rw [← two_mul_choose_two_nat]; omega
  have hle_rhs : (h.choose 2 - (h - 2)) * (n - h) ≤ h * (h + 1) / 2 * (n - h) := by
    gcongr
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [two_mul_tri_nat, Nat.mul_sub_left_distrib 2, two_mul_choose_two_nat]
    zify [show 1 ≤ h by omega, hh2, hge]
    nlinarith
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  have hleft1 : 2 * (h * (h + 1) / 2 * (n - h)) = h * (h + 1) * (n - h) := by
    rw [← mul_assoc, two_mul_tri_nat]
  have hleft2 : 2 * ((h.choose 2 - (h - 2)) * (n - h)) =
      (h * (h - 1) - 2 * (h - 2)) * (n - h) := by
    calc 2 * ((h.choose 2 - (h - 2)) * (n - h))
        = (2 * (h.choose 2 - (h - 2))) * (n - h) := by ring
      _ = (2 * h.choose 2 - 2 * (h - 2)) * (n - h) := by rw [Nat.mul_sub_left_distrib 2]
      _ = (h * (h - 1) - 2 * (h - 2)) * (n - h) := by rw [two_mul_choose_two_nat]
  have hle2 : (h * (h - 1) - 2 * (h - 2)) * (n - h) ≤ h * (h + 1) * (n - h) := by
    gcongr; zify [show 1 ≤ h by omega, hh2, hge]; nlinarith
  rw [Nat.mul_sub_left_distrib 2, hleft1, hleft2]
  zify [show 1 ≤ h by omega, hh2, hhn, hge, hle2]
  nlinarith

/-- Union bound over $2 \le h \le n - 1$ for $p \ge 2$ and $n \ge 4$ in the odd-$p$
$d$-maximality estimate: at most $4 p^{-(n - 2)} + 4 (n - 3) p^{-2(n - 3)}$. -/
theorem sum_prop43_bound_le {p n : ℕ} (hp : 2 ≤ p) (hn : 4 ≤ n) :
    ∑ h ∈ Finset.Icc 2 (n - 1),
        4 * ((p : ℝ) ^ ((h - 2) * (n - h)) * ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹) ≤
      4 * ((p : ℝ) ^ (n - 2))⁻¹ + 4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹ := by
  have hsplit : Finset.Icc 2 (n - 1) = insert 2 (Finset.Icc 3 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h2 : 4 * ((p : ℝ) ^ ((2 - 2) * (n - 2)) * ((p : ℝ) ^ (Nat.choose 2 2 * (n - 2)))⁻¹) =
      4 * ((p : ℝ) ^ (n - 2))⁻¹ := by simp
  have hrest : ∑ h ∈ Finset.Icc 3 (n - 1),
      4 * ((p : ℝ) ^ ((h - 2) * (n - h)) * ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹) ≤
      4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹ := by
    have hle : ∑ h ∈ Finset.Icc 3 (n - 1),
        4 * ((p : ℝ) ^ ((h - 2) * (n - h)) * ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹) ≤
        ∑ _h ∈ Finset.Icc 3 (n - 1), (4 : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹ := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      rw [Finset.mem_Icc] at hh
      have hterm := inv_pow_add_le_inv_pow (a := (h - 2) * (n - h)) (b := 0) (c := 2 * (n - 3))
        (d := h.choose 2 * (n - h)) hp (by simpa using prop43_exponent_le hn hh.1 hh.2)
      simp only [pow_zero, mul_one] at hterm
      exact mul_le_mul_of_nonneg_left hterm (by norm_num)
    refine hle.trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show n - 1 + 1 - 3 = n - 3 by omega]
    ring
  rw [h2]
  linarith

/-- For all $p \ge 3$ and $n \ge 4$, the odd-$p$ $d$-maximality error bound satisfies
$4 p^{-(n - 2)} + 4 (n - 3) p^{-2(n - 3)} < 1$. -/
theorem prop43_bound_lt_one {p n : ℕ} (hp : 3 ≤ p) (hn : 4 ≤ n) :
    4 * ((p : ℝ) ^ (n - 2))⁻¹ + 4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹ < 1 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have ht1 : 4 * ((p : ℝ) ^ (n - 2))⁻¹ ≤ 4 / 9 := by
    have h := nat_pow_inv_le_of_le (by norm_num) hp3 (by omega : 2 ≤ n - 2)
    norm_num at h
    linarith
  have h9m := nat_sub_le_pow_sub (a := 1) (b := 9) (s := 0) (t := 1) (by decide) (by decide)
    (by decide) (by norm_num) (n - 3) (by omega)
  simp only [Nat.sub_zero] at h9m
  have h9pow : (9 : ℝ) ^ (n - 3) ≤ (p : ℝ) ^ (2 * (n - 3)) := by
    have hp9 : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hp9 (n - 3)
  have h9split : (9 : ℝ) ^ (n - 3) = 9 * (9 : ℝ) ^ (n - 3 - 1) := by
    nth_rw 1 [show n - 3 = (n - 3 - 1) + 1 by omega]; rw [pow_succ']
  have ht2 : 4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹ ≤ 4 / 9 := by
    have hinv := inv_anti₀ (pow_pos (by norm_num) _) h9pow
    have hne : (9 : ℝ) ^ (n - 3 - 1) ≠ 0 := by positivity
    calc 4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹
        ≤ 4 * (9 : ℝ) ^ (n - 3 - 1) * ((9 : ℝ) ^ (n - 3))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h9m (by norm_num)) hinv
            (by positivity) (by positivity)
      _ = 4 / 9 := by rw [h9split]; field_simp [hne]
  linarith

/-- For fixed $p \ge 2$, $\lim_{n \to \infty} (4 p^{-(n - 2)} + 4 (n - 3) p^{-2(n - 3)}) = 0$. -/
theorem tendsto_prop43_bound_atTop_n {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun n : ℕ ↦
        4 * ((p : ℝ) ^ (n - 2))⁻¹ + 4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹)
      atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := one_lt_natCast_of_two_le hp
  have hinv : Tendsto (fun m : ℕ ↦ ((p : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hsub2 : Tendsto (fun n : ℕ ↦ n - 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2, fun n hn ↦ by omega⟩
  have h1 : Tendsto (fun n : ℕ ↦ 4 * ((p : ℝ) ^ (n - 2))⁻¹) atTop (𝓝 0) := by
    simpa using (hinv.comp hsub2).const_mul 4
  have hlin : Tendsto (fun m : ℕ ↦ (m : ℝ) * (((p : ℝ) ^ 2) ^ m)⁻¹) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_pow₀ hp1 (by decide))
  have hsub3 : Tendsto (fun n : ℕ ↦ n - 3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 3, fun n hn ↦ by omega⟩
  have h2 : Tendsto (fun n : ℕ ↦ 4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹)
      atTop (𝓝 0) := by
    simpa [mul_assoc, ← pow_mul] using (hlin.comp hsub3).const_mul 4
  simpa using h1.add h2

/-- For fixed $n \ge 4$, $\lim_{p \to \infty} (4 p^{-(n - 2)} + 4 (n - 3) p^{-2(n - 3)}) = 0$. -/
theorem tendsto_prop43_bound_atTop_p {n : ℕ} (hn : 4 ≤ n) :
    Tendsto (fun p : ℕ ↦
        4 * ((p : ℝ) ^ (n - 2))⁻¹ + 4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹)
      atTop (𝓝 0) := by
  have hpow1 : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (n - 2)) atTop atTop :=
    (tendsto_pow_atTop (by omega : n - 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hpow2 : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (2 * (n - 3))) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2 * (n - 3) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun p : ℕ ↦ 4 * ((p : ℝ) ^ (n - 2))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hpow1).const_mul (4 : ℝ)
  have h2 : Tendsto (fun p : ℕ ↦ 4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hpow2).const_mul (4 * ((n - 3 : ℕ) : ℝ))
  simpa using h1.add h2

/-- Union bound over $2 \le h \le n - 1$ for $n \ge 4$ in the $p = 2$ quadratic-map estimate:
at most $16 \cdot 2^{-(n - 2)} + 16 (n - 3) \cdot 2^{-2(n - 3)}$. -/
theorem sum_prop44_bound_le {n : ℕ} (hn : 4 ≤ n) :
    ∑ h ∈ Finset.Icc 2 (n - 1),
        16 * ((2 : ℝ) ^ (h * (n - h)) * (2 : ℝ) ^ ((h - 2) * (n - h)) *
          ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹) ≤
      16 * ((2 : ℝ) ^ (n - 2))⁻¹ + 16 * ((n - 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (n - 3)))⁻¹ := by
  have hsplit : Finset.Icc 2 (n - 1) = insert 2 (Finset.Icc 3 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h2 : 16 * ((2 : ℝ) ^ (2 * (n - 2)) * (2 : ℝ) ^ ((2 - 2) * (n - 2)) *
      ((2 : ℝ) ^ (2 * (2 + 1) / 2 * (n - 2)))⁻¹) = 16 * ((2 : ℝ) ^ (n - 2))⁻¹ := by
    have hpow : (2 : ℝ) ^ (2 * (2 + 1) / 2 * (n - 2)) =
        (2 : ℝ) ^ (2 * (n - 2)) * (2 : ℝ) ^ (n - 2) := by
      rw [← pow_add]; congr 1; norm_num; omega
    have hpos1 : (2 : ℝ) ^ (2 * (n - 2)) ≠ 0 := by positivity
    have hpos2 : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
    rw [hpow]
    simp only [Nat.sub_self, zero_mul, pow_zero, mul_one]
    field_simp [hpos1, hpos2]
  have hrest : ∑ h ∈ Finset.Icc 3 (n - 1),
      16 * ((2 : ℝ) ^ (h * (n - h)) * (2 : ℝ) ^ ((h - 2) * (n - h)) *
        ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹) ≤
      16 * ((n - 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (n - 3)))⁻¹ := by
    have hle : ∑ h ∈ Finset.Icc 3 (n - 1),
        16 * ((2 : ℝ) ^ (h * (n - h)) * (2 : ℝ) ^ ((h - 2) * (n - h)) *
          ((2 : ℝ) ^ (h * (h + 1) / 2 * (n - h)))⁻¹) ≤
        ∑ _h ∈ Finset.Icc 3 (n - 1), (16 : ℝ) * ((2 : ℝ) ^ (2 * (n - 3)))⁻¹ := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      rw [Finset.mem_Icc] at hh
      have hexp : h * (n - h) + (h - 2) * (n - h) + 2 * (n - 3) ≤
          h * (h + 1) / 2 * (n - h) := by
        have h1 := prop43_exponent_le hn hh.1 hh.2
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
        rw [show 2 * (h * (h + 1) / 2 * (n - h)) = (2 * (h * (h + 1) / 2)) * (n - h) by ring,
          two_mul_tri_nat]
        have h2 : 2 * ((h - 2) * (n - h) + 2 * (n - 3)) ≤ (2 * h.choose 2) * (n - h) := by
          linarith [Nat.mul_le_mul_left 2 h1]
        rw [two_mul_choose_two_nat] at h2
        zify [show 1 ≤ h by omega, show 2 ≤ h by omega, show h ≤ n by omega,
          show 3 ≤ n by omega] at h2 ⊢
        nlinarith
      exact mul_le_mul_of_nonneg_left (inv_pow_add_le_inv_pow (by decide) hexp) (by norm_num)
    refine hle.trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show n - 1 + 1 - 3 = n - 3 by omega]
    ring
  rw [h2]
  linarith

/-- For all $n \ge 7$, the $p = 2$ quadratic-map bound satisfies
$16 \cdot 2^{-(n - 2)} + 16 (n - 3) \cdot 2^{-2(n - 3)} < 1$. -/
theorem prop44_bound_lt_one {n : ℕ} (hn : 7 ≤ n) :
    16 * ((2 : ℝ) ^ (n - 2))⁻¹ + 16 * ((n - 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (n - 3)))⁻¹ < 1 := by
  have ht1 : 16 * ((2 : ℝ) ^ (n - 2))⁻¹ ≤ 1 / 2 := by
    have h := nat_pow_inv_le_of_le (by norm_num) (le_refl (2 : ℝ)) (by omega : 5 ≤ n - 2)
    norm_num at h
    linarith
  have h4m : ((n - 3 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (n - 3 - 3) := by
    simpa using nat_sub_le_pow_sub (a := 3) (b := 4) (s := 0) (t := 4) (by decide) (by decide)
      (by decide) (by norm_num) (n - 3) (by omega)
  have hpow2 : (2 : ℝ) ^ (2 * (n - 3)) = (4 : ℝ) ^ (n - 3) := by rw [pow_mul]; norm_num
  have h4split : (4 : ℝ) ^ (n - 3) = 64 * (4 : ℝ) ^ (n - 3 - 3) := by
    nth_rw 1 [show n - 3 = (n - 3 - 3) + 3 by omega]; rw [pow_add]; ring_nf
  have ht2 : 16 * ((n - 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (n - 3)))⁻¹ ≤ 1 / 4 := by
    rw [hpow2, h4split]
    have hne : (4 : ℝ) ^ (n - 3 - 3) ≠ 0 := by positivity
    calc 16 * ((n - 3 : ℕ) : ℝ) * (64 * (4 : ℝ) ^ (n - 3 - 3))⁻¹
        ≤ 16 * (4 : ℝ) ^ (n - 3 - 3) * (64 * (4 : ℝ) ^ (n - 3 - 3))⁻¹ := by gcongr
      _ = 1 / 4 := by field_simp [hne]; norm_num
  linarith

/-- As $n \to \infty$, $16 \cdot 2^{-(n - 2)} + 16 (n - 3) \cdot 2^{-2(n - 3)} \to 0$. -/
theorem tendsto_prop44_bound_atTop_n :
    Tendsto (fun n : ℕ ↦
        16 * ((2 : ℝ) ^ (n - 2))⁻¹ + 16 * ((n - 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (n - 3)))⁻¹)
      atTop (𝓝 0) := by
  have h := (tendsto_prop43_bound_atTop_n (p := 2) (by decide)).const_mul (4 : ℝ)
  simpa using h.congr fun n ↦ by ring

end SectionFourBounds

end Papers.arxiv_2502_05821
