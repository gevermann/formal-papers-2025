module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Homogeneous Linear
   Calculus of Order 1 and a $\lambda$-Taylor Formula", arXiv:2506.22976 (v1),
   https://arxiv.org/abs/2506.22976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.EulerQExponential
public import Papers.arxiv_2506_22976.Calculus
public import Papers.arxiv_2506_22976.LambdaBinomial

/-!
# The $\lambda$-Taylor Formula and Connection Formulas

Formalization in Lean under standard Lean axioms of Section 7 of Ronald Orozco López,
*"Homogeneous Linear Calculus of Order 1 and a $\lambda$-Taylor Formula"* (`arXiv:2506.22976v1`):

1. **Boundary evaluations of $(x - a)_\lambda^n$**:
   `lambdaSubPow_self_inv_pow` for $(\lambda^{-i} a - a)_\lambda^i = (\lambda; \lambda)_i$,
   `lambdaSubPow_self_succ` for $(a - a)_\lambda^{m + 1} = 0$,
   `lambdaSubZPow_self_neg` and `lambdaSubZPow_self_sub` for
   $(a - a)_\lambda^{-i} = (\lambda; \lambda)_i^{-1}$, and
   `lambdaSubPow_self_counterexample` refuting positive-exponent $(a - a)_\lambda^i =
   (\lambda; \lambda)_i^{-1}$.
2. **$\lambda$-Taylor formula**:
   recursive $\lambda$-Taylor coefficients `lambdaTaylorCoeff` (including the $i = 0$ term
   $c_0 / (\lambda; \lambda)_n$ in the forward-substitution recurrence), triangular linear system
   `iterate_lambdaIntegral_lambdaTaylor_system`, coefficient recovery
   `lambdaTaylorCoeff_eq_of_expansion`, polynomial expansion theorems `lambdaTaylor_expansion`,
   `lambdaTaylor_expansion_inv`, and `lambdaTaylor_expansion_real`, and the counterexample
   `lambdaTaylor_erratum_counterexample` showing the $i = 0$ term is required.
3. **Connection formulas**:
   reciprocal-power expansion `inv_pow_eq_sum_lambdaSubPow`, Laurent polynomial connection formula
   `sum_inv_pow_eq_sum_lambdaSubPow`, base-change connection formula `lambdaSubPow_connection`
   (together with `lambdaSubPow_connection_counterexample` refuting the extra $(-1)^k$ sign
   factor), $q$-Pochhammer connection formula `qPochhammer_inv_connection`, Rogers--Szegő
   connection formula `rogersSzego_inv_connection`, and Stieltjes--Wigert connection formula
   `stieltjesWigert_inv_connection` (together with `stieltjesWigert_inv_connection_counterexample`
   and `stieltjesWigert_inv_connection_prefactor_counterexample` refuting the unscaled
   $\lambda^2 a^{-1}$ form and the retained $\binom{n}{k}_\lambda$ prefactor).
4. **Non-vacuity witnesses**:
   concrete real benchmark witnesses `lambdaTaylor_witness_real` and
   `lambdaConnection_witness_real`.

## Main declarations

* `Papers.arxiv_2506_22976.lambdaSubPow_self_inv_pow`,
  `Papers.arxiv_2506_22976.lambdaSubPow_self_succ`,
  `Papers.arxiv_2506_22976.lambdaSubZPow_self_neg`,
  `Papers.arxiv_2506_22976.lambdaSubZPow_self_sub`,
  `Papers.arxiv_2506_22976.lambdaSubPow_self_counterexample`.
* `Papers.arxiv_2506_22976.lambdaTaylorCoeff`,
  `Papers.arxiv_2506_22976.lambdaTaylorCoeff_def`,
  `Papers.arxiv_2506_22976.lambdaTaylorCoeff_zero`,
  `Papers.arxiv_2506_22976.lambdaTaylorCoeff_one`,
  `Papers.arxiv_2506_22976.lambdaTaylorCoeff_succ`,
  `Papers.arxiv_2506_22976.iterate_lambdaIntegral_lambdaTaylor_system`,
  `Papers.arxiv_2506_22976.lambdaTaylorCoeff_eq_of_expansion`,
  `Papers.arxiv_2506_22976.lambdaTaylor_expansion`,
  `Papers.arxiv_2506_22976.lambdaTaylor_expansion_inv`,
  `Papers.arxiv_2506_22976.lambdaTaylor_expansion_real`,
  `Papers.arxiv_2506_22976.lambdaTaylor_erratum_counterexample`.
* `Papers.arxiv_2506_22976.inv_pow_eq_sum_lambdaSubPow`,
  `Papers.arxiv_2506_22976.sum_inv_pow_eq_sum_lambdaSubPow`,
  `Papers.arxiv_2506_22976.lambdaSubPow_connection`,
  `Papers.arxiv_2506_22976.lambdaSubPow_connection_counterexample`,
  `Papers.arxiv_2506_22976.qPochhammer_inv_connection`,
  `Papers.arxiv_2506_22976.rogersSzego_inv_connection`,
  `Papers.arxiv_2506_22976.stieltjesWigert_inv_connection`,
  `Papers.arxiv_2506_22976.stieltjesWigert_inv_connection_counterexample`,
  `Papers.arxiv_2506_22976.stieltjesWigert_inv_connection_prefactor_counterexample`.
* `Papers.arxiv_2506_22976.lambdaTaylor_witness_real`,
  `Papers.arxiv_2506_22976.lambdaConnection_witness_real`.

## Source correspondence

* `main.tex` (Section 7):
  - Eq. (25) (line 570): `lambdaSubPow_self_inv_pow`.
  - Eq. (26) (line 571): `lambdaSubZPow_self_neg`, `lambdaSubZPow_self_sub`,
    `lambdaSubPow_self_succ`, `lambdaSubPow_self_counterexample`.
  - Theorem 4 (lines 574–635): `lambdaTaylorCoeff`, `lambdaTaylorCoeff_def`,
    `lambdaTaylorCoeff_zero`,
    `lambdaTaylorCoeff_one`, `lambdaTaylorCoeff_succ`,
    `iterate_lambdaIntegral_lambdaTaylor_system`, `lambdaTaylorCoeff_eq_of_expansion`,
    `lambdaTaylor_expansion`, `lambdaTaylor_expansion_inv`, `lambdaTaylor_expansion_real`,
    `lambdaTaylor_erratum_counterexample`.
  - Theorem 5 (lines 638–643): `inv_pow_eq_sum_lambdaSubPow`.
  - Theorem 6 (`\label{eqn_reci_func}`, lines 645–649): `sum_inv_pow_eq_sum_lambdaSubPow`.
  - Theorem 7 (lines 651–673): `lambdaSubPow_connection`,
    `lambdaSubPow_connection_counterexample`.
  - Eq. (38) (line 676): `qPochhammer_inv_connection`.
  - Eq. (39) (line 679): `rogersSzego_inv_connection`.
  - Eq. (40) (line 683): `stieltjesWigert_inv_connection`,
    `stieltjesWigert_inv_connection_counterexample`,
    `stieltjesWigert_inv_connection_prefactor_counterexample`.

## Formalization Notes

* In Section 7, Eq. (26) (line 571), $(a - a)_\lambda^i = 1 / (\lambda; \lambda)_i$ is stated
  with positive exponent $+i$, whereas for $i \ge 1$ and $a \ne 0$ one has
  $(a - a)_\lambda^i = 0$ (`lambdaSubPow_self_succ`, `lambdaSubPow_self_counterexample`); the
  intended identity (used at line 615 for $k - i \le 0$) holds for negative integer exponents
  $(a - a)_\lambda^{-i} = 1 / (\lambda; \lambda)_i$ (`lambdaSubZPow_self_neg`,
  `lambdaSubZPow_self_sub`).
* In Section 7, Theorem 4 (lines 574–635), the notation $f$ denotes both the polynomial $P(x)$
  and the expanded function $F(x) = P(x^{-1})$ to which $\widehat{\mathrm{I}}_\lambda^k$ is
  applied, lines 581 and 629 misprint $c_0 = f(x)$ for $c_0 = F(a)$, and the forward-substitution
  recurrence for $c_n$ (lines 584 and 632) starts the subtracted sum at $i = 1$ instead of
  $i = 0$, omitting $c_0 / (\lambda; \lambda)_n$ (`lambdaTaylor_erratum_counterexample`).
  Restoring $i = 0$ yields the exact $\lambda$-Taylor expansion (`lambdaTaylor_expansion`,
  `lambdaTaylor_expansion_real`).
* In Section 7, Theorem 7 (line 654), the expansion of $(x - b)_\lambda^n$ includes a spurious
  factor $(-1)^k$ (`lambdaSubPow_connection_counterexample`), arising from omitting $(-1)^k$ in
  the $q$-binomial expansion of $(x - b)_\lambda^n$ at line 660. Removing $(-1)^k$ yields the
  exact connection identity (`lambdaSubPow_connection`).
* In Section 7, Eq. (40) (line 683), the connection formula for the Stieltjes--Wigert
  polynomials retains $\binom{n}{k}_\lambda$ without dividing by $(\lambda; \lambda)_k$ (via
  $\binom{n}{k}_\lambda / (\lambda; \lambda)_n = (\lambda; \lambda)_k^{-1}
  (\lambda; \lambda)_{n - k}^{-1}$, which replaces $\binom{n}{k}_\lambda$ with
  $(\lambda; \lambda)_k^{-1}$) and writes $\lambda^2 a^{-1}$ instead of $\lambda^{2k} a^{-1}$
  in the argument of $\mathrm{S}_{n - k}$ (`stieltjesWigert_inv_connection_counterexample`,
  `stieltjesWigert_inv_connection_prefactor_counterexample`). The repaired identity is proved in
  `stieltjesWigert_inv_connection`.
-/

@[expose] public section

namespace Papers.arxiv_2506_22976

/-! ### Boundary Evaluations of $(x - a)_\lambda^n$ -/

section BoundaryIdentities

/-- Boundary identity $(\lambda^{-i} a - a)_\lambda^i = (\lambda; \lambda)_i$ for
$i \in \mathbb{N}$, $\lambda \ne 0$, and $a \ne 0$. -/
theorem lambdaSubPow_self_inv_pow {K : Type*} [Field K]
    {lam a : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (i : ℕ) :
    lambdaSubPow (lam⁻¹ ^ i * a) a lam i = TauCeti.qPochhammer lam lam i := by
  rw [lambdaSubPow_eq_prod, TauCeti.qPochhammer_def, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_lt : k < i := Finset.mem_range.mp hk
  have hsub : i - (i - 1 - k) = k + 1 := by omega
  congr 1
  have hpow : lam ^ i = lam ^ (k + 1) * lam ^ (i - 1 - k) := by
    rw [← pow_add, show k + 1 + (i - 1 - k) = i by omega]
  rw [inv_pow, hpow]
  field_simp [ha, pow_ne_zero _ hlam]
  rw [pow_succ']

/-- Vanishing at the center for positive integer exponents: $(a - a)_\lambda^{m + 1} = 0$ for
$a \ne 0$ and $m \in \mathbb{N}$. -/
theorem lambdaSubPow_self_succ {K : Type*} [Field K]
    {a : K} (ha : a ≠ 0) (lam : K) (m : ℕ) :
    lambdaSubPow a a lam (m + 1) = 0 := by
  rw [lambdaSubPow_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) ?_
  simp [ha]

/-- Negative-exponent boundary identity $(a - a)_\lambda^{-i} = (\lambda; \lambda)_i^{-1}$ for
$i \in \mathbb{N}$, $\lambda \ne 0$, and $a \ne 0$. -/
theorem lambdaSubZPow_self_neg {K : Type*} [Field K]
    {lam a : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (i : ℕ) :
    lambdaSubZPow a a lam (-(i : ℤ)) = (TauCeti.qPochhammer lam lam i)⁻¹ := by
  rw [lambdaSubZPow_neg, lambdaSubPow_self_inv_pow hlam ha i]

/-- Difference-exponent boundary identity $(a - a)_\lambda^{k - i} =
(\lambda; \lambda)_{i - k}^{-1}$ for $k \le i$, $\lambda \ne 0$, and $a \ne 0$. -/
theorem lambdaSubZPow_self_sub {K : Type*} [Field K]
    {lam a : K} (hlam : lam ≠ 0) (ha : a ≠ 0) {k i : ℕ} (hki : k ≤ i) :
    lambdaSubZPow a a lam ((k : ℤ) - i) = (TauCeti.qPochhammer lam lam (i - k))⁻¹ := by
  have hsub : (k : ℤ) - (i : ℤ) = -(((i - k : ℕ) : ℤ)) := by omega
  rw [hsub, lambdaSubZPow_self_neg hlam ha (i - k)]

/-- Counterexample showing that $(a - a)_\lambda^i = (\lambda; \lambda)_i^{-1}$ fails for
positive exponent $i = 1$ (at $a = 1$, $\lambda = 2$ on `ℝ`, where the left-hand side is $0$
and the right-hand side is $-1$). -/
theorem lambdaSubPow_self_counterexample :
    lambdaSubPow (1 : ℝ) 1 2 1 ≠ (TauCeti.qPochhammer (2 : ℝ) 2 1)⁻¹ := by
  norm_num [lambdaSubPow_one, TauCeti.qPochhammer_one]

end BoundaryIdentities

/-! ### Connection Formulas for Reciprocal Powers and $\lambda$-Binomials -/

section ConnectionFormulas

private lemma qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a q : K} {m n : ℕ}
    (hmn : m ≤ n) (hn : TauCeti.qPochhammer a q n ≠ 0) : TauCeti.qPochhammer a q m ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [TauCeti.qPochhammer_add] at hn
  exact left_ne_zero_of_mul hn

/-- Reciprocal-power expansion in the $\lambda$-binomial basis:
$x^{-n} = a^{-n} \sum_{k = 0}^n (-1)^k \lambda^{\binom{k}{2}} \binom{n}{k}_\lambda
  (x - a)_\lambda^k$
for $\lambda \ne 0$, $a \ne 0$, $x \ne 0$, and $n \in \mathbb{N}$. -/
theorem inv_pow_eq_sum_lambdaSubPow {K : Type*} [Field K]
    {lam a x : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ = (a ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      (-1 : K) ^ k * lam ^ (k.choose 2) * QAnalogue.qBinom lam n k *
        lambdaSubPow x a lam k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        x⁻¹ * lambdaSubPow x a lam k =
          (lam ^ k / a) * (lambdaSubPow x a lam k - lambdaSubPow x a lam (k + 1)) := by
      intro k
      rw [lambdaSubPow_succ]
      have hlamk : lam ^ k ≠ 0 := pow_ne_zero k hlam
      field_simp [ha, hx, hlamk]
      ring
    have hmul : (x ^ (n + 1))⁻¹ =
        (a ^ (n + 1))⁻¹ *
          ((∑ k ∈ Finset.range (n + 1),
              (-1 : K) ^ k * lam ^ ((k + 1).choose 2) * QAnalogue.qBinom lam n k *
                lambdaSubPow x a lam k) +
            ∑ k ∈ Finset.range (n + 1),
              (-1 : K) ^ (k + 1) * lam ^ ((k + 1).choose 2) * QAnalogue.qBinom lam n k *
                lambdaSubPow x a lam (k + 1)) := by
      calc
        (x ^ (n + 1))⁻¹ = x⁻¹ * (x ^ n)⁻¹ := by rw [pow_succ', mul_inv]
        _ = x⁻¹ * ((a ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
              (-1 : K) ^ k * lam ^ (k.choose 2) * QAnalogue.qBinom lam n k *
                lambdaSubPow x a lam k) := by rw [ih]
        _ = (a ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
              (-1 : K) ^ k * lam ^ (k.choose 2) * QAnalogue.qBinom lam n k *
                (x⁻¹ * lambdaSubPow x a lam k) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
        _ = (a ^ (n + 1))⁻¹ * ∑ k ∈ Finset.range (n + 1),
              ((-1 : K) ^ k * lam ^ ((k + 1).choose 2) * QAnalogue.qBinom lam n k *
                  lambdaSubPow x a lam k +
                (-1 : K) ^ (k + 1) * lam ^ ((k + 1).choose 2) * QAnalogue.qBinom lam n k *
                  lambdaSubPow x a lam (k + 1)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hstep k, pow_succ', mul_inv]
              have hch : (k + 1).choose 2 = k.choose 2 + k := by
                rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
              rw [hch, pow_add lam (k.choose 2) k, pow_succ (-1 : K) k]
              ring
        _ = _ := by rw [Finset.sum_add_distrib]
    rw [hmul]
    congr 1
    have hsum1 : (∑ k ∈ Finset.range (n + 1),
          (-1 : K) ^ k * lam ^ ((k + 1).choose 2) * QAnalogue.qBinom lam n k *
            lambdaSubPow x a lam k) =
        lambdaSubPow x a lam 0 +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : K) ^ (k + 1) * lam ^ ((k + 2).choose 2) * QAnalogue.qBinom lam n (k + 1) *
              lambdaSubPow x a lam (k + 1) := by
      rw [Finset.sum_range_succ' _ n, add_comm]
      conv_rhs =>
        rw [Finset.sum_range_succ _ n,
          QAnalogue.qBinom_eq_zero_of_lt lam (Nat.lt_succ_self n), mul_zero, zero_mul, add_zero]
      simp
    have hrhs : (∑ k ∈ Finset.range (n + 2),
          (-1 : K) ^ k * lam ^ (k.choose 2) * QAnalogue.qBinom lam (n + 1) k *
            lambdaSubPow x a lam k) =
        lambdaSubPow x a lam 0 +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : K) ^ (k + 1) * lam ^ ((k + 1).choose 2) *
              (lam ^ (k + 1) * QAnalogue.qBinom lam n (k + 1) + QAnalogue.qBinom lam n k) *
              lambdaSubPow x a lam (k + 1) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [pow_zero, Nat.choose_zero_succ, QAnalogue.qBinom_zero_right, one_mul]
      rw [add_comm _ (lambdaSubPow x a lam 0)]
      simp only [QAnalogue.qBinom_succ_succ]
    rw [hsum1, hrhs, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch, pow_add lam ((k + 1).choose 2) (k + 1)]
    ring

private lemma sum_range_succ_sum_range_succ_eq_sum_Icc {A : Type*} [AddCommMonoid A]
    (m : ℕ) (f : ℕ → ℕ → A) (hf : ∀ i k, i < k → f i k = 0) :
    (∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (i + 1), f i k) =
      ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc k m, f i k := by
  have h1 : (∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (i + 1), f i k) =
      ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), f i k := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hsub : Finset.range (i + 1) ⊆ Finset.range (m + 1) :=
      fun _ hx ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) him)
    refine Finset.sum_subset hsub fun k _ hk ↦ ?_
    exact hf i k (Nat.lt_of_not_ge (fun hki ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hki))))
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : Finset.Icc k m ⊆ Finset.range (m + 1) :=
    fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  refine (Finset.sum_subset hsub fun i hi hni ↦ ?_).symm
  have hik : i < k := by
    by_contra hki
    exact hni (Finset.mem_Icc.mpr ⟨not_lt.mp hki, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)⟩)
  exact hf i k hik

private lemma sum_Icc_eq_sum_range {A : Type*} [AddCommMonoid A]
    {k n : ℕ} (hkn : k ≤ n) (f : ℕ → A) :
    (∑ i ∈ Finset.Icc k n, f i) = ∑ j ∈ Finset.range (n - k + 1), f (j + k) := by
  refine Finset.sum_bij (fun i _ ↦ i - k)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h1 := (Finset.mem_Icc.mp hi₁).1
      have h2 := (Finset.mem_Icc.mp hi₂).1
      omega)
    (fun j hj ↦ ⟨j + k, Finset.mem_Icc.mpr
      ⟨by omega, by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega⟩, by omega⟩)
    (fun i hi ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1])

/-- Polynomial-in-$x^{-1}$ connection formula:
$\sum_{i = 0}^m \frac{c_i}{x^i} =
  \sum_{k = 0}^m \left(\sum_{i = k}^m \frac{c_i}{a^i} \binom{i}{k}_\lambda\right)
    (-1)^k \lambda^{\binom{k}{2}} (x - a)_\lambda^k$
for $\lambda \ne 0$, $a \ne 0$, $x \ne 0$, and $m \in \mathbb{N}$. -/
theorem sum_inv_pow_eq_sum_lambdaSubPow {K : Type*} [Field K]
    {lam a x : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) (m : ℕ) (c : ℕ → K) :
    (∑ i ∈ Finset.range (m + 1), c i / x ^ i) =
      ∑ k ∈ Finset.range (m + 1),
        (∑ i ∈ Finset.Icc k m, (c i / a ^ i) * QAnalogue.qBinom lam i k) *
          (-1 : K) ^ k * lam ^ (k.choose 2) * lambdaSubPow x a lam k := by
  have hswap := sum_range_succ_sum_range_succ_eq_sum_Icc m
    (fun i k ↦ (c i / a ^ i) * (-1 : K) ^ k * lam ^ (k.choose 2) *
      QAnalogue.qBinom lam i k * lambdaSubPow x a lam k)
    (fun i k hik ↦ by rw [QAnalogue.qBinom_eq_zero_of_lt lam hik, mul_zero, zero_mul])
  calc
    (∑ i ∈ Finset.range (m + 1), c i / x ^ i)
      = ∑ i ∈ Finset.range (m + 1), c i * (x ^ i)⁻¹ := by
          refine Finset.sum_congr rfl fun i _ ↦ div_eq_mul_inv (c i) (x ^ i)
    _ = ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (i + 1),
          (c i / a ^ i) * (-1 : K) ^ k * lam ^ (k.choose 2) *
            QAnalogue.qBinom lam i k * lambdaSubPow x a lam k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inv_pow_eq_sum_lambdaSubPow hlam ha hx i, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [div_eq_mul_inv]
          ring
    _ = ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc k m,
          (c i / a ^ i) * (-1 : K) ^ k * lam ^ (k.choose 2) *
            QAnalogue.qBinom lam i k * lambdaSubPow x a lam k := hswap
    _ = ∑ k ∈ Finset.range (m + 1),
          (∑ i ∈ Finset.Icc k m, (c i / a ^ i) * QAnalogue.qBinom lam i k) *
            (-1 : K) ^ k * lam ^ (k.choose 2) * lambdaSubPow x a lam k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

private lemma qPochhammer_zpow_eq_lambdaSubPow {K : Type*} [Field K]
    {lam a : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (b : K) (k n : ℕ) (hkn : k ≤ n) :
    TauCeti.qPochhammer (lam ^ ((1 : ℤ) - n + k) * b / a) lam (n - k) =
      lambdaSubPow a b lam (n - k) := by
  rw [TauCeti.qPochhammer_def, lambdaSubPow_eq_prod, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hr_lt : r < n - k := Finset.mem_range.mp hr
  have hsub : (1 : ℤ) - n + k + ((n - k - 1 - r : ℕ) : ℤ) = -(r : ℤ) := by omega
  congr 1
  calc
    (lam ^ ((1 : ℤ) - n + k) * b / a) * lam ^ (n - k - 1 - r)
      = (lam ^ ((1 : ℤ) - n + k) * lam ^ ((n - k - 1 - r : ℕ) : ℤ)) * (b / a) := by
        rw [zpow_natCast]
        ring
    _ = lam ^ (-(r : ℤ)) * (b / a) := by rw [← zpow_add₀ hlam, hsub]
    _ = b / (lam ^ r * a) := by
        rw [zpow_neg, zpow_natCast]
        field_simp [ha, pow_ne_zero r hlam]

private lemma two_mul_choose_two_int (k : ℕ) :
    (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  have h : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))
  rcases k with _ | m
  · simp
  · have h0 : 2 * (m + 1).choose 2 = (m + 1) * m := by simpa using h
    have h1 : (2 : ℤ) * ((m + 1).choose 2 : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
      exact_mod_cast h0
    push_cast at h1 ⊢
    linear_combination h1

private lemma zpow_connection_exponent {K : Type*} [Field K]
    {lam : K} (hlam : lam ≠ 0) (j k n : ℕ) (hjk : j + k ≤ n) :
    (lam⁻¹) ^ ((j + k).choose 2) * (lam⁻¹) ^ ((j + k) * (n - (j + k))) * lam ^ (k.choose 2) =
      lam ^ (2 * k.choose 2) * (lam ^ ((1 : ℤ) - n)) ^ k *
        lam ^ (j.choose 2) * (lam ^ ((1 : ℤ) - n + k)) ^ j := by
  have hinv_eq : lam⁻¹ = lam ^ (-1 : ℤ) := (zpow_neg_one lam).symm
  rw [hinv_eq]
  simp only [← zpow_natCast, ← zpow_mul]
  rw [← zpow_add₀ hlam, ← zpow_add₀ hlam, ← zpow_add₀ hlam, ← zpow_add₀ hlam, ← zpow_add₀ hlam]
  congr 1
  have hch1 := two_mul_choose_two_int (j + k)
  have hch2 := two_mul_choose_two_int k
  have hch3 := two_mul_choose_two_int j
  have hsub : ((n - (j + k) : ℕ) : ℤ) = (n : ℤ) - ((j : ℤ) + (k : ℤ)) := by omega
  apply Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0)
  calc
    (2 : ℤ) * (-1 * ((j + k).choose 2 : ℤ) +
        -1 * (((j + k) * (n - (j + k)) : ℕ) : ℤ) + (k.choose 2 : ℤ))
      = -(2 * ((j + k).choose 2 : ℤ)) - 2 * (((j + k) * (n - (j + k)) : ℕ) : ℤ) +
          2 * (k.choose 2 : ℤ) := by ring
    _ = -(((j + k : ℕ) : ℤ) * (((j + k : ℕ) : ℤ) - 1)) -
          2 * (((j + k : ℕ) : ℤ) * ((n : ℤ) - ((j : ℤ) + (k : ℤ)))) +
          (k : ℤ) * ((k : ℤ) - 1) := by
          rw [hch1, hch2, Nat.cast_mul, hsub]
    _ = (2 : ℤ) * (((2 * k.choose 2 : ℕ) : ℤ) + (1 - (n : ℤ)) * (k : ℤ) +
          (j.choose 2 : ℤ) + (1 - (n : ℤ) + (k : ℤ)) * (j : ℤ)) := by
          push_cast
          rw [mul_add, mul_add, mul_add, hch2, hch3]
          ring

/-- Base-change connection formula for $\lambda$-binomials:
$(x - b)_\lambda^n =
  \sum_{k = 0}^n \binom{n}{k}_\lambda \lambda^{2 \binom{k}{2}} (\lambda^{1 - n} b / a)^k
    (a - b)_\lambda^{n - k} (x - a)_\lambda^k$
for $\lambda \ne 0$, $a \ne 0$, $x \ne 0$, and $n \in \mathbb{N}$. -/
theorem lambdaSubPow_connection {K : Type*} [Field K]
    {lam a x : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) (b : K) (n : ℕ) :
    lambdaSubPow x b lam n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom lam n k * lam ^ (2 * k.choose 2) *
          (lam ^ ((1 : ℤ) - n) * b / a) ^ k *
          lambdaSubPow a b lam (n - k) * lambdaSubPow x a lam k := by
  have hexp : lambdaSubPow x b lam n =
      ∑ i ∈ Finset.range (n + 1),
        ((-1 : K) ^ i * (lam⁻¹) ^ (i.choose 2) * QAnalogue.qBinom lam⁻¹ n i * b ^ i) / x ^ i := by
    rw [lambdaSubPow_def, QCalculus.qPochhammer_eq_sum_qBinom]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow, mul_div_assoc']
  rw [hexp, sum_inv_pow_eq_sum_lambdaSubPow hlam ha hx n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hIcc : (∑ i ∈ Finset.Icc k n,
        ((-1 : K) ^ i * (lam⁻¹) ^ (i.choose 2) * QAnalogue.qBinom lam⁻¹ n i * b ^ i / a ^ i) *
          QAnalogue.qBinom lam i k) *
        (-1 : K) ^ k * lam ^ (k.choose 2) =
      QAnalogue.qBinom lam n k * lam ^ (2 * k.choose 2) *
        (lam ^ ((1 : ℤ) - n) * b / a) ^ k * lambdaSubPow a b lam (n - k) := by
    rw [sum_Icc_eq_sum_range hkn (fun i ↦
      ((-1 : K) ^ i * (lam⁻¹) ^ (i.choose 2) * QAnalogue.qBinom lam⁻¹ n i * b ^ i / a ^ i) *
        QAnalogue.qBinom lam i k), Finset.sum_mul, Finset.sum_mul]
    have hsum_j : (∑ j ∈ Finset.range (n - k + 1),
          ((-1 : K) ^ (j + k) * (lam⁻¹) ^ ((j + k).choose 2) *
              QAnalogue.qBinom lam⁻¹ n (j + k) * b ^ (j + k) / a ^ (j + k)) *
            QAnalogue.qBinom lam (j + k) k * (-1 : K) ^ k * lam ^ (k.choose 2)) =
        (QAnalogue.qBinom lam n k * lam ^ (2 * k.choose 2) *
            (lam ^ ((1 : ℤ) - n) * b / a) ^ k) *
          ∑ j ∈ Finset.range (n - k + 1),
            (-1 : K) ^ j * lam ^ (j.choose 2) * QAnalogue.qBinom lam (n - k) j *
              (lam ^ ((1 : ℤ) - n + k) * b / a) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjk_le : j + k ≤ n := by omega
      have hkj_le : k ≤ j + k := Nat.le_add_left k j
      rw [QCalculus.qBinom_inv hlam hjk_le]
      have hsign : (-1 : K) ^ (j + k) * (-1 : K) ^ k = (-1 : K) ^ j := by
        rw [pow_add, mul_assoc, ← sq, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow,
          mul_one]
      have hzpow := zpow_connection_exponent hlam j k n hjk_le
      rw [pow_add b j k, pow_add a j k]
      simp only [mul_pow, div_pow]
      calc
        ((-1 : K) ^ (j + k) * (lam⁻¹) ^ ((j + k).choose 2) *
            ((lam⁻¹) ^ ((j + k) * (n - (j + k))) * QAnalogue.qBinom lam n (j + k)) *
            (b ^ j * b ^ k) / (a ^ j * a ^ k)) *
          QAnalogue.qBinom lam (j + k) k * (-1 : K) ^ k * lam ^ (k.choose 2)
          = ((-1 : K) ^ (j + k) * (-1 : K) ^ k) *
              ((lam⁻¹) ^ ((j + k).choose 2) * (lam⁻¹) ^ ((j + k) * (n - (j + k))) *
                lam ^ (k.choose 2)) *
              (QAnalogue.qBinom lam n (j + k) * QAnalogue.qBinom lam (j + k) k) *
              (b ^ k / a ^ k) * (b ^ j / a ^ j) := by ring
        _ = (-1 : K) ^ j *
              (lam ^ (2 * k.choose 2) * (lam ^ ((1 : ℤ) - n)) ^ k *
                lam ^ (j.choose 2) * (lam ^ ((1 : ℤ) - n + k)) ^ j) *
              (QAnalogue.qBinom lam n k * QAnalogue.qBinom lam (n - k) j) *
              (b ^ k / a ^ k) * (b ^ j / a ^ j) := by
              rw [hsign, hzpow, QAnalogue.qBinom_mul_qBinom lam n (j + k) k hkj_le,
                Nat.add_sub_cancel]
        _ = QAnalogue.qBinom lam n k * lam ^ (2 * k.choose 2) *
              ((lam ^ ((1 : ℤ) - n)) ^ k * b ^ k / a ^ k) *
              ((-1 : K) ^ j * lam ^ (j.choose 2) * QAnalogue.qBinom lam (n - k) j *
                ((lam ^ ((1 : ℤ) - n + k)) ^ j * b ^ j / a ^ j)) := by ring
    rw [hsum_j, ← QCalculus.qPochhammer_eq_sum_qBinom,
      qPochhammer_zpow_eq_lambdaSubPow hlam ha b k n hkn]
  rw [hIcc]

/-- Counterexample showing that including an extra $(-1)^k$ factor in the base-change
expansion of $(x - b)_\lambda^n$ fails at $n = 1$, $x = 3$, $a = 1$, $b = 1$, $\lambda = 2$ on
`ℝ`, where $(3 - 1)_2^1 = 2/3$ while the alternating sum evaluates to $-2/3$. -/
theorem lambdaSubPow_connection_counterexample :
    lambdaSubPow (3 : ℝ) 1 2 1 ≠
      ∑ k ∈ Finset.range 2,
        QAnalogue.qBinom (2 : ℝ) 1 k * (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k.choose 2) *
          ((2 : ℝ) ^ ((1 : ℤ) - 1) * 1 / 1) ^ k *
          lambdaSubPow (1 : ℝ) 1 2 (1 - k) * lambdaSubPow (3 : ℝ) 1 2 k := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [lambdaSubPow_zero, lambdaSubPow_one]

/-- Connection formula for $(x^{-1}; \lambda)_n$:
$(x^{-1}; \lambda)_n =
  \sum_{k = 0}^n \binom{n}{k}_\lambda \lambda^{2 \binom{k}{2}} a^{-k}
    (\lambda^k a^{-1}; \lambda)_{n - k} (x - a)_\lambda^k$
for $\lambda \ne 0$, $a \ne 0$, $x \ne 0$, and $n \in \mathbb{N}$. -/
theorem qPochhammer_inv_connection {K : Type*} [Field K]
    {lam a x : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer x⁻¹ lam n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom lam n k * lam ^ (2 * k.choose 2) * (a ^ k)⁻¹ *
          TauCeti.qPochhammer (lam ^ k * a⁻¹) lam (n - k) * lambdaSubPow x a lam k := by
  cases n with
  | zero => simp
  | succ m =>
    have hcon := lambdaSubPow_connection hlam ha hx (lam ^ m) (m + 1)
    have hlhs : lambdaSubPow x (lam ^ m) lam (m + 1) = TauCeti.qPochhammer x⁻¹ lam (m + 1) := by
      rw [lambdaSubPow_eq_prod, TauCeti.qPochhammer_def, ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m + 1 := Finset.mem_range.mp hk
      congr 1
      have hidx : m + 1 - 1 - k = m - k := by omega
      have hpow : lam ^ m = lam ^ k * lam ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hk_lt)]
      rw [hidx, hpow]
      field_simp [hx, pow_ne_zero _ hlam]
    rw [hlhs] at hcon
    rw [hcon]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_a : (lam ^ ((1 : ℤ) - ((m + 1 : ℕ) : ℤ)) * lam ^ m / a) ^ k = (a ^ k)⁻¹ := by
      have h1 : lam ^ ((1 : ℤ) - ((m + 1 : ℕ) : ℤ)) * lam ^ m = 1 := by
        rw [← zpow_natCast lam m, ← zpow_add₀ hlam]
        have hexp : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) + (m : ℤ) = 0 := by omega
        rw [hexp, zpow_zero]
      rw [h1, one_div, inv_pow]
    have hsub_prod : lambdaSubPow a (lam ^ m) lam (m + 1 - k) =
        TauCeti.qPochhammer (lam ^ k * a⁻¹) lam (m + 1 - k) := by
      rw [lambdaSubPow_eq_prod, TauCeti.qPochhammer_def, ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_lt : r < m + 1 - k := Finset.mem_range.mp hr
      have hidx : m + 1 - k - 1 - r = m - k - r := by omega
      have hsub : m - (m - k - r) = k + r := by omega
      rw [hidx]
      congr 1
      have hpow : lam ^ m = lam ^ (m - k - r) * (lam ^ k * lam ^ r) := by
        rw [← pow_add, ← pow_add, show m - k - r + (k + r) = m by omega]
      rw [hpow]
      field_simp [ha, pow_ne_zero _ hlam]
    rw [hpow_a, hsub_prod]

/-- Connection formula for Rogers--Szegő polynomials:
$\mathrm{h}_n(x^{-1} \mid \lambda) =
  \sum_{k = 0}^n \binom{n}{k}_\lambda (-1)^k \lambda^{\binom{k}{2}} a^{-k}
    \mathrm{h}_{n - k}(a^{-1} \mid \lambda) (x - a)_\lambda^k$
for $\lambda \ne 0$, $a \ne 0$, $x \ne 0$, and $n \in \mathbb{N}$. -/
theorem rogersSzego_inv_connection {K : Type*} [Field K]
    {lam a x : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    QCalculus.rogersSzego n lam x⁻¹ 1 =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom lam n k * (-1 : K) ^ k * lam ^ (k.choose 2) * (a ^ k)⁻¹ *
          QCalculus.rogersSzego (n - k) lam a⁻¹ 1 * lambdaSubPow x a lam k := by
  have hlhs : QCalculus.rogersSzego n lam x⁻¹ 1 =
      ∑ i ∈ Finset.range (n + 1), QAnalogue.qBinom lam n i / x ^ i := by
    rw [QCalculus.rogersSzego_one_right]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, div_eq_mul_inv]
  rw [hlhs, sum_inv_pow_eq_sum_lambdaSubPow hlam ha hx n (fun i ↦ QAnalogue.qBinom lam n i)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hinner : (∑ i ∈ Finset.Icc k n,
        (QAnalogue.qBinom lam n i / a ^ i) * QAnalogue.qBinom lam i k) =
      QAnalogue.qBinom lam n k * (a ^ k)⁻¹ * QCalculus.rogersSzego (n - k) lam a⁻¹ 1 := by
    rw [sum_Icc_eq_sum_range hkn (fun i ↦
      (QAnalogue.qBinom lam n i / a ^ i) * QAnalogue.qBinom lam i k),
      QCalculus.rogersSzego_one_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv, mul_right_comm,
      QAnalogue.qBinom_mul_qBinom lam n (j + k) k (Nat.le_add_left k j), Nat.add_sub_cancel,
      pow_add a j k, mul_inv, inv_pow a j]
    ring
  rw [hinner]
  ring

private lemma choose_two_add_sq (k : ℕ) : k.choose 2 + k ^ 2 = k * (3 * k - 1) / 2 := by
  have h1 : (k.choose 2 + k ^ 2) * 2 = k * (3 * k - 1) := by
    have hch : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))
    rcases k with _ | m
    · simp
    · have hch' : (2 : ℤ) * ((m + 1).choose 2 : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
        have h0 : 2 * (m + 1).choose 2 = (m + 1) * m := by simpa using hch
        exact_mod_cast h0
      have hge1 : 1 ≤ 3 * (m + 1) := by omega
      zify [hge1]
      push_cast at hch'
      linear_combination hch'
  exact (Nat.div_eq_of_eq_mul_left two_pos h1.symm).symm

/-- Repaired connection formula for Stieltjes--Wigert polynomials (in the paper's sign convention
$\mathrm{S}_n(x \mid \lambda) = S_n(-x; \lambda)$):
$\mathrm{S}_n(x^{-1} \mid \lambda) =
  \sum_{k = 0}^n
    \frac{(-1)^k \lambda^{k(3k - 1)/2} a^{-k}}{(\lambda; \lambda)_k}
    \mathrm{S}_{n - k}(\lambda^{2k} a^{-1} \mid \lambda) (x - a)_\lambda^k$
for $\lambda \ne 0$, $a \ne 0$, $x \ne 0$, $n \in \mathbb{N}$, and $(\lambda; \lambda)_n \ne 0$. -/
theorem stieltjesWigert_inv_connection {𝕜 : Type*} [NormedField 𝕜]
    {lam a x : 𝕜} (hlam : lam ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) (n : ℕ)
    (hqP : TauCeti.qPochhammer lam lam n ≠ 0) :
    QCalculus.stieltjesWigert n lam (-x⁻¹) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : 𝕜) ^ k * lam ^ (k * (3 * k - 1) / 2) * (a ^ k)⁻¹ /
            TauCeti.qPochhammer lam lam k) *
          QCalculus.stieltjesWigert (n - k) lam (-(lam ^ (2 * k) * a⁻¹)) *
          lambdaSubPow x a lam k := by
  have hlhs : QCalculus.stieltjesWigert n lam (-x⁻¹) =
      (TauCeti.qPochhammer lam lam n)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), (QAnalogue.qBinom lam n i * lam ^ (i ^ 2)) / x ^ i := by
    rw [QCalculus.stieltjesWigert_neg_eq_sum_qBinom hlam n x⁻¹]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, div_eq_mul_inv]
  rw [hlhs,
    sum_inv_pow_eq_sum_lambdaSubPow hlam ha hx n (fun i ↦ QAnalogue.qBinom lam n i * lam ^ (i ^ 2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqk : TauCeti.qPochhammer lam lam k ≠ 0 := qPochhammer_ne_zero_of_le hkn hqP
  have hqnk : TauCeti.qPochhammer lam lam (n - k) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.sub_le n k) hqP
  have hqbn : (TauCeti.qPochhammer lam lam n)⁻¹ * QAnalogue.qBinom lam n k =
      (TauCeti.qPochhammer lam lam k)⁻¹ * (TauCeti.qPochhammer lam lam (n - k))⁻¹ := by
    have hmul := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer lam hkn
    rw [inv_mul_eq_div, ← mul_inv, inv_eq_one_div, div_eq_div_iff hqP (mul_ne_zero hqk hqnk)]
    linear_combination hmul
  have hsum_j : (TauCeti.qPochhammer lam lam n)⁻¹ *
        ((∑ j ∈ Finset.range (n - k + 1),
            (QAnalogue.qBinom lam n (j + k) * lam ^ ((j + k) ^ 2) / a ^ (j + k)) *
              QAnalogue.qBinom lam (j + k) k) *
          (-1 : 𝕜) ^ k * lam ^ (k.choose 2)) =
      ((-1 : 𝕜) ^ k * lam ^ (k * (3 * k - 1) / 2) * (a ^ k)⁻¹ /
          TauCeti.qPochhammer lam lam k) *
        ((TauCeti.qPochhammer lam lam (n - k))⁻¹ *
          ∑ j ∈ Finset.range (n - k + 1),
            QAnalogue.qBinom lam (n - k) j * lam ^ (j ^ 2) * (lam ^ (2 * k) * a⁻¹) ^ j) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv]
    have hqb_prod : QAnalogue.qBinom lam n (j + k) * QAnalogue.qBinom lam (j + k) k =
        QAnalogue.qBinom lam n k * QAnalogue.qBinom lam (n - k) j := by
      rw [QAnalogue.qBinom_mul_qBinom lam n (j + k) k (Nat.le_add_left k j), Nat.add_sub_cancel]
    have hlam_exp : lam ^ ((j + k) ^ 2) * lam ^ (k.choose 2) =
        lam ^ (k * (3 * k - 1) / 2) * (lam ^ (j ^ 2) * (lam ^ (2 * k)) ^ j) := by
      rw [← choose_two_add_sq k, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [pow_add a j k, mul_inv, mul_pow (lam ^ (2 * k)) a⁻¹, inv_pow a j]
    calc
      (TauCeti.qPochhammer lam lam n)⁻¹ *
          (QAnalogue.qBinom lam n (j + k) * lam ^ ((j + k) ^ 2) * ((a ^ j)⁻¹ * (a ^ k)⁻¹) *
            QAnalogue.qBinom lam (j + k) k * (-1 : 𝕜) ^ k * lam ^ (k.choose 2))
        = ((TauCeti.qPochhammer lam lam n)⁻¹ *
              (QAnalogue.qBinom lam n (j + k) * QAnalogue.qBinom lam (j + k) k)) *
            (lam ^ ((j + k) ^ 2) * lam ^ (k.choose 2)) *
            ((a ^ j)⁻¹ * (a ^ k)⁻¹) * (-1 : 𝕜) ^ k := by ring
      _ = ((TauCeti.qPochhammer lam lam n)⁻¹ * QAnalogue.qBinom lam n k) *
            QAnalogue.qBinom lam (n - k) j *
            (lam ^ ((j + k) ^ 2) * lam ^ (k.choose 2)) *
            ((a ^ j)⁻¹ * (a ^ k)⁻¹) * (-1 : 𝕜) ^ k := by rw [hqb_prod]; ring
      _ = ((TauCeti.qPochhammer lam lam k)⁻¹ * (TauCeti.qPochhammer lam lam (n - k))⁻¹) *
            QAnalogue.qBinom lam (n - k) j *
            (lam ^ (k * (3 * k - 1) / 2) * (lam ^ (j ^ 2) * (lam ^ (2 * k)) ^ j)) *
            ((a ^ j)⁻¹ * (a ^ k)⁻¹) * (-1 : 𝕜) ^ k := by rw [hqbn, hlam_exp]
      _ = ((-1 : 𝕜) ^ k * lam ^ (k * (3 * k - 1) / 2) * (a ^ k)⁻¹ /
              TauCeti.qPochhammer lam lam k) *
            ((TauCeti.qPochhammer lam lam (n - k))⁻¹ *
              (QAnalogue.qBinom lam (n - k) j * lam ^ (j ^ 2) *
                ((lam ^ (2 * k)) ^ j * (a ^ j)⁻¹))) := by
              rw [div_eq_mul_inv]
              ring
  rw [← mul_assoc _ _ (lambdaSubPow x a lam k), sum_Icc_eq_sum_range hkn (fun i ↦
      (QAnalogue.qBinom lam n i * lam ^ (i ^ 2) / a ^ i) * QAnalogue.qBinom lam i k), hsum_j,
    ← QCalculus.stieltjesWigert_neg_eq_sum_qBinom hlam (n - k) (lam ^ (2 * k) * a⁻¹)]

/-- Counterexample showing that retaining $\binom{n}{k}_\lambda$ instead of
$(\lambda; \lambda)_k^{-1}$ and evaluating $\mathrm{S}_{n - k}$ at $\lambda^2 a^{-1}$ instead of
$\lambda^{2k} a^{-1}$ in the Stieltjes--Wigert connection formula fails at $n = 1$, $a = 1$,
$\lambda = 2$, $x = 3$ on `ℝ`, where the left-hand side is $-5/3$ while the right-hand side
evaluates to $-31/3$. -/
theorem stieltjesWigert_inv_connection_counterexample :
    QCalculus.stieltjesWigert 1 (2 : ℝ) (-(3 : ℝ)⁻¹) ≠
      ∑ k ∈ Finset.range 2,
        QAnalogue.qBinom (2 : ℝ) 1 k * (-1 : ℝ) ^ k * (2 : ℝ) ^ (k * (3 * k - 1) / 2) *
          ((1 : ℝ) ^ k)⁻¹ *
          QCalculus.stieltjesWigert (1 - k) (2 : ℝ) (-((2 : ℝ) ^ 2 * (1 : ℝ)⁻¹)) *
          lambdaSubPow (3 : ℝ) 1 2 k := by
  have hqP1 : TauCeti.qPochhammer (2 : ℝ) 2 1 = -1 := by norm_num [TauCeti.qPochhammer_one]
  have h1 : QCalculus.stieltjesWigert 1 (2 : ℝ) (-(3 : ℝ)⁻¹) = -5 / 3 := by
    rw [QCalculus.stieltjesWigert_neg_eq_sum_qBinom (by norm_num) 1 (3 : ℝ)⁻¹,
      Finset.sum_range_succ, Finset.sum_range_one, hqP1]
    norm_num
  have h2 : QCalculus.stieltjesWigert 1 (2 : ℝ) (-((2 : ℝ) ^ 2 * (1 : ℝ)⁻¹)) = -9 := by
    rw [QCalculus.stieltjesWigert_neg_eq_sum_qBinom (by norm_num) 1 ((2 : ℝ) ^ 2 * (1 : ℝ)⁻¹),
      Finset.sum_range_succ, Finset.sum_range_one, hqP1]
    norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one, h1]
  simp only [Nat.sub_zero, Nat.sub_self, QCalculus.stieltjesWigert_zero, h2,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, lambdaSubPow_zero, lambdaSubPow_one]
  norm_num

/-- Counterexample showing that retaining $\binom{n}{k}_\lambda$ in place of
$(\lambda; \lambda)_k^{-1}$ in the Stieltjes--Wigert connection formula fails even when
$\lambda^2 a^{-1}$ is replaced by $\lambda^{2k} a^{-1}$ (at $n = 2$, $a = 1$, $\lambda = 2$,
$x = 3$ on `ℝ`, where the left-hand side is $43/27$ while the sum with $\binom{2}{k}_2$
evaluates to $553/9$). -/
theorem stieltjesWigert_inv_connection_prefactor_counterexample :
    QCalculus.stieltjesWigert 2 (2 : ℝ) (-(3 : ℝ)⁻¹) ≠
      ∑ k ∈ Finset.range 3,
        QAnalogue.qBinom (2 : ℝ) 2 k * (-1 : ℝ) ^ k * (2 : ℝ) ^ (k * (3 * k - 1) / 2) *
          ((1 : ℝ) ^ k)⁻¹ *
          QCalculus.stieltjesWigert (2 - k) (2 : ℝ) (-((2 : ℝ) ^ (2 * k) * (1 : ℝ)⁻¹)) *
          lambdaSubPow (3 : ℝ) 1 2 k := by
  have hqP1 : TauCeti.qPochhammer (2 : ℝ) 2 1 = -1 := by norm_num [TauCeti.qPochhammer_one]
  have hqP2 : TauCeti.qPochhammer (2 : ℝ) 2 2 = 3 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
    norm_num
  have h0 : QCalculus.stieltjesWigert 2 (2 : ℝ) (-(3 : ℝ)⁻¹) = 43 / 27 := by
    rw [QCalculus.stieltjesWigert_neg_eq_sum_qBinom (by norm_num) 2 (3 : ℝ)⁻¹,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hqP2]
    norm_num [QAnalogue.qBinom_succ_succ]
  have h1 : QCalculus.stieltjesWigert 2 (2 : ℝ) (-((2 : ℝ) ^ (2 * 0) * (1 : ℝ)⁻¹)) = 23 / 3 := by
    rw [QCalculus.stieltjesWigert_neg_eq_sum_qBinom (by norm_num) 2
      ((2 : ℝ) ^ (2 * 0) * (1 : ℝ)⁻¹),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hqP2]
    norm_num [QAnalogue.qBinom_succ_succ]
  have h2 : QCalculus.stieltjesWigert 1 (2 : ℝ) (-((2 : ℝ) ^ (2 * 1) * (1 : ℝ)⁻¹)) = -9 := by
    rw [QCalculus.stieltjesWigert_neg_eq_sum_qBinom (by norm_num) 1
      ((2 : ℝ) ^ (2 * 1) * (1 : ℝ)⁻¹),
      Finset.sum_range_succ, Finset.sum_range_one, hqP1]
    norm_num
  have h32 : lambdaSubPow (3 : ℝ) 1 2 2 = 5 / 9 := by
    rw [lambdaSubPow_succ, lambdaSubPow_one]
    norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0]
  simp only [Nat.sub_zero, show 2 - 1 = 1 from rfl, Nat.sub_self, h1, h2,
    QCalculus.stieltjesWigert_zero, QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self,
    lambdaSubPow_zero, lambdaSubPow_one, h32]
  norm_num [QAnalogue.qBinom_succ_succ]

end ConnectionFormulas

/-! ### The $\lambda$-Taylor Formula -/

section LambdaTaylorFormula

/-- Recursive $\lambda$-Taylor coefficients $c_m$ of a function $f$ around center $a$ with
dilation parameter $\lambda$:
$c_0 = f(a)$ and
$c_{m + 1} = \frac{\lambda^{\binom{m + 2}{2}} (\widehat{\mathrm{I}}_\lambda^{m + 1} f)(a)}
  {a^{m + 1} (\lambda; \lambda)_{m + 1}} -
  \sum_{i = 0}^m \frac{c_i}{(\lambda; \lambda)_{m + 1 - i}}$. -/
def lambdaTaylorCoeff {K : Type*} [Field K] (lam a : K) (f : K → K) : ℕ → K
  | 0 => f a
  | m + 1 =>
    (lam ^ ((m + 2).choose 2) * (lambdaIntegral lam)^[m + 1] f a) /
        (a ^ (m + 1) * TauCeti.qPochhammer lam lam (m + 1)) -
      ∑ i : Fin (m + 1),
        lambdaTaylorCoeff lam a f i / TauCeti.qPochhammer lam lam (m + 1 - i)

/-- Defining equation for `lambdaTaylorCoeff`. -/
theorem lambdaTaylorCoeff_def {K : Type*} [Field K] (lam a : K) (f : K → K) (m : ℕ) :
    lambdaTaylorCoeff lam a f m =
      match m with
      | 0 => f a
      | r + 1 =>
        (lam ^ ((r + 2).choose 2) * (lambdaIntegral lam)^[r + 1] f a) /
            (a ^ (r + 1) * TauCeti.qPochhammer lam lam (r + 1)) -
          ∑ i : Fin (r + 1),
            lambdaTaylorCoeff lam a f i / TauCeti.qPochhammer lam lam (r + 1 - i) := by
  cases m with
  | zero => rw [lambdaTaylorCoeff]
  | succ r => rw [lambdaTaylorCoeff]

/-- Zeroth $\lambda$-Taylor coefficient $c_0 = f(a)$. -/
@[simp, grind =]
theorem lambdaTaylorCoeff_zero {K : Type*} [Field K] (lam a : K) (f : K → K) :
    lambdaTaylorCoeff lam a f 0 = f a := by
  rw [lambdaTaylorCoeff]

/-- Forward-substitution recurrence for `lambdaTaylorCoeff` at $m + 1$ in terms of
`Finset.range (m + 1)`. -/
theorem lambdaTaylorCoeff_succ {K : Type*} [Field K] (lam a : K) (f : K → K) (m : ℕ) :
    lambdaTaylorCoeff lam a f (m + 1) =
      (lam ^ ((m + 2).choose 2) * (lambdaIntegral lam)^[m + 1] f a) /
          (a ^ (m + 1) * TauCeti.qPochhammer lam lam (m + 1)) -
        ∑ i ∈ Finset.range (m + 1),
          lambdaTaylorCoeff lam a f i / TauCeti.qPochhammer lam lam (m + 1 - i) := by
  rw [lambdaTaylorCoeff]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ lambdaTaylorCoeff lam a f i / TauCeti.qPochhammer lam lam (m + 1 - i)) (m + 1)

/-- First $\lambda$-Taylor coefficient
$c_1 = \frac{\lambda (\widehat{\mathrm{I}}_\lambda f)(a) - a f(a)}{a (1 - \lambda)}$
for $a \ne 0$ and $\lambda \ne 1$. -/
theorem lambdaTaylorCoeff_one {K : Type*} [Field K] {lam a : K}
    (hlam : lam ≠ 1) (ha : a ≠ 0) (f : K → K) :
    lambdaTaylorCoeff lam a f 1 =
      (lam * lambdaIntegral lam f a - a * f a) / (a * (1 - lam)) := by
  rw [lambdaTaylorCoeff_succ, Finset.sum_range_one]
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hc2 : Nat.choose 2 2 = 1 := rfl
  simp only [Nat.zero_add, Nat.sub_zero, pow_one, Function.iterate_one, TauCeti.qPochhammer_one,
    lambdaTaylorCoeff_zero, hc2]
  field_simp [ha, h1lam]

private lemma iterate_lambdaIntegral_add {K : Type*} [Field K] (lam : K) (m : ℕ)
    (f g : K → K) (x : K) :
    (lambdaIntegral lam)^[m] (fun t ↦ f t + g t) x =
      (lambdaIntegral lam)^[m] f x + (lambdaIntegral lam)^[m] g x := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hfun : lambdaIntegral lam (fun t ↦ f t + g t) =
        fun t ↦ lambdaIntegral lam f t + lambdaIntegral lam g t := by
      ext t
      simp only [lambdaIntegral_apply]
      ring
    rw [hfun, ih]

private lemma iterate_lambdaIntegral_const_mul {K : Type*} [Field K] (lam c : K) (m : ℕ)
    (f : K → K) (x : K) :
    (lambdaIntegral lam)^[m] (fun t ↦ c * f t) x =
      c * (lambdaIntegral lam)^[m] f x := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hfun : lambdaIntegral lam (fun t ↦ c * f t) =
        fun t ↦ c * lambdaIntegral lam f t := by
      ext t
      simp only [lambdaIntegral_apply]
      ring
    rw [hfun, ih]

private lemma iterate_lambdaIntegral_sum {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (lam : K) (m : ℕ) (f : ι → K → K) (x : K) :
    (lambdaIntegral lam)^[m] (fun t ↦ ∑ k ∈ s, f k t) x =
      ∑ k ∈ s, (lambdaIntegral lam)^[m] (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      have hzero : lambdaIntegral lam (fun _ : K ↦ (0 : K)) = fun _ ↦ 0 := by
        ext t
        simp
      rw [hzero, ih]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [iterate_lambdaIntegral_add, ih]

private lemma qPochhammer_eq_mul_prod_sub {K : Type*} [Field K]
    (lam : K) {k m : ℕ} (hkm : k ≤ m) :
    TauCeti.qPochhammer lam lam m =
      TauCeti.qPochhammer lam lam (m - k) * ∏ j ∈ Finset.range k, (1 - lam ^ (m - j)) := by
  have hadd : TauCeti.qPochhammer lam lam m =
      TauCeti.qPochhammer lam lam (m - k) *
        TauCeti.qPochhammer (lam * lam ^ (m - k)) lam k := by
    nth_rw 1 [← Nat.sub_add_cancel hkm]
    exact TauCeti.qPochhammer_add lam lam (m - k) k
  rw [hadd]
  congr 1
  rw [TauCeti.qPochhammer_def, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hexp : m - k + 1 + (k - 1 - j) = m - j := by omega
  congr 1
  rw [← pow_succ', ← pow_add, hexp]

private lemma iterate_lambdaIntegral_lambdaSubPow_at_center {K : Type*} [Field K]
    {lam a : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (m k : ℕ) :
    (lambdaIntegral lam)^[m] (fun t ↦ lambdaSubPow t a lam k) a =
      if k ≤ m then
        (a ^ m / lam ^ ((m + 1).choose 2)) * ∏ j ∈ Finset.range k, (1 - lam ^ (m - j))
      else 0 := by
  rw [iterate_lambdaIntegral, lambdaSubPow_eq_prod]
  split_ifs with hkm
  · congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hjm : j ≤ m := by omega
    congr 1
    have hpow : lam ^ m = lam ^ (m - j) * lam ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjm]
    rw [hpow]
    field_simp [ha, pow_ne_zero _ hlam]
  · have hmk : m < k := not_le.mp hkm
    have hzero : (∏ j ∈ Finset.range k, (1 - a / (lam ^ j * (a / lam ^ m)))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hmk) ?_
      have hlamm : lam ^ m ≠ 0 := pow_ne_zero m hlam
      rw [mul_div_cancel₀ a hlamm, div_self ha, sub_self]
    rw [hzero, mul_zero]

/-- Triangular linear system satisfied by the iterated $\lambda$-integrals at $x = a$ of any
$\lambda$-Taylor polynomial $f(x) = \sum_{k = 0}^n d_k (x - a)_\lambda^k$:
$(\widehat{\mathrm{I}}_\lambda^m f)(a) =
  \frac{a^m (\lambda; \lambda)_m}{\lambda^{\binom{m + 1}{2}}}
    \sum_{k = 0}^m \frac{d_k}{(\lambda; \lambda)_{m - k}}$
for all $m \le n$, $\lambda \ne 0$, $a \ne 0$, and $(\lambda; \lambda)_m \ne 0$. -/
theorem iterate_lambdaIntegral_lambdaTaylor_system {K : Type*} [Field K]
    {lam a : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (f : K → K) (d : ℕ → K) (n : ℕ)
    (hf : ∀ x ≠ 0, f x = ∑ k ∈ Finset.range (n + 1), d k * lambdaSubPow x a lam k)
    {m : ℕ} (hmn : m ≤ n) (hqP : TauCeti.qPochhammer lam lam m ≠ 0) :
    (lambdaIntegral lam)^[m] f a =
      (a ^ m * TauCeti.qPochhammer lam lam m / lam ^ ((m + 1).choose 2)) *
        ∑ k ∈ Finset.range (m + 1), d k / TauCeti.qPochhammer lam lam (m - k) := by
  have ha_pow : a / lam ^ m ≠ 0 := div_ne_zero ha (pow_ne_zero m hlam)
  have heq : (lambdaIntegral lam)^[m] f a =
      (lambdaIntegral lam)^[m]
        (fun x ↦ ∑ k ∈ Finset.range (n + 1), d k * lambdaSubPow x a lam k) a := by
    rw [iterate_lambdaIntegral, iterate_lambdaIntegral, hf (a / lam ^ m) ha_pow]
  rw [heq, iterate_lambdaIntegral_sum]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) :=
    fun _ hx ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.succ_le_succ hmn))
  have hterm : (∑ k ∈ Finset.range (n + 1),
        (lambdaIntegral lam)^[m] (fun t ↦ d k * lambdaSubPow t a lam k) a) =
      ∑ k ∈ Finset.range (m + 1),
        (lambdaIntegral lam)^[m] (fun t ↦ d k * lambdaSubPow t a lam k) a := by
    refine (Finset.sum_subset hsub fun k _ hk ↦ ?_).symm
    have hmk : ¬ (k ≤ m) := fun hkm ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
    rw [iterate_lambdaIntegral_const_mul,
      iterate_lambdaIntegral_lambdaSubPow_at_center hlam ha m k]
    split_ifs
    rw [mul_zero]
  rw [hterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqmk : TauCeti.qPochhammer lam lam (m - k) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.sub_le m k) hqP
  rw [iterate_lambdaIntegral_const_mul,
    iterate_lambdaIntegral_lambdaSubPow_at_center hlam ha m k]
  split_ifs
  rw [qPochhammer_eq_mul_prod_sub lam hkm]
  field_simp [hqmk]

/-- Uniqueness and coefficient-recovery theorem: if
$f(x) = \sum_{k = 0}^n d_k (x - a)_\lambda^k$ for all $x \ne 0$, with $\lambda \ne 0$,
$a \ne 0$, and $(\lambda; \lambda)_n \ne 0$, then `lambdaTaylorCoeff lam a f m = d m` for all
$m \le n$. -/
theorem lambdaTaylorCoeff_eq_of_expansion {K : Type*} [Field K]
    {lam a : K} (hlam : lam ≠ 0) (ha : a ≠ 0) (f : K → K) (d : ℕ → K) (n : ℕ)
    (hqP : TauCeti.qPochhammer lam lam n ≠ 0)
    (hf : ∀ x ≠ 0, f x = ∑ k ∈ Finset.range (n + 1), d k * lambdaSubPow x a lam k)
    {m : ℕ} (hmn : m ≤ n) :
    lambdaTaylorCoeff lam a f m = d m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      rw [lambdaTaylorCoeff_zero, hf a ha, Finset.sum_range_succ']
      have hzero : (∑ k ∈ Finset.range n, d (k + 1) * lambdaSubPow a a lam (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [lambdaSubPow_self_succ ha lam k, mul_zero]
      rw [hzero, zero_add, lambdaSubPow_zero, mul_one]
    | succ r =>
      have hqr1 : TauCeti.qPochhammer lam lam (r + 1) ≠ 0 :=
        qPochhammer_ne_zero_of_le hmn hqP
      have hsys := iterate_lambdaIntegral_lambdaTaylor_system hlam ha f d n hf hmn hqr1
      have hden : a ^ (r + 1) * TauCeti.qPochhammer lam lam (r + 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero (r + 1) ha) hqr1
      have hlam_pow : lam ^ ((r + 2).choose 2) ≠ 0 := pow_ne_zero _ hlam
      have hlead : (lam ^ ((r + 2).choose 2) * (lambdaIntegral lam)^[r + 1] f a) /
            (a ^ (r + 1) * TauCeti.qPochhammer lam lam (r + 1)) =
          ∑ k ∈ Finset.range (r + 2), d k / TauCeti.qPochhammer lam lam (r + 1 - k) := by
        rw [hsys]
        field_simp [hlam_pow, hden]
      have htail : (∑ i ∈ Finset.range (r + 1),
            lambdaTaylorCoeff lam a f i / TauCeti.qPochhammer lam lam (r + 1 - i)) =
          ∑ i ∈ Finset.range (r + 1), d i / TauCeti.qPochhammer lam lam (r + 1 - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir : i < r + 1 := Finset.mem_range.mp hi
        rw [ih i hir (le_of_lt (lt_of_lt_of_le hir hmn))]
      rw [lambdaTaylorCoeff_succ, hlead, htail, Finset.sum_range_succ _ (r + 1)]
      simp only [Nat.sub_self, TauCeti.qPochhammer_zero, div_one, add_sub_cancel_left]

/-- $\lambda$-Taylor theorem for polynomials in $x^{-1}$ over a field `K`: if $P \in K[X]$ has
degree at most $n$, $\lambda \ne 0$, $a \ne 0$, $(\lambda; \lambda)_n \ne 0$, and $f : K \to K$
satisfies $f(x) = P(x^{-1})$ for all $x \ne 0$, then
$f(x) = \sum_{k = 0}^n c_k (x - a)_\lambda^k$ for all $x \ne 0$, where
$c_k = \mathrm{lambdaTaylorCoeff}(\lambda, a, f, k)$. -/
theorem lambdaTaylor_expansion {K : Type*} [Field K]
    (P : Polynomial K) (n : ℕ) (hdeg : P.degree ≤ (n : WithBot ℕ))
    {lam a : K} (hlam : lam ≠ 0) (ha : a ≠ 0)
    (hqP : TauCeti.qPochhammer lam lam n ≠ 0)
    {f : K → K} (hf : ∀ x ≠ 0, f x = P.eval x⁻¹)
    {x : K} (hx : x ≠ 0) :
    f x = ∑ k ∈ Finset.range (n + 1),
      lambdaTaylorCoeff lam a f k * lambdaSubPow x a lam k := by
  let d : ℕ → K := fun k ↦
    (∑ i ∈ Finset.Icc k n, (P.coeff i / a ^ i) * QAnalogue.qBinom lam i k) *
      (-1 : K) ^ k * lam ^ (k.choose 2)
  have hexp : ∀ y ≠ 0, f y = ∑ k ∈ Finset.range (n + 1), d k * lambdaSubPow y a lam k := by
    intro y hy
    have hP : P = ∑ i ∈ Finset.range (n + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
      have hsub : P.support ⊆ Finset.range (n + 1) := by
        intro i hi
        rw [Finset.mem_range]
        by_contra hni
        have hlt : P.degree < (i : WithBot ℕ) :=
          lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_le (not_lt.mp hni)))
        exact Polynomial.mem_support_iff.mp hi (Polynomial.coeff_eq_zero_of_degree_lt hlt)
      conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
      exact Finset.sum_subset hsub fun i _ hi ↦ by
        rw [Polynomial.notMem_support_iff.mp hi, map_zero, zero_mul]
    have heval : P.eval y⁻¹ = ∑ i ∈ Finset.range (n + 1), P.coeff i / y ^ i := by
      calc
        P.eval y⁻¹ = Polynomial.evalRingHom y⁻¹ P := rfl
        _ = Polynomial.evalRingHom y⁻¹
              (∑ i ∈ Finset.range (n + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i) := by
            rw [← hP]
        _ = ∑ i ∈ Finset.range (n + 1), P.coeff i / y ^ i := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
              Polynomial.eval_X, inv_pow, div_eq_mul_inv]
    rw [hf y hy, heval]
    exact sum_inv_pow_eq_sum_lambdaSubPow hlam ha hy n (fun i ↦ P.coeff i)
  rw [hexp x hx]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [lambdaTaylorCoeff_eq_of_expansion hlam ha f d n hqP hexp hkn]

/-- Direct $\lambda$-Taylor expansion for $x \mapsto P(x^{-1})$ over a field `K`. -/
theorem lambdaTaylor_expansion_inv {K : Type*} [Field K]
    (P : Polynomial K) (n : ℕ) (hdeg : P.degree ≤ (n : WithBot ℕ))
    {lam a : K} (hlam : lam ≠ 0) (ha : a ≠ 0)
    (hqP : TauCeti.qPochhammer lam lam n ≠ 0)
    {x : K} (hx : x ≠ 0) :
    P.eval x⁻¹ = ∑ k ∈ Finset.range (n + 1),
      lambdaTaylorCoeff lam a (fun t ↦ P.eval t⁻¹) k * lambdaSubPow x a lam k :=
  lambdaTaylor_expansion P n hdeg hlam ha hqP (fun _ _ ↦ rfl) hx

private lemma qPochhammer_self_ne_zero_real {lam : ℝ}
    (hlam1 : lam ≠ 1) (hlam_neg1 : lam ≠ -1) (n : ℕ) :
    TauCeti.qPochhammer lam lam n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  rw [← pow_succ'] at hk
  have habs : |lam| ^ (k + 1) = 1 := by
    calc
      |lam| ^ (k + 1) = |lam ^ (k + 1)| := (abs_pow lam (k + 1)).symm
      _ = |(1 : ℝ)| := by rw [hk]
      _ = 1 := abs_one
  have h1 : |lam| = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (abs_nonneg lam) hlt (Nat.succ_ne_zero k)).ne habs
    · exact (one_lt_pow₀ hgt (Nat.succ_ne_zero k)).ne' habs
  rcases abs_eq zero_le_one |>.mp h1 with rfl | rfl
  · exact hlam1 rfl
  · exact hlam_neg1 rfl

/-- Real $\lambda$-Taylor theorem: for $P \in \mathbb{R}[X]$ of degree at most $n$,
$\lambda \in \mathbb{R} \setminus \{0, 1, -1\}$, $a \in \mathbb{R} \setminus \{0\}$, and
$f(x) = P(x^{-1})$ on $\mathbb{R} \setminus \{0\}$,
$f(x) = \sum_{k = 0}^n c_k (x - a)_\lambda^k$ for all $x \ne 0$. -/
theorem lambdaTaylor_expansion_real
    (P : Polynomial ℝ) (n : ℕ) (hdeg : P.degree ≤ (n : WithBot ℕ))
    {lam a : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (hlam_neg1 : lam ≠ -1) (ha : a ≠ 0)
    {f : ℝ → ℝ} (hf : ∀ x ≠ 0, f x = P.eval x⁻¹)
    {x : ℝ} (hx : x ≠ 0) :
    f x = ∑ k ∈ Finset.range (n + 1),
      lambdaTaylorCoeff lam a f k * lambdaSubPow x a lam k :=
  lambdaTaylor_expansion P n hdeg hlam0 ha
    (qPochhammer_self_ne_zero_real hlam1 hlam_neg1 n) hf hx

/-- Counterexample showing that omitting the $i = 0$ term $c_0 / (\lambda; \lambda)_n$ from the
forward-substitution recurrence for $c_n$ makes the $\lambda$-Taylor formula fail (at $n = 2$,
$f(x) = 1$, $a = 1$, $\lambda = 2$, $x = 3$ on `ℝ`, where the omitted-term coefficient gives
$32/27 \ne 1$). -/
theorem lambdaTaylor_erratum_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 1
    let c0 : ℝ := f 1
    let c1 : ℝ := (2 * lambdaIntegral (2 : ℝ) f 1 - 1 * f 1) / (1 * (1 - 2))
    let c2Bad : ℝ :=
      ((2 : ℝ) ^ (Nat.choose 3 2) * (lambdaIntegral (2 : ℝ))^[2] f 1) /
          ((1 : ℝ) ^ 2 * TauCeti.qPochhammer (2 : ℝ) 2 2) -
        (c1 / TauCeti.qPochhammer (2 : ℝ) 2 1)
    f 3 ≠
      c0 * lambdaSubPow (3 : ℝ) 1 2 0 +
        c1 * lambdaSubPow (3 : ℝ) 1 2 1 +
        c2Bad * lambdaSubPow (3 : ℝ) 1 2 2 := by
  have hi1 : lambdaIntegral (2 : ℝ) (fun _ ↦ 1) 1 = 1 / 2 := by
    rw [lambdaIntegral_apply]
    norm_num
  have hi2 : (lambdaIntegral (2 : ℝ))^[2] (fun _ ↦ 1) 1 = 1 / 8 := by
    rw [iterate_lambdaIntegral]
    norm_num [Nat.choose_self]
  have hqP1 : TauCeti.qPochhammer (2 : ℝ) 2 1 = -1 := by norm_num [TauCeti.qPochhammer_one]
  have hqP2 : TauCeti.qPochhammer (2 : ℝ) 2 2 = 3 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
    norm_num
  have h32 : lambdaSubPow (3 : ℝ) 1 2 2 = 5 / 9 := by
    rw [lambdaSubPow_succ, lambdaSubPow_one]
    norm_num
  dsimp only
  rw [hi1, hi2, hqP1, hqP2, lambdaSubPow_zero, lambdaSubPow_one, h32]
  norm_num [Nat.choose_succ_succ]

end LambdaTaylorFormula

/-! ### Non-Vacuity and Concrete Benchmark Witnesses -/

section Witnesses

/-- Concrete real benchmark witness for `lambdaTaylor_expansion_real` and `lambdaTaylorCoeff` on
$f(x) = 2 + 3 x^{-1} + 5 x^{-2}$ with $\lambda = 2$, $a = 1$, and $x = 3$. -/
theorem lambdaTaylor_witness_real :
    let P : Polynomial ℝ :=
      Polynomial.C 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 5 * Polynomial.X ^ 2
    let f : ℝ → ℝ := fun t ↦ P.eval t⁻¹
    lambdaTaylorCoeff (2 : ℝ) 1 f 0 = 10 ∧
      lambdaTaylorCoeff (2 : ℝ) 1 f 1 = -18 ∧
      lambdaTaylorCoeff (2 : ℝ) 1 f 2 = 10 ∧
      f 3 = ∑ k ∈ Finset.range 3,
        lambdaTaylorCoeff (2 : ℝ) 1 f k * lambdaSubPow (3 : ℝ) 1 2 k := by
  let P : Polynomial ℝ :=
    Polynomial.C 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 5 * Polynomial.X ^ 2
  let f : ℝ → ℝ := fun t ↦ P.eval t⁻¹
  have hf0 : f 1 = 10 := by
    dsimp only [f, P]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    norm_num
  have hi1 : lambdaIntegral (2 : ℝ) f 1 = 14 := by
    rw [lambdaIntegral_apply]
    dsimp only [f, P]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    norm_num
  have hi2 : (lambdaIntegral (2 : ℝ))^[2] f 1 = 47 / 4 := by
    rw [iterate_lambdaIntegral]
    dsimp only [f, P]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    norm_num [Nat.choose_succ_succ]
  have hc0 : lambdaTaylorCoeff (2 : ℝ) 1 f 0 = 10 := by
    rw [lambdaTaylorCoeff_zero, hf0]
  have hc1 : lambdaTaylorCoeff (2 : ℝ) 1 f 1 = -18 := by
    rw [lambdaTaylorCoeff_one (by norm_num) (by norm_num) f, hi1, hf0]
    norm_num
  have hqP1 : TauCeti.qPochhammer (2 : ℝ) 2 1 = -1 := by norm_num [TauCeti.qPochhammer_one]
  have hqP2 : TauCeti.qPochhammer (2 : ℝ) 2 2 = 3 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
    norm_num
  have hc2 : lambdaTaylorCoeff (2 : ℝ) 1 f 2 = 10 := by
    rw [lambdaTaylorCoeff_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.add_sub_cancel_left]
    rw [hc0, hc1, hi2, hqP1, hqP2]
    norm_num [Nat.choose_succ_succ]
  have hdeg : P.degree ≤ ((2 : ℕ) : WithBot ℕ) := by
    refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.degree_add_le _ _) (max_le
        (le_trans Polynomial.degree_C_le (by simp))
        (le_trans (Polynomial.degree_C_mul_X_le 3) (by simp)))
    · exact le_trans (Polynomial.degree_C_mul_X_pow_le 2 5) (by simp)
  exact ⟨hc0, hc1, hc2,
    lambdaTaylor_expansion_real P 2 hdeg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ ↦ rfl) (by norm_num)⟩

/-- Concrete real benchmark witness for all five connection formulas (`inv_pow_eq_sum_lambdaSubPow`,
`lambdaSubPow_connection`, `qPochhammer_inv_connection`, `rogersSzego_inv_connection`, and
`stieltjesWigert_inv_connection`) at $\lambda = 2$, $a = 1$, $b = 3$, $x = 5$, and $n = 2$. -/
theorem lambdaConnection_witness_real :
    ((5 : ℝ) ^ 2)⁻¹ = ((1 : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range 3,
        (-1 : ℝ) ^ k * (2 : ℝ) ^ (k.choose 2) * QAnalogue.qBinom (2 : ℝ) 2 k *
          lambdaSubPow (5 : ℝ) 1 2 k ∧
      lambdaSubPow (5 : ℝ) 3 2 2 = ∑ k ∈ Finset.range 3,
        QAnalogue.qBinom (2 : ℝ) 2 k * (2 : ℝ) ^ (2 * k.choose 2) *
          ((2 : ℝ) ^ ((1 : ℤ) - 2) * 3 / 1) ^ k *
          lambdaSubPow (1 : ℝ) 3 2 (2 - k) * lambdaSubPow (5 : ℝ) 1 2 k ∧
      TauCeti.qPochhammer (5 : ℝ)⁻¹ 2 2 = ∑ k ∈ Finset.range 3,
        QAnalogue.qBinom (2 : ℝ) 2 k * (2 : ℝ) ^ (2 * k.choose 2) * ((1 : ℝ) ^ k)⁻¹ *
          TauCeti.qPochhammer ((2 : ℝ) ^ k * (1 : ℝ)⁻¹) 2 (2 - k) *
          lambdaSubPow (5 : ℝ) 1 2 k ∧
      QCalculus.rogersSzego 2 (2 : ℝ) (5 : ℝ)⁻¹ 1 = ∑ k ∈ Finset.range 3,
        QAnalogue.qBinom (2 : ℝ) 2 k * (-1 : ℝ) ^ k * (2 : ℝ) ^ (k.choose 2) * ((1 : ℝ) ^ k)⁻¹ *
          QCalculus.rogersSzego (2 - k) (2 : ℝ) (1 : ℝ)⁻¹ 1 * lambdaSubPow (5 : ℝ) 1 2 k ∧
      QCalculus.stieltjesWigert 2 (2 : ℝ) (-(5 : ℝ)⁻¹) = ∑ k ∈ Finset.range 3,
        ((-1 : ℝ) ^ k * (2 : ℝ) ^ (k * (3 * k - 1) / 2) * ((1 : ℝ) ^ k)⁻¹ /
            TauCeti.qPochhammer (2 : ℝ) 2 k) *
          QCalculus.stieltjesWigert (2 - k) (2 : ℝ) (-((2 : ℝ) ^ (2 * k) * (1 : ℝ)⁻¹)) *
          lambdaSubPow (5 : ℝ) 1 2 k := by
  have hqP : TauCeti.qPochhammer (2 : ℝ) 2 2 ≠ 0 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
    norm_num
  exact ⟨inv_pow_eq_sum_lambdaSubPow (by norm_num) (by norm_num) (by norm_num) 2,
    lambdaSubPow_connection (by norm_num) (by norm_num) (by norm_num) 3 2,
    qPochhammer_inv_connection (by norm_num) (by norm_num) (by norm_num) 2,
    rogersSzego_inv_connection (by norm_num) (by norm_num) (by norm_num) 2,
    stieltjesWigert_inv_connection (by norm_num) (by norm_num) (by norm_num) 2 hqP⟩

end Witnesses

end Papers.arxiv_2506_22976
