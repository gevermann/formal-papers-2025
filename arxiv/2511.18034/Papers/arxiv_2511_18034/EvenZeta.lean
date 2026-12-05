module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Tauraso, "A q-analogue of the Koecher-Leshchiner generating function of odd zeta values",
arXiv:2511.18034 (2025-11-22), https://arxiv.org/abs/2511.18034. Original paper copyright (c) 2025
Roberto Tauraso, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumberTheory.Harmonic.OddHarmonic
public import Papers.arxiv_2511_18034.QBinomialBounds

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Even-Zeta Identities: Hessami Pilehrood $q$-Analogue and Bailey--Borwein--Bradley

Formalization of the even-zeta identities cited in Section 1 of Roberto Tauraso's preprint
*A $q$-analogue of the Koecher-Leshchiner generating function of odd zeta values*
(`qKLgf.tex`, `arXiv:2511.18034`):

1. **Hessami Pilehrood--Hessami Pilehrood $q$-analogue (`\eqref{qeven}`)**: over any complete normed
   field `𝕜` with `‖q‖ < 1` and `∀ m ≥ 1, [m]_q^2 - x^2 q^{2m} ≠ 0`,
   $$\sum_{k=1}^\infty \frac{q^k}{[k]_q^2 - x^2 q^{2k}} =
     \sum_{k=1}^\infty \frac{q^{k^2}(1 + 2 q^k)}{[k]_q^2 \binom{2k}{k}_q}
       \cdot \frac{\prod_{m=1}^{k-1} \bigl(1 - x^2 (1 + q^m)^2 / [m]_q^2\bigr)}
                  {\prod_{m=1}^k \bigl(1 - x^2 q^{2m} / [m]_q^2\bigr)},$$
   proved via an explicit shifted 1-step WZ telescoping pair $(f(a, k, x), g(a, N, x))$, together
   with its $x = 0$ specialization.
2. **Bailey--Borwein--Bradley identity**: taking the $q \uparrow 1^-$ classical limit of
   `\eqref{qeven}` by Tannery's dominated convergence theorem for all $x \in \mathbb{C}$ avoiding
   integer poles ($m^2 - x^2 \ne 0$ for all $m \ge 1$), and identifying the generating function
   $\sum_{r=0}^\infty \zeta(2r + 2) x^{2r}$ for `‖x‖ < 1`.
3. **Non-vacuity witnesses**: verified instances at $(q, x) = (1/2, 1/3)$ and $x = 1/3$.

## Main declarations

- `Papers.arxiv_2511_18034.qEvenZetaLHS`, `Papers.arxiv_2511_18034.qEvenZetaRHS`: summands of
  `\eqref{qeven}`.
- `Papers.arxiv_2511_18034.summable_qEvenZetaLHS`,
  `Papers.arxiv_2511_18034.summable_qEvenZetaRHS`, `Papers.arxiv_2511_18034.hasSum_qEvenZeta`,
  `Papers.arxiv_2511_18034.tsum_qEvenZeta`: summability and equality of `\eqref{qeven}` on
  `‖q‖ < 1`.
- `Papers.arxiv_2511_18034.tsum_qEvenZeta_zero`: the $x = 0$ specialization (`qKLgf.tex`
  lines 99–102).
- `Papers.arxiv_2511_18034.bbbLHS`, `Papers.arxiv_2511_18034.bbbRHS`: summands of the
  Bailey--Borwein--Bradley identity.
- `Papers.arxiv_2511_18034.tsum_bbb`: Bailey--Borwein--Bradley series identity (`qKLgf.tex`
  lines 85–89) for all non-integer $x \in \mathbb{C}$.
- `Papers.arxiv_2511_18034.hasSum_riemannZeta_even_pow`,
  `Papers.arxiv_2511_18034.tsum_riemannZeta_even_pow_eq_bbb`: identification
  $\sum_{r=0}^\infty \zeta(2r + 2) x^{2r} = \sum_{k=1}^\infty \frac{1}{k^2 - x^2}$ and equality
  with the BBB accelerated series for `‖x‖ < 1`.
- `Papers.arxiv_2511_18034.qEvenZeta_half_third_witness`,
  `Papers.arxiv_2511_18034.bbb_third_witness`: concrete non-vacuity checks.

## Source correspondence

- `qKLgf.tex`:
  - lines 82–89 (Bailey--Borwein--Bradley): `Papers.arxiv_2511_18034.tsum_bbb`,
    `Papers.arxiv_2511_18034.hasSum_riemannZeta_even_pow`,
    `Papers.arxiv_2511_18034.tsum_riemannZeta_even_pow_eq_bbb`;
  - lines 90–97 (`\eqref{qeven}`): `Papers.arxiv_2511_18034.summable_qEvenZetaLHS`,
    `Papers.arxiv_2511_18034.summable_qEvenZetaRHS`,
    `Papers.arxiv_2511_18034.hasSum_qEvenZeta`, `Papers.arxiv_2511_18034.tsum_qEvenZeta`;
  - lines 98–102 ($x = 0$ specialization): `Papers.arxiv_2511_18034.tsum_qEvenZeta_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_18034

open Filter Finset QAnalogue
open scoped Polynomial Topology

section HessamiWZAlgebra

/-- Summand of the left-hand side of the Hessami Pilehrood--Hessami Pilehrood $q$-identity
`\eqref{qeven}` (`qKLgf.tex` lines 92–93), returning `0` at `k = 0`. -/
noncomputable def qEvenZetaLHS {K : Type*} [Field K] (q x : K) (k : ℕ) : K :=
  if k = 0 then 0 else q ^ k / (qInt q k ^ 2 - x ^ 2 * q ^ (2 * k))

/-- Unfolding lemma for `Papers.arxiv_2511_18034.qEvenZetaLHS`. -/
theorem qEvenZetaLHS_def {K : Type*} [Field K] (q x : K) (k : ℕ) :
    qEvenZetaLHS q x k =
      if k = 0 then 0 else q ^ k / (qInt q k ^ 2 - x ^ 2 * q ^ (2 * k)) := rfl

@[simp, grind =]
theorem qEvenZetaLHS_zero {K : Type*} [Field K] (q x : K) : qEvenZetaLHS q x 0 = 0 :=
  ite_eq_left rfl

@[simp, grind =]
theorem qEvenZetaLHS_succ {K : Type*} [Field K] (q x : K) (k : ℕ) :
    qEvenZetaLHS q x (k + 1) =
      q ^ (k + 1) / (qInt q (k + 1) ^ 2 - x ^ 2 * q ^ (2 * (k + 1))) :=
  ite_eq_right (Nat.succ_ne_zero k)

/-- Summand of the right-hand side of `\eqref{qeven}` (`qKLgf.tex` lines 94–96), returning `0` at
`k = 0`. -/
noncomputable def qEvenZetaRHS {K : Type*} [Field K] (q x : K) (k : ℕ) : K :=
  if k = 0 then 0
  else
    (q ^ (k ^ 2) * (1 + 2 * q ^ k)) / (qInt q k ^ 2 * qBinom q (2 * k) k) *
      (∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 * (1 + q ^ m) ^ 2 / qInt q m ^ 2)) /
      (∏ m ∈ Icc 1 k, (1 - x ^ 2 * q ^ (2 * m) / qInt q m ^ 2))

/-- Unfolding lemma for `Papers.arxiv_2511_18034.qEvenZetaRHS`. -/
theorem qEvenZetaRHS_def {K : Type*} [Field K] (q x : K) (k : ℕ) :
    qEvenZetaRHS q x k =
      if k = 0 then 0
      else
        (q ^ (k ^ 2) * (1 + 2 * q ^ k)) / (qInt q k ^ 2 * qBinom q (2 * k) k) *
          (∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 * (1 + q ^ m) ^ 2 / qInt q m ^ 2)) /
          (∏ m ∈ Icc 1 k, (1 - x ^ 2 * q ^ (2 * m) / qInt q m ^ 2)) := rfl

@[simp, grind =]
theorem qEvenZetaRHS_zero {K : Type*} [Field K] (q x : K) : qEvenZetaRHS q x 0 = 0 :=
  ite_eq_left rfl

@[simp, grind =]
theorem qEvenZetaRHS_succ {K : Type*} [Field K] (q x : K) (k : ℕ) :
    qEvenZetaRHS q x (k + 1) =
      (q ^ ((k + 1) ^ 2) * (1 + 2 * q ^ (k + 1))) /
          (qInt q (k + 1) ^ 2 * qBinom q (2 * (k + 1)) (k + 1)) *
        (∏ m ∈ Icc 1 k, (1 - x ^ 2 * (1 + q ^ m) ^ 2 / qInt q m ^ 2)) /
        (∏ m ∈ Icc 1 (k + 1), (1 - x ^ 2 * q ^ (2 * m) / qInt q m ^ 2)) := by
  simp [qEvenZetaRHS_def]

private lemma poly_one_sub_X_ne_zero : (1 : ℤ[X]) - Polynomial.X ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval 0) h
  simp at he

private lemma poly_hessami_const_id {K : Type*} [CommRing K] (q : K) (a : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    (qInt q k + 2 * q ^ k * qInt q (a + k)) * qInt q (a + k + 1) ^ 2 -
        q ^ (2 * k - 1) * (qInt q k + 2 * q ^ k * qInt q (a + k + 1)) * qInt q (a + 1) ^ 2 =
      qInt q (2 * k - 1) * (1 + q ^ k) * qInt q (a + k + 1) ^ 2 -
        q ^ (2 * k + 2 * a + 1) * qInt q k ^ 3 := by
  have hpoly :
      (qInt (Polynomial.X : ℤ[X]) k +
          2 * Polynomial.X ^ k * qInt (Polynomial.X : ℤ[X]) (a + k)) *
          qInt (Polynomial.X : ℤ[X]) (a + k + 1) ^ 2 -
        Polynomial.X ^ (2 * k - 1) *
          (qInt (Polynomial.X : ℤ[X]) k +
            2 * Polynomial.X ^ k * qInt (Polynomial.X : ℤ[X]) (a + k + 1)) *
          qInt (Polynomial.X : ℤ[X]) (a + 1) ^ 2 =
        qInt (Polynomial.X : ℤ[X]) (2 * k - 1) * (1 + Polynomial.X ^ k) *
          qInt (Polynomial.X : ℤ[X]) (a + k + 1) ^ 2 -
          Polynomial.X ^ (2 * k + 2 * a + 1) * qInt (Polynomial.X : ℤ[X]) k ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 poly_one_sub_X_ne_zero)
    set X : ℤ[X] := Polynomial.X
    have hk_eq : (1 - X) * qInt X k = 1 - X ^ k := one_sub_mul_qInt X k
    have h2k_eq : (1 - X) * qInt X (2 * k - 1) = 1 - X ^ (2 * k - 1) :=
      one_sub_mul_qInt X (2 * k - 1)
    have hak_eq : (1 - X) * qInt X (a + k) = 1 - X ^ (a + k) := one_sub_mul_qInt X (a + k)
    have hak1_eq : (1 - X) * qInt X (a + k + 1) = 1 - X ^ (a + k + 1) :=
      one_sub_mul_qInt X (a + k + 1)
    have ha1_eq : (1 - X) * qInt X (a + 1) = 1 - X ^ (a + 1) := one_sub_mul_qInt X (a + 1)
    have hpow3 : X ^ (a + k + 1) = X ^ a * X * X ^ k := by
      rw [show a + k + 1 = a + 1 + k by omega, pow_add, pow_succ]
    have hpow4 : X ^ (2 * k + 2 * a + 1) = X ^ (2 * k - 1) * X ^ 2 * (X ^ a) ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hpow5 : (X ^ k) ^ 2 - X ^ (2 * k - 1) * X = 0 := by
      rw [← pow_mul, ← pow_succ, show k * 2 = 2 * k - 1 + 1 by omega, sub_self]
    calc
      (1 - X) ^ 3 *
          ((qInt X k + 2 * X ^ k * qInt X (a + k)) * qInt X (a + k + 1) ^ 2 -
            X ^ (2 * k - 1) * (qInt X k + 2 * X ^ k * qInt X (a + k + 1)) * qInt X (a + 1) ^ 2)
          = ((1 - X) * qInt X k + 2 * X ^ k * ((1 - X) * qInt X (a + k))) *
              ((1 - X) * qInt X (a + k + 1)) ^ 2 -
            X ^ (2 * k - 1) * ((1 - X) * qInt X k + 2 * X ^ k * ((1 - X) * qInt X (a + k + 1))) *
              ((1 - X) * qInt X (a + 1)) ^ 2 := by ring
      _ = (1 - X ^ k + 2 * X ^ k * (1 - X ^ (a + k))) * (1 - X ^ (a + k + 1)) ^ 2 -
            X ^ (2 * k - 1) * (1 - X ^ k + 2 * X ^ k * (1 - X ^ (a + k + 1))) *
              (1 - X ^ (a + 1)) ^ 2 := by rw [hk_eq, hak_eq, hak1_eq, ha1_eq]
      _ = (1 - X ^ (2 * k - 1)) * (1 + X ^ k) * (1 - X ^ (a + k + 1)) ^ 2 -
            X ^ (2 * k + 2 * a + 1) * (1 - X ^ k) ^ 3 := by
          rw [hpow4, hpow3, pow_add X a k, pow_succ X a]
          linear_combination (-2 * X ^ a * (1 - X ^ a * X * X ^ k) ^ 2) * hpow5
      _ = (1 - X) ^ 3 * (qInt X (2 * k - 1) * (1 + X ^ k) * qInt X (a + k + 1) ^ 2 -
              X ^ (2 * k + 2 * a + 1) * qInt X k ^ 3) := by
          rw [← hk_eq, ← h2k_eq, ← hak1_eq]; ring
  simpa only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X,
    ← polyQInt_def, aeval_polyQInt] using congrArg (Polynomial.aeval q) hpoly

private lemma poly_hessami_x_id {K : Type*} [CommRing K] (q : K) (a : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    (qInt q k + 2 * q ^ k * qInt q (a + k)) * q ^ (2 * (a + k + 1)) -
        q ^ (2 * k - 1) * (qInt q k + 2 * q ^ k * qInt q (a + k + 1)) * q ^ (2 * (a + 1)) =
      qInt q (2 * k - 1) * (1 + q ^ k) * q ^ (2 * (a + k + 1)) -
        q ^ (2 * k + 2 * a + 1) * qInt q k * (1 + q ^ k) ^ 2 := by
  have hpoly :
      (qInt (Polynomial.X : ℤ[X]) k +
          2 * Polynomial.X ^ k * qInt (Polynomial.X : ℤ[X]) (a + k)) *
          Polynomial.X ^ (2 * (a + k + 1)) -
        Polynomial.X ^ (2 * k - 1) *
          (qInt (Polynomial.X : ℤ[X]) k +
            2 * Polynomial.X ^ k * qInt (Polynomial.X : ℤ[X]) (a + k + 1)) *
          Polynomial.X ^ (2 * (a + 1)) =
        qInt (Polynomial.X : ℤ[X]) (2 * k - 1) * (1 + Polynomial.X ^ k) *
          Polynomial.X ^ (2 * (a + k + 1)) -
          Polynomial.X ^ (2 * k + 2 * a + 1) * qInt (Polynomial.X : ℤ[X]) k *
            (1 + Polynomial.X ^ k) ^ 2 := by
    apply mul_left_cancel₀ poly_one_sub_X_ne_zero
    set X : ℤ[X] := Polynomial.X
    have hk_eq : (1 - X) * qInt X k = 1 - X ^ k := one_sub_mul_qInt X k
    have h2k_eq : (1 - X) * qInt X (2 * k - 1) = 1 - X ^ (2 * k - 1) :=
      one_sub_mul_qInt X (2 * k - 1)
    have hak_eq : (1 - X) * qInt X (a + k) = 1 - X ^ (a + k) := one_sub_mul_qInt X (a + k)
    have hak1_eq : (1 - X) * qInt X (a + k + 1) = 1 - X ^ (a + k + 1) :=
      one_sub_mul_qInt X (a + k + 1)
    have hpow2 : X ^ (a + k + 1) = X ^ a * X * X ^ k := by
      rw [show a + k + 1 = a + 1 + k by omega, pow_add, pow_succ]
    have hpow3 : X ^ (2 * (a + 1)) = (X ^ a) ^ 2 * X ^ 2 := by rw [← pow_mul]; ring
    have hpow4 : X ^ (2 * (a + k + 1)) = (X ^ a) ^ 2 * X ^ 2 * (X ^ k) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hpow5 : X ^ (2 * k + 2 * a + 1) = X ^ (2 * k - 1) * X ^ 2 * (X ^ a) ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hpow6 : (X ^ k) ^ 2 - X ^ (2 * k - 1) * X = 0 := by
      rw [← pow_mul, ← pow_succ, show k * 2 = 2 * k - 1 + 1 by omega, sub_self]
    calc
      (1 - X) *
          ((qInt X k + 2 * X ^ k * qInt X (a + k)) * X ^ (2 * (a + k + 1)) -
            X ^ (2 * k - 1) * (qInt X k + 2 * X ^ k * qInt X (a + k + 1)) * X ^ (2 * (a + 1)))
          = ((1 - X) * qInt X k + 2 * X ^ k * ((1 - X) * qInt X (a + k))) * X ^ (2 * (a + k + 1)) -
            X ^ (2 * k - 1) * ((1 - X) * qInt X k + 2 * X ^ k * ((1 - X) * qInt X (a + k + 1))) *
              X ^ (2 * (a + 1)) := by ring
      _ = (1 - X ^ k + 2 * X ^ k * (1 - X ^ (a + k))) * X ^ (2 * (a + k + 1)) -
            X ^ (2 * k - 1) * (1 - X ^ k + 2 * X ^ k * (1 - X ^ (a + k + 1))) *
              X ^ (2 * (a + 1)) := by rw [hk_eq, hak_eq, hak1_eq]
      _ = (1 - X ^ (2 * k - 1)) * (1 + X ^ k) * X ^ (2 * (a + k + 1)) -
            X ^ (2 * k + 2 * a + 1) * (1 - X ^ k) * (1 + X ^ k) ^ 2 := by
          rw [hpow5, hpow4, hpow3, hpow2, pow_add X a k]
          linear_combination (-2 * X ^ 2 * (X ^ a) ^ 3 * (X ^ k) ^ 2) * hpow6
      _ = (1 - X) * (qInt X (2 * k - 1) * (1 + X ^ k) * X ^ (2 * (a + k + 1)) -
              X ^ (2 * k + 2 * a + 1) * qInt X k * (1 + X ^ k) ^ 2) := by
          rw [← hk_eq, ← h2k_eq]; ring
  simpa only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X,
    ← polyQInt_def, aeval_polyQInt] using congrArg (Polynomial.aeval q) hpoly

private lemma qBinom_two_mul_succ_mul_qInt {K : Type*} [Field K] (q : K) (m : ℕ)
    (hm : qFactorial q (m + 1) ≠ 0) :
    qBinom q (2 * (m + 1)) (m + 1) * qInt q (m + 1) =
      qInt q (2 * m + 1) * (1 + q ^ (m + 1)) * qBinom q (2 * m) m := by
  have hfacm : qFactorial q m ≠ 0 := fun h0 ↦ hm (by rw [qFactorial_succ, h0, zero_mul])
  have hqm1 : qInt q (m + 1) ≠ 0 := fun h0 ↦ hm (by rw [qFactorial_succ, h0, mul_zero])
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hfacm) hqm1)
  have h1 : qBinom q (2 * (m + 1)) (m + 1) * qFactorial q (m + 1) ^ 2 =
      qFactorial q (2 * (m + 1)) := qBinom_two_mul_self_mul_qFactorial_sq q (m + 1)
  have h2 : qBinom q (2 * m) m * qFactorial q m ^ 2 = qFactorial q (2 * m) :=
    qBinom_two_mul_self_mul_qFactorial_sq q m
  have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have hfac_2m2 : qFactorial q (2 * (m + 1)) =
      qFactorial q (2 * m) * qInt q (2 * m + 1) * ((1 + q ^ (m + 1)) * qInt q (m + 1)) := by
    rw [h2m2, qFactorial_succ, qFactorial_succ, ← h2m2, qInt_two_mul]
  calc
    qBinom q (2 * (m + 1)) (m + 1) * qInt q (m + 1) * (qFactorial q m ^ 2 * qInt q (m + 1))
        = qBinom q (2 * (m + 1)) (m + 1) * (qFactorial q m * qInt q (m + 1)) ^ 2 := by ring
    _ = qFactorial q (2 * (m + 1)) := by rwa [← qFactorial_succ]
    _ = qInt q (2 * m + 1) * (1 + q ^ (m + 1)) * (qFactorial q (2 * m)) * qInt q (m + 1) := by
          rw [hfac_2m2]; ring
    _ = qInt q (2 * m + 1) * (1 + q ^ (m + 1)) * qBinom q (2 * m) m *
          (qFactorial q m ^ 2 * qInt q (m + 1)) := by rw [← h2]; ring

private noncomputable def hessamiPNum {K : Type*} [Field K] (q x : K) (k : ℕ) : K :=
  ∏ m ∈ Icc 1 k, (qInt q m ^ 2 - x ^ 2 * (1 + q ^ m) ^ 2)

private noncomputable def hessamiPDen {K : Type*} [Field K] (q x : K) (a k : ℕ) : K :=
  ∏ m ∈ Icc 1 k, (qInt q (a + m) ^ 2 - x ^ 2 * q ^ (2 * (a + m)))

private noncomputable def hessamiF {K : Type*} [Field K] (q x : K) (a k : ℕ) : K :=
  if k = 0 then 0
  else
    q ^ (k ^ 2 + 2 * a * k - a) * (qInt q k + 2 * q ^ k * qInt q (a + k)) /
        (qInt q k * qBinom q (2 * k) k) *
      hessamiPNum q x (k - 1) / hessamiPDen q x a k

private noncomputable def hessamiG {K : Type*} [Field K] (q x : K) (a N : ℕ) : K :=
  q ^ ((N + 1) ^ 2 + 2 * a * (N + 1) - a) / qBinom q (2 * N) N *
    hessamiPNum q x N / hessamiPDen q x a (N + 1)

private lemma hessamiF_zero_eq_qEvenZetaRHS {K : Type*} [Field K] (q x : K) (k : ℕ)
    (hqInt : ∀ m ∈ Icc 1 k, qInt q m ≠ 0) :
    hessamiF q x 0 k = qEvenZetaRHS q x k := by
  cases k with
  | zero => simp [hessamiF]
  | succ k =>
    have hqk1 : qInt q (k + 1) ≠ 0 := hqInt (k + 1) (mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩)
    have hprod_ne : (∏ m ∈ Icc 1 k, qInt q m ^ 2) ≠ 0 := prod_ne_zero_iff.mpr fun m hm ↦
      pow_ne_zero 2 (hqInt m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, by have := (mem_Icc.mp hm).2; omega⟩))
    have hnum_fac : hessamiPNum q x k = (∏ m ∈ Icc 1 k, qInt q m ^ 2) *
        ∏ m ∈ Icc 1 k, (1 - x ^ 2 * (1 + q ^ m) ^ 2 / qInt q m ^ 2) := by
      rw [hessamiPNum, ← prod_mul_distrib]
      refine prod_congr rfl fun m hm ↦ ?_
      have hqm := hqInt m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, by have := (mem_Icc.mp hm).2; omega⟩)
      field_simp [hqm]
    have hden_fac : hessamiPDen q x 0 (k + 1) = (∏ m ∈ Icc 1 (k + 1), qInt q m ^ 2) *
        ∏ m ∈ Icc 1 (k + 1), (1 - x ^ 2 * q ^ (2 * m) / qInt q m ^ 2) := by
      rw [hessamiPDen, ← prod_mul_distrib]
      refine prod_congr rfl fun m hm ↦ ?_
      have hqm : qInt q m ≠ 0 := hqInt m hm
      simp only [zero_add]; field_simp [hqm]
    have hprod_split : ∏ m ∈ Icc 1 (k + 1), qInt q m ^ 2 =
        (∏ m ∈ Icc 1 k, qInt q m ^ 2) * qInt q (k + 1) ^ 2 :=
      prod_Icc_succ_top (f := fun m ↦ qInt q m ^ 2) (Nat.succ_pos k)
    simp only [hessamiF, Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_mul, Nat.sub_zero, zero_add,
      Nat.add_sub_cancel, qEvenZetaRHS_succ, hnum_fac, hden_fac, hprod_split]
    rw [show qInt q (k + 1) + 2 * q ^ (k + 1) * qInt q (k + 1) =
        qInt q (k + 1) * (1 + 2 * q ^ (k + 1)) by ring]
    set Pd := ∏ m ∈ Icc 1 (k + 1), (1 - x ^ 2 * q ^ (2 * m) / qInt q m ^ 2)
    by_cases hb : qBinom q (2 * (k + 1)) (k + 1) = 0
    · simp [hb]
    · by_cases hPd : Pd = 0
      · simp [hPd]
      · field_simp [hqk1, hb, hprod_ne, hPd]; ring

private lemma hessamiG_zero {K : Type*} [Field K] (q x : K) (a : ℕ) :
    hessamiG q x a 0 = q ^ (a + 1) / (qInt q (a + 1) ^ 2 - x ^ 2 * q ^ (2 * (a + 1))) := by
  rw [hessamiG, show (0 + 1) ^ 2 + 2 * a * (0 + 1) - a = a + 1 by omega]
  simp [hessamiPNum, hessamiPDen, Icc_self]

private lemma hessami_wz_step {K : Type*} [Field K] (q x : K) (a : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hqk : qFactorial q k ≠ 0) (hb1 : qBinom q (2 * (k - 1)) (k - 1) ≠ 0)
    (hb2 : qBinom q (2 * k) k ≠ 0)
    (hden : ∀ m ∈ Icc 1 (k + 1), qInt q (a + m) ^ 2 - x ^ 2 * q ^ (2 * (a + m)) ≠ 0) :
    hessamiF q x a k - hessamiF q x (a + 1) k =
      hessamiG q x a (k - 1) - hessamiG q x a k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have hqm1 : qInt q (m + 1) ≠ 0 := fun h0 ↦ hqk (by rw [qFactorial_succ, h0, mul_zero])
  have hbinom := qBinom_two_mul_succ_mul_qInt q m hqk
  have hpoly_comb :=
    congrArg₂ (· - x ^ 2 * ·) (poly_hessami_const_id q a hk) (poly_hessami_x_id q a hk)
  have hden_split2 : hessamiPDen q x a (m + 2) =
      hessamiPDen q x a (m + 1) *
        (qInt q (a + (m + 2)) ^ 2 - x ^ 2 * q ^ (2 * (a + (m + 2)))) := by
    rw [hessamiPDen, hessamiPDen, prod_Icc_succ_top (Nat.succ_pos (m + 1))]
  have hden_shift : hessamiPDen q x (a + 1) (m + 1) *
        (qInt q (a + 1) ^ 2 - x ^ 2 * q ^ (2 * (a + 1))) =
      hessamiPDen q x a (m + 2) := by
    rw [hessamiPDen, hessamiPDen, show Icc 1 (m + 2) = insert 1 (Icc 2 (m + 2)) by
      ext j; simp only [mem_Icc, mem_insert]; omega, prod_insert (by simp)]
    have hshift : ∏ j ∈ Icc 2 (m + 2), (qInt q (a + j) ^ 2 - x ^ 2 * q ^ (2 * (a + j))) =
        ∏ j ∈ Icc 1 (m + 1), (qInt q (a + 1 + j) ^ 2 - x ^ 2 * q ^ (2 * (a + 1 + j))) :=
      prod_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega,
          by have := (mem_Icc.mp hj).2; omega⟩)
        (fun j₁ hj₁ j₂ hj₂ _ ↦ by
          have := (mem_Icc.mp hj₁).1; have := (mem_Icc.mp hj₂).1; omega)
        (fun j hj ↦ ⟨j + 1, mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega,
          by have := (mem_Icc.mp hj).2; omega⟩, Nat.add_sub_cancel j 1⟩)
        fun j hj ↦ by have := (mem_Icc.mp hj).1; rw [show a + 1 + (j - 1) = a + j by omega]
    rw [hshift, mul_comm]
  have hnum_split : hessamiPNum q x (m + 1) =
      hessamiPNum q x m * (qInt q (m + 1) ^ 2 - x ^ 2 * (1 + q ^ (m + 1)) ^ 2) := by
    rw [hessamiPNum, hessamiPNum, prod_Icc_succ_top (Nat.succ_pos m)]
  have hDa1 : qInt q (a + 1) ^ 2 - x ^ 2 * q ^ (2 * (a + 1)) ≠ 0 :=
    hden 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hDam2 : qInt q (a + (m + 2)) ^ 2 - x ^ 2 * q ^ (2 * (a + (m + 2))) ≠ 0 :=
    hden (m + 2) (mem_Icc.mpr ⟨Nat.succ_pos (m + 1), le_rfl⟩)
  have hPDa_m1 : hessamiPDen q x a (m + 1) ≠ 0 := prod_ne_zero_iff.mpr fun j hj ↦
    hden j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
  have hexp1 : (m + 1) ^ 2 + 2 * (a + 1) * (m + 1) - (a + 1) =
      ((m + 1) ^ 2 + 2 * a * (m + 1) - a) + (2 * m + 1) := by
    have hle1 : a ≤ (m + 1) ^ 2 + 2 * a * (m + 1) := by nlinarith
    have hle2 : a + 1 ≤ (m + 1) ^ 2 + 2 * (a + 1) * (m + 1) := by nlinarith
    zify [hle1, hle2]; ring
  have hexp2 : (m + 2) ^ 2 + 2 * a * (m + 2) - a =
      ((m + 1) ^ 2 + 2 * a * (m + 1) - a) + (2 * (m + 1) + 2 * a + 1) := by
    have hle1 : a ≤ (m + 1) ^ 2 + 2 * a * (m + 1) := by nlinarith
    have hle2 : a ≤ (m + 2) ^ 2 + 2 * a * (m + 2) := by nlinarith
    zify [hle1, hle2]; ring
  have ha2_eq : a + (m + 2) = a + m + 2 := by omega
  simp only [hessamiF, hessamiG, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [hexp1, hexp2, pow_add, pow_add, hnum_split, hden_split2]
  have hFa1_den : hessamiPDen q x (a + 1) (m + 1) =
      hessamiPDen q x a (m + 1) * (qInt q (a + m + 2) ^ 2 - x ^ 2 * q ^ (2 * (a + m + 2))) /
        (qInt q (a + 1) ^ 2 - x ^ 2 * q ^ (2 * (a + 1))) := by
    rw [eq_div_iff hDa1, ← ha2_eq, hden_shift, hden_split2]
  rw [hFa1_den]
  have hbin_ne_fac : qInt q (2 * m + 1) * (1 + q ^ (m + 1)) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hbinom; exact mul_ne_zero hb2 hqm1 hbinom
  have hbin1 : qBinom q (2 * m) m =
      qBinom q (2 * (m + 1)) (m + 1) * qInt q (m + 1) /
        (qInt q (2 * m + 1) * (1 + q ^ (m + 1))) := by
    rw [eq_div_iff hbin_ne_fac, mul_comm]; exact hbinom.symm
  rw [hbin1]
  have hDa_m2' : qInt q (a + m + 2) ^ 2 - x ^ 2 * q ^ (2 * (a + m + 2)) ≠ 0 := by
    simpa [ha2_eq] using hDam2
  field_simp [hqm1, hb2, hDa1, hDa_m2', hPDa_m1, hbin_ne_fac]
  rw [show a + (m + 1) + 1 = a + m + 2 by omega,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hpoly_comb
  rw [show a + 1 + (m + 1) = a + m + 2 by omega, ha2_eq]
  linear_combination
    q ^ ((m + 1) ^ 2 + 2 * a * (m + 1) - a) * hessamiPNum q x m *
      (qInt q (a + m + 2) ^ 2 - x ^ 2 * q ^ (2 * (a + m + 2))) * hpoly_comb

end HessamiWZAlgebra

section HessamiAnalytic

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma exists_tail_lb_qInt_sq_sub_even {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → δ ≤ ‖qInt q m ^ 2 - x ^ 2 * q ^ (2 * m)‖ := by
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  let δ₀ : ℝ := ((1 - ‖q‖) / (1 + ‖q‖)) ^ 2 / 2
  have hδ₀ : 0 < δ₀ := by positivity
  have htail : ∀ m : ℕ, 1 ≤ m → ‖x‖ ^ 2 * ‖q‖ ^ (2 * m) ≤ δ₀ →
      δ₀ ≤ ‖qInt q m ^ 2 - x ^ 2 * q ^ (2 * m)‖ := fun m hm hub ↦ by
    have hrev := norm_sub_norm_le (qInt q m ^ 2) (x ^ 2 * q ^ (2 * m))
    rw [norm_pow, norm_mul, norm_pow, norm_pow] at hrev
    have hlb : 2 * δ₀ ≤ ‖qInt q m‖ ^ 2 := by
      dsimp only [δ₀]; linarith [pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq hm) 2]
    linarith
  have hten : Tendsto (fun m : ℕ ↦ ‖x‖ ^ 2 * ‖q‖ ^ (2 * m)) atTop (𝓝 0) := by
    have hq2 : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    simpa only [mul_zero, pow_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq2).const_mul (‖x‖ ^ 2)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hten.eventually (gt_mem_nhds hδ₀))
  let S : Finset ℝ := (Icc 1 K).image fun m ↦ ‖qInt q m ^ 2 - x ^ 2 * q ^ (2 * m)‖
  by_cases hS : S.Nonempty
  · refine ⟨min δ₀ (S.min' hS), lt_min hδ₀ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨m₀, hm₀_mem, hm₀⟩ := mem_image.mp (S.min'_mem hS)
      rw [← hm₀]; exact norm_pos_iff.mpr (hx m₀ (mem_Icc.mp hm₀_mem).1)
    · by_cases hmK : m ≤ K
      · exact (min_le_right _ _).trans (S.min'_le _ (mem_image_of_mem _ (mem_Icc.mpr ⟨hm, hmK⟩)))
      · exact (min_le_left _ _).trans (htail m hm (hK m (by omega)).le)
  · refine ⟨δ₀, hδ₀, fun m hm ↦ htail m hm (hK m ?_).le⟩
    have hK0 : K = 0 := by
      by_contra hKne; exact hS ⟨_, mem_image_of_mem _ (mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩
    omega

/-- Absolute summability of `Papers.arxiv_2511_18034.qEvenZetaLHS` on `‖q‖ < 1` for non-pole
`x`. -/
theorem summable_norm_qEvenZetaLHS {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) :
    Summable fun k : ℕ ↦ ‖qEvenZetaLHS q x k‖ := by
  obtain ⟨δ, hδ, hlb⟩ := exists_tail_lb_qInt_sq_sub_even hq x hx
  have hgeom : Summable fun k : ℕ ↦ (1 / δ) * ‖q‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (1 / δ)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  cases k with
  | zero => rw [qEvenZetaLHS_zero, norm_zero, pow_zero, mul_one]; positivity
  | succ k =>
    rw [qEvenZetaLHS_succ, norm_div, norm_pow]
    calc ‖q‖ ^ (k + 1) / ‖qInt q (k + 1) ^ 2 - x ^ 2 * q ^ (2 * (k + 1))‖
        ≤ ‖q‖ ^ (k + 1) / δ :=
          div_le_div_of_nonneg_left (by positivity) hδ (hlb (k + 1) (Nat.succ_pos k))
      _ = (1 / δ) * ‖q‖ ^ (k + 1) := by ring

/-- Summability of `Papers.arxiv_2511_18034.qEvenZetaLHS` over any complete normed field `𝕜` for
`‖q‖ < 1` and non-pole `x`. -/
theorem summable_qEvenZetaLHS [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) :
    Summable (qEvenZetaLHS q x) :=
  (summable_norm_qEvenZetaLHS hq hx).of_norm

private lemma qInt_ne_zero_of_norm_lt_one_ev {q : 𝕜} (hq : ‖q‖ < 1) {j : ℕ} (hj : 1 ≤ j) :
    qInt q j ≠ 0 := by
  have h1 : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  exact norm_pos_iff.mp (h1.trans_le (norm_qInt_ge_of_norm_lt_one hq hj))

private lemma qFactorial_ne_zero_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    qFactorial q k ≠ 0 := by
  rw [qFactorial_eq_prod_Icc, prod_ne_zero_iff]
  exact fun j hj ↦ qInt_ne_zero_of_norm_lt_one_ev hq (mem_Icc.mp hj).1

private lemma norm_one_add_q_pow_le {q : 𝕜} (hq : ‖q‖ ≤ 1) (m : ℕ) : ‖1 + q ^ m‖ ≤ 2 := by
  calc ‖1 + q ^ m‖ ≤ ‖(1 : 𝕜)‖ + ‖q ^ m‖ := norm_add_le _ _
    _ = 1 + ‖q‖ ^ m := by rw [norm_one, norm_pow]
    _ ≤ 1 + 1 := add_le_add_right (pow_le_one₀ (norm_nonneg q) hq) 1
    _ = 2 := by norm_num

private lemma hessamiPNum_norm_le {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) (k : ℕ) :
    ‖hessamiPNum q x k‖ ≤ ((1 / (1 - ‖q‖)) ^ 2 + 4 * ‖x‖ ^ 2) ^ k := by
  rw [hessamiPNum, norm_prod]
  calc ∏ m ∈ Icc 1 k, ‖qInt q m ^ 2 - x ^ 2 * (1 + q ^ m) ^ 2‖
      ≤ ∏ _m ∈ Icc 1 k, ((1 / (1 - ‖q‖)) ^ 2 + 4 * ‖x‖ ^ 2) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ ?_
        have h1qm := norm_one_add_q_pow_le hq.le m
        calc ‖qInt q m ^ 2 - x ^ 2 * (1 + q ^ m) ^ 2‖
            ≤ ‖qInt q m ^ 2‖ + ‖x ^ 2 * (1 + q ^ m) ^ 2‖ := norm_sub_le _ _
          _ = ‖qInt q m‖ ^ 2 + ‖x‖ ^ 2 * ‖1 + q ^ m‖ ^ 2 := by
              rw [norm_pow, norm_mul, norm_pow, norm_pow]
          _ ≤ (1 / (1 - ‖q‖)) ^ 2 + ‖x‖ ^ 2 * 2 ^ 2 := by
              gcongr; exact norm_qInt_le_of_norm_lt_one hq m
          _ = (1 / (1 - ‖q‖)) ^ 2 + 4 * ‖x‖ ^ 2 := by ring
    _ = ((1 / (1 - ‖q‖)) ^ 2 + 4 * ‖x‖ ^ 2) ^ k := by
        rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel]

private lemma hessamiPDen_norm_ge {δ : ℝ} (hδ : 0 < δ) {q x : 𝕜}
    (hlb : ∀ m : ℕ, 1 ≤ m → δ ≤ ‖qInt q m ^ 2 - x ^ 2 * q ^ (2 * m)‖) (a k : ℕ) :
    δ ^ k ≤ ‖hessamiPDen q x a k‖ := by
  rw [hessamiPDen, norm_prod]
  calc δ ^ k = ∏ _m ∈ Icc 1 k, δ := by rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ ∏ m ∈ Icc 1 k, ‖qInt q (a + m) ^ 2 - x ^ 2 * q ^ (2 * (a + m))‖ :=
        prod_le_prod₀ (fun _ _ ↦ hδ.le) fun m hm ↦
          hlb (a + m) (by have := (mem_Icc.mp hm).1; omega)

private lemma norm_hessamiF_uniform_bound {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) :
    ∃ (C : ℝ) (B : ℝ), 0 ≤ C ∧ 0 ≤ B ∧
      ∀ a k : ℕ, ‖hessamiF q x a k‖ ≤ C * ‖q‖ ^ a * (B ^ k * ‖q‖ ^ (k ^ 2)) := by
  obtain ⟨c, hc, hbin⟩ := exists_pos_le_norm_qBinom_of_norm_lt_one hq
  obtain ⟨δ, hδ, hlb⟩ := exists_tail_lb_qInt_sq_sub_even hq x hx
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  let B₁ : ℝ := (1 / (1 - ‖q‖)) ^ 2 + 4 * ‖x‖ ^ 2
  have hB₁_ge1 : 1 ≤ B₁ := by
    have : 1 ≤ 1 / (1 - ‖q‖) := (one_le_div (sub_pos.mpr hq)).mpr (by linarith [norm_nonneg q])
    have : 1 ≤ (1 / (1 - ‖q‖)) ^ 2 := one_le_pow₀ this
    dsimp only [B₁]; linarith [sq_nonneg ‖x‖]
  let B : ℝ := max 1 (B₁ / δ)
  let C : ℝ := (3 / (1 - ‖q‖)) / (((1 - ‖q‖) / (1 + ‖q‖)) * c)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, B, hC_nn, by positivity, fun a k ↦ ?_⟩
  cases k with
  | zero => simp only [hessamiF, ↓reduceIte, norm_zero]; positivity
  | succ k =>
    simp only [hessamiF, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [norm_div, norm_mul, norm_div, norm_mul, norm_pow, norm_mul]
    have hexp_ge : (k + 1) ^ 2 + a ≤ (k + 1) ^ 2 + 2 * a * (k + 1) - a := by
      have h1 : a ≤ (k + 1) ^ 2 + 2 * a * (k + 1) := by nlinarith
      zify [h1]; nlinarith
    have hq_exp : ‖q‖ ^ ((k + 1) ^ 2 + 2 * a * (k + 1) - a) ≤ ‖q‖ ^ a * ‖q‖ ^ ((k + 1) ^ 2) := by
      rw [← pow_add, add_comm a]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp_ge
    have h2 : ‖(2 : 𝕜)‖ ≤ 2 := by
      rw [show (2 : 𝕜) = 1 + 1 by norm_num]
      exact (norm_add_le (1 : 𝕜) 1).trans_eq (by rw [norm_one]; norm_num)
    have hnum_q : ‖qInt q (k + 1) + 2 * q ^ (k + 1) * qInt q (a + (k + 1))‖ ≤ 3 / (1 - ‖q‖) := by
      calc _ ≤ ‖qInt q (k + 1)‖ + ‖2 * q ^ (k + 1) * qInt q (a + (k + 1))‖ := norm_add_le _ _
        _ = ‖qInt q (k + 1)‖ + ‖(2 : 𝕜)‖ * ‖q‖ ^ (k + 1) * ‖qInt q (a + (k + 1))‖ := by
            rw [norm_mul, norm_mul, norm_pow]
        _ ≤ 1 / (1 - ‖q‖) + 2 * 1 * (1 / (1 - ‖q‖)) := by
            have := norm_qInt_le_of_norm_lt_one hq (k + 1)
            have := norm_qInt_le_of_norm_lt_one hq (a + (k + 1))
            have := pow_le_one₀ (norm_nonneg q) hq.le (n := k + 1)
            gcongr
        _ = 3 / (1 - ‖q‖) := by ring
    have hden1 : ((1 - ‖q‖) / (1 + ‖q‖)) * c ≤
        ‖qInt q (k + 1)‖ * ‖qBinom q (2 * (k + 1)) (k + 1)‖ :=
      mul_le_mul (norm_qInt_ge_of_norm_lt_one hq (Nat.succ_pos k))
        (hbin (2 * (k + 1)) (k + 1) (by omega)) hc.le (by positivity)
    have hPNum := (hessamiPNum_norm_le hq x k).trans (pow_le_pow_right₀ hB₁_ge1 (Nat.le_succ k))
    have hPDen := hessamiPDen_norm_ge hδ hlb a (k + 1)
    have hfrac1 : ‖q‖ ^ ((k + 1) ^ 2 + 2 * a * (k + 1) - a) *
          ‖qInt q (k + 1) + 2 * q ^ (k + 1) * qInt q (a + (k + 1))‖ /
          (‖qInt q (k + 1)‖ * ‖qBinom q (2 * (k + 1)) (k + 1)‖) ≤
        C * ‖q‖ ^ a * ‖q‖ ^ ((k + 1) ^ 2) :=
      (div_le_div₀ (by positivity) (mul_le_mul hq_exp hnum_q (norm_nonneg _) (by positivity))
        (mul_pos h1q hc) hden1).trans_eq (by dsimp only [C]; ring)
    have hfrac2 : ‖hessamiPNum q x k‖ / ‖hessamiPDen q x a (k + 1)‖ ≤ B ^ (k + 1) :=
      ((div_le_div₀ (by positivity) hPNum (pow_pos hδ (k + 1)) hPDen).trans_eq
        (div_pow _ _ _).symm).trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    calc _ = (‖q‖ ^ ((k + 1) ^ 2 + 2 * a * (k + 1) - a) *
              ‖qInt q (k + 1) + 2 * q ^ (k + 1) * qInt q (a + (k + 1))‖ /
              (‖qInt q (k + 1)‖ * ‖qBinom q (2 * (k + 1)) (k + 1)‖)) *
            (‖hessamiPNum q x k‖ / ‖hessamiPDen q x a (k + 1)‖) := by ring
      _ ≤ (C * ‖q‖ ^ a * ‖q‖ ^ ((k + 1) ^ 2)) * B ^ (k + 1) :=
            mul_le_mul hfrac1 hfrac2 (by positivity) (by positivity)
      _ = C * ‖q‖ ^ a * (B ^ (k + 1) * ‖q‖ ^ ((k + 1) ^ 2)) := by ring

private lemma summable_pow_mul_pow_sq {B r : ℝ} (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ B ^ k * r ^ (k ^ 2) := by
  have hten : Tendsto (fun m : ℕ ↦ B * r ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul B
  obtain ⟨M, hM⟩ :=
    eventually_atTop.mp (hten.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) ?_
  rw [Nat.cofinite_eq_atTop]
  refine eventually_atTop.mpr ⟨M, fun k hkM ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  have hr_le : r ^ (k ^ 2) ≤ (r ^ M) ^ k := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hr0 hr1.le (by rw [sq]; exact Nat.mul_le_mul_right k hkM)
  calc B ^ k * r ^ (k ^ 2) ≤ B ^ k * (r ^ M) ^ k := mul_le_mul_of_nonneg_left hr_le (by positivity)
    _ = (B * r ^ M) ^ k := (mul_pow _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (hM M le_rfl).le k

private lemma summable_norm_hessamiF {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) (a : ℕ) :
    Summable fun k : ℕ ↦ ‖hessamiF q x a k‖ := by
  obtain ⟨C, B, hC, hB, hle⟩ := norm_hessamiF_uniform_bound hq hx
  exact ((summable_pow_mul_pow_sq hB (norm_nonneg q) hq).mul_left (C * ‖q‖ ^ a)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ by simpa only [mul_assoc] using hle a k

private lemma summable_hessamiF [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) (a : ℕ) :
    Summable (hessamiF q x a) :=
  (summable_norm_hessamiF hq hx a).of_norm

private lemma tendsto_hessamiG_zero {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) (a : ℕ) :
    Tendsto (fun N : ℕ ↦ hessamiG q x a N) atTop (𝓝 0) := by
  obtain ⟨c, hc, hbin⟩ := exists_pos_le_norm_qBinom_of_norm_lt_one hq
  obtain ⟨δ, hδ, hlb⟩ := exists_tail_lb_qInt_sq_sub_even hq x hx
  let B₁ : ℝ := (1 / (1 - ‖q‖)) ^ 2 + 4 * ‖x‖ ^ 2
  let B : ℝ := B₁ / δ
  have hB_nn : 0 ≤ B := by dsimp only [B, B₁]; positivity
  have hbound : ∀ N : ℕ, ‖hessamiG q x a N‖ ≤ (1 / (c * δ)) * (B ^ N * ‖q‖ ^ (N ^ 2)) := fun N ↦ by
    rw [hessamiG, norm_div, norm_mul, norm_div, norm_pow]
    have hq_exp : ‖q‖ ^ ((N + 1) ^ 2 + 2 * a * (N + 1) - a) ≤ ‖q‖ ^ (N ^ 2) := by
      apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
      have h1 : a ≤ (N + 1) ^ 2 + 2 * a * (N + 1) := by nlinarith
      zify [h1]; nlinarith
    have hPNum : ‖hessamiPNum q x N‖ ≤ B₁ ^ N := hessamiPNum_norm_le hq x N
    calc _ ≤ (‖q‖ ^ (N ^ 2) / c) * B₁ ^ N / δ ^ (N + 1) :=
          div_le_div₀ (by positivity)
            (mul_le_mul (div_le_div₀ (by positivity) hq_exp hc (hbin (2 * N) N (by omega)))
              hPNum (norm_nonneg _) (by positivity))
            (pow_pos hδ _) (hessamiPDen_norm_ge hδ hlb a (N + 1))
      _ = (1 / (c * δ)) * (B ^ N * ‖q‖ ^ (N ^ 2)) := by
          dsimp only [B]; rw [div_pow, pow_succ']; ring
  rw [tendsto_zero_iff_norm_tendsto_zero, ← Nat.cofinite_eq_atTop]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (((summable_pow_mul_pow_sq hB_nn (norm_nonneg q) hq).mul_left
      (1 / (c * δ))).tendsto_cofinite_zero)

/-- Absolute summability of `Papers.arxiv_2511_18034.qEvenZetaRHS` on `‖q‖ < 1` for non-pole
`x`. -/
theorem summable_norm_qEvenZetaRHS {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) :
    Summable fun k : ℕ ↦ ‖qEvenZetaRHS q x k‖ := by
  refine (summable_norm_hessamiF hq hx 0).congr fun k ↦ ?_
  rw [hessamiF_zero_eq_qEvenZetaRHS q x k fun m hm ↦
    qInt_ne_zero_of_norm_lt_one_ev hq (mem_Icc.mp hm).1]

/-- Summability of `Papers.arxiv_2511_18034.qEvenZetaRHS` over any complete normed field `𝕜` for
`‖q‖ < 1` and non-pole `x`. -/
theorem summable_qEvenZetaRHS [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) :
    Summable (qEvenZetaRHS q x) :=
  (summable_norm_qEvenZetaRHS hq hx).of_norm

/-- Hessami Pilehrood--Hessami Pilehrood $q$-identity (`\eqref{qeven}`, `qKLgf.tex` lines 91–97)
in `HasSum` form over any complete normed field `𝕜` for `‖q‖ < 1` and all `x : 𝕜` avoiding the
poles `[m]_q^2 - x^2 q^{2m} = 0` (`m ≥ 1`). -/
theorem hasSum_qEvenZeta [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) :
    HasSum (qEvenZetaLHS q x) (∑' k : ℕ, qEvenZetaRHS q x k) := by
  let S : ℕ → 𝕜 := fun a ↦ ∑' k : ℕ, hessamiF q x a k
  have hS_step : ∀ a : ℕ, S a - S (a + 1) = qEvenZetaLHS q x (a + 1) := fun a ↦ by
    have hsa := summable_hessamiF hq hx a
    have hsa1 := summable_hessamiF hq hx (a + 1)
    have hdiff := (hsa.sub hsa1).hasSum.tendsto_sum_nat
    have hsum_eq : (fun N : ℕ ↦ ∑ k ∈ range (N + 1), (hessamiF q x a k - hessamiF q x (a + 1) k)) =
        fun N : ℕ ↦ hessamiG q x a 0 - hessamiG q x a N := by
      ext N
      rw [sum_range_succ']
      simp only [hessamiF, ↓reduceIte, sub_self, add_zero]
      have htel : ∑ k ∈ range N, (hessamiG q x a k - hessamiG q x a (k + 1)) =
          hessamiG q x a 0 - hessamiG q x a N := by
        induction N with
        | zero => simp
        | succ n ih => rw [sum_range_succ, ih]; ring
      rw [← htel]
      refine sum_congr rfl fun k _ ↦ ?_
      exact hessami_wz_step q x a (Nat.succ_pos k) (qFactorial_ne_zero_of_norm_lt_one hq (k + 1))
        (qBinom_ne_zero_of_norm_lt_one hq (by omega))
        (qBinom_ne_zero_of_norm_lt_one hq (by omega)) fun m hm ↦
        hx (a + m) (by have := (mem_Icc.mp hm).1; omega)
    have hlim1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N + 1),
          (hessamiF q x a k - hessamiF q x (a + 1) k)) atTop (𝓝 (S a - S (a + 1))) := by
      simpa only [S, Function.comp_def, hsa.tsum_sub hsa1] using
        hdiff.comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun N : ℕ ↦ hessamiG q x a 0 - hessamiG q x a N) atTop
        (𝓝 (hessamiG q x a 0 - 0)) :=
      tendsto_const_nhds.sub (tendsto_hessamiG_zero hq hx a)
    rw [hsum_eq] at hlim1
    have hval := tendsto_nhds_unique hlim1 hlim2
    rw [sub_zero, hessamiG_zero, ← qEvenZetaLHS_succ] at hval
    exact hval
  have hS_tend : Tendsto S atTop (𝓝 0) := by
    obtain ⟨C, B, hC, hB, hle⟩ := norm_hessamiF_uniform_bound hq hx
    let U : ℝ := ∑' k : ℕ, B ^ k * ‖q‖ ^ (k ^ 2)
    have hU_sum : Summable fun k : ℕ ↦ B ^ k * ‖q‖ ^ (k ^ 2) :=
      summable_pow_mul_pow_sq hB (norm_nonneg q) hq
    have hU_nn : 0 ≤ U := tsum_nonneg fun _ ↦ by positivity
    have hten_q : Tendsto (fun A : ℕ ↦ (C * U) * ‖q‖ ^ A) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul (C * U)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun A ↦ ?_) hten_q
    have hsum_norm : Summable fun k : ℕ ↦ ‖hessamiF q x A k‖ := summable_norm_hessamiF hq hx A
    calc ‖S A‖ ≤ ∑' k : ℕ, ‖hessamiF q x A k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (C * ‖q‖ ^ A) * (B ^ k * ‖q‖ ^ (k ^ 2)) :=
          hsum_norm.tsum_le_tsum (hle A) (hU_sum.mul_left (C * ‖q‖ ^ A))
      _ = (C * U) * ‖q‖ ^ A := by rw [tsum_mul_left]; ring
  have hpart : ∀ A : ℕ, ∑ k ∈ range (A + 1), qEvenZetaLHS q x k = S 0 - S A := fun A ↦ by
    rw [sum_range_succ', qEvenZetaLHS_zero, add_zero]
    induction A with
    | zero => simp
    | succ A ih => rw [sum_range_succ, ih, ← hS_step A]; ring
  have hlimL : Tendsto (fun A : ℕ ↦ ∑ k ∈ range (A + 1), qEvenZetaLHS q x k) atTop (𝓝 (S 0)) := by
    simp_rw [hpart]
    simpa only [sub_zero] using tendsto_const_nhds.sub hS_tend
  have hsL := summable_qEvenZetaLHS hq hx
  have hlimL' : Tendsto (fun A : ℕ ↦ ∑ k ∈ range (A + 1), qEvenZetaLHS q x k) atTop
      (𝓝 (∑' k : ℕ, qEvenZetaLHS q x k)) :=
    hsL.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hS0_eq : S 0 = ∑' k : ℕ, qEvenZetaRHS q x k := by
    dsimp only [S]
    exact tsum_congr fun k ↦ hessamiF_zero_eq_qEvenZetaRHS q x k fun m hm ↦
      qInt_ne_zero_of_norm_lt_one_ev hq (mem_Icc.mp hm).1
  rw [← hS0_eq, ← tendsto_nhds_unique hlimL' hlimL]
  exact hsL.hasSum

/-- Hessami Pilehrood--Hessami Pilehrood $q$-identity (`\eqref{qeven}`, `qKLgf.tex` lines 91–97)
over any complete normed field `𝕜` for `‖q‖ < 1` and all non-pole `x : 𝕜`. -/
theorem tsum_qEvenZeta [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - x ^ 2 * q ^ (2 * m) ≠ 0) :
    ∑' k : ℕ, qEvenZetaLHS q x k = ∑' k : ℕ, qEvenZetaRHS q x k :=
  (hasSum_qEvenZeta hq hx).tsum_eq

/-- The $x = 0$ specialization (`qKLgf.tex` lines 99–102):
$\sum_{k=1}^\infty \frac{q^{k^2}(1 + 2 q^k)}{[k]_q^2 \binom{2k}{k}_q} =
\sum_{k=1}^\infty \frac{q^k}{[k]_q^2}$. -/
theorem tsum_qEvenZeta_zero [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, if k = 0 then (0 : 𝕜)
        else (q ^ (k ^ 2) * (1 + 2 * q ^ k)) / (qInt q k ^ 2 * qBinom q (2 * k) k)) =
      ∑' k : ℕ, if k = 0 then (0 : 𝕜) else q ^ k / qInt q k ^ 2 := by
  have hx : ∀ m : ℕ, 1 ≤ m → qInt q m ^ 2 - (0 : 𝕜) ^ 2 * q ^ (2 * m) ≠ 0 := fun m hm ↦ by
    simpa only [ne_eq, zero_pow two_ne_zero, zero_mul, sub_zero, pow_eq_zero_iff two_ne_zero] using
      qInt_ne_zero_of_norm_lt_one_ev hq hm
  have h0 := (tsum_qEvenZeta hq hx).symm
  have hL : (fun k : ℕ ↦ if k = 0 then (0 : 𝕜) else q ^ k / qInt q k ^ 2) =
      qEvenZetaLHS q 0 := by
    ext k; cases k <;> simp [qEvenZetaLHS_def]
  have hR : (fun k : ℕ ↦ if k = 0 then (0 : 𝕜)
      else (q ^ (k ^ 2) * (1 + 2 * q ^ k)) / (qInt q k ^ 2 * qBinom q (2 * k) k)) =
      qEvenZetaRHS q 0 := by
    ext k
    cases k <;> simp
  rwa [hL, hR]

end HessamiAnalytic

section BaileyBorweinBradley

/-- Summand of the left-hand side of the Bailey--Borwein--Bradley identity
(`qKLgf.tex` lines 85–86), returning `0` at `k = 0`. -/
noncomputable def bbbLHS (x : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else 1 / ((k : ℂ) ^ 2 - x ^ 2)

/-- Unfolding lemma for `Papers.arxiv_2511_18034.bbbLHS`. -/
theorem bbbLHS_def (x : ℂ) (k : ℕ) :
    bbbLHS x k = if k = 0 then 0 else 1 / ((k : ℂ) ^ 2 - x ^ 2) := rfl

@[simp, grind =]
theorem bbbLHS_zero (x : ℂ) : bbbLHS x 0 = 0 := ite_eq_left rfl

@[simp, grind =]
theorem bbbLHS_succ (x : ℂ) (k : ℕ) :
    bbbLHS x (k + 1) = 1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) :=
  ite_eq_right (Nat.succ_ne_zero k)

/-- Summand of the right-hand side of the Bailey--Borwein--Bradley identity
(`qKLgf.tex` lines 87–89), returning `0` at `k = 0`. -/
noncomputable def bbbRHS (x : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0
  else
    3 / ((k : ℂ) ^ 2 * ((2 * k).choose k : ℂ)) *
      (∏ m ∈ Icc 1 (k - 1), (1 - 4 * x ^ 2 / (m : ℂ) ^ 2)) /
      (∏ m ∈ Icc 1 k, (1 - x ^ 2 / (m : ℂ) ^ 2))

/-- Unfolding lemma for `Papers.arxiv_2511_18034.bbbRHS`. -/
theorem bbbRHS_def (x : ℂ) (k : ℕ) :
    bbbRHS x k =
      if k = 0 then 0
      else
        3 / ((k : ℂ) ^ 2 * ((2 * k).choose k : ℂ)) *
          (∏ m ∈ Icc 1 (k - 1), (1 - 4 * x ^ 2 / (m : ℂ) ^ 2)) /
          (∏ m ∈ Icc 1 k, (1 - x ^ 2 / (m : ℂ) ^ 2)) := rfl

@[simp, grind =]
theorem bbbRHS_zero (x : ℂ) : bbbRHS x 0 = 0 := ite_eq_left rfl

@[simp, grind =]
theorem bbbRHS_succ (x : ℂ) (k : ℕ) :
    bbbRHS x (k + 1) =
      3 / (((k + 1 : ℕ) : ℂ) ^ 2 * ((2 * (k + 1)).choose (k + 1) : ℂ)) *
        (∏ m ∈ Icc 1 k, (1 - 4 * x ^ 2 / (m : ℂ) ^ 2)) /
        (∏ m ∈ Icc 1 (k + 1), (1 - x ^ 2 / (m : ℂ) ^ 2)) := by
  simp [bbbRHS_def]

private lemma inv_qInt_le_four_max {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    1 / qInt q m ≤ 4 * max (1 / (m : ℝ)) (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let K0 : ℕ := Nat.floor (1 / (2 * (1 - q))) + 1
  let K : ℕ := min m K0
  have hK1 : 1 ≤ K := le_min hm (Nat.succ_pos _)
  have hqInt_lb : (K : ℝ) / 2 ≤ qInt q m := by
    have hterm : ∀ i ∈ range K, (1 / 2 : ℝ) ≤ q ^ i := fun i hi ↦ by
      have hi_le : (i : ℝ) ≤ 1 / (2 * (1 - q)) := by
        have hiK : i < K := mem_range.mp hi
        have hiKK0 : K ≤ K0 := min_le_right _ _
        exact (Nat.cast_le.mpr (by omega : i ≤ Nat.floor (1 / (2 * (1 - q))))).trans
          (Nat.floor_le (by positivity))
      have hber := one_add_mul_le_pow (show (-2 : ℝ) ≤ q - 1 by linarith) i
      rw [show 1 + (q - 1) = q by ring] at hber
      have hmul : (i : ℝ) * (1 - q) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right hi_le h1q.le).trans_eq (by field_simp [h1q.ne'])
      linarith
    calc (K : ℝ) / 2 = ∑ _i ∈ range K, (1 / 2 : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ range K, q ^ i := sum_le_sum hterm
      _ ≤ ∑ i ∈ range m, q ^ i :=
          sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _)) fun _ _ _ ↦ pow_nonneg hq0 _
      _ = qInt q m := (qInt_def q m).symm
  have h2K : 2 / (K : ℝ) ≤ 4 * max (1 / (m : ℝ)) (1 - q) := by
    rcases le_total m K0 with hle | hge
    · dsimp only [K]; rw [min_eq_left hle]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      exact ((by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hm_pos.le :
        2 / (m : ℝ) ≤ 4 * (1 / (m : ℝ)))).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · dsimp only [K]; rw [min_eq_right hge]
      have hlt : 1 / (2 * (1 - q)) < (K0 : ℝ) := by
        simpa [K0, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / (2 * (1 - q)))
      have h1K0 : 1 / (K0 : ℝ) < 2 * (1 - q) := by
        rw [div_lt_iff₀ (by exact_mod_cast Nat.succ_pos _)]
        calc 1 = (1 / (2 * (1 - q))) * (2 * (1 - q)) := by field_simp [h1q.ne']
          _ < (K0 : ℝ) * (2 * (1 - q)) := mul_lt_mul_of_pos_right hlt (by positivity)
          _ = 2 * (1 - q) * (K0 : ℝ) := by ring
      rw [show (2 : ℝ) / (K0 : ℝ) = 2 * (1 / (K0 : ℝ)) by ring]
      linarith [le_max_right (1 / (m : ℝ)) (1 - q)]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  exact ((div_le_div_of_nonneg_left zero_le_one (by positivity) hqInt_lb).trans_eq
    (by ring : 1 / ((K : ℝ) / 2) = 2 / (K : ℝ))).trans h2K

private lemma qInt_ofReal_eq (q : ℝ) (m : ℕ) : qInt (q : ℂ) m = ((qInt q m : ℝ) : ℂ) :=
  (map_qInt Complex.ofRealHom q m).symm

private lemma norm_qInt_ofReal_eq {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    ‖qInt (q : ℂ) m‖ = qInt q m := by
  rw [qInt_ofReal_eq, Complex.norm_of_nonneg (qInt_nonneg hq m)]

private lemma two_pow_le_two_mul_choose_bbb (k : ℕ) : (2 : ℕ) ^ k ≤ (2 * k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      apply Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k + 1)))
      have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1))
      rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at hc1
      have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
      rw [show 2 * k - k = k by omega] at hc2
      have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hf2 : (2 * (k + 1)).factorial =
          (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      calc (2 * (k + 1)).choose (k + 1) * (k + 1) * (k.factorial * (k + 1).factorial)
          = (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by
              rw [hf1]; ring
        _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by rw [hc1, hf2]
        _ = 2 * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) * (k + 1) := by
              rw [hc2]; ring
        _ = 2 * (2 * k + 1) * (2 * k).choose k * (k.factorial * (k + 1).factorial) := by
              rw [hf1]; ring
    have h3 : (2 : ℕ) ^ (k + 1) * (k + 1) ≤ (2 * (k + 1)).choose (k + 1) * (k + 1) := by
      rw [pow_succ]; nlinarith
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos k)

private lemma summable_one_div_two_mul_choose :
    Summable fun k : ℕ ↦ 1 / ((2 * k).choose k : ℝ) := by
  refine (summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have h2 : (2 : ℝ) ^ k ≤ ((2 * k).choose k : ℝ) := by
    exact_mod_cast two_pow_le_two_mul_choose_bbb k
  calc 1 / ((2 * k).choose k : ℝ) ≤ 1 / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) h2
    _ = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]

private lemma exists_uniform_den_lb_bbb (x : ℂ)
    (hx : ∀ m : ℕ, 1 ≤ m → (m : ℂ) ^ 2 - x ^ 2 ≠ 0) :
    ∃ (q₀ : ℝ) (c_lhs c_den : ℝ), 1 / 2 ≤ q₀ ∧ q₀ < 1 ∧ 0 < c_lhs ∧ 0 < c_den ∧
      (∀ q : ℝ, q₀ ≤ q → q < 1 → ∀ m : ℕ, 1 ≤ m →
        c_lhs ≤ ‖1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖) ∧
      (∀ q : ℝ, q₀ ≤ q → q < 1 → ∀ k : ℕ,
        c_den ≤ ‖∏ m ∈ Icc 1 k, (1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2)‖) := by
  let M : ℕ := Nat.ceil (2 * ‖x‖) + 1
  have hM_ge : 2 * ‖x‖ < (M : ℝ) := by
    have hc := Nat.le_ceil (2 * ‖x‖)
    dsimp only [M]; push_cast; linarith
  have htail_val : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ m : ℕ, M + 1 ≤ m →
      ‖x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ ≤ 1 / 2 ∧
      ‖x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ ≤ ‖x‖ ^ 2 / (m : ℝ) ^ 2 := by
    intro q hq0 hq1 m hm
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hqInt_ge : (m : ℝ) * q ^ m ≤ qInt q m := by
      rw [qInt_def]
      calc (m : ℝ) * q ^ m = ∑ _i ∈ range m, q ^ m := by simp [sum_const]
        _ ≤ ∑ i ∈ range m, q ^ i :=
            sum_le_sum fun i hi ↦ pow_le_pow_of_le_one hq0 hq1 (mem_range.mp hi).le
    have hqInt_pos : 0 < qInt q m := QCalculus.qInt_pos hq0 hm1
    have hrat : q ^ (2 * m) / qInt q m ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hqInt_pos 2) (pow_pos hm_pos 2), one_mul]
      calc q ^ (2 * m) * (m : ℝ) ^ 2 = ((m : ℝ) * q ^ m) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm 2 m, mul_comm]
        _ ≤ qInt q m ^ 2 := pow_le_pow_left₀ (by positivity) hqInt_ge 2
    have hnorm_rat : ‖x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ ≤ ‖x‖ ^ 2 / (m : ℝ) ^ 2 := by
      rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_of_nonneg hq0,
        norm_qInt_ofReal_eq hq0 m]
      calc ‖x‖ ^ 2 * q ^ (2 * m) / qInt q m ^ 2 = ‖x‖ ^ 2 * (q ^ (2 * m) / qInt q m ^ 2) := by ring
        _ ≤ ‖x‖ ^ 2 * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
        _ = ‖x‖ ^ 2 / (m : ℝ) ^ 2 := by ring
    refine ⟨hnorm_rat.trans ?_, hnorm_rat⟩
    have hm_gt : 2 * ‖x‖ < (m : ℝ) := by
      have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : M ≤ m)
      linarith
    have hsq : 4 * ‖x‖ ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith [norm_nonneg x]
    rw [div_le_div_iff₀ (pow_pos hm_pos 2) two_pos]
    nlinarith
  have hfin_lim : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun q : ℝ ↦ 1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2)
        (𝓝[<] 1) (𝓝 (1 - x ^ 2 / (m : ℂ) ^ 2)) := fun m hm ↦ by
    have hq_c : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun q : ℝ ↦ x ^ 2 * (q : ℂ) ^ (2 * m)) (𝓝[<] 1) (𝓝 (x ^ 2)) := by
      simpa only [one_pow, mul_one] using tendsto_const_nhds.mul (hq_c.pow (2 * m))
    have hden : Tendsto (fun q : ℝ ↦ qInt (q : ℂ) m ^ 2) (𝓝[<] 1) (𝓝 ((m : ℂ) ^ 2)) :=
      (QCalculus.tendsto_qInt_nhdsLT_one m).pow 2
    exact tendsto_const_nhds.sub (hnum.div hden (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))))
  have hlim_ne : ∀ m : ℕ, 1 ≤ m → 1 - x ^ 2 / (m : ℂ) ^ 2 ≠ 0 := fun m hm h0 ↦ by
    have hm_ne : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    have h1 := congrArg ((m : ℂ) ^ 2 * ·) h0
    rw [mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hm_ne] at h1
    exact hx m hm h1
  have hIcc_ne : (Icc 1 M).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.succ_pos _⟩⟩
  let c_fin : ℝ := Finset.inf' (Icc 1 M) hIcc_ne fun m ↦ ‖1 - x ^ 2 / (m : ℂ) ^ 2‖ / 2
  have hc_fin_pos : 0 < c_fin := (Finset.lt_inf'_iff hIcc_ne).mpr fun m hm ↦
    div_pos (norm_pos_iff.mpr (hlim_ne m (mem_Icc.mp hm).1)) two_pos
  have hpref_ev : ∀ᶠ q : ℝ in 𝓝[<] 1,
      ∀ m ∈ Icc 1 M, ‖1 - x ^ 2 / (m : ℂ) ^ 2‖ / 2 ≤
        ‖1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ := by
    rw [eventually_all_finset]; intro m hm
    have hm1 := (mem_Icc.mp hm).1
    have hpos : 0 < ‖1 - x ^ 2 / (m : ℂ) ^ 2‖ / 2 :=
      div_pos (norm_pos_iff.mpr (hlim_ne m hm1)) two_pos
    filter_upwards [(hfin_lim m hm1).norm.eventually
      (lt_mem_nhds (by linarith : ‖1 - x ^ 2 / (m : ℂ) ^ 2‖ / 2 < ‖1 - x ^ 2 / (m : ℂ) ^ 2‖))]
      with _ hq using hq.le
  have hcomb_ev : ∀ᶠ q : ℝ in 𝓝[<] 1, 1 / 2 ≤ q ∧ q < 1 ∧
      ∀ m ∈ Icc 1 M, ‖1 - x ^ 2 / (m : ℂ) ^ 2‖ / 2 ≤
        ‖1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1), hpref_ev] with q hq1 hq2
      using ⟨hq1.1.le, hq1.2, hq2⟩
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hcomb_ev
  let q₀ : ℝ := max (1 / 2) (1 - min (1 / 4) (ε / 2))
  have hq₀_ge : 1 / 2 ≤ q₀ := le_max_left _ _
  have hq₀_lt : q₀ < 1 := max_lt (by norm_num)
    (by have := lt_min (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hε_pos); linarith)
  have hq_prop : ∀ q : ℝ, q₀ ≤ q → q < 1 → ∀ m ∈ Icc 1 M,
      ‖1 - x ^ 2 / (m : ℂ) ^ 2‖ / 2 ≤
        ‖1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ := fun q hq_ge hq_lt ↦ by
    have hq_dist : dist q 1 < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq_lt), neg_sub]
      have h1 : 1 - min (1 / 4) (ε / 2) ≤ q := (le_max_right _ _).trans hq_ge
      linarith [min_le_right (1 / 4) (ε / 2)]
    exact (hε ⟨hq_dist, hq_lt⟩).2.2
  let c_pref : ℝ := ∏ m ∈ Icc 1 M, min 1 (‖1 - x ^ 2 / (m : ℂ) ^ 2‖ / 2)
  have hc_pref_pos : 0 < c_pref := prod_pos fun m hm ↦
    lt_min one_pos (div_pos (norm_pos_iff.mpr (hlim_ne m (mem_Icc.mp hm).1)) two_pos)
  refine ⟨q₀, min (1 / 2) c_fin, c_pref * Real.exp (-4 * ‖x‖ ^ 2), hq₀_ge, hq₀_lt,
    lt_min (by norm_num) hc_fin_pos, mul_pos hc_pref_pos (Real.exp_pos _), ?_, ?_⟩
  · intro q hq_ge hq_lt m hm
    by_cases hmM : m ≤ M
    · exact (min_le_right _ _).trans ((Finset.inf'_le _ (mem_Icc.mpr ⟨hm, hmM⟩)).trans
        (hq_prop q hq_ge hq_lt m (mem_Icc.mpr ⟨hm, hmM⟩)))
    · have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hq₀_ge.trans hq_ge)
      have htail := (htail_val q hq0 hq_lt.le m (by omega)).1
      have hrev := norm_sub_norm_le (1 : ℂ) (x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2)
      rw [norm_one] at hrev; exact (min_le_left _ _).trans (by linarith)
  · intro q hq_ge hq_lt k
    have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hq₀_ge.trans hq_ge)
    have hsplit : Icc 1 k = (Icc 1 (min k M)) ∪ (Icc (M + 1) k) := by
      ext m; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (min k M)) (Icc (M + 1) k) :=
      disjoint_left.mpr fun m hm1 hm2 ↦ by rw [mem_Icc] at hm1 hm2; omega
    rw [norm_prod, hsplit, prod_union hdisj]
    have h1 : c_pref ≤ ∏ m ∈ Icc 1 (min k M),
        ‖1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ := by
      have hsub : Icc 1 (min k M) ⊆ Icc 1 M := Icc_subset_Icc_right (min_le_right _ _)
      calc c_pref ≤ ∏ m ∈ Icc 1 (min k M), min 1 (‖1 - x ^ 2 / (m : ℂ) ^ 2‖ / 2) := by
            dsimp only [c_pref]; rw [← prod_sdiff hsub]
            have hle1 : ∏ m ∈ Icc 1 M \ Icc 1 (min k M),
                min 1 (‖1 - x ^ 2 / (m : ℂ) ^ 2‖ / 2) ≤ 1 :=
              (prod_le_prod₀ (fun _ _ ↦ le_min zero_le_one
                (div_nonneg (norm_nonneg _) two_pos.le)) fun _ _ ↦ min_le_left _ _).trans_eq
                (by simp)
            have hp_nn : 0 ≤ ∏ m ∈ Icc 1 (min k M), min 1 (‖1 - x ^ 2 / (m : ℂ) ^ 2‖ / 2) :=
              prod_nonneg fun _ _ ↦ le_min zero_le_one (div_nonneg (norm_nonneg _) two_pos.le)
            nlinarith
        _ ≤ ∏ m ∈ Icc 1 (min k M), ‖1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ :=
            prod_le_prod₀ (fun _ _ ↦ le_min zero_le_one (div_nonneg (norm_nonneg _) two_pos.le))
              fun m hm ↦ (min_le_right _ _).trans (hq_prop q hq_ge hq_lt m (hsub hm))
    have h2 : Real.exp (-4 * ‖x‖ ^ 2) ≤ ∏ m ∈ Icc (M + 1) k,
        ‖1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ := by
      have hinv_le : ∀ m ∈ Icc (M + 1) k, (1 + 2 * (‖x‖ ^ 2 / (m : ℝ) ^ 2))⁻¹ ≤
          ‖1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ := fun m hm ↦ by
        obtain ⟨ht1, ht2⟩ := htail_val q hq0 hq_lt.le m (mem_Icc.mp hm).1
        let t := ‖x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖
        have ht_nn : 0 ≤ t := norm_nonneg _
        have h1t : (1 + 2 * t)⁻¹ ≤ 1 - t := by
          rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; nlinarith [ht1]
        have hrev := norm_sub_norm_le (1 : ℂ) (x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2)
        rw [norm_one] at hrev
        exact (inv_anti₀ (by positivity) (by linarith [ht2])).trans (h1t.trans hrev)
      have hprod_ub : ∏ m ∈ Icc (M + 1) k, (1 + 2 * (‖x‖ ^ 2 / (m : ℝ) ^ 2)) ≤
          Real.exp (4 * ‖x‖ ^ 2) := by
        refine (Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity).trans (Real.exp_le_exp.mpr ?_)
        have hsum_le : ∑ m ∈ Icc (M + 1) k, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 :=
          (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega))
            fun _ _ _ ↦ by positivity).trans (sum_one_div_sq_le_two k)
        calc ∑ m ∈ Icc (M + 1) k, 2 * (‖x‖ ^ 2 / (m : ℝ) ^ 2)
            = (2 * ‖x‖ ^ 2) * ∑ m ∈ Icc (M + 1) k, (1 : ℝ) / (m : ℝ) ^ 2 := by
              rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 4 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      calc Real.exp (-4 * ‖x‖ ^ 2) = (Real.exp (4 * ‖x‖ ^ 2))⁻¹ := by rw [← Real.exp_neg]; ring_nf
        _ ≤ (∏ m ∈ Icc (M + 1) k, (1 + 2 * (‖x‖ ^ 2 / (m : ℝ) ^ 2)))⁻¹ :=
            inv_anti₀ (prod_pos fun _ _ ↦ by positivity) hprod_ub
        _ = ∏ m ∈ Icc (M + 1) k, (1 + 2 * (‖x‖ ^ 2 / (m : ℝ) ^ 2))⁻¹ := by rw [prod_inv_distrib]
        _ ≤ ∏ m ∈ Icc (M + 1) k, ‖1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2‖ :=
            prod_le_prod₀ (fun _ _ ↦ by positivity) hinv_le
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- The Bailey--Borwein--Bradley identity (`qKLgf.tex` lines 85–89) for all non-integer $x \in
\mathbb{C}$ ($\forall m \ge 1, m^2 - x^2 \ne 0$):
$\sum_{k=1}^\infty \frac{1}{k^2 - x^2} = \sum_{k=1}^\infty \frac{3}{k^2 \binom{2k}{k}}
\cdot \frac{\prod_{m=1}^{k-1} (1 - 4 x^2 / m^2)}{\prod_{m=1}^k (1 - x^2 / m^2)}$. -/
theorem tsum_bbb (x : ℂ) (hx : ∀ m : ℕ, 1 ≤ m → (m : ℂ) ^ 2 - x ^ 2 ≠ 0) :
    ∑' k : ℕ, bbbLHS x k = ∑' k : ℕ, bbbRHS x k := by
  obtain ⟨q₀, c_lhs, c_den, hq₀_ge, hq₀_lt, hc_lhs, hc_den, hlb_lhs, hlb_den⟩ :=
    exists_uniform_den_lb_bbb x hx
  have hIoo : ∀ᶠ q : ℝ in 𝓝[<] 1, q ∈ Set.Ico q₀ 1 :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT hq₀_lt) fun _ hq ↦ ⟨hq.1.le, hq.2⟩
  have hq_nonpole : ∀ q : ℝ, q₀ ≤ q → q < 1 →
      ∀ m : ℕ, 1 ≤ m → qInt (q : ℂ) m ^ 2 - x ^ 2 * (q : ℂ) ^ (2 * m) ≠ 0 := by
    intro q hq_ge hq_lt m hm
    have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hq₀_ge.trans hq_ge)
    have hqInt_pos : 0 < qInt q m := QCalculus.qInt_pos hq0 hm
    have hqInt_ne : qInt (q : ℂ) m ≠ 0 := by
      rw [qInt_ofReal_eq]
      exact Complex.ofReal_ne_zero.mpr hqInt_pos.ne'
    have hrat_ne : 1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2 ≠ 0 :=
      norm_pos_iff.mp (hc_lhs.trans_le (hlb_lhs q hq_ge hq_lt m hm))
    intro h0
    apply hrat_ne
    have hfac : qInt (q : ℂ) m ^ 2 - x ^ 2 * (q : ℂ) ^ (2 * m) =
        qInt (q : ℂ) m ^ 2 * (1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2) := by
      field_simp [hqInt_ne]
    rw [hfac, mul_eq_zero] at h0
    exact h0.resolve_left (pow_ne_zero 2 hqInt_ne)
  have hq_eq : ∀ᶠ q : ℝ in 𝓝[<] 1,
      ∑' k : ℕ, qEvenZetaLHS (q : ℂ) x k = ∑' k : ℕ, qEvenZetaRHS (q : ℂ) x k := by
    filter_upwards [hIoo] with q hq
    have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hq₀_ge.trans hq.1)
    have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0]; exact hq.2
    exact tsum_qEvenZeta hq_norm (hq_nonpole q hq.1 hq.2)
  have hL_term : ∀ k : ℕ,
      Tendsto (fun q : ℝ ↦ qEvenZetaLHS (q : ℂ) x k) (𝓝[<] 1) (𝓝 (bbbLHS x k)) :=
    fun k ↦ by
      cases k with
      | zero => simp
      | succ k =>
        rw [bbbLHS_succ]
        simp_rw [qEvenZetaLHS_succ]
        have hq_c : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
        have hnum : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ (k + 1)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
          simpa only [one_pow] using hq_c.pow (k + 1)
        have hden : Tendsto
            (fun q : ℝ ↦ qInt (q : ℂ) (k + 1) ^ 2 - x ^ 2 * (q : ℂ) ^ (2 * (k + 1)))
            (𝓝[<] 1) (𝓝 (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
          simpa only [one_pow, mul_one] using
            ((QCalculus.tendsto_qInt_nhdsLT_one (k + 1)).pow 2).sub
              (tendsto_const_nhds.mul (hq_c.pow (2 * (k + 1))))
        exact hnum.div hden (hx (k + 1) (Nat.succ_pos k))
  have hL_dom_sum :
      Summable fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (16 / c_lhs) / (k : ℝ) ^ 2 := by
    have hs : Summable fun k : ℕ ↦ (16 / c_lhs) / (k : ℝ) ^ 2 :=
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left (16 / c_lhs) |>.congr
        fun k ↦ by rw [← div_eq_mul_inv]
    exact hs.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ by
      split_ifs <;> [positivity; exact le_rfl]
  have hL_lim : Tendsto (fun q : ℝ ↦ ∑' k : ℕ, qEvenZetaLHS (q : ℂ) x k)
      (𝓝[<] 1) (𝓝 (∑' k : ℕ, bbbLHS x k)) := by
    refine tendsto_tsum_of_dominated_convergence hL_dom_sum hL_term ?_
    filter_upwards [hIoo] with q hq k
    have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hq₀_ge.trans hq.1)
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, qEvenZetaLHS_succ]
      have hqInt_pos : 0 < qInt q (k + 1) := QCalculus.qInt_pos hq0 (Nat.succ_pos k)
      have hqInt_ne : qInt (q : ℂ) (k + 1) ≠ 0 := by
        rw [qInt_ofReal_eq]
        exact Complex.ofReal_ne_zero.mpr hqInt_pos.ne'
      have hfac : qInt (q : ℂ) (k + 1) ^ 2 - x ^ 2 * (q : ℂ) ^ (2 * (k + 1)) =
          qInt (q : ℂ) (k + 1) ^ 2 *
            (1 - x ^ 2 * (q : ℂ) ^ (2 * (k + 1)) / qInt (q : ℂ) (k + 1) ^ 2) := by
        field_simp [hqInt_ne]
      rw [hfac, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg hq0,
        norm_qInt_ofReal_eq hq0 (k + 1)]
      have hpow_le : q ^ (k + 1) / qInt q (k + 1) ^ 2 ≤ 16 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
        (pow_div_qInt_pow_le hq0 hq.2.le (Nat.succ_pos k) (by decide : 1 ≤ 2)).trans_eq
          (by norm_num)
      have hrat_lb := hlb_lhs q hq.1 hq.2 (k + 1) (Nat.succ_pos k)
      calc q ^ (k + 1) / (qInt q (k + 1) ^ 2 *
              ‖1 - x ^ 2 * (q : ℂ) ^ (2 * (k + 1)) / qInt (q : ℂ) (k + 1) ^ 2‖)
          = (q ^ (k + 1) / qInt q (k + 1) ^ 2) /
              ‖1 - x ^ 2 * (q : ℂ) ^ (2 * (k + 1)) / qInt (q : ℂ) (k + 1) ^ 2‖ := by ring
        _ ≤ (16 / ((k + 1 : ℕ) : ℝ) ^ 2) / c_lhs :=
            div_le_div₀ (by positivity) hpow_le hc_lhs hrat_lb
        _ = (16 / c_lhs) / ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hR_term : ∀ k : ℕ,
      Tendsto (fun q : ℝ ↦ qEvenZetaRHS (q : ℂ) x k) (𝓝[<] 1) (𝓝 (bbbRHS x k)) :=
    fun k ↦ by
      cases k with
      | zero => simp
      | succ k =>
        rw [bbbRHS_succ]
        simp_rw [qEvenZetaRHS_succ]
        have hq_c : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
        have h1 : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ ((k + 1) ^ 2) * (1 + 2 * (q : ℂ) ^ (k + 1)))
            (𝓝[<] 1) (𝓝 (3 : ℂ)) := by
          have h := (hq_c.pow ((k + 1) ^ 2)).mul
            ((tendsto_const_nhds (x := (1 : ℂ))).add
              ((tendsto_const_nhds (x := (2 : ℂ))).mul (hq_c.pow (k + 1))))
          norm_num at h
          exact h
        have h2 : Tendsto
            (fun q : ℝ ↦ qInt (q : ℂ) (k + 1) ^ 2 * qBinom (q : ℂ) (2 * (k + 1)) (k + 1))
            (𝓝[<] 1) (𝓝 (((k + 1 : ℕ) : ℂ) ^ 2 * ((2 * (k + 1)).choose (k + 1) : ℂ))) :=
          ((QCalculus.tendsto_qInt_nhdsLT_one (k + 1)).pow 2).mul
            (QCalculus.tendsto_qBinom_nhdsLT_one (2 * (k + 1)) (k + 1))
        have h2_ne : ((k + 1 : ℕ) : ℂ) ^ 2 * ((2 * (k + 1)).choose (k + 1) : ℂ) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
            (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
        have h3 : Tendsto (fun q : ℝ ↦ ∏ m ∈ Icc 1 k,
              (1 - x ^ 2 * (1 + (q : ℂ) ^ m) ^ 2 / qInt (q : ℂ) m ^ 2))
            (𝓝[<] 1) (𝓝 (∏ m ∈ Icc 1 k, (1 - 4 * x ^ 2 / (m : ℂ) ^ 2))) := by
          refine tendsto_finsetProd _ fun m hm ↦ ?_
          have hm1 := (mem_Icc.mp hm).1
          have hm_ne : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
          have hnum := (tendsto_const_nhds (x := x ^ 2)).mul
            (((tendsto_const_nhds (x := (1 : ℂ))).add (hq_c.pow m)).pow 2)
          have hlim := (tendsto_const_nhds (x := (1 : ℂ))).sub
            (hnum.div ((QCalculus.tendsto_qInt_nhdsLT_one m).pow 2) hm_ne)
          norm_num at hlim
          rwa [mul_comm (x ^ 2) 4] at hlim
        have h4 : Tendsto (fun q : ℝ ↦ ∏ m ∈ Icc 1 (k + 1),
              (1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2))
            (𝓝[<] 1) (𝓝 (∏ m ∈ Icc 1 (k + 1), (1 - x ^ 2 / (m : ℂ) ^ 2))) := by
          refine tendsto_finsetProd _ fun m hm ↦ ?_
          have hm1 := (mem_Icc.mp hm).1
          have hm_ne : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
          have hnum := (tendsto_const_nhds (x := x ^ 2)).mul (hq_c.pow (2 * m))
          have hlim := (tendsto_const_nhds (x := (1 : ℂ))).sub
            (hnum.div ((QCalculus.tendsto_qInt_nhdsLT_one m).pow 2) hm_ne)
          simpa using hlim
        have h4_ne : (∏ m ∈ Icc 1 (k + 1), (1 - x ^ 2 / (m : ℂ) ^ 2)) ≠ 0 :=
          prod_ne_zero_iff.mpr fun m hm h0 ↦ by
            have hm_ne : (m : ℂ) ^ 2 ≠ 0 :=
              pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hm).1; omega))
            have hmul := congrArg ((m : ℂ) ^ 2 * ·) h0
            rw [mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hm_ne] at hmul
            exact hx m (mem_Icc.mp hm).1 hmul
        exact ((h1.div h2 h2_ne).mul h3).div h4 h4_ne
  let A_num : ℝ := 64 * ‖x‖ ^ 2
  let C_dom : ℝ := (3 / c_den) * Real.exp (2 * A_num + 2 * A_num ^ 2 + A_num)
  have hR_dom_sum : Summable fun k : ℕ ↦ C_dom / ((2 * k).choose k : ℝ) :=
    summable_one_div_two_mul_choose.mul_left C_dom |>.congr fun k ↦ by rw [mul_one_div]
  have hR_lim : Tendsto (fun q : ℝ ↦ ∑' k : ℕ, qEvenZetaRHS (q : ℂ) x k)
      (𝓝[<] 1) (𝓝 (∑' k : ℕ, bbbRHS x k)) := by
    refine tendsto_tsum_of_dominated_convergence hR_dom_sum hR_term ?_
    filter_upwards [hIoo] with q hq k
    have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hq₀_ge.trans hq.1)
    cases k with
    | zero => rw [qEvenZetaRHS_zero, norm_zero]; positivity
    | succ k =>
      simp only [qEvenZetaRHS_succ, norm_div, norm_mul, norm_pow]
      have hqInt_ge1 : 1 ≤ qInt q (k + 1) := one_le_qInt_succ hq0 k
      have hqBin_pos : 0 < qBinom q (2 * (k + 1)) (k + 1) :=
        qBinom_pos_of_le hq0 (by omega)
      have hqInt_c : ‖qInt (q : ℂ) (k + 1)‖ = qInt q (k + 1) :=
        norm_qInt_ofReal_eq hq0 (k + 1)
      have hqBin_c :
          ‖qBinom (q : ℂ) (2 * (k + 1)) (k + 1)‖ = qBinom q (2 * (k + 1)) (k + 1) := by
        have hb_eq : qBinom (q : ℂ) (2 * (k + 1)) (k + 1) =
            ((qBinom q (2 * (k + 1)) (k + 1) : ℝ) : ℂ) :=
          (map_qBinom Complex.ofRealHom q (2 * (k + 1)) (k + 1)).symm
        rw [hb_eq, Complex.norm_of_nonneg hqBin_pos.le]
      have hsq_split : ∀ j : ℕ, (j + 1) ^ 2 = (j + 2).choose 2 + (j + 1).choose 2 := fun j ↦ by
        induction j with
        | zero => decide
        | succ n ih =>
          rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]
          have hch1 : (n + 3).choose 2 = (n + 2) + (n + 2).choose 2 := by
            simpa [Nat.choose_one_right] using Nat.choose_succ_succ (n + 2) 1
          have hch2 : (n + 2).choose 2 = (n + 1) + (n + 1).choose 2 := by
            simpa [Nat.choose_one_right] using Nat.choose_succ_succ (n + 1) 1
          have hsq_step : (n + 2) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
          omega
      have hq_norm_pow : ‖(q : ℂ)‖ ^ ((k + 1) ^ 2) =
          q ^ (k + 2).choose 2 * q ^ (k + 1).choose 2 := by
        rw [Complex.norm_of_nonneg hq0, hsq_split k, pow_add]
      have h12q : ‖1 + 2 * (q : ℂ) ^ (k + 1)‖ ≤ 3 := by
        calc ‖1 + 2 * (q : ℂ) ^ (k + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖2 * (q : ℂ) ^ (k + 1)‖ := norm_add_le _ _
          _ = 1 + 2 * q ^ (k + 1) := by
              rw [norm_one, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_of_nonneg hq0]
          _ ≤ 1 + 2 * 1 := by gcongr; exact pow_le_one₀ hq0 hq.2.le
          _ = 3 := by norm_num
      have hbin_le : q ^ (k + 2).choose 2 / qBinom q (2 * (k + 1)) (k + 1) ≤
          1 / ((2 * (k + 1)).choose (k + 1) : ℝ) :=
        pow_choose_div_qBinom_le hq0 hq.2.le (k + 1)
      have hprod_num : ‖∏ m ∈ Icc 1 k, (1 - x ^ 2 * (1 + (q : ℂ) ^ m) ^ 2 / qInt (q : ℂ) m ^ 2)‖ ≤
          Real.exp (2 * A_num + A_num * ((k : ℝ) + 1) * (1 - q) ^ 2) := by
        rw [norm_prod]
        calc ∏ m ∈ Icc 1 k, ‖1 - x ^ 2 * (1 + (q : ℂ) ^ m) ^ 2 / qInt (q : ℂ) m ^ 2‖
            ≤ ∏ m ∈ Icc 1 k, (1 + (A_num / (m : ℝ) ^ 2 + A_num * (1 - q) ^ 2)) := by
              refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m hm ↦ ?_
              have hm1 := (mem_Icc.mp hm).1
              have hq_le1 : ‖(q : ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg hq0]; exact hq.2.le
              have h1qm : ‖1 + (q : ℂ) ^ m‖ ≤ 2 := norm_one_add_q_pow_le hq_le1 m
              have hqInt_mc : ‖qInt (q : ℂ) m‖ = qInt q m := norm_qInt_ofReal_eq hq0 m
              have hqInt_m_pos : 0 < qInt q m := QCalculus.qInt_pos hq0 hm1
              have hinv_m : 1 / qInt q m ^ 2 ≤ 16 * ((1 : ℝ) / (m : ℝ) ^ 2 + (1 - q) ^ 2) := by
                have h1 := inv_qInt_le_four_max hq0 hq.2 hm1
                have h2 : max (1 / (m : ℝ)) (1 - q) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 + (1 - q) ^ 2 := by
                  rcases le_total (1 / (m : ℝ)) (1 - q) with hle | hge <;>
                    [rw [max_eq_right hle]; rw [max_eq_left hge]] <;>
                    nlinarith [sq_nonneg (1 / (m : ℝ)), sq_nonneg (1 - q)]
                rw [← one_div_pow, ← one_div_pow (m : ℝ) 2]
                exact ((pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)).trans
                  (mul_le_mul_of_nonneg_left h2 (by norm_num))
              calc ‖1 - x ^ 2 * (1 + (q : ℂ) ^ m) ^ 2 / qInt (q : ℂ) m ^ 2‖
                  ≤ ‖(1 : ℂ)‖ + ‖x ^ 2 * (1 + (q : ℂ) ^ m) ^ 2 / qInt (q : ℂ) m ^ 2‖ :=
                    norm_sub_le _ _
                _ = 1 + ‖x‖ ^ 2 * ‖1 + (q : ℂ) ^ m‖ ^ 2 * (1 / qInt q m ^ 2) := by
                    rw [norm_one, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, hqInt_mc,
                      div_eq_mul_one_div]
                _ ≤ 1 + ‖x‖ ^ 2 * 2 ^ 2 * (16 * ((1 : ℝ) / (m : ℝ) ^ 2 + (1 - q) ^ 2)) := by gcongr
                _ = 1 + (A_num / (m : ℝ) ^ 2 + A_num * (1 - q) ^ 2) := by dsimp only [A_num]; ring
          _ ≤ Real.exp (∑ m ∈ Icc 1 k, (A_num / (m : ℝ) ^ 2 + A_num * (1 - q) ^ 2)) :=
              Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity
          _ ≤ Real.exp (2 * A_num + A_num * ((k : ℝ) + 1) * (1 - q) ^ 2) := by
              refine Real.exp_le_exp.mpr ?_
              rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
              have hsum1 : ∑ m ∈ Icc 1 k, A_num / (m : ℝ) ^ 2 ≤ 2 * A_num := by
                rw [show (∑ m ∈ Icc 1 k, A_num / (m : ℝ) ^ 2) =
                  A_num * ∑ m ∈ Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 2 by
                    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
                nlinarith [sum_one_div_sq_le_two k, show 0 ≤ A_num by positivity]
              nlinarith [show 0 ≤ A_num * (1 - q) ^ 2 by positivity]
      have hq_exp_le : q ^ (k + 1).choose 2 ≤ Real.exp (-(1 - q) * ((k + 1) * k / 2 : ℝ)) := by
        have hq_le_exp : q ≤ Real.exp (-(1 - q)) := by
          simpa [show 1 + -(1 - q) = q by ring] using Real.add_one_le_exp (-(1 - q))
        refine ((pow_le_pow_left₀ hq0 hq_le_exp _).trans_eq (Real.exp_nat_mul _ _).symm).trans_eq ?_
        congr 1
        have hnat : 2 * (k + 1).choose 2 = (k + 1) * k := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1) k]
          exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
        have h2 : (2 * ((k + 1).choose 2 : ℝ)) = ((k : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hnat
        linear_combination -(1 - q) * h2 / 2
      have hcomb_exp : q ^ (k + 1).choose 2 *
            Real.exp (2 * A_num + A_num * ((k : ℝ) + 1) * (1 - q) ^ 2) ≤
          Real.exp (2 * A_num + 2 * A_num ^ 2 + A_num) := by
        refine ((mul_le_mul_of_nonneg_right hq_exp_le (Real.exp_pos _).le).trans_eq
          (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr ?_)
        have hu_le : 1 - q ≤ 1 := by linarith
        have hu_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq.2.le
        by_cases hkA : 2 * A_num * (1 - q) ≤ (k : ℝ)
        · have hnonpos : A_num * ((k : ℝ) + 1) * (1 - q) ^ 2 -
              (1 - q) * ((k + 1) * k / 2 : ℝ) ≤ 0 := by
            rw [show A_num * ((k : ℝ) + 1) * (1 - q) ^ 2 - (1 - q) * ((k + 1) * k / 2 : ℝ) =
                ((k : ℝ) + 1) * (1 - q) * (2 * A_num * (1 - q) - (k : ℝ)) / 2 by ring]
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hu_nn) (by linarith))
              two_pos.le
          linarith [show 0 ≤ 2 * A_num ^ 2 + A_num by positivity]
        · have hk1_lt : (k : ℝ) + 1 ≤ 2 * A_num + 1 := by
            nlinarith [lt_of_not_ge hkA, show 0 ≤ A_num by positivity]
          have h1 : A_num * ((k : ℝ) + 1) * (1 - q) ^ 2 ≤ A_num * (2 * A_num + 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk1_lt (by positivity))
              (pow_le_one₀ hu_nn hu_le) (by positivity) (by positivity)
          linarith [show 0 ≤ (1 - q) * ((k + 1) * k / 2 : ℝ) by positivity]
      have hqInt_sq1 : 1 ≤ qInt q (k + 1) ^ 2 := one_le_pow₀ hqInt_ge1
      have hden_prod := hlb_den q hq.1 hq.2 (k + 1)
      calc (‖(q : ℂ)‖ ^ ((k + 1) ^ 2) * ‖1 + 2 * (q : ℂ) ^ (k + 1)‖ /
              (‖qInt (q : ℂ) (k + 1)‖ ^ 2 * ‖qBinom (q : ℂ) (2 * (k + 1)) (k + 1)‖)) *
            ‖∏ m ∈ Icc 1 k, (1 - x ^ 2 * (1 + (q : ℂ) ^ m) ^ 2 / qInt (q : ℂ) m ^ 2)‖ /
            ‖∏ m ∈ Icc 1 (k + 1), (1 - x ^ 2 * (q : ℂ) ^ (2 * m) / qInt (q : ℂ) m ^ 2)‖
          ≤ ((q ^ (k + 2).choose 2 * q ^ (k + 1).choose 2 * 3) /
                (1 * qBinom q (2 * (k + 1)) (k + 1))) *
              Real.exp (2 * A_num + A_num * ((k : ℝ) + 1) * (1 - q) ^ 2) / c_den := by
            rw [hq_norm_pow, hqInt_c, hqBin_c]
            refine div_le_div₀ (by positivity) (mul_le_mul (div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left h12q (by positivity)) (by positivity)
              (mul_le_mul_of_nonneg_right hqInt_sq1 hqBin_pos.le)) hprod_num (norm_nonneg _)
              (by positivity)) hc_den hden_prod
        _ = (3 / c_den) * (q ^ (k + 2).choose 2 / qBinom q (2 * (k + 1)) (k + 1)) *
              (q ^ (k + 1).choose 2 *
                Real.exp (2 * A_num + A_num * ((k : ℝ) + 1) * (1 - q) ^ 2)) := by ring
        _ ≤ (3 / c_den) * (1 / ((2 * (k + 1)).choose (k + 1) : ℝ)) *
              Real.exp (2 * A_num + 2 * A_num ^ 2 + A_num) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbin_le (by positivity)) hcomb_exp
              (by positivity) (by positivity)
        _ = C_dom / ((2 * (k + 1)).choose (k + 1) : ℝ) := by dsimp only [C_dom]; ring
  exact tendsto_nhds_unique hL_lim (hR_lim.congr' (Filter.Eventually.mono hq_eq fun _ h ↦ h.symm))

private lemma natCast_sq_sub_sq_ne_zero_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) {m : ℕ}
    (hm : 1 ≤ m) : (m : ℂ) ^ 2 - x ^ 2 ≠ 0 := fun h0 ↦ by
  have h2 := congrArg norm (sub_eq_zero.mp h0).symm
  rw [norm_pow, norm_pow, Complex.norm_natCast] at h2
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 m hm
  linarith [pow_lt_one₀ (norm_nonneg x) hx two_ne_zero]

/-- Generating function `HasSum` identification (`qKLgf.tex` lines 84–86) for `‖x‖ < 1`:
$\sum_{r=0}^\infty \zeta(2r + 2) x^{2r} = \sum_{k=1}^\infty \frac{1}{k^2 - x^2}$. -/
theorem hasSum_riemannZeta_even_pow {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun r : ℕ ↦ riemannZeta (2 * (r : ℂ) + 2) * x ^ (2 * r))
      (∑' k : ℕ, bbbLHS x k) := by
  let F : ℕ → ℕ → ℂ := fun k r ↦
    if k = 0 then 0 else x ^ (2 * r) / ((k : ℂ) ^ (2 * r + 2))
  have hF_col : ∀ k : ℕ, HasSum (F k) (bbbLHS x k) := fun k ↦ by
    cases k with
    | zero => simp [F, hasSum_zero]
    | succ k =>
      rw [bbbLHS_succ]
      have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hrat : ‖x ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2‖ < 1 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast Nat.one_le_pow 2 _ (Nat.succ_pos k)
        exact ((div_le_div_of_nonneg_left (sq_nonneg _) one_pos h1).trans_eq (div_one _)).trans_lt
          (pow_lt_one₀ (norm_nonneg x) hx two_ne_zero)
      have hgeom := (hasSum_geometric_of_norm_lt_one hrat).mul_left (1 / ((k + 1 : ℕ) : ℂ) ^ 2)
      have hne_sub := natCast_sq_sub_sq_ne_zero_of_norm_lt_one hx (Nat.succ_pos k)
      have hsum_val : 1 / ((k + 1 : ℕ) : ℂ) ^ 2 * (1 - x ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)⁻¹ =
          1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) := by field_simp [hk_ne, hne_sub]
      rw [hsum_val] at hgeom
      refine hgeom.congr_fun fun r ↦ ?_
      simp only [F, Nat.succ_ne_zero, ↓reduceIte]
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 2 r, pow_add]; field_simp [hk_ne]
  have hF_norm : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry F p‖) := by
    have hk_sum : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 := by
      simpa only [one_div] using (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    have hr_sum : Summable fun r : ℕ ↦ (‖x‖ ^ 2) ^ r :=
      summable_geometric_of_lt_one (sq_nonneg _) (pow_lt_one₀ (norm_nonneg x) hx two_ne_zero)
    refine (hk_sum.mul_of_nonneg hr_sum (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨k, r⟩ ↦ ?_
    dsimp only [Function.uncurry, F]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, norm_div, norm_pow, Complex.norm_natCast]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc ‖x‖ ^ (2 * r) / ((k + 1 : ℕ) : ℝ) ^ (2 * r + 2)
          ≤ ‖x‖ ^ (2 * r) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ hk1 (by omega))
        _ = 1 / ((k + 1 : ℕ) : ℝ) ^ 2 * (‖x‖ ^ 2) ^ r := by rw [pow_mul]; ring
  have hF_sum : Summable (Function.uncurry F) := hF_norm.of_norm
  have hF_row : ∀ r : ℕ,
      HasSum (fun k : ℕ ↦ F k r) (riemannZeta (2 * (r : ℂ) + 2) * x ^ (2 * r)) := fun r ↦ by
    have hs : 1 < (2 * (r : ℂ) + 2).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hexp_cast : (2 * (r : ℂ) + 2) = ((2 * r + 2 : ℕ) : ℂ) := by push_cast; ring
    have hrow_eq : (fun k : ℕ ↦ F (k + 1) r) =
        fun k : ℕ ↦ (1 / (((k : ℂ) + 1) ^ (2 * (r : ℂ) + 2))) * x ^ (2 * r) := by
      ext k; rw [hexp_cast, Complex.cpow_natCast]
      simp only [F, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
    have hs1 : Summable fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (2 * (r : ℂ) + 2) := by
      refine ((Real.summable_nat_pow_inv (p := 2 * r + 2)).mpr (by omega)).comp_injective
        (add_left_injective 1) |>.of_norm_bounded fun n ↦ ?_
      rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.succ_pos n), hexp_cast,
        Complex.natCast_re, Real.rpow_natCast, Function.comp_apply, one_div]
    rw [← hasSum_nat_add_iff' 1]
    simpa only [Finset.sum_range_one, F, ↓reduceIte, sub_zero, hrow_eq,
      zeta_eq_tsum_one_div_nat_add_one_cpow hs] using hs1.hasSum.mul_right (x ^ (2 * r))
  have hcomm := hF_sum.tsum_comm' (fun k ↦ (hF_col k).summable) fun r ↦ (hF_row r).summable
  rw [← (tsum_congr fun k ↦ (hF_col k).tsum_eq), ← hcomm]
  exact hF_sum.prod_symm.prod.hasSum.congr_fun fun r ↦ (hF_row r).tsum_eq.symm

/-- Equality of the even-zeta power series with the Bailey--Borwein--Bradley accelerated series
(`qKLgf.tex` lines 84–89) for `‖x‖ < 1`:
$\sum_{r=0}^\infty \zeta(2r + 2) x^{2r} = \sum_{k=1}^\infty \frac{3}{k^2 \binom{2k}{k}}
\cdot \frac{\prod_{m=1}^{k-1}(1 - 4 x^2 / m^2)}{\prod_{m=1}^k(1 - x^2 / m^2)}$. -/
theorem tsum_riemannZeta_even_pow_eq_bbb {x : ℂ} (hx : ‖x‖ < 1) :
    ∑' r : ℕ, riemannZeta (2 * (r : ℂ) + 2) * x ^ (2 * r) = ∑' k : ℕ, bbbRHS x k := by
  rw [(hasSum_riemannZeta_even_pow hx).tsum_eq,
    tsum_bbb x fun _ hm ↦ natCast_sq_sub_sq_ne_zero_of_norm_lt_one hx hm]

end BaileyBorweinBradley

section Witnesses

/-- Non-vacuity benchmark for `Papers.arxiv_2511_18034.tsum_qEvenZeta` at $q = 1 / 2$ and
$x = 1 / 3$ over `ℝ`: both sides agree and the sum strictly exceeds $1 / 2$. -/
theorem qEvenZeta_half_third_witness :
    ∑' k : ℕ, qEvenZetaLHS (1 / 2 : ℝ) (1 / 3 : ℝ) k =
        ∑' k : ℕ, qEvenZetaRHS (1 / 2 : ℝ) (1 / 3 : ℝ) k ∧
      1 / 2 < ∑' k : ℕ, qEvenZetaLHS (1 / 2 : ℝ) (1 / 3 : ℝ) k := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hden_pos : ∀ m : ℕ, 1 ≤ m →
      0 < qInt (1 / 2 : ℝ) m ^ 2 - (1 / 3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 * m) := fun m hm ↦ by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hge : (1 : ℝ) ≤ qInt (1 / 2 : ℝ) (m' + 1) := one_le_qInt_succ (by norm_num) m'
    have hpow : (1 / 2 : ℝ) ^ (2 * (m' + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hx : ∀ m : ℕ, 1 ≤ m →
      qInt (1 / 2 : ℝ) m ^ 2 - (1 / 3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 * m) ≠ 0 :=
    fun m hm ↦ (hden_pos m hm).ne'
  have hs := summable_qEvenZetaLHS hq hx
  have hnn : ∀ k : ℕ, 0 ≤ qEvenZetaLHS (1 / 2 : ℝ) (1 / 3 : ℝ) k := fun k ↦ by
    cases k with
    | zero => simp
    | succ k => rw [qEvenZetaLHS_succ]; have := hden_pos (k + 1) (Nat.succ_pos k); positivity
  have h1 := hs.le_tsum 1 fun k _ ↦ hnn k
  have hval : 1 / 2 < qEvenZetaLHS (1 / 2 : ℝ) (1 / 3 : ℝ) 1 := by
    rw [qEvenZetaLHS_succ]; norm_num [qInt_succ]
  exact ⟨tsum_qEvenZeta hq hx, hval.trans_le h1⟩

/-- Non-vacuity benchmark for `Papers.arxiv_2511_18034.tsum_riemannZeta_even_pow_eq_bbb` and
`Papers.arxiv_2511_18034.tsum_bbb` at $x = 1 / 3 \in \mathbb{C}$. -/
theorem bbb_third_witness :
    ∑' r : ℕ, riemannZeta (2 * (r : ℂ) + 2) * (1 / 3 : ℂ) ^ (2 * r) =
        ∑' k : ℕ, bbbRHS (1 / 3 : ℂ) k ∧
      ∑' k : ℕ, bbbLHS (1 / 3 : ℂ) k = ∑' k : ℕ, bbbRHS (1 / 3 : ℂ) k := by
  have hx_lt : ‖(1 / 3 : ℂ)‖ < 1 := by norm_num
  exact ⟨tsum_riemannZeta_even_pow_eq_bbb hx_lt,
    tsum_bbb (1 / 3 : ℂ) fun _ hm ↦ natCast_sq_sub_sq_ne_zero_of_norm_lt_one hx_lt hm⟩

end Witnesses

end Papers.arxiv_2511_18034
