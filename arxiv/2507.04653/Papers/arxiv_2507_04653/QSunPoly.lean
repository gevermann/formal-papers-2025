module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin-Yue Li, Rong-Hua Wang, "$q$-Congruences
   for Z.-W. Sun's generalized polynomials $w^{(α)}_k(x)$", arXiv:2507.04653,
   https://arxiv.org/abs/2507.04653v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_04653/README.md.
-/

public import Papers.arxiv_2507_04653.Defs
public import Papers.arxiv_2507_04653.QLucas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The $q$-Analogue $w_k^{(\alpha)}(x; q)$, Lemma 2.2, and Lemma 2.4

This module formalizes the $q$-analogue $w_k^{(\alpha)}(x; q) \in (\mathbb{Z}[T, T^{-1}])[X]$ of
Z.-W. Sun's generalized polynomial $w_k^{(\alpha)}(x)$ in Li and Wang (`arXiv:2507.04653v1`), its
specialization to $w_k^{(\alpha)}(x)$ at $q = 1$, its negative-upper-index reformulation (Lemma 2.2,
repairing the printed `-` sign to `+` with explicit counterexamples at $\alpha = 1, k = 1$), the
auxiliary polynomial $B_{a, b, d}^{(\alpha)}(x; q)$, and the cyclotomic reduction congruences of
Lemma 2.4 together with their $q \mapsto q^2$ and shifted Section 4 variants, all proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_04653.qGenSunPoly`: the $q$-analogue $w_k^{(\alpha)}(x; q)$ in
  $(\mathbb{Z}[T, T^{-1}])[X]$, with $q = 1$ specialization `polyLaurEvalOne_qGenSunPoly`.
- `Papers.arxiv_2507_04653.laurentQBinom_add_self_right` and
  `Papers.arxiv_2507_04653.laurentQBinom_add_pred_right`: upper-negation reflections
  `\eqref{eq:k+j,j}` and `\eqref{eq:k+j,j-1}`.
- `Papers.arxiv_2507_04653.qGenSunPoly_eq_neg_upper_sum`,
  `Papers.arxiv_2507_04653.toLaurent_qGenSunPoly_eq_finsum`,
  `Papers.arxiv_2507_04653.qGenSunPoly_printed_minus_counterexample`, and
  `Papers.arxiv_2507_04653.toLaurent_qGenSunPoly_printed_minus_finsum_counterexample`: repaired
  Lemma 2.2 (`\eqref{eq:q-w(n,k)another form}`) in finite and two-sided infinite-sum forms, plus
  compiling counterexamples to the printed `-` sign at $\alpha = 1, k = 1$.
- `Papers.arxiv_2507_04653.qBPoly`, `Papers.arxiv_2507_04653.toLaurent_qBPoly_eq_finsum`,
  `Papers.arxiv_2507_04653.qGenSunPoly_mod_cyclotomic`,
  `Papers.arxiv_2507_04653.qGenSunPoly_reflect_mod_cyclotomic`: the auxiliary polynomial
  $B_{a, b, d}^{(\alpha)}(x; q)$ and Lemma 2.4, together with the
  $q \mapsto q^2$ and shifted Section 4 corollaries.

## Source correspondence

- `\label{eq:q-w(n,k)}` (`arXiv:2507.04653v1`): `qGenSunPoly`, `polyLaurEvalOne_qGenSunPoly`.
- `\label{eq:k+j,j}`, `\label{eq:q-w(n,k)another form}`:
  `laurentQBinom_add_self_right`, `laurentQBinom_add_pred_right`,
  `qGenSunPoly_eq_neg_upper_sum`, `toLaurent_qGenSunPoly_eq_finsum`,
  `qGenSunPoly_printed_minus_counterexample`,
  `toLaurent_qGenSunPoly_printed_minus_finsum_counterexample`.
- `\label{lem:w tongyu B}`: `qBPoly`, `toLaurent_qBPoly_eq_finsum`,
  `qGenSunPoly_mod_cyclotomic`, `qGenSunPoly_reflect_mod_cyclotomic`.
- `\label{eq:w_ad+b+1 tongyu B}`, `\label{eq:w_ad+d-2-b tongyu B}`:
  `qGenSunPoly_add_one_mod_cyclotomic`, `qGenSunPoly_reflect_sub_two_mod_cyclotomic`.

## Formalization Notes

- Section 2, Lemma 2.2, `\label{eq:q-w(n,k)another form}` (`arXiv:2507.04653v1`, lines 306–311)
  prints `-` instead of `+` inside the $\alpha$-th power; disproved at $\alpha = k = 1$ in both
  finite-sum and two-sided infinite-sum forms by `qGenSunPoly_printed_minus_counterexample` and
  `toLaurent_qGenSunPoly_printed_minus_finsum_counterexample`, and repaired in
  `qGenSunPoly_eq_neg_upper_sum` and `toLaurent_qGenSunPoly_eq_finsum`.
-/

@[expose] public section

namespace Papers.arxiv_2507_04653

open scoped Polynomial LaurentPolynomial

/-! ### 1. Definition of $w_k^{(\alpha)}(x; q)$ and specialization at $q = 1$ -/

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih]
    push_cast
    ring

private lemma choose_two_int_eq (m : ℕ) :
    (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) / 2 := by
  have h := two_mul_choose_two_int m
  omega

private lemma choose_succ_two_int (m : ℕ) :
    ((m + 1).choose 2 : ℤ) = (m.choose 2 : ℤ) + (m : ℤ) := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
  exact add_comm (m : ℤ) (m.choose 2 : ℤ)

/-- The $q$-analogue $w_k^{(\alpha)}(x; q) \in (\mathbb{Z}[T, T^{-1}])[X]$ of Z.-W. Sun's
generalized polynomial $w_k^{(\alpha)}(x)$, defined for all $\alpha, k \in \mathbb{N}$ (with
$w_0^{(\alpha)}(x; q) = 0$). -/
noncomputable def qGenSunPoly (α k : ℕ) : (ℤ[T;T⁻¹])[X] :=
  ∑ j ∈ Finset.Icc 1 k,
    Polynomial.C
      (LaurentPolynomial.T
          ((α : ℤ) * (((j + 1).choose 2 : ℤ) - ((k : ℤ) + 1) * ((j : ℤ) - 1))) *
        (laurentQBinom ((k : ℤ) - 1) ((j : ℤ) - 1) * laurentQBinom ((k + j : ℕ) : ℤ) (j : ℤ) -
          laurentQBinom (k : ℤ) (j : ℤ) * laurentQBinom ((k + j : ℕ) : ℤ) ((j : ℤ) - 1)) ^ α) *
      Polynomial.X ^ (j - 1)

/-- Explicit unfolding of `qGenSunPoly`. -/
lemma qGenSunPoly_def (α k : ℕ) :
    qGenSunPoly α k =
      ∑ j ∈ Finset.Icc 1 k,
        Polynomial.C
          (LaurentPolynomial.T
              ((α : ℤ) * (((j + 1).choose 2 : ℤ) - ((k : ℤ) + 1) * ((j : ℤ) - 1))) *
            (laurentQBinom ((k : ℤ) - 1) ((j : ℤ) - 1) * laurentQBinom ((k + j : ℕ) : ℤ) (j : ℤ) -
              laurentQBinom (k : ℤ) (j : ℤ) *
                laurentQBinom ((k + j : ℕ) : ℤ) ((j : ℤ) - 1)) ^ α) *
          Polynomial.X ^ (j - 1) := rfl

@[simp, grind =]
lemma qGenSunPoly_zero_right (α : ℕ) : qGenSunPoly α 0 = 0 := by
  simp [qGenSunPoly_def]

/-- Setting $q = 1$ in $w_k^{(\alpha)}(x; q)$ recovers Sun's generalized polynomial
$w_k^{(\alpha)}(x)$ in $\mathbb{Z}[X]$ for all $\alpha, k \in \mathbb{N}$. -/
@[simp, grind =]
theorem polyLaurEvalOne_qGenSunPoly (α k : ℕ) :
    polyLaurEvalOne (qGenSunPoly α k) = genSunPoly α k := by
  rw [qGenSunPoly_def, genSunPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hk1 : 1 ≤ k := hj1.trans hjk
  rw [map_mul, polyLaurEvalOne_C, map_pow, polyLaurEvalOne_X]
  congr 1
  congr 1
  rw [map_mul, TauCeti.laurentEval_T, one_zpow, Units.val_one, one_mul, map_pow, map_sub,
    map_mul, map_mul, laurentEval_one_laurentQBinom, laurentEval_one_laurentQBinom,
    laurentEval_one_laurentQBinom, laurentEval_one_laurentQBinom]
  congr 1
  have hk_sub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := (Nat.cast_sub hk1).symm
  have hj_sub : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := (Nat.cast_sub hj1).symm
  rw [hk_sub, hj_sub, intBinom_natCast_natCast, intBinom_natCast_natCast,
    intBinom_natCast_natCast, intBinom_natCast_natCast, sunNumber_of_pos hk1 hj1]

/-- Setting $q = 1$ in $w_k^{(\alpha)}(x; q^2)$ recovers $w_k^{(\alpha)}(x)$ in $\mathbb{Z}[X]$. -/
@[grind =]
theorem polyLaurEvalOne_polyLaurSubSq_qGenSunPoly (α k : ℕ) :
    polyLaurEvalOne (polyLaurSubSq (qGenSunPoly α k)) = genSunPoly α k := by
  rw [polyLaurEvalOne_polyLaurSubSq, polyLaurEvalOne_qGenSunPoly]

/-! ### 2. Upper-negation reflections and Lemma 2.2 -/

/-- Upper-negation reflection for all $k \in \mathbb{N}$ and $j \in \mathbb{Z}$:
$\begin{bmatrix} k + j \\ j \end{bmatrix}_q =
(-1)^j q^{k j + \binom{j + 1}{2}} \begin{bmatrix} -k - 1 \\ j \end{bmatrix}_q$. -/
theorem laurentQBinom_add_self_right (k : ℕ) (j : ℤ) :
    laurentQBinom ((k : ℤ) + j) j =
      ((Int.negOnePow j : ℤ) : ℤ[T;T⁻¹]) *
        LaurentPolynomial.T ((k : ℤ) * j + j * (j + 1) / 2) *
        laurentQBinom (-((k : ℤ) + 1)) j := by
  rcases lt_or_ge j 0 with hj | hj
  · rw [laurentQBinom_of_neg _ hj, laurentQBinom_of_neg _ hj, mul_zero]
  · obtain ⟨j₀, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hneg : -((k : ℤ) + 1) = Int.negSucc k := by rw [Int.negSucc_eq]
    have hkj : (k : ℤ) + (j₀ : ℤ) = ((k + j₀ : ℕ) : ℤ) := (Nat.cast_add k j₀).symm
    have hch : (j₀ : ℤ) * ((j₀ : ℤ) + 1) / 2 = ((j₀ + 1).choose 2 : ℤ) := by
      have h2 := two_mul_choose_two_int (j₀ + 1)
      push_cast at h2
      have hprod : ((j₀ : ℤ) + 1) * ((j₀ : ℤ) + 1 - 1) = (j₀ : ℤ) * ((j₀ : ℤ) + 1) := by ring
      rw [hprod] at h2
      omega
    rw [hkj, laurentQBinom_natCast_natCast, hneg, laurentQBinom_negSucc_natCast,
      Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one, hch]
    have hexp :
        ((k : ℤ) * (j₀ : ℤ) + ((j₀ + 1).choose 2 : ℤ)) +
          (-((k + 1 : ℕ) : ℤ) * (j₀ : ℤ) - (j₀.choose 2 : ℤ)) = 0 := by
      rw [choose_succ_two_int]
      push_cast
      ring
    have hsign : (-1 : ℤ[T;T⁻¹]) ^ j₀ * (-1 : ℤ[T;T⁻¹]) ^ j₀ = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hT0 :
        (LaurentPolynomial.T ((k : ℤ) * (j₀ : ℤ) + ((j₀ + 1).choose 2 : ℤ)) *
          LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ) * (j₀ : ℤ) - (j₀.choose 2 : ℤ)) : ℤ[T;T⁻¹]) =
        1 := by
      rw [← LaurentPolynomial.T_add, hexp, LaurentPolynomial.T_zero]
    symm
    calc
      (-1 : ℤ[T;T⁻¹]) ^ j₀ *
          LaurentPolynomial.T ((k : ℤ) * (j₀ : ℤ) + ((j₀ + 1).choose 2 : ℤ)) *
          ((-1 : ℤ[T;T⁻¹]) ^ j₀ *
            LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ) * (j₀ : ℤ) - (j₀.choose 2 : ℤ)) *
            (QAnalogue.polyQBinom ℤ (k + j₀) j₀).toLaurent)
        = ((-1 : ℤ[T;T⁻¹]) ^ j₀ * (-1 : ℤ[T;T⁻¹]) ^ j₀) *
            (LaurentPolynomial.T ((k : ℤ) * (j₀ : ℤ) + ((j₀ + 1).choose 2 : ℤ)) *
              LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ) * (j₀ : ℤ) - (j₀.choose 2 : ℤ))) *
            (QAnalogue.polyQBinom ℤ (k + j₀) j₀).toLaurent := by ring
      _ = (QAnalogue.polyQBinom ℤ (k + j₀) j₀).toLaurent := by
          rw [hsign, hT0, one_mul, one_mul]

/-- Natural-index upper-negation reflection for $\begin{bmatrix} k + j \\ j \end{bmatrix}_q$ using
`(j + 1).choose 2`. -/
theorem laurentQBinom_add_self_right_nat (k j : ℕ) :
    laurentQBinom ((k + j : ℕ) : ℤ) (j : ℤ) =
      (-1 : ℤ[T;T⁻¹]) ^ j *
        LaurentPolynomial.T ((k : ℤ) * (j : ℤ) + ((j + 1).choose 2 : ℤ)) *
        laurentQBinom (-((k : ℤ) + 1)) (j : ℤ) := by
  have h := laurentQBinom_add_self_right k (j : ℤ)
  have hch : (j : ℤ) * ((j : ℤ) + 1) / 2 = ((j + 1).choose 2 : ℤ) := by
    have h2 := two_mul_choose_two_int (j + 1)
    push_cast at h2
    have hprod : ((j : ℤ) + 1) * ((j : ℤ) + 1 - 1) = (j : ℤ) * ((j : ℤ) + 1) := by ring
    rw [hprod] at h2
    omega
  rwa [← Nat.cast_add, Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
    hch] at h

/-- Shifted upper-negation reflection for all $k \in \mathbb{N}$ and $j \in \mathbb{Z}$:
$\begin{bmatrix} k + j \\ j - 1 \end{bmatrix}_q =
(-1)^{j - 1} q^{(k + 1)(j - 1) + \binom{j}{2}} \begin{bmatrix} -k - 2 \\ j - 1 \end{bmatrix}_q$. -/
theorem laurentQBinom_add_pred_right (k : ℕ) (j : ℤ) :
    laurentQBinom ((k : ℤ) + j) (j - 1) =
      ((Int.negOnePow (j - 1) : ℤ) : ℤ[T;T⁻¹]) *
        LaurentPolynomial.T (((k : ℤ) + 1) * (j - 1) + j * (j - 1) / 2) *
        laurentQBinom (-((k : ℤ) + 2)) (j - 1) := by
  have h := laurentQBinom_add_self_right (k + 1) (j - 1)
  have h1 : ((k + 1 : ℕ) : ℤ) + (j - 1) = (k : ℤ) + j := by push_cast; ring
  have h2 : -(((k + 1 : ℕ) : ℤ) + 1) = -((k : ℤ) + 2) := by push_cast; ring
  have h3 : ((k + 1 : ℕ) : ℤ) * (j - 1) + (j - 1) * (j - 1 + 1) / 2 =
      ((k : ℤ) + 1) * (j - 1) + j * (j - 1) / 2 := by
    rw [Nat.cast_add, Nat.cast_one, sub_add_cancel, mul_comm (j - 1) j]
  rwa [h1, h2, h3] at h

/-- Natural-index upper-negation reflection for $\begin{bmatrix} k + j \\ j - 1 \end{bmatrix}_q$
when $j \ge 1$, using `j.choose 2`. -/
theorem laurentQBinom_add_pred_right_nat (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    laurentQBinom ((k + j : ℕ) : ℤ) ((j : ℤ) - 1) =
      (-1 : ℤ[T;T⁻¹]) ^ (j - 1) *
        LaurentPolynomial.T (((k : ℤ) + 1) * ((j : ℤ) - 1) + (j.choose 2 : ℤ)) *
        laurentQBinom (-((k : ℤ) + 2)) ((j : ℤ) - 1) := by
  have h := laurentQBinom_add_pred_right k (j : ℤ)
  have hj1 : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := (Nat.cast_sub hj).symm
  rw [← Nat.cast_add, ← choose_two_int_eq j] at h
  rw [hj1, Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one, ← hj1] at h
  exact h

/-- Repaired negative-upper-index formula for $w_k^{(\alpha)}(x; q)$ in $(\mathbb{Z}[T, T^{-1}])[X]$
(with `+` inside the $\alpha$-th power), valid for all $\alpha, k \in \mathbb{N}$. -/
theorem qGenSunPoly_eq_neg_upper_sum (α k : ℕ) :
    qGenSunPoly α k =
      ∑ j ∈ Finset.Icc 1 k,
        Polynomial.C
          ((-1 : ℤ[T;T⁻¹]) ^ (α * j) * LaurentPolynomial.T ((α : ℤ) * (j : ℤ) ^ 2) *
            (LaurentPolynomial.T ((k : ℤ) + 1) *
                laurentQBinom ((k : ℤ) - 1) ((j : ℤ) - 1) *
                laurentQBinom (-((k : ℤ) + 1)) (j : ℤ) +
              laurentQBinom (k : ℤ) (j : ℤ) *
                laurentQBinom (-((k : ℤ) + 2)) ((j : ℤ) - 1)) ^ α) *
          Polynomial.X ^ (j - 1) := by
  rw [qGenSunPoly_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  congr 1
  congr 1
  rw [laurentQBinom_add_self_right_nat, laurentQBinom_add_pred_right_nat k hj1]
  have hsign : (-1 : ℤ[T;T⁻¹]) ^ j = -((-1 : ℤ[T;T⁻¹]) ^ (j - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ, mul_neg, mul_one]
  have hexp1 :
      (k : ℤ) * (j : ℤ) + ((j + 1).choose 2 : ℤ) =
        (((k : ℤ) + 1) * ((j : ℤ) - 1) + (j.choose 2 : ℤ)) + ((k : ℤ) + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj1
    rw [choose_succ_two_int (1 + m)]
    push_cast
    ring
  have hinner :
      laurentQBinom ((k : ℤ) - 1) ((j : ℤ) - 1) *
          ((-1 : ℤ[T;T⁻¹]) ^ j *
            LaurentPolynomial.T ((k : ℤ) * (j : ℤ) + ((j + 1).choose 2 : ℤ)) *
            laurentQBinom (-((k : ℤ) + 1)) (j : ℤ)) -
        laurentQBinom (k : ℤ) (j : ℤ) *
          ((-1 : ℤ[T;T⁻¹]) ^ (j - 1) *
            LaurentPolynomial.T (((k : ℤ) + 1) * ((j : ℤ) - 1) + (j.choose 2 : ℤ)) *
            laurentQBinom (-((k : ℤ) + 2)) ((j : ℤ) - 1)) =
      (-1 : ℤ[T;T⁻¹]) ^ j *
        LaurentPolynomial.T (((k : ℤ) + 1) * ((j : ℤ) - 1) + (j.choose 2 : ℤ)) *
        (LaurentPolynomial.T ((k : ℤ) + 1) *
            laurentQBinom ((k : ℤ) - 1) ((j : ℤ) - 1) *
            laurentQBinom (-((k : ℤ) + 1)) (j : ℤ) +
          laurentQBinom (k : ℤ) (j : ℤ) *
            laurentQBinom (-((k : ℤ) + 2)) ((j : ℤ) - 1)) := by
    rw [hexp1, LaurentPolynomial.T_add, hsign]
    ring
  rw [hinner, mul_pow, mul_pow, ← pow_mul, mul_comm j α, LaurentPolynomial.T_pow]
  have hT_comb :
      (LaurentPolynomial.T ((α : ℤ) * (((j + 1).choose 2 : ℤ) - ((k : ℤ) + 1) * ((j : ℤ) - 1))) *
        LaurentPolynomial.T
          ((α : ℤ) * (((k : ℤ) + 1) * ((j : ℤ) - 1) + (j.choose 2 : ℤ))) : ℤ[T;T⁻¹]) =
      LaurentPolynomial.T ((α : ℤ) * (j : ℤ) ^ 2) := by
    rw [← LaurentPolynomial.T_add]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj1
    rw [choose_succ_two_int (1 + m)]
    have h2 := two_mul_choose_two_int (1 + m)
    push_cast at h2 ⊢
    linear_combination (α : ℤ) * h2
  calc
    LaurentPolynomial.T ((α : ℤ) * (((j + 1).choose 2 : ℤ) - ((k : ℤ) + 1) * ((j : ℤ) - 1))) *
        ((-1 : ℤ[T;T⁻¹]) ^ (α * j) *
          LaurentPolynomial.T ((α : ℤ) * (((k : ℤ) + 1) * ((j : ℤ) - 1) + (j.choose 2 : ℤ))) *
          (LaurentPolynomial.T ((k : ℤ) + 1) *
              laurentQBinom ((k : ℤ) - 1) ((j : ℤ) - 1) *
              laurentQBinom (-((k : ℤ) + 1)) (j : ℤ) +
            laurentQBinom (k : ℤ) (j : ℤ) *
              laurentQBinom (-((k : ℤ) + 2)) ((j : ℤ) - 1)) ^ α)
      = (-1 : ℤ[T;T⁻¹]) ^ (α * j) *
          (LaurentPolynomial.T
              ((α : ℤ) * (((j + 1).choose 2 : ℤ) - ((k : ℤ) + 1) * ((j : ℤ) - 1))) *
            LaurentPolynomial.T
              ((α : ℤ) * (((k : ℤ) + 1) * ((j : ℤ) - 1) + (j.choose 2 : ℤ)))) *
          (LaurentPolynomial.T ((k : ℤ) + 1) *
              laurentQBinom ((k : ℤ) - 1) ((j : ℤ) - 1) *
              laurentQBinom (-((k : ℤ) + 1)) (j : ℤ) +
            laurentQBinom (k : ℤ) (j : ℤ) *
              laurentQBinom (-((k : ℤ) + 2)) ((j : ℤ) - 1)) ^ α := by ring
    _ = _ := by rw [hT_comb]

/-- Two-sided infinite-sum representation (`-\infty < j < \infty`) of $w_k^{(\alpha)}(x; q)$ in
`LaurentPolynomial ℤ[T;T⁻¹]` (`(\mathbb{Z}[q, q^{-1}])[x, x^{-1}]`) with `+` inside the $\alpha$-th
power, valid for $k, \alpha \ge 1$. -/
theorem toLaurent_qGenSunPoly_eq_finsum {α k : ℕ} (hα : 1 ≤ α) (hk : 1 ≤ k) :
    (qGenSunPoly α k).toLaurent =
      ∑ᶠ j : ℤ,
        LaurentPolynomial.C
          (((Int.negOnePow ((α : ℤ) * j) : ℤ) : ℤ[T;T⁻¹]) *
            LaurentPolynomial.T ((α : ℤ) * j ^ 2) *
            (LaurentPolynomial.T ((k : ℤ) + 1) *
                laurentQBinom ((k : ℤ) - 1) (j - 1) *
                laurentQBinom (-((k : ℤ) + 1)) j +
              laurentQBinom (k : ℤ) j *
                laurentQBinom (-((k : ℤ) + 2)) (j - 1)) ^ α) *
          LaurentPolynomial.T (j - 1) := by
  let term : ℤ → LaurentPolynomial ℤ[T;T⁻¹] := fun j ↦
    LaurentPolynomial.C
      (((Int.negOnePow ((α : ℤ) * j) : ℤ) : ℤ[T;T⁻¹]) *
        LaurentPolynomial.T ((α : ℤ) * j ^ 2) *
        (LaurentPolynomial.T ((k : ℤ) + 1) *
            laurentQBinom ((k : ℤ) - 1) (j - 1) *
            laurentQBinom (-((k : ℤ) + 1)) j +
          laurentQBinom (k : ℤ) j *
            laurentQBinom (-((k : ℤ) + 2)) (j - 1)) ^ α) *
      LaurentPolynomial.T (j - 1)
  have hsupp : Function.support term ⊆ ((Finset.Icc (1 : ℤ) (k : ℤ)) : Set ℤ) := by
    intro j hj
    rw [Function.mem_support] at hj
    by_contra hnot
    rw [Finset.mem_coe, Finset.mem_Icc] at hnot
    have hzero : term j = 0 := by
      dsimp only [term]
      rcases lt_or_ge j 1 with hjlt | hjge
      · have hj1 : j - 1 < 0 := by omega
        rw [laurentQBinom_of_neg _ hj1, laurentQBinom_of_neg _ hj1,
          mul_zero, zero_mul, mul_zero, add_zero, zero_pow (by omega : α ≠ 0), mul_zero,
          map_zero, zero_mul]
      · have hjgt : (k : ℤ) < j := by omega
        have hk0 : 0 ≤ (k : ℤ) - 1 := by omega
        have hk0' : 0 ≤ (k : ℤ) := by omega
        rw [laurentQBinom_eq_zero_of_lt hk0 (by omega : (k : ℤ) - 1 < j - 1),
          laurentQBinom_eq_zero_of_lt hk0' hjgt,
          mul_zero, zero_mul, zero_mul, add_zero, zero_pow (by omega : α ≠ 0), mul_zero,
          map_zero, zero_mul]
    exact hj hzero
  change (qGenSunPoly α k).toLaurent = ∑ᶠ j : ℤ, term j
  rw [finsum_eq_sum_of_support_subset term hsupp, qGenSunPoly_eq_neg_upper_sum, map_sum]
  refine Finset.sum_bij (fun (j : ℕ) _ ↦ (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ _ j₂ _ h
    exact Int.ofNat.inj h
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    simp only [term, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
    congr 1
    · congr 1
      rw [← Nat.cast_mul, Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
    · rw [Nat.cast_sub hj1, Nat.cast_one]

/-- Evaluation $w_1^{(1)}(x; q) = q^2$ in $(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qGenSunPoly_one_one :
    qGenSunPoly 1 1 = Polynomial.C (LaurentPolynomial.T 2) := by
  rw [qGenSunPoly_def, Finset.Icc_self, Finset.sum_singleton]
  have hch : ((1 + 1).choose 2 : ℤ) = 1 := by decide
  have hqb21 : laurentQBinom 2 1 = 1 + LaurentPolynomial.T 1 := by
    have h := laurentQBinom_natCast_natCast 2 1
    norm_num at h
    rw [h, QAnalogue.polyQBinom_def, QAnalogue.qBinom_one_right, QAnalogue.qInt_succ,
      QAnalogue.qInt_succ, QAnalogue.qInt_zero, zero_add, pow_zero, pow_one, map_add, map_one,
      Polynomial.toLaurent_X]
  have hqb11 : laurentQBinom 1 1 = 1 := by
    have h := laurentQBinom_natCast_natCast 1 1
    norm_num at h
    rw [h, QAnalogue.polyQBinom_def, QAnalogue.qBinom_self, map_one]
  simp only [Nat.cast_one, sub_self, mul_zero, sub_zero, mul_one, hch, laurentQBinom_zero_right,
    one_mul, pow_one, Nat.sub_self, pow_zero, show ((1 + 1 : ℕ) : ℤ) = 2 by decide, hqb21, hqb11]
  congr 1
  rw [add_sub_cancel_left, ← LaurentPolynomial.T_add]
  norm_num

/-- Compiling counterexample to the negative-upper-index formula with a minus sign inside the
$\alpha$-th power at $\alpha = 1 \in \mathbb{Z}^+$ and $k = 1 \in \mathbb{Z}^+$: the printed
expression evaluates to $q^2 + 2q \ne q^2 = w_1^{(1)}(x; q)$. -/
theorem qGenSunPoly_printed_minus_counterexample :
    (∑ j ∈ Finset.Icc (1 : ℕ) 1,
      Polynomial.C
        ((-1 : ℤ[T;T⁻¹]) ^ (1 * j) * LaurentPolynomial.T ((1 : ℤ) * (j : ℤ) ^ 2) *
          (LaurentPolynomial.T ((1 : ℤ) + 1) *
              laurentQBinom ((1 : ℤ) - 1) ((j : ℤ) - 1) *
              laurentQBinom (-((1 : ℤ) + 1)) (j : ℤ) -
            laurentQBinom (1 : ℤ) (j : ℤ) *
              laurentQBinom (-((1 : ℤ) + 2)) ((j : ℤ) - 1)) ^ 1) *
        Polynomial.X ^ (j - 1) : (ℤ[T;T⁻¹])[X]) ≠ qGenSunPoly 1 1 := by
  rw [qGenSunPoly_one_one, Finset.Icc_self, Finset.sum_singleton]
  have hneg2 : laurentQBinom (-2) 1 =
      -(LaurentPolynomial.T (-2) * (1 + LaurentPolynomial.T 1)) := by
    have h := laurentQBinom_negSucc_natCast 1 1
    change laurentQBinom (-2) 1 = _ at h
    have hch : ((1 : ℕ).choose 2 : ℤ) = 0 := by decide
    have hp : (QAnalogue.polyQBinom ℤ 2 1).toLaurent = 1 + LaurentPolynomial.T 1 := by
      rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_one_right, QAnalogue.qInt_succ,
        QAnalogue.qInt_succ, QAnalogue.qInt_zero, zero_add, pow_zero, pow_one, map_add, map_one,
        Polynomial.toLaurent_X]
    have hexp : -((1 + 1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) - 0 = -2 := by norm_num
    rw [h, pow_one, hch, hexp, show 1 + 1 = 2 from rfl, hp]
    ring
  have hqb11 : laurentQBinom 1 1 = 1 := by
    have h := laurentQBinom_natCast_natCast 1 1
    norm_num at h
    rw [h, QAnalogue.polyQBinom_def, QAnalogue.qBinom_self, map_one]
  have hlhs :
      (-1 : ℤ[T;T⁻¹]) ^ (1 * 1) * LaurentPolynomial.T ((1 : ℤ) * ((1 : ℕ) : ℤ) ^ 2) *
        (LaurentPolynomial.T ((1 : ℤ) + 1) *
            laurentQBinom ((1 : ℤ) - 1) (((1 : ℕ) : ℤ) - 1) *
            laurentQBinom (-((1 : ℤ) + 1)) ((1 : ℕ) : ℤ) -
          laurentQBinom (1 : ℤ) ((1 : ℕ) : ℤ) *
            laurentQBinom (-((1 : ℤ) + 2)) (((1 : ℕ) : ℤ) - 1)) ^ 1 =
      LaurentPolynomial.T 2 + LaurentPolynomial.C 2 * LaurentPolynomial.T 1 := by
    simp only [Nat.cast_one, mul_one, pow_one, one_pow, sub_self, laurentQBinom_zero_right,
      show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num, hneg2, hqb11]
    have hT2 : (LaurentPolynomial.T 2 * LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) = 1 := by
      rw [← LaurentPolynomial.T_add]; norm_num
    have hT11 : (LaurentPolynomial.T 1 * LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) =
        LaurentPolynomial.T 2 := by
      rw [← LaurentPolynomial.T_add]; norm_num
    have hC2 : (LaurentPolynomial.C 2 : ℤ[T;T⁻¹]) = 1 + 1 := by
      rw [show (2 : ℤ) = 1 + 1 from rfl, map_add, map_one]
    rw [hC2]
    linear_combination LaurentPolynomial.T 1 * (1 + LaurentPolynomial.T 1) * hT2 + hT11
  rw [Nat.sub_self, pow_zero, mul_one, hlhs]
  intro heq
  have hc := congrArg (fun P : (ℤ[T;T⁻¹])[X] ↦ TauCeti.laurentEval (1 : ℤˣ) (P.coeff 0)) heq
  have h2 : TauCeti.laurentEval (1 : ℤˣ) (2 : ℤ[T;T⁻¹]) = 2 := by
    rw [show (2 : ℤ[T;T⁻¹]) = 1 + 1 by norm_num, map_add, map_one]
    norm_num
  simp [TauCeti.laurentEval_T, h2] at hc

/-- Compiling counterexample to the two-sided infinite-sum formula (`-\infty < j < \infty`) with a
minus sign inside the $\alpha$-th power at $\alpha = 1 \in \mathbb{Z}^+$ and
$k = 1 \in \mathbb{Z}^+$: all summands outside $j = 1$ vanish and the two-sided sum evaluates to
$q^2 + 2q \ne q^2 = w_1^{(1)}(x; q)$ in `LaurentPolynomial ℤ[T;T⁻¹]`. -/
theorem toLaurent_qGenSunPoly_printed_minus_finsum_counterexample :
    (∑ᶠ j : ℤ,
      LaurentPolynomial.C
        (((Int.negOnePow ((1 : ℤ) * j) : ℤ) : ℤ[T;T⁻¹]) *
          LaurentPolynomial.T ((1 : ℤ) * j ^ 2) *
          (LaurentPolynomial.T ((1 : ℤ) + 1) *
              laurentQBinom ((1 : ℤ) - 1) (j - 1) *
              laurentQBinom (-((1 : ℤ) + 1)) j -
            laurentQBinom (1 : ℤ) j *
              laurentQBinom (-((1 : ℤ) + 2)) (j - 1)) ^ 1) *
        LaurentPolynomial.T (j - 1)) ≠ (qGenSunPoly 1 1).toLaurent := by
  let term : ℤ → LaurentPolynomial ℤ[T;T⁻¹] := fun j ↦
    LaurentPolynomial.C
      (((Int.negOnePow ((1 : ℤ) * j) : ℤ) : ℤ[T;T⁻¹]) *
        LaurentPolynomial.T ((1 : ℤ) * j ^ 2) *
        (LaurentPolynomial.T ((1 : ℤ) + 1) *
            laurentQBinom ((1 : ℤ) - 1) (j - 1) *
            laurentQBinom (-((1 : ℤ) + 1)) j -
          laurentQBinom (1 : ℤ) j *
            laurentQBinom (-((1 : ℤ) + 2)) (j - 1)) ^ 1) *
      LaurentPolynomial.T (j - 1)
  have hsupp : Function.support term ⊆ ((Finset.Icc (1 : ℤ) (1 : ℤ)) : Set ℤ) := by
    intro j hj
    rw [Function.mem_support] at hj
    by_contra hnot
    rw [Finset.mem_coe, Finset.mem_Icc] at hnot
    have hzero : term j = 0 := by
      dsimp only [term]
      rcases lt_or_ge j 1 with hjlt | hjge
      · have hj1 : j - 1 < 0 := by omega
        rw [laurentQBinom_of_neg _ hj1, laurentQBinom_of_neg _ hj1,
          mul_zero, zero_mul, mul_zero, sub_zero, pow_one, mul_zero, map_zero, zero_mul]
      · have hjgt : (1 : ℤ) < j := by omega
        rw [laurentQBinom_eq_zero_of_lt (by omega) (by omega : (1 : ℤ) - 1 < j - 1),
          laurentQBinom_eq_zero_of_lt (by omega) hjgt,
          mul_zero, zero_mul, zero_mul, sub_zero, pow_one, mul_zero, map_zero, zero_mul]
    exact hj hzero
  change (∑ᶠ j : ℤ, term j) ≠ (qGenSunPoly 1 1).toLaurent
  rw [finsum_eq_sum_of_support_subset term hsupp, Finset.Icc_self, Finset.sum_singleton]
  have hterm1 :
      term 1 =
        (∑ j ∈ Finset.Icc (1 : ℕ) 1,
          Polynomial.C
            ((-1 : ℤ[T;T⁻¹]) ^ (1 * j) * LaurentPolynomial.T ((1 : ℤ) * (j : ℤ) ^ 2) *
              (LaurentPolynomial.T ((1 : ℤ) + 1) *
                  laurentQBinom ((1 : ℤ) - 1) ((j : ℤ) - 1) *
                  laurentQBinom (-((1 : ℤ) + 1)) (j : ℤ) -
                laurentQBinom (1 : ℤ) (j : ℤ) *
                  laurentQBinom (-((1 : ℤ) + 2)) ((j : ℤ) - 1)) ^ 1) *
            Polynomial.X ^ (j - 1) : (ℤ[T;T⁻¹])[X]).toLaurent := by
    rw [Finset.Icc_self, Finset.sum_singleton, map_mul, Polynomial.toLaurent_C, Nat.sub_self,
      pow_zero, map_one, mul_one]
    dsimp only [term]
    rw [sub_self, LaurentPolynomial.T_zero, mul_one, mul_one, mul_one, pow_one, Nat.cast_one,
      Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    simp only [sub_self, pow_one]
  rw [hterm1]
  intro heq
  exact qGenSunPoly_printed_minus_counterexample (Polynomial.toLaurent_injective heq)

/-! ### 3. Auxiliary polynomial $B_{a, b, d}^{(\alpha)}(x; q)$ and cyclotomic reduction -/

/-- The auxiliary polynomial $B_{a, b, d}^{(\alpha)}(x; q) \in (\mathbb{Z}[T, T^{-1}])[X]$ for
cyclotomic reduction of $w_k^{(\alpha)}(x; q)$ modulo $\Phi_d(q)$, defined for
$\alpha, a \in \mathbb{N}$, $b \in \mathbb{Z}$, and $d \in \mathbb{N}$. -/
noncomputable def qBPoly (α a : ℕ) (b : ℤ) (d : ℕ) : (ℤ[T;T⁻¹])[X] :=
  ∑ s ∈ Finset.range (a + 1),
    ∑ t ∈ Finset.Icc 1 (d - 1),
      Polynomial.C
        ((-1 : ℤ[T;T⁻¹]) ^ (α * (s * d + t)) *
          LaurentPolynomial.T ((α : ℤ) * (t : ℤ) ^ 2) *
          LaurentPolynomial.C ((a.choose s : ℤ) ^ α) *
          LaurentPolynomial.C ((Ring.choose (-(a : ℤ) - 1) s) ^ α) *
          (LaurentPolynomial.T (b + 1) *
              laurentQBinom (b - 1) ((t : ℤ) - 1) *
              laurentQBinom ((d : ℤ) - b - 1) (t : ℤ) +
            laurentQBinom b (t : ℤ) *
              laurentQBinom ((d : ℤ) - b - 2) ((t : ℤ) - 1)) ^ α) *
        Polynomial.X ^ (s * d + t - 1)

/-- Explicit unfolding of `qBPoly`. -/
lemma qBPoly_def (α a : ℕ) (b : ℤ) (d : ℕ) :
    qBPoly α a b d =
      ∑ s ∈ Finset.range (a + 1),
        ∑ t ∈ Finset.Icc 1 (d - 1),
          Polynomial.C
            ((-1 : ℤ[T;T⁻¹]) ^ (α * (s * d + t)) *
              LaurentPolynomial.T ((α : ℤ) * (t : ℤ) ^ 2) *
              LaurentPolynomial.C ((a.choose s : ℤ) ^ α) *
              LaurentPolynomial.C ((Ring.choose (-(a : ℤ) - 1) s) ^ α) *
              (LaurentPolynomial.T (b + 1) *
                  laurentQBinom (b - 1) ((t : ℤ) - 1) *
                  laurentQBinom ((d : ℤ) - b - 1) (t : ℤ) +
                laurentQBinom b (t : ℤ) *
                  laurentQBinom ((d : ℤ) - b - 2) ((t : ℤ) - 1)) ^ α) *
            Polynomial.X ^ (s * d + t - 1) := rfl

/-- Two-sided infinite-sum representation (`-\infty < s < \infty`) of $B_{a, b, d}^{(\alpha)}(x; q)$
in `LaurentPolynomial ℤ[T;T⁻¹]` for $\alpha \ge 1$. -/
theorem toLaurent_qBPoly_eq_finsum {α : ℕ} (hα : 1 ≤ α) (a : ℕ) (b : ℤ) (d : ℕ) :
    (qBPoly α a b d).toLaurent =
      ∑ᶠ s : ℤ,
        ∑ t ∈ Finset.Icc 1 (d - 1),
          LaurentPolynomial.C
            (((Int.negOnePow ((α : ℤ) * (s * (d : ℤ) + (t : ℤ))) : ℤ) : ℤ[T;T⁻¹]) *
              LaurentPolynomial.T ((α : ℤ) * (t : ℤ) ^ 2) *
              LaurentPolynomial.C ((intBinom (a : ℤ) s) ^ α) *
              LaurentPolynomial.C ((intBinom (-(a : ℤ) - 1) s) ^ α) *
              (LaurentPolynomial.T (b + 1) *
                  laurentQBinom (b - 1) ((t : ℤ) - 1) *
                  laurentQBinom ((d : ℤ) - b - 1) (t : ℤ) +
                laurentQBinom b (t : ℤ) *
                  laurentQBinom ((d : ℤ) - b - 2) ((t : ℤ) - 1)) ^ α) *
            LaurentPolynomial.T (s * (d : ℤ) + (t : ℤ) - 1) := by
  let row : ℤ → LaurentPolynomial ℤ[T;T⁻¹] := fun s ↦
    ∑ t ∈ Finset.Icc 1 (d - 1),
      LaurentPolynomial.C
        (((Int.negOnePow ((α : ℤ) * (s * (d : ℤ) + (t : ℤ))) : ℤ) : ℤ[T;T⁻¹]) *
          LaurentPolynomial.T ((α : ℤ) * (t : ℤ) ^ 2) *
          LaurentPolynomial.C ((intBinom (a : ℤ) s) ^ α) *
          LaurentPolynomial.C ((intBinom (-(a : ℤ) - 1) s) ^ α) *
          (LaurentPolynomial.T (b + 1) *
              laurentQBinom (b - 1) ((t : ℤ) - 1) *
              laurentQBinom ((d : ℤ) - b - 1) (t : ℤ) +
            laurentQBinom b (t : ℤ) *
              laurentQBinom ((d : ℤ) - b - 2) ((t : ℤ) - 1)) ^ α) *
        LaurentPolynomial.T (s * (d : ℤ) + (t : ℤ) - 1)
  have hsupp : Function.support row ⊆ ((Finset.Icc (0 : ℤ) (a : ℤ)) : Set ℤ) := by
    intro s hs
    rw [Function.mem_support] at hs
    by_contra hnot
    rw [Finset.mem_coe, Finset.mem_Icc] at hnot
    have hbin0 : intBinom (a : ℤ) s = 0 := by
      rcases lt_or_ge s 0 with hslt | hsge
      · exact intBinom_of_neg _ hslt
      · exact intBinom_natCast_eq_zero_of_gt a (by omega)
    have hrow0 : row s = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [hbin0, zero_pow (by omega : α ≠ 0), map_zero, mul_zero, zero_mul, zero_mul, map_zero,
        zero_mul]
    exact hs hrow0
  change (qBPoly α a b d).toLaurent = ∑ᶠ s : ℤ, row s
  rw [finsum_eq_sum_of_support_subset row hsupp, qBPoly_def, map_sum]
  refine Finset.sum_bij (fun (s : ℕ) _ ↦ (s : ℤ))
    (fun s hs ↦ by rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega)
    (fun s₁ _ s₂ _ h ↦ Int.ofNat.inj h)
    (fun s hs ↦ by
      rw [Finset.mem_Icc] at hs
      exact ⟨s.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hs.1⟩) ?_
  intro s _
  rw [map_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hsdt : 1 ≤ s * d + t := by omega
  simp only [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
  rw [intBinom_natCast_natCast, intBinom_natCast]
  congr 1
  · congr 1; congr 1; congr 1; congr 1; congr 1
    rw [show (α : ℤ) * ((s : ℤ) * (d : ℤ) + (t : ℤ)) = ((α * (s * d + t) : ℕ) : ℤ) by
        push_cast; ring,
      Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · rw [Nat.cast_sub hsdt, Nat.cast_add, Nat.cast_mul, Nat.cast_one]

private lemma dvd_mul_sub_mul {R : Type*} [CommRing R] {m x₁ y₁ x₂ y₂ : R}
    (h1 : m ∣ x₁ - y₁) (h2 : m ∣ x₂ - y₂) : m ∣ x₁ * x₂ - y₁ * y₂ := by
  have heq : x₁ * x₂ - y₁ * y₂ = (x₁ - y₁) * x₂ + y₁ * (x₂ - y₂) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left h1 x₂) (dvd_mul_of_dvd_right h2 y₁)

private lemma dvd_mul3_sub_mul3 {R : Type*} [CommRing R] {m x₁ y₁ x₂ y₂ x₃ y₃ : R}
    (h1 : m ∣ x₁ - y₁) (h2 : m ∣ x₂ - y₂) (h3 : m ∣ x₃ - y₃) :
    m ∣ x₁ * x₂ * x₃ - y₁ * y₂ * y₃ :=
  dvd_mul_sub_mul (dvd_mul_sub_mul h1 h2) h3

/-- Cyclotomic congruence for the inner kernel $A_{a, b, s, t, d}(q)$ at $1 \le t \le d - 1$. -/
private lemma laurentCyclotomic_dvd_kernel_A {d : ℕ} (hd : 2 < d) (a : ℕ) {b : ℕ}
    (hb1 : 1 ≤ b) (hbd : b ≤ d - 2) (s : ℕ) {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d - 1) :
    laurentCyclotomic d ∣
      (LaurentPolynomial.T (((a * d + b : ℕ) : ℤ) + 1) *
          laurentQBinom (((a * d + b : ℕ) : ℤ) - 1) (((s * d + t : ℕ) : ℤ) - 1) *
          laurentQBinom (-(((a * d + b : ℕ) : ℤ) + 1)) ((s * d + t : ℕ) : ℤ) +
        laurentQBinom ((a * d + b : ℕ) : ℤ) ((s * d + t : ℕ) : ℤ) *
          laurentQBinom (-(((a * d + b : ℕ) : ℤ) + 2)) (((s * d + t : ℕ) : ℤ) - 1)) -
      LaurentPolynomial.C (a.choose s : ℤ) *
        LaurentPolynomial.C (Ring.choose (-(a : ℤ) - 1) s) *
        (LaurentPolynomial.T ((b : ℤ) + 1) *
            laurentQBinom ((b : ℤ) - 1) ((t : ℤ) - 1) *
            laurentQBinom ((d : ℤ) - (b : ℤ) - 1) (t : ℤ) +
          laurentQBinom (b : ℤ) (t : ℤ) *
            laurentQBinom ((d : ℤ) - (b : ℤ) - 2) ((t : ℤ) - 1)) := by
  have hd1 : 1 < d := by omega
  have hT : laurentCyclotomic d ∣
      LaurentPolynomial.T (((a * d + b : ℕ) : ℤ) + 1) - LaurentPolynomial.T ((b : ℤ) + 1) := by
    have heq : (LaurentPolynomial.T (((a * d + b : ℕ) : ℤ) + 1) -
        LaurentPolynomial.T ((b : ℤ) + 1) : ℤ[T;T⁻¹]) =
        (LaurentPolynomial.T ((a : ℤ) * (d : ℤ)) - 1) * LaurentPolynomial.T ((b : ℤ) + 1) := by
      rw [sub_mul, one_mul, ← LaurentPolynomial.T_add,
        show (a : ℤ) * (d : ℤ) + ((b : ℤ) + 1) = ((a * d + b : ℕ) : ℤ) + 1 by push_cast; ring]
    rw [heq]
    exact dvd_mul_of_dvd_left (laurentCyclotomic_dvd_T_mul_sub_one d (a : ℤ)) _
  have h1 : laurentCyclotomic d ∣
      laurentQBinom (((a * d + b : ℕ) : ℤ) - 1) (((s * d + t : ℕ) : ℤ) - 1) -
        LaurentPolynomial.C (a.choose s : ℤ) * laurentQBinom ((b : ℤ) - 1) ((t : ℤ) - 1) := by
    have h := laurentQBinom_lucas hd1 (a : ℤ) (b := (b : ℤ) - 1) (by omega) (by omega)
      (s : ℤ) (t := (t : ℤ) - 1) (by omega) (by omega)
    rwa [intBinom_natCast_natCast,
      show (a : ℤ) * (d : ℤ) + ((b : ℤ) - 1) = ((a * d + b : ℕ) : ℤ) - 1 by push_cast; ring,
      show (s : ℤ) * (d : ℤ) + ((t : ℤ) - 1) = ((s * d + t : ℕ) : ℤ) - 1 by push_cast; ring] at h
  have h2 : laurentCyclotomic d ∣
      laurentQBinom (-(((a * d + b : ℕ) : ℤ) + 1)) ((s * d + t : ℕ) : ℤ) -
        LaurentPolynomial.C (Ring.choose (-(a : ℤ) - 1) s) *
          laurentQBinom ((d : ℤ) - (b : ℤ) - 1) (t : ℤ) := by
    have h := laurentQBinom_lucas hd1 (-(a : ℤ) - 1) (b := (d : ℤ) - (b : ℤ) - 1)
      (by omega) (by omega) (s : ℤ) (t := (t : ℤ)) (by omega) (by omega)
    rwa [intBinom_natCast,
      show (-(a : ℤ) - 1) * (d : ℤ) + ((d : ℤ) - (b : ℤ) - 1) =
        -(((a * d + b : ℕ) : ℤ) + 1) by push_cast; ring,
      show (s : ℤ) * (d : ℤ) + (t : ℤ) = ((s * d + t : ℕ) : ℤ) by push_cast; ring] at h
  have h3 : laurentCyclotomic d ∣
      laurentQBinom ((a * d + b : ℕ) : ℤ) ((s * d + t : ℕ) : ℤ) -
        LaurentPolynomial.C (a.choose s : ℤ) * laurentQBinom (b : ℤ) (t : ℤ) := by
    have h := laurentQBinom_lucas hd1 (a : ℤ) (b := (b : ℤ)) (by omega) (by omega)
      (s : ℤ) (t := (t : ℤ)) (by omega) (by omega)
    rwa [intBinom_natCast_natCast,
      show (a : ℤ) * (d : ℤ) + (b : ℤ) = ((a * d + b : ℕ) : ℤ) by push_cast; ring,
      show (s : ℤ) * (d : ℤ) + (t : ℤ) = ((s * d + t : ℕ) : ℤ) by push_cast; ring] at h
  have h4 : laurentCyclotomic d ∣
      laurentQBinom (-(((a * d + b : ℕ) : ℤ) + 2)) (((s * d + t : ℕ) : ℤ) - 1) -
        LaurentPolynomial.C (Ring.choose (-(a : ℤ) - 1) s) *
          laurentQBinom ((d : ℤ) - (b : ℤ) - 2) ((t : ℤ) - 1) := by
    have h := laurentQBinom_lucas hd1 (-(a : ℤ) - 1) (b := (d : ℤ) - (b : ℤ) - 2)
      (by omega) (by omega) (s : ℤ) (t := (t : ℤ) - 1) (by omega) (by omega)
    rwa [intBinom_natCast,
      show (-(a : ℤ) - 1) * (d : ℤ) + ((d : ℤ) - (b : ℤ) - 2) =
        -(((a * d + b : ℕ) : ℤ) + 2) by push_cast; ring,
      show (s : ℤ) * (d : ℤ) + ((t : ℤ) - 1) = ((s * d + t : ℕ) : ℤ) - 1 by push_cast; ring] at h
  have hsum := dvd_add (dvd_mul3_sub_mul3 hT h1 h2) (dvd_mul_sub_mul h3 h4)
  refine dvd_trans hsum ⟨1, ?_⟩
  ring

/-- Vanishing modulo $\Phi_d(q)$ of the $t = 0$ kernel $A_{a, b, s, 0, d}(q)$ for
$1 \le b \le d - 2$. -/
private lemma laurentCyclotomic_dvd_kernel_A_zero {d : ℕ} (hd : 2 < d) (a : ℕ) {b : ℕ}
    (hb1 : 1 ≤ b) (hbd : b ≤ d - 2) (s : ℕ) :
    laurentCyclotomic d ∣
      LaurentPolynomial.T (((a * d + b : ℕ) : ℤ) + 1) *
        laurentQBinom (((a * d + b : ℕ) : ℤ) - 1) (((s * d : ℕ) : ℤ) - 1) *
        laurentQBinom (-(((a * d + b : ℕ) : ℤ) + 1)) ((s * d : ℕ) : ℤ) +
      laurentQBinom ((a * d + b : ℕ) : ℤ) ((s * d : ℕ) : ℤ) *
        laurentQBinom (-(((a * d + b : ℕ) : ℤ) + 2)) (((s * d : ℕ) : ℤ) - 1) := by
  have hd1 : 1 < d := by omega
  have h1 : laurentCyclotomic d ∣
      laurentQBinom (((a * d + b : ℕ) : ℤ) - 1) (((s * d : ℕ) : ℤ) - 1) := by
    have h := laurentQBinom_lucas hd1 (a : ℤ) (b := (b : ℤ) - 1) (by omega) (by omega)
      ((s : ℤ) - 1) (t := (d : ℤ) - 1) (by omega) (by omega)
    rw [laurentQBinom_eq_zero_of_lt (by omega) (by omega : (b : ℤ) - 1 < (d : ℤ) - 1),
      mul_zero, sub_zero,
      show (a : ℤ) * (d : ℤ) + ((b : ℤ) - 1) = ((a * d + b : ℕ) : ℤ) - 1 by push_cast; ring,
      show ((s : ℤ) - 1) * (d : ℤ) + ((d : ℤ) - 1) = ((s * d : ℕ) : ℤ) - 1 by
        push_cast; ring] at h
    exact h
  have h2 : laurentCyclotomic d ∣
      laurentQBinom (-(((a * d + b : ℕ) : ℤ) + 2)) (((s * d : ℕ) : ℤ) - 1) := by
    have h := laurentQBinom_lucas hd1 (-(a : ℤ) - 1) (b := (d : ℤ) - (b : ℤ) - 2)
      (by omega) (by omega) ((s : ℤ) - 1) (t := (d : ℤ) - 1) (by omega) (by omega)
    rw [laurentQBinom_eq_zero_of_lt (by omega)
        (by omega : (d : ℤ) - (b : ℤ) - 2 < (d : ℤ) - 1),
      mul_zero, sub_zero,
      show (-(a : ℤ) - 1) * (d : ℤ) + ((d : ℤ) - (b : ℤ) - 2) =
        -(((a * d + b : ℕ) : ℤ) + 2) by push_cast; ring,
      show ((s : ℤ) - 1) * (d : ℤ) + ((d : ℤ) - 1) = ((s * d : ℕ) : ℤ) - 1 by
        push_cast; ring] at h
    exact h
  exact dvd_add
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
    (dvd_mul_of_dvd_right h2 _)

/-- Partition of `Finset.Icc 1 ((a + 1) * d - 1)` by residue modulo `d` ($d \ge 2$). -/
private lemma sum_Icc_div_mod_partition {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 2 ≤ d)
    (a : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 ((a + 1) * d - 1), f j =
      (∑ s ∈ Finset.Icc 1 a, f (s * d)) +
        ∑ s ∈ Finset.range (a + 1), ∑ t ∈ Finset.Icc 1 (d - 1), f (s * d + t) := by
  classical
  have hd_pos : 0 < d := by omega
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ((a + 1) * d - 1)) (fun j ↦ d ∣ j) f]
  congr 1
  · refine Finset.sum_bij (fun j _ ↦ j / d) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hmem, s, rfl⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_Icc] at hmem ⊢
      rw [Nat.mul_div_cancel_left s hd_pos]
      refine ⟨?_, ?_⟩
      · rcases eq_or_ne s 0 with rfl | hs0
        · simp at hmem
        · omega
      · by_contra hsa
        have hge : d * (a + 1) ≤ d * s := Nat.mul_le_mul_left d (by omega)
        rw [mul_comm d (a + 1)] at hge
        omega
    · intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨_, s₁, rfl⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨_, s₂, rfl⟩ := Finset.mem_filter.mp hj₂
      rw [Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos] at heq
      rw [heq]
    · intro s hs
      rw [Finset.mem_Icc] at hs
      have hge1 : 1 ≤ s * d := Nat.mul_pos (by omega) hd_pos
      have hle : s * d ≤ a * d := Nat.mul_le_mul_right d hs.2
      refine ⟨s * d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge1, ?_⟩, dvd_mul_left d s⟩,
        Nat.mul_div_cancel _ hd_pos⟩
      rw [add_mul, one_mul]; omega
    · intro j hj
      obtain ⟨_, s, rfl⟩ := Finset.mem_filter.mp hj
      rw [Nat.mul_div_cancel_left _ hd_pos, mul_comm]
  · rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun j _ ↦ ⟨j / d, j % d⟩) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hmem, hndvd⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_Icc] at hmem
      have hmod_lt : j % d < d := Nat.mod_lt j hd_pos
      have hmod_ne : j % d ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
      have hdiv_lt : j / d < a + 1 := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by
        have h1 : 1 ≤ (a + 1) * d := Nat.mul_pos (Nat.succ_pos a) hd_pos
        omega)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hdiv_lt, ?_⟩
      dsimp only
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ heq
      obtain ⟨hdiv, hmod⟩ := Sigma.mk.inj_iff.mp heq
      rw [← Nat.div_add_mod j₁ d, ← Nat.div_add_mod j₂ d, hdiv, eq_of_heq hmod]
    · rintro ⟨s, t⟩ hst
      obtain ⟨hs, ht⟩ := Finset.mem_sigma.mp hst
      dsimp only at ht
      have hs_lt : s < a + 1 := Finset.mem_range.mp hs
      obtain ⟨ht1, htd⟩ := Finset.mem_Icc.mp ht
      have ht_lt : t < d := by omega
      have hdiv : (s * d + t) / d = s := by
        rw [mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt ht_lt, add_zero]
      have hmod : (s * d + t) % d = t := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_lt]
      have hle : s * d ≤ a * d := Nat.mul_le_mul_right d (by omega)
      have hadd_mul : (a + 1) * d = a * d + d := by rw [add_mul, one_mul]
      refine ⟨s * d + t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, ?_⟩
      · omega
      · intro hdvd
        have hm0 := Nat.mod_eq_zero_of_dvd hdvd
        omega
      · exact Sigma.ext hdiv (heq_of_eq hmod)
    · intro j _
      congr 1
      rw [mul_comm, Nat.div_add_mod]

/-- Cyclotomic reduction congruence for $w_{a d + b}^{(\alpha)}(x; q)$: for $\alpha \ge 1$,
$d > 2$, $a \in \mathbb{N}$, and $1 \le b \le d - 2$,
$w_{a d + b}^{(\alpha)}(x; q) \equiv B_{a, b, d}^{(\alpha)}(x; q) \pmod{\Phi_d(q)}$ in
$(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qGenSunPoly_mod_cyclotomic {α : ℕ} (hα : 1 ≤ α) {d : ℕ} (hd : 2 < d) (a : ℕ)
    {b : ℕ} (hb1 : 1 ≤ b) (hbd : b ≤ d - 2) :
    Polynomial.C (laurentCyclotomic d) ∣
      qGenSunPoly α (a * d + b) - qBPoly α a (b : ℤ) d := by
  rw [qGenSunPoly_eq_neg_upper_sum, qBPoly_def]
  let f : ℕ → (ℤ[T;T⁻¹])[X] := fun j ↦
    Polynomial.C
      ((-1 : ℤ[T;T⁻¹]) ^ (α * j) * LaurentPolynomial.T ((α : ℤ) * (j : ℤ) ^ 2) *
        (LaurentPolynomial.T (((a * d + b : ℕ) : ℤ) + 1) *
            laurentQBinom (((a * d + b : ℕ) : ℤ) - 1) ((j : ℤ) - 1) *
            laurentQBinom (-(((a * d + b : ℕ) : ℤ) + 1)) (j : ℤ) +
          laurentQBinom ((a * d + b : ℕ) : ℤ) (j : ℤ) *
            laurentQBinom (-(((a * d + b : ℕ) : ℤ) + 2)) ((j : ℤ) - 1)) ^ α) *
      Polynomial.X ^ (j - 1)
  have hext : ∑ j ∈ Finset.Icc 1 (a * d + b), f j =
      ∑ j ∈ Finset.Icc 1 ((a + 1) * d - 1), f j := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by rw [add_mul, one_mul]; omega)) ?_
    intro j hj hnot
    rw [Finset.mem_Icc] at hj hnot
    simp only [f]
    rw [laurentQBinom_eq_zero_of_lt (by omega)
        (by omega : ((a * d + b : ℕ) : ℤ) - 1 < (j : ℤ) - 1),
      laurentQBinom_eq_zero_of_lt (by omega) (by omega : ((a * d + b : ℕ) : ℤ) < (j : ℤ)),
      mul_zero, zero_mul, zero_mul, add_zero, zero_pow (by omega : α ≠ 0), mul_zero, map_zero,
      zero_mul]
  change Polynomial.C (laurentCyclotomic d) ∣ (∑ j ∈ Finset.Icc 1 (a * d + b), f j) - _
  rw [hext, sum_Icc_div_mod_partition (by omega) a f, add_sub_assoc]
  refine dvd_add ?_ ?_
  · refine Finset.dvd_sum fun s _ ↦ ?_
    simp only [f]
    refine dvd_mul_of_dvd_left (map_dvd Polynomial.C ?_) _
    exact dvd_mul_of_dvd_right
      (dvd_pow (laurentCyclotomic_dvd_kernel_A_zero hd a hb1 hbd s) (by omega : α ≠ 0)) _
  · rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun s _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun t ht ↦ ?_
    obtain ⟨ht1, htd⟩ := Finset.mem_Icc.mp ht
    simp only [f, ← sub_mul]
    refine dvd_mul_of_dvd_left ?_ _
    rw [← map_sub]
    refine map_dvd Polynomial.C ?_
    have hT_sq : laurentCyclotomic d ∣
        LaurentPolynomial.T ((α : ℤ) * ((s * d + t : ℕ) : ℤ) ^ 2) -
          LaurentPolynomial.T ((α : ℤ) * (t : ℤ) ^ 2) := by
      have heq :
          (LaurentPolynomial.T ((α : ℤ) * ((s * d + t : ℕ) : ℤ) ^ 2) -
            LaurentPolynomial.T ((α : ℤ) * (t : ℤ) ^ 2) : ℤ[T;T⁻¹]) =
          (LaurentPolynomial.T (((α : ℤ) * ((s : ℤ) ^ 2 * (d : ℤ) + 2 * (s : ℤ) * (t : ℤ))) *
              (d : ℤ)) - 1) *
            LaurentPolynomial.T ((α : ℤ) * (t : ℤ) ^ 2) := by
        rw [sub_mul, one_mul, ← LaurentPolynomial.T_add,
          show ((α : ℤ) * ((s : ℤ) ^ 2 * (d : ℤ) + 2 * (s : ℤ) * (t : ℤ))) * (d : ℤ) +
              (α : ℤ) * (t : ℤ) ^ 2 = (α : ℤ) * ((s * d + t : ℕ) : ℤ) ^ 2 by push_cast; ring]
      rw [heq]
      exact dvd_mul_of_dvd_left (laurentCyclotomic_dvd_T_mul_sub_one d _) _
    have hA_pow := dvd_trans (laurentCyclotomic_dvd_kernel_A hd a hb1 hbd s ht1 htd)
      (sub_dvd_pow_sub_pow _ _ α)
    have hmul_sign := dvd_mul_of_dvd_right (dvd_mul_sub_mul hT_sq hA_pow)
      ((-1 : ℤ[T;T⁻¹]) ^ (α * (s * d + t)))
    refine dvd_trans hmul_sign ⟨1, ?_⟩
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
    ring

/-- Reflected cyclotomic reduction congruence for $w_{a d + d - b - 1}^{(\alpha)}(x; q)$: for
$\alpha \ge 1$, $d > 2$, $a \in \mathbb{N}$, and $1 \le b \le d - 2$,
$w_{a d + d - b - 1}^{(\alpha)}(x; q) \equiv q^{-\alpha(2b + 1)} B_{a, b, d}^{(\alpha)}(x; q)
\pmod{\Phi_d(q)}$ in $(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qGenSunPoly_reflect_mod_cyclotomic {α : ℕ} (hα : 1 ≤ α) {d : ℕ} (hd : 2 < d) (a : ℕ)
    {b : ℕ} (hb1 : 1 ≤ b) (hbd : b ≤ d - 2) :
    Polynomial.C (laurentCyclotomic d) ∣
      qGenSunPoly α (a * d + d - b - 1) -
        Polynomial.C (LaurentPolynomial.T (-((α : ℤ) * (2 * (b : ℤ) + 1)))) *
          qBPoly α a (b : ℤ) d := by
  have hb'_ge : 1 ≤ d - b - 1 := by omega
  have hb'_le : d - b - 1 ≤ d - 2 := by omega
  have hk_eq : a * d + d - b - 1 = a * d + (d - b - 1) := by omega
  rw [hk_eq]
  have hstep1 := qGenSunPoly_mod_cyclotomic hα hd a hb'_ge hb'_le
  suffices hB : Polynomial.C (laurentCyclotomic d) ∣
      qBPoly α a ((d - b - 1 : ℕ) : ℤ) d -
        Polynomial.C (LaurentPolynomial.T (-((α : ℤ) * (2 * (b : ℤ) + 1)))) *
          qBPoly α a (b : ℤ) d by
    have hsum := dvd_add hstep1 hB
    rwa [sub_add_sub_cancel] at hsum
  rw [qBPoly_def, qBPoly_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun s _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun t ht ↦ ?_
  obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
  rw [← mul_assoc, ← map_mul, ← sub_mul]
  refine dvd_mul_of_dvd_left ?_ _
  rw [← map_sub]
  refine map_dvd Polynomial.C ?_
  have hb'_cast : ((d - b - 1 : ℕ) : ℤ) = (d : ℤ) - (b : ℤ) - 1 := by omega
  rw [hb'_cast]
  have hinner :
      laurentCyclotomic d ∣
        (LaurentPolynomial.T ((d : ℤ) - (b : ℤ) - 1 + 1) *
            laurentQBinom ((d : ℤ) - (b : ℤ) - 1 - 1) ((t : ℤ) - 1) *
            laurentQBinom ((d : ℤ) - ((d : ℤ) - (b : ℤ) - 1) - 1) (t : ℤ) +
          laurentQBinom ((d : ℤ) - (b : ℤ) - 1) (t : ℤ) *
            laurentQBinom ((d : ℤ) - ((d : ℤ) - (b : ℤ) - 1) - 2) ((t : ℤ) - 1)) -
        LaurentPolynomial.T (-(2 * (b : ℤ) + 1)) *
          (LaurentPolynomial.T ((b : ℤ) + 1) *
              laurentQBinom ((b : ℤ) - 1) ((t : ℤ) - 1) *
              laurentQBinom ((d : ℤ) - (b : ℤ) - 1) (t : ℤ) +
            laurentQBinom (b : ℤ) (t : ℤ) *
              laurentQBinom ((d : ℤ) - (b : ℤ) - 2) ((t : ℤ) - 1)) := by
    have hsub1 : (d : ℤ) - (b : ℤ) - 1 + 1 = (d : ℤ) - (b : ℤ) := by ring
    have hsub2 : (d : ℤ) - (b : ℤ) - 1 - 1 = (d : ℤ) - (b : ℤ) - 2 := by ring
    have hsub3 : (d : ℤ) - ((d : ℤ) - (b : ℤ) - 1) - 1 = (b : ℤ) := by ring
    have hsub4 : (d : ℤ) - ((d : ℤ) - (b : ℤ) - 1) - 2 = (b : ℤ) - 1 := by ring
    rw [hsub1, hsub2, hsub3, hsub4]
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hc1 : ((d : ℤ) - (b : ℤ) - 1) = (((d - b - 2) + 1 : ℕ) : ℤ) := by omega
    have hc2 : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by omega
    have hc3 : (b : ℤ) = (((b - 1) + 1 : ℕ) : ℤ) := by omega
    have hc4 : ((d : ℤ) - (b : ℤ) - 2) = ((d - b - 2 : ℕ) : ℤ) := by omega
    have hct : (((t' + 1 : ℕ) : ℤ) - 1) = (t' : ℤ) := by push_cast; ring
    have habs1 := congrArg Polynomial.toLaurent
      (QAnalogue.qBinom_succ_mul_qInt (Polynomial.X : ℤ[X]) (d - b - 2) t')
    have habs2 := congrArg Polynomial.toLaurent
      (QAnalogue.qBinom_succ_mul_qInt (Polynomial.X : ℤ[X]) (b - 1) t')
    simp only [← QAnalogue.polyQBinom_def, ← QAnalogue.polyQInt_def, map_mul,
      ← laurentQInt_natCast, ← laurentQBinom_natCast_natCast, ← hc1, ← hc2, ← hc3, ← hc4]
      at habs1 habs2
    have hqt_ne : laurentQInt ((t' + 1 : ℕ) : ℤ) ≠ 0 := by
      intro h0
      have hev := congrArg (TauCeti.laurentEval (1 : ℤˣ)) h0
      rw [laurentEval_one_laurentQInt, map_zero] at hev
      omega
    have hprod_qint :
        laurentQBinom ((d : ℤ) - (b : ℤ) - 1) ((t' + 1 : ℕ) : ℤ) *
            laurentQBinom ((b : ℤ) - 1) (t' : ℤ) *
            laurentQInt (b : ℤ) =
          laurentQBinom (b : ℤ) ((t' + 1 : ℕ) : ℤ) *
            laurentQBinom ((d : ℤ) - (b : ℤ) - 2) (t' : ℤ) *
            laurentQInt ((d : ℤ) - (b : ℤ) - 1) := by
      refine mul_right_cancel₀ hqt_ne ?_
      linear_combination
        laurentQBinom ((b : ℤ) - 1) (t' : ℤ) * laurentQInt (b : ℤ) * habs1 -
          laurentQBinom ((d : ℤ) - (b : ℤ) - 2) (t' : ℤ) *
            laurentQInt ((d : ℤ) - (b : ℤ) - 1) * habs2
    rw [hct]
    let X₁ : ℤ[T;T⁻¹] :=
      laurentQBinom ((b : ℤ) - 1) (t' : ℤ) *
        laurentQBinom ((d : ℤ) - (b : ℤ) - 1) ((t' + 1 : ℕ) : ℤ)
    let X₂ : ℤ[T;T⁻¹] :=
      laurentQBinom (b : ℤ) ((t' + 1 : ℕ) : ℤ) *
        laurentQBinom ((d : ℤ) - (b : ℤ) - 2) (t' : ℤ)
    have hX : X₁ * laurentQInt (b : ℤ) = X₂ * laurentQInt ((d : ℤ) - (b : ℤ) - 1) := by
      dsimp only [X₁, X₂]
      linear_combination hprod_qint
    have hX_T : X₁ * (1 - LaurentPolynomial.T (b : ℤ)) =
        X₂ * (1 - LaurentPolynomial.T ((d : ℤ) - (b : ℤ) - 1)) := by
      have ht1' := one_sub_T_mul_laurentQInt (b : ℤ)
      have ht2' := one_sub_T_mul_laurentQInt ((d : ℤ) - (b : ℤ) - 1)
      linear_combination
        -X₁ * ht1' + X₂ * ht2' + (1 - LaurentPolynomial.T 1) * hX
    have htarget_eq :
        (LaurentPolynomial.T ((d : ℤ) - (b : ℤ)) *
            laurentQBinom ((d : ℤ) - (b : ℤ) - 2) (t' : ℤ) *
            laurentQBinom (b : ℤ) ((t' + 1 : ℕ) : ℤ) +
          laurentQBinom ((d : ℤ) - (b : ℤ) - 1) ((t' + 1 : ℕ) : ℤ) *
            laurentQBinom ((b : ℤ) - 1) (t' : ℤ)) -
        LaurentPolynomial.T (-(2 * (b : ℤ) + 1)) *
          (LaurentPolynomial.T ((b : ℤ) + 1) *
              laurentQBinom ((b : ℤ) - 1) (t' : ℤ) *
              laurentQBinom ((d : ℤ) - (b : ℤ) - 1) ((t' + 1 : ℕ) : ℤ) +
            laurentQBinom (b : ℤ) ((t' + 1 : ℕ) : ℤ) *
              laurentQBinom ((d : ℤ) - (b : ℤ) - 2) (t' : ℤ)) =
        (LaurentPolynomial.T ((d : ℤ) - (b : ℤ)) * X₂ + X₁) -
          LaurentPolynomial.T (-(2 * (b : ℤ) + 1)) *
            (LaurentPolynomial.T ((b : ℤ) + 1) * X₁ + X₂) := by
      dsimp only [X₁, X₂]
      ring
    rw [htarget_eq]
    have hdiff_in_eq :
        (LaurentPolynomial.T ((d : ℤ) - (b : ℤ)) * X₂ + X₁) -
          LaurentPolynomial.T (-(2 * (b : ℤ) + 1)) *
            (LaurentPolynomial.T ((b : ℤ) + 1) * X₁ + X₂) =
        LaurentPolynomial.T (-(2 * (b : ℤ) + 1)) *
          (X₂ * (LaurentPolynomial.T ((b : ℤ) + 1) + 1) *
            (LaurentPolynomial.T (1 * (d : ℤ)) - 1)) := by
      have hT_a :
          (LaurentPolynomial.T ((d : ℤ) - (b : ℤ)) : ℤ[T;T⁻¹]) =
            LaurentPolynomial.T (-(2 * (b : ℤ) + 1)) * LaurentPolynomial.T ((b : ℤ) + 1) *
              LaurentPolynomial.T (1 * (d : ℤ)) := by
        rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
        congr 1; ring
      have hT_b :
          (LaurentPolynomial.T ((b : ℤ) + 1) *
              LaurentPolynomial.T ((d : ℤ) - (b : ℤ) - 1) : ℤ[T;T⁻¹]) =
            LaurentPolynomial.T (1 * (d : ℤ)) := by
        rw [← LaurentPolynomial.T_add]
        congr 1; ring
      have hT_c :
          (LaurentPolynomial.T (-(2 * (b : ℤ) + 1)) *
              (LaurentPolynomial.T ((b : ℤ) + 1) * LaurentPolynomial.T (b : ℤ)) : ℤ[T;T⁻¹]) =
          1 := by
        rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
          show -(2 * (b : ℤ) + 1) + ((b : ℤ) + 1 + (b : ℤ)) = 0 by ring,
          LaurentPolynomial.T_zero]
      rw [hT_a]
      linear_combination
        -(LaurentPolynomial.T (-(2 * (b : ℤ) + 1)) * LaurentPolynomial.T ((b : ℤ) + 1)) * hX_T +
          LaurentPolynomial.T (-(2 * (b : ℤ) + 1)) * X₂ * hT_b - X₁ * hT_c
    rw [hdiff_in_eq]
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (laurentCyclotomic_dvd_T_mul_sub_one d 1) _) _
  have hpow := dvd_trans hinner (sub_dvd_pow_sub_pow _ _ α)
  rw [mul_pow, LaurentPolynomial.T_pow,
    show (α : ℤ) * -(2 * (b : ℤ) + 1) = -((α : ℤ) * (2 * (b : ℤ) + 1)) by ring] at hpow
  have hmul := dvd_mul_of_dvd_right hpow
    ((-1 : ℤ[T;T⁻¹]) ^ (α * (s * d + t)) * LaurentPolynomial.T ((α : ℤ) * (t : ℤ) ^ 2) *
      LaurentPolynomial.C ((a.choose s : ℤ) ^ α) *
      LaurentPolynomial.C ((Ring.choose (-(a : ℤ) - 1) s) ^ α))
  refine dvd_trans hmul ⟨1, ?_⟩
  ring

/-- $q \mapsto q^2$-substituted cyclotomic reduction congruence for $w_{a d + b}^{(\alpha)}(x; q^2)$
modulo $\Phi_d(q^2)$ when $\alpha \ge 1$, $d > 2$, $a \in \mathbb{N}$, and $1 \le b \le d - 2$. -/
theorem polyLaurSubSq_qGenSunPoly_mod_cyclotomic {α : ℕ} (hα : 1 ≤ α) {d : ℕ} (hd : 2 < d)
    (a : ℕ) {b : ℕ} (hb1 : 1 ≤ b) (hbd : b ≤ d - 2) :
    Polynomial.C (laurentSubSq (laurentCyclotomic d)) ∣
      polyLaurSubSq (qGenSunPoly α (a * d + b)) - polyLaurSubSq (qBPoly α a (b : ℤ) d) := by
  have h := map_dvd polyLaurSubSq (qGenSunPoly_mod_cyclotomic hα hd a hb1 hbd)
  rwa [polyLaurSubSq_C, map_sub] at h

/-- $q \mapsto q^2$-substituted reflected cyclotomic reduction congruence for
$w_{a d + d - b - 1}^{(\alpha)}(x; q^2)$ modulo $\Phi_d(q^2)$ when $\alpha \ge 1$, $d > 2$,
$a \in \mathbb{N}$, and $1 \le b \le d - 2$. -/
theorem polyLaurSubSq_qGenSunPoly_reflect_mod_cyclotomic {α : ℕ} (hα : 1 ≤ α) {d : ℕ}
    (hd : 2 < d) (a : ℕ) {b : ℕ} (hb1 : 1 ≤ b) (hbd : b ≤ d - 2) :
    Polynomial.C (laurentSubSq (laurentCyclotomic d)) ∣
      polyLaurSubSq (qGenSunPoly α (a * d + d - b - 1)) -
        Polynomial.C (LaurentPolynomial.T (-((2 * (α : ℤ)) * (2 * (b : ℤ) + 1)))) *
          polyLaurSubSq (qBPoly α a (b : ℤ) d) := by
  have h := map_dvd polyLaurSubSq (qGenSunPoly_reflect_mod_cyclotomic hα hd a hb1 hbd)
  rw [polyLaurSubSq_C, map_sub, map_mul, polyLaurSubSq_C, laurentSubSq_T] at h
  rwa [show 2 * -((α : ℤ) * (2 * (b : ℤ) + 1)) = -((2 * (α : ℤ)) * (2 * (b : ℤ) + 1)) by ring]
    at h

/-- Shifted cyclotomic reduction congruence for $\alpha \ge 1$, $d > 3$, $a \in \mathbb{N}$, and
$0 \le b \le d - 3$:
$w_{a d + b + 1}^{(\alpha)}(x; q) \equiv B_{a, b + 1, d}^{(\alpha)}(x; q) \pmod{\Phi_d(q)}$. -/
theorem qGenSunPoly_add_one_mod_cyclotomic {α : ℕ} (hα : 1 ≤ α) {d : ℕ} (hd : 3 < d) (a : ℕ)
    {b : ℕ} (hbd : b ≤ d - 3) :
    Polynomial.C (laurentCyclotomic d) ∣
      qGenSunPoly α (a * d + b + 1) - qBPoly α a ((b : ℤ) + 1) d := by
  have h := qGenSunPoly_mod_cyclotomic hα (by omega : 2 < d) a
    (by omega : 1 ≤ b + 1) (by omega : b + 1 ≤ d - 2)
  rwa [show a * d + (b + 1) = a * d + b + 1 by omega, Nat.cast_add, Nat.cast_one] at h

/-- Shifted reflected cyclotomic reduction congruence for $\alpha \ge 1$, $d > 3$,
$a \in \mathbb{N}$, and $0 \le b \le d - 3$:
$w_{a d + d - b - 2}^{(\alpha)}(x; q) \equiv q^{-\alpha(2b + 3)} B_{a, b + 1, d}^{(\alpha)}(x; q)
\pmod{\Phi_d(q)}$. -/
theorem qGenSunPoly_reflect_sub_two_mod_cyclotomic {α : ℕ} (hα : 1 ≤ α) {d : ℕ} (hd : 3 < d)
    (a : ℕ) {b : ℕ} (hbd : b ≤ d - 3) :
    Polynomial.C (laurentCyclotomic d) ∣
      qGenSunPoly α (a * d + d - b - 2) -
        Polynomial.C (LaurentPolynomial.T (-((α : ℤ) * (2 * (b : ℤ) + 3)))) *
          qBPoly α a ((b : ℤ) + 1) d := by
  have h := qGenSunPoly_reflect_mod_cyclotomic hα (by omega : 2 < d) a
    (by omega : 1 ≤ b + 1) (by omega : b + 1 ≤ d - 2)
  rwa [show a * d + d - (b + 1) - 1 = a * d + d - b - 2 by omega,
    Nat.cast_add, Nat.cast_one,
    show 2 * ((b : ℤ) + 1) + 1 = 2 * (b : ℤ) + 3 by ring] at h

end Papers.arxiv_2507_04653
