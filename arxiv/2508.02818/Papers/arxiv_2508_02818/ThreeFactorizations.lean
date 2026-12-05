module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan, Laura Holmes, Michael Liu,
   Jose Villarreal, "Numbers with Four Close Factorizations", arXiv:2508.02818,
   https://arxiv.org/abs/2508.02818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02818.Defs

import Mathlib.Tactic

/-!
# Three Close Factorizations Upper Bound and Sharpness

Upper bound, sharp upper bound, counterexample to literal attainment at $C = 5$, and complete
repaired characterization of equality for integers $n$ admitting $k = 3$ close factorizations
$$n = A B = (A + a_0)(B - b_0) = (A + a_1)(B - b_1)$$
with $1 \le B \le A$, $1 \le a_0 < a_1 \le C$, and $1 \le b_0 < b_1 \le C$ when $C \ge 5$.

## Main declarations

- `Papers.arxiv_2508_02818.thm0_bound`: the upper bound $B \le A \le \frac{1}{4} C (C - 1)^2$
  for three close factorizations with $C \ge 5$.
- `Papers.arxiv_2508_02818.thm0_sharp_bound`: the sharp upper bound
  $B \le A \le \frac{1}{4} C (C - 1)^2 - C$ for three close factorizations with $C \ge 5$.
- `Papers.arxiv_2508_02818.thm0_strict_bound`: strict inequality
  $A < \frac{1}{4} C (C - 1)^2$ for all three close factorizations with $C \ge 5$.
- `Papers.arxiv_2508_02818.thm0_not_attained_at_five`: refutation of the literal attainment
  claim at $C = 5 = 2 \cdot 2 + 1$, showing no three close factorizations achieve $A = 20$.
- `Papers.arxiv_2508_02818.thm0_repaired`: sharp repaired characterization showing
  $A \le \frac{1}{4} C (C - 1)^2 - C$, with equality if and only if $C = 2N + 1$ for an integer
  $N \ge 2$ and $(n, A, B, a, b)$ has the displayed three-factorization form.
- `Papers.arxiv_2508_02818.thm0_extremal_family`: verification that for every integer $N \ge 2$,
  the displayed three-factorization family satisfies `CloseFactorizations` and attains the sharp
  bound at $C = 2N + 1$.
- `Papers.arxiv_2508_02818.thm0_attainment_iff`: existential attainment characterization for
  $C \ge 5$.

## Source correspondence

- `4CloseFactors.tex` (`arXiv:2508.02818v1`):
  - Section 1 (`\label{thm0}`, lines 76--87): `thm0_bound`, `thm0_sharp_bound`,
    `thm0_strict_bound`, `thm0_not_attained_at_five`, `thm0_repaired`, `thm0_extremal_family`,
    `thm0_attainment_iff`.

## Formalization notes

In Theorem 1 (`\label{thm0}`, lines 76--87 of `4CloseFactors.tex`),
the upper bound $B \le A \le \frac{1}{4} C (C - 1)^2$ holds, whereas the attainment claim omits
the $-C$ term: the sharp upper bound is $A \le \frac{1}{4} C (C - 1)^2 - C$, attained if and
only if $C = 2N + 1$ for an integer $N \ge 2$ and $n$ has the displayed three-factorization
form (where the first factor is $A = (2N + 1) N^2 - (2N + 1) = \frac{1}{4} C (C - 1)^2 - C$). In
particular, at $C = 5 = 2 \cdot 2 + 1$ no three-close-factorization attains $A = 20$.
-/

@[expose] public section

namespace Papers.arxiv_2508_02818

/-! ### Auxiliary structural bounds for three close factorizations -/

private lemma b_lt_a_three {n A B : ℤ} {a b : Fin 2 → ℤ} {C : ℝ}
    (h : CloseFactorizations 3 n A B a b C) (i : Fin 2) : b i < a i := by
  have hB : 0 < B := h.one_le_B
  have hBA : B ≤ A := h.B_le_A
  have ha : 0 < a i := h.one_le_a i
  have hb : 0 < b i := h.one_le_b i
  have hfac := h.factor_eq i
  have hmul : 0 < (a i - b i) * B := by nlinarith
  exact sub_pos.mp (pos_of_mul_pos_left hmul hB.le)

private lemma diff_b_lt_diff_a {n A B : ℤ} {a b : Fin 2 → ℤ} {C : ℝ}
    (h : CloseFactorizations 3 n A B a b C) : b 1 - b 0 < a 1 - a 0 := by
  have hB_pos : 0 < B := h.one_le_B
  have hA_pos : 0 < A := h.one_le_A
  have hBA : B ≤ A := h.B_le_A
  have ha0 : 0 < a 0 := h.one_le_a 0
  have ha1 : 0 < a 1 := h.one_le_a 1
  have hb0 : 0 < b 0 := h.one_le_b 0
  have hb1 : 0 < b 1 := h.one_le_b 1
  have hfac0 : b 0 * A < a 0 * B := by
    have := h.factor_eq 0
    have : 0 < a 0 * b 0 := mul_pos ha0 hb0
    linarith
  have hfac1 : b 1 * A < a 1 * B := by
    have := h.factor_eq 1
    have : 0 < a 1 * b 1 := mul_pos ha1 hb1
    linarith
  have hsq_lt : (b 0 * A) * (b 1 * A) < (a 0 * B) * (a 1 * B) :=
    mul_lt_mul'' hfac0 hfac1 (by positivity) (by positivity)
  have hAB_le : B * (A * b 1 * b 0) ≤ A * (A * b 1 * b 0) :=
    mul_le_mul_of_nonneg_right hBA (by positivity)
  have hB_lt : B * (A * b 1 * b 0) < B * (B * a 1 * a 0) := by
    linarith
  have hprod : A * b 1 * b 0 < B * a 1 * a 0 :=
    lt_of_mul_lt_mul_left hB_lt hB_pos.le
  have hB_eq : skew (k := 3) a b 1 0 * B = b 1 * b 0 * (a 1 - a 0) := skew_mul_B h 1 0
  have hA_eq : skew (k := 3) a b 1 0 * A = a 1 * a 0 * (b 1 - b 0) := skew_mul_A h 1 0
  have heq : (A * b 1 * b 0) * (a 1 - a 0) = (B * a 1 * a 0) * (b 1 - b 0) := by
    calc
      (A * b 1 * b 0) * (a 1 - a 0)
        = A * (b 1 * b 0 * (a 1 - a 0)) := by ring
      _ = A * (skew (k := 3) a b 1 0 * B) := by rw [hB_eq]
      _ = B * (skew (k := 3) a b 1 0 * A) := by ring
      _ = B * (a 1 * a 0 * (b 1 - b 0)) := by rw [hA_eq]
      _ = (B * a 1 * a 0) * (b 1 - b 0) := by ring
  have ha01 : a 0 < a 1 := h.a_strictMono (show (0 : Fin 2) < 1 by decide)
  by_contra! hle
  have h1 : (A * b 1 * b 0) * (a 1 - a 0) < (B * a 1 * a 0) * (a 1 - a 0) :=
    mul_lt_mul_of_pos_right hprod (sub_pos.mpr ha01)
  have h2 : (B * a 1 * a 0) * (a 1 - a 0) ≤ (B * a 1 * a 0) * (b 1 - b 0) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  linarith

private lemma five_le_a_one {n A B : ℤ} {a b : Fin 2 → ℤ} {C : ℝ}
    (h : CloseFactorizations 3 n A B a b C) : 5 ≤ a 1 := by
  by_contra! ha1
  have hb0 : 1 ≤ b 0 := h.one_le_b 0
  have hb01 : b 0 < b 1 := h.b_strictMono (show (0 : Fin 2) < 1 by decide)
  have hba0 : b 0 < a 0 := b_lt_a_three h 0
  have hdiff : b 1 - b 0 < a 1 - a 0 := diff_b_lt_diff_a h
  rcases (by omega : a 1 = 4 ∧ a 0 = 2 ∧ b 0 = 1 ∧ b 1 = 2) with ⟨ha1', ha0', hb0', hb1'⟩
  have hD : 0 < skew (k := 3) a b 1 0 := skew_pos h (by decide)
  rw [skew_def, ha1', ha0', hb0', hb1'] at hD
  norm_num at hD

private lemma int_sharp_even_case {A M x b0 d D : ℤ} (N : ℤ) (hN : 3 ≤ N)
    (hM : M = 2 * N) (hd1 : 1 ≤ d) (hdM : d ≤ M - x - 1)
    (hD1 : 1 ≤ D) (hD_eq : D = (M - x) * b0 - x * d) (hDA : D * A = M * x * d)
    (hA1 : 1 ≤ A) :
    4 * A < M * (M - 1) ^ 2 - 4 * M := by
  subst hM
  have htarget : 2 * N * (2 * N - 1) ^ 2 - 4 * (2 * N) =
      8 * N ^ 3 - 8 * N ^ 2 - 6 * N := by ring
  rw [htarget]
  have hA_le : A ≤ 2 * N * x * d := by nlinarith
  by_cases hx_out : x ≤ N - 2 ∨ N + 1 ≤ x
  · have hid : (8 * N ^ 3 - 8 * N ^ 2 - 6 * N) - 8 * N * x * (2 * N - x - 1) =
        2 * N * ((2 * N - 1 - 2 * x) ^ 2 - 4) := by ring
    have hsq : 5 ≤ (2 * N - 1 - 2 * x) ^ 2 - 4 := by
      rcases hx_out with hle | hge <;> nlinarith
    have hdM' : d ≤ 2 * N - x - 1 := by omega
    have h4A : 4 * A ≤ 8 * N * x * (2 * N - x - 1) := by nlinarith
    have hpos : 0 < 2 * N * ((2 * N - 1 - 2 * x) ^ 2 - 4) := by positivity
    linarith
  · have hx_mid : x = N ∨ x = N - 1 := by omega
    rcases hx_mid with hxN | hxN
    · rw [hxN] at hD_eq hDA hdM hA_le
      have hk1 : 1 ≤ b0 - d := by nlinarith
      have hND : N ≤ D := by nlinarith
      have hdN : d ≤ N - 1 := by omega
      have hA_bound : A ≤ 2 * N * (N - 1) := by nlinarith
      nlinarith
    · rw [hxN] at hD_eq hDA hdM hA_le
      by_cases hdN : d ≤ N - 1
      · have h4A : 4 * A ≤ 8 * N * (N - 1) * d := by nlinarith
        have h4A' : 4 * A ≤ 8 * N * (N - 1) ^ 2 := by nlinarith
        nlinarith
      · have hd_eq : d = N := by omega
        rw [hd_eq] at hD_eq hDA hA_le
        have hk1 : 1 ≤ b0 - N + 2 := by nlinarith
        have hND : N - 1 ≤ D := by nlinarith
        have hA_bound : A ≤ 2 * N ^ 2 := by nlinarith
        nlinarith

private lemma int_sharp_odd_case {A B M x b0 d D : ℤ} (N : ℤ) (hN : 2 ≤ N)
    (hM : M = 2 * N + 1) (hd1 : 1 ≤ d) (hdM : d ≤ M - x - 1)
    (hD1 : 1 ≤ D) (hD_eq : D = (M - x) * b0 - x * d)
    (hDA : D * A = M * x * d) (hDB : D * B = (b0 + d) * b0 * (M - x))
    (hA1 : 1 ≤ A) (hBA : B ≤ A) :
    4 * A ≤ M * (M - 1) ^ 2 - 4 * M ∧
      (4 * A = M * (M - 1) ^ 2 - 4 * M →
        A = (2 * N + 1) * N ^ 2 - (2 * N + 1) ∧
          B = (2 * N - 1) * (N - 1) * (N + 1) + (2 * N - 1) ∧
          x = N + 1 ∧ b0 = N ∧ b0 + d = 2 * N - 1) := by
  subst hM
  have htarget : (2 * N + 1) * (2 * N + 1 - 1) ^ 2 - 4 * (2 * N + 1) =
      4 * ((2 * N + 1) * (N ^ 2 - 1)) := by ring
  rw [htarget]
  suffices hmain : A ≤ (2 * N + 1) * (N ^ 2 - 1) ∧
      (A = (2 * N + 1) * (N ^ 2 - 1) →
        A = (2 * N + 1) * N ^ 2 - (2 * N + 1) ∧
          B = (2 * N - 1) * (N - 1) * (N + 1) + (2 * N - 1) ∧
          x = N + 1 ∧ b0 = N ∧ b0 + d = 2 * N - 1) by
    exact ⟨by omega, fun hEq ↦ hmain.2 (by omega)⟩
  have hA_le : A ≤ (2 * N + 1) * x * d := by nlinarith
  by_cases hx_out : x ≤ N - 2 ∨ N + 2 ≤ x
  · have hid : (2 * N + 1) * (N ^ 2 - 1) - (2 * N + 1) * x * (2 * N - x) =
        (2 * N + 1) * ((N - x) ^ 2 - 1) := by ring
    have hsq : 3 ≤ (N - x) ^ 2 - 1 := by
      rcases hx_out with hle | hge <;> nlinarith
    have hdM' : d ≤ 2 * N - x := by omega
    have hA_bound : A ≤ (2 * N + 1) * x * (2 * N - x) := by nlinarith
    have hpos : 0 < (2 * N + 1) * ((N - x) ^ 2 - 1) := by positivity
    have hA_lt : A < (2 * N + 1) * (N ^ 2 - 1) := by linarith
    exact ⟨by omega, fun hEq ↦ by omega⟩
  · have hx_mid : x = N ∨ x = N - 1 ∨ x = N + 1 := by omega
    rcases hx_mid with hxN | hxN | hxN
    · rw [hxN] at hD_eq hDA hdM hA_le
      by_cases hdN : d ≤ N - 1
      · have hA_lt : A < (2 * N + 1) * (N ^ 2 - 1) := by nlinarith
        exact ⟨by omega, fun hEq ↦ by omega⟩
      · have hd_eq : d = N := by omega
        rw [hd_eq] at hD_eq hDA hA_le
        have hk1 : 1 ≤ b0 - N + 1 := by nlinarith
        have hND : N ≤ D := by nlinarith
        have hA_bound : A ≤ (2 * N + 1) * N := by nlinarith
        have hA_lt : A < (2 * N + 1) * (N ^ 2 - 1) := by nlinarith
        exact ⟨by omega, fun hEq ↦ by omega⟩
    · rw [hxN] at hD_eq hDA hDB hdM hA_le
      by_cases hdN : d ≤ N
      · have hA_lt : A < (2 * N + 1) * (N ^ 2 - 1) := by nlinarith
        exact ⟨by omega, fun hEq ↦ by omega⟩
      · have hd_eq : d = N + 1 := by omega
        rw [hd_eq] at hD_eq hDA hDB hA_le
        have hk1 : 1 ≤ b0 - N + 2 := by nlinarith
        by_cases hk2 : 2 ≤ b0 - N + 2
        · have h2D : 2 ≤ D := by nlinarith
          have h2A : 2 * A ≤ (2 * N + 1) * (N ^ 2 - 1) := by nlinarith
          have hA_lt : A < (2 * N + 1) * (N ^ 2 - 1) := by nlinarith
          exact ⟨by omega, fun hEq ↦ by omega⟩
        · have hb0_eq : b0 = N - 1 := by omega
          rw [hb0_eq] at hD_eq hDB
          have hD_eq' : D = N - 1 := by linear_combination hD_eq
          rw [hD_eq'] at hDA hDB
          by_cases hN3 : 3 ≤ N
          · have h2A : 2 * A ≤ (2 * N + 1) * (N ^ 2 - 1) := by nlinarith
            have hA_lt : A < (2 * N + 1) * (N ^ 2 - 1) := by nlinarith
            exact ⟨by omega, fun hEq ↦ by omega⟩
          · have hN2 : N = 2 := by omega
            rw [hN2] at hDA hDB
            omega
    · rw [hxN] at hD_eq hDA hDB hdM hA_le
      by_cases hdN : d ≤ N - 2
      · have hA_lt : A < (2 * N + 1) * (N ^ 2 - 1) := by nlinarith
        exact ⟨by omega, fun hEq ↦ by omega⟩
      · have hd_eq : d = N - 1 := by omega
        rw [hd_eq] at hD_eq hDA hDB hA_le
        by_cases hD2 : 2 ≤ D
        · have h2A : 2 * A ≤ (2 * N + 1) * (N ^ 2 - 1) := by nlinarith
          have hA_lt : A < (2 * N + 1) * (N ^ 2 - 1) := by nlinarith
          exact ⟨by omega, fun hEq ↦ by omega⟩
        · have hD1' : D = 1 := by omega
          rw [hD1'] at hD_eq hDA hDB
          have hb0_eq : b0 = N := by nlinarith
          rw [hb0_eq] at hDB
          refine ⟨by nlinarith, fun hA_eq ↦ ⟨?_, ?_, hxN, hb0_eq, by omega⟩⟩
          · rw [hA_eq]
            ring
          · linear_combination hDB

private lemma int_sharp_bound_and_eq {n A B : ℤ} {a b : Fin 2 → ℤ} {C : ℝ}
    (h : CloseFactorizations 3 n A B a b C) :
    4 * A ≤ a 1 * (a 1 - 1) ^ 2 - 4 * a 1 ∧
      (4 * A = a 1 * (a 1 - 1) ^ 2 - 4 * a 1 →
        ∃ N : ℤ, 2 ≤ N ∧ a 1 = 2 * N + 1 ∧
          A = (2 * N + 1) * N ^ 2 - (2 * N + 1) ∧
          B = (2 * N - 1) * (N - 1) * (N + 1) + (2 * N - 1) ∧
          a 0 = N + 1 ∧ b 0 = N ∧ b 1 = 2 * N - 1) := by
  have ha1_5 : 5 ≤ a 1 := five_le_a_one h
  have hd1 : 1 ≤ b 1 - b 0 :=
    sub_pos.mpr (h.b_strictMono (show (0 : Fin 2) < 1 by decide))
  have hdM : b 1 - b 0 ≤ a 1 - a 0 - 1 := by
    have := diff_b_lt_diff_a h
    omega
  have hD1 : 1 ≤ skew (k := 3) a b 1 0 := skew_pos h (by decide)
  have hD_eq : skew (k := 3) a b 1 0 = (a 1 - a 0) * b 0 - a 0 * (b 1 - b 0) := by
    rw [skew_def]
    ring
  have hDA : skew (k := 3) a b 1 0 * A = a 1 * a 0 * (b 1 - b 0) := skew_mul_A h 1 0
  have hDB : skew (k := 3) a b 1 0 * B = (b 0 + (b 1 - b 0)) * b 0 * (a 1 - a 0) := by
    rw [skew_mul_B h 1 0]
    ring
  rcases Int.even_or_odd (a 1) with ⟨N, hN_eq⟩ | ⟨N, hN_eq⟩
  · have hM : a 1 = 2 * N := by omega
    have hN : 3 ≤ N := by omega
    have hlt := int_sharp_even_case N hN hM hd1 hdM hD1 hD_eq hDA h.one_le_A
    exact ⟨by omega, fun hEq ↦ by omega⟩
  · have hM : a 1 = 2 * N + 1 := by omega
    have hN : 2 ≤ N := by omega
    obtain ⟨hle, heq⟩ := int_sharp_odd_case N hN hM hd1 hdM hD1 hD_eq hDA hDB
      h.one_le_A h.B_le_A
    refine ⟨hle, fun hEq ↦ ?_⟩
    obtain ⟨hA_eq, hB_eq, ha0_eq, hb0_eq, hb1_eq⟩ := heq hEq
    exact ⟨N, hN, hM, hA_eq, hB_eq, ha0_eq, hb0_eq, by omega⟩

private lemma cubic_mono_on_ge_five {x y : ℝ} (hx : 5 ≤ x) (hy : 5 ≤ y) (hxy : x ≤ y) :
    x * (x - 1) ^ 2 / 4 - x ≤ y * (y - 1) ^ 2 / 4 - y ∧
      (x * (x - 1) ^ 2 / 4 - x = y * (y - 1) ^ 2 / 4 - y → x = y) := by
  have hdiff :
      (y * (y - 1) ^ 2 / 4 - y) - (x * (x - 1) ^ 2 / 4 - x) =
        (y - x) * ((y - 2) * y + (x - 2) * x + x * y - 3) / 4 := by
    ring
  have hy2 : 15 ≤ (y - 2) * y := by nlinarith
  have hx2 : 15 ≤ (x - 2) * x := by nlinarith
  have hxy2 : 25 ≤ x * y := by nlinarith
  have hnonneg :
      0 ≤ (y - x) * ((y - 2) * y + (x - 2) * x + x * y - 3) / 4 := by
    nlinarith
  refine ⟨by linarith, fun hEq ↦ ?_⟩
  have hzero : (y - x) * ((y - 2) * y + (x - 2) * x + x * y - 3) = 0 := by linarith
  nlinarith

/-! ### Main theorems for three close factorizations -/

/-- Sharp upper bound for three close factorizations: for $C \ge 5$, any tuple satisfying
`CloseFactorizations 3 n A B a b C` obeys $B \le A \le \frac{1}{4} C (C - 1)^2 - C$. -/
theorem thm0_sharp_bound (n A B : ℤ) (a b : Fin 2 → ℤ) (C : ℝ) (hC : 5 ≤ C)
    (h : CloseFactorizations 3 n A B a b C) :
    B ≤ A ∧ (A : ℝ) ≤ C * (C - 1) ^ 2 / 4 - C := by
  obtain ⟨hIntBound, _⟩ := int_sharp_bound_and_eq h
  have hcast : ((4 * A : ℤ) : ℝ) ≤ ((a 1 * (a 1 - 1) ^ 2 - 4 * a 1 : ℤ) : ℝ) :=
    Int.cast_le.mpr hIntBound
  push_cast at hcast
  have hM5 : (5 : ℝ) ≤ (a 1 : ℝ) := by exact_mod_cast five_le_a_one h
  have hMC : (a 1 : ℝ) ≤ C := h.a_le_C 1
  obtain ⟨hMono, _⟩ := cubic_mono_on_ge_five hM5 hC hMC
  exact ⟨h.B_le_A, by linarith⟩

/-- Upper bound for three close factorizations: for $C \ge 5$, any tuple satisfying
`CloseFactorizations 3 n A B a b C` obeys $B \le A \le \frac{1}{4} C (C - 1)^2$. -/
theorem thm0_bound (n A B : ℤ) (a b : Fin 2 → ℤ) (C : ℝ) (hC : 5 ≤ C)
    (h : CloseFactorizations 3 n A B a b C) :
    B ≤ A ∧ (A : ℝ) ≤ C * (C - 1) ^ 2 / 4 := by
  obtain ⟨hBA, hSharp⟩ := thm0_sharp_bound n A B a b C hC h
  exact ⟨hBA, by linarith⟩

/-- Strict upper bound for three close factorizations: for $C \ge 5$, any tuple satisfying
`CloseFactorizations 3 n A B a b C` satisfies $A < \frac{1}{4} C (C - 1)^2$. -/
theorem thm0_strict_bound (n A B : ℤ) (a b : Fin 2 → ℤ) (C : ℝ) (hC : 5 ≤ C)
    (h : CloseFactorizations 3 n A B a b C) :
    (A : ℝ) < C * (C - 1) ^ 2 / 4 := by
  obtain ⟨_, hSharp⟩ := thm0_sharp_bound n A B a b C hC h
  linarith

/-- Counterexample refuting attainment of $\frac{1}{4} C (C - 1)^2$ at $C = 5 = 2 \cdot 2 + 1$:
no three close factorizations with $C = 5$ attain $A = 20$. -/
theorem thm0_not_attained_at_five :
    ¬ ∃ (n A B : ℤ) (a b : Fin 2 → ℤ),
      CloseFactorizations 3 n A B a b 5 ∧ (A : ℝ) = 5 * (5 - 1 : ℝ) ^ 2 / 4 := by
  rintro ⟨n, A, B, a, b, h, hA⟩
  obtain ⟨_, hSharp⟩ := thm0_sharp_bound n A B a b 5 (by norm_num) h
  linarith

/-- Repaired sharp characterization for three close factorizations with $C \ge 5$:
$B \le A \le \frac{1}{4} C (C - 1)^2 - C$, and equality $A = \frac{1}{4} C (C - 1)^2 - C$ holds
if and only if $C = 2N + 1$ for an integer $N \ge 2$ and $(n, A, B, a, b)$ has the explicit
three-factorization form. -/
theorem thm0_repaired (n A B : ℤ) (a b : Fin 2 → ℤ) (C : ℝ) (hC : 5 ≤ C)
    (h : CloseFactorizations 3 n A B a b C) :
    (B ≤ A ∧ (A : ℝ) ≤ C * (C - 1) ^ 2 / 4 - C) ∧
      ((A : ℝ) = C * (C - 1) ^ 2 / 4 - C ↔
        ∃ N : ℤ, 2 ≤ N ∧ C = 2 * N + 1 ∧
          A = (2 * N + 1) * N ^ 2 - (2 * N + 1) ∧
          B = (2 * N - 1) * (N - 1) * (N + 1) + (2 * N - 1) ∧
          a 0 = N + 1 ∧ a 1 = 2 * N + 1 ∧ b 0 = N ∧ b 1 = 2 * N - 1 ∧ n = A * B) := by
  refine ⟨thm0_sharp_bound n A B a b C hC h, ?_⟩
  constructor
  · intro hAtt
    obtain ⟨hIntBound, hIntEq⟩ := int_sharp_bound_and_eq h
    have hcast : ((4 * A : ℤ) : ℝ) ≤ ((a 1 * (a 1 - 1) ^ 2 - 4 * a 1 : ℤ) : ℝ) :=
      Int.cast_le.mpr hIntBound
    push_cast at hcast
    have hM5 : (5 : ℝ) ≤ (a 1 : ℝ) := by exact_mod_cast five_le_a_one h
    have hMC : (a 1 : ℝ) ≤ C := h.a_le_C 1
    obtain ⟨hMono, hEqC⟩ := cubic_mono_on_ge_five hM5 hC hMC
    have hMC_eq : (a 1 : ℝ) = C := hEqC (by linarith)
    have hRealEq : (4 * A : ℤ) = ((a 1 * (a 1 - 1) ^ 2 - 4 * a 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hIntEq' : 4 * A = a 1 * (a 1 - 1) ^ 2 - 4 * a 1 := Int.cast_injective hRealEq
    obtain ⟨N, hN2, ha1_eq, hA_eq, hB_eq, ha0_eq, hb0_eq, hb1_eq⟩ := hIntEq hIntEq'
    have hC_eq : C = 2 * (N : ℝ) + 1 := by
      rw [← hMC_eq, ha1_eq]
      push_cast
      ring
    exact ⟨N, hN2, hC_eq, hA_eq, hB_eq, ha0_eq, ha1_eq, hb0_eq, hb1_eq, h.eq_mul⟩
  · rintro ⟨N, _, hC_eq, hA_eq, _⟩
    rw [hC_eq, hA_eq]
    push_cast
    ring

/-- Explicit extremal family for three close factorizations: for every integer $N \ge 2$, the
displayed three-factorization tuple satisfies `CloseFactorizations` at $C = 2N + 1$ and attains
$A = \frac{1}{4} C (C - 1)^2 - C$. -/
theorem thm0_extremal_family (N : ℤ) (hN : 2 ≤ N) :
    CloseFactorizations 3
      (((2 * N + 1) * N ^ 2 - (2 * N + 1)) *
        ((2 * N - 1) * (N - 1) * (N + 1) + (2 * N - 1)))
      ((2 * N + 1) * N ^ 2 - (2 * N + 1))
      ((2 * N - 1) * (N - 1) * (N + 1) + (2 * N - 1))
      ![N + 1, 2 * N + 1] ![N, 2 * N - 1] ((2 * N + 1 : ℤ) : ℝ) ∧
    (((2 * N + 1) * N ^ 2 - (2 * N + 1) : ℤ) : ℝ) =
      ((2 * N + 1 : ℤ) : ℝ) * (((2 * N + 1 : ℤ) : ℝ) - 1) ^ 2 / 4 -
        ((2 * N + 1 : ℤ) : ℝ) := by
  set A : ℤ := (2 * N + 1) * N ^ 2 - (2 * N + 1)
  set B : ℤ := (2 * N - 1) * (N - 1) * (N + 1) + (2 * N - 1)
  set a : Fin 2 → ℤ := ![N + 1, 2 * N + 1]
  set b : Fin 2 → ℤ := ![N, 2 * N - 1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩, ?_⟩
  · have hB_eq : B = (2 * N - 1) * N ^ 2 := by ring
    nlinarith
  · have hAB_eq : A - B = 2 * N * (N - 1) - 1 := by ring
    nlinarith
  · rw [Fin.forall_fin_two]
    dsimp [a]
    exact ⟨⟨by omega, by exact_mod_cast (by omega : N + 1 ≤ 2 * N + 1)⟩,
      ⟨by omega, le_rfl⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]; omega
  · rw [Fin.forall_fin_two]
    dsimp [b]
    exact ⟨⟨by omega, by exact_mod_cast (by omega : N ≤ 2 * N + 1)⟩,
      ⟨by omega, by exact_mod_cast (by omega : 2 * N - 1 ≤ 2 * N + 1)⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b]; omega
  · rw [Fin.forall_fin_two]
    exact ⟨by dsimp [A, B, a, b]; ring, by dsimp [A, B, a, b]; ring⟩
  · push_cast [A]
    ring

/-- Existential attainment characterization for three close factorizations: for $C \ge 5$, there
exists a tuple satisfying `CloseFactorizations 3 n A B a b C` and $A = \frac{1}{4} C (C - 1)^2 - C$
if and only if $C = 2N + 1$ for an integer $N \ge 2$. -/
theorem thm0_attainment_iff (C : ℝ) (hC : 5 ≤ C) :
    (∃ (n A B : ℤ) (a b : Fin 2 → ℤ),
      CloseFactorizations 3 n A B a b C ∧ (A : ℝ) = C * (C - 1) ^ 2 / 4 - C) ↔
      ∃ N : ℤ, 2 ≤ N ∧ C = 2 * N + 1 := by
  constructor
  · rintro ⟨n, A, B, a, b, h, hAtt⟩
    obtain ⟨N, hN, hC_eq, _⟩ := (thm0_repaired n A B a b C hC h).2.mp hAtt
    exact ⟨N, hN, hC_eq⟩
  · rintro ⟨N, _, hC_eq⟩
    have hN2 : 2 ≤ N := by
      have h5 : ((5 : ℤ) : ℝ) ≤ ((2 * N + 1 : ℤ) : ℝ) := by
        push_cast
        exact hC_eq ▸ hC
      have h5' : (5 : ℤ) ≤ 2 * N + 1 := Int.cast_le.mp h5
      omega
    obtain ⟨hClose, hAtt⟩ := thm0_extremal_family N hN2
    have hC_cast : ((2 * N + 1 : ℤ) : ℝ) = C := by
      push_cast
      exact hC_eq.symm
    rw [hC_cast] at hClose hAtt
    exact ⟨_, _, _, _, _, hClose, hAtt⟩

end Papers.arxiv_2508_02818

end
