module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marija Bliznac Trebješanin, "On
   Diophantine triples containing a triangular number", arXiv:2510.26617 (v1),
   https://arxiv.org/abs/2510.26617v1, DOI: https://doi.org/10.1515/ms-2025-1077. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26617.DeshpandeQuadruple
public import Papers.arxiv_2510_26617.TriangularRecurrences
public import Papers.arxiv_2510_26617.TriangularClosedForms

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Constructing Infinite Families of $D(m^2)$-Triples of Triangular Numbers

This module formalizes the reduction equations, second-step specializations, inductive family of
$D(m^2)$-triples, Theorem 1, and concluding non-exhaustiveness remarks of Marija Bliznac
Trebješanin, *On Diophantine triples containing a triangular number* (`arXiv:2510.26617` v1).

Building on the initial $D(m^2)$-pair $\{T_n, T_{n + 4m}\}$, parameter $r_1$
(`Papers.arxiv_2510_26617.triParamR1`), and recursive sequences $s_k$
(`Papers.arxiv_2510_26617.triParamS`), $N_k$ (`Papers.arxiv_2510_26617.triIndexN`), and $t_k$
(`Papers.arxiv_2510_26617.triParamT`) from `Papers.arxiv_2510_26617.TriangularRecurrences`,
together with the real radical closed forms from
`Papers.arxiv_2510_26617.TriangularClosedForms`, we establish the inductive reduction identities
showing that every three-element set $\{T_{N_0}, T_{N_{k+1}}, T_{N_{k+2}}\}$
(`Papers.arxiv_2510_26617.triDiophantineTriple`) is a $D(m^2)$-triple of positive triangular
numbers containing $T_n$, deduce Theorem 1, provide a non-vacuity witness for the standing
hypotheses, and prove that the infinite and sporadic non-constructed triples from the concluding
Remark never arise from `Papers.arxiv_2510_26617.triDiophantineTriple` for any positive
parameters.

## Main declarations

- **Reduction equations, second-step specializations, and $D(m^2)$-triple family**:
  `Papers.arxiv_2510_26617.two_mul_triIndexN_add_one_mul_polygonalNumber_three`,
  `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_succ_mul`,
  `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_zero_mul_add_two`,
  `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_succ_mul_add_two`,
  `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_zero_mul_two`,
  `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_zero_mul_three`,
  `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_two_mul_three`,
  `Papers.arxiv_2510_26617.triDiophantineTriple`,
  `Papers.arxiv_2510_26617.triDiophantineTriple_def`,
  `Papers.arxiv_2510_26617.triDiophantineTriple_zero`,
  `Papers.arxiv_2510_26617.isDiophantineTuple_triDiophantineTriple`,
  `Papers.arxiv_2510_26617.isDiophantineTuple_triIndexN_zero_two_three`,
  `Papers.arxiv_2510_26617.mem_triDiophantineTriple_self`,
  `Papers.arxiv_2510_26617.forall_mem_triDiophantineTriple_exists_polygonalNumber_three`,
  `Papers.arxiv_2510_26617.injective_triDiophantineTriple`,
  `Papers.arxiv_2510_26617.standing_hypotheses_witness`.
- **Infinitude theorem (Theorem 1)**:
  `Papers.arxiv_2510_26617.infinite_isDiophantineTuple_polygonalNumber_three`.
- **Non-exhaustiveness witnesses (Remark)**:
  `Papers.arxiv_2510_26617.polygonalNumber_three_add_four_mul_mem_triDiophantineTriple_zero`,
  `Papers.arxiv_2510_26617.triDiophantineTriple_ne_add_four_mul`,
  `Papers.arxiv_2510_26617.isDiophantineTuple_polygonalNumber_three_1_15_90`,
  `Papers.arxiv_2510_26617.le_of_mem_polygonalNumber_three_1_15_90`,
  `Papers.arxiv_2510_26617.ne_triDiophantineTriple_1_15_90`,
  `Papers.arxiv_2510_26617.ne_triDiophantineTriple_1_15_90_of_pos`,
  `Papers.arxiv_2510_26617.isDiophantineTuple_polygonalNumber_three_2_15_153`,
  `Papers.arxiv_2510_26617.le_of_mem_polygonalNumber_three_2_15_153`,
  `Papers.arxiv_2510_26617.ne_triDiophantineTriple_2_15_153`,
  `Papers.arxiv_2510_26617.ne_triDiophantineTriple_2_15_153_of_pos`,
  `Papers.arxiv_2510_26617.isDiophantineTuple_polygonalNumber_three_1_63_370`,
  `Papers.arxiv_2510_26617.le_of_mem_polygonalNumber_three_1_63_370`,
  `Papers.arxiv_2510_26617.ne_triDiophantineTriple_1_63_370`,
  `Papers.arxiv_2510_26617.ne_triDiophantineTriple_1_63_370_of_pos`.

## Source correspondence

* `arxiv_sub.tex`:
  * Theorem 1 (`\label{tm_1}`, lines 63–65):
    `Papers.arxiv_2510_26617.infinite_isDiophantineTuple_polygonalNumber_three`.
  * Section 2 (`\label{sec_prvi}`, lines 69–155; recurrences imported from
    `Papers.arxiv_2510_26617.TriangularRecurrences` and radical closed forms imported from
    `Papers.arxiv_2510_26617.TriangularClosedForms`):
    * Second-step triple $\{T_{N_0}, T_{N_2}, T_{N_3}\}$ and its pairwise square identities
      (`lines 80–85`): `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_zero_mul_two`,
      `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_zero_mul_three`,
      `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_two_mul_three`,
      `Papers.arxiv_2510_26617.isDiophantineTuple_triIndexN_zero_two_three`.
    * Inductive square identities \eqref{eq_s}–\eqref{eq_t} and reduction equations
      \eqref{jedn_s} and (5) (`lines 117–154`):
      `Papers.arxiv_2510_26617.two_mul_triIndexN_add_one_mul_polygonalNumber_three`,
      `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_succ_mul`,
      `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_zero_mul_add_two`,
      `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_succ_mul_add_two`,
      `Papers.arxiv_2510_26617.triDiophantineTriple`,
      `Papers.arxiv_2510_26617.triDiophantineTriple_zero`,
      `Papers.arxiv_2510_26617.isDiophantineTuple_triDiophantineTriple`,
      `Papers.arxiv_2510_26617.mem_triDiophantineTriple_self`,
      `Papers.arxiv_2510_26617.forall_mem_triDiophantineTriple_exists_polygonalNumber_three`,
      `Papers.arxiv_2510_26617.injective_triDiophantineTriple`,
      `Papers.arxiv_2510_26617.standing_hypotheses_witness`.
  * Remark (`lines 156–160`):
    `Papers.arxiv_2510_26617.polygonalNumber_three_add_four_mul_mem_triDiophantineTriple_zero`,
    `Papers.arxiv_2510_26617.triDiophantineTriple_ne_add_four_mul`,
    `Papers.arxiv_2510_26617.isDiophantineTuple_polygonalNumber_three_1_15_90`,
    `Papers.arxiv_2510_26617.le_of_mem_polygonalNumber_three_1_15_90`,
    `Papers.arxiv_2510_26617.ne_triDiophantineTriple_1_15_90`,
    `Papers.arxiv_2510_26617.ne_triDiophantineTriple_1_15_90_of_pos`,
    `Papers.arxiv_2510_26617.isDiophantineTuple_polygonalNumber_three_2_15_153`,
    `Papers.arxiv_2510_26617.le_of_mem_polygonalNumber_three_2_15_153`,
    `Papers.arxiv_2510_26617.ne_triDiophantineTriple_2_15_153`,
    `Papers.arxiv_2510_26617.ne_triDiophantineTriple_2_15_153_of_pos`,
    `Papers.arxiv_2510_26617.isDiophantineTuple_polygonalNumber_three_1_63_370`,
    `Papers.arxiv_2510_26617.le_of_mem_polygonalNumber_three_1_63_370`,
    `Papers.arxiv_2510_26617.ne_triDiophantineTriple_1_63_370`,
    `Papers.arxiv_2510_26617.ne_triDiophantineTriple_1_63_370_of_pos`.

## Formalization notes

* **Section 2, line 130 (`arxiv_sub.tex`)**: $8 T_n + 1 = (2N + 1)^2$
  has capitalization slip $N$ for $n$ on the right-hand side (formalized as
  `Papers.arxiv_2510_26617.eight_mul_polygonalNumber_three_add_one` in
  `Papers.arxiv_2510_26617.DeshpandeQuadruple`).
* See `Papers.arxiv_2510_26617.DeshpandeQuadruple` (lines 55–57, $T_{n+m}$ for $T_{n+4m}$) and
  `Papers.arxiv_2510_26617.TriangularClosedForms` (line 108, omitted $k \ge 1$ guard on the closed
  form of $N_k$) for the two source-statement notes and repairs.
-/

public section

namespace Papers.arxiv_2510_26617

open PaperLib

private lemma two_mul_polygonalNumber_three_int (x : ℕ) :
    2 * (Nat.polygonalNumber 3 x : ℤ) = (x : ℤ) * ((x : ℤ) + 1) := by
  rw [Nat.coe_polygonalNumber (by decide : 2 ≤ 3)]
  have h := Nat.two_mul_genPolygonal 3 (x : ℤ)
  push_cast at h
  linarith

private lemma eight_mul_polygonalNumber_three_add_one_int (x : ℕ) :
    8 * (Nat.polygonalNumber 3 x : ℤ) + 1 = (2 * (x : ℤ) + 1) ^ 2 := by
  exact_mod_cast eight_mul_polygonalNumber_three_add_one x

/-! ### Reduction equations and inductive $D(m^2)$-triple identities -/

private lemma two_mul_triIndexN_succ_add_one_mul_polygonalNumber_three (m n : ℕ) :
    ∀ j : ℕ,
      (2 * (triIndexN m n (j + 1) : ℤ) + 1) * (Nat.polygonalNumber 3 n : ℤ) =
        triParamS m n (j + 1) - triParamS m n j * (2 * (n : ℤ) + 1)
  | 0 => by
    rw [zero_add, triIndexN_one, triParamS_one, triParamS_zero]
    have htn := two_mul_polygonalNumber_three_int n
    have hr1 : 2 * (triParamR1 m n : ℤ) =
        (n : ℤ) ^ 2 + (4 * (m : ℤ) + 1) * (n : ℤ) + 2 * (m : ℤ) := by
      exact_mod_cast two_mul_triParamR1 m n
    push_cast
    nlinarith
  | 1 => by
    change (2 * (triIndexN m n 2 : ℤ) + 1) * (Nat.polygonalNumber 3 n : ℤ) =
      triParamS m n (0 + 2) - triParamS m n 1 * (2 * (n : ℤ) + 1)
    rw [triIndexN_two, triParamS_succ_succ, zero_add, triParamS_one, triParamS_zero]
    have htn := two_mul_polygonalNumber_three_int n
    have h8 := eight_mul_polygonalNumber_three_add_one_int n
    have hr1 : 2 * (triParamR1 m n : ℤ) =
        (n : ℤ) ^ 2 + (4 * (m : ℤ) + 1) * (n : ℤ) + 2 * (m : ℤ) := by
      exact_mod_cast two_mul_triParamR1 m n
    push_cast
    nlinarith
  | j + 2 => by
    have ih := two_mul_triIndexN_succ_add_one_mul_polygonalNumber_three m n j
    have hrec := coe_triIndexN_add_two (m := m) (n := n) (k := j + 1) (by omega)
    have h8 := eight_mul_polygonalNumber_three_add_one_int n
    rw [hrec]
    have hs1 : triParamS m n (j + 3) - triParamS m n (j + 2) * (2 * (n : ℤ) + 1) =
        triParamS m n (j + 2) * (2 * (n : ℤ) + 1) - triParamS m n (j + 1) := by
      rw [triParamS_succ_succ (m := m) (n := n) (k := j + 1)]; ring
    have hs2 : triParamS m n (j + 2) * (2 * (n : ℤ) + 1) - triParamS m n (j + 1) =
        2 * triParamS m n (j + 1) * ((2 * (n : ℤ) + 1) ^ 2 - 1) +
          (triParamS m n (j + 1) - triParamS m n j * (2 * (n : ℤ) + 1)) := by
      rw [triParamS_succ_succ (m := m) (n := n) (k := j)]; ring
    rw [hs1, hs2, ← ih]
    linarith [show (2 * (8 * triParamS m n (j + 1) + (triIndexN m n (j + 1) : ℤ)) + 1) *
          (Nat.polygonalNumber 3 n : ℤ) =
        2 * triParamS m n (j + 1) * (8 * (Nat.polygonalNumber 3 n : ℤ)) +
          (2 * (triIndexN m n (j + 1) : ℤ) + 1) * (Nat.polygonalNumber 3 n : ℤ) by ring,
      congrArg (2 * triParamS m n (j + 1) * ·) h8]

/-- Linear reduction identity $(2 N_k + 1) T_{N_0} = s_k - s_{k-1} (2 N_0 + 1)$ for all
$m, n \in \mathbb{N}$ and $k \ge 1$. -/
theorem two_mul_triIndexN_add_one_mul_polygonalNumber_three (m n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (2 * (triIndexN m n k : ℤ) + 1) * (Nat.polygonalNumber 3 (triIndexN m n 0) : ℤ) =
      triParamS m n k - triParamS m n (k - 1) * (2 * (triIndexN m n 0) + 1) := by
  cases k with
  | zero => omega
  | succ j =>
    simpa [triIndexN_zero] using two_mul_triIndexN_succ_add_one_mul_polygonalNumber_three m n j

private lemma triParamS_zero_right (m : ℕ) : ∀ k : ℕ, triParamS m 0 k = (m : ℤ)
  | 0 => by rw [triParamS_zero]; have h := two_mul_triParamR1 m 0; omega
  | 1 => by rw [triParamS_one]; have h := two_mul_triParamR1 m 0; omega
  | j + 2 => by
    rw [triParamS_succ_succ, triParamS_zero_right m (j + 1), triParamS_zero_right m j]
    norm_num; ring

private lemma triIndexN_zero_right (m : ℕ) : ∀ k : ℕ, triIndexN m 0 k = 4 * k * m
  | 0 => by simp
  | 1 => by simp
  | 2 => by rw [triIndexN_two]; have h := two_mul_triParamR1 m 0; omega
  | j + 3 => by
    rw [triIndexN_succ_succ_succ, triParamS_zero_right, Int.toNat_natCast,
      triIndexN_zero_right m (j + 1)]
    ring

private lemma triParamT_zero_right (m k : ℕ) :
    triParamT m 0 k = 8 * (k : ℤ) * ((k : ℤ) + 1) * (m : ℤ) ^ 2 + (2 * (k : ℤ) + 1) * (m : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [triParamT_succ, ih, triParamS_zero_right, triIndexN_zero_right]
    push_cast; ring

private lemma polygonalNumber_three_triIndexN_succ_mul_of_pos (m : ℕ) {n k : ℕ}
    (hn : 0 < n) (hk : 1 ≤ k) :
    (Nat.polygonalNumber 3 (triIndexN m n (k + 1)) : ℤ) * (2 * (triIndexN m n k : ℤ) + 1) =
      triParamS m n k + triParamT m n k * (2 * (triIndexN m n (k + 1) : ℤ) + 1) := by
  suffices hR : ((Nat.polygonalNumber 3 (triIndexN m n (k + 1)) : ℤ) *
        (2 * (triIndexN m n k : ℤ) + 1) : ℝ) =
      (triParamS m n k + triParamT m n k * (2 * (triIndexN m n (k + 1) : ℤ) + 1) : ℝ) by
    exact_mod_cast hR
  push_cast
  set D := Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))
  have hD_ne : D ≠ 0 := (sqrt_mul_add_one_pos hn).ne'
  have hD2 : D ^ 2 = (n : ℝ) * ((n : ℝ) + 1) := sq_sqrt_mul_add_one n
  set A := triAlpha n
  set B := triBeta n
  set u := triLambdaOne m n * A ^ k
  set v := triLambdaTwo m n * B ^ k
  have hAB : A * B = 1 := triAlpha_mul_triBeta n
  have huv : u * v = triLambdaOne m n * triLambdaTwo m n := by
    calc u * v = triLambdaOne m n * triLambdaTwo m n * (A * B) ^ k := by
          dsimp [u, v]; rw [mul_pow]; ring
      _ = triLambdaOne m n * triLambdaTwo m n := by rw [hAB, one_pow, mul_one]
  have hsk : (triParamS m n k : ℝ) = A * u + B * v := by
    rw [coe_triParamS_eq_real m n k]; dsimp [u, v, A, B]; ring
  have h2Nk : 2 * (triIndexN m n k : ℝ) + 1 = 4 / D * (u - v) := by
    rw [coe_triIndexN_eq_real hn hk, eight_mul_triAlpha_div_sq_sub_one hn]
    dsimp [u, v, A, B, D]; field_simp [hD_ne]; ring
  have h2Nk1 : 2 * (triIndexN m n (k + 1) : ℝ) + 1 = 4 / D * (A * u - B * v) := by
    rw [coe_triIndexN_eq_real hn (by omega : 1 ≤ k + 1), eight_mul_triAlpha_div_sq_sub_one hn]
    dsimp [u, v, A, B, D]; field_simp [hD_ne]; ring
  have hTNk1 : 8 * (Nat.polygonalNumber 3 (triIndexN m n (k + 1)) : ℝ) =
      16 / D ^ 2 * (A * u - B * v) ^ 2 - 1 := by
    have h8 : 8 * (Nat.polygonalNumber 3 (triIndexN m n (k + 1)) : ℝ) + 1 =
        (2 * (triIndexN m n (k + 1) : ℝ) + 1) ^ 2 := by
      exact_mod_cast eight_mul_polygonalNumber_three_add_one_int (triIndexN m n (k + 1))
    rw [h2Nk1] at h8; field_simp [hD_ne] at h8 ⊢; linarith
  have htk : (triParamT m n k : ℝ) =
      2 / D ^ 2 * (A * u ^ 2 + B * v ^ 2 - A * triLambdaOne m n ^ 2 - B * triLambdaTwo m n ^ 2) +
        (m : ℝ) := by
    rw [coe_triParamT_eq_real hn k]
    have ha_ne : A ≠ 0 := (triAlpha_pos n).ne'
    have hsqA : triAlpha n ^ 2 - 1 = 4 * D * A := triAlpha_sq_sub_one_eq n
    have hu2 : triLambdaOne m n ^ 2 * triAlpha n ^ (2 * k) = u ^ 2 := by
      dsimp [u, A]; rw [mul_pow, ← pow_mul]; ring
    have hv2 : triLambdaTwo m n ^ 2 * triBeta n ^ (2 * k) = v ^ 2 := by
      dsimp [v, B]; rw [mul_pow, ← pow_mul]; ring
    rw [hsqA]
    dsimp only [A, B] at hu2 hv2 ha_ne hAB ⊢
    field_simp [hD_ne, ha_ne]
    linear_combination 32 * triAlpha n ^ 2 * hu2 + 32 * hv2 -
      32 * (v ^ 2 - triLambdaTwo m n ^ 2) * hAB
  apply mul_left_cancel₀ (pow_ne_zero 3 hD_ne)
  apply mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0)
  have hLHS : 8 * (D ^ 3 * ((Nat.polygonalNumber 3 (triIndexN m n (k + 1)) : ℝ) *
        (2 * (triIndexN m n k : ℝ) + 1))) =
      64 * (A * u - B * v) ^ 2 * (u - v) - 4 * D ^ 2 * (u - v) := by
    calc 8 * (D ^ 3 * ((Nat.polygonalNumber 3 (triIndexN m n (k + 1)) : ℝ) *
          (2 * (triIndexN m n k : ℝ) + 1)))
      _ = D ^ 3 * (8 * (Nat.polygonalNumber 3 (triIndexN m n (k + 1)) : ℝ)) *
            (2 * (triIndexN m n k : ℝ) + 1) := by ring
      _ = 64 * (A * u - B * v) ^ 2 * (u - v) - 4 * D ^ 2 * (u - v) := by
        rw [hTNk1, h2Nk]; field_simp [hD_ne]; ring
  have hRHS : 8 * (D ^ 3 * ((triParamS m n k : ℝ) +
        (triParamT m n k : ℝ) * (2 * (triIndexN m n (k + 1) : ℝ) + 1))) =
      8 * D ^ 3 * (A * u + B * v) +
        64 * (A * u ^ 2 + B * v ^ 2 - A * triLambdaOne m n ^ 2 - B * triLambdaTwo m n ^ 2) *
          (A * u - B * v) +
        32 * (m : ℝ) * D ^ 2 * (A * u - B * v) := by
    rw [hsk, htk, h2Nk1]; field_simp [hD_ne]; ring
  rw [hLHS, hRHS]
  have hcub : 64 * (A * u - B * v) ^ 2 * (u - v) -
        64 * (A * u ^ 2 + B * v ^ 2) * (A * u - B * v) =
      -(64 * (A + B) * (u * v) * (A * u - B * v)) := by ring
  suffices hzero :
      (64 * (A * u - B * v) ^ 2 * (u - v) -
        64 * (A * u ^ 2 + B * v ^ 2) * (A * u - B * v)) -
      4 * D ^ 2 * (u - v) - 8 * D ^ 3 * (A * u + B * v) +
      64 * (A * triLambdaOne m n ^ 2 + B * triLambdaTwo m n ^ 2) * (A * u - B * v) -
      32 * (m : ℝ) * D ^ 2 * (A * u - B * v) = 0 by linarith
  rw [hcub, huv]
  dsimp only [A, B]
  rw [triAlpha_def, triBeta_def, triLambdaOne_def, triLambdaTwo_def]
  linear_combination -16 * D ^ 2 * (u - v) * hD2

/-- Reduction identity $T_{N_{k+1}} (2 N_k + 1) = s_k + t_k (2 N_{k+1} + 1)$ for all
$m, n \in \mathbb{N}$ and $k \ge 1$. -/
theorem polygonalNumber_three_triIndexN_succ_mul (m n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (Nat.polygonalNumber 3 (triIndexN m n (k + 1)) : ℤ) * (2 * (triIndexN m n k : ℤ) + 1) =
      triParamS m n k + triParamT m n k * (2 * (triIndexN m n (k + 1) : ℤ) + 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [triParamS_zero_right, triParamT_zero_right, triIndexN_zero_right, triIndexN_zero_right]
    have htn := two_mul_polygonalNumber_three_int (4 * (k + 1) * m)
    push_cast at htn ⊢
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination (2 * (4 * (k : ℤ) * (m : ℤ)) + 1) * htn
  · exact polygonalNumber_three_triIndexN_succ_mul_of_pos m hn hk

private lemma polygonalNumber_three_triIndexN_add_two_int (m n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (Nat.polygonalNumber 3 (triIndexN m n (k + 2)) : ℤ) =
      32 * triParamS m n k ^ 2 + 4 * triParamS m n k * (2 * (triIndexN m n k : ℤ) + 1) +
        (Nat.polygonalNumber 3 (triIndexN m n k) : ℤ) := by
  rw [triIndexN_add_two hk, polygonalNumber_three_eight_mul_add]
  push_cast
  rw [coe_toNat_triParamS]

/-- Square identity $T_{N_0} T_{N_{k+2}} + m^2 = s_{k+1}^2$ for all $m, n, k \in \mathbb{N}$. -/
theorem polygonalNumber_three_triIndexN_zero_mul_add_two (m n : ℕ) :
    ∀ k : ℕ,
      (Nat.polygonalNumber 3 (triIndexN m n 0) : ℤ) *
          (Nat.polygonalNumber 3 (triIndexN m n (k + 2)) : ℤ) + (m : ℤ) ^ 2 =
        triParamS m n (k + 1) ^ 2
  | 0 => by
    simpa [triIndexN_zero, triIndexN_two, triParamS_one] using
      polygonalNumber_three_mul_eight_r1_add_sq m n
  | j + 1 => by
    have hbase : (Nat.polygonalNumber 3 n : ℤ) *
        (Nat.polygonalNumber 3 (triIndexN m n (j + 1)) : ℤ) + (m : ℤ) ^ 2 =
          triParamS m n j ^ 2 := by
      rcases h : j with _ | j'
      · simpa [triIndexN_one, triParamS_zero] using
          (by exact_mod_cast polygonalNumber_three_mul_add_four_mul_add_sq m n :
            (Nat.polygonalNumber 3 n : ℤ) * (Nat.polygonalNumber 3 (n + 4 * m) : ℤ) +
              (m : ℤ) ^ 2 = (triParamR1 m n : ℤ) ^ 2)
      · simpa [triIndexN_zero] using polygonalNumber_three_triIndexN_zero_mul_add_two m n j'
    have hshift := polygonalNumber_three_triIndexN_add_two_int m n (k := j + 1) (by omega)
    have hred := two_mul_triIndexN_succ_add_one_mul_polygonalNumber_three m n j
    have h8 := eight_mul_polygonalNumber_three_add_one_int n
    rw [triIndexN_zero, show j + 1 + 2 = (j + 1) + 2 from rfl, hshift, triParamS_succ_succ]
    linear_combination 4 * triParamS m n (j + 1) * hred + hbase +
      4 * triParamS m n (j + 1) ^ 2 * h8

/-- Square identity $T_{N_{k+1}} T_{N_{k+2}} + m^2 = t_{k+1}^2$ for all $m, n, k \in \mathbb{N}$. -/
theorem polygonalNumber_three_triIndexN_succ_mul_add_two (m n : ℕ) :
    ∀ k : ℕ,
      (Nat.polygonalNumber 3 (triIndexN m n (k + 1)) : ℤ) *
          (Nat.polygonalNumber 3 (triIndexN m n (k + 2)) : ℤ) + (m : ℤ) ^ 2 =
        triParamT m n (k + 1) ^ 2
  | 0 => by
    rw [zero_add, zero_add, triIndexN_one, triIndexN_two, triParamT_one]
    exact polygonalNumber_three_add_four_mul_mul_eight_r1_add_sq m n
  | j + 1 => by
    have ih := polygonalNumber_three_triIndexN_succ_mul_add_two m n j
    have hshift := polygonalNumber_three_triIndexN_add_two_int m n (k := j + 1) (by omega)
    have hred := polygonalNumber_three_triIndexN_succ_mul m n (k := j + 1) (by omega)
    have h8 := eight_mul_polygonalNumber_three_add_one_int (triIndexN m n (j + 2))
    rw [show j + 1 + 2 = (j + 1) + 2 from rfl, hshift, triParamT_succ (k := j + 1)]
    linear_combination 4 * triParamS m n (j + 1) * hred + ih +
      4 * triParamS m n (j + 1) ^ 2 * h8

/-- Second-step square identity $T_{N_0} T_{N_2} + m^2 = s_1^2$ for all $m, n \in \mathbb{N}$. -/
theorem polygonalNumber_three_triIndexN_zero_mul_two (m n : ℕ) :
    (Nat.polygonalNumber 3 (triIndexN m n 0) : ℤ) *
        (Nat.polygonalNumber 3 (triIndexN m n 2) : ℤ) + (m : ℤ) ^ 2 =
      triParamS m n 1 ^ 2 :=
  polygonalNumber_three_triIndexN_zero_mul_add_two m n 0

/-- Second-step square identity $T_{N_0} T_{N_3} + m^2 = (2 s_1 (2 N_0 + 1) - r_1)^2$ for all
$m, n \in \mathbb{N}$. -/
theorem polygonalNumber_three_triIndexN_zero_mul_three (m n : ℕ) :
    (Nat.polygonalNumber 3 (triIndexN m n 0) : ℤ) *
        (Nat.polygonalNumber 3 (triIndexN m n 3) : ℤ) + (m : ℤ) ^ 2 =
      (2 * triParamS m n 1 * (2 * (triIndexN m n 0 : ℤ) + 1) - (triParamR1 m n : ℤ)) ^ 2 := by
  calc (Nat.polygonalNumber 3 (triIndexN m n 0) : ℤ) *
        (Nat.polygonalNumber 3 (triIndexN m n 3) : ℤ) + (m : ℤ) ^ 2
    _ = triParamS m n (0 + 2) ^ 2 := polygonalNumber_three_triIndexN_zero_mul_add_two m n 1
    _ = (2 * triParamS m n 1 * (2 * (triIndexN m n 0 : ℤ) + 1) - (triParamR1 m n : ℤ)) ^ 2 := by
      rw [triParamS_succ_succ, zero_add, triParamS_zero, triIndexN_zero]

/-- Second-step square identity $T_{N_2} T_{N_3} + m^2 = (2 s_1 (2 N_2 + 1) + t_1)^2$ for all
$m, n \in \mathbb{N}$. -/
theorem polygonalNumber_three_triIndexN_two_mul_three (m n : ℕ) :
    (Nat.polygonalNumber 3 (triIndexN m n 2) : ℤ) *
        (Nat.polygonalNumber 3 (triIndexN m n 3) : ℤ) + (m : ℤ) ^ 2 =
      (2 * triParamS m n 1 * (2 * (triIndexN m n 2 : ℤ) + 1) + triParamT m n 1) ^ 2 := by
  rw [← triParamT_succ]
  exact polygonalNumber_three_triIndexN_succ_mul_add_two m n 1

/-- The $k$-th constructed triple $\{T_{N_0}, T_{N_{k+1}}, T_{N_{k+2}}\}$ of triangular numbers. -/
def triDiophantineTriple (m n k : ℕ) : Finset ℕ :=
  {Nat.polygonalNumber 3 (triIndexN m n 0),
   Nat.polygonalNumber 3 (triIndexN m n (k + 1)),
   Nat.polygonalNumber 3 (triIndexN m n (k + 2))}

/-- Defining formula for `Papers.arxiv_2510_26617.triDiophantineTriple`. -/
theorem triDiophantineTriple_def (m n k : ℕ) :
    triDiophantineTriple m n k =
      {Nat.polygonalNumber 3 (triIndexN m n 0),
       Nat.polygonalNumber 3 (triIndexN m n (k + 1)),
       Nat.polygonalNumber 3 (triIndexN m n (k + 2))} := by
  rw [triDiophantineTriple]

/-- Initial triple $\{T_n, T_{n+4m}, T_{8r_1}\}$ at $k = 0$. -/
theorem triDiophantineTriple_zero (m n : ℕ) :
    triDiophantineTriple m n 0 =
      {Nat.polygonalNumber 3 n,
       Nat.polygonalNumber 3 (n + 4 * m),
       Nat.polygonalNumber 3 (8 * triParamR1 m n)} := by
  rw [triDiophantineTriple_def, zero_add, triIndexN_zero, triIndexN_one, triIndexN_two]

/-- For positive integers $m$ and $n$, every constructed set $\{T_{N_0}, T_{N_{k+1}}, T_{N_{k+2}}\}$
is a $D(m^2)$-triple. -/
theorem isDiophantineTuple_triDiophantineTriple {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    (triDiophantineTriple m n k).IsDiophantineTuple ((m : ℤ) ^ 2) 3 := by
  rw [triDiophantineTriple_def, Finset.isDiophantineTuple_triple_iff]
  have hmono := strictMono_triIndexN hm hn
  have hlt01 : triIndexN m n 0 < triIndexN m n (k + 1) := hmono (Nat.zero_lt_succ k)
  have hlt12 : triIndexN m n (k + 1) < triIndexN m n (k + 2) := hmono (Nat.lt_succ_self (k + 1))
  refine ⟨polygonalNumber_three_pos_iff.mpr (triIndexN_pos hm hn 0),
    polygonalNumber_three_pos_iff.mpr (triIndexN_pos hm hn (k + 1)),
    polygonalNumber_three_pos_iff.mpr (triIndexN_pos hm hn (k + 2)),
    (strictMono_polygonalNumber_three hlt01).ne,
    (strictMono_polygonalNumber_three (hlt01.trans hlt12)).ne,
    (strictMono_polygonalNumber_three hlt12).ne,
    ?_,
    ⟨triParamS m n (k + 1), by rw [polygonalNumber_three_triIndexN_zero_mul_add_two, sq]⟩,
    ⟨triParamT m n (k + 1), by rw [polygonalNumber_three_triIndexN_succ_mul_add_two, sq]⟩⟩
  rcases k with _ | j
  · refine ⟨(triParamR1 m n : ℤ), ?_⟩
    rw [zero_add, triIndexN_zero, triIndexN_one, ← sq]
    exact_mod_cast polygonalNumber_three_mul_add_four_mul_add_sq m n
  · exact ⟨triParamS m n (j + 1), by rw [polygonalNumber_three_triIndexN_zero_mul_add_two, sq]⟩

/-- For positive integers $m$ and $n$, $\{T_{N_0}, T_{N_2}, T_{N_3}\}$ is a $D(m^2)$-triple. -/
theorem isDiophantineTuple_triIndexN_zero_two_three {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ({Nat.polygonalNumber 3 (triIndexN m n 0),
      Nat.polygonalNumber 3 (triIndexN m n 2),
      Nat.polygonalNumber 3 (triIndexN m n 3)} : Finset ℕ).IsDiophantineTuple ((m : ℤ) ^ 2) 3 :=
  isDiophantineTuple_triDiophantineTriple hm hn 1

/-- Every constructed triple `Papers.arxiv_2510_26617.triDiophantineTriple` contains $T_n$. -/
theorem mem_triDiophantineTriple_self (m n k : ℕ) :
    Nat.polygonalNumber 3 n ∈ triDiophantineTriple m n k := by
  simp [triDiophantineTriple_def]

/-- For positive integers $m$ and $n$, every member of
`Papers.arxiv_2510_26617.triDiophantineTriple` is a positive triangular number $T_j$
($j > 0$). -/
theorem forall_mem_triDiophantineTriple_exists_polygonalNumber_three {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    ∀ x ∈ triDiophantineTriple m n k, ∃ j : ℕ, 0 < j ∧ x = Nat.polygonalNumber 3 j := by
  intro x hx
  rw [triDiophantineTriple_def] at hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨triIndexN m n 0, triIndexN_pos hm hn 0, rfl⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨triIndexN m n (k + 1), triIndexN_pos hm hn (k + 1), rfl⟩
    · rw [Finset.mem_singleton.mp hx]
      exact ⟨triIndexN m n (k + 2), triIndexN_pos hm hn (k + 2), rfl⟩

/-- For positive integers $m$ and $n$, the sequence `k ↦ triDiophantineTriple m n k` of
$D(m^2)$-triples is injective. -/
theorem injective_triDiophantineTriple {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Function.Injective (triDiophantineTriple m n) := by
  have hmonoN := strictMono_triIndexN hm hn
  have hmax : ∀ k, ∀ x ∈ triDiophantineTriple m n k,
      x ≤ Nat.polygonalNumber 3 (triIndexN m n (k + 2)) := by
    intro k x hx
    rw [triDiophantineTriple_def] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact strictMono_polygonalNumber_three.monotone (hmonoN.monotone (Nat.zero_le (k + 2)))
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact strictMono_polygonalNumber_three.monotone (hmonoN.monotone (by omega))
      · rw [Finset.mem_singleton.mp hx]
  have hmem : ∀ k, Nat.polygonalNumber 3 (triIndexN m n (k + 2)) ∈ triDiophantineTriple m n k := by
    intro k
    simp [triDiophantineTriple_def]
  intro i j hij
  have h1 := hmax j _ (hij ▸ hmem i)
  have h2 := hmax i _ (hij.symm ▸ hmem j)
  have heq := hmonoN.injective (strictMono_polygonalNumber_three.injective (Nat.le_antisymm h1 h2))
  omega

/-- Non-vacuity witness showing that the standing hypotheses $0 < m$, $0 < n$, and the initial
$D(m^2)$-triple $\{T_n, T_{n+4m}, T_{8 r_1}\} = \{T_1, T_5, T_{32}\}$ are jointly satisfiable
(at $m = 1, n = 1$). -/
theorem standing_hypotheses_witness :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      ({Nat.polygonalNumber 3 1, Nat.polygonalNumber 3 5,
        Nat.polygonalNumber 3 32} : Finset ℕ).IsDiophantineTuple ((1 : ℤ) ^ 2) 3 :=
  ⟨1, 1, Nat.one_pos, Nat.one_pos, by
    simpa [triDiophantineTriple_zero, triParamR1_def] using
      isDiophantineTuple_triDiophantineTriple Nat.one_pos Nat.one_pos 0⟩

/-! ### Main infinitude theorem -/

/-- For any positive integers $m$ and $n$, the triangular number $T_n$ belongs to infinitely many
$D(m^2)$-triples consisting of positive triangular numbers. -/
theorem infinite_isDiophantineTuple_polygonalNumber_three {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    {S : Finset ℕ |
      S.IsDiophantineTuple ((m : ℤ) ^ 2) 3 ∧
        Nat.polygonalNumber 3 n ∈ S ∧
        ∀ x ∈ S, ∃ k : ℕ, 0 < k ∧ x = Nat.polygonalNumber 3 k}.Infinite :=
  Set.infinite_of_injective_forall_mem (injective_triDiophantineTriple hm hn) fun k ↦
    ⟨isDiophantineTuple_triDiophantineTriple hm hn k,
      mem_triDiophantineTriple_self m n k,
      forall_mem_triDiophantineTriple_exists_polygonalNumber_three hm hn k⟩

/-! ### Non-exhaustiveness witnesses -/

/-- The triangular number $T_{n + 4m}$ belongs to the initial triple $\{T_n, T_{n+4m}, T_{8 r_1}\}$
(`triDiophantineTriple m n 0`). -/
theorem polygonalNumber_three_add_four_mul_mem_triDiophantineTriple_zero (m n : ℕ) :
    Nat.polygonalNumber 3 (n + 4 * m) ∈ triDiophantineTriple m n 0 := by
  simp [triDiophantineTriple_zero]

/-- For positive integers $m$ and $n$, the initial $D(m^2)$-triple
$\{T_n, T_{n + 4m}, T_{8 r_1}\}$ containing $T_{n + 4m}$ never appears in the sequence of
triples constructed starting from $T_{n + 4m}$. -/
theorem triDiophantineTriple_ne_add_four_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    triDiophantineTriple m n 0 ≠ triDiophantineTriple m (n + 4 * m) k := by
  intro hEq
  have hmem : Nat.polygonalNumber 3 n ∈ triDiophantineTriple m (n + 4 * m) k :=
    hEq ▸ mem_triDiophantineTriple_self m n 0
  have hmono := strictMono_triIndexN hm (Nat.add_pos_left hn (4 * m))
  have hmin : ∀ x ∈ triDiophantineTriple m (n + 4 * m) k,
      Nat.polygonalNumber 3 (n + 4 * m) ≤ x := by
    intro x hx
    rw [triDiophantineTriple_def] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact strictMono_polygonalNumber_three.monotone
          (by simpa using hmono.monotone (Nat.zero_le (k + 1)))
      · rw [Finset.mem_singleton.mp hx]
        exact strictMono_polygonalNumber_three.monotone
          (by simpa using hmono.monotone (Nat.zero_le (k + 2)))
  have hlt : Nat.polygonalNumber 3 n < Nat.polygonalNumber 3 (n + 4 * m) :=
    strictMono_polygonalNumber_three (by omega : n < n + 4 * m)
  exact (hlt.trans_le (hmin _ hmem)).false

private lemma isDiophantineTuple_polygonalNumber_three_of_witnesses
    {a b c : ℕ} {d r s t : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : ((a * (a + 1) / 2 : ℕ) : ℤ) * ((b * (b + 1) / 2 : ℕ) : ℤ) + d = r * r)
    (hs : ((a * (a + 1) / 2 : ℕ) : ℤ) * ((c * (c + 1) / 2 : ℕ) : ℤ) + d = s * s)
    (ht : ((b * (b + 1) / 2 : ℕ) : ℤ) * ((c * (c + 1) / 2 : ℕ) : ℤ) + d = t * t) :
    ({Nat.polygonalNumber 3 a, Nat.polygonalNumber 3 b,
      Nat.polygonalNumber 3 c} : Finset ℕ).IsDiophantineTuple d 3 := by
  rw [Finset.isDiophantineTuple_triple_iff]
  refine ⟨polygonalNumber_three_pos_iff.mpr ha,
    polygonalNumber_three_pos_iff.mpr (ha.trans hab),
    polygonalNumber_three_pos_iff.mpr ((ha.trans hab).trans hbc),
    (strictMono_polygonalNumber_three hab).ne,
    (strictMono_polygonalNumber_three (hab.trans hbc)).ne,
    (strictMono_polygonalNumber_three hbc).ne,
    ⟨r, ?_⟩, ⟨s, ?_⟩, ⟨t, ?_⟩⟩ <;>
    simpa only [Nat.polygonalNumber_three_left]

private lemma le_of_mem_polygonalNumber_three_triple {a b c : ℕ} (hab : a ≤ b) (hac : a ≤ c) :
    ∀ x ∈ ({Nat.polygonalNumber 3 a, Nat.polygonalNumber 3 b,
      Nat.polygonalNumber 3 c} : Finset ℕ), Nat.polygonalNumber 3 a ≤ x := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact le_rfl
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact strictMono_polygonalNumber_three.monotone hab
    · rw [Finset.mem_singleton.mp hx]
      exact strictMono_polygonalNumber_three.monotone hac

private lemma eq_left_and_eq_index_of_eq_triDiophantineTriple {a b c m n k : ℕ}
    (hab : a < b) (hbc : b < c) (hm : 0 < m) (hn : 0 < n)
    (hEq : ({Nat.polygonalNumber 3 a, Nat.polygonalNumber 3 b,
      Nat.polygonalNumber 3 c} : Finset ℕ) = triDiophantineTriple m n k) :
    n = a ∧ triIndexN m a (k + 1) = b ∧ triIndexN m a (k + 2) = c := by
  have hmono := strictMono_triIndexN hm hn
  have hminN : ∀ x ∈ triDiophantineTriple m n k, Nat.polygonalNumber 3 n ≤ x := by
    intro x hx
    rw [triDiophantineTriple_def] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact strictMono_polygonalNumber_three.monotone
          (by simpa using hmono.monotone (Nat.zero_le (k + 1)))
      · rw [Finset.mem_singleton.mp hx]
        exact strictMono_polygonalNumber_three.monotone
          (by simpa using hmono.monotone (Nat.zero_le (k + 2)))
  have hna : n = a := by
    have hmem_n : Nat.polygonalNumber 3 n ∈ ({Nat.polygonalNumber 3 a, Nat.polygonalNumber 3 b,
        Nat.polygonalNumber 3 c} : Finset ℕ) := hEq ▸ mem_triDiophantineTriple_self m n k
    have hmem_a : Nat.polygonalNumber 3 a ∈ triDiophantineTriple m n k := hEq ▸ by simp
    have hle1 : Nat.polygonalNumber 3 a ≤ Nat.polygonalNumber 3 n :=
      le_of_mem_polygonalNumber_three_triple hab.le (hab.trans hbc).le _ hmem_n
    have hle2 : Nat.polygonalNumber 3 n ≤ Nat.polygonalNumber 3 a := hminN _ hmem_a
    exact strictMono_polygonalNumber_three.injective (Nat.le_antisymm hle2 hle1)
  subst hna
  have hmono' := strictMono_triIndexN hm hn
  have ha1 : n < triIndexN m n (k + 1) := by
    simpa [triIndexN_zero] using hmono' (Nat.zero_lt_succ k)
  have h12 : triIndexN m n (k + 1) < triIndexN m n (k + 2) := hmono' (Nat.lt_succ_self (k + 1))
  have hinj := strictMono_polygonalNumber_three.injective
  have hmem_b : Nat.polygonalNumber 3 b ∈ triDiophantineTriple m n k := hEq ▸ by simp
  have hmem_c : Nat.polygonalNumber 3 c ∈ triDiophantineTriple m n k := hEq ▸ by simp
  rw [triDiophantineTriple_def] at hmem_b hmem_c
  have hb_cases : b = triIndexN m n (k + 1) ∨ b = triIndexN m n (k + 2) := by
    rcases Finset.mem_insert.mp hmem_b with h0 | hmem_b
    · have := hinj h0; rw [triIndexN_zero] at this; omega
    · rcases Finset.mem_insert.mp hmem_b with h1 | hmem_b
      · exact Or.inl (hinj h1)
      · exact Or.inr (hinj (Finset.mem_singleton.mp hmem_b))
  have hc_cases : c = triIndexN m n (k + 1) ∨ c = triIndexN m n (k + 2) := by
    rcases Finset.mem_insert.mp hmem_c with h0 | hmem_c
    · have := hinj h0; rw [triIndexN_zero] at this; omega
    · rcases Finset.mem_insert.mp hmem_c with h1 | hmem_c
      · exact Or.inl (hinj h1)
      · exact Or.inr (hinj (Finset.mem_singleton.mp hmem_c))
  exact ⟨rfl, by omega, by omega⟩

private lemma ne_triDiophantineTriple_of_between {m n b c : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hnb : n + 4 * m < b) (hbr : b < 8 * triParamR1 m n) (k : ℕ) :
    ({Nat.polygonalNumber 3 n, Nat.polygonalNumber 3 b,
      Nat.polygonalNumber 3 c} : Finset ℕ) ≠ triDiophantineTriple m n k := by
  intro hEq
  have hmem : Nat.polygonalNumber 3 b ∈ triDiophantineTriple m n k := by
    rw [← hEq]; simp
  rw [triDiophantineTriple_def] at hmem
  have hinj := strictMono_polygonalNumber_three.injective
  have hmono := strictMono_triIndexN hm hn
  rcases Finset.mem_insert.mp hmem with h0 | hmem
  · have hb0 := hinj h0; rw [triIndexN_zero] at hb0; omega
  · rcases Finset.mem_insert.mp hmem with h1 | hmem
    · have hb1 := hinj h1
      rcases k with _ | j
      · rw [zero_add, triIndexN_one] at hb1; omega
      · have hle : 8 * triParamR1 m n ≤ triIndexN m n (j + 1 + 1) := by
          simpa [triIndexN_two] using hmono.monotone (by omega : 2 ≤ j + 1 + 1)
        omega
    · have hb2 := hinj (Finset.mem_singleton.mp hmem)
      have hle : 8 * triParamR1 m n ≤ triIndexN m n (k + 2) := by
        simpa [triIndexN_two] using hmono.monotone (by omega : 2 ≤ k + 2)
      omega

/-- The set $\{T_1, T_{15}, T_{90}\} = \{1, 120, 4095\}$ is a $D(1)$-triple of triangular
numbers ($1 \cdot 120 + 1 = 11^2$, $1 \cdot 4095 + 1 = 64^2$, $120 \cdot 4095 + 1 = 701^2$). -/
theorem isDiophantineTuple_polygonalNumber_three_1_15_90 :
    ({Nat.polygonalNumber 3 1, Nat.polygonalNumber 3 15,
      Nat.polygonalNumber 3 90} : Finset ℕ).IsDiophantineTuple 1 3 :=
  isDiophantineTuple_polygonalNumber_three_of_witnesses (r := 11) (s := 64) (t := 701)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

/-- $T_1$ is the smallest element of $\{T_1, T_{15}, T_{90}\}$. -/
theorem le_of_mem_polygonalNumber_three_1_15_90 :
    ∀ x ∈ ({Nat.polygonalNumber 3 1, Nat.polygonalNumber 3 15,
      Nat.polygonalNumber 3 90} : Finset ℕ), Nat.polygonalNumber 3 1 ≤ x :=
  le_of_mem_polygonalNumber_three_triple (by decide) (by decide)

/-- The $D(1)$-triple $\{T_1, T_{15}, T_{90}\}$ does not arise from `triDiophantineTriple 1 1 k`
for any $k \in \mathbb{N}$. -/
theorem ne_triDiophantineTriple_1_15_90 (k : ℕ) :
    ({Nat.polygonalNumber 3 1, Nat.polygonalNumber 3 15,
      Nat.polygonalNumber 3 90} : Finset ℕ) ≠ triDiophantineTriple 1 1 k := by
  refine ne_triDiophantineTriple_of_between (by decide) (by decide) (by decide) ?_ k
  have h := two_mul_triParamR1 1 1
  omega

/-- The $D(1)$-triple $\{T_1, T_{15}, T_{90}\}$ does not arise from `triDiophantineTriple m n k`
for any positive integers $m, n$ and any $k \in \mathbb{N}$. -/
theorem ne_triDiophantineTriple_1_15_90_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    ({Nat.polygonalNumber 3 1, Nat.polygonalNumber 3 15,
      Nat.polygonalNumber 3 90} : Finset ℕ) ≠ triDiophantineTriple m n k := by
  intro hEq
  obtain ⟨rfl, hb1, _⟩ :=
    eq_left_and_eq_index_of_eq_triDiophantineTriple (by decide) (by decide) hm hn hEq
  have hmono := strictMono_triIndexN hm Nat.one_pos
  have hle : 1 + 4 * m ≤ 15 := by
    simpa [triIndexN_one, hb1] using hmono.monotone (Nat.succ_le_succ (Nat.zero_le k))
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · exact ne_triDiophantineTriple_1_15_90 k hEq
  · refine ne_triDiophantineTriple_of_between (by decide) (by decide) (by decide) ?_ k hEq
    have h := two_mul_triParamR1 2 1
    omega
  · refine ne_triDiophantineTriple_of_between (by decide) (by decide) (by decide) ?_ k hEq
    have h := two_mul_triParamR1 3 1
    omega

/-- The set $\{T_2, T_{15}, T_{153}\} = \{3, 120, 11781\}$ is a $D(1)$-triple of triangular
numbers ($3 \cdot 120 + 1 = 19^2$, $3 \cdot 11781 + 1 = 188^2$,
$120 \cdot 11781 + 1 = 1189^2$). -/
theorem isDiophantineTuple_polygonalNumber_three_2_15_153 :
    ({Nat.polygonalNumber 3 2, Nat.polygonalNumber 3 15,
      Nat.polygonalNumber 3 153} : Finset ℕ).IsDiophantineTuple 1 3 :=
  isDiophantineTuple_polygonalNumber_three_of_witnesses (r := 19) (s := 188) (t := 1189)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

/-- $T_2$ is the smallest element of $\{T_2, T_{15}, T_{153}\}$. -/
theorem le_of_mem_polygonalNumber_three_2_15_153 :
    ∀ x ∈ ({Nat.polygonalNumber 3 2, Nat.polygonalNumber 3 15,
      Nat.polygonalNumber 3 153} : Finset ℕ), Nat.polygonalNumber 3 2 ≤ x :=
  le_of_mem_polygonalNumber_three_triple (by decide) (by decide)

/-- The $D(1)$-triple $\{T_2, T_{15}, T_{153}\}$ does not arise from `triDiophantineTriple 1 2 k`
for any $k \in \mathbb{N}$. -/
theorem ne_triDiophantineTriple_2_15_153 (k : ℕ) :
    ({Nat.polygonalNumber 3 2, Nat.polygonalNumber 3 15,
      Nat.polygonalNumber 3 153} : Finset ℕ) ≠ triDiophantineTriple 1 2 k := by
  refine ne_triDiophantineTriple_of_between (by decide) (by decide) (by decide) ?_ k
  have h := two_mul_triParamR1 1 2
  omega

/-- The $D(1)$-triple $\{T_2, T_{15}, T_{153}\}$ does not arise from `triDiophantineTriple m n k`
for any positive integers $m, n$ and any $k \in \mathbb{N}$. -/
theorem ne_triDiophantineTriple_2_15_153_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    ({Nat.polygonalNumber 3 2, Nat.polygonalNumber 3 15,
      Nat.polygonalNumber 3 153} : Finset ℕ) ≠ triDiophantineTriple m n k := by
  intro hEq
  obtain ⟨rfl, hb1, _⟩ :=
    eq_left_and_eq_index_of_eq_triDiophantineTriple (by decide) (by decide) hm hn hEq
  have hmono := strictMono_triIndexN hm (by decide : 0 < 2)
  have hle : 2 + 4 * m ≤ 15 := by
    simpa [triIndexN_one, hb1] using hmono.monotone (Nat.succ_le_succ (Nat.zero_le k))
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · exact ne_triDiophantineTriple_2_15_153 k hEq
  · refine ne_triDiophantineTriple_of_between (by decide) (by decide) (by decide) ?_ k hEq
    have h := two_mul_triParamR1 2 2
    omega
  · refine ne_triDiophantineTriple_of_between (by decide) (by decide) (by decide) ?_ k hEq
    have h := two_mul_triParamR1 3 2
    omega

/-- The set $\{T_1, T_{63}, T_{370}\} = \{1, 2016, 68635\}$ is a $D(9)$-triple of triangular
numbers ($1 \cdot 2016 + 9 = 45^2$, $1 \cdot 68635 + 9 = 262^2$,
$2016 \cdot 68635 + 9 = 11763^2$). -/
theorem isDiophantineTuple_polygonalNumber_three_1_63_370 :
    ({Nat.polygonalNumber 3 1, Nat.polygonalNumber 3 63,
      Nat.polygonalNumber 3 370} : Finset ℕ).IsDiophantineTuple 9 3 :=
  isDiophantineTuple_polygonalNumber_three_of_witnesses (r := 45) (s := 262) (t := 11763)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

/-- $T_1$ is the smallest element of $\{T_1, T_{63}, T_{370}\}$. -/
theorem le_of_mem_polygonalNumber_three_1_63_370 :
    ∀ x ∈ ({Nat.polygonalNumber 3 1, Nat.polygonalNumber 3 63,
      Nat.polygonalNumber 3 370} : Finset ℕ), Nat.polygonalNumber 3 1 ≤ x :=
  le_of_mem_polygonalNumber_three_triple (by decide) (by decide)

/-- The $D(9)$-triple $\{T_1, T_{63}, T_{370}\}$ does not arise from `triDiophantineTriple 3 1 k`
for any $k \in \mathbb{N}$. -/
theorem ne_triDiophantineTriple_1_63_370 (k : ℕ) :
    ({Nat.polygonalNumber 3 1, Nat.polygonalNumber 3 63,
      Nat.polygonalNumber 3 370} : Finset ℕ) ≠ triDiophantineTriple 3 1 k := by
  refine ne_triDiophantineTriple_of_between (by decide) (by decide) (by decide) ?_ k
  have h := two_mul_triParamR1 3 1
  omega

/-- The $D(9)$-triple $\{T_1, T_{63}, T_{370}\}$ does not arise from `triDiophantineTriple m n k`
for any positive integers $m, n$ and any $k \in \mathbb{N}$. -/
theorem ne_triDiophantineTriple_1_63_370_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    ({Nat.polygonalNumber 3 1, Nat.polygonalNumber 3 63,
      Nat.polygonalNumber 3 370} : Finset ℕ) ≠ triDiophantineTriple m n k := by
  intro hEq
  obtain ⟨rfl, hb1, _⟩ :=
    eq_left_and_eq_index_of_eq_triDiophantineTriple (by decide) (by decide) hm hn hEq
  rcases k with _ | j
  · rw [zero_add, triIndexN_one] at hb1
    omega
  · have hmono := strictMono_triIndexN hm Nat.one_pos
    have hle2 : 8 * triParamR1 m 1 ≤ 63 := by
      simpa [triIndexN_two, hb1] using hmono.monotone (by omega : 2 ≤ j + 1 + 1)
    have hr1 := two_mul_triParamR1 m 1
    have hm_cases : m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl
    · rcases j with _ | j'
      · have h := two_mul_triParamR1 1 1
        simp [triIndexN_two] at hb1
        omega
      · have hle3 : triIndexN 1 1 3 ≤ 63 :=
          hb1 ▸ hmono.monotone (by omega : 3 ≤ j' + 1 + 1 + 1)
        have h := two_mul_triParamR1 1 1
        simp [triParamS_one, triIndexN_one] at hle3
        omega
    · rcases j with _ | j'
      · have h := two_mul_triParamR1 2 1
        simp [triIndexN_two] at hb1
        omega
      · have hle3 : triIndexN 2 1 3 ≤ 63 :=
          hb1 ▸ hmono.monotone (by omega : 3 ≤ j' + 1 + 1 + 1)
        have h := two_mul_triParamR1 2 1
        simp [triParamS_one, triIndexN_one] at hle3
        omega

end Papers.arxiv_2510_26617
