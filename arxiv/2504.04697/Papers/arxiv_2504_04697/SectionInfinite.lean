module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Extensions of the
   truncated pentagonal number theorem", arXiv:2504.04697, https://arxiv.org/abs/2504.04697v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.TruncatedPentagonal

/-!
# Infinite Families of Truncated Pentagonal Series

Formalization under standard Lean axioms of the infinite families of truncated pentagonal
number identities from Section 3 of John M. Campbell's
*Extensions of the truncated pentagonal number theorem* (`arXiv:2504.04697`, lines 283--433):

1. **$q$-Zeilberger recurrence (`\label{theoreminfinite}`, proof)**: the hypergeometric kernel
   `theoreminfiniteF`, the recurrence polynomials `theoreminfiniteP1`, `theoreminfiniteP2`,
   `theoreminfiniteP3`, the rational certificate `theoreminfiniteR`, and the exact second-order
   $q$-difference identity `qZeilberger_theoreminfinite`.
2. **Two-parameter truncated pentagonal identity ($\rho(k) = 2k + m$)**: the truncation
   polynomial `theoreminfinitePoly` (matching `QSeries.pentagonalTruncPoly 2 (q ^ m) q`), the
   denominator-cleared identity `theoreminfinite_mul`, the quotient identity `theoreminfinite`
   under $\lVert q^{2k + m} \rVert < 1$ and $(q^m; q)_\infty \ne 0$, and the $k \to \infty$
   limit `hasSum_theoreminfinite_limit` and `tsum_theoreminfinite_limit`.
3. **Higher-slope extensions ($\rho(k) = 3k + m$ and $\rho(k) = 4k + m$)**: the truncation
   polynomials `threeKAddMPoly` and `fourKAddMPoly`, together with the finite truncation
   identities `truncated_three_k_add_m_mul`, `truncated_three_k_add_m`,
   `truncated_four_k_add_m_mul`, and `truncated_four_k_add_m`.
4. **Sharpness counterexample**: `erratum_theoreminfinite_counterexample` exhibits divergence of
   the remainder series at $q = 1 / 2$, $k = 1$, $m = -5 / 2$ even though $(q^m; q)_\infty \ne 0$.

## Main declarations

* `Papers.arxiv_2504_04697.theoreminfiniteF`, `Papers.arxiv_2504_04697.theoreminfiniteF_def`,
  `Papers.arxiv_2504_04697.theoreminfiniteF_zero_left`,
  `Papers.arxiv_2504_04697.theoreminfiniteF_zero_right`.
* `Papers.arxiv_2504_04697.theoreminfiniteP1`,
  `Papers.arxiv_2504_04697.theoreminfiniteP1_def`,
  `Papers.arxiv_2504_04697.theoreminfiniteP2`,
  `Papers.arxiv_2504_04697.theoreminfiniteP2_def`,
  `Papers.arxiv_2504_04697.theoreminfiniteP3`,
  `Papers.arxiv_2504_04697.theoreminfiniteP3_def`,
  `Papers.arxiv_2504_04697.theoreminfiniteR`,
  `Papers.arxiv_2504_04697.theoreminfiniteR_def`,
  `Papers.arxiv_2504_04697.qZeilberger_theoreminfinite`.
* `Papers.arxiv_2504_04697.theoreminfinitePoly`,
  `Papers.arxiv_2504_04697.theoreminfinitePoly_def`,
  `Papers.arxiv_2504_04697.theoreminfinitePoly_eq`,
  `Papers.arxiv_2504_04697.theoreminfinite_mul`,
  `Papers.arxiv_2504_04697.theoreminfinite`,
  `Papers.arxiv_2504_04697.hasSum_theoreminfinite_limit`,
  `Papers.arxiv_2504_04697.tsum_theoreminfinite_limit`.
* `Papers.arxiv_2504_04697.threeKAddMPoly`,
  `Papers.arxiv_2504_04697.threeKAddMPoly_def`,
  `Papers.arxiv_2504_04697.threeKAddMPoly_eq`,
  `Papers.arxiv_2504_04697.truncated_three_k_add_m_mul`,
  `Papers.arxiv_2504_04697.truncated_three_k_add_m`.
* `Papers.arxiv_2504_04697.fourKAddMPoly`,
  `Papers.arxiv_2504_04697.fourKAddMPoly_def`,
  `Papers.arxiv_2504_04697.fourKAddMPoly_eq`,
  `Papers.arxiv_2504_04697.truncated_four_k_add_m_mul`,
  `Papers.arxiv_2504_04697.truncated_four_k_add_m`.
* `Papers.arxiv_2504_04697.erratum_theoreminfinite_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`\label{sectionInfinite}`, lines
283--433):

* Lines 292--305: `theoreminfinitePoly`, `theoreminfinite_mul`,
  `theoreminfinite`.
* Lines 307--369 (proof of `\label{theoreminfinite}`): `theoreminfiniteF`,
  `theoreminfiniteP1`, `theoreminfiniteP2`, `theoreminfiniteP3`, `theoreminfiniteR`,
  `qZeilberger_theoreminfinite`.
* Lines 371--382 ($k \to \infty$ limit): `hasSum_theoreminfinite_limit`,
  `tsum_theoreminfinite_limit`.
* Lines 388--406 ($\rho(k) = 3k + m$ extension): `threeKAddMPoly`,
  `truncated_three_k_add_m_mul`, `truncated_three_k_add_m`.
* Lines 407--432 ($\rho(k) = 4k + m$ extension): `fourKAddMPoly`,
  `truncated_four_k_add_m_mul`, `truncated_four_k_add_m`.

## Formalization Notes

The finite truncation identities in lines 294--305, 398--406, and 423--432 hold for `m : ℂ`
under the additional convergence condition $\lVert q^{r k + m} \rVert < 1$ (and
$(q^m; q)_\infty \ne 0$ for the reciprocal form); without $\lVert q^{2k + m} \rVert < 1$, the
remainder series can diverge, as witnessed by `erratum_theoreminfinite_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04697

/-! ### Part 1: $q$-Zeilberger Recurrence for the $\rho(k) = 2k + m$ Family -/

section QZeilberger

/-- The $q$-hypergeometric kernel $F(n, k)$ for the $\rho(k) = 2k + m$ truncated pentagonal
family, explicitly guarded to vanish at $n = 0$ or $k = 0$. -/
noncomputable def theoreminfiniteF (q m : ℂ) (n k : ℕ) : ℂ :=
  if n = 0 ∨ k = 0 then 0
  else (-1 : ℂ) ^ (k - 1) * q ^ ((k.choose 2 : ℂ) + ((2 * k : ℂ) + m) * (n : ℂ)) /
    TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (k - 1)

/-- Defining formula for `theoreminfiniteF`. -/
theorem theoreminfiniteF_def (q m : ℂ) (n k : ℕ) :
    theoreminfiniteF q m n k =
      if n = 0 ∨ k = 0 then 0
      else (-1 : ℂ) ^ (k - 1) * q ^ ((k.choose 2 : ℂ) + ((2 * k : ℂ) + m) * (n : ℂ)) /
        TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (k - 1) :=
  rfl

/-- At $n = 0$, `theoreminfiniteF q m 0 k` vanishes. -/
@[simp]
theorem theoreminfiniteF_zero_left (q m : ℂ) (k : ℕ) :
    theoreminfiniteF q m 0 k = 0 := by
  simp [theoreminfiniteF_def]

/-- At $k = 0$, `theoreminfiniteF q m n 0` vanishes. -/
@[simp]
theorem theoreminfiniteF_zero_right (q m : ℂ) (n : ℕ) :
    theoreminfiniteF q m n 0 = 0 := by
  simp [theoreminfiniteF_def]

private lemma theoreminfiniteF_eq_zero_of_lt (q m : ℂ) {n k : ℕ} (h : n < k) :
    theoreminfiniteF q m n k = 0 := by
  rw [theoreminfiniteF_def]
  split_ifs with h0
  · rfl
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero]

/-- Leading $q$-polynomial coefficient $p_1(n)$ in the second-order $q$-Zeilberger recurrence
for the $\rho(k) = 2k + m$ family. -/
noncomputable def theoreminfiniteP1 (q m : ℂ) (n : ℕ) : ℂ :=
  -q * (q ^ (n + 1) - 1) *
    (-q ^ (m + 3 * (n : ℂ)) - q ^ (m + 4 * (n : ℂ) + 1) +
      q ^ (2 * m + 6 * (n : ℂ) + 1) + 1)

/-- Defining formula for `theoreminfiniteP1`. -/
theorem theoreminfiniteP1_def (q m : ℂ) (n : ℕ) :
    theoreminfiniteP1 q m n =
      -q * (q ^ (n + 1) - 1) *
        (-q ^ (m + 3 * (n : ℂ)) - q ^ (m + 4 * (n : ℂ) + 1) +
          q ^ (2 * m + 6 * (n : ℂ) + 1) + 1) :=
  rfl

/-- Middle $q$-polynomial coefficient $p_2(n)$ in the second-order $q$-Zeilberger recurrence
for the $\rho(k) = 2k + m$ family. -/
noncomputable def theoreminfiniteP2 (q m : ℂ) (n : ℕ) : ℂ :=
  q * (q ^ (m + 3 * (n : ℂ)) - q ^ (2 * m + 6 * (n : ℂ) + 1) -
    q ^ (2 * m + 7 * (n : ℂ) + 3) - q ^ (2 * m + 8 * (n : ℂ) + 5) -
    q ^ (2 * m + 9 * (n : ℂ) + 7) + q ^ (3 * m + 9 * (n : ℂ) + 3) +
    q ^ (3 * m + 10 * (n : ℂ) + 5) + q ^ (3 * m + 10 * (n : ℂ) + 6) +
    q ^ (3 * m + 11 * (n : ℂ) + 7) + q ^ (3 * m + 11 * (n : ℂ) + 8) +
    q ^ (3 * m + 11 * (n : ℂ) + 9) - q ^ (4 * m + 12 * (n : ℂ) + 6) -
    q ^ (4 * m + 13 * (n : ℂ) + 8) - q ^ (4 * m + 13 * (n : ℂ) + 9) -
    q ^ (4 * m + 13 * (n : ℂ) + 10) + q ^ (5 * m + 15 * (n : ℂ) + 10) +
    q ^ (n + 1) - 1)

/-- Defining formula for `theoreminfiniteP2`. -/
theorem theoreminfiniteP2_def (q m : ℂ) (n : ℕ) :
    theoreminfiniteP2 q m n =
      q * (q ^ (m + 3 * (n : ℂ)) - q ^ (2 * m + 6 * (n : ℂ) + 1) -
        q ^ (2 * m + 7 * (n : ℂ) + 3) - q ^ (2 * m + 8 * (n : ℂ) + 5) -
        q ^ (2 * m + 9 * (n : ℂ) + 7) + q ^ (3 * m + 9 * (n : ℂ) + 3) +
        q ^ (3 * m + 10 * (n : ℂ) + 5) + q ^ (3 * m + 10 * (n : ℂ) + 6) +
        q ^ (3 * m + 11 * (n : ℂ) + 7) + q ^ (3 * m + 11 * (n : ℂ) + 8) +
        q ^ (3 * m + 11 * (n : ℂ) + 9) - q ^ (4 * m + 12 * (n : ℂ) + 6) -
        q ^ (4 * m + 13 * (n : ℂ) + 8) - q ^ (4 * m + 13 * (n : ℂ) + 9) -
        q ^ (4 * m + 13 * (n : ℂ) + 10) + q ^ (5 * m + 15 * (n : ℂ) + 10) +
        q ^ (n + 1) - 1) :=
  rfl

/-- Trailing $q$-polynomial coefficient $p_3(n)$ in the second-order $q$-Zeilberger recurrence
for the $\rho(k) = 2k + m$ family. -/
noncomputable def theoreminfiniteP3 (q m : ℂ) (n : ℕ) : ℂ :=
  -q ^ (m + 5 * (n : ℂ) + 3) * (q ^ (m + 2 * (n : ℂ)) - 1) *
    (q ^ (m + 2 * (n : ℂ) + 1) - 1) *
    (-q ^ (m + 3 * (n : ℂ) + 3) - q ^ (m + 4 * (n : ℂ) + 5) +
      q ^ (2 * m + 6 * (n : ℂ) + 7) + 1)

/-- Defining formula for `theoreminfiniteP3`. -/
theorem theoreminfiniteP3_def (q m : ℂ) (n : ℕ) :
    theoreminfiniteP3 q m n =
      -q ^ (m + 5 * (n : ℂ) + 3) * (q ^ (m + 2 * (n : ℂ)) - 1) *
        (q ^ (m + 2 * (n : ℂ) + 1) - 1) *
        (-q ^ (m + 3 * (n : ℂ) + 3) - q ^ (m + 4 * (n : ℂ) + 5) +
          q ^ (2 * m + 6 * (n : ℂ) + 7) + 1) :=
  rfl

/-- The $q$-rational certificate $\mathcal{R}(n, k)$ in the $q$-Zeilberger recurrence for the
$\rho(k) = 2k + m$ family. -/
noncomputable def theoreminfiniteR (q m : ℂ) (n k : ℕ) : ℂ :=
  1 / (q ^ n - 1) * q * (q ^ k - 1) * (q ^ n - q ^ k) *
    ((q ^ ((k : ℂ) + m + 3 * (n : ℂ) + 2) + q ^ (2 * (k : ℂ) + m + 3 * (n : ℂ)) +
      q ^ (2 * (k : ℂ) + m + 3 * (n : ℂ) + 3) + q ^ (3 * (k : ℂ) + m + 3 * (n : ℂ)) +
      q ^ (3 * (k : ℂ) + m + 3 * (n : ℂ) + 4) + q ^ (4 * (k : ℂ) + m + 3 * (n : ℂ)) +
      q ^ (4 * (k : ℂ) + m + 4 * (n : ℂ) + 1) - q ^ ((k : ℂ) + m + 5 * (n : ℂ) + 2) -
      q ^ (2 * (k : ℂ) + m + 5 * (n : ℂ) + 2) - q ^ (3 * (k : ℂ) + m + 5 * (n : ℂ) + 2)) +
    (-q ^ ((k : ℂ) + 2 * m + 6 * (n : ℂ) + 2) - q ^ ((k : ℂ) + 2 * m + 6 * (n : ℂ) + 5) -
      q ^ (2 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 1) -
      q ^ (2 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 3) -
      q ^ (2 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 7) -
      q ^ (3 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 1) -
      q ^ (3 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 4) -
      q ^ (4 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 1) +
      q ^ ((k : ℂ) + 2 * m + 7 * (n : ℂ) + 2) -
      q ^ ((k : ℂ) + 2 * m + 7 * (n : ℂ) + 7)) +
    (q ^ (2 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 2) -
      q ^ (2 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 4) +
      q ^ (3 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 2) -
      q ^ (3 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 5) +
      q ^ ((k : ℂ) + 2 * m + 8 * (n : ℂ) + 5) +
      q ^ ((k : ℂ) + 2 * m + 9 * (n : ℂ) + 7) +
      q ^ ((k : ℂ) + 3 * m + 9 * (n : ℂ) + 5) +
      q ^ ((k : ℂ) + 3 * m + 9 * (n : ℂ) + 9) +
      q ^ (2 * (k : ℂ) + 3 * m + 9 * (n : ℂ) + 4) +
      q ^ (2 * (k : ℂ) + 3 * m + 9 * (n : ℂ) + 7)) +
    (q ^ (3 * (k : ℂ) + 3 * m + 9 * (n : ℂ) + 5) -
      q ^ ((k : ℂ) + 3 * m + 10 * (n : ℂ) + 5) +
      q ^ ((k : ℂ) + 3 * m + 10 * (n : ℂ) + 7) +
      q ^ (2 * (k : ℂ) + 3 * m + 10 * (n : ℂ) + 8) -
      q ^ ((k : ℂ) + 3 * m + 11 * (n : ℂ) + 7) -
      q ^ ((k : ℂ) + 3 * m + 11 * (n : ℂ) + 9) -
      q ^ ((k : ℂ) + 4 * m + 12 * (n : ℂ) + 9) -
      q ^ (2 * (k : ℂ) + 4 * m + 12 * (n : ℂ) + 8) +
      q ^ ((k : ℂ) + 4 * m + 13 * (n : ℂ) + 9) + q ^ (2 * k + n + 1)) +
    (q ^ (3 * k + n + 1) - q ^ (2 * k) - q ^ (3 * k) - q ^ (4 * k) +
      q ^ (m + 4 * (n : ℂ) + 2) - q ^ (m + 5 * (n : ℂ) + 2) -
      q ^ (2 * m + 6 * (n : ℂ) + 3) + q ^ (2 * m + 7 * (n : ℂ) + 3) -
      q ^ (2 * m + 7 * (n : ℂ) + 5) + q ^ (2 * m + 8 * (n : ℂ) + 5)) +
    (-q ^ (2 * m + 8 * (n : ℂ) + 7) + q ^ (2 * m + 9 * (n : ℂ) + 7) +
      q ^ (3 * m + 9 * (n : ℂ) + 6) - q ^ (3 * m + 10 * (n : ℂ) + 6) +
      q ^ (3 * m + 10 * (n : ℂ) + 8) + q ^ (3 * m + 10 * (n : ℂ) + 9) -
      q ^ (3 * m + 11 * (n : ℂ) + 8) - q ^ (3 * m + 11 * (n : ℂ) + 9) -
      q ^ (4 * m + 12 * (n : ℂ) + 10) + q ^ (4 * m + 13 * (n : ℂ) + 10)))

/-- Defining formula for `theoreminfiniteR`. -/
theorem theoreminfiniteR_def (q m : ℂ) (n k : ℕ) :
    theoreminfiniteR q m n k =
      1 / (q ^ n - 1) * q * (q ^ k - 1) * (q ^ n - q ^ k) *
        ((q ^ ((k : ℂ) + m + 3 * (n : ℂ) + 2) + q ^ (2 * (k : ℂ) + m + 3 * (n : ℂ)) +
          q ^ (2 * (k : ℂ) + m + 3 * (n : ℂ) + 3) + q ^ (3 * (k : ℂ) + m + 3 * (n : ℂ)) +
          q ^ (3 * (k : ℂ) + m + 3 * (n : ℂ) + 4) + q ^ (4 * (k : ℂ) + m + 3 * (n : ℂ)) +
          q ^ (4 * (k : ℂ) + m + 4 * (n : ℂ) + 1) - q ^ ((k : ℂ) + m + 5 * (n : ℂ) + 2) -
          q ^ (2 * (k : ℂ) + m + 5 * (n : ℂ) + 2) - q ^ (3 * (k : ℂ) + m + 5 * (n : ℂ) + 2)) +
        (-q ^ ((k : ℂ) + 2 * m + 6 * (n : ℂ) + 2) - q ^ ((k : ℂ) + 2 * m + 6 * (n : ℂ) + 5) -
          q ^ (2 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 1) -
          q ^ (2 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 3) -
          q ^ (2 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 7) -
          q ^ (3 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 1) -
          q ^ (3 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 4) -
          q ^ (4 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 1) +
          q ^ ((k : ℂ) + 2 * m + 7 * (n : ℂ) + 2) -
          q ^ ((k : ℂ) + 2 * m + 7 * (n : ℂ) + 7)) +
        (q ^ (2 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 2) -
          q ^ (2 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 4) +
          q ^ (3 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 2) -
          q ^ (3 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 5) +
          q ^ ((k : ℂ) + 2 * m + 8 * (n : ℂ) + 5) +
          q ^ ((k : ℂ) + 2 * m + 9 * (n : ℂ) + 7) +
          q ^ ((k : ℂ) + 3 * m + 9 * (n : ℂ) + 5) +
          q ^ ((k : ℂ) + 3 * m + 9 * (n : ℂ) + 9) +
          q ^ (2 * (k : ℂ) + 3 * m + 9 * (n : ℂ) + 4) +
          q ^ (2 * (k : ℂ) + 3 * m + 9 * (n : ℂ) + 7)) +
        (q ^ (3 * (k : ℂ) + 3 * m + 9 * (n : ℂ) + 5) -
          q ^ ((k : ℂ) + 3 * m + 10 * (n : ℂ) + 5) +
          q ^ ((k : ℂ) + 3 * m + 10 * (n : ℂ) + 7) +
          q ^ (2 * (k : ℂ) + 3 * m + 10 * (n : ℂ) + 8) -
          q ^ ((k : ℂ) + 3 * m + 11 * (n : ℂ) + 7) -
          q ^ ((k : ℂ) + 3 * m + 11 * (n : ℂ) + 9) -
          q ^ ((k : ℂ) + 4 * m + 12 * (n : ℂ) + 9) -
          q ^ (2 * (k : ℂ) + 4 * m + 12 * (n : ℂ) + 8) +
          q ^ ((k : ℂ) + 4 * m + 13 * (n : ℂ) + 9) + q ^ (2 * k + n + 1)) +
        (q ^ (3 * k + n + 1) - q ^ (2 * k) - q ^ (3 * k) - q ^ (4 * k) +
          q ^ (m + 4 * (n : ℂ) + 2) - q ^ (m + 5 * (n : ℂ) + 2) -
          q ^ (2 * m + 6 * (n : ℂ) + 3) + q ^ (2 * m + 7 * (n : ℂ) + 3) -
          q ^ (2 * m + 7 * (n : ℂ) + 5) + q ^ (2 * m + 8 * (n : ℂ) + 5)) +
        (-q ^ (2 * m + 8 * (n : ℂ) + 7) + q ^ (2 * m + 9 * (n : ℂ) + 7) +
          q ^ (3 * m + 9 * (n : ℂ) + 6) - q ^ (3 * m + 10 * (n : ℂ) + 6) +
          q ^ (3 * m + 10 * (n : ℂ) + 8) + q ^ (3 * m + 10 * (n : ℂ) + 9) -
          q ^ (3 * m + 11 * (n : ℂ) + 8) - q ^ (3 * m + 11 * (n : ℂ) + 9) -
          q ^ (4 * m + 12 * (n : ℂ) + 10) + q ^ (4 * m + 13 * (n : ℂ) + 10))) :=
  rfl

private noncomputable def theoreminfiniteRPoly (q m : ℂ) (n k : ℕ) : ℂ :=
  (q ^ ((k : ℂ) + m + 3 * (n : ℂ) + 2) + q ^ (2 * (k : ℂ) + m + 3 * (n : ℂ)) +
    q ^ (2 * (k : ℂ) + m + 3 * (n : ℂ) + 3) + q ^ (3 * (k : ℂ) + m + 3 * (n : ℂ)) +
    q ^ (3 * (k : ℂ) + m + 3 * (n : ℂ) + 4) + q ^ (4 * (k : ℂ) + m + 3 * (n : ℂ)) +
    q ^ (4 * (k : ℂ) + m + 4 * (n : ℂ) + 1) - q ^ ((k : ℂ) + m + 5 * (n : ℂ) + 2) -
    q ^ (2 * (k : ℂ) + m + 5 * (n : ℂ) + 2) - q ^ (3 * (k : ℂ) + m + 5 * (n : ℂ) + 2)) +
  (-q ^ ((k : ℂ) + 2 * m + 6 * (n : ℂ) + 2) - q ^ ((k : ℂ) + 2 * m + 6 * (n : ℂ) + 5) -
    q ^ (2 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 1) -
    q ^ (2 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 3) -
    q ^ (2 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 7) -
    q ^ (3 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 1) -
    q ^ (3 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 4) -
    q ^ (4 * (k : ℂ) + 2 * m + 6 * (n : ℂ) + 1) +
    q ^ ((k : ℂ) + 2 * m + 7 * (n : ℂ) + 2) -
    q ^ ((k : ℂ) + 2 * m + 7 * (n : ℂ) + 7)) +
  (q ^ (2 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 2) -
    q ^ (2 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 4) +
    q ^ (3 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 2) -
    q ^ (3 * (k : ℂ) + 2 * m + 7 * (n : ℂ) + 5) +
    q ^ ((k : ℂ) + 2 * m + 8 * (n : ℂ) + 5) +
    q ^ ((k : ℂ) + 2 * m + 9 * (n : ℂ) + 7) +
    q ^ ((k : ℂ) + 3 * m + 9 * (n : ℂ) + 5) +
    q ^ ((k : ℂ) + 3 * m + 9 * (n : ℂ) + 9) +
    q ^ (2 * (k : ℂ) + 3 * m + 9 * (n : ℂ) + 4) +
    q ^ (2 * (k : ℂ) + 3 * m + 9 * (n : ℂ) + 7)) +
  (q ^ (3 * (k : ℂ) + 3 * m + 9 * (n : ℂ) + 5) -
    q ^ ((k : ℂ) + 3 * m + 10 * (n : ℂ) + 5) +
    q ^ ((k : ℂ) + 3 * m + 10 * (n : ℂ) + 7) +
    q ^ (2 * (k : ℂ) + 3 * m + 10 * (n : ℂ) + 8) -
    q ^ ((k : ℂ) + 3 * m + 11 * (n : ℂ) + 7) -
    q ^ ((k : ℂ) + 3 * m + 11 * (n : ℂ) + 9) -
    q ^ ((k : ℂ) + 4 * m + 12 * (n : ℂ) + 9) -
    q ^ (2 * (k : ℂ) + 4 * m + 12 * (n : ℂ) + 8) +
    q ^ ((k : ℂ) + 4 * m + 13 * (n : ℂ) + 9) + q ^ (2 * k + n + 1)) +
  (q ^ (3 * k + n + 1) - q ^ (2 * k) - q ^ (3 * k) - q ^ (4 * k) +
    q ^ (m + 4 * (n : ℂ) + 2) - q ^ (m + 5 * (n : ℂ) + 2) -
    q ^ (2 * m + 6 * (n : ℂ) + 3) + q ^ (2 * m + 7 * (n : ℂ) + 3) -
    q ^ (2 * m + 7 * (n : ℂ) + 5) + q ^ (2 * m + 8 * (n : ℂ) + 5)) +
  (-q ^ (2 * m + 8 * (n : ℂ) + 7) + q ^ (2 * m + 9 * (n : ℂ) + 7) +
    q ^ (3 * m + 9 * (n : ℂ) + 6) - q ^ (3 * m + 10 * (n : ℂ) + 6) +
    q ^ (3 * m + 10 * (n : ℂ) + 8) + q ^ (3 * m + 10 * (n : ℂ) + 9) -
    q ^ (3 * m + 11 * (n : ℂ) + 8) - q ^ (3 * m + 11 * (n : ℂ) + 9) -
    q ^ (4 * m + 12 * (n : ℂ) + 10) + q ^ (4 * m + 13 * (n : ℂ) + 10))

private lemma theoreminfiniteR_eq_mul_poly (q m : ℂ) (n k : ℕ) :
    theoreminfiniteR q m n k =
      1 / (q ^ n - 1) * q * (q ^ k - 1) * (q ^ n - q ^ k) * theoreminfiniteRPoly q m n k :=
  rfl

private lemma qPochhammer_self_ne_zero_of_one_sub_ne_zero {q : ℂ}
    (hq1 : ∀ s : ℕ, 1 - q ^ (s + 1) ≠ 0) (s : ℕ) : TauCeti.qPochhammer q q s ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ h
  rw [← pow_succ'] at h
  exact hq1 j (sub_eq_zero.mpr h.symm)

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma cpow_ofNat_mul (q : ℂ) (a : ℕ) [a.AtLeastTwo] (x : ℂ) :
    q ^ ((no_index (OfNat.ofNat a) : ℂ) * x) = (q ^ x) ^ a := by
  change q ^ ((a : ℂ) * x) = (q ^ x) ^ a
  exact Complex.cpow_nat_mul q a x

private lemma cpow_ofNat_eq (q : ℂ) (a : ℕ) [a.AtLeastTwo] :
    q ^ (no_index (OfNat.ofNat a) : ℂ) = q ^ a := by
  change q ^ (a : ℂ) = q ^ a
  exact Complex.cpow_natCast q a

private lemma pow_mul_left_nat (q : ℂ) (a b : ℕ) : q ^ (a * b) = (q ^ b) ^ a := by
  rw [mul_comm, pow_mul]

private lemma theoreminfiniteF_eq_of_le {q : ℂ} (hq1 : ∀ s : ℕ, 1 - q ^ (s + 1) ≠ 0)
    (m : ℂ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hnk : n ≤ k) :
    theoreminfiniteF q m k n =
      (-1 : ℂ) ^ (n - 1) * q ^ ((n.choose 2 : ℂ) + ((2 * (n : ℂ)) + m) * (k : ℂ)) /
        ((1 - q ^ k) * TauCeti.qPochhammer q q (n - 1) * TauCeti.qPochhammer q q (k - n)) := by
  have hp := qPochhammer_self_ne_zero_of_one_sub_ne_zero hq1
  have hk0 : k ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have h1qk : 1 - q ^ k ≠ 0 := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk_eq]; exact hq1 (k - 1)
  have hqk_pred : TauCeti.qPochhammer q q (k - 1) ≠ 0 := hp (k - 1)
  have hqn_pred : TauCeti.qPochhammer q q (n - 1) ≠ 0 := hp (n - 1)
  have hqkn : TauCeti.qPochhammer q q (k - n) ≠ 0 := hp (k - n)
  have hqsplit : TauCeti.qPochhammer q q k =
      TauCeti.qPochhammer q q (k - 1) * (1 - q ^ k) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    nth_rw 1 [hk_eq]
    rw [TauCeti.qPochhammer_succ, ← pow_succ', ← hk_eq]
  rw [theoreminfiniteF_def]
  simp only [hk0, hn0, or_self, ↓reduceIte]
  rw [QCalculus.qBinom_eq_qPochhammer_div (by omega : n - 1 ≤ k - 1) hqn_pred
      (by rwa [show k - 1 - (n - 1) = k - n by omega]),
    show k - 1 - (n - 1) = k - n by omega, hqsplit]
  field_simp [hqk_pred, h1qk, hqn_pred, hqkn]

private lemma theoreminfiniteF_succ_right {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : ∀ s : ℕ, 1 - q ^ (s + 1) ≠ 0) (m : ℂ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hnk : n ≤ k) :
    theoreminfiniteF q m k (n + 1) =
      -((q ^ n - q ^ k) * q ^ (2 * k) / (1 - q ^ n)) * theoreminfiniteF q m k n := by
  rcases eq_or_lt_of_le hnk with rfl | hlt
  · rw [theoreminfiniteF_eq_zero_of_lt q m (Nat.lt_succ_self _), sub_self, zero_mul, zero_div,
      neg_zero, zero_mul]
  · have hp := qPochhammer_self_ne_zero_of_one_sub_ne_zero hq1
    have h1qn : 1 - q ^ n ≠ 0 := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      rw [hn_eq]; exact hq1 (n - 1)
    have h1qk : 1 - q ^ k ≠ 0 := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      rw [hk_eq]; exact hq1 (k - 1)
    rw [theoreminfiniteF_eq_of_le hq1 m (by omega) hk hlt,
      theoreminfiniteF_eq_of_le hq1 m hn hk hnk]
    simp only [Nat.succ_sub_one]
    have hqn_eq : TauCeti.qPochhammer q q n =
        TauCeti.qPochhammer q q (n - 1) * (1 - q ^ n) := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      nth_rw 1 [hn_eq]
      rw [TauCeti.qPochhammer_succ, ← pow_succ', ← hn_eq]
    have hqkn_eq : TauCeti.qPochhammer q q (k - n) =
        TauCeti.qPochhammer q q (k - (n + 1)) * (1 - q ^ (k - n)) := by
      have hkn_eq : k - n = (k - (n + 1)) + 1 := by omega
      nth_rw 1 [hkn_eq]
      rw [TauCeti.qPochhammer_succ, ← pow_succ', ← hkn_eq]
    have h1qkn : 1 - q ^ (k - n) ≠ 0 := by
      have hkn_eq : k - n = (k - (n + 1)) + 1 := by omega
      rw [hkn_eq]; exact hq1 (k - (n + 1))
    have hsign : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ (n - 1)) := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      nth_rw 1 [hn_eq]
      rw [pow_succ]; ring
    have hexp : ((n + 1).choose 2 : ℂ) + (2 * ((n + 1 : ℕ) : ℂ) + m) * (k : ℂ) =
        ((n.choose 2 : ℂ) + (2 * (n : ℂ) + m) * (k : ℂ)) + ((n : ℂ) + (2 * k : ℕ)) := by
      rw [choose_two_succ]
      push_cast
      ring
    have hqpow : q ^ ((n : ℂ) + (2 * k : ℕ)) = q ^ n * q ^ (2 * k) := by
      rw [Complex.cpow_add _ _ hq0, Complex.cpow_natCast, Complex.cpow_natCast]
    have hqk_sub : q ^ n * (1 - q ^ (k - n)) = q ^ n - q ^ k := by
      rw [mul_sub, mul_one, ← pow_add, show n + (k - n) = k by omega]
    rw [hqn_eq, hqkn_eq, hsign, hexp, Complex.cpow_add _ _ hq0, hqpow]
    field_simp [h1qk, hp (n - 1), hp (k - (n + 1)), h1qn, h1qkn]
    rw [← hqk_sub]
    ring

private lemma theoreminfiniteF_succ_succ_right {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : ∀ s : ℕ, 1 - q ^ (s + 1) ≠ 0) (m : ℂ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hnk : n ≤ k) :
    theoreminfiniteF q m k (n + 2) =
      ((q ^ n - q ^ k) * (q ^ (n + 1) - q ^ k) * q ^ (4 * k) /
        ((1 - q ^ n) * (1 - q ^ (n + 1)))) * theoreminfiniteF q m k n := by
  rcases eq_or_lt_of_le hnk with rfl | hlt
  · rw [theoreminfiniteF_eq_zero_of_lt q m (by omega), sub_self, zero_mul, zero_mul, zero_div,
      zero_mul]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with h_eq | hlt2
    · rw [← h_eq, theoreminfiniteF_eq_zero_of_lt q m (by omega), sub_self, mul_zero, zero_mul,
        zero_div, zero_mul]
    · have hp := qPochhammer_self_ne_zero_of_one_sub_ne_zero hq1
      have h1qn : 1 - q ^ n ≠ 0 := by
        have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
        rw [hn_eq]; exact hq1 (n - 1)
      have h1qn1 : 1 - q ^ (n + 1) ≠ 0 := hq1 n
      have h1qk : 1 - q ^ k ≠ 0 := by
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        rw [hk_eq]; exact hq1 (k - 1)
      rw [theoreminfiniteF_eq_of_le hq1 m (by omega) hk hlt2,
        theoreminfiniteF_eq_of_le hq1 m hn hk hnk]
      simp only [Nat.succ_sub_one]
      have hqn1_eq : TauCeti.qPochhammer q q (n + 1) =
          TauCeti.qPochhammer q q (n - 1) * (1 - q ^ n) * (1 - q ^ (n + 1)) := by
        have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
        rw [TauCeti.qPochhammer_succ, ← pow_succ']
        nth_rw 1 [hn_eq]
        rw [TauCeti.qPochhammer_succ, ← pow_succ', ← hn_eq]
      have hqkn_eq : TauCeti.qPochhammer q q (k - n) =
          TauCeti.qPochhammer q q (k - (n + 2)) *
            (1 - q ^ (k - (n + 1))) * (1 - q ^ (k - n)) := by
        have hkn1 : k - n = (k - (n + 1)) + 1 := by omega
        have hkn2 : k - (n + 1) = (k - (n + 2)) + 1 := by omega
        nth_rw 1 [hkn1]
        rw [TauCeti.qPochhammer_succ, ← pow_succ', ← hkn1]
        nth_rw 1 [hkn2]
        rw [TauCeti.qPochhammer_succ, ← pow_succ', ← hkn2]
      have h1qkn1 : 1 - q ^ (k - (n + 1)) ≠ 0 := by
        have hkn2 : k - (n + 1) = (k - (n + 2)) + 1 := by omega
        rw [hkn2]; exact hq1 (k - (n + 2))
      have h1qkn : 1 - q ^ (k - n) ≠ 0 := by
        have hkn1 : k - n = (k - (n + 1)) + 1 := by omega
        rw [hkn1]; exact hq1 (k - (n + 1))
      have hsign : (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ (n - 1) := by
        have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
        nth_rw 1 [hn_eq]
        rw [add_assoc, pow_add, show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one]
      have hexp : ((n + 2).choose 2 : ℂ) + (2 * ((n + 2 : ℕ) : ℂ) + m) * (k : ℂ) =
          ((n.choose 2 : ℂ) + (2 * (n : ℂ) + m) * (k : ℂ)) + ((2 * n + 1 + 4 * k : ℕ) : ℂ) := by
        rw [choose_two_succ (n + 1), choose_two_succ n]
        push_cast
        ring
      have hqpow : q ^ ((2 * n + 1 + 4 * k : ℕ) : ℂ) =
          q ^ n * q ^ (n + 1) * q ^ (4 * k) := by
        rw [Complex.cpow_natCast, show 2 * n + 1 + 4 * k = n + (n + 1) + 4 * k by ring,
          pow_add, pow_add]
      have hqk_sub1 : q ^ n * (1 - q ^ (k - n)) = q ^ n - q ^ k := by
        rw [mul_sub, mul_one, ← pow_add, show n + (k - n) = k by omega]
      have hqk_sub2 : q ^ (n + 1) * (1 - q ^ (k - (n + 1))) = q ^ (n + 1) - q ^ k := by
        rw [mul_sub, mul_one, ← pow_add, show (n + 1) + (k - (n + 1)) = k by omega]
      rw [hqn1_eq, hqkn_eq, hsign, hexp, Complex.cpow_add _ _ hq0, hqpow]
      field_simp [h1qk, hp (n - 1), hp (k - (n + 2)), h1qn, h1qn1, h1qkn1, h1qkn]
      rw [← hqk_sub1, ← hqk_sub2]
      ring

private lemma theoreminfiniteR_mul_F_succ_left {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : ∀ s : ℕ, 1 - q ^ (s + 1) ≠ 0)
    (m : ℂ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hnk : n ≤ k) :
    theoreminfiniteR q m n (k + 1) * theoreminfiniteF q m (k + 1) n =
      (q * q ^ n * (1 - q ^ k) * q ^ (2 * (n : ℂ) + m) / (1 - q ^ n)) *
        theoreminfiniteRPoly q m n (k + 1) * theoreminfiniteF q m k n := by
  have hp := qPochhammer_self_ne_zero_of_one_sub_ne_zero hq1
  have hqn1 : q ^ n - 1 ≠ 0 := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [hn_eq]
    exact fun h ↦ hq1 (n - 1) (by linear_combination -h)
  have h1qn : 1 - q ^ n ≠ 0 := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [hn_eq]; exact hq1 (n - 1)
  have h1qk : 1 - q ^ k ≠ 0 := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk_eq]; exact hq1 (k - 1)
  have h1qk1 : 1 - q ^ (k + 1) ≠ 0 := hq1 k
  have h1qkn1 : 1 - q ^ (k + 1 - n) ≠ 0 := by
    have hkn1 : k + 1 - n = (k - n) + 1 := by omega
    rw [hkn1]; exact hq1 (k - n)
  rw [theoreminfiniteR_eq_mul_poly,
    theoreminfiniteF_eq_of_le hq1 m hn (by omega : 1 ≤ k + 1) (by omega : n ≤ k + 1),
    theoreminfiniteF_eq_of_le hq1 m hn hk hnk]
  have hqkn1_eq : TauCeti.qPochhammer q q (k + 1 - n) =
      TauCeti.qPochhammer q q (k - n) * (1 - q ^ (k + 1 - n)) := by
    have hkn1 : k + 1 - n = (k - n) + 1 := by omega
    nth_rw 1 [hkn1]
    rw [TauCeti.qPochhammer_succ, ← pow_succ', ← hkn1]
  have hexp : (n.choose 2 : ℂ) + (2 * (n : ℂ) + m) * ((k + 1 : ℕ) : ℂ) =
      ((n.choose 2 : ℂ) + (2 * (n : ℂ) + m) * (k : ℂ)) + (2 * (n : ℂ) + m) := by
    push_cast; ring
  have hq_sub : q ^ n - q ^ (k + 1) = q ^ n * (1 - q ^ (k + 1 - n)) := by
    rw [mul_sub, mul_one, ← pow_add, show n + (k + 1 - n) = k + 1 by omega]
  rw [hqkn1_eq, hexp, Complex.cpow_add _ _ hq0, hq_sub]
  field_simp [hqn1, h1qn, h1qk, h1qk1, h1qkn1, hp (n - 1), hp (k - n)]
  ring

private def evalP1 (q A C : ℂ) : ℂ :=
  -q * (q * A - 1) * (-C * A ^ 3 - q * C * A ^ 4 + q * C ^ 2 * A ^ 6 + 1)

private def evalP2 (q A C : ℂ) : ℂ :=
  q * (C * A ^ 3 - q * C ^ 2 * A ^ 6 - q ^ 3 * C ^ 2 * A ^ 7 - q ^ 5 * C ^ 2 * A ^ 8 -
    q ^ 7 * C ^ 2 * A ^ 9 + q ^ 3 * C ^ 3 * A ^ 9 + q ^ 5 * C ^ 3 * A ^ 10 +
    q ^ 6 * C ^ 3 * A ^ 10 + q ^ 7 * C ^ 3 * A ^ 11 + q ^ 8 * C ^ 3 * A ^ 11 +
    q ^ 9 * C ^ 3 * A ^ 11 - q ^ 6 * C ^ 4 * A ^ 12 - q ^ 8 * C ^ 4 * A ^ 13 -
    q ^ 9 * C ^ 4 * A ^ 13 - q ^ 10 * C ^ 4 * A ^ 13 + q ^ 10 * C ^ 5 * A ^ 15 + q * A - 1)

private def evalP3 (q A C : ℂ) : ℂ :=
  -q ^ 3 * C * A ^ 5 * (C * A ^ 2 - 1) * (q * C * A ^ 2 - 1) *
    (-q ^ 3 * C * A ^ 3 - q ^ 5 * C * A ^ 4 + q ^ 7 * C ^ 2 * A ^ 6 + 1)

private def evalRC0 (q A C : ℂ) : ℂ :=
  q ^ 2 * C * A ^ 4 - q ^ 2 * C * A ^ 5 - q ^ 3 * C ^ 2 * A ^ 6 + q ^ 3 * C ^ 2 * A ^ 7 -
    q ^ 5 * C ^ 2 * A ^ 7 + q ^ 5 * C ^ 2 * A ^ 8 - q ^ 7 * C ^ 2 * A ^ 8 +
    q ^ 7 * C ^ 2 * A ^ 9 + q ^ 6 * C ^ 3 * A ^ 9 - q ^ 6 * C ^ 3 * A ^ 10 +
    q ^ 8 * C ^ 3 * A ^ 10 + q ^ 9 * C ^ 3 * A ^ 10 - q ^ 8 * C ^ 3 * A ^ 11 -
    q ^ 9 * C ^ 3 * A ^ 11 - q ^ 10 * C ^ 4 * A ^ 12 + q ^ 10 * C ^ 4 * A ^ 13

private def evalRC1 (q A C : ℂ) : ℂ :=
  q ^ 2 * C * A ^ 3 - q ^ 2 * C * A ^ 5 - q ^ 2 * C ^ 2 * A ^ 6 - q ^ 5 * C ^ 2 * A ^ 6 +
    q ^ 2 * C ^ 2 * A ^ 7 - q ^ 7 * C ^ 2 * A ^ 7 + q ^ 5 * C ^ 2 * A ^ 8 +
    q ^ 7 * C ^ 2 * A ^ 9 + q ^ 5 * C ^ 3 * A ^ 9 + q ^ 9 * C ^ 3 * A ^ 9 -
    q ^ 5 * C ^ 3 * A ^ 10 + q ^ 7 * C ^ 3 * A ^ 10 - q ^ 7 * C ^ 3 * A ^ 11 -
    q ^ 9 * C ^ 3 * A ^ 11 - q ^ 9 * C ^ 4 * A ^ 12 + q ^ 9 * C ^ 4 * A ^ 13

private def evalRC2 (q A C : ℂ) : ℂ :=
  C * A ^ 3 + q ^ 3 * C * A ^ 3 - q ^ 2 * C * A ^ 5 - q * C ^ 2 * A ^ 6 -
    q ^ 3 * C ^ 2 * A ^ 6 - q ^ 7 * C ^ 2 * A ^ 6 + q ^ 2 * C ^ 2 * A ^ 7 -
    q ^ 4 * C ^ 2 * A ^ 7 + q ^ 4 * C ^ 3 * A ^ 9 + q ^ 7 * C ^ 3 * A ^ 9 +
    q ^ 8 * C ^ 3 * A ^ 10 - q ^ 8 * C ^ 4 * A ^ 12 + q * A - 1

private def evalRC3 (q A C : ℂ) : ℂ :=
  C * A ^ 3 + q ^ 4 * C * A ^ 3 - q ^ 2 * C * A ^ 5 - q * C ^ 2 * A ^ 6 -
    q ^ 4 * C ^ 2 * A ^ 6 + q ^ 2 * C ^ 2 * A ^ 7 - q ^ 5 * C ^ 2 * A ^ 7 +
    q ^ 5 * C ^ 3 * A ^ 9 + q * A - 1

private def evalRC4 (q A C : ℂ) : ℂ :=
  C * A ^ 3 + q * C * A ^ 4 - q * C ^ 2 * A ^ 6 - 1

private def evalRPoly (q A B C : ℂ) : ℂ :=
  evalRC0 q A C + B * evalRC1 q A C + B ^ 2 * evalRC2 q A C + B ^ 3 * evalRC3 q A C +
    B ^ 4 * evalRC4 q A C

private lemma zeilberger_poly_id (q A B C : ℂ) :
    (evalP1 q A C * (A - B) * (q * A - B) * B ^ 4 -
        evalP2 q A C * (A - B) * B ^ 2 * (1 - q * A) +
        evalP3 q A C * (1 - A) * (1 - q * A)) =
      (q * A ^ 3 * C * (1 - B) * evalRPoly q A (q * B) C -
        q * (1 - B) * (A - B) * evalRPoly q A B C) * (1 - q * A) := by
  have h0 : evalP3 q A C * (1 - A) * (1 - q * A) =
      (q * A ^ 3 * C * evalRC0 q A C - q * A * evalRC0 q A C) * (1 - q * A) := by
    dsimp only [evalP3, evalRC0]; ring
  have h1 : (0 : ℂ) = (q * A ^ 3 * C * (q * evalRC1 q A C - evalRC0 q A C) -
      q * (A * evalRC1 q A C - (A + 1) * evalRC0 q A C)) * (1 - q * A) := by
    dsimp only [evalRC0, evalRC1]; ring
  have h2 : -evalP2 q A C * A * (1 - q * A) =
      (q * A ^ 3 * C * (q ^ 2 * evalRC2 q A C - q * evalRC1 q A C) -
        q * (A * evalRC2 q A C - (A + 1) * evalRC1 q A C + evalRC0 q A C)) * (1 - q * A) := by
    dsimp only [evalP2, evalRC0, evalRC1, evalRC2]; ring
  have h3 : evalP2 q A C * (1 - q * A) =
      (q * A ^ 3 * C * (q ^ 3 * evalRC3 q A C - q ^ 2 * evalRC2 q A C) -
        q * (A * evalRC3 q A C - (A + 1) * evalRC2 q A C + evalRC1 q A C)) * (1 - q * A) := by
    dsimp only [evalP2, evalRC1, evalRC2, evalRC3]; ring
  have h4 : evalP1 q A C * q * A ^ 2 =
      (q * A ^ 3 * C * (q ^ 4 * evalRC4 q A C - q ^ 3 * evalRC3 q A C) -
        q * (A * evalRC4 q A C - (A + 1) * evalRC3 q A C + evalRC2 q A C)) * (1 - q * A) := by
    dsimp only [evalP1, evalRC2, evalRC3, evalRC4]; ring
  have h5 : -evalP1 q A C * (q * A + A) =
      (q * A ^ 3 * C * (-q ^ 4 * evalRC4 q A C) -
        q * (-(A + 1) * evalRC4 q A C + evalRC3 q A C)) * (1 - q * A) := by
    dsimp only [evalP1, evalRC3, evalRC4]; ring
  have h6 : evalP1 q A C = (-q * evalRC4 q A C) * (1 - q * A) := by
    dsimp only [evalP1, evalRC4]; ring
  dsimp only [evalRPoly]
  linear_combination h0 + B * h1 + B ^ 2 * h2 + B ^ 3 * h3 + B ^ 4 * h4 + B ^ 5 * h5 + B ^ 6 * h6

private lemma theoreminfiniteRPoly_eq_eval {q : ℂ} (hq0 : q ≠ 0) (m : ℂ) (n k : ℕ) :
    theoreminfiniteRPoly q m n k = evalRPoly q (q ^ n) (q ^ k) (q ^ m) := by
  dsimp only [theoreminfiniteRPoly, evalRPoly, evalRC0, evalRC1, evalRC2, evalRC3, evalRC4]
  simp only [fun x y ↦ Complex.cpow_add x y hq0]
  simp only [cpow_ofNat_mul, cpow_ofNat_eq, Complex.cpow_natCast, Complex.cpow_one]
  simp only [pow_add, pow_one, pow_mul_left_nat]
  set A : ℂ := q ^ n
  set B : ℂ := q ^ k
  set C : ℂ := q ^ m
  ring

/-- The second-order $q$-Zeilberger recurrence for `theoreminfiniteF`:
for $q \ne 0$ with $1 - q^{s+1} \ne 0$ for all $s \in \mathbb{N}$ and integers $n, k \ge 1$,
$p_1(n) F(k, n+2) + p_2(n) F(k, n+1) + p_3(n) F(k, n) =
R(n, k+1) F(k+1, n) - R(n, k) F(k, n)$. -/
theorem qZeilberger_theoreminfinite {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : ∀ s : ℕ, 1 - q ^ (s + 1) ≠ 0) (m : ℂ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    theoreminfiniteP1 q m n * theoreminfiniteF q m k (n + 2) +
        theoreminfiniteP2 q m n * theoreminfiniteF q m k (n + 1) +
        theoreminfiniteP3 q m n * theoreminfiniteF q m k n =
      theoreminfiniteR q m n (k + 1) * theoreminfiniteF q m (k + 1) n -
        theoreminfiniteR q m n k * theoreminfiniteF q m k n := by
  rcases lt_or_ge k n with hkn | hnk
  · rw [theoreminfiniteF_eq_zero_of_lt q m hkn,
      theoreminfiniteF_eq_zero_of_lt q m (by omega : k < n + 1),
      theoreminfiniteF_eq_zero_of_lt q m (by omega : k < n + 2),
      mul_zero, mul_zero, mul_zero, add_zero, add_zero, mul_zero, sub_zero]
    rcases Nat.lt_or_eq_of_le hkn with hk1n | hk1n
    · rw [theoreminfiniteF_eq_zero_of_lt q m hk1n, mul_zero]
    · rw [show k + 1 = n from hk1n, theoreminfiniteR_eq_mul_poly, sub_self, mul_zero, zero_mul,
        zero_mul]
  · rw [theoreminfiniteF_succ_succ_right hq0 hq1 m hn hk hnk,
      theoreminfiniteF_succ_right hq0 hq1 m hn hk hnk,
      theoreminfiniteR_mul_F_succ_left hq0 hq1 m hn hk hnk]
    have h1qn : 1 - q ^ n ≠ 0 := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      rw [hn_eq]; exact hq1 (n - 1)
    have h1qn1 : 1 - q ^ (n + 1) ≠ 0 := hq1 n
    have hqn1 : q ^ n - 1 ≠ 0 := fun h ↦ h1qn (by linear_combination -h)
    have hR0 : theoreminfiniteR q m n k * theoreminfiniteF q m k n =
        (q * (1 - q ^ k) * (q ^ n - q ^ k) / (1 - q ^ n)) *
          theoreminfiniteRPoly q m n k * theoreminfiniteF q m k n := by
      rw [theoreminfiniteR_eq_mul_poly]
      field_simp [hqn1, h1qn]
      ring
    rw [hR0]
    have hLHS :
        theoreminfiniteP1 q m n *
            (((q ^ n - q ^ k) * (q ^ (n + 1) - q ^ k) * q ^ (4 * k) /
              ((1 - q ^ n) * (1 - q ^ (n + 1)))) * theoreminfiniteF q m k n) +
          theoreminfiniteP2 q m n *
            (-((q ^ n - q ^ k) * q ^ (2 * k) / (1 - q ^ n)) * theoreminfiniteF q m k n) +
          theoreminfiniteP3 q m n * theoreminfiniteF q m k n =
        (theoreminfiniteP1 q m n *
            ((q ^ n - q ^ k) * (q ^ (n + 1) - q ^ k) * q ^ (4 * k) /
              ((1 - q ^ n) * (1 - q ^ (n + 1)))) -
          theoreminfiniteP2 q m n * ((q ^ n - q ^ k) * q ^ (2 * k) / (1 - q ^ n)) +
          theoreminfiniteP3 q m n) * theoreminfiniteF q m k n := by ring
    have hRHS :
        (q * q ^ n * (1 - q ^ k) * q ^ (2 * (n : ℂ) + m) / (1 - q ^ n)) *
            theoreminfiniteRPoly q m n (k + 1) * theoreminfiniteF q m k n -
          (q * (1 - q ^ k) * (q ^ n - q ^ k) / (1 - q ^ n)) *
            theoreminfiniteRPoly q m n k * theoreminfiniteF q m k n =
        ((q * q ^ n * (1 - q ^ k) * q ^ (2 * (n : ℂ) + m) / (1 - q ^ n)) *
            theoreminfiniteRPoly q m n (k + 1) -
          (q * (1 - q ^ k) * (q ^ n - q ^ k) / (1 - q ^ n)) *
            theoreminfiniteRPoly q m n k) * theoreminfiniteF q m k n := by ring
    rw [hLHS, hRHS]
    refine congrArg (· * theoreminfiniteF q m k n) ?_
    have hp1 : theoreminfiniteP1 q m n = evalP1 q (q ^ n) (q ^ m) := by
      dsimp only [theoreminfiniteP1, evalP1]
      simp only [fun x y ↦ Complex.cpow_add x y hq0, cpow_ofNat_mul,
        Complex.cpow_natCast, Complex.cpow_one, pow_add, pow_one]
      ring
    have hp2 : theoreminfiniteP2 q m n = evalP2 q (q ^ n) (q ^ m) := by
      dsimp only [theoreminfiniteP2, evalP2]
      simp only [fun x y ↦ Complex.cpow_add x y hq0, cpow_ofNat_mul, cpow_ofNat_eq,
        Complex.cpow_natCast, Complex.cpow_one, pow_add, pow_one]
      ring
    have hp3 : theoreminfiniteP3 q m n = evalP3 q (q ^ n) (q ^ m) := by
      dsimp only [theoreminfiniteP3, evalP3]
      simp only [fun x y ↦ Complex.cpow_add x y hq0, cpow_ofNat_mul, cpow_ofNat_eq,
        Complex.cpow_natCast, Complex.cpow_one]
      ring
    have hRk : theoreminfiniteRPoly q m n k = evalRPoly q (q ^ n) (q ^ k) (q ^ m) :=
      theoreminfiniteRPoly_eq_eval hq0 m n k
    have hRk1 : theoreminfiniteRPoly q m n (k + 1) =
        evalRPoly q (q ^ n) (q * q ^ k) (q ^ m) := by
      rw [theoreminfiniteRPoly_eq_eval hq0 m n (k + 1), pow_succ']
    have hq2nm : q ^ (2 * (n : ℂ) + m) = (q ^ n) ^ 2 * q ^ m := by
      simp only [fun x y ↦ Complex.cpow_add x y hq0, cpow_ofNat_mul, Complex.cpow_natCast]
    have hqn1' : q ^ (n + 1) = q * q ^ n := by rw [pow_succ']
    have hq2k : q ^ (2 * k) = (q ^ k) ^ 2 := pow_mul_left_nat q 2 k
    have hq4k : q ^ (4 * k) = (q ^ k) ^ 4 := pow_mul_left_nat q 4 k
    rw [hp1, hp2, hp3, hRk, hRk1, hq2nm, hqn1', hq2k, hq4k]
    have h1qn' : 1 - q * q ^ n ≠ 0 := by rwa [← hqn1']
    have h1both : (1 - q ^ n) * (1 - q * q ^ n) ≠ 0 := mul_ne_zero h1qn h1qn'
    have hLHS' :
        evalP1 q (q ^ n) (q ^ m) *
              ((q ^ n - q ^ k) * (q * q ^ n - q ^ k) * (q ^ k) ^ 4 /
                ((1 - q ^ n) * (1 - q * q ^ n))) -
            evalP2 q (q ^ n) (q ^ m) * ((q ^ n - q ^ k) * (q ^ k) ^ 2 / (1 - q ^ n)) +
            evalP3 q (q ^ n) (q ^ m) =
          (evalP1 q (q ^ n) (q ^ m) * (q ^ n - q ^ k) * (q * q ^ n - q ^ k) * (q ^ k) ^ 4 -
              evalP2 q (q ^ n) (q ^ m) * (q ^ n - q ^ k) * (q ^ k) ^ 2 * (1 - q * q ^ n) +
              evalP3 q (q ^ n) (q ^ m) * (1 - q ^ n) * (1 - q * q ^ n)) /
            ((1 - q ^ n) * (1 - q * q ^ n)) := by
      rw [eq_div_iff h1both, add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ h1both]
      rw [show evalP2 q (q ^ n) (q ^ m) * ((q ^ n - q ^ k) * (q ^ k) ^ 2 / (1 - q ^ n)) *
          ((1 - q ^ n) * (1 - q * q ^ n)) =
          evalP2 q (q ^ n) (q ^ m) *
            (((q ^ n - q ^ k) * (q ^ k) ^ 2 / (1 - q ^ n) * (1 - q ^ n)) * (1 - q * q ^ n)) by
        ring]
      rw [div_mul_cancel₀ _ h1qn]
      ring
    have hRHS' :
        q * q ^ n * (1 - q ^ k) * ((q ^ n) ^ 2 * q ^ m) / (1 - q ^ n) *
              evalRPoly q (q ^ n) (q * q ^ k) (q ^ m) -
            q * (1 - q ^ k) * (q ^ n - q ^ k) / (1 - q ^ n) *
              evalRPoly q (q ^ n) (q ^ k) (q ^ m) =
          ((q * (q ^ n) ^ 3 * q ^ m * (1 - q ^ k) * evalRPoly q (q ^ n) (q * q ^ k) (q ^ m) -
              q * (1 - q ^ k) * (q ^ n - q ^ k) * evalRPoly q (q ^ n) (q ^ k) (q ^ m)) *
            (1 - q * q ^ n)) / ((1 - q ^ n) * (1 - q * q ^ n)) := by
      field_simp [h1qn, h1qn']
    rw [hLHS', hRHS', zeilberger_poly_id q (q ^ n) (q ^ k) (q ^ m)]

end QZeilberger

/-! ### Part 2: Theorem for $\rho(k) = 2k + m$ and $k \to \infty$ Limit -/

section TruncatedInfinite

private lemma cpow_r_term_eq (r : ℕ) {q : ℂ} (hq0 : q ≠ 0) (m : ℂ) (j : ℕ) :
    q ^ ((j : ℂ) * ((2 * r + 1 : ℂ) * (j : ℂ) + 2 * m - 1) / 2) =
      q ^ ((2 * r + 1) * j.choose 2 + r * j) * (q ^ m) ^ j := by
  have h2 : 2 * j.choose 2 + j = j ^ 2 := by
    induction j with
    | zero => simp
    | succ j ih => rw [choose_two_succ]; linarith
  have hexp : (j : ℂ) * ((2 * r + 1 : ℂ) * (j : ℂ) + 2 * m - 1) / 2 =
      (((2 * r + 1) * j.choose 2 + r * j : ℕ) : ℂ) + (j : ℕ) * m := by
    have h2c : (j : ℂ) ^ 2 = 2 * (j.choose 2 : ℂ) + (j : ℂ) := by exact_mod_cast h2.symm
    push_cast
    rw [show (j : ℂ) * ((2 * (r : ℂ) + 1) * (j : ℂ) + 2 * m - 1) / 2 =
        ((2 * (r : ℂ) + 1) * (j : ℂ) ^ 2 + (2 * m - 1) * (j : ℂ)) / 2 by ring, h2c]
    ring
  rw [hexp, Complex.cpow_add _ _ hq0, Complex.cpow_natCast, Complex.cpow_nat_mul]

private lemma cpow_rhs_term_eq (r : ℕ) {q : ℂ} (hq0 : q ≠ 0) (m : ℂ) (k n : ℕ) :
    (if n = 0 then (0 : ℂ)
      else q ^ ((k.choose 2 : ℂ) + ((r * k : ℂ) + m) * (n : ℂ)) /
        TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (k - 1)) =
      QSeries.truncatedPentagonalRhsTerm r (q ^ m) q k n := by
  rw [QSeries.truncatedPentagonalRhsTerm_def]
  split_ifs with hn0
  · rfl
  · have hexp : (k.choose 2 : ℂ) + ((r * k : ℂ) + m) * (n : ℂ) =
        ((k.choose 2 + r * k * n : ℕ) : ℂ) + (n : ℕ) * m := by
      push_cast; ring
    rw [hexp, Complex.cpow_add _ _ hq0, Complex.cpow_natCast, Complex.cpow_nat_mul]

private lemma truncated_r_k_add_m_mul_aux (r : ℕ) {q m : ℂ} {k : ℕ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hk : 1 ≤ k) (hm : ‖q ^ ((r * k : ℂ) + m)‖ < 1) :
    (∑ j ∈ Finset.range k,
      (-1 : ℂ) ^ j * q ^ ((j : ℂ) * ((2 * r + 1 : ℂ) * j + 2 * m - 1) / 2) *
        ((∏ i : Fin r, TauCeti.qPochhammer (q ^ (m + (i : ℂ))) (q ^ r) j) /
          TauCeti.qPochhammer q q j) *
        QSeries.pentagonalTruncPoly r (q ^ m) q j) =
      TauCeti.qPochhammerInf (q ^ m) q *
        (1 + (-1 : ℂ) ^ (k - 1) * ∑' n : ℕ,
          (if n = 0 then (0 : ℂ)
            else q ^ ((k.choose 2 : ℂ) + ((r * k : ℂ) + m) * (n : ℂ)) /
              TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (k - 1))) := by
  have ht : ‖q ^ m * q ^ (r * k)‖ < 1 := by
    rwa [← Complex.cpow_natCast q (r * k), ← Complex.cpow_add _ _ hq0, add_comm,
      Nat.cast_mul]
  have hmain := QSeries.sum_truncatedPentagonalTerm_eq_mul r (t := q ^ m) (q := q) hk hq ht
  have hterm : ∀ j : ℕ,
      (-1 : ℂ) ^ j * q ^ ((j : ℂ) * ((2 * r + 1 : ℂ) * j + 2 * m - 1) / 2) *
        ((∏ i : Fin r, TauCeti.qPochhammer (q ^ (m + (i : ℂ))) (q ^ r) j) /
          TauCeti.qPochhammer q q j) *
        QSeries.pentagonalTruncPoly r (q ^ m) q j =
      QSeries.truncatedPentagonalTerm r (q ^ m) q j := fun j ↦ by
    rw [QSeries.truncatedPentagonalTerm_def, cpow_r_term_eq r hq0 m j]
    have hpoch : (∏ i : Fin r, TauCeti.qPochhammer (q ^ (m + (i : ℂ))) (q ^ r) j) =
        TauCeti.qPochhammer (q ^ m) q (r * j) := by
      rw [← QSeries.qPochhammer_prod_fin_pow r (q ^ m) q j]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Complex.cpow_add _ _ hq0, Complex.cpow_natCast]
    rw [hpoch]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, hmain]
  congr 2
  congr 1
  exact tsum_congr fun n ↦ (cpow_rhs_term_eq r hq0 m k n).symm

/-- The $q$-polynomial factor $p(j) = 1 - q^{3j + m} - q^{4j + m + 1} + q^{6j + 2m + 1}$ in
the $\rho(k) = 2k + m$ truncated pentagonal identity. -/
noncomputable def theoreminfinitePoly (q m : ℂ) (j : ℕ) : ℂ :=
  1 - q ^ ((3 * j : ℂ) + m) - q ^ ((4 * j + 1 : ℂ) + m) + q ^ ((6 * j + 1 : ℂ) + 2 * m)

/-- Defining formula for `theoreminfinitePoly`. -/
theorem theoreminfinitePoly_def (q m : ℂ) (j : ℕ) :
    theoreminfinitePoly q m j =
      1 - q ^ ((3 * j : ℂ) + m) - q ^ ((4 * j + 1 : ℂ) + m) +
        q ^ ((6 * j + 1 : ℂ) + 2 * m) :=
  rfl

/-- For $q \ne 0$, `theoreminfinitePoly q m j` agrees with
`QSeries.pentagonalTruncPoly 2 (q ^ m) q j`. -/
theorem theoreminfinitePoly_eq {q : ℂ} (hq0 : q ≠ 0) (m : ℂ) (j : ℕ) :
    theoreminfinitePoly q m j = QSeries.pentagonalTruncPoly 2 (q ^ m) q j := by
  rw [theoreminfinitePoly_def, QSeries.pentagonalTruncPoly_two]
  simp only [fun x y ↦ Complex.cpow_add x y hq0, cpow_ofNat_mul,
    Complex.cpow_natCast, Complex.cpow_one]
  simp only [pow_add, pow_one, pow_mul_left_nat]
  ring

/-- Denominator-cleared two-parameter truncated pentagonal identity for $\rho(k) = 2k + m$, valid
without assuming $(q^m; q)_\infty \ne 0$: for $q \ne 0$, $\lVert q \rVert < 1$, $k \ge 1$, and
$\lVert q^{2k + m} \rVert < 1$,
$\sum_{j = 0}^{k - 1} (-1)^j q^{j(5j + 2m - 1)/2}
\frac{(q^m; q^2)_j (q^{m+1}; q^2)_j}{(q; q)_j} p(j) =
(q^m; q)_\infty \bigl(1 + (-1)^{k-1} \sum_{n=1}^\infty
\frac{q^{\binom{k}{2} + (2k + m)n}}{(q; q)_n} \binom{n - 1}{k - 1}_q\bigr)$. -/
theorem theoreminfinite_mul {q m : ℂ} {k : ℕ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hk : 1 ≤ k)
    (hm : ‖q ^ ((2 * k : ℂ) + m)‖ < 1) :
    (∑ j ∈ Finset.range k,
      (-1 : ℂ) ^ j * q ^ ((j : ℂ) * (5 * j + 2 * m - 1) / 2) *
        (TauCeti.qPochhammer (q ^ m) (q ^ 2) j *
          TauCeti.qPochhammer (q ^ (m + 1)) (q ^ 2) j / TauCeti.qPochhammer q q j) *
        theoreminfinitePoly q m j) =
      TauCeti.qPochhammerInf (q ^ m) q *
        (1 + (-1 : ℂ) ^ (k - 1) * ∑' n : ℕ,
          (if n = 0 then (0 : ℂ)
            else q ^ ((k.choose 2 : ℂ) + ((2 * k : ℂ) + m) * (n : ℂ)) /
              TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (k - 1))) := by
  have haux := truncated_r_k_add_m_mul_aux 2 hq0 hq hk
    (by simpa using hm)
  refine Eq.trans ?_ haux
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, add_zero, Nat.cast_one,
    theoreminfinitePoly_eq hq0 m j]
  norm_num

/-- Quotient form of the two-parameter truncated pentagonal identity for $\rho(k) = 2k + m$:
for $q \ne 0$, $\lVert q \rVert < 1$, $k \ge 1$, $\lVert q^{2k + m} \rVert < 1$, and
$(q^m; q)_\infty \ne 0$,
$\frac{1}{(q^m; q)_\infty} \sum_{j = 0}^{k - 1} (-1)^j q^{j(5j + 2m - 1)/2}
\frac{(q^m; q^2)_j (q^{m+1}; q^2)_j}{(q; q)_j} p(j) =
1 + (-1)^{k-1} \sum_{n=1}^\infty
\frac{q^{\binom{k}{2} + (2k + m)n}}{(q; q)_n} \binom{n - 1}{k - 1}_q$. -/
theorem theoreminfinite {q m : ℂ} {k : ℕ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hk : 1 ≤ k)
    (hm : ‖q ^ ((2 * k : ℂ) + m)‖ < 1) (hinf : TauCeti.qPochhammerInf (q ^ m) q ≠ 0) :
    (TauCeti.qPochhammerInf (q ^ m) q)⁻¹ *
        (∑ j ∈ Finset.range k,
          (-1 : ℂ) ^ j * q ^ ((j : ℂ) * (5 * j + 2 * m - 1) / 2) *
            (TauCeti.qPochhammer (q ^ m) (q ^ 2) j *
              TauCeti.qPochhammer (q ^ (m + 1)) (q ^ 2) j / TauCeti.qPochhammer q q j) *
            theoreminfinitePoly q m j) =
      1 + (-1 : ℂ) ^ (k - 1) * ∑' n : ℕ,
        (if n = 0 then (0 : ℂ)
          else q ^ ((k.choose 2 : ℂ) + ((2 * k : ℂ) + m) * (n : ℂ)) /
            TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (k - 1)) := by
  rw [theoreminfinite_mul hq0 hq hk hm, ← mul_assoc, inv_mul_cancel₀ hinf, one_mul]

/-- The $k \to \infty$ limit (`HasSum` form) of the $\rho(k) = 2k + m$ truncated pentagonal
identity: for $q \ne 0$, $\lVert q \rVert < 1$, and arbitrary $m \in \mathbb{C}$,
$\sum_{j = 0}^\infty (-1)^j q^{j(5j + 2m - 1)/2}
\frac{(q^m; q^2)_j (q^{m+1}; q^2)_j}{(q; q)_j} p(j) = (q^m; q)_\infty$. -/
theorem hasSum_theoreminfinite_limit {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℂ) :
    HasSum
      (fun j : ℕ ↦
        (-1 : ℂ) ^ j * q ^ ((j : ℂ) * (5 * j + 2 * m - 1) / 2) *
          (TauCeti.qPochhammer (q ^ m) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ (m + 1)) (q ^ 2) j / TauCeti.qPochhammer q q j) *
          theoreminfinitePoly q m j)
      (TauCeti.qPochhammerInf (q ^ m) q) := by
  have hhas := QSeries.hasSum_truncatedPentagonalTerm (r := 2) (by omega) (q ^ m) hq
  refine hhas.congr_fun fun j ↦ ?_
  have hcp : q ^ ((j : ℂ) * (5 * (j : ℂ) + 2 * m - 1) / 2) =
      q ^ ((2 * 2 + 1) * j.choose 2 + 2 * j) * (q ^ m) ^ j := by
    have h := cpow_r_term_eq 2 hq0 m j
    norm_num at h ⊢
    exact h
  have hpoch : TauCeti.qPochhammer (q ^ m) (q ^ 2) j *
      TauCeti.qPochhammer (q ^ (m + 1)) (q ^ 2) j = TauCeti.qPochhammer (q ^ m) q (2 * j) := by
    rw [← QSeries.qPochhammer_prod_fin_pow 2 (q ^ m) q j, Fin.prod_univ_two, Fin.val_zero,
      Fin.val_one, pow_zero, mul_one, pow_one,
      show q ^ m * q = q ^ (m + 1) by rw [Complex.cpow_add _ _ hq0, Complex.cpow_one]]
  rw [QSeries.truncatedPentagonalTerm_def, hcp, theoreminfinitePoly_eq hq0 m j, hpoch]
  ring

/-- The $k \to \infty$ limit (`tsum` form) of the $\rho(k) = 2k + m$ truncated pentagonal
identity: for $q \ne 0$, $\lVert q \rVert < 1$, and arbitrary $m \in \mathbb{C}$,
$\sum_{j = 0}^\infty (-1)^j q^{j(5j + 2m - 1)/2}
\frac{(q^m; q^2)_j (q^{m+1}; q^2)_j}{(q; q)_j} p(j) = (q^m; q)_\infty$. -/
theorem tsum_theoreminfinite_limit {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℂ) :
    (∑' j : ℕ,
      (-1 : ℂ) ^ j * q ^ ((j : ℂ) * (5 * j + 2 * m - 1) / 2) *
        (TauCeti.qPochhammer (q ^ m) (q ^ 2) j *
          TauCeti.qPochhammer (q ^ (m + 1)) (q ^ 2) j / TauCeti.qPochhammer q q j) *
        theoreminfinitePoly q m j) =
      TauCeti.qPochhammerInf (q ^ m) q :=
  (hasSum_theoreminfinite_limit hq0 hq m).tsum_eq

end TruncatedInfinite

/-! ### Part 3: Extensions for $\rho(k) = 3k + m$ and $\rho(k) = 4k + m$ -/

section HigherSlopes

/-- The $q$-polynomial factor
$p(j) = 1 - q^{4j + m} - q^{5j + m + 1} - q^{6j + m + 2} + q^{8j + 2m + 1} + q^{9j + 2m + 2} +
q^{9j + 2m + 3} - q^{12j + 3m + 3}$ in the $\rho(k) = 3k + m$ truncated pentagonal identity. -/
noncomputable def threeKAddMPoly (q m : ℂ) (j : ℕ) : ℂ :=
  1 - q ^ ((4 * j : ℂ) + m) - q ^ ((5 * j + 1 : ℂ) + m) - q ^ ((6 * j + 2 : ℂ) + m) +
    q ^ ((8 * j + 1 : ℂ) + 2 * m) + q ^ ((9 * j + 2 : ℂ) + 2 * m) +
    q ^ ((9 * j + 3 : ℂ) + 2 * m) - q ^ ((12 * j + 3 : ℂ) + 3 * m)

/-- Defining formula for `threeKAddMPoly`. -/
theorem threeKAddMPoly_def (q m : ℂ) (j : ℕ) :
    threeKAddMPoly q m j =
      1 - q ^ ((4 * j : ℂ) + m) - q ^ ((5 * j + 1 : ℂ) + m) - q ^ ((6 * j + 2 : ℂ) + m) +
        q ^ ((8 * j + 1 : ℂ) + 2 * m) + q ^ ((9 * j + 2 : ℂ) + 2 * m) +
        q ^ ((9 * j + 3 : ℂ) + 2 * m) - q ^ ((12 * j + 3 : ℂ) + 3 * m) :=
  rfl

/-- For $q \ne 0$, `threeKAddMPoly q m j` agrees with
`QSeries.pentagonalTruncPoly 3 (q ^ m) q j`. -/
theorem threeKAddMPoly_eq {q : ℂ} (hq0 : q ≠ 0) (m : ℂ) (j : ℕ) :
    threeKAddMPoly q m j = QSeries.pentagonalTruncPoly 3 (q ^ m) q j := by
  rw [threeKAddMPoly_def, QSeries.pentagonalTruncPoly_three]
  simp only [fun x y ↦ Complex.cpow_add x y hq0, cpow_ofNat_mul, cpow_ofNat_eq,
    Complex.cpow_natCast, Complex.cpow_one]
  simp only [pow_add, pow_one, pow_mul_left_nat]
  ring

/-- Denominator-cleared truncated pentagonal identity for $\rho(k) = 3k + m$:
for $q \ne 0$, $\lVert q \rVert < 1$, $k \ge 1$, and $\lVert q^{3k + m} \rVert < 1$,
$\sum_{j = 0}^{k - 1} (-1)^j q^{j(7j + 2m - 1)/2}
\frac{(q^m; q^3)_j (q^{m+1}; q^3)_j (q^{m+2}; q^3)_j}{(q; q)_j} p(j) =
(q^m; q)_\infty \bigl(1 + (-1)^{k-1} \sum_{n=1}^\infty
\frac{q^{\binom{k}{2} + (3k + m)n}}{(q; q)_n} \binom{n - 1}{k - 1}_q\bigr)$. -/
theorem truncated_three_k_add_m_mul {q m : ℂ} {k : ℕ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hk : 1 ≤ k)
    (hm : ‖q ^ ((3 * k : ℂ) + m)‖ < 1) :
    (∑ j ∈ Finset.range k,
      (-1 : ℂ) ^ j * q ^ ((j : ℂ) * (7 * j + 2 * m - 1) / 2) *
        (TauCeti.qPochhammer (q ^ m) (q ^ 3) j *
          TauCeti.qPochhammer (q ^ (m + 1)) (q ^ 3) j *
          TauCeti.qPochhammer (q ^ (m + 2)) (q ^ 3) j / TauCeti.qPochhammer q q j) *
        threeKAddMPoly q m j) =
      TauCeti.qPochhammerInf (q ^ m) q *
        (1 + (-1 : ℂ) ^ (k - 1) * ∑' n : ℕ,
          (if n = 0 then (0 : ℂ)
            else q ^ ((k.choose 2 : ℂ) + ((3 * k : ℂ) + m) * (n : ℂ)) /
              TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (k - 1))) := by
  have haux := truncated_r_k_add_m_mul_aux 3 hq0 hq hk
    (by simpa using hm)
  refine Eq.trans ?_ haux
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, add_zero,
    Nat.cast_one, Nat.cast_ofNat, threeKAddMPoly_eq hq0 m j]
  norm_num

/-- Quotient form of the truncated pentagonal identity for $\rho(k) = 3k + m$:
for $q \ne 0$, $\lVert q \rVert < 1$, $k \ge 1$, $\lVert q^{3k + m} \rVert < 1$, and
$(q^m; q)_\infty \ne 0$,
$\frac{1}{(q^m; q)_\infty} \sum_{j = 0}^{k - 1} (-1)^j q^{j(7j + 2m - 1)/2}
\frac{(q^m; q^3)_j (q^{m+1}; q^3)_j (q^{m+2}; q^3)_j}{(q; q)_j} p(j) =
1 + (-1)^{k-1} \sum_{n=1}^\infty
\frac{q^{\binom{k}{2} + (3k + m)n}}{(q; q)_n} \binom{n - 1}{k - 1}_q$. -/
theorem truncated_three_k_add_m {q m : ℂ} {k : ℕ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hk : 1 ≤ k)
    (hm : ‖q ^ ((3 * k : ℂ) + m)‖ < 1) (hinf : TauCeti.qPochhammerInf (q ^ m) q ≠ 0) :
    (TauCeti.qPochhammerInf (q ^ m) q)⁻¹ *
        (∑ j ∈ Finset.range k,
          (-1 : ℂ) ^ j * q ^ ((j : ℂ) * (7 * j + 2 * m - 1) / 2) *
            (TauCeti.qPochhammer (q ^ m) (q ^ 3) j *
              TauCeti.qPochhammer (q ^ (m + 1)) (q ^ 3) j *
              TauCeti.qPochhammer (q ^ (m + 2)) (q ^ 3) j / TauCeti.qPochhammer q q j) *
            threeKAddMPoly q m j) =
      1 + (-1 : ℂ) ^ (k - 1) * ∑' n : ℕ,
        (if n = 0 then (0 : ℂ)
          else q ^ ((k.choose 2 : ℂ) + ((3 * k : ℂ) + m) * (n : ℂ)) /
            TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (k - 1)) := by
  rw [truncated_three_k_add_m_mul hq0 hq hk hm, ← mul_assoc, inv_mul_cancel₀ hinf, one_mul]

/-- The $q$-polynomial factor in the $\rho(k) = 4k + m$ truncated pentagonal identity. -/
noncomputable def fourKAddMPoly (q m : ℂ) (j : ℕ) : ℂ :=
  1 - q ^ ((5 * j : ℂ) + m) - q ^ ((6 * j + 1 : ℂ) + m) - q ^ ((7 * j + 2 : ℂ) + m) -
    q ^ ((8 * j + 3 : ℂ) + m) + q ^ ((10 * j + 1 : ℂ) + 2 * m) +
    q ^ ((11 * j + 2 : ℂ) + 2 * m) + q ^ ((11 * j + 3 : ℂ) + 2 * m) +
    q ^ ((12 * j + 3 : ℂ) + 2 * m) + q ^ ((12 * j + 4 : ℂ) + 2 * m) +
    q ^ ((12 * j + 5 : ℂ) + 2 * m) - q ^ ((15 * j + 3 : ℂ) + 3 * m) -
    q ^ ((16 * j + 4 : ℂ) + 3 * m) - q ^ ((16 * j + 5 : ℂ) + 3 * m) -
    q ^ ((16 * j + 6 : ℂ) + 3 * m) + q ^ ((20 * j + 6 : ℂ) + 4 * m)

/-- Defining formula for `fourKAddMPoly`. -/
theorem fourKAddMPoly_def (q m : ℂ) (j : ℕ) :
    fourKAddMPoly q m j =
      1 - q ^ ((5 * j : ℂ) + m) - q ^ ((6 * j + 1 : ℂ) + m) - q ^ ((7 * j + 2 : ℂ) + m) -
        q ^ ((8 * j + 3 : ℂ) + m) + q ^ ((10 * j + 1 : ℂ) + 2 * m) +
        q ^ ((11 * j + 2 : ℂ) + 2 * m) + q ^ ((11 * j + 3 : ℂ) + 2 * m) +
        q ^ ((12 * j + 3 : ℂ) + 2 * m) + q ^ ((12 * j + 4 : ℂ) + 2 * m) +
        q ^ ((12 * j + 5 : ℂ) + 2 * m) - q ^ ((15 * j + 3 : ℂ) + 3 * m) -
        q ^ ((16 * j + 4 : ℂ) + 3 * m) - q ^ ((16 * j + 5 : ℂ) + 3 * m) -
        q ^ ((16 * j + 6 : ℂ) + 3 * m) + q ^ ((20 * j + 6 : ℂ) + 4 * m) :=
  rfl

/-- For $q \ne 0$, `fourKAddMPoly q m j` agrees with
`QSeries.pentagonalTruncPoly 4 (q ^ m) q j`. -/
theorem fourKAddMPoly_eq {q : ℂ} (hq0 : q ≠ 0) (m : ℂ) (j : ℕ) :
    fourKAddMPoly q m j = QSeries.pentagonalTruncPoly 4 (q ^ m) q j := by
  rw [fourKAddMPoly_def, QSeries.pentagonalTruncPoly_four]
  simp only [fun x y ↦ Complex.cpow_add x y hq0, cpow_ofNat_mul, cpow_ofNat_eq,
    Complex.cpow_natCast, Complex.cpow_one]
  simp only [pow_add, pow_one, pow_mul_left_nat]
  ring

/-- Denominator-cleared truncated pentagonal identity for $\rho(k) = 4k + m$:
for $q \ne 0$, $\lVert q \rVert < 1$, $k \ge 1$, and $\lVert q^{4k + m} \rVert < 1$,
$\sum_{j = 0}^{k - 1} (-1)^j q^{j(9j + 2m - 1)/2}
\frac{(q^m; q^4)_j (q^{m+1}; q^4)_j (q^{m+2}; q^4)_j (q^{m+3}; q^4)_j}{(q; q)_j} p(j) =
(q^m; q)_\infty \bigl(1 + (-1)^{k-1} \sum_{n=1}^\infty
\frac{q^{\binom{k}{2} + (4k + m)n}}{(q; q)_n} \binom{n - 1}{k - 1}_q\bigr)$. -/
theorem truncated_four_k_add_m_mul {q m : ℂ} {k : ℕ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hk : 1 ≤ k)
    (hm : ‖q ^ ((4 * k : ℂ) + m)‖ < 1) :
    (∑ j ∈ Finset.range k,
      (-1 : ℂ) ^ j * q ^ ((j : ℂ) * (9 * j + 2 * m - 1) / 2) *
        (TauCeti.qPochhammer (q ^ m) (q ^ 4) j *
          TauCeti.qPochhammer (q ^ (m + 1)) (q ^ 4) j *
          TauCeti.qPochhammer (q ^ (m + 2)) (q ^ 4) j *
          TauCeti.qPochhammer (q ^ (m + 3)) (q ^ 4) j / TauCeti.qPochhammer q q j) *
        fourKAddMPoly q m j) =
      TauCeti.qPochhammerInf (q ^ m) q *
        (1 + (-1 : ℂ) ^ (k - 1) * ∑' n : ℕ,
          (if n = 0 then (0 : ℂ)
            else q ^ ((k.choose 2 : ℂ) + ((4 * k : ℂ) + m) * (n : ℂ)) /
              TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (k - 1))) := by
  have haux := truncated_r_k_add_m_mul_aux 4 hq0 hq hk
    (by simpa using hm)
  refine Eq.trans ?_ haux
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 by rfl, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
    fourKAddMPoly_eq hq0 m j]
  norm_num

/-- Quotient form of the truncated pentagonal identity for $\rho(k) = 4k + m$:
for $q \ne 0$, $\lVert q \rVert < 1$, $k \ge 1$, $\lVert q^{4k + m} \rVert < 1$, and
$(q^m; q)_\infty \ne 0$,
$\frac{1}{(q^m; q)_\infty} \sum_{j = 0}^{k - 1} (-1)^j q^{j(9j + 2m - 1)/2}
\frac{(q^m; q^4)_j (q^{m+1}; q^4)_j (q^{m+2}; q^4)_j (q^{m+3}; q^4)_j}{(q; q)_j} p(j) =
1 + (-1)^{k-1} \sum_{n=1}^\infty
\frac{q^{\binom{k}{2} + (4k + m)n}}{(q; q)_n} \binom{n - 1}{k - 1}_q$. -/
theorem truncated_four_k_add_m {q m : ℂ} {k : ℕ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hk : 1 ≤ k)
    (hm : ‖q ^ ((4 * k : ℂ) + m)‖ < 1) (hinf : TauCeti.qPochhammerInf (q ^ m) q ≠ 0) :
    (TauCeti.qPochhammerInf (q ^ m) q)⁻¹ *
        (∑ j ∈ Finset.range k,
          (-1 : ℂ) ^ j * q ^ ((j : ℂ) * (9 * j + 2 * m - 1) / 2) *
            (TauCeti.qPochhammer (q ^ m) (q ^ 4) j *
              TauCeti.qPochhammer (q ^ (m + 1)) (q ^ 4) j *
              TauCeti.qPochhammer (q ^ (m + 2)) (q ^ 4) j *
              TauCeti.qPochhammer (q ^ (m + 3)) (q ^ 4) j / TauCeti.qPochhammer q q j) *
            fourKAddMPoly q m j) =
      1 + (-1 : ℂ) ^ (k - 1) * ∑' n : ℕ,
        (if n = 0 then (0 : ℂ)
          else q ^ ((k.choose 2 : ℂ) + ((4 * k : ℂ) + m) * (n : ℂ)) /
            TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (k - 1)) := by
  rw [truncated_four_k_add_m_mul hq0 hq hk hm, ← mul_assoc, inv_mul_cancel₀ hinf, one_mul]

end HigherSlopes

/-! ### Part 4: Divergence Counterexample When $\lVert q^{2k + m} \rVert \ge 1$ -/

section Counterexample

/-- Divergence counterexample showing that the $\rho(k) = 2k + m$ finite truncation identity
requires a convergence bound such as $\lVert q^{2k + m} \rVert < 1$: at $q = 1 / 2$, $k = 1$,
and $m = -5 / 2$, one has $0 < \lVert q \rVert < 1$ and $(q^m; q)_\infty \ne 0$, yet the
remainder series diverges. -/
theorem erratum_theoreminfinite_counterexample :
    let q : ℂ := 1 / 2
    let m : ℂ := -5 / 2
    0 < ‖q‖ ∧ ‖q‖ < 1 ∧ TauCeti.qPochhammerInf (q ^ m) q ≠ 0 ∧
      ¬ Summable (fun n : ℕ ↦ if n = 0 then (0 : ℂ)
        else q ^ ((1 : ℕ).choose 2 + (2 * (1 : ℕ) + m) * (n : ℂ)) /
          TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n - 1) (1 - 1)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · refine TauCeti.qPochhammerInf_ne_zero (by norm_num) fun n hn ↦ ?_
    have hnorm : ‖(1 / 2 : ℂ) ^ (-5 / 2 : ℂ) * (1 / 2 : ℂ) ^ n‖ = 1 := by
      rw [hn, norm_one]
    have hnorm_m : ‖(1 / 2 : ℂ) ^ (-5 / 2 : ℂ)‖ = (1 / 2 : ℝ) ^ (-5 / 2 : ℝ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      norm_num
    rw [norm_mul, norm_pow, hnorm_m, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hnorm
    have hsq : ((1 / 2 : ℝ) ^ (-5 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) ^ 2 = 1 := by
      rw [hnorm, one_pow]
    have hrpow : ((1 / 2 : ℝ) ^ (-5 / 2 : ℝ)) ^ 2 = (32 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [mul_pow, hrpow, ← pow_mul, show (1 / 2 : ℝ) ^ (n * 2) = ((2 : ℝ) ^ (2 * n))⁻¹ by
      rw [mul_comm n 2, one_div, inv_pow]] at hsq
    have hpow_eq : (2 : ℝ) ^ (2 * n) = 32 := by
      have hpos : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
      field_simp [hpos] at hsq
      linarith
    have hnat : 2 ^ (2 * n) = 32 := by exact_mod_cast hpow_eq
    rcases le_or_gt n 2 with hn2 | hn3
    · have hle : 2 ^ (2 * n) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hge : 2 ^ 6 ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  · have heq : (fun n : ℕ ↦ if n = 0 then (0 : ℂ)
        else (1 / 2 : ℂ) ^ ((1 : ℕ).choose 2 + (2 * (1 : ℕ) + (-5 / 2 : ℂ)) * (n : ℂ)) /
          TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n * QAnalogue.qBinom (1 / 2) (n - 1) (1 - 1)) =
        QSeries.truncatedPentagonalRhsTerm 2 ((1 / 2 : ℂ) ^ (-5 / 2 : ℂ)) (1 / 2) 1 := by
      funext n
      simpa using cpow_rhs_term_eq 2 (by norm_num : (1 / 2 : ℂ) ≠ 0) (-5 / 2 : ℂ) 1 n
    rw [heq]
    exact QSeries.not_summable_truncatedPentagonalRhsTerm_witness

end Counterexample

end Papers.arxiv_2504_04697
