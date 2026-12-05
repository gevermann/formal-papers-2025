module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "$q$-analogues of
   $\pi$-formulas due to Ramanujan and Guillera", arXiv:2509.05897,
   https://arxiv.org/abs/2509.05897v1. Original paper copyright (c) 2025 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05897.GuilleraCarlson

/-!
# Guillera's $q$-Analogues of $\pi$-Formulas: Theorems 3 and 4 (Section 4)

Formalization of the main series identities of Section 4 (*$q$-analogues of Guillera's formulas*)
of John M. Campbell's paper *$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera*
(`arXiv:2509.05897`):

1. **Series and polynomial definitions (`GuilleraSeriesDefs`)**:
   `guilleraFirstPoly`, `guilleraFirstTerm`, `guilleraSecondNumPoly`, `guilleraSecondDenPoly`,
   and `guilleraSecondTerm`, together with their `*_def` unfoldings.
2. **Algebraic specializations at $k = 0$ and $k = 1/2$ (`GuilleraReductions`)**:
   reduction of `guilleraG 0 (1 / 2) q` to `rhsRatioThree q`, scalar proportionality between
   `guilleraFirstTerm n q` and `guilleraG n 0 q`, and scalar proportionality between
   `guilleraSecondTerm n q` and `guilleraH n 0 q`.
3. **Annulus bounds, holomorphy, and analytic continuation (`GuilleraMainTheorems`)**:
   uniform summable bounds on closed annuli, holomorphy on `{q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}`,
   direct evaluation at `q = 0`, and complete proofs of `theorem_qGuillerafirst` (Theorem 3) and
   `theorem_qGuillerasecond` (Theorem 4) on the full open unit disk `{q : ℂ | ‖q‖ < 1}`.

## Main declarations

* `Papers.arxiv_2509_05897.guilleraFirstPoly`, `Papers.arxiv_2509_05897.guilleraFirstTerm`,
  `Papers.arxiv_2509_05897.guilleraSecondNumPoly`,
  `Papers.arxiv_2509_05897.guilleraSecondDenPoly`,
  `Papers.arxiv_2509_05897.guilleraSecondTerm`: polynomial and summand definitions for
  Theorems 3 and 4, with `*_def` expansions.
* `Papers.arxiv_2509_05897.theorem_qGuillerafirst`: Theorem 3 on
  `{q : ℂ | ‖q‖ < 1}`.
* `Papers.arxiv_2509_05897.theorem_qGuillerasecond`: Theorem 4 on
  `{q : ℂ | ‖q‖ < 1}`.

## Source correspondence

* Section 4 (`\label{qGuillerafirst}`, lines 935--987): `guilleraFirstPoly`, `guilleraFirstTerm`,
  `theorem_qGuillerafirst`.
* Section 4 (`\label{qGuillerasecond}`, lines 1014--1115): `guilleraSecondNumPoly`,
  `guilleraSecondDenPoly`, `guilleraSecondTerm`, `theorem_qGuillerasecond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Set Topology

/-! ### Series and Polynomial Definitions for Theorems 3 and 4 -/

section GuilleraSeriesDefs

/-- The 14-term $q$-polynomial $\rho(n, q)$ in Theorem 3. -/
noncomputable def guilleraFirstPoly (n : ℕ) (q : ℂ) : ℂ :=
  3 * q ^ (2 * n + 1) - 3 * q ^ (4 * n + 1) + 3 * q ^ (4 * n + 2) - 2 * q ^ (6 * n + 1) -
    3 * q ^ (6 * n + 2) + q ^ (6 * n + 3) + q ^ (8 * n + 1) - 3 * q ^ (8 * n + 2) -
    2 * q ^ (8 * n + 3) + 3 * q ^ (10 * n + 2) - 3 * q ^ (10 * n + 3) + 3 * q ^ (12 * n + 3) +
    q ^ (14 * n + 4) + 1

/-- Definitional expansion of `guilleraFirstPoly`. -/
theorem guilleraFirstPoly_def (n : ℕ) (q : ℂ) :
    guilleraFirstPoly n q =
      3 * q ^ (2 * n + 1) - 3 * q ^ (4 * n + 1) + 3 * q ^ (4 * n + 2) - 2 * q ^ (6 * n + 1) -
        3 * q ^ (6 * n + 2) + q ^ (6 * n + 3) + q ^ (8 * n + 1) - 3 * q ^ (8 * n + 2) -
        2 * q ^ (8 * n + 3) + 3 * q ^ (10 * n + 2) - 3 * q ^ (10 * n + 3) +
        3 * q ^ (12 * n + 3) + q ^ (14 * n + 4) + 1 := by
  rfl

/-- The $n$-th series summand in Theorem 3. -/
noncomputable def guilleraFirstTerm (n : ℕ) (q : ℂ) : ℂ :=
  q ^ (2 * n ^ 2) *
    (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 5 *
        TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 3)) *
    (TauCeti.qPochhammer q (q ^ 4) n * TauCeti.qPochhammer (q ^ 3) (q ^ 4) n) *
    guilleraFirstPoly n q

/-- Definitional expansion of `guilleraFirstTerm`. -/
theorem guilleraFirstTerm_def (n : ℕ) (q : ℂ) :
    guilleraFirstTerm n q =
      q ^ (2 * n ^ 2) *
        (TauCeti.qPochhammer q (q ^ 2) n ^ 3 /
          (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 5 *
            TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 3)) *
        (TauCeti.qPochhammer q (q ^ 4) n * TauCeti.qPochhammer (q ^ 3) (q ^ 4) n) *
        guilleraFirstPoly n q := by
  rfl

/-- The numerator $q$-polynomial $\rho_1(n, q)$ in Theorem 4. -/
noncomputable def guilleraSecondNumPoly (n : ℕ) (q : ℂ) : ℂ :=
  (q ^ (2 * (n + 1) ^ 2) + 5 * q ^ (2 * (n + 1) * (n + 3)) - q ^ (2 * n ^ 2 + 2 * n + 3) -
    3 * q ^ (2 * n ^ 2 + 4 * n + 4) + q ^ (2 * n ^ 2 + 6 * n + 2) +
    3 * q ^ (2 * n ^ 2 + 6 * n + 3) - q ^ (2 * n ^ 2 + 6 * n + 5) - q ^ (2 * n ^ 2 + 8 * n + 1) +
    3 * q ^ (2 * n ^ 2 + 8 * n + 3) + 6 * q ^ (2 * n ^ 2 + 8 * n + 4) -
    3 * q ^ (2 * n ^ 2 + 10 * n + 2) - 5 * q ^ (2 * n ^ 2 + 10 * n + 3) +
    q ^ (2 * n ^ 2 + 10 * n + 4) + 5 * q ^ (2 * n ^ 2 + 10 * n + 7) -
    6 * q ^ (2 * n ^ 2 + 12 * n + 3) - 6 * q ^ (2 * n ^ 2 + 12 * n + 4) -
    5 * q ^ (2 * n ^ 2 + 12 * n + 5) - 6 * q ^ (2 * n ^ 2 + 12 * n + 6) -
    q ^ (2 * n ^ 2 + 12 * n + 8) + 5 * q ^ (2 * n ^ 2 + 14 * n + 2) +
    q ^ (2 * n ^ 2 + 14 * n + 3) - 2 * q ^ (2 * n ^ 2 + 14 * n + 5) -
    5 * q ^ (2 * n ^ 2 + 14 * n + 6) - 17 * q ^ (2 * n ^ 2 + 14 * n + 7) -
    3 * q ^ (2 * n ^ 2 + 14 * n + 9) + 6 * q ^ (2 * n ^ 2 + 16 * n + 3) +
    3 * q ^ (2 * n ^ 2 + 16 * n + 4) + 6 * q ^ (2 * n ^ 2 + 16 * n + 5) +
    17 * q ^ (2 * n ^ 2 + 16 * n + 6) + q ^ (2 * n ^ 2 + 16 * n + 7) +
    2 * q ^ (2 * n ^ 2 + 16 * n + 8) - q ^ (2 * n ^ 2 + 16 * n + 10) -
    q ^ (2 * n ^ 2 + 18 * n + 2)) +
  (2 * q ^ (2 * n ^ 2 + 18 * n + 4) +
    q ^ (2 * n ^ 2 + 18 * n + 5) + 17 * q ^ (2 * n ^ 2 + 18 * n + 6) +
    6 * q ^ (2 * n ^ 2 + 18 * n + 7) + 3 * q ^ (2 * n ^ 2 + 18 * n + 8) +
    6 * q ^ (2 * n ^ 2 + 18 * n + 9) - 3 * q ^ (2 * n ^ 2 + 20 * n + 3) -
    17 * q ^ (2 * n ^ 2 + 20 * n + 5) - 5 * q ^ (2 * n ^ 2 + 20 * n + 6) -
    2 * q ^ (2 * n ^ 2 + 20 * n + 7) + q ^ (2 * n ^ 2 + 20 * n + 9) +
    5 * q ^ (2 * n ^ 2 + 20 * n + 10) - q ^ (2 * n ^ 2 + 22 * n + 4) -
    6 * q ^ (2 * n ^ 2 + 22 * n + 6) - 5 * q ^ (2 * n ^ 2 + 22 * n + 7) -
    6 * q ^ (2 * n ^ 2 + 22 * n + 8) - 6 * q ^ (2 * n ^ 2 + 22 * n + 9) +
    5 * q ^ (2 * n ^ 2 + 24 * n + 5) + q ^ (2 * n ^ 2 + 24 * n + 8) -
    5 * q ^ (2 * n ^ 2 + 24 * n + 9) - 3 * q ^ (2 * n ^ 2 + 24 * n + 10) +
    5 * q ^ (2 * n ^ 2 + 26 * n + 6) + 6 * q ^ (2 * n ^ 2 + 26 * n + 8) +
    3 * q ^ (2 * n ^ 2 + 26 * n + 9) - q ^ (2 * n ^ 2 + 26 * n + 11) -
    q ^ (2 * n ^ 2 + 28 * n + 7) + 3 * q ^ (2 * n ^ 2 + 28 * n + 9) +
    q ^ (2 * n ^ 2 + 28 * n + 10) - 3 * q ^ (2 * n ^ 2 + 30 * n + 8) +
    q ^ (2 * n ^ 2 + 30 * n + 10) - q ^ (2 * n ^ 2 + 32 * n + 9))

/-- Definitional expansion of `guilleraSecondNumPoly`. -/
theorem guilleraSecondNumPoly_def (n : ℕ) (q : ℂ) :
    guilleraSecondNumPoly n q =
      (q ^ (2 * (n + 1) ^ 2) + 5 * q ^ (2 * (n + 1) * (n + 3)) - q ^ (2 * n ^ 2 + 2 * n + 3) -
        3 * q ^ (2 * n ^ 2 + 4 * n + 4) + q ^ (2 * n ^ 2 + 6 * n + 2) +
        3 * q ^ (2 * n ^ 2 + 6 * n + 3) - q ^ (2 * n ^ 2 + 6 * n + 5) -
        q ^ (2 * n ^ 2 + 8 * n + 1) + 3 * q ^ (2 * n ^ 2 + 8 * n + 3) +
        6 * q ^ (2 * n ^ 2 + 8 * n + 4) - 3 * q ^ (2 * n ^ 2 + 10 * n + 2) -
        5 * q ^ (2 * n ^ 2 + 10 * n + 3) + q ^ (2 * n ^ 2 + 10 * n + 4) +
        5 * q ^ (2 * n ^ 2 + 10 * n + 7) - 6 * q ^ (2 * n ^ 2 + 12 * n + 3) -
        6 * q ^ (2 * n ^ 2 + 12 * n + 4) - 5 * q ^ (2 * n ^ 2 + 12 * n + 5) -
        6 * q ^ (2 * n ^ 2 + 12 * n + 6) - q ^ (2 * n ^ 2 + 12 * n + 8) +
        5 * q ^ (2 * n ^ 2 + 14 * n + 2) + q ^ (2 * n ^ 2 + 14 * n + 3) -
        2 * q ^ (2 * n ^ 2 + 14 * n + 5) - 5 * q ^ (2 * n ^ 2 + 14 * n + 6) -
        17 * q ^ (2 * n ^ 2 + 14 * n + 7) - 3 * q ^ (2 * n ^ 2 + 14 * n + 9) +
        6 * q ^ (2 * n ^ 2 + 16 * n + 3) + 3 * q ^ (2 * n ^ 2 + 16 * n + 4) +
        6 * q ^ (2 * n ^ 2 + 16 * n + 5) + 17 * q ^ (2 * n ^ 2 + 16 * n + 6) +
        q ^ (2 * n ^ 2 + 16 * n + 7) + 2 * q ^ (2 * n ^ 2 + 16 * n + 8) -
        q ^ (2 * n ^ 2 + 16 * n + 10) - q ^ (2 * n ^ 2 + 18 * n + 2)) +
      (2 * q ^ (2 * n ^ 2 + 18 * n + 4) + q ^ (2 * n ^ 2 + 18 * n + 5) +
        17 * q ^ (2 * n ^ 2 + 18 * n + 6) + 6 * q ^ (2 * n ^ 2 + 18 * n + 7) +
        3 * q ^ (2 * n ^ 2 + 18 * n + 8) + 6 * q ^ (2 * n ^ 2 + 18 * n + 9) -
        3 * q ^ (2 * n ^ 2 + 20 * n + 3) - 17 * q ^ (2 * n ^ 2 + 20 * n + 5) -
        5 * q ^ (2 * n ^ 2 + 20 * n + 6) - 2 * q ^ (2 * n ^ 2 + 20 * n + 7) +
        q ^ (2 * n ^ 2 + 20 * n + 9) + 5 * q ^ (2 * n ^ 2 + 20 * n + 10) -
        q ^ (2 * n ^ 2 + 22 * n + 4) - 6 * q ^ (2 * n ^ 2 + 22 * n + 6) -
        5 * q ^ (2 * n ^ 2 + 22 * n + 7) - 6 * q ^ (2 * n ^ 2 + 22 * n + 8) -
        6 * q ^ (2 * n ^ 2 + 22 * n + 9) + 5 * q ^ (2 * n ^ 2 + 24 * n + 5) +
        q ^ (2 * n ^ 2 + 24 * n + 8) - 5 * q ^ (2 * n ^ 2 + 24 * n + 9) -
        3 * q ^ (2 * n ^ 2 + 24 * n + 10) + 5 * q ^ (2 * n ^ 2 + 26 * n + 6) +
        6 * q ^ (2 * n ^ 2 + 26 * n + 8) + 3 * q ^ (2 * n ^ 2 + 26 * n + 9) -
        q ^ (2 * n ^ 2 + 26 * n + 11) - q ^ (2 * n ^ 2 + 28 * n + 7) +
        3 * q ^ (2 * n ^ 2 + 28 * n + 9) + q ^ (2 * n ^ 2 + 28 * n + 10) -
        3 * q ^ (2 * n ^ 2 + 30 * n + 8) + q ^ (2 * n ^ 2 + 30 * n + 10) -
        q ^ (2 * n ^ 2 + 32 * n + 9)) := by
  rfl

/-- The denominator polynomial $\rho_2(n, q) = 1 - q^{4n - 1}$ in Theorem 4. -/
noncomputable def guilleraSecondDenPoly (n : ℕ) (q : ℂ) : ℂ :=
  1 - q ^ (4 * (n : ℤ) - 1)

/-- Definitional expansion of `guilleraSecondDenPoly`. -/
theorem guilleraSecondDenPoly_def (n : ℕ) (q : ℂ) :
    guilleraSecondDenPoly n q = 1 - q ^ (4 * (n : ℤ) - 1) := by
  rfl

/-- The $n$-th series summand in Theorem 4. -/
noncomputable def guilleraSecondTerm (n : ℕ) (q : ℂ) : ℂ :=
  (TauCeti.qPochhammer q (q ^ 2) n ^ 6 /
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (q ^ 4) (q ^ 2) n ^ 2 *
        TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n ^ 2)) *
    (TauCeti.qPochhammer q⁻¹ (q ^ 4) n * TauCeti.qPochhammer q (q ^ 4) n) *
    (guilleraSecondNumPoly n q / guilleraSecondDenPoly n q)

/-- Definitional expansion of `guilleraSecondTerm`. -/
theorem guilleraSecondTerm_def (n : ℕ) (q : ℂ) :
    guilleraSecondTerm n q =
      (TauCeti.qPochhammer q (q ^ 2) n ^ 6 /
          (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (q ^ 4) (q ^ 2) n ^ 2 *
            TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n ^ 2)) *
        (TauCeti.qPochhammer q⁻¹ (q ^ 4) n * TauCeti.qPochhammer q (q ^ 4) n) *
        (guilleraSecondNumPoly n q / guilleraSecondDenPoly n q) := by
  rfl

end GuilleraSeriesDefs

/-! ### Algebraic Specializations at $k = 0$ and $k = 1/2$ -/

section GuilleraReductions

private lemma qPochhammer_mul_shift {K : Type*} [CommRing K] (a q : K) (n : ℕ) :
    (1 - a) * TauCeti.qPochhammer (a * q) q n =
      TauCeti.qPochhammer a q n * (1 - a * q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← mul_assoc, ih, pow_succ']
    ring

private lemma one_sub_pow_ne_zero_disk {q : ℂ} (hq1 : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - q ^ m ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 hm.ne'
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma one_add_pow_ne_zero_disk {q : ℂ} (hq1 : ‖q‖ < 1) (m : ℕ) :
    1 + q ^ m ≠ 0 := by
  cases m with
  | zero => norm_num
  | succ m =>
    intro h
    have h1 : q ^ (m + 1) = -1 := by linear_combination h
    have hlt : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [h1, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma qPochhammer_ne_zero_disk {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer a b n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ hj
  have hlt : ‖a * b ^ j‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg b) hb.le)).trans_lt ha
  rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma qPochhammer_odd_sq_ne_zero {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (a : ℤ)
    (n : ℕ) : TauCeti.qPochhammer (q ^ (2 * a + 1)) (q ^ 2) n ≠ 0 := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ hj
  have hp : q ^ (2 * a + 1) * (q ^ 2) ^ j = q ^ (2 * (a + (j : ℤ)) + 1) := by
    rw [← pow_mul, ← zpow_natCast q (2 * j), ← zpow_add₀ hq_ne]
    congr 1; push_cast; ring
  rw [hp] at hj
  exact guillera_odd_zpow_ne_one hq0 hq1 (a + (j : ℤ)) hj

private noncomputable def guilleraTauDiag (q X : ℂ) : ℂ :=
  -3 * q * X ^ 6 - 3 * q ^ 2 * X ^ 8 + q * X ^ 10 - 2 * q ^ 3 * X ^ 10 +
    3 * q ^ 2 * X ^ 12 + 3 * q ^ 3 * X ^ 14 + q ^ 4 * X ^ 16 +
    3 * q * X ^ 2 + 3 * q ^ 2 * X ^ 4 - 2 * q * X ^ 6 + q ^ 3 * X ^ 6 -
    3 * q ^ 2 * X ^ 8 - 3 * q ^ 3 * X ^ 10 + 1

private lemma guilleraTau_diag_eq (q : ℂ) (n : ℕ) :
    guilleraTau n (n : ℂ) q = guilleraTauDiag q (q ^ n) := by
  rw [guilleraTau_def, guilleraTauDiag]
  have hp : ∀ a b : ℕ,
      q ^ (2 * (n : ℂ) + ((a * n + b : ℕ) : ℂ)) = q ^ b * (q ^ n) ^ (a + 2) := by
    intro a b
    rw [show 2 * (n : ℂ) + ((a * n + b : ℕ) : ℂ) = (((a + 2) * n + b : ℕ) : ℂ) by
        push_cast; ring,
      Complex.cpow_natCast, ← pow_mul, ← pow_add]
    congr 1; ring
  have hq_pow : ∀ a b : ℕ, q ^ (a * n + b) = q ^ b * (q ^ n) ^ a := by
    intro a b; rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [hp 4 1, hp 6 2, hp 8 1, hp 8 3, hp 10 2, hp 12 3, hp 14 4,
    hq_pow 2 1, hq_pow 4 2, hq_pow 6 1, hq_pow 6 3, hq_pow 8 2, hq_pow 10 3]
  ring

private lemma pow_quad_split (q : ℂ) (n a b : ℕ) :
    q ^ (2 * n ^ 2 + a * n + b) = q ^ (2 * n ^ 2) * q ^ b * (q ^ n) ^ a := by
  rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

private lemma guilleraSecondNumPoly_factor (n : ℕ) (q : ℂ) :
    guilleraSecondNumPoly n q =
      q ^ (2 * n ^ 2) * (q - (q ^ n) ^ 4) *
        (-q ^ 3 * (q ^ n) ^ 10 * (1 - q * (q ^ n) ^ 2) ^ 4 * (q - (q ^ n) ^ 2) -
          q * (q ^ n) ^ 2 * (1 - q ^ 2 * (q ^ n) ^ 4) ^ 2 * (q - (q ^ n) ^ 2) *
            guilleraTauDiag q (q ^ n)) := by
  have he1 : q ^ (2 * (n + 1) ^ 2) = q ^ (2 * n ^ 2) * q ^ 2 * (q ^ n) ^ 4 := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have he2 : q ^ (2 * (n + 1) * (n + 3)) = q ^ (2 * n ^ 2) * q ^ 6 * (q ^ n) ^ 8 := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  rw [guilleraSecondNumPoly_def, guilleraTauDiag, he1, he2]
  simp only [pow_quad_split]
  generalize q ^ (2 * n ^ 2) = P, q ^ n = X
  ring

private lemma guilleraG_zero_one_half_eq {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    guilleraG 0 (1 / 2) q = -(q + 1) ^ 6 / q ^ 2 * rhsRatioThree q := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have h1q : 1 - q ≠ 0 := by simpa using one_sub_pow_ne_zero_disk hq1 (by norm_num : 0 < 1)
  have h1pq : 1 + q ≠ 0 := by simpa using one_add_pow_ne_zero_disk hq1 1
  have hN0 : guilleraNPoch 0 q = 1 := by
    rw [guilleraNPoch_def]; simp
  have hK0 : guilleraKPoch 0 (1 / 2) q = rhsRatioThree q := by
    rw [guilleraKPoch_def, rhsRatioThree_def, qPochhammerHalf_def, qPochhammerHalf_def,
      qPochhammerHalf_def]
    have h2h : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
    have h3z : (3 - 4 * ((0 : ℕ) : ℤ)) = (3 : ℤ) := rfl
    rw [h2h, Complex.cpow_one, h3z, show q ^ (3 : ℤ) = q ^ 3 from zpow_ofNat q 3,
      show 2 + 2 * 0 = 2 from rfl,
      mul_comm (TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 3 * q) (q ^ 2))]
  have htau : guilleraTau 0 (1 / 2) q = (1 + q) ^ 3 * (1 - q) ^ 2 := by
    rw [guilleraTau_def]
    have hp : ∀ b : ℕ, q ^ (2 * (1 / 2 : ℂ) + (b : ℂ)) = q ^ (b + 1) := by
      intro b
      rw [show 2 * (1 / 2 : ℂ) + (b : ℂ) = ((b + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_natCast]
    simp only [Nat.mul_zero, zero_add, hp]
    ring
  rw [guilleraG_def, hN0, hK0, htau]
  have hp1 : q ^ (2 * (1 / 2 : ℂ) + ((2 * 0 ^ 2 : ℕ) : ℂ)) = q := by
    rw [show 2 * (1 / 2 : ℂ) + ((2 * 0 ^ 2 : ℕ) : ℂ) = 1 by norm_num, Complex.cpow_one]
  have hp2 : q ^ (1 - 2 * (1 / 2 : ℂ)) = 1 := by
    rw [show (1 : ℂ) - 2 * (1 / 2 : ℂ) = 0 by norm_num, Complex.cpow_zero]
  have hp3 : q ^ (2 * (1 / 2 : ℂ) + 2) = q ^ 3 := by
    rw [show 2 * (1 / 2 : ℂ) + 2 = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  simp only [hp1, hp2, hp3, Nat.mul_zero, pow_zero, zero_add, pow_one]
  field_simp [hq_ne, h1q, h1pq]
  ring

private lemma guilleraFirstTerm_eq_G_zero {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) :
    guilleraFirstTerm n q = (-q ^ 2 * (1 - q) ^ 2 / (1 + q) ^ 2) * guilleraG n 0 q := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  have h1q : 1 - q ≠ 0 := by simpa using one_sub_pow_ne_zero_disk hq1 (by norm_num : 0 < 1)
  have h1pq : 1 + q ≠ 0 := by simpa using one_add_pow_ne_zero_disk hq1 1
  have h1p2n : 1 + q ^ (2 * n) ≠ 0 := one_add_pow_ne_zero_disk hq1 (2 * n)
  have h1p2n1 : 1 + q ^ (2 * n + 1) ≠ 0 := one_add_pow_ne_zero_disk hq1 (2 * n + 1)
  have hK0 : guilleraKPoch n 0 q = 1 := by
    have h := guilleraKPoch_natCast hq0 hq1 n 0
    simpa [TauCeti.qPochhammer_zero] using h
  have htau : guilleraTau n 0 q = guilleraFirstPoly n q := by
    rw [guilleraTau_def, guilleraFirstPoly_def]
    simp only [mul_zero, zero_add, Complex.cpow_natCast]
    ring
  have hs1 : TauCeti.qPochhammer (-1) (q ^ 2) n =
      2 * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n / (1 + q ^ (2 * n)) := by
    refine eq_div_of_mul_eq h1p2n ?_
    have h := (qPochhammer_mul_shift (-1 : ℂ) (q ^ 2) n).symm
    rwa [show (1 : ℂ) - -1 = 2 by norm_num, show (-1 : ℂ) * q ^ 2 = -q ^ 2 by ring,
      show 1 - (-1 : ℂ) * (q ^ 2) ^ n = 1 + q ^ (2 * n) by rw [← pow_mul]; ring] at h
  have hs2 : TauCeti.qPochhammer (-q) (q ^ 2) n =
      (1 + q) * TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n / (1 + q ^ (2 * n + 1)) := by
    refine eq_div_of_mul_eq h1p2n1 ?_
    have h := (qPochhammer_mul_shift (-q) (q ^ 2) n).symm
    rwa [show 1 - -q = 1 + q by ring, show (-q) * q ^ 2 = -q ^ 3 by ring,
      show 1 - (-q) * (q ^ 2) ^ n = 1 + q ^ (2 * n + 1) by rw [← pow_mul, pow_succ']; ring] at h
  have hs3 : TauCeti.qPochhammer q⁻¹ (q ^ 4) n * (q ^ 2 - q ^ (4 * n + 1)) =
      -(1 - q) * q * TauCeti.qPochhammer (q ^ 3) (q ^ 4) n := by
    have h := congrArg (· * q ^ 2) (qPochhammer_mul_shift q⁻¹ (q ^ 4) n).symm
    have ha1 : q⁻¹ * q ^ 4 = q ^ 3 := by field_simp [hq_ne]
    have ha2 : (1 - q⁻¹ * (q ^ 4) ^ n) * q ^ 2 = q ^ 2 - q ^ (4 * n + 1) := by
      rw [← pow_mul, pow_succ q (4 * n), show q ^ 2 = q * q by ring, sub_mul, one_mul,
        show q⁻¹ * q ^ (4 * n) * (q * q) = (q⁻¹ * q) * (q ^ (4 * n) * q) by ring,
        inv_mul_cancel₀ hq_ne, one_mul]
    have ha3 : (1 - q⁻¹) * q ^ 2 = -(1 - q) * q := by
      rw [show q ^ 2 = q * q by ring, sub_mul, one_mul, ← mul_assoc, inv_mul_cancel₀ hq_ne,
        one_mul]
      ring
    rw [ha1] at h
    calc TauCeti.qPochhammer q⁻¹ (q ^ 4) n * (q ^ 2 - q ^ (4 * n + 1))
        = TauCeti.qPochhammer q⁻¹ (q ^ 4) n * (1 - q⁻¹ * (q ^ 4) ^ n) * q ^ 2 := by
            rw [← ha2]; ring
      _ = (1 - q⁻¹) * TauCeti.qPochhammer (q ^ 3) (q ^ 4) n * q ^ 2 := by rw [h]
      _ = ((1 - q⁻¹) * q ^ 2) * TauCeti.qPochhammer (q ^ 3) (q ^ 4) n := by ring
      _ = -(1 - q) * q * TauCeti.qPochhammer (q ^ 3) (q ^ 4) n := by rw [ha3]
  have hc1 : q ^ (2 * (0 : ℂ) + ((2 * n ^ 2 : ℕ) : ℂ)) = q ^ (2 * n ^ 2) := by
    rw [mul_zero, zero_add, Complex.cpow_natCast]
  have hc2 : q ^ (1 - 2 * (0 : ℂ)) * (q ^ (2 * (0 : ℂ) + 2) - q ^ (4 * n + 1)) =
      q * (q ^ 2 - q ^ (4 * n + 1)) := by
    rw [mul_zero, sub_zero, zero_add, Complex.cpow_one,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hp2 := qPochhammer_ne_zero_disk (a := -q ^ 2) (by rwa [norm_neg]) hq2 n
  have hp3 := qPochhammer_ne_zero_disk hq2 hq2 n
  have hp4 := qPochhammer_ne_zero_disk (a := -q ^ 3) (by rwa [norm_neg]) hq2 n
  rw [guilleraFirstTerm_def, guilleraG_def, guilleraNPoch_def, hK0, htau, hc1, hc2,
    add_comm q 1, hs1, hs2]
  generalize TauCeti.qPochhammer q (q ^ 2) n = P1, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n = P2,
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) n = P3, TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n = P4,
    TauCeti.qPochhammer q⁻¹ (q ^ 4) n = P5, TauCeti.qPochhammer q (q ^ 4) n = P6,
    TauCeti.qPochhammer (q ^ 3) (q ^ 4) n = P7, q ^ (2 * n ^ 2) = Q, guilleraFirstPoly n q = R,
    q ^ 2 - q ^ (4 * n + 1) = W, 1 - q = u, 1 + q = v,
    1 + q ^ (2 * n) = U, 1 + q ^ (2 * n + 1) = V
    at hp2 hp3 hp4 h1q h1pq h1p2n h1p2n1 hs3 ⊢
  simp only [div_pow, div_div_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, div_div]
  rw [div_eq_div_iff (by simp [hp2, hp3, hp4])
    (by simp [hq_ne, h1q, h1pq, h1p2n, h1p2n1, hp2, hp3, hp4])]
  linear_combination 8 * Q * P1 ^ 3 * P2 ^ 3 * P3 ^ 5 * P4 ^ 3 * P6 * R *
    v ^ 5 * u ^ 2 * q ^ 3 * U ^ 3 * V ^ 3 * hs3

private noncomputable def guilleraSecondPcore (n : ℕ) (q : ℂ) : ℂ :=
  q ^ (2 * n ^ 2) *
    (TauCeti.qPochhammer q (q ^ 2) n ^ 6 /
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 3 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 3 * TauCeti.qPochhammer (q ^ 4) (q ^ 2) n ^ 2 *
        TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n ^ 2)) *
    (TauCeti.qPochhammer q⁻¹ (q ^ 4) n * TauCeti.qPochhammer q (q ^ 4) n)

private lemma q_sub_pow_four_ne_zero {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) :
    q - (q ^ n) ^ 4 ≠ 0 := fun h ↦
  guillera_odd_zpow_ne_one hq0 hq1 (2 * (n : ℤ) - 1) <| by
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
    have hX4 : q ^ (4 * (n : ℤ)) = q := by
      rw [show (4 * (n : ℤ)) = ((4 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, mul_comm 4 n,
        pow_mul]
      linear_combination -h
    rw [show 2 * (2 * (n : ℤ) - 1) + 1 = 4 * (n : ℤ) + -1 by ring, zpow_add₀ hq_ne, hX4,
      zpow_neg_one, mul_inv_cancel₀ hq_ne]

private lemma guilleraSecond_shift_22n {q : ℂ} (hq1 : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (q ^ (2 + 2 * n)) (q ^ 2) n =
      (1 - q ^ 2 * (q ^ n) ^ 2) * TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n /
        (1 - q ^ 2 * (q ^ n) ^ 4) := by
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ n := ⟨_, rfl⟩; rw [← hX]
  have hX2_pow : (q ^ 2) ^ n = X ^ 2 := by rw [hX, ← pow_mul, ← pow_mul, mul_comm]
  have hX4_pow : (q ^ 4) ^ n = X ^ 4 := by rw [hX, ← pow_mul, ← pow_mul, mul_comm]
  have h1q2X4 : 1 - q ^ 2 * X ^ 4 ≠ 0 := by
    rw [← hX4_pow, ← pow_mul, ← pow_add]; exact one_sub_pow_ne_zero_disk hq1 (by omega)
  refine eq_div_of_mul_eq h1q2X4 ?_
  have h := (qPochhammer_mul_shift (q ^ (2 + 2 * n)) (q ^ 2) n).symm
  have ha1 : q ^ (2 + 2 * n) * q ^ 2 = q ^ (4 + 2 * n) := by rw [← pow_add]; congr 1; omega
  have ha2 : q ^ (2 + 2 * n) = q ^ 2 * X ^ 2 := by rw [pow_add, pow_mul, hX2_pow]
  have ha3 : 1 - q ^ (2 + 2 * n) * (q ^ 2) ^ n = 1 - q ^ 2 * X ^ 4 := by rw [ha2, hX2_pow]; ring
  have ha4 : 1 - q ^ (2 + 2 * n) = 1 - q ^ 2 * X ^ 2 := by rw [ha2]
  rwa [ha1, ha3, ha4] at h

private lemma guilleraSecond_NK_prod {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) :
    q ^ (2 * n ^ 2) * guilleraNPoch n q * guilleraKPoch n (n : ℂ) q =
      guilleraSecondPcore n q *
        ((1 + (q ^ n) ^ 2) ^ 3 * (1 + q * (q ^ n) ^ 2) ^ 3 * (1 - q ^ 2 * (q ^ n) ^ 4) ^ 2 /
          (8 * (1 + q) ^ 3 * (1 - q ^ 2) ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hs_22n := guilleraSecond_shift_22n hq1 n
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ n := ⟨_, rfl⟩; rw [← hX] at hs_22n ⊢
  have hX2_pow : (q ^ 2) ^ n = X ^ 2 := by rw [hX, ← pow_mul, ← pow_mul, mul_comm]
  have hX4_pow : (q ^ 4) ^ n = X ^ 4 := by rw [hX, ← pow_mul, ← pow_mul, mul_comm]
  have h1pq : 1 + q ≠ 0 := by simpa using one_add_pow_ne_zero_disk hq1 1
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero_disk hq1 (by norm_num : 0 < 2)
  have h1pX2 : 1 + X ^ 2 ≠ 0 := by
    rw [← hX2_pow, ← pow_mul]; exact one_add_pow_ne_zero_disk hq1 (2 * n)
  have h1pqX2 : 1 + q * X ^ 2 ≠ 0 := by
    rw [← hX2_pow, ← pow_mul, ← pow_succ']; exact one_add_pow_ne_zero_disk hq1 (2 * n + 1)
  have h1q2X2 : 1 - q ^ 2 * X ^ 2 ≠ 0 := by
    rw [← hX2_pow, ← pow_mul, ← pow_add]; exact one_sub_pow_ne_zero_disk hq1 (by omega)
  have h1q2X4 : 1 - q ^ 2 * X ^ 4 ≠ 0 := by
    rw [← hX4_pow, ← pow_mul, ← pow_add]; exact one_sub_pow_ne_zero_disk hq1 (by omega)
  have hp_m2 := qPochhammer_ne_zero_disk (a := -q ^ 2) (by rwa [norm_neg]) hq2 n
  have hp_q2 := qPochhammer_ne_zero_disk hq2 hq2 n
  have hp_m3 := qPochhammer_ne_zero_disk (a := -q ^ 3) (by rwa [norm_neg]) hq2 n
  have hp_q4 := qPochhammer_ne_zero_disk hq4 hq2 n
  have hp_34 : TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n ≠ 0 := by
    rw [show (3 - 4 * (n : ℤ)) = 2 * (1 - 2 * (n : ℤ)) + 1 by ring]
    exact qPochhammer_odd_sq_ne_zero hq0 hq1 (1 - 2 * (n : ℤ)) n
  have hp_42n := qPochhammer_ne_zero_disk (a := q ^ (4 + 2 * n))
    (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by omega)) hq2 n
  have hs_neg1 : TauCeti.qPochhammer (-1) (q ^ 2) n =
      2 * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n / (1 + X ^ 2) := by
    refine eq_div_of_mul_eq h1pX2 ?_
    have h := (qPochhammer_mul_shift (-1 : ℂ) (q ^ 2) n).symm
    rwa [show (1 : ℂ) - -1 = 2 by norm_num, show (-1 : ℂ) * q ^ 2 = -q ^ 2 by ring,
      show 1 - (-1 : ℂ) * (q ^ 2) ^ n = 1 + X ^ 2 by rw [hX2_pow]; ring] at h
  have hs_negq : TauCeti.qPochhammer (-q) (q ^ 2) n =
      (1 + q) * TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n / (1 + q * X ^ 2) := by
    refine eq_div_of_mul_eq h1pqX2 ?_
    have h := (qPochhammer_mul_shift (-q) (q ^ 2) n).symm
    rwa [show 1 - -q = 1 + q by ring, show (-q) * q ^ 2 = -q ^ 3 by ring,
      show 1 - (-q) * (q ^ 2) ^ n = 1 + q * X ^ 2 by rw [hX2_pow]; ring] at h
  have hs_q2_sq : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 5 =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
        ((1 - q ^ 2) * TauCeti.qPochhammer (q ^ 4) (q ^ 2) n / (1 - q ^ 2 * X ^ 2)) ^ 2 := by
    have h1 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n =
        (1 - q ^ 2) * TauCeti.qPochhammer (q ^ 4) (q ^ 2) n / (1 - q ^ 2 * X ^ 2) := by
      refine eq_div_of_mul_eq h1q2X2 ?_
      have h := (qPochhammer_mul_shift (q ^ 2) (q ^ 2) n).symm
      rwa [show q ^ 2 * q ^ 2 = q ^ 4 by ring, hX2_pow] at h
    rw [show TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 5 =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 2 by
      ring, ← h1]
  rw [guilleraNPoch_def, guilleraKPoch_natCast hq0 hq1 n n, hs_neg1, hs_negq, hs_q2_sq,
    hs_22n, guilleraSecondPcore]
  generalize TauCeti.qPochhammer q (q ^ 2) n = p1, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n = p2,
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) n = p3, TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n = p4,
    TauCeti.qPochhammer (q ^ 4) (q ^ 2) n = p5,
    TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n = p6,
    TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n = p7,
    TauCeti.qPochhammer q⁻¹ (q ^ 4) n = p8, TauCeti.qPochhammer q (q ^ 4) n = p9,
    q ^ (2 * n ^ 2) = Q, 1 + X ^ 2 = a, 1 + q * X ^ 2 = b,
    1 - q ^ 2 * X ^ 2 = c, 1 - q ^ 2 * X ^ 4 = d, 1 + q = e, 1 - q ^ 2 = f
    at hp_m2 hp_q2 hp_m3 hp_q4 hp_34 hp_42n h1pX2 h1pqX2 h1q2X2 h1q2X4 h1pq h1q2 ⊢
  field_simp [h1pX2, h1pqX2, h1q2X2, h1q2X4, h1pq, h1q2,
    hp_m2, hp_q2, hp_m3, hp_q4, hp_34, hp_42n]
  ring

private lemma guilleraSecond_G_diag {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) :
    guilleraG n (n : ℂ) q =
      guilleraSecondPcore n q *
        ((q ^ n) ^ 2 * (1 - q ^ 2 * (q ^ n) ^ 4) ^ 2 * (q - (q ^ n) ^ 2) *
          guilleraTauDiag q (q ^ n) / (q ^ 2 * (1 - q) ^ 5)) := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hNK := guilleraSecond_NK_prod hq0 hq1 n
  have htau_n := guilleraTau_diag_eq q n
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ n := ⟨_, rfl⟩
  obtain ⟨Pcore, hPcore⟩ : ∃ Pcore : ℂ, Pcore = guilleraSecondPcore n q := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, τ = guilleraTauDiag q X := ⟨_, rfl⟩
  rw [← hX, ← hPcore] at hNK ⊢
  rw [← hX] at htau_n; rw [← hτ] at htau_n ⊢
  have hX_ne : X ≠ 0 := hX ▸ pow_ne_zero n hq_ne
  have hX2_pow : (q ^ 2) ^ n = X ^ 2 := by rw [hX, ← pow_mul, ← pow_mul, mul_comm]
  have hX4_pow : (q ^ 4) ^ n = X ^ 4 := by rw [hX, ← pow_mul, ← pow_mul, mul_comm]
  have h1q : 1 - q ≠ 0 := by simpa using one_sub_pow_ne_zero_disk hq1 (by norm_num : 0 < 1)
  have h1pq : 1 + q ≠ 0 := by simpa using one_add_pow_ne_zero_disk hq1 1
  have h1pX2 : 1 + X ^ 2 ≠ 0 := by
    rw [← hX2_pow, ← pow_mul]; exact one_add_pow_ne_zero_disk hq1 (2 * n)
  have h1pqX2 : 1 + q * X ^ 2 ≠ 0 := by
    rw [← hX2_pow, ← pow_mul, ← pow_succ']; exact one_add_pow_ne_zero_disk hq1 (2 * n + 1)
  have hp1 : q ^ (2 * (n : ℂ) + ((2 * n ^ 2 : ℕ) : ℂ)) = X ^ 2 * q ^ (2 * n ^ 2) := by
    rw [show 2 * (n : ℂ) + ((2 * n ^ 2 : ℕ) : ℂ) = ((2 * n + 2 * n ^ 2 : ℕ) : ℂ) by
        push_cast; ring,
      Complex.cpow_natCast, pow_add, pow_mul, hX2_pow]
  have hp2 : q ^ (1 - 2 * (n : ℂ)) * (q ^ (2 * (n : ℂ) + 2) - q ^ (4 * n + 1)) =
      q ^ 2 * (q - X ^ 2) := by
    have ha : q ^ (1 - 2 * (n : ℂ)) = q * (X ^ 2)⁻¹ := by
      rw [show (1 : ℂ) - 2 * (n : ℂ) = ((1 - 2 * (n : ℤ) : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast, sub_eq_add_neg, zpow_add₀ hq_ne, zpow_one, zpow_neg,
        ← hX2_pow, ← pow_mul, ← zpow_natCast q (2 * n), Nat.cast_mul]; rfl
    have hb : q ^ (2 * (n : ℂ) + 2) = q ^ 2 * X ^ 2 := by
      rw [show 2 * (n : ℂ) + 2 = ((2 + 2 * n : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_natCast, pow_add, pow_mul, hX2_pow]
    have hc : q ^ (4 * n + 1) = q * X ^ 4 := by rw [pow_succ', pow_mul, hX4_pow]
    rw [ha, hb, hc]; field_simp [hX_ne]
  have hp3 : q ^ (2 * n) = X ^ 2 := by rw [pow_mul, hX2_pow]
  have hp4 : q ^ (2 * n + 1) = q * X ^ 2 := by rw [pow_succ', hp3]
  have h1q2_fac : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
  rw [guilleraG_def, htau_n, hp1, hp2, hp3, hp4]
  have hrew : 8 * (X ^ 2 * q ^ (2 * n ^ 2)) * (q + 1) ^ 5 /
        ((1 - q) ^ 3 * q * (1 + X ^ 2) ^ 3) *
      guilleraNPoch n q * guilleraKPoch n (n : ℂ) q *
      (q ^ 2 * (q - X ^ 2) / (q ^ 3 * (1 + q * X ^ 2) ^ 3) * τ) =
      (q ^ (2 * n ^ 2) * guilleraNPoch n q * guilleraKPoch n (n : ℂ) q) *
      (8 * X ^ 2 * (1 + q) ^ 5 * q ^ 2 * (q - X ^ 2) * τ /
        ((1 - q) ^ 3 * q * (1 + X ^ 2) ^ 3 * q ^ 3 * (1 + q * X ^ 2) ^ 3)) := by
    rw [add_comm q 1]; simp only [div_mul_eq_mul_div, ← mul_div_assoc, div_div]; congr 1 <;> ring
  rw [hrew, hNK, h1q2_fac]
  have hD1 : (1 + X ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 h1pX2
  have hD2 : (1 + q * X ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 h1pqX2
  generalize (1 + X ^ 2) ^ 3 = D1, (1 + q * X ^ 2) ^ 3 = D2,
    (1 - q ^ 2 * X ^ 4) ^ 2 = N1, q - X ^ 2 = G, 1 - q = u, 1 + q = v
    at hD1 hD2 h1q h1pq ⊢
  simp only [div_mul_eq_mul_div, ← mul_div_assoc, div_div]
  rw [div_eq_div_iff (by simp [hq_ne, h1q, h1pq, hD1, hD2, (by norm_num : (8 : ℂ) ≠ 0)])
    (by simp [hq_ne, h1q])]
  ring

private lemma guilleraSecond_F_subdiag {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) :
    guilleraF (n + 1) (n : ℂ) q =
      guilleraSecondPcore n q *
        ((q ^ n) ^ 10 * (1 - q * (q ^ n) ^ 2) ^ 4 * (q - (q ^ n) ^ 2) / (1 - q) ^ 5) := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hq1
  have hs_22n := guilleraSecond_shift_22n hq1 n
  have hNK := guilleraSecond_NK_prod hq0 hq1 n
  have hqX4_ne := q_sub_pow_four_ne_zero hq0 hq1 n
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ n := ⟨_, rfl⟩
  obtain ⟨Pcore, hPcore⟩ : ∃ Pcore : ℂ, Pcore = guilleraSecondPcore n q := ⟨_, rfl⟩
  rw [← hX] at hs_22n hqX4_ne; rw [← hX, ← hPcore] at hNK ⊢
  have hX_ne : X ≠ 0 := hX ▸ pow_ne_zero n hq_ne
  have hX2_pow : (q ^ 2) ^ n = X ^ 2 := by rw [hX, ← pow_mul, ← pow_mul, mul_comm]
  have hX4_pow : (q ^ 4) ^ n = X ^ 4 := by rw [hX, ← pow_mul, ← pow_mul, mul_comm]
  have hX4_int : X ^ 4 = q ^ (4 * (n : ℤ)) := by
    rw [← hX4_pow, ← pow_mul, ← zpow_natCast q (4 * n), Nat.cast_mul]; rfl
  have h1q : 1 - q ≠ 0 := by simpa using one_sub_pow_ne_zero_disk hq1 (by norm_num : 0 < 1)
  have h1pq : 1 + q ≠ 0 := by simpa using one_add_pow_ne_zero_disk hq1 1
  have h1pX2 : 1 + X ^ 2 ≠ 0 := by
    rw [← hX2_pow, ← pow_mul]; exact one_add_pow_ne_zero_disk hq1 (2 * n)
  have h1pqX2 : 1 + q * X ^ 2 ≠ 0 := by
    rw [← hX2_pow, ← pow_mul, ← pow_succ']; exact one_add_pow_ne_zero_disk hq1 (2 * n + 1)
  have h1q2X2 : 1 - q ^ 2 * X ^ 2 ≠ 0 := by
    rw [← hX2_pow, ← pow_mul, ← pow_add]; exact one_sub_pow_ne_zero_disk hq1 (by omega)
  have h1q2X4 : 1 - q ^ 2 * X ^ 4 ≠ 0 := by
    rw [← hX4_pow, ← pow_mul, ← pow_add]; exact one_sub_pow_ne_zero_disk hq1 (by omega)
  have h1qX4 : 1 - q * X ^ 4 ≠ 0 := by
    rw [← hX4_pow, ← pow_mul, ← pow_succ']; exact one_sub_pow_ne_zero_disk hq1 (by omega)
  have hp_34 : TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n ≠ 0 := by
    rw [show (3 - 4 * (n : ℤ)) = 2 * (1 - 2 * (n : ℤ)) + 1 by ring]
    exact qPochhammer_odd_sq_ne_zero hq0 hq1 (1 - 2 * (n : ℤ)) n
  have hp_42n := qPochhammer_ne_zero_disk (a := q ^ (4 + 2 * n))
    (by rw [norm_pow]; exact pow_lt_one₀ hq0.le hq1 (by omega)) hq2 n
  have hNP_step : guilleraNPoch (n + 1) q =
      guilleraNPoch n q *
        ((1 - q * X ^ 2) ^ 3 * (1 - q⁻¹ * X ^ 4) * (1 - q * X ^ 4) /
          ((1 + X ^ 2) ^ 3 * (1 + q * X ^ 2) ^ 3 * (1 - q ^ 2 * X ^ 2) ^ 5)) := by
    rw [guilleraNPoch_def (n + 1) q, guilleraNPoch_def n q,
      TauCeti.qPochhammer_succ q (q ^ 2) n, TauCeti.qPochhammer_succ (-1) (q ^ 2) n,
      TauCeti.qPochhammer_succ (-q) (q ^ 2) n, TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) n,
      TauCeti.qPochhammer_succ q⁻¹ (q ^ 4) n, TauCeti.qPochhammer_succ q (q ^ 4) n,
      hX2_pow, hX4_pow, show 1 - (-1 : ℂ) * X ^ 2 = 1 + X ^ 2 by ring,
      show 1 - (-q) * X ^ 2 = 1 + q * X ^ 2 by ring]
    generalize TauCeti.qPochhammer q (q ^ 2) n = p1, TauCeti.qPochhammer (-1) (q ^ 2) n = p2,
      TauCeti.qPochhammer (-q) (q ^ 2) n = p3, TauCeti.qPochhammer (q ^ 2) (q ^ 2) n = p4,
      TauCeti.qPochhammer q⁻¹ (q ^ 4) n = p5, TauCeti.qPochhammer q (q ^ 4) n = p6,
      1 - q * X ^ 2 = a, 1 + X ^ 2 = b, 1 + q * X ^ 2 = c, 1 - q ^ 2 * X ^ 2 = d,
      1 - q⁻¹ * X ^ 4 = e, 1 - q * X ^ 4 = f
    rw [mul_pow, mul_pow, mul_pow, mul_pow, div_mul_eq_mul_div, mul_div_mul_comm,
      div_mul_div_comm]; ring
  have h34_step :
      TauCeti.qPochhammer (q ^ (3 - 4 * ((n + 1 : ℕ) : ℤ))) (q ^ 2) n *
          ((1 - q⁻¹ * (X ^ 2)⁻¹) * (1 - q * (X ^ 2)⁻¹)) =
        ((1 - q⁻¹ * (X ^ 4)⁻¹) * (1 - q * (X ^ 4)⁻¹)) *
          TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n := by
    have ha1 : q ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) * q ^ 2 = q ^ (1 - 4 * (n : ℤ)) := by
      rw [← zpow_natCast q 2, ← zpow_add₀ hq_ne]; exact congrArg _ (by push_cast; ring)
    have ha2 : q ^ (1 - 4 * (n : ℤ)) * q ^ 2 = q ^ (3 - 4 * (n : ℤ)) := by
      rw [← zpow_natCast q 2, ← zpow_add₀ hq_ne]; congr 1; ring
    have hb1 := qPochhammer_mul_shift (q ^ (3 - 4 * ((n + 1 : ℕ) : ℤ))) (q ^ 2) n
    have hb2 := qPochhammer_mul_shift (q ^ (1 - 4 * (n : ℤ))) (q ^ 2) n
    rw [ha1] at hb1; rw [ha2] at hb2
    have hc1 : q ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) = q⁻¹ * (X ^ 4)⁻¹ := by
      rw [hX4_int, ← zpow_neg, ← zpow_neg_one, ← zpow_add₀ hq_ne]
      exact congrArg _ (by push_cast; ring)
    have hc2 : q ^ (1 - 4 * (n : ℤ)) = q * (X ^ 4)⁻¹ := by
      rw [sub_eq_add_neg 1 (4 * (n : ℤ)), zpow_one_add₀ hq_ne, zpow_neg, ← hX4_int]
    have hd1 : q⁻¹ * (X ^ 4)⁻¹ * X ^ 2 = q⁻¹ * (X ^ 2)⁻¹ := by field_simp [hX_ne]
    have hd2 : q * (X ^ 4)⁻¹ * X ^ 2 = q * (X ^ 2)⁻¹ := by field_simp [hX_ne]
    rw [hc1, hX2_pow, hd1] at hb1; rw [hc2, hX2_pow, hd2] at hb2; rw [hc1]
    calc TauCeti.qPochhammer (q⁻¹ * (X ^ 4)⁻¹) (q ^ 2) n *
            ((1 - q⁻¹ * (X ^ 2)⁻¹) * (1 - q * (X ^ 2)⁻¹))
        = (TauCeti.qPochhammer (q⁻¹ * (X ^ 4)⁻¹) (q ^ 2) n * (1 - q⁻¹ * (X ^ 2)⁻¹)) *
            (1 - q * (X ^ 2)⁻¹) := by ring
      _ = (1 - q⁻¹ * (X ^ 4)⁻¹) *
            (TauCeti.qPochhammer (q ^ (1 - 4 * (n : ℤ))) (q ^ 2) n * (1 - q * (X ^ 2)⁻¹)) := by
            rw [← hb1]; ring
      _ = ((1 - q⁻¹ * (X ^ 4)⁻¹) * (1 - q * (X ^ 4)⁻¹)) *
            TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n := by rw [hc2, ← hb2]; ring
  have hu1_ne : 1 - q⁻¹ * (X ^ 4)⁻¹ ≠ 0 := fun h ↦ h1qX4 <| by
    have heq : q⁻¹ * (X ^ 4)⁻¹ = 1 := (sub_eq_zero.mp h).symm
    calc 1 - q * X ^ 4 = 1 - q * X ^ 4 * (q⁻¹ * (X ^ 4)⁻¹) := by rw [heq, mul_one]
      _ = 0 := by field_simp [hq_ne, hX_ne]; ring
  have hu2_ne : 1 - q * (X ^ 4)⁻¹ ≠ 0 := fun h ↦ hqX4_ne <| by
    have heq : q * (X ^ 4)⁻¹ = 1 := (sub_eq_zero.mp h).symm
    calc q - X ^ 4 = (q * (X ^ 4)⁻¹ - 1) * X ^ 4 := by field_simp [hX_ne]
      _ = 0 := by rw [heq, sub_self, zero_mul]
  have hv_ne : (1 - q⁻¹ * (X ^ 2)⁻¹) * (1 - q * (X ^ 2)⁻¹) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h34_step
    exact mul_ne_zero (mul_ne_zero hu1_ne hu2_ne) hp_34 h34_step.symm
  have hKP_step : guilleraKPoch (n + 1) (n : ℂ) q =
      guilleraKPoch n (n : ℂ) q * ((1 - q ^ 2 * X ^ 2) ^ 2 / (1 - q ^ 2 * X ^ 4) ^ 2) *
        ((1 - q⁻¹ * (X ^ 2)⁻¹) * (1 - q * (X ^ 2)⁻¹) /
          ((1 - q⁻¹ * (X ^ 4)⁻¹) * (1 - q * (X ^ 4)⁻¹))) := by
    rw [guilleraKPoch_natCast hq0 hq1 (n + 1) n, guilleraKPoch_natCast hq0 hq1 n n,
      show 2 + 2 * (n + 1) = 4 + 2 * n by omega, hs_22n, eq_div_of_mul_eq hv_ne h34_step]
    have hu_prod := mul_ne_zero hu1_ne hu2_ne
    generalize TauCeti.qPochhammer q (q ^ 2) n = p1,
      TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n = p6,
      TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n = p7,
      1 - q ^ 2 * X ^ 2 = c, 1 - q ^ 2 * X ^ 4 = d,
      (1 - q⁻¹ * (X ^ 2)⁻¹) * (1 - q * (X ^ 2)⁻¹) = v,
      (1 - q⁻¹ * (X ^ 4)⁻¹) * (1 - q * (X ^ 4)⁻¹) = u
      at hp_34 hp_42n h1q2X2 h1q2X4 hv_ne hu_prod ⊢
    field_simp [h1q2X2, h1q2X4, hu_prod, hv_ne, hp_34, hp_42n]
  have hp_exp : q ^ (2 * (n : ℂ) + ((2 * (n + 1) ^ 2 : ℕ) : ℂ)) =
      q ^ 2 * X ^ 6 * q ^ (2 * n ^ 2) := by
    rw [show 2 * (n : ℂ) + ((2 * (n + 1) ^ 2 : ℕ) : ℂ) =
        ((2 + 6 * n + 2 * n ^ 2 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast, pow_add, pow_add, show 6 * n = n * 6 by ring, pow_mul, ← hX]
  have hp_2n1 : 1 - q ^ (2 * (n + 1)) = 1 - q ^ 2 * X ^ 2 := by
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, pow_mul, hX2_pow]
  have h1q2_fac : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
  have hrat_id :
      (1 - q⁻¹ * X ^ 4) * (1 - q * X ^ 4) * (1 - q⁻¹ * (X ^ 2)⁻¹) * (1 - q * (X ^ 2)⁻¹) /
        ((1 - q⁻¹ * (X ^ 4)⁻¹) * (1 - q * (X ^ 4)⁻¹)) =
      X ^ 4 * (1 - q * X ^ 2) * (q - X ^ 2) / q := by
    rw [div_eq_div_iff (mul_ne_zero hu1_ne hu2_ne) hq_ne]; field_simp [hq_ne, hX_ne]; ring
  rw [guilleraF_def, hp_exp, hp_2n1, hNP_step, hKP_step]
  have hrew : 8 * (q ^ 2 * X ^ 6 * q ^ (2 * n ^ 2)) * (q + 1) ^ 5 * (1 - q ^ 2 * X ^ 2) ^ 3 /
        ((1 - q) ^ 3 * q) *
      (guilleraNPoch n q *
        ((1 - q * X ^ 2) ^ 3 * (1 - q⁻¹ * X ^ 4) * (1 - q * X ^ 4) /
          ((1 + X ^ 2) ^ 3 * (1 + q * X ^ 2) ^ 3 * (1 - q ^ 2 * X ^ 2) ^ 5))) *
      (guilleraKPoch n (n : ℂ) q * ((1 - q ^ 2 * X ^ 2) ^ 2 / (1 - q ^ 2 * X ^ 4) ^ 2) *
        ((1 - q⁻¹ * (X ^ 2)⁻¹) * (1 - q * (X ^ 2)⁻¹) /
          ((1 - q⁻¹ * (X ^ 4)⁻¹) * (1 - q * (X ^ 4)⁻¹)))) =
      (q ^ (2 * n ^ 2) * guilleraNPoch n q * guilleraKPoch n (n : ℂ) q) *
      (8 * q ^ 2 * X ^ 6 * (1 + q) ^ 5 * (1 - q ^ 2 * X ^ 2) ^ 5 * (1 - q * X ^ 2) ^ 3 /
        ((1 - q) ^ 3 * q * (1 + X ^ 2) ^ 3 * (1 + q * X ^ 2) ^ 3 *
          (1 - q ^ 2 * X ^ 2) ^ 5 * (1 - q ^ 2 * X ^ 4) ^ 2)) *
      ((1 - q⁻¹ * X ^ 4) * (1 - q * X ^ 4) * (1 - q⁻¹ * (X ^ 2)⁻¹) * (1 - q * (X ^ 2)⁻¹) /
        ((1 - q⁻¹ * (X ^ 4)⁻¹) * (1 - q * (X ^ 4)⁻¹))) := by
    rw [add_comm q 1]
    generalize q ^ (2 * n ^ 2) = Q, guilleraNPoch n q = NP, guilleraKPoch n (n : ℂ) q = KP,
      1 - q ^ 2 * X ^ 2 = c1, 1 - q * X ^ 2 = c2, (1 + X ^ 2) ^ 3 = D1,
      (1 + q * X ^ 2) ^ 3 = D2, (1 - q ^ 2 * X ^ 4) ^ 2 = D3,
      1 - q⁻¹ * X ^ 4 = a1, 1 - q * X ^ 4 = a2, 1 - q⁻¹ * (X ^ 2)⁻¹ = a3a,
      1 - q * (X ^ 2)⁻¹ = a3b, (1 - q⁻¹ * (X ^ 4)⁻¹) * (1 - q * (X ^ 4)⁻¹) = b1,
      (1 + q) ^ 5 = e1, (1 - q) ^ 3 = e2
    simp only [div_mul_eq_mul_div, ← mul_div_assoc, div_div]; congr 1 <;> ring
  rw [hrew, hNK, hrat_id, h1q2_fac]
  have hD1 : (1 + X ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 h1pX2
  have hD2 : (1 + q * X ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 h1pqX2
  have hD3 : (1 - q ^ 2 * X ^ 4) ^ 2 ≠ 0 := pow_ne_zero 2 h1q2X4
  have hD4 : (1 - q ^ 2 * X ^ 2) ^ 5 ≠ 0 := pow_ne_zero 5 h1q2X2
  generalize (1 + X ^ 2) ^ 3 = D1, (1 + q * X ^ 2) ^ 3 = D2,
    (1 - q ^ 2 * X ^ 4) ^ 2 = D3, (1 - q ^ 2 * X ^ 2) ^ 5 = D4,
    1 - q * X ^ 2 = E, q - X ^ 2 = F, 1 - q = u, 1 + q = v
    at hD1 hD2 hD3 hD4 h1q h1pq ⊢
  simp only [div_mul_eq_mul_div, ← mul_div_assoc, div_div]
  rw [div_eq_div_iff (by simp [hq_ne, h1q, h1pq, hD1, hD2, hD3, hD4, (by norm_num : (8 : ℂ) ≠ 0)])
    (by simp [h1q])]
  ring

private lemma guilleraSecondTerm_eq_H_zero {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (n : ℕ) :
    guilleraSecondTerm n q = -q ^ 4 * (1 - q) ^ 5 * guilleraH n 0 q := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have h1q : 1 - q ≠ 0 := by simpa using one_sub_pow_ne_zero_disk hq1 (by norm_num : 0 < 1)
  have hG_eq := guilleraSecond_G_diag hq0 hq1 n
  have hF_eq := guilleraSecond_F_subdiag hq0 hq1 n
  have hqX4_ne := q_sub_pow_four_ne_zero hq0 hq1 n
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = q ^ n := ⟨_, rfl⟩
  obtain ⟨Pcore, hPcore⟩ : ∃ Pcore : ℂ, Pcore = guilleraSecondPcore n q := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, τ = guilleraTauDiag q X := ⟨_, rfl⟩
  rw [← hX, ← hPcore, ← hτ] at hG_eq; rw [← hX, ← hPcore] at hF_eq; rw [← hX] at hqX4_ne
  have hX4_int : X ^ 4 = q ^ (4 * (n : ℤ)) := by
    rw [hX, ← pow_mul, mul_comm, ← zpow_natCast q (4 * n), Nat.cast_mul]; rfl
  have hden_eq : guilleraSecondDenPoly n q = (q - X ^ 4) / q := by
    rw [guilleraSecondDenPoly_def, sub_eq_add_neg (4 * (n : ℤ)) 1, zpow_add₀ hq_ne,
      ← hX4_int, zpow_neg_one, ← div_eq_mul_inv]
    field_simp [hq_ne]
  have hnum_fac : guilleraSecondNumPoly n q =
      q ^ (2 * n ^ 2) * (q - X ^ 4) *
        (-q ^ 3 * X ^ 10 * (1 - q * X ^ 2) ^ 4 * (q - X ^ 2) -
          q * X ^ 2 * (1 - q ^ 2 * X ^ 4) ^ 2 * (q - X ^ 2) * τ) := by
    rw [guilleraSecondNumPoly_factor, ← hX, ← hτ]
  have hLHS : guilleraSecondTerm n q =
      Pcore * q *
        (-q ^ 3 * X ^ 10 * (1 - q * X ^ 2) ^ 4 * (q - X ^ 2) -
          q * X ^ 2 * (1 - q ^ 2 * X ^ 4) ^ 2 * (q - X ^ 2) * τ) := by
    rw [guilleraSecondTerm_def, hnum_fac, hden_eq, hPcore, guilleraSecondPcore]
    generalize TauCeti.qPochhammer q (q ^ 2) n ^ 6 /
        (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 3 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
          TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 3 * TauCeti.qPochhammer (q ^ 4) (q ^ 2) n ^ 2 *
          TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n ^ 2) = D,
      TauCeti.qPochhammer q⁻¹ (q ^ 4) n * TauCeti.qPochhammer q (q ^ 4) n = N,
      -q ^ 3 * X ^ 10 * (1 - q * X ^ 2) ^ 4 * (q - X ^ 2) -
        q * X ^ 2 * (1 - q ^ 2 * X ^ 4) ^ 2 * (q - X ^ 2) * τ = T
    rw [div_div_eq_mul_div,
      show q ^ (2 * n ^ 2) * (q - X ^ 4) * T * q = q ^ (2 * n ^ 2) * T * q * (q - X ^ 4) by ring,
      mul_div_cancel_right₀ _ hqX4_ne]; ring
  rw [hLHS, guilleraH_def, add_zero, hF_eq, hG_eq]
  have hD : (1 - q) ^ 5 ≠ 0 := pow_ne_zero 5 h1q
  generalize (1 - q * X ^ 2) ^ 4 = A, (1 - q ^ 2 * X ^ 4) ^ 2 = B,
    q - X ^ 2 = C, (1 - q) ^ 5 = D at hD ⊢
  field_simp [hq_ne, hD]; ring

end GuilleraReductions

/-! ### Annulus Bounds, Holomorphy, and Main Theorems on `{q : ℂ | ‖q‖ < 1}` -/

section GuilleraMainTheorems

private lemma norm_guilleraFirstPoly_le {q : ℂ} (hq1 : ‖q‖ < 1) (n : ℕ) :
    ‖guilleraFirstPoly n q‖ ≤ 34 := by
  have hp (m : ℕ) : ‖q ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le
  have h2 : ∀ m : ℕ, ‖(2 : ℂ) * q ^ m‖ ≤ 2 := fun m ↦ by
    rw [norm_mul, Complex.norm_ofNat]; exact mul_le_of_le_one_right (by norm_num) (hp m)
  have h3 : ∀ m : ℕ, ‖(3 : ℂ) * q ^ m‖ ≤ 3 := fun m ↦ by
    rw [norm_mul, Complex.norm_ofNat]; exact mul_le_of_le_one_right (by norm_num) (hp m)
  have hadd : ∀ {x y : ℂ} {a b : ℝ}, ‖x‖ ≤ a → ‖y‖ ≤ b → ‖x + y‖ ≤ a + b :=
    fun hx hy ↦ (norm_add_le _ _).trans (add_le_add hx hy)
  have hsub : ∀ {x y : ℂ} {a b : ℝ}, ‖x‖ ≤ a → ‖y‖ ≤ b → ‖x - y‖ ≤ a + b :=
    fun hx hy ↦ (norm_sub_le _ _).trans (add_le_add hx hy)
  rw [guilleraFirstPoly_def]
  have b1 := hsub (hadd (hsub (h3 (2 * n + 1)) (h3 (4 * n + 1))) (h3 (4 * n + 2)))
    (h2 (6 * n + 1))
  have b2 := hsub (hsub (hadd (hadd (hsub b1 (h3 (6 * n + 2))) (hp (6 * n + 3)))
    (hp (8 * n + 1))) (h3 (8 * n + 2))) (h2 (8 * n + 3))
  have b3 := hadd (hadd (hadd (hsub (hadd b2 (h3 (10 * n + 2))) (h3 (10 * n + 3)))
    (h3 (12 * n + 3))) (hp (14 * n + 4))) (show ‖(1 : ℂ)‖ ≤ 1 by simp)
  linarith

private lemma norm_guilleraTauDiag_le {q X : ℂ} (hq : ‖q‖ ≤ 1) (hX : ‖X‖ ≤ 1) :
    ‖guilleraTauDiag q X‖ ≤ 34 := by
  have hmon : ∀ a b : ℕ, ‖q ^ a * X ^ b‖ ≤ 1 := fun a b ↦ by
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg X) hX)).trans
      (pow_le_one₀ (norm_nonneg q) hq)
  have hmon1 : ∀ b : ℕ, ‖q * X ^ b‖ ≤ 1 := fun b ↦ by rw [← pow_one q]; exact hmon 1 b
  have h2 : ∀ a b : ℕ, ‖(2 : ℂ) * q ^ a * X ^ b‖ ≤ 2 := fun a b ↦ by
    rw [mul_assoc, norm_mul, Complex.norm_ofNat]
    exact mul_le_of_le_one_right (by norm_num) (hmon a b)
  have h2_1 : ∀ b : ℕ, ‖(2 : ℂ) * q * X ^ b‖ ≤ 2 := fun b ↦ by rw [← pow_one q]; exact h2 1 b
  have h3 : ∀ a b : ℕ, ‖(3 : ℂ) * q ^ a * X ^ b‖ ≤ 3 := fun a b ↦ by
    rw [mul_assoc, norm_mul, Complex.norm_ofNat]
    exact mul_le_of_le_one_right (by norm_num) (hmon a b)
  have h3_1 : ∀ b : ℕ, ‖(3 : ℂ) * q * X ^ b‖ ≤ 3 := fun b ↦ by rw [← pow_one q]; exact h3 1 b
  have hadd : ∀ {x y : ℂ} {a b : ℝ}, ‖x‖ ≤ a → ‖y‖ ≤ b → ‖x + y‖ ≤ a + b :=
    fun hx hy ↦ (norm_add_le _ _).trans (add_le_add hx hy)
  have hsub : ∀ {x y : ℂ} {a b : ℝ}, ‖x‖ ≤ a → ‖y‖ ≤ b → ‖x - y‖ ≤ a + b :=
    fun hx hy ↦ (norm_sub_le _ _).trans (add_le_add hx hy)
  rw [guilleraTauDiag]
  have h0 : ‖(-3 : ℂ) * q * X ^ 6‖ ≤ 3 := by rw [neg_mul, neg_mul, norm_neg]; exact h3_1 6
  have b1 := hadd (hsub (hadd (hsub h0 (h3 2 8)) (hmon1 10)) (h2 3 10)) (h3 2 12)
  have b2 := hadd (hadd (hadd (hadd b1 (h3 3 14)) (hmon 4 16)) (h3_1 2)) (h3 2 4)
  have b3 := hadd (hsub (hsub (hadd (hsub b2 (h2_1 6)) (hmon 3 6)) (h3 2 8)) (h3 3 10))
    (show ‖(1 : ℂ)‖ ≤ 1 by simp)
  linarith

private lemma norm_guilleraSecondNumPoly_le {q : ℂ} {R : ℝ} (hqR : ‖q‖ ≤ R) (hR1 : R < 1)
    (n : ℕ) : ‖guilleraSecondNumPoly n q‖ ≤ 608 * R ^ (2 * n ^ 2) := by
  have hq1 : ‖q‖ ≤ 1 := hqR.trans hR1.le
  let X : ℂ := q ^ n
  have hX1 : ‖X‖ ≤ 1 := by dsimp only [X]; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1
  have hX_pow (m : ℕ) : ‖X ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg X) hX1
  have hq_pow (m : ℕ) : ‖q ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1
  have hqX4 : ‖q - X ^ 4‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hX_pow 4])
  have hqX2 : ‖q - X ^ 2‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hX_pow 2])
  have h1qX2 : ‖1 - q * X ^ 2‖ ≤ 2 := (norm_sub_le _ _).trans <| by
    rw [norm_one, norm_mul]
    linarith [mul_le_mul hq1 (hX_pow 2) (norm_nonneg _) zero_le_one]
  have h1q2X4 : ‖1 - q ^ 2 * X ^ 4‖ ≤ 2 := (norm_sub_le _ _).trans <| by
    rw [norm_one, norm_mul]
    linarith [mul_le_mul (hq_pow 2) (hX_pow 4) (norm_nonneg _) zero_le_one]
  have ht1 : ‖-q ^ 3 * X ^ 10 * (1 - q * X ^ 2) ^ 4 * (q - X ^ 2)‖ ≤ 32 := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow (1 - q * X ^ 2) 4]
    have ha : ‖q ^ 3‖ * ‖X ^ 10‖ ≤ 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) (hX_pow 10)).trans (hq_pow 3)
    have hb : ‖1 - q * X ^ 2‖ ^ 4 ≤ 16 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1qX2 4).trans_eq (by norm_num)
    calc ‖q ^ 3‖ * ‖X ^ 10‖ * ‖1 - q * X ^ 2‖ ^ 4 * ‖q - X ^ 2‖
        ≤ 1 * 16 * 2 :=
          mul_le_mul (mul_le_mul ha hb (by positivity) zero_le_one) hqX2 (norm_nonneg _)
            (by norm_num)
      _ = 32 := by norm_num
  have ht2 :
      ‖q * X ^ 2 * (1 - q ^ 2 * X ^ 4) ^ 2 * (q - X ^ 2) * guilleraTauDiag q X‖ ≤ 272 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow (1 - q ^ 2 * X ^ 4) 2]
    have ha : ‖q‖ * ‖X ^ 2‖ ≤ 1 := (mul_le_of_le_one_right (norm_nonneg _) (hX_pow 2)).trans hq1
    have hb : ‖1 - q ^ 2 * X ^ 4‖ ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1q2X4 2).trans_eq (by norm_num)
    have htau := norm_guilleraTauDiag_le hq1 hX1
    calc ‖q‖ * ‖X ^ 2‖ * ‖1 - q ^ 2 * X ^ 4‖ ^ 2 * ‖q - X ^ 2‖ * ‖guilleraTauDiag q X‖
        ≤ 1 * 4 * 2 * 34 :=
          mul_le_mul
            (mul_le_mul (mul_le_mul ha hb (by positivity) zero_le_one) hqX2 (norm_nonneg _)
              (by norm_num))
            htau (norm_nonneg _) (by norm_num)
      _ = 272 := by norm_num
  rw [guilleraSecondNumPoly_factor, norm_mul, norm_mul, norm_pow q (2 * n ^ 2)]
  have hpow : ‖q‖ ^ (2 * n ^ 2) ≤ R ^ (2 * n ^ 2) :=
    pow_le_pow_left₀ (norm_nonneg q) hqR (2 * n ^ 2)
  have hsum : ‖-q ^ 3 * X ^ 10 * (1 - q * X ^ 2) ^ 4 * (q - X ^ 2) -
      q * X ^ 2 * (1 - q ^ 2 * X ^ 4) ^ 2 * (q - X ^ 2) * guilleraTauDiag q X‖ ≤ 304 :=
    (norm_sub_le _ _).trans (by linarith)
  have hR_nonneg : 0 ≤ R := (norm_nonneg q).trans hqR
  calc ‖q‖ ^ (2 * n ^ 2) * ‖q - X ^ 4‖ *
        ‖-q ^ 3 * X ^ 10 * (1 - q * X ^ 2) ^ 4 * (q - X ^ 2) -
          q * X ^ 2 * (1 - q ^ 2 * X ^ 4) ^ 2 * (q - X ^ 2) * guilleraTauDiag q X‖
      ≤ R ^ (2 * n ^ 2) * 2 * 304 :=
        mul_le_mul (mul_le_mul hpow hqX4 (norm_nonneg _) (by positivity)) hsum
          (norm_nonneg _) (by positivity)
    _ = 608 * R ^ (2 * n ^ 2) := by ring

private lemma norm_guilleraFirstTerm_annulus_le {r R : ℝ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hR1 : R < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {q : ℂ}, r ≤ ‖q‖ → ‖q‖ ≤ R →
        ‖guilleraFirstTerm n q‖ ≤ C * B ^ n * R ^ (2 * n ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
  have hR2 : R ^ 2 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  have hR3 : R ^ 3 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  have hR4 : R ^ 4 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  let E1 : ℝ := Real.exp (R / (1 - R ^ 2))
  let E2 : ℝ := Real.exp (R / (1 - R ^ 4))
  let E3 : ℝ := Real.exp (R ^ 3 / (1 - R ^ 4))
  let δ₁ : ℝ := TauCeti.qPochhammerInf (R ^ 2) (R ^ 2)
  let δ₂ : ℝ := TauCeti.qPochhammerInf (R ^ 3) (R ^ 2)
  have hδ₁_pos : 0 < δ₁ := guillera_qPochhammerInf_real_pos (by positivity) (by positivity) hR2 hR2
  have hδ₂_pos : 0 < δ₂ := guillera_qPochhammerInf_real_pos (by positivity) (by positivity) hR3 hR2
  let C : ℝ := (E1 ^ 3 / (δ₁ ^ 3 * δ₁ ^ 5 * δ₂ ^ 3)) * (E2 * E3) * 34
  refine ⟨C, 1, by positivity, le_rfl, fun n q hqr hqR ↦ ?_⟩
  have hq0 : 0 < ‖q‖ := lt_of_lt_of_le hr0 hqr
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hqR hR1
  have hq2_le : ‖q ^ 2‖ ≤ R ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 2
  have hq3_le : ‖q ^ 3‖ ≤ R ^ 3 := by rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 3
  have hq4_le : ‖q ^ 4‖ ≤ R ^ 4 := by rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 4
  have hq2_lt : ‖q ^ 2‖ < 1 := lt_of_le_of_lt hq2_le hR2
  have hq4_lt : ‖q ^ 4‖ < 1 := lt_of_le_of_lt hq4_le hR4
  have hn1 : ‖TauCeti.qPochhammer q (q ^ 2) n‖ ≤ E1 :=
    (QCalculus.norm_qPochhammer_le_exp q hq2_lt n).trans (Real.exp_le_exp.mpr
      (div_le_div₀ (by positivity) hqR (sub_pos.mpr hR2) (by linarith)))
  have hn2 : ‖TauCeti.qPochhammer q (q ^ 4) n‖ ≤ E2 :=
    (QCalculus.norm_qPochhammer_le_exp q hq4_lt n).trans (Real.exp_le_exp.mpr
      (div_le_div₀ (by positivity) hqR (sub_pos.mpr hR4) (by linarith)))
  have hn3 : ‖TauCeti.qPochhammer (q ^ 3) (q ^ 4) n‖ ≤ E3 :=
    (QCalculus.norm_qPochhammer_le_exp (q ^ 3) hq4_lt n).trans (Real.exp_le_exp.mpr
      (div_le_div₀ (by positivity) hq3_le (sub_pos.mpr hR4) (by linarith)))
  have hd1 : δ₁ ≤ ‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ :=
    guillera_norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR2 hR2
      (by rwa [norm_neg]) hq2_le n
  have hd2 : δ₁ ≤ ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ :=
    guillera_norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR2 hR2
      hq2_le hq2_le n
  have hd3 : δ₂ ≤ ‖TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n‖ :=
    guillera_norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR3 hR2
      (by rwa [norm_neg]) hq2_le n
  rw [guilleraFirstTerm_def, norm_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, norm_pow]
  calc
    ‖q‖ ^ (2 * n ^ 2) *
        (‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 3 /
          (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 5 *
            ‖TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n‖ ^ 3)) *
        (‖TauCeti.qPochhammer q (q ^ 4) n‖ * ‖TauCeti.qPochhammer (q ^ 3) (q ^ 4) n‖) *
        ‖guilleraFirstPoly n q‖
      ≤ R ^ (2 * n ^ 2) * (E1 ^ 3 / (δ₁ ^ 3 * δ₁ ^ 5 * δ₂ ^ 3)) * (E2 * E3) * 34 :=
        mul_le_mul
          (mul_le_mul
            (mul_le_mul (pow_le_pow_left₀ hq0.le hqR _)
              (div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hn1 3) (by positivity)
                (mul_le_mul
                  (mul_le_mul (pow_le_pow_left₀ hδ₁_pos.le hd1 3)
                    (pow_le_pow_left₀ hδ₁_pos.le hd2 5) (by positivity) (by positivity))
                  (pow_le_pow_left₀ hδ₂_pos.le hd3 3) (by positivity) (by positivity)))
              (by positivity) (by positivity))
            (mul_le_mul hn2 hn3 (norm_nonneg _) (by positivity))
            (by positivity) (by positivity))
          (norm_guilleraFirstPoly_le hq1 n) (norm_nonneg _) (by positivity)
    _ = C * 1 ^ n * R ^ (2 * n ^ 2) := by dsimp only [C]; ring

private lemma norm_guilleraSecondTerm_annulus_le {r R : ℝ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hR1 : R < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {q : ℂ}, r ≤ ‖q‖ → ‖q‖ ≤ R →
        ‖guilleraSecondTerm n q‖ ≤ C * B ^ n * R ^ (2 * n ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hR2 : R ^ 2 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  have hR3 : R ^ 3 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  have hR4 : R ^ 4 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  let E1 : ℝ := Real.exp (R / (1 - R ^ 2))
  let E2 : ℝ := Real.exp (r⁻¹ / (1 - R ^ 4))
  let E3 : ℝ := Real.exp (R / (1 - R ^ 4))
  let δ₁ : ℝ := TauCeti.qPochhammerInf (R ^ 2) (R ^ 2)
  let δ₂ : ℝ := TauCeti.qPochhammerInf (R ^ 3) (R ^ 2)
  let δ₃ : ℝ := TauCeti.qPochhammerInf (R ^ 4) (R ^ 2)
  have hδ₁_pos : 0 < δ₁ := guillera_qPochhammerInf_real_pos (by positivity) (by positivity) hR2 hR2
  have hδ₂_pos : 0 < δ₂ := guillera_qPochhammerInf_real_pos (by positivity) (by positivity) hR3 hR2
  have hδ₃_pos : 0 < δ₃ := guillera_qPochhammerInf_real_pos (by positivity) (by positivity) hR4 hR2
  let B : ℝ := max 1 (R / (1 - R))
  let C : ℝ := (E1 ^ 6 / (δ₁ ^ 3 * δ₁ ^ 3 * δ₂ ^ 3 * δ₃ ^ 2 * δ₃ ^ 2)) * (E2 * E3) *
    (608 / (1 - R))
  refine ⟨C, B, by positivity, le_max_left _ _, fun n q hqr hqR ↦ ?_⟩
  have hq0 : 0 < ‖q‖ := lt_of_lt_of_le hr0 hqr
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hqR hR1
  have hq2_le : ‖q ^ 2‖ ≤ R ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 2
  have hq3_le : ‖q ^ 3‖ ≤ R ^ 3 := by rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 3
  have hq4_le : ‖q ^ 4‖ ≤ R ^ 4 := by rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 4
  have hq2_lt : ‖q ^ 2‖ < 1 := lt_of_le_of_lt hq2_le hR2
  have hq4_lt : ‖q ^ 4‖ < 1 := lt_of_le_of_lt hq4_le hR4
  have hn1 : ‖TauCeti.qPochhammer q (q ^ 2) n‖ ≤ E1 :=
    (QCalculus.norm_qPochhammer_le_exp q hq2_lt n).trans (Real.exp_le_exp.mpr
      (div_le_div₀ (by positivity) hqR (sub_pos.mpr hR2) (by linarith)))
  have hn2 : ‖TauCeti.qPochhammer q⁻¹ (q ^ 4) n‖ ≤ E2 := by
    refine (QCalculus.norm_qPochhammer_le_exp q⁻¹ hq4_lt n).trans (Real.exp_le_exp.mpr ?_)
    have hinv : ‖q⁻¹‖ ≤ r⁻¹ := by rw [norm_inv]; exact inv_anti₀ hr0 hqr
    exact div_le_div₀ (by positivity) hinv (sub_pos.mpr hR4) (by linarith)
  have hn3 : ‖TauCeti.qPochhammer q (q ^ 4) n‖ ≤ E3 :=
    (QCalculus.norm_qPochhammer_le_exp q hq4_lt n).trans (Real.exp_le_exp.mpr
      (div_le_div₀ (by positivity) hqR (sub_pos.mpr hR4) (by linarith)))
  have hd1 : δ₁ ≤ ‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ :=
    guillera_norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR2 hR2
      (by rwa [norm_neg]) hq2_le n
  have hd2 : δ₁ ≤ ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ :=
    guillera_norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR2 hR2
      hq2_le hq2_le n
  have hd3 : δ₂ ≤ ‖TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n‖ :=
    guillera_norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR3 hR2
      (by rwa [norm_neg]) hq2_le n
  have hd4 : δ₃ ≤ ‖TauCeti.qPochhammer (q ^ 4) (q ^ 2) n‖ :=
    guillera_norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR4 hR2
      hq4_le hq2_le n
  have hd5 : δ₃ ≤ ‖TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n‖ := by
    refine guillera_norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR4
      hR2 ?_ hq2_le n
    rw [norm_pow]
    exact (pow_le_pow_of_le_one hq0.le hq1.le (by omega : 4 ≤ 4 + 2 * n)).trans
      (pow_le_pow_left₀ hq0.le hqR 4)
  have hd_neg : ((1 - R) / R) ^ n ≤ ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖ := by
    rw [guillera_norm_qPochhammer_eq_prod]
    conv_lhs => rw [← Finset.card_range n, ← Finset.prod_const]
    refine guillera_finset_prod_le_prod_of_nonneg (Finset.range n)
      (fun _ _ ↦ div_nonneg h1R.le hR0.le) fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    let e : ℤ := 3 - 4 * (n : ℤ) + 2 * (j : ℤ)
    have hpos_neg_e : 0 ≤ -e := by dsimp only [e]; omega
    lift -e to ℕ using hpos_neg_e with m hm
    have hm1 : 1 ≤ m := by dsimp only [e] at hm; omega
    have he_eq : e = -(m : ℤ) := by omega
    have he_pow : q ^ (3 - 4 * (n : ℤ)) * (q ^ 2) ^ j = q ^ e := by
      rw [← pow_mul, ← zpow_natCast q (2 * j), ← zpow_add₀ (norm_pos_iff.mp hq0)]; congr 1
    rw [he_pow]
    have hge_Rinv : R⁻¹ ≤ ‖q‖ ^ e := by
      have hqm_le_R : ‖q‖ ^ m ≤ R :=
        (pow_le_pow_left₀ hq0.le hqR m).trans
          ((pow_le_pow_of_le_one hR0.le hR1.le hm1).trans_eq (pow_one R))
      rw [he_eq, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hq0 m) hqm_le_R
    have hrev := norm_sub_norm_le (q ^ e) (1 : ℂ)
    rw [norm_one, norm_zpow, norm_sub_rev] at hrev
    have hinv_eq : R⁻¹ - 1 = (1 - R) / R := by field_simp [hR0.ne']
    linarith
  have hd_neg_inv : 1 / ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖ ≤ B ^ n := by
    have hpos : 0 < ((1 - R) / R) ^ n := pow_pos (div_pos h1R hR0) n
    calc 1 / ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖
        ≤ 1 / ((1 - R) / R) ^ n := one_div_le_one_div_of_le hpos hd_neg
      _ = (R / (1 - R)) ^ n := by rw [one_div, ← inv_pow, inv_div]
      _ ≤ B ^ n := pow_le_pow_left₀ (by positivity) (le_max_right _ _) n
  have hden_poly : 1 - R ≤ ‖guilleraSecondDenPoly n q‖ := by
    rw [guilleraSecondDenPoly_def]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_sub, zpow_neg_one]
      have hrev := norm_sub_norm_le q⁻¹ (1 : ℂ)
      rw [norm_one, norm_inv, norm_sub_rev] at hrev
      have hinv : R⁻¹ ≤ ‖q‖⁻¹ := inv_anti₀ hq0 hqR
      have hge : 1 - R ≤ R⁻¹ - 1 := by
        rw [show R⁻¹ - 1 = (1 - R) / R by field_simp [hR0.ne'], le_div_iff₀ hR0]
        nlinarith
      linarith
    | succ m =>
      have he : 4 * ((m + 1 : ℕ) : ℤ) - 1 = ((4 * m + 3 : ℕ) : ℤ) := by push_cast; ring
      rw [he, zpow_natCast]
      have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (4 * m + 3))
      rw [norm_one, norm_pow] at hrev
      have hle : ‖q‖ ^ (4 * m + 3) ≤ R :=
        (pow_le_pow_of_le_one hq0.le hq1.le (by omega : 1 ≤ 4 * m + 3)).trans
          (by rw [pow_one]; exact hqR)
      linarith
  rw [guilleraSecondTerm_def, norm_mul, norm_mul, norm_div, norm_div, norm_mul, norm_mul,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, norm_pow,
    norm_pow]
  have h1 :
      ‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 6 /
        (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ ^ 3 *
          ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3 *
          ‖TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n‖ ^ 3 *
          ‖TauCeti.qPochhammer (q ^ 4) (q ^ 2) n‖ ^ 2 *
          ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖ *
          ‖TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n‖ ^ 2) ≤
      (E1 ^ 6 / (δ₁ ^ 3 * δ₁ ^ 3 * δ₂ ^ 3 * δ₃ ^ 2 * δ₃ ^ 2)) * B ^ n := by
    have hrew :
        ‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 6 /
          (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (q ^ 4) (q ^ 2) n‖ ^ 2 *
            ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖ *
            ‖TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n‖ ^ 2) =
        (‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 6 /
          (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (q ^ 4) (q ^ 2) n‖ ^ 2 *
            ‖TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n‖ ^ 2)) *
        (1 / ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖) := by ring
    rw [hrew]
    refine mul_le_mul ?_ hd_neg_inv (by positivity) (by positivity)
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hn1 6) (by positivity)
      (mul_le_mul
        (mul_le_mul
          (mul_le_mul
            (mul_le_mul (pow_le_pow_left₀ hδ₁_pos.le hd1 3)
              (pow_le_pow_left₀ hδ₁_pos.le hd2 3) (by positivity) (by positivity))
            (pow_le_pow_left₀ hδ₂_pos.le hd3 3) (by positivity) (by positivity))
          (pow_le_pow_left₀ hδ₃_pos.le hd4 2) (by positivity) (by positivity))
        (pow_le_pow_left₀ hδ₃_pos.le hd5 2) (by positivity) (by positivity))
  have h2 : ‖TauCeti.qPochhammer q⁻¹ (q ^ 4) n‖ * ‖TauCeti.qPochhammer q (q ^ 4) n‖ ≤ E2 * E3 :=
    mul_le_mul hn2 hn3 (norm_nonneg _) (by positivity)
  have h3 : ‖guilleraSecondNumPoly n q‖ / ‖guilleraSecondDenPoly n q‖ ≤
      (608 / (1 - R)) * R ^ (2 * n ^ 2) := by
    calc ‖guilleraSecondNumPoly n q‖ / ‖guilleraSecondDenPoly n q‖
        ≤ (608 * R ^ (2 * n ^ 2)) / (1 - R) :=
          div_le_div₀ (by positivity) (norm_guilleraSecondNumPoly_le hqR hR1 n) h1R hden_poly
      _ = (608 / (1 - R)) * R ^ (2 * n ^ 2) := by ring
  calc
    ‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 6 /
        (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ ^ 3 *
          ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3 *
          ‖TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n‖ ^ 3 *
          ‖TauCeti.qPochhammer (q ^ 4) (q ^ 2) n‖ ^ 2 *
          ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖ *
          ‖TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n‖ ^ 2) *
        (‖TauCeti.qPochhammer q⁻¹ (q ^ 4) n‖ * ‖TauCeti.qPochhammer q (q ^ 4) n‖) *
        (‖guilleraSecondNumPoly n q‖ / ‖guilleraSecondDenPoly n q‖)
      ≤ ((E1 ^ 6 / (δ₁ ^ 3 * δ₁ ^ 3 * δ₂ ^ 3 * δ₃ ^ 2 * δ₃ ^ 2)) * B ^ n) * (E2 * E3) *
          ((608 / (1 - R)) * R ^ (2 * n ^ 2)) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
          (by positivity)
    _ = C * B ^ n * R ^ (2 * n ^ 2) := by dsimp only [C]; ring

private lemma differentiableOn_qPochhammer_of_differentiableOn {U : Set ℂ}
    {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U) (n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ TauCeti.qPochhammer (a q) (b q) n) U := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [TauCeti.qPochhammer_succ]
    exact ih.mul ((differentiableOn_const 1).sub (ha.mul (hb.pow n)))

private lemma differentiableOn_guilleraFirstTerm (n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ guilleraFirstTerm n q) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
  let U : Set ℂ := {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}
  have hid : DifferentiableOn ℂ (fun q : ℂ ↦ q) U := differentiableOn_id
  have h1 := differentiableOn_qPochhammer_of_differentiableOn hid (hid.pow 2) n
  have h2 := differentiableOn_qPochhammer_of_differentiableOn ((hid.pow 2).neg) (hid.pow 2) n
  have h3 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow 2) (hid.pow 2) n
  have h4 := differentiableOn_qPochhammer_of_differentiableOn ((hid.pow 3).neg) (hid.pow 2) n
  have h5 := differentiableOn_qPochhammer_of_differentiableOn hid (hid.pow 4) n
  have h6 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow 3) (hid.pow 4) n
  have hpoly : DifferentiableOn ℂ (fun q : ℂ ↦ guilleraFirstPoly n q) U := by
    have heq : (fun q : ℂ ↦ guilleraFirstPoly n q) = fun q : ℂ ↦
        3 * q ^ (2 * n + 1) - 3 * q ^ (4 * n + 1) + 3 * q ^ (4 * n + 2) - 2 * q ^ (6 * n + 1) -
          3 * q ^ (6 * n + 2) + q ^ (6 * n + 3) + q ^ (8 * n + 1) - 3 * q ^ (8 * n + 2) -
          2 * q ^ (8 * n + 3) + 3 * q ^ (10 * n + 2) - 3 * q ^ (10 * n + 3) +
          3 * q ^ (12 * n + 3) + q ^ (14 * n + 4) + 1 :=
      funext fun q ↦ guilleraFirstPoly_def n q
    rw [heq]
    have hp : ∀ (c : ℂ) (m : ℕ), DifferentiableOn ℂ (fun q : ℂ ↦ c * q ^ m) U :=
      fun c m ↦ (differentiableOn_const c).mul (hid.pow m)
    exact (((((((((((((hp 3 _).sub (hp 3 _)).add (hp 3 _)).sub (hp 2 _)).sub (hp 3 _)).add
      (hid.pow _)).add (hid.pow _)).sub (hp 3 _)).sub (hp 2 _)).add (hp 3 _)).sub
      (hp 3 _)).add (hp 3 _)).add (hid.pow _)).add (differentiableOn_const 1)
  have hden_ne : ∀ q ∈ U,
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 5 *
        TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 3 ≠ 0 := by
    intro q hq
    have hq2 := norm_sq_lt_one_of_norm_lt_one hq.2
    have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hq.1.le hq.2 (by norm_num)
    exact mul_ne_zero
      (mul_ne_zero
        (pow_ne_zero 3 (qPochhammer_ne_zero_disk (by rwa [norm_neg]) hq2 n))
        (pow_ne_zero 5 (qPochhammer_ne_zero_disk hq2 hq2 n)))
      (pow_ne_zero 3 (qPochhammer_ne_zero_disk (by rwa [norm_neg]) hq2 n))
  have hdiv := (h1.pow 3).div (((h2.pow 3).mul (h3.pow 5)).mul (h4.pow 3)) hden_ne
  exact ((((hid.pow _).mul hdiv).mul (h5.mul h6)).mul hpoly).congr
    fun q _ ↦ guilleraFirstTerm_def n q

private lemma differentiable_guilleraSecondNumPoly (n : ℕ) :
    Differentiable ℂ (fun q : ℂ ↦ guilleraSecondNumPoly n q) := by
  have hX : Differentiable ℂ (fun q : ℂ ↦ q ^ n) := differentiable_id.pow n
  have htau : Differentiable ℂ (fun q : ℂ ↦ guilleraTauDiag q (q ^ n)) := by
    have hm : ∀ (c : ℂ) (a b : ℕ), Differentiable ℂ (fun q : ℂ ↦ c * q ^ a * (q ^ n) ^ b) :=
      fun c a b ↦ ((differentiable_const c).mul (differentiable_id.pow a)).mul (hX.pow b)
    have hm1 : ∀ (c : ℂ) (b : ℕ), Differentiable ℂ (fun q : ℂ ↦ c * q * (q ^ n) ^ b) :=
      fun c b ↦ ((differentiable_const c).mul differentiable_id).mul (hX.pow b)
    have h1 : ∀ a b : ℕ, Differentiable ℂ (fun q : ℂ ↦ q ^ a * (q ^ n) ^ b) :=
      fun a b ↦ (differentiable_id.pow a).mul (hX.pow b)
    have h1_1 : ∀ b : ℕ, Differentiable ℂ (fun q : ℂ ↦ q * (q ^ n) ^ b) :=
      fun b ↦ differentiable_id.mul (hX.pow b)
    exact (((((((((((((hm1 (-3) 6).sub (hm 3 2 8)).add (h1_1 10)).sub (hm 2 3 10)).add
      (hm 3 2 12)).add (hm 3 3 14)).add (h1 4 16)).add (hm1 3 2)).add (hm 3 2 4)).sub
      (hm1 2 6)).add (h1 3 6)).sub (hm 3 2 8)).sub (hm 3 3 10)).add (differentiable_const 1)
  have heq : (fun q : ℂ ↦ guilleraSecondNumPoly n q) = fun q : ℂ ↦
      q ^ (2 * n ^ 2) * (q - (q ^ n) ^ 4) *
        (-q ^ 3 * (q ^ n) ^ 10 * (1 - q * (q ^ n) ^ 2) ^ 4 * (q - (q ^ n) ^ 2) -
          q * (q ^ n) ^ 2 * (1 - q ^ 2 * (q ^ n) ^ 4) ^ 2 * (q - (q ^ n) ^ 2) *
            guilleraTauDiag q (q ^ n)) :=
    funext fun q ↦ guilleraSecondNumPoly_factor n q
  rw [heq]
  have hf1 : Differentiable ℂ (fun q : ℂ ↦ q ^ (2 * n ^ 2) * (q - (q ^ n) ^ 4)) :=
    (differentiable_id.pow _).mul (differentiable_id.sub (hX.pow 4))
  have hf2 : Differentiable ℂ (fun q : ℂ ↦
      -q ^ 3 * (q ^ n) ^ 10 * (1 - q * (q ^ n) ^ 2) ^ 4 * (q - (q ^ n) ^ 2)) :=
    ((((differentiable_id.pow 3).neg.mul (hX.pow 10)).mul
      (((differentiable_const 1).sub (differentiable_id.mul (hX.pow 2))).pow 4)).mul
      (differentiable_id.sub (hX.pow 2)))
  have hf3 : Differentiable ℂ (fun q : ℂ ↦
      q * (q ^ n) ^ 2 * (1 - q ^ 2 * (q ^ n) ^ 4) ^ 2 * (q - (q ^ n) ^ 2) *
        guilleraTauDiag q (q ^ n)) :=
    ((((differentiable_id.mul (hX.pow 2)).mul
      (((differentiable_const 1).sub ((differentiable_id.pow 2).mul (hX.pow 4))).pow 2)).mul
      (differentiable_id.sub (hX.pow 2))).mul htau)
  exact hf1.mul (hf2.sub hf3)

private lemma differentiableOn_guilleraSecondTerm (n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ guilleraSecondTerm n q) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
  let U : Set ℂ := {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}
  have hid : DifferentiableOn ℂ (fun q : ℂ ↦ q) U := differentiableOn_id
  have hq_ne : ∀ q ∈ U, q ≠ 0 := fun _ hq ↦ norm_pos_iff.mp hq.1
  have hp_inv : DifferentiableOn ℂ (fun q : ℂ ↦ q⁻¹) U :=
    fun q hq ↦ (differentiableAt_inv (hq_ne q hq)).differentiableWithinAt
  have hp_34 : DifferentiableOn ℂ (fun q : ℂ ↦ q ^ (3 - 4 * (n : ℤ))) U :=
    fun q hq ↦ (differentiableAt_id.zpow (Or.inl (hq_ne q hq))).differentiableWithinAt
  have hp_41 : DifferentiableOn ℂ (fun q : ℂ ↦ q ^ (4 * (n : ℤ) - 1)) U :=
    fun q hq ↦ (differentiableAt_id.zpow (Or.inl (hq_ne q hq))).differentiableWithinAt
  have h1 := differentiableOn_qPochhammer_of_differentiableOn hid (hid.pow 2) n
  have h2 := differentiableOn_qPochhammer_of_differentiableOn ((hid.pow 2).neg) (hid.pow 2) n
  have h3 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow 2) (hid.pow 2) n
  have h4 := differentiableOn_qPochhammer_of_differentiableOn ((hid.pow 3).neg) (hid.pow 2) n
  have h5 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow 4) (hid.pow 2) n
  have h6 := differentiableOn_qPochhammer_of_differentiableOn hp_34 (hid.pow 2) n
  have h7 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow (4 + 2 * n)) (hid.pow 2) n
  have h8 := differentiableOn_qPochhammer_of_differentiableOn hp_inv (hid.pow 4) n
  have h9 := differentiableOn_qPochhammer_of_differentiableOn hid (hid.pow 4) n
  have hden1_ne : ∀ q ∈ U,
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (q ^ 4) (q ^ 2) n ^ 2 *
        TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ (4 + 2 * n)) (q ^ 2) n ^ 2 ≠ 0 := by
    intro q hq
    have hq2 := norm_sq_lt_one_of_norm_lt_one hq.2
    have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hq.1.le hq.2 (by norm_num)
    have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hq.1.le hq.2 (by norm_num)
    have hq42n : ‖q ^ (4 + 2 * n)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ hq.1.le hq.2 (by omega)
    have hp_odd : TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n ≠ 0 := by
      rw [show (3 - 4 * (n : ℤ)) = 2 * (1 - 2 * (n : ℤ)) + 1 by ring]
      exact qPochhammer_odd_sq_ne_zero hq.1 hq.2 (1 - 2 * (n : ℤ)) n
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero
              (pow_ne_zero 3 (qPochhammer_ne_zero_disk (by rwa [norm_neg]) hq2 n))
              (pow_ne_zero 3 (qPochhammer_ne_zero_disk hq2 hq2 n)))
            (pow_ne_zero 3 (qPochhammer_ne_zero_disk (by rwa [norm_neg]) hq2 n)))
          (pow_ne_zero 2 (qPochhammer_ne_zero_disk hq4 hq2 n)))
        hp_odd)
      (pow_ne_zero 2 (qPochhammer_ne_zero_disk hq42n hq2 n))
  have hden2 : DifferentiableOn ℂ (fun q : ℂ ↦ guilleraSecondDenPoly n q) U :=
    ((differentiableOn_const 1).sub hp_41).congr fun q _ ↦ guilleraSecondDenPoly_def n q
  have hden2_ne : ∀ q ∈ U, guilleraSecondDenPoly n q ≠ 0 := by
    intro q hq
    rw [guilleraSecondDenPoly_def]
    refine sub_ne_zero.mpr fun h ↦ guillera_odd_zpow_ne_one hq.1 hq.2 (2 * (n : ℤ) - 1) ?_
    convert h.symm using 2; ring
  have hdiv1 := (h1.pow 6).div
    ((((((h2.pow 3).mul (h3.pow 3)).mul (h4.pow 3)).mul (h5.pow 2)).mul h6).mul (h7.pow 2))
    hden1_ne
  have hdiv2 := (differentiable_guilleraSecondNumPoly n).differentiableOn.div hden2 hden2_ne
  exact ((hdiv1.mul (h8.mul h9)).mul hdiv2).congr fun q _ ↦ guilleraSecondTerm_def n q

private lemma differentiableOn_tsum_puncturedUnitDisk {f : ℕ → ℂ → ℂ}
    (hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1})
    (hf_bound : ∀ {r R : ℝ}, 0 < r → R < 1 →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ (n : ℕ) {q : ℂ}, r ≤ ‖q‖ → ‖q‖ ≤ R → ‖f n q‖ ≤ M n) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, f n q) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
  intro q₀ hq₀
  let r : ℝ := ‖q₀‖ / 2
  let R : ℝ := (‖q₀‖ + 1) / 2
  have hr0 : 0 < r := half_pos hq₀.1
  have hR1 : R < 1 := by dsimp only [R]; linarith [hq₀.2]
  let V : Set ℂ := {q : ℂ | r < ‖q‖ ∧ ‖q‖ < R}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hq₀V : q₀ ∈ V := ⟨by dsimp only [r]; linarith [hq₀.1], by dsimp only [R]; linarith [hq₀.2]⟩
  have hVU : V ⊆ {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := fun q hq ↦
    ⟨lt_trans hr0 hq.1, lt_trans hq.2 hR1⟩
  obtain ⟨M, hM, hbound⟩ := hf_bound hr0 hR1
  have hdiffV : DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, f n q) V :=
    Complex.differentiableOn_tsum_of_summable_norm hM
      (fun n ↦ (hf_diff n).mono hVU) hV_open
      fun n q hq ↦ hbound n (le_of_lt hq.1) (le_of_lt hq.2)
  exact ((hdiffV q₀ hq₀V).differentiableAt (hV_open.mem_nhds hq₀V)).differentiableWithinAt

/-- **Theorem 3** (`\label{qGuillerafirst}`, Section 4, lines 935--959):
Campbell's $q$-analogue of Guillera's $1/16^2$ series for $1/\pi^2$, valid for all complex $q$ in
the open unit disk $\lVert q \rVert < 1$:
$$\sum_{n=0}^{\infty} q^{2 n^2}
\left[\begin{matrix} q, q, q \\ -q^2, -q^2, -q^2, q^2, q^2, q^2, q^2, q^2, -q^3, -q^3, -q^3
\end{matrix} \;\middle|\; q^2\right]_n
[q, q^3 \mid q^4]_n \, \rho(n, q)
= (q - 1)^2 (q + 1)^4
\left[\begin{matrix} q, q, q \\ q^2, q^2, q^3 \end{matrix} \;\middle|\; q^2\right]_{1/2}.$$ -/
theorem theorem_qGuillerafirst {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ guilleraFirstTerm n q)
      ((q - 1) ^ 2 * (q + 1) ^ 4 * rhsRatioThree q) := by
  by_cases hq0_eq : q = 0
  · subst hq0_eq
    have h0 : guilleraFirstTerm 0 0 = 1 := by
      rw [guilleraFirstTerm_def, guilleraFirstPoly_def]
      norm_num [TauCeti.qPochhammer_zero]
    have hsucc : ∀ m : ℕ, guilleraFirstTerm (m + 1) 0 = 0 := fun m ↦ by
      rw [guilleraFirstTerm_def, zero_pow (by positivity)]; simp
    have hrhs : ((0 : ℂ) - 1) ^ 2 * (0 + 1) ^ 4 * rhsRatioThree 0 = 1 := by
      rw [rhsRatioThree_zero]; norm_num
    rw [hrhs]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp [h0]
    | succ m => simp [hsucc m]
  · have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0_eq
    let U : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
    have hbound_annulus : ∀ {r R : ℝ}, 0 < r → R < 1 →
        ∃ M : ℕ → ℝ, Summable M ∧
          ∀ (n : ℕ) {z : ℂ}, r ≤ ‖z‖ → ‖z‖ ≤ R → ‖guilleraFirstTerm n z‖ ≤ M n := by
      intro r R hr0 hR1
      by_cases hrR : r ≤ R
      · obtain ⟨C, B, _, hB, hbound⟩ := norm_guilleraFirstTerm_annulus_le hr0 hrR hR1
        have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
        exact ⟨fun n ↦ C * (B ^ n * R ^ (2 * n ^ 2)),
          (summable_pow_mul_rpow_sq hR0 hR1 hB).mul_left C,
          fun n z hzr hzR ↦ (hbound n hzr hzR).trans_eq (by ring)⟩
      · exact ⟨fun _ ↦ 0, summable_zero, fun _ _ hzr hzR ↦ absurd (hzr.trans hzR) hrR⟩
    have hLHS_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, guilleraFirstTerm n z) U :=
      differentiableOn_tsum_puncturedUnitDisk differentiableOn_guilleraFirstTerm hbound_annulus
    have hRHS_diff :
        DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1) ^ 2 * (z + 1) ^ 4 * rhsRatioThree z) U := by
      have hpoly : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1) ^ 2 * (z + 1) ^ 4) U :=
        ((differentiableOn_id.sub (differentiableOn_const 1)).pow 2).mul
          ((differentiableOn_id.add (differentiableOn_const 1)).pow 4)
      exact hpoly.mul (differentiableOn_rhsRatioThree.mono fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hz.2)
    have hEq_real : ∀ t : ℝ, 0 < t → t < 1 →
        (∑' n : ℕ, guilleraFirstTerm n (t : ℂ)) =
          ((t : ℂ) - 1) ^ 2 * ((t : ℂ) + 1) ^ 4 * rhsRatioThree (t : ℂ) := by
      intro t ht0 ht1
      let tc : ℂ := (t : ℂ)
      have htc_norm : ‖tc‖ = t := Complex.norm_of_nonneg ht0.le
      have htc0 : 0 < ‖tc‖ := by rwa [htc_norm]
      have htc1 : ‖tc‖ < 1 := by rwa [htc_norm]
      have htc_ne : tc ≠ 0 := norm_pos_iff.mp htc0
      have h1ptc : 1 + tc ≠ 0 := by simpa using one_add_pow_ne_zero_disk htc1 1
      have hG := (hasSum_guilleraG_zero ht0 ht1).mul_left (-tc ^ 2 * (1 - tc) ^ 2 / (1 + tc) ^ 2)
      have hG_congr :
          HasSum (fun n : ℕ ↦ guilleraFirstTerm n tc)
            ((-tc ^ 2 * (1 - tc) ^ 2 / (1 + tc) ^ 2) * guilleraG 0 (1 / 2) tc) :=
        hG.congr_fun fun n ↦ guilleraFirstTerm_eq_G_zero htc0 htc1 n
      rw [hG_congr.tsum_eq, guilleraG_zero_one_half_eq htc0 htc1]
      field_simp [htc_ne, h1ptc]
      ring
    have htsum_eq := eqOn_puncturedUnitDisk_of_eqOn_Ioo hLHS_diff hRHS_diff hEq_real hq0 hq
    obtain ⟨M, hM, hbound⟩ := hbound_annulus (half_pos hq0) (by linarith : (‖q‖ + 1) / 2 < 1)
    have hsum : Summable (fun n : ℕ ↦ guilleraFirstTerm n q) :=
      Summable.of_norm_bounded hM fun n ↦ hbound n (by linarith) (by linarith)
    rw [← htsum_eq]
    exact hsum.hasSum

/-- **Theorem 4** (`\label{qGuillerasecond}`, Section 4, lines 1014--1111):
Campbell's $q$-analogue of Guillera's $-1/1024$ series for $128/\pi^2$, valid for all complex $q$
in the open unit disk $\lVert q \rVert < 1$:
$$\sum_{n=0}^{\infty}
\left[\begin{matrix} q, q, q, q, q, q \\
-q^2, -q^2, -q^2, q^2, q^2, q^2, -q^3, -q^3, -q^3, q^4, q^4, q^{3-4n}, q^{4+2n}, q^{4+2n}
\end{matrix} \;\middle|\; q^2\right]_n
[q^{-1}, q \mid q^4]_n \frac{\rho_1(n, q)}{\rho_2(n, q)}
= (1 - q)^3 q^2 (q + 1)^4 (1 - q^2)^2
\left[\begin{matrix} q, q, q \\ q^2, q^2, q^3 \end{matrix} \;\middle|\; q^2\right]_{1/2}.$$ -/
theorem theorem_qGuillerasecond {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ guilleraSecondTerm n q)
      ((1 - q) ^ 3 * q ^ 2 * (q + 1) ^ 4 * (1 - q ^ 2) ^ 2 * rhsRatioThree q) := by
  by_cases hq0_eq : q = 0
  · subst hq0_eq
    have hterm0 : ∀ n : ℕ, guilleraSecondTerm n 0 = 0 := fun n ↦ by
      have hnum0 : guilleraSecondNumPoly n 0 = 0 := by
        rw [guilleraSecondNumPoly_factor]; ring
      rw [guilleraSecondTerm_def, hnum0, zero_div, mul_zero]
    have hrhs :
        ((1 : ℂ) - 0) ^ 3 * 0 ^ 2 * (0 + 1) ^ 4 * (1 - 0 ^ 2) ^ 2 * rhsRatioThree 0 = 0 := by
      ring
    rw [hrhs]
    exact hasSum_zero.congr_fun fun n ↦ hterm0 n
  · have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0_eq
    let U : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
    have hbound_annulus : ∀ {r R : ℝ}, 0 < r → R < 1 →
        ∃ M : ℕ → ℝ, Summable M ∧
          ∀ (n : ℕ) {z : ℂ}, r ≤ ‖z‖ → ‖z‖ ≤ R → ‖guilleraSecondTerm n z‖ ≤ M n := by
      intro r R hr0 hR1
      by_cases hrR : r ≤ R
      · obtain ⟨C, B, _, hB, hbound⟩ := norm_guilleraSecondTerm_annulus_le hr0 hrR hR1
        have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
        exact ⟨fun n ↦ C * (B ^ n * R ^ (2 * n ^ 2)),
          (summable_pow_mul_rpow_sq hR0 hR1 hB).mul_left C,
          fun n z hzr hzR ↦ (hbound n hzr hzR).trans_eq (by ring)⟩
      · exact ⟨fun _ ↦ 0, summable_zero, fun _ _ hzr hzR ↦ absurd (hzr.trans hzR) hrR⟩
    have hLHS_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, guilleraSecondTerm n z) U :=
      differentiableOn_tsum_puncturedUnitDisk differentiableOn_guilleraSecondTerm hbound_annulus
    have hRHS_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ (1 - z) ^ 3 * z ^ 2 * (z + 1) ^ 4 * (1 - z ^ 2) ^ 2 * rhsRatioThree z) U := by
      have hpoly : DifferentiableOn ℂ
          (fun z : ℂ ↦ (1 - z) ^ 3 * z ^ 2 * (z + 1) ^ 4 * (1 - z ^ 2) ^ 2) U :=
        (((((differentiableOn_const 1).sub differentiableOn_id).pow 3).mul
          (differentiableOn_id.pow 2)).mul
          ((differentiableOn_id.add (differentiableOn_const 1)).pow 4)).mul
          (((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).pow 2)
      exact hpoly.mul (differentiableOn_rhsRatioThree.mono fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hz.2)
    have hEq_real : ∀ t : ℝ, 0 < t → t < 1 →
        (∑' n : ℕ, guilleraSecondTerm n (t : ℂ)) =
          (1 - (t : ℂ)) ^ 3 * (t : ℂ) ^ 2 * ((t : ℂ) + 1) ^ 4 *
            (1 - (t : ℂ) ^ 2) ^ 2 * rhsRatioThree (t : ℂ) := by
      intro t ht0 ht1
      let tc : ℂ := (t : ℂ)
      have htc_norm : ‖tc‖ = t := Complex.norm_of_nonneg ht0.le
      have htc0 : 0 < ‖tc‖ := by rwa [htc_norm]
      have htc1 : ‖tc‖ < 1 := by rwa [htc_norm]
      have htc_ne : tc ≠ 0 := norm_pos_iff.mp htc0
      have hH := (hasSum_guilleraH_zero ht0 ht1).mul_left (-tc ^ 4 * (1 - tc) ^ 5)
      have hH_congr :
          HasSum (fun n : ℕ ↦ guilleraSecondTerm n tc)
            (-tc ^ 4 * (1 - tc) ^ 5 * guilleraG 0 (1 / 2) tc) :=
        hH.congr_fun fun n ↦ guilleraSecondTerm_eq_H_zero htc0 htc1 n
      rw [hH_congr.tsum_eq, guilleraG_zero_one_half_eq htc0 htc1]
      field_simp [htc_ne]
      ring
    have htsum_eq := eqOn_puncturedUnitDisk_of_eqOn_Ioo hLHS_diff hRHS_diff hEq_real hq0 hq
    obtain ⟨M, hM, hbound⟩ := hbound_annulus (half_pos hq0) (by linarith : (‖q‖ + 1) / 2 < 1)
    have hsum : Summable (fun n : ℕ ↦ guilleraSecondTerm n q) :=
      Summable.of_norm_bounded hM fun n ↦ hbound n (by linarith) (by linarith)
    rw [← htsum_eq]
    exact hsum.hasSum

end GuilleraMainTheorems

end Papers.arxiv_2509_05897
