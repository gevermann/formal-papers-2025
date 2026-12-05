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

public import Papers.arxiv_2509_05897.HypergeometricKernel

import Mathlib.Analysis.PSeries

/-!
# Campbell's Hypergeometric Evaluation for $2048/\pi$ (Section 6, Identity 6.2)

Formalization of the $2048/\pi$ series of convergence rate $1/729$ from Section 6 of John M.
Campbell's paper *$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera*
(`arXiv:2509.05897`, lines 1209--1227 of `qRamanujanV267.tex`):

1. **Hypergeometric summand (`campbell2048PiTerm`)**:
   $\left(\frac{1}{729}\right)^n \left[\begin{smallmatrix} 1/4^3, 1/2, 3/4^3 \\
   1^3, 4/3^2, 5/3^2 \end{smallmatrix}\right]_n (186368 n^5 + 384512 n^4 + 293344 n^3 +
   100760 n^2 + 14890 n + 651)$ and its `Hypergeometric.generalizedCoeff` bridge.
2. **`EKHAD`-normalization from `hypergeomGenOne (1 / 4) 1`**:
   recurrence polynomials `campbell2048PiP1`, `campbell2048PiP2`, prefactor identity
   `campbell2048PiF_eq_mul_ekhadNormalizeF`, and discrete normalization
   `isWZPair_ekhadNormalize_campbell2048Pi`.
3. **Analytic WZ pair and Carlson evaluation**:
   `campbell2048PiF`, `campbell2048PiG`, `campbell2048Pi_wz_halfPlane`,
   `isWZPair_campbell2048Pi`, `wzCompanionH_campbell2048Pi_eq`, and
   `theorem_campbell_2048_div_pi`.

## Main declarations

* `Papers.arxiv_2509_05897.campbell2048PiTerm`,
  `Papers.arxiv_2509_05897.campbell2048PiTerm_def`,
  `Papers.arxiv_2509_05897.campbell2048PiTerm_eq_generalizedCoeff`: series summand and `₇F₆`
  representation.
* `Papers.arxiv_2509_05897.campbell2048PiF`, `Papers.arxiv_2509_05897.campbell2048PiG`,
  `Papers.arxiv_2509_05897.campbell2048PiP1`, `Papers.arxiv_2509_05897.campbell2048PiP2`,
  `Papers.arxiv_2509_05897.campbell2048PiF_eq_mul_ekhadNormalizeF`,
  `Papers.arxiv_2509_05897.campbell2048Pi_wz_halfPlane`,
  `Papers.arxiv_2509_05897.isWZPair_campbell2048Pi`,
  `Papers.arxiv_2509_05897.isWZPair_ekhadNormalize_campbell2048Pi`,
  `Papers.arxiv_2509_05897.wzCompanionH_campbell2048Pi_eq`,
  `Papers.arxiv_2509_05897.theorem_campbell_2048_div_pi`: Identity 6.2 ($2048/\pi$).

## Source correspondence

* Section 6 (lines 1209--1227): `campbell2048PiTerm`, `campbell2048PiF`, `campbell2048PiG`,
  `isWZPair_campbell2048Pi`, `wzCompanionH_campbell2048Pi_eq`, `theorem_campbell_2048_div_pi`.

## Formalization Notes

None for lines 1209--1227 of Section 6.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Polynomial Set Topology

/-! ### Identity 6.2: $2048/\pi$ evaluation of convergence rate $1/729$ -/

section Campbell2048Pi

/-- Summand $\left(\frac{1}{729}\right)^n
\left[\begin{smallmatrix} 1/4, 1/4, 1/4, 1/2, 3/4, 3/4, 3/4 \\
1, 1, 1, 4/3, 4/3, 5/3, 5/3 \end{smallmatrix}\right]_n
(186368 n^5 + 384512 n^4 + 293344 n^3 + 100760 n^2 + 14890 n + 651)$
of Campbell's $2048/\pi$ series (Section 6, lines 1216--1227). -/
noncomputable def campbell2048PiTerm (n : ℕ) : ℝ :=
  (1 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
      (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
    ((ascPochhammer ℝ n).eval 1 ^ 3 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
      (ascPochhammer ℝ n).eval (5 / 3) ^ 2)) *
    (186368 * (n : ℝ) ^ 5 + 384512 * (n : ℝ) ^ 4 + 293344 * (n : ℝ) ^ 3 +
      100760 * (n : ℝ) ^ 2 + 14890 * (n : ℝ) + 651)

/-- Definitional expansion of `campbell2048PiTerm`. -/
theorem campbell2048PiTerm_def (n : ℕ) :
    campbell2048PiTerm n = (1 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
        (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
      ((ascPochhammer ℝ n).eval 1 ^ 3 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
        (ascPochhammer ℝ n).eval (5 / 3) ^ 2)) *
      (186368 * (n : ℝ) ^ 5 + 384512 * (n : ℝ) ^ 4 + 293344 * (n : ℝ) ^ 3 +
        100760 * (n : ℝ) ^ 2 + 14890 * (n : ℝ) + 651) := by rfl

/-- Representation of `campbell2048PiTerm` via `Hypergeometric.generalizedCoeff` (`₇F₆`). -/
theorem campbell2048PiTerm_eq_generalizedCoeff (n : ℕ) :
    campbell2048PiTerm n =
      Hypergeometric.generalizedCoeff
        ![(1 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 2, 3 / 4, 3 / 4, 3 / 4]
        ![(1 : ℝ), 1, 4 / 3, 4 / 3, 5 / 3, 5 / 3] (1 / 729) n *
        (186368 * (n : ℝ) ^ 5 + 384512 * (n : ℝ) ^ 4 + 293344 * (n : ℝ) ^ 3 +
          100760 * (n : ℝ) ^ 2 + 14890 * (n : ℝ) + 651) := by
  rw [campbell2048PiTerm_def, Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    ascPochhammer_eval_one, mul_one]; ring

private noncomputable def s62G (n : ℕ) : ℝ :=
  (-1 / 2 : ℝ) * (1 / 64 : ℝ) ^ n *
    ((ascPochhammer ℝ n).eval (1 / 4) ^ 2 * (ascPochhammer ℝ n).eval (3 / 4) ^ 2 *
      (ascPochhammer ℝ n).eval (1 / 2)) /
    ((ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (1 / 8) *
      (ascPochhammer ℝ n).eval (3 / 8) * (ascPochhammer ℝ n).eval (5 / 8) *
      (ascPochhammer ℝ n).eval (7 / 8) *
      (8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 3) * (8 * (n : ℝ) + 5))

private noncomputable def s62F (n : ℕ) : ℝ :=
  2048 * (8 * (n : ℝ) - 1) * (8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 3) * (8 * (n : ℝ) + 5) *
    (n : ℝ) * s62G n

private noncomputable def poly62 (n : ℕ) (k : ℂ) : ℂ :=
  ((-19584 - 508416 * (n : ℂ) - 4932096 * (n : ℂ) ^ 2 - 22446080 * (n : ℂ) ^ 3 -
      52019200 * (n : ℂ) ^ 4 - 59637760 * (n : ℂ) ^ 5 - 26869760 * (n : ℂ) ^ 6) +
    (-120576 - 2215424 * (n : ℂ) - 15097856 * (n : ℂ) ^ 2 - 47333376 * (n : ℂ) ^ 3 -
      68878336 * (n : ℂ) ^ 4 - 37617664 * (n : ℂ) ^ 5) * k +
    (-190464 - 2744320 * (n : ℂ) - 13213696 * (n : ℂ) ^ 2 - 25952256 * (n : ℂ) ^ 3 -
      17694720 * (n : ℂ) ^ 4) * k ^ 2 +
    (-86016 - 991232 * (n : ℂ) - 3080192 * (n : ℂ) ^ 2 - 2752512 * (n : ℂ) ^ 3) * k ^ 3)

/-- Pole-free complex-`k` WZ `F`-function for Identity 6.2 (`2048/\pi`). -/
noncomputable def campbell2048PiF (n : ℕ) (k : ℂ) : ℂ :=
  if n = 0 then 0
  else (s62F n : ℂ) * ratF n k * betaPair (1 / 4) (k + (n : ℂ))

/-- Pole-free complex-`k` WZ `G`-function for Identity 6.2 (`2048/\pi`). -/
noncomputable def campbell2048PiG (n : ℕ) (k : ℂ) : ℂ :=
  (s62G n : ℂ) * poly62 n k * ratG n k * betaPair (1 / 4) (k + (n : ℂ))

/-- Definitional expansion of `campbell2048PiF` at `n = 0`. -/
@[simp]
theorem campbell2048PiF_zero (k : ℂ) : campbell2048PiF 0 k = 0 := by simp [campbell2048PiF]

private lemma campbell2048PiF_succ (n : ℕ) (k : ℂ) :
    campbell2048PiF (n + 1) k =
      (s62F (n + 1) : ℂ) * ratF (n + 1) k * betaPair (1 / 4) (k + ((n + 1 : ℕ) : ℂ)) := by
  simp [campbell2048PiF]

private lemma campbell2048PiG_def (n : ℕ) (k : ℂ) :
    campbell2048PiG n k =
      (s62G n : ℂ) * poly62 n k * ratG n k * betaPair (1 / 4) (k + (n : ℂ)) := by rfl

/-- First `EKHAD` recurrence polynomial for `hypergeomGenOne (1 / 4) 1`. -/
def campbell2048PiP1 (n : ℕ) : ℂ :=
  (4 * (n : ℂ) - 1) * (4 * (n : ℂ) + 1) ^ 3 * (4 * (n : ℂ) + 3) ^ 2 * (2 * (n : ℂ) + 1)

/-- Second `EKHAD` recurrence polynomial for `hypergeomGenOne (1 / 4) 1`. -/
def campbell2048PiP2 (n : ℕ) : ℂ :=
  -32 * (n : ℂ) * ((n : ℂ) + 1) ^ 2 *
    (8 * (n : ℂ) - 1) * (8 * (n : ℂ) + 1) * (8 * (n : ℂ) + 3) * (8 * (n : ℂ) + 5)

private lemma s62G_succ (n : ℕ) :
    s62G (n + 1) =
      s62G n * (((4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1)) /
        (8 * ((n : ℝ) + 1) * (8 * (n : ℝ) + 7) * (8 * (n : ℝ) + 9) *
          (8 * (n : ℝ) + 11) * (8 * (n : ℝ) + 13))) := by
  rw [s62G, s62G, pow_succ, pochR_succ n (1 / 4), pochR_succ n (3 / 4), pochR_succ n (1 / 2),
    pochR_succ n 1, pochR_succ n (1 / 8), pochR_succ n (3 / 8), pochR_succ n (5 / 8),
    pochR_succ n (7 / 8)]
  field_simp [pochR_ne_zero n zero_lt_one, pochR_ne_zero n (by norm_num : (0 : ℝ) < 1 / 8),
    pochR_ne_zero n (by norm_num : (0 : ℝ) < 3 / 8),
    pochR_ne_zero n (by norm_num : (0 : ℝ) < 5 / 8),
    pochR_ne_zero n (by norm_num : (0 : ℝ) < 7 / 8),
    show (8 * (n : ℝ) + 1) ≠ 0 by positivity, show (8 * (n : ℝ) + 3) ≠ 0 by positivity,
    show (8 * (n : ℝ) + 5) ≠ 0 by positivity, show (8 * (n : ℝ) + 7) ≠ 0 by positivity,
    show (8 * (n : ℝ) + 9) ≠ 0 by positivity, show (8 * (n : ℝ) + 11) ≠ 0 by positivity,
    show (8 * (n : ℝ) + 13) ≠ 0 by positivity, show ((n : ℝ) + 1) ≠ 0 by positivity]
  push_cast; ring

private lemma s62F_succ_eq_mul_s62G (n : ℕ) :
    s62F (n + 1) =
      256 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1) * s62G n := by
  rw [s62F, s62G_succ]
  field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity,
    show (8 * (n : ℝ) + 7) ≠ 0 by positivity, show (8 * (n : ℝ) + 9) ≠ 0 by positivity,
    show (8 * (n : ℝ) + 11) ≠ 0 by positivity, show (8 * (n : ℝ) + 13) ≠ 0 by positivity]
  push_cast; ring

private lemma abs_s62G_le (n : ℕ) : |s62G n| ≤ (1 / 30 : ℝ) * (1 / 64 : ℝ) ^ n := by
  induction n with
  | zero => simp [s62G]; norm_num
  | succ n ih =>
    have hrat : |((4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1)) /
        (8 * ((n : ℝ) + 1) * (8 * (n : ℝ) + 7) * (8 * (n : ℝ) + 9) *
          (8 * (n : ℝ) + 11) * (8 * (n : ℝ) + 13))| ≤ 1 / 64 := by
      have hden_pos : 0 < 8 * ((n : ℝ) + 1) * (8 * (n : ℝ) + 7) * (8 * (n : ℝ) + 9) *
          (8 * (n : ℝ) + 11) * (8 * (n : ℝ) + 13) := by positivity
      rw [abs_of_nonneg (div_nonneg (by positivity) hden_pos.le), div_le_iff₀ hden_pos]
      have hpoly : 8 * ((n : ℝ) + 1) * (8 * (n : ℝ) + 7) * (8 * (n : ℝ) + 9) *
            (8 * (n : ℝ) + 11) * (8 * (n : ℝ) + 13) * (1 / 64) -
          ((4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1)) =
          (8937 + 38497 * (n : ℝ) + 63808 * (n : ℝ) ^ 2 +
            48512 * (n : ℝ) ^ 3 + 14336 * (n : ℝ) ^ 4) / 8 := by ring
      linarith [show 0 ≤ (8937 + 38497 * (n : ℝ) + 63808 * (n : ℝ) ^ 2 +
        48512 * (n : ℝ) ^ 3 + 14336 * (n : ℝ) ^ 4) / 8 by positivity]
    rw [s62G_succ, abs_mul, pow_succ (1 / 64 : ℝ) n]
    calc
      _ ≤ (1 / 30 : ℝ) * (1 / 64 : ℝ) ^ n * (1 / 64 : ℝ) :=
            mul_le_mul ih hrat (abs_nonneg _) (by positivity)
      _ = (1 / 30 : ℝ) * ((1 / 64 : ℝ) ^ n * (1 / 64 : ℝ)) := by ring

private lemma campbell2048PiF_eq_hypergeomGenOne {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    campbell2048PiF n (m : ℂ) =
      (2048 * (1 / 16 : ℂ) ^ n *
          (((ascPochhammer ℂ n).eval (-1 / 4) * (ascPochhammer ℂ n).eval (1 / 4) ^ 3 *
              (ascPochhammer ℂ n).eval (3 / 4) ^ 2 * (ascPochhammer ℂ n).eval (1 / 2)) /
            ((ascPochhammer ℂ n).eval 1 ^ 3 * (ascPochhammer ℂ n).eval (-1 / 8) *
              (ascPochhammer ℂ n).eval (1 / 8) * (ascPochhammer ℂ n).eval (3 / 8) *
              (ascPochhammer ℂ n).eval (5 / 8)))) *
        (n : ℂ) * hypergeomGenOne (1 / 4) 1 n m := by
  have hfn : campbell2048PiF n (m : ℂ) =
      (s62F n : ℂ) * ratF n (m : ℂ) * betaPair (1 / 4) ((m : ℂ) + (n : ℂ)) := by
    simp [campbell2048PiF, Nat.ne_of_gt hn]
  have hR : s62F n =
      (2048 * (1 / 16 : ℝ) ^ n *
        (((ascPochhammer ℝ n).eval (-1 / 4) * (ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
            (ascPochhammer ℝ n).eval (3 / 4) ^ 2 * (ascPochhammer ℝ n).eval (1 / 2)) /
          ((ascPochhammer ℝ n).eval 1 ^ 3 * (ascPochhammer ℝ n).eval (-1 / 8) *
            (ascPochhammer ℝ n).eval (1 / 8) * (ascPochhammer ℝ n).eval (3 / 8) *
            (ascPochhammer ℝ n).eval (5 / 8)))) *
        (n : ℝ) * ((1 / 2 : ℝ) * ((ascPochhammer ℝ n).eval 1 ^ 2 /
          (ascPochhammer ℝ (2 * n)).eval (3 / 2 - 2 * (n : ℝ)))) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4n1 : 4 * (n : ℝ) - 1 ≠ 0 := by linarith
    have h8n1 : 8 * (n : ℝ) - 1 ≠ 0 := by linarith
    have hp1 : (ascPochhammer ℝ n).eval 1 ≠ 0 := pochR_ne_zero n zero_lt_one
    have hp14 : (ascPochhammer ℝ n).eval (1 / 4) ≠ 0 := pochR_ne_zero n (by norm_num)
    have hp34 : (ascPochhammer ℝ n).eval (3 / 4) ≠ 0 := pochR_ne_zero n (by norm_num)
    have hp18 : (ascPochhammer ℝ n).eval (1 / 8) ≠ 0 := pochR_ne_zero n (by norm_num)
    have hp38 : (ascPochhammer ℝ n).eval (3 / 8) ≠ 0 := pochR_ne_zero n (by norm_num)
    have hp58 : (ascPochhammer ℝ n).eval (5 / 8) ≠ 0 := pochR_ne_zero n (by norm_num)
    have hp78 : (ascPochhammer ℝ n).eval (7 / 8) ≠ 0 := pochR_ne_zero n (by norm_num)
    rw [s62F, s62G, poch_neg_quarter_eq n, poch_neg_eighth_eq n, poch_three_sub_two_mul n,
      show (1 / 16 : ℝ) ^ n = (1 / 64 : ℝ) ^ n * (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    simp only [neg_div, div_div, mul_div_mul_comm]
    field_simp [hp1, hp14, hp34, hp18, hp38, hp58, hp78, h4n1, h8n1,
      show (8 * (n : ℝ) + 1) ≠ 0 by positivity, show (8 * (n : ℝ) + 3) ≠ 0 by positivity,
      show (8 * (n : ℝ) + 5) ≠ 0 by positivity, show ((4 : ℝ) ^ n) ≠ 0 by positivity]
    rw [mul_div_cancel_right₀ _ (show (n : ℝ) * 4 - 1 ≠ 0 by linarith)]
  have hpre : (s62F n : ℂ) =
      (2048 * (1 / 16 : ℂ) ^ n *
          (((ascPochhammer ℂ n).eval (-1 / 4) * (ascPochhammer ℂ n).eval (1 / 4) ^ 3 *
              (ascPochhammer ℂ n).eval (3 / 4) ^ 2 * (ascPochhammer ℂ n).eval (1 / 2)) /
            ((ascPochhammer ℂ n).eval 1 ^ 3 * (ascPochhammer ℂ n).eval (-1 / 8) *
              (ascPochhammer ℂ n).eval (1 / 8) * (ascPochhammer ℂ n).eval (3 / 8) *
              (ascPochhammer ℂ n).eval (5 / 8)))) *
        (n : ℂ) * ((1 / 2 : ℂ) * ((ascPochhammer ℂ n).eval 1 ^ 2 /
          (ascPochhammer ℂ (2 * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)))) := by
    have hC := congrArg Complex.ofReal hR
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      ← pochC_ofReal] at hC
    exact hC
  rw [hfn, hpre]
  have hrf := ratF_mul_betaPair_natCast (α := 1 / 4) (by norm_num) (by norm_num) hn m
  rw [show (((1 / 4 : ℝ) : ℂ)) = 1 / 4 by norm_num] at hrf
  calc
    _ = (2048 * (1 / 16 : ℂ) ^ n *
          (((ascPochhammer ℂ n).eval (-1 / 4) * (ascPochhammer ℂ n).eval (1 / 4) ^ 3 *
              (ascPochhammer ℂ n).eval (3 / 4) ^ 2 * (ascPochhammer ℂ n).eval (1 / 2)) /
            ((ascPochhammer ℂ n).eval 1 ^ 3 * (ascPochhammer ℂ n).eval (-1 / 8) *
              (ascPochhammer ℂ n).eval (1 / 8) * (ascPochhammer ℂ n).eval (3 / 8) *
              (ascPochhammer ℂ n).eval (5 / 8)))) *
          (n : ℂ) * (((1 / 2 : ℂ) * ((ascPochhammer ℂ n).eval 1 ^ 2 /
            (ascPochhammer ℂ (2 * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)))) *
            ratF n (m : ℂ) * betaPair (1 / 4) ((m : ℂ) + (n : ℂ))) := by ring
    _ = _ := by rw [hrf]

/-- For all $n \ge 1$ and $k \in \mathbb{N}$, `campbell2048PiF n k` agrees with
$(-192/5) \cdot \mathrm{ekhadNormalizeF}$ applied to `hypergeomGenOne (1/4) 1`. -/
theorem campbell2048PiF_eq_mul_ekhadNormalizeF {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    campbell2048PiF n (k : ℂ) =
      (-192 / 5 : ℂ) * ekhadNormalizeF campbell2048PiP1 campbell2048PiP2
        (hypergeomGenOne (1 / 4) 1) n k := by
  let A : ℕ → ℝ := fun m ↦
    2048 * (1 / 16 : ℝ) ^ m *
      (((ascPochhammer ℝ m).eval (-1 / 4) * (ascPochhammer ℝ m).eval (1 / 4) ^ 3 *
          (ascPochhammer ℝ m).eval (3 / 4) ^ 2 * (ascPochhammer ℝ m).eval (1 / 2)) /
        ((ascPochhammer ℝ m).eval 1 ^ 3 * (ascPochhammer ℝ m).eval (-1 / 8) *
          (ascPochhammer ℝ m).eval (1 / 8) * (ascPochhammer ℝ m).eval (3 / 8) *
          (ascPochhammer ℝ m).eval (5 / 8))) * (m : ℝ)
  have hpre : (-192 / 5 : ℂ) * ((-1 : ℂ) ^ n *
        (∏ i ∈ Finset.Ico 1 n, campbell2048PiP1 i / campbell2048PiP2 i)) = (A n : ℂ) := by
    refine ekhad_prefactor_ind (A := A) ?_ (fun m hm ↦ ?_) hn
    · dsimp only [A]
      simp only [Nat.cast_one, pow_one, ascPochhammer_one, eval_X, one_pow, mul_one]
      norm_num
    · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hne8 : (ascPochhammer ℝ m).eval (-1 / 8) ≠ 0 := by
        rw [poch_neg_eighth_eq]; exact div_ne_zero (neg_ne_zero.mpr (pochR_ne_zero m (by norm_num)))
          (by cases m with | zero => norm_num | succ k => push_cast; linarith)
      have hR : A (m + 1) = A m * (-1) *
          (((4 * (m : ℝ) - 1) * (4 * (m : ℝ) + 1) ^ 3 * (4 * (m : ℝ) + 3) ^ 2 *
              (2 * (m : ℝ) + 1)) /
            (-32 * (m : ℝ) * ((m : ℝ) + 1) ^ 2 * (8 * (m : ℝ) - 1) * (8 * (m : ℝ) + 1) *
              (8 * (m : ℝ) + 3) * (8 * (m : ℝ) + 5))) := by
        dsimp only [A]
        rw [pow_succ, pochR_succ m (-1 / 4), pochR_succ m (1 / 4), pochR_succ m (3 / 4),
          pochR_succ m (1 / 2), pochR_succ m 1, pochR_succ m (-1 / 8), pochR_succ m (1 / 8),
          pochR_succ m (3 / 8), pochR_succ m (5 / 8)]
        field_simp [pochR_ne_zero m zero_lt_one, hne8,
          pochR_ne_zero m (by norm_num : (0 : ℝ) < 1 / 8),
          pochR_ne_zero m (by norm_num : (0 : ℝ) < 3 / 8),
          pochR_ne_zero m (by norm_num : (0 : ℝ) < 5 / 8),
          show (m : ℝ) ≠ 0 by positivity, show ((m : ℝ) + 1) ≠ 0 by positivity,
          show 4 * (m : ℝ) - 1 ≠ 0 by linarith, show 8 * (m : ℝ) - 1 ≠ 0 by linarith,
          show 8 * (m : ℝ) + 1 ≠ 0 by positivity, show 8 * (m : ℝ) + 3 ≠ 0 by positivity,
          show 8 * (m : ℝ) + 5 ≠ 0 by positivity]
        push_cast; ring
      rw [campbell2048PiP1, campbell2048PiP2]
      simpa [Complex.ofReal_mul, Complex.ofReal_div] using congrArg Complex.ofReal hR
  rw [campbell2048PiF_eq_hypergeomGenOne hn k, ekhadNormalizeF_def]
  have hAC : (A n : ℂ) =
      (2048 * (1 / 16 : ℂ) ^ n *
          (((ascPochhammer ℂ n).eval (-1 / 4) * (ascPochhammer ℂ n).eval (1 / 4) ^ 3 *
              (ascPochhammer ℂ n).eval (3 / 4) ^ 2 * (ascPochhammer ℂ n).eval (1 / 2)) /
            ((ascPochhammer ℂ n).eval 1 ^ 3 * (ascPochhammer ℂ n).eval (-1 / 8) *
              (ascPochhammer ℂ n).eval (1 / 8) * (ascPochhammer ℂ n).eval (3 / 8) *
              (ascPochhammer ℂ n).eval (5 / 8)))) * (n : ℂ) := by
    dsimp only [A]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast, ← pochC_ofReal]
  rw [← hAC, ← hpre]; ring

/-- Analytic WZ difference equation for `(campbell2048PiF, campbell2048PiG)` on
`{k : ℂ | 0 ≤ k.re}`. -/
theorem campbell2048Pi_wz_halfPlane (n : ℕ) {k : ℂ} (hk : 0 ≤ k.re) :
    campbell2048PiF (n + 1) k - campbell2048PiF n k =
      campbell2048PiG n (k + 1) - campbell2048PiG n k := by
  have hk_ne : ∀ r : ℝ, 0 < r → k + (r : ℂ) ≠ 0 := fun r hr h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hs_succ : (s62F (n + 1) : ℂ) =
      256 * (4 * (n : ℂ) + 1) ^ 2 * (4 * (n : ℂ) + 3) ^ 2 * (2 * (n : ℂ) + 1) *
        (s62G n : ℂ) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using
      congrArg Complex.ofReal (s62F_succ_eq_mul_s62G n)
  cases n with
  | zero =>
    rw [campbell2048PiF_zero, sub_zero, campbell2048PiF_succ, campbell2048PiG_def,
      campbell2048PiG_def]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, mul_zero, add_zero, one_pow,
      mul_one] at hs_succ ⊢
    have hrF1 : ratF 1 k = (k + 1 / 2) / (k + 2) ^ 2 := ratF_one k
    have hrG0 : ratG 0 k = 1 / (k + 1) ^ 2 := ratG_zero k
    have hrG01 : ratG 0 (k + 1) = 1 / (k + 2) ^ 2 := by rw [ratG_zero]; ring
    have hb0 : betaPair (1 / 4) (k + 1) =
        ((k + 1 / 4) * (k + 3 / 4) / (k + 1) ^ 2) * betaPair (1 / 4) k := by
      have h := betaPair_add_one (α := 1 / 4) (by norm_num) (by norm_num) hk
      rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] at h
      simpa [show ((1 / 4 : ℝ) : ℂ) = 1 / 4 by norm_num,
        show ((3 / 4 : ℝ) : ℂ) = 3 / 4 by norm_num] using h
    rw [hs_succ, hrF1, hrG0, hrG01, hb0]
    dsimp only [poly62]
    field_simp [show k + 1 ≠ 0 by simpa using hk_ne 1 zero_lt_one,
      show k + 2 ≠ 0 by simpa using hk_ne 2 two_pos]
    ring
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := by omega
    have hs_n : (s62F n : ℂ) =
        2048 * (8 * (n : ℂ) - 1) * (8 * (n : ℂ) + 1) * (8 * (n : ℂ) + 3) * (8 * (n : ℂ) + 5) *
          (n : ℂ) * (s62G n : ℂ) := by
      rw [s62F]; push_cast; rfl
    obtain ⟨C, hFn_c, hFn1_c, hGn_c, hGn1_c⟩ :=
      ratF_beta_wz_common (α := 1 / 4) (by norm_num) (by norm_num) hn hk
    have hkn1 : k + (n : ℂ) + 1 ≠ 0 := by
      simpa [add_assoc] using hk_ne ((n : ℝ) + 1) (by positivity)
    have hk2n1 : k + 2 * (n : ℂ) + 1 ≠ 0 := by
      rw [show k + 2 * (n : ℂ) + 1 = k + ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring]
      exact hk_ne _ (by positivity)
    have hk2n2 : k + 2 * (n : ℂ) + 2 ≠ 0 := by
      rw [show k + 2 * (n : ℂ) + 2 = k + ((2 * (n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring]
      exact hk_ne _ (by positivity)
    rw [campbell2048PiF_succ n k, show campbell2048PiF n k =
        (s62F n : ℂ) * ratF n k * betaPair (1 / 4) (k + (n : ℂ)) by
      simp [campbell2048PiF, Nat.ne_of_gt hn], campbell2048PiG_def, campbell2048PiG_def]
    simp only [mul_assoc, hFn_c, hFn1_c, hGn_c, hGn1_c]
    rw [hs_succ, hs_n, show (((1 / 4 : ℝ) : ℂ)) = 1 / 4 by norm_num,
      show (((1 - 1 / 4 : ℝ) : ℂ)) = 3 / 4 by norm_num]
    have h21' : k + (n : ℂ) * 2 + 1 ≠ 0 := by rw [mul_comm (n : ℂ) 2]; exact hk2n1
    have h22' : k + (n : ℂ) * 2 + 2 ≠ 0 := by rw [mul_comm (n : ℂ) 2]; exact hk2n2
    dsimp only [poly62]; field_simp [hkn1, hk2n1, hk2n2, h21', h22']; ring

/-- Discrete WZ pair `(campbell2048PiF, campbell2048PiG)` on `ℕ × ℕ`. -/
theorem isWZPair_campbell2048Pi :
    IsWZPair (fun n k ↦ campbell2048PiF n (k : ℂ))
      (fun n k ↦ campbell2048PiG n (k : ℂ)) :=
  (isWZPair_iff (fun n k ↦ campbell2048PiF n (k : ℂ))
    (fun n k ↦ campbell2048PiG n (k : ℂ))).mpr fun n k ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using
        campbell2048Pi_wz_halfPlane n (k := (k : ℂ)) (by simp)

/-- The `EKHAD`-normalized pair built from `hypergeomGenOne (1 / 4) 1` satisfies the WZ
difference equation for all $n \ge 1$ and $k \in \mathbb{N}$. -/
theorem isWZPair_ekhadNormalize_campbell2048Pi {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF campbell2048PiP1 campbell2048PiP2
        (hypergeomGenOne (1 / 4) 1) (n + 1) k -
      ekhadNormalizeF campbell2048PiP1 campbell2048PiP2
        (hypergeomGenOne (1 / 4) 1) n k =
    ekhadNormalizeG campbell2048PiP1 campbell2048PiP2
        (fun m j ↦ (-5 / 192 : ℂ) * campbell2048PiG m j /
          ((-1 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.Ico 1 m,
            campbell2048PiP1 i / campbell2048PiP2 i)) * campbell2048PiP2 m) n (k + 1) -
      ekhadNormalizeG campbell2048PiP1 campbell2048PiP2
        (fun m j ↦ (-5 / 192 : ℂ) * campbell2048PiG m j /
          ((-1 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.Ico 1 m,
            campbell2048PiP1 i / campbell2048PiP2 i)) * campbell2048PiP2 m) n k := by
  have hp2 : ∀ m : ℕ, 1 ≤ m → campbell2048PiP2 m ≠ 0 := fun m hm ↦ by
    rw [campbell2048PiP2]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hre : ∀ a b : ℝ, a * (m : ℝ) + b ≠ 0 → (a : ℂ) * (m : ℂ) + (b : ℂ) ≠ 0 :=
      fun a b hab h ↦ hab (Complex.ofReal_injective (by push_cast; exact h))
    have hre_sub : ∀ a b : ℝ, a * (m : ℝ) - b ≠ 0 → (a : ℂ) * (m : ℂ) - (b : ℂ) ≠ 0 :=
      fun a b hab h ↦ hab (Complex.ofReal_injective (by push_cast; exact h))
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (Nat.cast_ne_zero.mpr (by omega)))
      (pow_ne_zero 2 (by exact_mod_cast (show m + 1 ≠ 0 by omega))))
      (hre_sub 8 1 (by linarith))) (hre 8 1 (by linarith)))
      (hre 8 3 (by linarith))) (hre 8 5 (by linarith))
  have hp1 : ∀ m : ℕ, 1 ≤ m → campbell2048PiP1 m ≠ 0 := fun m hm ↦ by
    rw [campbell2048PiP1]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hre : ∀ a b : ℝ, a * (m : ℝ) + b ≠ 0 → (a : ℂ) * (m : ℂ) + (b : ℂ) ≠ 0 :=
      fun a b hab h ↦ hab (Complex.ofReal_injective (by push_cast; exact h))
    have hre_sub : ∀ a b : ℝ, a * (m : ℝ) - b ≠ 0 → (a : ℂ) * (m : ℂ) - (b : ℂ) ≠ 0 :=
      fun a b hab h ↦ hab (Complex.ofReal_injective (by push_cast; exact h))
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (hre_sub 4 1 (by linarith))
      (pow_ne_zero 3 (hre 4 1 (by linarith))))
      (pow_ne_zero 2 (hre 4 3 (by linarith)))) (hre 2 1 (by linarith))
  have hwz : ∀ m j : ℕ, campbell2048PiF (m + 1) (j : ℂ) - campbell2048PiF m (j : ℂ) =
      campbell2048PiG m ((j + 1 : ℕ) : ℂ) - campbell2048PiG m (j : ℂ) :=
    fun m j ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using
        campbell2048Pi_wz_halfPlane m (k := (j : ℂ)) (by simp)
  simpa [show (-192 / 5 : ℂ)⁻¹ = (-5 / 192 : ℂ) by norm_num] using
    isWZPair_ekhadNormalize_of_scale
      (F := fun m j ↦ campbell2048PiF m (j : ℂ))
      (G := fun m j ↦ campbell2048PiG m (j : ℂ))
      (c := (-192 / 5 : ℂ)) (by norm_num) hp1 hp2
      (fun j k hj ↦ campbell2048PiF_eq_mul_ekhadNormalizeF hj k) hwz hn k

private noncomputable def campbell2048PiBase (n : ℕ) : ℝ :=
  (1 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
      (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
    ((ascPochhammer ℝ n).eval 1 ^ 3 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
      (ascPochhammer ℝ n).eval (5 / 3) ^ 2))

/-- Companion diagonal evaluation $H(n, 0) = \text{campbell2048PiTerm}(n)$ for Identity 6.2. -/
theorem wzCompanionH_campbell2048Pi_eq (n : ℕ) :
    wzCompanionH (fun m k ↦ campbell2048PiF m (k : ℂ))
        (fun m k ↦ campbell2048PiG m (k : ℂ)) n 0 =
      (campbell2048PiTerm n : ℂ) := by
  have hbeta1 : betaPair (1 / 4) ((n : ℂ) + ((n + 1 : ℕ) : ℂ)) =
      ((((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (2 * (n : ℝ) + 1 / 4) *
        ((ascPochhammer ℝ (2 * n)).eval (3 / 4) * (2 * (n : ℝ) + 3 / 4))) /
        ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1)) ^ 2 : ℝ) : ℂ) := by
    rw [show (n : ℂ) + ((n + 1 : ℕ) : ℂ) = (((2 * n + 1 : ℕ) : ℂ)) by push_cast; ring,
      betaPair_natCast (by norm_num) (by norm_num) (2 * n + 1),
      show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, pochR_succ (2 * n) (1 / 4),
      pochR_succ (2 * n) (3 / 4), pochR_succ (2 * n) 1]
    push_cast; congr 3 <;> ring
  have hbeta0 : betaPair (1 / 4) ((n : ℂ) + (n : ℂ)) =
      ((((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (ascPochhammer ℝ (2 * n)).eval (3 / 4)) /
        (ascPochhammer ℝ (2 * n)).eval 1 ^ 2 : ℝ) : ℂ) := by
    rw [show (n : ℂ) + (n : ℂ) = (((2 * n : ℕ) : ℂ)) by push_cast; ring,
      betaPair_natCast (by norm_num) (by norm_num) (2 * n),
      show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num]
  have hp18 : (ascPochhammer ℝ n).eval (1 / 8) ≠ 0 := pochR_ne_zero n (by norm_num)
  have hs62_base : s62G n * (ascPochhammer ℝ (2 * n)).eval (1 / 2) *
      ((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (ascPochhammer ℝ (2 * n)).eval (3 / 4)) /
      (ascPochhammer ℝ (3 * n + 2)).eval 1 ^ 2 =
      (-1 : ℝ) / (8 * (8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 3) * (8 * (n : ℝ) + 5)) *
        campbell2048PiBase n := by
    rw [s62G, poch_half_two_mul n, poch_quarter_two_mul n, poch_three_mul_add_two n]
    have hp729 : (1 / 729 : ℝ) ^ n = 1 / ((27 : ℝ) ^ n) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hp64 : (1 / 64 : ℝ) ^ n = 1 / ((4 : ℝ) ^ n) ^ 3 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hp16 : (16 : ℝ) ^ n = (4 : ℝ) ^ (2 * n) := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
    dsimp only [campbell2048PiBase]
    rw [hp729, hp64, hp16]
    field_simp [pochR_ne_zero n zero_lt_one, pochR_ne_zero n (by norm_num : (0 : ℝ) < 1 / 2),
      pochR_ne_zero n (by norm_num : (0 : ℝ) < 4 / 3),
      pochR_ne_zero n (by norm_num : (0 : ℝ) < 5 / 3), hp18,
      pochR_ne_zero n (by norm_num : (0 : ℝ) < 3 / 8),
      pochR_ne_zero n (by norm_num : (0 : ℝ) < 5 / 8),
      pochR_ne_zero n (by norm_num : (0 : ℝ) < 7 / 8),
      show ((4 : ℝ) ^ n) ≠ 0 by positivity, show ((27 : ℝ) ^ n) ≠ 0 by positivity,
      show (8 * (n : ℝ) + 1) ≠ 0 by positivity, show (8 * (n : ℝ) + 3) ≠ 0 by positivity,
      show (8 * (n : ℝ) + 5) ≠ 0 by positivity]
    rw [show (4 : ℝ) ^ (2 * n) = (4 ^ n) ^ 2 by rw [← pow_mul, mul_comm]]
    ring
  have hp2n : (ascPochhammer ℝ (2 * n)).eval 1 ≠ 0 := pochR_ne_zero (2 * n) zero_lt_one
  have hp3n : (ascPochhammer ℝ (3 * n + 2)).eval 1 ≠ 0 := pochR_ne_zero (3 * n + 2) zero_lt_one
  have hF_diag : campbell2048PiF (n + 1) (n : ℂ) =
      ((-((4 * (n : ℝ) + 1) ^ 3 * (4 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1)) /
          (8 * (n : ℝ) + 5) * campbell2048PiBase n : ℝ) : ℂ) := by
    have hsR : s62F (n + 1) *
        (((ascPochhammer ℝ (2 * n)).eval (1 / 2) * (2 * (n : ℝ) + 1 / 2)) /
          ((ascPochhammer ℝ (3 * n + 2)).eval 1 /
            ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1))) ^ 2) *
        (((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (2 * (n : ℝ) + 1 / 4) *
            ((ascPochhammer ℝ (2 * n)).eval (3 / 4) * (2 * (n : ℝ) + 3 / 4))) /
          ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1)) ^ 2) =
        -((4 * (n : ℝ) + 1) ^ 3 * (4 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1)) /
          (8 * (n : ℝ) + 5) * campbell2048PiBase n := by
      rw [s62F_succ_eq_mul_s62G]
      have hfac : 256 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1) * s62G n *
          (((ascPochhammer ℝ (2 * n)).eval (1 / 2) * (2 * (n : ℝ) + 1 / 2)) /
            ((ascPochhammer ℝ (3 * n + 2)).eval 1 /
              ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1))) ^ 2) *
          (((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (2 * (n : ℝ) + 1 / 4) *
              ((ascPochhammer ℝ (2 * n)).eval (3 / 4) * (2 * (n : ℝ) + 3 / 4))) /
            ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1)) ^ 2) =
          (s62G n * (ascPochhammer ℝ (2 * n)).eval (1 / 2) *
            ((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (ascPochhammer ℝ (2 * n)).eval (3 / 4)) /
            (ascPochhammer ℝ (3 * n + 2)).eval 1 ^ 2) *
            (256 * (4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1) *
              (2 * (n : ℝ) + 1 / 2) * (2 * (n : ℝ) + 1 / 4) * (2 * (n : ℝ) + 3 / 4)) := by
        field_simp [hp2n, hp3n, show (2 * (n : ℝ) + 1) ≠ 0 by positivity]
      rw [hfac, hs62_base]
      field_simp [show (8 * (n : ℝ) + 1) ≠ 0 by positivity,
        show (8 * (n : ℝ) + 3) ≠ 0 by positivity, show (8 * (n : ℝ) + 5) ≠ 0 by positivity]
      ring
    rw [campbell2048PiF_succ, ratF_succ_diag_mul_eq, hbeta1]
    have hC := congrArg Complex.ofReal hsR
    simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_natCast] using hC
  have hG_diag : campbell2048PiG n (n : ℂ) =
      ((-((-19584 - 508416 * (n : ℝ) - 4932096 * (n : ℝ) ^ 2 - 22446080 * (n : ℝ) ^ 3 -
            52019200 * (n : ℝ) ^ 4 - 59637760 * (n : ℝ) ^ 5 - 26869760 * (n : ℝ) ^ 6) +
          (-120576 - 2215424 * (n : ℝ) - 15097856 * (n : ℝ) ^ 2 - 47333376 * (n : ℝ) ^ 3 -
            68878336 * (n : ℝ) ^ 4 - 37617664 * (n : ℝ) ^ 5) * (n : ℝ) +
          (-190464 - 2744320 * (n : ℝ) - 13213696 * (n : ℝ) ^ 2 - 25952256 * (n : ℝ) ^ 3 -
            17694720 * (n : ℝ) ^ 4) * (n : ℝ) ^ 2 +
          (-86016 - 991232 * (n : ℝ) - 3080192 * (n : ℝ) ^ 2 - 2752512 * (n : ℝ) ^ 3) *
            (n : ℝ) ^ 3) * (3 * (n : ℝ) + 2) ^ 2 /
          (8 * (8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 3) * (8 * (n : ℝ) + 5)) *
          campbell2048PiBase n : ℝ) : ℂ) := by
    set PR : ℝ := (-19584 - 508416 * (n : ℝ) - 4932096 * (n : ℝ) ^ 2 - 22446080 * (n : ℝ) ^ 3 -
          52019200 * (n : ℝ) ^ 4 - 59637760 * (n : ℝ) ^ 5 - 26869760 * (n : ℝ) ^ 6) +
        (-120576 - 2215424 * (n : ℝ) - 15097856 * (n : ℝ) ^ 2 - 47333376 * (n : ℝ) ^ 3 -
          68878336 * (n : ℝ) ^ 4 - 37617664 * (n : ℝ) ^ 5) * (n : ℝ) +
        (-190464 - 2744320 * (n : ℝ) - 13213696 * (n : ℝ) ^ 2 - 25952256 * (n : ℝ) ^ 3 -
          17694720 * (n : ℝ) ^ 4) * (n : ℝ) ^ 2 +
        (-86016 - 991232 * (n : ℝ) - 3080192 * (n : ℝ) ^ 2 - 2752512 * (n : ℝ) ^ 3) * (n : ℝ) ^ 3
    have hpoly_real : poly62 n (n : ℂ) = (PR : ℂ) := by dsimp only [poly62, PR]; push_cast; ring
    have hsR : s62G n * PR * ((ascPochhammer ℝ (2 * n)).eval (1 / 2) /
          ((ascPochhammer ℝ (3 * n + 2)).eval 1 /
            ((ascPochhammer ℝ (2 * n)).eval 1 * (3 * (n : ℝ) + 2))) ^ 2) *
        (((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (ascPochhammer ℝ (2 * n)).eval (3 / 4)) /
          (ascPochhammer ℝ (2 * n)).eval 1 ^ 2) =
        -PR * (3 * (n : ℝ) + 2) ^ 2 /
          (8 * (8 * (n : ℝ) + 1) * (8 * (n : ℝ) + 3) * (8 * (n : ℝ) + 5)) *
          campbell2048PiBase n := by
      have hfac : s62G n * PR * ((ascPochhammer ℝ (2 * n)).eval (1 / 2) /
            ((ascPochhammer ℝ (3 * n + 2)).eval 1 /
              ((ascPochhammer ℝ (2 * n)).eval 1 * (3 * (n : ℝ) + 2))) ^ 2) *
          (((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (ascPochhammer ℝ (2 * n)).eval (3 / 4)) /
            (ascPochhammer ℝ (2 * n)).eval 1 ^ 2) =
          (s62G n * (ascPochhammer ℝ (2 * n)).eval (1 / 2) *
            ((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (ascPochhammer ℝ (2 * n)).eval (3 / 4)) /
            (ascPochhammer ℝ (3 * n + 2)).eval 1 ^ 2) * (PR * (3 * (n : ℝ) + 2) ^ 2) := by
        field_simp [hp2n, hp3n, show (3 * (n : ℝ) + 2) ≠ 0 by positivity]
      rw [hfac, hs62_base]; ring
    rw [campbell2048PiG_def, ratG_diag_mul_eq, hbeta0, hpoly_real]
    simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, PR] using
      congrArg Complex.ofReal hsR
  rw [wzCompanionH_def, add_zero, hF_diag, hG_diag, ← Complex.ofReal_add]
  congr 1; rw [campbell2048PiTerm_def]; dsimp only [campbell2048PiBase]
  field_simp [show (8 * (n : ℝ) + 1) ≠ 0 by positivity, show (8 * (n : ℝ) + 3) ≠ 0 by positivity,
    show (8 * (n : ℝ) + 5) ≠ 0 by positivity]
  ring

private lemma campbell2048PiG_norm_bound (n : ℕ) {k : ℂ} (hk : 0 ≤ k.re) :
    ‖campbell2048PiG n k‖ ≤ 56000000000 * (1 / 32 : ℝ) ^ n * (1 + ‖k‖) := by
  have hpoly_le : ‖poly62 n k * ratG n k‖ ≤ 406000000 * ((n + 1 : ℕ) : ℝ) ^ 6 * (1 + ‖k‖) := by
    dsimp only [poly62]
    refine (norm_cubic_poly_mul_ratG_le hk
      (B0 := 167000000 * ((n + 1 : ℕ) : ℝ) ^ 6) (B1 := 172000000 * ((n + 1 : ℕ) : ℝ) ^ 6)
      (B2 := 60000000 * ((n + 1 : ℕ) : ℝ) ^ 6) (B3 := 7000000 * ((n + 1 : ℕ) : ℝ) ^ 6)
      ?_ ?_ ?_ ?_).trans_eq (by ring)
    · have hb := norm_nat_poly_le (c0 := -19584) (c1 := -508416) (c2 := -4932096)
        (c3 := -22446080) (c4 := -52019200) (c5 := -59637760) (c6 := -26869760)
        (B := 167000000) (d := 6) (by norm_num) (Or.inr (by norm_num)) (Or.inr (by norm_num))
        (by norm_num) n
      exact (le_of_eq (congrArg norm (by push_cast; ring))).trans hb
    · have hb := norm_nat_poly_le (c0 := -120576) (c1 := -2215424) (c2 := -15097856)
        (c3 := -47333376) (c4 := -68878336) (c5 := -37617664) (c6 := 0)
        (B := 172000000) (d := 6) (by norm_num) (Or.inr (by norm_num)) (Or.inl rfl)
        (by norm_num) n
      exact (le_of_eq (congrArg norm (by push_cast; ring))).trans hb
    · have hb := norm_nat_poly_le (c0 := -190464) (c1 := -2744320) (c2 := -13213696)
        (c3 := -25952256) (c4 := -17694720) (c5 := 0) (c6 := 0)
        (B := 60000000) (d := 6) (by norm_num) (Or.inl rfl) (Or.inl rfl)
        (by norm_num) n
      exact (le_of_eq (congrArg norm (by push_cast; ring))).trans hb
    · have hb := norm_nat_poly_le (c0 := -86016) (c1 := -991232) (c2 := -3080192)
        (c3 := -2752512) (c4 := 0) (c5 := 0) (c6 := 0)
        (B := 7000000) (d := 6) (by norm_num) (Or.inl rfl) (Or.inl rfl)
        (by norm_num) n
      exact (le_of_eq (congrArg norm (by push_cast; ring))).trans hb
  have hbeta_le : ‖betaPair (1 / 4) (k + (n : ℂ))‖ ≤ 1 :=
    norm_betaPair_le_one (by norm_num) (by norm_num)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [campbell2048PiG_def, mul_assoc (s62G n : ℂ), mul_assoc (s62G n : ℂ),
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |s62G n| * (‖poly62 n k * ratG n k‖ * ‖betaPair (1 / 4) (k + (n : ℂ))‖)
        ≤ ((1 / 30 : ℝ) * (1 / 64 : ℝ) ^ n) *
            ((406000000 * ((n + 1 : ℕ) : ℝ) ^ 6 * (1 + ‖k‖)) * 1) :=
          mul_le_mul (abs_s62G_le n)
            (mul_le_mul hpoly_le hbeta_le (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
    _ = ((1 / 30 : ℝ) * (1 / 64 : ℝ) ^ n) * (406000000 * ((n + 1 : ℕ) : ℝ) ^ 6 * (1 + ‖k‖)) := by
          ring
    _ ≤ ((1 / 30 : ℝ) * (1 / 64 : ℝ) ^ n) * (406000000 * (4096 * (2 : ℝ) ^ n) * (1 + ‖k‖)) := by
          gcongr; exact nat_pow_six_le n
    _ = (406000000 * 4096 / 30 : ℝ) * ((1 / 64 : ℝ) ^ n * (2 : ℝ) ^ n) * (1 + ‖k‖) := by ring
    _ ≤ 56000000000 * (1 / 32 : ℝ) ^ n * (1 + ‖k‖) := by
          rw [← mul_pow, show (1 / 64 : ℝ) * 2 = 1 / 32 by norm_num]
          gcongr; norm_num

/-- Campbell's hypergeometric evaluation of convergence rate $1/729$
(Section 6, lines 1216--1227): `campbell2048PiTerm` sums to $2048/\pi$. -/
theorem theorem_campbell_2048_div_pi :
    HasSum campbell2048PiTerm (2048 / Real.pi) := by
  refine hasSum_campbell_kernel (MF := 1790000000) (MG := 56000000000) (by norm_num) (by norm_num)
    campbell2048Pi_wz_halfPlane (fun {_} _ ↦ campbell2048PiF_zero _) ?_
    campbell2048PiG_norm_bound ?_ ?_
    (fun n ↦ by rw [campbell2048PiG_def, ratG_succ_one_half_eq_zero (by omega), mul_zero,
      zero_mul]) ?_ wzCompanionH_campbell2048Pi_eq
  · intro N hN k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have hrF : ‖ratF (m + 1) k‖ ≤ 1 / (((m + 1 : ℕ) : ℝ) + 1) :=
      norm_ratF_le_inv_shift (by omega) hk
    have hb : ‖betaPair (1 / 4) (k + ((m + 1 : ℕ) : ℂ))‖ ≤ 1 :=
      norm_betaPair_le_one (by norm_num) (by norm_num) (by simp; linarith)
    have hmR : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hsF_bd : |s62F (m + 1)| ≤ 13654 * ((m + 1 : ℕ) : ℝ) ^ 5 * (1 / 64 : ℝ) ^ m := by
      rw [s62F_succ_eq_mul_s62G, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_pow, abs_pow, abs_of_pos (by positivity : 0 < 4 * (m : ℝ) + 1),
        abs_of_pos (by positivity : 0 < 4 * (m : ℝ) + 3),
        abs_of_pos (by positivity : 0 < 2 * (m : ℝ) + 1)]
      have h1 : 4 * (m : ℝ) + 1 ≤ 4 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : 4 * (m : ℝ) + 3 ≤ 4 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h3 : 2 * (m : ℝ) + 1 ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc
        256 * (4 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 3) ^ 2 * (2 * (m : ℝ) + 1) * |s62G m|
            ≤ 256 * (4 * ((m + 1 : ℕ) : ℝ)) ^ 2 * (4 * ((m + 1 : ℕ) : ℝ)) ^ 2 *
                (2 * ((m + 1 : ℕ) : ℝ)) * ((1 / 30 : ℝ) * (1 / 64 : ℝ) ^ m) := by
              gcongr; exact abs_s62G_le m
        _ = (131072 / 30 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 5 * (1 / 64 : ℝ) ^ m := by ring
        _ ≤ 13654 * ((m + 1 : ℕ) : ℝ) ^ 5 * (1 / 64 : ℝ) ^ m := by
              gcongr; norm_num
    have hpow56 : ((m + 1 : ℕ) : ℝ) ^ 5 ≤ ((m + 1 : ℕ) : ℝ) ^ 6 :=
      pow_le_pow_right₀ hmR (by norm_num)
    rw [campbell2048PiF_succ, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |s62F (m + 1)| * ‖ratF (m + 1) k‖ * ‖betaPair (1 / 4) (k + ((m + 1 : ℕ) : ℂ))‖
          ≤ (13654 * ((m + 1 : ℕ) : ℝ) ^ 5 * (1 / 64 : ℝ) ^ m) * 1 * 1 := by
            gcongr
            exact hrF.trans ((div_le_one (by positivity)).mpr (by linarith))
      _ = 13654 * ((m + 1 : ℕ) : ℝ) ^ 5 * (1 / 64 : ℝ) ^ m := by ring
      _ ≤ 13654 * (4096 * (2 : ℝ) ^ m) * (1 / 64 : ℝ) ^ m := by
            gcongr; exact hpow56.trans (nat_pow_six_le m)
      _ ≤ 1790000000 * (1 / 32 : ℝ) ^ (m + 1) := by
            rw [pow_succ (1 / 32 : ℝ) m, show (13654 : ℝ) * (4096 * (2 : ℝ) ^ m) *
              (1 / 64 : ℝ) ^ m = 55926784 * ((2 : ℝ) ^ m * (1 / 64 : ℝ) ^ m) by ring,
              ← mul_pow, show (2 : ℝ) * (1 / 64 : ℝ) = 1 / 32 by norm_num]
            have : (0 : ℝ) ≤ (1 / 32 : ℝ) ^ m := by positivity
            linarith
  · intro n
    have heq : campbell2048PiG n =
        fun k ↦ ((s62G n : ℂ) * poly62 n k) * (ratG n k * betaPair (1 / 4) (k + (n : ℂ))) :=
      funext fun k ↦ by rw [campbell2048PiG_def]; ring
    rw [heq]
    refine ((differentiableOn_const _).mul ?_).mul
      (differentiableOn_ratG_mul_betaPair (by norm_num) (by norm_num) n)
    exact (((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)).add
      ((differentiableOn_const _).mul (differentiableOn_id.pow 2))).add
      ((differentiableOn_const _).mul (differentiableOn_id.pow 3))
  · intro n
    have heq : campbell2048PiG n =
        fun k ↦ ((s62G n : ℂ) * poly62 n k) * (ratG n k * betaPair (1 / 4) (k + (n : ℂ))) :=
      funext fun k ↦ by rw [campbell2048PiG_def]; ring
    rw [heq]
    refine ((continuousOn_const).mul ?_).mul
      (continuousOn_ratG_mul_betaPair (by norm_num) (by norm_num) n)
    exact (((continuousOn_const).add ((continuousOn_const).mul continuousOn_id)).add
      ((continuousOn_const).mul (continuousOn_id.pow 2))).add
      ((continuousOn_const).mul (continuousOn_id.pow 3))
  · rw [campbell2048PiG_def, Nat.cast_zero, add_zero, betaPair_quarter_half]
    have hs0 : (s62G 0 : ℂ) = -1 / 30 := by simp [s62G]; norm_num
    have hp0 : poly62 0 (1 / 2) = -138240 := by dsimp only [poly62]; norm_num
    have hr0 : ratG 0 (1 / 2) = 4 / 9 := by rw [ratG_zero]; norm_num
    rw [hs0, hp0, hr0]; push_cast; ring

end Campbell2048Pi

end Papers.arxiv_2509_05897
