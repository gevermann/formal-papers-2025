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
# Campbell's Hypergeometric Evaluation for $2048/\pi^2$ (Section 6, Identity 6.1)

Formalization of the $2048/\pi^2$ series of convergence rate $1/729$ from Section 6 of John M.
Campbell's paper *$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera*
(`arXiv:2509.05897`, lines 1189--1208 of `qRamanujanV267.tex`):

1. **Hypergeometric summand (`campbell2048PiSqTerm`)**:
   $\left(\frac{1}{729}\right)^n \left[\begin{smallmatrix} 1/4^3, 1/2^3, 3/4^3 \\
   1^5, 4/3^2, 5/3^2 \end{smallmatrix}\right]_n (372736 n^6 + 815616 n^5 + 682752 n^4 +
   275168 n^3 + 55536 n^2 + 5310 n + 207)$ and its `Hypergeometric.generalizedCoeff` bridge.
2. **`EKHAD`-normalization from `hypergeomGenOne (1 / 2) 1`**:
   recurrence polynomials `campbell2048PiSqP1`, `campbell2048PiSqP2`, prefactor identity
   `campbell2048PiSqF_eq_mul_ekhadNormalizeF`, and discrete normalization
   `isWZPair_ekhadNormalize_campbell2048PiSq`.
3. **Analytic WZ pair and Carlson evaluation**:
   `campbell2048PiSqF`, `campbell2048PiSqG`, `campbell2048PiSq_wz_halfPlane`,
   `isWZPair_campbell2048PiSq`, `wzCompanionH_campbell2048PiSq_eq`, and
   `theorem_campbell_2048_div_pi_sq`.

## Main declarations

* `Papers.arxiv_2509_05897.campbell2048PiSqTerm`,
  `Papers.arxiv_2509_05897.campbell2048PiSqTerm_def`,
  `Papers.arxiv_2509_05897.campbell2048PiSqTerm_eq_generalizedCoeff`: series summand and `₉F₈`
  representation.
* `Papers.arxiv_2509_05897.campbell2048PiSqF`, `Papers.arxiv_2509_05897.campbell2048PiSqG`,
  `Papers.arxiv_2509_05897.campbell2048PiSqP1`, `Papers.arxiv_2509_05897.campbell2048PiSqP2`,
  `Papers.arxiv_2509_05897.campbell2048PiSqF_eq_mul_ekhadNormalizeF`,
  `Papers.arxiv_2509_05897.campbell2048PiSq_wz_halfPlane`,
  `Papers.arxiv_2509_05897.isWZPair_campbell2048PiSq`,
  `Papers.arxiv_2509_05897.isWZPair_ekhadNormalize_campbell2048PiSq`,
  `Papers.arxiv_2509_05897.wzCompanionH_campbell2048PiSq_eq`,
  `Papers.arxiv_2509_05897.theorem_campbell_2048_div_pi_sq`: Identity 6.1 ($2048/\pi^2$).

## Source correspondence

* Section 6 (lines 1189--1208): `campbell2048PiSqTerm`, `campbell2048PiSqF`,
  `campbell2048PiSqG`, `isWZPair_campbell2048PiSq`, `wzCompanionH_campbell2048PiSq_eq`,
  `theorem_campbell_2048_div_pi_sq`.

## Formalization Notes

None for lines 1189--1208 of Section 6.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Polynomial Set Topology

/-! ### Identity 6.1: $2048/\pi^2$ evaluation of convergence rate $1/729$ -/

section Campbell2048PiSq

private noncomputable def campbell2048Base (n : ℕ) : ℝ :=
  (1 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
      (ascPochhammer ℝ n).eval (1 / 2) ^ 3 * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
    ((ascPochhammer ℝ n).eval 1 ^ 5 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
      (ascPochhammer ℝ n).eval (5 / 3) ^ 2))

/-- Summand $\left(\frac{1}{729}\right)^n
\left[\begin{smallmatrix} 1/4, 1/4, 1/4, 1/2, 1/2, 1/2, 3/4, 3/4, 3/4 \\
1, 1, 1, 1, 1, 4/3, 4/3, 5/3, 5/3 \end{smallmatrix}\right]_n
(372736 n^6 + 815616 n^5 + 682752 n^4 + 275168 n^3 + 55536 n^2 + 5310 n + 207)$
of Campbell's $2048/\pi^2$ series (Section 6, lines 1196--1208). -/
noncomputable def campbell2048PiSqTerm (n : ℕ) : ℝ :=
  campbell2048Base n * (372736 * (n : ℝ) ^ 6 + 815616 * (n : ℝ) ^ 5 + 682752 * (n : ℝ) ^ 4 +
    275168 * (n : ℝ) ^ 3 + 55536 * (n : ℝ) ^ 2 + 5310 * (n : ℝ) + 207)

/-- Definitional expansion of `campbell2048PiSqTerm`. -/
theorem campbell2048PiSqTerm_def (n : ℕ) :
    campbell2048PiSqTerm n = (1 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
        (ascPochhammer ℝ n).eval (1 / 2) ^ 3 * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
      ((ascPochhammer ℝ n).eval 1 ^ 5 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
        (ascPochhammer ℝ n).eval (5 / 3) ^ 2)) *
      (372736 * (n : ℝ) ^ 6 + 815616 * (n : ℝ) ^ 5 + 682752 * (n : ℝ) ^ 4 +
        275168 * (n : ℝ) ^ 3 + 55536 * (n : ℝ) ^ 2 + 5310 * (n : ℝ) + 207) := by rfl

/-- Representation of `campbell2048PiSqTerm` via `Hypergeometric.generalizedCoeff` (`₉F₈`). -/
theorem campbell2048PiSqTerm_eq_generalizedCoeff (n : ℕ) :
    campbell2048PiSqTerm n =
      Hypergeometric.generalizedCoeff
        ![(1 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 2, 1 / 2, 1 / 2, 3 / 4, 3 / 4, 3 / 4]
        ![(1 : ℝ), 1, 1, 1, 4 / 3, 4 / 3, 5 / 3, 5 / 3] (1 / 729) n *
        (372736 * (n : ℝ) ^ 6 + 815616 * (n : ℝ) ^ 5 + 682752 * (n : ℝ) ^ 4 +
          275168 * (n : ℝ) ^ 3 + 55536 * (n : ℝ) ^ 2 + 5310 * (n : ℝ) + 207) := by
  rw [campbell2048PiSqTerm_def, Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    ascPochhammer_eval_one, mul_one]; ring

private noncomputable def s61Scalar (n : ℕ) : ℝ :=
  -16384 * (1 / 64 : ℝ) ^ n *
    ((ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval 1) ^ 3

private noncomputable def poly61 (n : ℕ) (k : ℂ) : ℂ :=
  ((-13 / 1024 - 29 / 128 * (n : ℂ) - 199 / 128 * (n : ℂ) ^ 2 - 125 / 32 * (n : ℂ) ^ 3 -
      205 / 64 * (n : ℂ) ^ 4) +
    (-31 / 512 - 221 / 256 * (n : ℂ) - 477 / 128 * (n : ℂ) ^ 2 - 287 / 64 * (n : ℂ) ^ 3) * k +
    (-23 / 256 - 63 / 64 * (n : ℂ) - 135 / 64 * (n : ℂ) ^ 2) * k ^ 2 +
    (-5 / 128 - 21 / 64 * (n : ℂ)) * k ^ 3)

/-- Pole-free complex-`k` WZ `F`-function for Identity 6.1 (`2048/\pi^2`). -/
noncomputable def campbell2048PiSqF (n : ℕ) (k : ℂ) : ℂ :=
  if n = 0 then 0
  else (s61Scalar n : ℂ) * (n : ℂ) ^ 3 * ratF n k * betaPair (1 / 2) (k + (n : ℂ))

/-- Pole-free complex-`k` WZ `G`-function for Identity 6.1 (`2048/\pi^2`). -/
noncomputable def campbell2048PiSqG (n : ℕ) (k : ℂ) : ℂ :=
  (s61Scalar n : ℂ) * poly61 n k * ratG n k * betaPair (1 / 2) (k + (n : ℂ))

/-- Definitional expansion of `campbell2048PiSqF` at `n = 0`. -/
@[simp]
theorem campbell2048PiSqF_zero (k : ℂ) : campbell2048PiSqF 0 k = 0 := by simp [campbell2048PiSqF]

private lemma campbell2048PiSqF_succ (n : ℕ) (k : ℂ) :
    campbell2048PiSqF (n + 1) k =
      (s61Scalar (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 3 *
        ratF (n + 1) k * betaPair (1 / 2) (k + ((n + 1 : ℕ) : ℂ)) := by
  simp [campbell2048PiSqF]

private lemma campbell2048PiSqG_def (n : ℕ) (k : ℂ) :
    campbell2048PiSqG n k =
      (s61Scalar n : ℂ) * poly61 n k * ratG n k * betaPair (1 / 2) (k + (n : ℂ)) := by rfl

/-- First `EKHAD` recurrence polynomial for `hypergeomGenOne (1 / 2) 1`. -/
def campbell2048PiSqP1 (n : ℕ) : ℂ :=
  (4 * (n : ℂ) - 1) * (4 * (n : ℂ) + 1) * (2 * (n : ℂ) + 1) ^ 3

/-- Second `EKHAD` recurrence polynomial for `hypergeomGenOne (1 / 2) 1`. -/
def campbell2048PiSqP2 (n : ℕ) : ℂ :=
  -2048 * (n : ℂ) ^ 3 * ((n : ℂ) + 1) ^ 2

private lemma s61Scalar_succ (n : ℕ) :
    s61Scalar (n + 1) =
      s61Scalar n * ((2 * (n : ℝ) + 1) ^ 3 / (512 * ((n : ℝ) + 1) ^ 3)) := by
  rw [s61Scalar, s61Scalar, pow_succ, pochR_succ n (1 / 2), pochR_succ n 1]
  field_simp [pochR_ne_zero n zero_lt_one, show ((n : ℝ) + 1) ≠ 0 by positivity]; ring

private lemma abs_s61Scalar_le (n : ℕ) : |s61Scalar n| ≤ 16384 * (1 / 64 : ℝ) ^ n := by
  rw [s61Scalar, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by positivity),
    abs_pow, abs_of_nonneg (div_nonneg (pochR_nonneg_of_nonneg n (by norm_num))
      (pochR_nonneg_of_nonneg n zero_le_one))]
  have hp3 : ((ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval 1) ^ 3 ≤ 1 := by
    have hle := (div_le_one (ascPochhammer_pos n 1 zero_lt_one)).mpr
      (poch_le_one_of_pos_le_one (a := 1 / 2) (by norm_num) (by norm_num) n)
    simpa using pow_le_pow_left₀ (div_nonneg (pochR_nonneg_of_nonneg n (by norm_num))
      (pochR_nonneg_of_nonneg n zero_le_one)) hle 3
  exact (mul_le_mul_of_nonneg_left hp3 (by positivity)).trans_eq (mul_one _)

private lemma campbell2048PiSqF_eq_hypergeomGenOne {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    campbell2048PiSqF n (m : ℂ) =
      (-32768 * (1 / 16 : ℂ) ^ n *
          (((ascPochhammer ℂ n).eval (-1 / 4) * (ascPochhammer ℂ n).eval (1 / 4) *
              (ascPochhammer ℂ n).eval (1 / 2) ^ 3) / (ascPochhammer ℂ n).eval 1 ^ 5)) *
        (n : ℂ) ^ 3 * hypergeomGenOne (1 / 2) 1 n m := by
  have h4n : (4 * (n : ℝ) - 1) ≠ 0 := by rcases n with _ | k <;> [norm_num; (push_cast; linarith)]
  have hR : s61Scalar n =
      (-32768 * (1 / 16 : ℝ) ^ n *
        (((ascPochhammer ℝ n).eval (-1 / 4) * (ascPochhammer ℝ n).eval (1 / 4) *
            (ascPochhammer ℝ n).eval (1 / 2) ^ 3) / (ascPochhammer ℝ n).eval 1 ^ 5)) *
        ((1 / 2 : ℝ) * ((ascPochhammer ℝ n).eval 1 ^ 2 /
          (ascPochhammer ℝ (2 * n)).eval (3 / 2 - 2 * (n : ℝ)))) := by
    rw [s61Scalar, poch_neg_quarter_eq n, poch_three_sub_two_mul n,
      show (1 / 16 : ℝ) ^ n = (1 / 64 : ℝ) ^ n * (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hp1 : (ascPochhammer ℝ n).eval 1 ≠ 0 := pochR_ne_zero n zero_lt_one
    have hp14 : (ascPochhammer ℝ n).eval (1 / 4) ≠ 0 := pochR_ne_zero n (by norm_num)
    have hp34 : (ascPochhammer ℝ n).eval (3 / 4) ≠ 0 := pochR_ne_zero n (by norm_num)
    field_simp [h4n, h4ne, hp1, hp14, hp34]; ring
  set pre : ℂ := -32768 * (1 / 16 : ℂ) ^ n *
    (((ascPochhammer ℂ n).eval (-1 / 4) * (ascPochhammer ℂ n).eval (1 / 4) *
        (ascPochhammer ℂ n).eval (1 / 2) ^ 3) / (ascPochhammer ℂ n).eval 1 ^ 5)
  have hpre : (s61Scalar n : ℂ) =
      pre * ((1 / 2 : ℂ) * ((ascPochhammer ℂ n).eval 1 ^ 2 /
        (ascPochhammer ℂ (2 * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)))) := by
    have hC := congrArg Complex.ofReal hR
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      ← pochC_ofReal] at hC
    exact hC
  have hrf := ratF_mul_betaPair_natCast (α := 1 / 2) (by norm_num) (by norm_num) hn m
  rw [show (((1 / 2 : ℝ) : ℂ)) = 1 / 2 by norm_num] at hrf
  rw [show campbell2048PiSqF n (m : ℂ) =
      (s61Scalar n : ℂ) * (n : ℂ) ^ 3 * ratF n (m : ℂ) * betaPair (1 / 2) ((m : ℂ) + (n : ℂ))
      by simp [campbell2048PiSqF, Nat.ne_of_gt hn], hpre]
  calc
    pre * ((1 / 2 : ℂ) * ((ascPochhammer ℂ n).eval 1 ^ 2 /
        (ascPochhammer ℂ (2 * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)))) * (n : ℂ) ^ 3 *
        ratF n (m : ℂ) * betaPair (1 / 2) ((m : ℂ) + (n : ℂ))
        = pre * (n : ℂ) ^ 3 * (((1 / 2 : ℂ) * ((ascPochhammer ℂ n).eval 1 ^ 2 /
            (ascPochhammer ℂ (2 * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)))) *
            ratF n (m : ℂ) * betaPair (1 / 2) ((m : ℂ) + (n : ℂ))) := by ring
    _ = pre * (n : ℂ) ^ 3 * hypergeomGenOne (1 / 2) 1 n m := by rw [hrf]

/-- For all $n \ge 1$ and $k \in \mathbb{N}$, `campbell2048PiSqF n k` agrees with
$-16 \cdot \mathrm{ekhadNormalizeF}$ applied to `hypergeomGenOne (1/2) 1`. -/
theorem campbell2048PiSqF_eq_mul_ekhadNormalizeF {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    campbell2048PiSqF n (k : ℂ) =
      (-16 : ℂ) * ekhadNormalizeF campbell2048PiSqP1 campbell2048PiSqP2
        (hypergeomGenOne (1 / 2) 1) n k := by
  let A : ℕ → ℝ := fun m ↦
    -32768 * (1 / 16 : ℝ) ^ m *
      (((ascPochhammer ℝ m).eval (-1 / 4) * (ascPochhammer ℝ m).eval (1 / 4) *
          (ascPochhammer ℝ m).eval (1 / 2) ^ 3) / (ascPochhammer ℝ m).eval 1 ^ 5) * (m : ℝ) ^ 3
  have hpre : (-16 : ℂ) * ((-1 : ℂ) ^ n *
        (∏ i ∈ Finset.Ico 1 n, campbell2048PiSqP1 i / campbell2048PiSqP2 i)) = (A n : ℂ) := by
    refine ekhad_prefactor_ind (A := A) ?_ (fun m hm ↦ ?_) hn
    · dsimp only [A]; simp; norm_num
    · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hR : A (m + 1) = A m * (-1) *
          (((4 * (m : ℝ) - 1) * (4 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 3) /
            (-2048 * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 2)) := by
        dsimp only [A]
        rw [pow_succ, pochR_succ m (-1 / 4), pochR_succ m (1 / 4), pochR_succ m (1 / 2),
          pochR_succ m 1]
        field_simp [pochR_ne_zero m zero_lt_one, show (m : ℝ) ≠ 0 by positivity,
          show ((m : ℝ) + 1) ≠ 0 by positivity, show 4 * (m : ℝ) - 1 ≠ 0 by linarith,
          show 4 * (m : ℝ) + 1 ≠ 0 by positivity, show 2 * (m : ℝ) + 1 ≠ 0 by positivity]
        push_cast; ring
      rw [campbell2048PiSqP1, campbell2048PiSqP2]
      simpa [Complex.ofReal_mul, Complex.ofReal_div] using congrArg Complex.ofReal hR
  rw [campbell2048PiSqF_eq_hypergeomGenOne hn k, ekhadNormalizeF_def]
  have hAC : (A n : ℂ) =
      (-32768 * (1 / 16 : ℂ) ^ n *
          (((ascPochhammer ℂ n).eval (-1 / 4) * (ascPochhammer ℂ n).eval (1 / 4) *
              (ascPochhammer ℂ n).eval (1 / 2) ^ 3) / (ascPochhammer ℂ n).eval 1 ^ 5)) *
        (n : ℂ) ^ 3 := by
    dsimp only [A]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast, ← pochC_ofReal]
  rw [← hAC, ← hpre]; ring

/-- Analytic WZ difference equation for `(campbell2048PiSqF, campbell2048PiSqG)` on
`{k : ℂ | 0 ≤ k.re}`. -/
theorem campbell2048PiSq_wz_halfPlane (n : ℕ) {k : ℂ} (hk : 0 ≤ k.re) :
    campbell2048PiSqF (n + 1) k - campbell2048PiSqF n k =
      campbell2048PiSqG n (k + 1) - campbell2048PiSqG n k := by
  have hk_ne : ∀ r : ℝ, 0 < r → k + (r : ℂ) ≠ 0 := fun r hr h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  cases n with
  | zero =>
    rw [campbell2048PiSqF_zero, sub_zero, campbell2048PiSqF_succ, campbell2048PiSqG_def,
      campbell2048PiSqG_def]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, add_zero]
    have hs1 : (s61Scalar 1 : ℂ) = (s61Scalar 0 : ℂ) * (1 / 512 : ℂ) := by
      have hR := s61Scalar_succ 0; norm_num at hR
      simpa [Complex.ofReal_mul] using congrArg Complex.ofReal hR
    have hrF1 : ratF 1 k = (k + 1 / 2) / (k + 2) ^ 2 := ratF_one k
    have hrG0 : ratG 0 k = 1 / (k + 1) ^ 2 := ratG_zero k
    have hrG01 : ratG 0 (k + 1) = 1 / (k + 2) ^ 2 := by rw [ratG_zero]; ring
    have hb0 : betaPair (1 / 2) (k + 1) =
        ((k + 1 / 2) ^ 2 / (k + 1) ^ 2) * betaPair (1 / 2) k := by
      have h := betaPair_add_one (α := 1 / 2) (by norm_num) (by norm_num) hk
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at h
      simpa [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, sq] using h
    rw [hs1, hrF1, hrG0, hrG01, hb0]
    dsimp only [poly61]
    field_simp [show k + 1 ≠ 0 by simpa using hk_ne 1 zero_lt_one,
      show k + 2 ≠ 0 by simpa using hk_ne 2 two_pos]
    ring
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := by omega
    have hs_succ : (s61Scalar (n + 1) : ℂ) =
        (s61Scalar n : ℂ) * ((2 * (n : ℂ) + 1) ^ 3 / (512 * ((n : ℂ) + 1) ^ 3)) := by
      simpa [Complex.ofReal_mul, Complex.ofReal_div] using
        congrArg Complex.ofReal (s61Scalar_succ n)
    obtain ⟨C, hFn_c, hFn1_c, hGn_c, hGn1_c⟩ :=
      ratF_beta_wz_common (α := 1 / 2) (by norm_num) (by norm_num) hn hk
    rw [show (((1 / 2 : ℝ) : ℂ)) = 1 / 2 by norm_num,
      show (((1 - 1 / 2 : ℝ) : ℂ)) = 1 / 2 by norm_num] at hFn1_c hGn1_c
    have hkn1 : k + (n : ℂ) + 1 ≠ 0 := by
      simpa [add_assoc] using hk_ne ((n : ℝ) + 1) (by positivity)
    have hk2n1 : k + 2 * (n : ℂ) + 1 ≠ 0 := by
      rw [show k + 2 * (n : ℂ) + 1 = k + ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring]
      exact hk_ne _ (by positivity)
    have hk2n2 : k + 2 * (n : ℂ) + 2 ≠ 0 := by
      rw [show k + 2 * (n : ℂ) + 2 = k + ((2 * (n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring]
      exact hk_ne _ (by positivity)
    rw [campbell2048PiSqF_succ n k, show campbell2048PiSqF n k =
        (s61Scalar n : ℂ) * (n : ℂ) ^ 3 * ratF n k * betaPair (1 / 2) (k + (n : ℂ)) by
      simp [campbell2048PiSqF, Nat.ne_of_gt hn], campbell2048PiSqG_def, campbell2048PiSqG_def]
    simp only [mul_assoc, hFn_c, hFn1_c, hGn_c, hGn1_c, hs_succ]
    rw [show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl]
    dsimp only [poly61]; field_simp [hkn1, hk2n1, hk2n2]; ring

/-- Discrete WZ pair `(campbell2048PiSqF, campbell2048PiSqG)` on `ℕ × ℕ`. -/
theorem isWZPair_campbell2048PiSq :
    IsWZPair (fun n k ↦ campbell2048PiSqF n (k : ℂ))
      (fun n k ↦ campbell2048PiSqG n (k : ℂ)) :=
  (isWZPair_iff (fun n k ↦ campbell2048PiSqF n (k : ℂ))
    (fun n k ↦ campbell2048PiSqG n (k : ℂ))).mpr fun n k ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using
        campbell2048PiSq_wz_halfPlane n (k := (k : ℂ)) (by simp)

/-- The `EKHAD`-normalized pair built from `hypergeomGenOne (1 / 2) 1` satisfies the WZ
difference equation for all $n \ge 1$ and $k \in \mathbb{N}$. -/
theorem isWZPair_ekhadNormalize_campbell2048PiSq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF campbell2048PiSqP1 campbell2048PiSqP2
        (hypergeomGenOne (1 / 2) 1) (n + 1) k -
      ekhadNormalizeF campbell2048PiSqP1 campbell2048PiSqP2
        (hypergeomGenOne (1 / 2) 1) n k =
    ekhadNormalizeG campbell2048PiSqP1 campbell2048PiSqP2
        (fun m j ↦ (-1 / 16 : ℂ) * campbell2048PiSqG m j /
          ((-1 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.Ico 1 m,
            campbell2048PiSqP1 i / campbell2048PiSqP2 i)) * campbell2048PiSqP2 m) n (k + 1) -
      ekhadNormalizeG campbell2048PiSqP1 campbell2048PiSqP2
        (fun m j ↦ (-1 / 16 : ℂ) * campbell2048PiSqG m j /
          ((-1 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.Ico 1 m,
            campbell2048PiSqP1 i / campbell2048PiSqP2 i)) * campbell2048PiSqP2 m) n k := by
  have hp2 : ∀ m : ℕ, 1 ≤ m → campbell2048PiSqP2 m ≠ 0 := fun m hm ↦ by
    rw [campbell2048PiSqP2]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))))
      (pow_ne_zero 2 (by exact_mod_cast (show m + 1 ≠ 0 by omega)))
  have hp1 : ∀ m : ℕ, 1 ≤ m → campbell2048PiSqP1 m ≠ 0 := fun m hm ↦ by
    rw [campbell2048PiSqP1]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero 3 ?_)
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hwz : ∀ m j : ℕ, campbell2048PiSqF (m + 1) (j : ℂ) - campbell2048PiSqF m (j : ℂ) =
      campbell2048PiSqG m ((j + 1 : ℕ) : ℂ) - campbell2048PiSqG m (j : ℂ) :=
    fun m j ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using
        campbell2048PiSq_wz_halfPlane m (k := (j : ℂ)) (by simp)
  simpa [show (-16 : ℂ)⁻¹ = (-1 / 16 : ℂ) by norm_num] using
    isWZPair_ekhadNormalize_of_scale
      (F := fun m j ↦ campbell2048PiSqF m (j : ℂ))
      (G := fun m j ↦ campbell2048PiSqG m (j : ℂ))
      (c := (-16 : ℂ)) (by norm_num) hp1 hp2
      (fun j k hj ↦ campbell2048PiSqF_eq_mul_ekhadNormalizeF hj k) hwz hn k

/-- Companion diagonal evaluation $H(n, 0) = \text{campbell2048PiSqTerm}(n)$ for Identity 6.1. -/
theorem wzCompanionH_campbell2048PiSq_eq (n : ℕ) :
    wzCompanionH (fun m k ↦ campbell2048PiSqF m (k : ℂ))
        (fun m k ↦ campbell2048PiSqG m (k : ℂ)) n 0 =
      (campbell2048PiSqTerm n : ℂ) := by
  have hbeta1 : betaPair (1 / 2) ((n : ℂ) + ((n + 1 : ℕ) : ℂ)) =
      ((((ascPochhammer ℝ (2 * n)).eval (1 / 2) * (2 * (n : ℝ) + 1 / 2)) ^ 2 /
        ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1)) ^ 2 : ℝ) : ℂ) := by
    rw [show (n : ℂ) + ((n + 1 : ℕ) : ℂ) = (((2 * n + 1 : ℕ) : ℂ)) by push_cast; ring,
      betaPair_natCast (by norm_num) (by norm_num) (2 * n + 1),
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← sq, pochR_succ (2 * n) (1 / 2),
      pochR_succ (2 * n) 1]
    push_cast; congr 3 <;> ring
  have hbeta0 : betaPair (1 / 2) ((n : ℂ) + (n : ℂ)) =
      (((ascPochhammer ℝ (2 * n)).eval (1 / 2) ^ 2 /
        (ascPochhammer ℝ (2 * n)).eval 1 ^ 2 : ℝ) : ℂ) := by
    rw [show (n : ℂ) + (n : ℂ) = (((2 * n : ℕ) : ℂ)) by push_cast; ring,
      betaPair_natCast (by norm_num) (by norm_num) (2 * n),
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← sq]
  have hs61_base : s61Scalar n * (ascPochhammer ℝ (2 * n)).eval (1 / 2) ^ 3 /
      (ascPochhammer ℝ (3 * n + 2)).eval 1 ^ 2 = -4096 * campbell2048Base n := by
    rw [s61Scalar, poch_half_two_mul n, poch_three_mul_add_two n]
    have hp729 : (1 / 729 : ℝ) ^ n = 1 / ((27 : ℝ) ^ n) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hp64 : (1 / 64 : ℝ) ^ n = 1 / ((4 : ℝ) ^ n) ^ 3 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    dsimp only [campbell2048Base]; rw [hp729, hp64]
    field_simp [pochR_ne_zero n zero_lt_one, pochR_ne_zero n (by norm_num : (0 : ℝ) < 1 / 2),
      pochR_ne_zero n (by norm_num : (0 : ℝ) < 4 / 3),
      pochR_ne_zero n (by norm_num : (0 : ℝ) < 5 / 3),
      show ((4 : ℝ) ^ n) ≠ 0 by positivity, show ((27 : ℝ) ^ n) ≠ 0 by positivity]
    ring
  have hp2n : (ascPochhammer ℝ (2 * n)).eval 1 ≠ 0 := pochR_ne_zero (2 * n) zero_lt_one
  have hp3n : (ascPochhammer ℝ (3 * n + 2)).eval 1 ≠ 0 := pochR_ne_zero (3 * n + 2) zero_lt_one
  have hF_diag : campbell2048PiSqF (n + 1) (n : ℂ) =
      ((-(2 * (n : ℝ) + 1) ^ 3 * (4 * (n : ℝ) + 1) ^ 3 * campbell2048Base n : ℝ) : ℂ) := by
    have hsR : s61Scalar (n + 1) * ((n : ℝ) + 1) ^ 3 *
        (((ascPochhammer ℝ (2 * n)).eval (1 / 2) * (2 * (n : ℝ) + 1 / 2)) /
          ((ascPochhammer ℝ (3 * n + 2)).eval 1 /
            ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1))) ^ 2) *
        (((ascPochhammer ℝ (2 * n)).eval (1 / 2) * (2 * (n : ℝ) + 1 / 2)) ^ 2 /
          ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1)) ^ 2) =
        -(2 * (n : ℝ) + 1) ^ 3 * (4 * (n : ℝ) + 1) ^ 3 * campbell2048Base n := by
      rw [s61Scalar_succ]
      have hfac : s61Scalar n * ((2 * (n : ℝ) + 1) ^ 3 / (512 * ((n : ℝ) + 1) ^ 3)) *
          ((n : ℝ) + 1) ^ 3 *
          (((ascPochhammer ℝ (2 * n)).eval (1 / 2) * (2 * (n : ℝ) + 1 / 2)) /
            ((ascPochhammer ℝ (3 * n + 2)).eval 1 /
              ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1))) ^ 2) *
          (((ascPochhammer ℝ (2 * n)).eval (1 / 2) * (2 * (n : ℝ) + 1 / 2)) ^ 2 /
            ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1)) ^ 2) =
          (s61Scalar n * (ascPochhammer ℝ (2 * n)).eval (1 / 2) ^ 3 /
            (ascPochhammer ℝ (3 * n + 2)).eval 1 ^ 2) *
            ((2 * (n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 1 / 2) ^ 3 / 512) := by
        field_simp [hp2n, hp3n, show (2 * (n : ℝ) + 1) ≠ 0 by positivity,
          show ((n : ℝ) + 1) ≠ 0 by positivity]
      rw [hfac, hs61_base]; ring
    rw [campbell2048PiSqF_succ, ratF_succ_diag_mul_eq, hbeta1]
    have hC := congrArg Complex.ofReal hsR
    simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_natCast] using hC
  have hG_diag : campbell2048PiSqG n (n : ℂ) =
      ((-16384 * ((-13 / 1024 - 29 / 128 * (n : ℝ) - 199 / 128 * (n : ℝ) ^ 2 -
            125 / 32 * (n : ℝ) ^ 3 - 205 / 64 * (n : ℝ) ^ 4) +
          (-31 / 512 - 221 / 256 * (n : ℝ) - 477 / 128 * (n : ℝ) ^ 2 -
            287 / 64 * (n : ℝ) ^ 3) * (n : ℝ) +
          (-23 / 256 - 63 / 64 * (n : ℝ) - 135 / 64 * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 +
          (-5 / 128 - 21 / 64 * (n : ℝ)) * (n : ℝ) ^ 3) * (3 * (n : ℝ) + 2) ^ 2 / 4 *
          campbell2048Base n : ℝ) : ℂ) := by
    set PR : ℝ := (-13 / 1024 - 29 / 128 * (n : ℝ) - 199 / 128 * (n : ℝ) ^ 2 -
          125 / 32 * (n : ℝ) ^ 3 - 205 / 64 * (n : ℝ) ^ 4) +
        (-31 / 512 - 221 / 256 * (n : ℝ) - 477 / 128 * (n : ℝ) ^ 2 -
          287 / 64 * (n : ℝ) ^ 3) * (n : ℝ) +
        (-23 / 256 - 63 / 64 * (n : ℝ) - 135 / 64 * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 +
        (-5 / 128 - 21 / 64 * (n : ℝ)) * (n : ℝ) ^ 3
    have hpoly_real : poly61 n (n : ℂ) = (PR : ℂ) := by dsimp only [poly61, PR]; push_cast; ring
    have hsR : s61Scalar n * PR * ((ascPochhammer ℝ (2 * n)).eval (1 / 2) /
          ((ascPochhammer ℝ (3 * n + 2)).eval 1 /
            ((ascPochhammer ℝ (2 * n)).eval 1 * (3 * (n : ℝ) + 2))) ^ 2) *
        ((ascPochhammer ℝ (2 * n)).eval (1 / 2) ^ 2 / (ascPochhammer ℝ (2 * n)).eval 1 ^ 2) =
        -16384 * PR * (3 * (n : ℝ) + 2) ^ 2 / 4 * campbell2048Base n := by
      have hfac : s61Scalar n * PR * ((ascPochhammer ℝ (2 * n)).eval (1 / 2) /
            ((ascPochhammer ℝ (3 * n + 2)).eval 1 /
              ((ascPochhammer ℝ (2 * n)).eval 1 * (3 * (n : ℝ) + 2))) ^ 2) *
          ((ascPochhammer ℝ (2 * n)).eval (1 / 2) ^ 2 / (ascPochhammer ℝ (2 * n)).eval 1 ^ 2) =
          (s61Scalar n * (ascPochhammer ℝ (2 * n)).eval (1 / 2) ^ 3 /
            (ascPochhammer ℝ (3 * n + 2)).eval 1 ^ 2) * (PR * (3 * (n : ℝ) + 2) ^ 2) := by
        field_simp [hp2n, hp3n, show (3 * (n : ℝ) + 2) ≠ 0 by positivity]
      rw [hfac, hs61_base]; ring
    rw [campbell2048PiSqG_def, ratG_diag_mul_eq, hbeta0, hpoly_real]
    simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, PR] using
      congrArg Complex.ofReal hsR
  rw [wzCompanionH_def, add_zero, hF_diag, hG_diag, ← Complex.ofReal_add]
  congr 1; rw [campbell2048PiSqTerm]; ring

private lemma campbell2048PiSqG_norm_bound (n : ℕ) {k : ℂ} (hk : 0 ≤ k.re) :
    ‖campbell2048PiSqG n k‖ ≤ 25165824 * (1 / 32 : ℝ) ^ n * (1 + ‖k‖) := by
  have hpoly_le : ‖poly61 n k * ratG n k‖ ≤ 24 * ((n + 1 : ℕ) : ℝ) ^ 4 * (1 + ‖k‖) := by
    dsimp only [poly61]
    refine (norm_cubic_poly_mul_ratG_le hk
      (B0 := 9 * ((n + 1 : ℕ) : ℝ) ^ 4) (B1 := 10 * ((n + 1 : ℕ) : ℝ) ^ 4)
      (B2 := 4 * ((n + 1 : ℕ) : ℝ) ^ 4) (B3 := 1 * ((n + 1 : ℕ) : ℝ) ^ 4)
      ?_ ?_ ?_ ?_).trans_eq (by ring)
    · have hb := norm_nat_poly_le (c0 := -13 / 1024) (c1 := -29 / 128) (c2 := -199 / 128)
        (c3 := -125 / 32) (c4 := -205 / 64) (c5 := 0) (c6 := 0) (B := 9) (d := 4)
        (by norm_num) (Or.inl rfl) (Or.inl rfl) (by norm_num) n
      exact (le_of_eq (congrArg norm (by push_cast; ring))).trans hb
    · have hb := norm_nat_poly_le (c0 := -31 / 512) (c1 := -221 / 256) (c2 := -477 / 128)
        (c3 := -287 / 64) (c4 := 0) (c5 := 0) (c6 := 0) (B := 10) (d := 4)
        (by norm_num) (Or.inl rfl) (Or.inl rfl) (by norm_num) n
      exact (le_of_eq (congrArg norm (by push_cast; ring))).trans hb
    · have hb := norm_nat_poly_le (c0 := -23 / 256) (c1 := -63 / 64) (c2 := -135 / 64)
        (c3 := 0) (c4 := 0) (c5 := 0) (c6 := 0) (B := 4) (d := 4)
        (by norm_num) (Or.inl rfl) (Or.inl rfl) (by norm_num) n
      exact (le_of_eq (congrArg norm (by push_cast; ring))).trans hb
    · have hb := norm_nat_poly_le (c0 := -5 / 128) (c1 := -21 / 64) (c2 := 0) (c3 := 0)
        (c4 := 0) (c5 := 0) (c6 := 0) (B := 1) (d := 4)
        (by norm_num) (Or.inl rfl) (Or.inl rfl) (by norm_num) n
      exact (le_of_eq (congrArg norm (by push_cast; ring))).trans hb
  have hbeta_le : ‖betaPair (1 / 2) (k + (n : ℂ))‖ ≤ 1 :=
    norm_betaPair_le_one (by norm_num) (by norm_num)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [campbell2048PiSqG_def, mul_assoc (s61Scalar n : ℂ), mul_assoc (s61Scalar n : ℂ),
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hn4 := nat_pow_four_le n
  calc
    |s61Scalar n| * (‖poly61 n k * ratG n k‖ * ‖betaPair (1 / 2) (k + (n : ℂ))‖)
        ≤ (16384 * (1 / 64 : ℝ) ^ n) * ((24 * ((n + 1 : ℕ) : ℝ) ^ 4 * (1 + ‖k‖)) * 1) :=
          mul_le_mul (abs_s61Scalar_le n)
            (mul_le_mul hpoly_le hbeta_le (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
    _ = (16384 * (1 / 64 : ℝ) ^ n) * (24 * ((n + 1 : ℕ) : ℝ) ^ 4 * (1 + ‖k‖)) := by ring
    _ ≤ (16384 * (1 / 64 : ℝ) ^ n) * (24 * (64 * (2 : ℝ) ^ n) * (1 + ‖k‖)) := by gcongr
    _ = 25165824 * (1 / 32 : ℝ) ^ n * (1 + ‖k‖) := by
          have hp : (1 / 64 : ℝ) ^ n * (2 : ℝ) ^ n = (1 / 32 : ℝ) ^ n := by
            rw [← mul_pow]; norm_num
          linear_combination 25165824 * (1 + ‖k‖) * hp

/-- Campbell's hypergeometric evaluation of convergence rate $1/729$
(Section 6, lines 1196--1208): `campbell2048PiSqTerm` sums to $2048/\pi^2$. -/
theorem theorem_campbell_2048_div_pi_sq :
    HasSum campbell2048PiSqTerm (2048 / Real.pi ^ 2) := by
  refine hasSum_campbell_kernel (MF := 1048576) (MG := 25165824) (by norm_num) (by norm_num)
    campbell2048PiSq_wz_halfPlane (fun {_} _ ↦ campbell2048PiSqF_zero _) ?_
    campbell2048PiSqG_norm_bound ?_ ?_
    (fun n ↦ by rw [campbell2048PiSqG_def, ratG_succ_one_half_eq_zero (by omega), mul_zero,
      zero_mul]) ?_ wzCompanionH_campbell2048PiSq_eq
  · intro N hN k hk
    have hrF : ‖ratF N k‖ ≤ 1 / ((N : ℝ) + 1) := norm_ratF_le_inv_shift hN hk
    have hb : ‖betaPair (1 / 2) (k + (N : ℂ))‖ ≤ 1 :=
      norm_betaPair_le_one (by norm_num) (by norm_num) (by simp; linarith)
    have hN4 : (N : ℝ) ^ 3 / ((N : ℝ) + 1) ≤ ((N + 1 : ℕ) : ℝ) ^ 4 :=
      ((div_le_div_of_nonneg_left (by positivity) one_pos (by linarith)).trans_eq (div_one _)).trans
        ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ N) 3).trans
          (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos N) (by norm_num)))
    rw [show campbell2048PiSqF N k = (s61Scalar N : ℂ) * (N : ℂ) ^ 3 * ratF N k *
        betaPair (1 / 2) (k + (N : ℂ)) by simp [campbell2048PiSqF, Nat.ne_of_gt hN],
      norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      Complex.norm_natCast]
    have hN4' := hN4.trans (nat_pow_four_le N)
    calc
      |s61Scalar N| * (N : ℝ) ^ 3 * ‖ratF N k‖ * ‖betaPair (1 / 2) (k + (N : ℂ))‖
          ≤ (16384 * (1 / 64 : ℝ) ^ N) * (N : ℝ) ^ 3 * (1 / ((N : ℝ) + 1)) * 1 := by
            gcongr; exact abs_s61Scalar_le N
      _ = 16384 * (1 / 64 : ℝ) ^ N * ((N : ℝ) ^ 3 / ((N : ℝ) + 1)) := by ring
      _ ≤ 16384 * (1 / 64 : ℝ) ^ N * (64 * (2 : ℝ) ^ N) := by gcongr
      _ = 1048576 * (1 / 32 : ℝ) ^ N := by
            have hp : (1 / 64 : ℝ) ^ N * (2 : ℝ) ^ N = (1 / 32 : ℝ) ^ N := by
              rw [← mul_pow]; norm_num
            linear_combination 1048576 * hp
  · exact fun n ↦ differentiableOn_ratG_cubic (by norm_num) (by norm_num) n _ _ _ _ _
  · exact fun n ↦ continuousOn_ratG_cubic (by norm_num) (by norm_num) n _ _ _ _ _
  · rw [campbell2048PiSqG_def, Nat.cast_zero, add_zero, betaPair_half_half]
    have hs0 : (s61Scalar 0 : ℂ) = -16384 := by simp [s61Scalar]
    have hp0 : poly61 0 (1 / 2) = -9 / 128 := by dsimp only [poly61]; norm_num
    have hr0 : ratG 0 (1 / 2) = 4 / 9 := by rw [ratG_zero]; norm_num
    rw [hs0, hp0, hr0]; push_cast; ring

end Campbell2048PiSq

end Papers.arxiv_2509_05897
