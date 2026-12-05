module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Aahmed, Partha Pratim Roy,
   "Bohr-Rogosinski Inequalities for bounded analytic functions", arXiv:2512.04768,
   https://arxiv.org/abs/2512.04768. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04768.AlgebraicOptimaBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Optima and Majorant Calculus for Theorem 2.1

This module establishes the degree-$12$ stationary optimization, majorant monotonicity, sharp
upper bound on $[0, 1] \times [0, r_0]$, equality at $(a_*, r_0)$, and errata witnesses for
Theorem 2.1 under standard Lean axioms, building on `Papers.arxiv_2512_04768.AlgebraicOptimaBase`
(which supplies `polyL`, `bohrRogosinskiSharpRadius`, the Theorem C/D majorants, and shared root
and quotient-extrema lemmas).

## Main declarations

- `Papers.arxiv_2512_04768.polyA1`, `Papers.arxiv_2512_04768.polyA2`,
  `Papers.arxiv_2512_04768.polyA3`, `Papers.arxiv_2512_04768.psiOneStar`: Theorem 2.1
  algebraic polynomials and degree-$12$ stationary equation $\Psi_1^*(t) = 0$.
- `Papers.arxiv_2512_04768.strictAntiOn_psiOneStar`,
  `Papers.arxiv_2512_04768.existsUnique_root_psiOneStar_Ioo`,
  `Papers.arxiv_2512_04768.bohrRogosinskiAreaRoot`,
  `Papers.arxiv_2512_04768.bohrRogosinskiAreaRoot_mem_Ioo`,
  `Papers.arxiv_2512_04768.psiOneStar_bohrRogosinskiAreaRoot`,
  `Papers.arxiv_2512_04768.bohrRogosinskiAreaRoot_bounds`: unique stationary root
  $a_* \in (0, 1)$ enclosed in $(0.600975, 0.600976)$.
- `Papers.arxiv_2512_04768.bohrRogosinskiAreaLambda`,
  `Papers.arxiv_2512_04768.bohrRogosinskiAreaLambda_bounds`,
  `Papers.arxiv_2512_04768.bohrRogosinskiAreaLambda_pos`: optimal weight
  $\lambda \in (18.0214, 18.0215)$.
- `Papers.arxiv_2512_04768.areaMajorant`,
  `Papers.arxiv_2512_04768.areaMajorant_mono_radius`,
  `Papers.arxiv_2512_04768.areaMajorant_at_sharpRadius`,
  `Papers.arxiv_2512_04768.polyA3_nonneg_of_mem_Icc`,
  `Papers.arxiv_2512_04768.areaMajorant_le_one`,
  `Papers.arxiv_2512_04768.areaMajorant_bohrRogosinskiAreaRoot_eq_one`,
  `Papers.arxiv_2512_04768.one_lt_areaMajorant_bohrRogosinskiAreaRoot_of_gt`: radial majorant
  bound $\mathcal{A}_f^*(r) \le 1$ on $[0, 1] \times [0, r_0]$, attainment at $(a_*, r_0)$, and
  excess for $\lambda' > \lambda$.
- `Papers.arxiv_2512_04768.polyA2Printed`,
  `Papers.arxiv_2512_04768.printed_lambda_lt_zero`,
  `Papers.arxiv_2512_04768.areaMajorant_printed_lt_one`,
  `Papers.arxiv_2512_04768.areaMajorant_rounded_18_0215_gt_one`: Theorem 2.1 errata witnesses.

## Source correspondence

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`), Section 2: `polyA1`, `polyA2`,
`polyA3`, `psiOneStar`,
`existsUnique_root_psiOneStar_Ioo`, `bohrRogosinskiAreaRoot`, `bohrRogosinskiAreaLambda`,
`areaMajorant`, `areaMajorant_mono_radius`, `areaMajorant_le_one`,
`areaMajorant_bohrRogosinskiAreaRoot_eq_one`.

## Formalization Notes

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`), in `\label{th-3.2}`, the cubic
coefficient of $A_2(a_*)$ is printed as $(79457 - 1927\sqrt{17}) a^3$ instead of
$(79457 - 19271\sqrt{17}) a^3$, giving negative $\lambda$ (`printed_lambda_lt_zero`) and a
majorant strictly below $1$ on $[0, 1) \times [0, r_0]$ (`areaMajorant_printed_lt_one`). Moreover,
the rounded display $18.0215$ exceeds $\lambda \in (18.0214, 18.0215)$, pushing the majorant
above $1$ at $(a_*, r_0)$ (`areaMajorant_rounded_18_0215_gt_one`).
-/

public section

open Set

namespace Papers.arxiv_2512_04768

/-! ### Theorem 2.1 Algebraic Polynomials, Stationary Root, and Optimal Weight -/

/-- Numerator polynomial $A_1(a)$ for the stationary condition in Theorem 2.1. -/
noncomputable def polyA1 (a : ℝ) : ℝ :=
  128 * (-6311 + 1521 * Real.sqrt 17) + 32 * (-459367 + 111409 * Real.sqrt 17) * a +
    48 * (368037 - 89251 * Real.sqrt 17) * a ^ 2 +
    16 * (6825181 - 1655339 * Real.sqrt 17) * a ^ 3 +
    1280 * (-44509 + 10795 * Real.sqrt 17) * a ^ 4 +
    6 * (-46228497 + 11212055 * Real.sqrt 17) * a ^ 5 +
    7 * (-2654823 + 643889 * Real.sqrt 17) * a ^ 6 +
    32 * (7818303 - 1896217 * Real.sqrt 17) * a ^ 7 +
    36 * (4165553 - 1010295 * Real.sqrt 17) * a ^ 8

/-- Evaluation formula for `polyA1`. -/
@[simp]
theorem polyA1_apply (a : ℝ) :
    polyA1 a =
      128 * (-6311 + 1521 * Real.sqrt 17) + 32 * (-459367 + 111409 * Real.sqrt 17) * a +
        48 * (368037 - 89251 * Real.sqrt 17) * a ^ 2 +
        16 * (6825181 - 1655339 * Real.sqrt 17) * a ^ 3 +
        1280 * (-44509 + 10795 * Real.sqrt 17) * a ^ 4 +
        6 * (-46228497 + 11212055 * Real.sqrt 17) * a ^ 5 +
        7 * (-2654823 + 643889 * Real.sqrt 17) * a ^ 6 +
        32 * (7818303 - 1896217 * Real.sqrt 17) * a ^ 7 +
        36 * (4165553 - 1010295 * Real.sqrt 17) * a ^ 8 := by
  rfl

/-- Corrected denominator polynomial $A_2(a)$ (cubic term $79457 - 19271\sqrt{17}$)
for the stationary condition in Theorem 2.1. -/
noncomputable def polyA2 (a : ℝ) : ℝ :=
  (2008 - 488 * Real.sqrt 17) + (33442 - 8110 * Real.sqrt 17) * a +
    3 * (-36847 + 8937 * Real.sqrt 17) * a ^ 2 + (79457 - 19271 * Real.sqrt 17) * a ^ 3

/-- Evaluation formula for `polyA2`. -/
@[simp]
theorem polyA2_apply (a : ℝ) :
    polyA2 a =
      (2008 - 488 * Real.sqrt 17) + (33442 - 8110 * Real.sqrt 17) * a +
        3 * (-36847 + 8937 * Real.sqrt 17) * a ^ 2 + (79457 - 19271 * Real.sqrt 17) * a ^ 3 := by
  rfl

/-- Majorant numerator polynomial $A_3(\lambda, a)$ in Theorem 2.1. -/
noncomputable def polyA3 (lam a : ℝ) : ℝ :=
  64 * (-11563 + 2829 * Real.sqrt 17) - 128 * (-6311 + 1521 * Real.sqrt 17) * a +
    (7349872 - 1782544 * Real.sqrt 17) * a ^ 2 +
    16 * (-368037 + 89251 * Real.sqrt 17) * a ^ 3 +
    4 * (-6825181 + 1655339 * Real.sqrt 17) * a ^ 4 -
    256 * (-44509 + 10795 * Real.sqrt 17) * a ^ 5 +
    (46228497 - 11212055 * Real.sqrt 17) * a ^ 6 +
    (2654823 - 643889 * Real.sqrt 17) * a ^ 7 +
    4 * (-7818303 + 1896217 * Real.sqrt 17) * a ^ 8 +
    4 * (-4165553 + 1010295 * Real.sqrt 17) * a ^ 9 -
    128 * lam * (1 - a) * (1 + a) ^ 4 * polyL a

/-- Evaluation formula for `polyA3`. -/
@[simp]
theorem polyA3_apply (lam a : ℝ) :
    polyA3 lam a =
      64 * (-11563 + 2829 * Real.sqrt 17) - 128 * (-6311 + 1521 * Real.sqrt 17) * a +
        (7349872 - 1782544 * Real.sqrt 17) * a ^ 2 +
        16 * (-368037 + 89251 * Real.sqrt 17) * a ^ 3 +
        4 * (-6825181 + 1655339 * Real.sqrt 17) * a ^ 4 -
        256 * (-44509 + 10795 * Real.sqrt 17) * a ^ 5 +
        (46228497 - 11212055 * Real.sqrt 17) * a ^ 6 +
        (2654823 - 643889 * Real.sqrt 17) * a ^ 7 +
        4 * (-7818303 + 1896217 * Real.sqrt 17) * a ^ 8 +
        4 * (-4165553 + 1010295 * Real.sqrt 17) * a ^ 9 -
        128 * lam * (1 - a) * (1 + a) ^ 4 * polyL a := by
  rfl

/-- Degree-$12$ stationary equation polynomial $\Psi_1^*(t)$ in Theorem 2.1. -/
noncomputable def psiOneStar (t : ℝ) : ℝ :=
  2048 * (-169479 + 41105 * Real.sqrt 17) + 64 * (-74661865 + 18108159 * Real.sqrt 17) * t -
    64 * (-470704167 + 114162545 * Real.sqrt 17) * t ^ 2 +
    16 * (-698169901 + 169331035 * Real.sqrt 17) * t ^ 3 +
    16 * (-9949839967 + 2413190649 * Real.sqrt 17) * t ^ 4 -
    172 * (-914721543 + 221852561 * Real.sqrt 17) * t ^ 5 +
    (298599878708 - 72421108204 * Real.sqrt 17) * t ^ 6 +
    (-277864274087 + 67391985393 * Real.sqrt 17) * t ^ 7 +
    (-376869563493 + 91404295139 * Real.sqrt 17) * t ^ 8 -
    4 * (-40230249983 + 9757268825 * Real.sqrt 17) * t ^ 9 +
    (363756131186 - 88223820638 * Real.sqrt 17) * t ^ 10 +
    2 * (-35641396573 + 8644308395 * Real.sqrt 17) * t ^ 11 +
    (-94566008398 + 22935625954 * Real.sqrt 17) * t ^ 12

/-- Evaluation formula for `psiOneStar`. -/
@[simp]
theorem psiOneStar_apply (t : ℝ) :
    psiOneStar t =
      2048 * (-169479 + 41105 * Real.sqrt 17) +
        64 * (-74661865 + 18108159 * Real.sqrt 17) * t -
        64 * (-470704167 + 114162545 * Real.sqrt 17) * t ^ 2 +
        16 * (-698169901 + 169331035 * Real.sqrt 17) * t ^ 3 +
        16 * (-9949839967 + 2413190649 * Real.sqrt 17) * t ^ 4 -
        172 * (-914721543 + 221852561 * Real.sqrt 17) * t ^ 5 +
        (298599878708 - 72421108204 * Real.sqrt 17) * t ^ 6 +
        (-277864274087 + 67391985393 * Real.sqrt 17) * t ^ 7 +
        (-376869563493 + 91404295139 * Real.sqrt 17) * t ^ 8 -
        4 * (-40230249983 + 9757268825 * Real.sqrt 17) * t ^ 9 +
        (363756131186 - 88223820638 * Real.sqrt 17) * t ^ 10 +
        2 * (-35641396573 + 8644308395 * Real.sqrt 17) * t ^ 11 +
        (-94566008398 + 22935625954 * Real.sqrt 17) * t ^ 12 := by
  rfl

private noncomputable def psiOneStarDeriv (t : ℝ) : ℝ :=
  64 * (-74661865 + 18108159 * Real.sqrt 17) -
    128 * (-470704167 + 114162545 * Real.sqrt 17) * t +
    48 * (-698169901 + 169331035 * Real.sqrt 17) * t ^ 2 +
    64 * (-9949839967 + 2413190649 * Real.sqrt 17) * t ^ 3 -
    860 * (-914721543 + 221852561 * Real.sqrt 17) * t ^ 4 +
    6 * (298599878708 - 72421108204 * Real.sqrt 17) * t ^ 5 +
    7 * (-277864274087 + 67391985393 * Real.sqrt 17) * t ^ 6 +
    8 * (-376869563493 + 91404295139 * Real.sqrt 17) * t ^ 7 -
    36 * (-40230249983 + 9757268825 * Real.sqrt 17) * t ^ 8 +
    10 * (363756131186 - 88223820638 * Real.sqrt 17) * t ^ 9 +
    22 * (-35641396573 + 8644308395 * Real.sqrt 17) * t ^ 10 +
    12 * (-94566008398 + 22935625954 * Real.sqrt 17) * t ^ 11

private lemma hasDerivAt_psiOneStar (t : ℝ) :
    HasDerivAt psiOneStar (psiOneStarDeriv t) t := by
  convert hasDerivAt_poly12
    (2048 * (-169479 + 41105 * Real.sqrt 17)) (64 * (-74661865 + 18108159 * Real.sqrt 17))
    (-(64 * (-470704167 + 114162545 * Real.sqrt 17))) (16 * (-698169901 + 169331035 * Real.sqrt 17))
    (16 * (-9949839967 + 2413190649 * Real.sqrt 17))
    (-(172 * (-914721543 + 221852561 * Real.sqrt 17)))
    (298599878708 - 72421108204 * Real.sqrt 17) (-277864274087 + 67391985393 * Real.sqrt 17)
    (-376869563493 + 91404295139 * Real.sqrt 17)
    (-(4 * (-40230249983 + 9757268825 * Real.sqrt 17)))
    (363756131186 - 88223820638 * Real.sqrt 17) (2 * (-35641396573 + 8644308395 * Real.sqrt 17))
    (-94566008398 + 22935625954 * Real.sqrt 17) t using 1
  · ext u; dsimp only [psiOneStar]; ring
  · dsimp only [psiOneStarDeriv]; ring

/-- `psiOneStar` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_psiOneStar : StrictAntiOn psiOneStar (Icc 0 1) := by
  refine strictAntiOn_Icc_of_hasDerivAt_neg hasDerivAt_psiOneStar fun t ht ↦ ?_
  dsimp only [psiOneStarDeriv]
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have ht4 : t ^ 4 ≤ t := by have : t ^ 3 ≤ 1 := pow_le_one₀ ht.1 ht.2; nlinarith [ht.1]
  have ht5 : t ^ 5 ≤ t := by have : t ^ 4 ≤ 1 := pow_le_one₀ ht.1 ht.2; nlinarith [ht.1]
  have ht6 : t ^ 6 ≤ t := by have : t ^ 5 ≤ 1 := pow_le_one₀ ht.1 ht.2; nlinarith [ht.1]
  have ht7 : t ^ 7 ≤ t := by have : t ^ 6 ≤ 1 := pow_le_one₀ ht.1 ht.2; nlinarith [ht.1]
  have hc0 : 64 * (-74661865 + 18108159 * Real.sqrt 17) < 0 := by linarith
  have hc2 : 48 * (-698169901 + 169331035 * Real.sqrt 17) < 0 := by linarith
  have hc3 : 64 * (-9949839967 + 2413190649 * Real.sqrt 17) < 0 := by linarith
  have hc4 : 0 < -860 * (-914721543 + 221852561 * Real.sqrt 17) := by linarith
  have hc5 : 0 < 6 * (298599878708 - 72421108204 * Real.sqrt 17) := by linarith
  have hc6 : 0 < 7 * (-277864274087 + 67391985393 * Real.sqrt 17) := by linarith
  have hc7 : 0 < 8 * (-376869563493 + 91404295139 * Real.sqrt 17) := by linarith
  have hc8 : -36 * (-40230249983 + 9757268825 * Real.sqrt 17) < 0 := by linarith
  have hc9 : 10 * (363756131186 - 88223820638 * Real.sqrt 17) < 0 := by linarith
  have hc10 : 22 * (-35641396573 + 8644308395 * Real.sqrt 17) < 0 := by linarith
  have hc11 : 12 * (-94566008398 + 22935625954 * Real.sqrt 17) < 0 := by linarith
  have hsum : -128 * (-470704167 + 114162545 * Real.sqrt 17) +
      (-860 * (-914721543 + 221852561 * Real.sqrt 17)) +
      6 * (298599878708 - 72421108204 * Real.sqrt 17) +
      7 * (-277864274087 + 67391985393 * Real.sqrt 17) +
      8 * (-376869563493 + 91404295139 * Real.sqrt 17) < 0 := by linarith
  nlinarith [ht.1, sq_nonneg t, pow_nonneg ht.1 3, pow_nonneg ht.1 8, pow_nonneg ht.1 9,
    pow_nonneg ht.1 10, pow_nonneg ht.1 11]

private lemma psiOneStar_root_cf_bracket :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ psiOneStar t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → psiOneStar t = 0 → 18605 / 30958 < t ∧ t < 6407 / 10661 := by
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  exact existsUnique_and_bounds_of_strictAntiOn
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_psiOneStar t).continuousAt).continuousOn
    strictAntiOn_psiOneStar (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [psiOneStar]; linarith) (by dsimp only [psiOneStar]; linarith)

/-- Existence, uniqueness on `(0, 1)`, and enclosure `0.600975 < t < 0.600976` of the root of
`psiOneStar`. -/
theorem existsUnique_root_psiOneStar_Ioo :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ psiOneStar t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → psiOneStar t = 0 → 0.600975 < t ∧ t < 0.600976 :=
  ⟨psiOneStar_root_cf_bracket.1, fun t ht hr ↦
    let ⟨h1, h2⟩ := psiOneStar_root_cf_bracket.2 t ht hr
    ⟨by linarith, by linarith⟩⟩

/-- The unique stationary root $a_* \in (0, 1)$ of $\Psi_1^*$ in Theorem 2.1. -/
noncomputable def bohrRogosinskiAreaRoot : ℝ :=
  Classical.choose existsUnique_root_psiOneStar_Ioo.1

/-- `bohrRogosinskiAreaRoot` lies in `(0, 1)`. -/
theorem bohrRogosinskiAreaRoot_mem_Ioo : bohrRogosinskiAreaRoot ∈ Ioo 0 1 :=
  (Classical.choose_spec existsUnique_root_psiOneStar_Ioo.1).1.1

/-- `bohrRogosinskiAreaRoot` solves `psiOneStar t = 0`. -/
theorem psiOneStar_bohrRogosinskiAreaRoot : psiOneStar bohrRogosinskiAreaRoot = 0 :=
  (Classical.choose_spec existsUnique_root_psiOneStar_Ioo.1).1.2

private lemma bohrRogosinskiAreaRoot_cf_bounds :
    18605 / 30958 < bohrRogosinskiAreaRoot ∧ bohrRogosinskiAreaRoot < 6407 / 10661 :=
  psiOneStar_root_cf_bracket.2 bohrRogosinskiAreaRoot bohrRogosinskiAreaRoot_mem_Ioo
    psiOneStar_bohrRogosinskiAreaRoot

/-- Numerical enclosure `0.600975 < bohrRogosinskiAreaRoot < 0.600976`. -/
theorem bohrRogosinskiAreaRoot_bounds :
    0.600975 < bohrRogosinskiAreaRoot ∧ bohrRogosinskiAreaRoot < 0.600976 :=
  existsUnique_root_psiOneStar_Ioo.2 bohrRogosinskiAreaRoot bohrRogosinskiAreaRoot_mem_Ioo
    psiOneStar_bohrRogosinskiAreaRoot

/-- Optimal quadratic area weight $\lambda$ in Theorem 2.1. -/
noncomputable def bohrRogosinskiAreaLambda : ℝ :=
  polyA1 bohrRogosinskiAreaRoot /
    (128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot)

/-- Definitional formula for `bohrRogosinskiAreaLambda`. -/
theorem bohrRogosinskiAreaLambda_def :
    bohrRogosinskiAreaLambda =
      polyA1 bohrRogosinskiAreaRoot /
        (128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot) := by
  rfl

private lemma polyA1_cf_bounds {t : ℝ}
    (ht_lo : 18605 / 30958 < t) (ht_hi : t < 6407 / 10661) :
    -4469.25223 < polyA1 t ∧ polyA1 t < -4469.25220 := by
  dsimp only [polyA1]
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have h0 : (0 : ℝ) ≤ 18605 / 30958 := by norm_num
  have b1 := term_bounds_nonpos (show 32 * (-459367 + 111409 * Real.sqrt 17) ≤ 0 by linarith)
    h0 ht_lo.le ht_hi.le 1
  have b2 := term_bounds_nonneg (show 0 ≤ 48 * (368037 - 89251 * Real.sqrt 17) by linarith)
    h0 ht_lo.le ht_hi.le 2
  have b3 := term_bounds_nonneg (show 0 ≤ 16 * (6825181 - 1655339 * Real.sqrt 17) by linarith)
    h0 ht_lo.le ht_hi.le 3
  have b4 := term_bounds_nonpos (show 1280 * (-44509 + 10795 * Real.sqrt 17) ≤ 0 by linarith)
    h0 ht_lo.le ht_hi.le 4
  have b5 := term_bounds_nonpos (show 6 * (-46228497 + 11212055 * Real.sqrt 17) ≤ 0 by linarith)
    h0 ht_lo.le ht_hi.le 5
  have b6 := term_bounds_nonpos (show 7 * (-2654823 + 643889 * Real.sqrt 17) ≤ 0 by linarith)
    h0 ht_lo.le ht_hi.le 6
  have b7 := term_bounds_nonneg (show 0 ≤ 32 * (7818303 - 1896217 * Real.sqrt 17) by linarith)
    h0 ht_lo.le ht_hi.le 7
  have b8 := term_bounds_nonneg (show 0 ≤ 36 * (4165553 - 1010295 * Real.sqrt 17) by linarith)
    h0 ht_lo.le ht_hi.le 8
  rw [pow_one, pow_one] at b1
  exact ⟨by linarith only [hlo, hhi, b1.1, b2.1, b3.1, b4.1, b5.1, b6.1, b7.1, b8.1],
    by linarith only [hlo, hhi, b1.2, b2.2, b3.2, b4.2, b5.2, b6.2, b7.2, b8.2]⟩

private lemma polyA2_cf_bounds {t : ℝ}
    (ht_lo : 18605 / 30958 < t) (ht_hi : t < 6407 / 10661) :
    -0.47215247 < polyA2 t ∧ polyA2 t < -0.47215244 := by
  dsimp only [polyA2]
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have h0 : (0 : ℝ) ≤ 18605 / 30958 := by norm_num
  have b1 := term_bounds_nonneg (show 0 ≤ 33442 - 8110 * Real.sqrt 17 by linarith)
    h0 ht_lo.le ht_hi.le 1
  have b2 := term_bounds_nonneg (show 0 ≤ 3 * (-36847 + 8937 * Real.sqrt 17) by linarith)
    h0 ht_lo.le ht_hi.le 2
  have b3 := term_bounds_nonneg (show 0 ≤ 79457 - 19271 * Real.sqrt 17 by linarith)
    h0 ht_lo.le ht_hi.le 3
  rw [pow_one, pow_one] at b1
  exact ⟨by linarith only [hlo, hhi, b1.1, b2.1, b3.1],
    by linarith only [hlo, hhi, b1.2, b2.2, b3.2]⟩

/-- Numerical enclosure `18.0214 < bohrRogosinskiAreaLambda < 18.0215`. -/
theorem bohrRogosinskiAreaLambda_bounds :
    18.0214 < bohrRogosinskiAreaLambda ∧ bohrRogosinskiAreaLambda < 18.0215 := by
  rw [bohrRogosinskiAreaLambda_def]
  obtain ⟨hlo, hhi⟩ := bohrRogosinskiAreaRoot_cf_bounds
  obtain ⟨hA1_lo, hA1_hi⟩ := polyA1_cf_bounds hlo hhi
  obtain ⟨hA2_lo, hA2_hi⟩ := polyA2_cf_bounds hlo hhi
  have hpow_lo : (1 + (18605 / 30958 : ℝ)) ^ 3 < (1 + bohrRogosinskiAreaRoot) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num : 3 ≠ 0)
  have hpow_hi : (1 + bohrRogosinskiAreaRoot) ^ 3 < (1 + (6407 / 10661 : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num : 3 ≠ 0)
  have hden_lo : 128 * (1 + (18605 / 30958 : ℝ)) ^ 3 * 0.47215244 <
      128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * (-polyA2 bohrRogosinskiAreaRoot) := by
    nlinarith
  have hden_hi : 128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * (-polyA2 bohrRogosinskiAreaRoot) <
      128 * (1 + (6407 / 10661 : ℝ)) ^ 3 * 0.47215247 := by
    nlinarith
  have hpos_den :
      0 < 128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * (-polyA2 bohrRogosinskiAreaRoot) := by
    nlinarith
  have hne_den :
      128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot ≠ 0 := by
    nlinarith
  have hdiv : polyA1 bohrRogosinskiAreaRoot /
      (128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot) =
      (-polyA1 bohrRogosinskiAreaRoot) /
        (128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * (-polyA2 bohrRogosinskiAreaRoot)) := by
    rw [div_eq_div_iff hne_den hpos_den.ne']
    ring
  rw [hdiv]
  exact ⟨(lt_div_iff₀ hpos_den).mpr (by linarith), (div_lt_iff₀ hpos_den).mpr (by linarith)⟩

/-- Positivity of `bohrRogosinskiAreaLambda`. -/
theorem bohrRogosinskiAreaLambda_pos : 0 < bohrRogosinskiAreaLambda :=
  lt_trans (by norm_num) bohrRogosinskiAreaLambda_bounds.1

/-- Radial majorant $\mathcal{A}_f^*(r)$ in Theorem 2.1. -/
noncomputable def areaMajorant (lam a r : ℝ) : ℝ :=
  (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + a * r) ^ 2 + (1 - a ^ 2) * r ^ 2 / (1 - r) +
    ((221 - 43 * Real.sqrt 17) / 64) * (r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2) +
    lam * (r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2) ^ 2

/-- Definitional formula for `areaMajorant`. -/
theorem areaMajorant_def (lam a r : ℝ) :
    areaMajorant lam a r =
      (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + a * r) ^ 2 +
        (1 - a ^ 2) * r ^ 2 / (1 - r) +
        ((221 - 43 * Real.sqrt 17) / 64) * (r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2) +
        lam * (r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2) ^ 2 := by
  rfl

/-- Radial monotonicity of `areaMajorant` for `0 ≤ lam`, `a ∈ [0, 1]`, and `0 ≤ r₁ ≤ r₂ < 1`. -/
theorem areaMajorant_mono_radius {lam a r₁ r₂ : ℝ} (hlam : 0 ≤ lam) (ha : a ∈ Icc 0 1)
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    areaMajorant lam a r₁ ≤ areaMajorant lam a r₂ := by
  rw [areaMajorant_def, areaMajorant_def]
  have hderiv : (r₁ + a) / (1 + r₁ * a) + r₁ * (1 - a ^ 2) / (1 + a * r₁) ^ 2 +
      (1 - a ^ 2) * r₁ ^ 2 / (1 - r₁) ≤
      (r₂ + a) / (1 + r₂ * a) + r₂ * (1 - a ^ 2) / (1 + a * r₂) ^ 2 +
        (1 - a ^ 2) * r₂ ^ 2 / (1 - r₂) := by
    simpa only [bohrRogosinskiDerivMajorant_def] using
      bohrRogosinskiDerivMajorant_mono_radius ha hr₁ h12 hr₂
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hd₁ : 0 < 1 - a ^ 2 * r₁ ^ 2 := by nlinarith [ha.1, ha.2, hr₁, h12, hr₂]
  have hd₂ : 0 < 1 - a ^ 2 * r₂ ^ 2 := by nlinarith [ha.1, ha.2, hr₁, h12, hr₂]
  have hq_le : r₁ * (1 - a ^ 2) / (1 - a ^ 2 * r₁ ^ 2) ≤
      r₂ * (1 - a ^ 2) / (1 - a ^ 2 * r₂ ^ 2) :=
    div_le_div₀ (mul_nonneg (hr₁.trans h12) h1a2) (mul_le_mul_of_nonneg_right h12 h1a2) hd₂
      (by nlinarith [sq_nonneg a, pow_le_pow_left₀ hr₁ h12 2])
  have hy_le : r₁ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₁ ^ 2) ^ 2 ≤
      r₂ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₂ ^ 2) ^ 2 := by
    have hsq1 : r₁ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₁ ^ 2) ^ 2 =
        (r₁ * (1 - a ^ 2) / (1 - a ^ 2 * r₁ ^ 2)) ^ 2 := by
      rw [div_pow, mul_pow]
    have hsq2 : r₂ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₂ ^ 2) ^ 2 =
        (r₂ * (1 - a ^ 2) / (1 - a ^ 2 * r₂ ^ 2)) ^ 2 := by
      rw [div_pow, mul_pow]
    rw [hsq1, hsq2]
    exact pow_le_pow_left₀ (by positivity) hq_le 2
  have hy2_le : (r₁ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₁ ^ 2) ^ 2) ^ 2 ≤
      (r₂ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₂ ^ 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hy_le 2
  have hc221 : 0 ≤ (221 - 43 * Real.sqrt 17) / 64 := by
    have : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  nlinarith

/-- Exact algebraic identity for `areaMajorant lam a bohrRogosinskiSharpRadius` in terms of
`polyA3`. -/
theorem areaMajorant_at_sharpRadius (lam a : ℝ) (ha_den : 4 + (Real.sqrt 17 - 3) * a ≠ 0)
    (ha_den2 : 8 + (3 * Real.sqrt 17 - 13) * a ^ 2 ≠ 0) :
    areaMajorant lam a bohrRogosinskiSharpRadius =
      1 - 8 * (1 - a) ^ 3 * polyA3 lam a /
        ((7 - Real.sqrt 17) * (4 + (Real.sqrt 17 - 3) * a) ^ 2 *
          (8 + (3 * Real.sqrt 17 - 13) * a ^ 2) ^ 4) := by
  rw [areaMajorant_def, bohrRogosinskiSharpRadius_def]
  dsimp only [polyA3]
  rw [polyL_apply]
  obtain ⟨hs2, hs3, hs4, hs5, _, _, _⟩ := sqrt17_pows
  have h7s : 7 - Real.sqrt 17 ≠ 0 := by
    have : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  let r0 : ℝ := (Real.sqrt 17 - 3) / 4
  let d1 : ℝ := 7 - Real.sqrt 17
  let d2 : ℝ := 4 + (Real.sqrt 17 - 3) * a
  let d3 : ℝ := 8 + (3 * Real.sqrt 17 - 13) * a ^ 2
  let D : ℝ := d1 * d2 ^ 2 * d3 ^ 4
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero h7s (pow_ne_zero 2 ha_den)) (pow_ne_zero 4 ha_den2)
  have hd1_4 : d1 / 4 ≠ 0 := div_ne_zero h7s (by norm_num)
  have hd2_4 : d2 / 4 ≠ 0 := div_ne_zero ha_den (by norm_num)
  have hd2_4_sq : (d2 / 4) ^ 2 ≠ 0 := pow_ne_zero 2 hd2_4
  have hd3_8_sq : (d3 / 8) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero ha_den2 (by norm_num))
  have hd3_8_4 : ((d3 / 8) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hd3_8_sq
  have h1r : 1 - r0 = d1 / 4 := by dsimp only [r0, d1]; ring
  have h1ra : 1 + r0 * a = d2 / 4 := by dsimp only [r0, d2]; ring
  have h1ar : 1 + a * r0 = d2 / 4 := by dsimp only [r0, d2]; ring
  have h1a2r2 : 1 - a ^ 2 * r0 ^ 2 = d3 / 8 := by
    dsimp only [r0, d3]
    linear_combination -(1 / 16 : ℝ) * a ^ 2 * hs2
  change (r0 + a) / (1 + r0 * a) + r0 * (1 - a ^ 2) / (1 + a * r0) ^ 2 +
      (1 - a ^ 2) * r0 ^ 2 / (1 - r0) +
      ((221 - 43 * Real.sqrt 17) / 64) * (r0 ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r0 ^ 2) ^ 2) +
      lam * (r0 ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r0 ^ 2) ^ 2) ^ 2 =
    1 - 8 * (1 - a) ^ 3 * _ / D
  have hsub (x : ℝ) : (1 : ℝ) - x / D = (D - x) / D := by rw [sub_div, div_self hD]
  rw [h1r, h1ra, h1ar, h1a2r2, hsub, eq_div_iff hD]
  have hm1 : (r0 + a) / (d2 / 4) * D = 4 * (r0 + a) * d1 * d2 * d3 ^ 4 := by
    rw [div_mul_eq_mul_div, div_eq_iff hd2_4]; dsimp only [D]; ring
  have hm2 : r0 * (1 - a ^ 2) / (d2 / 4) ^ 2 * D = 16 * r0 * (1 - a ^ 2) * d1 * d3 ^ 4 := by
    rw [div_mul_eq_mul_div, div_eq_iff hd2_4_sq]; dsimp only [D]; ring
  have hm3 : (1 - a ^ 2) * r0 ^ 2 / (d1 / 4) * D = 4 * (1 - a ^ 2) * r0 ^ 2 * d2 ^ 2 * d3 ^ 4 := by
    rw [div_mul_eq_mul_div, div_eq_iff hd1_4]; dsimp only [D]; ring
  have hm4 : (221 - 43 * Real.sqrt 17) / 64 * (r0 ^ 2 * (1 - a ^ 2) ^ 2 / (d3 / 8) ^ 2) * D =
      (221 - 43 * Real.sqrt 17) * r0 ^ 2 * (1 - a ^ 2) ^ 2 * d1 * d2 ^ 2 * d3 ^ 2 := by
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hd3_8_sq)]
    dsimp only [D]; ring
  have hm5 : lam * (r0 ^ 2 * (1 - a ^ 2) ^ 2 / (d3 / 8) ^ 2) ^ 2 * D =
      lam * 4096 * (r0 ^ 2 * (1 - a ^ 2) ^ 2) ^ 2 * d1 * d2 ^ 2 := by
    rw [div_pow, mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hd3_8_4]
    dsimp only [D]; ring
  have hr0_2 : r0 ^ 2 = (13 - 3 * Real.sqrt 17) / 8 := by
    dsimp only [r0]; linear_combination (1 / 16 : ℝ) * hs2
  have hr0_4 : r0 ^ 4 = (161 - 39 * Real.sqrt 17) / 32 := by
    rw [show r0 ^ 4 = (r0 ^ 2) ^ 2 by ring, hr0_2]
    ring_nf; simp only [hs2]; ring
  have hd2_2 : d2 ^ 2 = 16 + 8 * (Real.sqrt 17 - 3) * a + (26 - 6 * Real.sqrt 17) * a ^ 2 := by
    dsimp only [d2]; ring_nf; simp only [hs2]; ring
  have hd3_2 : d3 ^ 2 = 64 + (48 * Real.sqrt 17 - 208) * a ^ 2 +
      (322 - 78 * Real.sqrt 17) * a ^ 4 := by
    dsimp only [d3]; ring_nf; simp only [hs2]; ring
  have hd3_4 : d3 ^ 4 = 4096 + (6144 * Real.sqrt 17 - 26624) * a ^ 2 +
      (123648 - 29952 * Real.sqrt 17) * a ^ 4 + (63360 * Real.sqrt 17 - 261248) * a ^ 6 +
      (207112 - 50232 * Real.sqrt 17) * a ^ 8 := by
    rw [show d3 ^ 4 = (d3 ^ 2) ^ 2 by ring, hd3_2]
    ring_nf; simp only [hs2]; ring
  have h_lam_core : 4096 * r0 ^ 4 * d1 * d2 ^ 2 =
      1024 * ((3580 - 868 * Real.sqrt 17) + 4 * (-3187 + 773 * Real.sqrt 17) * a +
        (11351 - 2753 * Real.sqrt 17) * a ^ 2) := by
    rw [hr0_4, hd2_2]; dsimp only [d1]
    ring_nf; simp only [hs2, hs3]; ring
  have h_lam : lam * 4096 * (r0 ^ 2 * (1 - a ^ 2) ^ 2) ^ 2 * d1 * d2 ^ 2 =
      8 * (1 - a) ^ 3 * (128 * lam * (1 - a) * (1 + a) ^ 4 *
        (3580 - 868 * Real.sqrt 17 + 4 * (-3187 + 773 * Real.sqrt 17) * a +
          (11351 - 2753 * Real.sqrt 17) * a ^ 2)) := by
    linear_combination lam * (1 - a ^ 2) ^ 4 * h_lam_core
  have h_const : 4 * (r0 + a) * d1 * d2 * d3 ^ 4 + 16 * r0 * (1 - a ^ 2) * d1 * d3 ^ 4 +
      4 * (1 - a ^ 2) * r0 ^ 2 * d2 ^ 2 * d3 ^ 4 +
      (221 - 43 * Real.sqrt 17) * r0 ^ 2 * (1 - a ^ 2) ^ 2 * d1 * d2 ^ 2 * d3 ^ 2 =
      D - 8 * (1 - a) ^ 3 * (64 * (-11563 + 2829 * Real.sqrt 17) -
        128 * (-6311 + 1521 * Real.sqrt 17) * a + (7349872 - 1782544 * Real.sqrt 17) * a ^ 2 +
        16 * (-368037 + 89251 * Real.sqrt 17) * a ^ 3 +
        4 * (-6825181 + 1655339 * Real.sqrt 17) * a ^ 4 -
        256 * (-44509 + 10795 * Real.sqrt 17) * a ^ 5 +
        (46228497 - 11212055 * Real.sqrt 17) * a ^ 6 +
        (2654823 - 643889 * Real.sqrt 17) * a ^ 7 +
        4 * (-7818303 + 1896217 * Real.sqrt 17) * a ^ 8 +
        4 * (-4165553 + 1010295 * Real.sqrt 17) * a ^ 9) := by
    rw [← sub_eq_zero]
    dsimp only [D]
    rw [hr0_2, hd2_2, hd3_2, hd3_4]
    dsimp only [r0, d1, d2]
    ring_nf
    simp only [hs2, hs3, hs4, hs5]
    ring
  rw [add_mul, add_mul, add_mul, add_mul, hm1, hm2, hm3, hm4, hm5, h_lam]
  linear_combination h_const

private noncomputable def polyP21 (a : ℝ) : ℝ :=
  polyA3 0 a

private noncomputable def polyR21 (a : ℝ) : ℝ :=
  128 * (1 - a) * (1 + a) ^ 4 * polyL a

private lemma polyA3_eq_sub (lam a : ℝ) :
    polyA3 lam a = polyP21 a - lam * polyR21 a := by
  dsimp only [polyP21, polyR21, polyA3]
  ring

private lemma hasDerivAt_polyP21 (a : ℝ) : HasDerivAt polyP21 (-polyA1 a) a := by
  convert hasDerivAt_poly12
    (64 * (-11563 + 2829 * Real.sqrt 17)) (-128 * (-6311 + 1521 * Real.sqrt 17))
    (7349872 - 1782544 * Real.sqrt 17) (16 * (-368037 + 89251 * Real.sqrt 17))
    (4 * (-6825181 + 1655339 * Real.sqrt 17)) (-256 * (-44509 + 10795 * Real.sqrt 17))
    (46228497 - 11212055 * Real.sqrt 17) (2654823 - 643889 * Real.sqrt 17)
    (4 * (-7818303 + 1896217 * Real.sqrt 17)) (4 * (-4165553 + 1010295 * Real.sqrt 17))
    0 0 0 a using 1
  · ext u; dsimp only [polyP21, polyA3]; ring
  · dsimp only [polyA1]; ring

private lemma hasDerivAt_polyR21 (a : ℝ) :
    HasDerivAt polyR21 (-128 * (1 + a) ^ 3 * polyA2 a) a := by
  let l0 : ℝ := 3580 - 868 * Real.sqrt 17
  let l1 : ℝ := 4 * (-3187 + 773 * Real.sqrt 17)
  let l2 : ℝ := 11351 - 2753 * Real.sqrt 17
  convert hasDerivAt_poly12
    (128 * l0) (128 * (l1 + 3 * l0)) (128 * (l2 + 3 * l1 + 2 * l0))
    (128 * (3 * l2 + 2 * l1 - 2 * l0)) (128 * (2 * l2 - 2 * l1 - 3 * l0))
    (128 * (-2 * l2 - 3 * l1 - l0)) (128 * (-3 * l2 - l1)) (128 * (-l2))
    0 0 0 0 0 a using 1
  · ext u; dsimp only [polyR21, l0, l1, l2]; rw [polyL_apply]; ring
  · dsimp only [polyA2, l0, l1, l2]; ring

private lemma wronskian_poly21 (a : ℝ) :
    (-polyA1 a) * polyR21 a - polyP21 a * (-128 * (1 + a) ^ 3 * polyA2 a) =
      -1024 * (1 + a) ^ 3 * psiOneStar a := by
  dsimp only [polyA1, polyR21, polyP21, polyA3, polyA2, psiOneStar]
  rw [polyL_apply]
  have hs2 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  ring_nf
  simp only [hs2]
  ring

/-- Nonnegativity of `polyA3 bohrRogosinskiAreaLambda a` on `[0, 1]`. -/
theorem polyA3_nonneg_of_mem_Icc {a : ℝ} (ha : a ∈ Icc 0 1) :
    0 ≤ polyA3 bohrRogosinskiAreaLambda a := by
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · rw [polyA3_eq_sub, show polyR21 1 = 0 by dsimp only [polyR21]; ring, mul_zero, sub_zero]
    dsimp only [polyP21, polyA3]
    obtain ⟨hlo, hhi⟩ := sqrt17_bounds
    linarith
  · have hneg :
        polyA1 bohrRogosinskiAreaRoot /
            (128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot) =
          (-polyA1 bohrRogosinskiAreaRoot) /
            (-128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot) := by
      rw [← neg_div_neg_eq (polyA1 bohrRogosinskiAreaRoot),
        show -(128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot) =
          -128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot by ring]
    rw [polyA3_eq_sub, bohrRogosinskiAreaLambda_def, hneg]
    refine sub_mul_nonneg_of_quot_stationary bohrRogosinskiAreaRoot_mem_Ioo
      hasDerivAt_polyP21 hasDerivAt_polyR21 ?_ ?_ ?_ ?_ ?_ a ⟨ha.1, ha1⟩
    · intro x hx
      dsimp only [polyR21]
      have hL := polyL_pos hx.1
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have h1px : 0 < 1 + x := by linarith [hx.1]
      positivity
    · obtain ⟨hlo, hhi⟩ := bohrRogosinskiAreaRoot_cf_bounds
      obtain ⟨_, hA2_hi⟩ := polyA2_cf_bounds hlo hhi
      have h1r : 0 < 1 + bohrRogosinskiAreaRoot := by linarith [bohrRogosinskiAreaRoot_mem_Ioo.1]
      nlinarith [pow_pos h1r 3]
    · rw [wronskian_poly21, psiOneStar_bohrRogosinskiAreaRoot]; ring
    · intro x hx
      rw [wronskian_poly21]
      have hpsi : 0 ≤ psiOneStar x := by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · rw [psiOneStar_bohrRogosinskiAreaRoot]
        · rw [← psiOneStar_bohrRogosinskiAreaRoot]
          exact (strictAntiOn_psiOneStar ⟨hx.1, hx.2.trans bohrRogosinskiAreaRoot_mem_Ioo.2.le⟩
            (Ioo_subset_Icc_self bohrRogosinskiAreaRoot_mem_Ioo) hlt).le
      nlinarith [pow_nonneg (by linarith [hx.1] : 0 ≤ 1 + x) 3]
    · intro x hx
      rw [wronskian_poly21]
      have hpsi : psiOneStar x ≤ 0 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hlt
        · rw [psiOneStar_bohrRogosinskiAreaRoot]
        · rw [← psiOneStar_bohrRogosinskiAreaRoot]
          exact (strictAntiOn_psiOneStar (Ioo_subset_Icc_self bohrRogosinskiAreaRoot_mem_Ioo)
            ⟨bohrRogosinskiAreaRoot_mem_Ioo.1.le.trans hx.1, hx.2.le⟩ hlt).le
      nlinarith [pow_nonneg (by linarith [bohrRogosinskiAreaRoot_mem_Ioo.1, hx.1] : 0 ≤ 1 + x) 3]

private lemma areaMajorant_sharpRadius_den_pos {a : ℝ} (ha : a ∈ Icc 0 1) :
    0 < (7 - Real.sqrt 17) * (4 + (Real.sqrt 17 - 3) * a) ^ 2 *
      (8 + (3 * Real.sqrt 17 - 13) * a ^ 2) ^ 4 := by
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have h7s : 0 < 7 - Real.sqrt 17 := by linarith
  have h4a : 0 < 4 + (Real.sqrt 17 - 3) * a := by nlinarith [ha.1]
  have h8a2 : 0 < 8 + (3 * Real.sqrt 17 - 13) * a ^ 2 := by
    have : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
    nlinarith
  positivity

/-- Sharp upper bound `areaMajorant bohrRogosinskiAreaLambda a r ≤ 1` for
`a ∈ [0, 1]` and `r ∈ [0, r₀]`. -/
theorem areaMajorant_le_one {a r : ℝ} (ha : a ∈ Icc 0 1)
    (hr : r ∈ Icc 0 bohrRogosinskiSharpRadius) :
    areaMajorant bohrRogosinskiAreaLambda a r ≤ 1 := by
  refine (areaMajorant_mono_radius bohrRogosinskiAreaLambda_pos.le ha hr.1 hr.2
    bohrRogosinskiSharpRadius_lt_one).trans ?_
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have h4a : 4 + (Real.sqrt 17 - 3) * a ≠ 0 := by nlinarith [ha.1]
  have h8a2 : 8 + (3 * Real.sqrt 17 - 13) * a ^ 2 ≠ 0 := by
    have : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
    nlinarith
  rw [areaMajorant_at_sharpRadius bohrRogosinskiAreaLambda a h4a h8a2]
  have hnum : 0 ≤ 8 * (1 - a) ^ 3 * polyA3 bohrRogosinskiAreaLambda a :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr ha.2) 3))
      (polyA3_nonneg_of_mem_Icc ha)
  have hdiv : 0 ≤ 8 * (1 - a) ^ 3 * polyA3 bohrRogosinskiAreaLambda a /
      ((7 - Real.sqrt 17) * (4 + (Real.sqrt 17 - 3) * a) ^ 2 *
        (8 + (3 * Real.sqrt 17 - 13) * a ^ 2) ^ 4) :=
    div_nonneg hnum (areaMajorant_sharpRadius_den_pos ha).le
  linarith

/-- Equality `areaMajorant bohrRogosinskiAreaLambda a_* r₀ = 1` at the stationary point. -/
theorem areaMajorant_bohrRogosinskiAreaRoot_eq_one :
    areaMajorant bohrRogosinskiAreaLambda bohrRogosinskiAreaRoot bohrRogosinskiSharpRadius = 1 := by
  have ha_mem := bohrRogosinskiAreaRoot_mem_Ioo
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have h4a : 4 + (Real.sqrt 17 - 3) * bohrRogosinskiAreaRoot ≠ 0 := by nlinarith [ha_mem.1]
  have h8a2 : 8 + (3 * Real.sqrt 17 - 13) * bohrRogosinskiAreaRoot ^ 2 ≠ 0 := by
    have : bohrRogosinskiAreaRoot ^ 2 ≤ 1 := by nlinarith [ha_mem.1, ha_mem.2]
    nlinarith
  rw [areaMajorant_at_sharpRadius bohrRogosinskiAreaLambda bohrRogosinskiAreaRoot h4a h8a2]
  have hA3_zero : polyA3 bohrRogosinskiAreaLambda bohrRogosinskiAreaRoot = 0 := by
    rw [polyA3_eq_sub, bohrRogosinskiAreaLambda_def]
    obtain ⟨hcf_lo, hcf_hi⟩ := bohrRogosinskiAreaRoot_cf_bounds
    obtain ⟨_, hA2_hi⟩ := polyA2_cf_bounds hcf_lo hcf_hi
    have h1r : 0 < 1 + bohrRogosinskiAreaRoot := by linarith [ha_mem.1]
    have hR'ne :
        -128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot ≠ 0 := by
      nlinarith [pow_pos h1r 3]
    have hw := wronskian_poly21 bohrRogosinskiAreaRoot
    rw [psiOneStar_bohrRogosinskiAreaRoot] at hw
    have hneg :
        polyA1 bohrRogosinskiAreaRoot /
            (128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot) =
          (-polyA1 bohrRogosinskiAreaRoot) /
            (-128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot) := by
      rw [← neg_div_neg_eq (polyA1 bohrRogosinskiAreaRoot),
        show -(128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot) =
          -128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2 bohrRogosinskiAreaRoot by ring]
    rw [hneg, sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hR'ne]
    linear_combination -hw
  rw [hA3_zero, mul_zero, zero_div, sub_zero]

/-- Strict excess `1 < areaMajorant lam' a_* r₀` for any `lam' > bohrRogosinskiAreaLambda`. -/
theorem one_lt_areaMajorant_bohrRogosinskiAreaRoot_of_gt {lam' : ℝ}
    (hlam : bohrRogosinskiAreaLambda < lam') :
    1 < areaMajorant lam' bohrRogosinskiAreaRoot bohrRogosinskiSharpRadius := by
  have h1 := areaMajorant_bohrRogosinskiAreaRoot_eq_one
  have ha_mem := bohrRogosinskiAreaRoot_mem_Ioo
  have hr0 := bohrRogosinskiSharpRadius_pos
  have hr1 := bohrRogosinskiSharpRadius_lt_one
  have hden : 1 - bohrRogosinskiAreaRoot ^ 2 * bohrRogosinskiSharpRadius ^ 2 ≠ 0 := by
    have : bohrRogosinskiAreaRoot ^ 2 < 1 := by nlinarith [ha_mem.1, ha_mem.2]
    have : bohrRogosinskiSharpRadius ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg bohrRogosinskiAreaRoot, sq_nonneg bohrRogosinskiSharpRadius]
  have hy_pos : 0 < (bohrRogosinskiSharpRadius ^ 2 * (1 - bohrRogosinskiAreaRoot ^ 2) ^ 2 /
      (1 - bohrRogosinskiAreaRoot ^ 2 * bohrRogosinskiSharpRadius ^ 2) ^ 2) ^ 2 := by
    have h1a2 : 0 < 1 - bohrRogosinskiAreaRoot ^ 2 := by nlinarith [ha_mem.1, ha_mem.2]
    positivity
  have hdiff : areaMajorant lam' bohrRogosinskiAreaRoot bohrRogosinskiSharpRadius -
      areaMajorant bohrRogosinskiAreaLambda bohrRogosinskiAreaRoot bohrRogosinskiSharpRadius =
      (lam' - bohrRogosinskiAreaLambda) *
        (bohrRogosinskiSharpRadius ^ 2 * (1 - bohrRogosinskiAreaRoot ^ 2) ^ 2 /
          (1 - bohrRogosinskiAreaRoot ^ 2 * bohrRogosinskiSharpRadius ^ 2) ^ 2) ^ 2 := by
    rw [areaMajorant_def, areaMajorant_def]
    ring
  nlinarith

/-! ### Theorem 2.1 Errata Witnesses -/

/-- Printed polynomial $A_2(a)$ in Theorem 2.1 with the typographical cubic coefficient
$(79457 - 1927\sqrt{17}) a^3$ (missing the final `1` digit in `19271`). -/
noncomputable def polyA2Printed (a : ℝ) : ℝ :=
  let s := Real.sqrt 17
  (2008 - 488 * s) + (33442 - 8110 * s) * a + 3 * (-36847 + 8937 * s) * a ^ 2 +
    (79457 - 1927 * s) * a ^ 3

/-- Definitional formula for `polyA2Printed`. -/
theorem polyA2Printed_def (a : ℝ) :
    polyA2Printed a =
      let s := Real.sqrt 17
      (2008 - 488 * s) + (33442 - 8110 * s) * a + 3 * (-36847 + 8937 * s) * a ^ 2 +
        (79457 - 1927 * s) * a ^ 3 := by
  rfl

/-- With the printed typo `polyA2Printed`, the resulting weight $\lambda$ at `a_*` is strictly
negative. -/
theorem printed_lambda_lt_zero :
    polyA1 bohrRogosinskiAreaRoot /
      (128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2Printed bohrRogosinskiAreaRoot) < 0 := by
  obtain ⟨hlo, hhi⟩ := bohrRogosinskiAreaRoot_cf_bounds
  obtain ⟨_, hA1_hi⟩ := polyA1_cf_bounds hlo hhi
  have hA1_neg : polyA1 bohrRogosinskiAreaRoot < 0 := by linarith
  have hA2pr_pos : 0 < polyA2Printed bohrRogosinskiAreaRoot := by
    dsimp only [polyA2Printed]
    obtain ⟨hsl, hsh⟩ := sqrt17_bounds
    have hc0 : -5 < 2008 - 488 * Real.sqrt 17 := by linarith
    have hc1 : 0 < 33442 - 8110 * Real.sqrt 17 := by linarith
    have hc2 : 0 < 3 * (-36847 + 8937 * Real.sqrt 17) := by linarith
    have hc3 : 70000 < 79457 - 1927 * Real.sqrt 17 := by linarith
    have ha3 : (0.6 : ℝ) ^ 3 < bohrRogosinskiAreaRoot ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num : 3 ≠ 0)
    have ha1 : 0 < bohrRogosinskiAreaRoot := bohrRogosinskiAreaRoot_mem_Ioo.1
    nlinarith [sq_nonneg bohrRogosinskiAreaRoot]
  have h1r : 0 < 1 + bohrRogosinskiAreaRoot := by linarith [bohrRogosinskiAreaRoot_mem_Ioo.1]
  have hden_pos :
      0 < 128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2Printed bohrRogosinskiAreaRoot := by
    positivity
  exact div_neg_of_neg_of_pos hA1_neg hden_pos

/-- With the negative printed $\lambda$, `areaMajorant` stays strictly below `1` everywhere on
`[0, 1) × [0, r₀]`. -/
theorem areaMajorant_printed_lt_one {a r : ℝ} (ha : a ∈ Ico 0 1)
    (hr : r ∈ Icc 0 bohrRogosinskiSharpRadius) :
    areaMajorant (polyA1 bohrRogosinskiAreaRoot /
      (128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2Printed bohrRogosinskiAreaRoot)) a r < 1 := by
  let lamPr := polyA1 bohrRogosinskiAreaRoot /
    (128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2Printed bohrRogosinskiAreaRoot)
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · rw [areaMajorant_def]
    simp only [zero_add, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, div_one]
    exact ha.2
  · have hlam_lt : lamPr < bohrRogosinskiAreaLambda :=
      printed_lambda_lt_zero.trans bohrRogosinskiAreaLambda_pos
    have hy_pos : 0 < (r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2) ^ 2 := by
      have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      have hr1 : r < 1 := hr.2.trans_lt bohrRogosinskiSharpRadius_lt_one
      have ha2 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
      have h1a2r2 : 0 < 1 - a ^ 2 * r ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg r]
      positivity
    have hlt : areaMajorant lamPr a r < areaMajorant bohrRogosinskiAreaLambda a r := by
      rw [areaMajorant_def, areaMajorant_def]
      nlinarith
    exact hlt.trans_le (areaMajorant_le_one ⟨ha.1, ha.2.le⟩ hr)

/-- The rounded display `18.0215` exceeds `bohrRogosinskiAreaLambda`, so `areaMajorant` strictly
exceeds `1` at `(a_*, r₀)`. -/
theorem areaMajorant_rounded_18_0215_gt_one :
    1 < areaMajorant 18.0215 bohrRogosinskiAreaRoot bohrRogosinskiSharpRadius :=
  one_lt_areaMajorant_bohrRogosinskiAreaRoot_of_gt bohrRogosinskiAreaLambda_bounds.2

end Papers.arxiv_2512_04768
