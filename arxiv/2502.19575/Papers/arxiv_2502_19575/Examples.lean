module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Polynomial Continued
   Fractions for Algebraic Numbers", arXiv:2502.19575, https://arxiv.org/abs/2502.19575.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2502_19575.CubicRatio
public import Papers.arxiv_2502_19575.CubicRoots
public import Papers.arxiv_2502_19575.Defs
public import Papers.arxiv_2502_19575.HypergeometricCF

import PaperLib.Algebra.ContinuedFractions.Equivalence
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Euler
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Papers.arxiv_2502_19575.MainTheorem

/-!
# Explicit Continued Fractions, Worked Cubic Examples, and Binomial Formulas for $\sqrt[3]{2}$

Formalizes Sections 4 and 5 (explicit Möbius-transformed continued fractions, all five worked
cubic examples, binomial series and the direct polynomial continued fraction for $\sqrt[3]{2}$,
plus formal counterexamples to minor source-preprint discrepancies) of Henri Cohen's *Polynomial
Continued Fractions for Algebraic Numbers* (`arXiv:2502.19575`). All results are proved under
standard Lean axioms.

## Main declarations

- `mobiusLinearCF`, `mobiusLinearCF_eq_shiftHead_scaleFirst`,
  `mobiusLinearCF_isPolynomialType`, `tendsto_mobiusLinearCF_convs`: explicit affine continued
  fraction expansion of $(A S(c) + B) / D$.
- `mobiusFracCF`, `mobiusFracCF_eq_prependCF`, `mobiusFracCF_isPolynomialType`,
  `tendsto_mobiusFracCF_convs`: explicit fractional linear continued fraction expansion of
  $(A S(c) + B) / (C S(c) + D)$ for $C \ne 0$.
- `gl2OfRat`, `mobiusEval`, `mobiusEval_isOfContinuedFractionType`: evaluation of the
  $\mathrm{GL}_2(\mathbb{Q})$ fractional linear action on $\mathbb{R}$.
- `discNeg23_example`, `discNeg31_example`, `discPos49_example`, `discPos148_example`,
  `cbrtTwo_mobius_example`: all five worked cubic examples of Section 4.
- `cbrtTwo_hasSum_neg_half`, `cbrtTwo_hasSum_five_div_27`, `cbrtTwo_hasSum_three_div_125`,
  `cbrtTwo_hasSum_neg_three_div_128`, `cbrtTwoCF`, `cbrtTwoCF_isPolynomialType`,
  `tendsto_cbrtTwoCF_convs`, `cbrtTwo_isOfContinuedFractionType`: the four hypergeometric binomial
  representations and the direct Euler-transformed polynomial continued fraction for $\sqrt[3]{2}$.
- `cubic_algNum_nonvacuity`: joint non-vacuity witness for the degree-$3$ algebraic number
  hypotheses in both the non-totally-real ($\sqrt[3]{2}$) and totally-real (discriminant $49$)
  regimes.
- `erratum_phiParam_gt_self_counterexample`, `erratum_sec4_printed_cf_counterexample`,
  `erratum_disc_neg31_counterexample`, `erratum_sec5_derivative_coeff_counterexample`: formal
  counterexamples to minor source-preprint discrepancies.

## Source correspondence

From `main.tex` (`arXiv:2502.19575`):
- Section 4, affine case (lines 323–326, corrected from `L322` and `L326`): `mobiusLinearCF`,
  `mobiusLinearCF_eq_shiftHead_scaleFirst`, `mobiusLinearCF_isPolynomialType`,
  `tendsto_mobiusLinearCF_convs`.
- Section 4, fractional case (lines 327–329, corrected from `L327` and `L329`): `mobiusFracCF`,
  `mobiusFracCF_eq_prependCF`, `mobiusFracCF_isPolynomialType`, `tendsto_mobiusFracCF_convs`.
- Discriminant `-23` (lines 336–343): `discNeg23_discr`, `discNeg23_cubicRatio`,
  `discNeg23_example`.
- Discriminant `-31` (lines 347–359): `discNeg31_discr`, `discNeg31_cubicRatio`,
  `discNeg31_intermediate`, `discNeg31_example`.
- Discriminant `49` (lines 364–378): `discPos49_discr`, `discPos49_cubicRatio`,
  `discPos49_example`.
- Discriminant `148` (lines 382–398): `discPos148_discr`, `discPos148_cubicRatio`,
  `discPos148_phiParam`, `discPos148_example`.
- The case $\beta = \sqrt[3]{2}$ (lines 404–414): `cbrtTwo_intermediate`,
  `cbrtTwo_mobius_example`.
- Section 5, four hypergeometric binomial expansions and explicit continued fraction for
  $\sqrt[3]{2}$ (lines 435–439): `cbrtTwo_hasSum_neg_half`, `cbrtTwo_tsum_neg_half`,
  `cbrtTwo_hasSum_five_div_27`, `cbrtTwo_tsum_five_div_27`, `cbrtTwo_hasSum_three_div_125`,
  `cbrtTwo_tsum_three_div_125`, `cbrtTwo_hasSum_neg_three_div_128`,
  `cbrtTwo_tsum_neg_three_div_128`, `cbrtTwoCF`, `cbrtTwoCF_isPolynomialType`,
  `tendsto_cbrtTwoCF_convs`, `cbrtTwo_isOfContinuedFractionType`.

## Formalization notes

- Line 300: `C > c > 27/2` fails for `c ≥ 27` (`erratum_phiParam_gt_self_counterexample`).
- Lines 322, 326, 327, 329: printed `a(n)` and `b(0)` formulas for $S(c)$ and its Möbius
  transforms contain typographical coefficients (`erratum_sec4_printed_cf_counterexample`).
- Lines 351, 358: `x^3 + x + 1` has discriminant `-31`, not `-23`, and `(3u - 5)/(3u + 4)`
  equals `β = -α`, not `α` (`erratum_disc_neg31_counterexample`).
- Line 426: linear coefficient in `u(α + ε)^d - 1` is `d / α`, not `α * d`
  (`erratum_sec5_derivative_coeff_counterexample`).
-/

public section

namespace Papers.arxiv_2502_19575

open Filter Topology
open scoped Matrix

private lemma ratCast_abs_lt {c : ℚ} (hc : 27 / 4 < |c|) : (27 / 4 : ℝ) < |(c : ℝ)| := by
  calc (27 / 4 : ℝ) = ((27 / 4 : ℚ) : ℝ) := by norm_num
    _ < ((|c| : ℚ) : ℝ) := Rat.cast_lt.mpr hc
    _ = |(c : ℝ)| := Rat.cast_abs c

private lemma cubicHypergeomSeries_ne_zero_of_lt_abs {c : ℝ} (hc : 27 / 4 < |c|) :
    cubicHypergeomSeries c ≠ 0 := by
  intro h0
  have hroot := cubicHypergeomSeries_is_root hc
  rw [h0] at hroot
  have hc_ne : c ≠ 0 := abs_pos.mp (by linarith)
  exact hc_ne (by linarith)

/-! ### Möbius-transformed Euler continued fractions -/

/-- Partial denominators for the affine continued fraction of `(A * S(c) + B) / D`. -/
def mobiusLinearA (c A B D : ℚ) : ℕ → ℚ
  | 0 => (A + B) / D
  | n + 1 => cubicEulerA c (n + 1)

/-- Unfolding formula for `mobiusLinearA`. -/
theorem mobiusLinearA_def (c A B D : ℚ) (n : ℕ) :
    mobiusLinearA c A B D n = match n with
      | 0 => (A + B) / D | k + 1 => cubicEulerA c (k + 1) := by cases n <;> rfl

/-- Evaluation of `mobiusLinearA` at `0`. -/
@[simp, grind =]
theorem mobiusLinearA_zero (c A B D : ℚ) : mobiusLinearA c A B D 0 = (A + B) / D := by rfl

/-- Evaluation of `mobiusLinearA` at `n + 1`. -/
@[simp, grind =]
theorem mobiusLinearA_succ (c A B D : ℚ) (n : ℕ) :
    mobiusLinearA c A B D (n + 1) = cubicEulerA c (n + 1) := by rfl

/-- Partial numerators for the affine continued fraction of `(A * S(c) + B) / D`. -/
def mobiusLinearB (c A D : ℚ) : ℕ → ℚ
  | 0 => 6 * (A / D)
  | n + 1 => cubicEulerB c (n + 1)

/-- Unfolding formula for `mobiusLinearB`. -/
theorem mobiusLinearB_def (c A D : ℚ) (n : ℕ) :
    mobiusLinearB c A D n = match n with
      | 0 => 6 * (A / D) | k + 1 => cubicEulerB c (k + 1) := by cases n <;> rfl

/-- Evaluation of `mobiusLinearB` at `0`. -/
@[simp, grind =]
theorem mobiusLinearB_zero (c A D : ℚ) : mobiusLinearB c A D 0 = 6 * (A / D) := by rfl

/-- Evaluation of `mobiusLinearB` at `n + 1`. -/
@[simp, grind =]
theorem mobiusLinearB_succ (c A D : ℚ) (n : ℕ) :
    mobiusLinearB c A D (n + 1) = cubicEulerB c (n + 1) := by rfl

/-- Explicit polynomial continued fraction for `(A * S(c) + B) / D`. -/
def mobiusLinearCF (c A B D : ℚ) : GenContFract ℚ :=
  ofCohenSeq (mobiusLinearA c A B D) (mobiusLinearB c A D)

/-- Unfolding formula for `mobiusLinearCF`. -/
theorem mobiusLinearCF_def (c A B D : ℚ) :
    mobiusLinearCF c A B D = ofCohenSeq (mobiusLinearA c A B D) (mobiusLinearB c A D) := by
  rfl

/-- Expresses `mobiusLinearCF` as `shiftHeadCF (B / D) (scaleFirstCF (A / D) (cubicEulerCF c))`.
-/
theorem mobiusLinearCF_eq_shiftHead_scaleFirst (c A B D : ℚ) :
    mobiusLinearCF c A B D =
      shiftHeadCF (B / D) (scaleFirstCF (A / D) (cubicEulerCF c)) := by
  ext n : 2
  · simp [mobiusLinearCF_def, cubicEulerCF_def]; ring
  · cases n with
    | zero =>
      simp only [mobiusLinearCF_def, ofCohenSeq_s_get?, mobiusLinearB_zero, mobiusLinearA_succ,
        shiftHeadCF_s_get?, scaleFirstCF_s_get?_zero, cubicEulerCF_def, cubicEulerB_zero,
        Option.map_some, Option.some.injEq, GenContFract.Pair.mk.injEq, and_true]
      ring
    | succ k => simp [mobiusLinearCF_def, cubicEulerCF_def]

/-- For `|c| > 27/4`, `A ≠ 0`, and `D ≠ 0`, `mobiusLinearCF c A B D` is of polynomial type. -/
theorem mobiusLinearCF_isPolynomialType {c A B D : ℚ} (hc : 27 / 4 < |c|) (hA : A ≠ 0)
    (hD : D ≠ 0) : IsPolynomialType (mobiusLinearCF c A B D) := by
  rw [mobiusLinearCF_eq_shiftHead_scaleFirst]
  exact isPolynomialType_shiftHeadCF
    (isPolynomialType_scaleFirstCF (div_ne_zero hA hD) (cubicEulerCF_isPolynomialType hc))

/-- For `|c| > 27/4` and `D ≠ 0`, the convergents of `mobiusLinearCF c A B D` converge to
`(A * S(c) + B) / D`. -/
theorem tendsto_mobiusLinearCF_convs {c A B D : ℚ} (hc : 27 / 4 < |c|) (hD : D ≠ 0) :
    Tendsto (fun n : ℕ ↦ ((mobiusLinearCF c A B D).convs n : ℝ)) atTop
      (𝓝 (((A : ℝ) * cubicHypergeomSeries (c : ℝ) + (B : ℝ)) / (D : ℝ))) := by
  have hS_ne := cubicHypergeomSeries_ne_zero_of_lt_abs (ratCast_abs_lt hc)
  have htend := tendsto_cubicEulerCF_convs hc
  have hdens_ev := eventually_dens_ne_zero_of_tendsto_ne_zero hS_ne htend
  have hDR : (D : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hD
  have hconv_ev : ∀ᶠ n in atTop,
      ((mobiusLinearCF c A B D).convs n : ℝ) =
        ((A : ℝ) * ((cubicEulerCF c).convs n : ℝ) + (B : ℝ)) / (D : ℝ) := by
    filter_upwards [hdens_ev] with n hBn
    have hBs : (scaleFirstCF (A / D) (cubicEulerCF c)).dens n ≠ 0 := by
      rw [(scaleFirstCF_nums_dens (A / D) (cubicEulerCF c) n).2]; exact hBn
    rw [mobiusLinearCF_eq_shiftHead_scaleFirst,
      shiftHeadCF_convs_of_dens_ne_zero (B / D) (scaleFirstCF (A / D) (cubicEulerCF c)) hBs,
      scaleFirstCF_convs_of_dens_ne_zero (A / D) (cubicEulerCF c) hBn]
    push_cast; field_simp [hDR]; ring
  have hlim : Tendsto
      (fun n : ℕ ↦ ((A : ℝ) * ((cubicEulerCF c).convs n : ℝ) + (B : ℝ)) / (D : ℝ))
      atTop (𝓝 (((A : ℝ) * cubicHypergeomSeries (c : ℝ) + (B : ℝ)) / (D : ℝ))) :=
    ((tendsto_const_nhds.mul htend).add tendsto_const_nhds).div_const _
  exact hlim.congr' (hconv_ev.mono fun _ hn ↦ hn.symm)

/-- Partial denominators for the fractional linear continued fraction of
`(A * S(c) + B) / (C * S(c) + D)` when `C ≠ 0`. -/
def mobiusFracA (c A C D : ℚ) : ℕ → ℚ
  | 0 => A / C
  | 1 => 1 + D / C
  | 2 => 6 * c
  | n + 3 =>
      (4 * c + 27) * ((n + 3 : ℕ) : ℚ) ^ 2 - (6 * c + 81) * ((n + 3 : ℕ) : ℚ) + 2 * c + 60

/-- Unfolding formula for `mobiusFracA`. -/
theorem mobiusFracA_def (c A C D : ℚ) (n : ℕ) :
    mobiusFracA c A C D n = match n with
      | 0 => A / C | 1 => 1 + D / C | 2 => 6 * c
      | k + 3 =>
          (4 * c + 27) * ((k + 3 : ℕ) : ℚ) ^ 2 - (6 * c + 81) * ((k + 3 : ℕ) : ℚ) +
            2 * c + 60 := by rcases n with _ | _ | _ | k <;> rfl

/-- Evaluation of `mobiusFracA` at `0`. -/
@[simp, grind =]
theorem mobiusFracA_zero (c A C D : ℚ) : mobiusFracA c A C D 0 = A / C := by rfl

/-- Evaluation of `mobiusFracA` at `1`. -/
@[simp, grind =]
theorem mobiusFracA_one (c A C D : ℚ) : mobiusFracA c A C D 1 = 1 + D / C := by rfl

/-- Evaluation of `mobiusFracA` at `2`. -/
@[simp, grind =]
theorem mobiusFracA_two (c A C D : ℚ) : mobiusFracA c A C D 2 = 6 * c := by rfl

/-- Evaluation of `mobiusFracA` at `n + 3`. -/
@[simp, grind =]
theorem mobiusFracA_add_three (c A C D : ℚ) (n : ℕ) :
    mobiusFracA c A C D (n + 3) =
      (4 * c + 27) * ((n + 3 : ℕ) : ℚ) ^ 2 - (6 * c + 81) * ((n + 3 : ℕ) : ℚ) +
        2 * c + 60 := by rfl

/-- Partial numerators for the fractional linear continued fraction of
`(A * S(c) + B) / (C * S(c) + D)` when `C ≠ 0`. -/
def mobiusFracB (c A B C D : ℚ) : ℕ → ℚ
  | 0 => -(A * D - B * C) / C ^ 2
  | 1 => 6
  | n + 2 =>
      -6 * c * ((n + 1 : ℕ) : ℚ) * (2 * ((n : ℕ) : ℚ) + 3) *
        (3 * ((n : ℕ) : ℚ) + 4) * (3 * ((n : ℕ) : ℚ) + 5)

/-- Unfolding formula for `mobiusFracB`. -/
theorem mobiusFracB_def (c A B C D : ℚ) (n : ℕ) :
    mobiusFracB c A B C D n = match n with
      | 0 => -(A * D - B * C) / C ^ 2 | 1 => 6
      | k + 2 =>
          -6 * c * ((k + 1 : ℕ) : ℚ) * (2 * ((k : ℕ) : ℚ) + 3) *
            (3 * ((k : ℕ) : ℚ) + 4) * (3 * ((k : ℕ) : ℚ) + 5) := by
  rcases n with _ | _ | k <;> rfl

/-- Evaluation of `mobiusFracB` at `0`. -/
@[simp, grind =]
theorem mobiusFracB_zero (c A B C D : ℚ) :
    mobiusFracB c A B C D 0 = -(A * D - B * C) / C ^ 2 := by rfl

/-- Evaluation of `mobiusFracB` at `1`. -/
@[simp, grind =]
theorem mobiusFracB_one (c A B C D : ℚ) : mobiusFracB c A B C D 1 = 6 := by rfl

/-- Evaluation of `mobiusFracB` at `n + 2`. -/
@[simp, grind =]
theorem mobiusFracB_add_two (c A B C D : ℚ) (n : ℕ) :
    mobiusFracB c A B C D (n + 2) =
      -6 * c * ((n + 1 : ℕ) : ℚ) * (2 * ((n : ℕ) : ℚ) + 3) *
        (3 * ((n : ℕ) : ℚ) + 4) * (3 * ((n : ℕ) : ℚ) + 5) := by rfl

/-- Explicit polynomial continued fraction for `(A * S(c) + B) / (C * S(c) + D)` (`C ≠ 0`). -/
def mobiusFracCF (c A B C D : ℚ) : GenContFract ℚ :=
  ofCohenSeq (mobiusFracA c A C D) (mobiusFracB c A B C D)

/-- Unfolding formula for `mobiusFracCF`. -/
theorem mobiusFracCF_def (c A B C D : ℚ) :
    mobiusFracCF c A B C D = ofCohenSeq (mobiusFracA c A C D) (mobiusFracB c A B C D) := by rfl

/-- Expresses `mobiusFracCF` as `prependCF (A / C) (-(A * D - B * C) / C ^ 2) (D / C)` applied
to `cubicEulerCF c`. -/
theorem mobiusFracCF_eq_prependCF (c A B C D : ℚ) :
    mobiusFracCF c A B C D =
      prependCF (A / C) (-(A * D - B * C) / C ^ 2) (D / C) (cubicEulerCF c) := by
  ext n : 2
  · simp [mobiusFracCF_def]
  · rcases n with _ | _ | k
    · simp [mobiusFracCF_def, cubicEulerCF_def]
    · simp [mobiusFracCF_def, cubicEulerCF_def]
    · simp only [mobiusFracCF_def, ofCohenSeq_s_get?, mobiusFracB_add_two, mobiusFracA_add_three,
        prependCF_s_get?_succ, cubicEulerCF_def, cubicEulerB_succ, cubicEulerA_add_two,
        Option.some.injEq, GenContFract.Pair.mk.injEq]
      push_cast; constructor <;> ring

/-- For `|c| > 27/4`, `A * D - B * C ≠ 0`, and `C ≠ 0`, `mobiusFracCF c A B C D` is of
polynomial type. -/
theorem mobiusFracCF_isPolynomialType {c A B C D : ℚ} (hc : 27 / 4 < |c|)
    (hdet : A * D - B * C ≠ 0) (hC : C ≠ 0) : IsPolynomialType (mobiusFracCF c A B C D) := by
  rw [mobiusFracCF_eq_prependCF]
  exact isPolynomialType_prependCF (div_ne_zero (neg_ne_zero.mpr hdet) (pow_ne_zero 2 hC))
    (cubicEulerCF_isPolynomialType hc)

/-- For `|c| > 27/4`, `C ≠ 0`, and `(C : ℝ) * S(c) + D ≠ 0`, the convergents of
`mobiusFracCF c A B C D` converge to `(A * S(c) + B) / (C * S(c) + D)`. -/
theorem tendsto_mobiusFracCF_convs {c A B C D : ℚ} (hc : 27 / 4 < |c|) (hC : C ≠ 0)
    (hden : (C : ℝ) * cubicHypergeomSeries (c : ℝ) + (D : ℝ) ≠ 0) :
    Tendsto (fun n : ℕ ↦ ((mobiusFracCF c A B C D).convs n : ℝ)) atTop
      (𝓝 (((A : ℝ) * cubicHypergeomSeries (c : ℝ) + (B : ℝ)) /
        ((C : ℝ) * cubicHypergeomSeries (c : ℝ) + (D : ℝ)))) := by
  have hS_ne := cubicHypergeomSeries_ne_zero_of_lt_abs (ratCast_abs_lt hc)
  have htend := tendsto_cubicEulerCF_convs hc
  have hdens_ev := eventually_dens_ne_zero_of_tendsto_ne_zero hS_ne htend
  have hC_real : (C : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hC
  have hsum_ne : cubicHypergeomSeries (c : ℝ) + ((D / C : ℚ) : ℝ) ≠ 0 := by
    intro h0
    apply hden
    have hfac : (C : ℝ) * cubicHypergeomSeries (c : ℝ) + (D : ℝ) =
        (C : ℝ) * (cubicHypergeomSeries (c : ℝ) + ((D / C : ℚ) : ℝ)) := by
      push_cast; rw [mul_add, mul_div_cancel₀ _ hC_real]
    rw [hfac, h0, mul_zero]
  have hsum_tend : Tendsto (fun n : ℕ ↦ ((cubicEulerCF c).convs n : ℝ) + ((D / C : ℚ) : ℝ))
      atTop (𝓝 (cubicHypergeomSeries (c : ℝ) + ((D / C : ℚ) : ℝ))) :=
    htend.add tendsto_const_nhds
  have hsum_ne_ev : ∀ᶠ n in atTop, (cubicEulerCF c).convs n + D / C ≠ 0 := by
    filter_upwards [hsum_tend.eventually_ne hsum_ne] with n hn h0
    exact hn (by exact_mod_cast h0)
  rw [mobiusFracCF_eq_prependCF, ← Filter.tendsto_add_atTop_iff_nat 1]
  have hconv_ev : ∀ᶠ n in atTop,
      ((prependCF (A / C) (-(A * D - B * C) / C ^ 2) (D / C)
        (cubicEulerCF c)).convs (n + 1) : ℝ) =
        ((A / C : ℚ) : ℝ) + ((-(A * D - B * C) / C ^ 2 : ℚ) : ℝ) /
          (((cubicEulerCF c).convs n : ℝ) + ((D / C : ℚ) : ℝ)) := by
    filter_upwards [hdens_ev, hsum_ne_ev] with n hBn hsn
    rw [prependCF_convs_succ (A / C) (-(A * D - B * C) / C ^ 2) (D / C) (cubicEulerCF c)
      hBn hsn]
    push_cast; rfl
  have hlim : Tendsto
      (fun n : ℕ ↦ ((A / C : ℚ) : ℝ) + ((-(A * D - B * C) / C ^ 2 : ℚ) : ℝ) /
        (((cubicEulerCF c).convs n : ℝ) + ((D / C : ℚ) : ℝ)))
      atTop
      (𝓝 (((A / C : ℚ) : ℝ) + ((-(A * D - B * C) / C ^ 2 : ℚ) : ℝ) /
        (cubicHypergeomSeries (c : ℝ) + ((D / C : ℚ) : ℝ)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div hsum_tend hsum_ne)
  convert hlim.congr' (hconv_ev.mono fun _ hn ↦ hn.symm) using 2
  set y : ℝ := cubicHypergeomSeries (c : ℝ)
  have hsum_ne' : y + (D : ℝ) / (C : ℝ) ≠ 0 := by simpa [y] using hsum_ne
  have hden' : y * (C : ℝ) + (D : ℝ) ≠ 0 := by rwa [mul_comm]
  push_cast
  field_simp [hC_real, hsum_ne', hden, hden']
  ring

/-- Constructs an element of `GL₂(ℚ)` from four rational entries `a, b, c, d` satisfying
`a * d - b * c ≠ 0`. -/
noncomputable def gl2OfRat (a b c d : ℚ) (hdet : a * d - b * c ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mk''
    (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)
    (by rw [Matrix.det_fin_two]; exact IsUnit.mk0 _ hdet)

/-- Unfolding formula for `gl2OfRat`. -/
theorem gl2OfRat_def (a b c d : ℚ) (hdet : a * d - b * c ≠ 0) :
    gl2OfRat a b c d hdet =
      Matrix.GeneralLinearGroup.mk''
        (Matrix.of fun i j ↦ match i, j with
          | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)
        (by rw [Matrix.det_fin_two]; exact IsUnit.mk0 _ hdet) := by rfl

/-- Entrywise evaluation of `(gl2OfRat a b c d hdet).val`. -/
@[simp]
theorem gl2OfRat_val_apply (a b c d : ℚ) (hdet : a * d - b * c ≠ 0) (i j : Fin 2) :
    (gl2OfRat a b c d hdet).val i j = match i, j with
      | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := by rfl

/-- Evaluation of the fractional linear action of `M : GL₂(ℚ)` on `x : ℝ`. -/
noncomputable def mobiusEval (M : Matrix.GeneralLinearGroup (Fin 2) ℚ) (x : ℝ) : ℝ :=
  ((M.val 0 0 : ℚ) * x + (M.val 0 1 : ℚ)) / ((M.val 1 0 : ℚ) * x + (M.val 1 1 : ℚ))

/-- Unfolding formula for `mobiusEval`. -/
theorem mobiusEval_def (M : Matrix.GeneralLinearGroup (Fin 2) ℚ) (x : ℝ) :
    mobiusEval M x =
      ((M.val 0 0 : ℚ) * x + (M.val 0 1 : ℚ)) /
        ((M.val 1 0 : ℚ) * x + (M.val 1 1 : ℚ)) := by rfl

/-- Simplification of `mobiusEval` on `gl2OfRat`. -/
@[simp]
theorem mobiusEval_gl2OfRat (a b c d : ℚ) (hdet : a * d - b * c ≠ 0) (x : ℝ) :
    mobiusEval (gl2OfRat a b c d hdet) x =
      ((a : ℝ) * x + (b : ℝ)) / ((c : ℝ) * x + (d : ℝ)) := by simp [mobiusEval_def]

/-- Stability of `IsOfContinuedFractionType` under `mobiusEval`. -/
theorem mobiusEval_isOfContinuedFractionType (M : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    {u : ℝ} (hu : IsOfContinuedFractionType u)
    (hden : (M.val 1 0 : ℝ) * u + (M.val 1 1 : ℝ) ≠ 0) :
    IsOfContinuedFractionType (mobiusEval M u) := by
  rw [mobiusEval_def]; exact mobius_mem_continuedFractionType M hu hden

/-! ### Private Möbius substitution and root-isolation helpers -/

private lemma trinomial_den_ne_zero {cQ c' d : ℚ} {y : ℝ}
    (hy_cub : y ^ 3 - (cQ : ℝ) * y + (cQ : ℝ) = 0)
    (hcheck : (c' = 0 ∧ d ≠ 0) ∨ (c' ≠ 0 ∧ (-d / c') ^ 3 - cQ * (-d / c') + cQ ≠ 0)) :
    (c' : ℝ) * y + (d : ℝ) ≠ 0 := by
  rcases hcheck with ⟨rfl, hd⟩ | ⟨hc', hval⟩
  · simpa using hd
  · intro h0
    have hy : y = ((-d / c' : ℚ) : ℝ) := by
      have hcR : (c' : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc'
      push_cast; rw [eq_div_iff hcR]; linarith
    rw [hy] at hy_cub
    apply hval
    apply Rat.cast_injective (α := ℝ)
    push_cast; simpa using hy_cub

private lemma mobiusEval_hypergeom_root_and_cf {cQ a b c' d A₃ A₂ A₁ A₀ : ℚ}
    (hdet : a * d - b * c' ≠ 0) (hc : 27 / 4 < |cQ|)
    (hcheck : (c' = 0 ∧ d ≠ 0) ∨ (c' ≠ 0 ∧ (-d / c') ^ 3 - cQ * (-d / c') + cQ ≠ 0))
    (h2 : 3 * A₃ * a ^ 2 * b + A₂ * (a ^ 2 * d + 2 * a * b * c') +
      A₁ * (2 * a * c' * d + b * c' ^ 2) + 3 * A₀ * c' ^ 2 * d = 0)
    (h1 : 3 * A₃ * a * b ^ 2 + A₂ * (2 * a * b * d + b ^ 2 * c') +
      A₁ * (a * d ^ 2 + 2 * b * c' * d) + 3 * A₀ * c' * d ^ 2 =
      -(A₃ * a ^ 3 + A₂ * a ^ 2 * c' + A₁ * a * c' ^ 2 + A₀ * c' ^ 3) * cQ)
    (h0 : A₃ * b ^ 3 + A₂ * b ^ 2 * d + A₁ * b * d ^ 2 + A₀ * d ^ 3 =
      (A₃ * a ^ 3 + A₂ * a ^ 2 * c' + A₁ * a * c' ^ 2 + A₀ * c' ^ 3) * cQ) :
    let M := gl2OfRat a b c' d hdet
    let x := mobiusEval M (cubicHypergeomSeries (cQ : ℝ))
    (A₃ : ℝ) * x ^ 3 + (A₂ : ℝ) * x ^ 2 + (A₁ : ℝ) * x + (A₀ : ℝ) = 0 ∧
      (c' : ℝ) * cubicHypergeomSeries (cQ : ℝ) + (d : ℝ) ≠ 0 ∧
      IsOfContinuedFractionType x := by
  intro M x
  have hy_cub := cubicHypergeomSeries_is_root (ratCast_abs_lt hc)
  have hden := trinomial_den_ne_zero hy_cub hcheck
  have hcf : IsOfContinuedFractionType x :=
    mobiusEval_isOfContinuedFractionType M (cubicHypergeomSeries_isOfContinuedFractionType hc)
      (by simpa [M] using hden)
  refine ⟨?_, hden, hcf⟩
  set y : ℝ := cubicHypergeomSeries (cQ : ℝ)
  set N : ℝ := (a : ℝ) * y + (b : ℝ)
  set D : ℝ := (c' : ℝ) * y + (d : ℝ)
  have hD : D ≠ 0 := hden
  have hx_eq : x = N / D := by simp [x, M, y, N, D]
  have hclear : ((A₃ : ℝ) * (N / D) ^ 3 + (A₂ : ℝ) * (N / D) ^ 2 + (A₁ : ℝ) * (N / D) +
      (A₀ : ℝ)) * D ^ 3 = (A₃ : ℝ) * N ^ 3 + (A₂ : ℝ) * N ^ 2 * D +
      (A₁ : ℝ) * N * D ^ 2 + (A₀ : ℝ) * D ^ 3 := by
    have h3 : (N / D) ^ 3 * D ^ 3 = N ^ 3 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hD)]
    have h2' : (N / D) ^ 2 * D ^ 3 = N ^ 2 * D := by
      rw [div_pow, show D ^ 3 = D ^ 2 * D by ring, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
    have h1' : (N / D) * D ^ 3 = N * D ^ 2 := by
      rw [show D ^ 3 = D * D ^ 2 by ring, ← mul_assoc, div_mul_cancel₀ _ hD]
    linear_combination (A₃ : ℝ) * h3 + (A₂ : ℝ) * h2' + (A₁ : ℝ) * h1'
  set k : ℚ := A₃ * a ^ 3 + A₂ * a ^ 2 * c' + A₁ * a * c' ^ 2 + A₀ * c' ^ 3
  have h2R : ((3 * A₃ * a ^ 2 * b + A₂ * (a ^ 2 * d + 2 * a * b * c') +
      A₁ * (2 * a * c' * d + b * c' ^ 2) + 3 * A₀ * c' ^ 2 * d : ℚ) : ℝ) = 0 := by
    exact_mod_cast h2
  have h1R : ((3 * A₃ * a * b ^ 2 + A₂ * (2 * a * b * d + b ^ 2 * c') +
      A₁ * (a * d ^ 2 + 2 * b * c' * d) + 3 * A₀ * c' * d ^ 2 + k * cQ : ℚ) : ℝ) = 0 := by
    exact_mod_cast show 3 * A₃ * a * b ^ 2 + A₂ * (2 * a * b * d + b ^ 2 * c') +
      A₁ * (a * d ^ 2 + 2 * b * c' * d) + 3 * A₀ * c' * d ^ 2 + k * cQ = 0 by
      dsimp [k]; linear_combination h1
  have h0R : ((A₃ * b ^ 3 + A₂ * b ^ 2 * d + A₁ * b * d ^ 2 + A₀ * d ^ 3 - k * cQ : ℚ) : ℝ) =
      0 := by
    exact_mod_cast show A₃ * b ^ 3 + A₂ * b ^ 2 * d + A₁ * b * d ^ 2 + A₀ * d ^ 3 - k * cQ = 0 by
      dsimp [k]; linear_combination h0
  push_cast at h2R h1R h0R
  have hid : (A₃ : ℝ) * N ^ 3 + (A₂ : ℝ) * N ^ 2 * D + (A₁ : ℝ) * N * D ^ 2 + (A₀ : ℝ) * D ^ 3 =
      (k : ℝ) * (y ^ 3 - (cQ : ℝ) * y + (cQ : ℝ)) +
      (3 * (A₃ : ℝ) * (a : ℝ) ^ 2 * (b : ℝ) +
        (A₂ : ℝ) * ((a : ℝ) ^ 2 * (d : ℝ) + 2 * (a : ℝ) * (b : ℝ) * (c' : ℝ)) +
        (A₁ : ℝ) * (2 * (a : ℝ) * (c' : ℝ) * (d : ℝ) + (b : ℝ) * (c' : ℝ) ^ 2) +
        3 * (A₀ : ℝ) * (c' : ℝ) ^ 2 * (d : ℝ)) * y ^ 2 +
      (3 * (A₃ : ℝ) * (a : ℝ) * (b : ℝ) ^ 2 +
        (A₂ : ℝ) * (2 * (a : ℝ) * (b : ℝ) * (d : ℝ) + (b : ℝ) ^ 2 * (c' : ℝ)) +
        (A₁ : ℝ) * ((a : ℝ) * (d : ℝ) ^ 2 + 2 * (b : ℝ) * (c' : ℝ) * (d : ℝ)) +
        3 * (A₀ : ℝ) * (c' : ℝ) * (d : ℝ) ^ 2 + (k : ℝ) * (cQ : ℝ)) * y +
      ((A₃ : ℝ) * (b : ℝ) ^ 3 + (A₂ : ℝ) * (b : ℝ) ^ 2 * (d : ℝ) +
        (A₁ : ℝ) * (b : ℝ) * (d : ℝ) ^ 2 + (A₀ : ℝ) * (d : ℝ) ^ 3 - (k : ℝ) * (cQ : ℝ)) := by
    dsimp [k, N, D]; push_cast; ring
  rw [hx_eq, ← mul_left_inj' (pow_ne_zero 3 hD), zero_mul, hclear, hid, hy_cub, h2R, h1R, h0R]
  ring

private lemma monic_cubic_three_roots_iff {a₂ a₁ a₀ r₁ r₂ r₃ : ℝ}
    (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (h1 : r₁ ^ 3 + a₂ * r₁ ^ 2 + a₁ * r₁ + a₀ = 0)
    (h2 : r₂ ^ 3 + a₂ * r₂ ^ 2 + a₁ * r₂ + a₀ = 0)
    (h3 : r₃ ^ 3 + a₂ * r₃ ^ 2 + a₁ * r₃ + a₀ = 0) (x : ℝ) :
    x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0 ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ := by
  set A : ℝ := a₂ + r₁ + r₂ + r₃
  set B : ℝ := a₁ - (r₁ * r₂ + r₂ * r₃ + r₁ * r₃)
  set C : ℝ := a₀ + r₁ * r₂ * r₃
  have hdiff : ∀ z : ℝ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ -
      (z - r₁) * (z - r₂) * (z - r₃) = A * z ^ 2 + B * z + C := fun z ↦ by
    dsimp [A, B, C]; ring
  have g1 : A * r₁ ^ 2 + B * r₁ + C = 0 := by linear_combination h1 - hdiff r₁
  have g2 : A * r₂ ^ 2 + B * r₂ + C = 0 := by linear_combination h2 - hdiff r₂
  have g3 : A * r₃ ^ 2 + B * r₃ + C = 0 := by linear_combination h3 - hdiff r₃
  have d12 : A * (r₂ + r₁) + B = 0 :=
    (mul_eq_zero.mp (by linear_combination g2 - g1 :
      (r₂ - r₁) * (A * (r₂ + r₁) + B) = 0)).resolve_left (sub_ne_zero.mpr hr12.ne')
  have d13 : A * (r₃ + r₁) + B = 0 :=
    (mul_eq_zero.mp (by linear_combination g3 - g1 :
      (r₃ - r₁) * (A * (r₃ + r₁) + B) = 0)).resolve_left (sub_ne_zero.mpr (hr12.trans hr23).ne')
  have hA : A = 0 :=
    (mul_eq_zero.mp (by linear_combination d13 - d12 : (r₃ - r₂) * A = 0)).resolve_left
      (sub_ne_zero.mpr hr23.ne')
  have hB : B = 0 := by linear_combination d12 - (r₂ + r₁) * hA
  have hC : C = 0 := by linear_combination g1 - r₁ ^ 2 * hA - r₁ * hB
  rw [show x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = (x - r₁) * (x - r₂) * (x - r₃) by
    linear_combination hdiff x + x ^ 2 * hA + x * hB + hC]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

private lemma monic_cubic_strict_triple_eq {a₂ a₁ a₀ r₁ r₂ r₃ s₁ s₂ s₃ : ℝ}
    (hr12 : r₁ < r₂) (hr23 : r₂ < r₃)
    (h1 : r₁ ^ 3 + a₂ * r₁ ^ 2 + a₁ * r₁ + a₀ = 0)
    (h2 : r₂ ^ 3 + a₂ * r₂ ^ 2 + a₁ * r₂ + a₀ = 0)
    (h3 : r₃ ^ 3 + a₂ * r₃ ^ 2 + a₁ * r₃ + a₀ = 0)
    (hs12 : s₁ < s₂) (hs23 : s₂ < s₃)
    (hs1 : s₁ ^ 3 + a₂ * s₁ ^ 2 + a₁ * s₁ + a₀ = 0)
    (hs2 : s₂ ^ 3 + a₂ * s₂ ^ 2 + a₁ * s₂ + a₀ = 0)
    (hs3 : s₃ ^ 3 + a₂ * s₃ ^ 2 + a₁ * s₃ + a₀ = 0) :
    s₁ = r₁ ∧ s₂ = r₂ ∧ s₃ = r₃ := by
  have hiff := monic_cubic_three_roots_iff hr12 hr23 h1 h2 h3
  rcases (hiff s₁).mp hs1 with m1 | m1 | m1 <;>
    rcases (hiff s₂).mp hs2 with m2 | m2 | m2 <;>
    rcases (hiff s₃).mp hs3 with m3 | m3 | m3 <;>
    first | exact ⟨m1, m2, m3⟩ | (exfalso; linarith)

/-! ### Worked cubic examples -/

/-- Discriminant `-23` for `x^3 + x^2 + 2x + 1`. -/
theorem discNeg23_discr : (⟨1, 1, 2, 1⟩ : Cubic ℚ).discr = -23 := by rw [Cubic.discr]; norm_num

/-- Cubic ratio `500 / 121` for `x^3 + x^2 + 2x + 1`. -/
theorem discNeg23_cubicRatio : cubicRatio (⟨1, 1, 2, 1⟩ : Cubic ℚ) = 500 / 121 := by
  rw [cubicRatio_def]; norm_num

/-- For `x^3 + x^2 + 2x + 1 = 0`, there is a unique real root `β`, given by
`M · S(-3375 / 121)` for `M = [[-11/45, -1/3], [0, 1]]`, with `β ∈ 𝒞` and explicit linear
continued fraction expansion. -/
theorem discNeg23_example :
    let c : ℚ := -3375 / 121
    let M := gl2OfRat (-11 / 45) (-1 / 3) 0 1 (by norm_num)
    ∃! β : ℝ, β ^ 3 + β ^ 2 + 2 * β + 1 = 0 ∧
      β = mobiusEval M (cubicHypergeomSeries (c : ℝ)) ∧
      IsOfContinuedFractionType β ∧
      IsPolynomialType (mobiusLinearCF c (-11 / 45) (-1 / 3) 1) ∧
      Tendsto (fun n : ℕ ↦ ((mobiusLinearCF c (-11 / 45) (-1 / 3) 1).convs n : ℝ))
        atTop (𝓝 β) := by
  intro c M
  have hc : (27 / 4 : ℚ) < |c| := by dsimp [c]; norm_num
  obtain ⟨hroot, _, hcf⟩ := mobiusEval_hypergeom_root_and_cf (cQ := c)
    (a := -11 / 45) (b := -1 / 3) (c' := 0) (d := 1) (A₃ := 1) (A₂ := 1) (A₁ := 2) (A₀ := 1)
    (by norm_num) hc (Or.inl ⟨rfl, by norm_num⟩)
    (by norm_num) (by dsimp [c]; norm_num) (by dsimp [c]; norm_num)
  set β : ℝ := mobiusEval M (cubicHypergeomSeries (c : ℝ))
  have hroot' : β ^ 3 + β ^ 2 + 2 * β + 1 = 0 := by simpa [β] using hroot
  have hcf' : IsOfContinuedFractionType β := by simpa [β] using hcf
  have hpoly : IsPolynomialType (mobiusLinearCF c (-11 / 45) (-1 / 3) 1) :=
    mobiusLinearCF_isPolynomialType hc (by norm_num) (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ ((mobiusLinearCF c (-11 / 45) (-1 / 3) 1).convs n : ℝ))
      atTop (𝓝 β) := by
    have ht := tendsto_mobiusLinearCF_convs (c := c) (A := -11 / 45) (B := -1 / 3) (D := 1)
      hc (by norm_num)
    have hβ_eq : ((-11 / 45 : ℚ) * cubicHypergeomSeries (c : ℝ) + (-1 / 3 : ℚ)) / (1 : ℚ) =
        β := by simp only [β, M, mobiusEval_gl2OfRat]; push_cast; ring
    rwa [hβ_eq] at ht
  refine ⟨β, ⟨hroot', rfl, hcf', hpoly, htend⟩, fun x hx ↦ ?_⟩
  have hdiff : x ^ 3 + x ^ 2 + 2 * x + 1 - (β ^ 3 + β ^ 2 + 2 * β + 1) =
      (x - β) * ((x + (β + 1) / 2) ^ 2 + (3 / 4) * (β + 1 / 3) ^ 2 + 5 / 3) := by ring
  rw [hx.1, hroot', sub_zero] at hdiff
  rcases mul_eq_zero.mp hdiff.symm with hsub | _
  · exact sub_eq_zero.mp hsub
  · exfalso; nlinarith [sq_nonneg (x + (β + 1) / 2), sq_nonneg (β + 1 / 3)]

/-- Discriminant `-31` for `x^3 + x + 1`. -/
theorem discNeg31_discr : (⟨1, 0, 1, 1⟩ : Cubic ℚ).discr = -31 := by rw [Cubic.discr]; norm_num

/-- Cubic ratio `4 / 27` for `x^3 + x + 1`. -/
theorem discNeg31_cubicRatio : cubicRatio (⟨1, 0, 1, 1⟩ : Cubic ℚ) = 4 / 27 := by
  rw [cubicRatio_def]; norm_num

/-- Intermediate transformation for `x^3 + x + 1 = 0`: `α = -β`, `u = α^2 - α + 2/3` satisfies
`u^3 + (11/3)*u - 47/27 = 0` with cubic ratio `5324/2209`, and `(3*u - 5)/(3*u + 4) = β = -α`. -/
theorem discNeg31_intermediate {β : ℝ} (hβ : β ^ 3 + β + 1 = 0) :
    let α := -β
    let u := α ^ 2 - α + 2 / 3
    α ^ 3 + α - 1 = 0 ∧ u ^ 3 + (11 / 3 : ℝ) * u - 47 / 27 = 0 ∧
      cubicRatio (⟨1, 0, 11 / 3, -47 / 27⟩ : Cubic ℚ) = 5324 / 2209 ∧
      3 * u + 4 ≠ 0 ∧ (3 * u - 5) / (3 * u + 4) = β ∧ (3 * u - 5) / (3 * u + 4) = -α := by
  intro α u
  have hα : α ^ 3 + α - 1 = 0 := by dsimp [α]; linear_combination -hβ
  have hu : u ^ 3 + (11 / 3 : ℝ) * u - 47 / 27 = 0 := by
    dsimp [u]; linear_combination (α ^ 3 - 3 * α ^ 2 + 4 * α - 1) * hα
  have hrat : cubicRatio (⟨1, 0, 11 / 3, -47 / 27⟩ : Cubic ℚ) = 5324 / 2209 := by
    rw [cubicRatio_def]; norm_num
  have hden : 3 * u + 4 ≠ 0 := by
    intro h0; have hu_eq : u = -4 / 3 := by linarith
    rw [hu_eq] at hu; norm_num at hu
  have hmob : (3 * u - 5) / (3 * u + 4) = -α := by
    rw [div_eq_iff hden]; dsimp [u]; linear_combination 3 * hα
  exact ⟨hα, hu, hrat, hden, by simpa [α] using hmob, hmob⟩

/-- For `x^3 + x + 1 = 0`, there is a unique real root `β`, given by `M · S(-35937 / 2209)`
for `M = [[47, -165], [47, 132]]`, with `β ∈ 𝒞` and explicit fractional continued fraction. -/
theorem discNeg31_example :
    let c : ℚ := -35937 / 2209
    let M := gl2OfRat 47 (-165) 47 132 (by norm_num)
    ∃! β : ℝ, β ^ 3 + β + 1 = 0 ∧
      β = mobiusEval M (cubicHypergeomSeries (c : ℝ)) ∧
      IsOfContinuedFractionType β ∧
      IsPolynomialType (mobiusFracCF c 47 (-165) 47 132) ∧
      Tendsto (fun n : ℕ ↦ ((mobiusFracCF c 47 (-165) 47 132).convs n : ℝ))
        atTop (𝓝 β) := by
  intro c M
  have hc : (27 / 4 : ℚ) < |c| := by dsimp [c]; norm_num
  obtain ⟨hroot, hden, hcf⟩ := mobiusEval_hypergeom_root_and_cf (cQ := c)
    (a := 47) (b := -165) (c' := 47) (d := 132) (A₃ := 1) (A₂ := 0) (A₁ := 1) (A₀ := 1)
    (by norm_num) hc (Or.inr ⟨by norm_num, by dsimp [c]; norm_num⟩)
    (by norm_num) (by dsimp [c]; norm_num) (by dsimp [c]; norm_num)
  set β : ℝ := mobiusEval M (cubicHypergeomSeries (c : ℝ))
  have hroot' : β ^ 3 + β + 1 = 0 := by
    have : (1 : ℝ) * β ^ 3 + 0 * β ^ 2 + 1 * β + 1 = 0 := by simpa [β] using hroot
    linarith
  have hcf' : IsOfContinuedFractionType β := by simpa [β] using hcf
  have hpoly : IsPolynomialType (mobiusFracCF c 47 (-165) 47 132) :=
    mobiusFracCF_isPolynomialType hc (by norm_num) (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ ((mobiusFracCF c 47 (-165) 47 132).convs n : ℝ))
      atTop (𝓝 β) := by
    have ht := tendsto_mobiusFracCF_convs (c := c) (A := 47) (B := -165) (C := 47) (D := 132)
      hc (by norm_num) hden
    have ht' : ((47 : ℚ) * cubicHypergeomSeries (c : ℝ) + (-165 : ℚ)) /
        ((47 : ℚ) * cubicHypergeomSeries (c : ℝ) + (132 : ℚ)) = β := by simp [β, M]
    rwa [ht'] at ht
  refine ⟨β, ⟨hroot', rfl, hcf', hpoly, htend⟩, fun x hx ↦ ?_⟩
  have hdiff : x ^ 3 + x + 1 - (β ^ 3 + β + 1) =
      (x - β) * ((x + β / 2) ^ 2 + 3 * β ^ 2 / 4 + 1) := by ring
  rw [hx.1, hroot', sub_zero] at hdiff
  rcases mul_eq_zero.mp hdiff.symm with hsub | _
  · exact sub_eq_zero.mp hsub
  · exfalso; nlinarith [sq_nonneg (x + β / 2), sq_nonneg β]

/-- Discriminant `49` for `x^3 - x^2 - 2x + 1`. -/
theorem discPos49_discr : (⟨1, -1, -2, 1⟩ : Cubic ℚ).discr = 49 := by rw [Cubic.discr]; norm_num

/-- Cubic ratio `-28` for `x^3 - x^2 - 2x + 1`. -/
theorem discPos49_cubicRatio : cubicRatio (⟨1, -1, -2, 1⟩ : Cubic ℚ) = -28 := by
  rw [cubicRatio_def]; norm_num

/-- For `x^3 - x^2 - 2x + 1 = 0`, the three real roots `β₁ < β₂ < β₃` satisfy
`β₁ < 0 < β₂ < 1 < β₃`, equal `M₁ · S(189)`, `M₂ · S(189)`, `M₃ · S(189)` respectively, and
all belong to `𝒞`. -/
theorem discPos49_example :
    let M₁ := gl2OfRat 1 (-6) 1 3 (by norm_num)
    let M₂ := gl2OfRat (1 / 9) (1 / 3) 0 1 (by norm_num)
    let M₃ := gl2OfRat 0 (-9) 1 (-6) (by norm_num)
    (∃ β₁ β₂ β₃ : ℝ, β₁ < 0 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 1 < β₃ ∧
      β₁ ^ 3 - β₁ ^ 2 - 2 * β₁ + 1 = 0 ∧
      β₂ ^ 3 - β₂ ^ 2 - 2 * β₂ + 1 = 0 ∧
      β₃ ^ 3 - β₃ ^ 2 - 2 * β₃ + 1 = 0 ∧
      β₁ = mobiusEval M₁ (cubicHypergeomSeries 189) ∧
      β₂ = mobiusEval M₂ (cubicHypergeomSeries 189) ∧
      β₃ = mobiusEval M₃ (cubicHypergeomSeries 189) ∧
      IsOfContinuedFractionType β₁ ∧
      IsOfContinuedFractionType β₂ ∧
      IsOfContinuedFractionType β₃) ∧
    (∀ β₁ β₂ β₃ : ℝ, β₁ < β₂ → β₂ < β₃ →
      β₁ ^ 3 - β₁ ^ 2 - 2 * β₁ + 1 = 0 →
      β₂ ^ 3 - β₂ ^ 2 - 2 * β₂ + 1 = 0 →
      β₃ ^ 3 - β₃ ^ 2 - 2 * β₃ + 1 = 0 →
      β₁ = mobiusEval M₁ (cubicHypergeomSeries 189) ∧
      β₂ = mobiusEval M₂ (cubicHypergeomSeries 189) ∧
      β₃ = mobiusEval M₃ (cubicHypergeomSeries 189) ∧
      IsOfContinuedFractionType β₁ ∧
      IsOfContinuedFractionType β₂ ∧
      IsOfContinuedFractionType β₃) := by
  intro M₁ M₂ M₃
  have hc : (27 / 4 : ℚ) < |(189 : ℚ)| := by norm_num
  obtain ⟨hy_gt, hy_lt⟩ := cubicHypergeomSeries_mem_Ioo_of_gt (by norm_num : (27 / 4 : ℝ) < 189)
  set y : ℝ := cubicHypergeomSeries (189 : ℝ)
  have hy_eq : cubicHypergeomSeries ((189 : ℚ) : ℝ) = y := by norm_cast
  obtain ⟨hr1, _, hcf1⟩ := mobiusEval_hypergeom_root_and_cf (cQ := 189)
    (a := 1) (b := -6) (c' := 1) (d := 3) (A₃ := 1) (A₂ := -1) (A₁ := -2) (A₀ := 1)
    (by norm_num) hc (Or.inr ⟨by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hr2, _, hcf2⟩ := mobiusEval_hypergeom_root_and_cf (cQ := 189)
    (a := 1 / 9) (b := 1 / 3) (c' := 0) (d := 1) (A₃ := 1) (A₂ := -1) (A₁ := -2) (A₀ := 1)
    (by norm_num) hc (Or.inl ⟨rfl, by norm_num⟩)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hr3, _, hcf3⟩ := mobiusEval_hypergeom_root_and_cf (cQ := 189)
    (a := 0) (b := -9) (c' := 1) (d := -6) (A₃ := 1) (A₂ := -1) (A₁ := -2) (A₀ := 1)
    (by norm_num) hc (Or.inr ⟨by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num) (by norm_num)
  set r₁ : ℝ := mobiusEval M₁ y
  set r₂ : ℝ := mobiusEval M₂ y
  set r₃ : ℝ := mobiusEval M₃ y
  have hr1_eq : r₁ ^ 3 - r₁ ^ 2 - 2 * r₁ + 1 = 0 := by
    have : (1 : ℝ) * r₁ ^ 3 + (-1 : ℝ) * r₁ ^ 2 + (-2 : ℝ) * r₁ + 1 = 0 := by
      simpa [r₁, M₁, hy_eq] using hr1
    linarith
  have hr2_eq : r₂ ^ 3 - r₂ ^ 2 - 2 * r₂ + 1 = 0 := by
    have : (1 : ℝ) * r₂ ^ 3 + (-1 : ℝ) * r₂ ^ 2 + (-2 : ℝ) * r₂ + 1 = 0 := by
      simpa [r₂, M₂, hy_eq] using hr2
    linarith
  have hr3_eq : r₃ ^ 3 - r₃ ^ 2 - 2 * r₃ + 1 = 0 := by
    have : (1 : ℝ) * r₃ ^ 3 + (-1 : ℝ) * r₃ ^ 2 + (-2 : ℝ) * r₃ + 1 = 0 := by
      simpa [r₃, M₃, hy_eq] using hr3
    linarith
  have hr1_neg : r₁ < 0 := by
    have hval : r₁ = (y - 6) / (y + 3) := by simp [r₁, M₁]; ring
    rw [hval]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hr2_bounds : 0 < r₂ ∧ r₂ < 1 := by
    have hval : r₂ = (1 / 9 : ℝ) * y + 1 / 3 := by simp [r₂, M₂]
    rw [hval]; constructor <;> linarith
  have hr3_gt : 1 < r₃ := by
    have hval : r₃ = -9 / (y - 6) := by simp [r₃, M₃]; ring
    rw [hval, one_lt_div_of_neg (by linarith)]; linarith
  have hcf1' : IsOfContinuedFractionType r₁ := by simpa [r₁, M₁, hy_eq] using hcf1
  have hcf2' : IsOfContinuedFractionType r₂ := by simpa [r₂, M₂, hy_eq] using hcf2
  have hcf3' : IsOfContinuedFractionType r₃ := by simpa [r₃, M₃, hy_eq] using hcf3
  refine ⟨⟨r₁, r₂, r₃, hr1_neg, hr2_bounds.1, hr2_bounds.2, hr3_gt,
    hr1_eq, hr2_eq, hr3_eq, rfl, rfl, rfl, hcf1', hcf2', hcf3'⟩, ?_⟩
  intro β₁ β₂ β₃ h12 h23 hb1 hb2 hb3
  obtain ⟨e1, e2, e3⟩ := monic_cubic_strict_triple_eq
    (by linarith : r₁ < r₂) (by linarith : r₂ < r₃)
    (by linarith : r₁ ^ 3 + (-1 : ℝ) * r₁ ^ 2 + (-2 : ℝ) * r₁ + 1 = 0)
    (by linarith : r₂ ^ 3 + (-1 : ℝ) * r₂ ^ 2 + (-2 : ℝ) * r₂ + 1 = 0)
    (by linarith : r₃ ^ 3 + (-1 : ℝ) * r₃ ^ 2 + (-2 : ℝ) * r₃ + 1 = 0)
    h12 h23
    (by linarith : β₁ ^ 3 + (-1 : ℝ) * β₁ ^ 2 + (-2 : ℝ) * β₁ + 1 = 0)
    (by linarith : β₂ ^ 3 + (-1 : ℝ) * β₂ ^ 2 + (-2 : ℝ) * β₂ + 1 = 0)
    (by linarith : β₃ ^ 3 + (-1 : ℝ) * β₃ ^ 2 + (-2 : ℝ) * β₃ + 1 = 0)
  exact ⟨e1, e2, e3, e1 ▸ hcf1', e2 ▸ hcf2', e3 ▸ hcf3'⟩

/-- Discriminant `148` for `x^3 + x^2 - 3x - 1`. -/
theorem discPos148_discr : (⟨1, 1, -3, -1⟩ : Cubic ℚ).discr = 148 := by rw [Cubic.discr]; norm_num

/-- Cubic ratio `-1000` for `x^3 + x^2 - 3x - 1`. -/
theorem discPos148_cubicRatio : cubicRatio (⟨1, 1, -3, -1⟩ : Cubic ℚ) = -1000 := by
  rw [cubicRatio_def]; norm_num

/-- Iterated `phiParam` values for discriminant `148`. -/
theorem discPos148_phiParam :
    phiParam (6750 : ℝ) = ((1687500 / 249001 : ℚ) : ℝ) ∧
      phiParam ((1687500 / 249001 : ℚ) : ℝ) = ((105468750000 / 15376248001 : ℚ) : ℝ) := by
  rw [phiParam_def, phiParam_def]; constructor <;> norm_num

private lemma discPos148_root_neg_interval {x : ℝ}
    (hx : x ^ 3 + x ^ 2 - 3 * x - 1 = 0) (hlt : x < -1 / 2) : -3 < x ∧ x < -2 := by
  by_contra hnot
  rcases le_or_gt x (-3) with h3 | hgt3
  · nlinarith [sq_nonneg (x - 1)]
  · have hge2 : -2 ≤ x := by by_contra hlt2; exact hnot ⟨hgt3, lt_of_not_ge hlt2⟩
    rcases le_or_gt x (-1) with h1 | hgt1
    · nlinarith
    · nlinarith

private lemma discPos148_root_pos_interval {x : ℝ}
    (hx : x ^ 3 + x ^ 2 - 3 * x - 1 = 0) (hgt : -1 / 6 < x) : 1 < x ∧ x < 2 := by
  by_contra hnot
  rcases le_or_gt 2 x with h2 | hlt2
  · nlinarith [sq_nonneg (x + 1)]
  · have hle1 : x ≤ 1 := by by_contra hgt1; exact hnot ⟨lt_of_not_ge hgt1, hlt2⟩
    rcases le_or_gt x 0 with h0 | hpos
    · nlinarith [sq_nonneg x]
    · nlinarith [sq_nonneg x]

/-- For `x^3 + x^2 - 3x - 1 = 0`, the three real roots satisfy `-3 < β₁ < -2`, `-1 < β₂ < 0`,
`1 < β₃ < 2`, match `M₂ · S(6750)`, `M₃ · S(1687500 / 249001)`,
`M₁ · S(105468750000 / 15376248001)`, and all belong to `𝒞`. -/
theorem discPos148_example :
    let c₂ : ℚ := 6750
    let c₃ : ℚ := 1687500 / 249001
    let c₁ : ℚ := 105468750000 / 15376248001
    let M₂ := gl2OfRat (1 / 45) (-1 / 3) 0 1 (by norm_num)
    let M₃ := gl2OfRat (-499) 600 1497 (-2250) (by norm_num)
    let M₁ := gl2OfRat (-496004) 1121250 1860015 (-2801250) (by norm_num)
    (∃ β₁ β₂ β₃ : ℝ,
      -3 < β₁ ∧ β₁ < -2 ∧ -1 < β₂ ∧ β₂ < 0 ∧ 1 < β₃ ∧ β₃ < 2 ∧
      β₁ ^ 3 + β₁ ^ 2 - 3 * β₁ - 1 = 0 ∧
      β₂ ^ 3 + β₂ ^ 2 - 3 * β₂ - 1 = 0 ∧
      β₃ ^ 3 + β₃ ^ 2 - 3 * β₃ - 1 = 0 ∧
      β₂ = mobiusEval M₂ (cubicHypergeomSeries (c₂ : ℝ)) ∧
      β₃ = mobiusEval M₃ (cubicHypergeomSeries (c₃ : ℝ)) ∧
      β₁ = mobiusEval M₁ (cubicHypergeomSeries (c₁ : ℝ)) ∧
      IsOfContinuedFractionType β₁ ∧
      IsOfContinuedFractionType β₂ ∧
      IsOfContinuedFractionType β₃) ∧
    (∀ β₁ β₂ β₃ : ℝ, β₁ < β₂ → β₂ < β₃ →
      β₁ ^ 3 + β₁ ^ 2 - 3 * β₁ - 1 = 0 →
      β₂ ^ 3 + β₂ ^ 2 - 3 * β₂ - 1 = 0 →
      β₃ ^ 3 + β₃ ^ 2 - 3 * β₃ - 1 = 0 →
      β₂ = mobiusEval M₂ (cubicHypergeomSeries (c₂ : ℝ)) ∧
      β₃ = mobiusEval M₃ (cubicHypergeomSeries (c₃ : ℝ)) ∧
      β₁ = mobiusEval M₁ (cubicHypergeomSeries (c₁ : ℝ)) ∧
      IsOfContinuedFractionType β₁ ∧
      IsOfContinuedFractionType β₂ ∧
      IsOfContinuedFractionType β₃) := by
  intro c₂ c₃ c₁ M₂ M₃ M₁
  have hc2_q : (27 / 4 : ℚ) < |c₂| := by dsimp [c₂]; norm_num
  have hc3_q : (27 / 4 : ℚ) < |c₃| := by dsimp [c₃]; norm_num
  have hc1_q : (27 / 4 : ℚ) < |c₁| := by dsimp [c₁]; norm_num
  obtain ⟨hy2_gt, hy2_lt⟩ := cubicHypergeomSeries_mem_Ioo_of_gt
    (c := (c₂ : ℝ)) (by dsimp [c₂]; norm_num)
  obtain ⟨hy3_gt, hy3_lt⟩ := cubicHypergeomSeries_mem_Ioo_of_gt
    (c := (c₃ : ℝ)) (by dsimp [c₃]; norm_num)
  obtain ⟨hy1_gt, hy1_lt⟩ := cubicHypergeomSeries_mem_Ioo_of_gt
    (c := (c₁ : ℝ)) (by dsimp [c₁]; norm_num)
  obtain ⟨hr2, _, hcf2⟩ := mobiusEval_hypergeom_root_and_cf (cQ := c₂)
    (a := 1 / 45) (b := -1 / 3) (c' := 0) (d := 1) (A₃ := 1) (A₂ := 1) (A₁ := -3) (A₀ := -1)
    (by norm_num) hc2_q (Or.inl ⟨rfl, by norm_num⟩)
    (by norm_num) (by dsimp [c₂]; norm_num) (by dsimp [c₂]; norm_num)
  obtain ⟨hr3, _, hcf3⟩ := mobiusEval_hypergeom_root_and_cf (cQ := c₃)
    (a := -499) (b := 600) (c' := 1497) (d := -2250) (A₃ := 1) (A₂ := 1) (A₁ := -3) (A₀ := -1)
    (by norm_num) hc3_q (Or.inr ⟨by norm_num, by dsimp [c₃]; norm_num⟩)
    (by norm_num) (by dsimp [c₃]; norm_num) (by dsimp [c₃]; norm_num)
  obtain ⟨hr1, _, hcf1⟩ := mobiusEval_hypergeom_root_and_cf (cQ := c₁)
    (a := -496004) (b := 1121250) (c' := 1860015) (d := -2801250)
    (A₃ := 1) (A₂ := 1) (A₁ := -3) (A₀ := -1)
    (by norm_num) hc1_q (Or.inr ⟨by norm_num, by dsimp [c₁]; norm_num⟩)
    (by norm_num) (by dsimp [c₁]; norm_num) (by dsimp [c₁]; norm_num)
  set y₂ : ℝ := cubicHypergeomSeries (c₂ : ℝ)
  set y₃ : ℝ := cubicHypergeomSeries (c₃ : ℝ)
  set y₁ : ℝ := cubicHypergeomSeries (c₁ : ℝ)
  set s₂ : ℝ := mobiusEval M₂ y₂
  set s₃ : ℝ := mobiusEval M₃ y₃
  set s₁ : ℝ := mobiusEval M₁ y₁
  have hs2_cub : s₂ ^ 3 + 1 * s₂ ^ 2 + (-3 : ℝ) * s₂ + (-1 : ℝ) = 0 := by
    simpa [s₂, M₂, y₂] using hr2
  have hs3_cub : s₃ ^ 3 + 1 * s₃ ^ 2 + (-3 : ℝ) * s₃ + (-1 : ℝ) = 0 := by
    simpa [s₃, M₃, y₃] using hr3
  have hs1_cub : s₁ ^ 3 + 1 * s₁ ^ 2 + (-3 : ℝ) * s₁ + (-1 : ℝ) = 0 := by
    simpa [s₁, M₁, y₁] using hr1
  have hs1_eq : s₁ ^ 3 + s₁ ^ 2 - 3 * s₁ - 1 = 0 := by linarith
  have hs2_eq : s₂ ^ 3 + s₂ ^ 2 - 3 * s₂ - 1 = 0 := by linarith
  have hs3_eq : s₃ ^ 3 + s₃ ^ 2 - 3 * s₃ - 1 = 0 := by linarith
  have hs2_ioo : -1 < s₂ ∧ s₂ < 0 := by
    have hval : s₂ = (1 / 45 : ℝ) * y₂ - 1 / 3 := by simp [s₂, M₂]; ring
    rw [hval]; constructor <;> linarith
  have hs3_gt : -1 / 6 < s₃ := by
    have hval : s₃ = (-499 * y₃ + 600) / (1497 * y₃ - 2250) := by simp [s₃, M₃]; ring
    rw [hval, lt_div_iff_of_neg (by linarith)]; linarith
  have hs1_lt : s₁ < -1 / 2 := by
    have hval : s₁ = (-496004 * y₁ + 1121250) / (1860015 * y₁ - 2801250) := by
      simp [s₁, M₁]; ring
    rw [hval, div_lt_iff_of_neg (by linarith)]; linarith
  have hs1_ioo : -3 < s₁ ∧ s₁ < -2 := discPos148_root_neg_interval hs1_eq hs1_lt
  have hs3_ioo : 1 < s₃ ∧ s₃ < 2 := discPos148_root_pos_interval hs3_eq hs3_gt
  refine ⟨⟨s₁, s₂, s₃, hs1_ioo.1, hs1_ioo.2, hs2_ioo.1, hs2_ioo.2, hs3_ioo.1, hs3_ioo.2,
    hs1_eq, hs2_eq, hs3_eq, rfl, rfl, rfl, hcf1, hcf2, hcf3⟩, ?_⟩
  intro β₁ β₂ β₃ h12 h23 hb1 hb2 hb3
  obtain ⟨e1, e2, e3⟩ := monic_cubic_strict_triple_eq
    (by linarith : s₁ < s₂) (by linarith : s₂ < s₃) hs1_cub hs2_cub hs3_cub
    h12 h23
    (by linarith : β₁ ^ 3 + 1 * β₁ ^ 2 + (-3 : ℝ) * β₁ + (-1 : ℝ) = 0)
    (by linarith : β₂ ^ 3 + 1 * β₂ ^ 2 + (-3 : ℝ) * β₂ + (-1 : ℝ) = 0)
    (by linarith : β₃ ^ 3 + 1 * β₃ ^ 2 + (-3 : ℝ) * β₃ + (-1 : ℝ) = 0)
  exact ⟨e2, e3, e1, e1 ▸ hcf1, e2 ▸ hcf2, e3 ▸ hcf3⟩

private lemma cbrtTwo_pow_three : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma cbrtTwo_unique_real_root {x : ℝ} (hx : x ^ 3 - 2 = 0) :
    x = (2 : ℝ) ^ (1 / 3 : ℝ) := by
  set β : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have hβ_cub : β ^ 3 - 2 = 0 := by rw [cbrtTwo_pow_three, sub_self]
  have hdiff : x ^ 3 - 2 - (β ^ 3 - 2) = (x - β) * ((x + β / 2) ^ 2 + 3 * β ^ 2 / 4) := by ring
  rw [hx, hβ_cub, sub_zero] at hdiff
  rcases mul_eq_zero.mp hdiff.symm with hsub | _
  · exact sub_eq_zero.mp hsub
  · exfalso; nlinarith [sq_nonneg (x + β / 2), sq_pos_of_pos hβ_pos]

/-- Intermediate reduction for `β = 2^(1/3)`: `α = -(β^2 + β)` satisfies `α^3 - 6*α + 6 = 0`,
and `γ = α^2 + (3/2)*α - 4` satisfies `γ^3 + (3/2)*γ + 1/4 = 0` with cubic ratio `8`. -/
theorem cbrtTwo_intermediate :
    let β : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
    let α := -(β ^ 2 + β)
    let γ := α ^ 2 + (3 / 2 : ℝ) * α - 4
    β ^ 3 - 2 = 0 ∧ α ^ 3 - 6 * α + 6 = 0 ∧
      γ ^ 3 + (3 / 2 : ℝ) * γ + 1 / 4 = 0 ∧
      cubicRatio (⟨1, 0, 3 / 2, 1 / 4⟩ : Cubic ℚ) = 8 := by
  intro β α γ
  have hβ : β ^ 3 - 2 = 0 := by rw [cbrtTwo_pow_three, sub_self]
  have hα : α ^ 3 - 6 * α + 6 = 0 := by
    dsimp [α]; linear_combination -(β ^ 3 + 3 * β ^ 2 + 3 * β + 3) * hβ
  have hγ : γ ^ 3 + (3 / 2 : ℝ) * γ + 1 / 4 = 0 := by
    dsimp [γ]; linear_combination (α ^ 3 + (9 / 2) * α ^ 2 + (3 / 4) * α - 93 / 8) * hα
  exact ⟨hβ, hα, hγ, by rw [cubicRatio_def]; norm_num⟩

/-- Exact representation `2^(1/3) = M · S(-54)` for `M = [[-1, 6], [1, 3]]`, with
`2^(1/3) ∈ 𝒞` and explicit fractional continued fraction convergence. -/
theorem cbrtTwo_mobius_example :
    let β : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
    let M := gl2OfRat (-1) 6 1 3 (by norm_num)
    β = mobiusEval M (cubicHypergeomSeries (-54 : ℝ)) ∧
      IsOfContinuedFractionType β ∧
      IsPolynomialType (mobiusFracCF (-54) (-1) 6 1 3) ∧
      Tendsto (fun n : ℕ ↦ ((mobiusFracCF (-54) (-1) 6 1 3).convs n : ℝ))
        atTop (𝓝 β) := by
  intro β M
  have hc : (27 / 4 : ℚ) < |(-54 : ℚ)| := by norm_num
  obtain ⟨hroot, hden, hcf⟩ := mobiusEval_hypergeom_root_and_cf (cQ := -54)
    (a := -1) (b := 6) (c' := 1) (d := 3) (A₃ := 1) (A₂ := 0) (A₁ := 0) (A₀ := -2)
    (by norm_num) hc (Or.inr ⟨by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num) (by norm_num)
  have hcast : ((-54 : ℚ) : ℝ) = -54 := by norm_num
  rw [hcast] at hroot hden hcf
  set x : ℝ := mobiusEval M (cubicHypergeomSeries (-54 : ℝ))
  have hx_cub : x ^ 3 - 2 = 0 := by
    have : (1 : ℝ) * x ^ 3 + 0 * x ^ 2 + 0 * x + (-2 : ℝ) = 0 := by simpa [x, M] using hroot
    linarith
  have hβ_eq : β = mobiusEval M (cubicHypergeomSeries (-54 : ℝ)) :=
    (cbrtTwo_unique_real_root hx_cub).symm
  have hcf' : IsOfContinuedFractionType β := by rw [hβ_eq]; simpa [x] using hcf
  have hpoly : IsPolynomialType (mobiusFracCF (-54) (-1) 6 1 3) :=
    mobiusFracCF_isPolynomialType hc (by norm_num) (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ ((mobiusFracCF (-54) (-1) 6 1 3).convs n : ℝ))
      atTop (𝓝 β) := by
    have ht := tendsto_mobiusFracCF_convs (c := -54) (A := -1) (B := 6) (C := 1) (D := 3)
      hc (by norm_num) (by rwa [hcast])
    have hval : (((-1 : ℚ) : ℝ) * cubicHypergeomSeries ((-54 : ℚ) : ℝ) + ((6 : ℚ) : ℝ)) /
        (((1 : ℚ) : ℝ) * cubicHypergeomSeries ((-54 : ℚ) : ℝ) + ((3 : ℚ) : ℝ)) = β := by
      rw [hcast, hβ_eq]; simp [M]
    rwa [hval] at ht
  exact ⟨hβ_eq, hcf', hpoly, htend⟩

/-! ### Hypergeometric binomial expansions and continued fraction for $\sqrt[3]{2}$ -/

private lemma cbrtTwo_of_binomial {c a x : ℝ} (hx : |x| < 1)
    (hpow : c ^ 3 * (1 + x) ^ (3 * a) = 2) :
    HasSum (fun n : ℕ ↦ c * (Ring.choose a n * x ^ n)) ((2 : ℝ) ^ (1 / 3 : ℝ)) := by
  have hx_eb : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
    exact hx
  have hsum := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hx_eb
  have hsum' : HasSum (fun n : ℕ ↦ Ring.choose a n * x ^ n) ((1 + x) ^ a) := by
    have hcongr : (fun n : ℕ ↦ binomialSeries ℝ a n fun _ : Fin n ↦ x) =
        fun n : ℕ ↦ Ring.choose a n * x ^ n := by
      ext n; rw [binomialSeries_apply, smul_eq_mul]; simp
    rwa [hcongr, zero_add] at hsum
  have h1x_pos : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  have hy_cub : (c * (1 + x) ^ a) ^ 3 - 2 = 0 := by
    have hmul : ((1 + x) ^ a) ^ 3 = (1 + x) ^ (3 * a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1x_pos.le]; congr 1; ring
    rw [mul_pow, hmul, hpow, sub_self]
  rw [← cbrtTwo_unique_real_root hy_cub]
  exact hsum'.mul_left c

/-- Binomial series identity `2^(1/3) = ∑ binom(-1/3, n) * (-1/2)^n`. -/
theorem cbrtTwo_hasSum_neg_half :
    HasSum (fun n : ℕ ↦ Ring.choose (-1 / 3 : ℝ) n * (-1 / 2 : ℝ) ^ n)
      ((2 : ℝ) ^ (1 / 3 : ℝ)) := by
  simpa using cbrtTwo_of_binomial (c := 1) (a := -1 / 3) (x := -1 / 2) (by norm_num) (by norm_num)

/-- Infinite-sum form `∑' n, binom(-1/3, n) * (-1/2)^n = 2^(1/3)`. -/
theorem cbrtTwo_tsum_neg_half :
    (∑' n : ℕ, Ring.choose (-1 / 3 : ℝ) n * (-1 / 2 : ℝ) ^ n) = (2 : ℝ) ^ (1 / 3 : ℝ) :=
  cbrtTwo_hasSum_neg_half.tsum_eq

/-- Binomial series identity `2^(1/3) = (4/3) * ∑ binom(-1/3, n) * (5/27)^n`. -/
theorem cbrtTwo_hasSum_five_div_27 :
    HasSum (fun n : ℕ ↦ (4 / 3 : ℝ) * (Ring.choose (-1 / 3 : ℝ) n * (5 / 27 : ℝ) ^ n))
      ((2 : ℝ) ^ (1 / 3 : ℝ)) :=
  cbrtTwo_of_binomial (c := 4 / 3) (a := -1 / 3) (x := 5 / 27) (by norm_num) (by norm_num)

/-- Infinite-sum form `(4/3) * ∑' n, binom(-1/3, n) * (5/27)^n = 2^(1/3)`. -/
theorem cbrtTwo_tsum_five_div_27 :
    (∑' n : ℕ, (4 / 3 : ℝ) * (Ring.choose (-1 / 3 : ℝ) n * (5 / 27 : ℝ) ^ n)) =
      (2 : ℝ) ^ (1 / 3 : ℝ) :=
  cbrtTwo_hasSum_five_div_27.tsum_eq

/-- Binomial series identity `2^(1/3) = (5/4) * ∑ binom(1/3, n) * (3/125)^n`. -/
theorem cbrtTwo_hasSum_three_div_125 :
    HasSum (fun n : ℕ ↦ (5 / 4 : ℝ) * (Ring.choose (1 / 3 : ℝ) n * (3 / 125 : ℝ) ^ n))
      ((2 : ℝ) ^ (1 / 3 : ℝ)) :=
  cbrtTwo_of_binomial (c := 5 / 4) (a := 1 / 3) (x := 3 / 125) (by norm_num) (by norm_num)

/-- Infinite-sum form `(5/4) * ∑' n, binom(1/3, n) * (3/125)^n = 2^(1/3)`. -/
theorem cbrtTwo_tsum_three_div_125 :
    (∑' n : ℕ, (5 / 4 : ℝ) * (Ring.choose (1 / 3 : ℝ) n * (3 / 125 : ℝ) ^ n)) =
      (2 : ℝ) ^ (1 / 3 : ℝ) :=
  cbrtTwo_hasSum_three_div_125.tsum_eq

/-- Binomial series identity `2^(1/3) = (5/4) * ∑ binom(-1/3, n) * (-3/128)^n`. -/
theorem cbrtTwo_hasSum_neg_three_div_128 :
    HasSum (fun n : ℕ ↦ (5 / 4 : ℝ) * (Ring.choose (-1 / 3 : ℝ) n * (-3 / 128 : ℝ) ^ n))
      ((2 : ℝ) ^ (1 / 3 : ℝ)) :=
  cbrtTwo_of_binomial (c := 5 / 4) (a := -1 / 3) (x := -3 / 128) (by norm_num) (by norm_num)

/-- Infinite-sum form `(5/4) * ∑' n, binom(-1/3, n) * (-3/128)^n = 2^(1/3)`. -/
theorem cbrtTwo_tsum_neg_three_div_128 :
    (∑' n : ℕ, (5 / 4 : ℝ) * (Ring.choose (-1 / 3 : ℝ) n * (-3 / 128 : ℝ) ^ n)) =
      (2 : ℝ) ^ (1 / 3 : ℝ) :=
  cbrtTwo_hasSum_neg_three_div_128.tsum_eq

/-- Partial denominators `a(n)` for the direct continued fraction of `2^(1/3)`:
`a(0) = 1`, `a(1) = 6`, and `a(n) = 9n - 2` for `n ≥ 2`. -/
def cbrtTwoA : ℕ → ℚ
  | 0 => 1
  | 1 => 6
  | n + 2 => 9 * ((n + 2 : ℕ) : ℚ) - 2

/-- Unfolding formula for `cbrtTwoA`. -/
theorem cbrtTwoA_def (n : ℕ) :
    cbrtTwoA n = match n with
      | 0 => 1 | 1 => 6 | k + 2 => 9 * ((k + 2 : ℕ) : ℚ) - 2 := by rcases n with _ | _ | k <;> rfl

/-- Evaluation of `cbrtTwoA` at `0`. -/
@[simp, grind =]
theorem cbrtTwoA_zero : cbrtTwoA 0 = 1 := by rfl

/-- Evaluation of `cbrtTwoA` at `1`. -/
@[simp, grind =]
theorem cbrtTwoA_one : cbrtTwoA 1 = 6 := by rfl

/-- Evaluation of `cbrtTwoA` at `n + 2`. -/
@[simp, grind =]
theorem cbrtTwoA_add_two (n : ℕ) : cbrtTwoA (n + 2) = 9 * ((n + 2 : ℕ) : ℚ) - 2 := by rfl

/-- Partial numerators `b(n)` for the direct continued fraction of `2^(1/3)`:
`b(0) = 1` and `b(n) = -6n(3n + 1)` for `n ≥ 1`. -/
def cbrtTwoB : ℕ → ℚ
  | 0 => 1
  | n + 1 => -6 * ((n + 1 : ℕ) : ℚ) * (3 * ((n + 1 : ℕ) : ℚ) + 1)

/-- Unfolding formula for `cbrtTwoB`. -/
theorem cbrtTwoB_def (n : ℕ) :
    cbrtTwoB n = match n with
      | 0 => 1 | k + 1 => -6 * ((k + 1 : ℕ) : ℚ) * (3 * ((k + 1 : ℕ) : ℚ) + 1) := by
  cases n <;> rfl

/-- Evaluation of `cbrtTwoB` at `0`. -/
@[simp, grind =]
theorem cbrtTwoB_zero : cbrtTwoB 0 = 1 := by rfl

/-- Evaluation of `cbrtTwoB` at `n + 1`. -/
@[simp, grind =]
theorem cbrtTwoB_succ (n : ℕ) :
    cbrtTwoB (n + 1) = -6 * ((n + 1 : ℕ) : ℚ) * (3 * ((n + 1 : ℕ) : ℚ) + 1) := by rfl

/-- Direct Euler-transformed polynomial continued fraction for `2^(1/3)`. -/
def cbrtTwoCF : GenContFract ℚ := ofCohenSeq cbrtTwoA cbrtTwoB

/-- Unfolding formula for `cbrtTwoCF`. -/
theorem cbrtTwoCF_def : cbrtTwoCF = ofCohenSeq cbrtTwoA cbrtTwoB := by rfl

private def cbrtTwoRatioSeq (n : ℕ) : ℚ :=
  (3 * ((n + 1 : ℕ) : ℚ) - 2) / (6 * ((n + 1 : ℕ) : ℚ))

private def cbrtTwoScaleSeq (n : ℕ) : ℚ := 6 * ((n + 1 : ℕ) : ℚ)

private lemma seq_get?_ofStream {α : Type*} (f : ℕ → α) (n : ℕ) :
    (Stream'.Seq.ofStream f).get? n = some (f n) := rfl

private lemma cbrtTwoCF_eq_equivTransform :
    cbrtTwoCF =
      (GenContFract.euler 1 (Stream'.Seq.ofStream cbrtTwoRatioSeq)).equivTransform
        cbrtTwoScaleSeq := by
  ext n : 2
  · simp [cbrtTwoCF_def, GenContFract.equivTransform_h]
  · cases n with
    | zero =>
      simp only [cbrtTwoCF_def, ofCohenSeq_s_get?, GenContFract.equivTransform_s_zero,
        GenContFract.euler_s_zero, seq_get?_ofStream, Option.map_some, Option.some.injEq,
        GenContFract.Pair.mk.injEq, zero_add, cbrtTwoB_zero, cbrtTwoA_one]
      dsimp [cbrtTwoScaleSeq, cbrtTwoRatioSeq]; norm_num
    | succ k =>
      simp only [cbrtTwoCF_def, ofCohenSeq_s_get?, GenContFract.equivTransform_s_succ,
        GenContFract.euler_s_succ, seq_get?_ofStream, Option.map_some, Option.some.injEq,
        GenContFract.Pair.mk.injEq, cbrtTwoB_succ, cbrtTwoA_add_two]
      dsimp [cbrtTwoScaleSeq, cbrtTwoRatioSeq]; push_cast
      constructor <;> (field_simp; ring)

private lemma ring_choose_rat_succ (r : ℚ) (n : ℕ) :
    Ring.choose r (n + 1) = Ring.choose r n * (r - n) / ((n + 1 : ℕ) : ℚ) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r n
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose r (n + 1)
  have hstep : (_root_.descPochhammer ℤ (n + 1)).smeval r =
      (_root_.descPochhammer ℤ n).smeval r * (r - n) := by
    rw [_root_.descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp
  rw [h2, h1] at hstep
  simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul] at hstep
  have hfn : ((n.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hn1, ← mul_left_inj' hfn]
  linear_combination hstep

private lemma prod_cbrtTwoRatioSeq (i : ℕ) :
    ∏ j ∈ Finset.range (i + 1), cbrtTwoRatioSeq j =
      Ring.choose (-1 / 3 : ℚ) (i + 1) * (-1 / 2 : ℚ) ^ (i + 1) := by
  induction i with
  | zero =>
    rw [Finset.prod_range_one]
    dsimp [cbrtTwoRatioSeq]
    rw [Ring.choose_one_right]
    norm_num
  | succ i ih =>
    rw [Finset.prod_range_succ, ih, ring_choose_rat_succ _ (i + 1), pow_succ]
    dsimp [cbrtTwoRatioSeq]
    push_cast
    have hden : ((i : ℚ) + 1 + 1) ≠ 0 := by positivity
    field_simp; ring

/-- The continued fraction `cbrtTwoCF` is of polynomial type. -/
theorem cbrtTwoCF_isPolynomialType : IsPolynomialType cbrtTwoCF := by
  let A : Polynomial ℚ := Polynomial.C 9 * Polynomial.X - Polynomial.C 2
  let B : Polynomial ℚ := Polynomial.C (-6) * Polynomial.X * (3 * Polynomial.X + 1)
  rw [cbrtTwoCF_def]
  refine isPolynomialType_ofCohenSeq (A := A) (B := B) (N := 1) (fun n ↦ ?_) ?_ (fun n hn ↦ ?_)
  · cases n with
    | zero => simp
    | succ k =>
      rw [cbrtTwoB_succ]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (by positivity)
  · rw [eventually_atTop]
    refine ⟨0, fun n _ ↦ ?_⟩
    cases n with
    | zero => simp
    | succ k =>
      rw [cbrtTwoA_add_two]
      have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      push_cast; linarith
  · cases n with
    | zero => omega
    | succ k =>
      rw [cbrtTwoA_add_two, cbrtTwoB_succ]
      dsimp [A, B]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      exact ⟨trivial, trivial⟩

/-- The `n`-th convergent of `cbrtTwoCF` equals the `n`-th partial sum of the binomial
expansion `(1 - 1/2)^(-1/3)`. -/
theorem cbrtTwoCF_convs_eq_partialSum (n : ℕ) :
    cbrtTwoCF.convs n =
      ∑ i ∈ Finset.range (n + 1), Ring.choose (-1 / 3 : ℚ) i * (-1 / 2 : ℚ) ^ i := by
  have hscale_ne : ∀ k : ℕ, cbrtTwoScaleSeq k ≠ 0 := fun k ↦ by
    dsimp [cbrtTwoScaleSeq]; positivity
  rw [cbrtTwoCF_eq_equivTransform, GenContFract.convs_equivTransform_eq hscale_ne,
    GenContFract.convs_euler, Finset.sum_range_succ']
  simp only [Ring.choose_zero_right, pow_zero, mul_one, seq_get?_ofStream, Option.getD_some,
    prod_cbrtTwoRatioSeq]
  ring

/-- The convergents of `cbrtTwoCF` converge to `2^(1/3)`. -/
theorem tendsto_cbrtTwoCF_convs :
    Tendsto (fun n : ℕ ↦ (cbrtTwoCF.convs n : ℝ)) atTop (𝓝 ((2 : ℝ) ^ (1 / 3 : ℝ))) := by
  have hconv : ∀ n : ℕ, (cbrtTwoCF.convs n : ℝ) =
      ∑ i ∈ Finset.range (n + 1), Ring.choose (-1 / 3 : ℝ) i * (-1 / 2 : ℝ) ^ i := by
    intro n
    rw [cbrtTwoCF_convs_eq_partialSum n]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap : ((Ring.choose (-1 / 3 : ℚ) i : ℚ) : ℝ) = Ring.choose (-1 / 3 : ℝ) i := by
      simpa using Ring.map_choose (algebraMap ℚ ℝ) (-1 / 3 : ℚ) i
    rw [hmap]
  simp_rw [hconv]
  exact (cbrtTwo_hasSum_neg_half.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- `2^(1/3)` is of continued fraction type via the explicit Section 5 continued fraction
`cbrtTwoCF`. -/
theorem cbrtTwo_isOfContinuedFractionType :
    IsOfContinuedFractionType ((2 : ℝ) ^ (1 / 3 : ℝ)) :=
  (isOfContinuedFractionType_iff _).mpr ⟨cbrtTwoCF, cbrtTwoCF_isPolynomialType,
    eventually_dens_ne_zero_of_tendsto_ne_zero
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 3)).ne' tendsto_cbrtTwoCF_convs,
    tendsto_cbrtTwoCF_convs⟩

/-! ### Non-vacuity witness for cubic algebraic number hypotheses -/

private lemma minpoly_eq_of_cubic_no_rat_root {x : ℝ} {P : Polynomial ℚ}
    (hP_mon : P.Monic) (hP_deg : P.natDegree = 3)
    (hP_eval : Polynomial.aeval x P = 0)
    (hP_no_root : ∀ q : ℚ, P.eval q ≠ 0) :
    minpoly ℚ x = P := by
  have hx_int : IsIntegral ℚ x := ⟨P, hP_mon, hP_eval⟩
  obtain ⟨q, hq⟩ := minpoly.dvd ℚ x hP_eval
  set m : Polynomial ℚ := minpoly ℚ x
  have hm_mon : m.Monic := minpoly.monic hx_int
  have hm_pos : 0 < m.natDegree := minpoly.natDegree_pos hx_int
  have hq_ne : q ≠ 0 := fun h0 ↦ hP_mon.ne_zero (by rw [hq, h0, mul_zero])
  have hdeg_sum : P.natDegree = m.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hm_mon.ne_zero hq_ne]
  have hq_mon : q.Monic := by
    have hlc : P.leadingCoeff = m.leadingCoeff * q.leadingCoeff := by
      rw [hq, Polynomial.leadingCoeff_mul]
    rw [hP_mon.leadingCoeff, hm_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  by_cases hq0 : q.natDegree = 0
  · rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq0, mul_one]
  · exfalso
    have hlin_factor : ∃ L : Polynomial ℚ, L.Monic ∧ L.natDegree = 1 ∧ L ∣ P := by
      rcases (by omega : m.natDegree = 1 ∨ q.natDegree = 1) with hm1 | hq1
      · exact ⟨m, hm_mon, hm1, ⟨q, hq⟩⟩
      · exact ⟨q, hq_mon, hq1, ⟨m, by rw [hq, mul_comm]⟩⟩
    obtain ⟨L, hL_mon, hL_deg, hL_dvd⟩ := hlin_factor
    have hL_eq : L = Polynomial.X + Polynomial.C (L.coeff 0) := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hL_deg)
      have hlc : L.coeff 1 = 1 := hL_deg ▸ hL_mon.leadingCoeff
      rwa [hlc, Polynomial.C_1, one_mul] at hlin
    have hL_root : L.eval (-L.coeff 0) = 0 := by
      rw [hL_eq]
      simp
    exact hP_no_root (-L.coeff 0)
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hL_dvd hL_root)

private lemma cbrtTwo_poly_no_rat_root (q : ℚ) :
    (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ)).eval q ≠ 0 := by
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  intro hq
  have hq3 : q ^ 3 = 2 := sub_eq_zero.mp hq
  have hrat : (q.num : ℚ) = q * q.den :=
    (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q)
  have hq_num : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    calc (q.num : ℚ) ^ 3 = q ^ 3 * (q.den : ℚ) ^ 3 := by rw [hrat]; ring
      _ = 2 * (q.den : ℚ) ^ 3 := by rw [hq3]
  have hz : (q.num ^ 3 : ℤ) = 2 * (q.den : ℤ) ^ 3 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact hq_num
  have hnat : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    have habs := congrArg Int.natAbs hz
    simpa [Int.natAbs_pow, Int.natAbs_mul] using habs
  obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 3, hnat⟩
  rw [hk, mul_pow] at hnat
  have hden3 : q.den ^ 3 = 2 * (2 * k ^ 3) := by linarith
  have h2_den : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow ⟨2 * k ^ 3, hden3⟩
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h2_one : 2 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨k, hk⟩ h2_den
  omega

private lemma discPos49_poly_no_rat_root (q : ℚ) :
    (Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) * Polynomial.X + 1).eval q ≠ 0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  intro hq
  have hrat : (q.num : ℚ) = q * q.den :=
    (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q)
  have hq_hom : (q.num : ℚ) ^ 3 - (q.num : ℚ) ^ 2 * (q.den : ℚ) -
      2 * (q.num : ℚ) * (q.den : ℚ) ^ 2 + (q.den : ℚ) ^ 3 = 0 := by
    calc (q.num : ℚ) ^ 3 - (q.num : ℚ) ^ 2 * (q.den : ℚ) -
          2 * (q.num : ℚ) * (q.den : ℚ) ^ 2 + (q.den : ℚ) ^ 3
        = (q ^ 3 - q ^ 2 - 2 * q + 1) * (q.den : ℚ) ^ 3 := by rw [hrat]; ring
      _ = 0 := by rw [hq, zero_mul]
  have hz : (q.num : ℤ) ^ 3 - (q.num : ℤ) ^ 2 * (q.den : ℤ) -
      2 * (q.num : ℤ) * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3 = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact hq_hom
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hnum_dvd_den : q.num.natAbs ∣ q.den ^ 3 := by
    have hdvd : q.num ∣ (q.den : ℤ) ^ 3 :=
      ⟨-(q.num : ℤ) ^ 2 + (q.num : ℤ) * (q.den : ℤ) + 2 * (q.den : ℤ) ^ 2, by linarith⟩
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd
  have hnum_eq1 : q.num.natAbs = 1 :=
    Nat.dvd_one.mp ((hcop.pow_right 3).dvd_of_dvd_mul_left (by simpa using hnum_dvd_den))
  have hden_dvd_num : q.den ∣ q.num.natAbs ^ 3 := by
    have hdvd : (q.den : ℤ) ∣ (q.num : ℤ) ^ 3 :=
      ⟨(q.num : ℤ) ^ 2 + 2 * (q.num : ℤ) * (q.den : ℤ) - (q.den : ℤ) ^ 2, by linarith⟩
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd
  have hden_eq1 : q.den = 1 :=
    Nat.dvd_one.mp ((hcop.symm.pow_right 3).dvd_of_dvd_mul_left (by simpa using hden_dvd_num))
  have hq_pm : q = 1 ∨ q = -1 := by
    have h1 : (q.num : ℚ) = q := by simpa [hden_eq1] using hrat
    rcases Int.natAbs_eq_iff.mp hnum_eq1 with hpos | hneg
    · left; rw [← h1, hpos]; norm_num
    · right; rw [← h1, hneg]; norm_num
  rcases hq_pm with rfl | rfl <;> norm_num at hq

/-- Joint non-vacuity witness for the degree-`3` real algebraic number hypotheses of
`cubic_algNum_isOfContinuedFractionType` and `cubic_algNum_exists_asymptotic_cf` in both the
non-totally-real (`2^(1/3)`, minimal polynomial `X^3 - 2`, discriminant `-108 < 0`) and
totally-real (discriminant `49 > 0`, minimal polynomial `X^3 - X^2 - 2X + 1`) regimes. -/
theorem cubic_algNum_nonvacuity :
    (∃ u : ℝ, IsIntegral ℚ u ∧ (minpoly ℚ u).natDegree = 3 ∧
      (polyToCubic (minpoly ℚ u)).discr < 0 ∧
      ¬ NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({u} : Set ℝ)) ∧
      IsOfContinuedFractionType u) ∧
    (∃ u : ℝ, IsIntegral ℚ u ∧ (minpoly ℚ u).natDegree = 3 ∧
      0 < (polyToCubic (minpoly ℚ u)).discr ∧
      NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({u} : Set ℝ)) ∧
      IsOfContinuedFractionType u) := by
  refine ⟨?_, ?_⟩
  · set β : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
    set P : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C 2
    have hP_mon : P.Monic := by
      dsimp [P]
      rw [sub_eq_add_neg, ← Polynomial.C_neg]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    have hP_deg : P.natDegree = 3 := by dsimp [P]; compute_degree!
    have hP_eval : Polynomial.aeval β P = 0 := by
      dsimp [P, β]
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast,
        Rat.cast_ofNat]
      rw [cbrtTwo_pow_three, sub_self]
    have hβ_int : IsIntegral ℚ β := ⟨P, hP_mon, hP_eval⟩
    have hβ_min : minpoly ℚ β = P :=
      minpoly_eq_of_cubic_no_rat_root hP_mon hP_deg hP_eval cbrtTwo_poly_no_rat_root
    have hβ_deg : (minpoly ℚ β).natDegree = 3 := by rw [hβ_min, hP_deg]
    have hβ_disc : (polyToCubic (minpoly ℚ β)).discr < 0 := by
      have hp : polyToCubic (minpoly ℚ β) = ⟨1, 0, 0, -2⟩ := by
        rw [hβ_min, polyToCubic_def]
        dsimp [P]
        ext <;> simp
      rw [hp, Cubic.discr]
      norm_num
    have hβ_ntr : ¬ NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({β} : Set ℝ)) := by
      rw [← discr_pos_iff_isTotallyReal hβ_int hβ_deg]
      linarith
    exact ⟨β, hβ_int, hβ_deg, hβ_disc, hβ_ntr, cubic_algNum_isOfContinuedFractionType hβ_int hβ_deg⟩
  · obtain ⟨⟨β₁, _, _, _, _, _, _, hβ₁_eq, _, _, _, _, _, _, _, _⟩, _⟩ := discPos49_example
    set P : Polynomial ℚ :=
      Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + 1
    have hP_mon : P.Monic := by
      rw [show P = Polynomial.X ^ 3 + (-Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + 1) by
        dsimp [P]; ring]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    have hP_deg : P.natDegree = 3 := by dsimp [P]; compute_degree!
    have hP_eval : Polynomial.aeval β₁ P = 0 := by
      dsimp [P]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X,
        Polynomial.aeval_C, eq_ratCast, Rat.cast_ofNat]
      exact hβ₁_eq
    have hβ_int : IsIntegral ℚ β₁ := ⟨P, hP_mon, hP_eval⟩
    have hβ_min : minpoly ℚ β₁ = P :=
      minpoly_eq_of_cubic_no_rat_root hP_mon hP_deg hP_eval discPos49_poly_no_rat_root
    have hβ_deg : (minpoly ℚ β₁).natDegree = 3 := by rw [hβ_min, hP_deg]
    have hβ_disc : 0 < (polyToCubic (minpoly ℚ β₁)).discr := by
      have hp : polyToCubic (minpoly ℚ β₁) = ⟨1, -1, -2, 1⟩ := by
        rw [hβ_min, polyToCubic_def]
        dsimp [P]
        ext <;> simp [Polynomial.coeff_one]
      rw [hp, discPos49_discr]
      norm_num
    have hβ_tr : NumberField.IsTotallyReal (IntermediateField.adjoin ℚ ({β₁} : Set ℝ)) :=
      (discr_pos_iff_isTotallyReal hβ_int hβ_deg).mp hβ_disc
    exact ⟨β₁, hβ_int, hβ_deg, hβ_disc, hβ_tr, cubic_algNum_isOfContinuedFractionType hβ_int hβ_deg⟩

/-! ### Formal counterexamples to minor source-preprint discrepancies -/

/-- Counterexample to the inequality `C > c > 27/2` for `c > 27/2`, where `C = phiParam c`:
at `c = 54 > 27/2`, `phiParam 54 = 12 < 27/2 < 54`, and at `c = 27`, `phiParam 27 = 27`. -/
theorem erratum_phiParam_gt_self_counterexample :
    27 / 2 < (54 : ℝ) ∧ phiParam 54 = 12 ∧ phiParam 54 < 27 / 2 ∧
      phiParam 54 < 54 ∧ phiParam 27 = 27 := by
  rw [phiParam_def, phiParam_def]; norm_num

/-- Counterexamples to the printed continued-fraction formulas: at `c = 27`, the printed partial
numerator `b(0) = 6c` and quadratic term `a(2)` disagree with `cubicEulerCF 27` (yielding first
convergent `2 ≠ 28 / 27` and mismatched pair `s.get? 1`), `mobiusFracB 27 1 0 2 1 1 = 6 ≠ 6 * 27`,
and at `(A, B, C, D, y) = (1, 0, 2, 1, S(27))`,
`A / C + (-(A * D - B * C) / C) / (y + D / C) ≠ (A * y + B) / (C * y + D)`. -/
theorem erratum_sec4_printed_cf_counterexample :
    let gPrinted := ofCohenSeq
      (fun n ↦ match n with
        | 0 => (1 : ℚ)
        | 1 => 6 * 27
        | k + 2 => (4 * 27 + 27) * ((k + 2 : ℕ) : ℚ) ^ 2 -
            (27 * 27 - 2) * ((k + 2 : ℕ) : ℚ) + 6 * 27)
      (fun n ↦ match n with
        | 0 => (6 * 27 : ℚ)
        | k + 1 => -6 * 27 * ((k + 1 : ℕ) : ℚ) * (2 * ((k + 1 : ℕ) : ℚ) + 1) *
            (3 * ((k + 1 : ℕ) : ℚ) + 1) * (3 * ((k + 1 : ℕ) : ℚ) + 2))
    let y : ℝ := cubicHypergeomSeries 27
    gPrinted.convs 1 = 2 ∧
      (cubicEulerCF 27).convs 1 = 28 / 27 ∧
      gPrinted.convs 1 ≠ (cubicEulerCF 27).convs 1 ∧
      gPrinted.s.get? 1 ≠ (cubicEulerCF 27).s.get? 1 ∧
      mobiusFracB 27 1 0 2 1 1 ≠ 6 * 27 ∧
      1 < y ∧ y < 3 / 2 ∧
      (1 / 2 : ℝ) + (-(1 * 1 - 0 * 2 : ℝ) / 2) / (y + 1 / 2) ≠
        ((1 : ℝ) * y + 0) / ((2 : ℝ) * y + 1) := by
  intro gPrinted y
  have hg_s0 : gPrinted.s.get? 0 = some ⟨6 * 27, 6 * 27⟩ := by simp [gPrinted]
  have hg_conv1 : gPrinted.convs 1 = 2 := by
    rw [GenContFract.conv_eq_num_div_den, GenContFract.first_num_eq hg_s0,
      GenContFract.first_den_eq hg_s0]
    simp [gPrinted]; norm_num
  have he_s0 : (cubicEulerCF 27).s.get? 0 = some ⟨6, 6 * 27⟩ := by simp [cubicEulerCF_def]
  have he_conv1 : (cubicEulerCF 27).convs 1 = 28 / 27 := by
    rw [GenContFract.conv_eq_num_div_den, GenContFract.first_num_eq he_s0,
      GenContFract.first_den_eq he_s0]
    simp [cubicEulerCF_def]; norm_num
  have hs1_ne : gPrinted.s.get? 1 ≠ (cubicEulerCF 27).s.get? 1 := by
    have h1 : gPrinted.s.get? 1 = some ⟨-6 * 27 * 1 * 3 * 4 * 5, -752⟩ := by
      simp [gPrinted]; norm_num
    have h2 : (cubicEulerCF 27).s.get? 1 = some ⟨-6 * 27 * 1 * 3 * 4 * 5, 600⟩ := by
      simp [cubicEulerCF_def]; norm_num
    rw [h1, h2]
    intro heq
    have hden := congrArg (fun p : GenContFract.Pair ℚ ↦ p.b) (Option.some.inj heq)
    norm_num at hden
  have hmb1 : mobiusFracB 27 1 0 2 1 1 ≠ 6 * 27 := by simp
  obtain ⟨hy_gt, hy_lt⟩ := cubicHypergeomSeries_mem_Ioo_of_gt (by norm_num : (27 / 4 : ℝ) < 27)
  have halg : (1 / 2 : ℝ) + (-(1 * 1 - 0 * 2 : ℝ) / 2) / (y + 1 / 2) ≠
      ((1 : ℝ) * y + 0) / ((2 : ℝ) * y + 1) := by
    intro heq
    have hd1 : y + 1 / 2 ≠ 0 := by dsimp [y]; linarith
    have hd2 : (2 : ℝ) * y + 1 ≠ 0 := by dsimp [y]; linarith
    field_simp [hd1, hd2] at heq
    linarith
  refine ⟨hg_conv1, he_conv1, ?_, hs1_ne, hmb1, hy_gt, hy_lt, halg⟩
  rw [hg_conv1, he_conv1]; norm_num

/-- Counterexample to the printed discriminant and sign in the `x^3 + x + 1` example:
`disc(x^3 + x + 1) = -31 ≠ -23`, and for the unique real root `β` of `x^3 + x + 1 = 0`
(with `α = -β`, `u = α^2 - α + 2/3`), `(3*u - 5)/(3*u + 4) = β ≠ α`. -/
theorem erratum_disc_neg31_counterexample :
    (⟨1, 0, 1, 1⟩ : Cubic ℚ).discr = -31 ∧
      (⟨1, 0, 1, 1⟩ : Cubic ℚ).discr ≠ -23 ∧
      ∃ β : ℝ, β ^ 3 + β + 1 = 0 ∧
        let α := -β
        let u := α ^ 2 - α + 2 / 3
        (3 * u - 5) / (3 * u + 4) = β ∧ (3 * u - 5) / (3 * u + 4) ≠ α := by
  refine ⟨discNeg31_discr, by rw [discNeg31_discr]; norm_num, ?_⟩
  obtain ⟨β, hβ, _⟩ := discNeg31_example
  refine ⟨β, hβ.1, ?_⟩
  intro α u
  obtain ⟨_, _, _, _, hmob_β, _⟩ := discNeg31_intermediate hβ.1
  have hβ_ne : β ≠ 0 := fun h0 ↦ by have h1 := hβ.1; rw [h0] at h1; norm_num at h1
  refine ⟨hmob_β, ?_⟩
  rw [hmob_β]
  dsimp [α]
  intro hneg
  exact hβ_ne (by linarith)

/-- Counterexample to the printed linear coefficient `α * d` in binomial differentiation:
at `u = 2`, `d = 3`, `α = 2^(-1/3)`, we have `u * α^d = 1` and
`u * d * α^(d - 1) = d / α ≠ α * d`. -/
theorem erratum_sec5_derivative_coeff_counterexample :
    let u : ℝ := 2
    let d : ℕ := 3
    let α : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
    u * α ^ d = 1 ∧
      u * (d : ℝ) * α ^ (d - 1) = (d : ℝ) / α ∧
      u * (d : ℝ) * α ^ (d - 1) ≠ α * (d : ℝ) := by
  intro u d α
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα3 : α ^ 3 = 1 / 2 := by
    dsimp [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hu3 : u * α ^ d = 1 := by change u * α ^ 3 = 1; rw [hα3]; dsimp [u]; norm_num
  have hd_eq : u * (d : ℝ) * α ^ (d - 1) = (d : ℝ) / α := by
    change u * (3 : ℝ) * α ^ 2 = (3 : ℝ) / α
    rw [eq_div_iff hα_pos.ne']
    have h : u * (3 : ℝ) * α ^ 2 * α = 3 * (u * α ^ 3) := by ring
    rw [h, show u * α ^ 3 = 1 from hu3, mul_one]
  refine ⟨hu3, hd_eq, ?_⟩
  intro heq
  rw [hd_eq] at heq
  change (3 : ℝ) / α = α * (3 : ℝ) at heq
  have hsq : α ^ 2 = 1 := by
    have h1 : (3 : ℝ) = α * (3 : ℝ) * α := by
      calc (3 : ℝ) = ((3 : ℝ) / α) * α := (div_mul_cancel₀ _ hα_pos.ne').symm
        _ = (α * (3 : ℝ)) * α := by rw [heq]
    nlinarith
  have hcub : α ^ 3 = α := by
    calc α ^ 3 = α ^ 2 * α := by ring
      _ = 1 * α := by rw [hsq]
      _ = α := one_mul α
  rw [hα3] at hcub
  rw [← hcub] at hsq
  norm_num at hsq

end Papers.arxiv_2502_19575
