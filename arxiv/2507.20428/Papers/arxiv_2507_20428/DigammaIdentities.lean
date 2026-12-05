module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A BBP-type formula for the
   remainder of the Madhava-Gregory-Leibniz series", arXiv:2507.20428,
   https://arxiv.org/abs/2507.20428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Papers.arxiv_2507_20428.Defs

import PaperLib.Analysis.SpecialFunctions.DigammaMultiplication
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Digamma Identities for the Madhava-Gregory-Leibniz Remainder

This module establishes the alternating reciprocal series transformation in terms of the digamma
function, Gauss's multiplication formula in averaged form, the resulting digamma representations
of `4 * leibnizRemainder n`, and the analytic digamma difference function `digammaQuarterDiff`,
verified under standard Lean axioms.

## Main declarations

* `tendsto_alternating_reciprocal_eq_digamma`,
  `tendsto_alternating_reciprocal_real_eq_digamma`: alternating reciprocal series formula in terms
  of `ψ((z + 1) / 2) - ψ(z / 2)` for `0 < z.re` and its specialization to `0 < x` on `ℝ`.
* `digamma_nat_mul_eq_avg`, `digamma_nat_mul_eq_avg_of_re_pos`, `real_digamma_nat_mul_eq_avg`,
  `real_digamma_nat_mul_eq_avg_of_pos`: Gauss's multiplication formula for `Complex.digamma` and
  `Real.digamma` written as an average over `m` translates plus `log m`.
* `four_mul_leibnizRemainder_eq_digamma`, `four_mul_leibnizRemainder_eq_complex_digamma`,
  `four_mul_leibnizRemainder_eq_avg_digamma`: real, complex, and `m = 8` averaged digamma
  expressions for `4 * leibnizRemainder n`.
* `digammaQuarterDiff`, `digammaQuarterDiff_def`,
  `four_mul_leibnizRemainder_eq_digammaQuarterDiff`: the complex digamma quarter-step difference
  `z ↦ ψ((z + 3) / 4) - ψ((z + 1) / 4)` and its evaluation at `2 * n`.

## Source correspondence

Formalizes the digamma identities from `BBPP_V16.tex`
(`arXiv:2507.20428`):
* Section 2, `\label{lem:alt-digamma}` (L94–100): `tendsto_alternating_reciprocal_eq_digamma`,
  `tendsto_alternating_reciprocal_real_eq_digamma`.
* Section 2, `\label{lem:gauss}` (L102–108): `digamma_nat_mul_eq_avg`,
  `digamma_nat_mul_eq_avg_of_re_pos`, `real_digamma_nat_mul_eq_avg`,
  `real_digamma_nat_mul_eq_avg_of_pos`.
* Section 3, `\label{eq:Rn-digamma}` (L112–115): `four_mul_leibnizRemainder_eq_digamma`,
  `four_mul_leibnizRemainder_eq_complex_digamma`.
* Section 3, `\label{eq:Rn-avg}` (L116–119): `four_mul_leibnizRemainder_eq_avg_digamma`.
* Section 5, `f(z) = \psi((z + 3)/4) - \psi((z + 1)/4)` (L188–189): `digammaQuarterDiff`,
  `digammaQuarterDiff_def`, `four_mul_leibnizRemainder_eq_digammaQuarterDiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_20428

open Filter Topology

/-! ### 1. Alternating Reciprocal Series via Digamma -/

private lemma ne_neg_nat_of_re_pos {w : ℂ} (hw : 0 < w.re) (m : ℕ) : w ≠ -(m : ℂ) := by
  intro hm
  have hre := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma add_nat_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) (t : ℕ) : (t : ℂ) + z ≠ 0 := by
  intro ht
  have hre := congrArg Complex.re ht
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) t]

private lemma tendsto_alternating_reciprocal_term_zero {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun t : ℕ ↦ (-1 : ℂ) ^ t / ((t : ℂ) + z)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hmaj : Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + z.re)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop z.re tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) hmaj
  have hre_pos : 0 < (t : ℝ) + z.re := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hre_le : (t : ℝ) + z.re ≤ ‖(t : ℂ) + z‖ := by
    simpa only [Complex.add_re, Complex.natCast_re] using Complex.re_le_norm ((t : ℂ) + z)
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, one_div]
  exact inv_anti₀ hre_pos hre_le

/-- Alternating reciprocal series identity in the right half-plane `0 < z.re`:
`∑_{t=0}^∞ (-1)^t / (t + z) = (1 / 2) * (ψ((z + 1) / 2) - ψ(z / 2))`. -/
theorem tendsto_alternating_reciprocal_eq_digamma {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, (-1 : ℂ) ^ t / ((t : ℂ) + z))
      atTop (𝓝 ((1 / 2 : ℂ) * (Complex.digamma ((z + 1) / 2) - Complex.digamma (z / 2)))) := by
  have hz0_re : 0 < (z / 2).re := by simp [hz]
  have hz1_re : 0 < ((z + 1) / 2).re := by simp; linarith
  have hpsi0 := Complex.digamma_eq_gaussSeries (ne_neg_nat_of_re_pos hz0_re)
  have hpsi1 := Complex.digamma_eq_gaussSeries (ne_neg_nat_of_re_pos hz1_re)
  have hs0 := (Complex.summable_gaussSeries (z / 2)).hasSum
  have hs1 := (Complex.summable_gaussSeries ((z + 1) / 2)).hasSum
  have hdiff : HasSum
      (fun k : ℕ ↦ (1 / 2 : ℂ) *
        ((1 / ((k : ℂ) + 1) - 1 / ((z + 1) / 2 + k)) -
         (1 / ((k : ℂ) + 1) - 1 / (z / 2 + k))))
      ((1 / 2 : ℂ) * (Complex.digamma ((z + 1) / 2) - Complex.digamma (z / 2))) := by
    have hsub := hs1.sub hs0
    have hlim : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((z + 1) / 2 + n))) -
        (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z / 2 + n))) =
        Complex.digamma ((z + 1) / 2) - Complex.digamma (z / 2) := by
      rw [hpsi1, hpsi0]
      ring
    rw [hlim] at hsub
    exact hsub.mul_left (1 / 2 : ℂ)
  have hblocks : HasSum
      (fun k : ℕ ↦ ∑ j ∈ Finset.range 2,
        (-1 : ℂ) ^ (2 * k + j) / (((2 * k + j : ℕ) : ℂ) + z))
      ((1 / 2 : ℂ) * (Complex.digamma ((z + 1) / 2) - Complex.digamma (z / 2))) := by
    refine hdiff.congr_fun fun k ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hp0 : (-1 : ℂ) ^ (2 * k + 0) = 1 := by
      rw [add_zero, pow_mul]
      norm_num
    have hp1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have hd0 : z / 2 + (k : ℂ) ≠ 0 := by
      intro hk
      have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd1 : (z + 1) / 2 + (k : ℂ) ≠ 0 := by
      intro hk
      have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd20 : ((2 * k + 0 : ℕ) : ℂ) + z ≠ 0 := add_nat_ne_zero_of_re_pos hz (2 * k + 0)
    have hd21 : ((2 * k + 1 : ℕ) : ℂ) + z ≠ 0 := add_nat_ne_zero_of_re_pos hz (2 * k + 1)
    rw [hp0, hp1]
    push_cast
    field_simp
    ring
  exact tendsto_sum_range_of_hasSum_blocks
    (tendsto_alternating_reciprocal_term_zero hz) (by norm_num : 0 < 2) hblocks

/-- Real specialization of the alternating reciprocal series identity for `0 < x`:
`∑_{t=0}^∞ (-1)^t / (t + x) = (1 / 2) * (ψ((x + 1) / 2) - ψ(x / 2))`. -/
theorem tendsto_alternating_reciprocal_real_eq_digamma {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, (-1 : ℝ) ^ t / ((t : ℝ) + x))
      atTop (𝓝 ((1 / 2 : ℝ) * (Real.digamma ((x + 1) / 2) - Real.digamma (x / 2)))) := by
  have hz : 0 < (x : ℂ).re := by simpa using hx
  have hC := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_alternating_reciprocal_eq_digamma hz)
  have hlim :
      ((1 / 2 : ℂ) * (Complex.digamma (((x : ℂ) + 1) / 2) - Complex.digamma ((x : ℂ) / 2))).re =
      (1 / 2 : ℝ) * (Real.digamma ((x + 1) / 2) - Real.digamma (x / 2)) := by
    have h1 : ((x : ℂ) + 1) / 2 = (((x + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.digamma_ofReal, Complex.digamma_ofReal]
    rw [show (1 / 2 : ℂ) * ((Real.digamma ((x + 1) / 2) : ℂ) - (Real.digamma (x / 2) : ℂ)) =
        (((1 / 2 : ℝ) * (Real.digamma ((x + 1) / 2) - Real.digamma (x / 2)) : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_re _
  rw [hlim] at hC
  refine hC.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  have hsum : ∑ t ∈ Finset.range N, (-1 : ℂ) ^ t / ((t : ℂ) + (x : ℂ)) =
      ((∑ t ∈ Finset.range N, (-1 : ℝ) ^ t / ((t : ℝ) + x) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsum, Complex.ofReal_re]

/-! ### 2. Gauss's Multiplication Formula in Averaged Form -/

/-- Gauss's multiplication formula for `Complex.digamma` in averaged form at regular points
`m * z ∉ -ℕ`. -/
theorem digamma_nat_mul_eq_avg {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : ∀ k : ℕ, (m : ℂ) * z + k ≠ 0) :
    Complex.digamma ((m : ℂ) * z) =
      (1 / (m : ℂ)) * ∑ r ∈ Finset.range m, Complex.digamma (z + (r : ℂ) / m) +
        Complex.log (m : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmul := Complex.sum_range_digamma_add_div hm hz
  rw [hmul]
  field_simp
  ring

/-- Gauss's multiplication formula for `Complex.digamma` in averaged form on the right half-plane
`0 < z.re`. -/
theorem digamma_nat_mul_eq_avg_of_re_pos {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma ((m : ℂ) * z) =
      (1 / (m : ℂ)) * ∑ r ∈ Finset.range m, Complex.digamma (z + (r : ℂ) / m) +
        Complex.log (m : ℂ) := by
  refine digamma_nat_mul_eq_avg hm fun k hk ↦ ?_
  have hre := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero, Complex.zero_re] at hre
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  linarith [mul_pos hm_pos hz, Nat.cast_nonneg (α := ℝ) k]

/-- Gauss's multiplication formula for `Real.digamma` in averaged form at regular real points
`m * x ∉ -ℕ`. -/
theorem real_digamma_nat_mul_eq_avg {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : ∀ k : ℕ, (m : ℝ) * x + k ≠ 0) :
    Real.digamma ((m : ℝ) * x) =
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, Real.digamma (x + (r : ℝ) / m) +
        Real.log (m : ℝ) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmul := Real.sum_range_digamma_add_div hm hx
  rw [hmul]
  field_simp
  ring

/-- Gauss's multiplication formula for `Real.digamma` in averaged form for `0 < x`. -/
theorem real_digamma_nat_mul_eq_avg_of_pos {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    Real.digamma ((m : ℝ) * x) =
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, Real.digamma (x + (r : ℝ) / m) +
        Real.log (m : ℝ) :=
  real_digamma_nat_mul_eq_avg hm (fun k ↦ by positivity)

/-! ### 3. Digamma Identities for the Leibniz Remainder -/

/-- Exact evaluation of `4 * leibnizRemainder n` as a difference of real digamma values:
`4 * Rₙ = (-1)^n * (ψ((2n + 3)/4) - ψ((2n + 1)/4))`. -/
theorem four_mul_leibnizRemainder_eq_digamma (n : ℕ) :
    4 * leibnizRemainder n =
      (-1 : ℝ) ^ n *
        (Real.digamma ((2 * (n : ℝ) + 3) / 4) - Real.digamma ((2 * (n : ℝ) + 1) / 4)) := by
  have hpos : (0 : ℝ) < (2 * (n : ℝ) + 1) / 2 := by positivity
  have h1 := tendsto_sum_leibnizRemainder_half n
  have h2 := tendsto_alternating_reciprocal_real_eq_digamma hpos
  have heq := tendsto_nhds_unique h1 h2
  have ha1 : ((2 * (n : ℝ) + 1) / 2 + 1) / 2 = (2 * (n : ℝ) + 3) / 4 := by ring
  have ha2 : ((2 * (n : ℝ) + 1) / 2) / 2 = (2 * (n : ℝ) + 1) / 4 := by ring
  rw [ha1, ha2] at heq
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    4 * leibnizRemainder n
        = (2 * (-1 : ℝ) ^ n) * (2 * (-1 : ℝ) ^ n * leibnizRemainder n) := by
      calc
        4 * leibnizRemainder n
            = 4 * 1 * leibnizRemainder n := by ring
        _ = 4 * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * leibnizRemainder n := by rw [hsq]
        _ = (2 * (-1 : ℝ) ^ n) * (2 * (-1 : ℝ) ^ n * leibnizRemainder n) := by ring
    _ = (2 * (-1 : ℝ) ^ n) *
          ((1 / 2 : ℝ) *
            (Real.digamma ((2 * (n : ℝ) + 3) / 4) - Real.digamma ((2 * (n : ℝ) + 1) / 4))) := by
      rw [heq]
    _ = (-1 : ℝ) ^ n *
          (Real.digamma ((2 * (n : ℝ) + 3) / 4) - Real.digamma ((2 * (n : ℝ) + 1) / 4)) := by
      ring

/-- Complex evaluation of `4 * leibnizRemainder n` in terms of `Complex.digamma`. -/
theorem four_mul_leibnizRemainder_eq_complex_digamma (n : ℕ) :
    (4 * leibnizRemainder n : ℂ) =
      (-1 : ℂ) ^ n *
        (Complex.digamma ((2 * (n : ℂ) + 3) / 4) - Complex.digamma ((2 * (n : ℂ) + 1) / 4)) := by
  have hR := congrArg ((↑) : ℝ → ℂ) (four_mul_leibnizRemainder_eq_digamma n)
  have h1 : (((2 * (n : ℝ) + 3) / 4 : ℝ) : ℂ) = (2 * (n : ℂ) + 3) / 4 := by push_cast; ring
  have h2 : (((2 * (n : ℝ) + 1) / 4 : ℝ) : ℂ) = (2 * (n : ℂ) + 1) / 4 := by push_cast; ring
  push_cast at hR
  rwa [← Complex.digamma_ofReal, ← Complex.digamma_ofReal, h1, h2] at hR

/-- Averaged digamma formula for `4 * leibnizRemainder n` obtained via Gauss's multiplication
formula with `m = 8`. -/
theorem four_mul_leibnizRemainder_eq_avg_digamma (n : ℕ) :
    4 * leibnizRemainder n =
      ((-1 : ℝ) ^ n / 8) *
        ∑ r ∈ Finset.range 8,
          (Real.digamma ((2 * (n : ℝ) + 3) / 32 + (r : ℝ) / 8) -
           Real.digamma ((2 * (n : ℝ) + 1) / 32 + (r : ℝ) / 8)) := by
  have h3 := real_digamma_nat_mul_eq_avg (by norm_num : 0 < 8)
    (fun k ↦ by positivity : ∀ k : ℕ, (8 : ℝ) * ((2 * (n : ℝ) + 3) / 32) + k ≠ 0)
  have h1 := real_digamma_nat_mul_eq_avg (by norm_num : 0 < 8)
    (fun k ↦ by positivity : ∀ k : ℕ, (8 : ℝ) * ((2 * (n : ℝ) + 1) / 32) + k ≠ 0)
  push_cast at h3 h1
  rw [show (8 : ℝ) * ((2 * (n : ℝ) + 3) / 32) = (2 * (n : ℝ) + 3) / 4 by ring] at h3
  rw [show (8 : ℝ) * ((2 * (n : ℝ) + 1) / 32) = (2 * (n : ℝ) + 1) / 4 by ring] at h1
  rw [four_mul_leibnizRemainder_eq_digamma, h3, h1]
  have hsub :
      ((1 / (8 : ℝ)) *
          ∑ r ∈ Finset.range 8, Real.digamma ((2 * (n : ℝ) + 3) / 32 + (r : ℝ) / 8) +
        Real.log (8 : ℝ)) -
      ((1 / (8 : ℝ)) *
          ∑ r ∈ Finset.range 8, Real.digamma ((2 * (n : ℝ) + 1) / 32 + (r : ℝ) / 8) +
        Real.log (8 : ℝ)) =
      (1 / 8 : ℝ) *
        ∑ r ∈ Finset.range 8,
          (Real.digamma ((2 * (n : ℝ) + 3) / 32 + (r : ℝ) / 8) -
           Real.digamma ((2 * (n : ℝ) + 1) / 32 + (r : ℝ) / 8)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  ring

/-- The complex digamma quarter-step difference `ψ((z + 3) / 4) - ψ((z + 1) / 4)`. -/
noncomputable def digammaQuarterDiff (z : ℂ) : ℂ :=
  Complex.digamma ((z + 3) / 4) - Complex.digamma ((z + 1) / 4)

/-- Definitional unfolding of `digammaQuarterDiff`. -/
theorem digammaQuarterDiff_def (z : ℂ) :
    digammaQuarterDiff z = Complex.digamma ((z + 3) / 4) - Complex.digamma ((z + 1) / 4) := by
  rfl

/-- Evaluation of `digammaQuarterDiff` at even integers `2 * n`:
`(4 * Rₙ : ℂ) = (-1)^n * digammaQuarterDiff (2 * n)`. -/
theorem four_mul_leibnizRemainder_eq_digammaQuarterDiff (n : ℕ) :
    (4 * leibnizRemainder n : ℂ) = (-1 : ℂ) ^ n * digammaQuarterDiff (2 * (n : ℂ)) := by
  rw [digammaQuarterDiff_def, four_mul_leibnizRemainder_eq_complex_digamma]

end Papers.arxiv_2507_20428
