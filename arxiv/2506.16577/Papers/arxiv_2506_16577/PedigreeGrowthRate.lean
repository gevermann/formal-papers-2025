module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Heinrich Mora, Noah A. Rosenberg, "An
   nth-cousin mating model and the n-anacci numbers", arXiv:2506.16577 (v1),
   https://arxiv.org/abs/2506.16577v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.KBonacci.TribonacciRatio
public import Papers.arxiv_2506_16577.RecurrenceEquivalence
public import Papers.arxiv_2506_16577.SingularityAsymptotics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Asymptotic Pedigree Growth Rates, $n$-anacci Equivalence, and Limit Behavior

This module formalizes the generation-by-generation asymptotic growth rate
$r_g = \lim_{t \to \infty} (A_t / A_{t-1})$ of the $n$th-cousin pedigree ancestor sequence
($g = n + 1$), its characteristic-polynomial characterization, its equality with the asymptotic
growth rate of the $n$-anacci sequence and the reciprocal $1 / c_n$ of the smallest-modulus
singularity of $G_g(z)$ and $F_n(z)$, and its strict monotone convergence from the golden ratio
$\phi = (1 + \sqrt{5}) / 2$ toward $2$ as $n \to \infty$, from Elisa Heinrich Mora and Noah A.
Rosenberg, *An $n$th-cousin mating model and the $n$-anacci numbers* (`arXiv:2506.16577v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_16577.pedigreeGrowthRate`,
  `Papers.arxiv_2506_16577.nAnacciGrowthRate`: asymptotic consecutive-generation ratio limits
  $r_g = \lim_{t \to \infty} (A_t / A_{t-1})$ and
  $\lim_{t \to \infty} (f_t^{(n)} / f_{t-1}^{(n)})$.
* `Papers.arxiv_2506_16577.exists_pos_tendsto_ancestors_div_pow`,
  `Papers.arxiv_2506_16577.tendsto_ancestors_ratio`,
  `Papers.arxiv_2506_16577.tendsto_ancestors_succ_div`,
  `Papers.arxiv_2506_16577.pedigreeGrowthRate_succ_eq_inv_minSingularity`,
  `Papers.arxiv_2506_16577.minSingularity_eq_one_div_pedigreeGrowthRate`: exponential Binet
  asymptotic $A_t / r_{n+1}^t \to C > 0$ for $n \ge 2$, unconditional ratio convergence
  $A_t / A_{t-1} \to r_g$ for all $g \ge 0$, and reciprocal singularity law $c_n = 1 / r_{n+1}$
  for $n \ge 1$.
* `Papers.arxiv_2506_16577.tendsto_nAnacci_ratio`,
  `Papers.arxiv_2506_16577.nAnacciGrowthRate_eq_inv_minSingularity`,
  `Papers.arxiv_2506_16577.pedigreeGrowthRate_succ_eq_nAnacciGrowthRate`: convergence of the
  $n$-anacci consecutive ratios and exact identity $r_{n+1} = \mathrm{nAnacciGrowthRate}\;n$ for
  all $n \ge 1$.
* `Papers.arxiv_2506_16577.pedigreeCharPoly_succ_eq_mul`,
  `Papers.arxiv_2506_16577.pedigreeGrowthRate_pow_eq`,
  `Papers.arxiv_2506_16577.isGreatest_pedigreeCharPoly_root`,
  `Papers.arxiv_2506_16577.isGreatest_characteristic_eq`: polynomial factorization
  $X^{n+1} - 2 X^n + 1 = (X - 1) P_n(X)$ and characterization of $r_g$ as the largest real root of
  $r^g = 2 r^{g-1} - 1$ for $g \ge 1$.
* `Papers.arxiv_2506_16577.pedigreeGrowthRate_zero`,
  `Papers.arxiv_2506_16577.pedigreeGrowthRate_one`,
  `Papers.arxiv_2506_16577.pedigreeGrowthRate_two`,
  `Papers.arxiv_2506_16577.pedigreeGrowthRate_three_eq_goldenRatio`,
  `Papers.arxiv_2506_16577.pedigreeGrowthRate_three_eq_one_add_sqrt_five_div_two`,
  `Papers.arxiv_2506_16577.pedigreeGrowthRate_four_eq_tribonacciConstant`,
  `Papers.arxiv_2506_16577.pedigreeGrowthRate_lt_succ`,
  `Papers.arxiv_2506_16577.strictMonoOn_pedigreeGrowthRate`,
  `Papers.arxiv_2506_16577.tendsto_pedigreeGrowthRate_atTop`,
  `Papers.arxiv_2506_16577.table1_growth_rate_bounds`: closed forms for outbred, sib,
  first-cousin ($r_2 = 1$), second-cousin ($r_3 = \phi = (1 + \sqrt{5}) / 2$), and third-cousin
  ($r_4 = \tau$) pedigrees, strict monotone increase toward $2$, and four-decimal Table 1 bounds.

## Source correspondence

* Abstract and Section 1:
  `exists_pos_tendsto_ancestors_div_pow`, `pedigreeGrowthRate_succ_eq_nAnacciGrowthRate`,
  `pedigreeGrowthRate_three_eq_goldenRatio`,
  `pedigreeGrowthRate_three_eq_one_add_sqrt_five_div_two`, `pedigreeGrowthRate_lt_succ`,
  `strictMonoOn_pedigreeGrowthRate`, `goldenRatio_le_pedigreeGrowthRate`,
  `tendsto_pedigreeGrowthRate_atTop`.
* Section 2.2, equation (3), and Table 1: `pedigreeGrowthRate`, `pedigreeGrowthRate_def`,
  `nAnacciGrowthRate`,
  `nAnacciGrowthRate_def`, `tendsto_outbredAncestors_ratio`, `pedigreeGrowthRate_zero`,
  `pedigreeGrowthRate_one`, `pedigreeGrowthRate_two`,
  `pedigreeGrowthRate_four_eq_tribonacciConstant`, `pedigreeCharPoly_succ_eq_mul`,
  `eval_pedigreeCharPoly_pedigreeGrowthRate`, `pedigreeGrowthRate_pow_eq`,
  `isGreatest_pedigreeCharPoly_root`, `isGreatest_characteristic_eq`, `lt_pedigreeGrowthRate_iff`,
  `pedigreeGrowthRate_lt_iff`, `table1_growth_rate_bounds`.
* Section 5 and Proposition 4, and Section 6:
  `tendsto_ancestors_succ_ratio_inv_minSingularity`, `tendsto_ancestors_ratio`,
  `tendsto_ancestors_succ_div`, `pedigreeGrowthRate_succ_eq_inv_minSingularity`,
  `minSingularity_eq_one_div_pedigreeGrowthRate`,
  `isLeast_norm_pedigreeSingularities_one_div_pedigreeGrowthRate`, `tendsto_nAnacci_ratio`,
  `tendsto_nAnacci_succ_div`, `nAnacciGrowthRate_eq_inv_minSingularity`,
  `tendsto_nAnacciGrowthRate_atTop`, `nAnacci_eq_two_mul_sub`, `ancestors_four_eq_tribonacci`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16577

open Filter Polynomial Set Topology

/-! ### 1. Asymptotic Generation-by-Generation Growth Rates -/

/-- Asymptotic generation-by-generation pedigree growth rate
`r_g = lim_{t → ∞} (A_t / A_{t - 1})` of the distinct ancestor sequence `ancestors g`. -/
noncomputable def pedigreeGrowthRate (g : ℕ) : ℝ :=
  limUnder atTop (fun t : ℕ ↦ (ancestors g t : ℝ) / (ancestors g (t - 1) : ℝ))

/-- Definitional `limUnder` formula for `pedigreeGrowthRate`. -/
theorem pedigreeGrowthRate_def (g : ℕ) :
    pedigreeGrowthRate g =
      limUnder atTop (fun t : ℕ ↦ (ancestors g t : ℝ) / (ancestors g (t - 1) : ℝ)) := by
  rfl

/-- Asymptotic consecutive-term growth rate `lim_{t → ∞} (f_t^{(n)} / f_{t - 1}^{(n)})` of the
generalized Fibonacci ($n$-anacci) sequence `nAnacci n`. -/
noncomputable def nAnacciGrowthRate (n : ℕ) : ℝ :=
  limUnder atTop (fun t : ℕ ↦ (nAnacci n t : ℝ) / (nAnacci n (t - 1) : ℝ))

/-- Definitional `limUnder` formula for `nAnacciGrowthRate`. -/
theorem nAnacciGrowthRate_def (n : ℕ) :
    nAnacciGrowthRate n =
      limUnder atTop (fun t : ℕ ↦ (nAnacci n t : ℝ) / (nAnacci n (t - 1) : ℝ)) := by
  rfl

private lemma tendsto_sub_one_div_iff (f : ℕ → ℝ) (L : ℝ) :
    Tendsto (fun t : ℕ ↦ f t / f (t - 1)) atTop (𝓝 L) ↔
      Tendsto (fun t : ℕ ↦ f (t + 1) / f t) atTop (𝓝 L) :=
  (tendsto_add_atTop_iff_nat 1).symm

/-- In an outbred population, consecutive ancestor ratios equal `2` and converge to `2`. -/
theorem tendsto_outbredAncestors_ratio :
    Tendsto (fun t : ℕ ↦ (outbredAncestors t : ℝ) / (outbredAncestors (t - 1) : ℝ))
      atTop (𝓝 (2 : ℝ)) := by
  rw [tendsto_sub_one_div_iff]
  refine tendsto_const_nhds.congr fun t ↦ ?_
  rw [outbredAncestors_succ, Nat.cast_mul, Nat.cast_ofNat]
  have hpos : (outbredAncestors t : ℝ) ≠ 0 := by
    rw [outbredAncestors_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  exact (mul_div_cancel_right₀ (2 : ℝ) hpos).symm

private lemma tendsto_ancestors_zero_ratio :
    Tendsto (fun t : ℕ ↦ (ancestors 0 t : ℝ) / (ancestors 0 (t - 1) : ℝ))
      atTop (𝓝 (2 : ℝ)) := by
  rw [tendsto_sub_one_div_iff]
  refine tendsto_const_nhds.congr fun t ↦ ?_
  rw [ancestors_zero_left, ancestors_zero_left, pow_succ', Int.cast_mul, Int.cast_ofNat,
    Int.cast_pow, Int.cast_ofNat]
  have hpos : (2 : ℝ) ^ t ≠ 0 := by positivity
  exact (mul_div_cancel_right₀ (2 : ℝ) hpos).symm

/-- Degenerate outbred boundary `g = 0`: `pedigreeGrowthRate 0 = 2`. -/
@[simp]
theorem pedigreeGrowthRate_zero : pedigreeGrowthRate 0 = 2 :=
  tendsto_ancestors_zero_ratio.limUnder_eq

private lemma tendsto_ancestors_one_ratio :
    Tendsto (fun t : ℕ ↦ (ancestors 1 t : ℝ) / (ancestors 1 (t - 1) : ℝ))
      atTop (𝓝 (1 : ℝ)) := by
  rw [tendsto_sub_one_div_iff]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  dsimp only
  rw [ancestors_eq_two_of_one ht, ancestors_eq_two_of_one (by omega)]
  norm_num

/-- Under sib mating (`n = 0`, `g = 1`), `pedigreeGrowthRate 1 = 1`. -/
@[simp]
theorem pedigreeGrowthRate_one : pedigreeGrowthRate 1 = 1 :=
  tendsto_ancestors_one_ratio.limUnder_eq

private lemma tendsto_ancestors_two_ratio :
    Tendsto (fun t : ℕ ↦ (ancestors 2 t : ℝ) / (ancestors 2 (t - 1) : ℝ))
      atTop (𝓝 (1 : ℝ)) := by
  rw [tendsto_sub_one_div_iff]
  have hinv : Tendsto (fun t : ℕ ↦ (1 : ℝ) + ((t : ℝ))⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_apply, add_zero] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine hinv.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  dsimp only
  rw [ancestors_two_eq_two_mul ht, ancestors_two_eq_two_mul (by omega)]
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [htR]

/-- Under first-cousin mating (`n = 1`, `g = 2`), `pedigreeGrowthRate 2 = 1`. -/
@[simp]
theorem pedigreeGrowthRate_two : pedigreeGrowthRate 2 = 1 :=
  tendsto_ancestors_two_ratio.limUnder_eq

/-! ### 2. Binet Asymptotics and Reciprocal Singularity Identity for $n \ge 1$ -/

private def shiftedAncestorsRat (n t : ℕ) : ℚ :=
  ((n - 1 : ℕ) : ℚ) * (ancestors (n + 1) (t + 1) : ℚ) + 2

private lemma shiftedAncestorsRat_isSolution {n : ℕ} (hn : 2 ≤ n) :
    (PaperLib.LinearRecurrence.kBonacciRec ℚ n).IsSolution (shiftedAncestorsRat n) := by
  rw [PaperLib.LinearRecurrence.isSolution_kBonacciRec_iff]
  intro m
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ shiftedAncestorsRat n (m + i)) n]
  dsimp [shiftedAncestorsRat]
  have hint := shifted_ancestors_homog_rec hn m
  have hrat := congrArg (Int.cast (R := ℚ)) hint
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_sum] at hrat
  rw [show m + n + 1 = m + 1 + n by omega, hrat]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show m + j + 1 = m + 1 + j by omega]

private lemma shiftedAncestorsRat_pos {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    0 < shiftedAncestorsRat n t := by
  dsimp [shiftedAncestorsRat]
  have hn1 : (1 : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hA : (1 : ℚ) ≤ (ancestors (n + 1) (t + 1) : ℚ) := by
    exact_mod_cast one_le_ancestors (n + 1) (t + 1)
  nlinarith

/-- Exponential Binet asymptotic for $n$th-cousin pedigrees (`2 ≤ n`, `g = n + 1`):
`(ancestors (n + 1) t : ℝ) / ((minSingularity n)⁻¹) ^ t` converges to a strictly positive limit as
`t → ∞`. -/
theorem exists_pos_tendsto_ancestors_div_pow {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t : ℕ ↦ (ancestors (n + 1) t : ℝ) / ((minSingularity n)⁻¹) ^ t)
        atTop (𝓝 c) := by
  have hn1 : 1 ≤ n := by omega
  rw [minSingularity_eq_geomSumRoot hn1]
  let α : ℝ := (Real.geomSumRoot n)⁻¹
  change ∃ c : ℝ, 0 < c ∧
    Tendsto (fun t : ℕ ↦ (ancestors (n + 1) t : ℝ) / α ^ t) atTop (𝓝 c)
  have hα_gt : 1 < α := Real.one_lt_inv_geomSumRoot hn
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hsol := shiftedAncestorsRat_isSolution hn
  have hnonneg : ∀ j < n, 0 ≤ shiftedAncestorsRat n j :=
    fun j _ ↦ (shiftedAncestorsRat_pos hn j).le
  have hpos : ∃ j < n, 0 < shiftedAncestorsRat n j :=
    ⟨0, by omega, shiftedAncestorsRat_pos hn 0⟩
  have hdom : LinearRecurrence.HasUniqueSimpleDominantRoot (shiftedAncestorsRat n) α :=
    PaperLib.LinearRecurrence.hasUniqueSimpleDominantRoot_of_kBonacciRec hn hsol hnonneg hpos
  let A : ℝ := LinearRecurrence.dominantCoeff (shiftedAncestorsRat n) α
  have hA_pos : 0 < A :=
    PaperLib.LinearRecurrence.dominantCoeff_pos_of_kBonacciRec hn hsol hnonneg hpos
  have hlim_u : Tendsto (fun t : ℕ ↦ (shiftedAncestorsRat n t : ℝ) / α ^ t) atTop (𝓝 A) :=
    LinearRecurrence.tendsto_div_pow_dominantCoeff hdom hα_pos.ne'
  have hinv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα_gt
  have hlim_two : Tendsto (fun t : ℕ ↦ (2 : ℝ) / α ^ t) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℕ ↦ (2 : ℝ) * (α⁻¹) ^ t) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hα_pos.le) hinv_lt).const_mul 2
    refine hmul.congr fun t ↦ ?_
    rw [inv_pow, div_eq_mul_inv]
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  let c : ℝ := A / (((n - 1 : ℕ) : ℝ) * α)
  have hc_pos : 0 < c := div_pos hA_pos (mul_pos hn1_pos hα_pos)
  refine ⟨c, hc_pos, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  have hcomb :
      Tendsto
        (fun t : ℕ ↦
          ((shiftedAncestorsRat n t : ℝ) / α ^ t - (2 : ℝ) / α ^ t) /
            (((n - 1 : ℕ) : ℝ) * α))
        atTop (𝓝 c) := by
    simpa only [c, sub_zero] using (hlim_u.sub hlim_two).div_const (((n - 1 : ℕ) : ℝ) * α)
  refine hcomb.congr fun t ↦ ?_
  have hcast :
      (shiftedAncestorsRat n t : ℝ) =
        ((n - 1 : ℕ) : ℝ) * (ancestors (n + 1) (t + 1) : ℝ) + 2 := by
    dsimp [shiftedAncestorsRat]
    push_cast
    rfl
  rw [hcast, pow_succ]
  have hαn : α ^ t ≠ 0 := pow_ne_zero t hα_pos.ne'
  field_simp [hαn, hα_pos.ne', hn1_pos.ne']
  ring

/-- For every cousin degree `1 ≤ n` (`g = n + 1`), consecutive ancestor ratios
`A_t / A_{t - 1}` converge to `(minSingularity n)⁻¹`. -/
theorem tendsto_ancestors_succ_ratio_inv_minSingularity {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℕ ↦ (ancestors (n + 1) t : ℝ) / (ancestors (n + 1) (t - 1) : ℝ))
      atTop (𝓝 (minSingularity n)⁻¹) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [minSingularity_one, inv_one]
    exact tendsto_ancestors_two_ratio
  · rw [tendsto_sub_one_div_iff]
    obtain ⟨c, hc_pos, hlim⟩ := exists_pos_tendsto_ancestors_div_pow hn2
    let α : ℝ := (minSingularity n)⁻¹
    change Tendsto (fun t : ℕ ↦ (ancestors (n + 1) (t + 1) : ℝ) / (ancestors (n + 1) t : ℝ))
      atTop (𝓝 α)
    have hα_pos : 0 < α := inv_pos.mpr (by linarith [(minSingularity_mem_Ioc hn).1])
    have hnum :
        Tendsto (fun t : ℕ ↦ α * ((ancestors (n + 1) (t + 1) : ℝ) / α ^ (t + 1)))
          atTop (𝓝 (α * c)) :=
      (hlim.comp (tendsto_add_atTop_nat 1)).const_mul α
    have hquot :
        Tendsto
          (fun t : ℕ ↦
            (α * ((ancestors (n + 1) (t + 1) : ℝ) / α ^ (t + 1))) /
              ((ancestors (n + 1) t : ℝ) / α ^ t))
          atTop (𝓝 α) := by
      simpa only [Pi.div_def, mul_div_cancel_right₀ α hc_pos.ne'] using hnum.div hlim hc_pos.ne'
    refine hquot.congr fun t ↦ ?_
    have hAt : (ancestors (n + 1) t : ℝ) ≠ 0 := by
      exact_mod_cast (ancestors_pos (n + 1) t).ne'
    have hαt : α ^ t ≠ 0 := pow_ne_zero t hα_pos.ne'
    rw [pow_succ]
    field_simp [hAt, hαt, hα_pos.ne']

/-- For every `1 ≤ n` (`g = n + 1`), the pedigree growth rate `pedigreeGrowthRate (n + 1)` equals
the reciprocal `(minSingularity n)⁻¹` of the smallest-modulus singularity of `F_n(z)`. -/
theorem pedigreeGrowthRate_succ_eq_inv_minSingularity {n : ℕ} (hn : 1 ≤ n) :
    pedigreeGrowthRate (n + 1) = (minSingularity n)⁻¹ :=
  (tendsto_ancestors_succ_ratio_inv_minSingularity hn).limUnder_eq

/-- Unconditional consecutive-ratio convergence `A_t / A_{t - 1} → pedigreeGrowthRate g` for every
parameter `g : ℕ`. -/
theorem tendsto_ancestors_ratio (g : ℕ) :
    Tendsto (fun t : ℕ ↦ (ancestors g t : ℝ) / (ancestors g (t - 1) : ℝ))
      atTop (𝓝 (pedigreeGrowthRate g)) := by
  rcases eq_zero_or_pos g with rfl | hg0
  · rw [pedigreeGrowthRate_zero]
    exact tendsto_ancestors_zero_ratio
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hg0) with rfl | hg2
    · rw [pedigreeGrowthRate_one]
      exact tendsto_ancestors_one_ratio
    · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, (Nat.sub_add_cancel hg0).symm⟩
      have hn1 : 1 ≤ n := by omega
      rw [pedigreeGrowthRate_succ_eq_inv_minSingularity hn1]
      exact tendsto_ancestors_succ_ratio_inv_minSingularity hn1

/-- Shifted consecutive-ratio convergence `A_{t + 1} / A_t → pedigreeGrowthRate g` for every
parameter `g : ℕ`. -/
theorem tendsto_ancestors_succ_div (g : ℕ) :
    Tendsto (fun t : ℕ ↦ (ancestors g (t + 1) : ℝ) / (ancestors g t : ℝ))
      atTop (𝓝 (pedigreeGrowthRate g)) :=
  (tendsto_sub_one_div_iff _ _).mp (tendsto_ancestors_ratio g)

/-- For `1 ≤ g`, `1 ≤ pedigreeGrowthRate g`. -/
theorem one_le_pedigreeGrowthRate {g : ℕ} (hg : 1 ≤ g) : 1 ≤ pedigreeGrowthRate g := by
  rcases eq_or_lt_of_le hg with rfl | hg2
  · rw [pedigreeGrowthRate_one]
  · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, (Nat.sub_add_cancel hg).symm⟩
    have hn1 : 1 ≤ n := by omega
    rw [pedigreeGrowthRate_succ_eq_inv_minSingularity hn1, minSingularity_eq_geomSumRoot hn1]
    exact Real.one_le_inv_geomSumRoot hn1

/-- Strict positivity `0 < pedigreeGrowthRate g` for every `g : ℕ`. -/
theorem pedigreeGrowthRate_pos (g : ℕ) : 0 < pedigreeGrowthRate g := by
  rcases eq_zero_or_pos g with rfl | hg
  · rw [pedigreeGrowthRate_zero]
    norm_num
  · exact zero_lt_one.trans_le (one_le_pedigreeGrowthRate hg)

/-- Reciprocal singularity formula `minSingularity n = 1 / pedigreeGrowthRate (n + 1)` for
`1 ≤ n`. -/
theorem minSingularity_eq_one_div_pedigreeGrowthRate {n : ℕ} (hn : 1 ≤ n) :
    minSingularity n = 1 / pedigreeGrowthRate (n + 1) := by
  rw [pedigreeGrowthRate_succ_eq_inv_minSingularity hn, one_div, inv_inv]

/-- For `1 ≤ n` (`g = n + 1`), the singularity of `pedigreeRational (n + 1)` nearest the origin has
modulus `1 / pedigreeGrowthRate (n + 1)` and occurs at `z = 1 / pedigreeGrowthRate (n + 1)`. -/
theorem isLeast_norm_pedigreeSingularities_one_div_pedigreeGrowthRate {n : ℕ} (hn : 1 ≤ n) :
    ((1 / pedigreeGrowthRate (n + 1) : ℝ) : ℂ) ∈ pedigreeSingularities (n + 1) ∧
      IsLeast (norm '' pedigreeSingularities (n + 1)) (1 / pedigreeGrowthRate (n + 1)) := by
  rw [← minSingularity_eq_one_div_pedigreeGrowthRate hn]
  refine ⟨?_, isLeast_norm_pedigreeSingularities_succ hn⟩
  rw [pedigreeSingularities_succ_eq]
  exact mem_insert_of_mem _ (coe_minSingularity_mem hn)

/-! ### 3. Equality with the $n$-anacci Growth Rate -/

private lemma tendsto_nAnacci_ratio_inv_minSingularity {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℕ ↦ (nAnacci n t : ℝ) / (nAnacci n (t - 1) : ℝ))
      atTop (𝓝 (minSingularity n)⁻¹) := by
  rw [tendsto_sub_one_div_iff]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [minSingularity_one, inv_one]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    dsimp only
    rw [nAnacci_one_of_pos ht, nAnacci_one_of_pos (by omega)]
    norm_num
  · rw [minSingularity_eq_geomSumRoot hn]
    have hk := (PaperLib.Real.tendsto_kBonacci_ratio hn2).comp (tendsto_add_atTop_nat (n - 2))
    rw [← tendsto_add_atTop_iff_nat 2]
    refine (hk.comp (tendsto_add_atTop_nat 2)).congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [nAnacci_eq_kBonacci hn2 (t + 2 + 1), nAnacci_eq_kBonacci hn2 (t + 2)]
    congr 3 <;> omega

/-- For `1 ≤ n`, `nAnacciGrowthRate n = (minSingularity n)⁻¹`. -/
theorem nAnacciGrowthRate_eq_inv_minSingularity {n : ℕ} (hn : 1 ≤ n) :
    nAnacciGrowthRate n = (minSingularity n)⁻¹ :=
  (tendsto_nAnacci_ratio_inv_minSingularity hn).limUnder_eq

/-- For `1 ≤ n`, consecutive $n$-anacci ratios `f_t^{(n)} / f_{t - 1}^{(n)}` converge to
`nAnacciGrowthRate n`. -/
theorem tendsto_nAnacci_ratio {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℕ ↦ (nAnacci n t : ℝ) / (nAnacci n (t - 1) : ℝ))
      atTop (𝓝 (nAnacciGrowthRate n)) := by
  rw [nAnacciGrowthRate_eq_inv_minSingularity hn]
  exact tendsto_nAnacci_ratio_inv_minSingularity hn

/-- Shifted $n$-anacci consecutive-ratio convergence `f_{t + 1}^{(n)} / f_t^{(n)} →
nAnacciGrowthRate n` for `1 ≤ n`. -/
theorem tendsto_nAnacci_succ_div {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℕ ↦ (nAnacci n (t + 1) : ℝ) / (nAnacci n t : ℝ))
      atTop (𝓝 (nAnacciGrowthRate n)) :=
  (tendsto_sub_one_div_iff _ _).mp (tendsto_nAnacci_ratio hn)

/-- Exact growth-rate equivalence between $n$th-cousin pedigrees (`g = n + 1`) and the order-`n`
$n$-anacci sequence for all `1 ≤ n`. -/
theorem pedigreeGrowthRate_succ_eq_nAnacciGrowthRate {n : ℕ} (hn : 1 ≤ n) :
    pedigreeGrowthRate (n + 1) = nAnacciGrowthRate n := by
  rw [pedigreeGrowthRate_succ_eq_inv_minSingularity hn, nAnacciGrowthRate_eq_inv_minSingularity hn]

/-! ### 4. Characteristic Equation $r^g = 2 r^{g-1} - 1$ and Largest Real Root -/

private lemma eval_map_int_eq_aeval {R : Type*} [CommRing R] (P : ℤ[X]) (x : R) :
    (P.map (Int.castRingHom R)).eval x = aeval x P := by
  rw [aeval_def, eval₂_eq_eval_map]
  rfl

/-- Polynomial factorization `X ^ (n + 1) - 2 * X ^ n + 1 = (X - 1) * P_n(X)` relating
`pedigreeCharPoly R (n + 1)` to `Polynomial.kBonacciPoly n`. -/
theorem pedigreeCharPoly_succ_eq_mul (R : Type*) [CommRing R] (n : ℕ) :
    pedigreeCharPoly R (n + 1) =
      (Polynomial.X - 1) * (PaperLib.Polynomial.kBonacciPoly n).map (Int.castRingHom R) := by
  rw [pedigreeCharPoly_def, Nat.add_sub_cancel, PaperLib.Polynomial.kBonacciPoly_def,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  have hmap :
      (∑ x ∈ Finset.range n, ((Polynomial.X : ℤ[X]) ^ x).map (Int.castRingHom R)) =
        ∑ j ∈ Finset.range n, (Polynomial.X : R[X]) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.map_pow, Polynomial.map_X]
  rw [hmap]
  clear hmap
  induction n with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep :
        (Polynomial.X - 1 : R[X]) * (Polynomial.X ^ (m + 1) -
            (∑ j ∈ Finset.range m, Polynomial.X ^ j + Polynomial.X ^ m)) =
          (Polynomial.X - 1) * (Polynomial.X ^ m - ∑ j ∈ Finset.range m, Polynomial.X ^ j) +
            (Polynomial.X - 1) * (Polynomial.X ^ (m + 1) - 2 * Polynomial.X ^ m) := by
      ring
    rw [hstep, ← ih, pow_succ, pow_succ]
    ring

/-- For `1 ≤ g`, `pedigreeGrowthRate g` is a root of `pedigreeCharPoly ℝ g`. -/
theorem eval_pedigreeCharPoly_pedigreeGrowthRate {g : ℕ} (hg : 1 ≤ g) :
    (pedigreeCharPoly ℝ g).eval (pedigreeGrowthRate g) = 0 := by
  rcases eq_or_lt_of_le hg with rfl | hg2
  · rw [pedigreeGrowthRate_one, eval_pedigreeCharPoly]
    norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, (Nat.sub_add_cancel hg).symm⟩
    have hn1 : 1 ≤ n := by omega
    rw [pedigreeCharPoly_succ_eq_mul, eval_mul, eval_sub, eval_X, eval_one,
      eval_map_int_eq_aeval, pedigreeGrowthRate_succ_eq_inv_minSingularity hn1,
      minSingularity_eq_geomSumRoot hn1,
      PaperLib.Polynomial.aeval_inv_geomSumRoot_kBonacciPoly hn1, mul_zero]

/-- For `1 ≤ g`, `pedigreeGrowthRate g` satisfies the characteristic equation
`r_g ^ g = 2 * r_g ^ (g - 1) - 1`. -/
theorem pedigreeGrowthRate_pow_eq {g : ℕ} (hg : 1 ≤ g) :
    (pedigreeGrowthRate g) ^ g = 2 * (pedigreeGrowthRate g) ^ (g - 1) - 1 :=
  (eval_pedigreeCharPoly_eq_zero_iff (pedigreeGrowthRate g)).mp
    (eval_pedigreeCharPoly_pedigreeGrowthRate hg)

/-- For every `1 ≤ g`, `pedigreeGrowthRate g` is the largest real root of `pedigreeCharPoly ℝ g`. -/
theorem isGreatest_pedigreeCharPoly_root {g : ℕ} (hg : 1 ≤ g) :
    IsGreatest {r : ℝ | (pedigreeCharPoly ℝ g).eval r = 0} (pedigreeGrowthRate g) := by
  refine ⟨eval_pedigreeCharPoly_pedigreeGrowthRate hg, fun r hr ↦ ?_⟩
  change (pedigreeCharPoly ℝ g).eval r = 0 at hr
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, (Nat.sub_add_cancel hg).symm⟩
  rw [pedigreeCharPoly_succ_eq_mul, eval_mul, eval_sub, eval_X, eval_one] at hr
  rcases mul_eq_zero.mp hr with hr1 | hPn
  · have hreq : r = 1 := sub_eq_zero.mp hr1
    rw [hreq]
    exact one_le_pedigreeGrowthRate hg
  · have haeval : aeval r (PaperLib.Polynomial.kBonacciPoly n) = 0 := by
      rwa [← eval_map_int_eq_aeval]
    rcases eq_zero_or_pos n with rfl | hn1
    · rw [PaperLib.Polynomial.aeval_kBonacciPoly, pow_zero, Finset.range_zero, Finset.sum_empty,
        sub_zero] at haeval
      exact (one_ne_zero haeval).elim
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn1) with rfl | hn2
      · rw [PaperLib.Polynomial.aeval_kBonacciPoly, pow_one, Finset.sum_range_one, pow_zero,
          sub_eq_zero] at haeval
        rw [haeval, pedigreeGrowthRate_two]
      · rw [pedigreeGrowthRate_succ_eq_inv_minSingularity hn1, minSingularity_eq_geomSumRoot hn1]
        let α : ℝ := (Real.geomSumRoot n)⁻¹
        change r ≤ α
        have hα_pos : 0 < α := inv_pos.mpr (Real.geomSumRoot_pos hn1)
        have hdom :
            ((PaperLib.Polynomial.kBonacciPoly n).map
              (Int.castRingHom ℂ)).IsUniqueSimpleDominantRoot (α : ℂ) := by
          dsimp only [α]
          rw [Complex.ofReal_inv]
          exact PaperLib.Polynomial.isUniqueSimpleDominantRoot_kBonacciPoly hn2
        have hmem :
            (r : ℂ) ∈ ((PaperLib.Polynomial.kBonacciPoly n).map
              (Int.castRingHom ℂ)).rootSet ℂ := by
          rw [mem_rootSet_of_ne hdom.ne_zero, aeval_def, Algebra.algebraMap_self, eval₂_id,
            eval_map_int_eq_aeval, PaperLib.Polynomial.aeval_kBonacciPoly]
          rw [PaperLib.Polynomial.aeval_kBonacciPoly] at haeval
          exact_mod_cast haeval
        by_cases hrc : (r : ℂ) = (α : ℂ)
        · exact (Complex.ofReal_inj.mp hrc).le
        · have hlt := hdom.norm_lt hmem hrc
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hα_pos] at hlt
          exact (le_abs_self r).trans hlt.le

/-- For every `1 ≤ g`, `pedigreeGrowthRate g` is the largest real solution `r` of the characteristic
equation `r ^ g = 2 * r ^ (g - 1) - 1`. -/
theorem isGreatest_characteristic_eq {g : ℕ} (hg : 1 ≤ g) :
    IsGreatest {r : ℝ | r ^ g = 2 * r ^ (g - 1) - 1} (pedigreeGrowthRate g) := by
  have hset :
      {r : ℝ | r ^ g = 2 * r ^ (g - 1) - 1} = {r : ℝ | (pedigreeCharPoly ℝ g).eval r = 0} := by
    ext r
    exact (eval_pedigreeCharPoly_eq_zero_iff r).symm
  rw [hset]
  exact isGreatest_pedigreeCharPoly_root hg

/-! ### 5. Special Cases, Monotonicity, Limit $r_g \to 2$, and Table 1 Benchmarks -/

/-- Under second-cousin mating (`n = 2`, `g = 3`), `pedigreeGrowthRate 3 = Real.goldenRatio`. -/
theorem pedigreeGrowthRate_three_eq_goldenRatio :
    pedigreeGrowthRate 3 = Real.goldenRatio := by
  rw [pedigreeGrowthRate_succ_eq_inv_minSingularity (n := 2) (by omega),
    minSingularity_eq_geomSumRoot (by omega), Real.inv_geomSumRoot_two]

/-- Radical formula `pedigreeGrowthRate 3 = (1 + √5) / 2` in the second-cousin mating model. -/
theorem pedigreeGrowthRate_three_eq_one_add_sqrt_five_div_two :
    pedigreeGrowthRate 3 = (1 + √5) / 2 := by
  rw [pedigreeGrowthRate_three_eq_goldenRatio, Real.goldenRatio]

/-- Under third-cousin mating (`n = 3`, `g = 4`), `pedigreeGrowthRate 4 = Real.tribonacciConstant`.
-/
theorem pedigreeGrowthRate_four_eq_tribonacciConstant :
    pedigreeGrowthRate 4 = PaperLib.Real.tribonacciConstant := by
  rw [pedigreeGrowthRate_succ_eq_inv_minSingularity (n := 3) (by omega),
    minSingularity_eq_geomSumRoot (by omega),
    PaperLib.Real.tribonacciConstant_eq_inv_geomSumRoot_three]

/-- For `3 ≤ g` (`n ≥ 2`), `pedigreeGrowthRate g ∈ (1, 2)`. -/
theorem pedigreeGrowthRate_mem_Ioo {g : ℕ} (hg : 3 ≤ g) :
    pedigreeGrowthRate g ∈ Ioo (1 : ℝ) 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hn2 : 2 ≤ n := by omega
  rw [pedigreeGrowthRate_succ_eq_inv_minSingularity (by omega),
    minSingularity_eq_geomSumRoot (by omega)]
  exact ⟨Real.one_lt_inv_geomSumRoot hn2, Real.inv_geomSumRoot_lt_two (by omega)⟩

/-- Strict monotone increase `pedigreeGrowthRate g < pedigreeGrowthRate (g + 1)` across cousin
degrees `g ≥ 2` (`n ≥ 1`). -/
theorem pedigreeGrowthRate_lt_succ {g : ℕ} (hg : 2 ≤ g) :
    pedigreeGrowthRate g < pedigreeGrowthRate (g + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hn1 : 1 ≤ n := by omega
  rw [pedigreeGrowthRate_succ_eq_inv_minSingularity (n := n) hn1,
    pedigreeGrowthRate_succ_eq_inv_minSingularity (n := n + 1) (Nat.le_add_left 1 n)]
  have hc_pos : 0 < minSingularity (n + 1) := by
    linarith [(minSingularity_mem_Ioc (Nat.le_add_left 1 n)).1]
  exact (inv_lt_inv₀ (by linarith [(minSingularity_mem_Ioc hn1).1]) hc_pos).mpr
    (minSingularity_succ_lt hn1)

/-- Strict monotonicity of `pedigreeGrowthRate` on `{g : ℕ | 2 ≤ g}`. -/
theorem strictMonoOn_pedigreeGrowthRate : StrictMonoOn pedigreeGrowthRate (Ici 2) := by
  intro a ha b _ hab
  have ha2 : 2 ≤ a := ha
  suffices ∀ m, a < m → pedigreeGrowthRate a < pedigreeGrowthRate m from this b hab
  intro m hlt
  induction hlt with
  | refl => exact pedigreeGrowthRate_lt_succ ha2
  | @step k hle ih =>
    have hk : 2 ≤ k := ha2.trans (Nat.le_of_succ_le hle)
    exact ih.trans (pedigreeGrowthRate_lt_succ hk)

/-- For every `3 ≤ g` (`n ≥ 2`), `Real.goldenRatio ≤ pedigreeGrowthRate g`. -/
theorem goldenRatio_le_pedigreeGrowthRate {g : ℕ} (hg : 3 ≤ g) :
    Real.goldenRatio ≤ pedigreeGrowthRate g := by
  rw [← pedigreeGrowthRate_three_eq_goldenRatio]
  rcases eq_or_lt_of_le hg with rfl | hgt
  · exact le_rfl
  · exact (strictMonoOn_pedigreeGrowthRate (by simp) (mem_Ici.mpr (by omega)) hgt).le

/-- As `n → ∞`, the $n$-anacci growth rate `nAnacciGrowthRate n` converges to `2`. -/
theorem tendsto_nAnacciGrowthRate_atTop :
    Tendsto nAnacciGrowthRate atTop (𝓝 (2 : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (minSingularity n)⁻¹) atTop (𝓝 (2 : ℝ)) := by
    have h := tendsto_minSingularity_atTop.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rwa [show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num] at h
  exact hinv.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
    (nAnacciGrowthRate_eq_inv_minSingularity hn).symm⟩)

/-- As `g → ∞`, the pedigree growth rate `pedigreeGrowthRate g` converges to `2`. -/
theorem tendsto_pedigreeGrowthRate_atTop :
    Tendsto pedigreeGrowthRate atTop (𝓝 (2 : ℝ)) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  have h := tendsto_nAnacciGrowthRate_atTop.comp (tendsto_add_atTop_nat 1)
  refine h.congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show m + 2 = (m + 1) + 1 by omega]
  exact (pedigreeGrowthRate_succ_eq_nAnacciGrowthRate (Nat.le_add_left 1 m)).symm

private lemma poly_eval_eq_mul_denom {n : ℕ} {x : ℝ} (hx : x ≠ 0) :
    x ^ (n + 1) - 2 * x ^ n + 1 =
      (x - 1) * x ^ n * (nAnacciDenomPoly ℝ n).eval x⁻¹ := by
  have hchar : x ^ (n + 1) - 2 * x ^ n + 1 =
      (x - 1) * aeval x (PaperLib.Polynomial.kBonacciPoly n) := by
    have hev := congrArg (Polynomial.eval x) (pedigreeCharPoly_succ_eq_mul ℝ n)
    rwa [eval_pedigreeCharPoly, Nat.add_sub_cancel, eval_mul, eval_sub, eval_X, eval_one,
      eval_map_int_eq_aeval] at hev
  rw [hchar, PaperLib.Polynomial.aeval_kBonacciPoly, eval_nAnacciDenomPoly, mul_assoc]
  congr 1
  rw [mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij' (fun j ↦ n - j) (fun k ↦ n - k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    omega
  · intro k hk
    obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
    omega
  · intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hsplit : x ^ n = x ^ j * x ^ (n - j) := by
      rw [← pow_add, show j + (n - j) = n by omega]
    rw [hsplit, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (n - j) hx), mul_one]

/-- Sign criterion below `pedigreeGrowthRate g`: for `2 ≤ g` and `1 < x`,
`x < pedigreeGrowthRate g` if and only if `x ^ g - 2 * x ^ (g - 1) + 1 < 0`. -/
theorem lt_pedigreeGrowthRate_iff {g : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 1 < x) :
    x < pedigreeGrowthRate g ↔ x ^ g - 2 * x ^ (g - 1) + 1 < 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hn1 : 1 ≤ n := by omega
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hfac_pos : 0 < (x - 1) * x ^ n := mul_pos (sub_pos.mpr hx) (pow_pos hx_pos n)
  have hc_pos : 0 < minSingularity n := by linarith [(minSingularity_mem_Ioc hn1).1]
  have hmul_neg :
      (x - 1) * x ^ n * (nAnacciDenomPoly ℝ n).eval x⁻¹ < 0 ↔
        (nAnacciDenomPoly ℝ n).eval x⁻¹ < 0 :=
    ⟨fun h ↦ neg_of_mul_neg_right h hfac_pos.le, mul_neg_of_pos_of_neg hfac_pos⟩
  rw [Nat.add_sub_cancel, poly_eval_eq_mul_denom hx_pos.ne',
    pedigreeGrowthRate_succ_eq_inv_minSingularity hn1, hmul_neg,
    ← eval_nAnacciDenomPoly_minSingularity hn1]
  have hanti := strictAntiOn_eval_nAnacciDenomPoly hn1
  rw [hanti.lt_iff_gt (mem_Ici.mpr (inv_nonneg.mpr hx_pos.le)) (mem_Ici.mpr hc_pos.le)]
  exact lt_inv_comm₀ hx_pos hc_pos

/-- Sign criterion above `pedigreeGrowthRate g`: for `2 ≤ g` and `1 < x`,
`pedigreeGrowthRate g < x` if and only if `0 < x ^ g - 2 * x ^ (g - 1) + 1`. -/
theorem pedigreeGrowthRate_lt_iff {g : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 1 < x) :
    pedigreeGrowthRate g < x ↔ 0 < x ^ g - 2 * x ^ (g - 1) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hn1 : 1 ≤ n := by omega
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hfac_pos : 0 < (x - 1) * x ^ n := mul_pos (sub_pos.mpr hx) (pow_pos hx_pos n)
  have hc_pos : 0 < minSingularity n := by linarith [(minSingularity_mem_Ioc hn1).1]
  rw [Nat.add_sub_cancel, poly_eval_eq_mul_denom hx_pos.ne',
    pedigreeGrowthRate_succ_eq_inv_minSingularity hn1, mul_pos_iff_of_pos_left hfac_pos,
    ← eval_nAnacciDenomPoly_minSingularity hn1]
  have hanti := strictAntiOn_eval_nAnacciDenomPoly hn1
  rw [hanti.lt_iff_gt (mem_Ici.mpr hc_pos.le) (mem_Ici.mpr (inv_nonneg.mpr hx_pos.le))]
  exact ⟨fun h ↦ (inv_lt_comm₀ hc_pos hx_pos).mp h, fun h ↦ (inv_lt_comm₀ hc_pos hx_pos).mpr h⟩

/-- Four-decimal-place verification of the growth rates `r_g` for `g = 1, 2, 3, 4, 5, 6`
(`n = 0, 1, 2, 3, 4, 5`): `r_1 = 1`, `r_2 = 1`, `|r_3 - 1.6180| < 5 * 10⁻⁵`,
`|r_4 - 1.8393| < 5 * 10⁻⁵`, `|r_5 - 1.9276| < 5 * 10⁻⁵`, and `|r_6 - 1.9659| < 5 * 10⁻⁵`. -/
theorem table1_growth_rate_bounds :
    pedigreeGrowthRate 1 = 1 ∧
      pedigreeGrowthRate 2 = 1 ∧
      |pedigreeGrowthRate 3 - 16180 / 10000| < 5 / 100000 ∧
      |pedigreeGrowthRate 4 - 18393 / 10000| < 5 / 100000 ∧
      |pedigreeGrowthRate 5 - 19276 / 10000| < 5 / 100000 ∧
      |pedigreeGrowthRate 6 - 19659 / 10000| < 5 / 100000 := by
  have hr3_lo : (16180 / 10000 : ℝ) < pedigreeGrowthRate 3 := by
    rw [lt_pedigreeGrowthRate_iff (by omega) (by norm_num)]; norm_num
  have hr3_hi : pedigreeGrowthRate 3 < (161805 / 100000 : ℝ) := by
    rw [pedigreeGrowthRate_lt_iff (by omega) (by norm_num)]; norm_num
  have hr4_lo : (183925 / 100000 : ℝ) < pedigreeGrowthRate 4 := by
    rw [lt_pedigreeGrowthRate_iff (by omega) (by norm_num)]; norm_num
  have hr4_hi : pedigreeGrowthRate 4 < (18393 / 10000 : ℝ) := by
    rw [pedigreeGrowthRate_lt_iff (by omega) (by norm_num)]; norm_num
  have hr5_lo : (192755 / 100000 : ℝ) < pedigreeGrowthRate 5 := by
    rw [lt_pedigreeGrowthRate_iff (by omega) (by norm_num)]; norm_num
  have hr5_hi : pedigreeGrowthRate 5 < (19276 / 10000 : ℝ) := by
    rw [pedigreeGrowthRate_lt_iff (by omega) (by norm_num)]; norm_num
  have hr6_lo : (19659 / 10000 : ℝ) < pedigreeGrowthRate 6 := by
    rw [lt_pedigreeGrowthRate_iff (by omega) (by norm_num)]; norm_num
  have hr6_hi : pedigreeGrowthRate 6 < (196595 / 100000 : ℝ) := by
    rw [pedigreeGrowthRate_lt_iff (by omega) (by norm_num)]; norm_num
  refine ⟨pedigreeGrowthRate_one, pedigreeGrowthRate_two, ?_, ?_, ?_, ?_⟩ <;>
    · rw [abs_lt]; constructor <;> linarith

/-- Two-term recurrence `f_t^{(n)} = 2 * f_{t - 1}^{(n)} - f_{t - 1 - n}^{(n)}` in `ℤ` for the
$n$-anacci sequence (`2 ≤ n`, `n + 1 ≤ t`). -/
theorem nAnacci_eq_two_mul_sub {n t : ℕ} (hn : 2 ≤ n) (ht : n + 1 ≤ t) :
    (nAnacci n t : ℤ) = 2 * (nAnacci n (t - 1) : ℤ) - (nAnacci n (t - 1 - n) : ℤ) := by
  have h1 := nAnacci_of_ge hn (show n ≤ t by omega)
  have h2 := nAnacci_of_ge hn (show n ≤ t - 1 by omega)
  have h1Z : (nAnacci n t : ℤ) = ∑ i ∈ Finset.Icc 1 n, (nAnacci n (t - i) : ℤ) := by
    exact_mod_cast h1
  have h2Z : (nAnacci n (t - 1) : ℤ) = ∑ j ∈ Finset.Icc 1 n, (nAnacci n (t - 1 - j) : ℤ) := by
    exact_mod_cast h2
  have hsplit1 :
      ∑ i ∈ Finset.Icc 1 n, (nAnacci n (t - i) : ℤ) =
        (nAnacci n (t - 1) : ℤ) + ∑ i ∈ Finset.Icc 2 n, (nAnacci n (t - i) : ℤ) := by
    have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hsplit2 :
      ∑ j ∈ Finset.Icc 1 n, (nAnacci n (t - 1 - j) : ℤ) =
        (∑ i ∈ Finset.Icc 2 n, (nAnacci n (t - i) : ℤ)) + (nAnacci n (t - 1 - n) : ℤ) := by
    have hmem_n : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem_n, add_comm]
    congr 1
    have herase : (Finset.Icc 1 n).erase n = Finset.Icc 1 (n - 1) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase]
    refine Finset.sum_nbij' (fun j ↦ j + 1) (fun i ↦ i - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi; obtain ⟨hi2, hin⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _; omega
    · intro i hi; obtain ⟨hi2, _⟩ := Finset.mem_Icc.mp hi; omega
    · intro j _; congr 2; omega
  linarith

/-- Under third-cousin mating (`n = 3`, `g = 4`), `ancestors 4 t` equals the shifted tribonacci
combination `Nat.tribonacci (t + 3) + Nat.tribonacci (t + 1) - 1` for every `1 ≤ t`. -/
theorem ancestors_four_eq_tribonacci {t : ℕ} (ht : 1 ≤ t) :
    ancestors 4 t =
      (PaperLib.Nat.tribonacci (t + 3) : ℤ) + (PaperLib.Nat.tribonacci (t + 1) : ℤ) - 1 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 => omega
    | 1 => rw [ancestors_one (by omega)]; decide
    | 2 => rw [ancestors_of_le (by omega)]; decide
    | 3 => rw [ancestors_of_le (by omega)]; decide
    | 4 => rw [ancestors_of_le le_rfl]; decide
    | c + 5 =>
      have hrec :
          ancestors 4 (c + 5) =
            ancestors 4 (c + 4) + ancestors 4 (c + 3) + ancestors 4 (c + 2) + 2 := by
        rw [ancestors_eq_sum_add_two_of_ge (by omega) (by omega)]
        have hIcc : Finset.Icc 1 (4 - 1) = ({1, 2, 3} : Finset ℕ) := by decide
        rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
          show c + 5 - 1 = c + 4 by omega, show c + 5 - 2 = c + 3 by omega,
          show c + 5 - 3 = c + 2 by omega]
        ring
      rw [hrec, ih (c + 4) (by omega) (by omega), ih (c + 3) (by omega) (by omega),
        ih (c + 2) (by omega) (by omega),
        show c + 4 + 3 = c + 7 by omega, show c + 4 + 1 = c + 5 by omega,
        show c + 3 + 3 = c + 6 by omega, show c + 3 + 1 = c + 4 by omega,
        show c + 2 + 3 = c + 5 by omega, show c + 2 + 1 = c + 3 by omega,
        PaperLib.Nat.tribonacci_add_three (c + 5), PaperLib.Nat.tribonacci_add_three (c + 3)]
      push_cast
      ring

end Papers.arxiv_2506_16577
