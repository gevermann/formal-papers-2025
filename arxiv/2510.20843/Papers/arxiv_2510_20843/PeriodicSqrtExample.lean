module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Banerjee, "Necessary And Sufficient
   Characterization Of Absolutely Continuous Functions Defined Over Unbounded Intervals",
   arXiv:2510.20843v2, https://arxiv.org/abs/2510.20843. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.GlobalAbsoluteContinuity.Defs
public import PaperLib.MeasureTheory.Function.GlobalAbsoluteContinuity.FunctionSpaces
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Rpow

/-!
# The Periodic Square-Root Counterexample and Applications

This module formalizes the explicit periodic square-root function $f \colon \mathbb{R} \to
\mathbb{R}$ from Section 3 (Example 0.7) of Gourav Banerjee's *Necessary And Sufficient
Characterization Of Absolutely Continuous Functions Defined Over Unbounded Intervals*
(`arXiv:2510.20843v2`), together with its applications to Theorem 1 (Remark 0.10) and Theorem 2
(Remark 0.12).

## Main declarations

- `Papers.arxiv_2510_20843.periodicSqrt`: the $2$-periodic extension of $x \mapsto \sqrt{|x|}$
  from $[-1, 1]$ to $\mathbb{R}$, given canonically by
  $\sqrt{|2\,\mathrm{fract}((x + 1)/2) - 1|}$.
- `Papers.arxiv_2510_20843.locallyAbsolutelyContinuousOn_periodicSqrt_univ`,
  `Papers.arxiv_2510_20843.continuous_periodicSqrt`: proof that `periodicSqrt` is continuous and
  locally absolutely continuous on $\mathbb{R}$.
- `Papers.arxiv_2510_20843.not_absolutelyContinuousOn_periodicSqrt_univ`: direct disproof of
  global absolute continuity on $\mathbb{R}$ via the disjoint intervals
  $(2i, 2i + \delta / i^2)$.
- `Papers.arxiv_2510_20843.periodicSqrtTestSet`,
  `Papers.arxiv_2510_20843.volume_periodicSqrtTestSet_lt_top`,
  `Papers.arxiv_2510_20843.lintegral_abs_deriv_periodicSqrt_testSet_eq_top`,
  `Papers.arxiv_2510_20843.not_memFiniteMeasureIntegrableOn_deriv_periodicSqrt`: Remark 0.10
  application showing that $A = \bigcup_{n \ge 1} [2n, 2n + 1/n^2]$ has finite Lebesgue measure
  while $\int_A |f'| = \infty$, so $f' \notin L^1_G(\mathbb{R})$.
- `Papers.arxiv_2510_20843.volume_gt_abs_deriv_periodicSqrt_eq_top`,
  `Papers.arxiv_2510_20843.not_memSuperlevelFiniteOn_deriv_periodicSqrt`: Remark 0.12 application
  showing that $\{x \in \mathbb{R} \mid |f'(x)| > r\}$ has infinite Lebesgue measure for every
  $r > 0$, so $f' \notin L^1_H(\mathbb{R})$ and hence $f' \notin L^1_G(\mathbb{R})$.

## Source correspondence

Corresponds to `arXiv:2510.20843v2` (`main.tex`):
- Section 3, Example 0.7 (lines 285–298): `periodicSqrt`, piecewise arch formulas,
  `locallyAbsolutelyContinuousOn_periodicSqrt_univ`, and
  `not_absolutelyContinuousOn_periodicSqrt_univ`.
- Section 3, Remark 0.10 (lines 543–551): `periodicSqrtTestSet`,
  `volume_periodicSqrtTestSet_lt_top`, `lintegral_abs_deriv_periodicSqrt_testSet_eq_top`,
  `not_integrableOn_deriv_periodicSqrt_testSet`, and
  `not_memFiniteMeasureIntegrableOn_deriv_periodicSqrt`.
- Section 3, Remark 0.12 (lines 614–619): `volume_gt_abs_deriv_periodicSqrt_eq_top`,
  `volume_ge_abs_deriv_periodicSqrt_eq_top`, `not_memSuperlevelFiniteOn_deriv_periodicSqrt`, and
  `not_memFiniteMeasureIntegrableOn_deriv_periodicSqrt_via_superlevel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20843

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Definition and Piecewise Properties of the Periodic Square-Root Function -/

/-- The $2$-periodic extension of $x \mapsto \sqrt{|x|}$ from $[-1, 1]$ to $\mathbb{R}$, given
globally by $x \mapsto \sqrt{|2\,\mathrm{fract}((x + 1)/2) - 1|}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def periodicSqrt (x : ℝ) : ℝ :=
  Real.sqrt |2 * Int.fract ((x + 1) / 2) - 1|

/-- Definitional equation for `periodicSqrt`. -/
theorem periodicSqrt_def (x : ℝ) :
    periodicSqrt x = Real.sqrt |2 * Int.fract ((x + 1) / 2) - 1| :=
  rfl

/-- `periodicSqrt` is everywhere nonnegative. -/
@[simp]
theorem periodicSqrt_nonneg (x : ℝ) : 0 ≤ periodicSqrt x :=
  Real.sqrt_nonneg _

/-- `periodicSqrt` is bounded above by `1`. -/
theorem periodicSqrt_le_one (x : ℝ) : periodicSqrt x ≤ 1 := by
  rw [periodicSqrt_def]
  refine Real.sqrt_le_one.mpr ?_
  have h0 : 0 ≤ Int.fract ((x + 1) / 2) := Int.fract_nonneg _
  have h1 : Int.fract ((x + 1) / 2) < 1 := Int.fract_lt_one _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `periodicSqrt` is $2$-periodic on $\mathbb{R}$. -/
theorem periodicSqrt_periodic : Function.Periodic periodicSqrt 2 := by
  intro x
  rw [periodicSqrt_def, periodicSqrt_def]
  have harg : (x + 2 + 1) / 2 = (x + 1) / 2 + 1 := by ring
  rw [harg, Int.fract_add_one]

/-- Shifting by any integer multiple of $2$ preserves `periodicSqrt`. -/
@[simp]
theorem periodicSqrt_add_two_mul_int (x : ℝ) (k : ℤ) :
    periodicSqrt (x + 2 * (k : ℝ)) = periodicSqrt x := by
  rw [periodicSqrt_def, periodicSqrt_def]
  have harg : (x + 2 * (k : ℝ) + 1) / 2 = (x + 1) / 2 + (k : ℝ) := by ring
  rw [harg, Int.fract_add_intCast]

/-- Subtracting any integer multiple of $2$ preserves `periodicSqrt`. -/
@[simp]
theorem periodicSqrt_sub_two_mul_int (x : ℝ) (k : ℤ) :
    periodicSqrt (x - 2 * (k : ℝ)) = periodicSqrt x := by
  simpa [sub_eq_add_neg, mul_neg] using periodicSqrt_add_two_mul_int x (-k)

/-- `periodicSqrt` is an even function on $\mathbb{R}$. -/
theorem periodicSqrt_neg (x : ℝ) : periodicSqrt (-x) = periodicSqrt x := by
  rw [periodicSqrt_def, periodicSqrt_def]
  have harg : (-x + 1) / 2 = -((x + 1) / 2) + 1 := by ring
  rw [harg, Int.fract_add_one]
  by_cases h0 : Int.fract ((x + 1) / 2) = 0
  · have hint : (x + 1) / 2 = (⌊(x + 1) / 2⌋ : ℝ) := by
      have hsf := Int.self_sub_floor ((x + 1) / 2)
      change Int.fract ((x + 1) / 2) = (x + 1) / 2 - (⌊(x + 1) / 2⌋ : ℝ) at hsf
      linarith
    have hneg_int : -((x + 1) / 2) = ((-⌊(x + 1) / 2⌋ : ℤ) : ℝ) := by
      push_cast
      linarith
    rw [hneg_int, Int.fract_intCast, h0]
  · rw [Int.fract_neg h0]
    have habs : |2 * (1 - Int.fract ((x + 1) / 2)) - 1| =
        |2 * Int.fract ((x + 1) / 2) - 1| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [habs]

/-- On $[-1, 1]$, `periodicSqrt x` agrees with $\sqrt{|x|}$ at every point, including both
endpoints $\pm 1$. -/
theorem periodicSqrt_eq_sqrt_abs {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    periodicSqrt x = Real.sqrt |x| := by
  rw [periodicSqrt_def]
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · have harg : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    rw [harg, Int.fract_one]
    norm_num
  · have h0 : 0 ≤ (x + 1) / 2 := by linarith [hx.1]
    have h1 : (x + 1) / 2 < 1 := by linarith
    rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
    congr 2
    ring

/-- Right-arch formula: on $[2k, 2k + 1]$ ($k \in \mathbb{Z}$), `periodicSqrt x` equals
$\sqrt{x - 2k}$. -/
theorem periodicSqrt_eq_sqrt_sub_two_mul {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :
    periodicSqrt x = Real.sqrt (x - 2 * (k : ℝ)) := by
  rw [← periodicSqrt_sub_two_mul_int x k, periodicSqrt_eq_sqrt_abs]
  · rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Left-arch formula: on $[2k - 1, 2k]$ ($k \in \mathbb{Z}$), `periodicSqrt x` equals
$\sqrt{2k - x}$. -/
theorem periodicSqrt_eq_sqrt_two_mul_sub {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ))) :
    periodicSqrt x = Real.sqrt (2 * (k : ℝ) - x) := by
  rw [← periodicSqrt_sub_two_mul_int x k, periodicSqrt_eq_sqrt_abs]
  · have hle : x - 2 * (k : ℝ) ≤ 0 := sub_nonpos.mpr hx.2
    rw [abs_of_nonpos hle, neg_sub]
  · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Value of `periodicSqrt` at `0`. -/
@[simp]
theorem periodicSqrt_zero : periodicSqrt 0 = 0 := by
  rw [periodicSqrt_eq_sqrt_abs (by norm_num)]
  simp

/-- Value of `periodicSqrt` at `1`. -/
@[simp]
theorem periodicSqrt_one : periodicSqrt 1 = 1 := by
  rw [periodicSqrt_eq_sqrt_abs (by norm_num)]
  simp

/-- Value of `periodicSqrt` at `-1`. -/
@[simp]
theorem periodicSqrt_neg_one : periodicSqrt (-1) = 1 := by
  rw [periodicSqrt_eq_sqrt_abs (by norm_num)]
  simp

/-- `periodicSqrt` vanishes at every even integer `2 * k`. -/
@[simp]
theorem periodicSqrt_two_mul_int (k : ℤ) : periodicSqrt (2 * (k : ℝ)) = 0 := by
  have h := periodicSqrt_add_two_mul_int 0 k
  simpa using h

/-- `periodicSqrt` equals `1` at every odd integer `2 * k + 1`. -/
@[simp]
theorem periodicSqrt_two_mul_int_add_one (k : ℤ) : periodicSqrt (2 * (k : ℝ) + 1) = 1 := by
  rw [add_comm, periodicSqrt_add_two_mul_int, periodicSqrt_one]

/-! ### 2. Regularity: Continuity and Local Absolute Continuity on $\mathbb{R}$ -/

/-- `periodicSqrt` is absolutely continuous on $[-1, 1]$. -/
theorem absolutelyContinuousOnInterval_periodicSqrt_neg_one_one :
    AbsolutelyContinuousOnInterval periodicSqrt (-1) 1 := by
  have hpos : AbsolutelyContinuousOnInterval periodicSqrt 0 1 := by
    refine (Real.absolutelyContinuousOnInterval_sqrt 0 1).congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [periodicSqrt_eq_sqrt_abs ⟨by linarith [ht.1], ht.2⟩, abs_of_nonneg ht.1]
  have hneg : AbsolutelyContinuousOnInterval periodicSqrt (-1) 0 := by
    have hmap : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + 0) (uIcc (-1) 0) (uIcc 0 1) := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
      rw [uIcc_of_le zero_le_one]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ((Real.absolutelyContinuousOnInterval_sqrt 0 1).comp_affine (-1) 0 hmap).congr
      fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    rw [Function.comp_apply, periodicSqrt_eq_sqrt_abs ⟨ht.1, by linarith [ht.2]⟩,
      abs_of_nonpos ht.2]
    congr 1
    ring
  exact hneg.trans hpos

private theorem absolutelyContinuousOnInterval_periodicSqrt_period_cell (k : ℤ) :
    AbsolutelyContinuousOnInterval periodicSqrt (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) := by
  have hmap : MapsTo (fun t : ℝ ↦ (1 : ℝ) * t + (-2 * (k : ℝ)))
      (uIcc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1)) (uIcc (-1) 1) := by
    intro t ht
    rw [uIcc_of_le (by linarith : 2 * (k : ℝ) - 1 ≤ 2 * (k : ℝ) + 1)] at ht
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (absolutelyContinuousOnInterval_periodicSqrt_neg_one_one.comp_affine
    1 (-2 * (k : ℝ)) hmap).congr fun t _ ↦ ?_
  have hshift : (1 : ℝ) * t + (-2 * (k : ℝ)) = t - 2 * (k : ℝ) := by ring
  rw [Function.comp_apply, hshift, periodicSqrt_sub_two_mul_int]

private theorem absolutelyContinuousOnInterval_periodicSqrt_chain (m : ℤ) (d : ℕ) :
    AbsolutelyContinuousOnInterval periodicSqrt
      (2 * (m : ℝ) - 1) (2 * (((m + (d : ℤ) : ℤ) : ℝ)) + 1) := by
  induction d with
  | zero =>
    simpa using absolutelyContinuousOnInterval_periodicSqrt_period_cell m
  | succ d ih =>
    have hcell :=
      absolutelyContinuousOnInterval_periodicSqrt_period_cell (m + ((d + 1 : ℕ) : ℤ))
    have hjoin : 2 * (((m + ((d + 1 : ℕ) : ℤ) : ℤ) : ℝ)) - 1 =
        2 * (((m + (d : ℤ) : ℤ) : ℝ)) + 1 := by
      push_cast
      ring
    rw [hjoin] at hcell
    exact ih.trans hcell

/-- `periodicSqrt` is absolutely continuous on every compact interval `[a, b]`. -/
theorem absolutelyContinuousOnInterval_periodicSqrt (a b : ℝ) :
    AbsolutelyContinuousOnInterval periodicSqrt a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  let m : ℤ := ⌊(a + 1) / 2⌋
  let n : ℤ := ⌊(b + 1) / 2⌋
  have hm_le : (m : ℝ) ≤ (a + 1) / 2 := Int.floor_le _
  have hn_lt : (b + 1) / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hmn : m ≤ n := Int.floor_mono (by linarith)
  let d : ℕ := (n - m).toNat
  have hmd : (((m + (d : ℤ) : ℤ) : ℝ)) = (n : ℝ) := by
    exact_mod_cast (by dsimp [d]; omega : m + (d : ℤ) = n)
  have hchain := absolutelyContinuousOnInterval_periodicSqrt_chain m d
  rw [hmd] at hchain
  refine hchain.mono ?_
  rw [uIcc_of_le hab, uIcc_of_le (by linarith [hm_le, hn_lt])]
  exact Icc_subset_Icc (by linarith [hm_le]) (by linarith [hn_lt])

/-- `periodicSqrt` is locally absolutely continuous on $\mathbb{R}$. -/
theorem locallyAbsolutelyContinuousOn_periodicSqrt_univ :
    LocallyAbsolutelyContinuousOn periodicSqrt Set.univ := by
  rw [locallyAbsolutelyContinuousOn_iff]
  intro a b _ _
  exact absolutelyContinuousOnInterval_periodicSqrt a b

/-- `periodicSqrt` is continuous on $\mathbb{R}$. -/
theorem continuous_periodicSqrt : Continuous periodicSqrt :=
  continuousOn_univ.mp (locallyAbsolutelyContinuousOn_periodicSqrt_univ.continuousOn isOpen_univ)

/-- `periodicSqrt` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_periodicSqrt : Measurable periodicSqrt :=
  continuous_periodicSqrt.measurable

/-! ### 3. Direct Disproof of Global Absolute Continuity on $\mathbb{R}$ -/

/-- For $\delta < 1 / 2$, the witness intervals $(2i, 2i + \delta / i^2)$ for $1 \le i \le n$
are pairwise disjoint. -/
theorem pairwiseDisjoint_periodicSqrt_witness {n : ℕ} {δ : ℝ} (hδ₁ : δ < 1 / 2) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ)
      (fun i ↦ Set.Ioo (2 * (i : ℝ)) (2 * (i : ℝ) + δ / (i : ℝ) ^ 2)) := by
  intro i hi j hj hij
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_coe.mp hi)).1
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hsq : (1 : ℝ) ≤ (i : ℝ) ^ 2 := one_le_pow₀ hiR
  have hdiv_lt : δ / (i : ℝ) ^ 2 < 2 := by
    by_cases hδ0 : δ ≤ 0
    · have : δ / (i : ℝ) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hδ0 (sq_nonneg _)
      linarith
    · exact (div_le_self (not_le.mp hδ0).le hsq).trans_lt (by linarith)
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  linarith [hxi.2, hxj.1, hijR, hdiv_lt]

private lemma sum_Icc_one_div_sq_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n with
  | zero => exact absurd hn (by decide)
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h1 | hlt
    · have hn0 : n = 0 := by omega
      subst hn0
      norm_num
    · have hn1 : 1 ≤ n := Nat.lt_succ_iff.mp hlt
      have hsub := ih hn1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
            1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hn_pos.ne']
          ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (mul_pos hn_pos hn1_pos) ?_
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [sq]
        exact mul_le_mul_of_nonneg_right hle hn1_pos.le
      linarith

/-- Total length bound for the disjoint witness intervals:
$\sum_{i=1}^n |x_i - y_i| < 2\delta$. -/
theorem sum_length_periodicSqrt_witness_lt (n : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) :
    ∑ i ∈ Finset.Icc 1 n, |(2 * (i : ℝ)) - (2 * (i : ℝ) + δ / (i : ℝ) ^ 2)| < 2 * δ := by
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 n, |(2 * (i : ℝ)) - (2 * (i : ℝ) + δ / (i : ℝ) ^ 2)| =
        δ * ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnonneg : 0 ≤ δ / (i : ℝ) ^ 2 := div_nonneg hδ₀.le (sq_nonneg _)
    have hdiff : (2 * (i : ℝ)) - (2 * (i : ℝ) + δ / (i : ℝ) ^ 2) = -(δ / (i : ℝ) ^ 2) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg hnonneg, mul_one_div]
  rw [hsum_eq]
  have hinv_lt : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 < 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hle := sum_Icc_one_div_sq_le n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      linarith [div_pos one_pos hn_pos]
  nlinarith

/-- Exact oscillation sum for `periodicSqrt` on the witness intervals:
$\sum_{i=1}^n |f(2i) - f(2i + \delta / i^2)| = \sum_{i=1}^n \sqrt{\delta} / i$. -/
theorem sum_osc_periodicSqrt_witness_eq (n : ℕ) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ∑ i ∈ Finset.Icc 1 n,
        |periodicSqrt (2 * (i : ℝ)) - periodicSqrt (2 * (i : ℝ) + δ / (i : ℝ) ^ 2)| =
      ∑ i ∈ Finset.Icc 1 n, Real.sqrt δ / (i : ℝ) := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hsq : (1 : ℝ) ≤ (i : ℝ) ^ 2 := one_le_pow₀ hiR
  have hmem : 2 * ((i : ℤ) : ℝ) + δ / ((i : ℤ) : ℝ) ^ 2 ∈
      Set.Icc (2 * ((i : ℤ) : ℝ)) (2 * ((i : ℤ) : ℝ) + 1) := by
    have h0 : 0 ≤ δ / (i : ℝ) ^ 2 := div_nonneg hδ₀ (sq_nonneg _)
    have h1 : δ / (i : ℝ) ^ 2 ≤ 1 := (div_le_self hδ₀ hsq).trans hδ₁
    norm_num
    exact ⟨h0, h1⟩
  have hleft : periodicSqrt (2 * (i : ℝ)) = 0 := by
    simpa using periodicSqrt_two_mul_int (i : ℤ)
  have hright : periodicSqrt (2 * (i : ℝ) + δ / (i : ℝ) ^ 2) = Real.sqrt δ / (i : ℝ) := by
    have h := periodicSqrt_eq_sqrt_sub_two_mul hmem
    have harg : 2 * ((i : ℤ) : ℝ) + δ / ((i : ℤ) : ℝ) ^ 2 - 2 * ((i : ℤ) : ℝ) =
        δ / (i : ℝ) ^ 2 := by
      push_cast
      ring
    rw [harg, Real.sqrt_div hδ₀, Real.sqrt_sq (by linarith)] at h
    simpa using h
  rw [hleft, hright, zero_sub, abs_neg,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith))]

private lemma sum_Icc_one_eq_sum_range (n : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, g i = ∑ i ∈ Finset.range n, g (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih, Finset.sum_range_succ]

/-- The witness oscillation sum tends to $+\infty$ as $n \to \infty$ for every $\delta > 0$. -/
theorem tendsto_sum_osc_periodicSqrt_witness_atTop {δ : ℝ} (hδ₀ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 n, Real.sqrt δ / (i : ℝ)) atTop atTop := by
  have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ₀
  have hterm : (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 n, Real.sqrt δ / (i : ℝ)) =
      fun n : ℕ ↦ Real.sqrt δ * ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) := by
    ext n
    rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hterm]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hsq_pos

/-- `periodicSqrt` is not globally absolutely continuous on $\mathbb{R}$, directly following the
disjoint-interval oscillation witness. -/
theorem not_absolutelyContinuousOn_periodicSqrt_univ :
    ¬ AbsolutelyContinuousOn periodicSqrt Set.univ := by
  intro hf
  obtain ⟨δ₀, hδ₀_pos, hAC⟩ := (absolutelyContinuousOn_iff_Ioo.mp hf) 1 one_pos
  let δ : ℝ := min (δ₀ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have h2δ_le : 2 * δ ≤ δ₀ := by
    have := min_le_left (δ₀ / 2) (1 / 4)
    linarith
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp (tendsto_sum_osc_periodicSqrt_witness_atTop hδ_pos)) 1)
  let a : ℕ → ℝ := fun i ↦ 2 * ((i : ℝ) + 1)
  let b : ℕ → ℝ := fun i ↦ 2 * ((i : ℝ) + 1) + δ / ((i : ℝ) + 1) ^ 2
  have hab : ∀ i < n, a i ≤ b i ∧ a i ∈ (Set.univ : Set ℝ) ∧ b i ∈ (Set.univ : Set ℝ) := by
    intro i _
    refine ⟨?_, mem_univ _, mem_univ _⟩
    dsimp [a, b]
    linarith [div_nonneg hδ_pos.le (sq_nonneg ((i : ℝ) + 1))]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.Ioo (a i) (b i)) := by
    have hdisj_icc := pairwiseDisjoint_periodicSqrt_witness (n := n) hδ_lt
    intro i hi j hj hij
    have hi_icc : i + 1 ∈ (↑(Finset.Icc 1 n) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hi⟩)
    have hj_icc : j + 1 ∈ (↑(Finset.Icc 1 n) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hj⟩)
    have h := hdisj_icc hi_icc hj_icc (by omega)
    dsimp [Function.onFun, a, b] at h ⊢
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hlen_eq : ∑ i ∈ Finset.range n, (b i - a i) =
      ∑ i ∈ Finset.Icc 1 n, |(2 * (i : ℝ)) - (2 * (i : ℝ) + δ / (i : ℝ) ^ 2)| := by
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnonneg : 0 ≤ δ / ((i : ℝ) + 1) ^ 2 := div_nonneg hδ_pos.le (sq_nonneg _)
    dsimp [a, b]
    push_cast
    have h1 : 2 * ((i : ℝ) + 1) + δ / ((i : ℝ) + 1) ^ 2 - 2 * ((i : ℝ) + 1) =
        δ / ((i : ℝ) + 1) ^ 2 := by ring
    have h2 : 2 * ((i : ℝ) + 1) - (2 * ((i : ℝ) + 1) + δ / ((i : ℝ) + 1) ^ 2) =
        -(δ / ((i : ℝ) + 1) ^ 2) := by ring
    rw [h1, h2, abs_neg, abs_of_nonneg hnonneg]
  have hlen_lt : ∑ i ∈ Finset.range n, (b i - a i) < δ₀ := by
    rw [hlen_eq]
    exact (sum_length_periodicSqrt_witness_lt n hδ_pos).trans_le h2δ_le
  have hosc_eq : ∑ i ∈ Finset.range n, dist (periodicSqrt (a i)) (periodicSqrt (b i)) =
      ∑ i ∈ Finset.Icc 1 n, Real.sqrt δ / (i : ℝ) := by
    rw [← sum_osc_periodicSqrt_witness_eq n hδ_pos.le (hδ_lt.le.trans (by norm_num)),
      sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.dist_eq]
    dsimp [a, b]
    push_cast
    rfl
  have hcontr := hAC n a b hab hdisj hlen_lt
  rw [hosc_eq] at hcontr
  linarith [hn n le_rfl]

/-! ### 4. Finite-Measure Test Set and Divergence of the Derivative Integral -/

/-- The finite-measure test set $A = \bigcup_{n=1}^{\infty} [2n, 2n + 1 / n^2]$, indexed by
`n : ℕ` corresponding to `n + 1 ≥ 1`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def periodicSqrtTestSet : Set ℝ :=
  ⋃ n : ℕ, Set.Icc (2 * ((n : ℝ) + 1)) (2 * ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2)

/-- Definitional equation for `periodicSqrtTestSet`. -/
theorem periodicSqrtTestSet_def :
    periodicSqrtTestSet =
      ⋃ n : ℕ, Set.Icc (2 * ((n : ℝ) + 1)) (2 * ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2) :=
  rfl

/-- `periodicSqrtTestSet` written as a bi-indexed union over `n ∈ Set.Ici (1 : ℕ)`. -/
theorem periodicSqrtTestSet_eq_biUnion_Ici_one :
    periodicSqrtTestSet =
      ⋃ n ∈ Set.Ici (1 : ℕ),
        Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
  rw [periodicSqrtTestSet_def]
  ext x
  simp only [mem_iUnion, mem_Ici, exists_prop]
  constructor
  · rintro ⟨n, hx⟩
    exact ⟨n + 1, Nat.succ_pos n, by simpa [Nat.cast_add, Nat.cast_one] using hx⟩
  · rintro ⟨n, hn, hx⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨m, by simpa [Nat.cast_add, Nat.cast_one] using hx⟩

/-- `periodicSqrtTestSet` is Borel measurable. -/
theorem measurableSet_periodicSqrtTestSet : MeasurableSet periodicSqrtTestSet := by
  rw [periodicSqrtTestSet_def]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_Icc

/-- The test set `periodicSqrtTestSet` has finite Lebesgue measure. -/
theorem volume_periodicSqrtTestSet_lt_top : volume periodicSqrtTestSet < ∞ := by
  rw [periodicSqrtTestSet_def]
  have hsumm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr h1
    simpa [Nat.cast_add, Nat.cast_one] using h2
  calc
    volume (⋃ n : ℕ, Set.Icc (2 * ((n : ℝ) + 1)) (2 * ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2))
      ≤ ∑' n : ℕ, volume
          (Set.Icc (2 * ((n : ℝ) + 1)) (2 * ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2)) :=
        measure_iUnion_le _
    _ = ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
        refine tsum_congr fun n ↦ ?_
        rw [Real.volume_Icc]
        congr 1
        ring
    _ = ENNReal.ofReal (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- On the open right arch $(2k, 2k + 1)$, `periodicSqrt` has derivative
$1 / (2 \sqrt{x - 2k})$. -/
theorem hasDerivAt_periodicSqrt_Ioo_right {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :
    HasDerivAt periodicSqrt (1 / (2 * Real.sqrt (x - 2 * (k : ℝ)))) x := by
  have hne : x - 2 * (k : ℝ) ≠ 0 := sub_ne_zero.mpr hx.1.ne'
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t - 2 * (k : ℝ)))
      (1 / (2 * Real.sqrt (x - 2 * (k : ℝ)))) x :=
    ((hasDerivAt_id x).sub_const (2 * (k : ℝ))).sqrt hne
  refine hsqrt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact periodicSqrt_eq_sqrt_sub_two_mul ⟨ht.1.le, ht.2.le⟩

/-- Derivative value of `periodicSqrt` on the open right arch $(2k, 2k + 1)$. -/
theorem deriv_periodicSqrt_Ioo_right {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :
    deriv periodicSqrt x = 1 / (2 * Real.sqrt (x - 2 * (k : ℝ))) :=
  (hasDerivAt_periodicSqrt_Ioo_right hx).deriv

/-- On the open left arch $(2k - 1, 2k)$, `periodicSqrt` has derivative
$-1 / (2 \sqrt{2k - x})$. -/
theorem hasDerivAt_periodicSqrt_Ioo_left {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ))) :
    HasDerivAt periodicSqrt (-1 / (2 * Real.sqrt (2 * (k : ℝ) - x))) x := by
  have hne : 2 * (k : ℝ) - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * (k : ℝ) - t))
      (-1 / (2 * Real.sqrt (2 * (k : ℝ) - x))) x := by
    simpa using ((hasDerivAt_const x (2 * (k : ℝ))).sub (hasDerivAt_id x)).sqrt hne
  refine hsqrt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact periodicSqrt_eq_sqrt_two_mul_sub ⟨ht.1.le, ht.2.le⟩

/-- Derivative value of `periodicSqrt` on the open left arch $(2k - 1, 2k)$. -/
theorem deriv_periodicSqrt_Ioo_left {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ))) :
    deriv periodicSqrt x = -1 / (2 * Real.sqrt (2 * (k : ℝ) - x)) :=
  (hasDerivAt_periodicSqrt_Ioo_left hx).deriv

private lemma pairwiseDisjoint_testSet_components :
    Pairwise (Disjoint on fun n : ℕ ↦
      Set.Icc (2 * ((n : ℝ) + 1)) (2 * ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hijR : ((i : ℝ) + 1) + 1 ≤ (j : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
  have hsq : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hle1 : 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  linarith [hxi.2, hxj.1, hijR, hle1]

/-- Exact Lebesgue integral of `deriv periodicSqrt` on the $n$-th component interval
$[2(n+1), 2(n+1) + 1/(n+1)^2]$. -/
theorem setIntegral_deriv_periodicSqrt_Icc (n : ℕ) :
    ∫ x in Set.Icc (2 * ((n : ℝ) + 1)) (2 * ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2),
        deriv periodicSqrt x =
      1 / ((n : ℝ) + 1) := by
  let a : ℝ := 2 * ((n : ℝ) + 1)
  let b : ℝ := a + 1 / ((n : ℝ) + 1) ^ 2
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) ^ 2 by positivity]
  have hac := absolutelyContinuousOnInterval_periodicSqrt a b
  have hftc := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hftc
  have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hle1 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
  have ha_val : periodicSqrt a = 0 := by
    have : a = 2 * (((n + 1 : ℤ) : ℝ)) := by dsimp [a]; push_cast; ring
    rw [this, periodicSqrt_two_mul_int]
  have hb_mem : b ∈ Set.Icc (2 * (((n + 1 : ℤ) : ℝ))) (2 * (((n + 1 : ℤ) : ℝ)) + 1) := by
    dsimp [a, b]
    push_cast
    exact ⟨by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) ^ 2 by positivity], by linarith⟩
  have hb_val : periodicSqrt b = 1 / ((n : ℝ) + 1) := by
    rw [periodicSqrt_eq_sqrt_sub_two_mul hb_mem]
    have hdiff : b - 2 * (((n + 1 : ℤ) : ℝ)) = 1 / ((n : ℝ) + 1) ^ 2 := by
      dsimp [a, b]
      push_cast
      ring
    rw [hdiff, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
  rw [hftc, hb_val, ha_val, sub_zero]

/-- Exact Lebesgue `lintegral` of `|deriv periodicSqrt|` on the $n$-th component interval
$[2(n+1), 2(n+1) + 1/(n+1)^2]$. -/
theorem setLIntegral_abs_deriv_periodicSqrt_Icc (n : ℕ) :
    ∫⁻ x in Set.Icc (2 * ((n : ℝ) + 1)) (2 * ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2),
        ENNReal.ofReal |deriv periodicSqrt x| =
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  let a : ℝ := 2 * ((n : ℝ) + 1)
  let b : ℝ := a + 1 / ((n : ℝ) + 1) ^ 2
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) ^ 2 by positivity]
  have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hle1 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
  have hint_ioc : IntegrableOn (deriv periodicSqrt) (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (absolutelyContinuousOnInterval_periodicSqrt a b).intervalIntegrable_deriv
  have hint_icc : IntegrableOn (deriv periodicSqrt) (Set.Icc a b) volume := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  have hnonneg_Ioo : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv periodicSqrt x := by
    intro x hx
    have hx' : x ∈ Set.Ioo (2 * (((n + 1 : ℤ) : ℝ))) (2 * (((n + 1 : ℤ) : ℝ)) + 1) := by
      dsimp [a, b] at hx
      push_cast
      exact ⟨hx.1, hx.2.trans_le (by linarith)⟩
    rw [deriv_periodicSqrt_Ioo_right hx']
    positivity
  have hnonneg_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), 0 ≤ deriv periodicSqrt x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hnonneg_Ioo x hx
  calc
    ∫⁻ x in Set.Icc a b, ENNReal.ofReal |deriv periodicSqrt x|
      = ∫⁻ x in Set.Ioo a b, ENNReal.ofReal |deriv periodicSqrt x| := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    _ = ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (deriv periodicSqrt x) :=
          setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
            rw [abs_of_nonneg (hnonneg_Ioo x hx)]
    _ = ∫⁻ x in Set.Icc a b, ENNReal.ofReal (deriv periodicSqrt x) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    _ = ENNReal.ofReal (∫ x in Set.Icc a b, deriv periodicSqrt x) :=
          (ofReal_integral_eq_lintegral_ofReal hint_icc hnonneg_ae).symm
    _ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          rw [setIntegral_deriv_periodicSqrt_Icc n]

/-- The Lebesgue integral of `|deriv periodicSqrt|` over the finite-measure test set
`periodicSqrtTestSet` is $\infty$. -/
theorem lintegral_abs_deriv_periodicSqrt_testSet_eq_top :
    ∫⁻ x in periodicSqrtTestSet, ENNReal.ofReal |deriv periodicSqrt x| = ∞ := by
  have hHarmonic_top : (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1))) = ∞ := by
    rw [ENNReal.tsum_eq_iSup_nat, eq_top_iff]
    have hTend :
        Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ENNReal.ofReal (1 / ((i : ℝ) + 1)))
          atTop (𝓝 ∞) :=
      (ENNReal.tendsto_ofReal_atTop.comp Real.tendsto_sum_range_one_div_nat_succ_atTop).congr
        fun N ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
    exact le_of_tendsto' hTend fun N ↦
      le_iSup (fun k : ℕ ↦ ∑ i ∈ Finset.range k, ENNReal.ofReal (1 / ((i : ℝ) + 1))) N
  rw [periodicSqrtTestSet_def,
    lintegral_iUnion (fun _ ↦ measurableSet_Icc) pairwiseDisjoint_testSet_components]
  simp_rw [setLIntegral_abs_deriv_periodicSqrt_Icc]
  exact hHarmonic_top

/-- `deriv periodicSqrt` is not integrable on `periodicSqrtTestSet`. -/
theorem not_integrableOn_deriv_periodicSqrt_testSet :
    ¬ IntegrableOn (deriv periodicSqrt) periodicSqrtTestSet volume := by
  intro hInt
  have htop : (∫⁻ x in periodicSqrtTestSet, ‖deriv periodicSqrt x‖ₑ) = ∞ := by
    simpa [Real.eNorm_eq_ofReal_abs] using lintegral_abs_deriv_periodicSqrt_testSet_eq_top
  exact hInt.2.ne htop

/-- `deriv periodicSqrt` does not belong to $L^1_G(\mathbb{R})$, witnessed by the finite-measure
set `periodicSqrtTestSet`. -/
theorem not_memFiniteMeasureIntegrableOn_deriv_periodicSqrt :
    ¬ MemFiniteMeasureIntegrableOn (deriv periodicSqrt) Set.univ volume := by
  intro hG
  have hInt := (memFiniteMeasureIntegrableOn_iff.mp hG).2 measurableSet_periodicSqrtTestSet
    (subset_univ _) volume_periodicSqrtTestSet_lt_top
  exact not_integrableOn_deriv_periodicSqrt_testSet hInt

/-! ### 5. Infinite Superlevel Measures and Non-Membership in $L^1_H(\mathbb{R})$ -/

/-- For every $r > 0$, the strict superlevel set $\{x \in \mathbb{R} \mid r < |f'(x)|\}$ has
infinite Lebesgue measure. -/
theorem volume_gt_abs_deriv_periodicSqrt_eq_top {r : ℝ} (hr : 0 < r) :
    volume {x : ℝ | r < |deriv periodicSqrt x|} = ∞ := by
  let ℓ : ℝ := min (1 / 2) (1 / (8 * r ^ 2))
  have hℓ_pos : 0 < ℓ := lt_min (by positivity) (by positivity)
  have hℓ_half : ℓ ≤ 1 / 2 := min_le_left _ _
  have hℓ_bound : ℓ ≤ 1 / (8 * r ^ 2) := min_le_right _ _
  let U : ℕ → Set ℝ := fun k ↦ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + ℓ)
  have hU_meas : ∀ k : ℕ, MeasurableSet (U k) := fun _ ↦ measurableSet_Ioo
  have hU_disj : Pairwise (Disjoint on U) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    dsimp [U] at hxi hxj
    linarith [hxi.2, hxj.1, hijR, hℓ_half]
  have hU_sub : (⋃ k : ℕ, U k) ⊆ {x : ℝ | r < |deriv periodicSqrt x|} := by
    refine iUnion_subset fun k x hx ↦ ?_
    dsimp [U] at hx
    have hx' : x ∈ Set.Ioo (2 * ((k : ℤ) : ℝ)) (2 * ((k : ℤ) : ℝ) + 1) := by
      push_cast
      exact ⟨hx.1, hx.2.trans_le (by linarith)⟩
    have hderiv : deriv periodicSqrt x = 1 / (2 * Real.sqrt (x - 2 * (k : ℝ))) := by
      simpa using deriv_periodicSqrt_Ioo_right hx'
    have hdx_pos : 0 < x - 2 * (k : ℝ) := by linarith [hx.1]
    have hdx_lt : x - 2 * (k : ℝ) < 1 / (4 * r ^ 2) := by
      have h1 : 1 / (8 * r ^ 2) < 1 / (4 * r ^ 2) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith [sq_pos_of_pos hr])
      linarith [hx.2, hℓ_bound]
    have hsqrt_pos : 0 < Real.sqrt (x - 2 * (k : ℝ)) := Real.sqrt_pos.mpr hdx_pos
    have hsqrt_lt : Real.sqrt (x - 2 * (k : ℝ)) < 1 / (2 * r) := by
      have h := Real.sqrt_lt_sqrt hdx_pos.le hdx_lt
      have hrhs : Real.sqrt (1 / (4 * r ^ 2)) = 1 / (2 * r) := by
        rw [show (1 : ℝ) / (4 * r ^ 2) = (1 / (2 * r)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rwa [hrhs] at h
    have h2sqrt_lt : 2 * Real.sqrt (x - 2 * (k : ℝ)) < 1 / r := by
      have hmul := mul_lt_mul_of_pos_left hsqrt_lt (by norm_num : (0 : ℝ) < 2)
      rwa [show (2 : ℝ) * (1 / (2 * r)) = 1 / r by field_simp] at hmul
    have hr_lt : r < 1 / (2 * Real.sqrt (x - 2 * (k : ℝ))) := by
      rw [← one_div_one_div r]
      exact one_div_lt_one_div_of_lt (by positivity) h2sqrt_lt
    change r < |deriv periodicSqrt x|
    rw [hderiv, abs_of_pos (by positivity)]
    exact hr_lt
  have hSum_top : (∑' _ : ℕ, ENNReal.ofReal ℓ) = ∞ := by
    rw [ENNReal.tsum_eq_iSup_nat, eq_top_iff]
    have hTendReal : Tendsto (fun N : ℕ ↦ (N : ℝ) * ℓ) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hℓ_pos
    have hTend :
        Tendsto (fun N : ℕ ↦ ∑ _ ∈ Finset.range N, ENNReal.ofReal ℓ) atTop (𝓝 ∞) :=
      (ENNReal.tendsto_ofReal_atTop.comp hTendReal).congr fun N ↦ by
        simp [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    exact le_of_tendsto' hTend fun N ↦
      le_iSup (fun m : ℕ ↦ ∑ _ ∈ Finset.range m, ENNReal.ofReal ℓ) N
  refine top_unique ?_
  calc
    ∞ = ∑' _ : ℕ, ENNReal.ofReal ℓ := hSum_top.symm
    _ = ∑' k : ℕ, volume (U k) := by
        refine tsum_congr fun k ↦ ?_
        dsimp [U]
        rw [Real.volume_Ioo]
        congr 1
        ring
    _ = volume (⋃ k : ℕ, U k) := (measure_iUnion hU_disj hU_meas).symm
    _ ≤ volume {x : ℝ | r < |deriv periodicSqrt x|} := measure_mono hU_sub

/-- For every $r > 0$, the non-strict superlevel set $\{x \in \mathbb{R} \mid r \le |f'(x)|\}$ has
infinite Lebesgue measure. -/
theorem volume_ge_abs_deriv_periodicSqrt_eq_top {r : ℝ} (hr : 0 < r) :
    volume {x : ℝ | r ≤ |deriv periodicSqrt x|} = ∞ := by
  refine top_unique ?_
  rw [← volume_gt_abs_deriv_periodicSqrt_eq_top hr]
  exact measure_mono fun _ (hx : r < _) ↦ hx.le

/-- `deriv periodicSqrt` does not belong to $L^1_H(\mathbb{R})$. -/
theorem not_memSuperlevelFiniteOn_deriv_periodicSqrt :
    ¬ MemSuperlevelFiniteOn (deriv periodicSqrt) Set.univ volume := by
  intro hH
  obtain ⟨_, M, hM_pos, hfin⟩ := memSuperlevelFiniteOn_iff.mp hH
  have hEq : {x ∈ (Set.univ : Set ℝ) | M ≤ ‖deriv periodicSqrt x‖} =
      {x : ℝ | M ≤ |deriv periodicSqrt x|} := by
    ext x
    simp [Real.norm_eq_abs]
  rw [hEq, volume_ge_abs_deriv_periodicSqrt_eq_top hM_pos] at hfin
  exact hfin.ne rfl

/-- Non-membership of `deriv periodicSqrt` in $L^1_G(\mathbb{R})$ deduced from
$L^1_G(\mathbb{R}) \subseteq L^1_H(\mathbb{R})$. -/
theorem not_memFiniteMeasureIntegrableOn_deriv_periodicSqrt_via_superlevel :
    ¬ MemFiniteMeasureIntegrableOn (deriv periodicSqrt) Set.univ volume := fun hG ↦
  not_memSuperlevelFiniteOn_deriv_periodicSqrt hG.memSuperlevelFiniteOn_univ

end Papers.arxiv_2510_20843
