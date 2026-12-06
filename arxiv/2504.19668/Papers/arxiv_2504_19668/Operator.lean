module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan and Madan Mohan Soren,
   "Weighted approximation By Max-product Kantrovich type Exponential Sampling Series",
   arXiv:2504.19668 (2025-04-28), https://arxiv.org/abs/2504.19668.
   Original paper copyright (c) 2025 Satyaranjan Pradhan and Madan Mohan Soren, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2504_19668.WeightedSpaces
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Kernel Moments and Max-Product Kantorovich Exponential Sampling Operators

This module formalizes the discrete absolute and algebraic kernel moments `m_κ(ϰ)` and
`𝓐_k(ϰ, s)`, kernel conditions `(ϰ₁)`, `(ϰ₂)`, `(ϰ₃)`, the kernel moment and lower-bound
lemmas (Lemmas 2.3, 2.4, 2.5), the max-product Kantorovich exponential sampling operator
`𝓜^ϰ_m(h, z)` on compact intervals and on `(0, ∞)` (Definition 2.6), and its sublinearity,
monotonicity, Lipschitz, and positive homogeneity properties (Lemma 2.7) from Section 2 of
Satyaranjan Pradhan and Madan Mohan Soren, *"Weighted approximation By Max-product Kantrovich type
Exponential Sampling Series"* (`arXiv:2504.19668v1`).

## Main declarations

- `discreteAbsMoment`, `HasFiniteDiscreteMoment`, `discreteAbsMoment_nonneg`,
  `abs_kernel_mul_rpow_le_discreteAbsMoment`, `discreteAbsMoment_le`: discrete absolute moment
  `m_κ(ϰ)` and condition `(ϰ₁)`.
- `hasFiniteDiscreteMoment_of_le`, `discreteAbsMoment_le_add_of_le`: Lemma 2.3.
- `abs_kernel_le_of_lt_abs_sub_log`, `kernel_tail_decay`: Lemma 2.4.
- `kernelIccInf`, `kernelIccInf_le_sSup_Icc`, `kernelIccInf_le_sSup_univ`,
  `kernelIccInf_le_sSup_abs_univ`: condition `(ϰ₂)` and Lemma 2.5.
- `discreteAlgMoment`: discrete algebraic moment `𝓐_k(ϰ, s)`.
- `intervalIndexSet`, `maxProdKantorovichOn`, `maxProdKantorovich`, `linearKantorovich`:
  Definition 2.6 and linear Kantorovich exponential sampling operator.
- `maxProdKantorovichOn_mono`, `maxProdKantorovichOn_add_le`,
  `abs_maxProdKantorovichOn_sub_le`, `maxProdKantorovichOn_const_mul`,
  `maxProdKantorovichOn_const`, `maxProdKantorovich_const`: Lemma 2.7.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19668v1`, Section 2):
- Kernel conditions `(ϰ₁)` and `(ϰ₂)` (`main.tex` lines 194--199).
- Lemma 2.3 (`main.tex` lines 201--211): `hasFiniteDiscreteMoment_of_le`,
  `discreteAbsMoment_le_add_of_le`.
- Lemma 2.4 (`main.tex` lines 212--223): `abs_kernel_le_of_lt_abs_sub_log`,
  `kernel_tail_decay`.
- Lemma 2.5 (`main.tex` lines 224--236): `kernelIccInf_le_sSup_Icc`,
  `kernelIccInf_le_sSup_univ`.
- Definition 2.6 (`main.tex` lines 238--240): `intervalIndexSet`, `maxProdKantorovichOn`,
  `maxProdKantorovich`.
- Lemma 2.7 (`main.tex` lines 242--257): `maxProdKantorovichOn_mono`,
  `maxProdKantorovichOn_add_le`, `abs_maxProdKantorovichOn_sub_le`,
  `maxProdKantorovichOn_const_mul`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2504_19668

/-! ### Discrete absolute moments `m_κ(ϰ)` and Lemmas 2.3--2.4 -/

/-- Discrete absolute moment of order `κ` of a kernel `ϰ : ℝ → ℝ`:
`sup_{s > 0} sup_{j ∈ ℤ} |ϰ(e^{-j} s)| * |j - log s|^κ`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteAbsMoment (ϰ : ℝ → ℝ) (κ : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ s : ℝ, 0 < s ∧
    y = sSup (range fun j : ℤ ↦ |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ) }

/-- Condition `(ϰ₁)` of order `κ`: uniform boundedness of `|ϰ(e^{-j} s)| * |j - log s|^κ`
over all `s > 0` and `j : ℤ`. -/
@[expose, nolint defsWithUnderscore]
def HasFiniteDiscreteMoment (ϰ : ℝ → ℝ) (κ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s > 0, ∀ j : ℤ, |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ ≤ C

private def absMomentOuterSet (ϰ : ℝ → ℝ) (κ : ℝ) : Set ℝ :=
  { y : ℝ | ∃ s : ℝ, 0 < s ∧
    y = sSup (range fun j : ℤ ↦ |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ) }

private lemma absMomentOuterSet_nonempty (ϰ : ℝ → ℝ) (κ : ℝ) :
    (absMomentOuterSet ϰ κ).Nonempty :=
  ⟨sSup (range fun j : ℤ ↦ |ϰ (Real.exp (-j) * 1)| * |(j : ℝ) - Real.log 1| ^ κ),
    1, zero_lt_one, rfl⟩

private lemma absMomentInner_nonneg (ϰ : ℝ → ℝ) (κ s : ℝ) :
    0 ≤ sSup (range fun j : ℤ ↦ |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ) := by
  by_cases hbdd : BddAbove (range fun j : ℤ ↦ |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ)
  · have h0 : 0 ≤ |ϰ (Real.exp (-(0 : ℤ)) * s)| * |((0 : ℤ) : ℝ) - Real.log s| ^ κ := by
      positivity
    exact h0.trans (le_csSup hbdd ⟨0, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

private lemma absMomentInner_bddAbove {ϰ : ℝ → ℝ} {κ : ℝ} (hϰ : HasFiniteDiscreteMoment ϰ κ)
    {s : ℝ} (hs : 0 < s) :
    BddAbove (range fun j : ℤ ↦ |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ) := by
  obtain ⟨C, hC⟩ := hϰ
  exact ⟨C, forall_mem_range.mpr fun j ↦ hC s hs j⟩

private lemma absMomentOuterSet_bddAbove {ϰ : ℝ → ℝ} {κ : ℝ} (hϰ : HasFiniteDiscreteMoment ϰ κ) :
    BddAbove (absMomentOuterSet ϰ κ) := by
  obtain ⟨C, hC⟩ := hϰ
  refine ⟨C, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  exact csSup_le (range_nonempty _) (forall_mem_range.mpr fun j ↦ hC s hs j)

/-- Nonnegativity of `discreteAbsMoment ϰ κ`. -/
theorem discreteAbsMoment_nonneg (ϰ : ℝ → ℝ) (κ : ℝ) : 0 ≤ discreteAbsMoment ϰ κ := by
  by_cases hbdd : BddAbove (absMomentOuterSet ϰ κ)
  · exact (absMomentInner_nonneg ϰ κ 1).trans (le_csSup hbdd ⟨1, zero_lt_one, rfl⟩)
  · exact (Real.sSup_of_not_bddAbove hbdd).ge

/-- Pointwise bound `|ϰ(e^{-j} s)| * |j - log s|^κ ≤ discreteAbsMoment ϰ κ` under
`HasFiniteDiscreteMoment ϰ κ`. -/
theorem abs_kernel_mul_rpow_le_discreteAbsMoment {ϰ : ℝ → ℝ} {κ : ℝ}
    (hϰ : HasFiniteDiscreteMoment ϰ κ) {s : ℝ} (hs : 0 < s) (j : ℤ) :
    |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ ≤ discreteAbsMoment ϰ κ := by
  have h1 : |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ ≤
      sSup (range fun i : ℤ ↦ |ϰ (Real.exp (-i) * s)| * |(i : ℝ) - Real.log s| ^ κ) :=
    le_csSup (absMomentInner_bddAbove hϰ hs) ⟨j, rfl⟩
  exact h1.trans (le_csSup (absMomentOuterSet_bddAbove hϰ) ⟨s, hs, rfl⟩)

/-- Upper bound `discreteAbsMoment ϰ κ ≤ C` whenever `|ϰ(e^{-j} s)| * |j - log s|^κ ≤ C`
for all `s > 0` and `j : ℤ`. -/
theorem discreteAbsMoment_le {ϰ : ℝ → ℝ} {κ C : ℝ}
    (hb : ∀ s > 0, ∀ j : ℤ, |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ ≤ C) :
    discreteAbsMoment ϰ κ ≤ C := by
  refine csSup_le (absMomentOuterSet_nonempty ϰ κ) ?_
  rintro y ⟨s, hs, rfl⟩
  exact csSup_le (range_nonempty _) (forall_mem_range.mpr fun j ↦ hb s hs j)

/-- **Lemma 2.3**: If `ϰ` is bounded (`HasFiniteDiscreteMoment ϰ 0`) and satisfies `(ϰ₁)` of
order `κ` (`HasFiniteDiscreteMoment ϰ κ`), then `HasFiniteDiscreteMoment ϰ μ` holds for every
`0 ≤ μ ≤ κ`. -/
theorem hasFiniteDiscreteMoment_of_le {ϰ : ℝ → ℝ} {κ μ : ℝ}
    (h0 : HasFiniteDiscreteMoment ϰ 0) (hκ : HasFiniteDiscreteMoment ϰ κ)
    (hμ₀ : 0 ≤ μ) (hμκ : μ ≤ κ) : HasFiniteDiscreteMoment ϰ μ := by
  refine ⟨discreteAbsMoment ϰ 0 + discreteAbsMoment ϰ κ, fun s hs j ↦ ?_⟩
  rcases le_or_gt |(j : ℝ) - Real.log s| 1 with hle | hgt
  · have hrpow : |(j : ℝ) - Real.log s| ^ μ ≤ 1 := Real.rpow_le_one (abs_nonneg _) hle hμ₀
    have hm0 := abs_kernel_mul_rpow_le_discreteAbsMoment h0 hs j
    simp only [Real.rpow_zero, mul_one] at hm0
    have h1 : |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ μ ≤ discreteAbsMoment ϰ 0 :=
      (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)).trans (by simpa using hm0)
    linarith [discreteAbsMoment_nonneg ϰ κ]
  · have hrpow : |(j : ℝ) - Real.log s| ^ μ ≤ |(j : ℝ) - Real.log s| ^ κ :=
      Real.rpow_le_rpow_of_exponent_le hgt.le hμκ
    have hmκ := abs_kernel_mul_rpow_le_discreteAbsMoment hκ hs j
    have h1 : |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ μ ≤ discreteAbsMoment ϰ κ :=
      (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)).trans hmκ
    linarith [discreteAbsMoment_nonneg ϰ 0]

/-- Explicit moment bound `m_μ(ϰ) ≤ m_0(ϰ) + m_κ(ϰ)` in Lemma 2.3 (`0 ≤ μ ≤ κ`). -/
theorem discreteAbsMoment_le_add_of_le {ϰ : ℝ → ℝ} {κ μ : ℝ}
    (h0 : HasFiniteDiscreteMoment ϰ 0) (hκ : HasFiniteDiscreteMoment ϰ κ)
    (hμ₀ : 0 ≤ μ) (hμκ : μ ≤ κ) :
    discreteAbsMoment ϰ μ ≤ discreteAbsMoment ϰ 0 + discreteAbsMoment ϰ κ := by
  obtain ⟨_, hC⟩ := hasFiniteDiscreteMoment_of_le h0 hκ hμ₀ hμκ
  refine discreteAbsMoment_le fun s hs j ↦ ?_
  rcases le_or_gt |(j : ℝ) - Real.log s| 1 with hle | hgt
  · have hrpow : |(j : ℝ) - Real.log s| ^ μ ≤ 1 := Real.rpow_le_one (abs_nonneg _) hle hμ₀
    have hm0 := abs_kernel_mul_rpow_le_discreteAbsMoment h0 hs j
    simp only [Real.rpow_zero, mul_one] at hm0
    have h1 : |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ μ ≤ discreteAbsMoment ϰ 0 :=
      (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)).trans (by simpa using hm0)
    linarith [discreteAbsMoment_nonneg ϰ κ]
  · have hrpow : |(j : ℝ) - Real.log s| ^ μ ≤ |(j : ℝ) - Real.log s| ^ κ :=
      Real.rpow_le_rpow_of_exponent_le hgt.le hμκ
    have hmκ := abs_kernel_mul_rpow_le_discreteAbsMoment hκ hs j
    have h1 : |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ μ ≤ discreteAbsMoment ϰ κ :=
      (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)).trans hmκ
    linarith [discreteAbsMoment_nonneg ϰ 0]

/-- **Lemma 2.4 (pointwise tail bound)**: For `κ > 0`, `ρ > 0`, `m > 0`, `s > 0`, and any `j : ℤ`
with `m * ρ < |j - log s|`, `|ϰ(e^{-j} s)| ≤ m_κ(ϰ) / (m * ρ)^κ`. -/
theorem abs_kernel_le_of_lt_abs_sub_log {ϰ : ℝ → ℝ} {κ : ℝ} (hκ_pos : 0 < κ)
    (hϰ : HasFiniteDiscreteMoment ϰ κ) {ρ m s : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hs : 0 < s)
    {j : ℤ} (hdist : m * ρ < |(j : ℝ) - Real.log s|) :
    |ϰ (Real.exp (-j) * s)| ≤ discreteAbsMoment ϰ κ / (m * ρ) ^ κ := by
  have hmρ_pos : 0 < m * ρ := mul_pos hm hρ
  have hpow_pos : 0 < (m * ρ) ^ κ := Real.rpow_pos_of_pos hmρ_pos κ
  have hpow_le : (m * ρ) ^ κ ≤ |(j : ℝ) - Real.log s| ^ κ :=
    Real.rpow_le_rpow hmρ_pos.le hdist.le hκ_pos.le
  rw [le_div_iff₀ hpow_pos]
  calc
    |ϰ (Real.exp (-j) * s)| * (m * ρ) ^ κ
        ≤ |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ κ :=
      mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
    _ ≤ discreteAbsMoment ϰ κ := abs_kernel_mul_rpow_le_discreteAbsMoment hϰ hs j

/-- **Lemma 2.4 (uniform `O(m^{-κ})` asymptotic tail bound)**: Uniformly over all `s > 0` and
`j : ℤ` with `|j - log s| > m * ρ`, `|ϰ(e^{-j} s)| ≤ (m_κ(ϰ) / ρ^κ) * m^(-κ)` for all `m > 0`. -/
theorem kernel_tail_decay {ϰ : ℝ → ℝ} {κ : ℝ} (hκ_pos : 0 < κ)
    (hϰ : HasFiniteDiscreteMoment ϰ κ) {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm : 0 < m)
    {s : ℝ} (hs : 0 < s) {j : ℤ} (hdist : m * ρ < |(j : ℝ) - Real.log s|) :
    |ϰ (Real.exp (-j) * s)| ≤ (discreteAbsMoment ϰ κ / ρ ^ κ) * m ^ (-κ) := by
  refine (abs_kernel_le_of_lt_abs_sub_log hκ_pos hϰ hρ hm hs hdist).trans_eq ?_
  rw [Real.mul_rpow hm.le hρ.le, Real.rpow_neg hm.le]
  ring

/-! ### Condition `(ϰ₂)`, Lemma 2.5, and algebraic moments `𝓐_k(ϰ, s)` -/

/-- Infimum `ζ_ϰ = inf_{z ∈ [1, e]} ϰ(z)` from kernel condition `(ϰ₂)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kernelIccInf (ϰ : ℝ → ℝ) : ℝ :=
  sInf (ϰ '' Icc 1 (Real.exp 1))

private lemma exp_neg_floor_mul_rpow_mem_Icc {m z : ℝ} (hm : 0 < m) (hz : 0 < z) :
    Real.exp (-(⌊m * Real.log z⌋ : ℤ)) * z ^ m ∈ Icc (1 : ℝ) (Real.exp 1) := by
  have _ := hm
  have hlog : Real.log (Real.exp (-(⌊m * Real.log z⌋ : ℤ)) * z ^ m) =
      m * Real.log z - (⌊m * Real.log z⌋ : ℝ) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hz m).ne',
      Real.log_exp, Real.log_rpow hz]
    ring
  have h0 : 0 ≤ m * Real.log z - (⌊m * Real.log z⌋ : ℝ) :=
    sub_nonneg.mpr (Int.floor_le _)
  have h1 : m * Real.log z - (⌊m * Real.log z⌋ : ℝ) ≤ 1 :=
    (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
  have hpos : 0 < Real.exp (-(⌊m * Real.log z⌋ : ℤ)) * z ^ m :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hz m)
  refine ⟨?_, ?_⟩
  · rw [← Real.log_le_log_iff zero_lt_one hpos, Real.log_one, hlog]
    exact h0
  · rw [← Real.log_le_log_iff hpos (Real.exp_pos 1), Real.log_exp, hlog]
    exact h1

/-- **Lemma 2.5 (1)**: For `z ∈ [a, b] ⊂ (0, ∞)` and `m > 0`, whenever `⌈m * log a⌉ ≤ ⌊m * log z⌋`,
`ζ_ϰ ≤ sup_{j ∈ [⌈m * log a⌉, ⌊m * log b⌋]} |ϰ(e^{-j} z^m)|`. -/
theorem kernelIccInf_le_sSup_Icc {ϰ : ℝ → ℝ} (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    {a b m z : ℝ} (hm : 0 < m) (hz : 0 < z) (hzb : z ≤ b)
    (hlo : ⌈m * Real.log a⌉ ≤ ⌊m * Real.log z⌋) :
    kernelIccInf ϰ ≤
      sSup ((fun j : ℤ ↦ |ϰ (Real.exp (-j) * z ^ m)|) ''
        { j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ }) := by
  let j₁ : ℤ := ⌊m * Real.log z⌋
  have hj₁_mem : j₁ ∈ { j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ } :=
    ⟨hlo, Int.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hz hzb) hm.le)⟩
  have hpt_mem : Real.exp (-j₁) * z ^ m ∈ Icc (1 : ℝ) (Real.exp 1) :=
    exp_neg_floor_mul_rpow_mem_Icc hm hz
  have hfin : ({ j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ }).Finite :=
    finite_Icc _ _
  calc
    kernelIccInf ϰ ≤ ϰ (Real.exp (-j₁) * z ^ m) :=
      csInf_le hbdd_below ⟨Real.exp (-j₁) * z ^ m, hpt_mem, rfl⟩
    _ ≤ |ϰ (Real.exp (-j₁) * z ^ m)| := le_abs_self _
    _ ≤ sSup ((fun j : ℤ ↦ |ϰ (Real.exp (-j) * z ^ m)|) ''
          { j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ }) :=
      le_csSup (hfin.image _).bddAbove ⟨j₁, hj₁_mem, rfl⟩

/-- **Lemma 2.5 (2) (signed supremum)**: For every `z > 0` and `m > 0`,
`ζ_ϰ ≤ sup_{j ∈ ℤ} ϰ(e^{-j} z^m)`. -/
theorem kernelIccInf_le_sSup_univ {ϰ : ℝ → ℝ}
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (h0 : HasFiniteDiscreteMoment ϰ 0) {z m : ℝ} (hz : 0 < z) (hm : 0 < m) :
    kernelIccInf ϰ ≤ sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) := by
  let j₁ : ℤ := ⌊m * Real.log z⌋
  have hpt_mem : Real.exp (-j₁) * z ^ m ∈ Icc (1 : ℝ) (Real.exp 1) :=
    exp_neg_floor_mul_rpow_mem_Icc hm hz
  obtain ⟨C, hC⟩ := h0
  have hbdd_above : BddAbove (range fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) := by
    refine ⟨C, forall_mem_range.mpr fun j ↦ (le_abs_self _).trans ?_⟩
    have hzm := hC (z ^ m) (Real.rpow_pos_of_pos hz m) j
    simpa only [Real.rpow_zero, mul_one] using hzm
  calc
    kernelIccInf ϰ ≤ ϰ (Real.exp (-j₁) * z ^ m) :=
      csInf_le hbdd_below ⟨Real.exp (-j₁) * z ^ m, hpt_mem, rfl⟩
    _ ≤ sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) :=
      le_csSup hbdd_above ⟨j₁, rfl⟩

/-- **Lemma 2.5 (2) (absolute supremum)**: For every `z > 0` and `m > 0`,
`ζ_ϰ ≤ sup_{j ∈ ℤ} |ϰ(e^{-j} z^m)|`. -/
theorem kernelIccInf_le_sSup_abs_univ {ϰ : ℝ → ℝ}
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (h0 : HasFiniteDiscreteMoment ϰ 0) {z m : ℝ} (hz : 0 < z) (hm : 0 < m) :
    kernelIccInf ϰ ≤ sSup (range fun j : ℤ ↦ |ϰ (Real.exp (-j) * z ^ m)|) := by
  obtain ⟨C, hC⟩ := h0
  have hbdd_above : BddAbove (range fun j : ℤ ↦ |ϰ (Real.exp (-j) * z ^ m)|) := by
    refine ⟨C, forall_mem_range.mpr fun j ↦ ?_⟩
    have hzm := hC (z ^ m) (Real.rpow_pos_of_pos hz m) j
    simpa only [Real.rpow_zero, mul_one] using hzm
  refine (kernelIccInf_le_sSup_univ hbdd_below ⟨C, hC⟩ hz hm).trans ?_
  exact csSup_le (range_nonempty _) (forall_mem_range.mpr fun j ↦
    (le_abs_self _).trans (le_csSup hbdd_above ⟨j, rfl⟩))

/-- Discrete algebraic moment `𝓐_k(ϰ, s) = sup_{j ∈ ℤ} ϰ(e^{-j} s) * (j - log s)^k` of order `k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteAlgMoment (ϰ : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * s) * ((j : ℝ) - Real.log s) ^ k)

/-- Definitional unfolding lemma for `discreteAlgMoment`. -/
theorem discreteAlgMoment_def (ϰ : ℝ → ℝ) (k : ℕ) (s : ℝ) :
    discreteAlgMoment ϰ k s =
      sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * s) * ((j : ℝ) - Real.log s) ^ k) := by
  rfl

/-- At order `k = 0`, `discreteAlgMoment ϰ 0 s = sup_{j ∈ ℤ} ϰ(e^{-j} s)`. -/
theorem discreteAlgMoment_zero (ϰ : ℝ → ℝ) (s : ℝ) :
    discreteAlgMoment ϰ 0 s = sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * s)) := by
  simp [discreteAlgMoment]

/-! ### Definition 2.6 and Lemma 2.7: Max-product Kantorovich exponential sampling operator -/

/-- Index set `𝕀_m = { j ∈ ℤ | ⌈m * log a⌉ ≤ j ∧ j ≤ ⌊m * log b⌋ - 1 }` from Definition 2.6. -/
@[expose, nolint defsWithUnderscore]
def intervalIndexSet (a b m : ℝ) : Set ℤ :=
  { j : ℤ | ⌈m * Real.log a⌉ ≤ j ∧ j ≤ ⌊m * Real.log b⌋ - 1 }

/-- Max-product Kantorovich exponential sampling operator `𝓜^ϰ_m(h, z)` over an index set
`Λ : Set ℤ` (Definition 2.6). -/
@[nolint defsWithUnderscore]
noncomputable def maxProdKantorovichOn (Λ : Set ℤ) (ϰ h : ℝ → ℝ) (m z : ℝ) : ℝ :=
  (sSup ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))) '' Λ)) /
    (sSup ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ))

/-- Global max-product Kantorovich exponential sampling operator `𝓜^ϰ_m(h, z)` on `(0, ∞)`
(`Λ = Set.univ`). -/
@[nolint defsWithUnderscore]
noncomputable def maxProdKantorovich (ϰ h : ℝ → ℝ) (m z : ℝ) : ℝ :=
  maxProdKantorovichOn univ ϰ h m z

/-- Definitional unfolding lemma for `maxProdKantorovich`. -/
theorem maxProdKantorovich_def (ϰ h : ℝ → ℝ) (m z : ℝ) :
    maxProdKantorovich ϰ h m z = maxProdKantorovichOn univ ϰ h m z := by rfl

/-- Linear Kantorovich exponential sampling series `I^ϰ_m(h, z)` for comparison in Theorem 3.4. -/
@[nolint defsWithUnderscore]
noncomputable def linearKantorovich (ϰ h : ℝ → ℝ) (m z : ℝ) : ℝ :=
  ∑' j : ℤ, ϰ (Real.exp (-j) * z ^ m) *
    (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))

/-- Definitional unfolding lemma for `linearKantorovich`. -/
theorem linearKantorovich_def (ϰ h : ℝ → ℝ) (m z : ℝ) :
    linearKantorovich ϰ h m z =
      ∑' j : ℤ, ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)) := by rfl

/-- Unfolding equation for `maxProdKantorovich`. -/
theorem maxProdKantorovich_eq (ϰ h : ℝ → ℝ) (m z : ℝ) :
    maxProdKantorovich ϰ h m z =
      (sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)))) /
      (sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m))) := by
  simp [maxProdKantorovich, maxProdKantorovichOn]

/-- **Lemma 2.7 (1)**: Pointwise monotonicity of `maxProdKantorovichOn Λ ϰ · m z` on nonnegative
locally integrable functions (`ϰ ≥ 0`, `m > 0`). -/
theorem maxProdKantorovichOn_mono {Λ : Set ℤ} (hΛ : Λ.Nonempty) {ϰ h g : ℝ → ℝ} {m z : ℝ}
    (hm : 0 < m)
    (hϰ_nn : ∀ j ∈ Λ, 0 ≤ ϰ (Real.exp (-j) * z ^ m))
    (hden_pos : 0 < sSup ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ))
    (hh_int : ∀ j ∈ Λ, IntervalIntegrable (fun v : ℝ ↦ h (Real.exp v)) volume
      ((j : ℝ) / m) (((j : ℝ) + 1) / m))
    (hg_int : ∀ j ∈ Λ, IntervalIntegrable (fun v : ℝ ↦ g (Real.exp v)) volume
      ((j : ℝ) / m) (((j : ℝ) + 1) / m))
    (hg_bdd : BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v))) '' Λ))
    (hle : ∀ x > 0, h x ≤ g x) :
    maxProdKantorovichOn Λ ϰ h m z ≤ maxProdKantorovichOn Λ ϰ g m z := by
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  refine csSup_le (hΛ.image _) ?_
  rintro _ ⟨j, hj, rfl⟩
  have hab : (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := div_le_div_of_nonneg_right (by linarith) hm.le
  have hint_le : (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)) ≤
      ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v) :=
    intervalIntegral.integral_mono_on hab (hh_int j hj) (hg_int j hj) fun v _ ↦
      hle _ (Real.exp_pos v)
  have hterm_le : ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)) ≤
      ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le hm.le) (hϰ_nn j hj)
  exact hterm_le.trans (le_csSup hg_bdd ⟨j, hj, rfl⟩)

/-- **Lemma 2.7 (2)**: Subadditivity `𝓜^ϰ_m(h + g, z) ≤ 𝓜^ϰ_m(h, z) + 𝓜^ϰ_m(g, z)`. -/
theorem maxProdKantorovichOn_add_le {Λ : Set ℤ} (hΛ : Λ.Nonempty) {ϰ h g : ℝ → ℝ} {m z : ℝ}
    (hm : 0 < m)
    (hϰ_nn : ∀ j ∈ Λ, 0 ≤ ϰ (Real.exp (-j) * z ^ m))
    (hden_pos : 0 < sSup ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ))
    (hh_int : ∀ j ∈ Λ, IntervalIntegrable (fun v : ℝ ↦ h (Real.exp v)) volume
      ((j : ℝ) / m) (((j : ℝ) + 1) / m))
    (hg_int : ∀ j ∈ Λ, IntervalIntegrable (fun v : ℝ ↦ g (Real.exp v)) volume
      ((j : ℝ) / m) (((j : ℝ) + 1) / m))
    (hh_bdd : BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))) '' Λ))
    (hg_bdd : BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v))) '' Λ)) :
    maxProdKantorovichOn Λ ϰ (h + g) m z ≤
      maxProdKantorovichOn Λ ϰ h m z + maxProdKantorovichOn Λ ϰ g m z := by
  have _ := hm
  have _ := hϰ_nn
  rw [maxProdKantorovichOn, maxProdKantorovichOn, maxProdKantorovichOn, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  refine csSup_le (hΛ.image _) ?_
  rintro _ ⟨j, hj, rfl⟩
  dsimp only
  have hadd : ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, (h + g) (Real.exp v)) =
      ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)) +
      ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v)) := by
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (hh_int j hj) (hg_int j hj)]; ring
  rw [hadd]
  exact add_le_add (le_csSup hh_bdd ⟨j, hj, rfl⟩) (le_csSup hg_bdd ⟨j, hj, rfl⟩)

/-- **Lemma 2.7 (4)**: Positive homogeneity `𝓜^ϰ_m(λ • h, z) = λ * 𝓜^ϰ_m(h, z)` for `0 ≤ λ`
when all terms are nonnegative. -/
theorem maxProdKantorovichOn_const_mul {Λ : Set ℤ} (hΛ : Λ.Nonempty) {ϰ h : ℝ → ℝ} {m z lam : ℝ}
    (hlam : 0 ≤ lam)
    (hterm_nn : ∀ j ∈ Λ, 0 ≤ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)))
    (hh_bdd : BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))) '' Λ)) :
    maxProdKantorovichOn Λ ϰ (lam • h) m z = lam * maxProdKantorovichOn Λ ϰ h m z := by
  have _ := hterm_nn
  rw [maxProdKantorovichOn, maxProdKantorovichOn, mul_div_assoc']
  congr 1
  have himg : ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, (lam • h) (Real.exp v))) '' Λ) =
      ((fun y : ℝ ↦ lam * y) '' ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))) '' Λ)) := by
    ext y
    simp only [mem_image, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)), ⟨j, hj, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, by ring⟩
  rw [himg]
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · obtain ⟨j₀, hj₀⟩ := hΛ
    have hbdd0 : BddAbove ((fun y : ℝ ↦ (0 : ℝ) * y) ''
        ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
          (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))) '' Λ)) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
    have hne0 : ((fun y : ℝ ↦ (0 : ℝ) * y) ''
        ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
          (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))) '' Λ)).Nonempty :=
      ⟨0, _, ⟨j₀, hj₀, rfl⟩, by simp⟩
    rw [zero_mul]
    exact le_antisymm
      (csSup_le hne0 (by rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp))
      (le_csSup hbdd0 ⟨_, ⟨j₀, hj₀, rfl⟩, by simp⟩)
  · exact (Monotone.map_csSup_of_continuousAt
      (f := fun y : ℝ ↦ lam * y)
      ((continuous_const.mul continuous_id).continuousAt)
      (fun _ _ hle ↦ mul_le_mul_of_nonneg_left hle hlam_pos.le)
      (hΛ.image _)
      hh_bdd).symm

/-- **Lemma 2.7 (3)**: Lipschitz / triangle inequality
`|𝓜^ϰ_m(h, z) - 𝓜^ϰ_m(g, z)| ≤ 𝓜^ϰ_m(|h - g|, z)` for nonnegative functions `h, g`. -/
theorem abs_maxProdKantorovichOn_sub_le {Λ : Set ℤ} (hΛ : Λ.Nonempty) {ϰ h g : ℝ → ℝ} {m z : ℝ}
    (hm : 0 < m)
    (hϰ_nn : ∀ j ∈ Λ, 0 ≤ ϰ (Real.exp (-j) * z ^ m))
    (hden_pos : 0 < sSup ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ))
    (hh_nn : ∀ x > 0, 0 ≤ h x) (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hh_int : ∀ j ∈ Λ, IntervalIntegrable (fun v : ℝ ↦ h (Real.exp v)) volume
      ((j : ℝ) / m) (((j : ℝ) + 1) / m))
    (hg_int : ∀ j ∈ Λ, IntervalIntegrable (fun v : ℝ ↦ g (Real.exp v)) volume
      ((j : ℝ) / m) (((j : ℝ) + 1) / m))
    (hdiff_int : ∀ j ∈ Λ, IntervalIntegrable (fun v : ℝ ↦ |h (Real.exp v) - g (Real.exp v)|) volume
      ((j : ℝ) / m) (((j : ℝ) + 1) / m))
    (hh_bdd : BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))) '' Λ))
    (hg_bdd : BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v))) '' Λ))
    (hdiff_bdd : BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - g (Real.exp v)|)) '' Λ)) :
    |maxProdKantorovichOn Λ ϰ h m z - maxProdKantorovichOn Λ ϰ g m z| ≤
      maxProdKantorovichOn Λ ϰ (fun x ↦ |h x - g x|) m z := by
  have _ := hh_nn
  have _ := hg_nn
  have h1 : maxProdKantorovichOn Λ ϰ h m z ≤
      maxProdKantorovichOn Λ ϰ (fun x ↦ |h x - g x|) m z + maxProdKantorovichOn Λ ϰ g m z := by
    have hm1 := maxProdKantorovichOn_mono (g := fun x ↦ |h x - g x| + g x)
      hΛ hm hϰ_nn hden_pos hh_int
      (fun j hj ↦ (hdiff_int j hj).add (hg_int j hj))
      (by
        obtain ⟨M₁, hM₁⟩ := hdiff_bdd
        obtain ⟨M₂, hM₂⟩ := hg_bdd
        refine ⟨M₁ + M₂, ?_⟩
        rintro _ ⟨j, hj, rfl⟩
        dsimp only
        rw [intervalIntegral.integral_add (hdiff_int j hj) (hg_int j hj)]
        have heq : ϰ (Real.exp (-j) * z ^ m) *
            (m * ((∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - g (Real.exp v)|) +
              ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v))) =
            ϰ (Real.exp (-j) * z ^ m) *
              (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - g (Real.exp v)|) +
            ϰ (Real.exp (-j) * z ^ m) *
              (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v)) := by ring
        rw [heq]
        exact add_le_add (hM₁ ⟨j, hj, rfl⟩) (hM₂ ⟨j, hj, rfl⟩))
      (fun x _ ↦ by linarith [le_abs_self (h x - g x)])
    exact hm1.trans (maxProdKantorovichOn_add_le hΛ hm hϰ_nn hden_pos hdiff_int hg_int
      hdiff_bdd hg_bdd)
  have h2 : maxProdKantorovichOn Λ ϰ g m z ≤
      maxProdKantorovichOn Λ ϰ (fun x ↦ |h x - g x|) m z + maxProdKantorovichOn Λ ϰ h m z := by
    have hm2 := maxProdKantorovichOn_mono (g := fun x ↦ |h x - g x| + h x)
      hΛ hm hϰ_nn hden_pos hg_int
      (fun j hj ↦ (hdiff_int j hj).add (hh_int j hj))
      (by
        obtain ⟨M₁, hM₁⟩ := hdiff_bdd
        obtain ⟨M₂, hM₂⟩ := hh_bdd
        refine ⟨M₁ + M₂, ?_⟩
        rintro _ ⟨j, hj, rfl⟩
        dsimp only
        rw [intervalIntegral.integral_add (hdiff_int j hj) (hh_int j hj)]
        have heq : ϰ (Real.exp (-j) * z ^ m) *
            (m * ((∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - g (Real.exp v)|) +
              ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))) =
            ϰ (Real.exp (-j) * z ^ m) *
              (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - g (Real.exp v)|) +
            ϰ (Real.exp (-j) * z ^ m) *
              (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)) := by ring
        rw [heq]
        exact add_le_add (hM₁ ⟨j, hj, rfl⟩) (hM₂ ⟨j, hj, rfl⟩))
      (fun x _ ↦ by linarith [neg_abs_le (h x - g x)])
    exact hm2.trans (maxProdKantorovichOn_add_le hΛ hm hϰ_nn hden_pos hdiff_int hh_int
      hdiff_bdd hh_bdd)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Reproduction of positive constants `𝓜^ϰ_m(c, z) = c` for `c ≥ 0`, `m > 0`, and positive
kernel denominator. -/
theorem maxProdKantorovichOn_const {Λ : Set ℤ} (hΛ : Λ.Nonempty) {ϰ : ℝ → ℝ} {m z c : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c)
    (hden_nn : 0 ≤ sSup ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ))
    (hden_ne : sSup ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ) ≠ 0)
    (hden_bdd : BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ)) :
    maxProdKantorovichOn Λ ϰ (fun _ ↦ c) m z = c := by
  have _ := hden_nn
  have hint : ∀ j : ℤ, m * (∫ _ in (j : ℝ) / m..((j : ℝ) + 1) / m, c) = c := fun j ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m by ring]
    field_simp [hm.ne']
  rw [maxProdKantorovichOn]
  simp_rw [hint]
  have himg : ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) * c) '' Λ) =
      ((fun y : ℝ ↦ y * c) '' ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ)) := by
    ext y; simp only [mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨ϰ (Real.exp (-j) * z ^ m), ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
  rw [himg]
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hzero : sSup ((fun y : ℝ ↦ y * (0 : ℝ)) ''
        ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ)) = 0 := by
      obtain ⟨j₀, hj₀⟩ := hΛ
      have hbdd0 : BddAbove ((fun y : ℝ ↦ y * (0 : ℝ)) ''
          ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ)) :=
        ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
      have hne0 : ((fun y : ℝ ↦ y * (0 : ℝ)) ''
          ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' Λ)).Nonempty :=
        ⟨0, _, ⟨j₀, hj₀, rfl⟩, by simp⟩
      refine le_antisymm
        (csSup_le hne0 (by rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp))
        (le_csSup hbdd0 ⟨_, ⟨j₀, hj₀, rfl⟩, by simp⟩)
    rw [hzero, zero_div]
  · have hmap := (Monotone.map_csSup_of_continuousAt
      (f := fun y : ℝ ↦ y * c)
      ((continuous_id.mul continuous_const).continuousAt)
      (fun _ _ hle ↦ mul_le_mul_of_nonneg_right hle hc_pos.le)
      (hΛ.image _)
      hden_bdd).symm
    rw [hmap, mul_div_cancel_left₀ _ hden_ne]

/-- Reproduction of the constant function `1` by the global operator `maxProdKantorovich`. -/
theorem maxProdKantorovich_const_one {ϰ : ℝ → ℝ}
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (hζ : 0 < kernelIccInf ϰ) (h0 : HasFiniteDiscreteMoment ϰ 0)
    {m z : ℝ} (hm : 0 < m) (hz : 0 < z) :
    maxProdKantorovich ϰ (fun _ ↦ 1) m z = 1 := by
  obtain ⟨C, hC⟩ := h0
  have hden_ge : kernelIccInf ϰ ≤ sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) :=
    kernelIccInf_le_sSup_univ hbdd_below ⟨C, hC⟩ hz hm
  have hden_pos : 0 < sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) :=
    hζ.trans_le hden_ge
  have hden_bdd : BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' univ) := by
    rw [image_univ]
    refine ⟨C, forall_mem_range.mpr fun j ↦ (le_abs_self _).trans ?_⟩
    have hzm := hC (z ^ m) (Real.rpow_pos_of_pos hz m) j
    simpa only [Real.rpow_zero, mul_one] using hzm
  exact maxProdKantorovichOn_const univ_nonempty hm zero_le_one
    (by simpa only [image_univ] using hden_pos.le)
    (by simpa only [image_univ] using hden_pos.ne') hden_bdd

end Papers.arxiv_2504_19668
