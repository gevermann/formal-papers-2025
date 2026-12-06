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

public import Papers.arxiv_2504_19668.Operator
public import Papers.arxiv_2504_19668.WeightedSpaces

import Papers.arxiv_2504_19668.MellinTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence and Quantitative Estimates for Max-Product Kantorovich Sampling Series

This module formalizes Theorems 3.1, 3.2, and 3.3 of Satyaranjan Pradhan and Madan Mohan
Soren, *"Weighted approximation By Max-product Kantrovich type Exponential Sampling Series"*
(`arXiv:2504.19668v1`; Theorem 3.4 is formalized in `Papers.arxiv_2504_19668.Voronovskaja`):

1. **Theorem 3.1**: Well-definedness of `maxProdKantorovich ϰ · m` as a bounded operator
   `𝓑^w(ℝ₊) → 𝓑^w(ℝ₊)` and its explicit weighted norm bound in terms of `ζ_ϰ` and
   `m_0(ϰ), m_1(ϰ), m_2(ϰ)` (`isWeightedBounded_maxProdKantorovich`,
   `weightedNorm_maxProdKantorovich_le`).
2. **Theorem 3.2**: Pointwise convergence `lim_{m → ∞} 𝓜^ϰ_m(h, z) = h(z)` at every
   log-continuity point `z ∈ ℝ₊` for bounded measurable `h : ℝ₊ → ℝ₊`
   (`tendsto_maxProdKantorovich_at_logContinuousAt`), and uniform weighted convergence
   `lim_{m → ∞} ‖𝓜^ϰ_m(h, ·) - h‖_w = 0` for `h ∈ 𝓥^w_+(ℝ₊)`
   (`tendsto_weightedNorm_maxProdKantorovich`).
3. **Theorem 3.3**: Quantitative rate of convergence in `𝓥^w_+(ℝ₊)` via the weighted
   logarithmic modulus of continuity `ϒ(h, 1 / m)`:
   `‖𝓜^ϰ_m(h, ·) - h‖_w ≤ (256 * ϒ(h, 1 / m) / ζ_ϰ) * (m_0(ϰ) + 4 * m_5(ϰ))`
   (`weightedNorm_maxProdKantorovich_sub_le_modulus`).

## Main declarations

- `isWeightedBounded_maxProdKantorovich`, `weightedNorm_maxProdKantorovich_le`: Theorem 3.1.
- `tendsto_maxProdKantorovich_at_logContinuousAt`, `tendsto_weightedNorm_maxProdKantorovich`:
  Theorem 3.2.
- `weightedNorm_maxProdKantorovich_sub_le_modulus`: Theorem 3.3.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19668v1`, Section 3):
- Theorem 3.1 (`main.tex` lines 261--314): `isWeightedBounded_maxProdKantorovich`,
  `weightedNorm_maxProdKantorovich_le`.
- Theorem 3.2 (`main.tex` lines 317--421): `tendsto_maxProdKantorovich_at_logContinuousAt`,
  `tendsto_weightedNorm_maxProdKantorovich`.
- Theorem 3.3 (`main.tex` lines 424--468): `weightedNorm_maxProdKantorovich_sub_le_modulus`.

Note: In Theorem 3.1 (`main.tex` line 264), the displayed norm bound prints `1 / ζ_z^2` whereas
the proof (`main.tex` lines 270--312) derives `1 / ζ_z`. `weightedNorm_maxProdKantorovich_le`
proves the true `1 / kernelIccInf ϰ` bound.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2504_19668

/-! ### Integrability and core supremum quotient helpers -/

private lemma intervalIntegrable_comp_exp_of_isWeightedBounded {h : ℝ → ℝ}
    (hh_wb : IsWeightedBounded h) (hh_meas : Measurable h) (a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ h (Real.exp v)) volume a b := by
  refine ((by fun_prop : Continuous fun v : ℝ ↦ weightedNorm h * (1 + v ^ 2)).intervalIntegrable
    a b).mono_fun' (hh_meas.comp Real.measurable_exp).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs]
  have hb := abs_le_weightedNorm_mul hh_wb (Real.exp_pos v)
  rwa [Real.log_exp] at hb

private lemma intervalIntegrable_comp_exp_of_continuousOn {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ioi 0)) (a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ h (Real.exp v)) volume a b :=
  (hh_cont.comp_continuous Real.continuous_exp Real.exp_pos).intervalIntegrable a b

private lemma kernel_mul_integral_le_of_intervalIntegrable {ϰ g : ℝ → ℝ}
    (h0 : HasFiniteDiscreteMoment ϰ 0)
    (h2 : HasFiniteDiscreteMoment ϰ 2)
    (hg_wb : IsWeightedBounded g)
    (hint : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ ↦ g (Real.exp v)) volume a b)
    {m z : ℝ} (hm : 0 < m) (hz : 0 < z) (j : ℤ) :
    |ϰ (Real.exp (-j) * z ^ m)| *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |g (Real.exp v)|) ≤
      weightedNorm g * (1 + Real.log z ^ 2) *
        ((1 + 1 / m + 1 / (3 * m ^ 2)) * discreteAbsMoment ϰ 0 +
          (1 / m + 1 / m ^ 2) * discreteAbsMoment ϰ 1 +
          (1 / m ^ 2) * discreteAbsMoment ϰ 2) := by
  have h1 := hasFiniteDiscreteMoment_of_le h0 h2 zero_le_one (by norm_num)
  have hzm : 0 < z ^ m := Real.rpow_pos_of_pos hz m
  have hlog_zm : Real.log (z ^ m) = m * Real.log z := Real.log_rpow hz m
  have hab : (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := div_le_div_of_nonneg_right (by linarith) hm.le
  have hint1 : (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |g (Real.exp v)|) ≤
      ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, weightedNorm g * (1 + v ^ 2) := by
    refine intervalIntegral.integral_mono_on hab (hint _ _).norm
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun v _ ↦ ?_
    have hb := abs_le_weightedNorm_mul hg_wb (Real.exp_pos v)
    rwa [Real.log_exp] at hb
  have hint2 : m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |g (Real.exp v)|) ≤
      weightedNorm g * (1 + Real.log z ^ 2) *
        (1 + 1 / m + 1 / (3 * m ^ 2) +
          (1 / m + 1 / m ^ 2) * |(j : ℝ) - m * Real.log z| +
          (1 / m ^ 2) * |(j : ℝ) - m * Real.log z| ^ 2) := by
    calc
      m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |g (Real.exp v)|)
          ≤ m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, weightedNorm g * (1 + v ^ 2)) :=
            mul_le_mul_of_nonneg_left hint1 hm.le
      _ = weightedNorm g * (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, (1 + v ^ 2)) := by
            rw [intervalIntegral.integral_const_mul]; ring
      _ ≤ weightedNorm g * ((1 + Real.log z ^ 2) *
            (1 + 1 / m + 1 / (3 * m ^ 2) +
              (1 / m + 1 / m ^ 2) * |(j : ℝ) - m * Real.log z| +
              (1 / m ^ 2) * |(j : ℝ) - m * Real.log z| ^ 2)) :=
            mul_le_mul_of_nonneg_left (kantorovich_one_add_sq_bound hm hz j)
              (weightedNorm_nonneg g)
      _ = _ := by ring
  have hm0 := abs_kernel_mul_rpow_le_discreteAbsMoment h0 hzm j
  simp only [Real.rpow_zero, mul_one] at hm0
  have hm1 := abs_kernel_mul_rpow_le_discreteAbsMoment h1 hzm j
  simp only [Real.rpow_one, hlog_zm] at hm1
  have hm2 := abs_kernel_mul_rpow_le_discreteAbsMoment h2 hzm j
  rw [Real.rpow_two, hlog_zm] at hm2
  have hw_nn := weightedNorm_nonneg g
  calc
    |ϰ (Real.exp (-j) * z ^ m)| *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |g (Real.exp v)|)
        ≤ |ϰ (Real.exp (-j) * z ^ m)| * (weightedNorm g * (1 + Real.log z ^ 2) *
            (1 + 1 / m + 1 / (3 * m ^ 2) +
              (1 / m + 1 / m ^ 2) * |(j : ℝ) - m * Real.log z| +
              (1 / m ^ 2) * |(j : ℝ) - m * Real.log z| ^ 2)) :=
          mul_le_mul_of_nonneg_left hint2 (abs_nonneg _)
    _ = weightedNorm g * (1 + Real.log z ^ 2) *
          ((1 + 1 / m + 1 / (3 * m ^ 2)) * |ϰ (Real.exp (-j) * z ^ m)| +
            (1 / m + 1 / m ^ 2) * (|ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z|) +
            (1 / m ^ 2) * (|ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ 2)) := by
          ring
    _ ≤ weightedNorm g * (1 + Real.log z ^ 2) *
          ((1 + 1 / m + 1 / (3 * m ^ 2)) * discreteAbsMoment ϰ 0 +
            (1 / m + 1 / m ^ 2) * discreteAbsMoment ϰ 1 +
            (1 / m ^ 2) * discreteAbsMoment ϰ 2) := by gcongr

private lemma bddAbove_maxProdKantorovich_num_of_intervalIntegrable {ϰ g : ℝ → ℝ}
    (h0 : HasFiniteDiscreteMoment ϰ 0)
    (h2 : HasFiniteDiscreteMoment ϰ 2)
    (hg_wb : IsWeightedBounded g)
    (hint : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ ↦ g (Real.exp v)) volume a b)
    {m z : ℝ} (hm : 0 < m) (hz : 0 < z) :
    BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v))) '' univ) := by
  rw [image_univ]
  have hab : ∀ j : ℤ, (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := fun j ↦
    div_le_div_of_nonneg_right (by linarith) hm.le
  let C : ℝ := weightedNorm g * (1 + Real.log z ^ 2) *
    ((1 + 1 / m + 1 / (3 * m ^ 2)) * discreteAbsMoment ϰ 0 +
      (1 / m + 1 / m ^ 2) * discreteAbsMoment ϰ 1 +
      (1 / m ^ 2) * discreteAbsMoment ϰ 2)
  refine ⟨C, forall_mem_range.mpr fun j ↦ ?_⟩
  calc
    ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v))
        ≤ |ϰ (Real.exp (-j) * z ^ m) *
            (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v))| := le_abs_self _
    _ = |ϰ (Real.exp (-j) * z ^ m)| *
          (m * |∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v)|) := by
          rw [abs_mul, abs_mul, abs_of_pos hm]
    _ ≤ |ϰ (Real.exp (-j) * z ^ m)| *
          (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |g (Real.exp v)|) := by
          gcongr; exact intervalIntegral.abs_integral_le_integral_abs (hab j)
    _ ≤ C := kernel_mul_integral_le_of_intervalIntegrable h0 h2 hg_wb hint hm hz j

private lemma abs_maxProdKantorovich_le_of_bound {ϰ g : ℝ → ℝ}
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (hζ : 0 < kernelIccInf ϰ) (h0 : HasFiniteDiscreteMoment ϰ 0)
    {m z B : ℝ} (hm : 0 < m) (hz : 0 < z) (hB : 0 ≤ B)
    (hbound : ∀ j : ℤ, |ϰ (Real.exp (-j) * z ^ m)| *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |g (Real.exp v)|) ≤ B) :
    |maxProdKantorovich ϰ g m z| ≤ B / kernelIccInf ϰ := by
  let num : ℤ → ℝ := fun j ↦ ϰ (Real.exp (-j) * z ^ m) *
    (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v))
  let den : ℤ → ℝ := fun j ↦ ϰ (Real.exp (-j) * z ^ m)
  have hab : ∀ j : ℤ, (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := fun j ↦
    div_le_div_of_nonneg_right (by linarith) hm.le
  have hnum_abs : ∀ j : ℤ, |num j| ≤ B := fun j ↦ by
    dsimp only [num]
    rw [abs_mul, abs_mul, abs_of_pos hm]
    calc
      |ϰ (Real.exp (-j) * z ^ m)| *
          (m * |∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, g (Real.exp v)|)
          ≤ |ϰ (Real.exp (-j) * z ^ m)| *
            (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |g (Real.exp v)|) := by
          gcongr
          exact intervalIntegral.abs_integral_le_integral_abs (hab j)
      _ ≤ B := hbound j
  have hnum_bdd : BddAbove (range num) :=
    ⟨B, forall_mem_range.mpr fun j ↦ (le_abs_self _).trans (hnum_abs j)⟩
  have hsup_le : sSup (range num) ≤ B :=
    csSup_le (range_nonempty num) (forall_mem_range.mpr fun j ↦ (le_abs_self _).trans (hnum_abs j))
  have hneg_le : -B ≤ sSup (range num) := by
    have h0_le : -B ≤ num 0 := by
      have := neg_abs_le (num 0); linarith [hnum_abs 0]
    exact h0_le.trans (le_csSup hnum_bdd ⟨0, rfl⟩)
  have hsSup_abs : |sSup (range num)| ≤ B := abs_le.mpr ⟨hneg_le, hsup_le⟩
  have hden_ge : kernelIccInf ϰ ≤ sSup (range den) :=
    kernelIccInf_le_sSup_univ hbdd_below h0 hz hm
  have hden_pos : 0 < sSup (range den) := hζ.trans_le hden_ge
  rw [maxProdKantorovich_eq]
  change |sSup (range num) / sSup (range den)| ≤ B / kernelIccInf ϰ
  rw [abs_div, abs_of_pos hden_pos]
  exact div_le_div₀ hB hsSup_abs hζ hden_ge

private lemma abs_maxProdKantorovich_sub_le_maxProdKantorovich_abs_sub {ϰ h : ℝ → ℝ}
    (hϰ_nn : ∀ u > 0, 0 ≤ ϰ u)
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (hζ : 0 < kernelIccInf ϰ) (h0 : HasFiniteDiscreteMoment ϰ 0)
    (h2 : HasFiniteDiscreteMoment ϰ 2)
    (hh_nn : ∀ x > 0, 0 ≤ h x) (hh_wb : IsWeightedBounded h)
    (hint_h : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ ↦ h (Real.exp v)) volume a b)
    {m z : ℝ} (hm : 0 < m) (hz : 0 < z) :
    |maxProdKantorovich ϰ h m z - h z| ≤
      maxProdKantorovich ϰ (fun x : ℝ ↦ |h x - h z|) m z := by
  have hden_ge : kernelIccInf ϰ ≤ sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) :=
    kernelIccInf_le_sSup_univ hbdd_below h0 hz hm
  have hden_pos : 0 < sSup ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' univ) := by
    rw [image_univ]; exact hζ.trans_le hden_ge
  obtain ⟨C₀, hC₀⟩ := ‹HasFiniteDiscreteMoment ϰ 0›
  have hden_bdd : BddAbove ((fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m)) '' univ) := by
    rw [image_univ]
    refine ⟨C₀, forall_mem_range.mpr fun j ↦ (le_abs_self _).trans ?_⟩
    have hzm := hC₀ (z ^ m) (Real.rpow_pos_of_pos hz m) j
    simpa only [Real.rpow_zero, mul_one] using hzm
  have hconst_eq : maxProdKantorovich ϰ (fun _ : ℝ ↦ h z) m z = h z := by
    rw [maxProdKantorovich_def]
    exact maxProdKantorovichOn_const univ_nonempty hm (hh_nn z hz) hden_pos.le hden_pos.ne' hden_bdd
  have hϰ_pos_j : ∀ j ∈ (univ : Set ℤ), 0 ≤ ϰ (Real.exp (-j) * z ^ m) := fun j _ ↦
    hϰ_nn _ (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hz m))
  have hconst_wb : IsWeightedBounded (fun _ : ℝ ↦ h z) :=
    isWeightedBounded_of_isBoundedOnPos ⟨|h z| + 1, by positivity, fun _ _ ↦ by linarith⟩
  have hdiff_wb : IsWeightedBounded (fun x : ℝ ↦ |h x - h z|) := by
    obtain ⟨K₁, hK₁, hb₁⟩ := hh_wb
    obtain ⟨K₂, hK₂, hb₂⟩ := hconst_wb
    refine ⟨K₁ + K₂, add_pos hK₁ hK₂, fun x hx ↦ ?_⟩
    have h1 := hb₁ x hx
    have h2' := hb₂ x hx
    dsimp only at h2' ⊢
    rw [abs_of_nonneg (abs_nonneg _)]
    have htri : |h x - h z| ≤ |h x| + |h z| := abs_sub _ _
    have hpos := (logWeight_pos x).le
    nlinarith
  have hint_diff : ∀ a b : ℝ,
      IntervalIntegrable (fun v : ℝ ↦ |h (Real.exp v) - h z|) volume a b := fun a b ↦
    ((hint_h a b).sub intervalIntegrable_const).norm
  have hconst_on : maxProdKantorovichOn univ ϰ (fun _ : ℝ ↦ h z) m z = h z := by
    simpa [maxProdKantorovich_def] using hconst_eq
  rw [maxProdKantorovich_def, maxProdKantorovich_def]
  calc
    |maxProdKantorovichOn univ ϰ h m z - h z|
        = |maxProdKantorovichOn univ ϰ h m z -
            maxProdKantorovichOn univ ϰ (fun _ : ℝ ↦ h z) m z| := by
          rw [hconst_on]
    _ ≤ maxProdKantorovichOn univ ϰ (fun x : ℝ ↦ |h x - h z|) m z :=
          abs_maxProdKantorovichOn_sub_le univ_nonempty hm hϰ_pos_j hden_pos
            hh_nn (fun _ _ ↦ hh_nn z hz)
            (fun j _ ↦ hint_h _ _) (fun _ _ ↦ intervalIntegrable_const)
            (fun j _ ↦ hint_diff _ _)
            (bddAbove_maxProdKantorovich_num_of_intervalIntegrable h0 h2 hh_wb hint_h hm hz)
            (bddAbove_maxProdKantorovich_num_of_intervalIntegrable h0 h2 hconst_wb
              (fun _ _ ↦ intervalIntegrable_const) hm hz)
            (bddAbove_maxProdKantorovich_num_of_intervalIntegrable h0 h2 hdiff_wb hint_diff hm hz)

/-! ### Theorem 3.1: Boundedness and operator norm on `𝓑^w(ℝ₊)` -/

private lemma theorem31_pointwise_bound {ϰ h : ℝ → ℝ}
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (hζ : 0 < kernelIccInf ϰ)
    (h0 : HasFiniteDiscreteMoment ϰ 0)
    (h2 : HasFiniteDiscreteMoment ϰ 2)
    (hh_wb : IsWeightedBounded h) (hh_meas : Measurable h)
    {m z : ℝ} (hm : 0 < m) (hz : 0 < z) :
    logWeight z * |maxProdKantorovich ϰ h m z| ≤
      (weightedNorm h / kernelIccInf ϰ) *
        ((1 + 1 / m + 1 / (3 * m ^ 2)) * discreteAbsMoment ϰ 0 +
          (1 / m + 1 / m ^ 2) * discreteAbsMoment ϰ 1 +
          (1 / m ^ 2) * discreteAbsMoment ϰ 2) := by
  let C_op : ℝ := (1 + 1 / m + 1 / (3 * m ^ 2)) * discreteAbsMoment ϰ 0 +
    (1 / m + 1 / m ^ 2) * discreteAbsMoment ϰ 1 +
    (1 / m ^ 2) * discreteAbsMoment ϰ 2
  have hC_op_nn : 0 ≤ C_op := by
    dsimp only [C_op]
    positivity [discreteAbsMoment_nonneg ϰ 0, discreteAbsMoment_nonneg ϰ 1,
      discreteAbsMoment_nonneg ϰ 2]
  let B : ℝ := weightedNorm h * (1 + Real.log z ^ 2) * C_op
  have hB_nn : 0 ≤ B := by positivity [weightedNorm_nonneg h]
  have hint_h := intervalIntegrable_comp_exp_of_isWeightedBounded hh_wb hh_meas
  have habs_bound : |maxProdKantorovich ϰ h m z| ≤ B / kernelIccInf ϰ :=
    abs_maxProdKantorovich_le_of_bound hbdd_below hζ h0 hm hz hB_nn
      (fun j ↦ kernel_mul_integral_le_of_intervalIntegrable h0 h2 hh_wb hint_h hm hz j)
  have hden_pos : 0 < 1 + Real.log z ^ 2 := by positivity
  calc
    logWeight z * |maxProdKantorovich ϰ h m z|
        ≤ (1 / (1 + Real.log z ^ 2)) * (B / kernelIccInf ϰ) :=
          mul_le_mul_of_nonneg_left habs_bound (logWeight_pos z).le
    _ = (weightedNorm h / kernelIccInf ϰ) * C_op := by
          dsimp only [B]; field_simp [hden_pos.ne', hζ.ne']

/-- **Theorem 3.1 (Well-definedness on `𝓑^w(ℝ₊)`)**: Under `(ϰ₁)` and `(ϰ₂)` for `κ = 2`
(together with boundedness of `ϰ`), for any `m > 0` and measurable `h ∈ 𝓑^w(ℝ₊)`,
`maxProdKantorovich ϰ h m` belongs to `𝓑^w(ℝ₊)`. -/
theorem isWeightedBounded_maxProdKantorovich {ϰ h : ℝ → ℝ}
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (hζ : 0 < kernelIccInf ϰ)
    (h0 : HasFiniteDiscreteMoment ϰ 0)
    (h2 : HasFiniteDiscreteMoment ϰ 2)
    (hh_wb : IsWeightedBounded h) (hh_meas : Measurable h)
    {m : ℝ} (hm : 0 < m) :
    IsWeightedBounded (maxProdKantorovich ϰ h m) := by
  let K : ℝ := (weightedNorm h / kernelIccInf ϰ) *
    ((1 + 1 / m + 1 / (3 * m ^ 2)) * discreteAbsMoment ϰ 0 +
      (1 / m + 1 / m ^ 2) * discreteAbsMoment ϰ 1 +
      (1 / m ^ 2) * discreteAbsMoment ϰ 2) + 1
  have hK : 0 < K := by
    dsimp only [K]
    positivity [weightedNorm_nonneg h, discreteAbsMoment_nonneg ϰ 0,
      discreteAbsMoment_nonneg ϰ 1, discreteAbsMoment_nonneg ϰ 2]
  refine ⟨K, hK, fun z hz ↦ ?_⟩
  linarith [theorem31_pointwise_bound hbdd_below hζ h0 h2 hh_wb hh_meas hm hz]

/-- **Theorem 3.1 (Weighted norm bound)**: Under `(ϰ₁)` and `(ϰ₂)` for `κ = 2`, for every
`m > 0` and measurable `h ∈ 𝓑^w(ℝ₊)`,
`‖𝓜^ϰ_m h‖_w ≤ (‖h‖_w / ζ_ϰ) * ((1 + 1/m + 1/(3*m^2)) * m_0(ϰ) + (1/m + 1/m^2) * m_1(ϰ) +
  (1/m^2) * m_2(ϰ))`. -/
theorem weightedNorm_maxProdKantorovich_le {ϰ h : ℝ → ℝ}
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (hζ : 0 < kernelIccInf ϰ)
    (h0 : HasFiniteDiscreteMoment ϰ 0)
    (h2 : HasFiniteDiscreteMoment ϰ 2)
    (hh_wb : IsWeightedBounded h) (hh_meas : Measurable h)
    {m : ℝ} (hm : 0 < m) :
    weightedNorm (maxProdKantorovich ϰ h m) ≤
      (weightedNorm h / kernelIccInf ϰ) *
        ((1 + 1 / m + 1 / (3 * m ^ 2)) * discreteAbsMoment ϰ 0 +
          (1 / m + 1 / m ^ 2) * discreteAbsMoment ϰ 1 +
          (1 / m ^ 2) * discreteAbsMoment ϰ 2) :=
  weightedNorm_le fun _ hz ↦
    theorem31_pointwise_bound hbdd_below hζ h0 h2 hh_wb hh_meas hm hz

/-! ### Theorem 3.2: Pointwise and uniform weighted convergence -/

private lemma theorem32_error_bound {ϰ h : ℝ → ℝ}
    (hϰ_nn : ∀ u > 0, 0 ≤ ϰ u)
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (hζ : 0 < kernelIccInf ϰ)
    (h0 : HasFiniteDiscreteMoment ϰ 0)
    (h2 : HasFiniteDiscreteMoment ϰ 2)
    (hh_nn : ∀ x > 0, 0 ≤ h x) (hh_wb : IsWeightedBounded h)
    (hint_h : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ ↦ h (Real.exp v)) volume a b)
    {m z ρ ε : ℝ} (hm : 0 < m) (hz : 0 < z) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hm_large : 2 / ρ ≤ m)
    (hcont_z : ∀ v : ℝ, |v - Real.log z| ≤ ρ →
      |logWeight (Real.exp v) * h (Real.exp v) - logWeight z * h z| ≤ ε) :
    |maxProdKantorovich ϰ h m z - h z| ≤
      (weightedNorm h / kernelIccInf ϰ) *
        (discreteAbsMoment ϰ 2 / m ^ 2 +
          (discreteAbsMoment ϰ 1 / m) * (1 / m + 2 * |Real.log z|) +
          (discreteAbsMoment ϰ 0 / m) * (1 / (3 * m) + |Real.log z|)) +
      (1 / (kernelIccInf ϰ * logWeight z)) *
        max (ε * discreteAbsMoment ϰ 0)
          (2 * weightedNorm h * (discreteAbsMoment ϰ 2 / (m * (ρ / 2)) ^ 2)) := by
  have h1 := hasFiniteDiscreteMoment_of_le h0 h2 zero_le_one (by norm_num)
  have hzm : 0 < z ^ m := Real.rpow_pos_of_pos hz m
  have hlog_zm : Real.log (z ^ m) = m * Real.log z := Real.log_rpow hz m
  let wh : ℝ → ℝ := fun x : ℝ ↦ logWeight x * h x
  have hint_wh : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ ↦ wh (Real.exp v)) volume a b :=
    fun a b ↦ (hint_h a b).continuousOn_mul
      (continuousOn_logWeight.comp_continuous Real.continuous_exp Real.exp_pos).continuousOn
  let I1_coeff : ℝ := weightedNorm h *
    (discreteAbsMoment ϰ 2 / m ^ 2 +
      (discreteAbsMoment ϰ 1 / m) * (1 / m + 2 * |Real.log z|) +
      (discreteAbsMoment ϰ 0 / m) * (1 / (3 * m) + |Real.log z|))
  let I2_coeff : ℝ := (1 / logWeight z) *
    max (ε * discreteAbsMoment ϰ 0)
      (2 * weightedNorm h * (discreteAbsMoment ϰ 2 / (m * (ρ / 2)) ^ 2))
  have hI1_nn : 0 ≤ I1_coeff := by
    dsimp only [I1_coeff]
    positivity [weightedNorm_nonneg h, discreteAbsMoment_nonneg ϰ 0,
      discreteAbsMoment_nonneg ϰ 1, discreteAbsMoment_nonneg ϰ 2]
  have hI2_nn : 0 ≤ I2_coeff := by
    dsimp only [I2_coeff]
    positivity [logWeight_pos z, weightedNorm_nonneg h, discreteAbsMoment_nonneg ϰ 0,
      discreteAbsMoment_nonneg ϰ 2]
  have hpoint_split : ∀ v : ℝ, |h (Real.exp v) - h z| ≤
      weightedNorm h * |v ^ 2 - Real.log z ^ 2| +
        (1 / logWeight z) * |wh (Real.exp v) - wh z| := fun v ↦ by
    have hid : h (Real.exp v) - h z =
        wh (Real.exp v) * (v ^ 2 - Real.log z ^ 2) +
          (1 / logWeight z) * (wh (Real.exp v) - wh z) := by
      have hwv : (1 + v ^ 2) * wh (Real.exp v) = h (Real.exp v) := by
        dsimp only [wh]; rw [logWeight_exp, one_div, mul_inv_cancel_left₀ (by positivity)]
      have hwz : (1 / logWeight z) * wh z = h z := by
        dsimp only [wh]; rw [← mul_assoc, one_div_mul_cancel (logWeight_pos z).ne', one_mul]
      have hwz2 : 1 / logWeight z = 1 + Real.log z ^ 2 := by
        rw [logWeight_apply, one_div_one_div]
      calc
        h (Real.exp v) - h z
            = (1 + v ^ 2) * wh (Real.exp v) - (1 / logWeight z) * wh z := by rw [hwv, hwz]
        _ = (1 + v ^ 2) * wh (Real.exp v) - (1 + Real.log z ^ 2) * wh z := by rw [hwz2]
        _ = wh (Real.exp v) * (v ^ 2 - Real.log z ^ 2) +
              (1 + Real.log z ^ 2) * (wh (Real.exp v) - wh z) := by ring
        _ = wh (Real.exp v) * (v ^ 2 - Real.log z ^ 2) +
              (1 / logWeight z) * (wh (Real.exp v) - wh z) := by rw [← hwz2]
    have hw_bound : |wh (Real.exp v)| ≤ weightedNorm h := by
      dsimp only [wh]; rw [abs_mul, abs_of_pos (logWeight_pos _)]
      exact logWeight_mul_abs_le_weightedNorm hh_wb (Real.exp_pos v)
    calc
      |h (Real.exp v) - h z|
          ≤ |wh (Real.exp v) * (v ^ 2 - Real.log z ^ 2)| +
              |(1 / logWeight z) * (wh (Real.exp v) - wh z)| := by
            rw [hid]; exact abs_add_le _ _
      _ = |wh (Real.exp v)| * |v ^ 2 - Real.log z ^ 2| +
            (1 / logWeight z) * |wh (Real.exp v) - wh z| := by
            rw [abs_mul (wh (Real.exp v)), abs_mul (1 / logWeight z),
              abs_of_pos (one_div_pos.mpr (logWeight_pos z))]
      _ ≤ weightedNorm h * |v ^ 2 - Real.log z ^ 2| +
            (1 / logWeight z) * |wh (Real.exp v) - wh z| := by gcongr
  have hw_nn := weightedNorm_nonneg h
  have hwz_nn : 0 ≤ 1 / logWeight z := by positivity [logWeight_pos z]
  have hB_j : ∀ j : ℤ, |ϰ (Real.exp (-j) * z ^ m)| *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - h z|) ≤
      I1_coeff + I2_coeff := fun j ↦ by
    have hab : (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := div_le_div_of_nonneg_right (by linarith) hm.le
    have hint_diff : IntervalIntegrable (fun v : ℝ ↦ |h (Real.exp v) - h z|) volume
        ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
      ((hint_h _ _).sub intervalIntegrable_const).norm
    have hint_t1 : IntervalIntegrable (fun v : ℝ ↦ weightedNorm h * |v ^ 2 - Real.log z ^ 2|)
        volume ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_t2 : IntervalIntegrable (fun v : ℝ ↦ (1 / logWeight z) * |wh (Real.exp v) - wh z|)
        volume ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
      (((hint_wh _ _).sub intervalIntegrable_const).norm).const_mul _
    have hsplit_int : m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - h z|) ≤
        weightedNorm h *
            (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v ^ 2 - Real.log z ^ 2|) +
          (1 / logWeight z) *
            (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |wh (Real.exp v) - wh z|) := by
      have hm1 := intervalIntegral.integral_mono_on hab hint_diff (hint_t1.add hint_t2)
        fun v _ ↦ hpoint_split v
      rw [intervalIntegral.integral_add hint_t1 hint_t2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hm1
      exact (mul_le_mul_of_nonneg_left hm1 hm.le).trans_eq (by ring)
    have hpart1 : |ϰ (Real.exp (-j) * z ^ m)| *
        (weightedNorm h *
          (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v ^ 2 - Real.log z ^ 2|)) ≤
        I1_coeff := by
      have hkb := kantorovich_abs_sq_sub_log_sq_bound hm hz j
      have hm0 := abs_kernel_mul_rpow_le_discreteAbsMoment h0 hzm j
      simp only [Real.rpow_zero, mul_one] at hm0
      have hm1 := abs_kernel_mul_rpow_le_discreteAbsMoment h1 hzm j
      simp only [Real.rpow_one, hlog_zm] at hm1
      have hm2 := abs_kernel_mul_rpow_le_discreteAbsMoment h2 hzm j
      rw [Real.rpow_two, hlog_zm] at hm2
      calc
        |ϰ (Real.exp (-j) * z ^ m)| *
            (weightedNorm h *
              (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v ^ 2 - Real.log z ^ 2|))
            ≤ |ϰ (Real.exp (-j) * z ^ m)| * (weightedNorm h *
                (|(j : ℝ) - m * Real.log z| ^ 2 / m ^ 2 +
                  (|(j : ℝ) - m * Real.log z| / m) * (1 / m + 2 * |Real.log z|) +
                  (1 / m) * (1 / (3 * m) + |Real.log z|))) := by gcongr
        _ = weightedNorm h *
              ((|ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ 2) / m ^ 2 +
                ((|ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z|) / m) *
                  (1 / m + 2 * |Real.log z|) +
                (|ϰ (Real.exp (-j) * z ^ m)| / m) * (1 / (3 * m) + |Real.log z|)) := by ring
        _ ≤ I1_coeff := by
              dsimp only [I1_coeff]
              gcongr
    have hpart2 : |ϰ (Real.exp (-j) * z ^ m)| *
        ((1 / logWeight z) *
          (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |wh (Real.exp v) - wh z|)) ≤
        I2_coeff := by
      have hm_inv : 1 / m ≤ ρ / 2 := by
        rw [div_le_div_iff₀ hm zero_lt_two]
        have h1 : 2 ≤ m * ρ := (div_le_iff₀ hρ).mp hm_large
        linarith
      rcases le_or_gt |(j : ℝ) - m * Real.log z| (m * (ρ / 2)) with hnear | hfar
      · have hint_near : (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |wh (Real.exp v) - wh z|) ≤
            ∫ _ in (j : ℝ) / m..((j : ℝ) + 1) / m, ε := by
          refine intervalIntegral.integral_mono_on hab
            (((hint_wh _ _).sub intervalIntegrable_const).norm) intervalIntegrable_const
            fun v hv ↦ hcont_z v ?_
          have hv1 : |v - (j : ℝ) / m| ≤ 1 / m := by
            rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
            have : v - (j : ℝ) / m ≤ ((j : ℝ) + 1) / m - (j : ℝ) / m := sub_le_sub_right hv.2 _
            linarith [show ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m by ring]
          have hv2 : |(j : ℝ) / m - Real.log z| ≤ ρ / 2 := by
            have heq : (j : ℝ) / m - Real.log z = ((j : ℝ) - m * Real.log z) / m := by
              field_simp [hm.ne']
            rw [heq, abs_div, abs_of_pos hm, div_le_iff₀ hm]
            linarith [mul_comm m (ρ / 2)]
          calc
            |v - Real.log z| = |(v - (j : ℝ) / m) + ((j : ℝ) / m - Real.log z)| := by ring_nf
            _ ≤ |v - (j : ℝ) / m| + |(j : ℝ) / m - Real.log z| := abs_add_le _ _
            _ ≤ 1 / m + ρ / 2 := add_le_add hv1 hv2
            _ ≤ ρ := by linarith
        have hconst_int : m * (∫ _ in (j : ℝ) / m..((j : ℝ) + 1) / m, ε) = ε := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m by ring]
          field_simp [hm.ne']
        have hm0 := abs_kernel_mul_rpow_le_discreteAbsMoment h0 hzm j
        simp only [Real.rpow_zero, mul_one] at hm0
        calc
          |ϰ (Real.exp (-j) * z ^ m)| *
              ((1 / logWeight z) *
                (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |wh (Real.exp v) - wh z|))
              ≤ |ϰ (Real.exp (-j) * z ^ m)| * ((1 / logWeight z) * ε) := by
                gcongr; exact (mul_le_mul_of_nonneg_left hint_near hm.le).trans_eq hconst_int
          _ = (1 / logWeight z) * (ε * |ϰ (Real.exp (-j) * z ^ m)|) := by ring
          _ ≤ (1 / logWeight z) * (ε * discreteAbsMoment ϰ 0) := by gcongr
          _ ≤ I2_coeff := mul_le_mul_of_nonneg_left (le_max_left _ _) hwz_nn
      · have hint_far : (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |wh (Real.exp v) - wh z|) ≤
            ∫ _ in (j : ℝ) / m..((j : ℝ) + 1) / m, 2 * weightedNorm h := by
          refine intervalIntegral.integral_mono_on hab
            (((hint_wh _ _).sub intervalIntegrable_const).norm) intervalIntegrable_const
            fun v _ ↦ ?_
          have h1' : |wh (Real.exp v)| ≤ weightedNorm h := by
            dsimp only [wh]; rw [abs_mul, abs_of_pos (logWeight_pos _)]
            exact logWeight_mul_abs_le_weightedNorm hh_wb (Real.exp_pos v)
          have h2' : |wh z| ≤ weightedNorm h := by
            dsimp only [wh]; rw [abs_mul, abs_of_pos (logWeight_pos z)]
            exact logWeight_mul_abs_le_weightedNorm hh_wb hz
          linarith [abs_sub (wh (Real.exp v)) (wh z)]
        have hconst_int : m * (∫ _ in (j : ℝ) / m..((j : ℝ) + 1) / m, 2 * weightedNorm h) =
            2 * weightedNorm h := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m by ring]
          field_simp [hm.ne']
        have htail := abs_kernel_le_of_lt_abs_sub_log (by norm_num : (0 : ℝ) < 2) h2
          (half_pos hρ) hm hzm (by simpa [hlog_zm] using hfar)
        rw [Real.rpow_two] at htail
        have hm_far_le :
            m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |wh (Real.exp v) - wh z|) ≤
              2 * weightedNorm h :=
          (mul_le_mul_of_nonneg_left hint_far hm.le).trans_eq hconst_int
        calc
          |ϰ (Real.exp (-j) * z ^ m)| *
              ((1 / logWeight z) *
                (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |wh (Real.exp v) - wh z|))
              ≤ |ϰ (Real.exp (-j) * z ^ m)| * ((1 / logWeight z) * (2 * weightedNorm h)) := by
                gcongr
          _ = (1 / logWeight z) * (2 * weightedNorm h * |ϰ (Real.exp (-j) * z ^ m)|) := by ring
          _ ≤ (1 / logWeight z) *
                (2 * weightedNorm h * (discreteAbsMoment ϰ 2 / (m * (ρ / 2)) ^ 2)) := by
                gcongr
          _ ≤ I2_coeff := mul_le_mul_of_nonneg_left (le_max_right _ _) hwz_nn
    calc
      |ϰ (Real.exp (-j) * z ^ m)| *
          (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - h z|)
          ≤ |ϰ (Real.exp (-j) * z ^ m)| *
              (weightedNorm h *
                  (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v ^ 2 - Real.log z ^ 2|) +
                (1 / logWeight z) *
                  (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |wh (Real.exp v) - wh z|)) :=
            mul_le_mul_of_nonneg_left hsplit_int (abs_nonneg _)
      _ = |ϰ (Real.exp (-j) * z ^ m)| *
              (weightedNorm h *
                (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v ^ 2 - Real.log z ^ 2|)) +
            |ϰ (Real.exp (-j) * z ^ m)| *
              ((1 / logWeight z) *
                (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |wh (Real.exp v) - wh z|)) := by
            ring
      _ ≤ I1_coeff + I2_coeff := add_le_add hpart1 hpart2
  have hmain := (abs_maxProdKantorovich_sub_le_maxProdKantorovich_abs_sub hϰ_nn hbdd_below hζ h0 h2
    hh_nn hh_wb hint_h hm hz).trans
    ((le_abs_self _).trans (abs_maxProdKantorovich_le_of_bound hbdd_below hζ h0 hm hz
      (add_nonneg hI1_nn hI2_nn) (by simpa only [abs_abs] using hB_j)))
  refine hmain.trans_eq ?_
  dsimp only [I1_coeff, I2_coeff]
  field_simp [hζ.ne', (logWeight_pos z).ne']

/-- **Theorem 3.2 (Pointwise convergence at log-continuity points)**: Let `ϰ ≥ 0` satisfy
`(ϰ₁)` and `(ϰ₂)` for `κ = 2`. Let `h : ℝ → ℝ` be nonnegative, bounded on `(0, ∞)`, and
measurable. Then `lim_{m → ∞} 𝓜^ϰ_m(h, z) = h(z)` at every `z > 0` where `v ↦ h (Real.exp v)`
is continuous at `Real.log z`. -/
theorem tendsto_maxProdKantorovich_at_logContinuousAt {ϰ h : ℝ → ℝ}
    (hϰ_nn : ∀ u > 0, 0 ≤ ϰ u)
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (hζ : 0 < kernelIccInf ϰ)
    (h0 : HasFiniteDiscreteMoment ϰ 0)
    (h2 : HasFiniteDiscreteMoment ϰ 2)
    (hh_nn : ∀ x > 0, 0 ≤ h x) (hh_bdd : IsBoundedOnPos h) (hh_meas : Measurable h)
    {z : ℝ} (hz : 0 < z)
    (hcont : ContinuousAt (fun v : ℝ ↦ h (Real.exp v)) (Real.log z)) :
    Tendsto (fun m : ℝ ↦ maxProdKantorovich ϰ h m z) atTop (𝓝 (h z)) := by
  have hh_wb := isWeightedBounded_of_isBoundedOnPos hh_bdd
  have h1 := hasFiniteDiscreteMoment_of_le h0 h2 zero_le_one (by norm_num)
  have hwh_cont : ContinuousAt (fun v : ℝ ↦ logWeight (Real.exp v) * h (Real.exp v)) (Real.log z) :=
    ((continuousOn_logWeight.comp_continuous Real.continuous_exp Real.exp_pos).continuousAt).mul
      hcont
  rw [Metric.tendsto_atTop]
  intro η hη
  let C_w : ℝ := 1 / (kernelIccInf ϰ * logWeight z)
  have hC_w_pos : 0 < C_w := by positivity [logWeight_pos z]
  let ε : ℝ := (η / 3) / (C_w * (discreteAbsMoment ϰ 0 + 1))
  have hε_pos : 0 < ε := by positivity [discreteAbsMoment_nonneg ϰ 0]
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.continuousAt_iff.mp hwh_cont ε hε_pos
  have hcont_z : ∀ v : ℝ, |v - Real.log z| ≤ ρ / 2 →
      |logWeight (Real.exp v) * h (Real.exp v) - logWeight z * h z| ≤ ε := fun v hv ↦ by
    have hd : dist v (Real.log z) < ρ := by rw [Real.dist_eq]; linarith
    have hb := (hρ_ball hd).le
    rw [Real.dist_eq, Real.exp_log hz] at hb
    exact hb
  let A1 : ℝ := (weightedNorm h / kernelIccInf ϰ) *
    (discreteAbsMoment ϰ 2 +
      discreteAbsMoment ϰ 1 * (1 + 2 * |Real.log z|) +
      discreteAbsMoment ϰ 0 * (1 / 3 + |Real.log z|))
  have hA1_nn : 0 ≤ A1 := by
    dsimp only [A1]
    positivity [weightedNorm_nonneg h, discreteAbsMoment_nonneg ϰ 0,
      discreteAbsMoment_nonneg ϰ 1, discreteAbsMoment_nonneg ϰ 2]
  let A2 : ℝ := C_w * (2 * weightedNorm h * discreteAbsMoment ϰ 2 / (ρ / 4) ^ 2)
  have hA2_nn : 0 ≤ A2 := by
    dsimp only [A2]
    positivity [weightedNorm_nonneg h, discreteAbsMoment_nonneg ϰ 2]
  let M₀ : ℝ := max 1 (max (2 / (ρ / 2)) (max (A1 / (η / 3)) (A2 / (η / 3))))
  refine ⟨M₀, fun m hm_ge ↦ ?_⟩
  have hm_gt1 : 1 ≤ m := (le_max_left _ _).trans hm_ge
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_gt1
  have hm_large : 2 / (ρ / 2) ≤ m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge
  have herr := theorem32_error_bound hϰ_nn hbdd_below hζ h0 h2 hh_nn hh_wb
    (intervalIntegrable_comp_exp_of_isWeightedBounded hh_wb hh_meas)
    hm_pos hz (half_pos hρ_pos) hε_pos.le hm_large hcont_z
  have hm_sq : m ≤ m ^ 2 := by nlinarith
  have hw_div_nn : 0 ≤ weightedNorm h / kernelIccInf ϰ := by positivity [weightedNorm_nonneg h]
  have hm0_div_nn : 0 ≤ discreteAbsMoment ϰ 0 / m := by positivity [discreteAbsMoment_nonneg ϰ 0]
  have hm1_div_nn : 0 ≤ discreteAbsMoment ϰ 1 / m := by positivity [discreteAbsMoment_nonneg ϰ 1]
  have hI1_le : (weightedNorm h / kernelIccInf ϰ) *
      (discreteAbsMoment ϰ 2 / m ^ 2 +
        (discreteAbsMoment ϰ 1 / m) * (1 / m + 2 * |Real.log z|) +
        (discreteAbsMoment ϰ 0 / m) * (1 / (3 * m) + |Real.log z|)) ≤ A1 / m := by
    dsimp only [A1]
    have h1m : 1 / m ≤ 1 := div_le_one_of_le₀ hm_gt1 hm_pos.le
    have h3m : 1 / (3 * m) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hm2_le : discreteAbsMoment ϰ 2 / m ^ 2 ≤ discreteAbsMoment ϰ 2 / m :=
      div_le_div_of_nonneg_left (discreteAbsMoment_nonneg ϰ 2) hm_pos hm_sq
    have hsum : discreteAbsMoment ϰ 2 / m ^ 2 +
        (discreteAbsMoment ϰ 1 / m) * (1 / m + 2 * |Real.log z|) +
        (discreteAbsMoment ϰ 0 / m) * (1 / (3 * m) + |Real.log z|) ≤
        (discreteAbsMoment ϰ 2 +
          discreteAbsMoment ϰ 1 * (1 + 2 * |Real.log z|) +
          discreteAbsMoment ϰ 0 * (1 / 3 + |Real.log z|)) / m := by
      rw [add_div, add_div, mul_div_right_comm, mul_div_right_comm]
      gcongr
    calc
      (weightedNorm h / kernelIccInf ϰ) *
          (discreteAbsMoment ϰ 2 / m ^ 2 +
            (discreteAbsMoment ϰ 1 / m) * (1 / m + 2 * |Real.log z|) +
            (discreteAbsMoment ϰ 0 / m) * (1 / (3 * m) + |Real.log z|))
          ≤ (weightedNorm h / kernelIccInf ϰ) *
              ((discreteAbsMoment ϰ 2 +
                discreteAbsMoment ϰ 1 * (1 + 2 * |Real.log z|) +
                discreteAbsMoment ϰ 0 * (1 / 3 + |Real.log z|)) / m) := by gcongr
      _ = A1 / m := by ring
  have hI1_eta : A1 / m ≤ η / 3 := by
    have hm_a1 : A1 / (η / 3) ≤ m :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_ge
    exact (div_le_iff₀ hm_pos).mpr (((div_le_iff₀ (by linarith)).mp hm_a1).trans_eq (mul_comm _ _))
  have hI2a_eta : C_w * (ε * discreteAbsMoment ϰ 0) ≤ η / 3 := by
    dsimp only [ε]
    have hmul : C_w * ((η / 3) / (C_w * (discreteAbsMoment ϰ 0 + 1)) * discreteAbsMoment ϰ 0) =
        (η / 3) * (discreteAbsMoment ϰ 0 / (discreteAbsMoment ϰ 0 + 1)) := by
      field_simp [hC_w_pos.ne', show discreteAbsMoment ϰ 0 + 1 ≠ 0 by
        positivity [discreteAbsMoment_nonneg ϰ 0]]
    rw [hmul]
    exact mul_le_of_le_one_right (by linarith)
      (div_le_one_of_le₀ (by linarith) (by positivity [discreteAbsMoment_nonneg ϰ 0]))
  have hI2b_le : C_w * (2 * weightedNorm h * (discreteAbsMoment ϰ 2 / (m * (ρ / 2 / 2)) ^ 2)) ≤
      A2 / m := by
    have hr : ρ / 2 / 2 = ρ / 4 := by ring
    rw [hr]
    have heq : C_w * (2 * weightedNorm h * (discreteAbsMoment ϰ 2 / (m * (ρ / 4)) ^ 2)) =
        (A2 / m) / m := by
      dsimp only [A2]; field_simp [hm_pos.ne', hρ_pos.ne']
    rw [heq]
    exact div_le_self (by positivity) hm_gt1
  have hI2b_eta : A2 / m ≤ η / 3 := by
    have hm_a2 : A2 / (η / 3) ≤ m :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_ge
    exact (div_le_iff₀ hm_pos).mpr (((div_le_iff₀ (by linarith)).mp hm_a2).trans_eq (mul_comm _ _))
  have hmax_le : C_w * max (ε * discreteAbsMoment ϰ 0)
      (2 * weightedNorm h * (discreteAbsMoment ϰ 2 / (m * (ρ / 2 / 2)) ^ 2)) ≤ η / 3 := by
    rw [mul_max_of_nonneg _ _ hC_w_pos.le]
    exact max_le hI2a_eta (hI2b_le.trans hI2b_eta)
  rw [Real.dist_eq]
  change |maxProdKantorovich ϰ h m z - h z| < η
  dsimp only [C_w] at hmax_le
  linarith

/-- **Theorem 3.2 (Uniform weighted convergence on `𝓥^w_+(ℝ₊)`)**: Let `ϰ ≥ 0` satisfy
`(ϰ₁)` and `(ϰ₂)` for `κ = 2`. Then for every `h ∈ 𝓥^w_+(ℝ₊)`,
`lim_{m → ∞} ‖𝓜^ϰ_m(h, ·) - h‖_w = 0`. -/
theorem tendsto_weightedNorm_maxProdKantorovich {ϰ h : ℝ → ℝ}
    (hϰ_nn : ∀ u > 0, 0 ≤ ϰ u)
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (hζ : 0 < kernelIccInf ϰ)
    (h0 : HasFiniteDiscreteMoment ϰ 0)
    (h2 : HasFiniteDiscreteMoment ϰ 2)
    (hh : IsWeightedLogUnifContNonneg h) :
    Tendsto (fun m : ℝ ↦ weightedNorm (fun z : ℝ ↦ maxProdKantorovich ϰ h m z - h z))
      atTop (𝓝 0) := by
  have hh_wb := isWeightedBounded_of_isWeightedLogUnifCont hh.1
  have hint_h := intervalIntegrable_comp_exp_of_continuousOn
    (continuousOn_of_isWeightedLogUnifCont hh.1)
  have h1 := hasFiniteDiscreteMoment_of_le h0 h2 zero_le_one (by norm_num)
  have hwh_uc : UniformContinuous (fun v : ℝ ↦ logWeight (Real.exp v) * h (Real.exp v)) :=
    (isLogUniformContinuous_iff_uniformContinuous_comp_exp _).mp hh.1.1
  rw [Metric.tendsto_atTop]
  intro η hη
  let C_w : ℝ := 1 / kernelIccInf ϰ
  have hC_w_pos : 0 < C_w := by positivity
  let ε : ℝ := (η / 3) / (C_w * (discreteAbsMoment ϰ 0 + 1))
  have hε_pos : 0 < ε := by positivity [discreteAbsMoment_nonneg ϰ 0]
  obtain ⟨ρ, hρ_pos, hρ_uc⟩ := Metric.uniformContinuous_iff.mp hwh_uc ε hε_pos
  let A1 : ℝ := (weightedNorm h / kernelIccInf ϰ) *
    (discreteAbsMoment ϰ 2 +
      discreteAbsMoment ϰ 1 * (1 + 2) +
      discreteAbsMoment ϰ 0 * (1 / 3 + 1))
  have hA1_nn : 0 ≤ A1 := by
    dsimp only [A1]
    positivity [weightedNorm_nonneg h, discreteAbsMoment_nonneg ϰ 0,
      discreteAbsMoment_nonneg ϰ 1, discreteAbsMoment_nonneg ϰ 2]
  let A2 : ℝ := C_w * (2 * weightedNorm h * discreteAbsMoment ϰ 2 / (ρ / 4) ^ 2)
  have hA2_nn : 0 ≤ A2 := by
    dsimp only [A2]
    positivity [weightedNorm_nonneg h, discreteAbsMoment_nonneg ϰ 2]
  let M₀ : ℝ := max 1 (max (2 / (ρ / 2)) (max (A1 / (η / 3)) (A2 / (η / 3))))
  refine ⟨M₀, fun m hm_ge ↦ ?_⟩
  have hm_gt1 : 1 ≤ m := (le_max_left _ _).trans hm_ge
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_gt1
  have hm_large : 2 / (ρ / 2) ≤ m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge
  have hm_sq : m ≤ m ^ 2 := by nlinarith
  have hw_div_nn : 0 ≤ weightedNorm h / kernelIccInf ϰ := by positivity [weightedNorm_nonneg h]
  have hm0_div_nn : 0 ≤ discreteAbsMoment ϰ 0 / m := by positivity [discreteAbsMoment_nonneg ϰ 0]
  have hm1_div_nn : 0 ≤ discreteAbsMoment ϰ 1 / m := by positivity [discreteAbsMoment_nonneg ϰ 1]
  have hI1_eta : A1 / m ≤ η / 3 := by
    have hm_a1 : A1 / (η / 3) ≤ m :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_ge
    exact (div_le_iff₀ hm_pos).mpr (((div_le_iff₀ (by linarith)).mp hm_a1).trans_eq (mul_comm _ _))
  have hI2a_eta : C_w * (ε * discreteAbsMoment ϰ 0) ≤ η / 3 := by
    dsimp only [ε]
    have hmul : C_w * ((η / 3) / (C_w * (discreteAbsMoment ϰ 0 + 1)) * discreteAbsMoment ϰ 0) =
        (η / 3) * (discreteAbsMoment ϰ 0 / (discreteAbsMoment ϰ 0 + 1)) := by
      field_simp [hC_w_pos.ne', show discreteAbsMoment ϰ 0 + 1 ≠ 0 by
        positivity [discreteAbsMoment_nonneg ϰ 0]]
    rw [hmul]
    exact mul_le_of_le_one_right (by linarith)
      (div_le_one_of_le₀ (by linarith) (by positivity [discreteAbsMoment_nonneg ϰ 0]))
  have hI2b_eta : A2 / m ≤ η / 3 := by
    have hm_a2 : A2 / (η / 3) ≤ m :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_ge
    exact (div_le_iff₀ hm_pos).mpr (((div_le_iff₀ (by linarith)).mp hm_a2).trans_eq (mul_comm _ _))
  have hunif : weightedNorm (fun z : ℝ ↦ maxProdKantorovich ϰ h m z - h z) ≤ 2 * η / 3 := by
    refine weightedNorm_le fun z hz ↦ ?_
    have hcont_z : ∀ v : ℝ, |v - Real.log z| ≤ ρ / 2 →
        |logWeight (Real.exp v) * h (Real.exp v) - logWeight z * h z| ≤ ε := fun v hv ↦ by
      have hd : dist v (Real.log z) < ρ := by rw [Real.dist_eq]; linarith
      have hb := (hρ_uc hd).le
      rw [Real.dist_eq, Real.exp_log hz] at hb
      exact hb
    have herr := theorem32_error_bound hϰ_nn hbdd_below hζ h0 h2 hh.2 hh_wb hint_h
      hm_pos hz (half_pos hρ_pos) hε_pos.le hm_large hcont_z
    have hw_log : logWeight z * |Real.log z| ≤ 1 := by
      have h1' : 2 * |Real.log z| ≤ 1 + Real.log z ^ 2 := by
        nlinarith [sq_nonneg (|Real.log z| - 1), sq_abs (Real.log z)]
      rw [logWeight_apply, one_div, inv_mul_eq_div, div_le_one (by positivity)]
      linarith [abs_nonneg (Real.log z)]
    have hw_le1 : logWeight z ≤ 1 := logWeight_le_one z
    have hpart1_w : logWeight z * ((weightedNorm h / kernelIccInf ϰ) *
        (discreteAbsMoment ϰ 2 / m ^ 2 +
          (discreteAbsMoment ϰ 1 / m) * (1 / m + 2 * |Real.log z|) +
          (discreteAbsMoment ϰ 0 / m) * (1 / (3 * m) + |Real.log z|))) ≤ A1 / m := by
      have h1m : 1 / m ≤ 1 := div_le_one_of_le₀ hm_gt1 hm_pos.le
      have h3m : 1 / (3 * m) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hm2_le : discreteAbsMoment ϰ 2 / m ^ 2 ≤ discreteAbsMoment ϰ 2 / m :=
        div_le_div_of_nonneg_left (discreteAbsMoment_nonneg ϰ 2) hm_pos hm_sq
      have hdistrib : logWeight z * (discreteAbsMoment ϰ 2 / m ^ 2 +
          (discreteAbsMoment ϰ 1 / m) * (1 / m + 2 * |Real.log z|) +
          (discreteAbsMoment ϰ 0 / m) * (1 / (3 * m) + |Real.log z|)) =
          logWeight z * (discreteAbsMoment ϰ 2 / m ^ 2) +
          (discreteAbsMoment ϰ 1 / m) * (logWeight z * (1 / m) + 2 * (logWeight z * |Real.log z|)) +
          (discreteAbsMoment ϰ 0 / m) *
            (logWeight z * (1 / (3 * m)) + logWeight z * |Real.log z|) := by
        ring
      have hbound_w : logWeight z * (discreteAbsMoment ϰ 2 / m ^ 2 +
          (discreteAbsMoment ϰ 1 / m) * (1 / m + 2 * |Real.log z|) +
          (discreteAbsMoment ϰ 0 / m) * (1 / (3 * m) + |Real.log z|)) ≤
          (discreteAbsMoment ϰ 2 +
            discreteAbsMoment ϰ 1 * (1 + 2) +
            discreteAbsMoment ϰ 0 * (1 / 3 + 1)) / m := by
        rw [hdistrib, add_div, add_div, mul_div_right_comm, mul_div_right_comm]
        have hw1m : logWeight z * (1 / m) ≤ 1 :=
          (mul_le_of_le_one_left (by positivity) hw_le1).trans h1m
        have hw3m : logWeight z * (1 / (3 * m)) ≤ 1 / 3 :=
          (mul_le_of_le_one_left (by positivity) hw_le1).trans h3m
        have hwm2 : logWeight z * (discreteAbsMoment ϰ 2 / m ^ 2) ≤ discreteAbsMoment ϰ 2 / m :=
          (mul_le_of_le_one_left (by positivity [discreteAbsMoment_nonneg ϰ 2]) hw_le1).trans hm2_le
        have h2wlog : 2 * (logWeight z * |Real.log z|) ≤ 2 := by linarith
        gcongr
      calc
        logWeight z * ((weightedNorm h / kernelIccInf ϰ) *
            (discreteAbsMoment ϰ 2 / m ^ 2 +
              (discreteAbsMoment ϰ 1 / m) * (1 / m + 2 * |Real.log z|) +
              (discreteAbsMoment ϰ 0 / m) * (1 / (3 * m) + |Real.log z|)))
            = (weightedNorm h / kernelIccInf ϰ) * (logWeight z *
                (discreteAbsMoment ϰ 2 / m ^ 2 +
                  (discreteAbsMoment ϰ 1 / m) * (1 / m + 2 * |Real.log z|) +
                  (discreteAbsMoment ϰ 0 / m) * (1 / (3 * m) + |Real.log z|))) := by ring
        _ ≤ (weightedNorm h / kernelIccInf ϰ) *
              ((discreteAbsMoment ϰ 2 +
                discreteAbsMoment ϰ 1 * (1 + 2) +
                discreteAbsMoment ϰ 0 * (1 / 3 + 1)) / m) := by
              gcongr
        _ = A1 / m := by dsimp only [A1]; ring
    have hpart2_w : logWeight z * ((1 / (kernelIccInf ϰ * logWeight z)) *
        max (ε * discreteAbsMoment ϰ 0)
          (2 * weightedNorm h * (discreteAbsMoment ϰ 2 / (m * (ρ / 2 / 2)) ^ 2))) ≤ η / 3 := by
      have hcancel : logWeight z * (1 / (kernelIccInf ϰ * logWeight z)) = C_w := by
        dsimp only [C_w]
        rw [one_div, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (logWeight_pos z).ne', one_mul,
          inv_eq_one_div]
      rw [← mul_assoc, hcancel, mul_max_of_nonneg _ _ hC_w_pos.le]
      have hI2b_le : C_w * (2 * weightedNorm h * (discreteAbsMoment ϰ 2 / (m * (ρ / 2 / 2)) ^ 2)) ≤
          A2 / m := by
        have hr : ρ / 2 / 2 = ρ / 4 := by ring
        rw [hr]
        have heq : C_w * (2 * weightedNorm h * (discreteAbsMoment ϰ 2 / (m * (ρ / 4)) ^ 2)) =
            (A2 / m) / m := by
          dsimp only [A2]; field_simp [hm_pos.ne', hρ_pos.ne']
        rw [heq]
        exact div_le_self (by positivity) hm_gt1
      exact max_le hI2a_eta (hI2b_le.trans hI2b_eta)
    have hmul_w := mul_le_mul_of_nonneg_left herr (logWeight_pos z).le
    rw [mul_add] at hmul_w
    linarith
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (weightedNorm_nonneg (fun z : ℝ ↦ maxProdKantorovich ϰ h m z - h z))]
  linarith

/-! ### Theorem 3.3: Quantitative convergence rate via `ϒ(h, 1 / m)` -/

/-- **Theorem 3.3 (Quantitative rate of convergence)**: Let `ϰ ≥ 0` satisfy `(ϰ₁)` and `(ϰ₂)` for
`κ = 5`. Then for every `h ∈ 𝓥^w_+(ℝ₊)` and every `m ≥ 1`,
`‖𝓜^ϰ_m(h, ·) - h‖_w ≤ (256 * ϒ(h, 1 / m) / ζ_ϰ) * (m_0(ϰ) + 4 * m_5(ϰ))`. -/
theorem weightedNorm_maxProdKantorovich_sub_le_modulus {ϰ h : ℝ → ℝ}
    (hϰ_nn : ∀ u > 0, 0 ≤ ϰ u)
    (hbdd_below : BddBelow (ϰ '' Icc 1 (Real.exp 1)))
    (hζ : 0 < kernelIccInf ϰ)
    (h0 : HasFiniteDiscreteMoment ϰ 0)
    (h5 : HasFiniteDiscreteMoment ϰ 5)
    (hh : IsWeightedLogUnifContNonneg h)
    {m : ℝ} (hm : 1 ≤ m) :
    weightedNorm (fun z : ℝ ↦ maxProdKantorovich ϰ h m z - h z) ≤
      (256 * weightedLogModulus h (1 / m) / kernelIccInf ϰ) *
        (discreteAbsMoment ϰ 0 + 4 * discreteAbsMoment ϰ 5) := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hρ_pos : 0 < 1 / m := one_div_pos.mpr hm_pos
  have hρ_le1 : 1 / m ≤ 1 := div_le_one_of_le₀ hm hm_pos.le
  have hh_wb := isWeightedBounded_of_isWeightedLogUnifCont hh.1
  have hint_h := intervalIntegrable_comp_exp_of_continuousOn
    (continuousOn_of_isWeightedLogUnifCont hh.1)
  have h2 : HasFiniteDiscreteMoment ϰ 2 :=
    hasFiniteDiscreteMoment_of_le h0 h5 (by norm_num) (by norm_num)
  have hmod_nn : 0 ≤ weightedLogModulus h (1 / m) := weightedLogModulus_nonneg h hρ_pos.le
  refine weightedNorm_le fun z hz ↦ ?_
  have hzm : 0 < z ^ m := Real.rpow_pos_of_pos hz m
  have hlog_zm : Real.log (z ^ m) = m * Real.log z := Real.log_rpow hz m
  let B : ℝ := 256 * (1 + Real.log z ^ 2) * weightedLogModulus h (1 / m) *
    (discreteAbsMoment ϰ 0 + 4 * discreteAbsMoment ϰ 5)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    positivity [discreteAbsMoment_nonneg ϰ 0, discreteAbsMoment_nonneg ϰ 5]
  have hB_j : ∀ j : ℤ, |ϰ (Real.exp (-j) * z ^ m)| *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - h z|) ≤ B := fun j ↦ by
    have hab : (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := div_le_div_of_nonneg_right (by linarith) hm_pos.le
    have h16 : 16 * (1 + (1 / m) ^ 2) ^ 2 ≤ 64 := by
      have hsq : (1 / m) ^ 2 ≤ 1 := by
        rw [← sq_abs (1 / m), abs_of_pos hρ_pos]
        exact (pow_le_pow_left₀ hρ_pos.le hρ_le1 2).trans_eq (one_pow 2)
      nlinarith
    have hint1 : (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - h z|) ≤
        ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m,
          64 * (1 + Real.log z ^ 2) * weightedLogModulus h (1 / m) *
            (1 + |v - Real.log z| ^ 5 / (1 / m) ^ 5) := by
      refine intervalIntegral.integral_mono_on hab
        (((hint_h _ _).sub intervalIntegrable_const).norm)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun v _ ↦ ?_
      have hb := abs_sub_le_weightedLogModulus hh_wb (Real.exp_pos v) hz hρ_pos
      rw [Real.log_exp] at hb
      calc
        |h (Real.exp v) - h z| ≤ 16 * (1 + (1 / m) ^ 2) ^ 2 * (1 + Real.log z ^ 2) *
            (1 + |v - Real.log z| ^ 5 / (1 / m) ^ 5) * weightedLogModulus h (1 / m) := hb
        _ ≤ 64 * (1 + Real.log z ^ 2) *
              (1 + |v - Real.log z| ^ 5 / (1 / m) ^ 5) * weightedLogModulus h (1 / m) := by
            gcongr
        _ = 64 * (1 + Real.log z ^ 2) * weightedLogModulus h (1 / m) *
              (1 + |v - Real.log z| ^ 5 / (1 / m) ^ 5) := by ring
    have hint_pow5 : m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m,
        (1 + |v - Real.log z| ^ 5 / (1 / m) ^ 5)) ≤
        4 + 16 * |(j : ℝ) - m * Real.log z| ^ 5 := by
      have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume
          ((j : ℝ) / m) (((j : ℝ) + 1) / m) := intervalIntegrable_const
      have hint_p : IntervalIntegrable (fun v : ℝ ↦ |v - Real.log z| ^ 5 / (1 / m) ^ 5) volume
          ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hint_c hint_p, intervalIntegral.integral_const,
        smul_eq_mul, show ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m by ring,
        intervalIntegral.integral_div]
      have hkb := kantorovich_abs_pow_integral_le hm_pos z j (by decide : 1 ≤ 5)
      have hdiv_eq : m * ((∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m,
          |v - Real.log z| ^ 5) / (1 / m) ^ 5 + 1 * (1 / m)) =
          1 + m ^ 5 * (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ 5) := by
        field_simp [hm_pos.ne']; ring
      have hm5 : m ^ 5 * (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ 5) ≤
          16 * (1 / 6 + |(j : ℝ) - m * Real.log z| ^ 5) := by
        calc
          m ^ 5 * (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ 5)
              ≤ m ^ 5 * ((2 ^ (5 - 1) / m ^ 5) *
                  (1 / ((5 : ℝ) + 1) + |(j : ℝ) - m * Real.log z| ^ 5)) :=
                mul_le_mul_of_nonneg_left hkb (by positivity)
          _ = 16 * (1 / 6 + |(j : ℝ) - m * Real.log z| ^ 5) := by
                norm_num; field_simp [hm_pos.ne']
      linarith [show m * (1 / m * 1 +
          (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ 5) / (1 / m) ^ 5) =
          1 + m ^ 5 * (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ 5) by
        field_simp [hm_pos.ne']]
    have hm0 := abs_kernel_mul_rpow_le_discreteAbsMoment h0 hzm j
    simp only [Real.rpow_zero, mul_one] at hm0
    have hm5 := abs_kernel_mul_rpow_le_discreteAbsMoment h5 hzm j
    rw [Real.rpow_ofNat, hlog_zm] at hm5
    calc
      |ϰ (Real.exp (-j) * z ^ m)| *
          (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |h (Real.exp v) - h z|)
          ≤ |ϰ (Real.exp (-j) * z ^ m)| *
              (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m,
                64 * (1 + Real.log z ^ 2) * weightedLogModulus h (1 / m) *
                  (1 + |v - Real.log z| ^ 5 / (1 / m) ^ 5)) := by gcongr
      _ = |ϰ (Real.exp (-j) * z ^ m)| *
            (64 * (1 + Real.log z ^ 2) * weightedLogModulus h (1 / m) *
              (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m,
                (1 + |v - Real.log z| ^ 5 / (1 / m) ^ 5))) := by
            rw [intervalIntegral.integral_const_mul]; ring
      _ ≤ |ϰ (Real.exp (-j) * z ^ m)| *
            (64 * (1 + Real.log z ^ 2) * weightedLogModulus h (1 / m) *
              (4 + 16 * |(j : ℝ) - m * Real.log z| ^ 5)) := by gcongr
      _ = 256 * (1 + Real.log z ^ 2) * weightedLogModulus h (1 / m) *
            (|ϰ (Real.exp (-j) * z ^ m)| +
              4 * (|ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ 5)) := by ring
      _ ≤ B := by
            dsimp only [B]; gcongr
  have habs_z : |maxProdKantorovich ϰ h m z - h z| ≤ B / kernelIccInf ϰ :=
    (abs_maxProdKantorovich_sub_le_maxProdKantorovich_abs_sub hϰ_nn hbdd_below hζ h0 h2
      hh.2 hh_wb hint_h hm_pos hz).trans
      ((le_abs_self _).trans (abs_maxProdKantorovich_le_of_bound hbdd_below hζ h0 hm_pos hz hB_nn
        (by simpa only [abs_abs] using hB_j)))
  have hden_pos : 0 < 1 + Real.log z ^ 2 := by positivity
  calc
    logWeight z * |maxProdKantorovich ϰ h m z - h z|
        ≤ (1 / (1 + Real.log z ^ 2)) * (B / kernelIccInf ϰ) :=
          mul_le_mul_of_nonneg_left habs_z (logWeight_pos z).le
    _ = (256 * weightedLogModulus h (1 / m) / kernelIccInf ϰ) *
          (discreteAbsMoment ϰ 0 + 4 * discreteAbsMoment ϰ 5) := by
          dsimp only [B]; field_simp [hden_pos.ne', hζ.ne']

end Papers.arxiv_2504_19668
