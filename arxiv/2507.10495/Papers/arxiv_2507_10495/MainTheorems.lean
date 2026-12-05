module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On bow-up
   conditions for systems of higher order differential inequalities", arXiv:2507.10495,
   https://arxiv.org/abs/2507.10495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10495.Defs
public import Papers.arxiv_2507_10495.CutoffAndApriori
public import Papers.arxiv_2507_10495.SlowVariation
public import Papers.arxiv_2507_10495.AsymptoticDecay
public import Papers.arxiv_2507_10495.DyadicStep
public import Papers.arxiv_2507_10495.DyadicIteration

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Main Blow-Up Theorems and Corollaries (Section 2)

This module proves the main non-existence (blow-up) theorems and corollaries from Section 2 of
A. A. Kon'kov and A. E. Shishkov (`arXiv:2507.10495`):

- **Theorem 2.1 (`T2.1`)**: `Papers.arxiv_2507_10495.theorem_2_1`
- **Corollary 2.1 (`C2.1`)**: `Papers.arxiv_2507_10495.corollary_2_1`
- **Theorem 2.2 (`T2.2`)**: `Papers.arxiv_2507_10495.theorem_2_2`
- **Corollary 2.2 (`C2.2`)**: `Papers.arxiv_2507_10495.corollary_2_2`
- **Theorem 2.3 (`T2.3`)**: `Papers.arxiv_2507_10495.theorem_2_3`
- **Remark 2.1 (`R2.1`, swapped `1 ↔ 2` variants)**:
  `Papers.arxiv_2507_10495.theorem_2_1_symm`,
  `Papers.arxiv_2507_10495.corollary_2_1_symm`,
  `Papers.arxiv_2507_10495.theorem_2_2_symm`,
  `Papers.arxiv_2507_10495.corollary_2_2_symm`,
  `Papers.arxiv_2507_10495.theorem_2_3_symm`
- **Corollary 2.3 (`C2.3`)**: `Papers.arxiv_2507_10495.corollary_2_3`
- **Corollary 2.4 (`C2.4`)**: `Papers.arxiv_2507_10495.corollary_2_4`

## Formalization Notes

None in this module; see `Papers/arxiv_2507_10495/ExamplesAndErrata.lean` for the Remark 2.1
cross-reference counterexample and the Example 2.2 critical-exponent sharpness construction.
-/

@[expose] public section

namespace Papers.arxiv_2507_10495

open MeasureTheory Metric Set Filter

section MainTheoremHelpers

private lemma telescoping_sum_le (F : ℝ → ℝ) (a : ℕ → ℝ) (R₀ : ℝ)
    (hF_nonneg : ∀ k : ℕ, 0 ≤ F ((2 : ℝ) ^ k * R₀))
    (hstep : ∀ k : ℕ, a k ≤ F ((2 : ℝ) ^ k * R₀) - F ((2 : ℝ) ^ (k + 1) * R₀))
    (N : ℕ) :
    ∑ k ∈ Finset.range N, a k ≤ F R₀ := by
  have haux : ∀ n : ℕ, ∑ k ∈ Finset.range n, a k + F ((2 : ℝ) ^ n * R₀) ≤ F R₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hk := hstep n
      have hpow : (2 : ℝ) ^ (n + 1) * R₀ = 2 * ((2 : ℝ) ^ n * R₀) := by ring
      linarith
  linarith [haux N, hF_nonneg N]

private lemma largeScaleIntegralFinite_of_one_lt_mul {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {lam₁ lam₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hlam₁ : 1 ≤ lam₁) (hlam : 1 < lam₁ * lam₂)
    (hg₁_pos : ∀ ζ : ℝ, 1 ≤ ζ → 0 < g₁ ζ)
    (hg₂_pos : ∀ ζ : ℝ, 1 ≤ ζ → 0 < g₂ ζ)
    (hg₁_mono : MonotoneOn g₁ (Set.Ici 1))
    (hg₂_mono : MonotoneOn g₂ (Set.Ici 1))
    (hg₁_cont : ContinuousOn g₁ (Set.Ici 1))
    (hg₂_cont : ContinuousOn g₂ (Set.Ici 1)) :
    largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂ := by
  rw [largeScaleIntegralFinite_def]
  let D : ℝ := (m₁ : ℝ) + lam₁ * (m₂ : ℝ)
  have hD_pos : 0 < D := by
    dsimp [D]
    have : (1 : ℝ) ≤ (m₁ : ℝ) := Nat.one_le_cast.mpr hm₁
    have : (1 : ℝ) ≤ (m₂ : ℝ) := Nat.one_le_cast.mpr hm₂
    nlinarith
  let c₀ : ℝ := (g₁ 1 * (g₂ 1) ^ lam₁) ^ (-1 / D)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos
    (mul_pos (hg₁_pos 1 le_rfl) (Real.rpow_pos_of_pos (hg₂_pos 1 le_rfl) _)) _
  let s : ℝ := (1 - lam₁ * lam₂) / D - 1
  have hs_lt : s < -1 := by
    dsimp [s]
    have hneg : (1 - lam₁ * lam₂) / D < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlam) hD_pos
    linarith
  have hdom : IntegrableOn (fun ζ : ℝ ↦ c₀ * ζ ^ s) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt hs_lt zero_lt_one).const_mul c₀
  have hmeas : AEStronglyMeasurable
      (fun ζ : ℝ ↦
        (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / D) * ζ ^ (1 / D - 1))
      (volume.restrict (Set.Ioi 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro ζ hζ
    have hζ_gt : 1 < ζ := mem_Ioi.mp hζ
    have hζ_pos : 0 < ζ := zero_lt_one.trans hζ_gt
    have hζ_ge : 1 ≤ ζ := hζ_gt.le
    have hbase_pos : 0 < ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁ :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hζ_pos _) (hg₁_pos ζ hζ_ge))
        (Real.rpow_pos_of_pos (hg₂_pos ζ hζ_ge) _)
    refine ContinuousWithinAt.mul ?_ ?_
    · refine ContinuousWithinAt.rpow_const ?_ (Or.inl hbase_pos.ne')
      refine ContinuousWithinAt.mul ?_ ?_
      · refine ContinuousWithinAt.mul ?_ ?_
        · exact (continuousAt_id.rpow_const (Or.inl hζ_pos.ne')).continuousWithinAt
        · exact (hg₁_cont ζ (mem_Ici.mpr hζ_ge)).mono Ioi_subset_Ici_self
      · refine ContinuousWithinAt.rpow_const ?_ (Or.inl (hg₂_pos ζ hζ_ge).ne')
        exact (hg₂_cont ζ (mem_Ici.mpr hζ_ge)).mono Ioi_subset_Ici_self
    · exact (continuousAt_id.rpow_const (Or.inl hζ_pos.ne')).continuousWithinAt
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
  have hζ_gt : 1 < ζ := mem_Ioi.mp hζ
  have hζ_pos : 0 < ζ := zero_lt_one.trans hζ_gt
  have hζ_ge : 1 ≤ ζ := hζ_gt.le
  have hg₁_ge : g₁ 1 ≤ g₁ ζ := hg₁_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hζ_ge) hζ_ge
  have hg₂_ge : (g₂ 1) ^ lam₁ ≤ (g₂ ζ) ^ lam₁ :=
    Real.rpow_le_rpow (hg₂_pos 1 le_rfl).le
      (hg₂_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hζ_ge) hζ_ge) (zero_le_one.trans hlam₁)
  have hbase_ge : ζ ^ (lam₁ * lam₂) * (g₁ 1 * (g₂ 1) ^ lam₁) ≤
      ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁ := by
    calc
      ζ ^ (lam₁ * lam₂) * (g₁ 1 * (g₂ 1) ^ lam₁)
        = ζ ^ (lam₁ * lam₂) * g₁ 1 * (g₂ 1) ^ lam₁ := by ring
      _ ≤ ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg₁_ge (Real.rpow_nonneg hζ_pos.le _)) hg₂_ge
            (Real.rpow_nonneg (hg₂_pos 1 le_rfl).le _)
            (mul_nonneg (Real.rpow_nonneg hζ_pos.le _) (hg₁_pos ζ hζ_ge).le)
  have hbase_low_pos : 0 < ζ ^ (lam₁ * lam₂) * (g₁ 1 * (g₂ 1) ^ lam₁) :=
    mul_pos (Real.rpow_pos_of_pos hζ_pos _)
      (mul_pos (hg₁_pos 1 le_rfl) (Real.rpow_pos_of_pos (hg₂_pos 1 le_rfl) _))
  have hrpow_le : (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / D) ≤
      c₀ * ζ ^ (-(lam₁ * lam₂) / D) := by
    calc
      (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / D)
        ≤ (ζ ^ (lam₁ * lam₂) * (g₁ 1 * (g₂ 1) ^ lam₁)) ^ (-1 / D) :=
          Real.rpow_le_rpow_of_nonpos hbase_low_pos hbase_ge
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) hD_pos.le)
      _ = (ζ ^ (lam₁ * lam₂)) ^ (-1 / D) * c₀ :=
          Real.mul_rpow (Real.rpow_nonneg hζ_pos.le _)
            (mul_nonneg (hg₁_pos 1 le_rfl).le (Real.rpow_nonneg (hg₂_pos 1 le_rfl).le _))
      _ = c₀ * ζ ^ (-(lam₁ * lam₂) / D) := by
          rw [← Real.rpow_mul hζ_pos.le, mul_comm]; congr 2; ring
  have hterm_nn : 0 ≤ (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / D) * ζ ^ (1 / D - 1) :=
    mul_nonneg (Real.rpow_nonneg (le_trans hbase_low_pos.le hbase_ge) _)
      (Real.rpow_nonneg hζ_pos.le _)
  rw [Real.norm_eq_abs, abs_of_nonneg hterm_nn]
  calc
    (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / D) * ζ ^ (1 / D - 1)
      ≤ (c₀ * ζ ^ (-(lam₁ * lam₂) / D)) * ζ ^ (1 / D - 1) :=
        mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hζ_pos.le _)
    _ = c₀ * (ζ ^ (-(lam₁ * lam₂) / D) * ζ ^ (1 / D - 1)) := by ring
    _ = c₀ * ζ ^ s := by
        rw [← Real.rpow_add hζ_pos]; congr 2; dsimp [s]; ring

private lemma dyadic_integral_rpow_h_le {h₁ h₂ : ℝ → ℝ} {mu₂ R₀ : ℝ}
    (hR₀ : 1 ≤ R₀) (hmu₂ : 0 ≤ mu₂)
    (hh₁_pos : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 < h₁ ζ)
    (hh₂_pos : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 < h₂ ζ)
    (hh₁_mono : MonotoneOn h₁ (Set.Ioc 0 1))
    (hh₂_mono : MonotoneOn h₂ (Set.Ioc 0 1))
    (hh₁_cont : ContinuousOn h₁ (Set.Ioc 0 1))
    (hh₂_cont : ContinuousOn h₂ (Set.Ioc 0 1))
    (p : ℝ) (k : ℕ) :
    ∫ r in Set.Ioc ((2 : ℝ) ^ k * R₀) (2 * ((2 : ℝ) ^ k * R₀)),
      r ^ (p - 1) * (h₁ (1 / r)) ^ mu₂ * h₂ (1 / r) ≤
      max ((2 : ℝ) ^ (p - 1)) 1 *
        (((2 : ℝ) ^ k * R₀) ^ p * (h₁ (1 / ((2 : ℝ) ^ k * R₀))) ^ mu₂ *
          h₂ (1 / ((2 : ℝ) ^ k * R₀))) := by
  let Rk : ℝ := (2 : ℝ) ^ k * R₀
  have hRk_ge_one : 1 ≤ Rk := by
    dsimp [Rk]
    calc
      (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ (2 : ℝ) ^ k * R₀ := mul_le_mul (one_le_pow₀ one_le_two) hR₀ zero_le_one (by positivity)
  have hRk_pos : 0 < Rk := zero_lt_one.trans_le hRk_ge_one
  let M : ℝ := max ((2 : ℝ) ^ (p - 1)) 1 *
    (Rk ^ (p - 1) * (h₁ (1 / Rk)) ^ mu₂ * h₂ (1 / Rk))
  have hint_f : IntegrableOn
      (fun r : ℝ ↦ r ^ (p - 1) * (h₁ (1 / r)) ^ mu₂ * h₂ (1 / r))
      (Set.Ioc Rk (2 * Rk)) volume := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    intro r hr
    obtain ⟨hr_ge, _⟩ := mem_Icc.mp hr
    have hr_pos : 0 < r := hRk_pos.trans_le hr_ge
    have h1r_mem : 1 / r ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨one_div_pos.mpr hr_pos, (div_le_one hr_pos).mpr (hRk_ge_one.trans hr_ge)⟩
    have hinv_cont : ContinuousWithinAt (fun t : ℝ ↦ 1 / t) (Set.Icc Rk (2 * Rk)) r :=
      (continuousAt_const.div continuousAt_id hr_pos.ne').continuousWithinAt
    have hinv_maps : MapsTo (fun t : ℝ ↦ 1 / t) (Set.Icc Rk (2 * Rk)) (Set.Ioc 0 1) := by
      intro t ht
      have ht_pos : 0 < t := hRk_pos.trans_le ht.1
      exact ⟨one_div_pos.mpr ht_pos, (div_le_one ht_pos).mpr (hRk_ge_one.trans ht.1)⟩
    refine ContinuousWithinAt.mul ?_ ?_
    · refine ContinuousWithinAt.mul ?_ ?_
      · exact (continuousAt_id.rpow_const (Or.inl hr_pos.ne')).continuousWithinAt
      · refine ContinuousWithinAt.rpow_const ?_ (Or.inl (hh₁_pos (1 / r) h1r_mem).ne')
        exact (hh₁_cont (1 / r) h1r_mem).comp hinv_cont hinv_maps
    · exact (hh₂_cont (1 / r) h1r_mem).comp hinv_cont hinv_maps
  have hle_M : ∀ r ∈ Set.Ioc Rk (2 * Rk),
      r ^ (p - 1) * (h₁ (1 / r)) ^ mu₂ * h₂ (1 / r) ≤ M := by
    intro r hr
    obtain ⟨hr_gt, hr_le⟩ := mem_Ioc.mp hr
    have hr_pos : 0 < r := hRk_pos.trans hr_gt
    have h1r_mem : 1 / r ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨one_div_pos.mpr hr_pos, (div_le_one hr_pos).mpr (hRk_ge_one.trans hr_gt.le)⟩
    have h1Rk_mem : 1 / Rk ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨one_div_pos.mpr hRk_pos, (div_le_one hRk_pos).mpr hRk_ge_one⟩
    have hinv_le : 1 / r ≤ 1 / Rk := one_div_le_one_div_of_le hRk_pos hr_gt.le
    have hh₁_le : (h₁ (1 / r)) ^ mu₂ ≤ (h₁ (1 / Rk)) ^ mu₂ :=
      Real.rpow_le_rpow (hh₁_pos (1 / r) h1r_mem).le
        (hh₁_mono h1r_mem h1Rk_mem hinv_le) hmu₂
    have hh₂_le : h₂ (1 / r) ≤ h₂ (1 / Rk) := hh₂_mono h1r_mem h1Rk_mem hinv_le
    have hr_pow_le : r ^ (p - 1) ≤ max ((2 : ℝ) ^ (p - 1)) 1 * Rk ^ (p - 1) := by
      by_cases hp : 0 ≤ p - 1
      · calc
          r ^ (p - 1) ≤ (2 * Rk) ^ (p - 1) := Real.rpow_le_rpow hr_pos.le hr_le hp
          _ = (2 : ℝ) ^ (p - 1) * Rk ^ (p - 1) := Real.mul_rpow zero_le_two hRk_pos.le
          _ ≤ max ((2 : ℝ) ^ (p - 1)) 1 * Rk ^ (p - 1) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hRk_pos.le _)
      · push Not at hp
        calc
          r ^ (p - 1) ≤ Rk ^ (p - 1) := Real.rpow_le_rpow_of_nonpos hRk_pos hr_gt.le hp.le
          _ = 1 * Rk ^ (p - 1) := (one_mul _).symm
          _ ≤ max ((2 : ℝ) ^ (p - 1)) 1 * Rk ^ (p - 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hRk_pos.le _)
    have hM_nn : 0 ≤ (max ((2 : ℝ) ^ (p - 1)) 1 * Rk ^ (p - 1)) *
        (h₁ (1 / Rk)) ^ mu₂ :=
      mul_nonneg
        (mul_nonneg (zero_le_one.trans (le_max_right _ _)) (Real.rpow_nonneg hRk_pos.le _))
        (Real.rpow_nonneg (hh₁_pos (1 / Rk) h1Rk_mem).le _)
    calc
      r ^ (p - 1) * (h₁ (1 / r)) ^ mu₂ * h₂ (1 / r)
        ≤ (max ((2 : ℝ) ^ (p - 1)) 1 * Rk ^ (p - 1)) *
            (h₁ (1 / Rk)) ^ mu₂ * h₂ (1 / Rk) :=
          mul_le_mul
            (mul_le_mul hr_pow_le hh₁_le
              (Real.rpow_nonneg (hh₁_pos (1 / r) h1r_mem).le _) (by positivity))
            hh₂_le (hh₂_pos (1 / r) h1r_mem).le hM_nn
      _ = M := by dsimp [M]; ring
  calc
    ∫ r in Set.Ioc Rk (2 * Rk), r ^ (p - 1) * (h₁ (1 / r)) ^ mu₂ * h₂ (1 / r)
      ≤ ∫ _ in Set.Ioc Rk (2 * Rk), M :=
        setIntegral_mono_on hint_f (integrableOn_const (by simp)) measurableSet_Ioc hle_M
    _ = volume.real (Set.Ioc Rk (2 * Rk)) * M := by simp
    _ = Rk * M := by
        rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        ring_nf
    _ = max ((2 : ℝ) ^ (p - 1)) 1 * (Rk ^ p * (h₁ (1 / Rk)) ^ mu₂ * h₂ (1 / Rk)) := by
        dsimp [M]
        have hRk_mul : Rk * Rk ^ (p - 1) = Rk ^ p := by
          conv_lhs => arg 1; rw [← Real.rpow_one Rk]
          rw [← Real.rpow_add hRk_pos, add_sub_cancel]
        calc
          Rk * (max ((2 : ℝ) ^ (p - 1)) 1 * (Rk ^ (p - 1) * (h₁ (1 / Rk)) ^ mu₂ * h₂ (1 / Rk)))
            = max ((2 : ℝ) ^ (p - 1)) 1 *
                ((Rk * Rk ^ (p - 1)) * (h₁ (1 / Rk)) ^ mu₂ * h₂ (1 / Rk)) := by ring
          _ = max ((2 : ℝ) ^ (p - 1)) 1 * (Rk ^ p * (h₁ (1 / Rk)) ^ mu₂ * h₂ (1 / Rk)) := by
              rw [hRk_mul]

private lemma sum_dyadic_integral_eq_Ioc (f : ℝ → ℝ) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ)
    (hf : IntegrableOn f (Set.Ioc R₀ ((2 : ℝ) ^ N * R₀)) volume) :
    ∑ k ∈ Finset.range N,
      ∫ r in Set.Ioc ((2 : ℝ) ^ k * R₀) (2 * ((2 : ℝ) ^ k * R₀)), f r =
    ∫ r in Set.Ioc R₀ ((2 : ℝ) ^ N * R₀), f r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hR_le : R₀ ≤ (2 : ℝ) ^ N * R₀ :=
      le_mul_of_one_le_left hR₀.le (one_le_pow₀ one_le_two)
    have hR_le2 : (2 : ℝ) ^ N * R₀ ≤ 2 * ((2 : ℝ) ^ N * R₀) := by linarith
    have hpow : (2 : ℝ) ^ (N + 1) * R₀ = 2 * ((2 : ℝ) ^ N * R₀) := by ring
    rw [hpow] at hf ⊢
    have hunion : Set.Ioc R₀ (2 * ((2 : ℝ) ^ N * R₀)) =
        Set.Ioc R₀ ((2 : ℝ) ^ N * R₀) ∪ Set.Ioc ((2 : ℝ) ^ N * R₀) (2 * ((2 : ℝ) ^ N * R₀)) :=
      (Set.Ioc_union_Ioc_eq_Ioc hR_le hR_le2).symm
    have hdisj : Disjoint (Set.Ioc R₀ ((2 : ℝ) ^ N * R₀))
        (Set.Ioc ((2 : ℝ) ^ N * R₀) (2 * ((2 : ℝ) ^ N * R₀))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hf1 : IntegrableOn f (Set.Ioc R₀ ((2 : ℝ) ^ N * R₀)) volume :=
      hf.mono_set (Set.Ioc_subset_Ioc_right hR_le2)
    have hf2 : IntegrableOn f (Set.Ioc ((2 : ℝ) ^ N * R₀) (2 * ((2 : ℝ) ^ N * R₀))) volume :=
      hf.mono_set (Set.Ioc_subset_Ioc_left hR_le)
    rw [ih hf1, hunion, setIntegral_union hdisj measurableSet_Ioc hf1 hf2]

private lemma lintegral_smallScale_eq_top_implies_unbounded {n m₁ m₂ : ℕ}
    {mu₁ mu₂ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh₁_pos : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 < h₁ ζ)
    (hh₂_pos : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 < h₂ ζ)
    (hh₁_cont : ContinuousOn h₁ (Set.Ioc 0 1))
    (hh₂_cont : ContinuousOn h₂ (Set.Ioc 0 1))
    (hint_small : smallScaleIntegralInfinite n m₁ m₂ mu₁ mu₂ h₁ h₂)
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (B : ℝ) :
    ∃ N : ℕ,
      B < ∫ t in Set.Ioc R₀ ((2 : ℝ) ^ N * R₀),
        t ^ ((n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂) - 1) *
          (h₁ (1 / t)) ^ mu₂ * h₂ (1 / t) := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀
  let q : ℝ := ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂) - (m₁ : ℝ) * mu₂ - (n : ℝ) - 1
  let p : ℝ := (n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂)
  let g : ℝ → ℝ := fun r ↦ r ^ q * (h₁ r) ^ mu₂ * h₂ r
  let G : ℝ → ℝ := fun t ↦ t ^ (p - 1) * (h₁ (1 / t)) ^ mu₂ * h₂ (1 / t)
  have hg_nonneg : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g r := by
    intro r hr
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _)
      (Real.rpow_nonneg (hh₁_pos r hr).le _)) (hh₂_pos r hr).le
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    refine ContinuousWithinAt.mul ?_ (hh₂_cont r hr)
    refine ContinuousWithinAt.mul
      (continuousAt_id.rpow_const (Or.inl hr_pos.ne')).continuousWithinAt ?_
    exact ContinuousWithinAt.rpow_const (hh₁_cont r hr) (Or.inl (hh₁_pos r hr).ne')
  have hlint_top_R₀ : ∫⁻ r in Set.Ioc (0 : ℝ) R₀⁻¹, ENNReal.ofReal (g r) = ⊤ := by
    by_contra hne_top
    have hunion : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 R₀⁻¹ ∪ Set.Ioc R₀⁻¹ 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc (inv_nonneg.mpr hR₀_pos.le) (inv_le_one_of_one_le₀ hR₀)).symm
    have hfin_right : ∫⁻ r in Set.Ioc R₀⁻¹ 1, ENNReal.ofReal (g r) ≠ ⊤ := by
      have hint_right : IntegrableOn g (Set.Ioc R₀⁻¹ 1) volume :=
        (ContinuousOn.integrableOn_Icc
          (hg_cont.mono fun r hr ↦ ⟨lt_of_lt_of_le (inv_pos.mpr hR₀_pos) hr.1, hr.2⟩)).mono_set
          Set.Ioc_subset_Icc_self
      have hnorm : (fun r : ℝ ↦ ENNReal.ofReal (g r)) =ᵐ[volume.restrict (Set.Ioc R₀⁻¹ 1)]
          fun r : ℝ ↦ (‖g r‖₊ : ENNReal) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr_mem : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_trans (inv_pos.mpr hR₀_pos) hr.1, hr.2⟩
        rw [Real.nnNorm_of_nonneg (hg_nonneg r hr_mem),
          ENNReal.ofReal_eq_coe_nnreal (hg_nonneg r hr_mem)]
      rw [lintegral_congr_ae hnorm]
      exact hint_right.hasFiniteIntegral.ne
    have hdisj_R₀ : Disjoint (Set.Ioc (0 : ℝ) R₀⁻¹) (Set.Ioc R₀⁻¹ 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have htot : ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (g r) ≠ ⊤ := by
      rw [hunion, lintegral_union measurableSet_Ioc hdisj_R₀]
      exact ENNReal.add_ne_top.mpr ⟨hne_top, hfin_right⟩
    exact htot hint_small
  have hlint_Ioo : ∫⁻ r in Set.Ioo (0 : ℝ) R₀⁻¹, ENNReal.ofReal (g r) = ⊤ := by
    rwa [setLIntegral_congr Ioo_ae_eq_Ioc]
  let I_N : ℕ → Set ℝ := fun N ↦ Set.Ioo (((2 : ℝ) ^ N * R₀)⁻¹) R₀⁻¹
  have hI_union : (⋃ N : ℕ, I_N N) = Set.Ioo (0 : ℝ) R₀⁻¹ := by
    ext r
    simp only [mem_iUnion, I_N, mem_Ioo]
    constructor
    · rintro ⟨N, h1, h2⟩
      exact ⟨lt_trans (inv_pos.mpr (by positivity)) h1, h2⟩
    · rintro ⟨hr_pos, hr_lt⟩
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (r⁻¹ / R₀) one_lt_two
      refine ⟨N, ?_, hr_lt⟩
      rw [inv_lt_comm₀ (by positivity) hr_pos]
      calc
        (2 : ℝ) ^ N * R₀ > (r⁻¹ / R₀) * R₀ := mul_lt_mul_of_pos_right hN hR₀_pos
        _ = r⁻¹ := div_mul_cancel₀ _ hR₀_pos.ne'
  have hI_mono : Monotone I_N := by
    intro a b hab r hr
    simp only [I_N, mem_Ioo] at hr ⊢
    refine ⟨lt_of_le_of_lt ?_ hr.1, hr.2⟩
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hab) hR₀_pos.le)
  have hsup : ⨆ N : ℕ, ∫⁻ r in I_N N, ENNReal.ofReal (g r) = ⊤ := by
    rw [← setLIntegral_iUnion_of_directed _ hI_mono.directed_le, hI_union, hlint_Ioo]
  have hlt_sup : ENNReal.ofReal B < ⨆ N : ℕ, ∫⁻ r in I_N N, ENNReal.ofReal (g r) := by
    rw [hsup]; exact ENNReal.ofReal_lt_top
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt_sup
  refine ⟨N, ?_⟩
  have hRN_ge : R₀ ≤ (2 : ℝ) ^ N * R₀ :=
    le_mul_of_one_le_left hR₀_pos.le (one_le_pow₀ one_le_two)
  have hI_sub : I_N N ⊆ Set.Ioc 0 1 := by
    intro r hr
    refine ⟨lt_trans (inv_pos.mpr (mul_pos (pow_pos zero_lt_two N) hR₀_pos)) hr.1, ?_⟩
    exact hr.2.le.trans (inv_le_one_of_one_le₀ hR₀)
  have hg_int_N : IntegrableOn g (I_N N) volume := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
    refine hg_cont.mono ?_
    intro r hr
    refine ⟨lt_of_lt_of_le (inv_pos.mpr (mul_pos (pow_pos zero_lt_two N) hR₀_pos)) hr.1, ?_⟩
    exact hr.2.trans (inv_le_one_of_one_le₀ hR₀)
  have hlint_eq : ∫⁻ r in I_N N, ENNReal.ofReal (g r) =
      ENNReal.ofReal (∫ r in I_N N, g r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int_N
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hg_nonneg r (hI_sub hr))]
  rw [hlint_eq] at hN
  have hB_lt : B < ∫ r in I_N N, g r := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hN
  have himg : (fun t : ℝ ↦ t⁻¹) '' Set.Ioo R₀ ((2 : ℝ) ^ N * R₀) = I_N N := by
    ext r
    simp only [mem_image, mem_Ioo, I_N]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have ht_pos : 0 < t := hR₀_pos.trans ht1
      exact ⟨inv_strictAnti₀ ht_pos ht2, inv_strictAnti₀ hR₀_pos ht1⟩
    · rintro ⟨hr1, hr2⟩
      have hr_pos : 0 < r := lt_trans (inv_pos.mpr (mul_pos (pow_pos zero_lt_two N) hR₀_pos)) hr1
      refine ⟨r⁻¹, ⟨?_, ?_⟩, inv_inv r⟩
      · rwa [lt_inv_comm₀ hR₀_pos hr_pos]
      · exact inv_lt_of_inv_lt₀ (mul_pos (pow_pos zero_lt_two N) hR₀_pos) hr1
  have hcov : ∫ r in I_N N, g r = ∫ t in Set.Ioo R₀ ((2 : ℝ) ^ N * R₀), G t := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ (hasDerivAt_inv (hR₀_pos.trans ht.1).ne').hasDerivWithinAt)
      (fun x hx y hy hxy ↦ inv_injective hxy)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_pos : 0 < t := hR₀_pos.trans ht.1
    rw [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos ht_pos)]
    dsimp [g, G]
    have hinv_eq : t⁻¹ = 1 / t := inv_eq_one_div t
    rw [hinv_eq]
    have hpow_eq : (t ^ 2)⁻¹ * ((1 / t) ^ q * (h₁ (1 / t)) ^ mu₂ * h₂ (1 / t)) =
        ((1 / t) ^ q * (t ^ 2)⁻¹) * (h₁ (1 / t)) ^ mu₂ * h₂ (1 / t) := by ring
    rw [hpow_eq]
    congr 2
    have hsq : (t ^ (2 : ℕ))⁻¹ = t ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht_pos.le]
      norm_num
    rw [one_div, Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, hsq, ← Real.rpow_add ht_pos]
    congr 1
    dsimp [p, q]
    ring
  rw [hcov, ← integral_Ioc_eq_integral_Ioo] at hB_lt
  exact hB_lt

end MainTheoremHelpers

section MainTheorems

/-- **Theorem 2.1 (`T2.1`)**: Suppose `1 ≤ n`, `1 ≤ m₁`, `1 ≤ m₂`, `(a, b)` satisfies the
linear Carathéodory bound, `f₁, f₂` are non-negative non-decreasing convex nonlinearities with
asymptotic bounds `(1.4)`–`(1.7)`, `μ₁ μ₂ > 1`, `(2.1)` (`T2.1.1`) holds, and `(2.2)`
(`T2.1.2`) holds. Then every weak solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem theorem_2_1 {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hmu : 1 < mu₁ * mu₂)
    (hint_large : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂)
    (hint_small : smallScaleIntegralInfinite n m₁ m₂ mu₁ mu₂ h₁ h₂) :
    IsTrivialSolution u₁ u₂ := by
  by_contra hnontriv
  have hb_copy := hb
  obtain ⟨_, _, _, hmu₂, _, _, _, _, _, _, hh₁_pos, hh₂_pos,
    hh₁_mono, hh₂_mono, hh₁_cont, hh₂_cont, _, _, _, _, _, _, _, _⟩ := hb_copy
  obtain ⟨C, hC_pos, R₀_raw, _, h37⟩ :=
    lemma_3_7 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint_large hmu
  let R₀ : ℝ := max R₀_raw 1
  have hR₀_ge_one : 1 ≤ R₀ := le_max_right _ _
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge_one
  let J₁ : ℝ → ℝ := ballNonlinIntegral n f₂ u₁
  let p : ℝ := (n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂)
  let C_int : ℝ := max ((2 : ℝ) ^ (p - 1)) 1
  have hC_int_pos : 0 < C_int := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRk_ge_R₀ : ∀ k : ℕ, R₀ ≤ (2 : ℝ) ^ k * R₀ :=
    fun k ↦ le_mul_of_one_le_left hR₀_pos.le (one_le_pow₀ one_le_two)
  have hJ₁_R₀_pos : 0 < J₁ R₀ := (h37 R₀ (le_max_left R₀_raw 1)).1
  have hsum_dyadic : ∀ N : ℕ,
      ∑ k ∈ Finset.range N,
        ((2 : ℝ) ^ k * R₀) ^ p * (h₁ (1 / ((2 : ℝ) ^ k * R₀))) ^ mu₂ *
          h₂ (1 / ((2 : ℝ) ^ k * R₀)) ≤
        C⁻¹ * (J₁ R₀) ^ (1 - mu₁ * mu₂) := by
    intro N
    have htele := telescoping_sum_le
      (fun R ↦ C⁻¹ * (J₁ R) ^ (1 - mu₁ * mu₂))
      (fun k ↦ ((2 : ℝ) ^ k * R₀) ^ p * (h₁ (1 / ((2 : ℝ) ^ k * R₀))) ^ mu₂ *
        h₂ (1 / ((2 : ℝ) ^ k * R₀)))
      R₀
      (fun k ↦ mul_nonneg (inv_nonneg.mpr hC_pos.le)
        (Real.rpow_nonneg (ballNonlinIntegral_nonneg hf₂ u₁ _) _))
      (fun k ↦ by
        have hk := (h37 ((2 : ℝ) ^ k * R₀) ((le_max_left _ _).trans (hRk_ge_R₀ k))).2
        have hpow_eq : (2 : ℝ) ^ (k + 1) * R₀ = 2 * ((2 : ℝ) ^ k * R₀) := by ring
        rw [hpow_eq, ← mul_sub, inv_eq_one_div, one_div_mul_eq_div, le_div_iff₀' hC_pos]
        dsimp only [p, J₁]
        linarith)
      N
    simpa using htele
  let B : ℝ := C_int * (C⁻¹ * (J₁ R₀) ^ (1 - mu₁ * mu₂))
  obtain ⟨N, hN⟩ := lintegral_smallScale_eq_top_implies_unbounded
    hh₁_pos hh₂_pos hh₁_cont hh₂_cont hint_small hR₀_ge_one B
  have hint_total : IntegrableOn
      (fun r : ℝ ↦ r ^ (p - 1) * (h₁ (1 / r)) ^ mu₂ * h₂ (1 / r))
      (Set.Ioc R₀ ((2 : ℝ) ^ N * R₀)) volume := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    intro r hr
    obtain ⟨hr_ge, _⟩ := mem_Icc.mp hr
    have hr_pos : 0 < r := hR₀_pos.trans_le hr_ge
    have h1r_mem : 1 / r ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨one_div_pos.mpr hr_pos, (div_le_one hr_pos).mpr (hR₀_ge_one.trans hr_ge)⟩
    have hinv_cont : ContinuousWithinAt (fun t : ℝ ↦ 1 / t)
        (Set.Icc R₀ ((2 : ℝ) ^ N * R₀)) r :=
      (continuousAt_const.div continuousAt_id hr_pos.ne').continuousWithinAt
    have hinv_maps : MapsTo (fun t : ℝ ↦ 1 / t)
        (Set.Icc R₀ ((2 : ℝ) ^ N * R₀)) (Set.Ioc 0 1) := by
      intro t ht
      have ht_pos : 0 < t := hR₀_pos.trans_le ht.1
      exact ⟨one_div_pos.mpr ht_pos, (div_le_one ht_pos).mpr (hR₀_ge_one.trans ht.1)⟩
    refine ContinuousWithinAt.mul ?_ ?_
    · refine ContinuousWithinAt.mul ?_ ?_
      · exact (continuousAt_id.rpow_const (Or.inl hr_pos.ne')).continuousWithinAt
      · refine ContinuousWithinAt.rpow_const ?_ (Or.inl (hh₁_pos (1 / r) h1r_mem).ne')
        exact (hh₁_cont (1 / r) h1r_mem).comp hinv_cont hinv_maps
    · exact (hh₂_cont (1 / r) h1r_mem).comp hinv_cont hinv_maps
  have hbound_N :
      ∫ r in Set.Ioc R₀ ((2 : ℝ) ^ N * R₀),
        r ^ (p - 1) * (h₁ (1 / r)) ^ mu₂ * h₂ (1 / r) ≤ B := by
    rw [← sum_dyadic_integral_eq_Ioc _ R₀ hR₀_pos N hint_total]
    calc
      ∑ k ∈ Finset.range N,
          ∫ r in Set.Ioc ((2 : ℝ) ^ k * R₀) (2 * ((2 : ℝ) ^ k * R₀)),
            r ^ (p - 1) * (h₁ (1 / r)) ^ mu₂ * h₂ (1 / r)
        ≤ ∑ k ∈ Finset.range N,
            C_int * (((2 : ℝ) ^ k * R₀) ^ p * (h₁ (1 / ((2 : ℝ) ^ k * R₀))) ^ mu₂ *
              h₂ (1 / ((2 : ℝ) ^ k * R₀))) :=
          Finset.sum_le_sum fun k _ ↦
            dyadic_integral_rpow_h_le hR₀_ge_one (zero_le_one.trans hmu₂)
              hh₁_pos hh₂_pos hh₁_mono hh₂_mono hh₁_cont hh₂_cont p k
      _ = C_int * ∑ k ∈ Finset.range N,
            ((2 : ℝ) ^ k * R₀) ^ p * (h₁ (1 / ((2 : ℝ) ^ k * R₀))) ^ mu₂ *
              h₂ (1 / ((2 : ℝ) ^ k * R₀)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ B := mul_le_mul_of_nonneg_left (hsum_dyadic N) hC_int_pos.le
  exact not_lt_of_ge hbound_N hN

/-- **Corollary 2.1 (`C2.1`)**: Suppose `λ₁ λ₂ > 1` and `(2.2)` (`T2.1.2`) holds. Then every
weak solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem corollary_2_1 {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hlam : 1 < lam₁ * lam₂)
    (hint_small : smallScaleIntegralInfinite n m₁ m₂ mu₁ mu₂ h₁ h₂) :
    IsTrivialSolution u₁ u₂ := by
  have hb_copy := hb
  obtain ⟨hlam₁, hlam₂, hmu₁, hmu₂, hg₁_pos, hg₂_pos, hg₁_mono, hg₂_mono, hg₁_cont, hg₂_cont,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hb_copy
  have hint_large := largeScaleIntegralFinite_of_one_lt_mul hm₁ hm₂ hlam₁ hlam
    hg₁_pos hg₂_pos hg₁_mono hg₂_mono hg₁_cont hg₂_cont
  rcases lt_or_eq_of_le (one_le_mul_of_one_le_of_one_le hmu₁ hmu₂) with hmu_gt | hmu_eq
  · exact theorem_2_1 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hmu_gt hint_large hint_small
  · have hmu₁_eq : mu₁ = 1 := by
      by_contra hne
      have hgt : 1 < mu₁ := lt_of_le_of_ne hmu₁ (Ne.symm hne)
      nlinarith
    have hmu₂_eq : mu₂ = 1 := by
      rw [hmu₁_eq, one_mul] at hmu_eq
      exact hmu_eq.symm
    by_contra hnontriv
    let δ : ℝ := min (1 / 2) (((m₁ : ℝ) + (m₂ : ℝ)) / (2 * ((n : ℝ) + 1)))
    have hm_sum_pos : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by
      have : (1 : ℝ) ≤ (m₁ : ℝ) := Nat.one_le_cast.mpr hm₁
      have : (1 : ℝ) ≤ (m₂ : ℝ) := Nat.one_le_cast.mpr hm₂
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hm_sum_pos (by positivity))
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨C, hC_pos, h38⟩ :=
      lemma_3_8 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint_large hmu₁_eq hmu₂_eq
    obtain ⟨R₀_raw, _, h38_δ⟩ := h38 δ ⟨hδ_pos, hδ_lt_one⟩
    let R₀ : ℝ := max R₀_raw (Real.exp 1)
    have hR₀_ge_e : Real.exp 1 ≤ R₀ := le_max_right _ _
    have hR₀_ge_one : 1 ≤ R₀ := (Real.one_le_exp zero_le_one).trans hR₀_ge_e
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge_one
    let J₁ : ℝ → ℝ := ballNonlinIntegral n f₂ u₁
    have hRk_ge_R₀ : ∀ k : ℕ, R₀ ≤ (2 : ℝ) ^ k * R₀ :=
      fun k ↦ le_mul_of_one_le_left hR₀_pos.le (one_le_pow₀ one_le_two)
    obtain ⟨C_h, hC_h_pos, σ_h, hσ_h_pos, h33_h⟩ := lemma_3_3_h hb
    let α : ℝ := (m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))
    have hα_pos : 0 < α := by
      dsimp [α]
      have hδ_le : δ ≤ ((m₁ : ℝ) + (m₂ : ℝ)) / (2 * ((n : ℝ) + 1)) := min_le_right _ _
      have hn_sub_le : (n : ℝ) - (m₂ : ℝ) ≤ (n : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) m₂]
      have hprod : δ * ((n : ℝ) - (m₂ : ℝ)) ≤ ((m₁ : ℝ) + (m₂ : ℝ)) / 2 := by
        calc
          δ * ((n : ℝ) - (m₂ : ℝ)) ≤ δ * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hn_sub_le hδ_pos.le
          _ ≤ (((m₁ : ℝ) + (m₂ : ℝ)) / (2 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hδ_le hn_pos.le
          _ = ((m₁ : ℝ) + (m₂ : ℝ)) / 2 := by field_simp [hn_pos.ne']
      linarith
    let c_term : ℝ := C * δ ^ (m₁ + m₂ + 1) * C_h ^ 2
    have hc_term_pos : 0 < c_term := by positivity
    have hterm_lower : ∀ k : ℕ,
        c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) ≤
          (J₁ ((2 : ℝ) ^ k * R₀)) ^ (-δ) - (J₁ ((2 : ℝ) ^ (k + 1) * R₀)) ^ (-δ) := by
      intro k
      let Rk : ℝ := (2 : ℝ) ^ k * R₀
      have hRk_ge_e : Real.exp 1 ≤ Rk := hR₀_ge_e.trans (hRk_ge_R₀ k)
      have hRk_pos : 0 < Rk := lt_of_lt_of_le (Real.exp_pos 1) hRk_ge_e
      have hlog_pos : 0 < Real.log Rk :=
        lt_of_lt_of_le zero_lt_one (by simpa using Real.log_le_log (Real.exp_pos 1) hRk_ge_e)
      have hk := (h38_δ Rk ((le_max_left _ _).trans (hRk_ge_R₀ k))).2
      have hpow_eq : (2 : ℝ) ^ (k + 1) * R₀ = 2 * Rk := by dsimp [Rk]; ring
      rw [hpow_eq]
      obtain ⟨hh₁_low, hh₂_low⟩ := h33_h Rk hRk_ge_e
      have hlog_combine : (Real.log Rk) ^ (-σ_h) * (Real.log Rk) ^ (-σ_h) =
          (Real.log Rk) ^ (-2 * σ_h) := by
        rw [← Real.rpow_add hlog_pos]; congr 1; ring
      have hlog_term_nn : 0 ≤ C_h * (Real.log Rk) ^ (-σ_h) :=
        mul_nonneg hC_h_pos.le (Real.rpow_nonneg hlog_pos.le _)
      have hh₁_rk_pos : 0 < h₁ (1 / Rk) := lt_of_lt_of_le (by positivity) hh₁_low
      calc
        c_term * Rk ^ α * (Real.log Rk) ^ (-2 * σ_h)
          = (C * δ ^ (m₁ + m₂ + 1) * Rk ^ α) *
              (C_h * (Real.log Rk) ^ (-σ_h)) * (C_h * (Real.log Rk) ^ (-σ_h)) := by
            dsimp [c_term]; rw [← hlog_combine]; ring
        _ ≤ C * δ ^ (m₁ + m₂ + 1) * Rk ^ α * h₁ (1 / Rk) * h₂ (1 / Rk) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hh₁_low (by positivity)) hh₂_low
              hlog_term_nn (by positivity)
        _ ≤ (J₁ Rk) ^ (-δ) - (J₁ (2 * Rk)) ^ (-δ) := hk
    have hlog_growth : Tendsto (fun R : ℝ ↦ R ^ α * (Real.log R) ^ (-2 * σ_h)) atTop atTop := by
      have hlo := (isLittleO_log_rpow_atTop
        (div_pos hα_pos (by positivity : 0 < 2 * σ_h))).tendsto_div_nhds_zero
      have hrpow := hlo.rpow_const (p := 2 * σ_h) (Or.inr (by positivity))
      rw [Real.zero_rpow (mul_ne_zero two_ne_zero hσ_h_pos.ne')] at hrpow
      have hpow_log : Tendsto (fun R : ℝ ↦ (Real.log R) ^ (2 * σ_h) / R ^ α) atTop (nhds 0) := by
        refine hrpow.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with R hR1
        have hR_pos : 0 < R := zero_lt_one.trans hR1
        have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR1.le
        rw [Real.div_rpow hlog_nn (Real.rpow_nonneg hR_pos.le _),
          ← Real.rpow_mul hR_pos.le,
          div_mul_cancel₀ α (mul_ne_zero two_ne_zero hσ_h_pos.ne')]
      have hpow_within : Tendsto (fun R : ℝ ↦ (Real.log R) ^ (2 * σ_h) / R ^ α)
          atTop (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow_log ?_
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with R hR1
        have hR_pos : 0 < R := zero_lt_one.trans hR1
        have hlog_pos : 0 < Real.log R := Real.log_pos hR1
        exact div_pos (Real.rpow_pos_of_pos hlog_pos _) (Real.rpow_pos_of_pos hR_pos _)
      have hinv := hpow_within.inv_tendsto_nhdsGT_zero
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with R hR1
      have hR_pos : 0 < R := zero_lt_one.trans hR1
      have hlog_pos : 0 < Real.log R := Real.log_pos hR1
      rw [Pi.inv_apply, inv_div, div_eq_mul_inv, ← Real.rpow_neg hlog_pos.le, neg_mul]
    have hev_large := Filter.tendsto_atTop.mp hlog_growth 1
    rw [Filter.eventually_atTop] at hev_large
    obtain ⟨R₁, hR₁⟩ := hev_large
    obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt (max R₁ R₀ / R₀) one_lt_two
    have hRk_large : ∀ k ≥ K₀, 1 ≤ ((2 : ℝ) ^ k * R₀) ^ α *
        (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) := by
      intro k hk
      refine hR₁ ((2 : ℝ) ^ k * R₀) ?_
      calc
        R₁ ≤ max R₁ R₀ := le_max_left _ _
        _ = (max R₁ R₀ / R₀) * R₀ := (div_mul_cancel₀ _ hR₀_pos.ne').symm
        _ ≤ (2 : ℝ) ^ k * R₀ := mul_le_mul_of_nonneg_right
            (hK₀.le.trans (pow_le_pow_right₀ one_le_two hk)) hR₀_pos.le
    let N : ℕ := K₀ + Nat.ceil ((J₁ R₀) ^ (-δ) / c_term) + 1
    have htele := telescoping_sum_le
      (fun R ↦ (J₁ R) ^ (-δ))
      (fun k ↦ c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h))
      R₀
      (fun k ↦ Real.rpow_nonneg (ballNonlinIntegral_nonneg hf₂ u₁ _) _)
      hterm_lower
      N
    have hsum_ge : ∑ k ∈ Finset.range N,
        c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) ≥
        ((Nat.ceil ((J₁ R₀) ^ (-δ) / c_term) + 1 : ℕ) : ℝ) * c_term := by
      have hsplit : ∑ k ∈ Finset.range N,
          c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) ≥
          ∑ k ∈ Finset.Ico K₀ N,
            c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ ?_)
        · intro k hk
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        · have hRk_ge_e : Real.exp 1 ≤ (2 : ℝ) ^ k * R₀ := hR₀_ge_e.trans (hRk_ge_R₀ k)
          have hlog_pos : 0 < Real.log ((2 : ℝ) ^ k * R₀) :=
            lt_of_lt_of_le zero_lt_one
              (by simpa using Real.log_le_log (Real.exp_pos 1) hRk_ge_e)
          positivity
      calc
        ((Nat.ceil ((J₁ R₀) ^ (-δ) / c_term) + 1 : ℕ) : ℝ) * c_term
          = ∑ _ ∈ Finset.Ico K₀ N, c_term := by
              rw [Finset.sum_const, Nat.card_Ico, show N - K₀ =
                Nat.ceil ((J₁ R₀) ^ (-δ) / c_term) + 1 by dsimp [N]; omega, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico K₀ N,
              c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have h1 := hRk_large k (Finset.mem_Ico.mp hk).1
            calc
              c_term = c_term * 1 := (mul_one _).symm
              _ ≤ c_term * (((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h)) :=
                  mul_le_mul_of_nonneg_left h1 hc_term_pos.le
              _ = c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) := by
                  ring
        _ ≤ ∑ k ∈ Finset.range N,
              c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) :=
            hsplit
    have hceil_gt : (J₁ R₀) ^ (-δ) <
        ((Nat.ceil ((J₁ R₀) ^ (-δ) / c_term) + 1 : ℕ) : ℝ) * c_term := by
      rw [← div_lt_iff₀ hc_term_pos, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil ((J₁ R₀) ^ (-δ) / c_term)]
    linarith

/-- **Theorem 2.3 (`T2.3`)**: Suppose `μ₁ = μ₂ = 1` and `(2.1)` (`T2.1.1`) holds. Then every
weak solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem theorem_2_3 {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hmu₁ : mu₁ = 1) (hmu₂ : mu₂ = 1)
    (hint_large : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂) :
    IsTrivialSolution u₁ u₂ := by
  by_contra hnontriv
  let δ : ℝ := min (1 / 2) (((m₁ : ℝ) + (m₂ : ℝ)) / (2 * ((n : ℝ) + 1)))
  have hm_sum_pos : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by
    have : (1 : ℝ) ≤ (m₁ : ℝ) := Nat.one_le_cast.mpr hm₁
    have : (1 : ℝ) ≤ (m₂ : ℝ) := Nat.one_le_cast.mpr hm₂
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hm_sum_pos (by positivity))
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨C, hC_pos, h38⟩ :=
    lemma_3_8 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint_large hmu₁ hmu₂
  obtain ⟨R₀_raw, _, h38_δ⟩ := h38 δ ⟨hδ_pos, hδ_lt_one⟩
  let R₀ : ℝ := max R₀_raw (Real.exp 1)
  have hR₀_ge_e : Real.exp 1 ≤ R₀ := le_max_right _ _
  have hR₀_ge_one : 1 ≤ R₀ := (Real.one_le_exp zero_le_one).trans hR₀_ge_e
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge_one
  let J₁ : ℝ → ℝ := ballNonlinIntegral n f₂ u₁
  have hRk_ge_R₀ : ∀ k : ℕ, R₀ ≤ (2 : ℝ) ^ k * R₀ :=
    fun k ↦ le_mul_of_one_le_left hR₀_pos.le (one_le_pow₀ one_le_two)
  obtain ⟨C_h, hC_h_pos, σ_h, hσ_h_pos, h33_h⟩ := lemma_3_3_h hb
  let α : ℝ := (m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))
  have hα_pos : 0 < α := by
    dsimp [α]
    have hδ_le : δ ≤ ((m₁ : ℝ) + (m₂ : ℝ)) / (2 * ((n : ℝ) + 1)) := min_le_right _ _
    have hn_sub_le : (n : ℝ) - (m₂ : ℝ) ≤ (n : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) m₂]
    have hprod : δ * ((n : ℝ) - (m₂ : ℝ)) ≤ ((m₁ : ℝ) + (m₂ : ℝ)) / 2 := by
      calc
        δ * ((n : ℝ) - (m₂ : ℝ)) ≤ δ * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hn_sub_le hδ_pos.le
        _ ≤ (((m₁ : ℝ) + (m₂ : ℝ)) / (2 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hδ_le hn_pos.le
        _ = ((m₁ : ℝ) + (m₂ : ℝ)) / 2 := by field_simp [hn_pos.ne']
    linarith
  let c_term : ℝ := C * δ ^ (m₁ + m₂ + 1) * C_h ^ 2
  have hc_term_pos : 0 < c_term := by positivity
  have hterm_lower : ∀ k : ℕ,
      c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) ≤
        (J₁ ((2 : ℝ) ^ k * R₀)) ^ (-δ) - (J₁ ((2 : ℝ) ^ (k + 1) * R₀)) ^ (-δ) := by
    intro k
    let Rk : ℝ := (2 : ℝ) ^ k * R₀
    have hRk_ge_e : Real.exp 1 ≤ Rk := hR₀_ge_e.trans (hRk_ge_R₀ k)
    have hRk_pos : 0 < Rk := lt_of_lt_of_le (Real.exp_pos 1) hRk_ge_e
    have hlog_pos : 0 < Real.log Rk :=
      lt_of_lt_of_le zero_lt_one (by simpa using Real.log_le_log (Real.exp_pos 1) hRk_ge_e)
    have hk := (h38_δ Rk ((le_max_left _ _).trans (hRk_ge_R₀ k))).2
    have hpow_eq : (2 : ℝ) ^ (k + 1) * R₀ = 2 * Rk := by dsimp [Rk]; ring
    rw [hpow_eq]
    obtain ⟨hh₁_low, hh₂_low⟩ := h33_h Rk hRk_ge_e
    have hlog_combine : (Real.log Rk) ^ (-σ_h) * (Real.log Rk) ^ (-σ_h) =
        (Real.log Rk) ^ (-2 * σ_h) := by
      rw [← Real.rpow_add hlog_pos]; congr 1; ring
    have hlog_term_nn : 0 ≤ C_h * (Real.log Rk) ^ (-σ_h) :=
      mul_nonneg hC_h_pos.le (Real.rpow_nonneg hlog_pos.le _)
    have hh₁_rk_pos : 0 < h₁ (1 / Rk) := lt_of_lt_of_le (by positivity) hh₁_low
    calc
      c_term * Rk ^ α * (Real.log Rk) ^ (-2 * σ_h)
        = (C * δ ^ (m₁ + m₂ + 1) * Rk ^ α) *
            (C_h * (Real.log Rk) ^ (-σ_h)) * (C_h * (Real.log Rk) ^ (-σ_h)) := by
          dsimp [c_term]; rw [← hlog_combine]; ring
      _ ≤ C * δ ^ (m₁ + m₂ + 1) * Rk ^ α * h₁ (1 / Rk) * h₂ (1 / Rk) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh₁_low (by positivity)) hh₂_low
            hlog_term_nn (by positivity)
      _ ≤ (J₁ Rk) ^ (-δ) - (J₁ (2 * Rk)) ^ (-δ) := hk
  have hlog_growth : Tendsto (fun R : ℝ ↦ R ^ α * (Real.log R) ^ (-2 * σ_h)) atTop atTop := by
    have hlo := (isLittleO_log_rpow_atTop
      (div_pos hα_pos (by positivity : 0 < 2 * σ_h))).tendsto_div_nhds_zero
    have hrpow := hlo.rpow_const (p := 2 * σ_h) (Or.inr (by positivity))
    rw [Real.zero_rpow (mul_ne_zero two_ne_zero hσ_h_pos.ne')] at hrpow
    have hpow_log : Tendsto (fun R : ℝ ↦ (Real.log R) ^ (2 * σ_h) / R ^ α) atTop (nhds 0) := by
      refine hrpow.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with R hR1
      have hR_pos : 0 < R := zero_lt_one.trans hR1
      have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR1.le
      rw [Real.div_rpow hlog_nn (Real.rpow_nonneg hR_pos.le _),
        ← Real.rpow_mul hR_pos.le,
        div_mul_cancel₀ α (mul_ne_zero two_ne_zero hσ_h_pos.ne')]
    have hpow_within : Tendsto (fun R : ℝ ↦ (Real.log R) ^ (2 * σ_h) / R ^ α)
        atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow_log ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with R hR1
      have hR_pos : 0 < R := zero_lt_one.trans hR1
      have hlog_pos : 0 < Real.log R := Real.log_pos hR1
      exact div_pos (Real.rpow_pos_of_pos hlog_pos _) (Real.rpow_pos_of_pos hR_pos _)
    have hinv := hpow_within.inv_tendsto_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with R hR1
    have hR_pos : 0 < R := zero_lt_one.trans hR1
    have hlog_pos : 0 < Real.log R := Real.log_pos hR1
    rw [Pi.inv_apply, inv_div, div_eq_mul_inv, ← Real.rpow_neg hlog_pos.le, neg_mul]
  have hev_large := Filter.tendsto_atTop.mp hlog_growth 1
  rw [Filter.eventually_atTop] at hev_large
  obtain ⟨R₁, hR₁⟩ := hev_large
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt (max R₁ R₀ / R₀) one_lt_two
  have hRk_large : ∀ k ≥ K₀, 1 ≤ ((2 : ℝ) ^ k * R₀) ^ α *
      (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) := by
    intro k hk
    refine hR₁ ((2 : ℝ) ^ k * R₀) ?_
    calc
      R₁ ≤ max R₁ R₀ := le_max_left _ _
      _ = (max R₁ R₀ / R₀) * R₀ := (div_mul_cancel₀ _ hR₀_pos.ne').symm
      _ ≤ (2 : ℝ) ^ k * R₀ := mul_le_mul_of_nonneg_right
          (hK₀.le.trans (pow_le_pow_right₀ one_le_two hk)) hR₀_pos.le
  let N : ℕ := K₀ + Nat.ceil ((J₁ R₀) ^ (-δ) / c_term) + 1
  have htele := telescoping_sum_le
    (fun R ↦ (J₁ R) ^ (-δ))
    (fun k ↦ c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h))
    R₀
    (fun k ↦ Real.rpow_nonneg (ballNonlinIntegral_nonneg hf₂ u₁ _) _)
    hterm_lower
    N
  have hsum_ge : ∑ k ∈ Finset.range N,
      c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) ≥
      ((Nat.ceil ((J₁ R₀) ^ (-δ) / c_term) + 1 : ℕ) : ℝ) * c_term := by
    have hsplit : ∑ k ∈ Finset.range N,
        c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) ≥
        ∑ k ∈ Finset.Ico K₀ N,
          c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ ?_)
      · intro k hk
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      · have hRk_ge_e : Real.exp 1 ≤ (2 : ℝ) ^ k * R₀ := hR₀_ge_e.trans (hRk_ge_R₀ k)
        have hlog_pos : 0 < Real.log ((2 : ℝ) ^ k * R₀) :=
          lt_of_lt_of_le zero_lt_one
            (by simpa using Real.log_le_log (Real.exp_pos 1) hRk_ge_e)
        positivity
    calc
      ((Nat.ceil ((J₁ R₀) ^ (-δ) / c_term) + 1 : ℕ) : ℝ) * c_term
        = ∑ _ ∈ Finset.Ico K₀ N, c_term := by
            rw [Finset.sum_const, Nat.card_Ico, show N - K₀ =
              Nat.ceil ((J₁ R₀) ^ (-δ) / c_term) + 1 by dsimp [N]; omega, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico K₀ N,
            c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have h1 := hRk_large k (Finset.mem_Ico.mp hk).1
          calc
            c_term = c_term * 1 := (mul_one _).symm
            _ ≤ c_term * (((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h)) :=
                mul_le_mul_of_nonneg_left h1 hc_term_pos.le
            _ = c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) := by
                ring
      _ ≤ ∑ k ∈ Finset.range N,
            c_term * ((2 : ℝ) ^ k * R₀) ^ α * (Real.log ((2 : ℝ) ^ k * R₀)) ^ (-2 * σ_h) :=
          hsplit
  have hceil_gt : (J₁ R₀) ^ (-δ) <
      ((Nat.ceil ((J₁ R₀) ^ (-δ) / c_term) + 1 : ℕ) : ℝ) * c_term := by
    rw [← div_lt_iff₀ hc_term_pos, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil ((J₁ R₀) ^ (-δ) / c_term)]
  linarith

/-- **Theorem 2.2 (`T2.2`)**: Suppose `m₁ ≥ n` and `(2.1)` (`T2.1.1`) holds. Then every weak
solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem theorem_2_2 {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hm₁_ge_n : n ≤ m₁)
    (hint_large : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂) :
    IsTrivialSolution u₁ u₂ := by
  by_contra hnontriv
  have hsol_copy := hsol
  obtain ⟨hu₁_loc, _, _, _, _, _⟩ := hsol_copy
  obtain ⟨C, hC_pos, h31⟩ := lemma_3_1_left hm₁ hab hf₁ hsol
  obtain ⟨R₀, hR₀_pos, hJ_pos⟩ :=
    exists_ballNonlinIntegral_pos_of_nontrivial hab hf₁ hf₂ hb hsol hnontriv
  have hJ₂_pos : 0 < ballNonlinIntegral n f₁ u₂ R₀ := (hJ_pos R₀ le_rfl).2
  have h34 := lemma_3_4 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint_large
  let c₀ : ℝ := ballNonlinIntegral n f₁ u₂ R₀
  have hc₀_pos : 0 < c₀ := hJ₂_pos
  have hev := (tendsto_order.mp (h34.const_mul (C⁻¹ * (2 : ℝ) ^ m₁))).2 c₀
    (by rw [mul_zero]; exact hc₀_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₁, hR₁⟩ := hev
  let R : ℝ := max (max R₁ 1) (2 * R₀)
  have hR_ge_R₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_one : 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_ge_2R₀ : 2 * R₀ ≤ R := le_max_right _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  have hhalf_pos : 0 < R / 2 := half_pos hR_pos
  have hhalf_lt : R / 2 < R := half_lt_self hR_pos
  have h31_R := h31 (R / 2) R hhalf_pos hhalf_lt (by linarith)
  have hdiff_eq : R - R / 2 = R / 2 := by ring
  rw [hdiff_eq] at h31_R
  have h31_div : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2), f₁ |u₂ x| ≤
      C⁻¹ * (R / 2) ^ (-(m₁ : ℤ)) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 (R / 2), |u₁ x| := by
    have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2), f₁ |u₂ x| ≤
        C⁻¹ * (((R / 2) ^ m₁)⁻¹ *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 (R / 2), |u₁ x|) := by
      rw [le_inv_mul_iff₀ hC_pos, le_inv_mul_iff₀ (pow_pos hhalf_pos m₁)]
      linarith
    simpa only [zpow_neg, zpow_natCast, mul_assoc] using h1
  have hsub_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 (R / 2),
      |u₁ x| ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, |u₁ x| := by
    have hint_ball : IntegrableOn (fun x ↦ |u₁ x|)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume :=
      ((hu₁_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set
        Metric.ball_subset_closedBall).norm
    exact setIntegral_mono_set hint_ball (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun _ hx ↦ hx.1)
  have hpow_le : R ^ n ≤ R ^ m₁ := pow_le_pow_right₀ hR_ge_one hm₁_ge_n
  have hinv_le : (R ^ m₁)⁻¹ ≤ (R ^ n)⁻¹ := inv_anti₀ (pow_pos hR_pos n) hpow_le
  have hR_zpow : (R / 2) ^ (-(m₁ : ℤ)) = (2 : ℝ) ^ m₁ * (R ^ m₁)⁻¹ := by
    rw [zpow_neg, zpow_natCast, div_pow, inv_div, div_eq_mul_inv]
  have hupper : ballNonlinIntegral n f₁ u₂ (R / 2) < c₀ := by
    rw [ballNonlinIntegral_def]
    calc
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2), f₁ |u₂ x|
        ≤ C⁻¹ * (R / 2) ^ (-(m₁ : ℤ)) *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 (R / 2), |u₁ x| :=
          h31_div
      _ ≤ C⁻¹ * (R / 2) ^ (-(m₁ : ℤ)) *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, |u₁ x| :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = (C⁻¹ * (2 : ℝ) ^ m₁) *
            ((R ^ m₁)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, |u₁ x|) := by
          rw [hR_zpow]; ring
      _ ≤ (C⁻¹ * (2 : ℝ) ^ m₁) *
            ((R ^ n)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, |u₁ x|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hinv_le
              (setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _))
            (by positivity)
      _ < c₀ := hR₁ R hR_ge_R₁
  have hlower : c₀ ≤ ballNonlinIntegral n f₁ u₂ (R / 2) :=
    ballNonlinIntegral_le_of_le hf₁ hsol.2.2.1 hR₀_pos.le (by linarith)
  linarith

/-- **Corollary 2.2 (`C2.2`)**: Suppose `m₁ ≥ n` and `λ₁ λ₂ > 1`. Then every weak solution
`(u₁, u₂)` of `(1.1)` is trivial. -/
theorem corollary_2_2 {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hm₁_ge_n : n ≤ m₁)
    (hlam : 1 < lam₁ * lam₂) :
    IsTrivialSolution u₁ u₂ := by
  have hb_copy := hb
  obtain ⟨hlam₁, hlam₂, _, _, hg₁_pos, hg₂_pos, hg₁_mono, hg₂_mono, hg₁_cont, hg₂_cont,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hb_copy
  have hint_large := largeScaleIntegralFinite_of_one_lt_mul hm₁ hm₂ hlam₁ hlam
    hg₁_pos hg₂_pos hg₁_mono hg₂_mono hg₁_cont hg₂_cont
  exact theorem_2_2 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hm₁_ge_n hint_large

/-- **Remark 2.1 (`R2.1`, swapped Theorem 2.1)**: Under `1 < μ₂ μ₁`, `(2.5)` (`R2.1.1`), and
`(2.6)` (`R2.1.2`), every weak solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem theorem_2_1_symm {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hmu : 1 < mu₂ * mu₁)
    (hint_large : largeScaleIntegralFinite m₂ m₁ lam₂ lam₁ g₂ g₁)
    (hint_small : smallScaleIntegralInfinite n m₂ m₁ mu₂ mu₁ h₂ h₁) :
    IsTrivialSolution u₁ u₂ :=
  (theorem_2_1 hn hm₂ hm₁ hab.symm hf₂ hf₁ hb.symm hsol.symm hmu hint_large hint_small).symm

/-- **Remark 2.1 (`R2.1`, swapped Corollary 2.1)**: Under `1 < λ₂ λ₁` and `(2.6)` (`R2.1.2`),
every weak solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem corollary_2_1_symm {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hlam : 1 < lam₂ * lam₁)
    (hint_small : smallScaleIntegralInfinite n m₂ m₁ mu₂ mu₁ h₂ h₁) :
    IsTrivialSolution u₁ u₂ :=
  (corollary_2_1 hn hm₂ hm₁ hab.symm hf₂ hf₁ hb.symm hsol.symm hlam hint_small).symm

/-- **Remark 2.1 (`R2.1`, swapped Theorem 2.2)**: Under `m₂ ≥ n` and `(2.5)` (`R2.1.1`),
every weak solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem theorem_2_2_symm {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hm₂_ge_n : n ≤ m₂)
    (hint_large : largeScaleIntegralFinite m₂ m₁ lam₂ lam₁ g₂ g₁) :
    IsTrivialSolution u₁ u₂ :=
  (theorem_2_2 hn hm₂ hm₁ hab.symm hf₂ hf₁ hb.symm hsol.symm hm₂_ge_n hint_large).symm

/-- **Remark 2.1 (`R2.1`, swapped Corollary 2.2)**: Under `m₂ ≥ n` and `1 < λ₂ λ₁`, every
weak solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem corollary_2_2_symm {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hm₂_ge_n : n ≤ m₂)
    (hlam : 1 < lam₂ * lam₁) :
    IsTrivialSolution u₁ u₂ :=
  (corollary_2_2 hn hm₂ hm₁ hab.symm hf₂ hf₁ hb.symm hsol.symm hm₂_ge_n hlam).symm

/-- **Remark 2.1 (`R2.1`, swapped Theorem 2.3)**: Under `μ₁ = μ₂ = 1` and `(2.5)` (`R2.1.1`),
every weak solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem theorem_2_3_symm {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hmu₁ : mu₁ = 1) (hmu₂ : mu₂ = 1)
    (hint_large : largeScaleIntegralFinite m₂ m₁ lam₂ lam₁ g₂ g₁) :
    IsTrivialSolution u₁ u₂ :=
  (theorem_2_3 hn hm₂ hm₁ hab.symm hf₂ hf₁ hb.symm hsol.symm hmu₂ hmu₁ hint_large).symm

/-- **Corollary 2.3 (`C2.3`)**: Suppose `λ₁ λ₂ > 1` and `μ₁ = μ₂ = 1`. Then every weak solution
`(u₁, u₂)` of `(1.1)` is trivial. -/
theorem corollary_2_3 {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hlam : 1 < lam₁ * lam₂)
    (hmu₁ : mu₁ = 1) (hmu₂ : mu₂ = 1) :
    IsTrivialSolution u₁ u₂ := by
  have hb_copy := hb
  obtain ⟨hlam₁, hlam₂, _, _, hg₁_pos, hg₂_pos, hg₁_mono, hg₂_mono, hg₁_cont, hg₂_cont,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hb_copy
  have hint_large := largeScaleIntegralFinite_of_one_lt_mul hm₁ hm₂ hlam₁ hlam
    hg₁_pos hg₂_pos hg₁_mono hg₂_mono hg₁_cont hg₂_cont
  exact theorem_2_3 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hmu₁ hmu₂ hint_large

/-- **Corollary 2.4 (`C2.4`)**: Suppose `λ₁ = λ₂ = μ₁ = μ₂ = 1` and the critical large-scale
integral `(2.7)` (`C2.4.1`) is finite. Then every weak solution `(u₁, u₂)` of `(1.1)` is
trivial. -/
theorem corollary_2_4 {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hlam₁ : lam₁ = 1) (hlam₂ : lam₂ = 1)
    (hmu₁ : mu₁ = 1) (hmu₂ : mu₂ = 1)
    (hint_crit : criticalLargeScaleIntegralFinite m₁ m₂ g₁ g₂) :
    IsTrivialSolution u₁ u₂ := by
  subst hlam₁ hlam₂
  have hb_copy := hb
  obtain ⟨_, _, _, _, hg₁_pos, hg₂_pos, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hb_copy
  have hint_large : largeScaleIntegralFinite m₁ m₂ 1 1 g₁ g₂ := by
    rw [largeScaleIntegralFinite_def]
    refine hint_crit.congr_fun (fun ζ hζ ↦ ?_) measurableSet_Ioi
    dsimp only
    have hζ_gt : 1 < ζ := mem_Ioi.mp hζ
    have hζ_pos : 0 < ζ := zero_lt_one.trans hζ_gt
    have hg_prod_pos : 0 < g₁ ζ * g₂ ζ :=
      mul_pos (hg₁_pos ζ hζ_gt.le) (hg₂_pos ζ hζ_gt.le)
    let M : ℝ := (m₁ : ℝ) + (m₂ : ℝ)
    have hM_eq : (m₁ : ℝ) + 1 * (m₂ : ℝ) = M := by dsimp [M]; ring
    have hM_def : (m₁ : ℝ) + (m₂ : ℝ) = M := rfl
    rw [hM_eq, mul_one, Real.rpow_one, Real.rpow_one,
      hM_def, neg_div, one_div, one_div M, mul_assoc ζ (g₁ ζ) (g₂ ζ)]
    calc
      ((g₁ ζ * g₂ ζ) ^ M⁻¹ * ζ)⁻¹
        = (g₁ ζ * g₂ ζ) ^ (-M⁻¹) * ζ ^ (-1 : ℝ) := by
          rw [mul_inv, ← Real.rpow_neg hg_prod_pos.le, Real.rpow_neg_one]
      _ = (g₁ ζ * g₂ ζ) ^ (-M⁻¹) * (ζ ^ (-M⁻¹) * ζ ^ (M⁻¹ - 1)) := by
          rw [← Real.rpow_add hζ_pos]; congr 2; ring
      _ = (ζ ^ (-M⁻¹) * (g₁ ζ * g₂ ζ) ^ (-M⁻¹)) * ζ ^ (M⁻¹ - 1) := by ring
      _ = (ζ * (g₁ ζ * g₂ ζ)) ^ (-M⁻¹) * ζ ^ (M⁻¹ - 1) := by
          rw [Real.mul_rpow hζ_pos.le hg_prod_pos.le]
  exact theorem_2_3 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hmu₁ hmu₂ hint_large

end MainTheorems

end Papers.arxiv_2507_10495

end
