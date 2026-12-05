module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Leppälä, "On raw moments of the
   binomial distribution", arXiv:2504.05766, https://arxiv.org/abs/2504.05766. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05766.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Papers.arxiv_2504_05766.IntroIdentities
import Papers.arxiv_2504_05766.Klaner
import Papers.arxiv_2504_05766.StirlingAsymptotics
import Papers.arxiv_2504_05766.PsiOptimization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Asymptotic Theorem and Disproof of the Literal Printed Formula

This module completes the formalization of Theorem 1 in Kalle Leppälä,
*On raw moments of the binomial distribution* (`arXiv:2504.05766`, `moments.tex:83-100`, `226-261`,
and Figure 1 `ziggurat.pdf`), using only standard Lean axioms:
- `ziggurat_sum_ge_triangle`: the geometric ziggurat lower bound comparing a sum of rectangle areas
  to an inscribed isosceles triangle (Figure 1, `moments.tex:243-259`).
- `binomialRawMoment_upper_asymptote`: asymptotic upper bound via unimodality (`Klaner.lean`) and
  uniform log-asymptotics (`StirlingAsymptotics.lean`) (`moments.tex:227-234`).
- `binomialRawMoment_lower_asymptote`: asymptotic lower bound via the ziggurat construction
  (`moments.tex:235-260`).
- `main_asymptote`, `main_asymptote_tendsto`, and `main_asymptote_log`: the repaired Theorem 1 in
  sandwich, `k`-th root, and logarithmic forms with the true base `optPsi β p = exp(ψ(τ₀))`.
- `literal_asymptote_disproof`, `literal_asymptote_disproof_sandwich`,
  `standing_hypotheses_nonvacuous`, and `literalPsi_gt_one_at_one_half`: formal disproof of the
  literal printed equation `(asymptote)` (`moments.tex:93`), which omits the factor `p^τ / e`,
  together with a non-vacuity witness for the standing hypotheses.
-/

namespace Papers.arxiv_2504_05766

public section

open scoped unitInterval

/-! ## Elementary calculus and asymptotic helper lemmas -/

private lemma abs_sub_le_of_deriv_le {g : ℝ → ℝ} {a b M x y : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg_deriv : ∀ τ ∈ Set.Ioo a b, |deriv g τ| ≤ M)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |g x - g y| ≤ M * |x - y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsub_cc : Set.Icc x y ⊆ Set.Icc a b :=
      fun t ht ↦ ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
    have hsub_oo : Set.Ioo x y ⊆ Set.Ioo a b :=
      fun t ht ↦ ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
    obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope g hxy (hg_cont.mono hsub_cc) (hg_diff.mono hsub_oo)
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have hdiff : g y - g x = deriv g c * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ hpos.ne']
    calc |g x - g y| = |g y - g x| := abs_sub_comm _ _
      _ = |deriv g c * (y - x)| := by rw [hdiff]
      _ = |deriv g c| * (y - x) := by rw [abs_mul, abs_of_pos hpos]
      _ ≤ M * (y - x) := mul_le_mul_of_nonneg_right (hg_deriv c (hsub_oo hc)) hpos.le
      _ = M * |x - y| := by rw [abs_sub_comm, abs_of_pos hpos]
  · simp
  · have hsub_cc : Set.Icc y x ⊆ Set.Icc a b :=
      fun t ht ↦ ⟨le_trans hy.1 ht.1, le_trans ht.2 hx.2⟩
    have hsub_oo : Set.Ioo y x ⊆ Set.Ioo a b :=
      fun t ht ↦ ⟨lt_of_le_of_lt hy.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩
    obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope g hyx (hg_cont.mono hsub_cc) (hg_diff.mono hsub_oo)
    have hpos : 0 < x - y := sub_pos.mpr hyx
    have hdiff : g x - g y = deriv g c * (x - y) := by
      rw [hslope, div_mul_cancel₀ _ hpos.ne']
    calc |g x - g y| = |deriv g c * (x - y)| := by rw [hdiff]
      _ = |deriv g c| * (x - y) := by rw [abs_mul, abs_of_pos hpos]
      _ ≤ M * (x - y) := mul_le_mul_of_nonneg_right (hg_deriv c (hsub_oo hc)) hpos.le
      _ = M * |x - y| := by rw [abs_of_pos hpos]

private lemma natFloor_mul_div_tendsto {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto (fun k : ℕ ↦ (Nat.floor (c * k) : ℝ) / k) Filter.atTop (nhds c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (1 / ε) + 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlo : c * k - 1 < (Nat.floor (c * k) : ℝ) := Nat.sub_one_lt_floor (c * k)
  have hhi : (Nat.floor (c * k) : ℝ) ≤ c * k := Nat.floor_le (mul_nonneg hc hk_pos.le)
  have hdist : |(Nat.floor (c * k) : ℝ) / k - c| < 1 / k := by
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, show -(1 / (k : ℝ)) + c = (c * k - 1) / k by field_simp; ring]
      exact div_lt_div_of_pos_right hlo hk_pos
    · have hle : (Nat.floor (c * k) : ℝ) / k ≤ c := by
        rw [div_le_iff₀ hk_pos]; exact hhi
      linarith [one_div_pos.mpr hk_pos]
  have h1k : 1 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have hceil : 1 / ε ≤ (k : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast (by omega : Nat.ceil (1 / ε) ≤ k))
    have hmul := mul_le_mul_of_nonneg_left hceil hε.le
    have hcancel : ε * (1 / ε) = 1 := by field_simp
    linarith
  simpa [Real.dist_eq] using lt_of_lt_of_le hdist h1k

private lemma natCeil_mul_div_tendsto {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto (fun k : ℕ ↦ (Nat.ceil (c * k) : ℝ) / k) Filter.atTop (nhds c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (1 / ε) + 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlo : c * k ≤ (Nat.ceil (c * k) : ℝ) := Nat.le_ceil (c * k)
  have hhi : (Nat.ceil (c * k) : ℝ) < c * k + 1 := Nat.ceil_lt_add_one (mul_nonneg hc hk_pos.le)
  have hdist : |(Nat.ceil (c * k) : ℝ) / k - c| < 1 / k := by
    rw [abs_lt]
    constructor
    · have hge : c ≤ (Nat.ceil (c * k) : ℝ) / k := by
        rw [le_div_iff₀ hk_pos]; exact hlo
      linarith [one_div_pos.mpr hk_pos]
    · rw [sub_lt_iff_lt_add', show c + 1 / (k : ℝ) = (c * k + 1) / k by field_simp]
      exact div_lt_div_of_pos_right hhi hk_pos
  have h1k : 1 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have hceil : 1 / ε ≤ (k : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast (by omega : Nat.ceil (1 / ε) ≤ k))
    have hmul := mul_le_mul_of_nonneg_left hceil hε.le
    have hcancel : ε * (1 / ε) = 1 := by field_simp
    linarith
  simpa [Real.dist_eq] using lt_of_lt_of_le hdist h1k

private lemma eventually_natCast_le_pow {r : ℝ} (hr : 1 < r) :
    ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ≤ r ^ k := by
  have htend : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 1 / r ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ 1 / r ^ k < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev] with k hk
  rw [pow_one, div_lt_one (pow_pos (lt_trans zero_lt_one hr) k)] at hk
  exact hk.le

/-! ## Section 1: Geometric ziggurat lower bound -/

/-- Geometric ziggurat lower bound: for a nonnegative `M`-Lipschitz function `g` on `[a, b]`
with `h = g (j₀ / k) > 0`, if the base `[j₀ / k - h / (2 M), j₀ / k + h / (2 M)]` of the
inscribed isosceles triangle of apex height `h` and side slopes `± 2 M` lies inside
`[(j_lo - 1 / 2) / k, (j_hi + 1 / 2) / k]`, then the ziggurat Riemann sum dominates `k` times
the triangle area `(h / M) * h / 2`. -/
theorem ziggurat_sum_ge_triangle {k j_lo j_hi j₀ : ℕ} {g : ℝ → ℝ} {M a b : ℝ}
    (hk : 1 ≤ k) (hj_lo : j_lo ≤ j₀) (hj_hi : j₀ ≤ j_hi) (hM : 0 < M)
    (ha : a ≤ (j_lo : ℝ) / k) (hb : (j_hi : ℝ) / k ≤ b)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg_nonneg : ∀ τ ∈ Set.Icc a b, 0 ≤ g τ)
    (hg_deriv : ∀ τ ∈ Set.Ioo a b, |deriv g τ| ≤ M)
    (hh : 0 < g ((j₀ : ℝ) / k))
    (h_left : ((j_lo : ℝ) - 1 / 2) / k ≤ (j₀ : ℝ) / k - g ((j₀ : ℝ) / k) / (2 * M))
    (h_right : (j₀ : ℝ) / k + g ((j₀ : ℝ) / k) / (2 * M) ≤ ((j_hi : ℝ) + 1 / 2) / k) :
    (k : ℝ) * ((g ((j₀ : ℝ) / k) / M) * g ((j₀ : ℝ) / k) / 2) ≤
      ∑ j ∈ Finset.Icc j_lo j_hi, g ((j : ℝ) / k) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set x₀ : ℝ := (j₀ : ℝ) / k
  set h : ℝ := g x₀
  set r : ℝ := h / (2 * M)
  have hr_pos : 0 < r := div_pos hh (by positivity)
  let t : ℝ → ℝ := fun x ↦ max 0 (h - 2 * M * |x - x₀|)
  have ht_cont : Continuous t :=
    continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs))
  have ht_nonneg : ∀ x : ℝ, 0 ≤ t x := fun _ ↦ le_max_left _ _
  -- Pointwise domination of the triangle profile by each ziggurat step
  have hpoint : ∀ j ∈ Finset.Icc j_lo j_hi,
      ∀ x ∈ Set.Icc (((j : ℝ) - 1 / 2) / k) (((j : ℝ) + 1 / 2) / k),
        t x ≤ g ((j : ℝ) / k) := by
    intro j hj x hx
    rw [Finset.mem_Icc] at hj
    have hj_mem : (j : ℝ) / k ∈ Set.Icc a b := by
      refine ⟨ha.trans (div_le_div_of_nonneg_right (by exact_mod_cast hj.1) hk_pos.le),
        (div_le_div_of_nonneg_right (by exact_mod_cast hj.2) hk_pos.le).trans hb⟩
    have hj₀_mem : x₀ ∈ Set.Icc a b := by
      refine ⟨ha.trans (div_le_div_of_nonneg_right (by exact_mod_cast hj_lo) hk_pos.le),
        (div_le_div_of_nonneg_right (by exact_mod_cast hj_hi) hk_pos.le).trans hb⟩
    refine max_le (hg_nonneg _ hj_mem) ?_
    by_cases hjeq : j = j₀
    · subst hjeq
      have : 0 ≤ 2 * M * |x - x₀| := by positivity
      linarith
    · have hsep_nat : (1 : ℝ) ≤ |(j : ℝ) - (j₀ : ℝ)| := by
        rcases lt_or_gt_of_ne hjeq with hlt | hgt
        · have : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hsep : 1 / (k : ℝ) ≤ |(j : ℝ) / k - x₀| := by
        rw [show (j : ℝ) / k - x₀ = ((j : ℝ) - (j₀ : ℝ)) / k by dsimp [x₀]; ring,
          abs_div, abs_of_pos hk_pos]
        exact div_le_div_of_nonneg_right hsep_nat hk_pos.le
      have hx_close : |x - (j : ℝ) / k| ≤ 1 / (2 * (k : ℝ)) := by
        rw [abs_le]
        have h1 : (((j : ℝ) - 1 / 2) / k) = (j : ℝ) / k - 1 / (2 * (k : ℝ)) := by ring
        have h2 : (((j : ℝ) + 1 / 2) / k) = (j : ℝ) / k + 1 / (2 * (k : ℝ)) := by ring
        constructor <;> linarith [hx.1, hx.2]
      have htri : |(j : ℝ) / k - x₀| ≤ |x - (j : ℝ) / k| + |x - x₀| := by
        have := abs_sub_le ((j : ℝ) / k) x x₀
        rw [abs_sub_comm ((j : ℝ) / k) x] at this
        exact this
      have hhalf : 1 / (2 * (k : ℝ)) = (1 / 2) * (1 / (k : ℝ)) := by ring
      have h2x : |(j : ℝ) / k - x₀| ≤ 2 * |x - x₀| := by linarith
      have hlip : |h - g ((j : ℝ) / k)| ≤ M * |x₀ - (j : ℝ) / k| :=
        abs_sub_le_of_deriv_le hg_cont hg_diff hg_deriv hj₀_mem hj_mem
      have hlip' : h - g ((j : ℝ) / k) ≤ 2 * M * |x - x₀| := by
        calc h - g ((j : ℝ) / k) ≤ |h - g ((j : ℝ) / k)| := le_abs_self _
          _ ≤ M * |x₀ - (j : ℝ) / k| := hlip
          _ = M * |(j : ℝ) / k - x₀| := by rw [abs_sub_comm]
          _ ≤ M * (2 * |x - x₀|) := mul_le_mul_of_nonneg_left h2x hM.le
          _ = 2 * M * |x - x₀| := by ring
      linarith
  -- Integrate `t` across the adjacent ziggurat steps
  let f : ℕ → ℝ := fun i ↦ (((j_lo + i : ℕ) : ℝ) - 1 / 2) / k
  set m : ℕ := j_hi + 1 - j_lo
  have hstep_le : ∀ i < m,
      ∫ x in f i..f (i + 1), t x ≤ (1 / (k : ℝ)) * g (((j_lo + i : ℕ) : ℝ) / k) := by
    intro i hi
    have hfi : f i ≤ f (i + 1) := by
      dsimp [f]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
    have hfi1 : f (i + 1) = (((j_lo + i : ℕ) : ℝ) + 1 / 2) / k := by
      dsimp [f]; push_cast; ring
    have hj_mem : j_lo + i ∈ Finset.Icc j_lo j_hi := by
      rw [Finset.mem_Icc]; omega
    have hmono : ∫ x in f i..f (i + 1), t x ≤
        ∫ _x in f i..f (i + 1), g (((j_lo + i : ℕ) : ℝ) / k) := by
      refine intervalIntegral.integral_mono_on hfi (ht_cont.intervalIntegrable _ _)
        intervalIntegrable_const (fun x hx ↦ ?_)
      rw [hfi1] at hx
      exact hpoint (j_lo + i) hj_mem x hx
    have hconst : ∫ _x in f i..f (i + 1), g (((j_lo + i : ℕ) : ℝ) / k) =
        (1 / (k : ℝ)) * g (((j_lo + i : ℕ) : ℝ) / k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hfi1]
      dsimp [f]
      have hwidth : (((j_lo + i : ℕ) : ℝ) + 1 / 2) / k - (((j_lo + i : ℕ) : ℝ) - 1 / 2) / k =
          1 / (k : ℝ) := by ring
      rw [hwidth]
    linarith
  have hsum_zig : ∫ x in f 0..f m, t x ≤
      (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc j_lo j_hi, g ((j : ℝ) / k) := by
    have hadj : ∑ i ∈ Finset.range m, ∫ x in f i..f (i + 1), t x = ∫ x in f 0..f m, t x :=
      intervalIntegral.sum_integral_adjacent_intervals (fun i _ ↦ ht_cont.intervalIntegrable _ _)
    rw [← hadj, Finset.mul_sum]
    have hbij : ∑ i ∈ Finset.range m, (1 / (k : ℝ)) * g (((j_lo + i : ℕ) : ℝ) / k) =
        ∑ j ∈ Finset.Icc j_lo j_hi, (1 / (k : ℝ)) * g ((j : ℝ) / k) := by
      refine Finset.sum_bij (fun i _ ↦ j_lo + i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · omega
      · rw [Finset.mem_Icc] at hj
        exact ⟨j - j_lo, Finset.mem_range.mpr (by omega), by omega⟩
    rw [← hbij]
    exact Finset.sum_le_sum fun i hi ↦ hstep_le i (Finset.mem_range.mp hi)
  -- Restrict the integral to the inscribed triangle base `[x₀ - r, x₀ + r]`
  have hf0 : f 0 = ((j_lo : ℝ) - 1 / 2) / k := by simp [f]
  have hfm : f m = ((j_hi : ℝ) + 1 / 2) / k := by
    have hadd : j_lo + m = j_hi + 1 := by omega
    dsimp [f]; rw [hadd]; push_cast; ring
  have htri_le_zig : ∫ x in (x₀ - r)..(x₀ + r), t x ≤ ∫ x in f 0..f m, t x := by
    have hsplit1 : (∫ x in f 0..(x₀ - r), t x) + ∫ x in (x₀ - r)..(x₀ + r), t x =
        ∫ x in f 0..(x₀ + r), t x :=
      intervalIntegral.integral_add_adjacent_intervals (ht_cont.intervalIntegrable _ _)
        (ht_cont.intervalIntegrable _ _)
    have hsplit2 : (∫ x in f 0..(x₀ + r), t x) + ∫ x in (x₀ + r)..f m, t x =
        ∫ x in f 0..f m, t x :=
      intervalIntegral.integral_add_adjacent_intervals (ht_cont.intervalIntegrable _ _)
        (ht_cont.intervalIntegrable _ _)
    have hnn1 : 0 ≤ ∫ x in f 0..(x₀ - r), t x :=
      intervalIntegral.integral_nonneg (hf0.symm ▸ h_left) (fun x _ ↦ ht_nonneg x)
    have hnn2 : 0 ≤ ∫ x in (x₀ + r)..f m, t x :=
      intervalIntegral.integral_nonneg (hfm.symm ▸ h_right) (fun x _ ↦ ht_nonneg x)
    linarith
  -- Evaluate the exact area of the inscribed isosceles triangle
  have htri_left : ∫ x in (x₀ - r)..x₀, t x = h * r - M * r ^ 2 := by
    have hcongr : ∫ x in (x₀ - r)..x₀, t x = ∫ x in (x₀ - r)..x₀, (h + 2 * M * (x - x₀)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by linarith : x₀ - r ≤ x₀)] at hx
      have habs : |x - x₀| = -(x - x₀) := abs_of_nonpos (by linarith [hx.2])
      have hge : 0 ≤ h - 2 * M * |x - x₀| := by
        rw [habs]
        have hr_eq : 2 * M * r = h := by dsimp [r]; field_simp
        nlinarith [hx.1]
      dsimp [t]; rw [max_eq_right hge, habs]; ring
    rw [hcongr]
    have hF : ∀ x ∈ Set.uIcc (x₀ - r) x₀,
        HasDerivAt (fun u ↦ h * u + M * (u - x₀) ^ 2) (h + 2 * M * (x - x₀)) x := by
      intro x _
      have hd1 : HasDerivAt (fun u ↦ h * u) h x := by
        simpa using (hasDerivAt_id' x).const_mul h
      have hd2 : HasDerivAt (fun u ↦ M * (u - x₀) ^ 2) (2 * M * (x - x₀)) x := by
        have hsq : HasDerivAt (fun u ↦ (u - x₀) ^ 2) (2 * (x - x₀)) x := by
          convert ((hasDerivAt_id' x).sub_const x₀).pow 2 using 1
          ring
        convert hsq.const_mul M using 1; ring
      exact hd1.add hd2
    have hcont : Continuous (fun u ↦ h + 2 * M * (u - x₀)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    ring
  have htri_right : ∫ x in x₀..(x₀ + r), t x = h * r - M * r ^ 2 := by
    have hcongr : ∫ x in x₀..(x₀ + r), t x = ∫ x in x₀..(x₀ + r), (h - 2 * M * (x - x₀)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by linarith : x₀ ≤ x₀ + r)] at hx
      have habs : |x - x₀| = x - x₀ := abs_of_nonneg (by linarith [hx.1])
      have hge : 0 ≤ h - 2 * M * |x - x₀| := by
        rw [habs]
        have hr_eq : 2 * M * r = h := by dsimp [r]; field_simp
        nlinarith [hx.2]
      dsimp [t]; rw [max_eq_right hge, habs]
    rw [hcongr]
    have hF : ∀ x ∈ Set.uIcc x₀ (x₀ + r),
        HasDerivAt (fun u ↦ h * u - M * (u - x₀) ^ 2) (h - 2 * M * (x - x₀)) x := by
      intro x _
      have hd1 : HasDerivAt (fun u ↦ h * u) h x := by
        simpa using (hasDerivAt_id' x).const_mul h
      have hd2 : HasDerivAt (fun u ↦ M * (u - x₀) ^ 2) (2 * M * (x - x₀)) x := by
        have hsq : HasDerivAt (fun u ↦ (u - x₀) ^ 2) (2 * (x - x₀)) x := by
          convert ((hasDerivAt_id' x).sub_const x₀).pow 2 using 1
          ring
        convert hsq.const_mul M using 1; ring
      exact hd1.sub hd2
    have hcont : Continuous (fun u ↦ h - 2 * M * (u - x₀)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    ring
  have htri_val : ∫ x in (x₀ - r)..(x₀ + r), t x = (h / M) * h / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ht_cont.intervalIntegrable _ _)
      (ht_cont.intervalIntegrable _ _), htri_left, htri_right]
    dsimp [r]; field_simp; ring
  have hcombined : (h / M) * h / 2 ≤
      (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc j_lo j_hi, g ((j : ℝ) / k) :=
    htri_val ▸ htri_le_zig.trans hsum_zig
  have hmul := mul_le_mul_of_nonneg_left hcombined hk_pos.le
  have hcancel : (k : ℝ) * ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc j_lo j_hi, g ((j : ℝ) / k)) =
      ∑ j ∈ Finset.Icc j_lo j_hi, g ((j : ℝ) / k) := by
    field_simp
  linarith

/-! ## Section 2: Upper asymptotic bound -/

/-- Upper asymptotic bound for binomial raw moments: for any `ε > 0`, eventually
`𝔼(R^k) ≤ k^k (Ψ + ε)^k`, proved via unimodality of the Stirling weights and uniform
log-asymptotics. -/
theorem binomialRawMoment_upper_asymptote {β : ℝ} (hβ : 0 < β) {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {n : ℕ → ℕ}
    (hn : Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / k) Filter.atTop (nhds β))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      binomialRawMoment (n k) k p ≤ (k : ℝ) ^ k * (optPsi β p + ε) ^ k := by
  set τ₀ : ℝ := optTau β p
  set m : ℝ := min 1 β
  set Ψ : ℝ := optPsi β p
  have hmem : 0 < τ₀ ∧ τ₀ < m := optTau_mem_Ioo hβ hp0 hp1
  have hΨpos : 0 < Ψ := optPsi_pos hβ hp0 hp1
  have hm_pos : 0 < m := lt_min zero_lt_one hβ
  set τ_L : ℝ := τ₀ / 2
  set τ_R : ℝ := (τ₀ + m) / 2
  have hτL_mem : τ_L ∈ Set.Ioo 0 m :=
    ⟨by dsimp [τ_L]; linarith [hmem.1], by dsimp [τ_L]; linarith [hmem.1, hmem.2]⟩
  have hτR_mem : τ_R ∈ Set.Ioo 0 m :=
    ⟨by dsimp [τ_R]; linarith [hmem.1, hmem.2], by dsimp [τ_R]; linarith [hmem.2]⟩
  have hτL_lt_τ₀ : τ_L < τ₀ := by dsimp [τ_L]; linarith [hmem.1]
  have hτ₀_lt_τR : τ₀ < τ_R := by dsimp [τ_R]; linarith [hmem.2]
  set δ : ℝ := min (1 / 4) (min (τ_L / 2) ((m - τ_R) / (2 * m)))
  have hδ0 : 0 < δ := by
    refine lt_min (by norm_num) (lt_min (by linarith [hτL_mem.1]) ?_)
    exact div_pos (by linarith [hτR_mem.2]) (by positivity)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_lt_L : δ < τ_L := by
    have h1 : δ ≤ τ_L / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hτL_mem.1]
  have hR_lt_b : τ_R < (1 - δ) * m := by
    have h1 : δ ≤ (m - τ_R) / (2 * m) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ * m ≤ (m - τ_R) / 2 := by
      have := mul_le_mul_of_nonneg_right h1 hm_pos.le
      have hsimp : (m - τ_R) / (2 * m) * m = (m - τ_R) / 2 := by field_simp
      linarith
    linarith [hτR_mem.2]
  have hgapL : 0 < psiLog β p τ₀ - psiLog β p τ_L :=
    sub_pos.mpr (psiLog_lt_optTau hβ hp0 hp1 hτL_mem.1 hτL_mem.2 (ne_of_lt hτL_lt_τ₀))
  have hgapR : 0 < psiLog β p τ₀ - psiLog β p τ_R :=
    sub_pos.mpr (psiLog_lt_optTau hβ hp0 hp1 hτR_mem.1 hτR_mem.2 (ne_of_gt hτ₀_lt_τR))
  set gap : ℝ := min (psiLog β p τ₀ - psiLog β p τ_L) (psiLog β p τ₀ - psiLog β p τ_R)
  have hgap_pos : 0 < gap := lt_min hgapL hgapR
  have hlog_pos : 0 < Real.log ((Ψ + ε / 2) / Ψ) :=
    Real.log_pos ((one_lt_div hΨpos).mpr (by linarith))
  set η : ℝ := min (gap / 8) (Real.log ((Ψ + ε / 2) / Ψ))
  have hη_pos : 0 < η := lt_min (by positivity) hlog_pos
  have hη_gap : η ≤ gap / 8 := min_le_left _ _
  have hη_exp : Ψ * Real.exp η ≤ Ψ + ε / 2 := by
    have h1 : Real.exp η ≤ (Ψ + ε / 2) / Ψ := by
      calc Real.exp η ≤ Real.exp (Real.log ((Ψ + ε / 2) / Ψ)) :=
            Real.exp_le_exp.mpr (min_le_right _ _)
        _ = (Ψ + ε / 2) / Ψ := Real.exp_log (div_pos (by linarith) hΨpos)
    have := mul_le_mul_of_nonneg_left h1 hΨpos.le
    have hcancel : Ψ * ((Ψ + ε / 2) / Ψ) = Ψ + ε / 2 := by field_simp
    linarith
  have hasym := stirlingWeight_log_asymptotic hβ hp0 hn hδ0 hδ1 hη_pos
  -- Anchor indices `a_k, b_k, c_k` approaching `τ_L, τ₀, τ_R`
  let aSeq : ℕ → ℕ := fun k ↦ Nat.floor (τ_L * k)
  let bSeq : ℕ → ℕ := fun k ↦ Nat.floor (τ₀ * k)
  let cSeq : ℕ → ℕ := fun k ↦ Nat.floor (τ_R * k)
  have ha_tend : Filter.Tendsto (fun k : ℕ ↦ (aSeq k : ℝ) / k) Filter.atTop (nhds τ_L) :=
    natFloor_mul_div_tendsto hτL_mem.1.le
  have hb_tend : Filter.Tendsto (fun k : ℕ ↦ (bSeq k : ℝ) / k) Filter.atTop (nhds τ₀) :=
    natFloor_mul_div_tendsto hmem.1.le
  have hc_tend : Filter.Tendsto (fun k : ℕ ↦ (cSeq k : ℝ) / k) Filter.atTop (nhds τ_R) :=
    natFloor_mul_div_tendsto hτR_mem.1.le
  have hψa_tend : Filter.Tendsto (fun k : ℕ ↦ psiLog β p ((aSeq k : ℝ) / k))
      Filter.atTop (nhds (psiLog β p τ_L)) :=
    ((continuousOn_psiLog β p).continuousAt (isOpen_Ioo.mem_nhds hτL_mem)).tendsto.comp ha_tend
  have hψb_tend : Filter.Tendsto (fun k : ℕ ↦ psiLog β p ((bSeq k : ℝ) / k))
      Filter.atTop (nhds (psiLog β p τ₀)) :=
    ((continuousOn_psiLog β p).continuousAt (isOpen_Ioo.mem_nhds hmem)).tendsto.comp hb_tend
  have hψc_tend : Filter.Tendsto (fun k : ℕ ↦ psiLog β p ((cSeq k : ℝ) / k))
      Filter.atTop (nhds (psiLog β p τ_R)) :=
    ((continuousOn_psiLog β p).continuousAt (isOpen_Ioo.mem_nhds hτR_mem)).tendsto.comp hc_tend
  have hev_a_lo : ∀ᶠ k : ℕ in Filter.atTop, δ < (aSeq k : ℝ) / k :=
    ha_tend.eventually (lt_mem_nhds hδ_lt_L)
  have hev_c_hi : ∀ᶠ k : ℕ in Filter.atTop, (cSeq k : ℝ) / k < (1 - δ) * m :=
    hc_tend.eventually (gt_mem_nhds hR_lt_b)
  have hev_ab : ∀ᶠ k : ℕ in Filter.atTop, (aSeq k : ℝ) / k < (bSeq k : ℝ) / k :=
    ((hb_tend.sub ha_tend).eventually (lt_mem_nhds (sub_pos.mpr hτL_lt_τ₀))).mono
      fun _ hk ↦ by linarith
  have hev_bc : ∀ᶠ k : ℕ in Filter.atTop, (bSeq k : ℝ) / k < (cSeq k : ℝ) / k :=
    ((hc_tend.sub hb_tend).eventually (lt_mem_nhds (sub_pos.mpr hτ₀_lt_τR))).mono
      fun _ hk ↦ by linarith
  have hb_lt_m : (1 - δ) * m < m := by
    have : 0 < δ * m := mul_pos hδ0 hm_pos
    linarith
  have hev_nk : ∀ᶠ k : ℕ in Filter.atTop, (1 - δ) * m < (n k : ℝ) / k :=
    hn.eventually (lt_mem_nhds (lt_of_lt_of_le hb_lt_m (min_le_right 1 β)))
  have hev_ψa : ∀ᶠ k : ℕ in Filter.atTop,
      psiLog β p ((aSeq k : ℝ) / k) < psiLog β p τ_L + gap / 4 :=
    hψa_tend.eventually (gt_mem_nhds (by linarith))
  have hev_ψb : ∀ᶠ k : ℕ in Filter.atTop,
      psiLog β p τ₀ - gap / 4 < psiLog β p ((bSeq k : ℝ) / k) :=
    hψb_tend.eventually (lt_mem_nhds (by linarith))
  have hev_ψc : ∀ᶠ k : ℕ in Filter.atTop,
      psiLog β p ((cSeq k : ℝ) / k) < psiLog β p τ_R + gap / 4 :=
    hψc_tend.eventually (gt_mem_nhds (by linarith))
  have hr_gt : 1 < (Ψ + ε) / (Ψ + ε / 2) := (one_lt_div (by linarith)).mpr (by linarith)
  have hev_kpow := eventually_natCast_le_pow hr_gt
  have hev_k1 : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k ∧ (1 : ℝ) ≤ δ * k := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (1 / δ) + 1, fun k hk ↦ ⟨by omega, ?_⟩⟩
    have h1 : 1 / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / δ) ≤ k))
    have hmul := mul_le_mul_of_nonneg_left h1 hδ0.le
    have hcancel : δ * (1 / δ) = 1 := by field_simp
    linarith
  filter_upwards [hasym, hev_a_lo, hev_c_hi, hev_ab, hev_bc, hev_nk, hev_ψa, hev_ψb, hev_ψc,
    hev_kpow, hev_k1] with k hWk ha_lo hc_hi hab hbc hnk hψa hψb hψc hkpow ⟨hk1, hδk1⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ha_ge : δ * k ≤ (aSeq k : ℝ) := by
    have := (lt_div_iff₀ hk_pos).mp ha_lo; linarith
  have hc_le : (cSeq k : ℝ) ≤ (1 - δ) * m * k := by
    have := (div_lt_iff₀ hk_pos).mp hc_hi; linarith
  have ha1 : 1 ≤ aSeq k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ aSeq k)
  have hab_nat : aSeq k < bSeq k := by
    have : (aSeq k : ℝ) < (bSeq k : ℝ) := by
      have := mul_lt_mul_of_pos_right hab hk_pos
      field_simp at this; exact this
    exact_mod_cast this
  have hbc_nat : bSeq k < cSeq k := by
    have : (bSeq k : ℝ) < (cSeq k : ℝ) := by
      have := mul_lt_mul_of_pos_right hbc hk_pos
      field_simp at this; exact this
    exact_mod_cast this
  have hc_le_k : cSeq k ≤ k := by
    have h1 : (1 - δ) * m ≤ 1 := hb_lt_m.le.trans (min_le_left 1 β)
    have h2 : (1 - δ) * m * k ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right h1 hk_pos.le
    exact_mod_cast (by linarith : (cSeq k : ℝ) ≤ k)
  have hc_le_n : cSeq k ≤ n k := by
    have h1 : (1 - δ) * m * k < (n k : ℝ) := (lt_div_iff₀ hk_pos).mp hnk
    exact_mod_cast (by linarith : (cSeq k : ℝ) ≤ n k)
  have hc_le_min : cSeq k ≤ min k (n k) := le_min hc_le_k hc_le_n
  have hn1 : 1 ≤ n k := by omega
  -- Verify strict interior peak `w(a_k) < w(b_k)` and `w(c_k) < w(b_k)`
  have hWa_pos : 0 < stirlingWeight k (n k) (p : ℝ) (aSeq k) :=
    stirlingWeight_pos ha1 (by omega) (by omega) hp0
  have hWb_pos : 0 < stirlingWeight k (n k) (p : ℝ) (bSeq k) :=
    stirlingWeight_pos (by omega) (by omega) (by omega) hp0
  have hWc_pos : 0 < stirlingWeight k (n k) (p : ℝ) (cSeq k) :=
    stirlingWeight_pos (by omega) (by omega) (by omega) hp0
  have hlog_a := (abs_le.mp (hWk (aSeq k) ha_ge (by
    have : (aSeq k : ℝ) ≤ (cSeq k : ℝ) := by exact_mod_cast (by omega : aSeq k ≤ cSeq k)
    linarith))).2
  have hlog_b := (abs_le.mp (hWk (bSeq k) (by
    have : (aSeq k : ℝ) ≤ (bSeq k : ℝ) := by exact_mod_cast (by omega : aSeq k ≤ bSeq k)
    linarith) (by
    have : (bSeq k : ℝ) ≤ (cSeq k : ℝ) := by exact_mod_cast (by omega : bSeq k ≤ cSeq k)
    linarith))).1
  have hlog_c := (abs_le.mp (hWk (cSeq k) (by
    have : (aSeq k : ℝ) ≤ (cSeq k : ℝ) := by exact_mod_cast (by omega : aSeq k ≤ cSeq k)
    linarith) hc_le)).2
  have hleft_lt : stirlingWeight k (n k) (p : ℝ) (aSeq k) <
      stirlingWeight k (n k) (p : ℝ) (bSeq k) := by
    rw [← Real.log_lt_log_iff hWa_pos hWb_pos]
    have hgap1 : gap ≤ psiLog β p τ₀ - psiLog β p τ_L := min_le_left _ _
    have hdiff : psiLog β p ((aSeq k : ℝ) / k) + η < psiLog β p ((bSeq k : ℝ) / k) - η := by
      linarith only [hψa, hψb, hgap1, hη_gap, hgap_pos]
    have hmul := mul_lt_mul_of_pos_right hdiff hk_pos
    linarith only [hlog_a, hlog_b, hmul]
  have hright_lt : stirlingWeight k (n k) (p : ℝ) (cSeq k) <
      stirlingWeight k (n k) (p : ℝ) (bSeq k) := by
    rw [← Real.log_lt_log_iff hWc_pos hWb_pos]
    have hgap2 : gap ≤ psiLog β p τ₀ - psiLog β p τ_R := min_le_right _ _
    have hdiff : psiLog β p ((cSeq k : ℝ) / k) + η < psiLog β p ((bSeq k : ℝ) / k) - η := by
      linarith only [hψc, hψb, hgap2, hη_gap, hgap_pos]
    have hmul := mul_lt_mul_of_pos_right hdiff hk_pos
    linarith only [hlog_c, hlog_b, hmul]
  -- Bound every interior weight `w(j)` for `j ∈ [a_k, c_k]`
  have hint_bound : ∀ j : ℕ, aSeq k ≤ j → j ≤ cSeq k →
      stirlingWeight k (n k) (p : ℝ) j ≤ (k : ℝ) ^ k * (Ψ + ε / 2) ^ k := by
    intro j hj_lo hj_hi
    have hj_ge : δ * k ≤ (j : ℝ) := ha_ge.trans (by exact_mod_cast hj_lo)
    have hj_le : (j : ℝ) ≤ (1 - δ) * m * k :=
      (by exact_mod_cast hj_hi : (j : ℝ) ≤ cSeq k).trans hc_le
    have hWj_pos : 0 < stirlingWeight k (n k) (p : ℝ) j :=
      stirlingWeight_pos (by omega) (by omega) (by omega) hp0
    have hlog_j := (abs_le.mp (hWk j hj_ge hj_le)).2
    have hτj0 : 0 < (j : ℝ) / k := div_pos (by exact_mod_cast (by omega : 0 < j)) hk_pos
    have hτj_lt : (j : ℝ) / k < m := by
      rw [div_lt_iff₀ hk_pos]
      exact lt_of_le_of_lt hj_le (mul_lt_mul_of_pos_right hb_lt_m hk_pos)
    have hψ_le : psiLog β p ((j : ℝ) / k) ≤ psiLog β p τ₀ :=
      psiLog_le_optTau hβ hp0 hp1 hτj0 hτj_lt
    have hexp_le : stirlingWeight k (n k) (p : ℝ) j ≤
        Real.exp ((k : ℝ) * Real.log k + (psiLog β p τ₀ + η) * k) := by
      rw [← Real.log_le_iff_le_exp hWj_pos]
      have hmul := mul_le_mul_of_nonneg_right hψ_le hk_pos.le
      linarith only [hlog_j, hmul]
    have hexp_eq : Real.exp ((k : ℝ) * Real.log k + (psiLog β p τ₀ + η) * k) =
        (k : ℝ) ^ k * (Ψ * Real.exp η) ^ k := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hk_pos,
        show (psiLog β p τ₀ + η) * k = (k : ℝ) * (psiLog β p τ₀ + η) by ring,
        Real.exp_nat_mul, Real.exp_add, exp_psiLog_optTau_eq_optPsi hβ hp0 hp1]
    rw [hexp_eq] at hexp_le
    exact hexp_le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hη_exp k) (by positivity))
  -- Apply unimodality to bound all summands, then absorb `min k (n k) ≤ k`
  have hall_bound : ∀ j ∈ Finset.Icc 1 (min k (n k)),
      stirlingWeight k (n k) (p : ℝ) j ≤ (k : ℝ) ^ k * (Ψ + ε / 2) ^ k := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨mIdx, hm_lo, hm_hi, hle⟩ :=
      stirlingWeight_le_max_interior_of_local_peak hk1 hn1 hp0 ha1 hab_nat hbc_nat hc_le_min
        hleft_lt hright_lt j hj.1 hj.2
    exact hle.trans (hint_bound mIdx hm_lo hm_hi)
  rw [binomialRawMoment_eq_sum_stirlingWeight hk1 (n k) p]
  have hcard : ((Finset.Icc 1 (min k (n k))).card : ℝ) ≤ (k : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : min k (n k) + 1 - 1 ≤ k)
  have hsum_le : ∑ j ∈ Finset.Icc 1 (min k (n k)), stirlingWeight k (n k) (p : ℝ) j ≤
      (k : ℝ) * ((k : ℝ) ^ k * (Ψ + ε / 2) ^ k) := by
    calc ∑ j ∈ Finset.Icc 1 (min k (n k)), stirlingWeight k (n k) (p : ℝ) j
        ≤ ∑ _j ∈ Finset.Icc 1 (min k (n k)), (k : ℝ) ^ k * (Ψ + ε / 2) ^ k :=
          Finset.sum_le_sum hall_bound
      _ = ((Finset.Icc 1 (min k (n k))).card : ℝ) * ((k : ℝ) ^ k * (Ψ + ε / 2) ^ k) := by
          simp
      _ ≤ (k : ℝ) * ((k : ℝ) ^ k * (Ψ + ε / 2) ^ k) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have habsorb : (k : ℝ) * (Ψ + ε / 2) ^ k ≤ (Ψ + ε) ^ k := by
    have hmul := mul_le_mul_of_nonneg_right hkpow (pow_nonneg (by linarith : 0 ≤ Ψ + ε / 2) k)
    have hsimp : ((Ψ + ε) / (Ψ + ε / 2)) ^ k * (Ψ + ε / 2) ^ k = (Ψ + ε) ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k (by linarith : Ψ + ε / 2 ≠ 0))]
    linarith
  calc ∑ j ∈ Finset.Icc 1 (min k (n k)), stirlingWeight k (n k) (p : ℝ) j
      ≤ (k : ℝ) * ((k : ℝ) ^ k * (Ψ + ε / 2) ^ k) := hsum_le
    _ = (k : ℝ) ^ k * ((k : ℝ) * (Ψ + ε / 2) ^ k) := by ring
    _ ≤ (k : ℝ) ^ k * (Ψ + ε) ^ k := mul_le_mul_of_nonneg_left habsorb (by positivity)

/-! ## Section 3: Lower asymptotic bound via the ziggurat construction -/

private lemma psiExp_floor_pow_ge {β p η : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (1 - η) * (optPsi β p) ^ k ≤ (psiExp β p ((Nat.floor (optTau β p * k) : ℝ) / k)) ^ k := by
  set τ₀ : ℝ := optTau β p
  set m : ℝ := min 1 β
  set Ψ : ℝ := optPsi β p
  have hmem := optTau_mem_Ioo hβ hp0 hp1
  have hΨpos : 0 < Ψ := optPsi_pos hβ hp0 hp1
  let D : ℝ → ℝ := fun τ ↦
    psiExp β p τ * (saddleChi τ + Real.log (saddleChi τ) + Real.log (β - τ) + Real.log p)
  have hD_cont : ContinuousAt D τ₀ := by
    have hτ1 : τ₀ < 1 := lt_of_lt_of_le hmem.2 (min_le_left _ _)
    have hτβ : τ₀ < β := lt_of_lt_of_le hmem.2 (min_le_right _ _)
    have hc_psi : ContinuousAt (psiExp β p) τ₀ := (hasDerivAt_psiExp hmem.1 hmem.2).continuousAt
    have hc_χ : ContinuousAt saddleChi τ₀ := (differentiableAt_saddleChi hmem.1 hτ1).continuousAt
    have hc_logχ : ContinuousAt (fun t ↦ Real.log (saddleChi t)) τ₀ :=
      (Real.continuousAt_log (saddleChi_pos hmem.1 hτ1).ne').comp hc_χ
    have hc_logβ : ContinuousAt (fun t ↦ Real.log (β - t)) τ₀ :=
      (Real.continuousAt_log (sub_pos.mpr hτβ).ne').comp (continuousAt_const.sub continuousAt_id)
    exact hc_psi.mul (((hc_χ.add hc_logχ).add hc_logβ).add continuousAt_const)
  have hD_zero : D τ₀ = 0 := by
    dsimp [D]; rw [psiLogDeriv_optTau hβ hp0 hp1, mul_zero]
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hD_cont (η * Ψ) (mul_pos hη hΨpos)
  set r : ℝ := min (r₁ / 2) (min (τ₀ / 2) ((m - τ₀) / 2))
  have hr_pos : 0 < r :=
    lt_min (by positivity) (lt_min (by linarith [hmem.1]) (by linarith [hmem.2]))
  have hsub_oo : Set.Icc (τ₀ - r) (τ₀ + r) ⊆ Set.Ioo 0 m := by
    intro τ hτ
    have h1 : r ≤ τ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : r ≤ (m - τ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hτ.1, hmem.1], by linarith [hτ.2, hmem.2]⟩
  have hderiv_le : ∀ τ ∈ Set.Ioo (τ₀ - r) (τ₀ + r), |deriv (psiExp β p) τ| ≤ η * Ψ := by
    intro τ hτ
    have hτ_mem : τ ∈ Set.Ioo 0 m := hsub_oo ⟨hτ.1.le, hτ.2.le⟩
    have hd : deriv (psiExp β p) τ = D τ := (hasDerivAt_psiExp hτ_mem.1 hτ_mem.2).deriv
    rw [hd]
    have hdist : dist τ τ₀ < r₁ := by
      rw [Real.dist_eq, abs_lt]
      have : r ≤ r₁ / 2 := min_le_left _ _
      constructor <;> linarith [hτ.1, hτ.2]
    have hclose := hr₁ hdist
    rw [Real.dist_eq, hD_zero, sub_zero] at hclose
    exact hclose.le
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (1 / r) + 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set τk : ℝ := (Nat.floor (τ₀ * k) : ℝ) / k
  have h1k_le_r : 1 / (k : ℝ) ≤ r := by
    rw [div_le_iff₀ hk_pos]
    have hceil : 1 / r ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / r) ≤ k))
    have hmul := mul_le_mul_of_nonneg_left hceil hr_pos.le
    have hcancel : r * (1 / r) = 1 := by field_simp
    linarith
  have hτk_dist : |τk - τ₀| ≤ 1 / (k : ℝ) := by
    have hlo : τ₀ * k - 1 < (Nat.floor (τ₀ * k) : ℝ) := Nat.sub_one_lt_floor (τ₀ * k)
    have hhi : (Nat.floor (τ₀ * k) : ℝ) ≤ τ₀ * k := Nat.floor_le (mul_nonneg hmem.1.le hk_pos.le)
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, show -(1 / (k : ℝ)) + τ₀ = (τ₀ * k - 1) / k by field_simp; ring]
      exact (div_lt_div_of_pos_right hlo hk_pos).le
    · have : τk ≤ τ₀ := (div_le_iff₀ hk_pos).mpr hhi
      linarith [one_div_pos.mpr hk_pos]
  have hτk_mem : τk ∈ Set.Icc (τ₀ - r) (τ₀ + r) := by
    have := abs_le.mp (hτk_dist.trans h1k_le_r)
    exact ⟨by linarith, by linarith⟩
  have hτ₀_mem : τ₀ ∈ Set.Icc (τ₀ - r) (τ₀ + r) := ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn (psiExp β p) (Set.Icc (τ₀ - r) (τ₀ + r)) :=
    (continuousOn_psiExp β p).mono hsub_oo
  have hdiff : DifferentiableOn ℝ (psiExp β p) (Set.Ioo (τ₀ - r) (τ₀ + r)) :=
    fun τ hτ ↦
      (hasDerivAt_psiExp (hsub_oo ⟨hτ.1.le, hτ.2.le⟩).1
        (hsub_oo ⟨hτ.1.le, hτ.2.le⟩).2).differentiableAt.differentiableWithinAt
  have hlip := abs_sub_le_of_deriv_le hcont hdiff hderiv_le hτk_mem hτ₀_mem
  rw [psiExp_optTau_eq_optPsi hβ hp0 hp1] at hlip
  have hge_val : Ψ * (1 - η / k) ≤ psiExp β p τk := by
    have h1 : |psiExp β p τk - Ψ| ≤ η * Ψ * (1 / (k : ℝ)) :=
      hlip.trans (mul_le_mul_of_nonneg_left hτk_dist (mul_nonneg hη.le hΨpos.le))
    have h2 := (abs_le.mp h1).1
    have h3 : η * Ψ * (1 / (k : ℝ)) = Ψ * (η / k) := by ring
    linarith
  have hηk_le : η / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have hbern : 1 - η ≤ (1 - η / (k : ℝ)) ^ k := by
    have h := one_add_mul_le_pow (a := -(η / (k : ℝ))) (by linarith) k
    have hl : 1 + (k : ℝ) * (-(η / (k : ℝ))) = 1 - η := by field_simp; ring
    have hr : 1 + -(η / (k : ℝ)) = 1 - η / (k : ℝ) := by ring
    rwa [hl, hr] at h
  have hbase_nn : 0 ≤ Ψ * (1 - η / (k : ℝ)) := mul_nonneg hΨpos.le (by linarith)
  calc (1 - η) * Ψ ^ k ≤ (1 - η / (k : ℝ)) ^ k * Ψ ^ k :=
        mul_le_mul_of_nonneg_right hbern (pow_nonneg hΨpos.le k)
    _ = (Ψ * (1 - η / (k : ℝ))) ^ k := by rw [mul_pow, mul_comm]
    _ ≤ (psiExp β p τk) ^ k := pow_le_pow_left₀ hbase_nn hge_val k

/-- Lower asymptotic bound for binomial raw moments: for any `0 < ε ≤ optPsi β p`, eventually
`k^k (Ψ - ε)^k ≤ 𝔼(R^k)`, proved via uniform log-asymptotics and the ziggurat lower bound. -/
theorem binomialRawMoment_lower_asymptote {β : ℝ} (hβ : 0 < β) {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {n : ℕ → ℕ}
    (hn : Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / k) Filter.atTop (nhds β))
    {ε : ℝ} (hε : 0 < ε) (hεΨ : ε ≤ optPsi β p) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (k : ℝ) ^ k * (optPsi β p - ε) ^ k ≤ binomialRawMoment (n k) k p := by
  set Ψ : ℝ := optPsi β p
  rcases eq_or_lt_of_le hεΨ with hε_eq | hε_lt
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [hε_eq, sub_self, zero_pow (by omega), mul_zero,
      binomialRawMoment_eq_sum_stirlingWeight hk (n k) p]
    exact Finset.sum_nonneg fun j _ ↦ stirlingWeight_nonneg hp0.le
  set τ₀ : ℝ := optTau β p
  set m : ℝ := min 1 β
  have hmem := optTau_mem_Ioo hβ hp0 hp1
  have hΨpos : 0 < Ψ := optPsi_pos hβ hp0 hp1
  have hm_pos : 0 < m := lt_min zero_lt_one hβ
  set δ : ℝ := min (1 / 4) (min (τ₀ / 2) ((m - τ₀) / (2 * m)))
  have hδ0 : 0 < δ :=
    lt_min (by norm_num)
      (lt_min (by linarith [hmem.1]) (div_pos (by linarith [hmem.2]) (by positivity)))
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set b_int : ℝ := (1 - δ) * m
  have hδ_lt_τ₀ : δ < τ₀ := by
    have : δ ≤ τ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hmem.1]
  have hτ₀_lt_b : τ₀ < b_int := by
    have h1 : δ ≤ (m - τ₀) / (2 * m) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ * m ≤ (m - τ₀) / 2 := by
      have := mul_le_mul_of_nonneg_right h1 hm_pos.le
      have hsimp : (m - τ₀) / (2 * m) * m = (m - τ₀) / 2 := by field_simp
      linarith
    dsimp [b_int]; linarith [hmem.2]
  have hb_pos : 0 < b_int := lt_trans hmem.1 hτ₀_lt_b
  have hb_lt_m : b_int < m := by dsimp [b_int]; nlinarith
  have hsub_oo : Set.Icc δ b_int ⊆ Set.Ioo 0 m :=
    fun τ hτ ↦ ⟨lt_of_lt_of_le hδ0 hτ.1, lt_of_le_of_lt hτ.2 hb_lt_m⟩
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := exists_deriv_psiExp_bound (p := (p : ℝ)) hβ hδ0
    (lt_trans hδ_lt_τ₀ hτ₀_lt_b)
  set η₁ : ℝ := Real.log (Ψ / (Ψ - ε / 2))
  have hΨ_half_pos : 0 < Ψ - ε / 2 := by linarith
  have hη₁_pos : 0 < η₁ := Real.log_pos ((one_lt_div hΨ_half_pos).mpr (by linarith))
  have hexp_neg_η₁ : Ψ * Real.exp (-η₁) = Ψ - ε / 2 := by
    rw [Real.exp_neg, Real.exp_log (div_pos hΨpos hΨ_half_pos)]
    field_simp
  have hasym := stirlingWeight_log_asymptotic hβ hp0 hn hδ0 hδ1 hη₁_pos
  have hpeak := psiExp_floor_pow_ge hβ hp0 hp1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  -- Index endpoints `j_lo, j₀, j_hi`
  let jLo : ℕ → ℕ := fun k ↦ Nat.ceil (δ * k)
  let jHi : ℕ → ℕ := fun k ↦ Nat.floor (b_int * k)
  let jMid : ℕ → ℕ := fun k ↦ Nat.floor (τ₀ * k)
  have hjLo_tend : Filter.Tendsto (fun k : ℕ ↦ (jLo k : ℝ) / k) Filter.atTop (nhds δ) :=
    natCeil_mul_div_tendsto hδ0.le
  have hjHi_tend : Filter.Tendsto (fun k : ℕ ↦ (jHi k : ℝ) / k) Filter.atTop (nhds b_int) :=
    natFloor_mul_div_tendsto hb_pos.le
  have hjMid_tend : Filter.Tendsto (fun k : ℕ ↦ (jMid k : ℝ) / k) Filter.atTop (nhds τ₀) :=
    natFloor_mul_div_tendsto hmem.1.le
  have hev_lo_mid : ∀ᶠ k : ℕ in Filter.atTop, (jLo k : ℝ) / k < (jMid k : ℝ) / k :=
    ((hjMid_tend.sub hjLo_tend).eventually (lt_mem_nhds (sub_pos.mpr hδ_lt_τ₀))).mono
      fun k hk ↦ by linarith
  have hev_mid_hi : ∀ᶠ k : ℕ in Filter.atTop, (jMid k : ℝ) / k < (jHi k : ℝ) / k :=
    ((hjHi_tend.sub hjMid_tend).eventually (lt_mem_nhds (sub_pos.mpr hτ₀_lt_b))).mono
      fun k hk ↦ by linarith
  have hev_nk : ∀ᶠ k : ℕ in Filter.atTop, b_int < (n k : ℝ) / k :=
    hn.eventually (lt_mem_nhds (lt_of_lt_of_le hb_lt_m (min_le_right 1 β)))
  -- Triangle base eventually fits inside the ziggurat support
  have hev_tri_left : ∀ᶠ k : ℕ in Filter.atTop,
      ((jLo k : ℝ) - 1 / 2) / k ≤ (jMid k : ℝ) / k - Ψ / (2 * Δ * k) := by
    have ht1 : Filter.Tendsto (fun k : ℕ ↦ ((jLo k : ℝ) - 1 / 2) / k) Filter.atTop (nhds δ) := by
      have hsub : Filter.Tendsto (fun k : ℕ ↦ (jLo k : ℝ) / k - (1 / 2) / (k : ℝ))
          Filter.atTop (nhds (δ - 0)) :=
        hjLo_tend.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa [sub_div] using hsub
    have ht2 : Filter.Tendsto (fun k : ℕ ↦ (jMid k : ℝ) / k - Ψ / (2 * Δ * k))
        Filter.atTop (nhds τ₀) := by
      have hdiv : Filter.Tendsto (fun k : ℕ ↦ (Ψ / (2 * Δ)) / (k : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsub := hjMid_tend.sub hdiv
      rw [sub_zero] at hsub
      exact hsub.congr fun k ↦ by ring
    exact ((ht2.sub ht1).eventually (lt_mem_nhds (sub_pos.mpr hδ_lt_τ₀))).mono
      fun k hk ↦ by linarith
  have hev_tri_right : ∀ᶠ k : ℕ in Filter.atTop,
      (jMid k : ℝ) / k + Ψ / (2 * Δ * k) ≤ ((jHi k : ℝ) + 1 / 2) / k := by
    have ht1 : Filter.Tendsto (fun k : ℕ ↦ (jMid k : ℝ) / k + Ψ / (2 * Δ * k))
        Filter.atTop (nhds τ₀) := by
      have hdiv : Filter.Tendsto (fun k : ℕ ↦ (Ψ / (2 * Δ)) / (k : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hadd := hjMid_tend.add hdiv
      rw [add_zero] at hadd
      exact hadd.congr fun k ↦ by ring
    have ht2 : Filter.Tendsto (fun k : ℕ ↦ ((jHi k : ℝ) + 1 / 2) / k)
        Filter.atTop (nhds b_int) := by
      have hadd : Filter.Tendsto (fun k : ℕ ↦ (jHi k : ℝ) / k + (1 / 2) / (k : ℝ))
          Filter.atTop (nhds (b_int + 0)) :=
        hjHi_tend.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa [add_div] using hadd
    exact ((ht2.sub ht1).eventually (lt_mem_nhds (sub_pos.mpr hτ₀_lt_b))).mono
      fun k hk ↦ by linarith
  -- Constant factor `C = Ψ / (8 * Δ)` eventually dominates `((Ψ - ε) / (Ψ - ε / 2))^k`
  set C : ℝ := Ψ / (8 * Δ)
  have hC_pos : 0 < C := div_pos hΨpos (by positivity)
  have hratio_lt : (Ψ - ε) / (Ψ - ε / 2) < 1 := (div_lt_one hΨ_half_pos).mpr (by linarith)
  have hratio_nn : 0 ≤ (Ψ - ε) / (Ψ - ε / 2) := div_nonneg (by linarith) hΨ_half_pos.le
  have hev_ratio : ∀ᶠ k : ℕ in Filter.atTop, ((Ψ - ε) / (Ψ - ε / 2)) ^ k ≤ C := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
    exact (ht.eventually (gt_mem_nhds hC_pos)).mono fun _ h ↦ h.le
  have hev_k1 : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k ∧ (1 : ℝ) ≤ δ * k := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (1 / δ) + 1, fun k hk ↦ ⟨by omega, ?_⟩⟩
    have h1 : 1 / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / δ) ≤ k))
    have hmul := mul_le_mul_of_nonneg_left h1 hδ0.le
    have hcancel : δ * (1 / δ) = 1 := by field_simp
    linarith
  filter_upwards [hasym, hpeak, hev_lo_mid, hev_mid_hi, hev_nk, hev_tri_left, hev_tri_right,
    hev_ratio, hev_k1] with k hWk hpk hlm hmh hnk htl htr hrat ⟨hk1, hδk1⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hjLo_ge : δ * k ≤ (jLo k : ℝ) := Nat.le_ceil (δ * k)
  have hjHi_le : (jHi k : ℝ) ≤ b_int * k := Nat.floor_le (mul_nonneg hb_pos.le hk_pos.le)
  have hjLo1 : 1 ≤ jLo k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ jLo k)
  have hjLo_mid : jLo k ≤ jMid k := by
    have : (jLo k : ℝ) < (jMid k : ℝ) := by
      have := mul_lt_mul_of_pos_right hlm hk_pos; field_simp at this; exact this
    exact_mod_cast this.le
  have hjMid_hi : jMid k ≤ jHi k := by
    have : (jMid k : ℝ) < (jHi k : ℝ) := by
      have := mul_lt_mul_of_pos_right hmh hk_pos; field_simp at this; exact this
    exact_mod_cast this.le
  have hjHi_le_k : jHi k ≤ k := by
    have hb1 : b_int ≤ 1 := hb_lt_m.le.trans (min_le_left 1 β)
    have hmul : b_int * k ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right hb1 hk_pos.le
    exact_mod_cast (by linarith : (jHi k : ℝ) ≤ k)
  have hjHi_le_n : jHi k ≤ n k := by
    have h1 : b_int * k < (n k : ℝ) := (lt_div_iff₀ hk_pos).mp hnk
    exact_mod_cast (by linarith : (jHi k : ℝ) ≤ n k)
  have hsub_fin : Finset.Icc (jLo k) (jHi k) ⊆ Finset.Icc 1 (min k (n k)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  -- Lower bound each Stirling weight on `[jLo k, jHi k]`
  have hsum_step :
      (k : ℝ) ^ k * (Real.exp (-η₁)) ^ k *
          ∑ j ∈ Finset.Icc (jLo k) (jHi k), (psiExp β p ((j : ℝ) / k)) ^ k ≤
        binomialRawMoment (n k) k p := by
    rw [binomialRawMoment_eq_sum_stirlingWeight hk1 (n k) p, Finset.mul_sum]
    have hsub_sum :
        ∑ j ∈ Finset.Icc (jLo k) (jHi k), stirlingWeight k (n k) (p : ℝ) j ≤
          ∑ j ∈ Finset.Icc 1 (min k (n k)), stirlingWeight k (n k) (p : ℝ) j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_fin
        (fun j _ _ ↦ stirlingWeight_nonneg hp0.le)
    refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) hsub_sum
    rw [Finset.mem_Icc] at hj
    have hj_ge : δ * k ≤ (j : ℝ) := hjLo_ge.trans (by exact_mod_cast hj.1)
    have hj_le : (j : ℝ) ≤ b_int * k := (by exact_mod_cast hj.2 : (j : ℝ) ≤ jHi k).trans hjHi_le
    have hWj_pos : 0 < stirlingWeight k (n k) (p : ℝ) j :=
      stirlingWeight_pos (by omega) (by omega) (by omega) hp0
    have hlog_lo := (abs_le.mp (hWk j hj_ge hj_le)).1
    have hexp_ge : Real.exp ((k : ℝ) * Real.log k + (psiLog β p ((j : ℝ) / k) - η₁) * k) ≤
        stirlingWeight k (n k) (p : ℝ) j := by
      rw [← Real.le_log_iff_exp_le hWj_pos]
      linarith
    have hexp_eq : Real.exp ((k : ℝ) * Real.log k + (psiLog β p ((j : ℝ) / k) - η₁) * k) =
        (k : ℝ) ^ k * (Real.exp (-η₁)) ^ k * (psiExp β p ((j : ℝ) / k)) ^ k := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hk_pos,
        show (psiLog β p ((j : ℝ) / k) - η₁) * k =
          (k : ℝ) * (psiLog β p ((j : ℝ) / k) + (-η₁)) by ring,
        Real.exp_nat_mul, Real.exp_add, mul_pow, psiExp_def]
      ring
    rwa [hexp_eq] at hexp_ge
  -- Apply the geometric ziggurat lower bound to `g_k τ = (psiExp β p τ)^k`
  let gk : ℝ → ℝ := fun τ ↦ (psiExp β p τ) ^ k
  set Mk : ℝ := (k : ℝ) * Ψ ^ (k - 1) * Δ
  have hMk_pos : 0 < Mk := by positivity
  have hgk_cont : ContinuousOn gk (Set.Icc δ b_int) :=
    ((continuousOn_psiExp β p).mono hsub_oo).pow k
  have hgk_diff : DifferentiableOn ℝ gk (Set.Ioo δ b_int) := fun τ hτ ↦
    ((hasDerivAt_psiExp (hsub_oo ⟨hτ.1.le, hτ.2.le⟩).1
      (hsub_oo ⟨hτ.1.le, hτ.2.le⟩).2).pow k).differentiableAt.differentiableWithinAt
  have hgk_nn : ∀ τ ∈ Set.Icc δ b_int, 0 ≤ gk τ := fun τ _ ↦ by
    dsimp [gk]; rw [psiExp_def]; positivity
  have hgk_deriv : ∀ τ ∈ Set.Ioo δ b_int, |deriv gk τ| ≤ Mk := by
    intro τ hτ
    have hτ_mem := hsub_oo ⟨hτ.1.le, hτ.2.le⟩
    have hd_psi := hasDerivAt_psiExp (p := (p : ℝ)) hτ_mem.1 hτ_mem.2
    have hd_pow := hd_psi.pow k
    have hder : deriv gk τ = (k : ℝ) * (psiExp β p τ) ^ (k - 1) * deriv (psiExp β p) τ := by
      change deriv (psiExp β (p : ℝ) ^ k) τ = _
      rw [hd_pow.deriv, hd_psi.deriv]
    rw [hder, abs_mul, abs_mul, abs_of_pos hk_pos]
    have hpsi_pos : 0 < psiExp β p τ := by rw [psiExp_def]; exact Real.exp_pos _
    have hpsi_le : psiExp β p τ ≤ Ψ := by
      dsimp only [Ψ]
      rw [← psiExp_optTau_eq_optPsi hβ hp0 hp1]
      exact psiExp_le_optTau hβ hp0 hp1 hτ_mem.1 hτ_mem.2
    have hpow_le : |(psiExp β p τ) ^ (k - 1)| ≤ Ψ ^ (k - 1) := by
      rw [abs_of_pos (pow_pos hpsi_pos _)]
      exact pow_le_pow_left₀ hpsi_pos.le hpsi_le _
    have hΔ_le : |deriv (psiExp β p) τ| ≤ Δ := hΔ τ ⟨hτ.1.le, hτ.2.le⟩
    calc (k : ℝ) * |(psiExp β p τ) ^ (k - 1)| * |deriv (psiExp β p) τ|
        ≤ (k : ℝ) * Ψ ^ (k - 1) * Δ := by gcongr
      _ = Mk := rfl
  set hk_val : ℝ := gk ((jMid k : ℝ) / k)
  have hhk_pos : 0 < hk_val := by dsimp [hk_val, gk]; rw [psiExp_def]; positivity
  have hhk_le : hk_val ≤ Ψ ^ k := by
    have hjMid_mem : (jMid k : ℝ) / k ∈ Set.Ioo 0 m :=
      hsub_oo ⟨(le_div_iff₀ hk_pos).mpr (hjLo_ge.trans (by exact_mod_cast hjLo_mid)),
        (div_le_iff₀ hk_pos).mpr
          ((by exact_mod_cast hjMid_hi : (jMid k : ℝ) ≤ jHi k).trans hjHi_le)⟩
    have hle : psiExp β p ((jMid k : ℝ) / k) ≤ Ψ := by
      dsimp only [Ψ]
      rw [← psiExp_optTau_eq_optPsi hβ hp0 hp1]
      exact psiExp_le_optTau hβ hp0 hp1 hjMid_mem.1 hjMid_mem.2
    have hnn : 0 ≤ psiExp β p ((jMid k : ℝ) / k) := by rw [psiExp_def]; exact (Real.exp_pos _).le
    exact pow_le_pow_left₀ hnn hle k
  have hbase_le : hk_val / (2 * Mk) ≤ Ψ / (2 * Δ * k) := by
    have hpow_eq : Ψ ^ k = Ψ * Ψ ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    calc hk_val / (2 * Mk) ≤ Ψ ^ k / (2 * Mk) := div_le_div_of_nonneg_right hhk_le (by positivity)
      _ = Ψ / (2 * Δ * k) := by
          dsimp [Mk]; rw [hpow_eq]
          have hΨne : Ψ ^ (k - 1) ≠ 0 := pow_ne_zero _ hΨpos.ne'
          field_simp
  have hzig := ziggurat_sum_ge_triangle hk1 hjLo_mid hjMid_hi hMk_pos
    ((le_div_iff₀ hk_pos).mpr hjLo_ge) ((div_le_iff₀ hk_pos).mpr hjHi_le)
    hgk_cont hgk_diff hgk_nn hgk_deriv hhk_pos (by linarith) (by linarith)
  have htri_ge : C * Ψ ^ k ≤ (k : ℝ) * ((hk_val / Mk) * hk_val / 2) := by
    have hpow_eq : Ψ ^ k = Ψ * Ψ ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    have h1 : (1 / 2 : ℝ) * Ψ ^ k ≤ hk_val := by
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf] at hpk
      exact hpk
    have h2 : (k : ℝ) * ((((1 / 2 : ℝ) * Ψ ^ k) / Mk) * ((1 / 2 : ℝ) * Ψ ^ k) / 2) ≤
        (k : ℝ) * ((hk_val / Mk) * hk_val / 2) := by
      gcongr
    have heq : (k : ℝ) * ((((1 / 2 : ℝ) * Ψ ^ k) / Mk) * ((1 / 2 : ℝ) * Ψ ^ k) / 2) =
        C * Ψ ^ k := by
      dsimp [C, Mk]
      have hΨne : Ψ ^ (k - 1) ≠ 0 := pow_ne_zero _ hΨpos.ne'
      conv_lhs => rw [hpow_eq]
      field_simp
      rw [← hpow_eq]
      ring
    linarith
  have hfinal_const : (Ψ - ε) ^ k ≤ C * (Ψ - ε / 2) ^ k := by
    have hmul := mul_le_mul_of_nonneg_right hrat (pow_nonneg hΨ_half_pos.le k)
    have hcancel : ((Ψ - ε) / (Ψ - ε / 2)) ^ k * (Ψ - ε / 2) ^ k = (Ψ - ε) ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hΨ_half_pos.ne')]
    linarith
  calc (k : ℝ) ^ k * (Ψ - ε) ^ k
      ≤ (k : ℝ) ^ k * (C * (Ψ - ε / 2) ^ k) :=
        mul_le_mul_of_nonneg_left hfinal_const (by positivity)
    _ = (k : ℝ) ^ k * (Real.exp (-η₁)) ^ k * (C * Ψ ^ k) := by
        rw [← hexp_neg_η₁, mul_pow]; ring
    _ ≤ (k : ℝ) ^ k * (Real.exp (-η₁)) ^ k *
          ∑ j ∈ Finset.Icc (jLo k) (jHi k), (psiExp β p ((j : ℝ) / k)) ^ k :=
        mul_le_mul_of_nonneg_left (htri_ge.trans hzig) (by positivity)
    _ ≤ binomialRawMoment (n k) k p := hsum_step

/-! ## Section 4: Repaired Theorem 1 in sandwich, `k`-th root, and log forms -/

/-- Repaired main asymptotic theorem in two-sided sandwich form: when `n k / k → β > 0` and
`0 < p < 1`, for every `0 < ε ≤ optPsi β p` we eventually have
`k^k (optPsi β p - ε)^k ≤ 𝔼(R^k) ≤ k^k (optPsi β p + ε)^k`. -/
theorem main_asymptote {β : ℝ} (hβ : 0 < β) {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {n : ℕ → ℕ} (hn : Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / k) Filter.atTop (nhds β))
    {ε : ℝ} (hε : 0 < ε) (hεΨ : ε ≤ optPsi β p) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (k : ℝ) ^ k * (optPsi β p - ε) ^ k ≤ binomialRawMoment (n k) k p ∧
        binomialRawMoment (n k) k p ≤ (k : ℝ) ^ k * (optPsi β p + ε) ^ k := by
  filter_upwards [binomialRawMoment_lower_asymptote hβ hp0 hp1 hn hε hεΨ,
    binomialRawMoment_upper_asymptote hβ hp0 hp1 hn hε] with k hlo hhi
  exact ⟨hlo, hhi⟩

/-- Repaired main asymptotic theorem in `k`-th root form:
`(𝔼(R^k))^(1 / k) / k → optPsi β p` as `k → ∞`. -/
theorem main_asymptote_tendsto {β : ℝ} (hβ : 0 < β) {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ → ℕ}
    (hn : Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / k) Filter.atTop (nhds β)) :
    Filter.Tendsto
      (fun k : ℕ ↦ (binomialRawMoment (n k) k p) ^ (1 / (k : ℝ)) / (k : ℝ))
      Filter.atTop (nhds (optPsi β p)) := by
  set Ψ : ℝ := optPsi β p
  have hΨpos : 0 < Ψ := optPsi_pos hβ hp0 hp1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := min (ε / 2) (Ψ / 2)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε'_le : ε' ≤ Ψ := (min_le_right _ _).trans (by linarith)
  have hsub_nn : 0 ≤ Ψ - ε' := by linarith [min_le_right (ε / 2) (Ψ / 2)]
  have hsand := main_asymptote hβ hp0 hp1 hn hε'_pos hε'_le
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      |(binomialRawMoment (n k) k p) ^ (1 / (k : ℝ)) / (k : ℝ) - Ψ| < ε := by
    filter_upwards [hsand, Filter.eventually_ge_atTop 1] with k ⟨hlo, hhi⟩ hk1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlo' : ((k : ℝ) * (Ψ - ε')) ^ k ≤ binomialRawMoment (n k) k p := by
      rwa [mul_pow]
    have hhi' : binomialRawMoment (n k) k p ≤ ((k : ℝ) * (Ψ + ε')) ^ k := by
      rwa [mul_pow]
    have hM_nn : 0 ≤ binomialRawMoment (n k) k p :=
      (pow_nonneg (mul_nonneg hk_pos.le hsub_nn) k).trans hlo'
    have h1k_nn : 0 ≤ 1 / (k : ℝ) := by positivity
    have hroot_lo : (k : ℝ) * (Ψ - ε') ≤ (binomialRawMoment (n k) k p) ^ (1 / (k : ℝ)) := by
      have h := Real.rpow_le_rpow (pow_nonneg (mul_nonneg hk_pos.le hsub_nn) k) hlo' h1k_nn
      rw [← Real.rpow_natCast ((k : ℝ) * (Ψ - ε')) k,
        ← Real.rpow_mul (mul_nonneg hk_pos.le hsub_nn),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h
      exact h
    have hroot_hi : (binomialRawMoment (n k) k p) ^ (1 / (k : ℝ)) ≤ (k : ℝ) * (Ψ + ε') := by
      have h := Real.rpow_le_rpow hM_nn hhi' h1k_nn
      rw [← Real.rpow_natCast ((k : ℝ) * (Ψ + ε')) k,
        ← Real.rpow_mul (mul_nonneg hk_pos.le (by linarith)),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h
      exact h
    have hdiv_lo : Ψ - ε' ≤ (binomialRawMoment (n k) k p) ^ (1 / (k : ℝ)) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    have hdiv_hi : (binomialRawMoment (n k) k p) ^ (1 / (k : ℝ)) / (k : ℝ) ≤ Ψ + ε' := by
      rw [div_le_iff₀ hk_pos]; linarith
    rw [abs_lt]
    constructor <;> linarith
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩

/-- Repaired main asymptotic theorem in logarithmic form:
`log (𝔼(R^k) / k^k) / k → log (optPsi β p)` as `k → ∞`. -/
theorem main_asymptote_log {β : ℝ} (hβ : 0 < β) {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ → ℕ}
    (hn : Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / k) Filter.atTop (nhds β)) :
    Filter.Tendsto
      (fun k : ℕ ↦ Real.log (binomialRawMoment (n k) k p / (k : ℝ) ^ k) / (k : ℝ))
      Filter.atTop (nhds (Real.log (optPsi β p))) := by
  have hΨpos : 0 < optPsi β p := optPsi_pos hβ hp0 hp1
  have htend := (Real.continuousAt_log hΨpos.ne').tendsto.comp
    (main_asymptote_tendsto hβ hp0 hp1 hn)
  have hlow := binomialRawMoment_lower_asymptote hβ hp0 hp1 hn (half_pos hΨpos) (by linarith)
  refine htend.congr' ?_
  filter_upwards [hlow, Filter.eventually_ge_atTop 1] with k hk_lo hk1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hM_pos : 0 < binomialRawMoment (n k) k p := by
    have h1 : 0 < (k : ℝ) ^ k * (optPsi β p - optPsi β p / 2) ^ k := by
      have : 0 < optPsi β p - optPsi β p / 2 := by linarith
      positivity
    exact lt_of_lt_of_le h1 hk_lo
  have hpow_pos : 0 < (k : ℝ) ^ k := pow_pos hk_pos k
  have hrpow_pos : 0 < (binomialRawMoment (n k) k p) ^ (1 / (k : ℝ)) :=
    Real.rpow_pos_of_pos hM_pos _
  dsimp only [Function.comp_apply]
  rw [Real.log_div hrpow_pos.ne' hk_pos.ne', Real.log_rpow hM_pos,
    Real.log_div hM_pos.ne' hpow_pos.ne', Real.log_pow]
  field_simp

/-! ## Section 5: Formal disproof of the literal printed formula and non-vacuity witness -/

/-- Formal disproof of the literal printed asymptotic formula: for every valid parameter choice
`β > 0`, `0 < p < 1`, and `n k / k → β`, the normalized `k`-th root `(𝔼(R^k))^(1/k) / k` does
NOT converge to `literalPsi β p`. -/
theorem literal_asymptote_disproof {β : ℝ} (hβ : 0 < β) {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ → ℕ}
    (hn : Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / k) Filter.atTop (nhds β)) :
    ¬ Filter.Tendsto
      (fun k : ℕ ↦ (binomialRawMoment (n k) k p) ^ (1 / (k : ℝ)) / (k : ℝ))
      Filter.atTop (nhds (literalPsi β p)) := by
  intro hlit
  have heq : optPsi β p = literalPsi β p :=
    tendsto_nhds_unique (main_asymptote_tendsto hβ hp0 hp1 hn) hlit
  exact (ne_of_lt (optPsi_lt_literalPsi hβ hp0 hp1)) heq

/-- Quantitative sandwich-form disproof of the literal printed formula: for every valid `(β, p, n)`
there exists `0 < ε < literalPsi β p` such that `𝔼(R^k) < k^k (literalPsi β p - ε)^k` holds for
all sufficiently large `k`. -/
theorem literal_asymptote_disproof_sandwich {β : ℝ} (hβ : 0 < β) {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ → ℕ}
    (hn : Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / k) Filter.atTop (nhds β)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < literalPsi β p ∧ ∀ᶠ k : ℕ in Filter.atTop,
      binomialRawMoment (n k) k p < (k : ℝ) ^ k * (literalPsi β p - ε) ^ k := by
  have hΨpos : 0 < optPsi β p := optPsi_pos hβ hp0 hp1
  have hlt : optPsi β p < literalPsi β p := optPsi_lt_literalPsi hβ hp0 hp1
  set ε : ℝ := (literalPsi β p - optPsi β p) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < literalPsi β p := by dsimp [ε]; linarith
  refine ⟨ε, hε_pos, hε_lt, ?_⟩
  have hup := binomialRawMoment_upper_asymptote hβ hp0 hp1 hn (half_pos hε_pos)
  filter_upwards [hup, Filter.eventually_ge_atTop 1] with k hk_up hk1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hbase_lt : optPsi β p + ε / 2 < literalPsi β p - ε := by dsimp [ε]; linarith
  have hpow_lt : (optPsi β p + ε / 2) ^ k < (literalPsi β p - ε) ^ k :=
    pow_lt_pow_left₀ hbase_lt (by linarith) (by omega)
  exact lt_of_le_of_lt hk_up (mul_lt_mul_of_pos_left hpow_lt (pow_pos hk_pos k))

/-- Non-vacuity witness showing that the standing hypotheses `β > 0`, `0 < p < 1`, and
`n k / k → β` are jointly satisfiable. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (β : ℝ) (p : I) (n : ℕ → ℕ),
      0 < β ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
        Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / k) Filter.atTop (nhds β) := by
  refine ⟨1, ⟨1 / 2, by norm_num, by norm_num⟩, id, zero_lt_one, by norm_num, by norm_num, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp [hk_ne]

/-- Sanity check at `β = 1`, `p = 1 / 2`: the literal formula satisfies `1 < literalPsi 1 (1 / 2)`,
directly contradicting the elementary upper bound `𝔼(R^k) ≤ n^k = k^k` when `n k = k`. -/
theorem literalPsi_gt_one_at_one_half : 1 < literalPsi 1 (1 / 2) := by
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have hp0 : (0 : ℝ) < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hn : Filter.Tendsto (fun k : ℕ ↦ ((id k : ℕ) : ℝ) / k) Filter.atTop (nhds (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    simp [hk_ne]
  have htend := main_asymptote_tendsto hβ hp0 hp1 hn
  have hge_half : (1 / 2 : ℝ) ≤ optPsi 1 (1 / 2) := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have htriv := pow_mul_le_binomialRawMoment k k p
    have hbase_nn : 0 ≤ (k : ℝ) * (p : ℝ) := by positivity
    have hrpow := Real.rpow_le_rpow (pow_nonneg hbase_nn k) htriv (by positivity : 0 ≤ 1 / (k : ℝ))
    rw [← Real.rpow_natCast ((k : ℝ) * (p : ℝ)) k, ← Real.rpow_mul hbase_nn,
      mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hrpow
    have hdiv := (le_div_iff₀ hk_pos).mpr (by linarith : (1 / 2 : ℝ) * (k : ℝ) ≤
      (binomialRawMoment k k p) ^ (1 / (k : ℝ)))
    simpa [p] using hdiv
  rw [literalPsi_eq_mul_optPsi hβ hp0 hp1]
  have hτ0 : 0 < optTau 1 (1 / 2) := (optTau_mem_Ioo hβ hp0 hp1).1
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ optTau 1 (1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_lt : (1 / 2 : ℝ) ^ optTau 1 (1 / 2) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hτ0
  have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hratio_gt : (2 : ℝ) < Real.exp 1 / (1 / 2 : ℝ) ^ optTau 1 (1 / 2) :=
    (lt_div_iff₀ hpow_pos).mpr (by linarith)
  nlinarith

end

end Papers.arxiv_2504_05766
