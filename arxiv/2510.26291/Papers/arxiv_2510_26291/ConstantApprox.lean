module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Chamberland, Karl Dilcher, "An
   alternating sum of the floor function of square roots", arXiv:2510.26291,
   https://arxiv.org/abs/2510.26291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26291.PairingAndEulerMaclaurin

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Numerical Approximation of the Alternating Square-Root Constant

This module establishes the numerical approximation $C \simeq 0.3801$ from Section 1
(`alternating9.tex`, line 85) of Marc Chamberland and Karl Dilcher, *"An alternating sum of the
floor function of square roots"* (`arXiv:2510.26291v1`), proving
`0.38005 < alternatingSqrtConst < 0.38015` and `|alternatingSqrtConst - 0.3801| < 0.00005`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_26291.zetaEM2_bounds`: second-order Euler–Maclaurin remainder bounds
  for $\sum_{m=1}^N m^{-s}$ ($s > 0$, $s \ne 1$, $N \ge 1$).
- `Papers.arxiv_2510_26291.alternatingSqrtConst_approx`: two-sided rational enclosure
  $38005 / 100000 < C < 38015 / 100000$.
- `Papers.arxiv_2510_26291.abs_alternatingSqrtConst_sub_lt`: absolute error bound
  $|C - 3801 / 10000| < 5 / 100000$.
-/

public section

namespace Papers.arxiv_2510_26291

open Filter Finset
open scoped Topology

/-! ### Second-Order Euler–Maclaurin Remainder Bounds -/

private noncomputable def zetaEM2 (s : ℝ) (M : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ^ s) - (M : ℝ) ^ (1 - s) / (1 - s) -
    1 / (2 * (M : ℝ) ^ s) + s / (12 * (M : ℝ) ^ (s + 1))

private lemma tendsto_zetaEM2 {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    Tendsto (zetaEM2 s) atTop (𝓝 (riemannZeta (s : ℂ)).re) := by
  have hbound : Tendsto (fun M : ℕ ↦ (5 * s / 24) * (M : ℝ) ^ (-(s + 1))) atTop (𝓝 0) := by
    have hr : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-(s + 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hr.const_mul (5 * s / 24)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound)
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ (s + 1) := by positivity
  have hrew : zetaEM2 s M - (riemannZeta (s : ℂ)).re =
      ((∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ^ s) -
        ((riemannZeta (s : ℂ)).re + (M : ℝ) ^ (1 - s) / (1 - s) + 1 / (2 * (M : ℝ) ^ s))) +
        s / (12 * (M : ℝ) ^ (s + 1)) := by
    dsimp [zetaEM2]
    ring
  rw [Real.norm_eq_abs, hrew]
  have h1 := abs_sum_rpow_neg_sub_zeta_le hs hs1 hM
  have h2 : |s / (12 * (M : ℝ) ^ (s + 1))| = s / (12 * (M : ℝ) ^ (s + 1)) :=
    abs_of_pos (by positivity)
  have hrpow : (M : ℝ) ^ (-(s + 1)) = 1 / (M : ℝ) ^ (s + 1) := by
    rw [Real.rpow_neg (Nat.cast_nonneg M), inv_eq_one_div]
  calc
    |((∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ^ s) -
        ((riemannZeta (s : ℂ)).re + (M : ℝ) ^ (1 - s) / (1 - s) + 1 / (2 * (M : ℝ) ^ s))) +
        s / (12 * (M : ℝ) ^ (s + 1))|
        ≤ |∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ^ s -
            ((riemannZeta (s : ℂ)).re + (M : ℝ) ^ (1 - s) / (1 - s) +
              1 / (2 * (M : ℝ) ^ s))| +
          |s / (12 * (M : ℝ) ^ (s + 1))| := abs_add_le _ _
    _ ≤ s / (8 * (M : ℝ) ^ (s + 1)) + s / (12 * (M : ℝ) ^ (s + 1)) := by linarith [h1, h2]
    _ = (5 * s / 24) * (M : ℝ) ^ (-(s + 1)) := by rw [hrpow]; ring

private lemma integral_bernoulli3_half :
    (∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t) = 1 / 64 := by
  let P : ℝ → ℝ := fun t ↦ t ^ 4 / 4 - t ^ 3 / 2 + t ^ 2 / 4
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
      HasDerivAt P (t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t) t := by
    intro t _
    have h1 := (hasDerivAt_pow 4 t).div_const 4
    have h2 := (hasDerivAt_pow 3 t).div_const 2
    have h3 := (hasDerivAt_pow 2 t).div_const 4
    convert (h1.sub h2).add h3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by continuity) _ _)]
  dsimp [P]
  norm_num

private lemma zetaEM2_step_bounds {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ zetaEM2 s M - zetaEM2 s (M + 1) ∧
      zetaEM2 s M - zetaEM2 s (M + 1) ≤
        (s * (s + 1) * (s + 2) / 384) *
          ((M : ℝ) ^ (-(s + 3)) - ((M + 1 : ℕ) : ℝ) ^ (-(s + 3))) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let B3 : ℝ → ℝ := fun t ↦ t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t
  let H : ℝ → ℝ := fun t ↦
    (t - 1 / 2) * ((M : ℝ) + t) ^ (-s) - ((M : ℝ) + t) ^ (1 - s) / (1 - s) +
      (s / 2) * (t ^ 2 - t + 1 / 6) * ((M : ℝ) + t) ^ (-s - 1) +
      (s * (s + 1) / 6) * B3 t * ((M : ℝ) + t) ^ (-s - 2)
  let h' : ℝ → ℝ := fun t ↦
    -(s * (s + 1) * (s + 2) / 6) * B3 t * ((M : ℝ) + t) ^ (-s - 3)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (h' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hMt : 0 < (M : ℝ) + t := by linarith [ht.1]
    have hd_add : HasDerivAt (fun x : ℝ ↦ (M : ℝ) + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (M : ℝ)
    have hd_p1 : HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) * ((M : ℝ) + x) ^ (-s))
        (1 * ((M : ℝ) + t) ^ (-s) +
          (t - 1 / 2) * (1 * (-s) * ((M : ℝ) + t) ^ (-s - 1))) t :=
      ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).mul (hd_add.rpow_const (p := -s) (Or.inl hMt.ne'))
    have hd_p2 : HasDerivAt (fun x : ℝ ↦ ((M : ℝ) + x) ^ (1 - s) / (1 - s))
        ((1 * (1 - s) * ((M : ℝ) + t) ^ (1 - s - 1)) / (1 - s)) t :=
      (hd_add.rpow_const (p := 1 - s) (Or.inl hMt.ne')).div_const (1 - s)
    have hd_b2 : HasDerivAt (fun x : ℝ ↦ (s / 2) * (x ^ 2 - x + 1 / 6))
        ((s / 2) * (2 * t - 1)) t := by
      have hpoly := ((hasDerivAt_pow 2 t).sub (hasDerivAt_id t)).add_const (1 / 6 : ℝ)
      convert hpoly.const_mul (s / 2) using 1
      · ext x; dsimp
      · norm_num
    have hd_p3 : HasDerivAt (fun x : ℝ ↦ (s / 2) * (x ^ 2 - x + 1 / 6) * ((M : ℝ) + x) ^ (-s - 1))
        ((s / 2) * (2 * t - 1) * ((M : ℝ) + t) ^ (-s - 1) +
          (s / 2) * (t ^ 2 - t + 1 / 6) * (1 * (-s - 1) * ((M : ℝ) + t) ^ (-s - 1 - 1))) t :=
      hd_b2.mul (hd_add.rpow_const (p := -s - 1) (Or.inl hMt.ne'))
    have hd_b3 : HasDerivAt (fun x : ℝ ↦ (s * (s + 1) / 6) * B3 x)
        ((s * (s + 1) / 6) * (3 * t ^ 2 - 3 * t + 1 / 2)) t := by
      have hpoly : HasDerivAt B3 (3 * t ^ 2 - 3 * t + 1 / 2) t := by
        convert ((hasDerivAt_pow 3 t).sub ((hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ))).add
          ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)) using 1
        · ext x; dsimp [B3]
        · norm_num; ring
      exact hpoly.const_mul (s * (s + 1) / 6)
    have hd_p4 : HasDerivAt
        (fun x : ℝ ↦ (s * (s + 1) / 6) * B3 x * ((M : ℝ) + x) ^ (-s - 2))
        ((s * (s + 1) / 6) * (3 * t ^ 2 - 3 * t + 1 / 2) * ((M : ℝ) + t) ^ (-s - 2) +
          (s * (s + 1) / 6) * B3 t * (1 * (-s - 2) * ((M : ℝ) + t) ^ (-s - 2 - 1))) t :=
      hd_b3.mul (hd_add.rpow_const (p := -s - 2) (Or.inl hMt.ne'))
    convert ((hd_p1.sub hd_p2).add hd_p3).add hd_p4 using 1
    have hexp1 : (1 : ℝ) - s - 1 = -s := by ring
    have hexp2 : -s - 1 - 1 = -s - 2 := by ring
    have hexp3 : -s - 2 - 1 = -s - 3 := by ring
    rw [hexp1, hexp2, hexp3]
    dsimp [h', B3]
    field_simp [h1s_ne]
    ring
  have hh'_cont : ContinuousOn h' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hMt : (M : ℝ) + t ≠ 0 := by linarith [ht.1]
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.mul
      (((continuousAt_id.pow 3).sub (continuousAt_const.mul (continuousAt_id.pow 2))).add
        (continuousAt_const.mul continuousAt_id))).mul
      ((Real.continuousAt_rpow_const _ _ (Or.inl hMt)).comp
        (continuousAt_const.add continuousAt_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hh'_cont.intervalIntegrable
  have hdiff_eq : zetaEM2 s M - zetaEM2 s (M + 1) = -(H 1 - H 0) := by
    dsimp [zetaEM2, H, B3]
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos M)]
    have hMp1 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    have hr1 : ((M : ℝ) + 1) ^ (-s) = 1 / ((M : ℝ) + 1) ^ s := by
      rw [Real.rpow_neg (by positivity), inv_eq_one_div]
    have hr0 : (M : ℝ) ^ (-s) = 1 / (M : ℝ) ^ s := by
      rw [Real.rpow_neg hM_pos.le, inv_eq_one_div]
    have hr1' : ((M : ℝ) + 1) ^ (-s - 1) = 1 / ((M : ℝ) + 1) ^ (s + 1) := by
      rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg (by positivity), inv_eq_one_div]
    have hr0' : (M : ℝ) ^ (-s - 1) = 1 / (M : ℝ) ^ (s + 1) := by
      rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg hM_pos.le, inv_eq_one_div]
    rw [hMp1, add_zero, hr1, hr0, hr1', hr0']
    have hp1 : ((M : ℝ) + 1) ^ s ≠ 0 := by positivity
    have hp0 : (M : ℝ) ^ s ≠ 0 := by positivity
    have hq1 : ((M : ℝ) + 1) ^ (s + 1) ≠ 0 := by positivity
    have hq0 : (M : ℝ) ^ (s + 1) ≠ 0 := by positivity
    field_simp [h1s_ne, hp1, hp0, hq1, hq0]
    ring
  have hint_left : IntervalIntegrable (fun t ↦ -h' t) MeasureTheory.volume (0 : ℝ) (1 / 2) :=
    ContinuousOn.intervalIntegrable (hh'_cont.neg.mono (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right (by norm_num)))
  have hint_right : IntervalIntegrable (fun t ↦ -h' t) MeasureTheory.volume (1 / 2 : ℝ) 1 :=
    ContinuousOn.intervalIntegrable (hh'_cont.neg.mono (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_left (by norm_num)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  have hreflect : (∫ t in (1 / 2 : ℝ)..1, -h' t) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), -h' (1 - t) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ -h' t) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1 / 2)
    rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
    exact hcomp.symm
  let g : ℝ → ℝ := fun t ↦
    (s * (s + 1) * (s + 2) / 6) * B3 t *
      (((M : ℝ) + t) ^ (-(s + 3)) - ((M : ℝ) + 1 - t) ^ (-(s + 3)))
  have hg_cont : ContinuousOn g (Set.uIcc (0 : ℝ) (1 / 2)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    have h1 : (M : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h2 : (M : ℝ) + 1 - t ≠ 0 := by linarith [ht.2]
    exact ((continuousAt_const.mul
      (((continuousAt_id.pow 3).sub (continuousAt_const.mul (continuousAt_id.pow 2))).add
        (continuousAt_const.mul continuousAt_id))).mul
      (((Real.continuousAt_rpow_const _ _ (Or.inl h1)).comp
          (continuousAt_const.add continuousAt_id)).sub
        ((Real.continuousAt_rpow_const _ _ (Or.inl h2)).comp
          ((continuousAt_const.add continuousAt_const).sub continuousAt_id)))).continuousWithinAt
  have hint_sub : IntervalIntegrable (fun t : ℝ ↦ -h' (1 - t)) MeasureTheory.volume (0 : ℝ)
      (1 / 2) :=
    ContinuousOn.intervalIntegrable (hh'_cont.neg.comp
      (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hfold : (∫ t in (0 : ℝ)..1, -h' t) = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t := by
    rw [← hsplit, hreflect, ← intervalIntegral.integral_add hint_left hint_sub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [h', g, B3]
    rw [show -s - 3 = -(s + 3) by ring, show (M : ℝ) + (1 - t) = (M : ℝ) + 1 - t by ring]
    ring
  rw [hdiff_eq, ← hftc, ← intervalIntegral.integral_neg, hfold]
  set C_M : ℝ := (M : ℝ) ^ (-(s + 3)) - ((M + 1 : ℕ) : ℝ) ^ (-(s + 3))
  have hpointwise : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 ≤ g t ∧ g t ≤ ((s * (s + 1) * (s + 2) / 6) * C_M) * B3 t := by
    intro t ht
    have hB3_nonneg : 0 ≤ B3 t := by
      rw [show B3 t = t * (1 - t) * (1 - 2 * t) / 2 by dsimp [B3]; ring]
      have h0 : 0 ≤ t := ht.1
      have h1 : 0 ≤ 1 - t := by linarith [ht.2]
      have h2 : 0 ≤ 1 - 2 * t := by linarith [ht.2]
      positivity
    have hMt_pos : 0 < (M : ℝ) + t := by linarith [ht.1]
    have hM1t_le : (M : ℝ) + 1 - t ≤ ((M + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith [ht.1]
    have hexp_neg : -(s + 3) ≤ 0 := by linarith
    have hlow_rpow : ((M : ℝ) + 1 - t) ^ (-(s + 3)) ≤ ((M : ℝ) + t) ^ (-(s + 3)) :=
      Real.rpow_le_rpow_of_nonpos hMt_pos (by linarith [ht.2]) hexp_neg
    have hup1 : ((M : ℝ) + t) ^ (-(s + 3)) ≤ (M : ℝ) ^ (-(s + 3)) :=
      Real.rpow_le_rpow_of_nonpos hM_pos (by linarith [ht.1]) hexp_neg
    have hup2 := Real.rpow_le_rpow_of_nonpos (by linarith [ht.2]) hM1t_le hexp_neg
    have hdiff_nonneg : 0 ≤ ((M : ℝ) + t) ^ (-(s + 3)) - ((M : ℝ) + 1 - t) ^ (-(s + 3)) :=
      sub_nonneg.mpr hlow_rpow
    have hdiff_le : ((M : ℝ) + t) ^ (-(s + 3)) - ((M : ℝ) + 1 - t) ^ (-(s + 3)) ≤ C_M := by
      dsimp [C_M]; linarith
    have hpref_nonneg : 0 ≤ (s * (s + 1) * (s + 2) / 6) * B3 t := by positivity
    refine ⟨mul_nonneg hpref_nonneg hdiff_nonneg, ?_⟩
    calc
      g t = (s * (s + 1) * (s + 2) / 6) * B3 t *
          (((M : ℝ) + t) ^ (-(s + 3)) - ((M : ℝ) + 1 - t) ^ (-(s + 3))) := rfl
      _ ≤ (s * (s + 1) * (s + 2) / 6) * B3 t * C_M :=
        mul_le_mul_of_nonneg_left hdiff_le hpref_nonneg
      _ = ((s * (s + 1) * (s + 2) / 6) * C_M) * B3 t := by ring
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ (hpointwise t ht).1, ?_⟩
  have hint_b3 : IntervalIntegrable (fun t : ℝ ↦ ((s * (s + 1) * (s + 2) / 6) * C_M) * B3 t)
      MeasureTheory.volume (0 : ℝ) (1 / 2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hg_cont.intervalIntegrable
    hint_b3 fun t ht ↦ (hpointwise t ht).2
  rw [intervalIntegral.integral_const_mul, integral_bernoulli3_half] at hmono
  linarith

private lemma zetaEM2_telescope_bounds {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) {N : ℕ}
    (hN : 1 ≤ N) (K : ℕ) :
    0 ≤ zetaEM2 s N - zetaEM2 s (N + K) ∧
      zetaEM2 s N - zetaEM2 s (N + K) ≤
        (s * (s + 1) * (s + 2) / 384) *
          ((N : ℝ) ^ (-(s + 3)) - ((N + K : ℕ) : ℝ) ^ (-(s + 3))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨h0, hle⟩ := zetaEM2_step_bounds hs hs1 (by omega : 1 ≤ N + K)
    rw [Nat.add_succ]
    refine ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma zetaEM2_sub_zeta_bounds {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ zetaEM2 s N - (riemannZeta (s : ℂ)).re ∧
      zetaEM2 s N - (riemannZeta (s : ℂ)).re ≤
        s * (s + 1) * (s + 2) / (384 * (N : ℝ) ^ (s + 3)) := by
  have hshift : Tendsto (fun K : ℕ ↦ zetaEM2 s (N + K)) atTop
      (𝓝 (riemannZeta (s : ℂ)).re) := by
    simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat N).mpr (tendsto_zetaEM2 hs hs1)
  have hlim_diff : Tendsto (fun K : ℕ ↦ zetaEM2 s N - zetaEM2 s (N + K)) atTop
      (𝓝 (zetaEM2 s N - (riemannZeta (s : ℂ)).re)) :=
    tendsto_const_nhds.sub hshift
  have hnonneg : 0 ≤ zetaEM2 s N - (riemannZeta (s : ℂ)).re :=
    ge_of_tendsto hlim_diff (Eventually.of_forall fun K ↦
      (zetaEM2_telescope_bounds hs hs1 hN K).1)
  have hupper : zetaEM2 s N - (riemannZeta (s : ℂ)).re ≤
      (s * (s + 1) * (s + 2) / 384) * (N : ℝ) ^ (-(s + 3)) := by
    refine le_of_tendsto hlim_diff (Eventually.of_forall fun K ↦ ?_)
    have hpos : 0 ≤ ((N + K : ℕ) : ℝ) ^ (-(s + 3)) := by positivity
    have hpre : 0 ≤ s * (s + 1) * (s + 2) / 384 := by positivity
    have ht := (zetaEM2_telescope_bounds hs hs1 hN K).2
    nlinarith
  have hrpow : (N : ℝ) ^ (-(s + 3)) = 1 / (N : ℝ) ^ (s + 3) := by
    rw [Real.rpow_neg (Nat.cast_nonneg N), inv_eq_one_div]
  refine ⟨hnonneg, hupper.trans_eq (by rw [hrpow]; ring)⟩

/-- Second-order Euler–Maclaurin remainder bounds for partial sums of $\zeta(s)$: for every real
$s > 0$ with $s \ne 1$ and every integer $N \ge 1$,
$$0 \le \left(\sum_{m=1}^N \frac{1}{m^s} - \frac{N^{1-s}}{1 - s} - \frac{1}{2 N^s} +
  \frac{s}{12 N^{s+1}}\right) - \mathrm{Re}\,\zeta(s) \le
  \frac{s(s + 1)(s + 2)}{384 N^{s+3}}.$$ -/
theorem zetaEM2_bounds {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ ((∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) ^ s) - (N : ℝ) ^ (1 - s) / (1 - s) -
        1 / (2 * (N : ℝ) ^ s) + s / (12 * (N : ℝ) ^ (s + 1))) - (riemannZeta (s : ℂ)).re ∧
      ((∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) ^ s) - (N : ℝ) ^ (1 - s) / (1 - s) -
        1 / (2 * (N : ℝ) ^ s) + s / (12 * (N : ℝ) ^ (s + 1))) - (riemannZeta (s : ℂ)).re ≤
        s * (s + 1) * (s + 2) / (384 * (N : ℝ) ^ (s + 3)) :=
  zetaEM2_sub_zeta_bounds hs hs1 hN

/-! ### Tail Bound for $k \ge 11$ -/

private noncomputable def constTerm (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) *
    (Nat.choose (2 * k) k : ℝ) * (riemannZeta ((k : ℂ) - 1 / 2)).re

private lemma riemannZeta_five_halves_re_le_two :
    (riemannZeta (5 / 2 : ℂ)).re ≤ 2 := by
  have h0 := (zetaEM2_sub_zeta_bounds (by norm_num : (0 : ℝ) < 5 / 2)
    (by norm_num : (5 / 2 : ℝ) ≠ 1) (le_refl 1)).1
  have hcast : ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) := by push_cast; norm_num
  rw [hcast] at h0
  simp only [zetaEM2, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow,
    div_one, mul_one] at h0
  linarith

private lemma riemannZeta_re_nonneg_and_le_two {k : ℕ} (hk : 3 ≤ k) :
    0 ≤ (riemannZeta ((k : ℂ) - 1 / 2)).re ∧ (riemannZeta ((k : ℂ) - 1 / 2)).re ≤ 2 := by
  set s : ℝ := (k : ℝ) - 1 / 2
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hs52 : (5 / 2 : ℝ) ≤ s := by dsimp [s]; linarith
  have hs1 : 1 < s := by linarith
  have hcast_s : ((k : ℂ) - 1 / 2) = (s : ℂ) := by dsimp [s]; push_cast; ring
  have hcast_52 : (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast_s]
  have hsum_s := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs1
  have hsum_52 :=
    TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by norm_num : (1 : ℝ) < 5 / 2)
  have hle : (riemannZeta ((5 / 2 : ℝ) : ℂ)).re ≤ 2 := by
    rw [← hcast_52]
    exact riemannZeta_five_halves_re_le_two
  refine ⟨by rw [← hsum_s.tsum_eq]; exact tsum_nonneg fun _ ↦ by positivity,
    (hasSum_le (fun m ↦ ?_) hsum_s hsum_52).trans hle⟩
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)

private lemma absWeight_succ_le {k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) /
        ((2 * ((k + 1 : ℕ) : ℝ) - 1) * (8 : ℝ) ^ (k + 1)) ≤
      (1 / 2 : ℝ) *
        ((Nat.choose (2 * k) k : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k)) := by
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have h2km1_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
  have h2kp1_pos : 0 < 2 * (k : ℝ) + 1 := by linarith
  have hkp1_pos : 0 < (k : ℝ) + 1 := by linarith
  have h8_pos : (0 : ℝ) < (8 : ℝ) ^ k := by positivity
  have hchoose : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
    have hnat : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      simpa [Nat.mul_add] using succ_mul_choose_two_mul_succ k
    exact_mod_cast hnat
  have hstep : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) /
      ((2 * ((k + 1 : ℕ) : ℝ) - 1) * (8 : ℝ) ^ (k + 1)) =
      ((2 * (k : ℝ) - 1) / (4 * ((k : ℝ) + 1))) *
        ((Nat.choose (2 * k) k : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k)) := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hden1 : (2 * ((k + 1 : ℕ) : ℝ) - 1) * (8 : ℝ) ^ (k + 1) ≠ 0 := by
      rw [hcast]
      exact (mul_pos (by linarith) (by positivity)).ne'
    have hden2 : (4 * ((k : ℝ) + 1)) * ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_div_iff hden1 hden2, hcast, pow_succ (8 : ℝ)]
    linear_combination 4 * (2 * (k : ℝ) - 1) * (8 : ℝ) ^ k * hchoose
  rw [hstep]
  have hratio : (2 * (k : ℝ) - 1) / (4 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hc_nonneg : 0 ≤ (Nat.choose (2 * k) k : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) :=
    div_nonneg (Nat.cast_nonneg _) (mul_pos h2km1_pos h8_pos).le
  exact mul_le_mul_of_nonneg_right hratio hc_nonneg

private lemma abs_constTerm_tail_le (i : ℕ) :
    ‖constTerm (i + 11)‖ ≤
      (2 * ((Nat.choose 22 11 : ℝ) / (21 * (8 : ℝ) ^ 11))) * (1 / 2 : ℝ) ^ i := by
  have hc_le : ∀ j : ℕ,
      (Nat.choose (2 * (j + 11)) (j + 11) : ℝ) /
          ((2 * ((j + 11 : ℕ) : ℝ) - 1) * (8 : ℝ) ^ (j + 11)) ≤
        ((Nat.choose 22 11 : ℝ) / (21 * (8 : ℝ) ^ 11)) * (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero =>
      norm_num
    | succ j ih =>
      have hsucc := absWeight_succ_le (by omega : 1 ≤ j + 11)
      have hidx : (j + 1) + 11 = (j + 11) + 1 := by omega
      rw [hidx, pow_succ (1 / 2 : ℝ)]
      linarith
  have hk_real : (11 : ℝ) ≤ (i + 11 : ℕ) := by exact_mod_cast (by omega : 11 ≤ i + 11)
  have h2k1 : (0 : ℝ) < 2 * ((i + 11 : ℕ) : ℝ) - 1 := by linarith
  have hdenom : 0 < (2 * ((i + 11 : ℕ) : ℝ) - 1) * (8 : ℝ) ^ (i + 11) :=
    mul_pos h2k1 (by positivity)
  obtain ⟨hz0, hz2⟩ := riemannZeta_re_nonneg_and_le_two (by omega : 3 ≤ i + 11)
  rw [Real.norm_eq_abs, constTerm, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hdenom, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hz0, one_div,
    inv_mul_eq_div]
  have hc_nonneg : 0 ≤ (Nat.choose (2 * (i + 11)) (i + 11) : ℝ) /
      ((2 * ((i + 11 : ℕ) : ℝ) - 1) * (8 : ℝ) ^ (i + 11)) :=
    div_nonneg (Nat.cast_nonneg _) hdenom.le
  calc
    (Nat.choose (2 * (i + 11)) (i + 11) : ℝ) /
        ((2 * ((i + 11 : ℕ) : ℝ) - 1) * (8 : ℝ) ^ (i + 11)) *
        (riemannZeta (((i + 11 : ℕ) : ℂ) - 1 / 2)).re
        ≤ (Nat.choose (2 * (i + 11)) (i + 11) : ℝ) /
            ((2 * ((i + 11 : ℕ) : ℝ) - 1) * (8 : ℝ) ^ (i + 11)) * 2 :=
          mul_le_mul_of_nonneg_left hz2 hc_nonneg
    _ ≤ (((Nat.choose 22 11 : ℝ) / (21 * (8 : ℝ) ^ 11)) * (1 / 2 : ℝ) ^ i) * 2 :=
          mul_le_mul_of_nonneg_right (hc_le i) (by norm_num)
    _ = (2 * ((Nat.choose 22 11 : ℝ) / (21 * (8 : ℝ) ^ 11))) * (1 / 2 : ℝ) ^ i := by ring

private lemma abs_tsum_constTerm_tail_le :
    |∑' i : ℕ, constTerm (i + 11)| ≤
      4 * ((Nat.choose 22 11 : ℝ) / (21 * (8 : ℝ) ^ 11)) := by
  have hg : HasSum
      (fun i : ℕ ↦ (2 * ((Nat.choose 22 11 : ℝ) / (21 * (8 : ℝ) ^ 11))) * (1 / 2 : ℝ) ^ i)
      (4 * ((Nat.choose 22 11 : ℝ) / (21 * (8 : ℝ) ^ 11))) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (2 * ((Nat.choose 22 11 : ℝ) / (21 * (8 : ℝ) ^ 11))) using 1
    norm_num
    ring
  simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded hg abs_constTerm_tail_le

/-! ### Exact Half-Integer Evaluation of `zetaEM2` at $N = 4$ -/

private def centralBinom (k : ℕ) : ℕ :=
  (2 * k).factorial / (k.factorial * k.factorial)

private lemma choose_two_mul_eq_centralBinom (k : ℕ) :
    Nat.choose (2 * k) k = centralBinom k := by
  rw [centralBinom, Nat.choose_eq_factorial_div_factorial (by omega), show 2 * k - k = k by omega]

private def emRat (k : ℕ) : ℚ :=
  1 + 1 / 4 ^ k + 16 / ((2 * (k : ℚ) - 3) * 4 ^ k) + (2 * (k : ℚ) - 1) / (48 * 4 ^ k)

private def errRat (k : ℕ) : ℚ :=
  (2 * (k : ℚ) - 1) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) / (98304 * 4 ^ k)

private def absWeightRat (k : ℕ) : ℚ :=
  (centralBinom k : ℚ) / ((2 * (k : ℚ) - 1) * 8 ^ k)

private def weightRat (k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (k + 1) * absWeightRat k

private lemma rpow_nat_sub_half {a : ℝ} (ha : 0 < a) (k : ℕ) :
    a ^ ((k : ℝ) - 1 / 2) = a ^ k / √a := by
  rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_natCast, Real.rpow_neg ha.le,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

private lemma sqrt_four_eq_two : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma zetaEM2_half_four_eq (k : ℕ) :
    zetaEM2 ((k : ℝ) - 1 / 2) 4 = (emRat k : ℝ) + √2 / (2 : ℝ) ^ k + √3 / (3 : ℝ) ^ k := by
  set s : ℝ := (k : ℝ) - 1 / 2
  have h2k3_ne : 2 * (k : ℝ) - 3 ≠ 0 := by
    intro h
    have hnat : 2 * k = 3 := by
      have : ((2 * k : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have h1s_eq : 1 - s = -(2 * (k : ℝ) - 3) / 2 := by dsimp [s]; ring
  have hs_eq : s = (2 * (k : ℝ) - 1) / 2 := by dsimp [s]; ring
  have hsum4 : (∑ m ∈ Finset.Icc (1 : ℕ) 4, 1 / (m : ℝ) ^ s) =
      1 / (1 : ℝ) ^ s + 1 / (2 : ℝ) ^ s + 1 / (3 : ℝ) ^ s + 1 / (4 : ℝ) ^ s := by
    have hIcc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
    ring
  have hr1 : (1 : ℝ) ^ s = 1 := Real.one_rpow s
  have hr2 : (2 : ℝ) ^ s = (2 : ℝ) ^ k / √2 := rpow_nat_sub_half (by norm_num) k
  have hr3 : (3 : ℝ) ^ s = (3 : ℝ) ^ k / √3 := rpow_nat_sub_half (by norm_num) k
  have hr4 : (4 : ℝ) ^ s = (4 : ℝ) ^ k / 2 := by
    rw [rpow_nat_sub_half (by norm_num) k, sqrt_four_eq_two]
  have hr4_1s : (4 : ℝ) ^ (1 - s) = 8 / (4 : ℝ) ^ k := by
    have h4_32 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [show 1 - s = (3 / 2 : ℝ) - (k : ℝ) by dsimp [s]; ring, sub_eq_add_neg,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast, h4_32,
      div_eq_mul_inv]
  have hr4_s1 : (4 : ℝ) ^ (s + 1) = 2 * (4 : ℝ) ^ k := by
    have hsp1 : s + 1 = ((k + 1 : ℕ) : ℝ) - 1 / 2 := by dsimp [s]; push_cast; ring
    rw [hsp1, rpow_nat_sub_half (by norm_num) (k + 1), sqrt_four_eq_two, pow_succ]
    ring
  delta zetaEM2 emRat
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, hsum4, hr1, hr2, hr3, hr4, hr4_1s, hr4_s1, h1s_eq, hs_eq]
  push_cast
  have h2_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h3_ne : (3 : ℝ) ^ k ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hs2_ne : √2 ≠ 0 := by positivity
  have hs3_ne : √3 ≠ 0 := by positivity
  field_simp [h2k3_ne, h2_ne, h3_ne, h4_ne, hs2_ne, hs3_ne]
  ring

private lemma zeta_half_bounds {k : ℕ} (hk : 1 ≤ k) :
    (emRat k : ℝ) + √2 / (2 : ℝ) ^ k + √3 / (3 : ℝ) ^ k - (errRat k : ℝ) ≤
        (riemannZeta ((k : ℂ) - 1 / 2)).re ∧
      (riemannZeta ((k : ℂ) - 1 / 2)).re ≤
        (emRat k : ℝ) + √2 / (2 : ℝ) ^ k + √3 / (3 : ℝ) ^ k := by
  set s : ℝ := (k : ℝ) - 1 / 2
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_ne1 : s ≠ 1 := by
    intro h
    have hnat : 2 * k = 3 := by
      have : ((2 * k : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by dsimp [s] at h; push_cast; linarith
      exact_mod_cast this
    omega
  have hcast : ((k : ℂ) - 1 / 2) = (s : ℂ) := by dsimp [s]; push_cast; ring
  rw [hcast]
  obtain ⟨h0, hle⟩ := zetaEM2_sub_zeta_bounds hs_pos hs_ne1 (by norm_num : 1 ≤ 4)
  rw [zetaEM2_half_four_eq k] at h0 hle
  have herr : s * (s + 1) * (s + 2) / (384 * ((4 : ℕ) : ℝ) ^ (s + 3)) = (errRat k : ℝ) := by
    have hsp3 : s + 3 = ((k + 3 : ℕ) : ℝ) - 1 / 2 := by dsimp [s]; push_cast; ring
    have hr4_s3 : ((4 : ℕ) : ℝ) ^ (s + 3) = 32 * (4 : ℝ) ^ k := by
      rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, hsp3, rpow_nat_sub_half (by norm_num) (k + 3),
        sqrt_four_eq_two]
      ring
    rw [hr4_s3]
    dsimp [s, errRat]
    push_cast
    ring
  rw [herr] at hle
  exact ⟨by linarith, by linarith⟩

/-! ### Enclosure of `alternatingSqrtConst` -/

private lemma sqrt_two_bounds : (1414213 / 1000000 : ℝ) < √2 ∧ √2 < 1414214 / 1000000 := by
  refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num), ?_⟩
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414214 / 1000000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_six_bounds : (2449489 / 1000000 : ℝ) < √6 ∧ √6 < 2449490 / 1000000 := by
  refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num), ?_⟩
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2449490 / 1000000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_mul_constTerm_bounds {k : ℕ} (hk : 1 ≤ k) :
    ((2 * weightRat k * (1 / 2 ^ k) : ℚ) : ℝ) +
        ((weightRat k * emRat k : ℚ) : ℝ) * √2 +
        ((weightRat k * (1 / 3 ^ k) : ℚ) : ℝ) * √6 -
        ((if k % 2 = 1 then absWeightRat k * errRat k else 0 : ℚ) : ℝ) * √2 ≤
      √2 * constTerm k ∧
    √2 * constTerm k ≤
      ((2 * weightRat k * (1 / 2 ^ k) : ℚ) : ℝ) +
        ((weightRat k * emRat k : ℚ) : ℝ) * √2 +
        ((weightRat k * (1 / 3 ^ k) : ℚ) : ℝ) * √6 +
        ((if k % 2 = 0 then absWeightRat k * errRat k else 0 : ℚ) : ℝ) * √2 := by
  have hterm : √2 * constTerm k =
      √2 * (weightRat k : ℝ) * (riemannZeta ((k : ℂ) - 1 / 2)).re := by
    dsimp [constTerm, weightRat, absWeightRat]
    rw [choose_two_mul_eq_centralBinom]
    push_cast
    ring
  have hmain : √2 * (weightRat k : ℝ) *
      ((emRat k : ℝ) + √2 / (2 : ℝ) ^ k + √3 / (3 : ℝ) ^ k) =
      ((2 * weightRat k * (1 / 2 ^ k) : ℚ) : ℝ) +
        ((weightRat k * emRat k : ℚ) : ℝ) * √2 +
        ((weightRat k * (1 / 3 ^ k) : ℚ) : ℝ) * √6 := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h6 : √2 * √3 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    push_cast
    linear_combination
      (weightRat k : ℝ) * (1 / (2 : ℝ) ^ k) * h2 + (weightRat k : ℝ) * (1 / (3 : ℝ) ^ k) * h6
  obtain ⟨hz_lo, hz_hi⟩ := zeta_half_bounds hk
  have habs_nonneg : 0 ≤ (absWeightRat k : ℝ) := by
    dsimp [absWeightRat]
    have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have h2km1 : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    push_cast
    positivity
  have hs2_nonneg : 0 ≤ √2 := Real.sqrt_nonneg 2
  rw [hterm]
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hsign : (weightRat k : ℝ) = -(absWeightRat k : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk0
      dsimp [weightRat]
      push_cast
      rw [pow_add, pow_mul]
      norm_num
    have hneg_nonpos : √2 * (weightRat k : ℝ) ≤ 0 := by rw [hsign]; nlinarith
    have hlo := mul_le_mul_of_nonpos_left hz_hi hneg_nonpos
    have hhi := mul_le_mul_of_nonpos_left hz_lo hneg_nonpos
    have hsub : √2 * (weightRat k : ℝ) *
        ((emRat k : ℝ) + √2 / (2 : ℝ) ^ k + √3 / (3 : ℝ) ^ k - (errRat k : ℝ)) =
        ((2 * weightRat k * (1 / 2 ^ k) : ℚ) : ℝ) +
          ((weightRat k * emRat k : ℚ) : ℝ) * √2 +
          ((weightRat k * (1 / 3 ^ k) : ℚ) : ℝ) * √6 +
          ((absWeightRat k * errRat k : ℚ) : ℝ) * √2 := by
      rw [mul_sub, hmain, hsign]; push_cast; ring
    rw [hmain] at hlo
    rw [hsub] at hhi
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]
    refine ⟨by simp only [Rat.cast_zero, zero_mul, sub_zero]; exact hlo, hhi⟩
  · have hsign : (weightRat k : ℝ) = (absWeightRat k : ℝ) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      dsimp [weightRat]
      push_cast
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
      norm_num
    have hpos_nonneg : 0 ≤ √2 * (weightRat k : ℝ) := mul_nonneg hs2_nonneg (hsign ▸ habs_nonneg)
    have hlo := mul_le_mul_of_nonneg_left hz_lo hpos_nonneg
    have hhi := mul_le_mul_of_nonneg_left hz_hi hpos_nonneg
    have hsub : √2 * (weightRat k : ℝ) *
        ((emRat k : ℝ) + √2 / (2 : ℝ) ^ k + √3 / (3 : ℝ) ^ k - (errRat k : ℝ)) =
        ((2 * weightRat k * (1 / 2 ^ k) : ℚ) : ℝ) +
          ((weightRat k * emRat k : ℚ) : ℝ) * √2 +
          ((weightRat k * (1 / 3 ^ k) : ℚ) : ℝ) * √6 -
          ((absWeightRat k * errRat k : ℚ) : ℝ) * √2 := by
      rw [mul_sub, hmain, hsign]; push_cast; ring
    rw [hsub] at hlo
    rw [hmain] at hhi
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h, ite_eq_right_iff.mpr fun h ↦ by omega]
    refine ⟨hlo, by simp only [Rat.cast_zero, zero_mul, add_zero]; exact hhi⟩

private def sumTen {α : Type*} [Add α] (f : ℕ → α) : α :=
  f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10

private lemma sum_Icc_one_ten {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    (∑ k ∈ Finset.Icc (1 : ℕ) 10, f k) = sumTen f := by
  have hIcc : Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, sumTen]
  ac_rfl

private def qConst : ℚ := 1 + sumTen (fun k ↦ 2 * weightRat k * (1 / 2 ^ k))
private def qSqrt2 : ℚ := sumTen (fun k ↦ weightRat k * emRat k)
private def qSqrt6 : ℚ := sumTen (fun k ↦ weightRat k * (1 / 3 ^ k))
private def qErrLow : ℚ := sumTen (fun k ↦ if k % 2 = 1 then absWeightRat k * errRat k else 0)
private def qErrHigh : ℚ := sumTen (fun k ↦ if k % 2 = 0 then absWeightRat k * errRat k else 0)
private def qTail : ℚ := 4 * (centralBinom 11 : ℚ) / (21 * 8 ^ 11)

private lemma alternatingSqrtConst_enclosure :
    (qConst : ℝ) + ((qSqrt2 - qErrLow - qTail : ℚ) : ℝ) * √2 + (qSqrt6 : ℝ) * √6 ≤
        alternatingSqrtConst ∧
      alternatingSqrtConst ≤
        (qConst : ℝ) + ((qSqrt2 + qErrHigh + qTail : ℚ) : ℝ) * √2 + (qSqrt6 : ℝ) * √6 := by
  have hs_nat : Summable (fun j : ℕ ↦ constTerm (j + 1)) :=
    (summable_subtype_ge_one_iff_succ constTerm).mp summable_alternatingSqrtConst_term
  have hsplit := hs_nat.sum_add_tsum_nat_add 10
  have hsum_eq : (∑ j ∈ Finset.range 10, constTerm (j + 1)) =
      ∑ k ∈ Finset.Icc (1 : ℕ) 10, constTerm k := by
    have himg : Finset.Icc (1 : ℕ) 10 = (Finset.range 10).image (· + 1) := by decide
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have hconst_eq : alternatingSqrtConst =
      1 + (∑ k ∈ Finset.Icc (1 : ℕ) 10, √2 * constTerm k) +
        √2 * (∑' i : ℕ, constTerm (i + 11)) := by
    rw [alternatingSqrtConst_def]
    change 1 + √2 * (∑' k : {k : ℕ // 1 ≤ k}, constTerm (k : ℕ)) = _
    rw [tsum_subtype_ge_one_eq_tsum_succ constTerm, ← hsplit, hsum_eq, mul_add, Finset.mul_sum]
    ring_nf
  have hsum_lo : (qConst : ℝ) - 1 + (qSqrt2 : ℝ) * √2 + (qSqrt6 : ℝ) * √6 -
      (qErrLow : ℝ) * √2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 10, √2 * constTerm k := by
    have hle : (∑ k ∈ Finset.Icc (1 : ℕ) 10, (((2 * weightRat k * (1 / 2 ^ k) : ℚ) : ℝ) +
        ((weightRat k * emRat k : ℚ) : ℝ) * √2 + ((weightRat k * (1 / 3 ^ k) : ℚ) : ℝ) * √6 -
        ((if k % 2 = 1 then absWeightRat k * errRat k else 0 : ℚ) : ℝ) * √2)) ≤
        ∑ k ∈ Finset.Icc (1 : ℕ) 10, √2 * constTerm k :=
      Finset.sum_le_sum fun k hk ↦ (sqrt_two_mul_constTerm_bounds (Finset.mem_Icc.mp hk).1).1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hle
    dsimp [qConst, qSqrt2, qSqrt6, qErrLow]
    rw [← sum_Icc_one_ten, ← sum_Icc_one_ten, ← sum_Icc_one_ten, ← sum_Icc_one_ten]
    push_cast at hle ⊢
    linarith
  have hsum_hi : ∑ k ∈ Finset.Icc (1 : ℕ) 10, √2 * constTerm k ≤
      (qConst : ℝ) - 1 + (qSqrt2 : ℝ) * √2 + (qSqrt6 : ℝ) * √6 +
        (qErrHigh : ℝ) * √2 := by
    have hle : (∑ k ∈ Finset.Icc (1 : ℕ) 10, √2 * constTerm k) ≤
        ∑ k ∈ Finset.Icc (1 : ℕ) 10, (((2 * weightRat k * (1 / 2 ^ k) : ℚ) : ℝ) +
          ((weightRat k * emRat k : ℚ) : ℝ) * √2 + ((weightRat k * (1 / 3 ^ k) : ℚ) : ℝ) * √6 +
          ((if k % 2 = 0 then absWeightRat k * errRat k else 0 : ℚ) : ℝ) * √2) :=
      Finset.sum_le_sum fun k hk ↦ (sqrt_two_mul_constTerm_bounds (Finset.mem_Icc.mp hk).1).2
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hle
    dsimp [qConst, qSqrt2, qSqrt6, qErrHigh]
    rw [← sum_Icc_one_ten, ← sum_Icc_one_ten, ← sum_Icc_one_ten, ← sum_Icc_one_ten]
    push_cast at hle ⊢
    linarith
  obtain ⟨htail_lo, htail_hi⟩ := abs_le.mp abs_tsum_constTerm_tail_le
  have hs2_nonneg : 0 ≤ √2 := Real.sqrt_nonneg 2
  have htail_cast : 4 * ((Nat.choose 22 11 : ℝ) / (21 * (8 : ℝ) ^ 11)) = (qTail : ℝ) := by
    dsimp [qTail]
    rw [show 22 = 2 * 11 by norm_num, choose_two_mul_eq_centralBinom]
    push_cast
    ring
  rw [htail_cast] at htail_lo htail_hi
  have hmul_lo : -(qTail : ℝ) * √2 ≤ √2 * (∑' i : ℕ, constTerm (i + 11)) := by nlinarith
  have hmul_hi : √2 * (∑' i : ℕ, constTerm (i + 11)) ≤ (qTail : ℝ) * √2 := by nlinarith
  have hcast_lo : ((qSqrt2 - qErrLow - qTail : ℚ) : ℝ) * √2 =
      (qSqrt2 : ℝ) * √2 - (qErrLow : ℝ) * √2 - (qTail : ℝ) * √2 := by push_cast; ring
  have hcast_hi : ((qSqrt2 + qErrHigh + qTail : ℚ) : ℝ) * √2 =
      (qSqrt2 : ℝ) * √2 + (qErrHigh : ℝ) * √2 + (qTail : ℝ) * √2 := by push_cast; ring
  rw [hconst_eq, hcast_lo, hcast_hi]
  refine ⟨by linarith, by linarith⟩

private lemma centralBinom_eval :
    centralBinom 1 = 2 ∧ centralBinom 2 = 6 ∧ centralBinom 3 = 20 ∧
      centralBinom 4 = 70 ∧ centralBinom 5 = 252 ∧ centralBinom 6 = 924 ∧
      centralBinom 7 = 3432 ∧ centralBinom 8 = 12870 ∧ centralBinom 9 = 48620 ∧
      centralBinom 10 = 184756 ∧ centralBinom 11 = 705432 := by
  decide

/-- Numerical approximation $C \simeq 0.3801$ from Section 1 (`alternating9.tex`, line 85):
$38005 / 100000 < C < 38015 / 100000$. -/
theorem alternatingSqrtConst_approx :
    (38005 / 100000 : ℝ) < alternatingSqrtConst ∧ alternatingSqrtConst < 38015 / 100000 := by
  obtain ⟨hlo, hhi⟩ := alternatingSqrtConst_enclosure
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_bounds
  obtain ⟨hs6_lo, hs6_hi⟩ := sqrt_six_bounds
  have hc2_lo_neg : qSqrt2 - qErrLow - qTail ≤ 0 := by
    dsimp [qSqrt2, qErrLow, qTail, sumTen, weightRat, absWeightRat, emRat, errRat]
    simp only [centralBinom_eval]; norm_num
  have hc2_hi_neg : qSqrt2 + qErrHigh + qTail ≤ 0 := by
    dsimp [qSqrt2, qErrHigh, qTail, sumTen, weightRat, absWeightRat, emRat, errRat]
    simp only [centralBinom_eval]; norm_num
  have hc6_pos : 0 ≤ qSqrt6 := by
    dsimp [qSqrt6, sumTen, weightRat, absWeightRat]
    simp only [centralBinom_eval]; norm_num
  have hrat_lo : (38005 / 100000 : ℚ) <
      qConst + (qSqrt2 - qErrLow - qTail) * (1414214 / 1000000) +
        qSqrt6 * (2449489 / 1000000) := by
    dsimp [qConst, qSqrt2, qErrLow, qTail, qSqrt6, sumTen, weightRat, absWeightRat, emRat, errRat]
    simp only [centralBinom_eval]; norm_num
  have hrat_hi :
      qConst + (qSqrt2 + qErrHigh + qTail) * (1414213 / 1000000) +
          qSqrt6 * (2449490 / 1000000) < (38015 / 100000 : ℚ) := by
    dsimp [qConst, qSqrt2, qErrHigh, qTail, qSqrt6, sumTen, weightRat, absWeightRat, emRat, errRat]
    simp only [centralBinom_eval]; norm_num
  have hreal_lo : (38005 / 100000 : ℝ) <
      (qConst : ℝ) + ((qSqrt2 - qErrLow - qTail : ℚ) : ℝ) * (1414214 / 1000000) +
        (qSqrt6 : ℝ) * (2449489 / 1000000) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hrat_lo
  have hreal_hi :
      (qConst : ℝ) + ((qSqrt2 + qErrHigh + qTail : ℚ) : ℝ) * (1414213 / 1000000) +
          (qSqrt6 : ℝ) * (2449490 / 1000000) < (38015 / 100000 : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hrat_hi
  have hm2_lo : ((qSqrt2 - qErrLow - qTail : ℚ) : ℝ) * (1414214 / 1000000) ≤
      ((qSqrt2 - qErrLow - qTail : ℚ) : ℝ) * √2 :=
    mul_le_mul_of_nonpos_left hs2_hi.le (Rat.cast_nonpos.mpr hc2_lo_neg)
  have hm6_lo : (qSqrt6 : ℝ) * (2449489 / 1000000) ≤ (qSqrt6 : ℝ) * √6 :=
    mul_le_mul_of_nonneg_left hs6_lo.le (Rat.cast_nonneg.mpr hc6_pos)
  have hm2_hi : ((qSqrt2 + qErrHigh + qTail : ℚ) : ℝ) * √2 ≤
      ((qSqrt2 + qErrHigh + qTail : ℚ) : ℝ) * (1414213 / 1000000) :=
    mul_le_mul_of_nonpos_left hs2_lo.le (Rat.cast_nonpos.mpr hc2_hi_neg)
  have hm6_hi : (qSqrt6 : ℝ) * √6 ≤ (qSqrt6 : ℝ) * (2449490 / 1000000) :=
    mul_le_mul_of_nonneg_left hs6_hi.le (Rat.cast_nonneg.mpr hc6_pos)
  exact ⟨by linarith, by linarith⟩

/-- Distance bound $|C - 0.3801| < 0.00005$ for the asymptotic constant `alternatingSqrtConst`. -/
theorem abs_alternatingSqrtConst_sub_lt :
    |alternatingSqrtConst - 3801 / 10000| < 5 / 100000 := by
  obtain ⟨hlo, hhi⟩ := alternatingSqrtConst_approx
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_2510_26291
