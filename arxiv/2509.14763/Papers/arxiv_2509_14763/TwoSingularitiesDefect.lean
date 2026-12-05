module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesK2WHalf

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Complete Half-Integer Weight Defect Bound (`arXiv:2509.14763`, Section 5)

Establishes the exact `m = 2` double-pole cancellation `-(15 / 16) c_p (j + 2) / χ_0^{j + 3}`
between `tsYComp b c 2` and the `m = 1` outer ODE solution (`exists_tsCompDefect_two_whalf_bound`),
and combines all orders `m ≥ 2` into `exists_tsCompDefect_whalf_bound`.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Base case `m = 2` double-pole cancellation and general `m ≥ 2` `tsWHalf` defect bound -/

private def tsDPPlus2 (b c : ℝ) (j : ℕ) : ℂ :=
  -(15 / 16 : ℂ) * (((1 - tsSingulant₀ b c / starRingEnd ℂ (tsSingulant₀ b c)) / 16) *
    ((j + 2 : ℕ) : ℂ) / tsSingulant₀ b c ^ (j + 3))

private lemma exists_tsP2_mul_tsKW_sqrt_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_PKW > 0, ∀ r : ℕ,
      ‖tsTaylorCoeff (fun z ↦ tsP2 b c z * tsKW b c z) r‖ ≤
        C_PKW / (Real.sqrt ((r : ℝ) + 1) * ‖tsSingulant₀ b c‖ ^ r) := by
  obtain ⟨C_PZS, hCPZS_pos, hCPZS⟩ := exists_tsP2_mul_tsZSub_coeff_bound hb hc
  obtain ⟨C_ZW, hCZW_pos, _, hCKW⟩ := exists_tsZ_and_tsKW_coeff_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
  have hZS_an : AnalyticAt ℂ (tsZSub b c) 0 := (differentiableOn_tsZSub hb hc).analyticAt hpac
  have hPKW_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsKW b c z) 0 := hP2_an.mul hKW_an
  set c_pZ : ℂ := χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set c_mZ : ℂ := (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
    starRingEnd ℂ χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set p0 : ℂ := -(c_pZ / χ₀) + c_mZ / starRingEnd ℂ χ₀
  set p1 : ℂ := c_pZ / (χ₀ * starRingEnd ℂ χ₀) - c_mZ / (starRingEnd ℂ χ₀ * χ₀)
  set C_PKW : ℝ := 6 * C_ZW * Real.sqrt 2 + 6 * C_ZW + 2 * (C_PZS / ‖χ₀‖) + 1
  refine ⟨C_PKW, by dsimp only [C_PKW]; positivity, fun r ↦ ?_⟩
  rcases r with _ | _ | r
  · simp only [Nat.cast_zero, zero_add, Real.sqrt_one, pow_zero, mul_one, div_one]
    have h0 := taylorCoeff_tsP2_mul_bound hb.ne' hc hCZW_pos.le hKW_an hCKW 0
    simp only [pow_zero, div_one] at h0
    have hnn : 0 ≤ 6 * C_ZW * Real.sqrt 2 + 2 * (C_PZS / ‖χ₀‖) := by positivity
    exact h0.trans (by dsimp only [C_PKW]; linarith)
  · simp only [zero_add, Nat.cast_one, pow_one]
    have h1 := taylorCoeff_tsP2_mul_bound hb.ne' hc hCZW_pos.le hKW_an hCKW 1
    rw [pow_one, hχ'] at h1
    have hs2_pos : 0 < Real.sqrt (1 + 1) := Real.sqrt_pos.mpr (by norm_num)
    have hnn : 0 ≤ 6 * C_ZW + 2 * (C_PZS / ‖χ₀‖) + 1 := by positivity
    calc
      ‖tsTaylorCoeff (fun z ↦ tsP2 b c z * tsKW b c z) 1‖ ≤ (6 * C_ZW) / ‖χ₀‖ := h1
      _ = (6 * C_ZW * Real.sqrt 2) / (Real.sqrt (1 + 1) * ‖χ₀‖) := by
          rw [show (1 : ℝ) + 1 = 2 by norm_num]; field_simp [hs2_pos.ne']
      _ ≤ C_PKW / (Real.sqrt (1 + 1) * ‖χ₀‖) :=
          div_le_div_of_nonneg_right (by dsimp only [C_PKW]; linarith) (by positivity)
  · have hev_zPKW : (fun z ↦ z * (tsP2 b c z * tsKW b c z)) =ᶠ[𝓝 0]
        fun z ↦ ((p0 + p1 * z) - tsAlpha2 b c * tsP2 b c z) + tsP2 b c z * tsZSub b c z := by
      filter_upwards [hpac] with z hz
      obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
      have hd1' : χ₀ - z ≠ 0 := hd1
      have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
      have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hZ_rel : z * tsKW b c z = tsZ b c z - tsAlpha2 b c := mul_tsKW_eq hb hc z
      have hPZ : tsP2 b c z * tsZ b c z = (p0 + p1 * z) + tsP2 b c z * tsZSub b c z := by
        dsimp only [p0, p1, c_pZ, c_mZ]; rw [tsZSub_def, tsP2_def, hχ']
        generalize tsZ b c z = Zv
        field_simp [hχ_ne, hχb_ne, hd1', hd2', hs2_ne, hpi_ne]; ring
      calc
        z * (tsP2 b c z * tsKW b c z) = tsP2 b c z * (z * tsKW b c z) := by ring
        _ = tsP2 b c z * tsZ b c z - tsAlpha2 b c * tsP2 b c z := by rw [hZ_rel]; ring
        _ = ((p0 + p1 * z) - tsAlpha2 b c * tsP2 b c z) + tsP2 b c z * tsZSub b c z := by
            rw [hPZ]; ring
    have hpoly_an : AnalyticAt ℂ (fun z ↦ (p0 + p1 * z) - tsAlpha2 b c * tsP2 b c z) 0 :=
      (analyticAt_const.add (analyticAt_const.mul hid_an)).sub (analyticAt_const.mul hP2_an)
    have hPZS_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsZSub b c z) 0 := hP2_an.mul hZS_an
    have hvan :
        tsTaylorCoeff (fun z ↦ (p0 + p1 * z) - tsAlpha2 b c * tsP2 b c z) (r + 3) = 0 := by
      have hp_an : AnalyticAt ℂ (fun z ↦ p0 + p1 * z) 0 :=
        analyticAt_const.add (analyticAt_const.mul hid_an)
      have haP_an : AnalyticAt ℂ (fun z ↦ tsAlpha2 b c * tsP2 b c z) 0 :=
        analyticAt_const.mul hP2_an
      have hp1_an : AnalyticAt ℂ (fun z ↦ p1 * z) 0 := analyticAt_const.mul hid_an
      rw [tsTaylorCoeff_sub hp_an haP_an (r + 3),
        tsTaylorCoeff_add analyticAt_const hp1_an (r + 3), tsTaylorCoeff_const _ (r + 3),
        tsTaylorCoeff_const_mul _ hid_an (r + 3), tsTaylorCoeff_const_mul _ hP2_an (r + 3),
        (tsP2_taylorCoeff_bound_and_vanish hb.ne' hc).2 (r + 3) (by omega)]
      have hid3 : tsTaylorCoeff (fun z : ℂ ↦ z) (r + 3) = 0 := by
        rw [tsTaylorCoeff_def, iteratedDeriv_succ', iteratedDeriv_succ']; simp
      simp [hid3]
    rw [← tsTaylorCoeff_mul_id hPKW_an (r + 2), tsTaylorCoeff_congr_nhds hev_zPKW,
      tsTaylorCoeff_add hpoly_an hPZS_an (r + 3), hvan, zero_add]
    have hsq_le : Real.sqrt (((r + 2 : ℕ) : ℝ) + 1) ≤ Real.sqrt (((r + 3 : ℕ) : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hnn1 : 0 ≤ 6 * C_ZW * Real.sqrt 2 + 6 * C_ZW + 1 := by positivity
    have hnn2 : 0 ≤ C_PZS / ‖χ₀‖ := by positivity
    calc
      ‖tsTaylorCoeff (fun z ↦ tsP2 b c z * tsZSub b c z) (r + 3)‖
        ≤ C_PZS / (Real.sqrt (((r + 3 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (r + 3)) := hCPZS (r + 3)
      _ ≤ C_PZS / (Real.sqrt (((r + 2 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (r + 3)) :=
          div_le_div_of_nonneg_left hCPZS_pos.le (by positivity)
            (mul_le_mul_of_nonneg_right hsq_le (by positivity))
      _ = (C_PZS / ‖χ₀‖) / (Real.sqrt (((r + 2 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (r + 2)) := by
          rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]
          field_simp [hR₀.ne',
            (Real.sqrt_pos.mpr (show (0 : ℝ) < ((r + 2 : ℕ) : ℝ) + 1 by positivity)).ne']
      _ ≤ C_PKW / (Real.sqrt (((r + 2 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (r + 2)) :=
          div_le_div_of_nonneg_right (by dsimp only [C_PKW]; linarith) (by positivity)

private lemma exists_tsYComp_two_sub_pole2_whalf_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_yc2 > 0, ∀ j : ℕ,
      ‖tsYComp b c 2 j - (tsDPPlus2 b c j + starRingEnd ℂ (tsDPPlus2 b c j))‖ ≤
        C_yc2 * tsWHalf b c 2 j := by
  obtain ⟨C_ZSub, hCZSub_pos, hCZSub⟩ := exists_tsZSub_bound hb hc
  obtain ⟨C_PKW, hCPKW_pos, hPKW⟩ := exists_tsP2_mul_tsKW_sqrt_bound hb hc
  obtain ⟨hP2_coeff, _⟩ := tsP2_taylorCoeff_bound_and_vanish hb.ne' hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  set c_p : ℂ := (1 - χ₀ / starRingEnd ℂ χ₀) / 16
  set c_pZ : ℂ := χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set c_mZ : ℂ := (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
    starRingEnd ℂ χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set g0 : ℂ := 1 / χ₀
  set g1 : ℂ := -(1 / (χ₀ * starRingEnd ℂ χ₀))
  set G_B : ℂ → ℂ := fun z ↦ (g0 + g1 * z) * tsZSub b c z
  set d0 : ℂ := -(1 / χ₀ + 1 / starRingEnd ℂ χ₀)
  set d1 : ℂ := 2 / (χ₀ * starRingEnd ℂ χ₀)
  set c_s1 : ℂ := -2 * c_pZ / (χ₀ * starRingEnd ℂ χ₀) + c_mZ / (χ₀ * starRingEnd ℂ χ₀)
  set F_s1 : ℂ → ℂ := fun z ↦
    c_s1 - (d0 + d1 * z) * tsZSub b c z - tsP2 b c z * tsKW b c z
  set rem_gen : ℂ → ℂ := fun z ↦
    (tsAmp 2 : ℂ) * (deriv G_B z + F_s1 z * (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) +
      (c_mZ / (χ₀ * starRingEnd ℂ χ₀)) * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) +
      ((0 : ℂ) - (tsAlpha2 b c / χ₀ ^ 2) * tsP2 b c z))
  have hamp2_eq : (tsAmp 2 : ℂ) * (-2 * (c_pZ / χ₀) * (1 - χ₀ / starRingEnd ℂ χ₀)) =
      -(15 / 16 : ℂ) * c_p := by
    have h2 : tsAmp 2 = (15 / 128 : ℝ) * Real.sqrt 2 * Real.pi := by
      rw [tsAmp_def 2, tsInnerCoeff_succ 1, tsInnerCoeff_succ 0, tsInnerCoeff_zero]; ring
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [h2]; dsimp only [c_pZ, c_p]; push_cast
    field_simp [hχ_ne, hχb_ne, hs2_ne, hpi_ne]; ring
  have hev_rem : (fun z ↦ z * tsYPlusGen b c 2 z -
      (-(15 / 16 : ℂ) * c_p * (χ₀ - z) ^ (-((2 : ℕ) : ℤ)))) =ᶠ[𝓝 0] rem_gen := by
    filter_upwards [hpac] with z hz
    rw [mul_id_tsYPlusGen_eq hb hc (le_refl 2) hz]
    obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1' : χ₀ - z ≠ 0 := hd1
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    -- Compute `deriv (fun w ↦ tsZ b c w * (χ₀ - w)^{-1}) z` via `tsZSub`
    have hev_Z1 : (fun w ↦ tsZ b c w * (χ₀ - w) ^ (-((1 : ℕ) : ℤ))) =ᶠ[𝓝 z]
        fun w ↦ -c_pZ * (χ₀ - w) ^ (-((2 : ℕ) : ℤ)) +
          c_mZ * ((starRingEnd ℂ χ₀ - w) ^ (-((1 : ℕ) : ℤ)) * (χ₀ - w) ^ (-((1 : ℕ) : ℤ))) +
          tsZSub b c w * (χ₀ - w) ^ (-((1 : ℕ) : ℤ)) := by
      filter_upwards [(isOpen_tsShrunkPacMan hb hc).mem_nhds hz] with w hw
      obtain ⟨hw1, hw2⟩ := tsSub_chi0_ne_zero hb hc hw
      have hw1' : χ₀ - w ≠ 0 := hw1
      have hw2' : starRingEnd ℂ χ₀ - w ≠ 0 := hw2
      dsimp only [c_pZ, c_mZ]; rw [tsZSub_def, hχ']
      simp only [Nat.cast_one, Nat.cast_ofNat, zpow_neg, zpow_ofNat]
      generalize tsZ b c w = Zw
      field_simp [hw1', hw2', hs2_ne, hpi_ne]; ring
    have hd_sub1 : HasDerivAt (fun w : ℂ ↦ χ₀ - w) (-1) z :=
      ((hasDerivAt_const z χ₀).sub (hasDerivAt_id' z)).congr_deriv (by ring)
    have hd_sub2 : HasDerivAt (fun w : ℂ ↦ starRingEnd ℂ χ₀ - w) (-1) z :=
      ((hasDerivAt_const z (starRingEnd ℂ χ₀)).sub (hasDerivAt_id' z)).congr_deriv (by ring)
    have hd_p1 : HasDerivAt (fun w ↦ (χ₀ - w) ^ (-((1 : ℕ) : ℤ)))
        ((χ₀ - z) ^ (-((2 : ℕ) : ℤ))) z :=
      ((hasDerivAt_zpow (-((1 : ℕ) : ℤ)) (χ₀ - z) (Or.inl hd1')).comp z hd_sub1).congr_deriv
        (by norm_num)
    have hd_pb1 : HasDerivAt (fun w ↦ (starRingEnd ℂ χ₀ - w) ^ (-((1 : ℕ) : ℤ)))
        ((starRingEnd ℂ χ₀ - z) ^ (-((2 : ℕ) : ℤ))) z :=
      ((hasDerivAt_zpow (-((1 : ℕ) : ℤ)) (starRingEnd ℂ χ₀ - z) (Or.inl hd2')).comp z
        hd_sub2).congr_deriv (by norm_num)
    have hd_p2 : HasDerivAt (fun w ↦ (χ₀ - w) ^ (-((2 : ℕ) : ℤ)))
        (2 * (χ₀ - z) ^ (-((3 : ℕ) : ℤ))) z :=
      ((hasDerivAt_zpow (-((2 : ℕ) : ℤ)) (χ₀ - z) (Or.inl hd1')).comp z hd_sub1).congr_deriv
        (by norm_num)
    have hd_ZS : HasDerivAt (tsZSub b c) (deriv (tsZSub b c) z) z :=
      ((differentiableOn_tsZSub hb hc).differentiableAt
        ((isOpen_tsShrunkPacMan hb hc).mem_nhds hz)).hasDerivAt
    have hd_Z1_val : deriv (fun w ↦ tsZ b c w * (χ₀ - w) ^ (-((1 : ℕ) : ℤ))) z =
        -c_pZ * (2 * (χ₀ - z) ^ (-((3 : ℕ) : ℤ))) +
        c_mZ * ((starRingEnd ℂ χ₀ - z) ^ (-((2 : ℕ) : ℤ)) * (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) +
          (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) * (χ₀ - z) ^ (-((2 : ℕ) : ℤ))) +
        (deriv (tsZSub b c) z * (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) +
          tsZSub b c z * (χ₀ - z) ^ (-((2 : ℕ) : ℤ))) := by
      rw [hev_Z1.deriv_eq]
      exact (((hd_p2.const_mul (-c_pZ)).add
        ((hd_pb1.mul hd_p1).const_mul c_mZ)).add (hd_ZS.mul hd_p1)).deriv
    have hd_GB : deriv G_B z =
        g1 * tsZSub b c z + (g0 + g1 * z) * deriv (tsZSub b c) z := by
      have hd_g : HasDerivAt (fun w : ℂ ↦ g0 + g1 * w) g1 z :=
        ((hasDerivAt_const z g0).add ((hasDerivAt_id' z).const_mul g1)).congr_deriv (by ring)
      exact (hd_g.mul hd_ZS).deriv
    rw [show (2 - 1 : ℕ) = 1 by omega, hχ', hd_Z1_val]
    dsimp only [rem_gen, F_s1, c_s1, d0, d1, g0, g1] at hd_GB ⊢
    rw [hd_GB, ← hamp2_eq, tsP2_def, hχ']
    simp only [Nat.cast_one, Nat.cast_ofNat, zpow_neg, zpow_ofNat]
    generalize deriv (tsZSub b c) z = dZSv
    generalize tsZSub b c z = ZSv
    generalize tsKW b c z = KWv
    generalize tsAlpha2 b c = al2
    field_simp [hχ_ne, hχb_ne, hd1', hd2']
    ring
  -- Analyticity and bounds on the 4 pieces inside `rem_gen`
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hZS_an : AnalyticAt ℂ (tsZSub b c) 0 := (differentiableOn_tsZSub hb hc).analyticAt hpac
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
  have hchi1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
  have hchib1_an : AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχb_ne)
  have hchi2_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((2 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
  have hGB_an : AnalyticAt ℂ G_B 0 :=
    (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZS_an
  set C_GB : ℝ := (‖g0‖ + 2 * ‖g1‖ * ‖χ₀‖) * C_ZSub + 1
  have hGB_bd : ∀ r : ℕ, ‖tsTaylorCoeff G_B r‖ ≤ C_GB / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) :=
    fun r ↦ (taylorCoeff_deg1_mul_sqrt_bound hR₀ hCZSub_pos.le g0 g1 hZS_an hCZSub r).trans
      (div_le_div_of_nonneg_right (by dsimp only [C_GB]; linarith) (by positivity))
  set C_Fs1 : ℝ := ‖c_s1‖ + (‖d0‖ + 2 * ‖d1‖ * ‖χ₀‖) * C_ZSub + C_PKW
  have hFs1_an : AnalyticAt ℂ F_s1 0 :=
    (analyticAt_const.sub ((analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZS_an)).sub
      (hP2_an.mul hKW_an)
  have hFs1_bd : ∀ r : ℕ,
      ‖tsTaylorCoeff F_s1 r‖ ≤ C_Fs1 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
    intro r; dsimp only [F_s1]
    have hdZS_an : AnalyticAt ℂ (fun z ↦ (d0 + d1 * z) * tsZSub b c z) 0 :=
      (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZS_an
    have h12_an : AnalyticAt ℂ (fun z ↦ c_s1 - (d0 + d1 * z) * tsZSub b c z) 0 :=
      analyticAt_const.sub hdZS_an
    have hPKW_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsKW b c z) 0 := hP2_an.mul hKW_an
    rw [tsTaylorCoeff_sub h12_an hPKW_an r, tsTaylorCoeff_sub analyticAt_const hdZS_an r,
      tsTaylorCoeff_const _ r]
    have hb1 : ‖(if r = 0 then c_s1 else 0)‖ ≤
        ‖c_s1‖ / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · simp only [hr0, ↓reduceIte, norm_zero]; positivity
    have hb2 := taylorCoeff_deg1_mul_sqrt_bound hR₀ hCZSub_pos.le d0 d1 hZS_an hCZSub r
    have hb3 := hPKW r
    have ht1 := norm_sub_le
      ((if r = 0 then c_s1 else 0) - tsTaylorCoeff (fun z ↦ (d0 + d1 * z) * tsZSub b c z) r)
      (tsTaylorCoeff (fun z ↦ tsP2 b c z * tsKW b c z) r)
    have ht2 := norm_sub_le (if r = 0 then c_s1 else 0)
      (tsTaylorCoeff (fun z ↦ (d0 + d1 * z) * tsZSub b c z) r)
    have hcomb : ‖c_s1‖ / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) +
        ((‖d0‖ + 2 * ‖d1‖ * ‖χ₀‖) * C_ZSub) / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) +
        C_PKW / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) =
        C_Fs1 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by dsimp only [C_Fs1]; ring
    linarith
  set C_in : ℝ := 2 * C_GB * ‖χ₀‖ / Real.sqrt Real.pi +
    4 * C_Fs1 * ‖χ₀‖ / Real.sqrt Real.pi +
    (‖c_mZ / (χ₀ * starRingEnd ℂ χ₀)‖ / ‖χ₀‖ ^ 2 +
      2 * ‖tsAlpha2 b c / χ₀ ^ 2‖ / ‖χ₀‖) * (2 * ‖χ₀‖ ^ 3 / Real.sqrt Real.pi)
  set C_yc2 : ℝ := 2 * |tsAmp 2| * C_in + 1
  refine ⟨C_yc2, by dsimp only [C_yc2, C_in, C_GB, C_Fs1]; positivity, fun j ↦ ?_⟩
  rw [tsYComp_eq_add_conj_gen hb hc (le_refl 2) j]
  have hdiff_c : (tsTaylorCoeff (tsYPlusGen b c 2) j +
      starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c 2) j)) -
      (tsDPPlus2 b c j + starRingEnd ℂ (tsDPPlus2 b c j)) =
      (tsTaylorCoeff (tsYPlusGen b c 2) j - tsDPPlus2 b c j) +
        starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c 2) j - tsDPPlus2 b c j) := by
    simp only [map_sub]; ring
  rw [hdiff_c]
  have h2n : ‖(tsTaylorCoeff (tsYPlusGen b c 2) j - tsDPPlus2 b c j) +
      starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c 2) j - tsDPPlus2 b c j)‖ ≤
      2 * ‖tsTaylorCoeff (tsYPlusGen b c 2) j - tsDPPlus2 b c j‖ := by
    have ht := norm_add_le (tsTaylorCoeff (tsYPlusGen b c 2) j - tsDPPlus2 b c j)
      (starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c 2) j - tsDPPlus2 b c j))
    rwa [Complex.norm_conj, ← two_mul] at ht
  -- Identify `tsTaylorCoeff (tsYPlusGen b c 2) j - tsDPPlus2 b c j` with `[z^{j+1}] rem_gen`
  have hY2_an : AnalyticAt ℂ (tsYPlusGen b c 2) 0 :=
    (differentiableOn_tsYPlusGen hb hc 2).analyticAt hpac
  have hzY2_an : AnalyticAt ℂ (fun z ↦ z * tsYPlusGen b c 2 z) 0 := hid_an.mul hY2_an
  have hdp_an : AnalyticAt ℂ (fun z ↦ -(15 / 16 : ℂ) * c_p * (χ₀ - z) ^ (-((2 : ℕ) : ℤ))) 0 :=
    analyticAt_const.mul hchi2_an
  have hdp_eq : tsDPPlus2 b c j =
      tsTaylorCoeff (fun z ↦ -(15 / 16 : ℂ) * c_p * (χ₀ - z) ^ (-((2 : ℕ) : ℤ))) (j + 1) := by
    rw [tsTaylorCoeff_const_mul _ hchi2_an (j + 1),
      tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ 2) (j + 1)]
    have hg : Real.Gamma (((2 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) /
        (Real.Gamma ((2 : ℕ) : ℝ) * (((j + 1).factorial : ℕ) : ℝ)) = ((j + 2 : ℕ) : ℝ) := by
      have htop : Real.Gamma (((2 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) =
          (((j + 2).factorial : ℕ) : ℝ) := by
        have hrw : ((2 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) + 1 := by
          push_cast; ring
        rw [hrw, Real.Gamma_nat_eq_factorial]
      have hbot : Real.Gamma ((2 : ℕ) : ℝ) = 1 := by
        rw [show ((2 : ℕ) : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
          mul_one]
      have hf : ((j + 2).factorial : ℝ) =
          ((j + 2 : ℕ) : ℝ) * (((j + 1).factorial : ℕ) : ℝ) := by
        rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [htop, hbot, one_mul, hf,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    rw [hg, Complex.ofReal_natCast, show 2 + (j + 1) = j + 3 by omega]
    dsimp only [tsDPPlus2, c_p]; rw [hχ']; ring
  have hrem_coeff : tsTaylorCoeff (tsYPlusGen b c 2) j - tsDPPlus2 b c j =
      tsTaylorCoeff rem_gen (j + 1) := by
    rw [← tsTaylorCoeff_mul_id hY2_an j, hdp_eq, ← tsTaylorCoeff_sub hzY2_an hdp_an (j + 1),
      tsTaylorCoeff_congr_nhds hev_rem]
  refine h2n.trans ?_
  rw [hrem_coeff]
  set r1 : ℂ → ℂ := deriv G_B
  set r2 : ℂ → ℂ := fun z ↦ F_s1 z * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))
  set r3 : ℂ → ℂ := fun z ↦
    (c_mZ / (χ₀ * starRingEnd ℂ χ₀)) * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))
  set r4 : ℂ → ℂ := fun z ↦ (0 : ℂ) - (tsAlpha2 b c / χ₀ ^ 2) * tsP2 b c z
  have hr1_an : AnalyticAt ℂ r1 0 := hGB_an.deriv
  have hr2_an : AnalyticAt ℂ r2 0 := hFs1_an.mul hchi1_an
  have hr3_an : AnalyticAt ℂ r3 0 := analyticAt_const.mul hchib1_an
  have hr4_an : AnalyticAt ℂ r4 0 := analyticAt_const.sub (analyticAt_const.mul hP2_an)
  have hr12_an : AnalyticAt ℂ (fun z ↦ r1 z + r2 z) 0 := hr1_an.add hr2_an
  have hr123_an : AnalyticAt ℂ (fun z ↦ r1 z + r2 z + r3 z) 0 := hr12_an.add hr3_an
  have hr_sum_an : AnalyticAt ℂ (fun z ↦ r1 z + r2 z + r3 z + r4 z) 0 := hr123_an.add hr4_an
  have hrem_eq : rem_gen = fun z ↦ (tsAmp 2 : ℂ) * (r1 z + r2 z + r3 z + r4 z) := rfl
  rw [hrem_eq, tsTaylorCoeff_const_mul _ hr_sum_an (j + 1), norm_mul, Complex.norm_real,
    Real.norm_eq_abs,
    tsTaylorCoeff_add hr123_an hr4_an (j + 1),
    tsTaylorCoeff_add hr12_an hr3_an (j + 1),
    tsTaylorCoeff_add hr1_an hr2_an (j + 1)]
  -- Bound `r1` (`deriv G_B`)
  have hb_r1 : ‖tsTaylorCoeff r1 (j + 1)‖ ≤
      (2 * C_GB * ‖χ₀‖ / Real.sqrt Real.pi) * tsWHalf b c 2 j := by
    dsimp only [r1]
    rw [tsTaylorCoeff_deriv, norm_mul, Complex.norm_natCast]
    have hgb2 := hGB_bd (j + 2)
    have hsq_div : ((j + 1 + 1 : ℕ) : ℝ) / Real.sqrt (((j + 2 : ℕ) : ℝ) + 1) ≤
        Real.sqrt ((2 + j : ℕ) : ℝ) := by
      have hs_pos : 0 < Real.sqrt (((j + 2 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hs_pos]
      have h1 : Real.sqrt ((2 + j : ℕ) : ℝ) ≤ Real.sqrt (((j + 2 : ℕ) : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have h2 : Real.sqrt ((2 + j : ℕ) : ℝ) * Real.sqrt ((2 + j : ℕ) : ℝ) =
          ((j + 1 + 1 : ℕ) : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; ring
      exact h2.symm.trans_le (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
    have hwh := sqrt_mul_factorial_sub_one_le_tsWHalf hb.ne' hc (by omega : 1 ≤ 2) j
    rw [hχ', show 2 + j - 1 = j + 1 by omega] at hwh
    have hwh' : Real.sqrt ((2 + j : ℕ) : ℝ) * (1 / ‖χ₀‖ ^ (2 + j + 1)) ≤
        (2 / Real.sqrt Real.pi) * tsWHalf b c 2 j := by
      refine (le_of_eq ?_).trans hwh
      have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hj1f, hR₀.ne']
    calc
      ((j + 1 + 1 : ℕ) : ℝ) * ‖tsTaylorCoeff G_B (j + 2)‖
        ≤ ((j + 1 + 1 : ℕ) : ℝ) * (C_GB / (Real.sqrt (((j + 2 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (j + 2))) :=
          mul_le_mul_of_nonneg_left hgb2 (Nat.cast_nonneg _)
      _ = (C_GB * ‖χ₀‖) *
            ((((j + 1 + 1 : ℕ) : ℝ) / Real.sqrt (((j + 2 : ℕ) : ℝ) + 1)) *
              (1 / ‖χ₀‖ ^ (2 + j + 1))) := by
          have hp : ‖χ₀‖ ^ (2 + j + 1) = ‖χ₀‖ * ‖χ₀‖ ^ (j + 2) := by
            rw [← pow_succ', show j + 2 + 1 = 2 + j + 1 by omega]
          rw [hp]; field_simp [hR₀.ne',
            (Real.sqrt_pos.mpr (show (0 : ℝ) < ((j + 2 : ℕ) : ℝ) + 1 by positivity)).ne']
      _ ≤ (C_GB * ‖χ₀‖) * (Real.sqrt ((2 + j : ℕ) : ℝ) * (1 / ‖χ₀‖ ^ (2 + j + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq_div (by positivity))
            (by dsimp only [C_GB]; positivity)
      _ ≤ (C_GB * ‖χ₀‖) * ((2 / Real.sqrt Real.pi) * tsWHalf b c 2 j) :=
          mul_le_mul_of_nonneg_left hwh' (by dsimp only [C_GB]; positivity)
      _ = (2 * C_GB * ‖χ₀‖ / Real.sqrt Real.pi) * tsWHalf b c 2 j := by ring
  -- Bound `r2` (`F_s1 * (χ₀ - z)^{-1}`)
  have hb_r2 : ‖tsTaylorCoeff r2 (j + 1)‖ ≤
      (4 * C_Fs1 * ‖χ₀‖ / Real.sqrt Real.pi) * tsWHalf b c 2 j := by
    dsimp only [r2]
    have h := inv_sqrt_conv_inv_sub_pow_bound hb.ne' hc
      (by dsimp only [C_Fs1]; positivity) hFs1_an hFs1_bd (le_refl 2) le_rfl le_rfl j
    rw [hχ', show 2 - 1 = 1 by omega, pow_one] at h
    exact h
  -- Bound `r3` + `r4` (`O(1 / ‖χ₀‖^j)`)
  have hwh_pow := inv_pow_le_tsWHalf hb.ne' hc (le_refl 2) j
  rw [hχ'] at hwh_pow
  have hb_r3 : ‖tsTaylorCoeff r3 (j + 1)‖ ≤
      ((‖c_mZ / (χ₀ * starRingEnd ℂ χ₀)‖ / ‖χ₀‖ ^ 2) *
        (2 * ‖χ₀‖ ^ 3 / Real.sqrt Real.pi)) * tsWHalf b c 2 j := by
    dsimp only [r3]
    rw [tsTaylorCoeff_const_mul _ hchib1_an (j + 1),
      tsTaylorCoeff_inv_sub_pow hχb_ne le_rfl (j + 1), norm_mul]
    have hg1 : Real.Gamma (((1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) /
        (Real.Gamma ((1 : ℕ) : ℝ) * (((j + 1).factorial : ℕ) : ℝ)) = 1 := by
      rw [Nat.cast_one, Real.Gamma_one, one_mul,
        show (1 : ℝ) + ((j + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 by ring,
        Real.Gamma_nat_eq_factorial, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    rw [hg1, Complex.ofReal_one, norm_div 1, norm_one, Complex.norm_pow, Complex.norm_conj]
    have hrw : ‖c_mZ / (χ₀ * starRingEnd ℂ χ₀)‖ * (1 / ‖χ₀‖ ^ (1 + (j + 1))) =
        (‖c_mZ / (χ₀ * starRingEnd ℂ χ₀)‖ / ‖χ₀‖ ^ 2) * (1 / ‖χ₀‖ ^ j) := by
      have hp : ‖χ₀‖ ^ (1 + (j + 1)) = ‖χ₀‖ ^ 2 * ‖χ₀‖ ^ j := by
        rw [← pow_add, show 1 + (j + 1) = 2 + j by omega]
      rw [hp]; field_simp [hR₀.ne']
    rw [hrw]
    exact (mul_le_mul_of_nonneg_left hwh_pow (by positivity)).trans_eq (by ring)
  have hb_r4 : ‖tsTaylorCoeff r4 (j + 1)‖ ≤
      ((2 * ‖tsAlpha2 b c / χ₀ ^ 2‖ / ‖χ₀‖) *
        (2 * ‖χ₀‖ ^ 3 / Real.sqrt Real.pi)) * tsWHalf b c 2 j := by
    dsimp only [r4]
    have hcP2_an : AnalyticAt ℂ (fun z ↦ (tsAlpha2 b c / χ₀ ^ 2) * tsP2 b c z) 0 :=
      analyticAt_const.mul hP2_an
    rw [tsTaylorCoeff_sub analyticAt_const hcP2_an (j + 1), tsTaylorCoeff_const _ (j + 1),
      tsTaylorCoeff_const_mul _ hP2_an (j + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, norm_neg, norm_mul]
    have hp2_j := hP2_coeff (j + 1)
    have h1 : ‖tsAlpha2 b c / χ₀ ^ 2‖ * ‖tsTaylorCoeff (tsP2 b c) (j + 1)‖ ≤
        (2 * ‖tsAlpha2 b c / χ₀ ^ 2‖ / ‖χ₀‖) * (1 / ‖χ₀‖ ^ j) := by
      refine (mul_le_mul_of_nonneg_left hp2_j (norm_nonneg _)).trans_eq ?_
      rw [pow_succ ‖χ₀‖ j]; field_simp [hR₀.ne']
    exact (h1.trans (mul_le_mul_of_nonneg_left hwh_pow (by positivity))).trans_eq (by ring)
  have ht1 := norm_add_le
    (tsTaylorCoeff r1 (j + 1) + tsTaylorCoeff r2 (j + 1) + tsTaylorCoeff r3 (j + 1))
    (tsTaylorCoeff r4 (j + 1))
  have ht2 := norm_add_le (tsTaylorCoeff r1 (j + 1) + tsTaylorCoeff r2 (j + 1))
    (tsTaylorCoeff r3 (j + 1))
  have ht3 := norm_add_le (tsTaylorCoeff r1 (j + 1)) (tsTaylorCoeff r2 (j + 1))
  have hsum_in : ‖tsTaylorCoeff r1 (j + 1) + tsTaylorCoeff r2 (j + 1) +
      tsTaylorCoeff r3 (j + 1) + tsTaylorCoeff r4 (j + 1)‖ ≤ C_in * tsWHalf b c 2 j := by
    have hcomb_in : (2 * C_GB * ‖χ₀‖ / Real.sqrt Real.pi) * tsWHalf b c 2 j +
        (4 * C_Fs1 * ‖χ₀‖ / Real.sqrt Real.pi) * tsWHalf b c 2 j +
        ((‖c_mZ / (χ₀ * starRingEnd ℂ χ₀)‖ / ‖χ₀‖ ^ 2) *
          (2 * ‖χ₀‖ ^ 3 / Real.sqrt Real.pi)) * tsWHalf b c 2 j +
        ((2 * ‖tsAlpha2 b c / χ₀ ^ 2‖ / ‖χ₀‖) *
          (2 * ‖χ₀‖ ^ 3 / Real.sqrt Real.pi)) * tsWHalf b c 2 j =
        C_in * tsWHalf b c 2 j := by dsimp only [C_in]; ring
    linarith
  have hm_amp := mul_le_mul_of_nonneg_left hsum_in (abs_nonneg (tsAmp 2))
  have hwh_nn := (tsWHalf_pos hb.ne' hc 2 j).le
  have hcomb_yc2 : 2 * (|tsAmp 2| * (C_in * tsWHalf b c 2 j)) + tsWHalf b c 2 j =
      C_yc2 * tsWHalf b c 2 j := by dsimp only [C_yc2]; ring
  linarith

/-- Telescoping bound on the cross-pole geometric sum
`∑_{r=1}^j 1 / (χ_1^{r+1} χ_2^{j+2-r})`. -/
private lemma cross_pole_geom_sum_bound {χ₁ χ₂ : ℂ} (h₁ : χ₁ ≠ 0) (h₂ : χ₂ ≠ 0)
    (hdiff : χ₂ - χ₁ ≠ 0) (heq_norm : ‖χ₂‖ = ‖χ₁‖) (j : ℕ) :
    ‖∑ r ∈ Finset.Icc 1 j, (1 : ℂ) / (χ₁ ^ (r + 1) * χ₂ ^ (j + 2 - r))‖ ≤
      (2 / (‖χ₂ - χ₁‖ * ‖χ₁‖ ^ 2)) * (1 / ‖χ₁‖ ^ j) := by
  have hR : 0 < ‖χ₁‖ := norm_pos_iff.mpr h₁
  have hd_pos : 0 < ‖χ₂ - χ₁‖ := norm_pos_iff.mpr hdiff
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, norm_zero]; positivity
  · have htel : (χ₂ - χ₁) * ∑ r ∈ Finset.Icc 1 j, (1 : ℂ) / (χ₁ ^ (r + 1) * χ₂ ^ (j + 2 - r)) =
        ∑ r ∈ Finset.Icc 1 j,
          ((1 : ℂ) / (χ₁ ^ (r + 1) * χ₂ ^ (j + 1 - r)) -
            (1 : ℂ) / (χ₁ ^ r * χ₂ ^ (j + 2 - r))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ j := (Finset.mem_Icc.mp hr).2
      have hp1 : χ₁ ^ (r + 1) = χ₁ ^ r * χ₁ := pow_succ χ₁ r
      have hp2 : χ₂ ^ (j + 2 - r) = χ₂ ^ (j + 1 - r) * χ₂ := by
        rw [show j + 2 - r = (j + 1 - r) + 1 by omega, pow_succ]
      rw [hp1, hp2]
      field_simp [h₁, h₂]
    have hsum_eval : ∀ K : ℕ, 1 ≤ K → K ≤ j →
        ∑ r ∈ Finset.Icc 1 K,
          ((1 : ℂ) / (χ₁ ^ (r + 1) * χ₂ ^ (j + 1 - r)) -
            (1 : ℂ) / (χ₁ ^ r * χ₂ ^ (j + 2 - r))) =
        (1 : ℂ) / (χ₁ ^ (K + 1) * χ₂ ^ (j + 1 - K)) -
          (1 : ℂ) / (χ₁ * χ₂ ^ (j + 1)) := by
      intro K hK1 hKj
      induction K, hK1 using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton, pow_one, show j + 2 - 1 = j + 1 by omega]
      | succ m hm1 ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih (by omega),
          show j + 2 - (m + 1) = j + 1 - m by omega]
        ring
    have heq_val : ∑ r ∈ Finset.Icc 1 j, (1 : ℂ) / (χ₁ ^ (r + 1) * χ₂ ^ (j + 2 - r)) =
        (χ₂ - χ₁)⁻¹ * ((1 : ℂ) / (χ₁ ^ (j + 1) * χ₂) - (1 : ℂ) / (χ₁ * χ₂ ^ (j + 1))) := by
      have h := hsum_eval j (by omega) le_rfl
      rw [show j + 1 - j = 1 by omega, pow_one] at h
      rw [htel.symm] at h
      calc
        ∑ r ∈ Finset.Icc 1 j, (1 : ℂ) / (χ₁ ^ (r + 1) * χ₂ ^ (j + 2 - r))
          = (χ₂ - χ₁)⁻¹ * ((χ₂ - χ₁) *
              ∑ r ∈ Finset.Icc 1 j, (1 : ℂ) / (χ₁ ^ (r + 1) * χ₂ ^ (j + 2 - r))) := by
            rw [inv_mul_cancel_left₀ hdiff]
        _ = (χ₂ - χ₁)⁻¹ * ((1 : ℂ) / (χ₁ ^ (j + 1) * χ₂) -
              (1 : ℂ) / (χ₁ * χ₂ ^ (j + 1))) := by rw [h]
    rw [heq_val, norm_mul, norm_inv]
    have ht := norm_sub_le ((1 : ℂ) / (χ₁ ^ (j + 1) * χ₂)) ((1 : ℂ) / (χ₁ * χ₂ ^ (j + 1)))
    rw [norm_div, norm_one, norm_mul, Complex.norm_pow, heq_norm,
      norm_div, norm_one, norm_mul, Complex.norm_pow, heq_norm] at ht
    have hp_a : ‖χ₁‖ ^ (j + 1) * ‖χ₁‖ = ‖χ₁‖ ^ 2 * ‖χ₁‖ ^ j := by
      rw [← pow_succ, ← pow_add, show j + 2 = 2 + j by omega]
    have hp_b : ‖χ₁‖ * ‖χ₁‖ ^ (j + 1) = ‖χ₁‖ ^ 2 * ‖χ₁‖ ^ j := by
      rw [← pow_succ', ← pow_add, show j + 2 = 2 + j by omega]
    rw [hp_a, hp_b] at ht
    calc
      ‖χ₂ - χ₁‖⁻¹ * ‖(1 : ℂ) / (χ₁ ^ (j + 1) * χ₂) - (1 : ℂ) / (χ₁ * χ₂ ^ (j + 1))‖
        ≤ ‖χ₂ - χ₁‖⁻¹ * (1 / (‖χ₁‖ ^ 2 * ‖χ₁‖ ^ j) + 1 / (‖χ₁‖ ^ 2 * ‖χ₁‖ ^ j)) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (2 / (‖χ₂ - χ₁‖ * ‖χ₁‖ ^ 2)) * (1 / ‖χ₁‖ ^ j) := by
          field_simp [hd_pos.ne', hR.ne']; ring

/-- Base case `m = 2` half-integer Darboux decay
`‖tsCompDefect b c 2 j‖ ≤ C_d2 * tsWHalf b c 2 j`. -/
theorem exists_tsCompDefect_two_whalf_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_d2 > 0, ∀ j : ℕ, ‖tsCompDefect b c 2 j‖ ≤ C_d2 * tsWHalf b c 2 j := by
  obtain ⟨C_yc2, hCyc2_pos, hCyc2⟩ := exists_tsYComp_two_sub_pole2_whalf_bound hb hc
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_Q0, hCQ0_pos, hCQ0⟩ := exists_tsQ0_coeff_bound hb hc
  obtain ⟨C_subA0, hCsubA0_pos, hCsubA0⟩ := exists_tsP2A0Sub_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨C_P2, hCP2_pos, hCP2⟩ := exists_tsP2InvCoeff_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  obtain ⟨_, him_lt⟩ := tsSingulant₀_im_bounds hb hc
  have hdiff_ne : starRingEnd ℂ χ₀ - χ₀ ≠ 0 := by
    intro h0; have him := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him; linarith
  have hdiff_ne' : χ₀ - starRingEnd ℂ χ₀ ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hdiff_ne).symm
  have hd_pos : 0 < ‖starRingEnd ℂ χ₀ - χ₀‖ := norm_pos_iff.mpr hdiff_ne
  have hd_eq : ‖χ₀ - starRingEnd ℂ χ₀‖ = ‖starRingEnd ℂ χ₀ - χ₀‖ := norm_sub_rev _ _
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  set c_p : ℂ := (1 - χ₀ / starRingEnd ℂ χ₀) / 16
  set c_m : ℂ := (1 - starRingEnd ℂ χ₀ / χ₀) / 16
  set R_1 : ℂ → ℂ := fun z ↦
    tsP2A0Sub b c z + (tsEigenvalue b c 1 : ℂ) * (tsP2 b c z * tsPsi b c z)
  set u1Pole : ℕ → ℂ := fun k ↦
    -1 / (16 * χ₀ ^ (k + 1)) - 1 / (16 * (starRingEnd ℂ χ₀) ^ (k + 1))
  set u1Rem : ℕ → ℂ := fun k ↦ tsU b c 1 k - u1Pole k
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hR1_an : AnalyticAt ℂ R_1 0 :=
    ((differentiableOn_tsP2A0Sub hb hc).analyticAt hpac).add
      (analyticAt_const.mul (((differentiableOn_tsP2 b c _).mul
        (differentiableOn_tsPsi hb hc)).analyticAt hpac))
  set C_R1 : ℝ := C_subA0 + ‖(tsEigenvalue b c 1 : ℂ)‖ * C_P
  have hR1_sqrt : ∀ r : ℕ,
      ‖tsTaylorCoeff R_1 r‖ ≤ C_R1 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
    intro r; dsimp only [R_1, C_R1]
    have hPPsi_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsPsi b c z) 0 :=
      hP2_an.mul ((differentiableOn_tsPsi hb hc).analyticAt hpac)
    have hwPPsi_an : AnalyticAt ℂ
        (fun z ↦ (tsEigenvalue b c 1 : ℂ) * (tsP2 b c z * tsPsi b c z)) 0 :=
      analyticAt_const.mul hPPsi_an
    rw [tsTaylorCoeff_add ((differentiableOn_tsP2A0Sub hb hc).analyticAt hpac) hwPPsi_an r,
      tsTaylorCoeff_const_mul _ hPPsi_an r, ← tsPCoeff_def]
    have ht := norm_add_le (tsTaylorCoeff (tsP2A0Sub b c) r)
      ((tsEigenvalue b c 1 : ℂ) * tsPCoeff b c r)
    rw [norm_mul] at ht
    have hm_le := mul_le_mul_of_nonneg_left (hCP r) (norm_nonneg (tsEigenvalue b c 1 : ℂ))
    have h1 := hCsubA0 r
    have hcomb : C_subA0 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) +
        ‖(tsEigenvalue b c 1 : ℂ)‖ * (C_P / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r)) =
        (C_subA0 + ‖(tsEigenvalue b c 1 : ℂ)‖ * C_P) /
          (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by ring
    linarith
  have hQ0_coeff : ∀ r : ℕ,
      tsTaylorCoeff (tsQ0 b c) (r + 1) =
        tsTaylorCoeff R_1 (r + 1) - c_p / χ₀ ^ (r + 2) - c_m / (starRingEnd ℂ χ₀) ^ (r + 2) := by
    intro r
    have hev_Q0 : tsQ0 b c =ᶠ[𝓝 0] fun z ↦
        R_1 z - c_p * (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) -
          c_m * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) := by
      filter_upwards [hpac] with z hz
      obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
      have hd1' : χ₀ - z ≠ 0 := hd1
      have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
      dsimp only [R_1, c_p, c_m]; rw [tsQ0_def, tsP2A0Sub_def, hχ']
      simp only [Nat.cast_one, zpow_neg_one]
      field_simp [hd1', hd2']; ring
    have hchi1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
    have hchib1_an : AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      (analyticAt_const.sub hid_an).zpow (by simpa using hχb_ne)
    have hp1_an : AnalyticAt ℂ (fun z ↦ c_p * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      analyticAt_const.mul hchi1_an
    have hp2_an : AnalyticAt ℂ (fun z ↦ c_m * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      analyticAt_const.mul hchib1_an
    have h12_an : AnalyticAt ℂ (fun z ↦ R_1 z - c_p * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      hR1_an.sub hp1_an
    rw [tsTaylorCoeff_congr_nhds hev_Q0, tsTaylorCoeff_sub h12_an hp2_an (r + 1),
      tsTaylorCoeff_sub hR1_an hp1_an (r + 1),
      tsTaylorCoeff_const_mul _ hchi1_an (r + 1), tsTaylorCoeff_const_mul _ hchib1_an (r + 1),
      tsTaylorCoeff_inv_sub_pow hχ_ne le_rfl (r + 1),
      tsTaylorCoeff_inv_sub_pow hχb_ne le_rfl (r + 1)]
    have hg1 : Real.Gamma (((1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ)) /
        (Real.Gamma ((1 : ℕ) : ℝ) * (((r + 1).factorial : ℕ) : ℝ)) = 1 := by
      rw [Nat.cast_one, Real.Gamma_one, one_mul,
        show (1 : ℝ) + ((r + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 by ring,
        Real.Gamma_nat_eq_factorial, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    rw [hg1, Complex.ofReal_one, show 1 + (r + 1) = r + 2 by omega]
    ring
  have hY1_eq_Q0 : ∀ q : ℕ, tsY b c 1 q = tsTaylorCoeff (tsQ0 b c) (q + 1) := fun q ↦ by
    rw [tsY_one_eq hb hc q, tsTaylorCoeff_tsQ0 hb hc (q + 1)]
  set C_u1 : ℝ := (2 * C_P2 * (C_R1 / ‖χ₀‖) + C_P2 / (8 * ‖χ₀‖ ^ 2)) * ‖χ₀‖ + 1
  have hu1Rem_bd : ∀ k : ℕ,
      ‖u1Rem (k + 1)‖ ≤ C_u1 / (Real.sqrt ((k : ℝ) + 1) * ‖χ₀‖ ^ (k + 1)) := by
    intro k
    set Q_pole : ℂ → ℂ := fun z ↦
      -(c_p / χ₀) * (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) -
        (c_m / starRingEnd ℂ χ₀) * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))
    have hchi1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
    have hchib1_an : AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      (analyticAt_const.sub hid_an).zpow (by simpa using hχb_ne)
    have hQp_an : AnalyticAt ℂ Q_pole 0 :=
      (analyticAt_const.mul hchi1_an).sub (analyticAt_const.mul hchib1_an)
    have hP2inv_an : AnalyticAt ℂ (fun z ↦ (tsP2 b c z)⁻¹) 0 :=
      hP2_an.inv (by rw [tsP2_def]; simp)
    have hY1_split : ∀ q : ℕ,
        tsY b c 1 q = tsTaylorCoeff R_1 (q + 1) + tsTaylorCoeff Q_pole q := by
      intro q
      rw [hY1_eq_Q0 q, hQ0_coeff q]
      dsimp only [Q_pole]
      have ha1 : AnalyticAt ℂ (fun z ↦ -(c_p / χ₀) * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
        analyticAt_const.mul hchi1_an
      have ha2 : AnalyticAt ℂ
          (fun z ↦ (c_m / starRingEnd ℂ χ₀) * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
        analyticAt_const.mul hchib1_an
      rw [tsTaylorCoeff_sub ha1 ha2 q, tsTaylorCoeff_const_mul _ hchi1_an q,
        tsTaylorCoeff_const_mul _ hchib1_an q,
        tsTaylorCoeff_inv_sub_pow hχ_ne le_rfl q, tsTaylorCoeff_inv_sub_pow hχb_ne le_rfl q]
      have hg1 : Real.Gamma (((1 : ℕ) : ℝ) + (q : ℝ)) /
          (Real.Gamma ((1 : ℕ) : ℝ) * (q.factorial : ℝ)) = 1 := by
        rw [Nat.cast_one, Real.Gamma_one, one_mul,
          show (1 : ℝ) + (q : ℝ) = (q : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
          div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))]
      rw [hg1, Complex.ofReal_one, show 1 + q = q + 1 by omega,
        show q + 2 = (q + 1) + 1 by omega, pow_succ χ₀ (q + 1),
        pow_succ (starRingEnd ℂ χ₀) (q + 1)]
      field_simp [hχ_ne, hχb_ne]; ring
    have hev_P2Q : (fun z ↦ (tsP2 b c z)⁻¹ * Q_pole z) =ᶠ[𝓝 0]
        fun z ↦ -(1 / 16 : ℂ) * (χ₀ - z) ^ (-((2 : ℕ) : ℤ)) -
          (1 / 16 : ℂ) * (starRingEnd ℂ χ₀ - z) ^ (-((2 : ℕ) : ℤ)) +
          (1 / (8 * χ₀ * starRingEnd ℂ χ₀)) * (tsP2 b c z)⁻¹ := by
      filter_upwards [hpac] with z hz
      obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
      have hd1' : χ₀ - z ≠ 0 := hd1
      have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
      dsimp only [Q_pole, c_p, c_m]; rw [tsP2_def, hχ']
      simp only [Nat.cast_one, Nat.cast_ofNat, zpow_neg, zpow_ofNat]
      field_simp [hχ_ne, hχb_ne, hd1', hd2']; ring
    have hP2Q_coeff :
        ∑ s ∈ Finset.range (k + 1), tsP2InvCoeff b c s * tsTaylorCoeff Q_pole (k - s) =
          ((k + 1 : ℕ) : ℂ) * u1Pole (k + 1) +
            (1 / (8 * χ₀ * starRingEnd ℂ χ₀)) * tsP2InvCoeff b c k := by
      have hconv : ∑ s ∈ Finset.range (k + 1),
            tsP2InvCoeff b c s * tsTaylorCoeff Q_pole (k - s) =
          tsTaylorCoeff (fun z ↦ (tsP2 b c z)⁻¹ * Q_pole z) k := by
        rw [tsTaylorCoeff_mul hP2inv_an hQp_an k]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [tsP2InvCoeff_def]
      rw [hconv, tsTaylorCoeff_congr_nhds hev_P2Q]
      have hchi2_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((2 : ℕ) : ℤ))) 0 :=
        (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
      have hchib2_an : AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((2 : ℕ) : ℤ))) 0 :=
        (analyticAt_const.sub hid_an).zpow (by simpa using hχb_ne)
      have ha1 : AnalyticAt ℂ (fun z ↦ -(1 / 16 : ℂ) * (χ₀ - z) ^ (-((2 : ℕ) : ℤ))) 0 :=
        analyticAt_const.mul hchi2_an
      have ha2 : AnalyticAt ℂ
          (fun z ↦ (1 / 16 : ℂ) * (starRingEnd ℂ χ₀ - z) ^ (-((2 : ℕ) : ℤ))) 0 :=
        analyticAt_const.mul hchib2_an
      have ha12 : AnalyticAt ℂ (fun z ↦ -(1 / 16 : ℂ) * (χ₀ - z) ^ (-((2 : ℕ) : ℤ)) -
          (1 / 16 : ℂ) * (starRingEnd ℂ χ₀ - z) ^ (-((2 : ℕ) : ℤ))) 0 := ha1.sub ha2
      have ha3 : AnalyticAt ℂ (fun z ↦ (1 / (8 * χ₀ * starRingEnd ℂ χ₀)) * (tsP2 b c z)⁻¹) 0 :=
        analyticAt_const.mul hP2inv_an
      rw [tsTaylorCoeff_add ha12 ha3 k, tsTaylorCoeff_sub ha1 ha2 k,
        tsTaylorCoeff_const_mul _ hchi2_an k, tsTaylorCoeff_const_mul _ hchib2_an k,
        tsTaylorCoeff_const_mul _ hP2inv_an k, ← tsP2InvCoeff_def,
        tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ 2) k,
        tsTaylorCoeff_inv_sub_pow hχb_ne (by omega : 1 ≤ 2) k]
      have hg2 : Real.Gamma (((2 : ℕ) : ℝ) + (k : ℝ)) /
          (Real.Gamma ((2 : ℕ) : ℝ) * (k.factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
        have htop : Real.Gamma (((2 : ℕ) : ℝ) + (k : ℝ)) = (((k + 1).factorial : ℕ) : ℝ) := by
          have hrw : ((2 : ℕ) : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hrw, Real.Gamma_nat_eq_factorial]
        have hbot : Real.Gamma ((2 : ℕ) : ℝ) = 1 := by
          rw [show ((2 : ℕ) : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
            Real.Gamma_one, mul_one]
        have hf : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [htop, hbot, one_mul, hf,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      rw [hg2, Complex.ofReal_natCast, show 2 + k = k + 2 by omega]
      dsimp only [u1Pole]; ring
    have hu_eq : ((k + 1 : ℕ) : ℂ) * u1Rem (k + 1) =
        (∑ s ∈ Finset.range (k + 1), tsP2InvCoeff b c s * tsTaylorCoeff R_1 (k - s + 1)) +
          (1 / (8 * χ₀ * starRingEnd ℂ χ₀)) * tsP2InvCoeff b c k := by
      have hconv := tsU_succ_eq_conv hb hc 1 k
      have hsp : ∑ s ∈ Finset.range (k + 1), tsP2InvCoeff b c s * tsY b c 1 (k - s) =
          (∑ s ∈ Finset.range (k + 1), tsP2InvCoeff b c s * tsTaylorCoeff R_1 (k - s + 1)) +
            ∑ s ∈ Finset.range (k + 1), tsP2InvCoeff b c s * tsTaylorCoeff Q_pole (k - s) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [hY1_split (k - s)]; ring
      rw [hsp, hP2Q_coeff] at hconv
      dsimp only [u1Rem]; linear_combination hconv
    have hsum_bd : ‖∑ s ∈ Finset.range (k + 1),
        tsP2InvCoeff b c s * tsTaylorCoeff R_1 (k - s + 1)‖ ≤
        (2 * C_P2 * (C_R1 / ‖χ₀‖)) * Real.sqrt ((k : ℝ) + 1) / ‖χ₀‖ ^ k := by
      refine (norm_sum_le _ _).trans ?_
      have ht_s : ∀ s ∈ Finset.range (k + 1),
          ‖tsP2InvCoeff b c s * tsTaylorCoeff R_1 (k - s + 1)‖ ≤
            ((C_P2 * (C_R1 / ‖χ₀‖)) / ‖χ₀‖ ^ k) *
              ((1 : ℝ) / Real.sqrt (((k - s : ℕ) : ℝ) + 1)) := by
        intro s hs
        have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [norm_mul]
        have hr1_q : ‖tsTaylorCoeff R_1 (k - s + 1)‖ ≤
            (C_R1 / ‖χ₀‖) / (Real.sqrt (((k - s : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (k - s)) := by
          have hsq : Real.sqrt (((k - s : ℕ) : ℝ) + 1) ≤
              Real.sqrt (((k - s + 1 : ℕ) : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by push_cast; linarith)
          calc
            ‖tsTaylorCoeff R_1 (k - s + 1)‖
              ≤ C_R1 / (Real.sqrt (((k - s + 1 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (k - s + 1)) :=
                hR1_sqrt (k - s + 1)
            _ ≤ C_R1 / (Real.sqrt (((k - s : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (k - s + 1)) :=
                div_le_div_of_nonneg_left (by dsimp only [C_R1]; positivity) (by positivity)
                  (mul_le_mul_of_nonneg_right hsq (by positivity))
            _ = (C_R1 / ‖χ₀‖) / (Real.sqrt (((k - s : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (k - s)) := by
                rw [pow_succ]; field_simp [hR₀.ne',
                  (Real.sqrt_pos.mpr (show (0 : ℝ) < ((k - s : ℕ) : ℝ) + 1 by positivity)).ne']
        refine (mul_le_mul (hCP2 s) hr1_q (norm_nonneg _)
          (by positivity)).trans_eq ?_
        have hp : ‖χ₀‖ ^ s * ‖χ₀‖ ^ (k - s) = ‖χ₀‖ ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hs_le]
        have hsq_ne : Real.sqrt (((k - s : ℕ) : ℝ) + 1) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hR₀.ne', hsq_ne]; rw [← hp]; ring
      have hrefl := Finset.sum_range_reflect
        (fun q ↦ (1 : ℝ) / Real.sqrt ((q : ℝ) + 1)) (k + 1)
      calc
        ∑ s ∈ Finset.range (k + 1), ‖tsP2InvCoeff b c s * tsTaylorCoeff R_1 (k - s + 1)‖
          ≤ ((C_P2 * (C_R1 / ‖χ₀‖)) / ‖χ₀‖ ^ k) *
              ∑ q ∈ Finset.range (k + 1), (1 : ℝ) / Real.sqrt ((q : ℝ) + 1) := by
            refine (Finset.sum_le_sum ht_s).trans_eq ?_
            rw [← Finset.mul_sum]; exact congr_arg _ hrefl
        _ ≤ ((C_P2 * (C_R1 / ‖χ₀‖)) / ‖χ₀‖ ^ k) * (2 * Real.sqrt ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_sqrt k)
              (by dsimp only [C_R1]; positivity)
        _ = (2 * C_P2 * (C_R1 / ‖χ₀‖)) * Real.sqrt ((k : ℝ) + 1) / ‖χ₀‖ ^ k := by ring
    have htail_bd : ‖(1 / (8 * χ₀ * starRingEnd ℂ χ₀)) * tsP2InvCoeff b c k‖ ≤
        (C_P2 / (8 * ‖χ₀‖ ^ 2)) * Real.sqrt ((k : ℝ) + 1) / ‖χ₀‖ ^ k := by
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, norm_ofNat, Complex.norm_conj]
      have hsq1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((k : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h1 : (1 / (8 * ‖χ₀‖ * ‖χ₀‖)) * ‖tsP2InvCoeff b c k‖ ≤
          (C_P2 / (8 * ‖χ₀‖ ^ 2)) / ‖χ₀‖ ^ k :=
        (mul_le_mul_of_nonneg_left (hCP2 k) (by positivity)).trans_eq (by ring)
      exact h1.trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hsq1) (pow_nonneg hR₀.le k))
    have hmul_norm : ((k + 1 : ℕ) : ℝ) * ‖u1Rem (k + 1)‖ ≤
        (2 * C_P2 * (C_R1 / ‖χ₀‖) + C_P2 / (8 * ‖χ₀‖ ^ 2)) *
          Real.sqrt ((k : ℝ) + 1) / ‖χ₀‖ ^ k := by
      have hn := congr_arg norm hu_eq
      rw [norm_mul, Complex.norm_natCast] at hn
      have htri := (hn.trans_le (norm_add_le _ _)).trans (add_le_add hsum_bd htail_bd)
      exact htri.trans_eq (by ring)
    have hsq_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hdiv_le : ‖u1Rem (k + 1)‖ ≤
        ((2 * C_P2 * (C_R1 / ‖χ₀‖) + C_P2 / (8 * ‖χ₀‖ ^ 2)) * ‖χ₀‖) /
          (Real.sqrt ((k : ℝ) + 1) * ‖χ₀‖ ^ (k + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq_eq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by
        rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmul_norm (pow_nonneg hR₀.le (k + 1))) hsq_pos.le
      have hrhs_eq : ((2 * C_P2 * (C_R1 / ‖χ₀‖) + C_P2 / (8 * ‖χ₀‖ ^ 2)) *
          Real.sqrt ((k : ℝ) + 1) / ‖χ₀‖ ^ k) * ‖χ₀‖ ^ (k + 1) * Real.sqrt ((k : ℝ) + 1) =
          ((2 * C_P2 * (C_R1 / ‖χ₀‖) + C_P2 / (8 * ‖χ₀‖ ^ 2)) * ‖χ₀‖) *
            ((k + 1 : ℕ) : ℝ) := by
        rw [pow_succ ‖χ₀‖ k]
        calc
          ((2 * C_P2 * (C_R1 / ‖χ₀‖) + C_P2 / (8 * ‖χ₀‖ ^ 2)) *
              Real.sqrt ((k : ℝ) + 1) / ‖χ₀‖ ^ k) * (‖χ₀‖ ^ k * ‖χ₀‖) *
              Real.sqrt ((k : ℝ) + 1)
            = ((2 * C_P2 * (C_R1 / ‖χ₀‖) + C_P2 / (8 * ‖χ₀‖ ^ 2)) * ‖χ₀‖) *
                (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
              field_simp [hR₀.ne']
          _ = ((2 * C_P2 * (C_R1 / ‖χ₀‖) + C_P2 / (8 * ‖χ₀‖ ^ 2)) * ‖χ₀‖) *
                ((k + 1 : ℕ) : ℝ) := by rw [hsq_eq]
      rw [hrhs_eq] at hm
      have hlhs_eq : (((k + 1 : ℕ) : ℝ) * ‖u1Rem (k + 1)‖ * ‖χ₀‖ ^ (k + 1)) *
          Real.sqrt ((k : ℝ) + 1) =
          (‖u1Rem (k + 1)‖ * (Real.sqrt ((k : ℝ) + 1) * ‖χ₀‖ ^ (k + 1))) *
            ((k + 1 : ℕ) : ℝ) := by ring
      rw [hlhs_eq] at hm
      exact le_of_mul_le_mul_right hm (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
    exact hdiv_le.trans (div_le_div_of_nonneg_right (by dsimp only [C_u1]; linarith)
      (by positivity))
  set pole2 : ℕ → ℂ := fun j ↦ tsDPPlus2 b c j + starRingEnd ℂ (tsDPPlus2 b c j)
  set C_rhs_sq : ℝ := C_R1 * ‖χ₀‖ + 2 * C_A1 * C_Q0 * ‖χ₀‖ ^ 2 +
    2 * C_Q0 * C_u1 * ‖χ₀‖ ^ 2 + (C_R1 / 4) * ‖χ₀‖
  set C_rhs_pow : ℝ := ‖tsY b c 1 0‖ * C_P / ‖χ₀‖ +
    (‖c_p‖ + ‖c_m‖) / (8 * ‖χ₀‖ ^ 3) +
    ((‖c_p‖ + ‖c_m‖) / 16) * (2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖ ^ 2))
  set C_d2 : ℝ := C_yc2 + C_rhs_sq * (2 / Real.sqrt Real.pi) +
    C_rhs_pow * (2 * ‖χ₀‖ ^ 3 / Real.sqrt Real.pi) + 1
  refine ⟨C_d2, by dsimp only [C_d2, C_rhs_sq, C_rhs_pow, C_R1, C_u1]; positivity, fun j ↦ ?_⟩
  have hwh_sq : Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1) ≤
      (2 / Real.sqrt Real.pi) * tsWHalf b c 2 j := by
    have h := sqrt_mul_factorial_sub_one_le_tsWHalf hb.ne' hc (by omega : 1 ≤ 2) j
    rw [hχ', show 2 + j - 1 = j + 1 by omega] at h
    refine (le_of_eq ?_).trans h
    have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hj1f, hR₀.ne']
  have hwh_pow := inv_pow_le_tsWHalf hb.ne' hc (le_refl 2) j
  rw [hχ'] at hwh_pow
  have hdef_rw : tsCompDefect b c 2 j =
      (tsYComp b c 2 j - pole2 j) -
        ((((j + 2 : ℕ) : ℂ) * tsY b c 1 (j + 1) +
            ∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsU b c 1 (j - r + 1) -
            pole2 j) +
          (∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c 1 (j - r)) -
          tsY b c 1 0 * tsPCoeff b c (j + 1)) := by
    rw [tsCompDefect_def, tsYComp_def b c 1 (j + 1),
      tsOmegaComp_def b c 2, tsOmegaComp_def b c 1]
    simp only [one_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      show 2 - 1 = 1 by omega]
    rw [tsYComp_def b c 1 0]
    simp only [one_ne_zero, ↓reduceIte]
    have hA1_rw : ∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsYComp b c 1 (j - r) =
        ∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c 1 (j - r) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [tsYComp_def]; simp
    have hQ0_rw : (∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsUComp b c 1 (j - r + 1)) +
        (tsEigenvalue b c 1 : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsUComp b c 1 (j - r + 1) =
        ∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsU b c 1 (j - r + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [tsUComp_def, tsTaylorCoeff_tsQ0 hb hc r]
      simp only [one_ne_zero, ↓reduceIte]; ring
    rw [hA1_rw]
    linear_combination -hQ0_rw
  have hb_A1Y : ‖∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c 1 (j - r)‖ ≤
      (2 * C_A1 * C_Q0 * ‖χ₀‖ ^ 2) * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    have ht_r : ∀ r ∈ Finset.range (j + 1),
        ‖tsA1TildeCoeff b c r * tsY b c 1 (j - r)‖ ≤
          ((C_A1 * C_Q0) / ‖χ₀‖ ^ (j + 1)) * ((1 : ℝ) / Real.sqrt ((r : ℝ) + 1)) := by
      intro r hr
      have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [norm_mul, hY1_eq_Q0 (j - r)]
      refine (mul_le_mul (hCA1 r) (hCQ0 (j - r + 1)) (norm_nonneg _)
        (by positivity)).trans_eq ?_
      have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (j - r + 1) = ‖χ₀‖ ^ (j + 1) := by
        rw [← pow_add, show r + (j - r + 1) = j + 1 by omega]
      have hs_ne : Real.sqrt ((r : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hR₀.ne', hs_ne]; rw [← hp]
    have hsq_le : Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt ((2 + j : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    calc
      ∑ r ∈ Finset.range (j + 1), ‖tsA1TildeCoeff b c r * tsY b c 1 (j - r)‖
        ≤ ((C_A1 * C_Q0) / ‖χ₀‖ ^ (j + 1)) *
            ∑ r ∈ Finset.range (j + 1), (1 : ℝ) / Real.sqrt ((r : ℝ) + 1) :=
          (Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ ((C_A1 * C_Q0) / ‖χ₀‖ ^ (j + 1)) * (2 * Real.sqrt ((2 + j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            ((sum_inv_sqrt_le_two_sqrt j).trans (mul_le_mul_of_nonneg_left hsq_le zero_le_two))
            (by positivity)
      _ = (2 * C_A1 * C_Q0 * ‖χ₀‖ ^ 2) *
            (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) := by
          have hp : ‖χ₀‖ ^ (2 + j + 1) = ‖χ₀‖ ^ 2 * ‖χ₀‖ ^ (j + 1) := by
            rw [← pow_add, show 2 + (j + 1) = 2 + j + 1 by omega]
          rw [hp]; field_simp [hR₀.ne']
  have hb_om2 : ‖tsY b c 1 0 * tsPCoeff b c (j + 1)‖ ≤
      (‖tsY b c 1 0‖ * C_P / ‖χ₀‖) * (1 / ‖χ₀‖ ^ j) := by
    rw [norm_mul]
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)])
    have hpj : ‖tsPCoeff b c (j + 1)‖ ≤ C_P / ‖χ₀‖ ^ (j + 1) :=
      (hCP (j + 1)).trans (div_le_div_of_nonneg_left hCP_pos.le (pow_pos hR₀ (j + 1))
        (le_mul_of_one_le_left (pow_nonneg hR₀.le _) hsq1))
    refine (mul_le_mul_of_nonneg_left hpj (norm_nonneg _)).trans_eq ?_
    rw [pow_succ]; field_simp [hR₀.ne']
  have hQ0_sum_split :
      ∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsU b c 1 (j - r + 1) =
        (∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * u1Rem (j - r + 1)) +
          ∑ r ∈ Finset.Icc 1 j, tsTaylorCoeff (tsQ0 b c) r * u1Pole (j - r + 1) := by
    have h1 : ∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsU b c 1 (j - r + 1) =
        (∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * u1Rem (j - r + 1)) +
          ∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * u1Pole (j - r + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [u1Rem]; ring
    rw [h1]; congr 1
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [tsTaylorCoeff_zero_idx, tsQ0_zero hb hc]
    · have hsp : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp), tsTaylorCoeff_zero_idx, tsQ0_zero hb hc, zero_mul,
        zero_add]
  have hb_Q0_rem : ‖∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * u1Rem (j - r + 1)‖ ≤
      (2 * C_Q0 * C_u1 * ‖χ₀‖ ^ 2) * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    have ht_r : ∀ r ∈ Finset.range (j + 1),
        ‖tsTaylorCoeff (tsQ0 b c) r * u1Rem (j - r + 1)‖ ≤
          ((C_Q0 * C_u1) / ‖χ₀‖ ^ (j + 1)) * ((1 : ℝ) / Real.sqrt (((j - r : ℕ) : ℝ) + 1)) := by
      intro r hr
      have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [norm_mul]
      refine (mul_le_mul (hCQ0 r) (hu1Rem_bd (j - r)) (norm_nonneg _)
        (by positivity)).trans_eq ?_
      have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (j - r + 1) = ‖χ₀‖ ^ (j + 1) := by
        rw [← pow_add, show r + (j - r + 1) = j + 1 by omega]
      have hs_ne : Real.sqrt (((j - r : ℕ) : ℝ) + 1) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hR₀.ne', hs_ne]; rw [← hp]; ring
    have hrefl := Finset.sum_range_reflect
      (fun q ↦ (1 : ℝ) / Real.sqrt ((q : ℝ) + 1)) (j + 1)
    have hsq_le : Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt ((2 + j : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    calc
      ∑ r ∈ Finset.range (j + 1), ‖tsTaylorCoeff (tsQ0 b c) r * u1Rem (j - r + 1)‖
        ≤ ((C_Q0 * C_u1) / ‖χ₀‖ ^ (j + 1)) *
            ∑ q ∈ Finset.range (j + 1), (1 : ℝ) / Real.sqrt ((q : ℝ) + 1) := by
          refine (Finset.sum_le_sum ht_r).trans_eq ?_
          rw [← Finset.mul_sum]; exact congr_arg _ hrefl
      _ ≤ ((C_Q0 * C_u1) / ‖χ₀‖ ^ (j + 1)) * (2 * Real.sqrt ((2 + j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            ((sum_inv_sqrt_le_two_sqrt j).trans (mul_le_mul_of_nonneg_left hsq_le zero_le_two))
            (by dsimp only [C_u1, C_R1]; positivity)
      _ = (2 * C_Q0 * C_u1 * ‖χ₀‖ ^ 2) *
            (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) := by
          have hp : ‖χ₀‖ ^ (2 + j + 1) = ‖χ₀‖ ^ 2 * ‖χ₀‖ ^ (j + 1) := by
            rw [← pow_add, show 2 + (j + 1) = 2 + j + 1 by omega]
          rw [hp]; field_simp [hR₀.ne']
  have hpole_id : ((j + 2 : ℕ) : ℂ) * tsY b c 1 (j + 1) +
        (∑ r ∈ Finset.Icc 1 j, tsTaylorCoeff (tsQ0 b c) r * u1Pole (j - r + 1)) - pole2 j =
      ((j + 2 : ℕ) : ℂ) * tsTaylorCoeff R_1 (j + 2) +
        (∑ r ∈ Finset.Icc 1 j, tsTaylorCoeff R_1 r * u1Pole (j - r + 1)) -
        ((c_p / 8) / χ₀ ^ (j + 3) + (c_m / 8) / (starRingEnd ℂ χ₀) ^ (j + 3)) +
        (c_p / 16) * (∑ r ∈ Finset.Icc 1 j,
          (1 : ℂ) / (χ₀ ^ (r + 1) * (starRingEnd ℂ χ₀) ^ (j + 2 - r))) +
        (c_m / 16) * (∑ r ∈ Finset.Icc 1 j,
          (1 : ℂ) / ((starRingEnd ℂ χ₀) ^ (r + 1) * χ₀ ^ (j + 2 - r))) := by
    rw [hY1_eq_Q0 (j + 1), hQ0_coeff (j + 1)]
    have hterm : ∀ r ∈ Finset.Icc 1 j,
        tsTaylorCoeff (tsQ0 b c) r * u1Pole (j - r + 1) =
          tsTaylorCoeff R_1 r * u1Pole (j - r + 1) +
            ((c_p / 16) / χ₀ ^ (j + 3) + (c_m / 16) / (starRingEnd ℂ χ₀) ^ (j + 3)) +
            (c_p / 16) * ((1 : ℂ) / (χ₀ ^ (r + 1) * (starRingEnd ℂ χ₀) ^ (j + 2 - r))) +
            (c_m / 16) * ((1 : ℂ) / ((starRingEnd ℂ χ₀) ^ (r + 1) * χ₀ ^ (j + 2 - r))) := by
      intro r hr
      obtain ⟨hr1, hrj⟩ := Finset.mem_Icc.mp hr
      have hqr := hQ0_coeff (r - 1)
      rw [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega] at hqr
      rw [hqr]; dsimp only [u1Pole]
      rw [show j - r + 1 + 1 = j + 2 - r by omega]
      have hp1 : χ₀ ^ (r + 1) * χ₀ ^ (j + 2 - r) = χ₀ ^ (j + 3) := by
        rw [← pow_add, show r + 1 + (j + 2 - r) = j + 3 by omega]
      have hp2 : (starRingEnd ℂ χ₀) ^ (r + 1) * (starRingEnd ℂ χ₀) ^ (j + 2 - r) =
          (starRingEnd ℂ χ₀) ^ (j + 3) := by
        rw [← pow_add, show r + 1 + (j + 2 - r) = j + 3 by omega]
      rw [← hp1, ← hp2]
      field_simp [hχ_ne, hχb_ne]
      ring
    have hcard : ((Finset.Icc 1 j).card : ℂ) = (j : ℂ) := by
      rw [Nat.card_Icc, show j + 1 - 1 = j by omega]
    have hIcc_rw : ∑ r ∈ Finset.Icc 1 j, tsTaylorCoeff (tsQ0 b c) r * u1Pole (j - r + 1) =
        (∑ r ∈ Finset.Icc 1 j, tsTaylorCoeff R_1 r * u1Pole (j - r + 1)) +
          (j : ℂ) * ((c_p / 16) / χ₀ ^ (j + 3) + (c_m / 16) / (starRingEnd ℂ χ₀) ^ (j + 3)) +
          (c_p / 16) * (∑ r ∈ Finset.Icc 1 j,
            (1 : ℂ) / (χ₀ ^ (r + 1) * (starRingEnd ℂ χ₀) ^ (j + 2 - r))) +
          (c_m / 16) * (∑ r ∈ Finset.Icc 1 j,
            (1 : ℂ) / ((starRingEnd ℂ χ₀) ^ (r + 1) * χ₀ ^ (j + 2 - r))) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
        ← Finset.mul_sum]
    have hpole2_val : pole2 j =
        -(15 / 16 : ℂ) * (c_p * ((j + 2 : ℕ) : ℂ) / χ₀ ^ (j + 3) +
          c_m * ((j + 2 : ℕ) : ℂ) / (starRingEnd ℂ χ₀) ^ (j + 3)) := by
      dsimp only [pole2, tsDPPlus2, c_p, c_m]; rw [hχ']
      simp only [map_mul, map_neg, map_div₀, map_ofNat, map_one, map_sub, Complex.conj_conj,
        map_pow, map_natCast]
      ring
    rw [hIcc_rw, hpole2_val, show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j + 3 by omega]
    push_cast; ring
  -- Bound the 5 terms on the RHS of `hpole_id`
  have hb_p1 : ‖((j + 2 : ℕ) : ℂ) * tsTaylorCoeff R_1 (j + 2)‖ ≤
      (C_R1 * ‖χ₀‖) * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) := by
    rw [norm_mul, Complex.norm_natCast]
    have hsq_div : ((j + 2 : ℕ) : ℝ) / Real.sqrt (((j + 2 : ℕ) : ℝ) + 1) ≤
        Real.sqrt ((2 + j : ℕ) : ℝ) := by
      have hs_pos : 0 < Real.sqrt (((j + 2 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hs_pos]
      have h1 : Real.sqrt ((2 + j : ℕ) : ℝ) ≤ Real.sqrt (((j + 2 : ℕ) : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have h2 : Real.sqrt ((2 + j : ℕ) : ℝ) * Real.sqrt ((2 + j : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; ring
      exact h2.symm.trans_le (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
    calc
      ((j + 2 : ℕ) : ℝ) * ‖tsTaylorCoeff R_1 (j + 2)‖
        ≤ ((j + 2 : ℕ) : ℝ) * (C_R1 / (Real.sqrt (((j + 2 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (j + 2))) :=
          mul_le_mul_of_nonneg_left (hR1_sqrt (j + 2)) (Nat.cast_nonneg _)
      _ = (C_R1 * ‖χ₀‖) *
            ((((j + 2 : ℕ) : ℝ) / Real.sqrt (((j + 2 : ℕ) : ℝ) + 1)) *
              (1 / ‖χ₀‖ ^ (2 + j + 1))) := by
          have hp : ‖χ₀‖ ^ (2 + j + 1) = ‖χ₀‖ * ‖χ₀‖ ^ (j + 2) := by
            rw [← pow_succ', show j + 2 + 1 = 2 + j + 1 by omega]
          rw [hp]; field_simp [hR₀.ne',
            (Real.sqrt_pos.mpr (show (0 : ℝ) < ((j + 2 : ℕ) : ℝ) + 1 by positivity)).ne']
      _ ≤ (C_R1 * ‖χ₀‖) * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_div (by positivity))
            (by dsimp only [C_R1]; positivity)).trans_eq (by ring)
  have hb_p2 : ‖∑ r ∈ Finset.Icc 1 j, tsTaylorCoeff R_1 r * u1Pole (j - r + 1)‖ ≤
      ((C_R1 / 4) * ‖χ₀‖) * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    have hsub : Finset.Icc 1 j ⊆ Finset.range (j + 1) := fun r hr ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)
    have ht_r : ∀ r ∈ Finset.Icc 1 j,
        ‖tsTaylorCoeff R_1 r * u1Pole (j - r + 1)‖ ≤
          ((C_R1 / 8) / ‖χ₀‖ ^ (j + 2)) * ((1 : ℝ) / Real.sqrt ((r : ℝ) + 1)) := by
      intro r hr
      have hr_le : r ≤ j := (Finset.mem_Icc.mp hr).2
      rw [norm_mul]
      have hup : ‖u1Pole (j - r + 1)‖ ≤ (1 / 8 : ℝ) / ‖χ₀‖ ^ (j - r + 2) := by
        dsimp only [u1Pole]
        have ht := norm_sub_le (-1 / (16 * χ₀ ^ (j - r + 1 + 1)))
          (1 / (16 * (starRingEnd ℂ χ₀) ^ (j - r + 1 + 1)))
        rw [norm_div, norm_neg, norm_one, norm_mul, norm_ofNat, Complex.norm_pow,
          norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_pow, Complex.norm_conj,
          show j - r + 1 + 1 = j - r + 2 by omega] at ht
        exact ht.trans_eq (by field_simp [hR₀.ne']; ring)
      refine (mul_le_mul (hR1_sqrt r) hup (norm_nonneg _) (by positivity)).trans_eq ?_
      have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (j - r + 2) = ‖χ₀‖ ^ (j + 2) := by
        rw [← pow_add, show r + (j - r + 2) = j + 2 by omega]
      have hs_ne : Real.sqrt ((r : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hR₀.ne', hs_ne]; rw [← hp]; ring
    have hsq_le : Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt ((2 + j : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    calc
      ∑ r ∈ Finset.Icc 1 j, ‖tsTaylorCoeff R_1 r * u1Pole (j - r + 1)‖
        ≤ ∑ r ∈ Finset.Icc 1 j,
            ((C_R1 / 8) / ‖χ₀‖ ^ (j + 2)) * ((1 : ℝ) / Real.sqrt ((r : ℝ) + 1)) :=
          Finset.sum_le_sum ht_r
      _ ≤ ∑ r ∈ Finset.range (j + 1),
            ((C_R1 / 8) / ‖χ₀‖ ^ (j + 2)) * ((1 : ℝ) / Real.sqrt ((r : ℝ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
            dsimp only [C_R1]; positivity
      _ ≤ ((C_R1 / 8) / ‖χ₀‖ ^ (j + 2)) * (2 * Real.sqrt ((2 + j : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            ((sum_inv_sqrt_le_two_sqrt j).trans (mul_le_mul_of_nonneg_left hsq_le zero_le_two))
            (by dsimp only [C_R1]; positivity)
      _ = ((C_R1 / 4) * ‖χ₀‖) * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) := by
          have hp : ‖χ₀‖ ^ (2 + j + 1) = ‖χ₀‖ * ‖χ₀‖ ^ (j + 2) := by
            rw [← pow_succ', show j + 2 + 1 = 2 + j + 1 by omega]
          rw [hp]; field_simp [hR₀.ne']; ring
  have hb_p3 : ‖(c_p / 8) / χ₀ ^ (j + 3) + (c_m / 8) / (starRingEnd ℂ χ₀) ^ (j + 3)‖ ≤
      ((‖c_p‖ + ‖c_m‖) / (8 * ‖χ₀‖ ^ 3)) * (1 / ‖χ₀‖ ^ j) := by
    have ht := norm_add_le ((c_p / 8) / χ₀ ^ (j + 3)) ((c_m / 8) / (starRingEnd ℂ χ₀) ^ (j + 3))
    rw [norm_div (c_p / 8), norm_div c_p, norm_ofNat, Complex.norm_pow,
      norm_div (c_m / 8), norm_div c_m, norm_ofNat, Complex.norm_pow, Complex.norm_conj] at ht
    refine ht.trans_eq ?_
    have hp : ‖χ₀‖ ^ (j + 3) = ‖χ₀‖ ^ 3 * ‖χ₀‖ ^ j := by
      rw [← pow_add, show 3 + j = j + 3 by omega]
    rw [hp]; field_simp [hR₀.ne']
  have hb_p4 : ‖(c_p / 16) * (∑ r ∈ Finset.Icc 1 j,
        (1 : ℂ) / (χ₀ ^ (r + 1) * (starRingEnd ℂ χ₀) ^ (j + 2 - r))) +
      (c_m / 16) * (∑ r ∈ Finset.Icc 1 j,
        (1 : ℂ) / ((starRingEnd ℂ χ₀) ^ (r + 1) * χ₀ ^ (j + 2 - r)))‖ ≤
      (((‖c_p‖ + ‖c_m‖) / 16) * (2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖ ^ 2))) *
        (1 / ‖χ₀‖ ^ j) := by
    have ht := norm_add_le
      ((c_p / 16) * (∑ r ∈ Finset.Icc 1 j,
        (1 : ℂ) / (χ₀ ^ (r + 1) * (starRingEnd ℂ χ₀) ^ (j + 2 - r))))
      ((c_m / 16) * (∑ r ∈ Finset.Icc 1 j,
        (1 : ℂ) / ((starRingEnd ℂ χ₀) ^ (r + 1) * χ₀ ^ (j + 2 - r))))
    rw [norm_mul, norm_div c_p, norm_ofNat, norm_mul, norm_div c_m, norm_ofNat] at ht
    have hg1 := cross_pole_geom_sum_bound hχ_ne hχb_ne hdiff_ne (Complex.norm_conj χ₀) j
    have hg2 := cross_pole_geom_sum_bound hχb_ne hχ_ne hdiff_ne' (Complex.norm_conj χ₀).symm j
    rw [Complex.norm_conj, hd_eq] at hg2
    have hm1 := mul_le_mul_of_nonneg_left hg1 (show 0 ≤ ‖c_p‖ / 16 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hg2 (show 0 ≤ ‖c_m‖ / 16 by positivity)
    have hcomb : (‖c_p‖ / 16) * ((2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖ ^ 2)) * (1 / ‖χ₀‖ ^ j)) +
        (‖c_m‖ / 16) * ((2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖ ^ 2)) * (1 / ‖χ₀‖ ^ j)) =
        (((‖c_p‖ + ‖c_m‖) / 16) * (2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖ ^ 2))) *
          (1 / ‖χ₀‖ ^ j) := by ring
    linarith
  -- Assemble all pieces of `tsCompDefect b c 2 j`
  rw [hdef_rw, hQ0_sum_split]
  set p_id := ((j + 2 : ℕ) : ℂ) * tsY b c 1 (j + 1) +
    (∑ r ∈ Finset.Icc 1 j, tsTaylorCoeff (tsQ0 b c) r * u1Pole (j - r + 1)) - pole2 j
  have hrearr : ((j + 2 : ℕ) : ℂ) * tsY b c 1 (j + 1) +
      ((∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * u1Rem (j - r + 1)) +
        ∑ r ∈ Finset.Icc 1 j, tsTaylorCoeff (tsQ0 b c) r * u1Pole (j - r + 1)) - pole2 j =
      p_id + ∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * u1Rem (j - r + 1) := by
    dsimp only [p_id]; ring
  rw [hrearr]
  have hb_pid : ‖p_id‖ ≤
      (C_R1 * ‖χ₀‖ + (C_R1 / 4) * ‖χ₀‖) *
        (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) +
      ((‖c_p‖ + ‖c_m‖) / (8 * ‖χ₀‖ ^ 3) +
        ((‖c_p‖ + ‖c_m‖) / 16) * (2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖ ^ 2))) *
        (1 / ‖χ₀‖ ^ j) := by
    rw [hpole_id]
    set s1 := ((j + 2 : ℕ) : ℂ) * tsTaylorCoeff R_1 (j + 2)
    set s2 := ∑ r ∈ Finset.Icc 1 j, tsTaylorCoeff R_1 r * u1Pole (j - r + 1)
    set s3 := (c_p / 8) / χ₀ ^ (j + 3) + (c_m / 8) / (starRingEnd ℂ χ₀) ^ (j + 3)
    set s4 := (c_p / 16) * (∑ r ∈ Finset.Icc 1 j,
        (1 : ℂ) / (χ₀ ^ (r + 1) * (starRingEnd ℂ χ₀) ^ (j + 2 - r))) +
      (c_m / 16) * (∑ r ∈ Finset.Icc 1 j,
        (1 : ℂ) / ((starRingEnd ℂ χ₀) ^ (r + 1) * χ₀ ^ (j + 2 - r)))
    have hrw_s : s1 + s2 - s3 +
        (c_p / 16) * (∑ r ∈ Finset.Icc 1 j,
          (1 : ℂ) / (χ₀ ^ (r + 1) * (starRingEnd ℂ χ₀) ^ (j + 2 - r))) +
        (c_m / 16) * (∑ r ∈ Finset.Icc 1 j,
          (1 : ℂ) / ((starRingEnd ℂ χ₀) ^ (r + 1) * χ₀ ^ (j + 2 - r))) =
        (s1 + s2) - s3 + s4 := by dsimp only [s4]; ring
    rw [hrw_s]
    have ht1 := norm_add_le ((s1 + s2) - s3) s4
    have ht2 := norm_sub_le (s1 + s2) s3
    have ht3 := norm_add_le s1 s2
    have hcomb_pid : (C_R1 * ‖χ₀‖) * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) +
        ((C_R1 / 4) * ‖χ₀‖) * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) +
        ((‖c_p‖ + ‖c_m‖) / (8 * ‖χ₀‖ ^ 3)) * (1 / ‖χ₀‖ ^ j) +
        (((‖c_p‖ + ‖c_m‖) / 16) * (2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖ ^ 2))) *
          (1 / ‖χ₀‖ ^ j) =
        (C_R1 * ‖χ₀‖ + (C_R1 / 4) * ‖χ₀‖) *
          (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) +
        ((‖c_p‖ + ‖c_m‖) / (8 * ‖χ₀‖ ^ 3) +
          ((‖c_p‖ + ‖c_m‖) / 16) * (2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖ ^ 2))) *
          (1 / ‖χ₀‖ ^ j) := by ring
    linarith
  set rem_u := ∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * u1Rem (j - r + 1)
  set a1y := ∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c 1 (j - r)
  set om2p := tsY b c 1 0 * tsPCoeff b c (j + 1)
  have ht_all1 := norm_sub_le (tsYComp b c 2 j - pole2 j) (p_id + rem_u + a1y - om2p)
  have ht_all2 := norm_sub_le (p_id + rem_u + a1y) om2p
  have ht_all3 := norm_add_le (p_id + rem_u) a1y
  have ht_all4 := norm_add_le p_id rem_u
  have hyc2_j : ‖tsYComp b c 2 j - pole2 j‖ ≤ C_yc2 * tsWHalf b c 2 j := hCyc2 j
  have hsq_tot := mul_le_mul_of_nonneg_left hwh_sq
    (by dsimp only [C_rhs_sq, C_R1, C_u1]; positivity : 0 ≤ C_rhs_sq)
  have hpow_tot := mul_le_mul_of_nonneg_left hwh_pow
    (by dsimp only [C_rhs_pow]; positivity : 0 ≤ C_rhs_pow)
  have hwh_nn := (tsWHalf_pos hb.ne' hc 2 j).le
  have hcomb_sq : (C_R1 * ‖χ₀‖ + (C_R1 / 4) * ‖χ₀‖) *
        (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) +
      (2 * C_Q0 * C_u1 * ‖χ₀‖ ^ 2) * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) +
      (2 * C_A1 * C_Q0 * ‖χ₀‖ ^ 2) * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) =
      C_rhs_sq * (Real.sqrt ((2 + j : ℕ) : ℝ) / ‖χ₀‖ ^ (2 + j + 1)) := by
    dsimp only [C_rhs_sq]; ring
  have hcomb_pow : ((‖c_p‖ + ‖c_m‖) / (8 * ‖χ₀‖ ^ 3) +
        ((‖c_p‖ + ‖c_m‖) / 16) * (2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖ ^ 2))) *
        (1 / ‖χ₀‖ ^ j) +
      (‖tsY b c 1 0‖ * C_P / ‖χ₀‖) * (1 / ‖χ₀‖ ^ j) =
      C_rhs_pow * (1 / ‖χ₀‖ ^ j) := by
    dsimp only [C_rhs_pow]; ring
  have hcomb_d2 : C_yc2 * tsWHalf b c 2 j +
      C_rhs_sq * ((2 / Real.sqrt Real.pi) * tsWHalf b c 2 j) +
      C_rhs_pow * ((2 * ‖χ₀‖ ^ 3 / Real.sqrt Real.pi) * tsWHalf b c 2 j) +
      tsWHalf b c 2 j = C_d2 * tsWHalf b c 2 j := by
    dsimp only [C_d2]; ring
  linarith

/-- Complete fixed-`m` half-integer Darboux decay `‖tsCompDefect b c m j‖ ≤ C_wh * tsWHalf b c m j`
for every `m ≥ 2`. -/
theorem exists_tsCompDefect_whalf_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ C_wh > 0, ∀ j : ℕ, ‖tsCompDefect b c m j‖ ≤ C_wh * tsWHalf b c m j := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · exact exists_tsCompDefect_two_whalf_bound hb hc
  · obtain ⟨C_Jp, hCJp_pos, hCJp⟩ :=
      exists_tsJtilde_mul_pow_whalf_bound hb hc (by omega : 2 ≤ m)
    obtain ⟨C_Kp, hCKp_pos, hCKp⟩ := exists_tsK2_mul_pow_whalf_bound hb hc hm3
    obtain ⟨C_rem, hCrem_pos, hCrem⟩ := exists_tsBLRem_whalf_bound hb hc hm3
    set χ₀ := tsSingulant₀ b c
    have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
    have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
    have hJ_an : AnalyticAt ℂ
        (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) 0 :=
      ((differentiableOn_tsJtilde hb hc).analyticAt hpac).mul
        ((analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne))
    have hK2_base : AnalyticAt ℂ (tsK2 b c) 0 := by
      rw [funext (tsK2_def b c)]
      have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
        (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
      have hZ_an := (differentiableOn_tsZ hb hc).analyticAt hpac
      have hJb_an := (differentiableOn_tsJtilde hb hc).analyticAt hpac
      have hA1_an := (differentiableOn_tsA1Tilde hb hc).analyticAt hpac
      have hQ0_an := (differentiableOn_tsQ0 hb hc).analyticAt hpac
      have hKW_an := (differentiableOn_tsKW hb hc).analyticAt hpac
      have hden_an : AnalyticAt ℂ (fun z ↦ (tsSingulant₀ b c - z) ^ 2) 0 :=
        (analyticAt_const.sub analyticAt_id).pow 2
      exact ((((analyticAt_const.mul (hP2_an.mul hZ_an)).div hden_an
        (by simpa using pow_ne_zero 2 hχ_ne)).add hJb_an.deriv).add
        (hA1_an.mul hJb_an)).sub (hQ0_an.mul hKW_an)
    have hK_an : AnalyticAt ℂ
        (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) 0 :=
      hK2_base.mul ((analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne))
    have hcJ_an : AnalyticAt ℂ
        (fun z ↦ -(15 / (16 * (m : ℂ))) *
          (tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))))) 0 :=
      analyticAt_const.mul hJ_an
    have hsum_an : AnalyticAt ℂ
        (fun z ↦ -(15 / (16 * (m : ℂ))) *
            (tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) +
          tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) 0 :=
      hcJ_an.add hK_an
    set C_wh : ℝ := 2 * (|tsAmp (m - 1)| * (C_Jp + C_Kp) + C_rem) + 1
    refine ⟨C_wh, by dsimp only [C_wh]; positivity, fun j ↦ ?_⟩
    rw [tsCompDefect_eq_add_conj_tsDPlus hb hc hm3 j]
    have h2d : ‖tsDPlus b c m j + starRingEnd ℂ (tsDPlus b c m j)‖ ≤ 2 * ‖tsDPlus b c m j‖ := by
      have ht := norm_add_le (tsDPlus b c m j) (starRingEnd ℂ (tsDPlus b c m j))
      rwa [Complex.norm_conj, ← two_mul] at ht
    refine h2d.trans ?_
    rw [tsDPlus_eq_wkb_add_rem hb hc hm3 j]
    have hfun_eq : (fun z ↦ (tsAmp (m - 1) : ℂ) *
        (-(15 / (16 * (m : ℂ))) * tsJtilde b c z *
            (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ))) +
          tsK2 b c z * (tsSingulant₀ b c - z) ^ (-(((m - 2 : ℕ) : ℤ))))) =
        fun z ↦ (tsAmp (m - 1) : ℂ) *
          (-(15 / (16 * (m : ℂ))) *
              (tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) +
            tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) := by
      ext z; dsimp only [χ₀]; ring
    rw [hfun_eq, tsTaylorCoeff_const_mul _ hsum_an (j + 1),
      tsTaylorCoeff_add hcJ_an hK_an (j + 1),
      tsTaylorCoeff_const_mul _ hJ_an (j + 1)]
    have h15_le : ‖-(15 / (16 * (m : ℂ)))‖ ≤ 1 := by
      rw [norm_neg, norm_div, norm_ofNat, norm_mul, norm_ofNat, Complex.norm_natCast]
      have hm_ge : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm3
      rw [div_le_one (by positivity)]; linarith
    have hbJ : ‖-(15 / (16 * (m : ℂ))) * tsTaylorCoeff
        (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1)‖ ≤
        C_Jp * tsWHalf b c m j := by
      rw [norm_mul]
      exact (mul_le_mul h15_le (hCJp j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hbK : ‖tsTaylorCoeff
        (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1)‖ ≤
        C_Kp * tsWHalf b c m j := hCKp j
    have hb_in : ‖-(15 / (16 * (m : ℂ))) * tsTaylorCoeff
          (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1) +
        tsTaylorCoeff
          (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1)‖ ≤
        (C_Jp + C_Kp) * tsWHalf b c m j :=
      ((norm_add_le _ _).trans (add_le_add hbJ hbK)).trans_eq (by ring)
    have hb_wkb : ‖(tsAmp (m - 1) : ℂ) * (-(15 / (16 * (m : ℂ))) * tsTaylorCoeff
          (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1) +
        tsTaylorCoeff
          (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1))‖ ≤
        (|tsAmp (m - 1)| * (C_Jp + C_Kp)) * tsWHalf b c m j := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hb_in (abs_nonneg _)).trans_eq (by ring)
    have hb_rem := hCrem j
    have htri := norm_add_le
      ((tsAmp (m - 1) : ℂ) * (-(15 / (16 * (m : ℂ))) * tsTaylorCoeff
          (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1) +
        tsTaylorCoeff
          (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1)))
      (tsBLRem b c m j)
    have hwh_nn := (tsWHalf_pos hb.ne' hc m j).le
    have hcomb_wh : C_wh * tsWHalf b c m j =
        2 * ((|tsAmp (m - 1)| * (C_Jp + C_Kp)) * tsWHalf b c m j +
          C_rem * tsWHalf b c m j) + tsWHalf b c m j := by
      dsimp only [C_wh]; ring
    linarith

end Papers.arxiv_2509_14763
