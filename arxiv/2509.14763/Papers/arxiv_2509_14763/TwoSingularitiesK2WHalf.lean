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

public import Papers.arxiv_2509_14763.TwoSingularitiesWHalfHelpers

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Subleading `tsK2` Half-Integer Weight Bound (`arXiv:2509.14763`, Section 5)

Proves the fixed-`m` half-integer Darboux decay bound `exists_tsK2_mul_pow_whalf_bound`
(`m ≥ 3`) via pure algebraic power-series identities without contour integration.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Fixed-`m` `tsWHalf` bound on `tsK2 * (χ_0 - z)^{-(m - 2)}` (`m ≥ 3`) -/

/-- `tsWHalf` bound on `[z^{j + 1}] (tsK2 b c z * (χ_0 - z)^{-(m - 2)})` for every `m ≥ 3`. -/
theorem exists_tsK2_mul_pow_whalf_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {m : ℕ} (hm : 3 ≤ m) :
    ∃ C_Kp > 0, ∀ j : ℕ,
      ‖tsTaylorCoeff
          (fun z ↦ tsK2 b c z * (tsSingulant₀ b c - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1)‖ ≤
        C_Kp * tsWHalf b c m j := by
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_ZSub, hCZSub_pos, hCZSub⟩ := exists_tsZSub_bound hb hc
  obtain ⟨C_ZW, hCZW_pos, hCZ, hCKW⟩ := exists_tsZ_and_tsKW_coeff_bound hb hc
  obtain ⟨C_subA0, hCsubA0_pos, hCsubA0⟩ := exists_tsP2A0Sub_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  set c_p : ℂ := (1 - χ₀ / starRingEnd ℂ χ₀) / 16
  set c_m : ℂ := (1 - starRingEnd ℂ χ₀ / χ₀) / 16
  set c_pZ : ℂ := χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set c_mZ : ℂ := (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
    starRingEnd ℂ χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set p0 : ℂ := -(c_pZ / χ₀) + c_mZ / starRingEnd ℂ χ₀
  set p1 : ℂ := c_pZ / (χ₀ * starRingEnd ℂ χ₀) - c_mZ / (starRingEnd ℂ χ₀ * χ₀)
  set l0 : ℂ := 1 / starRingEnd ℂ χ₀
  set l1 : ℂ := -(1 / (χ₀ * starRingEnd ℂ χ₀))
  set g0 : ℂ := 1 / χ₀
  set g1 : ℂ := -(1 / (χ₀ * starRingEnd ℂ χ₀))
  set G_B : ℂ → ℂ := fun z ↦ (g0 + g1 * z) * tsZSub b c z
  set F_ds : ℂ → ℂ := fun w ↦
    -tsP2 b c w * tsKW b c w - tsAlpha2 b c * (tsP2 b c w * tsA1 b c w)
  set R_1 : ℂ → ℂ := fun z ↦
    tsP2A0Sub b c z + (tsEigenvalue b c 1 : ℂ) * (tsP2 b c z * tsPsi b c z)
  set KW_reg : ℂ → ℂ := fun z ↦
    tsKW b c z + (c_pZ / χ₀) * (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) -
      (c_mZ / starRingEnd ℂ χ₀) * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
    (differentiableOn_tsA1Tilde hb hc).analyticAt hpac
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hZS_an : AnalyticAt ℂ (tsZSub b c) 0 := (differentiableOn_tsZSub hb hc).analyticAt hpac
  have hZ_an : AnalyticAt ℂ (tsZ b c) 0 := (differentiableOn_tsZ hb hc).analyticAt hpac
  have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
  have hchi1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
  have hchib1_an : AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχb_ne)
  have hpm2_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
  have hpm1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
  have hpm3_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-(((m - 3 : ℕ) : ℤ)))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
  have hGB_an : AnalyticAt ℂ G_B 0 :=
    (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZS_an
  have hFds_diff : DifferentiableOn ℂ F_ds (tsShrunkPacMan b c) :=
    (((differentiableOn_tsP2 b c _).neg.mul (differentiableOn_tsKW hb hc)).sub
      (((differentiableOn_tsP2 b c _).mul (differentiableOn_tsA1 hb hc)).const_mul _))
  have hKc_an : AnalyticAt ℂ (dslope F_ds 0) 0 :=
    ((Complex.differentiableOn_dslope hpac).mpr hFds_diff).analyticAt hpac
  have hR1_an : AnalyticAt ℂ R_1 0 :=
    ((differentiableOn_tsP2A0Sub hb hc).analyticAt hpac).add
      (analyticAt_const.mul (((differentiableOn_tsP2 b c _).mul
        (differentiableOn_tsPsi hb hc)).analyticAt hpac))
  have hKWreg_an : AnalyticAt ℂ KW_reg 0 :=
    (hKW_an.add (analyticAt_const.mul hchi1_an)).sub (analyticAt_const.mul hchib1_an)
  set F_pA1 : ℂ → ℂ := fun z ↦ (p0 + p1 * z) * tsA1Tilde b c z
  set F_m1 : ℂ → ℂ := fun z ↦
    -((m - 2 : ℕ) : ℂ) * F_pA1 z + (c_pZ / χ₀) * R_1 z - (tsAlpha2 b c * c_p / χ₀)
  set F_m2 : ℂ → ℂ := fun z ↦
    -p1 * tsA1Tilde b c z + dslope F_ds 0 z - R_1 z * KW_reg z +
      ((c_p / χ₀) * tsKW b c z - (1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsZ b c z)
  set F_cp : ℂ → ℂ := fun z ↦
    c_m * tsKW b c z - (l0 + l1 * z) * tsZ b c z - (c_mZ / starRingEnd ℂ χ₀) * R_1 z
  set U1 : ℂ → ℂ := deriv (fun w ↦ F_pA1 w * (χ₀ - w) ^ (-(((m - 2 : ℕ) : ℤ))))
  set U2 : ℂ → ℂ := fun z ↦
    (deriv (tsA1Tilde b c) z * G_B z) * (χ₀ - z) ^ (-(((m - 3 : ℕ) : ℤ)))
  set U3 : ℂ → ℂ := fun z ↦ F_m1 z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))
  set U4 : ℂ → ℂ := fun z ↦ F_m2 z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))
  set U5 : ℂ → ℂ := fun z ↦
    F_cp z * ((starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ))))
  have hev_all : (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) =ᶠ[𝓝 0]
      fun z ↦ U1 z + U2 z + U3 z + U4 z + U5 z := by
    filter_upwards [hpac] with z hz
    rw [tsK2_closed_form hb hc hz]
    obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1' : χ₀ - z ≠ 0 := hd1
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hPZ : tsP2 b c z * tsZ b c z = (p0 + p1 * z) + (χ₀ - z) * G_B z := by
      dsimp only [p0, p1, c_pZ, c_mZ, G_B, g0, g1]
      rw [tsZSub_def, tsP2_def, hχ']
      generalize tsZ b c z = Zv
      field_simp [hχ_ne, hχb_ne, hd1', hd2', hs2_ne, hpi_ne]; ring
    have hdiv2 : (tsP2 b c z * tsZ b c z) / (starRingEnd ℂ χ₀ - z) ^ 2 =
        (l0 + l1 * z) * tsZ b c z * (starRingEnd ℂ χ₀ - z)⁻¹ := by
      dsimp only [l0, l1]
      rw [tsP2_def, hχ']
      generalize tsZ b c z = Zv
      field_simp [hχ_ne, hχb_ne, hd2']; ring
    have hds_eq : dslope (fun w ↦ -tsP2 b c w * tsKW b c w -
        tsAlpha2 b c * tsP2 b c w * tsA1 b c w) 0 z = dslope F_ds 0 z := by
      dsimp only [F_ds]; congr 2; ext w; ring
    have hd_A1 : HasDerivAt (tsA1Tilde b c) (deriv (tsA1Tilde b c) z) z :=
      ((differentiableOn_tsA1Tilde hb hc).differentiableAt
        ((isOpen_tsShrunkPacMan hb hc).mem_nhds hz)).hasDerivAt
    have hd_lin : HasDerivAt (fun w : ℂ ↦ p0 + p1 * w) p1 z :=
      ((hasDerivAt_const z p0).add ((hasDerivAt_id' z).const_mul p1)).congr_deriv (by ring)
    have hd_FpA1 : HasDerivAt F_pA1
        (p1 * tsA1Tilde b c z + (p0 + p1 * z) * deriv (tsA1Tilde b c) z) z :=
      hd_lin.mul hd_A1
    have hd_pow : HasDerivAt (fun w ↦ (χ₀ - w) ^ (-(((m - 2 : ℕ) : ℤ))))
        (((m - 2 : ℕ) : ℂ) * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) z := by
      have hsub : HasDerivAt (fun w : ℂ ↦ χ₀ - w) (-1) z :=
        ((hasDerivAt_const z χ₀).sub (hasDerivAt_id' z)).congr_deriv (by ring)
      have hzpow := (hasDerivAt_zpow (-(((m - 2 : ℕ) : ℤ))) (χ₀ - z) (Or.inl hd1')).comp z hsub
      refine hzpow.congr_deriv ?_
      rw [show -(((m - 2 : ℕ) : ℤ)) - 1 = -(((m - 1 : ℕ) : ℤ)) by omega]; push_cast; ring
    have hU1_eq : U1 z =
        (p1 * tsA1Tilde b c z + (p0 + p1 * z) * deriv (tsA1Tilde b c) z) *
          (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ))) +
        F_pA1 z * (((m - 2 : ℕ) : ℂ) * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) :=
      (hd_FpA1.mul hd_pow).deriv
    have hp_m3 : (χ₀ - z) * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ))) =
        (χ₀ - z) ^ (-(((m - 3 : ℕ) : ℤ))) := by
      rw [← zpow_one_add₀ hd1',
        show (1 : ℤ) + -(((m - 2 : ℕ) : ℤ)) = -(((m - 3 : ℕ) : ℤ)) by omega]
    have hp_m1 : (χ₀ - z)⁻¹ * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ))) =
        (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) := by
      conv_lhs => arg 1; rw [← zpow_neg_one (χ₀ - z)]
      rw [← zpow_add₀ hd1',
        show (-1 : ℤ) + -(((m - 2 : ℕ) : ℤ)) = -(((m - 1 : ℕ) : ℤ)) by omega]
    rw [hχ', hds_eq, hdiv2, hPZ]
    dsimp only [U2, U3, U4, U5, F_m1, F_m2, F_cp, F_pA1, KW_reg, R_1, c_p, c_m] at hU1_eq ⊢
    rw [hU1_eq]
    simp only [Nat.cast_one, zpow_neg_one]
    rw [← hp_m3, ← hp_m1]
    field_simp [hχ_ne, hχb_ne, hd1', hd2']
    ring
  have hCA1' : ∀ k : ℕ, ‖tsTaylorCoeff (tsA1Tilde b c) k‖ ≤
      C_A1 / (Real.sqrt ((k : ℝ) + 1) * ‖χ₀‖ ^ k) := fun k ↦ by
    rw [← tsA1TildeCoeff_def]; exact hCA1 k
  have hA1_plain := tsA1Tilde_plain_bound hb.ne' hc hCA1_pos hCA1
  set C_FpA1 : ℝ := (‖p0‖ + 2 * ‖p1‖ * ‖χ₀‖) * C_A1
  have hFpA1_an : AnalyticAt ℂ F_pA1 0 :=
    (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hA1T_an
  have hFpA1_bd : ∀ r : ℕ,
      ‖tsTaylorCoeff F_pA1 r‖ ≤ C_FpA1 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := fun r ↦
    taylorCoeff_deg1_mul_sqrt_bound hR₀ hCA1_pos.le p0 p1 hA1T_an hCA1' r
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
          (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
      ring
    linarith
  have hR1_plain : ∀ r : ℕ, ‖tsTaylorCoeff R_1 r‖ ≤ C_R1 / ‖χ₀‖ ^ r := fun r ↦ by
    have hsq : 1 ≤ Real.sqrt ((r : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact (hR1_sqrt r).trans (div_le_div_of_nonneg_left (by dsimp only [C_R1]; positivity)
      (pow_pos hR₀ r) (le_mul_of_one_le_left (pow_nonneg hR₀.le r) hsq))
  have hKWreg_sqrt : ∀ r : ℕ,
      ‖tsTaylorCoeff KW_reg r‖ ≤ (C_ZSub / ‖χ₀‖) / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
    intro r
    have hZSub_eq : tsTaylorCoeff KW_reg r = tsTaylorCoeff (tsZSub b c) (r + 1) := by
      dsimp only [KW_reg]
      have ha1 : AnalyticAt ℂ (fun z ↦ (c_pZ / χ₀) * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
        analyticAt_const.mul hchi1_an
      have ha2 : AnalyticAt ℂ
          (fun z ↦ (c_mZ / starRingEnd ℂ χ₀) * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
        analyticAt_const.mul hchib1_an
      have ha12 : AnalyticAt ℂ
          (fun z ↦ tsKW b c z + (c_pZ / χ₀) * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 := hKW_an.add ha1
      rw [tsTaylorCoeff_sub ha12 ha2 r, tsTaylorCoeff_add hKW_an ha1 r,
        tsKW_def, tsTaylorCoeff_dslope hZ_an r,
        tsTaylorCoeff_const_mul _ hchi1_an r, tsTaylorCoeff_const_mul _ hchib1_an r,
        tsTaylorCoeff_inv_sub_pow hχ_ne le_rfl r, tsTaylorCoeff_inv_sub_pow hχb_ne le_rfl r]
      have hZS_ev : tsZSub b c =ᶠ[𝓝 0] fun z ↦
          tsZ b c z + c_pZ * (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) -
            c_mZ * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) := by
        filter_upwards [hpac] with z hz
        obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
        have hd1' : χ₀ - z ≠ 0 := hd1
        have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
        have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        dsimp only [c_pZ, c_mZ]; rw [tsZSub_def, hχ']
        simp only [Nat.cast_one, zpow_neg_one]
        generalize tsZ b c z = Zv
        field_simp [hd1', hd2', hs2_ne, hpi_ne]
      have hb1 : AnalyticAt ℂ (fun z ↦ c_pZ * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
        analyticAt_const.mul hchi1_an
      have hb2 : AnalyticAt ℂ (fun z ↦ c_mZ * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
        analyticAt_const.mul hchib1_an
      have hb12 : AnalyticAt ℂ (fun z ↦ tsZ b c z + c_pZ * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
        hZ_an.add hb1
      rw [tsTaylorCoeff_congr_nhds hZS_ev, tsTaylorCoeff_sub hb12 hb2 (r + 1),
        tsTaylorCoeff_add hZ_an hb1 (r + 1),
        tsTaylorCoeff_const_mul _ hchi1_an (r + 1), tsTaylorCoeff_const_mul _ hchib1_an (r + 1),
        tsTaylorCoeff_inv_sub_pow hχ_ne le_rfl (r + 1),
        tsTaylorCoeff_inv_sub_pow hχb_ne le_rfl (r + 1)]
      have hg1 : ∀ k : ℕ, Real.Gamma (((1 : ℕ) : ℝ) + (k : ℝ)) /
          (Real.Gamma ((1 : ℕ) : ℝ) * (k.factorial : ℝ)) = 1 := fun k ↦ by
        rw [Nat.cast_one, Real.Gamma_one, one_mul,
          show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
          div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      rw [hg1 r, hg1 (r + 1), Complex.ofReal_one, show 1 + (r + 1) = (1 + r) + 1 by omega,
        pow_succ χ₀ (1 + r), pow_succ (starRingEnd ℂ χ₀) (1 + r)]
      field_simp [hχ_ne, hχb_ne]
    rw [hZSub_eq]
    have hsq : Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt (((r + 1 : ℕ) : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    calc
      ‖tsTaylorCoeff (tsZSub b c) (r + 1)‖
        ≤ C_ZSub / (Real.sqrt (((r + 1 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (r + 1)) := hCZSub (r + 1)
      _ ≤ C_ZSub / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ (r + 1)) :=
          div_le_div_of_nonneg_left hCZSub_pos.le (by positivity)
            (mul_le_mul_of_nonneg_right hsq (by positivity))
      _ = (C_ZSub / ‖χ₀‖) / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
          rw [pow_succ]; field_simp [hR₀.ne',
            (Real.sqrt_pos.mpr (show (0 : ℝ) < (r : ℝ) + 1 by positivity)).ne']
  set C_Fm1 : ℝ := ((m - 2 : ℕ) : ℝ) * C_FpA1 + ‖c_pZ / χ₀‖ * C_R1 + ‖tsAlpha2 b c * c_p / χ₀‖
  have hFm1_an : AnalyticAt ℂ F_m1 0 :=
    ((analyticAt_const.mul hFpA1_an).add (analyticAt_const.mul hR1_an)).sub analyticAt_const
  have hFm1_bd : ∀ r : ℕ,
      ‖tsTaylorCoeff F_m1 r‖ ≤ C_Fm1 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
    intro r; dsimp only [F_m1]
    have ha1 : AnalyticAt ℂ (fun z ↦ -((m - 2 : ℕ) : ℂ) * F_pA1 z) 0 :=
      analyticAt_const.mul hFpA1_an
    have ha2 : AnalyticAt ℂ (fun z ↦ (c_pZ / χ₀) * R_1 z) 0 := analyticAt_const.mul hR1_an
    have ha12 : AnalyticAt ℂ (fun z ↦ -((m - 2 : ℕ) : ℂ) * F_pA1 z + (c_pZ / χ₀) * R_1 z) 0 :=
      ha1.add ha2
    rw [tsTaylorCoeff_sub ha12 analyticAt_const r, tsTaylorCoeff_add ha1 ha2 r,
      tsTaylorCoeff_const_mul _ hFpA1_an r, tsTaylorCoeff_const_mul _ hR1_an r,
      tsTaylorCoeff_const _ r]
    have hb1 := mul_le_mul_of_nonneg_left (hFpA1_bd r)
      (Nat.cast_nonneg (α := ℝ) (m - 2))
    have hb2 := mul_le_mul_of_nonneg_left (hR1_sqrt r) (norm_nonneg (c_pZ / χ₀))
    have hb3 : ‖(if r = 0 then tsAlpha2 b c * c_p / χ₀ else 0)‖ ≤
        ‖tsAlpha2 b c * c_p / χ₀‖ / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · simp only [hr0, ↓reduceIte, norm_zero]; positivity
    have ht1 := norm_sub_le
      (-((m - 2 : ℕ) : ℂ) * tsTaylorCoeff F_pA1 r + (c_pZ / χ₀) * tsTaylorCoeff R_1 r)
      (if r = 0 then tsAlpha2 b c * c_p / χ₀ else 0)
    have ht2 := norm_add_le (-((m - 2 : ℕ) : ℂ) * tsTaylorCoeff F_pA1 r)
      ((c_pZ / χ₀) * tsTaylorCoeff R_1 r)
    rw [norm_mul, norm_neg, Complex.norm_natCast, norm_mul] at ht2
    have hcomb : ((m - 2 : ℕ) : ℝ) * (C_FpA1 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r)) +
        ‖c_pZ / χ₀‖ * (C_R1 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r)) +
        ‖tsAlpha2 b c * c_p / χ₀‖ / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) =
        C_Fm1 / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by dsimp only [C_Fm1]; ring
    linarith
  set C_Kc : ℝ := (6 * C_ZW + ‖tsAlpha2 b c‖ * (6 * C_A1 + 4 / ‖χ₀‖)) / ‖χ₀‖
  have hKc_bd : ∀ r : ℕ, ‖tsTaylorCoeff (dslope F_ds 0) r‖ ≤ C_Kc / ‖χ₀‖ ^ r := by
    intro r
    rw [tsTaylorCoeff_dslope (hFds_diff.analyticAt hpac) r]
    set lin_p : ℂ → ℂ := fun w ↦
      (1 / χ₀ + 1 / starRingEnd ℂ χ₀) - (2 / (χ₀ * starRingEnd ℂ χ₀)) * w
    have hlinp_an : AnalyticAt ℂ lin_p 0 := analyticAt_const.sub (analyticAt_const.mul hid_an)
    have hF_ev : F_ds =ᶠ[𝓝 0] fun w ↦
        -(tsP2 b c w * tsKW b c w) -
          tsAlpha2 b c * (tsP2 b c w * tsA1Tilde b c w - lin_p w) := by
      filter_upwards [hpac] with w hw
      obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hw
      have hd1' : χ₀ - w ≠ 0 := hd1
      have hd2' : starRingEnd ℂ χ₀ - w ≠ 0 := hd2
      dsimp only [F_ds, lin_p]
      rw [tsP2_def, tsA1Tilde_def, hχ']
      generalize tsA1 b c w = a1v
      generalize tsKW b c w = kwv
      field_simp [hχ_ne, hχb_ne, hd1', hd2']; ring
    have hnPKW_an : AnalyticAt ℂ (fun w ↦ -(tsP2 b c w * tsKW b c w)) 0 := (hP2_an.mul hKW_an).neg
    have hPA1T_an : AnalyticAt ℂ (fun w ↦ tsP2 b c w * tsA1Tilde b c w) 0 := hP2_an.mul hA1T_an
    have hsub_an : AnalyticAt ℂ (fun w ↦ tsP2 b c w * tsA1Tilde b c w - lin_p w) 0 :=
      hPA1T_an.sub hlinp_an
    have hcsub_an : AnalyticAt ℂ
        (fun w ↦ tsAlpha2 b c * (tsP2 b c w * tsA1Tilde b c w - lin_p w)) 0 :=
      analyticAt_const.mul hsub_an
    rw [tsTaylorCoeff_congr_nhds hF_ev, tsTaylorCoeff_sub hnPKW_an hcsub_an (r + 1),
      tsTaylorCoeff_neg, tsTaylorCoeff_const_mul _ hsub_an (r + 1),
      tsTaylorCoeff_sub hPA1T_an hlinp_an (r + 1)]
    have hc1 := taylorCoeff_tsP2_mul_bound hb.ne' hc hCZW_pos.le hKW_an hCKW (r + 1)
    have hc2 := taylorCoeff_tsP2_mul_bound hb.ne' hc hCA1_pos.le hA1T_an hA1_plain (r + 1)
    rw [hχ'] at hc1 hc2
    have hc3 : ‖tsTaylorCoeff lin_p (r + 1)‖ ≤ (4 / ‖χ₀‖) / ‖χ₀‖ ^ (r + 1) := by
      dsimp only [lin_p]
      have hl_an : AnalyticAt ℂ (fun w ↦ (2 / (χ₀ * starRingEnd ℂ χ₀)) * w) 0 :=
        analyticAt_const.mul hid_an
      rw [tsTaylorCoeff_sub analyticAt_const hl_an (r + 1), tsTaylorCoeff_const _ (r + 1),
        tsTaylorCoeff_const_mul _ hid_an (r + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, norm_neg, norm_mul]
      rcases r with _ | r
      · have hid1 : tsTaylorCoeff (fun z : ℂ ↦ z) 1 = 1 := by
          simp [tsTaylorCoeff_def, iteratedDeriv_succ]
        rw [zero_add, pow_one, hid1, norm_one, mul_one, norm_div, norm_ofNat, norm_mul,
          Complex.norm_conj, div_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      · have hid2 : tsTaylorCoeff (fun z : ℂ ↦ z) (r + 2) = 0 := by
          rw [tsTaylorCoeff_def, iteratedDeriv_succ', iteratedDeriv_succ']; simp
        rw [hid2, norm_zero, mul_zero]; positivity
    have ht1 := norm_sub_le (-(tsTaylorCoeff (fun w ↦ tsP2 b c w * tsKW b c w) (r + 1)))
      (tsAlpha2 b c * (tsTaylorCoeff (fun w ↦ tsP2 b c w * tsA1Tilde b c w) (r + 1) -
        tsTaylorCoeff lin_p (r + 1)))
    rw [norm_neg, norm_mul] at ht1
    have ht2 := norm_sub_le (tsTaylorCoeff (fun w ↦ tsP2 b c w * tsA1Tilde b c w) (r + 1))
      (tsTaylorCoeff lin_p (r + 1))
    have hmul_al := mul_le_mul_of_nonneg_left (ht2.trans (add_le_add hc2 hc3))
      (norm_nonneg (tsAlpha2 b c))
    have htot : (6 * C_ZW) / ‖χ₀‖ ^ (r + 1) +
        ‖tsAlpha2 b c‖ * ((6 * C_A1) / ‖χ₀‖ ^ (r + 1) + (4 / ‖χ₀‖) / ‖χ₀‖ ^ (r + 1)) =
        C_Kc / ‖χ₀‖ ^ r := by
      dsimp only [C_Kc]; rw [pow_succ]; field_simp [hR₀.ne']
    linarith
  set C_Fm2 : ℝ := ‖p1‖ * C_A1 + C_Kc + 6 * C_R1 * (C_ZSub / ‖χ₀‖) +
    (‖c_p / χ₀‖ + ‖1 / (16 * χ₀ * starRingEnd ℂ χ₀)‖) * C_ZW
  have hFm2_an : AnalyticAt ℂ F_m2 0 :=
    (((analyticAt_const.mul hA1T_an).add hKc_an).sub (hR1_an.mul hKWreg_an)).add
      ((analyticAt_const.mul hKW_an).sub (analyticAt_const.mul hZ_an))
  have hFm2_bd : ∀ r : ℕ, ‖tsTaylorCoeff F_m2 r‖ ≤ C_Fm2 / ‖χ₀‖ ^ r := by
    intro r; dsimp only [F_m2]
    have ha1 : AnalyticAt ℂ (fun z ↦ -p1 * tsA1Tilde b c z) 0 := analyticAt_const.mul hA1T_an
    have ha12 : AnalyticAt ℂ (fun z ↦ -p1 * tsA1Tilde b c z + dslope F_ds 0 z) 0 :=
      ha1.add hKc_an
    have ha3 : AnalyticAt ℂ (fun z ↦ R_1 z * KW_reg z) 0 := hR1_an.mul hKWreg_an
    have ha123 : AnalyticAt ℂ
        (fun z ↦ -p1 * tsA1Tilde b c z + dslope F_ds 0 z - R_1 z * KW_reg z) 0 := ha12.sub ha3
    have hb1_an : AnalyticAt ℂ (fun z ↦ (c_p / χ₀) * tsKW b c z) 0 := analyticAt_const.mul hKW_an
    have hb2_an : AnalyticAt ℂ (fun z ↦ (1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsZ b c z) 0 :=
      analyticAt_const.mul hZ_an
    have hb12_an : AnalyticAt ℂ
        (fun z ↦ (c_p / χ₀) * tsKW b c z - (1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsZ b c z) 0 :=
      hb1_an.sub hb2_an
    rw [tsTaylorCoeff_add ha123 hb12_an r, tsTaylorCoeff_sub ha12 ha3 r,
      tsTaylorCoeff_add ha1 hKc_an r, tsTaylorCoeff_const_mul _ hA1T_an r,
      tsTaylorCoeff_sub hb1_an hb2_an r, tsTaylorCoeff_const_mul _ hKW_an r,
      tsTaylorCoeff_const_mul _ hZ_an r]
    have h1 : ‖-p1 * tsTaylorCoeff (tsA1Tilde b c) r‖ ≤ (‖p1‖ * C_A1) / ‖χ₀‖ ^ r := by
      rw [norm_mul, norm_neg]
      have ha := hA1_plain r; rw [hχ'] at ha
      exact (mul_le_mul_of_nonneg_left ha (norm_nonneg p1)).trans_eq (by ring)
    have h2 := hKc_bd r
    have h3 := inv_sqrt_mul_inv_sqrt_bound hR₀ (by dsimp only [C_R1]; positivity)
      (by positivity) hR1_an hKWreg_an hR1_sqrt hKWreg_sqrt r
    have h4 : ‖(c_p / χ₀) * tsTaylorCoeff (tsKW b c) r -
        (1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsTaylorCoeff (tsZ b c) r‖ ≤
        ((‖c_p / χ₀‖ + ‖1 / (16 * χ₀ * starRingEnd ℂ χ₀)‖) * C_ZW) / ‖χ₀‖ ^ r := by
      have ht := norm_sub_le ((c_p / χ₀) * tsTaylorCoeff (tsKW b c) r)
        ((1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsTaylorCoeff (tsZ b c) r)
      rw [norm_mul, norm_mul] at ht
      have hkw := hCKW r; have hz := hCZ r
      have hm1 := mul_le_mul_of_nonneg_left hkw (norm_nonneg (c_p / χ₀))
      have hm2 := mul_le_mul_of_nonneg_left hz (norm_nonneg (1 / (16 * χ₀ * starRingEnd ℂ χ₀)))
      have hcomb4 : ‖c_p / χ₀‖ * (C_ZW / ‖χ₀‖ ^ r) +
          ‖1 / (16 * χ₀ * starRingEnd ℂ χ₀)‖ * (C_ZW / ‖χ₀‖ ^ r) =
          ((‖c_p / χ₀‖ + ‖1 / (16 * χ₀ * starRingEnd ℂ χ₀)‖) * C_ZW) / ‖χ₀‖ ^ r := by ring
      linarith
    have ht1 := norm_add_le
      ((-p1 * tsTaylorCoeff (tsA1Tilde b c) r + tsTaylorCoeff (dslope F_ds 0) r) -
        tsTaylorCoeff (fun z ↦ R_1 z * KW_reg z) r)
      ((c_p / χ₀) * tsTaylorCoeff (tsKW b c) r -
        (1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsTaylorCoeff (tsZ b c) r)
    have ht2 := norm_sub_le
      (-p1 * tsTaylorCoeff (tsA1Tilde b c) r + tsTaylorCoeff (dslope F_ds 0) r)
      (tsTaylorCoeff (fun z ↦ R_1 z * KW_reg z) r)
    have ht3 := norm_add_le (-p1 * tsTaylorCoeff (tsA1Tilde b c) r)
      (tsTaylorCoeff (dslope F_ds 0) r)
    have hcomb : (‖p1‖ * C_A1) / ‖χ₀‖ ^ r + C_Kc / ‖χ₀‖ ^ r +
        (6 * C_R1 * (C_ZSub / ‖χ₀‖)) / ‖χ₀‖ ^ r +
        ((‖c_p / χ₀‖ + ‖1 / (16 * χ₀ * starRingEnd ℂ χ₀)‖) * C_ZW) / ‖χ₀‖ ^ r =
        C_Fm2 / ‖χ₀‖ ^ r := by dsimp only [C_Fm2]; ring
    linarith
  set C_Fcp : ℝ := (‖c_m‖ + (‖l0‖ + ‖l1‖ * ‖χ₀‖)) * C_ZW + ‖c_mZ / starRingEnd ℂ χ₀‖ * C_R1
  have hFcp_an : AnalyticAt ℂ F_cp 0 :=
    ((analyticAt_const.mul hKW_an).sub
      ((analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZ_an)).sub
      (analyticAt_const.mul hR1_an)
  have hFcp_bd : ∀ r : ℕ, ‖tsTaylorCoeff F_cp r‖ ≤ C_Fcp / ‖χ₀‖ ^ r := by
    intro r; dsimp only [F_cp]
    have ha1 : AnalyticAt ℂ (fun z ↦ c_m * tsKW b c z) 0 := analyticAt_const.mul hKW_an
    have ha2 : AnalyticAt ℂ (fun z ↦ (l0 + l1 * z) * tsZ b c z) 0 :=
      (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZ_an
    have ha12 : AnalyticAt ℂ (fun z ↦ c_m * tsKW b c z - (l0 + l1 * z) * tsZ b c z) 0 :=
      ha1.sub ha2
    have ha3 : AnalyticAt ℂ (fun z ↦ (c_mZ / starRingEnd ℂ χ₀) * R_1 z) 0 :=
      analyticAt_const.mul hR1_an
    rw [tsTaylorCoeff_sub ha12 ha3 r, tsTaylorCoeff_sub ha1 ha2 r,
      tsTaylorCoeff_const_mul _ hKW_an r, tsTaylorCoeff_const_mul _ hR1_an r]
    have h1 := mul_le_mul_of_nonneg_left (hCKW r) (norm_nonneg c_m)
    have h2 := taylorCoeff_deg1_mul_bound hR₀ hCZW_pos.le l0 l1 hZ_an hCZ r
    have h3 := mul_le_mul_of_nonneg_left (hR1_plain r) (norm_nonneg (c_mZ / starRingEnd ℂ χ₀))
    have ht1 := norm_sub_le
      (c_m * tsTaylorCoeff (tsKW b c) r - tsTaylorCoeff (fun z ↦ (l0 + l1 * z) * tsZ b c z) r)
      ((c_mZ / starRingEnd ℂ χ₀) * tsTaylorCoeff R_1 r)
    have ht2 := norm_sub_le (c_m * tsTaylorCoeff (tsKW b c) r)
      (tsTaylorCoeff (fun z ↦ (l0 + l1 * z) * tsZ b c z) r)
    rw [norm_mul] at ht1 ht2
    have hcomb : ‖c_m‖ * (C_ZW / ‖χ₀‖ ^ r) + ((‖l0‖ + ‖l1‖ * ‖χ₀‖) * C_ZW) / ‖χ₀‖ ^ r +
        ‖c_mZ / starRingEnd ℂ χ₀‖ * (C_R1 / ‖χ₀‖ ^ r) = C_Fcp / ‖χ₀‖ ^ r := by
      dsimp only [C_Fcp]; ring
    linarith
  set C_GB : ℝ := (‖g0‖ + 2 * ‖g1‖ * ‖χ₀‖) * C_ZSub + 1
  have hGB_bd : ∀ r : ℕ, ‖tsTaylorCoeff G_B r‖ ≤ C_GB / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) :=
    fun r ↦ (taylorCoeff_deg1_mul_sqrt_bound hR₀ hCZSub_pos.le g0 g1 hZS_an hCZSub r).trans
      (div_le_div_of_nonneg_right (by dsimp only [C_GB]; linarith) (by positivity))
  set C_dAGB : ℝ := 6 * (C_A1 / ‖χ₀‖) * C_GB
  have hdAGB_an : AnalyticAt ℂ (fun z ↦ deriv (tsA1Tilde b c) z * G_B z) 0 :=
    hA1T_an.deriv.mul hGB_an
  have hdAGB_bd : ∀ r : ℕ,
      ‖tsTaylorCoeff (fun z ↦ deriv (tsA1Tilde b c) z * G_B z) r‖ ≤
        C_dAGB * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
    intro r
    rw [tsTaylorCoeff_mul hA1T_an.deriv hGB_an r]
    refine (norm_sum_le _ _).trans ?_
    have ht_k : ∀ k ∈ Finset.range (r + 1),
        ‖tsTaylorCoeff (deriv (tsA1Tilde b c)) k * tsTaylorCoeff G_B (r - k)‖ ≤
          (((C_A1 / ‖χ₀‖) * C_GB * ((r : ℝ) + 1)) / ‖χ₀‖ ^ r) *
            ((1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1))) := by
      intro k hk
      have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_mul, tsTaylorCoeff_deriv, norm_mul, Complex.norm_natCast, ← tsA1TildeCoeff_def]
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk_le
      have hsq_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hd_k : ((k + 1 : ℕ) : ℝ) * ‖tsA1TildeCoeff b c (k + 1)‖ ≤
          ((C_A1 / ‖χ₀‖) * ((r : ℝ) + 1)) / (Real.sqrt ((k : ℝ) + 1) * ‖χ₀‖ ^ k) := by
        calc
          ((k + 1 : ℕ) : ℝ) * ‖tsA1TildeCoeff b c (k + 1)‖
            ≤ ((r : ℝ) + 1) * (C_A1 / (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (k + 1))) :=
              mul_le_mul hk1_le (hCA1 (k + 1)) (norm_nonneg _) (by positivity)
          _ ≤ ((r : ℝ) + 1) * (C_A1 / (Real.sqrt ((k : ℝ) + 1) * ‖χ₀‖ ^ (k + 1))) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hCA1_pos.le (by positivity)
                (mul_le_mul_of_nonneg_right hsq_le (by positivity))) (by positivity)
          _ = ((C_A1 / ‖χ₀‖) * ((r : ℝ) + 1)) / (Real.sqrt ((k : ℝ) + 1) * ‖χ₀‖ ^ k) := by
              rw [pow_succ]; field_simp [hR₀.ne',
                (Real.sqrt_pos.mpr (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).ne']
      refine (mul_le_mul hd_k (hGB_bd (r - k)) (norm_nonneg _)
        (by positivity)).trans_eq ?_
      have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (r - k) = ‖χ₀‖ ^ r := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      have hs1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs2 : Real.sqrt (((r - k : ℕ) : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hR₀.ne', hs1, hs2]; rw [← hp]; ring
    calc
      ∑ k ∈ Finset.range (r + 1),
          ‖tsTaylorCoeff (deriv (tsA1Tilde b c)) k * tsTaylorCoeff G_B (r - k)‖
        ≤ (((C_A1 / ‖χ₀‖) * C_GB * ((r : ℝ) + 1)) / ‖χ₀‖ ^ r) *
            ∑ k ∈ Finset.range (r + 1),
              (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1)) :=
          (Finset.sum_le_sum ht_k).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ (((C_A1 / ‖χ₀‖) * C_GB * ((r : ℝ) + 1)) / ‖χ₀‖ ^ r) * 6 :=
          mul_le_mul_of_nonneg_left (conv_inv_sqrt_le_six r) (by dsimp only [C_GB]; positivity)
      _ = C_dAGB * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by dsimp only [C_dAGB]; ring
  obtain ⟨C_U5, hCU5_pos, hCU5⟩ := exists_plain_conv_conj_pole_bound hb hc
    (by dsimp only [C_Fcp, C_R1]; positivity) hFcp_an hFcp_bd hm
    (by omega : 1 ≤ m - 2) le_rfl
  set C_U1 : ℝ := 4 * C_FpA1 * ‖χ₀‖ ^ (m - 1 - (m - 2)) / Real.sqrt Real.pi
  set C_U2 : ℝ := 2 * C_dAGB * ‖χ₀‖ ^ 3 / Real.sqrt Real.pi +
    2 * C_dAGB * ‖χ₀‖ ^ (m - (m - 3)) / Real.sqrt Real.pi
  set C_U3 : ℝ := 4 * C_Fm1 * ‖χ₀‖ ^ (m - (m - 1)) / Real.sqrt Real.pi
  set C_U4 : ℝ := 2 * C_Fm2 * ‖χ₀‖ ^ (m - (m - 2)) / Real.sqrt Real.pi
  set C_Kp : ℝ := C_U1 + C_U2 + C_U3 + C_U4 + C_U5 + 1
  refine ⟨C_Kp, by
    dsimp only [C_Kp, C_U1, C_U2, C_U3, C_U4, C_FpA1, C_dAGB, C_GB, C_Fm1, C_Fm2, C_Kc, C_R1]
    positivity, fun j ↦ ?_⟩
  have hU1_an : AnalyticAt ℂ U1 0 := (hFpA1_an.mul hpm2_an).deriv
  have hU2_an : AnalyticAt ℂ U2 0 := hdAGB_an.mul hpm3_an
  have hU3_an : AnalyticAt ℂ U3 0 := hFm1_an.mul hpm1_an
  have hU4_an : AnalyticAt ℂ U4 0 := hFm2_an.mul hpm2_an
  have hU5_an : AnalyticAt ℂ U5 0 := hFcp_an.mul (hchib1_an.mul hpm2_an)
  have hU12_an : AnalyticAt ℂ (fun z ↦ U1 z + U2 z) 0 := hU1_an.add hU2_an
  have hU123_an : AnalyticAt ℂ (fun z ↦ U1 z + U2 z + U3 z) 0 := hU12_an.add hU3_an
  have hU1234_an : AnalyticAt ℂ (fun z ↦ U1 z + U2 z + U3 z + U4 z) 0 := hU123_an.add hU4_an
  rw [tsTaylorCoeff_congr_nhds hev_all,
    tsTaylorCoeff_add hU1234_an hU5_an (j + 1),
    tsTaylorCoeff_add hU123_an hU4_an (j + 1),
    tsTaylorCoeff_add hU12_an hU3_an (j + 1),
    tsTaylorCoeff_add hU1_an hU2_an (j + 1)]
  have hb_U1 : ‖tsTaylorCoeff U1 (j + 1)‖ ≤ C_U1 * tsWHalf b c m j := by
    dsimp only [U1, C_U1]
    have h := deriv_inv_sqrt_conv_inv_sub_pow_bound hb.ne' hc
      (by dsimp only [C_FpA1]; positivity) hFpA1_an hFpA1_bd hm
      (by omega : 1 ≤ m - 2) le_rfl j
    rwa [hχ'] at h
  have hb_U2 : ‖tsTaylorCoeff U2 (j + 1)‖ ≤ C_U2 * tsWHalf b c m j := by
    dsimp only [U2]
    rcases eq_or_lt_of_le hm with rfl | hm4
    · have h3 : (fun z ↦ (deriv (tsA1Tilde b c) z * G_B z) * (χ₀ - z) ^ (-(((3 - 3 : ℕ) : ℤ)))) =
          fun z ↦ deriv (tsA1Tilde b c) z * G_B z := by ext z; simp
      rw [h3]
      have hd_j1 := hdAGB_bd (j + 1)
      have hfac3 : (((j + 1 : ℕ) : ℝ) + 1) / ‖χ₀‖ ^ (j + 1) =
          ‖χ₀‖ ^ 3 * (((3 + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (3 + j + 1))) := by
        have htop : ((3 + j - 1).factorial : ℝ) =
            (((j + 1 : ℕ) : ℝ) + 1) * (((j + 1).factorial : ℕ) : ℝ) := by
          rw [show 3 + j - 1 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
        have hp : ‖χ₀‖ ^ 3 * ‖χ₀‖ ^ (j + 1) = ‖χ₀‖ ^ (3 + j + 1) := by
          rw [← pow_add, show 3 + (j + 1) = 3 + j + 1 by omega]
        have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [htop, ← hp]; field_simp [hR₀.ne', hj1f]
      have hwh := factorial_sub_one_le_tsWHalf hb.ne' hc (by omega : 1 ≤ 3) j
      rw [hχ'] at hwh
      have h1 : C_dAGB * (((j + 1 : ℕ) : ℝ) + 1) / ‖χ₀‖ ^ (j + 1) =
          C_dAGB * ((((j + 1 : ℕ) : ℝ) + 1) / ‖χ₀‖ ^ (j + 1)) := mul_div_assoc _ _ _
      rw [h1, hfac3] at hd_j1
      have hm_le : ‖tsTaylorCoeff (fun z ↦ deriv (tsA1Tilde b c) z * G_B z) (j + 1)‖ ≤
          (2 * C_dAGB * ‖χ₀‖ ^ 3 / Real.sqrt Real.pi) * tsWHalf b c 3 j := by
        refine (hd_j1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hwh (by positivity))
          (by dsimp only [C_dAGB, C_GB]; positivity))).trans_eq ?_
        ring
      have hnn_u2 : 0 ≤ 2 * C_dAGB * ‖χ₀‖ ^ (3 - (3 - 3)) / Real.sqrt Real.pi := by
        dsimp only [C_dAGB, C_GB]; positivity
      exact hm_le.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hnn_u2) (tsWHalf_pos hb.ne' hc 3 j).le)
    · have h := linear_conv_inv_sub_pow_bound hb.ne' hc
        (by dsimp only [C_dAGB, C_GB]; positivity) hdAGB_an hdAGB_bd hm4
        (by omega : 1 ≤ m - 3) le_rfl j
      rw [hχ'] at h
      have hnn_u2 : 0 ≤ 2 * C_dAGB * ‖χ₀‖ ^ 3 / Real.sqrt Real.pi := by
        dsimp only [C_dAGB, C_GB]; positivity
      exact h.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hnn_u2) (tsWHalf_pos hb.ne' hc m j).le)
  have hb_U3 : ‖tsTaylorCoeff U3 (j + 1)‖ ≤ C_U3 * tsWHalf b c m j := by
    dsimp only [U3, C_U3]
    have h := inv_sqrt_conv_inv_sub_pow_bound hb.ne' hc
      (by dsimp only [C_Fm1, C_FpA1, C_R1]; positivity) hFm1_an hFm1_bd
      (by omega : 2 ≤ m) (by omega : 1 ≤ m - 1) le_rfl j
    rwa [hχ'] at h
  have hb_U4 : ‖tsTaylorCoeff U4 (j + 1)‖ ≤ C_U4 * tsWHalf b c m j := by
    dsimp only [U4, C_U4]
    have h := plain_conv_inv_sub_pow_bound hb.ne' hc
      (by dsimp only [C_Fm2, C_Kc, C_R1]; positivity) hFm2_an hFm2_bd
      hm (by omega : 1 ≤ m - 2) le_rfl j
    rwa [hχ'] at h
  have hb_U5 : ‖tsTaylorCoeff U5 (j + 1)‖ ≤ C_U5 * tsWHalf b c m j := by
    dsimp only [U5]
    exact hCU5 j
  have ht1 := norm_add_le
    (tsTaylorCoeff U1 (j + 1) + tsTaylorCoeff U2 (j + 1) +
      tsTaylorCoeff U3 (j + 1) + tsTaylorCoeff U4 (j + 1))
    (tsTaylorCoeff U5 (j + 1))
  have ht2 := norm_add_le
    (tsTaylorCoeff U1 (j + 1) + tsTaylorCoeff U2 (j + 1) + tsTaylorCoeff U3 (j + 1))
    (tsTaylorCoeff U4 (j + 1))
  have ht3 := norm_add_le (tsTaylorCoeff U1 (j + 1) + tsTaylorCoeff U2 (j + 1))
    (tsTaylorCoeff U3 (j + 1))
  have ht4 := norm_add_le (tsTaylorCoeff U1 (j + 1)) (tsTaylorCoeff U2 (j + 1))
  have hwh_nn := (tsWHalf_pos hb.ne' hc m j).le
  have hcomb_kp : C_Kp * tsWHalf b c m j =
      C_U1 * tsWHalf b c m j + C_U2 * tsWHalf b c m j + C_U3 * tsWHalf b c m j +
        C_U4 * tsWHalf b c m j + C_U5 * tsWHalf b c m j + tsWHalf b c m j := by
    dsimp only [C_Kp]; ring
  linarith

end Papers.arxiv_2509_14763
