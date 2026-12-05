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

public import Papers.arxiv_2509_14763.TwoSingularitiesWKBStep

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Subleading Kernel Bounds and Uniform Large-`m` Defect Estimates (`arXiv:2509.14763`, Section 5)

Establishes the Taylor coefficient bound `exists_tsK2_coeff_bound` on `tsK2`, the half-integer
weight bound `exists_tsBLRem_whalf_bound` on `tsBLRem` for every `m ≥ 3`, and the uniform `m ≥ 4`
linear residual bounds `‖tsCompDefect b c m 0‖ ≤ (C_def / m) * tsW1 b c m 0` and
`‖tsCompDefect b c m j‖ ≤ (C_def / m^2) * tsW1 b c m j` for all `j ≥ 1`.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Taylor coefficient bound on `tsK2` -/

theorem exists_tsK2_coeff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_K2 > 0, ∀ r : ℕ,
      ‖tsTaylorCoeff (tsK2 b c) r‖ ≤ C_K2 * ((r : ℝ) + 1) / ‖tsSingulant₀ b c‖ ^ r := by
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_PZS, hCPZS_pos, hCPZS⟩ := exists_tsP2_mul_tsZSub_coeff_bound hb hc
  obtain ⟨C_ZW, hCZW_pos, hCZ, hCKW⟩ := exists_tsZ_and_tsKW_coeff_bound hb hc
  obtain ⟨C_subA0, hCsubA0_pos, hCsubA0⟩ := exists_tsP2A0Sub_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  set c_p : ℂ := (1 - χ₀ / starRingEnd ℂ χ₀) / 16
  set c_m : ℂ := (1 - starRingEnd ℂ χ₀ / χ₀) / 16
  set c_pZ : ℂ := χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set c_mZ : ℂ := (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
    starRingEnd ℂ χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set p0 : ℂ := -(c_pZ / χ₀) + c_mZ / starRingEnd ℂ χ₀
  set p1 : ℂ := c_pZ / (χ₀ * starRingEnd ℂ χ₀) - c_mZ / (starRingEnd ℂ χ₀ * χ₀)
  set l0 : ℂ := 1 / starRingEnd ℂ χ₀
  set l1 : ℂ := -(1 / (χ₀ * starRingEnd ℂ χ₀))
  set F_ds : ℂ → ℂ := fun w ↦ -tsP2 b c w * tsKW b c w - tsAlpha2 b c * (tsP2 b c w * tsA1 b c w)
  set R_1 : ℂ → ℂ := fun z ↦ tsP2A0Sub b c z + (tsEigenvalue b c 1 : ℂ) * (tsP2 b c z * tsPsi b c z)
  set K_a : ℂ → ℂ := fun z ↦ (p0 + p1 * z) * deriv (tsA1Tilde b c) z +
    deriv (tsA1Tilde b c) z * (tsP2 b c z * tsZSub b c z)
  set K_b : ℂ → ℂ := fun z ↦
    (c_m * tsKW b c z - (l0 + l1 * z) * tsZ b c z) * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))
  set K_c : ℂ → ℂ := dslope F_ds 0
  set K_d : ℂ → ℂ := fun z ↦
    -(R_1 z * tsKW b c z) - (tsAlpha2 b c * c_p / χ₀) * (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) +
      ((c_p / χ₀) * tsKW b c z - (1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsZ b c z)
  have hev_K2 : tsK2 b c =ᶠ[𝓝 0] fun z ↦ K_a z + K_b z + K_c z + K_d z := by
    filter_upwards [hpac] with z hz
    rw [tsK2_closed_form hb hc hz]
    obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
    have hPZ : tsP2 b c z * tsZ b c z = (p0 + p1 * z) + tsP2 b c z * tsZSub b c z := by
      dsimp only [p0, p1, c_pZ, c_mZ]
      have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [tsZSub_def, tsP2_def, hχ']
      have hd1' : χ₀ - z ≠ 0 := hd1
      have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
      generalize tsZ b c z = Zv
      field_simp [hχ_ne, hχb_ne, hd1', hd2', hs2_ne, hpi_ne]; ring
    have hdiv2 : (tsP2 b c z * tsZ b c z) / (starRingEnd ℂ χ₀ - z) ^ 2 =
        (l0 + l1 * z) * tsZ b c z * (starRingEnd ℂ χ₀ - z)⁻¹ := by
      dsimp only [l0, l1]
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
      rw [tsP2_def, hχ']
      generalize tsZ b c z = Zv
      field_simp [hχ_ne, hχb_ne, hd2']; ring
    have hds_eq : dslope (fun w ↦ -tsP2 b c w * tsKW b c w -
        tsAlpha2 b c * tsP2 b c w * tsA1 b c w) 0 z = K_c z := by
      dsimp only [K_c, F_ds]; congr 2; ext w; ring
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [hχ', hds_eq, hdiv2, hPZ]
    dsimp only [K_a, K_b, K_d, R_1, c_p, c_m]
    simp only [Nat.cast_one, zpow_neg_one]
    have hd1' : χ₀ - z ≠ 0 := hd1
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
    field_simp [hχ_ne, hd1', hd2']; ring
  set C_Ka : ℝ := ((‖p0‖ + ‖p1‖ * ‖χ₀‖) + 6 * C_PZS) * (C_A1 / ‖χ₀‖)
  set C_Kb : ℝ := ((‖c_m‖ + (‖l0‖ + ‖l1‖ * ‖χ₀‖)) * C_ZW) / ‖χ₀‖
  set C_Kc : ℝ := (6 * C_ZW + ‖tsAlpha2 b c‖ * (6 * C_A1 + 4 / ‖χ₀‖)) / ‖χ₀‖
  set C_R1 : ℝ := C_subA0 + ‖(tsEigenvalue b c 1 : ℂ)‖ * C_P
  set C_Kd : ℝ := C_R1 * C_ZW + ‖tsAlpha2 b c * c_p‖ / ‖χ₀‖ ^ 2 +
    (‖c_p‖ / ‖χ₀‖ + 1 / (16 * ‖χ₀‖ ^ 2)) * C_ZW + 1
  set C_K2 : ℝ := C_Ka + C_Kb + C_Kc + C_Kd
  refine ⟨C_K2, by dsimp only [C_K2, C_Ka, C_Kb, C_Kc, C_Kd, C_R1]; positivity, fun r ↦ ?_⟩
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
    (differentiableOn_tsA1Tilde hb hc).analyticAt hpac
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hZS_an : AnalyticAt ℂ (tsZSub b c) 0 := (differentiableOn_tsZSub hb hc).analyticAt hpac
  have hZ_an : AnalyticAt ℂ (tsZ b c) 0 := (differentiableOn_tsZ hb hc).analyticAt hpac
  have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
  have hchib_an : AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχb_ne)
  have hchi_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
  have hFds_diff : DifferentiableOn ℂ F_ds (tsShrunkPacMan b c) :=
    (((differentiableOn_tsP2 b c _).neg.mul (differentiableOn_tsKW hb hc)).sub
      (((differentiableOn_tsP2 b c _).mul (differentiableOn_tsA1 hb hc)).const_mul _))
  have hR1_an : AnalyticAt ℂ R_1 0 :=
    ((differentiableOn_tsP2A0Sub hb hc).analyticAt hpac).add
      (analyticAt_const.mul (((differentiableOn_tsP2 b c _).mul
        (differentiableOn_tsPsi hb hc)).analyticAt hpac))
  have hKa1_an : AnalyticAt ℂ (fun z ↦ (p0 + p1 * z) * deriv (tsA1Tilde b c) z) 0 :=
    (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hA1T_an.deriv
  have hKa2_an : AnalyticAt ℂ (fun z ↦ deriv (tsA1Tilde b c) z * (tsP2 b c z * tsZSub b c z)) 0 :=
    hA1T_an.deriv.mul (hP2_an.mul hZS_an)
  have hKa_an : AnalyticAt ℂ K_a 0 := hKa1_an.add hKa2_an
  have hKb_in_an : AnalyticAt ℂ (fun z ↦ c_m * tsKW b c z - (l0 + l1 * z) * tsZ b c z) 0 :=
    (analyticAt_const.mul hKW_an).sub
      ((analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZ_an)
  have hKb_an : AnalyticAt ℂ K_b 0 := hKb_in_an.mul hchib_an
  have hKc_an : AnalyticAt ℂ K_c 0 :=
    ((Complex.differentiableOn_dslope hpac).mpr hFds_diff).analyticAt hpac
  have hKd_an : AnalyticAt ℂ K_d 0 :=
    ((hR1_an.mul hKW_an).neg.sub (analyticAt_const.mul hchi_an)).add
      ((analyticAt_const.mul hKW_an).sub (analyticAt_const.mul hZ_an))
  have hKab_an : AnalyticAt ℂ (fun z ↦ K_a z + K_b z) 0 := hKa_an.add hKb_an
  have hKabc_an : AnalyticAt ℂ (fun z ↦ K_a z + K_b z + K_c z) 0 := hKab_an.add hKc_an
  rw [tsTaylorCoeff_congr_nhds hev_K2,
    tsTaylorCoeff_add hKabc_an hKd_an r,
    tsTaylorCoeff_add hKab_an hKc_an r, tsTaylorCoeff_add hKa_an hKb_an r]
  have hA1_plain := tsA1Tilde_plain_bound hb.ne' hc hCA1_pos hCA1
  -- 1. Bound `K_a`
  have hb_Ka : ‖tsTaylorCoeff K_a r‖ ≤ C_Ka * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
    dsimp only [K_a]
    rw [tsTaylorCoeff_add hKa1_an hKa2_an r]
    have hdA1_bd : ∀ k : ℕ, k ≤ r →
        ‖tsTaylorCoeff (deriv (tsA1Tilde b c)) k‖ ≤
          ((C_A1 / ‖χ₀‖) * ((r : ℝ) + 1)) / (Real.sqrt ((k : ℝ) + 1) * ‖χ₀‖ ^ k) := by
      intro k hk
      rw [tsTaylorCoeff_deriv, norm_mul, Complex.norm_natCast, ← tsA1TildeCoeff_def]
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      have hsq_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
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
    -- Part `Ka1`: `(p0 + p1 * z) * deriv tsA1Tilde`
    have hb_Ka1 : ‖tsTaylorCoeff (fun z ↦ (p0 + p1 * z) * deriv (tsA1Tilde b c) z) r‖ ≤
        ((‖p0‖ + ‖p1‖ * ‖χ₀‖) * (C_A1 / ‖χ₀‖)) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
      have hzd : AnalyticAt ℂ (fun z ↦ z * deriv (tsA1Tilde b c) z) 0 := hid_an.mul hA1T_an.deriv
      have heq : (fun z ↦ (p0 + p1 * z) * deriv (tsA1Tilde b c) z) =
          fun z ↦ p0 * deriv (tsA1Tilde b c) z + p1 * (z * deriv (tsA1Tilde b c) z) := by
        ext z; ring
      have hp0d_an : AnalyticAt ℂ (fun z ↦ p0 * deriv (tsA1Tilde b c) z) 0 :=
        analyticAt_const.mul hA1T_an.deriv
      have hp1zd_an : AnalyticAt ℂ (fun z ↦ p1 * (z * deriv (tsA1Tilde b c) z)) 0 :=
        analyticAt_const.mul hzd
      rw [heq, tsTaylorCoeff_add hp0d_an hp1zd_an r,
        tsTaylorCoeff_const_mul _ hA1T_an.deriv r, tsTaylorCoeff_const_mul _ hzd r]
      have hd_plain : ∀ k : ℕ, k ≤ r →
          ‖tsTaylorCoeff (deriv (tsA1Tilde b c)) k‖ ≤
            ((C_A1 / ‖χ₀‖) * ((r : ℝ) + 1)) / ‖χ₀‖ ^ k := fun k hk ↦ by
        have hsq : 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt ((k : ℝ) + 1) :=
              Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact (hdA1_bd k hk).trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hR₀ k)
          (le_mul_of_one_le_left (pow_nonneg hR₀.le k) hsq))
      rcases r with _ | n
      · simp only [Nat.cast_zero, zero_add, mul_one, pow_zero, div_one, tsTaylorCoeff_zero_idx,
          zero_mul, mul_zero, add_zero, norm_mul]
        have h0 := hd_plain 0 le_rfl
        simp only [Nat.cast_zero, zero_add, mul_one, pow_zero, div_one,
          tsTaylorCoeff_zero_idx] at h0
        exact (mul_le_mul_of_nonneg_left h0 (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (norm_nonneg p1) hR₀.le])
            (by positivity))
      · rw [tsTaylorCoeff_mul_id hA1T_an.deriv n]
        have ht := norm_add_le (p0 * tsTaylorCoeff (deriv (tsA1Tilde b c)) (n + 1))
          (p1 * tsTaylorCoeff (deriv (tsA1Tilde b c)) n)
        rw [norm_mul, norm_mul] at ht
        have h1 := mul_le_mul_of_nonneg_left (hd_plain (n + 1) le_rfl) (norm_nonneg p0)
        have h2 := mul_le_mul_of_nonneg_left (hd_plain n (Nat.le_succ n)) (norm_nonneg p1)
        have hcomb : ‖p0‖ * (((C_A1 / ‖χ₀‖) * (((n + 1 : ℕ) : ℝ) + 1)) / ‖χ₀‖ ^ (n + 1)) +
            ‖p1‖ * (((C_A1 / ‖χ₀‖) * (((n + 1 : ℕ) : ℝ) + 1)) / ‖χ₀‖ ^ n) =
            ((‖p0‖ + ‖p1‖ * ‖χ₀‖) * (C_A1 / ‖χ₀‖)) * (((n + 1 : ℕ) : ℝ) + 1) /
              ‖χ₀‖ ^ (n + 1) := by
          rw [pow_succ]; field_simp [hR₀.ne']
        linarith
    -- Part `Ka2`: `deriv tsA1Tilde * (tsP2 * tsZSub)`
    have hb_Ka2 : ‖tsTaylorCoeff
        (fun z ↦ deriv (tsA1Tilde b c) z * (tsP2 b c z * tsZSub b c z)) r‖ ≤
        (6 * C_PZS * (C_A1 / ‖χ₀‖)) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
      have hPZS_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsZSub b c z) 0 := hP2_an.mul hZS_an
      rw [tsTaylorCoeff_mul hA1T_an.deriv hPZS_an r]
      refine (norm_sum_le _ _).trans ?_
      have ht_k : ∀ k ∈ Finset.range (r + 1),
          ‖tsTaylorCoeff (deriv (tsA1Tilde b c)) k *
            tsTaylorCoeff (fun z ↦ tsP2 b c z * tsZSub b c z) (r - k)‖ ≤
          (((C_A1 / ‖χ₀‖) * C_PZS * ((r : ℝ) + 1)) / ‖χ₀‖ ^ r) *
            ((1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1))) := by
        intro k hk
        have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul]
        refine (mul_le_mul (hdA1_bd k hk_le) (hCPZS (r - k)) (norm_nonneg _)
          (by positivity)).trans_eq ?_
        have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (r - k) = ‖χ₀‖ ^ r := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]
        have hs1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hs2 : Real.sqrt (((r - k : ℕ) : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hR₀.ne', hs1, hs2]; rw [← hp]
      calc
        ∑ k ∈ Finset.range (r + 1),
            ‖tsTaylorCoeff (deriv (tsA1Tilde b c)) k *
              tsTaylorCoeff (fun z ↦ tsP2 b c z * tsZSub b c z) (r - k)‖
          ≤ (((C_A1 / ‖χ₀‖) * C_PZS * ((r : ℝ) + 1)) / ‖χ₀‖ ^ r) *
              ∑ k ∈ Finset.range (r + 1),
                (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1)) :=
            (Finset.sum_le_sum ht_k).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ (((C_A1 / ‖χ₀‖) * C_PZS * ((r : ℝ) + 1)) / ‖χ₀‖ ^ r) * 6 :=
            mul_le_mul_of_nonneg_left (conv_inv_sqrt_le_six r) (by positivity)
        _ = (6 * C_PZS * (C_A1 / ‖χ₀‖)) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by ring
    exact (norm_add_le _ _).trans ((add_le_add hb_Ka1 hb_Ka2).trans_eq
      (by dsimp only [C_Ka]; ring))
  -- 2. Bound `K_b`
  have hb_Kb : ‖tsTaylorCoeff K_b r‖ ≤ C_Kb * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
    dsimp only [K_b]
    rw [tsTaylorCoeff_mul hKb_in_an hchib_an r]
    refine (norm_sum_le _ _).trans ?_
    have hin_bd : ∀ k : ℕ,
        ‖tsTaylorCoeff (fun z ↦ c_m * tsKW b c z - (l0 + l1 * z) * tsZ b c z) k‖ ≤
          ((‖c_m‖ + (‖l0‖ + ‖l1‖ * ‖χ₀‖)) * C_ZW) / ‖χ₀‖ ^ k := by
      intro k
      have hcmKW_an : AnalyticAt ℂ (fun z ↦ c_m * tsKW b c z) 0 := analyticAt_const.mul hKW_an
      have hlZ_an : AnalyticAt ℂ (fun z ↦ (l0 + l1 * z) * tsZ b c z) 0 :=
        (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZ_an
      rw [tsTaylorCoeff_sub hcmKW_an hlZ_an k, tsTaylorCoeff_const_mul _ hKW_an k]
      have ht := norm_sub_le (c_m * tsTaylorCoeff (tsKW b c) k)
        (tsTaylorCoeff (fun z ↦ (l0 + l1 * z) * tsZ b c z) k)
      rw [norm_mul] at ht
      have h1 := mul_le_mul_of_nonneg_left (hCKW k) (norm_nonneg c_m)
      have h2 := taylorCoeff_deg1_mul_bound hR₀ hCZW_pos.le l0 l1 hZ_an hCZ k
      linarith [show ‖c_m‖ * (C_ZW / ‖χ₀‖ ^ k) + ((‖l0‖ + ‖l1‖ * ‖χ₀‖) * C_ZW) / ‖χ₀‖ ^ k =
        ((‖c_m‖ + (‖l0‖ + ‖l1‖ * ‖χ₀‖)) * C_ZW) / ‖χ₀‖ ^ k by ring]
    have ht_k : ∀ k ∈ Finset.range (r + 1),
        ‖tsTaylorCoeff (fun z ↦ c_m * tsKW b c z - (l0 + l1 * z) * tsZ b c z) k *
          tsTaylorCoeff (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) (r - k)‖ ≤
        C_Kb / ‖χ₀‖ ^ r := by
      intro k hk
      have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_mul, tsTaylorCoeff_inv_sub_pow hχb_ne le_rfl (r - k)]
      have hpow_n : ‖(((Real.Gamma (((1 : ℕ) : ℝ) + ((r - k : ℕ) : ℝ)) /
          (Real.Gamma ((1 : ℕ) : ℝ) * (((r - k).factorial : ℕ) : ℝ)) : ℝ) : ℂ) /
          (starRingEnd ℂ χ₀) ^ (1 + (r - k)))‖ = 1 / ‖χ₀‖ ^ (1 + (r - k)) := by
        rw [Nat.cast_one, Real.Gamma_one, one_mul,
          show (1 : ℝ) + ((r - k : ℕ) : ℝ) = ((r - k : ℕ) : ℝ) + 1 by ring,
          Real.Gamma_nat_eq_factorial, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
          Complex.ofReal_one, norm_div, norm_one, Complex.norm_pow, Complex.norm_conj]
      rw [hpow_n]
      exact (mul_le_mul_of_nonneg_right (hin_bd k) (by positivity)).trans_eq (by
        dsimp only [C_Kb]
        have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (1 + (r - k)) = ‖χ₀‖ ^ (r + 1) := by
          rw [← pow_add, show k + (1 + (r - k)) = r + 1 by omega]
        have hr1 : ‖χ₀‖ ^ (r + 1) = ‖χ₀‖ * ‖χ₀‖ ^ r := pow_succ' _ _
        field_simp [hR₀.ne']
        linear_combination ((‖c_m‖ + (‖l0‖ + ‖l1‖ * ‖χ₀‖))) * (hp.trans hr1).symm)
    exact (Finset.sum_le_sum ht_k).trans_eq (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring)
  -- 3. Bound `K_c`
  have hb_Kc : ‖tsTaylorCoeff K_c r‖ ≤ C_Kc * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
    dsimp only [K_c]
    rw [tsTaylorCoeff_dslope (hFds_diff.analyticAt hpac) r]
    have hPA1_ev : (fun w ↦ tsP2 b c w * tsA1 b c w) =ᶠ[𝓝 0] fun w ↦
        tsP2 b c w * tsA1Tilde b c w -
          ((1 / χ₀ + 1 / starRingEnd ℂ χ₀) - (2 / (χ₀ * starRingEnd ℂ χ₀)) * w) := by
      filter_upwards [hpac] with w hw
      obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hw
      have hd1' : χ₀ - w ≠ 0 := hd1
      have hd2' : starRingEnd ℂ χ₀ - w ≠ 0 := hd2
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [tsP2_def, tsA1Tilde_def, hχ']
      generalize tsA1 b c w = a1v
      field_simp [hχ_ne, hχb_ne, hd1', hd2']; ring
    set lin_p : ℂ → ℂ := fun w ↦
      (1 / χ₀ + 1 / starRingEnd ℂ χ₀) - (2 / (χ₀ * starRingEnd ℂ χ₀)) * w
    have hlinp_an : AnalyticAt ℂ lin_p 0 := analyticAt_const.sub (analyticAt_const.mul hid_an)
    have hF_ev : F_ds =ᶠ[𝓝 0] fun w ↦
        -(tsP2 b c w * tsKW b c w) -
          tsAlpha2 b c * (tsP2 b c w * tsA1Tilde b c w - lin_p w) := by
      filter_upwards [hPA1_ev] with w hw
      dsimp only [F_ds]; rw [hw]; ring
    have hPKW_an : AnalyticAt ℂ (fun w ↦ tsP2 b c w * tsKW b c w) 0 := hP2_an.mul hKW_an
    have hnPKW_an : AnalyticAt ℂ (fun w ↦ -(tsP2 b c w * tsKW b c w)) 0 := hPKW_an.neg
    have hPA1T_an : AnalyticAt ℂ (fun w ↦ tsP2 b c w * tsA1Tilde b c w) 0 := hP2_an.mul hA1T_an
    have hsub_an : AnalyticAt ℂ (fun w ↦ tsP2 b c w * tsA1Tilde b c w - lin_p w) 0 :=
      hPA1T_an.sub hlinp_an
    have hcsub_an : AnalyticAt ℂ
        (fun w ↦ tsAlpha2 b c * (tsP2 b c w * tsA1Tilde b c w - lin_p w)) 0 :=
      analyticAt_const.mul hsub_an
    rw [tsTaylorCoeff_congr_nhds hF_ev,
      tsTaylorCoeff_sub hnPKW_an hcsub_an (r + 1),
      tsTaylorCoeff_neg, tsTaylorCoeff_const_mul _ hsub_an (r + 1),
      tsTaylorCoeff_sub hPA1T_an hlinp_an (r + 1)]
    have hc1 := taylorCoeff_tsP2_mul_bound hb.ne' hc hCZW_pos.le hKW_an hCKW (r + 1)
    have hc2 := taylorCoeff_tsP2_mul_bound hb.ne' hc hCA1_pos.le hA1T_an hA1_plain (r + 1)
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
    have hle1 : C_Kc / ‖χ₀‖ ^ r ≤ C_Kc * ((r : ℝ) + 1) / ‖χ₀‖ ^ r :=
      div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by dsimp only [C_Kc]; positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) r])) (pow_nonneg hR₀.le r)
    linarith
  -- 4. Bound `K_d`
  have hb_Kd : ‖tsTaylorCoeff K_d r‖ ≤ C_Kd * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
    dsimp only [K_d]
    have hd1_an : AnalyticAt ℂ
        (fun z ↦ -(R_1 z * tsKW b c z) -
          (tsAlpha2 b c * c_p / χ₀) * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      (hR1_an.mul hKW_an).neg.sub (analyticAt_const.mul hchi_an)
    have hd2_an : AnalyticAt ℂ
        (fun z ↦ (c_p / χ₀) * tsKW b c z - (1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsZ b c z) 0 :=
      (analyticAt_const.mul hKW_an).sub (analyticAt_const.mul hZ_an)
    have hnRKW_an : AnalyticAt ℂ (fun z ↦ -(R_1 z * tsKW b c z)) 0 := (hR1_an.mul hKW_an).neg
    have hcchi_an : AnalyticAt ℂ
        (fun z ↦ (tsAlpha2 b c * c_p / χ₀) * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      analyticAt_const.mul hchi_an
    have hcpKW_an : AnalyticAt ℂ (fun z ↦ (c_p / χ₀) * tsKW b c z) 0 :=
      analyticAt_const.mul hKW_an
    have hc16Z_an : AnalyticAt ℂ (fun z ↦ (1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsZ b c z) 0 :=
      analyticAt_const.mul hZ_an
    rw [tsTaylorCoeff_add hd1_an hd2_an r,
      tsTaylorCoeff_sub hnRKW_an hcchi_an r,
      tsTaylorCoeff_neg, tsTaylorCoeff_const_mul _ hchi_an r,
      tsTaylorCoeff_sub hcpKW_an hc16Z_an r,
      tsTaylorCoeff_const_mul _ hKW_an r, tsTaylorCoeff_const_mul _ hZ_an r]
    have hR1_bd : ∀ k : ℕ, ‖tsTaylorCoeff R_1 k‖ ≤ C_R1 / ‖χ₀‖ ^ k := by
      intro k; dsimp only [R_1, C_R1]
      have hPPsi_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsPsi b c z) 0 :=
        hP2_an.mul ((differentiableOn_tsPsi hb hc).analyticAt hpac)
      have hwPPsi_an : AnalyticAt ℂ
          (fun z ↦ (tsEigenvalue b c 1 : ℂ) * (tsP2 b c z * tsPsi b c z)) 0 :=
        analyticAt_const.mul hPPsi_an
      rw [tsTaylorCoeff_add ((differentiableOn_tsP2A0Sub hb hc).analyticAt hpac) hwPPsi_an k,
        tsTaylorCoeff_const_mul _ hPPsi_an k, ← tsPCoeff_def]
      have hsq : 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((k : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hs1 := (hCsubA0 k).trans (div_le_div_of_nonneg_left hCsubA0_pos.le (pow_pos hR₀ k)
        (le_mul_of_one_le_left (pow_nonneg hR₀.le k) hsq))
      have hs2 := (hCP k).trans (div_le_div_of_nonneg_left hCP_pos.le (pow_pos hR₀ k)
        (le_mul_of_one_le_left (pow_nonneg hR₀.le k) hsq))
      have ht := norm_add_le (tsTaylorCoeff (tsP2A0Sub b c) k)
        ((tsEigenvalue b c 1 : ℂ) * tsPCoeff b c k)
      rw [norm_mul] at ht
      have hm := mul_le_mul_of_nonneg_left hs2 (norm_nonneg (tsEigenvalue b c 1 : ℂ))
      linarith [show C_subA0 / ‖χ₀‖ ^ k + ‖(tsEigenvalue b c 1 : ℂ)‖ * (C_P / ‖χ₀‖ ^ k) =
        (C_subA0 + ‖(tsEigenvalue b c 1 : ℂ)‖ * C_P) / ‖χ₀‖ ^ k by ring]
    have hb_R1KW : ‖tsTaylorCoeff (fun z ↦ R_1 z * tsKW b c z) r‖ ≤
        (C_R1 * C_ZW) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
      rw [tsTaylorCoeff_mul hR1_an hKW_an r]
      refine (norm_sum_le _ _).trans ?_
      have ht_k : ∀ k ∈ Finset.range (r + 1),
          ‖tsTaylorCoeff R_1 k * tsTaylorCoeff (tsKW b c) (r - k)‖ ≤
            (C_R1 * C_ZW) / ‖χ₀‖ ^ r := by
        intro k hk
        have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul]
        exact (mul_le_mul (hR1_bd k) (hCKW (r - k)) (norm_nonneg _)
          (by dsimp only [C_R1]; positivity)).trans_eq (by
          have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (r - k) = ‖χ₀‖ ^ r := by
            rw [← pow_add, Nat.add_sub_of_le hk_le]
          field_simp [hR₀.ne']; rw [← hp]; ring)
      exact (Finset.sum_le_sum ht_k).trans_eq (by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring)
    have hb_pole : ‖(tsAlpha2 b c * c_p / χ₀) *
        tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) r‖ ≤
        (‖tsAlpha2 b c * c_p‖ / ‖χ₀‖ ^ 2) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
      rw [norm_mul, norm_div, tsTaylorCoeff_inv_sub_pow hχ_ne le_rfl r]
      have hpow_n : ‖(((Real.Gamma (((1 : ℕ) : ℝ) + (r : ℝ)) /
          (Real.Gamma ((1 : ℕ) : ℝ) * (r.factorial : ℝ)) : ℝ) : ℂ) / χ₀ ^ (1 + r))‖ =
          1 / ‖χ₀‖ ^ (1 + r) := by
        rw [Nat.cast_one, Real.Gamma_one, one_mul,
          show (1 : ℝ) + (r : ℝ) = (r : ℝ) + 1 by ring,
          Real.Gamma_nat_eq_factorial, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
          Complex.ofReal_one, norm_div, norm_one, Complex.norm_pow]
      rw [hpow_n]
      have heq : (‖tsAlpha2 b c * c_p‖ / ‖χ₀‖) * (1 / ‖χ₀‖ ^ (1 + r)) =
          (‖tsAlpha2 b c * c_p‖ / ‖χ₀‖ ^ 2) / ‖χ₀‖ ^ r := by
        rw [show 1 + r = r + 1 by omega, pow_succ]; field_simp [hR₀.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r]))
        (pow_nonneg hR₀.le r)
    have hb_lin : ‖(c_p / χ₀) * tsTaylorCoeff (tsKW b c) r -
        (1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsTaylorCoeff (tsZ b c) r‖ ≤
        ((‖c_p‖ / ‖χ₀‖ + 1 / (16 * ‖χ₀‖ ^ 2)) * C_ZW) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
      have ht := norm_sub_le ((c_p / χ₀) * tsTaylorCoeff (tsKW b c) r)
        ((1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsTaylorCoeff (tsZ b c) r)
      have hn1 : ‖(c_p / χ₀) * tsTaylorCoeff (tsKW b c) r‖ ≤
          (‖c_p‖ / ‖χ₀‖) * (C_ZW / ‖χ₀‖ ^ r) := by
        rw [norm_mul, div_eq_mul_inv c_p, norm_mul, norm_inv, ← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hCKW r) (by positivity)
      have hn2 : ‖(1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsTaylorCoeff (tsZ b c) r‖ ≤
          (1 / (16 * ‖χ₀‖ ^ 2)) * (C_ZW / ‖χ₀‖ ^ r) := by
        rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, norm_ofNat, Complex.norm_conj,
          show 16 * ‖χ₀‖ * ‖χ₀‖ = 16 * ‖χ₀‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (hCZ r) (by positivity)
      have hcomb : (‖c_p‖ / ‖χ₀‖) * (C_ZW / ‖χ₀‖ ^ r) +
          (1 / (16 * ‖χ₀‖ ^ 2)) * (C_ZW / ‖χ₀‖ ^ r) =
          ((‖c_p‖ / ‖χ₀‖ + 1 / (16 * ‖χ₀‖ ^ 2)) * C_ZW) / ‖χ₀‖ ^ r := by ring
      have hle1 : ((‖c_p‖ / ‖χ₀‖ + 1 / (16 * ‖χ₀‖ ^ 2)) * C_ZW) / ‖χ₀‖ ^ r ≤
          ((‖c_p‖ / ‖χ₀‖ + 1 / (16 * ‖χ₀‖ ^ 2)) * C_ZW) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r :=
        div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r]))
          (pow_nonneg hR₀.le r)
      linarith
    have ht1 := norm_add_le
      (-(tsTaylorCoeff (fun z ↦ R_1 z * tsKW b c z) r) -
        (tsAlpha2 b c * c_p / χ₀) * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) r)
      ((c_p / χ₀) * tsTaylorCoeff (tsKW b c) r -
        (1 / (16 * χ₀ * starRingEnd ℂ χ₀)) * tsTaylorCoeff (tsZ b c) r)
    have ht2 := norm_sub_le (-(tsTaylorCoeff (fun z ↦ R_1 z * tsKW b c z) r))
      ((tsAlpha2 b c * c_p / χ₀) * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) r)
    rw [norm_neg] at ht2
    have hsum : (C_R1 * C_ZW) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r +
        (‖tsAlpha2 b c * c_p‖ / ‖χ₀‖ ^ 2) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r +
        ((‖c_p‖ / ‖χ₀‖ + 1 / (16 * ‖χ₀‖ ^ 2)) * C_ZW) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r ≤
        C_Kd * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by
      have hrw : (C_R1 * C_ZW) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r +
          (‖tsAlpha2 b c * c_p‖ / ‖χ₀‖ ^ 2) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r +
          ((‖c_p‖ / ‖χ₀‖ + 1 / (16 * ‖χ₀‖ ^ 2)) * C_ZW) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r =
          (C_R1 * C_ZW + ‖tsAlpha2 b c * c_p‖ / ‖χ₀‖ ^ 2 +
            (‖c_p‖ / ‖χ₀‖ + 1 / (16 * ‖χ₀‖ ^ 2)) * C_ZW) * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by ring
      rw [hrw]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C_Kd]; linarith) (by positivity))
        (pow_nonneg hR₀.le r)
    linarith
  have ht1 := norm_add_le (tsTaylorCoeff K_a r + tsTaylorCoeff K_b r + tsTaylorCoeff K_c r)
    (tsTaylorCoeff K_d r)
  have ht2 := norm_add_le (tsTaylorCoeff K_a r + tsTaylorCoeff K_b r) (tsTaylorCoeff K_c r)
  have ht3 := norm_add_le (tsTaylorCoeff K_a r) (tsTaylorCoeff K_b r)
  have htot : C_Ka * ((r : ℝ) + 1) / ‖χ₀‖ ^ r + C_Kb * ((r : ℝ) + 1) / ‖χ₀‖ ^ r +
      C_Kc * ((r : ℝ) + 1) / ‖χ₀‖ ^ r + C_Kd * ((r : ℝ) + 1) / ‖χ₀‖ ^ r =
      C_K2 * ((r : ℝ) + 1) / ‖χ₀‖ ^ r := by dsimp only [C_K2]; ring
  linarith

/-! ### `tsBLRem` `tsWHalf` bound (`m ≥ 3`) and uniform `m ≥ 4` bound on `tsCompDefect` -/

private lemma tsQ0_conv_tsUPlusBL_bound {b c C_Q0 C_amp : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hCQ0_pos : 0 < C_Q0) (hCamp_pos : 0 < C_amp)
    (hCQ0 : ∀ r : ℕ, ‖tsTaylorCoeff (tsQ0 b c) r‖ ≤ C_Q0 / ‖tsSingulant₀ b c‖ ^ r)
    (hCamp : ∀ n : ℕ, 2 ≤ n → |tsAmp n| ≤ C_amp * ((n - 2).factorial : ℝ))
    {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    ‖∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1)‖ ≤
      (C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖tsSingulant₀ b c‖) *
        ((if 4 ≤ m then 2 / ((m - 2 : ℕ) : ℝ) else 2) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖tsSingulant₀ b c‖ ^ (m + j + 1)))) := by
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  rcases eq_or_ne j 0 with rfl | hj_ne
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsTaylorCoeff_zero_idx,
      tsQ0_zero hb hc, zero_mul, norm_zero]
    have hif_nn : 0 ≤ (if 4 ≤ m then 2 / ((m - 2 : ℕ) : ℝ) else 2) := by
      split_ifs <;> positivity
    positivity
  · have hsp : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp), tsTaylorCoeff_zero_idx, tsQ0_zero hb hc, zero_mul,
      zero_add]
    refine (norm_sum_le _ _).trans ?_
    have hamp_rat : ((m - 2 : ℕ) : ℝ) * |tsAmp (m - 1)| / Real.Gamma ((m - 1 : ℕ) : ℝ) ≤
        C_amp := by
      have hgm : Real.Gamma ((m - 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) * ((m - 3).factorial : ℝ) := by
        have hrw : ((m - 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show m - 1 = (m - 2) + 1 by omega)
        have hfac : ((m - 2).factorial : ℝ) = ((m - 2 : ℕ) : ℝ) * ((m - 3).factorial : ℝ) := by
          conv_lhs => rw [show m - 2 = (m - 3) + 1 by omega, Nat.factorial_succ]
          rw [show (m - 3) + 1 = m - 2 by omega, Nat.cast_mul]
        rw [hrw, Real.Gamma_nat_eq_factorial, hfac]
      have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hgm, div_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left (hCamp (m - 1) (by omega))
        (Nat.cast_nonneg (m - 2))
      rw [show m - 1 - 2 = m - 3 by omega] at hm
      linarith
    have hterm : ∀ r ∈ Finset.Icc 1 j,
        ‖tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1)‖ ≤
          ((C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖χ₀‖) / ‖χ₀‖ ^ (m + j + 1)) *
            (((m - 2 + (j - r + 1)).factorial : ℝ) /
              (((j - r + 1 : ℕ) : ℝ) * (((j - r + 1).factorial : ℕ) : ℝ))) := by
      intro r hr
      have hr_le : r ≤ j := (Finset.mem_Icc.mp hr).2
      set k := j - r + 1
      rw [norm_mul, tsUPlusBL_def]
      simp only [show k ≠ 0 by dsimp only [k]; omega, ↓reduceIte,
        show m - 1 - 1 = m - 2 by omega]
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      have hg_num : Real.Gamma (((m - 1 : ℕ) : ℝ) + (k : ℝ)) = ((m - 2 + k).factorial : ℝ) := by
        have hrw : ((m - 1 : ℕ) : ℝ) + (k : ℝ) = ((m - 2 + k : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show (m - 1) + k = (m - 2 + k) + 1 by omega)
        rw [hrw, Real.Gamma_nat_eq_factorial]
      have hgm_pos : 0 < Real.Gamma ((m - 1 : ℕ) : ℝ) :=
        Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))
      rw [hχ', hg_num, norm_div, norm_mul, norm_mul, norm_div, Complex.norm_natCast, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_pow]
      have hbl_le : (‖tsAlpha2 b c‖ / (k : ℝ)) * (((m - 2 : ℕ) : ℝ) * |tsAmp (m - 1)|) *
          (((m - 2 + k).factorial : ℝ) / (Real.Gamma ((m - 1 : ℕ) : ℝ) * (k.factorial : ℝ))) /
          ‖χ₀‖ ^ (m - 1 + k) ≤
          (‖tsAlpha2 b c‖ * C_amp / ‖χ₀‖ ^ (m - 1 + k)) *
            (((m - 2 + k).factorial : ℝ) / ((k : ℝ) * (k.factorial : ℝ))) := by
        have heq_l : (‖tsAlpha2 b c‖ / (k : ℝ)) * (((m - 2 : ℕ) : ℝ) * |tsAmp (m - 1)|) *
            (((m - 2 + k).factorial : ℝ) / (Real.Gamma ((m - 1 : ℕ) : ℝ) * (k.factorial : ℝ))) /
            ‖χ₀‖ ^ (m - 1 + k) =
            (((m - 2 : ℕ) : ℝ) * |tsAmp (m - 1)| / Real.Gamma ((m - 1 : ℕ) : ℝ)) *
              ((‖tsAlpha2 b c‖ / ‖χ₀‖ ^ (m - 1 + k)) *
                (((m - 2 + k).factorial : ℝ) / ((k : ℝ) * (k.factorial : ℝ)))) := by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [k]; omega)
          have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hgm_ne : Real.Gamma ((m - 1 : ℕ) : ℝ) ≠ 0 :=
            (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
          field_simp [hk_ne, hkf_ne, hgm_ne, hR₀.ne']
        rw [heq_l]
        exact (mul_le_mul_of_nonneg_right hamp_rat (by positivity)).trans_eq (by ring)
      refine (mul_le_mul (hCQ0 r) hbl_le (by positivity) (by positivity)).trans_eq ?_
      have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (m - 1 + k) * ‖χ₀‖ = ‖χ₀‖ ^ (m + j + 1) := by
        rw [← pow_add, ← pow_succ, show r + (m - 1 + k) + 1 = m + j + 1 by dsimp only [k]; omega]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [k]; omega)
      field_simp [hR₀.ne', hk_ne,
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0)]
      rw [← hp]; ring
    have hrefl : ∑ r ∈ Finset.Icc 1 j,
          (((m - 2 + (j - r + 1)).factorial : ℝ) /
            (((j - r + 1 : ℕ) : ℝ) * (((j - r + 1).factorial : ℕ) : ℝ))) =
        ∑ k ∈ Finset.Icc 1 j, ((m - 2 + k).factorial : ℝ) / ((k : ℝ) * (k.factorial : ℝ)) := by
      refine Finset.sum_bij (fun r _ ↦ j - r + 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨j - k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intros; rfl
    calc
      ∑ r ∈ Finset.Icc 1 j, ‖tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1)‖
        ≤ ((C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖χ₀‖) / ‖χ₀‖ ^ (m + j + 1)) *
            ∑ k ∈ Finset.Icc 1 j,
              ((m - 2 + k).factorial : ℝ) / ((k : ℝ) * (k.factorial : ℝ)) := by
          refine (Finset.sum_le_sum hterm).trans_eq ?_
          rw [← Finset.mul_sum, hrefl]
      _ ≤ ((C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖χ₀‖) / ‖χ₀‖ ^ (m + j + 1)) *
            ((if 4 ≤ m then 2 / ((m - 2 : ℕ) : ℝ) else 2) *
              (((m + j - 1).factorial : ℝ) / (((j + 1).factorial : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_bl_factorial_bound hm j) (by positivity)
      _ = (C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖χ₀‖) *
            ((if 4 ≤ m then 2 / ((m - 2 : ℕ) : ℝ) else 2) *
              (((m + j - 1).factorial : ℝ) /
                ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) := by
          field_simp [hR₀.ne',
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1)) :
              (((j + 1).factorial : ℕ) : ℝ) ≠ 0)]

/-- Half-integer weight bound `‖tsBLRem b c m j‖ ≤ C_rem * tsWHalf b c m j` for every fixed
`m ≥ 3`. -/
theorem exists_tsBLRem_whalf_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 3 ≤ m) :
    ∃ C_rem > 0, ∀ j : ℕ, ‖tsBLRem b c m j‖ ≤ C_rem * tsWHalf b c m j := by
  obtain ⟨C_amp, hCamp_pos, hCamp⟩ := exists_tsAmp_bound
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_Q0, hCQ0_pos, hCQ0⟩ := exists_tsQ0_coeff_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨hP2_coeff, hP2_vanish⟩ := tsP2_taylorCoeff_bound_and_vanish hb.ne' hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
    (differentiableOn_tsA1Tilde hb hc).analyticAt hpac
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hA1_plain := tsA1Tilde_plain_bound hb.ne' hc hCA1_pos hCA1
  set c_m := (tsAmp m : ℂ) * tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / χ₀ ^ m
  set c_m1 := (tsAmp (m - 1) : ℂ) * tsAlpha2 b c * ((m - 2 : ℕ) : ℂ) / χ₀ ^ (m - 1)
  set K_geom : ℝ := ‖c_m‖ * (2 / ‖χ₀‖) + ‖c_m1‖ * (4 / ‖χ₀‖ ^ 2 + 6 * C_A1 / ‖χ₀‖) +
    |tsAmp (m - 1)| * (‖tsKW b c 0‖ / ‖χ₀‖ ^ (m - 2)) * (C_Q0 / ‖χ₀‖) +
    ‖tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0‖ * (C_P / ‖χ₀‖)
  set K_bl : ℝ := 2 * (C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖χ₀‖)
  set C_rem : ℝ := K_geom * (2 * ‖χ₀‖ ^ (m + 1) / Real.sqrt Real.pi) +
    K_bl * (2 / Real.sqrt Real.pi) + 1
  refine ⟨C_rem, by dsimp only [C_rem, K_geom, K_bl]; positivity, fun j ↦ ?_⟩
  rw [tsBLRem_def]
  have hdP2_bd : ‖tsTaylorCoeff (deriv (tsP2 b c)) (j + 1)‖ ≤ (4 / ‖χ₀‖ ^ 2) / ‖χ₀‖ ^ j := by
    rw [tsTaylorCoeff_deriv, norm_mul, Complex.norm_natCast]
    rcases j with _ | j
    · simp only [zero_add, pow_zero, div_one]; push_cast
      exact (mul_le_mul_of_nonneg_left (hP2_coeff 2) zero_le_two).trans_eq (by ring)
    · rw [hP2_vanish (j + 1 + 1 + 1) (by omega), norm_zero, mul_zero]; positivity
  have hA1P2_bd : ‖tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)‖ ≤
      (6 * C_A1 / ‖χ₀‖) / ‖χ₀‖ ^ j := by
    have hcomm : (fun z ↦ tsA1Tilde b c z * tsP2 b c z) =
        fun z ↦ tsP2 b c z * tsA1Tilde b c z := by ext z; ring
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [hcomm]
    exact (taylorCoeff_tsP2_mul_bound hb.ne' hc hCA1_pos.le hA1T_an hA1_plain (j + 1)).trans_eq
      (by rw [hχ', pow_succ]; field_simp [hR₀.ne'])
  have hp1 : ‖-c_m * tsTaylorCoeff (tsP2 b c) (j + 1)‖ ≤ (‖c_m‖ * (2 / ‖χ₀‖)) / ‖χ₀‖ ^ j := by
    rw [norm_mul, norm_neg]
    exact (mul_le_mul_of_nonneg_left (hP2_coeff (j + 1)) (norm_nonneg _)).trans_eq
      (by rw [pow_succ]; field_simp [hR₀.ne'])
  have hp2 : ‖c_m1 * (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
        tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1))‖ ≤
      (‖c_m1‖ * (4 / ‖χ₀‖ ^ 2 + 6 * C_A1 / ‖χ₀‖)) / ‖χ₀‖ ^ j := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hdP2_bd hA1P2_bd))
      (norm_nonneg _)).trans_eq (by ring)
  have hp3 : ‖(tsAmp (m - 1) : ℂ) * (tsKW b c 0 / χ₀ ^ (m - 2)) *
        tsTaylorCoeff (tsQ0 b c) (j + 1)‖ ≤
      (|tsAmp (m - 1)| * (‖tsKW b c 0‖ / ‖χ₀‖ ^ (m - 2)) * (C_Q0 / ‖χ₀‖)) / ‖χ₀‖ ^ j := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_pow]
    exact (mul_le_mul_of_nonneg_left (hCQ0 (j + 1)) (by positivity)).trans_eq
      (by rw [pow_succ]; field_simp [hR₀.ne'])
  have hp5 : ‖tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1)‖ ≤
      (‖tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0‖ * (C_P / ‖χ₀‖)) / ‖χ₀‖ ^ j := by
    rw [norm_mul]
    have hsq : 1 ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)])
    have hPj := (hCP (j + 1)).trans (div_le_div_of_nonneg_left hCP_pos.le (pow_pos hR₀ (j + 1))
      (le_mul_of_one_le_left (pow_nonneg hR₀.le _) hsq))
    exact (mul_le_mul_of_nonneg_left hPj (norm_nonneg _)).trans_eq
      (by rw [pow_succ]; field_simp [hR₀.ne'])
  have hp4 : ‖∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1)‖ ≤
      (K_bl * (2 / Real.sqrt Real.pi)) * tsWHalf b c m j := by
    have hbl := tsQ0_conv_tsUPlusBL_bound hb hc hCQ0_pos hCamp_pos hCQ0 hCamp hm j
    have hif_le : (if 4 ≤ m then 2 / ((m - 2 : ℕ) : ℝ) else 2) ≤ 2 := by
      split_ifs with hm4
      · exact div_le_self zero_le_two (Nat.one_le_cast.mpr (by omega))
      · exact le_rfl
    have h1 : (C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖χ₀‖) *
        ((if 4 ≤ m then 2 / ((m - 2 : ℕ) : ℝ) else 2) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) ≤
        K_bl * (((m + j - 1).factorial : ℝ) /
          ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) := by
      dsimp only [K_bl]
      have hm_le := mul_le_mul_of_nonneg_right hif_le
        (show 0 ≤ ((m + j - 1).factorial : ℝ) /
          ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)) by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hm_le
        (show 0 ≤ C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖χ₀‖ by positivity)]
    exact (hbl.trans h1).trans
      ((mul_le_mul_of_nonneg_left (factorial_sub_one_le_tsWHalf hb.ne' hc (by omega) j)
        (by dsimp only [K_bl]; positivity)).trans_eq (by ring))
  have hgeom_wh := mul_le_mul_of_nonneg_left
    (inv_pow_le_tsWHalf hb.ne' hc (by omega : 2 ≤ m) j)
    (show 0 ≤ K_geom by dsimp only [K_geom]; positivity)
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [hχ']
  change ‖-c_m * tsTaylorCoeff (tsP2 b c) (j + 1) +
      c_m1 * (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
        tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)) +
      (tsAmp (m - 1) : ℂ) * (tsKW b c 0 / χ₀ ^ (m - 2)) * tsTaylorCoeff (tsQ0 b c) (j + 1) -
      (∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1)) +
      tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1)‖ ≤
    C_rem * tsWHalf b c m j
  have ht_a := norm_add_le
    (-c_m * tsTaylorCoeff (tsP2 b c) (j + 1) +
      c_m1 * (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
        tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)) +
      (tsAmp (m - 1) : ℂ) * (tsKW b c 0 / χ₀ ^ (m - 2)) * tsTaylorCoeff (tsQ0 b c) (j + 1) -
      (∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1)))
    (tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1))
  have ht_b := norm_sub_le
    (-c_m * tsTaylorCoeff (tsP2 b c) (j + 1) +
      c_m1 * (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
        tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)) +
      (tsAmp (m - 1) : ℂ) * (tsKW b c 0 / χ₀ ^ (m - 2)) * tsTaylorCoeff (tsQ0 b c) (j + 1))
    (∑ r ∈ Finset.range (j + 1),
      tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1))
  have ht_c := norm_add_le
    (-c_m * tsTaylorCoeff (tsP2 b c) (j + 1) +
      c_m1 * (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
        tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)))
    ((tsAmp (m - 1) : ℂ) * (tsKW b c 0 / χ₀ ^ (m - 2)) * tsTaylorCoeff (tsQ0 b c) (j + 1))
  have ht_d := norm_add_le (-c_m * tsTaylorCoeff (tsP2 b c) (j + 1))
    (c_m1 * (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
      tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)))
  have hsum_geom : (‖c_m‖ * (2 / ‖χ₀‖)) / ‖χ₀‖ ^ j +
      (‖c_m1‖ * (4 / ‖χ₀‖ ^ 2 + 6 * C_A1 / ‖χ₀‖)) / ‖χ₀‖ ^ j +
      (|tsAmp (m - 1)| * (‖tsKW b c 0‖ / ‖χ₀‖ ^ (m - 2)) * (C_Q0 / ‖χ₀‖)) / ‖χ₀‖ ^ j +
      (‖tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0‖ * (C_P / ‖χ₀‖)) / ‖χ₀‖ ^ j =
      K_geom * (1 / ‖χ₀‖ ^ j) := by dsimp only [K_geom]; ring
  have hwh_nn := (tsWHalf_pos hb.ne' hc m j).le
  dsimp only [C_rem]
  linarith

/-- Uniform large-`m` linear residual bounds (`m ≥ 4`):
1. `‖tsCompDefect b c m 0‖ ≤ (C_def / m) * tsW1 b c m 0`, and
2. `‖tsCompDefect b c m j‖ ≤ (C_def / m^2) * tsW1 b c m j` for all `j ≥ 1`. -/
theorem exists_tsCompDefect_uniform_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_def > 0,
      (∀ m : ℕ, 4 ≤ m → ‖tsCompDefect b c m 0‖ ≤ (C_def / (m : ℝ)) * tsW1 b c m 0) ∧
      (∀ m : ℕ, 4 ≤ m → ∀ j : ℕ, 1 ≤ j →
        ‖tsCompDefect b c m j‖ ≤ (C_def / (m : ℝ) ^ 2) * tsW1 b c m j) := by
  obtain ⟨C_amp, hCamp_pos, hCamp⟩ := exists_tsAmp_bound
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := exists_tsJtilde_coeff_bound hb hc
  obtain ⟨C_K2, hCK2_pos, hCK2⟩ := exists_tsK2_coeff_bound hb hc
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_Q0, hCQ0_pos, hCQ0⟩ := exists_tsQ0_coeff_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨C_Y0, hCY0_pos, hCY0⟩ := norm_tsYPlusGen_zero_bound hb hc
  obtain ⟨hP2_coeff, hP2_vanish⟩ := tsP2_taylorCoeff_bound_and_vanish hb.ne' hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hJt_an : AnalyticAt ℂ (tsJtilde b c) 0 := (differentiableOn_tsJtilde hb hc).analyticAt hpac
  have hK2_an : AnalyticAt ℂ (tsK2 b c) 0 := by
    have hdK2 : DifferentiableOn ℂ (tsK2 b c) (tsShrunkPacMan b c) := by
      rw [funext (tsK2_def b c)]
      have hPZ := (differentiableOn_tsP2 b c _).mul (differentiableOn_tsZ hb hc)
      have hdJ : DifferentiableOn ℂ (deriv (tsJtilde b c)) (tsShrunkPacMan b c) := fun z hz ↦
        (((differentiableOn_tsJtilde hb hc).analyticAt
          ((isOpen_tsShrunkPacMan hb hc).mem_nhds hz)).deriv).differentiableAt
        |>.differentiableWithinAt
      exact (((hPZ.const_mul _).div
        (((differentiableOn_const _).sub differentiableOn_id).pow 2)
        fun z hz ↦ pow_ne_zero 2 (tsSub_chi0_ne_zero hb hc hz).1).add hdJ).add
        ((differentiableOn_tsA1Tilde hb hc).mul (differentiableOn_tsJtilde hb hc)) |>.sub
        ((differentiableOn_tsQ0 hb hc).mul (differentiableOn_tsKW hb hc))
    exact hdK2.analyticAt hpac
  have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
    (differentiableOn_tsA1Tilde hb hc).analyticAt hpac
  have hA1_plain := tsA1Tilde_plain_bound hb.ne' hc hCA1_pos hCA1
  -- Common `O(1 / m^2)` constant for the `m ≥ 4` WKB + subleading BL pieces (valid for ALL `j`)
  set C_sq_core : ℝ :=
    3 * C_amp * C_J * ‖χ₀‖ +
    3 * C_amp * C_K2 * ‖χ₀‖ ^ 2 +
    2 * C_amp * ‖tsAlpha2 b c‖ * (4 + 6 * C_A1 * ‖χ₀‖) +
    2 * C_amp * ‖tsKW b c 0‖ * C_Q0 * ‖χ₀‖ ^ 2 +
    4 * C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖χ₀‖
  set C_top : ℝ := 2 * C_amp * ‖tsAlpha2 b c‖ + C_Y0 * C_P
  set C_def : ℝ := 2 * (C_sq_core + 2 * C_top) + 1
  have hsq_bound : ∀ m : ℕ, 4 ≤ m → ∀ j : ℕ,
      ‖tsDPlus b c m j -
          (-((tsAmp m : ℂ) * tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / χ₀ ^ m) *
              tsTaylorCoeff (tsP2 b c) (j + 1) +
            tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1))‖ ≤
        (C_sq_core / (m : ℝ) ^ 2) * tsW1 b c m j := by
    intro m hm j
    have hm3 : 3 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpm1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) 0 :=
      (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
    have hpm2_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) 0 :=
      (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
    -- Rewrite `tsDPlus - top_two` into 5 `O(1 / m^2)` pieces
    have hdiff_eq : tsDPlus b c m j -
        (-((tsAmp m : ℂ) * tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / χ₀ ^ m) *
            tsTaylorCoeff (tsP2 b c) (j + 1) +
          tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1)) =
        ((tsAmp (m - 1) : ℂ) * (-(15 / (16 * (m : ℂ)))) *
            tsTaylorCoeff (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1)) +
          ((tsAmp (m - 1) : ℂ) *
            tsTaylorCoeff (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1)) +
          (((tsAmp (m - 1) : ℂ) * tsAlpha2 b c * ((m - 2 : ℕ) : ℂ) / χ₀ ^ (m - 1)) *
            (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
              tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1))) +
          ((tsAmp (m - 1) : ℂ) * (tsKW b c 0 / χ₀ ^ (m - 2)) * tsTaylorCoeff (tsQ0 b c) (j + 1)) -
          (∑ r ∈ Finset.range (j + 1),
            tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1)) := by
      rw [tsDPlus_eq_wkb_add_rem hb hc hm3 j, tsBLRem_def]
      have hJ_m : AnalyticAt ℂ
          (fun z ↦ -(15 / (16 * (m : ℂ))) * tsJtilde b c z *
            (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) 0 :=
        (analyticAt_const.mul hJt_an).mul hpm1_an
      have hK_m : AnalyticAt ℂ (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) 0 :=
        hK2_an.mul hpm2_an
      have hJK_m : AnalyticAt ℂ
          (fun z ↦ -(15 / (16 * (m : ℂ))) * tsJtilde b c z *
              (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) +
            tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) 0 := hJ_m.add hK_m
      have hJp_an : AnalyticAt ℂ
          (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) 0 :=
        hJt_an.mul hpm1_an
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [hχ', tsTaylorCoeff_const_mul _ hJK_m (j + 1),
        tsTaylorCoeff_add hJ_m hK_m (j + 1)]
      have hj_assoc : (fun z ↦ -(15 / (16 * (m : ℂ))) * tsJtilde b c z *
          (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) =
          fun z ↦ -(15 / (16 * (m : ℂ))) *
            (tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) := by ext z; ring
      rw [hj_assoc, tsTaylorCoeff_const_mul _ hJp_an (j + 1)]
      ring
    rw [hdiff_eq]
    have hfac_m3 : ((m - 3).factorial : ℝ) / ((m - 1).factorial : ℝ) ≤ 3 / (m : ℝ) ^ 2 := by
      have hfm1 : ((m - 1).factorial : ℝ) =
          ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * ((m - 3).factorial : ℝ) := by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, Nat.factorial_succ,
          show m - 2 = (m - 3) + 1 by omega, Nat.factorial_succ]
        rw [show (m - 3) + 1 = m - 2 by omega, show (m - 2) + 1 = m - 1 by omega]
        push_cast; ring
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hfm1, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm1_r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hm2_r : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
      rw [hm1_r, hm2_r]
      have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hcmp : (m : ℝ) ^ 2 ≤ 3 * (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg ((m - 3).factorial))]
    -- Bound WKB 1: `tsJtilde * (χ₀ - z)^{-(m - 1)}`
    have hw1 : ‖(tsAmp (m - 1) : ℂ) * (-(15 / (16 * (m : ℂ)))) *
          tsTaylorCoeff (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1)‖ ≤
        ((3 * C_amp * C_J * ‖χ₀‖) / (m : ℝ) ^ 2) * tsW1 b c m j := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, norm_div, norm_ofNat,
        norm_mul, norm_ofNat, Complex.norm_natCast]
      have h15 : 15 / (16 * (m : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (4 : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hm]
      rw [tsTaylorCoeff_mul hJt_an hpm1_an (j + 1)]
      have hconv : ‖∑ r ∈ Finset.range (j + 2),
            tsTaylorCoeff (tsJtilde b c) r *
              tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1 - r)‖ ≤
          (C_J * ‖χ₀‖) * (((m + j).factorial : ℝ) /
            (((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) := by
        refine (norm_sum_le _ _).trans ?_
        have ht_r : ∀ r ∈ Finset.range (j + 2),
            ‖tsTaylorCoeff (tsJtilde b c) r *
              tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1 - r)‖ ≤
            ((C_J * ‖χ₀‖) / (Real.Gamma ((m - 1 : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) *
              (Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j + 1 - r : ℕ) : ℝ)) /
                (((j + 1 - r).factorial : ℕ) : ℝ)) := by
          intro r hr
          have hr_le : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hgm_p : 0 < Real.Gamma ((m - 1 : ℕ) : ℝ) :=
            Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))
          have hgmr_p : 0 < Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j + 1 - r : ℕ) : ℝ)) :=
            Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1 - r),
              (Nat.cast_pos.mpr (by omega : 0 < m - 1) : (0 : ℝ) < ((m - 1 : ℕ) : ℝ))])
          rw [norm_mul, tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ m - 1) (j + 1 - r),
            norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_pow]
          refine (mul_le_mul_of_nonneg_right (hCJ r) (by positivity)).trans_eq ?_
          have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (m - 1 + (j + 1 - r)) * ‖χ₀‖ = ‖χ₀‖ ^ (m + j + 1) := by
            rw [← pow_add, ← pow_succ, show r + (m - 1 + (j + 1 - r)) + 1 = m + j + 1 by omega]
          have hkf : (((j + 1 - r).factorial : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hR₀.ne', hgm_p.ne', hkf]; rw [← hp]
        have hrefl := Finset.sum_range_reflect
          (fun s ↦ Real.Gamma (((m - 1 : ℕ) : ℝ) + (s : ℝ)) / (s.factorial : ℝ)) (j + 2)
        have hB : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hhs := sum_gamma_div_factorial_eq hB (j + 1)
        calc
          ∑ r ∈ Finset.range (j + 2),
              ‖tsTaylorCoeff (tsJtilde b c) r *
                tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1 - r)‖
            ≤ ((C_J * ‖χ₀‖) / (Real.Gamma ((m - 1 : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) *
                ∑ s ∈ Finset.range (j + 2),
                  Real.Gamma (((m - 1 : ℕ) : ℝ) + (s : ℝ)) / (s.factorial : ℝ) := by
              refine (Finset.sum_le_sum ht_r).trans_eq ?_
              rw [← Finset.mul_sum]; congr 1
          _ = (C_J * ‖χ₀‖) * (((m + j).factorial : ℝ) /
                (((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ) *
                  ‖χ₀‖ ^ (m + j + 1))) := by
              rw [hhs]
              have hgtop : Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 1) =
                  ((m + j).factorial : ℝ) := by
                have hrw : ((m - 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 =
                    ((m + j : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show (m - 1) + (j + 1) + 1 = (m + j) + 1 by omega)
                rw [hrw, Real.Gamma_nat_eq_factorial]
              have hgbot : Real.Gamma ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) =
                  ((m - 1).factorial : ℝ) := by
                rw [mul_comm, ← Real.Gamma_add_one hB.ne', Real.Gamma_nat_eq_factorial]
              rw [hgtop]
              have hgm_ne : Real.Gamma ((m - 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hB).ne'
              have hjf_ne : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hm1f_ne : (((m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              field_simp [hR₀.ne', hgm_ne, hjf_ne, hB.ne', hm1f_ne]
              rw [← hgbot]
      have hamp_le : |tsAmp (m - 1)| * (15 / (16 * (m : ℝ))) ≤
          C_amp * ((m - 3).factorial : ℝ) := by
        have h1 := hCamp (m - 1) (by omega)
        rw [show m - 1 - 2 = m - 3 by omega] at h1
        exact (mul_le_mul h1 h15 (by positivity) (by positivity)).trans_eq (mul_one _)
      calc
        |tsAmp (m - 1)| * (15 / (16 * (m : ℝ))) *
            ‖∑ r ∈ Finset.range (j + 2),
              tsTaylorCoeff (tsJtilde b c) r *
                tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1 - r)‖
          ≤ (C_amp * ((m - 3).factorial : ℝ)) *
              ((C_J * ‖χ₀‖) * (((m + j).factorial : ℝ) /
                (((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ) *
                  ‖χ₀‖ ^ (m + j + 1)))) :=
            mul_le_mul hamp_le hconv (norm_nonneg _) (by positivity)
        _ = (C_amp * C_J * ‖χ₀‖) * (((m - 3).factorial : ℝ) / ((m - 1).factorial : ℝ)) *
              tsW1 b c m j := by
            have hχ' : tsSingulant₀ b c = χ₀ := rfl
            rw [tsW1_def, hχ']
            have hm1f : (((m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hm1f, hj1f, hR₀.ne']
        _ ≤ (C_amp * C_J * ‖χ₀‖) * (3 / (m : ℝ) ^ 2) * tsW1 b c m j :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac_m3 (by positivity))
              (tsW1_pos hb.ne' hc m j).le
        _ = ((3 * C_amp * C_J * ‖χ₀‖) / (m : ℝ) ^ 2) * tsW1 b c m j := by ring
    -- Bound WKB 2: `tsK2 * (χ₀ - z)^{-(m - 2)}` via `sum_mul_gamma_div_factorial_eq`
    have hw2 : ‖(tsAmp (m - 1) : ℂ) *
          tsTaylorCoeff (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1)‖ ≤
        ((3 * C_amp * C_K2 * ‖χ₀‖ ^ 2) / (m : ℝ) ^ 2) * tsW1 b c m j := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        tsTaylorCoeff_mul hK2_an hpm2_an (j + 1)]
      have hconv2 : ‖∑ r ∈ Finset.range (j + 2),
            tsTaylorCoeff (tsK2 b c) r *
              tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1 - r)‖ ≤
          (C_K2 * ‖χ₀‖ ^ 2) * (((m + j).factorial : ℝ) /
            (((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) := by
        refine (norm_sum_le _ _).trans ?_
        have ht_r : ∀ r ∈ Finset.range (j + 2),
            ‖tsTaylorCoeff (tsK2 b c) r *
              tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1 - r)‖ ≤
            ((C_K2 * ‖χ₀‖ ^ 2) / (Real.Gamma ((m - 2 : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) *
              ((((j + 2 - (j + 1 - r) : ℕ) : ℝ) *
                (Real.Gamma (((m - 2 : ℕ) : ℝ) + ((j + 1 - r : ℕ) : ℝ)) /
                  (((j + 1 - r).factorial : ℕ) : ℝ)))) := by
          intro r hr
          have hr_le : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hgm_p : 0 < Real.Gamma ((m - 2 : ℕ) : ℝ) :=
            Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))
          have hgmr_p : 0 < Real.Gamma (((m - 2 : ℕ) : ℝ) + ((j + 1 - r : ℕ) : ℝ)) :=
            Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1 - r),
              (Nat.cast_pos.mpr (by omega : 0 < m - 2) : (0 : ℝ) < ((m - 2 : ℕ) : ℝ))])
          rw [norm_mul, tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ m - 2) (j + 1 - r),
            norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_pow]
          refine (mul_le_mul_of_nonneg_right (hCK2 r) (by positivity)).trans_eq ?_
          have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (m - 2 + (j + 1 - r)) * ‖χ₀‖ ^ 2 = ‖χ₀‖ ^ (m + j + 1) := by
            rw [← pow_add, ← pow_add, show r + (m - 2 + (j + 1 - r)) + 2 = m + j + 1 by omega]
          have hr1 : ((j + 2 - (j + 1 - r) : ℕ) : ℝ) = (r : ℝ) + 1 := by
            exact_mod_cast (show j + 2 - (j + 1 - r) = r + 1 by omega)
          rw [hr1]
          have hkf : (((j + 1 - r).factorial : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hR₀.ne', hgm_p.ne', hkf]; rw [← hp]
        have hrefl := Finset.sum_range_reflect
          (fun s ↦ (((j + 2 - s : ℕ) : ℝ) *
            (Real.Gamma (((m - 2 : ℕ) : ℝ) + (s : ℝ)) / (s.factorial : ℝ)))) (j + 2)
        have hB : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdhs := sum_mul_gamma_div_factorial_eq hB (j + 1)
        calc
          ∑ r ∈ Finset.range (j + 2),
              ‖tsTaylorCoeff (tsK2 b c) r *
                tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1 - r)‖
            ≤ ((C_K2 * ‖χ₀‖ ^ 2) / (Real.Gamma ((m - 2 : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) *
                ∑ s ∈ Finset.range (j + 2),
                  (((j + 2 - s : ℕ) : ℝ) *
                    (Real.Gamma (((m - 2 : ℕ) : ℝ) + (s : ℝ)) / (s.factorial : ℝ))) := by
              refine (Finset.sum_le_sum ht_r).trans_eq ?_
              rw [← Finset.mul_sum]; congr 1
          _ = (C_K2 * ‖χ₀‖ ^ 2) * (((m + j).factorial : ℝ) /
                (((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ) *
                  ‖χ₀‖ ^ (m + j + 1))) := by
              rw [hdhs]
              have hgtop : Real.Gamma (((m - 2 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 2) =
                  ((m + j).factorial : ℝ) := by
                have hrw : ((m - 2 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 2 =
                    ((m + j : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show (m - 2) + (j + 1) + 2 = (m + j) + 1 by omega)
                rw [hrw, Real.Gamma_nat_eq_factorial]
              have hgbot : Real.Gamma ((m - 2 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) *
                  (((m - 2 : ℕ) : ℝ) + 1) = ((m - 1).factorial : ℝ) := by
                have hB1 : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) + 1 := by positivity
                have h1 := Real.Gamma_add_one hB.ne'
                have h2 := Real.Gamma_add_one hB1.ne'
                have hrw : (((m - 2 : ℕ) : ℝ) + 1) + 1 = ((m - 1 : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show (m - 2) + 1 + 1 = (m - 1) + 1 by omega)
                rw [hrw, Real.Gamma_nat_eq_factorial, h1] at h2
                linear_combination -h2
              rw [hgtop]
              have hgm_ne : Real.Gamma ((m - 2 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hB).ne'
              have hjf_ne : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hm1f_ne : (((m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hB1_ne : ((m - 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hR₀.ne', hgm_ne, hjf_ne, hB.ne', hB1_ne, hm1f_ne]
              rw [← hgbot]
      have hamp_m1 := hCamp (m - 1) (by omega)
      rw [show m - 1 - 2 = m - 3 by omega] at hamp_m1
      calc
        |tsAmp (m - 1)| * ‖∑ r ∈ Finset.range (j + 2),
            tsTaylorCoeff (tsK2 b c) r *
              tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1 - r)‖
          ≤ (C_amp * ((m - 3).factorial : ℝ)) *
              ((C_K2 * ‖χ₀‖ ^ 2) * (((m + j).factorial : ℝ) /
                (((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ) *
                  ‖χ₀‖ ^ (m + j + 1)))) :=
            mul_le_mul hamp_m1 hconv2 (norm_nonneg _) (by positivity)
        _ = (C_amp * C_K2 * ‖χ₀‖ ^ 2) * (((m - 3).factorial : ℝ) / ((m - 1).factorial : ℝ)) *
              tsW1 b c m j := by
            have hχ' : tsSingulant₀ b c = χ₀ := rfl
            rw [tsW1_def, hχ']
            have hm1f : (((m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hm1f, hj1f, hR₀.ne']
        _ ≤ (C_amp * C_K2 * ‖χ₀‖ ^ 2) * (3 / (m : ℝ) ^ 2) * tsW1 b c m j :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac_m3 (by positivity))
              (tsW1_pos hb.ne' hc m j).le
        _ = ((3 * C_amp * C_K2 * ‖χ₀‖ ^ 2) / (m : ℝ) ^ 2) * tsW1 b c m j := by ring
    -- Subleading BL 3: `c_{m - 1} * (deriv tsP2 + tsA1Tilde * tsP2)`
    have hbl3 : ‖((tsAmp (m - 1) : ℂ) * tsAlpha2 b c * ((m - 2 : ℕ) : ℂ) / χ₀ ^ (m - 1)) *
          (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
            tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1))‖ ≤
        ((2 * C_amp * ‖tsAlpha2 b c‖ * (4 + 6 * C_A1 * ‖χ₀‖)) / (m : ℝ) ^ 2) *
          tsW1 b c m j := by
      have hdP2 : ‖tsTaylorCoeff (deriv (tsP2 b c)) (j + 1)‖ ≤ 4 / ‖χ₀‖ ^ (j + 2) := by
        rw [tsTaylorCoeff_deriv, norm_mul, Complex.norm_natCast]
        rcases j with _ | j
        · simp only [zero_add]; push_cast
          exact (mul_le_mul_of_nonneg_left (hP2_coeff 2) zero_le_two).trans_eq (by ring)
        · rw [hP2_vanish (j + 1 + 1 + 1) (by omega), norm_zero, mul_zero]; positivity
      have hA1P2 : ‖tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)‖ ≤
          (6 * C_A1 * ‖χ₀‖) / ‖χ₀‖ ^ (j + 2) := by
        have hχ' : tsSingulant₀ b c = χ₀ := rfl
        have hcomm : (fun z ↦ tsA1Tilde b c z * tsP2 b c z) =
            fun z ↦ tsP2 b c z * tsA1Tilde b c z := by ext z; ring
        rw [hcomm]
        exact (taylorCoeff_tsP2_mul_bound hb.ne' hc hCA1_pos.le hA1T_an hA1_plain
          (j + 1)).trans_eq (by rw [hχ', pow_succ _ (j + 1)]; field_simp [hR₀.ne'])
      have hamp_m2 : |tsAmp (m - 1)| * ((m - 2 : ℕ) : ℝ) ≤ C_amp * ((m - 2).factorial : ℝ) := by
        have h1 := hCamp (m - 1) (by omega)
        rw [show m - 1 - 2 = m - 3 by omega] at h1
        have hf : ((m - 2).factorial : ℝ) = ((m - 2 : ℕ) : ℝ) * ((m - 3).factorial : ℝ) := by
          conv_lhs => rw [show m - 2 = (m - 3) + 1 by omega, Nat.factorial_succ]
          rw [show (m - 3) + 1 = m - 2 by omega, Nat.cast_mul]
        rw [hf]; exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans_eq (by ring)
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, Complex.norm_pow]
      have hsum_j := ((norm_add_le _ _).trans (add_le_add hdP2 hA1P2)).trans_eq
        (show 4 / ‖χ₀‖ ^ (j + 2) + (6 * C_A1 * ‖χ₀‖) / ‖χ₀‖ ^ (j + 2) =
          (4 + 6 * C_A1 * ‖χ₀‖) / ‖χ₀‖ ^ (j + 2) by ring)
      have hc_le : |tsAmp (m - 1)| * ‖tsAlpha2 b c‖ * ((m - 2 : ℕ) : ℝ) / ‖χ₀‖ ^ (m - 1) ≤
          (C_amp * ‖tsAlpha2 b c‖) * ((m - 2).factorial : ℝ) / ‖χ₀‖ ^ (m - 1) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hamp_m2 (norm_nonneg (tsAlpha2 b c))
        linarith
      calc
        (|tsAmp (m - 1)| * ‖tsAlpha2 b c‖ * ((m - 2 : ℕ) : ℝ) / ‖χ₀‖ ^ (m - 1)) *
            ‖tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
              tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)‖
          ≤ ((C_amp * ‖tsAlpha2 b c‖) * ((m - 2).factorial : ℝ) / ‖χ₀‖ ^ (m - 1)) *
              ((4 + 6 * C_A1 * ‖χ₀‖) / ‖χ₀‖ ^ (j + 2)) :=
            mul_le_mul hc_le hsum_j (norm_nonneg _) (by positivity)
        _ = (C_amp * ‖tsAlpha2 b c‖ * (4 + 6 * C_A1 * ‖χ₀‖)) *
              (((m - 2).factorial : ℝ) / ‖χ₀‖ ^ (m + j + 1)) := by
            have hp : ‖χ₀‖ ^ (m - 1) * ‖χ₀‖ ^ (j + 2) = ‖χ₀‖ ^ (m + j + 1) := by
              rw [← pow_add, show m - 1 + (j + 2) = m + j + 1 by omega]
            field_simp [hR₀.ne']; rw [← hp]; ring
        _ ≤ ((2 * C_amp * ‖tsAlpha2 b c‖ * (4 + 6 * C_A1 * ‖χ₀‖)) / (m : ℝ) ^ 2) *
              tsW1 b c m j := by
            have hχ' : tsSingulant₀ b c = χ₀ := rfl
            rw [tsW1_def, hχ']
            have hf2 := div_le_div_of_nonneg_right (factorial_sub_two_le_div_sq hm3 j)
              (pow_nonneg hR₀.le (m + j + 1))
            refine (mul_le_mul_of_nonneg_left hf2 (by positivity)).trans_eq ?_
            have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hj1f, hR₀.ne', hm_pos.ne']
    -- Subleading BL 4: `tsAmp (m - 1) * (tsKW 0 / χ₀^{m - 2}) * [z^{j+1}] tsQ0`
    have hbl4 : ‖(tsAmp (m - 1) : ℂ) * (tsKW b c 0 / χ₀ ^ (m - 2)) *
          tsTaylorCoeff (tsQ0 b c) (j + 1)‖ ≤
        ((2 * C_amp * ‖tsKW b c 0‖ * C_Q0 * ‖χ₀‖ ^ 2) / (m : ℝ) ^ 2) * tsW1 b c m j := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_pow]
      have hamp_le : |tsAmp (m - 1)| ≤ C_amp * ((m - 2).factorial : ℝ) := by
        have h1 := hCamp (m - 1) (by omega)
        rw [show m - 1 - 2 = m - 3 by omega] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Nat.factorial_le (by omega))) hCamp_pos.le)
      calc
        |tsAmp (m - 1)| * (‖tsKW b c 0‖ / ‖χ₀‖ ^ (m - 2)) * ‖tsTaylorCoeff (tsQ0 b c) (j + 1)‖
          ≤ (C_amp * ((m - 2).factorial : ℝ)) * (‖tsKW b c 0‖ / ‖χ₀‖ ^ (m - 2)) *
              (C_Q0 / ‖χ₀‖ ^ (j + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hamp_le (by positivity))
              (hCQ0 (j + 1)) (norm_nonneg _) (by positivity)
        _ = (C_amp * ‖tsKW b c 0‖ * C_Q0 * ‖χ₀‖ ^ 2) *
              (((m - 2).factorial : ℝ) / ‖χ₀‖ ^ (m + j + 1)) := by
            have hp : ‖χ₀‖ ^ (m - 2) * ‖χ₀‖ ^ (j + 1) * ‖χ₀‖ ^ 2 = ‖χ₀‖ ^ (m + j + 1) := by
              rw [← pow_add, ← pow_add, show m - 2 + (j + 1) + 2 = m + j + 1 by omega]
            field_simp [hR₀.ne']; rw [← hp]; ring
        _ ≤ ((2 * C_amp * ‖tsKW b c 0‖ * C_Q0 * ‖χ₀‖ ^ 2) / (m : ℝ) ^ 2) * tsW1 b c m j := by
            have hχ' : tsSingulant₀ b c = χ₀ := rfl
            rw [tsW1_def, hχ']
            have hf2 := div_le_div_of_nonneg_right (factorial_sub_two_le_div_sq hm3 j)
              (pow_nonneg hR₀.le (m + j + 1))
            refine (mul_le_mul_of_nonneg_left hf2 (by positivity)).trans_eq ?_
            have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hj1f, hR₀.ne', hm_pos.ne']
    -- Subleading BL 5: `∑_{r=0}^j [z^r] tsQ0 * tsUPlusBL (m - 1) (j - r + 1)`
    have hbl5 : ‖∑ r ∈ Finset.range (j + 1),
          tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1)‖ ≤
        ((4 * C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖χ₀‖) / (m : ℝ) ^ 2) * tsW1 b c m j := by
      have hconv := tsQ0_conv_tsUPlusBL_bound hb hc hCQ0_pos hCamp_pos hCQ0 hCamp hm3 j
      simp only [hm, ↓reduceIte] at hconv
      have hrat : (2 / ((m - 2 : ℕ) : ℝ)) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) ≤
          (4 / (m : ℝ) ^ 2) * tsW1 b c m j := by
        have hχ' : tsSingulant₀ b c = χ₀ := rfl
        rw [tsW1_def, hχ']
        have hfmj : ((m + j).factorial : ℝ) = ((m + j : ℕ) : ℝ) * ((m + j - 1).factorial : ℝ) := by
          conv_lhs => rw [show m + j = (m + j - 1) + 1 by omega, Nat.factorial_succ]
          rw [show (m + j - 1) + 1 = m + j by omega, Nat.cast_mul]
        rw [hfmj]
        have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hden_pos : 0 < (((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1) := by positivity
        rw [div_mul_div_comm, div_mul_div_comm,
          div_le_div_iff₀ (mul_pos hm2_pos hden_pos) (mul_pos (pow_pos hm_pos 2) hden_pos)]
        have hm2_r : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
        have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have hmj_ge : (m : ℝ) ≤ ((m + j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have hcmp : 2 * (m : ℝ) ^ 2 ≤ 4 * (((m - 2 : ℕ) : ℝ) * ((m + j : ℕ) : ℝ)) := by
          rw [hm2_r]; nlinarith
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcmp (Nat.cast_nonneg ((m + j - 1).factorial))) hden_pos.le
        linarith
      exact (hconv.trans (mul_le_mul_of_nonneg_left hrat (by positivity))).trans_eq (by ring)
    have ht1 := norm_sub_le
      (((tsAmp (m - 1) : ℂ) * (-(15 / (16 * (m : ℂ)))) *
          tsTaylorCoeff (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1)) +
        ((tsAmp (m - 1) : ℂ) *
          tsTaylorCoeff (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1)) +
        (((tsAmp (m - 1) : ℂ) * tsAlpha2 b c * ((m - 2 : ℕ) : ℂ) / χ₀ ^ (m - 1)) *
          (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
            tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1))) +
        ((tsAmp (m - 1) : ℂ) * (tsKW b c 0 / χ₀ ^ (m - 2)) * tsTaylorCoeff (tsQ0 b c) (j + 1)))
      (∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1))
    have ht2 := norm_add_le
      (((tsAmp (m - 1) : ℂ) * (-(15 / (16 * (m : ℂ)))) *
          tsTaylorCoeff (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1)) +
        ((tsAmp (m - 1) : ℂ) *
          tsTaylorCoeff (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1)) +
        (((tsAmp (m - 1) : ℂ) * tsAlpha2 b c * ((m - 2 : ℕ) : ℂ) / χ₀ ^ (m - 1)) *
          (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
            tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1))))
      ((tsAmp (m - 1) : ℂ) * (tsKW b c 0 / χ₀ ^ (m - 2)) * tsTaylorCoeff (tsQ0 b c) (j + 1))
    have ht3 := norm_add_le
      (((tsAmp (m - 1) : ℂ) * (-(15 / (16 * (m : ℂ)))) *
          tsTaylorCoeff (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1)) +
        ((tsAmp (m - 1) : ℂ) *
          tsTaylorCoeff (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1)))
      (((tsAmp (m - 1) : ℂ) * tsAlpha2 b c * ((m - 2 : ℕ) : ℂ) / χ₀ ^ (m - 1)) *
        (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
          tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)))
    have ht4 := norm_add_le
      ((tsAmp (m - 1) : ℂ) * (-(15 / (16 * (m : ℂ)))) *
        tsTaylorCoeff (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1))
      ((tsAmp (m - 1) : ℂ) *
        tsTaylorCoeff (fun z ↦ tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) (j + 1))
    have htot : ((3 * C_amp * C_J * ‖χ₀‖) / (m : ℝ) ^ 2 +
        (3 * C_amp * C_K2 * ‖χ₀‖ ^ 2) / (m : ℝ) ^ 2 +
        (2 * C_amp * ‖tsAlpha2 b c‖ * (4 + 6 * C_A1 * ‖χ₀‖)) / (m : ℝ) ^ 2 +
        (2 * C_amp * ‖tsKW b c 0‖ * C_Q0 * ‖χ₀‖ ^ 2) / (m : ℝ) ^ 2 +
        (4 * C_Q0 * ‖tsAlpha2 b c‖ * C_amp * ‖χ₀‖) / (m : ℝ) ^ 2) * tsW1 b c m j =
        (C_sq_core / (m : ℝ) ^ 2) * tsW1 b c m j := by dsimp only [C_sq_core]; ring
    nlinarith
  -- Bound the top-two `(m - 1)!` term: `C_top * ((m - 1)! / ‖χ₀‖^{m + j + 1})`
  have htop_bound : ∀ m : ℕ, 4 ≤ m → ∀ j : ℕ,
      ‖-((tsAmp m : ℂ) * tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / χ₀ ^ m) *
          tsTaylorCoeff (tsP2 b c) (j + 1) +
        tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1)‖ ≤
        C_top * (((m - 1).factorial : ℝ) / ‖χ₀‖ ^ (m + j + 1)) := by
    intro m hm j
    have hamp_m1 : |tsAmp m| * ((m - 1 : ℕ) : ℝ) ≤ C_amp * ((m - 1).factorial : ℝ) := by
      have hf : ((m - 1).factorial : ℝ) = ((m - 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ) := by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, Nat.factorial_succ]
        rw [show (m - 2) + 1 = m - 1 by omega, Nat.cast_mul]
      rw [hf]
      exact (mul_le_mul_of_nonneg_right (hCamp m (by omega)) (Nat.cast_nonneg _)).trans_eq (by ring)
    have ht1 : ‖-((tsAmp m : ℂ) * tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / χ₀ ^ m) *
          tsTaylorCoeff (tsP2 b c) (j + 1)‖ ≤
        (2 * C_amp * ‖tsAlpha2 b c‖) * (((m - 1).factorial : ℝ) / ‖χ₀‖ ^ (m + j + 1)) := by
      rw [norm_mul, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, Complex.norm_pow]
      have h1 : |tsAmp m| * ‖tsAlpha2 b c‖ * ((m - 1 : ℕ) : ℝ) ≤
          (C_amp * ‖tsAlpha2 b c‖) * ((m - 1).factorial : ℝ) := by
        have := mul_le_mul_of_nonneg_left hamp_m1 (norm_nonneg (tsAlpha2 b c)); linarith
      calc
        (|tsAmp m| * ‖tsAlpha2 b c‖ * ((m - 1 : ℕ) : ℝ) / ‖χ₀‖ ^ m) *
            ‖tsTaylorCoeff (tsP2 b c) (j + 1)‖
          ≤ ((C_amp * ‖tsAlpha2 b c‖) * ((m - 1).factorial : ℝ) / ‖χ₀‖ ^ m) *
              (2 / ‖χ₀‖ ^ (j + 1)) :=
            mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity))
              (hP2_coeff (j + 1)) (norm_nonneg _) (by positivity)
        _ = (2 * C_amp * ‖tsAlpha2 b c‖) * (((m - 1).factorial : ℝ) / ‖χ₀‖ ^ (m + j + 1)) := by
            have hp : ‖χ₀‖ ^ m * ‖χ₀‖ ^ (j + 1) = ‖χ₀‖ ^ (m + j + 1) := by
              rw [← pow_add, show m + (j + 1) = m + j + 1 by omega]
            field_simp [hR₀.ne']; rw [← hp]; ring
    have ht2 : ‖tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1)‖ ≤
        (C_Y0 * C_P) * (((m - 1).factorial : ℝ) / ‖χ₀‖ ^ (m + j + 1)) := by
      rw [norm_mul]
      have hy0 := hCY0 (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at hy0
      have hsq : 1 ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)])
      have hpj := (hCP (j + 1)).trans (div_le_div_of_nonneg_left hCP_pos.le (pow_pos hR₀ (j + 1))
        (le_mul_of_one_le_left (pow_nonneg hR₀.le _) hsq))
      calc
        ‖tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0‖ * ‖tsPCoeff b c (j + 1)‖
          ≤ (C_Y0 * (((m - 1).factorial : ℝ) / ‖χ₀‖ ^ m)) * (C_P / ‖χ₀‖ ^ (j + 1)) :=
            mul_le_mul hy0 hpj (norm_nonneg _) (by positivity)
        _ = (C_Y0 * C_P) * (((m - 1).factorial : ℝ) / ‖χ₀‖ ^ (m + j + 1)) := by
            have hp : ‖χ₀‖ ^ m * ‖χ₀‖ ^ (j + 1) = ‖χ₀‖ ^ (m + j + 1) := by
              rw [← pow_add, show m + (j + 1) = m + j + 1 by omega]
            field_simp [hR₀.ne']; rw [← hp]
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [C_top]; ring))
  refine ⟨C_def, by dsimp only [C_def, C_sq_core, C_top]; positivity, fun m hm ↦ ?_,
    fun m hm j hj ↦ ?_⟩
  · -- Case `j = 0`: `1 / m^2 ≤ 1 / m` and `(m - 1)! = (1 / m) * m!`
    rw [tsCompDefect_eq_add_conj_tsDPlus hb hc (by omega) 0]
    have h2d : ‖tsDPlus b c m 0 + starRingEnd ℂ (tsDPlus b c m 0)‖ ≤ 2 * ‖tsDPlus b c m 0‖ := by
      have ht := norm_add_le (tsDPlus b c m 0) (starRingEnd ℂ (tsDPlus b c m 0))
      rwa [Complex.norm_conj, ← two_mul] at ht
    set top0 := -((tsAmp m : ℂ) * tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / χ₀ ^ m) *
        tsTaylorCoeff (tsP2 b c) 1 +
      tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c 1
    have htri : ‖tsDPlus b c m 0‖ ≤ ‖tsDPlus b c m 0 - top0‖ + ‖top0‖ := by
      simpa using norm_add_le (tsDPlus b c m 0 - top0) top0
    have hsq0 := hsq_bound m hm 0
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_to_m : C_sq_core / (m : ℝ) ^ 2 ≤ C_sq_core / (m : ℝ) := by
      have hm1 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        nlinarith [show (1 : ℝ) ≤ (m : ℝ) from Nat.one_le_cast.mpr (by omega)]
      exact div_le_div_of_nonneg_left (by dsimp only [C_sq_core]; positivity) hm_pos hm1
    have htop0 : ‖top0‖ ≤ (C_top / (m : ℝ)) * tsW1 b c m 0 := by
      refine (htop_bound m hm 0).trans_eq ?_
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      simp only [tsW1_def, hχ', Nat.add_zero, Nat.zero_add, Nat.factorial_one,
        Nat.cast_one, one_mul]
      have hfm : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
        rw [show (m - 1) + 1 = m by omega, Nat.cast_mul]
      rw [hfm]; field_simp [hm_pos.ne', hR₀.ne']
    have hw_nn := (tsW1_pos hb.ne' hc m 0).le
    have h1 := hsq0.trans (mul_le_mul_of_nonneg_right hsq_to_m hw_nn)
    have htot : 2 * ((C_sq_core / (m : ℝ)) * tsW1 b c m 0 + (C_top / (m : ℝ)) * tsW1 b c m 0) ≤
        (C_def / (m : ℝ)) * tsW1 b c m 0 := by
      have heq : 2 * ((C_sq_core / (m : ℝ)) * tsW1 b c m 0 + (C_top / (m : ℝ)) * tsW1 b c m 0) =
          ((2 * (C_sq_core + C_top)) / (m : ℝ)) * tsW1 b c m 0 := by ring
      rw [heq]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hm_pos.le) hw_nn
      dsimp only [C_def]; linarith [show 0 ≤ C_top by dsimp only [C_top]; positivity]
    linarith
  · -- Case `j ≥ 1`: `(m - 1)! ≤ (2 / m^2) * ((m + j)! / (j + 1)!)`
    rw [tsCompDefect_eq_add_conj_tsDPlus hb hc (by omega) j]
    have h2d : ‖tsDPlus b c m j + starRingEnd ℂ (tsDPlus b c m j)‖ ≤ 2 * ‖tsDPlus b c m j‖ := by
      have ht := norm_add_le (tsDPlus b c m j) (starRingEnd ℂ (tsDPlus b c m j))
      rwa [Complex.norm_conj, ← two_mul] at ht
    set topj := -((tsAmp m : ℂ) * tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / χ₀ ^ m) *
        tsTaylorCoeff (tsP2 b c) (j + 1) +
      tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1)
    have htri : ‖tsDPlus b c m j‖ ≤ ‖tsDPlus b c m j - topj‖ + ‖topj‖ := by
      simpa using norm_add_le (tsDPlus b c m j - topj) topj
    have hsqj := hsq_bound m hm j
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have htopj : ‖topj‖ ≤ ((2 * C_top) / (m : ℝ) ^ 2) * tsW1 b c m j := by
      refine (htop_bound m hm j).trans ?_
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [tsW1_def, hχ']
      have hf1 := div_le_div_of_nonneg_right (factorial_sub_one_le_div_sq (by omega : 2 ≤ m) hj)
        (pow_nonneg hR₀.le (m + j + 1))
      refine (mul_le_mul_of_nonneg_left hf1
        (by dsimp only [C_top]; positivity)).trans_eq ?_
      have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hj1f, hR₀.ne', hm_pos.ne']
    have hw_nn := (tsW1_pos hb.ne' hc m j).le
    have htot : 2 * ((C_sq_core / (m : ℝ) ^ 2) * tsW1 b c m j +
        ((2 * C_top) / (m : ℝ) ^ 2) * tsW1 b c m j) ≤
        (C_def / (m : ℝ) ^ 2) * tsW1 b c m j := by
      have heq : 2 * ((C_sq_core / (m : ℝ) ^ 2) * tsW1 b c m j +
          ((2 * C_top) / (m : ℝ) ^ 2) * tsW1 b c m j) =
          ((2 * (C_sq_core + 2 * C_top)) / (m : ℝ) ^ 2) * tsW1 b c m j := by ring
      rw [heq]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hm_pos.le) hw_nn
      dsimp only [C_def]; linarith
    linarith

end Papers.arxiv_2509_14763
