module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16613.Defs
public import Papers.arxiv_2510_16613.Characteristics
public import Papers.arxiv_2510_16613.RadonGluing
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Large Negative `e₀` Estimates and Characteristic Approximations (`arXiv:2510.16613`)

Algebraic bounds, characteristic energy and linearization estimates, `1 - K(P) ≈ (3/2) P²`
expansion, Prüfer initial phase localization, and trigonometric averaging identities supporting the
large negative `e₀` branch of the global uniform time bound in `UniformTimeBound`.
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology intervalIntegral

/-! ### Section 1: Algebraic Bounds in the Large Negative `e₀` Regime -/

/-- Algebraic and energy-gap bounds in the large negative `e₀ = -M` (`M > 10^6`) regime under
the sufficient condition `m ≤ K_-^{n-1} (1 + M)² - M² / K_- - p₀²`. -/
theorem large_neg_algebraic_bounds {n : ℕ} (hn : 1 ≤ n)
    {P₀ E₀ p₀ M m : ℝ} (hM : 10 ^ 6 < M) (hm : 0 < m)
    (hcond : let C := 2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2
      let KMin := 8 / C ^ 3
      m ≤ KMin ^ (n - 1) * (1 + M) ^ 2 - M ^ 2 / KMin - p₀ ^ 2) :
    let C := 2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2
    let KMin := 8 / C ^ 3
    let ε := C / 2 - 1
    (0 < KMin ∧ KMin ≤ 1) ∧
    (1 - KMin < 2 / M ∧ 49 / 50 < KMin) ∧
    (0 ≤ ε ∧ ε < 1 / M) ∧
    (3 * ε ≤ (1 + 4 / M) * (1 - KMin) ∧ ε ≤ (1 / 2) * (1 - KMin)) ∧
    ((n : ℝ) * (1 - KMin) ≤ 3 / M) ∧
    (p₀ ^ 2 ≤ 2 * M + 1) ∧
    (P₀ ^ 2 + E₀ ^ 2 ≤ 2 * ε + ε ^ 2) ∧
    (M ^ 2 + p₀ ^ 2 + m ≤ (1 + M) ^ 2 - (n : ℝ) * (1 - KMin) * M ^ 2) ∧
    (0 < M ^ 2 + p₀ ^ 2 ∧ M ^ 2 + p₀ ^ 2 < (1 + M) ^ 2) := by
  dsimp only at hcond ⊢
  set C := 2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2
  set KMin := 8 / C ^ 3
  set ε := C / 2 - 1
  have hM_pos : 0 < M := by linarith
  have h1M_pos : 0 < 1 + M := by linarith
  have hrt_ge : 1 ≤ Real.sqrt (1 + P₀ ^ 2) := by
    simpa [relGamma_apply] using one_le_relGamma P₀
  have hC_ge : 2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg E₀]
  have hC_pos : 0 < C := by linarith
  have hK_pos : 0 < KMin := by dsimp [KMin]; positivity
  have hK_le : KMin ≤ 1 := by
    dsimp [KMin]
    rw [div_le_one (pow_pos hC_pos 3)]
    nlinarith [sq_nonneg C]
  have hK_mul_cond : KMin * m + M ^ 2 + KMin * p₀ ^ 2 ≤ KMin ^ n * (1 + M) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcond hK_pos.le
    have hpow : KMin * KMin ^ (n - 1) = KMin ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hdiv : KMin * (M ^ 2 / KMin) = M ^ 2 := mul_div_cancel₀ _ hK_pos.ne'
    nlinarith [hmul, hpow, hdiv]
  have hKn_gt : (M / (1 + M)) ^ 2 < KMin ^ n := by
    have h1 : M ^ 2 < KMin ^ n * (1 + M) ^ 2 := by
      have hkm : 0 < KMin * m := mul_pos hK_pos hm
      have hkp : 0 ≤ KMin * p₀ ^ 2 := mul_nonneg hK_pos.le (sq_nonneg _)
      linarith
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos h1M_pos)]
    exact h1
  have hM_ratio : 1 - 2 / M < (M / (1 + M)) ^ 2 := by
    have hnum : (2 * M + 1) * M < 2 * (1 + M) ^ 2 := by nlinarith
    have hdiv : (2 * M + 1) / (1 + M) ^ 2 < 2 / M := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos h1M_pos) hM_pos]
      exact hnum
    have hid : (M / (1 + M)) ^ 2 = 1 - (2 * M + 1) / (1 + M) ^ 2 := by
      field_simp [h1M_pos.ne']; ring
    rw [hid]
    linarith
  have hKn_gt2 : 1 - 2 / M < KMin ^ n := hM_ratio.trans hKn_gt
  have hKn_le_K : KMin ^ n ≤ KMin := by
    calc KMin ^ n ≤ KMin ^ 1 := pow_le_pow_of_le_one hK_pos.le hK_le hn
      _ = KMin := pow_one _
  have hK_gt2 : 1 - 2 / M < KMin := hKn_gt2.trans_le hKn_le_K
  have h1subK_lt : 1 - KMin < 2 / M := by linarith
  have hK_49 : 49 / 50 < KMin := by
    have h2M : 2 / M < 1 / 50 := by
      rw [div_lt_div_iff₀ hM_pos (by norm_num)]; linarith
    linarith
  have hε_nn : 0 ≤ ε := by dsimp [ε]; linarith
  have hC_eq : C = 2 * (1 + ε) := by dsimp [ε]; ring
  have hK_eq : KMin = 1 / (1 + ε) ^ 3 := by
    have hpos : 0 < 1 + ε := by linarith only [hε_nn]
    calc KMin = 8 / (2 * (1 + ε)) ^ 3 := by rw [← hC_eq]
      _ = 1 / (1 + ε) ^ 3 := by field_simp [hpos.ne']; ring
  have hKinv : KMin⁻¹ = (1 + ε) ^ 3 := by rw [hK_eq, one_div, inv_inv]
  have hKinv_sub : KMin⁻¹ - 1 < 3 / M := by
    have h1 : KMin⁻¹ - 1 = (1 - KMin) / KMin := by field_simp [hK_pos.ne']
    have h2 : (1 - KMin) / KMin < (2 / M) / (49 / 50) :=
      div_lt_div₀ h1subK_lt hK_49.le (by positivity) (by positivity)
    have h3 : (2 / M) / (49 / 50) < 3 / M := by
      rw [show (2 / M) / (49 / 50) = (100 / 49) / M by ring]
      exact div_lt_div_of_pos_right (by norm_num) hM_pos
    linarith only [h1, h2, h3]
  have h3ε_le_Kinv : 3 * ε ≤ KMin⁻¹ - 1 := by
    rw [hKinv]
    nlinarith [sq_nonneg ε, pow_nonneg hε_nn 3]
  have hε_lt : ε < 1 / M := by
    have h3 : 3 * ε < 3 * (1 / M) := by
      rw [show 3 * (1 / M) = 3 / M by ring]
      linarith only [h3ε_le_Kinv, hKinv_sub]
    linarith only [h3]
  have h1ε_pow : (1 + ε) ^ 3 ≤ 1 + 4 / M := by
    have hε_le_q : ε ≤ 1 / 4 := by
      have h1M : 1 / M ≤ 1 / 4 := by rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith only [hM]
      exact hε_lt.le.trans h1M
    have hε2 : ε ^ 2 ≤ (1 / 4) * ε := by nlinarith only [hε_nn, hε_le_q]
    have hε3 : ε ^ 3 ≤ (1 / 16) * ε := by nlinarith only [hε_nn, hε_le_q, hε2]
    have h1 : (1 + ε) ^ 3 ≤ 1 + 4 * ε := by
      have hid : (1 + ε) ^ 3 = 1 + 3 * ε + 3 * ε ^ 2 + ε ^ 3 := by ring
      linarith only [hid, hε2, hε3, hε_nn]
    have h4 : 4 * ε < 4 * (1 / M) := by linarith only [hε_lt]
    rw [show 4 * (1 / M) = 4 / M by ring] at h4
    linarith only [h1, h4]
  have h3ε_mul : 3 * ε ≤ (1 + 4 / M) * (1 - KMin) := by
    have h1 : 3 * ε ≤ (1 + ε) ^ 3 * (1 - KMin) := by
      have hid : (1 + ε) ^ 3 * (1 - KMin) = (1 + ε) ^ 3 - 1 := by
        have hpos : 0 < 1 + ε := by linarith only [hε_nn]
        rw [hK_eq]; field_simp [hpos.ne']
      rw [hid]
      nlinarith [sq_nonneg ε, pow_nonneg hε_nn 3]
    exact h1.trans (mul_le_mul_of_nonneg_right h1ε_pow (sub_nonneg.2 hK_le))
  have hε_le_half : ε ≤ (1 / 2) * (1 - KMin) := by
    have h4M : 4 / M ≤ 1 / 2 := by rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith only [hM]
    have h1 : (1 + 4 / M) * (1 - KMin) ≤ (3 / 2) * (1 - KMin) :=
      mul_le_mul_of_nonneg_right (by linarith only [h4M]) (sub_nonneg.2 hK_le)
    linarith only [h3ε_mul, h1]
  have hn1K : (n : ℝ) * (1 - KMin) ≤ 3 / M := by
    have hgeom : (∑ i ∈ Finset.range n, KMin ^ i) * (1 - KMin) = 1 - KMin ^ n := by
      have h := geom_sum_mul KMin n
      linarith only [h]
    have hsum_ge : (n : ℝ) * KMin ^ n ≤ ∑ i ∈ Finset.range n, KMin ^ i := by
      calc (n : ℝ) * KMin ^ n = ∑ _i ∈ Finset.range n, KMin ^ n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range n, KMin ^ i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            exact pow_le_pow_of_le_one hK_pos.le hK_le hi.le
    have hprod_le : (n : ℝ) * KMin ^ n * (1 - KMin) ≤ 2 / M := by
      calc (n : ℝ) * KMin ^ n * (1 - KMin)
          ≤ (∑ i ∈ Finset.range n, KMin ^ i) * (1 - KMin) :=
            mul_le_mul_of_nonneg_right hsum_ge (sub_nonneg.2 hK_le)
        _ = 1 - KMin ^ n := hgeom
        _ ≤ 2 / M := by linarith only [hKn_gt2]
    have hKn_ge_23 : (2 / 3 : ℝ) ≤ KMin ^ n := by
      have h2M : 2 / M ≤ 1 / 3 := by rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith only [hM]
      linarith only [hKn_gt2, h2M]
    have h23 : (2 / 3 : ℝ) * ((n : ℝ) * (1 - KMin)) ≤ 2 / M := by
      calc (2 / 3 : ℝ) * ((n : ℝ) * (1 - KMin))
          ≤ KMin ^ n * ((n : ℝ) * (1 - KMin)) :=
            mul_le_mul_of_nonneg_right hKn_ge_23
              (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hK_le))
        _ = (n : ℝ) * KMin ^ n * (1 - KMin) := by ring
        _ ≤ 2 / M := hprod_le
    rw [show (2 : ℝ) / M = (2 / 3) * (3 / M) by ring] at h23
    exact le_of_mul_le_mul_left h23 (by norm_num)
  have hp0_bd : p₀ ^ 2 ≤ 2 * M + 1 := by
    have h1 : KMin ^ (n - 1) ≤ 1 := pow_le_one₀ hK_pos.le hK_le
    have h2 : KMin ^ (n - 1) * (1 + M) ^ 2 ≤ (1 + M) ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) h1
    have h3 : M ^ 2 ≤ M ^ 2 / KMin := (le_div_iff₀ hK_pos).2 (by nlinarith [sq_nonneg M])
    have h4 : (1 + M) ^ 2 - M ^ 2 = 2 * M + 1 := by ring
    linarith only [hcond, hm, h2, h3, h4]
  have hPE_sq : P₀ ^ 2 + E₀ ^ 2 ≤ 2 * ε + ε ^ 2 := by
    set s := Real.sqrt (1 + P₀ ^ 2) - 1
    have hs_nn : 0 ≤ s := sub_nonneg.2 hrt_ge
    have hs_le : s ≤ ε := by
      have hC_def : C = 2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2 := rfl
      have hε_def : ε = C / 2 - 1 := rfl
      have hs_def : s = Real.sqrt (1 + P₀ ^ 2) - 1 := rfl
      nlinarith only [sq_nonneg E₀, hC_def, hε_def, hs_def]
    have hP_sq : P₀ ^ 2 = 2 * s + s ^ 2 := by
      have hsq : Real.sqrt (1 + P₀ ^ 2) ^ 2 = 1 + P₀ ^ 2 := Real.sq_sqrt (by positivity)
      have hs_def : s = Real.sqrt (1 + P₀ ^ 2) - 1 := rfl
      nlinarith only [hsq, hs_def]
    have hE_eq : E₀ ^ 2 = 2 * ε - 2 * s := by
      have hC_def : C = 2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2 := rfl
      have hε_def : ε = C / 2 - 1 := rfl
      have hs_def : s = Real.sqrt (1 + P₀ ^ 2) - 1 := rfl
      linarith only [hC_def, hε_def, hs_def]
    nlinarith only [sq_nonneg s, hs_nn, hs_le, hP_sq, hE_eq]
  have hr0_gap : M ^ 2 + p₀ ^ 2 + m ≤ (1 + M) ^ 2 - (n : ℝ) * (1 - KMin) * M ^ 2 := by
    have hgeom : (∑ i ∈ Finset.range (n - 1), KMin ^ i) * (1 - KMin) = 1 - KMin ^ (n - 1) := by
      have h := geom_sum_mul KMin (n - 1)
      linarith only [h]
    have hsum_ge : ((n - 1 : ℕ) : ℝ) * KMin ^ n ≤ ∑ i ∈ Finset.range (n - 1), KMin ^ i := by
      calc ((n - 1 : ℕ) : ℝ) * KMin ^ n = ∑ _i ∈ Finset.range (n - 1), KMin ^ n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range (n - 1), KMin ^ i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            exact pow_le_pow_of_le_one hK_pos.le hK_le (by omega)
    have hterm1 : ((n - 1 : ℕ) : ℝ) * (1 - KMin) * M ^ 2 ≤ (1 - KMin ^ (n - 1)) * (1 + M) ^ 2 := by
      calc ((n - 1 : ℕ) : ℝ) * (1 - KMin) * M ^ 2
          ≤ ((n - 1 : ℕ) : ℝ) * (1 - KMin) * (KMin ^ n * (1 + M) ^ 2) :=
            mul_le_mul_of_nonneg_left (by
              rw [div_pow, div_lt_iff₀ (sq_pos_of_pos h1M_pos)] at hKn_gt
              exact hKn_gt.le) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hK_le))
        _ = (((n - 1 : ℕ) : ℝ) * KMin ^ n) * (1 - KMin) * (1 + M) ^ 2 := by ring
        _ ≤ (∑ i ∈ Finset.range (n - 1), KMin ^ i) * (1 - KMin) * (1 + M) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsum_ge (sub_nonneg.2 hK_le)) (sq_nonneg _)
        _ = (1 - KMin ^ (n - 1)) * (1 + M) ^ 2 := by rw [hgeom]
    have hterm2 : (1 - KMin) * M ^ 2 ≤ M ^ 2 / KMin - M ^ 2 := by
      have hid : M ^ 2 / KMin - M ^ 2 = ((1 - KMin) / KMin) * M ^ 2 := by
        field_simp [hK_pos.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_right
        (le_div_iff₀ hK_pos |>.2 (by nlinarith only [sub_nonneg.2 hK_le, hK_le])) (sq_nonneg M)
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    have hsum_terms : (n : ℝ) * (1 - KMin) * M ^ 2 ≤
        (1 - KMin ^ (n - 1)) * (1 + M) ^ 2 + (M ^ 2 / KMin - M ^ 2) := by
      calc (n : ℝ) * (1 - KMin) * M ^ 2
          = ((n - 1 : ℕ) : ℝ) * (1 - KMin) * M ^ 2 + (1 - KMin) * M ^ 2 := by
            rw [← hn_cast]; ring
        _ ≤ (1 - KMin ^ (n - 1)) * (1 + M) ^ 2 + (M ^ 2 / KMin - M ^ 2) :=
            add_le_add hterm1 hterm2
    have hsplit : (1 - KMin ^ (n - 1)) * (1 + M) ^ 2 =
        (1 + M) ^ 2 - KMin ^ (n - 1) * (1 + M) ^ 2 := by ring
    linarith only [hcond, hsum_terms, hsplit]
  have hr0_pos : 0 < M ^ 2 + p₀ ^ 2 := by positivity
  have hr0_lt : M ^ 2 + p₀ ^ 2 < (1 + M) ^ 2 := by
    have hnn : 0 ≤ (n : ℝ) * (1 - KMin) * M ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hK_le)) (sq_nonneg M)
    linarith only [hr0_gap, hnn, hm]
  exact ⟨⟨hK_pos, hK_le⟩, ⟨h1subK_lt, hK_49⟩, ⟨hε_nn, hε_lt⟩, ⟨h3ε_mul, hε_le_half⟩, hn1K,
    hp0_bd, hPE_sq, hr0_gap, ⟨hr0_pos, hr0_lt⟩⟩

/-! ### Section 2: Characteristic Approximations and Trigonometric Integrals -/

/-- Energy invariant bounds on `charPPt` and `charEPt` in terms of `ε := C / 2 - 1 ≤ 1`. -/
theorem char_energy_bounds {P₀ E₀ θ : ℝ}
    (hε : let ε := (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2) / 2 - 1; ε ≤ 1) :
    let ε := (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2) / 2 - 1
    let P := charPPt P₀ E₀ θ
    let E := charEPt P₀ E₀ θ
    0 ≤ ε ∧
    Real.sqrt (1 + P ^ 2) - 1 ≤ ε ∧
    |P| ≤ Real.sqrt (3 * ε) ∧
    |E| ≤ Real.sqrt (2 * ε) ∧
    |relVel P - P| ≤ Real.sqrt 3 * ε * Real.sqrt ε := by
  dsimp only at hε ⊢
  set ε := (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2) / 2 - 1
  set P := charPPt P₀ E₀ θ
  set E := charEPt P₀ E₀ θ
  have hfi := firstIntegral_charPt P₀ E₀ θ
  have h1_0 : 1 ≤ Real.sqrt (1 + P₀ ^ 2) := by
    simpa [relGamma_apply] using one_le_relGamma P₀
  have h1_P : 1 ≤ Real.sqrt (1 + P ^ 2) := by
    simpa [relGamma_apply] using one_le_relGamma P
  have hε_nn : 0 ≤ ε := by dsimp [ε]; nlinarith [sq_nonneg E₀]
  have hfi_ε : 2 * (Real.sqrt (1 + P ^ 2) - 1) + E ^ 2 = 2 * ε := by
    dsimp [ε, P, E]; linarith
  set s := Real.sqrt (1 + P ^ 2) - 1
  have hs_nn : 0 ≤ s := sub_nonneg.2 h1_P
  have hs_le : s ≤ ε := by dsimp [s]; nlinarith [sq_nonneg E]
  have hP_sq : P ^ 2 = 2 * s + s ^ 2 := by
    have hsq : Real.sqrt (1 + P ^ 2) ^ 2 = 1 + P ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [s]; linarith
  have hP_le3 : P ^ 2 ≤ 3 * ε := by
    nlinarith [mul_le_mul_of_nonneg_left (hs_le.trans hε) hs_nn]
  have hP_abs : |P| ≤ Real.sqrt (3 * ε) := by
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hP_le3
  have hE_sq : E ^ 2 ≤ 2 * ε := by linarith
  have hE_abs : |E| ≤ Real.sqrt (2 * ε) := by
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hE_sq
  have hrel_diff : |relVel P - P| ≤ Real.sqrt 3 * ε * Real.sqrt ε := by
    rw [relVel_apply]
    have hgam_ge : 1 ≤ Real.sqrt (1 + P ^ 2) := h1_P
    have hgam_pos : 0 < Real.sqrt (1 + P ^ 2) := by linarith
    have hid : P / Real.sqrt (1 + P ^ 2) - P = -P * s / Real.sqrt (1 + P ^ 2) := by
      dsimp [s]; field_simp [hgam_pos.ne']; ring
    rw [hid, abs_div, abs_mul, abs_neg, abs_of_pos hgam_pos, abs_of_nonneg hs_nn]
    calc |P| * s / Real.sqrt (1 + P ^ 2) ≤ |P| * s / 1 := by
          exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hs_nn) zero_lt_one hgam_ge
      _ = |P| * s := div_one _
      _ ≤ Real.sqrt (3 * ε) * ε := mul_le_mul hP_abs hs_le hs_nn (Real.sqrt_nonneg _)
      _ = Real.sqrt 3 * ε * Real.sqrt ε := by
          rw [Real.sqrt_mul (by norm_num)]; ring
  exact ⟨hε_nn, hs_le, hP_abs, hE_abs, hrel_diff⟩

/-- Linearization approximation `|charPPt P₀ E₀ θ - (P₀ cos θ - E₀ sin θ)| ≤ θ √3 ε^{3/2}`. -/
theorem abs_sub_linearized_charPPt_le {P₀ E₀ : ℝ}
    (hε : let ε := (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2) / 2 - 1; ε ≤ 1) :
    let ε := (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2) / 2 - 1
    ∀ θ ≥ 0,
      |charPPt P₀ E₀ θ - (P₀ * Real.cos θ - E₀ * Real.sin θ)| ≤
        θ * (Real.sqrt 3 * ε * Real.sqrt ε) := by
  dsimp only at hε ⊢
  set ε := (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2) / 2 - 1
  set B := Real.sqrt 3 * ε * Real.sqrt ε
  have hB_nn : 0 ≤ B := by
    have hε_nn : 0 ≤ ε := (char_energy_bounds (P₀ := P₀) (E₀ := E₀) (θ := 0) hε).1
    positivity
  let Plin : ℝ → ℝ := fun s ↦ P₀ * Real.cos s - E₀ * Real.sin s
  let Elin : ℝ → ℝ := fun s ↦ P₀ * Real.sin s + E₀ * Real.cos s
  let w : ℝ → ℝ := fun s ↦ charPPt P₀ E₀ s - Plin s
  let z : ℝ → ℝ := fun s ↦ charEPt P₀ E₀ s - Elin s
  have hw0 : w 0 = 0 := by simp [w, Plin]
  have hz0 : z 0 = 0 := by simp [z, Elin]
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (-z s) s := fun s ↦ by
    have hP := hasDerivAt_charPPt P₀ E₀ s
    have hPlin : HasDerivAt Plin (-Elin s) s := by
      have h1 := ((Real.hasDerivAt_cos s).const_mul P₀).sub ((Real.hasDerivAt_sin s).const_mul E₀)
      refine h1.congr_deriv ?_
      dsimp [Elin]; ring
    exact (hP.sub hPlin).congr_deriv (by dsimp [z]; ring)
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (w s + (relVel (charPPt P₀ E₀ s) - charPPt P₀ E₀ s)) s :=
    fun s ↦ by
      have hE := hasDerivAt_charEPt P₀ E₀ s
      have hElin : HasDerivAt Elin (Plin s) s := by
        have h1 := ((Real.hasDerivAt_sin s).const_mul P₀).add ((Real.hasDerivAt_cos s).const_mul E₀)
        refine h1.congr_deriv ?_
        dsimp [Plin]; ring
      exact (hE.sub hElin).congr_deriv (by dsimp [w]; ring)
  intro θ hθ
  by_contra! hgt
  change θ * B < |w θ| at hgt
  set η := (|w θ| - θ * B) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (w s ^ 2 + z s ^ 2 + η ^ 2)
  have hg_pos : ∀ s : ℝ, 0 < g s := fun s ↦ Real.sqrt_pos.2 (by positivity)
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (z s * (relVel (charPPt P₀ E₀ s) - charPPt P₀ E₀ s) / g s) s := fun s ↦ by
    have hrad : HasDerivAt (fun r ↦ w r ^ 2 + z r ^ 2 + η ^ 2)
        (2 * z s * (relVel (charPPt P₀ E₀ s) - charPPt P₀ E₀ s)) s := by
      have h1 := (((hw_deriv s).pow 2).add ((hz_deriv s).pow 2)).add_const (η ^ 2)
      refine h1.congr_deriv ?_
      ring
    have hsqrt := hrad.sqrt (by positivity)
    refine hsqrt.congr_deriv ?_
    rw [show Real.sqrt (w s ^ 2 + z s ^ 2 + η ^ 2) = g s from rfl]
    field_simp [(hg_pos s).ne']
  have hanti : AntitoneOn (fun s ↦ g s - B * s) (Icc 0 θ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 θ)
      (fun s _ ↦
        ((hg_deriv s).sub ((hasDerivAt_id s).const_mul B)).continuousAt.continuousWithinAt)
      (fun s _ ↦ ((hg_deriv s).sub ((hasDerivAt_id s).const_mul B)).hasDerivWithinAt)
      (fun s _ ↦ ?_)
    have hz_le : |z s| ≤ g s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (w s), sq_nonneg η])
    have hrel_le : |relVel (charPPt P₀ E₀ s) - charPPt P₀ E₀ s| ≤ B :=
      (char_energy_bounds (P₀ := P₀) (E₀ := E₀) (θ := s) hε).2.2.2.2
    have hprod_le : z s * (relVel (charPPt P₀ E₀ s) - charPPt P₀ E₀ s) ≤ g s * B := by
      calc z s * (relVel (charPPt P₀ E₀ s) - charPPt P₀ E₀ s)
          ≤ |z s * (relVel (charPPt P₀ E₀ s) - charPPt P₀ E₀ s)| := le_abs_self _
        _ = |z s| * |relVel (charPPt P₀ E₀ s) - charPPt P₀ E₀ s| := abs_mul _ _
        _ ≤ g s * B := mul_le_mul hz_le hrel_le (abs_nonneg _) (hg_pos s).le
    have hdiv_le : z s * (relVel (charPPt P₀ E₀ s) - charPPt P₀ E₀ s) / g s ≤ B := by
      rw [div_le_iff₀ (hg_pos s)]
      linarith
    linarith
  have hle := hanti (left_mem_Icc.2 hθ) (right_mem_Icc.2 hθ) hθ
  have hg0 : g 0 = η := by
    dsimp [g]
    rw [hw0, hz0, zero_pow two_ne_zero, zero_add, zero_add, Real.sqrt_sq hη_pos.le]
  have hw_le : |w θ| ≤ g θ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (z θ), sq_nonneg η])
  have hη_eq : η = (|w θ| - θ * B) / 2 := rfl
  have hle' : g θ - θ * B ≤ η := by
    dsimp only at hle
    rw [hg0, mul_zero, sub_zero] at hle
    linarith
  linarith

/-- Quadratic Taylor approximation `|(1 - plasmaK P) - (3 / 2) P²| ≤ 29 ε²` when `√(1+P²)-1 ≤ ε`. -/
theorem abs_one_sub_plasmaK_sub_three_halves_sq_le {P ε : ℝ}
    (hs_le : Real.sqrt (1 + P ^ 2) - 1 ≤ ε) (hε : ε ≤ 1) :
    |(1 - plasmaK P) - (3 / 2) * P ^ 2| ≤ 29 * ε ^ 2 := by
  set s := Real.sqrt (1 + P ^ 2) - 1
  have hgam_ge : 1 ≤ Real.sqrt (1 + P ^ 2) := by
    simpa [relGamma_apply] using one_le_relGamma P
  have hs_nn : 0 ≤ s := sub_nonneg.2 hgam_ge
  have hε_nn : 0 ≤ ε := hs_nn.trans hs_le
  have hgam_eq : Real.sqrt (1 + P ^ 2) = 1 + s := by dsimp [s]; ring
  have hP_sq : P ^ 2 = 2 * s + s ^ 2 := by
    have hsq : Real.sqrt (1 + P ^ 2) ^ 2 = 1 + P ^ 2 := Real.sq_sqrt (by positivity)
    rw [hgam_eq] at hsq; linarith
  have h1s_pos : 0 < 1 + s := by linarith
  have hK_eq : plasmaK P = 1 / (1 + s) ^ 3 := by
    rw [plasmaK_apply]
    have hsq : 1 + P ^ 2 = (1 + s) ^ 2 := by rw [← hgam_eq, Real.sq_sqrt (by positivity)]
    rw [hsq, Real.sqrt_sq h1s_pos.le]
    ring
  have hdiff_eq : (3 / 2) * P ^ 2 - (1 - plasmaK P) =
      ((15 / 2) * s ^ 2 + (25 / 2) * s ^ 3 + (15 / 2) * s ^ 4 + (3 / 2) * s ^ 5) /
        (1 + s) ^ 3 := by
    rw [hP_sq, hK_eq]
    field_simp [h1s_pos.ne']
    ring
  have hdiff_nn : 0 ≤ (3 / 2) * P ^ 2 - (1 - plasmaK P) := by
    rw [hdiff_eq]
    positivity
  have hdiff_le : (3 / 2) * P ^ 2 - (1 - plasmaK P) ≤ 29 * ε ^ 2 := by
    rw [hdiff_eq]
    have h1 : (1 + s) ^ 3 ≥ 1 := by nlinarith
    have hs1 : s ≤ 1 := hs_le.trans hε
    have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    have hs4 : s ^ 4 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    have hs5 : s ^ 5 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    have hnum_le : (15 / 2) * s ^ 2 + (25 / 2) * s ^ 3 + (15 / 2) * s ^ 4 + (3 / 2) * s ^ 5 ≤
        29 * ε ^ 2 := by
      have hs_sq : s ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hs_nn hs_le 2
      linarith
    calc ((15 / 2) * s ^ 2 + (25 / 2) * s ^ 3 + (15 / 2) * s ^ 4 + (3 / 2) * s ^ 5) /
          (1 + s) ^ 3
        ≤ ((15 / 2) * s ^ 2 + (25 / 2) * s ^ 3 + (15 / 2) * s ^ 4 + (3 / 2) * s ^ 5) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one h1
      _ = (15 / 2) * s ^ 2 + (25 / 2) * s ^ 3 + (15 / 2) * s ^ 4 + (3 / 2) * s ^ 5 := div_one _
      _ ≤ 29 * ε ^ 2 := hnum_le
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
  exact hdiff_le

private lemma integral_sin_two_mul_nat_pi (n : ℕ) :
    ∫ θ in (0 : ℝ)..(n * Real.pi), Real.sin (2 * θ) = 0 := by
  have hder : ∀ θ ∈ uIcc (0 : ℝ) (n * Real.pi),
      HasDerivAt (fun s ↦ -(Real.cos (2 * s) / 2)) (Real.sin (2 * θ)) θ := fun θ _ ↦ by
    have h1 := ((Real.hasDerivAt_cos (2 * θ)).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ))).div_const 2 |>.neg
    refine h1.congr_deriv ?_
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [hint, mul_zero, Real.cos_zero]
  have hcos : Real.cos (2 * ((n : ℝ) * Real.pi)) = 1 := by
    rw [show 2 * ((n : ℝ) * Real.pi) = ((n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_int_mul_two_pi]
  rw [hcos]
  ring

private lemma integral_sin_four_mul_nat_pi (n : ℕ) :
    ∫ θ in (0 : ℝ)..(n * Real.pi), Real.sin (4 * θ) = 0 := by
  have hder : ∀ θ ∈ uIcc (0 : ℝ) (n * Real.pi),
      HasDerivAt (fun s ↦ -(Real.cos (4 * s) / 4)) (Real.sin (4 * θ)) θ := fun θ _ ↦ by
    have h1 := ((Real.hasDerivAt_cos (4 * θ)).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (4 : ℝ))).div_const 4 |>.neg
    refine h1.congr_deriv ?_
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [hint, mul_zero, Real.cos_zero]
  have hcos : Real.cos (4 * ((n : ℝ) * Real.pi)) = 1 := by
    rw [show 4 * ((n : ℝ) * Real.pi) = ((2 * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_int_mul_two_pi]
  rw [hcos]
  ring

private lemma integral_cos_four_mul_nat_pi (n : ℕ) :
    ∫ θ in (0 : ℝ)..(n * Real.pi), Real.cos (4 * θ) = 0 := by
  have hder : ∀ θ ∈ uIcc (0 : ℝ) (n * Real.pi),
      HasDerivAt (fun s ↦ Real.sin (4 * s) / 4) (Real.cos (4 * θ)) θ := fun θ _ ↦ by
    have h1 := ((Real.hasDerivAt_sin (4 * θ)).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (4 : ℝ))).div_const 4
    refine h1.congr_deriv ?_
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [hint, mul_zero, Real.sin_zero]
  have hsin : Real.sin (4 * ((n : ℝ) * Real.pi)) = 0 := by
    rw [show 4 * ((n : ℝ) * Real.pi) = (((4 * n : ℕ) : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  rw [hsin]
  ring

/-- Exact oscillation integral of `(P₀ cos θ - E₀ sin θ)² sin(2 θ)` on `[0, n π]`. -/
theorem integral_P_lin_sq_mul_sin_two (n : ℕ) (P₀ E₀ : ℝ) :
    ∫ θ in (0 : ℝ)..(n * Real.pi), (P₀ * Real.cos θ - E₀ * Real.sin θ) ^ 2 * Real.sin (2 * θ) =
      -(1 / 2) * P₀ * E₀ * (n * Real.pi) := by
  have hid : ∀ θ : ℝ,
      (P₀ * Real.cos θ - E₀ * Real.sin θ) ^ 2 * Real.sin (2 * θ) =
        ((P₀ ^ 2 + E₀ ^ 2) / 2) * Real.sin (2 * θ) +
          ((P₀ ^ 2 - E₀ ^ 2) / 4) * Real.sin (4 * θ) -
          (P₀ * E₀ / 2) * (1 - Real.cos (4 * θ)) := fun θ ↦ by
    have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hc2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
    have hs4 : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
      simpa [show 2 * (2 * θ) = 4 * θ by ring] using Real.sin_two_mul (2 * θ)
    have hc4 : Real.cos (4 * θ) = 1 - 2 * Real.sin (2 * θ) ^ 2 := by
      have h1 : Real.cos (4 * θ) = Real.cos (2 * θ) ^ 2 - Real.sin (2 * θ) ^ 2 := by
        simpa [show 2 * (2 * θ) = 4 * θ by ring] using Real.cos_two_mul' (2 * θ)
      linarith [Real.sin_sq_add_cos_sq (2 * θ)]
    have hpy : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    rw [hs4, hc4, hs2, hc2]
    linear_combination ((P₀ ^ 2 + E₀ ^ 2) * Real.sin θ * Real.cos θ) * hpy
  rw [intervalIntegral.integral_congr fun θ _ ↦ hid θ]
  have hi1 : IntervalIntegrable (fun θ ↦ ((P₀ ^ 2 + E₀ ^ 2) / 2) * Real.sin (2 * θ))
      volume 0 (n * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ ((P₀ ^ 2 - E₀ ^ 2) / 4) * Real.sin (4 * θ))
      volume 0 (n * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ ↦ (P₀ * E₀ / 2) * (1 - Real.cos (4 * θ)))
      volume 0 (n * Real.pi) :=
    (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun θ ↦ Real.cos (4 * θ)) volume 0 (n * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hsub4 : ∫ θ in (0 : ℝ)..(n * Real.pi), (1 - Real.cos (4 * θ)) = n * Real.pi := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hc4,
      intervalIntegral.integral_const, integral_cos_four_mul_nat_pi]
    simp
  rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hsub4, integral_sin_two_mul_nat_pi,
    integral_sin_four_mul_nat_pi]
  ring

private lemma abs_arctan_le_abs (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have hle : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := fun y hy ↦ by
    have hmono : MonotoneOn (fun t ↦ t - Real.arctan t) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t _ ↦
          ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).hasDerivWithinAt)
        (fun t _ ↦ by
          have h1 : 1 / (1 + t ^ 2) ≤ (1 : ℝ) :=
            div_le_one_of_le₀ (by linarith only [sq_nonneg t]) (by positivity)
          linarith only [h1])
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy
    dsimp only at h0
    rw [Real.arctan_zero, sub_zero] at h0
    linarith only [h0]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg (Real.arctan_nonneg.2 hx), abs_of_nonneg hx]
    exact hle x hx
  · have hneg : 0 ≤ -x := by linarith only [hx]
    have harc : Real.arctan x ≤ 0 := by
      simpa only [Real.arctan_zero] using (Real.arctan_strictMono hx).le
    rw [abs_of_nonpos harc, abs_of_neg hx, ← Real.arctan_neg]
    exact hle (-x) hneg

/-- Initial Prüfer phase localization `|φ₀ - 3 π / 2| ≤ 2 / √M` when `u₀ = -M` and
`p₀² ≤ 2 M + 1`. -/
theorem abs_prufer_phase_init_sub_three_pi_div_two_le {φ₀ r₀ M p₀ : ℝ}
    (hφ₀ : φ₀ ∈ Ico (0 : ℝ) (2 * Real.pi)) (hr₀ : 0 < r₀) (hM : 1 ≤ M)
    (hu : -M = r₀ * Real.sin φ₀) (hv : p₀ = r₀ * Real.cos φ₀) (hp₀ : p₀ ^ 2 ≤ 2 * M + 1) :
    |φ₀ - 3 * Real.pi / 2| ≤ 2 / Real.sqrt M := by
  have hM_pos : 0 < M := by linarith
  have hsin_neg : Real.sin φ₀ < 0 := by nlinarith
  have hpi_gt : Real.pi < φ₀ := by
    by_contra! hle
    have hnn : 0 ≤ Real.sin φ₀ := Real.sin_nonneg_of_nonneg_of_le_pi hφ₀.1 hle
    linarith
  set β := φ₀ - 3 * Real.pi / 2
  have hβ_lo : -(Real.pi / 2) < β := by dsimp [β]; linarith
  have hβ_hi : β < Real.pi / 2 := by dsimp [β]; linarith [hφ₀.2]
  have hsin_φ₀ : Real.sin φ₀ = -M / r₀ := by
    field_simp [hr₀.ne']; linarith
  have hcos_φ₀ : Real.cos φ₀ = p₀ / r₀ := by
    field_simp [hr₀.ne']; linarith
  have hcos_β : Real.cos β = M / r₀ := by
    have h1 : Real.cos β = -Real.sin φ₀ := by
      dsimp [β]
      rw [show φ₀ - 3 * Real.pi / 2 = φ₀ - (Real.pi + Real.pi / 2) by ring,
        ← sub_sub, Real.cos_sub_pi_div_two, Real.sin_sub_pi]
    rw [h1, hsin_φ₀]; ring
  have hsin_β : Real.sin β = p₀ / r₀ := by
    have h1 : Real.sin β = Real.cos φ₀ := by
      dsimp [β]
      rw [show φ₀ - 3 * Real.pi / 2 = φ₀ - (Real.pi + Real.pi / 2) by ring,
        ← sub_sub, Real.sin_sub_pi_div_two, Real.cos_sub_pi]
      ring
    rw [h1, hcos_φ₀]
  have htan_β : Real.tan β = p₀ / M := by
    rw [Real.tan_eq_sin_div_cos, hsin_β, hcos_β]
    field_simp [hr₀.ne', hM_pos.ne']
  have hβ_eq : β = Real.arctan (p₀ / M) := by
    rw [← htan_β, Real.arctan_tan hβ_lo hβ_hi]
  have hp_abs : |p₀| ≤ 2 * Real.sqrt M := by
    have hsq : p₀ ^ 2 ≤ (2 * Real.sqrt M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM_pos.le]
      linarith
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq (by positivity))
  have hrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.2 hM_pos
  have hβ_abs : |β| ≤ 2 / Real.sqrt M := by
    calc |β| = |Real.arctan (p₀ / M)| := by rw [hβ_eq]
      _ ≤ |p₀ / M| := abs_arctan_le_abs _
      _ = |p₀| / M := by rw [abs_div, abs_of_pos hM_pos]
      _ ≤ (2 * Real.sqrt M) / M := div_le_div_of_nonneg_right hp_abs hM_pos.le
      _ = (2 * Real.sqrt M) / (Real.sqrt M * Real.sqrt M) := by
          rw [Real.mul_self_sqrt hM_pos.le]
      _ = 2 / Real.sqrt M := by field_simp [hrt_pos.ne']
  simpa [β] using hβ_abs

/-- Phase-drift bound `|-sin(2 φ θ) - sin(2 θ)| ≤ 2 |φ₀ - 3 π / 2| + 2 θ (1 - K_-)`. -/
theorem abs_neg_sin_two_prufer_sub_sin_two_le {P φ : ℝ → ℝ} {KMin φ₀ : ℝ}
    (hKMin_pos : 0 < KMin)
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (hφ₀ : φ 0 = φ₀)
    (hφ_deriv : ∀ θ ≥ 0,
      HasDerivAt φ (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) θ) :
    ∀ θ ≥ 0,
      |-Real.sin (2 * φ θ) - Real.sin (2 * θ)| ≤
        2 * |φ₀ - 3 * Real.pi / 2| + 2 * θ * (1 - KMin) := by
  have hsub_mono := (prufer_phase_strictMono_and_theta_sub_phase_mono hKMin_pos hK hφ_deriv).2
  have hKMin_le : KMin ≤ 1 := (hK 0 le_rfl).1.trans (hK 0 le_rfl).2
  have hbound_mono : MonotoneOn (fun θ ↦ φ θ - KMin * θ) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun θ hθ ↦ ((hφ_deriv θ hθ).sub
        ((hasDerivAt_id θ).const_mul KMin)).continuousAt.continuousWithinAt)
      (fun θ hθ ↦ ((hφ_deriv θ (interior_subset hθ)).sub
        ((hasDerivAt_id θ).const_mul KMin)).hasDerivWithinAt.mono interior_subset)
      (fun θ hθ ↦ ?_)
    have hθ0 : 0 ≤ θ := interior_subset hθ
    have h1 := mul_le_mul_of_nonneg_right (hK θ hθ0).1 (sq_nonneg (Real.cos (φ θ)))
    have h2 := mul_le_mul_of_nonneg_right hKMin_le (sq_nonneg (Real.sin (φ θ)))
    have hsum : KMin * (Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) ≤
        plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2 := by linarith
    rw [Real.cos_sq_add_sin_sq, mul_one] at hsum
    linarith
  intro θ hθ
  have hhi : φ θ ≤ φ₀ + θ := by
    have h1 := hsub_mono le_rfl hθ hθ
    dsimp only at h1
    rw [hφ₀] at h1
    linarith
  have hlo : φ₀ + KMin * θ ≤ φ θ := by
    have h1 := hbound_mono le_rfl hθ hθ
    dsimp only at h1
    rw [hφ₀] at h1
    linarith
  have hdiff_phase : |φ θ - (3 * Real.pi / 2 + θ)| ≤ |φ₀ - 3 * Real.pi / 2| + θ * (1 - KMin) := by
    rw [abs_le]
    have hneg := neg_le_abs (φ₀ - 3 * Real.pi / 2)
    have hpos := le_abs_self (φ₀ - 3 * Real.pi / 2)
    constructor <;> linarith
  have hsin_eq : Real.sin (2 * (3 * Real.pi / 2 + θ)) = -Real.sin (2 * θ) := by
    rw [show 2 * (3 * Real.pi / 2 + θ) = 2 * θ + 3 * Real.pi by ring,
      show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, ← add_assoc,
      Real.sin_add_two_pi, Real.sin_add_pi]
  have htrig : |-Real.sin (2 * φ θ) - Real.sin (2 * θ)| =
      |Real.sin (2 * (3 * Real.pi / 2 + θ)) - Real.sin (2 * φ θ)| := by
    rw [hsin_eq]; congr 1; ring
  calc |-Real.sin (2 * φ θ) - Real.sin (2 * θ)|
      = |Real.sin (2 * (3 * Real.pi / 2 + θ)) - Real.sin (2 * φ θ)| := htrig
    _ ≤ |2 * (3 * Real.pi / 2 + θ) - 2 * φ θ| := Real.abs_sin_sub_sin_le _ _
    _ = 2 * |φ θ - (3 * Real.pi / 2 + θ)| := by
        rw [abs_sub_comm, show 2 * φ θ - 2 * (3 * Real.pi / 2 + θ) =
          2 * (φ θ - (3 * Real.pi / 2 + θ)) by ring, abs_mul, abs_of_pos zero_lt_two]
    _ ≤ 2 * (|φ₀ - 3 * Real.pi / 2| + θ * (1 - KMin)) := by linarith
    _ = 2 * |φ₀ - 3 * Real.pi / 2| + 2 * θ * (1 - KMin) := by ring

end

end

end Papers.arxiv_2510_16613
