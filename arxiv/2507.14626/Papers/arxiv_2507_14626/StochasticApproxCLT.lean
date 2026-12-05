module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.StochasticApproxCore
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Basic

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Critical and Supercritical Stochastic Approximation CLT Engine

Formalizes the martingale Lindeberg and Slutsky convergence theorems for non-autonomous
one-dimensional stochastic approximations in the critical (`τ = 1/2`) and supercritical
(`τ > 1/2`) regimes, building on `StochasticApproxCore`.

## Main declarations

* `Papers.arxiv_2507_14626.sa_clt_of_eq_half`: central limit theorem with scaling
  `√(n / log n)` and limiting variance `1 - y*^2` when `τ = 1/2`.
* `Papers.arxiv_2507_14626.sa_clt_of_gt_half`: central limit theorem with scaling `√n` and
  limiting variance `(1 - y*^2) / (2τ - 1)` when `τ > 1/2`.

## Source correspondence

* `Revision_first_draft.tex`:
  - Critical and supercritical CLT machinery (via Duflo Theorem 2.2.12 and martingale Lindeberg
    CLT):
    `sa_clt_of_eq_half`, `sa_clt_of_gt_half`.

## Formalization notes

None in this module; see `Papers/arxiv_2507_14626/README.md` for paper-level statement notes.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Critical & Supercritical CLT Engine (`τ = 1/2` and `τ > 1/2`) -/

section CLTEngine

private lemma sum_Icc_int_ite_eq_sum_Ico {N₁ n : ℕ} (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc (1 : ℤ) n, (if t ≤ (N₁ : ℤ) then (0 : ℝ) else f (t.toNat - 1)) =
      ∑ i ∈ Finset.Ico N₁ n, f i := by
  rw [show (fun t : ℤ ↦ if t ≤ (N₁ : ℤ) then (0 : ℝ) else f (t.toNat - 1)) =
      fun t ↦ if (N₁ : ℤ) < t then f (t.toNat - 1) else 0 by
        ext t; by_cases h : t ≤ (N₁ : ℤ) <;> simp [h, not_lt_of_ge, lt_of_not_ge],
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ ↦ t.toNat - 1)
    (fun t ht ↦ by simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at ht ⊢; omega)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht₁ ht₂; omega)
    (fun i hi ↦ ⟨(i : ℤ) + 1, by
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega, by omega⟩)
    (fun _ _ ↦ rfl)

private lemma clt_martingale_part {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {G : ℕ → ℝ → ℝ} {G_inf : ℝ → ℝ} {b scale : ℕ → ℝ}
    {n₀ N₁ : ℕ} (hn₀ : 1 ≤ n₀) (hn₀N₁ : n₀ ≤ N₁) {yStar τ s_lim : ℝ} {v : ℝ≥0}
    (hτ : 0 < τ) (hN₁τ : 2 * τ < (N₁ : ℝ) + 1) (_hs_pos : 0 < s_lim)
    (hscale_pos : ∀ n, 0 < scale n)
    (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) (hX_adapt : StronglyAdapted ℱ X)
    (hcond : ∀ n ≥ n₀, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n))
    (hG_diff : ∀ n ≥ n₀, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n)
    (hb_lim : Tendsto b atTop (𝓝 0))
    (hGinf_cont : ContinuousAt G_inf yStar) (hGinf_fix : G_inf yStar = yStar)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 yStar))
    (hw_top : Tendsto (fun n ↦ ∑ i ∈ Finset.Icc N₁ n,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop atTop)
    (hscale2 : Tendsto (fun n ↦ (scale n) ^ (-2 : ℝ) * ∑ i ∈ Finset.Icc N₁ (n - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop (𝓝 s_lim))
    (hscale4 : Tendsto (fun n ↦ (scale n) ^ (-4 : ℝ) * ∑ i ∈ Finset.Icc N₁ (n - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 4) atTop (𝓝 0))
    (hv : (v : ℝ) = s_lim * (1 - yStar ^ 2)) {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ (scale n)⁻¹ * ∑ i ∈ Finset.Ico N₁ n,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) * stepNoise P ℱ X i ω)
      atTop Z (fun _ ↦ P) P' := by
  let _ := hτ; have _ := hn₀.trans hn₀N₁; have _ := hN₁τ
  obtain ⟨hd_mda, hd_mem, hd_bdd, hd_sq⟩ :=
    stepNoise_isMartingaleDifference (P := P) hX_pm1 hX_adapt
  let ℱℤ : ℤ → MeasurableSpace Ω := fun t ↦ if t ≤ 0 then ℱ 0 else ℱ t.toNat
  have hℱ_mono : Monotone ℱℤ := fun s t hst ↦ by
    dsimp [ℱℤ]
    split_ifs with hs ht ht <;> [exact le_rfl; exact ℱ.mono (Nat.zero_le _); omega;
      exact ℱ.mono (by omega)]
  have hℱ_le : ∀ t : ℤ, ℱℤ t ≤ mΩ := fun t ↦ by dsimp [ℱℤ]; split_ifs <;> exact ℱ.le _
  let γβ : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i
  let ξ : ℕ → ℤ → Ω → ℝ := fun n t ω ↦
    if t ≤ (N₁ : ℤ) then 0
    else (scale n)⁻¹ * γβ (t.toNat - 1) * stepNoise P ℱ X (t.toNat - 1) ω
  have hξ_meas : ∀ n : ℕ, ∀ t : ℤ, 1 ≤ t → t ≤ n → StronglyMeasurable[ℱℤ t] (ξ n t) :=
    fun n t ht _ ↦ by
      dsimp [ξ]; split_ifs with htn
      · exact stronglyMeasurable_const
      · rw [show ℱℤ t = ℱ (t.toNat - 1 + 1) from by
          dsimp [ℱℤ]
          rw [ite_eq_right (by omega : ¬t ≤ 0), show t.toNat - 1 + 1 = t.toNat by omega]]
        exact StronglyMeasurable.const_mul (hd_mda.stronglyMeasurable_succ (t.toNat - 1)) _
  have hξ_mem : ∀ n : ℕ, ∀ t : ℤ, 1 ≤ t → t ≤ n → MemLp (ξ n t) 2 P := fun n t _ _ ↦ by
    dsimp [ξ]; split_ifs <;> [exact memLp_const 0; exact (hd_mem _).const_mul _]
  have hξ_cond : ∀ n : ℕ, ∀ t : ℤ, 1 ≤ t → t ≤ n → P[ξ n t | ℱℤ (t - 1)] =ᵐ[P] 0 :=
    fun n t _ _ ↦ by
      dsimp [ξ]; split_ifs with htn
      · exact .of_forall fun ω ↦ by simp
      · rw [show ℱℤ (t - 1) = ℱ (t.toNat - 1) from by
          dsimp [ℱℤ]
          rw [ite_eq_right (by omega : ¬t - 1 ≤ 0), show (t - 1).toNat = t.toNat - 1 by omega]]
        refine (condExp_smul (μ := P) ((scale n)⁻¹ * γβ (t.toNat - 1))
          (stepNoise P ℱ X (t.toNat - 1)) (ℱ (t.toNat - 1))).trans ?_
        filter_upwards [hd_mda.condExp_ae_eq_zero (t.toNat - 1)] with ω hω
        simp [Pi.smul_apply, smul_eq_mul, hω]
  let V : ℕ → Ω → ℝ := fun n ω ↦ (scale n) ^ (-2 : ℝ) * ∑ i ∈ Finset.Icc N₁ (n - 1),
    γβ i ^ 2 * P[fun ω' ↦ stepNoise P ℱ X i ω' ^ 2 | ℱ i] ω
  have hV_ae : ∀ n : ℕ, (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) n,
      P[fun ω' ↦ ξ n t ω' ^ 2 | ℱℤ (t - 1)] ω) =ᵐ[P] V n := fun n ↦ by
    have hall : ∀ t : ℤ, P[fun ω' ↦ ξ n t ω' ^ 2 | ℱℤ (t - 1)] =ᵐ[P] fun ω ↦
        if t ≤ (N₁ : ℤ) then 0 else ((scale n)⁻¹) ^ 2 * (γβ (t.toNat - 1) ^ 2 *
          P[fun ω' ↦ stepNoise P ℱ X (t.toNat - 1) ω' ^ 2 | ℱ (t.toNat - 1)] ω) := fun t ↦ by
      by_cases htn : t ≤ (N₁ : ℤ)
      · have hzero : (fun ω' ↦ ξ n t ω' ^ 2) = 0 := by ext ω'; simp [ξ, htn]
        rw [hzero, condExp_zero]; simp only [htn, ite_true]; rfl
      · have heq : ℱℤ (t - 1) = ℱ (t.toNat - 1) := by
          dsimp [ℱℤ]
          rw [ite_eq_right (by omega : ¬t - 1 ≤ 0), show (t - 1).toNat = t.toNat - 1 by omega]
        have hsq : (fun ω' ↦ ξ n t ω' ^ 2) = ((scale n)⁻¹ * γβ (t.toNat - 1)) ^ 2 •
            fun ω' ↦ stepNoise P ℱ X (t.toNat - 1) ω' ^ 2 := by
          ext ω'; simp only [ξ, htn, ite_false, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq, hsq]
        filter_upwards [condExp_smul (μ := P) (((scale n)⁻¹ * γβ (t.toNat - 1)) ^ 2)
          (fun ω' ↦ stepNoise P ℱ X (t.toNat - 1) ω' ^ 2) (ℱ (t.toNat - 1))] with ω hω
        simp only [htn, ite_false, Pi.smul_apply, smul_eq_mul] at hω ⊢
        rw [hω, mul_pow]; ring
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    have hsum1 : ∑ t ∈ Finset.Icc (1 : ℤ) n, P[fun ω' ↦ ξ n t ω' ^ 2 | ℱℤ (t - 1)] ω =
        ∑ t ∈ Finset.Icc (1 : ℤ) n, if t ≤ (N₁ : ℤ) then 0 else ((scale n)⁻¹) ^ 2 *
          (γβ (t.toNat - 1) ^ 2 * P[fun ω' ↦ stepNoise P ℱ X (t.toNat - 1) ω' ^ 2 |
            ℱ (t.toNat - 1)] ω) := Finset.sum_congr rfl fun t _ ↦ hω t
    rw [hsum1, sum_Icc_int_ite_eq_sum_Ico (fun i ↦ ((scale n)⁻¹) ^ 2 *
        (γβ i ^ 2 * P[fun ω' ↦ stepNoise P ℱ X i ω' ^ 2 | ℱ i] ω)), ← Finset.mul_sum]
    have hsc2 : ((scale n)⁻¹) ^ 2 = (scale n) ^ (-2 : ℝ) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (hscale_pos n).le]; norm_num
    rw [hsc2]; dsimp [V]
    by_cases hn0 : n = 0
    · subst hn0; simp [Finset.Icc_eq_empty (by omega : ¬ N₁ ≤ 0)]
    · rw [show Finset.Ico N₁ n = Finset.Icc N₁ (n - 1) from by
        ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  have hV_lim_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ V n ω) atTop (𝓝 (v : ℝ)) := by
    filter_upwards [hAS, ae_all_iff.mpr hd_sq, ae_condExp_eq_G hcond] with ω hYω hsqω hcondω
    have ha_lim : Tendsto (fun i ↦ P[fun ω' ↦ stepNoise P ℱ X i ω' ^ 2 | ℱ i] ω)
        atTop (𝓝 (1 - yStar ^ 2)) := by
      have hG_lim : Tendsto (fun i ↦ G_inf (walkPosition X i ω / i)) atTop (𝓝 yStar) :=
        hGinf_fix ▸ hGinf_cont.tendsto.comp hYω
      have hm_lim : Tendsto (fun i ↦ P[X (i + 1) | ℱ i] ω) atTop (𝓝 yStar) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [Real.norm_eq_abs]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
          (by simpa only [Real.norm_eq_abs, add_zero] using
            hb_lim.add (tendsto_iff_norm_sub_tendsto_zero.mp hG_lim))
        filter_upwards [eventually_ge_atTop n₀] with i hi
        rw [hcondω i hi]
        exact (abs_sub_le _ (G_inf (walkPosition X i ω / i)) yStar).trans
          (add_le_add (hG_diff i hi ω) le_rfl)
      exact (tendsto_const_nhds.sub (hm_lim.pow 2)).congr fun i ↦ (hsqω i).symm
    have hces := (duflo_lem_2_2_13 (fun _ _ ↦ sq_nonneg _) hw_top ha_lim).comp
      (tendsto_sub_atTop_nat 1)
    have hW_pos := (hw_top.comp (tendsto_sub_atTop_nat 1)).eventually (eventually_gt_atTop 0)
    have hprod := hscale2.mul hces
    rw [← hv] at hprod
    refine hprod.congr' (hW_pos.mono fun n hWn ↦ ?_)
    dsimp only [Function.comp_def, V, γβ] at hWn ⊢
    rw [mul_assoc, mul_div_cancel₀ _ hWn.ne']
  have hV_sm : ∀ n, StronglyMeasurable (V n) := fun n ↦
    StronglyMeasurable.const_mul (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      StronglyMeasurable.const_mul (StronglyMeasurable.mono stronglyMeasurable_condExp (ℱ.le i)) _)
      _
  have hV_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(∑ t ∈ Finset.Icc (1 : ℤ) n, P[fun ω' ↦ ξ n t ω' ^ 2 | ℱℤ (t - 1)] ω) - (v : ℝ)|})
      atTop (𝓝 0) := fun ε hε ↦ by
    have hm := tendstoInMeasure_iff_dist.mp
      (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hV_sm n).aestronglyMeasurable) hV_lim_ae) ε hε
    have hm_real : Tendsto (fun n ↦ P.real {ω | ε ≤ |V n ω - (v : ℝ)|}) atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
    refine hm_real.congr fun n ↦ measureReal_congr ((hV_ae n).mono fun ω hω ↦ ?_)
    change ∑ t ∈ Finset.Icc (1 : ℤ) n, P[fun ω' ↦ ξ n t ω' ^ 2 | ℱℤ (t - 1)] ω = V n ω at hω
    simp only [Set.mem_ofPred_eq]; rw [hω]
  have hL : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.Icc (1 : ℤ) n,
      ∫ ω in {ω | ε < |ξ n t ω|}, (ξ n t ω) ^ 2 ∂P) atTop (𝓝 0) := fun ε hε ↦ by
    refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) (by simpa only [mul_zero] using hscale4.const_mul (16 * ε⁻¹ ^ 2))
    have hterm_le : ∀ t ∈ Finset.Icc (1 : ℤ) n,
        ∫ ω in {ω | ε < |ξ n t ω|}, (ξ n t ω) ^ 2 ∂P ≤ if t ≤ (N₁ : ℤ) then 0 else
          (16 * ε⁻¹ ^ 2 * (scale n) ^ (-4 : ℝ)) * γβ (t.toNat - 1) ^ 4 := fun t ht ↦ by
      split_ifs with htn
      · have h0 : (fun ω ↦ (ξ n t ω) ^ 2) = 0 := by ext ω; simp [ξ, htn]
        simp [h0]
      · have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have htn' : t ≤ n := (Finset.mem_Icc.mp ht).2
        have hs_meas : MeasurableSet {ω | ε < |ξ n t ω|} :=
          (continuous_abs.comp_stronglyMeasurable (StronglyMeasurable.mono
            (hξ_meas n t ht1 htn') (hℱ_le t))).measurable measurableSet_Ioi
        have hpt : ∀ᵐ ω ∂P, {ω | ε < |ξ n t ω|}.indicator (fun ω' ↦ (ξ n t ω') ^ 2) ω ≤
            16 * ε⁻¹ ^ 2 * (scale n) ^ (-4 : ℝ) * γβ (t.toNat - 1) ^ 4 :=
          (hd_bdd (t.toNat - 1)).mono fun ω hω ↦ by
            have h4 : (stepNoise P ℱ X (t.toNat - 1) ω) ^ 4 ≤ 16 := by
              have hsq : (stepNoise P ℱ X (t.toNat - 1) ω) ^ 2 ≤ 4 := by
                rw [← sq_abs]
                nlinarith [abs_nonneg (stepNoise P ℱ X (t.toNat - 1) ω)]
              calc (stepNoise P ℱ X (t.toNat - 1) ω) ^ 4
                  = ((stepNoise P ℱ X (t.toNat - 1) ω) ^ 2) ^ 2 := by ring
                _ ≤ 4 ^ 2 := by nlinarith [sq_nonneg (stepNoise P ℱ X (t.toNat - 1) ω)]
                _ = 16 := by norm_num
            have hsc4 : ((scale n)⁻¹) ^ 4 = (scale n) ^ (-4 : ℝ) := by
              rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (hscale_pos n).le]; norm_num
            have hxi4 : (ξ n t ω) ^ 4 ≤ 16 * (scale n) ^ (-4 : ℝ) * γβ (t.toNat - 1) ^ 4 := by
              calc (ξ n t ω) ^ 4 = ((scale n)⁻¹) ^ 4 * γβ (t.toNat - 1) ^ 4 *
                    (stepNoise P ℱ X (t.toNat - 1) ω) ^ 4 := by
                      simp only [ξ, htn, ite_false]; ring
                _ ≤ (scale n) ^ (-4 : ℝ) * γβ (t.toNat - 1) ^ 4 * 16 := by
                      rw [hsc4]
                      exact mul_le_mul_of_nonneg_left h4
                        (mul_nonneg (Real.rpow_nonneg (hscale_pos n).le _)
                          (Even.pow_nonneg (by decide : Even 4) _))
                _ = _ := by ring
            rw [Set.indicator_apply]; split_ifs with hωs
            · have h1 : 1 ≤ ε⁻¹ * |ξ n t ω| := (one_le_inv_mul₀ hε).mpr (le_of_lt hωs)
              have h2 : 1 ≤ ε⁻¹ ^ 2 * (ξ n t ω) ^ 2 := by
                rw [← sq_abs (ξ n t ω), ← mul_pow]; exact (one_le_pow₀ h1).trans_eq' (by simp)
              nlinarith [sq_nonneg (ξ n t ω), mul_le_mul_of_nonneg_left hxi4 (sq_nonneg ε⁻¹)]
            · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
                (Real.rpow_nonneg (hscale_pos n).le _)) (Even.pow_nonneg (by decide : Even 4) _)
        rw [← integral_indicator hs_meas]
        exact (integral_mono_ae (((hξ_mem n t ht1 htn').integrable_sq).indicator hs_meas)
          (integrable_const _) hpt).trans_eq (by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [sum_Icc_int_ite_eq_sum_Ico (fun i ↦ 16 * ε⁻¹ ^ 2 * (scale n) ^ (-4 : ℝ) * γβ i ^ 4),
      ← Finset.mul_sum]
    by_cases hn0 : n = 0
    · subst hn0; simp [Finset.Icc_eq_empty (by omega : ¬ N₁ ≤ 0)]
    · rw [show Finset.Ico N₁ n = Finset.Icc N₁ (n - 1) from by
        ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
      dsimp only [γβ]; ring
  have hclt := tendstoInDistribution_sum_Icc_of_uncondLindeberg hℱ_mono hℱ_le hξ_meas hξ_mem hξ_cond
    hV_prob hL hZ
  have hsum_eq : (fun (n : ℕ) ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) n, ξ n t ω) =
      fun n ω ↦ (scale n)⁻¹ * ∑ i ∈ Finset.Ico N₁ n, γβ i * stepNoise P ℱ X i ω := by
    ext n ω
    rw [show (fun t ↦ ξ n t ω) = fun t ↦ if t ≤ (N₁ : ℤ) then 0 else
        (fun i ↦ (scale n)⁻¹ * (γβ i * stepNoise P ℱ X i ω)) (t.toNat - 1) from
      funext fun t ↦ by dsimp [ξ]; split_ifs <;> [rfl; ring],
      sum_Icc_int_ite_eq_sum_Ico (fun i ↦ (scale n)⁻¹ * (γβ i * stepNoise P ℱ X i ω)),
      Finset.mul_sum]
  exact hsum_eq ▸ hclt

private lemma sa_remainder_tendstoInMeasure_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {G : ℕ → ℝ → ℝ} {G_inf : ℝ → ℝ} {b scale : ℕ → ℝ}
    {n₀ N₁ : ℕ} (hn₀ : 1 ≤ n₀) (hn₀N₁ : n₀ ≤ N₁) {yStar τ M κ : ℝ}
    (hyStar : yStar ∈ Ioo (-1 : ℝ) 1) (hτ : 0 < τ) (hM : 0 ≤ M) (hκ : 0 < κ) (hκτ : κ < τ)
    (hN₁τ : 2 * τ < (N₁ : ℝ) + 1)
    (hscale_pos : ∀ n, 0 < scale n) (hscale_top : Tendsto scale atTop atTop)
    (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) (hX_adapt : StronglyAdapted ℱ X)
    (hcond : ∀ n ≥ n₀, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n))
    (hG_diff : ∀ n ≥ n₀, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n)
    (hb_nn : ∀ n ≥ n₀, 0 ≤ b n)
    (hGinf_quad : ∀ y ∈ Icc (-1 : ℝ) 1, |G_inf y - y + τ * (y - yStar)| ≤ M * (y - yStar) ^ 2)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 yStar))
    (hb_lim1 : Tendsto (fun n ↦ (scale n)⁻¹ *
      ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1) * b i) atTop (𝓝 0))
    (hb_lim2 : Tendsto (fun n ↦ (scale n)⁻¹ * ∑ i ∈ Finset.Icc n₀ n,
      ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) atTop (𝓝 0))
    (hpow_lim1 : ∀ j ≥ n₀, Tendsto (fun n ↦ (scale n)⁻¹ *
      ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1)) atTop (𝓝 0))
    (hpow_lim2 : ∀ j ≥ n₀, Tendsto (fun n ↦ (scale n)⁻¹ * ∑ i ∈ Finset.Icc j n,
      ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |(scale n)⁻¹ *
      ((walkPosition X N₁ ω / (N₁ : ℝ) - yStar) + ∑ i ∈ Finset.Ico N₁ n,
        (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
          driftRem P ℱ X G G_inf yStar τ i ω)|}) atTop (𝓝 0) := by
  intro ε₀ hε₀
  rw [Metric.tendsto_nhds]; intro η hη
  let δ_loc := (τ - κ) / (M + 1)
  have hδ_pos : 0 < δ_loc := div_pos (by linarith) (by linarith)
  let J₀ := max N₁ (Nat.floor (4 * κ) + 1)
  obtain ⟨hA_meas, _, _, hA_compl⟩ := ae_good_tail_event_and_tendsto_compl hδ_pos hX_adapt hAS
  let A := fun j ↦ {ω | ∀ t, j ≤ t → |walkPosition X t ω / (t : ℝ) - yStar| ≤ δ_loc}
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hA_compl.eventually (gt_mem_nhds (half_pos hη)))
  let j := max J₀ K
  have hjJ : J₀ ≤ j := le_max_left J₀ K
  have hj_compl : P.real (A j)ᶜ < η / 2 := hK j (le_max_right J₀ K)
  have hN₁j : N₁ ≤ j := (le_max_left N₁ _).trans hjJ
  have hn₀j : n₀ ≤ j := hn₀N₁.trans hN₁j
  have h4κ : 4 * κ < (j : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (4 * κ)
    have : ((Nat.floor (4 * κ) + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (le_max_right N₁ (Nat.floor (4 * κ) + 1)).trans hjJ
    push_cast at this
    linarith
  obtain ⟨C_u, hCu_pos, hu_bnd⟩ := stoppedSqIntegral_closed_bound hn₀ hn₀j hyStar hM hκ hκτ h4κ
    hX_pm1 hX_adapt hcond hG_diff hb_nn hGinf_quad
  obtain ⟨c_lo, _, hlo_pos, _, hβ_bnd⟩ := stepContractionProd_two_sided_bound hτ hN₁τ
  let C_init := 2 + ∑ i ∈ Finset.Ico N₁ j, c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1) * (b i + 4 * M)
  let Z_rem : ℕ → Ω → ℝ := fun n ω ↦ M * c_lo⁻¹ * (scale n)⁻¹ * ∑ i ∈ Finset.Ico j n,
    ((i : ℝ) + 1) ^ (τ - 1) * (A j).indicator (fun ω' ↦ (walkPosition X i ω' / i - yStar) ^ 2) ω
  have hZ_int_tendsto : Tendsto (fun n ↦ ∫ ω, Z_rem n ω ∂P) atTop (𝓝 0) := by
    have hdom := ((hpow_lim1 j hn₀j).add (hpow_lim2 j hn₀j)).add hb_lim2
    rw [add_zero, add_zero] at hdom
    refine squeeze_zero (fun n ↦ integral_nonneg fun ω ↦
        mul_nonneg (mul_nonneg (mul_nonneg hM (inv_nonneg.mpr hlo_pos.le))
            (inv_nonneg.mpr (hscale_pos n).le))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _)))
      (fun n ↦ ?_) (by simpa using hdom.const_mul (M * c_lo⁻¹ * C_u))
    have hsum_int : ∫ ω, Z_rem n ω ∂P = M * c_lo⁻¹ * (scale n)⁻¹ * ∑ i ∈ Finset.Ico j n,
        ((i : ℝ) + 1) ^ (τ - 1) *
          ∫ ω, (A j).indicator (fun ω' ↦ (walkPosition X i ω' / i - yStar) ^ 2) ω ∂P := by
      dsimp [Z_rem]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
        (indicator_sub_yStar_sq_integrable hX_pm1 hX_adapt hyStar (hA_meas j) i).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    rw [hsum_int]
    have hsum_le : ∑ i ∈ Finset.Ico j n, ((i : ℝ) + 1) ^ (τ - 1) *
          ∫ ω, (A j).indicator (fun ω' ↦ (walkPosition X i ω' / i - yStar) ^ 2) ω ∂P ≤
        C_u * (∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
          ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) +
          ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) := by
      have hsub_u : ∀ i ∈ Finset.Ico j n, ((i : ℝ) + 1) ^ (τ - 1) *
            ∫ ω, (A j).indicator (fun ω' ↦ (walkPosition X i ω' / i - yStar) ^ 2) ω ∂P ≤
          C_u * (((i : ℝ) + 1) ^ (τ - 2 * κ - 1) + ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) +
            ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
              ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) := fun i hi ↦ by
        have hij := (Finset.mem_Ico.mp hi).1
        have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have hu_mono : ∫ ω, (A j).indicator (fun ω' ↦ (walkPosition X i ω' / i - yStar) ^ 2) ω ∂P ≤
            stoppedSqIntegral P X yStar δ_loc j i := by
          rw [stoppedSqIntegral_def]
          exact integral_mono
            (indicator_sub_yStar_sq_integrable (P := P) hX_pm1 hX_adapt hyStar (hA_meas j) i)
            (indicator_sub_yStar_sq_integrable (P := P) hX_pm1 hX_adapt hyStar
              (ℱ.le i _ (goodPrefixEvent_measurable hX_adapt yStar δ_loc j i)) i)
            (Set.indicator_le_indicator_of_subset
              (fun ω hω ↦ show ω ∈ goodPrefixEvent X yStar δ_loc j i from
                (goodPrefixEvent_def X yStar δ_loc j i).symm ▸ fun t hjt _ ↦ hω t hjt)
              fun _ ↦ sq_nonneg _)
        have hpow_comb : ((i : ℝ) + 1) ^ (τ - 1) * ((i : ℝ) + 1) ^ (-2 * κ) =
            ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) := by
          rw [← Real.rpow_add hi1, show τ - 1 + -2 * κ = τ - 2 * κ - 1 by ring]
        calc ((i : ℝ) + 1) ^ (τ - 1) * _
            ≤ ((i : ℝ) + 1) ^ (τ - 1) * stoppedSqIntegral P X yStar δ_loc j i :=
              mul_le_mul_of_nonneg_left hu_mono (Real.rpow_nonneg hi1.le _)
          _ ≤ ((i : ℝ) + 1) ^ (τ - 1) * (C_u * ((i : ℝ) + 1) ^ (-2 * κ) +
                C_u * ((i : ℝ) + 1) ^ (-2 * κ) *
                  ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) +
                C_u * ((i : ℝ) + 1) ^ (-2 * κ) *
                  ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) :=
              mul_le_mul_of_nonneg_left (hu_bnd i hij) (Real.rpow_nonneg hi1.le _)
          _ = _ := by
              calc ((i : ℝ) + 1) ^ (τ - 1) * _
                  = C_u * ((((i : ℝ) + 1) ^ (τ - 1) * ((i : ℝ) + 1) ^ (-2 * κ)) +
                    (((i : ℝ) + 1) ^ (τ - 1) * ((i : ℝ) + 1) ^ (-2 * κ)) *
                      ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) +
                    (((i : ℝ) + 1) ^ (τ - 1) * ((i : ℝ) + 1) ^ (-2 * κ)) *
                      ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) := by ring
                _ = _ := by rw [hpow_comb]
      refine (Finset.sum_le_sum hsub_u).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ i ∈ Finset.Ico j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) ≤
          ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)
          fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
      have hs2 : ∑ i ∈ Finset.Ico j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) ≤
          ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)
          fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      have hs3 : ∑ i ∈ Finset.Ico j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t ≤
          ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Icc.mpr
          ⟨hn₀j.trans (Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)
          fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (hb_nn t (Finset.mem_Icc.mp ht).1))
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs1 hs2) hs3) hCu_pos.le
    calc M * c_lo⁻¹ * (scale n)⁻¹ * _
        ≤ M * c_lo⁻¹ * (scale n)⁻¹ * (C_u * _) :=
          mul_le_mul_of_nonneg_left hsum_le
            (mul_nonneg (mul_nonneg hM (inv_nonneg.mpr hlo_pos.le))
              (inv_nonneg.mpr (hscale_pos n).le))
      _ = _ := by ring
  have h1_lim : Tendsto (fun n ↦ (scale n)⁻¹ * C_init) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hscale_top).mul_const C_init
  have h2_lim : Tendsto (fun n ↦ c_lo⁻¹ * ((scale n)⁻¹ *
      ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1) * b i)) atTop (𝓝 0) := by
    simpa using hb_lim1.const_mul c_lo⁻¹
  filter_upwards [eventually_ge_atTop j,
    h1_lim.eventually (gt_mem_nhds (by positivity : 0 < ε₀ / 3)),
    h2_lim.eventually (gt_mem_nhds (by positivity : 0 < ε₀ / 3)),
    hZ_int_tendsto.eventually (gt_mem_nhds (by positivity : 0 < (ε₀ / 3) * (η / 2)))]
    with n hn h1n h2n hZn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hZ_meas : P.real {ω | ε₀ / 3 ≤ Z_rem n ω} < η / 2 := by
    have hZ_int : Integrable (Z_rem n) P :=
      (integrable_finsetSum _ fun i _ ↦ (indicator_sub_yStar_sq_integrable hX_pm1 hX_adapt hyStar
        (hA_meas j) i).const_mul _).const_mul _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ by
      dsimp [Z_rem]
      exact mul_nonneg (mul_nonneg (mul_nonneg hM (inv_nonneg.mpr hlo_pos.le))
          (inv_nonneg.mpr (hscale_pos n).le))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _))) hZ_int (ε₀ / 3)
    exact lt_of_mul_lt_mul_left (hmarkov.trans_lt hZn) (by positivity : (0 : ℝ) ≤ ε₀ / 3)
  have hsub_ae : {ω | ε₀ ≤ |(scale n)⁻¹ * ((walkPosition X N₁ ω / (N₁ : ℝ) - yStar) +
      ∑ i ∈ Finset.Ico N₁ n, (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
        driftRem P ℱ X G G_inf yStar τ i ω)|} ≤ᵐ[P]
      (A j)ᶜ ∪ {ω | ε₀ / 3 ≤ Z_rem n ω} := by
    filter_upwards [ae_condExp_eq_G hcond] with ω hcondω hω
    by_contra hnot
    rw [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
    push Not at hnot
    have hωA := hnot.1
    have hγβ_le : ∀ i : ℕ, |((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i| ≤
        c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1) := fun i ↦ by
      have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hβ_pos := stepContractionProd_pos hN₁τ i
      have hinv : (stepContractionProd N₁ τ i)⁻¹ ≤ c_lo⁻¹ * ((i : ℝ) + 1) ^ τ :=
        ((inv_le_inv₀ hβ_pos (mul_pos hlo_pos (Real.rpow_pos_of_pos hi1 _))).mpr
          (hβ_bnd i).1).trans_eq (by rw [mul_inv, ← Real.rpow_neg hi1.le, neg_neg])
      rw [abs_of_nonneg (div_nonneg (by positivity) hβ_pos.le), div_eq_mul_inv]
      calc ((i : ℝ) + 1)⁻¹ * (stepContractionProd N₁ τ i)⁻¹
          ≤ ((i : ℝ) + 1)⁻¹ * (c_lo⁻¹ * ((i : ℝ) + 1) ^ τ) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = c_lo⁻¹ * (((i : ℝ) + 1) ^ τ * ((i : ℝ) + 1) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1) := by rw [← Real.rpow_add hi1, ← sub_eq_add_neg]
    have hdr_le : ∀ i ≥ n₀, |driftRem P ℱ X G G_inf yStar τ i ω| ≤
        b i + M * (walkPosition X i ω / (i : ℝ) - yStar) ^ 2 := fun i hi ↦ by
      rw [driftRem_apply, hcondω i hi, sub_self, zero_add]
      exact (abs_add_le _ _).trans (add_le_add (hG_diff i hi ω)
        (hGinf_quad _ (walkPosition_div_mem_Icc hX_pm1 (hn₀.trans hi) ω)))
    have hsplit : ∑ i ∈ Finset.Ico N₁ n,
          (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) * driftRem P ℱ X G G_inf yStar τ i ω =
        ∑ i ∈ Finset.Ico N₁ j, _ + ∑ i ∈ Finset.Ico j n, _ :=
      (Finset.sum_Ico_consecutive _ hN₁j hn).symm
    have hinit_le : |walkPosition X N₁ ω / (N₁ : ℝ) - yStar| +
        ∑ i ∈ Finset.Ico N₁ j, |(((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
          driftRem P ℱ X G G_inf yStar τ i ω| ≤ C_init := by
      refine add_le_add (walkPosition_div_sub_abs_le_two hX_pm1 hyStar N₁ ω)
        (Finset.sum_le_sum fun i hi ↦ ?_)
      have hin0 := hn₀N₁.trans (Finset.mem_Ico.mp hi).1
      rw [abs_mul]
      have h2 := walkPosition_div_sub_abs_le_two hX_pm1 hyStar i ω
      have hsq4 : (walkPosition X i ω / (i : ℝ) - yStar) ^ 2 ≤ 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq (by norm_num)
      exact mul_le_mul (hγβ_le i) ((hdr_le i hin0).trans (by nlinarith)) (abs_nonneg _)
        (by positivity)
    have htail_le : ∑ i ∈ Finset.Ico j n, |(((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
          driftRem P ℱ X G G_inf yStar τ i ω| ≤
        c_lo⁻¹ * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1) * b i +
        M * c_lo⁻¹ * ∑ i ∈ Finset.Ico j n, ((i : ℝ) + 1) ^ (τ - 1) *
          (A j).indicator (fun ω' ↦ (walkPosition X i ω' / i - yStar) ^ 2) ω := by
      have h1 : ∀ i ∈ Finset.Ico j n, |(((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
            driftRem P ℱ X G G_inf yStar τ i ω| ≤
          c_lo⁻¹ * (((i : ℝ) + 1) ^ (τ - 1) * b i) + M * c_lo⁻¹ * (((i : ℝ) + 1) ^ (τ - 1) *
            (A j).indicator (fun ω' ↦ (walkPosition X i ω' / i - yStar) ^ 2) ω) := fun i hi ↦ by
        have hin0 := hn₀j.trans (Finset.mem_Ico.mp hi).1
        rw [abs_mul, Set.indicator_of_mem hωA]
        exact (mul_le_mul (hγβ_le i) (hdr_le i hin0) (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlo_pos.le)) le_rfl
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Icc.mpr
        ⟨hn₀j.trans (Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)
        fun t ht _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1) _)
          (hb_nn t (Finset.mem_Icc.mp ht).1)
    have htot : |(scale n)⁻¹ * ((walkPosition X N₁ ω / (N₁ : ℝ) - yStar) +
        ∑ i ∈ Finset.Ico N₁ n, (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
          driftRem P ℱ X G G_inf yStar τ i ω)| ≤
        (scale n)⁻¹ * C_init + c_lo⁻¹ * ((scale n)⁻¹ * ∑ i ∈ Finset.Icc n₀ n,
          ((i : ℝ) + 1) ^ (τ - 1) * b i) + Z_rem n ω := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hscale_pos n)), hsplit]
      let f_rem : ℕ → ℝ := fun i ↦
        (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) * driftRem P ℱ X G G_inf yStar τ i ω
      have htri : |(walkPosition X N₁ ω / (N₁ : ℝ) - yStar) +
          (∑ i ∈ Finset.Ico N₁ j, f_rem i + ∑ i ∈ Finset.Ico j n, f_rem i)| ≤
          |walkPosition X N₁ ω / (N₁ : ℝ) - yStar| +
            ∑ i ∈ Finset.Ico N₁ j, |f_rem i| + ∑ i ∈ Finset.Ico j n, |f_rem i| := by
        linarith [abs_add_le (walkPosition X N₁ ω / (N₁ : ℝ) - yStar)
            (∑ i ∈ Finset.Ico N₁ j, f_rem i + ∑ i ∈ Finset.Ico j n, f_rem i),
          abs_add_le (∑ i ∈ Finset.Ico N₁ j, f_rem i) (∑ i ∈ Finset.Ico j n, f_rem i),
          Finset.abs_sum_le_sum_abs f_rem (Finset.Ico N₁ j),
          Finset.abs_sum_le_sum_abs f_rem (Finset.Ico j n)]
      have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hinit_le htail_le))
        (inv_nonneg.mpr (hscale_pos n).le)
      dsimp [Z_rem]; linarith
    have hZn_lt : Z_rem n ω < ε₀ / 3 := lt_of_not_ge hnot.2
    linarith [hω, h1n, h2n, hZn_lt, htot]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add hj_compl hZ_meas).trans_eq (add_halves η)))

private lemma sa_clt_core {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {G : ℕ → ℝ → ℝ} {G_inf : ℝ → ℝ}
    {b scale scale_target : ℕ → ℝ} {n₀ N₁ : ℕ} (hn₀ : 1 ≤ n₀) (hn₀N₁ : n₀ ≤ N₁)
    {yStar τ M κ c s_lim : ℝ} {v : ℝ≥0} (hyStar : yStar ∈ Ioo (-1 : ℝ) 1) (hτ : 0 < τ)
    (hM : 0 ≤ M) (hκ : 0 < κ) (hκτ : κ < τ) (hN₁τ : 2 * τ < (N₁ : ℝ) + 1)
    (hc_pos : 0 < c) (hs_pos : 0 < s_lim)
    (hc_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ τ * stepContractionProd N₁ τ n) atTop (𝓝 c))
    (hscale_pos : ∀ n, 0 < scale n) (hscale_top : Tendsto scale atTop atTop)
    (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) (hX_adapt : StronglyAdapted ℱ X)
    (hG_meas : ∀ n ≥ n₀, Measurable (G n))
    (hcond : ∀ n ≥ n₀, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n))
    (hG_diff : ∀ n ≥ n₀, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n)
    (hb_lim : Tendsto b atTop (𝓝 0)) (hb_nn : ∀ n ≥ n₀, 0 ≤ b n)
    (hGinf_contOn : ContinuousOn G_inf (Icc (-1) 1)) (hGinf_fix : G_inf yStar = yStar)
    (hGinf_quad : ∀ y ∈ Icc (-1 : ℝ) 1, |G_inf y - y + τ * (y - yStar)| ≤ M * (y - yStar) ^ 2)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 yStar))
    (hw_top : Tendsto (fun n ↦ ∑ i ∈ Finset.Icc N₁ n,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop atTop)
    (hscale2 : Tendsto (fun n ↦ (scale n) ^ (-2 : ℝ) * ∑ i ∈ Finset.Icc N₁ (n - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop (𝓝 s_lim))
    (hscale4 : Tendsto (fun n ↦ (scale n) ^ (-4 : ℝ) * ∑ i ∈ Finset.Icc N₁ (n - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 4) atTop (𝓝 0))
    (hb_lim1 : Tendsto (fun n ↦ (scale n)⁻¹ *
      ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1) * b i) atTop (𝓝 0))
    (hb_lim2 : Tendsto (fun n ↦ (scale n)⁻¹ * ∑ i ∈ Finset.Icc n₀ n,
      ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) atTop (𝓝 0))
    (hpow_lim1 : ∀ j ≥ n₀, Tendsto (fun n ↦ (scale n)⁻¹ *
      ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1)) atTop (𝓝 0))
    (hpow_lim2 : ∀ j ≥ n₀, Tendsto (fun n ↦ (scale n)⁻¹ * ∑ i ∈ Finset.Icc j n,
      ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) atTop (𝓝 0))
    (htarget_eq : ∀ᶠ n in atTop, (scale n)⁻¹ * ((n : ℝ) ^ τ / c) = scale_target n)
    (hv : (v : ℝ) = s_lim * (1 - yStar ^ 2)) {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ scale_target n * (walkPosition X n ω / n - yStar))
      atTop Z (fun _ ↦ P) P' := by
  have hGinf_cont : ContinuousAt G_inf yStar :=
    hGinf_contOn.continuousAt (Icc_mem_nhds hyStar.1 hyStar.2)
  have hmart := clt_martingale_part hn₀ hn₀N₁ hτ hN₁τ hs_pos hscale_pos hX_pm1 hX_adapt hcond
    hG_diff hb_lim hGinf_cont hGinf_fix hAS hw_top hscale2 hscale4 hv hZ
  have hrem := sa_remainder_tendstoInMeasure_zero hn₀ hn₀N₁ hyStar hτ hM hκ hκτ hN₁τ hscale_pos
    hscale_top hX_pm1 hX_adapt hcond hG_diff hb_nn hGinf_quad hAS hb_lim1 hb_lim2 hpow_lim1
    hpow_lim2
  let W_rem : ℕ → Ω → ℝ := fun n ω ↦ (scale n)⁻¹ *
    ((walkPosition X N₁ ω / (N₁ : ℝ) - yStar) + ∑ i ∈ Finset.Ico N₁ n,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) * driftRem P ℱ X G G_inf yStar τ i ω)
  let D : ℕ → Ω → ℝ := fun n _ ↦ c / ((n : ℝ) ^ τ * stepContractionProd N₁ τ (n - 1))
  have hW_meas : ∀ n, AEMeasurable (W_rem n) P := fun n ↦ by
    have hY_sm : ∀ k, StronglyMeasurable (fun ω ↦ walkPosition X k ω / (k : ℝ)) := fun k ↦
      StronglyMeasurable.mono (walkPosition_div_stronglyAdapted hX_adapt k) (ℱ.le k)
    let clamp : ℝ → ℝ := fun y ↦ max (-1) (min 1 y)
    have hclamp_cont : Continuous (fun y ↦ G_inf (clamp y)) :=
      hGinf_contOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun y ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hr_sm : ∀ i ∈ Finset.Ico N₁ n,
        StronglyMeasurable (driftRem P ℱ X G G_inf yStar τ i) := fun i hi ↦ by
      have hi_n0 : n₀ ≤ i := hn₀N₁.trans (Finset.mem_Ico.mp hi).1
      have hi1 : 1 ≤ i := hn₀.trans hi_n0
      have hce_sm : StronglyMeasurable P[X (i + 1) | ℱ i] :=
        stronglyMeasurable_condExp.mono (ℱ.le i)
      have hGi_sm : StronglyMeasurable (fun ω ↦ G i (walkPosition X i ω / i)) :=
        ((hG_meas i hi_n0).comp (hY_sm i).measurable).stronglyMeasurable
      have hGinf_sm : StronglyMeasurable (fun ω ↦ G_inf (walkPosition X i ω / i)) := by
        have heq : (fun ω ↦ G_inf (walkPosition X i ω / i)) =
            fun ω ↦ G_inf (clamp (walkPosition X i ω / i)) := funext fun ω ↦ by
          have hm := walkPosition_div_mem_Icc hX_pm1 hi1 ω
          dsimp [clamp]; rw [min_eq_right hm.2, max_eq_right hm.1]
        rw [heq]
        exact hclamp_cont.comp_stronglyMeasurable (hY_sm i)
      have hlin_sm : StronglyMeasurable (fun ω ↦ τ * (walkPosition X i ω / i - yStar)) :=
        ((hY_sm i).sub stronglyMeasurable_const).const_mul τ
      rw [funext (driftRem_apply P ℱ X G G_inf yStar τ i)]
      exact ((hce_sm.sub hGi_sm).add (hGi_sm.sub hGinf_sm)).add
        ((hGinf_sm.sub (hY_sm i)).add hlin_sm)
    have hsum_sm : StronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.Ico N₁ n,
        (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) * driftRem P ℱ X G G_inf yStar τ i ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ (hr_sm i hi).const_mul _
    exact (((((hY_sm N₁).sub stronglyMeasurable_const).add hsum_sm).const_mul
      (scale n)⁻¹)).aemeasurable
  have hD_lim : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) ^ τ * stepContractionProd N₁ τ (n - 1)))
      atTop (𝓝 1) := by
    have hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * stepContractionProd N₁ τ (n - 1)) atTop (𝓝 c) :=
      (hc_lim.comp (tendsto_sub_atTop_nat 1)).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
        simp only [Function.comp_def]
        rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) from by exact_mod_cast Nat.sub_add_cancel hn])
    have hdiv := (tendsto_const_nhds (x := c)).div hβ hc_pos.ne'
    rwa [div_self hc_pos.ne'] at hdiv
  have hD_prob : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |D n ω - 1|}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_const_nhds.congr' ((hD_lim.eventually (Metric.ball_mem_nhds 1 hε)).mono
      fun n hn ↦ by
        have hemp : {ω : Ω | ε ≤ |D n ω - 1|} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact Real.dist_eq (D n ω) 1 ▸ hn
        dsimp only; rw [hemp, measureReal_empty])
  have hadd := hmart.add_of_tendstoInMeasure_zero hW_meas
    (by simpa only [Real.norm_eq_abs] using hrem)
  have hslut := hadd.div_of_tendsto_measure_abs_sub_ge (s := D) one_ne_zero
    (fun _ ↦ aemeasurable_const) hD_prob
  rw [show (fun ω' ↦ Z ω' / (1 : ℝ)) = Z from funext fun _ ↦ div_one _] at hslut
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hslut (fun n ↦ ?_) fun ε hε ↦ ?_
  · exact ((StronglyMeasurable.mono
      ((walkPosition_div_stronglyAdapted hX_adapt n).sub stronglyMeasurable_const)
      (ℱ.le n)).const_mul _).aemeasurable
  · refine tendsto_const_nhds.congr' ((htarget_eq.and (eventually_ge_atTop (max N₁ 1))).mono
      fun n ⟨htn, hn⟩ ↦ ?_)
    have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
    have hN₁n : N₁ ≤ n := (le_max_left N₁ 1).trans hn
    have hβ_ne : stepContractionProd N₁ τ (n - 1) ≠ 0 := (stepContractionProd_pos hN₁τ (n - 1)).ne'
    have hnτ_ne : (n : ℝ) ^ τ ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) τ).ne'
    have hemp : {ω : Ω | ε ≤ dist (scale_target n * (walkPosition X n ω / n - yStar))
        (((scale n)⁻¹ * ∑ i ∈ Finset.Ico N₁ n, (((i : ℝ) + 1)⁻¹ /
          stepContractionProd N₁ τ i) * stepNoise P ℱ X i ω + W_rem n ω) / D n ω)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hid : ((scale n)⁻¹ * ∑ i ∈ Finset.Ico N₁ n, (((i : ℝ) + 1)⁻¹ /
            stepContractionProd N₁ τ i) * stepNoise P ℱ X i ω + W_rem n ω) /
          D n ω = scale_target n * (walkPosition X n ω / n - yStar) := by
        dsimp [W_rem, D]
        have hY := walkPosition_div_sub_iterated_eq P ℱ X G G_inf yStar τ (hn₀.trans hn₀N₁) hN₁τ
          hN₁n ω
        rw [hY, ← htn]
        field_simp [hβ_ne, hnτ_ne, hc_pos.ne']
        ring
      rw [hid, dist_self]; exact not_le_of_gt hε
    change 0 = P.real {ω : Ω | ε ≤ dist (scale_target n * (walkPosition X n ω / n - yStar))
      (((scale n)⁻¹ * ∑ i ∈ Finset.Ico N₁ n, (((i : ℝ) + 1)⁻¹ /
        stepContractionProd N₁ τ i) * stepNoise P ℱ X i ω + W_rem n ω) / D n ω)}
    rw [hemp, measureReal_empty]

end CLTEngine

/-! ### Main Distributional Limit Theorems (`τ = 1/2` and `τ > 1/2`) -/

/-- Critical-regime central limit theorem (`τ = 1/2`): `√(n / log n) * (S_n / n - y*)`
converges in distribution to `N(0, 1 - y*^2)`. -/
theorem sa_clt_of_eq_half {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {G : ℕ → ℝ → ℝ} {G_inf : ℝ → ℝ} {b : ℕ → ℝ}
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {yStar τ M : ℝ} (hyStar : yStar ∈ Ioo (-1 : ℝ) 1) (_hτ : 0 < τ)
    (hM : 0 ≤ M) (_hX_zero : ∀ ω, X 0 ω = 0)
    (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) (hX_adapt : StronglyAdapted ℱ X)
    (hG_meas : ∀ n ≥ n₀, Measurable (G n))
    (hcond : ∀ n ≥ n₀, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n))
    (hG_diff : ∀ n ≥ n₀, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n)
    (hb_lim : Tendsto b atTop (𝓝 0)) (hb_decay : DriftBiasDecay n₀ τ b)
    (hGinf_contOn : ContinuousOn G_inf (Icc (-1) 1)) (hGinf_fix : G_inf yStar = yStar)
    (hGinf_quad : ∀ y ∈ Icc (-1 : ℝ) 1, |G_inf y - y + τ * (y - yStar)| ≤ M * (y - yStar) ^ 2)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 yStar))
    (hτ_eq : τ = 1 / 2) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨1 - yStar ^ 2, by nlinarith [hyStar.1, hyStar.2]⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - yStar))
      atTop Z (fun _ ↦ P) P' := by
  subst hτ_eq; rw [driftBiasDecay_def] at hb_decay
  obtain ⟨hb_nn, _, hhalf_decay, _⟩ := hb_decay
  obtain ⟨hb_d1, κ, hκ1, hκ2, hb_d2⟩ := hhalf_decay rfl
  let N₁ := max n₀ (Nat.floor (2 * (1 / 2 : ℝ)) + 1)
  have hN₁ : 1 ≤ N₁ := hn₀.trans (le_max_left _ _)
  have hn₀N₁ : n₀ ≤ N₁ := le_max_left _ _
  have hN₁τ : 2 * (1 / 2 : ℝ) < (N₁ : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (2 * (1 / 2 : ℝ))
    have : ((Nat.floor (2 * (1 / 2 : ℝ)) + 1 : ℕ) : ℝ) ≤ (N₁ : ℝ) := by
      exact_mod_cast le_max_right _ _
    push_cast at this
    linarith
  obtain ⟨c, hc_pos, hc_lim⟩ := tendsto_stepContractionProd_mul_rpow (by norm_num) hN₁τ
  obtain ⟨c_lo, _, hlo_pos, _, hβ_bnd⟩ :=
    stepContractionProd_two_sided_bound (by norm_num : (0 : ℝ) < 1 / 2) hN₁τ
  let scale : ℕ → ℝ := fun n ↦ if n ≤ 2 then 1 else c⁻¹ * Real.sqrt (Real.log n)
  have hscale_pos : ∀ n, 0 < scale n := fun n ↦ by
    dsimp [scale]; split_ifs with h
    · norm_num
    · exact mul_pos (inv_pos.mpr hc_pos)
        (Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n))))
  have hscale_top : Tendsto scale atTop atTop :=
    (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc_pos)
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop))).congr'
      ((eventually_ge_atTop 3).mono fun n hn ↦ by dsimp [scale]; split_ifs <;> [omega; rfl])
  have hw_log := tendsto_inv_log_mul_sum_stepContractionRatio_sq hN₁ hc_pos hc_lim
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hw_top : Tendsto (fun n ↦ ∑ i ∈ Finset.Icc N₁ n,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i) ^ 2) atTop atTop := by
    have hmul := hlog_top.atTop_mul_pos (by positivity : 0 < c⁻¹ ^ 2) hw_log
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hl : Real.log ((n : ℝ) + 1) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
    simp only [div_pow, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  have hscale2 : Tendsto (fun n ↦ (scale n) ^ (-2 : ℝ) * ∑ i ∈ Finset.Icc N₁ (n - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i) ^ 2) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n ↦ c ^ 2 * ((Real.log ((n - 1 : ℕ) + 1))⁻¹ *
        ∑ i ∈ Finset.Icc N₁ (n - 1), (((i : ℝ) + 1)⁻¹) ^ 2 /
          (stepContractionProd N₁ (1 / 2) i) ^ 2)) atTop (𝓝 (c ^ 2 * c⁻¹ ^ 2)) :=
      (hw_log.comp (tendsto_sub_atTop_nat 1)).const_mul (c ^ 2)
    rw [← mul_pow, mul_inv_cancel₀ hc_pos.ne', one_pow] at hlim
    refine hlim.congr' ((eventually_ge_atTop 3).mono fun n hn ↦ ?_)
    have hsc_eq : scale n = c⁻¹ * Real.sqrt (Real.log n) := by
      dsimp [scale]; split_ifs <;> [omega; rfl]
    have hlog_nn : 0 ≤ Real.log n :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    have hpow2 : (scale n) ^ (-2 : ℝ) = c ^ 2 * (Real.log n)⁻¹ := by
      rw [hsc_eq, Real.rpow_neg (by positivity), Real.rpow_two, mul_pow, Real.sq_sqrt hlog_nn,
        inv_pow, mul_inv, inv_inv]
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
    dsimp only [Function.comp_def]; rw [hpow2, hcast]; simp only [div_pow, mul_assoc]
  have hcoeff_bnd : ∀ i : ℕ, |((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i| ≤
      c_lo⁻¹ * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := fun i ↦ by
    have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hβ_pos := stepContractionProd_pos hN₁τ i
    have hinv : (stepContractionProd N₁ (1 / 2) i)⁻¹ ≤ c_lo⁻¹ * ((i : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      ((inv_le_inv₀ hβ_pos (mul_pos hlo_pos (Real.rpow_pos_of_pos hi1 _))).mpr
        (hβ_bnd i).1).trans_eq (by rw [mul_inv, ← Real.rpow_neg hi1.le, neg_neg])
    rw [abs_of_nonneg (div_nonneg (by positivity) hβ_pos.le), div_eq_mul_inv]
    calc ((i : ℝ) + 1)⁻¹ * (stepContractionProd N₁ (1 / 2) i)⁻¹
        ≤ ((i : ℝ) + 1)⁻¹ * (c_lo⁻¹ * ((i : ℝ) + 1) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = c_lo⁻¹ * (((i : ℝ) + 1) ^ (1 / 2 : ℝ) * ((i : ℝ) + 1) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = c_lo⁻¹ * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hi1]; norm_num
  have hscale4 : Tendsto (fun n ↦ (scale n) ^ (-4 : ℝ) * ∑ i ∈ Finset.Icc N₁ (n - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i) ^ 4) atTop (𝓝 0) := by
    let S₄ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-2 : ℝ)
    have hS₄ : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-2 : ℝ)) :=
      summable_one_add_rpow_of_lt_neg_one (by norm_num)
    have hsc4 : Tendsto (fun n ↦ (scale n) ^ (-4 : ℝ) * (c_lo⁻¹ ^ 4 * S₄)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ((scale n)⁻¹) ^ 4) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hscale_top).pow 4
      have h2 : Tendsto (fun n ↦ ((scale n)⁻¹) ^ 4 * (c_lo⁻¹ ^ 4 * S₄)) atTop (𝓝 0) := by
        simpa only [zero_mul] using h1.mul_const (c_lo⁻¹ ^ 4 * S₄)
      refine h2.congr fun n ↦ ?_
      rw [Real.rpow_neg (hscale_pos n).le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, inv_pow]
    refine squeeze_zero (fun n ↦ mul_nonneg (Real.rpow_nonneg (hscale_pos n).le _)
      (Finset.sum_nonneg fun _ _ ↦ Even.pow_nonneg (by decide : Even 4) _))
      (fun n ↦ ?_) hsc4
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hscale_pos n).le _)
    calc ∑ i ∈ Finset.Icc N₁ (n - 1),
          (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i) ^ 4
        ≤ c_lo⁻¹ ^ 4 * ∑ i ∈ Finset.Icc N₁ (n - 1), ((i : ℝ) + 1) ^ (-2 : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
          have h4 : (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i) ^ 4 ≤
              (c_lo⁻¹ * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 4 := by
            have h := pow_le_pow_left₀ (abs_nonneg _) (hcoeff_bnd i) 4
            rwa [show |((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i| ^ 4 =
              (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i) ^ 4 by
              rw [abs_of_nonneg (div_nonneg (by positivity) (stepContractionProd_pos hN₁τ i).le)]]
              at h
          have hpow : (((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 4 = ((i : ℝ) + 1) ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hi1.le]; norm_num
          exact h4.trans_eq (by rw [mul_pow, hpow])
      _ ≤ c_lo⁻¹ ^ 4 * S₄ :=
          mul_le_mul_of_nonneg_left (hS₄.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
            (by positivity)
  have hsc_inv_bnd : ∀ n ≥ 3,
      (scale n)⁻¹ ≤ (c * Real.sqrt 2) * (Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) := by
    intro n hn
    have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_n1 : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hsq_le : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq_le
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hsqrt_le : (Real.sqrt (Real.log (n : ℝ)))⁻¹ ≤
        Real.sqrt 2 * (Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) := by
      have hdiv : (Real.log (n : ℝ))⁻¹ ≤ 2 * (Real.log ((n : ℝ) + 1))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hlog_n1, inv_mul_le_iff₀ hlog_n]
        linarith
      rw [← Real.sqrt_inv, Real.rpow_neg hlog_n1.le, ← Real.sqrt_eq_rpow]
      calc Real.sqrt ((Real.log (n : ℝ))⁻¹) ≤ Real.sqrt (2 * (Real.log ((n : ℝ) + 1))⁻¹) :=
            Real.sqrt_le_sqrt hdiv
        _ = Real.sqrt 2 * (Real.sqrt (Real.log ((n : ℝ) + 1)))⁻¹ := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv]
    have hsc_eq : (scale n)⁻¹ = c * (Real.sqrt (Real.log n))⁻¹ := by
      have hs : scale n = c⁻¹ * Real.sqrt (Real.log n) := by
        dsimp [scale]; split_ifs <;> [omega; rfl]
      rw [hs, mul_inv, inv_inv]
    rw [hsc_eq]
    calc c * (Real.sqrt (Real.log n))⁻¹ ≤ c * (Real.sqrt 2 * (Real.log ((n : ℝ) + 1)) ^
          (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hsqrt_le hc_pos.le
      _ = (c * Real.sqrt 2) * (Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) := by ring
  have hb_lim1 : Tendsto (fun n ↦ (scale n)⁻¹ *
      ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 1) * b i) atTop (𝓝 0) := by
    rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num]
    have hlim_g : Tendsto (fun n : ℕ ↦ (c * Real.sqrt 2) *
        ((Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * b i)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hb_d1.const_mul (c * Real.sqrt 2)
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        mul_nonneg (inv_nonneg.mpr (hscale_pos n).le)
          (Finset.sum_nonneg fun i hi ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (hb_nn i (Finset.mem_Icc.mp hi).1)))
      ((eventually_ge_atTop 3).mono fun n hn ↦ ?_) hlim_g
    have hnn := Finset.sum_nonneg fun i (hi : i ∈ Finset.Icc n₀ n) ↦
      mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) (-(1 / 2 : ℝ)))
        (hb_nn i (Finset.mem_Icc.mp hi).1)
    exact (mul_le_mul_of_nonneg_right (hsc_inv_bnd n hn) hnn).trans_eq (by ring)
  have hb_lim2 : Tendsto (fun n ↦ (scale n)⁻¹ * ∑ i ∈ Finset.Icc n₀ n,
      ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) atTop (𝓝 0) := by
    rw [show ((1 / 2 : ℝ) - 2 * κ - 1) = -(1 / 2 : ℝ) - 2 * κ by ring]
    have hlim_g : Tendsto (fun n : ℕ ↦ (c * Real.sqrt 2) *
        ((Real.log ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc n₀ n,
          ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hb_d2.const_mul (c * Real.sqrt 2)
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        mul_nonneg (inv_nonneg.mpr (hscale_pos n).le)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (hb_nn t (Finset.mem_Icc.mp ht).1))))
      ((eventually_ge_atTop 3).mono fun n hn ↦ ?_) hlim_g
    have hnn : 0 ≤ ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) *
        ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t :=
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun t ht ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _) (hb_nn t (Finset.mem_Icc.mp ht).1))
    exact (mul_le_mul_of_nonneg_right (hsc_inv_bnd n hn) hnn).trans_eq (by ring)
  let S_p1 := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ)
  have hS_p1 : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ)) :=
    summable_one_add_rpow_of_lt_neg_one (by linarith)
  have hpow_lim1 : ∀ j ≥ n₀, Tendsto (fun n ↦ (scale n)⁻¹ *
      ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1)) atTop (𝓝 0) :=
    fun j _ ↦ squeeze_zero (fun n ↦ mul_nonneg (inv_nonneg.mpr (hscale_pos n).le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
      (fun n ↦ mul_le_mul_of_nonneg_left
        ((hS_p1.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _).trans_eq' (by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ring))
        (inv_nonneg.mpr (hscale_pos n).le))
      (zero_mul S_p1 ▸ (tendsto_inv_atTop_zero.comp hscale_top).mul_const S_p1)
  let S_p2 := ∑' t : ℕ, ((t : ℝ) + 1) ^ (2 * κ - 2)
  have hS_p2 : Summable (fun t : ℕ ↦ ((t : ℝ) + 1) ^ (2 * κ - 2)) :=
    summable_one_add_rpow_of_lt_neg_one (by linarith)
  have hS_p2_nn : 0 ≤ S_p2 := tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hpow_lim2 : ∀ j ≥ n₀, Tendsto (fun n ↦ (scale n)⁻¹ * ∑ i ∈ Finset.Icc j n,
      ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) atTop (𝓝 0) := fun j _ ↦
    squeeze_zero (fun n ↦ mul_nonneg (inv_nonneg.mpr (hscale_pos n).le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)))
      (fun n ↦ mul_le_mul_of_nonneg_left (calc
        ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)
          ≤ ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ) * S_p2 :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [show ((1 / 2 : ℝ) - 2 * κ - 1) = -(1 / 2 : ℝ) - 2 * κ by ring]
                exact mul_le_mul_of_nonneg_left
                  (hS_p2.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
                  (Real.rpow_nonneg (by positivity) _)
        _ = (∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 2 * κ)) * S_p2 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ S_p1 * S_p2 := mul_le_mul_of_nonneg_right
            (hS_p1.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _) hS_p2_nn)
        (inv_nonneg.mpr (hscale_pos n).le))
      (zero_mul (S_p1 * S_p2) ▸ (tendsto_inv_atTop_zero.comp hscale_top).mul_const (S_p1 * S_p2))
  have htarget_eq : ∀ᶠ n in atTop,
      (scale n)⁻¹ * ((n : ℝ) ^ (1 / 2 : ℝ) / c) = Real.sqrt ((n : ℝ) / Real.log n) :=
    (eventually_ge_atTop 3).mono fun n hn ↦ by
      have hsc_eq : (scale n)⁻¹ = c * (Real.sqrt (Real.log n))⁻¹ := by
        have hs : scale n = c⁻¹ * Real.sqrt (Real.log n) := by
          dsimp [scale]; split_ifs <;> [omega; rfl]
        rw [hs, mul_inv, inv_inv]
      rw [hsc_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div (Nat.cast_nonneg n), div_eq_mul_inv]
      field_simp [hc_pos.ne']
  exact sa_clt_core (v := ⟨1 - yStar ^ 2, by nlinarith [hyStar.1, hyStar.2]⟩)
    hn₀ hn₀N₁ hyStar (by norm_num) hM (by linarith : (0 : ℝ) < κ) hκ2 hN₁τ hc_pos
    one_pos hc_lim hscale_pos hscale_top hX_pm1 hX_adapt hG_meas hcond hG_diff hb_lim hb_nn
    hGinf_contOn hGinf_fix hGinf_quad hAS hw_top hscale2 hscale4 hb_lim1 hb_lim2 hpow_lim1 hpow_lim2
    htarget_eq (by change 1 - yStar ^ 2 = 1 * (1 - yStar ^ 2); ring) hZ

/-- Supercritical-regime central limit theorem (`τ > 1/2`): `√n * (S_n / n - y*)` converges in
distribution to `N(0, (1 - y*^2) / (2τ - 1))`. -/
theorem sa_clt_of_gt_half {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {G : ℕ → ℝ → ℝ} {G_inf : ℝ → ℝ} {b : ℕ → ℝ}
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {yStar τ M : ℝ} (hyStar : yStar ∈ Ioo (-1 : ℝ) 1) (hτ : 0 < τ)
    (hM : 0 ≤ M) (_hX_zero : ∀ ω, X 0 ω = 0)
    (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) (hX_adapt : StronglyAdapted ℱ X)
    (hG_meas : ∀ n ≥ n₀, Measurable (G n))
    (hcond : ∀ n ≥ n₀, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n))
    (hG_diff : ∀ n ≥ n₀, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n)
    (hb_lim : Tendsto b atTop (𝓝 0)) (hb_decay : DriftBiasDecay n₀ τ b)
    (hGinf_contOn : ContinuousOn G_inf (Icc (-1) 1)) (hGinf_fix : G_inf yStar = yStar)
    (hGinf_quad : ∀ y ∈ Icc (-1 : ℝ) 1, |G_inf y - y + τ * (y - yStar)| ≤ M * (y - yStar) ^ 2)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 yStar))
    (hτ_gt : 1 / 2 < τ) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨(1 - yStar ^ 2) / (2 * τ - 1),
      div_nonneg (by nlinarith [hyStar.1, hyStar.2]) (by linarith)⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - yStar))
      atTop Z (fun _ ↦ P) P' := by
  rw [driftBiasDecay_def] at hb_decay
  obtain ⟨hb_nn, _, _, hgt_decay⟩ := hb_decay
  obtain ⟨hb_d1, κ, hκ1, hκ2, hb_d2⟩ := hgt_decay hτ_gt
  let N₁ := max n₀ (Nat.floor (2 * τ) + 1)
  have hn₀N₁ : n₀ ≤ N₁ := le_max_left _ _
  have hN₁τ : 2 * τ < (N₁ : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (2 * τ)
    have : ((Nat.floor (2 * τ) + 1 : ℕ) : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast le_max_right _ _
    push_cast at this
    linarith
  obtain ⟨c, hc_pos, hc_lim⟩ := tendsto_stepContractionProd_mul_rpow hτ hN₁τ
  obtain ⟨c_lo, _, hlo_pos, _, hβ_bnd⟩ := stepContractionProd_two_sided_bound hτ hN₁τ
  let scale : ℕ → ℝ := fun n ↦ if n = 0 then 1 else c⁻¹ * (n : ℝ) ^ (τ - 1 / 2)
  have hscale_pos : ∀ n, 0 < scale n := fun n ↦ by
    dsimp [scale]; split_ifs with h
    · norm_num
    · exact mul_pos (inv_pos.mpr hc_pos)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) _)
  have hscale_top : Tendsto scale atTop atTop :=
    (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc_pos)
      ((tendsto_rpow_atTop (by linarith : 0 < τ - 1 / 2)).comp
        tendsto_natCast_atTop_atTop)).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by dsimp [scale]; split_ifs <;> [omega; rfl])
  have hw_rpow := tendsto_rpow_mul_sum_stepContractionRatio_sq hτ_gt hN₁τ hc_pos hc_lim
  have hs_pos : 0 < (2 * τ - 1)⁻¹ := inv_pos.mpr (by linarith)
  have hw_top : Tendsto (fun n ↦ ∑ i ∈ Finset.Icc N₁ n,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop atTop := by
    have hrpow_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (2 * τ - 1)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 2 * τ - 1)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hmul := hrpow_top.atTop_mul_pos (div_pos (by positivity : 0 < c⁻¹ ^ 2) (by linarith))
      hw_rpow
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [div_pow]
    calc ((n : ℝ) + 1) ^ (2 * τ - 1) * (((n : ℝ) + 1) ^ (1 - 2 * τ) *
          ∑ i ∈ Finset.Icc N₁ n, (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ i) ^ 2)
        = (((n : ℝ) + 1) ^ (2 * τ - 1) * ((n : ℝ) + 1) ^ (1 - 2 * τ)) *
            ∑ i ∈ Finset.Icc N₁ n, (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ i) ^ 2 := by
          ring
      _ = _ := by
          rw [← Real.rpow_add hn1, show (2 * τ - 1) + (1 - 2 * τ) = 0 by ring, Real.rpow_zero,
            one_mul]
  have hscale2 : Tendsto (fun n ↦ (scale n) ^ (-2 : ℝ) * ∑ i ∈ Finset.Icc N₁ (n - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop (𝓝 ((2 * τ - 1)⁻¹)) := by
    have hlim : Tendsto (fun n ↦ c ^ 2 * ((((n - 1 : ℕ) : ℝ) + 1) ^ (1 - 2 * τ) *
        ∑ i ∈ Finset.Icc N₁ (n - 1), (((i : ℝ) + 1)⁻¹) ^ 2 /
          (stepContractionProd N₁ τ i) ^ 2)) atTop (𝓝 (c ^ 2 * (c⁻¹ ^ 2 / (2 * τ - 1)))) :=
      (hw_rpow.comp (tendsto_sub_atTop_nat 1)).const_mul (c ^ 2)
    have hlim_eq : c ^ 2 * (c⁻¹ ^ 2 / (2 * τ - 1)) = (2 * τ - 1)⁻¹ := by
      field_simp [hc_pos.ne']
    rw [hlim_eq] at hlim
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsc_eq : scale n = c⁻¹ * (n : ℝ) ^ (τ - 1 / 2) := by
      dsimp [scale]; split_ifs <;> [omega; rfl]
    have hpow2 : (scale n) ^ (-2 : ℝ) = c ^ 2 * (n : ℝ) ^ (1 - 2 * τ) := by
      rw [hsc_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, Real.rpow_neg (by positivity), Real.rpow_two, inv_pow,
        inv_inv]
      congr 2; ring
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    dsimp only [Function.comp_def]; rw [hpow2, hcast]; simp only [div_pow, mul_assoc]
  have hsc_inv_bnd : ∀ n ≥ 1,
      (scale n)⁻¹ ≤ (c * (2 : ℝ) ^ (τ - 1 / 2)) * ((n : ℝ) + 1) ^ (1 / 2 - τ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h12 : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpow : (n : ℝ) ^ (1 / 2 - τ) ≤ (2 : ℝ) ^ (τ - 1 / 2) * ((n : ℝ) + 1) ^ (1 / 2 - τ) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h12 (by linarith)).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show -(1 / 2 - τ) = τ - 1 / 2 by ring, mul_comm]
    have hsc_eq : (scale n)⁻¹ = c * (n : ℝ) ^ (1 / 2 - τ) := by
      have hs : scale n = c⁻¹ * (n : ℝ) ^ (τ - 1 / 2) := by
        dsimp [scale]; split_ifs <;> [omega; rfl]
      rw [hs, mul_inv, inv_inv, ← Real.rpow_neg hn_pos.le]
      congr 2; ring
    rw [hsc_eq]
    calc c * (n : ℝ) ^ (1 / 2 - τ) ≤ c * ((2 : ℝ) ^ (τ - 1 / 2) * ((n : ℝ) + 1) ^ (1 / 2 - τ)) :=
          mul_le_mul_of_nonneg_left hpow hc_pos.le
      _ = _ := by ring
  have hscale4 : Tendsto (fun n ↦ (scale n) ^ (-4 : ℝ) * ∑ i ∈ Finset.Icc N₁ (n - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 4) atTop (𝓝 0) := by
    have hlim_a := tendsto_rpow_mul_sum_Icc_rpow_zero_of_gt (n₀ := N₁) (β := 2 - 4 * τ)
      (α := 4 * τ - 4) (by linarith) (by linarith)
    have hlim := hlim_a.const_mul (c_lo⁻¹ ^ 4 * c ^ 4 * (2 : ℝ) ^ (4 * τ - 2))
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        mul_nonneg (Real.rpow_nonneg (hscale_pos n).le _)
          (Finset.sum_nonneg fun _ _ ↦ Even.pow_nonneg (by decide : Even 4) _))
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hlim
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsc_eq : scale n = c⁻¹ * (n : ℝ) ^ (τ - 1 / 2) := by
      dsimp [scale]; split_ifs <;> [omega; rfl]
    have hsc4 : (scale n) ^ (-4 : ℝ) = c ^ 4 * (n : ℝ) ^ (2 - 4 * τ) := by
      rw [hsc_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, Real.rpow_neg (by positivity),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow, inv_inv]
      congr 2; ring
    have hn4 : (n : ℝ) ^ (2 - 4 * τ) ≤ (2 : ℝ) ^ (4 * τ - 2) * ((n : ℝ) + 1) ^ (2 - 4 * τ) := by
      have h12 : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h12 (by linarith)).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm]
      congr 2; ring
    have hsum4 : ∑ i ∈ Finset.Icc N₁ (n - 1),
        (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 4 ≤
        c_lo⁻¹ ^ 4 * ∑ i ∈ Finset.Icc N₁ n, ((i : ℝ) + 1) ^ (4 * τ - 4) := by
      have hsub : ∑ i ∈ Finset.Icc N₁ (n - 1),
          (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 4 ≤
          ∑ i ∈ Finset.Icc N₁ (n - 1), c_lo⁻¹ ^ 4 * ((i : ℝ) + 1) ^ (4 * τ - 4) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have hβ_pos := stepContractionProd_pos hN₁τ i
        have hinv : (stepContractionProd N₁ τ i)⁻¹ ≤ c_lo⁻¹ * ((i : ℝ) + 1) ^ τ :=
          ((inv_le_inv₀ hβ_pos (mul_pos hlo_pos (Real.rpow_pos_of_pos hi1 _))).mpr
            (hβ_bnd i).1).trans_eq (by rw [mul_inv, ← Real.rpow_neg hi1.le, neg_neg])
        have h1 : ((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i ≤
            c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1) := by
          rw [div_eq_mul_inv]
          calc ((i : ℝ) + 1)⁻¹ * (stepContractionProd N₁ τ i)⁻¹
              ≤ ((i : ℝ) + 1)⁻¹ * (c_lo⁻¹ * ((i : ℝ) + 1) ^ τ) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = c_lo⁻¹ * (((i : ℝ) + 1) ^ τ * ((i : ℝ) + 1) ^ (-1 : ℝ)) := by
                rw [Real.rpow_neg_one]; ring
            _ = c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1) := by
                rw [← Real.rpow_add hi1, ← sub_eq_add_neg]
        have h4 := pow_le_pow_left₀ (div_nonneg (by positivity) hβ_pos.le) h1 4
        have hpow : (((i : ℝ) + 1) ^ (τ - 1)) ^ 4 = ((i : ℝ) + 1) ^ (4 * τ - 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hi1.le]; congr 1; ring
        exact h4.trans_eq (by rw [mul_pow, hpow])
      rw [← Finset.mul_sum] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le n 1))
          fun t _ _ ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1) _) (by positivity))
    calc (scale n) ^ (-4 : ℝ) * ∑ i ∈ Finset.Icc N₁ (n - 1),
          (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 4
        ≤ (c ^ 4 * ((2 : ℝ) ^ (4 * τ - 2) * ((n : ℝ) + 1) ^ (2 - 4 * τ))) *
            (c_lo⁻¹ ^ 4 * ∑ i ∈ Finset.Icc N₁ n, ((i : ℝ) + 1) ^ (4 * τ - 4)) :=
          mul_le_mul (hsc4.symm ▸ mul_le_mul_of_nonneg_left hn4 (by positivity)) hsum4
            (Finset.sum_nonneg fun _ _ ↦ Even.pow_nonneg (by decide : Even 4) _) (by positivity)
      _ = _ := by ring
  have hb_lim1 : Tendsto (fun n ↦ (scale n)⁻¹ *
      ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1) * b i) atTop (𝓝 0) := by
    have hlim_g : Tendsto (fun n : ℕ ↦ (c * (2 : ℝ) ^ (τ - 1 / 2)) *
        (((n : ℝ) + 1) ^ (1 / 2 - τ) *
          ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1) * b i)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hb_d1.const_mul (c * (2 : ℝ) ^ (τ - 1 / 2))
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        mul_nonneg (inv_nonneg.mpr (hscale_pos n).le)
          (Finset.sum_nonneg fun i hi ↦
            mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) _)
              (hb_nn i (Finset.mem_Icc.mp hi).1)))
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hlim_g
    have hnn : 0 ≤ ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 1) * b i :=
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) _)
          (hb_nn i (Finset.mem_Icc.mp hi).1)
    exact (mul_le_mul_of_nonneg_right (hsc_inv_bnd n hn) hnn).trans_eq (by ring)
  have hb_lim2 : Tendsto (fun n ↦ (scale n)⁻¹ * ∑ i ∈ Finset.Icc n₀ n,
      ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) atTop (𝓝 0) := by
    have hlim_g : Tendsto (fun n : ℕ ↦ (c * (2 : ℝ) ^ (τ - 1 / 2)) *
        (((n : ℝ) + 1) ^ (1 / 2 - τ) * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
          ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hb_d2.const_mul (c * (2 : ℝ) ^ (τ - 1 / 2))
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        mul_nonneg (inv_nonneg.mpr (hscale_pos n).le)
          (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Finset.sum_nonneg fun t ht ↦
                mul_nonneg (Real.rpow_nonneg (by positivity) _)
                  (hb_nn t (Finset.mem_Icc.mp ht).1))))
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hlim_g
    have hnn : 0 ≤ ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t :=
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun t ht ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _) (hb_nn t (Finset.mem_Icc.mp ht).1))
    exact (mul_le_mul_of_nonneg_right (hsc_inv_bnd n hn) hnn).trans_eq (by ring)
  have hpow_lim1 : ∀ j ≥ n₀, Tendsto (fun n ↦ (scale n)⁻¹ *
      ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1)) atTop (𝓝 0) := fun j _ ↦ by
    have hlim_g : Tendsto (fun n : ℕ ↦ (c * (2 : ℝ) ^ (τ - 1 / 2)) *
        (((n : ℝ) + 1) ^ (1 / 2 - τ) *
          ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_mul_sum_Icc_rpow_zero_of_gt (n₀ := j) (β := 1 / 2 - τ)
          (α := τ - 2 * κ - 1) (by linarith) (by linarith)).const_mul
          (c * (2 : ℝ) ^ (τ - 1 / 2))
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        mul_nonneg (inv_nonneg.mpr (hscale_pos n).le)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hlim_g
    have hnn : 0 ≤ ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    exact (mul_le_mul_of_nonneg_right (hsc_inv_bnd n hn) hnn).trans_eq (by ring)
  have hpow_lim2 : ∀ j ≥ n₀, Tendsto (fun n ↦ (scale n)⁻¹ * ∑ i ∈ Finset.Icc j n,
      ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) atTop (𝓝 0) := fun j _ ↦ by
    let C₂ := (2 * κ - 1)⁻¹ * (2 : ℝ) ^ (2 * κ - 1)
    have hlim_a := tendsto_rpow_mul_sum_Icc_rpow_zero_of_gt (n₀ := j) (β := 1 / 2 - τ)
      (α := τ - 2 * κ - 1) (by linarith) (by linarith)
    have hlim_b := (tendsto_rpow_mul_sum_Icc_rpow_zero_of_gt (n₀ := j) (β := 1 / 2 - τ)
      (α := τ - 2) (by linarith) (by linarith)).const_mul C₂
    have hlim := (hlim_a.add hlim_b).const_mul (c * (2 : ℝ) ^ (τ - 1 / 2))
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (hscale_pos n).le)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)))
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hlim
    have hsum_in : ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
          ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) ≤
        ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
          C₂ * ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hinner : ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) ≤
          1 + C₂ * ((i : ℝ) + 1) ^ (2 * κ - 1) := by
        have h1 := sum_Icc_rpow_le_of_gt j (i - 1) (by linarith : (-1 : ℝ) < 2 * κ - 2)
        have h2 : (((i - 1 : ℕ) : ℝ) + 2) ^ (2 * κ - 1) ≤
            (2 : ℝ) ^ (2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1) := by
          have hbase : ((i - 1 : ℕ) : ℝ) + 2 ≤ 2 * ((i : ℝ) + 1) := by
            have : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Nat.sub_le i 1)
            linarith
          exact (Real.rpow_le_rpow (by positivity) hbase (by linarith)).trans_eq
            (Real.mul_rpow (by norm_num) hi1.le)
        rw [show 2 * κ - 2 + 1 = 2 * κ - 1 by ring] at h1
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by linarith : 0 ≤ 2 * κ - 1))
        dsimp [C₂]; linarith
      calc ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)
          ≤ ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) * (1 + C₂ * ((i : ℝ) + 1) ^ (2 * κ - 1)) :=
            mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hi1.le _)
        _ = ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
              C₂ * (((i : ℝ) + 1) ^ (τ - 2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1)) := by ring
        _ = ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) + C₂ * ((i : ℝ) + 1) ^ (τ - 2) := by
            rw [← Real.rpow_add hi1, show τ - 2 * κ - 1 + (2 * κ - 1) = τ - 2 by ring]
    calc (scale n)⁻¹ * ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
          ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)
        ≤ (c * (2 : ℝ) ^ (τ - 1 / 2) * ((n : ℝ) + 1) ^ (1 / 2 - τ)) *
            (∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
              C₂ * ∑ i ∈ Finset.Icc j n, ((i : ℝ) + 1) ^ (τ - 2)) :=
          mul_le_mul (hsc_inv_bnd n hn) hsum_in (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)) (by positivity)
      _ = _ := by ring
  have htarget_eq : ∀ᶠ n in atTop,
      (scale n)⁻¹ * ((n : ℝ) ^ τ / c) = Real.sqrt n := (eventually_ge_atTop 1).mono fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsc_eq : (scale n)⁻¹ = c * (n : ℝ) ^ (1 / 2 - τ) := by
      have hs : scale n = c⁻¹ * (n : ℝ) ^ (τ - 1 / 2) := by
        dsimp [scale]; split_ifs <;> [omega; rfl]
      rw [hs, mul_inv, inv_inv, ← Real.rpow_neg hn_pos.le]
      congr 2; ring
    rw [hsc_eq, Real.sqrt_eq_rpow]
    calc c * (n : ℝ) ^ (1 / 2 - τ) * ((n : ℝ) ^ τ / c)
        = (n : ℝ) ^ (1 / 2 - τ) * (n : ℝ) ^ τ := by field_simp [hc_pos.ne']
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos, sub_add_cancel]
  exact sa_clt_core (v := ⟨(1 - yStar ^ 2) / (2 * τ - 1),
      div_nonneg (by nlinarith [hyStar.1, hyStar.2]) (by linarith)⟩)
    hn₀ hn₀N₁ hyStar hτ hM (by linarith : (0 : ℝ) < κ) hκ2 hN₁τ hc_pos hs_pos
    hc_lim hscale_pos hscale_top hX_pm1 hX_adapt hG_meas hcond hG_diff hb_lim hb_nn hGinf_contOn
    hGinf_fix hGinf_quad hAS hw_top hscale2 hscale4 hb_lim1 hb_lim2 hpow_lim1 hpow_lim2 htarget_eq
    (by change (1 - yStar ^ 2) / (2 * τ - 1) = (2 * τ - 1)⁻¹ * (1 - yStar ^ 2); ring) hZ

end

end Papers.arxiv_2507_14626
