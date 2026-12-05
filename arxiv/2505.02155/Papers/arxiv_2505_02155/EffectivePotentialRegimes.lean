module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Sidorov, Alexander Sinitsyn, David
   Leguizamon, Liguo Wang, "Boundary value problem of magnetically insulated diode: existence of
   solutions and complex bifurcation", arXiv:2505.02155, https://arxiv.org/abs/2505.02155.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2505_02155.EffectivePotential
public import Papers.arxiv_2505_02155.EffectivePotentialCase3

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective Potential IVP: Case 3 (`γ > 2`) and Three-Regime Classification

Completes the effective potential initial value problem analysis for `\eqref{DU}` in Section 3 of
Sidorov, Sinitsyn, Leguizamon, and Wang (`arXiv:2505.02155`, `sidsin1251arxivNEW.tex`), proved
under standard Lean axioms.

## Main declarations

- `case3_effectivePotential_exists`, `eqOn_Icc_of_isEffectivePotentialBoundedIVP`,
  `case3_periodic_extension_exists`:
  existence and uniqueness of the bounded turning-point solution `D ∈ C^1[0, a] ∩ C^2(0, a]`
  with `D a = y₁ ^ 2` and `D'(a⁻) = 0`, and construction of the `2 * a`-periodic `C^1` extension
  on `ℝ` satisfying the ODE away from `{2 * n * a | n : ℤ}`.
- `not_isEffectivePotentialIVP_of_two_lt`:
  nonexistence of global positive `C^1[0, ∞) ∩ C^2(0, ∞)` solutions to `\eqref{DU}` for `γ > 2`.
- `effectivePotential_ivp_classification`:
  unified three-regime classification for `γ < 2`, `γ = 2`, and `γ > 2`.

## Source correspondence

- Section 3, Theorem 3.1 (lines 191–203 of `sidsin1251arxivNEW.tex`).

## Formalization notes

- For `γ > 2`, no global strictly positive `C^1[0, ∞) ∩ C^2(0, ∞)` solution exists on `[0, ∞)`
  (`not_isEffectivePotentialIVP_of_two_lt`): the periodic extension `D_ext` is `C^1` on `ℝ` and
  `C^2` away from `{2 * n * a | n : ℤ}`, vanishing at `2 * n * a`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2505_02155

private lemma isEffectivePotentialBoundedIVP_quadrature {j_x γ b : ℝ} (hj : 0 < j_x)
    (hγ : 2 < γ) {F : ℝ → ℝ} (hF : IsEffectivePotentialBoundedIVP j_x γ b F)
    (hFb' : derivWithin F (Icc 0 b) b = 0) :
    b = case3HalfPeriod j_x γ ∧ F b = case3Y1 γ ^ 2 ∧
      ∀ x ∈ Ioo 0 b, Real.sqrt (F x) < case3Y1 γ ∧
        quadTime j_x γ (Real.sqrt (F x)) = x := by
  let a := case3HalfPeriod j_x γ
  have ha := case3HalfPeriod_pos hj hγ
  have hb := hF.1
  have hFC1 : ContDiffOn ℝ 1 F (Ico 0 b) := hF.2.1.mono Ico_subset_Icc_self
  have hFC2 : ContDiffOn ℝ 2 F (Ioo 0 b) := hF.2.2.1.mono Ioo_subset_Ioc_self
  have hF0 : F 0 = 0 := hF.2.2.2.1
  have hFd0 : derivWithin F (Ici 0) 0 = 0 := hF.2.2.2.2.1
  have hFpos : ∀ x ∈ Ioo 0 b, 0 < F x := fun x hx ↦ hF.2.2.2.2.2.1 x (Ioo_subset_Ioc_self hx)
  have hFode : ∀ x ∈ Ioo 0 b,
      deriv (deriv F) x = j_x * (6 * Real.sqrt (F x) + 2 / Real.sqrt (F x) - 4 * γ) :=
    fun x hx ↦ (derivWithin_derivWithin_Ioc_eq F hx).symm.trans
      (hF.2.2.2.2.2.2 x (Ioo_subset_Ioc_self hx))
  have hFb_pos : 0 < F b := hF.2.2.2.2.2.1 b (right_mem_Ioc.mpr hb)
  have hfi := firstIntegral_of_Ico hb hFC1 hFC2 hF0 hFd0 hFpos hFode
  have hFb_sq_val : Real.sqrt (F b) ^ 2 - γ * Real.sqrt (F b) + 1 = 0 := by
    have hderiv_lim : Tendsto (deriv F) (𝓝[<] b) (𝓝 0) := by
      have hd_cont : ContinuousWithinAt (derivWithin F (Icc 0 b)) (Icc 0 b) b :=
        (hF.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl) b
          (right_mem_Icc.mpr hb.le)
      have heq_Ioo : ∀ t ∈ Ioo 0 b, derivWithin F (Icc 0 b) t = deriv F t :=
        fun t ht ↦ derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
      have hmem : Icc 0 b ∈ 𝓝[<] b :=
        mem_of_superset (Ioo_mem_nhdsLT hb) (fun t ht ↦ ⟨ht.1.le, ht.2.le⟩)
      have hlim1 : Tendsto (derivWithin F (Icc 0 b)) (𝓝[<] b) (𝓝 0) := by
        have htend := hd_cont.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
        rwa [hFb'] at htend
      refine hlim1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hb] with t ht
      exact heq_Ioo t ht
    have hfi_lim : Tendsto (fun t ↦ deriv F t ^ 2) (𝓝[<] b) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using hderiv_lim.pow 2
    have hcont_rhs : ContinuousWithinAt
        (fun t ↦ 8 * j_x * Real.sqrt (F t) * (F t - γ * Real.sqrt (F t) + 1)) (Icc 0 b) b := by
      have h1 : ContinuousOn F (Icc 0 b) := hF.2.1.continuousOn
      have h2 : ContinuousOn (fun t ↦ Real.sqrt (F t)) (Icc 0 b) :=
        Real.continuous_sqrt.comp_continuousOn h1
      exact ((continuousOn_const.mul h2).mul
        ((h1.sub (continuousOn_const.mul h2)).add continuousOn_const)) b
        (right_mem_Icc.mpr hb.le)
    have hmem : Icc 0 b ∈ 𝓝[<] b :=
      mem_of_superset (Ioo_mem_nhdsLT hb) (fun t ht ↦ ⟨ht.1.le, ht.2.le⟩)
    have hlim_rhs : Tendsto
        (fun t ↦ 8 * j_x * Real.sqrt (F t) * (F t - γ * Real.sqrt (F t) + 1))
        (𝓝[<] b) (𝓝 (8 * j_x * Real.sqrt (F b) * (F b - γ * Real.sqrt (F b) + 1))) :=
      hcont_rhs.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
    have hlim_rhs' : Tendsto
        (fun t ↦ 8 * j_x * Real.sqrt (F t) * (F t - γ * Real.sqrt (F t) + 1))
        (𝓝[<] b) (𝓝 0) := by
      refine hfi_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hb] with t ht
      exact hfi t ht
    have heq0 : 8 * j_x * Real.sqrt (F b) * (F b - γ * Real.sqrt (F b) + 1) = 0 :=
      tendsto_nhds_unique hlim_rhs hlim_rhs'
    have hsq_pos : 0 < Real.sqrt (F b) := Real.sqrt_pos.mpr hFb_pos
    have hfac_ne : 8 * j_x * Real.sqrt (F b) ≠ 0 := by positivity
    have hzero := (mul_eq_zero.mp heq0).resolve_left hfac_ne
    rwa [Real.sq_sqrt hFb_pos.le]
  have hY_lt : ∀ x ∈ Ioo 0 b, Real.sqrt (F x) < case3Y1 γ := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {x ∈ Ioo 0 b | case3Y1 γ ≤ Real.sqrt (F x)}
    obtain ⟨x₀, hx₀, hx₀_ge⟩ := hnot
    have hS_ne : S.Nonempty := ⟨x₀, hx₀, hx₀_ge⟩
    let c := sInf S
    have hc_pos : 0 < c := by
      have hcont0 : ContinuousWithinAt F (Icc 0 b) 0 :=
        hF.2.1.continuousOn 0 (left_mem_Icc.mpr hb.le)
      have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
        have hmem : Icc 0 b ∈ 𝓝[>] (0 : ℝ) :=
          mem_of_superset (Ioo_mem_nhdsGT hb) (fun t ht ↦ ⟨ht.1.le, ht.2.le⟩)
        have h1 := hcont0.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
        rwa [hF0] at h1
      let ε := case3Y1 γ / 2
      have hε_pos : 0 < ε := half_pos (case3Y1_pos hγ)
      obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
        (hlim0 (isOpen_Iio.mem_nhds (sq_pos_of_pos hε_pos)))
      have hle_c : δ ≤ c := by
        refine le_csInf hS_ne (fun z hz ↦ ?_)
        by_contra hlt
        push Not at hlt
        have hz_lt : F z < ε ^ 2 := hδ ⟨hz.1.1, hlt.le⟩
        have hsq : Real.sqrt (F z) < ε := (Real.sqrt_lt' hε_pos).mpr hz_lt
        have hz_ge : case3Y1 γ ≤ Real.sqrt (F z) := hz.2
        have hε_lt : ε < case3Y1 γ := by dsimp only [ε]; linarith [case3Y1_pos hγ]
        linarith
      linarith [mem_Ioi.mp hδ_pos]
    have hBddS : BddBelow S := ⟨0, fun _ h ↦ h.1.1.le⟩
    have hc_le_b : c ≤ b := (csInf_le hBddS ⟨hx₀, hx₀_ge⟩).trans hx₀.2.le
    have hc_mem : ∀ t ∈ Ioo 0 c, Real.sqrt (F t) < case3Y1 γ := by
      intro t ht
      by_contra hge
      push Not at hge
      have ht_b : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans_le hc_le_b⟩
      have ht_S : t ∈ S := ⟨ht_b, hge⟩
      exact absurd (csInf_le hBddS ht_S) (not_le_of_gt ht.2)
    have hq_c : ∀ t ∈ Ioo 0 c, 0 < Real.sqrt (F t) ^ 2 - γ * Real.sqrt (F t) + 1 :=
      fun t ht ↦ quadPoly_pos_of_lt_case3Y1 hγ (hc_mem t ht)
    have hdp_c := deriv_pos_of_quadPoly_pos hj hb hc_le_b hFC1 hFC2 hF0 hFd0 hFpos hFode hq_c
    have hc_lt_b : c < b := by
      by_contra hge_b
      have hcb : c = b := le_antisymm hc_le_b (not_lt.mp hge_b)
      have hc_mem_b : ∀ t ∈ Ioo 0 b, Real.sqrt (F t) < case3Y1 γ := by
        intro t ht; exact hc_mem t (hcb ▸ ht)
      have hdp_b : ∀ t ∈ Ioo 0 b, 0 < deriv F t := by
        intro t ht; exact hdp_c t (hcb ▸ ht)
      have h_lt_b : ∀ x ∈ Ioo 0 b, F x < F b := by
        intro x hx
        have h_deriv_pos : ∀ t ∈ Ioo x b, 0 < deriv F t :=
          fun t ht ↦ hdp_b t ⟨hx.1.trans ht.1, ht.2⟩
        have h_cont : ContinuousOn F (Icc x b) :=
          hF.2.1.continuousOn.mono (Icc_subset_Icc hx.1.le le_rfl)
        have h_diff : DifferentiableOn ℝ F (Ioo x b) :=
          (hFC2.differentiableOn (by norm_num)).mono (Ioo_subset_Ioo hx.1.le le_rfl)
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope F (deriv F) hx.2 h_cont
          (fun t ht ↦ ((h_diff t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
        have hpos_slope : 0 < (F b - F x) / (b - x) := by
          rw [← hmv]
          exact h_deriv_pos ξ hξ
        exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hx.2)).mp hpos_slope)
      have hFb_gt_y1 : ∀ x ∈ Ioo 0 b, Real.sqrt (F x) < Real.sqrt (F b) :=
        fun x hx ↦ Real.sqrt_lt_sqrt (hFpos x hx).le (h_lt_b x hx)
      rcases le_or_gt (Real.sqrt (F b)) (case3Y1 γ) with hle | hgt
      · linarith [hFb_gt_y1 x₀ hx₀, hx₀_ge]
      · have h_not_y1 : Real.sqrt (F b) = case3Y2 γ := by
          have hfac : Real.sqrt (F b) ^ 2 - γ * Real.sqrt (F b) + 1 =
              (case3Y1 γ - Real.sqrt (F b)) * (case3Y2 γ - Real.sqrt (F b)) :=
            quadPoly_eq_mul_roots hγ (Real.sqrt (F b))
          rw [hFb_sq_val, eq_comm, mul_eq_zero] at hfac
          rcases hfac with h1 | h2 <;> linarith
        have hcont_Y : ContinuousWithinAt (fun t ↦ Real.sqrt (F t)) (Icc 0 b) b :=
          (Real.continuous_sqrt.comp_continuousOn hF.2.1.continuousOn) b
            (right_mem_Icc.mpr hb.le)
        have hmem : Icc 0 b ∈ 𝓝[<] b :=
          mem_of_superset (Ioo_mem_nhdsLT hb) (fun t ht ↦ ⟨ht.1.le, ht.2.le⟩)
        have hlim : Tendsto (fun t ↦ Real.sqrt (F t)) (𝓝[<] b) (𝓝 (Real.sqrt (F b))) :=
          hcont_Y.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
        have hle_y1 : Real.sqrt (F b) ≤ case3Y1 γ := by
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hb] with t ht
          exact (hc_mem_b t ht).le
        linarith [case3Y1_lt_case3Y2 hγ]
    have hc_sq : Real.sqrt (F c) = case3Y1 γ := by
      have hcont_at : ContinuousAt (fun t ↦ Real.sqrt (F t)) c :=
        (Real.continuous_sqrt.comp_continuousOn hF.2.1.continuousOn).continuousAt
          (Icc_mem_nhds hc_pos hc_lt_b)
      have hle1 : Real.sqrt (F c) ≤ case3Y1 γ := by
        have hlim : Tendsto (fun t ↦ Real.sqrt (F t)) (𝓝[<] c) (𝓝 (Real.sqrt (F c))) :=
          hcont_at.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hc_pos] with t ht
        exact (hc_mem t ht).le
      have hge1 : case3Y1 γ ≤ Real.sqrt (F c) := by
        by_contra hlt1
        push Not at hlt1
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
          (hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt1))
        have hlt_c : c < c + δ := by linarith
        obtain ⟨s, hs_S, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_c
        have hsc : c ≤ s := csInf_le ⟨0, fun _ h ↦ h.1.1.le⟩ hs_S
        have hdist : dist s c < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsc)]
          linarith
        exact absurd hs_S.2 (not_le_of_gt (hδ hdist))
      linarith
    have hFc_pos : 0 < F c := hFpos c ⟨hc_pos, hc_lt_b⟩
    have hFc_d : deriv F c = 0 := by
      have hfi_c := hfi c ⟨hc_pos, hc_lt_b⟩
      have hq0 : F c - γ * Real.sqrt (F c) + 1 = 0 := by
        rw [← Real.sq_sqrt hFc_pos.le, hc_sq, Real.sqrt_sq (case3Y1_pos hγ).le]
        exact quadPoly_case3Y1 hγ
      rw [hq0, mul_zero] at hfi_c
      exact sq_eq_zero_iff.mp hfi_c
    have hFc_dd : deriv (deriv F) c < 0 := by
      rw [hFode c ⟨hc_pos, hc_lt_b⟩, hc_sq]
      have hy1_pos : 0 < case3Y1 γ := case3Y1_pos hγ
      have hroot := quadPoly_case3Y1 hγ
      have h1 : 6 * case3Y1 γ + 2 / case3Y1 γ - 4 * γ =
          (2 * case3Y1 γ ^ 2 - 2) / case3Y1 γ := by
        have hy1_ne : case3Y1 γ ≠ 0 := hy1_pos.ne'
        field_simp [hy1_ne]
        linear_combination 4 * hroot
      have hy1_lt1 : case3Y1 γ < 1 := case3Y1_lt_one hγ
      have hnum_neg : 2 * case3Y1 γ ^ 2 - 2 < 0 := by nlinarith
      rw [h1]
      exact mul_neg_of_pos_of_neg hj (div_neg_of_neg_of_pos hnum_neg hy1_pos)
    have hd_has : HasDerivAt (deriv F) (deriv (deriv F) c) c :=
      (hasDerivAt_of_contDiffOn_two_Ioo hFC2 ⟨hc_pos, hc_lt_b⟩).2
    have hslope_lim : Tendsto (fun t ↦ (t - c)⁻¹ * (deriv F t - deriv F c))
        (𝓝[>] c) (𝓝 (deriv (deriv F) c)) := by
      have h1 := hd_has.tendsto_slope_zero_right
      have hmap : Tendsto (fun t : ℝ ↦ t - c) (𝓝[>] c) (𝓝[>] 0) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ t - c) c := continuousAt_id.sub continuousAt_const
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr ht
      have hcomp := h1.comp hmap
      simpa only [Function.comp_def, smul_eq_mul, add_sub_cancel] using hcomp
    have hneg_ev : ∀ᶠ t in 𝓝[>] c, (t - c)⁻¹ * (deriv F t - deriv F c) < 0 :=
      hslope_lim (isOpen_Iio.mem_nhds hFc_dd)
    obtain ⟨δ, hδ_gt, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hneg_ev
    have hδ_pos : 0 < δ - c := sub_pos.mpr (mem_Ioi.mp hδ_gt)
    let δ' := min (δ - c) (b - c)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (sub_pos.mpr hc_lt_b)
    have h_deriv_neg : ∀ t ∈ Ioc c (c + δ'), deriv F t < 0 := by
      intro t ht
      have h1 : (t - c)⁻¹ * (deriv F t - deriv F c) < 0 := by
        refine hδ ⟨ht.1, ?_⟩
        have hle1 : δ' ≤ δ - c := min_le_left _ _
        linarith [ht.2]
      rw [hFc_d, sub_zero] at h1
      have htc : 0 < (t - c)⁻¹ := inv_pos.mpr (sub_pos.mpr ht.1)
      rcases mul_neg_iff.mp h1 with ⟨_, hdt_neg⟩ | ⟨htc_neg, _⟩
      · exact hdt_neg
      · exact absurd htc_neg (not_lt_of_gt htc)
    let T : Set ℝ := {t ∈ Ioc c b | 0 ≤ derivWithin F (Icc 0 b) t}
    have hb_T : b ∈ T := ⟨⟨hc_lt_b, le_rfl⟩, hFb'.ge⟩
    have hT_ne : T.Nonempty := ⟨b, hb_T⟩
    have hBddT : BddBelow T := ⟨c, fun _ h ↦ h.1.1.le⟩
    let d := sInf T
    have hc_δ_le_d : c + δ' ≤ d := by
      refine le_csInf hT_ne (fun t ht ↦ ?_)
      by_contra hlt
      push Not at hlt
      have ht_mem : t ∈ Ioc c (c + δ') := ⟨ht.1.1, hlt.le⟩
      have ht_lt_b : t < b := by
        have hle2 : δ' ≤ b - c := min_le_right _ _
        linarith [ht_mem.2]
      have ht_Ioo : t ∈ Ioo 0 b := ⟨hc_pos.trans ht_mem.1, ht_lt_b⟩
      have hd_eq : derivWithin F (Icc 0 b) t = deriv F t :=
        derivWithin_of_mem_nhds (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
      linarith [h_deriv_neg t ht_mem, ht.2]
    have hc_lt_d : c < d := by linarith
    have hd_le_b : d ≤ b := csInf_le hBddT hb_T
    have hd_neg_Ioo : ∀ t ∈ Ioo c d, deriv F t < 0 := by
      intro t ht
      by_contra hge
      push Not at hge
      have ht_b : t < b := ht.2.trans_le hd_le_b
      have hd_eq : derivWithin F (Icc 0 b) t = deriv F t :=
        derivWithin_of_mem_nhds (Icc_mem_nhds (hc_pos.trans ht.1) ht_b)
      have ht_T : t ∈ T := ⟨⟨ht.1, ht_b.le⟩, hd_eq ▸ hge⟩
      exact absurd (csInf_le hBddT ht_T) (not_le_of_gt ht.2)
    have hFd_lt_Fc : F d < F c := by
      have h_cont : ContinuousOn F (Icc c d) :=
        hF.2.1.continuousOn.mono (Icc_subset_Icc hc_pos.le hd_le_b)
      have h_diff : DifferentiableOn ℝ F (Ioo c d) :=
        (hFC2.differentiableOn (by norm_num)).mono (Ioo_subset_Ioo hc_pos.le hd_le_b)
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope F (deriv F) hc_lt_d h_cont
        (fun t ht ↦ (h_diff t ht).differentiableAt (isOpen_Ioo.mem_nhds ht) |>.hasDerivAt)
      have hneg_slope : (F d - F c) / (d - c) < 0 := by
        rw [← hmv]
        exact hd_neg_Ioo ξ hξ
      exact sub_neg.mp ((div_neg_iff.mp hneg_slope).elim
        (fun h ↦ absurd h.2 (not_lt_of_gt (sub_pos.mpr hc_lt_d)))
        (fun h ↦ h.1))
    have hFd_pos : 0 < F d := hF.2.2.2.2.2.1 d ⟨hc_pos.trans hc_lt_d, hd_le_b⟩
    have hYd_lt_y1 : Real.sqrt (F d) < case3Y1 γ := by
      have hsq : Real.sqrt (F d) < Real.sqrt (F c) := Real.sqrt_lt_sqrt hFd_pos.le hFd_lt_Fc
      linarith [hc_sq]
    have h_deriv_d : derivWithin F (Icc 0 b) d = 0 := by
      have hd_cont : ContinuousWithinAt (derivWithin F (Icc 0 b)) (Icc 0 b) d :=
        (hF.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl) d
          ⟨hc_pos.le.trans hc_lt_d.le, hd_le_b⟩
      have hmem : Icc 0 b ∈ 𝓝[<] d :=
        mem_of_superset (Ioo_mem_nhdsLT hc_lt_d)
          (fun t ht ↦ ⟨hc_pos.le.trans ht.1.le, ht.2.le.trans hd_le_b⟩)
      have hlim_le : derivWithin F (Icc 0 b) d ≤ 0 := by
        refine le_of_tendsto (hd_cont.tendsto.mono_left (nhdsWithin_le_of_mem hmem)) ?_
        filter_upwards [Ioo_mem_nhdsLT hc_lt_d] with t ht
        have hd_eq : derivWithin F (Icc 0 b) t = deriv F t :=
          derivWithin_of_mem_nhds (Icc_mem_nhds (hc_pos.trans ht.1) (ht.2.trans_le hd_le_b))
        rw [hd_eq]
        exact (hd_neg_Ioo t ht).le
      have hlim_ge : 0 ≤ derivWithin F (Icc 0 b) d := by
        rcases eq_or_lt_of_le hd_le_b with hd_eq_b | hd_lt_b
        · rw [hd_eq_b]
          exact hFb'.ge
        · have hd_at : ContinuousAt (derivWithin F (Icc 0 b)) d :=
            (hF.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl).continuousAt
              (Icc_mem_nhds (hc_pos.trans hc_lt_d) hd_lt_b)
          by_contra hlt_0
          push Not at hlt_0
          obtain ⟨η, η_pos, hη⟩ := Metric.mem_nhds_iff.mp
            (hd_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt_0))
          obtain ⟨s, hs_T, hs_lt⟩ := exists_lt_of_csInf_lt hT_ne (by linarith : d < d + η)
          have hds : d ≤ s := csInf_le hBddT hs_T
          have hdist : dist s d < η := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hds)]
            linarith
          exact absurd hs_T.2 (not_le_of_gt (hη hdist))
      linarith
    have hfi_d_lim : Tendsto (fun t ↦ deriv F t ^ 2) (𝓝[<] d) (𝓝 0) := by
      have hd_cont : ContinuousWithinAt (derivWithin F (Icc 0 b)) (Icc 0 b) d :=
        (hF.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl) d
          ⟨hc_pos.le.trans hc_lt_d.le, hd_le_b⟩
      have hmem : Icc 0 b ∈ 𝓝[<] d :=
        mem_of_superset (Ioo_mem_nhdsLT hc_lt_d)
          (fun t ht ↦ ⟨hc_pos.le.trans ht.1.le, ht.2.le.trans hd_le_b⟩)
      have hlim1 : Tendsto (derivWithin F (Icc 0 b)) (𝓝[<] d) (𝓝 0) := by
        have htend := hd_cont.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
        rwa [h_deriv_d] at htend
      have hlim2 : Tendsto (fun t ↦ derivWithin F (Icc 0 b) t ^ 2) (𝓝[<] d) (𝓝 0) := by
        simpa only [zero_pow two_ne_zero] using hlim1.pow 2
      refine hlim2.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hc_lt_d] with t ht
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds (hc_pos.trans ht.1) (ht.2.trans_le hd_le_b))]
    have hcont_rhs_d : ContinuousWithinAt
        (fun t ↦ 8 * j_x * Real.sqrt (F t) * (F t - γ * Real.sqrt (F t) + 1)) (Icc 0 b) d := by
      have h1 : ContinuousOn F (Icc 0 b) := hF.2.1.continuousOn
      have h2 : ContinuousOn (fun t ↦ Real.sqrt (F t)) (Icc 0 b) :=
        Real.continuous_sqrt.comp_continuousOn h1
      exact ((continuousOn_const.mul h2).mul
        ((h1.sub (continuousOn_const.mul h2)).add continuousOn_const)) d
        ⟨hc_pos.le.trans hc_lt_d.le, hd_le_b⟩
    have hmem_d : Icc 0 b ∈ 𝓝[<] d :=
      mem_of_superset (Ioo_mem_nhdsLT hc_lt_d)
        (fun t ht ↦ ⟨hc_pos.le.trans ht.1.le, ht.2.le.trans hd_le_b⟩)
    have hlim_rhs_d : Tendsto
        (fun t ↦ 8 * j_x * Real.sqrt (F t) * (F t - γ * Real.sqrt (F t) + 1))
        (𝓝[<] d) (𝓝 (8 * j_x * Real.sqrt (F d) * (F d - γ * Real.sqrt (F d) + 1))) :=
      hcont_rhs_d.tendsto.mono_left (nhdsWithin_le_of_mem hmem_d)
    have hlim_rhs_d' : Tendsto
        (fun t ↦ 8 * j_x * Real.sqrt (F t) * (F t - γ * Real.sqrt (F t) + 1))
        (𝓝[<] d) (𝓝 0) := by
      refine hfi_d_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hc_lt_d] with t ht
      exact hfi t ⟨hc_pos.trans ht.1, ht.2.trans_le hd_le_b⟩
    have heq0_d : 8 * j_x * Real.sqrt (F d) * (F d - γ * Real.sqrt (F d) + 1) = 0 :=
      tendsto_nhds_unique hlim_rhs_d hlim_rhs_d'
    have hq_pos_d : 0 < F d - γ * Real.sqrt (F d) + 1 := by
      rw [← Real.sq_sqrt hFd_pos.le, Real.sqrt_sq (Real.sqrt_nonneg _)]
      exact quadPoly_pos_of_lt_case3Y1 hγ hYd_lt_y1
    have hsq_pos_d : 0 < Real.sqrt (F d) := Real.sqrt_pos.mpr hFd_pos
    linarith [mul_pos (by positivity : 0 < 8 * j_x * Real.sqrt (F d)) hq_pos_d]
  have hq_all : ∀ x ∈ Ioo 0 b, 0 < Real.sqrt (F x) ^ 2 - γ * Real.sqrt (F x) + 1 :=
    fun x hx ↦ quadPoly_pos_of_lt_case3Y1 hγ (hY_lt x hx)
  have hdp := deriv_pos_of_quadPoly_pos hj hb le_rfl hFC1 hFC2 hF0 hFd0 hFpos hFode hq_all
  have hqt := quadrature_eq_of_deriv_pos hj hb le_rfl hFC1 hFC2 hF0 hFd0 hFpos hFode hdp hq_all
  have hFb_sq : Real.sqrt (F b) = case3Y1 γ := by
    have hfac : Real.sqrt (F b) ^ 2 - γ * Real.sqrt (F b) + 1 =
        (case3Y1 γ - Real.sqrt (F b)) * (case3Y2 γ - Real.sqrt (F b)) :=
      quadPoly_eq_mul_roots hγ (Real.sqrt (F b))
    rw [hFb_sq_val, eq_comm, mul_eq_zero] at hfac
    rcases hfac with h1 | h2
    · linarith
    · have hle : Real.sqrt (F b) ≤ case3Y1 γ := by
        have hcont_Y : ContinuousWithinAt (fun t ↦ Real.sqrt (F t)) (Icc 0 b) b :=
          (Real.continuous_sqrt.comp_continuousOn hF.2.1.continuousOn) b
            (right_mem_Icc.mpr hb.le)
        have hmem : Icc 0 b ∈ 𝓝[<] b :=
          mem_of_superset (Ioo_mem_nhdsLT hb) (fun t ht ↦ ⟨ht.1.le, ht.2.le⟩)
        have hlim : Tendsto (fun t ↦ Real.sqrt (F t)) (𝓝[<] b) (𝓝 (Real.sqrt (F b))) :=
          hcont_Y.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hb] with t ht
        exact (hY_lt t ht).le
      have h12 : case3Y1 γ < case3Y2 γ := case3Y1_lt_case3Y2 hγ
      linarith
  have hFb_eq : F b = case3Y1 γ ^ 2 := by
    rw [← Real.sq_sqrt hFb_pos.le, hFb_sq]
  have hcont_Y : ContinuousWithinAt (fun t ↦ Real.sqrt (F t)) (Icc 0 b) b :=
    (Real.continuous_sqrt.comp_continuousOn hF.2.1.continuousOn) b (right_mem_Icc.mpr hb.le)
  have hmem_Icc : Icc 0 b ∈ 𝓝[<] b :=
    mem_of_superset (Ioo_mem_nhdsLT hb) (fun t ht ↦ ⟨ht.1.le, ht.2.le⟩)
  have hlim_Y : Tendsto (fun t ↦ Real.sqrt (F t)) (𝓝[<] b) (𝓝[<] (case3Y1 γ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hFb_sq ▸ (hcont_Y.tendsto.mono_left (nhdsWithin_le_of_mem hmem_Icc)), ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hb] with t ht
    exact hY_lt t ht
  have hqt_lim : Tendsto (fun t ↦ quadTime j_x γ (Real.sqrt (F t))) (𝓝[<] b) (𝓝 a) :=
    (tendsto_quadTime_case3HalfPeriod hj hγ).comp hlim_Y
  have hid_lim : Tendsto (fun t : ℝ ↦ t) (𝓝[<] b) (𝓝 b) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hqt_lim' : Tendsto (fun t ↦ quadTime j_x γ (Real.sqrt (F t))) (𝓝[<] b) (𝓝 b) := by
    refine hid_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hb] with t ht
    exact (hqt t ht).symm
  exact ⟨tendsto_nhds_unique hqt_lim' hqt_lim, hFb_eq, fun x hx ↦ ⟨hY_lt x hx, hqt x hx⟩⟩

/-- Existence of a bounded turning-point solution `D ∈ C^1[0, a] ∩ C^2(0, a]` with
`a = case3HalfPeriod j_x γ`, `D a = y₁(γ) ^ 2`, and `D'(a⁻) = 0` for Case 3 (`γ > 2`). -/
theorem case3_effectivePotential_exists {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    let a := case3HalfPeriod j_x γ
    ∃ D : ℝ → ℝ, IsEffectivePotentialBoundedIVP j_x γ a D ∧
      D a = case3Y1 γ ^ 2 ∧ derivWithin D (Icc 0 a) a = 0 := by
  let a := case3HalfPeriod j_x γ
  let D := case3PeriodicPotential j_x γ
  have ha := case3HalfPeriod_pos hj hγ
  have hC1_all := case3PeriodicPotential_contDiff_one hj hγ
  have hC2_Ioo := case3PeriodicPotential_contDiffOn_two_Ioo hj hγ
  have hC1 : ContDiffOn ℝ 1 D (Icc 0 a) := hC1_all.contDiffOn
  have hC2 : ContDiffOn ℝ 2 D (Ioc 0 a) :=
    hC2_Ioo.mono (fun x hx ↦ ⟨hx.1, hx.2.trans_lt (by linarith)⟩)
  have h0 : D 0 = 0 := case3PeriodicPotential_zero j_x γ
  have hd0 : derivWithin D (Ici 0) 0 = 0 := by
    have hd := case3PeriodicPotential_hasDerivAt_zero hj hγ
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)]
  have hpos : ∀ x ∈ Ioc 0 a, 0 < D x :=
    fun x hx ↦ case3PeriodicPotential_pos_Ioo hj hγ ⟨hx.1, hx.2.trans_lt (by linarith)⟩
  have hode : ∀ x ∈ Ioc 0 a,
      derivWithin (derivWithin D (Ioc 0 a)) (Ioc 0 a) x =
        j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ) := by
    intro x hx
    rw [derivWithin_derivWithin_Ioc_eq_of_contDiffOn isOpen_Ioo
      (fun _ hy ↦ ⟨hy.1, hy.2.trans_lt (by linarith)⟩) hC2_Ioo x hx]
    exact case3PeriodicPotential_ode_Ioo hj hγ ⟨hx.1, hx.2.trans_lt (by linarith)⟩
  have hDa : D a = case3Y1 γ ^ 2 := case3PeriodicPotential_at_halfPeriod hj hγ
  have hda : derivWithin D (Icc 0 a) a = 0 := by
    have hd := case3PeriodicPotential_deriv_at_halfPeriod hj hγ
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha a (right_mem_Icc.mpr ha.le))
  exact ⟨D, ⟨ha, hC1, hC2, h0, hd0, hpos, hode⟩, hDa, hda⟩

/-- Uniqueness of the bounded turning-point solution on `[0, a]` for Case 3 (`γ > 2`):
any bounded solution `D'` on `[0, a']` reaching a turning point `derivWithin D' (Icc 0 a') a' = 0`
satisfies `a' = case3HalfPeriod j_x γ` and agrees with `D` on `[0, a]`. -/
theorem eqOn_Icc_of_isEffectivePotentialBoundedIVP {j_x γ a' : ℝ} (hj : 0 < j_x)
    (hγ : 2 < γ) {D D' : ℝ → ℝ}
    (hD : IsEffectivePotentialBoundedIVP j_x γ (case3HalfPeriod j_x γ) D)
    (hDa : D (case3HalfPeriod j_x γ) = case3Y1 γ ^ 2)
    (hD' : IsEffectivePotentialBoundedIVP j_x γ a' D')
    (hda' : derivWithin D' (Icc 0 a') a' = 0) :
    a' = case3HalfPeriod j_x γ ∧ EqOn D' D (Icc 0 (case3HalfPeriod j_x γ)) := by
  let a := case3HalfPeriod j_x γ
  have ha := case3HalfPeriod_pos hj hγ
  obtain ⟨ha', hD'a, hq'⟩ := isEffectivePotentialBoundedIVP_quadrature hj hγ hD' hda'
  have hda : derivWithin D (Icc 0 a) a = 0 := by
    have hC1 : ContDiffOn ℝ 1 D (Ico 0 a) := hD.2.1.mono Ico_subset_Icc_self
    have hC2 : ContDiffOn ℝ 2 D (Ioo 0 a) := hD.2.2.1.mono Ioo_subset_Ioc_self
    have hpos : ∀ x ∈ Ioo 0 a, 0 < D x := fun x hx ↦ hD.2.2.2.2.2.1 x (Ioo_subset_Ioc_self hx)
    have hode : ∀ x ∈ Ioo 0 a,
        deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ) :=
      fun x hx ↦ (derivWithin_derivWithin_Ioc_eq D hx).symm.trans
        (hD.2.2.2.2.2.2 x (Ioo_subset_Ioc_self hx))
    have hfi := firstIntegral_of_Ico ha hC1 hC2 hD.2.2.2.1 hD.2.2.2.2.1 hpos hode
    have hd_cont : ContinuousWithinAt (derivWithin D (Icc 0 a)) (Icc 0 a) a :=
      (hD.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc ha) le_rfl) a
        (right_mem_Icc.mpr ha.le)
    have hmem : Icc 0 a ∈ 𝓝[<] a :=
      mem_of_superset (Ioo_mem_nhdsLT ha) (fun t ht ↦ ⟨ht.1.le, ht.2.le⟩)
    have hlim_d : Tendsto (fun t ↦ deriv D t ^ 2) (𝓝[<] a)
        (𝓝 (derivWithin D (Icc 0 a) a ^ 2)) := by
      have h1 : Tendsto (derivWithin D (Icc 0 a)) (𝓝[<] a) (𝓝 (derivWithin D (Icc 0 a) a)) :=
        hd_cont.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
      refine (h1.pow 2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ha] with t ht
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    have hcont_rhs : ContinuousWithinAt
        (fun t ↦ 8 * j_x * Real.sqrt (D t) * (D t - γ * Real.sqrt (D t) + 1)) (Icc 0 a) a := by
      have h1 : ContinuousOn D (Icc 0 a) := hD.2.1.continuousOn
      have h2 : ContinuousOn (fun t ↦ Real.sqrt (D t)) (Icc 0 a) :=
        Real.continuous_sqrt.comp_continuousOn h1
      exact ((continuousOn_const.mul h2).mul
        ((h1.sub (continuousOn_const.mul h2)).add continuousOn_const)) a
        (right_mem_Icc.mpr ha.le)
    have hlim_r : Tendsto
        (fun t ↦ 8 * j_x * Real.sqrt (D t) * (D t - γ * Real.sqrt (D t) + 1))
        (𝓝[<] a) (𝓝 (8 * j_x * Real.sqrt (D a) * (D a - γ * Real.sqrt (D a) + 1))) :=
      hcont_rhs.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
    have hlim_r' : Tendsto
        (fun t ↦ 8 * j_x * Real.sqrt (D t) * (D t - γ * Real.sqrt (D t) + 1))
        (𝓝[<] a) (𝓝 (derivWithin D (Icc 0 a) a ^ 2)) := by
      refine hlim_d.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ha] with t ht
      exact hfi t ht
    have heq_lim := tendsto_nhds_unique hlim_r' hlim_r
    rw [hDa, Real.sqrt_sq (case3Y1_pos hγ).le, quadPoly_case3Y1 hγ, mul_zero] at heq_lim
    exact sq_eq_zero_iff.mp heq_lim
  obtain ⟨_, _, hq⟩ := isEffectivePotentialBoundedIVP_quadrature hj hγ hD hda
  have hmono : StrictMonoOn (quadTime j_x γ) (Ico 0 (case3Y1 γ)) :=
    quadTime_strictMonoOn hj (left_mem_Ico.mpr (case3Y1_pos hγ)) (convex_Ico 0 (case3Y1 γ))
      (fun _ h ↦ h.1) (fun _ h ↦ quadPoly_pos_of_lt_case3Y1 hγ h.2)
  refine ⟨ha', fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hD'.2.2.2.1, hD.2.2.2.1]
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [← ha', hD'a, ha', hDa]
  have hx' : x ∈ Ioo 0 a' := ⟨hx_pos, ha'.symm ▸ hx_lt⟩
  have hx_a : x ∈ Ioo 0 a := ⟨hx_pos, hx_lt⟩
  have hY'_mem : Real.sqrt (D' x) ∈ Ico 0 (case3Y1 γ) :=
    ⟨Real.sqrt_nonneg _, (hq' x hx').1⟩
  have hY_mem : Real.sqrt (D x) ∈ Ico 0 (case3Y1 γ) :=
    ⟨Real.sqrt_nonneg _, (hq x hx_a).1⟩
  have hY_eq : Real.sqrt (D' x) = Real.sqrt (D x) :=
    hmono.injOn hY'_mem hY_mem (by rw [(hq' x hx').2, (hq x hx_a).2])
  have hD'x_nn : 0 ≤ D' x := (hD'.2.2.2.2.2.1 x (Ioo_subset_Ioc_self hx')).le
  have hDx_nn : 0 ≤ D x := (hD.2.2.2.2.2.1 x (Ioo_subset_Ioc_self hx_a)).le
  calc
    D' x = Real.sqrt (D' x) ^ 2 := (Real.sq_sqrt hD'x_nn).symm
    _ = Real.sqrt (D x) ^ 2 := by rw [hY_eq]
    _ = D x := Real.sq_sqrt hDx_nn

/-- Global `2 * a`-periodic `C^1` extension for Case 3 (`γ > 2`), extending the bounded
turning-point solution to `ℝ` with `D_ext` `C^1` everywhere, `C^2` away from `{2 * n * a}`,
and solving `\eqref{DU}` on `ℝ \ {2 * n * a}`. -/
theorem case3_periodic_extension_exists {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    let a := case3HalfPeriod j_x γ
    ∃ D_ext : ℝ → ℝ,
      Function.Periodic D_ext (2 * a) ∧
      ContDiff ℝ 1 D_ext ∧
      (∀ n : ℤ, D_ext (2 * ↑n * a) = 0 ∧ deriv D_ext (2 * ↑n * a) = 0) ∧
      (∀ x : ℝ, (∀ n : ℤ, x ≠ 2 * ↑n * a) →
        ContDiffAt ℝ 2 D_ext x ∧
        0 < D_ext x ∧
        deriv (deriv D_ext) x =
          j_x * (6 * Real.sqrt (D_ext x) + 2 / Real.sqrt (D_ext x) - 4 * γ)) := by
  let a := case3HalfPeriod j_x γ
  let D := case3PeriodicPotential j_x γ
  have ha := case3HalfPeriod_pos hj hγ
  have h2a : 0 < 2 * a := mul_pos two_pos ha
  have hper := case3PeriodicPotential_periodic j_x γ
  have hC1 := case3PeriodicPotential_contDiff_one hj hγ
  have hC2_Ioo := case3PeriodicPotential_contDiffOn_two_Ioo hj hγ
  refine ⟨D, hper, hC1, ?_, ?_⟩
  · intro n
    have hshift : D (2 * ↑n * a) = D 0 := by
      have h1 := hper.int_mul_eq n
      have heq : (n : ℝ) * (2 * a) = 2 * ↑n * a := by ring
      rwa [heq] at h1
    have hd0 := case3PeriodicPotential_hasDerivAt_zero hj hγ
    have hsub : (D ∘ fun y : ℝ ↦ y - 2 * ↑n * a) = D := by
      ext y
      have h1 := hper.sub_int_mul_eq (x := y) n
      have h2 : y - (n : ℝ) * (2 * a) = y - 2 * ↑n * a := by ring
      rwa [h2] at h1
    have hd_n : HasDerivAt D 0 (2 * ↑n * a) := by
      have hcomp := hd0.comp_of_eq (2 * ↑n * a)
        ((hasDerivAt_id' (2 * ↑n * a)).sub_const (2 * ↑n * a)) (sub_self (2 * ↑n * a)).symm
      rw [hsub, mul_one] at hcomp
      exact hcomp
    exact ⟨hshift ▸ case3PeriodicPotential_zero j_x γ, hd_n.deriv⟩
  · intro x hx
    let n := ⌊x / (2 * a)⌋
    let t := x - (2 * a) * ↑n
    have ht_mem : t ∈ Ico 0 (2 * a) := by
      have hfl := Int.floor_le (x / (2 * a))
      have hlt := Int.lt_floor_add_one (x / (2 * a))
      have h1 : (↑n : ℝ) * (2 * a) ≤ x := (le_div_iff₀ h2a).mp hfl
      have h2 : x < (↑n + 1) * (2 * a) := (div_lt_iff₀ h2a).mp hlt
      exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht_mem.1 with ht0 | hpos
      · have hxeq : x = 2 * ↑n * a := by dsimp only [t] at ht0; linarith
        exact absurd hxeq (hx n)
      · exact hpos
    have ht_Ioo : t ∈ Ioo 0 (2 * a) := ⟨ht_pos, ht_mem.2⟩
    have hshift : ∀ y : ℝ, D (y - (2 * a) * ↑n) = D y := by
      intro y
      have h1 := hper.sub_int_mul_eq (x := y) n
      have h2 : y - (n : ℝ) * (2 * a) = y - (2 * a) * ↑n := by ring
      rwa [h2] at h1
    have h_eq_fun : (fun y : ℝ ↦ D (y - (2 * a) * ↑n)) = D := funext hshift
    have hC2_t : ContDiffAt ℝ 2 D t :=
      hC2_Ioo.contDiffAt (isOpen_Ioo.mem_nhds ht_Ioo)
    have hsub_c2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ y - (2 * a) * ↑n) x :=
      contDiffAt_id.sub contDiffAt_const
    have hC2_x : ContDiffAt ℝ 2 D x := by
      rw [← h_eq_fun]
      exact hC2_t.comp x hsub_c2
    have hDx_eq : D x = D t := (hshift x).symm
    have hpos_x : 0 < D x := hDx_eq ▸ case3PeriodicPotential_pos_Ioo hj hγ ht_Ioo
    have hdd_eq : deriv (deriv D) x = deriv (deriv D) t := by
      have hd1 : ∀ y : ℝ, deriv D y = deriv D (y - (2 * a) * ↑n) := by
        intro y
        have hdiff_y : DifferentiableAt ℝ D (y - (2 * a) * ↑n) :=
          hC1.differentiable (by norm_num) (y - (2 * a) * ↑n)
        have hsub_d : HasDerivAt (fun u : ℝ ↦ u - (2 * a) * ↑n) 1 y := by
          simpa only [sub_zero] using (hasDerivAt_id' y).sub_const ((2 * a) * ↑n)
        have hcomp := hdiff_y.hasDerivAt.comp y hsub_d
        rw [Function.comp_def] at hcomp
        simp only [h_eq_fun, mul_one] at hcomp
        exact hcomp.deriv
      have hd_fun : (deriv D ∘ fun y : ℝ ↦ y - (2 * a) * ↑n) = deriv D := by
        ext y; exact (hd1 y).symm
      have hd_diff_t : DifferentiableAt ℝ (deriv D) t :=
        (hasDerivAt_of_contDiffOn_two_Ioo hC2_Ioo ht_Ioo).2.differentiableAt
      have hsub_d : HasDerivAt (fun u : ℝ ↦ u - (2 * a) * ↑n) 1 x := by
        simpa only [sub_zero] using (hasDerivAt_id' x).sub_const ((2 * a) * ↑n)
      have hcomp := hd_diff_t.hasDerivAt.comp_of_eq x hsub_d rfl
      rw [hd_fun, mul_one] at hcomp
      exact hcomp.deriv
    refine ⟨hC2_x, hpos_x, ?_⟩
    rw [hdd_eq, hDx_eq]
    exact case3PeriodicPotential_ode_Ioo hj hγ ht_Ioo

/-- Nonexistence of global strictly positive `C^1[0, ∞) ∩ C^2(0, ∞)` solutions to `\eqref{DU}`
for `γ > 2`: any local solution on `[0, ∞)` hits `y₁(γ) ^ 2` by `x = case3HalfPeriod j_x γ`
and turns back to `0` by `x = 2 * case3HalfPeriod j_x γ`, contradicting strict positivity. -/
theorem not_isEffectivePotentialIVP_of_two_lt {j_x γ : ℝ} (hj : 0 < j_x) (hγ : 2 < γ) :
    ¬ ∃ D : ℝ → ℝ, IsEffectivePotentialIVP j_x γ D := by
  rintro ⟨D, hD⟩
  let a := case3HalfPeriod j_x γ
  have ha := case3HalfPeriod_pos hj hγ
  have hC1 : ContDiffOn ℝ 1 D (Ici 0) := hD.1
  have hC2 : ContDiffOn ℝ 2 D (Ioi 0) := hD.2.1
  have h0 : D 0 = 0 := hD.2.2.1
  have hd0 : derivWithin D (Ici 0) 0 = 0 := hD.2.2.2.1
  have hpos : ∀ x ∈ Ioi 0, 0 < D x := hD.2.2.2.2.1
  have hode : ∀ x ∈ Ioi 0,
      deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ) :=
    hD.2.2.2.2.2
  have hC1_2a : ContDiffOn ℝ 1 D (Ico 0 (3 * a)) :=
    hC1.mono (fun _ h ↦ h.1)
  have hC2_2a : ContDiffOn ℝ 2 D (Ioo 0 (3 * a)) :=
    hC2.mono (fun _ h ↦ h.1)
  have hpos_2a : ∀ x ∈ Ioo 0 (3 * a), 0 < D x := fun x hx ↦ hpos x hx.1
  have hode_2a : ∀ x ∈ Ioo 0 (3 * a),
      deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ) :=
    fun x hx ↦ hode x hx.1
  have hfi := firstIntegral_of_Ico (by positivity : 0 < 3 * a) hC1_2a hC2_2a h0 hd0 hpos_2a hode_2a
  have hY_lt : ∃ x₀ ∈ Ioo 0 (3 * a), case3Y1 γ ≤ Real.sqrt (D x₀) := by
    by_contra hnot
    push Not at hnot
    have hq_2a : ∀ x ∈ Ioo 0 (3 * a), 0 < Real.sqrt (D x) ^ 2 - γ * Real.sqrt (D x) + 1 :=
      fun x hx ↦ quadPoly_pos_of_lt_case3Y1 hγ (hnot x hx)
    have hdp := deriv_pos_of_quadPoly_pos hj (by positivity : 0 < 3 * a) le_rfl
      hC1_2a hC2_2a h0 hd0 hpos_2a hode_2a hq_2a
    have hqt := quadrature_eq_of_deriv_pos hj (by positivity : 0 < 3 * a) le_rfl
      hC1_2a hC2_2a h0 hd0 hpos_2a hode_2a hdp hq_2a
    have h2a_mem : 2 * a ∈ Ioo 0 (3 * a) := ⟨by linarith, by linarith⟩
    have hqt_2a := hqt (2 * a) h2a_mem
    have hle := quadTime_lt_case3HalfPeriod hj hγ ⟨Real.sqrt_nonneg _, hnot (2 * a) h2a_mem⟩
    linarith
  let S : Set ℝ := {x ∈ Ioo 0 (3 * a) | case3Y1 γ ≤ Real.sqrt (D x)}
  obtain ⟨x₀, hx₀, hx₀_ge⟩ := hY_lt
  have hS_ne : S.Nonempty := ⟨x₀, hx₀, hx₀_ge⟩
  let c := sInf S
  have hc_pos : 0 < c := by
    have hcont0 : ContinuousWithinAt D (Ici 0) 0 := hC1.continuousOn 0 self_mem_Ici
    have hlim0 : Tendsto D (𝓝[>] 0) (𝓝 0) := by
      have h1 := hcont0.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      rwa [h0] at h1
    let ε := case3Y1 γ / 2
    have hε_pos : 0 < ε := half_pos (case3Y1_pos hγ)
    obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (hlim0 (isOpen_Iio.mem_nhds (sq_pos_of_pos hε_pos)))
    have hle_c : δ ≤ c := by
      refine le_csInf hS_ne (fun z hz ↦ ?_)
      by_contra hlt
      push Not at hlt
      have hz_lt : D z < ε ^ 2 := hδ ⟨hz.1.1, hlt.le⟩
      have hsq : Real.sqrt (D z) < ε := (Real.sqrt_lt' hε_pos).mpr hz_lt
      have hz_ge : case3Y1 γ ≤ Real.sqrt (D z) := hz.2
      have hε_lt : ε < case3Y1 γ := by dsimp only [ε]; linarith [case3Y1_pos hγ]
      linarith
    linarith [mem_Ioi.mp hδ_pos]
  have hBddS : BddBelow S := ⟨0, fun _ h ↦ h.1.1.le⟩
  have hc_le : c ≤ 3 * a := (csInf_le hBddS ⟨hx₀, hx₀_ge⟩).trans hx₀.2.le
  have hc_mem : ∀ t ∈ Ioo 0 c, Real.sqrt (D t) < case3Y1 γ := by
    intro t ht
    by_contra hge
    push Not at hge
    have ht_S : t ∈ S := ⟨⟨ht.1, ht.2.trans_le hc_le⟩, hge⟩
    exact absurd (csInf_le hBddS ht_S) (not_le_of_gt ht.2)
  have hq_c : ∀ t ∈ Ioo 0 c, 0 < Real.sqrt (D t) ^ 2 - γ * Real.sqrt (D t) + 1 :=
    fun t ht ↦ quadPoly_pos_of_lt_case3Y1 hγ (hc_mem t ht)
  have hdp_c := deriv_pos_of_quadPoly_pos hj (by positivity : 0 < 3 * a) hc_le
    hC1_2a hC2_2a h0 hd0 hpos_2a hode_2a hq_c
  have hqt_c := quadrature_eq_of_deriv_pos hj (by positivity : 0 < 3 * a) hc_le
    hC1_2a hC2_2a h0 hd0 hpos_2a hode_2a hdp_c hq_c
  have hc_le_a : c ≤ a := by
    by_contra hgt_a
    have ha_lt_c : a < c := not_le.mp hgt_a
    have h_mid : (a + c) / 2 ∈ Ioo 0 c := ⟨by linarith, by linarith⟩
    have hqt_mid := hqt_c ((a + c) / 2) h_mid
    have hle := quadTime_lt_case3HalfPeriod hj hγ ⟨Real.sqrt_nonneg _, hc_mem _ h_mid⟩
    linarith
  have hc_lt_3a : c < 3 * a := hc_le_a.trans_lt (by linarith)
  have hcont_at : ContinuousAt (fun t ↦ Real.sqrt (D t)) c :=
    (Real.continuous_sqrt.comp_continuousOn hC1.continuousOn).continuousAt
      (Ici_mem_nhds hc_pos)
  have hc_sq : Real.sqrt (D c) = case3Y1 γ := by
    have hle1 : Real.sqrt (D c) ≤ case3Y1 γ := by
      have hlim : Tendsto (fun t ↦ Real.sqrt (D t)) (𝓝[<] c) (𝓝 (Real.sqrt (D c))) :=
        hcont_at.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hc_pos] with t ht
      exact (hc_mem t ht).le
    have hge1 : case3Y1 γ ≤ Real.sqrt (D c) := by
      by_contra hlt1
      push Not at hlt1
      obtain ⟨δ, _, hδ⟩ := Metric.mem_nhds_iff.mp
        (hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt1))
      obtain ⟨s, hs_S, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : c < c + δ)
      have hsc : c ≤ s := csInf_le ⟨0, fun _ h ↦ h.1.1.le⟩ hs_S
      have hdist : dist s c < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsc)]
        linarith
      exact absurd hs_S.2 (not_le_of_gt (hδ hdist))
    linarith
  have hDc_pos : 0 < D c := hpos c hc_pos
  have hDc_d : deriv D c = 0 := by
    have hfi_c := hfi c ⟨hc_pos, hc_lt_3a⟩
    have hq0 : D c - γ * Real.sqrt (D c) + 1 = 0 := by
      rw [← Real.sq_sqrt hDc_pos.le, hc_sq, Real.sqrt_sq (case3Y1_pos hγ).le]
      exact quadPoly_case3Y1 hγ
    rw [hq0, mul_zero] at hfi_c
    exact sq_eq_zero_iff.mp hfi_c
  have hDc_dd : deriv (deriv D) c < 0 := by
    rw [hode c hc_pos, hc_sq]
    have hy1_pos : 0 < case3Y1 γ := case3Y1_pos hγ
    have hroot := quadPoly_case3Y1 hγ
    have h1 : 6 * case3Y1 γ + 2 / case3Y1 γ - 4 * γ =
        (2 * case3Y1 γ ^ 2 - 2) / case3Y1 γ := by
      have hy1_ne : case3Y1 γ ≠ 0 := hy1_pos.ne'
      field_simp [hy1_ne]
      linear_combination 4 * hroot
    have hy1_lt1 : case3Y1 γ < 1 := case3Y1_lt_one hγ
    have hnum_neg : 2 * case3Y1 γ ^ 2 - 2 < 0 := by nlinarith
    rw [h1]
    exact mul_neg_of_pos_of_neg hj (div_neg_of_neg_of_pos hnum_neg hy1_pos)
  have hd_has : HasDerivAt (deriv D) (deriv (deriv D) c) c :=
    (hasDerivAt_of_contDiffOn_two_Ioo hC2_2a ⟨hc_pos, hc_lt_3a⟩).2
  have hslope_lim : Tendsto (fun t ↦ (t - c)⁻¹ * (deriv D t - deriv D c))
      (𝓝[>] c) (𝓝 (deriv (deriv D) c)) := by
    have h1 := hd_has.tendsto_slope_zero_right
    have hmap : Tendsto (fun t : ℝ ↦ t - c) (𝓝[>] c) (𝓝[>] 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t - c) c := continuousAt_id.sub continuousAt_const
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
    have hcomp := h1.comp hmap
    simpa only [Function.comp_def, smul_eq_mul, add_sub_cancel] using hcomp
  have hneg_ev : ∀ᶠ t in 𝓝[>] c, (t - c)⁻¹ * (deriv D t - deriv D c) < 0 :=
    hslope_lim (isOpen_Iio.mem_nhds hDc_dd)
  obtain ⟨δ, hδ_gt, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hneg_ev
  have hδ_pos : 0 < δ - c := sub_pos.mpr (mem_Ioi.mp hδ_gt)
  let δ' := min (δ - c) (3 * a - c)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (sub_pos.mpr hc_lt_3a)
  have h_deriv_neg_local : ∀ t ∈ Ioc c (c + δ'), deriv D t < 0 := by
    intro t ht
    have h1 : (t - c)⁻¹ * (deriv D t - deriv D c) < 0 := by
      refine hδ ⟨ht.1, ?_⟩
      have hle1 : δ' ≤ δ - c := min_le_left _ _
      linarith [ht.2]
    rw [hDc_d, sub_zero] at h1
    have htc : 0 < (t - c)⁻¹ := inv_pos.mpr (sub_pos.mpr ht.1)
    rcases mul_neg_iff.mp h1 with ⟨_, hdt_neg⟩ | ⟨htc_neg, _⟩
    · exact hdt_neg
    · exact absurd htc_neg (not_lt_of_gt htc)
  have h_deriv_neg_all : ∀ t ∈ Ioo c (3 * a), deriv D t < 0 := by
    by_contra hnot
    push Not at hnot
    let T : Set ℝ := {t ∈ Ioo c (3 * a) | 0 ≤ deriv D t}
    obtain ⟨t₀, ht₀, ht₀_ge⟩ := hnot
    have hT_ne : T.Nonempty := ⟨t₀, ht₀, ht₀_ge⟩
    have hBddT : BddBelow T := ⟨c, fun _ h ↦ h.1.1.le⟩
    let d := sInf T
    have hc_δ_le_d : c + δ' ≤ d := by
      refine le_csInf hT_ne (fun t ht ↦ ?_)
      by_contra hlt
      push Not at hlt
      linarith [h_deriv_neg_local t ⟨ht.1.1, hlt.le⟩, ht.2]
    have hc_lt_d : c < d := by linarith
    have hd_lt_3a : d < 3 * a := (csInf_le hBddT ⟨ht₀, ht₀_ge⟩).trans_lt ht₀.2
    have hd_neg_Ioo : ∀ t ∈ Ioo c d, deriv D t < 0 := by
      intro t ht
      by_contra hge
      push Not at hge
      exact absurd (csInf_le hBddT ⟨⟨ht.1, ht.2.trans hd_lt_3a⟩, hge⟩)
        (not_le_of_gt ht.2)
    have hDd_lt_Dc : D d < D c := by
      have h_cont : ContinuousOn D (Icc c d) :=
        hC1.continuousOn.mono (fun _ hx ↦ hc_pos.le.trans hx.1)
      have h_diff : DifferentiableOn ℝ D (Ioo c d) :=
        (hC2.differentiableOn (by norm_num)).mono (fun _ hx ↦ hc_pos.trans hx.1)
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope D (deriv D) hc_lt_d h_cont
        (fun t ht ↦ (h_diff t ht).differentiableAt (isOpen_Ioo.mem_nhds ht) |>.hasDerivAt)
      have hneg_slope : (D d - D c) / (d - c) < 0 := by
        rw [← hmv]
        exact hd_neg_Ioo ξ hξ
      exact sub_neg.mp ((div_neg_iff.mp hneg_slope).elim
        (fun h ↦ absurd h.2 (not_lt_of_gt (sub_pos.mpr hc_lt_d)))
        (fun h ↦ h.1))
    have hDd_pos : 0 < D d := hpos d (hc_pos.trans hc_lt_d)
    have hYd_lt_y1 : Real.sqrt (D d) < case3Y1 γ := by
      have hsq : Real.sqrt (D d) < Real.sqrt (D c) := Real.sqrt_lt_sqrt hDd_pos.le hDd_lt_Dc
      linarith [hc_sq]
    have hd_deriv_zero : deriv D d = 0 := by
      have hd_cont : ContinuousAt (deriv D) d :=
        (hC2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousAt
          (isOpen_Ioi.mem_nhds (hc_pos.trans hc_lt_d))
      have hle : deriv D d ≤ 0 := by
        refine le_of_tendsto (hd_cont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] d ≤ 𝓝 d)) ?_
        filter_upwards [Ioo_mem_nhdsLT hc_lt_d] with t ht
        exact (hd_neg_Ioo t ht).le
      have hge : 0 ≤ deriv D d := by
        by_contra hlt_0
        push Not at hlt_0
        obtain ⟨η, _, hη⟩ := Metric.mem_nhds_iff.mp
          (hd_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt_0))
        obtain ⟨s, hs_T, hs_lt⟩ := exists_lt_of_csInf_lt hT_ne (by linarith : d < d + η)
        have hds : d ≤ s := csInf_le ⟨c, fun _ h ↦ h.1.1.le⟩ hs_T
        have hdist : dist s d < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hds)]
          linarith
        exact absurd hs_T.2 (not_le_of_gt (hη hdist))
      linarith
    have hfi_d := hfi d ⟨hc_pos.trans hc_lt_d, hd_lt_3a⟩
    rw [hd_deriv_zero, zero_pow two_ne_zero] at hfi_d
    have hq_pos_d : 0 < D d - γ * Real.sqrt (D d) + 1 := by
      rw [← Real.sq_sqrt hDd_pos.le, Real.sqrt_sq (Real.sqrt_nonneg _)]
      exact quadPoly_pos_of_lt_case3Y1 hγ hYd_lt_y1
    have hsq_pos_d : 0 < Real.sqrt (D d) := Real.sqrt_pos.mpr hDd_pos
    linarith [mul_pos (by positivity : 0 < 8 * j_x * Real.sqrt (D d)) hq_pos_d]
  have hD_lt_Dc : ∀ t ∈ Ioc c (3 * a), D t < D c := by
    intro t ht
    have h_cont : ContinuousOn D (Icc c t) :=
      hC1.continuousOn.mono (fun _ hx ↦ hc_pos.le.trans hx.1)
    have h_diff : DifferentiableOn ℝ D (Ioo c t) :=
      (hC2.differentiableOn (by norm_num)).mono (fun _ hx ↦ hc_pos.trans hx.1)
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope D (deriv D) ht.1 h_cont
      (fun u hu ↦ (h_diff u hu).differentiableAt (isOpen_Ioo.mem_nhds hu) |>.hasDerivAt)
    have hneg_slope : (D t - D c) / (t - c) < 0 := by
      rw [← hmv]
      exact h_deriv_neg_all ξ ⟨hξ.1, hξ.2.trans_le ht.2⟩
    exact sub_neg.mp ((div_neg_iff.mp hneg_slope).elim
      (fun h ↦ absurd h.2 (not_lt_of_gt (sub_pos.mpr ht.1)))
      (fun h ↦ h.1))
  let Φ : ℝ → ℝ := fun t ↦ quadTime j_x γ (Real.sqrt (D t))
  have hΦ_deriv : ∀ t ∈ Ioo c (3 * a), HasDerivAt Φ (-1) t := by
    intro t ht
    have hDt_pos : 0 < D t := hpos t (hc_pos.trans ht.1)
    have hYt_pos : 0 < Real.sqrt (D t) := Real.sqrt_pos.mpr hDt_pos
    have hYt_lt : Real.sqrt (D t) < case3Y1 γ := by
      have hsq : Real.sqrt (D t) < Real.sqrt (D c) :=
        Real.sqrt_lt_sqrt hDt_pos.le (hD_lt_Dc t ⟨ht.1, ht.2.le⟩)
      linarith [hc_sq]
    have hT_d := quadTime_hasDerivAt hj hYt_pos.le
      (fun s hs ↦ quadPoly_pos_of_lt_case3Y1 hγ (hs.2.trans_lt hYt_lt)) hYt_pos
    have hD_d : HasDerivAt D (deriv D t) t :=
      (hC2.differentiableOn (by norm_num) t (hc_pos.trans ht.1)).differentiableAt
        (isOpen_Ioi.mem_nhds (hc_pos.trans ht.1)) |>.hasDerivAt
    have hY_d : HasDerivAt (fun u ↦ Real.sqrt (D u)) (deriv D t / (2 * Real.sqrt (D t))) t :=
      hD_d.sqrt hDt_pos.ne'
    have hcomp := hT_d.comp t hY_d
    have hfi_t := hfi t ⟨hc_pos.trans ht.1, ht.2⟩
    have hdt_neg := h_deriv_neg_all t ht
    have hq_pos : 0 < D t - γ * Real.sqrt (D t) + 1 := by
      rw [← Real.sq_sqrt hDt_pos.le, Real.sqrt_sq hYt_pos.le]
      exact quadPoly_pos_of_lt_case3Y1 hγ hYt_lt
    have hdt_eq : deriv D t = -Real.sqrt (8 * j_x * Real.sqrt (D t) *
        (D t - γ * Real.sqrt (D t) + 1)) := by
      have habs : |deriv D t| = -deriv D t := abs_of_neg hdt_neg
      have hsq : Real.sqrt (deriv D t ^ 2) = -deriv D t := by
        rw [Real.sqrt_sq_eq_abs, habs]
      rw [hfi_t] at hsq
      linarith
    have hval : quadIntegrand j_x γ (Real.sqrt (D t)) *
        (deriv D t / (2 * Real.sqrt (D t))) = -1 := by
      rw [quadIntegrand_def, Real.sq_sqrt hDt_pos.le, hdt_eq]
      have hnum_ne : Real.sqrt (D t) ≠ 0 := hYt_pos.ne'
      have hden_pos : 0 < 2 * j_x * (D t - γ * Real.sqrt (D t) + 1) := by positivity
      have hnum_div_pos : 0 ≤ Real.sqrt (D t) / (2 * j_x * (D t - γ * Real.sqrt (D t) + 1)) :=
        div_nonneg hYt_pos.le hden_pos.le
      rw [Real.sqrt_div hYt_pos.le]
      have h8 : 8 * j_x * Real.sqrt (D t) * (D t - γ * Real.sqrt (D t) + 1) =
          (4 * Real.sqrt (D t)) * (2 * j_x * (D t - γ * Real.sqrt (D t) + 1)) := by ring
      have h4_eq : Real.sqrt (4 * Real.sqrt (D t)) = 2 * Real.sqrt (Real.sqrt (D t)) := by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt (4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [h8, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.sqrt (D t)), h4_eq,
        Real.sqrt_mul (by positivity)]
      have hden_sq_ne : Real.sqrt (D t - γ * Real.sqrt (D t) + 1) ≠ 0 :=
        (Real.sqrt_pos.mpr hq_pos).ne'
      have hj_sq_ne : Real.sqrt (2 * j_x) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hrt_ne : Real.sqrt (Real.sqrt (D t)) ≠ 0 := (Real.sqrt_pos.mpr hYt_pos).ne'
      have hrt_sq : Real.sqrt (Real.sqrt (D t)) ^ 2 =
          Real.sqrt (D t) := Real.sq_sqrt hYt_pos.le
      field_simp [hnum_ne, hden_sq_ne, hj_sq_ne, hrt_ne]
      rw [hrt_sq]
    rwa [hval] at hcomp
  have hΦ_cont : ContinuousOn Φ (Icc c (5 / 2 * a)) := by
    have hmap : MapsTo (fun t ↦ Real.sqrt (D t)) (Icc c (5 / 2 * a)) (Icc 0 (case3Y1 γ)) := by
      intro t ht
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hc_lt_t
      · exact hc_sq.le
      · have hDt_pos : 0 < D t := hpos t (hc_pos.trans hc_lt_t)
        have hlt_Dc : D t < D c := hD_lt_Dc t ⟨hc_lt_t, ht.2.trans (by linarith)⟩
        have hsq : Real.sqrt (D t) < Real.sqrt (D c) := Real.sqrt_lt_sqrt hDt_pos.le hlt_Dc
        linarith [hc_sq]
    exact (quadTime_continuousOn_Icc_case3Y1 hj hγ).comp
      ((Real.continuous_sqrt.comp_continuousOn hC1.continuousOn).mono
        (fun _ hx ↦ hc_pos.le.trans hx.1)) hmap
  have hc_lt_25a : c < 5 / 2 * a := by linarith
  have hΦ_mvt := exists_hasDerivAt_eq_slope Φ (fun _ ↦ -1) hc_lt_25a hΦ_cont
    (fun t ht ↦ hΦ_deriv t ⟨ht.1, ht.2.trans (by linarith)⟩)
  obtain ⟨ξ, hξ, hmv⟩ := hΦ_mvt
  have hΦ_c : Φ c = a := by
    dsimp only [Φ]
    rw [hc_sq]
    exact quadTime_case3Y1_eq_case3HalfPeriod hj hγ
  have hΦ_25a : Φ (5 / 2 * a) = a - (5 / 2 * a - c) := by
    have hne : 5 / 2 * a - c ≠ 0 := (sub_pos.mpr hc_lt_25a).ne'
    have h1 := (div_eq_iff hne).mp hmv.symm
    linarith [hΦ_c]
  have hD25_pos : 0 < D (5 / 2 * a) := hpos (5 / 2 * a) (mul_pos (by norm_num) ha)
  have hY25_pos : 0 < Real.sqrt (D (5 / 2 * a)) := Real.sqrt_pos.mpr hD25_pos
  have hΦ_pos : 0 < Φ (5 / 2 * a) := by
    dsimp only [Φ]
    have hY25_lt : Real.sqrt (D (5 / 2 * a)) < case3Y1 γ := by
      have hsq : Real.sqrt (D (5 / 2 * a)) < Real.sqrt (D c) :=
        Real.sqrt_lt_sqrt hD25_pos.le (hD_lt_Dc (5 / 2 * a) ⟨hc_lt_25a, by linarith⟩)
      linarith [hc_sq]
    have hY25_mem : Real.sqrt (D (5 / 2 * a)) ∈ Ico 0 (case3Y1 γ) := ⟨hY25_pos.le, hY25_lt⟩
    have hmono : StrictMonoOn (quadTime j_x γ) (Ico 0 (case3Y1 γ)) :=
      quadTime_strictMonoOn hj (left_mem_Ico.mpr (case3Y1_pos hγ)) (convex_Ico 0 (case3Y1 γ))
        (fun _ h ↦ h.1) (fun _ h ↦ quadPoly_pos_of_lt_case3Y1 hγ h.2)
    have h0 : quadTime j_x γ 0 = 0 := by simp [quadTime_def]
    rw [← h0]
    exact hmono (left_mem_Ico.mpr (case3Y1_pos hγ)) hY25_mem hY25_pos
  linarith [hc_le_a, hΦ_25a, hΦ_pos]

/-- Unified three-regime classification for `\eqref{DU}`:
1. If `γ < 2`, there exists a unique global positive `C^1[0, ∞) ∩ C^2(0, ∞)` solution `D`
   with `lim_{x → ∞} D(x) = ∞`.
2. If `γ = 2`, there exists a unique global positive `C^1[0, ∞) ∩ C^2(0, ∞)` solution `D`
   with `0 < D(x) < 1` on `(0, ∞)` and `lim_{x → ∞} D(x) = 1`.
3. If `γ > 2`, no global strictly positive `C^1[0, ∞) ∩ C^2(0, ∞)` solution exists on `[0, ∞)`;
   instead there exists a unique bounded turning-point solution on `[0, a]` (`a = case3HalfPeriod`)
   reaching `D(a) = y₁(γ) ^ 2` with `D'(a⁻) = 0`, which extends to a `2 * a`-periodic `C^1`
   solution on `ℝ` solving `\eqref{DU}` away from `{2 * n * a | n : ℤ}`. -/
theorem effectivePotential_ivp_classification {j_x γ : ℝ} (hj : 0 < j_x) :
    (γ < 2 →
      ∃ D : ℝ → ℝ, IsEffectivePotentialIVP j_x γ D ∧
        Tendsto D atTop atTop ∧
        (∀ D' : ℝ → ℝ, IsEffectivePotentialIVP j_x γ D' → EqOn D' D (Ici 0))) ∧
    (γ = 2 →
      ∃ D : ℝ → ℝ, IsEffectivePotentialIVP j_x γ D ∧
        (∀ x ∈ Ioi 0, D x < 1) ∧
        Tendsto D atTop (𝓝 1) ∧
        (∀ D' : ℝ → ℝ, IsEffectivePotentialIVP j_x γ D' → EqOn D' D (Ici 0))) ∧
    (2 < γ →
      (¬ ∃ D : ℝ → ℝ, IsEffectivePotentialIVP j_x γ D) ∧
      (let a := case3HalfPeriod j_x γ
       ∃ D_ext : ℝ → ℝ,
         IsEffectivePotentialBoundedIVP j_x γ a D_ext ∧
         D_ext a = case3Y1 γ ^ 2 ∧
         derivWithin D_ext (Icc 0 a) a = 0 ∧
         Function.Periodic D_ext (2 * a) ∧
         ContDiff ℝ 1 D_ext ∧
         (∀ n : ℤ, D_ext (2 * ↑n * a) = 0 ∧ deriv D_ext (2 * ↑n * a) = 0) ∧
         (∀ x : ℝ, (∀ n : ℤ, x ≠ 2 * ↑n * a) →
           ContDiffAt ℝ 2 D_ext x ∧
           0 < D_ext x ∧
           deriv (deriv D_ext) x =
             j_x * (6 * Real.sqrt (D_ext x) + 2 / Real.sqrt (D_ext x) - 4 * γ)) ∧
         (∀ a' : ℝ, ∀ D' : ℝ → ℝ,
           IsEffectivePotentialBoundedIVP j_x γ a' D' →
           derivWithin D' (Icc 0 a') a' = 0 →
           a' = a ∧ EqOn D' D_ext (Icc 0 a)))) := by
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · obtain ⟨D, hD, htop⟩ := case1_effectivePotential_exists hj hγ
    exact ⟨D, hD, htop, fun D' hD' ↦
      eqOn_Ici_of_isEffectivePotentialIVP hj hγ.le hD' hD⟩
  · subst hγ
    obtain ⟨D, hD, hlim⟩ := case2_effectivePotential_exists hj
    have hlt : ∀ x ∈ Ioi 0, D x < 1 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨z₀, hz₀_pos, hz₀_ge⟩ := hnot
      let S : Set ℝ := {z ∈ Ioi 0 | 1 ≤ Real.sqrt (D z)}
      have hz₀_sq : 1 ≤ Real.sqrt (D z₀) := by rwa [Real.le_sqrt' zero_lt_one, one_pow]
      have hS_ne : S.Nonempty := ⟨z₀, hz₀_pos, hz₀_sq⟩
      have hBddS : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
      let c := sInf S
      have hc_pos : 0 < c := by
        have hcont0 : ContinuousWithinAt D (Ici 0) 0 := hD.1.continuousOn 0 self_mem_Ici
        have hlim0 : Tendsto D (𝓝[>] 0) (𝓝 0) := by
          have h1 := hcont0.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
          rwa [hD.2.2.1] at h1
        obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
          (hlim0 (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
        have hle_c : δ ≤ c := by
          refine le_csInf hS_ne (fun z hz ↦ ?_)
          by_contra hlt
          push Not at hlt
          have hz_lt : D z < 1 / 4 := hδ ⟨hz.1, hlt.le⟩
          have hsq : Real.sqrt (D z) < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
          have hge : 1 ≤ Real.sqrt (D z) := hz.2
          linarith
        linarith [mem_Ioi.mp hδ_pos]
      have hc_mem : ∀ t ∈ Ioo 0 c, Real.sqrt (D t) < 1 := by
        intro t ht
        by_contra hge
        push Not at hge
        exact absurd (csInf_le hBddS ⟨ht.1, hge⟩) (not_le_of_gt ht.2)
      have hc_le : 0 < c + 1 := by linarith
      have hq_c : ∀ t ∈ Ioo 0 c, 0 < Real.sqrt (D t) ^ 2 - 2 * Real.sqrt (D t) + 1 :=
        fun t ht ↦ by
          have h1 : 0 < 1 - Real.sqrt (D t) := sub_pos.mpr (hc_mem t ht)
          nlinarith
      have hdp_c := deriv_pos_of_quadPoly_pos hj hc_le (by linarith : c ≤ c + 1)
        (hD.1.mono Ico_subset_Ici_self) (hD.2.1.mono Ioo_subset_Ioi_self)
        hD.2.2.1 hD.2.2.2.1 (fun t ht ↦ hD.2.2.2.2.1 t ht.1)
        (fun t ht ↦ hD.2.2.2.2.2 t ht.1) hq_c
      have hqt_c := quadrature_eq_of_deriv_pos hj hc_le (by linarith : c ≤ c + 1)
        (hD.1.mono Ico_subset_Ici_self) (hD.2.1.mono Ioo_subset_Ioi_self)
        hD.2.2.1 hD.2.2.2.1 (fun t ht ↦ hD.2.2.2.2.1 t ht.1)
        (fun t ht ↦ hD.2.2.2.2.2 t ht.1) hdp_c hq_c
      have hcont_Y : ContinuousAt (fun t ↦ Real.sqrt (D t)) c :=
        (Real.continuous_sqrt.comp_continuousOn hD.1.continuousOn).continuousAt
          (Ici_mem_nhds hc_pos)
      have hc_sq : Real.sqrt (D c) = 1 := by
        have hle1 : Real.sqrt (D c) ≤ 1 := by
          refine le_of_tendsto
            (hcont_Y.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] c ≤ 𝓝 c)) ?_
          filter_upwards [Ioo_mem_nhdsLT hc_pos] with t ht
          exact (hc_mem t ht).le
        have hge1 : 1 ≤ Real.sqrt (D c) := by
          by_contra hlt1
          push Not at hlt1
          obtain ⟨δ, _, hδ⟩ := Metric.mem_nhds_iff.mp
            (hcont_Y.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt1))
          obtain ⟨s, hs_S, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : c < c + δ)
          have hsc : c ≤ s := csInf_le hBddS hs_S
          have hdist : dist s c < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsc)]
            linarith
          exact absurd hs_S.2 (not_le_of_gt (hδ hdist))
        linarith
      let C := 1 / (2 * Real.sqrt j_x)
      have hC_pos : 0 < C := by positivity
      let y₀ : ℝ :=
        1 - Real.exp (-2 * Real.sqrt j_x * (c + 1 + Real.log 2 / (2 * Real.sqrt j_x)))
      have hy₀_gt_half : 1 / 2 < y₀ := by
        have harg : -2 * Real.sqrt j_x * (c + 1 + Real.log 2 / (2 * Real.sqrt j_x)) <
            Real.log (1 / 2) := by
          have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
            rw [one_div, Real.log_inv]
          have hne : Real.sqrt j_x ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
          rw [hlog2]
          have h1 : -2 * Real.sqrt j_x * (c + 1 + Real.log 2 / (2 * Real.sqrt j_x)) =
              -2 * Real.sqrt j_x * (c + 1) - Real.log 2 := by
            field_simp [hne]
            ring
          rw [h1]
          linarith [mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hj)) (by linarith : 0 < c + 1)]
        have hexp : Real.exp (-2 * Real.sqrt j_x * (c + 1 + Real.log 2 / (2 * Real.sqrt j_x))) <
            1 / 2 := by
          calc Real.exp (-2 * Real.sqrt j_x * (c + 1 + Real.log 2 / (2 * Real.sqrt j_x)))
              < Real.exp (Real.log (1 / 2)) := Real.exp_lt_exp.mpr harg
            _ = 1 / 2 := Real.exp_log (by norm_num)
        dsimp only [y₀]; linarith
      have hy₀_lt : y₀ < 1 := sub_lt_self 1 (Real.exp_pos _)
      have hq_cont_0y₀ : ContinuousOn (quadIntegrand j_x 2) (Icc 0 y₀) := by
        intro s hs
        have h1s : 0 < 1 - s := sub_pos.mpr (hs.2.trans_lt hy₀_lt)
        have hden : 2 * j_x * (s ^ 2 - 2 * s + 1) ≠ 0 := by
          rw [show s ^ 2 - 2 * s + 1 = (1 - s) ^ 2 by ring]
          positivity
        have hfun : quadIntegrand j_x 2 =
            fun u ↦ Real.sqrt (u / (2 * j_x * (u ^ 2 - 2 * u + 1))) :=
          funext (quadIntegrand_def j_x 2)
        rw [hfun]
        have hcont_rat : ContinuousAt (fun u : ℝ ↦ u / (2 * j_x * (u ^ 2 - 2 * u + 1))) s :=
          continuousAt_id.div (continuousAt_const.mul (((continuousAt_id.pow 2).sub
            (continuousAt_const.mul continuousAt_id)).add continuousAt_const)) hden
        exact (Real.continuous_sqrt.continuousAt.comp hcont_rat).continuousWithinAt
      have hq_cont_y₀ : ContinuousOn (quadIntegrand j_x 2) (Icc (1 / 2) y₀) :=
        hq_cont_0y₀.mono (Icc_subset_Icc (by norm_num) le_rfl)
      have hint1 : IntervalIntegrable (fun s ↦ C * (1 - s)⁻¹) MeasureTheory.volume (1 / 2) y₀ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hy₀_gt_half.le]
        intro s hs
        have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (hs.2.trans_lt hy₀_lt).ne'
        exact (continuousAt_const.mul
          ((continuousAt_const.sub continuousAt_id).inv₀ h1s)).continuousWithinAt
      have h_ftc : ∫ s in (1 / 2 : ℝ)..y₀, C * (1 - s)⁻¹ =
          C * (-Real.log (1 - y₀) + Real.log (1 / 2)) := by
        have hderiv : ∀ s ∈ uIcc (1 / 2 : ℝ) y₀,
            HasDerivAt (fun u ↦ -C * Real.log (1 - u)) (C * (1 - s)⁻¹) s := by
          intro s hs
          rw [uIcc_of_le hy₀_gt_half.le] at hs
          have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (hs.2.trans_lt hy₀_lt).ne'
          have hd_log : HasDerivAt (fun u ↦ Real.log (1 - u)) ((1 - s)⁻¹ * (-1)) s := by
            have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
              simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
            exact (Real.hasDerivAt_log h1s).comp s hsub
          convert hd_log.const_mul (-C) using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]
        have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [h12]
        ring
      have h_le_quad : ∫ s in (1 / 2 : ℝ)..y₀, C * (1 - s)⁻¹ ≤ quadTime j_x 2 y₀ := by
        have hint2 : IntervalIntegrable (quadIntegrand j_x 2) MeasureTheory.volume (1 / 2) y₀ :=
          (uIcc_of_le hy₀_gt_half.le ▸ hq_cont_y₀).intervalIntegrable
        have hint0 : IntervalIntegrable (quadIntegrand j_x 2) MeasureTheory.volume 0 (1 / 2) :=
          ((hq_cont_0y₀.mono (Icc_subset_Icc le_rfl hy₀_gt_half.le)).mono
            (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)])).intervalIntegrable
        have h_pt : ∀ s ∈ Icc (1 / 2 : ℝ) y₀, C * (1 - s)⁻¹ ≤ quadIntegrand j_x 2 s := by
          intro s hs
          have hs_pos : 0 < s := by linarith [hs.1]
          have h1s : 0 < 1 - s := sub_pos.mpr (hs.2.trans_lt hy₀_lt)
          rw [quadIntegrand_def]
          have hsq_eq : s ^ 2 - 2 * s + 1 = (1 - s) ^ 2 := by ring
          rw [hsq_eq]
          have h_lb : (C * (1 - s)⁻¹) ^ 2 ≤ s / (2 * j_x * (1 - s) ^ 2) := by
            have h1 : (C * (1 - s)⁻¹) ^ 2 = 1 / (4 * j_x * (1 - s) ^ 2) := by
              dsimp only [C]
              have hsq_j : Real.sqrt j_x ^ 2 = j_x := Real.sq_sqrt hj.le
              field_simp [hj.ne', h1s.ne']
              rw [hsq_j]
              ring
            rw [h1]
            have h12 : (1 / 2 : ℝ) ≤ s := hs.1
            have hden : 0 < 4 * j_x * (1 - s) ^ 2 := by positivity
            rw [div_le_div_iff₀ hden (by positivity)]
            nlinarith [hj, sq_nonneg (1 - s)]
          have h_rt := Real.sqrt_le_sqrt h_lb
          rwa [Real.sqrt_sq (by positivity)] at h_rt
        have h_mono_int := intervalIntegral.integral_mono_on hy₀_gt_half.le hint1 hint2 h_pt
        have h_nn : 0 ≤ ∫ s in (0 : ℝ)..1 / 2, quadIntegrand j_x 2 s := by
          refine intervalIntegral.integral_nonneg (by norm_num) (fun s _ ↦ ?_)
          rw [quadIntegrand_def]
          exact Real.sqrt_nonneg _
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint0 hint2
        rw [quadTime_def]
        linarith
      have h_val_ftc : c + 1 ≤ C * (-Real.log (1 - y₀) + Real.log (1 / 2)) := by
        have hlog1 : Real.log (1 - y₀) =
            -2 * Real.sqrt j_x * (c + 1 + Real.log 2 / (2 * Real.sqrt j_x)) := by
          dsimp only [y₀]
          rw [sub_sub_cancel, Real.log_exp]
        have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        rw [hlog1, hlog2]
        have hne : Real.sqrt j_x ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
        dsimp only [C]
        field_simp [hne]
        ring_nf
        exact le_rfl
      have h_qt_gt : c < quadTime j_x 2 y₀ := by linarith
      have hlt_y₀ : y₀ < Real.sqrt (D c) := by rw [hc_sq]; exact hy₀_lt
      have hev_gt : ∀ᶠ t in 𝓝[<] c, y₀ < Real.sqrt (D t) :=
        (hcont_Y.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] c ≤ 𝓝 c))
          (isOpen_Ioi.mem_nhds hlt_y₀)
      obtain ⟨t, ht_gt, ht_Ioo⟩ := (hev_gt.and (Ioo_mem_nhdsLT hc_pos)).exists
      have hT_mono := quadTime_strictMonoOn (γ := 2) hj (left_mem_Ico.mpr zero_lt_one)
        (convex_Ico 0 1) (fun _ h ↦ h.1) (fun (s : ℝ) hs ↦ by
          have h1 : (0 : ℝ) < 1 - s := sub_pos.mpr hs.2
          nlinarith)
      have ht_mem : Real.sqrt (D t) ∈ Ico (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, hc_mem t ht_Ioo⟩
      have hT_le := hT_mono.monotoneOn ⟨by linarith [hy₀_gt_half], hy₀_lt⟩ ht_mem ht_gt.le
      rw [hqt_c t ht_Ioo] at hT_le
      linarith [ht_Ioo.2]
    exact ⟨D, hD, hlt, hlim, fun D' hD' ↦
      eqOn_Ici_of_isEffectivePotentialIVP hj le_rfl hD' hD⟩
  · refine ⟨not_isEffectivePotentialIVP_of_two_lt hj hγ, ?_⟩
    let D_ext := case3PeriodicPotential j_x γ
    have hper := case3PeriodicPotential_periodic j_x γ
    have hC1 := case3PeriodicPotential_contDiff_one hj hγ
    have ha := case3HalfPeriod_pos hj hγ
    have hDa_ext : D_ext (case3HalfPeriod j_x γ) = case3Y1 γ ^ 2 :=
      case3PeriodicPotential_at_halfPeriod hj hγ
    have hD_ext : IsEffectivePotentialBoundedIVP j_x γ (case3HalfPeriod j_x γ) D_ext := by
      have hC2_Ioo := case3PeriodicPotential_contDiffOn_two_Ioo hj hγ
      refine ⟨ha, hC1.contDiffOn, hC2_Ioo.mono (fun x hx ↦ ⟨hx.1, hx.2.trans_lt (by linarith)⟩),
        case3PeriodicPotential_zero j_x γ, ?_, ?_, ?_⟩
      · have hd := case3PeriodicPotential_hasDerivAt_zero hj hγ
        rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)]
      · intro x hx
        exact case3PeriodicPotential_pos_Ioo hj hγ ⟨hx.1, hx.2.trans_lt (by linarith)⟩
      · intro x hx
        rw [derivWithin_derivWithin_Ioc_eq_of_contDiffOn isOpen_Ioo
          (fun _ hy ↦ ⟨hy.1, hy.2.trans_lt (by linarith)⟩) hC2_Ioo x hx]
        exact case3PeriodicPotential_ode_Ioo hj hγ ⟨hx.1, hx.2.trans_lt (by linarith)⟩
    have hda_ext : derivWithin D_ext (Icc 0 (case3HalfPeriod j_x γ))
        (case3HalfPeriod j_x γ) = 0 := by
      have hd := case3PeriodicPotential_deriv_at_halfPeriod hj hγ
      exact hd.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc ha (case3HalfPeriod j_x γ) (right_mem_Icc.mpr ha.le))
    have hzeros : ∀ n : ℤ,
        D_ext (2 * ↑n * case3HalfPeriod j_x γ) = 0 ∧
        deriv D_ext (2 * ↑n * case3HalfPeriod j_x γ) = 0 := by
      intro n
      have hshift : D_ext (2 * ↑n * case3HalfPeriod j_x γ) = D_ext 0 := by
        have h1 := hper.int_mul_eq n
        have heq : (n : ℝ) * (2 * case3HalfPeriod j_x γ) =
            2 * ↑n * case3HalfPeriod j_x γ := by ring
        rwa [heq] at h1
      have hd0 := case3PeriodicPotential_hasDerivAt_zero hj hγ
      have hsub : (D_ext ∘ fun y : ℝ ↦ y - 2 * ↑n * case3HalfPeriod j_x γ) = D_ext := by
        ext y
        have h1 := hper.sub_int_mul_eq (x := y) n
        have h2 : y - (n : ℝ) * (2 * case3HalfPeriod j_x γ) =
            y - 2 * ↑n * case3HalfPeriod j_x γ := by ring
        rwa [h2] at h1
      have hd_n : HasDerivAt D_ext 0 (2 * ↑n * case3HalfPeriod j_x γ) := by
        have hcomp := hd0.comp_of_eq (2 * ↑n * case3HalfPeriod j_x γ)
          ((hasDerivAt_id' (2 * ↑n * case3HalfPeriod j_x γ)).sub_const
            (2 * ↑n * case3HalfPeriod j_x γ))
          (sub_self (2 * ↑n * case3HalfPeriod j_x γ)).symm
        rw [hsub, mul_one] at hcomp
        exact hcomp
      exact ⟨hshift ▸ case3PeriodicPotential_zero j_x γ, hd_n.deriv⟩
    have hode : ∀ x : ℝ, (∀ n : ℤ, x ≠ 2 * ↑n * case3HalfPeriod j_x γ) →
        ContDiffAt ℝ 2 D_ext x ∧
        0 < D_ext x ∧
        deriv (deriv D_ext) x =
          j_x * (6 * Real.sqrt (D_ext x) + 2 / Real.sqrt (D_ext x) - 4 * γ) := by
      let a := case3HalfPeriod j_x γ
      have h2a : 0 < 2 * a := mul_pos two_pos ha
      have hC2_Ioo := case3PeriodicPotential_contDiffOn_two_Ioo hj hγ
      intro x hx
      let n := ⌊x / (2 * a)⌋
      let t := x - (2 * a) * ↑n
      have ht_mem : t ∈ Ico 0 (2 * a) := by
        have hfl := Int.floor_le (x / (2 * a))
        have hlt := Int.lt_floor_add_one (x / (2 * a))
        have h1 : (↑n : ℝ) * (2 * a) ≤ x := (le_div_iff₀ h2a).mp hfl
        have h2 : x < (↑n + 1) * (2 * a) := (div_lt_iff₀ h2a).mp hlt
        exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht_mem.1 with ht0 | hpos
        · have hxeq : x = 2 * ↑n * a := by dsimp only [t] at ht0; linarith
          exact absurd hxeq (hx n)
        · exact hpos
      have ht_Ioo : t ∈ Ioo 0 (2 * a) := ⟨ht_pos, ht_mem.2⟩
      have hshift : ∀ y : ℝ, D_ext (y - (2 * a) * ↑n) = D_ext y := by
        intro y
        have h1 := hper.sub_int_mul_eq (x := y) n
        have h2 : y - (n : ℝ) * (2 * a) = y - (2 * a) * ↑n := by ring
        rwa [h2] at h1
      have h_eq_fun : (fun y : ℝ ↦ D_ext (y - (2 * a) * ↑n)) = D_ext := funext hshift
      have hC2_t : ContDiffAt ℝ 2 D_ext t :=
        hC2_Ioo.contDiffAt (isOpen_Ioo.mem_nhds ht_Ioo)
      have hsub_c2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ y - (2 * a) * ↑n) x :=
        contDiffAt_id.sub contDiffAt_const
      have hC2_x : ContDiffAt ℝ 2 D_ext x := by
        rw [← h_eq_fun]
        exact hC2_t.comp x hsub_c2
      have hDx_eq : D_ext x = D_ext t := (hshift x).symm
      have hpos_x : 0 < D_ext x := hDx_eq ▸ case3PeriodicPotential_pos_Ioo hj hγ ht_Ioo
      have hdd_eq : deriv (deriv D_ext) x = deriv (deriv D_ext) t := by
        have hd1 : ∀ y : ℝ, deriv D_ext y = deriv D_ext (y - (2 * a) * ↑n) := by
          intro y
          have hdiff_y : DifferentiableAt ℝ D_ext (y - (2 * a) * ↑n) :=
            hC1.differentiable (by norm_num) (y - (2 * a) * ↑n)
          have hsub_d : HasDerivAt (fun u : ℝ ↦ u - (2 * a) * ↑n) 1 y := by
            simpa only [sub_zero] using (hasDerivAt_id' y).sub_const ((2 * a) * ↑n)
          have hcomp := hdiff_y.hasDerivAt.comp y hsub_d
          rw [Function.comp_def] at hcomp
          simp only [h_eq_fun, mul_one] at hcomp
          exact hcomp.deriv
        have hd_fun : (deriv D_ext ∘ fun y : ℝ ↦ y - (2 * a) * ↑n) = deriv D_ext := by
          ext y; exact (hd1 y).symm
        have hd_diff_t : DifferentiableAt ℝ (deriv D_ext) t :=
          (hasDerivAt_of_contDiffOn_two_Ioo hC2_Ioo ht_Ioo).2.differentiableAt
        have hsub_d : HasDerivAt (fun u : ℝ ↦ u - (2 * a) * ↑n) 1 x := by
          simpa only [sub_zero] using (hasDerivAt_id' x).sub_const ((2 * a) * ↑n)
        have hcomp := hd_diff_t.hasDerivAt.comp_of_eq x hsub_d rfl
        rw [hd_fun, mul_one] at hcomp
        exact hcomp.deriv
      refine ⟨hC2_x, hpos_x, ?_⟩
      rw [hdd_eq, hDx_eq]
      exact case3PeriodicPotential_ode_Ioo hj hγ ht_Ioo
    refine ⟨D_ext, hD_ext, hDa_ext, hda_ext, hper, hC1, hzeros, hode, ?_⟩
    intro a' D' hD' hda'
    exact eqOn_Icc_of_isEffectivePotentialBoundedIVP hj hγ hD_ext hDa_ext hD' hda'

end Papers.arxiv_2505_02155

end
