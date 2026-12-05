module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00431.PhasePlaneShooting

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Shooting Existence for Nonzero Spectral Parameters (`λ ∈ (0, π²)` and `λ < 0`)

Constructs symmetric positive solutions `IsSymmPosMooreNehariSol p lam h u` for
all `h ∈ (0, 1)`, `λ ∈ (0, π²)` (`exists_isSymmPosMooreNehariSol_of_pos_lam`)
and all `h ∈ (0, 1)`, `λ < 0` (`exists_isSymmPosMooreNehariSol_of_neg_lam`),
together with non-vacuity and negative witnesses.

## Main declarations

* `exists_isSymmPosMooreNehariSol_of_pos_lam`: symmetric positive shooting
  existence for `λ ∈ (0, π²)` and `h ∈ (0, 1)`.
* `exists_isSymmPosMooreNehariSol_of_neg_lam`: symmetric positive shooting
  existence for `λ < 0` and `h ∈ (0, 1)`.
* `exists_phasePlane_witnesses`, `not_isMooreNehariSol_const_pos`:
  `[Nontrivial]` non-vacuity and negative witnesses.

## Source correspondence

- `LGMHZ_25.tex`:
  - Section 2.1 (`\label{sec2.1}`, eqs. `(2.5)`–`(2.8)`):
    `exists_isSymmPosMooreNehariSol_of_neg_lam`.
  - Section 2.2 (`\label{sec2.2}`, eqs. `(ii.13)`–`(ii.16)`):
    `exists_isSymmPosMooreNehariSol_of_pos_lam`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2505_00431

/-! ### 1. Symmetric Shooting Construction for `λ ∈ (0, π²)` -/

private lemma continuousOn_nonlinearAngleTime_of_pos {p lam θ : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) :
    ContinuousOn (nonlinearAngleTime p lam θ) (Ioi 0) := by
  intro uEll huEll
  have hD_pos : ∀ s ∈ Ico (0 : ℝ) 1,
      0 < Real.tan θ ^ 2 + 1 - s ^ 2 +
        2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := fun s hs ↦ by
    have h1 : 0 ≤ Real.tan θ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * uEll ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
      have hp1 : 0 < p + 1 := by linarith
      have hu_nn : 0 ≤ uEll ^ (p - 1) := Real.rpow_nonneg (mem_Ioi.mp huEll).le _
      have hs1 : 0 ≤ 1 - s ^ (p + 1) :=
        sub_nonneg.mpr (Real.rpow_le_one hs.1 hs.2.le (by linarith))
      positivity
    nlinarith [hs.1, hs.2]
  rw [ContinuousWithinAt, nonlinearAngleTime_def]
  refine tendsto_const_nhds.mul ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun s ↦ (Real.sqrt (1 - s ^ 2))⁻¹) ?_ ?_
    intervalIntegrable_inv_sqrt_one_sub_sq_01 ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hi : IntervalIntegrable (fun s ↦ (Real.sqrt (Real.tan θ ^ 2 + 1 - s ^ 2 +
        2 * u ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))⁻¹) volume 0 1 := by
      refine intervalIntegrable_inv_sqrt_of_lb le_rfl zero_le_one le_rfl one_pos ?_ ?_
      · exact ((continuousOn_const.sub (continuousOn_id.pow 2)).add
          (continuousOn_const.mul (continuousOn_const.sub
            (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))))
      · intro s hs
        have h1 : 0 ≤ Real.tan θ ^ 2 := sq_nonneg _
        have h2 : 0 ≤ 2 * u ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
          have hp1 : 0 < p + 1 := by linarith
          have hu_nn : 0 ≤ u ^ (p - 1) := Real.rpow_nonneg (mem_Ioi.mp hu).le _
          have hs1 : 0 ≤ 1 - s ^ (p + 1) :=
            sub_nonneg.mpr (Real.rpow_le_one hs.1.le hs.2.le (by linarith))
          positivity
        linarith
    rw [intervalIntegrable_iff] at hi
    exact hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h1 : 0 ≤ Real.tan θ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * u ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
      have hp1 : 0 < p + 1 := by linarith
      have hu_nn : 0 ≤ u ^ (p - 1) := Real.rpow_nonneg (mem_Ioi.mp hu).le _
      have hs1' : 0 ≤ 1 - s ^ (p + 1) :=
        sub_nonneg.mpr (Real.rpow_le_one hs.1.le hs.2.le (by linarith))
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.mpr hs1) (Real.sqrt_le_sqrt (by linarith))
  · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hcont : ContinuousAt (fun u : ℝ ↦ Real.tan θ ^ 2 + 1 - s ^ 2 +
        2 * u ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) uEll :=
      continuousAt_const.add (((continuousAt_const.mul
        (Real.continuousAt_rpow_const uEll (p - 1) (Or.inl (mem_Ioi.mp huEll).ne'))).div_const
        _).mul continuousAt_const)
    exact ((hcont.sqrt.inv₀ (Real.sqrt_pos.mpr (hD_pos s ⟨hs.1.le, hs.2⟩)).ne').tendsto).mono_left
      nhdsWithin_le_nhds

/-- For `1 < p`, `0 < lam < π²`, and `h ∈ (0, 1)`, there exists a symmetric positive solution of
the Moore–Nehari boundary value problem, constructed by gluing `nonlinearOrbitByPeak p lam u₀`
with `linearPosOrbit lam R (1 / 2)` at `(1 - h) / 2` and `(1 + h) / 2`. -/
theorem exists_isSymmPosMooreNehariSol_of_pos_lam {p lam h : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hh : h ∈ Ioo (0 : ℝ) 1) (hlt : lam < Real.pi ^ 2) :
    ∃ u : ℝ → ℝ, IsSymmPosMooreNehariSol p lam h u := by
  let θ : ℝ := h * Real.sqrt lam / 2
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hθ_mem : θ ∈ Ico (0 : ℝ) (Real.pi / 2) := by
    have hsq_lt_pi : Real.sqrt lam < Real.pi := by
      rw [← Real.sqrt_sq Real.pi_pos.le]
      exact Real.sqrt_lt_sqrt hlam.le hlt
    refine ⟨div_nonneg (mul_nonneg hh.1.le hsq_pos.le) (by norm_num), ?_⟩
    dsimp [θ]
    nlinarith [hh.2, Real.pi_pos]
  have hT_target : 0 < (1 - h) / 2 := by linarith [hh.2]
  have hT_lim : (1 - h) / 2 < (Real.pi / 2 - θ) / Real.sqrt lam := by
    have hsq_lt_pi : Real.sqrt lam < Real.pi := by
      rw [← Real.sqrt_sq Real.pi_pos.le]
      exact Real.sqrt_lt_sqrt hlam.le hlt
    rw [lt_div_iff₀ hsq_pos]
    dsimp [θ]
    nlinarith [Real.pi_pos]
  have hcont_ang := continuousOn_nonlinearAngleTime_of_pos (θ := θ) hp hlam
  have himg : (1 - h) / 2 ∈ nonlinearAngleTime p lam θ '' Ioi 0 := by
    have h1 : ∃ u₁ ∈ Ioi (0 : ℝ), (1 - h) / 2 ≤ nonlinearAngleTime p lam θ u₁ := by
      obtain ⟨u₁, hu₁_gt, hu₁_lt⟩ :=
        (((tendsto_nonlinearAngleTime_nhdsGT_zero hp hlam hθ_mem).eventually
          (lt_mem_nhds hT_lim)).and self_mem_nhdsWithin).exists
      exact ⟨u₁, hu₁_lt, hu₁_gt.le⟩
    have h2 : ∃ u₂ ∈ Ioi (0 : ℝ), nonlinearAngleTime p lam θ u₂ ≤ (1 - h) / 2 := by
      obtain ⟨u₂, hu₂_lt, hu₂_gt⟩ :=
        (((tendsto_nonlinearAngleTime_atTop (theta := θ) hp hlam).eventually
          (gt_mem_nhds hT_target)).and (eventually_gt_atTop 0)).exists
      exact ⟨u₂, hu₂_gt, hu₂_lt.le⟩
    obtain ⟨u₁, hu₁, hge⟩ := h1
    obtain ⟨u₂, hu₂, hle⟩ := h2
    rcases le_total u₁ u₂ with h12 | h21
    · obtain ⟨uEll, huEll, huEll_eq⟩ := intermediate_value_Icc' h12
        (hcont_ang.mono (fun _ hx ↦ hu₁.trans_le hx.1)) ⟨hle, hge⟩
      exact ⟨uEll, hu₁.trans_le huEll.1, huEll_eq⟩
    · obtain ⟨uEll, huEll, huEll_eq⟩ := intermediate_value_Icc h21
        (hcont_ang.mono (fun _ hx ↦ hu₂.trans_le hx.1)) ⟨hle, hge⟩
      exact ⟨uEll, hu₂.trans_le huEll.1, huEll_eq⟩
  obtain ⟨uEll, huEll, hT_ang⟩ := himg
  let vEll : ℝ := Real.sqrt lam * Real.tan θ * uEll
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ_mem.1], hθ_mem.2⟩
  have hvEll_pos : 0 < vEll := by
    dsimp [vEll]
    have hθ_pos : 0 < θ := by dsimp [θ]; exact div_pos (mul_pos hh.1 hsq_pos) (by norm_num)
    have htan_pos : 0 < Real.tan θ := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos
        (by linarith [hθ_mem.2, Real.pi_pos])) hcos_pos
    exact mul_pos (mul_pos hsq_pos htan_pos) huEll
  let E_target : ℝ := nonlinearEnergy p lam uEll vEll
  have hE_cont : ContinuousOn (fun u : ℝ ↦ nonlinearEnergy p lam u 0) (Ici uEll) := by
    intro u _
    have hc : ContinuousAt (fun t : ℝ ↦ lam * t ^ 2 / 2 + t ^ (p + 1) / (p + 1)) u :=
      ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const _).add
        ((Real.continuousAt_rpow_const u (p + 1) (Or.inr (by linarith))).div_const _)
    exact (hc.congr (by filter_upwards with t; simp [nonlinearEnergy_apply])).continuousWithinAt
  have hE_lim : Tendsto (fun u : ℝ ↦ nonlinearEnergy p lam u 0) atTop atTop := by
    have h_eq : (fun u : ℝ ↦ nonlinearEnergy p lam u 0) =
        fun u : ℝ ↦ lam * u ^ 2 / 2 + u ^ (p + 1) / (p + 1) := by
      ext u; simp [nonlinearEnergy_apply]
    rw [h_eq]
    have h2 : Tendsto (fun u : ℝ ↦ u ^ (p + 1) / (p + 1)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < p + 1)).atTop_div_const (by linarith : 0 < p + 1)
    refine tendsto_atTop_mono' atTop ?_ h2
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u _
    have hnn : 0 ≤ lam * u ^ 2 / 2 := by positivity
    linarith
  have hE_uEll_le : nonlinearEnergy p lam uEll 0 ≤ E_target := by
    change nonlinearEnergy p lam uEll 0 ≤ nonlinearEnergy p lam uEll vEll
    rw [nonlinearEnergy_apply, nonlinearEnergy_apply]
    nlinarith [sq_nonneg vEll]
  obtain ⟨uB, huB_ge, huB_gt⟩ :=
    ((hE_lim.eventually (eventually_ge_atTop E_target)).and (eventually_ge_atTop uEll)).exists
  obtain ⟨u₀, hu₀_mem, hE_eq⟩ := intermediate_value_Icc huB_gt
    (hE_cont.mono Icc_subset_Ici_self) ⟨hE_uEll_le, huB_ge⟩
  have hu₀_pos : 0 < u₀ := (mem_Ioi.mp huEll).trans_le hu₀_mem.1
  have huEll_lt_u₀ : uEll < u₀ := by
    rcases eq_or_lt_of_le hu₀_mem.1 with heq | hlt_u
    · exfalso
      have h_e' : nonlinearEnergy p lam uEll 0 = E_target := by
        rw [heq]; exact hE_eq
      change nonlinearEnergy p lam uEll 0 = nonlinearEnergy p lam uEll vEll at h_e'
      simp only [nonlinearEnergy_apply] at h_e'
      nlinarith [sq_pos_of_pos hvEll_pos]
    · exact hlt_u
  have h_vel_eq : nonlinearVelTime p lam uEll vEll = (1 - h) / 2 := by
    rw [nonlinearVelTime_eq_nonlinearAngleTime hlam huEll, hT_ang]
  obtain ⟨hxEll_mem, huL_xEll, hduL_xEll⟩ :=
    nonlinearOrbitByPeak_eval_at_velTime hp hu₀_pos (Or.inl hlam.le) huEll huEll_lt_u₀
      hvEll_pos hE_eq.symm
  rw [h_vel_eq] at hxEll_mem huL_xEll hduL_xEll
  let R : ℝ := uEll / Real.cos θ
  have hR_pos : 0 < R := div_pos huEll hcos_pos
  have hconn := linearPosOrbit_connection (lam := lam) (h := h) (R := R) (theta0 := θ)
    (theta1 := θ) hlam (by dsimp [θ]; ring)
  have hxm_eq : (1 - h) / 2 + θ / Real.sqrt lam = 1 / 2 := by
    dsimp [θ]; field_simp [hsq_pos.ne']; ring
  rw [hxm_eq] at hconn
  obtain ⟨hcL, hdcL, hcR, hdcR⟩ := hconn
  have hR_cos : R * Real.cos θ = uEll := by
    dsimp [R]; rw [div_mul_cancel₀ _ hcos_pos.ne']
  have hR_sin : Real.sqrt lam * (R * Real.sin θ) = vEll := by
    dsimp [R, vEll]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
  let uM : ℝ → ℝ := fun x ↦ linearPosOrbit lam R (1 / 2) x
  have hM_c1 : ContDiff ℝ 1 uM :=
    contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  refine isSymmPosMooreNehariSol_of_symm_glue hp ⟨hh.1.le, hh.2⟩ hu₀_pos (Or.inl hlam.le) rfl
    (by linarith [hxEll_mem.2]) uM hM_c1
    (fun x _ ↦ by
      change HasDerivAt (deriv (linearPosOrbit lam R (1 / 2)))
        (-(lam * linearPosOrbit lam R (1 / 2) x)) x
      exact (linearPosOrbit_second_hasDerivAt hlam R (1 / 2) x).congr_deriv (by ring))
    (fun x hx ↦ by
      change 0 < linearPosOrbit lam R (1 / 2) x
      rw [linearPosOrbit_apply]
      refine mul_pos hR_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
      · have : -θ ≤ Real.sqrt lam * (x - 1 / 2) := by dsimp [θ]; nlinarith [hx.1, hsq_pos]
        linarith [hθ_mem.2, Real.pi_pos]
      · have : Real.sqrt lam * (x - 1 / 2) ≤ θ := by dsimp [θ]; nlinarith [hx.2, hsq_pos]
        linarith [hθ_mem.2, Real.pi_pos])
    (fun x _ ↦ by
      change linearPosOrbit lam R (1 / 2) (1 - x) = linearPosOrbit lam R (1 / 2) x
      rw [linearPosOrbit_apply, linearPosOrbit_apply,
        show Real.sqrt lam * (1 - x - 1 / 2) = -(Real.sqrt lam * (x - 1 / 2)) by ring,
        Real.cos_neg])
    (by change nonlinearOrbitByPeak p lam u₀ ((1 - h) / 2) =
          linearPosOrbit lam R (1 / 2) ((1 - h) / 2)
        rw [huL_xEll, hcL, hR_cos])
    (by change linearPosOrbit lam R (1 / 2) ((1 + h) / 2) =
          nonlinearOrbitByPeak p lam u₀ ((1 - h) / 2)
        rw [huL_xEll, hcR, hR_cos])
    (by change nonlinearOrbitByPeakDeriv p lam u₀ ((1 - h) / 2) =
          deriv (linearPosOrbit lam R (1 / 2)) ((1 - h) / 2)
        rw [hduL_xEll, hdcL, hR_sin])
    (by change deriv (linearPosOrbit lam R (1 / 2)) ((1 + h) / 2) =
          -nonlinearOrbitByPeakDeriv p lam u₀ ((1 - h) / 2)
        rw [hduL_xEll, hdcR, hR_sin])

/-! ### 2. Symmetric Shooting Construction for `λ < 0` -/

private lemma negSlope_properties {lam h : ℝ} (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    0 < linearNegSymmSlope lam h ∧ linearNegSymmSlope lam h ^ 2 < -lam := by
  have hm_eq := linearNegSymmSlope_eq_sqrt_neg_mul_tanh hlam hh.1.le
  have hsq_pos : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hm_pos : 0 < linearNegSymmSlope lam h := by
    rw [hm_eq]
    refine mul_pos hsq_pos ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos (half_pos hh.1) hsq_pos)) (Real.cosh_pos _)
  have hm_sq_lt : linearNegSymmSlope lam h ^ 2 < -lam := by
    rw [hm_eq, mul_pow, Real.sq_sqrt (neg_pos.mpr hlam).le]
    have h_th_lt : Real.tanh (h / 2 * Real.sqrt (-lam)) < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
      have hexp : 0 < Real.exp (-(h / 2 * Real.sqrt (-lam))) := Real.exp_pos _
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith
    have h_th_nn : 0 ≤ Real.tanh (h / 2 * Real.sqrt (-lam)) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (half_pos hh.1).le hsq_pos.le))
        (Real.cosh_pos _).le
    have h_sq_lt : Real.tanh (h / 2 * Real.sqrt (-lam)) ^ 2 < 1 := by nlinarith
    nlinarith [neg_pos.mpr hlam]
  exact ⟨hm_pos, hm_sq_lt⟩

private lemma continuousWithinAt_nonlinearVelTime_slope {p lam m uEll_ho u₁ : ℝ}
    (hp : 1 < p) (huEll_ho_pos : 0 < uEll_ho)
    (h_base : 0 < m ^ 2 + lam + 2 / (p + 1) * u₁ ^ (p - 1)) (hu₁ : u₁ ∈ Ioi uEll_ho) :
    ContinuousWithinAt (fun u ↦ nonlinearVelTime p lam u (m * u)) (Ioi uEll_ho) u₁ := by
  let C₀ : ℝ := (m ^ 2 + lam + 2 / (p + 1) * u₁ ^ (p - 1)) / 2
  have hC₀ : 0 < C₀ := half_pos h_base
  have hC_cont : ContinuousAt
      (fun u : ℝ ↦ m ^ 2 + lam + 2 / (p + 1) * u ^ (p - 1)) u₁ :=
    continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_rpow_const u₁ (p - 1) (Or.inl (huEll_ho_pos.trans hu₁).ne')))
  have hevC : ∀ᶠ u in 𝓝[Ioi uEll_ho] u₁,
      C₀ < m ^ 2 + lam + 2 / (p + 1) * u ^ (p - 1) :=
    (hC_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (half_lt_self h_base))
  rw [ContinuousWithinAt]
  have h_vel_fn : (fun u ↦ nonlinearVelTime p lam u (m * u)) =ᶠ[𝓝[Ioi uEll_ho] u₁]
      fun u ↦ ∫ s in (0 : ℝ)..1, (Real.sqrt (m ^ 2 + nonlinearKernel p lam u s))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_pos : 0 < u := huEll_ho_pos.trans hu
    rw [nonlinearVelTime_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_pow, mul_div_cancel_right₀ _ (sq_pos_of_pos hu_pos).ne']
  rw [tendsto_congr' h_vel_fn]
  have h_at_u₁ : nonlinearVelTime p lam u₁ (m * u₁) =
      ∫ s in (0 : ℝ)..1, (Real.sqrt (m ^ 2 + nonlinearKernel p lam u₁ s))⁻¹ := by
    rw [nonlinearVelTime_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_pow, mul_div_cancel_right₀ _ (sq_pos_of_pos (huEll_ho_pos.trans hu₁)).ne']
  rw [h_at_u₁]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun s ↦ (Real.sqrt C₀)⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹) ?_ ?_
    (intervalIntegrable_inv_sqrt_one_sub_sq_01.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin, hevC] with u hu hCu
    have hu_pos : 0 < u := huEll_ho_pos.trans hu
    have hi : IntervalIntegrable
        (fun s ↦ (Real.sqrt (m ^ 2 + nonlinearKernel p lam u s))⁻¹) volume 0 1 := by
      refine intervalIntegrable_inv_sqrt_of_lb le_rfl zero_le_one le_rfl hC₀ ?_ ?_
      · have h_eq : (fun s ↦ m ^ 2 + nonlinearKernel p lam u s) =
            fun s ↦ m ^ 2 + (lam * (1 - s ^ 2) +
              2 / (p + 1) * u ^ (p - 1) * (1 - s ^ (p + 1))) := by
          ext s; simp [nonlinearKernel_apply]
        rw [h_eq]
        exact continuousOn_const.add
          ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).add
            (continuousOn_const.mul (continuousOn_const.sub
              (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))))
      · intro s hs
        have hK := nonlinearKernel_lb_of_one_lt (lam := lam) hp hu_pos (Ioo_subset_Icc_self hs)
        have hs1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have h_m_sq : m ^ 2 * (1 - s ^ 2) ≤ m ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg m]
        nlinarith
    rw [intervalIntegrable_iff] at hi
    exact hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hevC] with u hu hCu
    have hu_pos : 0 < u := huEll_ho_pos.trans hu
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hK := nonlinearKernel_lb_of_one_lt (lam := lam) hp hu_pos (Ioo_subset_Icc_self hs)
    have h_m_sq : m ^ 2 * (1 - s ^ 2) ≤ m ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg m]
    have h_lb : C₀ * (1 - s ^ 2) ≤ m ^ 2 + nonlinearKernel p lam u s := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ← mul_inv, ← Real.sqrt_mul hC₀.le]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hC₀ hs1)) (Real.sqrt_le_sqrt h_lb)
  · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hK :=
      nonlinearKernel_lb_of_one_lt (lam := lam) hp (huEll_ho_pos.trans hu₁) (Ioo_subset_Icc_self hs)
    have h_m_sq : m ^ 2 * (1 - s ^ 2) ≤ m ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg m]
    have h_pos : 0 < m ^ 2 + nonlinearKernel p lam u₁ s := by nlinarith
    have hcontK : ContinuousAt (fun u : ℝ ↦ m ^ 2 + nonlinearKernel p lam u s) u₁ := by
      simp only [nonlinearKernel_apply]
      exact continuousAt_const.add (continuousAt_const.add ((continuousAt_const.mul
        (Real.continuousAt_rpow_const u₁ (p - 1)
          (Or.inl (huEll_ho_pos.trans hu₁).ne'))).mul continuousAt_const))
    exact ((hcontK.sqrt.inv₀ (Real.sqrt_pos.mpr h_pos).ne').tendsto).mono_left nhdsWithin_le_nhds

/-- For `1 < p`, `lam < 0`, and `h ∈ (0, 1)`, there exists a symmetric positive solution of the
Moore–Nehari boundary value problem, constructed by gluing `nonlinearOrbitByPeak p lam u₀` with
`linearNegSymmOrbit lam uPlus` at `(1 - h) / 2` and `(1 + h) / 2` along
`v = ± linearNegSymmSlope lam h * u`. -/
theorem exists_isSymmPosMooreNehariSol_of_neg_lam {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃ u : ℝ → ℝ, IsSymmPosMooreNehariSol p lam h u := by
  let m : ℝ := linearNegSymmSlope lam h
  obtain ⟨hm_pos, hm_sq_lt⟩ := negSlope_properties hlam hh
  let uEll_ho : ℝ := ((-lam - m ^ 2) * (p + 1) / 2) ^ (1 / (p - 1))
  have h_neg_coef : 0 < -lam - m ^ 2 := by linarith
  have huEll_ho_pos : 0 < uEll_ho :=
    Real.rpow_pos_of_pos (div_pos (mul_pos h_neg_coef (by linarith)) (by norm_num)) _
  have huEll_ho_pow : uEll_ho ^ (p - 1) = (-lam - m ^ 2) * (p + 1) / 2 := by
    dsimp [uEll_ho]
    rw [← Real.rpow_mul (div_pos (mul_pos h_neg_coef (by linarith)) (by norm_num)).le,
      one_div_mul_cancel (sub_pos.mpr hp).ne', Real.rpow_one]
  let gm : ℝ → ℝ := fun u ↦ (m ^ 2 + lam) * u ^ 2 / 2 + u ^ (p + 1) / (p + 1)
  have hgm_ho : gm uEll_ho = 0 := by
    have hp1 : p + 1 ≠ 0 := by linarith
    have hpow : uEll_ho ^ (p + 1) = uEll_ho ^ 2 * uEll_ho ^ (p - 1) := by
      conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
      rw [Real.rpow_add huEll_ho_pos, Real.rpow_two]
    dsimp [gm]; rw [hpow, huEll_ho_pow]; field_simp [hp1]; ring
  have hgm_cont : ContinuousOn gm (Ici 0) :=
    ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const _).add
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).div_const _)
  have hgm_smono : StrictMonoOn gm (Ici uEll_ho) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hu₁_pos : 0 < u₁ := huEll_ho_pos.trans_le hu₁
    have h_cont : ContinuousOn gm (Icc u₁ u₂) := hgm_cont.mono fun _ hx ↦ hu₁_pos.le.trans hx.1
    have h_deriv : ∀ t ∈ Ioo u₁ u₂, HasDerivAt gm ((m ^ 2 + lam) * t + t ^ p) t := fun t ht ↦ by
      have ht_pos : 0 < t := hu₁_pos.trans ht.1
      have hp1 : p + 1 ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun x : ℝ ↦ (m ^ 2 + lam) * x ^ 2 / 2) ((m ^ 2 + lam) * t) t :=
        (((hasDerivAt_pow 2 t).const_mul (m ^ 2 + lam)).div_const 2).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (p + 1) / (p + 1)) (t ^ p) t := by
        have hr := (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl ht_pos.ne')).div_const (p + 1)
        rw [show (p + 1) - 1 = p by ring] at hr
        exact hr.congr_deriv (by field_simp [hp1])
      exact hd1.add hd2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gm (fun t ↦ (m ^ 2 + lam) * t + t ^ p)
      hlt h_cont h_deriv
    have hξ_pos : 0 < ξ := hu₁_pos.trans hξ.1
    have hξ_gt : uEll_ho < ξ := (mem_Ici.mp hu₁).trans_lt hξ.1
    have hξ_pow : uEll_ho ^ (p - 1) < ξ ^ (p - 1) :=
      Real.rpow_lt_rpow huEll_ho_pos.le hξ_gt (sub_pos.mpr hp)
    rw [huEll_ho_pow] at hξ_pow
    have hξ_eq : ξ ^ p = ξ * ξ ^ (p - 1) := by
      conv_lhs => rw [show p = (1 : ℝ) + (p - 1) by ring]
      rw [Real.rpow_add hξ_pos, Real.rpow_one]
    have h_2p : (1 : ℝ) < (p + 1) / 2 := by linarith
    have h_deriv_pos : 0 < (m ^ 2 + lam) * ξ + ξ ^ p := by
      rw [hξ_eq]; nlinarith [mul_lt_mul_of_pos_left h_2p h_neg_coef]
    have h1 := (div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm
    linarith [mul_pos h_deriv_pos (sub_pos.mpr hlt)]
  let g0 : ℝ → ℝ := fun u ↦ nonlinearEnergy p lam u 0
  have hg0_cont : ContinuousOn g0 (Ici 0) := by
    intro u _
    have hc : ContinuousAt (fun t : ℝ ↦ lam * t ^ 2 / 2 + t ^ (p + 1) / (p + 1)) u :=
      ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const _).add
        ((Real.continuousAt_rpow_const u (p + 1) (Or.inr (by linarith))).div_const _)
    exact (hc.congr (by filter_upwards with t; simp [g0, nonlinearEnergy_apply])).continuousWithinAt
  have hg0_ho : g0 (homoclinicPeak p lam) = 0 := nonlinearEnergy_homoclinicPeak_zero hp hlam
  have hg0_pos : ∀ u₀ > homoclinicPeak p lam, 0 < g0 u₀ := fun u₀ hu₀ ↦ by
    have hu₀_pos : 0 < u₀ := (homoclinicPeak_pos hp hlam).trans hu₀
    have hpow : u₀ ^ (p + 1) = u₀ ^ 2 * u₀ ^ (p - 1) := by
      conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
      rw [Real.rpow_add hu₀_pos, Real.rpow_two]
    have hcoef := nonlinearKernel_peak_coeff_pos hp hu₀_pos (Or.inr hu₀)
    change 0 < nonlinearEnergy p lam u₀ 0
    rw [nonlinearEnergy_apply, hpow, zero_pow two_ne_zero]
    have hmul : 0 < u₀ ^ 2 * (lam / 2 + u₀ ^ (p - 1) / (p + 1)) := by
      refine mul_pos (sq_pos_of_pos hu₀_pos) ?_
      have hid : lam / 2 + u₀ ^ (p - 1) / (p + 1) =
          (lam + 2 / (p + 1) * u₀ ^ (p - 1)) / 2 := by ring
      linarith
    have heq_e : 0 / 2 + lam * u₀ ^ 2 / 2 + u₀ ^ 2 * u₀ ^ (p - 1) / (p + 1) =
        u₀ ^ 2 * (lam / 2 + u₀ ^ (p - 1) / (p + 1)) := by ring
    linarith
  have hg0_lim : Tendsto g0 atTop atTop := by
    have h_fac : Tendsto (fun u : ℝ ↦ lam / 2 + u ^ (p - 1) / (p + 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ (lam / 2)
        ((tendsto_rpow_atTop (sub_pos.mpr hp)).atTop_div_const (by linarith : 0 < p + 1))
    have h_ev : ∀ᶠ u : ℝ in atTop, u ^ 2 ≤ g0 u := by
      filter_upwards [eventually_gt_atTop 0, h_fac.eventually_ge_atTop 1] with u hu hge1
      have hpow : u ^ (p + 1) = u ^ 2 * u ^ (p - 1) := by
        conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
        rw [Real.rpow_add hu, Real.rpow_two]
      change u ^ 2 ≤ nonlinearEnergy p lam u 0
      rw [nonlinearEnergy_apply, hpow, zero_pow two_ne_zero]
      have heq_u : 0 / 2 + lam * u ^ 2 / 2 + u ^ 2 * u ^ (p - 1) / (p + 1) =
          u ^ 2 * (lam / 2 + u ^ (p - 1) / (p + 1)) := by ring
      rw [heq_u]
      nlinarith [sq_nonneg u]
    exact tendsto_atTop_mono' atTop h_ev (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  let u₀_of : ℝ → ℝ := fun uEll ↦
    sSup {u : ℝ | homoclinicPeak p lam ≤ u ∧ g0 u ≤ gm uEll}
  have hg0_smono : StrictMonoOn g0 (Ici (homoclinicPeak p lam)) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hu₁_pos : 0 < u₁ := (homoclinicPeak_pos hp hlam).trans_le hu₁
    have h_cont : ContinuousOn g0 (Icc u₁ u₂) := hg0_cont.mono fun _ hx ↦ hu₁_pos.le.trans hx.1
    have h_deriv : ∀ t ∈ Ioo u₁ u₂, HasDerivAt g0 (lam * t + t ^ p) t := fun t ht ↦ by
      have ht_pos : 0 < t := hu₁_pos.trans ht.1
      have hp1 : p + 1 ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ 2 / 2) (lam * t) t :=
        (((hasDerivAt_pow 2 t).const_mul lam).div_const 2).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (p + 1) / (p + 1)) (t ^ p) t := by
        have hr := (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl ht_pos.ne')).div_const (p + 1)
        rw [show (p + 1) - 1 = p by ring] at hr
        exact hr.congr_deriv (by field_simp [hp1])
      have hd := (hd1.add hd2).const_add (0 ^ 2 / 2)
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      simp [g0, nonlinearEnergy_apply]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g0 (fun t ↦ lam * t + t ^ p) hlt
      h_cont h_deriv
    have hξ_pos : 0 < ξ := hu₁_pos.trans hξ.1
    have h_cen_lt : nonlinearCenter p lam < ξ :=
      (nonlinearCenter_lt_homoclinicPeak hp hlam).trans_le (hu₁.trans hξ.1.le)
    have hξ_pow : nonlinearCenter p lam ^ (p - 1) < ξ ^ (p - 1) :=
      Real.rpow_lt_rpow (nonlinearCenter_pos hlam).le h_cen_lt (sub_pos.mpr hp)
    rw [nonlinearCenter_rpow_sub_one hp hlam] at hξ_pow
    have hξ_eq : ξ ^ p = ξ * ξ ^ (p - 1) := by
      conv_lhs => rw [show p = (1 : ℝ) + (p - 1) by ring]
      rw [Real.rpow_add hξ_pos, Real.rpow_one]
    have h_deriv_pos : 0 < lam * ξ + ξ ^ p := by rw [hξ_eq]; nlinarith
    have h1 := (div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm
    linarith [mul_pos h_deriv_pos (sub_pos.mpr hlt)]
  have hu₀_spec : ∀ uEll > uEll_ho,
      homoclinicPeak p lam < u₀_of uEll ∧ uEll < u₀_of uEll ∧
        g0 (u₀_of uEll) = gm uEll := fun uEll huEll ↦ by
    have hgm_pos : 0 < gm uEll := by
      rw [← hgm_ho]; exact hgm_smono (mem_Ici.mpr le_rfl) (mem_Ici.mpr huEll.le) huEll
    obtain ⟨B, hB_ge, hB_gt⟩ :=
      ((hg0_lim.eventually (eventually_gt_atTop (gm uEll))).and
        (eventually_gt_atTop (max uEll (homoclinicPeak p lam)))).exists
    have hu_ho_le_B : homoclinicPeak p lam ≤ B := (le_max_right _ _).trans hB_gt.le
    obtain ⟨u₀, hu₀_mem, h_eq⟩ := intermediate_value_Icc hu_ho_le_B
      (hg0_cont.mono fun _ hx ↦ (homoclinicPeak_pos hp hlam).le.trans hx.1)
      ⟨by rw [hg0_ho]; exact hgm_pos.le, hB_ge.le⟩
    have hu₀_gt_ho : homoclinicPeak p lam < u₀ := by
      rcases eq_or_lt_of_le hu₀_mem.1 with heq | hlt_ho
      · exfalso; rw [← heq, hg0_ho] at h_eq; linarith
      · exact hlt_ho
    have hu₀_eq_sup : u₀_of uEll = u₀ := by
      apply le_antisymm
      · refine csSup_le ⟨homoclinicPeak p lam, ⟨le_rfl, by rw [hg0_ho]; exact hgm_pos.le⟩⟩ ?_
        intro u hu
        by_contra hlt_u
        push Not at hlt_u
        have hlt_g := hg0_smono (mem_Ici.mpr hu₀_mem.1) (mem_Ici.mpr hu.1) hlt_u
        linarith [hu.2, h_eq]
      · exact le_csSup ⟨B, fun u hu ↦ by
          by_contra hlt_u
          push Not at hlt_u
          have hlt_g := hg0_smono (mem_Ici.mpr hu_ho_le_B) (mem_Ici.mpr hu.1) hlt_u
          linarith [hu.2, hB_ge]⟩ ⟨hu₀_mem.1, h_eq.le⟩
    have huEll_lt : uEll < u₀ := by
      have huEll_pos : 0 < uEll := huEll_ho_pos.trans huEll
      have hg0_lt_gm : g0 uEll < gm uEll := by
        change nonlinearEnergy p lam uEll 0 <
          (m ^ 2 + lam) * uEll ^ 2 / 2 + uEll ^ (p + 1) / (p + 1)
        rw [nonlinearEnergy_apply, zero_pow two_ne_zero, zero_div, zero_add]
        nlinarith [sq_pos_of_pos hm_pos, sq_pos_of_pos huEll_pos]
      rcases le_or_gt u₀ (homoclinicPeak p lam) with hle_ho | hgt_ho
      · linarith
      · by_contra hle_u
        push Not at hle_u
        rcases le_or_gt uEll (homoclinicPeak p lam) with hle_e | hgt_e
        · exact absurd (hle_e.trans_lt (hu₀_gt_ho.trans_le hle_u)) (lt_irrefl _)
        · have := (hg0_smono.le_iff_le (mem_Ici.mpr hu₀_mem.1) (mem_Ici.mpr hgt_e.le)).mpr hle_u
          linarith
    rw [hu₀_eq_sup]; exact ⟨hu₀_gt_ho, huEll_lt, h_eq⟩
  have hu₀_cont : ContinuousOn u₀_of (Ioi uEll_ho) := by
    intro u₁ hu₁
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨h_ho₁, _, h_eq₁⟩ := hu₀_spec u₁ hu₁
    let a := max (homoclinicPeak p lam) (u₀_of u₁ - ε / 2)
    let b := u₀_of u₁ + ε / 2
    have ha_mem : a ∈ Ici (homoclinicPeak p lam) := le_max_left _ _
    have hb_mem : b ∈ Ici (homoclinicPeak p lam) :=
      h_ho₁.le.trans (le_add_of_nonneg_right (half_pos hε).le)
    have ha_lt : a < u₀_of u₁ := max_lt h_ho₁ (by linarith)
    have hb_gt : u₀_of u₁ < b := by dsimp [b]; linarith
    have hga_lt : g0 a < gm u₁ := by
      rw [← h_eq₁]; exact hg0_smono ha_mem (mem_Ici.mpr h_ho₁.le) ha_lt
    have hgb_gt : gm u₁ < g0 b := by
      rw [← h_eq₁]; exact hg0_smono (mem_Ici.mpr h_ho₁.le) hb_mem hb_gt
    have hgm_cont₁ : ContinuousWithinAt gm (Ioi uEll_ho) u₁ :=
      (hgm_cont.mono fun _ hx ↦ huEll_ho_pos.le.trans (mem_Ioi.mp hx).le) u₁ hu₁
    have hev : ∀ᶠ u in 𝓝[Ioi uEll_ho] u₁, g0 a < gm u ∧ gm u < g0 b :=
      (hgm_cont₁.eventually (lt_mem_nhds hga_lt)).and (hgm_cont₁.eventually (gt_mem_nhds hgb_gt))
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
    refine ⟨δ, hδ, fun u hu_mem hdist ↦ ?_⟩
    obtain ⟨hga_u, hgb_u⟩ := hδ_prop ⟨hdist, hu_mem⟩
    obtain ⟨h_ho_u, _, h_eq_u⟩ := hu₀_spec u hu_mem
    have h_gt_a : a < u₀_of u := by
      rw [← hg0_smono.lt_iff_lt ha_mem (mem_Ici.mpr h_ho_u.le), h_eq_u]; exact hga_u
    have h_lt_b : u₀_of u < b := by
      rw [← hg0_smono.lt_iff_lt (mem_Ici.mpr h_ho_u.le) hb_mem, h_eq_u]; exact hgb_u
    rw [Real.dist_eq, abs_lt]
    have ha_ge : u₀_of u₁ - ε / 2 ≤ a := le_max_right _ _
    have hb_eq : b = u₀_of u₁ + ε / 2 := rfl
    exact ⟨by linarith, by linarith⟩
  let Φ : ℝ → ℝ := fun uEll ↦
    nonlinearHalfTime p lam (u₀_of uEll) + nonlinearArcTime p lam (u₀_of uEll) uEll
  have hΦ_cont : ContinuousOn Φ (Ioi uEll_ho) := by
    intro u₁ hu₁
    obtain ⟨h_ho₁, _, _⟩ := hu₀_spec u₁ hu₁
    have hu₀₁_pos : 0 < u₀_of u₁ := (homoclinicPeak_pos hp hlam).trans h_ho₁
    have hT1 : ContinuousWithinAt (fun u ↦ nonlinearHalfTime p lam (u₀_of u)) (Ioi uEll_ho) u₁ := by
      refine (continuousOn_nonlinearHalfTime hp (u₀_of u₁)
        ⟨hu₀₁_pos, Or.inr h_ho₁⟩).comp (hu₀_cont u₁ hu₁) ?_
      intro u hu
      obtain ⟨h_ho_u, _, _⟩ := hu₀_spec u hu
      exact ⟨(homoclinicPeak_pos hp hlam).trans h_ho_u, Or.inr h_ho_u⟩
    have hT2 : ContinuousWithinAt (fun u ↦ nonlinearArcTime p lam (u₀_of u) u)
        (Ioi uEll_ho) u₁ := by
      have hev_eq : ∀ u ∈ Ioi uEll_ho,
          nonlinearArcTime p lam (u₀_of u) u =
            nonlinearHalfTime p lam (u₀_of u) - nonlinearVelTime p lam u (m * u) := fun u hu ↦ by
        obtain ⟨h_ho_u, hu_lt_u₀, h_eq_u⟩ := hu₀_spec u hu
        have hu_pos : 0 < u := huEll_ho_pos.trans hu
        have hu₀_pos : 0 < u₀_of u := (homoclinicPeak_pos hp hlam).trans h_ho_u
        have hE_u : nonlinearEnergy p lam u (m * u) = nonlinearEnergy p lam (u₀_of u) 0 := by
          change nonlinearEnergy p lam u (m * u) = g0 (u₀_of u)
          rw [h_eq_u]
          change (m * u) ^ 2 / 2 + lam * u ^ 2 / 2 + u ^ (p + 1) / (p + 1) =
            (m ^ 2 + lam) * u ^ 2 / 2 + u ^ (p + 1) / (p + 1)
          ring
        linarith [nonlinearVelTime_add_nonlinearArcTime_eq_nonlinearHalfTime hp hu₀_pos
          (Or.inr h_ho_u) hu_pos hu_lt_u₀.le hE_u]
      have h_base : 0 < m ^ 2 + lam + 2 / (p + 1) * u₁ ^ (p - 1) := by
        have hp1 : p + 1 ≠ 0 := by linarith
        have hpow : uEll_ho ^ (p - 1) < u₁ ^ (p - 1) :=
          Real.rpow_lt_rpow huEll_ho_pos.le hu₁ (sub_pos.mpr hp)
        have hmul : 2 / (p + 1) * uEll_ho ^ (p - 1) < 2 / (p + 1) * u₁ ^ (p - 1) :=
          mul_lt_mul_of_pos_left hpow (div_pos (by norm_num) (by linarith))
        rw [huEll_ho_pow] at hmul
        have h_id : 2 / (p + 1) * ((-lam - m ^ 2) * (p + 1) / 2) = -lam - m ^ 2 := by
          field_simp [hp1]
        linarith
      have h_vel_cont :=
        continuousWithinAt_nonlinearVelTime_slope hp huEll_ho_pos h_base hu₁
      refine (hT1.sub h_vel_cont).congr_of_eventuallyEq ?_ (hev_eq u₁ hu₁)
      filter_upwards [self_mem_nhdsWithin] with u hu; exact hev_eq u hu
    exact hT1.add hT2
  have hT_target : 0 < (1 - h) / 2 := by linarith [hh.2]
  have h1 : ∃ u₁ ∈ Ioi uEll_ho, (1 - h) / 2 ≤ Φ u₁ := by
    have h_u0_lim : Tendsto u₀_of (𝓝[>] uEll_ho) (𝓝[>] (homoclinicPeak p lam)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        let b := homoclinicPeak p lam + ε / 2
        have hb_gt : homoclinicPeak p lam < b := by dsimp [b]; linarith
        have hgb_pos : 0 < g0 b := hg0_pos b hb_gt
        have hgm_tend : Tendsto gm (𝓝[>] uEll_ho) (𝓝 0) := by
          rw [← hgm_ho]
          exact ((hgm_cont uEll_ho (mem_Ici.mpr huEll_ho_pos.le)).tendsto).mono_left
            (nhdsWithin_mono _ fun _ hx ↦ huEll_ho_pos.le.trans (mem_Ioi.mp hx).le)
        have hev : ∀ᶠ u in 𝓝[>] uEll_ho, gm u < g0 b := hgm_tend.eventually (gt_mem_nhds hgb_pos)
        obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
        refine ⟨δ, hδ, fun u hu_mem hdist ↦ ?_⟩
        obtain ⟨h_ho_u, _, h_eq_u⟩ := hu₀_spec u hu_mem
        have h_lt_b : u₀_of u < b := by
          rw [← hg0_smono.lt_iff_lt (mem_Ici.mpr h_ho_u.le) (mem_Ici.mpr hb_gt.le), h_eq_u]
          exact hδ_prop ⟨hdist, hu_mem⟩
        have hb_eq : b = homoclinicPeak p lam + ε / 2 := rfl
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [h_ho_u], by linarith⟩
      · filter_upwards [self_mem_nhdsWithin] with u hu; exact (hu₀_spec u hu).1
    have h_half_tend : Tendsto (fun u ↦ nonlinearHalfTime p lam (u₀_of u))
        (𝓝[>] uEll_ho) atTop :=
      (tendsto_nonlinearHalfTime_nhdsGT_homoclinicPeak hp hlam).comp h_u0_lim
    obtain ⟨u₁, h_ge, hu₁_gt⟩ :=
      ((h_half_tend.eventually (eventually_ge_atTop ((1 - h) / 2))).and self_mem_nhdsWithin).exists
    obtain ⟨h_ho₁, hu₁_lt, _⟩ := hu₀_spec u₁ hu₁_gt
    have hu₀₁_pos : 0 < u₀_of u₁ := (homoclinicPeak_pos hp hlam).trans h_ho₁
    have h_arc_nn : 0 ≤ nonlinearArcTime p lam (u₀_of u₁) u₁ := by
      rw [nonlinearArcTime_def]
      exact intervalIntegral.integral_nonneg ((div_le_one hu₀₁_pos).mpr hu₁_lt.le) fun _ _ ↦
        inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact ⟨u₁, hu₁_gt, by dsimp [Φ]; linarith⟩
  have h2 : ∃ u₂ ∈ Ioi uEll_ho, Φ u₂ ≤ (1 - h) / 2 := by
    have h_u0_atTop : Tendsto u₀_of atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ⟨max (uEll_ho + 1) B, fun u hu ↦ ?_⟩
      have hu_gt : uEll_ho < u := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hu)
      exact ((le_max_right _ _).trans hu).trans ((hu₀_spec u hu_gt).2.1.le)
    have h_half_tend : Tendsto (fun u ↦ nonlinearHalfTime p lam (u₀_of u)) atTop (𝓝 0) :=
      (tendsto_nonlinearHalfTime_atTop (lam := lam) hp).comp h_u0_atTop
    have h_target2 : (0 : ℝ) < (1 - h) / 4 := by linarith [hh.2]
    obtain ⟨u₂, hu₂_le, hu₂_gt⟩ :=
      ((h_half_tend.eventually (gt_mem_nhds h_target2)).and
        (eventually_gt_atTop uEll_ho)).exists
    obtain ⟨h_ho₂, hu₂_lt, _⟩ := hu₀_spec u₂ hu₂_gt
    have hu₂_pos : 0 < u₂ := huEll_ho_pos.trans hu₂_gt
    have hu₀₂_pos : 0 < u₀_of u₂ := (homoclinicPeak_pos hp hlam).trans h_ho₂
    have h_arc_le : nonlinearArcTime p lam (u₀_of u₂) u₂ ≤ nonlinearHalfTime p lam (u₀_of u₂) := by
      rw [nonlinearArcTime_def, nonlinearHalfTime_def]
      have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀₂_pos (Or.inr h_ho₂)
        le_rfl zero_le_one
      have hsub1 : uIcc 0 (u₂ / u₀_of u₂) ⊆ uIcc 0 1 := by
        rw [uIcc_of_le zero_le_one, uIcc_of_le (div_nonneg hu₂_pos.le hu₀₂_pos.le)]
        exact Icc_subset_Icc_right ((div_le_one hu₀₂_pos).mpr hu₂_lt.le)
      have hsub2 : uIcc (u₂ / u₀_of u₂) 1 ⊆ uIcc 0 1 := by
        rw [uIcc_of_le zero_le_one, uIcc_of_le ((div_le_one hu₀₂_pos).mpr hu₂_lt.le)]
        exact Icc_subset_Icc_left (div_nonneg hu₂_pos.le hu₀₂_pos.le)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set hsub1) (hi.mono_set hsub2)
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..(u₂ / u₀_of u₂),
          (Real.sqrt (nonlinearKernel p lam (u₀_of u₂) s))⁻¹ :=
        intervalIntegral.integral_nonneg (div_nonneg hu₂_pos.le hu₀₂_pos.le) fun _ _ ↦
          inv_nonneg.mpr (Real.sqrt_nonneg _)
      linarith
    exact ⟨u₂, hu₂_gt, by dsimp [Φ]; linarith⟩
  obtain ⟨u₁, hu₁, hge⟩ := h1
  obtain ⟨u₂, hu₂, hle⟩ := h2
  have himg : ∃ uEll ∈ Ioi uEll_ho, Φ uEll = (1 - h) / 2 := by
    rcases le_total u₁ u₂ with h12 | h21
    · obtain ⟨uEll, huEll, huEll_eq⟩ := intermediate_value_Icc' h12
        (hΦ_cont.mono fun _ hx ↦ hu₁.trans_le hx.1) ⟨hle, hge⟩
      exact ⟨uEll, hu₁.trans_le huEll.1, huEll_eq⟩
    · obtain ⟨uEll, huEll, huEll_eq⟩ := intermediate_value_Icc h21
        (hΦ_cont.mono fun _ hx ↦ hu₂.trans_le hx.1) ⟨hle, hge⟩
      exact ⟨uEll, hu₂.trans_le huEll.1, huEll_eq⟩
  obtain ⟨uEll, huEll_gt, hΦ_eq⟩ := himg
  obtain ⟨h_ho, huEll_lt_u₀, hE_eq⟩ := hu₀_spec uEll huEll_gt
  let u₀ := u₀_of uEll
  have huEll_pos : 0 < uEll := huEll_ho_pos.trans huEll_gt
  have hu₀_pos : 0 < u₀ := (homoclinicPeak_pos hp hlam).trans h_ho
  let vEll : ℝ := m * uEll
  have hvEll_pos : 0 < vEll := mul_pos hm_pos huEll_pos
  have hE_full : nonlinearEnergy p lam uEll vEll = nonlinearEnergy p lam u₀ 0 := by
    change nonlinearEnergy p lam uEll (m * uEll) = g0 u₀
    rw [hE_eq]
    change (m * uEll) ^ 2 / 2 + lam * uEll ^ 2 / 2 + uEll ^ (p + 1) / (p + 1) =
      (m ^ 2 + lam) * uEll ^ 2 / 2 + uEll ^ (p + 1) / (p + 1)
    ring
  obtain ⟨hxEll_mem, huL_xEll, hduL_xEll⟩ :=
    nonlinearOrbitByPeak_eval_at_velTime hp hu₀_pos (Or.inr h_ho) huEll_pos huEll_lt_u₀
      hvEll_pos hE_full
  let T : ℝ := nonlinearHalfTime p lam u₀
  let x₁ : ℝ := 2 * T - nonlinearVelTime p lam uEll vEll
  have hx₁_eq : x₁ = (1 - h) / 2 := by
    have h_sum := nonlinearVelTime_add_nonlinearArcTime_eq_nonlinearHalfTime hp hu₀_pos
      (Or.inr h_ho) huEll_pos huEll_lt_u₀.le hE_full
    dsimp [x₁, T]
    have h_arc_val : nonlinearArcTime p lam u₀ uEll = (1 - h) / 2 - T := by
      dsimp [T, Φ, u₀] at hΦ_eq ⊢; linarith
    linarith
  obtain ⟨hode, _, _, _, _, _, _, hsym_L⟩ :=
    nonlinearOrbitByPeak_properties hp hu₀_pos (Or.inr h_ho)
  have huL_at_x₁ : nonlinearOrbitByPeak p lam u₀ ((1 - h) / 2) = uEll := by
    rw [← hx₁_eq]; dsimp [x₁]; rw [hsym_L, huL_xEll]
  have hduL_at_x₁ : nonlinearOrbitByPeakDeriv p lam u₀ ((1 - h) / 2) = -vEll := by
    have h_fn : (fun t ↦ nonlinearOrbitByPeak p lam u₀ (2 * T - t)) =
        nonlinearOrbitByPeak p lam u₀ := funext hsym_L
    have h1 := (hode (nonlinearVelTime p lam uEll vEll)).1
    have h2 : HasDerivAt (fun t ↦ nonlinearOrbitByPeak p lam u₀ (2 * T - t))
        (-nonlinearOrbitByPeakDeriv p lam u₀ (2 * T - nonlinearVelTime p lam uEll vEll))
        (nonlinearVelTime p lam uEll vEll) :=
      ((hode (2 * T - nonlinearVelTime p lam uEll vEll)).1.comp
        (nonlinearVelTime p lam uEll vEll)
        ((hasDerivAt_id _).const_sub (2 * T))).congr_deriv (by ring)
    rw [h_fn] at h2
    have heq := h1.unique h2
    rw [← hx₁_eq]; dsimp [x₁]; linarith [hduL_xEll]
  let uPlus : ℝ := uEll / Real.cosh (h / 2 * Real.sqrt (-lam))
  have hch_pos : 0 < Real.cosh (h / 2 * Real.sqrt (-lam)) := Real.cosh_pos _
  have huPlus_pos : 0 < uPlus := div_pos huEll_pos hch_pos
  have hend := linearNegSymmOrbit_endpoints (lam := lam) (uPlus := uPlus) (h := h) hlam hh.1.le
  dsimp only at hend
  have huPlus_cosh : uPlus * Real.cosh (h / 2 * Real.sqrt (-lam)) = uEll := by
    dsimp [uPlus]; rw [div_mul_cancel₀ _ hch_pos.ne']
  rw [huPlus_cosh] at hend
  obtain ⟨hM_L, hM_R, hdM_L, hdM_R⟩ := hend
  let uM : ℝ → ℝ := fun x ↦ linearNegSymmOrbit lam uPlus x
  have hM_c1 : ContDiff ℝ 1 uM :=
    contDiff_const.mul
      (Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hxEll_pos : 0 < nonlinearVelTime p lam uEll vEll := hxEll_mem.1
  have h1h_lt_2T : (1 - h) / 2 < 2 * T := by rw [← hx₁_eq]; dsimp [x₁]; linarith
  refine isSymmPosMooreNehariSol_of_symm_glue hp ⟨hh.1.le, hh.2⟩ hu₀_pos (Or.inr h_ho) rfl
    h1h_lt_2T uM hM_c1
    (fun x _ ↦ by
      change HasDerivAt (deriv (linearNegSymmOrbit lam uPlus))
        (-(lam * linearNegSymmOrbit lam uPlus x)) x
      exact (linearNegSymmOrbit_second_hasDerivAt hlam uPlus x).congr_deriv (by ring))
    (fun x _ ↦ by
      change 0 < linearNegSymmOrbit lam uPlus x
      rw [linearNegSymmOrbit_apply]
      exact mul_pos huPlus_pos (Real.cosh_pos _))
    (fun x _ ↦ linearNegSymmOrbit_one_sub lam uPlus x)
    (by change nonlinearOrbitByPeak p lam u₀ ((1 - h) / 2) =
          linearNegSymmOrbit lam uPlus ((1 - h) / 2)
        rw [huL_at_x₁, hM_L])
    (by change linearNegSymmOrbit lam uPlus ((1 + h) / 2) =
          nonlinearOrbitByPeak p lam u₀ ((1 - h) / 2)
        rw [huL_at_x₁, hM_R])
    (by change nonlinearOrbitByPeakDeriv p lam u₀ ((1 - h) / 2) =
          deriv (linearNegSymmOrbit lam uPlus) ((1 - h) / 2)
        rw [hduL_at_x₁, hdM_L])
    (by change deriv (linearNegSymmOrbit lam uPlus) ((1 + h) / 2) =
          -nonlinearOrbitByPeakDeriv p lam u₀ ((1 - h) / 2)
        rw [hduL_at_x₁, hdM_R, neg_neg])

/-! ### 3. Non-Vacuity and Negative Witnesses -/

/-- Concrete positive non-vacuity witnesses for the autonomous Moore–Nehari phase-plane
infrastructure: a symmetric positive solution at `(p, lam, h) = (2, 0, 1 / 2)`, strict positivity
of `linearNegSymmOrbit (-1) 1` on `[0, 1]`, strict separation
`nonlinearCenter 2 (-1) < homoclinicPeak 2 (-1)`, and `linearNegTime (-1) 1 (Real.cosh 1) = 1`. -/
theorem exists_phasePlane_witnesses :
    (∃ u : ℝ → ℝ, IsSymmPosMooreNehariSol 2 0 (1 / 2) u) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < linearNegSymmOrbit (-1) 1 x) ∧
      (nonlinearCenter 2 (-1) < homoclinicPeak 2 (-1)) ∧
      (linearNegTime (-1) 1 (Real.cosh 1) = 1) := by
  refine ⟨exists_isSymmPosMooreNehariSol_of_zero_lam (by norm_num) ⟨by norm_num, by norm_num⟩,
    fun x _ ↦ mul_pos one_pos (Real.cosh_pos _),
    nonlinearCenter_lt_homoclinicPeak (by norm_num) (by norm_num), ?_⟩
  simpa using linearNegTime_cosh (lam := -1) (uPlus := 1) (h := 2) (by norm_num) one_pos
    (by norm_num)

/-- Negative witness: the constant function `1` does not satisfy
`IsMooreNehariSol p (-1) (1 / 2)`. -/
theorem not_isMooreNehariSol_const_pos {p : ℝ} :
    ¬ IsMooreNehariSol p (-1) (1 / 2) (fun _ ↦ (1 : ℝ)) := by
  intro hsol
  have h0 := hsol.eq_zero_left
  norm_num at h0

end Papers.arxiv_2505_00431
