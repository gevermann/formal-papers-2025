module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17351.SingularIntegralLimits
public import Papers.arxiv_2504_17351.SchwarzKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cancellation-Kernel Boundary Limits and Schwarz Corner Growth Bounds

This module establishes boundary limits and corner growth bounds for the Schwarz and
cancellation-kernel integrals used in Section 4 of S. V. Gryshchuk and S. A. Plaksa, "A
hypercomplex method for solving piecewise continuous biharmonic problem in domains with corner
points" (`arXiv:2504.17351`), proved under standard Lean axioms.

## Main declarations

* `tendsto_circleIntegral_mul_cauchyUnitCircleK`: interior boundary limit along `𝓝[ball 0 1] Z₀`
  for `∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z`.
* `exists_bound_re_schwarzIntegral_near_corner`,
  `exists_bound_circleIntegral_mul_cauchyUnitCircleK_near_corner`: corner growth bounds of order
  `(mathcalR X Z) ^ (-γ j)` near `X j` for `(schwarzIntegral φ Z).re` and
  `∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z`.

## Source correspondence

Supports Lemma `\label{BikhIntToInequaliS}`, Lemma `\label{FormsU13BikhIntKolCp}`, and
Theorem `\label{Th-main}` in `main.tex` (`arXiv:2504.17351v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

/-! ### Section 3: Cancellation-Kernel Boundary Limit -/

section CancellationKernelLimit

private lemma norm_sub_cauchyUnitCircleK_le {S Z Z₀ : ℂ} {δ : ℝ}
    (hS : S ∈ sphere (0 : ℂ) 1) (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1)
    (hZ : Z ∈ closedBall (0 : ℂ) 1) (hδ_pos : 0 < δ)
    (hSZ₀ : δ ≤ ‖S - Z₀‖) (hZZ₀ : ‖Z - Z₀‖ ≤ δ / 2) :
    ‖cauchyUnitCircleK S Z - cauchyUnitCircleK S Z₀‖ ≤
      (8 / δ ^ 2 + 64 / δ ^ 4) * ‖Z - Z₀‖ := by
  have hS_norm : ‖S‖ = 1 := mem_sphere_zero_iff_norm.1 hS
  have hZ₀_norm : ‖Z₀‖ = 1 := mem_sphere_zero_iff_norm.1 hZ₀
  have hZ_norm : ‖Z‖ ≤ 1 := mem_closedBall_zero_iff.1 hZ
  have hSZ_lb : δ / 2 ≤ ‖S - Z‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub S Z Z₀; linarith
  have hSZ_ne : S - Z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hSZ₀_ne : S - Z₀ ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  let N : ℂ → ℂ := fun W ↦ starRingEnd ℂ W - 2 * S⁻¹ + W * S⁻¹ ^ 2
  have hS_inv_norm : ‖S⁻¹‖ = 1 := by simp [hS_norm]
  have hN_diff : ‖N Z - N Z₀‖ ≤ 2 * ‖Z - Z₀‖ := by
    rw [show N Z - N Z₀ = starRingEnd ℂ (Z - Z₀) + (Z - Z₀) * S⁻¹ ^ 2 by
      dsimp [N]; rw [map_sub]; ring]
    calc ‖starRingEnd ℂ (Z - Z₀) + (Z - Z₀) * S⁻¹ ^ 2‖
        ≤ ‖starRingEnd ℂ (Z - Z₀)‖ + ‖(Z - Z₀) * S⁻¹ ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖Z - Z₀‖ := by
          rw [Complex.norm_conj, norm_mul, norm_pow, hS_inv_norm, one_pow, mul_one]; ring
  have hNZ₀ : ‖N Z₀‖ ≤ 4 := by
    dsimp [N]
    have h1 := norm_add_le (starRingEnd ℂ Z₀ - 2 * S⁻¹) (Z₀ * S⁻¹ ^ 2)
    have h2 := norm_sub_le (starRingEnd ℂ Z₀) (2 * S⁻¹)
    have h3 : ‖starRingEnd ℂ Z₀‖ = 1 := by rw [Complex.norm_conj, hZ₀_norm]
    have h4 : ‖2 * S⁻¹‖ = 2 := by rw [norm_mul, Complex.norm_ofNat, hS_inv_norm, mul_one]
    have h5 : ‖Z₀ * S⁻¹ ^ 2‖ = 1 := by
      rw [norm_mul, norm_pow, hZ₀_norm, hS_inv_norm, one_pow, mul_one]
    linarith
  have hD_diff : ‖(S - Z₀) ^ 2 - (S - Z) ^ 2‖ ≤ 4 * ‖Z - Z₀‖ := by
    rw [show (S - Z₀) ^ 2 - (S - Z) ^ 2 = (Z - Z₀) * ((S + S) - Z - Z₀) by ring, norm_mul]
    have hsum : ‖(S + S) - Z - Z₀‖ ≤ 4 := by
      have h1 := norm_sub_le ((S + S) - Z) Z₀
      have h2 := norm_sub_le (S + S) Z
      have h3 := norm_add_le S S
      linarith
    exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq (by ring)
  have hDZ_sq : δ ^ 2 / 4 ≤ ‖(S - Z) ^ 2‖ := by
    rw [norm_pow]; nlinarith [pow_le_pow_left₀ (by positivity) hSZ_lb 2]
  have hDZ₀_sq : δ ^ 2 ≤ ‖(S - Z₀) ^ 2‖ := by
    rw [norm_pow]; exact pow_le_pow_left₀ hδ_pos.le hSZ₀ 2
  have h1 : ‖(N Z - N Z₀) / (S - Z) ^ 2‖ ≤ (8 / δ ^ 2) * ‖Z - Z₀‖ := by
    rw [norm_div]
    exact (div_le_div₀ (by positivity) hN_diff (by positivity) hDZ_sq).trans_eq (by ring)
  have h2 : ‖N Z₀ * ((S - Z₀) ^ 2 - (S - Z) ^ 2) / ((S - Z) ^ 2 * (S - Z₀) ^ 2)‖ ≤
      (64 / δ ^ 4) * ‖Z - Z₀‖ := by
    rw [norm_div, norm_mul, norm_mul]
    have hnum : ‖N Z₀‖ * ‖(S - Z₀) ^ 2 - (S - Z) ^ 2‖ ≤ 16 * ‖Z - Z₀‖ :=
      (mul_le_mul hNZ₀ hD_diff (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have hden : (δ ^ 2 / 4) * δ ^ 2 ≤ ‖(S - Z) ^ 2‖ * ‖(S - Z₀) ^ 2‖ :=
      mul_le_mul hDZ_sq hDZ₀_sq (by positivity) (norm_nonneg _)
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by ring)
  rw [cauchyUnitCircleK_def, cauchyUnitCircleK_def,
    show N Z / (S - Z) ^ 2 - N Z₀ / (S - Z₀) ^ 2 =
      (N Z - N Z₀) / (S - Z) ^ 2 +
        N Z₀ * ((S - Z₀) ^ 2 - (S - Z) ^ 2) / ((S - Z) ^ 2 * (S - Z₀) ^ 2) by
      field_simp [pow_ne_zero 2 hSZ_ne, pow_ne_zero 2 hSZ₀_ne]; ring]
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Boundary limit along `𝓝[ball 0 1] Z₀` for the cancellation-kernel integral
`∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z` when `ψ` has integrable corner growth `(β < 1)`
and is continuous along `sphere 0 1 \ cornerSet X` at `Z₀`. -/
theorem tendsto_circleIntegral_mul_cauchyUnitCircleK {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {ψ : ℂ → ℂ}
    (hψ_meas : AEStronglyMeasurable (fun θ ↦ ψ (circleMap 0 1 θ)) volume)
    {c β : ℝ} (hβ_nn : 0 ≤ β) (hβ_lt : β < 1)
    (hψ_bound : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ‖ψ S‖ ≤ c / (mathcalR X S) ^ β)
    {Z₀ : ℂ} (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hψ_cont : ContinuousWithinAt ψ (sphere (0 : ℂ) 1 \ cornerSet X) Z₀) :
    (∀ Z ∈ ball (0 : ℂ) 1, CircleIntegrable (fun S ↦ ψ S * cauchyUnitCircleK S Z) 0 1) ∧
      CircleIntegrable (fun S ↦ ψ S * cauchyUnitCircleK S Z₀) 0 1 ∧
      HasCauchyPV (fun S ↦ ψ S * (S - Z₀) * cauchyUnitCircleK S Z₀) Z₀
        (∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z₀) ∧
      Tendsto (fun Z ↦ ∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z)
        (𝓝[ball (0 : ℂ) 1] Z₀) (𝓝 (∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z₀)) := by
  obtain ⟨S₀, hS₀⟩ := sphere_sdiff_cornerSet_nonempty X
  have hc_nn : 0 ≤ c := by
    have hRS₀ : 0 < (mathcalR X S₀) ^ β :=
      Real.rpow_pos_of_pos ((mathcalR_pos_iff hm S₀).2 hS₀.2) β
    exact (div_nonneg_iff.1 ((norm_nonneg _).trans (hψ_bound S₀ hS₀))).elim
      (fun h ↦ h.1) (fun h ↦ absurd hRS₀ (not_lt_of_ge h.2))
  have hψ_ci : CircleIntegrable ψ 0 1 := by
    have hmaj : CircleIntegrable (fun S ↦ c * ∑ j : Fin m, ‖S - X j‖ ^ (-β)) 0 1 :=
      (circleIntegrable_sum_rpow_neg hX hβ_nn hβ_lt).1.const_mul c
    refine circleIntegrable_of_norm_bound hψ_meas hmaj ?_
    filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
    have hS : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
      ⟨circleMap_mem_sphere 0 zero_le_one θ, hθ⟩
    have hRS : 0 < mathcalR X (circleMap 0 1 θ) := (mathcalR_pos_iff hm _).2 hθ
    calc ‖ψ (circleMap 0 1 θ)‖
        ≤ c * (mathcalR X (circleMap 0 1 θ)) ^ (-β) := by
          simpa [Real.rpow_neg hRS.le, div_eq_mul_inv] using hψ_bound _ hS
      _ ≤ c * ∑ j : Fin m, ‖circleMap 0 1 θ - X j‖ ^ (-β) :=
          mul_le_mul_of_nonneg_left (mathcalR_rpow_neg_le_sum hm _) hc_nn
  have hci_mul_ball : ∀ {f : ℂ → ℂ},
      AEStronglyMeasurable (fun θ ↦ f (circleMap 0 1 θ)) volume → CircleIntegrable f 0 1 →
      ∀ Z ∈ ball (0 : ℂ) 1, CircleIntegrable (fun S ↦ f S * cauchyUnitCircleK S Z) 0 1 := by
    intro f hf_m hf_ci Z hZ
    have hZ_not : Z ∉ sphere (0 : ℂ) 1 := fun h ↦ by
      linarith [mem_sphere_zero_iff_norm.1 h, mem_ball_zero_iff.1 hZ]
    have hk_cont : Continuous fun θ ↦ cauchyUnitCircleK (circleMap 0 1 θ) Z :=
      (continuousOn_cauchyUnitCircleK hZ_not).comp_continuous (continuous_circleMap 0 1)
        fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ
    have hd_pos : 0 < 1 - ‖Z‖ := sub_pos.2 (mem_ball_zero_iff.1 hZ)
    have hmaj : CircleIntegrable (fun S ↦ (1 + 2 / (1 - ‖Z‖) ^ 2) * ‖f S‖) 0 1 :=
      hf_ci.norm.const_mul (1 + 2 / (1 - ‖Z‖) ^ 2)
    refine circleIntegrable_of_norm_bound (hf_m.mul hk_cont.aestronglyMeasurable) hmaj
      (ae_of_all _ fun θ ↦ ?_)
    have hS_sph : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
    have hlow : 1 - ‖Z‖ ≤ ‖circleMap 0 1 θ - Z‖ := by
      simpa [mem_sphere_zero_iff_norm.1 hS_sph] using norm_sub_norm_le (circleMap 0 1 θ) Z
    have hpk : poissonKernel 0 Z (circleMap 0 1 θ) ≤ 2 / (1 - ‖Z‖) ^ 2 := by
      rw [poissonKernel_def, sub_zero, sub_zero, mem_sphere_zero_iff_norm.1 hS_sph, one_pow]
      exact div_le_div₀ (by norm_num) (by nlinarith [norm_nonneg Z]) (pow_pos hd_pos 2)
        (pow_le_pow_left₀ hd_pos.le hlow 2)
    rw [norm_mul, norm_cauchyUnitCircleK_eq hS_sph (ball_subset_closedBall hZ)
      (circleMap_ne_mem_ball hZ θ), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hZ₀_ne0 : Z₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hZ₀.1]; norm_num)
  have hci_mul_Z₀ : ∀ {f : ℂ → ℂ},
      AEStronglyMeasurable (fun θ ↦ f (circleMap 0 1 θ)) volume → CircleIntegrable f 0 1 →
      CircleIntegrable (fun S ↦ f S * cauchyUnitCircleK S Z₀) 0 1 := by
    intro f hf_m hf_ci
    have hinv_cont : Continuous fun θ : ℝ ↦ ((circleMap 0 1 θ) ^ 2 * Z₀)⁻¹ :=
      Continuous.inv₀ (((continuous_circleMap 0 1).pow 2).mul continuous_const) fun θ ↦
        mul_ne_zero (pow_ne_zero 2 (circleMap_ne_center one_ne_zero)) hZ₀_ne0
    have hfnorm : CircleIntegrable (fun S ↦ ‖f S‖) 0 1 := hf_ci.norm
    have hbase : CircleIntegrable (fun S ↦ f S * (S ^ 2 * Z₀)⁻¹) 0 1 := by
      refine circleIntegrable_of_norm_bound (hf_m.mul hinv_cont.aestronglyMeasurable) hfnorm
        (ae_of_all _ fun θ ↦ ?_)
      simp [norm_circleMap_zero, mem_sphere_zero_iff_norm.1 hZ₀.1]
    refine hbase.congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_circleMap_notMem_finite (Set.finite_singleton Z₀)] with θ hθ
    have hne : circleMap 0 1 θ ≠ Z₀ := fun h ↦ hθ (Set.mem_singleton_iff.2 h)
    rw [cauchyUnitCircleK_eq_of_mem_sphere (circleMap_mem_sphere 0 zero_le_one θ) hZ₀.1 hne]
  have h1 : ∀ Z ∈ ball (0 : ℂ) 1, CircleIntegrable (fun S ↦ ψ S * cauchyUnitCircleK S Z) 0 1 :=
    hci_mul_ball hψ_meas hψ_ci
  have h2 : CircleIntegrable (fun S ↦ ψ S * cauchyUnitCircleK S Z₀) 0 1 :=
    hci_mul_Z₀ hψ_meas hψ_ci
  have hae_div : (fun θ ↦ ψ (circleMap 0 1 θ) * cauchyUnitCircleK (circleMap 0 1 θ) Z₀) =ᵐ[volume]
      fun θ ↦ (ψ (circleMap 0 1 θ) * (circleMap 0 1 θ - Z₀) *
        cauchyUnitCircleK (circleMap 0 1 θ) Z₀) / (circleMap 0 1 θ - Z₀) := by
    filter_upwards [ae_circleMap_notMem_finite (Set.finite_singleton Z₀)] with θ hθ
    have hne : circleMap 0 1 θ - Z₀ ≠ 0 := sub_ne_zero.2 fun h ↦ hθ (Set.mem_singleton_iff.2 h)
    field_simp [hne]
  have h2_div : CircleIntegrable
      (fun S ↦ (ψ S * (S - Z₀) * cauchyUnitCircleK S Z₀) / (S - Z₀)) 0 1 :=
    h2.congr_ae (ae_restrict_of_ae hae_div)
  have hint_eq : (∮ S in C(0, 1), (ψ S * (S - Z₀) * cauchyUnitCircleK S Z₀) / (S - Z₀)) =
      ∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z₀ :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [hae_div] with θ hθ _
      rw [← hθ])
  have h3 : HasCauchyPV (fun S ↦ ψ S * (S - Z₀) * cauchyUnitCircleK S Z₀) Z₀
      (∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z₀) :=
    hint_eq ▸ hasCauchyPV_of_circleIntegrable h2_div
  refine ⟨h1, h2, h3, ?_⟩
  let g : ℂ → ℂ := fun S ↦ ψ S - ψ Z₀
  have hg_meas : AEStronglyMeasurable (fun θ ↦ g (circleMap 0 1 θ)) volume :=
    hψ_meas.sub aestronglyMeasurable_const
  have hg_ci : CircleIntegrable g 0 1 := hψ_ci.sub (circleIntegrable_const _ _ _)
  have hK_Z₀_ci : CircleIntegrable (fun S ↦ cauchyUnitCircleK S Z₀) 0 1 := by
    simpa [one_mul] using hci_mul_Z₀ (f := fun _ ↦ 1) aestronglyMeasurable_const
      (circleIntegrable_const 1 0 1)
  have hint_sub_ball : ∀ Z ∈ ball (0 : ℂ) 1,
      (∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z) =
        ∮ S in C(0, 1), g S * cauchyUnitCircleK S Z := fun Z hZ ↦ by
    have hZ_not : Z ∉ sphere (0 : ℂ) 1 := fun h ↦ by
      linarith [mem_sphere_zero_iff_norm.1 h, mem_ball_zero_iff.1 hZ]
    have hc_g := hci_mul_ball hg_meas hg_ci Z hZ
    have hc_c : CircleIntegrable (fun S ↦ ψ Z₀ * cauchyUnitCircleK S Z) 0 1 :=
      (circleIntegrable_cauchyUnitCircleK hZ_not).const_mul (ψ Z₀)
    have hdecomp : (fun S ↦ ψ S * cauchyUnitCircleK S Z) =
        fun S ↦ g S * cauchyUnitCircleK S Z + ψ Z₀ * cauchyUnitCircleK S Z := by
      ext S; dsimp [g]; ring
    rw [hdecomp, circleIntegral.integral_add hc_g hc_c, circleIntegral.integral_const_mul,
      circleIntegral_cauchyUnitCircleK_eq_zero hZ, mul_zero, add_zero]
  have hint_sub_Z₀ : (∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z₀) =
      ∮ S in C(0, 1), g S * cauchyUnitCircleK S Z₀ := by
    have hc_g := hci_mul_Z₀ hg_meas hg_ci
    have hc_c : CircleIntegrable (fun S ↦ ψ Z₀ * cauchyUnitCircleK S Z₀) 0 1 :=
      hK_Z₀_ci.const_mul (ψ Z₀)
    have hdecomp : (fun S ↦ ψ S * cauchyUnitCircleK S Z₀) =
        fun S ↦ g S * cauchyUnitCircleK S Z₀ + ψ Z₀ * cauchyUnitCircleK S Z₀ := by
      ext S; dsimp [g]; ring
    rw [hdecomp, circleIntegral.integral_add hc_g hc_c, circleIntegral.integral_const_mul,
      circleIntegral_cauchyUnitCircleK_eq_zero_of_mem_sphere hZ₀.1, mul_zero, add_zero]
  rw [hint_sub_Z₀, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := ε / (12 * π)
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousWithinAt_iff.1 hψ_cont η hη_pos
  have hRZ₀_pos : 0 < mathcalR X Z₀ := (mathcalR_pos_iff hm Z₀).2 hZ₀.2
  let δ : ℝ := min (δ₀ / 2) (min (mathcalR X Z₀ / 2) (1 / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (lt_min (half_pos hRZ₀_pos) (by norm_num))
  have hg_near : ∀ S ∈ sphere (0 : ℂ) 1, ‖S - Z₀‖ ≤ δ → ‖g S‖ ≤ η := fun S hS hle ↦ by
    have hRS : 0 < mathcalR X S := by
      have h1 := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X S Z₀)).2
      have h2 : δ ≤ mathcalR X Z₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hlt : dist S Z₀ < δ₀ := by
      rw [dist_eq_norm]; exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀_pos))
    simpa [g, dist_eq_norm] using (hδ₀ ⟨hS, (mathcalR_pos_iff hm S).1 hRS⟩ hlt).le
  let M_g : ℝ := ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap 0 1 θ)‖
  have hMg_nn : 0 ≤ M_g := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
    norm_nonneg _
  let K_lip : ℝ := 8 / δ ^ 2 + 64 / δ ^ 4
  let ρ : ℝ := min (δ / 2) (ε / (4 * (K_lip * M_g + 1)))
  refine ⟨ρ, lt_min (half_pos hδ_pos) (by positivity), fun {Z} hZ hdist ↦ ?_⟩
  rw [hint_sub_ball Z hZ, dist_eq_norm]
  have hc_gZ := hci_mul_ball hg_meas hg_ci Z hZ
  have hc_gZ₀ := hci_mul_Z₀ hg_meas hg_ci
  rw [← circleIntegral.integral_sub hc_gZ hc_gZ₀]
  have hZZ₀_lt : ‖Z - Z₀‖ < ρ := by rwa [dist_eq_norm] at hdist
  have hZZ₀_δ : ‖Z - Z₀‖ ≤ δ / 2 := hZZ₀_lt.le.trans (min_le_left _ _)
  have hK_norm_ci : CircleIntegrable (fun S ↦ ‖cauchyUnitCircleK S Z‖) 0 1 := by
    have hZ_not : Z ∉ sphere (0 : ℂ) 1 := fun h ↦ by
      linarith [mem_sphere_zero_iff_norm.1 h, mem_ball_zero_iff.1 hZ]
    exact (circleIntegrable_cauchyUnitCircleK hZ_not).norm
  have hmaj_ci : CircleIntegrable
      (fun S ↦ η * ‖cauchyUnitCircleK S Z‖ + η + (K_lip * ‖Z - Z₀‖) * ‖g S‖) 0 1 :=
    ((hK_norm_ci.const_mul η).add (circleIntegrable_const η 0 1)).add
      (hg_ci.norm.const_mul (K_lip * ‖Z - Z₀‖))
  have hint_le := norm_circleIntegral_le_of_ae_bound (hc_gZ.sub hc_gZ₀) hmaj_ci (by
    filter_upwards [ae_circleMap_notMem_finite (Set.finite_singleton Z₀)] with θ hθ
    set S := circleMap 0 1 θ
    have hS_sph : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
    have hSZ₀_ne : S ≠ Z₀ := fun h ↦ hθ (Set.mem_singleton_iff.2 h)
    simp only [Pi.sub_apply]
    rw [show g S * cauchyUnitCircleK S Z - g S * cauchyUnitCircleK S Z₀ =
      g S * (cauchyUnitCircleK S Z - cauchyUnitCircleK S Z₀) by ring, norm_mul]
    by_cases hnear : ‖S - Z₀‖ ≤ δ
    · have hKZ₀ : ‖cauchyUnitCircleK S Z₀‖ = 1 := by
        rw [cauchyUnitCircleK_eq_of_mem_sphere hS_sph hZ₀.1 hSZ₀_ne]
        simp [mem_sphere_zero_iff_norm.1 hS_sph, mem_sphere_zero_iff_norm.1 hZ₀.1]
      have htri := (norm_sub_le (cauchyUnitCircleK S Z) (cauchyUnitCircleK S Z₀)).trans_eq
        (by rw [hKZ₀])
      have hprod := mul_le_mul (hg_near S hS_sph hnear) htri (norm_nonneg _) hη_pos.le
      have hextra : 0 ≤ (K_lip * ‖Z - Z₀‖) * ‖g S‖ := by positivity
      linarith
    · have hlip := norm_sub_cauchyUnitCircleK_le hS_sph hZ₀.1 (ball_subset_closedBall hZ)
        hδ_pos (lt_of_not_ge hnear).le hZZ₀_δ
      have hprod := mul_le_mul_of_nonneg_left hlip (norm_nonneg (g S))
      have hextra : 0 ≤ η * ‖cauchyUnitCircleK S Z‖ + η := by positivity
      dsimp [K_lip] at hprod ⊢; nlinarith)
  have hint_eval : ∫ θ in (0 : ℝ)..(2 * π),
      (η * ‖cauchyUnitCircleK (circleMap 0 1 θ) Z‖ + η +
        (K_lip * ‖Z - Z₀‖) * ‖g (circleMap 0 1 θ)‖) =
      6 * π * η + K_lip * M_g * ‖Z - Z₀‖ := by
    rw [intervalIntegral.integral_add ((hK_norm_ci.const_mul η).add (circleIntegrable_const η 0 1))
      (hg_ci.norm.const_mul _),
      intervalIntegral.integral_add (hK_norm_ci.const_mul η) (circleIntegrable_const η 0 1),
      intervalIntegral.integral_const_mul, integral_norm_cauchyUnitCircleK_eq hZ,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    dsimp [M_g]; ring
  have h1_lt : K_lip * M_g * ‖Z - Z₀‖ < ε / 4 := by
    have hpos_den : 0 < K_lip * M_g + 1 := by positivity
    calc K_lip * M_g * ‖Z - Z₀‖
        ≤ (K_lip * M_g + 1) * ‖Z - Z₀‖ := by nlinarith [norm_nonneg (Z - Z₀)]
      _ < (K_lip * M_g + 1) * (ε / (4 * (K_lip * M_g + 1))) :=
          mul_lt_mul_of_pos_left (hZZ₀_lt.trans_le (min_le_right _ _)) hpos_den
      _ = ε / 4 := by field_simp [hpos_den.ne']
  have h6pi : 6 * π * η = ε / 2 := by dsimp [η]; field_simp [Real.pi_ne_zero]; ring
  dsimp only [Pi.sub_apply] at hint_le
  linarith [hint_le.trans_eq hint_eval]

end CancellationKernelLimit

/-! ### Section 4: Corner Growth Bounds for Schwarz and Cancellation-Kernel Integrals -/

section CornerGrowthBounds

private lemma prod_rpow_neg_bounds {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1) (hR0_pos : 0 < mathcalR0 X)
    {γ : Fin m → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_lt : ∀ k, γ k < 1) :
    let M_sep := ∏ l : Fin m, max ((mathcalR0 X / 2) ^ (-(γ l))) 1
    1 ≤ M_sep ∧
      (∀ j : Fin m, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ‖S - X j‖ ≤ mathcalR0 X / 2 →
        (∏ k, ‖S - X k‖ ^ (-(γ k))) ≤ M_sep * ‖S - X j‖ ^ (-(γ j))) ∧
      (∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        (∏ k, ‖S - X k‖ ^ (-(γ k))) ≤ 2 * M_sep * ∑ k, ‖S - X k‖ ^ (-(γ k))) := by
  let M_sep : ℝ := ∏ l : Fin m, max ((mathcalR0 X / 2) ^ (-(γ l))) 1
  have h1_M : 1 ≤ M_sep := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun _ : Fin m ↦ (1 : ℝ)) (g := fun l ↦ max ((mathcalR0 X / 2) ^ (-(γ l))) 1)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_max_right _ _)
  have hnear : ∀ j : Fin m, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ‖S - X j‖ ≤ mathcalR0 X / 2 →
      (∏ k, ‖S - X k‖ ^ (-(γ k))) ≤ M_sep * ‖S - X j‖ ^ (-(γ j)) := by
    intro j S _ hle
    have hother := (mathcalR_eq_norm_sub_of_le hle).2
    have herase : (∏ l ∈ Finset.univ.erase j, ‖S - X l‖ ^ (-(γ l))) ≤
        ∏ l ∈ Finset.univ.erase j, max ((mathcalR0 X / 2) ^ (-(γ l))) 1 :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun l hl ↦
        (Real.rpow_le_rpow_of_nonpos (half_pos hR0_pos) (hother l (Finset.mem_erase.1 hl).1)
          (neg_nonpos.2 (hγ_pos l).le)).trans (le_max_left _ _)
    have herase_M : (∏ l ∈ Finset.univ.erase j, max ((mathcalR0 X / 2) ^ (-(γ l))) 1) ≤ M_sep := by
      dsimp [M_sep]
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)) (le_max_right _ _)
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ ‖S - X l‖ ^ (-(γ l))) (Finset.mem_univ j),
      mul_comm M_sep]
    exact mul_le_mul_of_nonneg_left (herase.trans herase_M) (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨h1_M, hnear, fun S hS ↦ ?_⟩
  by_cases hex : ∃ k : Fin m, ‖S - X k‖ ≤ mathcalR0 X / 2
  · obtain ⟨k, hk⟩ := hex
    have h1 := hnear k S hS hk
    have h2 : ‖S - X k‖ ^ (-(γ k)) ≤ ∑ l : Fin m, ‖S - X l‖ ^ (-(γ l)) :=
      Finset.single_le_sum (f := fun l ↦ ‖S - X l‖ ^ (-(γ l)))
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ k)
    have hsum_nn : 0 ≤ ∑ l : Fin m, ‖S - X l‖ ^ (-(γ l)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc (∏ l, ‖S - X l‖ ^ (-(γ l)))
        ≤ M_sep * ∑ l, ‖S - X l‖ ^ (-(γ l)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1_M))
      _ ≤ 2 * M_sep * ∑ l, ‖S - X l‖ ^ (-(γ l)) := by nlinarith
  · push Not at hex
    have hprod_M : (∏ l, ‖S - X l‖ ^ (-(γ l))) ≤ M_sep :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun l _ ↦
        (Real.rpow_le_rpow_of_nonpos (half_pos hR0_pos) (hex l).le
          (neg_nonpos.2 (hγ_pos l).le)).trans (le_max_left _ _)
    let j₀ : Fin m := ⟨0, hm⟩
    have hSX₀_pos : 0 < ‖S - X j₀‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hS.2 ⟨j₀, h.symm⟩)
    have hSX₀_le2 : ‖S - X j₀‖ ≤ 2 := by
      linarith [norm_sub_le S (X j₀), mem_sphere_zero_iff_norm.1 hS.1,
        mem_sphere_zero_iff_norm.1 (hX j₀)]
    have h1_le : 1 ≤ 2 * ∑ l : Fin m, ‖S - X l‖ ^ (-(γ l)) := by
      have hrp1 : (2 : ℝ) ^ (-(γ j₀)) ≤ ‖S - X j₀‖ ^ (-(γ j₀)) :=
        Real.rpow_le_rpow_of_nonpos hSX₀_pos hSX₀_le2 (neg_nonpos.2 (hγ_pos j₀).le)
      have hrp2 : (2 : ℝ) ^ (γ j₀) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (hγ_lt j₀).le
      have hsingle : ‖S - X j₀‖ ^ (-(γ j₀)) ≤ ∑ l : Fin m, ‖S - X l‖ ^ (-(γ l)) :=
        Finset.single_le_sum (f := fun l ↦ ‖S - X l‖ ^ (-(γ l)))
          (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j₀)
      calc (1 : ℝ) = (2 : ℝ) ^ (γ j₀) * (2 : ℝ) ^ (-(γ j₀)) := by
            rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ 2 * ‖S - X j₀‖ ^ (-(γ j₀)) :=
            mul_le_mul hrp2 hrp1 (Real.rpow_nonneg zero_le_two _) zero_le_two
        _ ≤ 2 * ∑ l : Fin m, ‖S - X l‖ ^ (-(γ l)) := mul_le_mul_of_nonneg_left hsingle zero_le_two
    calc (∏ l, ‖S - X l‖ ^ (-(γ l))) ≤ M_sep * 1 := by rw [mul_one]; exact hprod_M
      _ ≤ M_sep * (2 * ∑ l, ‖S - X l‖ ^ (-(γ l))) :=
          mul_le_mul_of_nonneg_left h1_le (zero_le_one.trans h1_M)
      _ = 2 * M_sep * ∑ l, ‖S - X l‖ ^ (-(γ l)) := by ring

private lemma exists_bound_poisson_prod_near_corner {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4)
    {γ : Fin m → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_lt : ∀ k, γ k < 1) :
    ∃ C₀ ≥ 0, ∀ j : Fin m, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 2) (X j),
      (∃ g : ℂ → ℝ, CircleIntegrable g 0 1 ∧
        (∀ᵐ θ ∂volume, (1 + poissonKernel 0 Z (circleMap 0 1 θ)) *
          (∏ k, ‖circleMap 0 1 θ - X k‖ ^ (-(γ k))) ≤ g (circleMap 0 1 θ)) ∧
        ∫ θ in (0 : ℝ)..(2 * π), g (circleMap 0 1 θ) ≤ C₀ / (mathcalR X Z) ^ (γ j)) := by
  have hR0_pos : 0 < mathcalR0 X := by linarith
  obtain ⟨h1_M, hnear, hglob⟩ := prod_rpow_neg_bounds hm hX hR0_pos hγ_pos hγ_lt
  let M_sep : ℝ := ∏ l : Fin m, max ((mathcalR0 X / 2) ^ (-(γ l))) 1
  have hsum_ci := circleIntegrable_finset_sum (fun k S ↦ ‖S - X k‖ ^ (-(γ k)))
    fun k ↦ circleIntegrable_norm_sub_rpow_neg (hX k) (hγ_pos k).le (hγ_lt k)
  let I_W : ℝ := ∫ θ in (0 : ℝ)..(2 * π), ∑ k : Fin m, ‖circleMap 0 1 θ - X k‖ ^ (-(γ k))
  have hIW_nn : 0 ≤ I_W := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  let K_j : Fin m → ℝ := fun j ↦
    10 * M_sep * π / (1 - γ j) + 4 * π * M_sep * 2 ^ (γ j) +
      (1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep * I_W * 2 ^ (γ j)
  have hKj_nn : ∀ j, 0 ≤ K_j j := fun j ↦ by
    have : 0 < 1 - γ j := sub_pos.2 (hγ_lt j)
    have : 0 ≤ M_sep := zero_le_one.trans h1_M
    dsimp [K_j]; positivity
  refine ⟨∑ j : Fin m, K_j j, Finset.sum_nonneg fun j _ ↦ hKj_nn j, fun j Z hZ ↦ ?_⟩
  set R : ℝ := mathcalR X Z
  have hZ_ball : Z ∈ ball (0 : ℂ) 1 := hZ.1
  have hR_le : R ≤ r₀ / 2 := (mathcalR_le_norm_sub X Z j).trans (mem_closedDiskAt_iff.1 hZ).2
  have hR_eq : R = ‖Z - X j‖ :=
    (mathcalR_eq_norm_sub_of_lt ((mem_closedDiskAt_iff.1 hZ).2.trans_lt (by linarith))).1
  have hR_pos : 0 < R := (mathcalR_pos_iff hm Z).2 fun hmem ↦ by
    obtain ⟨k, rfl⟩ := (mem_cornerSet_iff X Z).1 hmem
    linarith [mem_sphere_zero_iff_norm.1 (hX k), mem_ball_zero_iff.1 hZ_ball]
  have hR_le2 : R ≤ 2 := by linarith [mathcalR0_le_two hX]
  have hM_nn : 0 ≤ M_sep := zero_le_one.trans h1_M
  have hb1 := mul_circleInt_le (by positivity : 0 ≤ 10 * M_sep / R)
    (integral_indicator_closedDiskAt_norm_sub_rpow_neg_le (hX j) (hγ_pos j).le (hγ_lt j)
      (r := R / 2) (by positivity))
  have hK_norm_ci : CircleIntegrable (fun S ↦ ‖cauchyUnitCircleK S Z‖) 0 1 := by
    have hZ_not : Z ∉ sphere (0 : ℂ) 1 := fun h ↦ by
      linarith [mem_sphere_zero_iff_norm.1 h, mem_ball_zero_iff.1 hZ_ball]
    exact (circleIntegrable_cauchyUnitCircleK hZ_not).norm
  have hb2 := mul_circleInt_le (by positivity : 0 ≤ M_sep * 2 ^ (γ j) / R ^ (γ j))
    ⟨hK_norm_ci, (integral_norm_cauchyUnitCircleK_eq hZ_ball).le⟩
  have hb3 := mul_circleInt_le (by positivity : 0 ≤ (1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep)
    ⟨hsum_ci.1, le_rfl⟩
  have hG := circleInt_pair (circleInt_pair hb1 hb2) hb3
  refine ⟨_, hG.1, ?_, hG.2.trans ?_⟩
  · filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
    set S := circleMap 0 1 θ
    have hS_sph : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
    have hS_mem : S ∈ sphere (0 : ℂ) 1 \ cornerSet X := ⟨hS_sph, hθ⟩
    have hK_eq : 1 + poissonKernel 0 Z S = ‖cauchyUnitCircleK S Z‖ :=
      (norm_cauchyUnitCircleK_eq hS_sph (ball_subset_closedBall hZ_ball)
        (circleMap_ne_mem_ball hZ_ball θ)).symm
    have h1p_nn : 0 ≤ 1 + poissonKernel 0 Z S := by rw [hK_eq]; exact norm_nonneg _
    have hg1_nn : 0 ≤ (10 * M_sep / R) *
        (if ‖S - X j‖ ≤ R / 2 then ‖S - X j‖ ^ (-(γ j)) else 0) :=
      mul_nonneg (by positivity) (by split_ifs <;> positivity)
    have hg2_nn : 0 ≤ (M_sep * 2 ^ (γ j) / R ^ (γ j)) * ‖cauchyUnitCircleK S Z‖ := by positivity
    have hg3_nn : 0 ≤ ((1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep) *
        ∑ k : Fin m, ‖S - X k‖ ^ (-(γ k)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    by_cases h1 : ‖S - X j‖ ≤ R / 2
    · have hSZ : R / 2 ≤ ‖S - Z‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub Z S (X j); rw [norm_sub_rev Z S] at this; linarith
      have h1Z2 : 1 - ‖Z‖ ^ 2 ≤ 2 * R := by
        have h1Z : 1 - ‖Z‖ ≤ R := by
          rw [hR_eq, ← mem_sphere_zero_iff_norm.1 (hX j), norm_sub_rev]
          exact norm_sub_norm_le (X j) Z
        have hZ1 : ‖Z‖ < 1 := mem_ball_zero_iff.1 hZ_ball
        nlinarith [norm_nonneg Z]
      have hpk : poissonKernel 0 Z S ≤ 8 / R := by
        rw [poissonKernel_def, sub_zero, sub_zero, mem_sphere_zero_iff_norm.1 hS_sph, one_pow]
        calc (1 - ‖Z‖ ^ 2) / ‖S - Z‖ ^ 2
            ≤ (2 * R) / (R / 2) ^ 2 :=
              div_le_div₀ (by positivity) h1Z2 (by positivity)
                (pow_le_pow_left₀ (by positivity) hSZ 2)
          _ = 8 / R := by field_simp [hR_pos.ne']; ring
      have h1_2R : 1 ≤ 2 / R := (one_le_div hR_pos).2 hR_le2
      have hW := hnear j S hS_mem (by linarith)
      have h1p : 1 + poissonKernel 0 Z S ≤ 10 / R :=
        (add_le_add h1_2R hpk).trans_eq (by ring)
      have hprod : (1 + poissonKernel 0 Z S) * (∏ k, ‖S - X k‖ ^ (-(γ k))) ≤
          (10 * M_sep / R) * ‖S - X j‖ ^ (-(γ j)) :=
        (mul_le_mul h1p hW
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (by positivity)).trans_eq (by ring)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]; linarith
    · by_cases h2 : ‖S - X j‖ ≤ mathcalR0 X / 2
      · have hW := hnear j S hS_mem h2
        have hrp : ‖S - X j‖ ^ (-(γ j)) ≤ 2 ^ (γ j) / R ^ (γ j) := by
          calc ‖S - X j‖ ^ (-(γ j))
              ≤ (R / 2) ^ (-(γ j)) := Real.rpow_le_rpow_of_nonpos (half_pos hR_pos)
                (lt_of_not_ge h1).le (neg_nonpos.2 (hγ_pos j).le)
            _ = 2 ^ (γ j) / R ^ (γ j) := by
                rw [Real.div_rpow hR_pos.le zero_le_two, Real.rpow_neg hR_pos.le,
                  Real.rpow_neg zero_le_two]
                field_simp [(Real.rpow_pos_of_pos two_pos (γ j)).ne',
                  (Real.rpow_pos_of_pos hR_pos (γ j)).ne']
        have hprod : (1 + poissonKernel 0 Z S) * (∏ k, ‖S - X k‖ ^ (-(γ k))) ≤
            (M_sep * 2 ^ (γ j) / R ^ (γ j)) * ‖cauchyUnitCircleK S Z‖ := by
          rw [← hK_eq]
          exact (mul_le_mul_of_nonneg_left (hW.trans (mul_le_mul_of_nonneg_left hrp hM_nn))
            h1p_nn).trans_eq (by ring)
        linarith
      · have hSZ : mathcalR0 X / 4 ≤ ‖S - Z‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub S Z (X j); linarith
        have hpk : poissonKernel 0 Z S ≤ 16 / (mathcalR0 X) ^ 2 := by
          rw [poissonKernel_def, sub_zero, sub_zero, mem_sphere_zero_iff_norm.1 hS_sph, one_pow]
          calc (1 - ‖Z‖ ^ 2) / ‖S - Z‖ ^ 2
              ≤ 1 / (mathcalR0 X / 4) ^ 2 :=
                div_le_div₀ zero_le_one (by nlinarith [norm_nonneg Z]) (by positivity)
                  (pow_le_pow_left₀ (by positivity) hSZ 2)
            _ = 16 / (mathcalR0 X) ^ 2 := by ring
        have hW := hglob S hS_mem
        have h1p : 1 + poissonKernel 0 Z S ≤ 1 + 16 / (mathcalR0 X) ^ 2 := by linarith
        have hprod : (1 + poissonKernel 0 Z S) * (∏ k, ‖S - X k‖ ^ (-(γ k))) ≤
            ((1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep) * ∑ k, ‖S - X k‖ ^ (-(γ k)) :=
          (mul_le_mul h1p hW
            (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (by positivity)).trans_eq (by ring)
        linarith
  · have h1_R : (10 * M_sep / R) * ((π / (1 - γ j)) * (R / 2) ^ (1 - γ j)) ≤
        (10 * M_sep * π / (1 - γ j)) / R ^ (γ j) := by
      have h1γ : 0 < 1 - γ j := sub_pos.2 (hγ_lt j)
      have hr2 : (R / 2) ^ (1 - γ j) ≤ R ^ (1 - γ j) :=
        Real.rpow_le_rpow (by positivity) (by linarith) h1γ.le
      calc (10 * M_sep / R) * ((π / (1 - γ j)) * (R / 2) ^ (1 - γ j))
          ≤ (10 * M_sep / R) * ((π / (1 - γ j)) * R ^ (1 - γ j)) := by gcongr
        _ = (10 * M_sep * π / (1 - γ j)) * (R ^ (1 - γ j) / R) := by ring
        _ = (10 * M_sep * π / (1 - γ j)) / R ^ (γ j) := by
            rw [Real.rpow_sub hR_pos, Real.rpow_one]
            field_simp [hR_pos.ne', (Real.rpow_pos_of_pos hR_pos (γ j)).ne']
    have h2_R : (M_sep * 2 ^ (γ j) / R ^ (γ j)) * (4 * π) =
        (4 * π * M_sep * 2 ^ (γ j)) / R ^ (γ j) := by ring
    have h3_R : ((1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep) * I_W ≤
        ((1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep * I_W * 2 ^ (γ j)) / R ^ (γ j) := by
      have hR2 : R ^ (γ j) ≤ 2 ^ (γ j) := Real.rpow_le_rpow hR_pos.le hR_le2 (hγ_pos j).le
      calc ((1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep) * I_W
          ≤ (((1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep) * I_W) * (2 ^ (γ j) / R ^ (γ j)) :=
            le_mul_of_one_le_right (by positivity)
              ((one_le_div (Real.rpow_pos_of_pos hR_pos (γ j))).2 hR2)
        _ = _ := by ring
    have h3_eq : ((1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep) *
        ∫ θ in (0 : ℝ)..(2 * π), ∑ k : Fin m, ‖circleMap 0 1 θ - X k‖ ^ (-(γ k)) =
        ((1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep) * I_W := rfl
    have hKj_le : K_j j ≤ ∑ k : Fin m, K_j k :=
      Finset.single_le_sum (fun k _ ↦ hKj_nn k) (Finset.mem_univ j)
    calc _ ≤ (10 * M_sep * π / (1 - γ j)) / R ^ (γ j) +
            (4 * π * M_sep * 2 ^ (γ j)) / R ^ (γ j) +
            ((1 + 16 / (mathcalR0 X) ^ 2) * 2 * M_sep * I_W * 2 ^ (γ j)) / R ^ (γ j) := by
          linarith [h1_R, h2_R, h3_R, h3_eq]
      _ = K_j j / R ^ (γ j) := by dsimp [K_j]; ring
      _ ≤ (∑ k : Fin m, K_j k) / R ^ (γ j) :=
          div_le_div_of_nonneg_right hKj_le (Real.rpow_nonneg hR_pos.le _)

/-- Corner growth bound near `X j` for `(schwarzIntegral φ Z).re` when `φ : ℂ → ℝ` is measurable
along `C(0, 1)` and satisfies `|φ S| ≤ c * ∏ k, ‖S - X k‖ ^ (-(γ k))` (`0 < γ k < 1`). -/
theorem exists_bound_re_schwarzIntegral_near_corner {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    {r₀ c : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4)
    {γ : Fin m → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_lt : ∀ k, γ k < 1)
    {φ : ℂ → ℝ}
    (hφ_meas : AEStronglyMeasurable (fun θ ↦ φ (circleMap 0 1 θ)) volume)
    (hφ_bound : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      |φ S| ≤ c * ∏ k, ‖S - X k‖ ^ (-(γ k))) :
    CircleIntegrable φ 0 1 ∧
      ∃ C ≥ 0, ∀ j : Fin m, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 2) (X j),
        |(schwarzIntegral φ Z).re| ≤ C / (mathcalR X Z) ^ (γ j) := by
  have hR0_pos : 0 < mathcalR0 X := by linarith
  obtain ⟨S₀, hS₀⟩ := sphere_sdiff_cornerSet_nonempty X
  have hc_nn : 0 ≤ c := by
    have hp : 0 < ∏ k, ‖S₀ - X k‖ ^ (-(γ k)) := Finset.prod_pos fun k _ ↦
      Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hS₀.2 ⟨k, h.symm⟩)) _
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hφ_bound S₀ hS₀)) hp
  obtain ⟨_, _, hglob⟩ := prod_rpow_neg_bounds hm hX hR0_pos hγ_pos hγ_lt
  let M_sep : ℝ := ∏ l : Fin m, max ((mathcalR0 X / 2) ^ (-(γ l))) 1
  have hsum_ci := circleIntegrable_finset_sum (fun k S ↦ ‖S - X k‖ ^ (-(γ k)))
    fun k ↦ circleIntegrable_norm_sub_rpow_neg (hX k) (hγ_pos k).le (hγ_lt k)
  have hφ_ci : CircleIntegrable φ 0 1 := by
    have hmaj : CircleIntegrable
        (fun S ↦ (c * (2 * M_sep)) * ∑ k : Fin m, ‖S - X k‖ ^ (-(γ k))) 0 1 :=
      hsum_ci.1.const_mul (c * (2 * M_sep))
    refine hmaj.mono_fun' hφ_meas.restrict (ae_restrict_of_ae ?_)
    filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
    have hS : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
      ⟨circleMap_mem_sphere 0 zero_le_one θ, hθ⟩
    rw [Real.norm_eq_abs]
    exact ((hφ_bound _ hS).trans (mul_le_mul_of_nonneg_left (hglob _ hS) hc_nn)).trans_eq (by ring)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
    exists_bound_poisson_prod_near_corner hm hX hr₀_pos hr₀_lt hγ_pos hγ_lt
  refine ⟨hφ_ci, (2 * π)⁻¹ * c * C₀, by positivity, fun j Z hZ ↦ ?_⟩
  obtain ⟨g, hg_ci, hg_ae, hg_int⟩ := hC₀ j Z hZ
  have hZ_abs : Z ∈ ball (0 : ℂ) |(1 : ℝ)| := by simpa using hZ.1
  have hZ_not : Z ∉ sphere (0 : ℂ) |(1 : ℝ)| :=
    Set.disjoint_right.mp Metric.sphere_disjoint_ball hZ_abs
  have hp_ci : CircleIntegrable (fun S ↦ poissonKernel 0 Z S * φ S) 0 1 :=
    hφ_ci.fun_continuousOn_mul (TauCeti.continuousOn_poissonKernel hZ_not)
  rw [re_schwarzIntegral_eq_planarPoissonIntegral hφ_ci hZ.1, TauCeti.planarPoissonIntegral_def,
    Real.circleAverage_def, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 Real.two_pi_pos)]
  have hint_abs : |∫ θ in (0 : ℝ)..(2 * π),
      poissonKernel 0 Z (circleMap 0 1 θ) * φ (circleMap 0 1 θ)| ≤
      c * ∫ θ in (0 : ℝ)..(2 * π), g (circleMap 0 1 θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
      (intervalIntegral.integral_mono_ae Real.two_pi_pos.le hp_ci.norm (hg_ci.const_mul c) ?_)
    filter_upwards [ae_circleMap_notMem_cornerSet X, hg_ae] with θ hθ hgae
    set S := circleMap 0 1 θ
    have hS_sph : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
    have hpk_nn : 0 ≤ poissonKernel 0 Z S := TauCeti.poissonKernel_nonneg (by
      rw [sub_zero, sub_zero, mem_sphere_zero_iff_norm.1 hS_sph]
      exact (mem_ball_zero_iff.1 hZ.1).le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpk_nn]
    calc poissonKernel 0 Z S * |φ S|
        ≤ (1 + poissonKernel 0 Z S) * (c * ∏ k, ‖S - X k‖ ^ (-(γ k))) :=
          mul_le_mul (by linarith) (hφ_bound S ⟨hS_sph, hθ⟩) (abs_nonneg _) (by linarith)
      _ = c * ((1 + poissonKernel 0 Z S) * ∏ k, ‖S - X k‖ ^ (-(γ k))) := by ring
      _ ≤ c * g S := mul_le_mul_of_nonneg_left hgae hc_nn
  calc (2 * π)⁻¹ * |∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 Z • φ) (circleMap 0 1 θ)|
      ≤ (2 * π)⁻¹ * (c * (C₀ / (mathcalR X Z) ^ (γ j))) :=
        mul_le_mul_of_nonneg_left
          (hint_abs.trans (mul_le_mul_of_nonneg_left hg_int hc_nn)) (by positivity)
    _ = ((2 * π)⁻¹ * c * C₀) / (mathcalR X Z) ^ (γ j) := by ring

/-- Corner growth bound near `X j` for `∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z` when
`ψ : ℂ → ℂ` is measurable along `C(0, 1)` and satisfies
`‖ψ S‖ ≤ c * ∏ k, ‖S - X k‖ ^ (-(γ k))` (`0 < γ k < 1`). -/
theorem exists_bound_circleIntegral_mul_cauchyUnitCircleK_near_corner {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1)
    {r₀ c : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4)
    {γ : Fin m → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_lt : ∀ k, γ k < 1)
    {ψ : ℂ → ℂ}
    (hψ_meas : AEStronglyMeasurable (fun θ ↦ ψ (circleMap 0 1 θ)) volume)
    (hψ_bound : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖ψ S‖ ≤ c * ∏ k, ‖S - X k‖ ^ (-(γ k))) :
    CircleIntegrable ψ 0 1 ∧
      ∃ C ≥ 0, ∀ j : Fin m, ∀ Z ∈ closedDiskAt (ball (0 : ℂ) 1) (r₀ / 2) (X j),
        ‖∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z‖ ≤ C / (mathcalR X Z) ^ (γ j) := by
  have hR0_pos : 0 < mathcalR0 X := by linarith
  obtain ⟨S₀, hS₀⟩ := sphere_sdiff_cornerSet_nonempty X
  have hc_nn : 0 ≤ c := by
    have hp : 0 < ∏ k, ‖S₀ - X k‖ ^ (-(γ k)) := Finset.prod_pos fun k _ ↦
      Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hS₀.2 ⟨k, h.symm⟩)) _
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hψ_bound S₀ hS₀)) hp
  obtain ⟨_, _, hglob⟩ := prod_rpow_neg_bounds hm hX hR0_pos hγ_pos hγ_lt
  let M_sep : ℝ := ∏ l : Fin m, max ((mathcalR0 X / 2) ^ (-(γ l))) 1
  have hsum_ci := circleIntegrable_finset_sum (fun k S ↦ ‖S - X k‖ ^ (-(γ k)))
    fun k ↦ circleIntegrable_norm_sub_rpow_neg (hX k) (hγ_pos k).le (hγ_lt k)
  have hψ_ci : CircleIntegrable ψ 0 1 := by
    have hmaj : CircleIntegrable
        (fun S ↦ (c * (2 * M_sep)) * ∑ k : Fin m, ‖S - X k‖ ^ (-(γ k))) 0 1 :=
      hsum_ci.1.const_mul (c * (2 * M_sep))
    refine circleIntegrable_of_norm_bound hψ_meas hmaj ?_
    filter_upwards [ae_circleMap_notMem_cornerSet X] with θ hθ
    have hS : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ cornerSet X :=
      ⟨circleMap_mem_sphere 0 zero_le_one θ, hθ⟩
    exact ((hψ_bound _ hS).trans (mul_le_mul_of_nonneg_left (hglob _ hS) hc_nn)).trans_eq (by ring)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
    exists_bound_poisson_prod_near_corner hm hX hr₀_pos hr₀_lt hγ_pos hγ_lt
  refine ⟨hψ_ci, c * C₀, by positivity, fun j Z hZ ↦ ?_⟩
  obtain ⟨g, hg_ci, hg_ae, hg_int⟩ := hC₀ j Z hZ
  have hZ_not : Z ∉ sphere (0 : ℂ) 1 := fun h ↦ by
    linarith [mem_sphere_zero_iff_norm.1 h, mem_ball_zero_iff.1 hZ.1]
  have hk_cont : Continuous fun θ ↦ cauchyUnitCircleK (circleMap 0 1 θ) Z :=
    (continuousOn_cauchyUnitCircleK hZ_not).comp_continuous (continuous_circleMap 0 1)
      fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ
  have hae_le : ∀ᵐ θ ∂volume,
      ‖ψ (circleMap 0 1 θ) * cauchyUnitCircleK (circleMap 0 1 θ) Z‖ ≤
        c * g (circleMap 0 1 θ) := by
    filter_upwards [ae_circleMap_notMem_cornerSet X, hg_ae] with θ hθ hgae
    set S := circleMap 0 1 θ
    have hS_sph : S ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
    rw [norm_mul, norm_cauchyUnitCircleK_eq hS_sph (ball_subset_closedBall hZ.1)
      (circleMap_ne_mem_ball hZ.1 θ)]
    calc ‖ψ S‖ * (1 + poissonKernel 0 Z S)
        ≤ (c * ∏ k, ‖S - X k‖ ^ (-(γ k))) * (1 + poissonKernel 0 Z S) :=
          mul_le_mul_of_nonneg_right (hψ_bound S ⟨hS_sph, hθ⟩) (by
            rw [← norm_cauchyUnitCircleK_eq hS_sph (ball_subset_closedBall hZ.1)
              (circleMap_ne_mem_ball hZ.1 θ)]; exact norm_nonneg _)
      _ = c * ((1 + poissonKernel 0 Z S) * ∏ k, ‖S - X k‖ ^ (-(γ k))) := by ring
      _ ≤ c * g S := mul_le_mul_of_nonneg_left hgae hc_nn
  have hcm : CircleIntegrable (fun S ↦ c * g S) 0 1 := hg_ci.const_mul c
  have hprod_ci : CircleIntegrable (fun S ↦ ψ S * cauchyUnitCircleK S Z) 0 1 :=
    circleIntegrable_of_norm_bound (hψ_meas.mul hk_cont.aestronglyMeasurable) hcm hae_le
  calc ‖∮ S in C(0, 1), ψ S * cauchyUnitCircleK S Z‖
      ≤ ∫ θ in (0 : ℝ)..(2 * π), c * g (circleMap 0 1 θ) :=
        norm_circleIntegral_le_of_ae_bound hprod_ci hcm hae_le
    _ = c * ∫ θ in (0 : ℝ)..(2 * π), g (circleMap 0 1 θ) := intervalIntegral.integral_const_mul _ _
    _ ≤ c * (C₀ / (mathcalR X Z) ^ (γ j)) := mul_le_mul_of_nonneg_left hg_int hc_nn
    _ = (c * C₀) / (mathcalR X Z) ^ (γ j) := by ring

end CornerGrowthBounds

end Papers.arxiv_2504_17351
