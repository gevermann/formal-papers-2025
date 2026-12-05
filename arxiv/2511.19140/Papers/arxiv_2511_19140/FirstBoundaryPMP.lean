module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu. Sachkov, "Families of Lorentzian problems on the Heisenberg group", arXiv:2511.19140
(2025-11-24), https://arxiv.org/abs/2511.19140. Original paper copyright (c) 2025 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_19140/README.md. -/

public import Papers.arxiv_2511_19140.FirstInvariantProfile

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Attainable-Set Cone Rescaling, Boundary Surface, and Pontryagin Maximum Principle

Formalization of the attainable-set and Pontryagin maximum principle half of Section 2.2
("Invariant set") of Yu. Sachkov, *Families of Lorentzian problems on the Heisenberg group*
(`arXiv:2511.19140`):

- **Cone time-rescaling invariance**: `firstAttainableSetAt_eq_firstAttainableSet`
  (`𝒜(t₁) = 𝒜` for every `0 < t₁`).
- **Interior attainability & frontier inclusion**:
  `interior_firstInvariantDomain_subset_firstAttainableSet` and
  `frontier_firstAttainableSetAt_subset_surface` (`∂𝒜(t₁) ⊆ S`).
- **Proposition 1 (`|z|`)**: `first_boundary_trajectory_eq`, showing that any admissible trajectory
  from `q₀ = (0, 0, 0)` reaching `frontier (firstAttainableSetAt ε t₁)` satisfies
  `q(t₁) ∈ firstBoundarySurface ε`.
- **Theorem 1 (`Ham`, `max`, `nontriv`)**: `first_pontryagin_boundary_necessary`, establishing
  the Pontryagin maximum principle (nontrivial Lipschitz covector curve `h(t)` satisfying the
  adjoint integral equations and a.e. Hamiltonian maximization on `(0, t₁]`) for every boundary
  trajectory `q(t₁) ∈ frontier (firstAttainableSetAt ε t₁)`.

## Main declarations

- `Papers.arxiv_2511_19140.firstAttainableSetAt_eq_firstAttainableSet`: time-rescaling
  invariance `𝒜(t₁) = 𝒜` for `0 < t₁`.
- `Papers.arxiv_2511_19140.interior_firstInvariantDomain_subset_firstAttainableSet`,
  `Papers.arxiv_2511_19140.frontier_firstAttainableSetAt_subset_surface`: interior attainability
  and frontier inclusion in `S`.
- `Papers.arxiv_2511_19140.first_boundary_trajectory_eq`: Proposition 1 (`|z|`).
- `Papers.arxiv_2511_19140.first_pontryagin_boundary_necessary`: Theorem 1 (`Ham`, `max`,
  `nontriv`).

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Section 2.2):
  Theorem 1 and Proposition 1.

## Formalization Notes

- In `lor_heis2.tex` line 265, the reflection symmetry `z ↦ -z` alone does not preserve the
  vertical velocity `ż = -(y/2) u₁ + (x/2) u₂ + ε u₃`; `first_pontryagin_boundary_necessary`
  and `interior_firstInvariantDomain_subset_firstAttainableSet` use the true symmetry
  `(y, z) ↦ (-y, -z)` with `(u₂, u₃) ↦ (-u₂, -u₃)` (`IsAdmissibleTrajectory.reflect_yz`).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### Cone time-rescaling invariance `𝒜(t₁) = 𝒜` for `0 < t₁` -/

/-- Any point reachable in exact time `t₁` is reachable in arbitrary nonnegative time. -/
theorem firstAttainableSetAt_subset_firstAttainableSet (ε t₁ : ℝ) :
    firstAttainableSetAt ε t₁ ⊆ firstAttainableSet ε :=
  fun _ ⟨q, u, hadm, hq0, hqt₁⟩ ↦ ⟨t₁, q, u, hadm, hq0, hqt₁⟩

private lemma IsAdmissibleTrajectory.rescale_time {ε T t₁ : ℝ} (hT : 0 < T) (ht₁ : 0 < t₁)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet T q u) :
    IsAdmissibleTrajectory ε firstControlSet t₁
      (fun t ↦ q ((T / t₁) * t)) (fun t ↦ (T / t₁) • u ((T / t₁) * t)) := by
  set c := T / t₁
  have hc_pos : 0 < c := div_pos hT ht₁
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hmaps : MapsTo (fun t ↦ c * t) (Icc 0 t₁) (Icc 0 T) := fun t ht ↦
    ⟨mul_nonneg hc_pos.le ht.1,
     by calc c * t ≤ (T / t₁) * t₁ := mul_le_mul_of_nonneg_left ht.2 hc_pos.le
          _ = T := div_mul_cancel₀ T ht₁.ne'⟩
  have h_comp_int : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 T →
      ∀ t ∈ Icc 0 t₁, IntervalIntegrable (fun s ↦ c * f (c * s)) volume 0 t := by
    intro f hf t ht
    have ht_mem : c * t ∈ uIcc 0 T := (uIcc_of_le hadm.nonneg_time).symm ▸ hmaps ht
    have hcomp := (hf.mono_set (uIcc_subset_uIcc_left ht_mem)).comp_mul_left (c := c)
    rw [zero_div, mul_div_cancel_left₀ t hc_ne] at hcomp
    exact hcomp.const_mul c
  refine
    { nonneg_time := ht₁.le
      continuousOn_q := hadm.continuousOn_q.comp (by fun_prop) hmaps
      bounded_u := by
        rcases hadm.bounded_u with ⟨M, hM⟩
        refine ⟨c * M, fun t ht ↦ ?_⟩
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        exact mul_le_mul_of_nonneg_left (hM (c * t) (hmaps ht)) hc_pos.le
      integrable_u1 := by
        simpa [Prod.smul_fst, smul_eq_mul] using
          h_comp_int hadm.integrable_u1 t₁ ⟨ht₁.le, le_rfl⟩
      integrable_u2 := by
        simpa [Prod.smul_snd, Prod.smul_fst, smul_eq_mul] using
          h_comp_int hadm.integrable_u2 t₁ ⟨ht₁.le, le_rfl⟩
      integrable_u3 := by
        simpa [Prod.smul_snd, smul_eq_mul] using
          h_comp_int hadm.integrable_u3 t₁ ⟨ht₁.le, le_rfl⟩
      integrable_z_vel := by
        have heq : (fun t ↦ -((q (c * t)).2.1 / 2) * (c • u (c * t)).1 +
            (q (c * t)).1 / 2 * (c • u (c * t)).2.1 + ε * (c • u (c * t)).2.2) =
            fun t ↦ c * (-((q (c * t)).2.1 / 2) * (u (c * t)).1 +
              (q (c * t)).1 / 2 * (u (c * t)).2.1 + ε * (u (c * t)).2.2) := by
          funext t; simp [smul_eq_mul]; ring
        rw [heq]; exact h_comp_int hadm.integrable_z_vel t₁ ⟨ht₁.le, le_rfl⟩
      integral_x := fun t ht ↦ by
        simp only [Prod.smul_fst, smul_eq_mul, mul_zero]
        have hcomp := intervalIntegral.smul_integral_comp_mul_left
          (f := fun r ↦ (u r).1) (a := 0) (b := t) c
        rw [smul_eq_mul, mul_zero] at hcomp
        rw [intervalIntegral.integral_const_mul, hcomp, hadm.integral_x (c * t) (hmaps ht)]
      integral_y := fun t ht ↦ by
        simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_zero]
        have hcomp := intervalIntegral.smul_integral_comp_mul_left
          (f := fun r ↦ (u r).2.1) (a := 0) (b := t) c
        rw [smul_eq_mul, mul_zero] at hcomp
        rw [intervalIntegral.integral_const_mul, hcomp, hadm.integral_y (c * t) (hmaps ht)]
      integral_z := fun t ht ↦ by
        have heq : (fun s ↦ -((q (c * s)).2.1 / 2) * (c • u (c * s)).1 +
            (q (c * s)).1 / 2 * (c • u (c * s)).2.1 + ε * (c • u (c * s)).2.2) =
            fun s ↦ c * (-((q (c * s)).2.1 / 2) * (u (c * s)).1 +
              (q (c * s)).1 / 2 * (u (c * s)).2.1 + ε * (u (c * s)).2.2) := by
          funext s; simp [smul_eq_mul]; ring
        rw [heq, intervalIntegral.integral_const_mul]
        have hcomp := intervalIntegral.smul_integral_comp_mul_left
          (f := fun r ↦ -((q r).2.1 / 2) * (u r).1 + (q r).1 / 2 * (u r).2.1 + ε * (u r).2.2)
          (a := 0) (b := t) c
        rw [smul_eq_mul, mul_zero] at hcomp
        simp only [mul_zero]
        rw [hcomp, hadm.integral_z (c * t) (hmaps ht)]
      ae_mem_U := by
        have hqmp := Measure.quasiMeasurePreserving_smul (E := ℝ) (μ := volume) hc_ne
        have hae_all : ∀ᵐ r ∂volume, r ∈ Ioc 0 T → u r ∈ firstControlSet :=
          (ae_restrict_iff' measurableSet_Ioc).mp hadm.ae_mem_U
        have hae_smul : ∀ᵐ t ∂volume, c * t ∈ Ioc 0 T → u (c * t) ∈ firstControlSet := by
          simpa [smul_eq_mul] using hqmp.ae hae_all
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hae_smul] with t ht htIoc
        have hpre : c * t ∈ Ioc 0 T := ⟨mul_pos hc_pos htIoc.1,
          by calc c * t ≤ (T / t₁) * t₁ := mul_le_mul_of_nonneg_left htIoc.2 hc_pos.le
              _ = T := div_mul_cancel₀ T ht₁.ne'⟩
        exact smul_mem_firstControlSet hc_pos.le (ht hpre) }

/-- For `0 < t₁`, every point in `firstAttainableSet ε` is reachable in exact time `t₁`. -/
theorem firstAttainableSet_subset_firstAttainableSetAt {ε t₁ : ℝ} (ht₁ : 0 < t₁) :
    firstAttainableSet ε ⊆ firstAttainableSetAt ε t₁ := by
  rintro q₁ ⟨T, q, u, hadm, hq0, rfl⟩
  rcases hadm.nonneg_time.eq_or_lt with hT0 | hTpos
  · subst hT0
    refine ⟨fun _ ↦ heisOne, fun _ ↦ (0, 0, 0), ?_, rfl, hq0.symm⟩
    exact
      { nonneg_time := ht₁.le
        continuousOn_q := continuousOn_const
        bounded_u := ⟨0, fun _ _ ↦ by simp⟩
        integrable_u1 := intervalIntegrable_const
        integrable_u2 := intervalIntegrable_const
        integrable_u3 := intervalIntegrable_const
        integrable_z_vel := by
          convert (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t₁)
            using 1
          funext _; simp [heisOne_def]
        integral_x := fun _ _ ↦ by simp
        integral_y := fun _ _ ↦ by simp
        integral_z := fun _ _ ↦ by simp
        ae_mem_U := Filter.Eventually.of_forall fun _ ↦ by simp }
  · refine ⟨fun t ↦ q ((T / t₁) * t), fun t ↦ (T / t₁) • u ((T / t₁) * t),
      hadm.rescale_time hTpos ht₁, by simp [hq0], by simp [div_mul_cancel₀ T ht₁.ne']⟩

/-- Positive-cone time-rescaling invariance: `firstAttainableSetAt ε t₁ = firstAttainableSet ε`
for every `0 < t₁`. -/
theorem firstAttainableSetAt_eq_firstAttainableSet {ε t₁ : ℝ} (ht₁ : 0 < t₁) :
    firstAttainableSetAt ε t₁ = firstAttainableSet ε :=
  Subset.antisymm (firstAttainableSetAt_subset_firstAttainableSet ε t₁)
    (firstAttainableSet_subset_firstAttainableSetAt ht₁)

/-! ### Interior attainability, frontier inclusion, Proposition 1, and Theorem 1 -/

private lemma interior_firstInvariantDomain_pos_z_subset_firstAttainableSet {ε : ℝ} (hε : 0 < ε) :
    firstPositiveDomain ε ⊆ firstAttainableSet ε := by
  rintro ⟨x₁, y₁, z₁⟩ hq
  rw [mem_firstPositiveDomain_iff] at hq
  obtain ⟨hxy, hz_pos, hz_lt⟩ := hq
  have hx_pos : 0 < x₁ := (abs_nonneg y₁).trans_lt hxy
  have hxy_diff_pos : 0 < x₁ ^ 2 - y₁ ^ 2 := by
    rw [← sq_abs y₁]; nlinarith [abs_nonneg y₁]
  set w₁ := (x₁ ^ 2 - y₁ ^ 2) / (2 * ε ^ 2)
  have hw₁_pos : 0 < w₁ := div_pos hxy_diff_pos (by positivity)
  set τ₁ := Real.arcosh (w₁ + 1)
  have hτ₁_pos : 0 < τ₁ := Real.arcosh_pos (by linarith)
  have hcosh_τ₁ : Real.cosh τ₁ = w₁ + 1 := Real.cosh_arcosh (by linarith)
  let Z : ℝ → ℝ := fun τ ↦
    ((x₁ ^ 2 - y₁ ^ 2) / (4 * (Real.cosh τ - 1))) * (Real.sinh τ - τ) + ε ^ 2 * τ
  have hZ_cont : ContinuousOn Z (Ioc 0 τ₁) := by
    intro τ hτ
    have hcm1_ne : Real.cosh τ - 1 ≠ 0 := by linarith [Real.one_lt_cosh.mpr hτ.1.ne']
    exact (((continuousAt_const.div
      (continuousAt_const.mul (Real.continuous_cosh.continuousAt.sub continuousAt_const))
      (mul_ne_zero four_ne_zero hcm1_ne)).mul
      (Real.continuous_sinh.continuousAt.sub continuousAt_id)).add
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hZ_tendsto : Tendsto Z (𝓝[>] 0) (𝓝 0) := by
    have hsinh_sub_bound : ∀ τ : ℝ, 0 < τ →
        0 ≤ Real.sinh τ - τ ∧ Real.sinh τ - τ ≤ τ * (Real.cosh τ - 1) := by
      intro τ hτ
      have hg0 : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.sinh x - x) (Real.cosh s - 1) s := fun s ↦
        ((Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have hmono1 : MonotoneOn (fun s ↦ Real.sinh s - s) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ ↦ (hg0 s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg0 s).differentiableAt.differentiableWithinAt)
          (fun s _ ↦ by rw [(hg0 s).deriv]; linarith [Real.one_le_cosh s])
      have h1 := hmono1 self_mem_Ici (le_of_lt hτ) (le_of_lt hτ)
      simp only [Real.sinh_zero, sub_self] at h1
      let g : ℝ → ℝ := fun s ↦ s * (Real.cosh s - 1) - (Real.sinh s - s)
      have hg_deriv : ∀ s : ℝ, HasDerivAt g (s * Real.sinh s) s := fun s ↦
        (((hasDerivAt_id' s).mul ((Real.hasDerivAt_cosh s).sub_const 1)).sub
          ((Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s))).congr_deriv (by ring)
      have hmono2 : MonotoneOn g (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Ici] at hs; rw [(hg_deriv s).deriv]
            exact mul_nonneg (le_of_lt hs) (Real.sinh_nonneg_iff.mpr (le_of_lt hs)))
      have h2 := hmono2 self_mem_Ici (le_of_lt hτ) (le_of_lt hτ)
      dsimp [g] at h2; simp only [zero_mul, Real.sinh_zero, sub_self] at h2
      exact ⟨h1, by linarith⟩
    have h_upper : ∀ᶠ τ in 𝓝[>] 0, |Z τ| ≤ ((x₁ ^ 2 - y₁ ^ 2) / 4 + ε ^ 2) * τ := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hcm1_pos : 0 < Real.cosh τ - 1 := by linarith [Real.one_lt_cosh.mpr hτ.ne']
      obtain ⟨hlow, hhigh⟩ := hsinh_sub_bound τ hτ
      have hterm1_nonneg : 0 ≤ ((x₁ ^ 2 - y₁ ^ 2) / (4 * (Real.cosh τ - 1))) * (Real.sinh τ - τ) :=
        mul_nonneg (div_nonneg hxy_diff_pos.le (by positivity)) hlow
      have hterm1_le : ((x₁ ^ 2 - y₁ ^ 2) / (4 * (Real.cosh τ - 1))) * (Real.sinh τ - τ) ≤
          ((x₁ ^ 2 - y₁ ^ 2) / 4) * τ := by
        calc ((x₁ ^ 2 - y₁ ^ 2) / (4 * (Real.cosh τ - 1))) * (Real.sinh τ - τ)
            ≤ ((x₁ ^ 2 - y₁ ^ 2) / (4 * (Real.cosh τ - 1))) * (τ * (Real.cosh τ - 1)) :=
              mul_le_mul_of_nonneg_left hhigh (div_nonneg hxy_diff_pos.le (by positivity))
          _ = ((x₁ ^ 2 - y₁ ^ 2) / 4) * τ := by field_simp [hcm1_pos.ne']
      rw [abs_of_nonneg (add_nonneg hterm1_nonneg (mul_nonneg (sq_nonneg ε) (le_of_lt hτ)))]
      linarith
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (by simpa [Real.norm_eq_abs] using h_upper) ?_)
    have h0 : Tendsto (fun τ : ℝ ↦ ((x₁ ^ 2 - y₁ ^ 2) / 4 + ε ^ 2) * τ) (𝓝[>] 0)
        (𝓝 (((x₁ ^ 2 - y₁ ^ 2) / 4 + ε ^ 2) * 0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul _
    rwa [mul_zero] at h0
  have hZ_τ₁ : Z τ₁ = firstBoundaryProfile ε x₁ y₁ := by
    rw [firstBoundaryProfile_def]; dsimp [Z]
    have hcm1 : Real.cosh τ₁ - 1 = (x₁ ^ 2 - y₁ ^ 2) / (2 * ε ^ 2) := by
      dsimp [w₁] at hcosh_τ₁; linarith
    have hfrac : (x₁ ^ 2 - y₁ ^ 2) / (4 * (Real.cosh τ₁ - 1)) = ε ^ 2 / 2 := by
      rw [hcm1]; field_simp [hxy_diff_pos.ne', hε.ne']; ring
    change ((x₁ ^ 2 - y₁ ^ 2) / (4 * (Real.cosh τ₁ - 1))) * (Real.sinh τ₁ - τ₁) + ε ^ 2 * τ₁ =
      (ε ^ 2 / 2) * (Real.sinh τ₁ + τ₁)
    rw [hfrac]; ring
  have h_small : ∀ᶠ τ in 𝓝[>] 0, Z τ < z₁ := hZ_tendsto.eventually (Iio_mem_nhds hz_pos)
  obtain ⟨r, hr_pos, hr⟩ := (Metric.nhdsWithin_basis_ball.eventually_iff).mp h_small
  set δ := min (r / 2) (τ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : δ < τ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hZ_δ_lt : Z δ < z₁ := by
    refine hr ⟨?_, hδ_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨τ, hτ_mem, hZ_τ⟩ := intermediate_value_Ioo hδ_lt.le
    (hZ_cont.mono fun t ht ↦ ⟨hδ_pos.trans_le ht.1, ht.2⟩) ⟨hZ_δ_lt, hZ_τ₁ ▸ hz_lt⟩
  have hτ_pos : 0 < τ := hδ_pos.trans hτ_mem.1
  have hτ_lt : τ < τ₁ := hτ_mem.2
  have hcm1_pos : 0 < Real.cosh τ - 1 := by linarith [Real.one_lt_cosh.mpr hτ_pos.ne']
  have hcm1_ne : Real.cosh τ - 1 ≠ 0 := hcm1_pos.ne'
  set a := (-x₁ * Real.sinh τ + y₁ * (Real.cosh τ - 1)) / (2 * (Real.cosh τ - 1))
  set b := (-x₁ * (Real.cosh τ - 1) + y₁ * Real.sinh τ) / (2 * (Real.cosh τ - 1))
  have hab_diff : a ^ 2 - b ^ 2 = (x₁ ^ 2 - y₁ ^ 2) / (2 * (Real.cosh τ - 1)) := by
    have hcs := Real.cosh_sq_sub_sinh_sq τ
    dsimp [a, b]; field_simp [hcm1_ne]
    linear_combination -(x₁ ^ 2 - y₁ ^ 2) * hcs
  have hcosh_lt : Real.cosh τ < Real.cosh τ₁ := by
    have h1 := Real.one_lt_cosh.mpr hτ_pos.ne'
    have h2 := Real.one_lt_cosh.mpr hτ₁_pos.ne'
    exact (Real.arcosh_lt_arcosh (by linarith) (by linarith)).mp
      (by rwa [Real.arcosh_cosh hτ_pos.le, Real.arcosh_cosh hτ₁_pos.le])
  have hab_gt_ε2 : ε ^ 2 < a ^ 2 - b ^ 2 := by
    rw [hab_diff]
    have hcm1_lt : Real.cosh τ - 1 < (x₁ ^ 2 - y₁ ^ 2) / (2 * ε ^ 2) := by
      dsimp [w₁] at hcosh_τ₁; linarith
    rw [lt_div_iff₀ (by positivity)] at hcm1_lt ⊢; nlinarith
  have ha_neg : a < 0 := by
    have hsc : Real.cosh τ - 1 < Real.sinh τ := by
      rw [Real.cosh_eq, Real.sinh_eq]
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ_pos)]
    have hy_le : y₁ * (Real.cosh τ - 1) ≤ |y₁| * (Real.cosh τ - 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self y₁) hcm1_pos.le
    exact div_neg_of_neg_of_pos (by nlinarith [abs_nonneg y₁]) (by positivity)
  let q : ℝ → HeisVec := fun s ↦
    (-a * Real.sinh s + b * (Real.cosh s - 1),
      b * Real.sinh s - a * (Real.cosh s - 1),
      ((a ^ 2 - b ^ 2) / 2) * (Real.sinh s - s) + ε ^ 2 * s)
  let u : ℝ → HeisVec := fun s ↦
    (-a * Real.cosh s + b * Real.sinh s, b * Real.cosh s - a * Real.sinh s, ε)
  have hu_mem : ∀ s : ℝ, u s ∈ firstControlSet := by
    intro s
    rw [mem_firstControlSet_iff]
    have hcs := Real.cosh_sq_sub_sinh_sq s
    have hu_sq : (u s).2.1 ^ 2 + (u s).2.2 ^ 2 ≤ (u s).1 ^ 2 := by
      dsimp [u]
      have hid : (-a * Real.cosh s + b * Real.sinh s) ^ 2 -
          ((b * Real.cosh s - a * Real.sinh s) ^ 2 + ε ^ 2) =
          (a ^ 2 - b ^ 2) * (Real.cosh s ^ 2 - Real.sinh s ^ 2) - ε ^ 2 := by ring
      rw [hcs, mul_one] at hid; linarith
    have hu1_pos : 0 < (u s).1 := by
      dsimp [u]
      have hsinh_abs : |Real.sinh s| < Real.cosh s := by
        rw [abs_lt, Real.cosh_eq, Real.sinh_eq]
        constructor <;> linarith [Real.exp_pos s, Real.exp_pos (-s)]
      have hb_abs : |b| < -a := by rw [abs_lt]; constructor <;> nlinarith [sq_pos_of_pos hε]
      have hprod : |b * Real.sinh s| < (-a) * Real.cosh s := by
        rw [abs_mul]
        calc |b| * |Real.sinh s| ≤ (-a) * |Real.sinh s| :=
              mul_le_mul_of_nonneg_right hb_abs.le (abs_nonneg _)
          _ < (-a) * Real.cosh s := mul_lt_mul_of_pos_left hsinh_abs (by linarith)
      linarith [(abs_lt.mp hprod).1]
    rw [← Real.sqrt_sq hu1_pos.le]
    exact Real.sqrt_le_sqrt hu_sq
  have hqx_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ (q r).1) (u s).1 s := fun s ↦
    ((Real.hasDerivAt_sinh s).const_mul (-a)).add
      (((Real.hasDerivAt_cosh s).sub_const 1).const_mul b)
  have hqy_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ (q r).2.1) (u s).2.1 s := fun s ↦
    ((Real.hasDerivAt_sinh s).const_mul b).sub
      (((Real.hasDerivAt_cosh s).sub_const 1).const_mul a)
  have hqz_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ (q r).2.2)
      (-((q s).2.1 / 2) * (u s).1 + (q s).1 / 2 * (u s).2.1 + ε * (u s).2.2) s := by
    intro s
    refine ((((Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)).const_mul
      ((a ^ 2 - b ^ 2) / 2)).add ((hasDerivAt_id' s).const_mul (ε ^ 2))).congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq s
    dsimp [q, u]
    linear_combination ((a ^ 2 - b ^ 2) / 2) * hcs
  have hq_end3 : (q τ).2.2 = z₁ := by
    dsimp only [q]
    rw [hab_diff]
    have h1 : ((x₁ ^ 2 - y₁ ^ 2) / (2 * (Real.cosh τ - 1)) / 2) * (Real.sinh τ - τ) +
        ε ^ 2 * τ = Z τ := by
      dsimp only [Z]
      have hcm2 : -2 + Real.cosh τ * 2 ≠ 0 := by linarith
      have hcm4 : -4 + Real.cosh τ * 4 ≠ 0 := by linarith
      field_simp [hcm1_ne, hcm2, hcm4]; ring
    rw [h1, hZ_τ]
  refine ⟨τ, q, u, ?_, ?_, ?_⟩
  · exact
      { nonneg_time := hτ_pos.le
        continuousOn_q := by fun_prop
        bounded_u := by
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (by fun_prop : Continuous u).continuousOn
          exact ⟨M, hM⟩
        integrable_u1 := (by fun_prop : Continuous fun s ↦ (u s).1).intervalIntegrable _ _
        integrable_u2 := (by fun_prop : Continuous fun s ↦ (u s).2.1).intervalIntegrable _ _
        integrable_u3 := (by fun_prop : Continuous fun s ↦ (u s).2.2).intervalIntegrable _ _
        integrable_z_vel :=
          (by fun_prop : Continuous fun s ↦ -((q s).2.1 / 2) * (u s).1 +
            (q s).1 / 2 * (u s).2.1 + ε * (u s).2.2).intervalIntegrable _ _
        integral_x := fun t _ ↦ by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hqx_deriv s)
            ((by fun_prop : Continuous fun s ↦ (u s).1).intervalIntegrable _ _)]; ring
        integral_y := fun t _ ↦ by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hqy_deriv s)
            ((by fun_prop : Continuous fun s ↦ (u s).2.1).intervalIntegrable _ _)]; ring
        integral_z := fun t _ ↦ by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hqz_deriv s)
            ((by fun_prop : Continuous fun s ↦ -((q s).2.1 / 2) * (u s).1 +
              (q s).1 / 2 * (u s).2.1 + ε * (u s).2.2).intervalIntegrable _ _)]; ring
        ae_mem_U := Filter.Eventually.of_forall hu_mem }
  · ext <;> simp [q]
  · ext
    · dsimp only [q, a, b]
      have hcs := Real.cosh_sq_sub_sinh_sq τ
      field_simp [hcm1_ne]
      linear_combination -x₁ * hcs
    · dsimp only [q, a, b]
      have hcs := Real.cosh_sq_sub_sinh_sq τ
      field_simp [hcm1_ne]
      linear_combination -y₁ * hcs
    · exact hq_end3

/-- Every interior point `{q = (x, y, z) | |y| < x ∧ |z| < φ_ε(x, y)}` of `firstInvariantDomain ε`
belongs to `firstAttainableSet ε`. -/
theorem interior_firstInvariantDomain_subset_firstAttainableSet {ε : ℝ} (hε : 0 < ε) :
    {q : HeisVec | |q.2.1| < q.1 ∧ |q.2.2| < firstBoundaryProfile ε q.1 q.2.1} ⊆
      firstAttainableSet ε := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨hxy, hz_abs⟩
  simp only at hxy hz_abs
  rcases lt_trichotomy z₁ 0 with hz_neg | rfl | hz_pos
  · obtain ⟨T, q, u, hadm, hq0, hqT⟩ :=
      interior_firstInvariantDomain_pos_z_subset_firstAttainableSet hε
        ((mem_firstPositiveDomain_iff (q := (x₁, -y₁, -z₁))).mpr
          ⟨by simpa [abs_neg] using hxy, neg_pos.mpr hz_neg, by
            dsimp only; rw [firstBoundaryProfile_neg_right]
            rwa [abs_of_neg hz_neg] at hz_abs⟩)
    refine ⟨T, fun t ↦ ((q t).1, -(q t).2.1, -(q t).2.2),
      fun t ↦ ((u t).1, -(u t).2.1, -(u t).2.2), hadm.reflect_yz, ?_, ?_⟩
    · ext <;> simp [hq0]
    · ext <;> simp [hqT]
  · refine ⟨1, fun t ↦ (t * x₁, t * y₁, 0), fun _ ↦ (x₁, y₁, 0), ?_, by simp [heisOne_def], by simp⟩
    exact
      { nonneg_time := zero_le_one
        continuousOn_q := by fun_prop
        bounded_u := ⟨‖(x₁, y₁, (0 : ℝ))‖, fun _ _ ↦ le_rfl⟩
        integrable_u1 := intervalIntegrable_const
        integrable_u2 := intervalIntegrable_const
        integrable_u3 := intervalIntegrable_const
        integrable_z_vel := by
          convert (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1)
            using 1
          funext s; ring
        integral_x := fun t _ ↦ by simp [mul_comm]
        integral_y := fun t _ ↦ by simp [mul_comm]
        integral_z := fun t _ ↦ by
          have : (fun s : ℝ ↦ -((s * y₁) / 2) * x₁ + (s * x₁) / 2 * y₁ + ε * 0) =
              fun _ ↦ (0 : ℝ) := by funext s; ring
          rw [this]; simp
        ae_mem_U := Filter.Eventually.of_forall fun _ ↦ by
          rw [mem_firstControlSet_iff]; simpa [Real.sqrt_sq_eq_abs] using hxy.le }
  · exact interior_firstInvariantDomain_pos_z_subset_firstAttainableSet hε
      ((mem_firstPositiveDomain_iff (q := (x₁, y₁, z₁))).mpr
        ⟨hxy, hz_pos, by rwa [abs_of_pos hz_pos] at hz_abs⟩)

private lemma firstInvariantDomain_mem_surface_of_not_mem_interior {ε : ℝ} (hε : 0 < ε)
    {q : HeisVec} (hq_dom : q ∈ firstInvariantDomain ε)
    (hq_nint : q ∉ interior (firstAttainableSet ε)) :
    q ∈ firstBoundarySurface ε := by
  rw [mem_firstInvariantDomain_iff] at hq_dom
  rw [mem_firstBoundarySurface_iff]
  refine ⟨hq_dom.1, ?_⟩
  rcases hq_dom.1.eq_or_lt with hedge | hstrict
  · rw [← hedge, firstBoundaryProfile_self_eq_zero] at hq_dom ⊢
    exact le_antisymm hq_dom.2 (abs_nonneg _)
  · by_contra hne
    have hlt : |q.2.2| < firstBoundaryProfile ε q.1 q.2.1 := lt_of_le_of_ne hq_dom.2 hne
    have h1 : IsOpen {p : HeisVec | |p.2.1| < p.1} :=
      isOpen_lt continuous_snd.fst.abs continuous_fst
    have hcont_diff : ContinuousOn (fun p : HeisVec ↦ |p.2.2| - firstBoundaryProfile ε p.1 p.2.1)
        {p : HeisVec | |p.2.1| < p.1} :=
      continuous_snd.snd.abs.continuousOn.sub
        ((continuousOn_firstBoundaryProfile_heisVec ε).mono fun _ (hp : |_| < _) ↦ hp.le)
    have hU_open : IsOpen
        {p : HeisVec | |p.2.1| < p.1 ∧ |p.2.2| < firstBoundaryProfile ε p.1 p.2.1} := by
      rw [isOpen_iff_mem_nhds]
      rintro p ⟨hp1, hp2⟩
      have hnhds : {r : HeisVec | |r.2.1| < r.1} ∈ 𝓝 p := h1.mem_nhds hp1
      have hcont_at : ContinuousAt
          (fun r : HeisVec ↦ |r.2.2| - firstBoundaryProfile ε r.1 r.2.1) p :=
        (hcont_diff p hp1).continuousAt hnhds
      filter_upwards [hnhds, hcont_at.eventually (Iio_mem_nhds (sub_lt_zero.mpr hp2))] with
        r hr1 hr2
      exact ⟨hr1, sub_lt_zero.mp hr2⟩
    exact hq_nint (interior_maximal (interior_firstInvariantDomain_subset_firstAttainableSet hε)
      hU_open ⟨hstrict, hlt⟩)

/-- For `0 < ε`, the topological frontier of `firstAttainableSet ε` lies on
`firstBoundarySurface ε`. -/
theorem frontier_firstAttainableSet_subset_surface {ε : ℝ} (hε : 0 < ε) :
    frontier (firstAttainableSet ε) ⊆ firstBoundarySurface ε := fun _ hq ↦
  firstInvariantDomain_mem_surface_of_not_mem_interior hε
    ((isClosed_firstInvariantDomain ε).closure_subset_iff.mpr
      (firstAttainableSet_subset_domain hε) hq.1)
    hq.2

/-- For `0 < ε` and `0 < t₁`, `frontier (firstAttainableSetAt ε t₁) ⊆ firstBoundarySurface ε`. -/
theorem frontier_firstAttainableSetAt_subset_surface {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : 0 < t₁) :
    frontier (firstAttainableSetAt ε t₁) ⊆ firstBoundarySurface ε := by
  rw [firstAttainableSetAt_eq_firstAttainableSet ht₁]
  exact frontier_firstAttainableSet_subset_surface hε

/-- **Proposition 1 (`|z|`)**: If an admissible trajectory `(q, u)` on `[0, t₁]` (`0 < t₁`)
from `q₀ = (0, 0, 0)` reaches `frontier (firstAttainableSetAt ε t₁)`, then
`q(t₁) ∈ firstBoundarySurface ε`. -/
theorem first_boundary_trajectory_eq {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : 0 < t₁)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet t₁ q u)
    (hq0 : q 0 = heisOne) (hq_frontier : q t₁ ∈ frontier (firstAttainableSetAt ε t₁)) :
    q t₁ ∈ firstBoundarySurface ε := by
  have hmem_dom : q t₁ ∈ firstInvariantDomain ε :=
    firstAttainableSet_subset_domain hε ⟨t₁, q, u, hadm, hq0, rfl⟩
  rw [firstAttainableSetAt_eq_firstAttainableSet ht₁] at hq_frontier
  exact firstInvariantDomain_mem_surface_of_not_mem_interior hε hmem_dom hq_frontier.2

private def firstTruncatedControl (u : ℝ → HeisVec) (t₁ s : ℝ) : HeisVec :=
  if s ∈ Icc 0 t₁ then u s else 0

private def firstBackwardAdjoint (u : ℝ → HeisVec) (t₁ h_end₁ h_end₂ t : ℝ) : HeisVec :=
  (h_end₁ + ∫ s in t..t₁, (firstTruncatedControl u t₁ s).2.1,
   h_end₂ - ∫ s in t..t₁, (firstTruncatedControl u t₁ s).1, 1)

private lemma firstTruncatedControl_props {ε t₁ : ℝ} (ht₁ : 0 < t₁)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet t₁ q u) :
    (∀ a b : ℝ, IntervalIntegrable (fun s ↦ (firstTruncatedControl u t₁ s).1) volume a b) ∧
    (∀ a b : ℝ, IntervalIntegrable (fun s ↦ (firstTruncatedControl u t₁ s).2.1) volume a b) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ,
      |(firstTruncatedControl u t₁ s).1| ≤ M ∧ |(firstTruncatedControl u t₁ s).2.1| ≤ M := by
  have h_ne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := ae_iff.mpr (by simp)
  have mk_int : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 t₁ →
      ∀ a b : ℝ, IntervalIntegrable (fun s ↦ if s ∈ Icc 0 t₁ then g s else 0) volume a b := by
    intro g hg a b
    have h_ae : (fun s ↦ if s ∈ Icc 0 t₁ then g s else 0) =ᵐ[volume] (Ioc 0 t₁).indicator g := by
      filter_upwards [h_ne0] with s hs0
      have hiff : s ∈ Icc 0 t₁ ↔ s ∈ Ioc 0 t₁ :=
        ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm hs0), h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩
      by_cases hs : s ∈ Ioc 0 t₁ <;> simp [hiff, hs]
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁.le).mp
      hg).integrable_indicator measurableSet_Ioc |>.congr h_ae.symm).intervalIntegrable
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, ?_⟩
  · convert mk_int hadm.integrable_u1 a b using 2 with s
    unfold firstTruncatedControl; split_ifs <;> rfl
  · convert mk_int hadm.integrable_u2 a b using 2 with s
    unfold firstTruncatedControl; split_ifs <;> rfl
  · obtain ⟨M₀, hM₀⟩ := hadm.bounded_u
    refine ⟨max M₀ 0, le_max_right _ _, fun s ↦ ?_⟩
    by_cases hs : s ∈ Icc 0 t₁
    · simp only [firstTruncatedControl, hs, ↓reduceIte]
      have hnt := hM₀ s hs
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hnt
      exact ⟨((le_max_left _ _).trans hnt).trans (le_max_left _ _),
        (((le_max_left _ _).trans (le_max_right _ _)).trans hnt).trans (le_max_left _ _)⟩
    · simp [firstTruncatedControl, hs]

private lemma firstBackwardAdjoint_props {ε t₁ : ℝ} (ht₁ : 0 < t₁)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet t₁ q u)
    (h_end₁ h_end₂ : ℝ) :
    let h := firstBackwardAdjoint u t₁ h_end₁ h_end₂
    (∃ K : ℝ≥0, LipschitzWith K h) ∧
    (∀ t : ℝ, h t ≠ 0) ∧
    (∀ t ∈ Icc 0 t₁, (h t).1 = (h 0).1 - ∫ s in (0 : ℝ)..t, (u s).2.1 * (h s).2.2) ∧
    (∀ t ∈ Icc 0 t₁, (h t).2.1 = (h 0).2.1 + ∫ s in (0 : ℝ)..t, (u s).1 * (h s).2.2) ∧
    (∀ t ∈ Icc 0 t₁, (h t).2.2 = (h 0).2.2) ∧
    (∀ t ∈ Icc 0 t₁,
      (h t).1 = h_end₁ + ∫ s in t..t₁, (u s).2.1 ∧
      (h t).2.1 = h_end₂ - ∫ s in t..t₁, (u s).1) := by
  dsimp only
  obtain ⟨hu_tr_int1, hu_tr_int2, M, hM_nonneg, hu_tr_bdd⟩ := firstTruncatedControl_props ht₁ hadm
  have h_int_bound : ∀ {f : ℝ → ℝ}, (∀ a b, IntervalIntegrable f volume a b) →
      (∀ r, |f r| ≤ M) → ∀ s t, |∫ r in s..t, f r| ≤ M * |s - t| := by
    intro f hf_int hf_bdd s t
    rcases le_total s t with hst | hts
    · calc |∫ r in s..t, f r| ≤ ∫ r in s..t, |f r| :=
            intervalIntegral.abs_integral_le_integral_abs hst
        _ ≤ ∫ _ in s..t, M := intervalIntegral.integral_mono_on hst
            (hf_int s t).abs intervalIntegrable_const fun r _ ↦ hf_bdd r
        _ = M * |s - t| := by simp [abs_of_nonpos (sub_nonpos.mpr hst), smul_eq_mul]; ring
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ r in t..s, f r| ≤ ∫ r in t..s, |f r| :=
            intervalIntegral.abs_integral_le_integral_abs hts
        _ ≤ ∫ _ in t..s, M := intervalIntegral.integral_mono_on hts
            (hf_int t s).abs intervalIntegrable_const fun r _ ↦ hf_bdd r
        _ = M * |s - t| := by simp [abs_of_nonneg (sub_nonneg.mpr hts), smul_eq_mul]; ring
  refine ⟨⟨Real.toNNReal M, lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_⟩,
    fun _ h0 ↦ absurd (congrArg (fun p : HeisVec ↦ p.2.2) h0) one_ne_zero,
    ?_, ?_, fun _ _ ↦ by dsimp only [firstBackwardAdjoint], ?_⟩
  · have hsub1 : (firstBackwardAdjoint u t₁ h_end₁ h_end₂ s).1 -
        (firstBackwardAdjoint u t₁ h_end₁ h_end₂ t).1 =
        ∫ r in s..t, (firstTruncatedControl u t₁ r).2.1 := by
      dsimp only [firstBackwardAdjoint]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hu_tr_int2 s t) (hu_tr_int2 t t₁),
        add_sub_add_left_eq_sub, add_sub_cancel_right]
    have hsub2 : (firstBackwardAdjoint u t₁ h_end₁ h_end₂ s).2.1 -
        (firstBackwardAdjoint u t₁ h_end₁ h_end₂ t).2.1 =
        -(∫ r in s..t, (firstTruncatedControl u t₁ r).1) := by
      dsimp only [firstBackwardAdjoint]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hu_tr_int1 s t) (hu_tr_int1 t t₁)]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm,
        add_neg_cancel_left, neg_add_cancel, add_zero]
    rw [Prod.dist_eq, Prod.dist_eq, Real.coe_toNNReal M hM_nonneg, max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.dist_eq, hsub1]; exact h_int_bound hu_tr_int2 (fun r ↦ (hu_tr_bdd r).2) s t
    · rw [Real.dist_eq, hsub2, abs_neg]; exact h_int_bound hu_tr_int1 (fun r ↦ (hu_tr_bdd r).1) s t
    · rw [Real.dist_eq]
      have h3 : (firstBackwardAdjoint u t₁ h_end₁ h_end₂ s).2.2 -
          (firstBackwardAdjoint u t₁ h_end₁ h_end₂ t).2.2 = 0 := by
        dsimp only [firstBackwardAdjoint]; exact sub_self 1
      rw [h3, abs_zero]
      exact mul_nonneg hM_nonneg (abs_nonneg _)
  · intro t ht
    dsimp only [firstBackwardAdjoint]; simp only [mul_one]
    have hcongr : ∫ s in (0 : ℝ)..t, (firstTruncatedControl u t₁ s).2.1 =
        ∫ s in (0 : ℝ)..t, (u s).2.1 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; simp [firstTruncatedControl, hs.1, hs.2.trans ht.2]
    rw [← hcongr,
      ← intervalIntegral.integral_add_adjacent_intervals (hu_tr_int2 0 t) (hu_tr_int2 t t₁)]
    simp only [sub_eq_add_neg, add_assoc]
    rw [add_left_comm (∫ s in (0 : ℝ)..t, (firstTruncatedControl u t₁ s).2.1),
      add_neg_cancel, add_zero]
  · intro t ht
    dsimp only [firstBackwardAdjoint]; simp only [mul_one]
    have hcongr : ∫ s in (0 : ℝ)..t, (firstTruncatedControl u t₁ s).1 =
        ∫ s in (0 : ℝ)..t, (u s).1 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; simp [firstTruncatedControl, hs.1, hs.2.trans ht.2]
    rw [← hcongr,
      ← intervalIntegral.integral_add_adjacent_intervals (hu_tr_int1 0 t) (hu_tr_int1 t t₁)]
    simp only [sub_eq_add_neg, neg_add, add_assoc]
    rw [add_left_comm (-∫ s in (0 : ℝ)..t, (firstTruncatedControl u t₁ s).1),
      neg_add_cancel, add_zero]
  · intro t ht
    dsimp [firstBackwardAdjoint]
    refine ⟨?_, ?_⟩
    · congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.2] at hs; simp [firstTruncatedControl, ht.1.trans hs.1, hs.2]
    · congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.2] at hs; simp [firstTruncatedControl, ht.1.trans hs.1, hs.2]

private lemma first_pontryagin_covector_after_exit {ε t₁ t₀ : ℝ} (hε : 0 < ε) (ht₁ : 0 < t₁)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet t₁ q u)
    (hq0 : q 0 = heisOne) (hz_eq : (q t₁).2.2 = firstBoundaryProfile ε (q t₁).1 (q t₁).2.1)
    (ht₀_mem : t₀ ∈ Icc 0 t₁) (ht₀_lt : t₀ < t₁)
    (hstrict_after : ∀ t ∈ Ioc t₀ t₁, |(q t).2.1| < (q t).1) :
    let h := firstBackwardAdjoint u t₁
      (-(firstNormalVec ε (q t₁).1 (q t₁).2.1).1 / 2)
      ((firstNormalVec ε (q t₁).1 (q t₁).2.1).2.1 / 2)
    (∀ a ∈ Ioc t₀ t₁,
      (h a).1 = -(firstNormalVec ε (q a).1 (q a).2.1).1 / 2 ∧
      (h a).2.1 = (firstNormalVec ε (q a).1 (q a).2.1).2.1 / 2) ∧
    (∀ᵐ s ∂volume.restrict (Ioc t₀ t₁), ∀ v ∈ firstControlSet,
      v.1 * (h s).1 + v.2.1 * (h s).2.1 + ε * v.2.2 * (h s).2.2 ≤
        (u s).1 * (h s).1 + (u s).2.1 * (h s).2.1 + ε * (u s).2.2 * (h s).2.2) := by
  dsimp only
  set h_end₁ := -(firstNormalVec ε (q t₁).1 (q t₁).2.1).1 / 2
  set h_end₂ := (firstNormalVec ε (q t₁).1 (q t₁).2.1).2.1 / 2
  set h := firstBackwardAdjoint u t₁ h_end₁ h_end₂
  have hinv := isInvariant_firstInvariantDomain hε hadm
    (by rw [hq0]; exact heisOne_mem_firstInvariantDomain ε)
  have hadj_tail := (firstBackwardAdjoint_props ht₁ hadm h_end₁ h_end₂).2.2.2.2.2
  have h_ae_prop_after : ∀ᵐ s ∂volume.restrict (Ioc t₀ t₁),
      ∃ c : ℝ, 0 ≤ c ∧ u s = c • firstNormalVec ε (q s).1 (q s).2.1 := by
    have h_on_Ioo : ∀ a ∈ Ioo t₀ t₁, ∀ᵐ s ∂volume.restrict (Ioc a t₁),
        ∃ c : ℝ, 0 ≤ c ∧ u s = c • firstNormalVec ε (q s).1 (q s).2.1 := by
      intro a ha
      have haT : a ∈ Icc 0 t₁ := ⟨ht₀_mem.1.trans ha.1.le, ha.2.le⟩
      have hid := hadm.profile_sub_z_identity hε ha.2.le haT ⟨hadm.nonneg_time, le_rfl⟩
        (fun t ht ↦ hstrict_after t ⟨ha.1.trans_le ht.1, ht.2⟩)
      have hΔa_nonneg : 0 ≤ firstBoundaryProfile ε (q a).1 (q a).2.1 - (q a).2.2 := by
        linarith [(abs_le.mp (mem_firstInvariantDomain_iff.mp (hinv a haT)).2).2]
      have hae_U : ∀ᵐ s ∂volume.restrict (Ioc a t₁), u s ∈ firstControlSet :=
        ae_mono (Measure.restrict_mono (Ioc_subset_Ioc haT.1 le_rfl) le_rfl) hadm.ae_mem_U
      have hae_mem : ∀ᵐ s ∂volume.restrict (Ioc a t₁), s ∈ Ioc a t₁ :=
        ae_restrict_mem measurableSet_Ioc
      have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioc a t₁ ∪ Ioc t₁ a)]
          fun s ↦ (1 / 2 : ℝ) * ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2) := by
        rw [Ioc_eq_empty_of_le ha.2.le, union_empty]
        filter_upwards [hae_U, hae_mem] with s hsU hsIoc
        exact mul_nonneg (by positivity)
          (firstNormalVec_dot_nonneg hε (hstrict_after s ⟨ha.1.trans hsIoc.1, hsIoc.2⟩) hsU)
      have hint_le : ∫ s in a..t₁, ((1 / 2 : ℝ) *
          ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) ≤ 0 := by linarith
      have hint_ge : 0 ≤ ∫ s in a..t₁, ((1 / 2 : ℝ) *
          ((firstNormalVec ε (q s).1 (q s).2.1).1 * (u s).1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.1 * (u s).2.1 -
            (firstNormalVec ε (q s).1 (q s).2.1).2.2 * (u s).2.2)) := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict ha.2.le ?_
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [hae_U, hae_mem] with s hsU hsIoc
        exact mul_nonneg (by positivity)
          (firstNormalVec_dot_nonneg hε (hstrict_after s ⟨ha.1.trans hsIoc.1, hsIoc.2⟩) hsU)
      have hae0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnonneg_ae
        (hadm.intervalIntegrable_normal_dot hε ha.2.le haT ⟨hadm.nonneg_time, le_rfl⟩
          (fun t ht ↦ hstrict_after t ⟨ha.1.trans_le ht.1, ht.2⟩))).mp (le_antisymm hint_le hint_ge)
      rw [Ioc_eq_empty_of_le ha.2.le, union_empty] at hae0
      filter_upwards [hae0, hae_U, hae_mem] with s hs0 hsU hsIoc
      simp only [Pi.zero_apply, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
        false_or] at hs0
      exact firstNormalVec_dot_eq_zero_implies_proportional hε
        (hstrict_after s ⟨ha.1.trans hsIoc.1, hsIoc.2⟩) hsU hs0
    let a_seq : ℕ → ℝ := fun n ↦ t₀ + (t₁ - t₀) / ((n : ℝ) + 2)
    have ha_seq_mem : ∀ n : ℕ, a_seq n ∈ Ioo t₀ t₁ := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : (t₁ - t₀) / ((n : ℝ) + 2) < t₁ - t₀ := by
        rw [div_lt_iff₀ hn]; nlinarith [sub_pos.mpr ht₀_lt]
      exact ⟨by dsimp [a_seq]; linarith [div_pos (sub_pos.mpr ht₀_lt) hn],
        by dsimp [a_seq]; linarith⟩
    have h_union : Ioc t₀ t₁ ⊆ ⋃ n : ℕ, Ioc (a_seq n) t₁ := fun s hs ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt ((t₁ - t₀) / (s - t₀))
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : (t₁ - t₀) < (n : ℝ) * (s - t₀) := (div_lt_iff₀ (sub_pos.mpr hs.1)).mp hn
      have h2 : (t₁ - t₀) / ((n : ℝ) + 2) < s - t₀ := by rw [div_lt_iff₀ hn2]; nlinarith
      exact mem_iUnion.mpr ⟨n, ⟨by dsimp [a_seq]; linarith, hs.2⟩⟩
    have h_all_n : ∀ᵐ s ∂volume, ∀ n : ℕ, s ∈ Ioc (a_seq n) t₁ →
        ∃ c : ℝ, 0 ≤ c ∧ u s = c • firstNormalVec ε (q s).1 (q s).2.1 :=
      ae_all_iff.mpr fun n ↦
        (ae_restrict_iff' measurableSet_Ioc).mp (h_on_Ioo (a_seq n) (ha_seq_mem n))
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h_all_n] with s hs hsIoc
    obtain ⟨n, hn⟩ := mem_iUnion.mp (h_union hsIoc)
    exact hs n hn
  have h_covector_after : ∀ a ∈ Ioc t₀ t₁,
      (h a).1 = -(firstNormalVec ε (q a).1 (q a).2.1).1 / 2 ∧
      (h a).2.1 = (firstNormalVec ε (q a).1 (q a).2.1).2.1 / 2 := by
    intro a ha
    have haT : a ∈ Icc 0 t₁ := ⟨ht₀_mem.1.trans ha.1.le, ha.2⟩
    have ha' : a ∈ uIcc 0 t₁ := (uIcc_of_le ht₁.le).symm ▸ haT
    have hvx_int := hadm.integrable_u1.mono_set (uIcc_subset_uIcc_right ha')
    have hvy_int := hadm.integrable_u2.mono_set (uIcc_subset_uIcc_right ha')
    let H₁ : ℝ × ℝ → ℝ := fun p ↦ -(firstBoundarySlope ε p.1 p.2 * p.1 + p.2) / 2
    let H₂ : ℝ × ℝ → ℝ := fun p ↦ (firstBoundarySlope ε p.1 p.2 * p.2 + p.1) / 2
    let H₁x : ℝ × ℝ → ℝ := fun p ↦
      -(firstBoundarySlope ε p.1 p.2 -
        firstBoundarySlope ε p.1 p.2 /
          Real.sinh (Real.arcosh ((p.1 ^ 2 - p.2 ^ 2) / (2 * ε ^ 2) + 1)) ^ 2 *
            (p.1 ^ 2 / ε ^ 2)) / 2
    let H₁y : ℝ × ℝ → ℝ := fun p ↦
      -(1 + firstBoundarySlope ε p.1 p.2 /
        Real.sinh (Real.arcosh ((p.1 ^ 2 - p.2 ^ 2) / (2 * ε ^ 2) + 1)) ^ 2 *
          (p.1 * p.2 / ε ^ 2)) / 2
    let H₂x : ℝ × ℝ → ℝ := fun p ↦
      (1 - firstBoundarySlope ε p.1 p.2 /
        Real.sinh (Real.arcosh ((p.1 ^ 2 - p.2 ^ 2) / (2 * ε ^ 2) + 1)) ^ 2 *
          (p.1 * p.2 / ε ^ 2)) / 2
    let H₂y : ℝ × ℝ → ℝ := fun p ↦
      (firstBoundarySlope ε p.1 p.2 +
        firstBoundarySlope ε p.1 p.2 /
          Real.sinh (Real.arcosh ((p.1 ^ 2 - p.2 ^ 2) / (2 * ε ^ 2) + 1)) ^ 2 *
            (p.2 ^ 2 / ε ^ 2)) / 2
    have hsl_cont : ContinuousOn (fun p : ℝ × ℝ ↦ firstBoundarySlope ε p.1 p.2)
        {p : ℝ × ℝ | |p.2| < p.1} :=
      fun p hp ↦ (hasFDerivAt_firstBoundarySlope hε hp).continuousAt.continuousWithinAt
    have hsinh_sq_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ Real.sinh (Real.arcosh ((p.1 ^ 2 - p.2 ^ 2) / (2 * ε ^ 2) + 1)) ^ 2)
        {p : ℝ × ℝ | |p.2| < p.1} :=
      (Real.continuous_sinh.comp_continuousOn
        (Real.continuousOn_arcosh.comp (by fun_prop) fun _ hp ↦
          one_le_radialArg (Set.mem_ofPred_eq.mp hp).le)).pow 2
    have hsinh_sq_ne : ∀ p ∈ {p : ℝ × ℝ | |p.2| < p.1},
        Real.sinh (Real.arcosh ((p.1 ^ 2 - p.2 ^ 2) / (2 * ε ^ 2) + 1)) ^ 2 ≠ 0 :=
      fun _ hp ↦ pow_ne_zero 2 (sinh_arcosh_radialArg_pos hε hp).ne'
    have hx_sub : ∀ t ∈ Icc a t₁, (q t).1 = (q a).1 + ∫ s in a..t, (u s).1 := fun t ht ↦ by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hadm.integrable_u1.mono_set (uIcc_subset_uIcc_left ha'))
        (hvx_int.mono_set (uIcc_subset_uIcc_left ((uIcc_of_le ha.2).symm ▸ ht)))
      linarith [hadm.integral_x t ⟨haT.1.trans ht.1, ht.2⟩, hadm.integral_x a haT]
    have hy_sub : ∀ t ∈ Icc a t₁, (q t).2.1 = (q a).2.1 + ∫ s in a..t, (u s).2.1 := fun t ht ↦ by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hadm.integrable_u2.mono_set (uIcc_subset_uIcc_left ha'))
        (hvy_int.mono_set (uIcc_subset_uIcc_left ((uIcc_of_le ha.2).symm ▸ ht)))
      linarith [hadm.integral_y t ⟨haT.1.trans ht.1, ht.2⟩, hadm.integral_y a haT]
    have hH₁_deriv : ∀ p ∈ {p : ℝ × ℝ | |p.2| < p.1},
        HasFDerivAt H₁ (H₁x p • ContinuousLinearMap.fst ℝ ℝ ℝ +
          H₁y p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      intro p hp
      have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hasFDerivAt_fst
      have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        hasFDerivAt_snd
      refine ((((hasFDerivAt_firstBoundarySlope hε hp).mul hfst).add hsnd).neg.const_mul
        (1 / 2 : ℝ) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by
          simp only [H₁, Pi.neg_apply, Pi.add_apply, Pi.mul_apply]; ring)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, H₁x, H₁y]
      ring
    have hH₂_deriv : ∀ p ∈ {p : ℝ × ℝ | |p.2| < p.1},
        HasFDerivAt H₂ (H₂x p • ContinuousLinearMap.fst ℝ ℝ ℝ +
          H₂y p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      intro p hp
      have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hasFDerivAt_fst
      have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        hasFDerivAt_snd
      refine ((((hasFDerivAt_firstBoundarySlope hε hp).mul hsnd).add hfst).const_mul
        (1 / 2 : ℝ) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by
          simp only [H₂, Pi.add_apply, Pi.mul_apply]; ring)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, H₂x, H₂y]
      ring
    have hH₁_sub := integral_comp_c1_cone_eq_sub ha.2 hx_sub hy_sub hvx_int hvy_int
      hH₁_deriv
      ((hsl_cont.sub ((hsl_cont.div hsinh_sq_cont hsinh_sq_ne).mul
        ((continuousOn_fst.pow 2).div_const _))).neg.div_const 2)
      ((continuousOn_const.add ((hsl_cont.div hsinh_sq_cont hsinh_sq_ne).mul
        ((continuousOn_fst.mul continuousOn_snd).div_const _))).neg.div_const 2)
      (fun t ht ↦ hstrict_after t ⟨ha.1.trans_le ht.1, ht.2⟩)
    have hH₂_sub := integral_comp_c1_cone_eq_sub ha.2 hx_sub hy_sub hvx_int hvy_int
      hH₂_deriv
      ((continuousOn_const.sub ((hsl_cont.div hsinh_sq_cont hsinh_sq_ne).mul
        ((continuousOn_fst.mul continuousOn_snd).div_const _))).div_const 2)
      ((hsl_cont.add ((hsl_cont.div hsinh_sq_cont hsinh_sq_ne).mul
        ((continuousOn_snd.pow 2).div_const _))).div_const 2)
      (fun t ht ↦ hstrict_after t ⟨ha.1.trans_le ht.1, ht.2⟩)
    have h_alg_id : ∀ {x y : ℝ}, |y| < x → ∀ c : ℝ,
        H₁x (x, y) * (c * (firstNormalVec ε x y).1) +
          H₁y (x, y) * (c * (firstNormalVec ε x y).2.1) = -(c * (firstNormalVec ε x y).2.1) ∧
        H₂x (x, y) * (c * (firstNormalVec ε x y).1) +
          H₂y (x, y) * (c * (firstNormalVec ε x y).2.1) = c * (firstNormalVec ε x y).1 := by
      intro x y hxy c
      set α := firstBoundarySlope ε x y
      set sh := Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1))
      have hsh_pos : 0 < sh := sinh_arcosh_radialArg_pos hε hxy
      have hα_sq := firstBoundarySlope_sq_sub_one hε hxy
      have hα_sh : α * sh = Real.cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) + 1 := by
        dsimp only [α, sh]; rw [firstBoundarySlope_def]; exact div_mul_cancel₀ _ hsh_pos.ne'
      have h_sh_id : (x ^ 2 - y ^ 2) * α = 2 * ε ^ 2 * sh := by
        have hch := Real.cosh_arcosh (one_le_radialArg (ε := ε) hxy.le)
        have hcs := Real.cosh_sq_sub_sinh_sq (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1))
        have hsh_sq : sh ^ 2 = ((x ^ 2 - y ^ 2) / (2 * ε ^ 2)) *
            ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 2) := by
          dsimp [sh]; rw [hch] at hcs; linear_combination -hcs
        have h2 : (α * sh) * ((x ^ 2 - y ^ 2) * α) = (α * sh) * (2 * ε ^ 2 * sh) := by
          rw [hα_sh]
          calc ((Real.cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) + 1) *
                ((x ^ 2 - y ^ 2) * α))
              = ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 2) * (x ^ 2 - y ^ 2) * α := by rw [hch]; ring
            _ = 2 * ε ^ 2 * sh ^ 2 * α := by rw [hsh_sq]; field_simp [hε.ne']
            _ = (Real.cosh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) + 1) *
                (2 * ε ^ 2 * sh) := by rw [← hα_sh]; ring
        have hpos_lhs : 0 < α * sh :=
          mul_pos (zero_lt_one.trans (one_lt_firstBoundarySlope hε hxy)) hsh_pos
        exact mul_left_cancel₀ hpos_lhs.ne' h2
      have hα_rel : α ^ 2 + 1 - 2 * α / sh = 2 := by
        have h1 : (α ^ 2 - 1) * sh = 2 * α := by
          have hxy_ne : x ^ 2 - y ^ 2 ≠ 0 := by
            rw [← sq_abs y]; have := (abs_nonneg y).trans_lt hxy; nlinarith [abs_nonneg y]
          have h3 : (x ^ 2 - y ^ 2) * ((α ^ 2 - 1) * sh) = (x ^ 2 - y ^ 2) * (2 * α) := by
            calc (x ^ 2 - y ^ 2) * ((α ^ 2 - 1) * sh)
                = ((α ^ 2 - 1) * (x ^ 2 - y ^ 2)) * sh := by ring
              _ = (4 * ε ^ 2) * sh := by rw [hα_sq]
              _ = 2 * (2 * ε ^ 2 * sh) := by ring
              _ = 2 * ((x ^ 2 - y ^ 2) * α) := by rw [← h_sh_id]
              _ = (x ^ 2 - y ^ 2) * (2 * α) := by ring
          exact mul_left_cancel₀ hxy_ne h3
        field_simp [hsh_pos.ne']; linarith
      refine ⟨?_, ?_⟩
      · simp only [H₁x, H₁y, firstNormalVec_fst, firstNormalVec_snd_fst]
        change (-(α - α / sh ^ 2 * (x ^ 2 / ε ^ 2)) / 2) * (c * (α * x + y)) +
          (-(1 + α / sh ^ 2 * (x * y / ε ^ 2)) / 2) * (c * (α * y + x)) = -(c * (α * y + x))
        have hsimp : (-(α - α / sh ^ 2 * (x ^ 2 / ε ^ 2)) / 2) * (c * (α * x + y)) +
            (-(1 + α / sh ^ 2 * (x * y / ε ^ 2)) / 2) * (c * (α * y + x)) =
            -(c / 2) * ((α ^ 2 + 1) * x + 2 * α * y -
              (α / (sh ^ 2 * ε ^ 2)) * x * ((x ^ 2 - y ^ 2) * α)) := by
          field_simp [hsh_pos.ne', hε.ne']; ring
        rw [hsimp, h_sh_id]
        have hsimp2 : -(c / 2) * ((α ^ 2 + 1) * x + 2 * α * y -
            (α / (sh ^ 2 * ε ^ 2)) * x * (2 * ε ^ 2 * sh)) =
            -(c / 2) * ((α ^ 2 + 1 - 2 * α / sh) * x + 2 * α * y) := by
          field_simp [hsh_pos.ne', hε.ne']; ring
        rw [hsimp2, hα_rel]; ring
      · simp only [H₂x, H₂y, firstNormalVec_fst, firstNormalVec_snd_fst]
        change ((1 - α / sh ^ 2 * (x * y / ε ^ 2)) / 2) * (c * (α * x + y)) +
          ((α + α / sh ^ 2 * (y ^ 2 / ε ^ 2)) / 2) * (c * (α * y + x)) = c * (α * x + y)
        have hsimp : ((1 - α / sh ^ 2 * (x * y / ε ^ 2)) / 2) * (c * (α * x + y)) +
            ((α + α / sh ^ 2 * (y ^ 2 / ε ^ 2)) / 2) * (c * (α * y + x)) =
            (c / 2) * ((α ^ 2 + 1) * y + 2 * α * x -
              (α / (sh ^ 2 * ε ^ 2)) * y * ((x ^ 2 - y ^ 2) * α)) := by
          field_simp [hsh_pos.ne', hε.ne']; ring
        rw [hsimp, h_sh_id]
        have hsimp2 : (c / 2) * ((α ^ 2 + 1) * y + 2 * α * x -
            (α / (sh ^ 2 * ε ^ 2)) * y * (2 * ε ^ 2 * sh)) =
            (c / 2) * ((α ^ 2 + 1 - 2 * α / sh) * y + 2 * α * x) := by
          field_simp [hsh_pos.ne', hε.ne']; ring
        rw [hsimp2, hα_rel]; ring
    have hae_prop_a := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha.1.le le_rfl) le_rfl)
      h_ae_prop_after
    have hae_mem : ∀ᵐ s ∂volume.restrict (Ioc a t₁), s ∈ Ioc a t₁ :=
      ae_restrict_mem measurableSet_Ioc
    have h_int_H₁ : ∫ s in a..t₁, (H₁x ((q s).1, (q s).2.1) * (u s).1 +
        H₁y ((q s).1, (q s).2.1) * (u s).2.1) = -∫ s in a..t₁, (u s).2.1 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le ha.2]
      filter_upwards [hae_prop_a, hae_mem] with s ⟨c, _, huc⟩ hsIoc
      have hu1 : (u s).1 = c * (firstNormalVec ε (q s).1 (q s).2.1).1 := by simp [huc]
      have hu2 : (u s).2.1 = c * (firstNormalVec ε (q s).1 (q s).2.1).2.1 := by simp [huc]
      rw [hu1, hu2]; exact (h_alg_id (hstrict_after s ⟨ha.1.trans hsIoc.1, hsIoc.2⟩) c).1
    have h_int_H₂ : ∫ s in a..t₁, (H₂x ((q s).1, (q s).2.1) * (u s).1 +
        H₂y ((q s).1, (q s).2.1) * (u s).2.1) = ∫ s in a..t₁, (u s).1 := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le ha.2]
      filter_upwards [hae_prop_a, hae_mem] with s ⟨c, _, huc⟩ hsIoc
      have hu1 : (u s).1 = c * (firstNormalVec ε (q s).1 (q s).2.1).1 := by simp [huc]
      have hu2 : (u s).2.1 = c * (firstNormalVec ε (q s).1 (q s).2.1).2.1 := by simp [huc]
      rw [hu1, hu2]; exact (h_alg_id (hstrict_after s ⟨ha.1.trans hsIoc.1, hsIoc.2⟩) c).2
    obtain ⟨ha1, ha2⟩ := hadj_tail a haT
    dsimp [H₁, H₂, h_end₁, h_end₂, h] at hH₁_sub hH₂_sub ha1 ha2 ⊢
    simp only [firstNormalVec_fst, firstNormalVec_snd_fst] at ha1 ha2 ⊢
    exact ⟨by linarith, by linarith⟩
  refine ⟨h_covector_after, ?_⟩
  filter_upwards [h_ae_prop_after, ae_restrict_mem measurableSet_Ioc] with s ⟨c, _, huc⟩ hsIoc v hv
  obtain ⟨hh1, hh2⟩ := h_covector_after s hsIoc
  have hh3 : (h s).2.2 = 1 := rfl
  have hdot_v : v.1 * (h s).1 + v.2.1 * (h s).2.1 + ε * v.2.2 * (h s).2.2 =
      -(1 / 2 : ℝ) * ((firstNormalVec ε (q s).1 (q s).2.1).1 * v.1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.1 * v.2.1 -
        (firstNormalVec ε (q s).1 (q s).2.1).2.2 * v.2.2) := by
    rw [hh1, hh2, hh3]; simp only [firstNormalVec_snd_snd]; ring
  have hdot_u : (u s).1 * (h s).1 + (u s).2.1 * (h s).2.1 + ε * (u s).2.2 * (h s).2.2 = 0 := by
    rw [hh1, hh2, hh3, huc]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, firstNormalVec_snd_snd]
    have hsq := firstNormalVec_sq_identity hε (hstrict_after s hsIoc)
    simp only [firstNormalVec_snd_snd] at hsq
    linear_combination -(c / 2) * hsq
  rw [hdot_v, hdot_u]
  linarith [firstNormalVec_dot_nonneg hε (hstrict_after s hsIoc) hv]

private lemma first_pontryagin_no_positive_edge_exit {ε t₁ t₀ : ℝ} (hε : 0 < ε) (_ht₁ : 0 < t₁)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet t₁ q u)
    {h : ℝ → HeisVec} (h_cont_h : Continuous h)
    (ht₀_mem : t₀ ∈ Icc 0 t₁) (ht₀_lt : t₀ < t₁)
    (ht₀_edge : (q t₀).1 = |(q t₀).2.1|) (hx0_pos : 0 < (q t₀).1)
    (h_h_null : (h t₀).1 ^ 2 - (h t₀).2.1 ^ 2 = ε ^ 2)
    (hstrict_after : ∀ t ∈ Ioc t₀ t₁, |(q t).2.1| < (q t).1)
    (h_covector_after : ∀ a ∈ Ioc t₀ t₁,
      (h a).1 = -(firstNormalVec ε (q a).1 (q a).2.1).1 / 2 ∧
      (h a).2.1 = (firstNormalVec ε (q a).1 (q a).2.1).2.1 / 2) : False := by
  have hq_cont : ContinuousOn q (Icc 0 t₁) := hadm.continuousOn_q
  set σ : ℝ := if 0 ≤ (q t₀).2.1 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hxy_t₀ : (q t₀).1 = σ * (q t₀).2.1 := by
    dsimp [σ]; split_ifs with hy
    · simpa [abs_of_nonneg hy] using ht₀_edge
    · push Not at hy; simpa [abs_of_neg hy] using ht₀_edge
  have hsum_t₀ : (q t₀).1 + σ * (q t₀).2.1 = 2 * (q t₀).1 := by linarith [hxy_t₀.symm]
  have hnhds_le : 𝓝[>] t₀ ≤ 𝓝[Icc 0 t₁] t₀ := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with r hr
    exact ⟨ht₀_mem.1.trans hr.1.le, hr.2.le⟩
  have hxy_add_ge : ∀ᶠ a in 𝓝[>] t₀, (q t₀).1 ≤ (q a).1 + σ * (q a).2.1 := by
    have hcont_add : ContinuousWithinAt (fun t ↦ (q t).1 + σ * (q t).2.1) (Icc 0 t₁) t₀ :=
      (hq_cont.fst.add (continuousOn_const.mul hq_cont.snd.fst)) t₀ ht₀_mem
    have hev : ∀ᶠ a in 𝓝[Icc 0 t₁] t₀, (q t₀).1 < (q a).1 + σ * (q a).2.1 :=
      hcont_add.eventually (Ioi_mem_nhds (by linarith))
    exact (Filter.Eventually.filter_mono hnhds_le hev).mono fun _ h ↦ h.le
  have h_bound : ∀ᶠ a in 𝓝[>] t₀,
      |(h a).1 + σ * (h a).2.1| ≤
        (q t₀).1⁻¹ *
          (((q a).1 ^ 2 - (q a).2.1 ^ 2) + ε * √((q a).1 ^ 2 - (q a).2.1 ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt, hxy_add_ge] with a ha hadd_a
    have haIoc : a ∈ Ioc t₀ t₁ := Ioo_subset_Ioc_self ha
    have hstrict_a := hstrict_after a haIoc
    obtain ⟨hh1, hh2⟩ := h_covector_after a haIoc
    have hsl_gt := one_lt_firstBoundarySlope hε hstrict_a
    have hsl_sq := firstBoundarySlope_sq_sub_one hε hstrict_a
    have hrad_a_pos : 0 < (q a).1 ^ 2 - (q a).2.1 ^ 2 := by
      rw [← sq_abs (q a).2.1]; have := (abs_nonneg _).trans_lt hstrict_a
      nlinarith [abs_nonneg (q a).2.1]
    have hsqrt_pos : 0 < √((q a).1 ^ 2 - (q a).2.1 ^ 2) := Real.sqrt_pos.mpr hrad_a_pos
    have hsl_le : firstBoundarySlope ε (q a).1 (q a).2.1 - 1 ≤
        2 * ε / √((q a).1 ^ 2 - (q a).2.1 ^ 2) := by
      have h1 : (firstBoundarySlope ε (q a).1 (q a).2.1 - 1) ^ 2 ≤
          firstBoundarySlope ε (q a).1 (q a).2.1 ^ 2 - 1 := by nlinarith
      have h2 : ((firstBoundarySlope ε (q a).1 (q a).2.1 - 1) *
          √((q a).1 ^ 2 - (q a).2.1 ^ 2)) ^ 2 ≤ (2 * ε) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad_a_pos.le]; nlinarith
      rw [le_div_iff₀ hsqrt_pos]; nlinarith
    have h_id_h : (h a).1 + σ * (h a).2.1 =
        -(firstBoundarySlope ε (q a).1 (q a).2.1 - σ) * ((q a).1 - σ * (q a).2.1) / 2 := by
      rw [hh1, hh2]; simp only [firstNormalVec_fst, firstNormalVec_snd_fst]
      calc -(firstBoundarySlope ε (q a).1 (q a).2.1 * (q a).1 + (q a).2.1) / 2 +
            σ * ((firstBoundarySlope ε (q a).1 (q a).2.1 * (q a).2.1 + (q a).1) / 2)
          = -(firstBoundarySlope ε (q a).1 (q a).2.1 - σ) * ((q a).1 - σ * (q a).2.1) / 2 +
            (σ ^ 2 - 1) * (q a).2.1 / 2 := by ring
        _ = -(firstBoundarySlope ε (q a).1 (q a).2.1 - σ) * ((q a).1 - σ * (q a).2.1) / 2 := by
            rw [hσ_sq]; ring
    have h_sub_id : ((q a).1 - σ * (q a).2.1) * ((q a).1 + σ * (q a).2.1) =
        (q a).1 ^ 2 - (q a).2.1 ^ 2 := by
      calc ((q a).1 - σ * (q a).2.1) * ((q a).1 + σ * (q a).2.1)
          = (q a).1 ^ 2 - σ ^ 2 * (q a).2.1 ^ 2 := by ring
        _ = (q a).1 ^ 2 - (q a).2.1 ^ 2 := by rw [hσ_sq, one_mul]
    have h_sub_nonneg : 0 ≤ (q a).1 - σ * (q a).2.1 :=
      nonneg_of_mul_nonneg_left (h_sub_id.symm ▸ hrad_a_pos.le) (hx0_pos.trans_le hadd_a)
    have h_sub_le : (q a).1 - σ * (q a).2.1 ≤ ((q a).1 ^ 2 - (q a).2.1 ^ 2) / (q t₀).1 := by
      rw [le_div_iff₀ hx0_pos, ← h_sub_id]
      exact mul_le_mul_of_nonneg_left hadd_a h_sub_nonneg
    have h_sl_abs : |firstBoundarySlope ε (q a).1 (q a).2.1 - σ| ≤
        2 + 2 * ε / √((q a).1 ^ 2 - (q a).2.1 ^ 2) := by
      have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
      calc |firstBoundarySlope ε (q a).1 (q a).2.1 - σ|
          ≤ |firstBoundarySlope ε (q a).1 (q a).2.1| + |σ| := abs_sub _ _
        _ = (firstBoundarySlope ε (q a).1 (q a).2.1 - 1) + 2 := by
            rw [abs_of_pos (zero_lt_one.trans hsl_gt), hσ_abs]; ring
        _ ≤ 2 + 2 * ε / √((q a).1 ^ 2 - (q a).2.1 ^ 2) := by linarith
    rw [h_id_h, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_neg,
      abs_of_nonneg h_sub_nonneg]
    calc |firstBoundarySlope ε (q a).1 (q a).2.1 - σ| * ((q a).1 - σ * (q a).2.1) / 2
        ≤ (2 + 2 * ε / √((q a).1 ^ 2 - (q a).2.1 ^ 2)) *
            (((q a).1 ^ 2 - (q a).2.1 ^ 2) / (q t₀).1) / 2 := by gcongr
      _ = (q t₀).1⁻¹ *
            (((q a).1 ^ 2 - (q a).2.1 ^ 2) + ε * √((q a).1 ^ 2 - (q a).2.1 ^ 2)) := by
          set R_a := √((q a).1 ^ 2 - (q a).2.1 ^ 2)
          have hrad_eq : (q a).1 ^ 2 - (q a).2.1 ^ 2 = R_a ^ 2 :=
            (Real.sq_sqrt hrad_a_pos.le).symm
          rw [hrad_eq]; field_simp [hx0_pos.ne', hsqrt_pos.ne']
  have hrad_tendsto : Tendsto (fun a ↦ (q a).1 ^ 2 - (q a).2.1 ^ 2) (𝓝[>] t₀) (𝓝 0) := by
    have hcont_rad : ContinuousWithinAt (fun t ↦ (q t).1 ^ 2 - (q t).2.1 ^ 2) (Icc 0 t₁) t₀ :=
      ((hq_cont.fst.pow 2).sub (hq_cont.snd.fst.pow 2)) t₀ ht₀_mem
    have hrad0 : (q t₀).1 ^ 2 - (q t₀).2.1 ^ 2 = 0 := by rw [ht₀_edge, sq_abs, sub_self]
    dsimp only [ContinuousWithinAt] at hcont_rad; rw [hrad0] at hcont_rad
    exact hcont_rad.mono_left hnhds_le
  have hrhs_tendsto : Tendsto (fun a ↦ (q t₀).1⁻¹ *
      (((q a).1 ^ 2 - (q a).2.1 ^ 2) + ε * √((q a).1 ^ 2 - (q a).2.1 ^ 2)))
      (𝓝[>] t₀) (𝓝 0) := by
    simpa using ((hrad_tendsto.add
      ((Real.continuous_sqrt.continuousAt.tendsto.comp hrad_tendsto).const_mul ε)).const_mul
      (q t₀).1⁻¹)
  have hsum_tendsto : Tendsto (fun a ↦ (h a).1 + σ * (h a).2.1) (𝓝[>] t₀) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (by simpa [Real.norm_eq_abs] using h_bound) hrhs_tendsto)
  have hsum_lim : Tendsto (fun a ↦ (h a).1 + σ * (h a).2.1)
      (𝓝[>] t₀) (𝓝 ((h t₀).1 + σ * (h t₀).2.1)) :=
    ((h_cont_h.fst.add (continuous_const.mul h_cont_h.snd.fst)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hsum_zero : (h t₀).1 + σ * (h t₀).2.1 = 0 := tendsto_nhds_unique hsum_lim hsum_tendsto
  have h_diff_zero : (h t₀).1 ^ 2 - (h t₀).2.1 ^ 2 = 0 := by
    have hh1_eq : (h t₀).1 = -σ * (h t₀).2.1 := by linarith
    rw [hh1_eq]; linear_combination (h t₀).2.1 ^ 2 * hσ_sq
  linarith [h_h_null, sq_pos_of_pos hε]

private lemma first_pontryagin_pos_boundary {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : 0 < t₁)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet t₁ q u)
    (hq0 : q 0 = heisOne) (hstrict : |(q t₁).2.1| < (q t₁).1)
    (hz_eq : (q t₁).2.2 = firstBoundaryProfile ε (q t₁).1 (q t₁).2.1) :
    ∃ h : ℝ → HeisVec,
      (∃ K : ℝ≥0, LipschitzWith K h) ∧
      (∀ t : ℝ, h t ≠ 0) ∧
      (∀ t ∈ Icc 0 t₁, (h t).1 = (h 0).1 - ∫ s in (0 : ℝ)..t, (u s).2.1 * (h s).2.2) ∧
      (∀ t ∈ Icc 0 t₁, (h t).2.1 = (h 0).2.1 + ∫ s in (0 : ℝ)..t, (u s).1 * (h s).2.2) ∧
      (∀ t ∈ Icc 0 t₁, (h t).2.2 = (h 0).2.2) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 t₁), ∀ v ∈ firstControlSet,
        v.1 * (h t).1 + v.2.1 * (h t).2.1 + ε * v.2.2 * (h t).2.2 ≤
          (u t).1 * (h t).1 + (u t).2.1 * (h t).2.1 + ε * (u t).2.2 * (h t).2.2) := by
  have hq0_dom : q 0 ∈ firstInvariantDomain ε := by
    rw [hq0]; exact heisOne_mem_firstInvariantDomain ε
  have hcone := hadm.cone_invariant (mem_firstInvariantDomain_iff.mp hq0_dom).1
  set h_end₁ := -(firstNormalVec ε (q t₁).1 (q t₁).2.1).1 / 2
  set h_end₂ := (firstNormalVec ε (q t₁).1 (q t₁).2.1).2.1 / 2
  set h := firstBackwardAdjoint u t₁ h_end₁ h_end₂
  obtain ⟨h_lip, h_ne, h_adj1, h_adj2, h_adj3, _⟩ :=
    firstBackwardAdjoint_props ht₁ hadm h_end₁ h_end₂
  set Z₀ : Set ℝ := {t ∈ Icc 0 t₁ | (q t).1 ^ 2 - (q t).2.1 ^ 2 = 0}
  have hZ₀_ne : Z₀.Nonempty := ⟨0, ⟨le_rfl, ht₁.le⟩, by simp [hq0]⟩
  have hZ₀_closed : IsClosed Z₀ :=
    hadm.continuousOn_q.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_eq ((continuous_fst.pow 2).sub ((continuous_fst.comp continuous_snd).pow 2))
        continuous_const)
  have hZ₀_bdd : BddAbove Z₀ := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  set t₀ := sSup Z₀
  have ht₀_mem : t₀ ∈ Z₀ := hZ₀_closed.csSup_mem hZ₀_ne hZ₀_bdd
  have ht₀_lt : t₀ < t₁ := by
    refine lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ ?_
    have h0 : (q t₁).1 ^ 2 - (q t₁).2.1 ^ 2 = 0 := heq ▸ ht₀_mem.2
    rw [← sq_abs (q t₁).2.1] at h0
    have hx0 : 0 ≤ (q t₁).1 := (abs_nonneg _).trans hstrict.le
    nlinarith [abs_nonneg (q t₁).2.1]
  have hstrict_after : ∀ t ∈ Ioc t₀ t₁, |(q t).2.1| < (q t).1 := fun t ht ↦ by
    have htT : t ∈ Icc 0 t₁ := ⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩
    have hne0 : (q t).1 ^ 2 - (q t).2.1 ^ 2 ≠ 0 := fun heq0 ↦
      not_lt_of_ge (le_csSup hZ₀_bdd ⟨htT, heq0⟩) ht.1
    have h1 := hcone t htT
    rw [← sq_abs (q t).2.1] at hne0
    have hx0 : 0 ≤ (q t).1 := (abs_nonneg _).trans h1
    have hpos := lt_of_le_of_ne (by nlinarith [abs_nonneg (q t).2.1] :
      0 ≤ (q t).1 ^ 2 - |(q t).2.1| ^ 2) (Ne.symm hne0)
    nlinarith [abs_nonneg (q t).2.1]
  obtain ⟨h_covector_after, hmax_after⟩ :=
    first_pontryagin_covector_after_exit hε ht₁ hadm hq0 hz_eq ht₀_mem.1 ht₀_lt hstrict_after
  refine ⟨h, h_lip, h_ne, h_adj1, h_adj2, h_adj3, ?_⟩
  rcases ht₀_mem.1.1.eq_or_lt with ht₀_zero | ht₀_pos
  · rwa [← ht₀_zero] at hmax_after
  · have ht₀_edge : (q t₀).1 = |(q t₀).2.1| := by
      have hsq : (q t₀).1 ^ 2 = |(q t₀).2.1| ^ 2 := by rw [sq_abs]; linarith [ht₀_mem.2]
      have hx0 : 0 ≤ (q t₀).1 := (abs_nonneg _).trans (hcone t₀ ht₀_mem.1)
      nlinarith [abs_nonneg (q t₀).2.1]
    have h_h_null : (h t₀).1 ^ 2 - (h t₀).2.1 ^ 2 = ε ^ 2 ∧ (h t₀).1 ≤ 0 := by
      have h_cont_h : Continuous h := h_lip.choose_spec.continuous
      have h_eq_after : EqOn (fun t ↦ (h t).1 ^ 2 - (h t).2.1 ^ 2) (fun _ ↦ ε ^ 2) (Ioo t₀ t₁) := by
        intro a ha
        obtain ⟨hh1, hh2⟩ := h_covector_after a (Ioo_subset_Ioc_self ha)
        have hsq := firstNormalVec_sq_identity hε (hstrict_after a (Ioo_subset_Ioc_self ha))
        simp only [firstNormalVec_snd_snd] at hsq
        dsimp only; rw [hh1, hh2]
        linarith [show (-(firstNormalVec ε (q a).1 (q a).2.1).1 / 2) ^ 2 -
            ((firstNormalVec ε (q a).1 (q a).2.1).2.1 / 2) ^ 2 =
            ((firstNormalVec ε (q a).1 (q a).2.1).1 ^ 2 -
              ((firstNormalVec ε (q a).1 (q a).2.1).2.1 ^ 2 + (2 * ε) ^ 2)) / 4 + ε ^ 2 by ring]
      have ht₀_cl : t₀ ∈ closure (Ioo t₀ t₁) := by
        rw [closure_Ioo ht₀_lt.ne]; exact left_mem_Icc.mpr ht₀_lt.le
      refine ⟨(isClosed_eq (by fun_prop) continuous_const).closure_subset_iff.mpr h_eq_after ht₀_cl,
        (isClosed_le (continuous_fst.comp h_cont_h) continuous_const).closure_subset_iff.mpr
          (fun a ha ↦ ?_) ht₀_cl⟩
      change (h a).1 ≤ 0
      rw [(h_covector_after a (Ioo_subset_Ioc_self ha)).1]
      linarith [firstNormalVec_fst_pos hε (hstrict_after a (Ioo_subset_Ioc_self ha))]
    rcases ((abs_nonneg (q t₀).2.1).trans_eq ht₀_edge.symm).eq_or_lt with hx0_zero | hx0_pos
    · have hq_zero_before : ∀ t ∈ Icc 0 t₀, (q t).1 = 0 := fun t ht ↦ by
        have htT : t ∈ Icc 0 t₁ := ⟨ht.1, ht.2.trans ht₀_mem.1.2⟩
        have hge : 0 ≤ (q t).1 := (abs_nonneg _).trans (hcone t htT)
        linarith [hadm.cone_sub_add_mono.1 htT ht₀_mem.1 ht.2,
          hadm.cone_sub_add_mono.2 htT ht₀_mem.1 ht.2]
      have hu_zero_before : ∀ᵐ s ∂volume.restrict (Ioc 0 t₀),
          (u s).1 = 0 ∧ (u s).2.1 = 0 ∧ (u s).2.2 = 0 := by
        have ht₀' : t₀ ∈ uIcc 0 t₁ := (uIcc_of_le ht₁.le).symm ▸ ht₀_mem.1
        have hint0 : ∫ s in (0 : ℝ)..t₀, (u s).1 = 0 := by
          linarith [hadm.integral_x t₀ ht₀_mem.1, hq_zero_before 0 ⟨le_rfl, ht₀_pos.le⟩, hx0_zero]
        have hae_U0 : ∀ᵐ s ∂volume.restrict (Ioc 0 t₀), u s ∈ firstControlSet :=
          ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht₀_mem.1.2) le_rfl) hadm.ae_mem_U
        have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 t₀ ∪ Ioc t₀ 0)] fun s ↦ (u s).1 := by
          rw [Ioc_eq_empty_of_le ht₀_pos.le, union_empty]
          filter_upwards [hae_U0] with s hs; exact (firstControlSet_nonneg_and_abs_le hs).1
        have hae0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnonneg_ae
          (hadm.integrable_u1.mono_set (uIcc_subset_uIcc_left ht₀'))).mp hint0
        rw [Ioc_eq_empty_of_le ht₀_pos.le, union_empty] at hae0
        filter_upwards [hae0, hae_U0] with s hs1 hsU
        simp only [Pi.zero_apply] at hs1
        have habs := (firstControlSet_nonneg_and_abs_le hsU).2; rw [hs1] at habs
        have hy0 : (u s).2.1 = 0 := abs_nonpos_iff.mp habs
        rw [mem_firstControlSet_iff, hs1, hy0] at hsU
        have hsqrt0 : √(0 ^ 2 + (u s).2.2 ^ 2) = 0 := le_antisymm hsU (Real.sqrt_nonneg _)
        have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (0 : ℝ)) (sq_nonneg (u s).2.2))
        rw [hsqrt0] at hsq
        exact ⟨hs1, hy0, by nlinarith [sq_nonneg (u s).2.2]⟩
      have h_const_before : ∀ t ∈ Icc 0 t₀, h t = h t₀ := by
        intro t ht
        have htT : t ∈ Icc 0 t₁ := ⟨ht.1, ht.2.trans ht₀_mem.1.2⟩
        have hu_zero_all := (ae_restrict_iff' measurableSet_Ioc).mp hu_zero_before
        have mk_zero : ∀ {g : ℝ → ℝ} {b : ℝ}, 0 ≤ b → b ≤ t₀ →
            (∀ᵐ s ∂volume, s ∈ Ioc 0 t₀ → g s = 0) → ∫ s in (0 : ℝ)..b, g s = 0 := by
          intro g b hb0 hbt0 hg
          trans ∫ _ in (0 : ℝ)..b, (0 : ℝ)
          · refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le hb0]
            filter_upwards [hg] with s hs hsIoc; exact hs ⟨hsIoc.1, hsIoc.2.trans hbt0⟩
          · exact intervalIntegral.integral_zero
        have h1_0 := mk_zero ht.1 ht.2 (hu_zero_all.mono fun s hs hIoc ↦ (hs hIoc).2.1)
        have h1_t₀ := mk_zero ht₀_pos.le le_rfl (hu_zero_all.mono fun s hs hIoc ↦ (hs hIoc).2.1)
        have h2_0 := mk_zero ht.1 ht.2 (hu_zero_all.mono fun s hs hIoc ↦ (hs hIoc).1)
        have h2_t₀ := mk_zero ht₀_pos.le le_rfl (hu_zero_all.mono fun s hs hIoc ↦ (hs hIoc).1)
        have hadj1_t := h_adj1 t htT
        have hadj1_t₀ := h_adj1 t₀ ht₀_mem.1
        have hadj2_t := h_adj2 t htT
        have hadj2_t₀ := h_adj2 t₀ ht₀_mem.1
        simp only [firstBackwardAdjoint, mul_one] at hadj1_t hadj1_t₀ hadj2_t hadj2_t₀
        ext
        · dsimp only [h, firstBackwardAdjoint]; linarith
        · dsimp only [h, firstBackwardAdjoint]; linarith
        · rfl
      have hmax_before : ∀ᵐ s ∂volume.restrict (Ioc 0 t₀), ∀ v ∈ firstControlSet,
          v.1 * (h s).1 + v.2.1 * (h s).2.1 + ε * v.2.2 * (h s).2.2 ≤
            (u s).1 * (h s).1 + (u s).2.1 * (h s).2.1 + ε * (u s).2.2 * (h s).2.2 := by
        filter_upwards [hu_zero_before, ae_restrict_mem measurableSet_Ioc] with s hs0 hsIoc v hv
        rw [hs0.1, hs0.2.1, hs0.2.2, h_const_before s ⟨hsIoc.1.le, hsIoc.2⟩]
        simp only [zero_mul, add_zero]
        have hh1_eq : (h t₀).1 = -√((h t₀).2.1 ^ 2 + ε ^ 2) := by
          have hsq : (h t₀).2.1 ^ 2 + ε ^ 2 = (h t₀).1 ^ 2 := by linarith [h_h_null.1]
          rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos h_h_null.2, neg_neg]
        have hh3_eq : (h t₀).2.2 = 1 := rfl
        rw [hh1_eq, hh3_eq, mul_one]
        rw [mem_firstControlSet_iff] at hv
        have hcs_direct := cauchy_schwarz_2d_le v.2.1 v.2.2 (h t₀).2.1 ε
        linarith [mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg ((h t₀).2.1 ^ 2 + ε ^ 2))]
      rw [(Ioc_union_Ioc_eq_Ioc ht₀_pos.le ht₀_lt.le).symm, ae_restrict_union_iff]
      exact ⟨hmax_before, hmax_after⟩
    · exact False.elim (first_pontryagin_no_positive_edge_exit hε ht₁ hadm
        h_lip.choose_spec.continuous ht₀_mem.1 ht₀_lt ht₀_edge hx0_pos h_h_null.1
        hstrict_after h_covector_after)

/-- **Theorem 1 (`Ham`, `max`, `nontriv`)**: For `0 < ε` and `0 < t₁`, any admissible trajectory
`(q, u)` on `[0, t₁]` from `q₀ = (0, 0, 0)` reaching `frontier (firstAttainableSetAt ε t₁)` admits a
nontrivial Lipschitz covector curve `h : ℝ → HeisVec` satisfying the Hamiltonian adjoint integral
equations and Pontryagin's maximum principle a.e. on `(0, t₁]`. -/
theorem first_pontryagin_boundary_necessary {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : 0 < t₁)
    {q u : ℝ → HeisVec} (hadm : IsAdmissibleTrajectory ε firstControlSet t₁ q u)
    (hq0 : q 0 = heisOne) (hq_frontier : q t₁ ∈ frontier (firstAttainableSetAt ε t₁)) :
    ∃ h : ℝ → HeisVec,
      (∃ K : ℝ≥0, LipschitzWith K h) ∧
      (∀ t : ℝ, h t ≠ 0) ∧
      (∀ t ∈ Icc 0 t₁, (h t).1 = (h 0).1 - ∫ s in (0 : ℝ)..t, (u s).2.1 * (h s).2.2) ∧
      (∀ t ∈ Icc 0 t₁, (h t).2.1 = (h 0).2.1 + ∫ s in (0 : ℝ)..t, (u s).1 * (h s).2.2) ∧
      (∀ t ∈ Icc 0 t₁, (h t).2.2 = (h 0).2.2) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 t₁), ∀ v ∈ firstControlSet,
        v.1 * (h t).1 + v.2.1 * (h t).2.1 + ε * v.2.2 * (h t).2.2 ≤
          (u t).1 * (h t).1 + (u t).2.1 * (h t).2.1 + ε * (u t).2.2 * (h t).2.2) := by
  have hsurf := frontier_firstAttainableSetAt_subset_surface hε ht₁ hq_frontier
  rw [mem_firstBoundarySurface_iff] at hsurf
  have hq0_dom : q 0 ∈ firstInvariantDomain ε := by
    rw [hq0]; exact heisOne_mem_firstInvariantDomain ε
  rcases hsurf.1.eq_or_lt with hedge | hstrict
  · obtain ⟨_, hcases⟩ := hadm.null_edge_properties hε hq0_dom ⟨hadm.nonneg_time, le_rfl⟩ hedge.symm
    rcases hcases with ⟨_, hu_ae⟩ | ⟨_, hu_ae⟩
    · refine ⟨fun _ ↦ (-1, 1, 0), ⟨0, LipschitzWith.const _⟩, fun _ ↦ by simp,
        fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ rfl, ?_⟩
      filter_upwards [hu_ae] with s ⟨hu12, _⟩ v hv
      have habs := (abs_le.mp (firstControlSet_nonneg_and_abs_le hv).2).2; linarith
    · refine ⟨fun _ ↦ (-1, -1, 0), ⟨0, LipschitzWith.const _⟩, fun _ ↦ by simp,
        fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ rfl, ?_⟩
      filter_upwards [hu_ae] with s ⟨hu12, _⟩ v hv
      have habs := (abs_le.mp (firstControlSet_nonneg_and_abs_le hv).2).1; linarith
  · rcases abs_eq (firstBoundaryProfile_nonneg ε hsurf.1) |>.mp hsurf.2 with hz_pos | hz_neg
    · exact first_pontryagin_pos_boundary hε ht₁ hadm hq0 hstrict hz_pos
    · have hq0_neg : ((q 0).1, -(q 0).2.1, -(q 0).2.2) = heisOne := by ext <;> simp [hq0]
      have hz_neg' : -((q t₁).2.2) = firstBoundaryProfile ε (q t₁).1 (-(q t₁).2.1) := by
        rw [firstBoundaryProfile_neg_right]; linarith
      obtain ⟨h_neg, hlip, hne, hadj1, hadj2, hadj3, hmax⟩ :=
        first_pontryagin_pos_boundary hε ht₁ hadm.reflect_yz hq0_neg
          (by simpa [abs_neg] using hstrict) hz_neg'
      refine ⟨fun t ↦ ((h_neg t).1, -(h_neg t).2.1, -(h_neg t).2.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hlip with ⟨K, hK⟩
        refine ⟨K, lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_⟩
        simpa [Prod.dist_eq, Real.dist_eq] using hK.dist_le_mul s t
      · intro t heq
        apply hne t
        have h1 : (h_neg t).1 = 0 := congrArg Prod.fst heq
        have h2 : -(h_neg t).2.1 = 0 := congrArg (fun p : HeisVec ↦ p.2.1) heq
        have h3 : -(h_neg t).2.2 = 0 := congrArg (fun p : HeisVec ↦ p.2.2) heq
        ext <;> simp_all
      · intro t ht
        dsimp only
        have h1 := hadj1 t ht
        dsimp only at h1
        have heq_int : ∫ s in (0 : ℝ)..t, -(u s).2.1 * (h_neg s).2.2 =
            ∫ s in (0 : ℝ)..t, (u s).2.1 * -(h_neg s).2.2 :=
          intervalIntegral.integral_congr fun s _ ↦ by ring
        rw [← heq_int]; exact h1
      · intro t ht
        dsimp only
        have h2 := hadj2 t ht
        dsimp only at h2
        have heq_int : ∫ s in (0 : ℝ)..t, (u s).1 * -(h_neg s).2.2 =
            -∫ s in (0 : ℝ)..t, (u s).1 * (h_neg s).2.2 := by
          have : (fun s ↦ (u s).1 * -(h_neg s).2.2) =
              fun s ↦ -((u s).1 * (h_neg s).2.2) := by funext s; ring
          rw [this, intervalIntegral.integral_neg]
        rw [heq_int]; linarith
      · intro t ht
        dsimp only; linarith [hadj3 t ht]
      · filter_upwards [hmax] with s hs v hv
        have hv_neg : ((v.1, -v.2.1, -v.2.2) : HeisVec) ∈ firstControlSet := by
          rw [mem_firstControlSet_iff] at hv ⊢; simpa [neg_sq] using hv
        have h1 := hs (v.1, -v.2.1, -v.2.2) hv_neg
        dsimp only at h1 ⊢
        linarith

end Papers.arxiv_2511_19140
