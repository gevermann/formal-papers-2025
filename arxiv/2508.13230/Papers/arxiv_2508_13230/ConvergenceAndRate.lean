module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fanchen Meng, "The vanishing viscosity process
   for an eikonal equation in the radially symmetric setting", arXiv:2508.13230 (v1, 2025-08-17),
   https://arxiv.org/abs/2508.13230. Original paper copyright (c) 2025 Fanchen Meng, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2508_13230.QuantitativeRate
public import Papers.arxiv_2508_13230.RadialViscousSolution
public import Papers.arxiv_2508_13230.ViscosityComparison

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Vanishing-Viscosity Selection Principle and Qualitative Convergence

This module formalizes the radially symmetric vanishing-viscosity selection principle and the
qualitative uniform convergence result (Section 3) of Fanchen Meng, *The vanishing viscosity process
for an eikonal equation in the radially symmetric setting* (`arXiv:2508.13230v1`), and re-exports
the quantitative convergence rate and counterexample analysis from
`Papers.arxiv_2508_13230.QuantitativeRate`.

For a nonnegative potential `V : [0, 1) → ℝ` that is continuous and bounded (in particular,
Lipschitz continuous on `[0, 1)`), we verify that the candidate vanishing-viscosity limit
`u(x) = ∫_{‖x‖}^1 V(s) ds` (`limitEikonalSol`) is radially symmetric (`IsRadiallySymmetricProfile`),
is a viscosity solution of the homogeneous-Dirichlet eikonal problem `‖∇ u‖ = V(‖x‖)` in `B(0, 1)`
with `u = 0` on `∂B(0, 1)`, dominates every viscosity subsolution (and hence every viscosity
solution) on `closedBall 0 1`, and is the uniform limit of `u^ε` on `[0, 1]` and `closedBall 0 1`
as `ε → 0⁺`.

## Main declarations

* `Papers.arxiv_2508_13230.continuousOn_radialLimitSol` and
  `Papers.arxiv_2508_13230.continuousOn_limitEikonalSol_closedBall`: continuity of the radial and
  spatial limiting profiles up to the boundary.
* `Papers.arxiv_2508_13230.isDirichletEikonalSolution_limitEikonalSol` and
  `Papers.arxiv_2508_13230.isDirichletEikonalSolution_limitEikonalSol_of_lipschitzOnWith`:
  verification that `limitEikonalSol n V` is a homogeneous-Dirichlet eikonal viscosity solution
  on `B(0, 1)`.
* `Papers.arxiv_2508_13230.le_limitEikonalSol_of_isDirichletEikonalSubsolution`,
  `Papers.arxiv_2508_13230.le_limitEikonalSol_ball_of_isDirichletEikonalSubsolution`,
  `Papers.arxiv_2508_13230.le_limitEikonalSol_of_isDirichletEikonalSolution`,
  `Papers.arxiv_2508_13230.le_limitEikonalSol_of_isDirichletEikonalSubsolution_of_lipschitzOnWith`
  and
  `Papers.arxiv_2508_13230.le_limitEikonalSol_of_isDirichletEikonalSolution_of_lipschitzOnWith`:
  maximality of `limitEikonalSol n V` among homogeneous-Dirichlet eikonal viscosity subsolutions
  and solutions.
* `Papers.arxiv_2508_13230.tendsto_neg_radialViscousDeriv`,
  `Papers.arxiv_2508_13230.tendsto_radialViscousSol`,
  `Papers.arxiv_2508_13230.tendstoUniformlyOn_radialViscousSol`,
  `Papers.arxiv_2508_13230.tendstoUniformlyOn_radialViscousSol_of_lipschitzOnWith`,
  `Papers.arxiv_2508_13230.tendstoUniformlyOn_viscousEikonalSol`,
  `Papers.arxiv_2508_13230.tendstoUniformlyOn_viscousEikonalSol_of_lipschitzOnWith`,
  `Papers.arxiv_2508_13230.vanishingViscosity_selects_maximal_solution`,
  `Papers.arxiv_2508_13230.vanishingViscosity_selects_maximal_radial_solution`, and
  `Papers.arxiv_2508_13230.witness_vanishingViscosity_selects_maximal_solution`: derivative
  convergence, pointwise and uniform vanishing-viscosity convergence, radial symmetry and
  maximal-solution selection, and a 3D joint witness.
* `Papers.arxiv_2508_13230.errata_not_forall_admissible_rate_on_Ioc_zero_one` (together with the
  re-exported declarations of `Papers.arxiv_2508_13230.QuantitativeRate`): quantitative `O(ε)` and
  `ε |log ε|` convergence rates on `(0, ε₀]` and counterexamples on `ε ∈ (0, 1]` and `ε ∈ (0, 1)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.13230v1`, Section 1 lines
232–245, Section 2 line 341, Section 3 lines 342–398, and Section 4 lines 400–520 via
`QuantitativeRate`):
* Eq. (1.1) (`main.tex:202-210`), Section 1 item 1, and Section 2 maximal-solution remark:
  `continuousOn_radialLimitSol`, `continuousOn_limitEikonalSol_closedBall`,
  `isDirichletEikonalSolution_limitEikonalSol`,
  `isDirichletEikonalSolution_limitEikonalSol_of_lipschitzOnWith`,
  `le_limitEikonalSol_of_isDirichletEikonalSubsolution`,
  `le_limitEikonalSol_of_isDirichletEikonalSolution`,
  `vanishingViscosity_selects_maximal_solution`,
  `vanishingViscosity_selects_maximal_radial_solution`,
  `witness_vanishingViscosity_selects_maximal_solution`.
* Theorem 3.1 (Section 3, `main.tex:344-349`): `tendsto_neg_radialViscousDeriv`,
  `tendsto_radialViscousSol`, `tendstoUniformlyOn_radialViscousSol`,
  `tendstoUniformlyOn_radialViscousSol_of_lipschitzOnWith`,
  `tendstoUniformlyOn_viscousEikonalSol`,
  `tendstoUniformlyOn_viscousEikonalSol_of_lipschitzOnWith`.
* Theorem 4.1 (`main.tex:402-408`) and Section 4 closing remark: re-exported from
  `Papers.arxiv_2508_13230.QuantitativeRate`, plus
  `errata_not_forall_admissible_rate_on_Ioc_zero_one`.

## Formalization notes

In `arXiv:2508.13230v1`, Theorem 4.1 (Section 4, `main.tex:402-408`) states the bound
`|u^ε(r) - u(r)| ≤ C ε |log ε| (1 - r - log r)` for `C > 0` independent of `ε, r ∈ (0, 1]`. Because
`log 1 = 0` and `|log ε| → 0` as `ε → 1⁻`, no positive constant `C` satisfies the stated inequality
for all nonnegative Lipschitz potentials `V` across `ε ∈ (0, 1]`
(`errata_not_forall_admissible_rate_on_Ioc_zero_one`, as well as
`errata_not_exists_rate_on_Ioc_zero_one` and `errata_not_exists_rate_on_Ioo_zero_one` in
`QuantitativeRate`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13230

open TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Interval NNReal RealInnerProductSpace Topology

/-! ### Section 1: Viscosity Solution Verification and Maximality of `limitEikonalSol` -/

private lemma abs_radialLimitSol_sub_le {M : ℝ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hM : ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Icc 0 1) (hr₂ : r₂ ∈ Set.Icc 0 1) :
    |radialLimitSol V r₁ - radialLimitSol V r₂| ≤ M * |r₁ - r₂| := by
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [abs_sub_comm (radialLimitSol V r₁), abs_sub_comm r₁]
    exact this hr₂ hr₁ (le_of_not_ge hle)
  have hi₁₂ : IntervalIntegrable V volume r₁ r₂ :=
    intervalIntegrable_of_continuousOn_and_bdd_Ico hV_cont ⟨M, hM⟩ hr₁ hr₂
  have hi₂₁ : IntervalIntegrable V volume r₂ 1 :=
    intervalIntegrable_of_continuousOn_and_bdd_Ico hV_cont ⟨M, hM⟩ hr₂ ⟨zero_le_one, le_rfl⟩
  have hadj : radialLimitSol V r₁ - radialLimitSol V r₂ = ∫ s in r₁..r₂, V s := by
    rw [radialLimitSol_def, radialLimitSol_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals hi₁₂ hi₂₁]
  rw [hadj]
  have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioc r₁ r₂ → ‖V s‖ ≤ M := by
    have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne1] with s hs1 hs
    rw [Real.norm_eq_abs]
    exact hM s ⟨hr₁.1.trans hs.1.le, lt_of_le_of_ne (hs.2.trans hr₂.2) hs1⟩
  have hbound := intervalIntegral.norm_integral_le_of_norm_le hle hae intervalIntegrable_const
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hbound
  rw [abs_sub_comm r₁ r₂, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact hbound.trans_eq (mul_comm _ _)

/-- Continuity of the radial limiting profile `radialLimitSol V` on `[0, 1]` when `V` is continuous
and bounded on `[0, 1)`. -/
theorem continuousOn_radialLimitSol {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ContinuousOn (radialLimitSol V) (Set.Icc 0 1) := by
  obtain ⟨M, hM⟩ := hV_bdd
  set B : ℝ := max M 0
  have hB : 0 ≤ B := le_max_right M 0
  have hM' : ∀ s ∈ Set.Ico 0 1, |V s| ≤ B := fun s hs ↦ (hM s hs).trans (le_max_left M 0)
  have hlip : LipschitzOnWith B.toNNReal (radialLimitSol V) (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal B hB]
    exact abs_radialLimitSol_sub_le hV_cont hM' hr₁ hr₂
  exact hlip.continuousOn

/-- Continuity of the spatial limiting profile `limitEikonalSol n V` on `closedBall 0 1` when `V`
is continuous and bounded on `[0, 1)`. -/
theorem continuousOn_limitEikonalSol_closedBall {n : ℕ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ContinuousOn (limitEikonalSol n V) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [limitEikonalSol_def]
  exact (continuousOn_radialLimitSol hV_cont hV_bdd).comp continuous_norm.continuousOn
    fun x hx ↦ ⟨norm_nonneg x, by simpa using hx⟩

private lemma hasDerivAt_radialLimitSol {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (radialLimitSol V) (-V r) r := by
  have hi : IntervalIntegrable V volume 1 r :=
    intervalIntegrable_of_continuousOn_and_bdd_Ico hV_cont hV_bdd
      ⟨zero_le_one, le_rfl⟩ ⟨hr.1.le, hr.2.le⟩
  have hmeas : StronglyMeasurableAtFilter V (𝓝 r) volume :=
    (hV_cont.mono Set.Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
  have hcont : ContinuousAt V r :=
    (hV_cont r ⟨hr.1.le, hr.2⟩).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Set.Ioo_subset_Ico_self)
  have hd := (intervalIntegral.integral_hasDerivAt_right hi hmeas hcont).neg
  refine hd.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  rw [radialLimitSol_def, intervalIntegral.integral_symm]
  rfl

private lemma contDiffOn_one_radialLimitSol_Ioo {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) :
    ContDiffOn ℝ 1 (radialLimitSol V) (Set.Ioo 0 1) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun r hr ↦ (hasDerivAt_radialLimitSol hV_cont hV_bdd
      hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (hV_cont.mono Set.Ioo_subset_Ico_self).neg.congr fun r hr ↦
    (hasDerivAt_radialLimitSol hV_cont hV_bdd hr).deriv

private lemma hasGradientAt_limitEikonalSol_of_ne {n : ℕ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) :
    HasGradientAt (limitEikonalSol n V) (-(V ‖x‖ / ‖x‖) • x) x := by
  have hx_lt : ‖x‖ < 1 := by simpa using hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hd := hasDerivAt_radialLimitSol hV_cont hV_bdd ⟨hx_pos, hx_lt⟩
  have hnorm : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (TauCeti.hasFDerivAt_norm_of_ne hx0).congr_fderiv ?_
    ext v
    simp
  have hvec : (-V ‖x‖) • (‖x‖⁻¹ • x) = -(V ‖x‖ / ‖x‖) • x := by
    rw [smul_smul, div_eq_mul_inv, neg_mul]
  simpa only [limitEikonalSol_def, Function.comp_def, hvec] using hd.comp_hasGradientAt hnorm

private lemma tendsto_ray_slope_limitEikonalSol_zero {n : ℕ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    Tendsto (fun t : ℝ ↦ (limitEikonalSol n V (t • v) - limitEikonalSol n V 0) / t)
      (𝓝[>] 0) (𝓝 (-V 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcw := Metric.continuousWithinAt_iff.mp (hV_cont 0 ⟨le_rfl, zero_lt_one⟩) (ε / 2)
    (half_pos hε)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcw
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun t ht_pos ht_dist ↦ ?_⟩
  have ht0 : 0 < t := ht_pos
  have ht_lt : t < min δ₀ 1 := by simpa [Real.dist_eq, abs_of_pos ht0] using ht_dist
  have ht_δ₀ : t < δ₀ := ht_lt.trans_le (min_le_left _ _)
  have ht_1 : t < 1 := ht_lt.trans_le (min_le_right _ _)
  have hnorm_tv : ‖t • v‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hv, mul_one]
  have hi0t : IntervalIntegrable V volume 0 t :=
    intervalIntegrable_of_continuousOn_and_bdd_Ico hV_cont hV_bdd
      ⟨le_rfl, zero_le_one⟩ ⟨ht0.le, ht_1.le⟩
  have hit1 : IntervalIntegrable V volume t 1 :=
    intervalIntegrable_of_continuousOn_and_bdd_Ico hV_cont hV_bdd
      ⟨ht0.le, ht_1.le⟩ ⟨zero_le_one, le_rfl⟩
  have hdiff : limitEikonalSol n V (t • v) - limitEikonalSol n V 0 = -∫ s in (0 : ℝ)..t, V s := by
    rw [limitEikonalSol_apply, limitEikonalSol_apply, hnorm_tv, norm_zero, radialLimitSol_def,
      radialLimitSol_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals hi0t hit1]
  have hRewrite : (-∫ s in (0 : ℝ)..t, V s) / t - (-V 0) =
      (∫ s in (0 : ℝ)..t, (V 0 - V s)) / t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi0t,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [ht0.ne']
    ring
  rw [Real.dist_eq, hdiff, hRewrite, abs_div, abs_of_pos ht0]
  have hae : ∀ s ∈ Ι (0 : ℝ) t, ‖V 0 - V s‖ ≤ ε / 2 := by
    intro s hs
    rw [uIoc_of_le ht0.le] at hs
    have hs_Ico : s ∈ Set.Ico 0 1 := ⟨hs.1.le, hs.2.trans_lt ht_1⟩
    have hs_dist : dist s 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_lt ht_δ₀
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hδ₀ hs_Ico hs_dist).le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hae
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht0] at hle
  calc
    |∫ s in (0 : ℝ)..t, (V 0 - V s)| / t ≤ (ε / 2 * t) / t :=
      div_le_div_of_nonneg_right hle ht0.le
    _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) ht0.ne'
    _ < ε := half_lt_self hε

private lemma tendsto_ray_slope_contDiffAt_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiffAt ℝ 1 φ 0) (v : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ ↦ (φ (t • v) - φ 0) / t) (𝓝[>] 0) (𝓝 ⟪∇ φ 0, v⟫_ℝ) := by
  have hdφ : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact (hφ.differentiableAt one_ne_zero).hasFDerivAt
  have hray : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (t • v)) ⟪∇ φ 0, v⟫_ℝ 0 := by
    refine (hdφ.comp_hasDerivAt (0 : ℝ) hray).congr_deriv ?_
    rw [← toDual_gradient, toDual_apply_apply]
  have hsub_ne : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ ht ↦ ne_of_gt ht
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
    (nhdsWithin_mono (0 : ℝ) hsub_ne)
  refine hslope.congr fun t ↦ ?_
  simp [div_eq_inv_mul]

/-- The radially symmetric candidate `limitEikonalSol n V` (`u(x) = ∫_{‖x‖}^1 V(s) ds`) is a
viscosity solution of the homogeneous-Dirichlet eikonal problem `‖∇ u(x)‖ = V ‖x‖` in the open unit
ball `B(0, 1)` with `u = 0` on `∂B(0, 1)` for `0 < n` and any nonnegative, continuous, bounded
potential `V` on `[0, 1)`. -/
theorem isDirichletEikonalSolution_limitEikonalSol {n : ℕ} {V : ℝ → ℝ}
    (hn : 0 < n) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    (hV_nonneg : ∀ s ∈ Set.Ico 0 1, 0 ≤ V s) :
    IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x ↦ V ‖x‖) (limitEikonalSol n V) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  have hcont_cl : ContinuousOn (limitEikonalSol n V) (closure U) := by
    rw [closure_ball 0 one_ne_zero]
    exact continuousOn_limitEikonalSol_closedBall hV_cont hV_bdd
  have hbdry_zero : ∀ x ∈ frontier U, limitEikonalSol n V x = 0 := by
    intro x hx
    rw [frontier_ball 0 one_ne_zero] at hx
    exact limitEikonalSol_eq_zero_of_mem_sphere hx
  rw [isDirichletEikonalSolution_iff,
    isDirichletEikonalSubsolution_iff_touchesFromAboveOn Metric.isOpen_ball Metric.isBounded_ball,
    isDirichletEikonalSupersolution_iff_touchesFromBelowOn Metric.isOpen_ball Metric.isBounded_ball]
  refine ⟨⟨hcont_cl, ?_, fun x hx ↦ (hbdry_zero x hx).le⟩,
    ⟨hcont_cl, ?_, fun x hx ↦ (hbdry_zero x hx).ge⟩⟩
  · intro x₀ hx₀ φ hφ ht
    rw [touchesFromAboveOn_iff, nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hx₀)] at ht
    rcases ht with ⟨-, hx₀_eq, hle_ev⟩
    rcases eq_or_ne x₀ 0 with rfl | hx₀_ne
    · by_cases hp : ∇ φ 0 = 0
      · rw [hp, norm_zero]
        linarith [hV_nonneg 0 ⟨le_rfl, zero_lt_one⟩]
      · let v : EuclideanSpace ℝ (Fin n) := -(‖∇ φ 0‖⁻¹ • ∇ φ 0)
        have hv_norm : ‖v‖ = 1 := by
          simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
        have hray_cont : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hineq : -V 0 ≤ ⟪∇ φ 0, v⟫_ℝ := by
          refine le_of_tendsto_of_tendsto
            (tendsto_ray_slope_limitEikonalSol_zero hV_cont hV_bdd hv_norm)
            (tendsto_ray_slope_contDiffAt_zero hφ v) ?_
          filter_upwards [hray_cont.eventually hle_ev, self_mem_nhdsWithin] with t ht_le ht_pos
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt ht_pos)
        have hinner_v : ⟪∇ φ 0, v⟫_ℝ = -‖∇ φ 0‖ := by
          simp only [v, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
          rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp), one_mul]
        rw [norm_zero]
        linarith
    · have hx₀_lt : ‖x₀‖ < 1 := by simpa [U] using hx₀
      have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
      have hu_grad := hasGradientAt_limitEikonalSol_of_ne hV_cont hV_bdd hx₀ hx₀_ne
      have hφ_grad : HasGradientAt φ (∇ φ x₀) x₀ :=
        (hφ.differentiableAt one_ne_zero).hasGradientAt
      have hmax : IsLocalMax (limitEikonalSol n V - φ) x₀ := by
        filter_upwards [hle_ev] with y hy
        simp only [Pi.sub_apply]
        linarith
      have hfderiv_zero := hmax.hasFDerivAt_eq_zero
        ((hasGradientAt_iff_hasFDerivAt.mp hu_grad).sub
          (hasGradientAt_iff_hasFDerivAt.mp hφ_grad))
      rw [sub_eq_zero, LinearIsometryEquiv.map_eq_iff] at hfderiv_zero
      rw [← hfderiv_zero, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg (hV_nonneg ‖x₀‖ ⟨hx₀_pos.le, hx₀_lt⟩) hx₀_pos.le),
        div_mul_cancel₀ _ hx₀_pos.ne', sub_self]
  · intro x₀ hx₀ ψ hψ ht
    rw [touchesFromBelowOn_iff, nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hx₀)] at ht
    rcases ht with ⟨-, hx₀_eq, hle_ev⟩
    rcases eq_or_ne x₀ 0 with rfl | hx₀_ne
    · let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he_norm : ‖e‖ = 1 := by simp [e]
      have hne_norm : ‖-e‖ = 1 := by simp [he_norm]
      have hray_le : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 → ⟪∇ ψ 0, w⟫_ℝ ≤ -V 0 := by
        intro w hw
        have hray_cont : Tendsto (fun t : ℝ ↦ t • w) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦ t • w) := continuous_id.smul continuous_const
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        refine le_of_tendsto_of_tendsto
          (tendsto_ray_slope_contDiffAt_zero hψ w)
          (tendsto_ray_slope_limitEikonalSol_zero hV_cont hV_bdd hw) ?_
        filter_upwards [hray_cont.eventually hle_ev, self_mem_nhdsWithin] with t ht_le ht_pos
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt ht_pos)
      have h1 := hray_le e he_norm
      have h2 := hray_le (-e) hne_norm
      rw [inner_neg_right] at h2
      have hV0_nonneg := hV_nonneg 0 ⟨le_rfl, zero_lt_one⟩
      have hnorm_nonneg := norm_nonneg (∇ ψ 0)
      rw [norm_zero]
      linarith
    · have hx₀_lt : ‖x₀‖ < 1 := by simpa [U] using hx₀
      have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
      have hu_grad := hasGradientAt_limitEikonalSol_of_ne hV_cont hV_bdd hx₀ hx₀_ne
      have hψ_grad : HasGradientAt ψ (∇ ψ x₀) x₀ :=
        (hψ.differentiableAt one_ne_zero).hasGradientAt
      have hmin : IsLocalMin (limitEikonalSol n V - ψ) x₀ := by
        filter_upwards [hle_ev] with y hy
        simp only [Pi.sub_apply]
        linarith
      have hfderiv_zero := hmin.hasFDerivAt_eq_zero
        ((hasGradientAt_iff_hasFDerivAt.mp hu_grad).sub
          (hasGradientAt_iff_hasFDerivAt.mp hψ_grad))
      rw [sub_eq_zero, LinearIsometryEquiv.map_eq_iff] at hfderiv_zero
      rw [← hfderiv_zero, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg (hV_nonneg ‖x₀‖ ⟨hx₀_pos.le, hx₀_lt⟩) hx₀_pos.le),
        div_mul_cancel₀ _ hx₀_pos.ne', sub_self]

/-- The candidate `limitEikonalSol n V` is a homogeneous-Dirichlet eikonal viscosity solution on
`B(0, 1)` when `0 < n` and `V : [0, 1) → [0, ∞)` is nonnegative and `K`-Lipschitz on `[0, 1)`. -/
theorem isDirichletEikonalSolution_limitEikonalSol_of_lipschitzOnWith
    {n : ℕ} {K : NNReal} {V : ℝ → ℝ}
    (hn : 0 < n) (hV_lip : LipschitzOnWith K V (Set.Ico 0 1))
    (hV_nonneg : ∀ r ∈ Set.Ico 0 1, 0 ≤ V r) :
    IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x ↦ V ‖x‖) (limitEikonalSol n V) := by
  obtain ⟨hc, hb⟩ := continuousOn_and_bdd_of_lipschitzOnWith_Ico hV_lip
  exact isDirichletEikonalSolution_limitEikonalSol hn hc ⟨|V 0| + K, hb⟩ hV_nonneg

private lemma subsolution_le_radial_barrier_of_ne_zero {n : ℕ} {V : ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    (hV_nonneg : ∀ s ∈ Set.Ico 0 1, 0 ≤ V s)
    (hw : IsDirichletEikonalSubsolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x ↦ V ‖x‖) w)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.ball 0 1) (hx₀_ne : x₀ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    w x₀ ≤ limitEikonalSol n V x₀ + δ * (1 - ‖x₀‖ - Real.log ‖x₀‖) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  obtain ⟨hw_cont_cl, hw_touch, hw_bdry⟩ :=
    (isDirichletEikonalSubsolution_iff_touchesFromAboveOn
      Metric.isOpen_ball Metric.isBounded_ball).mp hw
  have hw_cont : ContinuousOn w (Metric.closedBall 0 1) := by
    rwa [closure_ball 0 one_ne_zero] at hw_cont_cl
  have hw_sphere : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w x ≤ 0 := by
    rwa [frontier_ball 0 one_ne_zero] at hw_bdry
  obtain ⟨M, hM⟩ := hV_bdd
  set B : ℝ := max M 0
  have hB : 0 ≤ B := le_max_right M 0
  have hM' : ∀ s ∈ Set.Ico 0 1, |V s| ≤ B := fun s hs ↦ (hM s hs).trans (le_max_left M 0)
  have hu_ge : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      -B ≤ limitEikonalSol n V x := by
    intro x hx
    have hx_Icc : ‖x‖ ∈ Set.Icc 0 1 := ⟨norm_nonneg x, by simpa using hx⟩
    have habs := abs_radialLimitSol_sub_le hV_cont hM' hx_Icc ⟨zero_le_one, le_rfl⟩
    rw [radialLimitSol_one, sub_zero, abs_of_nonpos (sub_nonpos.mpr hx_Icc.2), neg_sub] at habs
    have hleB : B * (1 - ‖x‖) ≤ B * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hx_Icc.1]) hB
    rw [limitEikonalSol_apply]
    linarith [neg_abs_le (radialLimitSol V ‖x‖)]
  have hK_cb : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_closedBall 0 1
  obtain ⟨xM, hxM_mem, hxM_max⟩ := hK_cb.exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hw_cont
  set Mw : ℝ := |w xM|
  have hw_le_Mw : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, w x ≤ Mw :=
    fun x hx ↦ (hxM_max hx).trans (le_abs_self _)
  let g : ℝ → ℝ := fun r ↦ radialLimitSol V r + δ * (1 - r - Real.log r)
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g ‖x‖
  by_contra hlt
  push Not at hlt
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  have hx₀_lt : ‖x₀‖ < 1 := by simpa [U] using hx₀
  set R_exp : ℝ := Real.exp (-((Mw + B + 1) / δ))
  have hR_pos : 0 < R_exp := Real.exp_pos _
  set ρ : ℝ := (1 / 2 : ℝ) * min ‖x₀‖ R_exp
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_x₀ : ρ < ‖x₀‖ := by
    have hle : min ‖x₀‖ R_exp ≤ ‖x₀‖ := min_le_left _ _
    dsimp only [ρ]
    linarith
  have hρ_lt_one : ρ < 1 := hρ_lt_x₀.trans hx₀_lt
  have hρ_lt_R : ρ < R_exp := by
    have hle : min ‖x₀‖ R_exp ≤ R_exp := min_le_right _ _
    dsimp only [ρ]
    linarith
  have hlog_ρ : Mw + B + 1 < -δ * Real.log ρ := by
    have hlog := (Real.log_lt_iff_lt_exp hρ_pos).mpr hρ_lt_R
    have hmul := mul_lt_mul_of_pos_left hlog hδ
    have hcancel : δ * (-((Mw + B + 1) / δ)) = -(Mw + B + 1) := by
      field_simp [hδ.ne']
    linarith
  have hinner_bdry : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = ρ → w x < Φ x := by
    intro x hx_ρ
    have hx_cb : x ∈ Metric.closedBall 0 1 := by
      simp [hx_ρ, hρ_lt_one.le]
    have hw_x : w x ≤ Mw := hw_le_Mw x hx_cb
    have hu_x : -B ≤ radialLimitSol V ρ := by
      simpa [hx_ρ] using hu_ge x hx_cb
    have hpos_term : 0 < δ * (1 - ρ) := mul_pos hδ (sub_pos.mpr hρ_lt_one)
    dsimp only [Φ, g]
    rw [hx_ρ]
    linarith
  let A : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1 ∩ {x | ρ ≤ ‖x‖}
  have hA_compact : IsCompact A :=
    hK_cb.of_isClosed_subset
      (Metric.isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
      Set.inter_subset_left
  have hx₀_A : x₀ ∈ A := ⟨Metric.ball_subset_closedBall hx₀, hρ_lt_x₀.le⟩
  have hΦ_cont : ContinuousOn Φ A := by
    have hu_cont_A : ContinuousOn (limitEikonalSol n V) A :=
      (continuousOn_limitEikonalSol_closedBall hV_cont ⟨M, hM⟩).mono Set.inter_subset_left
    have hlog_cont_A : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖x‖) A :=
      continuous_norm.continuousOn.log fun x hx ↦ (hρ_pos.trans_le hx.2).ne'
    have hlin_cont_A : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖x‖) A :=
      continuousOn_const.sub continuous_norm.continuousOn
    refine (hu_cont_A.add ((continuousOn_const (c := δ)).mul
      (hlin_cont_A.sub hlog_cont_A))).congr fun x _ ↦ ?_
    simp [Φ, g]
  obtain ⟨x_bar, hx_bar_A, hx_bar_max⟩ :=
    hA_compact.exists_isMaxOn ⟨x₀, hx₀_A⟩ (hw_cont.mono Set.inter_subset_left |>.sub hΦ_cont)
  have hpos_max : Φ x_bar < w x_bar := by
    have hm : w x₀ - Φ x₀ ≤ w x_bar - Φ x_bar := hx_bar_max hx₀_A
    dsimp only [Φ, g] at hm
    rw [← limitEikonalSol_apply n V x₀] at hm
    linarith
  have hx_bar_gt_ρ : ρ < ‖x_bar‖ :=
    hx_bar_A.2.lt_of_ne' fun h_eq ↦ (hinner_bdry x_bar h_eq).not_gt hpos_max
  have hx_bar_lt_one : ‖x_bar‖ < 1 := by
    have hle1 : ‖x_bar‖ ≤ 1 := by simpa using hx_bar_A.1
    refine hle1.lt_of_ne fun h_eq1 ↦ ?_
    have hw0 : w x_bar ≤ 0 := hw_sphere x_bar (by simp [h_eq1])
    have hΦ0 : Φ x_bar = 0 := by simp [Φ, g, h_eq1]
    linarith
  have hx_bar_U : x_bar ∈ U := by simpa [U] using hx_bar_lt_one
  have hx_bar_ne : x_bar ≠ 0 := norm_pos_iff.mp (hρ_pos.trans hx_bar_gt_ρ)
  set r_bar : ℝ := ‖x_bar‖
  have hr_bar_Ioo : r_bar ∈ Set.Ioo 0 1 := ⟨hρ_pos.trans hx_bar_gt_ρ, hx_bar_lt_one⟩
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Φ y + (w x_bar - Φ x_bar)
  have hg_cd : ContDiffAt ℝ 1 g r_bar := by
    have hu_cd : ContDiffAt ℝ 1 (radialLimitSol V) r_bar :=
      (contDiffOn_one_radialLimitSol_Ioo hV_cont ⟨M, hM⟩ r_bar hr_bar_Ioo).contDiffAt
        (Ioo_mem_nhds hr_bar_Ioo.1 hr_bar_Ioo.2)
    have hlog_cd : ContDiffAt ℝ 1 Real.log r_bar :=
      (Real.contDiffAt_log.mpr hr_bar_Ioo.1.ne').of_le le_top
    exact hu_cd.add (contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).sub hlog_cd))
  have hφ_cd : ContDiffAt ℝ 1 φ x_bar :=
    (hg_cd.comp x_bar (contDiffAt_norm ℝ hx_bar_ne)).add contDiffAt_const
  have htouch : TouchesFromAboveOn U w φ x_bar := by
    rw [touchesFromAboveOn_iff, nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hx_bar_U)]
    refine ⟨hx_bar_U, by simp [φ], ?_⟩
    have hopen_ann : IsOpen {y : EuclideanSpace ℝ (Fin n) | ρ < ‖y‖ ∧ ‖y‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen_ann.mem_nhds ⟨hx_bar_gt_ρ, hx_bar_lt_one⟩] with y hy
    have hy_A : y ∈ A := ⟨by simp [hy.2.le], hy.1.le⟩
    have hm : w y - Φ y ≤ w x_bar - Φ x_bar := hx_bar_max hy_A
    dsimp only [φ]
    linarith
  have hg_deriv : HasDerivAt g (-V r_bar - δ - δ / r_bar) r_bar := by
    have hu_d := hasDerivAt_radialLimitSol hV_cont ⟨M, hM⟩ hr_bar_Ioo
    have hlin_d := ((hasDerivAt_const r_bar (1 : ℝ)).sub (hasDerivAt_id r_bar)).congr_deriv
      (show (0 : ℝ) - 1 = -1 by ring)
    have hlog_d : HasDerivAt Real.log r_bar⁻¹ r_bar := Real.hasDerivAt_log hr_bar_Ioo.1.ne'
    refine (hu_d.add ((hlin_d.sub hlog_d).const_mul δ)).congr_deriv ?_
    ring
  have hnorm_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
      (r_bar⁻¹ • x_bar) x_bar := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (TauCeti.hasFDerivAt_norm_of_ne hx_bar_ne).congr_fderiv ?_
    ext v
    simp [r_bar]
  have hΦ_grad : HasGradientAt Φ (((-V r_bar - δ - δ / r_bar) * r_bar⁻¹) • x_bar) x_bar := by
    simpa [Φ, Function.comp_def, smul_smul] using hg_deriv.comp_hasGradientAt hnorm_grad
  have hφ_grad : HasGradientAt φ (((-V r_bar - δ - δ / r_bar) * r_bar⁻¹) • x_bar) x_bar := by
    rw [hasGradientAt_iff_hasFDerivAt] at hΦ_grad ⊢
    exact hΦ_grad.add_const (w x_bar - Φ x_bar)
  have hV_r_nonneg : 0 ≤ V r_bar := hV_nonneg r_bar ⟨hr_bar_Ioo.1.le, hr_bar_Ioo.2⟩
  have hgrad_norm : ‖∇ φ x_bar‖ = V r_bar + δ + δ / r_bar := by
    have hneg_slope : (-V r_bar - δ - δ / r_bar) * r_bar⁻¹ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (by linarith [div_pos hδ hr_bar_Ioo.1]) (inv_nonneg.mpr hr_bar_Ioo.1.le)
    rw [hφ_grad.gradient, norm_smul, Real.norm_eq_abs, abs_of_nonpos hneg_slope]
    change -((-V r_bar - δ - δ / r_bar) * r_bar⁻¹) * r_bar = V r_bar + δ + δ / r_bar
    field_simp [hr_bar_Ioo.1.ne']
    ring
  have htest := hw_touch x_bar hx_bar_U φ hφ_cd htouch
  rw [hgrad_norm] at htest
  have hdiv_pos : 0 < δ / r_bar := div_pos hδ hr_bar_Ioo.1
  dsimp only [r_bar] at htest hdiv_pos
  linarith

/-- **Maximality of `limitEikonalSol` on `closedBall 0 1` among viscosity subsolutions**: for
`0 < n` and any nonnegative, continuous, bounded potential `V` on `[0, 1)`, every
homogeneous-Dirichlet eikonal viscosity subsolution `w` on `B(0, 1)` satisfies
`w x ≤ limitEikonalSol n V x` for all `x ∈ closedBall 0 1`. -/
theorem le_limitEikonalSol_of_isDirichletEikonalSubsolution {n : ℕ} {V : ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    (hV_nonneg : ∀ s ∈ Set.Ico 0 1, 0 ≤ V s)
    (hw : IsDirichletEikonalSubsolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x ↦ V ‖x‖) w) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, w x ≤ limitEikonalSol n V x := by
  have hpunct : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, x ≠ 0 →
      w x ≤ limitEikonalSol n V x := by
    intro x hx hx_ne
    by_contra hlt
    push Not at hlt
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hx_lt : ‖x‖ < 1 := by simpa using hx
    have hlog_neg : Real.log ‖x‖ < 0 := Real.log_neg hx_pos hx_lt
    set Kx : ℝ := 1 - ‖x‖ - Real.log ‖x‖
    have hKx_pos : 0 < Kx := by dsimp [Kx]; linarith
    set δ : ℝ := (w x - limitEikonalSol n V x) / (2 * Kx)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
    have hbar := subsolution_le_radial_barrier_of_ne_zero hV_cont hV_bdd hV_nonneg hw hx hx_ne
      hδ_pos
    have hcancel : δ * Kx = (w x - limitEikonalSol n V x) / 2 := by
      dsimp [δ]
      field_simp [hKx_pos.ne']
    change w x ≤ limitEikonalSol n V x + δ * Kx at hbar
    linarith
  intro x hx
  have hx_le1 : ‖x‖ ≤ 1 := by simpa using hx
  rcases hx_le1.eq_or_lt with hx1 | hx_lt1
  · have hx_fr : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [frontier_ball 0 one_ne_zero]
      simp [hx1]
    have hw_nonpos : w x ≤ 0 := (isDirichletEikonalSubsolution_iff.mp hw).2.2.2.2 x hx_fr
    have hu_zero : limitEikonalSol n V x = 0 :=
      limitEikonalSol_eq_zero_of_mem_sphere (by simp [hx1])
    linarith
  · rcases eq_or_ne x 0 with rfl | hx_ne
    · let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he_norm : ‖e‖ = 1 := by simp [e]
      let xk : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ((k : ℝ) + 2)⁻¹ • e
      have hxk_norm : ∀ k : ℕ, ‖xk k‖ = ((k : ℝ) + 2)⁻¹ := fun k ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he_norm, mul_one]
      have hxk_ball : ∀ k : ℕ, xk k ∈ Metric.ball 0 1 := fun k ↦ by
        rw [Metric.mem_ball, dist_zero_right, hxk_norm k]
        exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hxk_ne : ∀ k : ℕ, xk k ≠ 0 := fun k ↦ by
        rw [← norm_pos_iff, hxk_norm k]
        positivity
      have hxk_cb : ∀ k : ℕ, xk k ∈ Metric.closedBall 0 1 :=
        fun k ↦ Metric.ball_subset_closedBall (hxk_ball k)
      have hinv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hcomp := h1.comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun k ↦ ?_
        simp only [Function.comp_apply, one_div]
        congr 1
        push_cast
        ring
      have hxk_lim : Tendsto xk atTop (𝓝 0) := by
        simpa [xk] using hinv_lim.smul_const e
      have hxk_nhds_cb :
          Tendsto xk atTop (𝓝[Metric.closedBall 0 1] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxk_lim (.of_forall hxk_cb)
      have hw_cont_cb : ContinuousOn w (Metric.closedBall 0 1) := by
        have hc := (isDirichletEikonalSubsolution_iff.mp hw).1
        rwa [closure_ball 0 one_ne_zero] at hc
      have hu_cont_cb := continuousOn_limitEikonalSol_closedBall (n := n) hV_cont hV_bdd
      have hw_lim : Tendsto (fun k ↦ w (xk k)) atTop (𝓝 (w 0)) :=
        (hw_cont_cb 0 (Metric.mem_closedBall_self zero_le_one)).tendsto.comp hxk_nhds_cb
      have hu_lim : Tendsto (fun k ↦ limitEikonalSol n V (xk k)) atTop
          (𝓝 (limitEikonalSol n V 0)) :=
        (hu_cont_cb 0 (Metric.mem_closedBall_self zero_le_one)).tendsto.comp hxk_nhds_cb
      exact le_of_tendsto_of_tendsto hw_lim hu_lim
        (.of_forall fun k ↦ hpunct (xk k) (hxk_ball k) (hxk_ne k))
    · exact hpunct x (by simpa using hx_lt1) hx_ne

/-- **Maximality of `limitEikonalSol` on `B(0, 1)` among viscosity subsolutions**: for `0 < n` and
any nonnegative, continuous, bounded potential `V` on `[0, 1)`, every homogeneous-Dirichlet eikonal
viscosity subsolution `w` on `B(0, 1)` satisfies `w x ≤ limitEikonalSol n V x` on `B(0, 1)`. -/
theorem le_limitEikonalSol_ball_of_isDirichletEikonalSubsolution {n : ℕ} {V : ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    (hV_nonneg : ∀ s ∈ Set.Ico 0 1, 0 ≤ V s)
    (hw : IsDirichletEikonalSubsolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x ↦ V ‖x‖) w) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, w x ≤ limitEikonalSol n V x :=
  fun x hx ↦ le_limitEikonalSol_of_isDirichletEikonalSubsolution hn hV_cont hV_bdd hV_nonneg hw
    x (Metric.ball_subset_closedBall hx)

/-- **Maximality of `limitEikonalSol` among viscosity solutions**: for `0 < n` and any nonnegative,
continuous, bounded potential `V` on `[0, 1)`, every homogeneous-Dirichlet eikonal viscosity
solution `w` on `B(0, 1)` satisfies `w x ≤ limitEikonalSol n V x` for all `x ∈ closedBall 0 1`. -/
theorem le_limitEikonalSol_of_isDirichletEikonalSolution {n : ℕ} {V : ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hV_cont : ContinuousOn V (Set.Ico 0 1))
    (hV_bdd : ∃ M, ∀ s ∈ Set.Ico 0 1, |V s| ≤ M)
    (hV_nonneg : ∀ s ∈ Set.Ico 0 1, 0 ≤ V s)
    (hw : IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x ↦ V ‖x‖) w) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, w x ≤ limitEikonalSol n V x :=
  le_limitEikonalSol_of_isDirichletEikonalSubsolution hn hV_cont hV_bdd hV_nonneg
    (isDirichletEikonalSolution_iff.mp hw).1

/-- Maximality of `limitEikonalSol n V` on `closedBall 0 1` among homogeneous-Dirichlet eikonal
viscosity subsolutions when `0 < n` and `V` is nonnegative and `K`-Lipschitz on `[0, 1)`. -/
theorem le_limitEikonalSol_of_isDirichletEikonalSubsolution_of_lipschitzOnWith
    {n : ℕ} {K : NNReal} {V : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hV_lip : LipschitzOnWith K V (Set.Ico 0 1))
    (hV_nonneg : ∀ r ∈ Set.Ico 0 1, 0 ≤ V r)
    (hw : IsDirichletEikonalSubsolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x ↦ V ‖x‖) w) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, w x ≤ limitEikonalSol n V x := by
  obtain ⟨hc, hb⟩ := continuousOn_and_bdd_of_lipschitzOnWith_Ico hV_lip
  exact le_limitEikonalSol_of_isDirichletEikonalSubsolution hn hc ⟨|V 0| + K, hb⟩ hV_nonneg hw

/-- Maximality of `limitEikonalSol n V` on `closedBall 0 1` among homogeneous-Dirichlet eikonal
viscosity solutions when `0 < n` and `V` is nonnegative and `K`-Lipschitz on `[0, 1)`. -/
theorem le_limitEikonalSol_of_isDirichletEikonalSolution_of_lipschitzOnWith
    {n : ℕ} {K : NNReal} {V : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hV_lip : LipschitzOnWith K V (Set.Ico 0 1))
    (hV_nonneg : ∀ r ∈ Set.Ico 0 1, 0 ≤ V r)
    (hw : IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x ↦ V ‖x‖) w) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, w x ≤ limitEikonalSol n V x :=
  le_limitEikonalSol_of_isDirichletEikonalSubsolution_of_lipschitzOnWith hn hV_lip hV_nonneg
    (isDirichletEikonalSolution_iff.mp hw).1

/-! ### Section 2: Master Derivative Error Estimate and Qualitative Uniform Convergence -/

private lemma neg_radialViscousDeriv_eq_integral {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} {r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) :
    -radialViscousDeriv n ε V r =
      ∫ t in (-r / ε)..0, (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t) := by
  have hcomp :=
    intervalIntegral.integral_comp_add_mul
      (f := fun s : ℝ ↦ (s / r) ^ (n - 1) * Real.exp ((s - r) / ε) * V s)
      (a := -r / ε) (b := 0) hε.ne' r
  have ha : r + ε * (-r / ε) = 0 := by
    field_simp [hε.ne']
    ring
  have hb : r + ε * 0 = r := by ring
  rw [ha, hb, smul_eq_mul] at hcomp
  have hcongr :
      (∫ t in (-r / ε)..0,
          ((r + ε * t) / r) ^ (n - 1) * Real.exp ((r + ε * t - r) / ε) * V (r + ε * t)) =
        ∫ t in (-r / ε)..0, (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h1 : (r + ε * t) / r = 1 + (ε / r) * t := by
      field_simp [hr.ne']
    have h2 : (r + ε * t - r) / ε = t := by
      field_simp [hε.ne']
      ring
    rw [h1, h2]
  rw [radialViscousDeriv_def, neg_mul, neg_neg, one_div, ← hcomp, hcongr]

private lemma one_sub_pow_le_mul {m : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - (1 - u) ^ m ≤ (m : ℝ) * u := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpow_le : (1 - u) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hstep : 1 - (1 - u) ^ (k + 1) = (1 - (1 - u) ^ k) + u * (1 - u) ^ k := by
      rw [pow_succ]
      ring
    rw [hstep, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (mul_le_of_le_one_right hu0 hpow_le)

private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hx ((by linarith : x ≤ x + 1).trans (Real.add_one_le_exp x))

private lemma integral_exp_neg_Icc {a : ℝ} :
    ∫ t in (-a)..0, Real.exp t = 1 - Real.exp (-a) := by
  have hd : ∀ t ∈ uIcc (-a) 0, HasDerivAt Real.exp (Real.exp t) t :=
    fun t _ ↦ Real.hasDerivAt_exp t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_exp.intervalIntegrable (-a) 0), Real.exp_zero]

private lemma integral_neg_mul_exp_le_one {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in (-a)..0, (-t) * Real.exp t ≤ 1 := by
  have hd : ∀ t ∈ uIcc (-a) 0, HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.exp s)
      ((-t) * Real.exp t) t := by
    intro t _
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv
      (show (0 : ℝ) - 1 = -1 by ring)
    refine (h1.mul (Real.hasDerivAt_exp t)).congr_deriv ?_
    dsimp only [Pi.sub_apply, id_eq]
    ring
  have hi : IntervalIntegrable (fun t : ℝ ↦ (-t) * Real.exp t) volume (-a) 0 :=
    (continuous_id.neg.mul Real.continuous_exp).intervalIntegrable (-a) 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hnonneg : 0 ≤ (1 - -a) * Real.exp (-a) :=
    mul_nonneg (by linarith) (Real.exp_nonneg _)
  simp only [sub_zero, one_mul, Real.exp_zero]
  linarith

private lemma abs_neg_radialViscousDeriv_sub_le_of_mod {n : ℕ} {ε A L : ℝ} {V : ℝ → ℝ} {r : ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hε : 0 < ε) (hr : r ∈ Set.Ioo 0 1)
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hmod : ∀ u ∈ Set.Icc 0 r, |V r - V u| ≤ A + L * (r - u)) :
    |-radialViscousDeriv n ε V r - V r| ≤
      A + (|V r| * (1 + ((n - 1 : ℕ) : ℝ)) / r + L) * ε := by
  have hr_pos : 0 < r := hr.1
  have ha_pos : 0 < r / ε := div_pos hr_pos hε
  have ha_neg : -r / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr_pos.le) hε.le
  have hg_cont : ContinuousOn
      (fun t : ℝ ↦ (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t))
      (Set.Icc (-r / ε) 0) := by
    refine (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow (n - 1)).mul
      Real.continuous_exp.continuousOn).mul ?_
    refine hV_cont.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun t ht ↦ ?_
    have ht1 : 0 ≤ r + ε * t := by
      have hmul := mul_le_mul_of_nonneg_left ht.1 hε.le
      have hcancel : ε * (-r / ε) = -r := by field_simp [hε.ne']
      linarith
    have ht2 : r + ε * t < 1 := by
      have hmul : ε * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le ht.2
      linarith [hr.2]
    exact ⟨ht1, ht2⟩
  have hg_int : IntervalIntegrable
      (fun t : ℝ ↦ (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t))
      volume (-r / ε) 0 :=
    (hg_cont.mono (by rw [uIcc_of_le ha_neg])).intervalIntegrable
  have hexpV_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp t * V r) volume (-r / ε) 0 :=
    (Real.continuous_exp.mul continuous_const).intervalIntegrable (-r / ε) 0
  have hVr_decomp : V r = V r * Real.exp (-r / ε) + ∫ t in (-r / ε)..0, Real.exp t * V r := by
    rw [intervalIntegral.integral_mul_const, show -r / ε = -(r / ε) by ring, integral_exp_neg_Icc]
    ring
  have hdiff_eq :
      V r - (-radialViscousDeriv n ε V r) =
        V r * Real.exp (-r / ε) +
          ∫ t in (-r / ε)..0,
            (Real.exp t * V r -
              (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t)) := by
    rw [neg_radialViscousDeriv_eq_integral hε hr_pos,
      intervalIntegral.integral_sub hexpV_int hg_int]
    linarith [hVr_decomp]
  set C_lin : ℝ := |V r| * ((n - 1 : ℕ) : ℝ) * (ε / r) + L * ε
  have hClin_nonneg : 0 ≤ C_lin := by positivity
  have hiA : IntervalIntegrable (fun t : ℝ ↦ A * Real.exp t) volume (-r / ε) 0 :=
    ((continuous_const (y := A)).mul Real.continuous_exp).intervalIntegrable (-r / ε) 0
  have hiC : IntervalIntegrable (fun t : ℝ ↦ C_lin * ((-t) * Real.exp t)) volume (-r / ε) 0 :=
    ((continuous_const (y := C_lin)).mul
      (continuous_id.neg.mul Real.continuous_exp)).intervalIntegrable (-r / ε) 0
  have hmaj_int : IntervalIntegrable
      (fun t : ℝ ↦ A * Real.exp t + C_lin * ((-t) * Real.exp t)) volume (-r / ε) 0 :=
    hiA.add hiC
  have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-r / ε) 0 →
      ‖Real.exp t * V r - (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t)‖ ≤
        A * Real.exp t + C_lin * ((-t) * Real.exp t) := by
    refine .of_forall fun t ht ↦ ?_
    set u : ℝ := (ε / r) * (-t)
    have hu0 : 0 ≤ u := mul_nonneg (div_pos hε hr_pos).le (by linarith [ht.2])
    have hu1 : u ≤ 1 := by
      dsimp [u]
      rw [div_mul_eq_mul_div, div_le_one hr_pos]
      have hmul := mul_le_mul_of_nonneg_left ht.1.le hε.le
      have hcancel : ε * (-r / ε) = -r := by field_simp [hε.ne']
      linarith
    have h1mu : 1 + (ε / r) * t = 1 - u := by dsimp [u]; ring
    have hpow_nonneg : 0 ≤ (1 - u) ^ (n - 1) := pow_nonneg (by linarith) _
    have hpow_le_one : (1 - u) ^ (n - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hpow_diff : 1 - (1 - u) ^ (n - 1) ≤ ((n - 1 : ℕ) : ℝ) * u :=
      one_sub_pow_le_mul hu0 hu1
    have harg_Icc : r + ε * t ∈ Set.Icc 0 r := by
      refine ⟨?_, by linarith [mul_nonpos_of_nonneg_of_nonpos hε.le ht.2]⟩
      have hmul := mul_le_mul_of_nonneg_left ht.1.le hε.le
      have hcancel : ε * (-r / ε) = -r := by field_simp [hε.ne']
      linarith
    have hV_diff : |V r - V (r + ε * t)| ≤ A + L * (ε * (-t)) := by
      simpa [show r - (r + ε * t) = ε * (-t) by ring] using hmod (r + ε * t) harg_Icc
    have hsplit :
        Real.exp t * V r - (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t) =
          Real.exp t * (V r * (1 - (1 - u) ^ (n - 1)) +
            (1 - u) ^ (n - 1) * (V r - V (r + ε * t))) := by
      rw [h1mu]
      ring
    rw [Real.norm_eq_abs, hsplit, abs_mul, abs_of_pos (Real.exp_pos t)]
    have hinner :
        |V r * (1 - (1 - u) ^ (n - 1)) + (1 - u) ^ (n - 1) * (V r - V (r + ε * t))| ≤
          A + C_lin * (-t) := by
      calc
        |V r * (1 - (1 - u) ^ (n - 1)) + (1 - u) ^ (n - 1) * (V r - V (r + ε * t))|
            ≤ |V r * (1 - (1 - u) ^ (n - 1))| + |(1 - u) ^ (n - 1) * (V r - V (r + ε * t))| :=
              abs_add_le _ _
        _ = |V r| * (1 - (1 - u) ^ (n - 1)) + (1 - u) ^ (n - 1) * |V r - V (r + ε * t)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hpow_le_one),
                abs_of_nonneg hpow_nonneg]
        _ ≤ |V r| * (((n - 1 : ℕ) : ℝ) * u) + 1 * (A + L * (ε * (-t))) := by
              gcongr
        _ = A + C_lin * (-t) := by
              dsimp [u, C_lin]
              ring
    calc
      Real.exp t * |V r * (1 - (1 - u) ^ (n - 1)) + (1 - u) ^ (n - 1) * (V r - V (r + ε * t))|
          ≤ Real.exp t * (A + C_lin * (-t)) :=
            mul_le_mul_of_nonneg_left hinner (Real.exp_pos t).le
      _ = A * Real.exp t + C_lin * ((-t) * Real.exp t) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le ha_neg hae hmaj_int
  rw [Real.norm_eq_abs, intervalIntegral.integral_add hiA hiC,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show -r / ε = -(r / ε) by ring, integral_exp_neg_Icc] at hint_le
  have hA_term : A * (1 - Real.exp (-(r / ε))) ≤ A :=
    mul_le_of_le_one_right hA (by linarith [Real.exp_pos (-(r / ε))])
  have hC_term : C_lin * ∫ t in (-(r / ε))..0, (-t) * Real.exp t ≤ C_lin :=
    mul_le_of_le_one_right hClin_nonneg (integral_neg_mul_exp_le_one ha_pos.le)
  have htail : |V r * Real.exp (-r / ε)| ≤ |V r| * (ε / r) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), show -r / ε = -(r / ε) by ring]
    exact mul_le_mul_of_nonneg_left
      ((exp_neg_le_inv ha_pos).trans_eq (one_div_div r ε)) (abs_nonneg _)
  rw [abs_sub_comm, hdiff_eq]
  calc
    |V r * Real.exp (-r / ε) +
        ∫ t in (-r / ε)..0,
          (Real.exp t * V r - (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t))|
        ≤ |V r * Real.exp (-r / ε)| +
            |∫ t in (-(r / ε))..0,
              (Real.exp t * V r - (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t))| := by
          rw [show -r / ε = -(r / ε) by ring]
          exact abs_add_le _ _
    _ ≤ |V r| * (ε / r) + (A + C_lin) :=
          add_le_add htail (hint_le.trans (add_le_add hA_term hC_term))
    _ = A + (|V r| * (1 + ((n - 1 : ℕ) : ℝ)) / r + L) * ε := by
          dsimp [C_lin]
          ring

/-- Pointwise vanishing-viscosity limit `-p^ε(s) → V(s)` as `ε → 0⁺` for every `s ∈ (0, 1)` when
`V` is continuous and bounded on `[0, 1)`. -/
theorem tendsto_neg_radialViscousDeriv {n : ℕ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ t ∈ Set.Ico 0 1, |V t| ≤ M)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    Tendsto (fun ε ↦ -radialViscousDeriv n ε V s) (𝓝[>] 0) (𝓝 (V s)) := by
  obtain ⟨M, hM⟩ := hV_bdd
  set B : ℝ := max M 0
  have hB : 0 ≤ B := le_max_right M 0
  have hM' : ∀ t ∈ Set.Ico 0 1, |V t| ≤ B := fun t ht ↦ (hM t ht).trans (le_max_left M 0)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hVs_at : ContinuousAt V s :=
    (hV_cont s ⟨hs.1.le, hs.2⟩).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Set.Ioo_subset_Ico_self)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hVs_at (η / 2) (half_pos hη)
  set L : ℝ := 2 * B / δ
  have hL_nonneg : 0 ≤ L := by positivity
  have hmod : ∀ u ∈ Set.Icc 0 s, |V s - V u| ≤ η / 2 + L * (s - u) := by
    intro u hu
    by_cases hclose : s - u < δ
    · have hdist : dist u s < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
        exact hclose
      have hV_close : |V s - V u| < η / 2 := by
        simpa [Real.dist_eq, abs_sub_comm] using hδ hdist
      have hnonneg : 0 ≤ L * (s - u) := mul_nonneg hL_nonneg (sub_nonneg.mpr hu.2)
      linarith
    · push Not at hclose
      have hu_Ico : u ∈ Set.Ico 0 1 := ⟨hu.1, hu.2.trans_lt hs.2⟩
      have hs_Ico : s ∈ Set.Ico 0 1 := ⟨hs.1.le, hs.2⟩
      have hsum : |V s - V u| ≤ 2 * B := by
        calc
          |V s - V u| ≤ |V s| + |V u| := abs_sub _ _
          _ ≤ B + B := add_le_add (hM' s hs_Ico) (hM' u hu_Ico)
          _ = 2 * B := by ring
      have h2B_le : 2 * B ≤ L * (s - u) := by
        dsimp [L]
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
        exact mul_le_mul_of_nonneg_left hclose (by positivity)
      linarith
  set K_rate : ℝ := |V s| * (1 + ((n - 1 : ℕ) : ℝ)) / s + L + 1
  have hK_pos : 0 < K_rate := by
    have hterm1 : 0 ≤ |V s| * (1 + ((n - 1 : ℕ) : ℝ)) / s :=
      div_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) hs.1.le
    dsimp [K_rate]
    linarith
  refine ⟨(η / 2) / K_rate, div_pos (half_pos hη) hK_pos, fun ε hε_pos hε_dist ↦ ?_⟩
  have hε0 : 0 < ε := hε_pos
  have hε_lt : ε < (η / 2) / K_rate := by simpa [Real.dist_eq, abs_of_pos hε0] using hε_dist
  have hmul_lt : K_rate * ε < η / 2 := (lt_div_iff₀' hK_pos).mp hε_lt
  have hbound := abs_neg_radialViscousDeriv_sub_le_of_mod (n := n) hV_cont hε0 hs (half_pos hη).le
    hL_nonneg hmod
  rw [Real.dist_eq]
  have hle_K : (|V s| * (1 + ((n - 1 : ℕ) : ℝ)) / s + L) * ε ≤ K_rate * ε := by
    dsimp [K_rate]
    nlinarith [hε0.le]
  linarith

/-- Pointwise vanishing-viscosity convergence `radialViscousSol n ε V r → radialLimitSol V r` as
`ε → 0⁺` for every `r ∈ [0, 1]` when `V` is continuous and bounded on `[0, 1)`. -/
theorem tendsto_radialViscousSol {n : ℕ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ t ∈ Set.Ico 0 1, |V t| ≤ M)
    {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    Tendsto (fun ε ↦ radialViscousSol n ε V r) (𝓝[>] 0) (𝓝 (radialLimitSol V r)) := by
  obtain ⟨M, hM⟩ := hV_bdd
  set B : ℝ := max M 0
  have hB : 0 ≤ B := le_max_right M 0
  have hM' : ∀ t ∈ Set.Ico 0 1, |V t| ≤ B := fun t ht ↦ (hM t ht).trans (le_max_left M 0)
  have hsub : Ι r 1 ⊆ Set.Icc 0 1 :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc hr ⟨zero_le_one, le_rfl⟩)
  have hdct : Tendsto (fun ε ↦ ∫ s in r..1, (-radialViscousDeriv n ε V s)) (𝓝[>] 0)
      (𝓝 (∫ s in r..1, V s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ B)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ((continuousOn_radialViscousDeriv hε hV_cont ⟨B, hM'⟩).neg.mono hsub
        ).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine .of_forall fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_neg]
      exact abs_radialViscousDeriv_le hε hB hM' (hsub hs)
    · have hne0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hne0, hne1] with s hs0 hs1 hs
      have hs_Icc := hsub hs
      exact tendsto_neg_radialViscousDeriv hV_cont ⟨B, hM'⟩
        ⟨lt_of_le_of_ne hs_Icc.1 hs0.symm, lt_of_le_of_ne hs_Icc.2 hs1⟩
  rw [radialLimitSol_def]
  refine hdct.congr fun ε ↦ ?_
  rw [radialViscousSol_def, intervalIntegral.integral_symm, intervalIntegral.integral_neg, neg_neg]

private lemma abs_radialViscousSol_sub_le {n : ℕ} {ε M : ℝ} {V : ℝ → ℝ}
    (hε : 0 < ε) (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hM_nonneg : 0 ≤ M)
    (hM : ∀ s ∈ Set.Ico 0 1, |V s| ≤ M) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Icc 0 1) (hr₂ : r₂ ∈ Set.Icc 0 1) :
    |radialViscousSol n ε V r₁ - radialViscousSol n ε V r₂| ≤ M * |r₁ - r₂| := by
  have hc := continuousOn_radialViscousDeriv (n := n) hε hV_cont ⟨M, hM⟩
  have hi₁ : IntervalIntegrable (radialViscousDeriv n ε V) volume 1 r₂ :=
    (hc.mono (uIcc_subset_Icc ⟨zero_le_one, le_rfl⟩ hr₂)).intervalIntegrable
  have hi₂ : IntervalIntegrable (radialViscousDeriv n ε V) volume r₂ r₁ :=
    (hc.mono (uIcc_subset_Icc hr₂ hr₁)).intervalIntegrable
  have hadj : radialViscousSol n ε V r₁ - radialViscousSol n ε V r₂ =
      ∫ s in r₂..r₁, radialViscousDeriv n ε V s := by
    rw [radialViscousSol_def, radialViscousSol_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  rw [hadj]
  have hae : ∀ s ∈ Ι r₂ r₁, ‖radialViscousDeriv n ε V s‖ ≤ M := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact abs_radialViscousDeriv_le hε hM_nonneg hM
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hr₂ hr₁) hs)
  exact intervalIntegral.norm_integral_le_of_norm_le_const hae

/-- **Uniform vanishing-viscosity convergence of the radial profile on `[0, 1]`**: when `V` is
continuous and bounded on `[0, 1)`, `radialViscousSol n ε V` converges uniformly on `[0, 1]` to
`radialLimitSol V` as `ε → 0⁺`. -/
theorem tendstoUniformlyOn_radialViscousSol {n : ℕ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ t ∈ Set.Ico 0 1, |V t| ≤ M) :
    TendstoUniformlyOn (fun ε r ↦ radialViscousSol n ε V r) (radialLimitSol V)
      (𝓝[>] 0) (Set.Icc 0 1) := by
  obtain ⟨M, hM⟩ := hV_bdd
  set B : ℝ := max M 0
  have hB : 0 ≤ B := le_max_right M 0
  have hM' : ∀ t ∈ Set.Ico 0 1, |V t| ≤ B := fun t ht ↦ (hM t ht).trans (le_max_left M 0)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  set η : ℝ := δ / (3 * (B + 1))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨grid, hgrid_sub, hgrid_cov⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover (fun q : ℝ ↦ Metric.ball q η)
      (fun q _ ↦ Metric.ball_mem_nhds q hη_pos)
  have hgrid_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ q ∈ grid, |radialLimitSol V q - radialViscousSol n ε V q| < δ / 3 := by
    rw [Filter.eventually_all_finset]
    intro q hq
    have hpt := tendsto_radialViscousSol (n := n) hV_cont ⟨B, hM'⟩ (hgrid_sub q hq)
    filter_upwards
      [hpt.eventually (Metric.ball_mem_nhds (radialLimitSol V q) (by linarith : 0 < δ / 3))]
      with ε hε
    simpa [Real.dist_eq, abs_sub_comm] using hε
  filter_upwards [self_mem_nhdsWithin, hgrid_ev] with ε (hε : 0 < ε) hε_grid r hr
  obtain ⟨q, hq_mem, hq_ball⟩ := Set.mem_iUnion₂.mp (hgrid_cov hr)
  have hq_Icc : q ∈ Set.Icc (0 : ℝ) 1 := hgrid_sub q hq_mem
  have hrq_lt : |r - q| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hq_ball
  have h1 := abs_radialLimitSol_sub_le hV_cont hM' hr hq_Icc
  have h2 := hε_grid q hq_mem
  have h3 := abs_radialViscousSol_sub_le (n := n) hε hV_cont hB hM' hq_Icc hr
  rw [abs_sub_comm q r] at h3
  have hB_eta : 2 * B * |r - q| ≤ 2 * (δ / 3) := by
    calc
      2 * B * |r - q| ≤ 2 * (B + 1) * η := by nlinarith [abs_nonneg (r - q)]
      _ = 2 * (δ / 3) := by
        dsimp [η]
        have hBp1 : B + 1 ≠ 0 := by positivity
        field_simp
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (radialLimitSol V r) (radialViscousSol n ε V q)
    (radialViscousSol n ε V r)
  have htri2 := abs_sub_le (radialLimitSol V r) (radialLimitSol V q)
    (radialViscousSol n ε V q)
  linarith

/-- Uniform vanishing-viscosity convergence of `radialViscousSol n ε V` to `radialLimitSol V` on
`[0, 1]` when `V` is `K`-Lipschitz on `[0, 1)`. -/
theorem tendstoUniformlyOn_radialViscousSol_of_lipschitzOnWith {n : ℕ} {K : NNReal} {V : ℝ → ℝ}
    (hV_lip : LipschitzOnWith K V (Set.Ico 0 1)) :
    TendstoUniformlyOn (fun ε r ↦ radialViscousSol n ε V r) (radialLimitSol V)
      (𝓝[>] 0) (Set.Icc 0 1) := by
  obtain ⟨hc, hb⟩ := continuousOn_and_bdd_of_lipschitzOnWith_Ico hV_lip
  exact tendstoUniformlyOn_radialViscousSol hc ⟨|V 0| + K, hb⟩

/-- **Uniform vanishing-viscosity convergence on the closed unit ball `closedBall 0 1`**: when `V`
is continuous and bounded on `[0, 1)`, `viscousEikonalSol n ε V` converges uniformly on
`closedBall 0 1` to `limitEikonalSol n V` as `ε → 0⁺`. -/
theorem tendstoUniformlyOn_viscousEikonalSol {n : ℕ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hV_bdd : ∃ M, ∀ t ∈ Set.Ico 0 1, |V t| ≤ M) :
    TendstoUniformlyOn (fun ε x ↦ viscousEikonalSol n ε V x) (limitEikonalSol n V)
      (𝓝[>] 0) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hcomp := (tendstoUniformlyOn_radialViscousSol (n := n) hV_cont hV_bdd).comp
    (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
  have hmono : TendstoUniformlyOn (fun ε x ↦ radialViscousSol n ε V ‖x‖)
      (fun x ↦ radialLimitSol V ‖x‖) (𝓝[>] 0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    hcomp.mono fun x hx ↦ ⟨norm_nonneg x, by simpa using hx⟩
  simpa only [viscousEikonalSol_def, limitEikonalSol_def] using hmono

/-- Uniform vanishing-viscosity convergence of `viscousEikonalSol n ε V` to `limitEikonalSol n V`
on `closedBall 0 1` when `V` is `K`-Lipschitz on `[0, 1)`. -/
theorem tendstoUniformlyOn_viscousEikonalSol_of_lipschitzOnWith {n : ℕ} {K : NNReal} {V : ℝ → ℝ}
    (hV_lip : LipschitzOnWith K V (Set.Ico 0 1)) :
    TendstoUniformlyOn (fun ε x ↦ viscousEikonalSol n ε V x) (limitEikonalSol n V)
      (𝓝[>] 0) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨hc, hb⟩ := continuousOn_and_bdd_of_lipschitzOnWith_Ico hV_lip
  exact tendstoUniformlyOn_viscousEikonalSol hc ⟨|V 0| + K, hb⟩

/-- **Vanishing-viscosity selection principle for the radially symmetric eikonal equation**: for
`0 < n` and any nonnegative `K`-Lipschitz potential `V : [0, 1) → [0, ∞)`, `limitEikonalSol n V` is
a homogeneous-Dirichlet eikonal viscosity solution on `B(0, 1)`, dominates every viscosity solution
on `closedBall 0 1`, and is the uniform limit of `viscousEikonalSol n ε V` on `closedBall 0 1` as
`ε → 0⁺`. -/
theorem vanishingViscosity_selects_maximal_solution {n : ℕ} {K : NNReal} {V : ℝ → ℝ}
    (hn : 0 < n) (hV_lip : LipschitzOnWith K V (Set.Ico 0 1))
    (hV_nonneg : ∀ r ∈ Set.Ico 0 1, 0 ≤ V r) :
    IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun x ↦ V ‖x‖) (limitEikonalSol n V) ∧
      (∀ w, IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun x ↦ V ‖x‖) w →
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, w x ≤ limitEikonalSol n V x) ∧
      TendstoUniformlyOn (fun ε x ↦ viscousEikonalSol n ε V x) (limitEikonalSol n V) (𝓝[>] 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨isDirichletEikonalSolution_limitEikonalSol_of_lipschitzOnWith hn hV_lip hV_nonneg,
    fun _ hw ↦ le_limitEikonalSol_of_isDirichletEikonalSolution_of_lipschitzOnWith
      hn hV_lip hV_nonneg hw,
    tendstoUniformlyOn_viscousEikonalSol_of_lipschitzOnWith hV_lip⟩

/-- **Radially symmetric vanishing-viscosity selection principle**: for `0 < n` and any
nonnegative `K`-Lipschitz potential `V : [0, 1) → [0, ∞)`, `limitEikonalSol n V` is radially
symmetric (`TauCeti.PDE.IsRadiallySymmetricProfile`), is a homogeneous-Dirichlet eikonal viscosity
solution on `B(0, 1)`, dominates every viscosity solution on `closedBall 0 1`, and is the uniform
limit of `viscousEikonalSol n ε V` on `closedBall 0 1` as `ε → 0⁺`. -/
theorem vanishingViscosity_selects_maximal_radial_solution
    {n : ℕ} {K : NNReal} {V : ℝ → ℝ}
    (hn : 0 < n) (hV_lip : LipschitzOnWith K V (Set.Ico 0 1))
    (hV_nonneg : ∀ r ∈ Set.Ico 0 1, 0 ≤ V r) :
    TauCeti.PDE.IsRadiallySymmetricProfile (limitEikonalSol n V) ∧
      IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun x ↦ V ‖x‖) (limitEikonalSol n V) ∧
      (∀ w, IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun x ↦ V ‖x‖) w →
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          w x ≤ limitEikonalSol n V x) ∧
      TendstoUniformlyOn (fun ε x ↦ viscousEikonalSol n ε V x)
        (limitEikonalSol n V) (𝓝[>] 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨isRadiallySymmetricProfile_limitEikonalSol n V,
    vanishingViscosity_selects_maximal_solution hn hV_lip hV_nonneg⟩

/-- Three-dimensional joint witness for the maximal radially symmetric viscosity solution
`limitEikonalSol 3 (fun _ ↦ 1)`, showing `u(0) = 1`, radial symmetry, and the homogeneous-Dirichlet
eikonal viscosity solution property on `B(0, 1)`. -/
theorem witness_vanishingViscosity_selects_maximal_solution :
    limitEikonalSol 3 (fun _ ↦ 1) 0 = 1 ∧
      TauCeti.PDE.IsRadiallySymmetricProfile (limitEikonalSol 3 (fun _ ↦ 1)) ∧
      IsDirichletEikonalSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (fun _ ↦ 1) (limitEikonalSol 3 (fun _ ↦ 1)) := by
  refine ⟨?_, isRadiallySymmetricProfile_limitEikonalSol 3 (fun _ ↦ 1),
    isDirichletEikonalSolution_limitEikonalSol_of_lipschitzOnWith (n := 3) (K := 0)
      (V := fun _ ↦ 1) (by norm_num) (LipschitzWith.const 1).lipschitzOnWith
      fun _ _ ↦ zero_le_one⟩
  rw [limitEikonalSol_apply, norm_zero, radialLimitSol_def, intervalIntegral.integral_const,
    smul_eq_mul]
  norm_num

/-- **Counterexample across all admissible nonnegative Lipschitz potentials**: for every positive
dimension `0 < n`, it is false that every nonnegative `K`-Lipschitz potential `V` on `[0, 1)`
admits a constant `C > 0` satisfying the `ε |log ε|` rate bound across all `ε ∈ (0, 1]` and
`r ∈ (0, 1]`. -/
theorem errata_not_forall_admissible_rate_on_Ioc_zero_one {n : ℕ} (hn : 0 < n) :
    ¬ ∀ (K : NNReal) (V : ℝ → ℝ),
      LipschitzOnWith K V (Set.Ico 0 1) →
      (∀ r ∈ Set.Ico 0 1, 0 ≤ V r) →
      ∃ C > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        |radialViscousSol n ε V r - radialLimitSol V r| ≤
          C * ε * |Real.log ε| * (1 - r - Real.log r) := by
  intro h
  exact errata_not_exists_rate_on_Ioc_zero_one hn
    (h 0 (fun _ ↦ 1) (LipschitzWith.const 1).lipschitzOnWith fun _ _ ↦ zero_le_one)

end Papers.arxiv_2508_13230
