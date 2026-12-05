module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.BallHolderRegularity
public import Papers.arxiv_2503_09818.FunctionSpaces

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Local `C^{1, 1/2}` Shell Regularity and Compactness for Weak Poisson Sequences

This module builds the interior/boundary shell `C^{1, 1/2}` a priori estimates, Arzelà–Ascoli
local Hölder extraction, and weak Poisson limit stability needed for Theorem 2.5 of `main.tex`.

## Main declarations

- `Papers.arxiv_2503_09818.exists_ball_c1_holder_of_solvesNegLaplacianOn`: interior ball
  `C^{1, 1/2}` gradient Hölder estimate on `Metric.ball x₀ (r / 2)` for weak solutions of
  `-Δ u = g` on `Metric.ball x₀ r` (`1 ≤ N`).
- `Papers.arxiv_2503_09818.exists_boundary_shell_c1_holder_of_solvesNegLaplacianOn`: boundary
  annular shell `C^{1, 1/2}` gradient Hölder estimate on `puncturedBall N 1 ∩ {x | r < ‖x‖}`
  when `u` vanishes continuously on `Metric.sphere 0 1`.
- `Papers.arxiv_2503_09818.solvesNegLaplacianOn_of_tendstoUniformlyOn`: stability of
  `solvesNegLaplacianOn Ω` under locally uniform `C¹` convergence of `u_m → u` and uniform
  convergence `g_m → g` on compact subsets of `Ω`.

## Source correspondence

Supports the local elliptic `C^{1, λ}` regularity and weak limit steps in Case 1 and Case 2 of
Theorem 2.5 of `main.tex`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Gradient NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2503_09818

/-! ### 1. Local Interior & Boundary Shell `C^{1, 1/2}` Estimates via `BallHolderRegularity` -/

private lemma solvesNegLaplacianOn_comp_add {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N))
    {U V : Opens (EuclideanSpace ℝ (Fin N))}
    (hUV : (U : Set (EuclideanSpace ℝ (Fin N))) = (fun z ↦ x₀ + z) ⁻¹' (V : Set _))
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} (hsol : solvesNegLaplacianOn V u g) :
    solvesNegLaplacianOn U (fun z ↦ u (x₀ + z)) (fun z ↦ g (x₀ + z)) := by
  rw [solvesNegLaplacianOn_def] at hsol ⊢
  obtain ⟨hu_c1, hg_loc, htest⟩ := hsol
  have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin N) ↦ x₀ + z) U V :=
    fun z hz ↦ by rwa [hUV] at hz
  have hmaps' : MapsTo (· + x₀) U V := fun z hz ↦ by
    simpa only [add_comm z x₀] using hmaps hz
  have hadd_cd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ x₀ + z) :=
    contDiff_const.add contDiff_id
  refine ⟨hu_c1.comp hadd_cd.contDiffOn hmaps, ?_, fun η ↦ ?_⟩
  · simpa only [add_comm _ x₀] using hg_loc.comp_add_right_of_mapsTo hmaps'
  · let K_img : Set (EuclideanSpace ℝ (Fin N)) :=
      (fun z : EuclideanSpace ℝ (Fin N) ↦ x₀ + z) '' tsupport (η : EuclideanSpace ℝ (Fin N) → ℝ)
    have hK_cpt : IsCompact K_img := η.hasCompactSupport.image (continuous_const.add continuous_id)
    have hsupp_sub : Function.support (fun y : EuclideanSpace ℝ (Fin N) ↦ η (y - x₀)) ⊆ K_img :=
      fun y hy ↦ ⟨y - x₀, subset_tsupport _ hy, add_sub_cancel x₀ y⟩
    have htsupp_sub : tsupport (fun y : EuclideanSpace ℝ (Fin N) ↦ η (y - x₀)) ⊆ V := by
      refine (closure_minimal hsupp_sub hK_cpt.isClosed).trans ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hmaps (η.tsupport_subset hz)
    let ψ : 𝓓(V, ℝ) :=
      ⟨fun y ↦ η (y - x₀), η.contDiff.comp (contDiff_id.sub contDiff_const),
        HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp_sub, htsupp_sub⟩
    have hgrad_ψ : ∀ y, ∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) y =
        ∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) (y - x₀) := fun y ↦ by
      have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ w - x₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) y :=
        (hasFDerivAt_id y).sub_const x₀
      have hc : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ η (w - x₀))
          ((fderiv ℝ (η : _ → ℝ) (y - x₀)).comp (ContinuousLinearMap.id ℝ _)) y :=
        ((η.contDiff.differentiable (by simp) _).hasFDerivAt).comp y hsub
      have hf : fderiv ℝ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) y =
          fderiv ℝ (η : EuclideanSpace ℝ (Fin N) → ℝ) (y - x₀) := by
        change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ η (w - x₀)) y = _
        rw [hc.fderiv]; ext ξ; simp
      simp [gradient, hf]
    have hpt_lhs : ∀ z : EuclideanSpace ℝ (Fin N),
        ⟪∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) z, ∇ (fun w ↦ u (x₀ + w)) z⟫_ℝ =
          ⟪∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ + z), ∇ u (x₀ + z)⟫_ℝ := fun z ↦ by
      by_cases hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin N)))
      · have hdu : DifferentiableAt ℝ u (x₀ + z) :=
          (hu_c1.differentiableOn one_ne_zero).differentiableAt (V.isOpen.mem_nhds (hmaps hz))
        have hadd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ x₀ + w)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z :=
          (hasFDerivAt_id z).const_add x₀
        have hc : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ u (x₀ + w))
            ((fderiv ℝ u (x₀ + z)).comp (ContinuousLinearMap.id ℝ _)) z :=
          hdu.hasFDerivAt.comp z hadd
        have hgrad_u : ∇ (fun w ↦ u (x₀ + w)) z = ∇ u (x₀ + z) := by
          have hf : fderiv ℝ (fun w ↦ u (x₀ + w)) z = fderiv ℝ u (x₀ + z) := by
            rw [hc.fderiv]; ext ξ; simp
          simp [gradient, hf]
        rw [hgrad_u, hgrad_ψ (x₀ + z), add_sub_cancel_left]
      · have hnot : z ∉ tsupport (η : EuclideanSpace ℝ (Fin N) → ℝ) :=
          fun ht ↦ hz (η.tsupport_subset ht)
        have hf0 : fderiv ℝ (η : EuclideanSpace ℝ (Fin N) → ℝ) z = 0 := by
          rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]
          exact fderiv_const_apply (0 : ℝ)
        have hg0 : ∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) z = 0 := by simp [gradient, hf0]
        rw [hgrad_ψ (x₀ + z), add_sub_cancel_left, hg0]
        simp
    simp_rw [hpt_lhs]
    have hlhs_trans := MeasureTheory.integral_add_left_eq_self
      (fun y ↦ ⟪∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) y, ∇ u y⟫_ℝ) (μ := volume) x₀
    have hrhs_trans := MeasureTheory.integral_add_left_eq_self
      (fun y ↦ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) y * g y) (μ := volume) x₀
    rw [hlhs_trans, htest ψ, ← hrhs_trans]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [ψ]
    simp

private lemma exists_unit_ball_smooth_cutoff {N : ℕ} :
    ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ, ∃ B_χ : ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball 0 (3 / 4) ∧
      (∀ x ∈ Metric.closedBall 0 (1 / 2), χ x = 1) ∧
      0 ≤ B_χ ∧
      (∀ x, |χ x| ≤ B_χ ∧ ‖∇ χ x‖ ≤ B_χ ∧ |Δ χ x| ≤ B_χ) := by
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_supp⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)).exists_contDiff_cutoff
      Metric.isOpen_ball (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 3 / 4))
  obtain ⟨M₀, hM₀_nonneg, hM₀_val, hM₀_grad⟩ :=
    (hχ_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχ_cpt
  obtain ⟨M₂, hM₂⟩ :=
    (hχ_cd.laplacian (m := ∞) (by simp)).continuous.norm.bddAbove_range_of_hasCompactSupport
      hχ_cpt.laplacian.norm
  let B_χ : ℝ := max M₀ M₂
  have hBχ : 0 ≤ B_χ := hM₀_nonneg.trans (le_max_left _ _)
  refine ⟨χ, B_χ, hχ_cd, hχ_cpt, hχ_supp, fun x hx ↦ ?_, hBχ, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · exact interior_subset (hχ_one hx)
  · exact (hM₀_val x).trans (le_max_left _ _)
  · exact (hM₀_grad x).trans (le_max_left _ _)
  · rw [← Real.norm_eq_abs]
    exact (hM₂ ⟨x, rfl⟩).trans (le_max_right _ _)

private lemma exists_smooth_shell_cutoff {N : ℕ} {r : ℝ} (hr0 : 0 < r) :
    ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ, ∃ B_χ : ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ {x | r / 2 < ‖x‖} ∧
      (∀ x, r ≤ ‖x‖ → ‖x‖ ≤ 1 → χ x = 1) ∧
      0 ≤ B_χ ∧
      (∀ x ∈ Metric.closedBall 0 1, |χ x| ≤ B_χ ∧ ‖∇ χ x‖ ≤ B_χ ∧ |Δ χ x| ≤ B_χ) := by
  let K : Set (EuclideanSpace ℝ (Fin N)) := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hK_cpt : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) ?_ fun x hx ↦ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  let V : Set (EuclideanSpace ℝ (Fin N)) := {x | r / 2 < ‖x‖ ∧ ‖x‖ < 2}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hKV : K ⊆ V := fun x hx ↦ ⟨by linarith [hx.1, hr0], hx.2.trans_lt (by norm_num)⟩
  obtain ⟨χ, hχ_cd, -, hχ_one, hχ_cpt, hχ_supp⟩ := hK_cpt.exists_contDiff_cutoff hV_open hKV
  obtain ⟨M₀, hM₀_nonneg, hM₀_val, hM₀_grad⟩ :=
    (hχ_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχ_cpt
  obtain ⟨M₂, hM₂⟩ :=
    (hχ_cd.laplacian (m := ∞) (by simp)).continuous.norm.bddAbove_range_of_hasCompactSupport
      hχ_cpt.laplacian.norm
  let B_χ : ℝ := max M₀ M₂
  have hBχ : 0 ≤ B_χ := hM₀_nonneg.trans (le_max_left _ _)
  refine ⟨χ, B_χ, hχ_cd, hχ_cpt, hχ_supp.trans (fun _ hx ↦ hx.1),
    fun x hrx hx1 ↦ interior_subset (hχ_one ⟨hrx, hx1⟩), hBχ, fun x _ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (hM₀_val x).trans (le_max_left _ _)
  · exact (hM₀_grad x).trans (le_max_left _ _)
  · rw [← Real.norm_eq_abs]
    exact (hM₂ ⟨x, rfl⟩).trans (le_max_right _ _)

private lemma gradient_cutoff_mul_of_mem_open {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {χ u : EuclideanSpace ℝ (Fin N) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hu : ContDiffOn ℝ 1 u U) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) :
    ∇ (fun y ↦ χ y * u y) x = u x • ∇ χ x + χ x • ∇ u x := by
  have hdχ : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
  have hdu : DifferentiableAt ℝ u x :=
    (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  rw [gradient, show (fun y ↦ χ y * u y) = χ * u from rfl, fderiv_mul hdχ hdu]
  simp [gradient, map_add, map_smul, add_comm]

private lemma continuousOn_cutoff_mul_closedBall {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {χ u : EuclideanSpace ℝ (Fin N) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : tsupport χ ⊆ S) (hS_open : IsOpen S) (hu_cont : ContinuousOn u S) :
    ContinuousOn (fun x ↦ χ x * u x) (Metric.closedBall 0 1) := by
  intro x _
  by_cases hxS : x ∈ S
  · have hu_at : ContinuousAt u x := hu_cont.continuousAt (hS_open.mem_nhds hxS)
    exact (hχ.continuous.continuousAt.mul hu_at).continuousWithinAt
  · have hnot : x ∉ tsupport χ := fun ht ↦ hxS (hsupp ht)
    have hev : (fun y ↦ χ y * u y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
      simp [hy]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- **Interior ball `C^{1, 1/2}` gradient estimate.** Let `1 ≤ N` and `0 < r`. There exists a
constant `K_int > 0` depending only on `N` and `r` such that for any `x₀`, any `M ≥ 0`, and any
weak solution `solvesNegLaplacianOn ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ u g` with
`|u x| ≤ M`, `‖∇ u x‖ ≤ M`, and `|g x| ≤ M` on `Metric.ball x₀ r`, the gradient `∇ u` is
`(1 / 2)`-Hölder on `Metric.ball x₀ (r / 2)` with constant `Real.toNNReal (K_int * M)`. -/
theorem exists_ball_c1_holder_of_solvesNegLaplacianOn {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr : 0 < r) :
    ∃ K_int : ℝ, 0 < K_int ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {M : ℝ}, 0 ≤ M →
        ∀ {u g : EuclideanSpace ℝ (Fin N) → ℝ},
          solvesNegLaplacianOn ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ u g →
          (∀ x ∈ Metric.ball x₀ r, |u x| ≤ M ∧ ‖∇ u x‖ ≤ M ∧ |g x| ≤ M) →
          HolderOnWith (Real.toNNReal (K_int * M)) (1 / 2 : ℝ≥0) (∇ u)
            (Metric.ball x₀ (r / 2)) := by
  obtain ⟨C, hC_pos, hholder⟩ := exists_holderOnWith_gradient_ball hN
  obtain ⟨χ, B_χ, hχ_cd, -, hχ_supp, hχ_one, hBχ, hχ_bdd⟩ :=
    exists_unit_ball_smooth_cutoff (N := N)
  let c_rhs : ℝ := (3 * B_χ + max 1 (r ^ 2) * B_χ) + max 1 r * (3 * B_χ + 1)
  let K_int : ℝ := (r⁻¹) ^ (1 + (1 / 2 : ℝ)) * (C * c_rhs) + 1
  have hK_pos : 0 < K_int := by positivity
  refine ⟨K_int, hK_pos, fun {x₀ M} hM {u g} hsol hbdd ↦ ?_⟩
  let Ω₁ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let Ω_r : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  let Ω_x : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hUV_trans : (Ω_r : Set (EuclideanSpace ℝ (Fin N))) =
      (fun z ↦ x₀ + z) ⁻¹' (Ω_x : Set _) := by
    ext z; simp [Ω_r, Ω_x, dist_eq_norm]
  have hsol_trans := solvesNegLaplacianOn_comp_add x₀ hUV_trans hsol
  have hUV_scale : (Ω₁ : Set (EuclideanSpace ℝ (Fin N))) =
      (fun z ↦ r • z) ⁻¹' (Ω_r : Set _) := by
    ext z
    simp [Ω₁, Ω_r, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
      mul_lt_iff_lt_one_right hr]
  have hsol_scale := solvesNegLaplacianOn_comp_smul hr hUV_scale hsol_trans
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ u (x₀ + r • z)
  let g_w : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ r ^ 2 * g (x₀ + r • z)
  have hsupp_sub : (Ω₁ : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport χ ⊆ (Ω₁ : Set _) :=
    inter_subset_left
  have hsol_v := solvesNegLaplacianOn_cutoff_mul (Ω := Ω₁) (U := Ω₁) hsol_scale hχ_cd hsupp_sub
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ χ z * w z
  let g_v : EuclideanSpace ℝ (Fin N) → ℝ :=
    Set.indicator (Ω₁ : Set _)
      (fun z ↦ χ z * g_w z - 2 * ⟪∇ χ z, ∇ w z⟫_ℝ - Δ χ z * w z)
  have hw_c1 : ContDiffOn ℝ 1 w (Metric.ball 0 1) :=
    (solvesNegLaplacianOn_def Ω₁ w g_w).mp hsol_scale |>.1
  have hv_cont : ContinuousOn v (Metric.closedBall 0 1) :=
    continuousOn_cutoff_mul_closedBall hχ_cd
      (hχ_supp.trans (Metric.ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1)))
      Metric.isOpen_ball hw_c1.continuousOn
  have hv_bdry : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, v z = 0 := fun z hz ↦ by
    have hnot : z ∉ tsupport χ := fun ht ↦ by
      have hz34 := hχ_supp ht
      rw [Metric.mem_ball, dist_zero_right] at hz34
      rw [Metric.mem_sphere, dist_zero_right] at hz
      linarith
    simp [v, image_eq_zero_of_notMem_tsupport hnot]
  have hw_grad_eq : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∇ w z = r • ∇ u (x₀ + r • z) := fun z hz ↦ by
    have hmem : x₀ + r • z ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le]
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact mul_lt_of_lt_one_right hr hz
    have hdu : DifferentiableAt ℝ u (x₀ + r • z) :=
      (((solvesNegLaplacianOn_def Ω_x u g).mp hsol).1.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hmem)
    have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ x₀ + r • y)
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z := by
      rw [hasFDerivAt_iff_tendsto]
      have heq : ∀ y : EuclideanSpace ℝ (Fin N),
          (x₀ + r • y) - (x₀ + r • z) -
            (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) (y - z) = 0 := fun y ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_sub]
        abel
      simp_rw [heq, norm_zero, mul_zero]
      exact tendsto_const_nhds
    have hc := hdu.hasFDerivAt.comp z haff
    have hf : fderiv ℝ w z = r • fderiv ℝ u (x₀ + r • z) := by
      have hc' : HasFDerivAt w
          ((fderiv ℝ u (x₀ + r • z)).comp (r • ContinuousLinearMap.id ℝ _)) z := hc
      rw [hc'.fderiv]
      ext ξ; simp
    simp [gradient, hf]
  have hv_bdd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      |v z| ≤ c_rhs * M ∧ ‖∇ v z‖ ≤ c_rhs * M ∧ |g_v z| ≤ c_rhs * M := fun z hz ↦ by
    have hmem : x₀ + r • z ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le]
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact mul_lt_of_lt_one_right hr hz
    obtain ⟨hu_b, hgu_b, hgg_b⟩ := hbdd (x₀ + r • z) hmem
    have hw_b : |w z| ≤ M := hu_b
    have hgw_b : ‖∇ w z‖ ≤ r * M := by
      rw [hw_grad_eq z hz, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left hgu_b hr.le
    have hgw_le : ‖∇ w z‖ ≤ max 1 r * M :=
      hgw_b.trans (mul_le_mul_of_nonneg_right (le_max_right 1 r) hM)
    have hggw_b : |g_w z| ≤ max 1 (r ^ 2) * M := by
      dsimp only [g_w]
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left hgg_b (sq_nonneg r)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 (r ^ 2)) hM)
    obtain ⟨hχ0, hχ1, hχ2⟩ := hχ_bdd z
    have hgrad_v : ‖∇ v z‖ ≤ B_χ * M + B_χ * (max 1 r * M) := by
      rw [show v = fun y ↦ χ y * w y from rfl,
        gradient_cutoff_mul_of_mem_open Metric.isOpen_ball hχ_cd hw_c1 hz]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        calc |w z| * ‖∇ χ z‖ ≤ M * B_χ := mul_le_mul hw_b hχ1 (norm_nonneg _) hM
          _ = B_χ * M := mul_comm _ _
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hχ0 hgw_le (norm_nonneg _) hBχ
    have hgv_b : |g_v z| ≤
        B_χ * (max 1 (r ^ 2) * M) + 2 * (B_χ * (max 1 r * M)) + B_χ * M := by
      dsimp only [g_v]
      have hz_om : z ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin N))) := hz
      rw [Set.indicator_of_mem hz_om]
      have h1 : |χ z * g_w z| ≤ B_χ * (max 1 (r ^ 2) * M) := by
        rw [abs_mul]; exact mul_le_mul hχ0 hggw_b (abs_nonneg _) hBχ
      have h2 : |2 * ⟪∇ χ z, ∇ w z⟫_ℝ| ≤ 2 * (B_χ * (max 1 r * M)) := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hχ1 hgw_le (norm_nonneg _) hBχ)
      have h3 : |Δ χ z * w z| ≤ B_χ * M := by
        rw [abs_mul]; exact mul_le_mul hχ2 hw_b (abs_nonneg _) hBχ
      have htri : |χ z * g_w z - 2 * ⟪∇ χ z, ∇ w z⟫_ℝ - Δ χ z * w z| ≤
          |χ z * g_w z| + |2 * ⟪∇ χ z, ∇ w z⟫_ℝ| + |Δ χ z * w z| := by
        have ha := abs_sub (χ z * g_w z - 2 * ⟪∇ χ z, ∇ w z⟫_ℝ) (Δ χ z * w z)
        have hb := abs_sub (χ z * g_w z) (2 * ⟪∇ χ z, ∇ w z⟫_ℝ)
        linarith
      linarith
    have hc_le : B_χ ≤ c_rhs := by
      dsimp only [c_rhs]
      nlinarith [le_max_left (1 : ℝ) (r ^ 2), le_max_left (1 : ℝ) r]
    refine ⟨?_, ?_, ?_⟩
    · calc |v z| = |χ z| * |w z| := abs_mul _ _
        _ ≤ B_χ * M := mul_le_mul hχ0 hw_b (abs_nonneg _) hBχ
        _ ≤ c_rhs * M := mul_le_mul_of_nonneg_right hc_le hM
    · refine hgrad_v.trans ?_
      have hsub : B_χ + B_χ * max 1 r ≤ c_rhs := by
        dsimp only [c_rhs]
        nlinarith [le_max_left (1 : ℝ) (r ^ 2), le_max_left (1 : ℝ) r]
      nlinarith [mul_le_mul_of_nonneg_right hsub hM]
    · refine hgv_b.trans ?_
      have heq : B_χ * (max 1 (r ^ 2) * M) + 2 * (B_χ * (max 1 r * M)) + B_χ * M =
          (B_χ * max 1 (r ^ 2) + 2 * B_χ * max 1 r + B_χ) * M := by ring
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ hM
      dsimp only [c_rhs]
      nlinarith [le_max_left (1 : ℝ) (r ^ 2), le_max_left (1 : ℝ) r]
  have hC_hold := hholder (mul_nonneg (by dsimp only [c_rhs]; positivity) hM)
    hsol_v hv_cont hv_bdry hv_bdd
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg hK_pos.le hM)]
  let zx : EuclideanSpace ℝ (Fin N) := r⁻¹ • (x - x₀)
  let zy : EuclideanSpace ℝ (Fin N) := r⁻¹ • (y - x₀)
  have hzx_half : zx ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [inv_mul_lt_iff₀ hr]
    linarith
  have hzy_half : zy ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [inv_mul_lt_iff₀ hr]
    linarith
  have hzx_ball : zx ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hzx_half
  have hzy_ball : zy ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hzy_half
  have hv_grad_eq : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
      ∇ v z = r • ∇ u (x₀ + r • z) := fun z hz ↦ by
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hz
    have hχ_eq1 : v =ᶠ[𝓝 z] w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      rw [show v y = χ y * w y from rfl, hχ_one y (Metric.ball_subset_closedBall hy), one_mul]
    rw [hχ_eq1.gradient_eq, hw_grad_eq z hz1]
  have hux : ∇ u x = r⁻¹ • ∇ v zx := by
    rw [hv_grad_eq zx hzx_half]
    have hxz : x₀ + r • zx = x := by
      dsimp only [zx]
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    rw [hxz, inv_smul_smul₀ hr.ne']
  have huy : ∇ u y = r⁻¹ • ∇ v zy := by
    rw [hv_grad_eq zy hzy_half]
    have hyz : x₀ + r • zy = y := by
      dsimp only [zy]
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    rw [hyz, inv_smul_smul₀ hr.ne']
  have hdist_z : dist zx zy = r⁻¹ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : zx - zy = r⁻¹ • (x - y) := by
      dsimp only [zx, zy]
      rw [← smul_sub]
      congr 1
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have hC_dist := hC_hold.dist_le hzx_ball hzy_ball
  rw [Real.coe_toNNReal (C * (c_rhs * M)) (mul_nonneg hC_pos.le (mul_nonneg (by positivity) hM)),
    hdist_z, Real.mul_rpow (inv_nonneg.mpr hr.le) dist_nonneg] at hC_dist
  calc dist (∇ u x) (∇ u y)
      = ‖r⁻¹ • (∇ v zx - ∇ v zy)‖ := by rw [dist_eq_norm, hux, huy, ← smul_sub]
    _ = r⁻¹ * dist (∇ v zx) (∇ v zy) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), dist_eq_norm]
    _ ≤ r⁻¹ * ((C * (c_rhs * M)) * (r⁻¹ ^ ((1 / 2 : ℝ≥0) : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ))) :=
        mul_le_mul_of_nonneg_left hC_dist (inv_nonneg.mpr hr.le)
    _ = (((r⁻¹) ^ (1 : ℝ) * (r⁻¹) ^ (1 / 2 : ℝ)) * (C * c_rhs) * M) *
          dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        simp only [Real.rpow_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; ring
    _ = ((r⁻¹) ^ (1 + (1 / 2 : ℝ)) * (C * c_rhs) * M) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        rw [← Real.rpow_add (inv_pos.mpr hr)]
    _ ≤ (K_int * M) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
        refine mul_le_mul_of_nonneg_right ?_ hM
        dsimp only [K_int]
        linarith

/-- **Boundary annular shell `C^{1, 1/2}` gradient estimate.** Let `1 ≤ N` and `0 < r < 1`.
There exists a constant `K_bdry > 0` depending only on `N` and `r` such that for any `M ≥ 0` and
any `u, g : EuclideanSpace ℝ (Fin N) → ℝ` with `solvesNegLaplacianOn (puncturedBallOpens N 1) u g`,
`ContinuousOn u (puncturedClosedBall N 1)`, `u = 0` on `Metric.sphere 0 1`, and
`|u x| ≤ M` on `puncturedClosedBall N 1 ∩ {x | r / 2 < ‖x‖}`, `‖∇ u x‖ ≤ M`, `|g x| ≤ M` on
`puncturedBall N 1 ∩ {x | r / 2 < ‖x‖}`, the gradient `∇ u` is `(1 / 2)`-Hölder on
`puncturedBall N 1 ∩ {x | r < ‖x‖}` with constant `Real.toNNReal (K_bdry * M)`. -/
theorem exists_boundary_shell_c1_holder_of_solvesNegLaplacianOn {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr0 : 0 < r) :
    ∃ K_bdry : ℝ, 0 < K_bdry ∧
      ∀ {M : ℝ}, 0 ≤ M →
        ∀ {u g : EuclideanSpace ℝ (Fin N) → ℝ},
          solvesNegLaplacianOn (puncturedBallOpens N 1) u g →
          ContinuousOn u (puncturedClosedBall N 1) →
          (∀ x ∈ Metric.sphere 0 1, u x = 0) →
          (∀ x ∈ puncturedClosedBall N 1, r / 2 < ‖x‖ → |u x| ≤ M) →
          (∀ x ∈ puncturedBall N 1, r / 2 < ‖x‖ → ‖∇ u x‖ ≤ M ∧ |g x| ≤ M) →
          HolderOnWith (Real.toNNReal (K_bdry * M)) (1 / 2 : ℝ≥0) (∇ u)
            (puncturedBall N 1 ∩ {x | r < ‖x‖}) := by
  obtain ⟨C, hC_pos, hholder⟩ := exists_holderOnWith_gradient_ball hN
  obtain ⟨χ, B_χ, hχ_cd, -, hχ_supp, hχ_one, hBχ, hχ_bdd⟩ :=
    exists_smooth_shell_cutoff (N := N) hr0
  let c_rhs : ℝ := 4 * B_χ + 1
  let K_bdry : ℝ := C * c_rhs + 1
  have hK_pos : 0 < K_bdry := by positivity
  refine ⟨K_bdry, hK_pos, fun {M} hM {u g} hsol hu_cont hu_bdry hu_bdd hgu_bdd ↦ ?_⟩
  let Ω₁ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hsupp_ball : (Ω₁ : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport χ ⊆
      (puncturedBallOpens N 1 : Set _) := fun x ⟨hx1, hx_ts⟩ ↦ by
    rw [coe_puncturedBallOpens, mem_puncturedBall_iff]
    have hx_lt1 : ‖x‖ < 1 := by simpa [Ω₁, Metric.mem_ball, dist_zero_right] using hx1
    have hgt : r / 2 < ‖x‖ := hχ_supp hx_ts
    exact ⟨hx_lt1, norm_ne_zero_iff.mp (by linarith)⟩
  have hsol_v := solvesNegLaplacianOn_cutoff_mul (Ω := Ω₁) (U := puncturedBallOpens N 1)
    hsol hχ_cd hsupp_ball
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ χ x * u x
  let g_v : EuclideanSpace ℝ (Fin N) → ℝ :=
    Set.indicator (puncturedBallOpens N 1 : Set _)
      (fun x ↦ χ x * g x - 2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x)
  have hu_c1 : ContDiffOn ℝ 1 u (puncturedBall N 1) := by
    rw [← coe_puncturedBallOpens N 1]
    exact ((solvesNegLaplacianOn_def (puncturedBallOpens N 1) u g).mp hsol).1
  have hv_cont : ContinuousOn v (Metric.closedBall 0 1) := by
    intro x hx_cl
    by_cases hxr : r / 2 < ‖x‖
    · have hx_pcb : x ∈ puncturedClosedBall N 1 :=
        mem_puncturedClosedBall_iff.mpr
          ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx_cl,
            norm_ne_zero_iff.mp (by linarith)⟩
      have hv_pcb : ContinuousWithinAt v (puncturedClosedBall N 1) x :=
        hχ_cd.continuous.continuousWithinAt.mul (hu_cont x hx_pcb)
      have hopen_ne : IsOpen ({y : EuclideanSpace ℝ (Fin N) | y ≠ 0}) :=
        isClosed_singleton.isOpen_compl
      have hnhds : puncturedClosedBall N 1 ∈ 𝓝[Metric.closedBall 0 1] x := by
        rw [mem_nhdsWithin]
        refine ⟨{y | y ≠ 0}, hopen_ne, (mem_puncturedClosedBall_iff.mp hx_pcb).2,
          fun y ⟨hy_ne, hy_cl⟩ ↦ ?_⟩
        exact mem_puncturedClosedBall_iff.mpr
          ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hy_cl, hy_ne⟩
      exact hv_pcb.mono_of_mem_nhdsWithin hnhds
    · have hnot : x ∉ tsupport χ := fun ht ↦ hxr (hχ_supp ht)
      have hev : v =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
        simp [v, hy]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hv_bdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, v x = 0 := fun x hx ↦ by
    simp [v, hu_bdry x hx]
  have hv_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      |v x| ≤ c_rhs * M ∧ ‖∇ v x‖ ≤ c_rhs * M ∧ |g_v x| ≤ c_rhs * M := fun x hx ↦ by
    obtain ⟨hχ0, hχ1, hχ2⟩ := hχ_bdd x (Metric.ball_subset_closedBall hx)
    by_cases hx_ts : x ∈ tsupport χ
    · have hgt : r / 2 < ‖x‖ := hχ_supp hx_ts
      have hx_pb : x ∈ puncturedBall N 1 :=
        mem_puncturedBall_iff.mpr
          ⟨by simpa [Metric.mem_ball, dist_zero_right] using hx, norm_ne_zero_iff.mp (by linarith)⟩
      have hx_pcb : x ∈ puncturedClosedBall N 1 :=
        puncturedBall_subset_puncturedClosedBall N 1 hx_pb
      have hu_b : |u x| ≤ M := hu_bdd x hx_pcb hgt
      obtain ⟨hgu_b, hgg_b⟩ := hgu_bdd x hx_pb hgt
      have hgrad_v : ‖∇ v x‖ ≤ 2 * B_χ * M := by
        rw [show v = fun y ↦ χ y * u y from rfl,
          gradient_cutoff_mul_of_mem_open (isOpen_puncturedBall N 1) hχ_cd hu_c1 hx_pb]
        refine (norm_add_le (u x • ∇ χ x) (χ x • ∇ u x)).trans ?_
        have h1 : ‖u x • ∇ χ x‖ ≤ B_χ * M := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |u x| * ‖∇ χ x‖ ≤ M * B_χ := mul_le_mul hu_b hχ1 (norm_nonneg _) hM
            _ = B_χ * M := mul_comm _ _
        have h2 : ‖χ x • ∇ u x‖ ≤ B_χ * M := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hχ0 hgu_b (norm_nonneg _) hBχ
        linarith
      have hgv_b : |g_v x| ≤ 4 * B_χ * M := by
        dsimp only [g_v]
        have hx_pb' : x ∈ (puncturedBallOpens N 1 : Set (EuclideanSpace ℝ (Fin N))) := by
          rw [coe_puncturedBallOpens]; exact hx_pb
        rw [Set.indicator_of_mem hx_pb']
        have h1 : |χ x * g x| ≤ B_χ * M := by
          rw [abs_mul]; exact mul_le_mul hχ0 hgg_b (abs_nonneg _) hBχ
        have h2 : |2 * ⟪∇ χ x, ∇ u x⟫_ℝ| ≤ 2 * (B_χ * M) := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hχ1 hgu_b (norm_nonneg _) hBχ)
        have h3 : |Δ χ x * u x| ≤ B_χ * M := by
          rw [abs_mul]; exact mul_le_mul hχ2 hu_b (abs_nonneg _) hBχ
        have htri : |χ x * g x - 2 * ⟪∇ χ x, ∇ u x⟫_ℝ - Δ χ x * u x| ≤
            |χ x * g x| + |2 * ⟪∇ χ x, ∇ u x⟫_ℝ| + |Δ χ x * u x| := by
          have ha := abs_sub (χ x * g x - 2 * ⟪∇ χ x, ∇ u x⟫_ℝ) (Δ χ x * u x)
          have hb := abs_sub (χ x * g x) (2 * ⟪∇ χ x, ∇ u x⟫_ℝ)
          linarith
        linarith
      have h1 : B_χ ≤ c_rhs := by dsimp only [c_rhs]; linarith
      have h2 : 2 * B_χ ≤ c_rhs := by dsimp only [c_rhs]; linarith
      have h3 : 4 * B_χ ≤ c_rhs := by dsimp only [c_rhs]; linarith
      refine ⟨?_, ?_, ?_⟩
      · calc |v x| = |χ x| * |u x| := abs_mul _ _
          _ ≤ B_χ * M := mul_le_mul hχ0 hu_b (abs_nonneg _) hBχ
          _ ≤ c_rhs * M := mul_le_mul_of_nonneg_right h1 hM
      · exact hgrad_v.trans (mul_le_mul_of_nonneg_right h2 hM)
      · exact hgv_b.trans (mul_le_mul_of_nonneg_right h3 hM)
    · have hevχ : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_ts
      have hev_v : v =ᶠ[𝓝 x] 0 := by
        filter_upwards [hevχ] with y hy; simp [v, hy]
      have hv0 : v x = 0 := hev_v.eq_of_nhds
      have hgv0 : ∇ v x = 0 := by
        have hfd : fderiv ℝ v x = 0 := by
          rw [hev_v.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
        simp [gradient, hfd]
      have hχ0 : χ x = 0 := hevχ.eq_of_nhds
      have hgχ0 : ∇ χ x = 0 := by
        have hfd : fderiv ℝ χ x = 0 := by
          rw [hevχ.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
        simp [gradient, hfd]
      have hΔχ0 : Δ χ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht ↦ hx_ts (TauCeti.tsupport_laplacian_subset χ ht)
      have hgv_zero : g_v x = 0 := by
        dsimp only [g_v]
        by_cases hx_pb : x ∈ (puncturedBallOpens N 1 : Set _)
        · rw [Set.indicator_of_mem hx_pb, hχ0, hgχ0, hΔχ0]
          simp
        · exact Set.indicator_of_notMem hx_pb _
      have hnon : 0 ≤ c_rhs * M := mul_nonneg (by dsimp only [c_rhs]; positivity) hM
      rw [hv0, hgv0, hgv_zero, abs_zero, norm_zero]
      exact ⟨hnon, hnon, hnon⟩
  have hC_hold := hholder (mul_nonneg (by dsimp only [c_rhs]; positivity) hM)
    hsol_v hv_cont hv_bdry hv_bdd
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg hK_pos.le hM)]
  have hx1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using (mem_puncturedBall_iff.mp hx.1).1
  have hy1 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using (mem_puncturedBall_iff.mp hy.1).1
  have hv_grad_eq : ∀ z ∈ puncturedBall N 1 ∩ {z | r < ‖z‖}, ∇ v z = ∇ u z := fun z hz ↦ by
    have hz_open : IsOpen (puncturedBall N 1 ∩ {w | r < ‖w‖}) :=
      (isOpen_puncturedBall N 1).inter (isOpen_lt continuous_const continuous_norm)
    have hev : v =ᶠ[𝓝 z] u := by
      filter_upwards [hz_open.mem_nhds hz] with w hw
      have hw_r : r ≤ ‖w‖ := hw.2.le
      have hw_1 : ‖w‖ ≤ 1 := (mem_puncturedBall_iff.mp hw.1).1.le
      rw [show v w = χ w * u w from rfl, hχ_one w hw_r hw_1, one_mul]
    exact hev.gradient_eq
  rw [← hv_grad_eq x hx, ← hv_grad_eq y hy]
  have hC_dist := hC_hold.dist_le hx1 hy1
  rw [Real.coe_toNNReal (C * (c_rhs * M)) (mul_nonneg hC_pos.le (mul_nonneg (by positivity) hM)),
    ← mul_assoc] at hC_dist
  refine hC_dist.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
  refine mul_le_mul_of_nonneg_right ?_ hM
  dsimp only [K_bdry]
  linarith

/-! ### 2. Arzelà–Ascoli Local Compactness & Weak Poisson Limit Stability -/

private lemma integrable_tsupport_prod {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_sub : K ⊆ U) (hK_cpt : IsCompact K)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : LocallyIntegrableOn F U volume)
    (hsupp : ∀ x ∉ K, F x = 0) :
    Integrable F volume := by
  have hint_K : IntegrableOn F K volume := hF.integrableOn_compact_subset hK_sub hK_cpt
  exact (integrableOn_iff_integrable_of_support_subset
    (fun x hx ↦ by_contra fun hnot ↦ hx (hsupp x hnot))).mp hint_K

private lemma integrable_inner_test_grad {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (η : 𝓓(Ω, ℝ)) {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiffOn ℝ 1 w Ω) :
    Integrable (fun x ↦ ⟪∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) x, ∇ w x⟫_ℝ) volume := by
  have hgrad_w : ContinuousOn (∇ w) Ω :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
      (hw.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hcont_in : ContinuousOn (fun x ↦ ⟪∇ (η : _ → ℝ) x, ∇ w x⟫_ℝ) Ω :=
    (((η.contDiff : ContDiff ℝ ∞ (η : _ → ℝ)).gradient_right (m := ∞)
      (by simp)).continuous.continuousOn).inner hgrad_w
  refine integrable_tsupport_prod η.tsupport_subset η.hasCompactSupport
    (hcont_in.locallyIntegrableOn Ω.isOpen.measurableSet) fun x hx ↦ ?_
  have hfd : fderiv ℝ (η : _ → ℝ) x = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  simp [gradient, hfd]

/-- **Weak Poisson limit stability under locally uniform `C¹` and uniform `C⁰` convergence.**
If `solvesNegLaplacianOn Ω (u m) (g m)`, `∇ (u m) → ∇ u` uniformly on every compact subset of `Ω`,
`u` is `C¹` on `Ω`, `g` is locally integrable on `Ω`, and `g m → g` uniformly on every compact
subset of `Ω`, then `solvesNegLaplacianOn Ω u g`. -/
theorem solvesNegLaplacianOn_of_tendstoUniformlyOn {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u_seq g_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {u g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsol : ∀ m, solvesNegLaplacianOn Ω (u_seq m) (g_seq m))
    (hu_c1 : ContDiffOn ℝ 1 u Ω)
    (hg_loc : LocallyIntegrableOn g Ω volume)
    (hgrad_unif : ∀ K ⊆ (Ω : Set _), IsCompact K →
      TendstoUniformlyOn (fun m ↦ ∇ (u_seq m)) (∇ u) atTop K)
    (hg_unif : ∀ K ⊆ (Ω : Set _), IsCompact K →
      TendstoUniformlyOn g_seq g atTop K) :
    solvesNegLaplacianOn Ω u g := by
  have hw : ContDiffOn ℝ 1 u Ω ∧ LocallyIntegrableOn g Ω volume := ⟨hu_c1, hg_loc⟩
  rw [solvesNegLaplacianOn_def]
  refine ⟨hw.1, hw.2, fun η ↦ ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin N)) := tsupport (η : EuclideanSpace ℝ (Fin N) → ℝ)
  have hK_cpt : IsCompact K := η.hasCompactSupport
  have hK_sub : K ⊆ (Ω : Set _) := η.tsupport_subset
  have hgrad_unif_K := hgrad_unif K hK_sub hK_cpt
  have hg_unif_K := hg_unif K hK_sub hK_cpt
  obtain ⟨M_η, hMη_nonneg, -, hη_grad_bdd⟩ :=
    (η.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le η.hasCompactSupport
  obtain ⟨N_η, hNη_nonneg, hη_val_bdd, -⟩ :=
    (η.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le η.hasCompactSupport
  let V_K : ℝ := (volume K).toReal + 1
  have hint_lhs : Tendsto (fun m ↦ ∫ x, ⟪∇ (η : _ → ℝ) x, ∇ (u_seq m) x⟫_ℝ) atTop
      (𝓝 (∫ x, ⟪∇ (η : _ → ℝ) x, ∇ u x⟫_ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (2 * (M_η + 1) * V_K)
    have hδ : 0 < δ := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hgrad_unif_K
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hgrad_unif_K δ hδ)
    refine ⟨M₀, fun m hm ↦ ?_⟩
    have hsol_m := (solvesNegLaplacianOn_def Ω (u_seq m) (g_seq m)).mp (hsol m)
    have hi1 := integrable_inner_test_grad η hsol_m.1
    have hi2 := integrable_inner_test_grad η hu_c1
    have hsub_int : (∫ x, ⟪∇ (η : _ → ℝ) x, ∇ (u_seq m) x⟫_ℝ) -
        (∫ x, ⟪∇ (η : _ → ℝ) x, ∇ u x⟫_ℝ) =
        ∫ x in K, ⟪∇ (η : _ → ℝ) x, ∇ (u_seq m) x - ∇ u x⟫_ℝ := by
      rw [← integral_sub hi1 hi2]
      simp_rw [← inner_sub_right]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have hfd : fderiv ℝ (η : _ → ℝ) x = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
        exact fderiv_const_apply (0 : ℝ)
      simp [gradient, hfd]
    rw [Real.dist_eq, hsub_int]
    have hset_le : ‖∫ x in K, ⟪∇ (η : _ → ℝ) x, ∇ (u_seq m) x - ∇ u x⟫_ℝ‖ ≤
        (M_η * δ) * (volume K).toReal := by
      refine norm_setIntegral_le_of_norm_le_const hK_cpt.measure_lt_top fun x hxK ↦ ?_
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hdiff : ‖∇ (u_seq m) x - ∇ u x‖ < δ := by
        simpa [dist_eq_norm, norm_sub_rev] using hM₀ m hm x hxK
      exact mul_le_mul (hη_grad_bdd x) hdiff.le (norm_nonneg _) hMη_nonneg
    rw [Real.norm_eq_abs] at hset_le
    have hfin : (M_η * δ) * (volume K).toReal < ε := by
      have h1 : (M_η * δ) * (volume K).toReal ≤ ((M_η + 1) * δ) * V_K := by
        gcongr <;> linarith
      have h2 : ((M_η + 1) * δ) * V_K = ε / 2 := by
        dsimp only [δ]
        have hM1 : M_η + 1 ≠ 0 := by linarith
        have hV1 : V_K ≠ 0 := by dsimp only [V_K]; positivity
        field_simp [hM1, hV1]
      linarith
    exact hset_le.trans_lt hfin
  have hint_rhs : Tendsto (fun m ↦ ∫ x, (η : _ → ℝ) x * g_seq m x) atTop
      (𝓝 (∫ x, (η : _ → ℝ) x * g x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (2 * (N_η + 1) * V_K)
    have hδ : 0 < δ := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hg_unif_K
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hg_unif_K δ hδ)
    refine ⟨M₀, fun m hm ↦ ?_⟩
    have hsol_m := (solvesNegLaplacianOn_def Ω (u_seq m) (g_seq m)).mp (hsol m)
    have hi1 : Integrable (fun x ↦ (η : _ → ℝ) x * g_seq m x) volume := by
      simpa only [smul_eq_mul] using η.integrable_smul hsol_m.2.1
    have hi2 : Integrable (fun x ↦ (η : _ → ℝ) x * g x) volume := by
      simpa only [smul_eq_mul] using η.integrable_smul hg_loc
    have hsub_int : (∫ x, (η : _ → ℝ) x * g_seq m x) - (∫ x, (η : _ → ℝ) x * g x) =
        ∫ x in K, (η : _ → ℝ) x * (g_seq m x - g x) := by
      rw [← integral_sub hi1 hi2]
      simp_rw [← mul_sub]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      simp [image_eq_zero_of_notMem_tsupport hx]
    rw [Real.dist_eq, hsub_int]
    have hset_le : ‖∫ x in K, (η : _ → ℝ) x * (g_seq m x - g x)‖ ≤
        (N_η * δ) * (volume K).toReal := by
      refine norm_setIntegral_le_of_norm_le_const hK_cpt.measure_lt_top fun x hxK ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hdiff : |g_seq m x - g x| < δ := by
        simpa [Real.dist_eq, abs_sub_comm] using hM₀ m hm x hxK
      exact mul_le_mul (hη_val_bdd x) hdiff.le (abs_nonneg _) hNη_nonneg
    rw [Real.norm_eq_abs] at hset_le
    have hfin : (N_η * δ) * (volume K).toReal < ε := by
      have h1 : (N_η * δ) * (volume K).toReal ≤ ((N_η + 1) * δ) * V_K := by
        gcongr <;> linarith
      have h2 : ((N_η + 1) * δ) * V_K = ε / 2 := by
        dsimp only [δ]
        have hN1 : N_η + 1 ≠ 0 := by linarith
        have hV1 : V_K ≠ 0 := by dsimp only [V_K]; positivity
        field_simp [hN1, hV1]
      linarith
    exact hset_le.trans_lt hfin
  have h_eq : (fun m ↦ ∫ x, ⟪∇ (η : _ → ℝ) x, ∇ (u_seq m) x⟫_ℝ) =
      (fun m ↦ ∫ x, (η : _ → ℝ) x * g_seq m x) :=
    funext fun m ↦ ((solvesNegLaplacianOn_def Ω (u_seq m) (g_seq m)).mp (hsol m)).2.2 η
  rw [h_eq] at hint_lhs
  exact tendsto_nhds_unique hint_lhs hint_rhs

/-- Arzelà–Ascoli subsequence extraction on a compact set for uniformly bounded `α`-Hölder
functions (`K → F`, where `F` is a proper normed additive group). -/
private lemma arzela_ascoli_subseq_of_compact_holder_gen {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [ProperSpace F]
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → F}
    {M : ℝ} (hf_cont : ∀ m, ContinuousOn (f m) K)
    (hf_bdd : ∀ m, ∀ x ∈ K, ‖f m x‖ ≤ M)
    {C_h : NNReal} {α : ℝ≥0} (hα : 0 < α) (hf_hold : ∀ m, HolderOnWith C_h α (f m) K) :
    ∃ (f_lim : EuclideanSpace ℝ (Fin N) → F) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn f_lim K ∧
      TendstoUniformlyOn (fun k ↦ f (φ k)) f_lim atTop K := by
  let seq_K : ℕ → K →ᵇ F := fun m ↦
    ⟨⟨fun x : K ↦ f m x.1, (hf_cont m).domRestrict⟩, 2 * M, fun x y ↦ by
      rw [dist_eq_norm]
      have hx : ‖f m x.1‖ ≤ M := hf_bdd m x.1 x.2
      have hy : ‖f m y.1‖ ≤ M := hf_bdd m y.1 y.2
      change ‖f m x.1 - f m y.1‖ ≤ 2 * M
      exact (norm_sub_le _ _).trans (by linarith)⟩
  let S_bnd : Set (K →ᵇ F) := Set.range seq_K
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hS_tb : TotallyBounded S_bnd := by
    refine (BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : F) M)
      (isCompact_closedBall _ _) S_bnd ?_ ?_).totallyBounded.subset subset_closure
    · rintro _ x ⟨m, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hf_bdd m x.1 x.2
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ (C_h : ℝ) * t ^ (α : ℝ))
        ?_ _ ?_
      · simpa [Real.zero_rpow (NNReal.coe_ne_zero.mpr hα.ne')] using
          ((Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr α.coe_nonneg)).tendsto.const_mul
            (C_h : ℝ))
      · rintro x y ⟨_, m, rfl⟩
        exact (hf_hold m).dist_le x.2 y.2
  have hS_cpt : IsCompact (closure S_bnd) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hS_tb.closure, isClosed_closure.isComplete⟩
  obtain ⟨g, -, φ, hφ_mono, hg_lim⟩ :=
    hS_cpt.tendsto_subseq (fun m ↦ subset_closure ⟨m, rfl⟩)
  classical
  let f_lim : EuclideanSpace ℝ (Fin N) → F := fun x ↦ if hx : x ∈ K then g ⟨x, hx⟩ else 0
  have hf_lim_cont : ContinuousOn f_lim K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.domRestrict f_lim = g := by
      ext x
      dsimp only [Set.domRestrict, f_lim]
      split_ifs with h
      · rfl
      · exact False.elim (h x.2)
    rw [heq]
    exact g.continuous
  refine ⟨f_lim, φ, hφ_mono, hf_lim_cont, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at hg_lim
  rw [Metric.tendstoUniformly_iff] at hg_lim
  filter_upwards [hg_lim ε hε] with k hk x hxK
  have hfx : f_lim x = g ⟨x, hxK⟩ := by
    dsimp only [f_lim]
    split_ifs
    rfl
  have h1 : dist (f_lim x) (f (φ k) x) = dist (g ⟨x, hxK⟩) (seq_K (φ k) ⟨x, hxK⟩) := by
    rw [hfx]; rfl
  rw [h1]
  exact hk ⟨x, hxK⟩

/-- `C¹` limit identification from locally uniform `C¹` convergence on an open set `U`. -/
lemma c1_of_tendstoUniformlyOn_ball {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf_c1 : ∀ n, ContDiffOn ℝ 1 (f n) U)
    (hV_cont : ContinuousOn V U)
    (hf_unif : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn f g atTop K)
    (hgrad_unif : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn (fun n ↦ ∇ (f n)) V atTop K) :
    ContDiffOn ℝ 1 g U ∧ ∀ x ∈ U, ∇ g x = V x := by
  have hg_fderiv : ∀ x ∈ U, HasFDerivAt g (toDual ℝ (EuclideanSpace ℝ (Fin N)) (V x)) x := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have hcl_sub : Metric.closedBall x (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    have hball_sub : Metric.ball x (r / 2) ⊆ U := Metric.ball_subset_closedBall.trans hcl_sub
    have hdual_unif : TendstoUniformlyOn
        (fun n y ↦ toDual ℝ (EuclideanSpace ℝ (Fin N)) (∇ (f n) y))
        (fun y ↦ toDual ℝ (EuclideanSpace ℝ (Fin N)) (V y)) atTop (Metric.ball x (r / 2)) := by
      have hsub := hgrad_unif (Metric.closedBall x (r / 2)) hcl_sub (isCompact_closedBall _ _)
      have hlip : UniformContinuous (toDual ℝ (EuclideanSpace ℝ (Fin N))) :=
        (toDual ℝ (EuclideanSpace ℝ (Fin N))).isometry.uniformContinuous
      exact (hlip.comp_tendstoUniformlyOn hsub).mono Metric.ball_subset_closedBall
    have hpt_lim : ∀ y ∈ Metric.ball x (r / 2), Tendsto (fun n ↦ f n y) atTop (𝓝 (g y)) :=
      fun y hy ↦ (hf_unif (Metric.closedBall x (r / 2)) hcl_sub
        (isCompact_closedBall _ _)).tendsto_at (Metric.ball_subset_closedBall hy)
    refine hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hdual_unif
      (fun n y hy ↦ ?_) hpt_lim (Metric.mem_ball_self (half_pos hr))
    rw [toDual_gradient]
    exact ((hf_c1 n).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hball_sub hy))
      |>.hasFDerivAt
  have hgrad_eq : ∀ x ∈ U, ∇ g x = V x := fun x hx ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hg_fderiv x hx)).gradient
  have hfderiv_cont : ContinuousOn (fderiv ℝ g) U := by
    have heq : Set.EqOn (fderiv ℝ g) (fun x ↦ toDual ℝ (EuclideanSpace ℝ (Fin N)) (V x)) U :=
      fun x hx ↦ (hg_fderiv x hx).fderiv
    exact ((toDual ℝ (EuclideanSpace ℝ (Fin N))).continuous.comp_continuousOn hV_cont).congr heq
  have hg_c1 : ContDiffOn ℝ 1 g U := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨fun x hx ↦ (hg_fderiv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), contDiffOn_zero.mpr hfderiv_cont⟩
  exact ⟨hg_c1, hgrad_eq⟩

/-! ### 3. Diagonal Extraction & Compactness on `K ⊆ U` -/

/-- Diagonal subsequence extraction along an exhaustion
`K_set : ℕ → Set (EuclideanSpace ℝ (Fin N))`. -/
lemma exists_diagonal_subseq_of_exhaustion {N : ℕ}
    (K_set : ℕ → Set (EuclideanSpace ℝ (Fin N)))
    {u_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hstep : ∀ k (φ_prev : ℕ → ℕ), StrictMono φ_prev →
      ∃ (u_k : EuclideanSpace ℝ (Fin N) → ℝ)
        (V_k : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (ψ : ℕ → ℕ), StrictMono ψ ∧
        TendstoUniformlyOn (fun j ↦ u_seq (φ_prev (ψ j))) u_k atTop (K_set k) ∧
        TendstoUniformlyOn (fun j ↦ ∇ (u_seq (φ_prev (ψ j)))) V_k atTop (K_set k)) :
    ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ)
      (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ∀ k, TendstoUniformlyOn (fun j ↦ u_seq (φ j)) u atTop (K_set k) ∧
        TendstoUniformlyOn (fun j ↦ ∇ (u_seq (φ j))) V atTop (K_set k) := by
  classical
  let Step : ℕ → Σ' (φ : ℕ → ℕ) (_hφ : StrictMono φ),
      (EuclideanSpace ℝ (Fin N) → ℝ) × (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :=
    Nat.rec
      ⟨id, strictMono_id, fun _ ↦ 0, fun _ ↦ 0⟩
      fun k prev ↦
        let h := hstep k prev.1 prev.2.1
        let u_k := Classical.choose h
        let h1 := Classical.choose_spec h
        let V_k := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let ψ := Classical.choose h2
        let h3 := Classical.choose_spec h2
        ⟨prev.1 ∘ ψ, prev.2.1.comp h3.1, u_k, V_k⟩
  have hStep_unif : ∀ k : ℕ,
      TendstoUniformlyOn (fun j ↦ u_seq ((Step (k + 1)).1 j)) (Step (k + 1)).2.2.1 atTop
        (K_set k) ∧
      TendstoUniformlyOn (fun j ↦ ∇ (u_seq ((Step (k + 1)).1 j))) (Step (k + 1)).2.2.2 atTop
        (K_set k) := fun k ↦ by
    dsimp only [Step]
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hstep k (Step k).1 (Step k).2.1)))).2
  have hStep_nest : ∀ k m, k ≤ m → ∃ ψ : ℕ → ℕ,
      (∀ n, n ≤ ψ n) ∧ (Step m).1 = (Step k).1 ∘ ψ := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact ⟨id, fun _ ↦ le_rfl, rfl⟩
    | succ m _ ih =>
      obtain ⟨ψ_m, hψ_m_le, hEq⟩ := ih
      let ψ_step := Classical.choose (Classical.choose_spec (Classical.choose_spec
        (hstep m (Step m).1 (Step m).2.1)))
      have hψ_step : StrictMono ψ_step :=
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (hstep m (Step m).1 (Step m).2.1)))).1
      refine ⟨ψ_m ∘ ψ_step, fun n ↦ (hψ_step.id_le n).trans (hψ_m_le (ψ_step n)), ?_⟩
      change (Step m).1 ∘ ψ_step = (Step k).1 ∘ (ψ_m ∘ ψ_step)
      rw [hEq]
      rfl
  let φ : ℕ → ℕ := fun k ↦ (Step (k + 1)).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    let ψ_step := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (hstep (k + 1) (Step (k + 1)).1 (Step (k + 1)).2.1)))
    have hψ_step : StrictMono ψ_step :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hstep (k + 1) (Step (k + 1)).1 (Step (k + 1)).2.1)))).1
    have h1 : k < ψ_step (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hψ_step.id_le (k + 1))
    exact (Step (k + 1)).2.1 h1
  have h_diag_tail : ∀ k : ℕ, ∃ (g : ℕ → ℕ),
      (∀ j ≥ k, j ≤ g j) ∧ ∀ j ≥ k, φ j = (Step (k + 1)).1 (g j) := by
    intro k
    have hex : ∀ j : ℕ, ∃ m : ℕ, (k ≤ j → j ≤ m ∧ φ j = (Step (k + 1)).1 m) := fun j ↦ by
      by_cases hkj : k ≤ j
      · obtain ⟨ψ, hψ_le, hEq⟩ := hStep_nest (k + 1) (j + 1) (Nat.add_le_add_right hkj 1)
        refine ⟨ψ j, fun _ ↦ ⟨hψ_le j, ?_⟩⟩
        change (Step (j + 1)).1 j = _
        rw [hEq]
        rfl
      · exact ⟨0, fun h ↦ absurd h hkj⟩
    choose g hg using hex
    exact ⟨g, fun j hj ↦ (hg j hj).1, fun j hj ↦ (hg j hj).2⟩
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    if hx : ∃ k, x ∈ K_set k then (Step (Nat.find hx + 1)).2.2.1 x else 0
  let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
    if hx : ∃ k, x ∈ K_set k then (Step (Nat.find hx + 1)).2.2.2 x else 0
  have h_agree : ∀ k (x : EuclideanSpace ℝ (Fin N)), x ∈ K_set k →
      (Step (k + 1)).2.2.1 x = u x ∧ (Step (k + 1)).2.2.2 x = V x := by
    intro k x hxk
    have hex : ∃ m, x ∈ K_set m := ⟨k, hxk⟩
    let k₀ := Nat.find hex
    have hk₀_mem : x ∈ K_set k₀ := Nat.find_spec hex
    have hu_eq : u x = (Step (k₀ + 1)).2.2.1 x := by
      dsimp only [u]; split_ifs; rfl
    have hV_eq : V x = (Step (k₀ + 1)).2.2.2 x := by
      dsimp only [V]; split_ifs; rfl
    rw [hu_eq, hV_eq]
    obtain ⟨g, hg_ge, hg_eq⟩ := h_diag_tail k₀
    have hg_tend : Tendsto g atTop atTop :=
      tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨k₀, hg_ge⟩) tendsto_id
    obtain ⟨g', hg'_ge, hg'_eq⟩ := h_diag_tail k
    have hg'_tend : Tendsto g' atTop atTop :=
      tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨k, hg'_ge⟩) tendsto_id
    have hlim_k : Tendsto (fun j ↦ u_seq (φ j) x) atTop (𝓝 ((Step (k + 1)).2.2.1 x)) := by
      have h1 := ((hStep_unif k).1.tendsto_at hxk).comp hg'_tend
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop k] with j hj
      rw [Function.comp_apply, ← hg'_eq j hj]
    have hlim_k₀ : Tendsto (fun j ↦ u_seq (φ j) x) atTop (𝓝 ((Step (k₀ + 1)).2.2.1 x)) := by
      have h1 := ((hStep_unif k₀).1.tendsto_at hk₀_mem).comp hg_tend
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop k₀] with j hj
      rw [Function.comp_apply, ← hg_eq j hj]
    have hlim_Vk : Tendsto (fun j ↦ ∇ (u_seq (φ j)) x) atTop (𝓝 ((Step (k + 1)).2.2.2 x)) := by
      have h1 := ((hStep_unif k).2.tendsto_at hxk).comp hg'_tend
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop k] with j hj
      rw [Function.comp_apply, ← hg'_eq j hj]
    have hlim_Vk₀ : Tendsto (fun j ↦ ∇ (u_seq (φ j)) x) atTop (𝓝 ((Step (k₀ + 1)).2.2.2 x)) := by
      have h1 := ((hStep_unif k₀).2.tendsto_at hk₀_mem).comp hg_tend
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop k₀] with j hj
      rw [Function.comp_apply, ← hg_eq j hj]
    exact ⟨tendsto_nhds_unique hlim_k hlim_k₀, tendsto_nhds_unique hlim_Vk hlim_Vk₀⟩
  refine ⟨u, V, φ, hφ_mono, fun k ↦ ?_⟩
  obtain ⟨g, hg_ge, hg_eq⟩ := h_diag_tail k
  have hg_tend : Tendsto g atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨k, hg_ge⟩) tendsto_id
  constructor
  · have h_unif := ((hStep_unif k).1.tendstoUniformlyOnFilter.mono_left hg_tend).tendstoUniformlyOn
    have h_congr : TendstoUniformlyOn (fun j ↦ u_seq (φ j))
        (Step (k + 1)).2.2.1 atTop (K_set k) := by
      rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢
      intro ε hε
      filter_upwards [h_unif ε hε, eventually_ge_atTop k] with j hj hjk x hx
      rw [hg_eq j hjk]
      exact hj x hx
    exact h_congr.congr_right fun x hx ↦ (h_agree k x hx).1
  · have h_unif := ((hStep_unif k).2.tendstoUniformlyOnFilter.mono_left hg_tend).tendstoUniformlyOn
    have h_congr : TendstoUniformlyOn (fun j ↦ ∇ (u_seq (φ j)))
        (Step (k + 1)).2.2.2 atTop (K_set k) := by
      rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢
      intro ε hε
      filter_upwards [h_unif ε hε, eventually_ge_atTop k] with j hj hjk x hx
      rw [hg_eq j hjk]
      exact hj x hx
    exact h_congr.congr_right fun x hx ↦ (h_agree k x hx).2

private lemma tendstoUniformlyOn_union_pair {α β : Type*} [PseudoMetricSpace β]
    {F : ℕ → α → β} {f : α → β} {s₁ s₂ : Set α}
    (h₁ : TendstoUniformlyOn F f atTop s₁) (h₂ : TendstoUniformlyOn F f atTop s₂) :
    TendstoUniformlyOn F f atTop (s₁ ∪ s₂) := by
  rw [Metric.tendstoUniformlyOn_iff] at h₁ h₂ ⊢
  intro ε hε
  filter_upwards [h₁ ε hε, h₂ ε hε] with k hk₁ hk₂ x hx
  rcases hx with hx₁ | hx₂
  · exact hk₁ x hx₁
  · exact hk₂ x hx₂

private lemma subseq_extract_finset_union {N : ℕ} {ι : Type*}
    (s : Finset ι) (S : ι → Set (EuclideanSpace ℝ (Fin N)))
    {f_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {V_seq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hsingle : ∀ i ∈ s, ∀ (φ_prev : ℕ → ℕ), StrictMono φ_prev →
      ∃ (f_i : EuclideanSpace ℝ (Fin N) → ℝ)
        (V_i : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (ψ : ℕ → ℕ), StrictMono ψ ∧
        TendstoUniformlyOn (fun k ↦ f_seq (φ_prev (ψ k))) f_i atTop (S i) ∧
        TendstoUniformlyOn (fun k ↦ V_seq (φ_prev (ψ k))) V_i atTop (S i))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_sub : K ⊆ ⋃ i ∈ s, S i) :
    ∃ (f_lim : EuclideanSpace ℝ (Fin N) → ℝ)
      (V_lim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (ψ : ℕ → ℕ), StrictMono ψ ∧
      TendstoUniformlyOn (fun k ↦ f_seq (ψ k)) f_lim atTop K ∧
      TendstoUniformlyOn (fun k ↦ V_seq (ψ k)) V_lim atTop K := by
  classical
  have hind : ∀ t : Finset ι, (∀ i ∈ t, ∀ (φ_prev : ℕ → ℕ), StrictMono φ_prev →
      ∃ (f_i : EuclideanSpace ℝ (Fin N) → ℝ)
        (V_i : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (ψ : ℕ → ℕ), StrictMono ψ ∧
        TendstoUniformlyOn (fun k ↦ f_seq (φ_prev (ψ k))) f_i atTop (S i) ∧
        TendstoUniformlyOn (fun k ↦ V_seq (φ_prev (ψ k))) V_i atTop (S i)) →
      ∃ (f_t : EuclideanSpace ℝ (Fin N) → ℝ)
        (V_t : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (ψ_t : ℕ → ℕ), StrictMono ψ_t ∧
        TendstoUniformlyOn (fun k ↦ f_seq (ψ_t k)) f_t atTop (⋃ i ∈ t, S i) ∧
        TendstoUniformlyOn (fun k ↦ V_seq (ψ_t k)) V_t atTop (⋃ i ∈ t, S i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, 0, id, strictMono_id, ?_, ?_⟩ <;> simp [tendstoUniformlyOn_empty]
    | insert a t ha ih =>
      intro ht
      obtain ⟨f_t, V_t, ψ_t, hψ_t, hf_t, hV_t⟩ :=
        ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      obtain ⟨f_a, V_a, ψ_a, hψ_a, hf_a, hV_a⟩ :=
        ht a (Finset.mem_insert_self a t) ψ_t hψ_t
      have hψ_at : StrictMono (ψ_t ∘ ψ_a) := hψ_t.comp hψ_a
      have hf_t' : TendstoUniformlyOn (fun k ↦ f_seq ((ψ_t ∘ ψ_a) k)) f_t atTop (⋃ i ∈ t, S i) :=
        (hf_t.tendstoUniformlyOnFilter.mono_left hψ_a.tendsto_atTop).tendstoUniformlyOn
      have hV_t' : TendstoUniformlyOn (fun k ↦ V_seq ((ψ_t ∘ ψ_a) k)) V_t atTop (⋃ i ∈ t, S i) :=
        (hV_t.tendstoUniformlyOnFilter.mono_left hψ_a.tendsto_atTop).tendstoUniformlyOn
      let f_ins : EuclideanSpace ℝ (Fin N) → ℝ :=
        fun x ↦ if x ∈ S a then f_a x else f_t x
      let V_ins : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
        fun x ↦ if x ∈ S a then V_a x else V_t x
      have hf_eq : Set.EqOn f_a f_ins (S a) := fun x hx ↦ by
        dsimp only [f_ins]; split_ifs; rfl
      have hV_eq : Set.EqOn V_a V_ins (S a) := fun x hx ↦ by
        dsimp only [V_ins]; split_ifs; rfl
      have hf_eq_t : Set.EqOn f_t f_ins (⋃ i ∈ t, S i) := fun x hx ↦ by
        dsimp only [f_ins]
        split_ifs with hxa
        · exact tendsto_nhds_unique (hf_t'.tendsto_at hx) (hf_a.tendsto_at hxa)
        · rfl
      have hV_eq_t : Set.EqOn V_t V_ins (⋃ i ∈ t, S i) := fun x hx ↦ by
        dsimp only [V_ins]
        split_ifs with hxa
        · exact tendsto_nhds_unique (hV_t'.tendsto_at hx) (hV_a.tendsto_at hxa)
        · rfl
      refine ⟨f_ins, V_ins, ψ_t ∘ ψ_a, hψ_at, ?_, ?_⟩
      · rw [Finset.set_biUnion_insert]
        exact tendstoUniformlyOn_union_pair (hf_a.congr_right hf_eq) (hf_t'.congr_right hf_eq_t)
      · rw [Finset.set_biUnion_insert]
        exact tendstoUniformlyOn_union_pair (hV_a.congr_right hV_eq) (hV_t'.congr_right hV_eq_t)
  obtain ⟨f_lim, V_lim, ψ, hψ, hf, hV⟩ := hind s hsingle
  exact ⟨f_lim, V_lim, ψ, hψ, hf.mono hK_sub, hV.mono hK_sub⟩

/-- Compact `C¹` subsequence extraction on a compact set `K ⊆ U` for uniformly bounded
weak Poisson solutions. -/
lemma shell_holder_and_c0_on_compact {N : ℕ} (hN : 1 ≤ N)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_cpt : IsCompact K)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U) (hKU : K ⊆ U)
    {u_seq g_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hsol : ∀ m, solvesNegLaplacianOn ⟨U, hU_open⟩ (u_seq m) (g_seq m))
    {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ m, ∀ x ∈ U, |u_seq m x| ≤ M ∧ ‖∇ (u_seq m) x‖ ≤ M ∧ |g_seq m x| ≤ M) :
    ∃ (u_lim : EuclideanSpace ℝ (Fin N) → ℝ)
      (V_lim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (ψ : ℕ → ℕ), StrictMono ψ ∧
      TendstoUniformlyOn (fun k ↦ u_seq (ψ k)) u_lim atTop K ∧
      TendstoUniformlyOn (fun k ↦ ∇ (u_seq (ψ k))) V_lim atTop K := by
  have hball_cover : ∃ s : Finset (EuclideanSpace ℝ (Fin N) × ℝ),
      (∀ p ∈ s, 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ U) ∧
      K ⊆ ⋃ p ∈ s, Metric.closedBall p.1 (p.2 / 3) := by
    have hex : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U := fun x hx ↦
      Metric.isOpen_iff.mp hU_open x (hKU hx)
    choose rad hrad_pos hrad_sub using hex
    classical
    let r0 : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if hx : x ∈ K then rad x hx else 1
    have hr0_pos : ∀ x ∈ K, 0 < r0 x := fun x hx ↦ by
      dsimp only [r0]
      split_ifs
      exact hrad_pos x hx
    obtain ⟨t, ht_K, ht_fin, ht_sub⟩ := hK_cpt.elim_finite_subcover_image
      (fun x (_hx : x ∈ K) ↦ (Metric.isOpen_ball : IsOpen (Metric.ball x (r0 x / 3))))
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self (div_pos (hr0_pos x hx) (by norm_num))))
    refine ⟨ht_fin.toFinset.image (fun x ↦ (x, r0 x)), ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.mp hp
      have hxK : x ∈ K := ht_K (ht_fin.mem_toFinset.mp hxt)
      refine ⟨hr0_pos x hxK, ?_⟩
      have heq : r0 x = rad x hxK := by
        dsimp only [r0]; split_ifs; rfl
      rw [heq]; exact hrad_sub x hxK
    · intro y hy
      obtain ⟨x, hxt, hy_ball⟩ := mem_iUnion₂.mp (ht_sub hy)
      exact mem_iUnion₂.mpr ⟨(x, r0 x),
        Finset.mem_image.mpr ⟨x, ht_fin.mem_toFinset.mpr hxt, rfl⟩,
        Metric.ball_subset_closedBall hy_ball⟩
  obtain ⟨s, hs_props, hs_cov⟩ := hball_cover
  refine subseq_extract_finset_union (f_seq := u_seq) (V_seq := fun m ↦ ∇ (u_seq m))
    s (fun p ↦ Metric.closedBall p.1 (p.2 / 3)) (fun p hp φ_prev _ ↦ ?_) hs_cov
  obtain ⟨hp_pos, hp_sub⟩ := hs_props p hp
  have hp_half_sub : Metric.closedBall p.1 (p.2 / 3) ⊆ Metric.ball p.1 (p.2 / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  have hp_ball_sub : Metric.ball p.1 (p.2 / 2) ⊆ U :=
    (Metric.ball_subset_ball (by linarith)).trans hp_sub
  obtain ⟨K_int, -, h_int⟩ := exists_ball_c1_holder_of_solvesNegLaplacianOn hN hp_pos
  have hu_lip : ∀ m, HolderOnWith (Real.toNNReal (M + 1)) (1 : ℝ≥0)
      (u_seq (φ_prev m)) (Metric.closedBall p.1 (p.2 / 3)) := fun m ↦ by
    have hsol_m := (solvesNegLaplacianOn_def ⟨U, hU_open⟩ (u_seq (φ_prev m))
      (g_seq (φ_prev m))).mp (hsol (φ_prev m))
    have hgrad_m : ∀ x ∈ Metric.ball p.1 (p.2 / 2), ‖fderiv ℝ (u_seq (φ_prev m)) x‖ ≤ M := by
      intro x hx
      rw [← LinearIsometryEquiv.norm_map (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm]
      exact (hbdd (φ_prev m) x (hp_ball_sub hx)).2.1
    have hdiff_m : DifferentiableOn ℝ (u_seq (φ_prev m)) (Metric.ball p.1 (p.2 / 2)) :=
      (hsol_m.1.mono hp_sub).differentiableOn one_ne_zero |>.mono
        (Metric.ball_subset_ball (by linarith))
    have hlip := (convex_ball p.1 (p.2 / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ hdiff_m.differentiableAt (Metric.isOpen_ball.mem_nhds hx))
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hgrad_m x hx).trans (by linarith [Real.le_coe_toNNReal (M + 1)]))
    exact hlip.holderOnWith.mono hp_half_sub
  have hu_cont : ∀ m, ContinuousOn (u_seq (φ_prev m)) (Metric.closedBall p.1 (p.2 / 3)) := fun m ↦
    (((solvesNegLaplacianOn_def ⟨U, hU_open⟩ (u_seq (φ_prev m))
      (g_seq (φ_prev m))).mp (hsol (φ_prev m))).1.continuousOn).mono
      (hp_half_sub.trans hp_ball_sub)
  have hu_bdd : ∀ m, ∀ x ∈ Metric.closedBall p.1 (p.2 / 3), ‖u_seq (φ_prev m) x‖ ≤ M :=
    fun m x hx ↦ by
      simpa only [Real.norm_eq_abs] using (hbdd (φ_prev m) x (hp_ball_sub (hp_half_sub hx))).1
  obtain ⟨u_p, ψ₁, hψ₁, -, hu_p⟩ := arzela_ascoli_subseq_of_compact_holder_gen
    (isCompact_closedBall _ _) hu_cont hu_bdd zero_lt_one hu_lip
  have hgrad_hold : ∀ m, HolderOnWith (Real.toNNReal (K_int * M)) (1 / 2 : ℝ≥0)
      (∇ (u_seq (φ_prev (ψ₁ m)))) (Metric.closedBall p.1 (p.2 / 3)) := fun m ↦ by
    have hsol_m : solvesNegLaplacianOn ⟨Metric.ball p.1 p.2, Metric.isOpen_ball⟩
        (u_seq (φ_prev (ψ₁ m))) (g_seq (φ_prev (ψ₁ m))) :=
      solvesNegLaplacianOn_mono (hsol (φ_prev (ψ₁ m))) hp_sub
    have hbdd_m : ∀ x ∈ Metric.ball p.1 p.2,
        |u_seq (φ_prev (ψ₁ m)) x| ≤ M ∧ ‖∇ (u_seq (φ_prev (ψ₁ m))) x‖ ≤ M ∧
          |g_seq (φ_prev (ψ₁ m)) x| ≤ M := fun x hx ↦ hbdd _ x (hp_sub hx)
    exact (h_int hM hsol_m hbdd_m).mono hp_half_sub
  have hgrad_cont : ∀ m, ContinuousOn (∇ (u_seq (φ_prev (ψ₁ m))))
      (Metric.closedBall p.1 (p.2 / 3)) := fun m ↦
    ((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
      ((((solvesNegLaplacianOn_def ⟨U, hU_open⟩ (u_seq (φ_prev (ψ₁ m)))
        (g_seq (φ_prev (ψ₁ m)))).mp (hsol (φ_prev (ψ₁ m)))).1).continuousOn_fderiv_of_isOpen
        hU_open le_rfl)).mono (hp_half_sub.trans hp_ball_sub)
  have hgrad_bdd : ∀ m, ∀ x ∈ Metric.closedBall p.1 (p.2 / 3),
      ‖∇ (u_seq (φ_prev (ψ₁ m))) x‖ ≤ M :=
    fun m x hx ↦ (hbdd (φ_prev (ψ₁ m)) x (hp_ball_sub (hp_half_sub hx))).2.1
  obtain ⟨V_p, ψ₂, hψ₂, -, hV_p⟩ := arzela_ascoli_subseq_of_compact_holder_gen
    (isCompact_closedBall _ _) hgrad_cont hgrad_bdd (by norm_num : (0 : ℝ≥0) < 1 / 2) hgrad_hold
  refine ⟨u_p, V_p, ψ₁ ∘ ψ₂, hψ₁.comp hψ₂,
    (hu_p.tendstoUniformlyOnFilter.mono_left hψ₂.tendsto_atTop).tendstoUniformlyOn, hV_p⟩

lemma puncturedBall_shell_compact {N : ℕ} {a b : ℝ} :
    IsCompact {x : EuclideanSpace ℝ (Fin N) | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 b) ?_ fun x hx ↦ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · simpa [Metric.mem_closedBall, dist_zero_right] using hx.2

lemma rpow_le_max_one_of_Icc {a r b α : ℝ} (ha : 0 < a) (har : a ≤ r) (hrb : r ≤ b) :
    r ^ α ≤ max (a ^ α) (b ^ α) := by
  rcases le_total 0 α with hα | hα
  · exact (Real.rpow_le_rpow (ha.trans_le har).le hrb hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha har hα).trans (le_max_left _ _)

end Papers.arxiv_2503_09818
