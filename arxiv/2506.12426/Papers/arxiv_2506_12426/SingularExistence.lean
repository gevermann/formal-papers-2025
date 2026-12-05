module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Ghergu, Nikos I. Kavallaris,
   Yasuhito Miyamoto, "The Gierer-Meinhardt system in the entire space with non-local
   proliferation rates", arXiv:2506.12426, https://arxiv.org/abs/2506.12426, DOI:
   https://doi.org/10.1016/j.jde.2025.113559. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12426.Defs

import PaperLib.Analysis.EllipticPDE.BoundarySchauder
import PaperLib.Analysis.EllipticPDE.SemilinearDirichlet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2506_12426.SingularComparison
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Existence, Uniqueness, and Asymptotic Profile for the Singular Elliptic Equation

This module proves global existence, uniqueness, and two-sided asymptotic comparability for positive
classical solutions of the auxiliary singular elliptic problem
$$-\Delta w + \mu w = \frac{K(x)}{w^s}, \quad w > 0 \text{ in } \mathbb{R}^N, \qquad
  w(x) \to 0 \text{ as } \|x\| \to \infty$$
from Section 3.2 of `arXiv:2506.12426v1` (`GM_Nonlocal.tex`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.12426».existsUnique_isSingularEllipticSolution`: existence, uniqueness, and
  global asymptotic profile $w(x) \simeq (1 + \|x\|)^{-a/(1+s)} e^{-b\|x\|/(1+s)}$ when
  $a, b \ge 0$ and $a + b > 0$.

## Source correspondence

* Section 3.2, `\label{exi}`, `\eqref{mmu}`, `\eqref{asm}`:
  `existsUnique_isSingularEllipticSolution`.

## Formalization notes

* In Section 3.2 (`\label{exi}`), the hypothesis $a, b \ge 0$ permits $(a, b) = (0, 0)$, where
  $K(x) \simeq 1$ and positive solutions cannot vanish at infinity
  (`Papers.«arxiv-2506.12426».not_exists_isSingularEllipticSolution_const_one`). Adding
  $0 < a + b$ ensures $\Psi_{a/(1+s),\,b/(1+s)}(x) \to 0$ as $\|x\| \to \infty$, yielding global
  existence, uniqueness, and cocompact decay (`existsUnique_isSingularEllipticSolution`). Every
  invocation in `arXiv:2506.12426v1` satisfies $0 < a + b$.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12426

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti TauCeti.PDE
open scoped ContDiff NNReal ENNReal Gradient Topology

/-! ### 1. Monotone-Lipschitz shifted nonlinearity and ball solvability -/

private lemma hasDerivAt_shiftedSingular {s Kx M t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ Kx * r ^ (-s) + M * r) (M - s * Kx * t ^ (-s - 1)) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ Kx * r ^ (-s)) (Kx * (-s * t ^ (-s - 1))) t := by
    simpa using (Real.hasDerivAt_rpow_const (x := t) (p := -s) (Or.inl ht.ne')).const_mul Kx
  have h2 : HasDerivAt (fun r : ℝ ↦ M * r) (M * 1) t := (hasDerivAt_id t).const_mul M
  refine (h1.add h2).congr_deriv ?_
  ring

private lemma shiftedSingular_deriv_bounds {s Kx K_sup m_L t : ℝ}
    (hs : 0 ≤ s) (hKx_nn : 0 ≤ Kx) (hKx_le : Kx ≤ K_sup)
    (hm_pos : 0 < m_L) (ht : m_L ≤ t) :
    let M : ℝ := s * K_sup * m_L ^ (-s - 1)
    0 ≤ M - s * Kx * t ^ (-s - 1) ∧ M - s * Kx * t ^ (-s - 1) ≤ M := by
  intro M
  have hrpow_le : t ^ (-s - 1) ≤ m_L ^ (-s - 1) :=
    Real.rpow_le_rpow_of_nonpos hm_pos ht (by linarith)
  have hterm_nn : 0 ≤ s * Kx * t ^ (-s - 1) := by
    have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht
    positivity
  have hterm_le : s * Kx * t ^ (-s - 1) ≤ M := by
    dsimp only [M]
    calc
      s * Kx * t ^ (-s - 1) ≤ s * Kx * m_L ^ (-s - 1) :=
        mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hs hKx_nn)
      _ ≤ s * K_sup * m_L ^ (-s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKx_le hs)
          (Real.rpow_nonneg hm_pos.le _)
  exact ⟨by linarith, by linarith⟩

private lemma shiftedSingular_mono_and_lip {s Kx K_sup m_L t₁ t₂ : ℝ}
    (hs : 0 ≤ s) (hKx_nn : 0 ≤ Kx) (hKx_le : Kx ≤ K_sup)
    (hm_pos : 0 < m_L) (ht₁ : m_L ≤ t₁) (ht₂ : m_L ≤ t₂) :
    let M : ℝ := s * K_sup * m_L ^ (-s - 1)
    let g : ℝ → ℝ := fun r ↦ Kx * r ^ (-s) + M * r
    (t₁ ≤ t₂ → g t₁ ≤ g t₂) ∧ |g t₁ - g t₂| ≤ M * |t₁ - t₂| := by
  intro M g
  have hK_sup_nn : 0 ≤ K_sup := hKx_nn.trans hKx_le
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hg_cont : ContinuousOn g (Ici m_L) := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hm_pos hr
    exact (hasDerivAt_shiftedSingular hr_pos).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Ici m_L)) := fun r hr ↦ by
    rw [interior_Ici] at hr
    exact (hasDerivAt_shiftedSingular (hm_pos.trans hr)).differentiableAt.differentiableWithinAt
  constructor
  · intro hle
    refine monotoneOn_of_deriv_nonneg (convex_Ici m_L) hg_cont hg_diff (fun r hr ↦ ?_) ht₁ ht₂ hle
    rw [interior_Ici] at hr
    have hr_pos : 0 < r := hm_pos.trans hr
    rw [(hasDerivAt_shiftedSingular hr_pos).deriv]
    exact (shiftedSingular_deriv_bounds hs hKx_nn hKx_le hm_pos hr.le).1
  · have hlip : LipschitzOnWith M.toNNReal g (Ici m_L) := by
      refine (convex_Ici m_L).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun r hr ↦ (hasDerivAt_shiftedSingular
          (lt_of_lt_of_le hm_pos hr)).hasDerivWithinAt) fun r hr ↦ ?_
      obtain ⟨hd_nn, hd_le⟩ := shiftedSingular_deriv_bounds hs hKx_nn hKx_le hm_pos hr
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg hd_nn, Real.coe_toNNReal M hM_nn]
      exact hd_le
    simpa [Real.dist_eq, Real.coe_toNNReal M hM_nn] using hlip.dist_le_mul t₁ ht₁ t₂ ht₂

private lemma min_le_rpow_interp {P Q d γ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hd : 0 ≤ d)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    min P (Q * d) ≤ P ^ (1 - γ) * Q ^ γ * d ^ γ := by
  have h1γ_pos : 0 < 1 - γ := by linarith
  by_cases hP0 : P = 0
  · subst hP0
    rw [Real.zero_rpow h1γ_pos.ne', zero_mul, zero_mul]
    exact min_le_left 0 (Q * d)
  have hP_pos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
  by_cases hQd0 : Q * d = 0
  · rw [hQd0, min_eq_right hP]
    positivity
  have hQd_pos : 0 < Q * d := lt_of_le_of_ne (mul_nonneg hQ hd) (Ne.symm hQd0)
  have hmin_pos : 0 < min P (Q * d) := lt_min hP_pos hQd_pos
  calc
    min P (Q * d)
      = (min P (Q * d)) ^ (1 - γ) * (min P (Q * d)) ^ γ := by
        rw [← Real.rpow_add hmin_pos, sub_add_cancel, Real.rpow_one]
    _ ≤ P ^ (1 - γ) * (Q * d) ^ γ :=
        mul_le_mul (Real.rpow_le_rpow hmin_pos.le (min_le_left _ _) h1γ_pos.le)
          (Real.rpow_le_rpow hmin_pos.le (min_le_right _ _) hγ0.le)
          (by positivity) (by positivity)
    _ = P ^ (1 - γ) * Q ^ γ * d ^ γ := by
        rw [Real.mul_rpow hQ hd, mul_assoc]

private lemma exists_smooth_c2alpha_bounds_closedBall {N : ℕ} {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ ⊤ φ) {L : ℝ} (hL : 0 < L) :
    ∃ Mφ : ℝ, 0 ≤ Mφ ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) L,
        |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Mφ) ∧
      HolderOnWith Mφ.toNNReal γ (iteratedFDeriv ℝ 2 φ) (ball 0 L) := by
  have _hL : 0 ≤ L := hL.le
  have hφ_cd2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ_cd3 : ContDiff ℝ 3 φ := hφ.of_le (by simp)
  let cB : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 L
  have hcB_cpt : IsCompact cB := isCompact_closedBall 0 L
  obtain ⟨B₀, hB₀⟩ := hcB_cpt.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := hcB_cpt.exists_bound_of_continuousOn
    (hφ_cd3.continuous_fderiv (by decide)).continuousOn
  obtain ⟨B₂, hB₂⟩ := hcB_cpt.exists_bound_of_continuousOn
    (hφ_cd2.continuous_iteratedFDeriv le_rfl).continuousOn
  have hf2_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 φ) :=
    hφ_cd3.iteratedFDeriv_right (m := 1) (i := 2) (by decide)
  obtain ⟨B₃, hB₃⟩ := hcB_cpt.exists_bound_of_continuousOn
    (hf2_cd.continuous_fderiv one_ne_zero).continuousOn
  set K₃ : ℝ := max B₃ 0
  have hK₃_nn : 0 ≤ K₃ := le_max_right B₃ 0
  have hlip : LipschitzOnWith K₃.toNNReal (iteratedFDeriv ℝ 2 φ) cB := by
    refine (convex_closedBall 0 L).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hf2_cd.differentiable one_ne_zero x) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K₃ hK₃_nn]
    exact (hB₃ x hx).trans (le_max_left B₃ 0)
  have h1γ_nn : 0 ≤ 1 - (γ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hγ1)
  set K_hol : ℝ := K₃ * (2 * L) ^ (1 - (γ : ℝ))
  have hK_hol_nn : 0 ≤ K_hol := by positivity
  set Mφ : ℝ := max (max (max B₀ B₁) (max B₂ 0)) K_hol
  have hMφ_nn : 0 ≤ Mφ := le_trans hK_hol_nn (le_max_right _ _)
  refine ⟨Mφ, hMφ_nn, fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · have hxcb : x ∈ cB := ball_subset_closedBall hx
    refine ⟨?_, ?_, ?_⟩
    · rw [← Real.norm_eq_abs]
      exact (hB₀ x hxcb).trans
        (((le_max_left B₀ B₁).trans (le_max_left _ _)).trans (le_max_left _ _))
    · exact (hB₁ x hxcb).trans
        (((le_max_right B₀ B₁).trans (le_max_left _ _)).trans (le_max_left _ _))
    · exact (hB₂ x hxcb).trans
        (((le_max_left B₂ 0).trans (le_max_right _ _)).trans (le_max_left _ _))
  · rw [Real.coe_toNNReal Mφ hMφ_nn]
    have hxcb : x ∈ cB := ball_subset_closedBall hx
    have hycb : y ∈ cB := ball_subset_closedBall hy
    have hd_lip : dist (iteratedFDeriv ℝ 2 φ x) (iteratedFDeriv ℝ 2 φ y) ≤ K₃ * dist x y := by
      simpa [Real.coe_toNNReal K₃ hK₃_nn] using hlip.dist_le_mul x hxcb y hycb
    by_cases hd0 : dist x y = 0
    · rw [hd0] at hd_lip ⊢
      rw [mul_zero] at hd_lip
      exact hd_lip.trans (by positivity)
    have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hd_2L : dist x y ≤ 2 * L := by
      linarith [dist_triangle_right x y 0, mem_ball.mp hx, mem_ball.mp hy]
    have hd_rpow : dist x y ≤ (2 * L) ^ (1 - (γ : ℝ)) * dist x y ^ (γ : ℝ) := by
      calc
        dist x y = dist x y ^ (1 - (γ : ℝ)) * dist x y ^ (γ : ℝ) := by
          rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ (2 * L) ^ (1 - (γ : ℝ)) * dist x y ^ (γ : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hd_2L h1γ_nn) (by positivity)
    calc
      dist (iteratedFDeriv ℝ 2 φ x) (iteratedFDeriv ℝ 2 φ y)
        ≤ K₃ * ((2 * L) ^ (1 - (γ : ℝ)) * dist x y ^ (γ : ℝ)) :=
          hd_lip.trans (mul_le_mul_of_nonneg_left hd_rpow hK₃_nn)
      _ = K_hol * dist x y ^ (γ : ℝ) := by dsimp only [K_hol]; ring
      _ ≤ Mφ * dist x y ^ (γ : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma linear_shifted_comparison_closedBall {N : ℕ} {L lam : ℝ}
    (hlam : 0 < lam) {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₁_cont : ContinuousOn u₁ (closedBall 0 L))
    (hu₂_cont : ContinuousOn u₂ (closedBall 0 L))
    (hu₁_cd : ContDiffOn ℝ 2 u₁ (ball 0 L))
    (hu₂_cd : ContDiffOn ℝ 2 u₂ (ball 0 L))
    (h_ineq : ∀ x ∈ ball 0 L, -Δ u₂ x + lam * u₂ x ≤ -Δ u₁ x + lam * u₁ x)
    (h_sph : ∀ z ∈ sphere 0 L, u₂ z ≤ u₁ z) :
    ∀ x ∈ closedBall 0 L, u₂ x ≤ u₁ x := by
  by_contra! hneg
  obtain ⟨x₁, hx₁_cb, hx₁_lt⟩ := hneg
  obtain ⟨x₀, hx₀_cb, hx₀_min⟩ :=
    (isCompact_closedBall 0 L).exists_isMinOn ⟨x₁, hx₁_cb⟩ (hu₁_cont.sub hu₂_cont)
  have hx₀_diff_neg : u₁ x₀ - u₂ x₀ < 0 :=
    (isMinOn_iff.mp hx₀_min x₁ hx₁_cb).trans_lt (sub_neg.mpr hx₁_lt)
  have hx₀_ball : x₀ ∈ ball 0 L := by
    rcases eq_or_lt_of_le (mem_closedBall.mp hx₀_cb) with hdist | hlt
    · have := h_sph x₀ (mem_sphere.mpr hdist)
      linarith
    · exact mem_ball.mpr hlt
  have hnhds : ball 0 L ∈ 𝓝 x₀ := isOpen_ball.mem_nhds hx₀_ball
  have hloc : IsLocalMin (u₁ - u₂) x₀ :=
    Filter.eventually_of_mem hnhds fun y hy ↦ isMinOn_iff.mp hx₀_min y (ball_subset_closedBall hy)
  have hu₁_at := hu₁_cd.contDiffAt hnhds
  have hu₂_at := hu₂_cd.contDiffAt hnhds
  have hΔ_nn : 0 ≤ Δ (u₁ - u₂) x₀ :=
    (TauCeti.PDE.laplacian_nonneg_of_isLocalMin (hu₁_at.sub hu₂_at) hloc).2
  have hΔ_sub : Δ (u₁ - u₂) x₀ = Δ u₁ x₀ - Δ u₂ x₀ := hu₁_at.laplacian_sub hu₂_at
  have hlam_neg : lam * (u₁ x₀ - u₂ x₀) < 0 := mul_neg_of_pos_of_neg hlam hx₀_diff_neg
  linarith [h_ineq x₀ hx₀_ball]

private lemma lipschitzWith_closedBall_of_fderiv_le {N : ℕ} {L : ℝ} (hL : 0 < L) {M_lip : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn u (closedBall 0 L))
    (hu_cd : ContDiffOn ℝ 2 u (ball 0 L))
    (hfderiv_le : ∀ x ∈ ball 0 L, ‖fderiv ℝ u x‖ ≤ (M_lip : ℝ)) :
    LipschitzWith M_lip (fun x : closedBall (0 : EuclideanSpace ℝ (Fin N)) L ↦ u x.1) := by
  let cB : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 L
  let B_open : Set (EuclideanSpace ℝ (Fin N)) := ball 0 L
  have _hL : 0 < L := hL
  have hlip_open : LipschitzOnWith M_lip u B_open := by
    refine (convex_ball 0 L).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hu_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt two_ne_zero)
      fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hfderiv_le x hx
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hs_dense : ∀ z : cB, Tendsto (fun t : ℝ ↦ (1 - t) • z.1)
      (nhdsWithin 0 (Ioo 0 1)) (𝓝 z.1) := fun z ↦ by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • z.1) :=
      (continuous_const.sub continuous_id).smul continuous_const
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs_in_ball : ∀ (z : cB) {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → (1 - t) • z.1 ∈ B_open :=
    fun z {t} ht ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      have hzL : ‖z.1‖ ≤ L := mem_closedBall_zero_iff.mp z.2
      nlinarith [_hL, ht.1, ht.2, norm_nonneg z.1]
  have hne_nhds : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo zero_ne_one]
      exact left_mem_Icc.mpr zero_le_one)
  have htend_lhs : Tendsto (fun t : ℝ ↦ dist (u ((1 - t) • x.1)) (u ((1 - t) • y.1)))
      (nhdsWithin 0 (Ioo 0 1)) (𝓝 (dist (u x.1) (u y.1))) := by
    have hx_t : Tendsto (fun t : ℝ ↦ u ((1 - t) • x.1))
        (nhdsWithin 0 (Ioo 0 1)) (𝓝 (u x.1)) :=
      ((hu_cont x.1 x.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hs_dense x)
          (eventually_nhdsWithin_of_forall fun t ht ↦
            ball_subset_closedBall (hs_in_ball x ht))))
    have hy_t : Tendsto (fun t : ℝ ↦ u ((1 - t) • y.1))
        (nhdsWithin 0 (Ioo 0 1)) (𝓝 (u y.1)) :=
      ((hu_cont y.1 y.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hs_dense y)
          (eventually_nhdsWithin_of_forall fun t ht ↦
            ball_subset_closedBall (hs_in_ball y ht))))
    exact hx_t.dist hy_t
  have htend_rhs : Tendsto
      (fun t : ℝ ↦ (M_lip : ℝ) * dist ((1 - t) • x.1) ((1 - t) • y.1))
      (nhdsWithin 0 (Ioo 0 1)) (𝓝 ((M_lip : ℝ) * dist x y)) := by
    rw [Subtype.dist_eq]
    exact tendsto_const_nhds.mul ((hs_dense x).dist (hs_dense y))
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (eventually_nhdsWithin_of_forall fun t ht ↦
      hlip_open.dist_le_mul _ (hs_in_ball x ht) _ (hs_in_ball y ht))

private theorem exists_ball_singularElliptic_solution {N : ℕ} (hN : 1 ≤ N)
    {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ < 1) {s μ A B d D : ℝ}
    (hs : 0 ≤ s) (hμ : 0 < μ) (hd : 0 < d) (hdD : d ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {K : EuclideanSpace ℝ (Fin N) → ℝ} (hK_hol : IsLocHolder γ K)
    (hK_pos : ∀ x, 0 < K x)
    (h_bar : ∀ x, K x * (D * psiProfile A B x) ^ (-s) ≤
      -Δ (fun y ↦ D * psiProfile A B y) x + μ * (D * psiProfile A B x))
    (h_sub : ∀ x, -Δ (fun y ↦ d * psiProfile A B y) x + μ * (d * psiProfile A B x) ≤
      K x * (d * psiProfile A B x) ^ (-s))
    {L : ℝ} (hL : 0 < L) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn u (closedBall 0 L) ∧ ContDiffOn ℝ 2 u (ball 0 L) ∧
      (∀ x ∈ closedBall 0 L, d * psiProfile A B x ≤ u x ∧ u x ≤ D * psiProfile A B x) ∧
      (∀ z ∈ sphere 0 L, u z = D * psiProfile A B z) ∧
      (∀ x ∈ ball 0 L, -Δ u x + μ * u x = K x * (u x) ^ (-s)) := by
  classical
  have hn : 0 < N := by omega
  have hD_pos : 0 < D := lt_of_lt_of_le hd hdD
  let cB : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 L
  let B_open : Set (EuclideanSpace ℝ (Fin N)) := ball 0 L
  have hcB_cpt : IsCompact cB := isCompact_closedBall 0 L
  have hcB_ne : cB.Nonempty := ⟨0, mem_closedBall_self hL.le⟩
  let w_bar : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ D * psiProfile A B x
  let w_sub : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ d * psiProfile A B x
  have hw_bar_cd : ContDiff ℝ ⊤ w_bar := contDiff_const.mul (contDiff_psiProfile A B)
  have hw_sub_cd : ContDiff ℝ ⊤ w_sub := contDiff_const.mul (contDiff_psiProfile A B)
  have hw_bar_cd2 : ContDiff ℝ 2 w_bar := hw_bar_cd.of_le (by simp)
  have hw_sub_cd2 : ContDiff ℝ 2 w_sub := hw_sub_cd.of_le (by simp)
  obtain ⟨x_min, _, hx_min⟩ := hcB_cpt.exists_isMinOn hcB_ne hw_sub_cd.continuous.continuousOn
  set m_L : ℝ := w_sub x_min
  have hm_pos : 0 < m_L := mul_pos hd (psiProfile_pos A B x_min)
  have hm_le_sub : ∀ x ∈ cB, m_L ≤ w_sub x := fun x hx ↦ isMinOn_iff.mp hx_min x hx
  have hsub_le_bar : ∀ x, w_sub x ≤ w_bar x :=
    fun x ↦ mul_le_mul_of_nonneg_right hdD (psiProfile_pos A B x).le
  have hbar_le_D : ∀ x, w_bar x ≤ D := fun x ↦ by
    dsimp only [w_bar]
    exact (mul_le_mul_of_nonneg_left (psiProfile_le_one hA hB x) hD_pos.le).trans_eq (mul_one D)
  obtain ⟨CK_nn, hCK_hol⟩ := isLocHolder_iff.mp hK_hol L hL
  obtain ⟨xmax_K, _, hxmax_K⟩ := hcB_cpt.exists_isMaxOn hcB_ne (hCK_hol.continuousOn hγ0)
  set K_sup : ℝ := K xmax_K
  have hK_sup_pos : 0 < K_sup := hK_pos xmax_K
  have hK_le_sup : ∀ x ∈ cB, K x ≤ K_sup := fun x hx ↦ isMaxOn_iff.mp hxmax_K x hx
  set M : ℝ := s * K_sup * m_L ^ (-s - 1)
  have hM_nn : 0 ≤ M := by positivity
  set lam_op : ℝ := μ + M
  have hlam_pos : 0 < lam_op := by linarith
  set M_coeff : ℝ := max 1 lam_op
  have hM_coeff_nn : 0 ≤ M_coeff := by positivity
  have hΩ_dom : IsC2AlphaDomain hn B_open γ := isC2AlphaDomain_ball hn 0 hL hγ1.le
  have hEll : UniformlyEllipticOn B_open (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 1 1 :=
    uniformlyEllipticOn_const_one_one B_open
  have ha_coeff : ∀ i j : Fin N,
      (∀ _ ∈ B_open, |(1 : Matrix (Fin N) (Fin N) ℝ) i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal γ
        (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : Matrix (Fin N) (Fin N) ℝ) i j) B_open :=
    fun i j ↦ ⟨fun _ _ ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij, M_coeff],
      HolderOnWith.of_dist_le fun _ _ _ _ ↦ by rw [dist_self]; positivity⟩
  have hb_coeff : (∀ x ∈ B_open, ‖(0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x‖ ≤
        M_coeff) ∧
      HolderOnWith M_coeff.toNNReal γ
        (0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) B_open :=
    ⟨fun _ _ ↦ by simp [hM_coeff_nn],
      HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp only [Pi.zero_apply, dist_self]; positivity⟩
  let c_fun : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ -lam_op
  have hc_coeff : (∀ x ∈ B_open, |c_fun x| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal γ c_fun B_open :=
    ⟨fun _ _ ↦ by simp [c_fun, abs_of_pos hlam_pos, M_coeff],
      HolderOnWith.of_dist_le fun _ _ _ _ ↦ by dsimp only [c_fun]; rw [dist_self]; positivity⟩
  have hc_nonpos : ∀ x ∈ B_open, c_fun x ≤ 0 := fun _ _ ↦ by simp [c_fun, hlam_pos.le]
  obtain ⟨C_sch, hC_sch_pos, hSch_est⟩ :=
    schauder_boundary_c2alpha_coercive_estimate hn hγ0 hγ1 hΩ_dom zero_lt_one le_rfl hM_coeff_nn
  obtain ⟨Mφ, hMφ_nn, hφ_bdd, hφ_hol⟩ :=
    exists_smooth_c2alpha_bounds_closedBall hγ1.le hw_bar_cd hL
  obtain ⟨B₁_sub, hB₁_sub⟩ := hcB_cpt.exists_bound_of_continuousOn
    (hw_sub_cd2.continuous_fderiv two_ne_zero).continuousOn
  set L_sub : ℝ := max B₁_sub 0
  have hL_sub_nn : 0 ≤ L_sub := le_max_right _ _
  have hw_sub_lip : LipschitzOnWith L_sub.toNNReal w_sub cB := by
    refine (convex_closedBall 0 L).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hw_sub_cd2.differentiable two_ne_zero x) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L_sub hL_sub_nn]
    exact (hB₁_sub x hx).trans (le_max_left _ _)
  set C_rpow_max : ℝ := m_L ^ (-s)
  have hC_rpow_pos : 0 < C_rpow_max := Real.rpow_pos_of_pos hm_pos _
  set M_sup_f : ℝ := K_sup * C_rpow_max + M * D
  have hM_sup_f_nn : 0 ≤ M_sup_f := by positivity
  set H_base : ℝ := (CK_nn : ℝ) * (C_rpow_max + s * m_L ^ (-s - 1) * D)
  have hH_base_nn : 0 ≤ H_base := by positivity
  set A_coef : ℝ := M * (2 * D) ^ (1 - (γ : ℝ))
  have hA_coef_nn : 0 ≤ A_coef := by positivity
  set P₀ : ℝ := C_sch * (Mφ + M_sup_f + H_base)
  have hP₀_nn : 0 ≤ P₀ := by positivity
  set P₁ : ℝ := C_sch * A_coef
  have hP₁_nn : 0 ≤ P₁ := by positivity
  have h1γ_pos : 0 < 1 - (γ : ℝ) := by
    have : (γ : ℝ) < 1 := NNReal.coe_lt_coe.mpr hγ1
    linarith
  set M_lip_raw : ℝ := max (max 1 L_sub) (max (2 * P₀) ((2 * P₁) ^ ((1 - (γ : ℝ))⁻¹)))
  have hM_lip_ge1 : 1 ≤ M_lip_raw := (le_max_left 1 L_sub).trans (le_max_left _ _)
  have hM_lip_pos : 0 < M_lip_raw := lt_of_lt_of_le zero_lt_one hM_lip_ge1
  set M_lip : ℝ≥0 := M_lip_raw.toNNReal
  have hM_lip_coe : (M_lip : ℝ) = M_lip_raw := Real.coe_toNNReal M_lip_raw hM_lip_pos.le
  have hM_lip_self : P₀ + P₁ * (M_lip : ℝ) ^ (γ : ℝ) ≤ (M_lip : ℝ) := by
    rw [hM_lip_coe]
    have h1 : P₀ ≤ M_lip_raw / 2 := by
      have : 2 * P₀ ≤ M_lip_raw := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have h2 : P₁ * M_lip_raw ^ (γ : ℝ) ≤ M_lip_raw / 2 := by
      have hbase : (2 * P₁) ^ ((1 - (γ : ℝ))⁻¹) ≤ M_lip_raw :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hpow : 2 * P₁ ≤ M_lip_raw ^ (1 - (γ : ℝ)) := by
        by_cases hP₁0 : P₁ = 0
        · rw [hP₁0, mul_zero]
          positivity
        have h2P₁_pos : 0 < 2 * P₁ := by positivity
        calc
          2 * P₁ = ((2 * P₁) ^ ((1 - (γ : ℝ))⁻¹)) ^ (1 - (γ : ℝ)) := by
            rw [← Real.rpow_mul h2P₁_pos.le, inv_mul_cancel₀ h1γ_pos.ne', Real.rpow_one]
          _ ≤ M_lip_raw ^ (1 - (γ : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hbase h1γ_pos.le
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ M_lip_raw ^ (γ : ℝ) by positivity)
      rw [← Real.rpow_add hM_lip_pos, sub_add_cancel, Real.rpow_one] at hmul
      linarith
    linarith
  let X_set : Set C(cB, ℝ) :=
    {v | (∀ x : cB, w_sub x.1 ≤ v x ∧ v x ≤ w_bar x.1) ∧ LipschitzWith M_lip v}
  have hX_closed : IsClosed X_set := by
    have hcl_bounds : IsClosed {v : C(cB, ℝ) | ∀ x : cB, w_sub x.1 ≤ v x ∧ v x ≤ w_bar x.1} := by
      have h_eq : {v : C(cB, ℝ) | ∀ x : cB, w_sub x.1 ≤ v x ∧ v x ≤ w_bar x.1} =
          ⋂ x : cB, ({v : C(cB, ℝ) | w_sub x.1 ≤ v x} ∩ {v : C(cB, ℝ) | v x ≤ w_bar x.1}) := by
        ext v
        simp
      rw [h_eq]
      refine isClosed_iInter fun x ↦ IsClosed.inter ?_ ?_
      · exact isClosed_le continuous_const (continuous_eval_const x)
      · exact isClosed_le (continuous_eval_const x) continuous_const
    have hcl_lip : IsClosed {v : C(cB, ℝ) | LipschitzWith M_lip v} := by
      have h_eq : {v : C(cB, ℝ) | LipschitzWith M_lip v} =
          ⋂ (x : cB) (y : cB),
            {v : C(cB, ℝ) | dist (v x) (v y) ≤ (M_lip : ℝ) * dist x y} := by
        ext v
        simp only [mem_ofPred_eq, mem_iInter, lipschitzWith_iff_dist_le_mul]
      rw [h_eq]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le ((continuous_eval_const x).dist
          (continuous_eval_const y)) continuous_const
    exact hcl_bounds.inter hcl_lip
  let v₀ : C(cB, ℝ) := ⟨fun x ↦ w_sub x.1, hw_sub_cd.continuous.comp continuous_subtype_val⟩
  have hv₀_mem : v₀ ∈ X_set := by
    refine ⟨fun x ↦ ⟨le_rfl, hsub_le_bar x.1⟩, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    calc
      dist (v₀ x) (v₀ y) = dist (w_sub x.1) (w_sub y.1) := rfl
      _ ≤ L_sub * dist x.1 y.1 := by
        simpa [Real.coe_toNNReal L_sub hL_sub_nn] using hw_sub_lip.dist_le_mul x.1 x.2 y.1 y.2
      _ ≤ (M_lip : ℝ) * dist x y := by
        rw [hM_lip_coe, Subtype.dist_eq]
        exact mul_le_mul_of_nonneg_right
          ((le_max_right 1 L_sub).trans (le_max_left _ _)) dist_nonneg
  have hX_ne : Nonempty X_set := ⟨⟨v₀, hv₀_mem⟩⟩
  have : IsClosed X_set := hX_closed
  let G_val : C(cB, ℝ) → EuclideanSpace ℝ (Fin N) → ℝ := fun v x ↦
    if hx : x ∈ cB then K x * (v ⟨x, hx⟩) ^ (-s) + M * v ⟨x, hx⟩ else 0
  have hG_bounds_and_hol : ∀ v : X_set,
      let Mf_v : ℝ := M_sup_f + H_base + A_coef * (M_lip : ℝ) ^ (γ : ℝ)
      0 ≤ Mf_v ∧
        (∀ x ∈ B_open, |-G_val v.1 x| ≤ Mf_v) ∧
        HolderOnWith Mf_v.toNNReal γ (fun x ↦ -G_val v.1 x) B_open := by
    intro v Mf_v
    have hMf_nn : 0 ≤ Mf_v := by dsimp only [Mf_v]; positivity
    refine ⟨hMf_nn, fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    · have hxcb : x ∈ cB := ball_subset_closedBall hx
      have hv_lo : m_L ≤ v.1 ⟨x, hxcb⟩ := (hm_le_sub x hxcb).trans (v.2.1 ⟨x, hxcb⟩).1
      have hv_hi : v.1 ⟨x, hxcb⟩ ≤ D := (v.2.1 ⟨x, hxcb⟩).2.trans (hbar_le_D x)
      have hv_pos : 0 < v.1 ⟨x, hxcb⟩ := lt_of_lt_of_le hm_pos hv_lo
      have hrpow_le : (v.1 ⟨x, hxcb⟩) ^ (-s) ≤ C_rpow_max :=
        Real.rpow_le_rpow_of_nonpos hm_pos hv_lo (neg_nonpos.mpr hs)
      have hG_nn : 0 ≤ G_val v.1 x := by
        dsimp only [G_val]
        simp only [hxcb, ↓reduceDIte]
        have hKx : 0 < K x := hK_pos x
        positivity
      have hG_le : G_val v.1 x ≤ M_sup_f := by
        dsimp only [G_val, M_sup_f]
        simp only [hxcb, ↓reduceDIte]
        have h1 : K x * (v.1 ⟨x, hxcb⟩) ^ (-s) ≤ K_sup * C_rpow_max :=
          mul_le_mul (hK_le_sup x hxcb) hrpow_le (by positivity) hK_sup_pos.le
        have h2 : M * v.1 ⟨x, hxcb⟩ ≤ M * D := mul_le_mul_of_nonneg_left hv_hi hM_nn
        linarith
      rw [abs_neg, abs_of_nonneg hG_nn]
      dsimp only [Mf_v]
      linarith [hH_base_nn, (show 0 ≤ A_coef * (M_lip : ℝ) ^ (γ : ℝ) by positivity)]
    · rw [Real.coe_toNNReal Mf_v hMf_nn, Real.dist_eq, neg_sub_neg, abs_sub_comm]
      have hxcb : x ∈ cB := ball_subset_closedBall hx
      have hycb : y ∈ cB := ball_subset_closedBall hy
      dsimp only [G_val]
      simp only [hxcb, hycb, ↓reduceDIte]
      set vx : ℝ := v.1 ⟨x, hxcb⟩
      set vy : ℝ := v.1 ⟨y, hycb⟩
      have hvx_lo : m_L ≤ vx := (hm_le_sub x hxcb).trans (v.2.1 ⟨x, hxcb⟩).1
      have hvy_lo : m_L ≤ vy := (hm_le_sub y hycb).trans (v.2.1 ⟨y, hycb⟩).1
      have hvx_hi : vx ≤ D := (v.2.1 ⟨x, hxcb⟩).2.trans (hbar_le_D x)
      have hvy_hi : vy ≤ D := (v.2.1 ⟨y, hycb⟩).2.trans (hbar_le_D y)
      have hvx_pos : 0 < vx := lt_of_lt_of_le hm_pos hvx_lo
      have hvy_pos : 0 < vy := lt_of_lt_of_le hm_pos hvy_lo
      have hsplit : (K x * vx ^ (-s) + M * vx) - (K y * vy ^ (-s) + M * vy) =
          ((K x * vx ^ (-s) + M * vx) - (K x * vy ^ (-s) + M * vy)) +
            (K x - K y) * vy ^ (-s) := by ring
      rw [hsplit]
      have h_part1 : |(K x * vx ^ (-s) + M * vx) - (K x * vy ^ (-s) + M * vy)| ≤
          A_coef * (M_lip : ℝ) ^ (γ : ℝ) * dist x y ^ (γ : ℝ) := by
        have hlip_g := (shiftedSingular_mono_and_lip hs (hK_pos x).le (hK_le_sup x hxcb)
          hm_pos hvx_lo hvy_lo).2
        have hv_diff_2D : |vx - vy| ≤ 2 * D := by
          have : -(2 * D) ≤ vx - vy ∧ vx - vy ≤ 2 * D := ⟨by linarith, by linarith⟩
          exact abs_le.mpr this
        have hv_diff_lip : |vx - vy| ≤ (M_lip : ℝ) * dist x y := by
          simpa [Real.dist_eq, Subtype.dist_eq] using v.2.2.dist_le_mul ⟨x, hxcb⟩ ⟨y, hycb⟩
        have hv_min : |vx - vy| ≤ min (2 * D) ((M_lip : ℝ) * dist x y) :=
          le_min hv_diff_2D hv_diff_lip
        have hinterp := min_le_rpow_interp (by positivity : 0 ≤ 2 * D) M_lip.coe_nonneg
          (dist_nonneg : 0 ≤ dist x y) (NNReal.coe_pos.mpr hγ0) (NNReal.coe_lt_coe.mpr hγ1)
        calc
          |(K x * vx ^ (-s) + M * vx) - (K x * vy ^ (-s) + M * vy)|
            ≤ M * |vx - vy| := hlip_g
          _ ≤ M * ((2 * D) ^ (1 - (γ : ℝ)) * (M_lip : ℝ) ^ (γ : ℝ) * dist x y ^ (γ : ℝ)) :=
            mul_le_mul_of_nonneg_left (hv_min.trans hinterp) hM_nn
          _ = A_coef * (M_lip : ℝ) ^ (γ : ℝ) * dist x y ^ (γ : ℝ) := by
            dsimp only [A_coef]; ring
      have h_part2 : |(K x - K y) * vy ^ (-s)| ≤ H_base * dist x y ^ (γ : ℝ) := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hvy_pos (-s))]
        have hK_d : |K x - K y| ≤ (CK_nn : ℝ) * dist x y ^ (γ : ℝ) := by
          simpa [Real.dist_eq] using hCK_hol.dist_le hxcb hycb
        have hvy_rpow : vy ^ (-s) ≤ C_rpow_max :=
          Real.rpow_le_rpow_of_nonpos hm_pos hvy_lo (neg_nonpos.mpr hs)
        have hC_le : C_rpow_max ≤ C_rpow_max + s * m_L ^ (-s - 1) * D := by
          have : 0 ≤ s * m_L ^ (-s - 1) * D := by positivity
          linarith
        calc
          |K x - K y| * vy ^ (-s)
            ≤ ((CK_nn : ℝ) * dist x y ^ (γ : ℝ)) * (C_rpow_max + s * m_L ^ (-s - 1) * D) :=
              mul_le_mul hK_d (hvy_rpow.trans hC_le) (by positivity) (by positivity)
          _ = H_base * dist x y ^ (γ : ℝ) := by dsimp only [H_base]; ring
      calc
        |((K x * vx ^ (-s) + M * vx) - (K x * vy ^ (-s) + M * vy)) + (K x - K y) * vy ^ (-s)|
          ≤ |(K x * vx ^ (-s) + M * vx) - (K x * vy ^ (-s) + M * vy)| +
              |(K x - K y) * vy ^ (-s)| := abs_add_le _ _
        _ ≤ A_coef * (M_lip : ℝ) ^ (γ : ℝ) * dist x y ^ (γ : ℝ) +
              H_base * dist x y ^ (γ : ℝ) := add_le_add h_part1 h_part2
        _ ≤ Mf_v * dist x y ^ (γ : ℝ) := by
          have : A_coef * (M_lip : ℝ) ^ (γ : ℝ) + H_base ≤ Mf_v := by
            dsimp only [Mf_v]; linarith [hM_sup_f_nn]
          nlinarith [(show 0 ≤ dist x y ^ (γ : ℝ) by positivity)]
  have h_sol_ex : ∀ v : X_set, ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn u cB ∧ ContDiffOn ℝ 2 u B_open ∧
      (∃ K_u : ℝ≥0, HolderOnWith K_u γ (iteratedFDeriv ℝ 2 u) B_open) ∧
      (∀ x ∈ B_open, nonDivergenceOp (fun _ ↦ 1) 0 c_fun u x = -G_val v.1 x) ∧
      (∀ z ∈ sphere 0 L, u z = w_bar z) := fun v ↦ by
    obtain ⟨hMf_nn, hf_bdd, hf_hol⟩ := hG_bounds_and_hol v
    obtain ⟨u, ⟨hu_cont, hu_cd, _, hu_hol, hu_pde, hu_sph⟩, _⟩ :=
      schauder_boundary_dirichlet_ball hn hγ0 hγ1 0 hL hEll hM_coeff_nn hMf_nn hMφ_nn
        ha_coeff hb_coeff hc_coeff hc_nonpos ⟨hf_bdd, hf_hol⟩
        hw_bar_cd2.continuous.continuousOn hw_bar_cd2.contDiffOn hφ_bdd hφ_hol
    exact ⟨u, hu_cont, hu_cd, hu_hol, hu_pde, hu_sph⟩
  choose sol hsol_cont hsol_cd hsol_hol hsol_pde hsol_sph using h_sol_ex
  have hsol_lap_eq : ∀ (v : X_set) (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ B_open),
      -Δ (sol v) x + lam_op * sol v x = K x * (v.1 ⟨x, ball_subset_closedBall hx⟩) ^ (-s) +
        M * v.1 ⟨x, ball_subset_closedBall hx⟩ := fun v x hx ↦ by
    have hpde := hsol_pde v x hx
    have hnd : nonDivergenceOp (fun _ ↦ 1) 0 c_fun (sol v) x =
        Δ (sol v) x - lam_op * sol v x := by
      rw [← nonDivergenceOp_one_zero_zero_eq_laplacian, nonDivergenceOp_apply,
        nonDivergenceOp_apply]
      simp [c_fun]
      ring
    rw [hnd] at hpde
    have hxcb : x ∈ cB := ball_subset_closedBall hx
    dsimp only [G_val] at hpde
    simp only [hxcb, ↓reduceDIte] at hpde
    linarith
  have hsol_in_X : ∀ v : X_set,
      (∀ x : cB, w_sub x.1 ≤ sol v x.1 ∧ sol v x.1 ≤ w_bar x.1) ∧
      LipschitzWith M_lip (fun x : cB ↦ sol v x.1) := fun v ↦ by
    have h_upper : ∀ x ∈ cB, sol v x ≤ w_bar x := by
      refine linear_shifted_comparison_closedBall hlam_pos hw_bar_cd2.continuous.continuousOn
        (hsol_cont v) hw_bar_cd2.contDiffOn (hsol_cd v) (fun x hx ↦ ?_)
        (fun z hz ↦ (hsol_sph v z hz).le)
      have hxcb := ball_subset_closedBall hx
      have hv_lo : m_L ≤ v.1 ⟨x, hxcb⟩ := (hm_le_sub x hxcb).trans (v.2.1 ⟨x, hxcb⟩).1
      have hv_hi : v.1 ⟨x, hxcb⟩ ≤ w_bar x := (v.2.1 ⟨x, hxcb⟩).2
      have hmono := (shiftedSingular_mono_and_lip hs (hK_pos x).le (hK_le_sup x hxcb)
        hm_pos hv_lo (hv_lo.trans hv_hi)).1 hv_hi
      have hlap_u := hsol_lap_eq v x hx
      have hbar_x := h_bar x
      dsimp only [lam_op] at hlap_u ⊢
      dsimp only [w_bar] at hbar_x hmono ⊢
      linarith
    have h_lower : ∀ x ∈ cB, w_sub x ≤ sol v x := by
      refine linear_shifted_comparison_closedBall hlam_pos (hsol_cont v)
        hw_sub_cd2.continuous.continuousOn (hsol_cd v) hw_sub_cd2.contDiffOn (fun x hx ↦ ?_)
        (fun z hz ↦ by rw [hsol_sph v z hz]; exact hsub_le_bar z)
      have hxcb := ball_subset_closedBall hx
      have hsub_lo : m_L ≤ w_sub x := hm_le_sub x hxcb
      have hv_ge : w_sub x ≤ v.1 ⟨x, hxcb⟩ := (v.2.1 ⟨x, hxcb⟩).1
      have hmono := (shiftedSingular_mono_and_lip hs (hK_pos x).le (hK_le_sup x hxcb)
        hm_pos hsub_lo (hsub_lo.trans hv_ge)).1 hv_ge
      have hlap_u := hsol_lap_eq v x hx
      have hsub_x := h_sub x
      dsimp only [lam_op] at hlap_u ⊢
      dsimp only [w_sub] at hsub_x hmono ⊢
      linarith
    refine ⟨fun x ↦ ⟨h_lower x.1 x.2, h_upper x.1 x.2⟩, ?_⟩
    obtain ⟨hMf_nn, hf_bdd, hf_hol⟩ := hG_bounds_and_hol v
    have hcl_eq : closure B_open = cB := closure_ball 0 hL.ne'
    have hfr_eq : frontier B_open = sphere 0 L := frontier_ball 0 hL.ne'
    have hest := hSch_est hEll ha_coeff hb_coeff hc_coeff hc_nonpos hMφ_nn hMf_nn
      (by rw [hcl_eq]; exact hsol_cont v) (hsol_cd v) (hsol_hol v)
      (by rw [hcl_eq]; exact hw_bar_cd2.continuous.continuousOn) hw_bar_cd2.contDiffOn
      hφ_bdd hφ_hol (fun z hz ↦ hsol_sph v z (hfr_eq ▸ hz))
      (fun x hx ↦ by rw [hsol_pde v x hx]; exact hf_bdd x hx)
      (by
        refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        rw [hsol_pde v x hx, hsol_pde v y hy]
        exact hf_hol.dist_le hx hy)
    have hfderiv_le : ∀ x ∈ B_open, ‖fderiv ℝ (sol v) x‖ ≤ (M_lip : ℝ) := fun x hx ↦ by
      have h1 := (hest.1 x hx).2.1
      have h2 : C_sch * (Mφ + (M_sup_f + H_base + A_coef * (M_lip : ℝ) ^ (γ : ℝ))) =
          P₀ + P₁ * (M_lip : ℝ) ^ (γ : ℝ) := by
        dsimp only [P₀, P₁]
        ring
      exact h1.trans (h2.le.trans hM_lip_self)
    exact lipschitzWith_closedBall_of_fderiv_le hL (hsol_cont v) (hsol_cd v) hfderiv_le
  let S_map : X_set → X_set := fun v ↦
    ⟨⟨fun x ↦ sol v x.1, continuousOn_iff_continuous_domRestrict.mp (hsol_cont v)⟩,
      ⟨(hsol_in_X v).1, (hsol_in_X v).2⟩⟩
  set κ : ℝ≥0 := (M / lam_op).toNNReal
  have hκ_coe : (κ : ℝ) = M / lam_op := Real.coe_toNNReal _ (div_nonneg hM_nn hlam_pos.le)
  have hκ_lt1 : κ < 1 := by
    rw [← NNReal.coe_lt_coe, hκ_coe, NNReal.coe_one, div_lt_one hlam_pos]
    dsimp only [lam_op]
    linarith
  have hS_lip : LipschitzWith κ S_map := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro v₁ v₂
    rw [Subtype.dist_eq, hκ_coe]
    refine (ContinuousMap.dist_le (mul_nonneg (div_nonneg hM_nn hlam_pos.le) dist_nonneg)).mpr
      fun x ↦ ?_
    change |sol v₁ x.1 - sol v₂ x.1| ≤ (M / lam_op) * dist v₁ v₂
    set δ : ℝ := (M / lam_op) * dist v₁ v₂
    have hδ_nn : 0 ≤ δ := mul_nonneg (div_nonneg hM_nn hlam_pos.le) dist_nonneg
    have hlam_δ : lam_op * δ = M * dist v₁ v₂ := by
      dsimp only [δ]
      field_simp [hlam_pos.ne']
    let c_δ : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ δ
    have h_up : sol v₁ x.1 ≤ (sol v₂ + c_δ) x.1 := by
      refine linear_shifted_comparison_closedBall hlam_pos
        ((hsol_cont v₂).add continuousOn_const) (hsol_cont v₁)
        ((hsol_cd v₂).add contDiffOn_const) (hsol_cd v₁) (fun y hy ↦ ?_)
        (fun z hz ↦ by
          dsimp only [Pi.add_apply, c_δ]
          rw [hsol_sph v₁ z hz, hsol_sph v₂ z hz]
          linarith)
        x.1 x.2
      have hycb := ball_subset_closedBall hy
      have hv₁_lo : m_L ≤ v₁.1 ⟨y, hycb⟩ := (hm_le_sub y hycb).trans (v₁.2.1 ⟨y, hycb⟩).1
      have hv₂_lo : m_L ≤ v₂.1 ⟨y, hycb⟩ := (hm_le_sub y hycb).trans (v₂.2.1 ⟨y, hycb⟩).1
      have hlip_g := (shiftedSingular_mono_and_lip hs (hK_pos y).le (hK_le_sup y hycb)
        hm_pos hv₁_lo hv₂_lo).2
      have hv_dist : |v₁.1 ⟨y, hycb⟩ - v₂.1 ⟨y, hycb⟩| ≤ dist v₁ v₂ := by
        rw [← Real.dist_eq, Subtype.dist_eq]
        exact ContinuousMap.dist_apply_le_dist (⟨y, hycb⟩ : cB)
      have hg_diff : (K y * (v₁.1 ⟨y, hycb⟩) ^ (-s) + M * v₁.1 ⟨y, hycb⟩) -
          (K y * (v₂.1 ⟨y, hycb⟩) ^ (-s) + M * v₂.1 ⟨y, hycb⟩) ≤ M * dist v₁ v₂ :=
        (le_abs_self _).trans (hlip_g.trans (mul_le_mul_of_nonneg_left hv_dist hM_nn))
      have hΔ_add : Δ (sol v₂ + c_δ) y = Δ (sol v₂) y := by
        rw [((hsol_cd v₂).contDiffAt (isOpen_ball.mem_nhds hy)).laplacian_add contDiffAt_const,
          laplacian_const, Pi.zero_apply, add_zero]
      have hlap1 := hsol_lap_eq v₁ y hy
      have hlap2 := hsol_lap_eq v₂ y hy
      rw [hΔ_add]
      change -Δ (sol v₁) y + lam_op * sol v₁ y ≤ -Δ (sol v₂) y + lam_op * (sol v₂ y + δ)
      linarith [hlam_δ]
    have h_lo : sol v₂ x.1 ≤ (sol v₁ + c_δ) x.1 := by
      refine linear_shifted_comparison_closedBall hlam_pos
        ((hsol_cont v₁).add continuousOn_const) (hsol_cont v₂)
        ((hsol_cd v₁).add contDiffOn_const) (hsol_cd v₂) (fun y hy ↦ ?_)
        (fun z hz ↦ by
          dsimp only [Pi.add_apply, c_δ]
          rw [hsol_sph v₁ z hz, hsol_sph v₂ z hz]
          linarith)
        x.1 x.2
      have hycb := ball_subset_closedBall hy
      have hv₁_lo : m_L ≤ v₁.1 ⟨y, hycb⟩ := (hm_le_sub y hycb).trans (v₁.2.1 ⟨y, hycb⟩).1
      have hv₂_lo : m_L ≤ v₂.1 ⟨y, hycb⟩ := (hm_le_sub y hycb).trans (v₂.2.1 ⟨y, hycb⟩).1
      have hlip_g := (shiftedSingular_mono_and_lip hs (hK_pos y).le (hK_le_sup y hycb)
        hm_pos hv₂_lo hv₁_lo).2
      have hv_dist : |v₂.1 ⟨y, hycb⟩ - v₁.1 ⟨y, hycb⟩| ≤ dist v₁ v₂ := by
        rw [abs_sub_comm, ← Real.dist_eq, Subtype.dist_eq]
        exact ContinuousMap.dist_apply_le_dist (⟨y, hycb⟩ : cB)
      have hg_diff : (K y * (v₂.1 ⟨y, hycb⟩) ^ (-s) + M * v₂.1 ⟨y, hycb⟩) -
          (K y * (v₁.1 ⟨y, hycb⟩) ^ (-s) + M * v₁.1 ⟨y, hycb⟩) ≤ M * dist v₁ v₂ :=
        (le_abs_self _).trans (hlip_g.trans (mul_le_mul_of_nonneg_left hv_dist hM_nn))
      have hΔ_add : Δ (sol v₁ + c_δ) y = Δ (sol v₁) y := by
        rw [((hsol_cd v₁).contDiffAt (isOpen_ball.mem_nhds hy)).laplacian_add contDiffAt_const,
          laplacian_const, Pi.zero_apply, add_zero]
      have hlap1 := hsol_lap_eq v₁ y hy
      have hlap2 := hsol_lap_eq v₂ y hy
      rw [hΔ_add]
      change -Δ (sol v₂) y + lam_op * sol v₂ y ≤ -Δ (sol v₁) y + lam_op * (sol v₁ y + δ)
      linarith [hlam_δ]
    change sol v₁ x.1 ≤ sol v₂ x.1 + δ at h_up
    change sol v₂ x.1 ≤ sol v₁ x.1 + δ at h_lo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS_contr : ContractingWith κ S_map := ⟨hκ_lt1, hS_lip⟩
  let v_fp : X_set := hS_contr.fixedPoint S_map
  have hv_fp : S_map v_fp = v_fp := hS_contr.fixedPoint_isFixedPt
  have hsol_eq_fp : ∀ x : cB, sol v_fp x.1 = v_fp.1 x := fun x ↦
    congrArg (fun w : X_set ↦ w.1 x) hv_fp
  refine ⟨sol v_fp, hsol_cont v_fp, hsol_cd v_fp, fun x hx ↦ ?_, hsol_sph v_fp, fun x hx ↦ ?_⟩
  · exact (hsol_in_X v_fp).1 ⟨x, hx⟩
  · have hlap := hsol_lap_eq v_fp x hx
    rw [← hsol_eq_fp ⟨x, ball_subset_closedBall hx⟩] at hlap
    dsimp only [lam_op] at hlap
    linarith

/-! ### 2. Exhaustion, interior Schauder compactness, and global uniqueness -/

/-- Existence, uniqueness, and asymptotic profile for the auxiliary singular elliptic problem
$-\Delta w + \mu w = K(x) / w^s$ in $\mathbb{R}^N$, $w(x) \to 0$ as $\|x\| \to \infty$ under
$a, b \ge 0$ with $a + b > 0$. -/
theorem existsUnique_isSingularEllipticSolution {N : ℕ} (hN : 1 ≤ N)
    {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ < 1) {s μ a b : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    {K : EuclideanSpace ℝ (Fin N) → ℝ} (hK_hol : IsLocHolder γ K)
    (hK_asymp : AsympEquiv K (expPowerWeight a b))
    (hμ : max (2 * a / (1 + s) + 2 * ((a + b) / (1 + s)) ^ 2)
            ((N : ℝ) * ((a + b) / (1 + s))) < μ) :
    ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
      IsSingularEllipticSolution μ s K w ∧
      AsympEquiv w (expPowerWeight (a / (1 + s)) (b / (1 + s))) ∧
      ∀ w' : EuclideanSpace ℝ (Fin N) → ℝ,
        IsSingularEllipticSolution μ s K w' → w' = w := by
  obtain ⟨N₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hs1_pos : 0 < 1 + s := by linarith
  set A : ℝ := a / (1 + s)
  set B : ℝ := b / (1 + s)
  have hA_nn : 0 ≤ A := div_nonneg ha hs1_pos.le
  have hB_nn : 0 ≤ B := div_nonneg hb hs1_pos.le
  have hAB_pos : 0 < A + B := by
    have : A + B = (a + b) / (1 + s) := (add_div a b (1 + s)).symm
    rw [this]
    exact div_pos hab hs1_pos
  have hμ_pos : 0 < μ := lt_of_le_of_lt (by positivity) hμ
  have hμ_AB : max (2 * A + 2 * (A + B) ^ 2) (((N₀ + 1 : ℕ) : ℝ) * (A + B)) < μ := by
    have h1 : 2 * A + 2 * (A + B) ^ 2 = 2 * a / (1 + s) + 2 * ((a + b) / (1 + s)) ^ 2 := by
      dsimp only [A, B]
      ring
    have h2 : ((N₀ + 1 : ℕ) : ℝ) * (A + B) = ((N₀ + 1 : ℕ) : ℝ) * ((a + b) / (1 + s)) := by
      dsimp only [A, B]
      ring
    rwa [h1, h2]
  have hK_psi : AsympEquiv K (psiProfile a b) :=
    hK_asymp.trans (asympEquiv_psiProfile_expPowerWeight ha hb).symm
  have hK_pos : ∀ x, 0 < K x := hK_psi.pos_left
  obtain ⟨c₁, c₂, hc₁_pos, hc₁₂, hc_bounds⟩ := hK_psi.exists_strict_bounds
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans hc₁₂
  set D : ℝ := (2 * c₂ / μ) ^ (1 / (1 + s))
  set d : ℝ := (c₁ / (2 * μ)) ^ (1 / (1 + s))
  have hd_pos : 0 < d := Real.rpow_pos_of_pos (by positivity) _
  have hD_pos : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  have hd_lt_D : d ≤ D := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have : c₁ / (2 * μ) < 2 * c₂ / μ := by
      rw [div_lt_div_iff₀ (by positivity) hμ_pos]
      nlinarith
    exact this.le
  have hD_pow : (μ / 2) * D = c₂ * D ^ (-s) := by
    have hbase : 0 < 2 * c₂ / μ := by positivity
    have hDs1 : D ^ (1 + s) = 2 * c₂ / μ := by
      dsimp only [D]
      rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hs1_pos.ne', Real.rpow_one]
    have hsplit : D ^ (1 + s) = D * D ^ s := by
      rw [add_comm, Real.rpow_add hD_pos, Real.rpow_one, mul_comm]
    have hDs_pos : 0 < D ^ s := Real.rpow_pos_of_pos hD_pos s
    rw [Real.rpow_neg hD_pos.le]
    have hmul : μ * (D * D ^ s) = 2 * c₂ := by
      rw [← hsplit, hDs1, mul_div_cancel₀ _ hμ_pos.ne']
    field_simp [hDs_pos.ne']
    linarith
  have hd_pow : 2 * μ * d = c₁ * d ^ (-s) := by
    have hbase : 0 < c₁ / (2 * μ) := by positivity
    have hds1 : d ^ (1 + s) = c₁ / (2 * μ) := by
      dsimp only [d]
      rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hs1_pos.ne', Real.rpow_one]
    have hsplit : d ^ (1 + s) = d * d ^ s := by
      rw [add_comm, Real.rpow_add hd_pos, Real.rpow_one, mul_comm]
    have hds_pos : 0 < d ^ s := Real.rpow_pos_of_pos hd_pos s
    rw [Real.rpow_neg hd_pos.le]
    have hmul : 2 * μ * (d * d ^ s) = c₁ := by
      rw [← hsplit, hds1, mul_div_cancel₀ _ (by positivity)]
    field_simp [hds_pos.ne']
    linarith
  have hpsi_AB_pow : ∀ x : EuclideanSpace ℝ (Fin (N₀ + 1)),
      psiProfile A B x = psiProfile a b x * (psiProfile A B x) ^ (-s) := fun x ↦ by
    rw [psiProfile_rpow, psiProfile_mul]
    congr 1
    · dsimp only [A]; field_simp [hs1_pos.ne']; ring
    · dsimp only [B]; field_simp [hs1_pos.ne']; ring
  have h_bar : ∀ x : EuclideanSpace ℝ (Fin (N₀ + 1)),
      K x * (D * psiProfile A B x) ^ (-s) ≤
        -Δ (fun y ↦ D * psiProfile A B y) x + μ * (D * psiProfile A B x) := fun x ↦ by
    have hsmul : (fun y : EuclideanSpace ℝ (Fin (N₀ + 1)) ↦ D * psiProfile A B y) =
        D • psiProfile A B := rfl
    rw [hsmul, laplacian_smul D ((contDiff_psiProfile A B).of_le (by simp)).contDiffAt, smul_eq_mul]
    have hop := (psiProfile_operator_bounds (Nat.succ_pos N₀) hA_nn hB_nn hμ_AB x).1
    have h1 : (μ / 2) * (D * psiProfile A B x) ≤
        -(D * Δ (psiProfile A B) x) + μ * (D * psiProfile A B x) := by
      nlinarith [hD_pos]
    have h2 : (μ / 2) * (D * psiProfile A B x) =
        c₂ * psiProfile a b x * (D * psiProfile A B x) ^ (-s) := by
      calc
        (μ / 2) * (D * psiProfile A B x) = ((μ / 2) * D) * psiProfile A B x := by ring
        _ = (c₂ * D ^ (-s)) * (psiProfile a b x * (psiProfile A B x) ^ (-s)) := by
          rw [hD_pow, ← hpsi_AB_pow x]
        _ = c₂ * psiProfile a b x * (D ^ (-s) * (psiProfile A B x) ^ (-s)) := by ring
        _ = c₂ * psiProfile a b x * (D * psiProfile A B x) ^ (-s) := by
          rw [Real.mul_rpow hD_pos.le (psiProfile_pos A B x).le]
    have h3 : K x * (D * psiProfile A B x) ^ (-s) ≤
        c₂ * psiProfile a b x * (D * psiProfile A B x) ^ (-s) :=
      mul_le_mul_of_nonneg_right (hc_bounds x).2
        (Real.rpow_nonneg (mul_nonneg hD_pos.le (psiProfile_pos A B x).le) _)
    linarith
  have h_sub : ∀ x : EuclideanSpace ℝ (Fin (N₀ + 1)),
      -Δ (fun y ↦ d * psiProfile A B y) x + μ * (d * psiProfile A B x) ≤
        K x * (d * psiProfile A B x) ^ (-s) := fun x ↦ by
    have hsmul : (fun y : EuclideanSpace ℝ (Fin (N₀ + 1)) ↦ d * psiProfile A B y) =
        d • psiProfile A B := rfl
    rw [hsmul, laplacian_smul d ((contDiff_psiProfile A B).of_le (by simp)).contDiffAt,
      smul_eq_mul]
    have hop := (psiProfile_operator_bounds (Nat.succ_pos N₀) hA_nn hB_nn hμ_AB x).2
    have h1 : -(d * Δ (psiProfile A B) x) + μ * (d * psiProfile A B x) ≤
        (2 * μ * d) * psiProfile A B x := by
      nlinarith [hd_pos]
    have h2 : (2 * μ * d) * psiProfile A B x =
        c₁ * psiProfile a b x * (d * psiProfile A B x) ^ (-s) := by
      calc
        (2 * μ * d) * psiProfile A B x = (c₁ * d ^ (-s)) *
            (psiProfile a b x * (psiProfile A B x) ^ (-s)) := by
          rw [hd_pow, ← hpsi_AB_pow x]
        _ = c₁ * psiProfile a b x * (d ^ (-s) * (psiProfile A B x) ^ (-s)) := by ring
        _ = c₁ * psiProfile a b x * (d * psiProfile A B x) ^ (-s) := by
          rw [Real.mul_rpow hd_pos.le (psiProfile_pos A B x).le]
    have h3 : c₁ * psiProfile a b x * (d * psiProfile A B x) ^ (-s) ≤
        K x * (d * psiProfile A B x) ^ (-s) :=
      mul_le_mul_of_nonneg_right (hc_bounds x).1
        (Real.rpow_nonneg (mul_nonneg hd_pos.le (psiProfile_pos A B x).le) _)
    linarith
  let L_seq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hL_pos : ∀ k : ℕ, 0 < L_seq k := fun k ↦ by dsimp only [L_seq]; positivity
  have hL_top : Tendsto L_seq atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  choose w_k hw_k_cont hw_k_cd hw_k_bounds hw_k_sph hw_k_pde using fun k : ℕ ↦
    exists_ball_singularElliptic_solution (Nat.succ_pos N₀) hγ0 hγ1 hs hμ_pos hd_pos hd_lt_D
      hA_nn hB_nn hK_hol hK_pos h_bar h_sub (hL_pos k)
  obtain ⟨C_c1, hC_c1_pos, hEst_c1⟩ := exists_norm_fderiv_le_closedBall_sub_one N₀
  obtain ⟨C_c2, hC_c2_pos, hEst_c2⟩ := exists_c2alpha_closedBall_sub_two N₀ hγ0 hγ1
  let F_sys : EuclideanSpace ℝ (Fin (N₀ + 1)) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun x y _ ↦ μ * y 0 - K x * (max (y 0) (d * psiProfile A B x)) ^ (-s)
  have hF_cont : Continuous (Function.uncurry F_sys) := by
    have hK_cont : Continuous K := hK_hol.continuous hγ0
    have hpsi_cont : Continuous (psiProfile (N := N₀ + 1) A B) :=
      (contDiff_psiProfile A B).continuous
    have hy0 : Continuous (fun p : EuclideanSpace ℝ (Fin (N₀ + 1)) × (Fin 1 → ℝ) ↦ p.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have hmax_cont : Continuous
        (fun p : EuclideanSpace ℝ (Fin (N₀ + 1)) × (Fin 1 → ℝ) ↦
          max (p.2 0) (d * psiProfile A B p.1)) :=
      hy0.max (continuous_const.mul (hpsi_cont.comp continuous_fst))
    have hmax_pos : ∀ p : EuclideanSpace ℝ (Fin (N₀ + 1)) × (Fin 1 → ℝ),
        0 < max (p.2 0) (d * psiProfile A B p.1) := fun p ↦
      lt_of_lt_of_le (mul_pos hd_pos (psiProfile_pos A B p.1)) (le_max_right _ _)
    have hrpow_cont : Continuous
        (fun p : EuclideanSpace ℝ (Fin (N₀ + 1)) × (Fin 1 → ℝ) ↦
          (max (p.2 0) (d * psiProfile A B p.1)) ^ (-s)) :=
      Continuous.rpow_const hmax_cont fun p ↦ Or.inl (hmax_pos p).ne'
    refine continuous_pi fun _ ↦ ?_
    exact (continuous_const.mul hy0).sub ((hK_cont.comp continuous_fst).mul hrpow_cont)
  have h_loc_bounds : ∀ R_idx : ℕ, ∃ (M₁_R M₂_R K₂_R : ℝ),
      ∀ k : ℕ, (R_idx : ℝ) + 3 < L_seq k →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) ((R_idx : ℝ) + 1),
          ‖fderiv ℝ (w_k k) x‖ ≤ M₁_R) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) ((R_idx : ℝ) + 1),
          ‖iteratedFDeriv ℝ 2 (w_k k) x‖ ≤ M₂_R) ∧
        HolderOnWith K₂_R.toNNReal γ (iteratedFDeriv ℝ 2 (w_k k))
          (closedBall 0 ((R_idx : ℝ) + 1)) := fun R_idx ↦ by
    set R₃ : ℝ := (R_idx : ℝ) + 3
    have hR₃_gt2 : 2 < R₃ := by dsimp only [R₃]; linarith [Nat.cast_nonneg (α := ℝ) R_idx]
    have hR₃_gt1 : 1 < R₃ := by linarith
    have hR₃_pos : 0 < R₃ := by linarith
    obtain ⟨x_minR, _, hxmin_R⟩ := (isCompact_closedBall
        (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) R₃).exists_isMinOn
      ⟨0, mem_closedBall_self hR₃_pos.le⟩ (contDiff_psiProfile A B).continuous.continuousOn
    set m_R : ℝ := d * psiProfile A B x_minR
    have hm_R_pos : 0 < m_R := mul_pos hd_pos (psiProfile_pos A B x_minR)
    have hm_R_le : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) R₃,
        m_R ≤ d * psiProfile A B x := fun x hx ↦
      mul_le_mul_of_nonneg_left (isMinOn_iff.mp hxmin_R x hx) hd_pos.le
    obtain ⟨CK_R, hCK_R⟩ := isLocHolder_iff.mp hK_hol R₃ hR₃_pos
    obtain ⟨xmax_KR, _, hxmax_KR⟩ := (isCompact_closedBall
        (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) R₃).exists_isMaxOn
      ⟨0, mem_closedBall_self hR₃_pos.le⟩ (hCK_R.continuousOn hγ0)
    set K_supR : ℝ := K xmax_KR
    have hK_supR_pos : 0 < K_supR := hK_pos xmax_KR
    have hK_le_R : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) R₃, K x ≤ K_supR :=
      fun x hx ↦ isMaxOn_iff.mp hxmax_KR x hx
    set M_FR : ℝ := μ * D + K_supR * m_R ^ (-s)
    have hM_FR_nn : 0 ≤ M_FR := by positivity
    set M₁_R : ℝ := C_c1 * (D + M_FR)
    have hM₁_R_nn : 0 ≤ M₁_R := by positivity
    set D_diam : ℝ := (2 * (R₃ - 1)) ^ (1 - (γ : ℝ))
    have hD_diam_nn : 0 ≤ D_diam := by
      have : 0 ≤ 1 - (γ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hγ1.le)
      positivity
    set H_w_R : ℝ := M₁_R * D_diam
    have hH_w_R_nn : 0 ≤ H_w_R := by positivity
    set K_FR : ℝ := μ * H_w_R + (CK_R : ℝ) * m_R ^ (-s) +
      K_supR * (s * m_R ^ (-s - 1) * H_w_R)
    have hK_FR_nn : 0 ≤ K_FR := by positivity
    set M₂_R : ℝ := C_c2 * (D + M_FR + K_FR)
    refine ⟨M₁_R, M₂_R, M₂_R, fun k hk ↦ ?_⟩
    have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) R₃ ⊆ ball 0 (L_seq k) :=
      ball_subset_ball hk.le
    have hsub_cb : closedBall (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) R₃ ⊆ closedBall 0 (L_seq k) :=
      closedBall_subset_closedBall hk.le
    have hwk_cd_R₃ : ContDiffOn ℝ 2 (w_k k) (ball 0 R₃) := (hw_k_cd k).mono hsub_ball
    have hwk_abs : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) R₃, |w_k k x| ≤ D :=
      fun x hx ↦ by
        have hb := hw_k_bounds k x (ball_subset_closedBall (hsub_ball hx))
        have hpos : 0 < w_k k x := lt_of_lt_of_le (mul_pos hd_pos (psiProfile_pos A B x)) hb.1
        rw [abs_of_pos hpos]
        exact hb.2.trans ((mul_le_mul_of_nonneg_left (psiProfile_le_one hA_nn hB_nn x)
          hD_pos.le).trans_eq (mul_one D))
    have hwk_Δ_eq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) R₃,
        Δ (w_k k) x = μ * w_k k x - K x * (w_k k x) ^ (-s) := fun x hx ↦ by
      linarith [hw_k_pde k x (hsub_ball hx)]
    have hwk_Δ_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) R₃,
        |Δ (w_k k) x| ≤ M_FR := fun x hx ↦ by
      rw [hwk_Δ_eq x hx]
      have hxcb : x ∈ closedBall 0 R₃ := ball_subset_closedBall hx
      have hb := hw_k_bounds k x (hsub_cb hxcb)
      have hlo : m_R ≤ w_k k x := (hm_R_le x hxcb).trans hb.1
      have hhi : w_k k x ≤ D := hb.2.trans
        ((mul_le_mul_of_nonneg_left (psiProfile_le_one hA_nn hB_nn x) hD_pos.le).trans_eq
          (mul_one D))
      have h1 : |μ * w_k k x| ≤ μ * D := by
        rw [abs_of_pos (mul_pos hμ_pos (lt_of_lt_of_le hm_R_pos hlo))]
        exact mul_le_mul_of_nonneg_left hhi hμ_pos.le
      have h2 : |K x * (w_k k x) ^ (-s)| ≤ K_supR * m_R ^ (-s) := by
        rw [abs_of_pos
          (mul_pos (hK_pos x) (Real.rpow_pos_of_pos (lt_of_lt_of_le hm_R_pos hlo) _))]
        exact mul_le_mul (hK_le_R x hxcb)
          (Real.rpow_le_rpow_of_nonpos hm_R_pos hlo (neg_nonpos.mpr hs))
          (Real.rpow_nonneg (hm_R_pos.le.trans hlo) _) hK_supR_pos.le
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hc1_on_R₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) (R₃ - 1),
        ‖fderiv ℝ (w_k k) x‖ ≤ M₁_R :=
      hEst_c1 hR₃_gt1 hD_pos.le hM_FR_nn hwk_cd_R₃ hwk_abs hwk_Δ_bdd
    have hlip_R₂ : LipschitzOnWith M₁_R.toNNReal (w_k k) (ball 0 (R₃ - 1)) := by
      refine (convex_ball 0 (R₃ - 1)).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x hx ↦ (hwk_cd_R₃.contDiffAt
          (isOpen_ball.mem_nhds
            (ball_subset_ball (by linarith) hx))).differentiableAt two_ne_zero)
        fun x hx ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M₁_R hM₁_R_nn]
      exact hc1_on_R₂ x (ball_subset_closedBall hx)
    have hwk_hol_R₂ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) (R₃ - 1),
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N₀ + 1))) (R₃ - 1),
          |w_k k x - w_k k y| ≤ H_w_R * dist x y ^ (γ : ℝ) := fun x hx y hy ↦ by
      have hd_lip : |w_k k x - w_k k y| ≤ M₁_R * dist x y := by
        simpa [Real.dist_eq, Real.coe_toNNReal M₁_R hM₁_R_nn] using hlip_R₂.dist_le_mul x hx y hy
      by_cases hd0 : dist x y = 0
      · rw [hd0] at hd_lip ⊢
        rw [mul_zero] at hd_lip
        exact hd_lip.trans (by positivity)
      have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      have hd_diam : dist x y ≤ 2 * (R₃ - 1) := by
        linarith [dist_triangle_right x y 0, mem_ball.mp hx, mem_ball.mp hy]
      have h1γ_nn : 0 ≤ 1 - (γ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hγ1.le)
      have hd_rpow : dist x y ≤ D_diam * dist x y ^ (γ : ℝ) := by
        calc
          dist x y = dist x y ^ (1 - (γ : ℝ)) * dist x y ^ (γ : ℝ) := by
            rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
          _ ≤ D_diam * dist x y ^ (γ : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hd_diam h1γ_nn) (by positivity)
      exact hd_lip.trans ((mul_le_mul_of_nonneg_left hd_rpow hM₁_R_nn).trans_eq
        (by dsimp only [H_w_R]; ring))
    have hΔ_hol_R₂ : HolderOnWith K_FR.toNNReal γ (Δ (w_k k)) (ball 0 (R₃ - 1)) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [Real.coe_toNNReal K_FR hK_FR_nn, Real.dist_eq]
      have hxR₃ : x ∈ ball 0 R₃ := ball_subset_ball (by linarith) hx
      have hyR₃ : y ∈ ball 0 R₃ := ball_subset_ball (by linarith) hy
      have hxcb : x ∈ closedBall 0 R₃ := ball_subset_closedBall hxR₃
      have hycb : y ∈ closedBall 0 R₃ := ball_subset_closedBall hyR₃
      rw [hwk_Δ_eq x hxR₃, hwk_Δ_eq y hyR₃]
      have hwx_lo : m_R ≤ w_k k x := (hm_R_le x hxcb).trans (hw_k_bounds k x (hsub_cb hxcb)).1
      have hwy_lo : m_R ≤ w_k k y := (hm_R_le y hycb).trans (hw_k_bounds k y (hsub_cb hycb)).1
      have h_rpow_lip : LipschitzOnWith (s * m_R ^ (-s - 1)).toNNReal
          (fun t : ℝ ↦ t ^ (-s)) (Ici m_R) := by
        refine (convex_Ici m_R).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (fun t ht ↦ (Real.hasDerivAt_rpow_const (p := -s)
            (Or.inl (lt_of_lt_of_le hm_R_pos ht).ne')).hasDerivWithinAt) fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_of_lt_of_le hm_R_pos ht
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg hs, abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
          Real.coe_toNNReal _ (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hm_R_pos ht (by linarith)) hs
      have hrpow_diff : |(w_k k x) ^ (-s) - (w_k k y) ^ (-s)| ≤
          s * m_R ^ (-s - 1) * H_w_R * dist x y ^ (γ : ℝ) := by
        have h1 := h_rpow_lip.dist_le_mul (w_k k x) hwx_lo (w_k k y) hwy_lo
        rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq] at h1
        exact h1.trans
          ((mul_le_mul_of_nonneg_left (hwk_hol_R₂ x hx y hy) (by positivity)).trans_eq (by ring))
      have hK_diff : |K x - K y| ≤ (CK_R : ℝ) * dist x y ^ (γ : ℝ) := by
        simpa [Real.dist_eq] using hCK_R.dist_le hxcb hycb
      have h_split : (μ * w_k k x - K x * (w_k k x) ^ (-s)) -
          (μ * w_k k y - K y * (w_k k y) ^ (-s)) =
          μ * (w_k k x - w_k k y) - (K x - K y) * (w_k k x) ^ (-s) -
            K y * ((w_k k x) ^ (-s) - (w_k k y) ^ (-s)) := by ring
      rw [h_split]
      have ht1 : |μ * (w_k k x - w_k k y)| ≤ μ * H_w_R * dist x y ^ (γ : ℝ) := by
        rw [abs_mul, abs_of_pos hμ_pos]
        exact (mul_le_mul_of_nonneg_left (hwk_hol_R₂ x hx y hy) hμ_pos.le).trans_eq (by ring)
      have ht2 : |(K x - K y) * (w_k k x) ^ (-s)| ≤
          (CK_R : ℝ) * m_R ^ (-s) * dist x y ^ (γ : ℝ) := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm_R_pos hwx_lo) _)]
        exact (mul_le_mul hK_diff
          (Real.rpow_le_rpow_of_nonpos hm_R_pos hwx_lo (neg_nonpos.mpr hs))
          (Real.rpow_nonneg (hm_R_pos.le.trans hwx_lo) _) (by positivity)).trans_eq (by ring)
      have ht3 : |K y * ((w_k k x) ^ (-s) - (w_k k y) ^ (-s))| ≤
          K_supR * (s * m_R ^ (-s - 1) * H_w_R) * dist x y ^ (γ : ℝ) := by
        rw [abs_mul, abs_of_pos (hK_pos y)]
        exact (mul_le_mul (hK_le_R y hycb) hrpow_diff (by positivity) hK_supR_pos.le).trans_eq
          (by ring)
      have htot := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2)) ht3)
      exact htot.trans_eq (by dsimp only [K_FR]; ring)
    obtain ⟨hc2_sup, hc2_hol⟩ :=
      hEst_c2 hR₃_gt2 hD_pos.le hM_FR_nn hK_FR_nn hwk_cd_R₃ hwk_abs hwk_Δ_bdd hΔ_hol_R₂
    have hR_eq : R₃ - 2 = (R_idx : ℝ) + 1 := by dsimp only [R₃]; ring
    rw [hR_eq] at hc2_sup hc2_hol
    refine ⟨fun x hx ↦
      hc1_on_R₂ x (closedBall_subset_closedBall (by dsimp only [R₃]; linarith) hx),
      hc2_sup, hc2_hol⟩
  choose M₁_seq M₂_seq K₂_seq h_seq_est using h_loc_bounds
  let u_sys : ℕ → EuclideanSpace ℝ (Fin (N₀ + 1)) → (Fin 1 → ℝ) := fun k x _ ↦ w_k k x
  have hu_sys_cd : ∀ k, ContDiffOn ℝ 2 (u_sys k) (ball 0 (L_seq k)) :=
    fun k ↦ contDiffOn_pi.mpr fun _ ↦ hw_k_cd k
  have hu_sys_pde : ∀ k, ∀ x ∈ ball 0 (L_seq k), ∀ i : Fin 1,
      Δ (fun y ↦ u_sys k y i) x = F_sys x (u_sys k x) i := fun k x hx _ ↦ by
    dsimp only [u_sys, F_sys]
    have hb := (hw_k_bounds k x (ball_subset_closedBall hx)).1
    rw [max_eq_left hb]
    linarith [hw_k_pde k x hx]
  have hu_sys_bdd : ∀ k, ∀ x ∈ ball 0 (L_seq k), ‖u_sys k x‖ ≤ D := fun k x hx ↦ by
    rw [pi_norm_le_iff_of_nonneg hD_pos.le]
    intro _
    dsimp only [u_sys]
    have hb := hw_k_bounds k x (ball_subset_closedBall hx)
    have hpos : 0 < w_k k x := lt_of_lt_of_le (mul_pos hd_pos (psiProfile_pos A B x)) hb.1
    rw [Real.norm_of_nonneg hpos.le]
    exact hb.2.trans ((mul_le_mul_of_nonneg_left (psiProfile_le_one hA_nn hB_nn x)
      hD_pos.le).trans_eq (mul_one D))
  obtain ⟨v_lim, φ_sub, hφ_mono, hv_cd, _, hv_pde, hv_unif⟩ :=
    exists_contDiff_two_wholeSpace_of_exhausting_balls hF_cont hL_top hu_sys_cd hu_sys_pde
      hu_sys_bdd hγ0
      (fun R_idx k hk x hx _ ↦ (h_seq_est R_idx k hk).1 x hx)
      (fun R_idx k hk x hx _ ↦ (h_seq_est R_idx k hk).2.1 x hx)
      (fun R_idx k hk _ ↦ (h_seq_est R_idx k hk).2.2)
  let w : EuclideanSpace ℝ (Fin (N₀ + 1)) → ℝ := fun x ↦ v_lim x 0
  have hw_cd : ContDiff ℝ 2 w := (contDiff_pi.mp hv_cd) 0
  have hw_bounds : ∀ x, d * psiProfile A B x ≤ w x ∧ w x ≤ D * psiProfile A B x := fun x ↦ by
    set R_x : ℝ := ‖x‖ + 1
    have hRx_pos : 0 < R_x := by positivity
    have hx_cb : x ∈ closedBall 0 R_x := by
      rw [mem_closedBall_zero_iff]
      dsimp only [R_x]; linarith
    have htend_pt : Tendsto (fun k ↦ w_k (φ_sub k) x) atTop (𝓝 (w x)) := by
      have h1 := ((hv_unif R_x hRx_pos).1.tendsto_at hx_cb)
      exact (continuous_apply (0 : Fin 1)).continuousAt.tendsto.comp h1
    have hev_in : ∀ᶠ k in atTop, x ∈ closedBall 0 (L_seq (φ_sub k)) := by
      filter_upwards [(tendsto_atTop.mp (hL_top.comp hφ_mono.tendsto_atTop) R_x)] with k hk
      exact closedBall_subset_closedBall hk hx_cb
    exact ⟨ge_of_tendsto htend_pt (hev_in.mono fun k hk ↦ (hw_k_bounds (φ_sub k) x hk).1),
      le_of_tendsto htend_pt (hev_in.mono fun k hk ↦ (hw_k_bounds (φ_sub k) x hk).2)⟩
  have hw_pos : ∀ x, 0 < w x :=
    fun x ↦ lt_of_lt_of_le (mul_pos hd_pos (psiProfile_pos A B x)) (hw_bounds x).1
  have hw_pde : ∀ x, -Δ w x + μ * w x = K x / (w x) ^ s := fun x ↦ by
    have hpde0 := hv_pde x 0
    change Δ w x = μ * w x - K x * (max (w x) (d * psiProfile A B x)) ^ (-s) at hpde0
    rw [max_eq_left (hw_bounds x).1, Real.rpow_neg (hw_pos x).le, ← div_eq_mul_inv] at hpde0
    linarith
  have hw_zero : Tendsto w (Filter.cocompact _) (nhds 0) := by
    have hbar_zero : Tendsto
        (fun x : EuclideanSpace ℝ (Fin (N₀ + 1)) ↦ D * psiProfile A B x)
        (Filter.cocompact _) (nhds 0) := by
      simpa using (tendsto_psiProfile_cocompact_zero hA_nn hB_nn hAB_pos).const_mul D
    exact squeeze_zero (fun x ↦ (hw_pos x).le) (fun x ↦ (hw_bounds x).2) hbar_zero
  have hw_sol : IsSingularEllipticSolution μ s K w := by
    rw [isSingularEllipticSolution_iff]
    exact ⟨hw_cd, hw_pos, hw_pde, hw_zero⟩
  have hw_psi : AsympEquiv w (psiProfile A B) := by
    rw [asympEquiv_iff_mul_bounds (psiProfile_pos A B)]
    exact ⟨d, D, hd_pos, hd_lt_D, hw_bounds⟩
  have hw_asymp : AsympEquiv w (expPowerWeight A B) :=
    hw_psi.trans (asympEquiv_psiProfile_expPowerWeight hA_nn hB_nn)
  refine ⟨w, hw_sol, hw_asymp, fun w' hw' ↦ ?_⟩
  rw [isSingularEllipticSolution_iff] at hw'
  obtain ⟨hw'_cd, hw'_pos, hw'_pde, hw'_zero⟩ := hw'
  ext x
  apply le_antisymm
  · exact le_of_singularElliptic_sub_super_tendsto_zero hs hμ_pos hK_pos hw_cd hw'_cd
      hw_pos hw'_pos (fun y ↦ (hw_pde y).ge) (fun y ↦ (hw'_pde y).le) hw_zero hw'_zero x
  · exact le_of_singularElliptic_sub_super_tendsto_zero hs hμ_pos hK_pos hw'_cd hw_cd
      hw'_pos hw_pos (fun y ↦ (hw'_pde y).ge) (fun y ↦ (hw_pde y).le) hw'_zero hw_zero x

end Papers.arxiv_2506_12426
