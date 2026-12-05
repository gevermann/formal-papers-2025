/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Liu, Juan J. Manfredi, Xiaodan Zhou,
   "Superposition Property in Disjoint Variables for the Infinity Laplace Equation",
   arXiv:2508.17106, https://arxiv.org/abs/2508.17106. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17106.Defs
public import Papers.arxiv_2508_17106.Operators
public import Papers.arxiv_2508_17106.TheoremOnSums

import PaperLib.Analysis.ParabolicViscosity.SemijetCalculus
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Superposition in Common Variables for Subadditive and Convex Elliptic Equations

Formalization of Section 3.2 (`\label{convex}`, lines 407--601) of Qing Liu, Juan J. Manfredi,
and Xiaodan Zhou, *Superposition Property in Disjoint Variables for the Infinity Laplace Equation*
(`arXiv:2508.17106v2`).

## Main declarations

* Theorem 2: `isViscositySubsolutionOn_add_of_subadditive`,
  `isViscositySupersolutionOn_add_of_superadditive`, `isViscositySolutionOn_add_of_additive`.
* Proposition 1: `isViscositySubsolutionOn_add_laplace`,
  `isViscositySupersolutionOn_add_laplace`, `isViscositySolutionOn_add_laplace`.
* Proposition 2: `isViscositySubsolutionOn_midpoint_of_convex`,
  `isDomainViscositySubsolutionOn_midpoint_of_convex`,
  `contDiffOn_midpoint_subsolution_of_convex`,
  `isViscositySubsolutionOn_of_contDiffOn_upwardClosed`.
* Caffarelli--Cabré (`\cite[Theorem 5.8]{CaCr}`) Hessian-only corollaries:
  `isViscositySubsolutionOn_midpoint_of_convex_hessian`,
  `isDomainViscositySubsolutionOn_midpoint_of_convex_hessian`.
* Joint non-vacuity witnesses: `isViscositySolutionOn_add_laplace_witness`,
  `isViscositySubsolutionOn_add_of_subadditive_witness`,
  `isViscositySubsolutionOn_midpoint_of_convex_witness`,
  `isDomainViscositySubsolutionOn_midpoint_of_convex_witness`,
  `isViscositySubsolutionOn_midpoint_of_convex_hessian_witness`.

## Source correspondence (`2509010Revision.tex`, lines 407--601)

* Proposition 1 (`\label{Lapsup}`, lines 416--504): `isViscositySubsolutionOn_add_laplace`,
  `isViscositySupersolutionOn_add_laplace`, `isViscositySolutionOn_add_laplace`.
* Theorem 2 (`\label{super-common}`, lines 515--553): `isViscositySubsolutionOn_add_of_subadditive`,
  `isViscositySupersolutionOn_add_of_superadditive`, `isViscositySolutionOn_add_of_additive`
  (line 550 gives the limit `f(x_0) + g(x_0)`).
* Caffarelli--Cabré (`\cite[Theorem 5.8]{CaCr}`, lines 566--572):
  `isViscositySubsolutionOn_midpoint_of_convex_hessian`,
  `isDomainViscositySubsolutionOn_midpoint_of_convex_hessian`.
* Proposition 2 (`\label{prop-convex}`, lines 574--601, `\eqref{convexL}` at line 577):
  `isViscositySubsolutionOn_midpoint_of_convex`,
  `isDomainViscositySubsolutionOn_midpoint_of_convex`,
  `contDiffOn_midpoint_subsolution_of_convex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17106

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient MatrixOrder RealInnerProductSpace

/-! ### Section 1: Doubling-of-Variables Engine on Open Euclidean Domains -/

section DoublingEngine

private lemma toEuclideanCLM_spatialHessianMatrix {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ φ) 0 x) =
      TauCeti.hessianOperator φ x := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  rw [hv]; simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (v.ofLp j • ·) ?_
  ext i; rw [Matrix.toEuclideanCLM_apply_apply, TauCeti.hessianOperator_single_apply hφ i j]
  simp [TauCeti.PDE.spatialHessianMatrix_apply]

private lemma closedUpperSemijet_mono_open {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U Ω : Set E} (hU : IsOpen U) (hsub : U ⊆ Ω)
    {u : E → ℝ} {x p : E} {X : E →L[ℝ] E}
    (h : (p, X) ∈ TauCeti.PDE.closedUpperSemijet U u x) :
    (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x := by
  rw [TauCeti.PDE.mem_closedUpperSemijet_iff] at h ⊢
  rcases h with ⟨hxU, hX, xs, ps, Xs, hjet, hxs, hus, hps, hXs⟩
  refine ⟨hsub hxU, hX, xs, ps, Xs, fun k ↦ ?_, hxs, hus, hps, hXs⟩
  have hk := TauCeti.PDE.mem_upperSemijet_iff.mp (hjet k)
  rw [TauCeti.PDE.mem_upperSemijet_iff]
  refine ⟨hsub hk.1, hk.2.1, fun ε hε ↦ ?_⟩
  rw [nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hk.1) hsub)]
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hk.1)] at hk; exact hk.2.2 ε hε

private lemma contDiff_quarticSub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₀ : E) : ContDiff ℝ ⊤ (fun x : E ↦ ‖x - x₀‖ ^ 4) := by
  rw [show (fun x : E ↦ ‖x - x₀‖ ^ 4) = fun x ↦ (⟪x - x₀, x - x₀⟫_ℝ) ^ 2 from
    funext fun x ↦ by rw [real_inner_self_eq_norm_sq]; ring]
  exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).pow 2

private lemma gradient_quarticSub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x₀ x : E) :
    ∇ (fun y : E ↦ ‖y - x₀‖ ^ 4) x = (4 * ‖x - x₀‖ ^ 2) • (x - x₀) := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ‖x - x₀‖ ^ 2) (‖x - x₀‖ ^ 2) := by
    simpa [pow_one] using hasDerivAt_pow 2 (‖x - x₀‖ ^ 2)
  have hcomp := hpow.comp_hasGradientAt (g := fun y : E ↦ ‖y - x₀‖ ^ 2)
    (TauCeti.hasGradientAt_norm_sq_sub x₀ x)
  rw [show (fun t : ℝ ↦ t ^ 2) ∘ (fun y : E ↦ ‖y - x₀‖ ^ 2) = fun y ↦ ‖y - x₀‖ ^ 4 from
    funext fun y ↦ by simp; ring] at hcomp
  rw [hcomp.gradient, smul_smul]; congr 1; ring

private lemma hessianOperator_quarticSub_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x₀ : E) :
    TauCeti.hessianOperator (fun y : E ↦ ‖y - x₀‖ ^ 4) x₀ = 0 := by
  rw [← TauCeti.fderiv_gradient, show ∇ (fun y : E ↦ ‖y - x₀‖ ^ 4) =
    fun x ↦ (4 * ‖x - x₀‖ ^ 2) • (x - x₀) from funext (gradient_quarticSub x₀)]
  have hcd : ContDiff ℝ ⊤ (fun x : E ↦ 4 * ‖x - x₀‖ ^ 2) := by
    have h1 : ContDiff ℝ ⊤ (fun x : E ↦ 4 * ⟪x - x₀, x - x₀⟫_ℝ) := contDiff_const.mul
      ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))
    simpa [real_inner_self_eq_norm_sq] using h1
  have hsmul : HasFDerivAt (fun x : E ↦ (4 * ‖x - x₀‖ ^ 2) • (x - x₀))
      ((4 * ‖x₀ - x₀‖ ^ 2) • ContinuousLinearMap.id ℝ E +
        (fderiv ℝ (fun x : E ↦ 4 * ‖x - x₀‖ ^ 2) x₀).smulRight (x₀ - x₀)) x₀ :=
    (hcd.differentiable (by simp) x₀).hasFDerivAt.smul ((hasFDerivAt_id x₀).sub_const x₀)
  rw [hsmul.fderiv]; simp

private def diffWithLp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    WithLp 2 (E × E) →L[ℝ] E where
  toFun z := (WithLp.ofLp z).1 - (WithLp.ofLp z).2
  map_add' _ _ := by simp [sub_add_sub_comm]
  map_smul' _ _ := by simp [smul_sub]
  cont := (continuous_fst.sub continuous_snd).comp (WithLp.prod_continuous_ofLp 2 E E)

private lemma doubling_of_variables_closedUpperSemijet {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : UpperSemicontinuousOn u Ω) (hv : UpperSemicontinuousOn v Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hmax : IsLocalMaxOn (fun x ↦ u x + v x - φ x) Ω x₀) :
    ∃ (N : ℕ) (xs ys ξs ηs ps : ℕ → EuclideanSpace ℝ (Fin n))
      (Xs Ys Hs : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      Tendsto xs atTop (𝓝 x₀) ∧ Tendsto ys atTop (𝓝 x₀) ∧
      Tendsto ps atTop (𝓝 (∇ φ x₀)) ∧ Tendsto Hs atTop (𝓝 (TauCeti.hessianOperator φ x₀)) ∧
      (∀ k ≥ N, xs k ∈ Ω ∧ ys k ∈ Ω ∧ (Hs k).IsSymmetric ∧
        (ξs k + ps k, Xs k + Hs k) ∈ TauCeti.PDE.closedUpperSemijet Ω u (xs k) ∧
        (ηs k, Ys k) ∈ TauCeti.PDE.closedUpperSemijet Ω v (ys k) ∧
        ξs k + ηs k = 0 ∧ ∀ ζ : EuclideanSpace ℝ (Fin n), ⟪(Xs k + Ys k) ζ, ζ⟫_ℝ ≤ 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨r₂, hr₂, hloc⟩ := Metric.mem_nhdsWithin_iff.mp hmax
  set r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  have hr_lt : r < min r₁ r₂ := half_lt_self (lt_min hr₁ hr₂)
  set K : Set E := Metric.closedBall x₀ r
  have hK_Ω : K ⊆ Ω :=
    (Metric.closedBall_subset_ball (hr_lt.trans_le (min_le_left r₁ r₂))).trans hball₁
  have hK_max : ∀ x ∈ K, u x + v x - φ x ≤ u x₀ + v x₀ - φ x₀ := fun x hx ↦
    hloc ⟨Metric.closedBall_subset_ball (hr_lt.trans_le (min_le_right r₁ r₂)) hx, hK_Ω hx⟩
  set φ₁ : E → ℝ := fun x ↦ φ x + ‖x - x₀‖ ^ 4
  have hφ₁_cd : ContDiffOn ℝ 2 φ₁ Ω :=
    hφ.add ((contDiff_quarticSub x₀).of_le (by simp)).contDiffOn
  have hw_strict : ∀ x ∈ K, x ≠ x₀ → u x + v x - φ₁ x < u x₀ + v x₀ - φ₁ x₀ := fun x hx hne ↦ by
    have h4 : 0 < ‖x - x₀‖ ^ 4 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 4
    have hm := hK_max x hx
    simp only [φ₁, sub_self, norm_zero, zero_pow (by decide : 4 ≠ 0), add_zero] at hm ⊢
    linarith
  have huφ₁_usc : UpperSemicontinuousOn (fun x ↦ u x - φ₁ x) K := by
    rw [show (fun x ↦ u x - φ₁ x) = fun x ↦ u x + (-φ₁ x) from funext fun _ ↦ sub_eq_add_neg _ _]
    exact (hu.mono hK_Ω).add (hφ₁_cd.continuousOn.mono hK_Ω).neg.upperSemicontinuousOn
  have hv_usc : UpperSemicontinuousOn v K := hv.mono hK_Ω
  have hK_cpt : IsCompact K := isCompact_closedBall x₀ r
  have hKK_cpt : IsCompact (K ×ˢ K) := hK_cpt.prod hK_cpt
  have hKK_mem₀ : (x₀, x₀) ∈ K ×ˢ K := ⟨mem_closedBall_self hr.le, mem_closedBall_self hr.le⟩
  let Φ : ℕ → E × E → ℝ := fun k z ↦
    (u z.1 - φ₁ z.1) + v z.2 - ((k + 1 : ℝ) / 2) * ‖z.1 - z.2‖ ^ 2
  have hΦ_usc : ∀ k, UpperSemicontinuousOn (Φ k) (K ×ˢ K) := fun k ↦ by
    have h1 := huφ₁_usc.comp continuous_fst.continuousOn fun _ (hz : _ ∈ K ×ˢ K) ↦ hz.1
    have h2 := hv_usc.comp continuous_snd.continuousOn fun _ (hz : _ ∈ K ×ˢ K) ↦ hz.2
    have h3 : Continuous (fun z : E × E ↦ -(((k + 1 : ℝ) / 2) * ‖z.1 - z.2‖ ^ 2)) :=
      (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2)).neg
    rw [show Φ k = fun z ↦ (u z.1 - φ₁ z.1 + v z.2) +
        (-(((k + 1 : ℝ) / 2) * ‖z.1 - z.2‖ ^ 2)) from funext fun z ↦ sub_eq_add_neg _ _]
    exact (h1.add h2).add h3.continuousOn.upperSemicontinuousOn
  choose zSeq hz_mem hz_max using fun k : ℕ ↦ (hΦ_usc k).exists_isMaxOn ⟨_, hKK_mem₀⟩ hKK_cpt
  let xs : ℕ → E := fun k ↦ (zSeq k).1; let ys : ℕ → E := fun k ↦ (zSeq k).2
  obtain ⟨M₁, hM₁⟩ := huφ₁_usc.bddAbove_of_isCompact hK_cpt
  obtain ⟨M₂, hM₂⟩ := hv_usc.bddAbove_of_isCompact hK_cpt
  have hz_lim : Tendsto zSeq atTop (𝓝 (x₀, x₀)) := by
    by_contra hnot
    rw [_root_.tendsto_nhds] at hnot; push Not at hnot
    obtain ⟨s, hs_open, hs_mem, hfreq⟩ := hnot
    obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hfreq)
    obtain ⟨zLim, hzLim_mem, ρ, hρ_mono, hzLim_lim⟩ :=
      hKK_cpt.tendsto_subseq (fun j ↦ hz_mem (ψ j))
    let σ : ℕ → ℕ := ψ ∘ ρ
    have hσ_mono : StrictMono σ := hψ_mono.comp hρ_mono
    have hzLim_ne : zLim ≠ (x₀, x₀) := fun h ↦ by
      obtain ⟨j, hj⟩ := (hzLim_lim.eventually (hs_open.mem_nhds (h ▸ hs_mem))).exists
      exact hψ (ρ j) hj
    let w₀ : ℝ := u x₀ + v x₀ - φ₁ x₀
    have hbound : ∀ k : ℕ, ((k + 1 : ℝ) / 2) * ‖xs k - ys k‖ ^ 2 ≤ M₁ + M₂ - w₀ := fun k ↦ by
      have h0 : Φ k (x₀, x₀) ≤ Φ k (zSeq k) := hz_max k hKK_mem₀
      dsimp only [Φ] at h0
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero] at h0
      have h1 := hM₁ (mem_image_of_mem _ (hz_mem k).1)
      have h2 := hM₂ (mem_image_of_mem _ (hz_mem k).2)
      dsimp only [xs, ys, w₀]; linarith
    have hdist_lim : Tendsto (fun j ↦ ‖xs (σ j) - ys (σ j)‖ ^ 2) atTop (𝓝 0) := by
      have hC_lim : Tendsto (fun j ↦ 2 * max (M₁ + M₂ - w₀) 0 / ((σ j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC_lim
        (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      have hkpos : (0 : ℝ) < (σ j : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hkpos]; linarith [(hbound (σ j)).trans (le_max_left _ 0)]
    have hxLim_eq_yLim : zLim.1 = zLim.2 := by
      have hlim' := (((continuous_fst.sub continuous_snd).norm.pow 2).tendsto zLim).comp hzLim_lim
      exact sub_eq_zero.mp
        (norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hlim' hdist_lim)))
    have hxσ_lim : Tendsto (fun j ↦ xs (σ j)) atTop (𝓝[K] zLim.1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_fst.continuousAt.tendsto.comp hzLim_lim) (.of_forall fun j ↦ (hz_mem (σ j)).1)
    have hyσ_lim : Tendsto (fun j ↦ ys (σ j)) atTop (𝓝[K] zLim.1) := by
      rw [hxLim_eq_yLim]
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_snd.continuousAt.tendsto.comp hzLim_lim) (.of_forall fun j ↦ (hz_mem (σ j)).2)
    have hw_le : w₀ ≤ u zLim.1 + v zLim.1 - φ₁ zLim.1 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev₁ := hxσ_lim.eventually
        (huφ₁_usc zLim.1 hzLim_mem.1 (u zLim.1 - φ₁ zLim.1 + ε / 2) (by linarith))
      have hev₂ := hyσ_lim.eventually (hv_usc zLim.1 hzLim_mem.1 (v zLim.1 + ε / 2) (by linarith))
      obtain ⟨j, hj₁, hj₂⟩ := (hev₁.and hev₂).exists
      have h0 : Φ (σ j) (x₀, x₀) ≤ Φ (σ j) (zSeq (σ j)) := hz_max (σ j) hKK_mem₀
      have hnn : 0 ≤ (((σ j : ℝ) + 1) / 2) * ‖xs (σ j) - ys (σ j)‖ ^ 2 := by positivity
      dsimp only [Φ] at h0
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero] at h0
      dsimp only [xs, ys, w₀] at hj₁ hj₂ hnn ⊢; linarith
    have hxLim_eq_x₀ : zLim.1 = x₀ := by
      by_contra hne; linarith [hw_strict zLim.1 hzLim_mem.1 hne]
    exact hzLim_ne (Prod.ext hxLim_eq_x₀ (hxLim_eq_yLim.symm.trans hxLim_eq_x₀))
  have hxs_lim : Tendsto xs atTop (𝓝 x₀) := continuous_fst.continuousAt.tendsto.comp hz_lim
  have hys_lim : Tendsto ys atTop (𝓝 x₀) := continuous_snd.continuousAt.tendsto.comp hz_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hxs_lim.eventually (Metric.ball_mem_nhds x₀ hr)).and
    (hys_lim.eventually (Metric.ball_mem_nhds x₀ hr)))
  have hball_Ω : Metric.ball x₀ r ⊆ Ω := Metric.ball_subset_closedBall.trans hK_Ω
  let ψ : ℕ → WithLp 2 (E × E) → ℝ := fun k z ↦
    ((k + 1 : ℝ) / 2) * ‖(WithLp.ofLp z).1 - (WithLp.ofLp z).2‖ ^ 2
  have hψ_cd : ∀ k, ContDiff ℝ ⊤ (ψ k) := fun k ↦ by
    rw [show ψ k = fun z ↦ ((k + 1 : ℝ) / 2) * ⟪diffWithLp E z, diffWithLp E z⟫_ℝ from
      funext fun z ↦ by simp [ψ, diffWithLp]]
    exact contDiff_const.mul ((diffWithLp E).contDiff.inner ℝ (diffWithLp E).contDiff)
  have hstep : ∀ k : ℕ, ∃ (X Y : E →L[ℝ] E),
      ((if k ≥ N then (∇ (fun x ↦ ψ k (WithLp.toLp 2 (x, ys k))) (xs k) + ∇ φ₁ (xs k),
        X + TauCeti.hessianOperator φ₁ (xs k)) else (0, 0)) ∈
          TauCeti.PDE.closedUpperSemijet Ω u (xs k) ∨ k < N) ∧
      ((∇ (fun y ↦ ψ k (WithLp.toLp 2 (xs k, y))) (ys k), Y) ∈
        TauCeti.PDE.closedUpperSemijet Ω v (ys k) ∨ k < N) ∧
      ((∀ ζ : E, ⟪(X + Y) ζ, ζ⟫_ℝ ≤ 0) ∨ k < N) := fun k ↦ by
    by_cases hk : k ≥ N
    · have hmax_k : IsLocalMaxOn (fun z ↦ disjointSum (fun x ↦ u x - φ₁ x) v z - ψ k z)
          (prodDomain (Metric.ball x₀ r) (Metric.ball x₀ r)) (WithLp.toLp 2 (xs k, ys k)) :=
        eventually_nhdsWithin_of_forall fun z hz ↦ by
          rw [mem_prodDomain_iff] at hz
          simpa [disjointSum_apply, ψ, Φ] using
            hz_max k ⟨Metric.ball_subset_closedBall hz.1, Metric.ball_subset_closedBall hz.2⟩
      obtain ⟨X, Y, hXjet, hYjet, hquad, _⟩ := theoremOnSums Metric.isOpen_ball
        Metric.isOpen_ball (huφ₁_usc.mono Metric.ball_subset_closedBall)
        (hv_usc.mono Metric.ball_subset_closedBall) (hN k hk).1 (hN k hk).2
        ((hψ_cd k).of_le (by simp)).contDiffAt hmax_k zero_lt_one
      refine ⟨X, Y, Or.inl ?_, Or.inl (closedUpperSemijet_mono_open Metric.isOpen_ball hball_Ω
        hYjet), Or.inl fun ζ ↦ ?_⟩
      · simp only [hk, ↓reduceIte]
        have hφ₁_at : ContDiffAt ℝ 2 φ₁ (xs k) :=
          hφ₁_cd.contDiffAt (hΩ.mem_nhds (hball_Ω (hN k hk).1))
        obtain ⟨Xmat, hXmat⟩ : ∃ Xmat, Matrix.toEuclideanCLM (𝕜 := ℝ) Xmat = X :=
          ⟨_, (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply X⟩
        rw [← hXmat] at hXjet ⊢
        have hshift := (TauCeti.PDE.mem_ellipticSuperjetClosure_add_iff hφ₁_at).mp
          ((mem_ellipticSuperjetClosure_iff_mem_closedUpperSemijet (hN k hk).1).mpr hXjet)
        rw [show (fun x ↦ (u x - φ₁ x) + φ₁ x) = u from funext fun _ ↦ sub_add_cancel _ _]
          at hshift
        have hclm := mem_closedUpperSemijet_of_mem_ellipticSuperjetClosure (hN k hk).1 hshift
        rw [map_add, toEuclideanCLM_spatialHessianMatrix hφ₁_at] at hclm
        exact closedUpperSemijet_mono_open Metric.isOpen_ball hball_Ω hclm
      · have hZp : TauCeti.hessianOperator (ψ k) (WithLp.toLp 2 (xs k, ys k))
            (WithLp.toLp 2 (ζ, ζ)) = 0 :=
          hessianOperator_apply_of_add_smul_eq ((hψ_cd k).of_le (by simp)).contDiffAt
            fun t z ↦ by
              simp only [ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
                Prod.smul_fst, Prod.smul_snd]
              rw [show (WithLp.ofLp z).1 + t • ζ - ((WithLp.ofLp z).2 + t • ζ) =
                (WithLp.ofLp z).1 - (WithLp.ofLp z).2 by abel]
        have hq := (hquad ζ ζ).2
        simp only [hZp, inner_zero_left, inner_zero_right, mul_zero, add_zero] at hq
        simpa [add_apply, inner_add_left] using hq
    · exact ⟨0, 0, Or.inr (Nat.lt_of_not_ge hk), Or.inr (Nat.lt_of_not_ge hk),
        Or.inr (Nat.lt_of_not_ge hk)⟩
  choose Xs Ys hXsYs using hstep
  have hφ_at_x₀ := hφ.contDiffAt (hΩ.mem_nhds hx₀)
  have hφ₁_at_x₀ := hφ₁_cd.contDiffAt (hΩ.mem_nhds hx₀)
  have hg_at_x₀ : ContDiffAt ℝ 2 _ x₀ := ((contDiff_quarticSub x₀).of_le (by simp)).contDiffAt
  have hgrad_x₀ : ∇ φ₁ x₀ = ∇ φ x₀ := by
    rw [show φ₁ = φ + fun y : E ↦ ‖y - x₀‖ ^ 4 from rfl,
      TauCeti.gradient_add (hφ_at_x₀.differentiableAt (by norm_num))
        (hg_at_x₀.differentiableAt (by norm_num)),
      gradient_quarticSub, sub_self, norm_zero, sq, mul_zero, smul_zero, add_zero]
  have hhess_x₀ : TauCeti.hessianOperator φ₁ x₀ = TauCeti.hessianOperator φ x₀ := by
    have hev : ∇ φ₁ =ᶠ[𝓝 x₀] ∇ φ + ∇ (fun y : E ↦ ‖y - x₀‖ ^ 4) := by
      filter_upwards [hΩ.mem_nhds hx₀] with y hy
      exact TauCeti.gradient_add ((hφ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))
        ((contDiff_quarticSub x₀).differentiable (by simp) y)
    have hsum := hφ_at_x₀.hasFDerivAt_gradient.add hg_at_x₀.hasFDerivAt_gradient
    rw [hessianOperator_quarticSub_self, add_zero] at hsum
    rw [← TauCeti.fderiv_gradient]
    exact (hsum.congr_of_eventuallyEq hev).fderiv
  refine ⟨N, xs, ys, fun k ↦ ∇ (fun x ↦ ψ k (WithLp.toLp 2 (x, ys k))) (xs k),
    fun k ↦ ∇ (fun y ↦ ψ k (WithLp.toLp 2 (xs k, y))) (ys k), fun k ↦ ∇ φ₁ (xs k),
    Xs, Ys, fun k ↦ TauCeti.hessianOperator φ₁ (xs k), hxs_lim, hys_lim, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [← hgrad_x₀]
    exact (hφ₁_at_x₀.gradient_right (m := 1) le_rfl).continuousAt.tendsto.comp hxs_lim
  · rw [← hhess_x₀]
    exact (hφ₁_at_x₀.contDiffAt_hessianOperator (m := 0) le_rfl).continuousAt.tendsto.comp hxs_lim
  · have hk_not : ¬ k < N := not_lt_of_ge hk
    have hφ₁_k := hφ₁_cd.contDiffAt (hΩ.mem_nhds (hball_Ω (hN k hk).1))
    refine ⟨hball_Ω (hN k hk).1, hball_Ω (hN k hk).2,
      hφ₁_k.isSelfAdjoint_hessianOperator.isSymmetric, ?_, ?_, ?_,
      (hXsYs k).2.2.resolve_right hk_not⟩
    · simpa [hk, hk_not] using (hXsYs k).1
    · simpa [hk_not] using (hXsYs k).2.1
    · have h1 : ∇ (fun x ↦ ψ k (WithLp.toLp 2 (x, ys k))) (xs k) = (k + 1 : ℝ) • (xs k - ys k) := by
        rw [show (fun x ↦ ψ k (WithLp.toLp 2 (x, ys k))) =
            (((k + 1 : ℝ) / 2) • fun x : E ↦ ‖x - ys k‖ ^ 2) from rfl,
          TauCeti.gradient_const_smul, conj_trivial, TauCeti.gradient_norm_sq_sub, smul_smul]
        congr 1; ring
      have h2 : ∇ (fun y ↦ ψ k (WithLp.toLp 2 (xs k, y))) (ys k) = (k + 1 : ℝ) • (ys k - xs k) := by
        rw [show (fun y ↦ ψ k (WithLp.toLp 2 (xs k, y))) =
            (((k + 1 : ℝ) / 2) • fun y : E ↦ ‖y - xs k‖ ^ 2) from
              funext fun y ↦ by simp [ψ, norm_sub_rev],
          TauCeti.gradient_const_smul, conj_trivial, TauCeti.gradient_norm_sq_sub, smul_smul]
        congr 1; ring
      dsimp only; rw [h1, h2, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]

end DoublingEngine

/-! ### Section 2: Theorem 2, Proposition 1, and Proposition 2 -/

section CommonSuperposition

private lemma continuousOn_const_op {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {L : E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × (E →L[ℝ] E) ↦ L q.1 q.2)
      (Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}))
    {f : E → ℝ} (hf : ContinuousOn f Ω) :
    ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.2.1 q.2.2 - f q.1)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) :=
  (hL.comp continuous_snd.continuousOn fun _ (hq : _ ∈ Ω ×ˢ Set.univ ×ˢ _) ↦ ⟨trivial, hq.2.2⟩).sub
    (hf.comp continuous_fst.continuousOn fun _ (hq : _ ∈ Ω ×ˢ Set.univ ×ˢ _) ↦ hq.1)

private lemma isSymmetric_smul_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} {X : E →L[ℝ] E} (hX : X.IsSymmetric) : (c • X).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, real_inner_smul_left, real_inner_smul_right]
  exact congrArg (c * ·) (hX v w)

private lemma isSymmetric_neg_clm' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : E →L[ℝ] E} (hX : X.IsSymmetric) : (-X).IsSymmetric := by
  simpa using isSymmetric_smul_clm (c := -1) hX

private lemma doubling_subsolution_limit {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {L : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ L q.1 q.2)
      (Set.univ ×ˢ {X | X.IsSymmetric}))
    {c : ℝ} (hc : 0 < c) {f g u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu_usc : UpperSemicontinuousOn u Ω) (hv_usc : UpperSemicontinuousOn v Ω)
    (hstep_le : ∀ {x₀ : EuclideanSpace ℝ (Fin n)}, x₀ ∈ Ω →
      ∀ (N : ℕ) (xs ys ξs ηs ps : ℕ → EuclideanSpace ℝ (Fin n))
        (Xs Ys Hs : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ k ≥ N, xs k ∈ Ω ∧ ys k ∈ Ω ∧ (Hs k).IsSymmetric ∧
        (ξs k + ps k, Xs k + Hs k) ∈ TauCeti.PDE.closedUpperSemijet Ω u (xs k) ∧
        (ηs k, Ys k) ∈ TauCeti.PDE.closedUpperSemijet Ω v (ys k) ∧
        ξs k + ηs k = 0 ∧ ∀ ζ : EuclideanSpace ℝ (Fin n), ⟪(Xs k + Ys k) ζ, ζ⟫_ℝ ≤ 0) →
      ∀ k ≥ N, L (c • ps k) (c • Hs k) ≤ f (xs k) + g (ys k)) :
    IsViscositySubsolutionOn Ω (fun x ξ X ↦ L ξ X - (f x + g x))
      (fun x ↦ c * (u x + v x)) := by
  have hw_usc : UpperSemicontinuousOn (fun x ↦ c * (u x + v x)) Ω :=
    (continuous_const_smul c).comp_upperSemicontinuousOn (hu_usc.add hv_usc)
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc.le
  refine isViscositySubsolutionOn_iff.mpr ⟨hw_usc, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c⁻¹ * φ x
  have hmax' : IsLocalMaxOn (fun x ↦ u x + v x - ψ x) Ω x₀ :=
    Filter.Eventually.mono hmax fun x hx ↦ by
      dsimp only [ψ] at hx ⊢
      have h := mul_le_mul_of_nonneg_left hx (inv_pos.mpr hc).le
      rw [mul_sub, mul_sub, inv_mul_cancel_left₀ hc.ne', inv_mul_cancel_left₀ hc.ne'] at h
      exact h
  obtain ⟨N, xs, ys, ξs, ηs, ps, Xs, Ys, Hs, hxs, hys, hps, hHs, hstep⟩ :=
    doubling_of_variables_closedUpperSemijet hΩ hu_usc hv_usc hx₀ (contDiffOn_const.mul hφ) hmax'
  have hφ_at := hφ.contDiffAt (hΩ.mem_nhds hx₀)
  have hψ_grad : ∇ ψ x₀ = c⁻¹ • ∇ φ x₀ := by
    rw [show ψ = c⁻¹ • φ from rfl, TauCeti.gradient_const_smul, conj_trivial]
  have hψ_hess : TauCeti.hessianOperator ψ x₀ = c⁻¹ • TauCeti.hessianOperator φ x₀ := by
    rw [← TauCeti.fderiv_gradient,
      show ∇ ψ = c⁻¹ • ∇ φ from funext fun x ↦ by
        change ∇ (c⁻¹ • φ) x = (c⁻¹ • ∇ φ) x
        rw [TauCeti.gradient_const_smul, conj_trivial]; rfl]
    exact (hφ_at.hasFDerivAt_gradient.const_smul c⁻¹).fderiv
  have hshift := tendsto_add_atTop_nat N
  have hps_lim : Tendsto (fun k ↦ c • ps (k + N)) atTop (𝓝 (∇ φ x₀)) := by
    have h1 := (hps.comp hshift).const_smul c
    change Tendsto (fun k ↦ c • ps (k + N)) atTop (𝓝 (c • ∇ ψ x₀)) at h1
    simpa [hψ_grad, smul_smul, mul_inv_cancel₀ hc.ne'] using h1
  have hHs_lim : Tendsto (fun k ↦ c • Hs (k + N)) atTop (𝓝 (TauCeti.hessianOperator φ x₀)) := by
    have h1 := (hHs.comp hshift).const_smul c
    change Tendsto (fun k ↦ c • Hs (k + N)) atTop (𝓝 (c • TauCeti.hessianOperator ψ x₀)) at h1
    simpa [hψ_hess, smul_smul, mul_inv_cancel₀ hc.ne'] using h1
  have hq_lim : Tendsto (fun k ↦ (c • ps (k + N), c • Hs (k + N))) atTop
      (𝓝[Set.univ ×ˢ {X | X.IsSymmetric}] (∇ φ x₀, TauCeti.hessianOperator φ x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hps_lim.prodMk_nhds hHs_lim)
      (.of_forall fun k ↦
        ⟨trivial, isSymmetric_smul_clm (hstep (k + N) (Nat.le_add_left N k)).2.2.1⟩)
  have hL_lim := (hL_cont.continuousWithinAt
    ⟨trivial, hφ_at.isSelfAdjoint_hessianOperator.isSymmetric⟩).tendsto.comp hq_lim
  have hfg_lim :=
    ((hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hxs.comp hshift) (.of_forall fun k ↦ (hstep (k + N) (Nat.le_add_left N k)).1))).add
    ((hg x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hys.comp hshift) (.of_forall fun k ↦ (hstep (k + N) (Nat.le_add_left N k)).2.1)))
  linarith [le_of_tendsto_of_tendsto hL_lim hfg_lim
    (.of_forall fun k ↦ hstep_le hx₀ N xs ys ξs ηs ps Xs Ys Hs hstep (k + N) (Nat.le_add_left N k))]

/-- **Theorem 2**: for a continuous elliptic operator `L(ξ, X)` satisfying
subadditivity `L (ξ + η) (X + Y) ≤ L ξ X + L η Y` on symmetric operators, if `u` and `v` are
viscosity subsolutions of `L(∇u, ∇²u) = f` and `L(∇v, ∇²v) = g` on open `Ω` (`f, g ∈ C(Ω)`),
then `u + v` is a viscosity subsolution of `L(∇w, ∇²w) = f + g` on `Ω`. -/
theorem isViscositySubsolutionOn_add_of_subadditive {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {L : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ L q.1 q.2)
      (Set.univ ×ˢ {X | X.IsSymmetric}))
    (hL_ellip : IsEllipticOp (fun _ ξ X ↦ L ξ X))
    (hL_sub : ∀ (ξ η : EuclideanSpace ℝ (Fin n))
      (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → Y.IsSymmetric → L (ξ + η) (X + Y) ≤ L ξ X + L η Y)
    {f g u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySubsolutionOn Ω (fun x ξ X ↦ L ξ X - f x) u)
    (hv : IsViscositySubsolutionOn Ω (fun x ξ X ↦ L ξ X - g x) v) :
    IsViscositySubsolutionOn Ω (fun x ξ X ↦ L ξ X - (f x + g x)) (fun x ↦ u x + v x) := by
  have hu_jet := (isViscositySubsolutionOn_iff_closedUpperSemijet hΩ
    (continuousOn_const_op hL_cont hf)).mp hu |>.2
  have hv_jet := (isViscositySubsolutionOn_iff_closedUpperSemijet hΩ
    (continuousOn_const_op hL_cont hg)).mp hv |>.2
  simpa only [one_mul] using doubling_subsolution_limit hΩ hL_cont one_pos hf hg
    (isViscositySubsolutionOn_iff.mp hu).1 (isViscositySubsolutionOn_iff.mp hv).1
    fun _ N xs ys ξs ηs ps Xs Ys Hs hstep k hk ↦ by
      obtain ⟨hxk, hyk, hHs_symm, hjet_u, hjet_v, hξη, hXY⟩ := hstep k hk
      have hXHs_symm := (TauCeti.PDE.mem_closedUpperSemijet_iff.mp hjet_u).2.1
      have hYs_symm := (TauCeti.PDE.mem_closedUpperSemijet_iff.mp hjet_v).2.1
      have hle_op := isEllipticOp_iff.mp hL_ellip 0 (ps k) (Hs k) ((Xs k + Hs k) + Ys k)
        hHs_symm (hXHs_symm.add hYs_symm) fun ζ ↦ by
          have h1 := hXY ζ
          simp only [add_apply, inner_add_left] at h1 ⊢; linarith
      have hsub_op : L (ps k) ((Xs k + Hs k) + Ys k) ≤
          L (ξs k + ps k) (Xs k + Hs k) + L (ηs k) (Ys k) := by
        calc L (ps k) ((Xs k + Hs k) + Ys k)
            = L ((ξs k + ps k) + ηs k) ((Xs k + Hs k) + Ys k) := by
                rw [show (ξs k + ps k) + ηs k = ps k by rw [add_right_comm, hξη, zero_add]]
          _ ≤ L (ξs k + ps k) (Xs k + Hs k) + L (ηs k) (Ys k) :=
                hL_sub (ξs k + ps k) (ηs k) (Xs k + Hs k) (Ys k) hXHs_symm hYs_symm
      have hu_k : L (ξs k + ps k) (Xs k + Hs k) - f (xs k) ≤ 0 :=
        hu_jet (xs k) hxk (ξs k + ps k) (Xs k + Hs k) hjet_u
      have hv_k : L (ηs k) (Ys k) - g (ys k) ≤ 0 := hv_jet (ys k) hyk (ηs k) (Ys k) hjet_v
      simp only [one_smul]; linarith

/-- **Theorem 2 (supersolution dual)**: under superadditivity `L ξ X + L η Y ≤ L (ξ + η) (X + Y)`
on symmetric operators, the sum of viscosity supersolutions of `L(∇u, ∇²u) = f` and
`L(∇v, ∇²v) = g` is a viscosity supersolution of `L(∇w, ∇²w) = f + g`. -/
theorem isViscositySupersolutionOn_add_of_superadditive {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {L : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ L q.1 q.2)
      (Set.univ ×ˢ {X | X.IsSymmetric}))
    (hL_ellip : IsEllipticOp (fun _ ξ X ↦ L ξ X))
    (hL_sup : ∀ (ξ η : EuclideanSpace ℝ (Fin n))
      (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → Y.IsSymmetric → L ξ X + L η Y ≤ L (ξ + η) (X + Y))
    {f g u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySupersolutionOn Ω (fun x ξ X ↦ L ξ X - f x) u)
    (hv : IsViscositySupersolutionOn Ω (fun x ξ X ↦ L ξ X - g x) v) :
    IsViscositySupersolutionOn Ω (fun x ξ X ↦ L ξ X - (f x + g x)) (fun x ↦ u x + v x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let L' : E → (E →L[ℝ] E) → ℝ := fun ξ X ↦ -L (-ξ) (-X)
  have hL'_cont : ContinuousOn (fun q : E × (E →L[ℝ] E) ↦ L' q.1 q.2)
      (Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) :=
    (hL_cont.comp (f := fun q : E × (E →L[ℝ] E) ↦ (-q.1, -q.2))
      (continuous_fst.neg.prodMk continuous_snd.neg).continuousOn
      fun _ (hq : _ ∈ Set.univ ×ˢ _) ↦ ⟨trivial, isSymmetric_neg_clm' hq.2⟩).neg
  have hL'_sub : ∀ (ξ η : E) (X Y : E →L[ℝ] E), X.IsSymmetric → Y.IsSymmetric →
      L' (ξ + η) (X + Y) ≤ L' ξ X + L' η Y := fun ξ η X Y hX hY ↦ by
    have h := hL_sup (-ξ) (-η) (-X) (-Y) (isSymmetric_neg_clm' hX) (isSymmetric_neg_clm' hY)
    simp only [L', neg_add] at h ⊢; linarith
  have hu' : IsViscositySubsolutionOn Ω (fun x ξ X ↦ L' ξ X - (-f x)) (-u) := by
    simpa [L', sub_eq_add_neg, neg_sub] using isViscositySupersolutionOn_iff_neg.mp hu
  have hv' : IsViscositySubsolutionOn Ω (fun x ξ X ↦ L' ξ X - (-g x)) (-v) := by
    simpa [L', sub_eq_add_neg, neg_sub] using isViscositySupersolutionOn_iff_neg.mp hv
  have hsum := isViscositySubsolutionOn_add_of_subadditive hΩ hL'_cont
    (by simpa [L'] using hL_ellip.neg_dual) hL'_sub hf.neg hg.neg hu' hv'
  rw [isViscositySupersolutionOn_iff_neg,
    show -(fun x ↦ u x + v x) = fun x ↦ (-u) x + (-v) x from funext fun _ ↦ by simp; ring,
    show (fun x ξ X ↦ -(L (-ξ) (-X) - (f x + g x))) =
      fun x ξ X ↦ L' ξ X - ((-f) x + (-g) x) from funext fun _ ↦ funext fun _ ↦
        funext fun _ ↦ by simp [L']; ring]
  exact hsum

/-- **Theorem 2 (solution case)**: if `L(ξ, X)` is continuous, elliptic, and additive on
`ℝⁿ × 𝒮ⁿ`, then the sum of viscosity solutions of `L(∇u, ∇²u) = f` and `L(∇v, ∇²v) = g` is a
viscosity solution of `L(∇w, ∇²w) = f + g`. -/
theorem isViscositySolutionOn_add_of_additive {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {L : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ L q.1 q.2)
      (Set.univ ×ˢ {X | X.IsSymmetric}))
    (hL_ellip : IsEllipticOp (fun _ ξ X ↦ L ξ X))
    (hL_add : ∀ (ξ η : EuclideanSpace ℝ (Fin n))
      (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → Y.IsSymmetric → L (ξ + η) (X + Y) = L ξ X + L η Y)
    {f g u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySolutionOn Ω (fun x ξ X ↦ L ξ X - f x) u)
    (hv : IsViscositySolutionOn Ω (fun x ξ X ↦ L ξ X - g x) v) :
    IsViscositySolutionOn Ω (fun x ξ X ↦ L ξ X - (f x + g x)) (fun x ↦ u x + v x) :=
  isViscositySolutionOn_iff.mpr
    ⟨isViscositySubsolutionOn_add_of_subadditive hΩ hL_cont hL_ellip
      (fun ξ η X Y hX hY ↦ (hL_add ξ η X Y hX hY).le) hf hg
      (isViscositySolutionOn_iff.mp hu).1 (isViscositySolutionOn_iff.mp hv).1,
     isViscositySupersolutionOn_add_of_superadditive hΩ hL_cont hL_ellip
      (fun ξ η X Y hX hY ↦ (hL_add ξ η X Y hX hY).ge) hf hg
      (isViscositySolutionOn_iff.mp hu).2 (isViscositySolutionOn_iff.mp hv).2⟩

private lemma continuousOn_neg_traceCLM {n : ℕ} :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
        -TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin n)) q.2)
      (Set.univ ×ˢ {X | X.IsSymmetric}) :=
  ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp continuous_snd).neg.continuousOn

private lemma isEllipticOp_neg_traceCLM {n : ℕ} :
    IsEllipticOp (fun (_ _ : EuclideanSpace ℝ (Fin n)) X ↦
      -TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin n)) X) := by
  simpa [laplaceOp_apply] using isEllipticOp_laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ)

private lemma laplaceOp_zero_eq {n : ℕ} :
    (fun (x _ : EuclideanSpace ℝ (Fin n)) X ↦
      -TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin n)) X - (0 : EuclideanSpace ℝ (Fin n) → ℝ) x) =
      laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by ext; simp [laplaceOp_apply]

/-- **Proposition 1 (`\label{Lapsup}`, subsolution)**: the sum of two viscosity subsolutions of
`-\Delta u = 0` on an open set `Ω ⊆ ℝⁿ` is a viscosity subsolution of `-\Delta w = 0`. -/
theorem isViscositySubsolutionOn_add_laplace {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySubsolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ)) u)
    (hv : IsViscositySubsolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ)) v) :
    IsViscositySubsolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ))
      (fun x ↦ u x + v x) := by
  rw [← laplaceOp_zero_eq] at hu hv
  have h := isViscositySubsolutionOn_add_of_subadditive hΩ continuousOn_neg_traceCLM
    isEllipticOp_neg_traceCLM (fun _ _ _ _ _ _ ↦ by simp)
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) Ω)
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) Ω) hu hv
  rw [isViscositySubsolutionOn_iff] at h ⊢
  refine ⟨h.1, fun x hx φ hφ hmax ↦ ?_⟩
  have hle := h.2 x hx φ hφ hmax
  simp only [laplaceOp_apply, Pi.zero_apply, sub_zero]
  linarith

/-- **Proposition 1 (`\label{Lapsup}`, supersolution)**: the sum of two viscosity supersolutions of
`-\Delta u = 0` on an open set `Ω ⊆ ℝⁿ` is a viscosity supersolution of `-\Delta w = 0`. -/
theorem isViscositySupersolutionOn_add_laplace {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySupersolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ)) u)
    (hv : IsViscositySupersolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ)) v) :
    IsViscositySupersolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ))
      (fun x ↦ u x + v x) := by
  rw [← laplaceOp_zero_eq] at hu hv
  have h := isViscositySupersolutionOn_add_of_superadditive hΩ continuousOn_neg_traceCLM
    isEllipticOp_neg_traceCLM (fun _ _ _ _ _ _ ↦ by simp)
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) Ω)
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) Ω) hu hv
  rw [isViscositySupersolutionOn_iff] at h ⊢
  refine ⟨h.1, fun x hx φ hφ hmax ↦ ?_⟩
  have hle := h.2 x hx φ hφ hmax
  simp only [laplaceOp_apply, Pi.zero_apply, sub_zero]
  linarith

/-- **Proposition 1 (`\label{Lapsup}`, solution)**: the sum of two viscosity solutions of
`-\Delta u = 0` on an open set `Ω ⊆ ℝⁿ` is a viscosity solution of `-\Delta w = 0`. -/
theorem isViscositySolutionOn_add_laplace {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ)) u)
    (hv : IsViscositySolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ)) v) :
    IsViscositySolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ)) (fun x ↦ u x + v x) :=
  isViscositySolutionOn_iff.mpr
    ⟨isViscositySubsolutionOn_add_laplace hΩ
      (isViscositySolutionOn_iff.mp hu).1 (isViscositySolutionOn_iff.mp hv).1,
     isViscositySupersolutionOn_add_laplace hΩ
      (isViscositySolutionOn_iff.mp hu).2 (isViscositySolutionOn_iff.mp hv).2⟩

/-- **Proposition 2**: for a continuous elliptic operator
`L(ξ, X)` satisfying midpoint convexity
`L ((1/2) • (ξ + η)) ((1/2) • (X + Y)) ≤ (1/2) * L ξ X + (1/2) * L η Y` on symmetric operators,
if `u, v` are viscosity subsolutions of `L(∇u, ∇²u) = 0` on open `Ω`, then `(u + v) / 2` is also a
viscosity subsolution of `L(∇w, ∇²w) = 0`. -/
theorem isViscositySubsolutionOn_midpoint_of_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {L : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ L q.1 q.2)
      (Set.univ ×ˢ {X | X.IsSymmetric}))
    (hL_ellip : IsEllipticOp (fun _ ξ X ↦ L ξ X))
    (hL_mid : ∀ (ξ η : EuclideanSpace ℝ (Fin n))
      (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → Y.IsSymmetric →
      L ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) ≤
        (1 / 2 : ℝ) * L ξ X + (1 / 2 : ℝ) * L η Y)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySubsolutionOn Ω (fun _ ξ X ↦ L ξ X) u)
    (hv : IsViscositySubsolutionOn Ω (fun _ ξ X ↦ L ξ X) v) :
    IsViscositySubsolutionOn Ω (fun _ ξ X ↦ L ξ X) (fun x ↦ (u x + v x) / 2) := by
  have hL_cont3 := continuousOn_const_op hL_cont
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) Ω)
  have hu_jet := (isViscositySubsolutionOn_iff_closedUpperSemijet hΩ (by simpa using hL_cont3)).mp
    hu |>.2
  have hv_jet := (isViscositySubsolutionOn_iff_closedUpperSemijet hΩ (by simpa using hL_cont3)).mp
    hv |>.2
  have hres := doubling_subsolution_limit hΩ hL_cont (by norm_num : (0 : ℝ) < 1 / 2)
    (f := fun _ ↦ 0) (g := fun _ ↦ 0) continuousOn_const continuousOn_const
    (isViscositySubsolutionOn_iff.mp hu).1 (isViscositySubsolutionOn_iff.mp hv).1
    fun _ N xs ys ξs ηs ps Xs Ys Hs hstep k hk ↦ by
      obtain ⟨hxk, hyk, hHs_symm, hjet_u, hjet_v, hξη, hXY⟩ := hstep k hk
      have hXHs_symm := (TauCeti.PDE.mem_closedUpperSemijet_iff.mp hjet_u).2.1
      have hYs_symm := (TauCeti.PDE.mem_closedUpperSemijet_iff.mp hjet_v).2.1
      have hle_op := isEllipticOp_iff.mp hL_ellip 0 ((1 / 2 : ℝ) • ps k)
        ((1 / 2 : ℝ) • Hs k) ((1 / 2 : ℝ) • ((Xs k + Hs k) + Ys k))
        (isSymmetric_smul_clm hHs_symm) (isSymmetric_smul_clm (hXHs_symm.add hYs_symm)) fun ζ ↦ by
          have h1 := hXY ζ
          simp only [smul_apply, add_apply, real_inner_smul_left, inner_add_left] at h1 ⊢
          nlinarith
      have hmid_op : L ((1 / 2 : ℝ) • ps k) ((1 / 2 : ℝ) • ((Xs k + Hs k) + Ys k)) ≤
          (1 / 2 : ℝ) * L (ξs k + ps k) (Xs k + Hs k) + (1 / 2 : ℝ) * L (ηs k) (Ys k) := by
        calc L ((1 / 2 : ℝ) • ps k) ((1 / 2 : ℝ) • ((Xs k + Hs k) + Ys k))
            = L ((1 / 2 : ℝ) • ((ξs k + ps k) + ηs k))
                ((1 / 2 : ℝ) • ((Xs k + Hs k) + Ys k)) := by
                rw [show (ξs k + ps k) + ηs k = ps k by rw [add_right_comm, hξη, zero_add]]
          _ ≤ (1 / 2 : ℝ) * L (ξs k + ps k) (Xs k + Hs k) + (1 / 2 : ℝ) * L (ηs k) (Ys k) :=
                hL_mid (ξs k + ps k) (ηs k) (Xs k + Hs k) (Ys k) hXHs_symm hYs_symm
      have hu_k : L (ξs k + ps k) (Xs k + Hs k) ≤ 0 :=
        hu_jet (xs k) hxk (ξs k + ps k) (Xs k + Hs k) hjet_u
      have hv_k : L (ηs k) (Ys k) ≤ 0 := hv_jet (ys k) hyk (ηs k) (Ys k) hjet_v
      linarith
  simpa [div_eq_inv_mul] using hres

/-- Classical $C^2$ midpoint subsolution closure on a convex Hessian domain `S`. -/
theorem contDiffOn_midpoint_subsolution_of_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {S : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S)
    {L : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_mid : ∀ (ξ η : EuclideanSpace ℝ (Fin n))
      (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → Y.IsSymmetric → X ∈ S → Y ∈ S →
      L ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) ≤
        (1 / 2 : ℝ) * L ξ X + (1 / 2 : ℝ) * L η Y)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hu_S : ∀ x ∈ Ω, TauCeti.hessianOperator u x ∈ S)
    (hv_S : ∀ x ∈ Ω, TauCeti.hessianOperator v x ∈ S)
    (hu_sub : ∀ x ∈ Ω, L (∇ u x) (TauCeti.hessianOperator u x) ≤ 0)
    (hv_sub : ∀ x ∈ Ω, L (∇ v x) (TauCeti.hessianOperator v x) ≤ 0) :
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (u x + v x) / 2
    ContDiffOn ℝ 2 w Ω ∧ (∀ x ∈ Ω, TauCeti.hessianOperator w x ∈ S) ∧
      ∀ x ∈ Ω, L (∇ w x) (TauCeti.hessianOperator w x) ≤ 0 := by
  intro w
  have hw_cd : ContDiffOn ℝ 2 w Ω := (hu_cd.add hv_cd).div_const 2
  have hgrad_w : ∀ x ∈ Ω, ∇ w x = (1 / 2 : ℝ) • (∇ u x + ∇ v x) := fun x hx ↦ by
    rw [show w = (1 / 2 : ℝ) • (u + v) from funext fun _ ↦ by simp [w]; ring,
      TauCeti.gradient_const_smul, conj_trivial,
      TauCeti.gradient_add ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
        ((hv_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))]
  have hhess_w : ∀ x ∈ Ω, TauCeti.hessianOperator w x =
      (1 / 2 : ℝ) • (TauCeti.hessianOperator u x + TauCeti.hessianOperator v x) := fun x hx ↦ by
    have hev : ∇ w =ᶠ[𝓝 x] (1 / 2 : ℝ) • (∇ u + ∇ v) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ hgrad_w y hy
    have hfd := ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).hasFDerivAt_gradient.add
      (hv_cd.contDiffAt (hΩ.mem_nhds hx)).hasFDerivAt_gradient).const_smul (1 / 2 : ℝ)
    rw [← TauCeti.fderiv_gradient]
    exact (hfd.congr_of_eventuallyEq hev).fderiv
  refine ⟨hw_cd, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hhess_w x hx, smul_add]
    exact hS (hu_S x hx) (hv_S x hx) (by norm_num) (by norm_num) (by norm_num)
  · rw [hgrad_w x hx, hhess_w x hx]
    have hmid := hL_mid (∇ u x) (∇ v x) (TauCeti.hessianOperator u x) (TauCeti.hessianOperator v x)
      (hu_cd.contDiffAt (hΩ.mem_nhds hx)).isSelfAdjoint_hessianOperator.isSymmetric
      (hv_cd.contDiffAt (hΩ.mem_nhds hx)).isSelfAdjoint_hessianOperator.isSymmetric
      (hu_S x hx) (hv_S x hx)
    linarith [hu_sub x hx, hv_sub x hx]

/-- Classical $C^2$ consistency on an upward-closed domain `S` of symmetric operators. -/
theorem isViscositySubsolutionOn_of_contDiffOn_upwardClosed {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {S : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hS_up : ∀ X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      X.IsSymmetric → Y.IsSymmetric → X ∈ S →
      (∀ v : EuclideanSpace ℝ (Fin n), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → Y ∈ S)
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL : IsEllipticOpOn S L) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω)
    (hu_S : ∀ x ∈ Ω, TauCeti.hessianOperator u x ∈ S)
    (hle : ∀ x ∈ Ω, L x (∇ u x) (TauCeti.hessianOperator u x) ≤ 0) :
    IsViscositySubsolutionOn Ω L u := by
  refine isViscositySubsolutionOn_iff.mpr
    ⟨hu.continuousOn.upperSemicontinuousOn, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  have hu_at := hu.contDiffAt (hΩ.mem_nhds hx₀)
  have hφ_at := hφ.contDiffAt (hΩ.mem_nhds hx₀)
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y + (u x₀ - φ x₀)
  have htouch : TauCeti.PDE.TouchesFromAboveOn Ω u ψ x₀ :=
    TauCeti.PDE.touchesFromAboveOn_iff.mpr
      ⟨hx₀, by simp [ψ], Filter.Eventually.mono hmax fun y hy ↦ by dsimp only [ψ]; linarith⟩
  obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ
    hu_at (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn (hφ_at.add contDiffAt_const) htouch)
  rw [show ∇ ψ x₀ = ∇ φ x₀ from by simp only [ψ, gradient, fderiv_add_const]] at hgrad
  rw [show TauCeti.hessianOperator ψ x₀ = TauCeti.hessianOperator φ x₀ from by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ ψ = ∇ φ from funext fun _ ↦ by simp only [ψ, gradient, fderiv_add_const]]] at hhess
  have hφ_S := hS_up _ _ hu_at.isSelfAdjoint_hessianOperator.isSymmetric
    hφ_at.isSelfAdjoint_hessianOperator.isSymmetric (hu_S x₀ hx₀) hhess
  exact (isEllipticOpOn_iff.mp hL x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀)
    (TauCeti.hessianOperator u x₀) hφ_at.isSelfAdjoint_hessianOperator.isSymmetric
    hu_at.isSelfAdjoint_hessianOperator.isSymmetric hφ_S (hu_S x₀ hx₀) hhess).trans
    (hgrad ▸ hle x₀ hx₀)

private lemma mem_closedUpperSemijet_domain_sublevel {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hS_up : ∀ X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      X.IsSymmetric → Y.IsSymmetric → X ∈ S →
      (∀ v : EuclideanSpace ℝ (Fin n), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → Y ∈ S)
    {L : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ L q.1 q.2)
      (Set.univ ×ˢ ({X | X.IsSymmetric} ∩ S)))
    (hS_coercive : ∀ (p : EuclideanSpace ℝ (Fin n))
      (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → X ∉ S →
      ∃ Y ∈ S, Y.IsSymmetric ∧ (∀ v : EuclideanSpace ℝ (Fin n), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) ∧
        0 < L p Y)
    (hS_closed_sublevel : IsClosed
      {q : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) |
        q.2.IsSymmetric ∧ q.2 ∈ S ∧ L q.1 q.2 ≤ 0})
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsDomainViscositySubsolutionOn S Ω (fun _ ξ X ↦ L ξ X) w)
    {x p : EuclideanSpace ℝ (Fin n)}
    {X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hq : (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω w x) :
    X.IsSymmetric ∧ X ∈ S ∧ L p X ≤ 0 := by
  have hL_cont3 : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ L q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ ({T | T.IsSymmetric} ∩ S)) :=
    hL_cont.comp continuous_snd.continuousOn fun _ hq' ↦ ⟨trivial, hq'.2.2⟩
  have hjet : ∀ {x' p' : EuclideanSpace ℝ (Fin n)}
      {X' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)},
      (p', X') ∈ TauCeti.PDE.upperSemijet Ω w x' → X'.IsSymmetric ∧ X' ∈ S ∧ L p' X' ≤ 0 := by
    intro x' p' X' hq'
    have hx' : x' ∈ Ω := (TauCeti.PDE.mem_upperSemijet_iff.mp hq').1
    have hX'_symm : X'.IsSymmetric := (TauCeti.PDE.mem_upperSemijet_iff.mp hq').2.1
    have hX'_S : X' ∈ S := by
      by_contra hnot
      obtain ⟨Y, hY_S, hY_symm, hXY, hLY⟩ := hS_coercive p' X' hX'_symm hnot
      have hqY := TauCeti.PDE.upperSemijet_mono_right hq' hY_symm hXY
      have hle := mem_upperSemijet_le_of_isDomainViscositySubsolutionOn hS_up hL_cont3 hw hx'
        hqY hY_S
      linarith
    exact ⟨hX'_symm, hX'_S,
      mem_upperSemijet_le_of_isDomainViscositySubsolutionOn hS_up hL_cont3 hw hx' hq' hX'_S⟩
  rcases TauCeti.PDE.mem_closedUpperSemijet_iff.mp hq with
    ⟨_, _, xs, ps, Xs, hmem, _, _, hps, hXs⟩
  exact hS_closed_sublevel.mem_of_tendsto (hps.prodMk_nhds hXs)
    (.of_forall fun k ↦ hjet (hmem k))

/-- **Domain-restricted Proposition 2**: for an open convex upward-closed
Hessian domain `S` and a continuous elliptic operator `L(ξ, X)` on `ℝⁿ × (𝒮ⁿ ∩ S)` that is
midpoint-convex on `S`, coercive across `∂S`, and has a closed nonpositive sublevel set, if `u, v`
are domain-restricted viscosity subsolutions of `L(∇u, ∇²u) = 0` on open `Ω`, then `(u + v) / 2`
is also a domain-restricted viscosity subsolution of `L(∇w, ∇²w) = 0`. -/
theorem isDomainViscositySubsolutionOn_midpoint_of_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {S : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_up : ∀ X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      X.IsSymmetric → Y.IsSymmetric → X ∈ S →
      (∀ v : EuclideanSpace ℝ (Fin n), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → Y ∈ S)
    {L : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ L q.1 q.2)
      (Set.univ ×ˢ ({X | X.IsSymmetric} ∩ S)))
    (hL_ellip : IsEllipticOpOn S (fun _ ξ X ↦ L ξ X))
    (hL_mid : ∀ (ξ η : EuclideanSpace ℝ (Fin n))
      (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → Y.IsSymmetric → X ∈ S → Y ∈ S →
      L ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) ≤
        (1 / 2 : ℝ) * L ξ X + (1 / 2 : ℝ) * L η Y)
    (hS_coercive : ∀ (p : EuclideanSpace ℝ (Fin n))
      (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → X ∉ S →
      ∃ Y ∈ S, Y.IsSymmetric ∧ (∀ v : EuclideanSpace ℝ (Fin n), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) ∧
        0 < L p Y)
    (hS_closed_sublevel : IsClosed
      {q : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) |
        q.2.IsSymmetric ∧ q.2 ∈ S ∧ L q.1 q.2 ≤ 0})
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsDomainViscositySubsolutionOn S Ω (fun _ ξ X ↦ L ξ X) u)
    (hv : IsDomainViscositySubsolutionOn S Ω (fun _ ξ X ↦ L ξ X) v) :
    IsDomainViscositySubsolutionOn S Ω (fun _ ξ X ↦ L ξ X) (fun x ↦ (u x + v x) / 2) := by
  have hu_usc : UpperSemicontinuousOn u Ω := (isDomainViscositySubsolutionOn_iff.mp hu).1
  have hv_usc : UpperSemicontinuousOn v Ω := (isDomainViscositySubsolutionOn_iff.mp hv).1
  have hw_usc : UpperSemicontinuousOn (fun x ↦ (u x + v x) / 2) Ω := by
    rw [show (fun x ↦ (u x + v x) / 2) = fun x ↦ (1 / 2 : ℝ) * (u x + v x) from
      funext fun _ ↦ by ring]
    exact (continuous_const_smul (1 / 2 : ℝ)).comp_upperSemicontinuousOn (hu_usc.add hv_usc)
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by norm_num)
  refine isDomainViscositySubsolutionOn_iff.mpr ⟨hw_usc, fun x₀ hx₀ φ hφ hφ_S hmax ↦ ?_⟩
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 2 * φ x
  have hmax' : IsLocalMaxOn (fun x ↦ u x + v x - ψ x) Ω x₀ :=
    Filter.Eventually.mono hmax fun x hx ↦ by
      dsimp only [ψ] at hx ⊢; linarith
  obtain ⟨N, xs, ys, ξs, ηs, ps, Xs, Ys, Hs, _, _, hps, hHs, hstep⟩ :=
    doubling_of_variables_closedUpperSemijet hΩ hu_usc hv_usc hx₀ (contDiffOn_const.mul hφ) hmax'
  have hφ_at := hφ.contDiffAt (hΩ.mem_nhds hx₀)
  have hψ_grad : ∇ ψ x₀ = (2 : ℝ) • ∇ φ x₀ := by
    rw [show ψ = (2 : ℝ) • φ from rfl, TauCeti.gradient_const_smul, conj_trivial]
  have hψ_hess : TauCeti.hessianOperator ψ x₀ = (2 : ℝ) • TauCeti.hessianOperator φ x₀ := by
    rw [← TauCeti.fderiv_gradient,
      show ∇ ψ = (2 : ℝ) • ∇ φ from funext fun x ↦ by
        change ∇ ((2 : ℝ) • φ) x = ((2 : ℝ) • ∇ φ) x
        rw [TauCeti.gradient_const_smul, conj_trivial]; rfl]
    exact (hφ_at.hasFDerivAt_gradient.const_smul (2 : ℝ)).fderiv
  have hshift := tendsto_add_atTop_nat N
  have hps_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) • ps (k + N)) atTop (𝓝 (∇ φ x₀)) := by
    have h1 := (hps.comp hshift).const_smul (1 / 2 : ℝ)
    change Tendsto (fun k ↦ (1 / 2 : ℝ) • ps (k + N)) atTop (𝓝 ((1 / 2 : ℝ) • ∇ ψ x₀)) at h1
    simpa [hψ_grad, smul_smul] using h1
  have hHs_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) • Hs (k + N)) atTop
      (𝓝 (TauCeti.hessianOperator φ x₀)) := by
    have h1 := (hHs.comp hshift).const_smul (1 / 2 : ℝ)
    change Tendsto (fun k ↦ (1 / 2 : ℝ) • Hs (k + N)) atTop
      (𝓝 ((1 / 2 : ℝ) • TauCeti.hessianOperator ψ x₀)) at h1
    simpa [hψ_hess, smul_smul] using h1
  have hev_H : ∀ᶠ k in atTop, (1 / 2 : ℝ) • Hs (k + N) ∈ S :=
    hHs_lim.eventually (hS_open.mem_nhds hφ_S)
  have hq_lim : Tendsto (fun k ↦ ((1 / 2 : ℝ) • ps (k + N), (1 / 2 : ℝ) • Hs (k + N))) atTop
      (𝓝[Set.univ ×ˢ ({X | X.IsSymmetric} ∩ S)] (∇ φ x₀, TauCeti.hessianOperator φ x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hps_lim.prodMk_nhds hHs_lim)
      (hev_H.mono fun k hkS ↦
        ⟨trivial, isSymmetric_smul_clm (hstep (k + N) (Nat.le_add_left N k)).2.2.1, hkS⟩)
  have hev_le : ∀ᶠ k in atTop, L ((1 / 2 : ℝ) • ps (k + N)) ((1 / 2 : ℝ) • Hs (k + N)) ≤ 0 :=
    hev_H.mono fun k hkS ↦ by
      obtain ⟨_, _, hHm_symm, hjet_u, hjet_v, hξη, hXY⟩ := hstep (k + N) (Nat.le_add_left N k)
      obtain ⟨hXHm_symm, hXHm_S, hu_m⟩ :=
        mem_closedUpperSemijet_domain_sublevel hS_up hL_cont hS_coercive hS_closed_sublevel hu
          hjet_u
      obtain ⟨hYm_symm, hYm_S, hv_m⟩ :=
        mem_closedUpperSemijet_domain_sublevel hS_up hL_cont hS_coercive hS_closed_sublevel hv
          hjet_v
      have hmid_S : (1 / 2 : ℝ) • ((Xs (k + N) + Hs (k + N)) + Ys (k + N)) ∈ S := by
        rw [smul_add]
        exact hS_conv hXHm_S hYm_S (by norm_num) (by norm_num) (by norm_num)
      have hle_op := isEllipticOpOn_iff.mp hL_ellip 0 ((1 / 2 : ℝ) • ps (k + N))
        ((1 / 2 : ℝ) • Hs (k + N)) ((1 / 2 : ℝ) • ((Xs (k + N) + Hs (k + N)) + Ys (k + N)))
        (isSymmetric_smul_clm hHm_symm) (isSymmetric_smul_clm (hXHm_symm.add hYm_symm))
        hkS hmid_S fun ζ ↦ by
          have h1 := hXY ζ
          simp only [smul_apply, add_apply, real_inner_smul_left, inner_add_left] at h1 ⊢
          nlinarith
      have hmid_op : L ((1 / 2 : ℝ) • ps (k + N))
            ((1 / 2 : ℝ) • ((Xs (k + N) + Hs (k + N)) + Ys (k + N))) ≤
          (1 / 2 : ℝ) * L (ξs (k + N) + ps (k + N)) (Xs (k + N) + Hs (k + N)) +
            (1 / 2 : ℝ) * L (ηs (k + N)) (Ys (k + N)) := by
        calc L ((1 / 2 : ℝ) • ps (k + N))
              ((1 / 2 : ℝ) • ((Xs (k + N) + Hs (k + N)) + Ys (k + N)))
            = L ((1 / 2 : ℝ) • ((ξs (k + N) + ps (k + N)) + ηs (k + N)))
                ((1 / 2 : ℝ) • ((Xs (k + N) + Hs (k + N)) + Ys (k + N))) := by
                rw [show (ξs (k + N) + ps (k + N)) + ηs (k + N) = ps (k + N) by
                  rw [add_right_comm, hξη, zero_add]]
          _ ≤ (1 / 2 : ℝ) * L (ξs (k + N) + ps (k + N)) (Xs (k + N) + Hs (k + N)) +
                (1 / 2 : ℝ) * L (ηs (k + N)) (Ys (k + N)) :=
                hL_mid _ _ _ _ hXHm_symm hYm_symm hXHm_S hYm_S
      linarith
  exact le_of_tendsto ((hL_cont.continuousWithinAt
    ⟨trivial, hφ_at.isSelfAdjoint_hessianOperator.isSymmetric, hφ_S⟩).tendsto.comp hq_lim) hev_le

/-- **Caffarelli--Cabré Hessian-only midpoint corollary (`\cite[Theorem 5.8]{CaCr}`)**: for a
continuous degenerate-elliptic midpoint-convex operator `L : 𝒮ⁿ → ℝ` independent of the gradient,
if `u, v` are viscosity subsolutions of `L(∇²u) = 0` on open `Ω`, then `(u + v) / 2` is also a
viscosity subsolution of `L(∇²w) = 0`. -/
theorem isViscositySubsolutionOn_midpoint_of_convex_hessian {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {L : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : ContinuousOn L {X | X.IsSymmetric})
    (hL_ellip : IsEllipticOp (fun (_ _ : EuclideanSpace ℝ (Fin n)) X ↦ L X))
    (hL_mid : ∀ X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      X.IsSymmetric → Y.IsSymmetric →
      L ((1 / 2 : ℝ) • (X + Y)) ≤ (1 / 2 : ℝ) * L X + (1 / 2 : ℝ) * L Y)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySubsolutionOn Ω (fun _ _ X ↦ L X) u)
    (hv : IsViscositySubsolutionOn Ω (fun _ _ X ↦ L X) v) :
    IsViscositySubsolutionOn Ω (fun _ _ X ↦ L X) (fun x ↦ (u x + v x) / 2) :=
  isViscositySubsolutionOn_midpoint_of_convex hΩ
    (L := fun _ X ↦ L X)
    (hL_cont.comp continuous_snd.continuousOn fun _ hq ↦ hq.2)
    hL_ellip (fun _ _ X Y hX hY ↦ hL_mid X Y hX hY) hu hv

/-- **Domain-restricted Caffarelli--Cabré Hessian-only midpoint corollary**: for an open convex
upward-closed Hessian domain `S` and a continuous degenerate-elliptic midpoint-convex operator
`L : 𝒮ⁿ ∩ S → ℝ` that is coercive across `∂S` with closed nonpositive sublevel set, if `u, v` are
domain-restricted viscosity subsolutions of `L(∇²u) = 0` on open `Ω`, then `(u + v) / 2` is also a
domain-restricted viscosity subsolution of `L(∇²w) = 0`. -/
theorem isDomainViscositySubsolutionOn_midpoint_of_convex_hessian {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {S : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_up : ∀ X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      X.IsSymmetric → Y.IsSymmetric → X ∈ S →
      (∀ v : EuclideanSpace ℝ (Fin n), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → Y ∈ S)
    {L : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : ContinuousOn L ({X | X.IsSymmetric} ∩ S))
    (hL_ellip : IsEllipticOpOn S (fun (_ _ : EuclideanSpace ℝ (Fin n)) X ↦ L X))
    (hL_mid : ∀ X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      X.IsSymmetric → Y.IsSymmetric → X ∈ S → Y ∈ S →
      L ((1 / 2 : ℝ) • (X + Y)) ≤ (1 / 2 : ℝ) * L X + (1 / 2 : ℝ) * L Y)
    (hS_coercive : ∀ X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      X.IsSymmetric → X ∉ S →
      ∃ Y ∈ S, Y.IsSymmetric ∧ (∀ v : EuclideanSpace ℝ (Fin n), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) ∧
        0 < L Y)
    (hS_closed_sublevel : IsClosed
      {X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) |
        X.IsSymmetric ∧ X ∈ S ∧ L X ≤ 0})
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsDomainViscositySubsolutionOn S Ω (fun _ _ X ↦ L X) u)
    (hv : IsDomainViscositySubsolutionOn S Ω (fun _ _ X ↦ L X) v) :
    IsDomainViscositySubsolutionOn S Ω (fun _ _ X ↦ L X) (fun x ↦ (u x + v x) / 2) :=
  isDomainViscositySubsolutionOn_midpoint_of_convex hΩ hS_open hS_conv hS_up
    (L := fun _ X ↦ L X)
    (hL_cont.comp continuous_snd.continuousOn fun _ hq ↦ hq.2)
    hL_ellip (fun _ _ X Y hX hY hXS hYS ↦ hL_mid X Y hX hY hXS hYS)
    (fun _ X hX hnot ↦ hS_coercive X hX hnot)
    (hS_closed_sublevel.preimage continuous_snd) hu hv

end CommonSuperposition

/-! ### Section 3: Non-Degenerate Joint Non-Vacuity Witnesses -/

section Witnesses

private lemma contDiff_quadForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) : ContDiff ℝ ⊤ (fun x : E ↦ (1 / 2 : ℝ) * ⟪A x, x⟫_ℝ) :=
  contDiff_const.mul (A.contDiff.inner ℝ contDiff_id)

private lemma gradient_quadForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hA : A.IsSymmetric) (x : E) :
    ∇ (fun y : E ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ) x = A x := by
  have hfd : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ)
      ((InnerProductSpace.toDual ℝ E) (A x)) x := by
    have h1 := ((A.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    linarith [show ⟪A x, v⟫_ℝ = ⟪x, A v⟫_ℝ from hA x v, real_inner_comm (A v) x]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma hessianOperator_quadForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hA : A.IsSymmetric) (x : E) :
    TauCeti.hessianOperator (fun y : E ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ) x = A := by
  rw [← TauCeti.fderiv_gradient,
    show ∇ (fun y : E ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ) = A from funext (gradient_quadForm hA)]
  exact A.hasFDerivAt.fderiv

private lemma isSymmetric_toEuclideanCLM_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h01 : M 0 1 = M 1 0) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).IsSymmetric := by
  have hM : M.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01]
  have hlin := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  intro v w
  simpa only [← Matrix.toEuclideanCLM_apply, ContinuousLinearMap.coe_coe] using hlin v w

private lemma traceCLM_toEuclideanCLM_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
      M 0 0 + M 1 1 := by
  rw [TauCeti.traceCLM_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_apply]
  rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct]

private lemma traceCLM_id_fin2 :
    TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = 2 := by
  have h : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), 0; 0, 1] := by
    ext x i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  rw [h, traceCLM_toEuclideanCLM_fin2]; norm_num

private lemma quadForm_diag_eq (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (a / 2) * (x 0) ^ 2 + (b / 2) * (x 1) ^ 2 =
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) !![a, 0; 0, b] x, x⟫_ℝ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma norm_sq_toEuclideanCLM_diag (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) !![a, 0; 0, b] x‖ ^ 2 =
      a ^ 2 * (x 0) ^ 2 + b ^ 2 * (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma quadForm_harmV_eq (x : EuclideanSpace ℝ (Fin 2)) :
    x 0 * x 1 =
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) !![(0 : ℝ), 1; 1, 0] x, x⟫_ℝ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Non-degenerate joint non-vacuity witness for Proposition 1: on the unit ball
in `ℝ²`, the non-constant harmonic polynomials `u(x) = x₀² - x₁²` and `v(x) = x₀ x₁` are viscosity
solutions of `-\Delta w = 0`, and so is their sum `u + v`. -/
theorem isViscositySolutionOn_add_laplace_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 * x 1
    IsViscositySolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) u ∧
      IsViscositySolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) v ∧
      IsViscositySolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin 2) → ℝ))
        (fun x ↦ u x + v x) := by
  intro Ω u v
  set M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 0; 0, -2]
  set M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
  have hu_eq : u = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ x, x⟫_ℝ :=
    funext fun x ↦ by have h := quadForm_diag_eq 2 (-2) x; dsimp only [u, M₁]; linarith
  have hv_eq : v = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M₂ x, x⟫_ℝ :=
    funext quadForm_harmV_eq
  have hM₁_symm := isSymmetric_toEuclideanCLM_fin2 M₁ (by simp [M₁])
  have hM₂_symm := isSymmetric_toEuclideanCLM_fin2 M₂ (by simp [M₂])
  have hu_cd : ContDiffOn ℝ 2 u Ω := by
    rw [hu_eq]; exact ((contDiff_quadForm _).of_le (by simp)).contDiffOn
  have hv_cd : ContDiffOn ℝ 2 v Ω := by
    rw [hv_eq]; exact ((contDiff_quadForm _).of_le (by simp)).contDiffOn
  have hu_lap : ∀ x ∈ Ω, laplaceOp (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x (∇ u x)
      (TauCeti.hessianOperator u x) = 0 := fun x _ ↦ by
    rw [hu_eq, hessianOperator_quadForm hM₁_symm, laplaceOp_apply, Pi.zero_apply, sub_zero,
      traceCLM_toEuclideanCLM_fin2]; norm_num [M₁]
  have hv_lap : ∀ x ∈ Ω, laplaceOp (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x (∇ v x)
      (TauCeti.hessianOperator v x) = 0 := fun x _ ↦ by
    rw [hv_eq, hessianOperator_quadForm hM₂_symm, laplaceOp_apply, Pi.zero_apply, sub_zero,
      traceCLM_toEuclideanCLM_fin2]; norm_num [M₂]
  have hu_sol : IsViscositySolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) u :=
    isViscositySolutionOn_iff.mpr
      ⟨isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball (isEllipticOp_laplaceOp 0)
          hu_cd fun x hx ↦ (hu_lap x hx).le,
       isViscositySupersolutionOn_of_contDiffOn Metric.isOpen_ball (isEllipticOp_laplaceOp 0)
          hu_cd fun x hx ↦ (hu_lap x hx).ge⟩
  have hv_sol : IsViscositySolutionOn Ω (laplaceOp (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) v :=
    isViscositySolutionOn_iff.mpr
      ⟨isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball (isEllipticOp_laplaceOp 0)
          hv_cd fun x hx ↦ (hv_lap x hx).le,
       isViscositySupersolutionOn_of_contDiffOn Metric.isOpen_ball (isEllipticOp_laplaceOp 0)
          hv_cd fun x hx ↦ (hv_lap x hx).ge⟩
  exact ⟨hu_sol, hv_sol, isViscositySolutionOn_add_laplace Metric.isOpen_ball hu_sol hv_sol⟩

/-- Non-degenerate joint non-vacuity witness for Theorem 2: the genuinely
nonlinear subadditive elliptic operator `L(ξ, X) = -tr(X) + ‖ξ‖` on the unit ball in `ℝ²`, with
distinct non-constant subsolutions `u(x) = ‖x‖²` (`f = -1`) and `v(x) = x₀² - x₁²` (`g = 2`),
yielding a viscosity subsolution `u + v` for `f + g = 1`. -/
theorem isViscositySubsolutionOn_add_of_subadditive_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let L : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun ξ X ↦ -TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X + ‖ξ‖
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2
    IsViscositySubsolutionOn Ω (fun x ξ X ↦ L ξ X - f x) u ∧
      IsViscositySubsolutionOn Ω (fun x ξ X ↦ L ξ X - g x) v ∧
      IsViscositySubsolutionOn Ω (fun x ξ X ↦ L ξ X - (f x + g x)) (fun x ↦ u x + v x) := by
  intro Ω L f g u v
  have hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin 2) ×
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ↦ L q.1 q.2)
      (Set.univ ×ˢ {X | X.IsSymmetric}) :=
    continuousOn_neg_traceCLM.add (continuous_norm.comp continuous_fst).continuousOn
  have hL_ellip : IsEllipticOp (fun _ ξ X ↦ L ξ X) :=
    isEllipticOp_iff.mpr fun x ξ X Y hX hY hYX ↦ by
      linarith [isEllipticOp_iff.mp (isEllipticOp_neg_traceCLM (n := 2)) x ξ X Y hX hY hYX]
  have hL_sub : ∀ (ξ η : EuclideanSpace ℝ (Fin 2))
      (X Y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      X.IsSymmetric → Y.IsSymmetric → L (ξ + η) (X + Y) ≤ L ξ X + L η Y := fun ξ η X Y _ _ ↦ by
    dsimp only [L]; rw [map_add]; linarith [norm_add_le ξ η]
  have hL_ellip_shift : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsEllipticOp (fun x ξ X ↦ L ξ X - h x) := fun h ↦
    isEllipticOp_iff.mpr fun x ξ X Y hX hY hYX ↦ by
      linarith [isEllipticOp_iff.mp hL_ellip x ξ X Y hX hY hYX]
  set A_u : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hAu_symm : A_u.IsSymmetric := isSymmetric_smul_clm fun _ _ ↦ rfl
  have hu_eq : u = fun x ↦ (1 / 2 : ℝ) * ⟪A_u x, x⟫_ℝ := funext fun x ↦ by
    simp only [u, A_u, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; ring
  have hu_sub : IsViscositySubsolutionOn Ω (fun x ξ X ↦ L ξ X - f x) u := by
    refine isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball (hL_ellip_shift f)
      (by rw [hu_eq]; exact ((contDiff_quadForm A_u).of_le (by simp)).contDiffOn) fun x hx ↦ ?_
    rw [hu_eq, gradient_quadForm hAu_symm, hessianOperator_quadForm hAu_symm]
    dsimp only [L, f, A_u]
    rw [map_smul, smul_eq_mul, traceCLM_id_fin2, smul_apply,
      ContinuousLinearMap.id_apply, norm_smul, Real.norm_ofNat]
    have hxlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    linarith
  set M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 0; 0, -2]
  have hM₁_symm := isSymmetric_toEuclideanCLM_fin2 M₁ (by simp [M₁])
  have hv_eq : v = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ x, x⟫_ℝ :=
    funext fun x ↦ by have h := quadForm_diag_eq 2 (-2) x; dsimp only [v, M₁]; linarith
  have hv_sub : IsViscositySubsolutionOn Ω (fun x ξ X ↦ L ξ X - g x) v := by
    refine isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball (hL_ellip_shift g)
      (by rw [hv_eq]; exact ((contDiff_quadForm _).of_le (by simp)).contDiffOn) fun x hx ↦ ?_
    rw [hv_eq, gradient_quadForm hM₁_symm, hessianOperator_quadForm hM₁_symm]
    dsimp only [L, g]; rw [traceCLM_toEuclideanCLM_fin2]
    have htr : M₁ 0 0 + M₁ 1 1 = 0 := by norm_num [M₁]
    have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ x‖ = 2 * ‖x‖ := by
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ x‖ ^ 2 = (2 * ‖x‖) ^ 2 := by
        rw [norm_sq_toEuclideanCLM_diag, mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        ring
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ x), norm_nonneg x]
    have hxlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    rw [htr, hnorm]; linarith
  exact ⟨hu_sub, hv_sub, isViscositySubsolutionOn_add_of_subadditive Metric.isOpen_ball hL_cont
    hL_ellip hL_sub continuousOn_const continuousOn_const hu_sub hv_sub⟩

/-- Non-degenerate joint non-vacuity witness for Proposition 2:
the strictly convex elliptic operator `L(ξ, X) = -tr(X) + ‖ξ‖²` on the unit ball in `ℝ²`, with
non-constant subsolutions `u(x) = x₀² / 2` and `v(x) = x₁² / 2`, yielding midpoint subsolution
`(u + v) / 2`. -/
theorem isViscositySubsolutionOn_midpoint_of_convex_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let L : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun ξ X ↦ -TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X + ‖ξ‖ ^ 2
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2
    IsViscositySubsolutionOn Ω (fun _ ξ X ↦ L ξ X) u ∧
      IsViscositySubsolutionOn Ω (fun _ ξ X ↦ L ξ X) v ∧
      IsViscositySubsolutionOn Ω (fun _ ξ X ↦ L ξ X) (fun x ↦ (u x + v x) / 2) := by
  intro Ω L u v
  have hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin 2) ×
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ↦ L q.1 q.2)
      (Set.univ ×ˢ {X | X.IsSymmetric}) :=
    continuousOn_neg_traceCLM.add ((continuous_norm.pow 2).comp continuous_fst).continuousOn
  have hL_ellip : IsEllipticOp (fun _ ξ X ↦ L ξ X) :=
    isEllipticOp_iff.mpr fun x ξ X Y hX hY hYX ↦ by
      linarith [isEllipticOp_iff.mp (isEllipticOp_neg_traceCLM (n := 2)) x ξ X Y hX hY hYX]
  have hL_mid : ∀ (ξ η : EuclideanSpace ℝ (Fin 2))
      (X Y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      X.IsSymmetric → Y.IsSymmetric →
      L ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) ≤
        (1 / 2 : ℝ) * L ξ X + (1 / 2 : ℝ) * L η Y := fun ξ η X Y _ _ ↦ by
    dsimp only [L]
    rw [map_smul, map_add, smul_eq_mul, norm_smul, mul_pow,
      show ‖(1 / 2 : ℝ)‖ = (1 / 2 : ℝ) by norm_num]
    linarith [norm_add_sq_real ξ η, norm_sub_sq_real ξ η, sq_nonneg ‖ξ - η‖]
  set B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 0]
  set B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 0; 0, 1]
  have hB₀_symm := isSymmetric_toEuclideanCLM_fin2 B₀ (by simp [B₀])
  have hB₁_symm := isSymmetric_toEuclideanCLM_fin2 B₁ (by simp [B₁])
  have hu_eq : u = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B₀ x, x⟫_ℝ :=
    funext fun x ↦ by have h := quadForm_diag_eq 1 0 x; dsimp only [u, B₀]; linarith
  have hv_eq : v = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B₁ x, x⟫_ℝ :=
    funext fun x ↦ by have h := quadForm_diag_eq 0 1 x; dsimp only [v, B₁]; linarith
  have hu_sub : IsViscositySubsolutionOn Ω (fun _ ξ X ↦ L ξ X) u := by
    refine isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball hL_ellip
      (by rw [hu_eq]; exact ((contDiff_quadForm _).of_le (by simp)).contDiffOn) fun x hx ↦ ?_
    rw [hu_eq, gradient_quadForm hB₀_symm, hessianOperator_quadForm hB₀_symm]
    dsimp only [L]; rw [traceCLM_toEuclideanCLM_fin2]
    have htr : B₀ 0 0 + B₀ 1 1 = 1 := by norm_num [B₀]
    have hxlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [htr, norm_sq_toEuclideanCLM_diag]
    nlinarith [norm_nonneg x, sq_nonneg (x 1)]
  have hv_sub : IsViscositySubsolutionOn Ω (fun _ ξ X ↦ L ξ X) v := by
    refine isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball hL_ellip
      (by rw [hv_eq]; exact ((contDiff_quadForm _).of_le (by simp)).contDiffOn) fun x hx ↦ ?_
    rw [hv_eq, gradient_quadForm hB₁_symm, hessianOperator_quadForm hB₁_symm]
    dsimp only [L]; rw [traceCLM_toEuclideanCLM_fin2]
    have htr : B₁ 0 0 + B₁ 1 1 = 1 := by norm_num [B₁]
    have hxlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [htr, norm_sq_toEuclideanCLM_diag]
    nlinarith [norm_nonneg x, sq_nonneg (x 0)]
  exact ⟨hu_sub, hv_sub,
    isViscositySubsolutionOn_midpoint_of_convex Metric.isOpen_ball hL_cont hL_ellip hL_mid
      hu_sub hv_sub⟩

/-- Non-degenerate joint non-vacuity witness for domain-restricted Proposition 2 on a proper open
convex upward-closed domain `S = {X | 0 < tr(X)}` with coercive operator `L(ξ, X) = (tr X)⁻¹ +
‖ξ‖² - 2`. -/
theorem isDomainViscositySubsolutionOn_midpoint_of_convex_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 2)
    let S : Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      {X | 0 < TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X}
    let L : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun ξ X ↦ (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X)⁻¹ + ‖ξ‖ ^ 2 - 2
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    IsDomainViscositySubsolutionOn S Ω (fun _ ξ X ↦ L ξ X) u ∧
      IsDomainViscositySubsolutionOn S Ω (fun _ ξ X ↦ L ξ X) v ∧
      IsDomainViscositySubsolutionOn S Ω (fun _ ξ X ↦ L ξ X) (fun x ↦ (u x + v x) / 2) := by
  intro Ω S L u v
  have htr_mono : ∀ X Y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      X.IsSymmetric → Y.IsSymmetric →
      (∀ w : EuclideanSpace ℝ (Fin 2), ⟪X w, w⟫_ℝ ≤ ⟪Y w, w⟫_ℝ) →
      TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X ≤
        TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) Y := fun X Y hX hY hXY ↦ by
    linarith [isEllipticOp_iff.mp (isEllipticOp_neg_traceCLM (n := 2)) 0 0 Y X hY hX hXY]
  have hS_open : IsOpen S :=
    isOpen_Ioi.preimage (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2))).continuous
  have hS_conv : Convex ℝ S := fun X hX Y hY a b ha hb hab ↦ by
    change 0 < TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) (a • X + b • Y)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hX' : 0 < TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X := hX
    have hY' : 0 < TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) Y := hY
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith]; linarith
    · nlinarith
  have hS_up : ∀ X Y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      X.IsSymmetric → Y.IsSymmetric → X ∈ S →
      (∀ w : EuclideanSpace ℝ (Fin 2), ⟪X w, w⟫_ℝ ≤ ⟪Y w, w⟫_ℝ) → Y ∈ S :=
    fun X Y hX hY hXS hXY ↦ lt_of_lt_of_le hXS (htr_mono X Y hX hY hXY)
  have hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin 2) ×
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ↦ L q.1 q.2)
      (Set.univ ×ˢ ({X | X.IsSymmetric} ∩ S)) := by
    have hinv : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin 2) ×
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ↦
          (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) q.2)⁻¹)
        (Set.univ ×ˢ ({X | X.IsSymmetric} ∩ S)) :=
      ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2))).continuous.comp
        continuous_snd).continuousOn.inv₀ fun _ hq ↦ ne_of_gt hq.2.2
    exact (hinv.add ((continuous_norm.pow 2).comp continuous_fst).continuousOn).sub
      continuousOn_const
  have hL_ellip : IsEllipticOpOn S (fun _ ξ X ↦ L ξ X) :=
    isEllipticOpOn_iff.mpr fun _ ξ X Y hX hY _ hYS hYX ↦ by
      dsimp only [L]; linarith [inv_anti₀ hYS (htr_mono Y X hY hX hYX)]
  have hL_mid : ∀ (ξ η : EuclideanSpace ℝ (Fin 2))
      (X Y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      X.IsSymmetric → Y.IsSymmetric → X ∈ S → Y ∈ S →
      L ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) ≤
        (1 / 2 : ℝ) * L ξ X + (1 / 2 : ℝ) * L η Y := fun ξ η X Y _ _ hXS hYS ↦ by
    dsimp only [L]
    rw [map_smul, map_add, smul_eq_mul, norm_smul, mul_pow,
      show ‖(1 / 2 : ℝ)‖ = (1 / 2 : ℝ) by norm_num]
    set a := TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X
    set b := TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) Y
    have ha : 0 < a := hXS; have hb : 0 < b := hYS
    have hinv_mid : ((1 / 2 : ℝ) * (a + b))⁻¹ ≤ (1 / 2 : ℝ) * a⁻¹ + (1 / 2 : ℝ) * b⁻¹ := by
      rw [inv_le_iff_one_le_mul₀' (by linarith)]
      have hmul : (1 / 2 : ℝ) * (a + b) * ((1 / 2 : ℝ) * a⁻¹ + (1 / 2 : ℝ) * b⁻¹) - 1 =
          (a - b) ^ 2 / (4 * a * b) := by field_simp [ha.ne', hb.ne']; ring
      linarith [show (0 : ℝ) ≤ (a - b) ^ 2 / (4 * a * b) by positivity]
    linarith [norm_add_sq_real ξ η, norm_sub_sq_real ξ η, sq_nonneg ‖ξ - η‖]
  have hS_coercive : ∀ (p : EuclideanSpace ℝ (Fin 2))
      (X : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      X.IsSymmetric → X ∉ S →
      ∃ Y ∈ S, Y.IsSymmetric ∧ (∀ w : EuclideanSpace ℝ (Fin 2), ⟪X w, w⟫_ℝ ≤ ⟪Y w, w⟫_ℝ) ∧
        0 < L p Y := fun p X hX hnot ↦ by
    have htr_le : TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X ≤ 0 := not_lt.mp hnot
    set c : ℝ := (1 / 4 - TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X) / 2
    have hc : 0 < c := by dsimp only [c]; linarith
    set Y := X + c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    have htrY : TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) Y = 1 / 4 := by
      simp only [Y, map_add, map_smul, smul_eq_mul, traceCLM_id_fin2, c]; ring
    refine ⟨Y, by change 0 < _; rw [htrY]; norm_num,
      hX.add (isSymmetric_smul_clm fun _ _ ↦ rfl), fun w ↦ ?_, by
        dsimp only [L]; rw [htrY]; nlinarith [sq_nonneg ‖p‖]⟩
    simp only [Y, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left]
    exact le_add_of_nonneg_right (mul_nonneg hc.le real_inner_self_nonneg)
  have hS_closed : IsClosed
      {q : EuclideanSpace ℝ (Fin 2) ×
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) |
        q.2.IsSymmetric ∧ q.2 ∈ S ∧ L q.1 q.2 ≤ 0} := by
    rw [← isSeqClosed_iff_isClosed]
    intro qs q hqs hlim
    have hsymm : q.2.IsSymmetric :=
      TauCeti.PDE.isSymmetric_of_tendsto (fun k ↦ (hqs k).1)
        (continuous_snd.continuousAt.tendsto.comp hlim)
    have htr_ge : ∀ k, (1 / 2 : ℝ) ≤ TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) (qs k).2 :=
      fun k ↦ by
        have hkS : 0 < TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) (qs k).2 := (hqs k).2.1
        have hkL : (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) (qs k).2)⁻¹ +
            ‖(qs k).1‖ ^ 2 - 2 ≤ 0 := (hqs k).2.2
        linarith [(inv_le_iff_one_le_mul₀' hkS).mp
          (by linarith [sq_nonneg ‖(qs k).1‖] :
            (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) (qs k).2)⁻¹ ≤ 2)]
    have htr_lim : Tendsto (fun k ↦ TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) (qs k).2)
        atTop (𝓝 (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) q.2)) :=
      ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2))).continuous.comp
        continuous_snd).continuousAt.tendsto.comp hlim
    have hqS : q.2 ∈ S := by
      change 0 < TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) q.2
      linarith [ge_of_tendsto htr_lim (.of_forall htr_ge)]
    have hwithin : Tendsto qs atTop (𝓝[Set.univ ×ˢ ({X | X.IsSymmetric} ∩ S)] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (.of_forall fun k ↦ ⟨trivial, (hqs k).1, (hqs k).2.1⟩)
    exact ⟨hsymm, hqS, le_of_tendsto
      ((hL_cont.continuousWithinAt ⟨trivial, hsymm, hqS⟩).tendsto.comp hwithin)
      (.of_forall fun k ↦ (hqs k).2.2)⟩
  set I₂ := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hI₂_symm : I₂.IsSymmetric := fun _ _ ↦ rfl
  have hu_eq : u = fun x ↦ (1 / 2 : ℝ) * ⟪I₂ x, x⟫_ℝ := funext fun x ↦ by
    simp only [u, I₂, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hu_sub : IsDomainViscositySubsolutionOn S Ω (fun _ ξ X ↦ L ξ X) u := by
    refine isDomainViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball hL_ellip
      (by rw [hu_eq]; exact ((contDiff_quadForm I₂).of_le (by simp)).contDiffOn)
      (fun x _ ↦ by
        rw [hu_eq, hessianOperator_quadForm hI₂_symm]
        change 0 < TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) I₂
        rw [traceCLM_id_fin2]; norm_num) fun x hx ↦ ?_
    rw [hu_eq, gradient_quadForm hI₂_symm, hessianOperator_quadForm hI₂_symm]
    dsimp only [L, I₂]; rw [traceCLM_id_fin2, ContinuousLinearMap.id_apply]
    have hxlt : ‖x‖ < 1 / 2 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    nlinarith [norm_nonneg x]
  set C₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 0; 0, 0]
  have hC₀_symm := isSymmetric_toEuclideanCLM_fin2 C₀ (by simp [C₀])
  have hv_eq : v = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) C₀ x, x⟫_ℝ :=
    funext fun x ↦ by have h := quadForm_diag_eq 2 0 x; dsimp only [v, C₀]; linarith
  have hv_sub : IsDomainViscositySubsolutionOn S Ω (fun _ ξ X ↦ L ξ X) v := by
    refine isDomainViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball hL_ellip
      (by rw [hv_eq]; exact ((contDiff_quadForm _).of_le (by simp)).contDiffOn)
      (fun x _ ↦ by
        rw [hv_eq, hessianOperator_quadForm hC₀_symm]
        change 0 < TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) _
        rw [traceCLM_toEuclideanCLM_fin2]; norm_num [C₀]) fun x hx ↦ ?_
    rw [hv_eq, gradient_quadForm hC₀_symm, hessianOperator_quadForm hC₀_symm]
    dsimp only [L]; rw [traceCLM_toEuclideanCLM_fin2]
    have htr : C₀ 0 0 + C₀ 1 1 = 2 := by norm_num [C₀]
    have hxlt : ‖x‖ < 1 / 2 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [htr, norm_sq_toEuclideanCLM_diag]
    nlinarith [norm_nonneg x, sq_nonneg (x 1)]
  exact ⟨hu_sub, hv_sub,
    isDomainViscositySubsolutionOn_midpoint_of_convex Metric.isOpen_ball hS_open hS_conv hS_up
      hL_cont hL_ellip hL_mid hS_coercive hS_closed hu_sub hv_sub⟩

/-- Non-degenerate joint non-vacuity witness for the Caffarelli--Cabré Hessian-only midpoint
corollary (`\cite[Theorem 5.8]{CaCr}`): for the strictly convex Hessian-only elliptic operator
`L(X) = max (-tr X) (-2 * tr X + 1)`, the quadratic functions `u(x) = x₀² / 2` and `v(x) = x₁² / 2`
are viscosity subsolutions on the unit ball in `ℝ²`, and so is `(u + v) / 2`. -/
theorem isViscositySubsolutionOn_midpoint_of_convex_hessian_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let L : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun X ↦ max (-TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X)
        (-2 * TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X + 1)
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2
    IsViscositySubsolutionOn Ω (fun _ _ X ↦ L X) u ∧
      IsViscositySubsolutionOn Ω (fun _ _ X ↦ L X) v ∧
      IsViscositySubsolutionOn Ω (fun _ _ X ↦ L X) (fun x ↦ (u x + v x) / 2) := by
  intro Ω L u v
  have htr_cont := (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2))).continuous
  have hL_cont : ContinuousOn L {X | X.IsSymmetric} :=
    (htr_cont.neg.max ((continuous_const.mul htr_cont).add continuous_const)).continuousOn
  have hL_ellip : IsEllipticOp (fun (_ _ : EuclideanSpace ℝ (Fin 2)) X ↦ L X) :=
    isEllipticOp_iff.mpr fun x ξ X Y hX hY hYX ↦ by
      have htr := isEllipticOp_iff.mp (isEllipticOp_neg_traceCLM (n := 2)) x ξ X Y hX hY hYX
      exact max_le_max htr (by linarith)
  have hL_mid : ∀ X Y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      X.IsSymmetric → Y.IsSymmetric →
      L ((1 / 2 : ℝ) • (X + Y)) ≤ (1 / 2 : ℝ) * L X + (1 / 2 : ℝ) * L Y := fun X Y _ _ ↦ by
    dsimp only [L]; rw [map_smul, map_add, smul_eq_mul]
    refine max_le ?_ ?_
    · linarith [le_max_left (-TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X)
          (-2 * TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X + 1),
        le_max_left (-TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) Y)
          (-2 * TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) Y + 1)]
    · linarith [le_max_right (-TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X)
          (-2 * TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X + 1),
        le_max_right (-TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) Y)
          (-2 * TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) Y + 1)]
  set B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 0]
  set B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 0; 0, 1]
  have hB₀_symm := isSymmetric_toEuclideanCLM_fin2 B₀ (by simp [B₀])
  have hB₁_symm := isSymmetric_toEuclideanCLM_fin2 B₁ (by simp [B₁])
  have hu_eq : u = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B₀ x, x⟫_ℝ :=
    funext fun x ↦ by have h := quadForm_diag_eq 1 0 x; dsimp only [u, B₀]; linarith
  have hv_eq : v = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B₁ x, x⟫_ℝ :=
    funext fun x ↦ by have h := quadForm_diag_eq 0 1 x; dsimp only [v, B₁]; linarith
  have hu_sub : IsViscositySubsolutionOn Ω (fun _ _ X ↦ L X) u := by
    refine isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball hL_ellip
      (by rw [hu_eq]; exact ((contDiff_quadForm _).of_le (by simp)).contDiffOn) fun x _ ↦ ?_
    rw [hu_eq, hessianOperator_quadForm hB₀_symm]
    dsimp only [L]; rw [traceCLM_toEuclideanCLM_fin2]; norm_num [B₀]
  have hv_sub : IsViscositySubsolutionOn Ω (fun _ _ X ↦ L X) v := by
    refine isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball hL_ellip
      (by rw [hv_eq]; exact ((contDiff_quadForm _).of_le (by simp)).contDiffOn) fun x _ ↦ ?_
    rw [hv_eq, hessianOperator_quadForm hB₁_symm]
    dsimp only [L]; rw [traceCLM_toEuclideanCLM_fin2]; norm_num [B₁]
  exact ⟨hu_sub, hv_sub,
    isViscositySubsolutionOn_midpoint_of_convex_hessian Metric.isOpen_ball hL_cont hL_ellip
      hL_mid hu_sub hv_sub⟩

end Witnesses

end Papers.arxiv_2508_17106

end
