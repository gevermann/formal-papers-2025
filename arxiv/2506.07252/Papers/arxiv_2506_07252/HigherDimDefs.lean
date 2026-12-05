module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Kenderov, Oleg Mushkarov, Nikolai
   Nikolov, "A Generalization of a Classical Geometric Extremum Problem", arXiv:2506.07252v1,
   https://arxiv.org/abs/2506.07252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_07252.PlanarExterior
public import Papers.arxiv_2506_07252.PlanarGeometry
public import Papers.arxiv_2506_07252.PlanarInteriorConvex

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Higher-Dimensional Convex Geometry, Relative Smoothness, and 2D Plane Embeddings

This module introduces the higher-dimensional definitions and relative smoothness theorem for
Kenderov, Mushkarov, and Nikolov (`arXiv:2506.07252v1`, Sections 2.2 end and 3):

- **Remark 19** (`remark_smooth_curves_exterior_cpp`, `remark_smooth_curves_interior_cpp`,
  lines 828–853): CPP holds at local extrema of chord length along arbitrary pairs of smooth
  curves without convexity.
- **Higher-dimensional setup** (Definition 20 & lines 863–886, 973–976):
  supporting hyperplanes (`IsSupportingHyperplane`), normal lines (`normalLine`), orthogonal
  hyperplane at `O` (`orthogonalHyperplane`), smooth convex sets (`IsSmoothConvex`), and
  interior/exterior local chord extrema (`IsInteriorChordLocalMin`, `IsInteriorChordLocalMax`,
  `IsExteriorChordLocalMin`, `IsExteriorChordLocalMax`).
- **2D affine isometric embedding** (`PlaneIso2D`) and **Lemma 23**
  (`lemma_smooth_convex_inter_plane`, lines 961–969): any 2-plane meeting `interior D` of a
  smooth closed convex set cuts out a smooth convex planar section (reading the minor typo
  `C' := C ∩ Π` at `kmn.tex` line 965 as `D ∩ Π` for the smooth convex set `D`).
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-- Canonical `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Smooth curves without convexity (Remark 19, lines 828–853) -/

section SmoothCurveRemark

private lemma hasDerivAt_unitDir_local (φ : ℝ) :
    HasDerivAt unitDir (rot90 (unitDir φ)) φ := by
  have h0 : HasDerivAt (fun ψ ↦ Real.cos ψ • unitDir 0 + Real.sin ψ • rot90 (unitDir 0))
      ((-Real.sin φ) • unitDir 0 + Real.cos φ • rot90 (unitDir 0)) φ :=
    ((Real.hasDerivAt_cos φ).smul_const _).add ((Real.hasDerivAt_sin φ).smul_const _)
  have hfun : (fun ψ ↦ Real.cos ψ • unitDir 0 + Real.sin ψ • rot90 (unitDir 0)) = unitDir := by
    funext ψ; ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_unitDir,
        zero_add, unitDir_apply_zero, Real.cos_zero, mul_one, Real.cos_pi_div_two, mul_zero,
        add_zero]
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_unitDir,
        zero_add, unitDir_apply_one, Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one,
        zero_add]
  have hval : (-Real.sin φ) • unitDir 0 + Real.cos φ • rot90 (unitDir 0) = rot90 (unitDir φ) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_unitDir,
        zero_add, unitDir_apply_zero, Real.cos_zero, mul_one, Real.cos_pi_div_two, mul_zero,
        add_zero, Real.cos_add_pi_div_two]
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_unitDir,
        zero_add, unitDir_apply_one, Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one,
        zero_add, Real.sin_add_pi_div_two]
  rwa [hfun, hval] at h0

private lemma inner_rot90_swap_local (a b : E2) : ⟪rot90 a, b⟫_ℝ = -⟪a, rot90 b⟫_ℝ := by
  have h1 := inner_rot90_rot90 a (rot90 b)
  rw [rot90_rot90, inner_neg_right] at h1; linarith

private lemma hasDerivAt_radial_of_tangent_at {γ : Set E2} {P₀ O : E2}
    {p : AffineSubspace ℝ E2} (htan : IsTangentLine2D γ P₀ p) (hOp : O ∉ p)
    {A_tilde : ℝ → E2} {φ₀ t₀ : ℝ} (hA_cont : ContinuousAt A_tilde φ₀) (hA_0 : A_tilde φ₀ = P₀)
    (hP₀_ray : P₀ = O + t₀ • unitDir φ₀)
    (hA_mem : ∀ᶠ φ in 𝓝 φ₀, A_tilde φ ∈ γ ∧ A_tilde φ ∈ rayLine O φ) :
    ∃ u : E2, p = AffineSubspace.mk' P₀ (Submodule.span ℝ {u}) ∧
      ⟪u, rot90 (unitDir φ₀)⟫_ℝ ≠ 0 ∧
      HasDerivAt (fun φ ↦ dist O (A_tilde φ))
        (Real.sign t₀ * (⟪u, P₀ - O⟫_ℝ / ⟪u, rot90 (unitDir φ₀)⟫_ℝ)) φ₀ := by
  rcases isTangentLine2D_iff.mp htan with
    ⟨_, hP₀p, _, r, u, h, hr, hu_norm, hp_eq, hcont, hderiv_h, hgraph⟩
  have ht₀_ne : t₀ ≠ 0 := by
    rintro rfl; simp only [zero_smul, add_zero] at hP₀_ray; exact hOp (hP₀_ray ▸ hP₀p)
  have hu_ne : u ≠ 0 := by rintro rfl; norm_num at hu_norm
  set n : E2 := rot90 u
  have hPO_inner : ⟪n, P₀ - O⟫_ℝ ≠ 0 := by
    intro h0; apply hOp
    rw [hp_eq, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
    obtain ⟨c, hc⟩ := (inner_rot90_eq_zero_iff (v := O - P₀) hu_ne).mp (by
      dsimp [n] at h0; rw [← neg_sub, inner_neg_right, h0, neg_zero])
    exact ⟨c, hc.symm⟩
  have hn_cos : ⟪n, unitDir φ₀⟫_ℝ ≠ 0 := by
    intro h0; apply hPO_inner
    rw [hP₀_ray, add_sub_cancel_left, inner_smul_right, h0, mul_zero]
  have hrot_ne : ⟪u, rot90 (unitDir φ₀)⟫_ℝ ≠ 0 := fun h0 ↦
    hn_cos (by dsimp [n]; rw [inner_rot90_swap_local, h0, neg_zero])
  let s_fn : ℝ → ℝ := fun φ ↦ ⟪n, P₀ - O⟫_ℝ / ⟪n, unitDir φ⟫_ℝ
  let A_lin : ℝ → E2 := fun φ ↦ O + s_fn φ • unitDir φ
  have hden_deriv : HasDerivAt (fun φ ↦ ⟪n, unitDir φ⟫_ℝ) ⟪n, rot90 (unitDir φ₀)⟫_ℝ φ₀ := by
    have hd : HasDerivAt (fun φ ↦ n 0 * Real.cos φ + n 1 * Real.sin φ)
        (n 0 * (-Real.sin φ₀) + n 1 * Real.cos φ₀) φ₀ :=
      (((Real.hasDerivAt_cos φ₀).const_mul (n 0)).add
        ((Real.hasDerivAt_sin φ₀).const_mul (n 1)))
    convert hd using 1
    · funext φ
      simp only [PiLp.inner_apply, Fin.sum_univ_two, unitDir_apply_zero, unitDir_apply_one,
        RCLike.inner_apply, conj_trivial]
      ring
    · simp only [PiLp.inner_apply, Fin.sum_univ_two, rot90_apply_zero, rot90_apply_one,
        unitDir_apply_zero, unitDir_apply_one, RCLike.inner_apply, conj_trivial]
      ring
  have hs_deriv : HasDerivAt s_fn
      (-(⟪n, P₀ - O⟫_ℝ * ⟪n, rot90 (unitDir φ₀)⟫_ℝ) / ⟪n, unitDir φ₀⟫_ℝ ^ 2) φ₀ := by
    have hd := (hasDerivAt_const φ₀ ⟪n, P₀ - O⟫_ℝ).div hden_deriv hn_cos
    convert hd using 1; ring
  have hs_0 : s_fn φ₀ = t₀ := by
    dsimp [s_fn]
    rw [hP₀_ray, add_sub_cancel_left, inner_smul_right, mul_div_cancel_right₀ _ hn_cos]
  have hs_ev : ∀ᶠ φ in 𝓝 φ₀, A_lin φ ∈ p ∧ A_lin φ ∈ rayLine O φ := by
    filter_upwards [hs_deriv.continuousAt.eventually_ne (hs_0 ▸ ht₀_ne),
      hden_deriv.continuousAt.eventually_ne hn_cos] with φ _ hden
    refine ⟨?_, mem_rayLine_iff.mpr ⟨_, rfl⟩⟩
    rw [hp_eq, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
    obtain ⟨t, ht⟩ := (inner_rot90_eq_zero_iff hu_ne).mp (by
      change ⟪n, A_lin φ - P₀⟫_ℝ = 0
      rw [show A_lin φ - P₀ = (A_lin φ - O) - (P₀ - O) by abel, inner_sub_right]
      dsimp [A_lin, s_fn]
      rw [add_sub_cancel_left, inner_smul_right, div_mul_cancel₀ _ hden, sub_self])
    exact ⟨t, ht.symm⟩
  have hlin_0 : A_lin φ₀ = P₀ := by dsimp [A_lin]; rw [hs_0, ← hP₀_ray]
  have hrad := lemma_radial_linearization htan hOp hA_cont hA_0 hA_mem hlin_0 hs_ev
  have hdist_lin : (fun φ ↦ dist O (A_lin φ)) =ᶠ[𝓝 φ₀] fun φ ↦ Real.sign t₀ * s_fn φ := by
    have hpos_ev : ∀ᶠ φ in 𝓝 φ₀, 0 < Real.sign t₀ * s_fn φ := by
      have h0 : 0 < Real.sign t₀ * s_fn φ₀ := by
        rw [hs_0]; rcases lt_or_gt_of_ne ht₀_ne with ht | ht
        · rw [Real.sign_of_neg ht]; linarith
        · rw [Real.sign_of_pos ht]; linarith
      exact (continuousAt_const.mul hs_deriv.continuousAt).eventually (lt_mem_nhds h0)
    filter_upwards [hpos_ev] with φ hpos
    dsimp [A_lin]
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitDir, mul_one,
      Real.norm_eq_abs]
    rcases lt_or_gt_of_ne ht₀_ne with ht | ht
    · rw [Real.sign_of_neg ht, neg_one_mul] at hpos ⊢; rw [abs_of_neg (by linarith)]
    · rw [Real.sign_of_pos ht, one_mul] at hpos ⊢; rw [abs_of_pos hpos]
  have hlin_deriv : HasDerivAt (fun φ ↦ dist O (A_lin φ))
      (Real.sign t₀ * (⟪u, P₀ - O⟫_ℝ / ⟪u, rot90 (unitDir φ₀)⟫_ℝ)) φ₀ := by
    refine (hs_deriv.const_mul (Real.sign t₀)).congr_of_eventuallyEq hdist_lin |>.congr_deriv ?_
    have hn_rot : ⟪n, rot90 (unitDir φ₀)⟫_ℝ = ⟪u, unitDir φ₀⟫_ℝ := by
      dsimp [n]; rw [inner_rot90_rot90]
    have hnum : ⟪n, P₀ - O⟫_ℝ = -⟪u, rot90 (unitDir φ₀)⟫_ℝ * t₀ := by
      rw [hP₀_ray, add_sub_cancel_left, inner_smul_right, inner_rot90_swap_local]; ring
    have hden : ⟪n, unitDir φ₀⟫_ℝ = -⟪u, rot90 (unitDir φ₀)⟫_ℝ := by
      dsimp [n]; rw [inner_rot90_swap_local]
    have hu_PO : ⟪u, P₀ - O⟫_ℝ = t₀ * ⟪u, unitDir φ₀⟫_ℝ := by
      rw [hP₀_ray, add_sub_cancel_left, inner_smul_right]
    rw [hn_rot, hnum, hden, hu_PO]
    field_simp [hrot_ne]
  exact ⟨u, hp_eq, hrot_ne, by rw [← hlin_deriv.deriv]; exact hrad.2.2⟩

/-- **Remark 19** (lines 828–853, exterior version):
for two smooth plane curves `γ₁, γ₂` with tangent lines `t₁, t₂` at `A_tilde φ₀, B_tilde φ₀` not
passing through `O`, if `B_tilde φ₀ ∈ segment ℝ O (A_tilde φ₀)`, then at `φ₀`,
`deriv (fun φ ↦ dist O (A_tilde φ) - dist O (B_tilde φ)) φ₀ = 0` (and in particular at any local
minimum or local maximum) iff `ConcurrentPerpendiculars t₁ t₂ (rayLine O φ₀) A₀ B₀ O`. -/
theorem remark_smooth_curves_exterior_cpp {γ₁ γ₂ : Set E2} {O : E2}
    {t₁ t₂ : AffineSubspace ℝ E2} {A_tilde B_tilde : ℝ → E2} {φ₀ : ℝ}
    (hA_cont : ContinuousAt A_tilde φ₀) (hB_cont : ContinuousAt B_tilde φ₀)
    (hA_mem : ∀ᶠ φ in 𝓝 φ₀, A_tilde φ ∈ γ₁ ∧ A_tilde φ ∈ rayLine O φ)
    (hB_mem : ∀ᶠ φ in 𝓝 φ₀, B_tilde φ ∈ γ₂ ∧ B_tilde φ ∈ rayLine O φ)
    (ht₁ : IsTangentLine2D γ₁ (A_tilde φ₀) t₁) (ht₂ : IsTangentLine2D γ₂ (B_tilde φ₀) t₂)
    (hOt₁ : O ∉ t₁) (hOt₂ : O ∉ t₂)
    (hB_seg : B_tilde φ₀ ∈ segment ℝ O (A_tilde φ₀)) :
    let g := fun φ ↦ dist O (A_tilde φ) - dist O (B_tilde φ)
    DifferentiableAt ℝ g φ₀ ∧
      (deriv g φ₀ = 0 ↔
        ConcurrentPerpendiculars t₁ t₂ (rayLine O φ₀) (A_tilde φ₀) (B_tilde φ₀) O) ∧
      ((IsLocalMin g φ₀ ∨ IsLocalMax g φ₀) →
        ConcurrentPerpendiculars t₁ t₂ (rayLine O φ₀) (A_tilde φ₀) (B_tilde φ₀) O) := by
  intro g
  have ht₁_line := (isTangentLine2D_iff.mp ht₁).2.1
  have ht₂_line := (isTangentLine2D_iff.mp ht₂).2.1
  obtain ⟨tA, htA⟩ := mem_rayLine_iff.mp hA_mem.self_of_nhds.2
  have htA_ne : tA ≠ 0 := by
    rintro rfl; simp only [zero_smul, add_zero] at htA; exact hOt₁ (htA ▸ ht₁_line)
  rw [segment_eq_image] at hB_seg; rcases hB_seg with ⟨s, hs, hBs⟩
  have hB_eq : B_tilde φ₀ = O + (s * tA) • unitDir φ₀ := by rw [← hBs, htA]; module
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exfalso; apply hOt₂; simpa using (by rw [← hBs]; simp : B_tilde φ₀ = O) ▸ ht₂_line
    · exact hpos
  have hsign : Real.sign (s * tA) = Real.sign tA := by
    rcases lt_or_gt_of_ne htA_ne with h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hs_pos h)]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hs_pos h)]
  obtain ⟨u₁, ht₁_eq, h1_rot, hdA⟩ :=
    hasDerivAt_radial_of_tangent_at ht₁ hOt₁ hA_cont rfl htA hA_mem
  obtain ⟨u₂, ht₂_eq, h2_rot, hdB⟩ :=
    hasDerivAt_radial_of_tangent_at ht₂ hOt₂ hB_cont rfl hB_eq hB_mem
  have hg_deriv : HasDerivAt g
      (Real.sign tA * (⟪u₁, A_tilde φ₀ - O⟫_ℝ / ⟪u₁, rot90 (unitDir φ₀)⟫_ℝ -
        ⟪u₂, B_tilde φ₀ - O⟫_ℝ / ⟪u₂, rot90 (unitDir φ₀)⟫_ℝ)) φ₀ := by
    convert hdA.sub (hsign ▸ hdB) using 1; ring
  have hsign_ne : Real.sign tA ≠ 0 := by
    rcases lt_or_gt_of_ne htA_ne with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have hcpp_iff : deriv g φ₀ = 0 ↔
      ConcurrentPerpendiculars t₁ t₂ (rayLine O φ₀) (A_tilde φ₀) (B_tilde φ₀) O := by
    rw [hg_deriv.deriv, mul_eq_zero, or_iff_right hsign_ne, sub_eq_zero, ht₁_eq, ht₂_eq]
    exact (concurrentPerpendiculars_iff_perp_points_eq h1_rot h2_rot).symm
  exact ⟨hg_deriv.differentiableAt, hcpp_iff,
    fun hext ↦ hcpp_iff.mp (hext.elim IsLocalMin.deriv_eq_zero IsLocalMax.deriv_eq_zero)⟩

/-- **Remark 19** (lines 828–853, interior version):
for two smooth plane curves `γ₁, γ₂` with tangent lines `t₁, t₂` at `A_tilde φ₀, B_tilde φ₀` not
passing through `O`, if `O ∈ segment ℝ (A_tilde φ₀) (B_tilde φ₀)`, then at `φ₀`,
`deriv (fun φ ↦ dist O (A_tilde φ) + dist O (B_tilde φ)) φ₀ = 0` (and in particular at any local
minimum or local maximum) iff `ConcurrentPerpendiculars t₁ t₂ (rayLine O φ₀) A₀ B₀ O`. -/
theorem remark_smooth_curves_interior_cpp {γ₁ γ₂ : Set E2} {O : E2}
    {t₁ t₂ : AffineSubspace ℝ E2} {A_tilde B_tilde : ℝ → E2} {φ₀ : ℝ}
    (hA_cont : ContinuousAt A_tilde φ₀) (hB_cont : ContinuousAt B_tilde φ₀)
    (hA_mem : ∀ᶠ φ in 𝓝 φ₀, A_tilde φ ∈ γ₁ ∧ A_tilde φ ∈ rayLine O φ)
    (hB_mem : ∀ᶠ φ in 𝓝 φ₀, B_tilde φ ∈ γ₂ ∧ B_tilde φ ∈ rayLine O φ)
    (ht₁ : IsTangentLine2D γ₁ (A_tilde φ₀) t₁) (ht₂ : IsTangentLine2D γ₂ (B_tilde φ₀) t₂)
    (hOt₁ : O ∉ t₁) (hOt₂ : O ∉ t₂)
    (hO_seg : O ∈ segment ℝ (A_tilde φ₀) (B_tilde φ₀)) :
    let f := fun φ ↦ dist O (A_tilde φ) + dist O (B_tilde φ)
    DifferentiableAt ℝ f φ₀ ∧
      (deriv f φ₀ = 0 ↔
        ConcurrentPerpendiculars t₁ t₂ (rayLine O φ₀) (A_tilde φ₀) (B_tilde φ₀) O) ∧
      ((IsLocalMin f φ₀ ∨ IsLocalMax f φ₀) →
        ConcurrentPerpendiculars t₁ t₂ (rayLine O φ₀) (A_tilde φ₀) (B_tilde φ₀) O) := by
  intro f
  have ht₁_line := (isTangentLine2D_iff.mp ht₁).2.1
  have ht₂_line := (isTangentLine2D_iff.mp ht₂).2.1
  obtain ⟨tA, htA⟩ := mem_rayLine_iff.mp hA_mem.self_of_nhds.2
  have htA_ne : tA ≠ 0 := by
    rintro rfl; simp only [zero_smul, add_zero] at htA; exact hOt₁ (htA ▸ ht₁_line)
  rw [segment_eq_image] at hO_seg; rcases hO_seg with ⟨s, hs, hOs⟩
  have hs0 : s ≠ 0 := by
    rintro rfl; exact hOt₁ ((by simpa using hOs : A_tilde φ₀ = O) ▸ ht₁_line)
  have hs1 : s ≠ 1 := by
    rintro rfl; exact hOt₂ ((by simpa using hOs : B_tilde φ₀ = O) ▸ ht₂_line)
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
  have h1s_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
  set tB : ℝ := -((1 - s) / s * tA)
  have hB_eq : B_tilde φ₀ = O + tB • unitDir φ₀ := by
    have hO_comb : s • B_tilde φ₀ = O - (1 - s) • A_tilde φ₀ := eq_sub_of_add_eq' hOs
    have hB_sub : s • (B_tilde φ₀ - O) = -((1 - s) • (A_tilde φ₀ - O)) := by
      rw [smul_sub, hO_comb]; module
    have h1 := congr_arg (s⁻¹ • ·) hB_sub
    rw [inv_smul_smul₀ hs_pos.ne', htA, add_sub_cancel_left] at h1
    rw [← add_sub_cancel O (B_tilde φ₀), h1]; dsimp [tB]; module
  have hsign : Real.sign tB = -Real.sign tA := by
    dsimp [tB]; have hq : 0 < (1 - s) / s := div_pos h1s_pos hs_pos
    rcases lt_or_gt_of_ne htA_ne with h | h
    · rw [Real.sign_of_neg h, Real.sign_of_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hq h))]
      norm_num
    · rw [Real.sign_of_pos h, Real.sign_of_neg (neg_lt_zero.mpr (mul_pos hq h))]
  obtain ⟨u₁, ht₁_eq, h1_rot, hdA⟩ :=
    hasDerivAt_radial_of_tangent_at ht₁ hOt₁ hA_cont rfl htA hA_mem
  obtain ⟨u₂, ht₂_eq, h2_rot, hdB⟩ :=
    hasDerivAt_radial_of_tangent_at ht₂ hOt₂ hB_cont rfl hB_eq hB_mem
  have hf_deriv : HasDerivAt f
      (Real.sign tA * (⟪u₁, A_tilde φ₀ - O⟫_ℝ / ⟪u₁, rot90 (unitDir φ₀)⟫_ℝ -
        ⟪u₂, B_tilde φ₀ - O⟫_ℝ / ⟪u₂, rot90 (unitDir φ₀)⟫_ℝ)) φ₀ := by
    convert hdA.add (hsign ▸ hdB) using 1; ring
  have hsign_ne : Real.sign tA ≠ 0 := by
    rcases lt_or_gt_of_ne htA_ne with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have hcpp_iff : deriv f φ₀ = 0 ↔
      ConcurrentPerpendiculars t₁ t₂ (rayLine O φ₀) (A_tilde φ₀) (B_tilde φ₀) O := by
    rw [hf_deriv.deriv, mul_eq_zero, or_iff_right hsign_ne, sub_eq_zero, ht₁_eq, ht₂_eq]
    exact (concurrentPerpendiculars_iff_perp_points_eq h1_rot h2_rot).symm
  exact ⟨hf_deriv.differentiableAt, hcpp_iff,
    fun hext ↦ hcpp_iff.mp (hext.elim IsLocalMin.deriv_eq_zero IsLocalMax.deriv_eq_zero)⟩

end SmoothCurveRemark

/-! ### Higher-dimensional hyperplanes, normal lines, and chord extrema -/

section HigherDimHyperplanes

/-- A hyperplane `H` supports `C ⊂ E n` at `A` if `A ∈ C ∩ H` and `C` lies in one closed
half-space bounded by `H` (`kmn.tex`, lines 881–882). -/
def IsSupportingHyperplane {n : ℕ} (C : Set (E n)) (A : E n)
    (H : AffineSubspace ℝ (E n)) : Prop :=
  A ∈ C ∧ A ∈ H ∧
    ∃ u : E n, u ≠ 0 ∧ H = AffineSubspace.mk' A (Submodule.span ℝ {u})ᗮ ∧
      ∀ X ∈ C, ⟪u, X - A⟫_ℝ ≤ 0

lemma isSupportingHyperplane_iff {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} :
    IsSupportingHyperplane C A H ↔
      A ∈ C ∧ A ∈ H ∧
        ∃ u : E n, u ≠ 0 ∧ H = AffineSubspace.mk' A (Submodule.span ℝ {u})ᗮ ∧
          ∀ X ∈ C, ⟪u, X - A⟫_ℝ ≤ 0 := Iff.rfl

lemma IsSupportingHyperplane.mem_set {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} (h : IsSupportingHyperplane C A H) : A ∈ C := h.1

lemma IsSupportingHyperplane.mem_hyperplane {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} (h : IsSupportingHyperplane C A H) : A ∈ H := h.2.1

lemma IsSupportingHyperplane.finrank_direction {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} (h : IsSupportingHyperplane C A H) :
    Module.finrank ℝ H.direction + 1 = n := by
  rcases h with ⟨_, _, u, hu, rfl, _⟩
  rw [AffineSubspace.direction_mk']
  have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
  rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h1
  omega

lemma IsSupportingHyperplane.exists_unit_normal {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} (h : IsSupportingHyperplane C A H) :
    ∃ u : E n, ‖u‖ = 1 ∧ H = AffineSubspace.mk' A (Submodule.span ℝ {u})ᗮ ∧
      ∀ X ∈ C, ⟪u, X - A⟫_ℝ ≤ 0 := by
  rcases h with ⟨_, _, u₀, hu₀, rfl, hle⟩
  refine ⟨‖u₀‖⁻¹ • u₀, ?_, ?_, fun X hX ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  · congr 2; exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by positivity)) u₀).symm
  · rw [inner_smul_left, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hle X hX)

lemma IsSupportingHyperplane.not_mem_interior {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} (h : IsSupportingHyperplane C A H)
    {X : E n} (hXH : X ∈ H) : X ∉ interior C := fun hXint ↦ by
  rcases h.exists_unit_normal with ⟨u, hu, rfl, hle⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hXint) with ⟨r, hr, hball⟩
  have hX_mem : X + (r / 2) • u ∈ C := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hu, mul_one]; linarith)
  have horth : ⟪u, X - A⟫_ℝ = 0 := by
    rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub] at hXH
    exact hXH u (Submodule.subset_span (Set.mem_singleton u))
  have hbad := hle (X + (r / 2) • u) hX_mem
  rw [add_sub_right_comm, inner_add_right, horth, zero_add, inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hbad
  linarith

/-- Normal line to an affine hyperplane `H` passing through `A` (`kmn.tex`, line 894). -/
noncomputable def normalLine {n : ℕ} (H : AffineSubspace ℝ (E n)) (A : E n) :
    AffineSubspace ℝ (E n) :=
  AffineSubspace.mk' A H.directionᗮ

lemma mem_normalLine_iff {n : ℕ} {H : AffineSubspace ℝ (E n)} {A X : E n} :
    X ∈ normalLine H A ↔ ∀ v ∈ H.direction, ⟪v, X - A⟫_ℝ = 0 := by
  rw [normalLine, AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub]

@[simp]
lemma self_mem_normalLine {n : ℕ} (H : AffineSubspace ℝ (E n)) (A : E n) :
    A ∈ normalLine H A :=
  mem_normalLine_iff.mpr fun _ _ ↦ by simp

lemma mem_normalLine_mk'_orth_iff {n : ℕ} {P u A X : E n} :
    X ∈ normalLine (AffineSubspace.mk' P (Submodule.span ℝ {u})ᗮ) A ↔
      ∃ t : ℝ, X = A + t • u := by
  rw [normalLine, AffineSubspace.direction_mk', Submodule.orthogonal_orthogonal,
    AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, eq_add_of_sub_eq' ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]; abel⟩⟩

lemma normalLine_eq_perpLine_e2 (H : AffineSubspace ℝ E2) (A : E2) :
    normalLine H A = perpLine H A :=
  SetLike.ext fun _ ↦ by rw [mem_normalLine_iff, mem_perpLine_iff]

/-- Hyperplane through `O` orthogonal to the line `AB` (`kmn.tex`, line 895). -/
noncomputable def orthogonalHyperplane {n : ℕ} (O A B : E n) : AffineSubspace ℝ (E n) :=
  AffineSubspace.mk' O (Submodule.span ℝ {B - A})ᗮ

lemma mem_orthogonalHyperplane_iff {n : ℕ} {O A B X : E n} :
    X ∈ orthogonalHyperplane O A B ↔ ⟪B - A, X - O⟫_ℝ = 0 := by
  rw [orthogonalHyperplane, AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub]
  refine ⟨fun h ↦ h (B - A) (Submodule.subset_span (Set.mem_singleton _)), fun h v hv ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
  rw [inner_smul_left, conj_trivial, h, mul_zero]

@[simp]
lemma self_mem_orthogonalHyperplane {n : ℕ} (O A B : E n) :
    O ∈ orthogonalHyperplane O A B :=
  mem_orthogonalHyperplane_iff.mpr (by simp)

/-- Smooth convex set in `E n`: convex with nonempty interior and a unique supporting hyperplane
at every point of its boundary (`kmn.tex`, lines 884–885). -/
def IsSmoothConvex {n : ℕ} (D : Set (E n)) : Prop :=
  Convex ℝ D ∧ (interior D).Nonempty ∧
    ∀ A ∈ frontier D, ∃! H : AffineSubspace ℝ (E n), IsSupportingHyperplane D A H

lemma isSmoothConvex_iff {n : ℕ} {D : Set (E n)} :
    IsSmoothConvex D ↔ Convex ℝ D ∧ (interior D).Nonempty ∧
      ∀ A ∈ frontier D, ∃! H : AffineSubspace ℝ (E n), IsSupportingHyperplane D A H :=
  Iff.rfl

/-- Supporting hyperplane existence at every boundary point of a closed convex set with nonempty
interior (`kmn.tex`, lines 883–884). -/
theorem exists_isSupportingHyperplane_of_mem_frontier {n : ℕ} {C : Set (E n)} {A : E n}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    (hA : A ∈ frontier C) : ∃ H : AffineSubspace ℝ (E n), IsSupportingHyperplane C A H := by
  rw [hC_closed.frontier_eq] at hA
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC_conv.interior isOpen_interior hA.2
  set u : E n := (InnerProductSpace.toDual ℝ (E n)).symm f
  have hfu : ∀ x : E n, ⟪u, x⟫_ℝ = f x := fun _ ↦ InnerProductSpace.toDual_symm_apply
  have ⟨y₀, hy₀⟩ := hC_int
  refine ⟨AffineSubspace.mk' A (Submodule.span ℝ {u})ᗮ, hA.1, AffineSubspace.self_mem_mk' _ _,
    u, fun h0 ↦ ?_, rfl, fun X hX ↦ ?_⟩
  · have hlt := hf y₀ hy₀; simp only [← hfu, h0, inner_zero_left] at hlt
    exact lt_irrefl (0 : ℝ) hlt
  · rw [inner_sub_right, sub_nonpos, hfu, hfu]
    exact ((isClosed_Iic.preimage f.continuous).closure_subset_iff.mpr (fun z hz ↦ (hf z hz).le))
      (hC_conv.closure_interior_eq_closure_of_nonempty_interior hC_int ▸ subset_closure hX)

lemma isSupportingHyperplane_iff_isSupportingLine2D {C : Set E2} {A : E2}
    {H : AffineSubspace ℝ E2} :
    IsSupportingHyperplane C A H ↔ IsSupportingLine2D C A H := by
  constructor
  · rintro ⟨hAC, hAH, u, hu, rfl, hle⟩
    rw [isSupportingLine2D_iff]
    refine ⟨hAC, hAH, ?_, u, hu, fun v hv ↦ ?_, hle⟩
    · have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
      rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h1
      rw [AffineSubspace.direction_mk']; linarith
    · rw [AffineSubspace.direction_mk', Submodule.mem_orthogonal] at hv
      exact hv u (Submodule.subset_span (Set.mem_singleton u))
  · intro hH
    rcases isSupportingLine2D_iff.mp hH with ⟨hAC, hAH, hdim, u, hu, horth, hle⟩
    refine ⟨hAC, hAH, u, hu, ?_, hle⟩
    refine AffineSubspace.ext_of_direction_eq ?_ ⟨A, hAH, AffineSubspace.self_mem_mk' _ _⟩
    rw [AffineSubspace.direction_mk']
    refine Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_) ?_
    · rw [Submodule.mem_orthogonal]; intro w hw
      rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
      rw [inner_smul_left, conj_trivial, horth v hv, mul_zero]
    · have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
      rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h1
      linarith

lemma isSmoothConvex2D_of_isSmoothConvex {D : Set E2} (hD_closed : IsClosed D)
    (hD_smooth : IsSmoothConvex D) : IsSmoothConvex2D D := by
  rw [isSmoothConvex2D_iff, isSmoothCurve2D_iff]
  refine ⟨hD_smooth.1, fun P hP ↦ ?_⟩
  rcases hD_smooth.2.2 P hP with ⟨H, hH, hHu⟩
  exact ⟨H, (isTangentLine2D_frontier_iff_unique_isSupportingLine2D hD_closed hD_smooth.1
    hD_smooth.2.1 hP).mpr ⟨isSupportingHyperplane_iff_isSupportingLine2D.mp hH,
      fun l hl ↦ hHu l (isSupportingHyperplane_iff_isSupportingLine2D.mpr hl)⟩⟩

lemma isSmoothPlaneConvex_of_isSmoothConvex2D {D : Set E2} (hD_smooth : IsSmoothConvex2D D) :
    IsSmoothPlaneConvex D := by
  rw [isSmoothConvex2D_iff, isSmoothCurve2D_iff] at hD_smooth
  rw [isSmoothPlaneConvex_iff]
  refine ⟨hD_smooth.1, fun P hP ↦ ?_⟩
  obtain ⟨p, hp⟩ := hD_smooth.2 P hP
  rcases isTangentLine2D_iff.mp hp with
    ⟨_, _, _, r, e, h, hr, he, hp_eq, hcont, hderiv, hgraph⟩
  set n : E2 := -rot90 e
  have hn : ‖n‖ = 1 := by dsimp [n]; rw [norm_neg, norm_rot90, he]
  have hrot_n : rot90 n = e := by dsimp [n]; rw [rot90_neg, rot90_rot90, neg_neg]
  have hneg_n : -n = rot90 e := by dsimp [n]; rw [neg_neg]
  have hh0 : h 0 = 0 := by
    have hm : P ∈ frontier D ∩ Metric.ball P r := ⟨hP, Metric.mem_ball_self hr⟩
    rw [hgraph] at hm; simpa using hm.2.symm
  refine ⟨p, ?_⟩
  rw [isPlaneTangentLine_iff]
  refine ⟨hP, n, r, r, h, hn, hr, hr, by rw [hp_eq, hrot_n], hcont.continuousOn, hh0, hderiv,
    fun X hX ↦ ?_⟩
  have hiff : X ∈ frontier D ↔ X ∈ Metric.ball P r ∧ ⟪rot90 e, X - P⟫_ℝ = h ⟪e, X - P⟫_ℝ :=
    ⟨fun hXD ↦ (Set.ext_iff.mp hgraph X).mp ⟨hXD, hX⟩,
     fun h1 ↦ ((Set.ext_iff.mp hgraph X).mpr h1).1⟩
  rw [hiff, hrot_n, hneg_n]
  refine ⟨fun h1 ↦ ⟨?_, h1.2⟩, fun h1 ↦ ⟨hX, h1.2⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hX
  have hcs := abs_real_inner_le_norm e (X - P)
  rw [he, one_mul] at hcs
  exact abs_lt.mp (lt_of_le_of_lt hcs hX)

/-! ### Higher-dimensional chords and Definition 20 -/

/-- Chord `[AB]` through interior point `O` with endpoints `A, B ∈ frontier C`
(`kmn.tex`, lines 864–866). -/
def IsInteriorChord {n : ℕ} (C : Set (E n)) (O A B : E n) : Prop :=
  A ∈ frontier C ∧ B ∈ frontier C ∧ O ∈ segment ℝ A B

lemma isInteriorChord_iff {n : ℕ} {C : Set (E n)} {O A B : E n} :
    IsInteriorChord C O A B ↔ A ∈ frontier C ∧ B ∈ frontier C ∧ O ∈ segment ℝ A B := Iff.rfl

/-- Local minimizer `[A*, B*]` for `F([AB]) = |AB|` (`kmn.tex`, Def. 20, lines 867–874). -/
def IsInteriorChordLocalMin {n : ℕ} (C : Set (E n)) (O A_star B_star : E n) : Prop :=
  IsInteriorChord C O A_star B_star ∧
    ∃ U V : Set (E n), IsOpen U ∧ IsOpen V ∧ A_star ∈ U ∧ B_star ∈ V ∧
      ∀ A B : E n, IsInteriorChord C O A B → A ∈ U → B ∈ V →
        dist A_star B_star ≤ dist A B

lemma isInteriorChordLocalMin_iff {n : ℕ} {C : Set (E n)} {O A_star B_star : E n} :
    IsInteriorChordLocalMin C O A_star B_star ↔
      IsInteriorChord C O A_star B_star ∧
        ∃ U V : Set (E n), IsOpen U ∧ IsOpen V ∧ A_star ∈ U ∧ B_star ∈ V ∧
          ∀ A B : E n, IsInteriorChord C O A B → A ∈ U → B ∈ V →
            dist A_star B_star ≤ dist A B := Iff.rfl

/-- Local maximizer `[A*, B*]` for `F([AB]) = |AB|` (`kmn.tex`, Def. 20, lines 867–874). -/
def IsInteriorChordLocalMax {n : ℕ} (C : Set (E n)) (O A_star B_star : E n) : Prop :=
  IsInteriorChord C O A_star B_star ∧
    ∃ U V : Set (E n), IsOpen U ∧ IsOpen V ∧ A_star ∈ U ∧ B_star ∈ V ∧
      ∀ A B : E n, IsInteriorChord C O A B → A ∈ U → B ∈ V →
        dist A B ≤ dist A_star B_star

lemma isInteriorChordLocalMax_iff {n : ℕ} {C : Set (E n)} {O A_star B_star : E n} :
    IsInteriorChordLocalMax C O A_star B_star ↔
      IsInteriorChord C O A_star B_star ∧
        ∃ U V : Set (E n), IsOpen U ∧ IsOpen V ∧ A_star ∈ U ∧ B_star ∈ V ∧
          ∀ A B : E n, IsInteriorChord C O A B → A ∈ U → B ∈ V →
            dist A B ≤ dist A_star B_star := Iff.rfl

lemma IsInteriorChord.ne_endpoints {n : ℕ} {C : Set (E n)} {O A B : E n}
    (hO : O ∈ interior C) (h : IsInteriorChord C O A B) :
    A ≠ B ∧ A ≠ O ∧ B ≠ O := by
  have hAO : A ≠ O := fun h0 ↦ h.1.2 (h0 ▸ hO)
  have hBO : B ≠ O := fun h0 ↦ h.2.1.2 (h0 ▸ hO)
  have hAB : A ≠ B := fun h0 ↦ by
    have hmem := h.2.2; rw [h0, segment_same] at hmem; exact hBO hmem.symm
  exact ⟨hAB, hAO, hBO⟩

/-- Chord `[AB]` cut from `C` by a line through exterior point `O ∉ C`, with `A, B ∈ frontier C`
and `B ∈ segment ℝ O A` (`kmn.tex`, lines 973–976, 1033). -/
def IsExteriorChord {n : ℕ} (C : Set (E n)) (O A B : E n) : Prop :=
  A ∈ frontier C ∧ B ∈ frontier C ∧ B ∈ segment ℝ O A ∧
    (AffineSubspace.mk' O (Submodule.span ℝ {A - O}) : Set (E n)) ∩ C = segment ℝ A B

lemma isExteriorChord_iff {n : ℕ} {C : Set (E n)} {O A B : E n} :
    IsExteriorChord C O A B ↔
      A ∈ frontier C ∧ B ∈ frontier C ∧ B ∈ segment ℝ O A ∧
        (AffineSubspace.mk' O (Submodule.span ℝ {A - O}) : Set (E n)) ∩ C = segment ℝ A B :=
  Iff.rfl

/-- Local minimizer `[A*, B*]` for `G([AB]) = |AB|` (`kmn.tex`, lines 975–976). -/
def IsExteriorChordLocalMin {n : ℕ} (C : Set (E n)) (O A_star B_star : E n) : Prop :=
  IsExteriorChord C O A_star B_star ∧
    ∃ U V : Set (E n), IsOpen U ∧ IsOpen V ∧ A_star ∈ U ∧ B_star ∈ V ∧
      ∀ A B : E n, IsExteriorChord C O A B → A ∈ U → B ∈ V →
        dist A_star B_star ≤ dist A B

lemma isExteriorChordLocalMin_iff {n : ℕ} {C : Set (E n)} {O A_star B_star : E n} :
    IsExteriorChordLocalMin C O A_star B_star ↔
      IsExteriorChord C O A_star B_star ∧
        ∃ U V : Set (E n), IsOpen U ∧ IsOpen V ∧ A_star ∈ U ∧ B_star ∈ V ∧
          ∀ A B : E n, IsExteriorChord C O A B → A ∈ U → B ∈ V →
            dist A_star B_star ≤ dist A B := Iff.rfl

/-- Local maximizer `[A*, B*]` for `G([AB]) = |AB|` (`kmn.tex`, lines 975–976). -/
def IsExteriorChordLocalMax {n : ℕ} (C : Set (E n)) (O A_star B_star : E n) : Prop :=
  IsExteriorChord C O A_star B_star ∧
    ∃ U V : Set (E n), IsOpen U ∧ IsOpen V ∧ A_star ∈ U ∧ B_star ∈ V ∧
      ∀ A B : E n, IsExteriorChord C O A B → A ∈ U → B ∈ V →
        dist A B ≤ dist A_star B_star

lemma isExteriorChordLocalMax_iff {n : ℕ} {C : Set (E n)} {O A_star B_star : E n} :
    IsExteriorChordLocalMax C O A_star B_star ↔
      IsExteriorChord C O A_star B_star ∧
        ∃ U V : Set (E n), IsOpen U ∧ IsOpen V ∧ A_star ∈ U ∧ B_star ∈ V ∧
          ∀ A B : E n, IsExteriorChord C O A B → A ∈ U → B ∈ V →
            dist A B ≤ dist A_star B_star := Iff.rfl

lemma IsExteriorChord.ne_origin {n : ℕ} {C : Set (E n)} {O A B : E n}
    (hC_closed : IsClosed C) (hO : O ∉ C) (h : IsExteriorChord C O A B) :
    A ≠ O ∧ B ≠ O := by
  have hA : A ∈ C := hC_closed.closure_eq ▸ frontier_subset_closure h.1
  have hB : B ∈ C := hC_closed.closure_eq ▸ frontier_subset_closure h.2.1
  exact ⟨fun h0 ↦ hO (h0 ▸ hA), fun h0 ↦ hO (h0 ▸ hB)⟩

end HigherDimHyperplanes

/-! ### 2D affine isometric embedding `PlaneIso2D` and Lemma 23 -/

section PlaneEmbeddings

/-- Isometric affine parametrization of a 2-plane in `E n` based at `O` with orthonormal frame
`(e₁, e₂)`. -/
structure PlaneIso2D {n : ℕ} (O : E n) where
  /-- First orthonormal basis vector in the 2-plane. -/
  e₁ : E n
  /-- Second orthonormal basis vector in the 2-plane. -/
  e₂ : E n
  norm_e₁ : ‖e₁‖ = 1
  norm_e₂ : ‖e₂‖ = 1
  inner_e₁₂ : ⟪e₁, e₂⟫_ℝ = 0

/-- Embed `x ∈ E2` into `E n` via `O + x 0 • e₁ + x 1 • e₂`. -/
@[expose] noncomputable def PlaneIso2D.toFun {n : ℕ} {O : E n} (p : PlaneIso2D O) (x : E2) : E n :=
  O + x 0 • p.e₁ + x 1 • p.e₂

lemma PlaneIso2D.toFun_def {n : ℕ} {O : E n} (p : PlaneIso2D O) (x : E2) :
    p.toFun x = O + x 0 • p.e₁ + x 1 • p.e₂ := rfl

/-- The affine map `E2 →ᵃ[ℝ] E n` associated to `p : PlaneIso2D O`. -/
@[expose] noncomputable def PlaneIso2D.toAffineMap {n : ℕ} {O : E n} (p : PlaneIso2D O) :
    E2 →ᵃ[ℝ] E n where
  toFun := p.toFun
  linear :=
    { toFun := fun x ↦ x 0 • p.e₁ + x 1 • p.e₂
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; module
      map_smul' := fun c x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  map_vadd' x y := by
    simp only [vadd_eq_add, PlaneIso2D.toFun, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    module

lemma PlaneIso2D.coe_toAffineMap {n : ℕ} {O : E n} (p : PlaneIso2D O) :
    (p.toAffineMap : E2 → E n) = p.toFun := rfl

/-- The 2-dimensional affine subspace spanned by `p : PlaneIso2D O`. -/
@[expose] noncomputable def PlaneIso2D.plane {n : ℕ} {O : E n} (p : PlaneIso2D O) :
    AffineSubspace ℝ (E n) :=
  AffineSubspace.mk' O (Submodule.span ℝ {p.e₁, p.e₂})

lemma PlaneIso2D.toFun_zero {n : ℕ} {O : E n} (p : PlaneIso2D O) : p.toFun 0 = O := by
  simp [PlaneIso2D.toFun]

lemma PlaneIso2D.inner_e₂₁ {n : ℕ} {O : E n} (p : PlaneIso2D O) : ⟪p.e₂, p.e₁⟫_ℝ = 0 := by
  rw [real_inner_comm, p.inner_e₁₂]

lemma PlaneIso2D.dist_toFun {n : ℕ} {O : E n} (p : PlaneIso2D O) (x y : E2) :
    dist (p.toFun x) (p.toFun y) = dist x y := by
  have he1 : ⟪p.e₁, p.e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_e₁, one_pow]
  have he2 : ⟪p.e₂, p.e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_e₂, one_pow]
  have hsub : p.toFun x - p.toFun y = (x 0 - y 0) • p.e₁ + (x 1 - y 1) • p.e₂ := by
    simp only [PlaneIso2D.toFun]; module
  have hnsq : ‖p.toFun x - p.toFun y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hsub]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      he1, he2, p.inner_e₁₂, p.inner_e₂₁, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnsq

lemma PlaneIso2D.isometry_toFun {n : ℕ} {O : E n} (p : PlaneIso2D O) : Isometry p.toFun :=
  Isometry.of_dist_eq p.dist_toFun

@[fun_prop]
lemma PlaneIso2D.continuous_toFun {n : ℕ} {O : E n} (p : PlaneIso2D O) : Continuous p.toFun :=
  p.isometry_toFun.continuous

lemma PlaneIso2D.injective_toFun {n : ℕ} {O : E n} (p : PlaneIso2D O) :
    Function.Injective p.toFun :=
  p.isometry_toFun.injective

lemma PlaneIso2D.inner_toFun_sub {n : ℕ} {O : E n} (p : PlaneIso2D O) (x y : E2) :
    ⟪p.toFun x - O, p.toFun y - O⟫_ℝ = ⟪x, y⟫_ℝ := by
  have he1 : ⟪p.e₁, p.e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_e₁, one_pow]
  have he2 : ⟪p.e₂, p.e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_e₂, one_pow]
  rw [show p.toFun x - O = x 0 • p.e₁ + x 1 • p.e₂ by simp [PlaneIso2D.toFun]; module,
    show p.toFun y - O = y 0 • p.e₁ + y 1 • p.e₂ by simp [PlaneIso2D.toFun]; module]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, he1, he2,
    p.inner_e₁₂, p.inner_e₂₁, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- Coordinate extraction `E n → E2` onto the plane of `p : PlaneIso2D O`. -/
@[expose] noncomputable def PlaneIso2D.coord {n : ℕ} {O : E n} (p : PlaneIso2D O) (v : E n) : E2 :=
  !₂[⟪p.e₁, v - O⟫_ℝ, ⟪p.e₂, v - O⟫_ℝ]

lemma PlaneIso2D.coord_toFun {n : ℕ} {O : E n} (p : PlaneIso2D O) (x : E2) :
    p.coord (p.toFun x) = x := by
  have he1 : ⟪p.e₁, p.e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_e₁, one_pow]
  have he2 : ⟪p.e₂, p.e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_e₂, one_pow]
  have hsub : p.toFun x - O = x 0 • p.e₁ + x 1 • p.e₂ := by
    simp only [PlaneIso2D.toFun]; module
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PlaneIso2D.coord, Matrix.cons_val_zero, hsub, inner_add_right,
      inner_smul_right, he1, p.inner_e₁₂, mul_one, mul_zero, add_zero]
  · simp only [Fin.mk_one, PlaneIso2D.coord, Matrix.cons_val_one, Matrix.cons_val_zero, hsub,
      inner_add_right, inner_smul_right, he2, p.inner_e₂₁, mul_one, mul_zero, zero_add]

lemma PlaneIso2D.mem_plane_iff {n : ℕ} {O : E n} (p : PlaneIso2D O) {v : E n} :
    v ∈ p.plane ↔ v = p.toFun (p.coord v) := by
  have he1 : ⟪p.e₁, p.e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_e₁, one_pow]
  have he2 : ⟪p.e₂, p.e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_e₂, one_pow]
  rw [PlaneIso2D.plane, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, hab⟩
    have h1 : ⟪p.e₁, v - O⟫_ℝ = a := by
      rw [← hab, inner_add_right, inner_smul_right, inner_smul_right, he1, p.inner_e₁₂]; ring
    have h2 : ⟪p.e₂, v - O⟫_ℝ = b := by
      rw [← hab, inner_add_right, inner_smul_right, inner_smul_right, p.inner_e₂₁, he2]; ring
    rw [PlaneIso2D.toFun, PlaneIso2D.coord]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2]
    rw [eq_add_of_sub_eq' hab.symm]; module
  · intro hv; refine ⟨⟪p.e₁, v - O⟫_ℝ, ⟪p.e₂, v - O⟫_ℝ, ?_⟩
    have hsub : p.toFun (p.coord v) - O = ⟪p.e₁, v - O⟫_ℝ • p.e₁ + ⟪p.e₂, v - O⟫_ℝ • p.e₂ := by
      simp only [PlaneIso2D.toFun, PlaneIso2D.coord, Matrix.cons_val_zero, Matrix.cons_val_one]
      module
    conv_rhs => rw [hv]
    rw [hsub]

lemma PlaneIso2D.range_toFun {n : ℕ} {O : E n} (p : PlaneIso2D O) :
    Set.range p.toFun = (p.plane : Set (E n)) := by
  ext v; exact ⟨fun ⟨x, hx⟩ ↦ p.mem_plane_iff.mpr (by rw [← hx, p.coord_toFun]),
    fun hv ↦ ⟨p.coord v, (p.mem_plane_iff.mp hv).symm⟩⟩

lemma PlaneIso2D.mem_plane_of_toFun {n : ℕ} {O : E n} (p : PlaneIso2D O) (x : E2) :
    p.toFun x ∈ p.plane :=
  p.range_toFun.subset ⟨x, rfl⟩

lemma PlaneIso2D.finrank_plane {n : ℕ} {O : E n} (p : PlaneIso2D O) :
    Module.finrank ℝ p.plane.direction = 2 := by
  have he1 : ⟪p.e₁, p.e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_e₁, one_pow]
  have he2 : ⟪p.e₂, p.e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_e₂, one_pow]
  rw [PlaneIso2D.plane, AffineSubspace.direction_mk']
  have hli : LinearIndependent ℝ ![p.e₁, p.e₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h1 := congr_arg (⟪p.e₁, ·⟫_ℝ) hg
    have h2 := congr_arg (⟪p.e₂, ·⟫_ℝ) hg
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_add_right, inner_smul_right, he1, he2, p.inner_e₁₂, p.inner_e₂₁,
      inner_zero_right] at h1 h2
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    fin_cases i <;> [exact hg0; exact hg1]
  have hsp : Submodule.span ℝ {p.e₁, p.e₂} = Submodule.span ℝ (Set.range ![p.e₁, p.e₂]) := by
    congr 1; ext v; simp [or_comm]
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

/-- Gram–Schmidt construction of `PlaneIso2D O` from a unit vector `e₁` and a vector `v` not in
`span ℝ {e₁}`, ensuring `O + v ∈ p.plane`. -/
@[expose] noncomputable def PlaneIso2D.ofUnitAndVec {n : ℕ} (O e₁ v : E n) (he₁ : ‖e₁‖ = 1)
    (hv : v ∉ Submodule.span ℝ {e₁}) : PlaneIso2D O :=
  let w : E n := v - ⟪e₁, v⟫_ℝ • e₁
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (Submodule.mem_span_singleton.mpr
    ⟨⟪e₁, v⟫_ℝ, (sub_eq_zero.mp h0).symm⟩)
  { e₁ := e₁
    e₂ := ‖w‖⁻¹ • w
    norm_e₁ := he₁
    norm_e₂ := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    inner_e₁₂ := by
      have he1_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
      dsimp [w]; rw [inner_smul_right, inner_sub_right, inner_smul_right, he1_sq]; ring }

lemma PlaneIso2D.ofUnitAndVec_e₁ {n : ℕ} (O e₁ v : E n) (he₁ : ‖e₁‖ = 1)
    (hv : v ∉ Submodule.span ℝ {e₁}) : (PlaneIso2D.ofUnitAndVec O e₁ v he₁ hv).e₁ = e₁ := rfl

lemma PlaneIso2D.add_mem_ofUnitAndVec_plane {n : ℕ} (O e₁ v : E n) (he₁ : ‖e₁‖ = 1)
    (hv : v ∉ Submodule.span ℝ {e₁}) :
    O + v ∈ (PlaneIso2D.ofUnitAndVec O e₁ v he₁ hv).plane := by
  set w : E n := v - ⟪e₁, v⟫_ℝ • e₁
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (Submodule.mem_span_singleton.mpr
    ⟨⟪e₁, v⟫_ℝ, (sub_eq_zero.mp h0).symm⟩)
  rw [PlaneIso2D.plane, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
    Submodule.mem_span_pair]
  refine ⟨⟪e₁, v⟫_ℝ, ‖w‖, ?_⟩
  change ⟪e₁, v⟫_ℝ • e₁ + ‖w‖ • (‖w‖⁻¹ • w) = v
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_smul]; dsimp [w]; abel

/-- Construct `PlaneIso2D O` spanning any given 2-dimensional affine subspace `P` containing `O`. -/
lemma PlaneIso2D.exists_eq_plane {n : ℕ} {O : E n} {P : AffineSubspace ℝ (E n)}
    (hO : O ∈ P) (hdim : Module.finrank ℝ P.direction = 2) :
    ∃ p : PlaneIso2D O, p.plane = P := by
  obtain ⟨u, hu, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := P.direction)
    (fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega)
  set e₁ : E n := ‖u‖⁻¹ • u
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have he₁_mem : e₁ ∈ P.direction := P.direction.smul_mem _ hu
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₁; norm_num at he₁
  have hne_span : Submodule.span ℝ {e₁} ≠ P.direction := fun h ↦ by
    have h_eq := congr_arg (fun S : Submodule ℝ (E n) ↦ Module.finrank ℝ S) h
    rw [hdim, finrank_span_singleton he₁_ne] at h_eq
    omega
  have hnot_le : ¬ P.direction ≤ Submodule.span ℝ {e₁} := fun hle ↦
    hne_span (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr he₁_mem)
      (by have hle_dim := Submodule.finrank_mono hle
          rw [hdim, finrank_span_singleton he₁_ne] at hle_dim
          omega))
  obtain ⟨v, hv_dir, hv_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  set p := PlaneIso2D.ofUnitAndVec O e₁ v he₁ hv_not
  have hO_p : O ∈ p.plane := by simpa only [p.toFun_zero] using p.mem_plane_of_toFun 0
  refine ⟨p, AffineSubspace.ext_of_direction_eq ?_ ⟨O, hO_p, hO⟩⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [p.finrank_plane, hdim])
  rw [PlaneIso2D.plane, AffineSubspace.direction_mk', Submodule.span_le]
  intro x hx; rcases hx with rfl | rfl
  · exact he₁_mem
  · change ‖v - ⟪e₁, v⟫_ℝ • e₁‖⁻¹ • (v - ⟪e₁, v⟫_ℝ • e₁) ∈ P.direction
    exact P.direction.smul_mem _ (P.direction.sub_mem hv_dir (P.direction.smul_mem _ he₁_mem))

lemma PlaneIso2D.preimage_isClosed {n : ℕ} {O : E n} (p : PlaneIso2D O) {C : Set (E n)}
    (hC : IsClosed C) : IsClosed (p.toFun ⁻¹' C) :=
  hC.preimage p.continuous_toFun

lemma PlaneIso2D.preimage_convex {n : ℕ} {O : E n} (p : PlaneIso2D O) {C : Set (E n)}
    (hC : Convex ℝ C) : Convex ℝ (p.toFun ⁻¹' C) := by
  change Convex ℝ (p.toAffineMap ⁻¹' C); exact hC.affine_preimage p.toAffineMap

lemma PlaneIso2D.interior_preimage_eq {n : ℕ} {O : E n} (p : PlaneIso2D O) {C : Set (E n)}
    (hC_conv : Convex ℝ C) (hmeet : ((p.plane : Set (E n)) ∩ interior C).Nonempty) :
    interior (p.toFun ⁻¹' C) = p.toFun ⁻¹' interior C := by
  ext x; constructor
  · intro hx
    rcases hmeet with ⟨z₀, hz₀_plane, hz₀_int⟩
    obtain ⟨x₀, rfl⟩ := p.range_toFun.symm.subset hz₀_plane
    rcases eq_or_ne x x₀ with rfl | hne
    · exact hz₀_int
    · rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨r, hr, hball⟩
      have hnx : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      set ε : ℝ := r / (2 * ‖x - x₀‖)
      have hε : 0 < ε := div_pos hr (by positivity)
      set y : E2 := x + ε • (x - x₀)
      have hy_mem : p.toFun y ∈ C := hball (by
        rw [Metric.mem_ball, dist_eq_norm, show y - x = ε • (x - x₀) by dsimp [y]; abel,
          norm_smul, Real.norm_of_nonneg hε.le, show ε * ‖x - x₀‖ = r / 2 by
            dsimp [ε]; field_simp [hnx.ne']]
        linarith)
      have hcombo_e2 : x = (1 / (1 + ε)) • y + (ε / (1 + ε)) • x₀ := by
        dsimp [y]; ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [show (1 : ℝ) + ε ≠ 0 by linarith]; ring
      have hx_combo : p.toFun x = (1 / (1 + ε)) • p.toFun y + (ε / (1 + ε)) • p.toFun x₀ := by
        rw [hcombo_e2]
        simp only [PlaneIso2D.toFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : (1 / (1 + ε)) + (ε / (1 + ε)) = 1 := by
          field_simp [show (1 : ℝ) + ε ≠ 0 by linarith]
        calc O + (1 / (1 + ε) * y 0 + ε / (1 + ε) * x₀ 0) • p.e₁ +
              (1 / (1 + ε) * y 1 + ε / (1 + ε) * x₀ 1) • p.e₂
            = (1 / (1 + ε) + ε / (1 + ε)) • O +
                (1 / (1 + ε) * y 0 + ε / (1 + ε) * x₀ 0) • p.e₁ +
                (1 / (1 + ε) * y 1 + ε / (1 + ε) * x₀ 1) • p.e₂ := by rw [h1, one_smul]
          _ = (1 / (1 + ε)) • (O + y 0 • p.e₁ + y 1 • p.e₂) +
                (ε / (1 + ε)) • (O + x₀ 0 • p.e₁ + x₀ 1 • p.e₂) := by module
      change p.toFun x ∈ interior C
      rw [hx_combo]
      exact hC_conv.combo_self_interior_mem_interior hy_mem hz₀_int (by positivity) (by positivity)
        (by field_simp [show (1 : ℝ) + ε ≠ 0 by linarith])
  · intro hx; exact interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage p.continuous_toFun) hx

lemma PlaneIso2D.frontier_preimage_eq {n : ℕ} {O : E n} (p : PlaneIso2D O) {C : Set (E n)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hmeet : ((p.plane : Set (E n)) ∩ interior C).Nonempty) :
    frontier (p.toFun ⁻¹' C) = p.toFun ⁻¹' frontier C := by
  rw [(p.preimage_isClosed hC_closed).frontier_eq, hC_closed.frontier_eq,
    p.interior_preimage_eq hC_conv hmeet]; rfl

private lemma extend_supportingLine_to_hyperplane {n : ℕ} {D : Set (E n)}
    (hD_conv : Convex ℝ D) (hD_int : (interior D).Nonempty)
    {O : E n} (p : PlaneIso2D O) {x : E2} {l : AffineSubspace ℝ E2}
    (hmeet : ((p.plane : Set (E n)) ∩ interior D).Nonempty)
    (hl : IsSupportingLine2D (p.toFun ⁻¹' D) x l) :
    ∃ H : AffineSubspace ℝ (E n), IsSupportingHyperplane D (p.toFun x) H ∧
      l.map p.toAffineMap ≤ H := by
  set L : AffineSubspace ℝ (E n) := l.map p.toAffineMap
  have hdisj : Disjoint (interior D) (L : Set (E n)) := by
    rw [Set.disjoint_iff]; rintro z ⟨hz_int, ⟨y, hy_l, rfl⟩⟩
    have hy_int : y ∈ interior (p.toFun ⁻¹' D) :=
      (p.interior_preimage_eq hD_conv hmeet).symm ▸ hz_int
    exact hl.not_mem_interior hy_l hy_int
  obtain ⟨f, u, hf_lt, hf_ge⟩ :=
    geometric_hahn_banach_open hD_conv.interior isOpen_interior L.convex hdisj
  have hx_L : p.toFun x ∈ L := ⟨x, hl.mem_line, rfl⟩
  have hf_const : ∀ z ∈ L, f z = f (p.toFun x) := by
    intro z hz_L
    have hv_dir : z - p.toFun x ∈ L.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz_L hx_L
    have hf_sub : f (z - p.toFun x) = 0 := by
      by_contra hne
      set t : ℝ := (u - f (p.toFun x) - 1) / f (z - p.toFun x)
      have ht : f (p.toFun x + t • (z - p.toFun x)) < u := by
        rw [map_add, map_smul, smul_eq_mul]; dsimp [t]; rw [div_mul_cancel₀ _ hne]; linarith
      have hmem : p.toFun x + t • (z - p.toFun x) ∈ L := by
        rw [add_comm]
        exact AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem t hv_dir) hx_L
      linarith [hf_ge _ hmem]
    rw [map_sub, sub_eq_zero] at hf_sub; exact hf_sub
  set w : E n := (InnerProductSpace.toDual ℝ (E n)).symm f
  have hfw : ∀ z : E n, ⟪w, z⟫_ℝ = f z := fun _ ↦ InnerProductSpace.toDual_symm_apply
  have hfx_le : ∀ z ∈ D, f z ≤ f (p.toFun x) := fun z hz ↦ by
    have h1 : f z ≤ u := ((isClosed_Iic.preimage f.continuous).closure_subset_iff.mpr
      (fun a ha ↦ (hf_lt a ha).le))
      (hD_conv.closure_interior_eq_closure_of_nonempty_interior hD_int ▸ subset_closure hz)
    have h2 : u ≤ f (p.toFun x) := hf_ge (p.toFun x) hx_L
    linarith
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have ⟨y₀, hy₀⟩ := hD_int
    have h1 := hf_lt y₀ hy₀; have h2 := hf_ge (p.toFun x) hx_L
    simp only [← hfw, h0, inner_zero_left] at h1 h2; linarith
  refine ⟨AffineSubspace.mk' (p.toFun x) (Submodule.span ℝ {w})ᗮ,
    ⟨hl.mem_set, AffineSubspace.self_mem_mk' _ _, w, hw_ne, rfl, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
  · rw [inner_sub_right, sub_nonpos, hfw, hfw]; exact hfx_le z hz
  · rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub]
    intro v hv; rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
    rw [inner_smul_left, conj_trivial, hfw, map_sub, hf_const z hz, sub_self, mul_zero]

/-- **Lemma 23** (`kmn.tex`, lines 961–969):
if `D ⊂ E n` is a smooth closed convex set and `p : PlaneIso2D O` has `p.plane` intersecting
`interior D`, then `D₂ := p.toFun ⁻¹' D` is a smooth closed convex set in `E2` (satisfying
`IsSmoothConvex`, `IsSmoothConvex2D`, and `IsSmoothPlaneConvex`). -/
theorem lemma_smooth_convex_inter_plane {n : ℕ} {D : Set (E n)} {O : E n} (p : PlaneIso2D O)
    (hD_closed : IsClosed D) (hD_smooth : IsSmoothConvex D)
    (hmeet : ((p.plane : Set (E n)) ∩ interior D).Nonempty) :
    let D₂ := p.toFun ⁻¹' D
    IsClosed D₂ ∧ IsSmoothConvex D₂ ∧ IsSmoothConvex2D D₂ ∧ IsSmoothPlaneConvex D₂ := by
  intro D₂
  have hD₂_closed : IsClosed D₂ := p.preimage_isClosed hD_closed
  have hD₂_conv : Convex ℝ D₂ := p.preimage_convex hD_smooth.1
  have hD₂_int : (interior D₂).Nonempty := by
    have ⟨z, hz_plane, hz_int⟩ := hmeet
    obtain ⟨x, rfl⟩ := p.range_toFun.symm.subset hz_plane
    exact ⟨x, (p.interior_preimage_eq hD_smooth.1 hmeet).symm ▸ hz_int⟩
  have hD₂_smooth : IsSmoothConvex D₂ := by
    refine ⟨hD₂_conv, hD₂_int, fun x hx ↦ ?_⟩
    have hx_fr : p.toFun x ∈ frontier D := by
      rw [p.frontier_preimage_eq hD_closed hD_smooth.1 hmeet] at hx; exact hx
    obtain ⟨l₀, hl₀⟩ := exists_isSupportingLine2D_of_mem_frontier hD₂_closed hD₂_conv hD₂_int hx
    refine ⟨l₀, isSupportingHyperplane_iff_isSupportingLine2D.mpr hl₀, fun l₁ hl₁ ↦ ?_⟩
    have hl₁' := isSupportingHyperplane_iff_isSupportingLine2D.mp hl₁
    obtain ⟨H₀, hH₀, hLH₀⟩ :=
      extend_supportingLine_to_hyperplane hD_smooth.1 hD_smooth.2.1 p hmeet hl₀
    obtain ⟨H₁, hH₁, hLH₁⟩ :=
      extend_supportingLine_to_hyperplane hD_smooth.1 hD_smooth.2.1 p hmeet hl₁'
    obtain ⟨H_u, _, hH_uniq⟩ := hD_smooth.2.2 (p.toFun x) hx_fr
    have hHeq : H₀ = H₁ := (hH_uniq H₀ hH₀).trans (hH_uniq H₁ hH₁).symm
    have hnot_le : ¬ p.plane ≤ H₀ := fun hle ↦ by
      have ⟨z, hz_plane, hz_int⟩ := hmeet
      exact hH₀.not_mem_interior (hle hz_plane) hz_int
    have hdir_not : ¬ p.plane.direction ≤ H₀.direction := fun hle ↦ hnot_le (fun z hz ↦ by
      have hx_p : p.toFun x ∈ p.plane := p.mem_plane_of_toFun x
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction
        (hle (AffineSubspace.vsub_mem_direction hz hx_p)) hH₀.mem_hyperplane)
    have hinf_lt : Module.finrank ℝ (H₀ ⊓ p.plane).direction < 2 := by
      rw [← p.finrank_plane]
      have hsub : (H₀ ⊓ p.plane).direction ≤ p.plane.direction :=
        (AffineSubspace.direction_inf H₀ p.plane).trans inf_le_right
      refine lt_of_le_of_ne (Submodule.finrank_mono hsub) fun heq_dim ↦ hdir_not ?_
      have heq := Submodule.eq_of_le_of_finrank_eq hsub heq_dim
      have hle : (H₀ ⊓ p.plane).direction ≤ H₀.direction :=
        (AffineSubspace.direction_inf H₀ p.plane).trans inf_le_left
      rwa [heq] at hle
    have hl_le : ∀ {l : AffineSubspace ℝ E2}, IsSupportingLine2D D₂ x l →
        l.map p.toAffineMap ≤ H₀ → l.map p.toAffineMap = H₀ ⊓ p.plane := by
      intro l hl_sup hLH
      have hL_plane : l.map p.toAffineMap ≤ p.plane := by
        rintro _ ⟨y, _, rfl⟩; exact p.mem_plane_of_toFun y
      have hL_le : l.map p.toAffineMap ≤ H₀ ⊓ p.plane := le_inf hLH hL_plane
      have hdir_le2 : (l.map p.toAffineMap).direction ≤ (H₀ ⊓ p.plane).direction :=
        AffineSubspace.direction_le hL_le
      have hL_pos : 0 < Module.finrank ℝ (l.map p.toAffineMap).direction := by
        obtain ⟨v₀, hv₀, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := l.direction)
          (fun h0 ↦ by have hfd := hl_sup.finrank_direction; rw [h0, finrank_bot] at hfd; omega)
        have hmem : p.toAffineMap.linear v₀ ∈ (l.map p.toAffineMap).direction := by
          rw [AffineSubspace.map_direction]; exact Submodule.mem_map_of_mem hv₀
        have hne : p.toAffineMap.linear v₀ ≠ 0 := fun h0 ↦ hv₀_ne (p.injective_toFun (by
          have h1 : p.toFun v₀ = O + p.toAffineMap.linear v₀ := by
            change O + v₀ 0 • p.e₁ + v₀ 1 • p.e₂ = O + (v₀ 0 • p.e₁ + v₀ 1 • p.e₂)
            rw [add_assoc]
          rw [h1, h0, add_zero, p.toFun_zero]))
        exact Module.finrank_pos_iff.mpr ⟨⟨⟨p.toAffineMap.linear v₀, hmem⟩, 0,
          Subtype.coe_ne_coe.mp hne⟩⟩
      refine AffineSubspace.ext_of_direction_eq
        (Submodule.eq_of_le_of_finrank_eq hdir_le2 ?_)
        ⟨p.toFun x, ⟨x, hl_sup.mem_line, rfl⟩,
          ⟨hH₀.mem_hyperplane, p.mem_plane_of_toFun x⟩⟩
      have hge := Submodule.finrank_mono hdir_le2
      omega
    have hmap_eq : l₁.map p.toAffineMap = l₀.map p.toAffineMap :=
      (hl_le hl₁' (hHeq ▸ hLH₁)).trans (hl_le hl₀ hLH₀).symm
    ext y; constructor <;> intro hy
    · have : p.toFun y ∈ l₀.map p.toAffineMap := hmap_eq ▸ ⟨y, hy, rfl⟩
      rcases this with ⟨z, hz, hzy⟩; rwa [← p.injective_toFun hzy]
    · have : p.toFun y ∈ l₁.map p.toAffineMap := hmap_eq.symm ▸ ⟨y, hy, rfl⟩
      rcases this with ⟨z, hz, hzy⟩; rwa [← p.injective_toFun hzy]
  have h2d := isSmoothConvex2D_of_isSmoothConvex hD₂_closed hD₂_smooth
  exact ⟨hD₂_closed, hD₂_smooth, h2d, isSmoothPlaneConvex_of_isSmoothConvex2D h2d⟩

end PlaneEmbeddings

end Papers.arxiv_2506_07252
