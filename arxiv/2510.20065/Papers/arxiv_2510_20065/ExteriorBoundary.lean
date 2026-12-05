module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2510_20065.Basic
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.LocalFrontier
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Exterior Conformal Regularization, Boundary Extension, and `bmaPoleExt`

This module provides the foundational definitions and boundary/chart geometry for exterior
polygonal conformal maps (`arXiv:2510.20065v1`, Section 4):

* `Papers.«arxiv-2510.20065».bmaPoleExt`, `Papers.«arxiv-2510.20065».bmaPoleSphereExt`:
  canonical meromorphic extension of `bmaPole f` and `bmaPoleSphere f` across a simple pole at `0`
  by setting the value at `0` to `0`.
* `Papers.«arxiv-2510.20065».bmaPoleExt_of_exterior_blaschke`: proves `bmaPoleExt f` agrees with
  `z ^ 3 * B_k / B_m` across `Metric.ball 0 1` and `Tendsto (bmaPole f) (𝓝[≠] 0) (𝓝 0)`.
* `Papers.«arxiv-2510.20065».analyticOrderNatAt_quotient_sub`: identifies the analytic order of
  `(F / G) - w` with that of `F - w * G` at any point where `G ≠ 0`.
* `Papers.«arxiv-2510.20065».exists_regularized_and_boundary_exterior`: constructs the regularized
  zero-free holomorphic function `H(ζ) = ζ ^ 2 * f'(ζ)` on `Metric.ball 0 1` with `H'(0) = 0` and
  the Carathéodory homeomorphic boundary extension `f_cl` of an exterior Jordan map.
* `Papers.«arxiv-2510.20065».localCayley`, `Papers.«arxiv-2510.20065».localCayley_props`,
  `Papers.«arxiv-2510.20065».exterior_sector_of_interior_sector`,
  `Papers.«arxiv-2510.20065».exterior_side_of_interior_side`: local Cayley chart and exterior
  side/sector translations used to derive the exterior polygonal Schwarz–Christoffel formula.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Bornology Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Real

section BmaPoleExtension

/-- The canonical complex extension of the BMA pole `P_f` across a simple pole of `f` at `0`,
assigning `P_f(0) = 0` (matching the analytic continuation `z ↦ z ^ 3 * B_k(z) / B_m(z)`). -/
noncomputable def bmaPoleExt (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else bmaPole f z

/-- Definitional formula for `bmaPoleExt`. -/
theorem bmaPoleExt_def (f : ℂ → ℂ) (z : ℂ) :
    bmaPoleExt f z = if z = 0 then 0 else bmaPole f z :=
  rfl

/-- Evaluation of `bmaPoleExt` at `0`. -/
@[simp, grind =]
theorem bmaPoleExt_zero (f : ℂ → ℂ) : bmaPoleExt f 0 = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `bmaPoleExt` away from `0`. -/
@[simp]
theorem bmaPoleExt_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    bmaPoleExt f z = bmaPole f z :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hz

/-- The canonical Riemann-sphere extension of `bmaPoleSphere f` across a simple pole of `f` at `0`,
assigning `(0 : OnePoint ℂ)` at `0`. -/
noncomputable def bmaPoleSphereExt (f : ℂ → ℂ) (z : ℂ) : OnePoint ℂ :=
  if z = 0 then ((0 : ℂ) : OnePoint ℂ) else bmaPoleSphere f z

/-- Definitional formula for `bmaPoleSphereExt`. -/
theorem bmaPoleSphereExt_def (f : ℂ → ℂ) (z : ℂ) :
    bmaPoleSphereExt f z = if z = 0 then ((0 : ℂ) : OnePoint ℂ) else bmaPoleSphere f z :=
  rfl

/-- Evaluation of `bmaPoleSphereExt` at `0`. -/
@[simp, grind =]
theorem bmaPoleSphereExt_zero (f : ℂ → ℂ) :
    bmaPoleSphereExt f 0 = ((0 : ℂ) : OnePoint ℂ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `bmaPoleSphereExt` away from `0`. -/
@[simp]
theorem bmaPoleSphereExt_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    bmaPoleSphereExt f z = bmaPoleSphere f z :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hz

/-- Under the exterior Blaschke factorization
`z * preSchwarzian f z = 2 * B_m z / (z ^ 2 * B_k z - B_m z)` on `Metric.ball 0 1 \ {0}`,
`bmaPoleExt f z` and `bmaPoleSphereExt f z` agree everywhere on `Metric.ball 0 1` with the
meromorphic quotient `z ^ 3 * B_k z / B_m z`, so `bmaPole f z → 0` as `z → 0` (`z ≠ 0`). -/
theorem bmaPoleExt_of_exterior_blaschke {f : ℂ → ℂ}
    (hfu : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, deriv f z ≠ 0)
    {u_k u_m : Circle} {A_k A_m : Multiset ℂ}
    (hAk : Complex.IsUnitDiscBlaschkeZeros A_k) (hAm : Complex.IsUnitDiscBlaschkeZeros A_m)
    (hBm0 : Complex.blaschkeProduct u_m A_m 0 ≠ 0)
    (hden : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z ≠ 0)
    (hfac : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      z * preSchwarzian f z =
        2 * Complex.blaschkeProduct u_m A_m z /
          (z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z)) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      (Complex.blaschkeProduct u_m A_m z = 0 →
        z ≠ 0 ∧ iteratedDeriv 2 f z = 0 ∧ bmaPoleSphereExt f z = OnePoint.infty) ∧
      (Complex.blaschkeProduct u_m A_m z ≠ 0 →
        bmaPoleExt f z =
          z ^ 3 * Complex.blaschkeProduct u_k A_k z / Complex.blaschkeProduct u_m A_m z ∧
        bmaPoleSphereExt f z = ((bmaPoleExt f z : ℂ) : OnePoint ℂ))) ∧
    Tendsto (bmaPole f) (𝓝[≠] 0) (𝓝 0) := by
  let B_k := Complex.blaschkeProduct u_k A_k
  let B_m := Complex.blaschkeProduct u_m A_m
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (B_m z = 0 → z ≠ 0 ∧ iteratedDeriv 2 f z = 0 ∧ bmaPoleSphereExt f z = OnePoint.infty) ∧
      (B_m z ≠ 0 → bmaPoleExt f z = z ^ 3 * B_k z / B_m z ∧
        bmaPoleSphereExt f z = ((bmaPoleExt f z : ℂ) : OnePoint ℂ)) := fun z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨fun h0 ↦ absurd h0 hBm0, fun _ ↦ by simp⟩
    · have hpz := hfac z ⟨hz, hz0⟩
      have hdf : deriv f z ≠ 0 := hfu z ⟨hz, hz0⟩
      have hd_ne : z ^ 2 * B_k z - B_m z ≠ 0 := hden z hz
      constructor
      · intro hBmz
        dsimp [B_m] at hBmz
        have hpre0 : preSchwarzian f z = 0 :=
          (mul_eq_zero.mp (by rw [hpz, hBmz]; simp)).resolve_left hz0
        have hf2 : iteratedDeriv 2 f z = 0 := by
          rw [preSchwarzian_apply, div_eq_zero_iff] at hpre0
          exact hpre0.resolve_right hdf
        exact ⟨hz0, hf2, by rw [bmaPoleSphereExt_of_ne_zero hz0,
          bmaPoleSphere_of_iteratedDeriv_two_eq_zero hf2]⟩
      · intro hBmz
        dsimp [B_k, B_m] at hd_ne hBmz ⊢
        have hzp_ne : z * preSchwarzian f z ≠ 0 := by
          rw [hpz]; exact div_ne_zero (mul_ne_zero two_ne_zero hBmz) hd_ne
        have hp_ne : preSchwarzian f z ≠ 0 := right_ne_zero_of_mul hzp_ne
        have hf2_ne : iteratedDeriv 2 f z ≠ 0 := fun h0 ↦ hp_ne (by simp [preSchwarzian_apply, h0])
        have hpole : bmaPole f z =
            z ^ 3 * Complex.blaschkeProduct u_k A_k z / Complex.blaschkeProduct u_m A_m z := by
          rw [bmaPole_apply,
            show 2 * deriv f z / iteratedDeriv 2 f z = 2 / preSchwarzian f z by
              rw [preSchwarzian_apply]; field_simp [hdf, hf2_ne],
            show z + 2 / preSchwarzian f z = z * (1 + 2 / (z * preSchwarzian f z)) by
              field_simp [hz0, hp_ne], hpz]
          field_simp [hBmz, hd_ne]; ring
        rw [bmaPoleExt_of_ne_zero hz0, bmaPoleSphereExt_of_ne_zero hz0,
          bmaPoleSphere_of_iteratedDeriv_two_ne_zero hf2_ne, hpole]
        exact ⟨rfl, rfl⟩
  refine ⟨hpt, ?_⟩
  have hQ_cont : ContinuousAt (fun z : ℂ ↦ z ^ 3 * B_k z / B_m z) 0 :=
    ((by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 3) 0).mul
      (Complex.analyticOnNhd_blaschkeProduct_closedBall u_k hAk 0
        (mem_closedBall_self zero_le_one))).continuousAt.div
      (Complex.analyticOnNhd_blaschkeProduct_closedBall u_m hAm 0
        (mem_closedBall_self zero_le_one)).continuousAt hBm0
  have hBm_ev : ∀ᶠ z in 𝓝 (0 : ℂ), B_m z ≠ 0 :=
    (Complex.analyticOnNhd_blaschkeProduct_closedBall u_m hAm 0
      (mem_closedBall_self zero_le_one)).continuousAt.eventually_ne hBm0
  have hlim0 : Tendsto (fun z : ℂ ↦ z ^ 3 * B_k z / B_m z) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hQ_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim0.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one),
    nhdsWithin_le_nhds hBm_ev, self_mem_nhdsWithin] with z hzb hBmz hz0
  have h1 := ((hpt z hzb).2 hBmz).1
  rw [bmaPoleExt_of_ne_zero hz0] at h1
  exact h1.symm

/-- Analytic-order identity for a quotient `P = F / G` of analytic functions with `G(z₀) ≠ 0`:
`analyticOrderNatAt (P - w) z₀ = analyticOrderNatAt (F - w * G) z₀`. -/
theorem analyticOrderNatAt_quotient_sub {P F G : ℂ → ℂ} {z₀ w : ℂ}
    (hF : AnalyticAt ℂ F z₀) (hG : AnalyticAt ℂ G z₀) (hGz : G z₀ ≠ 0)
    (hP : P =ᶠ[𝓝 z₀] fun ζ ↦ F ζ / G ζ) :
    analyticOrderNatAt (fun ζ ↦ P ζ - w) z₀ =
      analyticOrderNatAt (fun ζ ↦ F ζ - w * G ζ) z₀ := by
  have hG_ev : ∀ᶠ ζ in 𝓝 z₀, G ζ ≠ 0 := hG.continuousAt.eventually_ne hGz
  have hsub_an : AnalyticAt ℂ (fun ζ ↦ F ζ - w * G ζ) z₀ :=
    hF.sub (analyticAt_const.mul hG)
  have hcongr : (fun ζ ↦ P ζ - w) =ᶠ[𝓝 z₀]
      ((fun ζ ↦ F ζ - w * G ζ) * fun ζ ↦ (G ζ)⁻¹) := by
    filter_upwards [hP, hG_ev] with ζ hPζ hGζ
    dsimp; rw [hPζ]; field_simp [hGζ]
  have hinv : AnalyticAt ℂ (fun ζ ↦ (G ζ)⁻¹) z₀ := hG.inv hGz
  rw [analyticOrderNatAt, analyticOrderAt_congr hcongr, analyticOrderAt_mul hsub_an hinv,
    hinv.analyticOrderAt_eq_zero.mpr (inv_ne_zero hGz), add_zero, ← analyticOrderNatAt]

end BmaPoleExtension

/-! ### Exterior Jordan regularization, Carathéodory extension, and local chart geometry -/

section ExteriorGeometry

/-- Regularization `H(ζ) = ζ ^ 2 * f'(ζ)` (analytic and zero-free on `ball 0 1` with `H'(0) = 0`)
and Carathéodory homeomorphic boundary extension `f_cl` for an exterior Jordan conformal map `f`
of `Metric.ball 0 1 \ {0}` onto `(closure U)ᶜ` with `Tendsto f (𝓝[≠] 0) (cobounded ℂ)`. -/
theorem exists_regularized_and_boundary_exterior {U : Set ℂ} (hUJ : TauCeti.IsJordanDomain U)
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (Metric.ball 0 1 \ {0}))
    (hfbij : BijOn f (Metric.ball 0 1 \ {0}) (closure U)ᶜ)
    (hfpole : Tendsto f (𝓝[≠] 0) (cobounded ℂ)) :
    ∃ (H f_cl : ℂ → ℂ),
      AnalyticOnNhd ℂ H (Metric.ball 0 1) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1, H ζ ≠ 0) ∧
      deriv H 0 = 0 ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0},
        H ζ = ζ ^ 2 * deriv f ζ ∧ preSchwarzian f ζ = -2 / ζ + logDeriv H ζ) ∧
      ContinuousOn f_cl (Metric.closedBall 0 1 \ {0}) ∧
      InjOn f_cl (Metric.closedBall 0 1 \ {0}) ∧
      EqOn f_cl f (Metric.ball 0 1 \ {0}) ∧
      BijOn f_cl (Metric.sphere 0 1) (frontier U) := by
  let C := frontier U
  have hC : TauCeti.IsJordanCurve C := hUJ.isJordanCurve_frontier
  have hU_eq : U = TauCeti.filledHull C \ C :=
    hC.eq_filledHull_sdiff_of_isOpen_of_isBounded hUJ.isOpen hUJ.isBounded
  have hclU : closure U = TauCeti.filledHull C := by rw [hU_eq, hC.closure_filledHull_sdiff]
  obtain ⟨p, hp⟩ := hUJ.isConnected.nonempty
  have hp_in : p ∈ TauCeti.filledHull C \ C := hU_eq ▸ hp
  obtain ⟨r_p, hr_p, hball_p⟩ := Metric.isOpen_iff.mp hUJ.isOpen p hp
  have hp_dist : ∀ w ∈ (closure U)ᶜ, r_p ≤ ‖w - p‖ := fun w hw ↦ by
    by_contra hlt
    exact hw (subset_closure (hball_p (by simpa [mem_ball, dist_eq_norm] using not_le.mp hlt)))
  let g₀ : ℂ → ℂ := fun ζ ↦ (f ζ - p)⁻¹
  have hg₀_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, f ζ - p ≠ 0 := fun ζ hζ h0 ↦ by
    have := hp_dist (f ζ) (hfbij.mapsTo hζ); rw [h0, norm_zero] at this; linarith
  have hg₀_lim : Tendsto g₀ (𝓝[≠] 0) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded p).comp hfpole)
  have hball0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 zero_lt_one
  let G : ℂ → ℂ := Function.update g₀ 0 0
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    have hg₀_d : DifferentiableOn ℂ g₀ (Metric.ball 0 1 \ {0}) := (hfd.sub_const p).inv hg₀_ne
    have hrem := Complex.differentiableOn_update_limUnder_of_bddAbove hball0 hg₀_d
      ⟨r_p⁻¹, by
        rintro _ ⟨ζ, hζ, rfl⟩
        dsimp [g₀]
        rw [norm_inv]
        exact inv_anti₀ hr_p (hp_dist (f ζ) (hfbij.mapsTo hζ))⟩
    rwa [hg₀_lim.limUnder_eq] at hrem
  have hG0 : G 0 = 0 := Function.update_self 0 0 g₀
  have hG_ne0 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, G ζ ≠ 0 := fun ζ hζ ↦ by
    rw [show G ζ = g₀ ζ from Function.update_of_ne hζ.2 _ _]; exact inv_ne_zero (hg₀_ne ζ hζ)
  set W := insert (0 : ℂ) ((fun z : ℂ ↦ (z - p)⁻¹) '' (TauCeti.filledHull C)ᶜ)
  have hW_eq : W = insert 0 ((fun z : ℂ ↦ (z - p)⁻¹) '' (closure U)ᶜ) := by rw [hclU]
  have hG_bij : BijOn G (Metric.ball 0 1) W := by
    rw [hW_eq]
    refine ⟨fun ζ hζ ↦ ?_, fun x hx y hy hxy ↦ ?_, fun w hw ↦ ?_⟩
    · rcases eq_or_ne ζ 0 with rfl | hζ0
      · rw [hG0]; exact mem_insert (0 : ℂ) _
      · rw [show G ζ = g₀ ζ from Function.update_of_ne hζ0 _ _]
        exact mem_insert_of_mem _ ⟨f ζ, hfbij.mapsTo ⟨hζ, hζ0⟩, rfl⟩
    · rcases eq_or_ne x 0 with rfl | hx0 <;> rcases eq_or_ne y 0 with rfl | hy0
      · rfl
      · exact absurd (hxy.symm.trans hG0) (hG_ne0 y ⟨hy, hy0⟩)
      · exact absurd (hxy.trans hG0) (hG_ne0 x ⟨hx, hx0⟩)
      · simp only [G, Function.update_of_ne hx0, Function.update_of_ne hy0, g₀, inv_inj,
          sub_left_inj] at hxy
        exact hfbij.injOn ⟨hx, hx0⟩ ⟨hy, hy0⟩ hxy
    · rcases mem_insert_iff.mp hw with rfl | ⟨y, hy, rfl⟩
      · exact ⟨0, mem_ball_self zero_lt_one, hG0⟩
      · obtain ⟨ζ, hζ, hfζ⟩ := hfbij.surjOn hy
        exact ⟨ζ, hζ.1, by simp [G, Function.update_of_ne hζ.2, g₀, hfζ]⟩
  let K : ℂ → ℂ := dslope G 0
  have hK_an : AnalyticOnNhd ℂ K (Metric.ball 0 1) :=
    ((differentiableOn_dslope hball0).mpr hG_diff).analyticOnNhd isOpen_ball
  have hK0 : K 0 = deriv G 0 := dslope_same G 0
  have hG_eq_mul : ∀ ζ, G ζ = ζ * K ζ := fun ζ ↦ by
    simpa [K, hG0] using (sub_smul_dslope G 0 ζ).symm
  have hK_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, K ζ ≠ 0 := fun ζ hζ ↦ by
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · rw [hK0]
      exact TauCeti.deriv_ne_zero_of_injOn hG_diff isOpen_ball hG_bij.injOn
        (mem_ball_self zero_lt_one)
    · intro hKz; have := hG_eq_mul ζ; rw [hKz, mul_zero] at this; exact hG_ne0 ζ ⟨hζ, hζ0⟩ this
  let H : ℂ → ℂ := fun ζ ↦ -deriv G ζ / K ζ ^ 2
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 1) := hG_diff.analyticOnNhd isOpen_ball
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball 0 1) := fun ζ hζ ↦
    (hG_an.deriv ζ hζ).neg.div ((hK_an ζ hζ).pow 2) (pow_ne_zero 2 (hK_ne ζ hζ))
  have hH_eq_f' : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, H ζ = ζ ^ 2 * deriv f ζ := fun ζ hζ ↦ by
    have hf_ev : f =ᶠ[𝓝 ζ] fun w ↦ p + (G w)⁻¹ := by
      filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hζ] with w hw
      rw [show G w = (f w - p)⁻¹ from Function.update_of_ne hw.2 _ _, inv_inv, add_sub_cancel]
    have hd_f : HasDerivAt f (-deriv G ζ / G ζ ^ 2) ζ :=
      ((((hG_an ζ hζ.1).differentiableAt.hasDerivAt.inv (hG_ne0 ζ hζ)).const_add p).congr_deriv
        (by ring)).congr_of_eventuallyEq hf_ev
    rw [hd_f.deriv]; dsimp [H]; rw [hG_eq_mul ζ]
    have hKζ := hK_ne ζ hζ.1; have hζ0 : ζ ≠ 0 := hζ.2
    field_simp [hζ0, hKζ]
  have hH_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, H ζ ≠ 0 := fun ζ hζ ↦ by
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · dsimp [H]; rw [← hK0]
      exact div_ne_zero (neg_ne_zero.mpr (hK_ne 0 hζ)) (pow_ne_zero 2 (hK_ne 0 hζ))
    · rw [hH_eq_f' ζ ⟨hζ, hζ0⟩]
      exact mul_ne_zero (pow_ne_zero 2 hζ0)
        (TauCeti.deriv_ne_zero_of_injOn hfd (isOpen_ball.sdiff isClosed_singleton)
          hfbij.injOn ⟨hζ, hζ0⟩)
  have hdH0 : deriv H 0 = 0 := by
    have hH_ev : H =ᶠ[𝓝 (0 : ℂ)] fun ζ ↦ -(K ζ + ζ * deriv K ζ) / K ζ ^ 2 := by
      filter_upwards [hball0] with ζ hζ
      have hd1 : HasDerivAt (fun w ↦ w * K w) (1 * K ζ + ζ * deriv K ζ) ζ :=
        (hasDerivAt_id ζ).mul (hK_an ζ hζ).differentiableAt.hasDerivAt
      rw [← funext hG_eq_mul] at hd1; dsimp [H]; rw [hd1.deriv, one_mul]
    have hK0_an : AnalyticAt ℂ K 0 := hK_an 0 (mem_ball_self zero_lt_one)
    have hK0_ne : K 0 ≠ 0 := hK_ne 0 (mem_ball_self zero_lt_one)
    have hd_num : HasDerivAt (fun ζ ↦ -(K ζ + ζ * deriv K ζ))
        (-(deriv K 0 + (1 * deriv K 0 + 0 * deriv (deriv K) 0))) 0 :=
      (hK0_an.differentiableAt.hasDerivAt.add
        ((hasDerivAt_id 0).mul hK0_an.deriv.differentiableAt.hasDerivAt)).neg
    have hd_den : HasDerivAt (fun ζ ↦ K ζ ^ 2) (2 * K 0 ^ 1 * deriv K 0) 0 :=
      hK0_an.differentiableAt.hasDerivAt.pow 2
    have hdH := (hd_num.div hd_den (pow_ne_zero 2 hK0_ne)).congr_of_eventuallyEq hH_ev
    rw [hdH.deriv]; field_simp [hK0_ne]; ring
  have hH_pre : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0},
      H ζ = ζ ^ 2 * deriv f ζ ∧ preSchwarzian f ζ = -2 / ζ + logDeriv H ζ := fun ζ hζ ↦ by
    refine ⟨hH_eq_f' ζ hζ, ?_⟩
    have hlog : logDeriv H ζ = logDeriv (fun w : ℂ ↦ w ^ 2 * deriv f w) ζ :=
      (logDeriv_congr_nhds (eventuallyEq_of_mem
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hζ) fun w hw ↦ hH_eq_f' w hw)).eq_of_nhds
    have hdf_an : AnalyticAt ℂ (deriv f) ζ :=
      (hfd.analyticOnNhd (isOpen_ball.sdiff isClosed_singleton) ζ hζ).deriv
    have hdf_ne : deriv f ζ ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hfd (isOpen_ball.sdiff isClosed_singleton) hfbij.injOn hζ
    have hd2 : deriv (deriv f) ζ = iteratedDeriv 2 f ζ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hmul_log : logDeriv (fun w : ℂ ↦ w ^ 2 * deriv f w) ζ =
        2 / ζ + preSchwarzian f ζ := by
      have hd_prod : HasDerivAt (fun w : ℂ ↦ w ^ 2 * deriv f w)
          (2 * ζ * deriv f ζ + ζ ^ 2 * deriv (deriv f) ζ) ζ := by
        have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * ζ) ζ := by
          simpa [pow_one] using hasDerivAt_pow 2 ζ
        exact h1.fun_mul hdf_an.differentiableAt.hasDerivAt
      rw [logDeriv_apply, hd_prod.deriv, hd2, preSchwarzian_apply]
      have hζ0 : ζ ≠ 0 := hζ.2
      field_simp [hζ0, hdf_ne]
    rw [hlog, hmul_log]; ring
  have hJW := hC.isJordanDomain_insert_zero_image_inv_sub_compl_filledHull hp_in
  obtain ⟨G₁, hG₁c, hG₁d, hG₁bij, hG₁0, E₁, hE₁⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem
      hJW.isOpen hJW.isConnected hJW.isBounded hJW.isJordanCurve_frontier (mem_insert 0 _)
  have hG₁i : InjOn G₁ (Metric.closedBall 0 1) := fun x hx y hy hxy ↦
    congrArg Subtype.val (E₁.injective (Subtype.ext
      ((hE₁ ⟨x, hx⟩).trans (hxy.trans (hE₁ ⟨y, hy⟩).symm))))
  have hcl_ball : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have hG₁S : BijOn G₁ (Metric.sphere 0 1) ((fun z : ℂ ↦ (z - p)⁻¹) '' C) := by
    have himg : G₁ '' Metric.sphere 0 1 = (fun z : ℂ ↦ (z - p)⁻¹) '' C := by
      rw [← frontier_ball (0 : ℂ) one_ne_zero,
        TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball hG₁d hG₁bij.injOn
          (by rwa [hcl_ball]) fun _ _ ↦ rfl,
        hG₁bij.image_eq, hC.frontier_insert_zero_image_inv_sub_compl_filledHull hp_in]
    exact himg ▸ (hG₁i.mono sphere_subset_closedBall).bijOn_image
  have hGinv_d : DifferentiableOn ℂ (Function.invFunOn G (Metric.ball 0 1)) W :=
    (DifferentiableOn.invFunOn hG_diff isOpen_ball hG_bij.injOn).mono hG_bij.surjOn
  have hG₁inv_d : DifferentiableOn ℂ (Function.invFunOn G₁ (Metric.ball 0 1)) W :=
    (DifferentiableOn.invFunOn hG₁d isOpen_ball hG₁bij.injOn).mono hG₁bij.surjOn
  have hGinv_bij : BijOn (Function.invFunOn G (Metric.ball 0 1)) W (Metric.ball 0 1) :=
    hG_bij.symm ⟨hG_bij.surjOn.rightInvOn_invFunOn, hG_bij.injOn.leftInvOn_invFunOn⟩
  have hG₁inv_bij : BijOn (Function.invFunOn G₁ (Metric.ball 0 1)) W (Metric.ball 0 1) :=
    hG₁bij.symm ⟨hG₁bij.surjOn.rightInvOn_invFunOn, hG₁bij.injOn.leftInvOn_invFunOn⟩
  obtain ⟨u, hu_eq⟩ := TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero hJW.isOpen
    hGinv_d hG₁inv_d hGinv_bij.injOn hG₁inv_bij.injOn hGinv_bij.image_eq hG₁inv_bij.image_eq
    (mem_insert 0 _)
    (by have := hG_bij.injOn.leftInvOn_invFunOn (mem_ball_self zero_lt_one); rwa [hG0] at this)
    (by have := hG₁bij.injOn.leftInvOn_invFunOn (mem_ball_self zero_lt_one); rwa [hG₁0] at this)
  have hG_rot : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G ζ = G₁ ((u : ℂ) * ζ) := fun ζ hζ ↦ by
    have h1 := hu_eq (hG_bij.mapsTo hζ)
    dsimp only at h1
    rw [hG_bij.injOn.leftInvOn_invFunOn hζ] at h1
    have h2 := congrArg G₁ h1
    rwa [hG₁bij.surjOn.rightInvOn_invFunOn (hG_bij.mapsTo hζ)] at h2
  let G_cl : ℂ → ℂ := fun ζ ↦ G₁ ((u : ℂ) * ζ)
  have hrot_cl : MapsTo (fun ζ : ℂ ↦ (u : ℂ) * ζ) (Metric.closedBall 0 1)
      (Metric.closedBall 0 1) := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.mp hζ
  have hrot_sph : BijOn (fun ζ : ℂ ↦ (u : ℂ) * ζ) (Metric.sphere 0 1) (Metric.sphere 0 1) :=
    ⟨fun ζ hζ ↦ by
      rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, one_mul]
      exact mem_sphere_zero_iff_norm.mp hζ,
     (mul_right_injective₀ (Circle.coe_ne_zero u)).injOn,
     fun w hw ↦ ⟨((u⁻¹ : Circle) : ℂ) * w, by
       rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, one_mul]
       exact mem_sphere_zero_iff_norm.mp hw, by simp⟩⟩
  have hGcl_ne0 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1 \ {0}, G_cl ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have hinj_eq : (u : ℂ) * ζ = 0 :=
      hG₁i (hrot_cl hζ.1) (mem_closedBall_self zero_le_one) (h0.trans hG₁0.symm)
    exact hζ.2 ((mul_eq_zero.mp hinj_eq).resolve_left (Circle.coe_ne_zero u))
  let f_cl : ℂ → ℂ := fun ζ ↦ p + (G_cl ζ)⁻¹
  refine ⟨H, f_cl, hH_an, hH_ne, hdH0, hH_pre, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.add (((hG₁c.comp (by fun_prop) (hrot_cl.mono_left sdiff_subset)).inv₀
      hGcl_ne0))
  · intro x hx y hy hxy
    have hGe : G_cl x = G_cl y := inv_injective (add_left_cancel hxy)
    exact mul_left_cancel₀ (Circle.coe_ne_zero u) (hG₁i (hrot_cl hx.1) (hrot_cl hy.1) hGe)
  · intro ζ hζ
    dsimp only [f_cl, G_cl]
    rw [← hG_rot ζ hζ.1, show G ζ = g₀ ζ from Function.update_of_ne hζ.2 _ _]
    dsimp [g₀]; rw [inv_inv, add_sub_cancel]
  · exact (TauCeti.bijOn_add_inv_image_inv_sub _).comp (hG₁S.comp hrot_sph)

/-- Local Cayley chart `z ↦ ζ₀ * (I - z) / (I + z)` around `0 ∈ ℝ` mapping `ball 0 1 ∩ ℍ` into
`ball 0 1 \ {0}` and `0 ↦ ζ₀`. -/
noncomputable def localCayley (ζ₀ z : ℂ) : ℂ :=
  ζ₀ * (I - z) / (I + z)

/-- Definitional formula for `localCayley`. -/
theorem localCayley_def (ζ₀ : ℂ) :
    localCayley ζ₀ = fun z ↦ ζ₀ * (I - z) / (I + z) :=
  rfl

/-- Pointwise evaluation formula for `localCayley`. -/
theorem localCayley_apply (ζ₀ z : ℂ) :
    localCayley ζ₀ z = ζ₀ * (I - z) / (I + z) :=
  rfl

/-- Basic mapping, injectivity, derivative, pre-Schwarzian, and norm properties of `localCayley`
on `Metric.ball 0 1` for a boundary point `‖ζ₀‖ = 1`. -/
theorem localCayley_props {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) :
    localCayley ζ₀ 0 = ζ₀ ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, I + z ≠ 0 ∧ I - z ≠ 0 ∧ localCayley ζ₀ z ≠ 0) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < z.im → localCayley ζ₀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ z.im →
      localCayley ζ₀ z ∈ Metric.closedBall (0 : ℂ) 1 \ {0}) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z.im = 0 → localCayley ζ₀ z ∈ Metric.sphere (0 : ℂ) 1) ∧
    InjOn (localCayley ζ₀) (Metric.ball 0 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (localCayley ζ₀) (-2 * I * ζ₀ / (I + z) ^ 2) z) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDeriv (deriv (localCayley ζ₀)) z = -2 / (I + z)) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      (‖localCayley ζ₀ z‖ < 1 ↔ 0 < z.im) ∧
      (1 < ‖localCayley ζ₀ z‖ ↔ z.im < 0) ∧
      (‖localCayley ζ₀ z‖ = 1 ↔ z.im = 0)) := by
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀]; exact one_ne_zero)
  have h0 : localCayley ζ₀ 0 = ζ₀ := by simp [localCayley]
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, I + z ≠ 0 ∧ I - z ≠ 0 ∧ localCayley ζ₀ z ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1 : I + z ≠ 0 := fun h ↦ by
      have : z = -I := eq_neg_of_add_eq_zero_right h
      rw [this, norm_neg, norm_I] at hzn; linarith
    have h2 : I - z ≠ 0 := fun h ↦ by
      have : z = I := (sub_eq_zero.mp h).symm
      rw [this, norm_I] at hzn; linarith
    exact ⟨h1, h2, div_ne_zero (mul_ne_zero hζ₀_ne h2) h1⟩
  have hnorm_sq : ∀ z : ℂ, ‖I + z‖ ^ 2 - ‖I - z‖ ^ 2 = 4 * z.im := fun z ↦ by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]; ring
  have hnorm_iff : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (‖localCayley ζ₀ z‖ < 1 ↔ 0 < z.im) ∧
      (1 < ‖localCayley ζ₀ z‖ ↔ z.im < 0) ∧
      (‖localCayley ζ₀ z‖ = 1 ↔ z.im = 0) := fun z hz ↦ by
    have h1 := (hne z hz).1
    have hnorm : ‖localCayley ζ₀ z‖ = ‖I - z‖ / ‖I + z‖ := by
      dsimp [localCayley]; rw [norm_div, norm_mul, hζ₀, one_mul]
    rw [hnorm, div_lt_one (norm_pos_iff.mpr h1), one_lt_div (norm_pos_iff.mpr h1),
      div_eq_one_iff_eq (norm_ne_zero_iff.mpr h1), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hsq := hnorm_sq z
    exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  have hupper : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < z.im →
      localCayley ζ₀ z ∈ Metric.ball (0 : ℂ) 1 \ {0} := fun z hz hzim ↦
    ⟨mem_ball_zero_iff.mpr ((hnorm_iff z hz).1.mpr hzim), (hne z hz).2.2⟩
  have hreal : ∀ z ∈ Metric.ball (0 : ℂ) 1, z.im = 0 →
      localCayley ζ₀ z ∈ Metric.sphere (0 : ℂ) 1 := fun z hz hzim ↦
    mem_sphere_zero_iff_norm.mpr ((hnorm_iff z hz).2.2.mpr hzim)
  have hclosed : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ z.im →
      localCayley ζ₀ z ∈ Metric.closedBall (0 : ℂ) 1 \ {0} := fun z hz hzim ↦
    (lt_or_eq_of_le hzim).elim
      (fun h ↦ ⟨ball_subset_closedBall (hupper z hz h).1, (hupper z hz h).2⟩)
      (fun h ↦ ⟨sphere_subset_closedBall (hreal z hz h.symm), (hne z hz).2.2⟩)
  have hinj : InjOn (localCayley ζ₀) (Metric.ball 0 1) := fun x hx y hy hxy ↦ by
    dsimp [localCayley] at hxy
    rw [div_eq_div_iff (hne x hx).1 (hne y hy).1] at hxy
    have hlin : (2 * I * ζ₀) * (y - x) = 0 := by linear_combination hxy
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hζ₀_ne))).symm
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (localCayley ζ₀) (-2 * I * ζ₀ / (I + z) ^ 2) z := fun z hz ↦ by
    refine ((((hasDerivAt_id z).const_sub I).const_mul ζ₀).div
      ((hasDerivAt_id z).const_add I) (hne z hz).1).congr_deriv ?_
    simp only [id]; ring
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDeriv (deriv (localCayley ζ₀)) z = -2 / (I + z) := fun z hz ↦ by
    have hev : deriv (localCayley ζ₀) =ᶠ[𝓝 z] fun w ↦ (-2 * I * ζ₀) * ((I + w) ^ 2)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [(hderiv w hw).deriv, div_eq_mul_inv]
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_const_mul z _ (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hζ₀_ne)]
    have hd_inv : HasDerivAt (fun w : ℂ ↦ ((I + w) ^ 2)⁻¹)
        (-(2 * (I + z) ^ 1 * 1) / ((I + z) ^ 2) ^ 2) z :=
      (((hasDerivAt_id z).const_add I).pow 2).inv (pow_ne_zero 2 (hne z hz).1)
    rw [logDeriv_apply, hd_inv.deriv]
    have h1 := (hne z hz).1
    field_simp [h1]
  exact ⟨h0, hne, hupper, hclosed, hreal, hinj, hderiv, hlog, hnorm_iff⟩

/-- Sum of `|(-u).arg|` and `|u.arg|` equals `π` for any nonzero `u : ℂ`. -/
theorem abs_arg_neg_add_abs_arg {u : ℂ} (hu : u ≠ 0) :
    |(-u).arg| + |u.arg| = π := by
  rcases lt_trichotomy u.im 0 with him | him | him
  · have h1 := Complex.arg_neg_iff.mpr him
    have h2 : 0 ≤ (-u).arg := Complex.arg_nonneg_iff.mpr (by simp [him.le])
    rw [abs_of_nonneg h2, abs_of_neg h1, Complex.arg_neg_eq_arg_add_pi_of_im_neg him]; ring
  · rcases lt_trichotomy u.re 0 with hre | hre | hre
    · rw [Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩, show (-u).arg = 0 from
        Complex.arg_eq_zero_iff.mpr ⟨by simp [hre.le], by simp [him]⟩]
      simp [abs_of_pos Real.pi_pos]
    · exact absurd (Complex.ext hre him) hu
    · rw [Complex.arg_eq_zero_iff.mpr ⟨hre.le, him⟩, show (-u).arg = π from
        Complex.arg_eq_pi_iff.mpr ⟨by simp [hre], by simp [him]⟩]
      simp [abs_of_pos Real.pi_pos]
  · have h1 : 0 < u.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
      (fun h ↦ him.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
    have h2 : (-u).arg < 0 := Complex.arg_neg_iff.mpr (by simp [him])
    rw [abs_of_neg h2, abs_of_pos h1, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]; ring

/-- Complementing an open interior sector `|arg ((z - v) / b)| < α` in `Metric.ball v ρ` yields the
open exterior sector `|arg ((z - v) / (-b))| < π - α` for `(closure U)ᶜ`. -/
theorem exterior_sector_of_interior_sector {U : Set ℂ} {v b : ℂ}
    {ρ α : ℝ} (hb : b ≠ 0) (hα0 : 0 < α) (hαpi : α < π)
    (hU : ∀ z ∈ Metric.ball v ρ, z ≠ v → (z ∈ U ↔ |((z - v) / b).arg| < α)) :
    ∀ z ∈ Metric.ball v ρ, z ≠ v →
      (z ∈ (closure U)ᶜ ↔ |((z - v) / (-b)).arg| < π - α) := by
  intro z hz hzv
  have hu_ne : (z - v) / b ≠ 0 := div_ne_zero (sub_ne_zero.mpr hzv) hb
  have hsum : |((z - v) / (-b)).arg| + |((z - v) / b).arg| = π := by
    simpa [div_neg] using abs_arg_neg_add_abs_arg hu_ne
  have hiff_arg : |((z - v) / (-b)).arg| < π - α ↔ α < |((z - v) / b).arg| :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff_arg]
  constructor
  · intro hnotcl
    have hnotU : z ∉ U := fun hzU ↦ hnotcl (subset_closure hzU)
    refine lt_of_le_of_ne (not_lt.mp (mt (hU z hz hzv).mpr hnotU)) fun heq ↦ hnotcl ?_
    let u := (z - v) / b
    have harg_le_pi : |u.arg| = α := heq.symm
    set s : ℝ := if 0 ≤ u.arg then -1 else 1
    have hlim : Tendsto (fun t : ℝ ↦ v + b * (u * Complex.exp ((s * t : ℝ) * I)))
        (𝓝[>] 0) (𝓝 z) := by
      have hc : Continuous fun t : ℝ ↦ v + b * (u * Complex.exp ((s * t : ℝ) * I)) := by fun_prop
      have h0 : v + b * (u * Complex.exp ((s * (0 : ℝ) : ℝ) * I)) = z := by
        simp [u, mul_div_cancel₀ _ hb]
      exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min α (π - α) :=
      (Filter.Eventually.mono (Ioo_mem_nhdsGT (lt_min hα0 (sub_pos.mpr hαpi))) fun _ ht ↦ ht.2)
    filter_upwards [hlim.eventually (ball_mem_nhds z (by
        have hdist : dist z v < ρ := mem_ball.mp hz
        exact sub_pos.mpr hdist)), self_mem_nhdsWithin, hsmall]
      with t htb (ht0 : 0 < t) htt
    have htb' : v + b * (u * Complex.exp ((s * t : ℝ) * I)) ∈ Metric.ball v ρ := by
      rw [mem_ball]
      have hdist : dist z v < ρ := mem_ball.mp hz
      have htb_d : dist (v + b * (u * Complex.exp ((s * t : ℝ) * I))) z < ρ - dist z v :=
        mem_ball.mp htb
      linarith [dist_triangle (v + b * (u * Complex.exp ((s * t : ℝ) * I))) z v]
    have hw_ne : v + b * (u * Complex.exp ((s * t : ℝ) * I)) ≠ v := by
      intro heqv
      have hmul0 : b * (u * Complex.exp ((s * t : ℝ) * I)) = 0 := by linear_combination heqv
      exact mul_ne_zero hb (mul_ne_zero hu_ne (Complex.exp_ne_zero _)) hmul0
    rw [hU _ htb' hw_ne, add_sub_cancel_left, mul_div_cancel_left₀ _ hb]
    have ht_lt_α : t < α := lt_of_lt_of_le htt (min_le_left _ _)
    have ht_lt_pi : t < π - α := lt_of_lt_of_le htt (min_le_right _ _)
    have harg_exp : (Complex.exp ((s * t : ℝ) * I)).arg = s * t := by
      refine (Complex.arg_exp_mul_I (s * t)).trans ((toIocMod_eq_self _).mpr ?_)
      by_cases hu0 : 0 ≤ u.arg <;> simp only [s, hu0, ↓reduceIte] <;> constructor <;>
        linarith [Real.pi_pos]
    by_cases hu0 : 0 ≤ u.arg
    · have hu_eq : u.arg = α := by rwa [abs_of_nonneg hu0] at harg_le_pi
      have hst : s * t = -t := by simp [s, hu0]
      rw [(Complex.arg_mul_eq_add_arg_iff hu_ne (Complex.exp_ne_zero _)).mpr
        (by rw [hu_eq, harg_exp, hst]; constructor <;> linarith),
        hu_eq, harg_exp, hst, abs_of_pos (by linarith)]
      linarith
    · have hu_eq : u.arg = -α := by
        rw [abs_of_neg (not_le.mp hu0)] at harg_le_pi; linarith
      have hst : s * t = t := by simp [s, hu0]
      rw [(Complex.arg_mul_eq_add_arg_iff hu_ne (Complex.exp_ne_zero _)).mpr
        (by rw [hu_eq, harg_exp, hst]; constructor <;> linarith),
        hu_eq, harg_exp, hst, abs_of_neg (by linarith)]
      linarith
  · intro hgt hcl
    have hcont : ContinuousAt (fun w : ℂ ↦ |((w - v) / b).arg|) z :=
      (TauCeti.continuousAt_abs_arg hu_ne).comp (f := fun w : ℂ ↦ (w - v) / b) (by fun_prop)
    have hev : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball v ρ ∧ w ≠ v ∧ α < |((w - v) / b).arg| :=
      Filter.Eventually.and (isOpen_ball.mem_nhds hz)
        (Filter.Eventually.and (isOpen_ne.mem_nhds hzv) (hcont.eventually (Ioi_mem_nhds hgt)))
    obtain ⟨O, hO_sub, hO_open, hzO⟩ := _root_.mem_nhds_iff.mp hev
    obtain ⟨w, hwO, hwU⟩ := mem_closure_iff.mp hcl O hO_open hzO
    obtain ⟨hwb, hwv, hwgt⟩ := hO_sub hwO
    exact hwgt.not_gt ((hU w hwb hwv).mp hwU)

/-- Complementing an interior polygonal side `0 < ((z - q) / b).im` in `Metric.ball w ρ` yields the
opposite half-plane `0 < ((z - q) / (-b)).im` for `(closure U)ᶜ`. -/
theorem exterior_side_of_interior_side {U : Set ℂ} {w q b : ℂ} {ρ : ℝ}
    (hb : b ≠ 0) (hU : ∀ z ∈ Metric.ball w ρ, (z ∈ U ↔ 0 < ((z - q) / b).im)) :
    ∀ z ∈ Metric.ball w ρ, (z ∈ (closure U)ᶜ ↔ 0 < ((z - q) / (-b)).im) := by
  intro z hz
  have him_neg : ((z - q) / (-b)).im = -((z - q) / b).im := by rw [div_neg, neg_im]
  rw [him_neg, Left.neg_pos_iff]
  constructor
  · intro hnotcl
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hpos | hzero
    · exact hnotcl (subset_closure ((hU z hz).mpr hpos))
    · have hlim : Tendsto (fun t : ℝ ↦ z + (t : ℂ) * (I * b)) (𝓝[>] 0) (𝓝 z) := by
        have hc : Continuous fun t : ℝ ↦ z + (t : ℂ) * (I * b) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine hnotcl (mem_closure_of_tendsto hlim ?_)
      filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin]
        with t htb (ht0 : 0 < t)
      rw [hU _ htb, show (z + (t : ℂ) * (I * b) - q) / b = (z - q) / b + (t : ℂ) * I by
        field_simp [hb]; ring]
      simp [← hzero, ht0]
  · intro hneg hcl
    have hopen : IsOpen (Metric.ball w ρ ∩ {y : ℂ | ((y - q) / b).im < 0}) :=
      isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
    obtain ⟨y, ⟨hyb, hylt⟩, hyU⟩ := mem_closure_iff.mp hcl _ hopen ⟨hz, hneg⟩
    exact hylt.not_gt ((hU y hyb).mp hyU)

end ExteriorGeometry

end Papers.arxiv_2510_20065
