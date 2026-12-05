module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.CarnotDrift
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Horizontal Curves, Carnot--Carathéodory Distance, and Cassano's Box Distance

This module formalizes Section 2.1--2.2 preliminaries of Gareth Speight and Scott Zimmerman,
*Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot Groups*
(`arXiv:2505.14678v1`), on `CarnotGroup` and `HomogeneousGroup`, under standard Lean axioms:
horizontal curves, horizontal length, Carnot--Carathéodory distance, and Cassano's box distance
and its global bi-Lipschitz equivalence with the Carnot metric.

## Main declarations

- `Papers.«arxiv-2505.14678».leftTransInv`, `Papers.«arxiv-2505.14678».horCoordProj`,
  `Papers.«arxiv-2505.14678».leftTransRetract`: smooth coordinate-to-horizontal retraction
  inverting `CarnotGroup.leftTransDiff`.
- `Papers.«arxiv-2505.14678».IsHorizontalCurveOn`,
  `Papers.«arxiv-2505.14678».IsHorizontalCurveOnL1`,
  `Papers.«arxiv-2505.14678».IsHorizontalCurveOnRange`,
  `Papers.«arxiv-2505.14678».isHorizontalCurveOn_iff_range`,
  `Papers.«arxiv-2505.14678».isHorizontalCurveOn_iff_L1`: absolutely continuous horizontal curves
  and equivalence of the `L^1`-control and horizontal-distribution-range formulations.
- `Papers.«arxiv-2505.14678».horLength`, `Papers.«arxiv-2505.14678».ccDist`,
  `Papers.«arxiv-2505.14678».ccDist_mul_left`, `Papers.«arxiv-2505.14678».ccDist_dilation`:
  horizontal length and left-invariant, `1`-homogeneous Carnot--Carathéodory distance.
- `Papers.«arxiv-2505.14678».stratumNorm`, `Papers.«arxiv-2505.14678».boxNorm`,
  `Papers.«arxiv-2505.14678».boxDist`, `Papers.«arxiv-2505.14678».exists_biLipschitz_boxDist`:
  Cassano's box norm on `CarnotGroup G` and its global bi-Lipschitz equivalence with `dist`.

## Source correspondence

- `main.tex` (`arXiv:2505.14678v1`), Sections 2.1--2.2
  (lines 227--440):
  - `IsHorizontalCurveOn`, `IsHorizontalCurveOnL1`, `IsHorizontalCurveOnRange`, `horLength`,
    `ccDist`.
  - `\label{e-supmetric}`: `boxNorm`, `boxDist`, `exists_biLipschitz_boxDist`.

-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_14678

/-! ### 2. Horizontal Curves, Length, and Carnot--Carathéodory Distance -/

section HorizontalCurves

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Coordinate inverse of left-translation at `u`: the differential at `0` of
`w ↦ coords ((coords.symm u)⁻¹ * coords.symm (u + w))`. -/
noncomputable def leftTransInv (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] (Fin (HomogeneousGroup.dim G) → ℝ) :=
  fderiv ℝ (fun w : Fin (HomogeneousGroup.dim G) → ℝ ↦
    HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.invCoords (G := G) u) (u + w)) 0

/-- Smoothness of `u ↦ leftTransInv u`. -/
theorem contDiff_leftTransInv : ContDiff ℝ ⊤ (leftTransInv (G := G)) := by
  rw [contDiff_clm_apply_iff]; intro v
  let H : ((Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ)) →
      (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun p ↦ HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.invCoords (G := G) p.1)
      (p.1 + p.2)
  have hH : ContDiff ℝ ⊤ H :=
    HomogeneousGroup.contDiff_mulCoords.comp
      ((HomogeneousGroup.contDiff_invCoords.comp contDiff_fst).prodMk
        (contDiff_fst.add contDiff_snd))
  have heq : (fun u ↦ leftTransInv (G := G) u v) = fun u ↦ fderiv ℝ H (u, 0) (0, v) := by
    ext u i
    have hf := (((hH.differentiable (by simp)) (u, 0)).hasFDerivAt.comp
      (0 : Fin (HomogeneousGroup.dim G) → ℝ) (hasFDerivAt_prodMk_right u 0)).fderiv
    have hfun : (H ∘ Prod.mk u) = fun w ↦
        HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.invCoords (G := G) u) (u + w) := rfl
    rw [hfun] at hf; exact congrFun (DFunLike.congr_fun hf v) i
  rw [heq]
  exact (hH.contDiff_fderiv_apply (m := ⊤) (by simp)).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)

/-- Left-inverse property of `CarnotGroup.leftTransDiff` at the origin via `leftTransInv`. -/
theorem leftTransInv_leftTransDiff (u : Fin (HomogeneousGroup.dim G) → ℝ)
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    leftTransInv (G := G) u (CarnotGroup.leftTransDiff (G := G) u v) =
      CarnotGroup.leftTransDiff (G := G) 0 v := by
  let g₁ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun w ↦ HomogeneousGroup.mulCoords (G := G) u
      (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w)) - u
  let g₂ : (Fin (HomogeneousGroup.dim G) → ℝ) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun w ↦ HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.invCoords (G := G) u) (u + w)
  have hg₁_0 : g₁ 0 = 0 := by simp [g₁, HomogeneousGroup.mulCoords_def]
  have hg₁_fderiv : HasFDerivAt g₁ (CarnotGroup.leftTransDiff (G := G) u) 0 := by
    have hmul : HasFDerivAt (fun w ↦ HomogeneousGroup.mulCoords (G := G) u
        (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w)))
        (CarnotGroup.leftTransDiff (G := G) u) 0 :=
      ((HomogeneousGroup.contDiff_mulCoords.comp
        (contDiff_const.prodMk CarnotGroup.contDiff_coords_horizontalEmbed)).differentiable
          (by simp) 0).hasFDerivAt
    simpa [g₁] using hmul.sub_const u
  have hg₂_fderiv : HasFDerivAt g₂ (leftTransInv (G := G) u) (g₁ 0) := by
    rw [hg₁_0]
    exact ((HomogeneousGroup.contDiff_mulCoords.comp
      (contDiff_const.prodMk (contDiff_const.add contDiff_id))).differentiable
        (by simp) 0).hasFDerivAt
  have hcomp : g₂ ∘ g₁ = fun w ↦ HomogeneousGroup.mulCoords (G := G) 0
      (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w)) := by
    ext w i
    simp [g₂, g₁, HomogeneousGroup.invCoords_def, HomogeneousGroup.mulCoords_def]
  have hf := (hg₂_fderiv.comp 0 hg₁_fderiv).fderiv
  rw [hcomp] at hf
  exact (DFunLike.congr_fun hf v).symm

/-- Injectivity of `CarnotGroup.leftTransDiff u` at every coordinate point `u`. -/
theorem injective_leftTransDiff (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    Function.Injective (CarnotGroup.leftTransDiff (G := G) u) := by
  intro v₁ v₂ hv
  have h0 : CarnotGroup.leftTransDiff (G := G) 0 (v₁ - v₂) = 0 := by
    rw [map_sub, ← leftTransInv_leftTransDiff u v₁, ← leftTransInv_leftTransDiff u v₂, hv, sub_self]
  let v := v₁ - v₂
  have hray : HasCurvePansuDerivWithinAt (fun t : ℝ ↦ CarnotGroup.horizontalEmbed (t • v)) v
      Set.univ 0 := by
    rw [hasCurvePansuDerivWithinAt_def]
    have hzero : (fun t : ℝ ↦
        dist ((CarnotGroup.horizontalEmbed ((0 : ℝ) • v))⁻¹ *
          CarnotGroup.horizontalEmbed (t • v))
          (CarnotGroup.horizontalEmbed ((t - 0) • v)) / |t - 0|) = fun _ ↦ 0 := by
      ext t; simp
    rw [hzero]; exact tendsto_const_nhds
  have hcd := hray.hasDerivWithinAt_coords
  rw [zero_smul, CarnotGroup.horizontalEmbed_zero, HomogeneousGroup.coords_one, h0,
    hasDerivWithinAt_univ] at hcd
  have hall_deriv : ∀ t : ℝ, HasDerivAt
      (fun τ : ℝ ↦ HomogeneousGroup.coords (CarnotGroup.horizontalEmbed (τ • v))) 0 t := by
    intro t
    have hshift : (fun τ : ℝ ↦ HomogeneousGroup.coords (CarnotGroup.horizontalEmbed (τ • v))) =
        (fun h : Fin (HomogeneousGroup.dim G) → ℝ ↦
          HomogeneousGroup.mulCoords (G := G)
            (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed (t • v))) h) ∘
        (fun τ : ℝ ↦ HomogeneousGroup.coords (CarnotGroup.horizontalEmbed ((τ - t) • v))) := by
      ext τ i
      dsimp [Function.comp_apply]
      rw [HomogeneousGroup.mulCoords_coords, ← CarnotGroup.horizontalEmbed_add_smul,
        add_sub_cancel]
    let g_sub : ℝ → ℝ := fun τ ↦ τ - t
    have hcd' : HasFDerivAt
        (HomogeneousGroup.coords ∘ fun s : ℝ ↦ CarnotGroup.horizontalEmbed (s • v))
        (0 : ℝ →L[ℝ] (Fin (HomogeneousGroup.dim G) → ℝ)) (g_sub t) := by
      change HasFDerivAt _ _ (t - t)
      rw [sub_self]; simpa using hcd.hasFDerivAt
    have hinner : HasDerivAt
        (fun τ : ℝ ↦ HomogeneousGroup.coords (CarnotGroup.horizontalEmbed ((τ - t) • v))) 0 t := by
      have hcomp_d := hcd'.comp_hasDerivAt t ((hasDerivAt_id' t).sub_const t)
      rw [zero_apply] at hcomp_d
      exact hcomp_d
    have houter : DifferentiableAt ℝ (fun h : Fin (HomogeneousGroup.dim G) → ℝ ↦
        HomogeneousGroup.mulCoords (G := G)
          (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed (t • v))) h)
        (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed ((t - t) • v))) :=
      (HomogeneousGroup.contDiff_mulCoords.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) _
    rw [hshift]
    simpa using houter.hasFDerivAt.comp_hasDerivAt t hinner
  have hconst := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ : ℝ ↦ HomogeneousGroup.coords (CarnotGroup.horizontalEmbed (τ • v)))
    (f' := fun _ ↦ 0) (C := 0)
    (fun t _ ↦ (hall_deriv t).hasDerivWithinAt) (fun _ _ ↦ by simp) (Set.mem_univ 0)
    (Set.mem_univ 1)
  simp only [one_smul, zero_smul, CarnotGroup.horizontalEmbed_zero, HomogeneousGroup.coords_one,
    sub_zero, zero_mul, norm_le_zero_iff] at hconst
  have hemb1 : CarnotGroup.horizontalEmbed v = 1 :=
    HomogeneousGroup.coords_eq_zero_iff.mp hconst
  have hnv : ‖v‖ = 0 := by
    rw [← CarnotGroup.homNorm_horizontalEmbed, hemb1, CarnotGroup.homNorm_one]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnv)

/-- Because `EuclideanSpace ℝ (Fin (horDim G))` is finite-dimensional and `leftTransDiff 0` is
injective, `leftTransDiff 0` admits a continuous linear left-inverse `horCoordProj`. -/
noncomputable def horCoordProj :
    (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
  LinearMap.toContinuousLinearMap
    ((CarnotGroup.leftTransDiff (G := G) 0).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (injective_leftTransDiff 0))).choose

@[simp]
theorem horCoordProj_leftTransDiff_zero (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    horCoordProj (G := G) (CarnotGroup.leftTransDiff (G := G) 0 v) = v := by
  have h := ((CarnotGroup.leftTransDiff (G := G) 0).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (injective_leftTransDiff 0))).choose_spec
  exact LinearMap.congr_fun h v

/-- Smooth coordinate-to-horizontal left-inverse `u ↦ horCoordProj (leftTransInv u ·)` recovering
`v` from `leftTransDiff u v` at every `u`. -/
noncomputable def leftTransRetract (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
  (horCoordProj (G := G)).comp (leftTransInv (G := G) u)

@[simp]
theorem leftTransRetract_leftTransDiff (u : Fin (HomogeneousGroup.dim G) → ℝ)
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    leftTransRetract (G := G) u (CarnotGroup.leftTransDiff (G := G) u v) = v := by
  dsimp [leftTransRetract]
  rw [leftTransInv_leftTransDiff, horCoordProj_leftTransDiff_zero]

/-- Smoothness of `u ↦ leftTransRetract u`. -/
theorem contDiff_leftTransRetract : ContDiff ℝ ⊤ (leftTransRetract (G := G)) := by
  rw [contDiff_clm_apply_iff]; intro w
  exact (horCoordProj (G := G)).contDiff.comp
    (contDiff_clm_apply_iff.mp (contDiff_leftTransInv (G := G)) w)

/-- A curve `γ : ℝ → G` is a **horizontal curve** on `[a, b]` if `coords ∘ γ` is absolutely
continuous on `uIcc a b` and for almost every `t ∈ uIcc a b`, there exists a horizontal vector
`v : EuclideanSpace ℝ (Fin (horDim G))` such that
`(coords ∘ γ)'(t) = leftTransDiff (coords (γ t)) v`
(i.e. `γ'(t) ∈ span{X_1(γ(t)), ..., X_r(γ(t))}`). -/
def IsHorizontalCurveOn (γ : ℝ → G) (a b : ℝ) : Prop :=
  (∀ i : Fin (HomogeneousGroup.dim G),
    AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (γ t) i) a b) ∧
  ∀ᵐ t ∂volume, t ∈ uIcc a b →
    ∃ v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)),
      deriv (HomogeneousGroup.coords ∘ γ) t =
        CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t)) v

/-- Definitional unfolding of `IsHorizontalCurveOn`. -/
theorem isHorizontalCurveOn_def (γ : ℝ → G) (a b : ℝ) :
    IsHorizontalCurveOn γ a b ↔
      (∀ i : Fin (HomogeneousGroup.dim G),
        AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (γ t) i) a b) ∧
      ∀ᵐ t ∂volume, t ∈ uIcc a b →
        ∃ v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)),
          deriv (HomogeneousGroup.coords ∘ γ) t =
            CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t)) v :=
  Iff.rfl

/-- Canonical horizontal velocity `γ'(t) ∈ 𝔤_1` extracted from the coordinate derivative via
`leftTransRetract`. -/
noncomputable def horVelocity (γ : ℝ → G) (t : ℝ) :
    EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
  leftTransRetract (G := G) (HomogeneousGroup.coords (γ t)) (deriv (HomogeneousGroup.coords ∘ γ) t)

/-- Definitional unfolding of `horVelocity`. -/
theorem horVelocity_def (γ : ℝ → G) (t : ℝ) :
    horVelocity γ t =
      leftTransRetract (G := G) (HomogeneousGroup.coords (γ t))
        (deriv (HomogeneousGroup.coords ∘ γ) t) := rfl

/-- Equivalent characterization of horizontal curves via `horVelocity`. -/
theorem isHorizontalCurveOn_iff_horVelocity (γ : ℝ → G) (a b : ℝ) :
    IsHorizontalCurveOn γ a b ↔
      (∀ i : Fin (HomogeneousGroup.dim G),
        AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (γ t) i) a b) ∧
      ∀ᵐ t ∂volume, t ∈ uIcc a b →
        deriv (HomogeneousGroup.coords ∘ γ) t =
          CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t)) (horVelocity γ t) := by
  refine and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall fun t ↦ imp_congr_right
    fun _ ↦ ⟨?_, fun h ↦ ⟨horVelocity γ t, h⟩⟩)
  rintro ⟨v, hv⟩
  rw [horVelocity_def, hv, leftTransRetract_leftTransDiff]

/-- Control-theoretic horizontal curve predicate on `[a, b]`: an absolutely continuous curve
`γ : ℝ → G` on `[a, b]` admits `L^1([a, b])` horizontal controls `u : Fin (horDim G) → ℝ → ℝ`
(`IntervalIntegrable (u j) volume a b`) such that
`(coords ∘ γ)'(t) = leftTransDiff (coords (γ t)) (WithLp.toLp 2 (fun j ↦ u j t))` a.e. on
`[a, b]`. -/
def IsHorizontalCurveOnL1 (γ : ℝ → G) (a b : ℝ) : Prop :=
  (∀ i : Fin (HomogeneousGroup.dim G),
    AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (γ t) i) a b) ∧
  ∃ u : Fin (CarnotGroup.horDim G) → ℝ → ℝ,
    (∀ j, IntervalIntegrable (u j) volume a b) ∧
    ∀ᵐ t ∂volume, t ∈ uIcc a b →
      deriv (HomogeneousGroup.coords ∘ γ) t =
        CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t))
          (WithLp.toLp 2 fun j ↦ u j t)

/-- Definitional unfolding of `IsHorizontalCurveOnL1`. -/
theorem isHorizontalCurveOnL1_def (γ : ℝ → G) (a b : ℝ) :
    IsHorizontalCurveOnL1 γ a b ↔
      (∀ i : Fin (HomogeneousGroup.dim G),
        AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (γ t) i) a b) ∧
      ∃ u : Fin (CarnotGroup.horDim G) → ℝ → ℝ,
        (∀ j, IntervalIntegrable (u j) volume a b) ∧
        ∀ᵐ t ∂volume, t ∈ uIcc a b →
          deriv (HomogeneousGroup.coords ∘ γ) t =
            CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t))
              (WithLp.toLp 2 fun j ↦ u j t) :=
  Iff.rfl

/-- Distribution-range horizontal curve predicate on `[a, b]`: an absolutely continuous curve
`γ : ℝ → G` on `[a, b]` has coordinate velocity in the horizontal distribution
`Set.range (leftTransDiff (coords (γ t)))` almost everywhere on `[a, b]`. -/
def IsHorizontalCurveOnRange (γ : ℝ → G) (a b : ℝ) : Prop :=
  (∀ i : Fin (HomogeneousGroup.dim G),
    AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (γ t) i) a b) ∧
  ∀ᵐ t ∂volume, t ∈ uIcc a b →
    deriv (HomogeneousGroup.coords ∘ γ) t ∈
      Set.range (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t)))

/-- Definitional unfolding of `IsHorizontalCurveOnRange`. -/
theorem isHorizontalCurveOnRange_def (γ : ℝ → G) (a b : ℝ) :
    IsHorizontalCurveOnRange γ a b ↔
      (∀ i : Fin (HomogeneousGroup.dim G),
        AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (γ t) i) a b) ∧
      ∀ᵐ t ∂volume, t ∈ uIcc a b →
        deriv (HomogeneousGroup.coords ∘ γ) t ∈
          Set.range (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t))) :=
  Iff.rfl

/-- Equivalence between `IsHorizontalCurveOn` and `IsHorizontalCurveOnRange`. -/
theorem isHorizontalCurveOn_iff_range (γ : ℝ → G) (a b : ℝ) :
    IsHorizontalCurveOn γ a b ↔ IsHorizontalCurveOnRange γ a b := by
  refine and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall fun t ↦ imp_congr_right
    fun _ ↦ ?_)
  simp [Set.mem_range, eq_comm]

/-- Equivalence between `IsHorizontalCurveOn` and `IsHorizontalCurveOnL1`: on a compact interval
`[a, b]`, `L^1` controls are extracted via the smooth retraction `leftTransRetract`. -/
theorem isHorizontalCurveOn_iff_L1 (γ : ℝ → G) (a b : ℝ) :
    IsHorizontalCurveOn γ a b ↔ IsHorizontalCurveOnL1 γ a b := by
  constructor
  · intro hγ
    refine ⟨hγ.1, fun j t ↦ horVelocity γ t j, fun j ↦ ?_, ?_⟩
    · have hcont_c : ContinuousOn (HomogeneousGroup.coords ∘ γ) (uIcc a b) :=
        continuousOn_pi.mpr fun i ↦ (hγ.1 i).continuousOn
      have hret_cont : ContinuousOn
          (fun t ↦ leftTransRetract (G := G) (HomogeneousGroup.coords (γ t))) (uIcc a b) :=
        (contDiff_leftTransRetract (G := G)).continuous.comp_continuousOn hcont_c
      let pCLM : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (CarnotGroup.horDim G) ↦ ℝ) j).comp
          (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin (CarnotGroup.horDim G) ↦ ℝ)).toContinuousLinearMap
      have hsum_int : IntervalIntegrable
          (∑ i : Fin (HomogeneousGroup.dim G), fun t ↦
            pCLM (leftTransRetract (G := G) (HomogeneousGroup.coords (γ t)) (Pi.single i 1)) *
              deriv (fun s ↦ HomogeneousGroup.coords (γ s) i) t) volume a b := by
        refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
        have hci : ContinuousOn (fun t ↦
            pCLM (leftTransRetract (G := G) (HomogeneousGroup.coords (γ t)) (Pi.single i 1)))
            (uIcc a b) :=
          pCLM.continuous.comp_continuousOn (hret_cont.clm_apply continuousOn_const)
        exact ((hγ.1 i).intervalIntegrable_deriv).continuousOn_mul hci
      refine hsum_int.congr_ae ?_
      have hall : ∀ᵐ t ∂volume, ∀ i : Fin (HomogeneousGroup.dim G),
          t ∈ uIcc a b →
            DifferentiableAt ℝ (fun s ↦ HomogeneousGroup.coords (γ s) i) t :=
        eventually_all.mpr fun i ↦ (hγ.1 i).ae_differentiableAt
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hall] with t ht hmem
      have hd_eq : deriv (HomogeneousGroup.coords ∘ γ) t =
          ∑ i : Fin (HomogeneousGroup.dim G),
            deriv (fun s ↦ HomogeneousGroup.coords (γ s) i) t •
              (Pi.single i (1 : ℝ) : Fin (HomogeneousGroup.dim G) → ℝ) := by
        ext k
        have hcomp : HomogeneousGroup.coords ∘ γ = fun s ↦ HomogeneousGroup.coords (γ s) := rfl
        rw [hcomp, deriv_pi fun m ↦ ht m (uIoc_subset_uIcc hmem), Finset.sum_apply,
          Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik.symm]
        · simp
      change (∑ i : Fin (HomogeneousGroup.dim G), fun s ↦
          pCLM (leftTransRetract (G := G) (HomogeneousGroup.coords (γ s)) (Pi.single i 1)) *
            deriv (fun r ↦ HomogeneousGroup.coords (γ r) i) s) t =
        pCLM (horVelocity γ t)
      rw [Finset.sum_apply, horVelocity_def, hd_eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    · filter_upwards [(isHorizontalCurveOn_iff_horVelocity γ a b).mp hγ |>.2] with t ht hmem
      simpa using ht hmem
  · rintro ⟨hac, u, _, hu_ae⟩
    refine ⟨hac, ?_⟩
    filter_upwards [hu_ae] with t ht hmem
    exact ⟨WithLp.toLp 2 fun j ↦ u j t, ht hmem⟩

/-- Every horizontal curve on `[a, b]` is continuous on `uIcc a b`. -/
theorem IsHorizontalCurveOn.continuousOn {γ : ℝ → G} {a b : ℝ} (hγ : IsHorizontalCurveOn γ a b) :
    ContinuousOn γ (uIcc a b) := by
  have hc : ContinuousOn (HomogeneousGroup.coords ∘ γ) (uIcc a b) :=
    continuousOn_pi.mpr fun i ↦ (hγ.1 i).continuousOn
  exact (HomogeneousGroup.coords.symm.continuous.comp_continuousOn hc).congr fun t _ ↦
    (HomogeneousGroup.coords.symm_apply_apply (γ t)).symm

/-- For a horizontal curve `γ` on `[a, b]`, its canonical horizontal velocity `horVelocity γ` is
interval-integrable on `a..b`. -/
theorem IsHorizontalCurveOn.intervalIntegrable_horVelocity {γ : ℝ → G} {a b : ℝ}
    (hγ : IsHorizontalCurveOn γ a b) :
    IntervalIntegrable (horVelocity γ) volume a b := by
  have hcont_c : ContinuousOn (HomogeneousGroup.coords ∘ γ) (uIcc a b) :=
    continuousOn_pi.mpr fun i ↦ (hγ.1 i).continuousOn
  have hret_cont : ContinuousOn
      (fun t ↦ leftTransRetract (G := G) (HomogeneousGroup.coords (γ t))) (uIcc a b) :=
    (contDiff_leftTransRetract (G := G)).continuous.comp_continuousOn hcont_c
  let emb : (Fin (CarnotGroup.horDim G) → ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (CarnotGroup.horDim G) ↦ ℝ)).symm.toContinuousLinearMap
  have hj_int : ∀ j : Fin (CarnotGroup.horDim G),
      IntervalIntegrable (fun t ↦ horVelocity γ t j) volume a b := by
    intro j
    let pCLM : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (CarnotGroup.horDim G) ↦ ℝ) j).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin (CarnotGroup.horDim G) ↦ ℝ)).toContinuousLinearMap
    have hsum_int : IntervalIntegrable
        (∑ i : Fin (HomogeneousGroup.dim G), fun t ↦
          pCLM (leftTransRetract (G := G) (HomogeneousGroup.coords (γ t)) (Pi.single i 1)) *
            deriv (fun s ↦ HomogeneousGroup.coords (γ s) i) t) volume a b := by
      refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
      have hci : ContinuousOn (fun t ↦
          pCLM (leftTransRetract (G := G) (HomogeneousGroup.coords (γ t)) (Pi.single i 1)))
          (uIcc a b) :=
        pCLM.continuous.comp_continuousOn (hret_cont.clm_apply continuousOn_const)
      exact ((hγ.1 i).intervalIntegrable_deriv).continuousOn_mul hci
    refine hsum_int.congr_ae ?_
    have hall : ∀ᵐ t ∂volume, ∀ i : Fin (HomogeneousGroup.dim G),
        t ∈ uIcc a b →
          DifferentiableAt ℝ (fun s ↦ HomogeneousGroup.coords (γ s) i) t :=
      eventually_all.mpr fun i ↦ (hγ.1 i).ae_differentiableAt
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hall] with t ht hmem
    have hd_eq : deriv (HomogeneousGroup.coords ∘ γ) t =
        ∑ i : Fin (HomogeneousGroup.dim G),
          deriv (fun s ↦ HomogeneousGroup.coords (γ s) i) t •
            (Pi.single i (1 : ℝ) : Fin (HomogeneousGroup.dim G) → ℝ) := by
      ext k
      have hcomp : HomogeneousGroup.coords ∘ γ = fun s ↦ HomogeneousGroup.coords (γ s) := rfl
      rw [hcomp, deriv_pi fun m ↦ ht m (uIoc_subset_uIcc hmem), Finset.sum_apply,
        Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik.symm]
      · simp
    change (∑ i : Fin (HomogeneousGroup.dim G), fun s ↦
        pCLM (leftTransRetract (G := G) (HomogeneousGroup.coords (γ s)) (Pi.single i 1)) *
          deriv (fun r ↦ HomogeneousGroup.coords (γ r) i) s) t =
      pCLM (horVelocity γ t)
    rw [Finset.sum_apply, horVelocity_def, hd_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  have hsum : IntervalIntegrable
      (∑ j : Fin (CarnotGroup.horDim G), fun t ↦
        emb (horVelocity γ t j • Pi.single j (1 : ℝ))) volume a b := by
    refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
    let sCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
      emb.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single j (1 : ℝ)))
    have hint_j := intervalIntegrable_iff.mp (hj_int j)
    exact intervalIntegrable_iff.mpr (sCLM.integrable_comp hint_j)
  refine hsum.congr fun t _ ↦ ?_
  rw [Finset.sum_apply, ← map_sum]
  have hpi : (∑ j : Fin (CarnotGroup.horDim G),
      (horVelocity γ t).ofLp j • (Pi.single j (1 : ℝ) : Fin (CarnotGroup.horDim G) → ℝ)) =
      (horVelocity γ t).ofLp := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · simp
  rw [hpi]
  exact (PiLp.continuousLinearEquiv 2 ℝ _).symm_apply_apply (horVelocity γ t)

/-- On `[a, b]` (`a ≤ b`), `horVelocity γ` is Bochner-integrable on `Icc a b`. -/
theorem IsHorizontalCurveOn.integrableOn_horVelocity {γ : ℝ → G} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsHorizontalCurveOn γ a b) :
    IntegrableOn (horVelocity γ) (Icc a b) volume := by
  have hioc : IntegrableOn (horVelocity γ) (Ioc a b) volume := by
    simpa [uIoc_of_le hab] using intervalIntegrable_iff.mp hγ.intervalIntegrable_horVelocity
  rwa [integrableOn_Icc_iff_integrableOn_Ioc]

/-- Integral horizontal-ODE representation of a horizontal curve `γ` on `[a, b]`: for every
`t ∈ uIcc a b`,
`coords (γ t) = coords (γ a) + ∫ τ in a..t, leftTransDiff (coords (γ τ)) (horVelocity γ τ)`. -/
theorem IsHorizontalCurveOn.coords_eq_add_integral_leftTransDiff {γ : ℝ → G} {a b : ℝ}
    (hγ : IsHorizontalCurveOn γ a b) {t : ℝ} (ht : t ∈ uIcc a b) :
    HomogeneousGroup.coords (γ t) =
      HomogeneousGroup.coords (γ a) +
        ∫ τ in a..t, CarnotGroup.leftTransDiff (G := G)
          (HomogeneousGroup.coords (γ τ)) (horVelocity γ τ) := by
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc ht
  have hsub_ioc : uIoc a t ⊆ uIcc a b := uIoc_subset_uIcc.trans hsub
  have hall_diff : ∀ᵐ τ ∂volume, ∀ i : Fin (HomogeneousGroup.dim G),
      τ ∈ uIcc a b → DifferentiableAt ℝ (fun s ↦ HomogeneousGroup.coords (γ s) i) τ :=
    eventually_all.mpr fun i ↦ (hγ.1 i).ae_differentiableAt
  have hhor_ae := (isHorizontalCurveOn_iff_horVelocity γ a b).mp hγ |>.2
  have hint_rhs : IntervalIntegrable
      (fun τ ↦ CarnotGroup.leftTransDiff (G := G)
        (HomogeneousGroup.coords (γ τ)) (horVelocity γ τ)) volume a t := by
    have hi_int : ∀ i : Fin (HomogeneousGroup.dim G),
        IntervalIntegrable
          (fun τ ↦ deriv (fun s ↦ HomogeneousGroup.coords (γ s) i) τ) volume a t :=
      fun i ↦ ((hγ.1 i).mono hsub).intervalIntegrable_deriv
    have hsum_int : IntervalIntegrable
        (∑ i : Fin (HomogeneousGroup.dim G), fun τ ↦
          deriv (fun s ↦ HomogeneousGroup.coords (γ s) i) τ •
            (Pi.single i (1 : ℝ) : Fin (HomogeneousGroup.dim G) → ℝ)) volume a t := by
      refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
      let sCLM : ℝ →L[ℝ] (Fin (HomogeneousGroup.dim G) → ℝ) :=
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single i (1 : ℝ))
      exact intervalIntegrable_iff.mpr (sCLM.integrable_comp (intervalIntegrable_iff.mp (hi_int i)))
    refine hsum_int.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hall_diff, hhor_ae] with τ hdiff hhor hmem
    rw [← hhor (hsub_ioc hmem)]
    ext k
    have hcomp : HomogeneousGroup.coords ∘ γ = fun s ↦ HomogeneousGroup.coords (γ s) := rfl
    rw [Finset.sum_apply, Finset.sum_apply, hcomp, deriv_pi fun m ↦ hdiff m (hsub_ioc hmem),
      Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik.symm]
    · simp
  ext i
  rw [Pi.add_apply]
  have hproj := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ) i).intervalIntegral_comp_comm hint_rhs
  dsimp only [Function.comp_apply, ContinuousLinearMap.proj_apply] at hproj
  rw [← hproj]
  have hcongr : ∫ τ in a..t,
      CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ τ)) (horVelocity γ τ) i =
      ∫ τ in a..t, deriv (fun s ↦ HomogeneousGroup.coords (γ s) i) τ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hall_diff, hhor_ae] with τ hdiff hhor hmem
    rw [← hhor (hsub_ioc hmem)]
    have hcomp : HomogeneousGroup.coords ∘ γ = fun s ↦ HomogeneousGroup.coords (γ s) := rfl
    rw [hcomp, deriv_pi fun m ↦ hdiff m (hsub_ioc hmem)]
  rw [hcongr, ((hγ.1 i).mono hsub).integral_deriv_eq_sub, add_sub_cancel]

/-- The **horizontal length** `L(γ) = ∫_a^b ‖γ'(t)‖ dt` of a curve `γ : ℝ → G` on `[a, b]`. -/
noncomputable def horLength (γ : ℝ → G) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖horVelocity γ t‖

/-- Definitional unfolding of `horLength`. -/
theorem horLength_def (γ : ℝ → G) (a b : ℝ) :
    horLength γ a b = ∫ t in a..b, ‖horVelocity γ t‖ := rfl

/-- The **Carnot--Carathéodory distance** `d_CC(p, q)` defined as the infimum of horizontal lengths
of horizontal curves on `[0, 1]` joining `p` to `q`. -/
noncomputable def ccDist (p q : G) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → G, IsHorizontalCurveOn γ 0 1 ∧ γ 0 = p ∧ γ 1 = q ∧ L = horLength γ 0 1}

/-- Definitional unfolding of `ccDist`. -/
theorem ccDist_def (p q : G) :
    ccDist p q =
      sInf {L : ℝ | ∃ γ : ℝ → G,
        IsHorizontalCurveOn γ 0 1 ∧ γ 0 = p ∧ γ 1 = q ∧ L = horLength γ 0 1} := rfl

private theorem absolutelyContinuousOnInterval_comp_lipschitzOnWith {m : ℕ}
    {f : (Fin m → ℝ) → ℝ} {u : ℝ → (Fin m → ℝ)} {a b R : ℝ} {K : ℝ≥0}
    (hu : ∀ j : Fin m, AbsolutelyContinuousOnInterval (fun t ↦ u t j) a b)
    (hR : ∀ t ∈ uIcc a b, u t ∈ closedBall (0 : Fin m → ℝ) R)
    (hf : LipschitzOnWith K f (closedBall (0 : Fin m → ℝ) R)) :
    AbsolutelyContinuousOnInterval (f ∘ u) a b := by
  rw [AbsolutelyContinuousOnInterval, Filter.Tendsto]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  let c : ℝ := ((K : ℝ) + 1) * (m + 1)
  have hc_pos : 0 < c := by positivity
  have hev_j : ∀ j : Fin m,
      ∀ᶠ E in AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b),
        ∑ k ∈ Finset.range E.1, dist (u (E.2 k).1 j) (u (E.2 k).2 j) < ε / c := fun j ↦ by
    have ht := (hu j).eventually (Metric.ball_mem_nhds 0 (div_pos hε hc_pos))
    filter_upwards [ht] with E hE
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)] at hE
  have hfin_all : ∀ᶠ E in AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
      𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b),
      E ∈ AbsolutelyContinuousOnInterval.disjWithin a b ∧
      ∀ j : Fin m, ∑ k ∈ Finset.range E.1, dist (u (E.2 k).1 j) (u (E.2 k).2 j) < ε / c := by
    rw [eventually_and, eventually_all]
    exact ⟨eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h), hev_j⟩
  refine Filter.mem_map.mpr ?_
  filter_upwards [hfin_all] with E ⟨hEd, hEj⟩
  refine hεU ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)]
  have hterm : ∀ k ∈ Finset.range E.1,
      dist ((f ∘ u) (E.2 k).1) ((f ∘ u) (E.2 k).2) ≤
        (K : ℝ) * ∑ j : Fin m, dist (u (E.2 k).1 j) (u (E.2 k).2 j) := fun k hk ↦ by
    have hk_mem := hEd.1 k hk
    have hlip := hf.dist_le_mul (u (E.2 k).1) (hR _ hk_mem.1) (u (E.2 k).2) (hR _ hk_mem.2)
    have hpi : dist (u (E.2 k).1) (u (E.2 k).2) ≤
        ∑ j : Fin m, dist (u (E.2 k).1 j) (u (E.2 k).2 j) := by
      rw [dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)]
      exact fun j ↦ Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ j)
    exact hlip.trans (mul_le_mul_of_nonneg_left hpi K.coe_nonneg)
  have hsum1 : ∑ k ∈ Finset.range E.1, dist ((f ∘ u) (E.2 k).1) ((f ∘ u) (E.2 k).2) ≤
      (K : ℝ) * ∑ j : Fin m, ∑ k ∈ Finset.range E.1, dist (u (E.2 k).1 j) (u (E.2 k).2 j) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  have hsum2 : ∑ j : Fin m, ∑ k ∈ Finset.range E.1, dist (u (E.2 k).1 j) (u (E.2 k).2 j) ≤
      m * (ε / c) := by
    calc ∑ j : Fin m, ∑ k ∈ Finset.range E.1, dist (u (E.2 k).1 j) (u (E.2 k).2 j)
      _ ≤ ∑ _j : Fin m, (ε / c) := Finset.sum_le_sum fun j _ ↦ (hEj j).le
      _ = m * (ε / c) := by simp
  have hstrict : (K : ℝ) * (m * (ε / c)) < ε := by
    have h1 : (K : ℝ) * m < c := by dsimp [c]; nlinarith [K.coe_nonneg]
    calc (K : ℝ) * (m * (ε / c)) = ((K : ℝ) * m / c) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one hc_pos).mpr h1) hε
      _ = ε := one_mul ε
  exact (hsum1.trans (mul_le_mul_of_nonneg_left hsum2 K.coe_nonneg)).trans_lt hstrict

/-- Left-translation of a horizontal curve preserves `IsHorizontalCurveOn` and `horVelocity` a.e. -/
theorem IsHorizontalCurveOn.mul_left {γ : ℝ → G} {a b : ℝ} (hγ : IsHorizontalCurveOn γ a b)
    (g : G) :
    IsHorizontalCurveOn (fun t ↦ g * γ t) a b ∧
      ∀ᵐ t ∂volume, t ∈ uIcc a b → horVelocity (fun s ↦ g * γ s) t = horVelocity γ t := by
  let L_g : (Fin (HomogeneousGroup.dim G) → ℝ) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun u ↦ HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.coords g) u
  have hLg_smooth : ContDiff ℝ ⊤ L_g :=
    HomogeneousGroup.contDiff_mulCoords.comp (contDiff_const.prodMk contDiff_id)
  have hγ_cont : ContinuousOn (HomogeneousGroup.coords ∘ γ) (uIcc a b) :=
    continuousOn_pi.mpr fun i ↦ (hγ.1 i).continuousOn
  obtain ⟨R, hR⟩ := (isCompact_uIcc.image_of_continuousOn hγ_cont).isBounded.subset_closedBall 0
  have hac : ∀ i : Fin (HomogeneousGroup.dim G),
      AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (g * γ t) i) a b := by
    intro i
    obtain ⟨K_g, hLip_g⟩ := ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp
      hLg_smooth).contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall 0 R)
        (isCompact_closedBall 0 R)
    have heq : (fun t ↦ HomogeneousGroup.coords (g * γ t) i) =
        ((ContinuousLinearMap.proj (R := ℝ) i) ∘ L_g) ∘ (HomogeneousGroup.coords ∘ γ) := by
      ext t; simp [L_g]
    rw [heq]
    exact absolutelyContinuousOnInterval_comp_lipschitzOnWith hγ.1
      (fun t ht ↦ hR ⟨t, ht, rfl⟩) hLip_g
  have hdiff_all : ∀ᵐ t ∂volume, t ∈ uIcc a b →
      DifferentiableAt ℝ (HomogeneousGroup.coords ∘ γ) t := by
    have hall : ∀ᵐ t ∂volume, ∀ i : Fin (HomogeneousGroup.dim G),
        t ∈ uIcc a b → DifferentiableAt ℝ (fun s ↦ HomogeneousGroup.coords (γ s) i) t :=
      eventually_all.mpr fun i ↦ (hγ.1 i).ae_differentiableAt
    filter_upwards [hall] with t ht hmem
    exact differentiableAt_pi.mpr fun i ↦ ht i hmem
  have hLg_leftTrans : ∀ (u : Fin (HomogeneousGroup.dim G) → ℝ)
      (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
      fderiv ℝ L_g u (CarnotGroup.leftTransDiff (G := G) u v) =
        CarnotGroup.leftTransDiff (G := G) (L_g u) v := fun u v ↦ by
    let φ₁ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
      fun w ↦ HomogeneousGroup.mulCoords (G := G) u
        (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w))
    have hφ₁ : HasFDerivAt φ₁ (CarnotGroup.leftTransDiff (G := G) u) 0 :=
      ((HomogeneousGroup.contDiff_mulCoords.comp
        (contDiff_const.prodMk CarnotGroup.contDiff_coords_horizontalEmbed)).differentiable
          (by simp) 0).hasFDerivAt
    have hL_diff : HasFDerivAt L_g (fderiv ℝ L_g u) (φ₁ 0) := by
      have h0 : φ₁ 0 = u := by simp [φ₁, HomogeneousGroup.mulCoords_def]
      rw [h0]; exact (hLg_smooth.differentiable (by simp) u).hasFDerivAt
    have hcomp : L_g ∘ φ₁ = fun w ↦ HomogeneousGroup.mulCoords (G := G) (L_g u)
        (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w)) := by
      ext w i
      simp only [L_g, φ₁, Function.comp_apply, HomogeneousGroup.mulCoords_def,
        Homeomorph.symm_apply_apply, mul_assoc]
    have hf := (hL_diff.comp 0 hφ₁).fderiv
    rw [hcomp] at hf
    exact (DFunLike.congr_fun hf v).symm
  have hae : ∀ᵐ t ∂volume, t ∈ uIcc a b →
      (∃ v, deriv (HomogeneousGroup.coords ∘ (fun s ↦ g * γ s)) t =
        CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (g * γ t)) v) ∧
      horVelocity (fun s ↦ g * γ s) t = horVelocity γ t := by
    filter_upwards [(isHorizontalCurveOn_iff_horVelocity γ a b).mp hγ |>.2, hdiff_all]
      with t hhor hdiff ht
    have hcomp_eq : HomogeneousGroup.coords ∘ (fun s ↦ g * γ s) =
        L_g ∘ (HomogeneousGroup.coords ∘ γ) := by
      ext s i; simp [L_g, HomogeneousGroup.mulCoords_coords]
    have hd : deriv (HomogeneousGroup.coords ∘ (fun s ↦ g * γ s)) t =
        CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (g * γ t))
          (horVelocity γ t) := by
      rw [hcomp_eq, ((hLg_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hdiff ht).hasDerivAt).deriv, hhor ht]
      dsimp only [Function.comp_apply]
      rw [hLg_leftTrans]
      simp [L_g, HomogeneousGroup.mulCoords_coords]
    exact ⟨⟨horVelocity γ t, hd⟩, by rw [horVelocity_def, hd, leftTransRetract_leftTransDiff]⟩
  exact ⟨⟨hac, by filter_upwards [hae] with t ht hm using (ht hm).1⟩,
    by filter_upwards [hae] with t ht hm using (ht hm).2⟩

/-- Positive dilation `δ_λ ∘ γ` of a horizontal curve is horizontal with velocity `λ • γ'(t)`
almost everywhere. -/
theorem IsHorizontalCurveOn.dilation {γ : ℝ → G} {a b r : ℝ} (hγ : IsHorizontalCurveOn γ a b)
    (hr : 0 < r) :
    IsHorizontalCurveOn (fun t ↦ HomogeneousGroup.dilation r (γ t)) a b ∧
      ∀ᵐ t ∂volume, t ∈ uIcc a b →
        horVelocity (fun s ↦ HomogeneousGroup.dilation r (γ s)) t = r • horVelocity γ t := by
  have hac : ∀ i : Fin (HomogeneousGroup.dim G),
      AbsolutelyContinuousOnInterval
        (fun t ↦ HomogeneousGroup.coords (HomogeneousGroup.dilation r (γ t)) i) a b := fun i ↦ by
    have heq : (fun t ↦ HomogeneousGroup.coords (HomogeneousGroup.dilation r (γ t)) i) =
        fun t ↦ r ^ HomogeneousGroup.weights (G := G) i * HomogeneousGroup.coords (γ t) i := by
      ext t; simp
    rw [heq]; exact (hγ.1 i).const_mul _
  have hdiff_all : ∀ᵐ t ∂volume, t ∈ uIcc a b →
      DifferentiableAt ℝ (HomogeneousGroup.coords ∘ γ) t := by
    have hall : ∀ᵐ t ∂volume, ∀ i : Fin (HomogeneousGroup.dim G),
        t ∈ uIcc a b → DifferentiableAt ℝ (fun s ↦ HomogeneousGroup.coords (γ s) i) t :=
      eventually_all.mpr fun i ↦ (hγ.1 i).ae_differentiableAt
    filter_upwards [hall] with t ht hmem
    exact differentiableAt_pi.mpr fun i ↦ ht i hmem
  have hdil_leftTrans : ∀ (u : Fin (HomogeneousGroup.dim G) → ℝ)
      (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
      HomogeneousGroup.dilationCLM (G := G) r (CarnotGroup.leftTransDiff (G := G) u v) =
        CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.dilationCLM (G := G) r u)
          (r • v) := fun u v ↦ by
    let φ₁ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
      fun w ↦ HomogeneousGroup.mulCoords (G := G) u
        (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w))
    have hφ₁ : HasFDerivAt φ₁ (CarnotGroup.leftTransDiff (G := G) u) 0 :=
      ((HomogeneousGroup.contDiff_mulCoords.comp
        (contDiff_const.prodMk CarnotGroup.contDiff_coords_horizontalEmbed)).differentiable
          (by simp) 0).hasFDerivAt
    have hlhs := ((HomogeneousGroup.dilationCLM (G := G) r).hasFDerivAt.comp 0 hφ₁).fderiv
    let scaleH : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) →L[ℝ]
        EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) := r • ContinuousLinearMap.id ℝ _
    let φ₂ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
      fun w ↦ HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.dilationCLM (G := G) r u)
        (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w))
    have hφ₂ : HasFDerivAt φ₂
        (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.dilationCLM (G := G) r u))
        (scaleH 0) := by
      rw [map_zero]
      exact ((HomogeneousGroup.contDiff_mulCoords.comp
        (contDiff_const.prodMk CarnotGroup.contDiff_coords_horizontalEmbed)).differentiable
          (by simp) 0).hasFDerivAt
    have hrhs := (hφ₂.comp 0 scaleH.hasFDerivAt).fderiv
    have hcomp_eq : (HomogeneousGroup.dilationCLM (G := G) r) ∘ φ₁ = φ₂ ∘ scaleH := by
      ext w i
      simp only [φ₁, φ₂, scaleH, Function.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply]
      rw [CarnotGroup.horizontalEmbed_smul hr.le, ← HomogeneousGroup.dilationCLM_coords,
        HomogeneousGroup.mulCoords_def, HomogeneousGroup.mulCoords_def,
        HomogeneousGroup.coords_symm_dilationCLM, HomogeneousGroup.coords_symm_dilationCLM,
        ← HomogeneousGroup.dilation_mul hr, HomogeneousGroup.dilationCLM_coords]
    rw [hcomp_eq] at hlhs
    have heq_clm := hlhs.symm.trans hrhs
    simpa [scaleH] using DFunLike.congr_fun heq_clm v
  have hae : ∀ᵐ t ∂volume, t ∈ uIcc a b →
      (∃ v, deriv (HomogeneousGroup.coords ∘ (fun s ↦ HomogeneousGroup.dilation r (γ s))) t =
        CarnotGroup.leftTransDiff (G := G)
          (HomogeneousGroup.coords (HomogeneousGroup.dilation r (γ t))) v) ∧
      horVelocity (fun s ↦ HomogeneousGroup.dilation r (γ s)) t = r • horVelocity γ t := by
    filter_upwards [(isHorizontalCurveOn_iff_horVelocity γ a b).mp hγ |>.2, hdiff_all]
      with t hhor hdiff ht
    have hcomp_eq : HomogeneousGroup.coords ∘ (fun s ↦ HomogeneousGroup.dilation r (γ s)) =
        (HomogeneousGroup.dilationCLM (G := G) r) ∘ (HomogeneousGroup.coords ∘ γ) := by
      ext s i; simp
    have hd : deriv (HomogeneousGroup.coords ∘ (fun s ↦ HomogeneousGroup.dilation r (γ s))) t =
        CarnotGroup.leftTransDiff (G := G)
          (HomogeneousGroup.coords (HomogeneousGroup.dilation r (γ t)))
          (r • horVelocity γ t) := by
      rw [hcomp_eq, ((HomogeneousGroup.dilationCLM (G := G) r).hasFDerivAt.comp_hasDerivAt t
        (hdiff ht).hasDerivAt).deriv, hhor ht, hdil_leftTrans, HomogeneousGroup.dilationCLM_coords]
    exact ⟨⟨r • horVelocity γ t, hd⟩, by rw [horVelocity_def, hd, leftTransRetract_leftTransDiff]⟩
  exact ⟨⟨hac, by filter_upwards [hae] with t ht hm using (ht hm).1⟩,
    by filter_upwards [hae] with t ht hm using (ht hm).2⟩

/-- Left-invariance of horizontal length: `horLength (g * γ ·) a b = horLength γ a b` for any
horizontal curve `γ` on `[a, b]`. -/
theorem horLength_mul_left {γ : ℝ → G} {a b : ℝ} (hγ : IsHorizontalCurveOn γ a b) (g : G) :
    horLength (fun t ↦ g * γ t) a b = horLength γ a b := by
  rw [horLength_def, horLength_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hγ.mul_left g).2] with t ht hmem
  rw [ht (uIoc_subset_uIcc hmem)]

/-- Dilation homogeneity of horizontal length:
`horLength (dilation r ∘ γ) a b = r * horLength γ a b` for `r > 0`. -/
theorem horLength_dilation {γ : ℝ → G} {a b r : ℝ} (hγ : IsHorizontalCurveOn γ a b) (hr : 0 < r) :
    horLength (fun t ↦ HomogeneousGroup.dilation r (γ t)) a b = r * horLength γ a b := by
  rw [horLength_def, horLength_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hγ.dilation hr).2] with t ht hmem
  rw [ht (uIoc_subset_uIcc hmem), norm_smul, Real.norm_of_nonneg hr.le]

/-- Nonnegativity of `horLength` when `a ≤ b`. -/
theorem horLength_nonneg (γ : ℝ → G) {a b : ℝ} (hab : a ≤ b) : 0 ≤ horLength γ a b :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _

/-- Nonnegativity of `ccDist`. -/
theorem ccDist_nonneg (p q : G) : 0 ≤ ccDist p q :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hL⟩ ↦ hL ▸ horLength_nonneg _ zero_le_one

/-- Left-invariance of the Carnot--Carathéodory distance `ccDist`:
`ccDist (r * p) (r * q) = ccDist p q`. -/
theorem ccDist_mul_left (r p q : G) : ccDist (r * p) (r * q) = ccDist p q := by
  rw [ccDist_def, ccDist_def]
  congr 1; ext L; constructor
  · rintro ⟨γ, hγ, h0, h1, rfl⟩
    refine ⟨fun t ↦ r⁻¹ * γ t, (hγ.mul_left r⁻¹).1, by dsimp; rw [h0, inv_mul_cancel_left],
      by dsimp; rw [h1, inv_mul_cancel_left], (horLength_mul_left hγ r⁻¹).symm⟩
  · rintro ⟨γ, hγ, h0, h1, rfl⟩
    refine ⟨fun t ↦ r * γ t, (hγ.mul_left r).1, by dsimp; rw [h0], by dsimp; rw [h1],
      (horLength_mul_left hγ r).symm⟩

/-- Dilation homogeneity of the Carnot--Carathéodory distance `ccDist`:
`ccDist (dilation λ p) (dilation λ q) = λ * ccDist p q` for all `p, q : G` and `λ > 0`. -/
theorem ccDist_dilation {r : ℝ} (hr : 0 < r) (p q : G) :
    ccDist (HomogeneousGroup.dilation r p) (HomogeneousGroup.dilation r q) = r * ccDist p q := by
  rw [ccDist_def, ccDist_def]
  let S₁ : Set ℝ := {L | ∃ γ : ℝ → G, IsHorizontalCurveOn γ 0 1 ∧
    γ 0 = HomogeneousGroup.dilation r p ∧ γ 1 = HomogeneousGroup.dilation r q ∧
    L = horLength γ 0 1}
  let S₂ : Set ℝ := {L | ∃ γ : ℝ → G, IsHorizontalCurveOn γ 0 1 ∧
    γ 0 = p ∧ γ 1 = q ∧ L = horLength γ 0 1}
  change sInf S₁ = r * sInf S₂
  have hbdd₁ : BddBelow S₁ := ⟨0, fun _ ⟨_, _, _, _, hL⟩ ↦ hL ▸ horLength_nonneg _ zero_le_one⟩
  have hbdd₂ : BddBelow S₂ := ⟨0, fun _ ⟨_, _, _, _, hL⟩ ↦ hL ▸ horLength_nonneg _ zero_le_one⟩
  rcases S₂.eq_empty_or_nonempty with h2e | h2ne
  · have h1e : S₁ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨γ, hγ, h0, h1, rfl⟩
      have hmem : horLength (fun t ↦ HomogeneousGroup.dilation r⁻¹ (γ t)) 0 1 ∈ S₂ :=
        ⟨fun t ↦ HomogeneousGroup.dilation r⁻¹ (γ t), (hγ.dilation (inv_pos.mpr hr)).1,
          by dsimp; rw [h0, HomogeneousGroup.dilation_inv_dilation hr],
          by dsimp; rw [h1, HomogeneousGroup.dilation_inv_dilation hr], rfl⟩
      rw [h2e] at hmem; exact hmem
    rw [h1e, h2e, Real.sInf_empty, mul_zero]
  · have h1ne : S₁.Nonempty := by
      obtain ⟨_, ⟨γ, hγ, h0, h1, rfl⟩⟩ := h2ne
      exact ⟨horLength (fun t ↦ HomogeneousGroup.dilation r (γ t)) 0 1,
        ⟨fun t ↦ HomogeneousGroup.dilation r (γ t), (hγ.dilation hr).1,
          by dsimp; rw [h0], by dsimp; rw [h1], rfl⟩⟩
    refine le_antisymm ?_ ?_
    · have hdiv : sInf S₁ / r ≤ sInf S₂ := by
        refine le_csInf h2ne fun L ⟨γ, hγ, h0, h1, hL⟩ ↦ ?_
        rw [div_le_iff₀' hr, hL, ← horLength_dilation hγ hr]
        exact csInf_le hbdd₁ ⟨fun t ↦ HomogeneousGroup.dilation r (γ t), (hγ.dilation hr).1,
          by dsimp; rw [h0], by dsimp; rw [h1], rfl⟩
      exact (div_le_iff₀' hr).mp hdiv
    · refine le_csInf h1ne fun L ⟨γ, hγ, h0, h1, hL⟩ ↦ ?_
      rw [← le_div_iff₀' hr]
      have hmem : horLength (fun t ↦ HomogeneousGroup.dilation r⁻¹ (γ t)) 0 1 ∈ S₂ :=
        ⟨fun t ↦ HomogeneousGroup.dilation r⁻¹ (γ t), (hγ.dilation (inv_pos.mpr hr)).1,
          by dsimp; rw [h0, HomogeneousGroup.dilation_inv_dilation hr],
          by dsimp; rw [h1, HomogeneousGroup.dilation_inv_dilation hr], rfl⟩
      refine (csInf_le hbdd₂ hmem).trans_eq ?_
      rw [horLength_dilation hγ (inv_pos.mpr hr), hL, div_eq_inv_mul]

end HorizontalCurves

/-! ### 3. Cassano's Homogeneous Box Norm and Bi-Lipschitz Equivalence (`\label{e-supmetric}`) -/

section BoxNorm

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Euclidean norm `|x̂_k|` of the `k`-th stratum coordinate component (`k = 1, ..., step G`) in
global coordinates `coords x`. -/
noncomputable def stratumNorm (x : G) (k : Fin (CarnotGroup.step G)) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.univ.filter
      (fun i : Fin (HomogeneousGroup.dim G) ↦
        HomogeneousGroup.weights (G := G) i = (k.val + 1 : ℝ)),
    (HomogeneousGroup.coords x i) ^ 2)

/-- Definitional unfolding of `stratumNorm`. -/
theorem stratumNorm_def (x : G) (k : Fin (CarnotGroup.step G)) :
    stratumNorm x k =
      Real.sqrt (∑ i ∈ Finset.univ.filter
        (fun i : Fin (HomogeneousGroup.dim G) ↦
          HomogeneousGroup.weights (G := G) i = (k.val + 1 : ℝ)),
        (HomogeneousGroup.coords x i) ^ 2) := rfl

/-- Cassano's **box norm** `‖x‖_Box := max_{k=1..s} λ_k |x̂_k|^{1/k}` on a Carnot group `G` for
weight parameters `lam : Fin (step G) → ℝ`. -/
noncomputable def boxNorm (lam : Fin (CarnotGroup.step G) → ℝ) (x : G) : ℝ :=
  Finset.univ.sup' ⟨⟨0, CarnotGroup.step_pos (G := G)⟩, Finset.mem_univ _⟩
    fun k ↦ lam k * (stratumNorm x k) ^ (1 / (k.val + 1 : ℝ))

/-- Definitional unfolding of `boxNorm`. -/
theorem boxNorm_def (lam : Fin (CarnotGroup.step G) → ℝ) (x : G) :
    boxNorm lam x =
      Finset.univ.sup' ⟨⟨0, CarnotGroup.step_pos (G := G)⟩, Finset.mem_univ _⟩
        (fun k ↦ lam k * (stratumNorm x k) ^ (1 / (k.val + 1 : ℝ))) := rfl

/-- Left-invariant **box distance** `d_Box(x, y) := ‖y⁻¹ * x‖_Box`. -/
noncomputable def boxDist (lam : Fin (CarnotGroup.step G) → ℝ) (x y : G) : ℝ :=
  boxNorm lam (y⁻¹ * x)

/-- Definitional unfolding of `boxDist`. -/
theorem boxDist_def (lam : Fin (CarnotGroup.step G) → ℝ) (x y : G) :
    boxDist lam x y = boxNorm lam (y⁻¹ * x) := rfl

/-- Left-invariance of `boxDist`: `boxDist lam (g * x) (g * y) = boxDist lam x y`. -/
@[simp]
theorem boxDist_mul_left (lam : Fin (CarnotGroup.step G) → ℝ) (g x y : G) :
    boxDist lam (g * x) (g * y) = boxDist lam x y := by
  rw [boxDist_def, boxDist_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Nonnegativity of `stratumNorm`. -/
theorem stratumNorm_nonneg (x : G) (k : Fin (CarnotGroup.step G)) : 0 ≤ stratumNorm x k :=
  Real.sqrt_nonneg _

@[simp]
theorem stratumNorm_one (k : Fin (CarnotGroup.step G)) : stratumNorm (1 : G) k = 0 := by
  simp [stratumNorm_def]

/-- Scaling of `stratumNorm` under nonnegative Carnot dilations:
`stratumNorm (dilation r x) k = r ^ (k + 1) * stratumNorm x k`. -/
theorem stratumNorm_dilation {r : ℝ} (hr : 0 ≤ r) (x : G) (k : Fin (CarnotGroup.step G)) :
    stratumNorm (HomogeneousGroup.dilation r x) k = r ^ (k.val + 1) * stratumNorm x k := by
  rw [stratumNorm_def, stratumNorm_def, ← Real.sqrt_sq (pow_nonneg hr _),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hw := (Finset.mem_filter.mp hi).2
  have hcast : (k.val + 1 : ℝ) = ((k.val + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [HomogeneousGroup.coords_dilation, hw, hcast, Real.rpow_natCast]
  ring

/-- Degree-one homogeneity of `boxNorm` under nonnegative Carnot dilations. -/
theorem boxNorm_dilation (lam : Fin (CarnotGroup.step G) → ℝ) {r : ℝ} (hr : 0 ≤ r) (x : G) :
    boxNorm lam (HomogeneousGroup.dilation r x) = r * boxNorm lam x := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [HomogeneousGroup.dilation_zero, zero_mul, boxNorm_def]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
    · rw [stratumNorm_one, Real.zero_rpow (by positivity), mul_zero]
    · obtain ⟨k₀, hk₀⟩ : ∃ k : Fin (CarnotGroup.step G), k ∈ Finset.univ :=
        ⟨⟨0, CarnotGroup.step_pos (G := G)⟩, Finset.mem_univ _⟩
      have hle := Finset.le_sup' (fun k : Fin (CarnotGroup.step G) ↦
        lam k * (stratumNorm (1 : G) k) ^ (1 / (k.val + 1 : ℝ))) hk₀
      have hk0 : (1 / (k₀.val + 1 : ℝ)) ≠ 0 := by positivity
      rw [stratumNorm_one, Real.zero_rpow hk0, mul_zero] at hle
      exact hle
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [boxNorm_def, boxNorm_def]
    have hterm : ∀ k : Fin (CarnotGroup.step G),
        lam k * (stratumNorm (HomogeneousGroup.dilation r x) k) ^ (1 / (k.val + 1 : ℝ)) =
          r * (lam k * (stratumNorm x k) ^ (1 / (k.val + 1 : ℝ))) := fun k ↦ by
      have hk_pos : (0 : ℝ) < k.val + 1 := by positivity
      have hcast : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; rfl
      rw [stratumNorm_dilation hr x k,
        Real.mul_rpow (pow_nonneg hr _) (stratumNorm_nonneg x k),
        ← Real.rpow_natCast r (k.val + 1), ← Real.rpow_mul hr, hcast,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      ring
    simp_rw [hterm]
    exact (Finset.apply_sup'_eq_sup'_comp _ (fun a : ℝ ↦ r * a)
      fun a b ↦ mul_max_of_nonneg a b hr).symm

/-- Continuity of `boxNorm lam : G → ℝ`. -/
theorem continuous_boxNorm (lam : Fin (CarnotGroup.step G) → ℝ) : Continuous (boxNorm lam) := by
  unfold boxNorm
  refine Continuous.finset_sup'_apply _ fun k _ ↦ continuous_const.mul ?_
  refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by positivity)
  unfold stratumNorm
  refine Real.continuous_sqrt.comp ?_
  have hsum : ∀ (S : Finset (Fin (HomogeneousGroup.dim G))),
      Continuous (fun x : G ↦ ∑ i ∈ S, (HomogeneousGroup.coords x i) ^ 2) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a S ha ih =>
      have hfn : (fun x : G ↦ ∑ i ∈ insert a S, (HomogeneousGroup.coords x i) ^ 2) =
          fun x : G ↦ (HomogeneousGroup.coords x a) ^ 2 +
            ∑ i ∈ S, (HomogeneousGroup.coords x i) ^ 2 := by
        ext x; exact Finset.sum_insert ha
      rw [hfn]
      exact (((continuous_apply a).comp HomogeneousGroup.coords.continuous).pow 2).add ih
  exact hsum _

/-- Definiteness of `boxNorm` for strictly positive weights `lam > 0`. -/
theorem boxNorm_pos_iff {lam : Fin (CarnotGroup.step G) → ℝ}
    (hlam : ∀ k, 0 < lam k) {x : G} :
    0 < boxNorm lam x ↔ x ≠ 1 := by
  constructor
  · rintro hpos rfl
    rw [boxNorm_def] at hpos
    have hle : Finset.univ.sup' ⟨⟨0, CarnotGroup.step_pos (G := G)⟩, Finset.mem_univ _⟩
        (fun k : Fin (CarnotGroup.step G) ↦
          lam k * (stratumNorm (1 : G) k) ^ (1 / (k.val + 1 : ℝ))) ≤ 0 :=
      Finset.sup'_le _ _ fun k _ ↦ by
        rw [stratumNorm_one, Real.zero_rpow (by positivity), mul_zero]
    linarith
  · intro hx
    have hne0 : HomogeneousGroup.coords x ≠ 0 := HomogeneousGroup.coords_eq_zero_iff.not.mpr hx
    obtain ⟨i, hi⟩ : ∃ i, HomogeneousGroup.coords x i ≠ 0 := Function.ne_iff.mp hne0
    obtain ⟨m, hm1, hms, hwm⟩ := CarnotGroup.weights_mem_Icc (G := G) i
    let k : Fin (CarnotGroup.step G) := ⟨m - 1, by omega⟩
    have hwk : HomogeneousGroup.weights (G := G) i = (k.val + 1 : ℝ) := by
      rw [hwm]; dsimp [k]; exact_mod_cast (Nat.sub_add_cancel hm1).symm
    have hsn_pos : 0 < stratumNorm x k := by
      rw [stratumNorm_def, Real.sqrt_pos]
      refine lt_of_lt_of_le (sq_pos_of_ne_zero hi) ?_
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwk⟩)
    exact lt_of_lt_of_le
      (mul_pos (hlam k) (Real.rpow_pos_of_pos hsn_pos _))
      (Finset.le_sup' (fun k' : Fin (CarnotGroup.step G) ↦
        lam k' * (stratumNorm x k') ^ (1 / (k'.val + 1 : ℝ))) (Finset.mem_univ k))

/-- For any positive weight vector `lam : Fin (step G) → ℝ`, `boxDist lam` is globally bi-Lipschitz
equivalent to the Carnot metric `dist` on `G`: there exists `C > 0` independent of `x` and `y` such
that `C⁻¹ * dist x y ≤ boxDist lam x y ≤ C * dist x y` for all `x, y : G`. -/
theorem exists_biLipschitz_boxDist {lam : Fin (CarnotGroup.step G) → ℝ}
    (hlam : ∀ k, 0 < lam k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : G,
      C⁻¹ * dist x y ≤ boxDist lam x y ∧ boxDist lam x y ≤ C * dist x y := by
  let S : Set G := sphere (1 : G) 1
  have hS_comp : IsCompact S := isCompact_sphere 1 1
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
    obtain ⟨u, hu⟩ := CarnotGroup.exists_homNorm_eq (G := G) zero_le_one
    exact ⟨u, by rwa [mem_sphere, CarnotGroup.dist_one_right]⟩
  obtain ⟨xmin, hxmin_S, hxmin⟩ :=
    hS_comp.exists_isMinOn ⟨x₀, hx₀⟩ (continuous_boxNorm lam).continuousOn
  obtain ⟨xmax, hxmax_S, hxmax⟩ :=
    hS_comp.exists_isMaxOn ⟨x₀, hx₀⟩ (continuous_boxNorm lam).continuousOn
  have hxmin_ne : xmin ≠ 1 := by
    intro h1; rw [mem_sphere, h1, dist_self] at hxmin_S; norm_num at hxmin_S
  have hc₁ : 0 < boxNorm lam xmin := (boxNorm_pos_iff hlam).mpr hxmin_ne
  have hc₂ : 0 < boxNorm lam xmax := hc₁.trans_le (hxmin hxmax_S)
  let C : ℝ := max (boxNorm lam xmin)⁻¹ (boxNorm lam xmax)
  have hC_pos : 0 < C := lt_of_lt_of_le hc₂ (le_max_right _ _)
  refine ⟨C, hC_pos, fun x y ↦ ?_⟩
  rw [boxDist_def, dist_comm, CarnotGroup.dist_eq_homNorm y x]
  let z := y⁻¹ * x
  by_cases hz : z = 1
  · have hb0 : boxNorm lam 1 = 0 := by
      have h := boxNorm_dilation lam (le_refl 0) (1 : G)
      simpa using h
    change C⁻¹ * CarnotGroup.homNorm z ≤ boxNorm lam z ∧
      boxNorm lam z ≤ C * CarnotGroup.homNorm z
    rw [hz, CarnotGroup.homNorm_one, hb0, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · let r := CarnotGroup.homNorm z
    have hr_pos : 0 < r := CarnotGroup.homNorm_pos_iff.mpr hz
    have hz_S : HomogeneousGroup.dilation r⁻¹ z ∈ S := by
      rw [mem_sphere, CarnotGroup.dist_one_right,
        CarnotGroup.homNorm_dilation (inv_pos.mpr hr_pos).le, inv_mul_cancel₀ hr_pos.ne']
    have hlo : boxNorm lam xmin ≤ boxNorm lam (HomogeneousGroup.dilation r⁻¹ z) := hxmin hz_S
    have hhi : boxNorm lam (HomogeneousGroup.dilation r⁻¹ z) ≤ boxNorm lam xmax := hxmax hz_S
    rw [boxNorm_dilation lam (inv_pos.mpr hr_pos).le] at hlo hhi
    have hlo' : boxNorm lam xmin * r ≤ boxNorm lam z := (le_inv_mul_iff₀' hr_pos).mp hlo
    have hhi' : boxNorm lam z ≤ boxNorm lam xmax * r := (inv_mul_le_iff₀' hr_pos).mp hhi
    have hC_inv_le : C⁻¹ ≤ boxNorm lam xmin := by
      rw [inv_le_comm₀ hC_pos hc₁]; exact le_max_left _ _
    exact ⟨(mul_le_mul_of_nonneg_right hC_inv_le hr_pos.le).trans hlo',
      hhi'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr_pos.le)⟩

end BoxNorm

end Papers.arxiv_2505_14678
