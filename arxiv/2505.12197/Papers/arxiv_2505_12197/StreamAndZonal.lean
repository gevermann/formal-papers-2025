module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Marco Marin, Emeric Roulley,
   "Filamentation near monotone zonal vortex caps", arXiv:2505.12197,
   https://arxiv.org/abs/2505.12197. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_12197/README.md.
-/

public import Papers.arxiv_2505_12197.Basic

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Stream Function Identities and Zonal Vortex Cap Profiles

Proofs of the barotropic stream-function identities (`Lemma \ref{lem around barotropic model}`)
and the explicit angular-velocity derivative formula and regularity for zonal vortex caps
(`Lemma \ref{lem zonal}`, `Remark \ref{remark differentiability}`).

## Main declarations

* `Papers.arxiv_2505_12197.streamFunction_coordThree`: exact evaluation
  `G[x₃](x) = -(1 / 2) x₃` from the spherical Green kernel (`\eqref{Gx3}`).
* `Papers.arxiv_2505_12197.streamFunction_vorticity_eq`,
  `Papers.arxiv_2505_12197.sphereLaplacianChart_streamFunction_absVorticity`:
  decomposition `G[ω](x) = G[ζ](x) - γ x₃` (`\eqref{Gomg-Gzeta}`) and `Δ G[ζ] = ζ`
  (`\eqref{delta Gz}`) (`Lemma \ref{lem around barotropic model}`).
* `Papers.arxiv_2505_12197.zonalFlux`, `Papers.arxiv_2505_12197.zonalStreamDeriv`,
  `Papers.arxiv_2505_12197.deriv_zonal_stream_eq`: explicit formula for `∂_θ G[ζ_⋆](θ)`
  (`Lemma \ref{lem zonal}`, `\eqref{deriv Gzetastar}`).
* `Papers.arxiv_2505_12197.continuousOn_zonalStreamDeriv`,
  `Papers.arxiv_2505_12197.differentiableAt_zonalStreamDeriv_of_mem_Ioo`,
  `Papers.arxiv_2505_12197.exists_lipschitzOnWith_zonalStreamDeriv`: continuity on `(0, π)`,
  differentiability off partition nodes (`Remark \ref{remark differentiability}`), and uniform
  Lipschitz bound on compact subintervals `[θ_min, θ_max] ⊂ (0, π)`.

## Source correspondence

* `main.tex` (`arXiv:2505.12197`):
  - Section 2.1: Lemma 2.1 (`\label{lem around barotropic model}`, `\eqref{Gomg-Gzeta}`,
    `\eqref{delta Gz}`, `\eqref{Gx3}`), Lemma 2.2 (`\label{lem zonal}`, `\eqref{deriv Gzetastar}`),
    and Remark 2.1.

## Formalization Notes

See `Papers/arxiv_2505_12197/README.md` (`## Formalization Notes`) for the `μ ≠ 0` domain
restriction in Theorem 1.1, Lemma 3.1, and Proposition 3.3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2505_12197

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology InnerProductSpace

/-! ### 1. Orthogonal Frame Construction and Green Kernel Evaluation on `x₃` -/

lemma unitSphere2_coord_sq_sum (x : UnitSphere2) :
    ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := by
  have hx := x.2
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three] at hx
  simp only [Real.norm_eq_abs, sq_abs] at hx
  have hsq := Real.sq_sqrt (by positivity :
    0 ≤ ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 3)) 2) ^ 2)
  rw [hx, one_pow] at hsq
  exact hsq.symm

lemma eucl3_inner (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

private lemma abs_coordThree_le_one_of_norm_eq_one {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    ‖v 2‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at hv
  simp only [Real.norm_eq_abs, sq_abs] at hv ⊢
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := Real.sq_sqrt (by positivity : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
    rw [hv, one_pow] at h
    exact h.symm
  have hv2_sq : v 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [sq_nonneg (|v 2| - 1), sq_abs (v 2)]

/-- Explicit orthogonal rotation of `ℝ³` mapping the north pole `(0, 0, 1)` to `(x₀, x₁, x₂)`
with equatorial radius `r = √(x₀² + x₁²) > 0`. -/
def rotNorthToAux (x0 x1 x2 r : ℝ) (hr_pos : 0 < r)
    (hr_sq : r ^ 2 = x0 ^ 2 + x1 ^ 2) (hnorm : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y ↦ WithLp.toLp 2 ![
        (-x1 / r) * y 0 + (x0 * x2 / r) * y 1 + x0 * y 2,
        (x0 / r) * y 0 + (x1 * x2 / r) * y 1 + x1 * y 2,
        (-r) * y 1 + x2 * y 2]
      map_add' := fun y z ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  have hinner : ∀ y z : EuclideanSpace ℝ (Fin 3), ⟪f y, f z⟫_ℝ = ⟪y, z⟫_ℝ := by
    intro y z
    rw [eucl3_inner, eucl3_inner]
    change ((-x1 / r) * y 0 + (x0 * x2 / r) * y 1 + x0 * y 2) *
          ((-x1 / r) * z 0 + (x0 * x2 / r) * z 1 + x0 * z 2) +
        ((x0 / r) * y 0 + (x1 * x2 / r) * y 1 + x1 * y 2) *
          ((x0 / r) * z 0 + (x1 * x2 / r) * z 1 + x1 * z 2) +
        ((-r) * y 1 + x2 * y 2) * ((-r) * z 1 + x2 * z 2) =
      y 0 * z 0 + y 1 * z 1 + y 2 * z 2
    have hr_ne : r ≠ 0 := hr_pos.ne'
    field_simp [hr_ne]
    have hx2_sq : x2 ^ 2 = 1 - (x0 ^ 2 + x1 ^ 2) := by linarith [hnorm]
    have h1 : x0 ^ 2 + x1 ^ 2 = r ^ 2 := hr_sq.symm
    have hr2x2 : r ^ 2 + x2 ^ 2 = 1 := by linarith [hnorm, h1]
    calc
      (-(x1 * y 0) + x0 * x2 * y 1 + r * x0 * y 2) *
          (-(x1 * z 0) + x0 * x2 * z 1 + r * x0 * z 2) +
        (y 0 * x0 + x1 * x2 * y 1 + x1 * r * y 2) *
          (x0 * z 0 + x1 * x2 * z 1 + x1 * r * z 2) +
        r ^ 2 * (-(r * y 1) + x2 * y 2) * (-(r * z 1) + x2 * z 2)
        = (x0 ^ 2 + x1 ^ 2) * y 0 * z 0 +
          ((x0 ^ 2 + x1 ^ 2) * x2 ^ 2 + r ^ 4) * y 1 * z 1 +
          r ^ 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) * y 2 * z 2 +
          r * x2 * (x0 ^ 2 + x1 ^ 2 - r ^ 2) * (y 1 * z 2 + y 2 * z 1) := by ring
      _ = r ^ 2 * y 0 * z 0 + r ^ 2 * x2 ^ 2 * y 1 * z 1 + r ^ 2 * y 2 * z 2 +
          r ^ 4 * y 1 * z 1 := by
          rw [h1, hr2x2]
          ring
      _ = r ^ 2 * (y 0 * z 0 + y 1 * z 1 + y 2 * z 2) := by
          rw [hx2_sq, h1]
          ring
  (f.isometryOfInner hinner).toLinearIsometryEquiv rfl

lemma rotNorthToAux_northPole (x0 x1 x2 r : ℝ) (hr_pos : 0 < r)
    (hr_sq : r ^ 2 = x0 ^ 2 + x1 ^ 2) (hnorm : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) :
    rotNorthToAux x0 x1 x2 r hr_pos hr_sq hnorm (northPole : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![x0, x1, x2] := by
  ext i
  dsimp only [rotNorthToAux, LinearIsometry.coe_toLinearIsometryEquiv]
  rw [LinearMap.coe_isometryOfInner]
  fin_cases i <;> simp

/-- Explicit orthogonal transformation of `ℝ³` mapping `northPole = (0, 0, 1)` to a given
unit vector `x : UnitSphere2`. -/
def rotNorthTo (x : UnitSphere2) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  classical
  let x0 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 0
  let x1 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 1
  let x2 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 2
  have hnorm : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1 := unitSphere2_coord_sq_sum x
  by_cases hr0 : x0 ^ 2 + x1 ^ 2 = 0
  · by_cases hx2 : x2 = 1
    · exact LinearIsometryEquiv.refl ℝ _
    · exact LinearIsometryEquiv.neg ℝ
  · let r : ℝ := Real.sqrt (x0 ^ 2 + x1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hr0))
    have hr_sq : r ^ 2 = x0 ^ 2 + x1 ^ 2 := Real.sq_sqrt (by positivity)
    exact rotNorthToAux x0 x1 x2 r hr_pos hr_sq hnorm

theorem rotNorthTo_northPole (x : UnitSphere2) :
    (rotNorthTo x) (northPole : EuclideanSpace ℝ (Fin 3)) = x := by
  classical
  dsimp only [rotNorthTo]
  set x0 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 0
  set x1 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 1
  set x2 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 2
  have hnorm : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1 := unitSphere2_coord_sq_sum x
  split_ifs with hr0 hx2
  · have hx0 : x0 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1]
    have hx1 : x1 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1]
    ext i; fin_cases i <;> simp [x0, x1, hx0, hx1, hx2]
  · have hx0 : x0 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1]
    have hx1 : x1 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1]
    have hx2' : x2 = -1 := by
      have : x2 ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp this with h1 | h2
      · exact absurd h1 hx2
      · exact h2
    ext i; fin_cases i <;> simp [x0, x1, x2, hx0, hx1, hx2']
  · rw [rotNorthToAux_northPole]
    ext i; fin_cases i <;> rfl

/-- Equator reflection `(y₀, y₁, y₂) ↦ (-y₀, -y₁, y₂)` preserving `northPole` and
`sphereSurfaceMeasure`. -/
def reflXY : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y ↦ WithLp.toLp 2 ![-y 0, -y 1, y 2]
      map_add' := fun y z ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp }
  have hinner : ∀ y z : EuclideanSpace ℝ (Fin 3), ⟪f y, f z⟫_ℝ = ⟪y, z⟫_ℝ := by
    intro y z
    rw [eucl3_inner, eucl3_inner]
    change (-y 0) * (-z 0) + (-y 1) * (-z 1) + y 2 * z 2 = y 0 * z 0 + y 1 * z 1 + y 2 * z 2
    ring
  (f.isometryOfInner hinner).toLinearIsometryEquiv rfl

theorem reflXY_apply (y : EuclideanSpace ℝ (Fin 3)) :
    reflXY y = WithLp.toLp 2 ![-y 0, -y 1, y 2] := by
  ext i; fin_cases i <;> rfl

/-- Exact chordal-distance identity `‖N - y‖² = 2 (1 - y₃)` on `UnitSphere2`. -/
theorem norm_northPole_sub_sq (y : UnitSphere2) :
    ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      2 * (1 - (y : EuclideanSpace ℝ (Fin 3)) 2) := by
  have hy_sq := unitSphere2_coord_sq_sum y
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hn0 : (northPole : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
  have hn1 : (northPole : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
  have hn2 : (northPole : EuclideanSpace ℝ (Fin 3)) 2 = 1 := rfl
  rw [hn0, hn1, hn2]
  linarith

private lemma hasDerivAt_zLogAntideriv {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun t : ℝ ↦ -((1 - t ^ 2) / 2) * Real.log (1 - t) - (1 + t) ^ 2 / 4)
      (z * Real.log (1 - z)) z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 - z)⁻¹) z := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    simpa [div_eq_mul_inv] using hsub.log h1z
  have hpoly : HasDerivAt (fun t : ℝ ↦ -((1 - t ^ 2) / 2)) z z := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * z)) z := hsq.const_sub 1
    exact ((h1.div_const 2).neg).congr_deriv (by ring)
  have hquad : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2 / 4) ((1 + z) / 2) z := by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 z := by
      simpa using (hasDerivAt_id z).const_add 1
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) ((2 : ℕ) * (1 + z) ^ (2 - 1) * 1) z :=
      (hasDerivAt_pow 2 (1 + z)).comp z hadd
    exact (hpow.div_const 4).congr_deriv (by norm_num; ring)
  refine ((hpoly.mul hlog).sub hquad).congr_deriv ?_
  have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  rw [hfac]
  field_simp [h1z]
  ring

private lemma intervalIntegral_log_one_sub :
    IntervalIntegrable (fun z : ℝ ↦ Real.log (1 - z)) volume (-1) 1 := by
  have hcomp := (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 2)).comp_sub_left 1
  have h1 : (1 : ℝ) - 0 = 1 := by norm_num
  have h2 : (1 : ℝ) - 2 = -1 := by norm_num
  rw [h1, h2] at hcomp
  exact hcomp.symm

private lemma intervalIntegral_mul_log_one_sub_integrable :
    IntervalIntegrable (fun z : ℝ ↦ z * Real.log (1 - z)) volume (-1) 1 := by
  have hml : IntervalIntegrable (fun z : ℝ ↦ (1 - z) * Real.log (1 - z)) volume (-1) 1 := by
    refine Continuous.intervalIntegrable ?_ (-1) 1
    exact Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hsub := intervalIntegral_log_one_sub.sub hml
  refine hsub.congr fun z _ ↦ ?_
  ring

private lemma intervalIntegral_mul_log_one_sub :
    ∫ z in (-1 : ℝ)..1, z * Real.log (1 - z) = -1 := by
  let F : ℝ → ℝ := fun t ↦ -((1 - t ^ 2) / 2) * Real.log (1 - t) - (1 + t) ^ 2 / 4
  have hcont : ContinuousOn F (Icc (-1) 1) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ -((1 + t) / 2) * ((1 - t) * Real.log (1 - t)) -
        (1 + t) ^ 2 / 4) (Icc (-1) 1) := by
      refine Continuous.continuousOn ?_
      have hml : Continuous (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      fun_prop
    refine h1.congr fun t _ ↦ ?_
    dsimp only [F]
    ring
  have hderiv : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (z * Real.log (1 - z)) z :=
    fun z hz ↦ hasDerivAt_zLogAntideriv hz.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv
    intervalIntegral_mul_log_one_sub_integrable]
  dsimp only [F]
  norm_num

private noncomputable def greenNorthPoleProfile (z : ℝ) : ℝ :=
  if z = 1 then -Real.log 2 / (4 * Real.pi)
  else (1 / (4 * Real.pi)) * Real.log (1 - z) - Real.log 2 / (2 * Real.pi)

private lemma greenKernel_northPole_eq_zonal (y : UnitSphere2) :
    greenKernel northPole y = greenNorthPoleProfile ((y : EuclideanSpace ℝ (Fin 3)) 2) := by
  rw [greenKernel_def]
  dsimp only [greenNorthPoleProfile]
  have hdist_sq := norm_northPole_sub_sq y
  set z : ℝ := (y : EuclideanSpace ℝ (Fin 3)) 2
  by_cases hz1 : z = 1
  · have hnorm0 :
        ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ = 0 := by
      rw [← sq_eq_zero_iff, hdist_sq, hz1]
      ring
    rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hz1 nh), hnorm0]
    simp only [zero_div, Real.log_zero, mul_zero, zero_sub]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz1)]
    have hz_lt : z < 1 := by
      have hsq := unitSphere2_coord_sq_sum y
      have hz_sq : z ^ 2 ≤ 1 := by
        dsimp only [z]
        nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 0),
          sq_nonneg ((y : EuclideanSpace ℝ (Fin 3)) 1)]
      have hz_le : z ≤ 1 := by nlinarith [sq_nonneg (z - 1)]
      exact lt_of_le_of_ne hz_le hz1
    have h1z_pos : 0 < 1 - z := sub_pos.mpr hz_lt
    have hlog_eq :
        2 * Real.log (‖(northPole : EuclideanSpace ℝ (Fin 3)) -
          (y : EuclideanSpace ℝ (Fin 3))‖ / 2) =
        Real.log (1 - z) - Real.log 2 := by
      have h2pow :
          (2 : ℝ) * Real.log (‖(northPole : EuclideanSpace ℝ (Fin 3)) -
            (y : EuclideanSpace ℝ (Fin 3))‖ / 2) =
          Real.log ((‖(northPole : EuclideanSpace ℝ (Fin 3)) -
            (y : EuclideanSpace ℝ (Fin 3))‖ / 2) ^ 2) := by
        rw [Real.log_pow]
        norm_num
      rw [h2pow, div_pow, hdist_sq]
      have h21 : 2 * (1 - z) / 2 ^ 2 = (1 - z) / 2 := by ring
      rw [h21, Real.log_div h1z_pos.ne' two_ne_zero]
    calc
      (1 / (2 * Real.pi)) *
          Real.log (‖(northPole : EuclideanSpace ℝ (Fin 3)) -
            (y : EuclideanSpace ℝ (Fin 3))‖ / 2) -
          Real.log 2 / (4 * Real.pi)
        = (1 / (4 * Real.pi)) *
            (2 * Real.log (‖(northPole : EuclideanSpace ℝ (Fin 3)) -
              (y : EuclideanSpace ℝ (Fin 3))‖ / 2)) -
            Real.log 2 / (4 * Real.pi) := by ring
      _ = (1 / (4 * Real.pi)) * (Real.log (1 - z) - Real.log 2) -
            Real.log 2 / (4 * Real.pi) := by rw [hlog_eq]
      _ = (1 / (4 * Real.pi)) * Real.log (1 - z) - Real.log 2 / (2 * Real.pi) := by ring

private lemma measurable_greenNorthPoleProfile : Measurable greenNorthPoleProfile :=
  Measurable.ite (measurableSet_singleton 1) measurable_const (by fun_prop)

/-- Exact Green kernel evaluation `G[x₃](N) = -1 / 2` at the North Pole. -/
theorem streamFunction_coordThree_northPole :
    streamFunction (fun y ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) northPole = -(1 / 2 : ℝ) := by
  rw [streamFunction_def]
  let g : ℝ → ℝ := fun z ↦ greenNorthPoleProfile z * z
  have hg_meas : Measurable g := measurable_greenNorthPoleProfile.mul measurable_id
  have hcongr :
      (fun y : UnitSphere2 ↦ greenKernel northPole y * (y : EuclideanSpace ℝ (Fin 3)) 2) =
      (fun y : UnitSphere2 ↦ g ((y : EuclideanSpace ℝ (Fin 3)) 2)) := by
    ext y
    rw [greenKernel_northPole_eq_zonal y]
  rw [hcongr, integral_zonal_coordThree hg_meas]
  have hae : ∀ᵐ z ∂volume, z ∈ uIoc (-1 : ℝ) 1 →
      g z = (1 / (4 * Real.pi)) * (z * Real.log (1 - z)) -
        (Real.log 2 / (2 * Real.pi)) * z := by
    have hne1 : ∀ᵐ z ∂volume, z ≠ (1 : ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))
    filter_upwards [hne1] with z hz _
    dsimp only [g, greenNorthPoleProfile]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
    ring
  rw [intervalIntegral.integral_congr_ae hae]
  have hint1 : IntervalIntegrable (fun z : ℝ ↦ (1 / (4 * Real.pi)) * (z * Real.log (1 - z)))
      volume (-1) 1 :=
    intervalIntegral_mul_log_one_sub_integrable.const_mul _
  have hint2 : IntervalIntegrable (fun z : ℝ ↦ (Real.log 2 / (2 * Real.pi)) * z)
      volume (-1) 1 :=
    (intervalIntegral.intervalIntegrable_id).const_mul _
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_mul_log_one_sub]
  have hid : ∫ z in (-1 : ℝ)..1, z = 0 := by norm_num
  rw [hid]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne]
  ring

private lemma greenKernel_integrable_northPole :
    Integrable (fun y : UnitSphere2 ↦ greenKernel northPole y) sphereSurfaceMeasure := by
  have hcongr :
      (fun y : UnitSphere2 ↦ greenKernel northPole y) =
      (fun y : UnitSphere2 ↦ greenNorthPoleProfile ((y : EuclideanSpace ℝ (Fin 3)) 2)) := by
    ext y
    exact greenKernel_northPole_eq_zonal y
  rw [hcongr]
  have hint0 :
      IntervalIntegrable
        (fun z : ℝ ↦ (1 / (4 * Real.pi)) * Real.log (1 - z) - Real.log 2 / (2 * Real.pi))
        volume (-1) 1 :=
    (intervalIntegral_log_one_sub.const_mul _).sub intervalIntegrable_const
  have hae :
      (fun z : ℝ ↦ (1 / (4 * Real.pi)) * Real.log (1 - z) - Real.log 2 / (2 * Real.pi)) =ᵐ[
        volume] greenNorthPoleProfile := by
    have hne1 : ∀ᵐ z ∂volume, z ≠ (1 : ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))
    filter_upwards [hne1] with z hz
    dsimp only [greenNorthPoleProfile]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
  have hint_g : IntervalIntegrable greenNorthPoleProfile volume (-1) 1 :=
    ⟨hint0.1.congr_fun_ae hae.restrict, hint0.2.congr_fun_ae hae.restrict⟩
  exact integrable_zonal_coordThree measurable_greenNorthPoleProfile hint_g

private def sphereIsometryMeasurableEquiv
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    UnitSphere2 ≃ᵐ UnitSphere2 where
  toFun := Subtype.map R fun y hy ↦ by simpa using hy
  invFun := Subtype.map R.symm fun y hy ↦ by simpa using hy
  left_inv y := Subtype.ext (R.symm_apply_apply y.1)
  right_inv y := Subtype.ext (R.apply_symm_apply y.1)
  measurable_toFun := (R.continuous.subtype_map fun y hy ↦ by simpa using hy).measurable
  measurable_invFun := (R.symm.continuous.subtype_map fun y hy ↦ by simpa using hy).measurable

/-- Integrability of `y ↦ greenKernel x y` on `UnitSphere2` for every `x : UnitSphere2`. -/
theorem integrable_greenKernel (x : UnitSphere2) :
    Integrable (fun y : UnitSphere2 ↦ greenKernel x y) sphereSurfaceMeasure := by
  let R := rotNorthTo x
  let eR := sphereIsometryMeasurableEquiv R
  have hmp : MeasurePreserving eR sphereSurfaceMeasure sphereSurfaceMeasure :=
    linearIsometryEquiv_measurePreserving R
  have hcomp :
      (fun y : UnitSphere2 ↦ greenKernel northPole y) =
      (fun y : UnitSphere2 ↦ greenKernel x (eR y)) := by
    ext y
    simp only [greenKernel_def, eR, sphereIsometryMeasurableEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, Subtype.map]
    congr 2
    have hnp : (R (northPole : EuclideanSpace ℝ (Fin 3))) = x := rotNorthTo_northPole x
    rw [← hnp, ← map_sub, R.norm_map]
  have h0 := greenKernel_integrable_northPole
  rw [hcomp] at h0
  exact (hmp.integrable_comp_emb eR.measurableEmbedding).mp h0

/-- Exact Green kernel evaluation `G[x₃](x) = -(1 / 2) x₃` on `UnitSphere2`
(`Lemma \ref{lem around barotropic model}`(i), `\eqref{Gx3}`). -/
theorem streamFunction_coordThree (x : UnitSphere2) :
    streamFunction (fun y ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) x =
      -(1 / 2 : ℝ) * (x : EuclideanSpace ℝ (Fin 3)) 2 := by
  let R := rotNorthTo x
  let eR := sphereIsometryMeasurableEquiv R
  have hmpR : MeasurePreserving eR sphereSurfaceMeasure sphereSurfaceMeasure :=
    linearIsometryEquiv_measurePreserving R
  have h1 :
      streamFunction (fun y ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) x =
      ∫ y : UnitSphere2, greenKernel northPole y * ((R y : EuclideanSpace ℝ (Fin 3)) 2)
        ∂sphereSurfaceMeasure := by
    rw [streamFunction_def, ← hmpR.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hnp : (R (northPole : EuclideanSpace ℝ (Fin 3))) = x := rotNorthTo_northPole x
    simp only [greenKernel_def, eR, sphereIsometryMeasurableEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, Subtype.map]
    rw [← hnp, ← map_sub, R.norm_map]
  let eJ := sphereIsometryMeasurableEquiv reflXY
  have hmpJ : MeasurePreserving eJ sphereSurfaceMeasure sphereSurfaceMeasure :=
    linearIsometryEquiv_measurePreserving reflXY
  have h2 :
      (∫ y : UnitSphere2, greenKernel northPole y * ((R y : EuclideanSpace ℝ (Fin 3)) 2)
        ∂sphereSurfaceMeasure) =
      ∫ y : UnitSphere2, greenKernel northPole y * ((R (reflXY y) : EuclideanSpace ℝ (Fin 3)) 2)
        ∂sphereSurfaceMeasure := by
    conv_lhs => rw [← hmpJ.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hJnp : reflXY (northPole : EuclideanSpace ℝ (Fin 3)) = northPole := by
      ext i; fin_cases i <;> simp [reflXY_apply]
    simp only [greenKernel_def, eJ, sphereIsometryMeasurableEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, Subtype.map]
    rw [← hJnp, ← map_sub reflXY, reflXY.norm_map, hJnp]
  have hsum_coord : ∀ y : EuclideanSpace ℝ (Fin 3),
      (R y) 2 + (R (reflXY y)) 2 =
      2 * (x : EuclideanSpace ℝ (Fin 3)) 2 * y 2 := by
    intro y
    have hy_decomp : y + reflXY y = (2 * y 2) • (northPole : EuclideanSpace ℝ (Fin 3)) := by
      ext i; fin_cases i <;> simp [reflXY_apply, two_mul]
    calc
      (R y) 2 + (R (reflXY y)) 2 = (R (y + reflXY y)) 2 := by rw [map_add]; rfl
      _ = ((2 * y 2) • R (northPole : EuclideanSpace ℝ (Fin 3))) 2 := by
          rw [hy_decomp, map_smul]
      _ = 2 * (x : EuclideanSpace ℝ (Fin 3)) 2 * y 2 := by
          rw [rotNorthTo_northPole x]
          simp only [PiLp.smul_apply, smul_eq_mul]
          ring
  have hint_a :
      Integrable
        (fun y : UnitSphere2 ↦ greenKernel northPole y * ((R y : EuclideanSpace ℝ (Fin 3)) 2))
        sphereSurfaceMeasure := by
    have h0 := (integrable_greenKernel northPole).bdd_mul
      (c := (1 : ℝ)) (f := fun y : UnitSphere2 ↦ (R (y : EuclideanSpace ℝ (Fin 3))) 2)
      (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
    · simpa [mul_comm] using h0
    · apply abs_coordThree_le_one_of_norm_eq_one
      rw [R.norm_map]
      simp
  have hint_b :
      Integrable (fun y : UnitSphere2 ↦
        greenKernel northPole y * ((R (reflXY y) : EuclideanSpace ℝ (Fin 3)) 2))
        sphereSurfaceMeasure := by
    have h0 := (integrable_greenKernel northPole).bdd_mul
      (c := (1 : ℝ)) (f := fun y : UnitSphere2 ↦ (R (reflXY (y : EuclideanSpace ℝ (Fin 3)))) 2)
      (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
    · simpa [mul_comm] using h0
    · apply abs_coordThree_le_one_of_norm_eq_one
      rw [R.norm_map, reflXY.norm_map]
      simp
  have hdouble :
      2 * streamFunction (fun y ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) x =
      (2 * (x : EuclideanSpace ℝ (Fin 3)) 2) *
        streamFunction (fun y ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) northPole := by
    calc
      2 * streamFunction (fun y ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) x
        = streamFunction (fun y ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) x +
            streamFunction (fun y ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) x := two_mul _
      _ = (∫ y : UnitSphere2, greenKernel northPole y * ((R y : EuclideanSpace ℝ (Fin 3)) 2)
            ∂sphereSurfaceMeasure) +
          (∫ y : UnitSphere2,
            greenKernel northPole y * ((R (reflXY y) : EuclideanSpace ℝ (Fin 3)) 2)
            ∂sphereSurfaceMeasure) := by
          rw [h1, h2]
      _ = ∫ y : UnitSphere2,
            (greenKernel northPole y * ((R y : EuclideanSpace ℝ (Fin 3)) 2) +
              greenKernel northPole y * ((R (reflXY y) : EuclideanSpace ℝ (Fin 3)) 2))
            ∂sphereSurfaceMeasure := (integral_add hint_a hint_b).symm
      _ = ∫ y : UnitSphere2,
            (2 * (x : EuclideanSpace ℝ (Fin 3)) 2) *
              (greenKernel northPole y * (y : EuclideanSpace ℝ (Fin 3)) 2)
            ∂sphereSurfaceMeasure := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          have hs := hsum_coord y
          calc
            greenKernel northPole y * (R y) 2 + greenKernel northPole y * (R (reflXY y)) 2
              = greenKernel northPole y * ((R y) 2 + (R (reflXY y)) 2) := by ring
            _ = greenKernel northPole y * (2 * (x : EuclideanSpace ℝ (Fin 3)) 2 *
                  (y : EuclideanSpace ℝ (Fin 3)) 2) := by rw [hs]
            _ = (2 * (x : EuclideanSpace ℝ (Fin 3)) 2) *
                  (greenKernel northPole y * (y : EuclideanSpace ℝ (Fin 3)) 2) := by ring
      _ = (2 * (x : EuclideanSpace ℝ (Fin 3)) 2) *
            streamFunction (fun y ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) northPole := by
          rw [integral_const_mul, streamFunction_def]
  rw [streamFunction_coordThree_northPole] at hdouble
  linarith

/-- Relation `G[ω](x) = G[ζ](x) - γ x₃` between relative and absolute vorticity stream functions
(`Lemma \ref{lem around barotropic model}`(i), `\eqref{Gomg-Gzeta}`). -/
theorem streamFunction_vorticity_eq {γ : ℝ} {ζ : UnitSphere2 → ℝ} {x : UnitSphere2}
    (hζ_int : Integrable (fun y : UnitSphere2 ↦ greenKernel x y * ζ y) sphereSurfaceMeasure) :
    streamFunction (fun y ↦ ζ y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2) x =
      streamFunction ζ x - γ * (x : EuclideanSpace ℝ (Fin 3)) 2 := by
  have hx3_int :
      Integrable (fun y : UnitSphere2 ↦
        greenKernel x y * (y : EuclideanSpace ℝ (Fin 3)) 2)
        sphereSurfaceMeasure := by
    have h0 := (integrable_greenKernel x).bdd_mul
      (c := (1 : ℝ)) (f := fun y : UnitSphere2 ↦ (y : EuclideanSpace ℝ (Fin 3)) 2)
      (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
    · simpa [mul_comm] using h0
    · apply abs_coordThree_le_one_of_norm_eq_one
      simp
  rw [streamFunction_def]
  have hsplit :
      (∫ y : UnitSphere2,
        greenKernel x y * (ζ y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
        ∂sphereSurfaceMeasure) =
      ∫ y : UnitSphere2,
        (greenKernel x y * ζ y +
          (2 * γ) * (greenKernel x y * (y : EuclideanSpace ℝ (Fin 3)) 2))
        ∂sphereSurfaceMeasure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  rw [hsplit, integral_add hζ_int (hx3_int.const_mul _), integral_const_mul,
    ← streamFunction_def, ← streamFunction_def, streamFunction_coordThree x]
  ring

/-- Spherical Laplacian of `x₃ = cos θ` is `-2 cos θ` (`\Delta x_3 = -2 x_3`). -/
theorem sphereLaplacianChart_cos {θ φ : ℝ} (hsin : Real.sin θ ≠ 0) :
    sphereLaplacianChart (fun θ' _ ↦ Real.cos θ') θ φ = -2 * Real.cos θ :=
  Geometry.Sphere.colatLaplacian_cos hsin

/-- Poisson relation `Δ G[ζ] = ζ` in colatitude-longitude coordinates
(`Lemma \ref{lem around barotropic model}`(ii), `\eqref{delta Gz}`). -/
theorem sphereLaplacianChart_streamFunction_absVorticity
    {γ : ℝ} {Gω : ℝ → ℝ → ℝ} {ζ : ℝ → ℝ → ℝ} {θ φ : ℝ}
    (hsin : Real.sin θ ≠ 0)
    (hGω : ContDiffAt ℝ 2 (Function.uncurry Gω) (θ, φ))
    (hpoisson : sphereLaplacianChart Gω θ φ = ζ θ φ + 2 * γ * Real.cos θ) :
    sphereLaplacianChart (fun θ' φ' ↦ Gω θ' φ' + γ * Real.cos θ') θ φ = ζ θ φ := by
  have hslice_θ : ContDiffAt ℝ 2 (fun θ' ↦ Gω θ' φ) θ :=
    hGω.comp θ (contDiffAt_id.prodMk contDiffAt_const)
  have hdiff_dθ : DifferentiableAt ℝ (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ Gω s φ) θ') θ := by
    have hd1 : DifferentiableAt ℝ (deriv (fun s ↦ Gω s φ)) θ := by
      have hfderiv : DifferentiableAt ℝ (fderiv ℝ (fun s ↦ Gω s φ)) θ :=
        (hslice_θ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      change DifferentiableAt ℝ (fun t ↦ fderiv ℝ (fun s ↦ Gω s φ) t 1) θ
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp θ hfderiv
    exact Real.differentiableAt_sin.mul hd1
  have hdiff_cos_dθ :
      DifferentiableAt ℝ (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ γ * Real.cos s) θ') θ := by
    have heq : (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ γ * Real.cos s) θ') =
        fun θ' ↦ -γ * (Real.sin θ' * Real.sin θ') := by
      ext θ'
      rw [deriv_const_mul_field, Real.deriv_cos]
      ring
    rw [heq]
    fun_prop
  simp only [sphereLaplacianChart_def, Geometry.Sphere.colatLaplacian_def] at hpoisson ⊢
  have h1_ev :
      (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ Gω s φ + γ * Real.cos s) θ') =ᶠ[𝓝 θ]
      (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ Gω s φ) θ' +
        Real.sin θ' * deriv (fun s ↦ γ * Real.cos s) θ') := by
    filter_upwards [hslice_θ.eventually (by norm_num)] with θ' hcomp
    have hdG : DifferentiableAt ℝ (fun s ↦ Gω s φ) θ' := hcomp.differentiableAt two_ne_zero
    rw [deriv_fun_add hdG (by fun_prop), mul_add]
  have h2 :
      (fun φ' ↦ deriv (fun s ↦ Gω θ s + γ * Real.cos θ) φ') =
      (fun φ' ↦ deriv (fun s ↦ Gω θ s) φ') := by
    ext φ'
    rw [deriv_add_const]
  rw [h1_ev.deriv_eq, h2, deriv_fun_add hdiff_dθ hdiff_cos_dθ]
  have hcos_lap :
      (Real.sin θ)⁻¹ * deriv (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ γ * Real.cos s) θ') θ =
      -2 * γ * Real.cos θ := by
    have hcos_full := Geometry.Sphere.colatLaplacian_cos hsin (φ := φ)
    simp only [Geometry.Sphere.colatLaplacian_def, deriv_const'] at hcos_full
    have hmul :
        (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ γ * Real.cos s) θ') =
        fun θ' ↦ γ * (Real.sin θ' * deriv (fun s ↦ Real.cos s) θ') := by
      ext θ'
      rw [deriv_const_mul_field]
      ring
    rw [hmul, deriv_const_mul_field]
    linear_combination γ * hcos_full
  linarith

/-! ### 2. Stream Function Derivative for Zonal Vortex Caps (`Lemma \ref{lem zonal}`) -/

/-- Integrated zonal vorticity flux `F_{ζ_⋆}(θ) = ∫_0^θ sin(s) ζ_⋆(s) ds` for a zonal vortex cap
(`\eqref{deriv Gzetastar}`). -/
def zonalFlux (cap : ZonalVortexCap) (θ : ℝ) : ℝ :=
  ∑ k : Fin cap.numZones,
    if cap.theta k.succ ≤ θ then
      cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))
    else if cap.theta k.castSucc ≤ θ then
      cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos θ)
    else
      0

theorem zonalFlux_def (cap : ZonalVortexCap) (θ : ℝ) :
    zonalFlux cap θ =
      ∑ k : Fin cap.numZones,
        if cap.theta k.succ ≤ θ then
          cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))
        else if cap.theta k.castSucc ≤ θ then
          cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos θ)
        else
          0 := rfl

/-- Angular derivative `∂_θ G[ζ_⋆](θ) = F_{ζ_⋆}(θ) / sin θ` for a zonal vortex cap
(`Lemma \ref{lem zonal}`, `\eqref{deriv Gzetastar}`). -/
def zonalStreamDeriv (cap : ZonalVortexCap) (θ : ℝ) : ℝ :=
  zonalFlux cap θ / Real.sin θ

theorem zonalStreamDeriv_def (cap : ZonalVortexCap) (θ : ℝ) :
    zonalStreamDeriv cap θ = zonalFlux cap θ / Real.sin θ := rfl

@[simp] theorem zonalFlux_zero (cap : ZonalVortexCap) : zonalFlux cap 0 = 0 := by
  dsimp only [zonalFlux]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 : (0 : ℝ) ≤ cap.theta k.castSucc := by
    rw [← cap.theta_zero]
    exact cap.strictMono_theta.monotone (Fin.zero_le _)
  have hlt : cap.theta k.castSucc < cap.theta k.succ :=
    cap.strictMono_theta (Fin.castSucc_lt_succ (i := k))
  split_ifs with h1 h2
  · linarith
  · have heq : cap.theta k.castSucc = 0 := le_antisymm h2 h0
    simp [heq]
  · rfl

@[simp] theorem zonalFlux_pi (cap : ZonalVortexCap) : zonalFlux cap Real.pi = 0 := by
  dsimp only [zonalFlux]
  have hsum :
      (∑ k : Fin cap.numZones,
        if cap.theta k.succ ≤ Real.pi then
          cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))
        else if cap.theta k.castSucc ≤ Real.pi then
          cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos Real.pi)
        else 0) =
      -∑ k : Fin cap.numZones,
        cap.omega k * (Real.cos (cap.theta k.succ) - Real.cos (cap.theta k.castSucc)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle : cap.theta k.succ ≤ Real.pi := by
      rw [← cap.theta_last]
      exact cap.strictMono_theta.monotone (Fin.le_last _)
    rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hle nh)]
    ring
  rw [hsum, cap.gauss_constraint, neg_zero]

/-- Explicit piecewise formula `\eqref{deriv Gzetastar}` on `θ ∈ [θ_{k₀-1}, θ_{k₀})`. -/
theorem zonalFlux_eq_of_mem_Ico (cap : ZonalVortexCap) (k₀ : Fin cap.numZones)
    {θ : ℝ} (hθ_lo : cap.theta k₀.castSucc ≤ θ) (hθ_hi : θ < cap.theta k₀.succ) :
    zonalFlux cap θ =
      (∑ k ∈ Finset.univ.filter (fun k : Fin cap.numZones ↦ k < k₀),
        cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))) +
      cap.omega k₀ * (Real.cos (cap.theta k₀.castSucc) - Real.cos θ) := by
  dsimp only [zonalFlux]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin cap.numZones ↦ k < k₀)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    have hle : cap.theta k.succ ≤ cap.theta k₀.castSucc :=
      cap.strictMono_theta.monotone (Nat.succ_le_of_lt hk.2)
    have hle' := le_trans hle hθ_lo
    rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hle' nh)]
  · rw [Finset.sum_eq_single k₀]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hθ_hi)),
        ite_eq_left_iff.mpr (fun nh ↦ absurd hθ_lo nh)]
    · intro k hk_mem hk_ne
      rw [Finset.mem_filter] at hk_mem
      have hk_gt : k₀ < k := lt_of_le_of_ne (not_lt.mp hk_mem.2) (Ne.symm hk_ne)
      have hgt1 : θ < cap.theta k.castSucc :=
        lt_of_lt_of_le hθ_hi (cap.strictMono_theta.monotone (Nat.succ_le_of_lt hk_gt))
      have hgt2 : θ < cap.theta k.succ :=
        lt_trans hgt1 (cap.strictMono_theta (Fin.castSucc_lt_succ (i := k)))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt2)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt1))]
    · intro hk0; simp at hk0

/-- Explicit formula `\eqref{deriv Gzetastar}` for `zonalStreamDeriv` on
`θ ∈ [θ_{k₀-1}, θ_{k₀}) \ {0}` (`Lemma \ref{lem zonal}`). -/
theorem zonalStreamDeriv_eq_of_mem_Ico (cap : ZonalVortexCap) (k₀ : Fin cap.numZones)
    {θ : ℝ} (hθ_lo : cap.theta k₀.castSucc ≤ θ) (hθ_hi : θ < cap.theta k₀.succ) :
    zonalStreamDeriv cap θ =
      (Real.sin θ)⁻¹ *
        ((∑ k ∈ Finset.univ.filter (fun k : Fin cap.numZones ↦ k < k₀),
          cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))) +
        cap.omega k₀ * (Real.cos (cap.theta k₀.castSucc) - Real.cos θ)) := by
  rw [zonalStreamDeriv, zonalFlux_eq_of_mem_Ico cap k₀ hθ_lo hθ_hi, div_eq_inv_mul]

/-- Continuity of `zonalFlux cap` on `ℝ` (`Remark \ref{remark differentiability}`). -/
theorem continuous_zonalFlux (cap : ZonalVortexCap) : Continuous (zonalFlux cap) := by
  suffices h : ∀ s : Finset (Fin cap.numZones), Continuous fun θ : ℝ ↦
      ∑ k ∈ s,
        if cap.theta k.succ ≤ θ then
          cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))
        else if cap.theta k.castSucc ≤ θ then
          cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos θ)
        else 0 from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    refine Continuous.add ?_ ih
    let f : ℝ → ℝ := fun θ ↦
      if cap.theta k.succ ≤ θ then
        cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))
      else if cap.theta k.castSucc ≤ θ then
        cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos θ)
      else
        0
    change Continuous f
    have hlt : cap.theta k.castSucc < cap.theta k.succ :=
      cap.strictMono_theta (Fin.castSucc_lt_succ (i := k))
    have hf_eq : f = fun θ ↦
        cap.omega k * (Real.cos (cap.theta k.castSucc) -
          Real.cos (max (cap.theta k.castSucc) (min (cap.theta k.succ) θ))) := by
      ext θ
      dsimp only [f]
      by_cases h1 : cap.theta k.succ ≤ θ
      · have hmin : min (cap.theta k.succ) θ = cap.theta k.succ := min_eq_left h1
        have hmax : max (cap.theta k.castSucc) (cap.theta k.succ) = cap.theta k.succ :=
          max_eq_right hlt.le
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h1 nh), hmin, hmax]
      · push Not at h1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt h1))]
        have hmin : min (cap.theta k.succ) θ = θ := min_eq_right h1.le
        by_cases h2 : cap.theta k.castSucc ≤ θ
        · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h2 nh), hmin, max_eq_right h2]
        · push Not at h2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt h2)), hmin, max_eq_left h2.le]
          ring
    rw [hf_eq]
    fun_prop

/-- Continuity of `zonalStreamDeriv cap` on `(0, π)` (`Remark \ref{remark differentiability}`). -/
theorem continuousOn_zonalStreamDeriv (cap : ZonalVortexCap) :
    ContinuousOn (zonalStreamDeriv cap) (Ioo 0 Real.pi) := by
  refine (continuous_zonalFlux cap).continuousOn.div Real.continuous_sin.continuousOn ?_
  intro θ hθ
  exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'

/-- Derivative of `zonalFlux cap` on each open subinterval `(θ_{k₀-1}, θ_{k₀})` equals
`ω_{k₀} sin θ` (`Lemma \ref{lem zonal}`). -/
theorem hasDerivAt_zonalFlux_of_mem_Ioo (cap : ZonalVortexCap) (k₀ : Fin cap.numZones)
    {θ : ℝ} (hθ : θ ∈ Ioo (cap.theta k₀.castSucc) (cap.theta k₀.succ)) :
    HasDerivAt (zonalFlux cap) (cap.omega k₀ * Real.sin θ) θ := by
  have hev : zonalFlux cap =ᶠ[𝓝 θ] fun t ↦
      (∑ k ∈ Finset.univ.filter (fun k : Fin cap.numZones ↦ k < k₀),
        cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))) +
      cap.omega k₀ * (Real.cos (cap.theta k₀.castSucc) - Real.cos t) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    exact zonalFlux_eq_of_mem_Ico cap k₀ ht.1.le ht.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  let c₀ : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin cap.numZones ↦ k < k₀),
    cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))
  have hd : HasDerivAt (fun t : ℝ ↦ cap.omega k₀ * (Real.cos (cap.theta k₀.castSucc) - Real.cos t))
      (cap.omega k₀ * (0 - (-Real.sin θ))) θ :=
    ((hasDerivAt_const θ _).sub (Real.hasDerivAt_cos θ)).const_mul _
  simpa [c₀] using hd.const_add c₀

/-- Differentiability of `zonalStreamDeriv cap` on `(0, π) \ {θ₁, ..., θ_{N-1}}`
(`Remark \ref{remark differentiability}`). -/
theorem differentiableAt_zonalStreamDeriv_of_mem_Ioo (cap : ZonalVortexCap) (k₀ : Fin cap.numZones)
    {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hθ : θ ∈ Ioo (cap.theta k₀.castSucc) (cap.theta k₀.succ)) :
    DifferentiableAt ℝ (zonalStreamDeriv cap) θ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  exact (hasDerivAt_zonalFlux_of_mem_Ioo cap k₀ hθ).differentiableAt.div
    Real.differentiableAt_sin hsin

/-- Uniqueness of the angular stream-function derivative for a zonal vortex cap
(`Lemma \ref{lem zonal}`): any `C¹` zonal profile `ψ` on `(0, π)` whose flux `sin θ · ψ'(θ)` is
continuous on `[0, π]` and has derivative `ω_k sin θ` on each `(θ_{k-1}, θ_k)` satisfies
`ψ'(θ) = zonalStreamDeriv cap θ` for all `θ ∈ (0, π)`. -/
theorem deriv_zonal_stream_eq (cap : ZonalVortexCap) {ψ : ℝ → ℝ}
    (hflux_cont : ContinuousOn (fun θ ↦ Real.sin θ * deriv ψ θ) (Icc 0 Real.pi))
    (hflux_deriv : ∀ (k : Fin cap.numZones) (θ : ℝ),
      θ ∈ Ioo (cap.theta k.castSucc) (cap.theta k.succ) →
      HasDerivAt (fun t ↦ Real.sin t * deriv ψ t) (cap.omega k * Real.sin θ) θ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    deriv ψ θ = zonalStreamDeriv cap θ := by
  let D : ℝ → ℝ := fun t ↦ Real.sin t * deriv ψ t - zonalFlux cap t
  have hD_cont : ContinuousOn D (Icc 0 Real.pi) :=
    hflux_cont.sub (continuous_zonalFlux cap).continuousOn
  have hD_zero : D 0 = 0 := by
    simp [D]
  have hD_step : ∀ k : Fin cap.numZones, D (cap.theta k.castSucc) = 0 →
      ∀ t ∈ Icc (cap.theta k.castSucc) (cap.theta k.succ), D t = 0 := by
    intro k hk0 t ht
    have hsub : Icc (cap.theta k.castSucc) t ⊆ Icc 0 Real.pi := by
      intro s hs
      have h0_le : 0 ≤ cap.theta k.castSucc := by
        rw [← cap.theta_zero]
        exact cap.strictMono_theta.monotone (Fin.zero_le _)
      have h_le_pi : cap.theta k.succ ≤ Real.pi := by
        rw [← cap.theta_last]
        exact cap.strictMono_theta.monotone (Fin.le_last _)
      exact ⟨le_trans h0_le hs.1, le_trans (le_trans hs.2 ht.2) h_le_pi⟩
    have hD_deriv_zero : ∀ s ∈ Ioo (cap.theta k.castSucc) t, HasDerivAt D 0 s := by
      intro s hs
      have hs' : s ∈ Ioo (cap.theta k.castSucc) (cap.theta k.succ) :=
        ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      exact ((hflux_deriv k s hs').sub (hasDerivAt_zonalFlux_of_mem_Ioo cap k hs')).congr_deriv
        (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hD_cont.mono hsub) hD_deriv_zero IntervalIntegrable.zero
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  have hD_node :
      ∀ m : ℕ, (hm : m ≤ cap.numZones) → D (cap.theta ⟨m, Nat.lt_succ_of_le hm⟩) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.zero_lt_succ cap.numZones⟩ : Fin (cap.numZones + 1)) = 0 := rfl
      rw [h0, cap.theta_zero]
      exact hD_zero
    | succ m ih =>
      intro hm
      have hm' : m < cap.numZones := Nat.lt_of_succ_le hm
      let k : Fin cap.numZones := ⟨m, hm'⟩
      have hih := ih hm'.le
      have hlt : cap.theta k.castSucc < cap.theta k.succ :=
        cap.strictMono_theta (Fin.castSucc_lt_succ (i := k))
      exact hD_step k hih (cap.theta k.succ) ⟨hlt.le, le_rfl⟩
  have hex_k : ∃ k : Fin cap.numZones, θ ∈ Icc (cap.theta k.castSucc) (cap.theta k.succ) := by
    have hle_last : θ ≤ cap.theta (Fin.last cap.numZones) := by
      rw [cap.theta_last]; exact hθπ.le
    have hge_zero : cap.theta 0 ≤ θ := by
      rw [cap.theta_zero]; exact hθ0.le
    let S := Finset.univ.filter (fun i : Fin (cap.numZones + 1) ↦ cap.theta i ≤ θ)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hge_zero⟩⟩
    let i₀ := S.max' hS_ne
    have hi₀_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
    change i₀ ∈ Finset.univ ∧ cap.theta i₀ ≤ θ at hi₀_mem
    have hi₀_lt : i₀.1 < cap.numZones := by
      by_contra hge
      have heq : i₀ = Fin.last cap.numZones :=
        Fin.ext (le_antisymm (Nat.le_of_lt_succ i₀.2) (not_lt.mp hge))
      rw [heq, cap.theta_last] at hi₀_mem
      linarith
    refine ⟨⟨i₀.1, hi₀_lt⟩, hi₀_mem.2, ?_⟩
    by_contra hgt
    push Not at hgt
    have hmem_succ : (⟨i₀.1 + 1, Nat.succ_lt_succ hi₀_lt⟩ : Fin (cap.numZones + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
    have hle_max := S.le_max' _ hmem_succ
    exact Nat.not_succ_le_self i₀.1 hle_max
  obtain ⟨k, hk_mem⟩ := hex_k
  have hD_θ : D θ = 0 := hD_step k (hD_node k.1 k.2.le) θ hk_mem
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  dsimp only [D] at hD_θ
  rw [zonalStreamDeriv, eq_div_iff hsin]
  linarith

/-- Uniform Lipschitz bound `M_⋆ ≥ 0` for `zonalStreamDeriv cap` on any compact subinterval
`[θ_min, θ_max] ⊂ (0, π)` (used in `Proposition \ref{prop confinement}`). -/
theorem exists_lipschitzOnWith_zonalStreamDeriv (cap : ZonalVortexCap)
    {θ_min θ_max : ℝ} (hmin : 0 < θ_min) (hminmax : θ_min ≤ θ_max) (hmax : θ_max < Real.pi) :
    ∃ M_star : NNReal, LipschitzOnWith M_star (zonalStreamDeriv cap) (Icc θ_min θ_max) := by
  let m : ℝ := min (Real.sin θ_min) (Real.sin θ_max)
  have hm_pos : 0 < m :=
    lt_min (Real.sin_pos_of_pos_of_lt_pi hmin (lt_of_le_of_lt hminmax hmax))
      (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hmin hminmax) hmax)
  have hsin_ge : ∀ θ ∈ Icc θ_min θ_max, m ≤ Real.sin θ := by
    intro θ hθ
    rcases le_total θ (Real.pi / 2) with hle | hge
    · calc
        m ≤ Real.sin θ_min := min_le_left _ _
        _ ≤ Real.sin θ := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith) hle hθ.1
    · calc
        m ≤ Real.sin θ_max := min_le_right _ _
        _ = Real.sin (Real.pi - θ_max) := (Real.sin_pi_sub θ_max).symm
        _ ≤ Real.sin (Real.pi - θ) := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith) (by linarith) (by linarith [hθ.2])
        _ = Real.sin θ := Real.sin_pi_sub θ
  have hflux_lip : ∃ Lf : NNReal, LipschitzWith Lf (zonalFlux cap) := by
    let Ωmax : ℝ := ∑ k : Fin cap.numZones, |cap.omega k|
    have hΩ_nonneg : 0 ≤ Ωmax := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    refine ⟨⟨Ωmax, hΩ_nonneg⟩, LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    dsimp only [zonalFlux]
    have hdiff :
        (∑ k : Fin cap.numZones,
          (if cap.theta k.succ ≤ θ₁ then
            cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))
          else if cap.theta k.castSucc ≤ θ₁ then
            cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos θ₁)
          else 0)) -
        (∑ k : Fin cap.numZones,
          (if cap.theta k.succ ≤ θ₂ then
            cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))
          else if cap.theta k.castSucc ≤ θ₂ then
            cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos θ₂)
          else 0)) =
        ∑ k : Fin cap.numZones,
          cap.omega k *
            (Real.cos (max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₂)) -
             Real.cos (max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₁))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlt : cap.theta k.castSucc < cap.theta k.succ :=
        cap.strictMono_theta (Fin.castSucc_lt_succ (i := k))
      have hterm : ∀ θ : ℝ,
          (if cap.theta k.succ ≤ θ then
            cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos (cap.theta k.succ))
          else if cap.theta k.castSucc ≤ θ then
            cap.omega k * (Real.cos (cap.theta k.castSucc) - Real.cos θ)
          else 0) =
          cap.omega k * (Real.cos (cap.theta k.castSucc) -
            Real.cos (max (cap.theta k.castSucc) (min (cap.theta k.succ) θ))) := by
        intro θ
        by_cases h1 : cap.theta k.succ ≤ θ
        · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h1 nh), min_eq_left h1, max_eq_right hlt.le]
        · push Not at h1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt h1))]
          have hmin : min (cap.theta k.succ) θ = θ := min_eq_right h1.le
          by_cases h2 : cap.theta k.castSucc ≤ θ
          · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h2 nh), hmin, max_eq_right h2]
          · push Not at h2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt h2)), hmin,
              max_eq_left h2.le]
            ring
      rw [hterm θ₁, hterm θ₂]
      ring
    rw [hdiff]
    calc
      |∑ k : Fin cap.numZones,
          cap.omega k *
            (Real.cos (max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₂)) -
             Real.cos (max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₁)))|
        ≤ ∑ k : Fin cap.numZones,
            |cap.omega k *
              (Real.cos (max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₂)) -
               Real.cos (max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₁)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin cap.numZones, |cap.omega k| * |θ₁ - θ₂| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hcos := Real.lipschitzWith_cos.dist_le_mul
            (max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₂))
            (max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₁))
          rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hcos
          have hclamp :
              |max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₂) -
               max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₁)| ≤ |θ₁ - θ₂| := by
            rw [abs_sub_comm]
            have h1 :
                |max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₁) -
                 max (cap.theta k.castSucc) (min (cap.theta k.succ) θ₂)| ≤
                |min (cap.theta k.succ) θ₁ - min (cap.theta k.succ) θ₂| := by
              simpa [Real.dist_eq] using
                (LipschitzWith.id.const_max (cap.theta k.castSucc)).dist_le_mul
                  (min (cap.theta k.succ) θ₁) (min (cap.theta k.succ) θ₂)
            have h2 :
                |min (cap.theta k.succ) θ₁ - min (cap.theta k.succ) θ₂| ≤ |θ₁ - θ₂| := by
              simpa [Real.dist_eq] using
                (LipschitzWith.id.const_min (cap.theta k.succ)).dist_le_mul θ₁ θ₂
            exact le_trans h1 h2
          exact le_trans hcos hclamp
      _ = Ωmax * |θ₁ - θ₂| := by rw [← Finset.sum_mul]
  obtain ⟨Lf, hLf⟩ := hflux_lip
  have hBa : BddAbove ((fun θ ↦ |zonalFlux cap θ|) '' Icc θ_min θ_max) :=
    (isCompact_Icc.image_of_continuousOn
      (continuous_abs.comp (continuous_zonalFlux cap)).continuousOn).bddAbove
  let B : ℝ := max 0 (sSup ((fun θ ↦ |zonalFlux cap θ|) '' Icc θ_min θ_max))
  have hflux_bdd : ∀ θ ∈ Icc θ_min θ_max, |zonalFlux cap θ| ≤ B := by
    intro θ hθ
    exact le_trans (le_csSup hBa ⟨θ, hθ, rfl⟩) (le_max_right _ _)
  let M : ℝ := (Lf : ℝ) / m + B / m ^ 2
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨⟨M, hM_nonneg⟩, LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  have hs1 : m ≤ Real.sin θ₁ := hsin_ge θ₁ hθ₁
  have hs2 : m ≤ Real.sin θ₂ := hsin_ge θ₂ hθ₂
  have hs1_pos : 0 < Real.sin θ₁ := lt_of_lt_of_le hm_pos hs1
  have hs2_pos : 0 < Real.sin θ₂ := lt_of_lt_of_le hm_pos hs2
  have hsplit :
      zonalStreamDeriv cap θ₁ - zonalStreamDeriv cap θ₂ =
      (zonalFlux cap θ₁ - zonalFlux cap θ₂) / Real.sin θ₁ +
      zonalFlux cap θ₂ * ((Real.sin θ₂ - Real.sin θ₁) / (Real.sin θ₁ * Real.sin θ₂)) := by
    dsimp only [zonalStreamDeriv]
    field_simp [hs1_pos.ne', hs2_pos.ne']
    ring
  rw [hsplit]
  have hterm1 :
      |(zonalFlux cap θ₁ - zonalFlux cap θ₂) / Real.sin θ₁| ≤ ((Lf : ℝ) / m) * |θ₁ - θ₂| := by
    rw [abs_div, abs_of_pos hs1_pos]
    have hfl := hLf.dist_le_mul θ₁ θ₂
    rw [Real.dist_eq, Real.dist_eq] at hfl
    calc
      |zonalFlux cap θ₁ - zonalFlux cap θ₂| / Real.sin θ₁
        ≤ ((Lf : ℝ) * |θ₁ - θ₂|) / Real.sin θ₁ := div_le_div_of_nonneg_right hfl hs1_pos.le
      _ ≤ ((Lf : ℝ) * |θ₁ - θ₂|) / m :=
          div_le_div_of_nonneg_left (by positivity) hm_pos hs1
      _ = ((Lf : ℝ) / m) * |θ₁ - θ₂| := by ring
  have hterm2 :
      |zonalFlux cap θ₂ * ((Real.sin θ₂ - Real.sin θ₁) / (Real.sin θ₁ * Real.sin θ₂))| ≤
      (B / m ^ 2) * |θ₁ - θ₂| := by
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hs1_pos hs2_pos)]
    have hsin_lip : |Real.sin θ₂ - Real.sin θ₁| ≤ |θ₁ - θ₂| := by
      have h := Real.lipschitzWith_sin.dist_le_mul θ₂ θ₁
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
      rwa [abs_sub_comm (a := θ₂) (b := θ₁)] at h
    have hnum : |zonalFlux cap θ₂| * |Real.sin θ₂ - Real.sin θ₁| ≤ B * |θ₁ - θ₂| :=
      mul_le_mul (hflux_bdd θ₂ hθ₂) hsin_lip (abs_nonneg _) (le_max_left _ _)
    have hden : m ^ 2 ≤ Real.sin θ₁ * Real.sin θ₂ := by nlinarith
    calc
      |zonalFlux cap θ₂| * (|Real.sin θ₂ - Real.sin θ₁| / (Real.sin θ₁ * Real.sin θ₂))
        = (|zonalFlux cap θ₂| * |Real.sin θ₂ - Real.sin θ₁|) / (Real.sin θ₁ * Real.sin θ₂) := by
          ring
      _ ≤ (B * |θ₁ - θ₂|) / (Real.sin θ₁ * Real.sin θ₂) :=
          div_le_div_of_nonneg_right hnum (mul_pos hs1_pos hs2_pos).le
      _ ≤ (B * |θ₁ - θ₂|) / m ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) hden
      _ = (B / m ^ 2) * |θ₁ - θ₂| := by ring
  calc
    |(zonalFlux cap θ₁ - zonalFlux cap θ₂) / Real.sin θ₁ +
      zonalFlux cap θ₂ * ((Real.sin θ₂ - Real.sin θ₁) / (Real.sin θ₁ * Real.sin θ₂))|
      ≤ |(zonalFlux cap θ₁ - zonalFlux cap θ₂) / Real.sin θ₁| +
        |zonalFlux cap θ₂ * ((Real.sin θ₂ - Real.sin θ₁) / (Real.sin θ₁ * Real.sin θ₂))| :=
        abs_add_le _ _
    _ ≤ ((Lf : ℝ) / m) * |θ₁ - θ₂| + (B / m ^ 2) * |θ₁ - θ₂| := add_le_add hterm1 hterm2
    _ = M * |θ₁ - θ₂| := by dsimp only [M]; ring

end Papers.arxiv_2505_12197
