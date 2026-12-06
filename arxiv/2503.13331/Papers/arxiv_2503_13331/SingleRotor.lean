module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, "Bifurcations and Intermittency in
   Coupled Dissipative Kicked Rotors", arXiv:2503.13331 (v2), https://arxiv.org/abs/2503.13331,
   DOI: https://doi.org/10.1063/5.0271877. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single Dissipative Kicked Rotor (Zaslavsky Map)

This module formalizes Section 2 (`Single dissipative kicked rotor`) of Jin Yan,
*Bifurcations and Intermittency in Coupled Dissipative Kicked Rotors* (`arXiv:2503.13331v2`),
covering the single dissipative kicked rotor (Zaslavsky map), its conservative and
overdamped limits, Jacobian matrix and Fréchet derivative of the lifted map, Jacobian determinant
and global invertibility, periodic-orbit average momentum quantization, fixed-point branches,
momentum cone bounds, and analytical fold and period-doubling bifurcation curves.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2503.13331».zaslavskyMapLift`, `Papers.«arxiv-2503.13331».zaslavskyMap`,
  `Papers.«arxiv-2503.13331».zaslavskyMap_semiconj`: lifted and cylinder Zaslavsky maps and the
  projection semiconjugacy from `ℝ × ℝ` to `ℝ × Real.Angle`.
- `Papers.«arxiv-2503.13331».arnoldCircleMap`,
  `Papers.«arxiv-2503.13331».zaslavskyMap_zero_dissipation`,
  `Papers.«arxiv-2503.13331».zaslavskyMapLift_one_dissipation`: reduction to the Arnold circle
  map at `γ = 0` and coordinate-swap conjugacy to `Dynamics.chirikovStandardMap (-K₀)` at
  `γ = 1`.
- `Papers.«arxiv-2503.13331».zaslavskyJacMat`, `Papers.«arxiv-2503.13331».zaslavskyJacMat_apply`,
  `Papers.«arxiv-2503.13331».det_zaslavskyJacMat`,
  `Papers.«arxiv-2503.13331».zaslavskyJacMat_mulVec`,
  `Papers.«arxiv-2503.13331».hasFDerivAt_zaslavskyMapLift`,
  `Papers.«arxiv-2503.13331».zaslavskyMapLift_fderiv_apply`,
  `Papers.«arxiv-2503.13331».zaslavskyMapLift_fderiv_eq_zaslavskyJacMat_mulVec`,
  `Papers.«arxiv-2503.13331».zaslavskyInv`, `Papers.«arxiv-2503.13331».zaslavskyMap_leftInverse`,
  `Papers.«arxiv-2503.13331».zaslavskyMap_rightInverse`,
  `Papers.«arxiv-2503.13331».zaslavskyMap_bijective`: Jacobian matrix, Fréchet derivative bridge,
  determinant `γ`, and explicit inverse for `γ ≠ 0`.
- `Papers.«arxiv-2503.13331».avgMomentum`,
  `Papers.«arxiv-2503.13331».zaslavsky_orbit_angle_telescoping`,
  `Papers.«arxiv-2503.13331».avgMomentum_periodic_mul_two_pi`: telescoping angle displacement and
  `2π`-quantization of `m * avgMomentum m p` along `m`-periodic orbits.
- `Papers.«arxiv-2503.13331».zaslavskyMap_fixedPoint_iff`,
  `Papers.«arxiv-2503.13331».zaslavsky_fixedPoint_momentum_cone`: characterization of fixed
  points (`p = 2 n π`, `K₀ sin θ = 2 n π (γ - 1)`) and the linear momentum cone bound
  `|p| ≤ |K₀| / (1 - γ)` for `γ < 1`.
- `Papers.«arxiv-2503.13331».det_scalar_sub_zaslavskyJacMat`,
  `Papers.«arxiv-2503.13331».zaslavskyJacMat_charpoly`,
  `Papers.«arxiv-2503.13331».det_scalar_sub_zaslavskyJacMat_real`,
  `Papers.«arxiv-2503.13331».zaslavskyJacMat_charpoly_real`,
  `Papers.«arxiv-2503.13331».zaslavskyJacMat_det_one_sub_iff`,
  `Papers.«arxiv-2503.13331».zaslavskyJacMat_det_neg_one_sub_iff`,
  `Papers.«arxiv-2503.13331».foldCritParam`,
  `Papers.«arxiv-2503.13331».zaslavsky_fold_bifurcation`,
  `Papers.«arxiv-2503.13331».zaslavsky_fold_bifurcation_of_charpoly`,
  `Papers.«arxiv-2503.13331».pdCritParam`,
  `Papers.«arxiv-2503.13331».zaslavsky_pd_bifurcation`,
  `Papers.«arxiv-2503.13331».zaslavsky_pd_bifurcation_of_charpoly`,
  `Papers.«arxiv-2503.13331».zaslavsky_pd_bifurcation_arccos`,
  `Papers.«arxiv-2503.13331».zaslavsky_pd_arccos_sign_counterexample`: Jacobian characteristic
  equation over `ℂ` (and real specialization), fold (`μ = 1`) and period-doubling (`μ = -1`)
  bifurcation loci with `Real.arccos` sign resolution, and a concrete example showing that
  `n > 0` selects the negative branch `-arccos(2(1+γ)/K₀)` over `+arccos(2(1+γ)/K₀)`.

## Source correspondence

From `mainArxiv2.tex` (Section 2, Single dissipative kicked rotor):
- Section 2, Eqs. (1)–(2) (Zaslavsky map): `zaslavskyMapLift`, `zaslavskyMap`,
  `zaslavskyMap_semiconj`.
- Section 2, conservative and zero-dissipation limits: `arnoldCircleMap`,
  `zaslavskyMap_zero_dissipation`, `zaslavskyMapLift_one_dissipation`.
- Section 2, Jacobian determinant, Fréchet derivative, and invertibility: `zaslavskyJacMat`,
  `zaslavskyJacMat_apply`, `det_zaslavskyJacMat`, `zaslavskyJacMat_mulVec`,
  `hasFDerivAt_zaslavskyMapLift`, `zaslavskyMapLift_fderiv_apply`,
  `zaslavskyMapLift_fderiv_eq_zaslavskyJacMat_mulVec`, `zaslavskyInv`,
  `zaslavskyMap_leftInverse`, `zaslavskyMap_rightInverse`, `zaslavskyMap_bijective`.
- Section 2.1, periodicity quantization (`m p̄ = 2 n π`): `avgMomentum`,
  `zaslavsky_orbit_angle_telescoping`, `avgMomentum_periodic_mul_two_pi`.
- Section 2.1 fixed-point equations and radial momentum cone bound:
  `zaslavskyMap_fixedPoint_iff`, `zaslavsky_fixedPoint_momentum_cone`.
- Section 2.1 Jacobian characteristic equation, fold bifurcation, and period-doubling
  bifurcation: `det_scalar_sub_zaslavskyJacMat`, `zaslavskyJacMat_charpoly`,
  `det_scalar_sub_zaslavskyJacMat_real`, `zaslavskyJacMat_charpoly_real`,
  `zaslavskyJacMat_det_one_sub_iff`, `zaslavskyJacMat_det_neg_one_sub_iff`, `foldCritParam`,
  `zaslavsky_fold_cond_iff`, `zaslavsky_fold_bifurcation`,
  `zaslavsky_fold_bifurcation_of_charpoly`, `pdCritParam`, `zaslavsky_pd_cond_iff`,
  `zaslavsky_pd_bifurcation`, `zaslavsky_pd_bifurcation_of_charpoly`,
  `zaslavsky_pd_bifurcation_arccos`, `zaslavsky_pd_arccos_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2503_13331

open scoped Matrix

/-! ### Zaslavsky map and its cylinder projection -/

section ZaslavskyMap

/-- Lifted Zaslavsky map (dissipative standard map) on `ℝ × ℝ` before reduction modulo `2π` in
the angular coordinate. -/
@[expose]
noncomputable def zaslavskyMapLift (γ K₀ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (γ * z.1 - K₀ * Real.sin z.2, z.2 + (γ * z.1 - K₀ * Real.sin z.2))

/-- Definitional equality for `zaslavskyMapLift`. -/
theorem zaslavskyMapLift_def (γ K₀ : ℝ) (z : ℝ × ℝ) :
    zaslavskyMapLift γ K₀ z =
      (γ * z.1 - K₀ * Real.sin z.2, z.2 + (γ * z.1 - K₀ * Real.sin z.2)) :=
  rfl

/-- First (momentum) coordinate of `zaslavskyMapLift`. -/
@[simp, grind =]
theorem zaslavskyMapLift_fst (γ K₀ : ℝ) (z : ℝ × ℝ) :
    (zaslavskyMapLift γ K₀ z).1 = γ * z.1 - K₀ * Real.sin z.2 :=
  rfl

/-- Second (lifted angle) coordinate of `zaslavskyMapLift`. -/
@[simp, grind =]
theorem zaslavskyMapLift_snd (γ K₀ : ℝ) (z : ℝ × ℝ) :
    (zaslavskyMapLift γ K₀ z).2 = z.2 + (γ * z.1 - K₀ * Real.sin z.2) :=
  rfl

/-- Zaslavsky map (dissipative standard map) on the cylinder phase space `ℝ × Real.Angle`. -/
@[expose]
noncomputable def zaslavskyMap (γ K₀ : ℝ) (z : ℝ × Real.Angle) : ℝ × Real.Angle :=
  let p' := γ * z.1 - K₀ * Real.Angle.sin z.2
  (p', z.2 + (p' : Real.Angle))

/-- Definitional equality for `zaslavskyMap`. -/
theorem zaslavskyMap_def (γ K₀ : ℝ) (z : ℝ × Real.Angle) :
    zaslavskyMap γ K₀ z =
      (γ * z.1 - K₀ * Real.Angle.sin z.2,
        z.2 + ((γ * z.1 - K₀ * Real.Angle.sin z.2 : ℝ) : Real.Angle)) :=
  rfl

/-- First (momentum) coordinate of `zaslavskyMap`. -/
@[simp, grind =]
theorem zaslavskyMap_fst (γ K₀ : ℝ) (z : ℝ × Real.Angle) :
    (zaslavskyMap γ K₀ z).1 = γ * z.1 - K₀ * Real.Angle.sin z.2 :=
  rfl

/-- Second (angular) coordinate of `zaslavskyMap`. -/
@[simp, grind =]
theorem zaslavskyMap_snd (γ K₀ : ℝ) (z : ℝ × Real.Angle) :
    (zaslavskyMap γ K₀ z).2 = z.2 + ((γ * z.1 - K₀ * Real.Angle.sin z.2 : ℝ) : Real.Angle) :=
  rfl

/-- Projecting `(p, θ) : ℝ × ℝ` to `(p, (θ : Real.Angle))` semiconjugates
`zaslavskyMapLift γ K₀` to `zaslavskyMap γ K₀`. -/
theorem zaslavskyMap_semiconj (γ K₀ p θ : ℝ) :
    zaslavskyMap γ K₀ (p, (θ : Real.Angle)) =
      ((zaslavskyMapLift γ K₀ (p, θ)).1, ((zaslavskyMapLift γ K₀ (p, θ)).2 : Real.Angle)) := by
  simp [zaslavskyMap_def, zaslavskyMapLift_def]

end ZaslavskyMap

/-! ### Limiting cases: Arnold circle map and Chirikov standard map -/

section LimitingCases

/-- The one-dimensional Arnold circle map `θ ↦ θ - K₀ sin θ (mod 2π)`. -/
@[expose]
noncomputable def arnoldCircleMap (K₀ : ℝ) (θ : Real.Angle) : Real.Angle :=
  θ - ((K₀ * Real.Angle.sin θ : ℝ) : Real.Angle)

/-- Definitional equality for `arnoldCircleMap`. -/
theorem arnoldCircleMap_def (K₀ : ℝ) :
    arnoldCircleMap K₀ = fun θ ↦ θ - ((K₀ * Real.Angle.sin θ : ℝ) : Real.Angle) :=
  rfl

/-- Pointwise evaluation of `arnoldCircleMap`. -/
@[simp, grind =]
theorem arnoldCircleMap_apply (K₀ : ℝ) (θ : Real.Angle) :
    arnoldCircleMap K₀ θ = θ - ((K₀ * Real.Angle.sin θ : ℝ) : Real.Angle) :=
  rfl

/-- At zero dissipation (`γ = 0`), the Zaslavsky map reduces to the one-dimensional Arnold
circle map `arnoldCircleMap K₀` in its angular component. -/
theorem zaslavskyMap_zero_dissipation (K₀ p : ℝ) (θ : Real.Angle) :
    zaslavskyMap 0 K₀ (p, θ) = (-K₀ * Real.Angle.sin θ, arnoldCircleMap K₀ θ) := by
  simp [zaslavskyMap_def, sub_eq_add_neg]

/-- In the conservative limit `γ = 1` (no dissipation), swapping coordinates `Prod.swap`
conjugates `zaslavskyMapLift 1 K₀` to `Dynamics.chirikovStandardMap (-K₀)`. -/
theorem zaslavskyMapLift_one_dissipation (K₀ : ℝ) (z : ℝ × ℝ) :
    Prod.swap (zaslavskyMapLift 1 K₀ z) = Dynamics.chirikovStandardMap (-K₀) (Prod.swap z) := by
  ext <;> simp [zaslavskyMapLift_def] <;> ring

end LimitingCases

/-! ### Jacobian determinant and invertibility -/

section JacobianAndInverse

/-- Jacobian matrix of the lifted Zaslavsky map `(p, θ) ↦ (γ p - K₀ sin θ, θ + γ p - K₀ sin θ)`
at angle `θ`. -/
@[expose]
noncomputable def zaslavskyJacMat (γ K₀ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![γ, -K₀ * Real.cos θ], ![γ, 1 - K₀ * Real.cos θ]]

/-- Definitional equality for `zaslavskyJacMat`. -/
theorem zaslavskyJacMat_def (γ K₀ θ : ℝ) :
    zaslavskyJacMat γ K₀ θ =
      Matrix.of ![![γ, -K₀ * Real.cos θ], ![γ, 1 - K₀ * Real.cos θ]] :=
  rfl

/-- Entrywise evaluation of `zaslavskyJacMat`. -/
@[simp, grind =]
theorem zaslavskyJacMat_apply (γ K₀ θ : ℝ) (i j : Fin 2) :
    zaslavskyJacMat γ K₀ θ i j =
      ![![γ, -K₀ * Real.cos θ], ![γ, 1 - K₀ * Real.cos θ]] i j :=
  rfl

/-- The Jacobian determinant of the Zaslavsky map equals the dissipation coefficient `γ`. -/
@[simp]
theorem det_zaslavskyJacMat (γ K₀ θ : ℝ) : (zaslavskyJacMat γ K₀ θ).det = γ := by
  rw [zaslavskyJacMat_def, Matrix.det_fin_two_of]
  ring

/-- Action of the Jacobian matrix `zaslavskyJacMat γ K₀ θ` on a displacement vector
`![dz.1, dz.2]`. -/
theorem zaslavskyJacMat_mulVec (γ K₀ θ : ℝ) (dz : ℝ × ℝ) :
    zaslavskyJacMat γ K₀ θ *ᵥ ![dz.1, dz.2] =
      ![γ * dz.1 - K₀ * Real.cos θ * dz.2, γ * dz.1 + (1 - K₀ * Real.cos θ) * dz.2] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp [zaslavskyJacMat_apply, sub_eq_add_neg]

/-- Fréchet differentiability of the lifted Zaslavsky map `zaslavskyMapLift γ K₀` at any
`z : ℝ × ℝ`, with derivative given on `dz : ℝ × ℝ` by
`(γ * dz.1 - K₀ * Real.cos z.2 * dz.2, γ * dz.1 + (1 - K₀ * Real.cos z.2) * dz.2)`. -/
theorem hasFDerivAt_zaslavskyMapLift (γ K₀ : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (zaslavskyMapLift γ K₀)
      ((γ • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (K₀ * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (γ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 - K₀ * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have hfst : HasFDerivAt (fun w : ℝ × ℝ ↦ γ * w.1)
      (γ • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).const_mul γ
  have hsin : HasFDerivAt (fun w : ℝ × ℝ ↦ K₀ * Real.sin w.2)
      ((K₀ * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have hcomp : HasFDerivAt (Real.sin ∘ fun w : ℝ × ℝ ↦ w.2)
        (Real.cos z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      (Real.hasDerivAt_sin z.2).comp_hasFDerivAt z
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))
    simpa [Function.comp_def, smul_smul] using hcomp.const_mul K₀
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ γ * w.1 - K₀ * Real.sin w.2)
      (γ • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (K₀ * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hfst.sub hsin
  have h2_lin :
      ContinuousLinearMap.snd ℝ ℝ ℝ +
          (γ • ContinuousLinearMap.fst ℝ ℝ ℝ -
            (K₀ * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        γ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 - K₀ * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro dz
    simp
    ring
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 + (γ * w.1 - K₀ * Real.sin w.2))
      (γ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - K₀ * Real.cos z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    rw [← h2_lin]
    exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).add h1
  exact h1.prodMk h2

/-- Componentwise evaluation of the Fréchet derivative `fderiv ℝ (zaslavskyMapLift γ K₀) z` on
`dz : ℝ × ℝ`. -/
theorem zaslavskyMapLift_fderiv_apply (γ K₀ : ℝ) (z dz : ℝ × ℝ) :
    fderiv ℝ (zaslavskyMapLift γ K₀) z dz =
      (γ * dz.1 - K₀ * Real.cos z.2 * dz.2,
        γ * dz.1 + (1 - K₀ * Real.cos z.2) * dz.2) := by
  rw [(hasFDerivAt_zaslavskyMapLift γ K₀ z).fderiv]
  simp

/-- The Fréchet derivative `fderiv ℝ (zaslavskyMapLift γ K₀) z` agrees on every displacement
`dz : ℝ × ℝ` with matrix-vector multiplication by `zaslavskyJacMat γ K₀ z.2`. -/
theorem zaslavskyMapLift_fderiv_eq_zaslavskyJacMat_mulVec (γ K₀ : ℝ) (z dz : ℝ × ℝ) :
    ![(fderiv ℝ (zaslavskyMapLift γ K₀) z dz).1,
      (fderiv ℝ (zaslavskyMapLift γ K₀) z dz).2] =
      zaslavskyJacMat γ K₀ z.2 *ᵥ ![dz.1, dz.2] := by
  rw [zaslavskyMapLift_fderiv_apply, zaslavskyJacMat_mulVec]

/-- Explicit inverse of the Zaslavsky map on `ℝ × Real.Angle` for nonzero dissipation `γ ≠ 0`. -/
@[expose]
noncomputable def zaslavskyInv (γ K₀ : ℝ) (z : ℝ × Real.Angle) : ℝ × Real.Angle :=
  let θ := z.2 - (z.1 : Real.Angle)
  (γ⁻¹ * (z.1 + K₀ * Real.Angle.sin θ), θ)

/-- Definitional equality for `zaslavskyInv`. -/
theorem zaslavskyInv_def (γ K₀ : ℝ) (z : ℝ × Real.Angle) :
    zaslavskyInv γ K₀ z =
      (γ⁻¹ * (z.1 + K₀ * Real.Angle.sin (z.2 - (z.1 : Real.Angle))), z.2 - (z.1 : Real.Angle)) :=
  rfl

/-- First (momentum) coordinate of `zaslavskyInv`. -/
@[simp, grind =]
theorem zaslavskyInv_fst (γ K₀ : ℝ) (z : ℝ × Real.Angle) :
    (zaslavskyInv γ K₀ z).1 = γ⁻¹ * (z.1 + K₀ * Real.Angle.sin (z.2 - (z.1 : Real.Angle))) :=
  rfl

/-- Second (angular) coordinate of `zaslavskyInv`. -/
@[simp, grind =]
theorem zaslavskyInv_snd (γ K₀ : ℝ) (z : ℝ × Real.Angle) :
    (zaslavskyInv γ K₀ z).2 = z.2 - (z.1 : Real.Angle) :=
  rfl

/-- For `γ ≠ 0`, `zaslavskyInv γ K₀` is a left inverse to `zaslavskyMap γ K₀`. -/
theorem zaslavskyMap_leftInverse {γ : ℝ} (hγ : γ ≠ 0) (K₀ : ℝ) :
    Function.LeftInverse (zaslavskyInv γ K₀) (zaslavskyMap γ K₀) := by
  intro z
  rcases z with ⟨p, θ⟩
  ext
  · simp [zaslavskyInv_def, zaslavskyMap_def, inv_mul_cancel_left₀ hγ]
  · simp [zaslavskyInv_def, zaslavskyMap_def]

/-- For `γ ≠ 0`, `zaslavskyInv γ K₀` is a right inverse to `zaslavskyMap γ K₀`. -/
theorem zaslavskyMap_rightInverse {γ : ℝ} (hγ : γ ≠ 0) (K₀ : ℝ) :
    Function.RightInverse (zaslavskyInv γ K₀) (zaslavskyMap γ K₀) := by
  intro z
  rcases z with ⟨p', θ'⟩
  ext
  · simp [zaslavskyInv_def, zaslavskyMap_def, mul_inv_cancel_left₀ hγ]
  · simp [zaslavskyInv_def, zaslavskyMap_def, mul_inv_cancel_left₀ hγ]

/-- For any nonzero dissipation `γ ≠ 0` (in particular for `γ > 0`), the Zaslavsky map
`zaslavskyMap γ K₀` is bijective on `ℝ × Real.Angle`. -/
theorem zaslavskyMap_bijective {γ : ℝ} (hγ : γ ≠ 0) (K₀ : ℝ) :
    Function.Bijective (zaslavskyMap γ K₀) :=
  ⟨(zaslavskyMap_leftInverse hγ K₀).injective, (zaslavskyMap_rightInverse hγ K₀).surjective⟩

end JacobianAndInverse

/-! ### Periodic orbits and average momentum quantization -/

section PeriodicOrbits

/-- Average momentum `\bar{p} := m⁻¹ ∑_{j=1}^m p(j)` over `m` steps. -/
@[expose]
noncomputable def avgMomentum (m : ℕ) (p : ℕ → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, p j

/-- Definitional equality for `avgMomentum`. -/
theorem avgMomentum_def (m : ℕ) (p : ℕ → ℝ) :
    avgMomentum m p = (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, p j :=
  rfl

/-- Telescoping angle increment along a Zaslavsky trajectory: if
`(p (t + 1), θ (t + 1)) = zaslavskyMap γ K₀ (p t, θ t)` for all `t`, then
`θ (t + m) - θ t = ((∑ j ∈ Finset.Icc 1 m, p (t + j) : ℝ) : Real.Angle)`. -/
theorem zaslavsky_orbit_angle_telescoping {γ K₀ : ℝ} {p : ℕ → ℝ} {θ : ℕ → Real.Angle}
    (horb : ∀ t : ℕ, (p (t + 1), θ (t + 1)) = zaslavskyMap γ K₀ (p t, θ t)) (t m : ℕ) :
    θ (t + m) - θ t = ((∑ j ∈ Finset.Icc 1 m, p (t + j) : ℝ) : Real.Angle) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep := congrArg Prod.snd (horb (t + m))
    have hpstep := congrArg Prod.fst (horb (t + m))
    simp only [zaslavskyMap_fst, zaslavskyMap_snd] at hstep hpstep
    rw [← hpstep] at hstep
    have hsum :
        ∑ j ∈ Finset.Icc 1 (m + 1), p (t + j) =
          (∑ j ∈ Finset.Icc 1 m, p (t + j)) + p (t + (m + 1)) :=
      Finset.sum_Icc_succ_top (Nat.succ_pos m) fun j ↦ p (t + j)
    have hangle : θ (t + (m + 1)) - θ t = (θ (t + m + 1) - θ (t + m)) + (θ (t + m) - θ t) := by
      rw [Nat.add_assoc, sub_add_sub_cancel]
    rw [hangle, hstep, add_sub_cancel_left, ih, hsum, Real.Angle.coe_add, add_comm,
      Nat.add_assoc]

/-- For `0 < m` and an `m`-periodic trajectory (`θ m = θ 0`) of the Zaslavsky map, the product
`m * avgMomentum m p` is an integer multiple of `2π`. -/
theorem avgMomentum_periodic_mul_two_pi {γ K₀ : ℝ} {p : ℕ → ℝ} {θ : ℕ → Real.Angle}
    (horb : ∀ t : ℕ, (p (t + 1), θ (t + 1)) = zaslavskyMap γ K₀ (p t, θ t))
    {m : ℕ} (hm : 0 < m) (hper : θ m = θ 0) :
    ∃ k : ℤ, (m : ℝ) * avgMomentum m p = 2 * Real.pi * k := by
  have htel := zaslavsky_orbit_angle_telescoping horb 0 m
  simp only [zero_add, hper, sub_self] at htel
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp htel.symm
  refine ⟨k, ?_⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [avgMomentum_def, mul_inv_cancel_left₀ hm0, ← hk, zsmul_eq_mul, mul_comm]

end PeriodicOrbits

/-! ### Fixed points and radial momentum cone bound -/

section FixedPoints

/-- Characterization of fixed points of the Zaslavsky map: `(p, θ)` is fixed if and only if
`p = 2 n π` and `K₀ sin θ = 2 n π (γ - 1)` for some integer `n : ℤ`. -/
theorem zaslavskyMap_fixedPoint_iff (γ K₀ p : ℝ) (θ : Real.Angle) :
    zaslavskyMap γ K₀ (p, θ) = (p, θ) ↔
      ∃ n : ℤ, p = 2 * n * Real.pi ∧ K₀ * Real.Angle.sin θ = 2 * n * Real.pi * (γ - 1) := by
  rw [zaslavskyMap_def, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hθ⟩
    rw [hp, add_eq_left] at hθ
    obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp hθ
    have hpn : p = 2 * (n : ℝ) * Real.pi := by
      rw [← hn, zsmul_eq_mul]
      ring
    refine ⟨n, hpn, ?_⟩
    rw [hpn] at hp
    linarith [show γ * (2 * (n : ℝ) * Real.pi) - 2 * (n : ℝ) * Real.pi =
      2 * (n : ℝ) * Real.pi * (γ - 1) by ring]
  · rintro ⟨n, hp, hsin⟩
    have hp' : γ * p - K₀ * Real.Angle.sin θ = p := by
      rw [hp, hsin]
      ring
    refine ⟨hp', ?_⟩
    rw [hp', hp]
    have hcoe : ((2 * (n : ℝ) * Real.pi : ℝ) : Real.Angle) = 0 := by
      have hmul : (2 * (n : ℝ) * Real.pi : ℝ) = n • (2 * Real.pi) := by
        rw [zsmul_eq_mul]
        ring
      rw [hmul, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi, smul_zero]
    rw [hcoe, add_zero]

/-- Radial momentum cone bound: for `γ < 1`, every fixed point `(p, θ)` of
`zaslavskyMap γ K₀` satisfies `|p| ≤ |K₀| / (1 - γ)`. -/
theorem zaslavsky_fixedPoint_momentum_cone {γ K₀ p : ℝ} {θ : Real.Angle}
    (hγ1 : γ < 1) (hfix : zaslavskyMap γ K₀ (p, θ) = (p, θ)) :
    |p| ≤ |K₀| / (1 - γ) := by
  obtain ⟨n, hp, hsin⟩ := (zaslavskyMap_fixedPoint_iff γ K₀ p θ).mp hfix
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hrel : p * (1 - γ) = -(K₀ * Real.Angle.sin θ) := by
    rw [hp, hsin]
    ring
  have habs : |p| * (1 - γ) = |K₀| * |Real.Angle.sin θ| := by
    calc
      |p| * (1 - γ) = |p| * |1 - γ| := by rw [abs_of_pos h1γ]
      _ = |p * (1 - γ)| := (abs_mul p (1 - γ)).symm
      _ = |-(K₀ * Real.Angle.sin θ)| := by rw [hrel]
      _ = |K₀| * |Real.Angle.sin θ| := by rw [abs_neg, abs_mul]
  have hsin_le : |Real.Angle.sin θ| ≤ 1 := by
    have hsq : Real.Angle.sin θ ^ 2 ≤ 1 := by
      linarith [Real.Angle.cos_sq_add_sin_sq θ, sq_nonneg (Real.Angle.cos θ)]
    nlinarith [abs_nonneg (Real.Angle.sin θ), sq_abs (Real.Angle.sin θ)]
  refine (le_div_iff₀ h1γ).mpr ?_
  rw [habs]
  simpa using mul_le_mul_of_nonneg_left hsin_le (abs_nonneg K₀)

end FixedPoints

/-! ### Jacobian characteristic equation, fold and period-doubling bifurcations -/

section Bifurcations

/-- Characteristic determinant `det (μ I - J)` of the complexified Jacobian matrix
`(zaslavskyJacMat γ K₀ θ).map Complex.ofReal` for `μ : ℂ` equals the quadratic polynomial
`μ ^ 2 - ((γ + 1 - K₀ * Real.cos θ : ℝ) : ℂ) * μ + (γ : ℂ)`. -/
theorem det_scalar_sub_zaslavskyJacMat (γ K₀ θ : ℝ) (μ : ℂ) :
    Matrix.det (Matrix.scalar (Fin 2) μ - (zaslavskyJacMat γ K₀ θ).map Complex.ofReal) =
      μ ^ 2 - ((γ + 1 - K₀ * Real.cos θ : ℝ) : ℂ) * μ + (γ : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [zaslavskyJacMat_apply]
  ring

/-- Characteristic equation for complex eigenvalues/multipliers `μ : ℂ` of
`zaslavskyJacMat γ K₀ θ`: `det (μ I - J) = 0` holds if and only if
`μ ^ 2 - ((γ + 1 - K₀ * Real.cos θ : ℝ) : ℂ) * μ + (γ : ℂ) = 0`. -/
theorem zaslavskyJacMat_charpoly (γ K₀ θ : ℝ) (μ : ℂ) :
    Matrix.det (Matrix.scalar (Fin 2) μ - (zaslavskyJacMat γ K₀ θ).map Complex.ofReal) = 0 ↔
      μ ^ 2 - ((γ + 1 - K₀ * Real.cos θ : ℝ) : ℂ) * μ + (γ : ℂ) = 0 := by
  rw [det_scalar_sub_zaslavskyJacMat]

/-- Real specialization of the characteristic determinant `det (μ I - J)` for `μ : ℝ`. -/
theorem det_scalar_sub_zaslavskyJacMat_real (γ K₀ θ μ : ℝ) :
    Matrix.det (Matrix.scalar (Fin 2) μ - zaslavskyJacMat γ K₀ θ) =
      μ ^ 2 - (γ + 1 - K₀ * Real.cos θ) * μ + γ := by
  rw [Matrix.det_fin_two]
  simp [zaslavskyJacMat_apply]
  ring

/-- Real specialization of the characteristic equation `det (μ I - J) = 0` for `μ : ℝ`. -/
theorem zaslavskyJacMat_charpoly_real (γ K₀ θ μ : ℝ) :
    Matrix.det (Matrix.scalar (Fin 2) μ - zaslavskyJacMat γ K₀ θ) = 0 ↔
      μ ^ 2 - (γ + 1 - K₀ * Real.cos θ) * μ + γ = 0 := by
  rw [det_scalar_sub_zaslavskyJacMat_real]

/-- Bridge connecting the fold Jacobian determinant condition `det (1 • I - J) = 0` at
`θ_real : ℝ` to the `μ = 1` characteristic equation on `(θ_real : Real.Angle)`. -/
theorem zaslavskyJacMat_det_one_sub_iff (γ K₀ θ_real : ℝ) :
    Matrix.det (Matrix.scalar (Fin 2) (1 : ℝ) - zaslavskyJacMat γ K₀ θ_real) = 0 ↔
      1 ^ 2 - (γ + 1 - K₀ * Real.Angle.cos (θ_real : Real.Angle)) * 1 + γ = 0 := by
  rw [zaslavskyJacMat_charpoly_real, Real.Angle.cos_coe]

/-- Bridge connecting the period-doubling Jacobian determinant condition
`det ((-1) • I - J) = 0` at `θ_real : ℝ` to the `μ = -1` characteristic equation on
`(θ_real : Real.Angle)`. -/
theorem zaslavskyJacMat_det_neg_one_sub_iff (γ K₀ θ_real : ℝ) :
    Matrix.det (Matrix.scalar (Fin 2) (-1 : ℝ) - zaslavskyJacMat γ K₀ θ_real) = 0 ↔
      (-1 : ℝ) ^ 2 - (γ + 1 - K₀ * Real.Angle.cos (θ_real : Real.Angle)) * (-1) + γ = 0 := by
  rw [zaslavskyJacMat_charpoly_real, Real.Angle.cos_coe]

/-- Critical nonlinearity parameter `K₀^{fold, n} = 2 n π (1 - γ)` (up to sign) for the
fold bifurcation on the `n`-th fixed-point branch. -/
@[expose]
noncomputable def foldCritParam (γ : ℝ) (n : ℤ) : ℝ :=
  2 * (n : ℝ) * Real.pi * (1 - γ)

/-- Definitional equality for `foldCritParam`. -/
theorem foldCritParam_def (γ : ℝ) (n : ℤ) :
    foldCritParam γ n = 2 * (n : ℝ) * Real.pi * (1 - γ) :=
  rfl

/-- At `K₀ ≠ 0`, the fold bifurcation multiplier condition `μ = 1` in the characteristic
equation holds if and only if `Real.Angle.cos θ = 0`. -/
theorem zaslavsky_fold_cond_iff {γ K₀ : ℝ} {θ : Real.Angle} (hK : K₀ ≠ 0) :
    1 ^ 2 - (γ + 1 - K₀ * Real.Angle.cos θ) * 1 + γ = 0 ↔ Real.Angle.cos θ = 0 := by
  have hlin : 1 ^ 2 - (γ + 1 - K₀ * Real.Angle.cos θ) * 1 + γ = K₀ * Real.Angle.cos θ := by ring
  rw [hlin, mul_eq_zero, or_iff_right hK]

/-- Analytical fold bifurcation (`μ = 1`) along the `n`-th fixed-point branch `p = 2 n π`,
`K₀ sin θ = 2 n π (γ - 1)` for `K₀ ≠ 0`: forces `cos θ = 0` (`sin θ = ±1`),
`K₀ = ± foldCritParam γ n`, and (when `γ ≠ 1`) `p = ∓ K₀ / (1 - γ)`. -/
theorem zaslavsky_fold_bifurcation {γ K₀ p : ℝ} {θ : Real.Angle} {n : ℤ}
    (hp : p = 2 * (n : ℝ) * Real.pi)
    (hsin : K₀ * Real.Angle.sin θ = 2 * (n : ℝ) * Real.pi * (γ - 1))
    (hK : K₀ ≠ 0)
    (hfold : 1 ^ 2 - (γ + 1 - K₀ * Real.Angle.cos θ) * 1 + γ = 0) :
    Real.Angle.cos θ = 0 ∧
      (Real.Angle.sin θ = 1 ∨ Real.Angle.sin θ = -1) ∧
      (K₀ = foldCritParam γ n ∨ K₀ = -foldCritParam γ n) ∧
      (γ ≠ 1 → p = -K₀ / (1 - γ) ∨ p = K₀ / (1 - γ)) := by
  have hcos : Real.Angle.cos θ = 0 := (zaslavsky_fold_cond_iff hK).mp hfold
  have hsin_sq : Real.Angle.sin θ ^ 2 = 1 := by
    have hpyth := Real.Angle.cos_sq_add_sin_sq θ
    rw [hcos] at hpyth
    linarith
  have hsin_pm : Real.Angle.sin θ = 1 ∨ Real.Angle.sin θ = -1 := sq_eq_one_iff.mp hsin_sq
  have hK_pm : K₀ = foldCritParam γ n ∨ K₀ = -foldCritParam γ n := by
    rcases hsin_pm with h1 | hm1
    · right
      rw [h1, mul_one] at hsin
      rw [foldCritParam_def]
      linarith [show 2 * (n : ℝ) * Real.pi * (γ - 1) =
        -(2 * (n : ℝ) * Real.pi * (1 - γ)) by ring]
    · left
      rw [hm1, mul_neg, mul_one] at hsin
      rw [foldCritParam_def]
      linarith [show 2 * (n : ℝ) * Real.pi * (γ - 1) =
        -(2 * (n : ℝ) * Real.pi * (1 - γ)) by ring]
  refine ⟨hcos, hsin_pm, hK_pm, ?_⟩
  intro hγ1
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
  rcases hK_pm with hpos | hneg
  · right
    rw [hp, hpos, foldCritParam_def, mul_div_cancel_right₀ _ h1γ]
  · left
    rw [hp, hneg, foldCritParam_def]
    field_simp

/-- Fold bifurcation along the `n`-th fixed-point branch formulated directly from the
Jacobian characteristic determinant `det (1 • I - zaslavskyJacMat γ K₀ θ_real) = 0`. -/
theorem zaslavsky_fold_bifurcation_of_charpoly {γ K₀ p θ_real : ℝ} {n : ℤ}
    (hp : p = 2 * (n : ℝ) * Real.pi)
    (hsin : K₀ * Real.Angle.sin (θ_real : Real.Angle) = 2 * (n : ℝ) * Real.pi * (γ - 1))
    (hK : K₀ ≠ 0)
    (hfold : Matrix.det (Matrix.scalar (Fin 2) (1 : ℝ) - zaslavskyJacMat γ K₀ θ_real) = 0) :
    Real.Angle.cos (θ_real : Real.Angle) = 0 ∧
      (Real.Angle.sin (θ_real : Real.Angle) = 1 ∨
        Real.Angle.sin (θ_real : Real.Angle) = -1) ∧
      (K₀ = foldCritParam γ n ∨ K₀ = -foldCritParam γ n) ∧
      (γ ≠ 1 → p = -K₀ / (1 - γ) ∨ p = K₀ / (1 - γ)) :=
  zaslavsky_fold_bifurcation hp hsin hK ((zaslavskyJacMat_det_one_sub_iff γ K₀ θ_real).mp hfold)

/-- Critical nonlinearity parameter `K₀^{PD, n} = 2 √((1 + γ)² + (1 - γ)² n² π²)` (up to sign)
for the period-doubling bifurcation on the `n`-th fixed-point branch. -/
@[expose]
noncomputable def pdCritParam (γ : ℝ) (n : ℤ) : ℝ :=
  2 * Real.sqrt ((1 + γ) ^ 2 + (1 - γ) ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2)

/-- Definitional equality for `pdCritParam`. -/
theorem pdCritParam_def (γ : ℝ) (n : ℤ) :
    pdCritParam γ n = 2 * Real.sqrt ((1 + γ) ^ 2 + (1 - γ) ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2) :=
  rfl

/-- The period-doubling multiplier condition `μ = -1` in the characteristic equation holds if
and only if `K₀ * Real.Angle.cos θ = 2 * (1 + γ)`. -/
theorem zaslavsky_pd_cond_iff (γ K₀ : ℝ) (θ : Real.Angle) :
    (-1 : ℝ) ^ 2 - (γ + 1 - K₀ * Real.Angle.cos θ) * (-1) + γ = 0 ↔
      K₀ * Real.Angle.cos θ = 2 * (1 + γ) := by
  constructor <;> intro h <;> linarith

/-- Angular `Real.arccos` characterization at the period-doubling bifurcation (`μ = -1`): for
`0 < K₀`, `θ = ± Real.arccos (2 * (1 + γ) / K₀)` in `Real.Angle`, and when `0 < n` and
`γ < 1`, the fixed-point sine sign forces `θ = -(Real.arccos (2 * (1 + γ) / K₀) : Real.Angle)`
and rules out `+(Real.arccos (2 * (1 + γ) / K₀) : Real.Angle)`. -/
theorem zaslavsky_pd_bifurcation_arccos {γ K₀ : ℝ} {θ : Real.Angle} {n : ℤ}
    (hsin : K₀ * Real.Angle.sin θ = 2 * (n : ℝ) * Real.pi * (γ - 1))
    (hpd : (-1 : ℝ) ^ 2 - (γ + 1 - K₀ * Real.Angle.cos θ) * (-1) + γ = 0)
    (hK0 : 0 < K₀) :
    (θ = (Real.arccos (2 * (1 + γ) / K₀) : Real.Angle) ∨
        θ = -(Real.arccos (2 * (1 + γ) / K₀) : Real.Angle)) ∧
      (0 < n → γ < 1 →
        θ = -(Real.arccos (2 * (1 + γ) / K₀) : Real.Angle) ∧
          θ ≠ (Real.arccos (2 * (1 + γ) / K₀) : Real.Angle)) := by
  have hcos_mul : K₀ * Real.Angle.cos θ = 2 * (1 + γ) := (zaslavsky_pd_cond_iff γ K₀ θ).mp hpd
  have hcos : Real.Angle.cos θ = 2 * (1 + γ) / K₀ := by
    refine (eq_div_iff hK0.ne').mpr ?_
    linarith [show Real.Angle.cos θ * K₀ = K₀ * Real.Angle.cos θ by ring]
  have hcos_sq : Real.Angle.cos θ ^ 2 ≤ 1 := by
    linarith [Real.Angle.cos_sq_add_sin_sq θ, sq_nonneg (Real.Angle.sin θ)]
  have hcos_abs : |Real.Angle.cos θ| ≤ 1 := by
    nlinarith [abs_nonneg (Real.Angle.cos θ), sq_abs (Real.Angle.cos θ)]
  have hx_bd : -1 ≤ 2 * (1 + γ) / K₀ ∧ 2 * (1 + γ) / K₀ ≤ 1 := by
    rw [← hcos]
    exact abs_le.mp hcos_abs
  have hcos_eq : Real.Angle.cos θ = Real.cos (Real.arccos (2 * (1 + γ) / K₀)) := by
    rw [Real.cos_arccos hx_bd.1 hx_bd.2, hcos]
  have hpm : θ = (Real.arccos (2 * (1 + γ) / K₀) : Real.Angle) ∨
      θ = -(Real.arccos (2 * (1 + γ) / K₀) : Real.Angle) :=
    Real.Angle.cos_eq_real_cos_iff_eq_or_eq_neg.mp hcos_eq
  refine ⟨hpm, ?_⟩
  intro hn hγ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn
  have hγ_neg : γ - 1 < 0 := sub_neg.mpr hγ1
  have hsin_neg : K₀ * Real.Angle.sin θ < 0 := by
    rw [hsin]
    exact mul_neg_of_pos_of_neg (by positivity) hγ_neg
  have hne : θ ≠ (Real.arccos (2 * (1 + γ) / K₀) : Real.Angle) := by
    intro hpos
    rw [hpos, Real.Angle.sin_coe, Real.sin_arccos] at hsin_neg
    have hnonneg : 0 ≤ K₀ * Real.sqrt (1 - (2 * (1 + γ) / K₀) ^ 2) := by positivity
    linarith
  exact ⟨hpm.resolve_left hne, hne⟩

/-- Analytical period-doubling bifurcation (`μ = -1`) along the `n`-th fixed-point branch
`p = 2 n π`, `K₀ sin θ = 2 n π (γ - 1)`: forces `K₀ cos θ = 2 (1 + γ)`,
`K₀² = 4 ((1 + γ)² + (1 - γ)² n² π²)`, `K₀ = ± pdCritParam γ n`, the explicit branch formulas
`p² = (K₀² - 4 (1 + γ)²) / (1 - γ)²` (for `γ < 1`) and `cos θ = 2 (1 + γ) / K₀` (for `0 < K₀`),
and `θ = ± Real.arccos (2 (1 + γ) / K₀)` with the negative sign forced when `0 < n` and
`γ < 1`. -/
theorem zaslavsky_pd_bifurcation {γ K₀ p : ℝ} {θ : Real.Angle} {n : ℤ}
    (hp : p = 2 * (n : ℝ) * Real.pi)
    (hsin : K₀ * Real.Angle.sin θ = 2 * (n : ℝ) * Real.pi * (γ - 1))
    (hpd : (-1 : ℝ) ^ 2 - (γ + 1 - K₀ * Real.Angle.cos θ) * (-1) + γ = 0) :
    K₀ * Real.Angle.cos θ = 2 * (1 + γ) ∧
      K₀ ^ 2 = 4 * ((1 + γ) ^ 2 + (1 - γ) ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2) ∧
      (K₀ = pdCritParam γ n ∨ K₀ = -pdCritParam γ n) ∧
      (γ < 1 → p ^ 2 = (K₀ ^ 2 - 4 * (1 + γ) ^ 2) / (1 - γ) ^ 2) ∧
      (0 < K₀ → Real.Angle.cos θ = 2 * (1 + γ) / K₀) ∧
      (0 < K₀ →
        θ = (Real.arccos (2 * (1 + γ) / K₀) : Real.Angle) ∨
          θ = -(Real.arccos (2 * (1 + γ) / K₀) : Real.Angle)) ∧
      (0 < n → γ < 1 → 0 < K₀ →
        θ = -(Real.arccos (2 * (1 + γ) / K₀) : Real.Angle) ∧
          θ ≠ (Real.arccos (2 * (1 + γ) / K₀) : Real.Angle)) := by
  have hcos : K₀ * Real.Angle.cos θ = 2 * (1 + γ) :=
    (zaslavsky_pd_cond_iff γ K₀ θ).mp hpd
  have hK_sq : K₀ ^ 2 = 4 * ((1 + γ) ^ 2 + (1 - γ) ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2) := by
    calc
      K₀ ^ 2 = K₀ ^ 2 * (Real.Angle.cos θ ^ 2 + Real.Angle.sin θ ^ 2) := by
        rw [Real.Angle.cos_sq_add_sin_sq, mul_one]
      _ = (K₀ * Real.Angle.cos θ) ^ 2 + (K₀ * Real.Angle.sin θ) ^ 2 := by ring
      _ = (2 * (1 + γ)) ^ 2 + (2 * (n : ℝ) * Real.pi * (γ - 1)) ^ 2 := by rw [hcos, hsin]
      _ = 4 * ((1 + γ) ^ 2 + (1 - γ) ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2) := by ring
  have hpd_sq : pdCritParam γ n ^ 2 = K₀ ^ 2 := by
    have hnonneg : 0 ≤ (1 + γ) ^ 2 + (1 - γ) ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2 := by positivity
    rw [pdCritParam_def, mul_pow, Real.sq_sqrt hnonneg, hK_sq]
    ring
  have hK_pm : K₀ = pdCritParam γ n ∨ K₀ = -pdCritParam γ n :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hpd_sq.symm
  refine ⟨hcos, hK_sq, hK_pm, ?_, ?_, ?_, ?_⟩
  · intro hγ1
    have h1γ_sq : (1 - γ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hγ1.ne')
    refine (eq_div_iff h1γ_sq).mpr ?_
    rw [hp, hK_sq]
    ring
  · intro hK0
    refine (eq_div_iff hK0.ne').mpr ?_
    linarith [show Real.Angle.cos θ * K₀ = K₀ * Real.Angle.cos θ by ring]
  · intro hK0
    exact (zaslavsky_pd_bifurcation_arccos hsin hpd hK0).1
  · intro hn hγ1 hK0
    exact (zaslavsky_pd_bifurcation_arccos hsin hpd hK0).2 hn hγ1

/-- Period-doubling bifurcation along the `n`-th fixed-point branch formulated directly from the
Jacobian characteristic determinant `det ((-1) • I - zaslavskyJacMat γ K₀ θ_real) = 0`. -/
theorem zaslavsky_pd_bifurcation_of_charpoly {γ K₀ p θ_real : ℝ} {n : ℤ}
    (hp : p = 2 * (n : ℝ) * Real.pi)
    (hsin : K₀ * Real.Angle.sin (θ_real : Real.Angle) = 2 * (n : ℝ) * Real.pi * (γ - 1))
    (hpd : Matrix.det (Matrix.scalar (Fin 2) (-1 : ℝ) - zaslavskyJacMat γ K₀ θ_real) = 0) :
    K₀ * Real.Angle.cos (θ_real : Real.Angle) = 2 * (1 + γ) ∧
      K₀ ^ 2 = 4 * ((1 + γ) ^ 2 + (1 - γ) ^ 2 * (n : ℝ) ^ 2 * Real.pi ^ 2) ∧
      (K₀ = pdCritParam γ n ∨ K₀ = -pdCritParam γ n) ∧
      (γ < 1 → p ^ 2 = (K₀ ^ 2 - 4 * (1 + γ) ^ 2) / (1 - γ) ^ 2) ∧
      (0 < K₀ → Real.Angle.cos (θ_real : Real.Angle) = 2 * (1 + γ) / K₀) ∧
      (0 < K₀ →
        (θ_real : Real.Angle) = (Real.arccos (2 * (1 + γ) / K₀) : Real.Angle) ∨
          (θ_real : Real.Angle) = -(Real.arccos (2 * (1 + γ) / K₀) : Real.Angle)) ∧
      (0 < n → γ < 1 → 0 < K₀ →
        (θ_real : Real.Angle) = -(Real.arccos (2 * (1 + γ) / K₀) : Real.Angle) ∧
          (θ_real : Real.Angle) ≠ (Real.arccos (2 * (1 + γ) / K₀) : Real.Angle)) :=
  zaslavsky_pd_bifurcation hp hsin ((zaslavskyJacMat_det_neg_one_sub_iff γ K₀ θ_real).mp hpd)

/-- Concrete counterexample showing that the `n = 1` (`p = 2π > 0`) period-doubling fixed point
at `γ = 4 / 5` lies at `θ = -Real.arccos (2 * (1 + γ) / K₀)` rather than `+Real.arccos (...)`:
at `K₀ = pdCritParam (4 / 5) 1`, `(2π, -arccos (...))` is a fixed point satisfying the `μ = -1`
Jacobian characteristic condition, whereas `θ ≠ +arccos (...)` and `(2π, +arccos (...))` is not a
fixed point. -/
theorem zaslavsky_pd_arccos_sign_counterexample :
    let γ : ℝ := 4 / 5
    let K₀ : ℝ := pdCritParam γ 1
    let p : ℝ := 2 * Real.pi
    let θ_pos : Real.Angle := (Real.arccos (2 * (1 + γ) / K₀) : Real.Angle)
    let θ : Real.Angle := -θ_pos
    zaslavskyMap γ K₀ (p, θ) = (p, θ) ∧
      Matrix.det
        (Matrix.scalar (Fin 2) (-1 : ℝ) -
          zaslavskyJacMat γ K₀ (-Real.arccos (2 * (1 + γ) / K₀))) = 0 ∧
      ((-1 : ℝ) ^ 2 - (γ + 1 - K₀ * Real.Angle.cos θ) * (-1) + γ = 0) ∧
      θ ≠ θ_pos ∧
      zaslavskyMap γ K₀ (p, θ_pos) ≠ (p, θ_pos) := by
  set γ : ℝ := 4 / 5
  set K₀ : ℝ := pdCritParam γ 1
  set p : ℝ := 2 * Real.pi
  set x : ℝ := 2 * (1 + γ) / K₀
  set θ_pos : Real.Angle := (Real.arccos x : Real.Angle)
  set θ : Real.Angle := -θ_pos
  have hinside_pos : 0 < (1 + γ) ^ 2 + (1 - γ) ^ 2 * ((1 : ℤ) : ℝ) ^ 2 * Real.pi ^ 2 := by
    have hγ_pos : 0 < 1 + γ := by norm_num [γ]
    positivity
  have hK0_pos : 0 < K₀ := by
    rw [show K₀ = pdCritParam γ 1 from rfl, pdCritParam_def]
    positivity
  have hK0_sq : K₀ ^ 2 = 4 * ((1 + γ) ^ 2 + (1 - γ) ^ 2 * Real.pi ^ 2) := by
    rw [show K₀ = pdCritParam γ 1 from rfl, pdCritParam_def, mul_pow,
      Real.sq_sqrt hinside_pos.le]
    ring
  have hx_nonneg : 0 ≤ x := by
    have hnum : 0 ≤ 2 * (1 + γ) := by norm_num [γ]
    exact div_nonneg hnum hK0_pos.le
  have hx_le_one : x ≤ 1 := by
    have hpi2 : 0 < 4 * (1 - γ) ^ 2 * Real.pi ^ 2 := by
      have h1γ : 0 < 1 - γ := by norm_num [γ]
      positivity
    have hlt_sq : (2 * (1 + γ)) ^ 2 < K₀ ^ 2 := by linarith
    have hnum_nonneg : 0 ≤ 2 * (1 + γ) := by norm_num [γ]
    have hlt : 2 * (1 + γ) < K₀ := by nlinarith
    exact (div_le_one hK0_pos).mpr hlt.le
  have hx_ge_neg_one : -1 ≤ x := by linarith
  have hcos_pos : Real.Angle.cos θ_pos = x := by
    rw [show θ_pos = (Real.arccos x : Real.Angle) from rfl, Real.Angle.cos_coe,
      Real.cos_arccos hx_ge_neg_one hx_le_one]
  have hcos_neg : Real.Angle.cos θ = x := by
    rw [show θ = -θ_pos from rfl, Real.Angle.cos_neg, hcos_pos]
  have hpd_char : (-1 : ℝ) ^ 2 - (γ + 1 - K₀ * Real.Angle.cos θ) * (-1) + γ = 0 := by
    have hmul : K₀ * Real.Angle.cos θ = 2 * (1 + γ) := by
      rw [hcos_neg, show x = 2 * (1 + γ) / K₀ from rfl]
      exact mul_div_cancel₀ _ hK0_pos.ne'
    linarith
  have hpd_det : Matrix.det
      (Matrix.scalar (Fin 2) (-1 : ℝ) -
        zaslavskyJacMat γ K₀ (-Real.arccos (2 * (1 + γ) / K₀))) = 0 := by
    rw [zaslavskyJacMat_det_neg_one_sub_iff, Real.Angle.coe_neg]
    exact hpd_char
  have h1_sub_x2 : 1 - x ^ 2 = (2 * (1 - γ) * Real.pi / K₀) ^ 2 := by
    rw [show x = 2 * (1 + γ) / K₀ from rfl]
    field_simp [hK0_pos.ne']
    linarith
  have hsin_val : 2 * (1 - γ) * Real.pi / K₀ ≥ 0 := by
    have h1γ : 0 ≤ 1 - γ := by norm_num [γ]
    positivity
  have hsin_pos : K₀ * Real.Angle.sin θ_pos = 2 * (1 - γ) * Real.pi := by
    rw [show θ_pos = (Real.arccos x : Real.Angle) from rfl, Real.Angle.sin_coe, Real.sin_arccos,
      h1_sub_x2, Real.sqrt_sq hsin_val]
    exact mul_div_cancel₀ _ hK0_pos.ne'
  have hsin_neg : K₀ * Real.Angle.sin θ = 2 * ((1 : ℤ) : ℝ) * Real.pi * (γ - 1) := by
    rw [show θ = -θ_pos from rfl, Real.Angle.sin_neg, mul_neg, hsin_pos]
    push_cast
    ring
  have hfix : zaslavskyMap γ K₀ (p, θ) = (p, θ) := by
    refine (zaslavskyMap_fixedPoint_iff γ K₀ p θ).mpr ⟨1, ?_, hsin_neg⟩
    push_cast
    ring
  have h2pi_pos : 0 < 2 * (1 - γ) * Real.pi := by
    have h1γ : 0 < 1 - γ := by norm_num [γ]
    positivity
  have hθ_ne : θ ≠ θ_pos := by
    intro heq
    have hsin_eq := congrArg (fun a ↦ K₀ * Real.Angle.sin a) heq
    rw [hsin_neg, hsin_pos] at hsin_eq
    push_cast at hsin_eq
    linarith
  have hpos_not_fix : zaslavskyMap γ K₀ (p, θ_pos) ≠ (p, θ_pos) := by
    intro hbad
    have hfst := congrArg Prod.fst hbad
    simp only [zaslavskyMap_fst] at hfst
    rw [hsin_pos] at hfst
    have hp_val : p = 2 * Real.pi := rfl
    rw [hp_val] at hfst
    have hbad_pi : 2 * (1 - γ) * Real.pi = -2 * (1 - γ) * Real.pi := by linarith
    linarith
  exact ⟨hfix, hpd_det, hpd_char, hθ_ne, hpos_not_fix⟩

end Bifurcations

end Papers.arxiv_2503_13331
