module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manuel Sánchez-Cerritos,
   "Choreographies with Dihedral Symmetry in the Planar $n$-Body Problem", arXiv:2511.14170,
   https://arxiv.org/abs/2511.14170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dihedral Symmetry, Rotating-Frame Reduction, and Uniform Separation

This module formalizes under standard Lean axioms the planar geometric operators, Newton's
$n$-body equations in inertial and uniformly rotating frames, topological winding numbers,
dihedrally symmetric choreographic configurations, and uniform pairwise separation bounds for the
homogeneous-potential planar $n$-body problem.

## Main declarations

* `planarJ`, `planarS`, `planarRot`: continuous linear symplectic rotation by $\pi/2$, axial
  reflection across the horizontal axis, and rotation by angle $\theta$ on
  `EuclideanSpace ℝ (Fin 2)`.
* `polarUnitVec`, `planeComplexLIE`: unit circle parameterization $(\cos s, \sin s)$ and real
  linear isometry `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` intertwining `planarJ`, `planarS`, and
  `planarRot` with multiplication by $i$, complex conjugation, and multiplication by $e^{i\theta}$.
* `norm_sub_planarRot_apply`, `polygonForceFactor`, `sum_sub_planarRot_div_rpow`: exact Euclidean
  chord-length formula $\|(I - R_\theta)v\| = 2\|v\|\,|\sin(\theta/2)|$ and regular $n$-gon central
  force identity summing to `(polygonForceFactor n α * ‖v‖ ^ (-(α + 2))) • v`.
* `IsInertialNBodySolution`, `IsRotatingNBodySolution`, `isInertialNBodySolution_planarRot_iff`:
  Newton's equations in inertial and rotating frames and their exact equivalence under
  $q_i(t) = R_{\Omega t} x_i(t)$ for $m > 0$.
* `HasPolarLiftWithWinding`, `winding_modEq_one_of_rot_shift`: continuous polar lift
  characterization of the winding number $W$ and arithmetic consequence $W \equiv 1 \pmod n$
  (hence $\gcd(W, n) = 1$) under $u(t + T/n) = R_{2\pi/n} u(t)$.
* `dihedralBodyConfig`, `choreoShiftPerm`, `subchoreoCoset`, `prop_gcd_coprime`,
  `prop_gcd_subchoreographies`: $(W, n)$-dihedral $n$-body configuration
  $q_i(t) = R_{2\pi i/n} u(t)$ and its orbit decomposition into $\gcd(W, n)$ disjoint
  sub-choreographies of size $n / \gcd(W, n)$ under $u(t + T/n) = R_{2\pi W/n} u(t)$.
* `polarCurve`, `literalPolarChoreo`, `dihedralPolarChoreo`,
  `uniform_sep_literalPolarChoreo_of_odd`, `uniform_sep_dihedralPolarChoreo`,
  `collision_exclusion_dihedralBodyConfig`: uniform separation bound $2 r_* \sin(\pi/n)$ and
  collision exclusion.

## Source correspondence

* Equation `(eq:newton)` (`FinalMawhin.tex`, lines 188–191): `IsInertialNBodySolution`.
* Operators $J$, $S$, $R_\theta$ (`FinalMawhin.tex`, lines 196–201): `planarJ`, `planarS`,
  `planarRot`, `planarS_planarJ_planarS`.
* Winding number (`FinalMawhin.tex`, lines 227–232) and Remark 2.2 (`rem:spectral-XDn`,
  lines 287–311): `HasPolarLiftWithWinding`, `hasPolarLiftWithWinding_circular`,
  `winding_modEq_one_of_rot_shift`, `winding_gcd_eq_one_of_rot_shift`.
* Proposition 2.1 (`prop:gcd`, `FinalMawhin.tex`, lines 252–271): `prop_gcd_coprime`,
  `prop_gcd_subchoreographies`.
* Equation `(eq:rotating)` (`FinalMawhin.tex`, lines 346–352): `IsRotatingNBodySolution`,
  `isInertialNBodySolution_planarRot_iff`.
* Proposition 2.3 (`prop:uniform-sep-W`, `FinalMawhin.tex`, lines 398–439):
  `uniform_sep_literalPolarChoreo_of_odd`, `uniform_sep_dihedralPolarChoreo`.
* Corollary 2.4 (`FinalMawhin.tex`, lines 446–453): `collision_exclusion_dihedralBodyConfig`.

## Formalization Notes

* **Double-rotation in `(eq:choreo)` / Proposition 2.1 (`prop:gcd`)**: In `arXiv:2511.14170v1`
  (lines 205–207, 218, and 252–271), combining $u(t + T/n) = R_{2\pi/n} u(t)$ with the literal
  ansatz $q_i(t) = R_{2\pi i/n} u(t + iT/n)$ yields $q_i(t) = R_{4\pi i/n} u(t)$ rather than a
  single time-shifted choreography, and forces $W \equiv 1 \pmod n$
  (`winding_modEq_one_of_rot_shift`), making $\gcd(W, n) > 1$ vacuous on that subspace. For
  $(n, W) = (4, 5)$ with $u(t) = (\cos 5t, \sin 5t)$, `literalChoreoConfig_collision_four_five`
  shows $q_2 = q_0$ and no $q_i$ equals $t \mapsto u(t + T/4)$. Using `dihedralBodyConfig`
  ($q_i(t) = R_{2\pi i/n} u(t)$) under the $(W, n)$-shift $u(t + T/n) = R_{2\pi W/n} u(t)$,
  `prop_gcd_coprime` and `prop_gcd_subchoreographies` establish both claims of Proposition 2.1
  sharply.
* **Double-rotation in Proposition 2.3 (`prop:uniform-sep-W`) for even $n$**: In
  `arXiv:2511.14170v1` (lines 408–428), $q_k(t) = R_{2\pi k/n} \gamma(Wt + 2\pi k/n)$ with
  $2\pi/n$-periodic $\rho$ simplifies to $R_{4\pi k/n} \gamma(Wt)$ rather than
  $R_{2\pi k/n} \gamma(Wt)$. For $n = 4$, $W = 1$, $\rho \equiv 1$, and $k = 2$,
  `literalPolarChoreo_collision_four` shows $q_2(t) = q_0(t)$ for all $t$. The literal statement
  holds for all odd $n \ge 3$ (`uniform_sep_literalPolarChoreo_of_odd`), and the single-rotation
  formulation `dihedralPolarChoreo` satisfies the sharp bound for all $n \ge 3$
  (`uniform_sep_dihedralPolarChoreo`).
-/

public section

open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2511_14170

/-! ### 1. Planar symplectic, reflection, and rotation operators -/

private noncomputable def planarJLinear :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

private theorem norm_planarJLinear (v : EuclideanSpace ℝ (Fin 2)) :
    ‖planarJLinear v‖ = ‖v‖ := by
  have hsq : ‖planarJLinear v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    change (-v 1) ^ 2 + (v 0) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Standard planar symplectic operator $J(v_0, v_1) = (-v_1, v_0)$, i.e. counterclockwise
rotation by $\pi / 2$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarJ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planarJLinear.mkContinuous 1 fun v ↦ by simp [norm_planarJLinear]

theorem planarJ_def (v : EuclideanSpace ℝ (Fin 2)) :
    planarJ v = WithLp.toLp 2 ![-v 1, v 0] := by
  rfl

@[simp, grind =]
theorem planarJ_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : planarJ v 0 = -v 1 := by
  rfl

@[simp, grind =]
theorem planarJ_apply_one (v : EuclideanSpace ℝ (Fin 2)) : planarJ v 1 = v 0 := by
  rfl

@[simp]
theorem planarJ_apply_planarJ (v : EuclideanSpace ℝ (Fin 2)) : planarJ (planarJ v) = -v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem planarJ_comp_planarJ :
    planarJ.comp planarJ = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i; fin_cases i <;> simp

@[simp]
theorem norm_planarJ_apply (v : EuclideanSpace ℝ (Fin 2)) : ‖planarJ v‖ = ‖v‖ :=
  norm_planarJLinear v

@[simp]
theorem inner_planarJ_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪planarJ v, v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

theorem inner_planarJ_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarJ u, v⟫_ℝ = -⟪u, planarJ v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]; simp

private noncomputable def planarSLinear :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 0, -v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

private theorem norm_planarSLinear (v : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSLinear v‖ = ‖v‖ := by
  have hsq : ‖planarSLinear v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    change (v 0) ^ 2 + (-v 1) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Axial reflection $S(v_0, v_1) = (v_0, -v_1)$ across the horizontal axis on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarS : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planarSLinear.mkContinuous 1 fun v ↦ by simp [norm_planarSLinear]

theorem planarS_def (v : EuclideanSpace ℝ (Fin 2)) :
    planarS v = WithLp.toLp 2 ![v 0, -v 1] := by
  rfl

@[simp, grind =]
theorem planarS_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : planarS v 0 = v 0 := by
  rfl

@[simp, grind =]
theorem planarS_apply_one (v : EuclideanSpace ℝ (Fin 2)) : planarS v 1 = -v 1 := by
  rfl

@[simp]
theorem planarS_apply_planarS (v : EuclideanSpace ℝ (Fin 2)) : planarS (planarS v) = v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem planarS_comp_planarS :
    planarS.comp planarS = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i; fin_cases i <;> simp

@[simp]
theorem norm_planarS_apply (v : EuclideanSpace ℝ (Fin 2)) : ‖planarS v‖ = ‖v‖ :=
  norm_planarSLinear v

/-- Axial reflection conjugates $J$ to $-J$: $S J S v = -J v$. -/
theorem planarS_planarJ_planarS (v : EuclideanSpace ℝ (Fin 2)) :
    planarS (planarJ (planarS v)) = -planarJ v := by
  ext i; fin_cases i <;> simp

/-- Operator identity $S \circ J \circ S = -J$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarS_comp_planarJ_comp_planarS :
    (planarS.comp planarJ).comp planarS = -planarJ := by
  ext v i; fin_cases i <;> simp

/-- Planar rotation $R_\theta = \cos\theta\,I + \sin\theta\,J$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRot (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + Real.sin θ • planarJ

theorem planarRot_def (θ : ℝ) :
    planarRot θ =
      Real.cos θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + Real.sin θ • planarJ := by
  rfl

theorem planarRot_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ v = Real.cos θ • v + Real.sin θ • planarJ v := by
  rfl

@[simp, grind =]
theorem planarRot_apply_zero (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := by
  simp [planarRot_apply, sub_eq_add_neg]

@[simp, grind =]
theorem planarRot_apply_one (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ v 1 = Real.cos θ * v 1 + Real.sin θ * v 0 := by
  simp [planarRot_apply]

@[simp]
theorem planarRot_zero : planarRot 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i; fin_cases i <;> simp

theorem planarRot_two_pi :
    planarRot (2 * Real.pi) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i; fin_cases i <;> simp

theorem planarRot_two_pi_mul_int (k : ℤ) :
    planarRot (2 * Real.pi * (k : ℝ)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
    simpa [mul_comm] using Real.cos_int_mul_two_pi k
  have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
    have h2 : 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [h2, Real.sin_int_mul_pi]
  ext v i; fin_cases i <;> simp [hcos, hsin]

theorem planarRot_add (θ₁ θ₂ : ℝ) :
    planarRot (θ₁ + θ₂) = (planarRot θ₁).comp (planarRot θ₂) := by
  ext v i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem planarRot_apply_add (θ₁ θ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot (θ₁ + θ₂) v = planarRot θ₁ (planarRot θ₂ v) := by
  rw [planarRot_add]; rfl

theorem planarRot_neg_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot (-θ) v = Real.cos θ • v - Real.sin θ • planarJ v := by
  simp [planarRot_apply, sub_eq_add_neg]

@[simp]
theorem planarRot_neg_planarRot (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot (-θ) (planarRot θ v) = v := by
  rw [← planarRot_apply_add, neg_add_cancel, planarRot_zero]; rfl

@[simp]
theorem planarRot_planarRot_neg (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ (planarRot (-θ) v) = v := by
  rw [← planarRot_apply_add, add_neg_cancel, planarRot_zero]; rfl

theorem planarRot_injective (θ : ℝ) : Function.Injective (planarRot θ) :=
  Function.LeftInverse.injective (planarRot_neg_planarRot θ)

@[simp]
theorem norm_planarRot_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖planarRot θ v‖ = ‖v‖ := by
  have hsq : ‖planarRot θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, planarRot_apply_zero, planarRot_apply_one]
    calc
      (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 + (Real.cos θ * v 1 + Real.sin θ * v 0) ^ 2 =
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem inner_planarRot (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarRot θ u, planarRot θ v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [planarRot_apply_zero, planarRot_apply_one, RCLike.inner_apply, conj_trivial]
  calc
    (Real.cos θ * v 0 - Real.sin θ * v 1) * (Real.cos θ * u 0 - Real.sin θ * u 1) +
        (Real.cos θ * v 1 + Real.sin θ * v 0) * (Real.cos θ * u 1 + Real.sin θ * u 0) =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 * u 0 + v 1 * u 1) := by ring
    _ = v 0 * u 0 + v 1 * u 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]

theorem planarRot_comm_planarJ (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ (planarJ v) = planarJ (planarRot θ v) := by
  ext i; fin_cases i <;> simp <;> ring

theorem planarS_planarRot_planarS (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarS (planarRot θ (planarS v)) = planarRot (-θ) v := by
  ext i; fin_cases i <;> simp; ring

/-- Unit circle vector $(\cos s, \sin s)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarUnitVec (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos s, Real.sin s]

theorem polarUnitVec_def (s : ℝ) : polarUnitVec s = WithLp.toLp 2 ![Real.cos s, Real.sin s] := by
  rfl

@[simp, grind =]
theorem polarUnitVec_apply_zero (s : ℝ) : polarUnitVec s 0 = Real.cos s := by rfl

@[simp, grind =]
theorem polarUnitVec_apply_one (s : ℝ) : polarUnitVec s 1 = Real.sin s := by rfl

@[simp]
theorem norm_polarUnitVec (s : ℝ) : ‖polarUnitVec s‖ = 1 := by
  have hsq : ‖polarUnitVec s‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem polarUnitVec_ne_zero (s : ℝ) : polarUnitVec s ≠ 0 := by
  intro h
  have hn := norm_polarUnitVec s
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem polarUnitVec_add_two_pi_mul_int (s : ℝ) (k : ℤ) :
    polarUnitVec (s + 2 * Real.pi * (k : ℝ)) = polarUnitVec s := by
  ext i; fin_cases i <;> simp [mul_comm (2 * Real.pi) (k : ℝ)]

theorem planarRot_polarUnitVec (θ s : ℝ) :
    planarRot θ (polarUnitVec s) = polarUnitVec (s + θ) := by
  ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem planarS_polarUnitVec (s : ℝ) : planarS (polarUnitVec s) = polarUnitVec (-s) := by
  ext i; fin_cases i <;> simp

theorem planarJ_polarUnitVec (s : ℝ) :
    planarJ (polarUnitVec s) = polarUnitVec (s + Real.pi / 2) := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

theorem hasDerivAt_polarUnitVec (s : ℝ) :
    HasDerivAt polarUnitVec (planarJ (polarUnitVec s)) s := by
  have h : HasDerivAt
      (fun t ↦ Real.cos t • WithLp.toLp 2 ![(1 : ℝ), 0] +
        Real.sin t • WithLp.toLp 2 ![(0 : ℝ), 1])
      ((-Real.sin s) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        Real.cos s • WithLp.toLp 2 ![(0 : ℝ), 1]) s :=
    ((Real.hasDerivAt_cos s).smul_const _).add ((Real.hasDerivAt_sin s).smul_const _)
  have hfun : (fun t ↦ Real.cos t • WithLp.toLp 2 ![(1 : ℝ), 0] +
      Real.sin t • WithLp.toLp 2 ![(0 : ℝ), 1]) = polarUnitVec := by
    ext t i; fin_cases i <;> simp
  have hval : (-Real.sin s) • WithLp.toLp 2 ![(1 : ℝ), 0] +
      Real.cos s • WithLp.toLp 2 ![(0 : ℝ), 1] = planarJ (polarUnitVec s) := by
    ext i; fin_cases i <;> simp
  rwa [hfun, hval] at h

theorem contDiff_polarUnitVec {k : ℕ∞ω} : ContDiff ℝ k polarUnitVec := by
  have hfun : polarUnitVec = fun t ↦
      Real.cos t • WithLp.toLp 2 ![(1 : ℝ), 0] + Real.sin t • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext t i; fin_cases i <;> simp
  rw [hfun]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- Canonical real linear isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` sending
$(v_0, v_1)$ to $v_0 + v_1 i$. -/
noncomputable def planeComplexLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun v := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' u v := by simp only [PiLp.add_apply, Complex.ofReal_add]; ring
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul, RingHom.id_apply,
      Complex.ofReal_mul]
    ring
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv z := Complex.re_add_im z
  norm_map' v := by
    change ‖(v 0 : ℂ) + (v 1 : ℂ) * Complex.I‖ = ‖v‖
    rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp

@[simp, grind =]
theorem planeComplexLIE_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeComplexLIE v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  rfl

@[simp, grind =]
theorem planeComplexLIE_symm_apply (z : ℂ) :
    planeComplexLIE.symm z = WithLp.toLp 2 ![z.re, z.im] := by
  rfl

theorem planeComplexLIE_planarJ (v : EuclideanSpace ℝ (Fin 2)) :
    planeComplexLIE (planarJ v) = Complex.I * planeComplexLIE v := by
  simp only [planeComplexLIE_apply, planarJ_apply_zero, planarJ_apply_one, Complex.ofReal_neg]
  linear_combination (v 1 : ℂ) * Complex.I_sq.symm

theorem planeComplexLIE_planarS (v : EuclideanSpace ℝ (Fin 2)) :
    planeComplexLIE (planarS v) = starRingEnd ℂ (planeComplexLIE v) := by
  simp [planeComplexLIE_apply]

theorem planeComplexLIE_planarRot (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planeComplexLIE (planarRot θ v) = Complex.exp ((θ : ℂ) * Complex.I) * planeComplexLIE v := by
  rw [Complex.exp_mul_I]
  simp only [planeComplexLIE_apply, planarRot_apply_zero, planarRot_apply_one,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  rw [(Complex.ofReal_cos θ).symm, (Complex.ofReal_sin θ).symm]
  linear_combination -(Real.sin θ : ℂ) * (v 1 : ℂ) * Complex.I_sq

/-- Exact Euclidean chord-length identity $\|(I - R_\theta) v\| = 2 \|v\| \, |\sin(\theta / 2)|$. -/
theorem norm_sub_planarRot_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v - planarRot θ v‖ = 2 * ‖v‖ * |Real.sin (θ / 2)| := by
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hsq : ‖v - planarRot θ v‖ ^ 2 = (2 * ‖v‖ * |Real.sin (θ / 2)|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, mul_pow, sq_abs,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, planarRot_apply_zero, planarRot_apply_one]
    calc
      (v 0 - (Real.cos θ * v 0 - Real.sin θ * v 1)) ^ 2 +
          (v 1 - (Real.cos θ * v 1 + Real.sin θ * v 0)) ^ 2 =
          ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = 2 * (1 - Real.cos θ) * (v 0 ^ 2 + v 1 ^ 2) := by
        rw [show (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 = 2 * (1 - Real.cos θ) by
          linarith [Real.cos_sq_add_sin_sq θ]]
      _ = 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2) * Real.sin (θ / 2) ^ 2 := by rw [hcos]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem norm_planarRot_sub_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖planarRot θ v - v‖ = 2 * ‖v‖ * |Real.sin (θ / 2)| := by
  rw [norm_sub_rev, norm_sub_planarRot_apply]

/-- Geometric central-force factor $\sum_{k=1}^{n-1} 2^{-(\alpha + 1)} \sin(\pi k / n)^{-\alpha}$
of a regular $n$-gon under a homogeneous potential of degree $-\alpha$. -/
noncomputable def polygonForceFactor (n : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 n, (2 : ℝ) ^ (-(α + 1)) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ (-α)

theorem polygonForceFactor_def (n : ℕ) (α : ℝ) :
    polygonForceFactor n α =
      ∑ k ∈ Finset.Ico 1 n,
        (2 : ℝ) ^ (-(α + 1)) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ (-α) := by
  rfl

private theorem sin_pi_mul_div_pos {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n) :
    0 < Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hk₁.trans hk₂.le)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk₁
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hn).mpr ?_)
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hk₂) Real.pi_pos

/-- Positivity of `polygonForceFactor n α` for $n \ge 2$ and all exponents $\alpha$. -/
theorem polygonForceFactor_pos {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    0 < polygonForceFactor n α := by
  rw [polygonForceFactor_def]
  refine Finset.sum_pos (fun k hk ↦ ?_) (Finset.nonempty_Ico.mpr (by omega))
  rw [Finset.mem_Ico] at hk
  exact mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_pos_of_pos (sin_pi_mul_div_pos hk.1 hk.2) _)

private theorem sum_Ico_sin_rpow_mul_sin_two_pi_eq_zero (n : ℕ) (α : ℝ) :
    ∑ k ∈ Finset.Ico 1 n,
        (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ (-(α + 2)) *
          Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ)) = 0 := by
  set S := ∑ k ∈ Finset.Ico 1 n,
    (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ (-(α + 2)) *
      Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ))
  have hrev : S = -S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ n - k)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        exact ⟨n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_Ico] at hk
    have hn : (n : ℝ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hk.1.trans hk.2.le)).ne'
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk.2.le
    have harg1 : Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) =
        Real.pi - Real.pi * (k : ℝ) / (n : ℝ) := by rw [hcast]; field_simp [hn]
    have harg2 : 2 * Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) =
        -(2 * Real.pi * (k : ℝ) / (n : ℝ)) + 2 * Real.pi := by
      rw [hcast]; field_simp [hn]; ring
    rw [harg1, Real.sin_pi_sub, harg2, Real.sin_add_two_pi, Real.sin_neg, mul_neg, neg_neg]
  linarith

/-- Exact regular $n$-gon gravitational sum identity: the pairwise homogeneous forces exerted on
vertex $v$ by its rotated copies $R_{2\pi k/n} v$ sum purely radially to
`polygonForceFactor n α * ‖v‖ ^ (-(α + 2)) • v`. -/
theorem sum_sub_planarRot_div_rpow (n : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ∑ k ∈ Finset.Ico 1 n,
        (‖v - planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) v‖ ^ (-(α + 2))) •
          (v - planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) v) =
      (polygonForceFactor n α * ‖v‖ ^ (-(α + 2))) • v := by
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      (‖v - planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) v‖ ^ (-(α + 2))) •
          (v - planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) v) =
        (((2 : ℝ) ^ (-(α + 1)) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ (-α)) *
          ‖v‖ ^ (-(α + 2))) • v -
        (((2 : ℝ) ^ (-(α + 2)) * ‖v‖ ^ (-(α + 2))) *
          ((Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ (-(α + 2)) *
            Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ)))) • planarJ v := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    set θ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
    set s := Real.sin (Real.pi * (k : ℝ) / (n : ℝ))
    have hs : 0 < s := sin_pi_mul_div_pos hk.1 hk.2
    have hnorm : ‖v - planarRot θ v‖ = (2 * s) * ‖v‖ := by
      rw [norm_sub_planarRot_apply, show θ / 2 = Real.pi * (k : ℝ) / (n : ℝ) by dsimp [θ]; ring,
        abs_of_pos hs]
      ring
    have hrpow : ‖v - planarRot θ v‖ ^ (-(α + 2)) =
        (2 : ℝ) ^ (-(α + 2)) * s ^ (-(α + 2)) * ‖v‖ ^ (-(α + 2)) := by
      rw [hnorm, Real.mul_rpow (by positivity) (norm_nonneg v), Real.mul_rpow zero_le_two hs.le]
    have hcos : 1 - Real.cos θ = 2 * s ^ 2 := by
      rw [show θ = 2 * (Real.pi * (k : ℝ) / (n : ℝ)) by dsimp [θ]; ring, Real.cos_two_mul]
      dsimp [s]
      linarith [Real.cos_sq_add_sin_sq (Real.pi * (k : ℝ) / (n : ℝ))]
    have hvsub : v - planarRot θ v = (1 - Real.cos θ) • v - Real.sin θ • planarJ v := by
      ext i; fin_cases i <;> simp [planarRot_apply] <;> ring
    have hexp2 : (2 : ℝ) ^ (-(α + 2)) * 2 = (2 : ℝ) ^ (-(α + 1)) := by
      calc
        (2 : ℝ) ^ (-(α + 2)) * 2 = (2 : ℝ) ^ (-(α + 2)) * (2 : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (-(α + 2) + 1) := (Real.rpow_add two_pos _ _).symm
        _ = (2 : ℝ) ^ (-(α + 1)) := by congr 1; ring
    have hexps : s ^ (-(α + 2)) * s ^ 2 = s ^ (-α) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]; congr 1; push_cast; ring
    rw [hrpow, hvsub, smul_sub, smul_smul, smul_smul, hcos]
    congr 1
    · congr 1
      calc
        (2 : ℝ) ^ (-(α + 2)) * s ^ (-(α + 2)) * ‖v‖ ^ (-(α + 2)) * (2 * s ^ 2) =
            ((2 : ℝ) ^ (-(α + 2)) * 2) * (s ^ (-(α + 2)) * s ^ 2) * ‖v‖ ^ (-(α + 2)) := by ring
        _ = (2 : ℝ) ^ (-(α + 1)) * s ^ (-α) * ‖v‖ ^ (-(α + 2)) := by rw [hexp2, hexps]
    · congr 1; ring
  have hsumJ : ∑ k ∈ Finset.Ico 1 n,
      (((2 : ℝ) ^ (-(α + 2)) * ‖v‖ ^ (-(α + 2))) *
        ((Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ (-(α + 2)) *
          Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ)))) = 0 := by
    rw [← Finset.mul_sum, sum_Ico_sin_rpow_mul_sin_two_pi_eq_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
    hsumJ, zero_smul, sub_zero, ← Finset.sum_mul, ← polygonForceFactor_def]

theorem sum_planarRot_sub_smul_div_rpow (n : ℕ) (m α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ∑ k ∈ Finset.Ico 1 n,
        (m / ‖planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) v - v‖ ^ (α + 2)) •
          (planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) v - v) =
      -((m * polygonForceFactor n α / ‖v‖ ^ (α + 2)) • v) := by
  have hcongr : ∀ k ∈ Finset.Ico 1 n,
      (m / ‖planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) v - v‖ ^ (α + 2)) •
          (planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) v - v) =
        -(m • ((‖v - planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) v‖ ^ (-(α + 2))) •
          (v - planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) v))) := by
    intro k _
    rw [norm_sub_rev (planarRot _ v) v, Real.rpow_neg (norm_nonneg _), smul_smul,
      div_eq_mul_inv, ← smul_neg, neg_sub]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_neg_distrib, ← Finset.smul_sum,
    sum_sub_planarRot_div_rpow, smul_smul, Real.rpow_neg (norm_nonneg v)]
  congr 1; rw [div_eq_mul_inv, mul_assoc]

/-! ### 2. Newton's equations in inertial and uniformly rotating frames -/

/-- Classical $C^2$ collision-free solution of the planar equal-mass $n$-body problem in an
inertial frame under homogeneous potential $r^{-\alpha}$. -/
def IsInertialNBodySolution (n : ℕ) (m α : ℝ)
    (q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin n, ContDiff ℝ 2 (q i) ∧ (∀ j, j ≠ i → ∀ t, q j t ≠ q i t) ∧
    ∀ t, m • deriv (deriv (q i)) t =
      ∑ j ∈ Finset.univ.erase i, (m ^ 2 / ‖q j t - q i t‖ ^ (α + 2)) • (q j t - q i t)

theorem isInertialNBodySolution_def (n : ℕ) (m α : ℝ)
    (q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsInertialNBodySolution n m α q =
      ∀ i : Fin n, ContDiff ℝ 2 (q i) ∧ (∀ j, j ≠ i → ∀ t, q j t ≠ q i t) ∧
        ∀ t, m • deriv (deriv (q i)) t =
          ∑ j ∈ Finset.univ.erase i, (m ^ 2 / ‖q j t - q i t‖ ^ (α + 2)) • (q j t - q i t) := by
  rfl

@[simp, grind =]
theorem isInertialNBodySolution_iff {n : ℕ} {m α : ℝ}
    {q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsInertialNBodySolution n m α q ↔
      ∀ i : Fin n, ContDiff ℝ 2 (q i) ∧ (∀ j, j ≠ i → ∀ t, q j t ≠ q i t) ∧
        ∀ t, m • deriv (deriv (q i)) t =
          ∑ j ∈ Finset.univ.erase i, (m ^ 2 / ‖q j t - q i t‖ ^ (α + 2)) • (q j t - q i t) := by
  rfl

/-- Classical $C^2$ collision-free solution of the planar equal-mass $n$-body problem in a frame
rotating at constant angular velocity $\Omega$. -/
def IsRotatingNBodySolution (n : ℕ) (m α Ω : ℝ)
    (x : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin n, ContDiff ℝ 2 (x i) ∧ (∀ j, j ≠ i → ∀ t, x j t ≠ x i t) ∧
    ∀ t, deriv (deriv (x i)) t + (2 * Ω) • planarJ (deriv (x i) t) - (Ω ^ 2) • x i t =
      ∑ j ∈ Finset.univ.erase i, (m / ‖x j t - x i t‖ ^ (α + 2)) • (x j t - x i t)

theorem isRotatingNBodySolution_def (n : ℕ) (m α Ω : ℝ)
    (x : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsRotatingNBodySolution n m α Ω x =
      ∀ i : Fin n, ContDiff ℝ 2 (x i) ∧ (∀ j, j ≠ i → ∀ t, x j t ≠ x i t) ∧
        ∀ t, deriv (deriv (x i)) t + (2 * Ω) • planarJ (deriv (x i) t) - (Ω ^ 2) • x i t =
          ∑ j ∈ Finset.univ.erase i, (m / ‖x j t - x i t‖ ^ (α + 2)) • (x j t - x i t) := by
  rfl

@[simp, grind =]
theorem isRotatingNBodySolution_iff {n : ℕ} {m α Ω : ℝ}
    {x : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsRotatingNBodySolution n m α Ω x ↔
      ∀ i : Fin n, ContDiff ℝ 2 (x i) ∧ (∀ j, j ≠ i → ∀ t, x j t ≠ x i t) ∧
        ∀ t, deriv (deriv (x i)) t + (2 * Ω) • planarJ (deriv (x i) t) - (Ω ^ 2) • x i t =
          ∑ j ∈ Finset.univ.erase i, (m / ‖x j t - x i t‖ ^ (α + 2)) • (x j t - x i t) := by
  rfl

theorem contDiff_planarRot_mul_apply {k : ℕ∞ω} (Ω : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun t ↦ planarRot (Ω * t) (f t)) := by
  have hθ : ContDiff ℝ k (fun t : ℝ ↦ Ω * t) := contDiff_const.mul contDiff_id
  change ContDiff ℝ k (fun t ↦ Real.cos (Ω * t) • f t + Real.sin (Ω * t) • planarJ (f t))
  exact ((Real.contDiff_cos.comp hθ).smul hf).add
    ((Real.contDiff_sin.comp hθ).smul (planarJ.contDiff.comp hf))

theorem hasDerivAt_planarRot_mul_apply (Ω : ℝ) {f f' : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (hf : HasDerivAt f (f' t) t) :
    HasDerivAt (fun s ↦ planarRot (Ω * s) (f s))
      (planarRot (Ω * t) (f' t + Ω • planarJ (f t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  have hcos : HasDerivAt (fun s ↦ Real.cos (Ω * s)) (-Real.sin (Ω * t) * Ω) t :=
    (Real.hasDerivAt_cos (Ω * t)).comp t hlin
  have hsin : HasDerivAt (fun s ↦ Real.sin (Ω * s)) (Real.cos (Ω * t) * Ω) t :=
    (Real.hasDerivAt_sin (Ω * t)).comp t hlin
  have hJf : HasDerivAt (fun s ↦ planarJ (f s)) (planarJ (f' t)) t :=
    planarJ.hasFDerivAt.comp_hasDerivAt t hf
  have hsum : HasDerivAt (fun s ↦ Real.cos (Ω * s) • f s + Real.sin (Ω * s) • planarJ (f s))
      (Real.cos (Ω * t) • f' t + (-Real.sin (Ω * t) * Ω) • f t +
        (Real.sin (Ω * t) • planarJ (f' t) + (Real.cos (Ω * t) * Ω) • planarJ (f t))) t :=
    (hcos.smul hf).add (hsin.smul hJf)
  have hval : Real.cos (Ω * t) • f' t + (-Real.sin (Ω * t) * Ω) • f t +
      (Real.sin (Ω * t) • planarJ (f' t) + (Real.cos (Ω * t) * Ω) • planarJ (f t)) =
      planarRot (Ω * t) (f' t + Ω • planarJ (f t)) := by
    ext i; fin_cases i <;> simp [planarRot_apply] <;> ring
  rwa [hval] at hsum

theorem deriv_planarRot_mul_apply (Ω : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    deriv (fun s ↦ planarRot (Ω * s) (f s)) t =
      planarRot (Ω * t) (deriv f t + Ω • planarJ (f t)) :=
  (hasDerivAt_planarRot_mul_apply Ω (f' := deriv f) hf.hasDerivAt).deriv

theorem deriv_deriv_planarRot_mul_apply (Ω : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 2 f) (t : ℝ) :
    deriv (deriv (fun s ↦ planarRot (Ω * s) (f s))) t =
      planarRot (Ω * t)
        (deriv (deriv f) t + (2 * Ω) • planarJ (deriv f t) - (Ω ^ 2) • f t) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by decide)
  have hddf : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hd1 : deriv (fun s ↦ planarRot (Ω * s) (f s)) =
      fun s ↦ planarRot (Ω * s) (deriv f s + Ω • planarJ (f s)) :=
    funext fun s ↦ deriv_planarRot_mul_apply Ω (hdf s)
  have hg : HasDerivAt (fun s ↦ deriv f s + Ω • planarJ (f s))
      (deriv (deriv f) t + Ω • planarJ (deriv f t)) t :=
    (hddf t).hasDerivAt.add
      ((planarJ.hasFDerivAt.comp_hasDerivAt t (hdf t).hasDerivAt).const_smul Ω)
  rw [hd1, deriv_planarRot_mul_apply Ω hg.differentiableAt, hg.deriv]
  congr 1
  rw [map_add, map_smul, planarJ_apply_planarJ]
  ext i; fin_cases i <;> simp <;> ring

/-- Exact equivalence between Newton's equations in an inertial frame and in a uniformly rotating
frame of angular velocity $\Omega$ for positive mass $m > 0$. -/
theorem isInertialNBodySolution_planarRot_iff {n : ℕ} {m α Ω : ℝ} (hm : 0 < m)
    (x : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsInertialNBodySolution n m α (fun i t ↦ planarRot (Ω * t) (x i t)) ↔
      IsRotatingNBodySolution n m α Ω x := by
  let q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t ↦ planarRot (Ω * t) (x i t)
  have hreg : ∀ i, ContDiff ℝ 2 (q i) ↔ ContDiff ℝ 2 (x i) := fun i ↦
    ⟨fun hqi ↦ by
      have hx : x i = fun t ↦ planarRot (-Ω * t) (q i t) := funext fun t ↦ by
        have h := (planarRot_neg_planarRot (Ω * t) (x i t)).symm
        rwa [← neg_mul] at h
      exact hx ▸ contDiff_planarRot_mul_apply (-Ω) hqi,
     contDiff_planarRot_mul_apply Ω⟩
  have hne : ∀ i j t, q j t ≠ q i t ↔ x j t ≠ x i t := fun _ _ t ↦
    (planarRot_injective (Ω * t)).ne_iff
  have hrhs : ∀ i t,
      ∑ j ∈ Finset.univ.erase i, (m ^ 2 / ‖q j t - q i t‖ ^ (α + 2)) • (q j t - q i t) =
        m • planarRot (Ω * t)
          (∑ j ∈ Finset.univ.erase i, (m / ‖x j t - x i t‖ ^ (α + 2)) • (x j t - x i t)) := by
    intro i t
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show q j t - q i t = planarRot (Ω * t) (x j t - x i t) from (map_sub _ _ _).symm,
      norm_planarRot_apply, map_smul, smul_smul]
    congr 1; ring
  refine forall_congr' fun i ↦
    ⟨fun ⟨hqi, hcoll, heq⟩ ↦ ?_, fun ⟨hxi, hcoll, heq⟩ ↦ ?_⟩
  · have hxi : ContDiff ℝ 2 (x i) := (hreg i).mp hqi
    refine ⟨hxi, fun j hj t ↦ (hne i j t).mp (hcoll j hj t), fun t ↦ ?_⟩
    have ht := heq t
    rw [deriv_deriv_planarRot_mul_apply Ω hxi t, hrhs i t] at ht
    exact planarRot_injective (Ω * t) (smul_right_injective _ hm.ne' ht)
  · refine ⟨(hreg i).mpr hxi, fun j hj t ↦ (hne i j t).mpr (hcoll j hj t), fun t ↦ ?_⟩
    rw [deriv_deriv_planarRot_mul_apply Ω hxi t, hrhs i t, heq t]

/-! ### 3. Winding number, choreographic configurations, and orbit decomposition -/

/-- Continuous polar lift predicate recording that $u(t) = r(t)(\cos\theta(t), \sin\theta(t))$
with strictly positive continuous radius $r > 0$, continuous angle $\theta$, and net angular
increment $\theta(T) - \theta(0) = 2\pi W$. -/
def HasPolarLiftWithWinding (T : ℝ) (W : ℤ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ r θ : ℝ → ℝ, Continuous r ∧ Continuous θ ∧ (∀ t, 0 < r t) ∧
    (∀ t, u t = r t • polarUnitVec (θ t)) ∧ θ T - θ 0 = 2 * Real.pi * (W : ℝ)

theorem hasPolarLiftWithWinding_def (T : ℝ) (W : ℤ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    HasPolarLiftWithWinding T W u =
      ∃ r θ : ℝ → ℝ, Continuous r ∧ Continuous θ ∧ (∀ t, 0 < r t) ∧
        (∀ t, u t = r t • polarUnitVec (θ t)) ∧ θ T - θ 0 = 2 * Real.pi * (W : ℝ) := by
  rfl

@[simp, grind =]
theorem hasPolarLiftWithWinding_iff {T : ℝ} {W : ℤ} {u : ℝ → EuclideanSpace ℝ (Fin 2)} :
    HasPolarLiftWithWinding T W u ↔
      ∃ r θ : ℝ → ℝ, Continuous r ∧ Continuous θ ∧ (∀ t, 0 < r t) ∧
        (∀ t, u t = r t • polarUnitVec (θ t)) ∧ θ T - θ 0 = 2 * Real.pi * (W : ℝ) := by
  rfl

/-- Circular trajectories of radius $r_0 > 0$ and frequency $2\pi W / T$ admit a polar lift
of winding number $W$. -/
theorem hasPolarLiftWithWinding_circular {T r₀ : ℝ} (hT : 0 < T) (hr₀ : 0 < r₀) (W : ℤ) :
    HasPolarLiftWithWinding T W
      (fun t ↦ r₀ • polarUnitVec (2 * Real.pi * (W : ℝ) * t / T)) := by
  refine ⟨fun _ ↦ r₀, fun t ↦ 2 * Real.pi * (W : ℝ) * t / T, continuous_const,
    (continuous_const.mul continuous_id).div_const T, fun _ ↦ hr₀, fun _ ↦ rfl, ?_⟩
  have hTne : T ≠ 0 := hT.ne'
  field_simp [hTne]; ring

private theorem polarUnitVec_eq_iff (a b : ℝ) :
    polarUnitVec a = polarUnitVec b ↔ ∃ l : ℤ, a - b = 2 * Real.pi * (l : ℝ) := by
  constructor
  · intro h
    have hexp : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
      simpa [planeComplexLIE_apply, Complex.exp_mul_I] using congrArg planeComplexLIE h
    obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨l, ?_⟩
    have him := congrArg Complex.im hl
    have him2 : ((b : ℂ) * Complex.I + (l : ℂ) * (2 * ↑Real.pi * Complex.I)).im =
        b + 2 * Real.pi * (l : ℝ) := by
      rw [show (b : ℂ) * Complex.I + (l : ℂ) * (2 * ↑Real.pi * Complex.I) =
          ((b + 2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at him
    linarith [him.trans him2]
  · rintro ⟨l, hl⟩
    rw [show a = b + 2 * Real.pi * (l : ℝ) by linarith, polarUnitVec_add_two_pi_mul_int]

private theorem const_of_continuous_forall_exists_int {g : ℝ → ℝ} (hg : Continuous g)
    (hint : ∀ t, ∃ l : ℤ, g t = (l : ℝ)) : ∃ l : ℤ, ∀ t, g t = (l : ℝ) := by
  obtain ⟨l₀, hl₀⟩ := hint 0
  refine ⟨l₀, fun t ↦ ?_⟩
  obtain ⟨l₁, hl₁⟩ := hint t
  by_contra hne
  have hl_ne : l₁ ≠ l₀ := fun h ↦ hne (hl₁.trans (congrArg Int.cast h))
  rcases lt_or_gt_of_ne hl_ne with hlt | hgt
  · have hcast : (l₁ : ℝ) + 1 ≤ (l₀ : ℝ) := by exact_mod_cast hlt
    have hmem : ((l₀ : ℝ) - 1 / 2) ∈ Set.uIcc (g 0) (g t) := by
      rw [hl₀, hl₁, Set.uIcc_of_ge (by linarith)]
      exact ⟨by linarith, by linarith⟩
    rcases intermediate_value_uIcc hg.continuousOn hmem with ⟨s, _, hgs⟩
    obtain ⟨m, hm⟩ := hint s
    have h2 : ((2 * m : ℤ) : ℝ) = ((2 * l₀ - 1 : ℤ) : ℝ) := by
      push_cast; linarith [hm.symm.trans hgs]
    have h2z : 2 * m = 2 * l₀ - 1 := Int.cast_injective h2
    omega
  · have hcast : (l₀ : ℝ) + 1 ≤ (l₁ : ℝ) := by exact_mod_cast hgt
    have hmem : ((l₀ : ℝ) + 1 / 2) ∈ Set.uIcc (g 0) (g t) := by
      rw [hl₀, hl₁, Set.uIcc_of_le (by linarith)]
      exact ⟨by linarith, by linarith⟩
    rcases intermediate_value_uIcc hg.continuousOn hmem with ⟨s, _, hgs⟩
    obtain ⟨m, hm⟩ := hint s
    have h2 : ((2 * m : ℤ) : ℝ) = ((2 * l₀ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [hm.symm.trans hgs]
    have h2z : 2 * m = 2 * l₀ + 1 := Int.cast_injective h2
    omega

/-- Any trajectory satisfying $u(t + T/n) = R_{2\pi/n} u(t)$ ($n \ge 1$) is $T$-periodic. -/
theorem periodic_of_rot_shift {T : ℝ} {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hn : 1 ≤ n)
    (hshift : ∀ t, u (t + T / (n : ℝ)) = planarRot (2 * Real.pi / (n : ℝ)) (u t)) :
    Function.Periodic u T := by
  have hiter : ∀ (k : ℕ) (t : ℝ),
      u (t + (k : ℝ) * (T / (n : ℝ))) = planarRot ((k : ℝ) * (2 * Real.pi / (n : ℝ))) (u t) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [show t + ((k + 1 : ℕ) : ℝ) * (T / (n : ℝ)) =
            (t + (k : ℝ) * (T / (n : ℝ))) + T / (n : ℝ) by push_cast; ring,
        hshift, ih, show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / (n : ℝ)) =
            2 * Real.pi / (n : ℝ) + (k : ℝ) * (2 * Real.pi / (n : ℝ)) by push_cast; ring,
        planarRot_apply_add]
  intro t
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn).ne'
  have ht := hiter n t
  rwa [mul_div_cancel₀ T hnne, mul_div_cancel₀ _ hnne, planarRot_two_pi] at ht

/-- Under the shift-rotation symmetry $u(t + T/n) = R_{2\pi/n} u(t)$, any continuous polar lift of
$u$ with winding number $W$ satisfies $W = 1 + \ell n$ for some $\ell \in \mathbb{Z}$. -/
theorem winding_modEq_one_of_rot_shift {T : ℝ} {n : ℕ} {W : ℤ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hn : 1 ≤ n)
    (hshift : ∀ t, u (t + T / (n : ℝ)) = planarRot (2 * Real.pi / (n : ℝ)) (u t))
    (hw : HasPolarLiftWithWinding T W u) :
    ∃ l : ℤ, W = 1 + l * (n : ℤ) := by
  obtain ⟨r, θ, _, hθcont, hrpos, hu, hθT⟩ := hw
  have hunit : ∀ t, polarUnitVec (θ (t + T / (n : ℝ))) =
      polarUnitVec (θ t + 2 * Real.pi / (n : ℝ)) := by
    intro t
    have heq : r (t + T / (n : ℝ)) • polarUnitVec (θ (t + T / (n : ℝ))) =
        r t • polarUnitVec (θ t + 2 * Real.pi / (n : ℝ)) := by
      rw [← hu, hshift, hu t, map_smul, planarRot_polarUnitVec]
    have hr_eq : r (t + T / (n : ℝ)) = r t := by
      simpa [norm_smul, abs_of_pos (hrpos _)] using congrArg norm heq
    rw [hr_eq] at heq
    exact smul_right_injective _ (hrpos t).ne' heq
  let g : ℝ → ℝ := fun t ↦ (θ (t + T / (n : ℝ)) - (θ t + 2 * Real.pi / (n : ℝ))) / (2 * Real.pi)
  have hg_cont : Continuous g :=
    ((hθcont.comp (continuous_id.add continuous_const)).sub
      (hθcont.add continuous_const)).div_const _
  have hg_int : ∀ t, ∃ l : ℤ, g t = (l : ℝ) := fun t ↦ by
    obtain ⟨l, hl⟩ := (polarUnitVec_eq_iff _ _).mp (hunit t)
    exact ⟨l, by dsimp [g]; rw [hl, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']⟩
  obtain ⟨l, hl⟩ := const_of_continuous_forall_exists_int hg_cont hg_int
  have hstep : ∀ t, θ (t + T / (n : ℝ)) - θ t =
      2 * Real.pi / (n : ℝ) + 2 * Real.pi * (l : ℝ) := fun t ↦ by
    have hmul := congrArg (fun x ↦ 2 * Real.pi * x) (hl t)
    change 2 * Real.pi * ((θ (t + T / (n : ℝ)) - (θ t + 2 * Real.pi / (n : ℝ))) / (2 * Real.pi)) =
      2 * Real.pi * (l : ℝ) at hmul
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at hmul
    linarith
  have htel : ∀ k : ℕ, θ ((k : ℝ) * (T / (n : ℝ))) - θ 0 =
      (k : ℝ) * (2 * Real.pi / (n : ℝ) + 2 * Real.pi * (l : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hstep ((k : ℝ) * (T / (n : ℝ)))
      rw [show ((k + 1 : ℕ) : ℝ) * (T / (n : ℝ)) = (k : ℝ) * (T / (n : ℝ)) + T / (n : ℝ) by
        push_cast; ring]
      push_cast; linarith
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn).ne'
  have hteln := htel n
  rw [mul_div_cancel₀ T hnne, hθT] at hteln
  have hWreal : 2 * Real.pi * (W : ℝ) = 2 * Real.pi * ((1 + l * (n : ℤ) : ℤ) : ℝ) := by
    calc
      2 * Real.pi * (W : ℝ) = (n : ℝ) * (2 * Real.pi / (n : ℝ) + 2 * Real.pi * (l : ℝ)) := hteln
      _ = (n : ℝ) * (2 * Real.pi / (n : ℝ)) + 2 * Real.pi * ((l : ℝ) * (n : ℝ)) := by ring
      _ = 2 * Real.pi + 2 * Real.pi * ((l : ℝ) * (n : ℝ)) := by rw [mul_div_cancel₀ _ hnne]
      _ = 2 * Real.pi * ((1 + l * (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
  exact ⟨l, Int.cast_injective (mul_left_cancel₀ Real.two_pi_pos.ne' hWreal)⟩

/-- Any trajectory satisfying $u(t + T/n) = R_{2\pi/n} u(t)$ and `HasPolarLiftWithWinding T W u`
necessarily satisfies $\gcd(W, n) = 1$. -/
theorem winding_gcd_eq_one_of_rot_shift {T : ℝ} {n : ℕ} {W : ℤ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hn : 1 ≤ n)
    (hshift : ∀ t, u (t + T / (n : ℝ)) = planarRot (2 * Real.pi / (n : ℝ)) (u t))
    (hw : HasPolarLiftWithWinding T W u) :
    Int.gcd W (n : ℤ) = 1 := by
  obtain ⟨l, rfl⟩ := winding_modEq_one_of_rot_shift hn hshift hw
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -l, by ring⟩

/-- Literal rotated-and-shifted $n$-body ansatz $q_i(t) = R_{2\pi i/n} u(t + iT/n)$. -/
noncomputable def literalChoreoConfig (T : ℝ) (n : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarRot (2 * Real.pi * (i.1 : ℝ) / (n : ℝ)) (u (t + (i.1 : ℝ) * T / (n : ℝ)))

theorem literalChoreoConfig_def (T : ℝ) (n : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (t : ℝ) :
    literalChoreoConfig T n u i t =
      planarRot (2 * Real.pi * (i.1 : ℝ) / (n : ℝ)) (u (t + (i.1 : ℝ) * T / (n : ℝ))) := by
  rfl

@[simp, grind =]
theorem literalChoreoConfig_apply (T : ℝ) (n : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (t : ℝ) :
    literalChoreoConfig T n u i t =
      planarRot (2 * Real.pi * (i.1 : ℝ) / (n : ℝ)) (u (t + (i.1 : ℝ) * T / (n : ℝ))) := by
  rfl

/-- Single-rotation dihedral $n$-body configuration $q_i(t) = R_{2\pi i/n} u(t)$. -/
noncomputable def dihedralBodyConfig (n : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarRot (2 * Real.pi * (i.1 : ℝ) / (n : ℝ)) (u t)

theorem dihedralBodyConfig_def (n : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (t : ℝ) :
    dihedralBodyConfig n u i t = planarRot (2 * Real.pi * (i.1 : ℝ) / (n : ℝ)) (u t) := by
  rfl

@[simp, grind =]
theorem dihedralBodyConfig_apply (n : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (t : ℝ) :
    dihedralBodyConfig n u i t = planarRot (2 * Real.pi * (i.1 : ℝ) / (n : ℝ)) (u t) := by
  rfl

/-- Counterexample for $(n, W) = (4, 5)$ showing that for $u(t) = (\cos 5t, \sin 5t) \in X_{D_4}$
with period $T = 2\pi$ and winding number $5$ ($\gcd(5, 4) = 1$), the literal formula
$q_i(t) = R_{2\pi i/4} u(t + iT/4)$ has permanent collision $q_2 = q_0$ and omits the time-shifted
trajectory $t \mapsto u(t + T/4)$. -/
theorem literalChoreoConfig_collision_four_five :
    let T : ℝ := 2 * Real.pi
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ polarUnitVec (5 * t)
    Nat.Coprime 5 4 ∧
      ContDiff ℝ ∞ u ∧
      Function.Periodic u T ∧
      (∀ t, u (t + T / 4) = planarRot (2 * Real.pi / 4) (u t)) ∧
      (∀ t, u (-t) = planarS (u t)) ∧
      (∀ t, ‖u t‖ = 1) ∧
      HasPolarLiftWithWinding T 5 u ∧
      literalChoreoConfig T 4 u ⟨2, by decide⟩ = literalChoreoConfig T 4 u ⟨0, by decide⟩ ∧
      ∀ i : Fin 4, literalChoreoConfig T 4 u i ≠ fun t ↦ u (t + T / 4) := by
  dsimp only
  refine ⟨by decide, contDiff_polarUnitVec.comp (contDiff_const.mul contDiff_id), ?_, ?_, ?_,
    fun t ↦ norm_polarUnitVec (5 * t), ?_, ?_, ?_⟩
  · intro t
    change polarUnitVec (5 * (t + 2 * Real.pi)) = polarUnitVec (5 * t)
    rw [show 5 * (t + 2 * Real.pi) = 5 * t + 2 * Real.pi * ((5 : ℤ) : ℝ) by push_cast; ring,
      polarUnitVec_add_two_pi_mul_int]
  · intro t
    rw [planarRot_polarUnitVec, show 5 * (t + 2 * Real.pi / 4) =
      (5 * t + 2 * Real.pi / 4) + 2 * Real.pi * ((1 : ℤ) : ℝ) by push_cast; ring,
      polarUnitVec_add_two_pi_mul_int]
  · intro t
    rw [planarS_polarUnitVec]; congr 1; ring
  · refine ⟨fun _ ↦ 1, fun t ↦ 5 * t, continuous_const, continuous_const.mul continuous_id,
      fun _ ↦ zero_lt_one, fun t ↦ (one_smul _ _).symm, ?_⟩
    push_cast; ring
  · ext t j
    simp only [literalChoreoConfig_apply, Nat.cast_zero, zero_mul, mul_zero, zero_div,
      planarRot_zero, ContinuousLinearMap.id_apply, Nat.cast_ofNat, planarRot_polarUnitVec]
    rw [show 5 * (t + 0) = 5 * t by ring,
      show 5 * (t + 2 * (2 * Real.pi) / 4) + 2 * Real.pi * 2 / 4 =
        5 * t + 2 * Real.pi * ((3 : ℤ) : ℝ) by push_cast; ring,
      polarUnitVec_add_two_pi_mul_int]
  · intro i hi
    have hval := congrArg (fun f ↦ f 0 0) hi
    simp only [literalChoreoConfig_apply, zero_add, planarRot_polarUnitVec,
      polarUnitVec_apply_zero, Nat.cast_ofNat] at hval
    have hrhs : Real.cos (5 * (2 * Real.pi / 4)) = 0 := by
      rw [show 5 * (2 * Real.pi / 4) = Real.pi / 2 + ((1 : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
    rw [hrhs] at hval
    fin_cases i
    · simp at hval
    · simp only [Nat.cast_one] at hval
      rw [show 5 * (1 * (2 * Real.pi) / 4) + 2 * Real.pi * 1 / 4 =
        Real.pi + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi] at hval
      linarith
    · simp only [Nat.cast_ofNat] at hval
      rw [show 5 * (2 * (2 * Real.pi) / 4) + 2 * Real.pi * 2 / 4 =
        0 + ((3 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_zero] at hval
      linarith
    · simp only [Nat.cast_ofNat] at hval
      rw [show 5 * (3 * (2 * Real.pi) / 4) + 2 * Real.pi * 3 / 4 =
        Real.pi + ((4 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi] at hval
      linarith

/-- Cyclic body-index shift permutation $i \mapsto (i + W) \bmod n$ on `Fin n`. -/
def choreoShiftPerm (n : ℕ) [NeZero n] (W : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + W) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  invFun i := ⟨(i.1 + (n - W % n)) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  left_inv i := by
    ext
    have hlt : W % n < n := Nat.mod_lt W (NeZero.pos n)
    calc
      ((i.1 + W) % n + (n - W % n)) % n = (i.1 + W + (n - W % n)) % n := Nat.mod_add_mod _ _ _
      _ = ((i.1 + W) % n + (n - W % n) % n) % n := Nat.add_mod _ _ _
      _ = (((i.1 + W % n) % n) + (n - W % n) % n) % n := by
        rw [Nat.add_mod i.1 W, Nat.add_mod i.1 (W % n), Nat.mod_mod]
      _ = (i.1 + W % n + (n - W % n)) % n := (Nat.add_mod _ _ _).symm
      _ = (i.1 + n) % n := by rw [Nat.add_assoc, Nat.add_sub_of_le hlt.le]
      _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    ext
    have hlt : W % n < n := Nat.mod_lt W (NeZero.pos n)
    calc
      ((i.1 + (n - W % n)) % n + W) % n =
          ((i.1 + (n - W % n)) % n % n + W % n) % n := Nat.add_mod _ _ _
      _ = ((i.1 + (n - W % n)) % n + W % n) % n := by rw [Nat.mod_mod]
      _ = (i.1 + (n - W % n) + W % n) % n := Nat.mod_add_mod _ _ _
      _ = (i.1 + n) % n := by rw [Nat.add_assoc, Nat.sub_add_cancel hlt.le]
      _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem choreoShiftPerm_def (n : ℕ) [NeZero n] (W : ℕ) (i : Fin n) :
    choreoShiftPerm n W i = ⟨(i.1 + W) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  rfl

@[simp, grind =]
theorem choreoShiftPerm_val (n : ℕ) [NeZero n] (W : ℕ) (i : Fin n) :
    (choreoShiftPerm n W i).1 = (i.1 + W) % n := by
  rfl

@[simp]
theorem choreoShiftPerm_pow_val (n : ℕ) [NeZero n] (W k : ℕ) (i : Fin n) :
    ((choreoShiftPerm n W ^ k) i).1 = (i.1 + k * W) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, choreoShiftPerm_val, ih, Nat.mod_add_mod,
      Nat.succ_mul, Nat.add_assoc]

private theorem two_pi_add_div_eq_int_add_mod {n : ℕ} [NeZero n] (a b : ℕ) :
    2 * Real.pi * (a : ℝ) / (n : ℝ) + 2 * Real.pi * (b : ℝ) / (n : ℝ) =
      2 * Real.pi * ((((a + b) / n : ℕ) : ℤ) : ℝ) +
        2 * Real.pi * (((a + b) % n : ℕ) : ℝ) / (n : ℝ) := by
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  set q : ℕ := (a + b) / n
  set r : ℕ := (a + b) % n
  have hdiv : (a : ℝ) + (b : ℝ) = (n : ℝ) * (q : ℝ) + (r : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (a + b) n).symm
  calc
    2 * Real.pi * (a : ℝ) / (n : ℝ) + 2 * Real.pi * (b : ℝ) / (n : ℝ) =
        2 * Real.pi * ((a : ℝ) + (b : ℝ)) / (n : ℝ) := by ring
    _ = 2 * Real.pi * ((n : ℝ) * (q : ℝ) + (r : ℝ)) / (n : ℝ) := by rw [hdiv]
    _ = 2 * Real.pi * ((q : ℤ) : ℝ) + 2 * Real.pi * (r : ℝ) / (n : ℝ) := by
      push_cast; field_simp [hnne]

/-- One-step time shift $t \mapsto t + T/n$ permutes `dihedralBodyConfig` via `choreoShiftPerm`. -/
theorem dihedralBodyConfig_shift {n W : ℕ} [NeZero n] {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hshift : ∀ t, u (t + T / (n : ℝ)) = planarRot (2 * Real.pi * (W : ℝ) / (n : ℝ)) (u t))
    (i : Fin n) (t : ℝ) :
    dihedralBodyConfig n u i (t + T / (n : ℝ)) =
      dihedralBodyConfig n u (choreoShiftPerm n W i) t := by
  rw [dihedralBodyConfig_apply, hshift, ← planarRot_apply_add,
    two_pi_add_div_eq_int_add_mod i.1 W, planarRot_apply_add, planarRot_two_pi_mul_int]
  simp [dihedralBodyConfig_apply]

/-- Iterated $k$-step time shift on `dihedralBodyConfig` matches `(choreoShiftPerm n W) ^ k`. -/
theorem dihedralBodyConfig_shift_nat {n W : ℕ} [NeZero n] {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hshift : ∀ t, u (t + T / (n : ℝ)) = planarRot (2 * Real.pi * (W : ℝ) / (n : ℝ)) (u t))
    (k : ℕ) (i : Fin n) (t : ℝ) :
    dihedralBodyConfig n u i (t + (k : ℝ) * T / (n : ℝ)) =
      dihedralBodyConfig n u ((choreoShiftPerm n W ^ k) i) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [show t + ((k + 1 : ℕ) : ℝ) * T / (n : ℝ) = (t + T / (n : ℝ)) + (k : ℝ) * T / (n : ℝ) by
        push_cast; ring,
      ih, dihedralBodyConfig_shift hshift, ← Equiv.Perm.mul_apply, ← pow_succ']

/-- Residue-class coset `{i : Fin n | i % gcd(W, n) = r}` of bodies sharing a sub-choreography. -/
def subchoreoCoset (n W : ℕ) (r : Fin (Nat.gcd W n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 % Nat.gcd W n = r.1

theorem subchoreoCoset_def (n W : ℕ) (r : Fin (Nat.gcd W n)) :
    subchoreoCoset n W r = Finset.univ.filter fun i : Fin n ↦ i.1 % Nat.gcd W n = r.1 := by
  rfl

@[simp, grind =]
theorem mem_subchoreoCoset {n W : ℕ} {r : Fin (Nat.gcd W n)} {i : Fin n} :
    i ∈ subchoreoCoset n W r ↔ i.1 % Nat.gcd W n = r.1 := by
  simp [subchoreoCoset_def]

/-- Distinct residue classes `r₁ ≠ r₂` yield disjoint sub-choreography cosets. -/
theorem disjoint_subchoreoCoset {n W : ℕ} {r₁ r₂ : Fin (Nat.gcd W n)} (hne : r₁ ≠ r₂) :
    Disjoint (subchoreoCoset n W r₁) (subchoreoCoset n W r₂) := by
  rw [Finset.disjoint_left]
  intro i h₁ h₂
  exact hne (Fin.ext ((mem_subchoreoCoset.mp h₁).symm.trans (mem_subchoreoCoset.mp h₂)))

/-- The sub-choreography cosets partition `Finset.univ : Finset (Fin n)`. -/
@[simp]
theorem biUnion_subchoreoCoset (n W : ℕ) :
    Finset.univ.biUnion (subchoreoCoset n W) = (Finset.univ : Finset (Fin n)) := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_subchoreoCoset]
  exact ⟨⟨i.1 % Nat.gcd W n, Nat.mod_lt _ (Nat.gcd_pos_of_pos_right W i.pos)⟩, rfl⟩

/-- Each sub-choreography coset has cardinality $n / \gcd(W, n)$. -/
@[simp]
theorem card_subchoreoCoset (n W : ℕ) (r : Fin (Nat.gcd W n)) :
    (subchoreoCoset n W r).card = n / Nat.gcd W n := by
  have hd_pos : 0 < Nat.gcd W n := r.pos
  have hdvd : Nat.gcd W n ∣ n := Nat.gcd_dvd_right W n
  have hlt_mk : ∀ m : Fin (n / Nat.gcd W n), r.1 + Nat.gcd W n * m.1 < n := fun m ↦
    calc
      r.1 + Nat.gcd W n * m.1 < Nat.gcd W n + Nat.gcd W n * m.1 := Nat.add_lt_add_right r.2 _
      _ = Nat.gcd W n * (m.1 + 1) := by ring
      _ ≤ Nat.gcd W n * (n / Nat.gcd W n) := Nat.mul_le_mul_left _ m.2
      _ = n := Nat.mul_div_cancel' hdvd
  rw [← Fintype.card_fin (n / Nat.gcd W n), ← Finset.card_univ]
  refine Finset.card_nbij'
    (fun (i : Fin n) ↦ (⟨i.1 / Nat.gcd W n, Nat.div_lt_div_of_lt_of_dvd hdvd i.2⟩ :
      Fin (n / Nat.gcd W n)))
    (fun (m : Fin (n / Nat.gcd W n)) ↦ (⟨r.1 + Nat.gcd W n * m.1, hlt_mk m⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun m _ ↦ by
      rw [Finset.mem_coe, mem_subchoreoCoset, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2])
    (fun i hi ↦ by
      ext; dsimp
      rw [← mem_subchoreoCoset.mp (Finset.mem_coe.mp hi), Nat.mod_add_div])
    (fun m _ ↦ by ext; dsimp; rw [Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt r.2, zero_add])

private theorem shift_pow_injOn_div_gcd {n W : ℕ} [NeZero n] (i : Fin n) :
    Set.InjOn (fun k : ℕ ↦ (choreoShiftPerm n W ^ k) i) {k | k < n / Nat.gcd W n} := by
  set d := Nat.gcd W n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right W (NeZero.pos n)
  have hdvdW : d ∣ W := Nat.gcd_dvd_left W n
  have hdvdn : d ∣ n := Nat.gcd_dvd_right W n
  have hcop : Nat.Coprime (n / d) (W / d) := by
    rw [Nat.Coprime, Nat.gcd_div hdvdn hdvdW, Nat.gcd_comm n W, Nat.div_self hd_pos]
  have key : ∀ {a b : ℕ}, a ≤ b → b < n / d →
      (choreoShiftPerm n W ^ a) i = (choreoShiftPerm n W ^ b) i → a = b := by
    intro a b hab hblt heq
    have hmod : (i.1 + a * W) % n = (i.1 + b * W) % n := by simpa using congrArg Fin.val heq
    have hle : i.1 + a * W ≤ i.1 + b * W := Nat.add_le_add_left (Nat.mul_le_mul_right W hab) i.1
    have hndvd : n ∣ (b - a) * W := by
      have hd := (Nat.modEq_iff_dvd' hle).mp hmod
      rwa [Nat.add_sub_add_left, ← Nat.sub_mul] at hd
    have hmul : d * (n / d) ∣ d * ((b - a) * (W / d)) := by
      rw [Nat.mul_div_cancel' hdvdn, show d * ((b - a) * (W / d)) = (b - a) * (d * (W / d)) by ring,
        Nat.mul_div_cancel' hdvdW]
      exact hndvd
    have hba : n / d ∣ b - a :=
      hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hd_pos).mp hmul)
    have hz : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hba (lt_of_le_of_lt (Nat.sub_le b a) hblt)
    omega
  intro k₁ hk₁ k₂ hk₂ heq
  rcases le_total k₁ k₂ with h | h
  · exact key h hk₂ heq
  · exact (key h hk₁ heq.symm).symm

/-- Two body indices lie in the same `gcd(W, n)`-residue coset if and only if they lie in the same
orbit of `choreoShiftPerm n W` within `n / gcd(W, n)` steps. -/
theorem mem_subchoreoCoset_iff_orbit {n W : ℕ} [NeZero n] {r : Fin (Nat.gcd W n)}
    {i : Fin n} (hi : i ∈ subchoreoCoset n W r) (j : Fin n) :
    j ∈ subchoreoCoset n W r ↔ ∃ k < n / Nat.gcd W n, (choreoShiftPerm n W ^ k) i = j := by
  have hdvdW : Nat.gcd W n ∣ W := Nat.gcd_dvd_left W n
  have hdvdn : Nat.gcd W n ∣ n := Nat.gcd_dvd_right W n
  have hmaps : ∀ k : ℕ, (choreoShiftPerm n W ^ k) i ∈ subchoreoCoset n W r := by
    intro k
    rw [mem_subchoreoCoset]
    rw [choreoShiftPerm_pow_val, Nat.mod_mod_of_dvd _ hdvdn, Nat.add_mod,
      mem_subchoreoCoset.mp hi, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hdvdW k),
      add_zero, Nat.mod_eq_of_lt r.2]
  constructor
  · intro hj
    let img := (Finset.range (n / Nat.gcd W n)).image fun k ↦ (choreoShiftPerm n W ^ k) i
    have hsub : img ⊆ subchoreoCoset n W r := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hmaps k
    have hcard : img.card = (subchoreoCoset n W r).card := by
      rw [Finset.card_image_of_injOn, Finset.card_range, card_subchoreoCoset]
      exact fun a ha b hb hab ↦
        shift_pow_injOn_div_gcd i (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    have heq : img = subchoreoCoset n W r := Finset.eq_of_subset_of_card_le hsub hcard.ge
    rcases Finset.mem_image.mp (heq ▸ hj) with ⟨k, hk, hkj⟩
    exact ⟨k, Finset.mem_range.mp hk, hkj⟩
  · rintro ⟨k, _, rfl⟩
    exact hmaps k

/-- When $\gcd(W, n) = 1$ and $u(t + T/n) = R_{2\pi W/n} u(t)$, all $n$ bodies in
`dihedralBodyConfig n u` trace the single curve $u$, uniformly permuted across the time shifts
$k T / n$. -/
theorem prop_gcd_coprime {n W : ℕ} [NeZero n] {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hcop : Nat.Coprime W n)
    (hshift : ∀ t, u (t + T / (n : ℝ)) = planarRot (2 * Real.pi * (W : ℝ) / (n : ℝ)) (u t)) :
    ∃ k : Fin n ≃ Fin n, ∀ i t,
      dihedralBodyConfig n u i t = u (t + ((k i).1 : ℝ) * T / (n : ℝ)) := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let f : Fin n → Fin n := fun m ↦ (choreoShiftPerm n W ^ m.1) i₀
  have hinj : Function.Injective f := fun m₁ m₂ hm ↦ by
    have hlt₁ : m₁.1 < n / Nat.gcd W n := by simp [hcop.gcd_eq_one]
    have hlt₂ : m₂.1 < n / Nat.gcd W n := by simp [hcop.gcd_eq_one]
    exact Fin.ext (shift_pow_injOn_div_gcd i₀ hlt₁ hlt₂ hm)
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  refine ⟨e.symm, fun i t ↦ ?_⟩
  have hei : (choreoShiftPerm n W ^ (e.symm i).1) i₀ = i := e.apply_symm_apply i
  calc
    dihedralBodyConfig n u i t =
        dihedralBodyConfig n u ((choreoShiftPerm n W ^ (e.symm i).1) i₀) t :=
      congrArg (fun j ↦ dihedralBodyConfig n u j t) hei.symm
    _ = dihedralBodyConfig n u i₀ (t + ((e.symm i).1 : ℝ) * T / (n : ℝ)) :=
      (dihedralBodyConfig_shift_nat hshift (e.symm i).1 i₀ t).symm
    _ = u (t + ((e.symm i).1 : ℝ) * T / (n : ℝ)) := by simp [i₀, dihedralBodyConfig_apply]

/-- When $d = \gcd(W, n) > 1$ and $u(t + T/n) = R_{2\pi W/n} u(t)$, the $n$ bodies partition into
$d > 1$ disjoint residue cosets of cardinality $n / d$, each forming an internal time-shifted
sub-choreography and related across adjacent indices by rotation through $2\pi / n$. -/
theorem prop_gcd_subchoreographies {n W : ℕ} [NeZero n] {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hd : 1 < Nat.gcd W n)
    (hshift : ∀ t, u (t + T / (n : ℝ)) = planarRot (2 * Real.pi * (W : ℝ) / (n : ℝ)) (u t)) :
    (∃ r₁ r₂ : Fin (Nat.gcd W n), r₁ ≠ r₂) ∧
      (∀ r : Fin (Nat.gcd W n), (subchoreoCoset n W r).card = n / Nat.gcd W n) ∧
      (∀ r₁ r₂ : Fin (Nat.gcd W n), r₁ ≠ r₂ →
        Disjoint (subchoreoCoset n W r₁) (subchoreoCoset n W r₂)) ∧
      Finset.univ.biUnion (subchoreoCoset n W) = Finset.univ ∧
      (∀ r : Fin (Nat.gcd W n), ∀ i ∈ subchoreoCoset n W r, ∀ j ∈ subchoreoCoset n W r,
        ∃ k < n / Nat.gcd W n, ∀ t,
          dihedralBodyConfig n u j t =
            dihedralBodyConfig n u i (t + (k : ℝ) * T / (n : ℝ))) ∧
      ∀ i : Fin n, ∀ t : ℝ,
        dihedralBodyConfig n u ⟨(i.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ t =
          planarRot (2 * Real.pi / (n : ℝ)) (dihedralBodyConfig n u i t) := by
  refine ⟨⟨⟨0, Nat.zero_lt_of_lt hd⟩, ⟨1, hd⟩, fun h ↦ Nat.zero_ne_one (Fin.ext_iff.mp h)⟩,
    card_subchoreoCoset n W, fun _ _ hne ↦ disjoint_subchoreoCoset hne,
    biUnion_subchoreoCoset n W, ?_, ?_⟩
  · intro r i hi j hj
    obtain ⟨k, hk, rfl⟩ := (mem_subchoreoCoset_iff_orbit hi j).mp hj
    exact ⟨k, hk, fun t ↦ (dihedralBodyConfig_shift_nat hshift k i t).symm⟩
  · intro i t
    simp only [dihedralBodyConfig_apply, ← planarRot_apply_add]
    have h1 : 2 * Real.pi / (n : ℝ) + 2 * Real.pi * (i.1 : ℝ) / (n : ℝ) =
        2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) + 2 * Real.pi * (i.1 : ℝ) / (n : ℝ) := by simp
    rw [h1, two_pi_add_div_eq_int_add_mod 1 i.1, Nat.add_comm 1 i.1, planarRot_apply_add,
      planarRot_two_pi_mul_int]
    rfl

/-! ### 4. Uniform separation and collision exclusion -/

/-- Polar curve $\gamma(s) = \rho(s)(\cos s, \sin s)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarCurve (ρ : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ρ s • polarUnitVec s

theorem polarCurve_def (ρ : ℝ → ℝ) (s : ℝ) : polarCurve ρ s = ρ s • polarUnitVec s := by rfl

@[simp, grind =]
theorem polarCurve_apply (ρ : ℝ → ℝ) (s : ℝ) : polarCurve ρ s = ρ s • polarUnitVec s := by rfl

theorem norm_polarCurve (ρ : ℝ → ℝ) (s : ℝ) : ‖polarCurve ρ s‖ = |ρ s| := by simp [norm_smul]

/-- Literal double-rotated polar ansatz $q_k(t) = R_{2\pi k/n} \gamma(Wt + 2\pi k/n)$. -/
noncomputable def literalPolarChoreo (n W : ℕ) (ρ : ℝ → ℝ) (k : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  planarRot (2 * Real.pi * (k.1 : ℝ) / (n : ℝ))
    (polarCurve ρ ((W : ℝ) * t + 2 * Real.pi * (k.1 : ℝ) / (n : ℝ)))

theorem literalPolarChoreo_def (n W : ℕ) (ρ : ℝ → ℝ) (k : Fin n) (t : ℝ) :
    literalPolarChoreo n W ρ k t =
      planarRot (2 * Real.pi * (k.1 : ℝ) / (n : ℝ))
        (polarCurve ρ ((W : ℝ) * t + 2 * Real.pi * (k.1 : ℝ) / (n : ℝ))) := by
  rfl

@[simp, grind =]
theorem literalPolarChoreo_apply (n W : ℕ) (ρ : ℝ → ℝ) (k : Fin n) (t : ℝ) :
    literalPolarChoreo n W ρ k t =
      planarRot (2 * Real.pi * (k.1 : ℝ) / (n : ℝ))
        (polarCurve ρ ((W : ℝ) * t + 2 * Real.pi * (k.1 : ℝ) / (n : ℝ))) := by
  rfl

/-- Repaired single-rotation dihedral polar choreography $q_k(t) = R_{2\pi k/n} \gamma(Wt)$. -/
noncomputable def dihedralPolarChoreo (n W : ℕ) (ρ : ℝ → ℝ) (k : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  planarRot (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) (polarCurve ρ ((W : ℝ) * t))

theorem dihedralPolarChoreo_def (n W : ℕ) (ρ : ℝ → ℝ) (k : Fin n) (t : ℝ) :
    dihedralPolarChoreo n W ρ k t =
      planarRot (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) (polarCurve ρ ((W : ℝ) * t)) := by
  rfl

@[simp, grind =]
theorem dihedralPolarChoreo_apply (n W : ℕ) (ρ : ℝ → ℝ) (k : Fin n) (t : ℝ) :
    dihedralPolarChoreo n W ρ k t =
      planarRot (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) (polarCurve ρ ((W : ℝ) * t)) := by
  rfl

/-- When $\rho$ is $2\pi/n$-periodic, rotating $\gamma(Wt)$ by $2\pi k/n$ coincides with the
angular shift $\gamma(Wt + 2\pi k/n)$. -/
theorem dihedralPolarChoreo_eq_shift_of_periodic {n W : ℕ} {ρ : ℝ → ℝ}
    (hper : Function.Periodic ρ (2 * Real.pi / (n : ℝ))) (k : Fin n) (t : ℝ) :
    dihedralPolarChoreo n W ρ k t =
      polarCurve ρ ((W : ℝ) * t + 2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) := by
  have hρ : ρ ((W : ℝ) * t + 2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) = ρ ((W : ℝ) * t) := by
    have hp := hper.nat_mul k.1 ((W : ℝ) * t)
    rwa [show (k.1 : ℝ) * (2 * Real.pi / (n : ℝ)) = 2 * Real.pi * (k.1 : ℝ) / (n : ℝ) by ring]
      at hp
  rw [dihedralPolarChoreo_def, polarCurve_def, polarCurve_def, map_smul, planarRot_polarUnitVec, hρ]

/-- Counterexample for even $n = 4$, $W = 1$, and constant unit radius $\rho \equiv 1$ showing
that `literalPolarChoreo` has $q_2(t) = q_0(t)$ for all $t$ and violates the lower bound
$2 r_* \sin(\pi / 4)$. -/
theorem literalPolarChoreo_collision_four :
    let ρ : ℝ → ℝ := fun _ ↦ 1
    ContDiff ℝ 1 ρ ∧
      Function.Periodic ρ (2 * Real.pi / 4) ∧
      (∀ s, ρ (-s) = ρ s) ∧
      (∀ s, 1 ≤ ρ s) ∧
      (∀ t, literalPolarChoreo 4 1 ρ ⟨2, by decide⟩ t =
        literalPolarChoreo 4 1 ρ ⟨0, by decide⟩ t) ∧
      ¬ (2 * 1 * Real.sin (Real.pi / 4) ≤
        ‖literalPolarChoreo 4 1 ρ ⟨2, by decide⟩ 0 -
          literalPolarChoreo 4 1 ρ ⟨0, by decide⟩ 0‖) := by
  dsimp only
  have hcoll : ∀ t, literalPolarChoreo 4 1 (fun _ ↦ 1) ⟨2, by decide⟩ t =
      literalPolarChoreo 4 1 (fun _ ↦ 1) ⟨0, by decide⟩ t := fun t ↦ by
    simp only [literalPolarChoreo_apply, polarCurve_apply, one_smul, Nat.cast_ofNat,
      Nat.cast_one, one_mul, planarRot_polarUnitVec, Nat.cast_zero, mul_zero, zero_div,
      add_zero, planarRot_zero, ContinuousLinearMap.id_apply]
    rw [show t + 2 * Real.pi * 2 / 4 + 2 * Real.pi * 2 / 4 = t + 2 * Real.pi * ((1 : ℤ) : ℝ) by
      push_cast; ring, polarUnitVec_add_two_pi_mul_int]
  refine ⟨contDiff_const, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl, hcoll, ?_⟩
  rw [hcoll 0, sub_self, norm_zero, not_le]
  have hsin : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  positivity

private theorem sin_pi_div_le_sin_pi_mul_div {n j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < n) :
    Real.sin (Real.pi / (n : ℝ)) ≤ Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) := by
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hj₁.trans hj₂.le)
  have hmono : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ n →
      Real.sin (Real.pi / (n : ℝ)) ≤ Real.sin (Real.pi * (m : ℝ) / (n : ℝ)) := by
    intro m hm₁ hm₂
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · linarith [div_nonneg Real.pi_pos.le hn.le, Real.pi_pos]
    · rw [div_le_iff₀ hn]
      have hm_real : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₂
      nlinarith [Real.pi_pos]
    · rw [div_le_div_iff_of_pos_right hn]
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₁
      nlinarith [Real.pi_pos]
  by_cases h2j : 2 * j ≤ n
  · exact hmono j hj₁ h2j
  · have hsin_eq : Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) =
        Real.sin (Real.pi * ((n - j : ℕ) : ℝ) / (n : ℝ)) := by
      rw [← Real.sin_pi_sub,
        show Real.pi - Real.pi * (j : ℝ) / (n : ℝ) = Real.pi * ((n - j : ℕ) : ℝ) / (n : ℝ) by
          rw [Nat.cast_sub hj₂.le]; field_simp [hn.ne']]
    rw [hsin_eq]
    exact hmono (n - j) (by omega) (by omega)

/-- For odd $n \ge 3$, the literal double-rotated polar ansatz `literalPolarChoreo` satisfies the
uniform separation bound $2 r_* \sin(\pi / n) > 0$. -/
theorem uniform_sep_literalPolarChoreo_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (W : ℕ)
    {rStar : ℝ} (hrStar : 0 < rStar) {ρ : ℝ → ℝ}
    (hper : Function.Periodic ρ (2 * Real.pi / (n : ℝ))) (hρ : ∀ s, rStar ≤ ρ s)
    (t : ℝ) {k : Fin n} (hk : k.1 ≠ 0) :
    0 < 2 * rStar * Real.sin (Real.pi / (n : ℝ)) ∧
      2 * rStar * Real.sin (Real.pi / (n : ℝ)) ≤
        ‖literalPolarChoreo n W ρ k t - literalPolarChoreo n W ρ ⟨0, by omega⟩ t‖ := by
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
    simpa using sin_pi_mul_div_pos le_rfl (lt_of_lt_of_le (by decide : 1 < 3) hn)
  refine ⟨by positivity, ?_⟩
  have hρk : ρ ((W : ℝ) * t + 2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) = ρ ((W : ℝ) * t) := by
    have hp := hper.nat_mul k.1 ((W : ℝ) * t)
    rwa [show (k.1 : ℝ) * (2 * Real.pi / (n : ℝ)) = 2 * Real.pi * (k.1 : ℝ) / (n : ℝ) by ring]
      at hp
  have hdiff : literalPolarChoreo n W ρ k t - literalPolarChoreo n W ρ ⟨0, by omega⟩ t =
      planarRot (4 * Real.pi * (k.1 : ℝ) / (n : ℝ)) (polarCurve ρ ((W : ℝ) * t)) -
        polarCurve ρ ((W : ℝ) * t) := by
    simp only [literalPolarChoreo_apply, polarCurve_apply, hρk, Nat.cast_zero, mul_zero, zero_div,
      add_zero, planarRot_zero, ContinuousLinearMap.id_apply, map_smul, planarRot_polarUnitVec]
    rw [show (W : ℝ) * t + 2 * Real.pi * (k.1 : ℝ) / (n : ℝ) +
      2 * Real.pi * (k.1 : ℝ) / (n : ℝ) =
      (W : ℝ) * t + 4 * Real.pi * (k.1 : ℝ) / (n : ℝ) by ring]
  have hρ_pos : 0 ≤ ρ ((W : ℝ) * t) := hrStar.le.trans (hρ _)
  have hnrm : ‖literalPolarChoreo n W ρ k t - literalPolarChoreo n W ρ ⟨0, by omega⟩ t‖ =
      2 * ρ ((W : ℝ) * t) * |Real.sin (2 * Real.pi * (k.1 : ℝ) / (n : ℝ))| := by
    rw [hdiff, norm_planarRot_sub_apply, norm_polarCurve, abs_of_nonneg hρ_pos,
      show 4 * Real.pi * (k.1 : ℝ) / (n : ℝ) / 2 = 2 * Real.pi * (k.1 : ℝ) / (n : ℝ) by ring]
  have habs_sin : Real.sin (Real.pi / (n : ℝ)) ≤
      |Real.sin (2 * Real.pi * (k.1 : ℝ) / (n : ℝ))| := by
    have hk₁ : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hk
    have h2ne : 2 * k.1 ≠ n := by rcases hodd with ⟨l, rfl⟩; omega
    rcases lt_or_gt_of_ne h2ne with hlt | hgt
    · rw [show 2 * Real.pi * (k.1 : ℝ) / (n : ℝ) = Real.pi * ((2 * k.1 : ℕ) : ℝ) / (n : ℝ) by
        push_cast; ring]
      exact (sin_pi_div_le_sin_pi_mul_div (by omega) hlt).trans (le_abs_self _)
    · set j := 2 * k.1 - n
      have hj₂ : j < n := by have := k.2; omega
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have heq : 2 * Real.pi * (k.1 : ℝ) / (n : ℝ) = Real.pi * (j : ℝ) / (n : ℝ) + Real.pi := by
        have hcast : (j : ℝ) = 2 * (k.1 : ℝ) - (n : ℝ) := by
          dsimp [j]; rw [Nat.cast_sub hgt.le]; push_cast; rfl
        rw [hcast]; field_simp [hn_ne]; ring
      rw [heq, Real.sin_add_pi, abs_neg]
      exact (sin_pi_div_le_sin_pi_mul_div (by omega) hj₂).trans (le_abs_self _)
  rw [hnrm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρ _) zero_le_two)
    hsin_pos.le).trans (mul_le_mul_of_nonneg_left habs_sin (by positivity))

/-- Uniform separation bound $2 r_* \sin(\pi / n) > 0$ for the dihedral polar choreography
`dihedralPolarChoreo` across all $n \ge 3$ (both odd and even) and all winding numbers $W$. -/
theorem uniform_sep_dihedralPolarChoreo {n : ℕ} (hn : 3 ≤ n) (W : ℕ) {rStar : ℝ}
    (hrStar : 0 < rStar) {ρ : ℝ → ℝ} (hρ : ∀ s, rStar ≤ ρ s)
    (t : ℝ) {k : Fin n} (hk : k.1 ≠ 0) :
    0 < 2 * rStar * Real.sin (Real.pi / (n : ℝ)) ∧
      2 * rStar * Real.sin (Real.pi / (n : ℝ)) ≤
        ‖dihedralPolarChoreo n W ρ k t - dihedralPolarChoreo n W ρ ⟨0, by omega⟩ t‖ := by
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
    simpa using sin_pi_mul_div_pos le_rfl (lt_of_lt_of_le (by decide : 1 < 3) hn)
  refine ⟨by positivity, ?_⟩
  have hρ_pos : 0 ≤ ρ ((W : ℝ) * t) := hrStar.le.trans (hρ _)
  have hk₁ : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hk
  simp only [dihedralPolarChoreo_apply, Nat.cast_zero, mul_zero, zero_div, planarRot_zero,
    ContinuousLinearMap.id_apply, norm_planarRot_sub_apply, norm_polarCurve, abs_of_nonneg hρ_pos]
  rw [show 2 * Real.pi * (k.1 : ℝ) / (n : ℝ) / 2 = Real.pi * (k.1 : ℝ) / (n : ℝ) by ring,
    abs_of_pos (sin_pi_mul_div_pos hk₁ k.2)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρ _) zero_le_two)
    hsin_pos.le).trans (mul_le_mul_of_nonneg_left (sin_pi_div_le_sin_pi_mul_div hk₁ k.2)
    (by positivity))

/-- Pairwise chord bound $\|q_i(t) - q_j(t)\| \ge 2 r_* \sin(\pi / n)$ whenever
$\|u(t)\| \ge r_*$. -/
theorem norm_dihedralBodyConfig_sub_ge {n : ℕ} {rStar : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : ∀ t, rStar ≤ ‖u t‖)
    {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    2 * rStar * Real.sin (Real.pi / (n : ℝ)) ≤
      ‖dihedralBodyConfig n u i t - dihedralBodyConfig n u j t‖ := by
  have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  wlog hlt : j.1 < i.1 generalizing i j
  · rw [norm_sub_rev]
    exact this hij.symm hval.symm (lt_of_le_of_ne (not_lt.mp hlt) hval)
  set d := i.1 - j.1
  have hd₁ : 1 ≤ d := by omega
  have hd₂ : d < n := by have := i.2; omega
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
    simpa using sin_pi_mul_div_pos le_rfl (lt_of_le_of_lt hd₁ hd₂)
  have hrot : dihedralBodyConfig n u i t - dihedralBodyConfig n u j t =
      planarRot (2 * Real.pi * (j.1 : ℝ) / (n : ℝ))
        (planarRot (2 * Real.pi * (d : ℝ) / (n : ℝ)) (u t) - u t) := by
    rw [map_sub, dihedralBodyConfig_apply, dihedralBodyConfig_apply, ← planarRot_apply_add]
    have hcast : (i.1 : ℝ) = (j.1 : ℝ) + (d : ℝ) := by dsimp [d]; rw [Nat.cast_sub hlt.le]; ring
    rw [show 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) + 2 * Real.pi * (d : ℝ) / (n : ℝ) =
      2 * Real.pi * (i.1 : ℝ) / (n : ℝ) by rw [hcast]; ring]
  rw [hrot, norm_planarRot_apply, norm_planarRot_sub_apply,
    show 2 * Real.pi * (d : ℝ) / (n : ℝ) / 2 = Real.pi * (d : ℝ) / (n : ℝ) by ring,
    abs_of_pos (sin_pi_mul_div_pos hd₁ hd₂)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu t) zero_le_two)
    hsin_pos.le).trans (mul_le_mul_of_nonneg_left (sin_pi_div_le_sin_pi_mul_div hd₁ hd₂)
    (by positivity))

/-- Collision exclusion and uniform denominator lower bound for `dihedralBodyConfig` whenever the
generating trajectory satisfies $\|u(t)\| \ge r_* > 0$. -/
theorem collision_exclusion_dihedralBodyConfig {n : ℕ} {rStar : ℝ} (hrStar : 0 < rStar)
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : ∀ t, rStar ≤ ‖u t‖) :
    (∀ i j : Fin n, i ≠ j → ∀ t,
      2 * rStar * Real.sin (Real.pi / (n : ℝ)) ≤
        ‖dihedralBodyConfig n u i t - dihedralBodyConfig n u j t‖ ∧
      dihedralBodyConfig n u i t ≠ dihedralBodyConfig n u j t) ∧
    ∀ α : ℝ, 0 ≤ α + 2 → ∀ k : ℕ, 1 ≤ k → k < n → ∀ t,
      (2 * rStar * Real.sin (Real.pi / (n : ℝ))) ^ (α + 2) ≤
        ‖u t - planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) (u t)‖ ^ (α + 2) := by
  refine ⟨fun i j hij t ↦ ⟨norm_dihedralBodyConfig_sub_ge hu hij t, ?_⟩, ?_⟩
  · intro heq
    have h2 : 2 ≤ n := by
      have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
    have hsin : 0 < Real.sin (Real.pi / (n : ℝ)) := by
      simpa using sin_pi_mul_div_pos le_rfl (lt_of_lt_of_le Nat.one_lt_two h2)
    have hle := norm_dihedralBodyConfig_sub_ge hu hij t
    rw [heq, sub_self, norm_zero] at hle
    linarith [mul_pos (mul_pos two_pos hrStar) hsin]
  · intro α hα k hk₁ hk₂ t
    have hsin : 0 < Real.sin (Real.pi / (n : ℝ)) := by
      simpa using sin_pi_mul_div_pos le_rfl (lt_of_le_of_lt hk₁ hk₂)
    have h0k : (⟨0, lt_of_lt_of_le Nat.zero_lt_one (hk₁.trans hk₂.le)⟩ : Fin n) ≠ ⟨k, hk₂⟩ :=
      fun h ↦ (Nat.one_le_iff_ne_zero.mp hk₁) (Fin.ext_iff.mp h).symm
    have hbase : 2 * rStar * Real.sin (Real.pi / (n : ℝ)) ≤
        ‖u t - planarRot (2 * Real.pi * (k : ℝ) / (n : ℝ)) (u t)‖ := by
      simpa [dihedralBodyConfig_apply] using norm_dihedralBodyConfig_sub_ge hu h0k t
    exact Real.rpow_le_rpow (by positivity) hbase hα

end Papers.arxiv_2511_14170
