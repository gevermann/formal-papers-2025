module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Puntini, "Instability of the
   halocline at the North Pole", arXiv:2509.21378 (v3), https://arxiv.org/abs/2509.21378.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2509_21378.Params

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Layer North Pole $f$-Plane Flow Fields, Jacobians, and Euler Equations

Formalizes Section 2 and the Lagrangian Jacobian/inverse-Jacobian identities of
Christian Puntini, *"Instability of the halocline at the North Pole"* (`arXiv:2509.21378v3`).

## Main declarations
* `HaloclineWaveParams.deepVelocity`, `HaloclineWaveParams.deepPressure`,
  `HaloclineWaveParams.deep_satisfies_fPlaneEuler`,
  `HaloclineWaveParams.deep_irrotational_and_incompressible` — hydrostatic bottom layer
  (`\eqref{pressure under halocline}`).
* `HaloclineWaveParams.haloclineMap`, `HaloclineWaveParams.haloclineMap_eq_v3`,
  `HaloclineWaveParams.jacobianMatrix`, `HaloclineWaveParams.det_jacobianMatrix`,
  `HaloclineWaveParams.invJacobianMatrix`,
  `HaloclineWaveParams.jacobianMatrix_mul_invJacobianMatrix`,
  `HaloclineWaveParams.invJacobianMatrix_mul_jacobianMatrix`,
  `HaloclineWaveParams.haloclineVelocity`, `HaloclineWaveParams.haloclineVelocity_eq_v3`,
  `HaloclineWaveParams.haloclineAccel`, `HaloclineWaveParams.haloclineAccel_eq_v3`,
  `HaloclineWaveParams.haloclinePressure`, `HaloclineWaveParams.haloclinePressure_eq_v3`,
  `HaloclineWaveParams.halocline_satisfies_lagrangian_fPlaneEuler` — exact Pollard-wave
  solution in $\mathscr{H}(t)$ (`\eqref{Lag}`–`\eqref{25}`, `\eqref{18inverse}`).
* `HaloclineWaveParams.upperMap`, `HaloclineWaveParams.upperMap_eq_v3`,
  `HaloclineWaveParams.hasDerivAt_upperMap_q`, `HaloclineWaveParams.hasDerivAt_upperMap_r`,
  `HaloclineWaveParams.hasDerivAt_upperMap_s`, `HaloclineWaveParams.upperVelocity`,
  `HaloclineWaveParams.upperVelocity_eq_v3`, `HaloclineWaveParams.upperPressure`,
  `HaloclineWaveParams.upperPressure_eq_v3`,
  `HaloclineWaveParams.upper_satisfies_lagrangian_fPlaneEuler` — exact Pollard-wave solution
  with uniform current $-\csf_0$ in $\mathscr{M}(t)$ (`\eqref{LagA}`–`\eqref{25A}`).

## Source correspondence
* `new2.tex` (`arXiv:2509.21378v3`), Section 2
  and Section 3:
  - `\eqref{Euler f plane artic}`–`\eqref{cont eq}` (`new2.tex:140–159`): $f$-plane Euler and
    continuity equations.
  - `\eqref{pressure under halocline}` (`new2.tex:177`): `deepVelocity`, `deepPressure`,
    `deep_satisfies_fPlaneEuler`, `deep_irrotational_and_incompressible`.
  - `\eqref{Lag}`–`\eqref{25}` (`new2.tex:181–237`): `haloclineMap`, `haloclineMap_eq_v3`,
    `jacobianMatrix`, `det_jacobianMatrix`, `haloclineVelocity`, `haloclineVelocity_eq_v3`,
    `haloclineAccel`, `haloclineAccel_eq_v3`, `haloclinePressure`, `haloclinePressure_eq_v3`,
    `halocline_satisfies_lagrangian_fPlaneEuler`.
  - `\eqref{LagA}`–`\eqref{25A}` (`new2.tex:239–270`): `upperMap`, `upperMap_eq_v3`,
    `hasDerivAt_upperMap_q`, `hasDerivAt_upperMap_r`, `hasDerivAt_upperMap_s`, `upperVelocity`,
    `upperVelocity_eq_v3`, `upperPressure`, `upperPressure_eq_v3`,
    `upper_satisfies_lagrangian_fPlaneEuler`.
  - `\eqref{18inverse}` (`new2.tex:440–455`): `invJacobianMatrix`,
    `jacobianMatrix_mul_invJacobianMatrix`, `invJacobianMatrix_mul_jacobianMatrix`.

## Source notes
None in the equations formalized here (`new2.tex:128` fixed $\rho_3 \to \rho_2$ in the caption of
Fig.~\ref{strati}).
-/

public noncomputable section
namespace Papers.arxiv_2509_21378
namespace HaloclineWaveParams

/-! ### 1. Deep motionless layer beneath the halocline (Section 2.1) -/

/-- Velocity vector $(0, 0, 0)$ in the deep motionless Atlantic Water layer. -/
def deepVelocity : Fin 3 → ℝ := 0

@[simp]
lemma deepVelocity_apply (i : Fin 3) : deepVelocity i = 0 := by rfl

/-- Hydrostatic pressure $P(x, y, z) = P_2 - \rho_2 g z$ beneath the halocline. -/
def deepPressure (p : HaloclineWaveParams) (P₂ z : ℝ) : ℝ :=
  P₂ - p.ρ₂ * p.g * z

lemma deepPressure_def (p : HaloclineWaveParams) (P₂ z : ℝ) :
    p.deepPressure P₂ z = P₂ - p.ρ₂ * p.g * z := by rfl

/-- The hydrostatic state $(U, V, W) = (0, 0, 0)$ with pressure $P = P_2 - \rho_2 g z$ satisfies
the $f$-plane Euler momentum equations with density $\rho_2$ and the incompressibility
equation. -/
theorem deep_satisfies_fPlaneEuler (p : HaloclineWaveParams) (P₂ x y z : ℝ) :
    deriv (fun _ : ℝ ↦ p.deepPressure P₂ z) x = 0 ∧
    deriv (fun _ : ℝ ↦ p.deepPressure P₂ z) y = 0 ∧
    p.g = -(1 / p.ρ₂) * deriv (fun z' ↦ p.deepPressure P₂ z') z := by
  have hρ₂ : p.ρ₂ ≠ 0 := ne_of_gt p.hρ₂
  refine ⟨by simp, by simp, ?_⟩
  have hd : deriv (fun z' ↦ p.deepPressure P₂ z') z = -p.ρ₂ * p.g := by
    have h1 : HasDerivAt (fun z' ↦ P₂ - p.ρ₂ * p.g * z') (-p.ρ₂ * p.g) z := by
      simpa using ((hasDerivAt_id z).const_mul (p.ρ₂ * p.g)).const_sub P₂
    have hfn : (fun z' ↦ p.deepPressure P₂ z') = fun z' ↦ P₂ - p.ρ₂ * p.g * z' := by
      ext; rw [deepPressure_def]
    rw [hfn]
    exact h1.deriv
  rw [hd]
  field_simp [hρ₂]

/-! ### 2. Halocline layer $\mathscr{H}(t)$ (Section 2.2) -/

/-- Lagrangian particle position $\mathbf{X}(q, r, s, t) = (x, y, z)$ in the halocline layer
$\mathscr{H}(t)$. -/
def haloclineMap (p : HaloclineWaveParams) (q r s t : ℝ) : Fin 3 → ℝ
  | 0 => q - p.b * Real.exp (-p.m * s) * Real.sin (p.phase q t)
  | 1 => r - p.d * Real.exp (-p.m * s) * Real.cos (p.phase q t)
  | 2 => -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)

@[simp]
lemma haloclineMap_zero (p : HaloclineWaveParams) (q r s t : ℝ) :
    p.haloclineMap q r s t 0 = q - p.b * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by rfl

@[simp]
lemma haloclineMap_one (p : HaloclineWaveParams) (q r s t : ℝ) :
    p.haloclineMap q r s t 1 = r - p.d * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by rfl

@[simp]
lemma haloclineMap_two (p : HaloclineWaveParams) (q r s t : ℝ) :
    p.haloclineMap q r s t 2 = -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by
  rfl

/-- Explicit-coefficient form of `haloclineMap` with $b = ma/k$ and $d = -fma/(k^2 \csf)$
expanded. -/
theorem haloclineMap_eq_v3 (p : HaloclineWaveParams) (q r s t : ℝ) :
    p.haloclineMap q r s t 0 =
      q - (p.m * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t) ∧
    p.haloclineMap q r s t 1 =
      r + (p.f * p.m * p.a / (p.k ^ 2 * p.c)) * Real.exp (-p.m * s) * Real.cos (p.phase q t) ∧
    p.haloclineMap q r s t 2 =
      -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by
  refine ⟨?_, ?_, rfl⟩
  · rw [haloclineMap_zero, b_def]
  · rw [haloclineMap_one, d_def]; ring

/-- Jacobian matrix $\frac{\partial(x,y,z)}{\partial(q,r,s)}$ of the Lagrangian map,
written with rows $(q, r, s)$ and columns $(x, y, z)$ as in the paper. -/
def jacobianMatrix (p : HaloclineWaveParams) (q s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 - p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)
    | 0, 1 => -p.f * (p.m * p.a / (p.k * p.c)) * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | 0, 2 => p.k * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => (p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | 2, 1 =>
      -p.f * (p.m ^ 2 * p.a / (p.k ^ 2 * p.c)) * Real.exp (-p.m * s) * Real.cos (p.phase q t)
    | 2, 2 => 1 + p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)

lemma jacobianMatrix_apply (p : HaloclineWaveParams) (q s t : ℝ) (i j : Fin 3) :
    p.jacobianMatrix q s t i j = match i, j with
      | 0, 0 => 1 - p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)
      | 0, 1 => -p.f * (p.m * p.a / (p.k * p.c)) * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 0, 2 => p.k * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => 0
      | 2, 0 => (p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 2, 1 =>
        -p.f * (p.m ^ 2 * p.a / (p.k ^ 2 * p.c)) * Real.exp (-p.m * s) * Real.cos (p.phase q t)
      | 2, 2 => 1 + p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by rfl

/-- Partial derivatives of `haloclineMap` with respect to $q$ match row 0 of `jacobianMatrix`. -/
theorem hasDerivAt_haloclineMap_q (p : HaloclineWaveParams) (q r s t : ℝ) (j : Fin 3) :
    HasDerivAt (fun q' ↦ p.haloclineMap q' r s t j) (p.jacobianMatrix q s t 0 j) q := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hθ := hasDerivAt_phase_q p q t
  fin_cases j
  · have hfn : (fun q' ↦ p.haloclineMap q' r s t ⟨0, by decide⟩) =
        fun q' ↦ q' - p.b * Real.exp (-p.m * s) * Real.sin (p.phase q' t) := by
      ext; exact p.haloclineMap_zero _ r s t
    rw [hfn]
    refine ((hasDerivAt_id q).sub
      ((hθ.sin).const_mul (p.b * Real.exp (-p.m * s)))).congr_deriv ?_
    rw [jacobianMatrix_apply, b_def]; field_simp [hk]
  · have hfn : (fun q' ↦ p.haloclineMap q' r s t ⟨1, by decide⟩) =
        fun q' ↦ r - p.d * Real.exp (-p.m * s) * Real.cos (p.phase q' t) := by
      ext; exact p.haloclineMap_one _ r s t
    rw [hfn]
    refine (((hθ.cos).const_mul (p.d * Real.exp (-p.m * s))).const_sub r).congr_deriv ?_
    rw [jacobianMatrix_apply, d_def]; field_simp [hk]
  · have hfn : (fun q' ↦ p.haloclineMap q' r s t ⟨2, by decide⟩) =
        fun q' ↦ -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos (p.phase q' t) := by
      ext; exact p.haloclineMap_two _ r s t
    rw [hfn]
    refine (((hθ.cos).const_mul (p.a * Real.exp (-p.m * s))).const_sub (-p.d₀ + s)).congr_deriv ?_
    rw [jacobianMatrix_apply]; ring

/-- Partial derivatives of `haloclineMap` with respect to $r$ match row 1 of `jacobianMatrix`. -/
theorem hasDerivAt_haloclineMap_r (p : HaloclineWaveParams) (q r s t : ℝ) (j : Fin 3) :
    HasDerivAt (fun r' ↦ p.haloclineMap q r' s t j) (p.jacobianMatrix q s t 1 j) r := by
  fin_cases j
  · simpa [haloclineMap_zero, jacobianMatrix_apply] using
      hasDerivAt_const r (q - p.b * Real.exp (-p.m * s) * Real.sin (p.phase q t))
  · simpa [haloclineMap_one, jacobianMatrix_apply] using
      (hasDerivAt_id r).sub_const (p.d * Real.exp (-p.m * s) * Real.cos (p.phase q t))
  · simpa [haloclineMap_two, jacobianMatrix_apply] using
      hasDerivAt_const r (-p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t))

/-- Partial derivatives of `haloclineMap` with respect to $s$ match row 2 of `jacobianMatrix`. -/
theorem hasDerivAt_haloclineMap_s (p : HaloclineWaveParams) (q r s t : ℝ) (j : Fin 3) :
    HasDerivAt (fun s' ↦ p.haloclineMap q r s' t j) (p.jacobianMatrix q s t 2 j) s := by
  have hexp := hasDerivAt_exp_neg_m p.m s
  fin_cases j
  · have hfn : (fun s' ↦ p.haloclineMap q r s' t ⟨0, by decide⟩) =
        fun s' ↦ q - p.b * Real.exp (-p.m * s') * Real.sin (p.phase q t) := by
      ext; exact p.haloclineMap_zero q r _ t
    rw [hfn]
    refine (((hexp.const_mul p.b).mul_const (Real.sin (p.phase q t))).const_sub q).congr_deriv ?_
    rw [jacobianMatrix_apply, b_def]; ring
  · have hfn : (fun s' ↦ p.haloclineMap q r s' t ⟨1, by decide⟩) =
        fun s' ↦ r - p.d * Real.exp (-p.m * s') * Real.cos (p.phase q t) := by
      ext; exact p.haloclineMap_one q r _ t
    rw [hfn]
    refine (((hexp.const_mul p.d).mul_const (Real.cos (p.phase q t))).const_sub r).congr_deriv ?_
    rw [jacobianMatrix_apply, d_def]; ring
  · have hfn : (fun s' ↦ p.haloclineMap q r s' t ⟨2, by decide⟩) =
        fun s' ↦ -p.d₀ + s' - p.a * Real.exp (-p.m * s') * Real.cos (p.phase q t) := by
      ext; exact p.haloclineMap_two q r _ t
    rw [hfn]
    refine (((hasDerivAt_id s).const_add (-p.d₀)).sub
      ((hexp.const_mul p.a).mul_const (Real.cos (p.phase q t)))).congr_deriv ?_
    rw [jacobianMatrix_apply]; ring

/-- The determinant of `jacobianMatrix` is $\Delta(s) = 1 - m^2 a^2 e^{-2ms}$, independent of
$q$ and $t$. -/
theorem det_jacobianMatrix (p : HaloclineWaveParams) (q s t : ℝ) :
    (p.jacobianMatrix q s t).det = p.jacobianDet s := by
  rw [Matrix.det_fin_three, jacobianDet_def]
  simp only [jacobianMatrix_apply]
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hexp : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  have htrig := Real.sin_sq_add_cos_sq (p.phase q t)
  rw [hexp]
  generalize Real.exp (-p.m * s) = E
  field_simp [hk]
  linear_combination -p.k ^ 2 * p.m ^ 2 * p.a ^ 2 * E ^ 2 * htrig

/-- Inverse Jacobian matrix $\frac{\partial(q,r,s)}{\partial(x,y,z)}$. -/
def invJacobianMatrix (p : HaloclineWaveParams) (q s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (p.jacobianDet s)⁻¹ * match i, j with
    | 0, 0 => 1 + p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)
    | 0, 1 => p.f * p.m * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t) / (p.k * p.c)
    | 0, 2 => -p.k * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | 1, 0 => 0
    | 1, 1 => p.jacobianDet s
    | 1, 2 => 0
    | 2, 0 => -(p.m ^ 2 * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)) / p.k
    | 2, 1 => (p.f * p.m ^ 2 * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t) -
        p.m ^ 3 * p.a ^ 2 * p.f * Real.exp (-2 * p.m * s)) / (p.k ^ 2 * p.c)
    | 2, 2 => 1 - p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)

lemma invJacobianMatrix_apply (p : HaloclineWaveParams) (q s t : ℝ) (i j : Fin 3) :
    p.invJacobianMatrix q s t i j = (p.jacobianDet s)⁻¹ * (match i, j with
      | 0, 0 => 1 + p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)
      | 0, 1 => p.f * p.m * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t) / (p.k * p.c)
      | 0, 2 => -p.k * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 1, 0 => 0
      | 1, 1 => p.jacobianDet s
      | 1, 2 => 0
      | 2, 0 => -(p.m ^ 2 * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)) / p.k
      | 2, 1 => (p.f * p.m ^ 2 * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t) -
          p.m ^ 3 * p.a ^ 2 * p.f * Real.exp (-2 * p.m * s)) / (p.k ^ 2 * p.c)
      | 2, 2 => 1 - p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)) := by rfl

/-- Right-inverse identity $J \cdot J^{-1} = I_3$ when $\Delta(s) \neq 0$. -/
theorem jacobianMatrix_mul_invJacobianMatrix (p : HaloclineWaveParams) (q s t : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) :
    p.jacobianMatrix q s t * p.invJacobianMatrix q s t = 1 := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hexp : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  have hsin : Real.sin (p.phase q t) ^ 2 = 1 - Real.cos (p.phase q t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (p.phase q t)]
  rw [jacobianDet_def, hexp] at hΔ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      jacobianMatrix_apply, invJacobianMatrix_apply, jacobianDet_def, hexp,
      Fin.mk.injEq, OfNat.ofNat_ne_zero, zero_ne_one, one_ne_zero,
      Nat.reduceEqDiff, ↓reduceIte] <;>
    generalize Real.exp (-p.m * s) = E at hΔ ⊢ <;>
    field_simp [hΔ, hk, hc]
  · ring_nf; rw [hsin]; ring
  · ring_nf
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring_nf; rw [hsin]; ring
  · ring_nf; rw [hsin]; ring

/-- Left-inverse identity $J^{-1} \cdot J = I_3$ when $\Delta(s) \neq 0$. -/
theorem invJacobianMatrix_mul_jacobianMatrix (p : HaloclineWaveParams) (q s t : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) :
    p.invJacobianMatrix q s t * p.jacobianMatrix q s t = 1 := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hexp : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  have hsin : Real.sin (p.phase q t) ^ 2 = 1 - Real.cos (p.phase q t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (p.phase q t)]
  rw [jacobianDet_def, hexp] at hΔ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      jacobianMatrix_apply, invJacobianMatrix_apply, jacobianDet_def, hexp,
      Fin.mk.injEq, OfNat.ofNat_ne_zero, zero_ne_one, one_ne_zero,
      Nat.reduceEqDiff, ↓reduceIte] <;>
    generalize Real.exp (-p.m * s) = E at hΔ ⊢ <;>
    field_simp [hΔ, hk, hc]
  · ring_nf; rw [hsin]; ring
  · ring_nf
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring_nf; rw [hsin]; ring
  · ring_nf; rw [hsin]; ring

/-- Particle velocity $(U, V, W) = \frac{D\mathbf{X}}{Dt}$ in the halocline layer
$\mathscr{H}(t)$. -/
def haloclineVelocity (p : HaloclineWaveParams) (q s t : ℝ) : Fin 3 → ℝ
  | 0 => p.k * p.c * p.b * Real.exp (-p.m * s) * Real.cos (p.phase q t)
  | 1 => -p.k * p.c * p.d * Real.exp (-p.m * s) * Real.sin (p.phase q t)
  | 2 => -p.k * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)

@[simp]
lemma haloclineVelocity_zero (p : HaloclineWaveParams) (q s t : ℝ) :
    p.haloclineVelocity q s t 0 =
      p.k * p.c * p.b * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by rfl

@[simp]
lemma haloclineVelocity_one (p : HaloclineWaveParams) (q s t : ℝ) :
    p.haloclineVelocity q s t 1 =
      -p.k * p.c * p.d * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by rfl

@[simp]
lemma haloclineVelocity_two (p : HaloclineWaveParams) (q s t : ℝ) :
    p.haloclineVelocity q s t 2 =
      -p.k * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by rfl

/-- Explicit-coefficient form of `haloclineVelocity` with $b = ma/k$ and $d = -fma/(k^2 \csf)$
expanded. -/
theorem haloclineVelocity_eq_v3 (p : HaloclineWaveParams) (q s t : ℝ) :
    p.haloclineVelocity q s t 0 =
      p.m * p.a * p.c * Real.exp (-p.m * s) * Real.cos (p.phase q t) ∧
    p.haloclineVelocity q s t 1 =
      (p.f * p.m * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t) ∧
    p.haloclineVelocity q s t 2 =
      -p.k * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  refine ⟨?_, ?_, rfl⟩
  · rw [haloclineVelocity_zero, b_def]; field_simp [hk]
  · rw [haloclineVelocity_one, d_def]; field_simp [hk, hc]

/-- Material acceleration $\frac{D\mathbf{U}}{Dt}$ in $\mathscr{H}(t)$. -/
def haloclineAccel (p : HaloclineWaveParams) (q s t : ℝ) : Fin 3 → ℝ
  | 0 => p.k ^ 2 * p.c ^ 2 * p.b * Real.exp (-p.m * s) * Real.sin (p.phase q t)
  | 1 => p.k ^ 2 * p.c ^ 2 * p.d * Real.exp (-p.m * s) * Real.cos (p.phase q t)
  | 2 => p.k ^ 2 * p.c ^ 2 * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)

@[simp]
lemma haloclineAccel_zero (p : HaloclineWaveParams) (q s t : ℝ) :
    p.haloclineAccel q s t 0 =
      p.k ^ 2 * p.c ^ 2 * p.b * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by rfl

@[simp]
lemma haloclineAccel_one (p : HaloclineWaveParams) (q s t : ℝ) :
    p.haloclineAccel q s t 1 =
      p.k ^ 2 * p.c ^ 2 * p.d * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by rfl

@[simp]
lemma haloclineAccel_two (p : HaloclineWaveParams) (q s t : ℝ) :
    p.haloclineAccel q s t 2 =
      p.k ^ 2 * p.c ^ 2 * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by rfl

/-- Explicit-coefficient form of `haloclineAccel` with $b = ma/k$ and $d = -fma/(k^2 \csf)$
expanded. -/
theorem haloclineAccel_eq_v3 (p : HaloclineWaveParams) (q s t : ℝ) :
    p.haloclineAccel q s t 0 =
      p.k * p.c ^ 2 * p.m * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t) ∧
    p.haloclineAccel q s t 1 =
      -p.f * p.m * p.a * p.c * Real.exp (-p.m * s) * Real.cos (p.phase q t) ∧
    p.haloclineAccel q s t 2 =
      p.k ^ 2 * p.c ^ 2 * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  refine ⟨?_, ?_, rfl⟩
  · rw [haloclineAccel_zero, b_def]; field_simp [hk]
  · rw [haloclineAccel_one, d_def]; field_simp [hk, hc]

/-- Time derivative of `haloclineMap` is `haloclineVelocity`. -/
theorem hasDerivAt_haloclineMap_t (p : HaloclineWaveParams) (q r s t : ℝ) (j : Fin 3) :
    HasDerivAt (fun t' ↦ p.haloclineMap q r s t' j) (p.haloclineVelocity q s t j) t := by
  have hθ := hasDerivAt_phase_t p q t
  fin_cases j
  · have hfn : (fun t' ↦ p.haloclineMap q r s t' ⟨0, by decide⟩) =
        fun t' ↦ q - p.b * Real.exp (-p.m * s) * Real.sin (p.phase q t') := by
      ext; exact p.haloclineMap_zero q r s _
    rw [hfn]
    refine (((hθ.sin).const_mul (p.b * Real.exp (-p.m * s))).const_sub q).congr_deriv ?_
    change _ = p.haloclineVelocity q s t 0
    rw [haloclineVelocity_zero]; ring
  · have hfn : (fun t' ↦ p.haloclineMap q r s t' ⟨1, by decide⟩) =
        fun t' ↦ r - p.d * Real.exp (-p.m * s) * Real.cos (p.phase q t') := by
      ext; exact p.haloclineMap_one q r s _
    rw [hfn]
    refine (((hθ.cos).const_mul (p.d * Real.exp (-p.m * s))).const_sub r).congr_deriv ?_
    change _ = p.haloclineVelocity q s t 1
    rw [haloclineVelocity_one]; ring
  · have hfn : (fun t' ↦ p.haloclineMap q r s t' ⟨2, by decide⟩) =
        fun t' ↦ -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t') := by
      ext; exact p.haloclineMap_two q r s _
    rw [hfn]
    refine (((hθ.cos).const_mul (p.a * Real.exp (-p.m * s))).const_sub (-p.d₀ + s)).congr_deriv ?_
    change _ = p.haloclineVelocity q s t 2
    rw [haloclineVelocity_two]; ring

/-- Time derivative of `haloclineVelocity` is `haloclineAccel`. -/
theorem hasDerivAt_haloclineVelocity_t (p : HaloclineWaveParams) (q s t : ℝ) (j : Fin 3) :
    HasDerivAt (fun t' ↦ p.haloclineVelocity q s t' j) (p.haloclineAccel q s t j) t := by
  have hθ := hasDerivAt_phase_t p q t
  fin_cases j
  · have hfn : (fun t' ↦ p.haloclineVelocity q s t' ⟨0, by decide⟩) =
        fun t' ↦ p.k * p.c * p.b * Real.exp (-p.m * s) * Real.cos (p.phase q t') := by
      ext; exact p.haloclineVelocity_zero q s _
    rw [hfn]
    refine ((hθ.cos).const_mul (p.k * p.c * p.b * Real.exp (-p.m * s))).congr_deriv ?_
    change _ = p.haloclineAccel q s t 0
    rw [haloclineAccel_zero]; ring
  · have hfn : (fun t' ↦ p.haloclineVelocity q s t' ⟨1, by decide⟩) =
        fun t' ↦ -p.k * p.c * p.d * Real.exp (-p.m * s) * Real.sin (p.phase q t') := by
      ext; exact p.haloclineVelocity_one q s _
    rw [hfn]
    refine ((hθ.sin).const_mul (-p.k * p.c * p.d * Real.exp (-p.m * s))).congr_deriv ?_
    change _ = p.haloclineAccel q s t 1
    rw [haloclineAccel_one]; ring
  · have hfn : (fun t' ↦ p.haloclineVelocity q s t' ⟨2, by decide⟩) =
        fun t' ↦ -p.k * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t') := by
      ext; exact p.haloclineVelocity_two q s _
    rw [hfn]
    refine ((hθ.sin).const_mul (-p.k * p.c * p.a * Real.exp (-p.m * s))).congr_deriv ?_
    change _ = p.haloclineAccel q s t 2
    rw [haloclineAccel_two]; ring

/-- Pressure distribution $P(q - \csf t, r, s)$ in the halocline layer $\mathscr{H}(t)$. -/
def haloclinePressure (p : HaloclineWaveParams) (P₁ q s t : ℝ) : ℝ :=
  P₁ - p.ρ₁ * p.g * s +
    (p.ρ₁ / 2) * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
      Real.exp (-2 * p.m * s) +
    p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) *
      Real.exp (-p.m * s) * Real.cos (p.phase q t)

lemma haloclinePressure_def (p : HaloclineWaveParams) (P₁ q s t : ℝ) :
    p.haloclinePressure P₁ q s t = P₁ - p.ρ₁ * p.g * s +
      (p.ρ₁ / 2) * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
        Real.exp (-2 * p.m * s) +
      p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) *
        Real.exp (-p.m * s) * Real.cos (p.phase q t) := by rfl

/-- Explicit-coefficient form of `haloclinePressure` with $b = ma/k$, $d = -fma/(k^2 \csf)$,
and the dispersion consistency relation $m^2(k^2\csf^2 - f^2) = k^4\csf^2$ substituted. -/
theorem haloclinePressure_eq_v3 (p : HaloclineWaveParams) (P₁ q s t : ℝ) :
    p.haloclinePressure P₁ q s t =
      P₁ + p.ρ₁ * ((p.k ^ 2 * p.c ^ 2 * p.a ^ 2 / 2) * Real.exp (-2 * p.m * s) +
        p.a * (p.m * (p.c ^ 2 - p.f ^ 2 / p.k ^ 2) + p.g) *
          Real.exp (-p.m * s) * Real.cos (p.phase q t) - p.g * s) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hm := p.m_sq_mul_sub_f_sq
  rw [haloclinePressure_def, b_def, d_def]
  generalize Real.exp (-2 * p.m * s) = E
  field_simp [hk, hc]
  linear_combination p.ρ₁ * p.a ^ 2 * E * hm

/-- Exact verification that `haloclineVelocity` and `haloclinePressure` satisfy the $f$-plane
Euler momentum equations with density $\rho_1$ in Lagrangian coordinates:
$\nabla_{(q,r,s)} P = -\rho_1 J \cdot (\frac{D\mathbf{U}}{Dt} + \Ell \mathbf{U} +
g \mathbf{e}_z)$. -/
theorem halocline_satisfies_lagrangian_fPlaneEuler (p : HaloclineWaveParams) (P₁ q r s t : ℝ) :
    deriv (fun q' ↦ p.haloclinePressure P₁ q' s t) q =
      -p.ρ₁ * (p.jacobianMatrix q s t 0 0 *
          (p.haloclineAccel q s t 0 - p.f * p.haloclineVelocity q s t 1) +
        p.jacobianMatrix q s t 0 1 *
          (p.haloclineAccel q s t 1 + p.f * p.haloclineVelocity q s t 0) +
        p.jacobianMatrix q s t 0 2 * (p.haloclineAccel q s t 2 + p.g)) ∧
    deriv (fun _ : ℝ ↦ p.haloclinePressure P₁ q s t) r =
      -p.ρ₁ * (p.jacobianMatrix q s t 1 0 *
          (p.haloclineAccel q s t 0 - p.f * p.haloclineVelocity q s t 1) +
        p.jacobianMatrix q s t 1 1 *
          (p.haloclineAccel q s t 1 + p.f * p.haloclineVelocity q s t 0) +
        p.jacobianMatrix q s t 1 2 * (p.haloclineAccel q s t 2 + p.g)) ∧
    deriv (fun s' ↦ p.haloclinePressure P₁ q s' t) s =
      -p.ρ₁ * (p.jacobianMatrix q s t 2 0 *
          (p.haloclineAccel q s t 0 - p.f * p.haloclineVelocity q s t 1) +
        p.jacobianMatrix q s t 2 1 *
          (p.haloclineAccel q s t 1 + p.f * p.haloclineVelocity q s t 0) +
        p.jacobianMatrix q s t 2 2 * (p.haloclineAccel q s t 2 + p.g)) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hm := p.m_sq_mul_sub_f_sq
  have hexp : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  have htrig := Real.sin_sq_add_cos_sq (p.phase q t)
  refine ⟨?_, ?_, ?_⟩
  · have hθ := hasDerivAt_phase_q p q t
    have hd : deriv (fun q' ↦ p.haloclinePressure P₁ q' s t) q =
        -p.k * p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) *
          Real.exp (-p.m * s) * Real.sin (p.phase q t) := by
      have h1 : HasDerivAt (fun q' ↦ p.haloclinePressure P₁ q' s t)
          (-p.k * p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) *
            Real.exp (-p.m * s) * Real.sin (p.phase q t)) q := by
        have hfn : (fun q' ↦ p.haloclinePressure P₁ q' s t) = fun q' ↦
            (P₁ - p.ρ₁ * p.g * s +
              p.ρ₁ / 2 * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
                Real.exp (-2 * p.m * s)) +
            p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) *
              Real.exp (-p.m * s) * Real.cos (p.phase q' t) := by
          ext q'; rw [haloclinePressure_def]
        rw [hfn]
        refine (((hθ.cos).const_mul (p.ρ₁ *
          (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) *
            Real.exp (-p.m * s))).const_add
            (P₁ - p.ρ₁ * p.g * s +
              p.ρ₁ / 2 * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
                Real.exp (-2 * p.m * s))).congr_deriv (by ring)
      exact h1.deriv
    rw [hd, jacobianMatrix_apply, jacobianMatrix_apply, jacobianMatrix_apply]
    simp only [haloclineAccel_zero, haloclineAccel_one, haloclineAccel_two,
      haloclineVelocity_zero, haloclineVelocity_one, b_def, d_def]
    generalize Real.exp (-p.m * s) = E
    field_simp [hk, hc]
    linear_combination -p.ρ₁ * p.a ^ 2 * Real.sin (p.phase q t) * Real.cos (p.phase q t) *
      E ^ 2 * hm
  · simp only [deriv_const, jacobianMatrix_apply, haloclineAccel_one, haloclineVelocity_zero,
      b_def, d_def]
    field_simp [hk, hc]
    ring
  · have he1 := hasDerivAt_exp_neg_two_m p.m s
    have he2 := hasDerivAt_exp_neg_m p.m s
    have hd : deriv (fun s' ↦ p.haloclinePressure P₁ q s' t) s =
        -p.ρ₁ * p.g - p.m * p.ρ₁ *
          (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
          Real.exp (-p.m * s) ^ 2 -
        p.m * p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) *
          Real.exp (-p.m * s) * Real.cos (p.phase q t) := by
      have h1 : HasDerivAt (fun s' ↦ p.haloclinePressure P₁ q s' t)
          (-p.ρ₁ * p.g - p.m * p.ρ₁ *
            (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
            Real.exp (-p.m * s) ^ 2 -
          p.m * p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) *
            Real.exp (-p.m * s) * Real.cos (p.phase q t)) s := by
        have ha1 : HasDerivAt (fun s' ↦ P₁ - p.ρ₁ * p.g * s') (-p.ρ₁ * p.g) s := by
          simpa using ((hasDerivAt_id s).const_mul (p.ρ₁ * p.g)).const_sub P₁
        have ha2 := he1.const_mul
          (p.ρ₁ / 2 * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c))
        have ha3 := (he2.const_mul
          (p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a))).mul_const
            (Real.cos (p.phase q t))
        have hfn : (fun s' ↦ p.haloclinePressure P₁ q s' t) = fun s' ↦
            (P₁ - p.ρ₁ * p.g * s') +
              (p.ρ₁ / 2 * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
                Real.exp (-2 * p.m * s')) +
              (p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) *
                Real.exp (-p.m * s') * Real.cos (p.phase q t)) := by
          ext s'; rw [haloclinePressure_def]
        rw [hfn]
        refine ((ha1.add ha2).add ha3).congr_deriv (by rw [hexp]; ring)
      exact h1.deriv
    rw [hd, jacobianMatrix_apply, jacobianMatrix_apply, jacobianMatrix_apply]
    simp only [haloclineAccel_zero, haloclineAccel_one, haloclineAccel_two,
      haloclineVelocity_zero, haloclineVelocity_one, b_def, d_def]
    generalize Real.exp (-p.m * s) = E
    field_simp [hk, hc]
    have hsin : Real.sin (p.phase q t) ^ 2 = 1 - Real.cos (p.phase q t) ^ 2 := by linarith
    rw [hsin]
    linear_combination
      -p.ρ₁ * p.a * E * Real.cos (p.phase q t) * (1 + p.m * p.a * E * Real.cos (p.phase q t)) * hm

/-! ### 3. Surface mixed layer $\mathscr{M}(t)$ above the halocline (Section 2.3) -/

/-- Lagrangian particle position $\mathbf{X}(q, r, s, t) = (x, y, z)$ in the upper layer
$\mathscr{M}(t)$ with uniform mean current $-\csf_0$. -/
def upperMap (p : HaloclineWaveParams) (q r s t : ℝ) : Fin 3 → ℝ
  | 0 => q - p.b * Real.exp (-p.m * s) * Real.sin (p.phase q t) - p.c₀ * t
  | 1 => r - p.d * Real.exp (-p.m * s) * Real.cos (p.phase q t)
  | 2 => -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)

@[simp]
lemma upperMap_zero (p : HaloclineWaveParams) (q r s t : ℝ) :
    p.upperMap q r s t 0 =
      q - p.b * Real.exp (-p.m * s) * Real.sin (p.phase q t) - p.c₀ * t := by rfl

@[simp]
lemma upperMap_one (p : HaloclineWaveParams) (q r s t : ℝ) :
    p.upperMap q r s t 1 = r - p.d * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by rfl

@[simp]
lemma upperMap_two (p : HaloclineWaveParams) (q r s t : ℝ) :
    p.upperMap q r s t 2 = -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by
  rfl

/-- Explicit-coefficient form of `upperMap` with $b = ma/k$ and $d = -fma/(k^2 \csf)$
expanded. -/
theorem upperMap_eq_v3 (p : HaloclineWaveParams) (q r s t : ℝ) :
    p.upperMap q r s t 0 =
      q - (p.m * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t) - p.c₀ * t ∧
    p.upperMap q r s t 1 =
      r + (p.f * p.m * p.a / (p.k ^ 2 * p.c)) * Real.exp (-p.m * s) * Real.cos (p.phase q t) ∧
    p.upperMap q r s t 2 =
      -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by
  refine ⟨?_, ?_, rfl⟩
  · rw [upperMap_zero, b_def]
  · rw [upperMap_one, d_def]; ring

/-- Particle velocity $(U, V, W) = \frac{D\mathbf{X}}{Dt}$ in the upper layer $\mathscr{M}(t)$. -/
def upperVelocity (p : HaloclineWaveParams) (q s t : ℝ) : Fin 3 → ℝ
  | 0 => p.k * p.c * p.b * Real.exp (-p.m * s) * Real.cos (p.phase q t) - p.c₀
  | 1 => -p.k * p.c * p.d * Real.exp (-p.m * s) * Real.sin (p.phase q t)
  | 2 => -p.k * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)

@[simp]
lemma upperVelocity_zero (p : HaloclineWaveParams) (q s t : ℝ) :
    p.upperVelocity q s t 0 =
      p.k * p.c * p.b * Real.exp (-p.m * s) * Real.cos (p.phase q t) - p.c₀ := by rfl

@[simp]
lemma upperVelocity_one (p : HaloclineWaveParams) (q s t : ℝ) :
    p.upperVelocity q s t 1 =
      -p.k * p.c * p.d * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by rfl

@[simp]
lemma upperVelocity_two (p : HaloclineWaveParams) (q s t : ℝ) :
    p.upperVelocity q s t 2 =
      -p.k * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by rfl

/-- Explicit-coefficient form of `upperVelocity` with $b = ma/k$ and $d = -fma/(k^2 \csf)$
expanded. -/
theorem upperVelocity_eq_v3 (p : HaloclineWaveParams) (q s t : ℝ) :
    p.upperVelocity q s t 0 =
      p.m * p.a * p.c * Real.exp (-p.m * s) * Real.cos (p.phase q t) - p.c₀ ∧
    p.upperVelocity q s t 1 =
      (p.f * p.m * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t) ∧
    p.upperVelocity q s t 2 =
      -p.k * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  refine ⟨?_, ?_, rfl⟩
  · rw [upperVelocity_zero, b_def]; field_simp [hk]
  · rw [upperVelocity_one, d_def]; field_simp [hk, hc]

/-- Time derivative of `upperMap` is `upperVelocity`. -/
theorem hasDerivAt_upperMap_t (p : HaloclineWaveParams) (q r s t : ℝ) (j : Fin 3) :
    HasDerivAt (fun t' ↦ p.upperMap q r s t' j) (p.upperVelocity q s t j) t := by
  fin_cases j
  · have hfn : (fun t' ↦ p.upperMap q r s t' ⟨0, by decide⟩) =
        fun t' ↦ p.haloclineMap q r s t' ⟨0, by decide⟩ - p.c₀ * t' := by
      ext t'; exact p.upperMap_zero q r s t'
    rw [hfn]
    have h0 := p.hasDerivAt_haloclineMap_t q r s t ⟨0, by decide⟩
    change HasDerivAt (fun t' ↦ p.haloclineMap q r s t' ⟨0, by decide⟩ - p.c₀ * t')
      (p.haloclineVelocity q s t ⟨0, by decide⟩ - p.c₀) t
    exact h0.sub (by simpa using (hasDerivAt_id t).const_mul p.c₀)
  · exact p.hasDerivAt_haloclineMap_t q r s t 1
  · exact p.hasDerivAt_haloclineMap_t q r s t 2

/-- Time derivative of `upperVelocity` is `haloclineAccel`. -/
theorem hasDerivAt_upperVelocity_t (p : HaloclineWaveParams) (q s t : ℝ) (j : Fin 3) :
    HasDerivAt (fun t' ↦ p.upperVelocity q s t' j) (p.haloclineAccel q s t j) t := by
  fin_cases j
  · have hfn : (fun t' ↦ p.upperVelocity q s t' ⟨0, by decide⟩) =
        fun t' ↦ p.haloclineVelocity q s t' ⟨0, by decide⟩ - p.c₀ := by
      ext t'; exact p.upperVelocity_zero q s t'
    rw [hfn]
    exact (p.hasDerivAt_haloclineVelocity_t q s t ⟨0, by decide⟩).sub_const p.c₀
  · exact p.hasDerivAt_haloclineVelocity_t q s t 1
  · exact p.hasDerivAt_haloclineVelocity_t q s t 2

/-- Pressure distribution $P(q - \csf t, r, s)$ in the upper layer $\mathscr{M}(t)$. -/
def upperPressure (p : HaloclineWaveParams) (P₀ q r s t : ℝ) : ℝ :=
  P₀ - p.ρ₀ * p.g * s + p.ρ₀ * p.f * p.c₀ * r +
    (p.ρ₀ / 2) * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
      Real.exp (-2 * p.m * s) +
    p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) *
      Real.exp (-p.m * s) * Real.cos (p.phase q t)

lemma upperPressure_def (p : HaloclineWaveParams) (P₀ q r s t : ℝ) :
    p.upperPressure P₀ q r s t = P₀ - p.ρ₀ * p.g * s + p.ρ₀ * p.f * p.c₀ * r +
      (p.ρ₀ / 2) * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
        Real.exp (-2 * p.m * s) +
      p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) *
        Real.exp (-p.m * s) * Real.cos (p.phase q t) := by rfl

/-- Explicit-coefficient form of `upperPressure` with $b = ma/k$, $d = -fma/(k^2 \csf)$,
and the dispersion consistency relation $m^2(k^2\csf^2 - f^2) = k^4\csf^2$ substituted. -/
theorem upperPressure_eq_v3 (p : HaloclineWaveParams) (P₀ q r s t : ℝ) :
    p.upperPressure P₀ q r s t =
      P₀ + p.ρ₀ * (p.f * p.c₀ * r +
        (p.k ^ 2 * p.c ^ 2 * p.a ^ 2 / 2) * Real.exp (-2 * p.m * s) +
        p.a * (p.g + p.m * p.c ^ 2 + p.m * (p.f ^ 2 / p.k ^ 2) * (p.c₀ / p.c - 1)) *
          Real.exp (-p.m * s) * Real.cos (p.phase q t) - p.g * s) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hm := p.m_sq_mul_sub_f_sq
  rw [upperPressure_def, b_def, d_def]
  generalize Real.exp (-2 * p.m * s) = E
  field_simp [hk, hc]
  linear_combination p.c * p.ρ₀ * p.a ^ 2 * E * hm

/-- Exact verification that `upperVelocity` and `upperPressure` satisfy the $f$-plane Euler
momentum equations with density $\rho_0$ in Lagrangian coordinates. -/
theorem upper_satisfies_lagrangian_fPlaneEuler (p : HaloclineWaveParams) (P₀ q r s t : ℝ) :
    deriv (fun q' ↦ p.upperPressure P₀ q' r s t) q =
      -p.ρ₀ * (p.jacobianMatrix q s t 0 0 *
          (p.haloclineAccel q s t 0 - p.f * p.upperVelocity q s t 1) +
        p.jacobianMatrix q s t 0 1 *
          (p.haloclineAccel q s t 1 + p.f * p.upperVelocity q s t 0) +
        p.jacobianMatrix q s t 0 2 * (p.haloclineAccel q s t 2 + p.g)) ∧
    deriv (fun r' ↦ p.upperPressure P₀ q r' s t) r =
      -p.ρ₀ * (p.jacobianMatrix q s t 1 0 *
          (p.haloclineAccel q s t 0 - p.f * p.upperVelocity q s t 1) +
        p.jacobianMatrix q s t 1 1 *
          (p.haloclineAccel q s t 1 + p.f * p.upperVelocity q s t 0) +
        p.jacobianMatrix q s t 1 2 * (p.haloclineAccel q s t 2 + p.g)) ∧
    deriv (fun s' ↦ p.upperPressure P₀ q r s' t) s =
      -p.ρ₀ * (p.jacobianMatrix q s t 2 0 *
          (p.haloclineAccel q s t 0 - p.f * p.upperVelocity q s t 1) +
        p.jacobianMatrix q s t 2 1 *
          (p.haloclineAccel q s t 1 + p.f * p.upperVelocity q s t 0) +
        p.jacobianMatrix q s t 2 2 * (p.haloclineAccel q s t 2 + p.g)) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hm := p.m_sq_mul_sub_f_sq
  have hexp : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  have htrig := Real.sin_sq_add_cos_sq (p.phase q t)
  refine ⟨?_, ?_, ?_⟩
  · have hθ := hasDerivAt_phase_q p q t
    have hd : deriv (fun q' ↦ p.upperPressure P₀ q' r s t) q =
        -p.k * p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) *
          Real.exp (-p.m * s) * Real.sin (p.phase q t) := by
      have h1 : HasDerivAt (fun q' ↦ p.upperPressure P₀ q' r s t)
          (-p.k * p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) *
            Real.exp (-p.m * s) * Real.sin (p.phase q t)) q := by
        have hfn : (fun q' ↦ p.upperPressure P₀ q' r s t) = fun q' ↦
            (P₀ - p.ρ₀ * p.g * s + p.ρ₀ * p.f * p.c₀ * r +
              p.ρ₀ / 2 * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
                Real.exp (-2 * p.m * s)) +
            p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) *
              Real.exp (-p.m * s) * Real.cos (p.phase q' t) := by
          ext q'; rw [upperPressure_def]
        rw [hfn]
        refine (((hθ.cos).const_mul (p.ρ₀ *
          (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) *
            Real.exp (-p.m * s))).const_add
            (P₀ - p.ρ₀ * p.g * s + p.ρ₀ * p.f * p.c₀ * r +
              p.ρ₀ / 2 * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
                Real.exp (-2 * p.m * s))).congr_deriv (by ring)
      exact h1.deriv
    rw [hd, jacobianMatrix_apply, jacobianMatrix_apply, jacobianMatrix_apply]
    simp only [haloclineAccel_zero, haloclineAccel_one, haloclineAccel_two,
      upperVelocity_zero, upperVelocity_one, b_def, d_def]
    generalize Real.exp (-p.m * s) = E
    field_simp [hk, hc]
    linear_combination -p.ρ₀ * p.a ^ 2 * p.c * Real.sin (p.phase q t) * Real.cos (p.phase q t) *
      E ^ 2 * hm
  · have hd : deriv (fun r' ↦ p.upperPressure P₀ q r' s t) r = p.ρ₀ * p.f * p.c₀ := by
      have h1 : HasDerivAt (fun r' ↦ p.upperPressure P₀ q r' s t) (p.ρ₀ * p.f * p.c₀) r := by
        have ha1 : HasDerivAt (fun r' ↦ P₀ - p.ρ₀ * p.g * s + p.ρ₀ * p.f * p.c₀ * r')
            (p.ρ₀ * p.f * p.c₀) r := by
          simpa using ((hasDerivAt_id r).const_mul (p.ρ₀ * p.f * p.c₀)).const_add
            (P₀ - p.ρ₀ * p.g * s)
        have hfn : (fun r' ↦ p.upperPressure P₀ q r' s t) = fun r' ↦
            (P₀ - p.ρ₀ * p.g * s + p.ρ₀ * p.f * p.c₀ * r') +
              ((p.ρ₀ / 2) * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
                Real.exp (-2 * p.m * s) +
              p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) *
                Real.exp (-p.m * s) * Real.cos (p.phase q t)) := by
          ext r'; rw [upperPressure_def]; ring
        rw [hfn]
        exact ha1.add_const _
      exact h1.deriv
    rw [hd, jacobianMatrix_apply, jacobianMatrix_apply, jacobianMatrix_apply]
    simp only [haloclineAccel_one, upperVelocity_zero, b_def, d_def]
    field_simp [hk, hc]
    ring
  · have he1 := hasDerivAt_exp_neg_two_m p.m s
    have he2 := hasDerivAt_exp_neg_m p.m s
    have hd : deriv (fun s' ↦ p.upperPressure P₀ q r s' t) s =
        -p.ρ₀ * p.g - p.m * p.ρ₀ *
          (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
          Real.exp (-p.m * s) ^ 2 -
        p.m * p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) *
          Real.exp (-p.m * s) * Real.cos (p.phase q t) := by
      have h1 : HasDerivAt (fun s' ↦ p.upperPressure P₀ q r s' t)
          (-p.ρ₀ * p.g - p.m * p.ρ₀ *
            (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
            Real.exp (-p.m * s) ^ 2 -
          p.m * p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) *
            Real.exp (-p.m * s) * Real.cos (p.phase q t)) s := by
        have ha1 : HasDerivAt (fun s' ↦ P₀ - p.ρ₀ * p.g * s' + p.ρ₀ * p.f * p.c₀ * r)
            (-p.ρ₀ * p.g) s := by
          simpa using (((hasDerivAt_id s).const_mul (p.ρ₀ * p.g)).const_sub P₀).add_const
            (p.ρ₀ * p.f * p.c₀ * r)
        have ha2 := he1.const_mul
          (p.ρ₀ / 2 * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c))
        have ha3 := (he2.const_mul
          (p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀))).mul_const
            (Real.cos (p.phase q t))
        have hfn : (fun s' ↦ p.upperPressure P₀ q r s' t) = fun s' ↦
            (P₀ - p.ρ₀ * p.g * s' + p.ρ₀ * p.f * p.c₀ * r) +
              (p.ρ₀ / 2 * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
                Real.exp (-2 * p.m * s')) +
              (p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) *
                Real.exp (-p.m * s') * Real.cos (p.phase q t)) := by
          ext s'; rw [upperPressure_def]
        rw [hfn]
        refine ((ha1.add ha2).add ha3).congr_deriv (by rw [hexp]; ring)
      exact h1.deriv
    rw [hd, jacobianMatrix_apply, jacobianMatrix_apply, jacobianMatrix_apply]
    simp only [haloclineAccel_zero, haloclineAccel_one, haloclineAccel_two,
      upperVelocity_zero, upperVelocity_one, b_def, d_def]
    generalize Real.exp (-p.m * s) = E
    field_simp [hk, hc]
    have hsin : Real.sin (p.phase q t) ^ 2 = 1 - Real.cos (p.phase q t) ^ 2 := by linarith
    rw [hsin]
    linear_combination
      -p.ρ₀ * p.a * p.c * E * Real.cos (p.phase q t) *
        (1 + p.m * p.a * E * Real.cos (p.phase q t)) * hm

/-- Spatial partial derivatives of `upperMap` with respect to $(q, r, s)$ match
`jacobianMatrix`, identically to `haloclineMap`. -/
theorem hasDerivAt_upperMap_q (p : HaloclineWaveParams) (q r s t : ℝ) (j : Fin 3) :
    HasDerivAt (fun q' ↦ p.upperMap q' r s t j) (p.jacobianMatrix q s t 0 j) q := by
  fin_cases j
  · have hfn : (fun q' ↦ p.upperMap q' r s t ⟨0, by decide⟩) =
        fun q' ↦ p.haloclineMap q' r s t ⟨0, by decide⟩ - p.c₀ * t := by
      ext q'; exact p.upperMap_zero q' r s t
    rw [hfn]
    exact (p.hasDerivAt_haloclineMap_q q r s t ⟨0, by decide⟩).sub_const (p.c₀ * t)
  · exact p.hasDerivAt_haloclineMap_q q r s t 1
  · exact p.hasDerivAt_haloclineMap_q q r s t 2

/-- Partial derivatives of `upperMap` with respect to $r$ match row 1 of `jacobianMatrix`. -/
theorem hasDerivAt_upperMap_r (p : HaloclineWaveParams) (q r s t : ℝ) (j : Fin 3) :
    HasDerivAt (fun r' ↦ p.upperMap q r' s t j) (p.jacobianMatrix q s t 1 j) r := by
  fin_cases j
  · have hfn : (fun r' ↦ p.upperMap q r' s t ⟨0, by decide⟩) =
        fun r' ↦ p.haloclineMap q r' s t ⟨0, by decide⟩ - p.c₀ * t := by
      ext r'; exact p.upperMap_zero q r' s t
    rw [hfn]
    exact (p.hasDerivAt_haloclineMap_r q r s t ⟨0, by decide⟩).sub_const (p.c₀ * t)
  · exact p.hasDerivAt_haloclineMap_r q r s t 1
  · exact p.hasDerivAt_haloclineMap_r q r s t 2

/-- Partial derivatives of `upperMap` with respect to $s$ match row 2 of `jacobianMatrix`. -/
theorem hasDerivAt_upperMap_s (p : HaloclineWaveParams) (q r s t : ℝ) (j : Fin 3) :
    HasDerivAt (fun s' ↦ p.upperMap q r s' t j) (p.jacobianMatrix q s t 2 j) s := by
  fin_cases j
  · have hfn : (fun s' ↦ p.upperMap q r s' t ⟨0, by decide⟩) =
        fun s' ↦ p.haloclineMap q r s' t ⟨0, by decide⟩ - p.c₀ * t := by
      ext s'; exact p.upperMap_zero q r s' t
    rw [hfn]
    exact (p.hasDerivAt_haloclineMap_s q r s t ⟨0, by decide⟩).sub_const (p.c₀ * t)
  · exact p.hasDerivAt_haloclineMap_s q r s t 1
  · exact p.hasDerivAt_haloclineMap_s q r s t 2

/-- The hydrostatic motionless deep layer has zero 3D Fréchet velocity gradient, hence all
coordinate partials, divergence, and curl vanish identically. -/
theorem deep_irrotational_and_incompressible (x : Fin 3 → ℝ) :
    fderiv ℝ (fun _ : Fin 3 → ℝ ↦ deepVelocity) x = 0 ∧
    (∀ i j : Fin 3, fderiv ℝ (fun _ : Fin 3 → ℝ ↦ deepVelocity) x (Pi.single j 1) i = 0) ∧
    (∑ i : Fin 3, fderiv ℝ (fun _ : Fin 3 → ℝ ↦ deepVelocity) x (Pi.single i 1) i = 0) ∧
    (fun i : Fin 3 ↦ match i with
      | 0 => fderiv ℝ (fun _ : Fin 3 → ℝ ↦ deepVelocity) x (Pi.single 1 1) 2 -
             fderiv ℝ (fun _ : Fin 3 → ℝ ↦ deepVelocity) x (Pi.single 2 1) 1
      | 1 => fderiv ℝ (fun _ : Fin 3 → ℝ ↦ deepVelocity) x (Pi.single 2 1) 0 -
             fderiv ℝ (fun _ : Fin 3 → ℝ ↦ deepVelocity) x (Pi.single 0 1) 2
      | 2 => fderiv ℝ (fun _ : Fin 3 → ℝ ↦ deepVelocity) x (Pi.single 0 1) 1 -
             fderiv ℝ (fun _ : Fin 3 → ℝ ↦ deepVelocity) x (Pi.single 1 1) 0) = 0 := by
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, implies_true,
    Finset.sum_const_zero, Fin.isValue, sub_self, true_and]
  ext i
  fin_cases i <;> rfl

end HaloclineWaveParams
end Papers.arxiv_2509_21378
