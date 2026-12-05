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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_21378.Layers

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Velocity Gradient Tensor, Lagrangian Mean Flows, and Vorticity

Formalizes the Eulerian velocity gradient tensor $\nabla\U$, Lagrangian velocity partial
derivatives, proportionality identities (`new2.tex:417–476`), and upper-layer Lagrangian mean
velocity (`\eqref{meanLagM}`, `new2.tex:262`) of Christian Puntini, *"Instability of the halocline
at the North Pole"* (`arXiv:2509.21378v3`), together with the vorticity vector and halocline
Lagrangian mean velocities retained from `arXiv:2509.21378v1` (`main.tex` Subsection 2.5).

## Main declarations
* `HaloclineWaveParams.velocityPartials`, `HaloclineWaveParams.hasDerivAt_haloclineVelocity_q`,
  `HaloclineWaveParams.hasDerivAt_haloclineVelocity_r`,
  `HaloclineWaveParams.hasDerivAt_haloclineVelocity_s` — Lagrangian velocity partials with
  respect to $(q, r, s)$ (`\eqref{velocityDerivatives}`, `new2.tex:457–472`).
* `HaloclineWaveParams.velocityGradient`,
  `HaloclineWaveParams.velocityPartials_mul_invJacobianMatrix_transpose`,
  `HaloclineWaveParams.velocityGradient_relations` — Eulerian velocity gradient tensor $\nabla\U$
  and linear proportionality identities (`\eqref{nablaU}`, `\eqref{relation}`, `new2.tex:417–476`).
* `HaloclineWaveParams.vorticityVec`, `HaloclineWaveParams.vorticityVec_eq_curl` — three-dimensional
  vorticity vector $\boldsymbol{\omega} = \nabla \times \U$ (`v1`, `main.tex:579–589`).
* `HaloclineWaveParams.wavelength`, `HaloclineWaveParams.wavePeriod`,
  `HaloclineWaveParams.meanLagrangianVelocity_halocline`,
  `HaloclineWaveParams.meanLagrangianVelocity_upper` — Stokes / Lagrangian mean velocities over
  one wave period $T = L/\csf$ (`\eqref{meanLagM}`, `new2.tex:262`).

## Source correspondence
* `new2.tex` (`arXiv:2509.21378v3`):
  - `\eqref{meanLagM}` (`new2.tex:262`): `meanLagrangianVelocity_upper`.
  - `\eqref{nablaU}` (`new2.tex:417–438`): `velocityGradient`,
    `velocityPartials_mul_invJacobianMatrix_transpose`.
  - `\eqref{velocityDerivatives}` (`new2.tex:457–472`): `velocityPartials`,
    `hasDerivAt_haloclineVelocity_q/r/s`, `hasDerivAt_upperVelocity_q/r/s`.
  - `\eqref{relation}` (`new2.tex:474–476`): `velocityGradient_relations`.
* Retained from `arXiv:2509.21378v1` (`main.tex` Subsection 2.5, omitted in `v3`):
  - `vorticityVec`, `vorticityVec_eq_curl`, `meanLagrangianVelocity_halocline`.

## Source notes
In `new2.tex:427–431`, the second matrix factor in `\eqref{nablaU}` is written with rows
$(q_x, r_x, s_x), (q_y, r_y, s_y), (q_z, r_z, s_z)$ as in `\eqref{18inverse}`, i.e. the transpose
of `invJacobianMatrix` when post-multiplying $\frac{\partial(U,V,W)}{\partial(q,r,s)}$.
-/

public noncomputable section
namespace Papers.arxiv_2509_21378
open scoped Matrix
namespace HaloclineWaveParams

lemma b_mul_k_eq (p : HaloclineWaveParams) : p.b * p.k = p.m * p.a := by
  rw [b_def]; exact div_mul_cancel₀ _ (ne_of_gt p.hk)

private lemma d_mul_k_sq_mul_c (p : HaloclineWaveParams) :
    p.d * p.k ^ 2 * p.c = -p.f * p.m * p.a := by
  rw [d_def]
  have hne : p.k ^ 2 * p.c ≠ 0 := mul_ne_zero (pow_ne_zero 2 (ne_of_gt p.hk)) p.hc
  calc -p.f * p.m * p.a / (p.k ^ 2 * p.c) * p.k ^ 2 * p.c
      = (-p.f * p.m * p.a / (p.k ^ 2 * p.c)) * (p.k ^ 2 * p.c) := by ring
    _ = -p.f * p.m * p.a := div_mul_cancel₀ _ hne

lemma d_mul_k_mul_c_eq (p : HaloclineWaveParams) :
    p.d * p.k * p.c = -(p.f * p.m * p.a / p.k) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  apply mul_right_cancel₀ hk
  calc p.d * p.k * p.c * p.k = p.d * p.k ^ 2 * p.c := by ring
    _ = -p.f * p.m * p.a := p.d_mul_k_sq_mul_c
    _ = -(p.f * p.m * p.a) := by ring
    _ = -(p.f * p.m * p.a / p.k * p.k) := by rw [div_mul_cancel₀ _ hk]
    _ = -(p.f * p.m * p.a / p.k) * p.k := by ring

/-! ### 1. Lagrangian velocity partial derivatives (`\eqref{velocityDerivatives}`) -/

/-- Matrix of Lagrangian partial derivatives $\frac{\partial(U, V, W)}{\partial(q, r, s)}$,
with rows $(U, V, W)$ and columns $(q, r, s)$. -/
def velocityPartials (p : HaloclineWaveParams) (q s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -p.k * p.a * p.m * p.c * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | 0, 1 => 0
    | 0, 2 => -p.a * p.m ^ 2 * p.c * Real.exp (-p.m * s) * Real.cos (p.phase q t)
    | 1, 0 => p.f * p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)
    | 1, 1 => 0
    | 1, 2 => -p.f * (p.a * p.m ^ 2 / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | 2, 0 => -p.k ^ 2 * p.c * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)
    | 2, 1 => 0
    | 2, 2 => p.k * p.m * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)

lemma velocityPartials_apply (p : HaloclineWaveParams) (q s t : ℝ) (i j : Fin 3) :
    p.velocityPartials q s t i j = match i, j with
      | 0, 0 => -p.k * p.a * p.m * p.c * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 0, 1 => 0
      | 0, 2 => -p.a * p.m ^ 2 * p.c * Real.exp (-p.m * s) * Real.cos (p.phase q t)
      | 1, 0 => p.f * p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)
      | 1, 1 => 0
      | 1, 2 => -p.f * (p.a * p.m ^ 2 / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 2, 0 => -p.k ^ 2 * p.c * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)
      | 2, 1 => 0
      | 2, 2 => p.k * p.m * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by rfl

/-- Partial derivatives of `haloclineVelocity` with respect to $q$. -/
theorem hasDerivAt_haloclineVelocity_q (p : HaloclineWaveParams) (q s t : ℝ) (i : Fin 3) :
    HasDerivAt (fun q' ↦ p.haloclineVelocity q' s t i) (p.velocityPartials q s t i 0) q := by
  have hθ := hasDerivAt_phase_q p q t
  fin_cases i
  · have hfn : (fun q' ↦ p.haloclineVelocity q' s t ⟨0, by decide⟩) =
        fun q' ↦ p.k * p.c * p.b * Real.exp (-p.m * s) * Real.cos (p.phase q' t) := by
      ext; exact p.haloclineVelocity_zero _ s t
    rw [hfn]
    refine ((hθ.cos).const_mul (p.k * p.c * p.b * Real.exp (-p.m * s))).congr_deriv ?_
    rw [velocityPartials_apply]
    have hb := p.b_mul_k_eq
    calc p.k * p.c * p.b * Real.exp (-p.m * s) * (-Real.sin (p.phase q t) * p.k)
        = -p.k * (p.b * p.k) * p.c * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by ring
      _ = -p.k * p.a * p.m * p.c * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by
          rw [hb]; ring
  · have hfn : (fun q' ↦ p.haloclineVelocity q' s t ⟨1, by decide⟩) =
        fun q' ↦ -p.k * p.c * p.d * Real.exp (-p.m * s) * Real.sin (p.phase q' t) := by
      ext; exact p.haloclineVelocity_one _ s t
    rw [hfn]
    refine ((hθ.sin).const_mul (-p.k * p.c * p.d * Real.exp (-p.m * s))).congr_deriv ?_
    rw [velocityPartials_apply]
    have hd := p.d_mul_k_sq_mul_c
    calc -p.k * p.c * p.d * Real.exp (-p.m * s) * (Real.cos (p.phase q t) * p.k)
        = -(p.d * p.k ^ 2 * p.c) * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by ring
      _ = p.f * p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by rw [hd]; ring
  · have hfn : (fun q' ↦ p.haloclineVelocity q' s t ⟨2, by decide⟩) =
        fun q' ↦ -p.k * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q' t) := by
      ext; exact p.haloclineVelocity_two _ s t
    rw [hfn]
    refine ((hθ.sin).const_mul (-p.k * p.c * p.a * Real.exp (-p.m * s))).congr_deriv ?_
    rw [velocityPartials_apply]; ring

/-- Partial derivatives of `haloclineVelocity` with respect to $r$ vanish. -/
theorem hasDerivAt_haloclineVelocity_r (p : HaloclineWaveParams) (q r s t : ℝ) (i : Fin 3) :
    HasDerivAt (fun _ : ℝ ↦ p.haloclineVelocity q s t i) (p.velocityPartials q s t i 1) r := by
  fin_cases i <;>
    simp only [velocityPartials_apply] <;>
    exact hasDerivAt_const r _

/-- Partial derivatives of `haloclineVelocity` with respect to $s$. -/
theorem hasDerivAt_haloclineVelocity_s (p : HaloclineWaveParams) (q s t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s' ↦ p.haloclineVelocity q s' t i) (p.velocityPartials q s t i 2) s := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hexp := hasDerivAt_exp_neg_m p.m s
  fin_cases i
  · have hfn : (fun s' ↦ p.haloclineVelocity q s' t ⟨0, by decide⟩) =
        fun s' ↦ p.k * p.c * p.b * Real.exp (-p.m * s') * Real.cos (p.phase q t) := by
      ext; exact p.haloclineVelocity_zero q _ t
    rw [hfn]
    refine ((hexp.const_mul (p.k * p.c * p.b)).mul_const (Real.cos (p.phase q t))).congr_deriv ?_
    rw [velocityPartials_apply]
    have hb := p.b_mul_k_eq
    calc p.k * p.c * p.b * (-p.m * Real.exp (-p.m * s)) * Real.cos (p.phase q t)
        = -(p.b * p.k) * p.m * p.c * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by ring
      _ = -p.a * p.m ^ 2 * p.c * Real.exp (-p.m * s) * Real.cos (p.phase q t) := by
          rw [hb]; ring
  · have hfn : (fun s' ↦ p.haloclineVelocity q s' t ⟨1, by decide⟩) =
        fun s' ↦ -p.k * p.c * p.d * Real.exp (-p.m * s') * Real.sin (p.phase q t) := by
      ext; exact p.haloclineVelocity_one q _ t
    rw [hfn]
    refine ((hexp.const_mul (-p.k * p.c * p.d)).mul_const (Real.sin (p.phase q t))).congr_deriv ?_
    rw [velocityPartials_apply]
    have hd := p.d_mul_k_mul_c_eq
    calc -p.k * p.c * p.d * (-p.m * Real.exp (-p.m * s)) * Real.sin (p.phase q t)
        = (p.d * p.k * p.c) * p.m * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by ring
      _ = -(p.f * p.m * p.a / p.k) * p.m * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by
          rw [hd]
      _ = -p.f * (p.a * p.m ^ 2 / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t) := by ring
  · have hfn : (fun s' ↦ p.haloclineVelocity q s' t ⟨2, by decide⟩) =
        fun s' ↦ -p.k * p.c * p.a * Real.exp (-p.m * s') * Real.sin (p.phase q t) := by
      ext; exact p.haloclineVelocity_two q _ t
    rw [hfn]
    refine ((hexp.const_mul (-p.k * p.c * p.a)).mul_const (Real.sin (p.phase q t))).congr_deriv ?_
    rw [velocityPartials_apply]; ring

/-- Partial derivatives of `upperVelocity` with respect to $q$ match `velocityPartials`. -/
theorem hasDerivAt_upperVelocity_q (p : HaloclineWaveParams) (q s t : ℝ) (i : Fin 3) :
    HasDerivAt (fun q' ↦ p.upperVelocity q' s t i) (p.velocityPartials q s t i 0) q := by
  fin_cases i
  · change HasDerivAt (fun q' ↦ p.upperVelocity q' s t 0) (p.velocityPartials q s t 0 0) q
    have hfn : (fun q' ↦ p.upperVelocity q' s t 0) =
        fun q' ↦ p.haloclineVelocity q' s t 0 - p.c₀ := by
      ext q'; rw [upperVelocity_zero, haloclineVelocity_zero]
    rw [hfn]
    exact (p.hasDerivAt_haloclineVelocity_q q s t 0).sub_const p.c₀
  · change HasDerivAt (fun q' ↦ p.upperVelocity q' s t 1) (p.velocityPartials q s t 1 0) q
    have hfn : (fun q' ↦ p.upperVelocity q' s t 1) =
        fun q' ↦ p.haloclineVelocity q' s t 1 := by
      ext q'; rw [upperVelocity_one, haloclineVelocity_one]
    rw [hfn]
    exact p.hasDerivAt_haloclineVelocity_q q s t 1
  · change HasDerivAt (fun q' ↦ p.upperVelocity q' s t 2) (p.velocityPartials q s t 2 0) q
    have hfn : (fun q' ↦ p.upperVelocity q' s t 2) =
        fun q' ↦ p.haloclineVelocity q' s t 2 := by
      ext q'; rw [upperVelocity_two, haloclineVelocity_two]
    rw [hfn]
    exact p.hasDerivAt_haloclineVelocity_q q s t 2

/-- Partial derivatives of `upperVelocity` with respect to $r$ match `velocityPartials`. -/
theorem hasDerivAt_upperVelocity_r (p : HaloclineWaveParams) (q r s t : ℝ) (i : Fin 3) :
    HasDerivAt (fun _ : ℝ ↦ p.upperVelocity q s t i) (p.velocityPartials q s t i 1) r := by
  fin_cases i <;>
    simp only [velocityPartials_apply] <;>
    exact hasDerivAt_const r _

/-- Partial derivatives of `upperVelocity` with respect to $s$ match `velocityPartials`. -/
theorem hasDerivAt_upperVelocity_s (p : HaloclineWaveParams) (q s t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s' ↦ p.upperVelocity q s' t i) (p.velocityPartials q s t i 2) s := by
  fin_cases i
  · change HasDerivAt (fun s' ↦ p.upperVelocity q s' t 0) (p.velocityPartials q s t 0 2) s
    have hfn : (fun s' ↦ p.upperVelocity q s' t 0) =
        fun s' ↦ p.haloclineVelocity q s' t 0 - p.c₀ := by
      ext s'; rw [upperVelocity_zero, haloclineVelocity_zero]
    rw [hfn]
    exact (p.hasDerivAt_haloclineVelocity_s q s t 0).sub_const p.c₀
  · change HasDerivAt (fun s' ↦ p.upperVelocity q s' t 1) (p.velocityPartials q s t 1 2) s
    have hfn : (fun s' ↦ p.upperVelocity q s' t 1) =
        fun s' ↦ p.haloclineVelocity q s' t 1 := by
      ext s'; rw [upperVelocity_one, haloclineVelocity_one]
    rw [hfn]
    exact p.hasDerivAt_haloclineVelocity_s q s t 1
  · change HasDerivAt (fun s' ↦ p.upperVelocity q s' t 2) (p.velocityPartials q s t 2 2) s
    have hfn : (fun s' ↦ p.upperVelocity q s' t 2) =
        fun s' ↦ p.haloclineVelocity q s' t 2 := by
      ext s'; rw [upperVelocity_two, haloclineVelocity_two]
    rw [hfn]
    exact p.hasDerivAt_haloclineVelocity_s q s t 2

/-! ### 2. Eulerian velocity gradient tensor $\nabla\U$ (`\eqref{nablaU}`, `\eqref{relation}`) -/

/-- Eulerian velocity gradient tensor $\nabla \U$, shared by both the
halocline layer $\mathscr{H}(t)$ and the upper layer $\mathscr{M}(t)$. -/
def velocityGradient (p : HaloclineWaveParams) (q s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (p.jacobianDet s)⁻¹ * match i, j with
    | 0, 0 => -p.m * p.a * p.c * p.k * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | 0, 1 => 0
    | 0, 2 => p.m ^ 2 * p.a * p.c * Real.exp (-p.m * s) *
        (p.m * p.a * Real.exp (-p.m * s) - Real.cos (p.phase q t))
    | 1, 0 => p.f * p.m * p.a * Real.exp (-p.m * s) *
        (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s))
    | 1, 1 => 0
    | 1, 2 => -(p.f * p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | 2, 0 => -p.k ^ 2 * p.c * p.a * Real.exp (-p.m * s) *
        (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s))
    | 2, 1 => 0
    | 2, 2 => p.k * p.m * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)

lemma velocityGradient_apply (p : HaloclineWaveParams) (q s t : ℝ) (i j : Fin 3) :
    p.velocityGradient q s t i j = (p.jacobianDet s)⁻¹ * (match i, j with
      | 0, 0 => -p.m * p.a * p.c * p.k * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 0, 1 => 0
      | 0, 2 => p.m ^ 2 * p.a * p.c * Real.exp (-p.m * s) *
          (p.m * p.a * Real.exp (-p.m * s) - Real.cos (p.phase q t))
      | 1, 0 => p.f * p.m * p.a * Real.exp (-p.m * s) *
          (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s))
      | 1, 1 => 0
      | 1, 2 => -(p.f * p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 2, 0 => -p.k ^ 2 * p.c * p.a * Real.exp (-p.m * s) *
          (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s))
      | 2, 1 => 0
      | 2, 2 => p.k * p.m * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)) := by rfl

/-- Exact matrix chain-rule identity:
$\nabla \U = \frac{\partial(U, V, W)}{\partial(q, r, s)}
\left(\frac{\partial(q, r, s)}{\partial(x, y, z)}\right)^T$. -/
theorem velocityPartials_mul_invJacobianMatrix_transpose (p : HaloclineWaveParams) (q s t : ℝ) :
    p.velocityPartials q s t * (p.invJacobianMatrix q s t)ᵀ = p.velocityGradient q s t := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have htrig := Real.sin_sq_add_cos_sq (p.phase q t)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      velocityPartials_apply, invJacobianMatrix_apply, velocityGradient_apply] <;>
    generalize Real.exp (-p.m * s) = E
  · ring
  · ring
  · apply mul_right_cancel₀ hk
    calc ((-p.k * p.a * p.m * p.c * E * Real.sin (p.phase q t)) *
            ((p.jacobianDet s)⁻¹ * (-(p.m ^ 2 * p.a * E * Real.sin (p.phase q t)) / p.k)) +
          0 * ((p.jacobianDet s)⁻¹ * _) +
          (-p.a * p.m ^ 2 * p.c * E * Real.cos (p.phase q t)) *
            ((p.jacobianDet s)⁻¹ * (1 - p.m * p.a * E * Real.cos (p.phase q t)))) * p.k
        = (p.jacobianDet s)⁻¹ * p.m ^ 2 * p.a * p.c * E *
            (p.m * p.a * E * ((1 / p.k * p.k) * Real.sin (p.phase q t) ^ 2 +
              Real.cos (p.phase q t) ^ 2) -
              Real.cos (p.phase q t)) * p.k := by ring
      _ = (p.jacobianDet s)⁻¹ * p.m ^ 2 * p.a * p.c * E *
            (p.m * p.a * E * (Real.sin (p.phase q t) ^ 2 + Real.cos (p.phase q t) ^ 2) -
              Real.cos (p.phase q t)) * p.k := by
          rw [one_div_mul_cancel hk, one_mul]
      _ = (p.jacobianDet s)⁻¹ *
            (p.m ^ 2 * p.a * p.c * E * (p.m * p.a * E - Real.cos (p.phase q t))) * p.k := by
          rw [htrig]; ring
  · calc (p.f * p.m * p.a * E * Real.cos (p.phase q t)) *
          ((p.jacobianDet s)⁻¹ * (1 + p.m * p.a * E * Real.cos (p.phase q t))) +
        0 * ((p.jacobianDet s)⁻¹ * _) +
        (-p.f * (p.a * p.m ^ 2 / p.k) * E * Real.sin (p.phase q t)) *
          ((p.jacobianDet s)⁻¹ * (-p.k * p.a * E * Real.sin (p.phase q t)))
      = (p.jacobianDet s)⁻¹ * p.f * p.m * p.a * E *
          (Real.cos (p.phase q t) + p.m * p.a * E *
            (Real.cos (p.phase q t) ^ 2 + (1 / p.k * p.k) * Real.sin (p.phase q t) ^ 2)) := by
          ring
    _ = (p.jacobianDet s)⁻¹ * p.f * p.m * p.a * E *
          (Real.cos (p.phase q t) + p.m * p.a * E *
            (Real.cos (p.phase q t) ^ 2 + Real.sin (p.phase q t) ^ 2)) := by
        rw [one_div_mul_cancel hk, one_mul]
    _ = (p.jacobianDet s)⁻¹ *
          (p.f * p.m * p.a * E * (Real.cos (p.phase q t) + p.m * p.a * E)) := by
        linear_combination
          (p.jacobianDet s)⁻¹ * p.f * p.m ^ 2 * p.a ^ 2 * E ^ 2 * htrig
  · ring
  · ring
  · calc (-p.k ^ 2 * p.c * p.a * E * Real.cos (p.phase q t)) *
          ((p.jacobianDet s)⁻¹ * (1 + p.m * p.a * E * Real.cos (p.phase q t))) +
        0 * ((p.jacobianDet s)⁻¹ * _) +
        (p.k * p.m * p.c * p.a * E * Real.sin (p.phase q t)) *
          ((p.jacobianDet s)⁻¹ * (-p.k * p.a * E * Real.sin (p.phase q t)))
      = (p.jacobianDet s)⁻¹ * (-p.k ^ 2 * p.c * p.a * E *
          (Real.cos (p.phase q t) + p.m * p.a * E *
            (Real.cos (p.phase q t) ^ 2 + Real.sin (p.phase q t) ^ 2))) := by ring
    _ = (p.jacobianDet s)⁻¹ * (-p.k ^ 2 * p.c * p.a * E *
          (Real.cos (p.phase q t) + p.m * p.a * E)) := by
        linear_combination
          (p.jacobianDet s)⁻¹ * (-p.k ^ 2 * p.c * p.a ^ 2 * p.m * E ^ 2) * htrig
  · ring
  · apply mul_right_cancel₀ hk
    calc ((-p.k ^ 2 * p.c * p.a * E * Real.cos (p.phase q t)) *
            ((p.jacobianDet s)⁻¹ * (-(p.m ^ 2 * p.a * E * Real.sin (p.phase q t)) / p.k)) +
          0 * ((p.jacobianDet s)⁻¹ * _) +
          (p.k * p.m * p.c * p.a * E * Real.sin (p.phase q t)) *
            ((p.jacobianDet s)⁻¹ * (1 - p.m * p.a * E * Real.cos (p.phase q t)))) * p.k
        = (p.jacobianDet s)⁻¹ * (p.k * p.m * p.c * p.a * E * Real.sin (p.phase q t) +
            p.k * p.m ^ 2 * p.c * p.a ^ 2 * E ^ 2 * Real.sin (p.phase q t) *
              Real.cos (p.phase q t) * (1 / p.k * p.k - 1)) * p.k := by ring
      _ = (p.jacobianDet s)⁻¹ *
            (p.k * p.m * p.c * p.a * E * Real.sin (p.phase q t)) * p.k := by
          rw [one_div_mul_cancel hk]; ring

/-- Transposed chain-rule identity:
$\frac{\partial(q, r, s)}{\partial(x, y, z)}
\left(\frac{\partial(U, V, W)}{\partial(q, r, s)}\right)^T = (\nabla \U)^T$. -/
theorem invJacobianMatrix_mul_velocityPartials_transpose (p : HaloclineWaveParams) (q s t : ℝ) :
    p.invJacobianMatrix q s t * (p.velocityPartials q s t)ᵀ = (p.velocityGradient q s t)ᵀ := by
  calc p.invJacobianMatrix q s t * (p.velocityPartials q s t)ᵀ
      = ((p.invJacobianMatrix q s t)ᵀ)ᵀ * (p.velocityPartials q s t)ᵀ := by
          rw [Matrix.transpose_transpose]
    _ = (p.velocityPartials q s t * (p.invJacobianMatrix q s t)ᵀ)ᵀ := by
          rw [Matrix.transpose_mul]
    _ = (p.velocityGradient q s t)ᵀ := by
          rw [p.velocityPartials_mul_invJacobianMatrix_transpose]

/-- If a matrix $G$ satisfies the chain rule $\frac{\partial(U,V,W)}{\partial(q,r,s)} = G J^T$
at a point with $\Delta(s) \neq 0$, then $G = \nabla \U$. -/
theorem velocityGradient_of_chainRule (p : HaloclineWaveParams) (q s t : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hchain : p.velocityPartials q s t = G * (p.jacobianMatrix q s t)ᵀ) :
    G = p.velocityGradient q s t := by
  rw [← p.velocityPartials_mul_invJacobianMatrix_transpose, hchain, Matrix.mul_assoc,
    ← Matrix.transpose_mul, p.invJacobianMatrix_mul_jacobianMatrix q s t hΔ,
    Matrix.transpose_one, Matrix.mul_one]

/-- Structural velocity-gradient relations:
$U_x = -W_z$ (hence $\nabla \cdot \U = 0$), $V_x = -\frac{fm}{k^2\csf} W_x$, and
$V_z = -\frac{fm}{k^2\csf} W_z$. -/
theorem velocityGradient_relations (p : HaloclineWaveParams) (q s t : ℝ) :
    p.velocityGradient q s t 0 0 = -p.velocityGradient q s t 2 2 ∧
    (p.velocityGradient q s t).trace = 0 ∧
    p.velocityGradient q s t 1 0 =
      -(p.f * p.m / (p.k ^ 2 * p.c)) * p.velocityGradient q s t 2 0 ∧
    p.velocityGradient q s t 1 2 =
      -(p.f * p.m / (p.k ^ 2 * p.c)) * p.velocityGradient q s t 2 2 := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hden : p.k ^ 2 * p.c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hk) hc
  have hcancel : (p.f * p.m / (p.k ^ 2 * p.c)) * (p.k ^ 2 * p.c) = p.f * p.m :=
    div_mul_cancel₀ _ hden
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, velocityGradient_apply]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · apply mul_right_cancel₀ hden
    calc (p.jacobianDet s)⁻¹ *
          (p.f * p.m * p.a * Real.exp (-p.m * s) *
            (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s))) * (p.k ^ 2 * p.c)
        = (p.f * p.m) *
            ((p.jacobianDet s)⁻¹ * (p.a * Real.exp (-p.m * s) *
              (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s)))) *
            (p.k ^ 2 * p.c) := by ring
      _ = ((p.f * p.m / (p.k ^ 2 * p.c)) * (p.k ^ 2 * p.c)) *
            ((p.jacobianDet s)⁻¹ * (p.a * Real.exp (-p.m * s) *
              (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s)))) *
            (p.k ^ 2 * p.c) := by rw [hcancel]
      _ = -(p.f * p.m / (p.k ^ 2 * p.c)) *
            ((p.jacobianDet s)⁻¹ * (-p.k ^ 2 * p.c * p.a * Real.exp (-p.m * s) *
              (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s)))) *
            (p.k ^ 2 * p.c) := by ring
  · apply mul_right_cancel₀ hden
    have hk_cancel : p.f * p.m ^ 2 * p.a / p.k * p.k = p.f * p.m ^ 2 * p.a :=
      div_mul_cancel₀ _ hk
    calc (p.jacobianDet s)⁻¹ *
          (-(p.f * p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t)) *
          (p.k ^ 2 * p.c)
        = -(p.jacobianDet s)⁻¹ *
            (p.f * p.m ^ 2 * p.a / p.k * p.k) * p.k * p.c *
              Real.exp (-p.m * s) * Real.sin (p.phase q t) := by ring
      _ = -(p.f * p.m) * ((p.jacobianDet s)⁻¹ *
            (p.k * p.m * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t))) := by
          rw [hk_cancel]; ring
      _ = -((p.f * p.m / (p.k ^ 2 * p.c)) * (p.k ^ 2 * p.c)) *
            ((p.jacobianDet s)⁻¹ * (p.k * p.m * p.c * p.a *
              Real.exp (-p.m * s) * Real.sin (p.phase q t))) := by rw [hcancel]
      _ = -(p.f * p.m / (p.k ^ 2 * p.c)) *
            ((p.jacobianDet s)⁻¹ * (p.k * p.m * p.c * p.a *
              Real.exp (-p.m * s) * Real.sin (p.phase q t))) * (p.k ^ 2 * p.c) := by ring

/-! ### 3. Vorticity vector $\boldsymbol{\omega} = \nabla \times \U$ (`main.tex:579–582`) -/

/-- Explicit vorticity vector $\boldsymbol{\omega}$ in $\mathscr{H}(t)$ and $\mathscr{M}(t)$. -/
def vorticityVec (p : HaloclineWaveParams) (q s t : ℝ) : Fin 3 → ℝ
  | 0 => (p.m ^ 2 * p.a * p.f / (p.k * p.jacobianDet s)) *
      Real.exp (-p.m * s) * Real.sin (p.phase q t)
  | 1 => ((p.c * p.a * (p.k ^ 2 - p.m ^ 2) * Real.cos (p.phase q t) +
      p.c * p.m * p.a ^ 2 * (p.m ^ 2 + p.k ^ 2) * Real.exp (-p.m * s)) / p.jacobianDet s) *
      Real.exp (-p.m * s)
  | 2 => (p.f * p.m * p.a * (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s)) /
      p.jacobianDet s) * Real.exp (-p.m * s)

lemma vorticityVec_apply (p : HaloclineWaveParams) (q s t : ℝ) (i : Fin 3) :
    p.vorticityVec q s t i = match i with
      | 0 => (p.m ^ 2 * p.a * p.f / (p.k * p.jacobianDet s)) *
          Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 1 => ((p.c * p.a * (p.k ^ 2 - p.m ^ 2) * Real.cos (p.phase q t) +
          p.c * p.m * p.a ^ 2 * (p.m ^ 2 + p.k ^ 2) * Real.exp (-p.m * s)) / p.jacobianDet s) *
          Real.exp (-p.m * s)
      | 2 => (p.f * p.m * p.a * (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s)) /
          p.jacobianDet s) * Real.exp (-p.m * s) := by rfl

/-- `vorticityVec` equals the curl $(W_y - V_z, U_z - W_x, V_x - U_y)$ computed from
`velocityGradient`. -/
theorem vorticityVec_eq_curl (p : HaloclineWaveParams) (q s t : ℝ) :
    p.vorticityVec q s t 0 = p.velocityGradient q s t 2 1 - p.velocityGradient q s t 1 2 ∧
    p.vorticityVec q s t 1 = p.velocityGradient q s t 0 2 - p.velocityGradient q s t 2 0 ∧
    p.vorticityVec q s t 2 = p.velocityGradient q s t 1 0 - p.velocityGradient q s t 0 1 := by
  simp only [vorticityVec_apply, velocityGradient_apply, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_inv]; ring
  · ring
  · ring

/-! ### 4. Mean Lagrangian velocities (`main.tex:663–665`, `\eqref{meanLagM}`) -/

/-- Wavelength $L = 2\pi / k > 0$. -/
def wavelength (p : HaloclineWaveParams) : ℝ := 2 * Real.pi / p.k

lemma wavelength_def (p : HaloclineWaveParams) : p.wavelength = 2 * Real.pi / p.k := by rfl

lemma wavelength_pos (p : HaloclineWaveParams) : 0 < p.wavelength :=
  div_pos (mul_pos two_pos Real.pi_pos) p.hk

/-- Wave period $T = L / \csf = 2\pi / (k\csf) \neq 0$. -/
def wavePeriod (p : HaloclineWaveParams) : ℝ := p.wavelength / p.c

lemma wavePeriod_def (p : HaloclineWaveParams) : p.wavePeriod = p.wavelength / p.c := by rfl

lemma phase_sub_wavePeriod (p : HaloclineWaveParams) (q t : ℝ) :
    p.phase q (t + p.wavePeriod) = p.phase q t - 2 * Real.pi := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  rw [phase_def, phase_def, wavePeriod_def, wavelength_def]
  calc p.k * (q - p.c * (t + 2 * Real.pi / p.k / p.c))
      = p.k * (q - p.c * t) - (p.k / p.k) * (2 * Real.pi * (p.c / p.c)) := by ring
    _ = p.k * (q - p.c * t) - 2 * Real.pi := by
        rw [div_self hk, div_self hc]; ring

/-- Mean Lagrangian velocity over one wave period $T = L/\csf$ in the halocline layer
$\mathscr{H}(t)$ vanishes in all three components. -/
theorem meanLagrangianVelocity_halocline (p : HaloclineWaveParams) (q s : ℝ) (i : Fin 3) :
    (p.wavePeriod)⁻¹ * ∫ t in (0 : ℝ)..p.wavePeriod, p.haloclineVelocity q s t i = 0 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) p.wavePeriod,
      HasDerivAt (fun t' ↦ p.haloclineMap q 0 s t' i) (p.haloclineVelocity q s t i) t :=
    fun t _ ↦ p.hasDerivAt_haloclineMap_t q 0 s t i
  have hint : IntervalIntegrable (fun t ↦ p.haloclineVelocity q s t i)
      MeasureTheory.volume 0 p.wavePeriod :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (p.hasDerivAt_haloclineVelocity_t q s t i).continuousAt).intervalIntegrable 0 p.wavePeriod
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : p.haloclineMap q 0 s p.wavePeriod i = p.haloclineMap q 0 s 0 i := by
    have hp : p.phase q p.wavePeriod = p.phase q 0 - 2 * Real.pi := by
      simpa using p.phase_sub_wavePeriod q 0
    fin_cases i <;> simp [hp]
  rw [hper, sub_self, mul_zero]

/-- Mean Lagrangian velocity over one wave period $T = L/\csf$ in the upper layer $\mathscr{M}(t)$
equals $(-\csf_0, 0, 0)$. -/
theorem meanLagrangianVelocity_upper (p : HaloclineWaveParams) (q s : ℝ) (i : Fin 3) :
    (p.wavePeriod)⁻¹ * ∫ t in (0 : ℝ)..p.wavePeriod, p.upperVelocity q s t i =
      if i = 0 then -p.c₀ else 0 := by
  have hT : p.wavePeriod ≠ 0 := div_ne_zero (ne_of_gt p.wavelength_pos) p.hc
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) p.wavePeriod,
      HasDerivAt (fun t' ↦ p.upperMap q 0 s t' i) (p.upperVelocity q s t i) t :=
    fun t _ ↦ p.hasDerivAt_upperMap_t q 0 s t i
  have hint : IntervalIntegrable (fun t ↦ p.upperVelocity q s t i)
      MeasureTheory.volume 0 p.wavePeriod :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (p.hasDerivAt_upperVelocity_t q s t i).continuousAt).intervalIntegrable 0 p.wavePeriod
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hp : p.phase q p.wavePeriod = p.phase q 0 - 2 * Real.pi := by
    simpa using p.phase_sub_wavePeriod q 0
  fin_cases i
  · change p.wavePeriod⁻¹ * (p.upperMap q 0 s p.wavePeriod 0 - p.upperMap q 0 s 0 0) =
      if (0 : Fin 3) = 0 then -p.c₀ else 0
    simp only [upperMap_zero, hp, Real.sin_sub_two_pi, mul_zero, sub_zero, ↓reduceIte]
    have h1 : q - p.b * Real.exp (-p.m * s) * Real.sin (p.phase q 0) - p.c₀ * p.wavePeriod -
        (q - p.b * Real.exp (-p.m * s) * Real.sin (p.phase q 0)) =
        -p.c₀ * p.wavePeriod := by ring
    rw [h1]
    calc p.wavePeriod⁻¹ * (-p.c₀ * p.wavePeriod)
        = (p.wavePeriod⁻¹ * p.wavePeriod) * (-p.c₀) := by ring
      _ = -p.c₀ := by rw [inv_mul_cancel₀ hT, one_mul]
  · simp [hp]
  · simp [hp]

end HaloclineWaveParams
end Papers.arxiv_2509_21378
