module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vienna B. Rossmanith, "A Modified BGK
   Collision Operator for Exact Conservation in Numerical Solutions of Boltzmann-BGK",
   arXiv:2511.20664, https://arxiv.org/abs/2511.20664v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Int.ModEq

/-!
# Phase-Space Mesh, Discrete Macroscopic Moments, and Third-Order Lax–Wendroff Transport

This module formalizes the phase-space discretization, discrete fluid moments, and third-order
Lax–Wendroff transport sub-step of Section 3 of Rossmanith,
*A Modified BGK Collision Operator for Exact Conservation in Numerical Solutions of Boltzmann-BGK*
(`arXiv:2511.20664`):

1. **Uniform phase-space mesh (`PhaseSpaceMesh`)**: spatial domain $[x_{\mathrm{low}},
   x_{\mathrm{high}}]$ with $N_x$ cells of width $\Delta x = (x_{\mathrm{high}} -
   x_{\mathrm{low}}) / N_x$ and centers $x_i = x_{\mathrm{low}} + (i - 1/2)\Delta x$, and
   truncated velocity domain $[v_{\mathrm{low}}, v_{\mathrm{high}}]$ with $N_v$ cells of width
   $\Delta v = (v_{\mathrm{high}} - v_{\mathrm{low}}) / N_v$, centers
   $v_j = v_{\mathrm{low}} + (j - 1/2)\Delta v$, and maximum speed
   $v_{\max} = \max(|v_{\mathrm{low}}|, |v_{\mathrm{high}}|)$.
2. **Discrete moments (`\eqref{eqn:discrete_moments}`)**: Riemann-sum mass density $\rho_i$,
   momentum $m_i$, energy $\mathcal{E}_i$, fluid velocity $u_i = m_i / \rho_i$, and temperature
   $T_i = \mathcal{E}_i / \rho_i - u_i^2$, with discrete variance representation and strict
   temperature positivity on multi-velocity positive distributions.
3. **Third-order Lax–Wendroff transport (`\eqref{eqn:transport1}`–`\eqref{eqn:transport2}`)**:
   upwind-biased four-point stencils for $\nu_j < 0$ and $\nu_j > 0$, exact polynomial advection
   for all polynomials of degree $\le 3$, and exact conservation of every velocity slice and of
   total mass, momentum, and energy under periodic spatial boundary conditions.

## Main declarations

* `Papers.arxiv_2511_20664.PhaseSpaceMesh`: uniform 1D1V rectangular phase-space grid parameters.
* `Papers.arxiv_2511_20664.PhaseSpaceMesh.dx`,
  `Papers.arxiv_2511_20664.PhaseSpaceMesh.dv`,
  `Papers.arxiv_2511_20664.PhaseSpaceMesh.vMax`,
  `Papers.arxiv_2511_20664.PhaseSpaceMesh.xCenter`,
  `Papers.arxiv_2511_20664.PhaseSpaceMesh.vCenter`,
  `Papers.arxiv_2511_20664.PhaseSpaceMesh.courant`: grid spacings, cell centers, and Courant
  numbers $\nu_j = v_j \Delta t / \Delta x$.
* `Papers.arxiv_2511_20664.discreteMass`, `Papers.arxiv_2511_20664.discreteMomentum`,
  `Papers.arxiv_2511_20664.discreteEnergy`, `Papers.arxiv_2511_20664.discreteVelocity`,
  `Papers.arxiv_2511_20664.discreteTemperature`,
  `Papers.arxiv_2511_20664.discreteTemperature_eq_variance`,
  `Papers.arxiv_2511_20664.discreteTemperature_pos`: cellwise discrete moments and variance
  positivity.
* `Papers.arxiv_2511_20664.totalMass`, `Papers.arxiv_2511_20664.totalMomentum`,
  `Papers.arxiv_2511_20664.totalEnergy`, `Papers.arxiv_2511_20664.rawMassSum`,
  `Papers.arxiv_2511_20664.rawMomentumSum`, `Papers.arxiv_2511_20664.rawEnergySum`: global
  conserved quantities across the spatial mesh.
* `Papers.arxiv_2511_20664.periodicShift`,
  `Papers.arxiv_2511_20664.periodicShift_boundary_cases`,
  `Papers.arxiv_2511_20664.transportNegStencil`,
  `Papers.arxiv_2511_20664.transportPosStencil`, `Papers.arxiv_2511_20664.transportStep`:
  periodic index wrapping and third-order Lax–Wendroff transport operators.
* `Papers.arxiv_2511_20664.transportNegStencil_exact_poly`,
  `Papers.arxiv_2511_20664.transportPosStencil_exact_poly`: exact advection of polynomials of
  degree $\le 3$.
* `Papers.arxiv_2511_20664.transportStep_conserves_slice`,
  `Papers.arxiv_2511_20664.transportStep_conserves_totalMass`,
  `Papers.arxiv_2511_20664.transportStep_conserves_totalMomentum`,
  `Papers.arxiv_2511_20664.transportStep_conserves_totalEnergy`: exact conservation of mass,
  momentum, and energy by the periodic transport sub-step.

## Source correspondence

* `sec3_numerical.tex`:
  * Grid definitions `(10)–(17)`: `PhaseSpaceMesh`, `PhaseSpaceMesh.dx`, `PhaseSpaceMesh.dv`,
    `PhaseSpaceMesh.xCenter`, `PhaseSpaceMesh.vCenter`.
  * Transport sub-step `\label{eqn:transport1}`, `\label{eqn:transport2}`: `transportNegStencil`,
    `transportPosStencil`, `transportStep`, `transportNegStencil_exact_poly`,
    `transportPosStencil_exact_poly`.
  * Discrete moments `\label{eqn:discrete_moments}`: `discreteMass`, `discreteMomentum`,
    `discreteEnergy`, `discreteVelocity`, `discreteTemperature`.
* `sec4_modified.tex`: `PhaseSpaceMesh.vMax`.
* `sec5_results.tex` `(37)–(40)`: `periodicShift`, `periodicShift_boundary_cases`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_20664

open Finset Polynomial

/-! ### Uniform 1D1V Phase-Space Mesh -/

/-- Uniform rectangular phase-space mesh on $[x_{\mathrm{low}}, x_{\mathrm{high}}] \times
[v_{\mathrm{low}}, v_{\mathrm{high}}]$ with $N_x \times N_v$ cells. -/
@[ext]
structure PhaseSpaceMesh where
  /-- Number of spatial grid cells $N_x$. -/
  nx : ℕ
  /-- Number of velocity grid cells $N_v$. -/
  nv : ℕ
  /-- Left spatial domain endpoint $x_{\mathrm{low}} = a$. -/
  xLow : ℝ
  /-- Right spatial domain endpoint $x_{\mathrm{high}} = b$. -/
  xHigh : ℝ
  /-- Minimum discrete velocity bound $v_{\mathrm{low}} = v_{\min}$. -/
  vLow : ℝ
  /-- Maximum discrete velocity bound $v_{\mathrm{high}} = v_{\max}$. -/
  vHigh : ℝ

namespace PhaseSpaceMesh

/-- Spatial grid spacing $\Delta x = (x_{\mathrm{high}} - x_{\mathrm{low}}) / N_x$. -/
noncomputable def dx (mesh : PhaseSpaceMesh) : ℝ :=
  (mesh.xHigh - mesh.xLow) / (mesh.nx : ℝ)

/-- Definitional unfolding of `PhaseSpaceMesh.dx`. -/
lemma dx_def (mesh : PhaseSpaceMesh) :
    mesh.dx = (mesh.xHigh - mesh.xLow) / (mesh.nx : ℝ) := rfl

/-- Velocity grid spacing $\Delta v = (v_{\mathrm{high}} - v_{\mathrm{low}}) / N_v$. -/
noncomputable def dv (mesh : PhaseSpaceMesh) : ℝ :=
  (mesh.vHigh - mesh.vLow) / (mesh.nv : ℝ)

/-- Definitional unfolding of `PhaseSpaceMesh.dv`. -/
lemma dv_def (mesh : PhaseSpaceMesh) :
    mesh.dv = (mesh.vHigh - mesh.vLow) / (mesh.nv : ℝ) := rfl

/-- Maximum particle speed $v_{\max} = \max(|v_{\mathrm{low}}|, |v_{\mathrm{high}}|)$. -/
noncomputable def vMax (mesh : PhaseSpaceMesh) : ℝ :=
  max |mesh.vLow| |mesh.vHigh|

/-- Definitional unfolding of `PhaseSpaceMesh.vMax`. -/
lemma vMax_def (mesh : PhaseSpaceMesh) :
    mesh.vMax = max |mesh.vLow| |mesh.vHigh| := rfl

/-- Spatial cell center $x_i = x_{\mathrm{low}} + (i + 1/2)\Delta x$ for 0-based
`i : Fin mesh.nx` (corresponding to $x_{\mathrm{low}} + (i_{\mathrm{1\text{-}based}} - 1/2)\Delta x$
for $i_{\mathrm{1\text{-}based}} = i + 1 \in \{1, \dots, N_x\}$). -/
noncomputable def xCenter (mesh : PhaseSpaceMesh) (i : Fin mesh.nx) : ℝ :=
  mesh.xLow + ((i : ℝ) + 1 / 2) * mesh.dx

/-- Definitional unfolding of `PhaseSpaceMesh.xCenter`. -/
lemma xCenter_def (mesh : PhaseSpaceMesh) (i : Fin mesh.nx) :
    mesh.xCenter i = mesh.xLow + ((i : ℝ) + 1 / 2) * mesh.dx := rfl

/-- Velocity cell center $v_j = v_{\mathrm{low}} + (j + 1/2)\Delta v$ for 0-based
`j : Fin mesh.nv` (corresponding to $v_{\mathrm{low}} + (j_{\mathrm{1\text{-}based}} - 1/2)\Delta v$
for $j_{\mathrm{1\text{-}based}} = j + 1 \in \{1, \dots, N_v\}$). -/
noncomputable def vCenter (mesh : PhaseSpaceMesh) (j : Fin mesh.nv) : ℝ :=
  mesh.vLow + ((j : ℝ) + 1 / 2) * mesh.dv

/-- Definitional unfolding of `PhaseSpaceMesh.vCenter`. -/
lemma vCenter_def (mesh : PhaseSpaceMesh) (j : Fin mesh.nv) :
    mesh.vCenter j = mesh.vLow + ((j : ℝ) + 1 / 2) * mesh.dv := rfl

/-- Signed cell Courant number $\nu_j = v_j \Delta t / \Delta x$ (`\eqref{eqn:transport1}`). -/
noncomputable def courant (mesh : PhaseSpaceMesh) (dt : ℝ) (j : Fin mesh.nv) : ℝ :=
  mesh.vCenter j * dt / mesh.dx

/-- Definitional unfolding of `PhaseSpaceMesh.courant`. -/
lemma courant_def (mesh : PhaseSpaceMesh) (dt : ℝ) (j : Fin mesh.nv) :
    mesh.courant dt j = mesh.vCenter j * dt / mesh.dx := rfl

/-- Spatial spacing $\Delta x > 0$ when $0 < N_x$ and $x_{\mathrm{low}} < x_{\mathrm{high}}$. -/
theorem dx_pos {mesh : PhaseSpaceMesh} (hnx : 0 < mesh.nx) (hx : mesh.xLow < mesh.xHigh) :
    0 < mesh.dx := by
  rw [dx_def]
  exact div_pos (sub_pos.mpr hx) (Nat.cast_pos.mpr hnx)

/-- Velocity spacing $\Delta v > 0$ when $0 < N_v$ and $v_{\mathrm{low}} < v_{\mathrm{high}}$. -/
theorem dv_pos {mesh : PhaseSpaceMesh} (hnv : 0 < mesh.nv) (hv : mesh.vLow < mesh.vHigh) :
    0 < mesh.dv := by
  rw [dv_def]
  exact div_pos (sub_pos.mpr hv) (Nat.cast_pos.mpr hnv)

/-- Every spatial cell center lies strictly inside $(x_{\mathrm{low}}, x_{\mathrm{high}})$. -/
theorem xCenter_mem_Ioo {mesh : PhaseSpaceMesh} (hx : mesh.xLow < mesh.xHigh)
    (i : Fin mesh.nx) :
    mesh.xCenter i ∈ Set.Ioo mesh.xLow mesh.xHigh := by
  have hnx : 0 < mesh.nx := Fin.pos i
  have hdx : 0 < mesh.dx := dx_pos hnx hx
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.1
  have hi_lt : (i : ℝ) + 1 ≤ (mesh.nx : ℝ) := by exact_mod_cast i.isLt
  rw [Set.mem_Ioo, xCenter_def]
  refine ⟨by linarith [mul_pos (by linarith : (0 : ℝ) < (i : ℝ) + 1 / 2) hdx], ?_⟩
  have hlt : ((i : ℝ) + 1 / 2) * mesh.dx < (mesh.nx : ℝ) * mesh.dx :=
    mul_lt_mul_of_pos_right (by linarith) hdx
  have hnx_ne : (mesh.nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnx.ne'
  have hprod : (mesh.nx : ℝ) * mesh.dx = mesh.xHigh - mesh.xLow := by
    rw [dx_def, mul_div_cancel₀ _ hnx_ne]
  linarith

/-- Every velocity cell center lies strictly inside $(v_{\mathrm{low}}, v_{\mathrm{high}})$. -/
theorem vCenter_mem_Ioo {mesh : PhaseSpaceMesh} (hv : mesh.vLow < mesh.vHigh)
    (j : Fin mesh.nv) :
    mesh.vCenter j ∈ Set.Ioo mesh.vLow mesh.vHigh := by
  have hnv : 0 < mesh.nv := Fin.pos j
  have hdv : 0 < mesh.dv := dv_pos hnv hv
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.1
  have hj_lt : (j : ℝ) + 1 ≤ (mesh.nv : ℝ) := by exact_mod_cast j.isLt
  rw [Set.mem_Ioo, vCenter_def]
  refine ⟨by linarith [mul_pos (by linarith : (0 : ℝ) < (j : ℝ) + 1 / 2) hdv], ?_⟩
  have hlt : ((j : ℝ) + 1 / 2) * mesh.dv < (mesh.nv : ℝ) * mesh.dv :=
    mul_lt_mul_of_pos_right (by linarith) hdv
  have hnv_ne : (mesh.nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnv.ne'
  have hprod : (mesh.nv : ℝ) * mesh.dv = mesh.vHigh - mesh.vLow := by
    rw [dv_def, mul_div_cancel₀ _ hnv_ne]
  linarith

/-- Velocity cell centers are strictly increasing in $j$ whenever
$v_{\mathrm{low}} < v_{\mathrm{high}}$. -/
theorem strictMono_vCenter {mesh : PhaseSpaceMesh} (hv : mesh.vLow < mesh.vHigh) :
    StrictMono mesh.vCenter := by
  intro j₁ j₂ hj
  have hdv : 0 < mesh.dv := dv_pos (Fin.pos j₁) hv
  rw [vCenter_def, vCenter_def]
  have hj' : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.mpr hj
  nlinarith

/-- Velocity cell centers are injective whenever $v_{\mathrm{low}} < v_{\mathrm{high}}$. -/
theorem vCenter_injective {mesh : PhaseSpaceMesh} (hv : mesh.vLow < mesh.vHigh) :
    Function.Injective mesh.vCenter :=
  (strictMono_vCenter hv).injective

/-- Every velocity cell center satisfies $|v_j| \le v_{\max}$ when
$v_{\mathrm{low}} < v_{\mathrm{high}}$. -/
theorem abs_vCenter_le_vMax {mesh : PhaseSpaceMesh} (hv : mesh.vLow < mesh.vHigh)
    (j : Fin mesh.nv) :
    |mesh.vCenter j| ≤ mesh.vMax := by
  have hmem := vCenter_mem_Ioo hv j
  rw [vMax_def, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -max |mesh.vLow| |mesh.vHigh| ≤ -|mesh.vLow| := neg_le_neg (le_max_left _ _)
    have h2 : -|mesh.vLow| ≤ mesh.vLow := neg_abs_le mesh.vLow
    linarith [hmem.1]
  · have h1 : mesh.vHigh ≤ |mesh.vHigh| := le_abs_self mesh.vHigh
    have h2 : |mesh.vHigh| ≤ max |mesh.vLow| |mesh.vHigh| := le_max_right _ _
    linarith [hmem.2]

end PhaseSpaceMesh

/-! ### Discrete Macroscopic Fluid Moments -/

section DiscreteMoments

/-- Cellwise discrete mass density $\rho_i = \Delta v \sum_{j=1}^{N_v} f_{ij}$
(`\eqref{eqn:discrete_moments}`). -/
noncomputable def discreteMass (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) : ℝ :=
  mesh.dv * ∑ j : Fin mesh.nv, f i j

/-- Definitional unfolding of `discreteMass`. -/
lemma discreteMass_def (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) :
    discreteMass mesh f i = mesh.dv * ∑ j : Fin mesh.nv, f i j := rfl

/-- Cellwise discrete momentum $m_i = \Delta v \sum_{j=1}^{N_v} v_j f_{ij}$
(`\eqref{eqn:discrete_moments}`). -/
noncomputable def discreteMomentum (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) : ℝ :=
  mesh.dv * ∑ j : Fin mesh.nv, mesh.vCenter j * f i j

/-- Definitional unfolding of `discreteMomentum`. -/
lemma discreteMomentum_def (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) :
    discreteMomentum mesh f i = mesh.dv * ∑ j : Fin mesh.nv, mesh.vCenter j * f i j := rfl

/-- Cellwise discrete kinetic energy $\mathcal{E}_i = \Delta v \sum_{j=1}^{N_v} v_j^2 f_{ij}$
(`\eqref{eqn:discrete_moments}`). -/
noncomputable def discreteEnergy (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) : ℝ :=
  mesh.dv * ∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * f i j

/-- Definitional unfolding of `discreteEnergy`. -/
lemma discreteEnergy_def (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) :
    discreteEnergy mesh f i = mesh.dv * ∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * f i j := rfl

/-- Cellwise discrete fluid velocity $u_i = m_i / \rho_i$ (`\eqref{eqn:discrete_moments}`). -/
noncomputable def discreteVelocity (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) : ℝ :=
  discreteMomentum mesh f i / discreteMass mesh f i

/-- Definitional unfolding of `discreteVelocity`. -/
lemma discreteVelocity_def (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) :
    discreteVelocity mesh f i = discreteMomentum mesh f i / discreteMass mesh f i := rfl

/-- Cellwise discrete temperature $T_i = \mathcal{E}_i / \rho_i - u_i^2$
(`\eqref{eqn:discrete_moments}`). -/
noncomputable def discreteTemperature (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) : ℝ :=
  discreteEnergy mesh f i / discreteMass mesh f i - discreteVelocity mesh f i ^ 2

/-- Definitional unfolding of `discreteTemperature`. -/
lemma discreteTemperature_def (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) :
    discreteTemperature mesh f i =
      discreteEnergy mesh f i / discreteMass mesh f i - discreteVelocity mesh f i ^ 2 := rfl

/-- Discrete momentum identity $m_i = \rho_i u_i$ whenever $\rho_i \ne 0$. -/
theorem discreteMomentum_eq_mul {mesh : PhaseSpaceMesh}
    {f : Fin mesh.nx → Fin mesh.nv → ℝ} {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) :
    discreteMomentum mesh f i = discreteMass mesh f i * discreteVelocity mesh f i := by
  rw [discreteVelocity_def, mul_div_cancel₀ _ hρ]

/-- Discrete energy identity $\mathcal{E}_i = \rho_i (u_i^2 + T_i)$ whenever $\rho_i \ne 0$. -/
theorem discreteEnergy_eq_mul {mesh : PhaseSpaceMesh}
    {f : Fin mesh.nx → Fin mesh.nv → ℝ} {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) :
    discreteEnergy mesh f i =
      discreteMass mesh f i * (discreteVelocity mesh f i ^ 2 + discreteTemperature mesh f i) := by
  rw [discreteTemperature_def, add_sub_cancel, mul_div_cancel₀ _ hρ]

/-- Centered velocity variance representation of discrete temperature:
$T_i = \frac{\Delta v}{\rho_i} \sum_{j=1}^{N_v} (v_j - u_i)^2 f_{ij}$ whenever $\rho_i \ne 0$. -/
theorem discreteTemperature_eq_variance {mesh : PhaseSpaceMesh}
    {f : Fin mesh.nx → Fin mesh.nv → ℝ} {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) :
    discreteTemperature mesh f i =
      (mesh.dv / discreteMass mesh f i) *
        ∑ j : Fin mesh.nv, (mesh.vCenter j - discreteVelocity mesh f i) ^ 2 * f i j := by
  set u := discreteVelocity mesh f i
  have hsum :
      (∑ j : Fin mesh.nv, (mesh.vCenter j - u) ^ 2 * f i j) =
        (∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * f i j) -
          2 * u * (∑ j : Fin mesh.nv, mesh.vCenter j * f i j) +
          u ^ 2 * (∑ j : Fin mesh.nv, f i j) := by
    have hpt :
        ∀ j : Fin mesh.nv,
          (mesh.vCenter j - u) ^ 2 * f i j =
            mesh.vCenter j ^ 2 * f i j - 2 * u * (mesh.vCenter j * f i j) + u ^ 2 * f i j := by
      intro j
      ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hsum, mul_add, mul_sub]
  have hE :
      (mesh.dv / discreteMass mesh f i) * ∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * f i j =
        discreteEnergy mesh f i / discreteMass mesh f i := by
    rw [discreteEnergy_def]
    ring
  have hm :
      (mesh.dv / discreteMass mesh f i) * (2 * u * ∑ j : Fin mesh.nv, mesh.vCenter j * f i j) =
        2 * u * (discreteMomentum mesh f i / discreteMass mesh f i) := by
    rw [discreteMomentum_def]
    ring
  have hr :
      (mesh.dv / discreteMass mesh f i) * (u ^ 2 * ∑ j : Fin mesh.nv, f i j) =
        u ^ 2 * (discreteMass mesh f i / discreteMass mesh f i) := by
    rw [discreteMass_def]
    ring
  rw [hE, hm, hr, ← discreteVelocity_def, div_self hρ, mul_one, discreteTemperature_def]
  ring

/-- Nonnegativity of discrete temperature $T_i \ge 0$ when $\Delta v > 0$, $f_{ij} \ge 0$, and
$\rho_i > 0$. -/
theorem discreteTemperature_nonneg {mesh : PhaseSpaceMesh}
    {f : Fin mesh.nx → Fin mesh.nv → ℝ} {i : Fin mesh.nx}
    (hdv : 0 < mesh.dv) (hf : ∀ j, 0 ≤ f i j) (hρ : 0 < discreteMass mesh f i) :
    0 ≤ discreteTemperature mesh f i := by
  rw [discreteTemperature_eq_variance hρ.ne']
  refine mul_nonneg (div_pos hdv hρ).le ?_
  exact sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hf j)

/-- Strict positivity $T_i > 0$ when $\Delta v > 0$, $v_{\mathrm{low}} < v_{\mathrm{high}}$,
$f_{ij} \ge 0$, $\rho_i > 0$, and at least two velocity cells carry strictly positive weight. -/
theorem discreteTemperature_pos {mesh : PhaseSpaceMesh}
    {f : Fin mesh.nx → Fin mesh.nv → ℝ} {i : Fin mesh.nx}
    (hdv : 0 < mesh.dv) (hv : mesh.vLow < mesh.vHigh)
    (hf : ∀ j, 0 ≤ f i j) (hρ : 0 < discreteMass mesh f i)
    {j₁ j₂ : Fin mesh.nv} (hj : j₁ ≠ j₂) (hf₁ : 0 < f i j₁) (hf₂ : 0 < f i j₂) :
    0 < discreteTemperature mesh f i := by
  rw [discreteTemperature_eq_variance hρ.ne']
  refine mul_pos (div_pos hdv hρ) ?_
  set g : Fin mesh.nv → ℝ := fun j ↦ (mesh.vCenter j - discreteVelocity mesh f i) ^ 2 * f i j
  have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦ mul_nonneg (sq_nonneg _) (hf j)
  have hle : g j₁ + g j₂ ≤ ∑ j : Fin mesh.nv, g j :=
    add_le_sum (fun j _ ↦ hg_nonneg j) (mem_univ j₁) (mem_univ j₂) hj
  have hv_ne : mesh.vCenter j₁ ≠ mesh.vCenter j₂ :=
    (PhaseSpaceMesh.vCenter_injective hv).ne hj
  have hpos_pair : 0 < g j₁ + g j₂ := by
    by_cases hzero : mesh.vCenter j₁ - discreteVelocity mesh f i = 0
    · have hne2 : mesh.vCenter j₂ - discreteVelocity mesh f i ≠ 0 := by
        intro h2
        exact hv_ne (by linarith)
      have hg1 : 0 ≤ g j₁ := hg_nonneg j₁
      have hg2 : 0 < g j₂ := mul_pos (sq_pos_of_ne_zero hne2) hf₂
      linarith
    · have hg1 : 0 < g j₁ := mul_pos (sq_pos_of_ne_zero hzero) hf₁
      have hg2 : 0 ≤ g j₂ := hg_nonneg j₂
      linarith
  exact lt_of_lt_of_le hpos_pair hle

/-- Total discrete mass $\sum_{i=1}^{N_x} \rho_i$ across the spatial mesh. -/
noncomputable def totalMass (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) : ℝ :=
  ∑ i : Fin mesh.nx, discreteMass mesh f i

/-- Definitional unfolding of `totalMass`. -/
lemma totalMass_def (mesh : PhaseSpaceMesh) (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    totalMass mesh f = ∑ i : Fin mesh.nx, discreteMass mesh f i := rfl

/-- Total discrete momentum $\sum_{i=1}^{N_x} m_i$ across the spatial mesh. -/
noncomputable def totalMomentum (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) : ℝ :=
  ∑ i : Fin mesh.nx, discreteMomentum mesh f i

/-- Definitional unfolding of `totalMomentum`. -/
lemma totalMomentum_def (mesh : PhaseSpaceMesh) (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    totalMomentum mesh f = ∑ i : Fin mesh.nx, discreteMomentum mesh f i := rfl

/-- Total discrete kinetic energy $\sum_{i=1}^{N_x} \mathcal{E}_i$ across the spatial mesh. -/
noncomputable def totalEnergy (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) : ℝ :=
  ∑ i : Fin mesh.nx, discreteEnergy mesh f i

/-- Definitional unfolding of `totalEnergy`. -/
lemma totalEnergy_def (mesh : PhaseSpaceMesh) (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    totalEnergy mesh f = ∑ i : Fin mesh.nx, discreteEnergy mesh f i := rfl

/-- Unweighted phase-space mass sum $\sum_{i=1}^{N_x} \sum_{j=1}^{N_v} f_{ij}$
(Section 5 relative mass change denominator). -/
def rawMassSum (mesh : PhaseSpaceMesh) (f : Fin mesh.nx → Fin mesh.nv → ℝ) : ℝ :=
  ∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv, f i j

/-- Definitional unfolding of `rawMassSum`. -/
lemma rawMassSum_def (mesh : PhaseSpaceMesh) (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    rawMassSum mesh f = ∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv, f i j := rfl

/-- Unweighted phase-space momentum sum $\sum_{i=1}^{N_x} \sum_{j=1}^{N_v} v_j f_{ij}$
(Section 5 relative momentum change denominator). -/
noncomputable def rawMomentumSum (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) : ℝ :=
  ∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv, mesh.vCenter j * f i j

/-- Definitional unfolding of `rawMomentumSum`. -/
lemma rawMomentumSum_def (mesh : PhaseSpaceMesh) (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    rawMomentumSum mesh f = ∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv, mesh.vCenter j * f i j := rfl

/-- Unweighted phase-space energy sum $\sum_{i=1}^{N_x} \sum_{j=1}^{N_v} v_j^2 f_{ij}$
(Section 5 relative energy change denominator). -/
noncomputable def rawEnergySum (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) : ℝ :=
  ∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * f i j

/-- Definitional unfolding of `rawEnergySum`. -/
lemma rawEnergySum_def (mesh : PhaseSpaceMesh) (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    rawEnergySum mesh f =
      ∑ i : Fin mesh.nx, ∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * f i j := rfl

/-- Relation `totalMass mesh f = mesh.dv * rawMassSum mesh f`. -/
theorem totalMass_eq_dv_mul_rawMassSum (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    totalMass mesh f = mesh.dv * rawMassSum mesh f := by
  simp only [totalMass_def, discreteMass_def, rawMassSum_def, mul_sum]

/-- Relation `totalMomentum mesh f = mesh.dv * rawMomentumSum mesh f`. -/
theorem totalMomentum_eq_dv_mul_rawMomentumSum (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    totalMomentum mesh f = mesh.dv * rawMomentumSum mesh f := by
  simp only [totalMomentum_def, discreteMomentum_def, rawMomentumSum_def, mul_sum]

/-- Relation `totalEnergy mesh f = mesh.dv * rawEnergySum mesh f`. -/
theorem totalEnergy_eq_dv_mul_rawEnergySum (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    totalEnergy mesh f = mesh.dv * rawEnergySum mesh f := by
  simp only [totalEnergy_def, discreteEnergy_def, rawEnergySum_def, mul_sum]

end DiscreteMoments

/-! ### Third-Order Lax–Wendroff Transport Sub-Step -/

section TransportSubStep

/-- Periodic index wrap on `Fin nx` by integer offset `s : ℤ`, implementing the periodic boundary
conditions `(-1) ↦ N_x - 1`, `0 ↦ N_x`, `N_x + 1 ↦ 1`, `N_x + 2 ↦ 2` (in 1-based indexing). -/
def periodicShift {nx : ℕ} (i : Fin nx) (s : ℤ) : Fin nx :=
  ⟨Int.natMod ((i : ℤ) + s) nx, Int.natMod_lt (Nat.cast_ne_zero.mpr (Fin.pos i).ne')⟩

/-- Definitional unfolding of `periodicShift`. -/
lemma periodicShift_def {nx : ℕ} (i : Fin nx) (s : ℤ) :
    periodicShift i s =
      ⟨Int.natMod ((i : ℤ) + s) nx, Int.natMod_lt (Nat.cast_ne_zero.mpr (Fin.pos i).ne')⟩ := rfl

/-- Composition law for periodic index shifts: shifting by `s₁` then `s₂` equals shifting by
`s₁ + s₂`. -/
theorem periodicShift_add {nx : ℕ} (i : Fin nx) (s₁ s₂ : ℤ) :
    periodicShift (periodicShift i s₁) s₂ = periodicShift i (s₁ + s₂) := by
  ext
  simp only [periodicShift_def, Int.natMod]
  have hnx : (0 : ℤ) < nx := Nat.cast_pos.mpr (Fin.pos i)
  have hmod : (((((i : ℤ) + s₁) % (nx : ℤ)).toNat : ℤ) + s₂) % (nx : ℤ) =
      ((i : ℤ) + (s₁ + s₂)) % (nx : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hnx.ne'), Int.add_emod, Int.emod_emod,
      ← Int.add_emod, add_assoc]
  rw [hmod]

/-- Zero shift leaves every index unchanged. -/
@[simp]
theorem periodicShift_zero {nx : ℕ} (i : Fin nx) :
    periodicShift i 0 = i := by
  ext
  simp only [periodicShift_def, add_zero, Int.natMod]
  have h0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i.1
  have hlt : (i : ℤ) < (nx : ℤ) := Int.ofNat_lt.mpr i.isLt
  rw [Int.emod_eq_of_lt h0 hlt, Int.toNat_natCast]

/-- Shifting periodically by a fixed offset `s : ℤ` is a bijection on `Fin nx`. -/
theorem periodicShift_bijective (nx : ℕ) (s : ℤ) :
    Function.Bijective (fun i : Fin nx ↦ periodicShift i s) := by
  refine ⟨fun i₁ i₂ h ↦ ?_, fun i ↦ ⟨periodicShift i (-s), ?_⟩⟩
  · have h' := congrArg (fun k ↦ periodicShift k (-s)) h
    simpa only [periodicShift_add, add_neg_cancel, periodicShift_zero] using h'
  · dsimp only
    rw [periodicShift_add, neg_add_cancel, periodicShift_zero]

/-- Summing any function over `Fin nx` is invariant under periodic index shifts. -/
theorem sum_periodicShift {nx : ℕ} (g : Fin nx → ℝ) (s : ℤ) :
    ∑ i : Fin nx, g (periodicShift i s) = ∑ i : Fin nx, g i :=
  Fintype.sum_bijective (fun i : Fin nx ↦ periodicShift i s) (periodicShift_bijective nx s)
    (fun i ↦ g (periodicShift i s)) g fun _ ↦ rfl

/-- Explicit periodic boundary index wrap cases corresponding to `(37)–(40)` in
`sec5_results.tex` (`(-1) ↦ N_x - 1`, `0 ↦ N_x`, `N_x + 1 ↦ 1`, `N_x + 2 ↦ 2` in 1-based
indexing) for `4 ≤ nx`. -/
theorem periodicShift_boundary_cases {nx : ℕ} (hnx : 4 ≤ nx) :
    periodicShift (⟨0, by omega⟩ : Fin nx) (-2) = ⟨nx - 2, by omega⟩ ∧
      periodicShift (⟨0, by omega⟩ : Fin nx) (-1) = ⟨nx - 1, by omega⟩ ∧
      periodicShift (⟨nx - 1, by omega⟩ : Fin nx) 1 = ⟨0, by omega⟩ ∧
      periodicShift (⟨nx - 1, by omega⟩ : Fin nx) 2 = ⟨1, by omega⟩ ∧
      periodicShift (⟨1, by omega⟩ : Fin nx) (-2) = ⟨nx - 1, by omega⟩ ∧
      periodicShift (⟨nx - 2, by omega⟩ : Fin nx) 2 = ⟨0, by omega⟩ := by
  have hadd : ∀ x : ℤ, (x + (nx : ℤ)) % (nx : ℤ) = x % (nx : ℤ) := by
    intro x
    rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
  have hsub : ∀ x : ℤ, (x - (nx : ℤ)) % (nx : ℤ) = x % (nx : ℤ) := by
    intro x
    rw [← hadd (x - (nx : ℤ)), sub_add_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Fin.ext <;> simp only [periodicShift_def, Int.natMod]
  · have h : ((0 : ℕ) : ℤ) + (-2) = ((nx - 2 : ℕ) : ℤ) - (nx : ℤ) := by omega
    rw [h, hsub, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · have h : ((0 : ℕ) : ℤ) + (-1) = ((nx - 1 : ℕ) : ℤ) - (nx : ℤ) := by omega
    rw [h, hsub, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · have h : ((nx - 1 : ℕ) : ℤ) + 1 = ((0 : ℕ) : ℤ) + (nx : ℤ) := by omega
    rw [h, hadd, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · have h : ((nx - 1 : ℕ) : ℤ) + 2 = ((1 : ℕ) : ℤ) + (nx : ℤ) := by omega
    rw [h, hadd, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · have h : ((1 : ℕ) : ℤ) + (-2) = ((nx - 1 : ℕ) : ℤ) - (nx : ℤ) := by omega
    rw [h, hsub, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · have h : ((nx - 2 : ℕ) : ℤ) + 2 = ((0 : ℕ) : ℤ) + (nx : ℤ) := by omega
    rw [h, hadd, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- Third-order upwind-biased Lax–Wendroff transport stencil for $\nu < 0$
(`\eqref{eqn:transport1}`), acting on $(f_{i-1,j}, f_{ij}, f_{i+1,j}, f_{i+2,j})$:
$$f_{ij} = f^{\star}_{ij}
  - \frac{\nu}{6}(-2f^{\star}_{i-1} - 3f^{\star}_{i} + 6f^{\star}_{i+1} - f^{\star}_{i+2})
  + \frac{\nu^2}{2}(f^{\star}_{i-1} - 2f^{\star}_{i} + f^{\star}_{i+1})
  - \frac{\nu^3}{6}(-f^{\star}_{i-1} + 3f^{\star}_{i} - 3f^{\star}_{i+1} + f^{\star}_{i+2}).$$ -/
noncomputable def transportNegStencil (ν fM1 f0 fP1 fP2 : ℝ) : ℝ :=
  f0 - (ν / 6) * (-2 * fM1 - 3 * f0 + 6 * fP1 - fP2) +
    (ν ^ 2 / 2) * (fM1 - 2 * f0 + fP1) -
    (ν ^ 3 / 6) * (-fM1 + 3 * f0 - 3 * fP1 + fP2)

/-- Definitional unfolding of `transportNegStencil`. -/
lemma transportNegStencil_def (ν fM1 f0 fP1 fP2 : ℝ) :
    transportNegStencil ν fM1 f0 fP1 fP2 =
      f0 - (ν / 6) * (-2 * fM1 - 3 * f0 + 6 * fP1 - fP2) +
        (ν ^ 2 / 2) * (fM1 - 2 * f0 + fP1) -
        (ν ^ 3 / 6) * (-fM1 + 3 * f0 - 3 * fP1 + fP2) := rfl

/-- Third-order upwind-biased Lax–Wendroff transport stencil for $\nu > 0$
(`\eqref{eqn:transport2}`), acting on $(f_{i-2,j}, f_{i-1,j}, f_{ij}, f_{i+1,j})$:
$$f_{ij} = f^{\star}_{ij}
  - \frac{\nu}{6}(f^{\star}_{i-2} - 6f^{\star}_{i-1} + 3f^{\star}_{i} + 2f^{\star}_{i+1})
  + \frac{\nu^2}{2}(f^{\star}_{i-1} - 2f^{\star}_{i} + f^{\star}_{i+1})
  - \frac{\nu^3}{6}(-f^{\star}_{i-2} + 3f^{\star}_{i-1} - 3f^{\star}_{i} + f^{\star}_{i+1}).$$ -/
noncomputable def transportPosStencil (ν fM2 fM1 f0 fP1 : ℝ) : ℝ :=
  f0 - (ν / 6) * (fM2 - 6 * fM1 + 3 * f0 + 2 * fP1) +
    (ν ^ 2 / 2) * (fM1 - 2 * f0 + fP1) -
    (ν ^ 3 / 6) * (-fM2 + 3 * fM1 - 3 * f0 + fP1)

/-- Definitional unfolding of `transportPosStencil`. -/
lemma transportPosStencil_def (ν fM2 fM1 f0 fP1 : ℝ) :
    transportPosStencil ν fM2 fM1 f0 fP1 =
      f0 - (ν / 6) * (fM2 - 6 * fM1 + 3 * f0 + 2 * fP1) +
        (ν ^ 2 / 2) * (fM1 - 2 * f0 + fP1) -
        (ν ^ 3 / 6) * (-fM2 + 3 * fM1 - 3 * f0 + fP1) := rfl

/-- Both transport stencils reduce to $f_0$ at zero Courant number $\nu = 0$. -/
@[simp]
theorem transportNegStencil_zero (fM1 f0 fP1 fP2 : ℝ) :
    transportNegStencil 0 fM1 f0 fP1 fP2 = f0 := by
  rw [transportNegStencil_def]
  ring

/-- Both transport stencils reduce to $f_0$ at zero Courant number $\nu = 0$. -/
@[simp]
theorem transportPosStencil_zero (fM2 fM1 f0 fP1 : ℝ) :
    transportPosStencil 0 fM2 fM1 f0 fP1 = f0 := by
  rw [transportPosStencil_def]
  ring

/-- Linear combination expansion of `transportNegStencil` whose weights sum to `1`. -/
theorem transportNegStencil_linear (ν fM1 f0 fP1 fP2 : ℝ) :
    transportNegStencil ν fM1 f0 fP1 fP2 =
      (ν / 3 + ν ^ 2 / 2 + ν ^ 3 / 6) * fM1 +
        (1 + ν / 2 - ν ^ 2 - ν ^ 3 / 2) * f0 +
        (-ν + ν ^ 2 / 2 + ν ^ 3 / 2) * fP1 +
        (ν / 6 - ν ^ 3 / 6) * fP2 := by
  rw [transportNegStencil_def]
  ring

/-- Linear combination expansion of `transportPosStencil` whose weights sum to `1`. -/
theorem transportPosStencil_linear (ν fM2 fM1 f0 fP1 : ℝ) :
    transportPosStencil ν fM2 fM1 f0 fP1 =
      (-ν / 6 + ν ^ 3 / 6) * fM2 +
        (ν + ν ^ 2 / 2 - ν ^ 3 / 2) * fM1 +
        (1 - ν / 2 - ν ^ 2 + ν ^ 3 / 2) * f0 +
        (-ν / 3 + ν ^ 2 / 2 - ν ^ 3 / 6) * fP1 := by
  rw [transportPosStencil_def]
  ring

private lemma poly_eq_cubic_of_natDegree_le_three (P : ℝ[X]) (hdeg : P.natDegree ≤ 3) :
    P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 +
      C (P.coeff 3) * X ^ 3 := by
  ext k
  rcases k with _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp
  · have h0 : P.coeff (k + 4) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
    simp [h0]

/-- **Third-order polynomial exactness (`\eqref{eqn:transport1}`)**: for any polynomial
$P \in \mathbb{R}[X]$ of degree at most $3$, the $\nu < 0$ Lax–Wendroff stencil on nodal values
$(P(x_0 - \Delta x), P(x_0), P(x_0 + \Delta x), P(x_0 + 2\Delta x))$ equals the exact shifted
value $P(x_0 - \nu \Delta x)$ identically. -/
theorem transportNegStencil_exact_poly (P : ℝ[X]) (hdeg : P.natDegree ≤ 3) (x₀ dx ν : ℝ) :
    transportNegStencil ν
      (P.eval (x₀ - dx)) (P.eval x₀) (P.eval (x₀ + dx)) (P.eval (x₀ + 2 * dx)) =
      P.eval (x₀ - ν * dx) := by
  conv_lhs => rw [poly_eq_cubic_of_natDegree_le_three P hdeg]
  conv_rhs => rw [poly_eq_cubic_of_natDegree_le_three P hdeg]
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow, transportNegStencil_def]
  ring

/-- **Third-order polynomial exactness (`\eqref{eqn:transport2}`)**: for any polynomial
$P \in \mathbb{R}[X]$ of degree at most $3$, the $\nu > 0$ Lax–Wendroff stencil on nodal values
$(P(x_0 - 2\Delta x), P(x_0 - \Delta x), P(x_0), P(x_0 + \Delta x))$ equals the exact shifted
value $P(x_0 - \nu \Delta x)$ identically. -/
theorem transportPosStencil_exact_poly (P : ℝ[X]) (hdeg : P.natDegree ≤ 3) (x₀ dx ν : ℝ) :
    transportPosStencil ν
      (P.eval (x₀ - 2 * dx)) (P.eval (x₀ - dx)) (P.eval x₀) (P.eval (x₀ + dx)) =
      P.eval (x₀ - ν * dx) := by
  conv_lhs => rw [poly_eq_cubic_of_natDegree_le_three P hdeg]
  conv_rhs => rw [poly_eq_cubic_of_natDegree_le_three P hdeg]
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow, transportPosStencil_def]
  ring

/-- Full periodic third-order Lax–Wendroff transport step over time $\Delta t$, dispatching to
`transportNegStencil` when $\nu_j < 0$ (`\eqref{eqn:transport1}`) and `transportPosStencil` when
$\nu_j \ge 0$ (`\eqref{eqn:transport2}`, agreeing with $f_{ij}$ at $\nu_j = 0$). -/
noncomputable def transportStep (mesh : PhaseSpaceMesh) (dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) : Fin mesh.nx → Fin mesh.nv → ℝ :=
  fun i j ↦
    if mesh.courant dt j < 0 then
      transportNegStencil (mesh.courant dt j)
        (f (periodicShift i (-1)) j) (f i j)
        (f (periodicShift i 1) j) (f (periodicShift i 2) j)
    else
      transportPosStencil (mesh.courant dt j)
        (f (periodicShift i (-2)) j) (f (periodicShift i (-1)) j)
        (f i j) (f (periodicShift i 1) j)

/-- Definitional unfolding of `transportStep`. -/
lemma transportStep_def (mesh : PhaseSpaceMesh) (dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    transportStep mesh dt f = fun i j ↦
      if mesh.courant dt j < 0 then
        transportNegStencil (mesh.courant dt j)
          (f (periodicShift i (-1)) j) (f i j)
          (f (periodicShift i 1) j) (f (periodicShift i 2) j)
      else
        transportPosStencil (mesh.courant dt j)
          (f (periodicShift i (-2)) j) (f (periodicShift i (-1)) j)
          (f i j) (f (periodicShift i 1) j) := rfl

/-- **Exact velocity-slice conservation of the periodic transport sub-step**: for every velocity
index $j$, $\sum_{i=1}^{N_x} f^{\mathrm{new}}_{ij} = \sum_{i=1}^{N_x} f_{ij}$. -/
theorem transportStep_conserves_slice (mesh : PhaseSpaceMesh) (dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (j : Fin mesh.nv) :
    ∑ i : Fin mesh.nx, transportStep mesh dt f i j = ∑ i : Fin mesh.nx, f i j := by
  have hsM2 : ∑ i : Fin mesh.nx, f (periodicShift i (-2)) j = ∑ i : Fin mesh.nx, f i j :=
    sum_periodicShift (fun i ↦ f i j) (-2)
  have hsM1 : ∑ i : Fin mesh.nx, f (periodicShift i (-1)) j = ∑ i : Fin mesh.nx, f i j :=
    sum_periodicShift (fun i ↦ f i j) (-1)
  have hsP1 : ∑ i : Fin mesh.nx, f (periodicShift i 1) j = ∑ i : Fin mesh.nx, f i j :=
    sum_periodicShift (fun i ↦ f i j) 1
  have hsP2 : ∑ i : Fin mesh.nx, f (periodicShift i 2) j = ∑ i : Fin mesh.nx, f i j :=
    sum_periodicShift (fun i ↦ f i j) 2
  by_cases hν : mesh.courant dt j < 0
  · simp only [transportStep_def, hν, ↓reduceIte,
      transportNegStencil_linear, sum_add_distrib, ← mul_sum, hsM1, hsP1, hsP2]
    ring
  · simp only [transportStep_def, hν, ↓reduceIte,
      transportPosStencil_linear, sum_add_distrib, ← mul_sum, hsM2, hsM1, hsP1]
    ring

/-- **Exact total mass conservation of the periodic transport sub-step**. -/
theorem transportStep_conserves_totalMass (mesh : PhaseSpaceMesh) (dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    totalMass mesh (transportStep mesh dt f) = totalMass mesh f := by
  simp only [totalMass_def, discreteMass_def, mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun i j ↦ mesh.dv * f i j)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sum, ← mul_sum, transportStep_conserves_slice]

/-- **Exact total momentum conservation of the periodic transport sub-step**. -/
theorem transportStep_conserves_totalMomentum (mesh : PhaseSpaceMesh) (dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    totalMomentum mesh (transportStep mesh dt f) = totalMomentum mesh f := by
  simp only [totalMomentum_def, discreteMomentum_def, mul_sum]
  rw [sum_comm,
    sum_comm (s := univ) (t := univ) (f := fun i j ↦ mesh.dv * (mesh.vCenter j * f i j))]
  refine sum_congr rfl fun j _ ↦ ?_
  simp_rw [← mul_assoc, ← mul_sum, transportStep_conserves_slice]

/-- **Exact total kinetic energy conservation of the periodic transport sub-step**. -/
theorem transportStep_conserves_totalEnergy (mesh : PhaseSpaceMesh) (dt : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    totalEnergy mesh (transportStep mesh dt f) = totalEnergy mesh f := by
  simp only [totalEnergy_def, discreteEnergy_def, mul_sum]
  rw [sum_comm,
    sum_comm (s := univ) (t := univ) (f := fun i j ↦ mesh.dv * (mesh.vCenter j ^ 2 * f i j))]
  refine sum_congr rfl fun j _ ↦ ?_
  simp_rw [← mul_assoc, ← mul_sum, transportStep_conserves_slice]

end TransportSubStep

end Papers.arxiv_2511_20664
