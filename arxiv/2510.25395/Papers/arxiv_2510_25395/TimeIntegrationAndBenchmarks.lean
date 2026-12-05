module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Nathaniel Morgan, Dmitri
   Kuzmin, Jacob Moore, "A structure-preserving Lagrangian discontinuous Galerkin method using
   flux and slope limiting", arXiv:2510.25395, https://arxiv.org/abs/2510.25395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SecondOrderSSP
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2510_25395.Discretization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SSP-RK2 Time Integration, Mesh Stabilization, and Numerical Benchmarks

Formalizes Section 7 and Section 8 of Joshua Vedral,
Nathaniel Morgan, Dmitri Kuzmin, and Jacob Moore, *A structure-preserving Lagrangian discontinuous
Galerkin method using flux and slope limiting* (`arXiv:2510.25395`, 2025):

- Two-stage second-order strong stability preserving Runge-Kutta (SSP-RK2) updates for the
  semi-discrete Lagrangian DG system (`dgEulerStage`, `dgSSPRK2Step`) and for the moving mesh
  nodal positions (`nodalPositionSSPRK2Step`).
- Convexity of the non-negative and strictly positive specific-volume cones (`specVolNonnegCone`,
  `specVolPosCone`), preservation of specific-volume positivity across `dgSSPRK2Step`
  (`dgSSPRK2Step_specVol_nonneg`, `dgSSPRK2Step_specVol_pos`), and global mass-weighted
  conservation across both stages (`dgSSPRK2Step_global_conservation`).
- Post-slope-limiting mesh-stabilization scaling $\mathbb{U}_j^{*,\mathrm{new}} = \beta_c
  \mathbb{U}_j^*$ (`meshStabilizedState`) versus cell-average-preserving slope damping
  (`slopeDampedState`).
- Exact benchmark initial conditions, energy source terms, and analytical Rankine-Hugoniot /
  equation-of-state identities for the 2D Taylor-Green vortex (Section 8.1), 3D Sedov blast wave
  (Section 8.2), 3D Noh cylindrical implosion (Section 8.3), and 2D triple point problem
  (Section 8.4).

## Main declarations

- `Papers.arxiv_2510_25395.dgEulerStage` and `Papers.arxiv_2510_25395.dgSSPRK2Step`:
  forward-Euler stage and full SSP-RK2 step for element-indexed conserved fields.
- `Papers.arxiv_2510_25395.nodalPositionSSPRK2Step`: two-stage SSP-RK2 update for mesh nodal
  positions driven by limited Riemann velocities.
- `Papers.arxiv_2510_25395.dgSSPRK2Step_specVol_nonneg` and
  `Papers.arxiv_2510_25395.dgSSPRK2Step_specVol_pos`: invariant-domain preservation of
  specific volume under `dgSSPRK2Step`.
- `Papers.arxiv_2510_25395.dgSSPRK2Step_global_conservation`: conservation of global
  mass-weighted conserved quantities across an SSP-RK2 time step.
- `Papers.arxiv_2510_25395.meshStabilizedState` and
  `Papers.arxiv_2510_25395.slopeDampedState`: post-limiting stabilization parameter $\beta_c$.
- `Papers.arxiv_2510_25395.taylorGreenPressure_pos`,
  `Papers.arxiv_2510_25395.sedovOriginPressure_pos`,
  `Papers.arxiv_2510_25395.nohShockSpeed_eq`,
  `Papers.arxiv_2510_25395.nohDensityPlateau_eq`,
  `Papers.arxiv_2510_25395.nohInitialVel_norm_sq`, and
  `Papers.arxiv_2510_25395.triplePointState`: analytical benchmark identities and initial data.

## Source correspondence

- `lanl_paper_new.tex`: Section 7 (`\label{sec:time}`,
  lines 527–549) and Section 8 (`\label{sec:numex}`, lines 550–755).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_25395

open NumericalAnalysis.TimeIntegration

section TimeIntegration

variable {κ P : Type*} {d : ℕ}

/-- Single forward-Euler stage $\mathbb{U}^{(1)} = \mathbb{U}^n + \Delta t \, M^{-1}
R(\mathbb{U}^n)$ for the semi-discrete Lagrangian DG system (Section 7). -/
@[expose] def dgEulerStage (t dt : ℝ)
    (rhs : ℝ → (κ → ConservedState d) → κ → ConservedState d)
    (U : κ → ConservedState d) : κ → ConservedState d :=
  forwardEulerStep t dt rhs U

theorem dgEulerStage_def (t dt : ℝ)
    (rhs : ℝ → (κ → ConservedState d) → κ → ConservedState d)
    (U : κ → ConservedState d) :
    dgEulerStage t dt rhs U = forwardEulerStep t dt rhs U :=
  rfl

@[simp]
theorem dgEulerStage_apply (t dt : ℝ)
    (rhs : ℝ → (κ → ConservedState d) → κ → ConservedState d)
    (U : κ → ConservedState d) (c : κ) :
    dgEulerStage t dt rhs U c = U c + dt • rhs t U c :=
  rfl

/-- Two-stage second-order SSP Runge-Kutta step $\mathbb{U}^{n+1} = \frac{1}{2} \mathbb{U}^n +
\frac{1}{2} \mathbb{U}^{(1)} + \frac{1}{2} \Delta t \, M^{-1} R(\mathbb{U}^{(1)})$ for the
semi-discrete Lagrangian DG system (Section 7). -/
@[expose] def dgSSPRK2Step (t dt : ℝ)
    (rhs : ℝ → (κ → ConservedState d) → κ → ConservedState d)
    (U : κ → ConservedState d) : κ → ConservedState d :=
  sspRK2Step t dt rhs U

theorem dgSSPRK2Step_def (t dt : ℝ)
    (rhs : ℝ → (κ → ConservedState d) → κ → ConservedState d)
    (U : κ → ConservedState d) :
    dgSSPRK2Step t dt rhs U = sspRK2Step t dt rhs U :=
  rfl

@[simp]
theorem dgSSPRK2Step_apply (t dt : ℝ)
    (rhs : ℝ → (κ → ConservedState d) → κ → ConservedState d)
    (U : κ → ConservedState d) (c : κ) :
    dgSSPRK2Step t dt rhs U c =
      let U1 := dgEulerStage t dt rhs U
      (1 / 2 : ℝ) • U c + (1 / 2 : ℝ) • U1 c + ((1 / 2 : ℝ) * dt) • rhs (t + dt) U1 c :=
  rfl

/-- Two-stage SSP-RK2 update for mesh nodal positions $\mathbf{x}_p$ driven by the limited
Riemann velocity $\mathbf{u}_{p,\mathrm{lim}}$ (Section 7, lines 543–545):
$\mathbf{x}_p^{(1)} = \mathbf{x}_p^n + \Delta t \mathbf{u}_{p,\mathrm{lim}}^n$ and
$\mathbf{x}_p^{n+1} = \frac{1}{2}\mathbf{x}_p^n + \frac{1}{2}\mathbf{x}_p^{(1)} +
\frac{1}{2}\Delta t \mathbf{u}_{p,\mathrm{lim}}^{(1)}$. -/
@[expose] def nodalPositionSSPRK2Step (t dt : ℝ)
    (uLim : ℝ → (P → Fin d → ℝ) → P → Fin d → ℝ)
    (x : P → Fin d → ℝ) : P → Fin d → ℝ :=
  sspRK2Step t dt uLim x

theorem nodalPositionSSPRK2Step_def (t dt : ℝ)
    (uLim : ℝ → (P → Fin d → ℝ) → P → Fin d → ℝ)
    (x : P → Fin d → ℝ) :
    nodalPositionSSPRK2Step t dt uLim x = sspRK2Step t dt uLim x :=
  rfl

@[simp]
theorem nodalPositionSSPRK2Step_apply (t dt : ℝ)
    (uLim : ℝ → (P → Fin d → ℝ) → P → Fin d → ℝ)
    (x : P → Fin d → ℝ) (p : P) :
    nodalPositionSSPRK2Step t dt uLim x p =
      let x1 := forwardEulerStep t dt uLim x
      (1 / 2 : ℝ) • x p + (1 / 2 : ℝ) • x1 p + ((1 / 2 : ℝ) * dt) • uLim (t + dt) x1 p :=
  rfl

/-- Convex cone of element-indexed conserved states having non-negative specific volume
$0 \le (U_c).\mathrm{specVol}$ across all cells $c \in \mathcal{E}$. -/
@[expose] def specVolNonnegCone (cells : Finset κ) : Set (κ → ConservedState d) :=
  {U | ∀ c ∈ cells, 0 ≤ (U c).specVol}

theorem specVolNonnegCone_def (cells : Finset κ) :
    specVolNonnegCone (d := d) cells = {U | ∀ c ∈ cells, 0 ≤ (U c).specVol} :=
  rfl

@[simp]
theorem mem_specVolNonnegCone_iff (cells : Finset κ) (U : κ → ConservedState d) :
    U ∈ specVolNonnegCone cells ↔ ∀ c ∈ cells, 0 ≤ (U c).specVol :=
  Iff.rfl

/-- The non-negative specific-volume cone $\{U \mid \forall c \in \mathcal{E},\; 0 \le
(U_c).\mathrm{specVol}\}$ is convex over $\mathbb{R}$. -/
theorem convex_specVolNonnegCone (cells : Finset κ) :
    Convex ℝ (specVolNonnegCone (d := d) cells) := by
  intro U hU V hV a b ha hb _ c hc
  simp only [mem_specVolNonnegCone_iff, Pi.add_apply, Pi.smul_apply, ConservedState.add_specVol,
    ConservedState.smul_specVol] at hU hV ⊢
  exact add_nonneg (mul_nonneg ha (hU c hc)) (mul_nonneg hb (hV c hc))

/-- Convex cone of element-indexed conserved states having strictly positive specific volume
$0 < (U_c).\mathrm{specVol}$ across all cells $c \in \mathcal{E}$. -/
@[expose] def specVolPosCone (cells : Finset κ) : Set (κ → ConservedState d) :=
  {U | ∀ c ∈ cells, 0 < (U c).specVol}

theorem specVolPosCone_def (cells : Finset κ) :
    specVolPosCone (d := d) cells = {U | ∀ c ∈ cells, 0 < (U c).specVol} :=
  rfl

@[simp]
theorem mem_specVolPosCone_iff (cells : Finset κ) (U : κ → ConservedState d) :
    U ∈ specVolPosCone cells ↔ ∀ c ∈ cells, 0 < (U c).specVol :=
  Iff.rfl

/-- The strictly positive specific-volume cone $\{U \mid \forall c \in \mathcal{E},\; 0 <
(U_c).\mathrm{specVol}\}$ is convex over $\mathbb{R}$. -/
theorem convex_specVolPosCone (cells : Finset κ) :
    Convex ℝ (specVolPosCone (d := d) cells) := by
  intro U hU V hV a b ha hb hab c hc
  simp only [mem_specVolPosCone_iff, Pi.add_apply, Pi.smul_apply, ConservedState.add_specVol,
    ConservedState.smul_specVol] at hU hV ⊢
  rcases eq_or_lt_of_le ha with rfl | haPos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hV c hc
  · exact add_pos_of_pos_of_nonneg (mul_pos haPos (hU c hc)) (mul_nonneg hb (le_of_lt (hV c hc)))

/-- If the initial state and the two-stage forward-Euler composition preserve non-negative
specific volume on `cells`, then `dgSSPRK2Step` preserves non-negative specific volume on
`cells` (Section 7). -/
theorem dgSSPRK2Step_specVol_nonneg (cells : Finset κ) {t dt : ℝ}
    {rhs : ℝ → (κ → ConservedState d) → κ → ConservedState d}
    {U : κ → ConservedState d}
    (hU : ∀ c ∈ cells, 0 ≤ (U c).specVol)
    (hStage2 : ∀ c ∈ cells,
      0 ≤ (dgEulerStage (t + dt) dt rhs (dgEulerStage t dt rhs U) c).specVol) :
    ∀ c ∈ cells, 0 ≤ (dgSSPRK2Step t dt rhs U c).specVol :=
  sspRK2Step_invariant_convex (convex_specVolNonnegCone cells) hU hStage2

/-- If the initial state and the two-stage forward-Euler composition preserve strictly positive
specific volume on `cells`, then `dgSSPRK2Step` preserves strictly positive specific volume on
`cells` (Section 7). -/
theorem dgSSPRK2Step_specVol_pos (cells : Finset κ) {t dt : ℝ}
    {rhs : ℝ → (κ → ConservedState d) → κ → ConservedState d}
    {U : κ → ConservedState d}
    (hU : ∀ c ∈ cells, 0 < (U c).specVol)
    (hStage2 : ∀ c ∈ cells,
      0 < (dgEulerStage (t + dt) dt rhs (dgEulerStage t dt rhs U) c).specVol) :
    ∀ c ∈ cells, 0 < (dgSSPRK2Step t dt rhs U c).specVol :=
  sspRK2Step_invariant_convex (convex_specVolPosCone cells) hU hStage2

/-- Global conservation across `dgSSPRK2Step`: if both forward-Euler stages preserve the total
mass-weighted conserved state $\sum_{c \in \mathcal{E}} m_c \bullet U_c$, then `dgSSPRK2Step`
preserves $\sum_{c \in \mathcal{E}} m_c \bullet U_c$ across all components
$(\nu, \mathbf{u}, \tau)$. -/
theorem dgSSPRK2Step_global_conservation (cells : Finset κ) (mass : κ → ℝ) {t dt : ℝ}
    {rhs : ℝ → (κ → ConservedState d) → κ → ConservedState d}
    {U : κ → ConservedState d}
    (hStage1 : ∑ c ∈ cells, mass c • dgEulerStage t dt rhs U c =
      ∑ c ∈ cells, mass c • U c)
    (hStage2 : ∑ c ∈ cells,
      mass c • dgEulerStage (t + dt) dt rhs (dgEulerStage t dt rhs U) c =
      ∑ c ∈ cells, mass c • dgEulerStage t dt rhs U c) :
    ∑ c ∈ cells, mass c • dgSSPRK2Step t dt rhs U c =
      ∑ c ∈ cells, mass c • U c := by
  have h2 : ∑ c ∈ cells,
      mass c • dgEulerStage (t + dt) dt rhs (dgEulerStage t dt rhs U) c =
      ∑ c ∈ cells, mass c • U c := hStage2.trans hStage1
  have hpoint : ∀ c ∈ cells, mass c • dgSSPRK2Step t dt rhs U c =
      (1 / 2 : ℝ) • (mass c • U c) +
        (1 / 2 : ℝ) • (mass c • dgEulerStage (t + dt) dt rhs (dgEulerStage t dt rhs U) c) := by
    intro c _
    rw [dgSSPRK2Step_def, sspRK2Step_eq_convex_comb]
    simp only [Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm (mass c) (1 / 2 : ℝ), smul_comm (mass c) (1 / 2 : ℝ)]
    rfl
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.smul_sum, h2, ← add_smul]
  norm_num

end TimeIntegration

section MeshStabilization

variable {ι : Type*} {d : ℕ}

/-- Post-slope-limiting scaling $\mathbb{U}_j^{*,\mathrm{new}} = \beta_c \mathbb{U}_j^*$
with elementwise-constant mesh-stabilization parameter $\beta_c$ (Section 8, line 559). -/
@[expose] def meshStabilizedState (β : ℝ) (U : ConservedState d) : ConservedState d :=
  β • U

theorem meshStabilizedState_def (β : ℝ) (U : ConservedState d) :
    meshStabilizedState β U = β • U :=
  rfl

@[simp]
theorem meshStabilizedState_specVol (β : ℝ) (U : ConservedState d) :
    (meshStabilizedState β U).specVol = β * U.specVol :=
  rfl

@[simp]
theorem meshStabilizedState_vel (β : ℝ) (U : ConservedState d) (k : Fin d) :
    (meshStabilizedState β U).vel k = β * U.vel k :=
  rfl

@[simp]
theorem meshStabilizedState_specEnergy (β : ℝ) (U : ConservedState d) :
    (meshStabilizedState β U).specEnergy = β * U.specEnergy :=
  rfl

/-- Choosing $\beta_c = 1$ recovers the slope-limited state $\mathbb{U}_j^*$ identically
(Section 8, line 561). -/
@[simp]
theorem meshStabilizedState_one (U : ConservedState d) :
    meshStabilizedState 1 U = U :=
  one_smul ℝ U

/-- For $\beta_c > 0$, `meshStabilizedState` preserves strictly positive specific volume. -/
theorem meshStabilizedState_specVol_pos {β : ℝ} {U : ConservedState d}
    (hβ : 0 < β) (hU : 0 < U.specVol) :
    0 < (meshStabilizedState β U).specVol :=
  mul_pos hβ hU

/-- Scaling each nodal state $\mathbb{U}_j^*$ by $\beta_c$ scales the mass-weighted cell
average $\bar{\mathbb{U}}_{h,c} = \frac{1}{m_c} \sum_{j \in N_c} m_{c,j} \mathbb{U}_j^*$ by
$\beta_c$. -/
theorem meshStabilizedState_weighted_avg (nodes : Finset ι) (subMass : ι → ℝ)
    {m_c β : ℝ} {U : ι → ConservedState d} {uBar : ConservedState d}
    (hAvg : (1 / m_c) • ∑ j ∈ nodes, subMass j • U j = uBar) :
    (1 / m_c) • ∑ j ∈ nodes, subMass j • meshStabilizedState β (U j) = β • uBar := by
  have hTerm : ∀ j ∈ nodes, subMass j • meshStabilizedState β (U j) =
      β • (subMass j • U j) := by
    intro j _
    rw [meshStabilizedState_def, smul_comm]
  rw [Finset.sum_congr rfl hTerm, ← Finset.smul_sum, smul_comm, hAvg]

/-- Cell-average-preserving slope damping $\bar{\mathbb{U}}_{h,c} + \beta_c (\mathbb{U}_j^* -
\bar{\mathbb{U}}_{h,c})$ around the cell average $\bar{\mathbb{U}}_{h,c}$. -/
@[expose] def slopeDampedState (β : ℝ) (uBar U : ConservedState d) : ConservedState d :=
  uBar + β • (U - uBar)

theorem slopeDampedState_def (β : ℝ) (uBar U : ConservedState d) :
    slopeDampedState β uBar U = uBar + β • (U - uBar) :=
  rfl

@[simp]
theorem slopeDampedState_specVol (β : ℝ) (uBar U : ConservedState d) :
    (slopeDampedState β uBar U).specVol = uBar.specVol + β * (U.specVol - uBar.specVol) :=
  rfl

@[simp]
theorem slopeDampedState_vel (β : ℝ) (uBar U : ConservedState d) (k : Fin d) :
    (slopeDampedState β uBar U).vel k = uBar.vel k + β * (U.vel k - uBar.vel k) :=
  rfl

@[simp]
theorem slopeDampedState_specEnergy (β : ℝ) (uBar U : ConservedState d) :
    (slopeDampedState β uBar U).specEnergy =
      uBar.specEnergy + β * (U.specEnergy - uBar.specEnergy) :=
  rfl

/-- Unlike direct state scaling, `slopeDampedState` preserves the mass-weighted cell average
$\bar{\mathbb{U}}_{h,c}$ identically for every $\beta_c \in \mathbb{R}$. -/
theorem slopeDampedState_weighted_avg (nodes : Finset ι) (subMass : ι → ℝ)
    {m_c β : ℝ} {U : ι → ConservedState d} {uBar : ConservedState d}
    (hm : m_c ≠ 0)
    (hMass : ∑ j ∈ nodes, subMass j = m_c)
    (hAvg : (1 / m_c) • ∑ j ∈ nodes, subMass j • U j = uBar) :
    (1 / m_c) • ∑ j ∈ nodes, subMass j • slopeDampedState β uBar (U j) = uBar := by
  have hSumU : ∑ j ∈ nodes, subMass j • U j = m_c • uBar := by
    have h := congrArg (fun x : ConservedState d ↦ m_c • x) hAvg
    rw [← mul_smul, mul_one_div_cancel hm, one_smul] at h
    exact h
  have hSumConst : ∑ j ∈ nodes, subMass j • uBar = m_c • uBar := by
    rw [← Finset.sum_smul, hMass]
  have hTerm : ∀ j ∈ nodes, subMass j • slopeDampedState β uBar (U j) =
      subMass j • uBar + β • (subMass j • U j - subMass j • uBar) := by
    intro j _
    rw [slopeDampedState_def, smul_add, smul_comm, smul_sub]
  rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, ← Finset.smul_sum,
    Finset.sum_sub_distrib, hSumConst, hSumU, sub_self, smul_zero, add_zero, ← mul_smul,
    one_div_mul_cancel hm, one_smul]

end MeshStabilization

section Benchmarks

/-- Adiabatic index $\gamma = 5/3$ for the 2D Taylor-Green vortex problem (Section 8.1). -/
@[expose] def taylorGreenGamma : ℝ := 5 / 3

/-- Uniform initial density $\varrho^0 = 1$ for the 2D Taylor-Green vortex problem
(Section 8.1). -/
@[expose] def taylorGreenDensity : ℝ := 1

/-- Initial velocity field $\mathbf{u}^0(x, y) = [\sin(\pi x)\cos(\pi y),
-\cos(\pi x)\sin(\pi y)]^\top$ for the 2D Taylor-Green vortex problem (Section 8.1). -/
@[expose] def taylorGreenVel (x y : ℝ) : Fin 2 → ℝ :=
  ![Real.sin (Real.pi * x) * Real.cos (Real.pi * y),
    -Real.cos (Real.pi * x) * Real.sin (Real.pi * y)]

theorem taylorGreenVel_def (x y : ℝ) :
    taylorGreenVel x y =
      ![Real.sin (Real.pi * x) * Real.cos (Real.pi * y),
        -Real.cos (Real.pi * x) * Real.sin (Real.pi * y)] :=
  rfl

@[simp]
theorem taylorGreenVel_zero (x y : ℝ) :
    taylorGreenVel x y 0 = Real.sin (Real.pi * x) * Real.cos (Real.pi * y) :=
  rfl

@[simp]
theorem taylorGreenVel_one (x y : ℝ) :
    taylorGreenVel x y 1 = -Real.cos (Real.pi * x) * Real.sin (Real.pi * y) :=
  rfl

/-- Initial pressure field $p^0(x, y) = \frac{1}{4}[\cos(2\pi x) + \cos(2\pi y)] + 1$ for the
2D Taylor-Green vortex problem (Section 8.1). -/
@[expose] def taylorGreenPressure (x y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)) + 1

theorem taylorGreenPressure_def (x y : ℝ) :
    taylorGreenPressure x y =
      (1 / 4 : ℝ) * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)) + 1 :=
  rfl

/-- Exact energy source term $S_E(x, y) = \frac{\pi}{4} \frac{(\varrho^0)^3}{\gamma - 1}
[\cos(3\pi x)\cos(\pi y) - \cos(\pi x)\cos(3\pi y)]$ for the compressible 2D Taylor-Green
vortex (Section 8.1). -/
@[expose] def taylorGreenEnergySource (x y : ℝ) : ℝ :=
  (Real.pi / 4) * (taylorGreenDensity ^ 3 / (taylorGreenGamma - 1)) *
    (Real.cos (3 * Real.pi * x) * Real.cos (Real.pi * y) -
      Real.cos (Real.pi * x) * Real.cos (3 * Real.pi * y))

theorem taylorGreenEnergySource_def (x y : ℝ) :
    taylorGreenEnergySource x y =
      (Real.pi / 4) * (taylorGreenDensity ^ 3 / (taylorGreenGamma - 1)) *
        (Real.cos (3 * Real.pi * x) * Real.cos (Real.pi * y) -
          Real.cos (Real.pi * x) * Real.cos (3 * Real.pi * y)) :=
  rfl

/-- Strict positivity $0 < p^0(x, y)$ of the Taylor-Green initial pressure across all
$(x, y) \in \mathbb{R}^2$ (in fact $p^0(x, y) \ge 1/2$). -/
theorem taylorGreenPressure_pos (x y : ℝ) : 0 < taylorGreenPressure x y := by
  rw [taylorGreenPressure_def]
  have hx : -1 ≤ Real.cos (2 * Real.pi * x) := Real.neg_one_le_cos _
  have hy : -1 ≤ Real.cos (2 * Real.pi * y) := Real.neg_one_le_cos _
  linarith

/-- Adiabatic index $\gamma = 7/5$ for the 3D Sedov blast wave problem (Section 8.2). -/
@[expose] def sedovGamma : ℝ := 7 / 5

/-- Uniform ambient initial density $\varrho^0 = 1$ for the 3D Sedov blast wave problem
(Section 8.2). -/
@[expose] def sedovInitialDensity : ℝ := 1

/-- Uniform ambient initial pressure $p^0 = 10^{-6}$ for the 3D Sedov blast wave problem
(Section 8.2). -/
@[expose] def sedovInitialPressure : ℝ := 1e-6

/-- Total released internal energy $e_0 = 0.493390$ at the origin for the 3D Sedov blast wave
problem (Section 8.2). -/
@[expose] def sedovEnergyRelease : ℝ := 0.493390

/-- Origin-element initial pressure $p_{\mathrm{or}} = (\gamma - 1) \varrho_{\mathrm{or}}
\frac{e_0}{v_{\mathrm{or}}}$ for the 3D Sedov blast wave problem (Section 8.2). -/
@[expose] def sedovOriginPressure (ρ_or v_or : ℝ) : ℝ :=
  idealGasPressure sedovGamma ρ_or (sedovEnergyRelease / v_or)

theorem sedovOriginPressure_def (ρ_or v_or : ℝ) :
    sedovOriginPressure ρ_or v_or =
      idealGasPressure sedovGamma ρ_or (sedovEnergyRelease / v_or) :=
  rfl

/-- Strict positivity $0 < p_{\mathrm{or}}$ of the Sedov origin-element pressure whenever
$\varrho_{\mathrm{or}} > 0$ and $v_{\mathrm{or}} > 0$. -/
theorem sedovOriginPressure_pos {ρ_or v_or : ℝ} (hρ : 0 < ρ_or) (hv : 0 < v_or) :
    0 < sedovOriginPressure ρ_or v_or := by
  rw [sedovOriginPressure_def]
  have hγ : 1 < sedovGamma := by norm_num [sedovGamma]
  have he : 0 < sedovEnergyRelease / v_or := div_pos (by norm_num [sedovEnergyRelease]) hv
  exact idealGasPressure_pos hγ hρ he

/-- Adiabatic index $\gamma = 5/3$ for the 3D cylindrical Noh problem (Section 8.3). -/
@[expose] def nohGamma : ℝ := 5 / 3

/-- Exact diverging cylindrical shock speed $s = 1/3$ for the Noh problem with $\gamma = 5/3$
(Section 8.3). -/
@[expose] def nohShockSpeed : ℝ := 1 / 3

/-- Exact post-shock density plateau $\varrho_{\mathrm{post}} = 16$ for the cylindrical Noh
problem with $\gamma = 5/3$ (Section 8.3). -/
@[expose] def nohDensityPlateau : ℝ := 16

/-- Initial inward radial velocity $\mathbf{u}^0(x, y) = (-x / \sqrt{x^2 + y^2},
-y / \sqrt{x^2 + y^2}, 0)^\top$ for the 3D cylindrical Noh problem (Section 8.3). -/
@[expose] def nohInitialVel (x y : ℝ) : Fin 3 → ℝ :=
  ![-x / Real.sqrt (x ^ 2 + y ^ 2), -y / Real.sqrt (x ^ 2 + y ^ 2), 0]

theorem nohInitialVel_def (x y : ℝ) :
    nohInitialVel x y =
      ![-x / Real.sqrt (x ^ 2 + y ^ 2), -y / Real.sqrt (x ^ 2 + y ^ 2), 0] :=
  rfl

@[simp]
theorem nohInitialVel_zero (x y : ℝ) :
    nohInitialVel x y 0 = -x / Real.sqrt (x ^ 2 + y ^ 2) :=
  rfl

@[simp]
theorem nohInitialVel_one (x y : ℝ) :
    nohInitialVel x y 1 = -y / Real.sqrt (x ^ 2 + y ^ 2) :=
  rfl

@[simp]
theorem nohInitialVel_two (x y : ℝ) :
    nohInitialVel x y 2 = 0 :=
  rfl

/-- Exact Rankine-Hugoniot strong cylindrical shock speed relation $s = (\gamma - 1) / 2 = 1/3$
at $\gamma = 5/3$ (Section 8.3). -/
theorem nohShockSpeed_eq : (nohGamma - 1) / 2 = nohShockSpeed := by
  norm_num [nohGamma, nohShockSpeed]

/-- Exact Rankine-Hugoniot strong cylindrical shock compression ratio
$((\gamma + 1) / (\gamma - 1))^2 = 16$ at $\gamma = 5/3$ (Section 8.3). -/
theorem nohDensityPlateau_eq :
    ((nohGamma + 1) / (nohGamma - 1)) ^ 2 = nohDensityPlateau := by
  norm_num [nohGamma, nohDensityPlateau]

/-- Unit Euclidean speed $\|\mathbf{u}^0(x, y)\|_2^2 = 1$ of the Noh inward radial velocity field
away from the cylinder axis $x^2 + y^2 = 0$. -/
theorem nohInitialVel_norm_sq {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    ∑ k : Fin 3, (nohInitialVel x y k) ^ 2 = 1 := by
  rw [Fin.sum_univ_three, nohInitialVel_zero, nohInitialVel_one, nohInitialVel_two]
  have hnonneg : 0 ≤ x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg y)
  have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hnonneg
  calc
    (-x / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 + (-y / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 + 0 ^ 2
        = (x ^ 2 + y ^ 2) / Real.sqrt (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ = (x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) := by rw [hsq]
    _ = 1 := div_self hxy

/-- Piecewise-constant initial triple $(\varrho^0, p^0, \gamma)$ for the 2D triple point problem
with quiescent velocity $\mathbf{u}^0 = \mathbf{0}$ (Section 8.4, lines 731–738). -/
@[expose] def triplePointState (x y : ℝ) : ℝ × ℝ × ℝ :=
  if y ≤ 1 then (1, 1, 1.5)
  else if 1 ≤ x ∧ 1.5 ≤ y then (0.1, 0.1, 1.5)
  else (1, 0.1, 1.4)

theorem triplePointState_def (x y : ℝ) :
    triplePointState x y =
      if y ≤ 1 then (1, 1, 1.5)
      else if 1 ≤ x ∧ 1.5 ≤ y then (0.1, 0.1, 1.5)
      else (1, 0.1, 1.4) :=
  rfl

/-- Strict positivity $0 < \varrho^0(x, y)$ of the initial density across all
$(x, y) \in \mathbb{R}^2$ in the 2D triple point problem. -/
theorem triplePointState_density_pos (x y : ℝ) : 0 < (triplePointState x y).1 := by
  rw [triplePointState_def]
  split_ifs <;> norm_num

/-- Strict positivity $0 < p^0(x, y)$ of the initial pressure across all
$(x, y) \in \mathbb{R}^2$ in the 2D triple point problem. -/
theorem triplePointState_pressure_pos (x y : ℝ) : 0 < (triplePointState x y).2.1 := by
  rw [triplePointState_def]
  split_ifs <;> norm_num

/-- Admissibility $1 < \gamma(x, y)$ of the adiabatic index across all
$(x, y) \in \mathbb{R}^2$ in the 2D triple point problem. -/
theorem triplePointState_gamma_gt_one (x y : ℝ) : 1 < (triplePointState x y).2.2 := by
  rw [triplePointState_def]
  split_ifs <;> norm_num

/-- Strict positivity $0 < \gamma(x, y) - 1$ of the ideal-gas Grüneisen factor across all
$(x, y) \in \mathbb{R}^2$ in the 2D triple point problem. -/
theorem triplePointState_gamma_sub_one_pos (x y : ℝ) : 0 < (triplePointState x y).2.2 - 1 := by
  rw [triplePointState_def]
  split_ifs <;> norm_num

end Benchmarks

end Papers.arxiv_2510_25395
