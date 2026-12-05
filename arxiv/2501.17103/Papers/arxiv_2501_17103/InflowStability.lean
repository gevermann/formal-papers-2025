module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains
   with Cartesian Meshes", arXiv:2501.17103, https://arxiv.org/abs/2501.17103v1, DOI:
   https://doi.org/10.1007/s10915-015-0043-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Linear Stability Analysis for Inflow Boundary Conditions on Cut Grids

Formalization under standard Lean axioms of the linear inflow boundary stability analysis on
shifted cut grids from Antonio Baeza, Pep Mulet, and David Zorío, *High order boundary
extrapolation technique for finite difference methods on complex domains with Cartesian meshes*
(`arXiv:2501.17103v1`, `BMZ16a.tex`, Appendix B
`\label{ap:stability}`).

## Main declarations

* **Shifted cut grids and linear Lagrange inflow extrapolation**:
  `Papers.arxiv_2501_17103.InflowStability.cutGridPoint`,
  `Papers.arxiv_2501_17103.InflowStability.timeGridPoint`,
  `Papers.arxiv_2501_17103.InflowStability.upwindInteriorStep`,
  `Papers.arxiv_2501_17103.InflowStability.cflNumber`,
  `Papers.arxiv_2501_17103.InflowStability.linearInflowNodes`,
  `Papers.arxiv_2501_17103.InflowStability.linearInflowValues`,
  `Papers.arxiv_2501_17103.InflowStability.linearInflowGhost`,
  `Papers.arxiv_2501_17103.InflowStability.eval_interpolate_linearInflowGhost`.
* **Reduced boundary update, CFL equivalence, and Von Neumann Fourier stability**:
  `Papers.arxiv_2501_17103.InflowStability.upwindBoundaryUpdate_eq`,
  `Papers.arxiv_2501_17103.InflowStability.cutBoundaryCfl_iff`,
  `Papers.arxiv_2501_17103.InflowStability.vonNeumannFactor`,
  `Papers.arxiv_2501_17103.InflowStability.norm_sq_vonNeumannFactor`,
  `Papers.arxiv_2501_17103.InflowStability.vonNeumannFactor_pi`,
  `Papers.arxiv_2501_17103.InflowStability.vonNeumannStable_iff_mem_Icc`,
  `Papers.arxiv_2501_17103.InflowStability.vonNeumannStable_cutBoundary_iff`.
* **Coupled rollout discrete maximum principle and `ℓ^∞` stability**:
  `Papers.arxiv_2501_17103.InflowStability.inflowUpwindStep`,
  `Papers.arxiv_2501_17103.InflowStability.inflowUpwindRollout`,
  `Papers.arxiv_2501_17103.InflowStability.inflowUpwindRollout_mem_Icc_of_cfl`,
  `Papers.arxiv_2501_17103.InflowStability.inflowUpwindRollout_mem_Icc`,
  `Papers.arxiv_2501_17103.InflowStability.abs_inflowUpwindRollout_le`,
  `Papers.arxiv_2501_17103.InflowStability.inflowUpwindRollout_const`,
  `Papers.arxiv_2501_17103.InflowStability.inflowUpwindRollout_mono`.

## Source correspondence

* Appendix B (`\label{ap:stability}`, lines 1587–1628 of `BMZ16a.tex`, `arXiv:2501.17103v1`):
  `cutGridPoint`, `timeGridPoint`, `upwindInteriorStep`, `linearInflowNodes`, `linearInflowValues`,
  `linearInflowGhost`, `eval_interpolate_linearInflowGhost`, `upwindBoundaryUpdate_eq`,
  `cflNumber`, `cutBoundaryCfl_iff`, `vonNeumannFactor`, `norm_sq_vonNeumannFactor`,
  `vonNeumannStable_iff_mem_Icc`, `vonNeumannStable_cutBoundary_iff`,
  `inflowUpwindRollout_mem_Icc`, `abs_inflowUpwindRollout_le`, `inflowUpwindRollout_const`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_17103.InflowStability

open Polynomial

/-! ### 1. Shifted Cut Grid, Upwind Operator, and Linear Lagrange Inflow Extrapolation -/

/-- Shifted one-dimensional cut-grid coordinate `x_j = (k + j) h_x`, where `h_x` is the interior
mesh spacing and `k h_x` is the distance from the inflow boundary `x = 0` to `x_0`. -/
def cutGridPoint (hx k : ℝ) (j : ℤ) : ℝ :=
  (k + (j : ℝ)) * hx

theorem cutGridPoint_def (hx k : ℝ) :
    cutGridPoint hx k = fun j : ℤ ↦ (k + (j : ℝ)) * hx := rfl

@[simp, grind =]
theorem cutGridPoint_apply (hx k : ℝ) (j : ℤ) :
    cutGridPoint hx k j = (k + (j : ℝ)) * hx := rfl

/-- Adjacent spacing `x_j - x_{j-1} = h_x` on the shifted cut grid. -/
theorem cutGridPoint_sub_pred (hx k : ℝ) (j : ℤ) :
    cutGridPoint hx k j - cutGridPoint hx k (j - 1) = hx := by
  simp only [cutGridPoint_apply, Int.cast_sub, Int.cast_one]
  ring

/-- Uniform discrete time level `t_n = n * dt`. -/
def timeGridPoint (dt : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * dt

theorem timeGridPoint_def (dt : ℝ) :
    timeGridPoint dt = fun n : ℕ ↦ (n : ℝ) * dt := rfl

@[simp, grind =]
theorem timeGridPoint_zero (dt : ℝ) :
    timeGridPoint dt 0 = 0 := by simp [timeGridPoint]

@[simp, grind =]
theorem timeGridPoint_succ (dt : ℝ) (n : ℕ) :
    timeGridPoint dt (n + 1) = timeGridPoint dt n + dt := by
  simp only [timeGridPoint, Nat.cast_add, Nat.cast_one]
  ring

/-- First-order upwind spatial-temporal step `U_j - (dt / hx) (U_j - U_{j-1})` for the linear
advection equation `u_t + u_x = 0` on a `ℤ`-indexed grid profile `U : ℤ → ℝ`. -/
noncomputable def upwindInteriorStep (hx dt : ℝ) (U : ℤ → ℝ) (j : ℤ) : ℝ :=
  U j - (dt / hx) * (U j - U (j - 1))

theorem upwindInteriorStep_def (hx dt : ℝ) (U : ℤ → ℝ) :
    upwindInteriorStep hx dt U = fun j : ℤ ↦ U j - (dt / hx) * (U j - U (j - 1)) := rfl

@[simp, grind =]
theorem upwindInteriorStep_apply (hx dt : ℝ) (U : ℤ → ℝ) (j : ℤ) :
    upwindInteriorStep hx dt U j = (1 - dt / hx) * U j + (dt / hx) * U (j - 1) := by
  simp only [upwindInteriorStep]
  ring

/-- Courant–Friedrichs–Lewy (CFL) ratio `dt / hx` for unit-speed linear advection. -/
noncomputable def cflNumber (dt hx : ℝ) : ℝ :=
  dt / hx

theorem cflNumber_def (dt hx : ℝ) :
    cflNumber dt hx = dt / hx := rfl

@[simp, grind =]
theorem cflNumber_zero_left (hx : ℝ) :
    cflNumber 0 hx = 0 := by simp [cflNumber]

/-- Strict positivity of `cflNumber dt hx` when `0 < dt` and `0 < hx`. -/
theorem cflNumber_pos {dt hx : ℝ} (hdt : 0 < dt) (hhx : 0 < hx) :
    0 < cflNumber dt hx :=
  div_pos hdt hhx

/-- Two-point inflow interpolation stencil `![0, k * hx]` consisting of the inflow boundary `0`
and the first cut-cell center `x_0 = k h_x`. -/
def linearInflowNodes (hx k : ℝ) : Fin 2 → ℝ :=
  ![0, k * hx]

theorem linearInflowNodes_def (hx k : ℝ) :
    linearInflowNodes hx k = ![0, k * hx] := rfl

@[simp, grind =]
theorem linearInflowNodes_zero (hx k : ℝ) :
    linearInflowNodes hx k 0 = 0 := rfl

@[simp, grind =]
theorem linearInflowNodes_one (hx k : ℝ) :
    linearInflowNodes hx k 1 = k * hx := rfl

/-- Nodal values `![G, U₀]` pairing the Dirichlet inflow datum `G` at `x = 0` with `U₀` at
`x_0`. -/
def linearInflowValues (G U₀ : ℝ) : Fin 2 → ℝ :=
  ![G, U₀]

theorem linearInflowValues_def (G U₀ : ℝ) :
    linearInflowValues G U₀ = ![G, U₀] := rfl

@[simp, grind =]
theorem linearInflowValues_zero (G U₀ : ℝ) :
    linearInflowValues G U₀ 0 = G := rfl

@[simp, grind =]
theorem linearInflowValues_one (G U₀ : ℝ) :
    linearInflowValues G U₀ 1 = U₀ := rfl

/-- Linearly extrapolated ghost-cell value `(1 / k) G + ((k - 1) / k) U₀` at `x_{-1} = (k - 1) h_x`
from the inflow datum `G` at `0` and the first interior value `U₀` at `x_0 = k h_x`. -/
noncomputable def linearInflowGhost (k G U₀ : ℝ) : ℝ :=
  (1 / k) * G + ((k - 1) / k) * U₀

theorem linearInflowGhost_def (k G U₀ : ℝ) :
    linearInflowGhost k G U₀ = (1 / k) * G + ((k - 1) / k) * U₀ := rfl

@[simp, grind =]
theorem linearInflowGhost_one (G U₀ : ℝ) :
    linearInflowGhost 1 G U₀ = G := by simp [linearInflowGhost]

/-- Constant-state exactness of `linearInflowGhost` for any `k ≠ 0`. -/
theorem linearInflowGhost_const {k : ℝ} (hk : k ≠ 0) (c : ℝ) :
    linearInflowGhost k c c = c := by
  simp only [linearInflowGhost]
  field_simp [hk]
  ring

/-- Injectivity of the two-point inflow stencil `![0, k * hx]` whenever `hx ≠ 0` and `k ≠ 0`. -/
theorem injOn_linearInflowNodes {hx k : ℝ} (hhx : hx ≠ 0) (hk : k ≠ 0) :
    Set.InjOn (linearInflowNodes hx k) (Finset.univ : Finset (Fin 2)) := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (mul_ne_zero hk hhx (by simpa [linearInflowNodes] using hij.symm))
  · exact False.elim (mul_ne_zero hk hhx (by simpa [linearInflowNodes] using hij))
  · rfl

/-- Evaluating the linear `Lagrange.interpolate` polynomial through `(0, G)` and `(k h_x, U₀)` at
the ghost node `x_{-1} = (k - 1) h_x` yields `(1 / k) G + ((k - 1) / k) U₀`. -/
theorem eval_interpolate_linearInflowGhost {hx k : ℝ} (hhx : hx ≠ 0) (hk : k ≠ 0) (G U₀ : ℝ) :
    (Lagrange.interpolate (Finset.univ : Finset (Fin 2)) ![0, k * hx] ![G, U₀]).eval
        ((k - 1) * hx) =
      linearInflowGhost k G U₀ := by
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [Lagrange.interpolate_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Lagrange.basis,
    herase0, herase1, Finset.prod_singleton, Lagrange.basisDivisor, eval_add, eval_mul, eval_C,
    eval_sub, eval_X, linearInflowGhost]
  field_simp [hhx, hk]
  ring

/-- Restated in terms of `cutGridPoint`, `linearInflowNodes`, and `linearInflowValues`: linear
Lagrange extrapolation to `cutGridPoint hx k (-1)` equals `linearInflowGhost k G U₀`. -/
theorem eval_interpolate_cutGridPoint_neg_one {hx k : ℝ} (hhx : hx ≠ 0) (hk : k ≠ 0) (G U₀ : ℝ) :
    (Lagrange.interpolate (Finset.univ : Finset (Fin 2)) (linearInflowNodes hx k)
        (linearInflowValues G U₀)).eval (cutGridPoint hx k (-1)) =
      linearInflowGhost k G U₀ := by
  have hpt : cutGridPoint hx k (-1) = (k - 1) * hx := by
    simp only [cutGridPoint_apply, Int.cast_neg, Int.cast_one]; ring
  rw [linearInflowNodes_def, linearInflowValues_def, hpt]
  exact eval_interpolate_linearInflowGhost hhx hk G U₀

/-! ### 2. Reduced Boundary Update, CFL Condition, and Von Neumann Fourier Stability -/

/-- Substituting the linear inflow extrapolation `linearInflowGhost k G U₀` into the first-order
upwind update at `x_0` yields both reduced boundary update forms with effective spacing `k h_x`. -/
theorem upwindBoundaryUpdate_eq {hx k : ℝ} (hhx : hx ≠ 0) (hk : k ≠ 0) (dt G U₀ : ℝ) :
    U₀ - (dt / hx) * (U₀ - linearInflowGhost k G U₀) =
        (1 - dt / (k * hx)) * U₀ + (dt / (k * hx)) * G ∧
      (1 - dt / (k * hx)) * U₀ + (dt / (k * hx)) * G =
        U₀ - (dt / (k * hx)) * (U₀ - G) := by
  refine ⟨?_, by ring⟩
  simp only [linearInflowGhost]
  field_simp [hhx, hk]
  ring

/-- Equivalence between the cut-boundary Courant condition `0 ≤ dt / (k * hx) ≤ 1` and the
small-cut CFL bound `cflNumber dt hx ≤ k` for `0 < hx`, `0 < dt`, and `0 < k`. -/
theorem cutBoundaryCfl_iff {hx dt k : ℝ} (hhx : 0 < hx) (hdt : 0 < dt) (hk : 0 < k) :
    (0 ≤ dt / (k * hx) ∧ dt / (k * hx) ≤ 1) ↔ cflNumber dt hx ≤ k := by
  have hkhx : 0 < k * hx := mul_pos hk hhx
  rw [cflNumber]
  exact ⟨fun ⟨_, hle⟩ ↦ (div_le_iff₀ hhx).mpr ((div_le_one hkhx).mp hle),
    fun hle ↦ ⟨(div_pos hdt hkhx).le, (div_le_one hkhx).mpr ((div_le_iff₀ hhx).mp hle)⟩⟩

/-- Complex Von Neumann Fourier amplification factor `1 - μ (1 - e^{-i θ})` of the two-level
upwind difference scheme `W_j^{n+1} = W_j^n - μ (W_j^n - W_{j-1}^n)` on modes `e^{i j θ}`. -/
noncomputable def vonNeumannFactor (μ θ : ℝ) : ℂ :=
  1 - (μ : ℂ) * (1 - Complex.exp (-Complex.I * (θ : ℂ)))

theorem vonNeumannFactor_def (μ θ : ℝ) :
    vonNeumannFactor μ θ = 1 - (μ : ℂ) * (1 - Complex.exp (-Complex.I * (θ : ℂ))) := rfl

@[simp, grind =]
theorem vonNeumannFactor_zero_left (θ : ℝ) :
    vonNeumannFactor 0 θ = 1 := by simp [vonNeumannFactor]

@[simp, grind =]
theorem vonNeumannFactor_zero_right (μ : ℝ) :
    vonNeumannFactor μ 0 = 1 := by simp [vonNeumannFactor]

/-- Exact trigonometric identity for the squared modulus of the Von Neumann amplification factor:
`‖1 - μ (1 - e^{-i θ})‖^2 = 1 - 2 μ (1 - μ) (1 - cos θ)`. -/
theorem norm_sq_vonNeumannFactor (μ θ : ℝ) :
    ‖vonNeumannFactor μ θ‖ ^ 2 = 1 - 2 * μ * (1 - μ) * (1 - Real.cos θ) := by
  have hfac : vonNeumannFactor μ θ =
      ((1 - μ + μ * Real.cos θ : ℝ) : ℂ) + ((-μ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    have h1 : (-Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [vonNeumannFactor, h1, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hfac, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination (μ ^ 2) * Real.sin_sq_add_cos_sq θ

/-- At the Nyquist wave angle `θ = π`, the Von Neumann amplification factor equals `1 - 2 μ`. -/
@[simp, grind =]
theorem vonNeumannFactor_pi (μ : ℝ) :
    vonNeumannFactor μ Real.pi = ((1 - 2 * μ : ℝ) : ℂ) := by
  have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    have h1 : -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) := by ring
    rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [vonNeumannFactor, hexp]
  push_cast
  ring

/-- Exact Von Neumann stability characterization for an arbitrary real Courant parameter `μ`:
`∀ θ : ℝ, ‖vonNeumannFactor μ θ‖ ≤ 1` holds if and only if `0 ≤ μ ∧ μ ≤ 1`. -/
theorem vonNeumannStable_iff_mem_Icc (μ : ℝ) :
    (∀ θ : ℝ, ‖vonNeumannFactor μ θ‖ ≤ 1) ↔ 0 ≤ μ ∧ μ ≤ 1 := by
  constructor
  · intro h
    have hpi : ‖vonNeumannFactor μ Real.pi‖ ≤ 1 := h Real.pi
    rw [vonNeumannFactor_pi, Complex.norm_real, Real.norm_eq_abs, abs_le] at hpi
    constructor <;> linarith
  · rintro ⟨hμ0, hμ1⟩ θ
    have hcos : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have h1 : 0 ≤ 1 - μ := sub_nonneg.mpr hμ1
    have hprod : 0 ≤ 2 * μ * (1 - μ) * (1 - Real.cos θ) := by positivity
    have hsq : ‖vonNeumannFactor μ θ‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_vonNeumannFactor, one_pow]
      linarith
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq abs_one)

/-- Von Neumann Fourier stability theorem for the reduced inflow boundary scheme: for `0 < hx`,
`0 < dt`, and `0 < k`, uniform boundedness `‖vonNeumannFactor (dt / (k * hx)) θ‖ ≤ 1` across all
Fourier modes `θ : ℝ` is equivalent to the cut-cell CFL bound `cflNumber dt hx ≤ k`. -/
theorem vonNeumannStable_cutBoundary_iff {hx dt k : ℝ} (hhx : 0 < hx) (hdt : 0 < dt)
    (hk : 0 < k) :
    (∀ θ : ℝ, ‖vonNeumannFactor (dt / (k * hx)) θ‖ ≤ 1) ↔ cflNumber dt hx ≤ k := by
  rw [vonNeumannStable_iff_mem_Icc, cutBoundaryCfl_iff hhx hdt hk]

/-! ### 3. Coupled Rollout Discrete Maximum Principle and `ℓ^∞` Stability -/

/-- Single time step of the coupled semi-infinite inflow-upwind scheme on `ℕ`-indexed interior
nodes `j ≥ 0`, combining the reduced cut-boundary update at `j = 0` with the interior upwind
update at `j + 1`. -/
noncomputable def inflowUpwindStep (hx dt k g : ℝ) (U : ℕ → ℝ) : ℕ → ℝ
  | 0 => (1 - dt / (k * hx)) * U 0 + (dt / (k * hx)) * g
  | j + 1 => (1 - dt / hx) * U (j + 1) + (dt / hx) * U j

theorem inflowUpwindStep_def (hx dt k g : ℝ) (U : ℕ → ℝ) (j : ℕ) :
    inflowUpwindStep hx dt k g U j =
      match j with
      | 0 => (1 - dt / (k * hx)) * U 0 + (dt / (k * hx)) * g
      | j + 1 => (1 - dt / hx) * U (j + 1) + (dt / hx) * U j := rfl

@[simp, grind =]
theorem inflowUpwindStep_zero (hx dt k g : ℝ) (U : ℕ → ℝ) :
    inflowUpwindStep hx dt k g U 0 = (1 - dt / (k * hx)) * U 0 + (dt / (k * hx)) * g := rfl

@[simp, grind =]
theorem inflowUpwindStep_succ (hx dt k g : ℝ) (U : ℕ → ℝ) (j : ℕ) :
    inflowUpwindStep hx dt k g U (j + 1) = (1 - dt / hx) * U (j + 1) + (dt / hx) * U j := rfl

/-- Full space-time rollout `U_j^n` of the first-order upwind scheme with linear inflow boundary
extrapolation at `x_0 = k h_x` and time-dependent Dirichlet boundary sequence `G : ℕ → ℝ`. -/
noncomputable def inflowUpwindRollout (hx dt k : ℝ) (G : ℕ → ℝ) (U₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => U₀
  | n + 1 => inflowUpwindStep hx dt k (G n) (inflowUpwindRollout hx dt k G U₀ n)

theorem inflowUpwindRollout_def (hx dt k : ℝ) (G : ℕ → ℝ) (U₀ : ℕ → ℝ) :
    ∀ n j, inflowUpwindRollout hx dt k G U₀ n j =
      match n with
      | 0 => U₀ j
      | n + 1 => inflowUpwindStep hx dt k (G n) (inflowUpwindRollout hx dt k G U₀ n) j
  | 0, _ => rfl
  | _ + 1, _ => rfl

@[simp, grind =]
theorem inflowUpwindRollout_zero (hx dt k : ℝ) (G : ℕ → ℝ) (U₀ : ℕ → ℝ) (j : ℕ) :
    inflowUpwindRollout hx dt k G U₀ 0 j = U₀ j := rfl

@[simp, grind =]
theorem inflowUpwindRollout_succ_zero (hx dt k : ℝ) (G : ℕ → ℝ) (U₀ : ℕ → ℝ) (n : ℕ) :
    inflowUpwindRollout hx dt k G U₀ (n + 1) 0 =
      (1 - dt / (k * hx)) * inflowUpwindRollout hx dt k G U₀ n 0 + (dt / (k * hx)) * G n := rfl

@[simp, grind =]
theorem inflowUpwindRollout_succ_succ (hx dt k : ℝ) (G : ℕ → ℝ) (U₀ : ℕ → ℝ) (n j : ℕ) :
    inflowUpwindRollout hx dt k G U₀ (n + 1) (j + 1) =
      (1 - dt / hx) * inflowUpwindRollout hx dt k G U₀ n (j + 1) +
        (dt / hx) * inflowUpwindRollout hx dt k G U₀ n j := rfl

/-- Finite-domain localization of `inflowUpwindRollout`: on any finite mesh `{0, …, N}`, the value
at `(n, j)` for `j ≤ N` depends only on the initial values on `{0, …, N}`. -/
theorem inflowUpwindRollout_congr_le (hx dt k : ℝ) (G : ℕ → ℝ) {U₀ V₀ : ℕ → ℝ} {N : ℕ}
    (hUV : ∀ j ≤ N, U₀ j = V₀ j) :
    ∀ n, ∀ j ≤ N, inflowUpwindRollout hx dt k G U₀ n j = inflowUpwindRollout hx dt k G V₀ n j
  | 0, j, hj => hUV j hj
  | n + 1, 0, _ => by
      simp [inflowUpwindRollout_congr_le hx dt k G hUV n 0 (Nat.zero_le N)]
  | n + 1, j + 1, hj => by
      simp [inflowUpwindRollout_congr_le hx dt k G hUV n (j + 1) hj,
        inflowUpwindRollout_congr_le hx dt k G hUV n j (Nat.le_of_succ_le hj)]

private lemma convex_comb_mem_Icc {α a b m M : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) :
    (1 - α) * a + α * b ∈ Set.Icc m M := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  refine ⟨?_, ?_⟩
  · calc
      m = (1 - α) * m + α * m := by ring
      _ ≤ (1 - α) * a + α * b :=
        add_le_add (mul_le_mul_of_nonneg_left ha.1 h1α) (mul_le_mul_of_nonneg_left hb.1 hα0)
  · calc
      (1 - α) * a + α * b ≤ (1 - α) * M + α * M :=
        add_le_add (mul_le_mul_of_nonneg_left ha.2 h1α) (mul_le_mul_of_nonneg_left hb.2 hα0)
      _ = M := by ring

/-- General discrete maximum principle for `inflowUpwindRollout` whenever `0 < hx`, `0 < dt`,
`0 < k`, `cflNumber dt hx ≤ 1`, and `cflNumber dt hx ≤ k`. -/
theorem inflowUpwindRollout_mem_Icc_of_cfl {hx dt k m M : ℝ} {G U₀ : ℕ → ℝ}
    (hhx : 0 < hx) (hdt : 0 < dt) (hk : 0 < k)
    (hcfl_int : cflNumber dt hx ≤ 1) (hcfl_bdry : cflNumber dt hx ≤ k)
    (hU₀ : ∀ j, U₀ j ∈ Set.Icc m M) (hG : ∀ n, G n ∈ Set.Icc m M) :
    ∀ n j, inflowUpwindRollout hx dt k G U₀ n j ∈ Set.Icc m M := by
  have hμb := (cutBoundaryCfl_iff hhx hdt hk).mpr hcfl_bdry
  have hμi0 : 0 ≤ dt / hx := (div_pos hdt hhx).le
  have hμi1 : dt / hx ≤ 1 := hcfl_int
  intro n
  induction n with
  | zero => exact hU₀
  | succ n ih =>
    rintro (_ | j)
    · exact convex_comb_mem_Icc hμb.1 hμb.2 (ih 0) (hG n)
    · exact convex_comb_mem_Icc hμi0 hμi1 (ih (j + 1)) (ih j)

/-- Discrete maximum principle (invariant interval `[m, M]`) for the full coupled inflow-upwind
rollout under `0 < hx`, `0 < dt`, `k ∈ Set.Ioc 0 1`, and `cflNumber dt hx ≤ k`. -/
theorem inflowUpwindRollout_mem_Icc {hx dt k m M : ℝ} {G U₀ : ℕ → ℝ}
    (hhx : 0 < hx) (hdt : 0 < dt) (hk : k ∈ Set.Ioc 0 1) (hcfl : cflNumber dt hx ≤ k)
    (hU₀ : ∀ j, U₀ j ∈ Set.Icc m M) (hG : ∀ n, G n ∈ Set.Icc m M) :
    ∀ n j, inflowUpwindRollout hx dt k G U₀ n j ∈ Set.Icc m M :=
  inflowUpwindRollout_mem_Icc_of_cfl hhx hdt hk.1 (hcfl.trans hk.2) hcfl hU₀ hG

/-- Uniform `ℓ^∞` stability bound for `inflowUpwindRollout`: if `|U₀ j| ≤ B` and `|G n| ≤ B` for
all `j, n`, then `|inflowUpwindRollout hx dt k G U₀ n j| ≤ B` for all `n, j` whenever
`cflNumber dt hx ≤ k`. -/
theorem abs_inflowUpwindRollout_le {hx dt k B : ℝ} {G U₀ : ℕ → ℝ}
    (hhx : 0 < hx) (hdt : 0 < dt) (hk : k ∈ Set.Ioc 0 1) (hcfl : cflNumber dt hx ≤ k)
    (hU₀ : ∀ j, |U₀ j| ≤ B) (hG : ∀ n, |G n| ≤ B) (n j : ℕ) :
    |inflowUpwindRollout hx dt k G U₀ n j| ≤ B :=
  abs_le.mpr (inflowUpwindRollout_mem_Icc hhx hdt hk hcfl
    (fun i ↦ abs_le.mp (hU₀ i)) (fun m ↦ abs_le.mp (hG m)) n j)

/-- Exact constant-state preservation: when `U₀ ≡ c` and `G ≡ c`, the coupled inflow-upwind
rollout equals `c` at every time step `n` and grid index `j` unconditionally. -/
@[simp]
theorem inflowUpwindRollout_const (hx dt k c : ℝ) :
    ∀ n j, inflowUpwindRollout hx dt k (fun _ ↦ c) (fun _ ↦ c) n j = c
  | 0, _ => rfl
  | n + 1, 0 => by
      simp only [inflowUpwindRollout_succ_zero, inflowUpwindRollout_const hx dt k c n 0]; ring
  | n + 1, j + 1 => by
      simp only [inflowUpwindRollout_succ_succ, inflowUpwindRollout_const hx dt k c n (j + 1),
        inflowUpwindRollout_const hx dt k c n j]
      ring

/-- Order-preservation (monotonicity) of `inflowUpwindRollout` with respect to both initial data
and inflow boundary data under the cut-cell CFL condition `cflNumber dt hx ≤ k`. -/
theorem inflowUpwindRollout_mono {hx dt k : ℝ} {G₁ G₂ U₁ U₂ : ℕ → ℝ}
    (hhx : 0 < hx) (hdt : 0 < dt) (hk : k ∈ Set.Ioc 0 1) (hcfl : cflNumber dt hx ≤ k)
    (hU : ∀ j, U₁ j ≤ U₂ j) (hG : ∀ n, G₁ n ≤ G₂ n) :
    ∀ n j, inflowUpwindRollout hx dt k G₁ U₁ n j ≤ inflowUpwindRollout hx dt k G₂ U₂ n j := by
  have hμb := (cutBoundaryCfl_iff hhx hdt hk.1).mpr hcfl
  have h1μb : 0 ≤ 1 - dt / (k * hx) := sub_nonneg.mpr hμb.2
  have hμi0 : 0 ≤ dt / hx := (div_pos hdt hhx).le
  have h1μi : 0 ≤ 1 - dt / hx := sub_nonneg.mpr (hcfl.trans hk.2)
  intro n
  induction n with
  | zero => exact hU
  | succ n ih =>
    rintro (_ | j)
    · exact add_le_add (mul_le_mul_of_nonneg_left (ih 0) h1μb)
        (mul_le_mul_of_nonneg_left (hG n) hμb.1)
    · exact add_le_add (mul_le_mul_of_nonneg_left (ih (j + 1)) h1μi)
        (mul_le_mul_of_nonneg_left (ih j) hμi0)

end Papers.arxiv_2501_17103.InflowStability
