module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danni Zhang, Dongling Wang, "Convergence to
   equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation", arXiv:2509.10180
   (v1), https://arxiv.org/abs/2509.10180. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10180.SpectralMatrices
public import Papers.arxiv_2509_10180.LojasiewiczConvergence

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-! # Discrete Free Energies, Zero-Mean Euclidean Reduction, and Variational Solvability

This module formalizes the discrete free-energy functionals, steady-state systems, lexicographical
Euclidean coordinate representation, orthogonal reduction to the $(N^2 - 1)$-dimensional zero-mean
subspace $\mathcal{M}_h^0$, spectral norm equivalences for $(-\Delta_h)^{-1}$, real-analyticity and
semi-algebraicity of the reduced energies, and the coercive strictly monotone variational principle
used across Sections 3 and 4 of Zhang and Wang (`arXiv:2509.10180v1`).

## Main declarations

- `chemPotential`, `truncChemPotential`, `discreteEnergy`, `truncDiscreteEnergy`,
  `discreteEnergy_ge_half_l2Norm_sq`, `truncDiscreteEnergy_ge_half_l2Norm_sq`: discrete chemical
  potentials, untruncated and truncated free energies $E_h$ and $E_{K,h}$, and $L_h^2$ coercivity
  bounds.
- `IsSteadyState`, `IsTruncSteadyState`, `IsTruncSteadyState.isSteadyState_of_abs_le`: discrete
  steady-state systems for $F$ and $F_K$.
- `lexGridEquiv`, `gridToEuclid`, `zeroMeanEuclidSubspace`, `reducedDim`, `zeroMeanProj`,
  `toReduced`, `fromReduced`, `exists_invNegLaplacian_spectral_bounds`: lexicographical
  coordinates, orthonormal zero-mean reduction, and spectral bounds for $(-\Delta_h)^{-1}$.
- `doubleWellVec`, `matrixEnergy`, `truncMatrixEnergy`, `reducedEnergy`, `truncReducedEnergy`,
  `analyticOnNhd_reducedEnergy`, `gradient_reducedEnergy`, `contDiff_truncReducedEnergy`,
  `gradient_truncReducedEnergy`, `isSemialgebraicMap_truncReducedEnergy`: Euclidean matrix energies
  $\Phi, \Phi_K$ and reduced energies $\tilde{\Phi}, \tilde{\Phi}_K$ with exact gradients and
  regularity/tameness properties.
- `existsUnique_critical_of_coercive_monotone`: coercive strictly monotone variational existence
  and uniqueness principle on mass-conserving grid hyperplanes $\mathcal{M}_h^*$.

## Source correspondence

- Section 3.1, discrete energy $E_h$ Eq. (3.3), steady-state system Eq. (3.8), matrix energy
  $\Phi$ Eq. (3.10), orthogonal zero-mean reduction Eq. (3.11)–(3.13)
  (`NCHV3.tex`, lines 385–388, 407–437, 444–529, `\label{1}`,
  `\label{eq2222}`, `\label{eq20}`, `\label{eq31}`, `\label{eq32}`).
- Section 3.3, truncated discrete energy $E_{K,h}$ Eq. (3.29) and matrix energy $\Phi_K$ Eq. (3.34)
  (`NCHV3.tex`, lines 663–666, 718–721, `\label{eq48}`,
  `\label{eq50}`).

## Formalization notes

None in this module (provides both `IsSteadyState` for Eq. (3.8) and `IsTruncSteadyState` for the
truncated potential $F_K$ used in Sections 3.3 and 4.2; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2509_10180

noncomputable section

open scoped BigOperators ContDiff Gradient Matrix
open Filter Topology

/-! ### Discrete Chemical Potentials, Free Energies, and Steady-State Equations -/

/-- Discrete chemical potential operator
$\mu_h(u) = F'(u) + \varepsilon^2 [J \circledast \mathbf{1}] u - \varepsilon^2 [J \circledast u]$
for the quartic double-well potential $F(r) = \frac{1}{4}(r^2 - 1)^2$. -/
def chemPotential (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u : CellGrid N) :
    CellGrid N :=
  fun p ↦ (u p ^ 3 - u p) + ε ^ 2 * convOne L J * u p - ε ^ 2 * gridConv L J u p

@[simp]
theorem chemPotential_apply (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u : CellGrid N)
    (p : ZMod N × ZMod N) :
    chemPotential L ε J u p =
      (u p ^ 3 - u p) + ε ^ 2 * convOne L J * u p - ε ^ 2 * gridConv L J u p := by
  delta chemPotential; rfl

/-- Discrete chemical potential operator
$\mu_{K,h}(u) = F_K'(u) + \varepsilon^2 [J \circledast \mathbf{1}] u -
\varepsilon^2 [J \circledast u]$ for the quadratic-tail truncated potential $F_K$. -/
def truncChemPotential (L ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u : CellGrid N) :
    CellGrid N :=
  fun p ↦ truncPotentialDeriv K (u p) + ε ^ 2 * convOne L J * u p - ε ^ 2 * gridConv L J u p

@[simp]
theorem truncChemPotential_apply (L ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u : CellGrid N) (p : ZMod N × ZMod N) :
    truncChemPotential L ε K J u p =
      truncPotentialDeriv K (u p) + ε ^ 2 * convOne L J * u p - ε ^ 2 * gridConv L J u p := by
  delta truncChemPotential; rfl

/-- Discrete free energy functional
$E_h(u_h) = h^2 (F(u_h) \| \mathbf{1}) + \frac{\varepsilon^2 [J \circledast \mathbf{1}]}{2}
\|u_h\|_2^2 - \frac{\varepsilon^2}{2} h^2 (u_h \| [J \circledast u_h])$. -/
def discreteEnergy (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u : CellGrid N) : ℝ :=
  gridStep L N ^ 2 * cellInner (fun p ↦ doubleWell (u p)) (oneCellGrid N) +
    (ε ^ 2 * convOne L J / 2) * l2Norm L u ^ 2 -
    (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u (gridConv L J u)

theorem discreteEnergy_def (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u : CellGrid N) :
    discreteEnergy L ε J u =
      gridStep L N ^ 2 * cellInner (fun p ↦ doubleWell (u p)) (oneCellGrid N) +
        (ε ^ 2 * convOne L J / 2) * l2Norm L u ^ 2 -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u (gridConv L J u) := by
  delta discreteEnergy; rfl

/-- Coercivity lower bound $E_h(u_h) \ge \frac{1}{2} \|u_h\|_2^2 - \frac{3}{4} L^2$ for any
nonnegative kernel $J \ge 0$. -/
theorem discreteEnergy_ge_half_l2Norm_sq (L ε : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (u : CellGrid N) :
    (1 / 2 : ℝ) * l2Norm L u ^ 2 - (3 / 4 : ℝ) * L ^ 2 ≤ discreteEnergy L ε J u := by
  have hML : (N : ℝ) ^ 2 * gridStep L N ^ 2 = L ^ 2 := mul_gridStep_sq L N
  have hnonlocal :
      0 ≤ (ε ^ 2 * convOne L J / 2) * l2Norm L u ^ 2 -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u (gridConv L J u) := by
    have habs := abs_cellInner_gridConv_le L hJ_nn u u one_pos
    have hle : cellInner u (gridConv L J u) ≤ convOne L J * cellInner u u := by
      have h1 : (1 / 2 : ℝ) * cellInner u u + (1 / (2 * (1 : ℝ))) * cellInner u u =
          cellInner u u := by ring
      rw [h1] at habs
      exact le_of_abs_le habs
    rw [l2Norm_sq]
    have hnn_c : 0 ≤ (ε ^ 2 / 2) * gridStep L N ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hnn_c
    linarith
  have hlocal :
      (1 / 2 : ℝ) * l2Norm L u ^ 2 - (3 / 4 : ℝ) * L ^ 2 ≤
        gridStep L N ^ 2 * cellInner (fun p ↦ doubleWell (u p)) (oneCellGrid N) := by
    rw [l2Norm_sq, ← hML]
    have hpt : ∀ p : ZMod N × ZMod N,
        (1 / 2 : ℝ) * (u p * u p) - 3 / 4 ≤ doubleWell (u p) * 1 := fun p ↦ by
      rw [doubleWell_apply]
      have hsq : 0 ≤ (u p ^ 2 - 2) ^ 2 := sq_nonneg _
      linarith [show (1 / 4 : ℝ) * (u p ^ 2 - 1) ^ 2 - ((1 / 2 : ℝ) * (u p * u p) - 3 / 4) =
        (1 / 4 : ℝ) * (u p ^ 2 - 2) ^ 2 by ring]
    have hsum :
        ∑ p : ZMod N × ZMod N, ((1 / 2 : ℝ) * (u p * u p) - 3 / 4) ≤
          ∑ p : ZMod N × ZMod N, doubleWell (u p) * oneCellGrid N p :=
      Finset.sum_le_sum fun p _ ↦ by simpa only [oneCellGrid_apply] using hpt p
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (gridStep L N))
    rw [cellInner_def, cellInner_def]
    have hring : gridStep L N ^ 2 * ((1 / 2 : ℝ) * (∑ p, u p * u p) - (N : ℝ) * (N : ℝ) * (3 / 4)) =
        (1 / 2 : ℝ) * (gridStep L N ^ 2 * ∑ p, u p * u p) -
          (3 / 4 : ℝ) * ((N : ℝ) ^ 2 * gridStep L N ^ 2) := by ring
    linarith
  rw [discreteEnergy_def]
  linarith

/-- Discrete truncated free energy functional
$E_{K,h}(u_h) = h^2 (F_K(u_h) \| \mathbf{1}) + \frac{\varepsilon^2 [J \circledast \mathbf{1}]}{2}
\|u_h\|_2^2 - \frac{\varepsilon^2}{2} h^2 (u_h \| [J \circledast u_h])$. -/
def truncDiscreteEnergy (L ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u : CellGrid N) : ℝ :=
  gridStep L N ^ 2 * cellInner (fun p ↦ truncPotential K (u p)) (oneCellGrid N) +
    (ε ^ 2 * convOne L J / 2) * l2Norm L u ^ 2 -
    (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u (gridConv L J u)

theorem truncDiscreteEnergy_def (L ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u : CellGrid N) :
    truncDiscreteEnergy L ε K J u =
      gridStep L N ^ 2 * cellInner (fun p ↦ truncPotential K (u p)) (oneCellGrid N) +
        (ε ^ 2 * convOne L J / 2) * l2Norm L u ^ 2 -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u (gridConv L J u) := by
  delta truncDiscreteEnergy; rfl

/-- Coercivity lower bound $E_{K,h}(u_h) \ge \frac{1}{2} \|u_h\|_2^2 - C_K L^2$ for $K > 1$ and
$J \ge 0$. -/
theorem truncDiscreteEnergy_ge_half_l2Norm_sq (L ε : ℝ) {K : ℝ} (hK : 1 < K)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) :
    ∃ c_K : ℝ, ∀ u : CellGrid N,
      (1 / 2 : ℝ) * l2Norm L u ^ 2 - c_K * L ^ 2 ≤ truncDiscreteEnergy L ε K J u := by
  have hK2 : 0 < 3 * K ^ 2 - 2 := by nlinarith
  set c₀ : ℝ := max (3 / 4 : ℝ) ((2 * K ^ 6) / (3 * K ^ 2 - 2))
  refine ⟨c₀, fun u ↦ ?_⟩
  have hML : (N : ℝ) ^ 2 * gridStep L N ^ 2 = L ^ 2 := mul_gridStep_sq L N
  have hnonlocal :
      0 ≤ (ε ^ 2 * convOne L J / 2) * l2Norm L u ^ 2 -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u (gridConv L J u) := by
    have habs := abs_cellInner_gridConv_le L hJ_nn u u one_pos
    have hle : cellInner u (gridConv L J u) ≤ convOne L J * cellInner u u := by
      have h1 : (1 / 2 : ℝ) * cellInner u u + (1 / (2 * (1 : ℝ))) * cellInner u u =
          cellInner u u := by ring
      rw [h1] at habs
      exact le_of_abs_le habs
    rw [l2Norm_sq]
    have hnn_c : 0 ≤ (ε ^ 2 / 2) * gridStep L N ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hnn_c
    linarith
  have hpt : ∀ r : ℝ, (1 / 2 : ℝ) * (r * r) - c₀ ≤ truncPotential K r := by
    intro r
    simp only [truncPotential_apply]
    split_ifs with h1 h2
    · have hc₀ : (2 * K ^ 6) / (3 * K ^ 2 - 2) ≤ c₀ := le_max_right _ _
      have hsq : 0 ≤ ((3 * K ^ 2 - 2) * r - 2 * K ^ 3) ^ 2 / (2 * (3 * K ^ 2 - 2)) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (((3 * K ^ 2 - 1) / 2) * r ^ 2 - 2 * K ^ 3 * r + (1 / 4 : ℝ) * (3 * K ^ 4 + 1)) -
          ((1 / 2 : ℝ) * (r * r) - (2 * K ^ 6) / (3 * K ^ 2 - 2)) =
          ((3 * K ^ 2 - 2) * r - 2 * K ^ 3) ^ 2 / (2 * (3 * K ^ 2 - 2)) +
            (1 / 4 : ℝ) * (3 * K ^ 4 + 1) := by
        field_simp [hK2.ne']; ring
      have hpos4 : 0 ≤ (1 / 4 : ℝ) * (3 * K ^ 4 + 1) := by positivity
      linarith
    · have hc₀ : (3 / 4 : ℝ) ≤ c₀ := le_max_left _ _
      have hsq : 0 ≤ (1 / 4 : ℝ) * (r ^ 2 - 2) ^ 2 := by positivity
      linarith [show (1 / 4 : ℝ) * (r ^ 2 - 1) ^ 2 - ((1 / 2 : ℝ) * (r * r) - 3 / 4) =
        (1 / 4 : ℝ) * (r ^ 2 - 2) ^ 2 by ring]
    · have hc₀ : (2 * K ^ 6) / (3 * K ^ 2 - 2) ≤ c₀ := le_max_right _ _
      have hsq : 0 ≤ ((3 * K ^ 2 - 2) * r + 2 * K ^ 3) ^ 2 / (2 * (3 * K ^ 2 - 2)) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (((3 * K ^ 2 - 1) / 2) * r ^ 2 + 2 * K ^ 3 * r + (1 / 4 : ℝ) * (3 * K ^ 4 + 1)) -
          ((1 / 2 : ℝ) * (r * r) - (2 * K ^ 6) / (3 * K ^ 2 - 2)) =
          ((3 * K ^ 2 - 2) * r + 2 * K ^ 3) ^ 2 / (2 * (3 * K ^ 2 - 2)) +
            (1 / 4 : ℝ) * (3 * K ^ 4 + 1) := by
        field_simp [hK2.ne']; ring
      have hpos4 : 0 ≤ (1 / 4 : ℝ) * (3 * K ^ 4 + 1) := by positivity
      linarith
  have hlocal :
      (1 / 2 : ℝ) * l2Norm L u ^ 2 - c₀ * L ^ 2 ≤
        gridStep L N ^ 2 * cellInner (fun p ↦ truncPotential K (u p)) (oneCellGrid N) := by
    rw [l2Norm_sq, ← hML]
    have hsum :
        ∑ p : ZMod N × ZMod N, ((1 / 2 : ℝ) * (u p * u p) - c₀) ≤
          ∑ p : ZMod N × ZMod N, truncPotential K (u p) * oneCellGrid N p :=
      Finset.sum_le_sum fun p _ ↦ by simpa only [oneCellGrid_apply, mul_one] using hpt (u p)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (gridStep L N))
    rw [cellInner_def, cellInner_def]
    have hring : gridStep L N ^ 2 * ((1 / 2 : ℝ) * (∑ p, u p * u p) - (N : ℝ) * (N : ℝ) * c₀) =
        (1 / 2 : ℝ) * (gridStep L N ^ 2 * ∑ p, u p * u p) -
          c₀ * ((N : ℝ) ^ 2 * gridStep L N ^ 2) := by ring
    linarith
  rw [truncDiscreteEnergy_def]
  linarith

/-- Discrete steady-state system with initial mass conservation for the double-well potential $F$:
$(u_h^\infty \| \mathbf{1}) = (u_h^0 \| \mathbf{1})$ and
$\omega_h^\infty = F'(u_h^\infty) + \varepsilon^2 [J \circledast \mathbf{1}] u_h^\infty -
\varepsilon^2 [J \circledast u_h^\infty]$. -/
def IsSteadyState (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u₀ u_inf ω_inf : CellGrid N) : Prop :=
  cellInner u_inf (oneCellGrid N) = cellInner u₀ (oneCellGrid N) ∧
  ω_inf = chemPotential L ε J u_inf

@[simp]
theorem isSteadyState_iff (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u₀ u_inf ω_inf : CellGrid N) :
    IsSteadyState L ε J u₀ u_inf ω_inf ↔
      cellInner u_inf (oneCellGrid N) = cellInner u₀ (oneCellGrid N) ∧
      ω_inf = chemPotential L ε J u_inf := by
  delta IsSteadyState; exact Iff.rfl

/-- Discrete steady-state system for the truncated double-well potential $F_K$:
$(u_h^\infty \| \mathbf{1}) = (u_h^0 \| \mathbf{1})$, $\Delta_h \omega_h^\infty = 0$, and
$\omega_h^\infty = F_K'(u_h^\infty) + \varepsilon^2 [J \circledast \mathbf{1}] u_h^\infty -
\varepsilon^2 [J \circledast u_h^\infty]$. -/
def IsTruncSteadyState (L ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u₀ u_inf ω_inf : CellGrid N) : Prop :=
  cellInner u_inf (oneCellGrid N) = cellInner u₀ (oneCellGrid N) ∧
  laplacianH L ω_inf = 0 ∧
  ω_inf = truncChemPotential L ε K J u_inf

@[simp]
theorem isTruncSteadyState_iff (L ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u₀ u_inf ω_inf : CellGrid N) :
    IsTruncSteadyState L ε K J u₀ u_inf ω_inf ↔
      cellInner u_inf (oneCellGrid N) = cellInner u₀ (oneCellGrid N) ∧
      laplacianH L ω_inf = 0 ∧
      ω_inf = truncChemPotential L ε K J u_inf := by
  delta IsTruncSteadyState; exact Iff.rfl

theorem truncPotentialDeriv_eq_of_abs_le {K r : ℝ} (hK : 1 < K) (hr : |r| ≤ K) :
    truncPotentialDeriv K r = r ^ 3 - r := by
  have heq_open : Set.EqOn (truncPotentialDeriv K) (fun x : ℝ ↦ x ^ 3 - x) (Set.Ioo (-K) K) := by
    intro x hx
    rw [← deriv_truncPotential hK x]
    have hloc : truncPotential K =ᶠ[𝓝 x] doubleWell :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun z hz ↦
        truncPotential_eq_doubleWell_of_abs_le (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)
    rw [hloc.deriv_eq, deriv_doubleWell]
  have hcont1 : Continuous (truncPotentialDeriv K) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_truncPotentialDeriv hK x).continuousAt
  have hcont2 : Continuous (fun x : ℝ ↦ x ^ 3 - x) := by fun_prop
  have heq_closed : Set.EqOn (truncPotentialDeriv K) (fun x : ℝ ↦ x ^ 3 - x) (Set.Icc (-K) K) := by
    rw [← closure_Ioo (by linarith : (-K : ℝ) ≠ K)]
    exact heq_open.closure hcont1 hcont2
  exact heq_closed (abs_le.mp hr)

/-- Whenever $|u_h^\infty(p)| \le K$ holds pointwise across the grid, any truncated steady state
also satisfies the untruncated steady-state system `IsSteadyState`. -/
theorem IsTruncSteadyState.isSteadyState_of_abs_le {L ε K : ℝ} (hK : 1 < K) {N : ℕ} [NeZero N]
    {J : VertexGrid N} {u₀ u_inf ω_inf : CellGrid N}
    (hst : IsTruncSteadyState L ε K J u₀ u_inf ω_inf) (hbound : ∀ p, |u_inf p| ≤ K) :
    IsSteadyState L ε J u₀ u_inf ω_inf := by
  refine ⟨hst.1, ?_⟩
  rw [hst.2.2]
  funext p
  simp only [truncChemPotential_apply, chemPotential_apply,
    truncPotentialDeriv_eq_of_abs_le hK (hbound p)]

/-! ### Lexicographical Euclidean Coordinates and Zero-Mean Subspace Reduction -/

/-- Equivalence between `Fin N` and `ZMod N`. -/
def finZModEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun i := (i.val : ZMod N)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv i := by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a := ZMod.natCast_zmod_val a

/-- Lexicographical indexing equivalence `Fin (N * N) ≃ ZMod N × ZMod N`. -/
def lexGridEquiv (N : ℕ) [NeZero N] : Fin (N * N) ≃ ZMod N × ZMod N :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (finZModEquiv N) (finZModEquiv N))

/-- Linear isomorphism mapping a periodic cell-centered grid function to its lexicographical
Euclidean vector in $\mathbb{R}^{N^2}$. -/
def gridToEuclid (N : ℕ) [NeZero N] :
    CellGrid N ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N * N)) where
  toFun u := WithLp.toLp 2 fun k ↦ u (lexGridEquiv N k)
  invFun U p := U ((lexGridEquiv N).symm p)
  left_inv u := by funext p; simp
  right_inv U := by ext k; simp
  map_add' u v := by ext k; rfl
  map_smul' c u := by ext k; rfl

@[simp]
theorem gridToEuclid_apply {N : ℕ} [NeZero N] (u : CellGrid N) (k : Fin (N * N)) :
    gridToEuclid N u k = u (lexGridEquiv N k) := by
  delta gridToEuclid; rfl

@[simp]
theorem gridToEuclid_symm_apply {N : ℕ} [NeZero N]
    (U : EuclideanSpace ℝ (Fin (N * N))) (p : ZMod N × ZMod N) :
    (gridToEuclid N).symm U p = U ((lexGridEquiv N).symm p) := by
  delta gridToEuclid; rfl

theorem inner_gridToEuclid {N : ℕ} [NeZero N] (u v : CellGrid N) :
    inner ℝ (gridToEuclid N u) (gridToEuclid N v) = cellInner u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, gridToEuclid_apply, cellInner_def]
  exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans
    (Equiv.sum_comp (lexGridEquiv N) (fun p ↦ u p * v p))

theorem norm_sq_gridToEuclid {N : ℕ} [NeZero N] (u : CellGrid N) :
    ‖gridToEuclid N u‖ ^ 2 = cellInner u u := by
  rw [← real_inner_self_eq_norm_sq, inner_gridToEuclid]

theorem l2Norm_sq_eq_gridStep_sq_mul_norm_sq (L : ℝ) {N : ℕ} [NeZero N] (u : CellGrid N) :
    l2Norm L u ^ 2 = gridStep L N ^ 2 * ‖gridToEuclid N u‖ ^ 2 := by
  rw [l2Norm_sq, norm_sq_gridToEuclid]

/-- Separable quartic double-well vector potential
$F_M(U) = \frac{1}{4} \sum_{i=1}^M (U_i^2 - 1)^2$ on $\mathbb{R}^M$. -/
def doubleWellVec {M : ℕ} (U : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ i : Fin M, doubleWell (U i)

@[simp]
theorem doubleWellVec_apply {M : ℕ} (U : EuclideanSpace ℝ (Fin M)) :
    doubleWellVec U = ∑ i : Fin M, doubleWell (U i) := by
  delta doubleWellVec; rfl

/-- Matrix-form discrete energy $\Phi(U) = \frac{\varepsilon^2}{2} U^T A_J U + F_M(U)$ on
$\mathbb{R}^{N^2}$. -/
def matrixEnergy (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (U : EuclideanSpace ℝ (Fin (N * N))) : ℝ :=
  (ε ^ 2 / 2) * cellInner ((gridToEuclid N).symm U)
      (nonlocalMatrix L J *ᵥ (gridToEuclid N).symm U) +
    doubleWellVec U

/-- Matrix-form truncated discrete energy
$\Phi_K(U) = \frac{\varepsilon^2}{2} U^T A_J U + F_{K,M}(U)$ on $\mathbb{R}^{N^2}$. -/
def truncMatrixEnergy (L ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (U : EuclideanSpace ℝ (Fin (N * N))) : ℝ :=
  (ε ^ 2 / 2) * cellInner ((gridToEuclid N).symm U)
      (nonlocalMatrix L J *ᵥ (gridToEuclid N).symm U) +
    truncPotentialVec K U

theorem discreteEnergy_eq_gridStep_sq_mul_matrixEnergy (L ε : ℝ) {N : ℕ} [NeZero N]
    (J : VertexGrid N) (u : CellGrid N) :
    discreteEnergy L ε J u = gridStep L N ^ 2 * matrixEnergy L ε J (gridToEuclid N u) := by
  rw [discreteEnergy_def, l2Norm_sq]
  unfold matrixEnergy
  rw [LinearEquiv.symm_apply_apply]
  have hdw : doubleWellVec (gridToEuclid N u) =
      cellInner (fun p ↦ doubleWell (u p)) (oneCellGrid N) := by
    simp only [doubleWellVec_apply, gridToEuclid_apply, cellInner_def, oneCellGrid_apply, mul_one]
    exact Equiv.sum_comp (lexGridEquiv N) (fun p ↦ doubleWell (u p))
  have hnl : cellInner u (nonlocalMatrix L J *ᵥ u) =
      convOne L J * cellInner u u - cellInner u (gridConv L J u) := by
    simp only [cellInner_def, nonlocalMatrix_mulVec_eq, mul_sub, Finset.sum_sub_distrib]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hdw, hnl]; ring

theorem truncDiscreteEnergy_eq_gridStep_sq_mul_truncMatrixEnergy (L ε K : ℝ) {N : ℕ} [NeZero N]
    (J : VertexGrid N) (u : CellGrid N) :
    truncDiscreteEnergy L ε K J u =
      gridStep L N ^ 2 * truncMatrixEnergy L ε K J (gridToEuclid N u) := by
  rw [truncDiscreteEnergy_def, l2Norm_sq]
  unfold truncMatrixEnergy
  rw [LinearEquiv.symm_apply_apply]
  have htr : truncPotentialVec K (gridToEuclid N u) =
      cellInner (fun p ↦ truncPotential K (u p)) (oneCellGrid N) := by
    simp only [truncPotentialVec_apply, gridToEuclid_apply, cellInner_def, oneCellGrid_apply,
      mul_one]
    exact Equiv.sum_comp (lexGridEquiv N) (fun p ↦ truncPotential K (u p))
  have hnl : cellInner u (nonlocalMatrix L J *ᵥ u) =
      convOne L J * cellInner u u - cellInner u (gridConv L J u) := by
    simp only [cellInner_def, nonlocalMatrix_mulVec_eq, mul_sub, Finset.sum_sub_distrib]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [htr, hnl]; ring

/-- Zero-mean Euclidean subspace $\{U \in \mathbb{R}^{N^2} \mid \langle U, E_1 \rangle = 0\}$. -/
def zeroMeanEuclidSubspace (N : ℕ) [NeZero N] :
    Submodule ℝ (EuclideanSpace ℝ (Fin (N * N))) :=
  (zeroMeanSubspace N).map (gridToEuclid N).toLinearMap

@[simp]
theorem mem_zeroMeanEuclidSubspace_iff {N : ℕ} [NeZero N]
    {U : EuclideanSpace ℝ (Fin (N * N))} :
    U ∈ zeroMeanEuclidSubspace N ↔ (gridToEuclid N).symm U ∈ zeroMeanSubspace N := by
  delta zeroMeanEuclidSubspace
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro hU; exact ⟨(gridToEuclid N).symm U, hU, LinearEquiv.apply_symm_apply _ _⟩

/-- Dimension $d = N^2 - 1$ of the zero-mean subspace $\mathcal{M}_h^0$. -/
abbrev reducedDim (N : ℕ) [NeZero N] : ℕ :=
  Module.finrank ℝ (zeroMeanEuclidSubspace N)

/-- Orthogonal projection `CellGrid N →ₗ[ℝ] zeroMeanSubspace N` onto the zero-mean subspace. -/
def zeroMeanProj (N : ℕ) [NeZero N] : CellGrid N →ₗ[ℝ] zeroMeanSubspace N where
  toFun u :=
    ⟨fun p ↦ u p - cellInner u (oneCellGrid N) / ((N : ℝ) ^ 2), by
      rw [mem_zeroMeanSubspace_iff, cellInner_def]
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      simp only [oneCellGrid_apply, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
      have hcard : (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 := (sq (N : ℝ)).symm
      rw [hcard, mul_div_cancel₀ _ (pow_ne_zero 2 hN)]
      simp [cellInner_def]⟩
  map_add' u v := by
    ext p; simp only [Submodule.coe_add, Pi.add_apply, cellInner_add_left]; ring
  map_smul' c u := by
    ext p; simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      cellInner_smul_left]; ring

@[simp]
theorem zeroMeanProj_apply_val {N : ℕ} [NeZero N] (u : CellGrid N) (p : ZMod N × ZMod N) :
    (zeroMeanProj N u).1 p = u p - cellInner u (oneCellGrid N) / ((N : ℝ) ^ 2) := by
  delta zeroMeanProj; rfl

theorem zeroMeanProj_eq_self {N : ℕ} [NeZero N] {u : CellGrid N} (hu : u ∈ zeroMeanSubspace N) :
    (zeroMeanProj N u).1 = u := by
  funext p; rw [mem_zeroMeanSubspace_iff] at hu; simp [hu]

theorem cellInner_zeroMeanProj_right {N : ℕ} [NeZero N] (u : CellGrid N)
    {ψ : CellGrid N} (hψ : ψ ∈ zeroMeanSubspace N) :
    cellInner (zeroMeanProj N u).1 ψ = cellInner u ψ := by
  rw [mem_zeroMeanSubspace_iff] at hψ
  have h1 : cellInner (oneCellGrid N) ψ = 0 := by rwa [cellInner_comm]
  have hrew : (zeroMeanProj N u).1 = u + (-(cellInner u (oneCellGrid N) / ((N : ℝ) ^ 2))) •
      oneCellGrid N := by
    funext p; simp [sub_eq_add_neg]
  rw [hrew, cellInner_add_left, cellInner_smul_left, h1, mul_zero, add_zero]

theorem laplacianH_zeroMeanProj (L : ℝ) {N : ℕ} [NeZero N] (u : CellGrid N) :
    laplacianH L (zeroMeanProj N u).1 = laplacianH L u := by
  have hrew : (zeroMeanProj N u).1 = u - (cellInner u (oneCellGrid N) / ((N : ℝ) ^ 2)) •
      oneCellGrid N := by funext p; simp [sub_eq_add_neg]
  rw [hrew, laplacianH_sub, laplacianH_smul]
  funext p; simp

/-- Orthonormal coordinate representation `zeroMeanSubspace N →ₗ[ℝ] ℝ^{N^2 - 1}`. -/
def toReduced {N : ℕ} [NeZero N] (u : CellGrid N) : EuclideanSpace ℝ (Fin (reducedDim N)) :=
  (stdOrthonormalBasis ℝ (zeroMeanEuclidSubspace N)).repr
    ⟨gridToEuclid N (zeroMeanProj N u).1,
      (mem_zeroMeanEuclidSubspace_iff).mpr (by simp)⟩

/-- Reconstruction of a `CellGrid N` function with prescribed mass matching `u₀` from its
reduced zero-mean coordinates in $\mathbb{R}^{N^2 - 1}$. -/
def fromReduced {N : ℕ} [NeZero N] (u₀ : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) : CellGrid N :=
  (cellInner u₀ (oneCellGrid N) / ((N : ℝ) ^ 2)) • oneCellGrid N +
    (gridToEuclid N).symm ((stdOrthonormalBasis ℝ (zeroMeanEuclidSubspace N)).repr.symm y).1

theorem fromReduced_mem_zeroMean_sub {N : ℕ} [NeZero N]
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) :
    (gridToEuclid N).symm ((stdOrthonormalBasis ℝ (zeroMeanEuclidSubspace N)).repr.symm y).1 ∈
      zeroMeanSubspace N :=
  mem_zeroMeanEuclidSubspace_iff.mp
    ((stdOrthonormalBasis ℝ (zeroMeanEuclidSubspace N)).repr.symm y).2

theorem cellInner_fromReduced_oneCellGrid {N : ℕ} [NeZero N] (u₀ : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) :
    cellInner (fromReduced u₀ y) (oneCellGrid N) = cellInner u₀ (oneCellGrid N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hz := mem_zeroMeanSubspace_iff.mp (fromReduced_mem_zeroMean_sub y)
  unfold fromReduced
  rw [cellInner_add_left, cellInner_smul_left, hz, add_zero]
  have h1 : cellInner (oneCellGrid N) (oneCellGrid N) = (N : ℝ) ^ 2 := by
    simp [cellInner_def, Fintype.card_prod, ZMod.card, sq]
  rw [h1, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]

theorem toReduced_fromReduced {N : ℕ} [NeZero N] (u₀ : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) :
    toReduced (fromReduced u₀ y) = y := by
  set z := (gridToEuclid N).symm
    ((stdOrthonormalBasis ℝ (zeroMeanEuclidSubspace N)).repr.symm y).1
  have hproj : (zeroMeanProj N (fromReduced u₀ y)).1 = z := by
    have hm := cellInner_fromReduced_oneCellGrid u₀ y
    funext p
    rw [zeroMeanProj_apply_val, hm]
    simp [fromReduced, z]
  unfold toReduced
  have hsub :
      (⟨gridToEuclid N (zeroMeanProj N (fromReduced u₀ y)).1,
        (mem_zeroMeanEuclidSubspace_iff).mpr (by simp)⟩ :
          zeroMeanEuclidSubspace N) =
      (stdOrthonormalBasis ℝ (zeroMeanEuclidSubspace N)).repr.symm y := by
    apply Subtype.ext
    change gridToEuclid N (zeroMeanProj N (fromReduced u₀ y)).1 = _
    rw [hproj]
    simp [z]
  rw [hsub, LinearIsometryEquiv.apply_symm_apply]

theorem fromReduced_toReduced_of_mass_eq {N : ℕ} [NeZero N] {u₀ u : CellGrid N}
    (hm : cellInner u (oneCellGrid N) = cellInner u₀ (oneCellGrid N)) :
    fromReduced u₀ (toReduced u) = u := by
  unfold fromReduced toReduced
  rw [LinearIsometryEquiv.symm_apply_apply]
  change (cellInner u₀ (oneCellGrid N) / ((N : ℝ) ^ 2)) • oneCellGrid N +
    (gridToEuclid N).symm (gridToEuclid N (zeroMeanProj N u).1) = u
  rw [LinearEquiv.symm_apply_apply]
  funext p
  simp [hm]

@[simp]
theorem toReduced_zero {N : ℕ} [NeZero N] : toReduced (0 : CellGrid N) = 0 := by
  unfold toReduced
  have hz : (⟨gridToEuclid N (zeroMeanProj N 0).1,
      (mem_zeroMeanEuclidSubspace_iff).mpr (by simp)⟩ : zeroMeanEuclidSubspace N) = 0 := by
    apply Subtype.ext; simp [map_zero]
  rw [hz, map_zero]

theorem toReduced_add {N : ℕ} [NeZero N] (u v : CellGrid N) :
    toReduced (u + v) = toReduced u + toReduced v := by
  unfold toReduced
  rw [← map_add]
  congr 1; apply Subtype.ext; simp [map_add]

theorem toReduced_sub {N : ℕ} [NeZero N] (u v : CellGrid N) :
    toReduced (u - v) = toReduced u - toReduced v := by
  unfold toReduced
  rw [← map_sub]
  congr 1; apply Subtype.ext; simp [map_sub]

theorem toReduced_smul {N : ℕ} [NeZero N] (c : ℝ) (u : CellGrid N) :
    toReduced (c • u) = c • toReduced u := by
  unfold toReduced
  rw [← map_smul]
  congr 1; apply Subtype.ext; simp [map_smul]

theorem inner_toReduced {N : ℕ} [NeZero N] (u v : CellGrid N) :
    inner ℝ (toReduced u) (toReduced v) =
      cellInner (zeroMeanProj N u).1 (zeroMeanProj N v).1 := by
  unfold toReduced
  rw [LinearIsometryEquiv.inner_map_map]
  exact inner_gridToEuclid _ _

theorem norm_sq_toReduced {N : ℕ} [NeZero N] (u : CellGrid N) :
    ‖toReduced u‖ ^ 2 = cellInner (zeroMeanProj N u).1 (zeroMeanProj N u).1 := by
  rw [← real_inner_self_eq_norm_sq, inner_toReduced]

theorem norm_sq_toReduced_of_mem_zeroMeanSubspace {N : ℕ} [NeZero N] {u : CellGrid N}
    (hu : u ∈ zeroMeanSubspace N) :
    ‖toReduced u‖ ^ 2 = cellInner u u := by
  rw [norm_sq_toReduced, zeroMeanProj_eq_self hu]

theorem continuous_fromReduced {N : ℕ} [NeZero N] (u₀ : CellGrid N) :
    Continuous (fromReduced u₀) := by
  unfold fromReduced
  refine continuous_const.add ?_
  exact (gridToEuclid N).symm.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_subtype_val.comp
      (stdOrthonormalBasis ℝ (zeroMeanEuclidSubspace N)).repr.symm.continuous)

/-! ### Spectral Norm Bounds for $(-\Delta_h)^{-1}$ on $\mathcal{M}_h^0$ -/

/-- Uniform positive spectral bounds $0 < c_{\min} \le c_{\max}$ and operator norm bound
$C_{\mathrm{inv}} > 0$ for $(-\Delta_h)^{-1}$ on the zero-mean subspace $\mathcal{M}_h^0$. -/
theorem exists_invNegLaplacian_spectral_bounds {L : ℝ} (hL : 0 < L) (N : ℕ) [NeZero N] :
    ∃ (c_min c_max C_inv : ℝ), 0 < c_min ∧ 0 < c_max ∧ 0 < C_inv ∧
      ∀ ψ : CellGrid N, ψ ∈ zeroMeanSubspace N →
        c_min * ‖toReduced ψ‖ ^ 2 ≤ hMinus1Norm L hL ψ ^ 2 ∧
        hMinus1Norm L hL ψ ^ 2 ≤ c_max * ‖toReduced ψ‖ ^ 2 ∧
        ‖toReduced (invNegLaplacian L hL ψ)‖ ≤ C_inv * ‖toReduced ψ‖ := by
  set d := reducedDim N
  have hf_zero : ∀ y : EuclideanSpace ℝ (Fin d),
      fromReduced (0 : CellGrid N) y =
        (gridToEuclid N).symm
          ((stdOrthonormalBasis ℝ (zeroMeanEuclidSubspace N)).repr.symm y).1 := by
    intro y; simp [fromReduced, cellInner_def]
  let Tlin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun y ↦ toReduced (invNegLaplacian L hL (fromReduced 0 y))
      map_add' := fun y₁ y₂ ↦ by
        have hf_add : fromReduced (0 : CellGrid N) (y₁ + y₂) =
            fromReduced 0 y₁ + fromReduced 0 y₂ := by
          rw [hf_zero, hf_zero, hf_zero, map_add, Submodule.coe_add, map_add]
        have h1 : fromReduced (0 : CellGrid N) y₁ ∈ zeroMeanSubspace N := by
          rw [hf_zero]; exact fromReduced_mem_zeroMean_sub y₁
        have h2 : fromReduced (0 : CellGrid N) y₂ ∈ zeroMeanSubspace N := by
          rw [hf_zero]; exact fromReduced_mem_zeroMean_sub y₂
        have hsum := Submodule.add_mem _ h1 h2
        have hlin : invNegLaplacian L hL (fromReduced 0 y₁ + fromReduced 0 y₂) =
            invNegLaplacian L hL (fromReduced 0 y₁) +
              invNegLaplacian L hL (fromReduced 0 y₂) := by
          refine sub_eq_zero.mp ((negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace hL
            (Submodule.sub_mem _ (invNegLaplacian_mem_zeroMeanSubspace L hL _)
              (Submodule.add_mem _ (invNegLaplacian_mem_zeroMeanSubspace L hL _)
                (invNegLaplacian_mem_zeroMeanSubspace L hL _)))).mp ?_)
          funext p
          have ha := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hsum) p
          have hb := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL h1) p
          have hc := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL h2) p
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, laplacianH_sub,
            laplacianH_add] at ha hb hc ⊢
          linarith
        rw [hf_add, hlin, toReduced_add]
      map_smul' := fun r y ↦ by
        have hf_smul : fromReduced (0 : CellGrid N) (r • y) = r • fromReduced 0 y := by
          rw [hf_zero, hf_zero, map_smul, Submodule.coe_smul, map_smul]
        have hy : fromReduced (0 : CellGrid N) y ∈ zeroMeanSubspace N := by
          rw [hf_zero]; exact fromReduced_mem_zeroMean_sub y
        have hry : r • fromReduced (0 : CellGrid N) y ∈ zeroMeanSubspace N :=
          Submodule.smul_mem _ r hy
        have hlin : invNegLaplacian L hL (r • fromReduced 0 y) =
            r • invNegLaplacian L hL (fromReduced 0 y) := by
          refine sub_eq_zero.mp ((negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace hL
            (Submodule.sub_mem _ (invNegLaplacian_mem_zeroMeanSubspace L hL _)
              (Submodule.smul_mem _ r (invNegLaplacian_mem_zeroMeanSubspace L hL _)))).mp ?_)
          funext p
          have ha := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hry) p
          have hb := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hy) p
          simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply, laplacianH_sub,
            laplacianH_smul] at ha hb ⊢
          have hmul := congrArg (r * ·) hb
          linarith
        simp only [RingHom.id_apply]
        rw [hf_smul, hlin, toReduced_smul] }
  let Tclm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Tlin.toContinuousLinearMap
  have hT_apply : ∀ ψ : CellGrid N, ψ ∈ zeroMeanSubspace N →
      Tclm (toReduced ψ) = toReduced (invNegLaplacian L hL ψ) := by
    intro ψ hψ
    have hm : cellInner ψ (oneCellGrid N) = cellInner (0 : CellGrid N) (oneCellGrid N) := by
      rw [mem_zeroMeanSubspace_iff.mp hψ]; simp [cellInner_def]
    change toReduced (invNegLaplacian L hL (fromReduced 0 (toReduced ψ))) = _
    rw [fromReduced_toReduced_of_mass_eq hm]
  have hq_eq : ∀ ψ : CellGrid N, ψ ∈ zeroMeanSubspace N →
      hMinus1Norm L hL ψ ^ 2 =
        gridStep L N ^ 2 * inner ℝ (Tclm (toReduced ψ)) (toReduced ψ) := by
    intro ψ hψ
    rw [hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hψ, hT_apply ψ hψ, inner_toReduced,
      zeroMeanProj_eq_self (invNegLaplacian_mem_zeroMeanSubspace L hL ψ),
      zeroMeanProj_eq_self hψ]
  set C_inv : ℝ := ‖Tclm‖ + 1
  have hC_inv_pos : 0 < C_inv := by positivity
  set c_max : ℝ := gridStep L N ^ 2 * C_inv
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  have hc_max_pos : 0 < c_max := mul_pos hh_sq_pos hC_inv_pos
  by_cases hd0 : d = 0
  · refine ⟨1, c_max, C_inv, zero_lt_one, hc_max_pos, hC_inv_pos, fun ψ hψ ↦ ?_⟩
    have hy0 : toReduced ψ = 0 := by ext i; exact Fin.elim0 (hd0 ▸ i)
    have hinv0 : toReduced (invNegLaplacian L hL ψ) = 0 := by ext i; exact Fin.elim0 (hd0 ▸ i)
    rw [hq_eq ψ hψ, hy0, hinv0]
    simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ gridStep L N ^ 2 * inner ℝ (Tclm y) y
    have hq_cont : Continuous q :=
      continuous_const.mul (Tclm.continuous.inner continuous_id)
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
      ⟨EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd_pos⟩, by simp⟩
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hsphere_ne
        hq_cont.continuousOn
    have hy₀_norm : ‖y₀‖ = 1 := by simpa using hy₀_mem
    have hy₀_pos : 0 < q y₀ := by
      set ψ₀ := fromReduced (0 : CellGrid N) y₀
      have hψ₀_mem : ψ₀ ∈ zeroMeanSubspace N := by
        rw [show ψ₀ = fromReduced 0 y₀ from rfl, hf_zero]
        exact fromReduced_mem_zeroMean_sub y₀
      have hto : toReduced ψ₀ = y₀ := toReduced_fromReduced 0 y₀
      have hq_val : q y₀ = hMinus1Norm L hL ψ₀ ^ 2 := by
        rw [hq_eq ψ₀ hψ₀_mem, hto]
      rw [hq_val]
      by_contra hle
      push Not at hle
      have hsq0 : hMinus1Norm L hL ψ₀ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      rw [hMinus1Norm_sq_eq_h1SemiNorm_invNegLaplacian L hL hψ₀_mem] at hsq0
      have hgrad0 : gradInner L (invNegLaplacian L hL ψ₀) (invNegLaplacian L hL ψ₀) = 0 := by
        rw [h1SemiNorm_sq] at hsq0
        exact (mul_eq_zero.mp hsq0).resolve_left hh_sq_pos.ne'
      have hlap0 : (fun p ↦ -laplacianH L (invNegLaplacian L hL ψ₀) p) = 0 := by
        have hmem_inv := invNegLaplacian_mem_zeroMeanSubspace L hL ψ₀
        have hzero_inv : invNegLaplacian L hL ψ₀ = 0 := by
          by_contra hne_inv
          rw [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum] at hgrad0
          have hx0 : ∑ p, gradX L (invNegLaplacian L hL ψ₀) p *
              gradX L (invNegLaplacian L hL ψ₀) p = 0 :=
            le_antisymm (by linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦
              mul_self_nonneg (gradY L (invNegLaplacian L hL ψ₀) p)])
              (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _)
          have hy0' : ∑ p, gradY L (invNegLaplacian L hL ψ₀) p *
              gradY L (invNegLaplacian L hL ψ₀) p = 0 := by linarith
          have hx_pt : ∀ p, gradX L (invNegLaplacian L hL ψ₀) p = 0 := fun p ↦
            mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
              mul_self_nonneg _).mp hx0 p (Finset.mem_univ p))
          have hy_pt : ∀ p, gradY L (invNegLaplacian L hL ψ₀) p = 0 := fun p ↦
            mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
              mul_self_nonneg _).mp hy0' p (Finset.mem_univ p))
          have hlap_pt : (fun p ↦ -laplacianH L (invNegLaplacian L hL ψ₀) p) = 0 := by
            funext p
            simp only [Pi.zero_apply, laplacianH_apply, diffX_apply, diffY_apply]
            rw [hx_pt p, hx_pt (p.1 - 1, p.2), hy_pt p, hy_pt (p.1, p.2 - 1)]
            ring
          exact hne_inv ((negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace hL hmem_inv).mp hlap_pt)
        funext p; simp [hzero_inv]
      have hψ₀_zero : ψ₀ = 0 := by
        rw [negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hψ₀_mem] at hlap0
        exact hlap0
      have hy₀_zero : y₀ = 0 := by rw [← hto, hψ₀_zero, toReduced_zero]
      rw [hy₀_zero, norm_zero] at hy₀_norm
      exact zero_ne_one hy₀_norm
    refine ⟨q y₀, c_max, C_inv, hy₀_pos, hc_max_pos, hC_inv_pos, fun ψ hψ ↦ ?_⟩
    set y := toReduced ψ
    have hnorm_inv : ‖toReduced (invNegLaplacian L hL ψ)‖ ≤ C_inv * ‖y‖ := by
      rw [← hT_apply ψ hψ]
      calc ‖Tclm y‖ ≤ ‖Tclm‖ * ‖y‖ := Tclm.le_opNorm y
        _ ≤ C_inv * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith [C_inv]) (norm_nonneg y)
    have hupper : hMinus1Norm L hL ψ ^ 2 ≤ c_max * ‖y‖ ^ 2 := by
      rw [hq_eq ψ hψ]
      calc gridStep L N ^ 2 * inner ℝ (Tclm y) y
          ≤ gridStep L N ^ 2 * (‖Tclm y‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hh_sq_pos.le
        _ ≤ gridStep L N ^ 2 * ((C_inv * ‖y‖) * ‖y‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by rw [hT_apply ψ hψ]; exact hnorm_inv) (norm_nonneg y))
              hh_sq_pos.le
        _ = c_max * ‖y‖ ^ 2 := by simp only [c_max]; ring
    have hlower : q y₀ * ‖y‖ ^ 2 ≤ hMinus1Norm L hL ψ ^ 2 := by
      by_cases hy_zero : y = 0
      · rw [hy_zero]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]
        exact sq_nonneg _
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_zero
        set u_unit := ‖y‖⁻¹ • y
        have hu_mem : u_unit ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          simp [u_unit, norm_smul, inv_mul_cancel₀ hy_pos.ne']
        have hmin_u : q y₀ ≤ q u_unit := hy₀_min hu_mem
        have hq_homog : q u_unit = (‖y‖ ^ 2)⁻¹ * q y := by
          simp only [q, u_unit, map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hq_homog] at hmin_u
        have hmul := mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖y‖)
        have hrhs : (‖y‖ ^ 2)⁻¹ * q y * ‖y‖ ^ 2 = q y := by field_simp [hy_pos.ne']
        rw [hrhs] at hmul
        rwa [hq_eq ψ hψ]
    exact ⟨hlower, hupper, hnorm_inv⟩

/-! ### Reduced Energies, Exact Gradients, Real-Analyticity, and Semi-Algebraicity -/

/-- Reduced energy $\tilde{\Phi}(\tilde{U}) = \Phi(u_{\mathrm{mean}} + Q_\perp \tilde{U})$ on
$\mathbb{R}^{N^2 - 1}$ for the double-well potential. -/
def reducedEnergy (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u₀ : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) : ℝ :=
  matrixEnergy L ε J (gridToEuclid N (fromReduced u₀ y))

/-- Reduced energy $\tilde{\Phi}_K(\tilde{U}) = \Phi_K(u_{\mathrm{mean}} + Q_\perp \tilde{U})$ on
$\mathbb{R}^{N^2 - 1}$ for the truncated potential $F_K$. -/
def truncReducedEnergy (L ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u₀ : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) : ℝ :=
  truncMatrixEnergy L ε K J (gridToEuclid N (fromReduced u₀ y))

theorem discreteEnergy_eq_gridStep_sq_mul_reducedEnergy (L ε : ℝ) {N : ℕ} [NeZero N]
    (J : VertexGrid N) {u₀ u : CellGrid N}
    (hm : cellInner u (oneCellGrid N) = cellInner u₀ (oneCellGrid N)) :
    discreteEnergy L ε J u = gridStep L N ^ 2 * reducedEnergy L ε J u₀ (toReduced u) := by
  unfold reducedEnergy
  rw [fromReduced_toReduced_of_mass_eq hm, ← discreteEnergy_eq_gridStep_sq_mul_matrixEnergy]

theorem truncDiscreteEnergy_eq_gridStep_sq_mul_truncReducedEnergy (L ε K : ℝ) {N : ℕ} [NeZero N]
    (J : VertexGrid N) {u₀ u : CellGrid N}
    (hm : cellInner u (oneCellGrid N) = cellInner u₀ (oneCellGrid N)) :
    truncDiscreteEnergy L ε K J u =
      gridStep L N ^ 2 * truncReducedEnergy L ε K J u₀ (toReduced u) := by
  unfold truncReducedEnergy
  rw [fromReduced_toReduced_of_mass_eq hm,
    ← truncDiscreteEnergy_eq_gridStep_sq_mul_truncMatrixEnergy]

/-- Continuous linear map extracting coordinate `p` of the zero-mean grid component of `y`. -/
def fromReducedCoordLinear {N : ℕ} [NeZero N] (p : ZMod N × ZMod N) :
    EuclideanSpace ℝ (Fin (reducedDim N)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦
        (gridToEuclid N).symm
          ((stdOrthonormalBasis ℝ (zeroMeanEuclidSubspace N)).repr.symm y).1 p
      map_add' := fun y₁ y₂ ↦ by
        rw [map_add, Submodule.coe_add, map_add]; rfl
      map_smul' := fun c y ↦ by
        rw [map_smul, Submodule.coe_smul, map_smul]; rfl }

theorem fromReduced_apply_eq {N : ℕ} [NeZero N] (u₀ : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) (p : ZMod N × ZMod N) :
    fromReduced u₀ y p =
      cellInner u₀ (oneCellGrid N) / ((N : ℝ) ^ 2) + fromReducedCoordLinear p y := by
  simp [fromReduced, fromReducedCoordLinear]

theorem analyticOnNhd_finset_sum_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (g : ι → E → ℝ)
    (hg : ∀ i ∈ s, AnalyticOnNhd ℝ (g i) Set.univ) :
    AnalyticOnNhd ℝ (fun x ↦ ∑ i ∈ s, g i x) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ ↦ (0 : ℝ)) _)
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, g i x) =
        fun x ↦ g a x + ∑ i ∈ s, g i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- The reduced double-well energy $\tilde{\Phi}$ is real-analytic everywhere on
$\mathbb{R}^{N^2 - 1}$. -/
theorem analyticOnNhd_reducedEnergy (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u₀ : CellGrid N) :
    AnalyticOnNhd ℝ (reducedEnergy L ε J u₀) Set.univ := by
  have hcoord : ∀ p : ZMod N × ZMod N,
      AnalyticOnNhd ℝ (fun y ↦ fromReduced u₀ y p) Set.univ := fun p ↦ by
    have heq : (fun y ↦ fromReduced u₀ y p) =
        fun y ↦ cellInner u₀ (oneCellGrid N) / ((N : ℝ) ^ 2) + fromReducedCoordLinear p y :=
      funext (fun y ↦ fromReduced_apply_eq u₀ y p)
    rw [heq]
    exact analyticOnNhd_const.add ((fromReducedCoordLinear p).analyticOnNhd Set.univ)
  have hrew : reducedEnergy L ε J u₀ =
      fun y ↦
        (ε ^ 2 / 2) *
          (∑ p : ZMod N × ZMod N, ∑ p' : ZMod N × ZMod N,
            nonlocalMatrix L J p p' * fromReduced u₀ y p * fromReduced u₀ y p') +
        ∑ i : Fin (N * N), (1 / 4 : ℝ) * (fromReduced u₀ y (lexGridEquiv N i) ^ 2 - 1) ^ 2 := by
    funext y
    unfold reducedEnergy matrixEnergy
    rw [LinearEquiv.symm_apply_apply]
    simp only [doubleWellVec_apply, gridToEuclid_apply, doubleWell_apply, cellInner_def,
      Matrix.mulVec, dotProduct]
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p' _ ↦ by ring
  rw [hrew]
  refine (analyticOnNhd_const.mul ?_).add ?_
  · refine analyticOnNhd_finset_sum_fun Finset.univ _ fun p _ ↦
      analyticOnNhd_finset_sum_fun Finset.univ _ fun p' _ ↦ ?_
    exact (analyticOnNhd_const.mul (hcoord p)).mul (hcoord p')
  · refine analyticOnNhd_finset_sum_fun Finset.univ _ fun i _ ↦ ?_
    exact analyticOnNhd_const.mul
      (((hcoord (lexGridEquiv N i)).pow 2).sub analyticOnNhd_const |>.pow 2)

private lemma hasFDerivAt_finset_sum_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (g : ι → E → ℝ) (g' : ι → E →L[ℝ] ℝ) (x : E)
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun z ↦ ∑ i ∈ s, g i z) (∑ i ∈ s, g' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (hasFDerivAt_const (0 : ℝ) x)
  | insert a s ha ih =>
    have hrew : (fun z ↦ ∑ i ∈ insert a s, g i z) = fun z ↦ g a z + ∑ i ∈ s, g i z := by
      funext z; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_potentialReducedEnergy (L ε : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J) (u₀ : CellGrid N) (f f' : ℝ → ℝ)
    (hf : ∀ r, HasDerivAt f (f' r) r)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) :
    HasGradientAt
      (fun z ↦
        (ε ^ 2 / 2) * cellInner (fromReduced u₀ z) (nonlocalMatrix L J *ᵥ fromReduced u₀ z) +
          ∑ i : Fin (N * N), f (fromReduced u₀ z (lexGridEquiv N i)))
      (toReduced (fun p ↦ f' (fromReduced u₀ y p) +
        ε ^ 2 * convOne L J * fromReduced u₀ y p -
        ε ^ 2 * gridConv L J (fromReduced u₀ y) p)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set u := fromReduced u₀ y
  let L_coord : ZMod N × ZMod N → EuclideanSpace ℝ (Fin (reducedDim N)) →L[ℝ] ℝ :=
    fromReducedCoordLinear
  have hfd_coord : ∀ p, HasFDerivAt (fun z ↦ fromReduced u₀ z p) (L_coord p) y := fun p ↦ by
    have heq : (fun z ↦ fromReduced u₀ z p) =
        fun z ↦ cellInner u₀ (oneCellGrid N) / ((N : ℝ) ^ 2) + L_coord p z :=
      funext (fun z ↦ fromReduced_apply_eq u₀ z p)
    rw [heq]
    exact ((hasFDerivAt_const _ y).add (L_coord p).hasFDerivAt).congr_fderiv (zero_add _)
  have hfd_pot : ∀ p, HasFDerivAt (fun z ↦ f (fromReduced u₀ z p))
      (f' (u p) • L_coord p) y := fun p ↦
    (hf (u p)).comp_hasFDerivAt y (hfd_coord p)
  have hfd_quad : ∀ p p' : ZMod N × ZMod N,
      HasFDerivAt (fun z ↦ nonlocalMatrix L J p p' * fromReduced u₀ z p * fromReduced u₀ z p')
        (nonlocalMatrix L J p p' •
          (fromReduced u₀ y p • L_coord p' + fromReduced u₀ y p' • L_coord p)) y := by
    intro p p'
    have hsmul := ((hfd_coord p).mul (hfd_coord p')).const_mul (nonlocalMatrix L J p p')
    have heq_fn :
        (fun z ↦ nonlocalMatrix L J p p' * fromReduced u₀ z p * fromReduced u₀ z p') =
        fun z ↦ nonlocalMatrix L J p p' * (fromReduced u₀ z p * fromReduced u₀ z p') := by
      funext z; ring
    rw [heq_fn]
    refine hsmul.congr_fderiv ?_
    ext v; simp
  have hrew :
      (fun z ↦
        (ε ^ 2 / 2) * cellInner (fromReduced u₀ z) (nonlocalMatrix L J *ᵥ fromReduced u₀ z) +
          ∑ i : Fin (N * N), f (fromReduced u₀ z (lexGridEquiv N i))) =
      fun z ↦
        (ε ^ 2 / 2) *
          (∑ p : ZMod N × ZMod N, ∑ p' : ZMod N × ZMod N,
            nonlocalMatrix L J p p' * fromReduced u₀ z p * fromReduced u₀ z p') +
        ∑ p : ZMod N × ZMod N, f (fromReduced u₀ z p) := by
    funext z
    simp only [cellInner_def, Matrix.mulVec, dotProduct]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p' _ ↦ by ring
    · exact Equiv.sum_comp (lexGridEquiv N) (fun p ↦ f (fromReduced u₀ z p))
  rw [hrew]
  have hfd_total := ((hasFDerivAt_finset_sum_fun Finset.univ _ _ y fun p _ ↦
      hasFDerivAt_finset_sum_fun Finset.univ _ _ y fun p' _ ↦ hfd_quad p p').const_mul
      (ε ^ 2 / 2)).add
      (hasFDerivAt_finset_sum_fun Finset.univ _ _ y fun p _ ↦ hfd_pot p)
  refine hfd_total.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply]
  set ψ : CellGrid N :=
    (gridToEuclid N).symm ((stdOrthonormalBasis ℝ (zeroMeanEuclidSubspace N)).repr.symm v).1
  have hψ_mem : ψ ∈ zeroMeanSubspace N := fromReduced_mem_zeroMean_sub v
  have hL_apply : ∀ p, L_coord p v = ψ p := fun _ ↦ rfl
  have hto_v : toReduced ψ = v := by
    have hv_eq : ψ = fromReduced 0 v := by simp [fromReduced, cellInner_def, ψ]
    rw [hv_eq, toReduced_fromReduced]
  simp only [add_apply, sum_apply, smul_apply, hL_apply, smul_eq_mul]
  rw [← hto_v, inner_toReduced, zeroMeanProj_eq_self hψ_mem,
    cellInner_zeroMeanProj_right _ hψ_mem]
  have hsymm : ∀ p p', nonlocalMatrix L J p' p = nonlocalMatrix L J p p' := fun p p' ↦ by
    simpa using congrFun (congrFun (nonlocalMatrix_isSymm L hJ_even) p) p'
  have hquad_sum :
      ∑ p : ZMod N × ZMod N, ∑ p' : ZMod N × ZMod N,
        nonlocalMatrix L J p p' * (u p * ψ p' + u p' * ψ p) =
      2 * ∑ p : ZMod N × ZMod N, (nonlocalMatrix L J *ᵥ u) p * ψ p := by
    have hsplit :
        ∑ p, ∑ p', nonlocalMatrix L J p p' * (u p * ψ p' + u p' * ψ p) =
          (∑ p, ∑ p', nonlocalMatrix L J p p' * u p * ψ p') +
            ∑ p, ∑ p', nonlocalMatrix L J p p' * u p' * ψ p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p' _ ↦ by ring
    have hswap :
        ∑ p, ∑ p', nonlocalMatrix L J p p' * u p * ψ p' =
          ∑ p, ∑ p', nonlocalMatrix L J p p' * u p' * ψ p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun p _ ↦ by rw [hsymm p' p]
    rw [hsplit, hswap]
    have hmv : ∀ p, ∑ p', nonlocalMatrix L J p p' * u p' * ψ p =
        (nonlocalMatrix L J *ᵥ u) p * ψ p := fun p ↦ by
      simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    simp_rw [hmv]; ring
  change (ε ^ 2 / 2) * (∑ p, ∑ p', nonlocalMatrix L J p p' * (u p * ψ p' + u p' * ψ p)) +
      ∑ p, f' (u p) * ψ p = cellInner _ ψ
  rw [hquad_sum, cellInner_def]
  simp only [nonlocalMatrix_mulVec_eq]
  have hscale :
      (ε ^ 2 / 2) * (2 * ∑ p, (convOne L J * u p - gridConv L J u p) * ψ p) =
        ∑ p, ε ^ 2 * (convOne L J * u p - gridConv L J u p) * ψ p := by
    calc (ε ^ 2 / 2) * (2 * ∑ p, (convOne L J * u p - gridConv L J u p) * ψ p)
        = ε ^ 2 * ∑ p, (convOne L J * u p - gridConv L J u p) * ψ p := by ring
      _ = ∑ p, ε ^ 2 * (convOne L J * u p - gridConv L J u p) * ψ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hscale, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- For an even periodic kernel $J$, the Euclidean gradient of $\tilde{\Phi}$ on
$\mathbb{R}^{N^2 - 1}$ is the reduced zero-mean projection of `chemPotential`. -/
theorem hasGradientAt_reducedEnergy (L ε : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J) (u₀ : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) :
    HasGradientAt (reducedEnergy L ε J u₀)
      (toReduced (chemPotential L ε J (fromReduced u₀ y))) y := by
  have heq : reducedEnergy L ε J u₀ =
      fun z ↦
        (ε ^ 2 / 2) * cellInner (fromReduced u₀ z) (nonlocalMatrix L J *ᵥ fromReduced u₀ z) +
          ∑ i : Fin (N * N), doubleWell (fromReduced u₀ z (lexGridEquiv N i)) := by
    funext z; unfold reducedEnergy matrixEnergy; rw [LinearEquiv.symm_apply_apply]; rfl
  rw [heq]
  exact hasGradientAt_potentialReducedEnergy L ε hJ_even u₀ doubleWell (fun r ↦ r ^ 3 - r)
    hasDerivAt_doubleWell y

theorem gradient_reducedEnergy (L ε : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J) (u₀ : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) :
    gradient (reducedEnergy L ε J u₀) y =
      toReduced (chemPotential L ε J (fromReduced u₀ y)) :=
  (hasGradientAt_reducedEnergy L ε hJ_even u₀ y).gradient

/-- For $K > 1$, the reduced truncated energy $\tilde{\Phi}_K$ is $C^2$ on
$\mathbb{R}^{N^2 - 1}$. -/
theorem contDiff_truncReducedEnergy (L ε : ℝ) {K : ℝ} (hK : 1 < K) {N : ℕ} [NeZero N]
    (J : VertexGrid N) (u₀ : CellGrid N) :
    ContDiff ℝ 2 (truncReducedEnergy L ε K J u₀) := by
  have hcoord : ∀ p : ZMod N × ZMod N,
      ContDiff ℝ 2 (fun y ↦ fromReduced u₀ y p) := fun p ↦ by
    have heq : (fun y ↦ fromReduced u₀ y p) =
        fun y ↦ cellInner u₀ (oneCellGrid N) / ((N : ℝ) ^ 2) + fromReducedCoordLinear p y :=
      funext (fun y ↦ fromReduced_apply_eq u₀ y p)
    rw [heq]
    exact contDiff_const.add (fromReducedCoordLinear p).contDiff
  have hrew : truncReducedEnergy L ε K J u₀ =
      fun y ↦
        (ε ^ 2 / 2) *
          (∑ p : ZMod N × ZMod N, ∑ p' : ZMod N × ZMod N,
            nonlocalMatrix L J p p' * fromReduced u₀ y p * fromReduced u₀ y p') +
        ∑ i : Fin (N * N), truncPotential K (fromReduced u₀ y (lexGridEquiv N i)) := by
    funext y
    unfold truncReducedEnergy truncMatrixEnergy
    rw [LinearEquiv.symm_apply_apply]
    simp only [truncPotentialVec_apply, gridToEuclid_apply, cellInner_def, Matrix.mulVec,
      dotProduct]
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p' _ ↦ by ring
  rw [hrew]
  refine (contDiff_const.mul ?_).add ?_
  · exact ContDiff.sum fun p _ ↦ ContDiff.sum fun p' _ ↦
      (contDiff_const.mul (hcoord p)).mul (hcoord p')
  · exact ContDiff.sum fun i _ ↦ (contDiff_truncPotential hK).comp (hcoord _)

/-- For $K > 1$ and an even periodic kernel $J$, the Euclidean gradient of $\tilde{\Phi}_K$ on
$\mathbb{R}^{N^2 - 1}$ is the reduced zero-mean projection of `truncChemPotential`. -/
theorem hasGradientAt_truncReducedEnergy (L ε : ℝ) {K : ℝ} (hK : 1 < K) {N : ℕ} [NeZero N]
    {J : VertexGrid N} (hJ_even : IsEvenVertex J) (u₀ : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) :
    HasGradientAt (truncReducedEnergy L ε K J u₀)
      (toReduced (truncChemPotential L ε K J (fromReduced u₀ y))) y := by
  have heq : truncReducedEnergy L ε K J u₀ =
      fun z ↦
        (ε ^ 2 / 2) * cellInner (fromReduced u₀ z) (nonlocalMatrix L J *ᵥ fromReduced u₀ z) +
          ∑ i : Fin (N * N), truncPotential K (fromReduced u₀ z (lexGridEquiv N i)) := by
    funext z
    unfold truncReducedEnergy truncMatrixEnergy
    rw [LinearEquiv.symm_apply_apply]
    simp only [truncPotentialVec_apply, gridToEuclid_apply]
  rw [heq]
  exact hasGradientAt_potentialReducedEnergy L ε hJ_even u₀ (truncPotential K)
    (truncPotentialDeriv K) (hasDerivAt_truncPotential hK) y

theorem gradient_truncReducedEnergy (L ε : ℝ) {K : ℝ} (hK : 1 < K) {N : ℕ} [NeZero N]
    {J : VertexGrid N} (hJ_even : IsEvenVertex J) (u₀ : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) :
    gradient (truncReducedEnergy L ε K J u₀) y =
      toReduced (truncChemPotential L ε K J (fromReduced u₀ y)) :=
  (hasGradientAt_truncReducedEnergy L ε hK hJ_even u₀ y).gradient

/-- Composition of `truncPotential K` with a multivariate polynomial is semi-algebraic. -/
theorem isSemialgebraicEReal_truncPotential_comp_eval (K : ℝ) {m : ℕ}
    (P : MvPolynomial (Fin m) ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin m → ℝ ↦ (truncPotential K (MvPolynomial.eval x P) : EReal)) := by
  refine VariationalAnalysis.isSemialgebraicEReal_coe ?_
  rw [← TauCeti.isSemialgebraicOn_univ]
  open MvPolynomial in
  let p₁ : MvPolynomial (Fin m) ℝ :=
    C ((3 * K ^ 2 - 1) / 2) * P ^ 2 - C (2 * K ^ 3) * P + C ((1 / 4 : ℝ) * (3 * K ^ 4 + 1))
  let p₂ : MvPolynomial (Fin m) ℝ := C (1 / 4 : ℝ) * (P ^ 2 - 1) ^ 2
  let p₃ : MvPolynomial (Fin m) ℝ :=
    C ((3 * K ^ 2 - 1) / 2) * P ^ 2 + C (2 * K ^ 3) * P + C ((1 / 4 : ℝ) * (3 * K ^ 4 + 1))
  let s₁ : Set (Fin m → ℝ) := {x | eval x (C K) < eval x P}
  let s₂ : Set (Fin m → ℝ) := {x | eval x (C (-K)) ≤ eval x P}
  have hs₁ : TauCeti.IsSemialgebraic s₁ := TauCeti.isSemialgebraic_eval_lt _ _
  have hs₂ : TauCeti.IsSemialgebraic s₂ := TauCeti.isSemialgebraic_eval_le _ _
  refine TauCeti.IsSemialgebraicOn.glue (s := Set.univ) (t := s₁)
    ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · refine (TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ p₁)
      (TauCeti.isSemialgebraic_univ.inter hs₁)).congr fun x hx ↦ ?_
    ext ⟨⟩
    have hgt : K < eval x P := by simpa [s₁] using hx.2
    simp [truncPotential_apply, hgt, p₁]
  · refine TauCeti.IsSemialgebraicOn.glue (s := Set.univ \ s₁) (t := s₂) ?_ ?_
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · refine (TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ p₂)
        ((TauCeti.isSemialgebraic_univ.sdiff hs₁).inter hs₂)).congr fun x hx ↦ ?_
      ext ⟨⟩
      have hgt : ¬ K < eval x P := by simpa [s₁] using hx.1.2
      have hge : -K ≤ eval x P := by simpa [s₂] using hx.2
      simp [truncPotential_apply, hgt, hge, p₂]
    · refine (TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ p₃)
        ((TauCeti.isSemialgebraic_univ.sdiff hs₁).sdiff hs₂)).congr fun x hx ↦ ?_
      ext ⟨⟩
      have hgt : ¬ K < eval x P := by simpa [s₁] using hx.1.2
      have hge : ¬ -K ≤ eval x P := by simpa [s₂] using hx.2
      simp [truncPotential_apply, hgt, hge, p₃]

theorem isSemialgebraicMap_of_isSemialgebraicEReal {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ (f x : EReal))) :
    TauCeti.IsSemialgebraicMap (fun (x : Fin m → ℝ) (_ : Unit) ↦ f x) := by
  rw [TauCeti.isSemialgebraicMap_def]
  have hset : TauCeti.IsSemialgebraic {z : Fin (m + 1) → ℝ | f (Fin.init z) = z (Fin.last m)} := by
    simpa only [EReal.coe_eq_coe_iff] using (VariationalAnalysis.isSemialgebraicEReal_iff.1 hf).2
  let e : Fin (m + 1) ≃ Fin m ⊕ Unit :=
    (finSumFinEquiv (m := m) (n := 1)).symm.trans
      ((Equiv.refl (Fin m)).sumCongr finOneEquiv)
  have hpre := (TauCeti.isSemialgebraic_preimage_comp_equiv (s :=
    {z : Fin (m + 1) → ℝ | f (Fin.init z) = z (Fin.last m)}) e).2 hset
  convert hpre using 1
  ext w
  rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
  simp only [Set.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
  have hinit : Fin.init (w ∘ e) = w ∘ Sum.inl := by ext i; simp [Fin.init, e]
  have hlast : e (Fin.last m) = Sum.inr () := by
    have h1 : (finSumFinEquiv (m := m) (n := 1)) (Sum.inr 0) = Fin.last m := by
      ext; simp [finSumFinEquiv_apply_right, Fin.natAdd]
    simp [e, ← h1]
  rw [hinit, hlast]

theorem isSemialgebraicEReal_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → (Fin m → ℝ) → ℝ)
    (hg : ∀ i ∈ s, VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ (g i x : EReal))) :
    VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ ((∑ i ∈ s, g i x : ℝ) : EReal)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, EReal.coe_zero] using
      VariationalAnalysis.isSemialgebraicEReal_const (n := m) 0
  | insert a s ha ih =>
    have hrew : (fun x : Fin m → ℝ ↦ ((∑ i ∈ insert a s, g i x : ℝ) : EReal)) =
        fun x : Fin m → ℝ ↦ (g a x : EReal) + ((∑ i ∈ s, g i x : ℝ) : EReal) := by
      ext x; rw [Finset.sum_insert ha, EReal.coe_add]
    rw [hrew]
    exact VariationalAnalysis.isSemialgebraicEReal_add
      (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Multivariate polynomial representing `y ↦ fromReduced u₀ y p` on `Fin (reducedDim N) → ℝ`. -/
def fromReducedCoordPoly {N : ℕ} [NeZero N] (u₀ : CellGrid N) (p : ZMod N × ZMod N) :
    MvPolynomial (Fin (reducedDim N)) ℝ :=
  MvPolynomial.C (cellInner u₀ (oneCellGrid N) / ((N : ℝ) ^ 2)) +
    ∑ j : Fin (reducedDim N),
      MvPolynomial.C (fromReducedCoordLinear p (EuclideanSpace.single j 1)) * MvPolynomial.X j

theorem eval_fromReducedCoordPoly {N : ℕ} [NeZero N] (u₀ : CellGrid N) (p : ZMod N × ZMod N)
    (x : Fin (reducedDim N) → ℝ) :
    MvPolynomial.eval x (fromReducedCoordPoly u₀ p) = fromReduced u₀ (WithLp.toLp 2 x) p := by
  rw [fromReduced_apply_eq]
  unfold fromReducedCoordPoly
  simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]
  congr 1
  have hx : WithLp.toLp 2 x = ∑ j : Fin (reducedDim N), x j • EuclideanSpace.single j 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The reduced truncated energy $\tilde{\Phi}_K$ is semi-algebraic on $\mathbb{R}^{N^2 - 1}$. -/
theorem isSemialgebraicEReal_truncReducedEnergy (L ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u₀ : CellGrid N) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (reducedDim N) → ℝ ↦
        (truncReducedEnergy L ε K J u₀ (WithLp.toLp 2 x) : EReal)) := by
  let P_quad : MvPolynomial (Fin (reducedDim N)) ℝ :=
    MvPolynomial.C (ε ^ 2 / 2) *
      ∑ p : ZMod N × ZMod N, ∑ p' : ZMod N × ZMod N,
        MvPolynomial.C (nonlocalMatrix L J p p') *
          fromReducedCoordPoly u₀ p * fromReducedCoordPoly u₀ p'
  have hquad : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (reducedDim N) → ℝ ↦ (MvPolynomial.eval x P_quad : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P_quad
  have htr : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (reducedDim N) → ℝ ↦
        ((∑ p : ZMod N × ZMod N,
          truncPotential K (MvPolynomial.eval x (fromReducedCoordPoly u₀ p)) : ℝ) : EReal)) :=
    isSemialgebraicEReal_finset_sum Finset.univ _ fun p _ ↦
      isSemialgebraicEReal_truncPotential_comp_eval K (fromReducedCoordPoly u₀ p)
  have hsum := VariationalAnalysis.isSemialgebraicEReal_add hquad htr
  have heq :
      (fun x : Fin (reducedDim N) → ℝ ↦
        (MvPolynomial.eval x P_quad : EReal) +
          ((∑ p : ZMod N × ZMod N,
            truncPotential K (MvPolynomial.eval x (fromReducedCoordPoly u₀ p)) : ℝ) : EReal)) =
      fun x : Fin (reducedDim N) → ℝ ↦
        (truncReducedEnergy L ε K J u₀ (WithLp.toLp 2 x) : EReal) := by
    ext x
    rw [← EReal.coe_add]
    congr 1
    unfold truncReducedEnergy truncMatrixEnergy
    rw [LinearEquiv.symm_apply_apply]
    simp only [P_quad, map_mul, MvPolynomial.eval_C, map_sum, eval_fromReducedCoordPoly,
      truncPotentialVec_apply, gridToEuclid_apply, cellInner_def, Matrix.mulVec, dotProduct]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p' _ ↦ by ring
    · exact (Equiv.sum_comp (lexGridEquiv N)
        (fun p ↦ truncPotential K (fromReduced u₀ (WithLp.toLp 2 x) p))).symm
  rwa [heq] at hsum

theorem isSemialgebraicMap_truncReducedEnergy (L ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u₀ : CellGrid N) :
    TauCeti.IsSemialgebraicMap
      (fun (x : Fin (reducedDim N) → ℝ) (_ : Unit) ↦
        truncReducedEnergy L ε K J u₀ (WithLp.toLp 2 x)) :=
  isSemialgebraicMap_of_isSemialgebraicEReal (isSemialgebraicEReal_truncReducedEnergy L ε K J u₀)

/-! ### Variational Existence and Uniqueness on Mass-Conserving Grid Hyperplanes -/

/-- Coercive strictly monotone variational principle on the mass-conserving hyperplane
$\mathcal{M}_h^* = \{z \mid (z \| \mathbf{1}) = (u_0 \| \mathbf{1})\}$: if $G$ is continuous,
coercive on $u_0 + \mathcal{M}_h^0$, and has directional derivative
$h^2 (\mathrm{gradG}(z) \| \psi)$ along $\mathcal{M}_h^0$ with strictly monotone $\mathrm{gradG}$,
then $G$ has a unique critical point (satisfying $\Delta_h (\mathrm{gradG}(z)) = 0$) on
$\mathcal{M}_h^*$, which is also the unique global minimizer of $G$ on $\mathcal{M}_h^*$. -/
theorem existsUnique_critical_of_coercive_monotone {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    (u₀ : CellGrid N) (G : CellGrid N → ℝ) (gradG : CellGrid N → CellGrid N)
    (hG_cont : Continuous (fun y : EuclideanSpace ℝ (Fin (reducedDim N)) ↦ G (fromReduced u₀ y)))
    (hG_coerc : ∃ α > (0 : ℝ), ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin (reducedDim N)),
      α * ‖y‖ ^ 2 - C ≤ G (fromReduced u₀ y))
    (hG_deriv : ∀ (z ψ : CellGrid N),
      cellInner z (oneCellGrid N) = cellInner u₀ (oneCellGrid N) →
      ψ ∈ zeroMeanSubspace N →
      HasDerivAt (fun t : ℝ ↦ G (z + t • ψ))
        (gridStep L N ^ 2 * cellInner (gradG z) ψ) 0)
    (hG_mono : ∀ z₁ z₂ : CellGrid N,
      cellInner z₁ (oneCellGrid N) = cellInner u₀ (oneCellGrid N) →
      cellInner z₂ (oneCellGrid N) = cellInner u₀ (oneCellGrid N) →
      z₁ ≠ z₂ → 0 < cellInner (gradG z₁ - gradG z₂) (z₁ - z₂)) :
    ∃ z_star : CellGrid N,
      cellInner z_star (oneCellGrid N) = cellInner u₀ (oneCellGrid N) ∧
      laplacianH L (gradG z_star) = 0 ∧
      (∀ z : CellGrid N, cellInner z (oneCellGrid N) = cellInner u₀ (oneCellGrid N) →
        G z_star ≤ G z) ∧
      (∀ z : CellGrid N, cellInner z (oneCellGrid N) = cellInner u₀ (oneCellGrid N) →
        laplacianH L (gradG z) = 0 → z = z_star) := by
  let g : EuclideanSpace ℝ (Fin (reducedDim N)) → ℝ := fun y ↦ G (fromReduced u₀ y)
  obtain ⟨α, hα, C, hcoerc⟩ := hG_coerc
  set R : ℝ := Real.sqrt ((|g 0 + C| + 1) / α)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hball_comp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (reducedDim N))) R) :=
    isCompact_closedBall 0 R
  have hball_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (reducedDim N))) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨y_star, hy_mem, hy_min_ball⟩ := hball_comp.exists_isMinOn hball_ne hG_cont.continuousOn
  have hy_global_min : ∀ y : EuclideanSpace ℝ (Fin (reducedDim N)), g y_star ≤ g y := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (reducedDim N))) R
    · exact hy_min_ball hy
    · have hgt : R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hR_sq : R ^ 2 = (|g 0 + C| + 1) / α :=
        Real.sq_sqrt (div_nonneg (by positivity) hα.le)
      have hnorm_sq : (|g 0 + C| + 1) / α < ‖y‖ ^ 2 := by
        rw [← hR_sq]
        exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hR_nonneg, abs_of_nonneg (norm_nonneg _)])
      have hgy : g 0 < g y := by
        have h1 : |g 0 + C| + 1 < ‖y‖ ^ 2 * α := (div_lt_iff₀ hα).mp hnorm_sq
        have h2 : g 0 + C ≤ |g 0 + C| := le_abs_self _
        linarith [hcoerc y]
      have hg0 : g y_star ≤ g 0 := hy_min_ball (Metric.mem_closedBall_self hR_nonneg)
      linarith
  set z_star := fromReduced u₀ y_star
  have hz_star_mass : cellInner z_star (oneCellGrid N) = cellInner u₀ (oneCellGrid N) :=
    cellInner_fromReduced_oneCellGrid u₀ y_star
  have hh_sq_ne : gridStep L N ^ 2 ≠ 0 := pow_ne_zero 2 (gridStep_ne_zero hL N)
  have hz_star_ortho : ∀ ψ ∈ zeroMeanSubspace N, cellInner (gradG z_star) ψ = 0 := by
    intro ψ hψ
    have hloc_min : IsLocalMin (fun t : ℝ ↦ G (z_star + t • ψ)) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      have hm_t : cellInner (z_star + t • ψ) (oneCellGrid N) = cellInner u₀ (oneCellGrid N) := by
        rw [cellInner_add_left, cellInner_smul_left, hz_star_mass,
          mem_zeroMeanSubspace_iff.mp hψ, mul_zero, add_zero]
      have hto : fromReduced u₀ (toReduced (z_star + t • ψ)) = z_star + t • ψ :=
        fromReduced_toReduced_of_mass_eq hm_t
      have hmin := hy_global_min (toReduced (z_star + t • ψ))
      dsimp only [g] at hmin
      rw [hto] at hmin
      simpa only [zero_smul, add_zero] using hmin
    have hd0 : gridStep L N ^ 2 * cellInner (gradG z_star) ψ = 0 :=
      hloc_min.hasDerivAt_eq_zero (hG_deriv z_star ψ hz_star_mass hψ)
    exact (mul_eq_zero.mp hd0).resolve_left hh_sq_ne
  have hz_star_lap : laplacianH L (gradG z_star) = 0 := by
    have hproj_zero : (zeroMeanProj N (gradG z_star)).1 = 0 := by
      have hself := hz_star_ortho (zeroMeanProj N (gradG z_star)).1 (zeroMeanProj N _).2
      rw [← cellInner_zeroMeanProj_right _ (zeroMeanProj N _).2] at hself
      funext p
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
        mul_self_nonneg ((zeroMeanProj N (gradG z_star)).1 q)).mp
          (by simpa [cellInner_def] using hself) p (Finset.mem_univ p))
    rw [← laplacianH_zeroMeanProj L (gradG z_star), hproj_zero, laplacianH_zero]
  have hcrit_iff_ortho : ∀ z : CellGrid N,
      laplacianH L (gradG z) = 0 → ∀ ψ ∈ zeroMeanSubspace N, cellInner (gradG z) ψ = 0 := by
    intro z hlap ψ hψ
    have hneg : (fun p ↦ -laplacianH L (zeroMeanProj N (gradG z)).1 p) = 0 := by
      rw [laplacianH_zeroMeanProj, hlap]; funext p; simp
    have hproj0 : (zeroMeanProj N (gradG z)).1 = 0 :=
      (negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace hL (zeroMeanProj N _).2).mp hneg
    rw [← cellInner_zeroMeanProj_right _ hψ, hproj0]
    simp [cellInner_def]
  refine ⟨z_star, hz_star_mass, hz_star_lap, ?_, ?_⟩
  · intro z hz
    have hto := fromReduced_toReduced_of_mass_eq hz
    have hmin := hy_global_min (toReduced z)
    dsimp only [g] at hmin
    rwa [hto] at hmin
  · intro z hz hlap
    by_contra hne
    have hmem_sub : z - z_star ∈ zeroMeanSubspace N := by
      rw [mem_zeroMeanSubspace_iff, show z - z_star = z + (-z_star) from sub_eq_add_neg _ _,
        cellInner_add_left, cellInner_neg_left, hz, hz_star_mass, add_neg_cancel]
    have hortho1 := hcrit_iff_ortho z hlap (z - z_star) hmem_sub
    have hortho2 := hz_star_ortho (z - z_star) hmem_sub
    have hdiff0 : cellInner (gradG z - gradG z_star) (z - z_star) = 0 := by
      have hsub : gradG z - gradG z_star = gradG z + (-gradG z_star) := sub_eq_add_neg _ _
      rw [hsub, cellInner_add_left, cellInner_neg_left, hortho1, hortho2, neg_zero, add_zero]
    linarith [hG_mono z z_star hz hz_star_mass hne]

end

end Papers.arxiv_2509_10180
