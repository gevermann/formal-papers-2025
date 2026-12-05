module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Yang, Ye Ji, Matthias Möller, Can
   Ayas, "Efficient thermal simulation in metal additive manufacturing via semi-analytical
   isogeometric analysis", arXiv:2511.20432, https://arxiv.org/abs/2511.20432. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Implicit Theta Time Integration and Temperature Reconstruction

Formalization of the implicit $\theta$-scheme time-integration procedure, unconditional energy
stability, Crank–Nicolson second-order temporal truncation accuracy, and Dirichlet temperature
reconstruction for the semi-analytical isogeometric heat-transfer formulation in `arXiv:2511.20432`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_20432.thetaSystemLhs`,
  `Papers.arxiv_2511_20432.thetaSystemRhs`: assembled linear-system matrix
  $\frac{1}{\Delta t} M + \theta K$ and right-hand side vector, together with `_def`, `_apply`,
  and `theta_linear_comb_eq_thetaWeight` bridging to `NumericalAnalysis.thetaWeight`.
- `Papers.arxiv_2511_20432.theta_step_eq_linear_system`: exact equivalence between the discrete
  $\theta$-method time-stepping equation and the assembled linear system for $\Delta t \neq 0$.
- `Papers.arxiv_2511_20432.thetaSystemLhs_posDef`,
  `Papers.arxiv_2511_20432.thetaSystemLhs_isUnit`,
  `Papers.arxiv_2511_20432.existsUnique_theta_linear_system`,
  `Papers.arxiv_2511_20432.existsUnique_theta_step`: positive definiteness, invertibility, and
  unique solvability when $M \succ 0$, $K \succeq 0$, $\Delta t > 0$, and $\theta \ge 0$.
- `Papers.arxiv_2511_20432.theta_step_energy_identity`,
  `Papers.arxiv_2511_20432.theta_method_unconditional_stability`,
  `Papers.arxiv_2511_20432.theta_method_multistep_stability`,
  `Papers.arxiv_2511_20432.crankNicolson_energy_conserving_of_zero_stiffness`,
  `Papers.arxiv_2511_20432.exists_forwardEuler_energy_growth`: discrete $M$-energy identity,
  unconditional stability for all $\Delta t > 0$ when $\theta \ge 1/2$, zero-stiffness energy
  conservation for Crank–Nicolson, and a Forward Euler instability witness at $\theta = 0$.
- `Papers.arxiv_2511_20432.crankNicolson_second_order_truncation`,
  `Papers.arxiv_2511_20432.crankNicolson_second_order_truncation_within`,
  `Papers.arxiv_2511_20432.crankNicolson_midpoint_forcing_truncation`,
  `Papers.arxiv_2511_20432.crankNicolson_const_forcing_truncation`: second-order
  $O(\Delta t^2)$ local truncation error bounds for Crank–Nicolson ($\theta = 1/2$).
- `Papers.arxiv_2511_20432.reconstructedTemp`,
  `Papers.arxiv_2511_20432.reconstructedTemp_dirichlet_node`,
  `Papers.arxiv_2511_20432.reconstructedTemp_dirichlet_field`,
  `Papers.arxiv_2511_20432.reconstructedSplineTemp_dirichlet_field`: temperature superposition
  and exact enforcement of the Dirichlet boundary temperature $T_c$ on $\partial V_{\mathrm{bot}}$.

## Source correspondence

- `elsarticle-template-num.tex`, Section 2.4:
  - Eq. (20): `theta_step_eq_linear_system`.
  - Line 422 (Crank–Nicolson $\theta = 0.5$ second-order accuracy and unconditional stability):
    `theta_step_energy_identity`, `theta_method_unconditional_stability`,
    `theta_method_multistep_stability`, `crankNicolson_energy_conserving_of_zero_stiffness`,
    `exists_forwardEuler_energy_growth`, `crankNicolson_second_order_truncation`,
    `crankNicolson_midpoint_forcing_truncation`.
  - Eq. (21): `thetaSystemLhs`, `thetaSystemRhs`, `thetaSystemLhs_posDef`,
    `existsUnique_theta_step`.
  - Eq. (22), together with Eq. (13) and Section 2.3 (line 408):
    `reconstructedTemp`, `reconstructedTemp_dirichlet_node`, `reconstructedTemp_dirichlet_field`,
    `reconstructedSplineTemp_dirichlet_field`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2511_20432

/-! ### Assembled Linear System for the Theta Method -/

section ThetaLinearSystem

/-- Left-hand-side system matrix `(1 / Δt) • M + θ • K` of the implicit $\theta$-method step. -/
noncomputable def thetaSystemLhs {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (Δt θ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / Δt) • M + θ • K

/-- Definitional unfolding of `thetaSystemLhs`. -/
lemma thetaSystemLhs_def {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (Δt θ : ℝ) :
    thetaSystemLhs M K Δt θ = (1 / Δt) • M + θ • K := rfl

/-- Entrywise evaluation of `thetaSystemLhs`. -/
@[simp, grind =]
lemma thetaSystemLhs_apply {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (Δt θ : ℝ) (i j : Fin n) :
    thetaSystemLhs M K Δt θ i j = (1 / Δt) * M i j + θ * K i j := by
  simp [thetaSystemLhs_def]

/-- Right-hand-side load vector of the assembled $\theta$-method linear system. -/
noncomputable def thetaSystemRhs {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (Δt θ : ℝ)
    (T_n F_n F_next : Fin n → ℝ) : Fin n → ℝ :=
  ((1 / Δt) • M - (1 - θ) • K) *ᵥ T_n + θ • F_next + (1 - θ) • F_n

/-- Definitional unfolding of `thetaSystemRhs`. -/
lemma thetaSystemRhs_def {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (Δt θ : ℝ)
    (T_n F_n F_next : Fin n → ℝ) :
    thetaSystemRhs M K Δt θ T_n F_n F_next =
      ((1 / Δt) • M - (1 - θ) • K) *ᵥ T_n + θ • F_next + (1 - θ) • F_n := rfl

/-- Coordinatewise evaluation of `thetaSystemRhs`. -/
@[simp, grind =]
lemma thetaSystemRhs_apply {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (Δt θ : ℝ)
    (T_n F_n F_next : Fin n → ℝ) (i : Fin n) :
    thetaSystemRhs M K Δt θ T_n F_n F_next i =
      (1 / Δt) * (M *ᵥ T_n) i - (1 - θ) * (K *ᵥ T_n) i + θ * F_next i + (1 - θ) * F_n i := by
  simp [thetaSystemRhs_def, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- Bridge between the convex combination `θ • b + (1 - θ) • a` with `θ ∈ [0, 1]` and
`NumericalAnalysis.thetaWeight (2 * θ - 1) a b` with weight parameter in `[-1, 1]`. -/
lemma theta_linear_comb_eq_thetaWeight {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (θ : ℝ) (a b : E) :
    θ • b + (1 - θ) • a = NumericalAnalysis.thetaWeight (2 * θ - 1) a b := by
  rw [NumericalAnalysis.thetaWeight_def]
  have h1 : (1 + (2 * θ - 1)) / 2 = θ := by ring
  have h2 : (1 - (2 * θ - 1)) / 2 = 1 - θ := by ring
  rw [h1, h2]

/-- Exact equivalence between the semi-discrete $\theta$-method time-stepping equation and the
assembled linear system for any nonzero time step `Δt ≠ 0`. -/
theorem theta_step_eq_linear_system {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) {Δt : ℝ}
    (hΔt : Δt ≠ 0) (θ : ℝ) (T_n T_next F_n F_next : Fin n → ℝ) :
    M *ᵥ ((1 / Δt) • (T_next - T_n)) + θ • (K *ᵥ T_next) + (1 - θ) • (K *ᵥ T_n) =
        θ • F_next + (1 - θ) • F_n ↔
      thetaSystemLhs M K Δt θ *ᵥ T_next = thetaSystemRhs M K Δt θ T_n F_n F_next := by
  conv_lhs => rw [← smul_right_inj hΔt]
  conv_rhs => rw [← smul_right_inj hΔt]
  rw [thetaSystemLhs_def, thetaSystemRhs_def, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_sub]
  constructor <;> intro h <;> ext i <;> have hi := congr_fun h i <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢ <;>
    field_simp [hΔt] at hi ⊢ <;> linarith

/-- The assembled system matrix `(1 / Δt) • M + θ • K` is positive definite whenever `M` is
positive definite, `K` is positive semidefinite, `0 < Δt`, and `0 ≤ θ`. -/
theorem thetaSystemLhs_posDef {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hK : K.PosSemidef) {Δt θ : ℝ} (hΔt : 0 < Δt) (hθ : 0 ≤ θ) :
    (thetaSystemLhs M K Δt θ).PosDef := by
  rw [thetaSystemLhs_def]
  exact (hM.smul (one_div_pos.mpr hΔt)).add_posSemidef (hK.smul hθ)

/-- The assembled system matrix `thetaSystemLhs M K Δt θ` is invertible when `M.PosDef`,
`K.PosSemidef`, `0 < Δt`, and `0 ≤ θ`. -/
theorem thetaSystemLhs_isUnit {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hK : K.PosSemidef) {Δt θ : ℝ} (hΔt : 0 < Δt) (hθ : 0 ≤ θ) :
    IsUnit (thetaSystemLhs M K Δt θ) :=
  (thetaSystemLhs_posDef hM hK hΔt hθ).isUnit

/-- Unique solvability of the assembled $\theta$-method linear system when `M.PosDef`,
`K.PosSemidef`, `0 < Δt`, and `0 ≤ θ`. -/
theorem existsUnique_theta_linear_system {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {Δt θ : ℝ} (hΔt : 0 < Δt) (hθ : 0 ≤ θ)
    (T_n F_n F_next : Fin n → ℝ) :
    ∃! T_next : Fin n → ℝ,
      thetaSystemLhs M K Δt θ *ᵥ T_next = thetaSystemRhs M K Δt θ T_n F_n F_next := by
  have hU := thetaSystemLhs_isUnit hM hK hΔt hθ
  obtain ⟨T_next, hsol⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hU
    (thetaSystemRhs M K Δt θ T_n F_n F_next)
  exact ⟨T_next, hsol, fun T' hT' ↦
    Matrix.mulVec_injective_iff_isUnit.mpr hU (hT'.trans hsol.symm)⟩

/-- Unique solvability of the $\theta$-method time-stepping equation for every initial state and
forcing pair whenever `M.PosDef`, `K.PosSemidef`, `0 < Δt`, and `0 ≤ θ`. -/
theorem existsUnique_theta_step {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {Δt θ : ℝ} (hΔt : 0 < Δt) (hθ : 0 ≤ θ)
    (T_n F_n F_next : Fin n → ℝ) :
    ∃! T_next : Fin n → ℝ,
      M *ᵥ ((1 / Δt) • (T_next - T_n)) + θ • (K *ᵥ T_next) + (1 - θ) • (K *ᵥ T_n) =
        θ • F_next + (1 - θ) • F_n := by
  simpa only [theta_step_eq_linear_system M K hΔt.ne' θ T_n _ F_n F_next] using
    existsUnique_theta_linear_system hM hK hΔt hθ T_n F_n F_next

end ThetaLinearSystem

/-! ### Discrete Energy Identity, Unconditional Stability, and Instability Sharpness -/

section EnergyAndStability

/-- Exact discrete $M$-energy identity for a $\theta$-method step with symmetric mass matrix `M`
and nonzero time step `Δt ≠ 0`. -/
theorem theta_step_energy_identity {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {Δt : ℝ} (hΔt : Δt ≠ 0) (θ : ℝ)
    {T_n T_next F_n F_next : Fin n → ℝ}
    (hstep : M *ᵥ ((1 / Δt) • (T_next - T_n)) + θ • (K *ᵥ T_next) + (1 - θ) • (K *ᵥ T_n) =
      θ • F_next + (1 - θ) • F_n) :
    let T_bar := θ • T_next + (1 - θ) • T_n
    let F_bar := θ • F_next + (1 - θ) • F_n
    dotProduct T_next (M *ᵥ T_next) - dotProduct T_n (M *ᵥ T_n) +
        (2 * θ - 1) * dotProduct (T_next - T_n) (M *ᵥ (T_next - T_n)) +
        2 * Δt * dotProduct T_bar (K *ᵥ T_bar) =
      2 * Δt * dotProduct T_bar F_bar := by
  intro T_bar F_bar
  have hstep' : (1 / Δt) • (M *ᵥ (T_next - T_n)) + K *ᵥ T_bar = F_bar := by
    dsimp only [T_bar, F_bar]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← Matrix.mulVec_smul,
      ← add_assoc]
    exact hstep
  have hdot := congr_arg (fun v : Fin n → ℝ ↦ 2 * Δt * dotProduct T_bar v) hstep'
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, mul_add] at hdot
  have hM_term : 2 * Δt * ((1 / Δt) * dotProduct T_bar (M *ᵥ (T_next - T_n))) =
      dotProduct T_next (M *ᵥ T_next) - dotProduct T_n (M *ᵥ T_n) +
        (2 * θ - 1) * dotProduct (T_next - T_n) (M *ᵥ (T_next - T_n)) := by
    have hcoeff : 2 * Δt * (1 / Δt) = 2 := by field_simp [hΔt]
    rw [← mul_assoc, hcoeff]
    dsimp only [T_bar]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, hM.dotProduct_mulVec_comm (x := T_n) (y := T_next)]
    ring
  linarith [hdot, hM_term]

private lemma posSemidef_isSymm_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    A.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hA.isHermitian

private lemma posSemidef_dotProduct_mulVec_nonneg_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (x : Fin n → ℝ) : 0 ≤ dotProduct x (A *ᵥ x) := by
  simpa using hA.dotProduct_mulVec_nonneg x

/-- Single-step $M$-energy dissipation for the homogeneous $\theta$-method when `M.PosSemidef`,
`K.PosSemidef`, `0 < Δt`, and `1 / 2 ≤ θ`. -/
theorem theta_step_energy_dissipation {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) {Δt θ : ℝ} (hΔt : 0 < Δt) (hθ : 1 / 2 ≤ θ)
    {T_n T_next : Fin n → ℝ}
    (hstep : M *ᵥ ((1 / Δt) • (T_next - T_n)) + θ • (K *ᵥ T_next) + (1 - θ) • (K *ᵥ T_n) = 0) :
    dotProduct T_next (M *ᵥ T_next) ≤ dotProduct T_n (M *ᵥ T_n) := by
  have hstep' : M *ᵥ ((1 / Δt) • (T_next - T_n)) + θ • (K *ᵥ T_next) + (1 - θ) • (K *ᵥ T_n) =
      θ • (0 : Fin n → ℝ) + (1 - θ) • (0 : Fin n → ℝ) := by
    simpa only [smul_zero, add_zero] using hstep
  have hid := theta_step_energy_identity (posSemidef_isSymm_real hM) hΔt.ne' θ hstep'
  dsimp only at hid
  simp only [smul_zero, add_zero, dotProduct_zero, mul_zero] at hid
  have hM_diff : 0 ≤ (2 * θ - 1) * dotProduct (T_next - T_n) (M *ᵥ (T_next - T_n)) :=
    mul_nonneg (by linarith) (posSemidef_dotProduct_mulVec_nonneg_real hM _)
  have hK_bar : 0 ≤ 2 * Δt * dotProduct (θ • T_next + (1 - θ) • T_n)
      (K *ᵥ (θ • T_next + (1 - θ) • T_n)) :=
    mul_nonneg (by positivity) (posSemidef_dotProduct_mulVec_nonneg_real hK _)
  linarith

/-- Unconditional single-step stability of the homogeneous $\theta$-method along a trajectory
`T : ℕ → Fin n → ℝ` for all `Δt > 0` whenever `1 / 2 ≤ θ`, `M.PosSemidef`, and `K.PosSemidef`. -/
theorem theta_method_unconditional_stability {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) {Δt θ : ℝ} (hΔt : 0 < Δt) (hθ : 1 / 2 ≤ θ)
    (T : ℕ → Fin n → ℝ) (k : ℕ)
    (hstep : M *ᵥ ((1 / Δt) • (T (k + 1) - T k)) + θ • (K *ᵥ T (k + 1)) +
      (1 - θ) • (K *ᵥ T k) = 0) :
    dotProduct (T (k + 1)) (M *ᵥ T (k + 1)) ≤ dotProduct (T k) (M *ᵥ T k) :=
  theta_step_energy_dissipation hM hK hΔt hθ hstep

/-- Multi-step unconditional stability of the homogeneous $\theta$-method: for all `N : ℕ` and
all `Δt > 0`, the discrete $M$-energy at step `N` does not exceed the initial $M$-energy when
`1 / 2 ≤ θ`, `M.PosSemidef`, and `K.PosSemidef`. -/
theorem theta_method_multistep_stability {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) {Δt θ : ℝ} (hΔt : 0 < Δt) (hθ : 1 / 2 ≤ θ)
    (T : ℕ → Fin n → ℝ)
    (hsteps : ∀ k, M *ᵥ ((1 / Δt) • (T (k + 1) - T k)) + θ • (K *ᵥ T (k + 1)) +
      (1 - θ) • (K *ᵥ T k) = 0)
    (N : ℕ) :
    dotProduct (T N) (M *ᵥ T N) ≤ dotProduct (T 0) (M *ᵥ T 0) := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    exact (theta_method_unconditional_stability hM hK hΔt hθ T k (hsteps k)).trans ih

/-- Exact discrete $M$-energy conservation for Crank–Nicolson (`θ = 1 / 2`) in the zero-stiffness
limit (`K = 0`) under homogeneous forcing. -/
theorem crankNicolson_energy_conserving_of_zero_stiffness {n : ℕ}
    {M K : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hK : K = 0)
    {Δt θ : ℝ} (hΔt : Δt ≠ 0) (hθ : θ = 1 / 2) {T_n T_next : Fin n → ℝ}
    (hstep : M *ᵥ ((1 / Δt) • (T_next - T_n)) + θ • (K *ᵥ T_next) + (1 - θ) • (K *ᵥ T_n) = 0) :
    dotProduct T_next (M *ᵥ T_next) = dotProduct T_n (M *ᵥ T_n) := by
  have hstep' : M *ᵥ ((1 / Δt) • (T_next - T_n)) + θ • (K *ᵥ T_next) + (1 - θ) • (K *ᵥ T_n) =
      θ • (0 : Fin n → ℝ) + (1 - θ) • (0 : Fin n → ℝ) := by
    simpa only [smul_zero, add_zero] using hstep
  have hid := theta_step_energy_identity hM hΔt θ hstep'
  dsimp only at hid
  rw [hθ, hK] at hid
  have h2 : (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num
  rw [h2] at hid
  simp only [zero_mul, add_zero, Matrix.zero_mulVec, dotProduct_zero, mul_zero, smul_zero] at hid
  exact sub_eq_zero.mp hid

/-- Sharpness counterexample showing that unconditional stability fails without `1 / 2 ≤ θ`:
for Forward Euler (`θ = 0`) with `n = 1`, `M = 1`, `K = 1`, and `Δt = 3`, the discrete $M$-energy
strictly increases from `1` to `4`. -/
theorem exists_forwardEuler_energy_growth :
    ∃ (M K : Matrix (Fin 1) (Fin 1) ℝ) (Δt : ℝ) (T_n T_next : Fin 1 → ℝ),
      M.PosDef ∧ K.PosSemidef ∧ 0 < Δt ∧
        M *ᵥ ((1 / Δt) • (T_next - T_n)) + (0 : ℝ) • (K *ᵥ T_next) +
          (1 - (0 : ℝ)) • (K *ᵥ T_n) = 0 ∧
        dotProduct T_n (M *ᵥ T_n) < dotProduct T_next (M *ᵥ T_next) := by
  refine ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ), 3,
    (fun _ ↦ 1), (fun _ ↦ -2), Matrix.PosDef.one, Matrix.PosSemidef.one, by norm_num, ?_, ?_⟩
  · ext i
    simp
    norm_num
  · simp [dotProduct]; norm_num

end EnergyAndStability

/-! ### Crank–Nicolson Second-Order Truncation Error Bounds -/

section CrankNicolsonTruncation

private lemma abs_mulVec_apply_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {v : Fin n → ℝ} {C : ℝ} (hv : ∀ j, |v j| ≤ C) (i : Fin n) :
    |(A *ᵥ v) i| ≤ (∑ j, |A i j|) * C := by
  rw [Matrix.mulVec_apply, Finset.sum_mul]
  calc |∑ j, A i j * v j|
      ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |A i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j, |A i j| * C := by gcongr with j; exact hv j

private lemma abs_diffQuot_sub_avg_deriv_le {f : ℝ → ℝ} {a b B₃ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Set.Icc a b))
    (hda : DifferentiableAt ℝ f a) (hdb : DifferentiableAt ℝ f b)
    (hB₃ : ∀ s ∈ Set.Icc a b, |iteratedDeriv 3 f s| ≤ B₃) :
    |(f b - f a) / (b - a) - (deriv f a + deriv f b) / 2| ≤
      (1 / 12) * B₃ * (b - a) ^ 2 := by
  let g : ℝ → ℝ := derivWithin f (Set.Icc a b)
  let g₁ : ℝ → ℝ := derivWithin g (Set.Icc a b)
  let g₂ : ℝ → ℝ := derivWithin g₁ (Set.Icc a b)
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hg : ContDiffOn ℝ 2 g (Set.Icc a b) := hf.derivWithin hu (by norm_num)
  have hg₁ : ContDiffOn ℝ 1 g₁ (Set.Icc a b) := hg.derivWithin hu (by norm_num)
  have hga : g a = deriv f a := hda.derivWithin (hu _ (Set.left_mem_Icc.2 hab.le))
  have hgb : g b = deriv f b := hdb.derivWithin (hu _ (Set.right_mem_Icc.2 hab.le))
  have hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t := fun t ht ↦
    (hf.differentiableOn (by norm_num) t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hg_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g₁ t) t := fun t ht ↦
    (hg.differentiableOn (by norm_num) t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hg₁_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g₁ (g₂ t) t := fun t ht ↦
    (hg₁.differentiableOn (by norm_num) t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hg₂_eq : ∀ t ∈ Set.Ioo a b, g₂ t = iteratedDeriv 3 f t := by
    intro t ht
    have hg2_it : g₂ t = iteratedDerivWithin 3 f (Set.Icc a b) t := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rw [hg2_it, iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.contDiffAt (Icc_mem_nhds ht.1 ht.2))
        (Set.Ioo_subset_Icc_self ht)]
  let ψ : ℝ → ℝ := fun t ↦ f t - f a - ((t - a) / 2) * (g t + g a)
  let ψ' : ℝ → ℝ := fun t ↦ (g t - g a) / 2 - ((t - a) / 2) * g₁ t
  let ψ'' : ℝ → ℝ := fun t ↦ -((t - a) / 2) * g₂ t
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) :=
    (hf.continuousOn.sub continuousOn_const).sub
      (((continuousOn_id.sub continuousOn_const).div_const 2).mul
        (hg.continuousOn.add continuousOn_const))
  have hψ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun t ↦ (t - a) / 2) (1 / 2) t :=
      ((hasDerivAt_id t).sub_const a).div_const 2
    have hmul := hlin.mul ((hg_deriv t ht).add_const (g a))
    have hsub := ((hf_deriv t ht).sub_const (f a)).sub hmul
    refine hsub.congr_deriv ?_
    dsimp only [ψ']
    ring
  obtain ⟨c₁, hc₁, hratio₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ ψ' hab hψ_cont hψ_deriv
    (fun t ↦ (t - a) ^ 3) (fun t ↦ 3 * (t - a) ^ 2)
    (by fun_prop) (fun t _ ↦ by
      have h := (hasDerivAt_pow 3 (t - a)).comp t ((hasDerivAt_id t).sub_const a)
      refine h.congr_deriv ?_
      ring)
  have hψ'_cont : ContinuousOn ψ' (Set.Icc a c₁) := by
    have hsub : Set.Icc a c₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hc₁.2.le
    exact ((hg.continuousOn.sub continuousOn_const).div_const 2).sub
      (((continuousOn_id.sub continuousOn_const).div_const 2).mul hg₁.continuousOn) |>.mono hsub
  have hψ'_deriv : ∀ t ∈ Set.Ioo a c₁, HasDerivAt ψ' (ψ'' t) t := by
    intro t ht
    have ht_ab : t ∈ Set.Ioo a b := ⟨ht.1, ht.2.trans hc₁.2⟩
    have hlin : HasDerivAt (fun t ↦ (t - a) / 2) (1 / 2) t :=
      ((hasDerivAt_id t).sub_const a).div_const 2
    have h1 : HasDerivAt (fun t ↦ (g t - g a) / 2) (g₁ t / 2) t :=
      ((hg_deriv t ht_ab).sub_const (g a)).div_const 2
    have h2 : HasDerivAt (fun t ↦ ((t - a) / 2) * g₁ t)
        ((1 / 2) * g₁ t + ((t - a) / 2) * g₂ t) t :=
      hlin.mul (hg₁_deriv t ht_ab)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [ψ'']
    ring
  obtain ⟨c₂, hc₂, hratio₂⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ' ψ'' hc₁.1 hψ'_cont
    hψ'_deriv (fun t ↦ 3 * (t - a) ^ 2) (fun t ↦ 6 * (t - a))
    (by fun_prop) (fun t _ ↦ by
      have h := ((hasDerivAt_pow 2 (t - a)).comp t ((hasDerivAt_id t).sub_const a)).const_mul 3
      refine h.congr_deriv ?_
      ring)
  have hc₂_ab : c₂ ∈ Set.Ioo a b := ⟨hc₂.1, hc₂.2.trans hc₁.2⟩
  have hψa : ψ a = 0 := by simp [ψ]
  have hψ'a : ψ' a = 0 := by simp [ψ']
  rw [hψa, sub_zero, sub_self, zero_pow (by norm_num), sub_zero] at hratio₁
  rw [hψ'a, sub_zero, sub_self, zero_pow (by norm_num), mul_zero, sub_zero] at hratio₂
  have hc₁_pos : 0 < c₁ - a := sub_pos.mpr hc₁.1
  have hc₂_pos : 0 < c₂ - a := sub_pos.mpr hc₂.1
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hψ'c₁ : ψ' c₁ = -((c₁ - a) ^ 2 / 4) * g₂ c₂ := by
    have h6 : 6 * (c₂ - a) ≠ 0 := by positivity
    dsimp only [ψ''] at hratio₂
    field_simp [h6] at hratio₂ ⊢
    linarith
  have hψb : ψ b = -(1 / 12) * g₂ c₂ * (b - a) ^ 3 := by
    have h3 : 3 * (c₁ - a) ^ 2 ≠ 0 := by positivity
    rw [hψ'c₁] at hratio₁
    field_simp [h3] at hratio₁ ⊢
    linarith
  have hquot : (f b - f a) / (b - a) - (deriv f a + deriv f b) / 2 =
      -(1 / 12) * iteratedDeriv 3 f c₂ * (b - a) ^ 2 := by
    rw [← hg₂_eq c₂ hc₂_ab]
    have hψb_def : ψ b = f b - f a - ((b - a) / 2) * (deriv f b + deriv f a) := by
      dsimp only [ψ]; rw [hga, hgb]
    rw [hψb_def] at hψb
    field_simp [hba_pos.ne']
    linarith
  rw [hquot, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12),
    abs_of_nonneg (sq_nonneg (b - a))]
  have hbound := hB₃ c₂ (Set.Ioo_subset_Icc_self hc₂_ab)
  nlinarith [sq_nonneg (b - a)]

/-- Second-order $O(\Delta t^2)$ local truncation error bound for the Crank–Nicolson scheme
($\theta = 1 / 2$) on `Set.Icc t₀ (t₀ + Δt)` under `ContDiffOn ℝ 3` and endpoint
differentiability. -/
theorem crankNicolson_second_order_truncation_within {n : ℕ}
    (M K : Matrix (Fin n) (Fin n) ℝ) (u F : ℝ → Fin n → ℝ) {t₀ Δt B₃ : ℝ} (hΔt : 0 < Δt)
    (hu : ∀ j, ContDiffOn ℝ 3 (fun s ↦ u s j) (Set.Icc t₀ (t₀ + Δt)))
    (hd₀ : ∀ j, DifferentiableAt ℝ (fun s ↦ u s j) t₀)
    (hd₁ : ∀ j, DifferentiableAt ℝ (fun s ↦ u s j) (t₀ + Δt))
    (hode : ∀ t ∈ Set.Icc t₀ (t₀ + Δt),
      M *ᵥ (fun j ↦ deriv (fun s ↦ u s j) t) + K *ᵥ (u t) = F t)
    (hB₃ : ∀ t ∈ Set.Icc t₀ (t₀ + Δt), ∀ j, |iteratedDeriv 3 (fun s ↦ u s j) t| ≤ B₃)
    (i : Fin n) :
    let τ : Fin n → ℝ :=
      M *ᵥ ((1 / Δt) • (u (t₀ + Δt) - u t₀)) + (1 / 2 : ℝ) • (K *ᵥ u (t₀ + Δt)) +
        (1 / 2 : ℝ) • (K *ᵥ u t₀) - ((1 / 2 : ℝ) • F (t₀ + Δt) + (1 / 2 : ℝ) • F t₀)
    |τ i| ≤ (∑ j, |M i j|) * (B₃ / 12) * Δt ^ 2 := by
  intro τ
  have ht₀ : t₀ ∈ Set.Icc t₀ (t₀ + Δt) := Set.left_mem_Icc.mpr (by linarith)
  have ht₁ : t₀ + Δt ∈ Set.Icc t₀ (t₀ + Δt) := Set.right_mem_Icc.mpr (by linarith)
  have hF₀ := hode t₀ ht₀
  have hF₁ := hode (t₀ + Δt) ht₁
  let err : Fin n → ℝ := fun j ↦
    (u (t₀ + Δt) j - u t₀ j) / Δt -
      (deriv (fun s ↦ u s j) t₀ + deriv (fun s ↦ u s j) (t₀ + Δt)) / 2
  have hτ : τ = M *ᵥ err := by
    dsimp only [τ]
    rw [← hF₀, ← hF₁, smul_add, smul_add]
    calc M *ᵥ ((1 / Δt) • (u (t₀ + Δt) - u t₀)) + (1 / 2 : ℝ) • (K *ᵥ u (t₀ + Δt)) +
          (1 / 2 : ℝ) • (K *ᵥ u t₀) -
          ((1 / 2 : ℝ) • (M *ᵥ fun j ↦ deriv (fun s ↦ u s j) (t₀ + Δt)) +
            (1 / 2 : ℝ) • (K *ᵥ u (t₀ + Δt)) +
          ((1 / 2 : ℝ) • (M *ᵥ fun j ↦ deriv (fun s ↦ u s j) t₀) +
            (1 / 2 : ℝ) • (K *ᵥ u t₀)))
        = M *ᵥ ((1 / Δt) • (u (t₀ + Δt) - u t₀)) -
          ((1 / 2 : ℝ) • (M *ᵥ fun j ↦ deriv (fun s ↦ u s j) (t₀ + Δt)) +
            (1 / 2 : ℝ) • (M *ᵥ fun j ↦ deriv (fun s ↦ u s j) t₀)) := by abel
      _ = M *ᵥ ((1 / Δt) • (u (t₀ + Δt) - u t₀) -
          ((1 / 2 : ℝ) • (fun j ↦ deriv (fun s ↦ u s j) (t₀ + Δt)) +
            (1 / 2 : ℝ) • (fun j ↦ deriv (fun s ↦ u s j) t₀))) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add,
            ← Matrix.mulVec_sub]
      _ = M *ᵥ err := by
          congr 1; ext j
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, err]
          ring
  have herr : ∀ j, |err j| ≤ (1 / 12) * B₃ * Δt ^ 2 := by
    intro j
    have h := abs_diffQuot_sub_avg_deriv_le (a := t₀) (b := t₀ + Δt) (by linarith)
      (hu j) (hd₀ j) (hd₁ j) (fun s hs ↦ hB₃ s hs j)
    have hsub : t₀ + Δt - t₀ = Δt := by ring
    rwa [hsub] at h
  rw [hτ]
  calc |(M *ᵥ err) i| ≤ (∑ j, |M i j|) * ((1 / 12) * B₃ * Δt ^ 2) :=
        abs_mulVec_apply_le M herr i
    _ = (∑ j, |M i j|) * (B₃ / 12) * Δt ^ 2 := by ring

/-- Second-order $O(\Delta t^2)$ local truncation error bound for the Crank–Nicolson scheme
($\theta = 1 / 2$) along any $C^3$ trajectory `u : ℝ → Fin n → ℝ`. -/
theorem crankNicolson_second_order_truncation {n : ℕ}
    (M K : Matrix (Fin n) (Fin n) ℝ) (u F : ℝ → Fin n → ℝ) {t₀ Δt B₃ : ℝ} (hΔt : 0 < Δt)
    (hu : ContDiff ℝ 3 u)
    (hode : ∀ t ∈ Set.Icc t₀ (t₀ + Δt),
      M *ᵥ (fun j ↦ deriv (fun s ↦ u s j) t) + K *ᵥ (u t) = F t)
    (hB₃ : ∀ t ∈ Set.Icc t₀ (t₀ + Δt), ∀ j, |iteratedDeriv 3 (fun s ↦ u s j) t| ≤ B₃)
    (i : Fin n) :
    let τ : Fin n → ℝ :=
      M *ᵥ ((1 / Δt) • (u (t₀ + Δt) - u t₀)) + (1 / 2 : ℝ) • (K *ᵥ u (t₀ + Δt)) +
        (1 / 2 : ℝ) • (K *ᵥ u t₀) - ((1 / 2 : ℝ) • F (t₀ + Δt) + (1 / 2 : ℝ) • F t₀)
    |τ i| ≤ (∑ j, |M i j|) * (B₃ / 12) * Δt ^ 2 := by
  have hu_coord : ∀ j, ContDiff ℝ 3 (fun s ↦ u s j) := contDiff_pi.mp hu
  exact crankNicolson_second_order_truncation_within M K u F hΔt
    (fun j ↦ (hu_coord j).contDiffOn)
    (fun j ↦ (hu_coord j).differentiable (by norm_num) t₀)
    (fun j ↦ (hu_coord j).differentiable (by norm_num) (t₀ + Δt))
    hode hB₃ i

/-- Second-order $O(\Delta t^2)$ local truncation error bound for Crank–Nicolson when the forcing
term is evaluated at the step midpoint `t₀ + Δt / 2`. -/
theorem crankNicolson_midpoint_forcing_truncation {n : ℕ}
    (M K : Matrix (Fin n) (Fin n) ℝ) (u F : ℝ → Fin n → ℝ) {t₀ Δt B₂ B₃ : ℝ} (hΔt : 0 < Δt)
    (hu : ∀ j, ContDiffOn ℝ 3 (fun s ↦ u s j) (Set.Icc t₀ (t₀ + Δt)))
    (hode : ∀ t ∈ Set.Icc t₀ (t₀ + Δt),
      M *ᵥ (fun j ↦ deriv (fun s ↦ u s j) t) + K *ᵥ (u t) = F t)
    (hB₂ : ∀ t ∈ Set.Icc t₀ (t₀ + Δt), ∀ j, |iteratedDeriv 2 (fun s ↦ u s j) t| ≤ B₂)
    (hB₃ : ∀ t ∈ Set.Icc t₀ (t₀ + Δt), ∀ j, |iteratedDeriv 3 (fun s ↦ u s j) t| ≤ B₃)
    (i : Fin n) :
    let τ_mid : Fin n → ℝ :=
      M *ᵥ ((1 / Δt) • (u (t₀ + Δt) - u t₀)) + (1 / 2 : ℝ) • (K *ᵥ u (t₀ + Δt)) +
        (1 / 2 : ℝ) • (K *ᵥ u t₀) - F (t₀ + Δt / 2)
    |τ_mid i| ≤ ((∑ j, |M i j|) * (B₃ / 24) + (∑ j, |K i j|) * (B₂ / 8)) * Δt ^ 2 := by
  intro τ_mid
  have hmid_mem : t₀ + Δt / 2 ∈ Set.Icc t₀ (t₀ + Δt) := ⟨by linarith, by linarith⟩
  have hF_mid := hode (t₀ + Δt / 2) hmid_mem
  let eM : Fin n → ℝ := fun j ↦
    (u (t₀ + Δt) j - u t₀ j) / Δt - deriv (fun s ↦ u s j) (t₀ + Δt / 2)
  let eK : Fin n → ℝ := fun j ↦
    (1 / 2 : ℝ) * (u (t₀ + Δt) j + u t₀ j) - u (t₀ + Δt / 2) j
  have hτ : τ_mid = M *ᵥ eM + K *ᵥ eK := by
    dsimp only [τ_mid]
    rw [← hF_mid]
    calc M *ᵥ ((1 / Δt) • (u (t₀ + Δt) - u t₀)) + (1 / 2 : ℝ) • (K *ᵥ u (t₀ + Δt)) +
          (1 / 2 : ℝ) • (K *ᵥ u t₀) -
          (M *ᵥ (fun j ↦ deriv (fun s ↦ u s j) (t₀ + Δt / 2)) + K *ᵥ u (t₀ + Δt / 2))
        = (M *ᵥ ((1 / Δt) • (u (t₀ + Δt) - u t₀)) -
            M *ᵥ (fun j ↦ deriv (fun s ↦ u s j) (t₀ + Δt / 2))) +
          ((1 / 2 : ℝ) • (K *ᵥ u (t₀ + Δt)) + (1 / 2 : ℝ) • (K *ᵥ u t₀) -
            K *ᵥ u (t₀ + Δt / 2)) := by abel
      _ = M *ᵥ ((1 / Δt) • (u (t₀ + Δt) - u t₀) -
            (fun j ↦ deriv (fun s ↦ u s j) (t₀ + Δt / 2))) +
          K *ᵥ ((1 / 2 : ℝ) • u (t₀ + Δt) + (1 / 2 : ℝ) • u t₀ - u (t₀ + Δt / 2)) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add,
            ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
      _ = M *ᵥ eM + K *ᵥ eK := by
          congr 2 <;> ext j <;>
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eM, eK] <;> ring
  have heM : ∀ j, |eM j| ≤ (1 / 24) * B₃ * Δt ^ 2 := fun j ↦
    NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le hΔt (hu j)
      (fun s hs ↦ hB₃ s hs j)
  have heK : ∀ j, |eK j| ≤ (1 / 8) * B₂ * Δt ^ 2 := by
    intro j
    have h := NumericalAnalysis.abs_thetaWeight_sub_eval_le (f := fun s ↦ u s j)
      (t₀ := t₀) (dt := Δt) (θ := 0) (n := 0) ⟨by norm_num, by norm_num⟩ hΔt.le
      (by simpa using (hu j).of_le (by norm_num))
      (fun s hs ↦ hB₂ s (by simpa using hs) j)
    simpa [eK, add_comm (u t₀ j) (u (t₀ + Δt) j)] using h
  rw [hτ, Pi.add_apply]
  calc |(M *ᵥ eM) i + (K *ᵥ eK) i|
      ≤ |(M *ᵥ eM) i| + |(K *ᵥ eK) i| := abs_add_le _ _
    _ ≤ (∑ j, |M i j|) * ((1 / 24) * B₃ * Δt ^ 2) +
          (∑ j, |K i j|) * ((1 / 8) * B₂ * Δt ^ 2) :=
        add_le_add (abs_mulVec_apply_le M heM i) (abs_mulVec_apply_le K heK i)
    _ = ((∑ j, |M i j|) * (B₃ / 24) + (∑ j, |K i j|) * (B₂ / 8)) * Δt ^ 2 := by ring

/-- Corollary for time-independent forcing on `[t₀, t₀ + Δt]`: the Crank–Nicolson residual
coincides with the midpoint-forcing residual and satisfies the `(B₃ / 24, B₂ / 8)` bound. -/
theorem crankNicolson_const_forcing_truncation {n : ℕ}
    (M K : Matrix (Fin n) (Fin n) ℝ) (u F : ℝ → Fin n → ℝ) {t₀ Δt B₂ B₃ : ℝ} (hΔt : 0 < Δt)
    (hu : ∀ j, ContDiffOn ℝ 3 (fun s ↦ u s j) (Set.Icc t₀ (t₀ + Δt)))
    (hode : ∀ t ∈ Set.Icc t₀ (t₀ + Δt),
      M *ᵥ (fun j ↦ deriv (fun s ↦ u s j) t) + K *ᵥ (u t) = F t)
    (hF₀ : F t₀ = F (t₀ + Δt / 2)) (hF₁ : F (t₀ + Δt) = F (t₀ + Δt / 2))
    (hB₂ : ∀ t ∈ Set.Icc t₀ (t₀ + Δt), ∀ j, |iteratedDeriv 2 (fun s ↦ u s j) t| ≤ B₂)
    (hB₃ : ∀ t ∈ Set.Icc t₀ (t₀ + Δt), ∀ j, |iteratedDeriv 3 (fun s ↦ u s j) t| ≤ B₃)
    (i : Fin n) :
    let τ : Fin n → ℝ :=
      M *ᵥ ((1 / Δt) • (u (t₀ + Δt) - u t₀)) + (1 / 2 : ℝ) • (K *ᵥ u (t₀ + Δt)) +
        (1 / 2 : ℝ) • (K *ᵥ u t₀) - ((1 / 2 : ℝ) • F (t₀ + Δt) + (1 / 2 : ℝ) • F t₀)
    |τ i| ≤ ((∑ j, |M i j|) * (B₃ / 24) + (∑ j, |K i j|) * (B₂ / 8)) * Δt ^ 2 := by
  intro τ
  have hF_avg : (1 / 2 : ℝ) • F (t₀ + Δt) + (1 / 2 : ℝ) • F t₀ = F (t₀ + Δt / 2) := by
    rw [hF₀, hF₁, ← add_smul]
    norm_num
  have hbound := crankNicolson_midpoint_forcing_truncation M K u F hΔt hu hode hB₂ hB₃ i
  simpa only [τ, hF_avg] using hbound

end CrankNicolsonTruncation

/-! ### Superposition Reconstruction and Dirichlet Boundary Enforcement -/

section TemperatureReconstruction

/-- Reconstructed total temperature field `T_tilde + T_hat` obtained by superimposing the
analytical point-source field `T_tilde` and the numerical correction field `T_hat`. -/
def reconstructedTemp {X : Type*} (T_tilde T_hat : X → ℝ) : X → ℝ :=
  T_tilde + T_hat

/-- Definitional unfolding of `reconstructedTemp`. -/
lemma reconstructedTemp_def {X : Type*} (T_tilde T_hat : X → ℝ) :
    reconstructedTemp T_tilde T_hat = T_tilde + T_hat := rfl

/-- Pointwise evaluation of `reconstructedTemp`. -/
@[simp, grind =]
lemma reconstructedTemp_apply {X : Type*} (T_tilde T_hat : X → ℝ) (x : X) :
    reconstructedTemp T_tilde T_hat x = T_tilde x + T_hat x := rfl

/-- At every Dirichlet control node `i ∈ D` where the correction satisfies
`T_hat i = T_c - T_tilde i`, the reconstructed discrete nodal temperature attains `T_c`. -/
theorem reconstructedTemp_dirichlet_node {n : ℕ} (T_tilde T_hat : Fin n → ℝ) (T_c : ℝ)
    {D : Set (Fin n)} (hD : ∀ i ∈ D, T_hat i = T_c - T_tilde i) :
    ∀ i ∈ D, reconstructedTemp T_tilde T_hat i = T_c := by
  intro i hi
  rw [reconstructedTemp_apply, hD i hi, add_sub_cancel]

/-- On the bottom Dirichlet surface `dV_bot`, enforcing the complementary Dirichlet condition
`T_hat x = T_c - T_tilde x` yields `reconstructedTemp T_tilde T_hat x = T_c`. -/
theorem reconstructedTemp_dirichlet_field {X : Type*} (dV_bot : Set X)
    (T_tilde T_hat : X → ℝ) (T_c : ℝ)
    (hBC : ∀ x ∈ dV_bot, T_hat x = T_c - T_tilde x) :
    ∀ x ∈ dV_bot, reconstructedTemp T_tilde T_hat x = T_c := by
  intro x hx
  rw [reconstructedTemp_apply, hBC x hx, add_sub_cancel]

/-- For a spline basis `{N_j}` forming a partition of unity on `dV_bot`, enforcing
`T_hat_coeff j = T_c - T_tilde_coeff j` on every active basis function `N_j x ≠ 0` ensures the
reconstructed spline approximation equals `T_c` everywhere on `dV_bot`. -/
theorem reconstructedSplineTemp_dirichlet_field {n : ℕ} {X : Type*} (dV_bot : Set X)
    (N : Fin n → X → ℝ) (T_tilde_coeff T_hat_coeff : Fin n → ℝ) (T_c : ℝ)
    (hPU : ∀ x ∈ dV_bot, ∑ j, N j x = 1)
    (hsupp : ∀ x ∈ dV_bot, ∀ j, N j x ≠ 0 → T_hat_coeff j = T_c - T_tilde_coeff j) :
    ∀ x ∈ dV_bot,
      reconstructedTemp (fun y ↦ ∑ j, N j y * T_tilde_coeff j)
        (fun y ↦ ∑ j, N j y * T_hat_coeff j) x = T_c := by
  intro x hx
  rw [reconstructedTemp_apply, ← Finset.sum_add_distrib]
  have hsum : ∑ j, (N j x * T_tilde_coeff j + N j x * T_hat_coeff j) =
      ∑ j, N j x * T_c := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hN : N j x = 0
    · simp [hN]
    · rw [hsupp x hx j hN]
      ring
  rw [hsum, ← Finset.sum_mul, hPU x hx, one_mul]

end TemperatureReconstruction

end Papers.arxiv_2511_20432
