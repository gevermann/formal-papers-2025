module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Opper, Sebastian Reich,
   "Digital Twins: McKean-Pontryagin Control for Partially Observed Physical Twins",
   arXiv:2510.00937 (v3), https://arxiv.org/abs/2510.00937v3.
   Original paper copyright (c) 2026 by the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Lorenz96
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2510_00937.Defs
public import Papers.arxiv_2510_00937.FullyObservedAndEnKF
public import Papers.arxiv_2510_00937.LocalizationAndLinearApprox
public import Papers.arxiv_2510_00937.ParticleImplementation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Controlled Lorenz-96 System and High-Dimensional Digital Twin Instantiation

Formalization of Section 5.3 ("Controlled Lorenz-96 system") of Opper and
Reich, *Digital Twins: McKean--Pontryagin Control for Partially Observed Physical Twins*
(`arXiv:2510.00937v3`), proved under standard Lean axioms:

1. **Lorenz-96 dynamics, energy balance, and contraction**: `EuclideanSpace ℝ (Fin dx)` ↔
   `ZMod dx → ℝ` bridges `toZModVec` / `ofZModVec` to `PaperLib.Dynamics.Lorenz96.Basic`,
   periodic advection `lorenz96Advection`, forced-damped drift `lorenz96Drift`, controlled drift
   `lorenz96ControlledDrift`, exact advective energy conservation `inner_lorenz96Advection_self`,
   quadratic energy balance and absorbing-ball dissipation (`inner_lorenz96Drift_self`,
   `inner_lorenz96Drift_self_le`, `inner_lorenz96Drift_self_nonpos_of_le`), unforced energy decay
   along trajectories `hasDerivAt_half_norm_sq_lorenz96Drift_zero`, constant equilibria
   `lorenz96Drift_const_eq_zero`, `C^∞` smoothness `contDiff_lorenz96Drift`, exact Jacobian
   `lorenz96Jacobian`, and constant negative phase-space divergence `-(dx : ℝ)` for `3 ≤ dx`
   (`-40 < 0` at `dx = 40`).
2. **Running cost, alternating subsampled observations, and energy norm**: quadratic running cost
   `lorenz96RunningCost` (`C^∞`, nonnegative, vanishing iff `x = 0`, strictly convex, exact
   gradient `ρ • x`), alternating subsampling observation matrix `altSubsampleObsMat` and
   `lorenz96ObsMat` (`20 × 40`, `H * Hᵀ = 1`), and scaled energy norm `lorenz96EnergyNorm`
   (`\label{eq:energy norm}`, bridged to `Dynamics.lorenz96Energy` via
   `lorenz96EnergyNorm_eq_lorenz96Energy`) invariant under multiplicative ensemble inflation.
3. **Section 5.3 digital twin instantiation (`dx = 40`, `dy = 20`, `M = 10`)**: multiplicative
   inflation factor `lorenz96MultInflFactor` (`10001 / 10000` at `Δt = 1 / 1000`), Gaspari--Cohn
   localized state and costate-state covariances `lorenz96LocalizedCov` and
   `lorenz96LocalizedCostateCov` at radius `r_loc = 8`, zero-diffusion (`Σ = 0`) state and
   costate velocities `lorenz96DigitalTwinStateVel` and `lorenz96DigitalTwinCostateVel`, and the
   joint verification theorem `lorenz96DigitalTwin_joint_properties`.

## Main declarations

* Lorenz-96 dynamics and `ZMod` bridges: `toZModVec`, `ofZModVec`, `lorenz96Advection`,
  `lorenz96Advection_coord_eq`, `lorenz96Drift`, `lorenz96Drift_coord_eq`,
  `lorenz96ControlledDrift`, `lorenz96ControlledDrift_eq_twinControlledDrift`,
  `inner_lorenz96Advection_self`, `inner_lorenz96Drift_self`, `inner_lorenz96Drift_self_le`,
  `inner_lorenz96Drift_self_nonpos_of_le`, `hasDerivAt_half_norm_sq_lorenz96Drift_zero`,
  `lorenz96Drift_const_eq_zero`, `lorenz96Drift_zero_ne_zero`, `contDiff_lorenz96Drift`,
  `lorenz96Jacobian`, `lorenz96Jacobian_entry_eq`, `hasFDerivAt_lorenz96Drift`,
  `toEuclideanLin_lorenz96Jacobian_eq_fderiv`, `euclideanJacobianMat_lorenz96Drift`,
  `divergence_lorenz96Drift`, `divergence_lorenz96Drift_forty_neg`.
* Running cost, observations, and energy norm: `lorenz96RunningCost`,
  `contDiff_lorenz96RunningCost`, `lorenz96RunningCost_nonneg`, `lorenz96RunningCost_eq_zero_iff`,
  `strictConvexOn_lorenz96RunningCost`, `gradient_lorenz96RunningCost`, `altSubsampleObsMat`,
  `altSubsampleObsMat_mul_transpose`, `toEuclideanLin_altSubsampleObsMat_apply`,
  `lorenz96ObsMat`, `lorenz96ObsMat_mul_transpose`, `lorenz96EnergyNorm`,
  `lorenz96EnergyNorm_eq_lorenz96Energy`, `lorenz96EnergyNorm_nonneg`,
  `lorenz96EnergyNorm_eq_zero_iff`, `lorenz96EnergyNorm_empMeanVec_multInflateEnsemble`.
* Section 5.3 digital twin instantiation: `gaspariCohnLocMat_pos_of_lt`,
  `lorenz96MultInflFactor`, `lorenz96LocalizedCov`, `lorenz96LocalizedCostateCov`,
  `lorenz96DigitalTwinStateVel`, `lorenz96DigitalTwinCostateVel`,
  `empControlRepaired_one_eq_neg_empMeanVec`, `lorenz96DigitalTwinCostateVel_eq`,
  `lorenz96DigitalTwin_joint_properties`, `exists_pos_dotProduct_empStateCovMat_fin_10_40`.

## Source correspondence

From `main_JCP_DT.tex` (`arXiv:2510.00937v3`), Section
`\label{sec:num_L96}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00937

open Filter InnerProductSpace PaperLib Set Topology
open scoped Matrix RealInnerProductSpace

private lemma toEuclideanLin_coord {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin A v) i = ∑ j : Fin n, A i j * v j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_one_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) u = u := by
  change (Matrix.toLpLin 2 2 (1 : Matrix (Fin d) (Fin d) ℝ)) u = u
  rw [Matrix.toLpLin_one]
  rfl

/-! ### 1. Lorenz-96 Vector Field, Energy Balance, Equilibria, and Divergence -/

section Lorenz96Dynamics

variable {dx : ℕ}

/-- Embed a periodic lattice profile `v : ZMod dx → ℝ` into `EuclideanSpace ℝ (Fin dx)`. -/
def ofZModVec (v : ZMod dx → ℝ) : EuclideanSpace ℝ (Fin dx) :=
  WithLp.toLp 2 fun i : Fin dx ↦ v (i.val : ZMod dx)

/-- Definitional unfolding of `ofZModVec`. -/
theorem ofZModVec_def :
    ofZModVec (dx := dx) = fun v ↦ WithLp.toLp 2 fun i : Fin dx ↦ v (i.val : ZMod dx) := by
  ext v i
  rw [ofZModVec, PiLp.toLp_apply]

@[simp, grind =]
theorem ofZModVec_apply (v : ZMod dx → ℝ) (i : Fin dx) :
    ofZModVec v i = v (i.val : ZMod dx) := by
  rw [ofZModVec, PiLp.toLp_apply]

private def ofZModCLM : (ZMod dx → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin dx) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dx ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (i.val : ZMod dx))

private lemma ofZModCLM_apply (v : ZMod dx → ℝ) :
    ofZModCLM v = ofZModVec v := by
  ext i
  rw [ofZModVec_apply]
  rfl

variable [NeZero dx]

/-- View a Euclidean vector `x : EuclideanSpace ℝ (Fin dx)` as a periodic lattice profile
`ZMod dx → ℝ`. -/
def toZModVec (x : EuclideanSpace ℝ (Fin dx)) : ZMod dx → ℝ :=
  fun i ↦ x ⟨i.val, ZMod.val_lt i⟩

/-- Definitional unfolding of `toZModVec`. -/
theorem toZModVec_def :
    toZModVec (dx := dx) = fun x i ↦ x ⟨i.val, ZMod.val_lt i⟩ := by
  ext x i
  rw [toZModVec]

@[simp, grind =]
theorem toZModVec_apply (x : EuclideanSpace ℝ (Fin dx)) (i : ZMod dx) :
    toZModVec x i = x ⟨i.val, ZMod.val_lt i⟩ := by
  rw [toZModVec]

@[simp]
theorem toZModVec_ofZModVec (v : ZMod dx → ℝ) : toZModVec (ofZModVec v) = v := by
  ext i
  rw [toZModVec_apply, ofZModVec_apply, ZMod.natCast_zmod_val]

@[simp]
theorem ofZModVec_toZModVec (x : EuclideanSpace ℝ (Fin dx)) : ofZModVec (toZModVec x) = x := by
  ext i
  rw [ofZModVec_apply, toZModVec_apply]
  exact congrArg x (Fin.ext (ZMod.val_natCast_of_lt i.isLt))

@[simp]
theorem toZModVec_eq_zero_iff (x : EuclideanSpace ℝ (Fin dx)) : toZModVec x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ofZModVec_toZModVec x, h]
    ext i
    rw [ofZModVec_apply, Pi.zero_apply, PiLp.zero_apply]
  · subst h
    ext i
    rw [toZModVec_apply, PiLp.zero_apply, Pi.zero_apply]

private lemma natCast_fin_val_eq_finEquiv (i : Fin dx) :
    (i.val : ZMod dx) = (ZMod.finEquiv dx).toEquiv i := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne dx) with ⟨n, rfl⟩
  exact ZMod.val_injective (n + 1) (ZMod.val_natCast_of_lt i.isLt)

private lemma finToZMod_add_one (i : Fin dx) :
    ((i + 1 : Fin dx).val : ZMod dx) = (i.val : ZMod dx) + 1 := by
  rw [natCast_fin_val_eq_finEquiv, natCast_fin_val_eq_finEquiv]
  change (ZMod.finEquiv dx) (i + 1) = (ZMod.finEquiv dx) i + 1
  rw [map_add, map_one]

private lemma finToZMod_sub_one (i : Fin dx) :
    ((i - 1 : Fin dx).val : ZMod dx) = (i.val : ZMod dx) - 1 := by
  rw [natCast_fin_val_eq_finEquiv, natCast_fin_val_eq_finEquiv]
  change (ZMod.finEquiv dx) (i - 1) = (ZMod.finEquiv dx) i - 1
  rw [map_sub, map_one]

private lemma finToZMod_sub_two (i : Fin dx) :
    ((i - 2 : Fin dx).val : ZMod dx) = (i.val : ZMod dx) - 2 := by
  have h2f : (2 : Fin dx) = 1 + 1 := Fin.ext (by simp [Fin.val_add])
  have h2z : (2 : ZMod dx) = 1 + 1 := (one_add_one_eq_two).symm
  rw [h2f, h2z, natCast_fin_val_eq_finEquiv, natCast_fin_val_eq_finEquiv]
  change (ZMod.finEquiv dx) (i - (1 + 1)) = (ZMod.finEquiv dx) i - (1 + 1)
  rw [map_sub, map_add, map_one]

private lemma finToZMod_eq_iff (i j : Fin dx) :
    ((i.val : ZMod dx) = (j.val : ZMod dx)) ↔ i = j := by
  rw [natCast_fin_val_eq_finEquiv, natCast_fin_val_eq_finEquiv,
    (ZMod.finEquiv dx).toEquiv.injective.eq_iff]

private lemma toZModVec_natCast_fin (x : EuclideanSpace ℝ (Fin dx)) (i : Fin dx) :
    toZModVec x (i.val : ZMod dx) = x i := by
  rw [toZModVec_apply]
  exact congrArg x (Fin.ext (ZMod.val_natCast_of_lt i.isLt))

private def toZModCLM : EuclideanSpace ℝ (Fin dx) →L[ℝ] (ZMod dx → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    PiLp.proj 2 (fun _ : Fin dx ↦ ℝ) ⟨j.val, ZMod.val_lt j⟩

private lemma toZModCLM_apply (x : EuclideanSpace ℝ (Fin dx)) :
    toZModCLM x = toZModVec x := by
  ext j
  rw [toZModVec_apply]
  rfl

/-- Periodic quadratic advection term `(x (i + 1) - x (i - 2)) * x (i - 1)` of the
$d_x$-dimensional Lorenz-96 model, defined via `Dynamics.lorenz96Advection`. -/
def lorenz96Advection (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  ofZModVec (Dynamics.lorenz96Advection (toZModVec x))

/-- Coordinate bridge relating `lorenz96Advection` to `Dynamics.lorenz96Advection`. -/
theorem lorenz96Advection_coord_eq (x : EuclideanSpace ℝ (Fin dx)) (i : Fin dx) :
    lorenz96Advection x i = Dynamics.lorenz96Advection (toZModVec x) (i.val : ZMod dx) := by
  rw [lorenz96Advection, ofZModVec_apply]

@[simp, grind =]
theorem lorenz96Advection_apply (x : EuclideanSpace ℝ (Fin dx)) (i : Fin dx) :
    lorenz96Advection x i = (x (i + 1) - x (i - 2)) * x (i - 1) := by
  rw [lorenz96Advection_coord_eq]
  simp only [Dynamics.lorenz96Advection_def, ← finToZMod_add_one, ← finToZMod_sub_two,
    ← finToZMod_sub_one, toZModVec_natCast_fin]

/-- Definitional unfolding of `lorenz96Advection`. -/
theorem lorenz96Advection_def :
    lorenz96Advection (dx := dx) =
      fun x ↦ WithLp.toLp 2 fun i : Fin dx ↦ (x (i + 1) - x (i - 2)) * x (i - 1) := by
  ext x i
  rw [lorenz96Advection_apply, PiLp.toLp_apply]

/-- Uncontrolled $d_x$-dimensional Lorenz-96 drift vector field
`b(x)ᵢ = (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F`, defined via `Dynamics.lorenz96Vec`. -/
def lorenz96Drift (F : ℝ) (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  ofZModVec (Dynamics.lorenz96Vec F (toZModVec x))

/-- Coordinate bridge relating `lorenz96Drift` to `Dynamics.lorenz96Vec`. -/
theorem lorenz96Drift_coord_eq (F : ℝ) (x : EuclideanSpace ℝ (Fin dx)) (i : Fin dx) :
    lorenz96Drift F x i = Dynamics.lorenz96Vec F (toZModVec x) (i.val : ZMod dx) := by
  rw [lorenz96Drift, ofZModVec_apply]

@[simp, grind =]
theorem lorenz96Drift_apply (F : ℝ) (x : EuclideanSpace ℝ (Fin dx)) (i : Fin dx) :
    lorenz96Drift F x i = (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F := by
  rw [lorenz96Drift_coord_eq]
  simp only [Dynamics.lorenz96Vec_def, Dynamics.lorenz96Advection_def, ← finToZMod_add_one,
    ← finToZMod_sub_two, ← finToZMod_sub_one, toZModVec_natCast_fin]

/-- Definitional unfolding of `lorenz96Drift`. -/
theorem lorenz96Drift_def (F : ℝ) :
    lorenz96Drift (dx := dx) F =
      fun x ↦ WithLp.toLp 2 fun i : Fin dx ↦ (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F := by
  ext x i
  rw [lorenz96Drift_apply, PiLp.toLp_apply]

/-- Controlled Lorenz-96 drift `lorenz96Drift F x + u` with full-state actuation `G = I`. -/
def lorenz96ControlledDrift (F : ℝ) (x u : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dx) :=
  lorenz96Drift F x + u

/-- Definitional unfolding of `lorenz96ControlledDrift`. -/
theorem lorenz96ControlledDrift_def (F : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    lorenz96ControlledDrift F x = fun u ↦ lorenz96Drift F x + u := by
  ext u i
  rw [lorenz96ControlledDrift]

@[simp, grind =]
theorem lorenz96ControlledDrift_apply (F : ℝ) (x u : EuclideanSpace ℝ (Fin dx)) :
    lorenz96ControlledDrift F x u = lorenz96Drift F x + u := by
  rw [lorenz96ControlledDrift]

/-- Compatibility of `lorenz96ControlledDrift` with `twinControlledDrift` at `G = 1`. -/
theorem lorenz96ControlledDrift_eq_twinControlledDrift (F : ℝ)
    (x u : EuclideanSpace ℝ (Fin dx)) :
    lorenz96ControlledDrift F x u =
      twinControlledDrift (lorenz96Drift F) (fun _ ↦ 1) u x := by
  rw [lorenz96ControlledDrift_apply, twinControlledDrift_apply, toEuclideanLin_one_apply]

/-- Exact energy conservation of the Lorenz-96 quadratic advection nonlinearity:
`⟪x, lorenz96Advection x⟫_ℝ = 0` for all `x` and all `dx` (`[NeZero dx]`). -/
theorem inner_lorenz96Advection_self (x : EuclideanSpace ℝ (Fin dx)) :
    ⟪x, lorenz96Advection x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial, lorenz96Advection_coord_eq]
  have hsum : (∑ i : Fin dx, Dynamics.lorenz96Advection (toZModVec x) (i.val : ZMod dx) * x i) =
      ∑ j : ZMod dx, toZModVec x j * Dynamics.lorenz96Advection (toZModVec x) j := by
    refine Fintype.sum_equiv (ZMod.finEquiv dx).toEquiv _ _ fun i ↦ ?_
    rw [← natCast_fin_val_eq_finEquiv, toZModVec_natCast_fin, mul_comm]
  rw [hsum, Dynamics.sum_mul_lorenz96Advection]

/-- Exact quadratic energy balance `⟪x, lorenz96Drift F x⟫_ℝ = -‖x‖² + F ∑ᵢ xᵢ`. -/
theorem inner_lorenz96Drift_self (F : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    ⟪x, lorenz96Drift F x⟫_ℝ = -‖x‖ ^ 2 + F * ∑ i : Fin dx, x i := by
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial, lorenz96Drift_coord_eq]
  have hsum : (∑ i : Fin dx, Dynamics.lorenz96Vec F (toZModVec x) (i.val : ZMod dx) * x i) =
      ∑ j : ZMod dx, toZModVec x j * Dynamics.lorenz96Vec F (toZModVec x) j := by
    refine Fintype.sum_equiv (ZMod.finEquiv dx).toEquiv _ _ fun i ↦ ?_
    rw [← natCast_fin_val_eq_finEquiv, toZModVec_natCast_fin, mul_comm]
  have hsq : ∑ j : ZMod dx, (toZModVec x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Fintype.sum_equiv (ZMod.finEquiv dx).toEquiv _ _ fun i ↦ ?_).symm
    rw [← natCast_fin_val_eq_finEquiv, toZModVec_natCast_fin, Real.norm_eq_abs, sq_abs]
  have hlin : ∑ j : ZMod dx, toZModVec x j = ∑ i : Fin dx, x i := by
    refine (Fintype.sum_equiv (ZMod.finEquiv dx).toEquiv _ _ fun i ↦ ?_).symm
    rw [← natCast_fin_val_eq_finEquiv, toZModVec_natCast_fin]
  rw [hsum, Dynamics.sum_mul_lorenz96Vec, hsq, hlin]

/-- Cauchy--Schwarz upper bound `⟪x, lorenz96Drift F x⟫_ℝ ≤ -‖x‖² + √dx * |F| * ‖x‖`. -/
theorem inner_lorenz96Drift_self_le (F : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    ⟪x, lorenz96Drift F x⟫_ℝ ≤ -‖x‖ ^ 2 + Real.sqrt dx * |F| * ‖x‖ := by
  rw [inner_lorenz96Drift_self]
  let ones : EuclideanSpace ℝ (Fin dx) := WithLp.toLp 2 (fun _ : Fin dx ↦ (1 : ℝ))
  have hones : ‖ones‖ = Real.sqrt dx := by
    rw [EuclideanSpace.norm_eq]
    simp only [ones, Real.norm_eq_abs, abs_one, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum_eq : ∑ i : Fin dx, x i = ⟪x, ones⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, PiLp.toLp_apply, one_mul]
  have hcs : |∑ i : Fin dx, x i| ≤ ‖x‖ * Real.sqrt dx := by
    rw [hsum_eq, ← hones]
    exact abs_real_inner_le_norm x ones
  have hF : F * ∑ i : Fin dx, x i ≤ Real.sqrt dx * |F| * ‖x‖ := by
    calc F * ∑ i : Fin dx, x i
        ≤ |F * ∑ i : Fin dx, x i| := le_abs_self _
      _ = |F| * |∑ i : Fin dx, x i| := abs_mul F _
      _ ≤ |F| * (‖x‖ * Real.sqrt dx) := mul_le_mul_of_nonneg_left hcs (abs_nonneg F)
      _ = Real.sqrt dx * |F| * ‖x‖ := by ring
  linarith

/-- Absorbing-ball dissipation: outside the ball of radius `√dx * |F|`, the Lorenz-96 drift points
inward, `⟪x, lorenz96Drift F x⟫_ℝ ≤ 0`. -/
theorem inner_lorenz96Drift_self_nonpos_of_le {F : ℝ} {x : EuclideanSpace ℝ (Fin dx)}
    (hx : Real.sqrt dx * |F| ≤ ‖x‖) :
    ⟪x, lorenz96Drift F x⟫_ℝ ≤ 0 := by
  have hle := inner_lorenz96Drift_self_le F x
  have hmul : Real.sqrt dx * |F| * ‖x‖ ≤ ‖x‖ * ‖x‖ :=
    mul_le_mul_of_nonneg_right hx (norm_nonneg x)
  nlinarith

/-- Unforced energy decay: along any trajectory solving `x'(t) = lorenz96Drift 0 (x t)`, the
energy `(1 / 2) ‖x t‖²` satisfies `d/dt ((1 / 2) ‖x t‖²) = -‖x t‖² ≤ 0`. -/
theorem hasDerivAt_half_norm_sq_lorenz96Drift_zero {t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin dx)} (hx : HasDerivAt x (lorenz96Drift 0 (x t)) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖x s‖ ^ 2) (-‖x t‖ ^ 2) t := by
  have hinner : HasDerivAt (fun s ↦ ⟪x s, x s⟫_ℝ)
      (⟪x t, lorenz96Drift 0 (x t)⟫_ℝ + ⟪lorenz96Drift 0 (x t), x t⟫_ℝ) t :=
    hx.inner ℝ hx
  have hhalf : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪x s, x s⟫_ℝ)
      ((1 / 2 : ℝ) * (⟪x t, lorenz96Drift 0 (x t)⟫_ℝ + ⟪lorenz96Drift 0 (x t), x t⟫_ℝ)) t :=
    hinner.const_mul (1 / 2 : ℝ)
  have hfun : (fun s ↦ (1 / 2 : ℝ) * ⟪x s, x s⟫_ℝ) = fun s ↦ (1 / 2 : ℝ) * ‖x s‖ ^ 2 := by
    ext s; rw [real_inner_self_eq_norm_sq]
  rw [hfun] at hhalf
  refine hhalf.congr_deriv ?_
  have hval := inner_lorenz96Drift_self 0 (x t)
  have hcomm := real_inner_comm (x t) (lorenz96Drift 0 (x t))
  linarith

/-- Uniform equilibrium `x = (F, …, F)ᵀ` of `lorenz96Drift F`. -/
@[simp]
theorem lorenz96Drift_const_eq_zero (F : ℝ) :
    lorenz96Drift F (WithLp.toLp 2 fun _ : Fin dx ↦ F) = 0 := by
  have hto : toZModVec (WithLp.toLp 2 fun _ : Fin dx ↦ F) = fun _ : ZMod dx ↦ F := by
    ext j
    rw [toZModVec_apply, PiLp.toLp_apply]
  rw [lorenz96Drift, hto, (Dynamics.lorenz96Vec_const_eq_zero_iff F F).mpr rfl]
  ext i
  rw [ofZModVec_apply, Pi.zero_apply, PiLp.zero_apply]

/-- Whenever `F ≠ 0`, the target state `0` is not an equilibrium of `lorenz96Drift F`. -/
theorem lorenz96Drift_zero_ne_zero {F : ℝ} (hF : F ≠ 0) :
    lorenz96Drift (dx := dx) F 0 ≠ 0 := by
  intro h0
  have h0' : Dynamics.lorenz96Vec F (fun _ : ZMod dx ↦ (0 : ℝ)) = 0 := by
    have hto := congrArg toZModVec h0
    have hzero : toZModVec (0 : EuclideanSpace ℝ (Fin dx)) = fun _ : ZMod dx ↦ (0 : ℝ) := by
      change toZModVec (0 : EuclideanSpace ℝ (Fin dx)) = 0
      rw [toZModVec_eq_zero_iff]
    rwa [lorenz96Drift, toZModVec_ofZModVec, hzero] at hto
  exact hF ((Dynamics.lorenz96Vec_const_eq_zero_iff F 0).mp h0').symm

/-- Smoothness (`C^ω`, hence `C^∞`) of the Lorenz-96 vector field `lorenz96Drift F`. -/
theorem contDiff_lorenz96Drift (F : ℝ) : ContDiff ℝ ⊤ (lorenz96Drift (dx := dx) F) := by
  have hfn : lorenz96Drift (dx := dx) F =
      fun x ↦ ofZModCLM (Dynamics.lorenz96Vec (n := dx) F (toZModCLM x)) := by
    ext x i
    rw [ofZModCLM_apply, toZModCLM_apply, lorenz96Drift]
  rw [hfn]
  exact ofZModCLM.contDiff.comp
    ((Dynamics.contDiff_lorenz96Vec (n := dx) F).comp toZModCLM.contDiff)

/-- Exact Jacobian matrix `D b(x)` of `lorenz96Drift F` at `x ∈ ℝ^{dx}`, defined via
`Dynamics.lorenz96Jacobian`. -/
def lorenz96Jacobian (x : EuclideanSpace ℝ (Fin dx)) : Matrix (Fin dx) (Fin dx) ℝ :=
  Matrix.of fun i j ↦
    Dynamics.lorenz96Jacobian (toZModVec x) (i.val : ZMod dx) (j.val : ZMod dx)

/-- Entrywise bridge relating `lorenz96Jacobian` to `Dynamics.lorenz96Jacobian`. -/
theorem lorenz96Jacobian_entry_eq (x : EuclideanSpace ℝ (Fin dx)) (i j : Fin dx) :
    lorenz96Jacobian x i j =
      Dynamics.lorenz96Jacobian (toZModVec x) (i.val : ZMod dx) (j.val : ZMod dx) := by
  rw [lorenz96Jacobian, Matrix.of_apply]

@[simp, grind =]
theorem lorenz96Jacobian_apply (x : EuclideanSpace ℝ (Fin dx)) (i j : Fin dx) :
    lorenz96Jacobian x i j =
      (if j = i + 1 then x (i - 1) else 0) - (if j = i - 2 then x (i - 1) else 0) +
        (if j = i - 1 then x (i + 1) - x (i - 2) else 0) - (if j = i then 1 else 0) := by
  rw [lorenz96Jacobian_entry_eq, Dynamics.lorenz96Jacobian_def, Matrix.of_apply]
  simp only [← finToZMod_add_one, ← finToZMod_sub_two, ← finToZMod_sub_one, finToZMod_eq_iff,
    toZModVec_natCast_fin]
  split_ifs <;> ring

/-- Definitional unfolding of `lorenz96Jacobian`. -/
theorem lorenz96Jacobian_def (x : EuclideanSpace ℝ (Fin dx)) :
    lorenz96Jacobian x = Matrix.of fun i j ↦
      (if j = i + 1 then x (i - 1) else 0) - (if j = i - 2 then x (i - 1) else 0) +
        (if j = i - 1 then x (i + 1) - x (i - 2) else 0) - (if j = i then 1 else 0) := by
  ext i j
  rw [lorenz96Jacobian_apply, Matrix.of_apply]

/-- Exact Fréchet derivative of `lorenz96Drift F` represented by `lorenz96Jacobian x`. -/
theorem hasFDerivAt_lorenz96Drift (F : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    HasFDerivAt (lorenz96Drift F)
      (Matrix.toEuclideanLin (lorenz96Jacobian x)).toContinuousLinearMap x := by
  have hfn : lorenz96Drift (dx := dx) F =
      fun z ↦ ofZModCLM (Dynamics.lorenz96Vec (n := dx) F (toZModCLM z)) := by
    ext z i
    rw [ofZModCLM_apply, toZModCLM_apply, lorenz96Drift]
  have hd : HasFDerivAt (fun z ↦ ofZModCLM (Dynamics.lorenz96Vec (n := dx) F (toZModCLM z)))
      (ofZModCLM.comp ((Dynamics.lorenz96FDerivCLM (toZModCLM x)).comp toZModCLM)) x :=
    ofZModCLM.hasFDerivAt.comp x
      ((Dynamics.hasFDerivAt_lorenz96Vec F (toZModCLM x)).comp x toZModCLM.hasFDerivAt)
  rw [hfn]
  refine hd.congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ofZModCLM_apply, ofZModVec_apply, Dynamics.lorenz96FDerivCLM_def,
    ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, toZModCLM_apply, toEuclideanLin_coord]
  refine (Fintype.sum_equiv (ZMod.finEquiv dx).toEquiv _ _ fun j ↦ ?_).symm
  rw [← natCast_fin_val_eq_finEquiv, lorenz96Jacobian_entry_eq, toZModVec_natCast_fin]

/-- The Jacobian matrix `lorenz96Jacobian x` represents `fderiv ℝ (lorenz96Drift F) x` on every
tangent vector `v`. -/
theorem toEuclideanLin_lorenz96Jacobian_eq_fderiv (F : ℝ)
    (x v : EuclideanSpace ℝ (Fin dx)) :
    Matrix.toEuclideanLin (lorenz96Jacobian x) v = fderiv ℝ (lorenz96Drift F) x v := by
  rw [(hasFDerivAt_lorenz96Drift F x).fderiv]
  rfl

/-- Compatibility of `euclideanJacobianMat (lorenz96Drift F) x` with `lorenz96Jacobian x`. -/
theorem euclideanJacobianMat_lorenz96Drift (F : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    euclideanJacobianMat (lorenz96Drift F) x = lorenz96Jacobian x := by
  ext i j
  rw [euclideanJacobianMat_apply, ← toEuclideanLin_lorenz96Jacobian_eq_fderiv,
    toEuclideanLin_coord]
  simp [PiLp.single_apply]

/-- Constant negative phase-space divergence `∇ · b(x) = -(dx : ℝ)` of the Lorenz-96 vector field
for all dimensions `3 ≤ dx`. -/
theorem divergence_lorenz96Drift (hdx : 3 ≤ dx) (F : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    (∑ i : Fin dx, (fderiv ℝ (lorenz96Drift F) x (EuclideanSpace.single i 1)) i) = -(dx : ℝ) := by
  have hdiag : ∀ i : Fin dx,
      (fderiv ℝ (lorenz96Drift F) x (EuclideanSpace.single i 1)) i =
        Dynamics.lorenz96Jacobian (toZModVec x) (i.val : ZMod dx) (i.val : ZMod dx) := by
    intro i
    rw [← toEuclideanLin_lorenz96Jacobian_eq_fderiv F x, toEuclideanLin_coord]
    have hsingle : ∑ j : Fin dx, lorenz96Jacobian x i j * (EuclideanSpace.single i (1 : ℝ)) j =
        lorenz96Jacobian x i i := by
      simp [PiLp.single_apply]
    rw [hsingle, lorenz96Jacobian_entry_eq]
  simp_rw [hdiag]
  have hsum : (∑ i : Fin dx,
      Dynamics.lorenz96Jacobian (toZModVec x) (i.val : ZMod dx) (i.val : ZMod dx)) =
      Matrix.trace (Dynamics.lorenz96Jacobian (toZModVec x)) := by
    rw [Matrix.trace]
    refine Fintype.sum_equiv (ZMod.finEquiv dx).toEquiv _ _ fun i ↦ ?_
    rw [← natCast_fin_val_eq_finEquiv]
    rfl
  rw [hsum, Dynamics.trace_lorenz96Jacobian hdx (toZModVec x)]

/-- Specialization to Section 5.3 (`dx = 40`, `F = 10`): constant negative phase-space
divergence `-40 < 0`. -/
theorem divergence_lorenz96Drift_forty_neg (x : EuclideanSpace ℝ (Fin 40)) :
    (∑ i : Fin 40, (fderiv ℝ (lorenz96Drift 10) x (EuclideanSpace.single i 1)) i) = -40 ∧
      (-40 : ℝ) < 0 := by
  rw [divergence_lorenz96Drift (by omega) 10 x]
  norm_num

end Lorenz96Dynamics

/-! ### 2. Quadratic Running Cost, Alternating Subsampled Observations, and Energy Norm -/

section CostObsAndEnergy

variable {dx dy M : ℕ}

/-- Quadratic running cost `c(x) = (ρ / 2) * ‖x‖²` stabilizing `x = 0` (`ρ = 100` in Section
5.3). -/
def lorenz96RunningCost (ρ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  (ρ / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `lorenz96RunningCost`. -/
theorem lorenz96RunningCost_def (ρ : ℝ) :
    lorenz96RunningCost (dx := dx) ρ = fun x ↦ (ρ / 2) * ‖x‖ ^ 2 := by
  ext x
  rw [lorenz96RunningCost]

@[simp, grind =]
theorem lorenz96RunningCost_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    lorenz96RunningCost ρ x = (ρ / 2) * ‖x‖ ^ 2 := by
  rw [lorenz96RunningCost]

/-- Smoothness (`C^∞`) of `lorenz96RunningCost ρ`. -/
theorem contDiff_lorenz96RunningCost (ρ : ℝ) :
    ContDiff ℝ ⊤ (lorenz96RunningCost (dx := dx) ρ) := by
  rw [lorenz96RunningCost_def]
  exact contDiff_const.mul (contDiff_id.norm_sq ℝ)

/-- Nonnegativity of `lorenz96RunningCost ρ` for `0 ≤ ρ`. -/
theorem lorenz96RunningCost_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (x : EuclideanSpace ℝ (Fin dx)) :
    0 ≤ lorenz96RunningCost ρ x := by
  rw [lorenz96RunningCost_apply]
  positivity

/-- For `0 < ρ`, `lorenz96RunningCost ρ x = 0` holds if and only if `x = 0`. -/
theorem lorenz96RunningCost_eq_zero_iff {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    lorenz96RunningCost ρ x = 0 ↔ x = 0 := by
  rw [lorenz96RunningCost_apply, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  have hρ2 : ρ / 2 ≠ 0 := by positivity
  simp [hρ2]

/-- For `0 < ρ`, `lorenz96RunningCost ρ` is strictly convex on all of `ℝ^{dx}`. -/
theorem strictConvexOn_lorenz96RunningCost {ρ : ℝ} (hρ : 0 < ρ) :
    StrictConvexOn ℝ univ (lorenz96RunningCost (dx := dx) ρ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [lorenz96RunningCost_apply, smul_eq_mul]
  have hquad : ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      norm_sub_sq_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  rw [hquad]
  have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hstrict : 0 < (ρ / 2) * (a * b * ‖x - y‖ ^ 2) := by positivity
  linarith

/-- Exact Euclidean gradient `∇ c(x) = ρ • x` of `lorenz96RunningCost ρ`. -/
@[simp]
theorem gradient_lorenz96RunningCost (ρ : ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    gradient (lorenz96RunningCost ρ) x = ρ • x := by
  have hfun : lorenz96RunningCost (dx := dx) ρ =
      fun y : EuclideanSpace ℝ (Fin dx) ↦ ρ / 2 * ‖y‖ ^ 2 + 0 := by
    ext y
    rw [lorenz96RunningCost_apply, add_zero]
  rw [hfun]
  exact TauCeti.gradient_mul_norm_sq_add ρ 0 x

/-- Alternating subsampling matrix `H ∈ ℝ^{m × 2m}` observing every second component with parity
`offset : Fin 2` (`j = 2 * i + offset`). -/
def altSubsampleObsMat (m : ℕ) (offset : Fin 2) : Matrix (Fin m) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j ↦ if j.val = 2 * i.val + offset.val then 1 else 0

/-- Definitional unfolding of `altSubsampleObsMat`. -/
theorem altSubsampleObsMat_def (m : ℕ) (offset : Fin 2) :
    altSubsampleObsMat m offset =
      Matrix.of fun i j ↦ if j.val = 2 * i.val + offset.val then 1 else 0 := by
  rw [altSubsampleObsMat]

@[simp, grind =]
theorem altSubsampleObsMat_apply (m : ℕ) (offset : Fin 2) (i : Fin m) (j : Fin (2 * m)) :
    altSubsampleObsMat m offset i j = if j.val = 2 * i.val + offset.val then 1 else 0 := by
  rw [altSubsampleObsMat, Matrix.of_apply]

/-- Row-orthonormality `H * Hᵀ = 1` of the alternating subsampling observation matrix. -/
theorem altSubsampleObsMat_mul_transpose (m : ℕ) (offset : Fin 2) :
    altSubsampleObsMat m offset * (altSubsampleObsMat m offset)ᵀ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hlt : 2 * i.val + offset.val < 2 * m := by omega
  let j₀ : Fin (2 * m) := ⟨2 * i.val + offset.val, hlt⟩
  have hterm : ∀ j : Fin (2 * m),
      altSubsampleObsMat m offset i j * (altSubsampleObsMat m offset)ᵀ j k =
        if j = j₀ then (if i = k then 1 else 0) else 0 := by
    intro j
    rw [Matrix.transpose_apply, altSubsampleObsMat_apply, altSubsampleObsMat_apply]
    by_cases hj : j = j₀
    · subst hj
      simp only [j₀, ↓reduceIte, one_mul]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : 2 * i.val + offset.val ≠ 2 * k.val + offset.val := by
          intro heq; exact hik (Fin.ext (by omega))
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne,
          ite_eq_right_iff.mpr fun h' ↦ absurd h' hik]
    · have hne : j.val ≠ 2 * i.val + offset.val := fun heq ↦ hj (Fin.ext heq)
      simp [hj, hne]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Coordinatewise action `(H x)ᵢ = x_{2i + offset}` of `altSubsampleObsMat m offset`. -/
theorem toEuclideanLin_altSubsampleObsMat_apply (m : ℕ) (offset : Fin 2)
    (x : EuclideanSpace ℝ (Fin (2 * m))) (i : Fin m) :
    (Matrix.toEuclideanLin (altSubsampleObsMat m offset) x) i =
      x ⟨2 * i.val + offset.val, by omega⟩ := by
  rw [toEuclideanLin_coord]
  let j₀ : Fin (2 * m) := ⟨2 * i.val + offset.val, by omega⟩
  have hterm : ∀ j : Fin (2 * m), altSubsampleObsMat m offset i j * x j =
      if j = j₀ then x j₀ else 0 := by
    intro j
    rw [altSubsampleObsMat_apply]
    by_cases hj : j = j₀
    · subst hj; simp [j₀]
    · have hne : j.val ≠ 2 * i.val + offset.val := fun heq ↦ hj (Fin.ext heq)
      simp [hj, hne]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, j₀]

/-- Section 5.3 Lorenz-96 observation matrix `H ∈ ℝ^{20 × 40}` observing every second state
component. -/
def lorenz96ObsMat (offset : Fin 2) : Matrix (Fin 20) (Fin 40) ℝ :=
  altSubsampleObsMat 20 offset

/-- Definitional unfolding of `lorenz96ObsMat`. -/
theorem lorenz96ObsMat_def (offset : Fin 2) :
    lorenz96ObsMat offset = altSubsampleObsMat 20 offset := by
  rw [lorenz96ObsMat]

@[simp, grind =]
theorem lorenz96ObsMat_apply (offset : Fin 2) (i : Fin 20) (j : Fin 40) :
    lorenz96ObsMat offset i j = if j.val = 2 * i.val + offset.val then 1 else 0 := by
  rw [lorenz96ObsMat, altSubsampleObsMat_apply]

/-- Row-orthonormality `lorenz96ObsMat offset * (lorenz96ObsMat offset)ᵀ = 1`. -/
theorem lorenz96ObsMat_mul_transpose (offset : Fin 2) :
    lorenz96ObsMat offset * (lorenz96ObsMat offset)ᵀ = 1 := by
  rw [lorenz96ObsMat_def]
  exact altSubsampleObsMat_mul_transpose 20 offset

/-- Scaled energy norm `e(m) = (1 / (2 * dx)) * ‖m‖²` from `\label{eq:energy norm}`. -/
def lorenz96EnergyNorm (m : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  (1 / (2 * (dx : ℝ))) * ‖m‖ ^ 2

/-- Definitional unfolding of `lorenz96EnergyNorm`. -/
theorem lorenz96EnergyNorm_def :
    lorenz96EnergyNorm (dx := dx) = fun m ↦ (1 / (2 * (dx : ℝ))) * ‖m‖ ^ 2 := by
  ext m
  rw [lorenz96EnergyNorm]

@[simp, grind =]
theorem lorenz96EnergyNorm_apply (m : EuclideanSpace ℝ (Fin dx)) :
    lorenz96EnergyNorm m = (1 / (2 * (dx : ℝ))) * ‖m‖ ^ 2 := by
  rw [lorenz96EnergyNorm]

/-- Bridge relating `lorenz96EnergyNorm` to `Dynamics.lorenz96Energy` under `[NeZero dx]`:
`lorenz96EnergyNorm m = (dx : ℝ)⁻¹ * Dynamics.lorenz96Energy (toZModVec m)`. -/
theorem lorenz96EnergyNorm_eq_lorenz96Energy [NeZero dx] (m : EuclideanSpace ℝ (Fin dx)) :
    lorenz96EnergyNorm m = (dx : ℝ)⁻¹ * Dynamics.lorenz96Energy (toZModVec m) := by
  rw [lorenz96EnergyNorm_apply, Dynamics.lorenz96Energy_def, EuclideanSpace.norm_sq_eq]
  have hsum : (∑ i : Fin dx, ‖m i‖ ^ 2) = ∑ j : ZMod dx, (toZModVec m j) ^ 2 := by
    refine Fintype.sum_equiv (ZMod.finEquiv dx).toEquiv _ _ fun i ↦ ?_
    rw [← natCast_fin_val_eq_finEquiv, toZModVec_natCast_fin, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  ring

/-- Nonnegativity of `lorenz96EnergyNorm`. -/
theorem lorenz96EnergyNorm_nonneg (m : EuclideanSpace ℝ (Fin dx)) :
    0 ≤ lorenz96EnergyNorm m := by
  rw [lorenz96EnergyNorm_apply]
  positivity

/-- For `0 < dx`, `lorenz96EnergyNorm m = 0` holds if and only if `m = 0`. -/
theorem lorenz96EnergyNorm_eq_zero_iff (hdx : 0 < dx) (m : EuclideanSpace ℝ (Fin dx)) :
    lorenz96EnergyNorm m = 0 ↔ m = 0 := by
  have hpos : (1 / (2 * (dx : ℝ))) ≠ 0 := by positivity
  rw [lorenz96EnergyNorm_apply, mul_eq_zero, or_iff_right hpos, sq_eq_zero_iff, norm_eq_zero]

/-- Exact invariance of the ensemble-mean scaled energy norm under multiplicative inflation
`multInflateEnsemble` for `0 < M`. -/
theorem lorenz96EnergyNorm_empMeanVec_multInflateEnsemble (hM : 0 < M) (γInf : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    lorenz96EnergyNorm (empMeanVec (multInflateEnsemble γInf X)) =
      lorenz96EnergyNorm (empMeanVec X) := by
  rw [empMeanVec_multInflateEnsemble hM]

end CostObsAndEnergy

/-! ### 3. Section 5.3 Localization, Inflation, and Digital Twin Instantiation -/

section Lorenz96DigitalTwin

/-- Strict positivity of `gaspariCohnLocMat n c i j` inside the open periodic support
`periodicGridDist n i j < 2 * c` when `0 < c`. -/
theorem gaspariCohnLocMat_pos_of_lt (n : ℕ) {c : ℝ} (hc : 0 < c) {i j : Fin n}
    (hdist : (periodicGridDist n i j : ℝ) < 2 * c) :
    0 < gaspariCohnLocMat n c i j := by
  rw [gaspariCohnLocMat_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
  apply gaspariCohnKernel_pos_of_lt_two
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hc.le)]
  exact (div_lt_iff₀ hc).mpr hdist

/-- Section 5.3 multiplicative covariance inflation factor `γ_inf = 1 + 0.1 * Δt`. -/
def lorenz96MultInflFactor (Δt : ℝ) : ℝ :=
  1 + (1 / 10 : ℝ) * Δt

/-- Definitional unfolding of `lorenz96MultInflFactor`. -/
theorem lorenz96MultInflFactor_def :
    lorenz96MultInflFactor = fun Δt ↦ 1 + (1 / 10 : ℝ) * Δt := by
  ext Δt
  rw [lorenz96MultInflFactor]

@[simp, grind =]
theorem lorenz96MultInflFactor_apply (Δt : ℝ) :
    lorenz96MultInflFactor Δt = 1 + (1 / 10 : ℝ) * Δt := by
  rw [lorenz96MultInflFactor]

/-- Gaspari--Cohn localized empirical state covariance `C^{xx} ⊙ ρ` (`dx = 40`, `r_loc = 8`). -/
def lorenz96LocalizedCov {M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin 40)) :
    Matrix (Fin 40) (Fin 40) ℝ :=
  empStateCovMat X ⊙ gaspariCohnLocMat 40 8

/-- Definitional unfolding of `lorenz96LocalizedCov`. -/
theorem lorenz96LocalizedCov_def {M : ℕ} :
    lorenz96LocalizedCov (M := M) = fun X ↦ empStateCovMat X ⊙ gaspariCohnLocMat 40 8 := by
  ext X i j
  rw [lorenz96LocalizedCov]

@[simp, grind =]
theorem lorenz96LocalizedCov_apply {M : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin 40)) :
    lorenz96LocalizedCov X = empStateCovMat X ⊙ gaspariCohnLocMat 40 8 := by
  rw [lorenz96LocalizedCov]

/-- Gaspari--Cohn localized empirical costate-state cross-covariance `C^{px} ⊙ ρ` (`dx = 40`,
`r_loc = 8`). -/
def lorenz96LocalizedCostateCov {M : ℕ} (X P : Fin M → EuclideanSpace ℝ (Fin 40)) :
    Matrix (Fin 40) (Fin 40) ℝ :=
  empCostateStateCrossCov X P ⊙ gaspariCohnLocMat 40 8

/-- Definitional unfolding of `lorenz96LocalizedCostateCov`. -/
theorem lorenz96LocalizedCostateCov_def {M : ℕ} :
    lorenz96LocalizedCostateCov (M := M) =
      fun X P ↦ empCostateStateCrossCov X P ⊙ gaspariCohnLocMat 40 8 := by
  ext X P i j
  rw [lorenz96LocalizedCostateCov]

@[simp, grind =]
theorem lorenz96LocalizedCostateCov_apply {M : ℕ}
    (X P : Fin M → EuclideanSpace ℝ (Fin 40)) :
    lorenz96LocalizedCostateCov X P = empCostateStateCrossCov X P ⊙ gaspariCohnLocMat 40 8 := by
  rw [lorenz96LocalizedCostateCov]

/-- $M$-particle state velocity of the Section 5.3 controlled Lorenz-96 digital twin (`dx = 40`,
`dy = 20`, `F = 10`, `G = I`, `R = I`, `Σ = 0`, multiplicative inflation `1 + 0.1 * Δt`, and
Gaspari--Cohn localization at `r_loc = 8`). -/
def lorenz96DigitalTwinStateVel {M : ℕ} (Δt : ℝ) (offset : Fin 2)
    (yDot : EuclideanSpace ℝ (Fin 20)) (X P : Fin M → EuclideanSpace ℝ (Fin 40)) (i : Fin M) :
    EuclideanSpace ℝ (Fin 40) :=
  let XInf := multInflateEnsemble (lorenz96MultInflFactor Δt) X
  let H := lorenz96ObsMat offset
  let h := fun z : EuclideanSpace ℝ (Fin 40) ↦ Matrix.toEuclideanLin H z
  let G : EuclideanSpace ℝ (Fin 40) → Matrix (Fin 40) (Fin 40) ℝ := fun _ ↦ 1
  enkbfDrift (lorenz96Drift 10) G (lorenz96LocalizedCov XInf * Hᵀ) 1 h
    (empObsMeanVec h XInf) yDot (empControlRepaired G XInf P) (XInf i)

/-- Definitional unfolding of `lorenz96DigitalTwinStateVel`. -/
theorem lorenz96DigitalTwinStateVel_def {M : ℕ} (Δt : ℝ) (offset : Fin 2)
    (yDot : EuclideanSpace ℝ (Fin 20)) (X P : Fin M → EuclideanSpace ℝ (Fin 40)) :
    lorenz96DigitalTwinStateVel Δt offset yDot X P = fun i ↦
      let XInf := multInflateEnsemble (lorenz96MultInflFactor Δt) X
      let H := lorenz96ObsMat offset
      let h := fun z : EuclideanSpace ℝ (Fin 40) ↦ Matrix.toEuclideanLin H z
      let G : EuclideanSpace ℝ (Fin 40) → Matrix (Fin 40) (Fin 40) ℝ := fun _ ↦ 1
      enkbfDrift (lorenz96Drift 10) G (lorenz96LocalizedCov XInf * Hᵀ) 1 h
        (empObsMeanVec h XInf) yDot (empControlRepaired G XInf P) (XInf i) := by
  ext i j
  rw [lorenz96DigitalTwinStateVel]

@[simp, grind =]
theorem lorenz96DigitalTwinStateVel_apply {M : ℕ} (Δt : ℝ) (offset : Fin 2)
    (yDot : EuclideanSpace ℝ (Fin 20)) (X P : Fin M → EuclideanSpace ℝ (Fin 40)) (i : Fin M) :
    lorenz96DigitalTwinStateVel Δt offset yDot X P i =
      let XInf := multInflateEnsemble (lorenz96MultInflFactor Δt) X
      let H := lorenz96ObsMat offset
      let h := fun z : EuclideanSpace ℝ (Fin 40) ↦ Matrix.toEuclideanLin H z
      let G : EuclideanSpace ℝ (Fin 40) → Matrix (Fin 40) (Fin 40) ℝ := fun _ ↦ 1
      enkbfDrift (lorenz96Drift 10) G (lorenz96LocalizedCov XInf * Hᵀ) 1 h
        (empObsMeanVec h XInf) yDot (empControlRepaired G XInf P) (XInf i) := by
  rw [lorenz96DigitalTwinStateVel]

/-- $M$-particle co-state velocity of the Section 5.3 controlled Lorenz-96 digital twin (`γ = 1`,
`ε = 1 / 10`, `ρ = 100`, `Σ = 0`, `G = I`, `R = I`, linear co-state approximation
`linearApproxCostateDψPaper` on `lorenz96LocalizedCostateCov XInf P`). -/
def lorenz96DigitalTwinCostateVel {M : ℕ} (Δt : ℝ) (offset : Fin 2)
    (yDot : EuclideanSpace ℝ (Fin 20)) (X P : Fin M → EuclideanSpace ℝ (Fin 40)) (i : Fin M) :
    EuclideanSpace ℝ (Fin 40) :=
  let XInf := multInflateEnsemble (lorenz96MultInflFactor Δt) X
  let H := lorenz96ObsMat offset
  let h := fun z : EuclideanSpace ℝ (Fin 40) ↦ Matrix.toEuclideanLin H z
  let Cxh := lorenz96LocalizedCov XInf * Hᵀ
  let G : EuclideanSpace ℝ (Fin 40) → Matrix (Fin 40) (Fin 40) ℝ := fun _ ↦ 1
  let uStar := empControlRepaired G XInf P
  let Dψ := linearApproxCostateDψPaper (lorenz96LocalizedCostateCov XInf P)
  let xDot := lorenz96DigitalTwinStateVel Δt offset yDot X P i
  (1 / 10 : ℝ)⁻¹ • (-P i +
    Matrix.toEuclideanLin
      (euclideanJacobianMat (twinControlledDrift (lorenz96Drift 10) G uStar) (XInf i))ᵀ (P i) +
    gradient (lorenz96RunningCost 100) (XInf i) +
    (1 + (1 / 10 : ℝ)) • Dψ (XInf i) xDot -
    Dψ (XInf i) (Matrix.toEuclideanLin (Cxh * (1 : Matrix (Fin 20) (Fin 20) ℝ)⁻¹)
      (yDot - (1 / 2 : ℝ) • (h (XInf i) + empObsMeanVec h XInf))))

/-- Definitional unfolding of `lorenz96DigitalTwinCostateVel`. -/
theorem lorenz96DigitalTwinCostateVel_def {M : ℕ} (Δt : ℝ) (offset : Fin 2)
    (yDot : EuclideanSpace ℝ (Fin 20)) (X P : Fin M → EuclideanSpace ℝ (Fin 40)) :
    lorenz96DigitalTwinCostateVel Δt offset yDot X P = fun i ↦
      let XInf := multInflateEnsemble (lorenz96MultInflFactor Δt) X
      let H := lorenz96ObsMat offset
      let h := fun z : EuclideanSpace ℝ (Fin 40) ↦ Matrix.toEuclideanLin H z
      let Cxh := lorenz96LocalizedCov XInf * Hᵀ
      let G : EuclideanSpace ℝ (Fin 40) → Matrix (Fin 40) (Fin 40) ℝ := fun _ ↦ 1
      let uStar := empControlRepaired G XInf P
      let Dψ := linearApproxCostateDψPaper (lorenz96LocalizedCostateCov XInf P)
      let xDot := lorenz96DigitalTwinStateVel Δt offset yDot X P i
      (1 / 10 : ℝ)⁻¹ • (-P i +
        Matrix.toEuclideanLin
          (euclideanJacobianMat (twinControlledDrift (lorenz96Drift 10) G uStar)
            (XInf i))ᵀ (P i) +
        gradient (lorenz96RunningCost 100) (XInf i) +
        (1 + (1 / 10 : ℝ)) • Dψ (XInf i) xDot -
        Dψ (XInf i) (Matrix.toEuclideanLin (Cxh * (1 : Matrix (Fin 20) (Fin 20) ℝ)⁻¹)
          (yDot - (1 / 2 : ℝ) • (h (XInf i) + empObsMeanVec h XInf)))) := by
  ext i j
  rw [lorenz96DigitalTwinCostateVel]

@[simp, grind =]
theorem lorenz96DigitalTwinCostateVel_apply {M : ℕ} (Δt : ℝ) (offset : Fin 2)
    (yDot : EuclideanSpace ℝ (Fin 20)) (X P : Fin M → EuclideanSpace ℝ (Fin 40)) (i : Fin M) :
    lorenz96DigitalTwinCostateVel Δt offset yDot X P i =
      let XInf := multInflateEnsemble (lorenz96MultInflFactor Δt) X
      let H := lorenz96ObsMat offset
      let h := fun z : EuclideanSpace ℝ (Fin 40) ↦ Matrix.toEuclideanLin H z
      let Cxh := lorenz96LocalizedCov XInf * Hᵀ
      let G : EuclideanSpace ℝ (Fin 40) → Matrix (Fin 40) (Fin 40) ℝ := fun _ ↦ 1
      let uStar := empControlRepaired G XInf P
      let Dψ := linearApproxCostateDψPaper (lorenz96LocalizedCostateCov XInf P)
      let xDot := lorenz96DigitalTwinStateVel Δt offset yDot X P i
      (1 / 10 : ℝ)⁻¹ • (-P i +
        Matrix.toEuclideanLin
          (euclideanJacobianMat (twinControlledDrift (lorenz96Drift 10) G uStar)
            (XInf i))ᵀ (P i) +
        gradient (lorenz96RunningCost 100) (XInf i) +
        (1 + (1 / 10 : ℝ)) • Dψ (XInf i) xDot -
        Dψ (XInf i) (Matrix.toEuclideanLin (Cxh * (1 : Matrix (Fin 20) (Fin 20) ℝ)⁻¹)
          (yDot - (1 / 2 : ℝ) • (h (XInf i) + empObsMeanVec h XInf)))) := by
  rw [lorenz96DigitalTwinCostateVel]

/-- When `G = I`, the empirical open-loop optimal control `empControlRepaired` equals `-m^p`. -/
theorem empControlRepaired_one_eq_neg_empMeanVec {M dx : ℕ}
    (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empControlRepaired (fun _ : EuclideanSpace ℝ (Fin dx) ↦
        (1 : Matrix (Fin dx) (Fin dx) ℝ)) X P =
      -empMeanVec P := by
  rw [empControlRepaired_def, empMeanVec_def, Matrix.transpose_one, neg_smul]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ toEuclideanLin_one_apply (P i)

/-- Explicit expansion of `lorenz96DigitalTwinCostateVel` using `lorenz96Jacobian` and
`gradient_lorenz96RunningCost`. -/
theorem lorenz96DigitalTwinCostateVel_eq {M : ℕ} (Δt : ℝ) (offset : Fin 2)
    (yDot : EuclideanSpace ℝ (Fin 20)) (X P : Fin M → EuclideanSpace ℝ (Fin 40)) (i : Fin M) :
    lorenz96DigitalTwinCostateVel Δt offset yDot X P i =
      let XInf := multInflateEnsemble (lorenz96MultInflFactor Δt) X
      let H := lorenz96ObsMat offset
      let h := fun z : EuclideanSpace ℝ (Fin 40) ↦ Matrix.toEuclideanLin H z
      let Cxh := lorenz96LocalizedCov XInf * Hᵀ
      let CpxLoc := lorenz96LocalizedCostateCov XInf P
      let xDot := lorenz96DigitalTwinStateVel Δt offset yDot X P i
      (10 : ℝ) • (-P i +
        Matrix.toEuclideanLin (lorenz96Jacobian (XInf i))ᵀ (P i) +
        (100 : ℝ) • XInf i +
        (11 / 10 : ℝ) • Matrix.toEuclideanLin CpxLoc xDot -
        Matrix.toEuclideanLin CpxLoc
          (Matrix.toEuclideanLin Cxh
            (yDot - (1 / 2 : ℝ) • (h (XInf i) + empObsMeanVec h XInf)))) := by
  dsimp only
  rw [lorenz96DigitalTwinCostateVel_apply]
  dsimp only
  set XInf := multInflateEnsemble (lorenz96MultInflFactor Δt) X
  set H := lorenz96ObsMat offset
  set h := fun z : EuclideanSpace ℝ (Fin 40) ↦ Matrix.toEuclideanLin H z
  set Cxh := lorenz96LocalizedCov XInf * Hᵀ
  let G : EuclideanSpace ℝ (Fin 40) → Matrix (Fin 40) (Fin 40) ℝ := fun _ ↦ 1
  set uStar := empControlRepaired G XInf P
  have hjac : euclideanJacobianMat (twinControlledDrift (lorenz96Drift 10) G uStar)
      (XInf i) = lorenz96Jacobian (XInf i) := by
    have hfun : twinControlledDrift (lorenz96Drift 10) G uStar =
        fun z ↦ lorenz96Drift 10 z + uStar := by
      ext z j
      rw [twinControlledDrift_apply, toEuclideanLin_one_apply]
    have hd : HasFDerivAt (twinControlledDrift (lorenz96Drift 10) G uStar)
        (Matrix.toEuclideanLin (lorenz96Jacobian (XInf i))).toContinuousLinearMap (XInf i) := by
      rw [hfun]
      exact (hasFDerivAt_lorenz96Drift 10 (XInf i)).add_const uStar
    ext r c
    rw [euclideanJacobianMat_apply, hd.fderiv]
    change (Matrix.toEuclideanLin (lorenz96Jacobian (XInf i)) (EuclideanSpace.single c 1)) r = _
    rw [toEuclideanLin_coord]
    simp [PiLp.single_apply]
  have hinv1 : (1 : Matrix (Fin 20) (Fin 20) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [hjac, gradient_lorenz96RunningCost, linearApproxCostateDψPaper_apply,
    linearApproxCostateDψPaper_apply, hinv1, Matrix.mul_one]
  norm_num

/-- **Joint verification of the Section 5.3 controlled Lorenz-96 digital twin (`M = 10`, `dx = 40`,
`dy = 20`, `Δt = 1 / 1000`, `r_loc = 8`)**: simultaneously establishes observation-noise positive
definiteness `R.PosDef` and `H * Hᵀ = 1`; uninflated rank-deficiency `(empStateCovMat X).det = 0`
and `¬ (empStateCovMat X).PosDef` at `M = 10 ≤ 40`; symmetry, unit diagonal, `[0, 1]` bounds,
open-support positivity, and outer vanishing (including antipodal `(0, 20)`) of
`gaspariCohnLocMat 40 8`; multiplicative inflation at `10001 / 10000 > 1` with invariant mean and
energy norm, covariance scaling, and strict directional variance growth; and exact `10`-particle
ensemble-mean EnKBF velocity conservation. -/
theorem lorenz96DigitalTwin_joint_properties (offset : Fin 2)
    (yDot : EuclideanSpace ℝ (Fin 20)) (X P : Fin 10 → EuclideanSpace ℝ (Fin 40)) :
    (let γInf := lorenz96MultInflFactor (1 / 1000 : ℝ)
     let XInf := multInflateEnsemble γInf X
     let H := lorenz96ObsMat offset
     let G : EuclideanSpace ℝ (Fin 40) → Matrix (Fin 40) (Fin 40) ℝ := fun _ ↦ 1
     let uStar := empControlRepaired G XInf P
     (1 : Matrix (Fin 20) (Fin 20) ℝ).PosDef ∧
       H * Hᵀ = 1 ∧
       (empStateCovMat X).det = 0 ∧
       ¬ (empStateCovMat X).PosDef ∧
       (gaspariCohnLocMat 40 8).IsSymm ∧
       (∀ i : Fin 40, gaspariCohnLocMat 40 8 i i = 1) ∧
       (∀ i j : Fin 40, 0 ≤ gaspariCohnLocMat 40 8 i j ∧ gaspariCohnLocMat 40 8 i j ≤ 1) ∧
       (∀ i j : Fin 40, periodicGridDist 40 i j < 16 → 0 < gaspariCohnLocMat 40 8 i j) ∧
       (∀ i j : Fin 40, 16 ≤ periodicGridDist 40 i j → gaspariCohnLocMat 40 8 i j = 0) ∧
       (periodicGridDist 40 0 20 = 20 ∧ gaspariCohnLocMat 40 8 0 20 = 0) ∧
       (γInf = 10001 / 10000 ∧ 1 < γInf) ∧
       empMeanVec XInf = empMeanVec X ∧
       lorenz96EnergyNorm (empMeanVec XInf) = lorenz96EnergyNorm (empMeanVec X) ∧
       (empStateCovMat XInf = ((10001 / 10000 : ℝ) ^ 2) • empStateCovMat X ∧
         (1 : ℝ) < (10001 / 10000 : ℝ) ^ 2) ∧
       empCostateStateCrossCov XInf P = (10001 / 10000 : ℝ) • empCostateStateCrossCov X P ∧
       (∀ v : Fin 40 → ℝ, 0 < dotProduct v ((empStateCovMat X).mulVec v) →
         dotProduct v ((empStateCovMat X).mulVec v) <
           dotProduct v ((empStateCovMat XInf).mulVec v)) ∧
       (10 : ℝ)⁻¹ • ∑ i : Fin 10, lorenz96DigitalTwinStateVel (1 / 1000 : ℝ) offset yDot X P i =
         (10 : ℝ)⁻¹ • (∑ i : Fin 10, lorenz96ControlledDrift 10 (XInf i) uStar) +
           Matrix.toEuclideanLin (lorenz96LocalizedCov XInf * Hᵀ)
             (yDot - empObsMeanVec (fun z ↦ Matrix.toEuclideanLin H z) XInf)) := by
  dsimp only
  have hM : (0 : ℕ) < 10 := by omega
  have hγ_eq : lorenz96MultInflFactor (1 / 1000 : ℝ) = 10001 / 10000 := by
    rw [lorenz96MultInflFactor_apply]
    norm_num
  have hγ_gt : (1 : ℝ) < lorenz96MultInflFactor (1 / 1000 : ℝ) := by
    rw [hγ_eq]
    norm_num
  have h20 : periodicGridDist 40 0 20 = 20 := by
    rw [periodicGridDist_apply]
    decide
  refine ⟨Matrix.PosDef.one, lorenz96ObsMat_mul_transpose offset,
    det_empStateCovMat_eq_zero_of_le (by omega) (by omega) X,
    not_posDef_empStateCovMat_of_le (by omega) (by omega) X,
    isSymm_gaspariCohnLocMat 40 8,
    fun i ↦ gaspariCohnLocMat_diag 40 8 i,
    fun i j ↦ ⟨gaspariCohnLocMat_nonneg 40 8 i j, gaspariCohnLocMat_le_one 40 8 i j⟩,
    fun i j hij ↦ gaspariCohnLocMat_pos_of_lt 40 (by norm_num) (by exact_mod_cast hij),
    fun i j hij ↦ gaspariCohnLocMat_eq_zero_of_le 40 (by norm_num) (by exact_mod_cast hij),
    ⟨h20, gaspariCohnLocMat_eq_zero_of_le 40 (by norm_num) (by rw [h20]; norm_num)⟩,
    ⟨hγ_eq, hγ_gt⟩,
    empMeanVec_multInflateEnsemble hM _ X,
    lorenz96EnergyNorm_empMeanVec_multInflateEnsemble hM _ X,
    ⟨by rw [empStateCovMat_multInflateEnsemble hM, hγ_eq], by norm_num⟩,
    by rw [empCostateStateCrossCov_multInflateEnsemble hM, hγ_eq],
    fun v hv ↦ lt_dotProduct_empStateCovMat_multInflateEnsemble hM hγ_gt X hv,
    ?_⟩
  set XInf := multInflateEnsemble (lorenz96MultInflFactor (1 / 1000 : ℝ)) X
  set H := lorenz96ObsMat offset
  set h := fun z : EuclideanSpace ℝ (Fin 40) ↦ Matrix.toEuclideanLin H z
  let G : EuclideanSpace ℝ (Fin 40) → Matrix (Fin 40) (Fin 40) ℝ := fun _ ↦ 1
  set uStar := empControlRepaired G XInf P
  simp_rw [lorenz96DigitalTwinStateVel_apply, enkbfDrift_apply]
  have hinv1 : (1 : Matrix (Fin 20) (Fin 20) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [hinv1, Matrix.mul_one, Finset.sum_add_distrib, smul_add]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      (lorenz96ControlledDrift_eq_twinControlledDrift 10 _ _).symm
  · rw [← map_sum, ← LinearMap.map_smul]
    congr 1
    have hsum_h : (10 : ℝ)⁻¹ • ∑ i : Fin 10, h (XInf i) = empObsMeanVec h XInf := by
      rw [empObsMeanVec_def, empMeanVec_def]
      norm_num
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, Nat.cast_ofNat]
    have h10 : (10 : ℝ)⁻¹ * (10 : ℝ) = 1 := by norm_num
    rw [h10, one_smul, smul_comm (10 : ℝ)⁻¹ (1 / 2 : ℝ), smul_add, hsum_h, smul_smul, h10,
      one_smul]
    module

/-- Non-vacuity witness showing that the strict directional-variance condition in
`lorenz96DigitalTwin_joint_properties` is satisfied on `M = 10`, `dx = 40`. -/
theorem exists_pos_dotProduct_empStateCovMat_fin_10_40 :
    ∃ (X : Fin 10 → EuclideanSpace ℝ (Fin 40)) (v : Fin 40 → ℝ),
      0 < dotProduct v ((empStateCovMat X).mulVec v) ∧ lorenz96Drift (dx := 40) 10 0 ≠ 0 := by
  let e0 : EuclideanSpace ℝ (Fin 40) := EuclideanSpace.single 0 1
  let X : Fin 10 → EuclideanSpace ℝ (Fin 40) := fun k ↦ if k = 0 then e0 else 0
  let v : Fin 40 → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hmean0 : (empMeanVec X) 0 = 1 / 10 := by
    rw [empMeanVec_apply]
    have hsum : ∑ k : Fin 10, (X k) 0 = 1 := by
      rw [Fin.sum_univ_succ]
      have htail : ∀ k : Fin 9, (X k.succ) 0 = 0 := fun k ↦ by
        have hk : k.succ ≠ 0 := Fin.succ_ne_zero k
        simp [X, hk]
      have h0 : (X 0) 0 = 1 := by simp [X, e0]
      simp [h0, htail]
    rw [hsum]
    norm_num
  have hC00 : empStateCovMat X 0 0 = 9 / 100 := by
    rw [empStateCovMat_apply]
    have hsum : ∑ k : Fin 10, ((X k) 0 - (empMeanVec X) 0) * ((X k) 0 - (empMeanVec X) 0) =
        9 / 10 := by
      simp_rw [hmean0]
      rw [Fin.sum_univ_succ]
      have htail : ∀ k : Fin 9, (X k.succ) 0 = 0 := fun k ↦ by
        have hk : k.succ ≠ 0 := Fin.succ_ne_zero k
        simp [X, hk]
      have h0 : (X 0) 0 = 1 := by simp [X, e0]
      simp only [h0, htail, zero_sub, neg_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum]
    norm_num
  refine ⟨X, v, ?_, lorenz96Drift_zero_ne_zero (by norm_num)⟩
  have hdot : dotProduct v ((empStateCovMat X).mulVec v) = 9 / 100 := by
    simp only [dotProduct, Matrix.mulVec, v, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, hC00]
  rw [hdot]
  norm_num

end Lorenz96DigitalTwin

end Papers.arxiv_2510_00937
