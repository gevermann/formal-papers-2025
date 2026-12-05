module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "A Guaranteed-Stable Neural Network Approach for Optimal Control of Nonlinear
   Systems", arXiv:2501.17333, https://arxiv.org/abs/2501.17333. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17333.NNControlStability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Section 5 Nonlinear Benchmark System and Joint Non-Vacuity Witness

Formalizes the discrete-time nonlinear benchmark system from Section 5 (`\eqref{eq:sim_nonlinear}`)
and constructs a concrete non-degenerate two-dimensional nonlinear system jointly satisfying every
hypothesis of `nnControl_repaired_stability` (repaired Theorem 4.2):

1. **Section 5 benchmark system (`\eqref{eq:sim_nonlinear}`)**: Euler discretization
   `simEulerDrift` and `simEulerGain` on `EuclideanSpace ℝ (Fin 2)` over the operating box
   `simOperatingBox` ($[-5, 5] \times [-5, 5]$), steady-state admissibility at the origin, exact
   Fréchet Jacobian `simLinearizedA`, global pointwise stabilizability
   (`simEuler_isStabilizableOn`), and input-gain Lipschitz continuity
   (`simEuler_isInputGainLipschitzOn`).
2. **Joint non-vacuity witness (`witness_nnControl_repaired_stability`)**: instantiates
   `nnControl_repaired_stability` (repaired Theorem 4.2) on a concrete nonlinear two-dimensional
   system with nonzero
   quadratic nonlinearity ($\delta = 1/40 > 0$), nonzero input-gain Lipschitz constant
   ($\mu_g = 1/100 > 0$), nonzero neural-network control and Lyapunov-matrix approximation errors
   ($\overline{\Delta u} = 1 > 0$, $\overline{\Delta P} = 1/100 > 0$), and time-varying optimal
   Lyapunov matrices ($\Delta^\ast P = 1/10 > 0$).

## Main declarations

* `simOperatingBox`, `simEulerDrift`, `simEulerGain`, `simLinearizedA`,
  `simEuler_isSteadyStatePair`, `simEuler_linearizedA`, `simEuler_isStabilizableOn`,
  `simEuler_isInputGainLipschitzOn`.
* `witnessDrift`, `witnessGain`, `witness_nnControl_repaired_stability`.

## Source correspondence

* `paper.tex`:
  - Section 5 (`\label{sec:SIM}`, `\eqref{eq:sim_nonlinear}`, lines 684–699): `simOperatingBox`,
    `simEulerDrift`, `simEulerGain`, `simLinearizedA`, `simEuler_isSteadyStatePair`,
    `simEuler_linearizedA`, `simEuler_isStabilizableOn`, `simEuler_isInputGainLipschitzOn`.
  - Section 4 (`\label{theorem:NNControl}`, lines 513–575):
    `witness_nnControl_repaired_stability`.

## Formalization notes

* In `\eqref{eq:sim_nonlinear}` at line 695 of `paper.tex`, the discrete-time $x_2(t+1)$ update
  prints $\Delta T(x_1(t)^3 + (x_2(t)^2 + 1))u(t)$ with $u(t)$ multiplying both terms, whereas the
  continuous-time dynamics at line 688 are $\dot{x}_2 = x_1^3 + (x_2^2 + 1) u$; `simEulerDrift`
  and `simEulerGain` formalize the exact forward-Euler discretization of line 688.
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_17333

/-! ### Section 5 Nonlinear Benchmark System -/

section Section5Benchmark

/-- Operating region `𝕏 = [-5, 5] × [-5, 5]` in `EuclideanSpace ℝ (Fin 2)` from Section 5. -/
@[expose] def simOperatingBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ 5 ∧ |x 1| ≤ 5}

/-- Membership characterization for `simOperatingBox`. -/
@[simp]
theorem mem_simOperatingBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ simOperatingBox ↔ |x 0| ≤ 5 ∧ |x 1| ≤ 5 := Iff.rfl

/-- Origin belongs to `simOperatingBox`. -/
theorem zero_mem_simOperatingBox : (0 : EuclideanSpace ℝ (Fin 2)) ∈ simOperatingBox := by
  simp [simOperatingBox]

/-- Forward-Euler drift `f(x)` of the Section 5 nonlinear system `\eqref{eq:sim_nonlinear}`:
`f(x₁, x₂) = (x₁ + ΔT x₂, x₂ + ΔT x₁³)`. -/
@[expose] noncomputable def simEulerDrift (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + ΔT * x 1, x 1 + ΔT * (x 0) ^ 3]

/-- Definitional unfolding of `simEulerDrift`. -/
theorem simEulerDrift_def (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    simEulerDrift ΔT x = WithLp.toLp 2 ![x 0 + ΔT * x 1, x 1 + ΔT * (x 0) ^ 3] := rfl

/-- Forward-Euler input-gain matrix `g(x) = [0; ΔT (x₂² + 1)]` of `\eqref{eq:sim_nonlinear}`. -/
@[expose] def simEulerGain (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![ΔT * ((x 1) ^ 2 + 1)]]

/-- Definitional unfolding of `simEulerGain`. -/
theorem simEulerGain_def (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    simEulerGain ΔT x = Matrix.of ![![0], ![ΔT * ((x 1) ^ 2 + 1)]] := rfl

/-- Closed-form Jacobian matrix `∂f/∂x(x)` of `simEulerDrift ΔT`. -/
@[expose] def simLinearizedA (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, ΔT], ![3 * ΔT * (x 0) ^ 2, 1]]

/-- Definitional unfolding of `simLinearizedA`. -/
theorem simLinearizedA_def (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    simLinearizedA ΔT x = Matrix.of ![![1, ΔT], ![3 * ΔT * (x 0) ^ 2, 1]] := rfl

/-- Steady-state admissibility of `(x̄, ū, r) = (0, 0, 0)` for `simEulerDrift` and
`simEulerGain`. -/
theorem simEuler_isSteadyStatePair (ΔT : ℝ) :
    IsSteadyStatePair (simEulerDrift ΔT) (simEulerGain ΔT) (fun x _ ↦ x) 0 0 0 := by
  refine ⟨?_, rfl⟩
  ext i
  fin_cases i <;> simp [simEulerDrift_def]

private lemma simEulerDrift_hasFDerivAt (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (simEulerDrift ΔT)
      (simLinearizedA ΔT x).toEuclideanLin.toContinuousLinearMap x := by
  have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + ΔT * y 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        ΔT • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x :=
    hc0.add (hc1.const_smul ΔT)
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 3)
      ((3 * (x 0) ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    simpa [Nat.cast_ofNat] using hc0.pow 3
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 + ΔT * (y 0) ^ 3)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
        ΔT • ((3 * (x 0) ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) x :=
    hc1.add (hpow.const_smul ΔT)
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ![y 0 + ΔT * y 1, y 1 + ΔT * (y 0) ^ 3])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
        | 0 => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
            ΔT • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        | 1 => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
            ΔT • ((3 * (x 0) ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
  have hcomp : HasFDerivAt (simEulerDrift ΔT)
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
          | 0 => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
              ΔT • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
          | 1 => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
              ΔT • ((3 * (x 0) ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))))) x :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  convert hcomp using 1
  ext v i
  fin_cases i
  · simp [simLinearizedA_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_two]
  · simp [simLinearizedA_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_two]
    ring

/-- Exact identity `linearizedA (simEulerDrift ΔT) x = simLinearizedA ΔT x`. -/
theorem simEuler_linearizedA (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    linearizedA (simEulerDrift ΔT) x = simLinearizedA ΔT x := by
  apply Matrix.toEuclideanLin.injective
  rw [linearizedA_toEuclideanLin, (simEulerDrift_hasFDerivAt ΔT x).fderiv]
  rfl

/-- Pointwise stabilizability of the linearized Section 5 system across all states whenever
`ΔT ≠ 0`, witnessed by the deadbeat feedback gain reducing `A - B K` to a nilpotent matrix. -/
theorem simEuler_isStabilizableOn {ΔT : ℝ} (hΔT : ΔT ≠ 0)
    (𝕏 : Set (EuclideanSpace ℝ (Fin 2))) :
    IsStabilizableOn (simEulerDrift ΔT) (simEulerGain ΔT) 𝕏 := by
  intro x _
  rw [simEuler_linearizedA, Matrix.isStabilizable_iff]
  let d : ℝ := (x 1) ^ 2 + 1
  have hd : d ≠ 0 := by
    have hpos : 0 < (x 1) ^ 2 + 1 := by positivity
    exact hpos.ne'
  refine ⟨Matrix.of ![![(1 + 3 * ΔT ^ 2 * (x 0) ^ 2) / (ΔT ^ 2 * d), 2 / (ΔT * d)]], ?_⟩
  have hnil : (simLinearizedA ΔT x - simEulerGain ΔT x *
      Matrix.of ![![(1 + 3 * ΔT ^ 2 * (x 0) ^ 2) / (ΔT ^ 2 * d), 2 / (ΔT * d)]]) ^ 2 = 0 := by
    ext i j
    rw [sq]
    fin_cases i <;> fin_cases j <;>
      simp [simLinearizedA_def, simEulerGain_def, Matrix.mul_apply, Fin.sum_univ_two, d] <;>
      field_simp <;> ring
  exact IsNilpotent.isSchurStable ⟨2, hnil⟩

/-- Lipschitz continuity of `simEulerGain ΔT` on `simOperatingBox` with constant `10 * |ΔT|`. -/
theorem simEuler_isInputGainLipschitzOn (ΔT : ℝ) :
    IsInputGainLipschitzOn (simEulerGain ΔT) simOperatingBox (10 * |ΔT|) := by
  refine ⟨by positivity, fun x hx y hy ↦ ?_⟩
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hcomp0 : ((simEulerGain ΔT x - simEulerGain ΔT y).toEuclideanLin u).ofLp 0 = 0 := by
    simp [simEulerGain_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  have hcomp1 : ((simEulerGain ΔT x - simEulerGain ΔT y).toEuclideanLin u).ofLp 1 =
      ΔT * (x 1 + y 1) * (x 1 - y 1) * u.ofLp 0 := by
    simp only [simEulerGain_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
      Fin.sum_univ_one]
    ring
  have hnorm_diff : ‖(simEulerGain ΔT x - simEulerGain ΔT y).toEuclideanLin u‖ =
      |ΔT * (x 1 + y 1) * (x 1 - y 1) * u.ofLp 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hcomp0, hcomp1]
    simp [Real.sqrt_sq_eq_abs]
  have hx1y1 : |x 1 + y 1| ≤ 10 := by
    have := (abs_add_le (x 1) (y 1)).trans (add_le_add hx.2 hy.2)
    linarith
  have hxy1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
  have hu0 : |u.ofLp 0| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 1)
  change ‖(simEulerGain ΔT x - simEulerGain ΔT y).toEuclideanLin u‖ ≤ 10 * |ΔT| * ‖x - y‖ * ‖u‖
  rw [hnorm_diff, abs_mul, abs_mul, abs_mul]
  calc |ΔT| * |x 1 + y 1| * |x 1 - y 1| * |u.ofLp 0|
      ≤ |ΔT| * 10 * ‖x - y‖ * ‖u‖ := by
          gcongr
    _ = 10 * |ΔT| * ‖x - y‖ * ‖u‖ := by ring

end Section5Benchmark

/-! ### Concrete Non-Degenerate Joint Non-Vacuity Witness for Repaired Theorem 4.2 -/

section JointNonVacuityWitness

/-- Concrete nonlinear drift `f(x₁, x₂) = (0, (1 / 1000) x₁²)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def witnessDrift (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, (1 / 1000 : ℝ) * (x 0) ^ 2]

/-- Concrete state-dependent input-gain matrix `g(x₁, x₂) = [0; (1 / 100) x₂]`. -/
@[expose] noncomputable def witnessGain (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![(1 / 100 : ℝ) * x 1]]

private lemma witnessDrift_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessDrift
      (Matrix.of ![![0, 0], ![(1 / 500 : ℝ) * x 0, 0]]).toEuclideanLin.toContinuousLinearMap x := by
  have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    simpa [Nat.cast_ofNat] using hc0.pow 2
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 1000 : ℝ) * (y 0) ^ 2)
      ((1 / 1000 : ℝ) • ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) x :=
    hsq.const_smul (1 / 1000 : ℝ)
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ![(0 : ℝ), (1 / 1000 : ℝ) * (y 0) ^ 2])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
        | 0 => 0
        | 1 => (1 / 1000 : ℝ) • ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hasFDerivAt_const (0 : ℝ) x
    · exact hf1
  have hcomp : HasFDerivAt witnessDrift
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
          | 0 => 0
          | 1 => (1 / 1000 : ℝ) • ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))))) x :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  convert hcomp using 1
  ext v i
  fin_cases i
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    ring

private lemma witness_linearizedA (x : EuclideanSpace ℝ (Fin 2)) :
    linearizedA witnessDrift x = Matrix.of ![![0, 0], ![(1 / 500 : ℝ) * x 0, 0]] := by
  apply Matrix.toEuclideanLin.injective
  rw [linearizedA_toEuclideanLin, (witnessDrift_hasFDerivAt x).fderiv]
  rfl

private lemma witness_isStabilizableOn :
    IsStabilizableOn witnessDrift witnessGain simOperatingBox := by
  intro x _
  rw [witness_linearizedA, Matrix.isStabilizable_iff]
  refine ⟨(0 : Matrix (Fin 1) (Fin 2) ℝ), ?_⟩
  have hnil : (Matrix.of ![![0, 0], ![(1 / 500 : ℝ) * x 0, 0]] -
      witnessGain x * (0 : Matrix (Fin 1) (Fin 2) ℝ)) ^ 2 = 0 := by
    ext i j
    rw [sq]
    fin_cases i <;> fin_cases j <;> simp [witnessGain, Matrix.mul_apply, Fin.sum_univ_two]
  exact IsNilpotent.isSchurStable ⟨2, hnil⟩

private lemma witness_isInputGainLipschitzOn :
    IsInputGainLipschitzOn witnessGain simOperatingBox (1 / 100 : ℝ) := by
  refine ⟨by norm_num, fun x _ y _ ↦ ?_⟩
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  have hcomp0 : ((witnessGain x - witnessGain y).toEuclideanLin u).ofLp 0 = 0 := by
    simp [witnessGain, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  have hcomp1 : ((witnessGain x - witnessGain y).toEuclideanLin u).ofLp 1 =
      (1 / 100 : ℝ) * (x 1 - y 1) * u.ofLp 0 := by
    simp only [witnessGain, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
      Fin.sum_univ_one]
    ring
  have hnorm_diff : ‖(witnessGain x - witnessGain y).toEuclideanLin u‖ =
      |(1 / 100 : ℝ) * (x 1 - y 1) * u.ofLp 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hcomp0, hcomp1]
    simp [Real.sqrt_sq_eq_abs]
  have hxy1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
  have hu0 : |u.ofLp 0| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 1)
  change ‖(witnessGain x - witnessGain y).toEuclideanLin u‖ ≤ (1 / 100 : ℝ) * ‖x - y‖ * ‖u‖
  rw [hnorm_diff, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
  calc (1 / 100 : ℝ) * |x 1 - y 1| * |u.ofLp 0|
      ≤ (1 / 100 : ℝ) * ‖x - y‖ * ‖u‖ := by gcongr

private lemma witness_lin_error_le {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ simOperatingBox) :
    ‖witnessDrift x - (linearizedA witnessDrift x).toEuclideanLin x‖ ≤ (1 / 40 : ℝ) := by
  have h0 : (witnessDrift x - (linearizedA witnessDrift x).toEuclideanLin x).ofLp 0 = 0 := by
    simp [witnessDrift, witness_linearizedA, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct]
  have h1 : (witnessDrift x - (linearizedA witnessDrift x).toEuclideanLin x).ofLp 1 =
      -(1 / 1000 : ℝ) * (x 0) ^ 2 := by
    simp [witnessDrift, witness_linearizedA, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct]
    ring
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, h0, h1, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, Real.sqrt_sq_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000), abs_pow]
  have hsq : |x 0| ^ 2 ≤ 25 := by nlinarith [hx.1, abs_nonneg (x 0)]
  rw [sq_abs] at hsq
  linarith

private lemma witness_scalar_posDef {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have heq : c • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ c) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [heq]
  exact Matrix.PosDef.diagonal fun _ ↦ hc

private lemma witness_scalar_eigenvalue_eq {P : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hP : P.IsHermitian) (hEq : P = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (i : Fin 2) :
    hP.eigenvalues i = c := by
  rw [Matrix.IsHermitian.eigenvalues_eq]
  have hv : P *ᵥ (hP.eigenvectorBasis i : Fin 2 → ℝ) =
      c • (hP.eigenvectorBasis i : Fin 2 → ℝ) := by
    have hmul : P *ᵥ (hP.eigenvectorBasis i : Fin 2 → ℝ) =
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (hP.eigenvectorBasis i : Fin 2 → ℝ) :=
      congrArg (· *ᵥ _) hEq
    rw [hmul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hnorm : (hP.eigenvectorBasis i : Fin 2 → ℝ) ⬝ᵥ (hP.eigenvectorBasis i : Fin 2 → ℝ) = 1 := by
    have h1 : ⟪hP.eigenvectorBasis i, hP.eigenvectorBasis i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hP.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    exact h1
  rw [hv, star_trivial, dotProduct_smul, smul_eq_mul, hnorm, mul_one, RCLike.re_to_real]

private lemma witness_scalar_minEig {P : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hP : P.IsHermitian) (hEq : P = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    hP.minEigenvalue = c := by
  obtain ⟨i, hi⟩ := hP.isLeast_range_eigenvalues_minEigenvalue.1
  exact hi.symm.trans (witness_scalar_eigenvalue_eq hP hEq i)

private lemma witness_scalar_maxEig {P : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hP : P.IsHermitian) (hEq : P = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    hP.maxEigenvalue = c := by
  obtain ⟨i, hi⟩ := hP.isGreatest_range_eigenvalues_maxEigenvalue.1
  exact hi.symm.trans (witness_scalar_eigenvalue_eq hP hEq i)

/-- **Joint non-vacuity witness for repaired Theorem 4.2 (`nnControl_repaired_stability`)**:
constructs a non-degenerate two-dimensional nonlinear system (`witnessDrift`, `witnessGain`),
operating box `simOperatingBox`, steady-state equilibrium `0`, time-varying optimal Lyapunov
matrices `P*(t) = (4 + (1/10) (1/2)^t) I₂`, and nonzero NN approximation errors (`Δu(t) = [1]`,
`ΔP(t) = (1/100) I₂`), proving that every hypothesis of `nnControl_repaired_stability` holds
simultaneously and yields explicit trajectory bounds. -/
theorem witness_nnControl_repaired_stability :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (𝕏 : Set (EuclideanSpace ℝ (Fin 2))) (μg : ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (xBar : EuclideanSpace ℝ (Fin 2))
      (uStar Δu : ℕ → EuclideanSpace ℝ (Fin 1))
      (PStar ΔP : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP lamTildeMin lamTildeMax : ℝ),
      0 < μg ∧ 0 < δ ∧ 0 < ΔuBar ∧ 0 < ΔPBar ∧ 0 < ΔStarP ∧
      (∀ t, Δu t ≠ 0) ∧ (∀ t, ΔP t ≠ 0) ∧
      IsStabilizableOn f g 𝕏 ∧
      IsInputGainLipschitzOn g 𝕏 μg ∧
      IsAdmissibleRef f g (fun y _ ↦ y) 𝕏 0 xBar 0 ∧
      (∀ t, x t ∈ 𝕏) ∧
      (∀ t, IsOneStepFeasible f g θ (x t) xBar (uStar t) (PStar t)) ∧
      0 < nnBeta θ lamMin lamMax ΔPBar ΔuBar ΔStarP μg ∧
      (∀ t : ℕ, ‖x t - xBar‖ ≤
        max (lyapunovV (x 0) xBar (PStar 0 + ΔP 0))
          (max (nnAlpha δ lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖)
            (Real.sqrt lamTildeMax *
              nnSigma θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖ μg)) /
          Real.sqrt lamTildeMin) ∧
      (∀ ε > 0, ∀ᶠ t in atTop,
        ‖x t - xBar‖ ≤
          (Real.sqrt lamTildeMax / Real.sqrt lamTildeMin) *
            nnSigma θ δ lamMin lamMax ΔPBar ΔuBar ΔStarP ‖g xBar‖ μg + ε) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let uStar : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Δu : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := closedLoopTraj witnessDrift witnessGain x₀ (uStar + Δu)
  let cStar : ℕ → ℝ := fun t ↦ 4 + (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ t
  let PStar : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ cStar t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let ΔP : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hcStar_lo : ∀ t, (4 : ℝ) ≤ cStar t := fun t ↦ by
    dsimp [cStar]
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
    linarith
  have hcStar_hi : ∀ t, cStar t ≤ (41 / 10 : ℝ) := fun t ↦ by
    dsimp [cStar]
    have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hcStar_pos : ∀ t, 0 < cStar t := fun t ↦ by linarith [hcStar_lo t]
  have hx𝕏 : ∀ t, x t ∈ simOperatingBox := by
    intro t
    induction t with
    | zero =>
      simp [x, x₀, simOperatingBox]
    | succ t ih =>
      rw [mem_simOperatingBox_iff]
      have hx0 : x (t + 1) 0 = 0 := by
        simp [x, witnessDrift, witnessGain, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          dotProduct]
      have hx1 : x (t + 1) 1 = (1 / 1000 : ℝ) * (x t 0) ^ 2 + (1 / 100 : ℝ) * x t 1 := by
        simp [x, uStar, Δu, witnessDrift, witnessGain, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      refine ⟨by simp [hx0], ?_⟩
      rw [hx1]
      have hsq : |x t 0| ^ 2 ≤ 25 := by nlinarith [ih.1, abs_nonneg (x t 0)]
      calc |(1 / 1000 : ℝ) * (x t 0) ^ 2 + (1 / 100 : ℝ) * x t 1|
          ≤ |(1 / 1000 : ℝ) * (x t 0) ^ 2| + |(1 / 100 : ℝ) * x t 1| := abs_add_le _ _
        _ = (1 / 1000 : ℝ) * |x t 0| ^ 2 + (1 / 100 : ℝ) * |x t 1| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100), abs_pow]
        _ ≤ (1 / 1000 : ℝ) * 25 + (1 / 100 : ℝ) * 5 := by linarith [ih.2]
        _ ≤ 5 := by norm_num
  have hfeas : ∀ t, IsOneStepFeasible witnessDrift witnessGain 1 (x t) 0 (uStar t) (PStar t) := by
    intro t
    refine ⟨witness_scalar_posDef (hcStar_pos t), ?_⟩
    have hstep0 : (oneStepState witnessDrift witnessGain (x t) (uStar t)).ofLp 0 = 0 := by
      simp [oneStepState_def, witness_linearizedA, witnessGain, uStar, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct]
    have hstep1 : (oneStepState witnessDrift witnessGain (x t) (uStar t)).ofLp 1 =
        (1 / 500 : ℝ) * (x t 0) ^ 2 := by
      simp [oneStepState_def, witness_linearizedA, witnessGain, uStar, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct]
      ring
    have hnorm_step : ‖oneStepState witnessDrift witnessGain (x t) (uStar t)‖ ≤
        (1 / 100 : ℝ) * ‖x t‖ := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, hstep0, hstep1, Real.norm_eq_abs, sq_abs, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.sqrt_sq_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 500), abs_pow]
      have hx0_le : |x t 0| ≤ ‖x t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x t) (0 : Fin 2)
      have hsq : |x t 0| ^ 2 ≤ 5 * ‖x t‖ := by
        calc |x t 0| ^ 2 = |x t 0| * |x t 0| := sq _
          _ ≤ 5 * ‖x t‖ := mul_le_mul (hx𝕏 t).1 hx0_le (abs_nonneg _) (by norm_num)
      rw [sq_abs] at hsq
      linarith
    have hV_step : lyapunovV (oneStepState witnessDrift witnessGain (x t) (uStar t)) 0 (PStar t) =
        Real.sqrt (cStar t) * ‖oneStepState witnessDrift witnessGain (x t) (uStar t)‖ := by
      rw [lyapunovV_def, sub_zero, absWeightedNorm_eq_weightedNorm_of_posSemidef
        (witness_scalar_posDef (hcStar_pos t)).posSemidef,
        Matrix.weightedNorm_smul_pos (hcStar_pos t), Matrix.weightedNorm_one]
    have hV_x : lyapunovV (x t) 0 (PStar t) = Real.sqrt (cStar t) * ‖x t‖ := by
      rw [lyapunovV_def, sub_zero, absWeightedNorm_eq_weightedNorm_of_posSemidef
        (witness_scalar_posDef (hcStar_pos t)).posSemidef,
        Matrix.weightedNorm_smul_pos (hcStar_pos t), Matrix.weightedNorm_one]
    rw [hV_step, hV_x, sub_zero]
    have hsq_lo : (2 : ℝ) ≤ Real.sqrt (cStar t) := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [hcStar_lo t])
    have hsq_hi : Real.sqrt (cStar t) ≤ (3 : ℝ) := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [hcStar_hi t])
    have hmul : Real.sqrt (cStar t) * ‖oneStepState witnessDrift witnessGain (x t) (uStar t)‖ ≤
        3 * ((1 / 100 : ℝ) * ‖x t‖) :=
      mul_le_mul hsq_hi hnorm_step (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg (x t)]
  have hcTilde : ∀ t, 0 < cStar t + 1 / 100 := fun t ↦ by linarith [hcStar_lo t]
  have hPTilde_eq : ∀ t, PStar t + ΔP t = (cStar t + 1 / 100) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    fun t ↦ by dsimp [PStar, ΔP]; rw [← add_smul]
  have hPTilde : ∀ t, (PStar t + ΔP t).PosSemidef := fun t ↦ by
    rw [hPTilde_eq t]
    exact (witness_scalar_posDef (hcTilde t)).posSemidef
  have hlamTildeMin : ∀ t, (4 : ℝ) ≤ (hPTilde t).isHermitian.minEigenvalue := fun t ↦ by
    rw [witness_scalar_minEig (hPTilde t).isHermitian (hPTilde_eq t)]
    linarith [hcStar_lo t]
  have hlamTildeMax : ∀ t, (hPTilde t).isHermitian.maxEigenvalue ≤ (5 : ℝ) := fun t ↦ by
    rw [witness_scalar_maxEig (hPTilde t).isHermitian (hPTilde_eq t)]
    linarith [hcStar_hi t]
  have hΔP_norm : ∀ t, ‖ΔP t‖ ≤ (1 / 100 : ℝ) := fun t ↦ by
    have hpos : (ΔP t).PosSemidef :=
      (witness_scalar_posDef (by norm_num : (0 : ℝ) < 1 / 100)).posSemidef
    rw [hpos.l2_opNorm_eq_maxEigenvalue, witness_scalar_maxEig hpos.isHermitian rfl]
  have hΔu_norm : ∀ t, ‖Δu t‖ ≤ (1 : ℝ) := fun t ↦ by
    simp [Δu, EuclideanSpace.norm_eq]
  have hdrift_norm : ∀ t, ‖PStar (t + 1) - PStar t‖ ≤ (1 / 10 : ℝ) := fun t ↦ by
    have hdiff : PStar (t + 1) - PStar t =
        (-((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp [PStar, cStar]
      rw [← sub_smul]
      congr 1
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ t)]
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      change ‖(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [norm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℝ)]
  have hβ_pos : 0 < nnBeta 1 4 (41 / 10) (1 / 100) 1 (1 / 10) (1 / 100) := by
    rw [nnBeta_def]
    have hs1 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs10 : Real.sqrt (1 / 10 : ℝ) < 1 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hs41 : Real.sqrt (41 / 10 : ℝ) < 21 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [hs1, hs4]
    have hterm1 : (1 / 10 + Real.sqrt (1 / 10 : ℝ)) * (Real.sqrt (41 / 10 : ℝ) / 2) ≤
        (1 / 10 + 1 / 3) * ((21 / 10) / 2) := by
      have hposA : 0 ≤ 1 / 10 + Real.sqrt (1 / 10 : ℝ) := by positivity
      have hposB : 0 ≤ (21 / 10 : ℝ) / 2 := by norm_num
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have hterm2 : (Real.sqrt (41 / 10 : ℝ) + 1 / 10) * (1 / 100) * 1 ≤
        (21 / 10 + 1 / 10) * (1 / 100) * 1 := by linarith
    linarith
  have hβ_lt : nnBeta 1 4 (41 / 10) (1 / 100) 1 (1 / 10) (1 / 100) < Real.sqrt 5 := by
    have hle1 : nnBeta 1 4 (41 / 10) (1 / 100) 1 (1 / 10) (1 / 100) ≤ 1 := by
      rw [nnBeta_def]
      have hpos1 : 0 ≤ Real.sqrt (1 / 100 : ℝ) := Real.sqrt_nonneg _
      have hpos2 : 0 ≤ (Real.sqrt (1 / 100 : ℝ) + Real.sqrt (1 / 10 : ℝ)) *
          (Real.sqrt (41 / 10 : ℝ) / Real.sqrt 4) := by positivity
      have hpos3 : 0 ≤ (Real.sqrt (41 / 10 : ℝ) + Real.sqrt (1 / 100 : ℝ)) * (1 / 100) * 1 := by
        positivity
      linarith
    have hgt1 : (1 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hmain := nnControl_repaired_stability witness_isInputGainLipschitzOn hx𝕏
    zero_mem_simOperatingBox hfeas (by norm_num) (by norm_num)
    (fun t ↦ by
      rw [witness_scalar_minEig (hfeas t).1.isHermitian rfl]
      exact hcStar_lo t)
    (fun t ↦ by
      rw [witness_scalar_maxEig (hfeas t).1.isHermitian rfl]
      exact hcStar_hi t)
    hPTilde (by norm_num) hlamTildeMin hlamTildeMax
    (fun t ↦ rfl) (fun t ↦ witness_lin_error_le (hx𝕏 t))
    hΔP_norm hΔu_norm hdrift_norm hβ_pos
  have h0_eq : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext i
    fin_cases i <;> simp
  refine ⟨witnessDrift, witnessGain, simOperatingBox, 1 / 100, x, 0, uStar, Δu, PStar, ΔP,
    1, 1 / 40, 4, 41 / 10, 1 / 100, 1, 1 / 10, 4, 5,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ h0 ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0; simp [Δu] at this,
    fun _ h0 ↦ by have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0; simp [ΔP] at this,
    witness_isStabilizableOn, witness_isInputGainLipschitzOn,
    ⟨⟨by simp [witnessDrift, h0_eq], rfl⟩, zero_mem_simOperatingBox⟩,
    hx𝕏, hfeas, hβ_pos, hmain.2.1, (hmain.2.2.2.1 hβ_lt).2⟩

end JointNonVacuityWitness

end Papers.arxiv_2501_17333
