module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam M Tahir, "Efficient Stabilization of
   Hybrid Coulomb Spacecraft Formations using Control Lyapunov Functions", arXiv:2502.10564,
   https://arxiv.org/abs/2502.10564. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_10564.Defs
public import Papers.arxiv_2502_10564.CLF
public import Papers.arxiv_2502_10564.Allocation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Example Benchmark and Joint Intended-Domain Non-Vacuity

Formalization of the four-spacecraft planar Hybrid Coulomb Spacecraft Formation (HCSF) numerical
benchmark, printed solver matrix and exact LMI quadratic Control Lyapunov Function verification,
thrust impulse integral $I_t = \int_0^{t_f} \|T(t)\|\,dt$ across $\eta$-regimes, and joint
intended-domain non-vacuity witness under standard Lean axioms for Adam M. Tahir, *Efficient
Stabilization of Hybrid Coulomb Spacecraft Formations using Control Lyapunov Functions*
(`arXiv:2502.10564v1`).

## Main declarations

- **Four-spacecraft planar benchmark parameters**: `benchmarkMasses`, `benchmarkMasses_pos`,
  `benchmarkInitPos`, `benchmarkInitVel`, `benchmarkDesiredRel`, `benchmarkInitErrorPos`,
  `benchmarkInitErrorPos_apply`, `benchmarkInitErrorPos_norm_sq`, `benchmarkInitState`,
  `benchmarkInitState_ne_zero`.
- **Printed solver matrix and exact nominal LMI CLF**: `benchmarkPrintedP`,
  `benchmarkPrintedP_isSymm`, `benchmarkPrintedP_rayleigh_bounds`, `benchmarkPrintedP_posDef`,
  `lmiWitnessQ_inv_eq_blockSymmMat`, `benchmarkNominalP`, `benchmarkNominalP_eq_blockSymmMat`,
  `benchmarkNominalP_posDef`, `benchmarkNominalV_isCLF`.
- **Thrust impulse integral and $\eta$-regimes**: `thrustImpulse`, `thrustImpulse_nonneg`,
  `algorithm1Charge_eq_zero_of_eta_zero`, `algorithm1Thrust_eq_zero_of_eta_one`,
  `algorithm1Thrust_eq_zero_of_eta_one_unclamped`, `thrustImpulse_zero_of_eta_one`,
  `thrustImpulse_split_schedule`, `thrustImpulse_eq_tail_of_zero_initial`.
- **Joint intended-domain non-vacuity**: `benchmark_joint_intended_domain_nonvacuous`.

## Source correspondence

- Section V: Four-spacecraft planar benchmark
  parameters ($m = [100, 96, 130, 100]\ \mathrm{kg}$, initial positions, zero initial velocities,
  $150\ \mathrm{m}$ square target formation, initial relative error $\xi(0)$ with
  $\|\xi(0)\|^2 = 9300$), quadratic CLF matrix $P$ for $(\varepsilon = 0.01, \sigma = 1)$, thrust
  impulse $I_t = \int_0^{t_f} \|T\|\,dt$ for $\eta = 0$, $\eta = 1$, and switched $\eta(t)$, and
  simultaneous satisfaction of all CLF, thrust QP, charge clamping, and Algorithm 1 decay
  hypotheses on the intended benchmark domain.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_10564

open scoped BigOperators Matrix

/-! ## 1. Four-Spacecraft Planar Benchmark Parameters and Initial State -/

/-- Spacecraft masses $m = [100, 96, 130, 100]\ \mathrm{kg}$ for the $\mathcal{N} = 4$ benchmark. -/
@[expose] def benchmarkMasses : Fin 4 → ℝ := ![100, 96, 130, 100]

/-- Definitional expansion of `benchmarkMasses`. -/
theorem benchmarkMasses_def : benchmarkMasses = ![100, 96, 130, 100] := rfl

/-- All four benchmark spacecraft masses are strictly positive. -/
theorem benchmarkMasses_pos : ∀ i : Fin 4, 0 < benchmarkMasses i := by
  intro i
  fin_cases i <;> simp [benchmarkMasses_def]

/-- Initial inertial positions $x_1 = (-100, -90)$, $x_2 = (-50, 30)$, $x_3 = (100, 60)$, and
$x_4 = (100, -60)$ in $\mathbb{R}^2$. -/
@[expose] def benchmarkInitPos : Fin 4 → SpaceVec 2 :=
  ![WithLp.toLp 2 ![-100, -90],
    WithLp.toLp 2 ![-50, 30],
    WithLp.toLp 2 ![100, 60],
    WithLp.toLp 2 ![100, -60]]

/-- Definitional expansion of `benchmarkInitPos`. -/
theorem benchmarkInitPos_def :
    benchmarkInitPos =
      ![WithLp.toLp 2 ![-100, -90],
        WithLp.toLp 2 ![-50, 30],
        WithLp.toLp 2 ![100, 60],
        WithLp.toLp 2 ![100, -60]] := rfl

/-- Zero initial inertial velocities (the four spacecraft start from rest). -/
@[expose] def benchmarkInitVel : Fin 4 → SpaceVec 2 := 0

/-- Definitional expansion of `benchmarkInitVel`. -/
theorem benchmarkInitVel_def : benchmarkInitVel = 0 := rfl

/-- Desired relative formation $\xi^{\mathrm{des}} = [0, 150, 150, 150, 150, 0]^\top$ defining a
$150\ \mathrm{m}$ square. -/
@[expose] def benchmarkDesiredRel : RelVec 4 2 :=
  colStack
    ![WithLp.toLp 2 ![0, 150],
      WithLp.toLp 2 ![150, 150],
      WithLp.toLp 2 ![150, 0]]

/-- Definitional expansion of `benchmarkDesiredRel`. -/
theorem benchmarkDesiredRel_def :
    benchmarkDesiredRel =
      colStack
        ![WithLp.toLp 2 ![0, 150],
          WithLp.toLp 2 ![150, 150],
          WithLp.toLp 2 ![150, 0]] := rfl

/-- Initial relative position error $\xi(0) = \tilde{\xi}(0) - \xi^{\mathrm{des}}$. -/
@[expose] def benchmarkInitErrorPos : RelVec 4 2 :=
  relativeCoords benchmarkInitPos - benchmarkDesiredRel

/-- Definitional expansion of `benchmarkInitErrorPos`. -/
theorem benchmarkInitErrorPos_def :
    benchmarkInitErrorPos = relativeCoords benchmarkInitPos - benchmarkDesiredRel := rfl

/-- Coordinatewise evaluation $\xi(0) = [50, -30, 50, 0, 50, 30]^\top$. -/
theorem benchmarkInitErrorPos_apply :
    benchmarkInitErrorPos (0, 0) = 50 ∧
    benchmarkInitErrorPos (0, 1) = -30 ∧
    benchmarkInitErrorPos (1, 0) = 50 ∧
    benchmarkInitErrorPos (1, 1) = 0 ∧
    benchmarkInitErrorPos (2, 0) = 50 ∧
    benchmarkInitErrorPos (2, 1) = 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [benchmarkInitErrorPos_def, benchmarkInitPos_def, benchmarkDesiredRel_def,
      relativeCoords_apply, colStack_apply] <;>
    norm_num

/-- Column-stacked form of `benchmarkInitErrorPos`. -/
theorem benchmarkInitErrorPos_eq_colStack :
    benchmarkInitErrorPos =
      colStack
        ![WithLp.toLp 2 ![50, -30],
          WithLp.toLp 2 ![50, 0],
          WithLp.toLp 2 ![50, 30]] := by
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := benchmarkInitErrorPos_apply
  ext ⟨i, c⟩
  fin_cases i <;> fin_cases c <;> simp [h00, h01, h10, h11, h20, h21, colStack_apply]

/-- Squared Euclidean norm $\|\xi(0)\|^2 = 9300$ (so $\|\xi(0)\| = \sqrt{9300} \approx 96.4\
\mathrm{m}$). -/
theorem benchmarkInitErrorPos_norm_sq : ‖benchmarkInitErrorPos‖ ^ 2 = 9300 := by
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := benchmarkInitErrorPos_apply
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  change ∑ i : Fin 3, (benchmarkInitErrorPos.ofLp (i, 0) ^ 2 +
    benchmarkInitErrorPos.ofLp (i, 1) ^ 2) = 9300
  rw [Fin.sum_univ_three]
  change benchmarkInitErrorPos (0, 0) ^ 2 + benchmarkInitErrorPos (0, 1) ^ 2 +
    (benchmarkInitErrorPos (1, 0) ^ 2 + benchmarkInitErrorPos (1, 1) ^ 2) +
    (benchmarkInitErrorPos (2, 0) ^ 2 + benchmarkInitErrorPos (2, 1) ^ 2) = 9300
  rw [h00, h01, h10, h11, h20, h21]
  norm_num

/-- Initial full error state $\Xi(0) = \mathrm{Col}(\xi(0), 0) \in \mathbb{R}^{12}$. -/
@[expose] def benchmarkInitState : StateVec 4 2 := stateStack benchmarkInitErrorPos 0

/-- Definitional expansion of `benchmarkInitState`. -/
theorem benchmarkInitState_def :
    benchmarkInitState = stateStack benchmarkInitErrorPos 0 := rfl

/-- Squared Euclidean norm $\|\Xi(0)\|^2 = 9300$ of the initial error state. -/
theorem benchmarkInitState_norm_sq : ‖benchmarkInitState‖ ^ 2 = 9300 := by
  rw [benchmarkInitState_def, norm_sq_stateStack, benchmarkInitErrorPos_norm_sq]
  simp

/-- The initial benchmark error state $\Xi(0)$ is nonzero. -/
theorem benchmarkInitState_ne_zero : benchmarkInitState ≠ 0 := by
  intro h0
  have hsq := benchmarkInitState_norm_sq
  rw [h0] at hsq
  norm_num at hsq

/-! ## 2. Printed Numerical Matrix `P` and Exact Nominal LMI Quadratic CLF -/

/-- Printed numerical quadratic CLF matrix $P$ reported in Section V for $(\varepsilon = 0.01,
\sigma = 1)$. -/
@[expose] def benchmarkPrintedP : Matrix (StateIdx 4 2) (StateIdx 4 2) ℝ :=
  blockSymmMat 4 2 0.995057 0.00497061 0.995057

/-- Definitional expansion of `benchmarkPrintedP`. -/
theorem benchmarkPrintedP_def :
    benchmarkPrintedP = blockSymmMat 4 2 0.995057 0.00497061 0.995057 := rfl

/-- Symmetry of the printed matrix `benchmarkPrintedP`. -/
theorem benchmarkPrintedP_isSymm : benchmarkPrintedP.IsSymm :=
  isSymm_blockSymmMat 4 2 0.995057 0.00497061 0.995057

private lemma abs_two_dotProduct_le_norm_sq {N d : ℕ} (ξ ν : RelVec N d) :
    -(‖ξ‖ ^ 2 + ‖ν‖ ^ 2) ≤ 2 * dotProduct ξ.ofLp ν.ofLp ∧
      2 * dotProduct ξ.ofLp ν.ofLp ≤ ‖ξ‖ ^ 2 + ‖ν‖ ^ 2 := by
  have hterm : ∀ r : RelIdx N d,
      -((ξ r) ^ 2 + (ν r) ^ 2) ≤ 2 * (ξ r * ν r) ∧
        2 * (ξ r * ν r) ≤ (ξ r) ^ 2 + (ν r) ^ 2 := fun r ↦
    ⟨by nlinarith [sq_nonneg (ξ r + ν r)], by nlinarith [sq_nonneg (ξ r - ν r)]⟩
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine ⟨Finset.sum_le_sum fun r _ ↦ ?_, Finset.sum_le_sum fun r _ ↦ ?_⟩
  · have h := (hterm r).1
    simpa [sq] using h
  · have h := (hterm r).2
    simpa [sq] using h

/-- Explicit Rayleigh bounds $\frac{99}{100} \|\Xi\|^2 \le \Xi^\top P_{\mathrm{printed}} \Xi \le
\frac{101}{100} \|\Xi\|^2$ on the printed matrix `benchmarkPrintedP`. -/
theorem benchmarkPrintedP_rayleigh_bounds (Ξ : StateVec 4 2) :
    (99 / 100 : ℝ) * ‖Ξ‖ ^ 2 ≤ quadLyapunov benchmarkPrintedP Ξ ∧
      quadLyapunov benchmarkPrintedP Ξ ≤ (101 / 100 : ℝ) * ‖Ξ‖ ^ 2 := by
  let ξ := statePos Ξ
  let ν := stateVel Ξ
  have hΞ : stateStack ξ ν = Ξ := stateStack_statePos_stateVel Ξ
  have hnorm : ‖Ξ‖ ^ 2 = ‖ξ‖ ^ 2 + ‖ν‖ ^ 2 := by
    rw [← hΞ, norm_sq_stateStack]
  have hquad : quadLyapunov benchmarkPrintedP Ξ =
      0.995057 * (‖ξ‖ ^ 2 + ‖ν‖ ^ 2) + 0.00497061 * (2 * dotProduct ξ.ofLp ν.ofLp) := by
    rw [← hΞ, benchmarkPrintedP_def, quadLyapunov_blockSymmMat]
    ring
  obtain ⟨hlow, hhigh⟩ := abs_two_dotProduct_le_norm_sq ξ ν
  have hnn : 0 ≤ ‖ξ‖ ^ 2 + ‖ν‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hquad, hnorm]
  constructor <;> nlinarith

/-- Positive definiteness of the printed numerical matrix `benchmarkPrintedP`. -/
theorem benchmarkPrintedP_posDef : benchmarkPrintedP.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.isHermitian_iff_isSymm] using benchmarkPrintedP_isSymm, fun x hx ↦ ?_⟩
  let Ξ : StateVec 4 2 := WithLp.toLp 2 x
  have hΞne : Ξ ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hnorm_pos : 0 < ‖Ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΞne)
  have hlow := (benchmarkPrintedP_rayleigh_bounds Ξ).1
  change (99 / 100 : ℝ) * ‖Ξ‖ ^ 2 ≤ quadLyapunov benchmarkPrintedP Ξ at hlow
  rw [quadLyapunov_def] at hlow
  change (99 / 100 : ℝ) * ‖Ξ‖ ^ 2 ≤ dotProduct x (benchmarkPrintedP *ᵥ x) at hlow
  simp only [star_trivial]
  linarith

/-- Explicit block-symmetric inverse formula for the analytic LMI witness `lmiWitnessQ`. -/
theorem lmiWitnessQ_inv_eq_blockSymmMat (N d : ℕ) {ε σ : ℝ} (hσ : σ ≠ 0) :
    (lmiWitnessQ N d ε σ)⁻¹ =
      blockSymmMat N d
        ((2 + ε ^ 2) / (σ * (4 + ε ^ 2)))
        (ε / (σ * (4 + ε ^ 2)))
        (2 / (σ * (4 + ε ^ 2))) := by
  let P := blockSymmMat N d
    ((2 + ε ^ 2) / (σ * (4 + ε ^ 2)))
    (ε / (σ * (4 + ε ^ 2)))
    (2 / (σ * (4 + ε ^ 2)))
  have h4 : 4 + ε ^ 2 ≠ 0 := by nlinarith [sq_nonneg ε]
  have hQP : lmiWitnessQ N d ε σ * P = 1 := by
    ext (r | r) (s | s) <;>
      simp only [P, lmiWitnessQ_def, blockSymmMat_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] <;>
      by_cases hrs : r = s <;> simp [hrs] <;> field_simp [hσ, h4] <;> ring
  exact Matrix.inv_eq_right_inv hQP

/-- Exact nominal LMI quadratic CLF matrix $P_{\mathrm{nom}} = Q_{0.01, 1}^{-1}$ for
$(\varepsilon = 0.01, \sigma = 1)$. -/
@[expose] noncomputable def benchmarkNominalP : Matrix (StateIdx 4 2) (StateIdx 4 2) ℝ :=
  (lmiWitnessQ 4 2 (1 / 100) 1)⁻¹

/-- Definitional expansion of `benchmarkNominalP`. -/
theorem benchmarkNominalP_def :
    benchmarkNominalP = (lmiWitnessQ 4 2 (1 / 100) 1)⁻¹ := rfl

/-- Explicit rational block-symmetric form of `benchmarkNominalP`. -/
theorem benchmarkNominalP_eq_blockSymmMat :
    benchmarkNominalP =
      blockSymmMat 4 2 (20001 / 40001) (100 / 40001) (20000 / 40001) := by
  rw [benchmarkNominalP_def, lmiWitnessQ_inv_eq_blockSymmMat 4 2 one_ne_zero]
  congr 1 <;> norm_num

/-- Positive definiteness of `benchmarkNominalP`. -/
theorem benchmarkNominalP_posDef : benchmarkNominalP.PosDef := by
  have hLMI := exists_isClfLmiSolution 4 2 (by norm_num : (0 : ℝ) < 1 / 100) zero_lt_one
  exact (isControlLyapunovFunction_quadLyapunov_inv
    (by norm_num : (0 : ℝ) < 1 / 100) zero_lt_one hLMI).2.2.1

/-- `quadLyapunov benchmarkNominalP` is an exponentially stabilizing Control Lyapunov Function on
the 4-spacecraft planar error state space with decay rate $\varepsilon = 0.01$. -/
theorem benchmarkNominalV_isCLF :
    IsControlLyapunovFunction 4 2 (1 / 100) (quadLyapunov benchmarkNominalP) := by
  have hLMI := exists_isClfLmiSolution 4 2 (by norm_num : (0 : ℝ) < 1 / 100) zero_lt_one
  exact (isControlLyapunovFunction_quadLyapunov_inv
    (by norm_num : (0 : ℝ) < 1 / 100) zero_lt_one hLMI).2.2.2

/-! ## 3. Thrust Impulse Integral and $\eta$-Regime Properties -/

/-- Total thrust impulse $I_t = \int_0^{t_f} \|T(t)\|\,dt$ over the maneuver horizon $[0, t_f]$. -/
@[expose] noncomputable def thrustImpulse {N d : ℕ} (T : ℝ → ThrustVec N d) (t_f : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..t_f, ‖T t‖

/-- Definitional expansion of `thrustImpulse`. -/
theorem thrustImpulse_def {N d : ℕ} (T : ℝ → ThrustVec N d) (t_f : ℝ) :
    thrustImpulse T t_f = ∫ t in (0 : ℝ)..t_f, ‖T t‖ := rfl

/-- The thrust impulse $I_t$ is nonnegative whenever $0 \le t_f$. -/
theorem thrustImpulse_nonneg {N d : ℕ} (T : ℝ → ThrustVec N d) {t_f : ℝ} (ht : 0 ≤ t_f) :
    0 ≤ thrustImpulse T t_f := by
  rw [thrustImpulse_def]
  exact intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _

/-- Pure-thruster regime ($\eta = 0$): Algorithm 1 commands zero spacecraft charges for all
$q_{\max} \ge 0$. -/
theorem algorithm1Charge_eq_zero_of_eta_zero {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) {ε q_max : ℝ} (hqmax : 0 ≤ q_max) (Ξ : StateVec N d) :
    algorithm1Charge N d V m κ_c ξ_des ε 0 q_max Ξ = 0 := by
  rw [algorithm1Charge_def]
  by_cases hopen : lieDerivVec V (driftField N d) Ξ + ε * V Ξ ≤ 0
  · exact clampedChargeAllocation_eq_zero_of_nonpos V m κ_c ξ_des ε 0 q_max Ξ hopen
  · by_cases hN : N = 0
    · subst hN
      exact Subsingleton.elim _ _
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      by_cases hlam :
          0 ≤ orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hNpos⟩
      · exact clampedChargeAllocation_eq_zero_of_minEig_nonneg hNpos V m κ_c ξ_des ε 0 q_max Ξ hlam
      · rw [clampedChargeAllocation_eq_of_pos hNpos V m κ_c ξ_des ε 0 q_max Ξ
          (lt_of_not_ge hopen) (lt_of_not_ge hlam)]
        simp [min_eq_right hqmax]

/-- Pure-Coulomb regime ($\eta = 1$): whenever the clamped charge allocation achieves the full
open-loop CLF decay deficit, Algorithm 1 commands zero thrust. -/
theorem algorithm1Thrust_eq_zero_of_eta_one {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (ε q_max : ℝ) (Ξ : StateVec N d)
    (hdom :
      let q_star := clampedChargeAllocation N d V m κ_c ξ_des ε 1 q_max Ξ
      dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) +
        (lieDerivVec V (driftField N d) Ξ + ε * V Ξ) ≤ 0) :
    algorithm1Thrust N d V m κ_c ξ_des ε 1 q_max Ξ = 0 := by
  dsimp only at hdom
  rw [algorithm1Thrust_def, algorithm1Charge_def]
  split_ifs with hopen
  · rfl
  · rw [thrustQpMinimizer_def]
    have hc : lieDerivVec V (driftField N d) Ξ +
        dotProduct (clampedChargeAllocation N d V m κ_c ξ_des ε 1 q_max Ξ).ofLp
          (coulombLieMat V m κ_c ξ_des Ξ *ᵥ
            (clampedChargeAllocation N d V m κ_c ξ_des ε 1 q_max Ξ).ofLp) + ε * V Ξ ≤ 0 := by
      linarith
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hc)

/-- Unclamped pure-Coulomb regime ($\eta = 1$): when $\Lambda_{11} < 0$ and $q_{\max}$ exceeds
the unclamped charge magnitude, Algorithm 1 commands zero thrust. -/
theorem algorithm1Thrust_eq_zero_of_eta_one_unclamped {N d : ℕ} (hN : 0 < N)
    (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d)
    {ε q_max : ℝ} (Ξ : StateVec N d)
    (hlam : orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩ < 0)
    (hqmax : Real.sqrt (-(lieDerivVec V (driftField N d) Ξ + ε * V Ξ) /
      orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩) ≤ q_max) :
    algorithm1Thrust N d V m κ_c ξ_des ε 1 q_max Ξ = 0 := by
  by_cases hopen : lieDerivVec V (driftField N d) Ξ + ε * V Ξ ≤ 0
  · simp [algorithm1Thrust_def, hopen]
  · have hopen_pos : 0 < lieDerivVec V (driftField N d) Ξ + ε * V Ξ := lt_of_not_ge hopen
    refine algorithm1Thrust_eq_zero_of_eta_one V m κ_c ξ_des ε q_max Ξ ?_
    have hclamp : clampedChargeAllocation N d V m κ_c ξ_des ε 1 q_max Ξ =
        unclampedChargeAllocation N d V m κ_c ξ_des ε 1 Ξ := by
      rw [clampedChargeAllocation_eq_of_pos hN V m κ_c ξ_des ε 1 q_max Ξ hopen_pos hlam,
        unclampedChargeAllocation_eq_of_pos hN V m κ_c ξ_des ε 1 Ξ hopen_pos hlam]
      have harg : -1 * (lieDerivVec V (driftField N d) Ξ + ε * V Ξ) =
          -(lieDerivVec V (driftField N d) Ξ + ε * V Ξ) := by ring
      rw [harg, min_eq_right hqmax]
    have hsat := unclampedChargeAllocation_satisfies_qstar hN V m κ_c ξ_des zero_le_one
      hopen_pos hlam
    dsimp only at hsat ⊢
    rw [hclamp]
    linarith

/-- Vanishing thrust impulse ($I_t = 0$) in the pure-Coulomb regime $\eta = 1.0$ (Table I,
row $\eta = 1.0$). -/
theorem thrustImpulse_zero_of_eta_one {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (ε q_max : ℝ) (Ξ : ℝ → StateVec N d) {t_f : ℝ}
    (ht : 0 ≤ t_f)
    (hdom : ∀ t ∈ Set.Icc (0 : ℝ) t_f,
      let q_star := clampedChargeAllocation N d V m κ_c ξ_des ε 1 q_max (Ξ t)
      dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des (Ξ t) *ᵥ q_star.ofLp) +
        (lieDerivVec V (driftField N d) (Ξ t) + ε * V (Ξ t)) ≤ 0) :
    thrustImpulse (fun t ↦ algorithm1Thrust N d V m κ_c ξ_des ε 1 q_max (Ξ t)) t_f = 0 := by
  rw [thrustImpulse_def]
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) t_f,
      ‖algorithm1Thrust N d V m κ_c ξ_des ε 1 q_max (Ξ t)‖ = (0 : ℝ) := by
    intro t ht_mem
    rw [Set.uIcc_of_le ht] at ht_mem
    rw [algorithm1Thrust_eq_zero_of_eta_one V m κ_c ξ_des ε q_max (Ξ t) (hdom t ht_mem),
      norm_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- Additive splitting of the thrust impulse integral across a switching time $t_s$ (such as
$t_s = 300\ \mathrm{s}$, $t_f = 700\ \mathrm{s}$). -/
theorem thrustImpulse_split_schedule {N d : ℕ} (T : ℝ → ThrustVec N d) (t_s t_f : ℝ)
    (h1 : IntervalIntegrable (fun t ↦ ‖T t‖) MeasureTheory.volume 0 t_s)
    (h2 : IntervalIntegrable (fun t ↦ ‖T t‖) MeasureTheory.volume t_s t_f) :
    thrustImpulse T t_f = (∫ t in (0 : ℝ)..t_s, ‖T t‖) + (∫ t in t_s..t_f, ‖T t‖) := by
  rw [thrustImpulse_def, intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- Under a switched $\eta$-schedule where $T(t) = 0$ on $[0, t_s]$ ($\eta = 1.0$ initial phase),
the total thrust impulse reduces to the post-switch integral $\int_{t_s}^{t_f} \|T(t)\|\,dt$. -/
theorem thrustImpulse_eq_tail_of_zero_initial {N d : ℕ} (T : ℝ → ThrustVec N d) (t_s t_f : ℝ)
    (h2 : IntervalIntegrable (fun t ↦ ‖T t‖) MeasureTheory.volume t_s t_f)
    (hzero : ∀ t ∈ Set.uIcc (0 : ℝ) t_s, T t = 0) :
    thrustImpulse T t_f = ∫ t in t_s..t_f, ‖T t‖ := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) t_s, ‖T t‖ = (0 : ℝ) := fun t ht ↦ by
    rw [hzero t ht, norm_zero]
  have h1 : IntervalIntegrable (fun t ↦ ‖T t‖) MeasureTheory.volume 0 t_s :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr
      (fun t ht ↦ (hcongr t (Set.uIoc_subset_uIcc ht)).symm)
  rw [thrustImpulse_split_schedule T t_s t_f h1 h2,
    intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, zero_add]

/-! ## 4. Joint Intended-Domain Non-Vacuity Theorem -/

/-- Joint intended-domain non-vacuity witness on the concrete $\mathcal{N} = 4, d = 2$ planar
HCSF benchmark (`benchmarkMasses`, `coulombConstNominal`, `benchmarkDesiredRel`, nonzero initial
state `benchmarkInitState`, $\varepsilon = 0.01$, $\eta = 0.99$, $q_{\max} = 1$): all hypotheses
of `IsControlLyapunovFunction`, `thrustQp_feasible`, `clampedChargeAllocation_norm_le`,
`clampedChargeAllocation_best_approx`, and `algorithm1_clf_decay_rate` hold simultaneously, with
strictly positive open-loop CLF demand at $\Xi(0)$ and closed-loop decay
$\dot{V} \le -\varepsilon V$. -/
theorem benchmark_joint_intended_domain_nonvacuous :
    let V := quadLyapunov benchmarkNominalP
    let ε : ℝ := 1 / 100
    let η : ℝ := 99 / 100
    let q_max : ℝ := 1
    let Ξ₀ := benchmarkInitState
    (∀ i : Fin 4, 0 < benchmarkMasses i) ∧
    Ξ₀ ≠ 0 ∧
    0 < V Ξ₀ ∧
    0 < lieDerivVec V (driftField 4 2) Ξ₀ + ε * V Ξ₀ ∧
    IsControlLyapunovFunction 4 2 ε V ∧
    (∃ T_star : ThrustVec 4 2,
      IsThrustQpFeasible 4 2 V benchmarkMasses coulombConstNominal benchmarkDesiredRel ε Ξ₀
        (algorithm1Charge 4 2 V benchmarkMasses coulombConstNominal benchmarkDesiredRel
          ε η q_max Ξ₀) T_star) ∧
    ‖clampedChargeAllocation 4 2 V benchmarkMasses coulombConstNominal benchmarkDesiredRel
      ε η q_max Ξ₀‖ ≤ q_max ∧
    (∀ q : ChargeVec 4, ‖q‖ ≤ q_max →
      let q_star := clampedChargeAllocation 4 2 V benchmarkMasses coulombConstNominal
        benchmarkDesiredRel ε η q_max Ξ₀
      let target := -η * (lieDerivVec V (driftField 4 2) Ξ₀ + ε * V Ξ₀)
      |dotProduct q_star.ofLp
        (coulombLieMat V benchmarkMasses coulombConstNominal benchmarkDesiredRel Ξ₀ *ᵥ
          q_star.ofLp) - target| ≤
        |dotProduct q.ofLp
          (coulombLieMat V benchmarkMasses coulombConstNominal benchmarkDesiredRel Ξ₀ *ᵥ
            q.ofLp) - target|) ∧
    (let (q_star, T_star) := algorithm1 4 2 V benchmarkMasses coulombConstNominal
      benchmarkDesiredRel ε η q_max Ξ₀;
      lieDerivVec V (driftField 4 2) Ξ₀ +
        (lieDerivMat V (stateGC benchmarkMasses coulombConstNominal benchmarkDesiredRel
          (statePos Ξ₀)) Ξ₀ *ᵥ (vecMat (outerProd q_star)).ofLp) () +
        (lieDerivMat V (stateGT benchmarkMasses) Ξ₀ *ᵥ T_star.ofLp) () ≤ -ε * V Ξ₀) := by
  dsimp only
  have hVval : quadLyapunov benchmarkNominalP benchmarkInitState = 186009300 / 40001 := by
    rw [benchmarkNominalP_eq_blockSymmMat, benchmarkInitState_def, quadLyapunov_blockSymmMat,
      benchmarkInitErrorPos_norm_sq]
    simp only [WithLp.ofLp_zero, dotProduct_zero, norm_zero]
    norm_num
  have hLfval :
      lieDerivVec (quadLyapunov benchmarkNominalP) (driftField 4 2) benchmarkInitState = 0 := by
    rw [benchmarkNominalP_eq_blockSymmMat, benchmarkInitState_def,
      lieDerivVec_driftField_blockSymmMat]
    simp
  have hopen :
      0 < lieDerivVec (quadLyapunov benchmarkNominalP) (driftField 4 2) benchmarkInitState +
        (1 / 100 : ℝ) * quadLyapunov benchmarkNominalP benchmarkInitState := by
    rw [hLfval, hVval]
    norm_num
  refine ⟨benchmarkMasses_pos, benchmarkInitState_ne_zero, ?_, hopen, benchmarkNominalV_isCLF,
    ?_, ?_, ?_, ?_⟩
  · rw [hVval]
    norm_num
  · exact thrustQp_feasible benchmarkNominalV_isCLF benchmarkMasses_pos coulombConstNominal
      benchmarkDesiredRel benchmarkInitState _
  · exact clampedChargeAllocation_norm_le _ _ _ _ _ _ zero_le_one benchmarkInitState
  · intro q hq
    exact clampedChargeAllocation_best_approx (quadLyapunov benchmarkNominalP) benchmarkMasses
      coulombConstNominal benchmarkDesiredRel (by norm_num : (0 : ℝ) ≤ 99 / 100) zero_lt_one
      hopen q hq
  · exact algorithm1_clf_decay_rate benchmarkNominalV_isCLF benchmarkMasses_pos
      coulombConstNominal benchmarkDesiredRel (by norm_num : (0 : ℝ) ≤ 99 / 100)
      (by norm_num : (99 / 100 : ℝ) ≤ 1) zero_lt_one benchmarkInitState

end Papers.arxiv_2502_10564
