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

public import Papers.arxiv_2502_10564.Defs
public import Papers.arxiv_2502_10564.CLF
public import Papers.arxiv_2502_10564.Allocation

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise QCQP Control Allocation and Optimality of Algorithm 1

Pointwise quadratically constrained quadratic program (QCQP) formulation of CLF-based hybrid
Coulomb--thruster control allocation, active-constraint theorem, zero charge-weight equivalence
with $\eta = 1$, orthogonal spectral diagonalization, Lagrangian stationarity and KKT optimality,
exact thrust-weight correspondence $\gamma_2(\eta)$ proving global QCQP optimality of Algorithm 1,
and an explicit planar three-spacecraft equilateral counterexample showing non-uniqueness when the
minimum eigenvalue of $\lfloor L_{g_C} V \rceil$ is repeated, under standard Lean axioms for
Adam M. Tahir, *Efficient Stabilization of Hybrid Coulomb Spacecraft Formations using Control
Lyapunov Functions* (`arXiv:2502.10564v1`).

## Main declarations

- **Pointwise QCQP and active constraint**: `qcqpObj`, `IsQcqpFeasible`,
  `isQcqpFeasible_iff_isThrustQpFeasible`, `qcqp_minimizer_eq_constraint`,
  `qcqp_zero_charge_weight_eq_eta_one`.
- **Spectral diagonalization and Lagrangian**: `qcqpLagrangian`, `qcqpCoord_equiv`,
  `qcqpLagrangian_stationarity_iff`, `one_add_mul_diagonal_posSemidef_singular_iff`.
- **KKT equations and global optimality of Algorithm 1**: `qcqp_kkt_general_multiplicity`,
  `qcqp_kkt_simple_min_eig`, `gamma2OfEta`, `gamma2_threshold_iff`,
  `algorithm1_is_global_qcqp_minimizer`.
- **Repeated minimum eigenvalue counterexample**: `erratumEquilateralPos`,
  `erratumCounterexampleState`, `erratum_repeated_min_eig_counterexample`.

## Source correspondence

- Section IV: Pointwise
  QCQP objective and CLF decay inequality, active constraint at minimizers when
  $L_f V + \varepsilon V \ge 0$, and equivalence of $\gamma_1 = 0, \gamma_2 > 0$ with $\eta = 1$.
- Section IV.A: Eigenbasis change of coordinates, Lagrangian stationarity and singular
  PSD multiplier $\mu = -1 / \Lambda_{11}$, KKT equation, critical $\gamma_2$, and exact matching
  with Algorithm 1 for $\gamma_2(\eta)$.

## Formalization Notes

- Section IV.A: The deduction from $(I + \mu \Lambda)\tilde{q}^\star = 0$
  with $\mu = -1 / \Lambda_{11}$ that $\tilde{q}_i^\star = 0$ for all $i = 2, \dots, \mathcal{N}$
  implicitly assumes $\Lambda_{11} < \Lambda_{22}$ (simple minimum eigenvalue);
  `erratum_repeated_min_eig_counterexample` constructs an explicit planar equilateral
  three-spacecraft formation with $\Lambda_{11} = \Lambda_{22} = -1 < 2 = \Lambda_{33}$ where
  $\tilde{q}_2^\star \ne 0$ satisfies the KKT system.
-/

public section

namespace Papers.arxiv_2502_10564

open scoped BigOperators Matrix

/-! ## 1. Pointwise QCQP, Active Constraint, and Zero Charge-Weight Limit -/

/-- Pointwise QCQP objective $\gamma_1 q^\top q + \gamma_2 T^\top T$. -/
@[expose] def qcqpObj {N d : ℕ} (γ₁ γ₂ : ℝ) (q : ChargeVec N) (T : ThrustVec N d) : ℝ :=
  γ₁ * dotProduct q.ofLp q.ofLp + γ₂ * dotProduct T.ofLp T.ofLp

/-- Definitional expansion of `qcqpObj`. -/
theorem qcqpObj_def {N d : ℕ} (γ₁ γ₂ : ℝ) (q : ChargeVec N) (T : ThrustVec N d) :
    qcqpObj γ₁ γ₂ q T = γ₁ * dotProduct q.ofLp q.ofLp + γ₂ * dotProduct T.ofLp T.ofLp := rfl

/-- `qcqpObj` vanishes at `(0, 0)`. -/
@[simp] theorem qcqpObj_zero {N d : ℕ} (γ₁ γ₂ : ℝ) :
    qcqpObj γ₁ γ₂ (0 : ChargeVec N) (0 : ThrustVec N d) = 0 := by simp [qcqpObj_def]

/-- Norm-squared formula `qcqpObj γ₁ γ₂ q T = γ₁ * ‖q‖ ^ 2 + γ₂ * ‖T‖ ^ 2`. -/
theorem qcqpObj_eq_norm_sq {N d : ℕ} (γ₁ γ₂ : ℝ) (q : ChargeVec N) (T : ThrustVec N d) :
    qcqpObj γ₁ γ₂ q T = γ₁ * ‖q‖ ^ 2 + γ₂ * ‖T‖ ^ 2 := by
  simp [qcqpObj_def, dotProduct_ofLp_self]

/-- Quadratic scaling of `qcqpObj` under simultaneous scalar multiplication `(s • q, s • T)`. -/
theorem qcqpObj_smul {N d : ℕ} (γ₁ γ₂ s : ℝ) (q : ChargeVec N) (T : ThrustVec N d) :
    qcqpObj γ₁ γ₂ (s • q) (s • T) = s ^ 2 * qcqpObj γ₁ γ₂ q T := by
  rw [qcqpObj_eq_norm_sq, qcqpObj_eq_norm_sq, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs]
  ring

/-- Non-negativity of `qcqpObj` when `0 ≤ γ₁` and `0 ≤ γ₂`. -/
theorem qcqpObj_nonneg {N d : ℕ} {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (q : ChargeVec N) (T : ThrustVec N d) : 0 ≤ qcqpObj γ₁ γ₂ q T := by
  rw [qcqpObj_eq_norm_sq]
  exact add_nonneg (mul_nonneg hγ₁ (sq_nonneg _)) (mul_nonneg hγ₂ (sq_nonneg _))

/-- Pointwise QCQP feasibility constraint
$L_f V + q^\top \lfloor L_{g_C} V \rceil q + L_{g_T} V\,T + \varepsilon V \le 0$. -/
@[expose] def IsQcqpFeasible (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε : ℝ) (Ξ : StateVec N d) (q : ChargeVec N)
    (T : ThrustVec N d) : Prop :=
  lieDerivVec V (driftField N d) Ξ +
    dotProduct q.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q.ofLp) +
    (lieDerivMat V (stateGT m) Ξ *ᵥ T.ofLp) () + ε * V Ξ ≤ 0

/-- Definitional expansion of `IsQcqpFeasible`. -/
theorem isQcqpFeasible_def (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε : ℝ) (Ξ : StateVec N d) (q : ChargeVec N)
    (T : ThrustVec N d) :
    IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q T =
      (lieDerivVec V (driftField N d) Ξ +
        dotProduct q.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q.ofLp) +
        (lieDerivMat V (stateGT m) Ξ *ᵥ T.ofLp) () + ε * V Ξ ≤ 0) := rfl

/-- Logical equivalence unfolding `IsQcqpFeasible`. -/
@[simp, grind =] theorem isQcqpFeasible_iff {N d : ℕ} {V : StateVec N d → ℝ}
    {m : Fin N → ℝ} {κ_c : ℝ} {ξ_des : RelVec N d} {ε : ℝ} {Ξ : StateVec N d}
    {q : ChargeVec N} {T : ThrustVec N d} :
    IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q T ↔
      lieDerivVec V (driftField N d) Ξ +
        dotProduct q.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q.ofLp) +
        (lieDerivMat V (stateGT m) Ξ *ᵥ T.ofLp) () + ε * V Ξ ≤ 0 := Iff.rfl

/-- Equivalence between `IsQcqpFeasible` and `IsThrustQpFeasible`. -/
theorem isQcqpFeasible_iff_isThrustQpFeasible {N d : ℕ} {V : StateVec N d → ℝ}
    {m : Fin N → ℝ} {κ_c : ℝ} {ξ_des : RelVec N d} {ε : ℝ} {Ξ : StateVec N d}
    {q : ChargeVec N} {T : ThrustVec N d} :
    IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q T ↔
      IsThrustQpFeasible N d V m κ_c ξ_des ε Ξ q T := by
  rw [isQcqpFeasible_iff, isThrustQpFeasible_iff, lieDeriv_stateGC_eq_coulombLieMat_quad]

/-- Active-constraint theorem: unless $L_f V + \varepsilon V < 0$ (i.e. whenever
$L_f V + \varepsilon V \ge 0$), every global minimizer `(q_star, T_star)` of the pointwise QCQP
with `0 < γ₁` and `0 < γ₂` satisfies the CLF decay constraint with equality. -/
theorem qcqp_minimizer_eq_constraint {N d : ℕ} {V : StateVec N d → ℝ} {m : Fin N → ℝ}
    {κ_c : ℝ} {ξ_des : RelVec N d} {ε γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {Ξ : StateVec N d} (hopen : 0 ≤ lieDerivVec V (driftField N d) Ξ + ε * V Ξ)
    {q_star : ChargeVec N} {T_star : ThrustVec N d}
    (hfeas : IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q_star T_star)
    (hmin : ∀ (q : ChargeVec N) (T : ThrustVec N d),
      IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q T →
      qcqpObj γ₁ γ₂ q_star T_star ≤ qcqpObj γ₁ γ₂ q T) :
    lieDerivVec V (driftField N d) Ξ +
      dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) +
      (lieDerivMat V (stateGT m) Ξ *ᵥ T_star.ofLp) () + ε * V Ξ = 0 := by
  have hle := isQcqpFeasible_iff.mp hfeas
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  let c := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
  let Q := dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp)
  let L := (lieDerivMat V (stateGT m) Ξ *ᵥ T_star.ofLp) ()
  have hobj_pos : 0 < qcqpObj γ₁ γ₂ q_star T_star := by
    rw [qcqpObj_eq_norm_sq]
    by_cases hq0 : q_star = 0
    · have hT0 : T_star ≠ 0 := by
        intro hT
        have hQ0 : Q = 0 := by simp [Q, hq0]
        have hL0 : L = 0 := by simp [L, hT]
        have : c + Q + L < 0 := by dsimp only [c, Q, L]; linarith
        linarith
      have h1 : 0 ≤ γ₁ * ‖q_star‖ ^ 2 := mul_nonneg hγ₁.le (sq_nonneg _)
      have h2 : 0 < γ₂ * ‖T_star‖ ^ 2 := mul_pos hγ₂ (sq_pos_of_pos (norm_pos_iff.mpr hT0))
      linarith
    · have h1 : 0 < γ₁ * ‖q_star‖ ^ 2 := mul_pos hγ₁ (sq_pos_of_pos (norm_pos_iff.mpr hq0))
      have h2 : 0 ≤ γ₂ * ‖T_star‖ ^ 2 := mul_nonneg hγ₂.le (sq_nonneg _)
      linarith
  let δ : ℝ := -(c + Q + L)
  have hδ : 0 < δ := by dsimp only [δ, c, Q, L]; linarith
  let B : ℝ := 2 * |Q| + |L| + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  let s : ℝ := max (1 / 2) (1 - δ / (2 * B))
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs_lt_one : s < 1 :=
    max_lt (by norm_num) (by have : 0 < δ / (2 * B) := div_pos hδ (by positivity); linarith)
  have hs_feas : IsQcqpFeasible N d V m κ_c ξ_des ε Ξ (s • q_star) (s • T_star) := by
    rw [isQcqpFeasible_iff]
    have hsmulQ : dotProduct (s • q_star).ofLp
        (coulombLieMat V m κ_c ξ_des Ξ *ᵥ (s • q_star).ofLp) = s ^ 2 * Q := by
      have h1 : (s • q_star).ofLp = s • q_star.ofLp := rfl
      rw [h1, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [Q]; ring
    have hsmulL : (lieDerivMat V (stateGT m) Ξ *ᵥ (s • T_star).ofLp) () = s * L := by
      have h1 : (s • T_star).ofLp = s • T_star.ofLp := rfl
      rw [h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsmulQ, hsmulL]
    have h1ms : 1 - s ≤ δ / (2 * B) := by have := le_max_right (1 / 2) (1 - δ / (2 * B)); linarith
    have h1ms_nn : 0 ≤ 1 - s := by linarith
    have habs_sp1 : |s + 1| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    have habs_term : |-((s + 1) * Q + L)| ≤ B := by
      rw [abs_neg]
      calc |(s + 1) * Q + L| ≤ |(s + 1) * Q| + |L| := abs_add_le _ _
        _ = |s + 1| * |Q| + |L| := by rw [abs_mul]
        _ ≤ 2 * |Q| + |L| := by nlinarith [abs_nonneg Q]
        _ ≤ B := by dsimp only [B]; linarith
    have hprod : (1 - s) * (-((s + 1) * Q + L)) ≤ δ / 2 := by
      calc (1 - s) * (-((s + 1) * Q + L))
          ≤ (1 - s) * |-((s + 1) * Q + L)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) h1ms_nn
        _ ≤ (δ / (2 * B)) * B :=
            mul_le_mul h1ms habs_term (abs_nonneg _) (div_nonneg hδ.le (by positivity))
        _ = δ / 2 := by field_simp [hB.ne']
    have hdiff : lieDerivVec V (driftField N d) Ξ + s ^ 2 * Q + s * L + ε * V Ξ =
        (c + Q + L) + (1 - s) * (-((s + 1) * Q + L)) := by dsimp only [c]; ring
    rw [hdiff]; dsimp only [δ] at hprod ⊢; linarith
  have hle_min := hmin (s • q_star) (s • T_star) hs_feas
  rw [qcqpObj_smul] at hle_min
  have hsq_lt : s ^ 2 < 1 := by nlinarith
  nlinarith

/-- Zero charge-weight limit ($\gamma_1 = 0, \gamma_2 > 0$): when $L_f V + \varepsilon V > 0$ and
$\Lambda_{11} < 0$, the unclamped $\eta = 1$ charge allocation paired with zero thrust is QCQP
feasible and achieves the global minimum objective value `0`. -/
theorem qcqp_zero_charge_weight_eq_eta_one {N d : ℕ} (hN : 0 < N) (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) {ε γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    {Ξ : StateVec N d} (hopen : 0 < lieDerivVec V (driftField N d) Ξ + ε * V Ξ)
    (hlam : orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩ < 0) :
    let q_star := unclampedChargeAllocation N d V m κ_c ξ_des ε 1 Ξ
    let T_star : ThrustVec N d := 0
    IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q_star T_star ∧
      qcqpObj 0 γ₂ q_star T_star = 0 ∧
      ∀ (q : ChargeVec N) (T : ThrustVec N d),
        IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q T →
        qcqpObj 0 γ₂ q_star T_star ≤ qcqpObj 0 γ₂ q T := by
  let q_star := unclampedChargeAllocation N d V m κ_c ξ_des ε 1 Ξ
  let T_star : ThrustVec N d := 0
  have hq := unclampedChargeAllocation_satisfies_qstar hN V m κ_c ξ_des zero_le_one hopen hlam
  dsimp only at hq
  have hfeas : IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q_star T_star := by
    rw [isQcqpFeasible_iff]
    have hT0 : (lieDerivMat V (stateGT m) Ξ *ᵥ T_star.ofLp) () = 0 := by simp [T_star]
    rw [hT0]; linarith
  have hval : qcqpObj 0 γ₂ q_star T_star = 0 := by simp [qcqpObj_def, T_star]
  refine ⟨hfeas, hval, fun q T _ ↦ ?_⟩
  rw [hval]; exact qcqpObj_nonneg le_rfl hγ₂.le q T

/-! ## 2. Orthogonal Coordinate Diagonalization and Lagrangian Stationarity -/

/-- Lagrangian $\mathcal{L}(\tilde{q}, \tilde{T}, \mu)$ of the diagonalized pointwise QCQP
with $\gamma_1 = 1$. -/
@[expose] noncomputable def qcqpLagrangian {N d : ℕ} (γ₂ : ℝ) (Λ : Fin N → ℝ)
    (b_vec : ThrustVec N d) (c_val μ : ℝ) (q_tilde : ChargeVec N)
    (T_tilde : ThrustVec N d) : ℝ :=
  dotProduct q_tilde.ofLp
      (((1 : Matrix (Fin N) (Fin N) ℝ) + μ • Matrix.diagonal Λ) *ᵥ q_tilde.ofLp) +
    γ₂ * dotProduct T_tilde.ofLp T_tilde.ofLp + μ * (inner ℝ b_vec T_tilde + c_val)

/-- Definitional expansion of `qcqpLagrangian`. -/
theorem qcqpLagrangian_def {N d : ℕ} (γ₂ : ℝ) (Λ : Fin N → ℝ) (b_vec : ThrustVec N d)
    (c_val μ : ℝ) (q_tilde : ChargeVec N) (T_tilde : ThrustVec N d) :
    qcqpLagrangian γ₂ Λ b_vec c_val μ q_tilde T_tilde =
      dotProduct q_tilde.ofLp
          (((1 : Matrix (Fin N) (Fin N) ℝ) + μ • Matrix.diagonal Λ) *ᵥ q_tilde.ofLp) +
        γ₂ * dotProduct T_tilde.ofLp T_tilde.ofLp + μ * (inner ℝ b_vec T_tilde + c_val) := rfl

private lemma inner_thrust_eq_lieDerivGT {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (Ξ : StateVec N d) (T : ThrustVec N d) :
    let b_vec : ThrustVec N d := WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p
    inner ℝ b_vec T = (lieDerivMat V (stateGT m) Ξ *ᵥ T.ofLp) () := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma norm_sq_orthogonal_transpose_mulVec {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) (q : ChargeVec N) :
    let q_tilde : ChargeVec N := WithLp.toLp 2 ((orderedEigenvectorMat hM)ᵀ *ᵥ q.ofLp)
    dotProduct q_tilde.ofLp q_tilde.ofLp = dotProduct q.ofLp q.ofLp := by
  let R := orderedEigenvectorMat hM
  have hRq : Rᵀ *ᵥ q.ofLp = q.ofLp ᵥ* R := by
    ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  change dotProduct (Rᵀ *ᵥ q.ofLp) (Rᵀ *ᵥ q.ofLp) = dotProduct q.ofLp q.ofLp
  conv_lhs => arg 1; rw [hRq]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    orderedEigenvectorMat_mul_transpose hM, Matrix.vecMul_one]

/-- Orthogonal spectral coordinate equivalence between the original QCQP and the diagonalized
QCQP in terms of $\tilde{q} = R^\top q$ and $\tilde{T} = T$. -/
theorem qcqpCoord_equiv {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε γ₂ : ℝ) (Ξ : StateVec N d) (q : ChargeVec N) (T : ThrustVec N d) :
    let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
    let q_tilde : ChargeVec N := WithLp.toLp 2 ((orderedEigenvectorMat hM)ᵀ *ᵥ q.ofLp)
    let b_vec : ThrustVec N d := WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p
    let c_val := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
    qcqpObj 1 γ₂ q T = qcqpObj 1 γ₂ q_tilde T ∧
      (IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q T ↔
        c_val + ∑ i : Fin N, orderedEigenvalues hM i * (q_tilde i) ^ 2 +
          inner ℝ b_vec T ≤ 0) := by
  let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
  let q_tilde : ChargeVec N := WithLp.toLp 2 ((orderedEigenvectorMat hM)ᵀ *ᵥ q.ofLp)
  let b_vec : ThrustVec N d := WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p
  let c_val := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
  refine ⟨?_, ?_⟩
  · simp only [qcqpObj_def, norm_sq_orthogonal_transpose_mulVec hM q]
  · rw [isQcqpFeasible_iff, quad_eq_sum_orderedEigenvalues hM q, inner_thrust_eq_lieDerivGT]
    dsimp only [c_val, q_tilde, hM]
    constructor <;> intro h <;> linarith

private lemma hasFDerivAt_qcqpLagrangian_charge {N d : ℕ} (γ₂ : ℝ) (Λ : Fin N → ℝ)
    (b_vec : ThrustVec N d) (c_val μ : ℝ) (q_tilde : ChargeVec N) (T_tilde : ThrustVec N d) :
    HasFDerivAt (fun q' : ChargeVec N ↦ qcqpLagrangian γ₂ Λ b_vec c_val μ q' T_tilde)
      (∑ i : Fin N, (2 * (1 + μ * Λ i) * q_tilde i) • EuclideanSpace.proj (𝕜 := ℝ) i)
      q_tilde := by
  have hfun : (fun q' : ChargeVec N ↦ qcqpLagrangian γ₂ Λ b_vec c_val μ q' T_tilde) =
      fun q' : ChargeVec N ↦ (∑ i : Fin N, (1 + μ * Λ i) * (q' i * q' i)) +
        (γ₂ * dotProduct T_tilde.ofLp T_tilde.ofLp + μ * (inner ℝ b_vec T_tilde + c_val)) := by
    ext q'
    simp only [qcqpLagrangian_def, dotProduct, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ x : Fin N, q' x * (q' x + μ * (Λ x * q' x)) =
        ∑ i : Fin N, (1 + μ * Λ i) * (q' i * q' i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hsum]
  rw [hfun]
  have hterm : ∀ i : Fin N, HasFDerivAt (fun q' : ChargeVec N ↦ (1 + μ * Λ i) * (q' i * q' i))
      ((2 * (1 + μ * Λ i) * q_tilde i) • EuclideanSpace.proj (𝕜 := ℝ) i) q_tilde := by
    intro i
    have hi := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin N ↦ ℝ) 2 q_tilde i
    refine ((hi.mul hi).const_mul (1 + μ * Λ i)).congr_fderiv ?_
    ext h
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, add_apply]
    ring
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  exact (hsum.add_const (γ₂ * dotProduct T_tilde.ofLp T_tilde.ofLp +
    μ * (inner ℝ b_vec T_tilde + c_val))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q' ↦ by simp [Finset.sum_apply])

private lemma hasFDerivAt_qcqpLagrangian_thrust {N d : ℕ} (γ₂ : ℝ) (Λ : Fin N → ℝ)
    (b_vec : ThrustVec N d) (c_val μ : ℝ) (q_tilde : ChargeVec N) (T_tilde : ThrustVec N d) :
    HasFDerivAt (fun T' : ThrustVec N d ↦ qcqpLagrangian γ₂ Λ b_vec c_val μ q_tilde T')
      (∑ p : ThrustIdx N d,
        (2 * γ₂ * T_tilde p + μ * b_vec p) • EuclideanSpace.proj (𝕜 := ℝ) p)
      T_tilde := by
  let q_const := dotProduct q_tilde.ofLp
    (((1 : Matrix (Fin N) (Fin N) ℝ) + μ • Matrix.diagonal Λ) *ᵥ q_tilde.ofLp)
  have hfun : (fun T' : ThrustVec N d ↦ qcqpLagrangian γ₂ Λ b_vec c_val μ q_tilde T') =
      fun T' : ThrustVec N d ↦ (∑ p : ThrustIdx N d, (γ₂ * (T' p * T' p) + μ * b_vec p * T' p)) +
        (q_const + μ * c_val) := by
    ext T'
    simp only [qcqpLagrangian_def, q_const, dotProduct, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum]
    have hsum : ∑ x : ThrustIdx N d, γ₂ * (T' x * T' x) +
        ∑ x : ThrustIdx N d, μ * (T' x * b_vec x) =
        ∑ p : ThrustIdx N d, (γ₂ * (T' p * T' p) + μ * b_vec p * T' p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [mul_add, Finset.mul_sum]
    linarith [hsum]
  rw [hfun]
  have hterm : ∀ p : ThrustIdx N d,
      HasFDerivAt (fun T' : ThrustVec N d ↦ γ₂ * (T' p * T' p) + μ * b_vec p * T' p)
        ((2 * γ₂ * T_tilde p + μ * b_vec p) • EuclideanSpace.proj (𝕜 := ℝ) p) T_tilde := by
    intro p
    have hp := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : ThrustIdx N d ↦ ℝ) 2 T_tilde p
    refine (((hp.mul hp).const_mul γ₂).add (hp.const_mul (μ * b_vec p))).congr_fderiv ?_
    ext k
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦ hterm p
  exact (hsum.add_const (q_const + μ * c_val)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun T' ↦ by simp [Finset.sum_apply])

/-- First-order Lagrangian stationarity conditions $\partial \mathcal{L} / \partial \tilde{q} = 0$
and $\partial \mathcal{L} / \partial \tilde{T} = 0$ for `0 < γ₂`. -/
theorem qcqpLagrangian_stationarity_iff {N d : ℕ} {γ₂ : ℝ} (hγ₂ : 0 < γ₂) (Λ : Fin N → ℝ)
    (b_vec : ThrustVec N d) (c_val μ : ℝ) (q_tilde : ChargeVec N) (T_tilde : ThrustVec N d) :
    (((1 : Matrix (Fin N) (Fin N) ℝ) + μ • Matrix.diagonal Λ) *ᵥ q_tilde.ofLp = 0 ∧
        T_tilde = (-(μ / (2 * γ₂))) • b_vec) ↔
      (fderiv ℝ (fun q' ↦ qcqpLagrangian γ₂ Λ b_vec c_val μ q' T_tilde) q_tilde = 0 ∧
        fderiv ℝ (fun T' ↦ qcqpLagrangian γ₂ Λ b_vec c_val μ q_tilde T') T_tilde = 0) := by
  rw [(hasFDerivAt_qcqpLagrangian_charge γ₂ Λ b_vec c_val μ q_tilde T_tilde).fderiv,
    (hasFDerivAt_qcqpLagrangian_thrust γ₂ Λ b_vec c_val μ q_tilde T_tilde).fderiv]
  constructor
  · rintro ⟨hq, hT⟩
    refine ⟨?_, ?_⟩
    · ext h
      simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : q_tilde i + μ * (Λ i * q_tilde i) = 0 := by
        simpa [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
          using congrFun hq i
      calc 2 * (1 + μ * Λ i) * q_tilde i * h i
          = 2 * (q_tilde i + μ * (Λ i * q_tilde i)) * h i := by ring
        _ = 0 := by rw [hi]; ring
    · ext k
      simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, zero_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hp : T_tilde p = -(μ / (2 * γ₂)) * b_vec p := by
        simpa using congrArg (fun v : ThrustVec N d ↦ v p) hT
      rw [hp]
      have hne : 2 * γ₂ ≠ 0 := by positivity
      have hzero : 2 * γ₂ * (-(μ / (2 * γ₂)) * b_vec p) + μ * b_vec p = 0 := by
        field_simp [hne]; ring
      rw [hzero, zero_mul]
  · rintro ⟨hfq, hfT⟩
    refine ⟨?_, ?_⟩
    · ext i
      have hval := congrArg (fun L : ChargeVec N →L[ℝ] ℝ ↦
        L (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i 1))) hfq
      simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, zero_apply] at hval
      rw [Finset.sum_eq_single i] at hval
      · simp only [Pi.single_eq_same, mul_one] at hval
        simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linarith
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
    · ext p
      have hval := congrArg (fun L : ThrustVec N d →L[ℝ] ℝ ↦
        L (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) p 1))) hfT
      simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, zero_apply] at hval
      rw [Finset.sum_eq_single p] at hval
      · simp only [Pi.single_eq_same, mul_one] at hval
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hne : 2 * γ₂ ≠ 0 := by positivity
        have h1 : 2 * γ₂ * T_tilde p = -(μ * b_vec p) := by linarith
        calc T_tilde p = (2 * γ₂ * T_tilde p) / (2 * γ₂) := by field_simp [hne]
          _ = (-(μ * b_vec p)) / (2 * γ₂) := by rw [h1]
          _ = -(μ / (2 * γ₂)) * b_vec p := by ring
      · intro q _ hq; simp [Pi.single_eq_of_ne hq]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ p))

/-- Dual-feasible singular PSD multiplier criterion: for monotone $\Lambda$ with
$\Lambda_{11} < 0$, $I + \mu \Lambda$ is positive semidefinite and singular with $\mu \ge 0$ if
and only if $\mu = -1 / \Lambda_{11}$. -/
theorem one_add_mul_diagonal_posSemidef_singular_iff {N : ℕ} (hN : 0 < N) {Λ : Fin N → ℝ}
    (hΛ : Monotone Λ) (h0 : Λ ⟨0, hN⟩ < 0) (μ : ℝ) :
    (0 ≤ μ ∧
        ((1 : Matrix (Fin N) (Fin N) ℝ) + μ • Matrix.diagonal Λ).PosSemidef ∧
        ¬ IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) + μ • Matrix.diagonal Λ).det) ↔
      μ = -(Λ ⟨0, hN⟩)⁻¹ := by
  have hdiag_eq : (1 : Matrix (Fin N) (Fin N) ℝ) + μ • Matrix.diagonal Λ =
      Matrix.diagonal (fun i : Fin N ↦ 1 + μ * Λ i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag_eq]
  constructor
  · rintro ⟨hμ, hpsd, hnsing⟩
    have hnonneg : ∀ i : Fin N, 0 ≤ 1 + μ * Λ i := by
      intro i
      have hquad := hpsd.dotProduct_mulVec_nonneg (Pi.single (M := fun _ ↦ ℝ) i 1)
      simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal] at hquad
      rw [Finset.sum_eq_single i] at hquad
      · simpa using hquad
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
    have hdet_zero : (Matrix.diagonal (fun i : Fin N ↦ 1 + μ * Λ i)).det = 0 := by
      by_contra hne; exact hnsing (isUnit_iff_ne_zero.mpr hne)
    rw [Matrix.det_diagonal, Finset.prod_eq_zero_iff] at hdet_zero
    obtain ⟨i₁, _, hi₁⟩ := hdet_zero
    have hmul_le : μ * Λ ⟨0, hN⟩ ≤ μ * Λ i₁ :=
      mul_le_mul_of_nonneg_left (hΛ (Nat.zero_le i₁.1)) hμ
    have h0_nn := hnonneg ⟨0, hN⟩
    have heq1 : μ * Λ ⟨0, hN⟩ = -1 := by linarith
    have h0_ne : Λ ⟨0, hN⟩ ≠ 0 := h0.ne
    calc μ = (μ * Λ ⟨0, hN⟩) * (Λ ⟨0, hN⟩)⁻¹ := by field_simp [h0_ne]
      _ = (-1) * (Λ ⟨0, hN⟩)⁻¹ := by rw [heq1]
      _ = -(Λ ⟨0, hN⟩)⁻¹ := by ring
  · intro hμ
    have h0_ne : Λ ⟨0, hN⟩ ≠ 0 := h0.ne
    have hμ_pos : 0 < μ := by rw [hμ, neg_inv]; exact inv_pos.mpr (neg_pos.mpr h0)
    have h0_zero : 1 + μ * Λ ⟨0, hN⟩ = 0 := by rw [hμ]; field_simp [h0_ne]; ring
    have hnonneg : ∀ i : Fin N, 0 ≤ 1 + μ * Λ i := by
      intro i
      have hmul : μ * Λ ⟨0, hN⟩ ≤ μ * Λ i :=
        mul_le_mul_of_nonneg_left (hΛ (Nat.zero_le i.1)) hμ_pos.le
      linarith
    refine ⟨hμ_pos.le, ?_, ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · simp [Matrix.isHermitian_iff_isSymm]
      · simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hsq : 0 ≤ x i * x i := mul_self_nonneg (x i)
        nlinarith [hnonneg i]
    · rw [Matrix.det_diagonal, isUnit_iff_ne_zero, not_not]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) h0_zero

/-! ## 3. KKT Equations, Critical Thrust Weight $\gamma_2(\eta)$, and Global QCQP Optimality -/

/-- Under $\mu = -1 / \Lambda_{11}$, every coordinate $\tilde{q}_i^\star$ corresponding to an
eigenvalue strictly larger than $\Lambda_{11}$ vanishes. -/
theorem qcqp_kkt_general_multiplicity {N : ℕ} (hN : 0 < N) {Λ : Fin N → ℝ}
    (h0 : Λ ⟨0, hN⟩ < 0) {μ : ℝ} (hμ : μ = -(Λ ⟨0, hN⟩)⁻¹) {q_tilde : ChargeVec N}
    (hq : ((1 : Matrix (Fin N) (Fin N) ℝ) + μ • Matrix.diagonal Λ) *ᵥ q_tilde.ofLp = 0) :
    ∀ i : Fin N, Λ ⟨0, hN⟩ < Λ i → q_tilde i = 0 := by
  intro i hlt
  have hi_raw : q_tilde i + μ * (Λ i * q_tilde i) = 0 := by
    simpa [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
      using congrFun hq i
  have hi : (1 + μ * Λ i) * q_tilde i = 0 := by linarith
  have h0_ne : Λ ⟨0, hN⟩ ≠ 0 := h0.ne
  have hfac_ne : 1 + μ * Λ i ≠ 0 := by
    intro hzero
    rw [hμ] at hzero
    have hmul := congrArg (fun x : ℝ ↦ x * Λ ⟨0, hN⟩) hzero
    simp only [zero_mul] at hmul
    have hsimp : (1 + -(Λ ⟨0, hN⟩)⁻¹ * Λ i) * Λ ⟨0, hN⟩ = Λ ⟨0, hN⟩ - Λ i := by
      field_simp [h0_ne]; ring
    linarith
  exact (mul_eq_zero.mp hi).resolve_left hfac_ne

/-- Simple-minimum-eigenvalue KKT reduction: when
$\Lambda_{11} < \Lambda_{ii}$ for all $i > 1$, $\tilde{q}_i^\star = 0$ for all $i \ne 1$ and
complementary slackness reduces to $\Lambda_{11} (\tilde{q}_1^\star)^2 +
\frac{1}{2 \gamma_2 \Lambda_{11}} \|L_{g_T} V\|^2 + L_f V + \varepsilon V = 0$. -/
theorem qcqp_kkt_simple_min_eig {N d : ℕ} (hN : 0 < N) {γ₂ : ℝ} (hγ₂ : 0 < γ₂) {Λ : Fin N → ℝ}
    (h0 : Λ ⟨0, hN⟩ < 0) (hsimple : ∀ i : Fin N, i ≠ ⟨0, hN⟩ → Λ ⟨0, hN⟩ < Λ i)
    {b_vec : ThrustVec N d} {c_val μ : ℝ} (hμ : μ = -(Λ ⟨0, hN⟩)⁻¹)
    {q_tilde : ChargeVec N} {T_tilde : ThrustVec N d}
    (hq : ((1 : Matrix (Fin N) (Fin N) ℝ) + μ • Matrix.diagonal Λ) *ᵥ q_tilde.ofLp = 0)
    (hT : T_tilde = (-(μ / (2 * γ₂))) • b_vec)
    (hcomp : c_val + ∑ i : Fin N, Λ i * (q_tilde i) ^ 2 + inner ℝ b_vec T_tilde = 0) :
    (∀ i : Fin N, i ≠ ⟨0, hN⟩ → q_tilde i = 0) ∧
      Λ ⟨0, hN⟩ * (q_tilde ⟨0, hN⟩) ^ 2 +
        (1 / (2 * γ₂ * Λ ⟨0, hN⟩)) * ‖b_vec‖ ^ 2 + c_val = 0 := by
  have hzero_rest : ∀ i : Fin N, i ≠ ⟨0, hN⟩ → q_tilde i = 0 := fun i hi ↦
    qcqp_kkt_general_multiplicity hN h0 hμ hq i (hsimple i hi)
  refine ⟨hzero_rest, ?_⟩
  have hsum : ∑ i : Fin N, Λ i * (q_tilde i) ^ 2 = Λ ⟨0, hN⟩ * (q_tilde ⟨0, hN⟩) ^ 2 := by
    rw [Finset.sum_eq_single ⟨0, hN⟩]
    · intro i _ hi; simp [hzero_rest i hi]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hinner : inner ℝ b_vec T_tilde = (1 / (2 * γ₂ * Λ ⟨0, hN⟩)) * ‖b_vec‖ ^ 2 := by
    rw [hT, inner_smul_right, real_inner_self_eq_norm_sq, hμ]
    have h0_ne : Λ ⟨0, hN⟩ ≠ 0 := h0.ne
    have hγ₂_ne : γ₂ ≠ 0 := hγ₂.ne'
    have hcoeff : -(-(Λ ⟨0, hN⟩)⁻¹ / (2 * γ₂)) = 1 / (2 * γ₂ * Λ ⟨0, hN⟩) := by
      field_simp [h0_ne, hγ₂_ne]
    rw [hcoeff]
  rw [hsum, hinner] at hcomp
  linarith

/-- Thrust penalty weight $\gamma_2(\eta) = -\frac{L_{g_T} V\,L_{g_T} V^\top}
{2 (1 - \eta) \Lambda_{11} (L_f V + \varepsilon V)}$ matching Algorithm 1 in Section IV.A. -/
@[expose] noncomputable def gamma2OfEta {N d : ℕ} (hN : 0 < N) (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) (ε η : ℝ) (Ξ : StateVec N d) : ℝ :=
  let b_vec : ThrustVec N d := WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p
  let Λ0 := orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩
  let c_val := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
  (-(‖b_vec‖ ^ 2)) / (2 * (1 - η) * Λ0 * c_val)

/-- Definitional expansion of `gamma2OfEta`. -/
theorem gamma2OfEta_def {N d : ℕ} (hN : 0 < N) (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (ε η : ℝ) (Ξ : StateVec N d) :
    gamma2OfEta hN V m κ_c ξ_des ε η Ξ =
      let b_vec : ThrustVec N d := WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p
      let Λ0 := orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩
      let c_val := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
      (-(‖b_vec‖ ^ 2)) / (2 * (1 - η) * Λ0 * c_val) := rfl

/-- Critical $\gamma_2$ threshold: for `0 < γ₂`, $\Lambda_{11} < 0$, and $c_{\mathrm{val}} > 0$,
the KKT equation $\Lambda_{11} \tilde{q}_1^2 + \frac{1}{2 \gamma_2 \Lambda_{11}} \|b\|^2 +
c_{\mathrm{val}} = 0$ admits a real solution $\tilde{q}_1$ if and only if
$\|b\|^2 / (2 (-\Lambda_{11}) c_{\mathrm{val}}) \le \gamma_2$. -/
theorem gamma2_threshold_iff {N d : ℕ} {γ₂ Λ0 c_val : ℝ} (hγ₂ : 0 < γ₂) (hΛ0 : Λ0 < 0)
    (hc : 0 < c_val) (b_vec : ThrustVec N d) :
    (∃ q0 : ℝ, Λ0 * q0 ^ 2 + (1 / (2 * γ₂ * Λ0)) * ‖b_vec‖ ^ 2 + c_val = 0) ↔
      ‖b_vec‖ ^ 2 / (2 * (-Λ0) * c_val) ≤ γ₂ := by
  have hΛ0_ne : Λ0 ≠ 0 := hΛ0.ne
  have hγ₂_ne : γ₂ ≠ 0 := hγ₂.ne'
  have hnegΛ0 : 0 < -Λ0 := neg_pos.mpr hΛ0
  have hden_pos : 0 < 2 * (-Λ0) * c_val := by positivity
  constructor
  · rintro ⟨q0, hq0⟩
    have hnonpos : Λ0 * q0 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hΛ0.le (sq_nonneg q0)
    have hrem : 0 ≤ (1 / (2 * γ₂ * Λ0)) * ‖b_vec‖ ^ 2 + c_val := by linarith
    have hmul : 0 ≤ (2 * γ₂ * (-Λ0)) * ((1 / (2 * γ₂ * Λ0)) * ‖b_vec‖ ^ 2 + c_val) :=
      mul_nonneg (by positivity) hrem
    have hid : (2 * γ₂ * (-Λ0)) * ((1 / (2 * γ₂ * Λ0)) * ‖b_vec‖ ^ 2 + c_val) =
        γ₂ * (2 * (-Λ0) * c_val) - ‖b_vec‖ ^ 2 := by field_simp [hΛ0_ne, hγ₂_ne]; ring
    rw [hid] at hmul
    exact (div_le_iff₀ hden_pos).mpr (by linarith)
  · intro hle
    have hmul : ‖b_vec‖ ^ 2 ≤ γ₂ * (2 * (-Λ0) * c_val) := (div_le_iff₀ hden_pos).mp hle
    let rhs : ℝ := ((1 / (2 * γ₂ * Λ0)) * ‖b_vec‖ ^ 2 + c_val) / (-Λ0)
    have hrhs_nn : 0 ≤ rhs := by
      refine div_nonneg ?_ hnegΛ0.le
      have hprod : 0 ≤ (2 * γ₂ * (-Λ0)) * ((1 / (2 * γ₂ * Λ0)) * ‖b_vec‖ ^ 2 + c_val) := by
        have hid : (2 * γ₂ * (-Λ0)) * ((1 / (2 * γ₂ * Λ0)) * ‖b_vec‖ ^ 2 + c_val) =
            γ₂ * (2 * (-Λ0) * c_val) - ‖b_vec‖ ^ 2 := by field_simp [hΛ0_ne, hγ₂_ne]; ring
        linarith
      exact nonneg_of_mul_nonneg_right hprod (by positivity)
    refine ⟨Real.sqrt rhs, ?_⟩
    rw [Real.sq_sqrt hrhs_nn]; dsimp only [rhs]; field_simp [hΛ0_ne]; ring

/-- Global QCQP optimality of Algorithm 1: for $\eta \in [0, 1)$, $L_f V + \varepsilon V > 0$,
$\Lambda_{11} < 0$, $L_{g_T} V \ne 0$, and $\gamma_2 = \gamma_2(\eta)$, the unclamped Algorithm 1
pair `(q_star, T_star)` is QCQP feasible and globally minimizes `qcqpObj 1 γ₂` over all QCQP
feasible `(q, T)`. -/
theorem algorithm1_is_global_qcqp_minimizer {N d : ℕ} (hN : 0 < N) (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) {ε η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    {Ξ : StateVec N d} (hopen : 0 < lieDerivVec V (driftField N d) Ξ + ε * V Ξ)
    (hlam : orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩ < 0)
    (hb : (WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p : ThrustVec N d) ≠ 0) :
    let γ₂ := gamma2OfEta hN V m κ_c ξ_des ε η Ξ
    let q_star := unclampedChargeAllocation N d V m κ_c ξ_des ε η Ξ
    let T_star := thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star
    IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q_star T_star ∧
      ∀ (q : ChargeVec N) (T : ThrustVec N d),
        IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q T →
        qcqpObj 1 γ₂ q_star T_star ≤ qcqpObj 1 γ₂ q T := by
  let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
  let Λ := orderedEigenvalues hM
  let R := orderedEigenvectorMat hM
  let i0 : Fin N := ⟨0, hN⟩
  let Λ0 : ℝ := Λ i0
  let c_val : ℝ := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
  let b_vec : ThrustVec N d := WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p
  let γ₂ : ℝ := gamma2OfEta hN V m κ_c ξ_des ε η Ξ
  let q_star := unclampedChargeAllocation N d V m κ_c ξ_des ε η Ξ
  let T_star := thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star
  have hΛ0_neg : Λ0 < 0 := hlam
  have hΛ0_ne : Λ0 ≠ 0 := hΛ0_neg.ne
  have hnegΛ0 : 0 < -Λ0 := neg_pos.mpr hΛ0_neg
  have hb_pos : 0 < ‖b_vec‖ := norm_pos_iff.mpr hb
  have hb_sq_pos : 0 < ‖b_vec‖ ^ 2 := sq_pos_of_pos hb_pos
  have hb_sq_ne : ‖b_vec‖ ^ 2 ≠ 0 := hb_sq_pos.ne'
  have h1mη_pos : 0 < 1 - η := by linarith
  have hden_pos : 0 < 2 * (1 - η) * (-Λ0) * c_val := by positivity
  have hγ₂_eq : γ₂ = ‖b_vec‖ ^ 2 / (2 * (1 - η) * (-Λ0) * c_val) := by
    change gamma2OfEta hN V m κ_c ξ_des ε η Ξ = _
    rw [gamma2OfEta_def]
    change -(‖b_vec‖ ^ 2) / (2 * (1 - η) * Λ0 * c_val) = _
    field_simp [hΛ0_ne, h1mη_pos.ne', hopen.ne']
  have hγ₂_pos : 0 < γ₂ := by rw [hγ₂_eq]; positivity
  have hq_quad : dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) =
      -η * c_val := by
    have hq := unclampedChargeAllocation_satisfies_qstar hN V m κ_c ξ_des hη0 hopen hlam
    dsimp only at hq
    change dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) + η * c_val = 0
      at hq
    linarith
  have hc_qstar : lieDerivVec V (driftField N d) Ξ +
      dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) + ε * V Ξ =
      (1 - η) * c_val := by
    rw [hq_quad]; dsimp only [c_val]; ring
  have hTs_eq : T_star = (-((1 - η) * c_val / ‖b_vec‖ ^ 2)) • b_vec := by
    dsimp only [T_star]
    rw [thrustQpMinimizer_def]; dsimp only; rw [hc_qstar]
    exact ite_eq_right (fun hle ↦ False.elim ((not_le.mpr (mul_pos h1mη_pos hopen)) hle))
  have hfeas_star : IsQcqpFeasible N d V m κ_c ξ_des ε Ξ q_star T_star := by
    rw [isQcqpFeasible_iff]
    have hinner : (lieDerivMat V (stateGT m) Ξ *ᵥ T_star.ofLp) () =
        dotProduct b_vec.ofLp T_star.ofLp := by
      simp [b_vec, Matrix.mulVec, dotProduct]
    have hsum : lieDerivVec V (driftField N d) Ξ +
        dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) +
        (lieDerivMat V (stateGT m) Ξ *ᵥ T_star.ofLp) () + ε * V Ξ =
        (1 - η) * c_val + dotProduct b_vec.ofLp T_star.ofLp := by linarith [hc_qstar, hinner]
    rw [hsum, hTs_eq]
    have hsmul : ((-((1 - η) * c_val / ‖b_vec‖ ^ 2)) • b_vec).ofLp =
        (-((1 - η) * c_val / ‖b_vec‖ ^ 2)) • b_vec.ofLp := rfl
    rw [hsmul, dotProduct_smul, dotProduct_ofLp_self, smul_eq_mul]
    have hcancel : (1 - η) * c_val + -((1 - η) * c_val / ‖b_vec‖ ^ 2) * ‖b_vec‖ ^ 2 = 0 := by
      field_simp [hb_sq_ne]; ring
    linarith
  have hq_norm_sq : ‖q_star‖ ^ 2 = -η * c_val / Λ0 := by
    dsimp only [q_star]
    rw [unclampedChargeAllocation_eq_of_pos hN V m κ_c ξ_des ε η Ξ hopen hlam]
    have hrad : 0 ≤ -η * c_val / Λ0 := by
      have heq : -η * c_val / Λ0 = (η * c_val) / (-Λ0) := by ring
      rw [heq]; exact div_nonneg (by positivity) hnegΛ0.le
    let v : Fin N → ℝ := Pi.single i0 (Real.sqrt (-η * c_val / Λ0))
    have hsingle : ‖(WithLp.toLp 2 (R *ᵥ v) : ChargeVec N)‖ ^ 2 =
        Real.sqrt (-η * c_val / Λ0) ^ 2 := by
      rw [← dotProduct_ofLp_self]
      change dotProduct (R *ᵥ v) (R *ᵥ v) = Real.sqrt (-η * c_val / Λ0) ^ 2
      have hRv : R *ᵥ v = v ᵥ* Rᵀ := by
        ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
      conv_lhs => arg 1; rw [hRv]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        orderedEigenvectorMat_transpose_mul hM, Matrix.vecMul_one]
      change ∑ i : Fin N, v i * v i = Real.sqrt (-η * c_val / Λ0) ^ 2
      rw [Finset.sum_eq_single i0]
      · simp [v, sq]
      · intro i _ hi; simp [v, Pi.single_eq_of_ne hi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i0))
    change ‖(WithLp.toLp 2 (R *ᵥ v) : ChargeVec N)‖ ^ 2 = -η * c_val / Λ0
    rw [hsingle, Real.sq_sqrt hrad]
  have hT_norm_sq : ‖T_star‖ ^ 2 = ((1 - η) * c_val) ^ 2 / ‖b_vec‖ ^ 2 := by
    rw [hTs_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
      div_pow ((1 - η) * c_val) (‖b_vec‖ ^ 2) 2, sq (‖b_vec‖ ^ 2)]
    field_simp [hb_sq_ne]
  have hopt_val : qcqpObj 1 γ₂ q_star T_star = (1 + η) * c_val / (2 * (-Λ0)) := by
    rw [qcqpObj_eq_norm_sq, one_mul, hq_norm_sq, hT_norm_sq, hγ₂_eq]
    field_simp [hΛ0_ne, hb_sq_ne, h1mη_pos.ne', hopen.ne']; ring
  refine ⟨hfeas_star, fun q T hfeas ↦ ?_⟩
  change qcqpObj 1 γ₂ q_star T_star ≤ qcqpObj 1 γ₂ q T
  rw [qcqpObj_eq_norm_sq 1 γ₂ q T, one_mul, hopt_val]
  let s : ℝ := ‖q‖ ^ 2
  have hcoord := (qcqpCoord_equiv V m κ_c ξ_des ε γ₂ Ξ q T).2.mp hfeas
  dsimp only at hcoord
  let q_tilde : ChargeVec N := WithLp.toLp 2 (Rᵀ *ᵥ q.ofLp)
  have hq_tilde_norm : ∑ i : Fin N, (q_tilde i) ^ 2 = s := by
    have h1 : ∑ i : Fin N, (q_tilde i) ^ 2 = dotProduct q_tilde.ofLp q_tilde.ofLp := by
      simp [dotProduct, sq]
    rw [h1, norm_sq_orthogonal_transpose_mulVec hM q, dotProduct_ofLp_self]
  have hquad_low : Λ0 * s ≤ ∑ i : Fin N, Λ i * (q_tilde i) ^ 2 := by
    rw [← hq_tilde_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (monotone_orderedEigenvalues hM (Nat.zero_le i.1)) (sq_nonneg _)
  have hlin_low : c_val + Λ0 * s + inner ℝ b_vec T ≤ 0 := by linarith
  by_cases hres : c_val + Λ0 * s ≤ 0
  · have hs_ge : c_val / (-Λ0) ≤ s := (div_le_iff₀ hnegΛ0).mpr (by linarith)
    have hopt_le : (1 + η) * c_val / (2 * (-Λ0)) ≤ c_val / (-Λ0) := by
      rw [div_le_div_iff₀ (by positivity) hnegΛ0]; nlinarith
    have hT_nn : 0 ≤ γ₂ * ‖T‖ ^ 2 := mul_nonneg hγ₂_pos.le (sq_nonneg _)
    linarith
  · have hres_pos : 0 < c_val + Λ0 * s := lt_of_not_ge hres
    have hcs : c_val + Λ0 * s ≤ ‖b_vec‖ * ‖T‖ := by
      have h1 : c_val + Λ0 * s ≤ -inner ℝ b_vec T := by linarith
      exact le_trans (le_trans h1 (neg_le_abs _)) (abs_real_inner_le_norm b_vec T)
    have hsq_le : (c_val + Λ0 * s) ^ 2 ≤ ‖b_vec‖ ^ 2 * ‖T‖ ^ 2 := by
      calc (c_val + Λ0 * s) ^ 2 ≤ (‖b_vec‖ * ‖T‖) ^ 2 := pow_le_pow_left₀ hres_pos.le hcs 2
        _ = ‖b_vec‖ ^ 2 * ‖T‖ ^ 2 := by ring
    have hT_low : (c_val + Λ0 * s) ^ 2 / ‖b_vec‖ ^ 2 ≤ ‖T‖ ^ 2 :=
      (div_le_iff₀ hb_sq_pos).mpr (by linarith)
    have hobj_low : s + γ₂ * ((c_val + Λ0 * s) ^ 2 / ‖b_vec‖ ^ 2) ≤ s + γ₂ * ‖T‖ ^ 2 :=
      add_le_add (le_refl s) (mul_le_mul_of_nonneg_left hT_low hγ₂_pos.le)
    have hsq_comp : (1 + η) * c_val / (2 * (-Λ0)) ≤
        s + γ₂ * ((c_val + Λ0 * s) ^ 2 / ‖b_vec‖ ^ 2) := by
      rw [hγ₂_eq]
      have h1 : (2 * (1 - η) * (-Λ0) * c_val) *
          (‖b_vec‖ ^ 2 / (2 * (1 - η) * (-Λ0) * c_val) *
            ((c_val + Λ0 * s) ^ 2 / ‖b_vec‖ ^ 2)) = (c_val + Λ0 * s) ^ 2 := by
        field_simp [hb_sq_ne, hden_pos.ne']
        exact div_self hopen.ne'
      have h2 : (2 * (1 - η) * (-Λ0) * c_val) * ((1 + η) * c_val / (2 * (-Λ0))) =
          (1 - η) * (1 + η) * c_val ^ 2 := by
        field_simp [hnegΛ0.ne']
      have hpoly : (2 * (1 - η) * (-Λ0) * c_val) *
          (s + ‖b_vec‖ ^ 2 / (2 * (1 - η) * (-Λ0) * c_val) *
            ((c_val + Λ0 * s) ^ 2 / ‖b_vec‖ ^ 2) - (1 + η) * c_val / (2 * (-Λ0))) =
          (Λ0 * s + η * c_val) ^ 2 := by
        calc (2 * (1 - η) * (-Λ0) * c_val) *
              (s + ‖b_vec‖ ^ 2 / (2 * (1 - η) * (-Λ0) * c_val) *
                ((c_val + Λ0 * s) ^ 2 / ‖b_vec‖ ^ 2) - (1 + η) * c_val / (2 * (-Λ0)))
            = (2 * (1 - η) * (-Λ0) * c_val) * s +
                (2 * (1 - η) * (-Λ0) * c_val) *
                  (‖b_vec‖ ^ 2 / (2 * (1 - η) * (-Λ0) * c_val) *
                    ((c_val + Λ0 * s) ^ 2 / ‖b_vec‖ ^ 2)) -
                (2 * (1 - η) * (-Λ0) * c_val) * ((1 + η) * c_val / (2 * (-Λ0))) := by ring
          _ = (2 * (1 - η) * (-Λ0) * c_val) * s + (c_val + Λ0 * s) ^ 2 -
                (1 - η) * (1 + η) * c_val ^ 2 := by rw [h1, h2]
          _ = (Λ0 * s + η * c_val) ^ 2 := by ring
      have hprod_nn : 0 ≤ (2 * (1 - η) * (-Λ0) * c_val) *
          (s + ‖b_vec‖ ^ 2 / (2 * (1 - η) * (-Λ0) * c_val) *
            ((c_val + Λ0 * s) ^ 2 / ‖b_vec‖ ^ 2) - (1 + η) * c_val / (2 * (-Λ0))) := by
        rw [hpoly]; exact sq_nonneg _
      have hdiff_nn := nonneg_of_mul_nonneg_right hprod_nn hden_pos
      linarith
    linarith

/-! ## 4. Erratum Counterexample for Repeated Minimum Eigenvalue -/

/-- Planar equilateral triangle positions $r_0 = (0, 0)$, $r_1 = (1, 0)$,
$r_2 = (1/2, \sqrt{3}/2)$ for the three-spacecraft repeated-eigenvalue counterexample. -/
@[expose] noncomputable def erratumEquilateralPos : Fin 3 → SpaceVec 2 :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]]

/-- Explicit relative error state $\Xi = \mathrm{Col}(\xi, \nu) \in \mathbb{R}^8$ for the
planar equilateral triangle formation yielding $\lfloor L_{g_C} V \rceil =
\begin{bmatrix} 0 & 1 & 1 \\ 1 & 0 & 1 \\ 1 & 1 & 0 \end{bmatrix}$. -/
@[expose] noncomputable def erratumCounterexampleState : StateVec 3 2 :=
  let ξ := relativeCoords erratumEquilateralPos
  let ν : RelVec 3 2 := WithLp.toLp 2 fun r : RelIdx 3 2 ↦
    if r.1 = 0 then
      (7 / 6 : ℝ) * erratumEquilateralPos 1 r.2 - (5 / 6 : ℝ) * erratumEquilateralPos 2 r.2
    else
      (7 / 6 : ℝ) * erratumEquilateralPos 2 r.2 - (5 / 6 : ℝ) * erratumEquilateralPos 1 r.2
  stateStack ξ ν

private lemma lmiWitnessQ_3_2_inv :
    (lmiWitnessQ 3 2 1 1)⁻¹ = blockSymmMat 3 2 (3 / 5) (1 / 5) (2 / 5) := by
  refine Matrix.inv_eq_right_inv ?_
  ext (r | r) (s | s) <;>
    simp only [lmiWitnessQ_def, blockSymmMat_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    by_cases hrs : r = s <;> simp [hrs] <;> ring

private lemma erratumEquilateralPos_dist (i j : Fin 3) (hij : i ≠ j) :
    ‖erratumEquilateralPos i - erratumEquilateralPos j‖ = 1 := by
  have hsq : ‖erratumEquilateralPos i - erratumEquilateralPos j‖ ^ 2 = 1 := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      simp only [erratumEquilateralPos, PiLp.sub_apply, Fin.isValue, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, sq]
      nlinarith [h3]
  have hnn : 0 ≤ ‖erratumEquilateralPos i - erratumEquilateralPos j‖ := norm_nonneg _
  nlinarith

private lemma erratum_coulombLieMat_eq :
    coulombLieMat (quadLyapunov (lmiWitnessQ 3 2 1 1)⁻¹) (fun _ : Fin 3 ↦ (1 : ℝ)) 1 0
      erratumCounterexampleState = ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] := by
  rw [lmiWitnessQ_3_2_inv]
  let V := quadLyapunov (blockSymmMat 3 2 (3 / 5) (1 / 5) (2 / 5))
  let Ξ := erratumCounterexampleState
  have hB : ∀ (idx : Fin 2) (c : Fin 2),
      lieDerivMat V (stateMatB 3 2) Ξ () (idx, c) =
        if idx = 0 then
          (4 / 3 : ℝ) * erratumEquilateralPos 1 c - (2 / 3 : ℝ) * erratumEquilateralPos 2 c
        else
          (4 / 3 : ℝ) * erratumEquilateralPos 2 c - (2 / 3 : ℝ) * erratumEquilateralPos 1 c := by
    intro idx c
    dsimp only [V, Ξ, erratumCounterexampleState]
    rw [lieDerivMat_stateMatB_blockSymmMat_apply]
    fin_cases idx <;> fin_cases c <;>
      (simp [relativeCoords_apply, erratumEquilateralPos, div_eq_mul_inv]; ring)
  ext i j
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp
  · have hsep : relSeparation (statePos Ξ + 0) i j =
        erratumEquilateralPos i - erratumEquilateralPos j := by
      simp [Ξ, erratumCounterexampleState]
    have hkern : coulombKernel (relSeparation (statePos Ξ + 0) i j) =
        erratumEquilateralPos i - erratumEquilateralPos j := by
      rw [hsep]; ext c; simp [coulombKernel_apply, erratumEquilateralPos_dist i j hij]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [coulombLieMat_apply_lieDerivB, Fin.sum_univ_two, hkern]
    dsimp only [V, Ξ]
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_two,
        ↓reduceDIte, one_ne_zero, two_ne_zero, inv_one, Nat.add_one_sub_one, Nat.sub_self,
        PiLp.sub_apply]
      rw [hB, hB, hB, hB]
      simp only [erratumEquilateralPos, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, ↓reduceIte, one_ne_zero]
      nlinarith [h3]

/-- Explicit counterexample to the Section IV.A uniqueness deduction:
in a planar three-spacecraft equilateral formation with `m = (1, 1, 1)`, $\kappa_c = 1$,
$\varepsilon = 1$, and quadratic CLF $V(\Xi) = \Xi^\top Q_{1, 1}^{-1} \Xi$, the open-loop decay
residual $L_f V + \varepsilon V = 16 / 3 > 0$ is strictly positive while
$\lfloor L_{g_C} V \rceil$ has repeated minimum eigenvalue $\Lambda_{11} = \Lambda_{22} = -1 < 2 =
\Lambda_{33}$, so $(I + \mu \Lambda) \tilde{q}^\star = 0$ with $\mu = -1 / \Lambda_{11} = 1$
admits nonzero second coordinate $\tilde{q}_2^\star = 1 \ne 0$. -/
theorem erratum_repeated_min_eig_counterexample :
    let m : Fin 3 → ℝ := fun _ ↦ 1
    let κ_c : ℝ := 1
    let ξ_des : RelVec 3 2 := 0
    let ε : ℝ := 1
    let V := quadLyapunov (lmiWitnessQ 3 2 1 1)⁻¹
    let Ξ := erratumCounterexampleState
    let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
    let Λ := orderedEigenvalues hM
    let μ := -(Λ ⟨0, by decide⟩)⁻¹
    let q_tilde : ChargeVec 3 := WithLp.toLp 2 ![0, 1, 0]
    IsControlLyapunovFunction 3 2 ε V ∧
      0 < lieDerivVec V (driftField 3 2) Ξ + ε * V Ξ ∧
      (Λ ⟨0, by decide⟩ = -1 ∧ Λ ⟨1, by decide⟩ = -1 ∧ Λ ⟨2, by decide⟩ = 2) ∧
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) + μ • Matrix.diagonal Λ) *ᵥ q_tilde.ofLp = 0 ∧
        q_tilde ⟨1, by decide⟩ ≠ 0) := by
  let m : Fin 3 → ℝ := fun _ ↦ 1
  let κ_c : ℝ := 1
  let ξ_des : RelVec 3 2 := 0
  let ε : ℝ := 1
  let V := quadLyapunov (lmiWitnessQ 3 2 1 1)⁻¹
  let Ξ := erratumCounterexampleState
  let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
  let Λ := orderedEigenvalues hM
  let μ := -(Λ ⟨0, by decide⟩)⁻¹
  let q_tilde : ChargeVec 3 := WithLp.toLp 2 ![0, 1, 0]
  have hCLF : IsControlLyapunovFunction 3 2 ε V :=
    (isControlLyapunovFunction_quadLyapunov_inv zero_lt_one zero_lt_one
      (exists_isClfLmiSolution 3 2 zero_lt_one zero_lt_one)).2.2.2
  have hopen : 0 < lieDerivVec V (driftField 3 2) Ξ + ε * V Ξ := by
    have hval : lieDerivVec V (driftField 3 2) Ξ + ε * V Ξ = 16 / 3 := by
      dsimp only [V, Ξ, ε, erratumCounterexampleState]
      rw [lmiWitnessQ_3_2_inv, lieDerivVec_driftField_blockSymmMat, quadLyapunov_blockSymmMat]
      simp [EuclideanSpace.real_norm_sq_eq, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, relativeCoords_apply, erratumEquilateralPos]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    linarith
  let M0 : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]
  have hMeq : coulombLieMat V m κ_c ξ_des Ξ = M0 := erratum_coulombLieMat_eq
  let R := orderedEigenvectorMat hM
  let D := Matrix.diagonal Λ
  have hR_orth : Rᵀ * R = 1 := orderedEigenvectorMat_transpose_mul hM
  have hspec : coulombLieMat V m κ_c ξ_des Ξ = R * D * Rᵀ := orderedSpectral_eq hM
  have hs1 : Λ 0 + Λ 1 + Λ 2 = 0 := by
    have htr := sum_orderedEigenvalues_coulombLieMat_eq_zero V m κ_c ξ_des Ξ
    simpa [Λ, hM, Fin.sum_univ_three] using htr
  have hs2 : Λ 0 ^ 2 + Λ 1 ^ 2 + Λ 2 ^ 2 = 6 := by
    have hM2 : coulombLieMat V m κ_c ξ_des Ξ * coulombLieMat V m κ_c ξ_des Ξ =
        R * (D * D) * Rᵀ := by
      calc coulombLieMat V m κ_c ξ_des Ξ * coulombLieMat V m κ_c ξ_des Ξ
          = (R * D * Rᵀ) * (R * D * Rᵀ) := by rw [← hspec]
        _ = R * D * (Rᵀ * R) * D * Rᵀ := by simp only [Matrix.mul_assoc]
        _ = R * (D * D) * Rᵀ := by rw [hR_orth]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have htr2 : (D * D).trace = (coulombLieMat V m κ_c ξ_des Ξ *
        coulombLieMat V m κ_c ξ_des Ξ).trace := by
      rw [hM2, Matrix.trace_mul_comm (R * (D * D)) Rᵀ, ← Matrix.mul_assoc, hR_orth, Matrix.one_mul]
    rw [hMeq] at htr2
    have hM0_2 : (M0 * M0).trace = 6 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
      simp [M0]
      norm_num
    have hD2 : (D * D).trace = Λ 0 ^ 2 + Λ 1 ^ 2 + Λ 2 ^ 2 := by
      simp [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, sq]
    linarith
  have hs3 : Λ 0 ^ 3 + Λ 1 ^ 3 + Λ 2 ^ 3 = 6 := by
    have hM3 : coulombLieMat V m κ_c ξ_des Ξ * coulombLieMat V m κ_c ξ_des Ξ *
        coulombLieMat V m κ_c ξ_des Ξ = R * (D * D * D) * Rᵀ := by
      calc coulombLieMat V m κ_c ξ_des Ξ * coulombLieMat V m κ_c ξ_des Ξ *
              coulombLieMat V m κ_c ξ_des Ξ
          = (R * D * Rᵀ) * (R * D * Rᵀ) * (R * D * Rᵀ) := by rw [← hspec]
        _ = R * D * (Rᵀ * R) * D * (Rᵀ * R) * D * Rᵀ := by simp only [Matrix.mul_assoc]
        _ = R * (D * D * D) * Rᵀ := by rw [hR_orth]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have htr3 : (D * D * D).trace = (coulombLieMat V m κ_c ξ_des Ξ *
        coulombLieMat V m κ_c ξ_des Ξ * coulombLieMat V m κ_c ξ_des Ξ).trace := by
      rw [hM3, Matrix.trace_mul_comm (R * (D * D * D)) Rᵀ, ← Matrix.mul_assoc, hR_orth,
        Matrix.one_mul]
    rw [hMeq] at htr3
    have hM0_3 : (M0 * M0 * M0).trace = 6 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
      simp [M0]
      norm_num
    have hD3 : (D * D * D).trace = Λ 0 ^ 3 + Λ 1 ^ 3 + Λ 2 ^ 3 := by
      simp [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    linarith
  have hsym2 : Λ 0 * Λ 1 + Λ 1 * Λ 2 + Λ 2 * Λ 0 = -3 := by
    nlinarith [sq (Λ 0 + Λ 1 + Λ 2)]
  have hsym3 : Λ 0 * Λ 1 * Λ 2 = 2 := by
    have hid : Λ 0 ^ 3 + Λ 1 ^ 3 + Λ 2 ^ 3 - 3 * Λ 0 * Λ 1 * Λ 2 =
        (Λ 0 + Λ 1 + Λ 2) *
          (Λ 0 ^ 2 + Λ 1 ^ 2 + Λ 2 ^ 2 - Λ 0 * Λ 1 - Λ 1 * Λ 2 - Λ 2 * Λ 0) := by ring
    rw [hs1, hs3] at hid; linarith
  have hvieta : ∀ x : ℝ, (x + 1) ^ 2 * (x - 2) = 0 → x = -1 ∨ x = 2 := by
    intro x hx
    rcases mul_eq_zero.mp hx with hsq | hsub
    · exact Or.inl (by linarith [sq_eq_zero_iff.mp hsq])
    · exact Or.inr (by linarith)
  have hroot : ∀ x : ℝ, (x - Λ 0) * (x - Λ 1) * (x - Λ 2) = 0 → x = -1 ∨ x = 2 := by
    intro x hx
    apply hvieta
    have hid : (x + 1) ^ 2 * (x - 2) = (x - Λ 0) * (x - Λ 1) * (x - Λ 2) +
        x ^ 2 * (Λ 0 + Λ 1 + Λ 2) - x * (Λ 0 * Λ 1 + Λ 1 * Λ 2 + Λ 2 * Λ 0 + 3) +
        (Λ 0 * Λ 1 * Λ 2 - 2) := by ring
    rw [hx, hs1, hsym2, hsym3] at hid; linarith
  have hc0 := hroot (Λ 0) (by simp)
  have hc1 := hroot (Λ 1) (by simp)
  have hc2 := hroot (Λ 2) (by simp)
  have hmono := monotone_orderedEigenvalues hM
  have h01 : Λ 0 ≤ Λ 1 := hmono (by decide)
  have h12 : Λ 1 ≤ Λ 2 := hmono (by decide)
  have heigs : Λ ⟨0, by decide⟩ = -1 ∧ Λ ⟨1, by decide⟩ = -1 ∧ Λ ⟨2, by decide⟩ = 2 := by
    rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;>
      first | exact ⟨h0, h1, h2⟩ | linarith
  have h0_eq : orderedEigenvalues hM ⟨0, by decide⟩ = -1 := heigs.1
  have h1_eq : orderedEigenvalues hM 1 = -1 := heigs.2.1
  refine ⟨hCLF, hopen, heigs, ?_, ?_⟩
  · dsimp only [q_tilde, μ]
    rw [h0_eq]
    ext i
    fin_cases i <;>
      simp [h1_eq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal]
  · dsimp only [q_tilde]; simp

end Papers.arxiv_2502_10564
