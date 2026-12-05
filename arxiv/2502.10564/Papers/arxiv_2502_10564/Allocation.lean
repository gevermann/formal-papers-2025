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

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2502_10564.Defs
public import Papers.arxiv_2502_10564.CLF

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CLF-Based Hybrid Coulomb--Thruster Control Allocation Algorithm

Thrust minimum-norm quadratic program, feasibility via over-actuation (Proposition 1), ordered
real orthogonal eigendecomposition of symmetric matrices, zero-trace Coulomb Lie matrix
spectral properties, unclamped and norm-clamped charge allocation with global quadratic-form
optimality, Algorithm 1 closed-loop CLF exponential decay and continuous-time exponential
stabilization, and topological obstruction to continuous symmetric eigenvector selection under
standard Lean axioms for Adam M. Tahir, *Efficient Stabilization of Hybrid Coulomb Spacecraft
Formations using Control Lyapunov Functions* (`arXiv:2502.10564v1`).

## Main declarations

- **Thrust quadratic program and Proposition 1**: `IsThrustQpFeasible`, `thrustQp_feasible`,
  `thrustQpMinimizer`, `thrustQpMinimizer_feasible`, `thrustQpMinimizer_norm_le`,
  `thrustQpMinimizer_unique`.
- **Ordered orthogonal eigendecomposition**: `orderedEigenvalues`, `orderedEigenvectorMat`,
  `monotone_orderedEigenvalues`, `orderedEigenvectorMat_mul_transpose`,
  `orderedEigenvectorMat_transpose_mul`, `orderedSpectral_eq`, `sum_orderedEigenvalues_eq_trace`,
  `quad_eq_sum_orderedEigenvalues`, `sum_orderedEigenvalues_coulombLieMat_eq_zero`,
  `coulombLieMat_minEig_lt_zero_iff`.
- **Charge allocation and best-approximation theorem**: `unclampedChargeAllocation`,
  `clampedChargeAllocation`, `unclampedChargeAllocation_satisfies_qstar`,
  `clampedChargeAllocation_norm_le`, `clampedChargeAllocation_quad_nonpos`,
  `clampedChargeAllocation_best_approx`.
- **Algorithm 1, exponential stabilization, and eigenvector discontinuity**: `algorithm1Charge`,
  `algorithm1Thrust`, `algorithm1`, `algorithm1_clf_decay_rate`,
  `algorithm1_continuous_time_exp_stabilization`, `not_continuous_symmetric_eigenvector`.

## Source correspondence

- Section III.A (`\label{e:QP}`, Proposition 1): Thrust quadratic program feasibility,
  closed-form minimum-norm solution, and uniqueness.
- Section III.B: Ordered eigendecomposition of $\lfloor L_{g_C} V \rceil$,
  zero-trace minimum-eigenvalue criterion, and clamped charge best-approximation property.
- Section III.C (`\label{s:summary}`, Algorithm 1): Control allocation summary, closed-loop CLF
  decay $\dot{V} \le -\varepsilon V$, continuous-time exponential stabilization, and
  non-existence of continuous symmetric unit eigenvector fields.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_10564

open scoped BigOperators Matrix

/-! ## 1. Thrust Quadratic Program and Proposition 1 -/

/-- Feasibility predicate for the thrust quadratic program
$L_f V + L_{g_C} V\,\mathrm{vec}(q^\star {q^\star}^\top) + L_{g_T} V\,T + \varepsilon V \le 0$. -/
@[expose] def IsThrustQpFeasible (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε : ℝ) (Ξ : StateVec N d) (q_star : ChargeVec N)
    (T : ThrustVec N d) : Prop :=
  lieDerivVec V (driftField N d) Ξ +
    (lieDerivMat V (stateGC m κ_c ξ_des (statePos Ξ)) Ξ *ᵥ (vecMat (outerProd q_star)).ofLp) () +
    (lieDerivMat V (stateGT m) Ξ *ᵥ T.ofLp) () + ε * V Ξ ≤ 0

/-- Definitional expansion of `IsThrustQpFeasible`. -/
theorem isThrustQpFeasible_def (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε : ℝ) (Ξ : StateVec N d) (q_star : ChargeVec N)
    (T : ThrustVec N d) :
    IsThrustQpFeasible N d V m κ_c ξ_des ε Ξ q_star T =
      (lieDerivVec V (driftField N d) Ξ +
        (lieDerivMat V (stateGC m κ_c ξ_des (statePos Ξ)) Ξ *ᵥ
          (vecMat (outerProd q_star)).ofLp) () +
        (lieDerivMat V (stateGT m) Ξ *ᵥ T.ofLp) () + ε * V Ξ ≤ 0) := rfl

/-- Logical equivalence unfolding `IsThrustQpFeasible`. -/
@[simp, grind =] theorem isThrustQpFeasible_iff {N d : ℕ} {V : StateVec N d → ℝ}
    {m : Fin N → ℝ} {κ_c : ℝ} {ξ_des : RelVec N d} {ε : ℝ} {Ξ : StateVec N d}
    {q_star : ChargeVec N} {T : ThrustVec N d} :
    IsThrustQpFeasible N d V m κ_c ξ_des ε Ξ q_star T ↔
      lieDerivVec V (driftField N d) Ξ +
        (lieDerivMat V (stateGC m κ_c ξ_des (statePos Ξ)) Ξ *ᵥ
          (vecMat (outerProd q_star)).ofLp) () +
        (lieDerivMat V (stateGT m) Ξ *ᵥ T.ofLp) () + ε * V Ξ ≤ 0 := Iff.rfl

/-- Quadratic-form characterization of thrust QP feasibility via `coulombLieMat` and `b_vec`. -/
theorem isThrustQpFeasible_iff_quad {N d : ℕ} {V : StateVec N d → ℝ} {m : Fin N → ℝ} {κ_c : ℝ}
    {ξ_des : RelVec N d} {ε : ℝ} {Ξ : StateVec N d} {q_star : ChargeVec N}
    {T : ThrustVec N d} :
    IsThrustQpFeasible N d V m κ_c ξ_des ε Ξ q_star T ↔
      (lieDerivVec V (driftField N d) Ξ +
        dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) + ε * V Ξ) +
        dotProduct (WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p : ThrustVec N d).ofLp
          T.ofLp ≤ 0 := by
  rw [isThrustQpFeasible_iff, lieDeriv_stateGC_eq_coulombLieMat_quad]
  have hb : (lieDerivMat V (stateGT m) Ξ *ᵥ T.ofLp) () =
      dotProduct (WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p : ThrustVec N d).ofLp
        T.ofLp := by
    simp [Matrix.mulVec, dotProduct]
  rw [hb]; constructor <;> intro h <;> linarith

/-- Proposition 1: for any CLF `V` and positive spacecraft masses, the thrust quadratic program is
feasible for every error state `Ξ` and every charge vector `q_star`. -/
theorem thrustQp_feasible {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ}
    (hV : IsControlLyapunovFunction N d ε V) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (κ_c : ℝ) (ξ_des : RelVec N d) (Ξ : StateVec N d) (q_star : ChargeVec N) :
    ∃ T_star : ThrustVec N d, IsThrustQpFeasible N d V m κ_c ξ_des ε Ξ q_star T_star := by
  obtain ⟨u_star, hu⟩ := hV.exists_virtual_control Ξ
  obtain ⟨T_star, hT⟩ :=
    exists_thrust_of_desired_accel hm κ_c u_star (statePos Ξ + ξ_des) q_star
  refine ⟨T_star, ?_⟩
  rw [isThrustQpFeasible_iff]
  have hsplit := lieDerivB_tildeGC_add_tildeGT V m κ_c ξ_des Ξ
    (vecMat (outerProd q_star)).ofLp T_star.ofLp
  have hu_eq : (lieDerivMat V (stateMatB N d) Ξ *ᵥ u_star.ofLp) () =
      (lieDerivMat V (stateGC m κ_c ξ_des (statePos Ξ)) Ξ *ᵥ (vecMat (outerProd q_star)).ofLp) () +
        (lieDerivMat V (stateGT m) Ξ *ᵥ T_star.ofLp) () := by
    conv_lhs => rw [hT]
    exact hsplit
  linarith

/-- Closed-form minimum-norm solution $T^\star$ of the thrust quadratic program. -/
@[expose] noncomputable def thrustQpMinimizer (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (ε : ℝ) (Ξ : StateVec N d) (q_star : ChargeVec N) :
    ThrustVec N d :=
  let c := lieDerivVec V (driftField N d) Ξ +
    dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) + ε * V Ξ
  let b_vec : ThrustVec N d := WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p
  if c ≤ 0 then 0 else (-(c / ‖b_vec‖ ^ 2)) • b_vec

/-- Definitional expansion of `thrustQpMinimizer`. -/
theorem thrustQpMinimizer_def (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε : ℝ) (Ξ : StateVec N d) (q_star : ChargeVec N) :
    thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star =
      let c := lieDerivVec V (driftField N d) Ξ +
        dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) + ε * V Ξ
      let b_vec : ThrustVec N d := WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p
      if c ≤ 0 then 0 else (-(c / ‖b_vec‖ ^ 2)) • b_vec := rfl

private lemma thrustQpMinimizer_sq_bound {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (ε : ℝ) (Ξ : StateVec N d) (q_star : ChargeVec N)
    {T : ThrustVec N d} (hT : IsThrustQpFeasible N d V m κ_c ξ_des ε Ξ q_star T) :
    let T_star := thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star
    ‖T - T_star‖ ^ 2 + ‖T_star‖ ^ 2 ≤ ‖T‖ ^ 2 := by
  let c := lieDerivVec V (driftField N d) Ξ +
    dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) + ε * V Ξ
  let b_vec : ThrustVec N d := WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p
  have hfeas : c + dotProduct b_vec.ofLp T.ofLp ≤ 0 := isThrustQpFeasible_iff_quad.mp hT
  by_cases hc : c ≤ 0
  · have hTs : thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star = 0 := by
      simp [thrustQpMinimizer_def, c, hc]
    simp [hTs]
  · have hcpos : 0 < c := lt_of_not_ge hc
    have hbne : b_vec ≠ 0 := by
      intro hb0; rw [hb0, WithLp.ofLp_zero, zero_dotProduct, add_zero] at hfeas; linarith
    have hbnorm : 0 < ‖b_vec‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hbne)
    let α : ℝ := -(c / ‖b_vec‖ ^ 2)
    have hα_nonpos : α ≤ 0 := by
      have : 0 ≤ c / ‖b_vec‖ ^ 2 := div_nonneg hcpos.le hbnorm.le
      linarith
    have hTs : thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star = α • b_vec := by
      simp [thrustQpMinimizer_def, c, b_vec, α, hc]
    dsimp only; rw [hTs]
    have hTs_sq : ‖α • b_vec‖ ^ 2 = α * (-c) := by
      rw [← dotProduct_ofLp_self]
      have hsmul : (α • b_vec).ofLp = α • b_vec.ofLp := rfl
      rw [hsmul, smul_dotProduct, dotProduct_smul, dotProduct_ofLp_self]
      dsimp only [α]
      have hne : ‖b_vec‖ ^ 2 ≠ 0 := hbnorm.ne'
      calc -(c / ‖b_vec‖ ^ 2) * (-(c / ‖b_vec‖ ^ 2) * ‖b_vec‖ ^ 2)
          = (c / ‖b_vec‖ ^ 2) * ((c / ‖b_vec‖ ^ 2) * ‖b_vec‖ ^ 2) := by ring
        _ = (c / ‖b_vec‖ ^ 2) * c := by rw [div_mul_cancel₀ _ hne]
        _ = -(c / ‖b_vec‖ ^ 2) * (-c) := by ring
    have hcross : α * (-c) ≤ dotProduct (α • b_vec).ofLp T.ofLp := by
      have hsmul : (α • b_vec).ofLp = α • b_vec.ofLp := rfl
      rw [hsmul, smul_dotProduct, smul_eq_mul]
      exact mul_le_mul_of_nonpos_left (by linarith) hα_nonpos
    have hdiff_sq : ‖T - α • b_vec‖ ^ 2 =
        ‖T‖ ^ 2 - 2 * dotProduct (α • b_vec).ofLp T.ofLp + ‖α • b_vec‖ ^ 2 := by
      rw [← dotProduct_ofLp_self (T - α • b_vec), ← dotProduct_ofLp_self T,
        ← dotProduct_ofLp_self (α • b_vec)]
      have hsub : (T - α • b_vec).ofLp = T.ofLp - (α • b_vec).ofLp := rfl
      rw [hsub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_comm T.ofLp (α • b_vec).ofLp]
      ring
    linarith

/-- Under CLF feasibility assumptions, `thrustQpMinimizer` is feasible for the thrust QP. -/
theorem thrustQpMinimizer_feasible {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ}
    (hV : IsControlLyapunovFunction N d ε V) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (κ_c : ℝ) (ξ_des : RelVec N d) (Ξ : StateVec N d) (q_star : ChargeVec N) :
    IsThrustQpFeasible N d V m κ_c ξ_des ε Ξ q_star
      (thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star) := by
  let c := lieDerivVec V (driftField N d) Ξ +
    dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) + ε * V Ξ
  let b_vec : ThrustVec N d := WithLp.toLp 2 fun p ↦ lieDerivMat V (stateGT m) Ξ () p
  rw [isThrustQpFeasible_iff_quad]
  by_cases hc : c ≤ 0
  · have hTs : thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star = 0 := by
      simp [thrustQpMinimizer_def, c, hc]
    rw [hTs]; simpa [c] using hc
  · have hcpos : 0 < c := lt_of_not_ge hc
    obtain ⟨T₀, hT₀⟩ := thrustQp_feasible hV hm κ_c ξ_des Ξ q_star
    have hfeas₀ : c + dotProduct b_vec.ofLp T₀.ofLp ≤ 0 := isThrustQpFeasible_iff_quad.mp hT₀
    have hbne : b_vec ≠ 0 := by
      intro hb0; rw [hb0, WithLp.ofLp_zero, zero_dotProduct, add_zero] at hfeas₀; linarith
    have hbnorm : 0 < ‖b_vec‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hbne)
    have hTs : thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star = (-(c / ‖b_vec‖ ^ 2)) • b_vec := by
      simp [thrustQpMinimizer_def, c, b_vec, hc]
    rw [hTs]
    have hsmul : ((-(c / ‖b_vec‖ ^ 2)) • b_vec).ofLp = (-(c / ‖b_vec‖ ^ 2)) • b_vec.ofLp := rfl
    change c + dotProduct b_vec.ofLp ((-(c / ‖b_vec‖ ^ 2)) • b_vec).ofLp ≤ 0
    rw [hsmul, dotProduct_smul, dotProduct_ofLp_self, smul_eq_mul]
    have hcancel : c + -(c / ‖b_vec‖ ^ 2) * ‖b_vec‖ ^ 2 = 0 := by
      field_simp [hbnorm.ne']; ring
    linarith

/-- Minimum-norm optimality: `thrustQpMinimizer` has norm `≤ ‖T‖` for every QP-feasible `T`. -/
theorem thrustQpMinimizer_norm_le {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε : ℝ) (Ξ : StateVec N d) (q_star : ChargeVec N)
    {T : ThrustVec N d} (hT : IsThrustQpFeasible N d V m κ_c ξ_des ε Ξ q_star T) :
    ‖thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star‖ ≤ ‖T‖ := by
  have hsq := thrustQpMinimizer_sq_bound V m κ_c ξ_des ε Ξ q_star hT
  dsimp only at hsq
  have hnn : 0 ≤ ‖T - thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star‖ ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star), norm_nonneg T]

/-- Uniqueness of the thrust QP minimizer: any feasible `T` with `‖T‖ ≤ ‖thrustQpMinimizer ...‖`
equals `thrustQpMinimizer ...`. -/
theorem thrustQpMinimizer_unique {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε : ℝ) (Ξ : StateVec N d) (q_star : ChargeVec N)
    {T : ThrustVec N d} (hT : IsThrustQpFeasible N d V m κ_c ξ_des ε Ξ q_star T)
    (hnorm : ‖T‖ ≤ ‖thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star‖) :
    T = thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star := by
  have hsq := thrustQpMinimizer_sq_bound V m κ_c ξ_des ε Ξ q_star hT
  dsimp only at hsq
  have hle : ‖T‖ ^ 2 ≤ ‖thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg T) hnorm 2
  have hzero_sq : ‖T - thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star‖ ^ 2 ≤ 0 := by linarith
  have hzero : ‖T - thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (T - thrustQpMinimizer N d V m κ_c ξ_des ε Ξ q_star)])
      (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-! ## 2. Ordered Real Orthogonal Eigendecomposition and Zero-Trace Spectral Property -/

/-- Non-decreasingly ordered eigenvalues $\Lambda_{11} \le \dots \le
\Lambda_{\mathcal{N}\mathcal{N}}$ of a real symmetric matrix. -/
@[expose] noncomputable def orderedEigenvalues {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) : Fin N → ℝ :=
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  fun i ↦ hH.eigenvalues (Tuple.sort hH.eigenvalues i)

/-- Definitional expansion of `orderedEigenvalues`. -/
theorem orderedEigenvalues_def {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    orderedEigenvalues hM =
      let hH := Matrix.isHermitian_iff_isSymm.mpr hM
      fun i ↦ hH.eigenvalues (Tuple.sort hH.eigenvalues i) := rfl

/-- Orthogonal eigenvector matrix $R$ whose columns correspond to `orderedEigenvalues hM`. -/
@[expose] noncomputable def orderedEigenvectorMat {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) : Matrix (Fin N) (Fin N) ℝ :=
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ).submatrix id (Tuple.sort hH.eigenvalues)

/-- Definitional expansion of `orderedEigenvectorMat`. -/
theorem orderedEigenvectorMat_def {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    orderedEigenvectorMat hM =
      let hH := Matrix.isHermitian_iff_isSymm.mpr hM
      (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ).submatrix id
        (Tuple.sort hH.eigenvalues) := rfl

/-- `orderedEigenvalues hM` is monotone non-decreasing on `Fin N`. -/
theorem monotone_orderedEigenvalues {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    Monotone (orderedEigenvalues hM) :=
  Tuple.monotone_sort (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues

/-- Right orthogonality $R R^\top = I$ of `orderedEigenvectorMat hM`. -/
theorem orderedEigenvectorMat_mul_transpose {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) :
    orderedEigenvectorMat hM * (orderedEigenvectorMat hM)ᵀ = 1 := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  let U : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let σ := Tuple.sort hH.eigenvalues
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  ext i j
  change ∑ k : Fin N, U i (σ k) * U j (σ k) = (1 : Matrix (Fin N) (Fin N) ℝ) i j
  rw [Equiv.sum_comp σ (fun k ↦ U i k * U j k)]
  simpa [Matrix.mul_apply] using congrFun (congrFun hUU i) j

/-- Left orthogonality $R^\top R = I$ of `orderedEigenvectorMat hM`. -/
theorem orderedEigenvectorMat_transpose_mul {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) :
    (orderedEigenvectorMat hM)ᵀ * orderedEigenvectorMat hM = 1 := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  let U : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let σ := Tuple.sort hH.eigenvalues
  have hUU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  ext i j
  change ∑ k : Fin N, U k (σ i) * U k (σ j) = (1 : Matrix (Fin N) (Fin N) ℝ) i j
  have hentry : ∑ k : Fin N, U k (σ i) * U k (σ j) = (1 : Matrix (Fin N) (Fin N) ℝ) (σ i) (σ j) :=
    by simpa [Matrix.mul_apply] using congrFun (congrFun hUU (σ i)) (σ j)
  rw [hentry]; simp [Matrix.one_apply, σ.injective.eq_iff]

/-- Ordered real orthogonal spectral decomposition $M = R \Lambda R^\top$. -/
theorem orderedSpectral_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    M = orderedEigenvectorMat hM * Matrix.diagonal (orderedEigenvalues hM) *
      (orderedEigenvectorMat hM)ᵀ := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  let U : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let σ := Tuple.sort hH.eigenvalues
  have hUstar : star U = Uᵀ := rfl
  have hspec : M = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, hUstar] using hH.spectral_theorem
  ext i j
  have h1 : (orderedEigenvectorMat hM * Matrix.diagonal (orderedEigenvalues hM) *
      (orderedEigenvectorMat hM)ᵀ) i j =
      ∑ k : Fin N, U i (σ k) * hH.eigenvalues (σ k) * U j (σ k) := by
    simp [orderedEigenvectorMat_def, orderedEigenvalues_def, U, σ, Matrix.mul_apply,
      Matrix.diagonal_apply]
  rw [h1, Equiv.sum_comp σ (fun k ↦ U i k * hH.eigenvalues k * U j k)]
  have h2 : (U * Matrix.diagonal hH.eigenvalues * Uᵀ) i j =
      ∑ k : Fin N, U i k * hH.eigenvalues k * U j k := by
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [← h2]; exact congrFun (congrFun hspec i) j

/-- The sum of `orderedEigenvalues hM` equals `M.trace`. -/
theorem sum_orderedEigenvalues_eq_trace {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    ∑ i : Fin N, orderedEigenvalues hM i = M.trace := by
  let R := orderedEigenvectorMat hM
  let Λ := orderedEigenvalues hM
  have htr : M.trace = (Matrix.diagonal Λ).trace := by
    calc M.trace = (R * Matrix.diagonal Λ * Rᵀ).trace :=
          congrArg Matrix.trace (orderedSpectral_eq hM)
      _ = (Rᵀ * (R * Matrix.diagonal Λ)).trace := Matrix.trace_mul_comm _ _
      _ = ((Rᵀ * R) * Matrix.diagonal Λ).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal Λ).trace := by
          rw [orderedEigenvectorMat_transpose_mul hM, Matrix.one_mul]
  simpa [Matrix.trace] using htr.symm

/-- Spectral coordinate diagonalization $q^\top M q = \sum_{i=1}^{\mathcal{N}} \Lambda_{ii}
\tilde{q}_i^2$ for $\tilde{q} = R^\top q$. -/
theorem quad_eq_sum_orderedEigenvalues {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (q : ChargeVec N) :
    let q_tilde : ChargeVec N := WithLp.toLp 2 ((orderedEigenvectorMat hM)ᵀ *ᵥ q.ofLp)
    dotProduct q.ofLp (M *ᵥ q.ofLp) = ∑ i : Fin N, orderedEigenvalues hM i * (q_tilde i) ^ 2 := by
  let R := orderedEigenvectorMat hM
  let Λ := orderedEigenvalues hM
  let q_tilde : ChargeVec N := WithLp.toLp 2 (Rᵀ *ᵥ q.ofLp)
  have hq : q.ofLp ᵥ* R = q_tilde.ofLp := by simpa [q_tilde] using Matrix.vecMul_transpose Rᵀ q.ofLp
  dsimp only
  conv_lhs => rw [orderedSpectral_eq hM]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hq]
  change dotProduct q_tilde.ofLp (Matrix.diagonal Λ *ᵥ q_tilde.ofLp) = _
  simp only [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  rfl

/-- The ordered eigenvalues of $\lfloor L_{g_C} V \rceil$ sum to zero. -/
theorem sum_orderedEigenvalues_coulombLieMat_eq_zero {N d : ℕ} (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) (Ξ : StateVec N d) :
    ∑ i : Fin N, orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) i = 0 := by
  rw [sum_orderedEigenvalues_eq_trace, trace_coulombLieMat]

/-- For `0 < N`, the smallest eigenvalue $\Lambda_{11}$ of $\lfloor L_{g_C} V \rceil$ is strictly
negative if and only if $\lfloor L_{g_C} V \rceil \ne 0$. -/
theorem coulombLieMat_minEig_lt_zero_iff {N d : ℕ} (hN : 0 < N) (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) (Ξ : StateVec N d) :
    orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩ < 0 ↔
      coulombLieMat V m κ_c ξ_des Ξ ≠ 0 := by
  let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
  let Λ := orderedEigenvalues hM
  constructor
  · intro hlt hzero
    have h1 : (orderedEigenvectorMat hM)ᵀ * orderedEigenvectorMat hM = 1 :=
      orderedEigenvectorMat_transpose_mul hM
    have h2 : orderedEigenvectorMat hM * (orderedEigenvectorMat hM)ᵀ = 1 :=
      orderedEigenvectorMat_mul_transpose hM
    have hdiag : Matrix.diagonal Λ = 0 := by
      have hspec : 0 = orderedEigenvectorMat hM * Matrix.diagonal Λ *
          (orderedEigenvectorMat hM)ᵀ := hzero.symm.trans (orderedSpectral_eq hM)
      calc Matrix.diagonal Λ
          = 1 * Matrix.diagonal Λ * 1 := by simp
        _ = ((orderedEigenvectorMat hM)ᵀ * orderedEigenvectorMat hM) * Matrix.diagonal Λ *
              ((orderedEigenvectorMat hM)ᵀ * orderedEigenvectorMat hM) := by
            symm; rw [h1]
        _ = (orderedEigenvectorMat hM)ᵀ *
              (orderedEigenvectorMat hM * Matrix.diagonal Λ * (orderedEigenvectorMat hM)ᵀ) *
              orderedEigenvectorMat hM := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [← hspec]; simp
    have h0 : Λ ⟨0, hN⟩ = 0 := by
      simpa using congrFun (congrFun hdiag ⟨0, hN⟩) ⟨0, hN⟩
    linarith
  · intro hne
    by_contra hge; push Not at hge
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ Λ i := fun i _ ↦
      le_trans hge (monotone_orderedEigenvalues hM (Nat.zero_le i.1))
    have hall : ∀ i : Fin N, Λ i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
        (sum_orderedEigenvalues_coulombLieMat_eq_zero V m κ_c ξ_des Ξ) i (Finset.mem_univ i)
    have hdiag : Matrix.diagonal Λ = 0 := by ext i j; simp [Matrix.diagonal_apply, hall]
    apply hne
    rw [orderedSpectral_eq hM]
    change orderedEigenvectorMat hM * Matrix.diagonal Λ * (orderedEigenvectorMat hM)ᵀ = 0
    simp [hdiag]

/-! ## 3. Unclamped and Clamped Charge Allocation and Best-Approximation Theorem -/

/-- Unclamped charge allocation $q^\star = R [\tilde{q}_1^\star, 0, \dots, 0]^\top$ with
$\tilde{q}_1^\star = \sqrt{-\eta(L_f V + \varepsilon V) / \Lambda_{11}}$. -/
@[expose] noncomputable def unclampedChargeAllocation (N d : ℕ) (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) (ε η : ℝ) (Ξ : StateVec N d) :
    ChargeVec N :=
  let openLoop := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
  let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
  let Λ := orderedEigenvalues hM
  let R := orderedEigenvectorMat hM
  if _hopen : openLoop ≤ 0 then 0
  else if hN : N = 0 then 0
  else
    let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    if _hlam : 0 ≤ Λ i0 then 0
    else
      let q_tilde_0 := Real.sqrt (-η * openLoop / Λ i0)
      WithLp.toLp 2 (R *ᵥ Pi.single i0 q_tilde_0)

/-- When $L_f V + \varepsilon V > 0$, `0 < N`, and $\Lambda_{11} < 0$,
`unclampedChargeAllocation` equals $R [\sqrt{-\eta(L_f V + \varepsilon V)/\Lambda_{11}}, 0,
\dots, 0]^\top$. -/
theorem unclampedChargeAllocation_eq_of_pos {N d : ℕ} (hN : 0 < N) (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) (ε η : ℝ) (Ξ : StateVec N d)
    (hopen : 0 < lieDerivVec V (driftField N d) Ξ + ε * V Ξ)
    (hlam : orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩ < 0) :
    unclampedChargeAllocation N d V m κ_c ξ_des ε η Ξ =
      WithLp.toLp 2 (orderedEigenvectorMat (isSymm_coulombLieMat V m κ_c ξ_des Ξ) *ᵥ
        Pi.single ⟨0, hN⟩
          (Real.sqrt (-η * (lieDerivVec V (driftField N d) Ξ + ε * V Ξ) /
            orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩))) := by
  dsimp only [unclampedChargeAllocation]
  rw [dite_eq_right (not_le.mpr hopen), dite_eq_right (Nat.ne_of_gt hN),
    dite_eq_right (not_le.mpr hlam)]

/-- Norm-clamped charge allocation using $\tilde{q}_1^\star = \min\{q_{\max},
\sqrt{-\eta(L_f V + \varepsilon V) / \Lambda_{11}}\}$. -/
@[expose] noncomputable def clampedChargeAllocation (N d : ℕ) (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) (ε η q_max : ℝ) (Ξ : StateVec N d) :
    ChargeVec N :=
  let openLoop := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
  let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
  let Λ := orderedEigenvalues hM
  let R := orderedEigenvectorMat hM
  if _hopen : openLoop ≤ 0 then 0
  else if hN : N = 0 then 0
  else
    let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    if _hlam : 0 ≤ Λ i0 then 0
    else
      let q_tilde_0 := min q_max (Real.sqrt (-η * openLoop / Λ i0))
      WithLp.toLp 2 (R *ᵥ Pi.single i0 q_tilde_0)

/-- When $L_f V + \varepsilon V \le 0$, `clampedChargeAllocation` vanishes. -/
theorem clampedChargeAllocation_eq_zero_of_nonpos {N d : ℕ} (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) (ε η q_max : ℝ) (Ξ : StateVec N d)
    (hopen : lieDerivVec V (driftField N d) Ξ + ε * V Ξ ≤ 0) :
    clampedChargeAllocation N d V m κ_c ξ_des ε η q_max Ξ = 0 := by
  dsimp only [clampedChargeAllocation]
  rw [dite_eq_left hopen]

/-- When `0 < N` and $0 \le \Lambda_{11}$, `clampedChargeAllocation` vanishes. -/
theorem clampedChargeAllocation_eq_zero_of_minEig_nonneg {N d : ℕ} (hN : 0 < N)
    (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) (ε η q_max : ℝ)
    (Ξ : StateVec N d)
    (hlam : 0 ≤ orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩) :
    clampedChargeAllocation N d V m κ_c ξ_des ε η q_max Ξ = 0 := by
  dsimp only [clampedChargeAllocation]
  by_cases hopen : lieDerivVec V (driftField N d) Ξ + ε * V Ξ ≤ 0
  · rw [dite_eq_left hopen]
  · rw [dite_eq_right hopen, dite_eq_right (Nat.ne_of_gt hN), dite_eq_left hlam]

/-- When $L_f V + \varepsilon V > 0$, `0 < N`, and $\Lambda_{11} < 0$,
`clampedChargeAllocation` equals $R [\min\{q_{\max}, \sqrt{-\eta(L_f V + \varepsilon V) /
\Lambda_{11}}\}, 0, \dots, 0]^\top$. -/
theorem clampedChargeAllocation_eq_of_pos {N d : ℕ} (hN : 0 < N) (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) (ε η q_max : ℝ) (Ξ : StateVec N d)
    (hopen : 0 < lieDerivVec V (driftField N d) Ξ + ε * V Ξ)
    (hlam : orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩ < 0) :
    clampedChargeAllocation N d V m κ_c ξ_des ε η q_max Ξ =
      WithLp.toLp 2 (orderedEigenvectorMat (isSymm_coulombLieMat V m κ_c ξ_des Ξ) *ᵥ
        Pi.single ⟨0, hN⟩
          (min q_max (Real.sqrt (-η * (lieDerivVec V (driftField N d) Ξ + ε * V Ξ) /
            orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩)))) := by
  dsimp only [clampedChargeAllocation]
  rw [dite_eq_right (not_le.mpr hopen), dite_eq_right (Nat.ne_of_gt hN),
    dite_eq_right (not_le.mpr hlam)]

private lemma orthogonal_single_norm_sq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (i0 : Fin N) (α : ℝ) :
    ‖(WithLp.toLp 2 (orderedEigenvectorMat hM *ᵥ Pi.single i0 α) : ChargeVec N)‖ ^ 2 =
      α ^ 2 := by
  let R := orderedEigenvectorMat hM
  let v : Fin N → ℝ := Pi.single i0 α
  rw [← dotProduct_ofLp_self]
  change dotProduct (R *ᵥ v) (R *ᵥ v) = α ^ 2
  have hRv : R *ᵥ v = v ᵥ* Rᵀ := by
    ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  conv_lhs => arg 1; rw [hRv]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    orderedEigenvectorMat_transpose_mul hM, Matrix.vecMul_one]
  change ∑ i : Fin N, v i * v i = α ^ 2
  rw [Finset.sum_eq_single i0]
  · simp [v, sq]
  · intro i _ hi; simp [v, Pi.single_eq_of_ne hi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i0))

private lemma orthogonal_single_quad {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (i0 : Fin N) (α : ℝ) :
    let q : ChargeVec N := WithLp.toLp 2 (orderedEigenvectorMat hM *ᵥ Pi.single i0 α)
    dotProduct q.ofLp (M *ᵥ q.ofLp) = orderedEigenvalues hM i0 * α ^ 2 := by
  let R := orderedEigenvectorMat hM
  let v : Fin N → ℝ := Pi.single i0 α
  let q : ChargeVec N := WithLp.toLp 2 (R *ᵥ v)
  dsimp only
  rw [quad_eq_sum_orderedEigenvalues hM q]
  have hqt : (WithLp.toLp 2 (Rᵀ *ᵥ q.ofLp) : ChargeVec N) = WithLp.toLp 2 v := by
    ext i
    change (Rᵀ *ᵥ (R *ᵥ v)) i = v i
    rw [Matrix.mulVec_mulVec, orderedEigenvectorMat_transpose_mul hM, Matrix.one_mulVec]
  rw [hqt]
  rw [Finset.sum_eq_single i0]
  · simp [v]
  · intro i _ hi; simp [v, Pi.single_eq_of_ne hi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i0))

/-- When $L_f V + \varepsilon V > 0$ and $\Lambda_{11} < 0$, the unclamped charge allocation
achieves ${q^\star}^\top \lfloor L_{g_C} V \rceil q^\star + \eta(L_f V + \varepsilon V) = 0$. -/
theorem unclampedChargeAllocation_satisfies_qstar {N d : ℕ} (hN : 0 < N) (V : StateVec N d → ℝ)
    (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d) {ε η : ℝ} (hη : 0 ≤ η) {Ξ : StateVec N d}
    (hopen : 0 < lieDerivVec V (driftField N d) Ξ + ε * V Ξ)
    (hlam : orderedEigenvalues (isSymm_coulombLieMat V m κ_c ξ_des Ξ) ⟨0, hN⟩ < 0) :
    let q_star := unclampedChargeAllocation N d V m κ_c ξ_des ε η Ξ
    dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) +
      η * (lieDerivVec V (driftField N d) Ξ + ε * V Ξ) = 0 := by
  let openLoop := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
  let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
  let Λ := orderedEigenvalues hM
  let i0 : Fin N := ⟨0, hN⟩
  dsimp only
  rw [unclampedChargeAllocation_eq_of_pos hN V m κ_c ξ_des ε η Ξ hopen hlam,
    orthogonal_single_quad hM i0]
  have hrad : 0 ≤ -η * openLoop / Λ i0 := by
    have heq : -η * openLoop / Λ i0 = (η * openLoop) / (-Λ i0) := by ring
    rw [heq]; exact div_nonneg (by nlinarith) (by linarith)
  rw [Real.sq_sqrt hrad]
  have hlam_ne : Λ i0 ≠ 0 := hlam.ne
  change Λ i0 * (-η * openLoop / Λ i0) + η * openLoop = 0
  field_simp [hlam_ne]; ring

/-- For `0 ≤ q_max`, the clamped charge allocation always satisfies `‖q_star‖ ≤ q_max`. -/
theorem clampedChargeAllocation_norm_le {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (ε η : ℝ) {q_max : ℝ} (hqmax : 0 ≤ q_max)
    (Ξ : StateVec N d) :
    ‖clampedChargeAllocation N d V m κ_c ξ_des ε η q_max Ξ‖ ≤ q_max := by
  let openLoop := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
  let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
  let Λ := orderedEigenvalues hM
  by_cases hopen : openLoop ≤ 0
  · rw [clampedChargeAllocation_eq_zero_of_nonpos V m κ_c ξ_des ε η q_max Ξ hopen]
    simpa using hqmax
  · by_cases hN : N = 0
    · subst hN
      have h0 : clampedChargeAllocation 0 d V m κ_c ξ_des ε η q_max Ξ = 0 := Subsingleton.elim _ _
      rw [h0]; simpa using hqmax
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      let i0 : Fin N := ⟨0, hNpos⟩
      by_cases hlam : 0 ≤ Λ i0
      · rw [clampedChargeAllocation_eq_zero_of_minEig_nonneg hNpos V m κ_c ξ_des ε η q_max Ξ hlam]
        simpa using hqmax
      · rw [clampedChargeAllocation_eq_of_pos hNpos V m κ_c ξ_des ε η q_max Ξ
          (lt_of_not_ge hopen) (lt_of_not_ge hlam)]
        have hsq := orthogonal_single_norm_sq hM i0
          (min q_max (Real.sqrt (-η * openLoop / Λ i0)))
        have hmin_nn : 0 ≤ min q_max (Real.sqrt (-η * openLoop / Λ i0)) :=
          le_min hqmax (Real.sqrt_nonneg _)
        have hmin_le : min q_max (Real.sqrt (-η * openLoop / Λ i0)) ≤ q_max := min_le_left _ _
        nlinarith [norm_nonneg (WithLp.toLp 2 (orderedEigenvectorMat hM *ᵥ
          Pi.single i0 (min q_max (Real.sqrt (-η * openLoop / Λ i0)))) : ChargeVec N)]

/-- The clamped charge allocation always yields a non-positive Coulomb quadratic contribution
${q^\star}^\top \lfloor L_{g_C} V \rceil q^\star \le 0$. -/
theorem clampedChargeAllocation_quad_nonpos {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (ε η q_max : ℝ) (Ξ : StateVec N d) :
    let q_star := clampedChargeAllocation N d V m κ_c ξ_des ε η q_max Ξ
    dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) ≤ 0 := by
  let openLoop := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
  let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
  let Λ := orderedEigenvalues hM
  dsimp only
  by_cases hopen : openLoop ≤ 0
  · rw [clampedChargeAllocation_eq_zero_of_nonpos V m κ_c ξ_des ε η q_max Ξ hopen]; simp
  · by_cases hN : N = 0
    · subst hN
      have h0 : clampedChargeAllocation 0 d V m κ_c ξ_des ε η q_max Ξ = 0 := Subsingleton.elim _ _
      rw [h0]; simp
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      let i0 : Fin N := ⟨0, hNpos⟩
      by_cases hlam : 0 ≤ Λ i0
      · rw [clampedChargeAllocation_eq_zero_of_minEig_nonneg hNpos V m κ_c ξ_des ε η q_max Ξ hlam]
        simp
      · rw [clampedChargeAllocation_eq_of_pos hNpos V m κ_c ξ_des ε η q_max Ξ
            (lt_of_not_ge hopen) (lt_of_not_ge hlam),
          orthogonal_single_quad hM i0]
        exact mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge hlam).le (sq_nonneg _)

/-- Best-approximation optimality of `clampedChargeAllocation`: among all charge vectors `q`
satisfying `‖q‖ ≤ q_max`, `q_star` minimizes the distance between
$L_{g_C} V\,\mathrm{vec}(q q^\top)$ and $-\eta(L_f V + \varepsilon V)$. -/
theorem clampedChargeAllocation_best_approx {N d : ℕ} (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) {ε η q_max : ℝ} (hη : 0 ≤ η) (hqmax : 0 < q_max)
    {Ξ : StateVec N d} (hopen : 0 < lieDerivVec V (driftField N d) Ξ + ε * V Ξ)
    (q : ChargeVec N) (hq : ‖q‖ ≤ q_max) :
    let q_star := clampedChargeAllocation N d V m κ_c ξ_des ε η q_max Ξ
    let target := -η * (lieDerivVec V (driftField N d) Ξ + ε * V Ξ)
    |dotProduct q_star.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q_star.ofLp) - target| ≤
      |dotProduct q.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q.ofLp) - target| := by
  let openLoop := lieDerivVec V (driftField N d) Ξ + ε * V Ξ
  let target := -η * openLoop
  let hM := isSymm_coulombLieMat V m κ_c ξ_des Ξ
  let Λ := orderedEigenvalues hM
  let R := orderedEigenvectorMat hM
  have htarget_nonpos : target ≤ 0 := by dsimp only [target, openLoop]; nlinarith
  dsimp only
  by_cases hN : N = 0
  · subst hN
    have hq0 : q = 0 := Subsingleton.elim _ _
    have hqs0 : clampedChargeAllocation 0 d V m κ_c ξ_des ε η q_max Ξ = 0 := Subsingleton.elim _ _
    simp [hq0, hqs0]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let i0 : Fin N := ⟨0, hNpos⟩
    let q_tilde : ChargeVec N := WithLp.toLp 2 (Rᵀ *ᵥ q.ofLp)
    have hquad_q : dotProduct q.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q.ofLp) =
        ∑ i : Fin N, Λ i * (q_tilde i) ^ 2 :=
      quad_eq_sum_orderedEigenvalues hM q
    by_cases hlam : 0 ≤ Λ i0
    · have hq_nonneg : 0 ≤ dotProduct q.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q.ofLp) := by
        rw [hquad_q]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hLi : 0 ≤ Λ i := le_trans hlam (monotone_orderedEigenvalues hM (Nat.zero_le i.1))
        exact mul_nonneg hLi (sq_nonneg _)
      have hneg_nonpos : -η * (lieDerivVec V (driftField N d) Ξ + ε * V Ξ) ≤ 0 :=
        htarget_nonpos
      rw [clampedChargeAllocation_eq_zero_of_minEig_nonneg hNpos V m κ_c ξ_des ε η q_max Ξ hlam,
        WithLp.ofLp_zero, zero_dotProduct, zero_sub, abs_neg, abs_of_nonpos hneg_nonpos,
        abs_of_nonneg (by linarith)]
      linarith
    · have hlam_neg : Λ i0 < 0 := lt_of_not_ge hlam
      let r_unc : ℝ := Real.sqrt (-η * openLoop / Λ i0)
      rw [clampedChargeAllocation_eq_of_pos hNpos V m κ_c ξ_des ε η q_max Ξ hopen hlam_neg,
        orthogonal_single_quad hM i0]
      by_cases hr_le : r_unc ≤ q_max
      · have hmin : min q_max r_unc = r_unc := min_eq_right hr_le
        have hrad : 0 ≤ -η * openLoop / Λ i0 := by
          have heq : -η * openLoop / Λ i0 = (η * openLoop) / (-Λ i0) := by ring
          rw [heq]; exact div_nonneg (by nlinarith) (by linarith)
        have hexact : Λ i0 * (min q_max r_unc) ^ 2 = target := by
          rw [hmin]; dsimp only [r_unc]; rw [Real.sq_sqrt hrad]
          have hlam_ne : Λ i0 ≠ 0 := hlam_neg.ne
          dsimp only [target]; field_simp [hlam_ne]
        rw [hexact, sub_self, abs_zero]
        exact abs_nonneg _
      · have hqmax_lt : q_max < r_unc := lt_of_not_ge hr_le
        have hmin : min q_max r_unc = q_max := min_eq_left hqmax_lt.le
        rw [hmin]
        have hq_norm_sq : ∑ i : Fin N, (q_tilde i) ^ 2 = ‖q‖ ^ 2 := by
          have h1 : ∑ i : Fin N, (q_tilde i) ^ 2 = dotProduct q_tilde.ofLp q_tilde.ofLp := by
            simp [dotProduct, sq]
          have hRq : Rᵀ *ᵥ q.ofLp = q.ofLp ᵥ* R := by
            ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
          rw [h1, ← dotProduct_ofLp_self q]
          change dotProduct (Rᵀ *ᵥ q.ofLp) (Rᵀ *ᵥ q.ofLp) = dotProduct q.ofLp q.ofLp
          conv_lhs => arg 1; rw [hRq]
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            orderedEigenvectorMat_mul_transpose hM, Matrix.vecMul_one]
        have hlow1 : Λ i0 * ‖q‖ ^ 2 ≤
            dotProduct q.ofLp (coulombLieMat V m κ_c ξ_des Ξ *ᵥ q.ofLp) := by
          rw [hquad_q, ← hq_norm_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (monotone_orderedEigenvalues hM (Nat.zero_le i.1)) (sq_nonneg _)
        have hq_sq_le : ‖q‖ ^ 2 ≤ q_max ^ 2 := pow_le_pow_left₀ (norm_nonneg q) hq 2
        have hlow2 : Λ i0 * q_max ^ 2 ≤ Λ i0 * ‖q‖ ^ 2 :=
          mul_le_mul_of_nonpos_left hq_sq_le hlam_neg.le
        have htarget_lt : target < Λ i0 * q_max ^ 2 := by
          have hsq_lt : q_max ^ 2 < r_unc ^ 2 := pow_lt_pow_left₀ hqmax_lt hqmax.le (by norm_num)
          have hrad : 0 ≤ -η * openLoop / Λ i0 := by
            have heq : -η * openLoop / Λ i0 = (η * openLoop) / (-Λ i0) := by ring
            rw [heq]; exact div_nonneg (by nlinarith) (by linarith)
          have hr_sq : r_unc ^ 2 = target / Λ i0 := by
            dsimp only [r_unc, target]; rw [Real.sq_sqrt hrad]
          rw [hr_sq] at hsq_lt
          have hmul := mul_lt_mul_of_neg_left hsq_lt hlam_neg
          have hlam_ne : Λ i0 ≠ 0 := hlam_neg.ne
          have hdiv : Λ i0 * (target / Λ i0) = target := by field_simp [hlam_ne]
          linarith
        rw [abs_of_nonneg (by linarith)]
        exact le_trans (by linarith) (le_abs_self _)

/-! ## 4. Algorithm 1, Exponential Stabilization, and Eigenvector Discontinuity -/

/-- Charge output $q^\star$ of Algorithm 1 at error state $\Xi$. -/
@[expose] noncomputable def algorithm1Charge (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (ε η q_max : ℝ) (Ξ : StateVec N d) : ChargeVec N :=
  clampedChargeAllocation N d V m κ_c ξ_des ε η q_max Ξ

/-- Definitional expansion of `algorithm1Charge`. -/
theorem algorithm1Charge_def (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε η q_max : ℝ) (Ξ : StateVec N d) :
    algorithm1Charge N d V m κ_c ξ_des ε η q_max Ξ =
      clampedChargeAllocation N d V m κ_c ξ_des ε η q_max Ξ := rfl

/-- Thrust output $T^\star$ of Algorithm 1 at error state $\Xi$. -/
@[expose] noncomputable def algorithm1Thrust (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (ε η q_max : ℝ) (Ξ : StateVec N d) : ThrustVec N d :=
  if lieDerivVec V (driftField N d) Ξ + ε * V Ξ ≤ 0 then 0
  else thrustQpMinimizer N d V m κ_c ξ_des ε Ξ
    (algorithm1Charge N d V m κ_c ξ_des ε η q_max Ξ)

/-- Definitional expansion of `algorithm1Thrust`. -/
theorem algorithm1Thrust_def (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε η q_max : ℝ) (Ξ : StateVec N d) :
    algorithm1Thrust N d V m κ_c ξ_des ε η q_max Ξ =
      if lieDerivVec V (driftField N d) Ξ + ε * V Ξ ≤ 0 then 0
      else thrustQpMinimizer N d V m κ_c ξ_des ε Ξ
        (algorithm1Charge N d V m κ_c ξ_des ε η q_max Ξ) := rfl

/-- Algorithm 1 CLF-based control allocation law $K_{\varepsilon, \eta}(\Xi) = (q^\star,
T^\star)$. -/
@[expose] noncomputable def algorithm1 (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ)
    (κ_c : ℝ) (ξ_des : RelVec N d) (ε η q_max : ℝ) (Ξ : StateVec N d) :
    ChargeVec N × ThrustVec N d :=
  (algorithm1Charge N d V m κ_c ξ_des ε η q_max Ξ,
   algorithm1Thrust N d V m κ_c ξ_des ε η q_max Ξ)

/-- Definitional expansion of `algorithm1`. -/
theorem algorithm1_def (N d : ℕ) (V : StateVec N d → ℝ) (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_des : RelVec N d) (ε η q_max : ℝ) (Ξ : StateVec N d) :
    algorithm1 N d V m κ_c ξ_des ε η q_max Ξ =
      (algorithm1Charge N d V m κ_c ξ_des ε η q_max Ξ,
       algorithm1Thrust N d V m κ_c ξ_des ε η q_max Ξ) := rfl

/-- Closed-loop CLF decay inequality $\dot{V} \le -\varepsilon V$ produced by Algorithm 1. -/
theorem algorithm1_clf_decay_rate {N d : ℕ} {ε : ℝ} {V : StateVec N d → ℝ}
    (hV : IsControlLyapunovFunction N d ε V) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (κ_c : ℝ) (ξ_des : RelVec N d) {η q_max : ℝ} (_hη0 : 0 ≤ η) (_hη1 : η ≤ 1)
    (_hqmax : 0 < q_max) (Ξ : StateVec N d) :
    let (q_star, T_star) := algorithm1 N d V m κ_c ξ_des ε η q_max Ξ
    lieDerivVec V (driftField N d) Ξ +
      (lieDerivMat V (stateGC m κ_c ξ_des (statePos Ξ)) Ξ *ᵥ (vecMat (outerProd q_star)).ofLp) () +
      (lieDerivMat V (stateGT m) Ξ *ᵥ T_star.ofLp) () ≤ -ε * V Ξ := by
  dsimp only [algorithm1_def]
  by_cases hopen : lieDerivVec V (driftField N d) Ξ + ε * V Ξ ≤ 0
  · have hq0 : algorithm1Charge N d V m κ_c ξ_des ε η q_max Ξ = 0 := by
      rw [algorithm1Charge_def, clampedChargeAllocation_eq_zero_of_nonpos _ _ _ _ _ _ _ _ hopen]
    have hT0 : algorithm1Thrust N d V m κ_c ξ_des ε η q_max Ξ = 0 := by
      simp [algorithm1Thrust_def, hopen]
    rw [hq0, hT0]; simp only [outerProd_zero, vecMat_def, Matrix.zero_apply, WithLp.ofLp_zero,
      Matrix.mulVec_zero, Pi.zero_apply, add_zero]
    have h0 : (fun _ : ChargePairIdx N ↦ (0 : ℝ)) = 0 := rfl
    rw [h0, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
    linarith
  · have hT : algorithm1Thrust N d V m κ_c ξ_des ε η q_max Ξ =
        thrustQpMinimizer N d V m κ_c ξ_des ε Ξ
          (algorithm1Charge N d V m κ_c ξ_des ε η q_max Ξ) := by
      simp [algorithm1Thrust_def, hopen]
    rw [hT]
    have hfeas := thrustQpMinimizer_feasible hV hm κ_c ξ_des Ξ
      (algorithm1Charge N d V m κ_c ξ_des ε η q_max Ξ)
    rw [isThrustQpFeasible_iff] at hfeas
    linarith

/-- Continuous-time exponential stabilization of the origin under Algorithm 1 with a quadratic
CLF $V(\Xi) = \Xi^\top P \Xi$. -/
theorem algorithm1_continuous_time_exp_stabilization {N d : ℕ}
    {P : Matrix (StateIdx N d) (StateIdx N d) ℝ} (hP : P.PosDef) {ε : ℝ}
    (hV : IsControlLyapunovFunction N d ε (quadLyapunov P)) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (κ_c : ℝ) (ξ_des : RelVec N d) {η q_max : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hqmax : 0 < q_max)
    {Ξ : ℝ → StateVec N d}
    (hΞ : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt Ξ
        (hcsfRhs m κ_c ξ_des (Ξ t)
          (algorithm1Charge N d (quadLyapunov P) m κ_c ξ_des ε η q_max (Ξ t))
          (algorithm1Thrust N d (quadLyapunov P) m κ_c ξ_des ε η q_max (Ξ t))) t) :
    (∀ t : ℝ, 0 ≤ t → quadLyapunov P (Ξ t) ≤ quadLyapunov P (Ξ 0) * Real.exp (-ε * t)) ∧
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ t : ℝ, 0 ≤ t →
        ‖Ξ t‖ ≤ Real.sqrt (c₂ / c₁) * ‖Ξ 0‖ * Real.exp (-(ε / 2) * t) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (ε * t) * quadLyapunov P (Ξ t)
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → ∃ g' : ℝ, HasDerivAt g g' t ∧ g' ≤ 0 := by
    intro t ht
    let D : ℝ := lieDerivVec (quadLyapunov P) (driftField N d) (Ξ t) +
      (lieDerivMat (quadLyapunov P) (stateGC m κ_c ξ_des (statePos (Ξ t))) (Ξ t) *ᵥ
        (vecMat (outerProd
          (algorithm1Charge N d (quadLyapunov P) m κ_c ξ_des ε η q_max (Ξ t)))).ofLp) () +
      (lieDerivMat (quadLyapunov P) (stateGT m) (Ξ t) *ᵥ
        (algorithm1Thrust N d (quadLyapunov P) m κ_c ξ_des ε η q_max (Ξ t)).ofLp) ()
    have hVdiff : DifferentiableAt ℝ (quadLyapunov P) (Ξ t) := hV.differentiable (Ξ t)
    have hVdot : HasDerivAt (fun s : ℝ ↦ quadLyapunov P (Ξ s)) D t :=
      hasDerivAt_clf_along_hcsf (quadLyapunov P) m κ_c ξ_des
        (q := fun s ↦ algorithm1Charge N d (quadLyapunov P) m κ_c ξ_des ε η q_max (Ξ s))
        (T := fun s ↦ algorithm1Thrust N d (quadLyapunov P) m κ_c ξ_des ε η q_max (Ξ s))
        hVdiff (hΞ t ht)
    have hdecay : D ≤ -ε * quadLyapunov P (Ξ t) := by
      have h := algorithm1_clf_decay_rate hV hm κ_c ξ_des hη0 hη1 hqmax (Ξ t)
      dsimp only [algorithm1_def] at h
      exact h
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (ε * s)) (Real.exp (ε * t) * ε) t := by
      convert (Real.hasDerivAt_exp (ε * t)).comp t ((hasDerivAt_id t).const_mul ε) using 1
      · rfl
      · ring
    refine ⟨(Real.exp (ε * t) * ε) * quadLyapunov P (Ξ t) + Real.exp (ε * t) * D,
      hexp.mul hVdot, ?_⟩
    have hfac : (Real.exp (ε * t) * ε) * quadLyapunov P (Ξ t) + Real.exp (ε * t) * D =
        Real.exp (ε * t) * (D + ε * quadLyapunov P (Ξ t)) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      obtain ⟨_, hd, _⟩ := hg_deriv t ht
      exact hd.differentiableAt.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, hd, _⟩ := hg_deriv t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hd, hle⟩ := hg_deriv t (interior_subset ht)
      rw [hd.deriv]; exact hle
  have hVbound : ∀ t : ℝ, 0 ≤ t →
      quadLyapunov P (Ξ t) ≤ quadLyapunov P (Ξ 0) * Real.exp (-ε * t) := by
    intro t ht
    have hgt : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) ht ht
    have hg0 : g 0 = quadLyapunov P (Ξ 0) := by simp [g]
    rw [hg0] at hgt
    have hexp_pos : 0 < Real.exp (-ε * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hgt hexp_pos.le
    have hcancel : Real.exp (-ε * t) * g t = quadLyapunov P (Ξ t) := by
      dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; simp
    linarith
  refine ⟨hVbound, ?_⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hray⟩ := exists_rayleigh_bounds_of_posDef hP
  refine ⟨c₁, hc₁, c₂, hc₂, fun t ht ↦ ?_⟩
  have h1 : c₁ * ‖Ξ t‖ ^ 2 ≤ quadLyapunov P (Ξ t) := (hray (Ξ t)).1
  have h2 : quadLyapunov P (Ξ t) ≤ quadLyapunov P (Ξ 0) * Real.exp (-ε * t) := hVbound t ht
  have h3 : quadLyapunov P (Ξ 0) * Real.exp (-ε * t) ≤
      (c₂ * ‖Ξ 0‖ ^ 2) * Real.exp (-ε * t) :=
    mul_le_mul_of_nonneg_right (hray (Ξ 0)).2 (Real.exp_pos _).le
  have hsq_le : ‖Ξ t‖ ^ 2 ≤ (Real.sqrt (c₂ / c₁) * ‖Ξ 0‖ * Real.exp (-(ε / 2) * t)) ^ 2 := by
    have hsqrt_sq : Real.sqrt (c₂ / c₁) ^ 2 = c₂ / c₁ := Real.sq_sqrt (div_nonneg hc₂.le hc₁.le)
    have hexp_sq : Real.exp (-(ε / 2) * t) ^ 2 = Real.exp (-ε * t) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hrhs : (Real.sqrt (c₂ / c₁) * ‖Ξ 0‖ * Real.exp (-(ε / 2) * t)) ^ 2 =
        (c₂ / c₁) * ‖Ξ 0‖ ^ 2 * Real.exp (-ε * t) := by
      calc (Real.sqrt (c₂ / c₁) * ‖Ξ 0‖ * Real.exp (-(ε / 2) * t)) ^ 2
          = Real.sqrt (c₂ / c₁) ^ 2 * ‖Ξ 0‖ ^ 2 * Real.exp (-(ε / 2) * t) ^ 2 := by ring
        _ = (c₂ / c₁) * ‖Ξ 0‖ ^ 2 * Real.exp (-ε * t) := by rw [hsqrt_sq, hexp_sq]
    rw [hrhs]
    have hdiv : c₁ * ‖Ξ t‖ ^ 2 ≤ c₂ * ‖Ξ 0‖ ^ 2 * Real.exp (-ε * t) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hc₁.le)
    have hlhs : c₁⁻¹ * (c₁ * ‖Ξ t‖ ^ 2) = ‖Ξ t‖ ^ 2 := inv_mul_cancel_left₀ hc₁.ne' _
    have hrhs' : c₁⁻¹ * (c₂ * ‖Ξ 0‖ ^ 2 * Real.exp (-ε * t)) =
        (c₂ / c₁) * ‖Ξ 0‖ ^ 2 * Real.exp (-ε * t) := by ring
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt (c₂ / c₁) * ‖Ξ 0‖ * Real.exp (-(ε / 2) * t) := by positivity
  nlinarith [norm_nonneg (Ξ t)]

/-- Topological obstruction to continuous eigenvector selection (Kato, Section II.5.3): there is no
continuous unit eigenvector field $v : \mathbb{R}^2 \to \mathbb{R}^2$ for the symmetric matrix
family $\begin{bmatrix} x & y \\ y & -x \end{bmatrix}$ associated with $-\sqrt{x^2 + y^2}$. -/
theorem not_continuous_symmetric_eigenvector :
    ¬ ∃ v : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2),
      Continuous v ∧
      (∀ p : ℝ × ℝ, ‖v p‖ = 1) ∧
      (∀ p : ℝ × ℝ,
        (![![p.1, p.2], ![p.2, -p.1]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (v p).ofLp =
          (-Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) • (v p).ofLp) := by
  rintro ⟨v, hv_cont, hv_norm, hv_eig⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ v (Real.cos θ, Real.sin θ)
  let φ : ℝ → ℝ := fun θ ↦ u θ 0 * (-Real.sin (θ / 2)) + u θ 1 * Real.cos (θ / 2)
  have hu_norm_sq : ∀ θ : ℝ, u θ 0 ^ 2 + u θ 1 ^ 2 = 1 := by
    intro θ
    have h1 : ‖u θ‖ ^ 2 = 1 := by rw [hv_norm]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [sq] using h1
  have hφ_sq : ∀ θ : ℝ, φ θ ^ 2 = 1 := by
    intro θ
    have heig := hv_eig (Real.cos θ, Real.sin θ)
    have hsqrt : Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 1 := by
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
    rw [hsqrt] at heig
    have hr0 : Real.cos θ * u θ 0 + Real.sin θ * u θ 1 = -u θ 0 := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
    have hr1 : Real.sin θ * u θ 0 - Real.cos θ * u θ 1 = -u θ 1 := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using
        congrFun heig 1
    have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (θ / 2)
      have harg : 2 * (θ / 2) = θ := by ring
      rwa [harg] at h
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have harg : 2 * (θ / 2) = θ := by ring
      rwa [harg] at h
    have htrig : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    let c := Real.cos (θ / 2)
    let s := Real.sin (θ / 2)
    have hcomb : 2 * (c ^ 2 + s ^ 2) * (c * u θ 0 + s * u θ 1) = 0 := by
      have h0' : (2 * c ^ 2 - 1) * u θ 0 + 2 * s * c * u θ 1 + u θ 0 = 0 := by
        rw [← hcos, ← hsin]; linarith
      have h1' : 2 * s * c * u θ 0 - (2 * c ^ 2 - 1) * u θ 1 + u θ 1 = 0 := by
        rw [← hcos, ← hsin]; linarith
      have hsq_s : s ^ 2 = 1 - c ^ 2 := by dsimp only [c, s]; linarith
      calc 2 * (c ^ 2 + s ^ 2) * (c * u θ 0 + s * u θ 1)
          = c * ((2 * c ^ 2 - 1) * u θ 0 + 2 * s * c * u θ 1 + u θ 0) +
              s * (2 * s * c * u θ 0 - (2 * c ^ 2 - 1) * u θ 1 + u θ 1) +
              2 * s * (s ^ 2 - (1 - c ^ 2)) * u θ 1 := by ring
        _ = 0 := by rw [h0', h1', hsq_s]; ring
    have horth : c * u θ 0 + s * u θ 1 = 0 := by
      have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
      rw [hcs] at hcomb; linarith
    have hid : φ θ ^ 2 + (c * u θ 0 + s * u θ 1) ^ 2 =
        (u θ 0 ^ 2 + u θ 1 ^ 2) * (s ^ 2 + c ^ 2) := by
      dsimp only [φ, c, s]; ring
    rw [horth, hu_norm_sq θ, htrig] at hid
    linarith
  have hφ0_sq : φ 0 ^ 2 = 1 := hφ_sq 0
  have hφ2pi : φ (2 * Real.pi) = -φ 0 := by
    have hp2pi : (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi)) = (Real.cos 0, Real.sin 0) := by
      simp
    have hu2pi : u (2 * Real.pi) = u 0 := by dsimp only [u]; rw [hp2pi]
    have harg : 2 * Real.pi / 2 = Real.pi := by ring
    dsimp only [φ]; rw [hu2pi, harg]; simp
  have hφ_cont : Continuous φ := by
    have hu_cont : Continuous u := hv_cont.comp (Real.continuous_cos.prodMk Real.continuous_sin)
    have h0 : Continuous fun θ : ℝ ↦ u θ 0 :=
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0).comp hu_cont
    have h1 : Continuous fun θ : ℝ ↦ u θ 1 :=
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1).comp hu_cont
    exact (h0.mul (Real.continuous_sin.comp (continuous_id.div_const 2)).neg).add
      (h1.mul (Real.continuous_cos.comp (continuous_id.div_const 2)))
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hex0 : ∃ θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), φ θ₀ = 0 := by
    by_cases hsign : 0 ≤ φ 0
    · have hφ0_ge : 1 ≤ φ 0 := by nlinarith
      exact intermediate_value_Icc' h2pi_nn hφ_cont.continuousOn ⟨by linarith, by linarith⟩
    · have hφ0_le : φ 0 ≤ -1 := by nlinarith
      exact intermediate_value_Icc h2pi_nn hφ_cont.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨θ₀, _, hθ₀⟩ := hex0
  have hcontra := hφ_sq θ₀
  rw [hθ₀] at hcontra; norm_num at hcontra

end Papers.arxiv_2502_10564
