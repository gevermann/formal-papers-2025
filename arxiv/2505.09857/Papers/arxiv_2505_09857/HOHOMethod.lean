module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "High-Order
   Hermite Optimization: Fast and Exact Gradient Computation in Open-Loop Quantum Optimal
   Control using a Discrete Adjoint Approach", arXiv:2505.09857,
   https://arxiv.org/abs/2505.09857, DOI: https://doi.org/10.1016/j.jcp.2026.114697. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09857.ControlPulseAnsatz
public import Papers.arxiv_2505_09857.DiscreteAdjoint

import TauCeti.Topology.Instances.Matrix

/-!
# High-Order Hermite Optimization: End-to-End Discrete Adjoint and Quantum Control Benchmarks

Full-trajectory parameter-count-independent discrete adjoint gradient accumulation for Hermite
Runge–Kutta integration of linearly parameterized control-pulse Hamiltonians, composite quantum
gate-design objectives combining generalized infidelity with stagewise guard-subspace penalties,
unconditional two-parameter Rabi Hadamard gradient verification, and 270-parameter B-spline
carrier-wave optimal control on the 160-level tripartite CNOT3 model.

## Main declarations
* `efficientTrajectoryGradTable`, `efficientTrajectoryGrad`,
  `gradientAccumulation_eq_efficientTrajectoryGrad`,
  `hasDerivAt_hohoStateCost_eq_efficientTrajectoryGrad`,
  `hasDerivAt_hohoGateCost_eq_sum_efficientTrajectoryGrad`, `hermiteGateForwardRollout`,
  `channelBasisPairingMatvecCount`, `trajectoryGradMatvecCount`.
* `quantumGateStageObjective`, `quantumGateStageGrad`, `hohoQuantumGateTable`,
  `hasFDerivAt_quantumGateStageObjective`, `hasDerivAt_hohoQuantumGateObjective`.
* `rabiRealCtrlMatrix`, `rabiConstPulseBasis`, `rabiBenchmarkTheta`, `controlPulseAnsatz_rabi`,
  `controlPulseAnsatzJet_rabi`, `isUnit_one_sub_hermiteLeftOp_rabi`,
  `sum_sq_hermiteForwardRollout_rabi`, `hasDerivAt_rabiGateInfidelity`,
  `rabi_hadamard_benchmark_gradient_verification`.
* `cnot3RealDriftMatrix`, `cnot3RealCtrlMatrix`, `cnot3CarrierFreq`, `cnot3ParamEquiv`,
  `cnot3BSplineBasis`, `exists_pos_ball_isUnit_cnot3_hermiteLeftOp`,
  `exists_cnot3_bspline270_hoho_witness`.

## Source correspondence
Corresponds to Sections 2.3, 3.4, 4.1.2, and 4.2 of `arXiv:2505.09857` (`revised_manuscript.tex`):
* `\label{alg:discrete_adjoint}`, `\label{thm:efficient_gradient_accumulation}`,
  `\label{rmk:efficient_gradient_accumulation}`, `\label{alg:efficient_gradient}`:
  `efficientTrajectoryGradTable`, `efficientTrajectoryGrad`,
  `gradientAccumulation_eq_efficientTrajectoryGrad`,
  `hasDerivAt_hohoStateCost_eq_efficientTrajectoryGrad`,
  `hasDerivAt_hohoGateCost_eq_sum_efficientTrajectoryGrad`, `channelBasisPairingMatvecCount`,
  `channelBasisPairingMatvecCount_succ_eq`, `sum_channelBasisPairingMatvecCount_Icc`,
  `trajectoryGradMatvecCount`, `trajectoryGradMatvecCount_eq`.
* `\label{eq:generalized_infidelity}`, `\label{eq:guard_penalty}`, Remark 2 (lines 652–654):
  `quantumGateStageObjective`, `gateDiscreteCost_quantumGateStageObjective_zero_guard`,
  `quantumGateStageObjective_nonneg`, `quantumGateStageGrad`, `quantumGateStageGrad_of_lt`,
  `hasFDerivAt_quantumGateStageObjective`, `hohoQuantumGateTable`,
  `hasDerivAt_hohoQuantumGateObjective`.
* `\label{sec:correctness_experiments}`, `\label{tab:rabi_gradient}`: `rabiRealCtrlMatrix`,
  `rabiConstPulseBasis`, `controlPulseAnsatz_rabi`, `controlPulseAnsatzJet_rabi`,
  `isUnit_one_sub_hermiteLeftOp_rabi`, `sum_sq_hermiteForwardRollout_const_skewSymm`,
  `sum_sq_hermiteForwardRollout_rabi`, `hasDerivAt_rabiGateInfidelity`, `rabiBenchmarkTheta`,
  `rabi_hadamard_benchmark_gradient_verification`.
* `\label{sec:speedup_experiments}`, `\label{eq:cnot3_hamiltonian}`, `\label{tab:cnot3_stepsize}`:
  `cnot3RealDriftMatrix`, `cnot3RealCtrlMatrix`,
  `controlPulseAnsatz_cnot3_eq_realSchrodingerMatrix`, `controlPulseAnsatzJet_zero_param`,
  `exists_pos_ball_isUnit_cnot3_hermiteLeftOp`, `cnot3CarrierFreq`, `cnot3ParamEquiv`,
  `cnot3BSplineBasis`, `linearControlPulse_cnot3BSplineBasis_eq_sum_bsplineCarrierPulse`,
  `exists_cnot3_bspline270_hoho_witness`.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder Matrix Nat

namespace Papers.arxiv_2505_09857

/-! ### 1. Full-Trajectory Parameter-Independent Gradient Accumulation and Complexity -/
section TrajectoryGradientAccumulation
section TableDefs
variable {α M : Type*} [Fintype α] [DecidableEq α] (p q N_T : ℕ) (Δt : ℝ)
  (A_grid : Fin (N_T + 1) → ℕ → Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
  (w : Fin (N_T + 1) → (α → ℝ)) (lam : Fin N_T → (α → ℝ))
/-- Parameter-independent trajectory gradient coefficient table over `N_T` timesteps. -/
def efficientTrajectoryGradTable (n : Fin N_T) : (M → ℕ → ℝ) × (M → ℕ → ℝ) :=
  efficientStepGradCoeff p q Δt (A_grid n.castSucc) (A_grid n.succ) A_ctrl
    (w n.castSucc) (w n.succ) (lam n)
/-- Definitional expansion of `efficientTrajectoryGradTable`. -/
theorem efficientTrajectoryGradTable_def : efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl w
    lam = fun n ↦ efficientStepGradCoeff p q Δt (A_grid n.castSucc) (A_grid n.succ) A_ctrl
      (w n.castSucc) (w n.succ) (lam n) := rfl
@[simp, grind =] theorem efficientTrajectoryGradTable_apply (n : Fin N_T) :
    efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl w lam n =
      efficientStepGradCoeff p q Δt (A_grid n.castSucc) (A_grid n.succ) A_ctrl
        (w n.castSucc) (w n.succ) (lam n) := rfl
end TableDefs
section ContractionDefs
variable {M : Type*} [Fintype M] (p q : ℕ)
/-- Scalar contraction of a precomputed trajectory table against pulse-derivative jets `dϕ_grid`. -/
def efficientTrajectoryGrad (N_T : ℕ) (table : Fin N_T → (M → ℕ → ℝ) × (M → ℕ → ℝ))
    (dϕ_grid : Fin (N_T + 1) → M → ℕ → ℝ) : ℝ :=
  ∑ n : Fin N_T, ((∑ m : M, ∑ r ∈ Finset.range p, dϕ_grid n.castSucc m r * (table n).1 m r) +
    (∑ m : M, ∑ r ∈ Finset.range q, dϕ_grid n.succ m r * (table n).2 m r))
/-- Definitional expansion of `efficientTrajectoryGrad`. -/
theorem efficientTrajectoryGrad_def (N_T : ℕ) (table : Fin N_T → (M → ℕ → ℝ) × (M → ℕ → ℝ))
    (dϕ_grid : Fin (N_T + 1) → M → ℕ → ℝ) :
    efficientTrajectoryGrad p q N_T table dϕ_grid =
      ∑ n : Fin N_T, ((∑ m : M, ∑ r ∈ Finset.range p, dϕ_grid n.castSucc m r * (table n).1 m r) +
        (∑ m : M, ∑ r ∈ Finset.range q, dϕ_grid n.succ m r * (table n).2 m r)) := rfl
@[simp, grind =] theorem efficientTrajectoryGrad_zero_steps
    (table : Fin 0 → (M → ℕ → ℝ) × (M → ℕ → ℝ)) (dϕ_grid : Fin 1 → M → ℕ → ℝ) :
    efficientTrajectoryGrad p q 0 table dϕ_grid = 0 := by simp [efficientTrajectoryGrad_def]
@[simp, grind =] theorem efficientTrajectoryGrad_zero_jet (N_T : ℕ)
    (table : Fin N_T → (M → ℕ → ℝ) × (M → ℕ → ℝ)) :
    efficientTrajectoryGrad p q N_T table 0 = 0 := by simp [efficientTrajectoryGrad_def]
end ContractionDefs
/-- Exact reduction of `gradientAccumulation` to `efficientTrajectoryGrad` on
`efficientTrajectoryGradTable`. -/
theorem gradientAccumulation_eq_efficientTrajectoryGrad {α M : Type*} [Fintype α] [DecidableEq α]
    [Fintype M] (p q N_T : ℕ) (Δt : ℝ) (A_grid : Fin (N_T + 1) → ℕ → Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (dϕ_grid : Fin (N_T + 1) → M → ℕ → ℝ)
    (w : Fin (N_T + 1) → (α → ℝ)) (lam : Fin N_T → (α → ℝ)) :
    gradientAccumulation N_T
      (fun n ↦ hermiteLeftOpParamDeriv p q Δt (A_grid n.succ)
        (fun r ↦ ∑ m : M, dϕ_grid n.succ m r • A_ctrl m))
      (fun n ↦ hermiteRightOpParamDeriv p q Δt (A_grid n.castSucc)
        (fun r ↦ ∑ m : M, dϕ_grid n.castSucc m r • A_ctrl m)) w lam =
      efficientTrajectoryGrad p q N_T
        (efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl w lam) dϕ_grid := by
  rw [gradientAccumulation_def, ← Finset.sum_neg_distrib, efficientTrajectoryGrad_def]
  exact Finset.sum_congr rfl fun n _ ↦ by
    simpa only [efficientTrajectoryGradTable_apply] using
      neg_add_hermiteOpParamDeriv_eq_efficientStepGradCoeff p q Δt (A_grid n.castSucc)
        (A_grid n.succ) A_ctrl (dϕ_grid n.castSucc) (dϕ_grid n.succ) (w n.castSucc) (w n.succ)
        (lam n)
section AnsatzRolloutTheorems
variable {α M P : Type*} [Fintype α] [DecidableEq α] [Fintype M] [Fintype P] [DecidableEq P]
private lemma hasDerivAt_hermiteLeftOp_ansatz (p q : ℕ) (Δt t : ℝ) (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (k : P) :
    HasDerivAt
      (fun s ↦ hermiteLeftOp p q Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t (Function.update θ k s)))
      (hermiteLeftOpParamDeriv p q Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t θ)
        (fun r ↦ ∑ ch : M, iteratedDeriv r (ϕ ch k) t • A_ctrl ch)) (θ k) := by
  simpa only [Function.update_eq_self k θ] using hasDerivAt_hermiteLeftOp p q Δt
    (A_fam := fun s ↦ controlPulseAnsatzJet A_d A_ctrl ϕ t (Function.update θ k s))
    fun r _ ↦ hasDerivAt_param_controlPulseAnsatzJet A_d A_ctrl ϕ t θ k r
private lemma hasDerivAt_hermiteRightOp_ansatz (p q : ℕ) (Δt t : ℝ) (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (k : P) :
    HasDerivAt
      (fun s ↦ hermiteRightOp p q Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t (Function.update θ k s)))
      (hermiteRightOpParamDeriv p q Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t θ)
        (fun r ↦ ∑ ch : M, iteratedDeriv r (ϕ ch k) t • A_ctrl ch)) (θ k) := by
  simpa only [Function.update_eq_self k θ] using hasDerivAt_hermiteRightOp p q Δt
    (A_fam := fun s ↦ controlPulseAnsatzJet A_d A_ctrl ϕ t (Function.update θ k s))
    fun r _ ↦ hasDerivAt_param_controlPulseAnsatzJet A_d A_ctrl ϕ t θ k r
/-- Single-state full HOHO discrete adjoint and `|P|`-independent gradient theorem. -/
theorem hasDerivAt_hohoStateCost_eq_efficientTrajectoryGrad (p q N_T : ℕ) (Δt : ℝ)
    {j : Fin (N_T + 1) → (α → ℝ) → ℝ} (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
    (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (w₀ : α → ℝ) {grad_j : Fin (N_T + 1) → (α → ℝ)}
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p q Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ)))
    (hj : ∀ m : Fin (N_T + 1), HasFDerivAt (j m) (dotProductCLM (grad_j m))
      (hermiteForwardRollout p q N_T Δt
        (fun l ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt l.val) θ) w₀ m)) (k : P) :
    let A_grid := fun m : Fin (N_T + 1) ↦
      controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
    let table := efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl
      (hermiteForwardRollout p q N_T Δt A_grid w₀) (hermiteAdjointRollout p q N_T Δt A_grid grad_j)
    HasDerivAt
      (fun s : ℝ ↦ discreteCost N_T j (hermiteForwardRollout p q N_T Δt
        (fun m ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val)
          (Function.update θ k s)) w₀))
      (efficientTrajectoryGrad p q N_T table
        (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val))) (θ k) := by
  dsimp only; have hupd : Function.update θ k (θ k) = θ := Function.update_eq_self k θ
  have hroll := hasDerivAt_hermiteRolloutCost_eq_gradientAccumulation p q N_T Δt
    (A_deriv := fun m s ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val)
      (Function.update θ k s)) w₀ (by simpa only [hupd] using hL_unit)
    (fun _ ↦ hasDerivAt_hermiteLeftOp_ansatz p q Δt _ A_d A_ctrl ϕ θ k)
    (fun _ ↦ hasDerivAt_hermiteRightOp_ansatz p q Δt _ A_d A_ctrl ϕ θ k)
    (by simpa only [hupd] using hj)
  simp only [hupd] at hroll
  exact hroll.congr_deriv (gradientAccumulation_eq_efficientTrajectoryGrad p q N_T Δt
    (fun m ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ) A_ctrl
    (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val)) _ _)
/-- Multi-column gate full HOHO discrete adjoint and `|P|`-independent gradient theorem summing
`efficientTrajectoryGrad` across `c : κ` for `gateForwardRollout` and `gateAdjointRollout`. -/
theorem hasDerivAt_hohoGateCost_eq_sum_efficientTrajectoryGrad {κ : Type*} [Fintype κ]
    (p q N_T : ℕ) (Δt : ℝ) {J : Fin (N_T + 1) → (κ → (α → ℝ)) → ℝ} (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (W₀ : κ → (α → ℝ))
    {grad_J : Fin (N_T + 1) → κ → (α → ℝ)}
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p q Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ)))
    (hJ : ∀ m : Fin (N_T + 1), HasFDerivAt (J m) (colDotProductCLM (grad_J m))
      (gateForwardRollout N_T
        (fun n ↦ hermiteLeftOp p q Δt
          (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ))
        (fun n ↦ hermiteRightOp p q Δt
          (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.castSucc.val) θ)) W₀ m)) (k : P) :
    let A_grid := fun m : Fin (N_T + 1) ↦
      controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
    let L_θ := fun n : Fin N_T ↦ hermiteLeftOp p q Δt (A_grid n.succ)
    let R_θ := fun n : Fin N_T ↦ hermiteRightOp p q Δt (A_grid n.castSucc)
    let W := gateForwardRollout N_T L_θ R_θ W₀
    let Lam := gateAdjointRollout N_T L_θ R_θ grad_J
    let table := fun c : κ ↦
      efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl (fun m ↦ W m c) (fun n ↦ Lam n c)
    HasDerivAt
      (fun s : ℝ ↦ gateDiscreteCost N_T J (gateForwardRollout N_T
        (fun n ↦ hermiteLeftOp p q Δt
          (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) (Function.update θ k s)))
        (fun n ↦ hermiteRightOp p q Δt
          (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.castSucc.val)
            (Function.update θ k s))) W₀))
      (∑ c : κ, efficientTrajectoryGrad p q N_T (table c)
        (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val))) (θ k) := by
  dsimp only; have hupd : Function.update θ k (θ k) = θ := Function.update_eq_self k θ
  have hgate := hasDerivAt_gateRolloutCost_eq_sum_gradientAccumulation N_T
    (L := fun n s ↦ hermiteLeftOp p q Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) (Function.update θ k s)))
    (R := fun n s ↦ hermiteRightOp p q Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.castSucc.val) (Function.update θ k s)))
    W₀ (by simpa only [hupd] using hL_unit)
    (fun _ ↦ hasDerivAt_hermiteLeftOp_ansatz p q Δt _ A_d A_ctrl ϕ θ k)
    (fun _ ↦ hasDerivAt_hermiteRightOp_ansatz p q Δt _ A_d A_ctrl ϕ θ k)
    (by simpa only [hupd] using hJ)
  simp only [hupd] at hgate
  exact hgate.congr_deriv (Finset.sum_congr rfl fun c _ ↦
    gradientAccumulation_eq_efficientTrajectoryGrad p q N_T Δt
      (fun m ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ) A_ctrl
      (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val)) _ _)
end AnsatzRolloutTheorems
section GateRolloutWrapper
variable {α κ : Type*} [Fintype α] [DecidableEq α] (p q N_T : ℕ) (Δt : ℝ)
  (A_grid : Fin (N_T + 1) → ℕ → Matrix α α ℝ) (W₀ : κ → (α → ℝ))
/-- Multi-column Hermite `(p, q)` forward gate rollout via `gateForwardRollout`. -/
def hermiteGateForwardRollout : Fin (N_T + 1) → κ → (α → ℝ) :=
  gateForwardRollout N_T (fun n ↦ hermiteLeftOp p q Δt (A_grid n.succ))
    (fun n ↦ hermiteRightOp p q Δt (A_grid n.castSucc)) W₀
/-- Definitional expansion of `hermiteGateForwardRollout`. -/
theorem hermiteGateForwardRollout_def : hermiteGateForwardRollout p q N_T Δt A_grid W₀ =
    gateForwardRollout N_T (fun n ↦ hermiteLeftOp p q Δt (A_grid n.succ))
      (fun n ↦ hermiteRightOp p q Δt (A_grid n.castSucc)) W₀ := rfl
@[simp, grind =] theorem hermiteGateForwardRollout_apply (m : Fin (N_T + 1)) (c : κ) :
    hermiteGateForwardRollout p q N_T Δt A_grid W₀ m c =
      hermiteForwardRollout p q N_T Δt A_grid (W₀ c) m := by
  rw [hermiteGateForwardRollout_def, gateForwardRollout_def, hermiteForwardRollout_def]
end GateRolloutWrapper
/-- Recursive count of nontrivial `(A_deriv (j - i))ᵀ *ᵥ y` products in `channelBasisPairing`. -/
def channelBasisPairingMatvecCount : ℕ → ℕ
  | 0 => 0
  | j + 1 => (Finset.Icc 1 j).attach.sum fun i ↦ 1 + channelBasisPairingMatvecCount i.1
decreasing_by have := (Finset.mem_Icc.mp i.2).2; omega
@[simp, grind =] theorem channelBasisPairingMatvecCount_zero :
    channelBasisPairingMatvecCount 0 = 0 := by simp [channelBasisPairingMatvecCount]
@[simp, grind =] theorem channelBasisPairingMatvecCount_succ (j : ℕ) :
    channelBasisPairingMatvecCount (j + 1) =
      ∑ i ∈ Finset.Icc 1 j, (1 + channelBasisPairingMatvecCount i) := by
  conv_lhs => rw [channelBasisPairingMatvecCount]
  exact Finset.sum_attach (Finset.Icc 1 j) fun i ↦ 1 + channelBasisPairingMatvecCount i
private lemma Icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
/-- Closed exponential formula `channelBasisPairingMatvecCount (j + 1) = 2 ^ j - 1`. -/
theorem channelBasisPairingMatvecCount_succ_eq (j : ℕ) :
    channelBasisPairingMatvecCount (j + 1) = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [channelBasisPairingMatvecCount_succ, Icc_one_succ, Finset.sum_insert (by simp),
      ← channelBasisPairingMatvecCount_succ, ih, pow_succ]; omega
/-- Cumulative recursive matvec count across `1, ..., q`, guarded by `q + 1 ≤ 2 ^ q`. -/
theorem sum_channelBasisPairingMatvecCount_Icc (q : ℕ) :
    q + 1 ≤ 2 ^ q ∧
      ∑ j ∈ Finset.Icc 1 q, channelBasisPairingMatvecCount j = 2 ^ q - (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨hle, hsum⟩ := ih; have hpow : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    refine ⟨by rw [pow_succ]; omega, ?_⟩
    rw [Icc_one_succ, Finset.sum_insert (by simp), channelBasisPairingMatvecCount_succ_eq, hsum,
      pow_succ]; omega
/-- Total matvec count for `efficientTrajectoryGradTable` across `N_T` steps with `numCtrl = |M|`
channels, depending solely on `(p, q, numCtrl, N_T)` and independent of `|P|`. -/
def trajectoryGradMatvecCount (p q numCtrl N_T : ℕ) : ℕ :=
  N_T * (numCtrl * (p + q) + (∑ j ∈ Finset.Icc 1 p, channelBasisPairingMatvecCount j) +
    (∑ j ∈ Finset.Icc 1 q, channelBasisPairingMatvecCount j))
/-- Definitional expansion of `trajectoryGradMatvecCount`. -/
theorem trajectoryGradMatvecCount_def (p q numCtrl N_T : ℕ) :
    trajectoryGradMatvecCount p q numCtrl N_T =
      N_T * (numCtrl * (p + q) + (∑ j ∈ Finset.Icc 1 p, channelBasisPairingMatvecCount j) +
        (∑ j ∈ Finset.Icc 1 q, channelBasisPairingMatvecCount j)) := rfl
/-- Closed-form evaluation of `trajectoryGradMatvecCount` in terms of `(p, q, numCtrl, N_T)`. -/
theorem trajectoryGradMatvecCount_eq (p q numCtrl N_T : ℕ) :
    trajectoryGradMatvecCount p q numCtrl N_T =
      N_T * (numCtrl * (p + q) + (2 ^ p - (p + 1)) + (2 ^ q - (q + 1))) := by
  rw [trajectoryGradMatvecCount_def, (sum_channelBasisPairingMatvecCount_Icc p).2,
    (sum_channelBasisPairingMatvecCount_Icc q).2]
end TrajectoryGradientAccumulation

/-! ### 2. Composite Quantum Gate-Design Objective and Exact HOHO Gradients -/
section QuantumGateObjective
section StageObjectiveDefs
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Stagewise discrete quantum gate-design objective combining terminal `generalizedInfidelity` at
`m.val = N_T` with stagewise guard-subspace leakage weighted by `guardWeight m`. -/
def quantumGateStageObjective (N_T : ℕ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
    (guardWeight : Fin (N_T + 1) → ℝ) (m : Fin (N_T + 1)) (V : κ → (ι ⊕ ι → ℝ)) : ℝ :=
  (if m.val = N_T then generalizedInfidelity (realColsToComplexMatrix ι κ V) U_target else 0) +
    guardWeight m *
      (frobInner (realColsToComplexMatrix ι κ V) (W_guard * realColsToComplexMatrix ι κ V)).re
/-- Definitional expansion of `quantumGateStageObjective`. -/
theorem quantumGateStageObjective_def (N_T : ℕ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
    (guardWeight : Fin (N_T + 1) → ℝ) (m : Fin (N_T + 1)) (V : κ → (ι ⊕ ι → ℝ)) :
    quantumGateStageObjective N_T U_target W_guard guardWeight m V =
      (if m.val = N_T then generalizedInfidelity (realColsToComplexMatrix ι κ V) U_target else 0) +
        guardWeight m * (frobInner (realColsToComplexMatrix ι κ V)
          (W_guard * realColsToComplexMatrix ι κ V)).re := rfl
@[simp, grind =] theorem quantumGateStageObjective_last (N_T : ℕ) (U_target : Matrix ι κ ℂ)
    (W_guard : Matrix ι ι ℂ) (guardWeight : Fin (N_T + 1) → ℝ) (V : κ → (ι ⊕ ι → ℝ)) :
    quantumGateStageObjective N_T U_target W_guard guardWeight (Fin.last N_T) V =
      generalizedInfidelity (realColsToComplexMatrix ι κ V) U_target +
        guardWeight (Fin.last N_T) * (frobInner (realColsToComplexMatrix ι κ V)
          (W_guard * realColsToComplexMatrix ι κ V)).re := by simp [quantumGateStageObjective_def]
/-- When `guardWeight = 0`, `gateDiscreteCost` recovers pure terminal `generalizedInfidelity`. -/
@[simp, grind =] theorem gateDiscreteCost_quantumGateStageObjective_zero_guard (N_T : ℕ)
    (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ) (W : Fin (N_T + 1) → κ → (ι ⊕ ι → ℝ)) :
    gateDiscreteCost N_T (quantumGateStageObjective N_T U_target W_guard 0) W =
      generalizedInfidelity (realColsToComplexMatrix ι κ (W (Fin.last N_T))) U_target := by
  rw [gateDiscreteCost_def, Finset.sum_eq_single (Fin.last N_T)]
  · simp [quantumGateStageObjective_def]
  · intro m _ hm
    have hval : m.val ≠ N_T := fun h ↦ hm (Fin.ext (by simpa using h))
    simp [quantumGateStageObjective_def, hval]
  · intro habs; exact False.elim (habs (Finset.mem_univ _))
/-- Nonnegativity of `quantumGateStageObjective` for isometric `U_target` and PSD `W_guard`. -/
theorem quantumGateStageObjective_nonneg [DecidableEq κ] {N_T : ℕ} {U_target : Matrix ι κ ℂ}
    (hUt : U_targetᴴ * U_target = 1) {W_guard : Matrix ι ι ℂ} (hWg : W_guard.PosSemidef)
    {guardWeight : Fin (N_T + 1) → ℝ} {m : Fin (N_T + 1)} (hw : 0 ≤ guardWeight m)
    (V : κ → (ι ⊕ ι → ℝ)) : 0 ≤ quantumGateStageObjective N_T U_target W_guard guardWeight m V := by
  rw [quantumGateStageObjective_def]
  refine add_nonneg ?_ (mul_nonneg hw (re_frobInner_mul_nonneg hWg _))
  split_ifs
  · exact generalizedInfidelity_nonneg hUt _
  · exact le_rfl
/-- Stagewise column gradient of `quantumGateStageObjective`. -/
def quantumGateStageGrad (N_T : ℕ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
    (guardWeight : Fin (N_T + 1) → ℝ) (m : Fin (N_T + 1)) (V : κ → (ι ⊕ ι → ℝ)) :
    κ → (ι ⊕ ι → ℝ) :=
  (if m.val = N_T then generalizedInfidelityGrad U_target V else 0) +
    guardWeight m • guardStageGrad W_guard V
/-- Definitional expansion of `quantumGateStageGrad`. -/
theorem quantumGateStageGrad_def (N_T : ℕ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
    (guardWeight : Fin (N_T + 1) → ℝ) (m : Fin (N_T + 1)) (V : κ → (ι ⊕ ι → ℝ)) :
    quantumGateStageGrad N_T U_target W_guard guardWeight m V =
      (if m.val = N_T then generalizedInfidelityGrad U_target V else 0) +
        guardWeight m • guardStageGrad W_guard V := rfl
/-- Interior column decoupling of `quantumGateStageGrad` for `m.val < N_T`. -/
theorem quantumGateStageGrad_of_lt {N_T : ℕ} (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
    (guardWeight : Fin (N_T + 1) → ℝ) {m : Fin (N_T + 1)} (hm : m.val < N_T)
    (V : κ → (ι ⊕ ι → ℝ)) (c : κ) :
    quantumGateStageGrad N_T U_target W_guard guardWeight m V c =
      guardWeight m • guardStageSingleGrad W_guard (V c) := by
  rw [quantumGateStageGrad_def, ite_eq_right (Nat.ne_of_lt hm), zero_add, Pi.smul_apply,
    guardStageGrad_def]
private lemma colDotProductCLM_zero_grad : colDotProductCLM (0 : κ → (ι ⊕ ι → ℝ)) = 0 := by
  ext V; simp
private lemma colDotProductCLM_add_smul (G₁ G₂ : κ → (ι ⊕ ι → ℝ)) (r : ℝ) :
    colDotProductCLM (G₁ + r • G₂) = colDotProductCLM G₁ + r • colDotProductCLM G₂ := by
  ext V
  change colDotProductCLM (G₁ + r • G₂) V = colDotProductCLM G₁ V + r * colDotProductCLM G₂ V
  simp only [colDotProductCLM_apply, Pi.add_apply, Pi.smul_apply, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
/-- Exact Fréchet derivative of `quantumGateStageObjective` at `V : κ → (ι ⊕ ι → ℝ)`. -/
theorem hasFDerivAt_quantumGateStageObjective (N_T : ℕ) (U_target : Matrix ι κ ℂ)
    (W_guard : Matrix ι ι ℂ) (guardWeight : Fin (N_T + 1) → ℝ) (m : Fin (N_T + 1))
    (V : κ → (ι ⊕ ι → ℝ)) :
    HasFDerivAt (quantumGateStageObjective N_T U_target W_guard guardWeight m)
      (colDotProductCLM (quantumGateStageGrad N_T U_target W_guard guardWeight m V)) V := by
  have hterm : HasFDerivAt
      (fun U : κ → (ι ⊕ ι → ℝ) ↦
        if m.val = N_T then generalizedInfidelity (realColsToComplexMatrix ι κ U) U_target else 0)
      (colDotProductCLM (if m.val = N_T then generalizedInfidelityGrad U_target V else 0)) V := by
    by_cases hm : m.val = N_T
    · simpa only [hm, ↓reduceIte] using hasFDerivAt_generalizedInfidelity_realCols U_target V
    · simpa only [hm, ↓reduceIte, colDotProductCLM_zero_grad] using hasFDerivAt_const (0 : ℝ) V
  have hsum := hterm.add ((hasFDerivAt_guardStage_realCols W_guard V).const_smul (guardWeight m))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_fderiv ?_
  · simp [quantumGateStageObjective_def]
  · rw [quantumGateStageGrad_def, colDotProductCLM_add_smul]
end StageObjectiveDefs
section GateHOHO
variable {ι κ M P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype M] [Fintype P]
  (p q N_T : ℕ) (Δt : ℝ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
  (guardWeight : Fin (N_T + 1) → ℝ) (A_d : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
  (A_ctrl : M → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ)
  (W₀ : κ → (ι ⊕ ι → ℝ))
/-- Per-column `|P|`-independent trajectory gradient table for `quantumGateStageObjective` at `θ`.
-/
def hohoQuantumGateTable (c : κ) : Fin N_T → (M → ℕ → ℝ) × (M → ℕ → ℝ) :=
  let A_grid := fun m : Fin (N_T + 1) ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
  let W := hermiteGateForwardRollout p q N_T Δt A_grid W₀
  let Lam := gateAdjointRollout N_T (fun n ↦ hermiteLeftOp p q Δt (A_grid n.succ))
    (fun n ↦ hermiteRightOp p q Δt (A_grid n.castSucc))
    (fun m ↦ quantumGateStageGrad N_T U_target W_guard guardWeight m (W m))
  efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl (fun m ↦ W m c) (fun n ↦ Lam n c)
/-- Definitional expansion of `hohoQuantumGateTable`. -/
theorem hohoQuantumGateTable_def (c : κ) :
    hohoQuantumGateTable p q N_T Δt U_target W_guard guardWeight A_d A_ctrl ϕ θ W₀ c =
      let A_grid := fun m : Fin (N_T + 1) ↦
        controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
      let W := hermiteGateForwardRollout p q N_T Δt A_grid W₀
      let Lam := gateAdjointRollout N_T (fun n ↦ hermiteLeftOp p q Δt (A_grid n.succ))
        (fun n ↦ hermiteRightOp p q Δt (A_grid n.castSucc))
        (fun m ↦ quantumGateStageGrad N_T U_target W_guard guardWeight m (W m))
      efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl (fun m ↦ W m c) (fun n ↦ Lam n c) :=
  rfl
end GateHOHO
/-- End-to-end HOHO discrete adjoint parameter derivative for `quantumGateStageObjective`. -/
theorem hasDerivAt_hohoQuantumGateObjective {ι κ M P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype M] [Fintype P] [DecidableEq P] (p q N_T : ℕ) (Δt : ℝ)
    (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ) (guardWeight : Fin (N_T + 1) → ℝ)
    (A_d : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (A_ctrl : M → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (W₀ : κ → (ι ⊕ ι → ℝ))
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p q Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ))) (k : P) :
    let J := quantumGateStageObjective N_T U_target W_guard guardWeight
    let table := hohoQuantumGateTable p q N_T Δt U_target W_guard guardWeight A_d A_ctrl ϕ θ W₀
    HasDerivAt
      (fun s : ℝ ↦ gateDiscreteCost N_T J (hermiteGateForwardRollout p q N_T Δt
        (fun m ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val)
          (Function.update θ k s)) W₀))
      (∑ c : κ, efficientTrajectoryGrad p q N_T (table c)
        (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val))) (θ k) := by
  dsimp only [hohoQuantumGateTable_def, hermiteGateForwardRollout_def]
  exact hasDerivAt_hohoGateCost_eq_sum_efficientTrajectoryGrad p q N_T Δt A_d A_ctrl ϕ θ W₀
    hL_unit (fun m ↦ hasFDerivAt_quantumGateStageObjective N_T U_target W_guard guardWeight m _) k
end QuantumGateObjective

/-! ### 3. Benchmark 1: Rabi Oscillator Two-Parameter Gate Control and Hadamard Verification -/
section RabiBenchmarkHOHO
private lemma add_conjTranspose_isHermitian {ι : Type*} (A : Matrix ι ι ℂ) :
    (A + Aᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
private lemma I_smul_sub_conjTranspose_isHermitian {ι : Type*} (A : Matrix ι ι ℂ) :
    (Complex.I • (A - Aᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul,
    ← smul_neg, neg_sub]
/-- Real `4 × 4` two-channel quadrature control generators of the rotating-frame Rabi oscillator. -/
def rabiRealCtrlMatrix (m : Fin 2) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  if m = 0 then realSchrodingerMatrix (quditLowering 2 + (quditLowering 2)ᴴ)
  else realSchrodingerMatrix (Complex.I • (quditLowering 2 - (quditLowering 2)ᴴ))
/-- Definitional expansion of `rabiRealCtrlMatrix`. -/
theorem rabiRealCtrlMatrix_def (m : Fin 2) : rabiRealCtrlMatrix m =
    if m = 0 then realSchrodingerMatrix (quditLowering 2 + (quditLowering 2)ᴴ)
    else realSchrodingerMatrix (Complex.I • (quditLowering 2 - (quditLowering 2)ᴴ)) := rfl
@[simp, grind =] theorem rabiRealCtrlMatrix_zero :
    rabiRealCtrlMatrix 0 = realSchrodingerMatrix (quditLowering 2 + (quditLowering 2)ᴴ) := rfl
@[simp, grind =] theorem rabiRealCtrlMatrix_one : rabiRealCtrlMatrix 1 =
    realSchrodingerMatrix (Complex.I • (quditLowering 2 - (quditLowering 2)ᴴ)) := rfl
/-- Skew-symmetry `(rabiRealCtrlMatrix m)ᵀ = -rabiRealCtrlMatrix m` of both Rabi control channels.
-/
theorem rabiRealCtrlMatrix_transpose_eq_neg (m : Fin 2) :
    (rabiRealCtrlMatrix m)ᵀ = -rabiRealCtrlMatrix m := by
  fin_cases m
  · exact (realSchrodingerMatrix_transpose_eq_neg_iff _).mpr (add_conjTranspose_isHermitian _)
  · exact (realSchrodingerMatrix_transpose_eq_neg_iff _).mpr
      (I_smul_sub_conjTranspose_isHermitian _)
/-- Constant two-parameter pulse basis `ϕ_m(k, t) = δ_{m,k}` for the Rabi oscillator. -/
def rabiConstPulseBasis (m k : Fin 2) (_t : ℝ) : ℝ := if m = k then 1 else 0
/-- Definitional expansion of `rabiConstPulseBasis`. -/
theorem rabiConstPulseBasis_def (m k : Fin 2) (t : ℝ) :
    rabiConstPulseBasis m k t = if m = k then 1 else 0 := rfl
@[simp, grind =] theorem rabiConstPulseBasis_apply (m k : Fin 2) (t : ℝ) :
    rabiConstPulseBasis m k t = if m = k then 1 else 0 := rfl
/-- Exact agreement of `controlPulseAnsatz 0 rabiRealCtrlMatrix rabiConstPulseBasis` with
`realSchrodingerMatrix (rabiHamiltonian (θ 0 + i θ 1))`. -/
@[simp, grind =] theorem controlPulseAnsatz_rabi (t : ℝ) (θ : Fin 2 → ℝ) :
    controlPulseAnsatz 0 rabiRealCtrlMatrix rabiConstPulseBasis t θ =
      realSchrodingerMatrix (rabiHamiltonian ((θ 0 : ℂ) + Complex.I * (θ 1 : ℂ))) := by
  have hpulse : ∀ m : Fin 2, linearControlPulse (rabiConstPulseBasis m) θ t = θ m := fun m ↦ by
    fin_cases m <;> simp [linearControlPulse_def]
  rw [controlPulseAnsatz_def, zero_add, Fin.sum_univ_two, hpulse 0, hpulse 1,
    rabiRealCtrlMatrix_zero, rabiRealCtrlMatrix_one, ← realSchrodingerMatrix_smul,
    ← realSchrodingerMatrix_smul, ← realSchrodingerMatrix_add, rabiHamiltonian_eq_re_im]
  congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_im, mul_zero,
    sub_self, add_zero, Complex.add_im, Complex.mul_im, Complex.I_im, one_mul, zero_add]; ring
/-- Exact agreement of `controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis` with
`constMatrixDeriv (realSchrodingerMatrix (rabiHamiltonian (θ 0 + i θ 1)))`. -/
@[simp, grind =] theorem controlPulseAnsatzJet_rabi (t : ℝ) (θ : Fin 2 → ℝ) :
    controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis t θ =
      constMatrixDeriv
        (realSchrodingerMatrix (rabiHamiltonian ((θ 0 : ℂ) + Complex.I * (θ 1 : ℂ)))) := by
  ext i a b; rcases i with _ | i
  · rw [controlPulseAnsatzJet_zero, constMatrixDeriv_zero, controlPulseAnsatz_rabi]
  · rw [controlPulseAnsatzJet_succ, constMatrixDeriv_succ]
    have hc : ∀ m k : Fin 2, iteratedDeriv (i + 1) (rabiConstPulseBasis m k) t = 0 := fun m k ↦ by
      change iteratedDeriv (i + 1) (fun _ ↦ if m = k then (1 : ℝ) else 0) t = 0
      rw [iteratedDeriv_const]; simp
    simp [hc]
/-- Unconditional invertibility of `1 - hermiteLeftOp p p Δt` on the Rabi control-pulse jet. -/
theorem isUnit_one_sub_hermiteLeftOp_rabi (p : ℕ) (Δt t : ℝ) (θ : Fin 2 → ℝ) :
    IsUnit (1 - hermiteLeftOp p p Δt
      (controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis t θ)) := by
  rw [controlPulseAnsatzJet_rabi]
  exact isUnit_one_sub_hermiteLeftOp_of_isHermitian p Δt (rabiHamiltonian_isHermitian _)
/-- Multi-step Euclidean norm conservation along `hermiteForwardRollout` for constant skew-symmetric
`A_d`. -/
theorem sum_sq_hermiteForwardRollout_const_skewSymm {α : Type*} [Fintype α] [DecidableEq α]
    (p N_T : ℕ) (Δt : ℝ) {A_d : Matrix α α ℝ} (hA : A_dᵀ = -A_d) (w₀ : α → ℝ)
    (m : Fin (N_T + 1)) :
    ∑ a : α, (hermiteForwardRollout p p N_T Δt (fun _ ↦ constMatrixDeriv A_d) w₀ m a) ^ 2 =
      ∑ a : α, (w₀ a) ^ 2 := by
  have hfw : IsForwardStepTrajectory N_T (fun _ ↦ hermiteLeftOp p p Δt (constMatrixDeriv A_d))
      (fun _ ↦ hermiteRightOp p p Δt (constMatrixDeriv A_d)) w₀
      (hermiteForwardRollout p p N_T Δt (fun _ ↦ constMatrixDeriv A_d) w₀) := by
    rw [hermiteForwardRollout_def, isForwardStepTrajectory_iff_eq_forwardStepRollout N_T
      (fun _ ↦ isUnit_one_sub_hermiteLeftOp_of_skewSymm p Δt hA)]
  induction m using Fin.induction with
  | zero => rw [hfw.init]
  | succ n ih =>
    exact (sum_sq_eq_of_const_hermite_step_skewSymm p Δt hA (hfw.one_sub_mulVec n)).trans ih
/-- Exact discrete norm conservation across all `N_T` timesteps for the Rabi `(p, p)` rollout. -/
theorem sum_sq_hermiteForwardRollout_rabi (p N_T : ℕ) (Δt : ℝ) (θ : Fin 2 → ℝ)
    (w₀ : Fin 2 ⊕ Fin 2 → ℝ) (m : Fin (N_T + 1)) :
    ∑ a : Fin 2 ⊕ Fin 2,
        (hermiteForwardRollout p p N_T Δt
          (fun l ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
            (uniformGrid Δt l.val) θ) w₀ m a) ^ 2 = ∑ a : Fin 2 ⊕ Fin 2, (w₀ a) ^ 2 := by
  simp only [controlPulseAnsatzJet_rabi]
  exact sum_sq_hermiteForwardRollout_const_skewSymm p N_T Δt
    ((realSchrodingerMatrix_transpose_eq_neg_iff _).mpr (rabiHamiltonian_isHermitian _)) w₀ m
private lemma frobNormSq_gateForwardRollout_rabi (p N_T : ℕ) (Δt : ℝ) (θ : Fin 2 → ℝ)
    (m : Fin (N_T + 1)) :
    frobNormSq (realColsToComplexMatrix (Fin 2) (Fin 2)
      (hermiteGateForwardRollout p p N_T Δt
        (fun l ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
          (uniformGrid Δt l.val) θ) ((realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1) m)) = 2 := by
  rw [frobNormSq_def, Finset.sum_comm]
  have hcol : ∀ c : Fin 2, ∑ i : Fin 2, Complex.normSq (realColsToComplexMatrix (Fin 2) (Fin 2)
      (hermiteGateForwardRollout p p N_T Δt
        (fun l ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
          (uniformGrid Δt l.val) θ)
        ((realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1) m) i c) = 1 := fun c ↦ by
    have hsq := (sum_sq_complexToRealVec ((complexToRealVec (Fin 2)).symm
      (hermiteGateForwardRollout p p N_T Δt
        (fun l ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
          (uniformGrid Δt l.val) θ) ((realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1) m c))).symm
    rw [LinearEquiv.apply_symm_apply] at hsq
    simp only [realColsToComplexMatrix_apply, ← complexToRealVec_symm_apply]
    rw [hsq, hermiteGateForwardRollout_apply, sum_sq_hermiteForwardRollout_rabi]
    fin_cases c <;> simp [Fintype.sum_sum_type, Matrix.one_apply]
  rw [Fin.sum_univ_two, hcol 0, hcol 1]; norm_num
/-- Unconditional exact HOHO discrete-adjoint gradient theorem for both `generalizedInfidelity` and
`traceInfidelity` on the two-parameter Rabi gate problem. -/
theorem hasDerivAt_rabiGateInfidelity (p N_T : ℕ) (Δt : ℝ)
    (U_target : Matrix (Fin 2) (Fin 2) ℂ) (θ : Fin 2 → ℝ) (k : Fin 2) :
    let W₀ := (realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1
    let table := hohoQuantumGateTable p p N_T Δt U_target 0 0 0
      rabiRealCtrlMatrix rabiConstPulseBasis θ W₀
    let dJ := ∑ c : Fin 2, efficientTrajectoryGrad p p N_T (table c)
      (fun m ch r ↦ iteratedDeriv r (rabiConstPulseBasis ch k) (uniformGrid Δt m.val))
    HasDerivAt
      (fun s : ℝ ↦ generalizedInfidelity (realColsToComplexMatrix (Fin 2) (Fin 2)
        (hermiteGateForwardRollout p p N_T Δt
          (fun m ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
            (uniformGrid Δt m.val) (Function.update θ k s)) W₀ (Fin.last N_T))) U_target)
      dJ (θ k) ∧
    HasDerivAt
      (fun s : ℝ ↦ traceInfidelity (realColsToComplexMatrix (Fin 2) (Fin 2)
        (hermiteGateForwardRollout p p N_T Δt
          (fun m ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
            (uniformGrid Δt m.val) (Function.update θ k s)) W₀ (Fin.last N_T))) U_target)
      dJ (θ k) := by
  dsimp only
  have hgen := hasDerivAt_hohoQuantumGateObjective p p N_T Δt U_target 0 0 0
    rabiRealCtrlMatrix rabiConstPulseBasis θ ((realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1)
    (fun n ↦ isUnit_one_sub_hermiteLeftOp_rabi p Δt (uniformGrid Δt n.succ.val) θ) k
  simp only [gateDiscreteCost_quantumGateStageObjective_zero_guard] at hgen
  refine ⟨hgen, hgen.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)⟩
  dsimp only; rw [generalizedInfidelity_def, traceInfidelity_def,
    frobNormSq_gateForwardRollout_rabi]; norm_num
/-- Benchmark Rabi parameter vector `θ = ![Re Ω, Im Ω]` for `Ω = rabiBenchmarkOmega`. -/
def rabiBenchmarkTheta : Fin 2 → ℝ := ![rabiBenchmarkOmega.re, rabiBenchmarkOmega.im]
/-- Definitional expansion of `rabiBenchmarkTheta`. -/
theorem rabiBenchmarkTheta_def :
    rabiBenchmarkTheta = ![rabiBenchmarkOmega.re, rabiBenchmarkOmega.im] := rfl
@[simp, grind =] theorem rabiBenchmarkTheta_zero :
    rabiBenchmarkTheta 0 = rabiBenchmarkOmega.re := rfl
@[simp, grind =] theorem rabiBenchmarkTheta_one :
    rabiBenchmarkTheta 1 = rabiBenchmarkOmega.im := rfl
/-- Joint benchmark verification for the Rabi Hadamard gate-control experiment over `9.5` Rabi
periods (`1 ≤ p`, `1 ≤ N_T`). -/
theorem rabi_hadamard_benchmark_gradient_verification {p N_T : ℕ} (hp : 1 ≤ p) (hNT : 1 ≤ N_T) :
    let T := (9.5 : ℝ) * rabiPeriod rabiBenchmarkOmega
    let Δt := T / (N_T : ℝ)
    let W₀ := (realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1
    let A_grid := fun m : Fin (N_T + 1) ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix
      rabiConstPulseBasis (uniformGrid Δt m.val) rabiBenchmarkTheta
    let table := hohoQuantumGateTable p p N_T Δt hadamardGate 0 0 0
      rabiRealCtrlMatrix rabiConstPulseBasis rabiBenchmarkTheta W₀
    rabiBenchmarkTheta ≠ 0 ∧ 0 < Δt ∧ uniformGrid Δt N_T = T ∧
      0 < trajectoryGradMatvecCount p p (Fintype.card (Fin 2)) N_T ∧
      (∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p p Δt (A_grid n.succ))) ∧
      frobNormSq (realColsToComplexMatrix (Fin 2) (Fin 2)
        (hermiteGateForwardRollout p p N_T Δt A_grid W₀ (Fin.last N_T))) = 2 ∧
      ∀ k : Fin 2,
        HasDerivAt
          (fun s : ℝ ↦ traceInfidelity (realColsToComplexMatrix (Fin 2) (Fin 2)
            (hermiteGateForwardRollout p p N_T Δt
              (fun m ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
                (uniformGrid Δt m.val) (Function.update rabiBenchmarkTheta k s))
              W₀ (Fin.last N_T))) hadamardGate)
          (∑ c : Fin 2, efficientTrajectoryGrad p p N_T (table c)
            (fun m ch r ↦ iteratedDeriv r (rabiConstPulseBasis ch k) (uniformGrid Δt m.val)))
          (rabiBenchmarkTheta k) := by
  dsimp only
  have hθ_ne : rabiBenchmarkTheta ≠ 0 :=
    fun h0 ↦ rabiBenchmarkOmega_im_ne_zero (by simpa using congr_fun h0 1)
  have hΩ_ne : rabiBenchmarkOmega ≠ 0 := fun h0 ↦ rabiBenchmarkOmega_im_ne_zero (by simp [h0])
  have hT_pos : 0 < (9.5 : ℝ) * rabiPeriod rabiBenchmarkOmega :=
    mul_pos (by norm_num) (rabiPeriod_pos hΩ_ne)
  have hmv_pos : 0 < trajectoryGradMatvecCount p p (Fintype.card (Fin 2)) N_T := by
    rw [trajectoryGradMatvecCount_def, Fintype.card_fin]; exact Nat.mul_pos hNT (by omega)
  exact ⟨hθ_ne, div_pos hT_pos (by exact_mod_cast hNT), uniformGrid_div_self _ (by omega), hmv_pos,
    fun _ ↦ isUnit_one_sub_hermiteLeftOp_rabi p _ _ rabiBenchmarkTheta,
    frobNormSq_gateForwardRollout_rabi p N_T _ rabiBenchmarkTheta (Fin.last N_T),
    fun k ↦ (hasDerivAt_rabiGateInfidelity p N_T _ hadamardGate rabiBenchmarkTheta k).2⟩
end RabiBenchmarkHOHO

/-! ### 4. Benchmark 2: 160-Level Tripartite CNOT3 Gate Control with 270 B-Spline Parameters -/
section TripartiteCNOT3HOHO
/-- Real `320 × 320` Schrödinger drift generator of `cnot3RotatingDriftHamiltonian ξ ξ_cross`. -/
def cnot3RealDriftMatrix (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    Matrix ((∀ K : Fin 3, Fin (tripartiteLevels K)) ⊕ (∀ K : Fin 3, Fin (tripartiteLevels K)))
      ((∀ K : Fin 3, Fin (tripartiteLevels K)) ⊕ (∀ K : Fin 3, Fin (tripartiteLevels K))) ℝ :=
  realSchrodingerMatrix (cnot3RotatingDriftHamiltonian ξ ξ_cross)
/-- Definitional expansion of `cnot3RealDriftMatrix`. -/
theorem cnot3RealDriftMatrix_def (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    cnot3RealDriftMatrix ξ ξ_cross =
      realSchrodingerMatrix (cnot3RotatingDriftHamiltonian ξ ξ_cross) := rfl
/-- Skew-symmetry `(cnot3RealDriftMatrix ξ ξ_cross)ᵀ = -cnot3RealDriftMatrix ξ ξ_cross`. -/
theorem cnot3RealDriftMatrix_transpose_eq_neg (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    (cnot3RealDriftMatrix ξ ξ_cross)ᵀ = -cnot3RealDriftMatrix ξ ξ_cross :=
  (realSchrodingerMatrix_transpose_eq_neg_iff _).mpr
    (cnot3RotatingDriftHamiltonian_isHermitian ξ ξ_cross)
/-- Six-channel (`Fin 3 × Bool`) real `320 × 320` rotating-wave control generators for CNOT3. -/
def cnot3RealCtrlMatrix (ch : Fin 3 × Bool) :
    Matrix ((∀ K : Fin 3, Fin (tripartiteLevels K)) ⊕ (∀ K : Fin 3, Fin (tripartiteLevels K)))
      ((∀ K : Fin 3, Fin (tripartiteLevels K)) ⊕ (∀ K : Fin 3, Fin (tripartiteLevels K))) ℝ :=
  if ch.2 then realSchrodingerMatrix (Complex.I •
    (subsystemLowering tripartiteLevels ch.1 - (subsystemLowering tripartiteLevels ch.1)ᴴ))
  else realSchrodingerMatrix
    (subsystemLowering tripartiteLevels ch.1 + (subsystemLowering tripartiteLevels ch.1)ᴴ)
/-- Definitional expansion of `cnot3RealCtrlMatrix`. -/
theorem cnot3RealCtrlMatrix_def (ch : Fin 3 × Bool) : cnot3RealCtrlMatrix ch =
    if ch.2 then realSchrodingerMatrix (Complex.I •
      (subsystemLowering tripartiteLevels ch.1 - (subsystemLowering tripartiteLevels ch.1)ᴴ))
    else realSchrodingerMatrix
      (subsystemLowering tripartiteLevels ch.1 + (subsystemLowering tripartiteLevels ch.1)ᴴ) := rfl
@[simp, grind =] theorem cnot3RealCtrlMatrix_false (K : Fin 3) :
    cnot3RealCtrlMatrix (K, false) = realSchrodingerMatrix
      (subsystemLowering tripartiteLevels K + (subsystemLowering tripartiteLevels K)ᴴ) := rfl
@[simp, grind =] theorem cnot3RealCtrlMatrix_true (K : Fin 3) :
    cnot3RealCtrlMatrix (K, true) = realSchrodingerMatrix (Complex.I •
      (subsystemLowering tripartiteLevels K - (subsystemLowering tripartiteLevels K)ᴴ)) := rfl
/-- Skew-symmetry `(cnot3RealCtrlMatrix ch)ᵀ = -cnot3RealCtrlMatrix ch` for all `6` channels. -/
theorem cnot3RealCtrlMatrix_transpose_eq_neg (ch : Fin 3 × Bool) :
    (cnot3RealCtrlMatrix ch)ᵀ = -cnot3RealCtrlMatrix ch := by
  rcases ch with ⟨K, _ | _⟩
  · exact (realSchrodingerMatrix_transpose_eq_neg_iff _).mpr (add_conjTranspose_isHermitian _)
  · exact (realSchrodingerMatrix_transpose_eq_neg_iff _).mpr
      (I_smul_sub_conjTranspose_isHermitian _)
/-- Exact bridge between `controlPulseAnsatz` on `(cnot3RealDriftMatrix, cnot3RealCtrlMatrix)` and
`cnot3RotatingDriftHamiltonian + ∑_K rotatingWaveControlHamiltonian`. -/
theorem controlPulseAnsatz_cnot3_eq_realSchrodingerMatrix {P : Type*} [Fintype P]
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (ϕ : (Fin 3 × Bool) → P → ℝ → ℝ)
    (t : ℝ) (θ : P → ℝ) :
    controlPulseAnsatz (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ t θ =
      realSchrodingerMatrix (cnot3RotatingDriftHamiltonian ξ ξ_cross +
        ∑ K : Fin 3, rotatingWaveControlHamiltonian tripartiteLevels K
          (linearControlPulse (ϕ (K, false)) θ t) (linearControlPulse (ϕ (K, true)) θ t)) := by
  have hsum3 : ∀ f : Fin 3 →
      Matrix (∀ K, Fin (tripartiteLevels K)) (∀ K, Fin (tripartiteLevels K)) ℂ,
      realSchrodingerMatrix (∑ K : Fin 3, f K) = ∑ K : Fin 3, realSchrodingerMatrix (f K) :=
    fun f ↦ by simp only [Fin.sum_univ_three, realSchrodingerMatrix_add]
  rw [controlPulseAnsatz_def, cnot3RealDriftMatrix_def, Fintype.sum_prod_type,
    realSchrodingerMatrix_add, hsum3]
  congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Fintype.sum_bool, add_comm, cnot3RealCtrlMatrix_false, cnot3RealCtrlMatrix_true,
    ← realSchrodingerMatrix_smul, ← realSchrodingerMatrix_smul, ← realSchrodingerMatrix_add,
    rotatingWaveControlHamiltonian_def]
  congr 1; ext σ τ
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
/-- At zero control amplitude `θ = 0`, `controlPulseAnsatzJet` reduces to `constMatrixDeriv A_d`. -/
@[simp, grind =] theorem controlPulseAnsatzJet_zero_param {α M P : Type*} [Fintype M] [Fintype P]
    (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ) :
    controlPulseAnsatzJet A_d A_ctrl ϕ t 0 = constMatrixDeriv A_d := by
  ext i a b; rcases i with _ | i
  · rw [controlPulseAnsatzJet_zero, controlPulseAnsatz_zero_param, constMatrixDeriv_zero]
  · simp [controlPulseAnsatzJet_succ]
private lemma continuous_derivMatrix_of_continuous {X α : Type*} [TopologicalSpace X] [Fintype α]
    [DecidableEq α] {A_fam : X → ℕ → Matrix α α ℝ} {j : ℕ}
    (hA : ∀ i < j, Continuous (fun x ↦ A_fam x i)) :
    Continuous (fun x ↦ derivMatrix (A_fam x) j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases j with _ | j
    · simpa only [derivMatrix_zero] using continuous_const
    · rw [show (fun x ↦ derivMatrix (A_fam x) (j + 1)) = fun x ↦ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) • (A_fam x (j - i) * derivMatrix (A_fam x) i) from
        funext fun x ↦ derivMatrix_succ (A_fam x) j]
      refine continuous_finsetSum _ fun i hi ↦ ?_
      have hij : i < j + 1 := Finset.mem_range.mp hi
      exact ((hA (j - i) (by omega)).matrix_mul
        (ih i hij fun r hr ↦ hA r (by omega))).const_smul (j.choose i : ℝ)
private lemma exists_pos_ball_isUnit_hermiteLeftOp_of_skewSymm
    {α M P : Type*} [Fintype α] [DecidableEq α] [Fintype M] [Fintype P] (p N_T : ℕ) (Δt : ℝ)
    {A_d : Matrix α α ℝ} (hAd : A_dᵀ = -A_d) (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ : P → ℝ, (∀ k : P, |θ k| < ε) → ∀ n : Fin N_T,
      IsUnit (1 - hermiteLeftOp p p Δt
        (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ)) := by
  have hjet : ∀ (t : ℝ) (i : ℕ),
      Continuous (fun θ : P → ℝ ↦ controlPulseAnsatzJet A_d A_ctrl ϕ t θ i) := fun t i ↦ by
    refine continuous_matrix fun a b ↦ ?_
    simp only [controlPulseAnsatzJet_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact continuous_const.add (continuous_finsetSum _ fun _ _ ↦
      (continuous_finsetSum _ fun k _ ↦ (continuous_apply k).mul continuous_const).mul
        continuous_const)
  have hop : ∀ t : ℝ, Continuous
      (fun θ : P → ℝ ↦ 1 - hermiteLeftOp p p Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t θ)) :=
    fun t ↦ by
      rw [show (fun θ : P → ℝ ↦ 1 - hermiteLeftOp p p Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t θ))
          = fun θ ↦ ∑ j ∈ Finset.range (p + 1),
            ((-1 : ℝ) ^ j * (hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j) •
              derivMatrix (controlPulseAnsatzJet A_d A_ctrl ϕ t θ) j from
        funext fun _ ↦ one_sub_hermiteLeftOp_eq_sum p p Δt _]
      exact continuous_finsetSum _ fun j _ ↦
        (continuous_derivMatrix_of_continuous fun i _ ↦ hjet t i).const_smul
          ((-1 : ℝ) ^ j * (hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j)
  let detProd : (P → ℝ) → ℝ := fun θ ↦ ∏ n : Fin N_T,
    (1 - hermiteLeftOp p p Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ)).det
  have hcont : Continuous detProd :=
    continuous_finsetProd _ fun n _ ↦ (hop (uniformGrid Δt n.succ.val)).matrix_det
  have h0_ne : detProd 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ ↦ by
    rw [controlPulseAnsatzJet_zero_param]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_hermiteLeftOp_of_skewSymm p Δt hAd)).ne_zero
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hcont.continuousAt.eventually_ne h0_ne)
  refine ⟨ε, hε, fun θ hθ n ↦ ?_⟩
  have hmem : θ ∈ Metric.ball (0 : P → ℝ) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro k; simpa [Real.dist_0_eq_abs] using hθ k
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    ((Finset.prod_ne_zero_iff.mp (hball θ hmem)) n (Finset.mem_univ n)))
/-- Joint open-neighborhood non-vacuity for the 160-level tripartite CNOT3 optimal control problem:
there exists `ε > 0` such that on `{θ : P → ℝ | ∀ k, |θ k| < ε}`, every implicit step matrix is
invertible and the exact `|P|`-independent HOHO discrete-adjoint gradient theorem holds for
`cnot3InitialBasis`, `cnot3TargetGate`, and `tripartiteGuardMatrix`. -/
theorem exists_pos_ball_isUnit_cnot3_hermiteLeftOp {P : Type*} [Fintype P] [DecidableEq P]
    (p N_T : ℕ) (Δt : ℝ) (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (guardWeight : Fin (N_T + 1) → ℝ) (ϕ : (Fin 3 × Bool) → P → ℝ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ : P → ℝ, (∀ k : P, |θ k| < ε) →
      (∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p p Δt
        (controlPulseAnsatzJet (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ
          (uniformGrid Δt n.succ.val) θ))) ∧
      ∀ k : P,
        let J := quantumGateStageObjective N_T cnot3TargetGate tripartiteGuardMatrix guardWeight
        let W₀ := (realColsToComplexMatrix _ (Fin 4)).symm cnot3InitialBasis
        let table := hohoQuantumGateTable p p N_T Δt cnot3TargetGate tripartiteGuardMatrix
          guardWeight (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ θ W₀
        HasDerivAt
          (fun s : ℝ ↦ gateDiscreteCost N_T J (hermiteGateForwardRollout p p N_T Δt
            (fun m ↦ controlPulseAnsatzJet (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ
              (uniformGrid Δt m.val) (Function.update θ k s)) W₀))
          (∑ c : Fin 4, efficientTrajectoryGrad p p N_T (table c)
            (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val))) (θ k) := by
  obtain ⟨ε, hε, hunit⟩ := exists_pos_ball_isUnit_hermiteLeftOp_of_skewSymm p N_T Δt
    (cnot3RealDriftMatrix_transpose_eq_neg ξ ξ_cross) cnot3RealCtrlMatrix ϕ
  exact ⟨ε, hε, fun θ hθ ↦ ⟨hunit θ hθ, fun k ↦ hasDerivAt_hohoQuantumGateObjective p p N_T Δt
    cnot3TargetGate tripartiteGuardMatrix guardWeight (cnot3RealDriftMatrix ξ ξ_cross)
    cnot3RealCtrlMatrix ϕ θ ((realColsToComplexMatrix _ (Fin 4)).symm cnot3InitialBasis)
    (hunit θ hθ) k⟩⟩
/-- Carrier angular frequencies `{0, -2π ξ_{R1}, -2π ξ_{R2}}` (`K = 0`) and `{0, -2π ξ_1, -2π ξ_2}`
(`K = 1, 2`) for the tripartite CNOT3 B-spline ansatz. -/
def cnot3CarrierFreq (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (K f : Fin 3) : ℝ :=
  if f = 0 then 0 else if f = 1 then
    (if K = 0 then -2 * Real.pi * ξ_cross 1 0 else -2 * Real.pi * ξ 1)
  else (if K = 0 then -2 * Real.pi * ξ_cross 2 0 else -2 * Real.pi * ξ 2)
/-- Definitional expansion of `cnot3CarrierFreq`. -/
theorem cnot3CarrierFreq_def (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (K f : Fin 3) :
    cnot3CarrierFreq ξ ξ_cross K f = if f = 0 then 0 else if f = 1 then
      (if K = 0 then -2 * Real.pi * ξ_cross 1 0 else -2 * Real.pi * ξ 1)
    else (if K = 0 then -2 * Real.pi * ξ_cross 2 0 else -2 * Real.pi * ξ 2) := rfl
@[simp, grind =] theorem cnot3CarrierFreq_zero (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (K : Fin 3) : cnot3CarrierFreq ξ ξ_cross K 0 = 0 := rfl
/-- Explicit bijection `Fin 270 ≃ (Fin 3 × Bool) × Fin 3 × Fin 15` (`3 × 2 × 3 × 15 = 270`). -/
def cnot3ParamEquiv : Fin 270 ≃ (Fin 3 × Bool) × Fin 3 × Fin 15 :=
  (((Equiv.prodCongr ((Equiv.prodCongr (Equiv.refl (Fin 3)) finTwoEquiv.symm).trans finProdFinEquiv)
    (finProdFinEquiv : Fin 3 × Fin 15 ≃ Fin 45)).trans finProdFinEquiv).symm)
/-- Definitional expansion of `cnot3ParamEquiv`. -/
theorem cnot3ParamEquiv_def : cnot3ParamEquiv =
    (((Equiv.prodCongr
      ((Equiv.prodCongr (Equiv.refl (Fin 3)) finTwoEquiv.symm).trans finProdFinEquiv)
      (finProdFinEquiv : Fin 3 × Fin 15 ≃ Fin 45)).trans finProdFinEquiv).symm) := rfl
/-- Full `270`-parameter degree-`14` B-spline carrier-wave pulse basis on `[0, 550]`. -/
def cnot3BSplineBasis (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (ch : Fin 3 × Bool) (k : Fin 270) (t : ℝ) : ℝ :=
  let idx := cnot3ParamEquiv k
  if idx.1 = ch then
    Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t + (if ch.2 then -Real.pi / 2 else 0)) *
      BSpline.clampedBasis (BSpline.clampedUniformKnot 14 14 0 550) 14 14 idx.2.2.val t
  else 0
/-- Definitional expansion of `cnot3BSplineBasis`. -/
theorem cnot3BSplineBasis_def (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (ch : Fin 3 × Bool) (k : Fin 270) (t : ℝ) :
    cnot3BSplineBasis ξ ξ_cross ch k t = let idx := cnot3ParamEquiv k
      if idx.1 = ch then Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t +
        (if ch.2 then -Real.pi / 2 else 0)) *
        BSpline.clampedBasis (BSpline.clampedUniformKnot 14 14 0 550) 14 14 idx.2.2.val t
      else 0 := rfl
/-- Decomposition of `linearControlPulse (cnot3BSplineBasis ξ ξ_cross ch)` into three degree-`14`
`bsplineCarrierPulse` envelopes on `[0, 550]`. -/
theorem linearControlPulse_cnot3BSplineBasis_eq_sum_bsplineCarrierPulse
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (ch : Fin 3 × Bool) (θ : Fin 270 → ℝ) (t : ℝ) :
    linearControlPulse (cnot3BSplineBasis ξ ξ_cross ch) θ t =
      ∑ f : Fin 3, bsplineCarrierPulse (BSpline.clampedUniformKnot 14 14 0 550) 14 14
        (cnot3CarrierFreq ξ ξ_cross ch.1 f) (if ch.2 then -Real.pi / 2 else 0)
        (fun i : Fin 15 ↦ θ (cnot3ParamEquiv.symm (ch, f, i))) t := by
  rw [linearControlPulse_def, ← cnot3ParamEquiv.symm.sum_comp]
  simp only [cnot3BSplineBasis_def, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ch]
  · simp only [↓reduceIte, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [bsplineCarrierPulse_def, bsplineEnvelope_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro ch' _ hne; simp [hne]
  · intro habs; exact False.elim (habs (Finset.mem_univ ch))
private lemma cnot3RealCtrlMatrix_zero_false_ne_zero : cnot3RealCtrlMatrix (0, false) ≠ 0 := by
  intro h0
  let σ₀ : ∀ K : Fin 3, Fin (tripartiteLevels K) := fun K ↦ ⟨0, by fin_cases K <;> decide⟩
  let τ₀ : ∀ K : Fin 3, Fin (tripartiteLevels K)
    | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩
  have hother : ∀ r : Fin 3, ¬r = 0 → σ₀ r = τ₀ r := fun r hr ↦ by
    fin_cases r
    · exact False.elim (hr rfl)
    · rfl
    · rfl
  have hentry := congr_fun (congr_fun h0 (Sum.inl σ₀)) (Sum.inr τ₀)
  simp only [cnot3RealCtrlMatrix_false, realSchrodingerMatrix_inl_inr, Matrix.add_apply,
    Matrix.conjTranspose_apply, subsystemLowering_apply, Matrix.zero_apply, quditLowering_apply,
    σ₀, τ₀] at hentry
  rw [ite_eq_left hother] at hentry; norm_num at hentry
/-- Concrete joint intended-domain inhabitation for the 160-level tripartite CNOT3 Order-`6`
(`p = 3`, `N_T = 5409`, `T = 550`, `Δt = 550 / 5409`) gate-design problem with `P = Fin 270`
degree-`14` B-spline carrier-wave parameters. -/
theorem exists_cnot3_bspline270_hoho_witness (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    {guardWeight : Fin 5410 → ℝ} (hguard : ∀ m : Fin 5410, 0 ≤ guardWeight m) :
    let Δt : ℝ := (550 : ℝ) / 5409
    let ϕ := cnot3BSplineBasis ξ ξ_cross
    let J := quantumGateStageObjective 5409 cnot3TargetGate tripartiteGuardMatrix guardWeight
    let W₀ := (realColsToComplexMatrix _ (Fin 4)).symm cnot3InitialBasis
    ∃ θ : Fin 270 → ℝ, θ ≠ 0 ∧ (∀ k : Fin 270, |θ k| ≤ (0.05 : ℝ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 550,
        (∀ ch : Fin 3 × Bool, ∀ f : Fin 3,
          |bsplineCarrierPulse (BSpline.clampedUniformKnot 14 14 0 550) 14 14
            (cnot3CarrierFreq ξ ξ_cross ch.1 f) (if ch.2 then -Real.pi / 2 else 0)
            (fun i : Fin 15 ↦ θ (cnot3ParamEquiv.symm (ch, f, i))) t| ≤ (0.05 : ℝ)) ∧
        controlPulseAnsatz (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ t θ ≠
          cnot3RealDriftMatrix ξ ξ_cross) ∧
      (∀ n : Fin 5409, IsUnit (1 - hermiteLeftOp 3 3 Δt
        (controlPulseAnsatzJet (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ
          (uniformGrid Δt n.succ.val) θ))) ∧
      trajectoryGradMatvecCount 3 3 (Fintype.card (Fin 3 × Bool)) 5409 = 5409 * 44 ∧
      (let A_grid := fun m : Fin 5410 ↦ controlPulseAnsatzJet (cnot3RealDriftMatrix ξ ξ_cross)
        cnot3RealCtrlMatrix ϕ (uniformGrid Δt m.val) θ
       let table := hohoQuantumGateTable 3 3 5409 Δt cnot3TargetGate tripartiteGuardMatrix
         guardWeight (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ θ W₀
       0 ≤ gateDiscreteCost 5409 J (hermiteGateForwardRollout 3 3 5409 Δt A_grid W₀) ∧
       ∀ k : Fin 270,
         HasDerivAt
           (fun s : ℝ ↦ gateDiscreteCost 5409 J (hermiteGateForwardRollout 3 3 5409 Δt
             (fun m ↦ controlPulseAnsatzJet (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ
               (uniformGrid Δt m.val) (Function.update θ k s)) W₀))
           (∑ c : Fin 4, efficientTrajectoryGrad 3 3 5409 (table c)
             (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val))) (θ k)) := by
  dsimp only
  obtain ⟨ε, hε, hball⟩ := exists_pos_ball_isUnit_cnot3_hermiteLeftOp 3 5409
    ((550 : ℝ) / 5409) ξ ξ_cross guardWeight (cnot3BSplineBasis ξ ξ_cross)
  let δ : ℝ := min (ε / 2) 0.05
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_box : δ ≤ 0.05 := min_le_right _ _
  let θ : Fin 270 → ℝ := fun k ↦
    if (cnot3ParamEquiv k).1 = (0, false) ∧ (cnot3ParamEquiv k).2.1 = 0 then δ else 0
  have hθ_box : ∀ k : Fin 270, |θ k| ≤ 0.05 := fun k ↦ by
    dsimp [θ]; split_ifs
    · rw [abs_of_pos hδ_pos]; exact hδ_box
    · rw [abs_zero]; norm_num
  obtain ⟨hunit, hgrad⟩ := hball θ fun k ↦ by
    dsimp [θ]; split_ifs
    · rwa [abs_of_pos hδ_pos]
    · rwa [abs_zero]
  refine ⟨θ, ?_, hθ_box, ?_, hunit, by rw [trajectoryGradMatvecCount_eq]; norm_num, ?_, hgrad⟩
  · intro h0
    have hk0 := congr_fun h0 (cnot3ParamEquiv.symm ((0, false), 0, 0))
    simp only [θ, Equiv.apply_symm_apply, and_self, ↓reduceIte, Pi.zero_apply] at hk0
    exact hδ_pos.ne' hk0
  · intro t ht
    have hk_lt :
        BSpline.clampedUniformKnot 14 14 0 550 14 < BSpline.clampedUniformKnot 14 14 0 550 15 := by
      rw [BSpline.clampedUniformKnot_of_le 14 14 0 550 le_rfl,
        BSpline.clampedUniformKnot_of_ge le_rfl 0 550 le_rfl]; norm_num
    have ht_knot : t ∈ Set.Icc (BSpline.clampedUniformKnot 14 14 0 550 14)
        (BSpline.clampedUniformKnot 14 14 0 550 15) := by
      rwa [BSpline.clampedUniformKnot_of_le 14 14 0 550 le_rfl,
        BSpline.clampedUniformKnot_of_ge le_rfl 0 550 le_rfl]
    refine ⟨fun ch f ↦ abs_bsplineCarrierPulse_le_of_mem_Icc
      (BSpline.monotone_clampedUniformKnot 14 14 (by norm_num)) hk_lt _ _
      (fun _ ↦ hθ_box _) ht_knot, fun h_eq ↦ ?_⟩
    have hpulse : ∀ ch : Fin 3 × Bool, linearControlPulse (cnot3BSplineBasis ξ ξ_cross ch) θ t =
        if ch = (0, false) then δ else 0 := fun ch ↦ by
      rw [linearControlPulse_cnot3BSplineBasis_eq_sum_bsplineCarrierPulse, Fin.sum_univ_three]
      by_cases hch : ch = (0, false)
      · subst hch; simp only [↓reduceIte, Bool.false_eq_true]
        have hf0 : bsplineCarrierPulse (BSpline.clampedUniformKnot 14 14 0 550) 14 14
            (cnot3CarrierFreq ξ ξ_cross 0 0) 0
            (fun i : Fin 15 ↦ θ (cnot3ParamEquiv.symm ((0, false), 0, i))) t = δ := by
          rw [show (fun i : Fin 15 ↦ θ (cnot3ParamEquiv.symm ((0, false), 0, i))) = fun _ ↦ δ from
            funext fun _ ↦ by simp [θ], bsplineCarrierPulse_def, cnot3CarrierFreq_zero, zero_mul,
            add_zero, Real.cos_zero, one_mul, bsplineEnvelope_const_eq
              (BSpline.monotone_clampedUniformKnot 14 14 (by norm_num)) hk_lt δ ht_knot]
        have hf : ∀ f : Fin 3, f ≠ 0 →
            (fun i : Fin 15 ↦ θ (cnot3ParamEquiv.symm ((0, false), f, i))) = 0 :=
          fun f hfne ↦ funext fun _ ↦ by simp [θ, hfne]
        rw [hf0, hf 1 (by decide), hf 2 (by decide), bsplineCarrierPulse_zero_param,
          bsplineCarrierPulse_zero_param, add_zero, add_zero]
      · simp only [hch, ↓reduceIte]
        have hf : ∀ f : Fin 3, (fun i : Fin 15 ↦ θ (cnot3ParamEquiv.symm (ch, f, i))) = 0 :=
          fun _ ↦ funext fun _ ↦ by simp [θ, hch]
        rw [hf 0, hf 1, hf 2]; simp
    rw [controlPulseAnsatz_def, Finset.sum_eq_single (0, false)
      (fun ch _ hne ↦ by rw [hpulse ch, ite_eq_right hne, zero_smul])
      (fun habs ↦ False.elim (habs (Finset.mem_univ _))), hpulse (0, false), ite_eq_left rfl]
      at h_eq
    exact cnot3RealCtrlMatrix_zero_false_ne_zero
      ((smul_eq_zero.mp (add_eq_left.mp h_eq)).resolve_left hδ_pos.ne')
  · rw [gateDiscreteCost_def]
    exact Finset.sum_nonneg fun m _ ↦ quantumGateStageObjective_nonneg
      cnot3TargetGate_conjTranspose_mul_self tripartiteGuardMatrix_posSemidef (hguard m) _
end TripartiteCNOT3HOHO

end Papers.arxiv_2505_09857
