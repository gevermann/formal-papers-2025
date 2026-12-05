module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_02866.StepConstrained

/-!
# Auxiliary Per-Step SDP, State-Feedback Recursion, and Markov Chance Bound

Formalization of the auxiliary per-step semidefinite program `\eqref{eq:stepBilinear-correction}`,
state-feedback gain recursion `\eqref{eq:state-initial0}`–`\eqref{eq:state-initial2}`, square
invertible tightness and uniqueness (`exists_tight_isMinOn_stepAuxSdp_of_isUnit_det`), and Remark 6
Markov chance-constraint bound (`markov_controlNormSq_gt_le_of_expectedStepCost`) from Section 5.D
of Balci and Bakolas, *Constrained Multi-Modal Density Control of Linear Systems via Covariance
Steering Theory* (`arXiv:2501.02866v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02866.stepStateCov`, `stepStateCov_zero`, `stepStateCov_last`,
  `stepAuxSdpFeasible`, `stepExtractedAuxPair`, `stepExtractedAuxPair_mem_stepAuxSdpFeasible`,
  `stepAuxSdpFeasible_nonempty`.
- `Papers.arxiv_2501_02866.closedLoopStepMat`, `closedLoopTransition`,
  `initialGainFromStepGains`, `gmmStepClosedLoopMat_initialGainFromStepGains`,
  `gmmPolicyKernel_of_tight_stepAuxSdp`, `exists_tight_isMinOn_stepAuxSdp_of_isUnit_det`.
- `Papers.arxiv_2501_02866.markov_controlNormSq_gt_le_of_expectedStepCost`.

## Source correspondence

- `\eqref{eq:state-initial0}`–`\eqref{eq:state-initial2}`, `\eqref{eq:stepBilinear-correction}`,
  Theorem 4: `stepStateCov`, `stepAuxSdpFeasible`,
  `stepExtractedAuxPair`, `closedLoopStepMat`, `closedLoopTransition`,
  `initialGainFromStepGains`, `gmmPolicyKernel_of_tight_stepAuxSdp`,
  `exists_tight_isMinOn_stepAuxSdp_of_isUnit_det`.
- Section 5.D, Remark 6: `markov_controlNormSq_gt_le_of_expectedStepCost`.
- Minor typographical slip resolved directly: line 843 writes `(\Sigma_i^k)^{-1}` for
  `(\Sigma_{i,j}^k)^{-1}` (`stepStateCov`).
-/

public section
noncomputable section

open Convexity MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2501_02866

section LocalHelpers

private lemma weightedNormSq_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (W : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq (c • W) v = c * weightedNormSq W v := by
  rw [weightedNormSq_def, weightedNormSq_def, toEuclideanLin, map_smul, LinearMap.smul_apply,
    inner_smul_right]

end LocalHelpers

/-! ### 1. Auxiliary Per-Step SDP and State-Feedback Gain Recursion -/

section StepAuxSdp

variable {N n m r q t : ℕ}

/-- Extracted single-step state covariance matrix
$\Sigma_{i,j}^k = \mathbf{P}_k^x \mathbf{\Sigma}_{i,j} (\mathbf{P}_k^x)^\top$. -/
def stepStateCov (S : StepBilinearVars N n m r q t) (i : Fin r) (j : Fin q)
    (k : Fin (N + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  projState N n k * S.b1.SigmaTraj i j * (projState N n k)ᵀ

theorem stepStateCov_def (S : StepBilinearVars N n m r q t) (i : Fin r) (j : Fin q)
    (k : Fin (N + 1)) :
    stepStateCov S i j k = projState N n k * S.b1.SigmaTraj i j * (projState N n k)ᵀ := by rfl

private lemma projState_zero_mul_huMat (sys : LinearDynamics N n m) :
    projState N n 0 * huMat sys = 0 := by
  ext a p; rw [Matrix.mul_apply]
  simp only [projState_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, huMat_apply, Fin.val_zero, not_lt_zero, Matrix.zero_apply]

private lemma projState_succ_mul_gammaMat (sys : LinearDynamics N n m) (k : Fin N) :
    projState N n k.succ * gammaMat sys = sys.A k * (projState N n k.castSucc * gammaMat sys) := by
  rw [projState_mul_gammaMat, projState_mul_gammaMat, Fin.val_succ, Fin.val_castSucc,
    stateTransition_succ_of_le sys (Nat.zero_le k.val) k.isLt]

private lemma projState_succ_mul_huMat (sys : LinearDynamics N n m) (k : Fin N) :
    projState N n k.succ * huMat sys =
      sys.A k * (projState N n k.castSucc * huMat sys) + sys.B k * projControl N m k := by
  ext a ⟨j, b⟩
  have h1 : (projState N n k.succ * huMat sys) a (j, b) = huMat sys (k.succ, a) (j, b) := by
    rw [Matrix.mul_apply]
    simp only [projState_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have h2 : (sys.A k * (projState N n k.castSucc * huMat sys)) a (j, b) =
      ∑ c : Fin n, sys.A k a c * huMat sys (k.castSucc, c) (j, b) := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_; congr 1
    rw [Matrix.mul_apply]
    simp only [projState_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have h3 : (sys.B k * projControl N m k) a (j, b) = if j = k then sys.B k a b else 0 := by
    rw [Matrix.mul_apply]; simp only [projControl_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  rw [Matrix.add_apply, h1, h2, h3]; simp only [huMat_apply, Fin.val_succ, Fin.val_castSucc]
  by_cases hlt : j.val < k.val
  · have hlt' : j.val < k.val + 1 := by omega
    have hne : j ≠ k := fun h ↦ by subst h; omega
    simp only [hlt, hlt', hne, ↓reduceIte, add_zero]
    rw [stateTransition_succ_of_le sys (Nat.succ_le_of_lt hlt) k.isLt, Matrix.mul_assoc,
      Matrix.mul_apply]
  · by_cases hjk : j = k
    · subst hjk; simp [stateTransition_self]
    · have hgt : ¬ j.val < k.val + 1 := by
        have hv : j.val ≠ k.val := fun hv ↦ hjk (Fin.ext hv); omega
      simp [hlt, hgt, hjk]

/-- Initial boundary value `stepStateCov S i j 0 = g₀.covs i` for feasible `S`. -/
theorem stepStateCov_zero {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
    {κ : Fin N → ℝ} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {S : StepBilinearVars N n m r q t} (hS : IsStepBilinearFeasible sys cost κ g₀ gd S)
    (i : Fin r) (j : Fin q) : stepStateCov S i j 0 = g₀.covs i := by
  obtain ⟨_, _, _, _, _, _, hSigTraj, _, _⟩ := isStepBilinearFeasible_iff.mp hS
  have hG0 : projState N n 0 * gammaMat sys = 1 := by
    rw [projState_mul_gammaMat, Fin.val_zero, stateTransition_self]
  have hH0 : projState N n 0 * huMat sys = 0 := projState_zero_mul_huMat sys
  have hGt : (gammaMat sys)ᵀ * (projState N n 0)ᵀ = 1 := by rw [← transpose_mul, hG0, transpose_one]
  have hHt : (huMat sys)ᵀ * (projState N n 0)ᵀ = 0 := by rw [← transpose_mul, hH0, transpose_zero]
  rw [stepStateCov_def, hSigTraj i j]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hGt, hHt, Matrix.mul_one,
    Matrix.mul_zero, add_zero]
  simp only [← Matrix.mul_assoc, hG0, hH0, Matrix.one_mul, Matrix.zero_mul, add_zero]

/-- Terminal boundary value `stepStateCov S i j (Fin.last N) = S.b1.SigmaN j` for feasible `S`. -/
theorem stepStateCov_last {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
    {κ : Fin N → ℝ} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {S : StepBilinearVars N n m r q t} (hS : IsStepBilinearFeasible sys cost κ g₀ gd S)
    (i : Fin r) (j : Fin q) : stepStateCov S i j (Fin.last N) = S.b1.SigmaN j := by
  obtain ⟨_, _, _, _, _, hSigN, hSigTraj, _, _⟩ := isStepBilinearFeasible_iff.mp hS
  have hGN := projState_last_mul_gammaMat sys; have hHN := projState_last_mul_huMat sys
  have hGNt : (gammaMat sys)ᵀ * (projState N n (Fin.last N))ᵀ = (stateTransition sys N 0)ᵀ := by
    rw [← transpose_mul, hGN]
  have hHNt : (huMat sys)ᵀ * (projState N n (Fin.last N))ᵀ = (bnMat sys)ᵀ := by
    rw [← transpose_mul, hHN]
  rw [stepStateCov_def, hSigTraj i j, hSigN i j]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hGNt, hHNt]
  simp only [← Matrix.mul_assoc, hGN, hHN]

/-- Feasible set of the auxiliary per-step SDP over `(M_k, Y_k)` steering `Sk` to `Sk1`. -/
def stepAuxSdpFeasible (sys : LinearDynamics N n m) (k : Fin N)
    (Sk Sk1 : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ) :=
  {p | Sk1 = sys.A k * Sk * (sys.A k)ᵀ + sys.A k * p.2ᵀ * (sys.B k)ᵀ +
         sys.B k * p.2 * (sys.A k)ᵀ + sys.B k * p.1 * (sys.B k)ᵀ ∧
       (Matrix.fromBlocks p.1 p.2 p.2ᵀ Sk).PosSemidef}

theorem stepAuxSdpFeasible_def (sys : LinearDynamics N n m) (k : Fin N)
    (Sk Sk1 : Matrix (Fin n) (Fin n) ℝ) :
    stepAuxSdpFeasible sys k Sk Sk1 =
      {p | Sk1 = sys.A k * Sk * (sys.A k)ᵀ + sys.A k * p.2ᵀ * (sys.B k)ᵀ +
             sys.B k * p.2 * (sys.A k)ᵀ + sys.B k * p.1 * (sys.B k)ᵀ ∧
           (Matrix.fromBlocks p.1 p.2 p.2ᵀ Sk).PosSemidef} := by rfl

@[simp, grind =]
theorem mem_stepAuxSdpFeasible_iff {sys : LinearDynamics N n m} {k : Fin N}
    {Sk Sk1 : Matrix (Fin n) (Fin n) ℝ}
    {p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ} :
    p ∈ stepAuxSdpFeasible sys k Sk Sk1 ↔
      Sk1 = sys.A k * Sk * (sys.A k)ᵀ + sys.A k * p.2ᵀ * (sys.B k)ᵀ +
        sys.B k * p.2 * (sys.A k)ᵀ + sys.B k * p.1 * (sys.B k)ᵀ ∧
      (Matrix.fromBlocks p.1 p.2 p.2ᵀ Sk).PosSemidef := by rfl

/-- Canonical single-step pair `(M_k, Y_k)` extracted by projecting
`(S.b1.Mctrl i j, S.b1.Yctrl i j)` onto step `k`. -/
def stepExtractedAuxPair (sys : LinearDynamics N n m) (S : StepBilinearVars N n m r q t)
    (i : Fin r) (j : Fin q) (k : Fin N) :
    Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ :=
  let Pu := projControl N m k
  let Hk := projState N n k.castSucc * huMat sys; let Gk := projState N n k.castSucc * gammaMat sys
  (Pu * S.b1.Mctrl i j * Puᵀ, Pu * S.b1.Mctrl i j * Hkᵀ + Pu * S.b1.Yctrl i j * Gkᵀ)

theorem stepExtractedAuxPair_def (sys : LinearDynamics N n m) (S : StepBilinearVars N n m r q t)
    (i : Fin r) (j : Fin q) (k : Fin N) :
    stepExtractedAuxPair sys S i j k =
      let Pu := projControl N m k
      let Hk := projState N n k.castSucc * huMat sys
      let Gk := projState N n k.castSucc * gammaMat sys
      (Pu * S.b1.Mctrl i j * Puᵀ, Pu * S.b1.Mctrl i j * Hkᵀ + Pu * S.b1.Yctrl i j * Gkᵀ) := by rfl

/-- For every feasible `S`, `stepExtractedAuxPair sys S i j k` belongs to
`stepAuxSdpFeasible sys k (stepStateCov S i j k.castSucc) (stepStateCov S i j k.succ)`. -/
theorem stepExtractedAuxPair_mem_stepAuxSdpFeasible {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : Fin N → ℝ} {g₀ : GaussianMixture r n}
    {gd : GaussianMixture t n} {S : StepBilinearVars N n m r q t}
    (hS : IsStepBilinearFeasible sys cost κ g₀ gd S) (i : Fin r) (j : Fin q) (k : Fin N) :
    stepExtractedAuxPair sys S i j k ∈
      stepAuxSdpFeasible sys k (stepStateCov S i j k.castSucc) (stepStateCov S i j k.succ) := by
  obtain ⟨_, _, _, _, _, _, hSigTraj, hVpsd, _⟩ := isStepBilinearFeasible_iff.mp hS
  let Pu := projControl N m k; let Px := projState N n k.castSucc
  let Hk := Px * huMat sys; let Gk := Px * gammaMat sys
  have hV := hVpsd i j
  have hM_symm : (S.b1.Mctrl i j).IsSymm :=
    isHermitian_iff_isSymm.mp (hV.submatrix Sum.inl).isHermitian
  have hSk_eq : stepStateCov S i j k.castSucc =
      Gk * g₀.covs i * Gkᵀ + Gk * (S.b1.Yctrl i j)ᵀ * Hkᵀ +
        Hk * S.b1.Yctrl i j * Gkᵀ + Hk * S.b1.Mctrl i j * Hkᵀ := by
    rw [stepStateCov_def, hSigTraj i j]
    simp only [Gk, Hk, Px, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [mem_stepAuxSdpFeasible_iff]; refine ⟨?_, ?_⟩
  · have hGk1 : projState N n k.succ * gammaMat sys = sys.A k * Gk :=
      projState_succ_mul_gammaMat sys k
    have hHk1 : projState N n k.succ * huMat sys = sys.A k * Hk + sys.B k * Pu :=
      projState_succ_mul_huMat sys k
    have hSk1_eq : stepStateCov S i j k.succ =
        (sys.A k * Gk) * g₀.covs i * (sys.A k * Gk)ᵀ +
          (sys.A k * Gk) * (S.b1.Yctrl i j)ᵀ * (sys.A k * Hk + sys.B k * Pu)ᵀ +
          (sys.A k * Hk + sys.B k * Pu) * S.b1.Yctrl i j * (sys.A k * Gk)ᵀ +
          (sys.A k * Hk + sys.B k * Pu) * S.b1.Mctrl i j * (sys.A k * Hk + sys.B k * Pu)ᵀ := by
      rw [stepStateCov_def, hSigTraj i j, ← hGk1, ← hHk1]
      simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hSk1_eq, hSk_eq, stepExtractedAuxPair_def]; dsimp only [Pu, Hk, Gk, Px]
    simp only [transpose_add, transpose_mul, transpose_transpose, hM_symm.eq, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]; abel
  · let F : Matrix (Fin m ⊕ Fin n) ((Fin N × Fin m) ⊕ Fin n) ℝ := Matrix.fromBlocks Pu 0 Hk Gk
    have hconj := hV.mul_mul_conjTranspose_same F
    have hblocks : F * Matrix.fromBlocks (S.b1.Mctrl i j) (S.b1.Yctrl i j)
        (S.b1.Yctrl i j)ᵀ (g₀.covs i) * Fᴴ =
        Matrix.fromBlocks (stepExtractedAuxPair sys S i j k).1
          (stepExtractedAuxPair sys S i j k).2
          (stepExtractedAuxPair sys S i j k).2ᵀ (stepStateCov S i j k.castSucc) := by
      dsimp only [F]; rw [hSk_eq, stepExtractedAuxPair_def]; dsimp only [Pu, Hk, Gk, Px]
      simp only [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_zero,
        fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, transpose_add,
        transpose_mul, transpose_transpose, hM_symm.eq, Matrix.add_mul, Matrix.mul_assoc]
      congr 1; abel
    rwa [hblocks] at hconj

/-- Nonemptiness of `stepAuxSdpFeasible` for every `(i, j, k)` along any feasible `S`. -/
theorem stepAuxSdpFeasible_nonempty {sys : LinearDynamics N n m} {cost : QuadraticCost N n m}
    {κ : Fin N → ℝ} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {S : StepBilinearVars N n m r q t} (hS : IsStepBilinearFeasible sys cost κ g₀ gd S)
    (i : Fin r) (j : Fin q) (k : Fin N) :
    (stepAuxSdpFeasible sys k (stepStateCov S i j k.castSucc)
      (stepStateCov S i j k.succ)).Nonempty :=
  ⟨stepExtractedAuxPair sys S i j k, stepExtractedAuxPair_mem_stepAuxSdpFeasible hS i j k⟩

/-- Single-step closed-loop state matrix $\tilde{A}_k = A_k + B_k K_k$. -/
def closedLoopStepMat (sys : LinearDynamics N n m) (K : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (k : Fin N) : Matrix (Fin n) (Fin n) ℝ := sys.A k + sys.B k * K k

theorem closedLoopStepMat_def (sys : LinearDynamics N n m) (K : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (k : Fin N) : closedLoopStepMat sys K k = sys.A k + sys.B k * K k := by rfl

/-- Cumulative closed-loop state transition matrix $\tilde{A}_{k-1} \cdots \tilde{A}_0$. -/
def closedLoopTransition (sys : LinearDynamics N n m) (K : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) : Matrix (Fin n) (Fin n) ℝ := stateTransition ⟨closedLoopStepMat sys K, sys.B⟩ k 0

theorem closedLoopTransition_def (sys : LinearDynamics N n m)
    (K : Fin N → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    closedLoopTransition sys K k = stateTransition ⟨closedLoopStepMat sys K, sys.B⟩ k 0 := by rfl

/-- Stacked initial-state feedback matrix $\mathbf{L}$ reconstructed from step gains `K k` via
$L_k = K_k \tilde{A}_{k-1} \cdots \tilde{A}_0$. -/
def initialGainFromStepGains (sys : LinearDynamics N n m)
    (K : Fin N → Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin N × Fin m) (Fin n) ℝ :=
  Matrix.of fun p j ↦ (K p.1 * closedLoopTransition sys K p.1.val) p.2 j

theorem initialGainFromStepGains_def (sys : LinearDynamics N n m)
    (K : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    initialGainFromStepGains sys K =
      Matrix.of (fun p j ↦ (K p.1 * closedLoopTransition sys K p.1.val) p.2 j) := by rfl

@[simp, grind =]
theorem projControl_mul_initialGainFromStepGains (sys : LinearDynamics N n m)
    (K : Fin N → Matrix (Fin m) (Fin n) ℝ) (k : Fin N) :
    projControl N m k * initialGainFromStepGains sys K =
      K k * closedLoopTransition sys K k.val := by
  ext a j; rw [Matrix.mul_apply]
  simp [projControl_apply, initialGainFromStepGains_def]

/-- Exact state-transition identity: `gmmStepClosedLoopMat` under `initialGainFromStepGains sys K`
equals `closedLoopTransition sys K k.val` at every `k : Fin (N + 1)`. -/
theorem gmmStepClosedLoopMat_initialGainFromStepGains (sys : LinearDynamics N n m)
    (K : Fin N → Matrix (Fin m) (Fin n) ℝ) (k : Fin (N + 1)) :
    gmmStepClosedLoopMat sys k (initialGainFromStepGains sys K) =
      closedLoopTransition sys K k.val := by
  induction k using Fin.induction with
  | zero =>
    rw [gmmStepClosedLoopMat_def, Fin.val_zero, stateTransition_self, projState_zero_mul_huMat,
      Matrix.zero_mul, add_zero, closedLoopTransition_def, stateTransition_self]
  | succ k ih =>
    have hrec : gmmStepClosedLoopMat sys k.succ (initialGainFromStepGains sys K) =
        sys.A k * gmmStepClosedLoopMat sys k.castSucc (initialGainFromStepGains sys K) +
          sys.B k * (projControl N m k * initialGainFromStepGains sys K) := by
      rw [gmmStepClosedLoopMat_def, gmmStepClosedLoopMat_def, ← projState_mul_gammaMat,
        ← projState_mul_gammaMat, projState_succ_mul_gammaMat, projState_succ_mul_huMat]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    rw [hrec, ih, projControl_mul_initialGainFromStepGains, Fin.val_castSucc, Fin.val_succ,
      closedLoopTransition_def, closedLoopTransition_def,
      stateTransition_succ_of_le _ (Nat.zero_le k.val) k.isLt]
    dsimp only; simp only [Fin.eta, closedLoopStepMat_def, Matrix.add_mul, Matrix.mul_assoc]

/-- **Tight Auxiliary SDP Deterministic Policy Reconstruction**: whenever `(MBar i j k, YBar i j k)`
is feasible for `stepAuxSdpFeasible`, tight (`MBar = YBar * Sk⁻¹ * YBarᵀ`) on positive-definite
`stepStateCov S i j k.castSucc`, and achieves control trace at most `stepExtractedAuxPair`, the
reconstructed gain `initialGainFromStepGains sys (fun k ↦ YBar i j k * Sk⁻¹)` yields a
deterministic-branch `gmmPolicyKernel` satisfying `IsStepCostGmmPolicyFeasible` and
`gmmWassersteinSq (stepTerminalGmm hS) gd ≤ stepBilinearObj S`. -/
theorem gmmPolicyKernel_of_tight_stepAuxSdp {sys : LinearDynamics N n m}
    {cost : QuadraticCost N n m} {κ : Fin N → ℝ} (hκ : ∀ k, 0 < κ k)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gd : GaussianMixture t n}
    {S : StepBilinearVars N n m r q t} (hS : IsStepBilinearFeasible sys cost κ g₀ gd S)
    (MBar : Fin r → Fin q → Fin N → Matrix (Fin m) (Fin m) ℝ)
    (YBar : Fin r → Fin q → Fin N → Matrix (Fin m) (Fin n) ℝ)
    (hSk_pos : ∀ i j (k : Fin N), (stepStateCov S i j k.castSucc).PosDef)
    (hmem : ∀ i j k, (MBar i j k, YBar i j k) ∈
      stepAuxSdpFeasible sys k (stepStateCov S i j k.castSucc) (stepStateCov S i j k.succ))
    (htight : ∀ i j k,
      MBar i j k = YBar i j k * (stepStateCov S i j k.castSucc)⁻¹ * (YBar i j k)ᵀ)
    (htrace : ∀ i j k, (cost.R k * MBar i j k).trace ≤
      (cost.R k * (stepExtractedAuxPair sys S i j k).1).trace) :
    let lam := extractModeTransition g₀ S.lamTilde
    let K := fun i j k ↦ YBar i j k * (stepStateCov S i j k.castSucc)⁻¹
    let LStar := fun i j ↦ initialGainFromStepGains sys (K i j)
    IsStepCostGmmPolicyFeasible sys cost κ g₀ (stepTerminalGmm hS)
        (gmmPolicyKernel g₀ lam S.b1.uBar LStar) ∧
      gmmWassersteinSq (stepTerminalGmm hS) gd ≤ stepBilinearObj S := by
  intro lam K LStar
  obtain ⟨hlamT, _, hmuN, _, _, _, _, _, hstep⟩ := isStepBilinearFeasible_iff.mp hS
  obtain ⟨hlam, hlam_mul⟩ := isRowStochastic_extractModeTransition hlamT
  have hcov_step (i : Fin r) (j : Fin q) (k : Fin (N + 1)) :
      closedLoopTransition sys (K i j) k.val * g₀.covs i *
        (closedLoopTransition sys (K i j) k.val)ᵀ = stepStateCov S i j k := by
    induction k using Fin.induction with
    | zero =>
      rw [Fin.val_zero, closedLoopTransition_def, stateTransition_self, Matrix.one_mul,
        transpose_one, Matrix.mul_one, stepStateCov_zero hS i j]
    | succ k ih =>
      let Sk := stepStateCov S i j k.castSucc
      have hSk_unit : IsUnit Sk.det := (isUnit_iff_isUnit_det _).mp (hSk_pos i j k).isUnit
      have hSk_symm : Sk.IsSymm := isHermitian_iff_isSymm.mp (hSk_pos i j k).isHermitian
      have hKSk : K i j k * Sk = YBar i j k := by
        dsimp only [K, Sk]; rw [Matrix.mul_assoc, nonsing_inv_mul _ hSk_unit, Matrix.mul_one]
      have hKM : K i j k * Sk * (K i j k)ᵀ = MBar i j k := by
        rw [hKSk]; dsimp only [K, Sk]
        rw [transpose_mul, transpose_nonsing_inv, hSk_symm.eq, htight i j k, Matrix.mul_assoc]
      have htr_succ : closedLoopTransition sys (K i j) k.succ.val =
          (sys.A k + sys.B k * K i j k) * closedLoopTransition sys (K i j) k.castSucc.val := by
        rw [Fin.val_succ, Fin.val_castSucc, closedLoopTransition_def, closedLoopTransition_def,
          stateTransition_succ_of_le _ (Nat.zero_le k.val) k.isLt]
        dsimp only; simp only [Fin.eta, closedLoopStepMat_def]
      calc closedLoopTransition sys (K i j) k.succ.val * g₀.covs i *
            (closedLoopTransition sys (K i j) k.succ.val)ᵀ
          = (sys.A k + sys.B k * K i j k) * Sk * (sys.A k + sys.B k * K i j k)ᵀ := by
              rw [htr_succ, transpose_mul]
              calc (sys.A k + sys.B k * K i j k) * closedLoopTransition sys (K i j) k.castSucc.val *
                    g₀.covs i * ((closedLoopTransition sys (K i j) k.castSucc.val)ᵀ *
                    (sys.A k + sys.B k * K i j k)ᵀ)
                  = (sys.A k + sys.B k * K i j k) *
                      (closedLoopTransition sys (K i j) k.castSucc.val * g₀.covs i *
                        (closedLoopTransition sys (K i j) k.castSucc.val)ᵀ) *
                      (sys.A k + sys.B k * K i j k)ᵀ := by simp only [Matrix.mul_assoc]
                _ = (sys.A k + sys.B k * K i j k) * Sk * (sys.A k + sys.B k * K i j k)ᵀ := by
                      rw [ih]
        _ = sys.A k * Sk * (sys.A k)ᵀ + sys.A k * (K i j k * Sk)ᵀ * (sys.B k)ᵀ +
              sys.B k * (K i j k * Sk) * (sys.A k)ᵀ +
              sys.B k * (K i j k * Sk * (K i j k)ᵀ) * (sys.B k)ᵀ := by
              simp only [transpose_add, transpose_mul, hSk_symm.eq, Matrix.add_mul,
                Matrix.mul_add, Matrix.mul_assoc]; abel
        _ = stepStateCov S i j k.succ := by rw [hKM, hKSk, ← (hmem i j k).1]
  have hweights : ∀ j : Fin q,
      (stepTerminalGmm hS).realWeights j = ∑ i : Fin r, g₀.realWeights i * lam i j := fun j ↦ by
    dsimp only [lam]; simp_rw [hlam_mul, stepTerminalGmm_realWeights]
    exact ((mem_transportPolytope_iff.mp hlamT).2.2 j).symm
  have hcovs : ∀ i : Fin r, ∀ j : Fin q, (stepTerminalGmm hS).covs j =
      gmmClosedLoopMat sys (LStar i j) * g₀.covs i * (gmmClosedLoopMat sys (LStar i j))ᵀ :=
    fun i j ↦ by
      rw [stepTerminalGmm_covs, ← stepStateCov_last hS i j, ← hcov_step i j (Fin.last N),
        ← gmmStepClosedLoopMat_last, gmmStepClosedLoopMat_initialGainFromStepGains, Fin.val_last]
  refine ⟨⟨isMarkovKernel_gmmPolicyKernel hg₀ hlam S.b1.uBar LStar,
    memLp_two_jointPolicyMeasure_gmmPolicyKernel hg₀ hlam S.b1.uBar LStar,
    terminalStateLaw_gmmPolicyKernel sys hg₀ hlam S.b1.uBar LStar hweights
      (fun i j ↦ by rw [stepTerminalGmm_means]; exact hmuN i j) hcovs,
    fun k ↦ ?_⟩, gmmWassersteinSq_le_stepBilinearObj hS⟩
  rw [expectedStepCost_gmmPolicyKernel_eq_stepExpectedAffineCost sys cost hg₀ hlam S.b1.uBar
    LStar k]
  have hle_ij (i : Fin r) (j : Fin q) :
      stepExpectedAffineCost sys cost k (g₀.means i) (g₀.covs i) (S.b1.uBar i j) (LStar i j) ≤
        κ k * stepConvexStageCost sys cost κ k (g₀.means i) (S.b1.uBar i j)
          (S.b1.Mctrl i j) (S.b1.SigmaTraj i j) := by
    let Pu := projControl N m k; let Px := projState N n k.castSucc
    let Sk := stepStateCov S i j k.castSucc
    have hSk_unit : IsUnit Sk.det := (isUnit_iff_isUnit_det _).mp (hSk_pos i j k).isUnit
    have hSk_symm : Sk.IsSymm := isHermitian_iff_isSymm.mp (hSk_pos i j k).isHermitian
    have hPuL : (Pu * LStar i j) * g₀.covs i * (Pu * LStar i j)ᵀ = MBar i j k := by
      dsimp only [Pu, LStar]
      rw [projControl_mul_initialGainFromStepGains, transpose_mul]
      calc K i j k * closedLoopTransition sys (K i j) k.val * g₀.covs i *
            ((closedLoopTransition sys (K i j) k.val)ᵀ * (K i j k)ᵀ)
          = K i j k * (closedLoopTransition sys (K i j) k.castSucc.val * g₀.covs i *
              (closedLoopTransition sys (K i j) k.castSucc.val)ᵀ) * (K i j k)ᵀ := by
              simp only [Fin.val_castSucc, Matrix.mul_assoc]
        _ = K i j k * Sk * (K i j k)ᵀ := by rw [hcov_step i j k.castSucc]
        _ = MBar i j k := by
              dsimp only [K, Sk]
              rw [Matrix.mul_assoc (YBar i j k), nonsing_inv_mul _ hSk_unit, Matrix.mul_one,
                transpose_mul, transpose_nonsing_inv, hSk_symm.eq, htight i j k, Matrix.mul_assoc]
    have hPxG : Px * (gammaMat sys + huMat sys * LStar i j) =
        closedLoopTransition sys (K i j) k.castSucc.val := by
      dsimp only [Px, LStar]
      rw [Matrix.mul_add, projState_mul_gammaMat, ← Matrix.mul_assoc, ← gmmStepClosedLoopMat_def,
        gmmStepClosedLoopMat_initialGainFromStepGains]
    have hstate_cov : (Px * (gammaMat sys + huMat sys * LStar i j)) * g₀.covs i *
        (Px * (gammaMat sys + huMat sys * LStar i j))ᵀ = Px * S.b1.SigmaTraj i j * Pxᵀ := by
      rw [hPxG, hcov_step i j k.castSucc, stepStateCov_def]
    have htr_u : (cost.R k * Pu * LStar i j * g₀.covs i * (LStar i j)ᵀ * Puᵀ).trace ≤
        (cost.R k * Pu * S.b1.Mctrl i j * Puᵀ).trace := by
      have h1 : cost.R k * Pu * LStar i j * g₀.covs i * (LStar i j)ᵀ * Puᵀ =
          cost.R k * ((Pu * LStar i j) * g₀.covs i * (Pu * LStar i j)ᵀ) := by
        simp only [transpose_mul, Matrix.mul_assoc]
      have h2 : cost.R k * Pu * S.b1.Mctrl i j * Puᵀ =
          cost.R k * (stepExtractedAuxPair sys S i j k).1 := by
        rw [stepExtractedAuxPair_def]; simp only [Pu, Matrix.mul_assoc]
      rw [h1, hPuL, h2]; exact htrace i j k
    have htr_x : (cost.Q k.castSucc * Px * (gammaMat sys + huMat sys * LStar i j) * g₀.covs i *
          (gammaMat sys + huMat sys * LStar i j)ᵀ * Pxᵀ).trace =
        (cost.Q k.castSucc * Px * S.b1.SigmaTraj i j * Pxᵀ).trace := by
      have h1 : cost.Q k.castSucc * Px * (gammaMat sys + huMat sys * LStar i j) * g₀.covs i *
          (gammaMat sys + huMat sys * LStar i j)ᵀ * Pxᵀ =
          cost.Q k.castSucc * ((Px * (gammaMat sys + huMat sys * LStar i j)) * g₀.covs i *
            (Px * (gammaMat sys + huMat sys * LStar i j))ᵀ) := by
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [h1, hstate_cov]; simp only [Matrix.mul_assoc]
    have hk_eq : κ k * stepConvexStageCost sys cost κ k (g₀.means i) (S.b1.uBar i j)
          (S.b1.Mctrl i j) (S.b1.SigmaTraj i j) =
        weightedNormSq (cost.R k) (Pu.toEuclideanLin (S.b1.uBar i j)) +
          (cost.R k * Pu * S.b1.Mctrl i j * Puᵀ).trace +
          weightedNormSq (cost.Q k.castSucc)
            (Px.toEuclideanLin ((gammaMat sys).toEuclideanLin (g₀.means i) +
              (huMat sys).toEuclideanLin (S.b1.uBar i j)) - cost.xRef k.castSucc) +
          (cost.Q k.castSucc * Px * S.b1.SigmaTraj i j * Pxᵀ).trace := by
      rw [stepConvexStageCost_def]; dsimp only [Pu, Px]
      simp only [weightedNormSq_smul_left, Matrix.smul_mul, trace_smul, smul_eq_mul,
        Matrix.mul_assoc]
      field_simp [(hκ k).ne']
    rw [stepExpectedAffineCost_def, hk_eq]
    dsimp only [Pu, Px] at htr_u htr_x ⊢; linarith [htr_u, htr_x]
  calc ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
        stepExpectedAffineCost sys cost k (g₀.means i) (g₀.covs i) (S.b1.uBar i j) (LStar i j)
      ≤ ∑ i : Fin r, ∑ j : Fin q, S.lamTilde i j *
          (κ k * stepConvexStageCost sys cost κ k (g₀.means i) (S.b1.uBar i j)
            (S.b1.Mctrl i j) (S.b1.SigmaTraj i j)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [hlam_mul i j]
          exact mul_le_mul_of_nonneg_left (hle_ij i j) ((mem_transportPolytope_iff.mp hlamT).1 i j)
    _ = κ k * ∑ i : Fin r, ∑ j : Fin q, S.lamTilde i j *
          stepConvexStageCost sys cost κ k (g₀.means i) (S.b1.uBar i j)
            (S.b1.Mctrl i j) (S.b1.SigmaTraj i j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ κ k * 1 := mul_le_mul_of_nonneg_left (hstep k) (hκ k).le
    _ = κ k := mul_one _

/-- **Automatic Tightness and Uniqueness on Square Nonsingular Systems**: when `n = m` and both
`sys.A k` and `sys.B k` are nonsingular with `Sk.PosDef` and `Sk1.PosDef`, `stepAuxSdpFeasible`
admits a unique global minimizer `(M, Y)` of `(fun q ↦ (cost.R k * q.1).trace)`, and it satisfies
`M = Y * Sk⁻¹ * Yᵀ`. -/
theorem exists_tight_isMinOn_stepAuxSdp_of_isUnit_det {sys : LinearDynamics N n n}
    (cost : QuadraticCost N n n) (k : Fin N) {Sk Sk1 : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit (sys.A k).det) (hB : IsUnit (sys.B k).det)
    (hSk : Sk.PosDef) (hSk1 : Sk1.PosDef) :
    ∃! p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      p ∈ stepAuxSdpFeasible sys k Sk Sk1 ∧
      IsMinOn (fun q ↦ (cost.R k * q.1).trace) (stepAuxSdpFeasible sys k Sk Sk1) p ∧
      p.1 = p.2 * Sk⁻¹ * p.2ᵀ := by
  open scoped Matrix.Norms.L2Operator in
  have hS0_psd : (CFC.sqrt Sk).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Sk)
  have hS1_psd : (CFC.sqrt Sk1).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Sk1)
  have hS0_gt : CFC.sqrt Sk * (CFC.sqrt Sk)ᵀ = Sk :=
    PosSemidef.sqrt_mul_transpose_sqrt hSk.posSemidef
  have hS1_gt : CFC.sqrt Sk1 * (CFC.sqrt Sk1)ᵀ = Sk1 :=
    PosSemidef.sqrt_mul_transpose_sqrt hSk1.posSemidef
  generalize hS0_def : CFC.sqrt Sk = S0 at hS0_psd hS0_gt
  generalize hS1_def : CFC.sqrt Sk1 = S1 at hS1_psd hS1_gt
  have hS0_symm : S0.IsSymm := isHermitian_iff_isSymm.mp hS0_psd.isHermitian
  have hS1_symm : S1.IsSymm := isHermitian_iff_isSymm.mp hS1_psd.isHermitian
  have hSk_symm : Sk.IsSymm := isHermitian_iff_isSymm.mp hSk.isHermitian
  have hSk1_symm : Sk1.IsSymm := isHermitian_iff_isSymm.mp hSk1.isHermitian
  have hR_symm : (cost.R k).IsSymm := isHermitian_iff_isSymm.mp (cost.posDef_R k).isHermitian
  have hS0_sq : S0 * S0 = Sk := by rwa [hS0_symm.eq] at hS0_gt
  have hS1_sq : S1 * S1 = Sk1 := by rwa [hS1_symm.eq] at hS1_gt
  have hSk_unit : IsUnit Sk.det := (isUnit_iff_isUnit_det _).mp hSk.isUnit
  have hSk1_unit : IsUnit Sk1.det := (isUnit_iff_isUnit_det _).mp hSk1.isUnit
  have hR_unit : IsUnit (cost.R k).det := (isUnit_iff_isUnit_det _).mp (cost.posDef_R k).isUnit
  have hS0_unit : IsUnit S0.det := isUnit_iff_ne_zero.mpr fun h0 ↦
    hSk_unit.ne_zero (by rw [← hS0_sq, det_mul, h0, zero_mul])
  have hS1_unit : IsUnit S1.det := isUnit_iff_ne_zero.mpr fun h0 ↦
    hSk1_unit.ne_zero (by rw [← hS1_sq, det_mul, h0, zero_mul])
  have hS0inv_symm : (S0⁻¹)ᵀ = S0⁻¹ := by rw [transpose_nonsing_inv, hS0_symm.eq]
  have hS1inv_symm : (S1⁻¹)ᵀ = S1⁻¹ := by rw [transpose_nonsing_inv, hS1_symm.eq]
  have hSk_inv : Sk⁻¹ = S0⁻¹ * S0⁻¹ := by
    have hmul : Sk * (S0⁻¹ * S0⁻¹) = 1 := by
      rw [← hS0_sq, Matrix.mul_assoc S0 S0, ← Matrix.mul_assoc S0 S0⁻¹,
        mul_nonsing_inv S0 hS0_unit, Matrix.one_mul, mul_nonsing_inv S0 hS0_unit]
    calc Sk⁻¹ = Sk⁻¹ * (Sk * (S0⁻¹ * S0⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = (Sk⁻¹ * Sk) * (S0⁻¹ * S0⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S0⁻¹ * S0⁻¹ := by rw [nonsing_inv_mul Sk hSk_unit, Matrix.one_mul]
  let Rtilde := ((sys.B k)⁻¹)ᵀ * cost.R k * (sys.B k)⁻¹
  have hRtilde_symm : Rtilde.IsSymm := by
    dsimp only [Rtilde]
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hR_symm.eq, Matrix.mul_assoc]
  let Ω := S1 * Rtilde * sys.A k * S0
  have hBinv_unit : IsUnit (sys.B k)⁻¹.det := (isUnit_nonsing_inv_det_iff).mpr hB
  have hΩ_unit : IsUnit Ω.det := by
    rw [isUnit_iff_ne_zero]; dsimp only [Ω, Rtilde]; simp only [det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hS1_unit.ne_zero
      (mul_ne_zero (mul_ne_zero hBinv_unit.ne_zero hR_unit.ne_zero) hBinv_unit.ne_zero))
      hA.ne_zero) hS0_unit.ne_zero
  obtain ⟨Q, hQtQ, hQset⟩ :=
    Matrix.exists_orthogonal_traceMaximizerSet_eq_singleton_of_det_ne_zero hΩ_unit.ne_zero
  have hQmem : Q ∈ Matrix.traceMaximizerSet Ω := hQset ▸ Set.mem_singleton Q
  rw [Matrix.mem_traceMaximizerSet_iff] at hQmem
  let toU (Y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    (sys.A k * S0 + sys.B k * Y * S0⁻¹)ᵀ * S1⁻¹
  let fromU (U : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    (sys.B k)⁻¹ * (S1 * Uᵀ - sys.A k * S0) * S0
  have hZ_of_toU (Y : Matrix (Fin n) (Fin n) ℝ) :
      S1 * (toU Y)ᵀ = sys.A k * S0 + sys.B k * Y * S0⁻¹ := by
    dsimp only [toU]; rw [transpose_mul, hS1inv_symm, transpose_transpose,
      ← Matrix.mul_assoc, mul_nonsing_inv S1 hS1_unit, Matrix.one_mul]
  have htoU_fromU (U : Matrix (Fin n) (Fin n) ℝ) : toU (fromU U) = U := by
    dsimp only [toU, fromU]
    have h1 : sys.B k * ((sys.B k)⁻¹ * (S1 * Uᵀ - sys.A k * S0) * S0) * S0⁻¹ =
        S1 * Uᵀ - sys.A k * S0 := by
      calc sys.B k * ((sys.B k)⁻¹ * (S1 * Uᵀ - sys.A k * S0) * S0) * S0⁻¹
          = (sys.B k * (sys.B k)⁻¹) * (S1 * Uᵀ - sys.A k * S0) * (S0 * S0⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = S1 * Uᵀ - sys.A k * S0 := by
              rw [mul_nonsing_inv _ hB, Matrix.one_mul, mul_nonsing_inv S0 hS0_unit, Matrix.mul_one]
    rw [h1, add_sub_cancel, transpose_mul, hS1_symm.eq, transpose_transpose, Matrix.mul_assoc,
      mul_nonsing_inv S1 hS1_unit, Matrix.mul_one]
  have hfromU_toU (Y : Matrix (Fin n) (Fin n) ℝ) : fromU (toU Y) = Y := by
    dsimp only [fromU]; rw [hZ_of_toU Y, add_sub_cancel_left]
    calc (sys.B k)⁻¹ * (sys.B k * Y * S0⁻¹) * S0 =
          ((sys.B k)⁻¹ * sys.B k) * Y * (S0⁻¹ * S0) := by simp only [Matrix.mul_assoc]
      _ = Y := by
          rw [nonsing_inv_mul _ hB, Matrix.one_mul, nonsing_inv_mul S0 hS0_unit, Matrix.mul_one]
  have hfeas_char (M Y : Matrix (Fin n) (Fin n) ℝ) :
      (M, Y) ∈ stepAuxSdpFeasible sys k Sk Sk1 ↔
        M = (sys.B k)⁻¹ * (Sk1 + sys.A k * Sk * (sys.A k)ᵀ -
          sys.A k * S0 * toU Y * S1 - S1 * (toU Y)ᵀ * S0 * (sys.A k)ᵀ) * ((sys.B k)⁻¹)ᵀ ∧
        ‖toU Y‖ ≤ 1 := by
    generalize hU_def : toU Y = U
    have hZ : sys.A k * S0 + sys.B k * Y * S0⁻¹ = S1 * Uᵀ := by rw [← hU_def, hZ_of_toU Y]
    have hZZt : S1 * Uᵀ * (S1 * Uᵀ)ᵀ =
        sys.A k * Sk * (sys.A k)ᵀ + sys.A k * Yᵀ * (sys.B k)ᵀ +
          sys.B k * Y * (sys.A k)ᵀ + sys.B k * (Y * Sk⁻¹ * Yᵀ) * (sys.B k)ᵀ := by
      rw [← hZ]
      simp only [transpose_add, transpose_mul, hS0_symm.eq, hS0inv_symm, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_assoc]
      have h1 : S0 * (S0 * (sys.A k)ᵀ) = Sk * (sys.A k)ᵀ := by rw [← Matrix.mul_assoc, hS0_sq]
      have h2 : S0 * (S0⁻¹ * (Yᵀ * (sys.B k)ᵀ)) = Yᵀ * (sys.B k)ᵀ := by
        rw [← Matrix.mul_assoc, mul_nonsing_inv S0 hS0_unit, Matrix.one_mul]
      have h3 : S0⁻¹ * (S0 * (sys.A k)ᵀ) = (sys.A k)ᵀ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul S0 hS0_unit, Matrix.one_mul]
      have h4 : S0⁻¹ * (S0⁻¹ * (Yᵀ * (sys.B k)ᵀ)) = Sk⁻¹ * (Yᵀ * (sys.B k)ᵀ) := by
        rw [← Matrix.mul_assoc, ← hSk_inv]
      rw [h1, h2, h3, h4]; abel
    have hBY : sys.B k * Y = S1 * Uᵀ * S0 - sys.A k * Sk := by
      have h0 : (sys.A k * S0 + sys.B k * Y * S0⁻¹) * S0 = S1 * Uᵀ * S0 := by rw [hZ]
      rw [Matrix.add_mul, Matrix.mul_assoc (sys.B k * Y), nonsing_inv_mul S0 hS0_unit,
        Matrix.mul_one, Matrix.mul_assoc (sys.A k) S0 S0, hS0_sq] at h0
      rw [← h0, add_sub_cancel_left]
    have hAYt : sys.A k * Yᵀ * (sys.B k)ᵀ =
        sys.A k * S0 * U * S1 - sys.A k * Sk * (sys.A k)ᵀ := by
      have ht : sys.A k * Yᵀ * (sys.B k)ᵀ = sys.A k * (sys.B k * Y)ᵀ := by
        rw [transpose_mul, Matrix.mul_assoc]
      rw [ht, hBY, transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
        hS0_symm.eq, hS1_symm.eq, hSk_symm.eq, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    have hlin : sys.A k * Sk * (sys.A k)ᵀ + sys.A k * Yᵀ * (sys.B k)ᵀ +
        sys.B k * Y * (sys.A k)ᵀ =
        -(sys.A k * Sk * (sys.A k)ᵀ) + sys.A k * S0 * U * S1 + S1 * Uᵀ * S0 * (sys.A k)ᵀ := by
      rw [hAYt, hBY, Matrix.sub_mul]; simp only [Matrix.mul_assoc]; abel
    have hM_rhs (M' : Matrix (Fin n) (Fin n) ℝ) :
        Sk1 = sys.A k * Sk * (sys.A k)ᵀ + sys.A k * Yᵀ * (sys.B k)ᵀ +
          sys.B k * Y * (sys.A k)ᵀ + sys.B k * M' * (sys.B k)ᵀ ↔
          M' = (sys.B k)⁻¹ * (Sk1 + sys.A k * Sk * (sys.A k)ᵀ -
            sys.A k * S0 * U * S1 - S1 * Uᵀ * S0 * (sys.A k)ᵀ) * ((sys.B k)⁻¹)ᵀ := by
      constructor
      · intro heq
        have hBM : sys.B k * M' * (sys.B k)ᵀ = Sk1 + sys.A k * Sk * (sys.A k)ᵀ -
            sys.A k * S0 * U * S1 - S1 * Uᵀ * S0 * (sys.A k)ᵀ := by rw [heq, hlin]; abel
        rw [← hBM]
        calc M' = ((sys.B k)⁻¹ * sys.B k) * M' * ((sys.B k)ᵀ * ((sys.B k)⁻¹)ᵀ) := by
              rw [nonsing_inv_mul _ hB, Matrix.one_mul, ← transpose_mul,
                nonsing_inv_mul _ hB, transpose_one, Matrix.mul_one]
          _ = (sys.B k)⁻¹ * (sys.B k * M' * (sys.B k)ᵀ) * ((sys.B k)⁻¹)ᵀ := by
              simp only [Matrix.mul_assoc]
      · rintro rfl
        have hBM : sys.B k * ((sys.B k)⁻¹ * (Sk1 + sys.A k * Sk * (sys.A k)ᵀ -
              sys.A k * S0 * U * S1 - S1 * Uᵀ * S0 * (sys.A k)ᵀ) * ((sys.B k)⁻¹)ᵀ) * (sys.B k)ᵀ =
            Sk1 + sys.A k * Sk * (sys.A k)ᵀ -
              sys.A k * S0 * U * S1 - S1 * Uᵀ * S0 * (sys.A k)ᵀ := by
          calc sys.B k * ((sys.B k)⁻¹ * (Sk1 + sys.A k * Sk * (sys.A k)ᵀ -
                  sys.A k * S0 * U * S1 - S1 * Uᵀ * S0 * (sys.A k)ᵀ) * ((sys.B k)⁻¹)ᵀ) *
                  (sys.B k)ᵀ
              = (sys.B k * (sys.B k)⁻¹) * (Sk1 + sys.A k * Sk * (sys.A k)ᵀ -
                  sys.A k * S0 * U * S1 - S1 * Uᵀ * S0 * (sys.A k)ᵀ) *
                  (((sys.B k)⁻¹)ᵀ * (sys.B k)ᵀ) := by simp only [Matrix.mul_assoc]
            _ = _ := by
                rw [mul_nonsing_inv _ hB, Matrix.one_mul, ← transpose_mul,
                  mul_nonsing_inv _ hB, transpose_one, Matrix.mul_one]
        rw [hBM, hlin]; abel
    have hschur_eq (heq : Sk1 = sys.A k * Sk * (sys.A k)ᵀ + sys.A k * Yᵀ * (sys.B k)ᵀ +
        sys.B k * Y * (sys.A k)ᵀ + sys.B k * M * (sys.B k)ᵀ) :
        stepSchurSlack Sk M Y = (sys.B k)⁻¹ * S1 * (1 - Uᵀ * U) * S1 * ((sys.B k)⁻¹)ᵀ := by
      have hBWB : sys.B k * stepSchurSlack Sk M Y * (sys.B k)ᵀ =
          Sk1 - S1 * Uᵀ * (S1 * Uᵀ)ᵀ := by
        rw [stepSchurSlack_def, Matrix.mul_sub, Matrix.sub_mul, heq, hZZt]; abel
      have hSk1_U : Sk1 - S1 * Uᵀ * (S1 * Uᵀ)ᵀ = S1 * (1 - Uᵀ * U) * S1 := by
        rw [← hS1_sq, transpose_mul, transpose_transpose, hS1_symm.eq]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      calc stepSchurSlack Sk M Y
          = ((sys.B k)⁻¹ * sys.B k) * stepSchurSlack Sk M Y *
              ((sys.B k)ᵀ * ((sys.B k)⁻¹)ᵀ) := by
              rw [nonsing_inv_mul _ hB, Matrix.one_mul, ← transpose_mul,
                nonsing_inv_mul _ hB, transpose_one, Matrix.mul_one]
        _ = (sys.B k)⁻¹ * (sys.B k * stepSchurSlack Sk M Y * (sys.B k)ᵀ) * ((sys.B k)⁻¹)ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (sys.B k)⁻¹ * S1 * (1 - Uᵀ * U) * S1 * ((sys.B k)⁻¹)ᵀ := by
              rw [hBWB, hSk1_U]; simp only [Matrix.mul_assoc]
    rw [mem_stepAuxSdpFeasible_iff, posSemidef_fromBlocks_iff_stepSchurSlack hSk]
    constructor
    · rintro ⟨heq, _, hW⟩
      refine ⟨(hM_rhs M).mp heq, ?_⟩
      rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
        conjTranspose_eq_transpose_of_trivial]
      have h1 : 1 - Uᵀ * U = (S1⁻¹ * sys.B k) * stepSchurSlack Sk M Y * (S1⁻¹ * sys.B k)ᴴ := by
        rw [hschur_eq heq, conjTranspose_eq_transpose_of_trivial, transpose_mul, hS1inv_symm]
        calc 1 - Uᵀ * U = (S1⁻¹ * S1) * (1 - Uᵀ * U) * (S1 * S1⁻¹) := by
              rw [nonsing_inv_mul S1 hS1_unit, Matrix.one_mul,
                mul_nonsing_inv S1 hS1_unit, Matrix.mul_one]
          _ = S1⁻¹ * (sys.B k * (sys.B k)⁻¹) * S1 * (1 - Uᵀ * U) * S1 *
                (((sys.B k)⁻¹)ᵀ * (sys.B k)ᵀ) * S1⁻¹ := by
              rw [mul_nonsing_inv _ hB, ← transpose_mul, mul_nonsing_inv _ hB, transpose_one]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = (S1⁻¹ * sys.B k) * ((sys.B k)⁻¹ * S1 * (1 - Uᵀ * U) * S1 * ((sys.B k)⁻¹)ᵀ) *
                ((sys.B k)ᵀ * S1⁻¹) := by simp only [Matrix.mul_assoc]
      rw [h1]; exact hW.mul_mul_conjTranspose_same (S1⁻¹ * sys.B k)
    · rintro ⟨hMeq, hnorm⟩
      have heq := (hM_rhs M).mpr hMeq
      have h1_psd : (1 - Uᵀ * U).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one U).mpr hnorm
      have hMsymm : M.IsSymm := by
        rw [hMeq, IsSymm]
        simp only [transpose_mul, transpose_sub, transpose_add, transpose_transpose,
          hSk1_symm.eq, hSk_symm.eq, hS0_symm.eq, hS1_symm.eq, Matrix.mul_assoc]
        congr 1; congr 1; simp only [← Matrix.mul_assoc]; abel
      refine ⟨heq, hMsymm, ?_⟩
      have hW_eq : stepSchurSlack Sk M Y =
          ((sys.B k)⁻¹ * S1) * (1 - Uᵀ * U) * ((sys.B k)⁻¹ * S1)ᴴ := by
        rw [hschur_eq heq, conjTranspose_eq_transpose_of_trivial, transpose_mul, hS1_symm.eq]
        simp only [Matrix.mul_assoc]
      rw [hW_eq]; exact h1_psd.mul_mul_conjTranspose_same ((sys.B k)⁻¹ * S1)
  have hobj_eq (M Y : Matrix (Fin n) (Fin n) ℝ)
      (hMeq : M = (sys.B k)⁻¹ * (Sk1 + sys.A k * Sk * (sys.A k)ᵀ -
        sys.A k * S0 * toU Y * S1 - S1 * (toU Y)ᵀ * S0 * (sys.A k)ᵀ) * ((sys.B k)⁻¹)ᵀ) :
      (cost.R k * M).trace =
        (Rtilde * (Sk1 + sys.A k * Sk * (sys.A k)ᵀ)).trace - 2 * (Ω * toU Y).trace := by
    generalize hU_def : toU Y = U at hMeq ⊢
    rw [hMeq]
    have hcyc (X : Matrix (Fin n) (Fin n) ℝ) :
        (cost.R k * ((sys.B k)⁻¹ * X * ((sys.B k)⁻¹)ᵀ)).trace = (Rtilde * X).trace := by
      calc (cost.R k * ((sys.B k)⁻¹ * X * ((sys.B k)⁻¹)ᵀ)).trace
          = ((cost.R k * ((sys.B k)⁻¹ * X)) * ((sys.B k)⁻¹)ᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (((sys.B k)⁻¹)ᵀ * (cost.R k * ((sys.B k)⁻¹ * X))).trace := trace_mul_comm _ _
        _ = (Rtilde * X).trace := by simp only [Rtilde, Matrix.mul_assoc]
    rw [hcyc]; simp only [Matrix.mul_sub, trace_sub]
    have ht1 : (Rtilde * (sys.A k * S0 * U * S1)).trace = (Ω * U).trace := by
      have h1 : Rtilde * (sys.A k * S0 * U * S1) = (Rtilde * sys.A k * S0 * U) * S1 := by
        simp only [Matrix.mul_assoc]
      rw [h1, trace_mul_comm (Rtilde * sys.A k * S0 * U) S1]; simp only [Ω, Matrix.mul_assoc]
    have ht2 : (Rtilde * (S1 * Uᵀ * S0 * (sys.A k)ᵀ)).trace = (Ω * U).trace := by
      rw [← trace_transpose (Rtilde * (S1 * Uᵀ * S0 * (sys.A k)ᵀ))]
      simp only [transpose_mul, transpose_transpose, hRtilde_symm.eq, hS0_symm.eq, hS1_symm.eq]
      have h1 : sys.A k * (S0 * (U * S1)) * Rtilde = (sys.A k * S0 * U * S1) * Rtilde := by
        simp only [Matrix.mul_assoc]
      rw [h1, trace_mul_comm (sys.A k * S0 * U * S1) Rtilde, ht1]
    rw [ht1, ht2]; ring
  let YStar := fromU Q; let MStar := YStar * Sk⁻¹ * YStarᵀ
  have htoU_Star : toU YStar = Q := htoU_fromU Q
  have hStar_feas : (MStar, YStar) ∈ stepAuxSdpFeasible sys k Sk Sk1 := by
    rw [hfeas_char, htoU_Star]
    refine ⟨?_, hQmem.1⟩
    have hY0 : YStar * S0⁻¹ = (sys.B k)⁻¹ * (S1 * Qᵀ - sys.A k * S0) := by
      dsimp only [YStar, fromU]
      rw [Matrix.mul_assoc, mul_nonsing_inv S0 hS0_unit, Matrix.mul_one]
    have hM0 : MStar = (YStar * S0⁻¹) * (YStar * S0⁻¹)ᵀ := by
      have htr : (YStar * S0⁻¹)ᵀ = S0⁻¹ * YStarᵀ := by rw [transpose_mul, hS0inv_symm]
      rw [htr]; dsimp only [MStar]; rw [hSk_inv]; simp only [Matrix.mul_assoc]
    rw [hM0, hY0]
    simp only [transpose_mul, transpose_sub, transpose_transpose, hS1_symm.eq, hS0_symm.eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have h1 : S1 * (Qᵀ * (Q * (S1 * ((sys.B k)⁻¹)ᵀ))) = Sk1 * ((sys.B k)⁻¹)ᵀ := by
      rw [← Matrix.mul_assoc Q S1, ← Matrix.mul_assoc Qᵀ (Q * S1), ← Matrix.mul_assoc Qᵀ Q S1,
        hQtQ, Matrix.one_mul, ← Matrix.mul_assoc S1 S1, hS1_sq]
    have h2 : S0 * (S0 * ((sys.A k)ᵀ * ((sys.B k)⁻¹)ᵀ)) =
        Sk * ((sys.A k)ᵀ * ((sys.B k)⁻¹)ᵀ) := by
      rw [← Matrix.mul_assoc, hS0_sq]
    rw [h1, h2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  have hStar_min : IsMinOn (fun q ↦ (cost.R k * q.1).trace) (stepAuxSdpFeasible sys k Sk Sk1)
      (MStar, YStar) := by
    rintro ⟨M, Y⟩ hMY
    obtain ⟨hM_eq, hU_norm⟩ := (hfeas_char M Y).mp hMY
    obtain ⟨hMStar_eq, _⟩ := (hfeas_char MStar YStar).mp hStar_feas
    change (cost.R k * MStar).trace ≤ (cost.R k * M).trace
    rw [hobj_eq MStar YStar hMStar_eq, hobj_eq M Y hM_eq, htoU_Star, hQmem.2]
    have habs := Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one (C := Ω) hU_norm
    linarith [(abs_le.mp habs).2]
  refine ⟨(MStar, YStar), ⟨hStar_feas, hStar_min, rfl⟩, ?_⟩
  rintro ⟨M, Y⟩ ⟨hMY_feas, hMY_min, _⟩
  obtain ⟨hM_eq, hU_norm⟩ := (hfeas_char M Y).mp hMY_feas
  obtain ⟨hMStar_eq, _⟩ := (hfeas_char MStar YStar).mp hStar_feas
  have hle : (cost.R k * M).trace ≤ (cost.R k * MStar).trace := hMY_min hStar_feas
  rw [hobj_eq M Y hM_eq, hobj_eq MStar YStar hMStar_eq, htoU_Star, hQmem.2] at hle
  have habs := Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one (C := Ω) hU_norm
  have hU_mem : toU Y ∈ Matrix.traceMaximizerSet Ω :=
    Matrix.mem_traceMaximizerSet_iff.mpr ⟨hU_norm, by linarith [(abs_le.mp habs).2]⟩
  rw [hQset, Set.mem_singleton_iff] at hU_mem
  have hY_eq : Y = YStar := by rw [← hfromU_toU Y, hU_mem]
  subst hY_eq; exact Prod.ext (hM_eq.trans hMStar_eq.symm) rfl

/-- **Markov Chance-Constraint Bridge** (Remark 6): if `expectedStepCost sys cost μ₀ π k ≤ κ_k`
and `(cost.R k - c • 1).PosSemidef` (`0 < c`), then under `jointPolicyMeasure μ₀ π`, the
probability of `uMaxSq < ‖unstackControl p.2 k‖ ^ 2` (`0 < uMaxSq`) is at most
`κ_k / (c * uMaxSq)`. -/
theorem markov_controlNormSq_gt_le_of_expectedStepCost (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ₀]
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsFiniteKernel π] (hLp : MemLp id 2 (jointPolicyMeasure μ₀ π))
    (k : Fin N) {κ_k : ℝ} (hstep : expectedStepCost sys cost μ₀ π k ≤ κ_k)
    {c : ℝ} (hc : 0 < c) (hR : (cost.R k - c • 1).PosSemidef)
    {uMaxSq : ℝ} (hu : 0 < uMaxSq) :
    ((jointPolicyMeasure μ₀ π) {p | uMaxSq < ‖unstackControl p.2 k‖ ^ 2}).toReal ≤
      κ_k / (c * uMaxSq) := by
  have hfin : IsFiniteMeasure (jointPolicyMeasure μ₀ π) := by
    rw [jointPolicyMeasure_def]; infer_instance
  let ν := jointPolicyMeasure μ₀ π
  let f (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m)) :=
    stepCost cost k (stateTraj sys p.1 (unstackControl p.2) k.castSucc) (unstackControl p.2 k)
  have hf_int : Integrable f ν := integrable_stepCost_of_memLp_two sys cost μ₀ π hLp k
  have hf_nn : 0 ≤ᵐ[ν] f := Filter.Eventually.of_forall fun p ↦ stepCost_nonneg cost k _ _
  have hsub : {p | uMaxSq < ‖unstackControl p.2 k‖ ^ 2} ⊆ {p | c * uMaxSq ≤ f p} := by
    intro p hp
    change uMaxSq < ‖unstackControl p.2 k‖ ^ 2 at hp
    change c * uMaxSq ≤ f p
    let u := unstackControl p.2 k
    have hdiff_nn : 0 ≤ weightedNormSq (cost.R k - c • 1) u := weightedNormSq_nonneg hR u
    have hdiff_eq : weightedNormSq (cost.R k - c • 1) u =
        weightedNormSq (cost.R k) u - c * ‖u‖ ^ 2 := by
      rw [weightedNormSq_def, weightedNormSq_def, toEuclideanLin, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right, inner_smul_right,
        toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
    have hQ_nn := weightedNormSq_nonneg (cost.posSemidef_Q k.castSucc)
      (stateTraj sys p.1 (unstackControl p.2) k.castSucc - cost.xRef k.castSucc)
    have hcu : c * uMaxSq ≤ c * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hp.le hc.le
    dsimp only [f]; rw [stepCost_def]; linarith
  have hmono : (ν {p | uMaxSq < ‖unstackControl p.2 k‖ ^ 2}).toReal ≤
      ν.real {p | c * uMaxSq ≤ f p} := by
    rw [Measure.real_def]; exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hf_nn hf_int (c * uMaxSq)
  have hprod_pos : 0 < c * uMaxSq := mul_pos hc hu
  rw [le_div_iff₀' hprod_pos]
  calc (c * uMaxSq) * (ν {p | uMaxSq < ‖unstackControl p.2 k‖ ^ 2}).toReal
      ≤ (c * uMaxSq) * ν.real {p | c * uMaxSq ≤ f p} :=
          mul_le_mul_of_nonneg_left hmono hprod_pos.le
    _ ≤ ∫ p, f p ∂ν := hmarkov
    _ = expectedStepCost sys cost μ₀ π k := by rw [expectedStepCost_def]
    _ ≤ κ_k := hstep

end StepAuxSdp

end Papers.arxiv_2501_02866

end
end
