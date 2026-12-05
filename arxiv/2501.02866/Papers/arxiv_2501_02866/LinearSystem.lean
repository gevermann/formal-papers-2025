module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Linear Dynamical Systems, Stacked Trajectory Operators, and Quadratic Costs

Formalization of the discrete-time linear dynamical system, controllability Gramian, stacked
trajectory and block-selector operators, and quadratic state-input cost functionals from Section 2,
Section 3, and Section 5.D of Balci and Bakolas, *Constrained Multi-Modal Density Control of Linear
Systems via Covariance Steering Theory* (`arXiv:2501.02866v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02866.LinearDynamics`, `stateTraj`, `stateTransition`,
  `stateTransition_mul`, `stateTraj_eq_stateTransition_add_sum`.
- `Papers.arxiv_2501_02866.controllabilityGramian`, `LinearDynamics.IsControllable`,
  `isControllable_iff_posDef`.
- `Papers.arxiv_2501_02866.stackControl`, `unstackControl`, `stackState`, `unstackState`,
  `projState`, `projControl`, `gammaMat`, `huMat`, `bnMat`, `bnMat_mul_transpose`,
  `stackState_stateTraj`, `stateTraj_last`, `dim_le_mul_of_isControllable`,
  `surjective_bnMat_mulVecLin_of_isControllable`.
- `Papers.arxiv_2501_02866.QuadraticCost`, `weightedNormSq`, `stepCost`, `terminalCost`,
  `totalCost`, `rStack`, `qStack`, `xRefStack`, `totalCost_eq_stacked`, `stepCost_eq_proj`.

## Source correspondence

- `\eqref{eq:linear-system-eq}`: `LinearDynamics`, `stateTraj`, `stateTraj_zero`, `stateTraj_succ`,
  `stateTraj_eq_stateTransition_add_sum`.
- `\label{assumption:linear-controllable}`, `\eqref{eq:ctrl-gram-def}`: `stateTransition`,
  `controllabilityGramian`, `LinearDynamics.IsControllable`, `isControllable_iff_posDef`.
- `\eqref{eq:quadratic-cost-definition}`: `QuadraticCost`, `weightedNormSq`, `stepCost`,
  `terminalCost`, `totalCost`.
- `\eqref{eq:Hu-def}`, `\eqref{eq:concat-dynamics}`: `gammaMat`, `huMat`, `bnMat`,
  `bnMat_mul_transpose`, `stackState_stateTraj`, `stateTraj_last`.
- `\eqref{eq:h_func_def}`: `projState`, `projControl`, `stepCost_eq_proj`.

## Formalization notes

None (minor subscript typo in line 195 writing $x'_k$ instead of $x'_N$ in $J_N(x_N)$ is resolved
by using `cost.xRef (Fin.last N)` matching the commented display on line 190 and stacked vector
$\mathbf{X'} = \mathrm{vertcat}(x'_0, \dots, x'_N)$ on line 312).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2501_02866

/-! ### 1. Discrete-Time Linear System, State Trajectory, and State Transition Matrix -/

/-- Finite-horizon discrete-time linear system matrices `(A_k, B_k)_{k=0}^{N-1}` for the state
recursion $x_{k+1} = A_k x_k + B_k u_k$ on `EuclideanSpace ℝ (Fin n)` with inputs in
`EuclideanSpace ℝ (Fin m)`. -/
@[ext]
structure LinearDynamics (N n m : ℕ) where
  /-- State transition matrices $A_k \in \mathbb{R}^{n \times n}$ at each step `k : Fin N`. -/
  A : Fin N → Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrices $B_k \in \mathbb{R}^{n \times m}$ at each step `k : Fin N`. -/
  B : Fin N → Matrix (Fin n) (Fin m) ℝ

section Dynamics

variable {N n m : ℕ}

/-- State trajectory `Fin (N + 1) → EuclideanSpace ℝ (Fin n)` generated from initial state `x₀`
and control input sequence `u` via $x_{k+1} = A_k x_k + B_k u_k$. -/
def stateTraj (sys : LinearDynamics N n m) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) : Fin (N + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.induction x₀ fun k xk ↦ (sys.A k).toEuclideanLin xk + (sys.B k).toEuclideanLin (u k)

theorem stateTraj_def (sys : LinearDynamics N n m) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    stateTraj sys x₀ u = Fin.induction x₀
      (fun k xk ↦ (sys.A k).toEuclideanLin xk + (sys.B k).toEuclideanLin (u k)) := rfl

@[simp, grind =]
theorem stateTraj_zero (sys : LinearDynamics N n m) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) : stateTraj sys x₀ u 0 = x₀ :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem stateTraj_succ (sys : LinearDynamics N n m) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (k : Fin N) :
    stateTraj sys x₀ u k.succ =
      (sys.A k).toEuclideanLin (stateTraj sys x₀ u k.castSucc) +
        (sys.B k).toEuclideanLin (u k) :=
  Fin.induction_succ _ _ k

/-- Discrete-time state transition matrix $\Phi_{k_2, k_1} \in \mathbb{R}^{n \times n}$, equal to
`1` when `k₂ ≤ k₁` and recursively multiplying on the left by $A_{k_2 - 1}$ (extended by `1` beyond
the horizon `N`) when `k₁ < k₂`. -/
def stateTransition (sys : LinearDynamics N n m) : ℕ → ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | k + 1, k₁ =>
    if k + 1 ≤ k₁ then 1
    else (if h : k < N then sys.A ⟨k, h⟩ else 1) * stateTransition sys k k₁

theorem stateTransition_def (sys : LinearDynamics N n m) (k₂ k₁ : ℕ) :
    stateTransition sys k₂ k₁ =
      if k₂ ≤ k₁ then 1
      else (if h : k₂ - 1 < N then sys.A ⟨k₂ - 1, h⟩ else 1) * stateTransition sys (k₂ - 1) k₁ := by
  cases k₂ <;> simp [stateTransition]

/-- Whenever `k₂ ≤ k₁`, `stateTransition sys k₂ k₁` equals the identity matrix. -/
theorem stateTransition_of_le (sys : LinearDynamics N n m) {k₂ k₁ : ℕ} (h : k₂ ≤ k₁) :
    stateTransition sys k₂ k₁ = 1 := by
  rw [stateTransition_def]; simp [h]

@[simp, grind =]
theorem stateTransition_self (sys : LinearDynamics N n m) (k : ℕ) : stateTransition sys k k = 1 :=
  stateTransition_of_le sys le_rfl

/-- Left-multiplication recurrence $\Phi_{k+1, k_1} = A_k \Phi_{k, k_1}$ for `k₁ ≤ k < N`. -/
theorem stateTransition_succ_of_le (sys : LinearDynamics N n m) {k₁ k : ℕ}
    (h : k₁ ≤ k) (hk : k < N) :
    stateTransition sys (k + 1) k₁ = sys.A ⟨k, hk⟩ * stateTransition sys k k₁ := by
  have hnot : ¬ k + 1 ≤ k₁ := by omega
  simp [stateTransition, hnot, hk]

/-- Semigroup law $\Phi_{k_3, k_2} \Phi_{k_2, k_1} = \Phi_{k_3, k_1}$ for `k₁ ≤ k₂ ≤ k₃ ≤ N`. -/
theorem stateTransition_mul (sys : LinearDynamics N n m) {k₁ k₂ k₃ : ℕ}
    (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ ≤ k₃) (h₃ : k₃ ≤ N) :
    stateTransition sys k₃ k₂ * stateTransition sys k₂ k₁ = stateTransition sys k₃ k₁ := by
  induction k₃, h₂₃ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkN : k < N := Nat.lt_of_succ_le h₃
    rw [stateTransition_succ_of_le sys hk hkN, stateTransition_succ_of_le sys (h₁₂.trans hk) hkN,
      Matrix.mul_assoc, ih (Nat.le_of_succ_le h₃)]

/-- Variation-of-constants formula expressing `stateTraj sys x₀ u k` via `stateTransition` for
every `k : Fin (N + 1)`. -/
theorem stateTraj_eq_stateTransition_add_sum (sys : LinearDynamics N n m)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)) (k : Fin (N + 1)) :
    stateTraj sys x₀ u k =
      (stateTransition sys k.val 0).toEuclideanLin x₀ +
        ∑ j : Fin N with j.val < k.val,
          (stateTransition sys k.val (j.val + 1) * sys.B j).toEuclideanLin (u j) := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [stateTraj_succ, ih, map_add, map_sum]
    have hinit : (sys.A k).toEuclideanLin
        ((stateTransition sys (Fin.castSucc k).val 0).toEuclideanLin x₀) =
        (stateTransition sys k.succ.val 0).toEuclideanLin x₀ := by
      rw [Fin.val_castSucc, Fin.val_succ, stateTransition_succ_of_le sys (Nat.zero_le k.val) k.isLt,
        Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hflt : ({j : Fin N | j.val < k.succ.val} : Finset (Fin N)) =
        insert k ({j : Fin N | j.val < k.val} : Finset (Fin N)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Finset.mem_insert,
        Fin.ext_iff]
      omega
    rw [hinit, Fin.val_castSucc, hflt, Finset.sum_insert (by simp)]
    have hdiag : (stateTransition sys k.succ.val (k.val + 1) * sys.B k).toEuclideanLin (u k) =
        (sys.B k).toEuclideanLin (u k) := by
      rw [Fin.val_succ, stateTransition_self, Matrix.one_mul]
    have hsum : ∑ j ∈ ({j : Fin N | j.val < k.val} : Finset (Fin N)),
          (sys.A k).toEuclideanLin
            ((stateTransition sys k.val (j.val + 1) * sys.B j).toEuclideanLin (u j)) =
        ∑ j ∈ ({j : Fin N | j.val < k.val} : Finset (Fin N)),
          (stateTransition sys k.succ.val (j.val + 1) * sys.B j).toEuclideanLin (u j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Fin.val_succ, stateTransition_succ_of_le sys (Nat.succ_le_of_lt hj) k.isLt,
        Matrix.mul_assoc, Matrix.toLpLin_mul 2 2 2 (sys.A k), LinearMap.comp_apply]
    rw [hdiag, hsum]; abel

/-- Continuity of the state evaluation `(x₀, u) ↦ stateTraj sys x₀ u k`. -/
@[fun_prop]
theorem continuous_stateTraj_apply (sys : LinearDynamics N n m) (k : Fin (N + 1)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin m)) ↦
      stateTraj sys p.1 p.2 k) := by
  induction k using Fin.induction with
  | zero => exact continuous_fst
  | succ k ih =>
    simp_rw [stateTraj_succ]
    exact ((sys.A k).toEuclideanLin.toContinuousLinearMap.continuous.comp ih).add
      ((sys.B k).toEuclideanLin.toContinuousLinearMap.continuous.comp
        ((continuous_apply k).comp continuous_snd))

/-! ### 2. Finite-Horizon Controllability Gramian -/

/-- Finite-horizon controllability Gramian
$\mathcal{G}_{N:0} = \sum_{k=0}^{N-1} \Phi_{N, k+1} B_k B_k^\top \Phi_{N, k+1}^\top$. -/
def controllabilityGramian (sys : LinearDynamics N n m) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin N,
    stateTransition sys N (k.val + 1) * sys.B k * (sys.B k)ᵀ *
      (stateTransition sys N (k.val + 1))ᵀ

theorem controllabilityGramian_def (sys : LinearDynamics N n m) :
    controllabilityGramian sys = ∑ k : Fin N,
      stateTransition sys N (k.val + 1) * sys.B k * (sys.B k)ᵀ *
        (stateTransition sys N (k.val + 1))ᵀ := rfl

/-- Positive semidefiniteness of `controllabilityGramian sys`. -/
theorem posSemidef_controllabilityGramian (sys : LinearDynamics N n m) :
    (controllabilityGramian sys).PosSemidef := by
  rw [controllabilityGramian_def]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  let M : Matrix (Fin n) (Fin m) ℝ := stateTransition sys N (k.val + 1) * sys.B k
  have hM : M * Mᴴ = stateTransition sys N (k.val + 1) * sys.B k * (sys.B k)ᵀ *
      (stateTransition sys N (k.val + 1))ᵀ := by
    simp [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← hM]
  exact Matrix.posSemidef_self_mul_conjTranspose M

/-- Hermitian symmetry of `controllabilityGramian sys`. -/
theorem isHermitian_controllabilityGramian (sys : LinearDynamics N n m) :
    (controllabilityGramian sys).IsHermitian :=
  (posSemidef_controllabilityGramian sys).isHermitian

/-- Symmetry of `controllabilityGramian sys`. -/
theorem isSymm_controllabilityGramian (sys : LinearDynamics N n m) :
    (controllabilityGramian sys).IsSymm := by
  simpa only [Matrix.isHermitian_iff_isSymm] using isHermitian_controllabilityGramian sys

/-- Finite-horizon controllability of `sys`: nonsingularity of `controllabilityGramian sys`. -/
def LinearDynamics.IsControllable (sys : LinearDynamics N n m) : Prop :=
  IsUnit (controllabilityGramian sys).det

theorem isControllable_def (sys : LinearDynamics N n m) :
    sys.IsControllable = IsUnit (controllabilityGramian sys).det := rfl

@[simp, grind =]
theorem isControllable_iff {sys : LinearDynamics N n m} :
    sys.IsControllable ↔ IsUnit (controllabilityGramian sys).det := Iff.rfl

/-- `sys` is controllable over horizon `N` if and only if `controllabilityGramian sys` is strictly
positive definite. -/
theorem isControllable_iff_posDef {sys : LinearDynamics N n m} :
    sys.IsControllable ↔ (controllabilityGramian sys).PosDef := by
  rw [isControllable_iff, ← Matrix.isUnit_iff_isUnit_det,
    (posSemidef_controllabilityGramian sys).posDef_iff_isUnit]

end Dynamics

/-! ### 3. Stacked Euclidean Spaces, Block Selectors, and Concatenated Dynamics -/

section StackedControl

variable {N m : ℕ}

/-- Vertical concatenation `U = [u_0; ...; u_{N-1}]` of a control sequence into
`EuclideanSpace ℝ (Fin N × Fin m)`. -/
def stackControl (u : Fin N → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin N × Fin m) :=
  WithLp.toLp 2 fun p ↦ (u p.1).ofLp p.2

theorem stackControl_def (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    stackControl u = WithLp.toLp 2 (fun p ↦ (u p.1).ofLp p.2) := rfl

@[simp, grind =]
theorem stackControl_apply (u : Fin N → EuclideanSpace ℝ (Fin m)) (p : Fin N × Fin m) :
    (stackControl u).ofLp p = (u p.1).ofLp p.2 := rfl

/-- Extraction of the step-`k` control input `u_k` from `U : EuclideanSpace ℝ (Fin N × Fin m)`. -/
def unstackControl (U : EuclideanSpace ℝ (Fin N × Fin m)) (k : Fin N) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ U.ofLp (k, j)

theorem unstackControl_def (U : EuclideanSpace ℝ (Fin N × Fin m)) (k : Fin N) :
    unstackControl U k = WithLp.toLp 2 (fun j ↦ U.ofLp (k, j)) := rfl

@[simp, grind =]
theorem unstackControl_apply (U : EuclideanSpace ℝ (Fin N × Fin m)) (k : Fin N) (j : Fin m) :
    (unstackControl U k).ofLp j = U.ofLp (k, j) := rfl

@[simp, grind =]
theorem unstackControl_stackControl (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    unstackControl (stackControl u) = u := by ext k j; rfl

@[simp, grind =]
theorem stackControl_unstackControl (U : EuclideanSpace ℝ (Fin N × Fin m)) :
    stackControl (unstackControl U) = U := by ext ⟨k, j⟩; rfl

@[simp]
theorem stackControl_zero : stackControl (0 : Fin N → EuclideanSpace ℝ (Fin m)) = 0 := by
  ext ⟨k, j⟩; rfl

/-- Linearity of `stackControl` under addition. -/
theorem stackControl_add (u v : Fin N → EuclideanSpace ℝ (Fin m)) :
    stackControl (u + v) = stackControl u + stackControl v := by ext ⟨k, j⟩; rfl

/-- Linearity of `stackControl` under subtraction. -/
theorem stackControl_sub (u v : Fin N → EuclideanSpace ℝ (Fin m)) :
    stackControl (u - v) = stackControl u - stackControl v := by ext ⟨k, j⟩; rfl

/-- Linearity of `stackControl` under scalar multiplication. -/
theorem stackControl_smul (c : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    stackControl (c • u) = c • stackControl u := by ext ⟨k, j⟩; rfl

@[simp]
theorem unstackControl_zero (k : Fin N) :
    unstackControl (0 : EuclideanSpace ℝ (Fin N × Fin m)) k = 0 := by ext j; rfl

/-- Linearity of `unstackControl` under addition. -/
theorem unstackControl_add (U V : EuclideanSpace ℝ (Fin N × Fin m)) (k : Fin N) :
    unstackControl (U + V) k = unstackControl U k + unstackControl V k := by ext j; rfl

/-- Linearity of `unstackControl` under subtraction. -/
theorem unstackControl_sub (U V : EuclideanSpace ℝ (Fin N × Fin m)) (k : Fin N) :
    unstackControl (U - V) k = unstackControl U k - unstackControl V k := by ext j; rfl

/-- Linearity of `unstackControl` under scalar multiplication. -/
theorem unstackControl_smul (c : ℝ) (U : EuclideanSpace ℝ (Fin N × Fin m)) (k : Fin N) :
    unstackControl (c • U) k = c • unstackControl U k := by ext j; rfl

/-- Continuity of `stackControl`. -/
@[fun_prop]
theorem continuous_stackControl : Continuous (stackControl (N := N) (m := m)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    (continuous_apply p.2).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply p.1)))

/-- Continuity of `unstackControl`. -/
@[fun_prop]
theorem continuous_unstackControl : Continuous (unstackControl (N := N) (m := m)) :=
  continuous_pi fun k ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    (continuous_apply (k, j)).comp (PiLp.continuous_ofLp 2 _))

/-- Continuity of step-`k` control extraction `U ↦ unstackControl U k`. -/
@[fun_prop]
theorem continuous_unstackControl_apply (k : Fin N) :
    Continuous (fun U : EuclideanSpace ℝ (Fin N × Fin m) ↦ unstackControl U k) :=
  (continuous_apply k).comp continuous_unstackControl

/-- Block control selector matrix $\mathbf{P}_k^u \in \mathbb{R}^{m \times Nm}$ whose `k`-th
$m \times m$ block is the identity and all other blocks vanish. -/
def projControl (N m : ℕ) (k : Fin N) : Matrix (Fin m) (Fin N × Fin m) ℝ :=
  Matrix.of fun j p ↦ if p = (k, j) then 1 else 0

theorem projControl_def (N m : ℕ) (k : Fin N) :
    projControl N m k = Matrix.of (fun j p ↦ if p = (k, j) then 1 else 0) := rfl

@[simp, grind =]
theorem projControl_apply (N m : ℕ) (k : Fin N) (j : Fin m) (p : Fin N × Fin m) :
    projControl N m k j p = if p = (k, j) then 1 else 0 := rfl

/-- Action of `projControl N m k` on stacked control `U` extracts `unstackControl U k`. -/
theorem toEuclideanLin_projControl (k : Fin N) (U : EuclideanSpace ℝ (Fin N × Fin m)) :
    (projControl N m k).toEuclideanLin U = unstackControl U k := by
  ext j; simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem toEuclideanLin_projControl_stackControl (k : Fin N)
    (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    (projControl N m k).toEuclideanLin (stackControl u) = u k := by
  rw [toEuclideanLin_projControl, unstackControl_stackControl]

end StackedControl

section StackedState

variable {N n : ℕ}

/-- Vertical concatenation `X = [x_0; ...; x_N]` of a state trajectory into
`EuclideanSpace ℝ (Fin (N + 1) × Fin n)`. -/
def stackState (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (N + 1) × Fin n) :=
  WithLp.toLp 2 fun p ↦ (x p.1).ofLp p.2

theorem stackState_def (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    stackState x = WithLp.toLp 2 (fun p ↦ (x p.1).ofLp p.2) := rfl

@[simp, grind =]
theorem stackState_apply (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (p : Fin (N + 1) × Fin n) : (stackState x).ofLp p = (x p.1).ofLp p.2 := rfl

/-- Extraction of the step-`k` state `x_k` from `X : EuclideanSpace ℝ (Fin (N + 1) × Fin n)`. -/
def unstackState (X : EuclideanSpace ℝ (Fin (N + 1) × Fin n)) (k : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ X.ofLp (k, i)

theorem unstackState_def (X : EuclideanSpace ℝ (Fin (N + 1) × Fin n)) (k : Fin (N + 1)) :
    unstackState X k = WithLp.toLp 2 (fun i ↦ X.ofLp (k, i)) := rfl

@[simp, grind =]
theorem unstackState_apply (X : EuclideanSpace ℝ (Fin (N + 1) × Fin n))
    (k : Fin (N + 1)) (i : Fin n) : (unstackState X k).ofLp i = X.ofLp (k, i) := rfl

@[simp, grind =]
theorem unstackState_stackState (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    unstackState (stackState x) = x := by ext k i; rfl

@[simp, grind =]
theorem stackState_unstackState (X : EuclideanSpace ℝ (Fin (N + 1) × Fin n)) :
    stackState (unstackState X) = X := by ext ⟨k, i⟩; rfl

@[simp]
theorem stackState_zero : stackState (0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) = 0 := by
  ext ⟨k, i⟩; rfl

/-- Linearity of `stackState` under addition. -/
theorem stackState_add (x y : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    stackState (x + y) = stackState x + stackState y := by ext ⟨k, i⟩; rfl

/-- Linearity of `stackState` under subtraction. -/
theorem stackState_sub (x y : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    stackState (x - y) = stackState x - stackState y := by ext ⟨k, i⟩; rfl

/-- Linearity of `stackState` under scalar multiplication. -/
theorem stackState_smul (c : ℝ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    stackState (c • x) = c • stackState x := by ext ⟨k, i⟩; rfl

/-- Continuity of `stackState`. -/
@[fun_prop]
theorem continuous_stackState : Continuous (stackState (N := N) (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    (continuous_apply p.2).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply p.1)))

/-- Continuity of `unstackState`. -/
@[fun_prop]
theorem continuous_unstackState : Continuous (unstackState (N := N) (n := n)) :=
  continuous_pi fun k ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (continuous_apply (k, i)).comp (PiLp.continuous_ofLp 2 _))

/-- Continuity of step-`k` state extraction `X ↦ unstackState X k`. -/
@[fun_prop]
theorem continuous_unstackState_apply (k : Fin (N + 1)) :
    Continuous (fun X : EuclideanSpace ℝ (Fin (N + 1) × Fin n) ↦ unstackState X k) :=
  (continuous_apply k).comp continuous_unstackState

/-- Block state selector matrix $\mathbf{P}_k^x \in \mathbb{R}^{n \times (N+1)n}$ whose `k`-th
$n \times n$ block is the identity and all other blocks vanish. -/
def projState (N n : ℕ) (k : Fin (N + 1)) : Matrix (Fin n) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.of fun i p ↦ if p = (k, i) then 1 else 0

theorem projState_def (N n : ℕ) (k : Fin (N + 1)) :
    projState N n k = Matrix.of (fun i p ↦ if p = (k, i) then 1 else 0) := rfl

@[simp, grind =]
theorem projState_apply (N n : ℕ) (k : Fin (N + 1)) (i : Fin n) (p : Fin (N + 1) × Fin n) :
    projState N n k i p = if p = (k, i) then 1 else 0 := rfl

/-- Action of `projState N n k` on stacked state `X` extracts `unstackState X k`. -/
theorem toEuclideanLin_projState (k : Fin (N + 1))
    (X : EuclideanSpace ℝ (Fin (N + 1) × Fin n)) :
    (projState N n k).toEuclideanLin X = unstackState X k := by
  ext i; simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem toEuclideanLin_projState_stackState (k : Fin (N + 1))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    (projState N n k).toEuclideanLin (stackState x) = x k := by
  rw [toEuclideanLin_projState, unstackState_stackState]

end StackedState

section StackedSystemMatrices

variable {N n m : ℕ}

/-- Stacked autonomous transition matrix
$\mathbf{\Gamma} = [\Phi_{0,0}; \Phi_{1,0}; \dots; \Phi_{N,0}] \in \mathbb{R}^{(N+1)n \times n}$. -/
def gammaMat (sys : LinearDynamics N n m) : Matrix (Fin (N + 1) × Fin n) (Fin n) ℝ :=
  Matrix.of fun p j ↦ stateTransition sys p.1.val 0 p.2 j

theorem gammaMat_def (sys : LinearDynamics N n m) :
    gammaMat sys = Matrix.of (fun p j ↦ stateTransition sys p.1.val 0 p.2 j) := rfl

@[simp, grind =]
theorem gammaMat_apply (sys : LinearDynamics N n m) (p : Fin (N + 1) × Fin n) (j : Fin n) :
    gammaMat sys p j = stateTransition sys p.1.val 0 p.2 j := rfl

/-- Strictly block-lower-triangular stacked input-to-state matrix
$\mathbf{H_u} \in \mathbb{R}^{(N+1)n \times Nm}$ with `(k, j)` block $\Phi_{k, j+1} B_j$ for `j < k`
and `0` otherwise. -/
def huMat (sys : LinearDynamics N n m) : Matrix (Fin (N + 1) × Fin n) (Fin N × Fin m) ℝ :=
  Matrix.of fun p q ↦
    if q.1.val < p.1.val then (stateTransition sys p.1.val (q.1.val + 1) * sys.B q.1) p.2 q.2
    else 0

theorem huMat_def (sys : LinearDynamics N n m) :
    huMat sys = Matrix.of (fun p q ↦
      if q.1.val < p.1.val then (stateTransition sys p.1.val (q.1.val + 1) * sys.B q.1) p.2 q.2
      else 0) := rfl

@[simp, grind =]
theorem huMat_apply (sys : LinearDynamics N n m)
    (p : Fin (N + 1) × Fin n) (q : Fin N × Fin m) :
    huMat sys p q =
      if q.1.val < p.1.val then (stateTransition sys p.1.val (q.1.val + 1) * sys.B q.1) p.2 q.2
      else 0 := rfl

/-- Terminal controllability block-row matrix
$\mathbf{B_N} = [\Phi_{N, 1} B_0, \dots, \Phi_{N, N} B_{N-1}] \in \mathbb{R}^{n \times Nm}$. -/
def bnMat (sys : LinearDynamics N n m) : Matrix (Fin n) (Fin N × Fin m) ℝ :=
  Matrix.of fun i q ↦ (stateTransition sys N (q.1.val + 1) * sys.B q.1) i q.2

theorem bnMat_def (sys : LinearDynamics N n m) :
    bnMat sys = Matrix.of (fun i q ↦ (stateTransition sys N (q.1.val + 1) * sys.B q.1) i q.2) :=
  rfl

@[simp, grind =]
theorem bnMat_apply (sys : LinearDynamics N n m) (i : Fin n) (q : Fin N × Fin m) :
    bnMat sys i q = (stateTransition sys N (q.1.val + 1) * sys.B q.1) i q.2 := rfl

/-- Factorization identity $\mathbf{B_N} \mathbf{B_N}^\top = \mathcal{G}_{N:0}$. -/
@[simp, grind =]
theorem bnMat_mul_transpose (sys : LinearDynamics N n m) :
    bnMat sys * (bnMat sys)ᵀ = controllabilityGramian sys := by
  ext i i'
  rw [Matrix.mul_apply, controllabilityGramian_def, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let M : Matrix (Fin n) (Fin m) ℝ := stateTransition sys N (k.val + 1) * sys.B k
  have hM : stateTransition sys N (k.val + 1) * sys.B k * (sys.B k)ᵀ *
      (stateTransition sys N (k.val + 1))ᵀ = M * Mᵀ := by
    simp [M, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hM, Matrix.mul_apply]
  simp [M, bnMat_apply]

/-- Selecting the `k`-th block row of `gammaMat sys` yields `stateTransition sys k.val 0`. -/
@[simp, grind =]
theorem projState_mul_gammaMat (sys : LinearDynamics N n m) (k : Fin (N + 1)) :
    projState N n k * gammaMat sys = stateTransition sys k.val 0 := by
  ext i j; simp [Matrix.mul_apply]

/-- Selecting the terminal block row of `gammaMat sys` yields `stateTransition sys N 0`. -/
theorem projState_last_mul_gammaMat (sys : LinearDynamics N n m) :
    projState N n (Fin.last N) * gammaMat sys = stateTransition sys N 0 := by
  simpa only [Fin.val_last] using projState_mul_gammaMat sys (Fin.last N)

/-- Selecting the terminal block row of `huMat sys` yields `bnMat sys`. -/
@[simp, grind =]
theorem projState_last_mul_huMat (sys : LinearDynamics N n m) :
    projState N n (Fin.last N) * huMat sys = bnMat sys := by
  ext i q
  rw [Matrix.mul_apply]
  simp only [projState_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, huMat_apply, Fin.val_last, q.1.isLt, bnMat_apply]

/-- Concatenated trajectory representation
$\mathbf{X} = \mathbf{\Gamma} x_0 + \mathbf{H_u} \mathbf{U}$. -/
theorem stackState_stateTraj (sys : LinearDynamics N n m)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    stackState (stateTraj sys x₀ u) =
      (gammaMat sys).toEuclideanLin x₀ + (huMat sys).toEuclideanLin (stackControl u) := by
  ext ⟨k, i⟩
  have h1 : ((gammaMat sys).toEuclideanLin x₀).ofLp (k, i) =
      ((stateTransition sys k.val 0).toEuclideanLin x₀).ofLp i := by
    simp [Matrix.mulVec, dotProduct]
  have h2 : ((huMat sys).toEuclideanLin (stackControl u)).ofLp (k, i) =
      (∑ j : Fin N with j.val < k.val,
        (stateTransition sys k.val (j.val + 1) * sys.B j).toEuclideanLin (u j)).ofLp i := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_filter]
    change (huMat sys *ᵥ (stackControl u).ofLp) (k, i) = _
    simp only [Matrix.mulVec, dotProduct, huMat_apply, stackControl_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j.val < k.val
    · simp only [hjk, ↓reduceIte, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct]
    · simp [hjk]
  change (stateTraj sys x₀ u k).ofLp i =
    ((gammaMat sys).toEuclideanLin x₀).ofLp (k, i) +
      ((huMat sys).toEuclideanLin (stackControl u)).ofLp (k, i)
  rw [stateTraj_eq_stateTransition_add_sum, h1, h2]
  rfl

/-- Terminal state formula $x_N = \Phi_{N,0} x_0 + \mathbf{B_N} \mathbf{U}$. -/
theorem stateTraj_last (sys : LinearDynamics N n m)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    stateTraj sys x₀ u (Fin.last N) =
      (stateTransition sys N 0).toEuclideanLin x₀ +
        (bnMat sys).toEuclideanLin (stackControl u) := by
  calc stateTraj sys x₀ u (Fin.last N)
      = (projState N n (Fin.last N)).toEuclideanLin (stackState (stateTraj sys x₀ u)) :=
          (toEuclideanLin_projState_stackState (Fin.last N) _).symm
    _ = (projState N n (Fin.last N) * gammaMat sys).toEuclideanLin x₀ +
          (projState N n (Fin.last N) * huMat sys).toEuclideanLin (stackControl u) := by
          rw [stackState_stateTraj, map_add,
            ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2,
            ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2]
    _ = (stateTransition sys N 0).toEuclideanLin x₀ +
          (bnMat sys).toEuclideanLin (stackControl u) := by
          rw [projState_last_mul_gammaMat, projState_last_mul_huMat]

/-- Under finite-horizon controllability, `(bnMat sys).mulVecLin` is surjective. -/
theorem surjective_bnMat_mulVecLin_of_isControllable {sys : LinearDynamics N n m}
    (h : sys.IsControllable) : Function.Surjective (bnMat sys).mulVecLin := fun y ↦
  ⟨((bnMat sys)ᵀ * (controllabilityGramian sys)⁻¹) *ᵥ y, by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc, bnMat_mul_transpose,
      Matrix.mul_nonsing_inv _ (isControllable_iff.mp h), Matrix.one_mulVec]⟩

/-- Under finite-horizon controllability, the state dimension satisfies `n ≤ N * m`. -/
theorem dim_le_mul_of_isControllable {sys : LinearDynamics N n m}
    (h : sys.IsControllable) : n ≤ N * m := by
  have hinj : Function.Injective (bnMat sys)ᵀ.mulVecLin := fun x y hxy ↦ by
    have hmul : controllabilityGramian sys *ᵥ x = controllabilityGramian sys *ᵥ y := by
      rw [← bnMat_mul_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (bnMat sys).mulVec hxy
    exact (isControllable_iff_posDef.mp h).mulVec_injective hmul
  simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hinj

end StackedSystemMatrices

/-! ### 4. Quadratic State-Input Costs and Stacked Block-Diagonal Matrices -/

/-- Finite-horizon quadratic control and state tracking cost parameters
`((R_k)_{k=0}^{N-1}, (Q_k)_{k=0}^N, (x'_k)_{k=0}^N)` with positive-definite control weights
`R k` and positive-semidefinite state weights `Q k`. -/
@[ext]
structure QuadraticCost (N n m : ℕ) where
  /-- Control weight matrices $R_k \in \mathbb{S}_m^{++}$. -/
  R : Fin N → Matrix (Fin m) (Fin m) ℝ
  /-- State tracking weight matrices $Q_k \in \mathbb{S}_n^+$. -/
  Q : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Reference state trajectory $x'_k \in \mathbb{R}^n$. -/
  xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin n)
  /-- Strict positive definiteness of every control weight matrix `R k`. -/
  posDef_R : ∀ k, (R k).PosDef
  /-- Positive semidefiniteness of every state weight matrix `Q k`. -/
  posSemidef_Q : ∀ k, (Q k).PosSemidef

section WeightedNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared matrix-weighted Euclidean seminorm $\|v\|_W^2 = \langle v, W v \rangle$. -/
def weightedNormSq (W : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  ⟪v, W.toEuclideanLin v⟫_ℝ

theorem weightedNormSq_def (W : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq W v = ⟪v, W.toEuclideanLin v⟫_ℝ := rfl

/-- Coordinate dot-product representation `weightedNormSq W v = v.ofLp ⬝ᵥ W *ᵥ v.ofLp`. -/
theorem weightedNormSq_eq_dotProduct (W : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq W v = v.ofLp ⬝ᵥ W *ᵥ v.ofLp := by
  simp only [weightedNormSq_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp, grind =]
theorem weightedNormSq_zero_right (W : Matrix ι ι ℝ) : weightedNormSq W 0 = 0 := by
  simp [weightedNormSq_def]

@[simp, grind =]
theorem weightedNormSq_zero_left (v : EuclideanSpace ℝ ι) : weightedNormSq 0 v = 0 := by
  simp [weightedNormSq_def]

@[simp, grind =]
theorem weightedNormSq_one (v : EuclideanSpace ℝ ι) : weightedNormSq 1 v = ‖v‖ ^ 2 := by
  rw [weightedNormSq_def, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `weightedNormSq W v` when `W` is positive semidefinite. -/
theorem weightedNormSq_nonneg {W : Matrix ι ι ℝ} (hW : W.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ weightedNormSq W v := by
  rw [weightedNormSq_eq_dotProduct]; simpa using hW.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity of `weightedNormSq W v` when `W` is positive definite and `v ≠ 0`. -/
theorem weightedNormSq_pos {W : Matrix ι ι ℝ} (hW : W.PosDef) {v : EuclideanSpace ℝ ι}
    (hv : v ≠ 0) : 0 < weightedNormSq W v := by
  have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv ((WithLp.ofLp_injective 2) h0)
  rw [weightedNormSq_eq_dotProduct]; simpa using hW.dotProduct_mulVec_pos hv'

/-- Continuity of `weightedNormSq W`. -/
@[fun_prop]
theorem continuous_weightedNormSq (W : Matrix ι ι ℝ) : Continuous (weightedNormSq W) := by
  unfold weightedNormSq
  exact continuous_id.inner W.toEuclideanLin.toContinuousLinearMap.continuous

end WeightedNorm

section QuadraticCostAPI

variable {N n m : ℕ}

/-- Stage quadratic cost $J_k(x_k, u_k) = \|u_k\|_{R_k}^2 + \|x_k - x'_k\|_{Q_k}^2$ at step `k`. -/
def stepCost (cost : QuadraticCost N n m) (k : Fin N)
    (xk : EuclideanSpace ℝ (Fin n)) (uk : EuclideanSpace ℝ (Fin m)) : ℝ :=
  weightedNormSq (cost.R k) uk + weightedNormSq (cost.Q k.castSucc) (xk - cost.xRef k.castSucc)

theorem stepCost_def (cost : QuadraticCost N n m) (k : Fin N)
    (xk : EuclideanSpace ℝ (Fin n)) (uk : EuclideanSpace ℝ (Fin m)) :
    stepCost cost k xk uk =
      weightedNormSq (cost.R k) uk +
        weightedNormSq (cost.Q k.castSucc) (xk - cost.xRef k.castSucc) := rfl

/-- Nonnegativity of `stepCost`. -/
theorem stepCost_nonneg (cost : QuadraticCost N n m) (k : Fin N)
    (xk : EuclideanSpace ℝ (Fin n)) (uk : EuclideanSpace ℝ (Fin m)) :
    0 ≤ stepCost cost k xk uk :=
  add_nonneg (weightedNormSq_nonneg (cost.posDef_R k).posSemidef uk)
    (weightedNormSq_nonneg (cost.posSemidef_Q k.castSucc) _)

/-- Terminal quadratic cost $J_N(x_N) = \|x_N - x'_N\|_{Q_N}^2$. -/
def terminalCost (cost : QuadraticCost N n m) (xN : EuclideanSpace ℝ (Fin n)) : ℝ :=
  weightedNormSq (cost.Q (Fin.last N)) (xN - cost.xRef (Fin.last N))

theorem terminalCost_def (cost : QuadraticCost N n m) (xN : EuclideanSpace ℝ (Fin n)) :
    terminalCost cost xN =
      weightedNormSq (cost.Q (Fin.last N)) (xN - cost.xRef (Fin.last N)) := rfl

/-- Nonnegativity of `terminalCost`. -/
theorem terminalCost_nonneg (cost : QuadraticCost N n m) (xN : EuclideanSpace ℝ (Fin n)) :
    0 ≤ terminalCost cost xN :=
  weightedNormSq_nonneg (cost.posSemidef_Q (Fin.last N)) _

/-- Total finite-horizon quadratic cost
$J(X_{0:N}, U_{0:N-1}) = J_N(x_N) + \sum_{k=0}^{N-1} J_k(x_k, u_k)$. -/
def totalCost (cost : QuadraticCost N n m)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)) : ℝ :=
  terminalCost cost (x (Fin.last N)) + ∑ k : Fin N, stepCost cost k (x k.castSucc) (u k)

theorem totalCost_def (cost : QuadraticCost N n m)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    totalCost cost x u =
      terminalCost cost (x (Fin.last N)) +
        ∑ k : Fin N, stepCost cost k (x k.castSucc) (u k) := rfl

/-- Nonnegativity of `totalCost`. -/
theorem totalCost_nonneg (cost : QuadraticCost N n m)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    0 ≤ totalCost cost x u :=
  add_nonneg (terminalCost_nonneg cost _)
    (Finset.sum_nonneg fun k _ ↦ stepCost_nonneg cost k _ _)

/-- Stacked block-diagonal control weight matrix
$\mathbf{R} = \mathrm{bdiag}(R_0, \dots, R_{N-1}) \in \mathbb{R}^{Nm \times Nm}$. -/
def rStack (cost : QuadraticCost N n m) : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then cost.R p.1 p.2 q.2 else 0

theorem rStack_def (cost : QuadraticCost N n m) :
    rStack cost = Matrix.of (fun p q ↦ if p.1 = q.1 then cost.R p.1 p.2 q.2 else 0) := rfl

@[simp, grind =]
theorem rStack_apply (cost : QuadraticCost N n m) (p q : Fin N × Fin m) :
    rStack cost p q = if p.1 = q.1 then cost.R p.1 p.2 q.2 else 0 := rfl

/-- Symmetry of `rStack cost`. -/
theorem isSymm_rStack (cost : QuadraticCost N n m) : (rStack cost).IsSymm := by
  ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
  simp only [Matrix.transpose_apply, rStack_apply]
  by_cases hk : k₂ = k₁
  · subst hk
    have hsymm : (cost.R k₂).IsSymm := by
      simpa only [Matrix.isHermitian_iff_isSymm] using (cost.posDef_R k₂).isHermitian
    simpa using congrFun (congrFun hsymm j₁) j₂
  · simp [hk, Ne.symm hk]

/-- Hermitian symmetry of `rStack cost`. -/
theorem isHermitian_rStack (cost : QuadraticCost N n m) : (rStack cost).IsHermitian := by
  simpa only [Matrix.isHermitian_iff_isSymm] using isSymm_rStack cost

private lemma dotProduct_rStack_mulVec (cost : QuadraticCost N n m) (v : Fin N × Fin m → ℝ) :
    v ⬝ᵥ (rStack cost *ᵥ v) =
      ∑ k : Fin N, (fun j ↦ v (k, j)) ⬝ᵥ (cost.R k *ᵥ fun j ↦ v (k, j)) := by
  simp only [dotProduct, Matrix.mulVec, rStack_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'; simp [Ne.symm hk']
  · simp

/-- Strict positive definiteness of `rStack cost`. -/
theorem posDef_rStack (cost : QuadraticCost N n m) : (rStack cost).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_rStack cost) fun v hv ↦ ?_
  obtain ⟨⟨k₀, j₀⟩, hv₀⟩ := Function.ne_iff.mp hv
  have hk₀_ne : (fun j ↦ v (k₀, j)) ≠ 0 := fun h0 ↦ hv₀ (congrFun h0 j₀)
  rw [star_trivial, dotProduct_rStack_mulVec]
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · simpa using (cost.posDef_R k).posSemidef.dotProduct_mulVec_nonneg (fun j ↦ v (k, j))
  · simpa using (cost.posDef_R k₀).dotProduct_mulVec_pos hk₀_ne

/-- Stacked block-diagonal state weight matrix
$\mathbf{Q} = \mathrm{bdiag}(Q_0, \dots, Q_N) \in \mathbb{R}^{(N+1)n \times (N+1)n}$. -/
def qStack (cost : QuadraticCost N n m) :
    Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then cost.Q p.1 p.2 q.2 else 0

theorem qStack_def (cost : QuadraticCost N n m) :
    qStack cost = Matrix.of (fun p q ↦ if p.1 = q.1 then cost.Q p.1 p.2 q.2 else 0) := rfl

@[simp, grind =]
theorem qStack_apply (cost : QuadraticCost N n m) (p q : Fin (N + 1) × Fin n) :
    qStack cost p q = if p.1 = q.1 then cost.Q p.1 p.2 q.2 else 0 := rfl

/-- Symmetry of `qStack cost`. -/
theorem isSymm_qStack (cost : QuadraticCost N n m) : (qStack cost).IsSymm := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  simp only [Matrix.transpose_apply, qStack_apply]
  by_cases hk : k₂ = k₁
  · subst hk
    have hsymm : (cost.Q k₂).IsSymm := by
      simpa only [Matrix.isHermitian_iff_isSymm] using (cost.posSemidef_Q k₂).isHermitian
    simpa using congrFun (congrFun hsymm i₁) i₂
  · simp [hk, Ne.symm hk]

/-- Hermitian symmetry of `qStack cost`. -/
theorem isHermitian_qStack (cost : QuadraticCost N n m) : (qStack cost).IsHermitian := by
  simpa only [Matrix.isHermitian_iff_isSymm] using isSymm_qStack cost

private lemma dotProduct_qStack_mulVec (cost : QuadraticCost N n m)
    (v : Fin (N + 1) × Fin n → ℝ) :
    v ⬝ᵥ (qStack cost *ᵥ v) =
      ∑ k : Fin (N + 1), (fun i ↦ v (k, i)) ⬝ᵥ (cost.Q k *ᵥ fun i ↦ v (k, i)) := by
  simp only [dotProduct, Matrix.mulVec, qStack_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'; simp [Ne.symm hk']
  · simp

/-- Positive semidefiniteness of `qStack cost`. -/
theorem posSemidef_qStack (cost : QuadraticCost N n m) : (qStack cost).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_qStack cost) fun v ↦ ?_
  rw [star_trivial, dotProduct_qStack_mulVec]
  exact Finset.sum_nonneg fun k _ ↦ by
    simpa using (cost.posSemidef_Q k).dotProduct_mulVec_nonneg (fun i ↦ v (k, i))

/-- Stacked reference trajectory $\mathbf{X'} = [x'_0; \dots; x'_N]$. -/
def xRefStack (cost : QuadraticCost N n m) : EuclideanSpace ℝ (Fin (N + 1) × Fin n) :=
  stackState cost.xRef

theorem xRefStack_def (cost : QuadraticCost N n m) : xRefStack cost = stackState cost.xRef := rfl

/-- Stacked quadratic representation expressing `totalCost` via `rStack` and `qStack`. -/
theorem totalCost_eq_stacked (cost : QuadraticCost N n m)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    totalCost cost x u =
      weightedNormSq (rStack cost) (stackControl u) +
        weightedNormSq (qStack cost) (stackState x - xRefStack cost) := by
  have hr : weightedNormSq (rStack cost) (stackControl u) =
      ∑ k : Fin N, weightedNormSq (cost.R k) (u k) := by
    rw [weightedNormSq_eq_dotProduct, dotProduct_rStack_mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightedNormSq_eq_dotProduct]; rfl
  have hq : weightedNormSq (qStack cost) (stackState x - xRefStack cost) =
      ∑ k : Fin (N + 1), weightedNormSq (cost.Q k) (x k - cost.xRef k) := by
    rw [xRefStack_def, ← stackState_sub, weightedNormSq_eq_dotProduct, dotProduct_qStack_mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightedNormSq_eq_dotProduct]; rfl
  rw [hr, hq, Fin.sum_univ_castSucc, totalCost_def, terminalCost_def]
  simp only [stepCost_def, Finset.sum_add_distrib]; ring

/-- Expression of `stepCost` along a trajectory via `projControl`, `projState`, `gammaMat`, and
`huMat`. -/
theorem stepCost_eq_proj (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (k : Fin N) (x₀ : EuclideanSpace ℝ (Fin n)) (U : EuclideanSpace ℝ (Fin N × Fin m)) :
    stepCost cost k (stateTraj sys x₀ (unstackControl U) k.castSucc) (unstackControl U k) =
      weightedNormSq (cost.R k) ((projControl N m k).toEuclideanLin U) +
        weightedNormSq (cost.Q k.castSucc)
          ((projState N n k.castSucc).toEuclideanLin
            ((gammaMat sys).toEuclideanLin x₀ + (huMat sys).toEuclideanLin U) -
              cost.xRef k.castSucc) := by
  have htraj : (gammaMat sys).toEuclideanLin x₀ + (huMat sys).toEuclideanLin U =
      stackState (stateTraj sys x₀ (unstackControl U)) := by
    rw [stackState_stateTraj, stackControl_unstackControl]
  rw [stepCost_def, toEuclideanLin_projControl, htraj, toEuclideanLin_projState_stackState]

end QuadraticCostAPI

end Papers.arxiv_2501_02866

end

end
