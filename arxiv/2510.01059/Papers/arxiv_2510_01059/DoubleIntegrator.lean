module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Augusto Paredes Salazar, James
   Usevitch, Ankit Goel, "Predictive Control Barrier Functions for Discrete-Time Linear Systems
   with Unmodeled Delays", arXiv:2510.01059 (v1), https://arxiv.org/abs/2510.01059. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01059.HighOrderCBF
public import Papers.arxiv_2510_01059.LqrIntegrator
public import Papers.arxiv_2510_01059.PredictiveCBF

/-!
# Discretized Double Integrator with Unmodeled Input Delay

This module formalizes Section V.A (`\label{subsec:ex_double_integrator}`, lines 1025–1190) of
`arXiv:2510.01059v1` under standard Lean axioms:

1. **Discretized double integrator matrices (`\label{eq:dynamics_example_1_AB}`)**:
   - State and input matrices `doubleIntA T_s` and `doubleIntB T_s`.
   - Closed-form matrix power formula `doubleIntA_pow` and horizon prediction input matrix
     `doubleIntPredB` (wired directly to `predInputMatrix`) with closed-form evaluation
     `doubleIntPredB_eq`.
2. **Input-delayed dynamics and lifted state-space relative degree
   (`\label{eq:dynamics_example_1}`)**:
   - Delayed rollout step `delayedDoubleIntStep` and trajectory `delayedDoubleIntRollout`.
   - Lifted delay-state realization (`delayedDoubleIntLiftedA`, `delayedDoubleIntLiftedB`,
     `delayedDoubleIntPosC`, `delayedDoubleIntLiftedInit`) over `Fin (2 + m)`, proving exact
     trajectory equivalence `delayedDoubleIntLifted_trajectory_eq_rollout` with
     `delayedDoubleIntRollout`, relative degree `ρ = m + 1` via `HasLtiRelativeDegree`
     (`delayedDoubleIntLifted_hasLtiRelativeDegree`), and relative-degree reduction from `2` to `1`
     at `m = 1, l_h = 3` (`delayedDoubleInt_delay1_pred3_relDeg_one`).
3. **Nominal LQR-integrator controller instantiation**:
   - Specialization `doubleIntNominalStep` of `lqrIntStep` (Algorithm 1) with $T_s = 1$,
     $\eta_{\mathrm{aw}} = 0.2$, $C_{\mathrm{int}} = [1 \; 0]$, and
     $K_{\mathrm{lqr}} = [0.152 \; 0.542 \; 0.016]$.
4. **Polytopic box constraints and 1D PCBF QP solver**:
   - Feasible set `doubleIntPcbfFeasible` defined directly via `pcbfFilterMatrix` and
     `pcbfFilterRHS`, explicit scalar decomposition `doubleIntPcbfConstraints_iff` into $[L, U]$
     when $T_s > 0$ and $\ell_h \ge 1$, and barrier-decay equivalence
     `doubleIntBoxBarrier_geometric_iff` via `pcbf_filter_iff_barrier_decay`.
   - Closed-form constrained least-squares minimizer `doubleIntPcbfFilter` via
     `scalarLinearProjector` (`doubleIntPcbfFilter_mem_feasible`,
     `doubleIntPcbfFilter_minimizes_abs`).
5. **Feasible and infeasible command parameter regimes**:
   - Feasible regime ($r_k \equiv 5$, $x_1 \in [-8, 8]$, $x_2 \in [-0.5, 0.5]$): equilibrium
     containment `doubleIntTarget_mem_feasibleBox` and invariance
     `doubleIntTarget_invariant_zero_input`.
   - Infeasible regime ($r_k \equiv 5$, $x_1 \in [-4, 4]$, $x_2 \in [-0.5, 0.5]$): equilibrium
     incompatibility `doubleIntTarget_not_mem_infeasibleBox` and box safety invariance for
     $\ell_h = 3$, $\gamma = 0.6$ (`doubleIntPred3_mem_infeasibleBox`,
     `doubleIntInfeasibleBox_rollout_mem`).

## Main declarations

- `Papers.arxiv_2510_01059.doubleIntA`, `Papers.arxiv_2510_01059.doubleIntB`,
  `Papers.arxiv_2510_01059.doubleIntA_pow`, `Papers.arxiv_2510_01059.doubleIntPredB`,
  `Papers.arxiv_2510_01059.doubleIntPredB_eq`.
- `Papers.arxiv_2510_01059.delayedDoubleIntStep`,
  `Papers.arxiv_2510_01059.delayedDoubleIntLiftedA`,
  `Papers.arxiv_2510_01059.delayedDoubleIntLiftedB`,
  `Papers.arxiv_2510_01059.delayedDoubleIntPosC`,
  `Papers.arxiv_2510_01059.delayedDoubleIntLiftedInit`,
  `Papers.arxiv_2510_01059.delayedDoubleIntLifted_trajectory_eq_rollout`,
  `Papers.arxiv_2510_01059.doubleInt_undelayed_relDeg_one`,
  `Papers.arxiv_2510_01059.delayedDoubleInt_markov_zero_of_lt`,
  `Papers.arxiv_2510_01059.delayedDoubleInt_markov_at_delay`,
  `Papers.arxiv_2510_01059.delayedDoubleIntLifted_hasLtiRelativeDegree`,
  `Papers.arxiv_2510_01059.delayedDoubleInt_delay1_pred3_relDeg_one`.
- `Papers.arxiv_2510_01059.doubleIntNominalStep`,
  `Papers.arxiv_2510_01059.doubleIntNominalStep_eq`.
- `Papers.arxiv_2510_01059.doubleIntPcbfConstraints_iff`,
  `Papers.arxiv_2510_01059.doubleIntPcbfFilter`,
  `Papers.arxiv_2510_01059.doubleIntPcbfFilter_minimizes_abs`.
- `Papers.arxiv_2510_01059.doubleIntTarget_mem_feasibleBox`,
  `Papers.arxiv_2510_01059.doubleIntTarget_not_mem_infeasibleBox`,
  `Papers.arxiv_2510_01059.doubleIntPred3_mem_infeasibleBox`,
  `Papers.arxiv_2510_01059.doubleIntInfeasibleBox_rollout_mem`.

## Source correspondence

In `main.tex` (`arXiv:2510.01059v1`):
- Section V.A `\label{subsec:ex_double_integrator}`, `\label{eq:dynamics_example_1}`–
  `\label{eq:dynamics_example_1_AB}` (lines 1025–1190): `doubleIntA`, `doubleIntB`,
  `doubleIntA_pow`, `doubleIntPredB`, `doubleIntPredB_eq`, `delayedDoubleIntStep`,
  `delayedDoubleIntRollout`, `delayedDoubleIntLiftedA`, `delayedDoubleIntLiftedB`,
  `delayedDoubleIntPosC`, `delayedDoubleIntLiftedInit`,
  `delayedDoubleIntLifted_trajectory_eq_rollout`, `doubleInt_undelayed_relDeg_one`,
  `delayedDoubleInt_markov_zero_of_lt`, `delayedDoubleInt_markov_at_delay`,
  `delayedDoubleIntLifted_hasLtiRelativeDegree`, `delayedDoubleInt_delay1_horizon_comparison`,
  `delayedDoubleInt_delay1_pred3_relDeg_one`, `doubleIntNominalStep`, `doubleIntBoxCbfRHS`,
  `doubleIntPcbfFeasible`, `doubleIntPcbfConstraints_iff`, `doubleIntPcbfFilter`,
  `doubleIntPcbfFilter_minimizes_abs`, `doubleIntTarget_mem_feasibleBox`,
  `doubleIntTarget_not_mem_infeasibleBox`, `doubleIntPred3_mem_infeasibleBox`,
  `doubleIntInfeasibleBox_rollout_mem`.
-/

public section

namespace Papers.arxiv_2510_01059

open Matrix Set

/-! ### 1. Discretized double integrator matrices and closed-form horizon powers -/

section DoubleIntegratorMatrices

/-- Discretized double integrator state transition matrix
$A = \begin{bmatrix} 1 & T_s \\ 0 & 1 \end{bmatrix}$ (`\label{eq:dynamics_example_1_AB}`). -/
def doubleIntA (T_s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, T_s], ![0, 1]]

/-- Definitional identity for `doubleIntA`. -/
theorem doubleIntA_def (T_s : ℝ) :
    doubleIntA T_s = Matrix.of ![![1, T_s], ![0, 1]] := by rfl

@[simp, grind =]
lemma doubleIntA_apply (T_s : ℝ) (i j : Fin 2) :
    doubleIntA T_s i j = (![![1, T_s], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i j := by
  rw [doubleIntA_def, of_apply]

/-- Discretized double integrator input matrix
$B = \begin{bmatrix} T_s^2 / 2 \\ T_s \end{bmatrix}$ (`\label{eq:dynamics_example_1_AB}`). -/
noncomputable def doubleIntB (T_s : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![T_s ^ 2 / 2], ![T_s]]

/-- Definitional identity for `doubleIntB`. -/
theorem doubleIntB_def (T_s : ℝ) :
    doubleIntB T_s = Matrix.of ![![T_s ^ 2 / 2], ![T_s]] := by rfl

@[simp, grind =]
lemma doubleIntB_apply (T_s : ℝ) (i : Fin 2) (j : Fin 1) :
    doubleIntB T_s i j = (![![T_s ^ 2 / 2], ![T_s]] : Fin 2 → Fin 1 → ℝ) i j := by
  rw [doubleIntB_def, of_apply]

/-- Explicit matrix-vector action of `doubleIntA T_s` on $x = [x_1, x_2]^\top$. -/
@[simp]
theorem doubleIntA_mulVec (T_s : ℝ) (x : Fin 2 → ℝ) :
    doubleIntA T_s *ᵥ x = ![x 0 + T_s * x 1, x 1] := by
  ext i
  fin_cases i <;> simp [doubleIntA_apply, mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit matrix-vector action of `doubleIntB T_s` on a scalar input $[u]^\top$. -/
@[simp]
theorem doubleIntB_mulVec (T_s : ℝ) (u : Fin 1 → ℝ) :
    doubleIntB T_s *ᵥ u = ![T_s ^ 2 / 2 * u 0, T_s * u 0] := by
  ext i
  fin_cases i <;> simp [doubleIntB_apply, mulVec, dotProduct]

/-- Closed-form matrix powers of the discretized double integrator transition matrix:
$A^l = \begin{bmatrix} 1 & l T_s \\ 0 & 1 \end{bmatrix}$ for all $l \in \mathbb{N}$. -/
theorem doubleIntA_pow (T_s : ℝ) (l : ℕ) :
    doubleIntA T_s ^ l = Matrix.of ![![1, (l : ℝ) * T_s], ![0, 1]] := by
  induction l with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ l ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [doubleIntA_apply])
    ring

private lemma sum_range_cast_real (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Multi-step constant-input prediction matrix
$B_{\ell_h} = \left(\sum_{i=0}^{\ell_h - 1} A^i\right) B$ for the double integrator, defined
directly via `predInputMatrix`. -/
noncomputable def doubleIntPredB (T_s : ℝ) (l_h : ℕ) : Matrix (Fin 2) (Fin 1) ℝ :=
  predInputMatrix (doubleIntA T_s) (doubleIntB T_s) l_h

/-- Definitional identity for `doubleIntPredB`. -/
theorem doubleIntPredB_def (T_s : ℝ) (l_h : ℕ) :
    doubleIntPredB T_s l_h = predInputMatrix (doubleIntA T_s) (doubleIntB T_s) l_h := by
  rfl

/-- Closed-form evaluation of the horizon input matrix:
$B_{\ell_h} = \begin{bmatrix} \ell_h^2 T_s^2 / 2 \\ \ell_h T_s \end{bmatrix}$. -/
theorem doubleIntPredB_eq (T_s : ℝ) (l_h : ℕ) :
    doubleIntPredB T_s l_h = Matrix.of ![![(l_h : ℝ) ^ 2 * T_s ^ 2 / 2], ![(l_h : ℝ) * T_s]] := by
  rw [doubleIntPredB_def, predInputMatrix_def]
  have hsum : (∑ i ∈ Finset.range l_h, doubleIntA T_s ^ i) =
      Matrix.of ![![(l_h : ℝ), ((l_h : ℝ) * ((l_h : ℝ) - 1) / 2) * T_s], ![0, (l_h : ℝ)]] := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [doubleIntA_pow, of_apply]
    fin_cases a <;> fin_cases b <;> simp [← Finset.sum_mul, sum_range_cast_real]
  rw [hsum]
  ext a b
  fin_cases a <;> fin_cases b <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [doubleIntB_apply])
  ring

/-- Closed-form $\ell_h$-step state prediction $A^{\ell_h} x + B_{\ell_h} [\nu]^\top$ under
constant control $\nu \in \mathbb{R}$. -/
theorem doubleIntHorizonPred_eq (T_s : ℝ) (l_h : ℕ) (x : Fin 2 → ℝ) (ν : ℝ) :
    doubleIntA T_s ^ l_h *ᵥ x + doubleIntPredB T_s l_h *ᵥ ![ν] =
      ![x 0 + (l_h : ℝ) * T_s * x 1 + (l_h : ℝ) ^ 2 * T_s ^ 2 / 2 * ν,
        x 1 + (l_h : ℝ) * T_s * ν] := by
  rw [doubleIntA_pow, doubleIntPredB_eq]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;> ring

end DoubleIntegratorMatrices

/-! ### 2. Input-delayed dynamics and lifted state-space relative degree -/

section DelayedDynamicsAndRelativeDegree

/-- Single-step state transition $x_{k+1} = A x_k + B u_{k-m}$ (`\label{eq:dynamics_example_1}`)
of the discretized double integrator driven by $u_{\mathrm{delayed}} = u_{k-m}$. -/
noncomputable def delayedDoubleIntStep (T_s : ℝ) (x : Fin 2 → ℝ) (u_delayed : ℝ) :
    Fin 2 → ℝ :=
  doubleIntA T_s *ᵥ x + doubleIntB T_s *ᵥ ![u_delayed]

/-- Definitional identity for `delayedDoubleIntStep`. -/
theorem delayedDoubleIntStep_def (T_s : ℝ) (x : Fin 2 → ℝ) (u_delayed : ℝ) :
    delayedDoubleIntStep T_s x u_delayed =
      doubleIntA T_s *ᵥ x + doubleIntB T_s *ᵥ ![u_delayed] := by rfl

/-- Componentwise evaluation of `delayedDoubleIntStep`. -/
@[simp]
theorem delayedDoubleIntStep_eq (T_s : ℝ) (x : Fin 2 → ℝ) (u_delayed : ℝ) :
    delayedDoubleIntStep T_s x u_delayed =
      ![x 0 + T_s * x 1 + T_s ^ 2 / 2 * u_delayed, x 1 + T_s * u_delayed] := by
  rw [delayedDoubleIntStep_def, doubleIntA_mulVec, doubleIntB_mulVec]
  ext i
  fin_cases i <;> simp [add_assoc]

/-- Delayed rollout trajectory $x_{k+1} = A x_k + B u_{k-m}$ indexed by $k \in \mathbb{N}$ for
input history $u_{\mathrm{hist}} : \mathbb{Z} \to \mathbb{R}$ and delay $m \in \mathbb{N}$. -/
noncomputable def delayedDoubleIntRollout (T_s : ℝ) (m : ℕ) (x₀ : Fin 2 → ℝ) (u_hist : ℤ → ℝ) :
    ℕ → Fin 2 → ℝ :=
  Dynamics.stateRollout
    (fun k x _ ↦ delayedDoubleIntStep T_s x (u_hist ((k : ℤ) - (m : ℤ))))
    x₀ (fun _ ↦ ())

/-- Definitional bridge from `delayedDoubleIntRollout` to `Dynamics.stateRollout`. -/
theorem delayedDoubleIntRollout_def (T_s : ℝ) (m : ℕ) (x₀ : Fin 2 → ℝ) (u_hist : ℤ → ℝ) :
    delayedDoubleIntRollout T_s m x₀ u_hist =
      Dynamics.stateRollout
        (fun k x _ ↦ delayedDoubleIntStep T_s x (u_hist ((k : ℤ) - (m : ℤ))))
        x₀ (fun _ ↦ ()) := by rfl

@[simp, grind =]
lemma delayedDoubleIntRollout_zero (T_s : ℝ) (m : ℕ) (x₀ : Fin 2 → ℝ) (u_hist : ℤ → ℝ) :
    delayedDoubleIntRollout T_s m x₀ u_hist 0 = x₀ := by rfl

@[simp, grind =]
lemma delayedDoubleIntRollout_succ (T_s : ℝ) (m : ℕ) (x₀ : Fin 2 → ℝ) (u_hist : ℤ → ℝ) (k : ℕ) :
    delayedDoubleIntRollout T_s m x₀ u_hist (k + 1) =
      delayedDoubleIntStep T_s
        (delayedDoubleIntRollout T_s m x₀ u_hist k) (u_hist ((k : ℤ) - (m : ℤ))) := by rfl

/-- Lifted state matrix $A_{\mathrm{lift}} \in \mathbb{R}^{(2+m) \times (2+m)}$ for the
delay-augmented state $z_k = [x_k^\top, u_{k-m}, \dots, u_{k-1}]^\top$. -/
noncomputable def delayedDoubleIntLiftedA (T_s : ℝ) (m : ℕ) :
    Matrix (Fin (2 + m)) (Fin (2 + m)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then
        doubleIntA T_s ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else if j.val = 2 then
        doubleIntB T_s ⟨i.val, hi⟩ 0
      else
        0
    else if i.val + 1 < 2 + m ∧ j.val = i.val + 1 then
      1
    else
      0

/-- Definitional identity for `delayedDoubleIntLiftedA`. -/
theorem delayedDoubleIntLiftedA_def (T_s : ℝ) (m : ℕ) :
    delayedDoubleIntLiftedA T_s m =
      Matrix.of fun i j ↦
        if hi : i.val < 2 then
          if hj : j.val < 2 then
            doubleIntA T_s ⟨i.val, hi⟩ ⟨j.val, hj⟩
          else if j.val = 2 then
            doubleIntB T_s ⟨i.val, hi⟩ 0
          else
            0
        else if i.val + 1 < 2 + m ∧ j.val = i.val + 1 then
          1
        else
          0 := by rfl

/-- Lifted input matrix $B_{\mathrm{lift}} \in \mathbb{R}^{(2+m) \times 1}$ injecting $u_k$ into
the newest delay-buffer slot (or directly into $B$ when $m = 0$). -/
noncomputable def delayedDoubleIntLiftedB (T_s : ℝ) (m : ℕ) : Matrix (Fin (2 + m)) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    if hm : m = 0 then
      doubleIntB T_s ⟨i.val, by omega⟩ 0
    else if i.val + 1 = 2 + m then
      1
    else
      0

/-- Definitional identity for `delayedDoubleIntLiftedB`. -/
theorem delayedDoubleIntLiftedB_def (T_s : ℝ) (m : ℕ) :
    delayedDoubleIntLiftedB T_s m =
      Matrix.of fun i _ ↦
        if hm : m = 0 then
          doubleIntB T_s ⟨i.val, by omega⟩ 0
        else if i.val + 1 = 2 + m then
          1
        else
          0 := by rfl

/-- Position output row vector $C_{\mathrm{pos}} = [1 \; 0 \; \dots \; 0] \in
\mathbb{R}^{1 \times (2+m)}$ selecting $x_{1, k}$. -/
def delayedDoubleIntPosC (m : ℕ) : Matrix (Fin 1) (Fin (2 + m)) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0

/-- Definitional identity for `delayedDoubleIntPosC`. -/
theorem delayedDoubleIntPosC_def (m : ℕ) :
    delayedDoubleIntPosC m = Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0 := by rfl

private def liftedBasisCol (m idx : ℕ) : Matrix (Fin (2 + m)) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.val = idx then 1 else 0

private lemma delayedDoubleIntLiftedB_eq_liftedBasisCol (T_s : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    delayedDoubleIntLiftedB T_s m = liftedBasisCol m (1 + m) := by
  ext i j
  fin_cases j
  rcases i with ⟨iv, hiv⟩
  simp only [delayedDoubleIntLiftedB_def, liftedBasisCol, of_apply]
  split_ifs <;> first | rfl | omega

private lemma delayedDoubleIntLiftedA_mul_liftedBasisCol_succ (T_s : ℝ) {m r : ℕ}
    (hr : r + 1 < m) :
    delayedDoubleIntLiftedA T_s m * liftedBasisCol m (2 + (r + 1)) =
      liftedBasisCol m (2 + r) := by
  ext i j
  fin_cases j
  rcases i with ⟨iv, hiv⟩
  rw [Matrix.mul_apply]
  let target : Fin (2 + m) := ⟨2 + (r + 1), by omega⟩
  rw [Finset.sum_eq_single target]
  · simp only [liftedBasisCol, of_apply, target, ↓reduceIte, mul_one, delayedDoubleIntLiftedA_def]
    split_ifs with hi hj h2 hshift <;> first | rfl | omega
  · intro k _ hk
    have hkne : k.val ≠ 2 + (r + 1) := fun h ↦ hk (Fin.ext h)
    simp [liftedBasisCol, hkne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ target))

private lemma delayedDoubleIntLiftedA_pow_mul_liftedB (T_s : ℝ) {m q : ℕ}
    (hm : 1 ≤ m) (hq : q < m) :
    delayedDoubleIntLiftedA T_s m ^ q * delayedDoubleIntLiftedB T_s m =
      liftedBasisCol m (2 + (m - 1 - q)) := by
  induction q with
  | zero =>
    rw [pow_zero, Matrix.one_mul, delayedDoubleIntLiftedB_eq_liftedBasisCol T_s hm]
    congr 1
    omega
  | succ q ih =>
    rw [pow_succ', Matrix.mul_assoc, ih (by omega)]
    have hidx : 2 + (m - 1 - q) = 2 + ((m - 1 - (q + 1)) + 1) := by omega
    rw [hidx]
    exact delayedDoubleIntLiftedA_mul_liftedBasisCol_succ T_s (by omega)

/-- For $m = 0$ (no input delay) and $T_s \neq 0$, the position output of the discretized double
integrator has relative degree $1$: $C_{\mathrm{pos}} B = T_s^2 / 2 \neq 0$. -/
theorem doubleInt_undelayed_relDeg_one {T_s : ℝ} (hT : T_s ≠ 0) :
    (delayedDoubleIntPosC 0 * delayedDoubleIntLiftedB T_s 0) 0 0 = T_s ^ 2 / 2 ∧
      (delayedDoubleIntPosC 0 * delayedDoubleIntLiftedB T_s 0) 0 0 ≠ 0 := by
  have heval : (delayedDoubleIntPosC 0 * delayedDoubleIntLiftedB T_s 0) 0 0 = T_s ^ 2 / 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [delayedDoubleIntPosC_def, delayedDoubleIntLiftedB_def, doubleIntB_apply]
  refine ⟨heval, ?_⟩
  rw [heval]
  positivity [pow_ne_zero 2 hT]

/-- For any delay $m \ge 1$ and all $q < m$, the Markov parameter
$C_{\mathrm{pos}} A_{\mathrm{lift}}^q B_{\mathrm{lift}}$ vanishes identically. -/
theorem delayedDoubleInt_markov_zero_of_lt (T_s : ℝ) {m q : ℕ} (hm : 1 ≤ m) (hq : q < m) :
    delayedDoubleIntPosC m * delayedDoubleIntLiftedA T_s m ^ q *
      delayedDoubleIntLiftedB T_s m = 0 := by
  rw [Matrix.mul_assoc, delayedDoubleIntLiftedA_pow_mul_liftedB T_s hm hq]
  ext i j
  fin_cases i
  fin_cases j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [delayedDoubleIntPosC_def, liftedBasisCol, of_apply]
  split_ifs
  · omega
  · simp
  · simp
  · simp

/-- For any delay $m \ge 1$, the first nonvanishing Markov parameter occurs at power $q = m$ and
equals $(C_{\mathrm{pos}} A_{\mathrm{lift}}^m B_{\mathrm{lift}})_{0,0} = T_s^2 / 2 \neq 0$
(for $T_s \neq 0$), establishing that an $m$-step delay increases relative degree from $1$ to
$m + 1$. -/
theorem delayedDoubleInt_markov_at_delay (T_s : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (delayedDoubleIntPosC m * delayedDoubleIntLiftedA T_s m ^ m *
      delayedDoubleIntLiftedB T_s m) 0 0 = T_s ^ 2 / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Matrix.mul_assoc, pow_succ', Matrix.mul_assoc,
    delayedDoubleIntLiftedA_pow_mul_liftedB T_s hm (Nat.lt_succ_self d)]
  have hsub : 2 + (d + 1 - 1 - d) = 2 := by omega
  rw [hsub, Matrix.mul_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 + d.succ))]
  · simp only [delayedDoubleIntPosC_def, of_apply, ↓reduceIte, one_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin (2 + d.succ))]
    · simp [liftedBasisCol, delayedDoubleIntLiftedA_def, doubleIntB_apply]
    · intro k _ hk
      have hkne : k.val ≠ 2 := fun h ↦ hk (Fin.ext h)
      simp [liftedBasisCol, hkne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (⟨2, by omega⟩ : Fin (2 + d.succ))))
  · intro k _ hk
    have hkne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp only [delayedDoubleIntPosC_def, of_apply]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hkne), zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 + d.succ))))

/-- For $m = 1$ and $T_s \neq 0$, $C_{\mathrm{pos}} B_{\mathrm{lift}} = 0$ while
$C_{\mathrm{pos}} A_{\mathrm{lift}} B_{\mathrm{lift}} = T_s^2 / 2 \neq 0$, so position has
relative degree $\rho = 2$ (explaining why $\ell_h = 1 < 2$ fails while $\ell_h = 3 > 2$
succeeds). -/
theorem delayedDoubleInt_delay1_horizon_comparison {T_s : ℝ} (hT : T_s ≠ 0) :
    delayedDoubleIntPosC 1 * delayedDoubleIntLiftedB T_s 1 = 0 ∧
      (delayedDoubleIntPosC 1 * delayedDoubleIntLiftedA T_s 1 *
        delayedDoubleIntLiftedB T_s 1) 0 0 = T_s ^ 2 / 2 ∧
      (delayedDoubleIntPosC 1 * delayedDoubleIntLiftedA T_s 1 *
        delayedDoubleIntLiftedB T_s 1) 0 0 ≠ 0 := by
  have h0 := delayedDoubleInt_markov_zero_of_lt T_s (m := 1) (q := 0) le_rfl Nat.zero_lt_one
  have h1 := delayedDoubleInt_markov_at_delay T_s (m := 1) le_rfl
  simp only [pow_zero, Matrix.mul_one, pow_one] at h0 h1
  refine ⟨h0, h1, ?_⟩
  rw [h1]
  positivity [pow_ne_zero 2 hT]

/-- **Lifted relative degree theorem**: for every delay $m \in \mathbb{N}$ and sampling period
$T_s \neq 0$, the lifted double-integrator triple
$(A_{\mathrm{lift}}(T_s, m), B_{\mathrm{lift}}(T_s, m), C_{\mathrm{pos}}(m))$ has exact LTI
relative degree $\rho = m + 1$ (`HasLtiRelativeDegree`). -/
theorem delayedDoubleIntLifted_hasLtiRelativeDegree {T_s : ℝ} (hT : T_s ≠ 0) (m : ℕ) :
    HasLtiRelativeDegree (delayedDoubleIntLiftedA T_s m) (delayedDoubleIntLiftedB T_s m)
      (delayedDoubleIntPosC m) (m + 1) := by
  rw [hasLtiRelativeDegree_iff]
  refine ⟨Nat.succ_pos m, fun q hq ↦ ?_, fun hzero ↦ ?_⟩
  · have hm : 1 ≤ m := by omega
    exact delayedDoubleInt_markov_zero_of_lt T_s hm (by omega)
  · have h00 : ((delayedDoubleIntPosC m * delayedDoubleIntLiftedA T_s m ^ m *
        delayedDoubleIntLiftedB T_s m : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 0 :=
      congrFun (congrFun hzero 0) 0
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, Matrix.mul_one] at h00
      exact (doubleInt_undelayed_relDeg_one hT).2 h00
    · rw [delayedDoubleInt_markov_at_delay T_s hm] at h00
      have hpos : 0 < T_s ^ 2 / 2 := by positivity [pow_ne_zero 2 hT]
      linarith

/-- For $m = 1$ ($\rho = 2$) and $T_s \neq 0$, extending the prediction horizon to $\ell_h = 3 > 2$
reduces the relative degree of the constant-input horizon system $(A_{\mathrm{lift}, 3},
B_{\mathrm{lift}, 3}, C_{\mathrm{pos}})$ to $1$ (`HasLtiRelativeDegree ... 1`), whereas at
$\ell_h = 1$ the horizon system still has relative degree $2$. -/
theorem delayedDoubleInt_delay1_pred3_relDeg_one {T_s : ℝ} (hT : T_s ≠ 0) :
    HasLtiRelativeDegree
      (predStateMatrix (delayedDoubleIntLiftedA T_s 1) 3)
      (predInputMatrix (delayedDoubleIntLiftedA T_s 1) (delayedDoubleIntLiftedB T_s 1) 3)
      (delayedDoubleIntPosC 1) 1 := by
  have hrel2 : HasLtiRelativeDegree (delayedDoubleIntLiftedA T_s 1)
      (delayedDoubleIntLiftedB T_s 1) (delayedDoubleIntPosC 1) 2 :=
    delayedDoubleIntLifted_hasLtiRelativeDegree hT 1
  have hmark2 : ((delayedDoubleIntPosC 1 * delayedDoubleIntLiftedA T_s 1 ^ 2 *
      delayedDoubleIntLiftedB T_s 1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) =
      3 * T_s ^ 2 / 2 := by
    rw [sq, Matrix.mul_assoc, Matrix.mul_assoc]
    have hAB : (delayedDoubleIntLiftedA T_s 1 * delayedDoubleIntLiftedB T_s 1 :
        Matrix (Fin 3) (Fin 1) ℝ) = Matrix.of ![![T_s ^ 2 / 2], ![T_s], ![0]] := by
      ext i j
      fin_cases j
      fin_cases i <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, delayedDoubleIntLiftedA_def,
          delayedDoubleIntLiftedB_def, doubleIntA_apply, doubleIntB_apply]
    rw [hAB]
    simp [Matrix.mul_apply, Fin.sum_univ_three, delayedDoubleIntPosC_def,
      delayedDoubleIntLiftedA_def, doubleIntA_apply, doubleIntB_apply]
    ring
  refine hasLtiRelativeDegree_pred_ceil hrel2 (l_h := 3) (by norm_num) ?_
  intro hzero
  have h00 : ((delayedDoubleIntPosC 1 * predStateMatrix (delayedDoubleIntLiftedA T_s 1) 3 ^ 0 *
      predInputMatrix (delayedDoubleIntLiftedA T_s 1) (delayedDoubleIntLiftedB T_s 1) 3 :
      Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 0 := congrFun (congrFun hzero 0) 0
  rw [pred_markov_eq_sum] at h00
  simp only [zero_mul, zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Matrix.add_apply, pow_zero, Matrix.mul_one, pow_one,
    (delayedDoubleInt_delay1_horizon_comparison hT).1,
    (delayedDoubleInt_delay1_horizon_comparison hT).2.1, hmark2] at h00
  have hpos : 0 < T_s ^ 2 := sq_pos_of_ne_zero hT
  linarith

/-- Initial lifted state $z_0 = [x_0^\top, u_{-m}, \dots, u_{-1}]^\top \in \mathbb{R}^{2+m}$
for realizing `delayedDoubleIntRollout T_s m x₀ u_hist` via `Matrix.controlTrajectory`. -/
def delayedDoubleIntLiftedInit (m : ℕ) (x₀ : Fin 2 → ℝ) (u_hist : ℤ → ℝ) :
    Fin (2 + m) → ℝ :=
  fun i ↦ if hi : i.val < 2 then x₀ ⟨i.val, hi⟩ else u_hist ((i.val : ℤ) - 2 - (m : ℤ))

/-- **Exact state-space realization of the delayed double integrator**: the first two coordinates
of `Matrix.controlTrajectory (delayedDoubleIntLiftedA T_s m) (delayedDoubleIntLiftedB T_s m)`
initialized at `delayedDoubleIntLiftedInit m x₀ u_hist` coincide identically with
`delayedDoubleIntRollout T_s m x₀ u_hist` for all $k \in \mathbb{N}$. -/
theorem delayedDoubleIntLifted_trajectory_eq_rollout (T_s : ℝ) (m : ℕ) (x₀ : Fin 2 → ℝ)
    (u_hist : ℤ → ℝ) (k : ℕ) :
    (∀ (i : Fin (2 + m)) (hi : i.val < 2),
      Matrix.controlTrajectory (delayedDoubleIntLiftedA T_s m) (delayedDoubleIntLiftedB T_s m)
        (delayedDoubleIntLiftedInit m x₀ u_hist) (fun t ↦ ![u_hist t]) k i =
        delayedDoubleIntRollout T_s m x₀ u_hist k ⟨i.val, hi⟩) ∧
      ∀ (i : Fin (2 + m)), ¬ i.val < 2 →
        Matrix.controlTrajectory (delayedDoubleIntLiftedA T_s m) (delayedDoubleIntLiftedB T_s m)
          (delayedDoubleIntLiftedInit m x₀ u_hist) (fun t ↦ ![u_hist t]) k i =
          u_hist ((k : ℤ) + (i.val : ℤ) - 2 - (m : ℤ)) := by
  induction k with
  | zero =>
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp [Matrix.controlTrajectory_zero, delayedDoubleIntLiftedInit, hi]
    · simp [Matrix.controlTrajectory_zero, delayedDoubleIntLiftedInit, hi]
  | succ k ih =>
    rcases ih with ⟨ih_x, ih_u⟩
    set z := Matrix.controlTrajectory (delayedDoubleIntLiftedA T_s m)
      (delayedDoubleIntLiftedB T_s m) (delayedDoubleIntLiftedInit m x₀ u_hist)
      (fun t ↦ ![u_hist t]) k
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Matrix.controlTrajectory_succ, delayedDoubleIntRollout_succ, Pi.add_apply]
      change (delayedDoubleIntLiftedA T_s m *ᵥ z) i +
          (delayedDoubleIntLiftedB T_s m *ᵥ ![u_hist k]) i = _
      rw [delayedDoubleIntStep_def, Pi.add_apply]
      have h0 : (⟨0, by omega⟩ : Fin (2 + m)).val < 2 := Nat.zero_lt_two
      have h1 : (⟨1, by omega⟩ : Fin (2 + m)).val < 2 := Nat.one_lt_two
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hA : (delayedDoubleIntLiftedA T_s 0 *ᵥ z) i =
            (doubleIntA T_s *ᵥ delayedDoubleIntRollout T_s 0 x₀ u_hist k) ⟨i.val, hi⟩ := by
          rw [mulVec, dotProduct, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [delayedDoubleIntLiftedA_def, of_apply, hi, ↓reduceDIte]
          have hz0 := ih_x ⟨0, by omega⟩ h0
          have hz1 := ih_x ⟨1, by omega⟩ h1
          simpa [z] using congr_arg₂ (· + ·)
            (congr_arg (doubleIntA T_s ⟨i.val, hi⟩ 0 * ·) hz0)
            (congr_arg (doubleIntA T_s ⟨i.val, hi⟩ 1 * ·) hz1)
        have hB : (delayedDoubleIntLiftedB T_s 0 *ᵥ ![u_hist k]) i =
            (doubleIntB T_s *ᵥ ![u_hist ((k : ℤ) - (0 : ℕ))]) ⟨i.val, hi⟩ := by
          simp [mulVec, dotProduct, delayedDoubleIntLiftedB_def]
        rw [hA, hB]
      · have hB0 : (delayedDoubleIntLiftedB T_s m *ᵥ ![u_hist k]) i = 0 := by
          rw [mulVec, dotProduct, Fin.sum_univ_one]
          simp only [delayedDoubleIntLiftedB_def, of_apply]
          split_ifs <;> first | omega | simp
        rw [hB0, add_zero]
        have hsum : (delayedDoubleIntLiftedA T_s m *ᵥ z) i =
            doubleIntA T_s ⟨i.val, hi⟩ 0 * z ⟨0, by omega⟩ +
            doubleIntA T_s ⟨i.val, hi⟩ 1 * z ⟨1, by omega⟩ +
            doubleIntB T_s ⟨i.val, hi⟩ 0 * z ⟨2, by omega⟩ := by
          rw [mulVec, dotProduct]
          let e0 : Fin (2 + m) := ⟨0, by omega⟩
          let e1 : Fin (2 + m) := ⟨1, by omega⟩
          let e2 : Fin (2 + m) := ⟨2, by omega⟩
          let S : Finset (Fin (2 + m)) := {e0, e1, e2}
          have hrest : ∑ j ∈ Finset.univ, delayedDoubleIntLiftedA T_s m i j * z j =
              ∑ j ∈ S, delayedDoubleIntLiftedA T_s m i j * z j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
            have hj0 : j.val ≠ 0 := fun h ↦ hjS (by simp [S, e0, Fin.ext_iff, h])
            have hj1 : j.val ≠ 1 := fun h ↦ hjS (by simp [S, e1, Fin.ext_iff, h])
            have hj2 : j.val ≠ 2 := fun h ↦ hjS (by simp [S, e2, Fin.ext_iff, h])
            have hA0 : delayedDoubleIntLiftedA T_s m i j = 0 := by
              simp only [delayedDoubleIntLiftedA_def, of_apply, hi, ↓reduceDIte]
              split_ifs <;> first | omega | rfl
            rw [hA0, zero_mul]
          rw [hrest]
          have h01 : e0 ≠ e1 := by simp [e0, e1, Fin.ext_iff]
          have h02 : e0 ≠ e2 := by simp [e0, e2, Fin.ext_iff]
          have h12 : e1 ≠ e2 := by simp [e1, e2, Fin.ext_iff]
          simp only [S, Finset.sum_insert (show e0 ∉ ({e1, e2} : Finset (Fin (2 + m))) by
              simp [h01, h02]),
            Finset.sum_insert (show e1 ∉ ({e2} : Finset (Fin (2 + m))) by simp [h12]),
            Finset.sum_singleton]
          have hi' : i.val ≤ 1 := by omega
          have hAe0 : delayedDoubleIntLiftedA T_s m i e0 = doubleIntA T_s ⟨i.val, hi⟩ 0 := by
            simp [delayedDoubleIntLiftedA_def, hi', e0]
          have hAe1 : delayedDoubleIntLiftedA T_s m i e1 = doubleIntA T_s ⟨i.val, hi⟩ 1 := by
            simp [delayedDoubleIntLiftedA_def, hi', e1]
          have hAe2 : delayedDoubleIntLiftedA T_s m i e2 = doubleIntB T_s ⟨i.val, hi⟩ 0 := by
            simp [delayedDoubleIntLiftedA_def, hi', e2]
          rw [hAe0, hAe1, hAe2]
          ring
        have h2 : ¬(⟨2, by omega⟩ : Fin (2 + m)).val < 2 := by simp
        rw [hsum, ih_x ⟨0, by omega⟩ h0, ih_x ⟨1, by omega⟩ h1, ih_u ⟨2, by omega⟩ h2]
        have hidx : (k : ℤ) + ((⟨2, by omega⟩ : Fin (2 + m)).val : ℤ) - 2 - (m : ℤ) =
            (k : ℤ) - (m : ℤ) := by
          change (k : ℤ) + (2 : ℤ) - 2 - (m : ℤ) = (k : ℤ) - (m : ℤ)
          ring
        rw [hidx]
        simp [mulVec, dotProduct, Fin.sum_univ_two]
    · rw [Matrix.controlTrajectory_succ, Pi.add_apply]
      change (delayedDoubleIntLiftedA T_s m *ᵥ z) i +
          (delayedDoubleIntLiftedB T_s m *ᵥ ![u_hist k]) i = _
      by_cases hlast : i.val + 1 < 2 + m
      · have hB0 : (delayedDoubleIntLiftedB T_s m *ᵥ ![u_hist k]) i = 0 := by
          rw [mulVec, dotProduct, Fin.sum_univ_one]
          simp only [delayedDoubleIntLiftedB_def, of_apply]
          split_ifs <;> first | omega | simp
        rw [hB0, add_zero, mulVec, dotProduct]
        let nxt : Fin (2 + m) := ⟨i.val + 1, hlast⟩
        rw [Finset.sum_eq_single nxt]
        · have hi' : ¬i.val ≤ 1 := by omega
          have hA1 : delayedDoubleIntLiftedA T_s m i nxt = 1 := by
            simp [delayedDoubleIntLiftedA_def, hi', nxt, hlast]
          have hnxt : ¬nxt.val < 2 := by
            change ¬i.val + 1 < 2
            omega
          rw [hA1, one_mul, ih_u nxt hnxt]
          congr 1
          change (k : ℤ) + ((i.val + 1 : ℕ) : ℤ) - 2 - (m : ℤ) = _
          push_cast
          ring
        · intro j _ hjne
          have hjv : j.val ≠ i.val + 1 := fun h ↦ hjne (Fin.ext h)
          have hA0 : delayedDoubleIntLiftedA T_s m i j = 0 := by
            simp only [delayedDoubleIntLiftedA_def, of_apply, hi, ↓reduceDIte]
            split_ifs with hc
            · exact absurd hc.2 hjv
            · rfl
          rw [hA0, zero_mul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ nxt))
      · have hA0 : (delayedDoubleIntLiftedA T_s m *ᵥ z) i = 0 := by
          rw [mulVec, dotProduct]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hij : delayedDoubleIntLiftedA T_s m i j = 0 := by
            simp only [delayedDoubleIntLiftedA_def, of_apply, hi, ↓reduceDIte]
            split_ifs with hc
            · exact absurd hc.1 hlast
            · rfl
          rw [hij, zero_mul]
        rw [hA0, zero_add, mulVec, dotProduct, Fin.sum_univ_one]
        have hB1 : delayedDoubleIntLiftedB T_s m i 0 = 1 := by
          simp only [delayedDoubleIntLiftedB_def, of_apply]
          split_ifs <;> first | omega | rfl
        rw [hB1, one_mul, Matrix.cons_val_zero]
        congr 1
        have hiv : i.val = 1 + m := by omega
        push_cast [hiv]
        ring

end DelayedDynamicsAndRelativeDegree

/-! ### 3. Nominal LQR-integrator controller instantiation -/

section NominalLqrController

/-- Integrator output selection matrix $C_{\mathrm{int}} = [1 \; 0]$ selecting position error. -/
def doubleIntC_int : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![1, 0]]

/-- Definitional identity for `doubleIntC_int`. -/
theorem doubleIntC_int_def :
    doubleIntC_int = Matrix.of ![![1, 0]] := by rfl

/-- LQR gain $K_{\mathrm{lqr}} = [0.152 \; 0.542 \; 0.016]$ from Section V.A (line 1118). -/
noncomputable def doubleIntK_lqr : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  lqrGainFromFin (Matrix.of ![![0.152, 0.542, 0.016]])

/-- Definitional identity for `doubleIntK_lqr`. -/
theorem doubleIntK_lqr_def :
    doubleIntK_lqr = lqrGainFromFin (Matrix.of ![![0.152, 0.542, 0.016]]) := by rfl

/-- Reference state vector $[r_k, 0]^\top \in \mathbb{R}^2$ for position setpoint $r_k$. -/
def doubleIntRefVec (r_k : ℝ) : Fin 2 → ℝ :=
  ![r_k, 0]

/-- Definitional identity for `doubleIntRefVec`. -/
theorem doubleIntRefVec_def (r_k : ℝ) :
    doubleIntRefVec r_k = ![r_k, 0] := by rfl

@[simp, grind =]
lemma doubleIntRefVec_apply (r_k : ℝ) (i : Fin 2) :
    doubleIntRefVec r_k i = (![r_k, 0] : Fin 2 → ℝ) i := by rfl

/-- Nominal discrete-time LQR-integrator controller step (lines 1052–1055, 1118) calling
`lqrIntStep` with $C_{\mathrm{int}} = [1 \; 0]$, $\eta_{\mathrm{aw}} = 0.2$, $T_s = 1$,
$K_{\mathrm{lqr}} = [0.152 \; 0.542 \; 0.016]$, and reference vector $[r_k, 0]^\top$, returning
$(u_{\mathrm{r}, k}, e_{\mathrm{int}, k})$. -/
noncomputable def doubleIntNominalStep (x_k x_prev : Fin 2 → ℝ)
    (u_prev e_int_prev r_k r_prev : ℝ) : ℝ × ℝ :=
  let res := lqrIntStep (doubleIntRefVec r_k - x_k) (doubleIntRefVec r_prev - x_prev)
    ![u_prev] ![e_int_prev] doubleIntK_lqr 0.2 doubleIntC_int 1
  (res.1 0, res.2 0)

/-- Definitional identity for `doubleIntNominalStep`. -/
theorem doubleIntNominalStep_def (x_k x_prev : Fin 2 → ℝ)
    (u_prev e_int_prev r_k r_prev : ℝ) :
    doubleIntNominalStep x_k x_prev u_prev e_int_prev r_k r_prev =
      let res := lqrIntStep (doubleIntRefVec r_k - x_k) (doubleIntRefVec r_prev - x_prev)
        ![u_prev] ![e_int_prev] doubleIntK_lqr 0.2 doubleIntC_int 1
      (res.1 0, res.2 0) := by rfl

/-- Requested control $u_{\mathrm{r}, k}$ equals the updated integrator state
$e_{\mathrm{int}, k}$ in `doubleIntNominalStep`. -/
@[simp]
theorem doubleIntNominalStep_fst_eq_snd (x_k x_prev : Fin 2 → ℝ)
    (u_prev e_int_prev r_k r_prev : ℝ) :
    (doubleIntNominalStep x_k x_prev u_prev e_int_prev r_k r_prev).1 =
      (doubleIntNominalStep x_k x_prev u_prev e_int_prev r_k r_prev).2 := by
  rw [doubleIntNominalStep_def]
  simp

/-- Closed-form scalar update of `doubleIntNominalStep` for $T_s = 1$, $\eta_{\mathrm{aw}} = 0.2$,
and $K_{\mathrm{lqr}} = [0.152 \; 0.542 \; 0.016]$. -/
theorem doubleIntNominalStep_eq (x_k x_prev : Fin 2 → ℝ)
    (u_prev e_int_prev r_k r_prev : ℝ) :
    (doubleIntNominalStep x_k x_prev u_prev e_int_prev r_k r_prev).2 =
      0.8 * e_int_prev + 0.2 * u_prev +
        (0.152 * ((r_k - x_k 0) - (r_prev - x_prev 0)) +
          0.542 * (-x_k 1 - -x_prev 1) + 0.016 * (r_k - x_k 0)) := by
  rw [doubleIntNominalStep_def]
  dsimp only
  rw [lqrIntStep_eq_antiWindup_update]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, one_mul]
  rw [doubleIntK_lqr_def, lqrGainFromFin_mulVec_augError, Fin.sum_univ_two, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  simp only [doubleIntC_int_def, doubleIntRefVec_apply, Pi.sub_apply, mulVec, dotProduct,
    Fin.sum_univ_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, div_one, one_mul,
    zero_mul, add_zero]
  have hk0 : (![0.152, 0.542, 0.016] : Fin (2 + 1) → ℝ)
      (Fin.castAdd (n := 2) (m := 1) 0) = 0.152 := rfl
  have hk1 : (![0.152, 0.542, 0.016] : Fin (2 + 1) → ℝ)
      (Fin.castAdd (n := 2) (m := 1) 1) = 0.542 := rfl
  have hk2 : (![0.152, 0.542, 0.016] : Fin (2 + 1) → ℝ)
      (Fin.natAdd (n := 2) (m := 1) 0) = 0.016 := rfl
  rw [hk0, hk1, hk2]
  ring

/-- At steady state $x_k = x_{k-1} = [r, 0]^\top$, $r_k = r_{k-1} = r$, and
$u_{k-1} = e_{\mathrm{int}, k-1} = 0$, `doubleIntNominalStep` outputs $(0, 0)$. -/
theorem doubleIntNominalStep_equilibrium (r : ℝ) :
    doubleIntNominalStep ![r, 0] ![r, 0] 0 0 r r = (0, 0) := by
  ext
  · rw [doubleIntNominalStep_fst_eq_snd, doubleIntNominalStep_eq]
    simp
  · rw [doubleIntNominalStep_eq]
    simp

end NominalLqrController

/-! ### 4. Polytopic box constraints and 1D PCBF QP solver -/

section PolytopicBoxAndPcbfQp

/-- Polytopic CBF offset vector
$b_{\mathrm{cbf}} = [-x_{1,\min}, x_{1,\max}, -x_{2,\min}, x_{2,\max}]^\top$ for the barrier
$h(x) = A_{\mathrm{cbf}} x + b_{\mathrm{cbf}} \ge 0$ (`main.tex`, line 1097). -/
def doubleIntBoxCbfRHS (x1_min x1_max x2_min x2_max : ℝ) : Fin 4 → ℝ :=
  ![-x1_min, x1_max, -x2_min, x2_max]

/-- Definitional identity for `doubleIntBoxCbfRHS`. -/
theorem doubleIntBoxCbfRHS_def (x1_min x1_max x2_min x2_max : ℝ) :
    doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max = ![-x1_min, x1_max, -x2_min, x2_max] := by rfl

@[simp, grind =]
lemma doubleIntBoxCbfRHS_apply (x1_min x1_max x2_min x2_max : ℝ) (i : Fin 4) :
    doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max i =
      ![-x1_min, x1_max, -x2_min, x2_max] i := by rfl

/-- Nonnegativity $A_{\mathrm{cbf}} x + b_{\mathrm{cbf}} \ge 0$ (`main.tex`, line 1093) is
equivalent to $x_{1,\min} \le x_1 \le x_{1,\max}$ and $x_{2,\min} \le x_2 \le x_{2,\max}$. -/
theorem doubleIntBoxCbf_nonneg_iff (x1_min x1_max x2_min x2_max : ℝ) (x : Fin 2 → ℝ) :
    0 ≤ boxPolytopeMatrix *ᵥ x + doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max ↔
      x ∈ polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS x1_min x1_max x2_min x2_max) := by
  rw [mem_polytopicSet_boxPolytope_iff, Pi.le_def]
  have hfin4 : ∀ P : Fin 4 → Prop, (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [hfin4]
  simp only [Pi.zero_apply, Pi.add_apply, boxPolytopeMatrix_mulVec, doubleIntBoxCbfRHS_apply]
  change (0 ≤ x 0 + -x1_min ∧ 0 ≤ -x 0 + x1_max ∧ 0 ≤ x 1 + -x2_min ∧ 0 ≤ -x 1 + x2_max) ↔ _
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hp1, hp2⟩, ⟨hv1, hv2⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Feasible scalar control set for the double integrator PCBF inequality
$A_{\mathrm{cbf}} B_{\ell_h} \nu \ge A_{\mathrm{cbf}} (\gamma I_2 - A_{\ell_h}) x -
(1 - \gamma) b_{\mathrm{cbf}}$ (`\label{eq:mpcbf_3}`, lines 1111–1113), defined directly via
`pcbfFilterRHS` and `pcbfFilterMatrix`. -/
def doubleIntPcbfFeasible (T_s : ℝ) (l_h : ℕ) (γ x1_min x1_max x2_min x2_max : ℝ)
    (x : Fin 2 → ℝ) : Set ℝ :=
  {ν : ℝ |
    pcbfFilterRHS (doubleIntA T_s) boxPolytopeMatrix
        (doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max) l_h γ x ≤
      pcbfFilterMatrix (doubleIntA T_s) (doubleIntB T_s) boxPolytopeMatrix l_h *ᵥ ![ν]}

/-- Definitional identity for `doubleIntPcbfFeasible`. -/
theorem doubleIntPcbfFeasible_def (T_s : ℝ) (l_h : ℕ) (γ x1_min x1_max x2_min x2_max : ℝ)
    (x : Fin 2 → ℝ) :
    doubleIntPcbfFeasible T_s l_h γ x1_min x1_max x2_min x2_max x =
      {ν : ℝ |
        pcbfFilterRHS (doubleIntA T_s) boxPolytopeMatrix
            (doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max) l_h γ x ≤
          pcbfFilterMatrix (doubleIntA T_s) (doubleIntB T_s) boxPolytopeMatrix l_h *ᵥ ![ν]} := by
  rfl

/-- Explicit matrix-vector form of `doubleIntPcbfFeasible`. -/
theorem mem_doubleIntPcbfFeasible_iff (T_s : ℝ) (l_h : ℕ) (γ x1_min x1_max x2_min x2_max : ℝ)
    (x : Fin 2 → ℝ) (ν : ℝ) :
    ν ∈ doubleIntPcbfFeasible T_s l_h γ x1_min x1_max x2_min x2_max x ↔
      boxPolytopeMatrix *ᵥ (γ • x - doubleIntA T_s ^ l_h *ᵥ x) -
        (1 - γ) • doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max ≤
          boxPolytopeMatrix *ᵥ (doubleIntPredB T_s l_h *ᵥ ![ν]) := by
  have hlhs : pcbfFilterRHS (doubleIntA T_s) boxPolytopeMatrix
        (doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max) l_h γ x =
      boxPolytopeMatrix *ᵥ (γ • x - doubleIntA T_s ^ l_h *ᵥ x) -
        (1 - γ) • doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max := by
    rw [pcbfFilterRHS_def, predStateMatrix_def]
    dsimp only
    rw [← Matrix.mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
  have hrhs : pcbfFilterMatrix (doubleIntA T_s) (doubleIntB T_s) boxPolytopeMatrix l_h *ᵥ ![ν] =
      boxPolytopeMatrix *ᵥ (doubleIntPredB T_s l_h *ᵥ ![ν]) := by
    rw [pcbfFilterMatrix_def, ← doubleIntPredB_def, Matrix.mulVec_mulVec]
  rw [doubleIntPcbfFeasible_def, Set.mem_ofPred_eq, hlhs, hrhs]

/-- First lower bound on $\nu$ from row `0` ($x_1 \ge x_{1,\min}$) of the PCBF inequality. -/
noncomputable def doubleIntPcbfLower1 (T_s : ℝ) (l_h : ℕ) (γ x1_min : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (γ * x 0 - x 0 - (l_h : ℝ) * T_s * x 1 + (1 - γ) * x1_min) /
    ((l_h : ℝ) ^ 2 * T_s ^ 2 / 2)

/-- Second lower bound on $\nu$ from row `2` ($x_2 \ge x_{2,\min}$) of the PCBF inequality. -/
noncomputable def doubleIntPcbfLower2 (T_s : ℝ) (l_h : ℕ) (γ x2_min : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (γ * x 1 - x 1 + (1 - γ) * x2_min) / ((l_h : ℝ) * T_s)

/-- Combined scalar lower bound $L(x)$ from rows `0` and `2`. -/
noncomputable def doubleIntPcbfLowerBound (T_s : ℝ) (l_h : ℕ) (γ x1_min x2_min : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  max (doubleIntPcbfLower1 T_s l_h γ x1_min x) (doubleIntPcbfLower2 T_s l_h γ x2_min x)

/-- First upper bound on $\nu$ from row `1` ($x_1 \le x_{1,\max}$) of the PCBF inequality. -/
noncomputable def doubleIntPcbfUpper1 (T_s : ℝ) (l_h : ℕ) (γ x1_max : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (γ * x 0 - x 0 - (l_h : ℝ) * T_s * x 1 + (1 - γ) * x1_max) /
    ((l_h : ℝ) ^ 2 * T_s ^ 2 / 2)

/-- Second upper bound on $\nu$ from row `3` ($x_2 \le x_{2,\max}$) of the PCBF inequality. -/
noncomputable def doubleIntPcbfUpper2 (T_s : ℝ) (l_h : ℕ) (γ x2_max : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (γ * x 1 - x 1 + (1 - γ) * x2_max) / ((l_h : ℝ) * T_s)

/-- Combined scalar upper bound $U(x)$ from rows `1` and `3`. -/
noncomputable def doubleIntPcbfUpperBound (T_s : ℝ) (l_h : ℕ) (γ x1_max x2_max : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  min (doubleIntPcbfUpper1 T_s l_h γ x1_max x) (doubleIntPcbfUpper2 T_s l_h γ x2_max x)

/-- For $T_s > 0$ and $\ell_h \ge 1$, the 4 vector PCBF inequalities reduce explicitly to the
closed interval $[L(x), U(x)]$ determined by rows `0, 2` (lower bounds) and rows `1, 3`
(upper bounds). -/
theorem doubleIntPcbfConstraints_iff {T_s : ℝ} (hT : 0 < T_s) {l_h : ℕ} (hl : 1 ≤ l_h)
    (γ x1_min x1_max x2_min x2_max : ℝ) (x : Fin 2 → ℝ) (ν : ℝ) :
    ν ∈ doubleIntPcbfFeasible T_s l_h γ x1_min x1_max x2_min x2_max x ↔
      ν ∈ Icc (doubleIntPcbfLowerBound T_s l_h γ x1_min x2_min x)
        (doubleIntPcbfUpperBound T_s l_h γ x1_max x2_max x) := by
  have hl_pos : (0 : ℝ) < (l_h : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hl)
  have hc1 : 0 < (l_h : ℝ) ^ 2 * T_s ^ 2 / 2 := by positivity
  have hc2 : 0 < (l_h : ℝ) * T_s := mul_pos hl_pos hT
  have hfin4 : ∀ P : Fin 4 → Prop, (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [mem_doubleIntPcbfFeasible_iff, Pi.le_def, hfin4, doubleIntA_pow, doubleIntPredB_eq]
  have hAx : Matrix.of ![![1, (l_h : ℝ) * T_s], ![0, 1]] *ᵥ x =
      ![x 0 + (l_h : ℝ) * T_s * x 1, x 1] := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hBu : Matrix.of ![![(l_h : ℝ) ^ 2 * T_s ^ 2 / 2], ![(l_h : ℝ) * T_s]] *ᵥ ![ν] =
      ![(l_h : ℝ) ^ 2 * T_s ^ 2 / 2 * ν, (l_h : ℝ) * T_s * ν] := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct]
  rw [hAx, hBu, boxPolytopeMatrix_mulVec, boxPolytopeMatrix_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, doubleIntBoxCbfRHS_apply,
    mem_Icc, doubleIntPcbfLowerBound, doubleIntPcbfUpperBound, max_le_iff, le_min_iff,
    doubleIntPcbfLower1, doubleIntPcbfLower2, doubleIntPcbfUpper1, doubleIntPcbfUpper2]
  change (γ * x 0 - (x 0 + (l_h : ℝ) * T_s * x 1) - (1 - γ) * -x1_min ≤
        (l_h : ℝ) ^ 2 * T_s ^ 2 / 2 * ν ∧
      -(γ * x 0 - (x 0 + (l_h : ℝ) * T_s * x 1)) - (1 - γ) * x1_max ≤
        -((l_h : ℝ) ^ 2 * T_s ^ 2 / 2 * ν) ∧
      γ * x 1 - x 1 - (1 - γ) * -x2_min ≤ (l_h : ℝ) * T_s * ν ∧
      -(γ * x 1 - x 1) - (1 - γ) * x2_max ≤ -((l_h : ℝ) * T_s * ν)) ↔ _
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨⟨(div_le_iff₀ hc1).mpr (by linarith), (div_le_iff₀ hc2).mpr (by linarith)⟩,
      ⟨(le_div_iff₀ hc1).mpr (by linarith), (le_div_iff₀ hc2).mpr (by linarith)⟩⟩
  · rintro ⟨⟨hl1, hl2⟩, ⟨hu1, hu2⟩⟩
    have hl1' := (div_le_iff₀ hc1).mp hl1
    have hl2' := (div_le_iff₀ hc2).mp hl2
    have hu1' := (le_div_iff₀ hc1).mp hu1
    have hu2' := (le_div_iff₀ hc2).mp hu2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Closed-form 1D PCBF quadratic program solver $\arg\min_{\nu \in [L, U]} |\nu - u_r|$ given by
`scalarLinearProjector` onto the feasible interval $[L, U]$. -/
noncomputable def doubleIntPcbfFilter (T_s : ℝ) (l_h : ℕ) (γ x1_min x1_max x2_min x2_max : ℝ)
    (x : Fin 2 → ℝ) (u_r : ℝ)
    (hLU : doubleIntPcbfLowerBound T_s l_h γ x1_min x2_min x ≤
      doubleIntPcbfUpperBound T_s l_h γ x1_max x2_max x) : ℝ :=
  scalarLinearProjector (doubleIntPcbfLowerBound T_s l_h γ x1_min x2_min x)
    (doubleIntPcbfUpperBound T_s l_h γ x1_max x2_max x) hLU u_r

/-- Definitional identity for `doubleIntPcbfFilter`. -/
theorem doubleIntPcbfFilter_def (T_s : ℝ) (l_h : ℕ) (γ x1_min x1_max x2_min x2_max : ℝ)
    (x : Fin 2 → ℝ) (u_r : ℝ)
    (hLU : doubleIntPcbfLowerBound T_s l_h γ x1_min x2_min x ≤
      doubleIntPcbfUpperBound T_s l_h γ x1_max x2_max x) :
    doubleIntPcbfFilter T_s l_h γ x1_min x1_max x2_min x2_max x u_r hLU =
      scalarLinearProjector (doubleIntPcbfLowerBound T_s l_h γ x1_min x2_min x)
        (doubleIntPcbfUpperBound T_s l_h γ x1_max x2_max x) hLU u_r := by rfl

/-- The closed-form projection filter `doubleIntPcbfFilter` satisfies the PCBF constraints. -/
theorem doubleIntPcbfFilter_mem_feasible {T_s : ℝ} (hT : 0 < T_s) {l_h : ℕ} (hl : 1 ≤ l_h)
    (γ x1_min x1_max x2_min x2_max : ℝ) (x : Fin 2 → ℝ) (u_r : ℝ)
    (hLU : doubleIntPcbfLowerBound T_s l_h γ x1_min x2_min x ≤
      doubleIntPcbfUpperBound T_s l_h γ x1_max x2_max x) :
    doubleIntPcbfFilter T_s l_h γ x1_min x1_max x2_min x2_max x u_r hLU ∈
      doubleIntPcbfFeasible T_s l_h γ x1_min x1_max x2_min x2_max x := by
  rw [doubleIntPcbfConstraints_iff hT hl, doubleIntPcbfFilter_def]
  exact scalarLinearProjector_mem_Icc _ _ hLU u_r

/-- **1D PCBF least-squares optimality**: `doubleIntPcbfFilter` minimizes $|\nu - u_r|$ over all
feasible controls $\nu \in \text{doubleIntPcbfFeasible}$. -/
theorem doubleIntPcbfFilter_minimizes_abs {T_s : ℝ} (hT : 0 < T_s) {l_h : ℕ} (hl : 1 ≤ l_h)
    (γ x1_min x1_max x2_min x2_max : ℝ) (x : Fin 2 → ℝ) (u_r : ℝ)
    (hLU : doubleIntPcbfLowerBound T_s l_h γ x1_min x2_min x ≤
      doubleIntPcbfUpperBound T_s l_h γ x1_max x2_max x)
    {ν : ℝ} (hν : ν ∈ doubleIntPcbfFeasible T_s l_h γ x1_min x1_max x2_min x2_max x) :
    |doubleIntPcbfFilter T_s l_h γ x1_min x1_max x2_min x2_max x u_r hLU - u_r| ≤
      |ν - u_r| := by
  rw [doubleIntPcbfConstraints_iff hT hl] at hν
  rw [doubleIntPcbfFilter_def, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact scalarLinearProjector_dist_le hLU u_r hν

/-- Affine box CBF geometric decay condition $h_{\mathrm{cbf}}(x_{k+\ell_h}) \ge \gamma
h_{\mathrm{cbf}}(x_k)$ for $h_{\mathrm{cbf}}(x) = A_{\mathrm{cbf}} x + b_{\mathrm{cbf}}$
(`main.tex`, line 1093), proved directly via `pcbf_filter_iff_barrier_decay`. -/
theorem doubleIntBoxBarrier_geometric_iff (T_s : ℝ) (l_h : ℕ) (γ x1_min x1_max x2_min x2_max : ℝ)
    (x : Fin 2 → ℝ) (ν : ℝ) :
    γ • (boxPolytopeMatrix *ᵥ x + doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max) ≤
      boxPolytopeMatrix *ᵥ
        (doubleIntA T_s ^ l_h *ᵥ x + doubleIntPredB T_s l_h *ᵥ ![ν]) +
        doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max ↔
      ν ∈ doubleIntPcbfFeasible T_s l_h γ x1_min x1_max x2_min x2_max x := by
  have hiff := pcbf_filter_iff_barrier_decay (doubleIntA T_s) (doubleIntB T_s) boxPolytopeMatrix
    (doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max) l_h γ x ![ν]
  rw [doubleIntPcbfFeasible_def, Set.mem_ofPred_eq, hiff, polytopicBarrier_def,
    predStateMatrix_def, ← doubleIntPredB_def]

/-- **Double integrator PCBF closed-loop forward invariance**: instantiating
`pcbf_closedLoop_mem_cbfSafeSet` on the horizon-$\ell_h$ double integrator guarantees that any
trajectory starting in the box $[x_{1,\min}, x_{1,\max}] \times [x_{2,\min}, x_{2,\max}]$ whose
controls satisfy `doubleIntPcbfFeasible` remains inside the box for all steps $j \in \mathbb{N}$. -/
theorem doubleInt_pcbf_closedLoop_safe (T_s : ℝ) (l_h : ℕ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (x1_min x1_max x2_min x2_max : ℝ) {χ₀ : Fin 2 → ℝ} (v : ℕ → ℝ)
    (hx₀ : χ₀ ∈ polytopicSet boxPolytopeMatrix
      (boxPolytopeUpperRHS x1_min x1_max x2_min x2_max))
    (hfilter : ∀ j : ℕ,
      v j ∈ doubleIntPcbfFeasible T_s l_h γ x1_min x1_max x2_min x2_max
        (Matrix.controlTrajectory (predStateMatrix (doubleIntA T_s) l_h)
          (predInputMatrix (doubleIntA T_s) (doubleIntB T_s) l_h) χ₀ (fun k ↦ ![v k]) j))
    (j : ℕ) :
    Matrix.controlTrajectory (predStateMatrix (doubleIntA T_s) l_h)
      (predInputMatrix (doubleIntA T_s) (doubleIntB T_s) l_h) χ₀ (fun k ↦ ![v k]) j ∈
        polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS x1_min x1_max x2_min x2_max) := by
  have hx₀' : χ₀ ∈ cbfSafeSet
      (polytopicBarrier boxPolytopeMatrix (doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max)) := by
    rw [mem_cbfSafeSet_iff]
    intro i
    rw [polytopicBarrier_apply]
    exact ((doubleIntBoxCbf_nonneg_iff x1_min x1_max x2_min x2_max χ₀).mpr hx₀) i
  have hmem := pcbf_closedLoop_mem_cbfSafeSet (doubleIntA T_s) (doubleIntB T_s) boxPolytopeMatrix
    (doubleIntBoxCbfRHS x1_min x1_max x2_min x2_max) l_h hγ (fun k ↦ ![v k]) hx₀' hfilter j
  rw [mem_cbfSafeSet_iff] at hmem
  exact (doubleIntBoxCbf_nonneg_iff x1_min x1_max x2_min x2_max _).mp fun i ↦ by
    simpa only [polytopicBarrier_apply, Pi.zero_apply, Pi.add_apply] using hmem i

end PolytopicBoxAndPcbfQp

/-! ### 5. Feasible and infeasible command parameter regimes -/

section FeasibleAndInfeasibleRegimes

/-- Feasible command safe box $[-8, 8] \times [-0.5, 0.5]$ (Section V.A, line 1129). -/
def doubleIntFeasibleBox : Set (Fin 2 → ℝ) :=
  polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS (-8) 8 (-0.5) 0.5)

/-- Definitional identity for `doubleIntFeasibleBox`. -/
theorem doubleIntFeasibleBox_def :
    doubleIntFeasibleBox =
      polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS (-8) 8 (-0.5) 0.5) := by rfl

/-- Infeasible command safe box $[-4, 4] \times [-0.5, 0.5]$ (Section V.A, line 1161). -/
def doubleIntInfeasibleBox : Set (Fin 2 → ℝ) :=
  polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS (-4) 4 (-0.5) 0.5)

/-- Definitional identity for `doubleIntInfeasibleBox`. -/
theorem doubleIntInfeasibleBox_def :
    doubleIntInfeasibleBox =
      polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS (-4) 4 (-0.5) 0.5) := by rfl

/-- In the feasible command case ($r_k \equiv 5$, $x_1 \in [-8, 8]$, $x_2 \in [-0.5, 0.5]$), the
target equilibrium state $[5, 0]^\top$ lies inside `doubleIntFeasibleBox`. -/
theorem doubleIntTarget_mem_feasibleBox :
    doubleIntRefVec 5 ∈ doubleIntFeasibleBox := by
  rw [doubleIntFeasibleBox_def, mem_polytopicSet_boxPolytope_iff]
  simp only [doubleIntRefVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The target equilibrium $[5, 0]^\top$ is invariant under `doubleIntA 1` with zero control input
$u = 0$. -/
theorem doubleIntTarget_invariant_zero_input :
    doubleIntA 1 *ᵥ doubleIntRefVec 5 + doubleIntB 1 *ᵥ ![0] = doubleIntRefVec 5 := by
  ext i
  fin_cases i <;> simp [doubleIntRefVec_def]

/-- In the infeasible command case ($r_k \equiv 5$, $x_1 \in [-4, 4]$, $x_2 \in [-0.5, 0.5]$), the
target equilibrium $[5, 0]^\top$ lies outside `doubleIntInfeasibleBox`. -/
theorem doubleIntTarget_not_mem_infeasibleBox :
    doubleIntRefVec 5 ∉ doubleIntInfeasibleBox := by
  rw [doubleIntInfeasibleBox_def, mem_polytopicSet_boxPolytope_iff]
  simp only [doubleIntRefVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- No state with position $x_1 = 5$ belongs to `doubleIntInfeasibleBox`, so exact asymptotic
reference tracking $r_k \equiv 5$ is incompatible with the box constraint $x_{1,k} \in [-4, 4]$. -/
theorem doubleIntTracking_incompatible_with_infeasibleBox {x : Fin 2 → ℝ} (hx : x 0 = 5) :
    x ∉ doubleIntInfeasibleBox := by
  intro hmem
  rw [doubleIntInfeasibleBox_def, mem_polytopicSet_boxPolytope_iff] at hmem
  linarith

/-- For any state $x \in [-4, 4] \times [-0.5, 0.5]$ and any control $\nu \in \mathbb{R}$
satisfying the $\ell_h = 3$, $\gamma = 0.6$, $T_s = 1$ box CBF geometric step condition, the
$3$-step predicted state $A^3 x + B_3 [\nu]^\top$ remains in `doubleIntInfeasibleBox`. -/
theorem doubleIntPred3_mem_infeasibleBox {x : Fin 2 → ℝ} (hx : x ∈ doubleIntInfeasibleBox)
    {ν : ℝ}
    (hfilter : ν ∈ doubleIntPcbfFeasible 1 3 0.6 (-4) 4 (-0.5) 0.5 x) :
    doubleIntA 1 ^ 3 *ᵥ x + doubleIntPredB 1 3 *ᵥ ![ν] ∈ doubleIntInfeasibleBox := by
  rw [doubleIntInfeasibleBox_def, ← doubleIntBoxCbf_nonneg_iff, Pi.le_def] at hx ⊢
  have hgeom := (doubleIntBoxBarrier_geometric_iff 1 3 0.6 (-4) 4 (-0.5) 0.5 x ν).mpr hfilter
  intro i
  exact le_trans (mul_nonneg (by norm_num) (hx i)) (hgeom i)

/-- **Infeasible-command box invariance**: any trajectory $x : \mathbb{N} \to \mathbb{R}^2$
starting in `doubleIntInfeasibleBox` ($[-4, 4] \times [-0.5, 0.5]$) whose affine box barrier
satisfies $h_{\mathrm{cbf}}(x_{k+1}) \ge 0.6 \, h_{\mathrm{cbf}}(x_k)$ at every step $k \ge 0$
remains inside `doubleIntInfeasibleBox` for all $k \ge 0$. -/
theorem doubleIntInfeasibleBox_rollout_mem {x : ℕ → Fin 2 → ℝ}
    (hx₀ : x 0 ∈ doubleIntInfeasibleBox)
    (hstep : ∀ k : ℕ,
      (0.6 : ℝ) • (boxPolytopeMatrix *ᵥ x k + doubleIntBoxCbfRHS (-4) 4 (-0.5) 0.5) ≤
        boxPolytopeMatrix *ᵥ x (k + 1) + doubleIntBoxCbfRHS (-4) 4 (-0.5) 0.5)
    (k : ℕ) :
    x k ∈ doubleIntInfeasibleBox := by
  rw [doubleIntInfeasibleBox_def, ← doubleIntBoxCbf_nonneg_iff] at hx₀ ⊢
  exact cbf_nonneg_of_geometric_step
    (h := fun z : Fin 2 → ℝ ↦ boxPolytopeMatrix *ᵥ z + doubleIntBoxCbfRHS (-4) 4 (-0.5) 0.5)
    (γ := 0.6) ⟨by norm_num, by norm_num⟩ hx₀ hstep k

end FeasibleAndInfeasibleRegimes

end Papers.arxiv_2510_01059
