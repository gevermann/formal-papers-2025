module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Sun, Xianping Wu, Xun Li, "Weak
   Closed-loop Solvability for Discrete-time Linear-Quadratic Optimal Control",
   arXiv:2502.11415, https://arxiv.org/abs/2502.11415. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11415.WeakClosedLoop

/-!
# Illustrative Examples and Formalization-Note Counterexamples

Formalization of the scalar 2-step example in `arXiv:2502.11415v1` (Example 1 and Section V
Numerical Example) together with concrete, self-contained counterexamples for the five points
documented in `README.md#formalization-notes`.

## Main declarations

- `example1Sys`, `example1Sys_isUniformlyBounded`, `example1Sys_riccatiBackwardSeq`,
  `example1Sys_not_regular`, `example1Sys_riccatiKhat_cost`, `example1Sys_linear_feedback_cost`,
  `example1Sys_not_openLoopSolvable`, `example1Sys_perturbedRiccati_formula`:
  Example 1 and Section V ($N = 2, n = 1, m = 1, A = 1, B = 1, Q = 0, S = 0, R = -1, H = 1$).
- `thm1CounterSys`, `thm1CounterSys_isUniformlyBounded`, `thm1CounterSys_isClosedLoopOptimal`,
  `thm1CounterSys_not_regular_and_no_kkt`, `thm1CounterSys_no_regularRiccatiSol`:
  counterexample showing Theorem 1 necessity requires surjectivity of $\Phi_{t,0}$.
- `coercNonUniqueSys`, `coercNonUniqueSys_isUniformlyBounded`, `coercNonUniqueSys_coercive`,
  `coercNonUniqueSys_nonunique_closedLoopOptimal`,
  `coercNonUniqueSys_perturbed_nonunique_closedLoopOptimal`:
  counterexample showing discrete-time closed-loop optimal gains need not be unique in Lemma 3 (3)
  or Theorem 2 ($N = 2, A = B = Q = S = H = 0, R = I$).
- `thm3CounterSys`, `thm3CounterSys_isUniformlyBounded`, `thm3CounterSys_not_openLoopSolvable`,
  `thm3CounterSys_formal_controls_vanish`, `zeroSys`, `zeroSys_isUniformlyBounded`,
  `zeroSys_perturbedRhat_not_posDef`: counterexamples showing Theorem 2 and Theorem 3 require
  $J(0, u) \ge 0$ and Theorem 2 requires the $+\varepsilon I$ shift in the lower bound.
- `lemma4CounterSys`, `lemma4CounterSys_isUniformlyBounded`, `lemma4CounterSys_isOpenLoopSolvable`,
  `lemma4CounterSys_perturbedGain_one`, `lemma4CounterSys_not_tendsto_perturbedGain`:
  counterexample showing Lemma 5 requires invertibility of $H^*(t - 1, 0)$ on $\tilde{\mathbb{N}}$
  ($K^\varepsilon_1 = -1/\varepsilon \to -\infty$ while $J \equiv 0$ is open-loop solvable).
- `lemma4ValueFnCounterSys`, `lemma4ValueFnCounterSys_real_sInf_divergence`: witness showing
  why `BddBelow` is needed for `Real.sInf` in Lemma 4 (`tendsto_perturbedValueFn`), while
  `tendsto_perturbedValueFnEReal` holds unconditionally.
- `weakWitnessSys`, `weakWitnessSys_isWeakClosedLoopOptimal`: non-degenerate witness for
  `IsWeakClosedLoopOptimal` on the full horizon `{t | t < 2}` with non-zero feedback gain.

## Source correspondence

Compiled source `main.tex` (`arXiv:2502.11415v1`):
- Example 1 (`main.tex:99-182`) & Section V (`main.tex:1098-1210`): `example1Sys` and associated
  theorems.
- Theorem 1 (`main.tex:386-416`), Lemma 3 (3) (`main.tex:585-609`), Theorem 2 (`main.tex:703-730`),
  Lemma 4 (`main.tex:742-749`), Theorem 3 (`main.tex:780-794`), Lemma 5 (`main.tex:928-935`),
  Definition 3 (`main.tex:301-325`): `thm1CounterSys`, `coercNonUniqueSys`, `thm3CounterSys`,
  `zeroSys`, `lemma4CounterSys`, `lemma4ValueFnCounterSys`, `weakWitnessSys`
  (see `README.md#formalization-notes`).
-/

public section

open Filter Finset
open scoped Matrix

namespace Papers.arxiv_2502_11415

section ScalarHelpers

/-- $1 \times 1$ real matrix with entry $c$. -/
def mat1 (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ c

@[simp]
private lemma mat1_apply (c : ℝ) (i j : Fin 1) : mat1 c i j = c := rfl

/-- Every $1 \times 1$ matrix `mat1 c` is symmetric. -/
theorem isSymm_mat1 (c : ℝ) : (mat1 c).IsSymm := by
  ext i j
  rfl

private lemma mat1_add (a b : ℝ) : mat1 a + mat1 b = mat1 (a + b) := by
  ext i j
  rfl

private lemma mat1_sub (a b : ℝ) : mat1 a - mat1 b = mat1 (a - b) := by
  ext i j
  rfl

private lemma mat1_mul (a b : ℝ) : mat1 a * mat1 b = mat1 (a * b) := by
  ext i j
  simp [mat1, Matrix.mul_apply]

private lemma mat1_neg (a : ℝ) : -mat1 a = mat1 (-a) := by
  ext i j
  rfl

private lemma mat1_transpose (a : ℝ) : (mat1 a)ᵀ = mat1 a := by
  ext i j
  rfl

private lemma mat1_zero : mat1 0 = 0 := by
  ext i j
  rfl

private lemma mat1_one : mat1 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  rfl

private lemma mat1_smul (c a : ℝ) : c • mat1 a = mat1 (c * a) := by
  ext i j
  rfl

private lemma mat1_mulVec (a : ℝ) (x : Fin 1 → ℝ) : mat1 a *ᵥ x = fun _ ↦ a * x 0 := by
  ext i
  simp [mat1, Matrix.mulVec, dotProduct]

private lemma hermitianPseudoInverse_mat1_zero :
    (mat1 0).hermitianPseudoInverse = mat1 0 := by
  have h0 : mat1 0 = (0 : Matrix (Fin 1) (Fin 1) ℝ) := mat1_zero
  rw [h0]
  simp

private lemma hermitianPseudoInverse_mat1_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    (mat1 a).hermitianPseudoInverse = mat1 a⁻¹ := by
  have hherm : (mat1 a).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_mat1 a)
  have hu : IsUnit (mat1 a) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (mat1 a).det = a := by simp [mat1]
    rw [hdet]
    exact IsUnit.mk0 a ha
  rw [Matrix.hermitianPseudoInverse_of_isUnit hherm hu]
  ext i j
  have hmul : mat1 a * mat1 a⁻¹ = 1 := by
    rw [mat1_mul, mul_inv_cancel₀ ha, mat1_one]
  have hinv : (mat1 a)⁻¹ = mat1 a⁻¹ := Matrix.inv_eq_right_inv hmul
  rw [hinv]

private lemma inv_mat1_of_ne_zero {a : ℝ} (ha : a ≠ 0) : (mat1 a)⁻¹ = mat1 a⁻¹ := by
  have hmul : mat1 a * mat1 a⁻¹ = 1 := by
    rw [mat1_mul, mul_inv_cancel₀ ha, mat1_one]
  exact Matrix.inv_eq_right_inv hmul

end ScalarHelpers

section Example1AndNumericalExample

/-- Scalar 2-step system from Example 1 and Section V:
$x_{t+1} = x_t + u_t$ ($t \in \{0, 1\}$), $J(x_0, u) = x_2^2 - u_0^2 - u_1^2$. -/
def example1Sys : LQSystem (Fin 1) (Fin 1) 2 where
  A _ := mat1 1
  B _ := mat1 1
  Q _ := mat1 0
  R _ := mat1 (-1)
  S _ := mat1 0
  H := mat1 1
  hQ _ _ := isSymm_mat1 0
  hR _ _ := isSymm_mat1 (-1)
  hH := isSymm_mat1 1

/-- Exact backward Riccati sequence $P_0 = P_1 = P_2 = 1$ for `example1Sys`. -/
theorem example1Sys_riccatiBackwardSeq :
    example1Sys.riccatiBackwardSeq 2 = mat1 1 ∧
    example1Sys.riccatiBackwardSeq 1 = mat1 1 ∧
    example1Sys.riccatiBackwardSeq 0 = mat1 1 := by
  have h2 : example1Sys.riccatiBackwardSeq 2 = mat1 1 :=
    example1Sys.riccatiBackwardSeq_end
  have h1 : example1Sys.riccatiBackwardSeq 1 = mat1 1 := by
    rw [example1Sys.riccatiBackwardSeq_step (by omega), LQSystem.riccatiOp_def,
      LQSystem.riccatiCross_def, LQSystem.riccatiRhat_def, h2]
    simp [example1Sys, mat1_transpose, mat1_mul, mat1_add, mat1_sub,
      hermitianPseudoInverse_mat1_zero]
  have h0 : example1Sys.riccatiBackwardSeq 0 = mat1 1 := by
    rw [example1Sys.riccatiBackwardSeq_step (by omega), LQSystem.riccatiOp_def,
      LQSystem.riccatiCross_def, LQSystem.riccatiRhat_def, h1]
    simp [example1Sys, mat1_transpose, mat1_mul, mat1_add, mat1_sub,
      hermitianPseudoInverse_mat1_zero]
  exact ⟨h2, h1, h0⟩

/-- In `example1Sys`, the range inclusion $\mathrm{Range}(B_1^\top P_2 A_1 + S_1) \subseteq
\mathrm{Range}(\hat{R}_1)$ fails ($\mathbb{R} \nsubseteq \{0\}$), so `riccatiBackwardSeq` is
not a regular Riccati solution. -/
theorem example1Sys_not_regular :
    ¬ example1Sys.IsRegularRiccatiSol example1Sys.riccatiBackwardSeq := by
  rintro ⟨_, _, hstep⟩
  rcases hstep 1 (by omega) with ⟨_, _, hrange⟩
  rcases example1Sys_riccatiBackwardSeq with ⟨h2, _, _⟩
  have hmem : (example1Sys.riccatiCross example1Sys.riccatiBackwardSeq 1).mulVecLin
      (fun _ ↦ 1) ∈
      LinearMap.range (example1Sys.riccatiRhat example1Sys.riccatiBackwardSeq 1).mulVecLin :=
    hrange ⟨fun _ ↦ 1, rfl⟩
  rcases hmem with ⟨y, hy⟩
  have hy0 := congrFun hy 0
  rw [LinearMap.coe_mk, AddHom.coe_mk, LQSystem.riccatiCross_def, LQSystem.riccatiRhat_def, h2]
    at hy0
  simp [example1Sys, mat1_transpose, mat1_mul, mat1_add, mat1_mulVec] at hy0

/-- Exact cost evaluation $J(x_0, u) = (x_0 + u_0 + u_1)^2 - u_0^2 - u_1^2$ on `example1Sys`. -/
theorem example1Sys_cost_eq (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    example1Sys.cost x₀ u =
      (x₀ 0 + u 0 0 + u 1 0) ^ 2 - (u 0 0) ^ 2 - (u 1 0) ^ 2 := by
  simp [LQSystem.cost_def, Finset.sum_range_succ, LQSystem.stageCost_def,
    LQSystem.stateTraj_succ, example1Sys, mat1_mulVec, dotProduct]
  ring

/-- Along the zero feedback $u^*_t = \hat{K}_t x^*_t \equiv 0$, $J(x_0, u^*) = x_0^2$. -/
theorem example1Sys_riccatiKhat_cost (x₀ : Fin 1 → ℝ) :
    let ustar := example1Sys.closedLoopControl
      (fun t ↦ example1Sys.riccatiKhat example1Sys.riccatiBackwardSeq t) 0 x₀
    (∀ t < 2, ustar t = 0) ∧ example1Sys.cost x₀ ustar = (x₀ 0) ^ 2 := by
  rcases example1Sys_riccatiBackwardSeq with ⟨h2, h1, _⟩
  have hK0 : example1Sys.riccatiKhat example1Sys.riccatiBackwardSeq 0 = 0 := by
    rw [LQSystem.riccatiKhat_def, LQSystem.riccatiRhat_def, h1]
    simp [example1Sys, mat1_transpose, mat1_mul, mat1_add, mat1_zero]
  have hK1 : example1Sys.riccatiKhat example1Sys.riccatiBackwardSeq 1 = 0 := by
    rw [LQSystem.riccatiKhat_def, LQSystem.riccatiRhat_def, h2]
    simp [example1Sys, mat1_transpose, mat1_mul, mat1_add, mat1_zero]
  have hu0 : example1Sys.closedLoopControl
      (fun t ↦ example1Sys.riccatiKhat example1Sys.riccatiBackwardSeq t) 0 x₀ 0 = 0 := by
    simp [LQSystem.closedLoopControl_def, hK0]
  have hu1 : example1Sys.closedLoopControl
      (fun t ↦ example1Sys.riccatiKhat example1Sys.riccatiBackwardSeq t) 0 x₀ 1 = 0 := by
    simp [LQSystem.closedLoopControl_def, LQSystem.closedLoopTraj_succ, hK0, hK1]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · interval_cases t
    · exact hu0
    · exact hu1
  · rw [example1Sys_cost_eq]
    simp [hu0, hu1]

/-- `example1Sys` satisfies Assumptions 1 and 2 (`IsUniformlyBounded`). -/
theorem example1Sys_isUniformlyBounded : example1Sys.IsUniformlyBounded := by
  refine ⟨1, zero_le_one, fun t ↦ ?_⟩
  simp [example1Sys]

/-- Along linear feedback $\bar{u}_t = M x_t$,
$J(x_0, \bar{u}) = (2 M^3 + 4 M^2 + 4 M + 1) x_0^2$ (Eq. `(4)`). -/
theorem example1Sys_linear_feedback_cost (M : ℝ) (x₀ : Fin 1 → ℝ) :
    example1Sys.cost x₀
      (example1Sys.closedLoopControl (fun _ ↦ mat1 M) 0 x₀) =
      (2 * M ^ 3 + 4 * M ^ 2 + 4 * M + 1) * (x₀ 0) ^ 2 := by
  rw [example1Sys_cost_eq]
  simp [LQSystem.closedLoopControl_def, LQSystem.closedLoopTraj_succ, example1Sys, mat1_add,
    mat1_mul, mat1_mulVec]
  ring

/-- **Formalization note witness (`README.md#formalization-notes`, Item 1)**: `example1Sys` is
not open-loop solvable at any initial state $x_0$, because choosing $u_0 = c, u_1 = -c$ yields
$J(x_0, u) = x_0^2 - 2 c^2 \to -\infty$ as $c \to \infty$. -/
theorem example1Sys_not_openLoopSolvable (x₀ : Fin 1 → ℝ) :
    ¬ example1Sys.IsOpenLoopSolvableAt x₀ := by
  rintro ⟨ubar, hubar⟩
  set c : ℝ := |example1Sys.cost x₀ ubar| + (x₀ 0) ^ 2 + 1
  let u : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then c else if t = 1 then -c else 0
  have hmin := hubar u
  rw [example1Sys_cost_eq, example1Sys_cost_eq] at hmin
  simp only [u, ite_true, ite_false, one_ne_zero] at hmin
  have habs : -(example1Sys.cost x₀ ubar) ≤ |example1Sys.cost x₀ ubar| := neg_le_abs _
  have hc_def : c =
      |(x₀ 0 + ubar 0 0 + ubar 1 0) ^ 2 - (ubar 0 0) ^ 2 - (ubar 1 0) ^ 2| +
        (x₀ 0) ^ 2 + 1 := by
    simp only [c, example1Sys_cost_eq]
  rw [example1Sys_cost_eq] at habs
  have hc_pos : 0 < c := by positivity
  nlinarith

/-- Perturbed Riccati sequence and feedback gains from Section V (p. 6): for every
$\varepsilon > 0$ with $\varepsilon \ne 1$,
$P^\varepsilon_2 = 1$, $P^\varepsilon_1 = \frac{\varepsilon - 1}{\varepsilon}$,
$P^\varepsilon_0 = \frac{\varepsilon - 1}{\varepsilon + 1}$,
$K^\varepsilon_0 = -\frac{1}{\varepsilon + 1}$, and $K^\varepsilon_1 = -\frac{1}{\varepsilon}$. -/
theorem example1Sys_perturbedRiccati_formula {ε : ℝ} (hε : 0 < ε) (hne1 : ε ≠ 1) :
    example1Sys.perturbedRiccatiSeq ε 2 = mat1 1 ∧
    example1Sys.perturbedRiccatiSeq ε 1 = mat1 ((ε - 1) / ε) ∧
    example1Sys.perturbedRiccatiSeq ε 0 = mat1 ((ε - 1) / (ε + 1)) ∧
    example1Sys.perturbedGain ε 0 = mat1 (-(1 / (ε + 1))) ∧
    example1Sys.perturbedGain ε 1 = mat1 (-(1 / ε)) := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hεp1 : ε + 1 ≠ 0 := by linarith
  have hsub1 : ε - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hP2 : example1Sys.perturbedRiccatiSeq ε 2 = mat1 1 :=
    (example1Sys.perturbedSys ε).riccatiBackwardSeq_end
  have hP1 : example1Sys.perturbedRiccatiSeq ε 1 = mat1 ((ε - 1) / ε) := by
    rw [LQSystem.perturbedRiccatiSeq_def,
      (example1Sys.perturbedSys ε).riccatiBackwardSeq_step (by omega),
      LQSystem.riccatiOp_def, LQSystem.riccatiCross_def, LQSystem.riccatiRhat_def]
    have hP2' : (example1Sys.perturbedSys ε).riccatiBackwardSeq 2 = mat1 1 := hP2
    rw [hP2']
    simp only [LQSystem.perturbedSys_Q, LQSystem.perturbedSys_A, LQSystem.perturbedSys_B,
      LQSystem.perturbedSys_R, LQSystem.perturbedSys_S, example1Sys, ← mat1_one, mat1_transpose,
      mat1_mul, mat1_add, mat1_smul]
    have hsum : -1 + ε * 1 + 1 * 1 * 1 = ε := by ring
    rw [hsum, hermitianPseudoInverse_mat1_of_ne_zero hε0, mat1_mul, mat1_mul, mat1_sub]
    congr 1
    field_simp
    ring
  have hP0 : example1Sys.perturbedRiccatiSeq ε 0 = mat1 ((ε - 1) / (ε + 1)) := by
    rw [LQSystem.perturbedRiccatiSeq_def,
      (example1Sys.perturbedSys ε).riccatiBackwardSeq_step (by omega),
      LQSystem.riccatiOp_def, LQSystem.riccatiCross_def, LQSystem.riccatiRhat_def]
    have hP1' : (example1Sys.perturbedSys ε).riccatiBackwardSeq 1 = mat1 ((ε - 1) / ε) := hP1
    rw [hP1']
    simp only [LQSystem.perturbedSys_Q, LQSystem.perturbedSys_A, LQSystem.perturbedSys_B,
      LQSystem.perturbedSys_R, LQSystem.perturbedSys_S, example1Sys, ← mat1_one, mat1_transpose,
      mat1_mul, mat1_add, mat1_smul]
    have hsum : -1 + ε * 1 + 1 * ((ε - 1) / ε) * 1 = (ε ^ 2 - 1) / ε := by
      field_simp
      ring
    have hne_sq : (ε ^ 2 - 1) / ε ≠ 0 := by
      rw [div_ne_zero_iff]
      refine ⟨?_, hε0⟩
      have hfac : ε ^ 2 - 1 = (ε - 1) * (ε + 1) := by ring
      rw [hfac]
      exact mul_ne_zero hsub1 hεp1
    have hne_sq2 : ε ^ 2 - 1 ≠ 0 := by
      have hfac : ε ^ 2 - 1 = (ε - 1) * (ε + 1) := by ring
      rw [hfac]
      exact mul_ne_zero hsub1 hεp1
    rw [hsum, hermitianPseudoInverse_mat1_of_ne_zero hne_sq, mat1_mul, mat1_mul, mat1_sub]
    congr 1
    field_simp [hne_sq2]
    ring
  have hK1 : example1Sys.perturbedGain ε 1 = mat1 (-(1 / ε)) := by
    rw [LQSystem.perturbedGain_def, LQSystem.riccatiRhat_def, LQSystem.riccatiCross_def, hP2]
    simp only [example1Sys, ← mat1_one, mat1_transpose, mat1_mul, mat1_add, mat1_smul]
    have hsum : -1 + 1 * 1 * 1 + ε * 1 = ε := by ring
    rw [hsum, inv_mat1_of_ne_zero hε0, mat1_neg, mat1_mul]
    congr 1
    ring
  have hK0 : example1Sys.perturbedGain ε 0 = mat1 (-(1 / (ε + 1))) := by
    rw [LQSystem.perturbedGain_def, LQSystem.riccatiRhat_def, LQSystem.riccatiCross_def, hP1]
    simp only [example1Sys, ← mat1_one, mat1_transpose, mat1_mul, mat1_add, mat1_smul]
    have hsum : -1 + 1 * ((ε - 1) / ε) * 1 + ε * 1 = (ε ^ 2 - 1) / ε := by
      field_simp
      ring
    have hne_sq : (ε ^ 2 - 1) / ε ≠ 0 := by
      rw [div_ne_zero_iff]
      refine ⟨?_, hε0⟩
      have hfac : ε ^ 2 - 1 = (ε - 1) * (ε + 1) := by ring
      rw [hfac]
      exact mul_ne_zero hsub1 hεp1
    have hne_sq2 : ε ^ 2 - 1 ≠ 0 := by
      have hfac : ε ^ 2 - 1 = (ε - 1) * (ε + 1) := by ring
      rw [hfac]
      exact mul_ne_zero hsub1 hεp1
    rw [hsum, inv_mat1_of_ne_zero hne_sq, mat1_neg, mat1_mul]
    congr 1
    field_simp [hne_sq2]
    ring
  exact ⟨hP2, hP1, hP0, hK0, hK1⟩

end Example1AndNumericalExample

section Theorem1NecessityCounterexample

/-- **Formalization note witness (`README.md#formalization-notes`, Item 2)**: 2-step system with
$A_0 = B_0 = Q_0 = S_0 = 0, R_0 = 1$, $A_1 = B_1 = Q_1 = R_1 = 0, S_1 = 1, H = 0$. The system is
closed-loop solvable with $(K^*, v^*) = (0, 0)$, yet $\Phi_{1,0} = 0$ is not surjective and the
range inclusion and gain stationarity equation of Theorem 1 fail at $t = 1$. -/
def thm1CounterSys : LQSystem (Fin 1) (Fin 1) 2 where
  A _ := mat1 0
  B _ := mat1 0
  Q _ := mat1 0
  R t := if t = 0 then mat1 1 else mat1 0
  S t := if t = 1 then mat1 1 else mat1 0
  H := mat1 0
  hQ _ _ := isSymm_mat1 0
  hR t _ := by split_ifs <;> exact isSymm_mat1 _
  hH := isSymm_mat1 0

theorem thm1CounterSys_cost_eq (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    thm1CounterSys.cost x₀ u = (u 0 0) ^ 2 := by
  simp [LQSystem.cost_def, Finset.sum_range_succ, LQSystem.stageCost_def,
    LQSystem.stateTraj_succ, thm1CounterSys, mat1_mulVec, dotProduct]
  ring

theorem thm1CounterSys_isClosedLoopOptimal :
    thm1CounterSys.IsClosedLoopOptimal 0 0 := by
  rw [thm1CounterSys.isClosedLoopOptimal_iff_forall_control]
  intro x₀ u
  rw [thm1CounterSys_cost_eq, thm1CounterSys_cost_eq]
  simp only [LQSystem.closedLoopControl_def, Pi.zero_apply, Matrix.zero_mulVec, add_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact sq_nonneg (u 0 0)

theorem thm1CounterSys_isUniformlyBounded : thm1CounterSys.IsUniformlyBounded := by
  refine ⟨1, zero_le_one, fun t ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro i j <;> simp [thm1CounterSys] <;> split_ifs <;> norm_num

theorem thm1CounterSys_not_regular_and_no_kkt :
    ¬ thm1CounterSys.IsRegularRiccatiSol thm1CounterSys.riccatiBackwardSeq ∧
    ∀ z : Matrix (Fin 1) (Fin 1) ℝ,
      thm1CounterSys.riccatiRhat thm1CounterSys.riccatiBackwardSeq 1 *
        (thm1CounterSys.riccatiKhat thm1CounterSys.riccatiBackwardSeq 1 +
          (1 -
            (thm1CounterSys.riccatiRhat
              thm1CounterSys.riccatiBackwardSeq 1).hermitianPseudoInverse *
              thm1CounterSys.riccatiRhat thm1CounterSys.riccatiBackwardSeq 1) * z) +
        thm1CounterSys.riccatiCross thm1CounterSys.riccatiBackwardSeq 1 ≠ 0 := by
  have hP2 : thm1CounterSys.riccatiBackwardSeq 2 = mat1 0 :=
    thm1CounterSys.riccatiBackwardSeq_end
  have hRhat1 : thm1CounterSys.riccatiRhat thm1CounterSys.riccatiBackwardSeq 1 = mat1 0 := by
    rw [LQSystem.riccatiRhat_def, hP2]
    simp [thm1CounterSys, mat1_transpose, mat1_mul, mat1_add]
  have hCross1 : thm1CounterSys.riccatiCross thm1CounterSys.riccatiBackwardSeq 1 = mat1 1 := by
    rw [LQSystem.riccatiCross_def, hP2]
    simp [thm1CounterSys, mat1_transpose, mat1_mul, mat1_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hstep⟩
    rcases hstep 1 (by omega) with ⟨_, _, hrange⟩
    have hmem : (thm1CounterSys.riccatiCross thm1CounterSys.riccatiBackwardSeq 1).mulVecLin
        (fun _ ↦ 1) ∈
        LinearMap.range
          (thm1CounterSys.riccatiRhat thm1CounterSys.riccatiBackwardSeq 1).mulVecLin :=
      hrange ⟨fun _ ↦ 1, rfl⟩
    rcases hmem with ⟨y, hy⟩
    have hy0 := congrFun hy 0
    simp [hRhat1, hCross1, mat1_mulVec] at hy0
  · intro z heq
    have h0 := congrFun (congrFun heq 0) 0
    simp [hRhat1, hCross1, mat1_zero] at h0

theorem thm1CounterSys_no_regularRiccatiSol :
    ∀ P : ℕ → Matrix (Fin 1) (Fin 1) ℝ, ¬ thm1CounterSys.IsRegularRiccatiSol P := by
  rintro P ⟨_, hPN, hstep⟩
  rcases hstep 1 (by omega) with ⟨_, _, hrange⟩
  have hRhat1 : thm1CounterSys.riccatiRhat P 1 = mat1 0 := by
    rw [LQSystem.riccatiRhat_def, hPN]
    simp [thm1CounterSys, mat1_transpose, mat1_mul, mat1_add]
  have hCross1 : thm1CounterSys.riccatiCross P 1 = mat1 1 := by
    rw [LQSystem.riccatiCross_def, hPN]
    simp [thm1CounterSys, mat1_transpose, mat1_mul, mat1_add]
  have hmem : (thm1CounterSys.riccatiCross P 1).mulVecLin (fun _ ↦ 1) ∈
      LinearMap.range (thm1CounterSys.riccatiRhat P 1).mulVecLin :=
    hrange ⟨fun _ ↦ 1, rfl⟩
  rcases hmem with ⟨y, hy⟩
  have hy0 := congrFun hy 0
  simp [hRhat1, hCross1, mat1_mulVec] at hy0

end Theorem1NecessityCounterexample

section Theorem3Counterexamples

/-- **Formalization note witness (`README.md#formalization-notes`, Item 4)**: 1-step system with
$R_0 = -1, H = 0$. Without $J(0, u) \ge 0$, for $\varepsilon = 1/2 > 0$, Problem `(LQ)_ε` has
$J_{1/2}(0, u) = -\frac{1}{2} u_0^2 \to -\infty$ and is not open-loop solvable. -/
def thm3CounterSys : LQSystem (Fin 1) (Fin 1) 1 where
  A _ := mat1 0
  B _ := mat1 0
  Q _ := mat1 0
  R _ := mat1 (-1)
  S _ := mat1 0
  H := mat1 0
  hQ _ _ := isSymm_mat1 0
  hR _ _ := isSymm_mat1 (-1)
  hH := isSymm_mat1 0

theorem thm3CounterSys_isUniformlyBounded : thm3CounterSys.IsUniformlyBounded := by
  refine ⟨1, zero_le_one, fun t ↦ ?_⟩
  simp [thm3CounterSys]

theorem thm3CounterSys_not_openLoopSolvable :
    ¬ (thm3CounterSys.perturbedSys (1 / 2)).IsOpenLoopSolvableAt 0 := by
  rintro ⟨ubar, hubar⟩
  have hcost : ∀ u : ℕ → Fin 1 → ℝ,
      (thm3CounterSys.perturbedSys (1 / 2)).cost 0 u = -(1 / 2 : ℝ) * (u 0 0) ^ 2 := by
    intro u
    simp only [LQSystem.cost_def, Finset.range_one, Finset.sum_singleton, LQSystem.stageCost_def,
      LQSystem.perturbedSys_Q, LQSystem.perturbedSys_R, LQSystem.perturbedSys_S,
      LQSystem.perturbedSys_H, thm3CounterSys, ← mat1_one, mat1_smul, mat1_add, mat1_mulVec,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, zero_add, add_zero, mul_zero, zero_mul]
    ring
  set c : ℝ := |-(1 / 2 : ℝ) * (ubar 0 0) ^ 2| + 1
  let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ c
  have hmin := hubar u
  rw [hcost, hcost] at hmin
  simp only [u] at hmin
  have habs : (1 / 2 : ℝ) * (ubar 0 0) ^ 2 ≤ |-(1 / 2 : ℝ) * (ubar 0 0) ^ 2| := by
    rw [neg_mul, abs_neg]
    exact le_abs_self _
  have hc1 : 1 ≤ c := by
    have : 0 ≤ |-(1 / 2 : ℝ) * (ubar 0 0) ^ 2| := abs_nonneg _
    linarith
  nlinarith

/-- On `thm3CounterSys`, Problem (LQ) is not open-loop solvable at `0`, yet the formal
Riccati-generated controls $u^\varepsilon(\cdot; 0)$ vanish identically (hence are bounded and
converge strongly to $0$), refuting Theorem 3 `(2) ⇒ (1)` and `(3) ⇒ (1)` without
$J(0, u) \ge 0$. -/
theorem thm3CounterSys_formal_controls_vanish :
    ¬ thm3CounterSys.IsOpenLoopSolvableAt 0 ∧
    ∀ ε : ℝ, thm3CounterSys.perturbedControl ε 0 = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ubar, hubar⟩
    have hcost : ∀ u : ℕ → Fin 1 → ℝ, thm3CounterSys.cost 0 u = -(u 0 0) ^ 2 := by
      intro u
      simp [LQSystem.cost_def, LQSystem.stageCost_def, thm3CounterSys, mat1_mulVec, dotProduct]
      ring
    set c : ℝ := |(ubar 0 0) ^ 2| + 1
    have hmin := hubar (fun _ _ ↦ c)
    rw [hcost, hcost] at hmin
    have hle : (ubar 0 0) ^ 2 ≤ |(ubar 0 0) ^ 2| := le_abs_self _
    have hc1 : 1 ≤ c := by
      have : 0 ≤ |(ubar 0 0) ^ 2| := abs_nonneg _
      linarith
    nlinarith
  · intro ε
    funext t
    have htraj : ∀ s : ℕ,
        (thm3CounterSys.perturbedSys ε).closedLoopTraj
          (thm3CounterSys.perturbedGain ε) 0 0 s = 0 := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [LQSystem.closedLoopTraj_succ, ih]
        simp [LQSystem.perturbedSys_A, LQSystem.perturbedSys_B, thm3CounterSys, mat1_zero]
    change (thm3CounterSys.perturbedSys ε).closedLoopControl
      (thm3CounterSys.perturbedGain ε) 0 0 t = 0
    rw [LQSystem.closedLoopControl_def, htraj t, Matrix.mulVec_zero, Pi.zero_apply, add_zero]

/-- **Formalization note witness (`README.md#formalization-notes`, Item 4)**: 1-step zero system
($R_0 = 0, H = 0$, which is open-loop solvable). For every $\varepsilon > 0$,
$R_0 + B_0^\top P^\varepsilon_1 B_0 = 0$ is not positive definite, whereas
$R_0 + B_0^\top P^\varepsilon_1 B_0 + \varepsilon I = \varepsilon I > 0$ is positive definite. -/
def zeroSys : LQSystem (Fin 1) (Fin 1) 1 where
  A _ := mat1 0
  B _ := mat1 0
  Q _ := mat1 0
  R _ := mat1 0
  S _ := mat1 0
  H := mat1 0
  hQ _ _ := isSymm_mat1 0
  hR _ _ := isSymm_mat1 0
  hH := isSymm_mat1 0

theorem zeroSys_isUniformlyBounded : zeroSys.IsUniformlyBounded := by
  refine ⟨0, le_refl 0, fun t ↦ ?_⟩
  simp [zeroSys, mat1_zero]

theorem zeroSys_perturbedRhat_not_posDef {ε : ℝ} (hε : 0 < ε) :
    ¬ (zeroSys.riccatiRhat (zeroSys.perturbedRiccatiSeq ε) 0).PosDef ∧
    (zeroSys.riccatiRhat (zeroSys.perturbedRiccatiSeq ε) 0 +
      ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
  have hP1 : zeroSys.perturbedRiccatiSeq ε 1 = mat1 0 :=
    (zeroSys.perturbedSys ε).riccatiBackwardSeq_end
  have hR0 : zeroSys.riccatiRhat (zeroSys.perturbedRiccatiSeq ε) 0 = 0 := by
    rw [LQSystem.riccatiRhat_def, hP1]
    simp [zeroSys, mat1_zero]
  rw [hR0, zero_add]
  refine ⟨?_, ?_⟩
  · intro hpd
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hpd
    have hlt := hpd.2 (x := fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0))
    simp only [dotProduct, Matrix.zero_mulVec, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero] at hlt
    exact lt_irrefl (0 : ℝ) hlt
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one).smul (IsSelfAdjoint.all ε), fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, star_trivial]
    have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    nlinarith

end Theorem3Counterexamples

section Lemma4Counterexample

/-- **Formalization note witness (`README.md#formalization-notes`, Item 5)**: 3-step system
($N = 3$) with $A_0 = B_0 = 0$,
$A_1 = B_1 = 1, R_1 = -1$, $A_2 = 1, B_2 = 0$, and $H = 1$ (all other weights $0$).
Since $x_1 = 0$ and $x_3 = x_2 = u_1$, $J(x_0, u) = u_1^2 - u_1^2 = 0$ identically, so Problem (LQ)
is open-loop solvable; yet $H^*(0, 0) = 0$ is singular and $K^\varepsilon_1 = -1/\varepsilon \to
-\infty$ as $\varepsilon \to 0^+$. -/
def lemma4CounterSys : LQSystem (Fin 1) (Fin 1) 3 where
  A t := if t = 0 then mat1 0 else mat1 1
  B t := if t = 1 then mat1 1 else mat1 0
  Q _ := mat1 0
  R t := if t = 1 then mat1 (-1) else mat1 0
  S _ := mat1 0
  H := mat1 1
  hQ _ _ := isSymm_mat1 0
  hR t _ := by split_ifs <;> exact isSymm_mat1 _
  hH := isSymm_mat1 1

theorem lemma4CounterSys_isUniformlyBounded : lemma4CounterSys.IsUniformlyBounded := by
  refine ⟨1, zero_le_one, fun t ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro i j <;>
    simp only [lemma4CounterSys, mat1_apply] <;>
    (try split_ifs) <;> norm_num

theorem lemma4CounterSys_cost_zero (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    lemma4CounterSys.cost x₀ u = 0 := by
  simp [LQSystem.cost_def, Finset.sum_range_succ, LQSystem.stageCost_def,
    LQSystem.stateTraj_succ, lemma4CounterSys, mat1_mulVec, dotProduct]

theorem lemma4CounterSys_isOpenLoopSolvable : lemma4CounterSys.IsOpenLoopSolvable := by
  intro x₀
  refine ⟨0, fun u ↦ ?_⟩
  rw [lemma4CounterSys_cost_zero, lemma4CounterSys_cost_zero]

theorem lemma4CounterSys_perturbedGain_one {ε : ℝ} (hε : 0 < ε) :
    lemma4CounterSys.perturbedGain ε 1 = mat1 (-(1 / ε)) := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hP3 : lemma4CounterSys.perturbedRiccatiSeq ε 3 = mat1 1 :=
    (lemma4CounterSys.perturbedSys ε).riccatiBackwardSeq_end
  have hP2 : lemma4CounterSys.perturbedRiccatiSeq ε 2 = mat1 1 := by
    rw [LQSystem.perturbedRiccatiSeq_def,
      (lemma4CounterSys.perturbedSys ε).riccatiBackwardSeq_step (by omega),
      LQSystem.riccatiOp_def, LQSystem.riccatiCross_def, LQSystem.riccatiRhat_def]
    have hP3' : (lemma4CounterSys.perturbedSys ε).riccatiBackwardSeq 3 = mat1 1 := hP3
    rw [hP3']
    simp [LQSystem.perturbedSys_Q, LQSystem.perturbedSys_A, LQSystem.perturbedSys_B,
      LQSystem.perturbedSys_R, LQSystem.perturbedSys_S, lemma4CounterSys, ← mat1_one,
      mat1_transpose, mat1_mul, mat1_zero]
  rw [LQSystem.perturbedGain_def, LQSystem.riccatiRhat_def, LQSystem.riccatiCross_def, hP2]
  simp only [lemma4CounterSys, one_ne_zero, ite_false, ite_true, ← mat1_one, mat1_transpose,
    mat1_mul, mat1_add, mat1_smul]
  have hsum : -1 + 1 * 1 * 1 + ε * 1 = ε := by ring
  rw [hsum, inv_mat1_of_ne_zero hε0, mat1_neg, mat1_mul]
  congr 1
  ring

theorem lemma4CounterSys_perturbedGain_diverges :
    ∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ lemma4CounterSys.perturbedGain ε 1 0 0 < B := by
  intro B
  let ε : ℝ := 1 / (|B| + 2)
  refine ⟨ε, by positivity, ?_⟩
  rw [lemma4CounterSys_perturbedGain_one (by positivity), mat1_apply]
  have hinv : 1 / ε = |B| + 2 := by
    simp only [ε]
    field_simp
  rw [hinv]
  have habs : -B ≤ |B| := neg_le_abs B
  linarith

/-- On $\tilde{\mathbb{N}} = \{0, 1\} \subseteq \{0, 1, 2\}$ (matching $m = 1 \le N - 2$ in
`main.tex:191`), `lemma4CounterSys.perturbedGain` fails to converge in $L^2(\tilde{\mathbb{N}})$
as $\varepsilon \to 0^+$, refuting unconditional convergence in Lemma 5 (`main.tex:928-935`). -/
theorem lemma4CounterSys_not_tendsto_perturbedGain :
    ¬ ∃ Kstar : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
      Tendsto (fun ε ↦ ∑ t ∈ ({0, 1} : Finset ℕ), ∑ i : Fin 1, ∑ j : Fin 1,
        (lemma4CounterSys.perturbedGain ε t i j - Kstar t i j) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rintro ⟨Kstar, hlim⟩
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  rcases hlim 1 zero_lt_one with ⟨δ, hδ, hclose⟩
  set B : ℝ := Kstar 1 0 0 - 2
  let ε : ℝ := min (δ / 2) (1 / (|B| + 2))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by positivity)
  have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hd := hclose hε_pos (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt)
  have hsum_nn : 0 ≤ ∑ t ∈ ({0, 1} : Finset ℕ), ∑ i : Fin 1, ∑ j : Fin 1,
      (lemma4CounterSys.perturbedGain ε t i j - Kstar t i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn, Finset.sum_pair (by decide)] at hd
  simp only [Fin.sum_univ_one] at hd
  have hsq : (lemma4CounterSys.perturbedGain ε 1 0 0 - Kstar 1 0 0) ^ 2 < 1 := by
    have h0 : 0 ≤ (lemma4CounterSys.perturbedGain ε 0 0 0 - Kstar 0 0 0) ^ 2 := sq_nonneg _
    linarith
  rw [lemma4CounterSys_perturbedGain_one hε_pos, mat1_apply] at hsq
  have hlow : Kstar 1 0 0 - 1 < -(1 / ε) := by nlinarith
  have hle_eps : ε ≤ 1 / (|B| + 2) := min_le_right _ _
  have hinv_le : |B| + 2 ≤ 1 / ε := by
    rw [le_div_iff₀ hε_pos]
    have h1 : ε * (|B| + 2) ≤ (1 / (|B| + 2)) * (|B| + 2) :=
      mul_le_mul_of_nonneg_right hle_eps (by positivity)
    have hden : |B| + 2 ≠ 0 := by positivity
    have h2 : (1 / (|B| + 2)) * (|B| + 2) = 1 := one_div_mul_cancel hden
    linarith
  have habs : -B ≤ |B| := neg_le_abs B
  linarith

end Lemma4Counterexample

section CoerciveNonUniquenessCounterexample

/-- **Formalization note witness (`README.md#formalization-notes`, Item 3)**: 2-step uniformly
coercive system ($N = 2$, $A_t = B_t = Q_t = S_t = H = 0$, $R_t = I$). Although
$J(0, u) = \sum_{t=0}^1 |u_t|^2$ is strictly coercive ($\alpha = 1$), $x_1 = 0$ for every initial
state $x_0$, so both $(0, 0)$ and $(K^{(1)}, 0)$ with $K^{(1)}_0 = 0, K^{(1)}_1 = I$ are
closed-loop optimal for both `coercNonUniqueSys` (Lemma 3 (3)) and
`coercNonUniqueSys.perturbedSys ε` for every $\varepsilon > 0$ (Theorem 2). -/
def coercNonUniqueSys : LQSystem (Fin 1) (Fin 1) 2 where
  A _ := mat1 0
  B _ := mat1 0
  Q _ := mat1 0
  R _ := mat1 1
  S _ := mat1 0
  H := mat1 0
  hQ _ _ := isSymm_mat1 0
  hR _ _ := isSymm_mat1 1
  hH := isSymm_mat1 0

theorem coercNonUniqueSys_isUniformlyBounded : coercNonUniqueSys.IsUniformlyBounded := by
  refine ⟨1, zero_le_one, fun t ↦ ?_⟩
  simp [coercNonUniqueSys]

/-- Exact cost evaluation $J(x_0, u) = u_0^2 + u_1^2$ on `coercNonUniqueSys`. -/
theorem coercNonUniqueSys_cost_eq (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    coercNonUniqueSys.cost x₀ u = (u 0 0) ^ 2 + (u 1 0) ^ 2 := by
  simp [LQSystem.cost_def, Finset.sum_range_succ, LQSystem.stageCost_def,
    coercNonUniqueSys, mat1_mulVec, dotProduct]
  ring

/-- `coercNonUniqueSys` is uniformly coercive with constant $\alpha = 1$. -/
theorem coercNonUniqueSys_coercive (u : ℕ → Fin 1 → ℝ) :
    1 * (∑ t ∈ Finset.range 2, u t ⬝ᵥ u t) ≤ coercNonUniqueSys.cost 0 u := by
  rw [coercNonUniqueSys_cost_eq]
  simp [Finset.sum_range_succ, dotProduct, sq]

/-- Non-zero closed-loop gain $K^{(1)}_0 = 0$, $K^{(1)}_1 = I$ that realizes the same zero control
and optimal cost as $K = 0$ on `coercNonUniqueSys`. -/
def coercNonUniqueGain : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
  fun t ↦ if t = 1 then mat1 1 else mat1 0

/-- Both `(0, 0)` and `(coercNonUniqueGain, 0)` are closed-loop optimal for `coercNonUniqueSys`,
yet they differ at $t = 1 < N$, showing that closed-loop optimal gains need not be unique in
Lemma 3 (3). -/
theorem coercNonUniqueSys_nonunique_closedLoopOptimal :
    coercNonUniqueSys.IsClosedLoopOptimal 0 0 ∧
    coercNonUniqueSys.IsClosedLoopOptimal coercNonUniqueGain 0 ∧
    coercNonUniqueGain 1 ≠ (0 : ℕ → Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  have hzero : coercNonUniqueSys.IsClosedLoopOptimal 0 0 := by
    rw [coercNonUniqueSys.isClosedLoopOptimal_iff_forall_control]
    intro x₀ u
    rw [coercNonUniqueSys_cost_eq, coercNonUniqueSys_cost_eq]
    simp only [LQSystem.closedLoopControl_def, Pi.zero_apply, Matrix.zero_mulVec, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact add_nonneg (sq_nonneg (u 0 0)) (sq_nonneg (u 1 0))
  have hgain : coercNonUniqueSys.IsClosedLoopOptimal coercNonUniqueGain 0 := by
    rw [coercNonUniqueSys.isClosedLoopOptimal_iff_forall_control]
    intro x₀ u
    have hctrl0 : coercNonUniqueSys.closedLoopControl coercNonUniqueGain 0 x₀ 0 = 0 := by
      simp [LQSystem.closedLoopControl_def, coercNonUniqueGain, mat1_zero]
    have htraj1 : coercNonUniqueSys.closedLoopTraj coercNonUniqueGain 0 x₀ 1 = 0 := by
      change (coercNonUniqueSys.A 0 + coercNonUniqueSys.B 0 * coercNonUniqueGain 0) *ᵥ
        coercNonUniqueSys.closedLoopTraj coercNonUniqueGain 0 x₀ 0 +
        coercNonUniqueSys.B 0 *ᵥ (0 : ℕ → Fin 1 → ℝ) 0 = 0
      simp [coercNonUniqueSys, mat1_zero]
    have hctrl1 : coercNonUniqueSys.closedLoopControl coercNonUniqueGain 0 x₀ 1 = 0 := by
      rw [LQSystem.closedLoopControl_def, htraj1]
      simp
    rw [coercNonUniqueSys_cost_eq, coercNonUniqueSys_cost_eq, hctrl0, hctrl1]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact add_nonneg (sq_nonneg (u 0 0)) (sq_nonneg (u 1 0))
  have hne : coercNonUniqueGain 1 ≠ (0 : ℕ → Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [coercNonUniqueGain] at h0
  exact ⟨hzero, hgain, hne⟩

/-- For every $\varepsilon > 0$, both `(0, 0)` and `(coercNonUniqueGain, 0)` are closed-loop
optimal for `coercNonUniqueSys.perturbedSys ε`, showing that closed-loop optimal gains need not be
unique in Theorem 2. -/
theorem coercNonUniqueSys_perturbed_nonunique_closedLoopOptimal {ε : ℝ} (hε : 0 < ε) :
    (coercNonUniqueSys.perturbedSys ε).IsClosedLoopOptimal 0 0 ∧
    (coercNonUniqueSys.perturbedSys ε).IsClosedLoopOptimal coercNonUniqueGain 0 ∧
    coercNonUniqueGain 1 ≠ (0 : ℕ → Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  have hcost_eps : ∀ (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ),
      (coercNonUniqueSys.perturbedSys ε).cost x₀ u =
        (1 + ε) * ((u 0 0) ^ 2 + (u 1 0) ^ 2) := by
    intro x₀ u
    change coercNonUniqueSys.perturbedCost ε x₀ u = _
    rw [coercNonUniqueSys.perturbedCost_eq, coercNonUniqueSys_cost_eq]
    simp [Finset.sum_range_succ, dotProduct]
    ring
  have hzero : (coercNonUniqueSys.perturbedSys ε).IsClosedLoopOptimal 0 0 := by
    rw [(coercNonUniqueSys.perturbedSys ε).isClosedLoopOptimal_iff_forall_control]
    intro x₀ u
    rw [hcost_eps, hcost_eps]
    simp only [LQSystem.closedLoopControl_def, Pi.zero_apply, Matrix.zero_mulVec, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg (u 0 0)) (sq_nonneg (u 1 0)))
  have hgain : (coercNonUniqueSys.perturbedSys ε).IsClosedLoopOptimal coercNonUniqueGain 0 := by
    rw [(coercNonUniqueSys.perturbedSys ε).isClosedLoopOptimal_iff_forall_control]
    intro x₀ u
    have hctrl0 : (coercNonUniqueSys.perturbedSys ε).closedLoopControl coercNonUniqueGain 0 x₀ 0 =
        0 := by
      simp [LQSystem.closedLoopControl_def, coercNonUniqueGain, mat1_zero]
    have htraj1 : (coercNonUniqueSys.perturbedSys ε).closedLoopTraj coercNonUniqueGain 0 x₀ 1 =
        0 := by
      change ((coercNonUniqueSys.perturbedSys ε).A 0 +
        (coercNonUniqueSys.perturbedSys ε).B 0 * coercNonUniqueGain 0) *ᵥ
        (coercNonUniqueSys.perturbedSys ε).closedLoopTraj coercNonUniqueGain 0 x₀ 0 +
        (coercNonUniqueSys.perturbedSys ε).B 0 *ᵥ (0 : ℕ → Fin 1 → ℝ) 0 = 0
      simp [LQSystem.perturbedSys_A, LQSystem.perturbedSys_B, coercNonUniqueSys, mat1_zero]
    have hctrl1 : (coercNonUniqueSys.perturbedSys ε).closedLoopControl coercNonUniqueGain 0 x₀ 1 =
        0 := by
      rw [LQSystem.closedLoopControl_def, htraj1]
      simp
    rw [hcost_eps, hcost_eps, hctrl0, hctrl1]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero]
    exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg (u 0 0)) (sq_nonneg (u 1 0)))
  exact ⟨hzero, hgain, coercNonUniqueSys_nonunique_closedLoopOptimal.2.2⟩

end CoerciveNonUniquenessCounterexample

section Lemma4ValueFnAndWeakWitness

/-- 1-step system ($N = 1, S_0 = 1$, all other weights $0$) with $J(x_0, u) = 2 x_0 u_0$. At
$x_0 = 1$, `cost (fun _ ↦ 1)` is unbounded below, so `Real.sInf` totalizes `valueFn` to `0` while
`perturbedValueFn ε (fun _ ↦ 1) = -1 / ε → -∞`, showing why `tendsto_perturbedValueFn` requires
`BddBelow` while `tendsto_perturbedValueFnEReal` holds unconditionally. -/
def lemma4ValueFnCounterSys : LQSystem (Fin 1) (Fin 1) 1 where
  A _ := mat1 0
  B _ := mat1 0
  Q _ := mat1 0
  R _ := mat1 0
  S _ := mat1 1
  H := mat1 0
  hQ _ _ := isSymm_mat1 0
  hR _ _ := isSymm_mat1 0
  hH := isSymm_mat1 0

theorem lemma4ValueFnCounterSys_isUniformlyBounded :
    lemma4ValueFnCounterSys.IsUniformlyBounded := by
  refine ⟨1, zero_le_one, fun t ↦ ?_⟩
  simp [lemma4ValueFnCounterSys]

theorem lemma4ValueFnCounterSys_cost_eq (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    lemma4ValueFnCounterSys.cost x₀ u = 2 * x₀ 0 * u 0 0 := by
  simp [LQSystem.cost_def, LQSystem.stageCost_def, lemma4ValueFnCounterSys, mat1_mulVec,
    dotProduct]
  ring

theorem lemma4ValueFnCounterSys_real_sInf_divergence :
    ¬ BddBelow (Set.range (lemma4ValueFnCounterSys.cost (fun _ ↦ 1))) ∧
    lemma4ValueFnCounterSys.valueFn (fun _ ↦ 1) = 0 ∧
    (∀ {ε : ℝ}, 0 < ε →
      lemma4ValueFnCounterSys.perturbedValueFn ε (fun _ ↦ 1) = -(1 / ε)) ∧
    lemma4ValueFnCounterSys.valueFnEReal (fun _ ↦ 1) = ⊥ := by
  have hnotbdd : ¬ BddBelow (Set.range (lemma4ValueFnCounterSys.cost (fun _ ↦ 1))) := by
    rw [not_bddBelow_iff]
    intro m
    refine ⟨-(|m| + 1), ⟨fun _ _ ↦ -(|m| + 1) / 2, ?_⟩, ?_⟩
    · rw [lemma4ValueFnCounterSys_cost_eq]
      ring
    · have : -m ≤ |m| := neg_le_abs m
      linarith
  have hval0 : lemma4ValueFnCounterSys.valueFn (fun _ ↦ 1) = 0 := by
    rw [LQSystem.valueFn_def, Real.sInf_of_not_bddBelow hnotbdd]
  refine ⟨hnotbdd, hval0, ?_, ?_⟩
  · intro ε hε
    have hinv : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
    have hcost_eps : ∀ u : ℕ → Fin 1 → ℝ,
        (lemma4ValueFnCounterSys.perturbedSys ε).cost (fun _ ↦ 1) u =
          2 * u 0 0 + ε * (u 0 0) ^ 2 := by
      intro u
      change lemma4ValueFnCounterSys.perturbedCost ε (fun _ ↦ 1) u = _
      rw [lemma4ValueFnCounterSys.perturbedCost_eq, lemma4ValueFnCounterSys_cost_eq]
      simp only [Finset.range_one, Finset.sum_singleton, dotProduct, Fin.sum_univ_one]
      ring
    have hlb : ∀ u : ℕ → Fin 1 → ℝ,
        -(1 / ε) ≤ (lemma4ValueFnCounterSys.perturbedSys ε).cost (fun _ ↦ 1) u := by
      intro u
      rw [hcost_eps]
      have hsq : 0 ≤ ε * (u 0 0 + 1 / ε) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
      have hid : 2 * u 0 0 + ε * (u 0 0) ^ 2 = ε * (u 0 0 + 1 / ε) ^ 2 - 1 / ε := by
        calc 2 * u 0 0 + ε * (u 0 0) ^ 2
            = 2 * u 0 0 * (ε * (1 / ε)) + ε * (u 0 0) ^ 2 +
                (ε * (1 / ε)) * (1 / ε) - 1 / ε := by rw [hinv]; ring
          _ = ε * (u 0 0 + 1 / ε) ^ 2 - 1 / ε := by ring
      linarith
    have hmin : (lemma4ValueFnCounterSys.perturbedSys ε).cost (fun _ ↦ 1)
        (fun _ _ ↦ -(1 / ε)) = -(1 / ε) := by
      rw [hcost_eps]
      calc 2 * -(1 / ε) + ε * (-(1 / ε)) ^ 2
          = -(2 / ε) + (ε * (1 / ε)) * (1 / ε) := by ring
        _ = -(1 / ε) := by rw [hinv]; ring
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
    · rw [← hmin]
      exact (lemma4ValueFnCounterSys.perturbedSys ε).valueFn_le_cost (fun _ ↦ 1)
        ⟨-(1 / ε), by rintro _ ⟨u, rfl⟩; exact hlb u⟩ _
    · rintro _ ⟨u, rfl⟩
      exact hlb u
  · by_contra hne_bot
    have hne_top : lemma4ValueFnCounterSys.valueFnEReal (fun _ ↦ 1) ≠ ⊤ := by
      intro htop
      have hle : lemma4ValueFnCounterSys.valueFnEReal (fun _ ↦ 1) ≤
          (lemma4ValueFnCounterSys.cost (fun _ ↦ 1) 0 : EReal) := iInf_le _ 0
      rw [htop] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
    have hz : lemma4ValueFnCounterSys.valueFnEReal (fun _ ↦ 1) =
        ((lemma4ValueFnCounterSys.valueFnEReal (fun _ ↦ 1)).toReal : EReal) :=
      (EReal.coe_toReal hne_top hne_bot).symm
    rw [not_bddBelow_iff] at hnotbdd
    rcases hnotbdd (lemma4ValueFnCounterSys.valueFnEReal (fun _ ↦ 1)).toReal with
      ⟨_, ⟨u, rfl⟩, hu⟩
    have hle : ((lemma4ValueFnCounterSys.valueFnEReal (fun _ ↦ 1)).toReal : EReal) ≤
        (lemma4ValueFnCounterSys.cost (fun _ ↦ 1) u : EReal) := by
      rw [← hz]
      exact iInf_le _ u
    rw [EReal.coe_le_coe_iff] at hle
    linarith

/-- Non-degenerate 2-step system ($N = 2$, $x_1 = x_0 + u_0$, $x_2 = u_1$,
$J(x_0, u) = x_1^2 + u_1^2 = (x_0 + u_0)^2 + u_1^2$) witnessing `IsWeakClosedLoopOptimal` on the
full horizon `{t | t < 2}` with non-zero gain `K*₀ = -1`. -/
def weakWitnessSys : LQSystem (Fin 1) (Fin 1) 2 where
  A t := if t = 0 then mat1 1 else mat1 0
  B t := mat1 1
  Q t := if t = 1 then mat1 1 else mat1 0
  R t := if t = 1 then mat1 1 else mat1 0
  S _ := mat1 0
  H := mat1 0
  hQ t _ := by split_ifs <;> exact isSymm_mat1 _
  hR t _ := by split_ifs <;> exact isSymm_mat1 _
  hH := isSymm_mat1 0

theorem weakWitnessSys_isWeakClosedLoopOptimal :
    let Kstar : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ if t = 0 then mat1 (-1) else mat1 0
    weakWitnessSys.IsWeakClosedLoopOptimal {t | t < 2} Kstar 0 ∧
    Kstar 0 ≠ 0 := by
  have hcost : ∀ (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ),
      weakWitnessSys.cost x₀ u = (x₀ 0 + u 0 0) ^ 2 + (u 1 0) ^ 2 := by
    intro x₀ u
    simp [LQSystem.cost_def, Finset.sum_range_succ, LQSystem.stageCost_def,
      LQSystem.stateTraj_succ, weakWitnessSys, mat1_mulVec, dotProduct]
    ring
  let Kstar : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ if t = 0 then mat1 (-1) else mat1 0
  refine ⟨?_, ?_⟩
  · rw [weakWitnessSys.isWeakClosedLoopOptimal_iff_forall_control]
    intro x₀
    let ustar : ℕ → Fin 1 → ℝ := fun t ↦ if t = 0 then -x₀ else 0
    refine ⟨ustar, fun t ht ↦ ?_, fun u ↦ ?_⟩
    · have ht2 : t < 2 := ht
      interval_cases t <;>
        · ext i
          fin_cases i
          simp [ustar, mat1_mulVec]
    · rw [hcost, hcost]
      simp only [ustar, ite_true, one_ne_zero, ite_false, Pi.neg_apply, Pi.zero_apply,
        add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro h0
    have h00 : (if (0 : ℕ) = 0 then mat1 (-1) else mat1 0) 0 0 = 0 :=
      congrFun (congrFun h0 0) 0
    simp only [ite_true, mat1_apply] at h00
    norm_num at h00

end Lemma4ValueFnAndWeakWitness

end Papers.arxiv_2502_11415
