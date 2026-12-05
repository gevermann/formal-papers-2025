module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizamudheen V, Riyasudheen TK, Noufal
   Asharaf, Shefeeq T, "Modified Cubic B-spline Based Differential Quadrature Methods for
   Time-fractional Black-Scholes Equation", arXiv:2508.06780, https://arxiv.org/abs/2508.06780.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SplineQuadrature
public import PaperLib.NumericalAnalysis.TimeIntegration.CaputoL1
public import Papers.arxiv_2508_06780.ContinuousModel

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Temporal L1 and Spatial Modified Cubic B-Spline DQM Discretization

Formalizes Section 2 of Nizamudheen, Riyasudheen, Asharaf, and Shefeeq (`arXiv:2508.06780`):

- Uniform temporal partition $0 = \eta_0 < \eta_1 < \dots < \eta_N = T$ with step
  $\Delta\eta = T / N$ and uniform spatial partition $B_x = s_0 < s_1 < \dots < s_M = B_y$
  with step $h = (B_y - B_x) / M$.
- Positivity, initial normalization $\delta_0 = 1$, strict monotonicity $\delta_{p-1} > \delta_p$ of
  the Caputo $L1$ quadrature weights $\delta_p = (p + 1)^{1 - \alpha} - p^{1 - \alpha}$
  (`l1Weight_zero`, `l1Weight_pos`, `l1Weight_strictAnti`, `l1Weight_sub_one_gt`; Section 2.1,
  items i–iii), and the $\mathcal{O}(\Delta\eta^{2-\alpha})$ $L1$ truncation error bound on the
  uniform temporal grid (equation (2.1)).
- First- and second-order boundary-modified cubic B-spline differential quadrature weight
  matrices $h^{-1} \mathbf{X}_M$ and $h^{-2} \mathbf{Y}_M$ (equations (2.2)–(2.3)), the defining
  matrix identity $\mathbf{A}_M \mathbf{X}_M^\top = \mathbf{B}_M$, and exact nodal differentiation
  on cubic polynomials $\mathcal{P}_3$.
- The fully discrete implicit $L1$-DQM system $\mathbf{L} \mathbf{U}^{k+1} = \mathbf{R}^{k+1}$
  (equations (2.4)–(2.7)), its equivalence with the raw $L1$-DQM scheme, the exact discrepancy
  identity $(\delta_k - 1)\,\mathbf{U}^0$ isolating the omitted $\delta_k$ factor on
  $\mathbf{U}^0$ in equation (2.7), and concrete counterexamples for both that omission and the
  reaction-term sign misprint $+c u_i^{k+1}$ in equations (2.4)–(2.5).

All declarations are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2508_06780

/-! ### Uniform Temporal and Spatial Meshes -/

/-- Uniform temporal step size $\Delta\eta = T / N$ partitioning $[0, T]$ into $N$ subintervals. -/
noncomputable def timeStep (T : ℝ) (N : ℕ) : ℝ :=
  T / (N : ℝ)

/-- Definitional unfolding of `timeStep`. -/
theorem timeStep_def (T : ℝ) (N : ℕ) :
    timeStep T N = T / (N : ℝ) := by
  delta timeStep
  rfl

/-- Evaluation formula for `timeStep`. -/
@[simp, grind =] theorem timeStep_apply (T : ℝ) (N : ℕ) :
    timeStep T N = T / (N : ℝ) := by
  delta timeStep
  rfl

/-- Positivity of the uniform temporal step size $\Delta\eta = T / N > 0$ when $T > 0$ and
$N \ne 0$. -/
theorem timeStep_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : N ≠ 0) :
    0 < timeStep T N :=
  div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))

/-- Uniform temporal grid node $\eta_n = n\,\Delta\eta$ for $n \in \mathbb{N}$. -/
noncomputable def timeNode (T : ℝ) (N n : ℕ) : ℝ :=
  (n : ℝ) * timeStep T N

/-- Definitional unfolding of `timeNode`. -/
theorem timeNode_def (T : ℝ) (N : ℕ) :
    timeNode T N = fun n : ℕ ↦ (n : ℝ) * timeStep T N := by
  delta timeNode
  rfl

/-- Evaluation formula for `timeNode`. -/
@[simp, grind =] theorem timeNode_apply (T : ℝ) (N n : ℕ) :
    timeNode T N n = (n : ℝ) * timeStep T N := by
  delta timeNode
  rfl

/-- The initial temporal node is $\eta_0 = 0$. -/
theorem timeNode_zero (T : ℝ) (N : ℕ) :
    timeNode T N 0 = 0 := by
  simp

/-- For $N \ne 0$, the terminal temporal node is $\eta_N = T$. -/
theorem timeNode_nat_cast (T : ℝ) {N : ℕ} (hN : N ≠ 0) :
    timeNode T N N = T := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [timeNode_apply, timeStep_apply, mul_div_cancel₀ _ hN_ne]

/-- Adjacent temporal nodes satisfy $\eta_{n+1} - \eta_n = \Delta\eta$. -/
theorem timeNode_succ_sub (T : ℝ) (N n : ℕ) :
    timeNode T N (n + 1) - timeNode T N n = timeStep T N := by
  simp only [timeNode_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform spatial step size $h = (B_y - B_x) / M$ partitioning $[B_x, B_y]$ into $M$
subintervals. -/
noncomputable def spaceStep (B_x B_y : ℝ) (M : ℕ) : ℝ :=
  (B_y - B_x) / (M : ℝ)

/-- Definitional unfolding of `spaceStep`. -/
theorem spaceStep_def (B_x B_y : ℝ) (M : ℕ) :
    spaceStep B_x B_y M = (B_y - B_x) / (M : ℝ) := by
  delta spaceStep
  rfl

/-- Evaluation formula for `spaceStep`. -/
@[simp, grind =] theorem spaceStep_apply (B_x B_y : ℝ) (M : ℕ) :
    spaceStep B_x B_y M = (B_y - B_x) / (M : ℝ) := by
  delta spaceStep
  rfl

/-- Positivity of the uniform spatial step size $h = (B_y - B_x) / M > 0$ when $B_x < B_y$ and
$M \ne 0$. -/
theorem spaceStep_pos {B_x B_y : ℝ} {M : ℕ} (hB : B_x < B_y) (hM : M ≠ 0) :
    0 < spaceStep B_x B_y M :=
  div_pos (sub_pos.mpr hB) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))

/-- Uniform spatial grid node $s_i = B_x + i\,h$ for $i \in \{0, \dots, M\}$. -/
noncomputable def spaceNode (B_x B_y : ℝ) (M : ℕ) (i : Fin (M + 1)) : ℝ :=
  B_x + (i.1 : ℝ) * spaceStep B_x B_y M

/-- Definitional unfolding of `spaceNode`. -/
theorem spaceNode_def (B_x B_y : ℝ) (M : ℕ) :
    spaceNode B_x B_y M = fun i : Fin (M + 1) ↦ B_x + (i.1 : ℝ) * spaceStep B_x B_y M := by
  delta spaceNode
  rfl

/-- Evaluation formula for `spaceNode`. -/
@[simp, grind =] theorem spaceNode_apply (B_x B_y : ℝ) (M : ℕ) (i : Fin (M + 1)) :
    spaceNode B_x B_y M i = B_x + (i.1 : ℝ) * spaceStep B_x B_y M := by
  delta spaceNode
  rfl

/-- The left boundary spatial node is $s_0 = B_x$. -/
theorem spaceNode_zero (B_x B_y : ℝ) (M : ℕ) :
    spaceNode B_x B_y M ⟨0, Nat.succ_pos M⟩ = B_x := by
  simp

/-- For $M \ne 0$, the right boundary spatial node is $s_M = B_y$. -/
theorem spaceNode_last (B_x B_y : ℝ) {M : ℕ} (hM : M ≠ 0) :
    spaceNode B_x B_y M ⟨M, Nat.lt_succ_self M⟩ = B_y := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [spaceNode_apply, spaceStep_apply, mul_div_cancel₀ _ hM_ne, add_sub_cancel]

/-! ### Caputo L1 Quadrature Weight Properties (Section 2.1, items i–iii) -/

/-- Property (i) of the Caputo $L1$ weights: $\delta_0 = 1$ for $\alpha < 1$. -/
theorem l1Weight_zero {α : ℝ} (hα : α < 1) :
    MeasureTheory.caputoL1Weight α 0 = 1 :=
  MeasureTheory.caputoL1Weight_zero hα

/-- Property (ii) of the Caputo $L1$ weights: $\delta_p > 0$ for all $p \in \mathbb{N}$ when
$\alpha < 1$. -/
theorem l1Weight_pos {α : ℝ} (hα : α < 1) (p : ℕ) :
    0 < MeasureTheory.caputoL1Weight α p :=
  MeasureTheory.caputoL1Weight_pos hα p

/-- Property (iii) of the Caputo $L1$ weights: $p \mapsto \delta_p$ is strictly antitone on
$\mathbb{N}$ for $0 < \alpha < 1$. -/
theorem l1Weight_strictAnti {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAnti (MeasureTheory.caputoL1Weight α) :=
  MeasureTheory.strictAnti_caputoL1Weight hα0 hα1

/-- Strict consecutive decay $\delta_p < \delta_{p-1}$ for $p \ge 1$ and $0 < \alpha < 1$. -/
theorem l1Weight_sub_one_gt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p : ℕ} (hp : 1 ≤ p) :
    MeasureTheory.caputoL1Weight α p < MeasureTheory.caputoL1Weight α (p - 1) :=
  MeasureTheory.caputoL1Weight_sub_one_gt hα0 hα1 hp

/-- **Uniform $L1$ truncation error bound (equation (2.1))**: for $0 < \alpha < 1$, $T > 0$,
$N \ne 0$, and $u(s, \cdot) \in C^2([0, \eta_{k+1}])$ with $|u_{\eta\eta}(s, \zeta)| \le M_2$,
$$|{}_0^C D_\eta^\alpha u(s, \eta_{k+1}) -
(\mathcal{D}_{\mathrm{L1}}^{\alpha, \Delta\eta} u(s, \cdot))_{k+1}|
\le \frac{M_2}{\Gamma(2 - \alpha)} \Delta\eta^{2 - \alpha}.$$ -/
theorem l1_truncation_error_le {α T M₂ : ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ} {N k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hN : N ≠ 0)
    (hu : ContDiffOn ℝ 2 (u s) (Icc 0 (timeNode T N (k + 1))))
    (hM₂ : ∀ ζ ∈ Ioo 0 (timeNode T N (k + 1)), |deriv (deriv (u s)) ζ| ≤ M₂) :
    |caputoDeriv α 0 (u s) (timeNode T N (k + 1)) -
        caputoL1 α 0 (timeStep T N) (u s) k| ≤
      (Real.Gamma (2 - α))⁻¹ * M₂ * (timeStep T N) ^ (2 - α) := by
  have hdt : 0 < timeStep T N := timeStep_pos hT hN
  have hnode : (0 : ℝ) + ((k + 1 : ℕ) : ℝ) * timeStep T N = timeNode T N (k + 1) := by
    simp [timeNode_apply]
  rw [← hnode]
  exact abs_caputoDeriv_sub_caputoL1_le_linXu hα0 hα1 hdt (by simpa [hnode] using hu)
    (by simpa [hnode] using hM₂)

/-- **Uniform $L1$ truncation error bound for the forward modified Riemann–Liouville derivative
(equations (1.4) and (2.1))**: for $0 < \alpha < 1$, $T > 0$, $k + 1 < N$, and
$u(s, \cdot) \in C^2([0, T])$ with $|u_{\eta\eta}(s, \zeta)| \le M_2$ on $(0, T)$,
$$|{}_0 D_\eta^\alpha u(s, \eta_{k+1}) -
(\mathcal{D}_{\mathrm{L1}}^{\alpha, \Delta\eta} u(s, \cdot))_{k+1}|
\le \frac{M_2}{\Gamma(2 - \alpha)} \Delta\eta^{2 - \alpha}.$$ -/
theorem leftModifiedRLDeriv_l1_truncation_error_le {α T M₂ : ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ}
    {N k : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hkN : k + 1 < N)
    (hu : ContDiffOn ℝ 2 (u s) (Icc 0 T))
    (hM₂ : ∀ ζ ∈ Ioo 0 T, |deriv (deriv (u s)) ζ| ≤ M₂) :
    |leftModifiedRLDeriv α u s (timeNode T N (k + 1)) -
        caputoL1 α 0 (timeStep T N) (u s) k| ≤
      (Real.Gamma (2 - α))⁻¹ * M₂ * (timeStep T N) ^ (2 - α) := by
  have hN : N ≠ 0 := by omega
  have hdt : 0 < timeStep T N := timeStep_pos hT hN
  have hη_pos : 0 < timeNode T N (k + 1) := by
    rw [timeNode_apply]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hdt
  have hη_lt : timeNode T N (k + 1) < T := by
    have hlt : ((k + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hkN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc timeNode T N (k + 1)
        = (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * T := by
          rw [timeNode_apply, timeStep_apply]
          ring
      _ < 1 * T := mul_lt_mul_of_pos_right ((div_lt_one hN_pos).mpr hlt) hT
      _ = T := one_mul T
  have hu1 : ContDiffOn ℝ 1 (u s) (Icc 0 T) := hu.of_le (by norm_num)
  rw [leftModifiedRLDeriv_eq_caputoDeriv hα1 hu1 ⟨hη_pos, hη_lt⟩]
  have hsub_Icc : Icc 0 (timeNode T N (k + 1)) ⊆ Icc 0 T := Icc_subset_Icc_right hη_lt.le
  have hsub_Ioo : Ioo 0 (timeNode T N (k + 1)) ⊆ Ioo 0 T := Ioo_subset_Ioo_right hη_lt.le
  exact l1_truncation_error_le hα0 hα1 hT hN (hu.mono hsub_Icc)
    fun ζ hζ ↦ hM₂ ζ (hsub_Ioo hζ)

/-! ### Spatial DQM Weight Matrices and Operators (Subsection 2.2, eqs. (2.2)–(2.3)) -/

/-- First-order spatial DQM weight matrix $(p^{(1)}_{ij}) = h^{-1} \mathbf{X}_M$ derived from
boundary-modified cubic B-splines (equation (2.2)). -/
noncomputable def spatialWeight1 (h : ℝ) (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (1 / h) • BSpline.modifiedCubicDQM1 M

/-- Definitional unfolding of `spatialWeight1`. -/
theorem spatialWeight1_def (h : ℝ) (M : ℕ) :
    spatialWeight1 h M = (1 / h) • BSpline.modifiedCubicDQM1 M := by
  delta spatialWeight1
  rfl

/-- Entrywise evaluation formula for `spatialWeight1`. -/
@[simp, grind =] theorem spatialWeight1_apply (h : ℝ) (M : ℕ) (i j : Fin (M + 1)) :
    spatialWeight1 h M i j = (1 / h) * BSpline.modifiedCubicDQM1 M i j := by
  delta spatialWeight1
  rfl

/-- Second-order spatial DQM weight matrix $(p^{(2)}_{ij}) = h^{-2} \mathbf{Y}_M$ with
$\mathbf{Y}_M = \mathbf{X}_M^2$ (equation (2.3)). -/
noncomputable def spatialWeight2 (h : ℝ) (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (1 / h ^ 2) • BSpline.modifiedCubicDQM2 M

/-- Definitional unfolding of `spatialWeight2`. -/
theorem spatialWeight2_def (h : ℝ) (M : ℕ) :
    spatialWeight2 h M = (1 / h ^ 2) • BSpline.modifiedCubicDQM2 M := by
  delta spatialWeight2
  rfl

/-- Entrywise evaluation formula for `spatialWeight2`. -/
@[simp, grind =] theorem spatialWeight2_apply (h : ℝ) (M : ℕ) (i j : Fin (M + 1)) :
    spatialWeight2 h M i j = (1 / h ^ 2) * BSpline.modifiedCubicDQM2 M i j := by
  delta spatialWeight2
  rfl

/-- Discrete first-order spatial differential quadrature operator approximating
$u_s(s_i, \eta) \approx \sum_{j=0}^M p^{(1)}_{ij} u(s_j, \eta)$ (equation (2.2)). -/
noncomputable def dqmFirstDeriv {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  spatialWeight1 h M *ᵥ v

/-- Definitional unfolding of `dqmFirstDeriv`. -/
theorem dqmFirstDeriv_def {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) :
    dqmFirstDeriv h v = spatialWeight1 h M *ᵥ v := by
  delta dqmFirstDeriv
  rfl

/-- Coordinatewise evaluation formula for `dqmFirstDeriv`. -/
@[simp, grind =] theorem dqmFirstDeriv_apply {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    dqmFirstDeriv h v i = (spatialWeight1 h M *ᵥ v) i := by
  delta dqmFirstDeriv
  rfl

/-- Discrete second-order spatial differential quadrature operator approximating
$u_{ss}(s_i, \eta) \approx \sum_{j=0}^M p^{(2)}_{ij} u(s_j, \eta)$ (equation (2.3)). -/
noncomputable def dqmSecondDeriv {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  spatialWeight2 h M *ᵥ v

/-- Definitional unfolding of `dqmSecondDeriv`. -/
theorem dqmSecondDeriv_def {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ) :
    dqmSecondDeriv h v = spatialWeight2 h M *ᵥ v := by
  delta dqmSecondDeriv
  rfl

/-- Coordinatewise evaluation formula for `dqmSecondDeriv`. -/
@[simp, grind =] theorem dqmSecondDeriv_apply {M : ℕ} (h : ℝ) (v : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    dqmSecondDeriv h v i = (spatialWeight2 h M *ᵥ v) i := by
  delta dqmSecondDeriv
  rfl

/-- Exact nodal first-order differentiation of cubic polynomials $\mathcal{P}_3$: for $M \ge 7$,
$h > 0$, and $\deg P \le 3$, `dqmFirstDeriv` reproduces $P'$ at all grid nodes $B_x + i\,h$. -/
theorem dqmFirstDeriv_poly_eq {M : ℕ} (hM : 7 ≤ M) {B_x h : ℝ} (hh : 0 < h)
    (P : ℝ[X]) (hP : P.natDegree ≤ 3) :
    dqmFirstDeriv h (fun i : Fin (M + 1) ↦ P.eval (B_x + (i.1 : ℝ) * h)) =
      fun i : Fin (M + 1) ↦ (Polynomial.derivative P).eval (B_x + (i.1 : ℝ) * h) := by
  rw [dqmFirstDeriv_def, spatialWeight1_def, Matrix.smul_mulVec]
  exact BSpline.modifiedCubicDQM1_mulVec_poly_eq hM hh P hP

/-- Exact nodal second-order differentiation of cubic polynomials $\mathcal{P}_3$: for $M \ge 7$,
$h > 0$, and $\deg P \le 3$, `dqmSecondDeriv` reproduces $P''$ at all grid nodes $B_x + i\,h$. -/
theorem dqmSecondDeriv_poly_eq {M : ℕ} (hM : 7 ≤ M) {B_x h : ℝ} (hh : 0 < h)
    (P : ℝ[X]) (hP : P.natDegree ≤ 3) :
    dqmSecondDeriv h (fun i : Fin (M + 1) ↦ P.eval (B_x + (i.1 : ℝ) * h)) =
      fun i : Fin (M + 1) ↦
        (Polynomial.derivative (Polynomial.derivative P)).eval (B_x + (i.1 : ℝ) * h) := by
  rw [dqmSecondDeriv_def, spatialWeight2_def, Matrix.smul_mulVec]
  exact BSpline.modifiedCubicDQM2_mulVec_poly_eq hM hh P hP

/-- **Collocation weight equation $\mathbf{A}_M \mathbf{X}_M^\top = \mathbf{B}_M$** (Subsection
2.2): for $M \ge 7$, the first-order DQM weight matrix `BSpline.modifiedCubicDQM1 M` solves the
collocation system $\mathbf{A}_M \mathbf{X}_M^\top = \mathbf{B}_M$. -/
theorem collocMatrix_mul_dqm1_transpose {M : ℕ} (hM : 7 ≤ M) :
    BSpline.modifiedCubicCollocMatrix M * (BSpline.modifiedCubicDQM1 M)ᵀ =
      BSpline.modifiedCubicDerivMatrix M := by
  rw [BSpline.modifiedCubicDQM1_def, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (BSpline.isUnit_modifiedCubicCollocMatrix hM)),
    Matrix.one_mul]

/-! ### Full L1-DQM System Matrices and Time-Stepping Equations (eqs. (2.4)–(2.7), (3.1)–(3.2)) -/

/-- Temporal scaling parameter $d = \Delta\eta^\alpha \Gamma(2 - \alpha)$ introduced in
equation (2.5). -/
noncomputable def schemeScale (α dt : ℝ) : ℝ :=
  dt ^ α * Real.Gamma (2 - α)

/-- Definitional unfolding of `schemeScale`. -/
theorem schemeScale_def (α dt : ℝ) :
    schemeScale α dt = dt ^ α * Real.Gamma (2 - α) := by
  delta schemeScale
  rfl

/-- Evaluation formula for `schemeScale`. -/
@[simp, grind =] theorem schemeScale_apply (α dt : ℝ) :
    schemeScale α dt = dt ^ α * Real.Gamma (2 - α) := by
  delta schemeScale
  rfl

/-- Positivity of $d = \Delta\eta^\alpha \Gamma(2 - \alpha) > 0$ when $\alpha < 2$ and
$\Delta\eta > 0$. -/
theorem schemeScale_pos {α dt : ℝ} (hα : α < 2) (hdt : 0 < dt) :
    0 < schemeScale α dt :=
  mul_pos (Real.rpow_pos_of_pos hdt α) (Real.Gamma_pos_of_pos (sub_pos.mpr hα))

/-- Discrete spatial stiffness matrix $\mathbf{P} = \frac{a}{h^2}\mathbf{Y}_M +
\frac{b}{h}\mathbf{X}_M$ defined in Lemma 3.1 (equation (3.1)). -/
noncomputable def spatialStiffOp (a b h : ℝ) (M : ℕ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (a / h ^ 2) • BSpline.modifiedCubicDQM2 M + (b / h) • BSpline.modifiedCubicDQM1 M

/-- Definitional unfolding of `spatialStiffOp`. -/
theorem spatialStiffOp_def (a b h : ℝ) (M : ℕ) :
    spatialStiffOp a b h M =
      (a / h ^ 2) • BSpline.modifiedCubicDQM2 M + (b / h) • BSpline.modifiedCubicDQM1 M := by
  delta spatialStiffOp
  rfl

/-- Entrywise evaluation formula for `spatialStiffOp`. -/
@[simp, grind =] theorem spatialStiffOp_apply (a b h : ℝ) (M : ℕ) (i j : Fin (M + 1)) :
    spatialStiffOp a b h M i j =
      (a / h ^ 2) * BSpline.modifiedCubicDQM2 M i j +
        (b / h) * BSpline.modifiedCubicDQM1 M i j := by
  delta spatialStiffOp
  rfl

/-- Action of `spatialStiffOp` on a nodal vector decomposes into `dqmSecondDeriv` and
`dqmFirstDeriv`. -/
theorem spatialStiffOp_mulVec_eq (a b h : ℝ) (M : ℕ) (v : Fin (M + 1) → ℝ) :
    spatialStiffOp a b h M *ᵥ v = a • dqmSecondDeriv h v + b • dqmFirstDeriv h v := by
  rw [spatialStiffOp_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dqmSecondDeriv_def, dqmFirstDeriv_def, spatialWeight2_def, spatialWeight1_def,
    Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul, smul_smul]
  ring_nf

/-- Implicit $L1$-DQM system matrix
$\mathbf{L} = (1 + c d)\mathbf{I} - d\,\mathbf{P} =
(1 + c d)\mathbf{I} - \frac{a d}{h^2}\mathbf{Y}_M - \frac{b d}{h}\mathbf{X}_M$
defined in equations (2.6)–(2.7). -/
noncomputable def schemeMatrix (a b c d h : ℝ) (M : ℕ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (1 + c * d) • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) - d • spatialStiffOp a b h M

/-- Definitional unfolding of `schemeMatrix`. -/
theorem schemeMatrix_def (a b c d h : ℝ) (M : ℕ) :
    schemeMatrix a b c d h M =
      (1 + c * d) • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) -
        d • spatialStiffOp a b h M := by
  delta schemeMatrix
  rfl

/-- Entrywise evaluation formula for `schemeMatrix`. -/
@[simp, grind =] theorem schemeMatrix_apply (a b c d h : ℝ) (M : ℕ) (i j : Fin (M + 1)) :
    schemeMatrix a b c d h M i j =
      (1 + c * d) * (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) i j -
        d * spatialStiffOp a b h M i j := by
  delta schemeMatrix
  rfl

/-- Exact right-hand side of the $L1$-DQM time-stepping equation at step $k$:
$$\mathbf{R}^{k+1}_{\mathrm{exact}} =
\sum_{p=0}^{k-1} (\delta_p - \delta_{p+1})\mathbf{U}^{k-p} + \delta_k \mathbf{U}^0 +
d\,\mathbf{F}^{k+1}.$$ -/
noncomputable def exactHistoryRHS {M : ℕ} (α : ℝ) (k : ℕ) (U F : ℕ → Fin (M + 1) → ℝ)
    (d : ℝ) : Fin (M + 1) → ℝ :=
  (∑ p ∈ Finset.range k,
    (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) • U (k - p)) +
    MeasureTheory.caputoL1Weight α k • U 0 + d • F (k + 1)

/-- Definitional unfolding of `exactHistoryRHS`. -/
theorem exactHistoryRHS_def {M : ℕ} (α : ℝ) (k : ℕ) (U F : ℕ → Fin (M + 1) → ℝ) (d : ℝ) :
    exactHistoryRHS α k U F d =
      (∑ p ∈ Finset.range k,
        (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) • U (k - p)) +
        MeasureTheory.caputoL1Weight α k • U 0 + d • F (k + 1) := by
  delta exactHistoryRHS
  rfl

/-- Coordinatewise evaluation formula for `exactHistoryRHS`. -/
@[simp, grind =] theorem exactHistoryRHS_apply {M : ℕ} (α : ℝ) (k : ℕ)
    (U F : ℕ → Fin (M + 1) → ℝ) (d : ℝ) (i : Fin (M + 1)) :
    exactHistoryRHS α k U F d i =
      (∑ p ∈ Finset.range k,
        (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
          U (k - p) i) +
        MeasureTheory.caputoL1Weight α k * U 0 i + d * F (k + 1) i := by
  delta exactHistoryRHS
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- At $k = 0$ (for $\alpha < 1$), `exactHistoryRHS` simplifies to $\mathbf{U}^0 + d\mathbf{F}^1$,
matching equation (2.6). -/
theorem exactHistoryRHS_zero {M : ℕ} {α : ℝ} (hα : α < 1) (U F : ℕ → Fin (M + 1) → ℝ) (d : ℝ) :
    exactHistoryRHS α 0 U F d = U 0 + d • F 1 := by
  simp [exactHistoryRHS_def, MeasureTheory.caputoL1Weight_zero hα]

/-- Printed right-hand side of equation (2.7) and equation (3.2) in the source paper, where the
factor $\delta_k$ multiplying $\mathbf{U}^0$ was omitted:
$$\mathbf{R}^{k+1}_{\mathrm{paper}} =
\sum_{p=0}^{k-1} (\delta_p - \delta_{p+1})\mathbf{U}^{k-p} + \mathbf{U}^0 +
d\,\mathbf{F}^{k+1}.$$ -/
noncomputable def paperStepRHS {M : ℕ} (α : ℝ) (k : ℕ) (U F : ℕ → Fin (M + 1) → ℝ)
    (d : ℝ) : Fin (M + 1) → ℝ :=
  (∑ p ∈ Finset.range k,
    (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) • U (k - p)) +
    U 0 + d • F (k + 1)

/-- Definitional unfolding of `paperStepRHS`. -/
theorem paperStepRHS_def {M : ℕ} (α : ℝ) (k : ℕ) (U F : ℕ → Fin (M + 1) → ℝ) (d : ℝ) :
    paperStepRHS α k U F d =
      (∑ p ∈ Finset.range k,
        (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) • U (k - p)) +
        U 0 + d • F (k + 1) := by
  delta paperStepRHS
  rfl

/-- Coordinatewise evaluation formula for `paperStepRHS`. -/
@[simp, grind =] theorem paperStepRHS_apply {M : ℕ} (α : ℝ) (k : ℕ)
    (U F : ℕ → Fin (M + 1) → ℝ) (d : ℝ) (i : Fin (M + 1)) :
    paperStepRHS α k U F d i =
      (∑ p ∈ Finset.range k,
        (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
          U (k - p) i) +
        U 0 i + d * F (k + 1) i := by
  delta paperStepRHS
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma schemeScale_mul_caputo_coeff {α dt : ℝ} (hα : α < 1) (hdt : 0 < dt) :
    schemeScale α dt * (dt ^ (-α) / Real.Gamma (2 - α)) = 1 := by
  have hG : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [schemeScale_apply]
  calc dt ^ α * Real.Gamma (2 - α) * (dt ^ (-α) / Real.Gamma (2 - α))
      = (dt ^ α * dt ^ (-α)) * (Real.Gamma (2 - α) / Real.Gamma (2 - α)) := by ring
    _ = dt ^ (α + -α) * 1 := by rw [← Real.rpow_add hdt, div_self hG]
    _ = 1 := by simp

private lemma rawScheme_iff_scaledScheme {M : ℕ} {a b c h α dt : ℝ} (hα : α < 1) (hdt : 0 < dt)
    (U F : ℕ → Fin (M + 1) → ℝ) (k : ℕ) :
    (dt ^ (-α) / Real.Gamma (2 - α)) • MeasureTheory.caputoL1DiffSum α U k =
        spatialStiffOp a b h M *ᵥ U (k + 1) - c • U (k + 1) + F (k + 1) ↔
      MeasureTheory.caputoL1DiffSum α U k =
        schemeScale α dt •
          (spatialStiffOp a b h M *ᵥ U (k + 1) - c • U (k + 1) + F (k + 1)) := by
  set d : ℝ := schemeScale α dt
  have hd_pos : 0 < d := schemeScale_pos (by linarith) hdt
  have hd_mul : d * (dt ^ (-α) / Real.Gamma (2 - α)) = 1 :=
    schemeScale_mul_caputo_coeff hα hdt
  constructor
  · intro h1
    have h2 := congr_arg (fun v : Fin (M + 1) → ℝ ↦ d • v) h1
    rwa [smul_smul, hd_mul, one_smul] at h2
  · intro h1
    have h2 := congr_arg (fun v : Fin (M + 1) → ℝ ↦ d⁻¹ • v) h1
    rw [smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul] at h2
    have hcoeff : dt ^ (-α) / Real.Gamma (2 - α) = d⁻¹ :=
      mul_left_cancel₀ hd_pos.ne' (hd_mul.trans (mul_inv_cancel₀ hd_pos.ne').symm)
    rw [hcoeff, h2]

/-- Initial step specialization ($k = 0$, equation (2.6)): for $\alpha < 1$ and $\Delta\eta > 0$,
the raw $L1$-DQM equation at $k = 0$ is equivalent to
$\mathbf{L}\mathbf{U}^1 = \mathbf{U}^0 + d\mathbf{F}^1$. -/
theorem rawScheme_zero_iff_stepOne {M : ℕ} {a b c h α dt : ℝ} (hα : α < 1) (hdt : 0 < dt)
    (U F : ℕ → Fin (M + 1) → ℝ) :
    (dt ^ (-α) / Real.Gamma (2 - α)) • MeasureTheory.caputoL1DiffSum α U 0 =
        spatialStiffOp a b h M *ᵥ U 1 - c • U 1 + F 1 ↔
      schemeMatrix a b c (schemeScale α dt) h M *ᵥ U 1 =
        U 0 + schemeScale α dt • F 1 := by
  rw [rawScheme_iff_scaledScheme hα hdt U F 0, MeasureTheory.caputoL1DiffSum_zero hα U,
    schemeMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  simp only [funext_iff, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun _ ↦ ⟨fun hi ↦ by linarith, fun hi ↦ by linarith⟩

/-- **Equivalence of the raw L1-DQM discretization (2.4) with the implicit matrix system**:
for $\alpha < 1$, $\Delta\eta > 0$, $d = \Delta\eta^\alpha \Gamma(2 - \alpha)$, and every time
level $k \in \mathbb{N}$,
$$\frac{\Delta\eta^{-\alpha}}{\Gamma(2 - \alpha)} \sum_{p=0}^k \delta_p(\mathbf{U}^{k+1-p} -
\mathbf{U}^{k-p}) = \mathbf{P}\mathbf{U}^{k+1} - c\mathbf{U}^{k+1} + \mathbf{F}^{k+1}
\iff \mathbf{L}\mathbf{U}^{k+1} = \mathbf{R}^{k+1}_{\mathrm{exact}}.$$ -/
theorem rawScheme_iff_matrixStep {M : ℕ} {a b c h α dt : ℝ} (hα : α < 1) (hdt : 0 < dt)
    (U F : ℕ → Fin (M + 1) → ℝ) (k : ℕ) :
    (dt ^ (-α) / Real.Gamma (2 - α)) • MeasureTheory.caputoL1DiffSum α U k =
        spatialStiffOp a b h M *ᵥ U (k + 1) - c • U (k + 1) + F (k + 1) ↔
      schemeMatrix a b c (schemeScale α dt) h M *ᵥ U (k + 1) =
        exactHistoryRHS α k U F (schemeScale α dt) := by
  rw [rawScheme_iff_scaledScheme hα hdt U F k,
    MeasureTheory.caputoL1DiffSum_eq_sub_history hα U, schemeMatrix_def,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    exactHistoryRHS_def]
  simp only [funext_iff, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun _ ↦ ⟨fun hi ↦ by linarith, fun hi ↦ by linarith⟩

/-- **Exact discrepancy identity for equation (2.7)/(3.2)**: the difference between the exact
$L1$ history right-hand side and the printed right-hand side in equations (2.7) and (3.2) is
$(\delta_k - 1)\,\mathbf{U}^0$. -/
theorem exactHistoryRHS_sub_paperStepRHS {M : ℕ} (α : ℝ) (k : ℕ)
    (U F : ℕ → Fin (M + 1) → ℝ) (d : ℝ) :
    exactHistoryRHS α k U F d - paperStepRHS α k U F d =
      (MeasureTheory.caputoL1Weight α k - 1) • U 0 := by
  ext i
  simp only [exactHistoryRHS_apply, paperStepRHS_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For $0 < \alpha < 1$, $k \ge 1$, and $\mathbf{U}^0 \ne 0$, the exact $L1$ history right-hand
side differs strictly from the printed right-hand side of equation (2.7). -/
theorem exactHistoryRHS_ne_paperStepRHS {M : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) {U : ℕ → Fin (M + 1) → ℝ} (hU0 : U 0 ≠ 0)
    (F : ℕ → Fin (M + 1) → ℝ) (d : ℝ) :
    exactHistoryRHS α k U F d ≠ paperStepRHS α k U F d := by
  intro heq
  have hdiff : exactHistoryRHS α k U F d - paperStepRHS α k U F d = 0 := sub_eq_zero.mpr heq
  rw [exactHistoryRHS_sub_paperStepRHS, smul_eq_zero, sub_eq_zero] at hdiff
  rcases hdiff with hw | h0
  · exact MeasureTheory.caputoL1Weight_ne_one_of_pos hα0 hα1 hk hw
  · exact hU0 h0

/-- **Counterexample to the omitted $\delta_k$ factor in equations (2.7) and (3.2)**: at
$M = 7$, $\alpha = 1/2$, $k = 1$, $\Delta\eta = 1$, $h = 1$, and constant grid data
$\mathbf{U}^n \equiv \mathbf{1}$, $\mathbf{F}^n \equiv c\,\mathbf{1}$ (with Example 4.1 parameters
$a = 1/32$, $b = 3/160$, $c = 1/20$), the raw $L1$-DQM scheme holds identically whereas the printed
equation $\mathbf{L}\mathbf{U}^2 = \mathbf{R}^2_{\mathrm{paper}}$ fails. -/
theorem rawScheme_counterexample_paperStepRHS_seven_half :
    let U : ℕ → Fin 8 → ℝ := fun _ _ ↦ 1
    let F : ℕ → Fin 8 → ℝ := fun _ _ ↦ 1 / 20
    let a : ℝ := 1 / 32
    let b : ℝ := 3 / 160
    let c : ℝ := 1 / 20
    let d : ℝ := schemeScale (1 / 2) 1
    ((1 : ℝ) ^ (-(1 / 2 : ℝ)) / Real.Gamma (2 - 1 / 2)) •
        MeasureTheory.caputoL1DiffSum (1 / 2) U 1 =
      spatialStiffOp a b 1 7 *ᵥ U 2 - c • U 2 + F 2 ∧
      schemeMatrix a b c d 1 7 *ᵥ U 2 ≠ paperStepRHS (1 / 2) 1 U F d := by
  dsimp only
  let U : ℕ → Fin 8 → ℝ := fun _ _ ↦ 1
  let F : ℕ → Fin 8 → ℝ := fun _ _ ↦ 1 / 20
  have hconst : (fun i : Fin 8 ↦ (1 : ℝ)) =
      fun i : Fin 8 ↦ (Polynomial.C (1 : ℝ)).eval (0 + (i.1 : ℝ) * 1) := by
    ext i; simp
  have hd1 : dqmFirstDeriv (M := 7) 1 (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [hconst, dqmFirstDeriv_poly_eq (le_rfl) zero_lt_one (Polynomial.C (1 : ℝ))
      ((Polynomial.natDegree_C (1 : ℝ)).le.trans (by decide))]
    ext i; simp
  have hd2 : dqmSecondDeriv (M := 7) 1 (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [hconst, dqmSecondDeriv_poly_eq (le_rfl) zero_lt_one (Polynomial.C (1 : ℝ))
      ((Polynomial.natDegree_C (1 : ℝ)).le.trans (by decide))]
    ext i; simp
  have hP : spatialStiffOp (1 / 32) (3 / 160) 1 7 *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [spatialStiffOp_mulVec_eq, hd2, hd1, smul_zero, smul_zero, add_zero]
  have hraw : ((1 : ℝ) ^ (-(1 / 2 : ℝ)) / Real.Gamma (2 - 1 / 2)) •
      MeasureTheory.caputoL1DiffSum (1 / 2) U 1 =
      spatialStiffOp (1 / 32) (3 / 160) 1 7 *ᵥ U 2 - (1 / 20 : ℝ) • U 2 + F 2 := by
    change _ = spatialStiffOp (1 / 32) (3 / 160) 1 7 *ᵥ (fun _ ↦ 1) -
      (1 / 20 : ℝ) • (fun _ ↦ 1) + (fun _ ↦ 1 / 20)
    rw [MeasureTheory.caputoL1DiffSum_const, smul_zero, hP, zero_sub]
    ext i; simp
  have hexact : schemeMatrix (1 / 32) (3 / 160) (1 / 20) (schemeScale (1 / 2) 1) 1 7 *ᵥ U 2 =
      exactHistoryRHS (1 / 2) 1 U F (schemeScale (1 / 2) 1) :=
    (rawScheme_iff_matrixStep (by norm_num) zero_lt_one U F 1).mp hraw
  have hU0 : U 0 ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    norm_num [U] at this
  refine ⟨hraw, ?_⟩
  rw [hexact]
  exact exactHistoryRHS_ne_paperStepRHS (by norm_num) (by norm_num) le_rfl hU0 F
    (schemeScale (1 / 2) 1)

/-- **Reaction-sign mismatch for equations (2.4)–(2.5)**: with $c > 0$, $d > 0$, and $M \ge 7$,
the sign $+c u_i^{k+1}$ printed on the right-hand side of equations (2.4)–(2.5) yields the matrix
$(1 - c d)\mathbf{I} - d\,\mathbf{P}$, which disagrees with
$\mathbf{L} = (1 + c d)\mathbf{I} - d\,\mathbf{P}$ on constant vectors $\mathbf{v} = \mathbf{1}$. -/
theorem rawScheme_reaction_sign_mismatch {M : ℕ} (hM : 7 ≤ M) {a b c d h : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hh : 0 < h) :
    ((1 - c * d) • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) -
        d • spatialStiffOp a b h M) *ᵥ (fun _ ↦ (1 : ℝ)) ≠
      schemeMatrix a b c d h M *ᵥ (fun _ ↦ (1 : ℝ)) := by
  have hconst : (fun i : Fin (M + 1) ↦ (1 : ℝ)) =
      fun i : Fin (M + 1) ↦ (Polynomial.C (1 : ℝ)).eval (0 + (i.1 : ℝ) * h) := by
    ext i; simp
  have hd1 : dqmFirstDeriv (M := M) h (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [hconst, dqmFirstDeriv_poly_eq hM hh (Polynomial.C (1 : ℝ))
      ((Polynomial.natDegree_C (1 : ℝ)).le.trans (by decide))]
    ext i; simp
  have hd2 : dqmSecondDeriv (M := M) h (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [hconst, dqmSecondDeriv_poly_eq hM hh (Polynomial.C (1 : ℝ))
      ((Polynomial.natDegree_C (1 : ℝ)).le.trans (by decide))]
    ext i; simp
  have hP : spatialStiffOp a b h M *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [spatialStiffOp_mulVec_eq, hd2, hd1, smul_zero, smul_zero, add_zero]
  intro heq
  have h0 := congr_fun heq 0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hP,
    smul_zero, sub_zero, schemeMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, hP, smul_zero, sub_zero] at h0
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h0
  exact absurd (by linarith : c * d = 0) (mul_ne_zero hc hd)

/-- **Counterexample to the middle-branch typo in equation (2.8)** (`maindraft.tex:241`): on
$[s_{j-1}, s_j)$, equation (2.8) prints $h^{-3}((s - s_{j-2})^3 - 4(s - s_j)^3)$ instead of
$h^{-3}((s - s_{j-2})^3 - 4(s - s_{j-1})^3)$. Evaluating at $s = s_{j-1} = a + (j - 1) h$ yields
$5 \ne 1 = C_j(a, h, s_{j-1})$ for all $a \in \mathbb{R}$, $h > 0$, and $j \in \mathbb{Z}$. -/
theorem eq2_8_printed_counterexample {a h : ℝ} (hh : 0 < h) (j : ℤ) :
    let s := a + (j - 1 : ℤ) * h
    let s_m2 := a + (j - 2 : ℤ) * h
    let s_j := a + (j : ℤ) * h
    ((s - s_m2) ^ 3 - 4 * (s - s_j) ^ 3) / h ^ 3 = 5 ∧
      BSpline.cardinalCubic a h j s = 1 ∧
      ((s - s_m2) ^ 3 - 4 * (s - s_j) ^ 3) / h ^ 3 ≠ BSpline.cardinalCubic a h j s := by
  intro s s_m2 s_j
  have hlhs : ((s - s_m2) ^ 3 - 4 * (s - s_j) ^ 3) / h ^ 3 = 5 := by
    dsimp [s, s_m2, s_j]
    push_cast
    field_simp [hh.ne']
    ring
  have hrhs : BSpline.cardinalCubic a h j s = 1 :=
    BSpline.cardinalCubic_node_sub_one hh j
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- **Counterexample to the $\tilde{C}_2$ coefficient typo** (`maindraft.tex:269`): the source
prints $\tilde{C}_2 \coloneqq C_2 + \frac{88}{37}C_1 - \frac{21}{37}C_0 - \frac{4}{37}C_1$
with $C_1$ instead of $C_{-1}$ in the second term. For every $M \ge 7$, $a \in \mathbb{R}$, and
$h > 0$, evaluating the printed expression at $s_1 = a + h$ yields $352 / 37$, whereas the
boundary-modified spline satisfies $\tilde{C}_2(a, h, s_1) = 0$ (matching
$(\mathbf{A}_M)_{2, 1} = 0$). -/
theorem tildeC2_printed_counterexample {M : ℕ} (hM : 7 ≤ M) {a h : ℝ} (hh : 0 < h) :
    let s₁ := a + (1 : ℤ) * h
    let printedC2 := BSpline.cardinalCubic a h 2 s₁ +
      (88 / 37 : ℝ) * BSpline.cardinalCubic a h 1 s₁ -
      (21 / 37 : ℝ) * BSpline.cardinalCubic a h 0 s₁ -
      (4 / 37 : ℝ) * BSpline.cardinalCubic a h 1 s₁
    printedC2 = 352 / 37 ∧
      BSpline.modifiedCubic M a h ⟨2, by omega⟩ s₁ = 0 ∧
      BSpline.modifiedCubicCollocMatrix M ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 ∧
      printedC2 ≠ BSpline.modifiedCubic M a h ⟨2, by omega⟩ s₁ := by
  intro s₁ printedC2
  have hc0 : BSpline.cardinalCubic a h 0 s₁ = 1 := by
    simpa [s₁] using BSpline.cardinalCubic_node_add_one (a := a) hh 0
  have hc1 : BSpline.cardinalCubic a h 1 s₁ = 4 := by
    simpa [s₁] using BSpline.cardinalCubic_node_self a h 1
  have hc2 : BSpline.cardinalCubic a h 2 s₁ = 1 := by
    simpa [s₁] using BSpline.cardinalCubic_node_sub_one (a := a) hh 2
  have hcm1 : BSpline.cardinalCubic a h (-1) s₁ = 0 := by
    simpa [s₁] using BSpline.cardinalCubic_node_eq_zero (a := a) hh (-1) 1 (by decide)
  have hprinted : printedC2 = 352 / 37 := by
    dsimp [printedC2]
    rw [hc0, hc1, hc2]
    norm_num
  have hmod : BSpline.modifiedCubic M a h ⟨2, by omega⟩ s₁ = 0 := by
    rw [BSpline.modifiedCubic_two a h rfl, hc2, hcm1, hc0, hc1]
    norm_num
  have hmat : BSpline.modifiedCubicCollocMatrix M ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 := by
    rw [BSpline.modifiedCubicCollocMatrix_apply, BSpline.modifiedCubic_two 0 1 rfl]
    have h0 : BSpline.cardinalCubic 0 1 0 (1 : ℝ) = 1 := by
      simpa using BSpline.cardinalCubic_node_add_one (a := 0) zero_lt_one 0
    have h1 : BSpline.cardinalCubic 0 1 1 (1 : ℝ) = 4 := by
      simpa using BSpline.cardinalCubic_node_self 0 1 1
    have h2 : BSpline.cardinalCubic 0 1 2 (1 : ℝ) = 1 := by
      simpa using BSpline.cardinalCubic_node_sub_one (a := 0) zero_lt_one 2
    have hm1 : BSpline.cardinalCubic 0 1 (-1) (1 : ℝ) = 0 := by
      simpa using BSpline.cardinalCubic_node_eq_zero (a := 0) zero_lt_one (-1) 1 (by decide)
    simp only [Nat.cast_one]
    rw [h2, hm1, h0, h1]
    norm_num
  refine ⟨hprinted, hmod, hmat, ?_⟩
  rw [hprinted, hmod]
  norm_num

/-! ### Concrete Non-Vacuity Witness ($M = 7$, $\alpha = 1/2$) -/

/-- Non-vacuity witness verifying positivity and endpoint identities of the temporal and spatial
meshes, $L1$ weight decay, and scaling parameter positivity at $M = 7$ and $\alpha = 1/2$. -/
theorem discretization_nonvacuity_seven_half :
    0 < timeStep 1 10 ∧
      timeNode 1 10 10 = 1 ∧
      0 < spaceStep (-1) 1 7 ∧
      spaceNode (-1) 1 7 ⟨7, by decide⟩ = 1 ∧
      0 < schemeScale (1 / 2) (timeStep 1 10) ∧
      MeasureTheory.caputoL1Weight (1 / 2) 1 < MeasureTheory.caputoL1Weight (1 / 2) 0 := by
  refine ⟨timeStep_pos zero_lt_one (by decide), timeNode_nat_cast 1 (by decide),
    spaceStep_pos (by norm_num) (by decide), spaceNode_last (-1) 1 (by decide),
    schemeScale_pos (by norm_num) (timeStep_pos zero_lt_one (by decide)),
    l1Weight_strictAnti (by norm_num) (by norm_num) (Nat.zero_lt_one)⟩

end Papers.arxiv_2508_06780
