module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Continuous Setup and Nonuniform L2 Caputo Temporal Discretization Definitions

This module defines the continuous time-fractional Cahn--Hilliard reaction and free-energy
functionals (`arXiv:2508.17178v1`, Section 1), the nonuniform temporal mesh carrier, linear and
quadratic Lagrange interpolants, discrete L2 Caputo convolution kernels, the relaxed step-ratio
splitting parameter and auxiliary functions (Section 2), the discrete gradient quadratic
functionals, and the cubic nonuniform temporal mesh of Section 5.1, all under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2508_17178.cahnHilliardReaction`,
  `Papers.arxiv_2508_17178.doubleWellPotential`,
  `Papers.arxiv_2508_17178.ginzburgLandauEnergy`: cubic reaction term $f(u) = u^3 - u$,
  double-well potential $F(u) = \frac{1}{4}(1 - u^2)^2$, and continuous Ginzburg--Landau energy.
* `Papers.arxiv_2508_17178.TemporalMesh`: nonuniform temporal mesh on $[0, T]$ with step sizes
  $\tau_k$, maximum step size $\tau_{\max}$, step ratios $\rho_k$, and backward differences
  $\nabla_\tau$.
* `Papers.arxiv_2508_17178.linearLagrangePoly`, `Papers.arxiv_2508_17178.quadLagrangePoly`,
  `Papers.arxiv_2508_17178.kernelC`, `Papers.arxiv_2508_17178.kernelD`,
  `Papers.arxiv_2508_17178.kernelB`, `Papers.arxiv_2508_17178.discreteCaputoL2`: Lagrange
  interpolants and L2 Caputo discrete convolution operator.
* `Papers.arxiv_2508_17178.rhoBar`, `Papers.arxiv_2508_17178.splittingTheta`,
  `Papers.arxiv_2508_17178.kernelCTilde`, `Papers.arxiv_2508_17178.auxKernelJ`,
  `Papers.arxiv_2508_17178.stepRatioAuxQ2`, `Papers.arxiv_2508_17178.stepRatioStar`,
  `Papers.arxiv_2508_17178.stepRatioQ`, `Papers.arxiv_2508_17178.stepRatioAuxQ3`: novel L2
  splitting parameters, kernels, and critical step-ratio functions.
* `Papers.arxiv_2508_17178.gradQuadY`, `Papers.arxiv_2508_17178.gradQuadYR`,
  `Papers.arxiv_2508_17178.discreteGradFunctionalG`: discrete gradient quadratic functionals.
* `Papers.arxiv_2508_17178.cubicMeshDenom`, `Papers.arxiv_2508_17178.cubicMeshStep`,
  `Papers.arxiv_2508_17178.cubicTemporalMesh`: specialized cubic nonuniform mesh satisfying
  $1 < \rho_k \le \frac{125}{27} < \overline{\rho}$.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * `\label{eq.1.1}`, `\label{eq.1.6}` (L139--169): continuous TFCH reaction,
    Caputo fractional derivative (`MeasureTheory.caputoDeriv`), and Ginzburg--Landau energy.
  * `\label{eq.2.1}`--`\label{eq.2.8}` (L215--388): nonuniform temporal mesh, Lagrange
    interpolants, discrete L2 kernels $c_{n-k}^{(n)}, d_{n-k}^{(n)}, B_{n-k}^{(n)}$, and modified
    splitting $\theta, \widetilde{c}_{n-k}^{(n)}$.
  * `\label{Le.2.2}`, `\label{Th.2.6}`
    (L392--568): auxiliary step-ratio functions $q, q_2, q_3, \rho^*(\alpha)$, auxiliary kernels
    $J_{n-k}^{(n)}$, and discrete gradient functionals $Y, Y_R, \mathcal{G}$.
  * Section 5.1 (L1117--1125): cubic nonuniform temporal grid construction.

## Formalization Notes

None in this module (pure definitions and exact algebraic evaluations).
-/

public section

namespace Papers.arxiv_2508_17178

open MeasureTheory Set

/-! ### 1. Continuous Reaction, Double-Well Potential, and Ginzburg--Landau Energy -/

/-- The cubic Cahn--Hilliard nonlinear reaction function $f(u) = u^3 - u$. -/
def cahnHilliardReaction (u : ℝ) : ℝ :=
  u ^ 3 - u

/-- Definitional unfolding of `cahnHilliardReaction`. -/
theorem cahnHilliardReaction_def : cahnHilliardReaction = fun u : ℝ ↦ u ^ 3 - u := by
  rfl

@[simp, grind =]
theorem cahnHilliardReaction_apply (u : ℝ) : cahnHilliardReaction u = u ^ 3 - u := by
  rfl

/-- The Ginzburg--Landau double-well potential $F(u) = \frac{1}{4}(1 - u^2)^2$. -/
noncomputable def doubleWellPotential (u : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 - u ^ 2) ^ 2

/-- Definitional unfolding of `doubleWellPotential`. -/
theorem doubleWellPotential_def :
    doubleWellPotential = fun u : ℝ ↦ (1 / 4 : ℝ) * (1 - u ^ 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem doubleWellPotential_apply (u : ℝ) :
    doubleWellPotential u = (1 / 4 : ℝ) * (1 - u ^ 2) ^ 2 := by
  rfl

/-- Continuous Ginzburg--Landau free energy functional
$E[u] = \int_a^b \left(\frac{\varepsilon^2}{2} |u'(x)|^2 + F(u(x))\right)\mathrm{d}x$ on
$\Omega = (a, b)$. -/
noncomputable def ginzburgLandauEnergy (ε a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo a b, ((ε ^ 2 / 2) * (deriv u x) ^ 2 + doubleWellPotential (u x))

/-- Definitional unfolding of `ginzburgLandauEnergy`. -/
theorem ginzburgLandauEnergy_def (ε a b : ℝ) (u : ℝ → ℝ) :
    ginzburgLandauEnergy ε a b u =
      ∫ x in Ioo a b, ((ε ^ 2 / 2) * (deriv u x) ^ 2 + doubleWellPotential (u x)) := by
  rfl

/-! ### 2. Nonuniform Temporal Mesh, Step Ratios, and Backward Differences -/

/-- A nonuniform temporal mesh dividing $[0, T]$ into $N \ge 1$ subintervals via strictly
increasing nodes $0 = t_0 < t_1 < \cdots < t_N = T$ (extended strictly monotonically to all
indices so adjacent future step ratios such as $\rho_{N+1}$ are canonically well-defined). -/
@[ext]
structure TemporalMesh (N : ℕ) (T : ℝ) where
  /-- Node sequence $t_k$ for $k \in \mathbb{N}$. -/
  t : ℕ → ℝ
  /-- Positive number of steps $N \ge 1$. -/
  pos_N : 0 < N
  /-- Initial node $t_0 = 0$. -/
  t_zero : t 0 = 0
  /-- Terminal node $t_N = T$. -/
  t_end : t N = T
  /-- Strict monotonicity of the temporal nodes. -/
  strictMono_t : StrictMono t

namespace TemporalMesh

section MeshAPI

variable {N : ℕ} {T : ℝ}

/-- Positivity of the final time $T > 0$ for any `TemporalMesh N T`. -/
theorem pos_T (M : TemporalMesh N T) : 0 < T := by
  rw [← M.t_end, ← M.t_zero]
  exact M.strictMono_t M.pos_N

/-- Nonnegativity of every temporal node $t_k \ge 0$. -/
theorem t_nonneg (M : TemporalMesh N T) (k : ℕ) : 0 ≤ M.t k := by
  rw [← M.t_zero]
  exact M.strictMono_t.monotone (Nat.zero_le k)

/-- Positivity of $t_k > 0$ for every $k \ge 1$. -/
theorem t_pos (M : TemporalMesh N T) {k : ℕ} (hk : 1 ≤ k) : 0 < M.t k := by
  rw [← M.t_zero]
  exact M.strictMono_t (Nat.pos_of_ne_zero (by omega))

/-- Variable time-step size $\tau_k = t_k - t_{k-1}$ for $k \ge 1$ (with $\tau_0 = 0$). -/
def step (M : TemporalMesh N T) (k : ℕ) : ℝ :=
  if k = 0 then 0 else M.t k - M.t (k - 1)

/-- Definitional unfolding of `TemporalMesh.step`. -/
theorem step_def (M : TemporalMesh N T) (k : ℕ) :
    M.step k = if k = 0 then 0 else M.t k - M.t (k - 1) := by
  rfl

@[simp, grind =]
theorem step_zero (M : TemporalMesh N T) : M.step 0 = 0 := by
  rfl

@[simp]
theorem step_of_one_le (M : TemporalMesh N T) {k : ℕ} (hk : 1 ≤ k) :
    M.step k = M.t k - M.t (k - 1) := by
  have hk0 : k ≠ 0 := by omega
  simp [step, hk0]

/-- Evaluation of `TemporalMesh.step` at `k + 1`. -/
theorem step_succ (M : TemporalMesh N T) (k : ℕ) : M.step (k + 1) = M.t (k + 1) - M.t k := by
  rfl

/-- Strict positivity of every time step $\tau_k > 0$ for $k \ge 1$. -/
theorem step_pos (M : TemporalMesh N T) {k : ℕ} (hk : 1 ≤ k) : 0 < M.step k := by
  rw [M.step_of_one_le hk]
  exact sub_pos.mpr (M.strictMono_t (by omega))

/-- Nonvanishing of every time step $\tau_k \neq 0$ for $k \ge 1$. -/
theorem step_ne_zero (M : TemporalMesh N T) {k : ℕ} (hk : 1 ≤ k) : M.step k ≠ 0 :=
  (M.step_pos hk).ne'

/-- Maximum step size $\tau_{\max} := \max_{1 \le k \le N} \tau_k$. -/
noncomputable def maxStep (M : TemporalMesh N T) : ℝ :=
  (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr M.pos_N) M.step

/-- Definitional unfolding of `TemporalMesh.maxStep`. -/
theorem maxStep_def (M : TemporalMesh N T) :
    M.maxStep = (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr M.pos_N) M.step := by
  rfl

/-- Every step size $\tau_k$ ($1 \le k \le N$) is bounded above by $\tau_{\max}$. -/
theorem step_le_maxStep (M : TemporalMesh N T) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    M.step k ≤ M.maxStep :=
  Finset.le_sup' M.step (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)

/-- Upper-bound characterization of $\tau_{\max}$. -/
theorem maxStep_le_iff (M : TemporalMesh N T) {C : ℝ} :
    M.maxStep ≤ C ↔ ∀ k, 1 ≤ k → k ≤ N → M.step k ≤ C := by
  constructor
  · intro hC k hk1 hkN
    exact (M.step_le_maxStep hk1 hkN).trans hC
  · intro hC
    exact Finset.sup'_le _ _ fun k hk ↦ hC k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- Strict positivity of the maximum step size $\tau_{\max} > 0$. -/
theorem maxStep_pos (M : TemporalMesh N T) : 0 < M.maxStep :=
  lt_of_lt_of_le (M.step_pos le_rfl) (M.step_le_maxStep le_rfl M.pos_N)

/-- Adjacent time-step ratio $\rho_1 := 0$ and $\rho_k := \tau_k / \tau_{k-1}$ for $k \ge 2$. -/
noncomputable def ratio (M : TemporalMesh N T) (k : ℕ) : ℝ :=
  if k ≤ 1 then 0 else M.step k / M.step (k - 1)

/-- Definitional unfolding of `TemporalMesh.ratio`. -/
theorem ratio_def (M : TemporalMesh N T) (k : ℕ) :
    M.ratio k = if k ≤ 1 then 0 else M.step k / M.step (k - 1) := by
  rfl

@[simp, grind =]
theorem ratio_zero (M : TemporalMesh N T) : M.ratio 0 = 0 := by
  rfl

@[simp, grind =]
theorem ratio_one (M : TemporalMesh N T) : M.ratio 1 = 0 := by
  rfl

@[simp]
theorem ratio_of_two_le (M : TemporalMesh N T) {k : ℕ} (hk : 2 ≤ k) :
    M.ratio k = M.step k / M.step (k - 1) := by
  have hk1 : ¬ k ≤ 1 := by omega
  simp [ratio, hk1]

/-- Strict positivity of every adjacent step ratio $\rho_k > 0$ for $k \ge 2$. -/
theorem ratio_pos (M : TemporalMesh N T) {k : ℕ} (hk : 2 ≤ k) : 0 < M.ratio k := by
  rw [M.ratio_of_two_le hk]
  exact div_pos (M.step_pos (by omega)) (M.step_pos (by omega))

/-- Strict positivity of $1 + \rho_k > 0$ for all $k \in \mathbb{N}$. -/
theorem one_add_ratio_pos (M : TemporalMesh N T) (k : ℕ) : 0 < 1 + M.ratio k := by
  by_cases hk : k ≤ 1
  · have h0 : M.ratio k = 0 := by simp [ratio, hk]
    linarith
  · have hk2 : 2 ≤ k := by omega
    linarith [M.ratio_pos hk2]

end MeshAPI

end TemporalMesh

/-- Backward difference operator $\nabla_\tau w^k := w^k - w^{k-1}$ on any additive group. -/
def backDiff {E : Type*} [AddCommGroup E] (w : ℕ → E) (k : ℕ) : E :=
  w k - w (k - 1)

/-- Definitional unfolding of `backDiff`. -/
theorem backDiff_def {E : Type*} [AddCommGroup E] (w : ℕ → E) :
    backDiff w = fun k ↦ w k - w (k - 1) := by
  rfl

@[simp, grind =]
theorem backDiff_apply {E : Type*} [AddCommGroup E] (w : ℕ → E) (k : ℕ) :
    backDiff w k = w k - w (k - 1) := by
  rfl

/-! ### 3. Linear and Quadratic Lagrange Interpolants and L2 Caputo Kernels -/

section Kernels

variable {N : ℕ} {T : ℝ}

/-- Linear Lagrange interpolation polynomial $L_{1,1}(t)$ on $\{t_0, t_1\}$ built on
`Lagrange.interpolate`. -/
noncomputable def linearLagrangePoly (M : TemporalMesh N T) (w : ℕ → ℝ) : Polynomial ℝ :=
  Lagrange.interpolate ({0, 1} : Finset ℕ) M.t w

/-- Definitional unfolding of `linearLagrangePoly`. -/
theorem linearLagrangePoly_def (M : TemporalMesh N T) (w : ℕ → ℝ) :
    linearLagrangePoly M w = Lagrange.interpolate ({0, 1} : Finset ℕ) M.t w := by
  rfl

/-- Quadratic Lagrange interpolation polynomial $L_{2,k}(t)$ on $\{t_{k-1}, t_k, t_{k+1}\}$
($k \ge 1$) built on `Lagrange.interpolate`. -/
noncomputable def quadLagrangePoly (M : TemporalMesh N T) (w : ℕ → ℝ) (k : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate ({k - 1, k, k + 1} : Finset ℕ) M.t w

/-- Definitional unfolding of `quadLagrangePoly`. -/
theorem quadLagrangePoly_def (M : TemporalMesh N T) (w : ℕ → ℝ) (k : ℕ) :
    quadLagrangePoly M w k = Lagrange.interpolate ({k - 1, k, k + 1} : Finset ℕ) M.t w := by
  rfl

/-- Primary Caputo L2 kernel $c_m^{(n)} = c_{n-k}^{(n)}$ (`m = n - k` for `0 ≤ m < n`), given by
$\frac{(t_n - t_{k-1})^{1-\alpha} - (t_n - t_k)^{1-\alpha}}{\tau_k \Gamma(2-\alpha)}$. -/
noncomputable def kernelC (M : TemporalMesh N T) (α : ℝ) (n m : ℕ) : ℝ :=
  if m < n then
    ((M.t n - M.t (n - m - 1)) ^ (1 - α) - (M.t n - M.t (n - m)) ^ (1 - α)) /
      (M.step (n - m) * Real.Gamma (2 - α))
  else 0

/-- Definitional unfolding of `kernelC`. -/
theorem kernelC_def (M : TemporalMesh N T) (α : ℝ) (n m : ℕ) :
    kernelC M α n m =
      if m < n then
        ((M.t n - M.t (n - m - 1)) ^ (1 - α) - (M.t n - M.t (n - m)) ^ (1 - α)) /
          (M.step (n - m) * Real.Gamma (2 - α))
      else 0 := by
  rfl

@[simp]
theorem kernelC_sub_apply (M : TemporalMesh N T) (α : ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    kernelC M α n (n - k) =
      ((M.t n - M.t (k - 1)) ^ (1 - α) - (M.t n - M.t k) ^ (1 - α)) /
        (M.step k * Real.Gamma (2 - α)) := by
  have hlt : n - k < n := by omega
  have hsub : n - (n - k) = k := by omega
  simp [kernelC, hlt, hsub]

/-- Secondary Caputo L2 quadratic correction kernel $d_m^{(n)} = d_{n-k}^{(n)}$ (`m = n - k` for
`0 ≤ m < n`), given by
$\frac{2[(t_n - t_{k-1})^{2-\alpha} - (t_n - t_k)^{2-\alpha}]}{\tau_k^2 \Gamma(3-\alpha)}
- \frac{(t_n - t_{k-1})^{1-\alpha} + (t_n - t_k)^{1-\alpha}}{\tau_k \Gamma(2-\alpha)}$. -/
noncomputable def kernelD (M : TemporalMesh N T) (α : ℝ) (n m : ℕ) : ℝ :=
  if m < n then
    2 * ((M.t n - M.t (n - m - 1)) ^ (2 - α) - (M.t n - M.t (n - m)) ^ (2 - α)) /
        (M.step (n - m) ^ 2 * Real.Gamma (3 - α)) -
      ((M.t n - M.t (n - m - 1)) ^ (1 - α) + (M.t n - M.t (n - m)) ^ (1 - α)) /
        (M.step (n - m) * Real.Gamma (2 - α))
  else 0

/-- Definitional unfolding of `kernelD`. -/
theorem kernelD_def (M : TemporalMesh N T) (α : ℝ) (n m : ℕ) :
    kernelD M α n m =
      if m < n then
        2 * ((M.t n - M.t (n - m - 1)) ^ (2 - α) - (M.t n - M.t (n - m)) ^ (2 - α)) /
            (M.step (n - m) ^ 2 * Real.Gamma (3 - α)) -
          ((M.t n - M.t (n - m - 1)) ^ (1 - α) + (M.t n - M.t (n - m)) ^ (1 - α)) /
            (M.step (n - m) * Real.Gamma (2 - α))
      else 0 := by
  rfl

@[simp]
theorem kernelD_sub_apply (M : TemporalMesh N T) (α : ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    kernelD M α n (n - k) =
      2 * ((M.t n - M.t (k - 1)) ^ (2 - α) - (M.t n - M.t k) ^ (2 - α)) /
          (M.step k ^ 2 * Real.Gamma (3 - α)) -
        ((M.t n - M.t (k - 1)) ^ (1 - α) + (M.t n - M.t k) ^ (1 - α)) /
          (M.step k * Real.Gamma (2 - α)) := by
  have hlt : n - k < n := by omega
  have hsub : n - (n - k) = k := by omega
  simp [kernelD, hlt, hsub]

/-- Unified L2 discrete Caputo convolution kernel $B_m^{(n)} = B_{n-k}^{(n)}$ (`m = n - k` for
`0 ≤ m < n`), combining `kernelC` and `kernelD` from quadratic/linear Lagrange interpolation. -/
noncomputable def kernelB (M : TemporalMesh N T) (α : ℝ) (n m : ℕ) : ℝ :=
  if m < n then
    let k := n - m
    if n = 1 then
      kernelC M α 1 0
    else if n = 2 ∧ k = 1 then
      kernelC M α 2 1 - kernelD M α 2 1 / (1 + M.ratio 2) -
        (M.ratio 2 ^ 2 / (1 + M.ratio 2)) * kernelD M α 2 0
    else if k = n then
      kernelC M α n 0 + kernelD M α n 1 / (M.ratio n * (1 + M.ratio n)) +
        (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0
    else if k = 1 then
      kernelC M α n (n - 1) - kernelD M α n (n - 1) / (1 + M.ratio 2)
    else if k = n - 1 then
      kernelC M α n 1 + kernelD M α n 2 / (M.ratio (n - 1) * (1 + M.ratio (n - 1))) -
        kernelD M α n 1 / (1 + M.ratio n) -
        (M.ratio n ^ 2 / (1 + M.ratio n)) * kernelD M α n 0
    else
      kernelC M α n (n - k) + kernelD M α n (n - k + 1) / (M.ratio k * (1 + M.ratio k)) -
        kernelD M α n (n - k) / (1 + M.ratio (k + 1))
  else 0

/-- Definitional unfolding of `kernelB`. -/
theorem kernelB_def (M : TemporalMesh N T) (α : ℝ) (n m : ℕ) :
    kernelB M α n m =
      if m < n then
        let k := n - m
        if n = 1 then
          kernelC M α 1 0
        else if n = 2 ∧ k = 1 then
          kernelC M α 2 1 - kernelD M α 2 1 / (1 + M.ratio 2) -
            (M.ratio 2 ^ 2 / (1 + M.ratio 2)) * kernelD M α 2 0
        else if k = n then
          kernelC M α n 0 + kernelD M α n 1 / (M.ratio n * (1 + M.ratio n)) +
            (M.ratio n / (1 + M.ratio n)) * kernelD M α n 0
        else if k = 1 then
          kernelC M α n (n - 1) - kernelD M α n (n - 1) / (1 + M.ratio 2)
        else if k = n - 1 then
          kernelC M α n 1 + kernelD M α n 2 / (M.ratio (n - 1) * (1 + M.ratio (n - 1))) -
            kernelD M α n 1 / (1 + M.ratio n) -
            (M.ratio n ^ 2 / (1 + M.ratio n)) * kernelD M α n 0
        else
          kernelC M α n (n - k) + kernelD M α n (n - k + 1) / (M.ratio k * (1 + M.ratio k)) -
            kernelD M α n (n - k) / (1 + M.ratio (k + 1))
      else 0 := by
  rfl

/-- Discrete L2 Caputo fractional derivative operator
$\mathcal{D}_\tau^\alpha w^n := \sum_{k=1}^n B_{n-k}^{(n)} \nabla_\tau w^k$ on any real module. -/
noncomputable def discreteCaputoL2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : TemporalMesh N T) (α : ℝ) (w : ℕ → E) (n : ℕ) : E :=
  ∑ k ∈ Finset.Icc 1 n, kernelB M α n (n - k) • backDiff w k

/-- Definitional unfolding of `discreteCaputoL2`. -/
theorem discreteCaputoL2_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : TemporalMesh N T) (α : ℝ) (w : ℕ → E) (n : ℕ) :
    discreteCaputoL2 M α w n = ∑ k ∈ Finset.Icc 1 n, kernelB M α n (n - k) • backDiff w k := by
  rfl

@[simp]
theorem discreteCaputoL2_real_apply (M : TemporalMesh N T) (α : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    discreteCaputoL2 M α w n = ∑ k ∈ Finset.Icc 1 n, kernelB M α n (n - k) * backDiff w k := by
  rfl

/-- Truncation error $R_t^n := \partial_t^\alpha w(t_n) - \mathcal{D}_\tau^\alpha (w \circ t)^n$
between the exact Caputo derivative `MeasureTheory.caputoDeriv α 0 w (M.t n)` and the discrete L2
formula. -/
noncomputable def caputoTruncationError (M : TemporalMesh N T) (α : ℝ) (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  caputoDeriv α 0 w (M.t n) - discreteCaputoL2 M α (fun k ↦ w (M.t k)) n

/-- Definitional unfolding of `caputoTruncationError`. -/
theorem caputoTruncationError_def (M : TemporalMesh N T) (α : ℝ) (w : ℝ → ℝ) (n : ℕ) :
    caputoTruncationError M α w n =
      caputoDeriv α 0 w (M.t n) - discreteCaputoL2 M α (fun k ↦ w (M.t k)) n := by
  rfl

/-! ### 4. Relaxed Step-Ratio Splitting Parameters, Auxiliary Kernels, and Critical Root -/

/-- Characteristic step-ratio threshold constant $\overline{\rho} = 4.7476114$. -/
noncomputable def rhoBar : ℝ :=
  (47476114 : ℝ) / 10000000

/-- Definitional unfolding of `rhoBar`. -/
theorem rhoBar_def : rhoBar = (47476114 : ℝ) / 10000000 := by
  rfl

/-- Modified splitting parameter
$\theta(\alpha) = \frac{1}{2-\alpha} + \frac{2^{1-\alpha}\alpha^2 + \alpha - 2\alpha^2}
{2(2-\alpha)(1 + \overline{\rho})}$. -/
noncomputable def splittingTheta (α : ℝ) : ℝ :=
  1 / (2 - α) + (2 ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2) / (2 * (2 - α) * (1 + rhoBar))

/-- Definitional unfolding of `splittingTheta`. -/
theorem splittingTheta_def (α : ℝ) :
    splittingTheta α =
      1 / (2 - α) + (2 ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2) / (2 * (2 - α) * (1 + rhoBar)) := by
  rfl

/-- Modified convolution kernel $\widetilde{c}_m^{(n)} = \widetilde{c}_{n-k}^{(n)}$ (`m = n - k`
for `0 ≤ m < n`), defined piecewise from `kernelC`, `kernelD`, and `splittingTheta`. -/
noncomputable def kernelCTilde (M : TemporalMesh N T) (α : ℝ) (n m : ℕ) : ℝ :=
  if m < n then
    let k := n - m
    if n = 1 then
      (1 - splittingTheta α) * kernelC M α 1 0
    else if k = 1 then
      kernelC M α n (n - 1) - kernelD M α n (n - 1) / (1 + M.ratio 2)
    else if k = n then
      (1 - splittingTheta α) * kernelC M α n 0 +
        kernelD M α n 1 / (M.ratio n * (1 + M.ratio n))
    else
      kernelC M α n (n - k) + kernelD M α n (n - k + 1) / (M.ratio k * (1 + M.ratio k)) -
        kernelD M α n (n - k) / (1 + M.ratio (k + 1))
  else 0

/-- Definitional unfolding of `kernelCTilde`. -/
theorem kernelCTilde_def (M : TemporalMesh N T) (α : ℝ) (n m : ℕ) :
    kernelCTilde M α n m =
      if m < n then
        let k := n - m
        if n = 1 then
          (1 - splittingTheta α) * kernelC M α 1 0
        else if k = 1 then
          kernelC M α n (n - 1) - kernelD M α n (n - 1) / (1 + M.ratio 2)
        else if k = n then
          (1 - splittingTheta α) * kernelC M α n 0 +
            kernelD M α n 1 / (M.ratio n * (1 + M.ratio n))
        else
          kernelC M α n (n - k) + kernelD M α n (n - k + 1) / (M.ratio k * (1 + M.ratio k)) -
            kernelD M α n (n - k) / (1 + M.ratio (k + 1))
      else 0 := by
  rfl

/-- Auxiliary discrete gradient convolution kernel $J_0^{(n)} := 2\widetilde{c}_0^{(n)}$ and
$J_m^{(n)} := \widetilde{c}_m^{(n)}$ for $1 \le m \le n - 1$. -/
noncomputable def auxKernelJ (M : TemporalMesh N T) (α : ℝ) (n m : ℕ) : ℝ :=
  if m = 0 then 2 * kernelCTilde M α n 0 else kernelCTilde M α n m

/-- Definitional unfolding of `auxKernelJ`. -/
theorem auxKernelJ_def (M : TemporalMesh N T) (α : ℝ) (n m : ℕ) :
    auxKernelJ M α n m = if m = 0 then 2 * kernelCTilde M α n 0 else kernelCTilde M α n m := by
  rfl

@[simp, grind =]
theorem auxKernelJ_zero (M : TemporalMesh N T) (α : ℝ) (n : ℕ) :
    auxKernelJ M α n 0 = 2 * kernelCTilde M α n 0 := by
  rfl

@[simp]
theorem auxKernelJ_of_pos (M : TemporalMesh N T) (α : ℝ) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    auxKernelJ M α n m = kernelCTilde M α n m := by
  have hm0 : m ≠ 0 := by omega
  simp [auxKernelJ, hm0]

/-- Auxiliary root function
$q_2(\rho, \alpha) = \frac{1+\rho}{\alpha} + \rho - \rho^{2 - \alpha/2}
+ 2^{-\alpha}\alpha + \frac{1}{2} - \alpha$. -/
noncomputable def stepRatioAuxQ2 (ρ α : ℝ) : ℝ :=
  (1 + ρ) / α + ρ - ρ ^ (2 - α / 2) + 2 ^ (-α) * α + 1 / 2 - α

/-- Definitional unfolding of `stepRatioAuxQ2`. -/
theorem stepRatioAuxQ2_def (ρ α : ℝ) :
    stepRatioAuxQ2 ρ α = (1 + ρ) / α + ρ - ρ ^ (2 - α / 2) + 2 ^ (-α) * α + 1 / 2 - α := by
  rfl

/-- Critical upper step-ratio bound $\rho^*(\alpha)$, defined canonically as
$\inf \{\rho > 1 \mid q_2(\rho, \alpha) \le 0\}$. -/
noncomputable def stepRatioStar (α : ℝ) : ℝ :=
  sInf {ρ : ℝ | 1 < ρ ∧ stepRatioAuxQ2 ρ α ≤ 0}

/-- Definitional unfolding of `stepRatioStar`. -/
theorem stepRatioStar_def (α : ℝ) :
    stepRatioStar α = sInf {ρ : ℝ | 1 < ρ ∧ stepRatioAuxQ2 ρ α ≤ 0} := by
  rfl

/-- Two-variable step-ratio dissipation factor
$q(z, y, \alpha) := 2\theta(\alpha)(2-\alpha) + \frac{2\alpha z - \alpha z^{2 - \alpha/2}}{1+z}
- \frac{\alpha y^{2 - \alpha/2}}{1+y}$. -/
noncomputable def stepRatioQ (z y α : ℝ) : ℝ :=
  2 * splittingTheta α * (2 - α) +
    (2 * α * z - α * z ^ (2 - α / 2)) / (1 + z) -
    (α * y ^ (2 - α / 2)) / (1 + y)

/-- Definitional unfolding of `stepRatioQ`. -/
theorem stepRatioQ_def (z y α : ℝ) :
    stepRatioQ z y α =
      2 * splittingTheta α * (2 - α) +
        (2 * α * z - α * z ^ (2 - α / 2)) / (1 + z) -
        (α * y ^ (2 - α / 2)) / (1 + y) := by
  rfl

/-- Auxiliary sensitivity function $q_3(\rho, \alpha)$ governing the implicit derivative
$\mathrm{d}\rho^*(\alpha)/\mathrm{d}\alpha$. -/
noncomputable def stepRatioAuxQ3 (ρ α : ℝ) : ℝ :=
  α * Real.log ρ -
    2 * (1 + ρ - 2 ^ (-α) * α ^ 2 + 2 ^ (-α) * α ^ 3 * Real.log 2 + α ^ 2) /
      (1 + ρ + α * ρ + 2 ^ (-α) * α ^ 2 + α / 2 - α ^ 2)

/-- Definitional unfolding of `stepRatioAuxQ3`. -/
theorem stepRatioAuxQ3_def (ρ α : ℝ) :
    stepRatioAuxQ3 ρ α =
      α * Real.log ρ -
        2 * (1 + ρ - 2 ^ (-α) * α ^ 2 + 2 ^ (-α) * α ^ 3 * Real.log 2 + α ^ 2) /
          (1 + ρ + α * ρ + 2 ^ (-α) * α ^ 2 + α / 2 - α ^ 2) := by
  rfl

/-! ### 5. Discrete Gradient Quadratic Functionals -/

/-- Quadratic history functional $Y[\vec{\phi}_n]$ (`a n m` represents $\mathbf{a}_m^{(n)}$ for
$0 \le m \le n - 1$). -/
def gradQuadY (a : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else
    (∑ j ∈ Finset.Icc 1 (n - 1),
        (a n (n - j - 1) - a n (n - j)) * (∑ l ∈ Finset.Icc (j + 1) n, φ l) ^ 2) +
      a n (n - 1) * (∑ l ∈ Finset.Icc 1 n, φ l) ^ 2

/-- Definitional unfolding of `gradQuadY`. -/
theorem gradQuadY_def (a : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) (n : ℕ) :
    gradQuadY a φ n =
      if n = 0 then 0
      else
        (∑ j ∈ Finset.Icc 1 (n - 1),
            (a n (n - j - 1) - a n (n - j)) * (∑ l ∈ Finset.Icc (j + 1) n, φ l) ^ 2) +
          a n (n - 1) * (∑ l ∈ Finset.Icc 1 n, φ l) ^ 2 := by
  rfl

@[simp, grind =]
theorem gradQuadY_zero (a : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) : gradQuadY a φ 0 = 0 := by
  rfl

/-- Residual dissipation quadratic functional $Y_R[\vec{\phi}_n]$ (`n ≥ 2`). -/
def gradQuadYR (a : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < 2 then 0
  else
    (∑ j ∈ Finset.Icc 1 (n - 2),
        (a (n - 1) (n - j - 2) - a (n - 1) (n - j - 1) - a n (n - j - 1) + a n (n - j)) *
          (∑ l ∈ Finset.Icc (j + 1) (n - 1), φ l) ^ 2) +
      (a (n - 1) (n - 2) - a n (n - 1)) * (∑ l ∈ Finset.Icc 1 (n - 1), φ l) ^ 2

/-- Definitional unfolding of `gradQuadYR`. -/
theorem gradQuadYR_def (a : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) (n : ℕ) :
    gradQuadYR a φ n =
      if n < 2 then 0
      else
        (∑ j ∈ Finset.Icc 1 (n - 2),
            (a (n - 1) (n - j - 2) - a (n - 1) (n - j - 1) - a n (n - j - 1) + a n (n - j)) *
              (∑ l ∈ Finset.Icc (j + 1) (n - 1), φ l) ^ 2) +
          (a (n - 1) (n - 2) - a n (n - 1)) * (∑ l ∈ Finset.Icc 1 (n - 1), φ l) ^ 2 := by
  rfl

/-- Scalar discrete gradient energy functional $\mathcal{G}[\nabla_\tau w^n]$ (`n ≥ 1`). -/
noncomputable def discreteGradFunctionalG (M : TemporalMesh N T) (α : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    ℝ :=
  (α * M.ratio (n + 1) ^ (2 - α / 2) * (backDiff w n) ^ 2) /
      (2 * (1 + M.ratio (n + 1)) * M.step n ^ α * Real.Gamma (3 - α)) +
    (1 / 2 : ℝ) *
      (∑ j ∈ Finset.Icc 1 (n - 1),
        (auxKernelJ M α n (n - j - 1) - auxKernelJ M α n (n - j)) * (w n - w j) ^ 2) +
    (1 / 2 : ℝ) * auxKernelJ M α n (n - 1) * (w n - w 0) ^ 2

/-- Definitional unfolding of `discreteGradFunctionalG`. -/
theorem discreteGradFunctionalG_def (M : TemporalMesh N T) (α : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    discreteGradFunctionalG M α w n =
      (α * M.ratio (n + 1) ^ (2 - α / 2) * (backDiff w n) ^ 2) /
          (2 * (1 + M.ratio (n + 1)) * M.step n ^ α * Real.Gamma (3 - α)) +
        (1 / 2 : ℝ) *
          (∑ j ∈ Finset.Icc 1 (n - 1),
            (auxKernelJ M α n (n - j - 1) - auxKernelJ M α n (n - j)) * (w n - w j) ^ 2) +
        (1 / 2 : ℝ) * auxKernelJ M α n (n - 1) * (w n - w 0) ^ 2 := by
  rfl

/-! ### 6. Specialized Cubic Nonuniform Temporal Mesh -/

/-- Normalization denominator $N(N+2)(2N^2 + 4N + 3)$ of the cubic nonuniform mesh, equal to
$\sum_{k=1}^N (2k + 1)^3$. -/
def cubicMeshDenom (N : ℕ) : ℕ :=
  N * (N + 2) * (2 * N ^ 2 + 4 * N + 3)

/-- Definitional unfolding of `cubicMeshDenom`. -/
theorem cubicMeshDenom_def (N : ℕ) :
    cubicMeshDenom N = N * (N + 2) * (2 * N ^ 2 + 4 * N + 3) := by
  rfl

/-- Exact polynomial identity $\sum_{k=1}^n (2k + 1)^3 = n(n + 2)(2n^2 + 4n + 3)$. -/
theorem sum_two_mul_add_one_cube (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (2 * k + 1) ^ 3) = cubicMeshDenom n := by
  induction n with
  | zero => simp [cubicMeshDenom]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    simp only [cubicMeshDenom]
    ring

/-- Step size $\tau_k = \frac{(2k + 1)^3}{N(N+2)(2N^2 + 4N + 3)} T$ ($k \ge 1$) of the specialized
cubic nonuniform mesh. -/
noncomputable def cubicMeshStep (N : ℕ) (T : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((2 * (k : ℝ) + 1) ^ 3 / (cubicMeshDenom N : ℝ)) * T

/-- Definitional unfolding of `cubicMeshStep`. -/
theorem cubicMeshStep_def (N : ℕ) (T : ℝ) (k : ℕ) :
    cubicMeshStep N T k =
      if k = 0 then 0 else ((2 * (k : ℝ) + 1) ^ 3 / (cubicMeshDenom N : ℝ)) * T := by
  rfl

/-- Cumulative nodes $t_n = \sum_{k=1}^n \tau_k = \frac{n(n+2)(2n^2+4n+3)}{N(N+2)(2N^2+4N+3)} T$
of the specialized cubic nonuniform mesh. -/
noncomputable def cubicMeshNode (N : ℕ) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, cubicMeshStep N T k

/-- Definitional unfolding of `cubicMeshNode`. -/
theorem cubicMeshNode_def (N : ℕ) (T : ℝ) (n : ℕ) :
    cubicMeshNode N T n = ∑ k ∈ Finset.Icc 1 n, cubicMeshStep N T k := by
  rfl

/-- The specialized cubic nonuniform mesh packaged as a `TemporalMesh N T` for any $N \ge 1$ and
$T > 0$. -/
noncomputable def cubicTemporalMesh {N : ℕ} {T : ℝ} (hN : 0 < N) (hT : 0 < T) :
    TemporalMesh N T where
  t := cubicMeshNode N T
  pos_N := hN
  t_zero := by simp [cubicMeshNode]
  t_end := by
    have hden_pos : (0 : ℝ) < (cubicMeshDenom N : ℝ) := by
      exact_mod_cast (show 0 < N * (N + 2) * (2 * N ^ 2 + 4 * N + 3) by positivity)
    have hsum : (∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ) + 1) ^ 3) = (cubicMeshDenom N : ℝ) := by
      exact_mod_cast sum_two_mul_add_one_cube N
    calc
      cubicMeshNode N T N
          = ∑ k ∈ Finset.Icc 1 N, ((2 * (k : ℝ) + 1) ^ 3 / (cubicMeshDenom N : ℝ)) * T := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk0 : k ≠ 0 := by
              have hk1 := (Finset.mem_Icc.mp hk).1
              omega
            simp [cubicMeshStep, hk0]
      _ = (∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ) + 1) ^ 3) * (T / (cubicMeshDenom N : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = T := by
            rw [hsum]
            field_simp [hden_pos.ne']
  strictMono_t := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hden_pos : (0 : ℝ) < (cubicMeshDenom N : ℝ) := by
      exact_mod_cast (show 0 < N * (N + 2) * (2 * N ^ 2 + 4 * N + 3) by positivity)
    have hstep_pos : 0 < cubicMeshStep N T (n + 1) := by
      simp only [cubicMeshStep, Nat.succ_ne_zero, ↓reduceIte]
      positivity
    simp only [cubicMeshNode, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    linarith

@[simp]
theorem cubicTemporalMesh_step {N : ℕ} {T : ℝ} (hN : 0 < N) (hT : 0 < T) (k : ℕ) :
    (cubicTemporalMesh hN hT).step k = cubicMeshStep N T k := by
  by_cases hk : k = 0
  · subst hk; rfl
  · have hk1 : 1 ≤ k := by omega
    rw [TemporalMesh.step_of_one_le _ hk1]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [cubicTemporalMesh, cubicMeshNode, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

end Kernels

end Papers.arxiv_2508_17178
