module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Azimi-Mousolou, Davoud Mirzaei,
   "Numerical solution of quantum Landau-Lifshitz-Gilbert equation", arXiv:2506.19594 (v1),
   https://arxiv.org/abs/2506.19594v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2506_19594.QLLGEquation
public import Papers.arxiv_2506_19594.SpinModel
public import Papers.arxiv_2506_19594.StandardForm
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Explicit Runge–Kutta Methods for the Quantum Landau–Lifshitz–Gilbert Equation

This module formalizes Section 4 (together with the standard-method failure analysis illustrated
in Section 6) of Vahid Azimi-Mousolou and Davoud Mirzaei, *"Numerical solution of quantum
Landau-Lifshitz-Gilbert equation"* (`arXiv:2506.19594v1`).

Starting from the canonical standard-form q-LLG vector field `qllgVectorField` defined in
`Papers.arxiv_2506_19594.StandardForm` and the general `ButcherTableau` infrastructure from
`PaperLib.NumericalAnalysis.TimeIntegration`, we formalize:
1. The matrix-valued explicit Euler method, general explicit one-step
   time integrators $\rho_{k+1} = \rho_k + h \psi(\rho_k; h)$, and $s$-stage explicit Runge–Kutta
   (RK) methods (`Eq. (4.1)`), together with the specialization to
   `forwardEulerTableau` and the classical 4-stage order-4 tableau `classicalRK4Tableau` (aliased
   to `_root_.classicRK4Tableau`).
2. **Theorem 4.1 (Hermiticity preservation)**: every stage and iterate of an explicit RK scheme
   for the standard-form q-LLG equation preserves Hermiticity under a Hermitian Hamiltonian $H$.
3. **Theorem 4.2 (Trace preservation)**: every stage and iterate of an explicit RK scheme for the
   standard-form q-LLG equation preserves $\mathrm{Tr}(\rho_k) = \mathrm{Tr}(\rho_0)$.
4. **Failure of higher-power trace conservation and positive semidefiniteness**
   (`main_doc.tex:304–308, 420`): for any non-stationary Hermitian state and any nonzero time step
   $h \neq 0$, explicit Euler strictly increases the purity $\mathrm{Re}\,\mathrm{Tr}(\rho_1^2)$.
   Furthermore, for any pure rank-1 density matrix $\rho_0$ ($\mathrm{Tr}(\rho_0^2) = 1$) with
   $f(\rho_0) \neq 0$ and every $h \neq 0$, the explicit Euler step violates
   $\mathrm{Tr}(\rho_1^m) = \mathrm{Tr}(\rho_0^m)$ for every $m \ge 2$, fails to be positive
   semidefinite (`¬PosSemidef`, `¬IsDensityMatrix`), and acquires a strictly negative eigenvalue.
   These failures are instantiated on the Section 6 two-spin benchmark system
   (`twoSpinBenchmarkHamiltonian`, `afDensityMatrix 2 1`) for all $h \neq 0$ and at $h = 0.02$.

## Main declarations

* `Papers.arxiv_2506_19594.eulerStep`, `Papers.arxiv_2506_19594.eulerTrajectory`,
  `Papers.arxiv_2506_19594.qllgEulerStep`, `Papers.arxiv_2506_19594.qllgEulerTrajectory`,
  `Papers.arxiv_2506_19594.explicitOneStep`: explicit Euler and one-step integrators.
* `Papers.arxiv_2506_19594.explicitRKStage`, `Papers.arxiv_2506_19594.explicitRKStep`,
  `Papers.arxiv_2506_19594.explicitRKTrajectory`,
  `Papers.arxiv_2506_19594.classicalRK4Tableau`: explicit $s$-stage RK stages, step map,
  trajectory, and canonical RK4 tableau.
* `Papers.arxiv_2506_19594.isHermitian_explicitRKStage`,
  `Papers.arxiv_2506_19594.isHermitian_explicitRKStep`,
  `Papers.arxiv_2506_19594.isHermitian_explicitRKTrajectory`: Theorem 4.1 (Hermiticity).
* `Papers.arxiv_2506_19594.trace_explicitRKStage`,
  `Papers.arxiv_2506_19594.trace_explicitRKStep`,
  `Papers.arxiv_2506_19594.trace_explicitRKTrajectory`: Theorem 4.2 (trace conservation).
* `Papers.arxiv_2506_19594.re_trace_pow_le_one_of_posSemidef_of_trace_eq_one`,
  `Papers.arxiv_2506_19594.trace_pow_qllgEulerStep_ne_of_trace_sq_eq_one`,
  `Papers.arxiv_2506_19594.not_posSemidef_qllgEulerStep_of_trace_sq_eq_one`,
  `Papers.arxiv_2506_19594.exists_eigenvalues₀_neg_qllgEulerStep_of_trace_sq_eq_one`:
  universal failure of higher-power trace conservation and positive semidefiniteness for pure
  states under nonzero step sizes $h \neq 0$, instantiated on the Section 6 two-spin benchmark.

## Source correspondence

* Section 4, Euler and one-step schemes (`\label{euler_method}`, `main_doc.tex:240-255`):
  `eulerStep`, `eulerTrajectory`, `qllgEulerStep`, `qllgEulerTrajectory`, `explicitOneStep`,
  `eulerStep_eq_explicitOneStep`.
* Section 4, Eq. (4.1) (`\label{rk:sstageform}`, `main_doc.tex:256-272`):
  `explicitRKStage`, `explicitRKStep`, `explicitRKTrajectory`,
  `explicitRKStep_forwardEulerTableau`, `explicitRKTrajectory_forwardEulerTableau`,
  `classicalRK4Tableau`.
* Section 4, Theorem 4.1 (`main_doc.tex:277-289`): `isHermitian_explicitRKStage`,
  `isHermitian_explicitRKStep`, `isHermitian_explicitRKTrajectory`,
  `isHermitian_qllgEulerStep`, `isHermitian_qllgEulerTrajectory`.
* Section 4, Theorem 4.2 (`main_doc.tex:291-302`): `trace_explicitRKStage`,
  `trace_explicitRKStep`, `trace_explicitRKTrajectory`, `trace_explicitRKTrajectory_eq_one`,
  `trace_qllgEulerStep`, `trace_qllgEulerTrajectory`.
* Section 4 and Section 6, failure of higher-power traces and positive semidefiniteness
  (`main_doc.tex:304-308,399-401,416-420,442`):
  `trace_sq_qllgEulerStep`, `trace_sq_eulerStep_qllgVectorField_ne`,
  `re_trace_sq_lt_eulerStep_qllgVectorField`,
  `re_trace_pow_le_one_of_posSemidef_of_trace_eq_one`,
  `trace_pow_qllgEulerStep_ne_of_trace_sq_eq_one`,
  `not_posSemidef_qllgEulerStep_of_trace_sq_eq_one`,
  `exists_eigenvalues₀_neg_qllgEulerStep_of_trace_sq_eq_one`,
  `qllgVectorField_twoSpinBenchmark_ne_zero`, `not_posSemidef_qllgEulerStep_twoSpinBenchmark`,
  `twoSpinBenchmark_h_two_div_hundred_failure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19594

open scoped ComplexOrder Matrix

/-! ### Explicit Euler, General One-Step, and $s$-Stage Runge–Kutta Methods -/

section ExplicitRungeKutta

variable {N : Type*}

/-- One step of the explicit Euler method $\rho_{k+1} = \rho_k + h f(\rho_k)$ for a matrix-valued
vector field $f : M_N(\mathbb{C}) \to M_N(\mathbb{C})$ with time step $h \in \mathbb{R}$. -/
def eulerStep (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ : Matrix N N ℂ) : Matrix N N ℂ :=
  ρ + (h : ℂ) • f ρ

/-- Definitional expansion of `eulerStep`. -/
theorem eulerStep_def (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ : Matrix N N ℂ) :
    eulerStep f h ρ = ρ + (h : ℂ) • f ρ := by
  rfl

/-- Entrywise evaluation of `eulerStep`. -/
@[simp, grind =]
theorem eulerStep_apply (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ : Matrix N N ℂ)
    (i j : N) :
    eulerStep f h ρ i j = ρ i j + (h : ℂ) * f ρ i j := by
  rfl

/-- The discrete trajectory $\rho_k$ ($k \in \mathbb{N}$) generated by iterating the explicit Euler
step from an initial matrix $\rho_0$. -/
def eulerTrajectory (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ₀ : Matrix N N ℂ) :
    ℕ → Matrix N N ℂ
  | 0 => ρ₀
  | k + 1 => eulerStep f h (eulerTrajectory f h ρ₀ k)

/-- At step $0$, `eulerTrajectory` equals the initial matrix $\rho_0$. -/
@[simp, grind =]
theorem eulerTrajectory_zero (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ₀ : Matrix N N ℂ) :
    eulerTrajectory f h ρ₀ 0 = ρ₀ := by
  rfl

/-- Recurrence relation for `eulerTrajectory` at step $k + 1$. -/
@[simp, grind =]
theorem eulerTrajectory_succ (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ₀ : Matrix N N ℂ)
    (k : ℕ) :
    eulerTrajectory f h ρ₀ (k + 1) = eulerStep f h (eulerTrajectory f h ρ₀ k) := by
  rfl

/-- One step of the explicit Euler method specialized to the standard-form quantum
Landau–Lifshitz–Gilbert vector field $f(\rho) = V X V^*$. -/
noncomputable def qllgEulerStep [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ : Matrix N N ℂ) : Matrix N N ℂ :=
  eulerStep (qllgVectorField H hbar κ) h ρ

/-- Definitional expansion of `qllgEulerStep`. -/
theorem qllgEulerStep_def [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ : Matrix N N ℂ) :
    qllgEulerStep H hbar κ h ρ = eulerStep (qllgVectorField H hbar κ) h ρ := by
  rfl

/-- Entrywise evaluation of `qllgEulerStep`. -/
@[simp, grind =]
theorem qllgEulerStep_apply [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ : Matrix N N ℂ) (i j : N) :
    qllgEulerStep H hbar κ h ρ i j =
      ρ i j + (h : ℂ) * qllgVectorField H hbar κ ρ i j := by
  rfl

/-- The discrete explicit Euler trajectory $\rho_k$ for the standard-form quantum
Landau–Lifshitz–Gilbert equation starting from $\rho_0$. -/
noncomputable def qllgEulerTrajectory [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ₀ : Matrix N N ℂ) : ℕ → Matrix N N ℂ :=
  eulerTrajectory (qllgVectorField H hbar κ) h ρ₀

/-- Definitional expansion of `qllgEulerTrajectory`. -/
theorem qllgEulerTrajectory_def [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ₀ : Matrix N N ℂ) :
    qllgEulerTrajectory H hbar κ h ρ₀ =
      eulerTrajectory (qllgVectorField H hbar κ) h ρ₀ := by
  rfl

/-- At step $0$, `qllgEulerTrajectory` equals the initial matrix $\rho_0$. -/
@[simp, grind =]
theorem qllgEulerTrajectory_zero [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ₀ : Matrix N N ℂ) :
    qllgEulerTrajectory H hbar κ h ρ₀ 0 = ρ₀ := by
  rfl

/-- Recurrence relation for `qllgEulerTrajectory` at step $k + 1$. -/
@[simp, grind =]
theorem qllgEulerTrajectory_succ [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ₀ : Matrix N N ℂ) (k : ℕ) :
    qllgEulerTrajectory H hbar κ h ρ₀ (k + 1) =
      qllgEulerStep H hbar κ h (qllgEulerTrajectory H hbar κ h ρ₀ k) := by
  rfl

/-- General explicit one-step matrix integration method
$\rho_{k+1} = \rho_k + h \psi(\rho_k; h)$ with increment function
$\psi : M_N(\mathbb{C}) \to \mathbb{R} \to M_N(\mathbb{C})$. -/
def explicitOneStep (ψ : Matrix N N ℂ → ℝ → Matrix N N ℂ) (h : ℝ) (ρ : Matrix N N ℂ) :
    Matrix N N ℂ :=
  ρ + (h : ℂ) • ψ ρ h

/-- Definitional expansion of `explicitOneStep`. -/
theorem explicitOneStep_def (ψ : Matrix N N ℂ → ℝ → Matrix N N ℂ) (h : ℝ) (ρ : Matrix N N ℂ) :
    explicitOneStep ψ h ρ = ρ + (h : ℂ) • ψ ρ h := by
  rfl

/-- Entrywise evaluation of `explicitOneStep`. -/
@[simp, grind =]
theorem explicitOneStep_apply (ψ : Matrix N N ℂ → ℝ → Matrix N N ℂ) (h : ℝ) (ρ : Matrix N N ℂ)
    (i j : N) :
    explicitOneStep ψ h ρ i j = ρ i j + (h : ℂ) * ψ ρ h i j := by
  rfl

/-- The explicit Euler step is the special case of `explicitOneStep` with step-independent
increment $\psi(\rho; h) = f(\rho)$. -/
theorem eulerStep_eq_explicitOneStep (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ)
    (ρ : Matrix N N ℂ) :
    eulerStep f h ρ = explicitOneStep (fun ρ _ ↦ f ρ) h ρ := by
  rfl

/-- The stage matrices $z_1, \ldots, z_s$ (indexed by $i \in \mathrm{Fin}\,s$) of an explicit
$s$-stage Runge–Kutta scheme (`Eq. (4.1)`) with Butcher tableau $T$,
vector field $f$, step size $h$, and base state $\rho_k$:
$$z_i = \rho_k + h \sum_{j < i} a_{i,j} f(z_j).$$ -/
def explicitRKStage {s : ℕ} (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ)
    (h : ℝ) (ρ : Matrix N N ℂ) (i : Fin s) : Matrix N N ℂ :=
  ρ + (h : ℂ) • ∑ j : Fin s,
    if _hji : j < i then (T.matrix i j : ℂ) • f (explicitRKStage T f h ρ j) else 0
termination_by i.val

/-- Recursive unfolding equation for `explicitRKStage`. -/
theorem explicitRKStage_def {s : ℕ} (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ)
    (h : ℝ) (ρ : Matrix N N ℂ) (i : Fin s) :
    explicitRKStage T f h ρ i =
      ρ + (h : ℂ) • ∑ j : Fin s,
        if j < i then (T.matrix i j : ℂ) • f (explicitRKStage T f h ρ j) else 0 := by
  rw [explicitRKStage]
  rfl

/-- Entrywise evaluation of `explicitRKStage`. -/
theorem explicitRKStage_apply {s : ℕ} (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ)
    (h : ℝ) (ρ : Matrix N N ℂ) (i : Fin s) (a b : N) :
    explicitRKStage T f h ρ i a b =
      ρ a b + (h : ℂ) * (∑ j : Fin s,
        if j < i then (T.matrix i j : ℂ) • f (explicitRKStage T f h ρ j) else 0) a b := by
  rw [explicitRKStage_def]
  rfl

/-- The first stage $z_1$ (at index $0 \in \mathrm{Fin}\,s$) of any explicit Runge–Kutta scheme
equals the current iterate $\rho_k$. -/
@[simp]
theorem explicitRKStage_zero {s : ℕ} [NeZero s] (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ : Matrix N N ℂ) :
    explicitRKStage T f h ρ 0 = ρ := by
  rw [explicitRKStage_def]
  have hsum : (∑ j : Fin s,
      if j < (0 : Fin s) then (T.matrix 0 j : ℂ) • f (explicitRKStage T f h ρ j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : ¬ j < (0 : Fin s) := not_lt_of_ge (Fin.zero_le j)
    simp [hj]
  rw [hsum, smul_zero, add_zero]

/-- When the Butcher tableau $T$ is explicit ($a_{i,j} = 0$ for $i \le j$), the strictly
lower-triangular sum in `explicitRKStage` equals the full sum over all stages
$j \in \mathrm{Fin}\,s$. -/
theorem explicitRKStage_eq_sum_of_isExplicit {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ : Matrix N N ℂ)
    (i : Fin s) :
    explicitRKStage T f h ρ i =
      ρ + (h : ℂ) • ∑ j : Fin s, (T.matrix i j : ℂ) • f (explicitRKStage T f h ρ j) := by
  rw [explicitRKStage_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j < i
  · simp [hji]
  · have hij : i ≤ j := le_of_not_gt hji
    simp [hji, ButcherTableau.isExplicit_iff.mp hT i j hij]

/-- For an explicit Butcher tableau $T$, the recursive stage family `explicitRKStage T f h ρ`
solves the general Runge–Kutta stage fixed-point equation `T.IsStageSolution f h ρ`. -/
theorem isStageSolution_explicitRKStage {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ : Matrix N N ℂ) :
    T.IsStageSolution f h ρ (explicitRKStage T f h ρ) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  intro i
  rw [explicitRKStage_eq_sum_of_isExplicit hT f h ρ i]
  simp only [Complex.coe_smul]

/-- One step of the explicit $s$-stage Runge–Kutta scheme with Butcher tableau $T$:
$$\rho_{k+1} = \rho_k + h \sum_{j=1}^s b_j f(z_j).$$ -/
def explicitRKStep {s : ℕ} (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ)
    (h : ℝ) (ρ : Matrix N N ℂ) : Matrix N N ℂ :=
  ρ + (h : ℂ) • ∑ j : Fin s, (T.weights j : ℂ) • f (explicitRKStage T f h ρ j)

/-- Definitional expansion of `explicitRKStep`. -/
theorem explicitRKStep_def {s : ℕ} (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ)
    (h : ℝ) (ρ : Matrix N N ℂ) :
    explicitRKStep T f h ρ =
      ρ + (h : ℂ) • ∑ j : Fin s, (T.weights j : ℂ) • f (explicitRKStage T f h ρ j) := by
  rfl

/-- Entrywise evaluation of `explicitRKStep`. -/
@[simp, grind =]
theorem explicitRKStep_apply {s : ℕ} (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ)
    (h : ℝ) (ρ : Matrix N N ℂ) (a b : N) :
    explicitRKStep T f h ρ a b =
      ρ a b +
        (h : ℂ) * (∑ j : Fin s, (T.weights j : ℂ) • f (explicitRKStage T f h ρ j)) a b := by
  rfl

/-- `explicitRKStep` coincides with the general Runge–Kutta readout map `T.stageOut` evaluated on
`explicitRKStage`. -/
theorem explicitRKStep_eq_stageOut {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ : Matrix N N ℂ) :
    explicitRKStep T f h ρ = T.stageOut f h ρ (explicitRKStage T f h ρ) := by
  simp only [explicitRKStep_def, ButcherTableau.stageOut_apply, Complex.coe_smul]

/-- The discrete trajectory $\rho_k$ ($k \in \mathbb{N}$) generated by an explicit $s$-stage
Runge–Kutta scheme starting from $\rho_0$. -/
def explicitRKTrajectory {s : ℕ} (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ)
    (h : ℝ) (ρ₀ : Matrix N N ℂ) : ℕ → Matrix N N ℂ
  | 0 => ρ₀
  | k + 1 => explicitRKStep T f h (explicitRKTrajectory T f h ρ₀ k)

/-- At step $0$, `explicitRKTrajectory` equals the initial matrix $\rho_0$. -/
@[simp, grind =]
theorem explicitRKTrajectory_zero {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ₀ : Matrix N N ℂ) :
    explicitRKTrajectory T f h ρ₀ 0 = ρ₀ := by
  rfl

/-- Recurrence relation for `explicitRKTrajectory` at step $k + 1$. -/
@[simp, grind =]
theorem explicitRKTrajectory_succ {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (h : ℝ) (ρ₀ : Matrix N N ℂ) (k : ℕ) :
    explicitRKTrajectory T f h ρ₀ (k + 1) =
      explicitRKStep T f h (explicitRKTrajectory T f h ρ₀ k) := by
  rfl

/-- For the 1-stage forward Euler Butcher tableau `forwardEulerTableau`, the explicit RK step
reduces to `eulerStep`. -/
@[simp]
theorem explicitRKStep_forwardEulerTableau (f : Matrix N N ℂ → Matrix N N ℂ)
    (h : ℝ) (ρ : Matrix N N ℂ) :
    explicitRKStep forwardEulerTableau f h ρ = eulerStep f h ρ := by
  rw [explicitRKStep_def, eulerStep_def, Fin.sum_univ_one, forwardEulerTableau_weights_apply,
    Complex.ofReal_one, one_smul, explicitRKStage_zero]

/-- For the 1-stage forward Euler Butcher tableau `forwardEulerTableau`, the explicit RK
trajectory reduces to `eulerTrajectory`. -/
@[simp]
theorem explicitRKTrajectory_forwardEulerTableau (f : Matrix N N ℂ → Matrix N N ℂ)
    (h : ℝ) (ρ₀ : Matrix N N ℂ) (k : ℕ) :
    explicitRKTrajectory forwardEulerTableau f h ρ₀ k = eulerTrajectory f h ρ₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [explicitRKTrajectory_succ, eulerTrajectory_succ, ih, explicitRKStep_forwardEulerTableau]

/-- The classical 4-stage, 4th-order explicit Runge–Kutta (RK4) Butcher tableau, reused from
`PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree`. -/
noncomputable abbrev classicalRK4Tableau : ButcherTableau 4 := _root_.classicRK4Tableau

/-- The classical 4-stage RK4 Butcher tableau is explicit ($a_{i,j} = 0$ for $i \le j$). -/
theorem classicalRK4Tableau_isExplicit : classicalRK4Tableau.IsExplicit :=
  _root_.classicRK4Tableau_isExplicit

/-- The classical 4-stage RK4 Butcher tableau is node-consistent ($c_i = \sum_j a_{i,j}$). -/
theorem classicalRK4Tableau_isNodeConsistent : classicalRK4Tableau.IsNodeConsistent :=
  _root_.classicRK4Tableau_isNodeConsistent

/-- The classical 4-stage RK4 Butcher tableau has Butcher-tree order $4$. -/
theorem classicalRK4Tableau_isOrder_four : classicalRK4Tableau.IsOrder 4 :=
  _root_.classicRK4Tableau_isOrder_four

/-- The classical 4-stage RK4 Butcher tableau satisfies the order-1 consistency condition
$\sum_{j=1}^4 b_j = 1$. -/
theorem classicalRK4Tableau_isOrderOne : classicalRK4Tableau.IsOrderOne :=
  (ButcherTableau.isOrder_one_iff_isOrderOne classicalRK4Tableau).mp
    (classicalRK4Tableau_isOrder_four.mono (by decide))

/-- The classical 4-stage RK4 Butcher tableau satisfies the order-2 consistency conditions. -/
theorem classicalRK4Tableau_isOrderTwo : classicalRK4Tableau.IsOrderTwo :=
  (ButcherTableau.isOrder_two_iff_isOrderTwo classicalRK4Tableau_isNodeConsistent).mp
    (classicalRK4Tableau_isOrder_four.mono (by decide))

/-- The classical 4-stage RK4 Butcher tableau satisfies the order-3 consistency conditions. -/
theorem classicalRK4Tableau_isOrderThree : classicalRK4Tableau.IsOrderThree :=
  (ButcherTableau.isOrder_three_iff_isOrderThree classicalRK4Tableau_isNodeConsistent).mp
    (classicalRK4Tableau_isOrder_four.mono (by decide))

end ExplicitRungeKutta

/-! ### Theorems 4.1 & 4.2: Preservation of Hermiticity and Trace by Explicit RK Schemes -/

section ExplicitRKPreservation

variable {N : Type*}

private theorem isHermitian_ofReal_smul_mat (c : ℝ) {A : Matrix N N ℂ}
    (hA : A.IsHermitian) : ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.eq]

private theorem isHermitian_sum_mat {ι : Type*} (s : Finset ι) (g : ι → Matrix N N ℂ)
    (hg : ∀ a ∈ s, (g a).IsHermitian) : (∑ a ∈ s, g a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha ↦ (hg a ha).eq

/-- If a vector field $f : M_N(\mathbb{C}) \to M_N(\mathbb{C})$ maps Hermitian matrices to
Hermitian matrices, then every stage $z_i$ of an explicit Runge–Kutta scheme starting from a
Hermitian matrix $\rho$ is Hermitian. -/
theorem isHermitian_explicitRKStage_of_mapsTo {s : ℕ} (T : ButcherTableau s)
    {f : Matrix N N ℂ → Matrix N N ℂ} (hf : ∀ A : Matrix N N ℂ, A.IsHermitian → (f A).IsHermitian)
    (h : ℝ) {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) (i : Fin s) :
    (explicitRKStage T f h ρ i).IsHermitian := by
  induction i using WellFounded.induction (measure (fun j : Fin s ↦ j.val)).wf with
  | h i ih =>
    rw [explicitRKStage_def]
    refine hρ.add (isHermitian_ofReal_smul_mat h (isHermitian_sum_mat Finset.univ _ ?_))
    intro j _
    split_ifs with hji
    · exact isHermitian_ofReal_smul_mat (T.matrix i j) (hf _ (ih j hji))
    · exact Matrix.isHermitian_zero

/-- If a vector field $f : M_N(\mathbb{C}) \to M_N(\mathbb{C})$ maps Hermitian matrices to
Hermitian matrices, then the explicit Runge–Kutta step $\rho_{k+1}$ starting from a Hermitian
matrix $\rho$ is Hermitian. -/
theorem isHermitian_explicitRKStep_of_mapsTo {s : ℕ} (T : ButcherTableau s)
    {f : Matrix N N ℂ → Matrix N N ℂ} (hf : ∀ A : Matrix N N ℂ, A.IsHermitian → (f A).IsHermitian)
    (h : ℝ) {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) :
    (explicitRKStep T f h ρ).IsHermitian := by
  rw [explicitRKStep_def]
  refine hρ.add (isHermitian_ofReal_smul_mat h (isHermitian_sum_mat Finset.univ _ ?_))
  intro j _
  exact isHermitian_ofReal_smul_mat (T.weights j)
    (hf _ (isHermitian_explicitRKStage_of_mapsTo T hf h hρ j))

variable [Fintype N] [DecidableEq N]

/-- When the Hamiltonian $H$ and current state $\rho$ are Hermitian, every stage $z_i$ of the
explicit Runge–Kutta scheme for the standard-form q-LLG equation is Hermitian. -/
theorem isHermitian_explicitRKStage {s : ℕ} (T : ButcherTableau s)
    {H : Matrix N N ℂ} (hH : H.IsHermitian) (hbar κ h : ℝ)
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) (i : Fin s) :
    (explicitRKStage T (qllgVectorField H hbar κ) h ρ i).IsHermitian :=
  isHermitian_explicitRKStage_of_mapsTo T
    (fun A _ ↦ isHermitian_qllgVectorField hH hbar κ A) h hρ i

/-- When the Hamiltonian $H$ and current state $\rho$ are Hermitian, a single explicit Runge–Kutta
step for the standard-form q-LLG equation preserves Hermiticity. -/
theorem isHermitian_explicitRKStep {s : ℕ} (T : ButcherTableau s)
    {H : Matrix N N ℂ} (hH : H.IsHermitian) (hbar κ h : ℝ)
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) :
    (explicitRKStep T (qllgVectorField H hbar κ) h ρ).IsHermitian :=
  isHermitian_explicitRKStep_of_mapsTo T
    (fun A _ ↦ isHermitian_qllgVectorField hH hbar κ A) h hρ

/-- **Theorem 4.1 (Hermiticity preservation for explicit Runge–Kutta schemes)**: if the Hamiltonian
$H$ and initial state $\rho_0$ are Hermitian, then the explicit Runge–Kutta iterate $\rho_k$ for the
standard-form q-LLG equation is Hermitian for every $k \in \mathbb{N}$. -/
theorem isHermitian_explicitRKTrajectory {s : ℕ} (T : ButcherTableau s)
    {H : Matrix N N ℂ} (hH : H.IsHermitian) (hbar κ h : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsHermitian) (k : ℕ) :
    (explicitRKTrajectory T (qllgVectorField H hbar κ) h ρ₀ k).IsHermitian := by
  induction k with
  | zero => exact hρ₀
  | succ k ih =>
    rw [explicitRKTrajectory_succ]
    exact isHermitian_explicitRKStep T hH hbar κ h ih

/-- The explicit Euler step for the q-LLG equation preserves Hermiticity. -/
theorem isHermitian_qllgEulerStep {H : Matrix N N ℂ} (hH : H.IsHermitian)
    (hbar κ h : ℝ) {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) :
    (qllgEulerStep H hbar κ h ρ).IsHermitian := by
  rw [qllgEulerStep_def, ← explicitRKStep_forwardEulerTableau]
  exact isHermitian_explicitRKStep forwardEulerTableau hH hbar κ h hρ

/-- The explicit Euler trajectory for the q-LLG equation preserves Hermiticity at every step
$k \in \mathbb{N}$. -/
theorem isHermitian_qllgEulerTrajectory {H : Matrix N N ℂ} (hH : H.IsHermitian)
    (hbar κ h : ℝ) {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsHermitian) (k : ℕ) :
    (qllgEulerTrajectory H hbar κ h ρ₀ k).IsHermitian := by
  rw [qllgEulerTrajectory_def, ← explicitRKTrajectory_forwardEulerTableau]
  exact isHermitian_explicitRKTrajectory forwardEulerTableau hH hbar κ h hρ₀ k

/-- Every stage $z_i$ of an explicit Runge–Kutta scheme for the standard-form q-LLG equation has
the same trace as the current iterate $\rho$: $\mathrm{Tr}(z_i) = \mathrm{Tr}(\rho)$. -/
@[simp]
theorem trace_explicitRKStage {s : ℕ} (T : ButcherTableau s)
    (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ : Matrix N N ℂ) (i : Fin s) :
    (explicitRKStage T (qllgVectorField H hbar κ) h ρ i).trace = ρ.trace := by
  rw [explicitRKStage_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum]
  have hsum : (∑ j : Fin s,
      (if j < i then (T.matrix i j : ℂ) •
        qllgVectorField H hbar κ (explicitRKStage T (qllgVectorField H hbar κ) h ρ j)
      else 0).trace) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, smul_zero, add_zero]

/-- A single explicit Runge–Kutta step for the standard-form q-LLG equation preserves the trace:
$\mathrm{Tr}(\rho_{k+1}) = \mathrm{Tr}(\rho_k)$. -/
@[simp]
theorem trace_explicitRKStep {s : ℕ} (T : ButcherTableau s)
    (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ : Matrix N N ℂ) :
    (explicitRKStep T (qllgVectorField H hbar κ) h ρ).trace = ρ.trace := by
  rw [explicitRKStep_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum]
  simp

/-- **Theorem 4.2 (Trace preservation for explicit Runge–Kutta schemes)**: for every time step
$k \in \mathbb{N}$, the explicit Runge–Kutta iterate $\rho_k$ for the standard-form q-LLG equation
satisfies $\mathrm{Tr}(\rho_k) = \mathrm{Tr}(\rho_0)$. -/
@[simp]
theorem trace_explicitRKTrajectory {s : ℕ} (T : ButcherTableau s)
    (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ₀ : Matrix N N ℂ) (k : ℕ) :
    (explicitRKTrajectory T (qllgVectorField H hbar κ) h ρ₀ k).trace = ρ₀.trace := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [explicitRKTrajectory_succ, trace_explicitRKStep, ih]

/-- If the initial matrix $\rho_0$ has unit trace $\mathrm{Tr}(\rho_0) = 1$, then every explicit
Runge–Kutta iterate $\rho_k$ for the q-LLG equation has unit trace $\mathrm{Tr}(\rho_k) = 1$. -/
theorem trace_explicitRKTrajectory_eq_one {s : ℕ} (T : ButcherTableau s)
    (H : Matrix N N ℂ) (hbar κ h : ℝ) {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.trace = 1) (k : ℕ) :
    (explicitRKTrajectory T (qllgVectorField H hbar κ) h ρ₀ k).trace = 1 := by
  rw [trace_explicitRKTrajectory, hρ₀]

/-- The explicit Euler step for the q-LLG equation preserves the trace. -/
@[simp]
theorem trace_qllgEulerStep (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ : Matrix N N ℂ) :
    (qllgEulerStep H hbar κ h ρ).trace = ρ.trace := by
  rw [qllgEulerStep_def, ← explicitRKStep_forwardEulerTableau, trace_explicitRKStep]

/-- The explicit Euler trajectory for the q-LLG equation preserves the trace at every step
$k \in \mathbb{N}$. -/
@[simp]
theorem trace_qllgEulerTrajectory (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ₀ : Matrix N N ℂ) (k : ℕ) :
    (qllgEulerTrajectory H hbar κ h ρ₀ k).trace = ρ₀.trace := by
  rw [qllgEulerTrajectory_def, ← explicitRKTrajectory_forwardEulerTableau,
    trace_explicitRKTrajectory]

end ExplicitRKPreservation

/-! ### Failure of Higher-Power Trace Conservation and Positive Semidefiniteness -/

section HigherPowerAndPositivityFailure

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Exact second-power trace (purity) expansion for one explicit Euler step
$\rho_1 = \rho_0 + h f(\rho_0)$ of the q-LLG equation: because
$\mathrm{Tr}(\rho_0 f(\rho_0)) = \mathrm{Tr}(f(\rho_0) \rho_0) = 0$, the cross terms vanish and
$$\mathrm{Tr}(\rho_1^2) = \mathrm{Tr}(\rho_0^2) + h^2 \mathrm{Tr}(f(\rho_0)^2).$$ -/
theorem trace_sq_qllgEulerStep (H : Matrix N N ℂ) (hbar κ h : ℝ) (ρ₀ : Matrix N N ℂ) :
    ((eulerStep (qllgVectorField H hbar κ) h ρ₀) ^ 2).trace =
      (ρ₀ ^ 2).trace + ((h : ℂ) ^ 2) * ((qllgVectorField H hbar κ ρ₀) ^ 2).trace := by
  let f₀ := qllgVectorField H hbar κ ρ₀
  have h_expand : (ρ₀ + (h : ℂ) • f₀) ^ 2 =
      ρ₀ ^ 2 + (h : ℂ) • (ρ₀ * f₀ + f₀ * ρ₀) + ((h : ℂ) ^ 2) • (f₀ ^ 2) := by
    simp only [sq, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    abel
  rw [eulerStep_def, h_expand, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  simp [f₀]

/-- For any Hermitian matrix $A \in M_N(\mathbb{C})$, the trace of its square equals the sum of
the squared moduli of its entries: $\mathrm{Tr}(A^2) = \sum_{i,j} |A_{ij}|^2$. -/
theorem trace_sq_of_isHermitian {A : Matrix N N ℂ} (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ i : N, ∑ j : N, (Complex.normSq (A i j) : ℂ) := by
  simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : A j i = star (A i j) := by
    rw [← Matrix.conjTranspose_apply, hA.eq]
  rw [hji, RCLike.star_def, Complex.mul_conj]

/-- For any Hermitian matrix $A \in M_N(\mathbb{C})$, the real part of $\mathrm{Tr}(A^2)$ equals
the Frobenius squared norm $\sum_{i,j} |A_{ij}|^2$. -/
theorem re_trace_sq_of_isHermitian {A : Matrix N N ℂ} (hA : A.IsHermitian) :
    (A ^ 2).trace.re = ∑ i : N, ∑ j : N, Complex.normSq (A i j) := by
  rw [trace_sq_of_isHermitian hA]
  simp

/-- For any Hermitian matrix $A \in M_N(\mathbb{C})$, $\mathrm{Tr}(A^2) = 0$ if and only if
$A = 0$. -/
theorem trace_sq_eq_zero_iff_of_isHermitian {A : Matrix N N ℂ} (hA : A.IsHermitian) :
    (A ^ 2).trace = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h_re : ∑ i : N, ∑ j : N, Complex.normSq (A i j) = 0 := by
    rw [← re_trace_sq_of_isHermitian hA, h, Complex.zero_re]
  have h_row : ∀ i ∈ (Finset.univ : Finset N), ∑ j : N, Complex.normSq (A i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j)).mp h_re
  ext i j
  have h_entry : Complex.normSq (A i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg (A i k)).mp
      (h_row i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp h_entry

/-- For any nonzero Hermitian matrix $A \in M_N(\mathbb{C})$, the real part of $\mathrm{Tr}(A^2)$
is strictly positive. -/
theorem re_trace_sq_pos_of_isHermitian_of_ne_zero {A : Matrix N N ℂ}
    (hA : A.IsHermitian) (hA_ne : A ≠ 0) :
    0 < (A ^ 2).trace.re := by
  have h_nonneg : 0 ≤ (A ^ 2).trace.re := by
    rw [re_trace_sq_of_isHermitian hA]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j)
  rcases h_nonneg.eq_or_lt with h_eq | h_lt
  · exfalso
    apply hA_ne
    rw [← trace_sq_eq_zero_iff_of_isHermitian hA, trace_sq_of_isHermitian hA]
    have h_sum_zero : ∑ i : N, ∑ j : N, Complex.normSq (A i j) = 0 := by
      rw [← re_trace_sq_of_isHermitian hA, ← h_eq]
    exact_mod_cast h_sum_zero
  · exact h_lt

/-- **Euler purity drift theorem**: whenever $H$ is Hermitian, the step size $h$ is nonzero, and
the q-LLG vector field $f(\rho_0)$ is nonzero, a single explicit Euler step strictly violates
conservation of the second-power trace $\mathrm{Tr}(\rho^2)$. -/
theorem trace_sq_eulerStep_qllgVectorField_ne {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ h : ℝ} {ρ₀ : Matrix N N ℂ} (hh : h ≠ 0)
    (hf : qllgVectorField H hbar κ ρ₀ ≠ 0) :
    ((eulerStep (qllgVectorField H hbar κ) h ρ₀) ^ 2).trace ≠ (ρ₀ ^ 2).trace := by
  rw [trace_sq_qllgEulerStep]
  intro h_eq
  have h_prod : ((h : ℂ) ^ 2) * ((qllgVectorField H hbar κ ρ₀) ^ 2).trace = 0 :=
    add_eq_left.mp h_eq
  have hh_c : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh)
  have h_tr_zero : ((qllgVectorField H hbar κ ρ₀) ^ 2).trace = 0 :=
    (mul_eq_zero.mp h_prod).resolve_left hh_c
  exact hf ((trace_sq_eq_zero_iff_of_isHermitian
    (isHermitian_qllgVectorField hH hbar κ ρ₀)).mp h_tr_zero)

/-- Under a Hermitian Hamiltonian $H$, nonzero step size $h \neq 0$, and non-stationary state
$f(\rho_0) \neq 0$, the explicit Euler iterate strictly increases the real part of the second-power
trace: $\mathrm{Re}\,\mathrm{Tr}(\rho_0^2) < \mathrm{Re}\,\mathrm{Tr}(\rho_1^2)$. -/
theorem re_trace_sq_lt_eulerStep_qllgVectorField {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ h : ℝ} {ρ₀ : Matrix N N ℂ} (hh : h ≠ 0)
    (hf : qllgVectorField H hbar κ ρ₀ ≠ 0) :
    (ρ₀ ^ 2).trace.re < ((eulerStep (qllgVectorField H hbar κ) h ρ₀) ^ 2).trace.re := by
  have h_re_eq : ((eulerStep (qllgVectorField H hbar κ) h ρ₀) ^ 2).trace.re =
      (ρ₀ ^ 2).trace.re + h ^ 2 * ((qllgVectorField H hbar κ ρ₀) ^ 2).trace.re := by
    rw [trace_sq_qllgEulerStep, Complex.add_re, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [h_re_eq]
  have hh_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hf_pos : 0 < ((qllgVectorField H hbar κ ρ₀) ^ 2).trace.re :=
    re_trace_sq_pos_of_isHermitian_of_ne_zero (isHermitian_qllgVectorField hH hbar κ ρ₀) hf
  linarith [mul_pos hh_pos hf_pos]

private theorem spectral_decomp_self {A : Matrix N N ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix N N ℂ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix N N ℂ)ᴴ := by
  have h_spec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h_spec
  exact h_spec

private theorem trace_pow_of_isHermitian {A : Matrix N N ℂ} (hA : A.IsHermitian) (m : ℕ) :
    (A ^ m).trace = ∑ i : N, (hA.eigenvalues i : ℂ) ^ m := by
  conv_lhs => rw [spectral_decomp_self hA]
  exact trace_pow_of_unitary_conj_diagonal hA.eigenvectorUnitary.prop hA.eigenvalues m

private theorem re_trace_pow_of_isHermitian {A : Matrix N N ℂ} (hA : A.IsHermitian) (m : ℕ) :
    ((A ^ m).trace).re = ∑ i : N, (hA.eigenvalues i) ^ m := by
  rw [trace_pow_of_isHermitian hA m]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- For every positive-semidefinite matrix $M \in M_N(\mathbb{C})$ with unit trace
$\mathrm{Tr}(M) = 1$ and every exponent $m \ge 2$, $\mathrm{Re}\,\mathrm{Tr}(M^m) \le 1$. -/
theorem re_trace_pow_le_one_of_posSemidef_of_trace_eq_one {M : Matrix N N ℂ}
    (hM : M.PosSemidef) (htr : M.trace = 1) {m : ℕ} (hm : 2 ≤ m) :
    ((M ^ m).trace).re ≤ 1 := by
  have hHerm := hM.isHermitian
  have h_sum_one : ∑ i : N, hHerm.eigenvalues i = 1 := by
    have h1 := re_trace_pow_of_isHermitian hHerm 1
    simp only [pow_one, htr, Complex.one_re] at h1
    exact h1.symm
  rw [re_trace_pow_of_isHermitian hHerm m, ← h_sum_one]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 : 0 ≤ hHerm.eigenvalues i := hM.eigenvalues_nonneg i
  have h1 : hHerm.eigenvalues i ≤ 1 := by
    rw [← h_sum_one]
    exact Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)
  simpa only [pow_one] using pow_le_pow_of_le_one h0 h1 (by omega : 1 ≤ m)

/-- **Loss of positive semidefiniteness for pure states under explicit Euler** (`main_doc.tex:420`):
for any Hermitian Hamiltonian $H$, pure rank-1 density matrix $\rho_0$ (satisfying
$\mathrm{Tr}(\rho_0^2) = 1$) with $f(\rho_0) \neq 0$, and **every** nonzero step size $h \neq 0$,
the explicit Euler iterate $\rho_1 = \rho_0 + h f(\rho_0)$ is not positive semidefinite. -/
theorem not_posSemidef_qllgEulerStep_of_trace_sq_eq_one {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ h : ℝ} {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (h_pure : (ρ₀ ^ 2).trace = 1) (hf : qllgVectorField H hbar κ ρ₀ ≠ 0) (hh : h ≠ 0) :
    ¬ (qllgEulerStep H hbar κ h ρ₀).PosSemidef := by
  intro h_psd
  have h_tr : (qllgEulerStep H hbar κ h ρ₀).trace = 1 := by
    rw [trace_qllgEulerStep, hρ₀.trace]
  have h_le : ((qllgEulerStep H hbar κ h ρ₀ ^ 2).trace).re ≤ 1 :=
    re_trace_pow_le_one_of_posSemidef_of_trace_eq_one h_psd h_tr le_rfl
  have h_lt := re_trace_sq_lt_eulerStep_qllgVectorField hH hh hf
  rw [← qllgEulerStep_def, h_pure, Complex.one_re] at h_lt
  linarith

/-- For any Hermitian Hamiltonian $H$, pure rank-1 density matrix $\rho_0$ with
$f(\rho_0) \neq 0$, and every nonzero step size $h \neq 0$, the explicit Euler iterate
$\rho_1 = \rho_0 + h f(\rho_0)$ fails to be a density matrix. -/
theorem not_isDensityMatrix_qllgEulerStep_of_trace_sq_eq_one {H : Matrix N N ℂ}
    (hH : H.IsHermitian) {hbar κ h : ℝ} {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (h_pure : (ρ₀ ^ 2).trace = 1) (hf : qllgVectorField H hbar κ ρ₀ ≠ 0) (hh : h ≠ 0) :
    ¬ (qllgEulerStep H hbar κ h ρ₀).IsDensityMatrix :=
  fun h_dm ↦ not_posSemidef_qllgEulerStep_of_trace_sq_eq_one hH hρ₀ h_pure hf hh h_dm.posSemidef

/-- **Existence of a strictly negative eigenvalue under explicit Euler** (`main_doc.tex:420`):
for any Hermitian Hamiltonian $H$, pure rank-1 density matrix $\rho_0$ with $f(\rho_0) \neq 0$, and
every nonzero step size $h \neq 0$, the Hermitian explicit Euler iterate $\rho_1$ has at least one
strictly negative sorted eigenvalue. -/
theorem exists_eigenvalues₀_neg_qllgEulerStep_of_trace_sq_eq_one {H : Matrix N N ℂ}
    (hH : H.IsHermitian) {hbar κ h : ℝ} {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (h_pure : (ρ₀ ^ 2).trace = 1) (hf : qllgVectorField H hbar κ ρ₀ ≠ 0) (hh : h ≠ 0) :
    ∃ k : Fin (Fintype.card N),
      (isHermitian_qllgEulerStep hH hbar κ h hρ₀.isHermitian).eigenvalues₀ k < 0 := by
  let hρ₁ := isHermitian_qllgEulerStep hH hbar κ h hρ₀.isHermitian
  by_contra h_all
  push Not at h_all
  apply not_posSemidef_qllgEulerStep_of_trace_sq_eq_one hH hρ₀ h_pure hf hh
  rw [hρ₁.posSemidef_iff_eigenvalues_nonneg]
  intro j
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card N))
  have hj := h_all (e.symm j)
  rw [← hρ₁.eigenvalues_apply_equivOfCardEq (e.symm j), Equiv.apply_symm_apply] at hj
  exact hj

private theorem exists_unique_eigenvalue_one_of_isDensityMatrix_of_trace_sq_eq_one
    {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsDensityMatrix) (h_pure : (ρ₀ ^ 2).trace = 1) :
    ∃ i₀ : N,
      hρ₀.isHermitian.eigenvalues i₀ = 1 ∧
        ∀ j : N, j ≠ i₀ → hρ₀.isHermitian.eigenvalues j = 0 := by
  have hHerm := hρ₀.isHermitian
  have h_sum_one : ∑ i : N, hHerm.eigenvalues i = 1 := by
    have h1 := re_trace_pow_of_isHermitian hHerm 1
    simp only [pow_one, hρ₀.trace, Complex.one_re] at h1
    exact h1.symm
  have h_sum_sq : ∑ i : N, (hHerm.eigenvalues i) ^ 2 = 1 := by
    have h2 := re_trace_pow_of_isHermitian hHerm 2
    simp only [h_pure, Complex.one_re] at h2
    exact h2.symm
  have h_le_one : ∀ i : N, hHerm.eigenvalues i ≤ 1 := fun i ↦ by
    rw [← h_sum_one]
    exact Finset.single_le_sum (fun j _ ↦ hρ₀.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
  have h_diff_zero :
      ∑ i : N, hHerm.eigenvalues i * (1 - hHerm.eigenvalues i) = 0 := by
    have h_split :
        ∑ i : N, hHerm.eigenvalues i * (1 - hHerm.eigenvalues i) =
          (∑ i : N, hHerm.eigenvalues i) - ∑ i : N, (hHerm.eigenvalues i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h_split, h_sum_one, h_sum_sq, sub_self]
  have h_term_zero :
      ∀ i ∈ (Finset.univ : Finset N), hHerm.eigenvalues i * (1 - hHerm.eigenvalues i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hρ₀.posSemidef.eigenvalues_nonneg i) (sub_nonneg.mpr (h_le_one i))).mp
      h_diff_zero
  have h_exists : ∃ i₀ : N, hHerm.eigenvalues i₀ ≠ 0 := by
    by_contra h_all_zero
    push Not at h_all_zero
    simp only [h_all_zero, Finset.sum_const_zero] at h_sum_one
    exact zero_ne_one h_sum_one
  obtain ⟨i₀, hi₀_ne⟩ := h_exists
  have hi₀_eq : hHerm.eigenvalues i₀ = 1 := by
    rcases mul_eq_zero.mp (h_term_zero i₀ (Finset.mem_univ i₀)) with h0 | h1
    · exact False.elim (hi₀_ne h0)
    · linarith
  refine ⟨i₀, hi₀_eq, fun j hj ↦ ?_⟩
  have h_erase : ∑ k ∈ Finset.univ.erase i₀, hHerm.eigenvalues k = 0 := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset N) hHerm.eigenvalues
      (Finset.mem_univ i₀)
    rw [h_sum_one, hi₀_eq] at hadd
    linarith
  have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    hρ₀.posSemidef.eigenvalues_nonneg k).mp h_erase j hj_mem

/-- Every pure density matrix ($\mathrm{Tr}(\rho_0^2) = 1$) is idempotent: $\rho_0^2 = \rho_0$. -/
theorem sq_eq_self_of_isDensityMatrix_of_trace_sq_eq_one {ρ₀ : Matrix N N ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (h_pure : (ρ₀ ^ 2).trace = 1) :
    ρ₀ ^ 2 = ρ₀ := by
  obtain ⟨i₀, hi₀, hj_zero⟩ :=
    exists_unique_eigenvalue_one_of_isDensityMatrix_of_trace_sq_eq_one hρ₀ h_pure
  let V : Matrix N N ℂ := (hρ₀.isHermitian.eigenvectorUnitary : Matrix N N ℂ)
  have hV : V ∈ Matrix.unitaryGroup N ℂ := hρ₀.isHermitian.eigenvectorUnitary.prop
  have hV_star_mul : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  let d : N → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hd_eq : hρ₀.isHermitian.eigenvalues = d := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [d, hi₀]
    · simp [d, hi, hj_zero i hi]
  have h_decomp : ρ₀ = V * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Vᴴ := by
    have hs := spectral_decomp_self hρ₀.isHermitian
    simpa [V, hd_eq] using hs
  have h_diag_sq :
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * Matrix.diagonal (fun i ↦ (d i : ℂ)) =
        Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : i = i₀ <;> simp [d, hi]
  calc ρ₀ ^ 2 = ρ₀ * ρ₀ := sq ρ₀
    _ = (V * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Vᴴ) *
          (V * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Vᴴ) := by rw [h_decomp]
    _ = V * (Matrix.diagonal (fun i ↦ (d i : ℂ)) * (Vᴴ * V) *
          Matrix.diagonal (fun i ↦ (d i : ℂ))) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Vᴴ := by
        rw [hV_star_mul, mul_one, h_diag_sq]
    _ = ρ₀ := h_decomp.symm

/-- For every pure density matrix ($\mathrm{Tr}(\rho_0^2) = 1$) and every $m \ge 1$,
$\rho_0^m = \rho_0$. -/
theorem pow_eq_self_of_isDensityMatrix_of_trace_sq_eq_one {ρ₀ : Matrix N N ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (h_pure : (ρ₀ ^ 2).trace = 1) {m : ℕ} (hm : 1 ≤ m) :
    ρ₀ ^ m = ρ₀ := by
  have hsq : ρ₀ * ρ₀ = ρ₀ := by
    simpa [sq] using sq_eq_self_of_isDensityMatrix_of_trace_sq_eq_one hρ₀ h_pure
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih (by omega), hsq]

/-- For every pure density matrix ($\mathrm{Tr}(\rho_0^2) = 1$) and every $m \ge 1$,
$\mathrm{Tr}(\rho_0^m) = 1$. -/
theorem trace_pow_eq_one_of_isDensityMatrix_of_trace_sq_eq_one {ρ₀ : Matrix N N ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (h_pure : (ρ₀ ^ 2).trace = 1) {m : ℕ} (hm : 1 ≤ m) :
    (ρ₀ ^ m).trace = 1 := by
  rw [pow_eq_self_of_isDensityMatrix_of_trace_sq_eq_one hρ₀ h_pure hm, hρ₀.trace]

private theorem pow_cubic_recurrence_of_rank_one_block {R : Matrix N N ℂ} (hR : R.IsHermitian)
    (i₀ : N) (hR_diag : R i₀ i₀ = 1) (hR_off : ∀ i j : N, i ≠ i₀ → j ≠ i₀ → R i j = 0) :
    R ^ 3 =
      R ^ 2 + ((∑ k ∈ Finset.univ.erase i₀, Complex.normSq (R k i₀) : ℝ) : ℂ) • R := by
  let c : ℝ := ∑ k ∈ Finset.univ.erase i₀, Complex.normSq (R k i₀)
  have hR_conj : ∀ k : N, R i₀ k = star (R k i₀) := fun k ↦ by
    rw [← Matrix.conjTranspose_apply, hR.eq]
  have hc_sum : ∑ k ∈ Finset.univ.erase i₀, R i₀ k * R k i₀ = (c : ℂ) := by
    simp only [c, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hR_conj k, mul_comm, RCLike.star_def, Complex.mul_conj]
  have hR2_diag : (R ^ 2) i₀ i₀ = 1 + (c : ℂ) := by
    rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hR_diag, one_mul,
      hc_sum]
  have hR2_row : ∀ j : N, j ≠ i₀ → (R ^ 2) i₀ j = R i₀ j := fun j hj ↦ by
    rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hR_diag, one_mul]
    have h0 : ∑ k ∈ Finset.univ.erase i₀, R i₀ k * R k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hR_off k j (Finset.mem_erase.mp hk).1 hj, mul_zero]
    rw [h0, add_zero]
  have hR2_col : ∀ i : N, i ≠ i₀ → (R ^ 2) i i₀ = R i i₀ := fun i hi ↦ by
    rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hR_diag, mul_one]
    have h0 : ∑ k ∈ Finset.univ.erase i₀, R i k * R k i₀ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hR_off i k hi (Finset.mem_erase.mp hk).1, zero_mul]
    rw [h0, add_zero]
  have hR2_off : ∀ i j : N, i ≠ i₀ → j ≠ i₀ → (R ^ 2) i j = R i i₀ * R i₀ j := fun i j hi hj ↦ by
    rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : ∑ k ∈ Finset.univ.erase i₀, R i k * R k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hR_off i k hi (Finset.mem_erase.mp hk).1, zero_mul]
    rw [h0, add_zero]
  have h_cube : (R ^ 2 - R) * R = (c : ℂ) • R := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    by_cases hi : i = i₀
    · rw [hi, Matrix.sub_apply, hR2_diag, hR_diag, add_sub_cancel_left]
      have h0 : ∑ k ∈ Finset.univ.erase i₀, (R ^ 2 - R) i₀ k * R k j = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Matrix.sub_apply, hR2_row k (Finset.mem_erase.mp hk).1, sub_self, zero_mul]
      rw [h0, add_zero]
    · rw [Matrix.sub_apply, hR2_col i hi, sub_self, zero_mul, zero_add]
      have h_eq :
          ∑ k ∈ Finset.univ.erase i₀, (R ^ 2 - R) i k * R k j =
            R i i₀ * ∑ k ∈ Finset.univ.erase i₀, R i₀ k * R k j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_ne := (Finset.mem_erase.mp hk).1
        rw [Matrix.sub_apply, hR2_off i k hi hk_ne, hR_off i k hi hk_ne, sub_zero, mul_assoc]
      rw [h_eq]
      by_cases hj : j = i₀
      · rw [hj, hc_sum, mul_comm]
      · have h0 : ∑ k ∈ Finset.univ.erase i₀, R i₀ k * R k j = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [hR_off k j (Finset.mem_erase.mp hk).1 hj, mul_zero]
        rw [h0, mul_zero, hR_off i j hi hj, mul_zero]
  calc R ^ 3 = R ^ 2 * R := by rw [pow_succ]
    _ = (R ^ 2 - R) * R + R * R := by rw [sub_mul, sub_add_cancel]
    _ = (c : ℂ) • R + R ^ 2 := by rw [h_cube, ← sq]
    _ = R ^ 2 + (c : ℂ) • R := add_comm _ _

private theorem seq_strictMono_of_fib_pos {t : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ht0 : t 0 = 1) (ht1 : 1 < t 1) (hrec : ∀ m : ℕ, t (m + 2) = t (m + 1) + c * t m) :
    ∀ m : ℕ, 0 < t m ∧ t m < t (m + 1) := by
  intro m
  induction m with
  | zero =>
    have h0 : 0 < t 0 := by rw [ht0]; exact zero_lt_one
    have hlt : t 0 < t 1 := by rw [ht0]; exact ht1
    exact ⟨h0, hlt⟩
  | succ m ih =>
    have h_pos : 0 < t (m + 1) := ih.1.trans ih.2
    have h_step : t (m + 1) < t (m + 2) := by
      rw [hrec m]
      linarith [mul_pos hc ih.1]
    exact ⟨h_pos, h_step⟩

/-- **Failure of higher-power trace conservation for all exponents $m \ge 2$ (`main_doc.tex:304`)**:
for any Hermitian Hamiltonian $H$, pure rank-1 density matrix $\rho_0$ ($\mathrm{Tr}(\rho_0^2) = 1$)
with $f(\rho_0) \neq 0$, and **every** nonzero step size $h \neq 0$, the real part of
$\mathrm{Tr}(\rho_1^m)$ strictly exceeds $1 = \mathrm{Tr}(\rho_0^m)$ for all $m \ge 2$. -/
theorem one_lt_re_trace_pow_qllgEulerStep_of_trace_sq_eq_one {H : Matrix N N ℂ}
    (hH : H.IsHermitian) {hbar κ h : ℝ} {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (h_pure : (ρ₀ ^ 2).trace = 1) (hf : qllgVectorField H hbar κ ρ₀ ≠ 0) (hh : h ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) :
    1 < ((qllgEulerStep H hbar κ h ρ₀ ^ m).trace).re := by
  obtain ⟨i₀, hi₀, hj_zero⟩ :=
    exists_unique_eigenvalue_one_of_isDensityMatrix_of_trace_sq_eq_one hρ₀ h_pure
  let V : Matrix N N ℂ := (hρ₀.isHermitian.eigenvectorUnitary : Matrix N N ℂ)
  have hV : V ∈ Matrix.unitaryGroup N ℂ := hρ₀.isHermitian.eigenvectorUnitary.prop
  have hV_star_mul : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hV_mul_star : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  let d : N → ℝ := fun i ↦ if i = i₀ then 1 else 0
  let D₀ : Matrix N N ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hd_eq : hρ₀.isHermitian.eigenvalues = d := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [d, hi₀]
    · simp [d, hi, hj_zero i hi]
  have h_decomp : ρ₀ = V * D₀ * Vᴴ := by
    have hs := spectral_decomp_self hρ₀.isHermitian
    simpa [V, D₀, hd_eq] using hs
  have hD₀_sq : D₀ * D₀ = D₀ := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : i = i₀ <;> simp [d, hi]
  have hD₀_diag : D₀ i₀ i₀ = 1 := by simp [D₀, d]
  have hD₀_off : ∀ i j : N, i ≠ i₀ → j ≠ i₀ → D₀ i j = 0 := fun i j _ hj ↦ by
    by_cases hij : i = j
    · rw [hij]
      simp [D₀, d, hj]
    · simp [D₀, hij]
  let f := qllgVectorField H hbar κ ρ₀
  let F : Matrix N N ℂ := Vᴴ * f * V
  have hf_rate := isQLLGRate_qllgVectorField H hbar κ hρ₀.isHermitian
  rw [isQLLGRate_iff] at hf_rate
  have hf_herm : f.IsHermitian := isHermitian_qllgVectorField hH hbar κ ρ₀
  have hF_herm : F.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp [F]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hf_herm.eq, Matrix.mul_assoc]
  have h_conj_comm : ∀ A : Matrix N N ℂ,
      D₀ * (Vᴴ * ⁅ρ₀, A⁆ * V) * D₀ = 0 ∧
        (1 - D₀) * (Vᴴ * ⁅ρ₀, A⁆ * V) * (1 - D₀) = 0 := by
    intro A
    have h_conj_lie : Vᴴ * ⁅ρ₀, A⁆ * V = D₀ * (Vᴴ * A * V) - (Vᴴ * A * V) * D₀ := by
      change Vᴴ * (ρ₀ * A - A * ρ₀) * V = _
      rw [Matrix.mul_sub, Matrix.sub_mul, h_decomp]
      have h1 : Vᴴ * (V * D₀ * Vᴴ * A) * V = D₀ * (Vᴴ * A * V) := by
        calc Vᴴ * (V * D₀ * Vᴴ * A) * V
          _ = (Vᴴ * V) * D₀ * (Vᴴ * A * V) := by simp only [Matrix.mul_assoc]
          _ = D₀ * (Vᴴ * A * V) := by rw [hV_star_mul, one_mul]
      have h2 : Vᴴ * (A * (V * D₀ * Vᴴ)) * V = (Vᴴ * A * V) * D₀ := by
        calc Vᴴ * (A * (V * D₀ * Vᴴ)) * V
          _ = (Vᴴ * A * V) * D₀ * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = (Vᴴ * A * V) * D₀ := by rw [hV_star_mul, mul_one]
      rw [h1, h2]
    have hD₀_orth : (1 - D₀) * D₀ = 0 ∧ D₀ * (1 - D₀) = 0 := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hD₀_sq, sub_self]
      exact ⟨rfl, rfl⟩
    rw [h_conj_lie]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hD₀_sq]
      rw [← Matrix.mul_assoc D₀ D₀ _, hD₀_sq, sub_self]
    · have hL : (1 - D₀) * (D₀ * (Vᴴ * A * V) - Vᴴ * A * V * D₀) =
          -((1 - D₀) * (Vᴴ * A * V) * D₀) := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, hD₀_orth.1, Matrix.zero_mul, zero_sub,
          ← Matrix.mul_assoc]
      calc (1 - D₀) * (D₀ * (Vᴴ * A * V) - Vᴴ * A * V * D₀) * (1 - D₀)
        _ = -((1 - D₀) * (Vᴴ * A * V) * D₀) * (1 - D₀) := by rw [hL]
        _ = -((1 - D₀) * (Vᴴ * A * V) * (D₀ * (1 - D₀))) := by
            rw [neg_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hD₀_orth.2, Matrix.mul_zero, neg_zero]
  have hF_eq :
      F = (Complex.I / (hbar : ℂ)) • (Vᴴ * ⁅ρ₀, H⁆ * V) +
        (Complex.I * (κ : ℂ)) • (Vᴴ * ⁅ρ₀, f⁆ * V) := by
    calc F = Vᴴ * ((Complex.I / (hbar : ℂ)) • ⁅ρ₀, H⁆ +
              (Complex.I * (κ : ℂ)) • ⁅ρ₀, f⁆) * V :=
            congrArg (fun M ↦ Vᴴ * M * V) hf_rate
      _ = (Complex.I / (hbar : ℂ)) • (Vᴴ * ⁅ρ₀, H⁆ * V) +
            (Complex.I * (κ : ℂ)) • (Vᴴ * ⁅ρ₀, f⁆ * V) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hF_diag : F i₀ i₀ = 0 := by
    have h0 : D₀ * F * D₀ = 0 := by
      rw [hF_eq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        (h_conj_comm H).1, (h_conj_comm f).1, smul_zero, add_zero]
    have h_entry := congrFun (congrFun h0 i₀) i₀
    simpa [D₀, d] using h_entry
  have hF_off : ∀ i j : N, i ≠ i₀ → j ≠ i₀ → F i j = 0 := fun i j hi hj ↦ by
    have h0 : (1 - D₀) * F * (1 - D₀) = 0 := by
      rw [hF_eq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        (h_conj_comm H).2, (h_conj_comm f).2, smul_zero, add_zero]
    have h1D : 1 - D₀ = Matrix.diagonal (fun k : N ↦ (1 : ℂ) - (d k : ℂ)) := by
      ext a b
      by_cases hab : a = b <;> simp [D₀, hab]
    have h_entry := congrFun (congrFun h0 i) j
    rw [h1D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply] at h_entry
    simpa [d, hi, hj] using h_entry
  let R : Matrix N N ℂ := D₀ + (h : ℂ) • F
  have hR_herm : R.IsHermitian :=
    (isHermitian_of_unitary_decomp (V := (1 : Matrix N N ℂ)) (lam := d)
      (by simp [D₀])).add (isHermitian_ofReal_smul_mat h hF_herm)
  have hR_diag : R i₀ i₀ = 1 := by simp [R, hD₀_diag, hF_diag]
  have hR_off : ∀ i j : N, i ≠ i₀ → j ≠ i₀ → R i j = 0 := fun i j hi hj ↦ by
    simp [R, hD₀_off i j hi hj, hF_off i j hi hj]
  have hR_conj_step : qllgEulerStep H hbar κ h ρ₀ = V * R * Vᴴ := by
    rw [qllgEulerStep_def, eulerStep_def]
    calc ρ₀ + (h : ℂ) • f
      _ = V * D₀ * Vᴴ + (h : ℂ) • (1 * f * 1) := by rw [h_decomp, one_mul, mul_one]
      _ = V * D₀ * Vᴴ + (h : ℂ) • ((V * Vᴴ) * f * (V * Vᴴ)) := by rw [hV_mul_star]
      _ = V * (D₀ + (h : ℂ) • F) * Vᴴ := by
          simp only [F, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul]
  let c : ℝ := ∑ k ∈ Finset.univ.erase i₀, Complex.normSq (R k i₀)
  have hc_pos : 0 < c := by
    have h_nonneg : 0 ≤ c :=
      Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg (R k i₀)
    rcases h_nonneg.eq_or_lt with hc0 | hc_lt
    · exfalso
      have h_col_zero : ∀ k ∈ Finset.univ.erase i₀, Complex.normSq (R k i₀) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg (R k i₀)).mp hc0.symm
      have hF_zero : F = 0 := by
        ext i j
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · rw [hi, hj]; exact hF_diag
        · rw [hi]
          have h_conj : F i₀ j = star (F j i₀) := by
            rw [← Matrix.conjTranspose_apply, hF_herm.eq]
          have hR_entry : R j i₀ = (h : ℂ) * F j i₀ := by
            have hd0 : D₀ j i₀ = 0 := by simp [D₀, hj]
            simp [R, hd0]
          have hmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
          have hn := Complex.normSq_eq_zero.mp (h_col_zero j hmem)
          rw [hR_entry, mul_eq_zero] at hn
          have hFji : F j i₀ = 0 := hn.resolve_left (Complex.ofReal_ne_zero.mpr hh)
          rw [h_conj, hFji, star_zero, Matrix.zero_apply]
        · rw [hj]
          have hR_entry : R i i₀ = (h : ℂ) * F i i₀ := by
            have hd0 : D₀ i i₀ = 0 := by simp [D₀, hi]
            simp [R, hd0]
          have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          have hn := Complex.normSq_eq_zero.mp (h_col_zero i hmem)
          rw [hR_entry, mul_eq_zero] at hn
          exact hn.resolve_left (Complex.ofReal_ne_zero.mpr hh)
        · exact hF_off i j hi hj
      apply hf
      calc f = (V * Vᴴ) * f * (V * Vᴴ) := by simp [hV_mul_star]
        _ = V * F * Vᴴ := by simp only [F, Matrix.mul_assoc]
        _ = 0 := by rw [hF_zero, Matrix.mul_zero, Matrix.zero_mul]
    · exact hc_lt
  have h_pow_conj : ∀ n : ℕ, ((qllgEulerStep H hbar κ h ρ₀) ^ n).trace = (R ^ n).trace := by
    intro n
    have hp : (V * R * Vᴴ) ^ n = V * R ^ n * Vᴴ := by
      induction n with
      | zero => simp [hV_mul_star]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        calc V * R ^ n * Vᴴ * (V * R * Vᴴ)
          _ = V * (R ^ n * (Vᴴ * V) * R) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * (R ^ n * R) * Vᴴ := by rw [hV_star_mul, mul_one]
    rw [hR_conj_step, hp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_star_mul, one_mul]
  let t : ℕ → ℝ := fun n ↦ ((R ^ (n + 1)).trace).re
  have ht0 : t 0 = 1 := by
    have ht0_eq : t 0 = ((R ^ 1).trace).re := by simp [t]
    rw [ht0_eq, ← h_pow_conj 1, pow_one, trace_qllgEulerStep, hρ₀.trace, Complex.one_re]
  have ht1 : 1 < t 1 := by
    have ht1_eq : t 1 = ((R ^ 2).trace).re := rfl
    rw [ht1_eq, ← h_pow_conj 2, qllgEulerStep_def]
    have h_lt := re_trace_sq_lt_eulerStep_qllgVectorField hH hh hf
    simpa [h_pure] using h_lt
  have hR3 : R ^ 3 = R ^ 2 + (c : ℂ) • R :=
    pow_cubic_recurrence_of_rank_one_block hR_herm i₀ hR_diag hR_off
  have hrec : ∀ k : ℕ, t (k + 2) = t (k + 1) + c * t k := fun k ↦ by
    dsimp [t]
    have hpow : R ^ (k + 2 + 1) = R ^ (k + 1 + 1) + (c : ℂ) • R ^ (k + 1) := by
      calc R ^ (k + 2 + 1) = R ^ (k + 3) := by rw [show k + 2 + 1 = k + 3 by omega]
        _ = R ^ k * R ^ 3 := by rw [pow_add]
        _ = R ^ k * (R ^ 2 + (c : ℂ) • R) := by rw [hR3]
        _ = R ^ k * R ^ 2 + (c : ℂ) • (R ^ k * R) := by rw [Matrix.mul_add, Matrix.mul_smul]
        _ = R ^ (k + 1 + 1) + (c : ℂ) • R ^ (k + 1) := by
            rw [← pow_add, ← pow_succ, show k + 2 = k + 1 + 1 by omega]
    rw [hpow, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hseq := seq_strictMono_of_fib_pos hc_pos ht0 ht1 hrec
  rw [h_pow_conj m, show m = (m - 1) + 1 by omega, ← ht0]
  have hm1 : 1 ≤ m - 1 := by omega
  have hmono : ∀ n : ℕ, 1 ≤ n → t 0 < t n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · rw [ht0]; exact ht1
      · exact (ih hn_pos).trans (hseq n).2
  exact hmono (m - 1) hm1

/-- **Non-conservation of higher-power traces for pure states under explicit Euler**
(`main_doc.tex:304`): for any Hermitian Hamiltonian $H$, pure rank-1 density matrix $\rho_0$
($\mathrm{Tr}(\rho_0^2) = 1$) with $f(\rho_0) \neq 0$, every nonzero step size $h \neq 0$, and
every exponent $m \ge 2$, $\mathrm{Tr}(\rho_1^m) \neq \mathrm{Tr}(\rho_0^m)$. -/
theorem trace_pow_qllgEulerStep_ne_of_trace_sq_eq_one {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ h : ℝ} {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (h_pure : (ρ₀ ^ 2).trace = 1) (hf : qllgVectorField H hbar κ ρ₀ ≠ 0) (hh : h ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) :
    (qllgEulerStep H hbar κ h ρ₀ ^ m).trace ≠ (ρ₀ ^ m).trace := by
  intro h_eq
  have h_gt :=
    one_lt_re_trace_pow_qllgEulerStep_of_trace_sq_eq_one hH hρ₀ h_pure hf hh hm
  have h_one : (ρ₀ ^ m).trace = 1 :=
    trace_pow_eq_one_of_isDensityMatrix_of_trace_sq_eq_one hρ₀ h_pure (by omega)
  rw [h_eq, h_one, Complex.one_re] at h_gt
  exact lt_irrefl 1 h_gt

end HigherPowerAndPositivityFailure

/-! ### Section 6 Two-Spin Benchmark Instantiation -/

section TwoSpinBenchmarkFailure

/-- For a Hermitian matrix $\rho$ and $\hbar \neq 0$, the standard-form q-LLG vector field
$f(\rho)$ vanishes if and only if $\rho$ commutes with the Hamiltonian $H$. -/
theorem qllgVectorField_eq_zero_iff_lie_eq_zero {N : Type*} [Fintype N] [DecidableEq N]
    {H : Matrix N N ℂ} {hbar κ : ℝ} (hhbar : hbar ≠ 0) {ρ : Matrix N N ℂ}
    (hρ : ρ.IsHermitian) :
    qllgVectorField H hbar κ ρ = 0 ↔ ⁅ρ, H⁆ = 0 := by
  constructor
  · intro hf
    have h_rate := isQLLGRate_qllgVectorField H hbar κ hρ
    rw [hf, isQLLGRate_iff] at h_rate
    have h_lie_zero : ⁅ρ, (0 : Matrix N N ℂ)⁆ = 0 := by
      change ρ * 0 - 0 * ρ = 0
      simp
    rw [h_lie_zero, smul_zero, add_zero] at h_rate
    have h_coef : Complex.I / (hbar : ℂ) ≠ 0 :=
      div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hhbar)
    exact (smul_eq_zero.mp h_rate.symm).resolve_left h_coef
  · intro h_lie
    have h_rate : IsQLLGRate H hbar κ ρ 0 := by
      rw [isQLLGRate_iff, h_lie]
      change 0 = (Complex.I / (hbar : ℂ)) • 0 + (Complex.I * (κ : ℂ)) • (ρ * 0 - 0 * ρ)
      simp
    exact ((isQLLGRate_iff_eq_qllgVectorField hρ).mp h_rate).symm

private theorem afConfig_two_one_zero : afConfig 2 1 0 = 0 :=
  Fin.ext (by rw [afConfig_apply]; norm_num)

private theorem afConfig_two_one_one : afConfig 2 1 1 = 1 :=
  Fin.ext (by rw [afConfig_apply]; norm_num)

private theorem genSitePauliMatrix_mul_afConfig_allZeroConfig (i j : Fin 2) (v : Fin 3) :
    (genSitePauliMatrix i v * genSitePauliMatrix j v) (afConfig 2 1) (allZeroConfig 2) = 0 := by
  rw [genSitePauliMatrix_def, genSitePauliMatrix_def, genTensorProdMatrix_mul,
    genTensorProdMatrix_apply, Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases v <;>
    simp [afConfig_two_one_zero, afConfig_two_one_one, Matrix.mul_apply, Fin.sum_univ_two]

private theorem genSitePauliMatrix_cross_afConfig_allZeroConfig {i j : Fin 2} (hij : i ≠ j)
    {v w : Fin 3} (hv : v = 0 ∨ v = 1) (hw : w = 0 ∨ w = 1) :
    (genSitePauliMatrix i v * genSitePauliMatrix j w) (afConfig 2 1) (allZeroConfig 2) = 0 := by
  rw [genSitePauliMatrix_def, genSitePauliMatrix_def, genTensorProdMatrix_mul,
    genTensorProdMatrix_apply, Fin.prod_univ_two]
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [afConfig_two_one_zero, afConfig_two_one_one, Matrix.mul_apply, Fin.sum_univ_two]

private theorem genSitePauliMatrix_zero_afConfig_allZeroConfig (i : Fin 2) :
    genSitePauliMatrix i 0 (afConfig 2 1) (allZeroConfig 2) = if i = 1 then 1 else 0 := by
  rw [genSitePauliMatrix_apply, Fin.prod_univ_two]
  fin_cases i <;>
    simp [afConfig_two_one_zero, afConfig_two_one_one, Matrix.one_apply]

/-- Matrix entry of the Section 6 two-spin benchmark Hamiltonian (`main_doc.tex:399-400`) between
the antiferromagnetic configuration $\ket{\mathrm{AF}_1} = \ket{01}$ and $\ket{00}$ equals
$-\mu |B| \frac{\hbar}{2}$. -/
theorem twoSpinBenchmarkHamiltonian_afConfig_allZeroConfig (hbar J dMag mu bMag : ℝ) :
    twoSpinBenchmarkHamiltonian hbar J dMag mu bMag (afConfig 2 1) (allZeroConfig 2) =
      -(((mu * bMag * (hbar / 2) : ℝ) : ℂ)) := by
  rw [twoSpinBenchmarkHamiltonian_def, spinHamiltonian_def]
  have h_heis :
      (∑ i : Fin 2, ∑ j : Fin 2, spinDot hbar i j) (afConfig 2 1) (allZeroConfig 2) = 0 := by
    simp only [Matrix.sum_apply, genSpinDot_def, genSpinOp_def, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      genSitePauliMatrix_mul_afConfig_allZeroConfig, mul_zero, Finset.sum_const_zero]
  have h_dmi :
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ v : Fin 3,
        (twoSpinBenchmarkDMI dMag i j v : ℂ) • spinCross hbar i j v)
          (afConfig 2 1) (allZeroConfig 2) = 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Fin.sum_univ_three]
    have hd0 : twoSpinBenchmarkDMI dMag i j 0 = 0 := by simp [twoSpinBenchmarkDMI_apply]
    have hd1 : twoSpinBenchmarkDMI dMag i j 1 = 0 := by simp [twoSpinBenchmarkDMI_apply]
    rw [hd0, hd1, Complex.ofReal_zero, zero_mul, zero_mul, zero_add, zero_add]
    by_cases hij : i = j
    · subst hij
      have hd2 : twoSpinBenchmarkDMI dMag i i 2 = 0 := by
        fin_cases i <;> simp [twoSpinBenchmarkDMI_apply]
      rw [hd2, Complex.ofReal_zero, zero_mul]
    · rw [spinCross_def]
      dsimp only
      simp only [Matrix.sub_apply, genSpinOp_def, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul]
      rw [genSitePauliMatrix_cross_afConfig_allZeroConfig hij (Or.inl rfl) (Or.inr rfl),
        genSitePauliMatrix_cross_afConfig_allZeroConfig hij (Or.inr rfl) (Or.inl rfl)]
      simp
  have h_zeeman :
      (∑ i : Fin 2, ∑ v : Fin 3,
        (twoSpinBenchmarkField bMag v : ℂ) • spinOp hbar i v)
          (afConfig 2 1) (allZeroConfig 2) =
        ((bMag * (hbar / 2) : ℝ) : ℂ) := by
    have hf0 : twoSpinBenchmarkField bMag 0 = bMag := by
      rw [twoSpinBenchmarkField_apply]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hf1 : twoSpinBenchmarkField bMag 1 = 0 := by
      rw [twoSpinBenchmarkField_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have hf2 : twoSpinBenchmarkField bMag 2 = 0 := by
      rw [twoSpinBenchmarkField_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    rw [Matrix.sum_apply, Fin.sum_univ_two, Matrix.sum_apply, Matrix.sum_apply,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.smul_apply, smul_eq_mul, hf0, hf1, hf2, Complex.ofReal_zero, zero_mul,
      add_zero, genSpinOp_apply, genSitePauliMatrix_zero_afConfig_allZeroConfig]
    have h01 : (if (0 : Fin 2) = 1 then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    rw [h01, mul_zero, mul_zero, zero_add]
    simp only [↓reduceIte, mul_one, Complex.ofReal_mul]
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    h_heis, h_dmi, h_zeeman]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_sub, Complex.ofReal_mul]
  ring

/-- The pure initial state `afDensityMatrix 2 1` ($\ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1}$) fails
to commute with the Section 6 two-spin benchmark Hamiltonian whenever $\hbar \neq 0$,
$\mu \neq 0$, and $|B| \neq 0$. -/
theorem lie_afDensityMatrix_twoSpinBenchmarkHamiltonian_ne_zero {hbar J dMag mu bMag : ℝ}
    (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hb : bMag ≠ 0) :
    ⁅afDensityMatrix 2 1, twoSpinBenchmarkHamiltonian hbar J dMag mu bMag⁆ ≠ 0 := by
  intro h_zero
  have h_entry := congrFun (congrFun h_zero (afConfig 2 1)) (allZeroConfig 2)
  have h_ne : afConfig 2 1 ≠ allZeroConfig 2 := by
    intro heq
    have h1 := congrArg Fin.val (congrFun heq 1)
    rw [afConfig_apply, allZeroConfig_apply] at h1
    norm_num at h1
  have h_left :
      (afDensityMatrix 2 1 * twoSpinBenchmarkHamiltonian hbar J dMag mu bMag)
        (afConfig 2 1) (allZeroConfig 2) =
        twoSpinBenchmarkHamiltonian hbar J dMag mu bMag (afConfig 2 1) (allZeroConfig 2) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (afConfig 2 1)]
    · simp [afDensityMatrix_apply, afState_apply]
    · intro z _ hz
      simp [afDensityMatrix_apply, afState_apply, hz]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have h_right :
      (twoSpinBenchmarkHamiltonian hbar J dMag mu bMag * afDensityMatrix 2 1)
        (afConfig 2 1) (allZeroConfig 2) = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    simp [afDensityMatrix_apply, afState_apply, h_ne.symm]
  have h_lie_val :
      ⁅afDensityMatrix 2 1, twoSpinBenchmarkHamiltonian hbar J dMag mu bMag⁆
        (afConfig 2 1) (allZeroConfig 2) =
        -(((mu * bMag * (hbar / 2) : ℝ) : ℂ)) := by
    change (afDensityMatrix 2 1 * twoSpinBenchmarkHamiltonian hbar J dMag mu bMag -
      twoSpinBenchmarkHamiltonian hbar J dMag mu bMag * afDensityMatrix 2 1)
        (afConfig 2 1) (allZeroConfig 2) = _
    rw [Matrix.sub_apply, h_left, h_right, sub_zero,
      twoSpinBenchmarkHamiltonian_afConfig_allZeroConfig]
  rw [h_lie_val, Matrix.zero_apply, neg_eq_zero, Complex.ofReal_eq_zero] at h_entry
  have hprod : mu * bMag * (hbar / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hmu hb) (div_ne_zero hhbar two_ne_zero)
  exact hprod h_entry

/-- On the Section 6 two-spin benchmark system with initial state `afDensityMatrix 2 1`, the
standard-form q-LLG vector field $f(\rho_0)$ is nonzero whenever $\hbar \neq 0$, $\mu \neq 0$,
and $|B| \neq 0$. -/
theorem qllgVectorField_twoSpinBenchmark_ne_zero {hbar J dMag mu bMag κ : ℝ}
    (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hb : bMag ≠ 0) :
    qllgVectorField (twoSpinBenchmarkHamiltonian hbar J dMag mu bMag) hbar κ
      (afDensityMatrix 2 1) ≠ 0 := by
  rw [ne_eq, qllgVectorField_eq_zero_iff_lie_eq_zero hhbar (isHermitian_afDensityMatrix 2 1)]
  exact lie_afDensityMatrix_twoSpinBenchmarkHamiltonian_ne_zero hhbar hmu hb

private theorem trace_sq_afDensityMatrix_two_one :
    ((afDensityMatrix 2 1) ^ 2).trace = 1 := by
  rw [sq, afDensityMatrix_mul_self, trace_afDensityMatrix]

/-- Strict purity drift for the Section 6 two-spin benchmark under explicit Euler at every nonzero
step size $h \neq 0$. -/
theorem re_trace_sq_lt_qllgEulerStep_twoSpinBenchmark {hbar J dMag mu bMag κ h : ℝ}
    (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hb : bMag ≠ 0) (hh : h ≠ 0) :
    ((afDensityMatrix 2 1) ^ 2).trace.re <
      ((qllgEulerStep (twoSpinBenchmarkHamiltonian hbar J dMag mu bMag) hbar κ h
        (afDensityMatrix 2 1)) ^ 2).trace.re := by
  rw [qllgEulerStep_def]
  exact re_trace_sq_lt_eulerStep_qllgVectorField
    (isHermitian_twoSpinBenchmarkHamiltonian hbar J dMag mu bMag) hh
    (qllgVectorField_twoSpinBenchmark_ne_zero hhbar hmu hb)

/-- Failure of higher-power trace conservation ($\mathrm{Tr}(\rho_1^m) \neq \mathrm{Tr}(\rho_0^m)$
for every $m \ge 2$) on the Section 6 two-spin benchmark under explicit Euler at every
$h \neq 0$. -/
theorem trace_pow_qllgEulerStep_twoSpinBenchmark_ne {hbar J dMag mu bMag κ h : ℝ}
    (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hb : bMag ≠ 0) (hh : h ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    ((qllgEulerStep (twoSpinBenchmarkHamiltonian hbar J dMag mu bMag) hbar κ h
      (afDensityMatrix 2 1)) ^ m).trace ≠
      ((afDensityMatrix 2 1) ^ m).trace :=
  trace_pow_qllgEulerStep_ne_of_trace_sq_eq_one
    (isHermitian_twoSpinBenchmarkHamiltonian hbar J dMag mu bMag)
    (isDensityMatrix_afDensityMatrix 2 1) trace_sq_afDensityMatrix_two_one
    (qllgVectorField_twoSpinBenchmark_ne_zero hhbar hmu hb) hh hm

/-- Loss of positive semidefiniteness on the Section 6 two-spin benchmark under explicit Euler for
every nonzero step size $h \neq 0$ (`main_doc.tex:420`). -/
theorem not_posSemidef_qllgEulerStep_twoSpinBenchmark {hbar J dMag mu bMag κ h : ℝ}
    (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hb : bMag ≠ 0) (hh : h ≠ 0) :
    ¬ (qllgEulerStep (twoSpinBenchmarkHamiltonian hbar J dMag mu bMag) hbar κ h
      (afDensityMatrix 2 1)).PosSemidef :=
  not_posSemidef_qllgEulerStep_of_trace_sq_eq_one
    (isHermitian_twoSpinBenchmarkHamiltonian hbar J dMag mu bMag)
    (isDensityMatrix_afDensityMatrix 2 1) trace_sq_afDensityMatrix_two_one
    (qllgVectorField_twoSpinBenchmark_ne_zero hhbar hmu hb) hh

/-- Failure of the density-matrix property on the Section 6 two-spin benchmark under explicit Euler
for every nonzero step size $h \neq 0$. -/
theorem not_isDensityMatrix_qllgEulerStep_twoSpinBenchmark {hbar J dMag mu bMag κ h : ℝ}
    (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hb : bMag ≠ 0) (hh : h ≠ 0) :
    ¬ (qllgEulerStep (twoSpinBenchmarkHamiltonian hbar J dMag mu bMag) hbar κ h
      (afDensityMatrix 2 1)).IsDensityMatrix :=
  not_isDensityMatrix_qllgEulerStep_of_trace_sq_eq_one
    (isHermitian_twoSpinBenchmarkHamiltonian hbar J dMag mu bMag)
    (isDensityMatrix_afDensityMatrix 2 1) trace_sq_afDensityMatrix_two_one
    (qllgVectorField_twoSpinBenchmark_ne_zero hhbar hmu hb) hh

/-- Existence of a strictly negative eigenvalue on the Section 6 two-spin benchmark under explicit
Euler for every nonzero step size $h \neq 0$ (`main_doc.tex:420`). -/
theorem exists_eigenvalues₀_neg_qllgEulerStep_twoSpinBenchmark {hbar J dMag mu bMag κ h : ℝ}
    (hhbar : hbar ≠ 0) (hmu : mu ≠ 0) (hb : bMag ≠ 0) (hh : h ≠ 0) :
    ∃ k : Fin (Fintype.card (SpinConfig 2)),
      (isHermitian_qllgEulerStep (isHermitian_twoSpinBenchmarkHamiltonian hbar J dMag mu bMag)
        hbar κ h (isHermitian_afDensityMatrix 2 1)).eigenvalues₀ k < 0 :=
  exists_eigenvalues₀_neg_qllgEulerStep_of_trace_sq_eq_one
    (isHermitian_twoSpinBenchmarkHamiltonian hbar J dMag mu bMag)
    (isDensityMatrix_afDensityMatrix 2 1) trace_sq_afDensityMatrix_two_one
    (qllgVectorField_twoSpinBenchmark_ne_zero hhbar hmu hb) hh

/-- Concrete Section 6 instantiation at step size $h = 0.02 = 2 / 100$ (`main_doc.tex:400,442`)
with $\hbar = 0.658$, $J = 1$, $|D| = 0.4$, $\mu = -\mu_B g / \hbar$ ($\mu_B = 0.058, g = 2$),
$|B| = 1$, and $\kappa = 0.5$: explicit Euler increases purity, violates higher-power trace
conservation for all $m \ge 2$, violates positive semidefiniteness, and yields a strictly negative
eigenvalue. -/
theorem twoSpinBenchmark_h_two_div_hundred_failure :
    let hbar : ℝ := 658 / 1000
    let J : ℝ := 1
    let dMag : ℝ := 4 / 10
    let mu : ℝ := gyromagneticConst (58 / 1000) 2 hbar
    let bMag : ℝ := 1
    let κ : ℝ := 1 / 2
    let h : ℝ := 2 / 100
    let H := twoSpinBenchmarkHamiltonian hbar J dMag mu bMag
    let ρ₀ := afDensityMatrix 2 1
    let ρ₁ := qllgEulerStep H hbar κ h ρ₀
    ((ρ₀ ^ 2).trace.re < (ρ₁ ^ 2).trace.re) ∧
      (∀ m : ℕ, 2 ≤ m → (ρ₁ ^ m).trace ≠ (ρ₀ ^ m).trace) ∧
      ¬ ρ₁.PosSemidef ∧
      ¬ ρ₁.IsDensityMatrix ∧
      ∃ k : Fin (Fintype.card (SpinConfig 2)),
        (isHermitian_qllgEulerStep (isHermitian_twoSpinBenchmarkHamiltonian hbar J dMag mu bMag)
          hbar κ h (isHermitian_afDensityMatrix 2 1)).eigenvalues₀ k < 0 := by
  have hhbar : (658 / 1000 : ℝ) ≠ 0 := by norm_num
  have hmu : gyromagneticConst (58 / 1000) 2 (658 / 1000) ≠ 0 := by
    rw [gyromagneticConst_apply]
    norm_num
  have hb : (1 : ℝ) ≠ 0 := one_ne_zero
  have hh : (2 / 100 : ℝ) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact re_trace_sq_lt_qllgEulerStep_twoSpinBenchmark hhbar hmu hb hh
  · intro m hm
    exact trace_pow_qllgEulerStep_twoSpinBenchmark_ne hhbar hmu hb hh hm
  · exact not_posSemidef_qllgEulerStep_twoSpinBenchmark hhbar hmu hb hh
  · exact not_isDensityMatrix_qllgEulerStep_twoSpinBenchmark hhbar hmu hb hh
  · exact exists_eigenvalues₀_neg_qllgEulerStep_twoSpinBenchmark hhbar hmu hb hh

end TwoSpinBenchmarkFailure

end Papers.arxiv_2506_19594
