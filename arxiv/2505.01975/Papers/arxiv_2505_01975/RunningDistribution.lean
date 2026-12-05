module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmaa Eldesoukey, Mahmoud Abdelgalil,
   Tryphon T. Georgiou, "Collective steering: Tracer-informed dynamics", arXiv:2505.01975,
   https://arxiv.org/abs/2505.01975. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01975.Setting

import Mathlib.Analysis.Matrix.PosDef
import Papers.arxiv_2505_01975.WeakCompactness
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Collective Steering from Running Distributions and Tracer Displacements

This module formalizes Section III.A ("Internal Dynamics from Tracer Displacements",
Problems 1–$1'$, Propositions 1–2, and Theorem 1) of Eldesoukey, Abdelgalil, and Georgiou,
*Collective steering: Tracer-informed dynamics* (`arXiv:2505.01975`). Given a continuously
$(S_t)_{t \in [0, 1]}$ in $\mathrm{Sym}^+(n)$ prescribing the running Gaussian covariance of the
particle ensemble together with initial and terminal tracer configurations
$Y_0, Y_1 \in \mathbb{R}^{n \times m}$, we formalize:

1. Admissibility (`IsAdmissibleProblem1`) and global optimality (`IsOptimalProblem1`) for minimizing
   the expected kinetic energy $J_{\mathrm{KE}}$ over state-transition pairs $(K, \Phi)$ matching
   the running covariance $S_t = \Phi_t S_0 \Phi_t^\top$ on $[0, 1]$ and endpoint tracer positions
   $Y_0 = \Phi_0 Y_0$, $Y_1 = \Phi_1 Y_0$.
2. Explicit parameterization of admissible feedback gains as
   $K_t = \frac{1}{2}\dot{S}_t S_t^{-1} + \Omega_t S_t^{-1}$ with almost-everywhere unique
   square-integrable skew-symmetric $\Omega_t$, and equivalence between the original formulation and
   its reduced-cost reformulation (`isAdmissibleProblem1_iff_isAdmissibleProblem1Prime`,
   `isOptimalProblem1_iff_isOptimalProblem1Prime`).
3. Existence of an absolute minimizer whenever at least one admissible pair exists
   (`exists_isOptimalProblem1Prime`, `exists_isOptimalProblem1`), proved directly via $L^2([0, 1])$
   coercivity, weak sequential compactness, Arzelà–Ascoli uniform convergence of state transitions,
   and weak lower semicontinuity.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.01975».IsAdmissibleProblem1`,
  `Papers.«arxiv-2505.01975».IsOptimalProblem1`:
  admissible curves and global minimizers for collective steering from running ensemble covariances
  and endpoint tracer displacements.
* `Papers.«arxiv-2505.01975».problem1Gain`,
  `Papers.«arxiv-2505.01975».IsAdmissibleProblem1Prime`,
  `Papers.«arxiv-2505.01975».isAdmissibleProblem1_iff_isAdmissibleProblem1Prime`:
  skew-symmetric Lyapunov gain parameterization and exact equivalence of admissible sets.
* `Papers.«arxiv-2505.01975».problem1PrimeCost`,
  `Papers.«arxiv-2505.01975».IsOptimalProblem1Prime`,
  `Papers.«arxiv-2505.01975».kineticEnergyCost_eq_problem1PrimeCost_of_admissible`,
  `Papers.«arxiv-2505.01975».isOptimalProblem1_iff_isOptimalProblem1Prime`:
  reformulated quadratic trace cost and equivalence of global optimality.
* `Papers.«arxiv-2505.01975».exists_isOptimalProblem1Prime`,
  `Papers.«arxiv-2505.01975».exists_isOptimalProblem1`:
  existence of absolute minimizers from nonemptiness of the admissible set.

## Source correspondence

* Section III.A (`\label{sec:problem1}`, lines 232–335 of `main.tex`):
  * Problem 1 (`\label{problem:knowledge-on-ens}`, lines 236–254): `IsAdmissibleProblem1`,
    `IsOptimalProblem1`.
  * Proposition 1 (`\label{prop:admissible-curves-problem-1}`, lines 256–281) and Problem $1'$
    (`\label{problem:knowledge-on-ens-reformulation}`, lines 297–303): `problem1Gain`,
    `IsAdmissibleProblem1Prime`, `isAdmissibleProblem1_iff_isAdmissibleProblem1Prime`.
  * Proposition 2 (lines 316–318): `problem1PrimeCost`,
    `intervalIntegrable_problem1Prime_integrand`, `IsOptimalProblem1Prime`,
    `kineticEnergyCost_eq_problem1PrimeCost_of_admissible`,
    `isOptimalProblem1_iff_isOptimalProblem1Prime`.
  * Theorem 1 (`\label{thm:existence-of-solutions-problem-1}`, lines 328–330):
    `exists_isOptimalProblem1Prime`, `exists_isOptimalProblem1`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder NNReal
  Papers.arxiv_2505_01975.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2505_01975

/-! ### Problem Formulation and Admissible Gain Parameterization -/

section ProblemFormulationAndEquivalence

/-- Admissibility of a feedback gain and state-transition pair `(K, Φ)` for steering a running
covariance curve `S` on `[0, 1]` with tracer endpoint matrices `Y₀, Y₁`: `K` is square-integrable on
`[0, 1]`, `(K, Φ)` satisfies the Carathéodory state-transition system on `[0, 1]`, the covariance
matching constraint `S t = Φ t * S 0 * (Φ t)ᵀ` holds for all `t ∈ [0, 1]`, the endpoint tracer
constraints `Y₀ = Φ 0 * Y₀` and `Y₁ = Φ 1 * Y₀` hold, and the kinetic energy trace integrand is
interval-integrable on `[0, 1]`. -/
def IsAdmissibleProblem1 {n m : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSquareIntegrableOn K ∧
    IsStateTransitionPair K Φ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, S t = Φ t * S 0 * (Φ t)ᵀ) ∧
    (Y₀ = Φ 0 * Y₀ ∧ Y₁ = Φ 1 * Y₀) ∧
    IntervalIntegrable (fun t ↦ (K t * Φ t * S 0 * (Φ t)ᵀ * (K t)ᵀ).trace) volume 0 1

/-- Definitional unfolding of `IsAdmissibleProblem1`. -/
theorem isAdmissibleProblem1_def {n m : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsAdmissibleProblem1 S Y₀ Y₁ K Φ =
      (IsSquareIntegrableOn K ∧
        IsStateTransitionPair K Φ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, S t = Φ t * S 0 * (Φ t)ᵀ) ∧
        (Y₀ = Φ 0 * Y₀ ∧ Y₁ = Φ 1 * Y₀) ∧
        IntervalIntegrable (fun t ↦ (K t * Φ t * S 0 * (Φ t)ᵀ * (K t)ᵀ).trace) volume 0 1) := rfl

@[simp, grind =]
theorem isAdmissibleProblem1_iff {n m : ℕ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsAdmissibleProblem1 S Y₀ Y₁ K Φ ↔
      IsSquareIntegrableOn K ∧
        IsStateTransitionPair K Φ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, S t = Φ t * S 0 * (Φ t)ᵀ) ∧
        (Y₀ = Φ 0 * Y₀ ∧ Y₁ = Φ 1 * Y₀) ∧
        IntervalIntegrable (fun t ↦ (K t * Φ t * S 0 * (Φ t)ᵀ * (K t)ᵀ).trace) volume 0 1 :=
  Iff.rfl

/-- Global (absolute) optimality of `(Kstar, Φstar)` among all pairs satisfying
`IsAdmissibleProblem1 S Y₀ Y₁` with respect to `kineticEnergyCost (S 0)`. -/
def IsOptimalProblem1 {n m : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) (Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsAdmissibleProblem1 S Y₀ Y₁ Kstar Φstar ∧
    ∀ K Φ, IsAdmissibleProblem1 S Y₀ Y₁ K Φ →
      kineticEnergyCost (S 0) Kstar Φstar ≤ kineticEnergyCost (S 0) K Φ

/-- Definitional unfolding of `IsOptimalProblem1`. -/
theorem isOptimalProblem1_def {n m : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) (Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsOptimalProblem1 S Y₀ Y₁ Kstar Φstar =
      (IsAdmissibleProblem1 S Y₀ Y₁ Kstar Φstar ∧
        ∀ K Φ, IsAdmissibleProblem1 S Y₀ Y₁ K Φ →
          kineticEnergyCost (S 0) Kstar Φstar ≤ kineticEnergyCost (S 0) K Φ) := rfl

@[simp, grind =]
theorem isOptimalProblem1_iff {n m : ℕ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsOptimalProblem1 S Y₀ Y₁ Kstar Φstar ↔
      IsAdmissibleProblem1 S Y₀ Y₁ Kstar Φstar ∧
        ∀ K Φ, IsAdmissibleProblem1 S Y₀ Y₁ K Φ →
          kineticEnergyCost (S 0) Kstar Φstar ≤ kineticEnergyCost (S 0) K Φ := Iff.rfl

/-- Parameterized feedback gain
$K_t = \frac{1}{2}\dot{S}_t S_t^{-1} + \Omega_t S_t^{-1}$ solving the running covariance Lyapunov
equation $\dot{S}_t = K_t S_t + S_t K_t^\top$ when $\Omega_t$ is skew-symmetric. -/
noncomputable def problem1Gain {n : ℕ} (S Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (timeDeriv S t * (S t)⁻¹) + Ω t * (S t)⁻¹

/-- Definitional unfolding of `problem1Gain`. -/
theorem problem1Gain_def {n : ℕ} (S Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    problem1Gain S Ω t = (1 / 2 : ℝ) • (timeDeriv S t * (S t)⁻¹) + Ω t * (S t)⁻¹ := rfl

@[simp, grind =]
theorem problem1Gain_apply {n : ℕ} (S Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    problem1Gain S Ω t = (1 / 2 : ℝ) • (timeDeriv S t * (S t)⁻¹) + Ω t * (S t)⁻¹ := rfl

/-- Reformulated admissibility condition for `(K, Φ)` via terminal covariance pushforward,
endpoint tracer constraints, an almost-everywhere unique square-integrable skew-symmetric parameter
`Ω` generating `K` via `problem1Gain S Ω`, and the state-transition ODE. -/
def IsAdmissibleProblem1Prime {n m : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Φ 1 * S 0 * (Φ 1)ᵀ = S 1 ∧
    (Y₀ = Φ 0 * Y₀ ∧ Y₁ = Φ 1 * Y₀) ∧
    (∃ Ω : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsSquareIntegrableOn Ω ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        K t = problem1Gain S Ω t ∧ (Ω t)ᵀ = -Ω t) ∧
      ∀ Ω' : ℝ → Matrix (Fin n) (Fin n) ℝ,
        IsSquareIntegrableOn Ω' →
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          K t = problem1Gain S Ω' t ∧ (Ω' t)ᵀ = -Ω' t) →
        Ω' =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] Ω) ∧
    IsStateTransitionPair K Φ

/-- Definitional unfolding of `IsAdmissibleProblem1Prime`. -/
theorem isAdmissibleProblem1Prime_def {n m : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ =
      (Φ 1 * S 0 * (Φ 1)ᵀ = S 1 ∧
        (Y₀ = Φ 0 * Y₀ ∧ Y₁ = Φ 1 * Y₀) ∧
        (∃ Ω : ℝ → Matrix (Fin n) (Fin n) ℝ,
          IsSquareIntegrableOn Ω ∧
          (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
            K t = problem1Gain S Ω t ∧ (Ω t)ᵀ = -Ω t) ∧
          ∀ Ω' : ℝ → Matrix (Fin n) (Fin n) ℝ,
            IsSquareIntegrableOn Ω' →
            (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
              K t = problem1Gain S Ω' t ∧ (Ω' t)ᵀ = -Ω' t) →
            Ω' =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] Ω) ∧
        IsStateTransitionPair K Φ) := rfl

@[simp, grind =]
theorem isAdmissibleProblem1Prime_iff {n m : ℕ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ ↔
      Φ 1 * S 0 * (Φ 1)ᵀ = S 1 ∧
        (Y₀ = Φ 0 * Y₀ ∧ Y₁ = Φ 1 * Y₀) ∧
        (∃ Ω : ℝ → Matrix (Fin n) (Fin n) ℝ,
          IsSquareIntegrableOn Ω ∧
          (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
            K t = problem1Gain S Ω t ∧ (Ω t)ᵀ = -Ω t) ∧
          ∀ Ω' : ℝ → Matrix (Fin n) (Fin n) ℝ,
            IsSquareIntegrableOn Ω' →
            (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
              K t = problem1Gain S Ω' t ∧ (Ω' t)ᵀ = -Ω' t) →
            Ω' =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] Ω) ∧
        IsStateTransitionPair K Φ := Iff.rfl

private lemma problem1Gain_mul_self {n : ℕ} {S Ω : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hU : IsUnit (S t)) :
    problem1Gain S Ω t * S t = (1 / 2 : ℝ) • timeDeriv S t + Ω t := by
  have hdet : IsUnit (S t).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [problem1Gain_apply, Matrix.add_mul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul_cancel_right _ _ hdet,
    Matrix.nonsing_inv_mul_cancel_right _ _ hdet]

private lemma eq_of_problem1Gain_eq {n : ℕ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {K_t Ω_t : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hU : IsUnit (S t))
    (hK : K_t = (1 / 2 : ℝ) • (timeDeriv S t * (S t)⁻¹) + Ω_t * (S t)⁻¹) :
    Ω_t = K_t * S t - (1 / 2 : ℝ) • timeDeriv S t := by
  have hdet : IsUnit (S t).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hmul : K_t * S t = (1 / 2 : ℝ) • timeDeriv S t + Ω_t := by
    rw [hK, Matrix.add_mul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul_cancel_right _ _ hdet,
      Matrix.nonsing_inv_mul_cancel_right _ _ hdet]
  exact eq_sub_of_add_eq' hmul.symm

private lemma lyapunov_of_problem1Gain_skew {n : ℕ} {S Ω : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hS_symm : (S t).IsSymm) (hdS_symm : (timeDeriv S t).IsSymm) (hU : IsUnit (S t))
    (hΩ_skew : (Ω t)ᵀ = -Ω t) :
    timeDeriv S t = problem1Gain S Ω t * S t + S t * (problem1Gain S Ω t)ᵀ := by
  have hKS := problem1Gain_mul_self (Ω := Ω) hU
  have hSKt : S t * (problem1Gain S Ω t)ᵀ = (1 / 2 : ℝ) • timeDeriv S t - Ω t := by
    calc S t * (problem1Gain S Ω t)ᵀ
      _ = (problem1Gain S Ω t * S t)ᵀ := by rw [Matrix.transpose_mul, hS_symm.eq]
      _ = ((1 / 2 : ℝ) • timeDeriv S t + Ω t)ᵀ := by rw [hKS]
      _ = (1 / 2 : ℝ) • timeDeriv S t - Ω t := by
          rw [Matrix.transpose_add, Matrix.transpose_smul, hdS_symm.eq, hΩ_skew, sub_eq_add_neg]
  rw [hKS, hSKt]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma continuousOn_inv_of_symPosDef {n : ℕ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS_c1 : IsC1Curve S) (hS_pd : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ symPosDefSet n) :
    ContinuousOn (fun t ↦ (S t)⁻¹) (Icc (0 : ℝ) 1) :=
  continuousOn_matrix_inv hS_c1.continuousOn fun t ht ↦ isUnit_of_mem_symPosDefSet (hS_pd t ht)

private lemma isSquareIntegrableOn_problem1Gain {n : ℕ} {S Ω : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS_c1 : IsC1Curve S) (hS_pd : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ symPosDefSet n)
    (hΩ : IsSquareIntegrableOn Ω) :
    IsSquareIntegrableOn (problem1Gain S Ω) := by
  have hSinv := continuousOn_inv_of_symPosDef hS_c1 hS_pd
  have hbase : IsSquareIntegrableOn (fun t ↦ (1 / 2 : ℝ) • (timeDeriv S t * (S t)⁻¹)) :=
    (isSquareIntegrableOn_of_continuousOn
      (continuousOn_matrix_mul hS_c1.continuousOn_timeDeriv hSinv)).const_smul (1 / 2 : ℝ)
  exact hbase.add (hΩ.mul_continuousOn hSinv)

/-- **Characterization of admissible pairs via skew-symmetric Lyapunov gains**:
for any $C^1$ curve $S$ valued in $\mathrm{Sym}^+(n)$ on $[0, 1]$, a pair `(K, Φ)` satisfies
`IsAdmissibleProblem1 S Y₀ Y₁ K Φ` if and only if it satisfies
`IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ`. -/
theorem isAdmissibleProblem1_iff_isAdmissibleProblem1Prime {n m : ℕ}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS_c1 : IsC1Curve S) (hS_pd : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ symPosDefSet n) :
    IsAdmissibleProblem1 S Y₀ Y₁ K Φ ↔ IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ := by
  have hS_symm : ∀ t ∈ Icc (0 : ℝ) 1, (S t).IsSymm :=
    fun t ht ↦ isSymm_of_mem_symPosDefSet (hS_pd t ht)
  have hdS_symm : ∀ t ∈ Icc (0 : ℝ) 1, (timeDeriv S t).IsSymm :=
    fun t ht ↦ hS_c1.isSymm_timeDeriv hS_symm ht
  constructor
  · rintro ⟨hK_sq, hPair, hcov, htr, _⟩
    have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have hlyap := (lyapunov_of_isStateTransitionPair hS_c1 hPair hcov).2
    let Ω : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun t ↦ (1 / 2 : ℝ) • (K t * S t - S t * (K t)ᵀ)
    have hΩ_sq : IsSquareIntegrableOn Ω :=
      ((hK_sq.mul_continuousOn hS_c1.continuousOn).sub
        (hK_sq.transpose.continuousOn_mul hS_c1.continuousOn)).const_smul (1 / 2 : ℝ)
    have hΩ_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        K t = problem1Gain S Ω t ∧ (Ω t)ᵀ = -Ω t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hlyap] with t ht hly
      have hskew : (Ω t)ᵀ = -Ω t := by
        dsimp only [Ω]
        rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, (hS_symm t ht).eq, ← smul_neg,
          neg_sub]
      refine ⟨?_, hskew⟩
      have hdet : IsUnit (S t).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mem_symPosDefSet (hS_pd t ht))
      have hsum : (1 / 2 : ℝ) • timeDeriv S t + Ω t = K t * S t := by
        dsimp only [Ω]
        rw [hly]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      calc K t
        _ = (K t * S t) * (S t)⁻¹ :=
            (Matrix.mul_nonsing_inv_cancel_right (A := S t) (K t) hdet).symm
        _ = ((1 / 2 : ℝ) • timeDeriv S t + Ω t) * (S t)⁻¹ := by rw [hsum]
        _ = problem1Gain S Ω t := by rw [problem1Gain_apply, Matrix.add_mul, Matrix.smul_mul]
    refine ⟨(hcov 1 h1_mem).symm, htr, ⟨Ω, hΩ_sq, hΩ_ae, fun Ω' _ hΩ' ↦ ?_⟩, hPair⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hΩ_ae, hΩ'] with t ht h1 h2
    have hU := isUnit_of_mem_symPosDefSet (hS_pd t ht)
    rw [eq_of_problem1Gain_eq hU h2.1, eq_of_problem1Gain_eq hU h1.1]
  · rintro ⟨_, htr, ⟨Ω, hΩ_sq, hΩ_ae, _⟩, hPair⟩
    have hK_ae : (problem1Gain S Ω) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] K := by
      filter_upwards [hΩ_ae] with t ht using ht.1.symm
    have hK_sq : IsSquareIntegrableOn K :=
      (isSquareIntegrableOn_problem1Gain hS_c1 hS_pd hΩ_sq).congr_ae hK_ae
    have hlyap : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        timeDeriv S t = K t * S t + S t * (K t)ᵀ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hΩ_ae] with t ht hKt
      rw [hKt.1]
      exact lyapunov_of_problem1Gain_skew (hS_symm t ht) (hdS_symm t ht)
        (isUnit_of_mem_symPosDefSet (hS_pd t ht)) hKt.2
    have hcov := covariance_eq_of_isStateTransitionPair hS_c1 hPair hlyap
    exact ⟨hK_sq, hPair, hcov, htr,
      intervalIntegrable_kineticEnergy_integrand (S 0) hK_sq hPair.continuousOn⟩

/-- Reformulated quadratic trace cost functional
$\frac{1}{2}\int_0^1 \mathrm{tr}(K_t S_t K_t^\top)\,\mathrm{d}t$, obtained by substituting the
running covariance constraint $S_t = \Phi_t S_0 \Phi_t^\top$ into $J_{\mathrm{KE}}$. -/
noncomputable def problem1PrimeCost {n : ℕ} (S K : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K t * S t * (K t)ᵀ).trace

/-- Definitional unfolding of `problem1PrimeCost`. -/
theorem problem1PrimeCost_def {n : ℕ} (S K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    problem1PrimeCost S K = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (K t * S t * (K t)ᵀ).trace := rfl

/-- Interval integrability of the reformulated cost integrand `t ↦ (K t * S t * (K t)ᵀ).trace`
on `[0, 1]` whenever `S` is continuous on `[0, 1]` and `K` is square-integrable on `[0, 1]`. -/
theorem intervalIntegrable_problem1Prime_integrand {n : ℕ}
    {S K : ℝ → Matrix (Fin n) (Fin n) ℝ} (hS : ContinuousOn S (Icc (0 : ℝ) 1))
    (hK : IsSquareIntegrableOn K) :
    IntervalIntegrable (fun t ↦ (K t * S t * (K t)ᵀ).trace) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (hK.integrableOn_trace_quad hS)

/-- Global (absolute) optimality of `(Kstar, Φstar)` among all pairs satisfying
`IsAdmissibleProblem1Prime S Y₀ Y₁` with respect to `problem1PrimeCost S`. -/
def IsOptimalProblem1Prime {n m : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) (Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsAdmissibleProblem1Prime S Y₀ Y₁ Kstar Φstar ∧
    ∀ K Φ, IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ →
      problem1PrimeCost S Kstar ≤ problem1PrimeCost S K

/-- Definitional unfolding of `IsOptimalProblem1Prime`. -/
theorem isOptimalProblem1Prime_def {n m : ℕ} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ) (Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsOptimalProblem1Prime S Y₀ Y₁ Kstar Φstar =
      (IsAdmissibleProblem1Prime S Y₀ Y₁ Kstar Φstar ∧
        ∀ K Φ, IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ →
          problem1PrimeCost S Kstar ≤ problem1PrimeCost S K) := rfl

@[simp, grind =]
theorem isOptimalProblem1Prime_iff {n m : ℕ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ} {Kstar Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsOptimalProblem1Prime S Y₀ Y₁ Kstar Φstar ↔
      IsAdmissibleProblem1Prime S Y₀ Y₁ Kstar Φstar ∧
        ∀ K Φ, IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ →
          problem1PrimeCost S Kstar ≤ problem1PrimeCost S K := Iff.rfl

/-- Along any admissible pair `(K, Φ)` for `IsAdmissibleProblem1 S Y₀ Y₁`, the kinetic energy cost
`kineticEnergyCost (S 0) K Φ` equals `problem1PrimeCost S K`. -/
theorem kineticEnergyCost_eq_problem1PrimeCost_of_admissible {n m : ℕ}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hadm : IsAdmissibleProblem1 S Y₀ Y₁ K Φ) :
    kineticEnergyCost (S 0) K Φ = problem1PrimeCost S K := by
  rw [kineticEnergyCost_def, problem1PrimeCost_def]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hcov := hadm.2.2.1 t ht
  have hmul : K t * Φ t * S 0 * (Φ t)ᵀ = K t * S t := by
    rw [hcov]
    simp only [Matrix.mul_assoc]
  rw [hmul]

/-- **Equivalence between original and reformulated optimality**:
for any $C^1$ curve $S$ valued in $\mathrm{Sym}^+(n)$ on $[0, 1]$, `(K, Φ)` solves
`IsOptimalProblem1 S Y₀ Y₁` if and only if it solves `IsOptimalProblem1Prime S Y₀ Y₁`. -/
theorem isOptimalProblem1_iff_isOptimalProblem1Prime {n m : ℕ}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ} {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS_c1 : IsC1Curve S) (hS_pd : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ symPosDefSet n) :
    IsOptimalProblem1 S Y₀ Y₁ K Φ ↔ IsOptimalProblem1Prime S Y₀ Y₁ K Φ := by
  have heq_adm : ∀ K' Φ',
      IsAdmissibleProblem1 S Y₀ Y₁ K' Φ' ↔ IsAdmissibleProblem1Prime S Y₀ Y₁ K' Φ' :=
    fun _ _ ↦ isAdmissibleProblem1_iff_isAdmissibleProblem1Prime hS_c1 hS_pd
  constructor
  · rintro ⟨hadm, hmin⟩
    refine ⟨(heq_adm K Φ).mp hadm, fun K' Φ' hadm' ↦ ?_⟩
    have hadm1' := (heq_adm K' Φ').mpr hadm'
    rw [← kineticEnergyCost_eq_problem1PrimeCost_of_admissible hadm,
      ← kineticEnergyCost_eq_problem1PrimeCost_of_admissible hadm1']
    exact hmin K' Φ' hadm1'
  · rintro ⟨hadm', hmin'⟩
    have hadm := (heq_adm K Φ).mpr hadm'
    refine ⟨hadm, fun K' Φ' hadm1' ↦ ?_⟩
    rw [kineticEnergyCost_eq_problem1PrimeCost_of_admissible hadm,
      kineticEnergyCost_eq_problem1PrimeCost_of_admissible hadm1']
    exact hmin' K' Φ' ((heq_adm K' Φ').mp hadm1')

end ProblemFormulationAndEquivalence

/-! ### Direct-Method Existence of Optimal Solutions -/

section Existence

private lemma integral_Icc_eq_intervalIntegral_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Pointwise quadratic coercivity for a symmetric positive-definite weight `S₀`:
`(A * S₀ * Aᵀ).trace` is nonnegative and controls `‖A‖ ^ 2` via `(S₀⁻¹).trace`. -/
private lemma trace_quad_nonneg_and_norm_sq_le {n : ℕ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ (A * S₀ * Aᵀ).trace ∧ ‖A‖ ^ 2 ≤ (S₀⁻¹).trace * (A * S₀ * Aᵀ).trace := by
  obtain ⟨Q_gl, hQ_sq⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hS₀
  set Q : Matrix (Fin n) (Fin n) ℝ := (Q_gl : Matrix (Fin n) (Fin n) ℝ)
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp Q_gl.isUnit
  have htr_eq : (A * S₀ * Aᵀ).trace = ‖A * Q‖ ^ 2 := by
    calc (A * S₀ * Aᵀ).trace
      _ = ((A * Q) * (A * Q)ᵀ).trace := by
          rw [← hQ_sq]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ‖A * Q‖ ^ 2 := (frobenius_norm_sq_eq_trace_mul_transpose (A * Q)).symm
  have hS₀_inv : S₀⁻¹ = (Q⁻¹)ᵀ * Q⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc ((Q⁻¹)ᵀ * Q⁻¹) * S₀
      _ = (Q⁻¹)ᵀ * (Q⁻¹ * Q) * Qᵀ := by rw [← hQ_sq]; simp only [Matrix.mul_assoc]
      _ = (Q * Q⁻¹)ᵀ := by
          rw [Matrix.nonsing_inv_mul Q hQ_det, mul_one, ← Matrix.transpose_mul]
      _ = 1 := by rw [Matrix.mul_nonsing_inv Q hQ_det, Matrix.transpose_one]
  have hQinv_sq : ‖Q⁻¹‖ ^ 2 = (S₀⁻¹).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, hS₀_inv]
  have hA_eq : A = (A * Q) * Q⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ_det, mul_one]
  have hnorm_le : ‖A‖ ≤ ‖A * Q‖ * ‖Q⁻¹‖ := by
    conv_lhs => rw [hA_eq]
    exact Matrix.frobenius_norm_mul (A * Q) Q⁻¹
  refine ⟨htr_eq ▸ sq_nonneg _, ?_⟩
  calc ‖A‖ ^ 2
    _ ≤ (‖A * Q‖ * ‖Q⁻¹‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg A) hnorm_le 2
    _ = ‖Q⁻¹‖ ^ 2 * ‖A * Q‖ ^ 2 := by ring
    _ = (S₀⁻¹).trace * (A * S₀ * Aᵀ).trace := by rw [hQinv_sq, htr_eq]

/-- **Existence of an absolute minimizer for the reformulated problem**:
if $S$ is $C^1$ and valued in $\mathrm{Sym}^+(n)$ on $[0, 1]$ and at least one admissible pair
exists for `IsAdmissibleProblem1Prime S Y₀ Y₁`, then an optimal pair exists for
`IsOptimalProblem1Prime S Y₀ Y₁`. -/
theorem exists_isOptimalProblem1Prime {n m : ℕ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ}
    (hS_c1 : IsC1Curve S) (hS_pd : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ symPosDefSet n)
    (hadm : ∃ K Φ, IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ) :
    ∃ Kstar Φstar, IsOptimalProblem1Prime S Y₀ Y₁ Kstar Φstar := by
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  let C_set : Set ℝ :=
    {c | ∃ K Φ, IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ ∧ c = problem1PrimeCost S K}
  obtain ⟨K_init, Φ_init, hadm_init⟩ := hadm
  have hC_ne : C_set.Nonempty := ⟨problem1PrimeCost S K_init, K_init, Φ_init, hadm_init, rfl⟩
  have hcost_nn : ∀ K Φ, IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ → 0 ≤ problem1PrimeCost S K := by
    intro K Φ _
    rw [problem1PrimeCost_def, ← integral_Icc_eq_intervalIntegral_local zero_le_one]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun t ht ↦ ?_)
    exact (trace_quad_nonneg_and_norm_sq_le (hS_pd t ht) (K t)).1
  have hC_bdd : BddBelow C_set := ⟨0, fun _ ⟨K, Φ, hKΦ, hEq⟩ ↦ hEq ▸ hcost_nn K Φ hKΦ⟩
  set c_inf : ℝ := sInf C_set
  have hex_seq : ∀ j : ℕ, ∃ K Φ, IsAdmissibleProblem1Prime S Y₀ Y₁ K Φ ∧
      problem1PrimeCost S K < c_inf + 1 / ((j : ℝ) + 1) := by
    intro j
    have hlt : c_inf < c_inf + 1 / ((j : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨c, ⟨K, Φ, hKΦ, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hC_ne hlt
    exact ⟨K, Φ, hKΦ, hc⟩
  choose K_seq Φ_seq hadm_seq hcost_lt using hex_seq
  have hcost_ge : ∀ j, c_inf ≤ problem1PrimeCost S (K_seq j) :=
    fun j ↦ csInf_le hC_bdd ⟨K_seq j, Φ_seq j, hadm_seq j, rfl⟩
  have hcost_tend : Tendsto (fun j ↦ problem1PrimeCost S (K_seq j)) atTop (𝓝 c_inf) := by
    have hupper : Tendsto (fun j : ℕ ↦ c_inf + 1 / ((j : ℝ) + 1)) atTop (𝓝 c_inf) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hcost_ge
      fun j ↦ (hcost_lt j).le
  have htrace_tend : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, (K_seq j t * S t * (K_seq j t)ᵀ).trace)
      atTop (𝓝 (2 * c_inf)) := by
    have h2 := hcost_tend.const_mul 2
    refine h2.congr fun j ↦ ?_
    rw [problem1PrimeCost_def]
    ring
  have hK_sq : ∀ j, IsSquareIntegrableOn (K_seq j) :=
    fun j ↦ ((isAdmissibleProblem1_iff_isAdmissibleProblem1Prime hS_c1 hS_pd).mpr (hadm_seq j)).1
  have hSinv_cont : ContinuousOn (fun t ↦ (S t)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_inv_of_symPosDef hS_c1 hS_pd
  have htr_inv_cont : ContinuousOn (fun t ↦ ((S t)⁻¹).trace) (Icc (0 : ℝ) 1) := by
    have heq : (fun t ↦ ((S t)⁻¹).trace) = fun t ↦ matrixTraceCLM n ((S t)⁻¹) := by
      ext t; simp
    rw [heq]
    exact (matrixTraceCLM n).continuous.comp_continuousOn hSinv_cont
  obtain ⟨M_inv_raw, hM_inv_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn htr_inv_cont
  set C_inv : ℝ := max M_inv_raw 0
  have hC_inv_nn : 0 ≤ C_inv := le_max_right _ _
  have hC_inv : ∀ t ∈ Icc (0 : ℝ) 1, ((S t)⁻¹).trace ≤ C_inv := fun t ht ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_inv_raw t ht)).trans
      (le_max_left _ _)
  set M_K : ℝ := C_inv * (2 * (c_inf + 1))
  have hK_l2_bdd : ∀ j, ∫ t in (0 : ℝ)..1, ‖K_seq j t‖ ^ 2 ≤ M_K := by
    intro j
    have hi_lhs := intervalIntegrable_sub_Icc (hK_sq j).integrableOn_norm_sq h1_mem
    have hi_rhs :=
      (intervalIntegrable_problem1Prime_integrand hS_c1.continuousOn (hK_sq j)).const_mul C_inv
    have hmono : ∫ t in (0 : ℝ)..1, ‖K_seq j t‖ ^ 2 ≤
        C_inv * ∫ t in (0 : ℝ)..1, (K_seq j t * S t * (K_seq j t)ᵀ).trace := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one hi_lhs hi_rhs fun t ht ↦ ?_
      have hpt := trace_quad_nonneg_and_norm_sq_le (hS_pd t ht) (K_seq j t)
      exact hpt.2.trans (mul_le_mul_of_nonneg_right (hC_inv t ht) hpt.1)
    have hj_le : ∫ t in (0 : ℝ)..1, (K_seq j t * S t * (K_seq j t)ᵀ).trace ≤ 2 * (c_inf + 1) := by
      have h1 : problem1PrimeCost S (K_seq j) ≤ c_inf + 1 := by
        have hdiv : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
        linarith [hcost_lt j]
      rw [problem1PrimeCost_def] at h1
      linarith
    exact hmono.trans (mul_le_mul_of_nonneg_left hj_le hC_inv_nn)
  choose Ω_seq hΩ_seq_sq hΩ_seq_ae _ using fun j ↦ (hadm_seq j).2.2.1
  obtain ⟨M_S, hM_S_nn, hM_S⟩ := exists_norm_bound_of_continuousOn_unitInterval hS_c1.continuousOn
  obtain ⟨M_dS, hM_dS_nn, hM_dS⟩ :=
    exists_norm_bound_of_continuousOn_unitInterval hS_c1.continuousOn_timeDeriv
  set M_Ω : ℝ := 2 * M_S ^ 2 * M_K + (1 / 2 : ℝ) * M_dS ^ 2
  have hΩ_l2_bdd : ∀ j, ∫ t in (0 : ℝ)..1, ‖Ω_seq j t‖ ^ 2 ≤ M_Ω := by
    intro j
    rw [← integral_Icc_eq_intervalIntegral_local zero_le_one]
    have hpt_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ‖Ω_seq j t‖ ^ 2 ≤ 2 * M_S ^ 2 * ‖K_seq j t‖ ^ 2 + (1 / 2 : ℝ) * M_dS ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hΩ_seq_ae j] with t ht hKt
      have hΩ_eq := eq_of_problem1Gain_eq (isUnit_of_mem_symPosDefSet (hS_pd t ht)) hKt.1
      have hnorm1 : ‖Ω_seq j t‖ ≤ ‖K_seq j t‖ * M_S + (1 / 2 : ℝ) * M_dS := by
        rw [hΩ_eq]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact (Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_left (hM_S t ht) (norm_nonneg _))
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hM_dS t ht) (by positivity)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
      nlinarith [sq_nonneg (‖K_seq j t‖ * M_S - (1 / 2 : ℝ) * M_dS)]
    have hi_maj : IntegrableOn
        (fun t ↦ 2 * M_S ^ 2 * ‖K_seq j t‖ ^ 2 + (1 / 2 : ℝ) * M_dS ^ 2) (Icc (0 : ℝ) 1) :=
      ((hK_sq j).integrableOn_norm_sq.const_mul (2 * M_S ^ 2)).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hint := integral_mono_ae (hΩ_seq_sq j).integrableOn_norm_sq hi_maj hpt_ae
    have heval : ∫ t in Icc (0 : ℝ) 1,
        (2 * M_S ^ 2 * ‖K_seq j t‖ ^ 2 + (1 / 2 : ℝ) * M_dS ^ 2) =
        2 * M_S ^ 2 * (∫ t in (0 : ℝ)..1, ‖K_seq j t‖ ^ 2) + (1 / 2 : ℝ) * M_dS ^ 2 := by
      rw [integral_Icc_eq_intervalIntegral_local zero_le_one,
        intervalIntegral.integral_add
          ((intervalIntegrable_sub_Icc (hK_sq j).integrableOn_norm_sq h1_mem).const_mul _)
          intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp
    rw [heval] at hint
    exact hint.trans (add_le_add (mul_le_mul_of_nonneg_left (hK_l2_bdd j) (by positivity)) le_rfl)
  obtain ⟨φ₁, Ω_lim, hφ₁_mono, hΩ_lim_sq, hΩ_weak⟩ :=
    exists_subseq_weak_l2_matrix hΩ_seq_sq hΩ_l2_bdd
  have hΩ_lim_skew : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (Ω_lim t)ᵀ = -Ω_lim t :=
    ae_skew_of_weak_l2 hΩ_lim_sq
      (fun r ↦ (hΩ_seq_ae (φ₁ r)).mono fun _ h ↦ h.2) hΩ_weak
  let M₀ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 / 2 : ℝ) • (timeDeriv S t * (S t)⁻¹)
  have hM₀_sq : IsSquareIntegrableOn M₀ :=
    (isSquareIntegrableOn_of_continuousOn
      (continuousOn_matrix_mul hS_c1.continuousOn_timeDeriv hSinv_cont)).const_smul (1 / 2 : ℝ)
  let K_raw : ℝ → Matrix (Fin n) (Fin n) ℝ := problem1Gain S Ω_lim
  have hK_raw_sq : IsSquareIntegrableOn K_raw :=
    isSquareIntegrableOn_problem1Gain hS_c1 hS_pd hΩ_lim_sq
  have hK_weak : ∀ Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ, IsSquareIntegrableOn Ψ →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * K_seq (φ₁ r) t).trace) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * K_raw t).trace)) := by
    intro Ψ hΨ
    have daff := tendsto_weak_l2_affine_mul hM₀_sq
      (continuousOn_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))) hSinv_cont
      (fun r ↦ hΩ_seq_sq (φ₁ r)) hΩ_lim_sq hΩ_weak hΨ
    have hlim_eq : (∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * (M₀ t + 1 * Ω_lim t * (S t)⁻¹)).trace) =
        ∫ t in (0 : ℝ)..1, ((Ψ t)ᵀ * K_raw t).trace := by
      congr 1; ext t; simp [M₀, K_raw, problem1Gain_apply]
    rw [hlim_eq] at daff
    refine daff.congr fun r ↦ ?_
    rw [← integral_Icc_eq_intervalIntegral_local zero_le_one,
      ← integral_Icc_eq_intervalIntegral_local zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [hΩ_seq_ae (φ₁ r)] with t ht
    simp [M₀, ht.1, problem1Gain_apply]
  obtain ⟨φ₂, hφ₂_mono, hΦ_unif⟩ := exists_subseq_tendstoUniformlyOn_stateTransition_of_weak_l2
    (fun r ↦ hK_sq (φ₁ r)) (fun r ↦ hK_l2_bdd (φ₁ r)) hK_raw_sq hK_weak
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  let Φstar : ℝ → Matrix (Fin n) (Fin n) ℝ := stateTransition K_raw
  let Kstar : ℝ → Matrix (Fin n) (Fin n) ℝ := alignedGain K_raw
  have hKstar_ae : Kstar =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] K_raw :=
    alignedGain_ae_eq hK_raw_sq.integrableOn
  have hPair_star : IsStateTransitionPair Kstar Φstar :=
    isStateTransitionPair_alignedGain hK_raw_sq.integrableOn
  have hΦ_one_tend : Tendsto (fun r ↦ Φ_seq (ψ r) 1) atTop (𝓝 (Φstar 1)) := by
    refine (hΦ_unif.tendsto_at h1_mem).congr fun r ↦ ?_
    exact (((hadm_seq (ψ r)).2.2.2).eqOn_stateTransition h1_mem).symm
  have hcov_one : Φstar 1 * S 0 * (Φstar 1)ᵀ = S 1 := by
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X * S 0 * Xᵀ) := by
      have h1 := ((matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin n)).flip (S 0)).continuous
      exact isBoundedBilinearMap_matrix_mul.continuous.comp
        (h1.prodMk (matrixTransposeCLM (p := Fin n) (q := Fin n)).continuous)
    have htend := (hcont.tendsto (Φstar 1)).comp hΦ_one_tend
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun r ↦ ((hadm_seq (ψ r)).1).symm)
  have htr_one : Y₁ = Φstar 1 * Y₀ := by
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X * Y₀) :=
      ((matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin m)).flip Y₀).continuous
    have htend := (hcont.tendsto (Φstar 1)).comp hΦ_one_tend
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun r ↦ (hadm_seq (ψ r)).2.1.2) htend
  have htr_zero : Y₀ = Φstar 0 * Y₀ := by simp [Φstar]
  have hKstar_Ω : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Kstar t = problem1Gain S Ω_lim t ∧ (Ω_lim t)ᵀ = -Ω_lim t := by
    filter_upwards [hKstar_ae, hΩ_lim_skew] with t hKt hskew
    exact ⟨hKt, hskew⟩
  have hadm_star : IsAdmissibleProblem1Prime S Y₀ Y₁ Kstar Φstar := by
    refine ⟨hcov_one, ⟨htr_zero, htr_one⟩, ⟨Ω_lim, hΩ_lim_sq, hKstar_Ω, fun Ω' _ hΩ' ↦ ?_⟩,
      hPair_star⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hKstar_Ω, hΩ'] with t ht h1 h2
    have hU := isUnit_of_mem_symPosDefSet (hS_pd t ht)
    rw [eq_of_problem1Gain_eq hU h2.1, eq_of_problem1Gain_eq hU h1.1]
  have hcost_lim_le : (∫ t in (0 : ℝ)..1, (K_raw t * S t * (K_raw t)ᵀ).trace) ≤ 2 * c_inf := by
    have hS_unif : TendstoUniformlyOn (fun _ : ℕ ↦ S) S atTop (Icc (0 : ℝ) 1) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        Eventually.of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε
    refine integral_trace_quad_lim_le_of_weak_l2
      (K := fun r ↦ K_seq (ψ r)) (K_lim := K_raw)
      (B := fun _ ↦ S) (B_lim := S) (M := M_K) (c := 2 * c_inf)
      (fun r ↦ hK_sq (ψ r)) (fun r ↦ hK_l2_bdd (ψ r)) hK_raw_sq
      (fun _ ↦ hS_c1.continuousOn) hS_c1.continuousOn
      (fun t ht ↦ (hS_pd t ht).posSemidef) hS_unif
      (fun Ψ hΨ ↦ (hK_weak Ψ hΨ).comp hφ₂_mono.tendsto_atTop)
      (htrace_tend.comp hψ_mono.tendsto_atTop)
  have hcost_star_eq : problem1PrimeCost S Kstar = problem1PrimeCost S K_raw := by
    rw [problem1PrimeCost_def, problem1PrimeCost_def]
    congr 1
    rw [← integral_Icc_eq_intervalIntegral_local zero_le_one,
      ← integral_Icc_eq_intervalIntegral_local zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [hKstar_ae] with t ht
    rw [ht]
  refine ⟨Kstar, Φstar, hadm_star, fun K Φ hKΦ ↦ ?_⟩
  have hc_le : c_inf ≤ problem1PrimeCost S K := csInf_le hC_bdd ⟨K, Φ, hKΦ, rfl⟩
  have hstar_le : problem1PrimeCost S Kstar ≤ c_inf := by
    rw [hcost_star_eq, problem1PrimeCost_def]
    linarith
  exact hstar_le.trans hc_le

/-- **Existence of an absolute minimizer**:
if $S$ is $C^1$ and valued in $\mathrm{Sym}^+(n)$ on $[0, 1]$ and at least one admissible curve
`(K, Φ)` exists for `IsAdmissibleProblem1 S Y₀ Y₁`, then an absolute minimizer `(Kstar, Φstar)`
exists for `IsOptimalProblem1 S Y₀ Y₁`. -/
theorem exists_isOptimalProblem1 {n m : ℕ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Y₀ Y₁ : Matrix (Fin n) (Fin m) ℝ}
    (hS_c1 : IsC1Curve S) (hS_pd : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ symPosDefSet n)
    (hadm : ∃ K Φ, IsAdmissibleProblem1 S Y₀ Y₁ K Φ) :
    ∃ Kstar Φstar, IsOptimalProblem1 S Y₀ Y₁ Kstar Φstar := by
  obtain ⟨K₀, Φ₀, hadm₀⟩ := hadm
  obtain ⟨Kstar, Φstar, hOpt⟩ := exists_isOptimalProblem1Prime hS_c1 hS_pd
    ⟨K₀, Φ₀, (isAdmissibleProblem1_iff_isAdmissibleProblem1Prime hS_c1 hS_pd).mp hadm₀⟩
  exact ⟨Kstar, Φstar, (isOptimalProblem1_iff_isOptimalProblem1Prime hS_c1 hS_pd).mpr hOpt⟩

end Existence

end Papers.arxiv_2505_01975

