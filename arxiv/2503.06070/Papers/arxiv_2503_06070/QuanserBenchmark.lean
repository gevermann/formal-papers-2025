module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Esmzad, Farnaz Adib Yaghmaie,
   Hamidreza Modares, "Natural Gradient Descent for Control", arXiv:2503.06070 (v1),
   https://arxiv.org/abs/2503.06070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Gramian
public import Papers.arxiv_2503_06070.StabilityStepSize

/-!
# Quanser QUBE-Servo 2 Benchmark and Intended-Domain Non-Vacuity

This module formalizes Section 5 (Simulation Results: Quanser QUBE-Servo 2 Rotary Inverted
Pendulum Benchmark, lines 438–490) of *Natural Gradient Descent for Control* (`arXiv:2503.06070v1`)
together with a concrete open-loop-unstable intended-domain non-vacuity witness jointly satisfying
all hypotheses and conclusions of Theorems 1 and 2:

1. **Quanser QUBE-Servo 2 discrete-time state-space model** (Section 5, lines 441–482):
   sampling interval $T_s = 0.01$ s, linearized upright-equilibrium matrices `quanserA` and
   `quanserB`, contraction parameter $\lambda = 0.99$, step sizes
   $\alpha \in \{0.01, 0.018, 0.025\}$, LQR weights $(Q_i, R_i)$, and a complete proof of
   controllability (`isControllable_quanser`).
2. **Intended-domain joint non-vacuity of Theorems 1 and 2**: an explicit open-loop-unstable
   controllable 2-state single-input plant (`benchmarkA2`, `benchmarkB2`) with positive-definite
   disturbance covariance $W \succ 0$ and feasible LMI solution $(Y, F, \Sigma, M)$ satisfying
   `IsNaturalGdLmiSolution`, stabilized into a $\lambda$-contractive Schur-stable closed-loop
   system whose step size satisfies $0 < \alpha < 1 / \rho(\Sigma P)$ in terms of Mathlib's
   canonical `spectralRadius ℂ`.

## Main declarations

- `Papers.arxiv_2503_06070.quanserTs`, `Papers.arxiv_2503_06070.quanserA`,
  `Papers.arxiv_2503_06070.quanserB`, `Papers.arxiv_2503_06070.quanserLambda`,
  `Papers.arxiv_2503_06070.quanserAlphaValues`, `Papers.arxiv_2503_06070.quanserQ1`,
  `Papers.arxiv_2503_06070.quanserQ2`, `Papers.arxiv_2503_06070.quanserQ3`,
  `Papers.arxiv_2503_06070.quanserR1`, `Papers.arxiv_2503_06070.quanserR2`,
  `Papers.arxiv_2503_06070.quanserR3`, `Papers.arxiv_2503_06070.isControllable_quanser`.
- `Papers.arxiv_2503_06070.benchmarkA2`, `Papers.arxiv_2503_06070.benchmarkB2`,
  `Papers.arxiv_2503_06070.isControllable_benchmark2`,
  `Papers.arxiv_2503_06070.not_isSchurStable_benchmarkA2`,
  `Papers.arxiv_2503_06070.isNaturalGdLmiSolution_benchmark2`,
  `Papers.arxiv_2503_06070.exists_intendedDomain_naturalGdLmiSolution`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2503.06070v1`), Section 5
  (`\label{sec:simulations}`, lines 438–490): `quanserTs`, `quanserA`, `quanserB`,
  `quanserLambda`, `quanserAlphaValues`, `quanserQ1`, `quanserQ2`, `quanserQ3`, `quanserR1`,
  `quanserR2`, `quanserR3`, `isControllable_quanser`, `isNaturalGdLmiSolution_benchmark2`,
  `exists_intendedDomain_naturalGdLmiSolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_06070

noncomputable section

open Filter Matrix
open scoped Topology

section QuanserBenchmarkAndNonVacuity

/-- Sampling interval $T_s = 0.01$ seconds for the discretized Quanser QUBE-Servo 2 rotary
pendulum model (Section 5, line 441). -/
def quanserTs : ℝ := 0.01

/-- Definitional unfolding of `quanserTs`. -/
theorem quanserTs_def : quanserTs = 0.01 := by rfl

/-- Discretized state transition matrix $A \in \mathbb{R}^{4 \times 4}$ of the Quanser QUBE-Servo 2
rotary inverted pendulum linearized around its upright equilibrium point (Section 5, lines
461–468). -/
def quanserA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1.0, 0.0073, 0.0094, 0],
              ![0, 1.012, -0.0006, 0.01],
              ![0, 1.43, 0.89, 0.0026],
              ![0, 2.55, -0.12, 1.00]]

/-- Definitional unfolding of `quanserA`. -/
theorem quanserA_def :
    quanserA = Matrix.of ![![1.0, 0.0073, 0.0094, 0],
                           ![0, 1.012, -0.0006, 0.01],
                           ![0, 1.43, 0.89, 0.0026],
                           ![0, 2.55, -0.12, 1.00]] := by rfl

/-- Discretized control input matrix $B \in \mathbb{R}^{4 \times 1}$ of the Quanser QUBE-Servo 2
rotary inverted pendulum (Section 5, lines 469–475). -/
def quanserB : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of ![![0.0024],
              ![0.0024],
              ![0.48],
              ![0.47]]

/-- Definitional unfolding of `quanserB`. -/
theorem quanserB_def :
    quanserB = Matrix.of ![![0.0024],
                           ![0.0024],
                           ![0.48],
                           ![0.47]] := by rfl

/-- Contraction rate parameter $\lambda = 0.99$ used for the Quanser QUBE-Servo 2 natural GD
controller design (Section 5, line 478). -/
def quanserLambda : ℝ := 0.99

/-- Definitional unfolding of `quanserLambda`. -/
theorem quanserLambda_def : quanserLambda = 0.99 := by rfl

/-- Step-size parameters $\alpha \in \{0.01, 0.018, 0.025\}$ evaluated in Section 5 (line 479). -/
def quanserAlphaValues : Fin 3 → ℝ := ![0.01, 0.018, 0.025]

/-- Definitional unfolding of `quanserAlphaValues`. -/
theorem quanserAlphaValues_def : quanserAlphaValues = ![0.01, 0.018, 0.025] := by rfl

/-- LQR state weighting matrix $Q_1 = 0.001 I_4$ in Section 5 (line 482). -/
def quanserQ1 : Matrix (Fin 4) (Fin 4) ℝ := (0.001 : ℝ) • 1

/-- Definitional unfolding of `quanserQ1`. -/
theorem quanserQ1_def : quanserQ1 = (0.001 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by rfl

/-- LQR state weighting matrix $Q_2 = I_4$ in Section 5 (line 482). -/
def quanserQ2 : Matrix (Fin 4) (Fin 4) ℝ := 1

/-- Definitional unfolding of `quanserQ2`. -/
theorem quanserQ2_def : quanserQ2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by rfl

/-- LQR state weighting matrix $Q_3 = 5000 I_4$ in Section 5 (line 482). -/
def quanserQ3 : Matrix (Fin 4) (Fin 4) ℝ := (5000 : ℝ) • 1

/-- Definitional unfolding of `quanserQ3`. -/
theorem quanserQ3_def : quanserQ3 = (5000 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by rfl

/-- LQR control weighting scalar $R_1 = 100$ in Section 5 (line 482). -/
def quanserR1 : ℝ := 100

/-- Definitional unfolding of `quanserR1`. -/
theorem quanserR1_def : quanserR1 = 100 := by rfl

/-- LQR control weighting scalar $R_2 = 1$ in Section 5 (line 482). -/
def quanserR2 : ℝ := 1

/-- Definitional unfolding of `quanserR2`. -/
theorem quanserR2_def : quanserR2 = 1 := by rfl

/-- LQR control weighting scalar $R_3 = 0.001$ in Section 5 (line 482). -/
def quanserR3 : ℝ := 0.001

/-- Definitional unfolding of `quanserR3`. -/
theorem quanserR3_def : quanserR3 = 0.001 := by rfl

private def quanserCol0 : Fin 4 → ℝ :=
  ![(3 / 1250 : ℝ), (3 / 1250 : ℝ), (12 / 25 : ℝ), (47 / 100 : ℝ)]

private def quanserCol1 : Fin 4 → ℝ :=
  ![(86619 / 12500000 : ℝ), (8551 / 1250000 : ℝ),
    (215927 / 500000 : ℝ), (10463 / 25000 : ℝ)]

private def quanserCol2 : Fin 4 → ℝ :=
  ![(34496517 / 3125000000 : ℝ), (27122443 / 2500000000 : ℝ),
    (98805139 / 250000000 : ℝ), (9603539 / 25000000 : ℝ)]

private def quanserCol3 : Fin 4 → ℝ :=
  ![(370828904999 / 25000000000000 : ℝ), (18229310241 / 1250000000000 : ℝ),
    (92064775073 / 250000000000 : ℝ), (18218999257 / 50000000000 : ℝ)]

private lemma mem_reachable_of_mem_reachable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {v : n → ℝ}
    (hv : v ∈ Matrix.reachableSubmodule A B) :
    A *ᵥ v ∈ Matrix.reachableSubmodule A B :=
  Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨v, hv, rfl⟩

/-- **Controllability of the Quanser QUBE-Servo 2 rotary inverted pendulum benchmark**
(Section 5, lines 461–476): the linearized discrete-time pair `(quanserA, quanserB)` satisfies
`Matrix.IsControllable quanserA quanserB`. -/
theorem isControllable_quanser : Matrix.IsControllable quanserA quanserB := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  have hb0 : quanserCol0 ∈ Matrix.reachableSubmodule quanserA quanserB := by
    have h := Matrix.mulVec_mem_reachableSubmodule quanserA quanserB (fun _ ↦ 1)
    convert h using 1
    ext i
    fin_cases i <;> simp [quanserCol0, quanserB, mulVec, dotProduct] <;> norm_num
  have hb1 : quanserCol1 ∈ Matrix.reachableSubmodule quanserA quanserB := by
    have h := mem_reachable_of_mem_reachable quanserA quanserB hb0
    convert h using 1
    ext i
    fin_cases i <;>
      simp [quanserCol0, quanserCol1, quanserA, mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  have hb2 : quanserCol2 ∈ Matrix.reachableSubmodule quanserA quanserB := by
    have h := mem_reachable_of_mem_reachable quanserA quanserB hb1
    convert h using 1
    ext i
    fin_cases i <;>
      simp [quanserCol1, quanserCol2, quanserA, mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  have hb3 : quanserCol3 ∈ Matrix.reachableSubmodule quanserA quanserB := by
    have h := mem_reachable_of_mem_reachable quanserA quanserB hb2
    convert h using 1
    ext i
    fin_cases i <;>
      simp [quanserCol2, quanserCol3, quanserA, mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  intro x
  let c0 : ℝ :=
    (21935969150000 / 1372762333 : ℝ) * x 0 +
      (-33952229019987237869610000 / 2072484754806627881987 : ℝ) * x 1 +
      (-193177090864030754000000 / 2072484754806627881987 : ℝ) * x 2 +
      (205961070813272284801300 / 2072484754806627881987 : ℝ) * x 3
  let c1 : ℝ :=
    (-69458750000000 / 1372762333 : ℝ) * x 0 +
      (107009348381381642855000000 / 2072484754806627881987 : ℝ) * x 1 +
      (289205452006054502500000 / 2072484754806627881987 : ℝ) * x 2 +
      (-306318003336752691600000 / 2072484754806627881987 : ℝ) * x 3
  let c2 : ℝ :=
    (72550000000000 / 1372762333 : ℝ) * x 0 +
      (-111659337346140687500000000 / 2072484754806627881987 : ℝ) * x 1 +
      (67239776893909000000000 / 2072484754806627881987 : ℝ) * x 2 +
      (-57797609976105000000000 / 2072484754806627881987 : ℝ) * x 3
  let c3 : ℝ :=
    (-25000000000000 / 1372762333 : ℝ) * x 0 +
      (38599779804390000000000000 / 2072484754806627881987 : ℝ) * x 1 +
      (-153890521281000000000000 / 2072484754806627881987 : ℝ) * x 2 +
      (152789556397200000000000 / 2072484754806627881987 : ℝ) * x 3
  have hx : x = c0 • quanserCol0 + c1 • quanserCol1 + c2 • quanserCol2 + c3 • quanserCol3 := by
    ext i
    fin_cases i <;>
      simp [c0, c1, c2, c3, quanserCol0, quanserCol1, quanserCol2, quanserCol3] <;>
      ring
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hb0) (Submodule.smul_mem _ _ hb1))
      (Submodule.smul_mem _ _ hb2))
    (Submodule.smul_mem _ _ hb3)

/-- Concrete open-loop-unstable 2-state single-input state transition matrix
$A = \begin{bmatrix} 3/2 & -1/4 \\ 1 & 0 \end{bmatrix}$ for intended-domain joint non-vacuity
verification of Theorems 1 and 2. -/
def benchmarkA2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 2 : ℝ), -(1 / 4 : ℝ)], ![(1 : ℝ), 0]]

/-- Concrete 2-state single-input matrix $B = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$. -/
def benchmarkB2 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![1], ![1]]

/-- Concrete positive-definite disturbance covariance $W = \mathrm{diag}(1/2, 1/2)$. -/
def benchmarkW2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- Concrete positive-definite inverse Lyapunov matrix $Y = I_2 = \mathrm{diag}(1, 1)$. -/
def benchmarkY2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(1 : ℝ), (1 : ℝ)]

/-- Concrete state-feedback synthesis variable $F = \begin{bmatrix} -1 & 1/4 \end{bmatrix}$. -/
def benchmarkF2 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![-(1 : ℝ), (1 / 4 : ℝ)]]

/-- Concrete anisotropic positive-definite preconditioning covariance
$\Sigma = \mathrm{diag}(1, 3/2)$. -/
def benchmarkSig2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(1 : ℝ), (3 / 2 : ℝ)]

/-- Concrete positive-definite coupling matrix $M = \mathrm{diag}(2, 2)$. -/
def benchmarkM2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(2 : ℝ), (2 : ℝ)]

/-- Step size $\alpha = 1/4$ for the 2-state intended-domain benchmark. -/
def benchmarkAlpha2 : ℝ := 1 / 4

/-- Contraction rate $\lambda = 1/2 \in (0, 1)$ for the 2-state intended-domain benchmark. -/
def benchmarkLambda2 : ℝ := 1 / 2

/-- The 2-state single-input pair `(benchmarkA2, benchmarkB2)` is controllable. -/
theorem isControllable_benchmark2 : Matrix.IsControllable benchmarkA2 benchmarkB2 := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hb0 : ![(1 : ℝ), 1] ∈ Matrix.reachableSubmodule benchmarkA2 benchmarkB2 := by
    have h := Matrix.pow_mul_mulVec_mem_reachableSubmodule benchmarkA2 benchmarkB2 0 (fun _ ↦ 1)
    convert h using 1
    ext i
    fin_cases i <;>
      simp [benchmarkA2, benchmarkB2, mulVec, dotProduct]
  have hb1 : ![(5 / 4 : ℝ), (1 : ℝ)] ∈ Matrix.reachableSubmodule benchmarkA2 benchmarkB2 := by
    have h := Matrix.pow_mul_mulVec_mem_reachableSubmodule benchmarkA2 benchmarkB2 1 (fun _ ↦ 1)
    convert h using 1
    ext i
    fin_cases i
    · simp [benchmarkA2, benchmarkB2, mulVec, dotProduct]
      norm_num
    · simp [benchmarkA2, benchmarkB2, mulVec, dotProduct]
  have hx :
      x = (-4 * x 0 + 5 * x 1) • ![(1 : ℝ), 1] + (4 * x 0 - 4 * x 1) • ![(5 / 4 : ℝ), 1] := by
    ext i
    fin_cases i <;> simp <;> ring
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb0) (Submodule.smul_mem _ _ hb1)

/-- The open-loop plant `benchmarkA2` is unstable (`¬ benchmarkA2.IsSchurStable`): the trajectory
starting from $x_0 = [2, 1]^\top$ remains bounded below by $1$ in the second coordinate. -/
theorem not_isSchurStable_benchmarkA2 : ¬ benchmarkA2.IsSchurStable := by
  let x₀ : Fin 2 → ℝ := ![(2 : ℝ), 1]
  have hinv : ∀ k : ℕ,
      1 ≤ ((benchmarkA2 ^ k) *ᵥ x₀) 1 ∧
        ((benchmarkA2 ^ k) *ᵥ x₀) 1 ≤ ((benchmarkA2 ^ k) *ᵥ x₀) 0 := by
    intro k
    induction k with
    | zero =>
      simp [x₀]
    | succ k ih =>
      have hstep : (benchmarkA2 ^ (k + 1)) *ᵥ x₀ = benchmarkA2 *ᵥ ((benchmarkA2 ^ k) *ᵥ x₀) := by
        rw [pow_succ', mulVec_mulVec]
      rw [hstep]
      have h0 : (benchmarkA2 *ᵥ ((benchmarkA2 ^ k) *ᵥ x₀)) 0 =
          (3 / 2 : ℝ) * ((benchmarkA2 ^ k) *ᵥ x₀) 0 -
            (1 / 4 : ℝ) * ((benchmarkA2 ^ k) *ᵥ x₀) 1 := by
        simp [benchmarkA2, mulVec, dotProduct, Fin.sum_univ_two]
        ring
      have h1 : (benchmarkA2 *ᵥ ((benchmarkA2 ^ k) *ᵥ x₀)) 1 = ((benchmarkA2 ^ k) *ᵥ x₀) 0 := by
        simp [benchmarkA2, mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1]
      exact ⟨by linarith, by linarith⟩
  intro hstable
  rw [Matrix.isSchurStable_iff] at hstable
  have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M *ᵥ x₀) 1) := by
    have hfun : (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M *ᵥ x₀) 1) =
        fun M ↦ M 1 0 * x₀ 0 + M 1 1 * x₀ 1 := by
      funext M
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [hfun]
    fun_prop
  have hlim : Tendsto (fun k : ℕ ↦ ((benchmarkA2 ^ k) *ᵥ x₀) 1) atTop (𝓝 0) := by
    simpa [Function.comp_def, zero_mulVec] using (hcont.tendsto 0).comp hstable
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun k ↦ (hinv k).1
  linarith

/-- Positive definiteness of `benchmarkW2`. -/
theorem posDef_benchmarkW2 : benchmarkW2.PosDef := by
  rw [benchmarkW2, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- Positive definiteness of `benchmarkY2`. -/
theorem posDef_benchmarkY2 : benchmarkY2.PosDef := by
  rw [benchmarkY2, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- Positive definiteness of `benchmarkSig2`. -/
theorem posDef_benchmarkSig2 : benchmarkSig2.PosDef := by
  rw [benchmarkSig2, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- Positive definiteness of `benchmarkM2`. -/
theorem posDef_benchmarkM2 : benchmarkM2.PosDef := by
  rw [benchmarkM2, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- The 2-state single-input benchmark tuple
`(benchmarkY2, benchmarkF2, benchmarkSig2, benchmarkM2)` is a feasible solution to all four
conditions (17a)–(17d) of Theorem 1 (`IsNaturalGdLmiSolution`). -/
theorem isNaturalGdLmiSolution_benchmark2 :
    IsNaturalGdLmiSolution benchmarkA2 benchmarkB2 benchmarkW2 benchmarkAlpha2 benchmarkLambda2
      benchmarkY2 benchmarkF2 benchmarkSig2 benchmarkM2 := by
  have hY1 : benchmarkY2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [benchmarkY2]
  have hYinv : benchmarkY2⁻¹ = 1 := by rw [hY1, inv_one]
  rw [isNaturalGdLmiSolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hY1, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchmarkA2, benchmarkB2, benchmarkF2, benchmarkSig2, benchmarkAlpha2] <;>
      norm_num
  · rw [posSemidef_stabilityLMIBlock_iff posDef_benchmarkY2]
    have hdiag :
        benchmarkLambda2 • benchmarkY2 -
            (benchmarkY2 - (2 * benchmarkAlpha2) • benchmarkSig2)ᵀ * benchmarkY2⁻¹ *
              (benchmarkY2 - (2 * benchmarkAlpha2) • benchmarkSig2) =
          Matrix.diagonal ![(1 / 4 : ℝ), (7 / 16 : ℝ)] := by
      rw [hYinv, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [benchmarkLambda2, benchmarkY2, benchmarkAlpha2, benchmarkSig2,
          Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  · rw [posSemidef_covarianceLMIBlock_iff posDef_benchmarkM2]
    have hMinv : benchmarkM2⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), (1 / 2 : ℝ)] := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [benchmarkM2, Matrix.mul_apply, Fin.sum_univ_two]
    have hdiag :
        benchmarkSig2 - benchmarkW2 -
            (benchmarkY2 - (2 * benchmarkAlpha2) • benchmarkSig2) * benchmarkM2⁻¹ *
              (benchmarkY2 - (2 * benchmarkAlpha2) • benchmarkSig2)ᵀ =
          Matrix.diagonal ![(3 / 8 : ℝ), (31 / 32 : ℝ)] := by
      rw [hMinv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [benchmarkSig2, benchmarkW2, benchmarkY2, benchmarkAlpha2,
          Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  · rw [posSemidef_couplingLMIBlock_iff posDef_benchmarkSig2]
    have hSiginv : benchmarkSig2⁻¹ = Matrix.diagonal ![(1 : ℝ), (2 / 3 : ℝ)] := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [benchmarkSig2, Matrix.mul_apply, Fin.sum_univ_two]
    have hdiag :
        benchmarkM2 - benchmarkY2 * benchmarkSig2⁻¹ * benchmarkY2ᵀ =
          Matrix.diagonal ![(1 : ℝ), (4 / 3 : ℝ)] := by
      rw [hY1, Matrix.one_mul, transpose_one, Matrix.mul_one, hSiginv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [benchmarkM2] <;>
        norm_num
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num

/-- **Intended-domain joint non-vacuity of Theorems 1 and 2**: there exists a concrete 2-state
single-input controllable open-loop-unstable LTI system (`¬ A.IsSchurStable`) with
positive-definite noise covariance $W \succ 0$ and a feasible quadruple $(Y, F, \Sigma, M)$
satisfying all hypotheses and conclusions of Theorem 1 and Theorem 2 simultaneously (with
$\rho(\Sigma P)$ expressed via Mathlib's canonical `spectralRadius ℂ` on the existentially bound
matrices $Y$ and $\Sigma$). -/
theorem exists_intendedDomain_naturalGdLmiSolution :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (W Y : Matrix (Fin 2) (Fin 2) ℝ) (F : Matrix (Fin 1) (Fin 2) ℝ)
      (Sig M : Matrix (Fin 2) (Fin 2) ℝ) (α lam : ℝ),
      Matrix.IsControllable A B ∧
        ¬ A.IsSchurStable ∧
        W.PosDef ∧ Y.PosDef ∧ Sig.PosDef ∧ M.PosDef ∧
        0 < α ∧ 0 < lam ∧ lam < 1 ∧
        IsNaturalGdLmiSolution A B W α lam Y F Sig M ∧
        IsLambdaContractive lam (lyapunovMatrix Y) (A + B * feedbackGain F Y) ∧
        (A + B * feedbackGain F Y).IsSchurStable ∧
        α < 1 / (spectralRadius ℂ ((Sig * lyapunovMatrix Y).map Complex.ofRealHom)).toReal := by
  have hα : 0 < benchmarkAlpha2 := by norm_num [benchmarkAlpha2]
  have hlam0 : 0 < benchmarkLambda2 := by norm_num [benchmarkLambda2]
  have hlam1 : benchmarkLambda2 < 1 := by norm_num [benchmarkLambda2]
  have h1 :=
    theorem1_natural_gd_control posDef_benchmarkW2 hα hlam1 isNaturalGdLmiSolution_benchmark2
  have h2 :=
    alpha_mem_Ioo_of_isNaturalGdLmiSolution posDef_benchmarkW2 hα hlam1
      isNaturalGdLmiSolution_benchmark2
  exact ⟨benchmarkA2, benchmarkB2, benchmarkW2, benchmarkY2, benchmarkF2, benchmarkSig2,
    benchmarkM2, benchmarkAlpha2, benchmarkLambda2, isControllable_benchmark2,
    not_isSchurStable_benchmarkA2, posDef_benchmarkW2, h1.1, h1.2.1, h1.2.2.1,
    hα, hlam0, hlam1, isNaturalGdLmiSolution_benchmark2,
    h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h2.2⟩

end QuanserBenchmarkAndNonVacuity

end

end Papers.arxiv_2503_06070
