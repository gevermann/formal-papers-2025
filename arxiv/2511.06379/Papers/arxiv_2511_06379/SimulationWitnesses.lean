module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, John Paul Strachan, Christian
   Ebenbauer, "A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse
   Communication", arXiv:2511.06379 (v1), https://arxiv.org/abs/2511.06379v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06379.StabilityAnalysis

/-!
# Simulation Non-Vacuity Witnesses (`04-simulation.tex`)

Concrete joint non-vacuity witnesses for the three-agent distributed quadratic optimization
simulation in Weber, Strachan, and Ebenbauer (`arXiv:2511.06379v1`, `04-simulation.tex`), all
proved under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.arxiv_2511_06379.simDim`, `agentCoordToFin6`, `simQMatrix`, `simQVec`, `simQ`,
  `simq`: agent dimensions $(3, 2, 1)$ and the $6 \times 6$ non-diagonally-dominant SPD matrix
  $Q$ and linear vector $q$.
- `Papers.arxiv_2511_06379.posDef_simQ`: positive definiteness of `simQ` via exact rational
  $L D L^\top$ decomposition.
- `Papers.arxiv_2511_06379.simulation_zero_drift_witness` and
  `Papers.arxiv_2511_06379.simulation_unstable_drift_witness`: concrete joint witnesses for
  `mean_square_exponential_stability_zero_drift` ($a \equiv 0$) and
  `practical_exponential_stability_ms` ($a \equiv 1$, $\gamma = 1$) on
  `piUnitExpSeqLaw (CommEdge (Fin 3))`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2511_06379

private lemma distGDEquilibrium_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) : distGDEquilibrium Q 0 = 0 := by
  refine distGDState_ext (fun i ↦ ?_) (fun e ↦ ?_) <;>
    (simp only [primalPart_distGDEquilibrium, primalPart_zero, copyPart_distGDEquilibrium,
      copyPart_zero, quadraticMinimizer_def, Matrix.mulVec_zero, neg_zero]; ext k; simp)

private lemma lt_coe_of_toNNReal_add_one_le {r : ℝ} {x : ℝ≥0} (h : Real.toNNReal r + 1 ≤ x) :
    r < (x : ℝ) := by
  have : (Real.toNNReal r : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast h
  linarith [Real.le_coe_toNNReal r]

section SimulationWitnesses

/-- Agent dimensions $(d_0, d_1, d_2) = (3, 2, 1)$ (`04-simulation.tex`). -/
def simDim : Fin 3 → ℕ := ![3, 2, 1]

/-- Canonical bijection identifying `AgentCoord (Fin 3) simDim` with `Fin 6`. -/
def agentCoordToFin6 : AgentCoord (Fin 3) simDim ≃ Fin 6 where
  toFun | ⟨0, k⟩ => ⟨k.1, by have := k.2; simp [simDim] at this; omega⟩
        | ⟨1, k⟩ => ⟨3 + k.1, by have := k.2; simp [simDim] at this; omega⟩
        | ⟨2, k⟩ => ⟨5 + k.1, by have := k.2; simp [simDim] at this; omega⟩
  invFun | 0 => ⟨0, ⟨0, by simp [simDim]⟩⟩ | 1 => ⟨0, ⟨1, by simp [simDim]⟩⟩
         | 2 => ⟨0, ⟨2, by simp [simDim]⟩⟩ | 3 => ⟨1, ⟨0, by simp [simDim]⟩⟩
         | 4 => ⟨1, ⟨1, by simp [simDim]⟩⟩ | 5 => ⟨2, ⟨0, by simp [simDim]⟩⟩
  left_inv | ⟨0, ⟨k, hk⟩⟩ => by change k < 3 at hk; interval_cases k <;> rfl
           | ⟨1, ⟨k, hk⟩⟩ => by change k < 2 at hk; interval_cases k <;> rfl
           | ⟨2, ⟨k, hk⟩⟩ => by change k < 1 at hk; interval_cases k; rfl
  right_inv i := by fin_cases i <;> rfl

/-- Exact $6 \times 6$ non-diagonally-dominant SPD matrix $Q$ (`04-simulation.tex:5-12`). -/
def simQMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 0 | 0, 5 => 2
    | 1, 0 => 2 | 1, 1 => 5 | 1, 2 => 2 | 1, 3 => 0 | 1, 4 => 2 | 1, 5 => 1
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 6 | 2, 3 => 3 | 2, 4 => 1 | 2, 5 => 0
    | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 3 | 3, 3 => 4 | 3, 4 => 2 | 3, 5 => 1
    | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 5 | 4, 5 => 2
    | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 0 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 4

/-- Exact 6-dimensional linear vector $q = (-9, -15, -22, -12, -10, -5)^\top$. -/
def simQVec : Fin 6 → ℝ :=
  fun i ↦ match i with | 0 => -9 | 1 => -15 | 2 => -22 | 3 => -12 | 4 => -10 | 5 => -5

/-- Simulation objective matrix $Q$ indexed by `AgentCoord (Fin 3) simDim`. -/
def simQ : Matrix (AgentCoord (Fin 3) simDim) (AgentCoord (Fin 3) simDim) ℝ :=
  Matrix.of fun p₁ p₂ ↦ simQMatrix (agentCoordToFin6 p₁) (agentCoordToFin6 p₂)

/-- Simulation linear objective vector $q$ indexed by `AgentCoord (Fin 3) simDim`. -/
def simq : AgentCoord (Fin 3) simDim → ℝ := fun p ↦ simQVec (agentCoordToFin6 p)

private lemma sq_zero_of_mul_le (c : ℝ) {x : ℝ} (hc : 0 < c) (h : c * x ^ 2 ≤ 0) : x = 0 :=
  sq_eq_zero_iff.mp ((mul_eq_zero.mp (le_antisymm h (by positivity))).resolve_left hc.ne')

private lemma posDef_simQMatrix : simQMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [simQMatrix], fun v hv ↦ ?_⟩
  set u₅ := v 5; set u₄ := v 4 + (29 / 43 : ℝ) * v 5
  set u₃ := v 3 + (25 / 24 : ℝ) * v 4 + (65 / 168 : ℝ) * v 5
  set u₂ := v 2 + (47 / 83 : ℝ) * v 3 + (4 / 83 : ℝ) * v 4 - (8 / 83 : ℝ) * v 5
  set u₁ := v 1 + (3 / 8 : ℝ) * v 2 - (1 / 8 : ℝ) * v 3 + (1 / 2 : ℝ) * v 4
  set u₀ := v 0 + (1 / 2 : ℝ) * v 1 + (1 / 4 : ℝ) * v 2 + (1 / 4 : ℝ) * v 3 + (1 / 2 : ℝ) * v 5
  rw [show star v ⬝ᵥ simQMatrix *ᵥ v = 4 * u₀ ^ 2 + 4 * u₁ ^ 2 + (83 / 16 : ℝ) * u₂ ^ 2 +
      (168 / 83 : ℝ) * u₃ ^ 2 + (43 / 24 : ℝ) * u₄ ^ 2 + (552 / 301 : ℝ) * u₅ ^ 2 by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_six, simQMatrix,
      Matrix.of_apply]; ring]
  refine lt_of_le_of_ne (by positivity) fun hz ↦ ?_
  have hz' := hz.symm; have := sq_nonneg u₀; have := sq_nonneg u₁; have := sq_nonneg u₂
  have := sq_nonneg u₃; have := sq_nonneg u₄; have := sq_nonneg u₅
  have hu0 : u₀ = 0 := sq_zero_of_mul_le 4 (by norm_num) (by linarith)
  have hu1 : u₁ = 0 := sq_zero_of_mul_le 4 (by norm_num) (by linarith)
  have hu2 : u₂ = 0 := sq_zero_of_mul_le (83 / 16) (by norm_num) (by linarith)
  have hu3 : u₃ = 0 := sq_zero_of_mul_le (168 / 83) (by norm_num) (by linarith)
  have hu4 : u₄ = 0 := sq_zero_of_mul_le (43 / 24) (by norm_num) (by linarith)
  have hu5 : u₅ = 0 := sq_zero_of_mul_le (552 / 301) (by norm_num) (by linarith)
  dsimp only [u₀, u₁, u₂, u₃, u₄, u₅] at hu0 hu1 hu2 hu3 hu4 hu5
  exact hv (funext fun
    | 0 => by change v 0 = 0; linarith
    | 1 => by change v 1 = 0; linarith
    | 2 => by change v 2 = 0; linarith
    | 3 => by change v 3 = 0; linarith
    | 4 => by change v 4 = 0; linarith
    | 5 => by change v 5 = 0; exact hu5)

/-- Positive definiteness of `simQ` via exact rational $L D L^\top$ decomposition. -/
theorem posDef_simQ : simQ.PosDef := posDef_simQMatrix.submatrix agentCoordToFin6.injective

/-- Joint non-vacuity witness for `mean_square_exponential_stability_zero_drift` (`a ≡ 0`,
Experiment 1 of `04-simulation.tex`) on `piUnitExpSeqLaw (CommEdge (Fin 3))`. -/
theorem simulation_zero_drift_witness :
    ∃ (lam₀ : ℝ≥0) (β : ℝ), 0 < β ∧ ∀ lam : ℝ≥0, lam₀ ≤ lam →
      IsGPUESMSWith (piUnitExpSeqLaw (CommEdge (Fin 3)))
        (distGDFlow simQ simq (fun _ _ ↦ 0)
          (piPoissonCountingProcess (fun _ : CommEdge (Fin 3) ↦ lam)))
        (distGDEquilibrium simQ simq) ((2 * 3 + 2) ^ 2) β 0 := by
  have _hne : Nonempty (AgentCoord (Fin 3) simDim) := ⟨⟨0, ⟨0, by simp [simDim]⟩⟩⟩
  obtain ⟨_, _, _, hb⟩ := mean_square_exponential_stability_zero_drift.{0, 0, 0} posDef_simQ simq
  have hβ₀ := posDef_simQ.minEigenvalue_pos; obtain ⟨lamD, _, hstab⟩ := hb hβ₀ (by linarith)
  refine ⟨Real.toNNReal lamD + 1, posDef_simQ.isHermitian.minEigenvalue, hβ₀, fun lam hlam ↦ ?_⟩
  simpa using hstab (isFilteredIndepPoisson_piPoissonCountingProcess _)
    fun _ ↦ lt_coe_of_toNNReal_add_one_le hlam

/-- Joint non-vacuity witness for `practical_exponential_stability_ms` (`a ≡ 1, γ = 1`,
`β = λ_min(simQ)`, Experiment 2) on `piUnitExpSeqLaw (CommEdge (Fin 3))`. -/
theorem simulation_unstable_drift_witness :
    let _ : Nonempty (AgentCoord (Fin 3) simDim) := ⟨⟨0, ⟨0, by simp [simDim]⟩⟩⟩
    ∃ (lamS lamD : ℝ≥0), lamS ≤ lamD ∧
      (∀ lam : ℝ≥0, lamS ≤ lam →
        ∃ β > 0, IsGPUESMSWith (piUnitExpSeqLaw (CommEdge (Fin 3)))
          (distGDFlow simQ simq (fun _ _ ↦ 1)
            (piPoissonCountingProcess (fun _ : CommEdge (Fin 3) ↦ lam)))
          (distGDEquilibrium simQ simq) ((2 * 3 + 2) ^ 2) β 1) ∧
      (∀ lam : ℝ≥0, lamD ≤ lam →
        IsGPUESMSWith (piUnitExpSeqLaw (CommEdge (Fin 3)))
          (distGDFlow simQ simq (fun _ _ ↦ 1)
            (piPoissonCountingProcess (fun _ : CommEdge (Fin 3) ↦ lam)))
          (distGDEquilibrium simQ simq) ((2 * 3 + 2) ^ 2)
          posDef_simQ.isHermitian.minEigenvalue 1) := by
  let _ : Nonempty (AgentCoord (Fin 3) simDim) := ⟨⟨0, ⟨0, by simp [simDim]⟩⟩⟩
  obtain ⟨lamS_r, _, ha_part, hb_part⟩ :=
    practical_exponential_stability_ms.{0, 0, 0} posDef_simQ simq (fun _ ↦ 1) zero_lt_one
  have hβ₀ := posDef_simQ.minEigenvalue_pos
  obtain ⟨lamD_r, hSD, hstab_b⟩ := hb_part hβ₀ (by linarith)
  have hbd : ∀ (_ : CommEdge (Fin 3)) (_ : ℝ), |(1 : ℝ)| ≤ 1 := fun _ _ ↦ by norm_num
  refine ⟨Real.toNNReal lamS_r + 1, Real.toNNReal lamD_r + 1,
    add_le_add (Real.toNNReal_le_toNNReal hSD) le_rfl, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · obtain ⟨β, hβ_pos, hres⟩ := ha_part (fun _ ↦ continuous_const) hbd
      (isFilteredIndepPoisson_piPoissonCountingProcess _) fun _ ↦
      lt_coe_of_toNNReal_add_one_le hlam
    exact ⟨β, hβ_pos, by simpa using hres⟩
  · simpa using hstab_b (fun _ ↦ continuous_const) hbd
      (isFilteredIndepPoisson_piPoissonCountingProcess _) fun _ ↦
      lt_coe_of_toNNReal_add_one_le hlam

end SimulationWitnesses

end Papers.arxiv_2511_06379
