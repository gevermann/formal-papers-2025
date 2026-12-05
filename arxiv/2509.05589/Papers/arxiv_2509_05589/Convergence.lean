module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Watanjeet Singh, Sumit Chandok,
   "Convergence analysis for pseudo-monotone variational inequality problem involving
   projections onto a moving ball", arXiv:2509.05589v1, https://arxiv.org/abs/2509.05589v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Papers.arxiv_2509_05589.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Sequences

/-!
# Moving-Ball Iterative Algorithm and Convergence Analysis

This module formalizes Section 3 of Watanjeet Singh and Sumit Chandok, *"Convergence analysis for
pseudo-monotone variational inequality problem involving projections onto a moving ball"*,
`arXiv:2509.05589v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_05589.trialY`, `Papers.arxiv_2509_05589.lineSearchCond`,
  `Papers.arxiv_2509_05589.lineSearchExp`, `Papers.arxiv_2509_05589.lineSearchStep`,
  `Papers.arxiv_2509_05589.stepY`, `Papers.arxiv_2509_05589.stepD`,
  `Papers.arxiv_2509_05589.stepRho`, `Papers.arxiv_2509_05589.algoStep`,
  `Papers.arxiv_2509_05589.algoX`, `Papers.arxiv_2509_05589.algoK`,
  `Papers.arxiv_2509_05589.algoLambda`, `Papers.arxiv_2509_05589.algoY`,
  `Papers.arxiv_2509_05589.algoD`, `Papers.arxiv_2509_05589.algoRho`: Algorithm 3.1 operators
  and generated iterate sequences.
- `Papers.arxiv_2509_05589.algoX_mem_feasibleSet`,
  `Papers.arxiv_2509_05589.algoY_mem_movingBall`,
  `Papers.arxiv_2509_05589.algoY_mem_feasibleSet`,
  `Papers.arxiv_2509_05589.algoX_succ_mem_movingBall`,
  `Papers.arxiv_2509_05589.algoX_succ_eq_nearestPointProj`,
  `Papers.arxiv_2509_05589.algoY_mem_viSolSet_of_eq`,
  `Papers.arxiv_2509_05589.algoX_eq_of_le_of_eq`: recursive feasibility, stopping soundness, and
  stationarity.
- `Papers.arxiv_2509_05589.exists_lineSearchCond`, `Papers.arxiv_2509_05589.isLeast_algoK`,
  `Papers.arxiv_2509_05589.algoLambda_norm_sub_le`,
  `Papers.arxiv_2509_05589.min_le_algoLambda_and_le_sigma`,
  `Papers.arxiv_2509_05589.algoD_eq_zero_iff`,
  `Papers.arxiv_2509_05589.movingBallRadius_algoX_pos`, `Papers.arxiv_2509_05589.algoY_eq_ite`,
  `Papers.arxiv_2509_05589.algoX_succ_eq_ite`, `Papers.arxiv_2509_05589.algoRho_ge`,
  `Papers.arxiv_2509_05589.algoRho_pos`, `Papers.arxiv_2509_05589.algoRho_le`: Remark 3.1(a)–(d)
  and Lemma 3.1 bounds.
- `Papers.arxiv_2509_05589.movingBallProjScale`, `Papers.arxiv_2509_05589.algoScale`,
  `Papers.arxiv_2509_05589.norm_algoX_succ_sub_sq_le`,
  `Papers.arxiv_2509_05589.norm_algoX_succ_sub_sq_le_unscaled_of_mem_movingBall`,
  `Papers.arxiv_2509_05589.exists_counterexample_algoX_succ_sub_sq_unscaled`,
  `Papers.arxiv_2509_05589.isFejerMonotone_algoX`,
  `Papers.arxiv_2509_05589.exists_algoScale_le`,
  `Papers.arxiv_2509_05589.summable_norm_algoX_sub_algoY_sq`,
  `Papers.arxiv_2509_05589.tendsto_norm_algoX_sub_algoY_zero`,
  `Papers.arxiv_2509_05589.exists_mem_viSolSet_and_tendsto_algoX`: Lemma 3.2, 2D counterexample,
  Fejér monotonicity, and Theorem 3.2 full-sequence convergence.

## Source correspondence

- Assumptions `(A1)`–`(A4)` (`watarxv1.tex`, lines 156–166): 1-to-1 theorem hypotheses.
- Algorithm 3.1 & Equations `(3.1)`–`(3.2)` (`\label{line search}`, lines
  169–199): `trialY` through `algoRho`, `algoY_mem_viSolSet_of_eq`, `algoX_eq_of_le_of_eq`.
- Remark 3.1(a)–(d) (`\label{remarks1a}`, lines 201–225): `algoD_eq_zero_iff`,
  `exists_lineSearchCond`, `isLeast_algoK`, `min_le_algoLambda_and_le_sigma`,
  `movingBallRadius_algoX_pos`, `algoY_eq_ite`, `algoX_succ_eq_ite`.
- Lemma 3.1 & Lemma 3.2: `algoRho_ge`, `algoRho_pos`,
  `algoRho_le`, `norm_algoX_succ_sub_sq_le`, `norm_algoX_succ_sub_sq_le_unscaled_of_mem_movingBall`.
- Theorem 3.2 (`watarxv1.tex`, lines 308–393): `isFejerMonotone_algoX`,
  `summable_norm_algoX_sub_algoY_sq`, `tendsto_norm_algoX_sub_algoY_zero`,
  `exists_mem_viSolSet_and_tendsto_algoX`.

## Formalization Notes

In the proof of Lemma 3.2 (`\label{lem3.2}`, `arXiv:2509.05589v1`, line 261), Lemma 2.1(ii) is
applied to `x_{n+1} = P_{B(x_n)}(x_n - γ λ_n ρ_n A(y_n))` anchored at `x* ∈ VI(C, A)`. Since
`x* ∈ C` need not lie in `B(x_n) ⊆ C`, the unscaled coefficient `1` can fail when `x* ∉ B(x_n)` and
`x_n - γ λ_n ρ_n A(y_n) ∉ B(x_n)` (`exists_counterexample_algoX_succ_sub_sq_unscaled`). Strong
convexity of the moving-ball quadratic yields the repaired factor `1 / (1 + algoScale ... k)` in
`norm_algoX_succ_sub_sq_le`, uniformly bounded below along the trajectory (`exists_algoScale_le`),
preserving Theorem 3.2 (`exists_mem_viSolSet_and_tendsto_algoX`) under the verbatim hypotheses.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2509_05589

/-! ### Moving-Ball Extragradient Operators and Iterate Sequences -/

section AlgorithmDefs

variable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
  (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- Trial projection `P_{B(x)}(x - λ • A x)` onto the moving ball at `x` for step size `λ`. -/
noncomputable def trialY (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Metric.nearestPointProj (movingBall f Lf x) (x - lam • A x)
/-- Definitional formula for `trialY`. -/
theorem trialY_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    trialY f Lf A lam x = Metric.nearestPointProj (movingBall f Lf x) (x - lam • A x) := rfl

/-- Armijo-type line-search condition `(σ * δ ^ k) * ‖A x - A (trialY ... x)‖ ≤ μ * ‖x - trialY‖`
at exponent `k : ℕ`. -/
def lineSearchCond (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Prop :=
  (σ * δ ^ k) * ‖A x - A (trialY f Lf A (σ * δ ^ k) x)‖ ≤ μ * ‖x - trialY f Lf A (σ * δ ^ k) x‖
/-- Definitional equality for `lineSearchCond`. -/
theorem lineSearchCond_def (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    lineSearchCond f Lf A μ δ σ x k = ((σ * δ ^ k) * ‖A x - A (trialY f Lf A (σ * δ ^ k) x)‖ ≤
      μ * ‖x - trialY f Lf A (σ * δ ^ k) x‖) := rfl
/-- Pointwise logical equivalence unfolding `lineSearchCond`. -/
@[simp, grind =]
theorem lineSearchCond_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {μ δ σ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {k : ℕ} :
    lineSearchCond f Lf A μ δ σ x k ↔ (σ * δ ^ k) * ‖A x - A (trialY f Lf A (σ * δ ^ k) x)‖ ≤
      μ * ‖x - trialY f Lf A (σ * δ ^ k) x‖ := Iff.rfl

/-- Smallest nonnegative integer `k` satisfying `lineSearchCond f Lf A μ δ σ x k`. -/
noncomputable def lineSearchExp (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  sInf {k : ℕ | lineSearchCond f Lf A μ δ σ x k}
/-- Definitional formula for `lineSearchExp`. -/
theorem lineSearchExp_def (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lineSearchExp f Lf A μ δ σ x = sInf {k : ℕ | lineSearchCond f Lf A μ δ σ x k} := rfl

/-- Selected Armijo step size `σ * δ ^ lineSearchExp f Lf A μ δ σ x`. -/
noncomputable def lineSearchStep (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  σ * δ ^ lineSearchExp f Lf A μ δ σ x
/-- Definitional formula for `lineSearchStep`. -/
theorem lineSearchStep_def (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lineSearchStep f Lf A μ δ σ x = σ * δ ^ lineSearchExp f Lf A μ δ σ x := rfl

/-- Extragradient intermediate point `y = P_{B(x)}(x - lineSearchStep ... x • A x)`. -/
noncomputable def stepY (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Metric.nearestPointProj (movingBall f Lf x) (x - lineSearchStep f Lf A μ δ σ x • A x)
/-- Definitional formula for `stepY`. -/
theorem stepY_def (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stepY f Lf A μ δ σ x =
      Metric.nearestPointProj (movingBall f Lf x) (x - lineSearchStep f Lf A μ δ σ x • A x) := rfl

/-- Projection-contraction search direction `d = x - y - λ • (A x - A y)` at `x`. -/
noncomputable def stepD (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - stepY f Lf A μ δ σ x - lineSearchStep f Lf A μ δ σ x • (A x - A (stepY f Lf A μ δ σ x))
/-- Definitional formula for `stepD`. -/
theorem stepD_def (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stepD f Lf A μ δ σ x = x - stepY f Lf A μ δ σ x -
      lineSearchStep f Lf A μ δ σ x • (A x - A (stepY f Lf A μ δ σ x)) := rfl

/-- Contraction weight `ρ = ⟪x - y, d⟫_ℝ / ‖d‖ ^ 2` at `x`. -/
noncomputable def stepRho (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ (x - stepY f Lf A μ δ σ x) (stepD f Lf A μ δ σ x) / ‖stepD f Lf A μ δ σ x‖ ^ 2
/-- Definitional formula for `stepRho`. -/
theorem stepRho_def (μ δ σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stepRho f Lf A μ δ σ x =
      inner ℝ (x - stepY f Lf A μ δ σ x) (stepD f Lf A μ δ σ x) / ‖stepD f Lf A μ δ σ x‖ ^ 2 := rfl

/-- One-step moving-ball projection-contraction update map, fixing `x` when `stepY ... x = x` and
otherwise projecting `x - (γ * λ * ρ) • A y` onto `movingBall f Lf x`. -/
noncomputable def algoStep (μ δ σ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if stepY f Lf A μ δ σ x = x then x
    else Metric.nearestPointProj (movingBall f Lf x)
      (x - (γ * lineSearchStep f Lf A μ δ σ x * stepRho f Lf A μ δ σ x) • A (stepY f Lf A μ δ σ x))
/-- Definitional formula for `algoStep`. -/
theorem algoStep_def (μ δ σ γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    algoStep f Lf A μ δ σ γ x = (by
      classical
      exact if stepY f Lf A μ δ σ x = x then x
        else Metric.nearestPointProj (movingBall f Lf x)
          (x - (γ * lineSearchStep f Lf A μ δ σ x * stepRho f Lf A μ δ σ x) •
            A (stepY f Lf A μ δ σ x))) := rfl

/-- Iterate sequence `x_k` (`k : ℕ`, starting at `x_0 = x₁`) generated by `algoStep`. -/
noncomputable def algoX (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₁
  | k + 1 => algoStep f Lf A μ δ σ γ (algoX μ δ σ γ x₁ k)
/-- Case-split characterization of `algoX`. -/
theorem algoX_def (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algoX f Lf A μ δ σ γ x₁ k = match k with
      | 0 => x₁
      | m + 1 => algoStep f Lf A μ δ σ γ (algoX f Lf A μ δ σ γ x₁ m) := by cases k <;> rfl
/-- Initial iterate `algoX ... 0 = x₁`. -/
@[simp, grind =]
theorem algoX_zero (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    algoX f Lf A μ δ σ γ x₁ 0 = x₁ := rfl
/-- Recursive step `algoX ... (k + 1) = algoStep ... (algoX ... k)`. -/
@[simp, grind =]
theorem algoX_succ (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algoX f Lf A μ δ σ γ x₁ (k + 1) = algoStep f Lf A μ δ σ γ (algoX f Lf A μ δ σ γ x₁ k) := rfl

/-- Sequence of line-search exponents `k_n` along `algoX`. -/
noncomputable def algoK (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℕ :=
  lineSearchExp f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k)
/-- Function-level definitional formula for `algoK`. -/
theorem algoK_def (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    algoK f Lf A μ δ σ γ x₁ = fun k ↦ lineSearchExp f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) := rfl
/-- Pointwise evaluation formula for `algoK`. -/
@[simp, grind =]
theorem algoK_apply (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algoK f Lf A μ δ σ γ x₁ k = lineSearchExp f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) := rfl

/-- Sequence of Armijo step sizes `λ_k = σ * δ ^ k_k` along `algoX`. -/
noncomputable def algoLambda (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  lineSearchStep f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k)
/-- Function-level definitional formula for `algoLambda`. -/
theorem algoLambda_def (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    algoLambda f Lf A μ δ σ γ x₁ =
      fun k ↦ lineSearchStep f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) := rfl
/-- Pointwise evaluation formula for `algoLambda`. -/
@[simp, grind =]
theorem algoLambda_apply (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algoLambda f Lf A μ δ σ γ x₁ k = lineSearchStep f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) := rfl

/-- Sequence of intermediate projections `y_k = P_{B(x_k)}(x_k - λ_k • A(x_k))` along `algoX`. -/
noncomputable def algoY (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) := stepY f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k)
/-- Function-level definitional formula for `algoY`. -/
theorem algoY_def (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    algoY f Lf A μ δ σ γ x₁ = fun k ↦ stepY f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) := rfl
/-- Pointwise evaluation formula for `algoY`. -/
@[simp, grind =]
theorem algoY_apply (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algoY f Lf A μ δ σ γ x₁ k = stepY f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) := rfl

/-- Sequence of search directions `d_k = x_k - y_k - λ_k • (A x_k - A y_k)` along `algoX`. -/
noncomputable def algoD (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) := stepD f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k)
/-- Function-level definitional formula for `algoD`. -/
theorem algoD_def (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    algoD f Lf A μ δ σ γ x₁ = fun k ↦ stepD f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) := rfl
/-- Pointwise evaluation formula for `algoD`. -/
@[simp, grind =]
theorem algoD_apply (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algoD f Lf A μ δ σ γ x₁ k = stepD f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) := rfl

/-- Sequence of contraction weights `ρ_k = ⟪x_k - y_k, d_k⟫_ℝ / ‖d_k‖ ^ 2` along `algoX`. -/
noncomputable def algoRho (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  stepRho f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k)
/-- Function-level definitional formula for `algoRho`. -/
theorem algoRho_def (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    algoRho f Lf A μ δ σ γ x₁ = fun k ↦ stepRho f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) := rfl
/-- Pointwise evaluation formula for `algoRho`. -/
@[simp, grind =]
theorem algoRho_apply (μ δ σ γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algoRho f Lf A μ δ σ γ x₁ k = stepRho f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) := rfl

end AlgorithmDefs

/-! ### Recursive Feasibility, Stopping Soundness, and Line-Search Properties -/

section FeasibilityAndRemarks

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L μ δ σ γ : ℝ}
  {x₁ : EuclideanSpace ℝ (Fin n)}

/-- One-step invariance of `feasibleSet f` under `algoStep`. -/
private theorem algoStep_mem_feasibleSet {x : EuclideanSpace ℝ (Fin n)}
    (hf_diff : ContDiff ℝ 1 f) (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hx : x ∈ feasibleSet f) : algoStep f Lf A μ δ σ γ x ∈ feasibleSet f := by
  classical
  rw [algoStep_def]; split_ifs
  · exact hx
  · exact movingBall_subset_feasibleSet hf_diff hLf x (nearestPointProj_mem_of_closed_convex
      (nonempty_movingBall hx) (isClosed_movingBall f Lf x) (convex_movingBall hLf.pos.le x) _)

/-- Every iterate `algoX ... k` belongs to `feasibleSet f` whenever `x₁ ∈ feasibleSet f`. -/
theorem algoX_mem_feasibleSet (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) : algoX f Lf A μ δ σ γ x₁ k ∈ feasibleSet f := by
  induction k with
  | zero => exact hx₁
  | succ _ ih => exact algoStep_mem_feasibleSet hf_diff hLf ih

/-- Every intermediate projection `algoY ... k` belongs to `movingBall f Lf (algoX ... k)`. -/
theorem algoY_mem_movingBall (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    algoY f Lf A μ δ σ γ x₁ k ∈ movingBall f Lf (algoX f Lf A μ δ σ γ x₁ k) := by
  rw [algoY_apply, stepY_def]
  exact nearestPointProj_mem_of_closed_convex
    (nonempty_movingBall (algoX_mem_feasibleSet hf_diff hLf hx₁ k))
    (isClosed_movingBall f Lf _) (convex_movingBall hLf.pos.le _) _

/-- Every intermediate projection `algoY ... k` belongs to `feasibleSet f`. -/
theorem algoY_mem_feasibleSet (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) : algoY f Lf A μ δ σ γ x₁ k ∈ feasibleSet f :=
  movingBall_subset_feasibleSet hf_diff hLf _ (algoY_mem_movingBall hf_diff hLf hx₁ k)

/-- Moving-ball projection identity for `algoX ... (k + 1)` at any active step `x_k ≠ y_k`. -/
theorem algoX_succ_eq_nearestPointProj {k : ℕ}
    (hne : algoX f Lf A μ δ σ γ x₁ k ≠ algoY f Lf A μ δ σ γ x₁ k) :
    algoX f Lf A μ δ σ γ x₁ (k + 1) =
      Metric.nearestPointProj (movingBall f Lf (algoX f Lf A μ δ σ γ x₁ k))
        (algoX f Lf A μ δ σ γ x₁ k -
          (γ * algoLambda f Lf A μ δ σ γ x₁ k * algoRho f Lf A μ δ σ γ x₁ k) •
            A (algoY f Lf A μ δ σ γ x₁ k)) := by
  classical
  rw [algoX_succ, algoStep_def, algoLambda_apply, algoRho_apply, algoY_apply]; split_ifs with hstop
  · exact False.elim (hne (by simpa only [algoY_apply] using hstop.symm))
  · rfl

/-- Every successor iterate `algoX ... (k + 1)` belongs to `movingBall f Lf (algoX ... k)`. -/
theorem algoX_succ_mem_movingBall (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    algoX f Lf A μ δ σ γ x₁ (k + 1) ∈ movingBall f Lf (algoX f Lf A μ δ σ γ x₁ k) := by
  classical
  have hx := algoX_mem_feasibleSet (A := A) (μ := μ) (δ := δ) (σ := σ) (γ := γ) hf_diff hLf hx₁ k
  rw [algoX_succ, algoStep_def]; split_ifs
  · exact self_mem_movingBall hx
  · exact nearestPointProj_mem_of_closed_convex (nonempty_movingBall hx)
      (isClosed_movingBall f Lf _) (convex_movingBall hLf.pos.le _) _

/-- Strictly positive step size `0 < algoLambda ... k` for all `k` whenever `0 < δ` and `0 < σ`. -/
theorem algoLambda_pos (hδ : 0 < δ) (hσ : 0 < σ) (k : ℕ) : 0 < algoLambda f Lf A μ δ σ γ x₁ k := by
  rw [algoLambda_apply, lineSearchStep_def]; exact mul_pos hσ (pow_pos hδ _)

/-- Any feasible point `x ∈ feasibleSet f` satisfying `0 ≤ ⟪A x, z - x⟫_ℝ` for all
`z ∈ movingBall f Lf x` solves `VI(feasibleSet f, A)`. -/
private theorem stationary_movingBall_mem_viSolSet {x : EuclideanSpace ℝ (Fin n)}
    (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    (hx : x ∈ feasibleSet f) (hvar : ∀ z ∈ movingBall f Lf x, 0 ≤ inner ℝ (A x) (z - x)) :
    x ∈ GameTheory.viSolSet (feasibleSet f) A := by
  by_cases hA0 : A x = 0
  · exact mem_viSolSet_of_eq_zero_or_frontier hf_diff hf_conv (Or.inl ⟨hx, hA0⟩)
  · have hr_pos := movingBallRadius_pos hf_diff hf_conv hLf hSlater hx
    have hrad := (movingBallRadSq_pos hf_diff hf_conv hLf hSlater hx).le
    have hA_norm : 0 < ‖A x‖ := norm_pos_iff.mpr hA0
    set u := movingBallCenter f Lf x - (movingBallRadius f Lf x / ‖A x‖) • A x
    have hu_var := hvar u (by
      rw [movingBall_eq_closedBall hLf.pos hrad, mem_closedBall_iff_norm,
        show u - movingBallCenter f Lf x = -((movingBallRadius f Lf x / ‖A x‖) • A x) by
          dsimp only [u]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hA_norm.le),
        div_mul_cancel₀ _ hA_norm.ne'])
    rw [show u - x = -((1 / Lf) • gradient f x) - (movingBallRadius f Lf x / ‖A x‖) • A x by
      dsimp only [u]; rw [movingBallCenter_apply]; abel,
      inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc, div_mul_cancel₀ _ hA_norm.ne'] at hu_var
    have hLf_pos : 0 < Lf := hLf.pos
    have h1 := real_inner_le_norm (A x) (-gradient f x); rw [inner_neg_right, norm_neg] at h1
    have hcs := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hLf_pos.le)
    have hr_le : movingBallRadius f Lf x ≤ (1 / Lf) * ‖gradient f x‖ :=
      le_of_mul_le_mul_right (by linarith) hA_norm
    have hfx_eq : f x = 0 := by
      have hsq := mul_self_le_mul_self hr_pos.le hr_le
      rw [← sq, ← sq, movingBallRadius_def, Real.sq_sqrt hrad, movingBallRadSq_def, mul_pow,
        one_div_pow] at hsq
      exact le_antisymm (mem_feasibleSet_iff.mp hx)
        (nonneg_of_mul_nonneg_right (by linarith) (div_pos zero_lt_two hLf_pos))
    have hr_eq : movingBallRadius f Lf x = (1 / Lf) * ‖gradient f x‖ := by
      rw [movingBallRadius_def, movingBallRadSq_def, hfx_eq, mul_zero, sub_zero, ← one_div_pow,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (one_div_nonneg.mpr hLf_pos.le),
        Real.sqrt_sq (norm_nonneg _)]
    have hg_pos : 0 < ‖gradient f x‖ :=
      pos_of_mul_pos_right (hr_eq ▸ hr_pos) (one_div_nonneg.mpr hLf_pos.le)
    rw [hr_eq] at hu_var
    have hinn_val : inner ℝ (A x) (gradient f x) = -(‖A x‖ * ‖gradient f x‖) := by
      have h1_var : (1 / Lf) * (‖gradient f x‖ * ‖A x‖) ≤
          (1 / Lf) * (-inner ℝ (A x) (gradient f x)) := by linarith
      linarith [le_of_mul_le_mul_left h1_var (one_div_pos.mpr hLf_pos)]
    set η : ℝ := ‖A x‖ / ‖gradient f x‖; have hη_pos : 0 < η := div_pos hA_norm hg_pos
    have hzero : A x + η • gradient f x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [norm_add_sq_eq_add_two_inner, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow,
        real_inner_smul_right, hinn_val]; dsimp only [η]; field_simp [hg_pos.ne']; ring))
    exact mem_viSolSet_of_eq_zero_or_frontier hf_diff hf_conv
      (Or.inr ⟨(mem_frontier_feasibleSet_iff_eq_zero hf_diff hf_conv hSlater).mpr hfx_eq,
        η, hη_pos, by rw [show A x = (A x + η • gradient f x) - η • gradient f x by abel,
          hzero, zero_sub, neg_smul]⟩)

/-- Soundness of the stopping criterion: if `algoX ... k = algoY ... k`, then `algoY ... k` solves
the variational inequality `VI(feasibleSet f, A)`. -/
theorem algoY_mem_viSolSet_of_eq (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    (hδ : 0 < δ) (hσ : 0 < σ) (hx₁ : x₁ ∈ feasibleSet f) {k : ℕ}
    (heq : algoX f Lf A μ δ σ γ x₁ k = algoY f Lf A μ δ σ γ x₁ k) :
    algoY f Lf A μ δ σ γ x₁ k ∈ GameTheory.viSolSet (feasibleSet f) A := by
  set xk := algoX f Lf A μ δ σ γ x₁ k; set lam := algoLambda f Lf A μ δ σ γ x₁ k
  have hxk_feas : xk ∈ feasibleSet f := algoX_mem_feasibleSet hf_diff hLf hx₁ k
  have hproj : xk = Metric.nearestPointProj (movingBall f Lf xk) (xk - lam • A xk) := by
    have hy := heq; rwa [algoY_apply, stepY_def, ← algoLambda_apply f Lf A μ δ σ γ x₁ k] at hy
  rw [← heq]
  exact stationary_movingBall_mem_viSolSet hf_diff hf_conv hLf hSlater hxk_feas fun y hy ↦ by
    have hinn := ((eq_nearestPointProj_iff_inner (nonempty_movingBall hxk_feas)
      (isClosed_movingBall f Lf xk) (convex_movingBall hLf.pos.le xk)).mp hproj).2 y hy
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left,
      show xk - y = -(y - xk) by abel, inner_neg_right, mul_neg, neg_neg] at hinn
    exact nonneg_of_mul_nonneg_right hinn
      (algoLambda_pos (f := f) (Lf := Lf) (A := A) (μ := μ) (γ := γ) (x₁ := x₁) hδ hσ k)

/-- Stationarity after stopping: if `algoX ... k = algoY ... k`, then `algoX ... m = algoX ... k`
for every `m ≥ k`. -/
theorem algoX_eq_of_le_of_eq {k m : ℕ}
    (heq : algoX f Lf A μ δ σ γ x₁ k = algoY f Lf A μ δ σ γ x₁ k) (hkm : k ≤ m) :
    algoX f Lf A μ δ σ γ x₁ m = algoX f Lf A μ δ σ γ x₁ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm; clear hkm; induction j with
  | zero => simp
  | succ j ih =>
    classical
    rw [Nat.add_succ, algoX_succ, ih, algoStep_def]
    simp [show stepY f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) = algoX f Lf A μ δ σ γ x₁ k by
      simpa only [algoY_apply] using heq.symm]

/-- Existence of a valid line-search exponent `m` at any feasible point `x ∈ feasibleSet f`. -/
theorem exists_lineSearchCond {x : EuclideanSpace ℝ (Fin n)}
    (hf_diff : ContDiff ℝ 1 f) (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx : x ∈ feasibleSet f) : ∃ m : ℕ, lineSearchCond f Lf A μ δ σ x m := by
  have hlim : Tendsto (fun m : ℕ ↦ σ * δ ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.1.le hδ.2)
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hlim).2 (μ / L) (div_pos hμ.1 hA_lip.pos)).exists
  have hy_mem : trialY f Lf A (σ * δ ^ m) x ∈ feasibleSet f :=
    movingBall_subset_feasibleSet hf_diff hLf x (nearestPointProj_mem_of_closed_convex
      (nonempty_movingBall hx) (isClosed_movingBall f Lf x) (convex_movingBall hLf.pos.le x) _)
  exact ⟨m, lineSearchCond_iff.mpr (((mul_le_mul_of_nonneg_left (hA_lip.norm_sub_le hx hy_mem)
    (mul_nonneg hσ.le (pow_nonneg hδ.1.le m))).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (((lt_div_iff₀ hA_lip.pos).mp hm).le) (norm_nonneg _)))⟩

/-- Well-definedness of `algoK`: `algoK ... k` is the least natural number satisfying the Armijo
line-search condition at `algoX ... k`. -/
theorem isLeast_algoK (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    IsLeast {m : ℕ | lineSearchCond f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) m}
      (algoK f Lf A μ δ σ γ x₁ k) := by
  have hne : {m : ℕ | lineSearchCond f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) m}.Nonempty :=
    exists_lineSearchCond hf_diff hLf hA_lip hμ hδ hσ (algoX_mem_feasibleSet hf_diff hLf hx₁ k)
  rw [algoK_apply, lineSearchExp_def]; exact ⟨Nat.sInf_mem hne, fun _ hm ↦ Nat.sInf_le hm⟩

/-- Selected Armijo inequality `λ_k * ‖A(x_k) - A(y_k)‖ ≤ μ * ‖x_k - y_k‖` at step `k`. -/
theorem algoLambda_norm_sub_le (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    algoLambda f Lf A μ δ σ γ x₁ k *
        ‖A (algoX f Lf A μ δ σ γ x₁ k) - A (algoY f Lf A μ δ σ γ x₁ k)‖ ≤
      μ * ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖ := by
  have hmem := (isLeast_algoK (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k).1
  rw [Set.mem_ofPred_eq, lineSearchCond_iff] at hmem
  simpa only [algoLambda_apply, lineSearchStep_def, algoY_apply, stepY_def, trialY_def,
    algoK_apply] using hmem

/-- Uniform lower and upper bounds `min σ (μ * δ / L) ≤ λ_k ≤ σ` on the Armijo step size. -/
theorem min_le_algoLambda_and_le_sigma (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    min σ (μ * δ / L) ≤ algoLambda f Lf A μ δ σ γ x₁ k ∧ algoLambda f Lf A μ δ σ γ x₁ k ≤ σ := by
  have hleast := isLeast_algoK (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k
  set m := algoK f Lf A μ δ σ γ x₁ k
  have hlam_eq : algoLambda f Lf A μ δ σ γ x₁ k = σ * δ ^ m := by
    rw [algoLambda_apply, lineSearchStep_def]; rfl
  refine ⟨?_, by rw [hlam_eq]; nlinarith [pow_le_one₀ hδ.1.le hδ.2.le (n := m)]⟩
  rcases eq_or_ne m 0 with hm0 | hm_ne
  · rw [hlam_eq, hm0, pow_zero, mul_one]; exact min_le_left σ _
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hnot : ¬ lineSearchCond f Lf A μ δ σ (algoX f Lf A μ δ σ γ x₁ k) j := fun hj_cond ↦ by
      have := hleast.2 hj_cond; omega
    rw [lineSearchCond_iff, not_le] at hnot
    set xk := algoX f Lf A μ δ σ γ x₁ k; set yj := trialY f Lf A (σ * δ ^ j) xk
    have hxk_feas : xk ∈ feasibleSet f := algoX_mem_feasibleSet hf_diff hLf hx₁ k
    have hyj_feas : yj ∈ feasibleSet f :=
      movingBall_subset_feasibleSet hf_diff hLf xk (nearestPointProj_mem_of_closed_convex
        (nonempty_movingBall hxk_feas) (isClosed_movingBall f Lf xk)
        (convex_movingBall hLf.pos.le xk) _)
    have hchain : μ * ‖xk - yj‖ < ((σ * δ ^ j) * L) * ‖xk - yj‖ :=
      lt_of_lt_of_le hnot ((mul_le_mul_of_nonneg_left (hA_lip.norm_sub_le hxk_feas hyj_feas)
        (mul_pos hσ (pow_pos hδ.1 j)).le).trans_eq (by ring))
    have hnorm_pos : 0 < ‖xk - yj‖ := by
      by_contra hle0
      rw [le_antisymm (not_lt.mp hle0) (norm_nonneg _), mul_zero, mul_zero] at hchain
      exact lt_irrefl 0 hchain
    refine (min_le_right σ _).trans ?_; rw [hlam_eq, hj, pow_succ, div_le_iff₀ hA_lip.pos]
    linarith [mul_lt_mul_of_pos_right (lt_of_mul_lt_mul_right hchain hnorm_pos.le) hδ.1]

/-- Lower norm bound `(1 - μ) * ‖x_k - y_k‖ ≤ ‖d_k‖` on the search direction `d_k`. -/
theorem one_sub_mul_norm_le_norm_algoD (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    (1 - μ) * ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖ ≤
      ‖algoD f Lf A μ δ σ γ x₁ k‖ := by
  have hls := algoLambda_norm_sub_le (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k
  have h := norm_sub_norm_le (algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k)
    (algoLambda f Lf A μ δ σ γ x₁ k •
      (A (algoX f Lf A μ δ σ γ x₁ k) - A (algoY f Lf A μ δ σ γ x₁ k)))
  rw [norm_smul, Real.norm_of_nonneg (algoLambda_pos hδ.1 hσ k).le,
    algoLambda_apply, algoY_apply, ← stepD_def, ← algoD_apply] at h
  rw [algoLambda_apply, algoY_apply] at hls; rw [algoY_apply]; linarith

/-- Upper norm bound `‖d_k‖ ≤ (1 + μ) * ‖x_k - y_k‖` on the search direction `d_k`. -/
theorem norm_algoD_le_one_add_mul_norm (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    ‖algoD f Lf A μ δ σ γ x₁ k‖ ≤
      (1 + μ) * ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖ := by
  have hls := algoLambda_norm_sub_le (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k
  have h := norm_sub_le (algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k)
    (algoLambda f Lf A μ δ σ γ x₁ k •
      (A (algoX f Lf A μ δ σ γ x₁ k) - A (algoY f Lf A μ δ σ γ x₁ k)))
  rw [norm_smul, Real.norm_of_nonneg (algoLambda_pos hδ.1 hσ k).le,
    algoLambda_apply, algoY_apply, ← stepD_def, ← algoD_apply] at h
  rw [algoLambda_apply, algoY_apply] at hls; rw [algoY_apply]; linarith

/-- Equivalence `d_k = 0 ↔ x_k = y_k` characterizing vanishing of the search direction. -/
theorem algoD_eq_zero_iff (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    algoD f Lf A μ δ σ γ x₁ k = 0 ↔ algoX f Lf A μ δ σ γ x₁ k = algoY f Lf A μ δ σ γ x₁ k :=
  ⟨fun hd0 ↦ by
    have hlb := one_sub_mul_norm_le_norm_algoD (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k
    rw [hd0, norm_zero] at hlb
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hlb (sub_pos.mpr hμ.2)) (norm_nonneg _))),
    fun heq ↦ by
      rw [algoD_apply, stepD_def, ← algoY_apply, ← heq, sub_self, sub_self, smul_zero, sub_zero]⟩

/-- Positivity of the moving-ball radius `movingBallRadius f Lf (algoX ... k) > 0` at every
iterate. -/
theorem movingBallRadius_algoX_pos (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    0 < movingBallRadius f Lf (algoX f Lf A μ δ σ γ x₁ k) :=
  movingBallRadius_pos hf_diff hf_conv hLf hSlater (algoX_mem_feasibleSet hf_diff hLf hx₁ k)

/-- Explicit closed-form piecewise ball-projection formula for `algoY ... k`. -/
theorem algoY_eq_ite (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    algoY f Lf A μ δ σ γ x₁ k = (by
      classical
      let xk := algoX f Lf A μ δ σ γ x₁ k; let lam := algoLambda f Lf A μ δ σ γ x₁ k
      let r := movingBallRadius f Lf xk; let v := (1 / Lf) • gradient f xk - lam • A xk
      exact if xk - lam • A xk ∈ movingBall f Lf xk then xk - lam • A xk
        else xk - (1 / Lf) • gradient f xk + (r / ‖v‖) • v) := by
  classical
  set xk := algoX f Lf A μ δ σ γ x₁ k; set lam := algoLambda f Lf A μ δ σ γ x₁ k
  have hxk : xk ∈ feasibleSet f := algoX_mem_feasibleSet hf_diff hLf hx₁ k
  have hproj := nearestPointProj_closedBall (c := movingBallCenter f Lf xk)
    (movingBallRadius_pos hf_diff hf_conv hLf hSlater hxk) (xk - lam • A xk)
  have hdiff : (xk - lam • A xk) - movingBallCenter f Lf xk =
      (1 / Lf) • gradient f xk - lam • A xk := by rw [movingBallCenter_apply]; abel
  rw [algoY_apply, stepY_def]
  change Metric.nearestPointProj (movingBall f Lf xk) (xk - lam • A xk) =
    if xk - lam • A xk ∈ movingBall f Lf xk then xk - lam • A xk
    else xk - (1 / Lf) • gradient f xk +
      (movingBallRadius f Lf xk / ‖(1 / Lf) • gradient f xk - lam • A xk‖) •
        ((1 / Lf) • gradient f xk - lam • A xk)
  rw [movingBall_eq_closedBall hLf.pos (movingBallRadSq_pos hf_diff hf_conv hLf hSlater hxk).le,
    hproj, hdiff, movingBallCenter_apply]

/-- Explicit closed-form piecewise ball-projection formula for `algoX ... (k + 1)` at any active
step `x_k ≠ y_k`. -/
theorem algoX_succ_eq_ite (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    (hx₁ : x₁ ∈ feasibleSet f) {k : ℕ}
    (hne : algoX f Lf A μ δ σ γ x₁ k ≠ algoY f Lf A μ δ σ γ x₁ k) :
    algoX f Lf A μ δ σ γ x₁ (k + 1) = (by
      classical
      let xk := algoX f Lf A μ δ σ γ x₁ k; let yk := algoY f Lf A μ δ σ γ x₁ k
      let αk := γ * algoLambda f Lf A μ δ σ γ x₁ k * algoRho f Lf A μ δ σ γ x₁ k
      let r := movingBallRadius f Lf xk; let v := (1 / Lf) • gradient f xk - αk • A yk
      exact if xk - αk • A yk ∈ movingBall f Lf xk then xk - αk • A yk
        else xk - (1 / Lf) • gradient f xk + (r / ‖v‖) • v) := by
  classical
  set xk := algoX f Lf A μ δ σ γ x₁ k; set yk := algoY f Lf A μ δ σ γ x₁ k
  set αk := γ * algoLambda f Lf A μ δ σ γ x₁ k * algoRho f Lf A μ δ σ γ x₁ k
  have hxk : xk ∈ feasibleSet f := algoX_mem_feasibleSet hf_diff hLf hx₁ k
  have hproj := nearestPointProj_closedBall (c := movingBallCenter f Lf xk)
    (movingBallRadius_pos hf_diff hf_conv hLf hSlater hxk) (xk - αk • A yk)
  have hdiff : (xk - αk • A yk) - movingBallCenter f Lf xk =
      (1 / Lf) • gradient f xk - αk • A yk := by rw [movingBallCenter_apply]; abel
  rw [algoX_succ_eq_nearestPointProj hne]
  change Metric.nearestPointProj (movingBall f Lf xk) (xk - αk • A yk) =
    if xk - αk • A yk ∈ movingBall f Lf xk then xk - αk • A yk
    else xk - (1 / Lf) • gradient f xk +
      (movingBallRadius f Lf xk / ‖(1 / Lf) • gradient f xk - αk • A yk‖) •
        ((1 / Lf) • gradient f xk - αk • A yk)
  rw [movingBall_eq_closedBall hLf.pos (movingBallRadSq_pos hf_diff hf_conv hLf hSlater hxk).le,
    hproj, hdiff, movingBallCenter_apply]

end FeasibilityAndRemarks

/-! ### Contraction Weight Bounds -/

section RhoBounds

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L μ δ σ γ : ℝ}
  {x₁ : EuclideanSpace ℝ (Fin n)}

/-- Inner-product lower bound `(1 - μ) * ‖x_k - y_k‖ ^ 2 ≤ ⟪x_k - y_k, d_k⟫_ℝ`. -/
private theorem one_sub_mul_norm_sq_le_inner_algoD (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) :
    (1 - μ) * ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖ ^ 2 ≤
      inner ℝ (algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k)
        (algoD f Lf A μ δ σ γ x₁ k) := by
  set xk := algoX f Lf A μ δ σ γ x₁ k; set yk := algoY f Lf A μ δ σ γ x₁ k
  set lam := algoLambda f Lf A μ δ σ γ x₁ k
  have hls := algoLambda_norm_sub_le (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k
  have hcs : lam * inner ℝ (xk - yk) (A xk - A yk) ≤ μ * ‖xk - yk‖ ^ 2 :=
    ((mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (algoLambda_pos hδ.1 hσ k).le).trans_eq
      (by ring)).trans ((mul_le_mul_of_nonneg_left hls (norm_nonneg _)).trans_eq (by ring))
  rw [algoD_apply, stepD_def, ← algoLambda_apply, ← algoY_apply]
  change (1 - μ) * ‖xk - yk‖ ^ 2 ≤ inner ℝ (xk - yk) (xk - yk - lam • (A xk - A yk))
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right]; linarith

/-- Lower bound `(1 - μ) / (1 + μ) ^ 2 ≤ algoRho ... k` at any active step `x_k ≠ y_k`. -/
theorem algoRho_ge (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ feasibleSet f) {k : ℕ}
    (hne : algoX f Lf A μ δ σ γ x₁ k ≠ algoY f Lf A μ δ σ γ x₁ k) :
    (1 - μ) / (1 + μ) ^ 2 ≤ algoRho f Lf A μ δ σ γ x₁ k := by
  have hinn := one_sub_mul_norm_sq_le_inner_algoD (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k
  have hd_sq_pos : 0 < ‖algoD f Lf A μ δ σ γ x₁ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun hd0 ↦
    hne ((algoD_eq_zero_iff (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k).mp hd0))
  have h1μ_pos : 0 < 1 + μ := by linarith [hμ.1]
  have hd_sq_le : ‖algoD f Lf A μ δ σ γ x₁ k‖ ^ 2 ≤
      (1 + μ) ^ 2 * ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖ ^ 2 := by
    have h := mul_self_le_mul_self (norm_nonneg _)
      (norm_algoD_le_one_add_mul_norm (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k)
    linarith [sq ‖algoD f Lf A μ δ σ γ x₁ k‖, sq (1 + μ),
      sq ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖]
  rw [algoRho_apply, stepRho_def, ← algoY_apply, ← algoD_apply,
    div_le_div_iff₀ (sq_pos_of_pos h1μ_pos) hd_sq_pos]
  linarith [mul_le_mul_of_nonneg_left hd_sq_le (sub_pos.mpr hμ.2).le,
    mul_le_mul_of_nonneg_right hinn (sq_pos_of_pos h1μ_pos).le]

/-- Strict positivity `0 < algoRho ... k` at any active step `x_k ≠ y_k`. -/
theorem algoRho_pos (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ feasibleSet f) {k : ℕ}
    (hne : algoX f Lf A μ δ σ γ x₁ k ≠ algoY f Lf A μ δ σ γ x₁ k) :
    0 < algoRho f Lf A μ δ σ γ x₁ k :=
  (div_pos (sub_pos.mpr hμ.2) (sq_pos_of_pos (by linarith [hμ.1]))).trans_le
    (algoRho_ge hf_diff hLf hA_lip hμ hδ hσ hx₁ hne)

/-- Upper bound `algoRho ... k ≤ 1 / (1 - μ)` at any active step `x_k ≠ y_k`. -/
theorem algoRho_le (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ feasibleSet f) {k : ℕ}
    (hne : algoX f Lf A μ δ σ γ x₁ k ≠ algoY f Lf A μ δ σ γ x₁ k) :
    algoRho f Lf A μ δ σ γ x₁ k ≤ 1 / (1 - μ) := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hd_lb := one_sub_mul_norm_le_norm_algoD (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k
  have hd_pos : 0 < ‖algoD f Lf A μ δ σ γ x₁ k‖ := norm_pos_iff.mpr fun hd0 ↦
    hne ((algoD_eq_zero_iff (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k).mp hd0)
  have hnorm_le : ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖ ≤
      (1 / (1 - μ)) * ‖algoD f Lf A μ δ σ γ x₁ k‖ := by rwa [one_div_mul_eq_div, le_div_iff₀' h1μ]
  rw [algoRho_apply, stepRho_def, ← algoY_apply, ← algoD_apply, div_le_iff₀ (sq_pos_of_pos hd_pos)]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hnorm_le hd_pos.le).trans_eq (by ring))

end RhoBounds

/-! ### Moving-Ball Boundary Scaling, Scaled One-Step Descent, and Counterexample -/

section BoundaryScalingAndDescent

variable {n : ℕ}

/-- Nonnegative boundary scaling factor `0` inside `movingBall f Lf x` and
`(‖z - movingBallCenter f Lf x‖ - movingBallRadius f Lf x) / movingBallRadius f Lf x` outside. -/
noncomputable def movingBallProjScale (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if z ∈ movingBall f Lf x then 0
    else (‖z - movingBallCenter f Lf x‖ - movingBallRadius f Lf x) / movingBallRadius f Lf x
/-- Definitional formula for `movingBallProjScale`. -/
theorem movingBallProjScale_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    movingBallProjScale f Lf x z = (by
      classical
      exact if z ∈ movingBall f Lf x then 0
        else (‖z - movingBallCenter f Lf x‖ - movingBallRadius f Lf x) /
          movingBallRadius f Lf x) := rfl

/-- Boundary scaling sequence `algoScale ... k` along `algoX`, equal to `0` at stationary steps and
to `movingBallProjScale f Lf x_k (x_k - (γ * λ_k * ρ_k) • A(y_k))` otherwise. -/
noncomputable def algoScale (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (μ δ σ γ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ := by
  classical
  exact if algoX f Lf A μ δ σ γ x₁ k = algoY f Lf A μ δ σ γ x₁ k then 0
    else movingBallProjScale f Lf (algoX f Lf A μ δ σ γ x₁ k)
      (algoX f Lf A μ δ σ γ x₁ k -
        (γ * algoLambda f Lf A μ δ σ γ x₁ k * algoRho f Lf A μ δ σ γ x₁ k) •
          A (algoY f Lf A μ δ σ γ x₁ k))
/-- Function-level definitional formula for `algoScale`. -/
theorem algoScale_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (μ δ σ γ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) :
    algoScale f Lf A μ δ σ γ x₁ = fun k ↦ by
      classical
      exact if algoX f Lf A μ δ σ γ x₁ k = algoY f Lf A μ δ σ γ x₁ k then 0
        else movingBallProjScale f Lf (algoX f Lf A μ δ σ γ x₁ k)
          (algoX f Lf A μ δ σ γ x₁ k -
            (γ * algoLambda f Lf A μ δ σ γ x₁ k * algoRho f Lf A μ δ σ γ x₁ k) •
              A (algoY f Lf A μ δ σ γ x₁ k)) := rfl
/-- Pointwise evaluation formula for `algoScale`. -/
@[simp, grind =]
theorem algoScale_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (Lf : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (μ δ σ γ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algoScale f Lf A μ δ σ γ x₁ k = (by
      classical
      exact if algoX f Lf A μ δ σ γ x₁ k = algoY f Lf A μ δ σ γ x₁ k then 0
        else movingBallProjScale f Lf (algoX f Lf A μ δ σ γ x₁ k)
          (algoX f Lf A μ δ σ γ x₁ k -
            (γ * algoLambda f Lf A μ δ σ γ x₁ k * algoRho f Lf A μ δ σ γ x₁ k) •
              A (algoY f Lf A μ δ σ γ x₁ k))) := rfl

variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L μ δ σ γ : ℝ}
  {x₁ xStar : EuclideanSpace ℝ (Fin n)}

/-- Nonnegativity of `movingBallProjScale` at any feasible point `x ∈ feasibleSet f`. -/
theorem movingBallProjScale_nonneg (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet f) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ movingBallProjScale f Lf x z := by
  classical
  rw [movingBallProjScale_def]; split_ifs with hz
  · exact le_rfl
  · rw [movingBall_eq_closedBall hLf.pos (movingBallRadSq_pos hf_diff hf_conv hLf hSlater hx).le,
      mem_closedBall_iff_norm, not_le] at hz
    exact div_nonneg (sub_nonneg.mpr hz.le) (movingBallRadius_pos hf_diff hf_conv hLf hSlater hx).le

/-- Nonnegativity of `algoScale ... k` at every step `k`. -/
theorem algoScale_nonneg (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    (hx₁ : x₁ ∈ feasibleSet f) (k : ℕ) : 0 ≤ algoScale f Lf A μ δ σ γ x₁ k := by
  classical
  rw [algoScale_apply]; split_ifs
  · exact le_rfl
  · exact movingBallProjScale_nonneg hf_diff hf_conv hLf hSlater
      (algoX_mem_feasibleSet hf_diff hLf hx₁ k) _

/-- Scaled Pythagorean inequality for `p = P_{B(x)}(z)` with respect to any feasible anchor
`xStar ∈ feasibleSet f`. -/
private theorem one_add_movingBallProjScale_mul_norm_sub_sq_le
    (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f)) (hSlater : ∃ xHat, f xHat < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet f) (hxStar : xStar ∈ feasibleSet f)
    (z : EuclideanSpace ℝ (Fin n)) :
    (1 + movingBallProjScale f Lf x z) *
        ‖Metric.nearestPointProj (movingBall f Lf x) z - xStar‖ ^ 2 ≤
      ‖z - xStar‖ ^ 2 - ‖z - Metric.nearestPointProj (movingBall f Lf x) z‖ ^ 2 +
        movingBallProjScale f Lf x z * ‖x - xStar‖ ^ 2 := by
  classical
  set p := Metric.nearestPointProj (movingBall f Lf x) z; set α := movingBallProjScale f Lf x z
  have hpol : ‖p - xStar‖ ^ 2 =
      ‖z - xStar‖ ^ 2 - ‖z - p‖ ^ 2 - 2 * inner ℝ (z - p) (p - xStar) := by
    have h := norm_add_sq_eq_add_two_inner (z - p) (p - xStar)
    rw [sub_add_sub_cancel] at h; linarith
  by_cases hz : z ∈ movingBall f Lf x
  · rw [show p = z from nearestPointProj_eq_self_of_mem hz,
      show α = 0 by simp [α, movingBallProjScale_def, hz], add_zero, one_mul, zero_mul, add_zero,
      sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]
  · set c := movingBallCenter f Lf x; set r := movingBallRadius f Lf x
    have hLf_pos : 0 < Lf := hLf.pos
    have hr_pos : 0 < r := movingBallRadius_pos hf_diff hf_conv hLf hSlater hx
    have hrad := (movingBallRadSq_pos hf_diff hf_conv hLf hSlater hx).le
    have hball := movingBall_eq_closedBall hLf_pos hrad
    have hz_out : r < ‖z - c‖ := not_le.mp ((hball ▸ hz) ∘ mem_closedBall_iff_norm.mpr)
    have hzc_pos : 0 < ‖z - c‖ := hr_pos.trans hz_out
    have hα_eq : α = (‖z - c‖ - r) / r := by simp [α, movingBallProjScale_def, hz, c, r]
    have hα_pos : 0 < α := hα_eq ▸ div_pos (sub_pos.mpr hz_out) hr_pos
    have hp_eq : p = c + (r / ‖z - c‖) • (z - c) := by
      have hz_cb : z ∉ Metric.closedBall c r := hball ▸ hz
      dsimp only [p]; rw [hball, nearestPointProj_closedBall (c := c) hr_pos z]; simp [hz_cb]
    have hpc_norm : ‖p - c‖ = r := by
      rw [hp_eq, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr_pos.le hzc_pos.le), div_mul_cancel₀ r hzc_pos.ne']
    have hzp_eq : z - p = (α / Lf) • (gradient f x + Lf • (p - x)) := by
      have hLpc : Lf • (p - c) = gradient f x + Lf • (p - x) := by
        dsimp only [c]; rw [movingBallCenter_apply, show p - (x - (1 / Lf) • gradient f x) =
          (p - x) + (1 / Lf) • gradient f x by abel, smul_add, smul_smul,
          mul_one_div_cancel hLf_pos.ne', one_smul, add_comm]
      rw [← hLpc, smul_smul, div_mul_cancel₀ α hLf_pos.ne',
        show z - p = (1 - r / ‖z - c‖) • (z - c) by rw [hp_eq, sub_smul, one_smul]; abel,
        show α • (p - c) = (α * (r / ‖z - c‖)) • (z - c) by
          rw [hp_eq, add_sub_cancel_left, smul_smul],
        show 1 - r / ‖z - c‖ = α * (r / ‖z - c‖) by
          rw [hα_eq]; field_simp [hr_pos.ne', hzc_pos.ne']]
    have hqp_zero : f x + inner ℝ (gradient f x) (p - x) + (Lf / 2) * ‖p - x‖ ^ 2 = 0 := by
      have hexp := norm_add_sq_eq_add_two_inner (p - x) ((1 / Lf) • gradient f x)
      rw [show p - x + (1 / Lf) • gradient f x = p - c by
          dsimp only [c]; rw [movingBallCenter_apply]; abel,
        hpc_norm, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hLf_pos.le), mul_pow,
        one_div_pow, real_inner_smul_right, real_inner_comm (gradient f x) (p - x),
        show r ^ 2 = (1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 - (2 / Lf) * f x by
          dsimp only [r]; rw [movingBallRadius_def, Real.sq_sqrt hrad, movingBallRadSq_def]] at hexp
      rw [show f x + inner ℝ (gradient f x) (p - x) + (Lf / 2) * ‖p - x‖ ^ 2 =
        (Lf / 2) * ((‖p - x‖ ^ 2 + 1 / Lf ^ 2 * ‖gradient f x‖ ^ 2 +
          2 * (1 / Lf * inner ℝ (gradient f x) (p - x))) -
          (1 / Lf ^ 2 * ‖gradient f x‖ ^ 2 - 2 / Lf * f x)) by field_simp [hLf_pos.ne']; ring,
        hexp, sub_self, mul_zero]
    have hq_diff : (f x + inner ℝ (gradient f x) (xStar - x) + (Lf / 2) * ‖xStar - x‖ ^ 2) -
        (f x + inner ℝ (gradient f x) (p - x) + (Lf / 2) * ‖p - x‖ ^ 2) =
        inner ℝ (gradient f x + Lf • (p - x)) (xStar - p) + (Lf / 2) * ‖xStar - p‖ ^ 2 := by
      rw [show xStar - x = (p - x) + (xStar - p) by abel, inner_add_right,
        norm_add_sq_eq_add_two_inner (p - x) (xStar - p), inner_add_left, real_inner_smul_left]
      ring
    have hconv_le : f x + inner ℝ (gradient f x) (xStar - x) ≤ 0 :=
      (hf_conv.add_inner_le_of_hasFDerivAt
        (((hf_diff.differentiable one_ne_zero).differentiableAt.hasGradientAt).hasFDerivAt)
        xStar).trans (mem_feasibleSet_iff.mp hxStar)
    have hgrad_ineq : (Lf / 2) * (‖p - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2) ≤
        inner ℝ (gradient f x + Lf • (p - x)) (p - xStar) := by
      rw [hqp_zero, sub_zero, show xStar - p = -(p - xStar) by abel, inner_neg_right,
        norm_sub_rev xStar x, norm_neg] at hq_diff; linarith
    have hinn_bound :
        α * (‖p - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2) ≤ 2 * inner ℝ (z - p) (p - xStar) := by
      rw [hzp_eq, real_inner_smul_left]
      have hmul :=
        mul_le_mul_of_nonneg_left hgrad_ineq (div_pos (mul_pos zero_lt_two hα_pos) hLf_pos).le
      linarith [show (2 * α / Lf) * ((Lf / 2) * (‖p - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) =
        α * (‖p - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2) by field_simp [hLf_pos.ne'],
        show (2 * α / Lf) * inner ℝ (gradient f x + Lf • (p - x)) (p - xStar) =
        2 * (α / Lf * inner ℝ (gradient f x + Lf • (p - x)) (p - xStar)) by ring]
    linarith

/-- Core inner-product contraction estimate `‖z_k - xStar‖ ^ 2 - ‖z_k - x_{k+1}‖ ^ 2 ≤
‖x_k - xStar‖ ^ 2 - ‖x_k - x_{k+1} - γ ρ_k d_k‖ ^ 2 - (2 - γ) γ ρ_k ^ 2 ‖d_k‖ ^ 2` at an active
step `x_k ≠ y_k`. -/
private theorem norm_stepZ_sub_sq_sub_le
    (hf_diff : ContDiff ℝ 1 f) (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A)
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : 0 < γ) (hx₁ : x₁ ∈ feasibleSet f)
    (hxStar : xStar ∈ GameTheory.viSolSet (feasibleSet f) A) {k : ℕ}
    (hne : algoX f Lf A μ δ σ γ x₁ k ≠ algoY f Lf A μ δ σ γ x₁ k) :
    let xk := algoX f Lf A μ δ σ γ x₁ k; let xk1 := algoX f Lf A μ δ σ γ x₁ (k + 1)
    let yk := algoY f Lf A μ δ σ γ x₁ k; let dk := algoD f Lf A μ δ σ γ x₁ k
    let lam := algoLambda f Lf A μ δ σ γ x₁ k; let rhok := algoRho f Lf A μ δ σ γ x₁ k
    let zk := xk - (γ * lam * rhok) • A yk
    ‖zk - xStar‖ ^ 2 - ‖zk - xk1‖ ^ 2 ≤
      ‖xk - xStar‖ ^ 2 - ‖xk - xk1 - (γ * rhok) • dk‖ ^ 2 - (2 - γ) * γ * rhok ^ 2 * ‖dk‖ ^ 2 := by
  intro xk xk1 yk dk lam rhok zk
  have hrho_pos : 0 < rhok := algoRho_pos hf_diff hLf hA_lip hμ hδ hσ hx₁ hne
  have hdk_sq_pos : 0 < ‖dk‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun hd0 ↦
    hne ((algoD_eq_zero_iff (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k).mp hd0))
  have hexp1 : ‖zk - xStar‖ ^ 2 - ‖zk - xk1‖ ^ 2 =
      ‖xk - xStar‖ ^ 2 - ‖xk - xk1‖ ^ 2 - 2 * γ * lam * rhok * inner ℝ (A yk) (xk1 - xStar) := by
    have h1 := norm_add_sq_eq_add_two_inner (xk - xStar) (-((γ * lam * rhok) • A yk))
    have h2 := norm_add_sq_eq_add_two_inner (xk - xk1) (-((γ * lam * rhok) • A yk))
    rw [show (xk - xStar) + -((γ * lam * rhok) • A yk) = zk - xStar by dsimp only [zk]; abel] at h1
    rw [show (xk - xk1) + -((γ * lam * rhok) • A yk) = zk - xk1 by dsimp only [zk]; abel] at h2
    have hin : inner ℝ (xk - xStar) (-((γ * lam * rhok) • A yk)) -
        inner ℝ (xk - xk1) (-((γ * lam * rhok) • A yk)) =
        -(γ * lam * rhok) * inner ℝ (A yk) (xk1 - xStar) := by
      rw [inner_neg_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (A yk) (xk - xStar), real_inner_comm (A yk) (xk - xk1),
        show inner ℝ (A yk) (xk - xStar) = inner ℝ (A yk) (xk - xk1) +
          inner ℝ (A yk) (xk1 - xStar) by
            rw [← inner_add_right, show (xk - xk1) + (xk1 - xStar) = xk - xStar by abel]]
      ring
    linarith
  have hsplit_Ay : inner ℝ (A yk) (xk1 - yk) ≤ inner ℝ (A yk) (xk1 - xStar) := by
    rw [show xk1 - xStar = (xk1 - yk) + (yk - xStar) by abel, inner_add_right]
    linarith [hA_pseudo.minty_of_isVariationalInequalitySol
      (GameTheory.mem_viSolSet_iff.mp hxStar)
      (algoY_mem_feasibleSet (A := A) (μ := μ) (δ := δ) (σ := σ) (γ := γ) hf_diff hLf hx₁ k)]
  have hproj_y : 0 ≤ inner ℝ (xk - lam • A xk - yk) (yk - xk1) := by
    simpa only [yk, algoY_apply, stepY_def, lam, algoLambda_apply] using
      inner_sub_nearestPointProj_nonneg
        (nonempty_movingBall (algoX_mem_feasibleSet hf_diff hLf hx₁ k))
        (isClosed_movingBall f Lf xk) (convex_movingBall hLf.pos.le xk) (xk - lam • A xk)
        (algoX_succ_mem_movingBall hf_diff hLf hx₁ k)
  have hd_le_lamA : inner ℝ dk (xk1 - yk) ≤ lam * inner ℝ (A yk) (xk1 - yk) := by
    rw [show dk = (xk - lam • A xk - yk) + lam • A yk by
        dsimp only [dk, yk, lam]
        rw [algoD_apply, stepD_def, ← algoLambda_apply, ← algoY_apply, smul_sub]; abel,
      inner_add_left, real_inner_smul_left, show xk1 - yk = -(yk - xk1) by abel,
      inner_neg_right, inner_neg_right]; linarith
  have hchain_A : -2 * γ * lam * rhok * inner ℝ (A yk) (xk1 - xStar) ≤
      -2 * γ * rhok * (rhok * ‖dk‖ ^ 2) + 2 * γ * rhok * inner ℝ dk (xk - xk1) := by
    have h2 := mul_le_mul_of_nonneg_left
      (hd_le_lamA.trans (mul_le_mul_of_nonneg_left hsplit_Ay (algoLambda_pos hδ.1 hσ k).le))
      (mul_pos (mul_pos zero_lt_two hγ) hrho_pos).le
    rw [show inner ℝ dk (xk1 - yk) = rhok * ‖dk‖ ^ 2 - inner ℝ dk (xk - xk1) by
      rw [← show inner ℝ (xk - yk) dk = rhok * ‖dk‖ ^ 2 by
        dsimp only [rhok, yk, dk]
        rw [algoRho_apply, stepRho_def, ← algoY_apply, ← algoD_apply,
          div_mul_cancel₀ _ hdk_sq_pos.ne'],
        real_inner_comm dk (xk - yk), ← inner_sub_right]; congr 1; abel] at h2
    linarith [show 2 * γ * rhok * (lam * inner ℝ (A yk) (xk1 - xStar)) =
      2 * γ * lam * rhok * inner ℝ (A yk) (xk1 - xStar) by ring,
      show 2 * γ * rhok * (rhok * ‖dk‖ ^ 2 - inner ℝ dk (xk - xk1)) =
      2 * γ * rhok * (rhok * ‖dk‖ ^ 2) - 2 * γ * rhok * inner ℝ dk (xk - xk1) by ring]
  have hnorm_d : 2 * γ * rhok * inner ℝ dk (xk - xk1) =
      ‖xk - xk1‖ ^ 2 + (γ * rhok) ^ 2 * ‖dk‖ ^ 2 - ‖xk - xk1 - (γ * rhok) • dk‖ ^ 2 := by
    have h := norm_add_sq_eq_add_two_inner (xk - xk1) (-((γ * rhok) • dk))
    rw [show (xk - xk1) + -((γ * rhok) • dk) = xk - xk1 - (γ * rhok) • dk by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (mul_pos hγ hrho_pos).le, mul_pow,
      inner_neg_right, real_inner_smul_right, real_inner_comm dk (xk - xk1)] at h; linarith
  linarith [show -2 * γ * rhok * (rhok * ‖dk‖ ^ 2) + (γ * rhok) ^ 2 * ‖dk‖ ^ 2 =
    -((2 - γ) * γ * rhok ^ 2 * ‖dk‖ ^ 2) by ring]

/-- Scaled one-step squared-distance descent inequality: for every `k : ℕ` and every solution
`xStar ∈ VI(feasibleSet f, A)`, `‖x_{k+1} - xStar‖ ^ 2` decreases by at least
`(1 / (1 + algoScale ... k))` times the projection-contraction dissipation terms. -/
theorem norm_algoX_succ_sub_sq_le (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A)
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A) (hSlater : ∃ xHat, f xHat < 0)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hx₁ : x₁ ∈ feasibleSet f)
    (hxStar : xStar ∈ GameTheory.viSolSet (feasibleSet f) A) (k : ℕ) :
    ‖algoX f Lf A μ δ σ γ x₁ (k + 1) - xStar‖ ^ 2 ≤
      ‖algoX f Lf A μ δ σ γ x₁ k - xStar‖ ^ 2 -
        (1 / (1 + algoScale f Lf A μ δ σ γ x₁ k)) *
          ‖algoX f Lf A μ δ σ γ x₁ k - algoX f Lf A μ δ σ γ x₁ (k + 1) -
            (γ * algoRho f Lf A μ δ σ γ x₁ k) • algoD f Lf A μ δ σ γ x₁ k‖ ^ 2 -
        (1 / (1 + algoScale f Lf A μ δ σ γ x₁ k)) *
          ((2 - γ) * γ * algoRho f Lf A μ δ σ γ x₁ k ^ 2 * ‖algoD f Lf A μ δ σ γ x₁ k‖ ^ 2) := by
  classical
  set xk := algoX f Lf A μ δ σ γ x₁ k; set xk1 := algoX f Lf A μ δ σ γ x₁ (k + 1)
  set yk := algoY f Lf A μ δ σ γ x₁ k; set dk := algoD f Lf A μ δ σ γ x₁ k
  set lam := algoLambda f Lf A μ δ σ γ x₁ k; set rhok := algoRho f Lf A μ δ σ γ x₁ k
  set αk := algoScale f Lf A μ δ σ γ x₁ k
  by_cases heq : xk = yk
  · have hxk1 : xk1 = xk := algoX_eq_of_le_of_eq heq (Nat.le_succ k)
    have hdk0 : dk = 0 := (algoD_eq_zero_iff (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k).mpr heq
    rw [hxk1, hdk0]; simp
  · set zk := xk - (γ * lam * rhok) • A yk
    have hα_eq : αk = movingBallProjScale f Lf xk zk := by
      dsimp only [αk]; rw [algoScale_apply]; split_ifs with hcond
      · exact False.elim (heq hcond)
      · rfl
    have hscale := one_add_movingBallProjScale_mul_norm_sub_sq_le hf_diff hf_conv hLf hSlater
      (algoX_mem_feasibleSet (A := A) (μ := μ) (δ := δ) (σ := σ) (γ := γ) hf_diff hLf hx₁ k)
      (GameTheory.viSolSet_subset hxStar) zk
    rw [← algoX_succ_eq_nearestPointProj heq, ← hα_eq] at hscale
    have hstep :=
      norm_stepZ_sub_sq_sub_le hf_diff hLf hA_pseudo hA_lip hμ hδ hσ hγ.1 hx₁ hxStar heq
    have h1α_pos : 0 < 1 + αk := by
      linarith [algoScale_nonneg (A := A) (μ := μ) (δ := δ) (σ := σ) (γ := γ)
        hf_diff hf_conv hLf hSlater hx₁ k]
    have hdiv := (le_div_iff₀' h1α_pos).mpr (show (1 + αk) * ‖xk1 - xStar‖ ^ 2 ≤
        (1 + αk) * ‖xk - xStar‖ ^ 2 - ‖xk - xk1 - (γ * rhok) • dk‖ ^ 2 -
          (2 - γ) * γ * rhok ^ 2 * ‖dk‖ ^ 2 by linarith)
    rwa [show ((1 + αk) * ‖xk - xStar‖ ^ 2 - ‖xk - xk1 - (γ * rhok) • dk‖ ^ 2 -
        (2 - γ) * γ * rhok ^ 2 * ‖dk‖ ^ 2) / (1 + αk) =
      ‖xk - xStar‖ ^ 2 - (1 / (1 + αk)) * ‖xk - xk1 - (γ * rhok) • dk‖ ^ 2 -
        (1 / (1 + αk)) * ((2 - γ) * γ * rhok ^ 2 * ‖dk‖ ^ 2) by field_simp [h1α_pos.ne']] at hdiv

/-- Unscaled one-step squared-distance descent inequality (with coefficient `1` in place of
`1 / (1 + algoScale ... k)`), valid whenever either `xStar ∈ movingBall f Lf x_k` or the
unprojected trial step `x_k - (γ * λ_k * ρ_k) • A(y_k)` lies in `movingBall f Lf x_k`. -/
theorem norm_algoX_succ_sub_sq_le_unscaled_of_mem_movingBall
    (hf_diff : ContDiff ℝ 1 f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A)
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : 0 < γ) (hx₁ : x₁ ∈ feasibleSet f)
    (hxStar : xStar ∈ GameTheory.viSolSet (feasibleSet f) A) {k : ℕ}
    (hmem : xStar ∈ movingBall f Lf (algoX f Lf A μ δ σ γ x₁ k) ∨
      algoX f Lf A μ δ σ γ x₁ k -
        (γ * algoLambda f Lf A μ δ σ γ x₁ k * algoRho f Lf A μ δ σ γ x₁ k) •
          A (algoY f Lf A μ δ σ γ x₁ k) ∈ movingBall f Lf (algoX f Lf A μ δ σ γ x₁ k)) :
    ‖algoX f Lf A μ δ σ γ x₁ (k + 1) - xStar‖ ^ 2 ≤
      ‖algoX f Lf A μ δ σ γ x₁ k - xStar‖ ^ 2 -
        ‖algoX f Lf A μ δ σ γ x₁ k - algoX f Lf A μ δ σ γ x₁ (k + 1) -
          (γ * algoRho f Lf A μ δ σ γ x₁ k) • algoD f Lf A μ δ σ γ x₁ k‖ ^ 2 -
        (2 - γ) * γ * algoRho f Lf A μ δ σ γ x₁ k ^ 2 * ‖algoD f Lf A μ δ σ γ x₁ k‖ ^ 2 := by
  set xk := algoX f Lf A μ δ σ γ x₁ k; set xk1 := algoX f Lf A μ δ σ γ x₁ (k + 1)
  by_cases heq : xk = algoY f Lf A μ δ σ γ x₁ k
  · have hxk1 : xk1 = xk := algoX_eq_of_le_of_eq heq (Nat.le_succ k)
    have hdk0 := (algoD_eq_zero_iff (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k).mpr heq
    rw [hxk1, hdk0]; simp
  · set zk := xk - (γ * algoLambda f Lf A μ δ σ γ x₁ k * algoRho f Lf A μ δ σ γ x₁ k) •
      A (algoY f Lf A μ δ σ γ x₁ k)
    have hxk1_proj : xk1 = Metric.nearestPointProj (movingBall f Lf xk) zk :=
      algoX_succ_eq_nearestPointProj heq
    have hpyth : ‖xk1 - xStar‖ ^ 2 ≤ ‖zk - xStar‖ ^ 2 - ‖zk - xk1‖ ^ 2 := by
      rcases hmem with hx_in | hz_in
      · rw [hxk1_proj]
        exact norm_nearestPointProj_sub_sq_le
          (nonempty_movingBall (algoX_mem_feasibleSet hf_diff hLf hx₁ k))
          (isClosed_movingBall f Lf xk) (convex_movingBall hLf.pos.le xk) zk hx_in
      · rw [hxk1_proj, nearestPointProj_eq_self_of_mem hz_in, sub_self, norm_zero,
          zero_pow two_ne_zero, sub_zero]
    exact hpyth.trans
      (norm_stepZ_sub_sq_sub_le hf_diff hLf hA_pseudo hA_lip hμ hδ hσ hγ hx₁ hxStar heq)

/-- Explicit two-dimensional smooth convex ellipsoid counterexample on `EuclideanSpace ℝ (Fin 2)`
refuting the unscaled one-step dissipation coefficient `1` when `xStar ∉ movingBall f Lf x_0`:
`f(u) = 4 u_0 ^ 2 + u_1 ^ 2 - 13` (`Lf = 8`), `A(u) = (68 / 5, 12 / 5)` (`L = 1`), `μ = 1 / 2`,
`δ = 1 / 2`, `σ = 195 / 688`, `γ = 7955 / 4563`, `x₁ = (-3 / 4, -1)`, `xStar = (-17 / 10, -6 / 5)`
at step `k = 0`. -/
theorem exists_counterexample_algoX_succ_sub_sq_unscaled :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (Lf : ℝ)
      (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L μ δ σ γ : ℝ)
      (x₁ xStar : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 f ∧ ConvexOn ℝ Set.univ f ∧ IsLipschitzContinuousWith Lf (gradient f) ∧
      GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A ∧
      IsLipschitzContinuousOnWith L (feasibleSet f) A ∧ (∃ xHat, f xHat < 0) ∧
      μ ∈ Set.Ioo (0 : ℝ) 1 ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < σ ∧ γ ∈ Set.Ioo (0 : ℝ) 2 ∧
      x₁ ∈ feasibleSet f ∧ xStar ∈ GameTheory.viSolSet (feasibleSet f) A ∧
      ‖algoX f Lf A μ δ σ γ x₁ 0 - xStar‖ ^ 2 -
          ‖algoX f Lf A μ δ σ γ x₁ 0 - algoX f Lf A μ δ σ γ x₁ 1 -
            (γ * algoRho f Lf A μ δ σ γ x₁ 0) • algoD f Lf A μ δ σ γ x₁ 0‖ ^ 2 -
          (2 - γ) * γ * algoRho f Lf A μ δ σ γ x₁ 0 ^ 2 * ‖algoD f Lf A μ δ σ γ x₁ 0‖ ^ 2 <
        ‖algoX f Lf A μ δ σ γ x₁ 1 - xStar‖ ^ 2 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 4 * u 0 ^ 2 + u 1 ^ 2 - 13
  let aVec : EuclideanSpace ℝ (Fin 2) := !₂[68 / 5, 12 / 5]
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ aVec
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[-3 / 4, -1]
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[-17 / 10, -6 / 5]
  have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hinner_eq : ∀ u w : EuclideanSpace ℝ (Fin 2), inner ℝ u w = u 0 * w 0 + u 1 * w 1 :=
    fun u w ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  have hnorm_of_sq : ∀ (u : EuclideanSpace ℝ (Fin 2)) (q : ℝ), 0 ≤ q →
      u 0 ^ 2 + u 1 ^ 2 = q ^ 2 → ‖u‖ = q := fun u q hq hsq ↦ by
    rw [← Real.sqrt_sq (norm_nonneg u), hnorm_sq u, hsq, Real.sqrt_sq hq]
  let l0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ !₂[1, 0]
  let l1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ !₂[0, 1]
  have he0 : (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) = l0 := by
    ext w; rw [innerSL_apply_apply, hinner_eq]; simp
  have he1 : (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) = l1 := by
    ext w; rw [innerSL_apply_apply, hinner_eq]; simp
  have hgrad_f : ∀ u : EuclideanSpace ℝ (Fin 2), gradient f u = !₂[8 * u 0, 2 * u 1] := fun u ↦ by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    refine (((((he0 ▸ l0.hasFDerivAt (x := u)).pow 2).const_mul 4).add
      ((he1 ▸ l1.hasFDerivAt (x := u)).pow 2)).sub_const 13).congr_fderiv ?_
    ext w; simp [l0, l1, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, hinner_eq]; ring
  have hf_diff : ContDiff ℝ 1 f :=
    ((contDiff_const.mul ((he0 ▸ l0.contDiff).pow 2)).add
      ((he1 ▸ l1.contDiff).pow 2)).sub contDiff_const
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ by
    dsimp only [f]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hq (x y : ℝ) : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      have hid : (a * x + b * y) ^ 2 = (a + b) * (a * x ^ 2 + b * y ^ 2) - a * b * (x - y) ^ 2 := by
        ring
      rw [hab, one_mul] at hid; linarith [show 0 ≤ a * b * (x - y) ^ 2 by positivity]
    nlinarith [hq (u 0) (w 0), hq (u 1) (w 1)]⟩
  have hLf : IsLipschitzContinuousWith 8 (gradient f) := ⟨by norm_num, fun u w ↦ by
    rw [hgrad_f u, hgrad_f w]
    have h := Real.sqrt_le_sqrt (show
      ‖(!₂[8 * u 0, 2 * u 1] : EuclideanSpace ℝ (Fin 2)) - !₂[8 * w 0, 2 * w 1]‖ ^ 2 ≤
        (8 * ‖u - w‖) ^ 2 by rw [hnorm_sq, mul_pow, hnorm_sq]; simp; nlinarith [sq (u 1 - w 1)])
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h⟩
  have hA_mono : IsMonotoneOperator A := fun u w ↦ by dsimp only [A]; rw [sub_self, inner_zero_left]
  have hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A :=
    (isPseudoMonotoneOperator_iff_on_univ.mp
      (isPseudoMonotoneOperator_of_isMonotoneOperator hA_mono)).mono (subset_univ _)
  have hSlater : ∃ xHat, f xHat < 0 := ⟨0, by dsimp only [f]; norm_num⟩
  have hx₁ : x₁ ∈ feasibleSet f := by rw [mem_feasibleSet_iff]; dsimp only [f, x₁]; simp; norm_num
  refine ⟨f, 8, A, 1, 1 / 2, 1 / 2, 195 / 688, 7955 / 4563, x₁, xStar, hf_diff, hf_conv, hLf,
    hA_pseudo, ⟨zero_lt_one, fun u _ w _ ↦ by simp [A]⟩, hSlater, by norm_num, by norm_num,
    by norm_num, by norm_num, hx₁, mem_viSolSet_of_eq_zero_or_frontier hf_diff hf_conv
      (Or.inr ⟨(mem_frontier_feasibleSet_iff_eq_zero hf_diff hf_conv hSlater).mpr
        (by dsimp only [f, xStar]; simp; norm_num), 1, zero_lt_one,
        by rw [hgrad_f xStar]; ext i; fin_cases i <;> simp [A, aVec, xStar] <;> norm_num⟩), ?_⟩
  let c : EuclideanSpace ℝ (Fin 2) := !₂[0, -3 / 4]
  have hball0 : movingBall f 8 x₁ = Metric.closedBall c (7 / 4) := by
    rw [movingBall_eq_closedBall (by norm_num) (by
        rw [movingBallRadSq_def, hgrad_f x₁, hnorm_sq]; dsimp only [f, x₁]; simp; norm_num),
      show movingBallCenter f 8 x₁ = c by
        rw [movingBallCenter_apply, hgrad_f x₁]; ext i; fin_cases i <;> simp [x₁, c]; norm_num,
      show movingBallRadius f 8 x₁ = 7 / 4 by
        rw [movingBallRadius_def, movingBallRadSq_def, hgrad_f x₁, hnorm_sq, show
          (1 / 8 ^ 2 : ℝ) * ((!₂[8 * x₁ 0, 2 * x₁ 1] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
            (!₂[8 * x₁ 0, 2 * x₁ 1] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) - 2 / 8 * f x₁ =
            (7 / 4 : ℝ) ^ 2 by dsimp only [f, x₁]; simp; norm_num, Real.sqrt_sq (by norm_num)]]
  have hlam0 : lineSearchStep f 8 A (1 / 2) (1 / 2) (195 / 688) x₁ = 195 / 688 := by
    rw [lineSearchStep_def, lineSearchExp_def, Nat.eq_zero_of_le_zero (Nat.sInf_le (by
      rw [Set.mem_ofPred_eq, lineSearchCond_iff]; simp only [A, sub_self, norm_zero, mul_zero]
      positivity)), pow_zero, mul_one]
  let y0 : EuclideanSpace ℝ (Fin 2) := !₂[-693 / 404, -443 / 404]
  have hy0 : stepY f 8 A (1 / 2) (1 / 2) (195 / 688) x₁ = y0 := by
    rw [stepY_def, hlam0, hball0, nearestPointProj_closedBall (c := c) (by norm_num)]
    have hdiff : (x₁ - (195 / 688 : ℝ) • A x₁) - c = !₂[-198 / 43, -40 / 43] := by
      ext i; fin_cases i <;> simp [x₁, A, aVec, c] <;> norm_num
    have hnd : ‖(x₁ - (195 / 688 : ℝ) • A x₁) - c‖ = 202 / 43 := by
      rw [hdiff]; exact hnorm_of_sq _ (202 / 43) (by norm_num) (by simp; norm_num)
    split_ifs with hin
    · exfalso; rw [mem_closedBall_iff_norm, hnd] at hin; norm_num at hin
    · rw [hnd, hdiff]; ext i; fin_cases i <;> simp [c, y0] <;> norm_num
  have hd0 : stepD f 8 A (1 / 2) (1 / 2) (195 / 688) x₁ = x₁ - y0 := by
    rw [stepD_def, hy0]; simp [A]
  have hrho0 : stepRho f 8 A (1 / 2) (1 / 2) (195 / 688) x₁ = 1 := by
    rw [stepRho_def, hy0, hd0, real_inner_self_eq_norm_sq]
    exact div_self (by rw [hnorm_sq]; simp [x₁, y0]; norm_num : 0 < ‖x₁ - y0‖ ^ 2).ne'
  let xn : EuclideanSpace ℝ (Fin 2) := !₂[-3059 / 1780, -1923 / 1780]
  have hx1 : algoX f 8 A (1 / 2) (1 / 2) (195 / 688) (7955 / 4563) x₁ 1 = xn := by
    classical
    rw [algoX_succ, algoX_zero, algoStep_def, hy0, hlam0, hrho0]; split_ifs with hs
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs
      simp [y0, x₁] at h0; norm_num at h0
    · rw [hball0, nearestPointProj_closedBall (c := c) (by norm_num)]
      have hdiff : (x₁ - ((7955 / 4563 : ℝ) * (195 / 688) * 1) • A y0) - c =
          !₂[-874 / 117, -168 / 117] := by
        ext i; fin_cases i <;> simp [x₁, A, aVec, c] <;> norm_num
      have hnd : ‖(x₁ - ((7955 / 4563 : ℝ) * (195 / 688) * 1) • A y0) - c‖ = 890 / 117 := by
        rw [hdiff]; exact hnorm_of_sq _ (890 / 117) (by norm_num) (by simp; norm_num)
      split_ifs with hin
      · exfalso; rw [mem_closedBall_iff_norm, hnd] at hin; norm_num at hin
      · rw [hnd, hdiff]; ext i; fin_cases i <;> simp [c, xn] <;> norm_num
  rw [algoX_zero, hx1, algoRho_apply, algoX_zero, hrho0, algoD_apply, algoX_zero, hd0,
    hnorm_sq (x₁ - xStar), hnorm_sq (x₁ - xn - ((7955 / 4563 : ℝ) * 1) • (x₁ - y0)),
    hnorm_sq (x₁ - y0), hnorm_sq (xn - xStar)]; simp [x₁, xStar, y0, xn]; norm_num

end BoundaryScalingAndDescent

/-! ### Fejér Monotonicity and Full-Sequence Convergence -/

section FejerAndConvergence

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lf : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L μ δ σ γ : ℝ}
  {x₁ : EuclideanSpace ℝ (Fin n)}

/-- Norm non-expansiveness `‖x_{k+1} - xStar‖ ≤ ‖x_k - xStar‖` toward any solution
`xStar ∈ VI(feasibleSet f, A)`. -/
theorem norm_algoX_succ_sub_le (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A)
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A) (hSlater : ∃ xHat, f xHat < 0)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hx₁ : x₁ ∈ feasibleSet f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ GameTheory.viSolSet (feasibleSet f) A)
    (k : ℕ) :
    ‖algoX f Lf A μ δ σ γ x₁ (k + 1) - xStar‖ ≤ ‖algoX f Lf A μ δ σ γ x₁ k - xStar‖ := by
  have hdesc := norm_algoX_succ_sub_sq_le hf_diff hf_conv hLf hA_pseudo hA_lip hSlater
    hμ hδ hσ hγ hx₁ hxStar k
  have hα_nn := algoScale_nonneg (A := A) (μ := μ) (δ := δ) (σ := σ) (γ := γ)
    hf_diff hf_conv hLf hSlater hx₁ k
  have h2γ : 0 ≤ 2 - γ := (sub_pos.mpr hγ.2).le; have hγ_nn : 0 ≤ γ := hγ.1.le
  have ht1 : 0 ≤ (1 / (1 + algoScale f Lf A μ δ σ γ x₁ k)) *
      ‖algoX f Lf A μ δ σ γ x₁ k - algoX f Lf A μ δ σ γ x₁ (k + 1) -
        (γ * algoRho f Lf A μ δ σ γ x₁ k) • algoD f Lf A μ δ σ γ x₁ k‖ ^ 2 := by positivity
  have ht2 : 0 ≤ (1 / (1 + algoScale f Lf A μ δ σ γ x₁ k)) *
      ((2 - γ) * γ * algoRho f Lf A μ δ σ γ x₁ k ^ 2 * ‖algoD f Lf A μ δ σ γ x₁ k‖ ^ 2) := by
    positivity
  have h := Real.sqrt_le_sqrt (show ‖algoX f Lf A μ δ σ γ x₁ (k + 1) - xStar‖ ^ 2 ≤
    ‖algoX f Lf A μ δ σ γ x₁ k - xStar‖ ^ 2 by linarith)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- Fejér monotonicity of `algoX` with respect to `GameTheory.viSolSet (feasibleSet f) A`. -/
theorem isFejerMonotone_algoX (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A)
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A) (hSlater : ∃ xHat, f xHat < 0)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hx₁ : x₁ ∈ feasibleSet f) :
    IsFejerMonotone (GameTheory.viSolSet (feasibleSet f) A) (algoX f Lf A μ δ σ γ x₁) :=
  fun _ hxStar k ↦ by
    simpa only [dist_eq_norm] using
      norm_algoX_succ_sub_le hf_diff hf_conv hLf hA_pseudo hA_lip hSlater hμ hδ hσ hγ hx₁ hxStar k

/-- Boundedness of the iterate range `Set.range (algoX ...)` when `VI(feasibleSet f, A)` is
nonempty. -/
theorem isBounded_range_algoX (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A)
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A) (hSlater : ∃ xHat, f xHat < 0)
    (hSol : (GameTheory.viSolSet (feasibleSet f) A).Nonempty)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hx₁ : x₁ ∈ feasibleSet f) :
    Bornology.IsBounded (Set.range (algoX f Lf A μ δ σ γ x₁)) :=
  (isFejerMonotone_algoX hf_diff hf_conv hLf hA_pseudo hA_lip hSlater hμ hδ hσ hγ
    hx₁).isBounded_range hSol

/-- Uniform upper bound on the moving-ball boundary scaling factor `algoScale ... k` along the
bounded Fejér-monotone trajectory. -/
theorem exists_algoScale_le (hf_diff : ContDiff ℝ 1 f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A)
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A) (hSlater : ∃ xHat, f xHat < 0)
    (hSol : (GameTheory.viSolSet (feasibleSet f) A).Nonempty)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hx₁ : x₁ ∈ feasibleSet f) :
    ∃ αMax : ℝ, 0 ≤ αMax ∧ ∀ k : ℕ, algoScale f Lf A μ δ σ γ x₁ k ≤ αMax := by
  classical
  obtain ⟨RX, hRX⟩ := (isBounded_range_algoX hf_diff hf_conv hLf hA_pseudo hA_lip hSlater hSol
    hμ hδ hσ hγ hx₁).subset_closedBall 0
  have hK_cpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) RX ∩ feasibleSet f) :=
    (isCompact_closedBall 0 RX).inter_right (isClosed_feasibleSet hf_diff.continuous)
  have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) RX ∩ feasibleSet f).Nonempty :=
    ⟨x₁, hRX ⟨0, rfl⟩, hx₁⟩
  have hcont_r : Continuous (movingBallRadius f Lf) :=
    Continuous.congr (f := fun x ↦ Real.sqrt ((1 / Lf ^ 2) * ‖gradient f x‖ ^ 2 - (2 / Lf) * f x))
      (by have := hLf.lipschitzWith.continuous; have := hf_diff.continuous; fun_prop)
      fun x ↦ by rw [movingBallRadius_def, movingBallRadSq_def]
  obtain ⟨xMin, hxMin_mem, hxMin_le⟩ := hK_cpt.exists_isMinOn hK_ne hcont_r.continuousOn
  obtain ⟨xMaxR, -, hxMaxR_ge⟩ := hK_cpt.exists_isMaxOn hK_ne hcont_r.continuousOn
  set rMin := movingBallRadius f Lf xMin; set rMax := movingBallRadius f Lf xMaxR
  have hrMin_pos : 0 < rMin := movingBallRadius_pos hf_diff hf_conv hLf hSlater hxMin_mem.2
  set Rg := ‖gradient f 0‖ + Lf * RX
  have hgrad_le : ∀ k, ‖gradient f (algoX f Lf A μ δ σ γ x₁ k)‖ ≤ Rg := fun k ↦ by
    have hlip := hLf.norm_sub_le (algoX f Lf A μ δ σ γ x₁ k) 0; rw [sub_zero] at hlip
    linarith [norm_le_norm_sub_add (gradient f (algoX f Lf A μ δ σ γ x₁ k)) (gradient f 0),
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hRX ⟨k, rfl⟩)) hLf.pos.le]
  have hy_bdd : ∀ k, ‖algoY f Lf A μ δ σ γ x₁ k‖ ≤ RX + (1 / Lf) * Rg + rMax := fun k ↦ by
    set xk := algoX f Lf A μ δ σ γ x₁ k
    have hxk_feas := algoX_mem_feasibleSet (A := A) (μ := μ) (δ := δ) (σ := σ) (γ := γ)
      hf_diff hLf hx₁ k
    have hy_ball := algoY_mem_movingBall (A := A) (μ := μ) (δ := δ) (σ := σ) (γ := γ)
      hf_diff hLf hx₁ k
    rw [movingBall_eq_closedBall hLf.pos
      (movingBallRadSq_pos hf_diff hf_conv hLf hSlater hxk_feas).le,
      mem_closedBall_iff_norm] at hy_ball
    have h1 := norm_sub_le xk ((1 / Lf) • gradient f xk)
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hLf.pos.le),
      ← movingBallCenter_apply] at h1
    linarith [mem_closedBall_zero_iff.mp (hRX ⟨k, rfl⟩),
      mul_le_mul_of_nonneg_left (hgrad_le k) (one_div_nonneg.mpr hLf.pos.le),
      show movingBallRadius f Lf xk ≤ rMax from hxMaxR_ge ⟨hRX ⟨k, rfl⟩, hxk_feas⟩,
      norm_le_norm_sub_add (algoY f Lf A μ δ σ γ x₁ k) (movingBallCenter f Lf xk)]
  set RA := ‖A x₁‖ + L * (RX + (1 / Lf) * Rg + rMax + ‖x₁‖)
  have hAy_le : ∀ k, ‖A (algoY f Lf A μ δ σ γ x₁ k)‖ ≤ RA := fun k ↦ by
    have hlip := hA_lip.norm_sub_le
      (algoY_mem_feasibleSet (A := A) (μ := μ) (δ := δ) (σ := σ) (γ := γ) hf_diff hLf hx₁ k) hx₁
    have hsub : ‖algoY f Lf A μ δ σ γ x₁ k - x₁‖ ≤ RX + (1 / Lf) * Rg + rMax + ‖x₁‖ :=
      (norm_sub_le (algoY f Lf A μ δ σ γ x₁ k) x₁).trans (by linarith [hy_bdd k])
    linarith [norm_le_norm_sub_add (A (algoY f Lf A μ δ σ γ x₁ k)) (A x₁),
      mul_le_mul_of_nonneg_left hsub hA_lip.pos.le]
  set Zmax := (1 / Lf) * Rg + (2 * σ / (1 - μ)) * RA
  have hZ_nn : 0 ≤ Zmax / rMin := div_nonneg (add_nonneg
    (mul_nonneg (one_div_nonneg.mpr hLf.pos.le) ((norm_nonneg _).trans (hgrad_le 0)))
    (mul_nonneg (div_nonneg (by positivity) (sub_pos.mpr hμ.2).le)
      ((norm_nonneg _).trans (hAy_le 0)))) hrMin_pos.le
  refine ⟨Zmax / rMin, hZ_nn, fun k ↦ ?_⟩
  rw [algoScale_apply]; split_ifs with heq
  · exact hZ_nn
  · rw [movingBallProjScale_def]; split_ifs with hz
    · exact hZ_nn
    · set xk := algoX f Lf A μ δ σ γ x₁ k; set yk := algoY f Lf A μ δ σ γ x₁ k
      set lam := algoLambda f Lf A μ δ σ γ x₁ k; set rhok := algoRho f Lf A μ δ σ γ x₁ k
      set zk := xk - (γ * lam * rhok) • A yk
      have hrho_pos := algoRho_pos hf_diff hLf hA_lip hμ hδ hσ hx₁ heq
      have hcoef_le : γ * lam * rhok ≤ 2 * σ / (1 - μ) := by
        have hlam_le := (min_le_algoLambda_and_le_sigma (γ := γ) hf_diff hLf hA_lip
          hμ hδ hσ hx₁ k).2
        simpa only [mul_one_div] using mul_le_mul (show γ * lam ≤ 2 * σ by
          nlinarith [hγ.2, (algoLambda_pos (f := f) (Lf := Lf) (A := A) (μ := μ) (γ := γ)
            (x₁ := x₁) hδ.1 hσ k).le])
          (algoRho_le hf_diff hLf hA_lip hμ hδ hσ hx₁ heq) hrho_pos.le (by positivity)
      have hzc_le : ‖zk - movingBallCenter f Lf xk‖ ≤ Zmax := by
        rw [show zk - movingBallCenter f Lf xk =
            (1 / Lf) • gradient f xk - (γ * lam * rhok) • A yk by
          dsimp only [zk]; rw [movingBallCenter_apply]; abel]
        have htri := norm_sub_le ((1 / Lf) • gradient f xk) ((γ * lam * rhok) • A yk)
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hLf.pos.le), norm_smul,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg hγ.1.le (algoLambda_pos hδ.1 hσ k).le)
            hrho_pos.le)] at htri
        linarith [mul_le_mul_of_nonneg_left (hgrad_le k) (one_div_nonneg.mpr hLf.pos.le),
          mul_le_mul hcoef_le (hAy_le k) (norm_nonneg _)
            (div_nonneg (by positivity) (sub_pos.mpr hμ.2).le)]
      have hrk_pos := movingBallRadius_algoX_pos (A := A) (μ := μ) (δ := δ) (σ := σ) (γ := γ)
        hf_diff hf_conv hLf hSlater hx₁ k
      exact (div_le_div_of_nonneg_right (by linarith) hrk_pos.le).trans
        ((div_le_div_of_nonneg_right hzc_le hrk_pos.le).trans
          (div_le_div_of_nonneg_left ((norm_nonneg _).trans hzc_le) hrMin_pos
            (hxMin_le ⟨hRX ⟨k, rfl⟩, algoX_mem_feasibleSet hf_diff hLf hx₁ k⟩)))

/-- Square-summability `Summable (fun k ↦ ‖x_k - y_k‖ ^ 2)` of the extragradient residual. -/
theorem summable_norm_algoX_sub_algoY_sq (hf_diff : ContDiff ℝ 1 f)
    (hf_conv : ConvexOn ℝ Set.univ f) (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A)
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A) (hSlater : ∃ xHat, f xHat < 0)
    (hSol : (GameTheory.viSolSet (feasibleSet f) A).Nonempty)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hx₁ : x₁ ∈ feasibleSet f) :
    Summable (fun k ↦ ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖ ^ 2) := by
  obtain ⟨xStar, hxStar⟩ := hSol
  obtain ⟨αMax, hαMax_nn, hαMax_ge⟩ := exists_algoScale_le hf_diff hf_conv hLf hA_pseudo hA_lip
    hSlater ⟨xStar, hxStar⟩ hμ hδ hσ hγ hx₁
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2; have h1pμ_pos : 0 < 1 + μ := by linarith [hμ.1]
  have h2γ_pos : 0 < 2 - γ := sub_pos.mpr hγ.2; have hγ_pos : 0 < γ := hγ.1
  set c0 := (1 / (1 + αMax)) * ((2 - γ) * γ * ((1 - μ) / (1 + μ) ^ 2) ^ 2 * (1 - μ) ^ 2)
  have hc0_pos : 0 < c0 := by positivity
  have hrec : ∀ k, ‖algoX f Lf A μ δ σ γ x₁ (k + 1) - xStar‖ ^ 2 ≤
      ‖algoX f Lf A μ δ σ γ x₁ k - xStar‖ ^ 2 -
        c0 * ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖ ^ 2 + 0 := fun k ↦ by
    rw [add_zero]
    by_cases heq : algoX f Lf A μ δ σ γ x₁ k = algoY f Lf A μ δ σ γ x₁ k
    · rw [algoX_eq_of_le_of_eq heq (Nat.le_succ k), heq, sub_self, norm_zero, zero_pow two_ne_zero,
        mul_zero, sub_zero]
    · have hdesc := norm_algoX_succ_sub_sq_le hf_diff hf_conv hLf hA_pseudo hA_lip hSlater
        hμ hδ hσ hγ hx₁ hxStar k
      have hα_nn := algoScale_nonneg (A := A) (μ := μ) (δ := δ) (σ := σ) (γ := γ)
        hf_diff hf_conv hLf hSlater hx₁ k
      have hinv_ge : 1 / (1 + αMax) ≤ 1 / (1 + algoScale f Lf A μ δ σ γ x₁ k) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [hαMax_ge k])
      have hrho_sq : ((1 - μ) / (1 + μ) ^ 2) ^ 2 ≤ algoRho f Lf A μ δ σ γ x₁ k ^ 2 := by
        have h := mul_self_le_mul_self (by positivity)
          (algoRho_ge hf_diff hLf hA_lip hμ hδ hσ hx₁ heq)
        linarith [sq ((1 - μ) / (1 + μ) ^ 2), sq (algoRho f Lf A μ δ σ γ x₁ k)]
      have hd_sq : (1 - μ) ^ 2 * ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖ ^ 2 ≤
          ‖algoD f Lf A μ δ σ γ x₁ k‖ ^ 2 := by
        have h := mul_self_le_mul_self (by positivity)
          (one_sub_mul_norm_le_norm_algoD (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ k)
        linarith [sq (1 - μ), sq ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖,
          sq ‖algoD f Lf A μ δ σ γ x₁ k‖]
      have hm := mul_le_mul hinv_ge (mul_le_mul_of_nonneg_left
        (mul_le_mul hrho_sq hd_sq (by positivity) (by positivity))
        (by positivity : 0 ≤ (2 - γ) * γ)) (by positivity) (by positivity)
      have ht1_nn : 0 ≤ (1 / (1 + algoScale f Lf A μ δ σ γ x₁ k)) *
          ‖algoX f Lf A μ δ σ γ x₁ k - algoX f Lf A μ δ σ γ x₁ (k + 1) -
            (γ * algoRho f Lf A μ δ σ γ x₁ k) • algoD f Lf A μ δ σ γ x₁ k‖ ^ 2 := by positivity
      dsimp only [c0]; linarith
  simpa only [inv_mul_cancel_left₀ hc0_pos.ne'] using ((quasi_fejer_additive
    (u := fun k ↦ ‖algoX f Lf A μ δ σ γ x₁ k - xStar‖ ^ 2)
    (b := fun k ↦ c0 * ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖ ^ 2)
    (ε := fun _ ↦ 0) (fun _ ↦ sq_nonneg _) (fun _ ↦ mul_nonneg hc0_pos.le (sq_nonneg _))
    (fun _ ↦ le_rfl) hrec summable_zero).1).mul_left c0⁻¹

/-- Asymptotic regularity `‖x_k - y_k‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_algoX_sub_algoY_zero (hf_diff : ContDiff ℝ 1 f)
    (hf_conv : ConvexOn ℝ Set.univ f) (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A)
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A) (hSlater : ∃ xHat, f xHat < 0)
    (hSol : (GameTheory.viSolSet (feasibleSet f) A).Nonempty)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hx₁ : x₁ ∈ feasibleSet f) :
    Tendsto (fun k ↦ ‖algoX f Lf A μ δ σ γ x₁ k - algoY f Lf A μ δ σ γ x₁ k‖) atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (summable_norm_algoX_sub_algoY_sq hf_diff hf_conv hLf hA_pseudo hA_lip hSlater hSol
      hμ hδ hσ hγ hx₁).tendsto_atTop_zero
  rw [Function.comp_def, Real.sqrt_zero] at hsqrt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Full-sequence convergence of `algoX` to a variational inequality solution
`p ∈ GameTheory.viSolSet (feasibleSet f) A` for a `C¹` convex sublevel set with `L_f`-Lipschitz
gradient satisfying Slater's condition and a pseudo-monotone `L`-Lipschitz operator on
`feasibleSet f` with nonempty solution set. -/
theorem exists_mem_viSolSet_and_tendsto_algoX (hf_diff : ContDiff ℝ 1 f)
    (hf_conv : ConvexOn ℝ Set.univ f) (hLf : IsLipschitzContinuousWith Lf (gradient f))
    (hA_pseudo : GameTheory.IsPseudoMonotoneOperatorOn (feasibleSet f) A)
    (hA_lip : IsLipschitzContinuousOnWith L (feasibleSet f) A) (hSlater : ∃ xHat, f xHat < 0)
    (hSol : (GameTheory.viSolSet (feasibleSet f) A).Nonempty)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hx₁ : x₁ ∈ feasibleSet f) :
    ∃ p ∈ GameTheory.viSolSet (feasibleSet f) A,
      Tendsto (algoX f Lf A μ δ σ γ x₁) atTop (𝓝 p) := by
  have hfejer := isFejerMonotone_algoX hf_diff hf_conv hLf hA_pseudo hA_lip hSlater
    hμ hδ hσ hγ hx₁
  have hdiff_lim := tendsto_norm_algoX_sub_algoY_zero hf_diff hf_conv hLf hA_pseudo hA_lip hSlater
    hSol hμ hδ hσ hγ hx₁
  obtain ⟨RX, hRX⟩ := (hfejer.isBounded_range hSol).subset_closedBall 0
  obtain ⟨xBar, -, φ, hφ, hxBar_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) RX).tendsto_subseq fun k ↦ hRX ⟨k, rfl⟩
  have hxBar_lim' : Tendsto (fun m ↦ algoX f Lf A μ δ σ γ x₁ (φ m)) atTop (𝓝 xBar) := hxBar_lim
  have hxBar_feas : xBar ∈ feasibleSet f :=
    (isClosed_feasibleSet hf_diff.continuous).mem_of_tendsto hxBar_lim'
      (Eventually.of_forall fun m ↦ algoX_mem_feasibleSet hf_diff hLf hx₁ (φ m))
  have hxy_sub : Tendsto (fun m ↦
      ‖algoX f Lf A μ δ σ γ x₁ (φ m) - algoY f Lf A μ δ σ γ x₁ (φ m)‖) atTop (𝓝 0) :=
    hdiff_lim.comp hφ.tendsto_atTop
  have hy_lim : Tendsto (fun m ↦ algoY f Lf A μ δ σ γ x₁ (φ m)) atTop (𝓝 xBar) := by
    have hdiff := hxBar_lim'.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hxy_sub)
    rw [sub_zero] at hdiff; exact hdiff.congr fun _ ↦ sub_sub_cancel _ _
  obtain ⟨w, hw_lt⟩ := slater_movingBall hf_diff hf_conv hLf hSlater hxBar_feas
  have hcont_g : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 + inner ℝ (gradient f p.1) (p.2 - p.1) + (Lf / 2) * ‖p.2 - p.1‖ ^ 2) := by
    have hcont_grad : Continuous (gradient f) := hLf.lipschitzWith.continuous
    have hcont_f : Continuous f := hf_diff.continuous; fun_prop
  have hint_var : ∀ w' : EuclideanSpace ℝ (Fin n),
      f xBar + inner ℝ (gradient f xBar) (w' - xBar) + (Lf / 2) * ‖w' - xBar‖ ^ 2 < 0 →
        0 ≤ inner ℝ (A xBar) (w' - xBar) := fun w' hw'_lt ↦ by
    have hcont_w' : Continuous (fun x ↦
        f x + inner ℝ (gradient f x) (w' - x) + (Lf / 2) * ‖w' - x‖ ^ 2) :=
      hcont_g.comp (Continuous.prodMk continuous_id continuous_const)
    have hev_mem : ∀ᶠ m in atTop, w' ∈ movingBall f Lf (algoX f Lf A μ δ σ γ x₁ (φ m)) :=
      ((tendsto_order.mp ((hcont_w'.tendsto xBar).comp hxBar_lim')).2 0 hw'_lt).mono
        fun _ hm ↦ mem_movingBall_iff.mpr (le_of_lt hm)
    set lamMin := min σ (μ * δ / L)
    have hlamMin_pos : 0 < lamMin := lt_min hσ (div_pos (mul_pos hμ.1 hδ.1) hA_lip.pos)
    have hev_ineq : ∀ᶠ m in atTop,
        lamMin * inner ℝ (A (algoX f Lf A μ δ σ γ x₁ (φ m)))
          (algoY f Lf A μ δ σ γ x₁ (φ m) - w') ≤
          ‖algoX f Lf A μ δ σ γ x₁ (φ m) - algoY f Lf A μ δ σ γ x₁ (φ m)‖ *
            ‖algoY f Lf A μ δ σ γ x₁ (φ m) - w'‖ :=
      hev_mem.mono fun m hm_in ↦ by
        set xk := algoX f Lf A μ δ σ γ x₁ (φ m); set yk := algoY f Lf A μ δ σ γ x₁ (φ m)
        set lam := algoLambda f Lf A μ δ σ γ x₁ (φ m)
        have hproj' : 0 ≤ inner ℝ (xk - lam • A xk - yk) (yk - w') := by
          simpa only [yk, algoY_apply, stepY_def, lam, algoLambda_apply] using
            inner_sub_nearestPointProj_nonneg
              (nonempty_movingBall (algoX_mem_feasibleSet hf_diff hLf hx₁ (φ m)))
              (isClosed_movingBall f Lf xk) (convex_movingBall hLf.pos.le xk) (xk - lam • A xk)
              hm_in
        rw [show xk - lam • A xk - yk = (xk - yk) - lam • A xk by abel,
          inner_sub_left, real_inner_smul_left] at hproj'
        have h1 : lam * inner ℝ (A xk) (yk - w') ≤ ‖xk - yk‖ * ‖yk - w'‖ :=
          (show lam * inner ℝ (A xk) (yk - w') ≤ inner ℝ (xk - yk) (yk - w') by linarith).trans
            (real_inner_le_norm (xk - yk) (yk - w'))
        by_cases hpos_in : 0 ≤ inner ℝ (A xk) (yk - w')
        · exact (mul_le_mul_of_nonneg_right
            (min_le_algoLambda_and_le_sigma (γ := γ) hf_diff hLf hA_lip hμ hδ hσ hx₁ (φ m)).1
            hpos_in).trans h1
        · exact (mul_nonpos_of_nonneg_of_nonpos hlamMin_pos.le
            (le_of_lt (not_le.mp hpos_in))).trans (by positivity)
    have hAx_lim : Tendsto (fun m ↦ A (algoX f Lf A μ δ σ γ x₁ (φ m))) atTop (𝓝 (A xBar)) :=
      (hA_lip.lipschitzOnWith.continuousOn.continuousWithinAt hxBar_feas).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxBar_lim'
          (Eventually.of_forall fun m ↦ algoX_mem_feasibleSet hf_diff hLf hx₁ (φ m)))
    have hlhs : Tendsto (fun m ↦ lamMin * inner ℝ (A (algoX f Lf A μ δ σ γ x₁ (φ m)))
        (algoY f Lf A μ δ σ γ x₁ (φ m) - w')) atTop (𝓝 (lamMin * inner ℝ (A xBar) (xBar - w'))) :=
      tendsto_const_nhds.mul (Filter.Tendsto.inner hAx_lim (hy_lim.sub tendsto_const_nhds))
    have hrhs : Tendsto (fun m ↦
        ‖algoX f Lf A μ δ σ γ x₁ (φ m) - algoY f Lf A μ δ σ γ x₁ (φ m)‖ *
          ‖algoY f Lf A μ δ σ γ x₁ (φ m) - w'‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hxy_sub.mul ((hy_lim.sub tendsto_const_nhds).norm)
    have hneg := nonpos_of_mul_nonpos_right (le_of_tendsto_of_tendsto hlhs hrhs hev_ineq)
      hlamMin_pos
    rw [show w' - xBar = -(xBar - w') by abel, inner_neg_right]; linarith
  have hxBar_sol : xBar ∈ GameTheory.viSolSet (feasibleSet f) A := by
    refine stationary_movingBall_mem_viSolSet hf_diff hf_conv hLf hSlater hxBar_feas fun z hz ↦ ?_
    have hz_val := mem_movingBall_iff.mp hz
    set seq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
      ((1 : ℝ) / (j + 2 : ℝ)) • w + (1 - (1 : ℝ) / (j + 2 : ℝ)) • z
    have hseq_ineq : ∀ j : ℕ, 0 ≤ inner ℝ (A xBar) (seq j - xBar) := fun j ↦ by
      apply hint_var; set t : ℝ := (1 : ℝ) / (j + 2 : ℝ)
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      have ht_lt1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by positivity)]; linarith
      have h1t_nn : 0 ≤ 1 - t := (sub_pos.mpr ht_lt1).le
      have hnorm_conv : ‖t • (w - xBar) + (1 - t) • (z - xBar)‖ ^ 2 ≤
          t * ‖w - xBar‖ ^ 2 + (1 - t) * ‖z - xBar‖ ^ 2 := by
        have htri : ‖t • (w - xBar) + (1 - t) • (z - xBar)‖ ≤
            t * ‖w - xBar‖ + (1 - t) * ‖z - xBar‖ :=
          (norm_add_le _ _).trans_eq (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg h1t_nn])
        have hsq := mul_self_le_mul_self (norm_nonneg _) htri
        nlinarith [sq ‖t • (w - xBar) + (1 - t) • (z - xBar)‖, sq ‖w - xBar‖, sq ‖z - xBar‖,
          show 0 ≤ t * (1 - t) * (‖w - xBar‖ - ‖z - xBar‖) ^ 2 by positivity]
      rw [show seq j - xBar = t • (w - xBar) + (1 - t) • (z - xBar) by
          dsimp only [seq, t]; ext i; simp; ring,
        inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left hnorm_conv (div_nonneg hLf.pos.le zero_le_two),
        mul_lt_mul_of_pos_left hw_lt ht_pos, mul_nonpos_of_nonneg_of_nonpos h1t_nn hz_val]
    have hlim_t : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have hseq_lim : Tendsto seq atTop (𝓝 z) := by
      simpa only [zero_smul, sub_zero, one_smul, zero_add] using
        (hlim_t.smul_const w).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_t).smul_const z)
    exact ge_of_tendsto (Filter.Tendsto.inner tendsto_const_nhds (hseq_lim.sub tendsto_const_nhds))
      (Eventually.of_forall hseq_ineq)
  obtain ⟨dlim, -, hd_lim⟩ := hfejer.exists_tendsto_dist hxBar_sol
  have hd0 : dlim = 0 := tendsto_nhds_unique (hd_lim.comp hφ.tendsto_atTop)
    (tendsto_iff_dist_tendsto_zero.mp hxBar_lim')
  exact ⟨xBar, hxBar_sol, tendsto_iff_dist_tendsto_zero.mpr (hd0 ▸ hd_lim)⟩

end FejerAndConvergence

end Papers.arxiv_2509_05589
