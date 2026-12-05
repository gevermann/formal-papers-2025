module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kuang, Alexis Montoison, Vishwas Rao,
   François Pacaud, Mihai Anitescu, "Recovering sparse DFT from missing signals via interior
   point method on GPU", arXiv:2502.04217 (v1), https://arxiv.org/abs/2502.04217v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# KKT Optimality Conditions and Well-Posedness for the Slack LASSO Quadratic Program

This module formalizes the convex optimization formulation, Karush–Kuhn–Tucker (KKT) optimality
theory, constraint qualifications, and second-order well-posedness analysis for the
$\ell_1$-penalized least-squares problem and its standard-form slack quadratic program
(`arXiv:2502.04217v1`) under standard Lean axioms, over arbitrary finite `obs`, `n : ℕ`, matrix
`Mperp : Matrix obs (Fin n) ℝ`, observation vector `b : obs → ℝ`, and parameter `lam : ℝ`.

## Main declarations

* `Papers.arxiv_2502_04217.lassoObj`, `Papers.arxiv_2502_04217.exists_isMinOn_lassoObj`:
  the LASSO objective and global minimizer existence for `0 < lam`.
* `Papers.arxiv_2502_04217.elasticObj`, `Papers.arxiv_2502_04217.IsElasticFeasible`,
  `Papers.arxiv_2502_04217.IsSlackFeasible`: elastic and standard-form slack QP reformulations
  and equivalences of feasible sets and global minimizers.
* `Papers.arxiv_2502_04217.slackLagrangian`, `Papers.arxiv_2502_04217.slackLagrangianGrad`,
  `Papers.arxiv_2502_04217.slackLagrangian_add`,
  `Papers.arxiv_2502_04217.hasFDerivAt_slackLagrangian`,
  `Papers.arxiv_2502_04217.hasFDerivAt_slackLagrangianGrad`: Lagrangian, Taylor expansion, and
  Fréchet derivatives $\nabla L$ and $\nabla^2 L$.
* `Papers.arxiv_2502_04217.IsKKTSolution`,
  `Papers.arxiv_2502_04217.isGlobalMin_of_isKKTSolution`,
  `Papers.arxiv_2502_04217.existsUnique_multipliers_of_isGlobalMin`: KKT conditions, convex
  optimality gap sufficiency, and existence and uniqueness of KKT multipliers for `0 ≤ lam`.
* `Papers.arxiv_2502_04217.activeIneqSet`, `Papers.arxiv_2502_04217.strictActiveIneqSet`,
  `Papers.arxiv_2502_04217.activeVarSet`, `Papers.arxiv_2502_04217.posVarSet`,
  `Papers.arxiv_2502_04217.negVarSet`, `Papers.arxiv_2502_04217.zeroVarSet`,
  `Papers.arxiv_2502_04217.activeSubmatrix`, `Papers.arxiv_2502_04217.slackConstraintJacobian`,
  `Papers.arxiv_2502_04217.HoldsLICQ`, `Papers.arxiv_2502_04217.slackQP_holdsLICQ`,
  `Papers.arxiv_2502_04217.InCriticalCone`, `Papers.arxiv_2502_04217.HoldsSOSC`,
  `Papers.arxiv_2502_04217.HoldsSCS`,
  `Papers.arxiv_2502_04217.scs_multiplier_characterization`,
  `Papers.arxiv_2502_04217.slackQP_holdsSOSC_of_scs_fullColRank`: active sets, sign partition,
  invertible $4n \times 4n$ constraint Jacobian, unconditional LICQ, critical cone, SOSC, SCS,
  multiplier characterization, and primal uniqueness.

## Source correspondence

* Section 3, Eq. (3.6): `lassoObj`, `exists_isMinOn_lassoObj`.
* Section 3.2, Eqs. (3.11)–(3.14): `elasticObj`, `IsElasticFeasible`,
  `IsSlackFeasible`, `slackLagrangian`, `slackLagrangianGrad`, `IsKKTSolution`,
  `isGlobalMin_of_isKKTSolution`, `existsUnique_multipliers_of_isGlobalMin`.
* Section 3.2, Eqs. (3.15)–(3.22), Assumptions 3.1–3.3, and Proposition 3.4:
  `activeIneqSet`, `strictActiveIneqSet`, `activeVarSet`, `activeSubmatrix`,
  `slackConstraintJacobian`, `HoldsLICQ`, `slackQP_holdsLICQ`, `InCriticalCone`, `HoldsSOSC`,
  `HoldsSCS`, `slackQP_holdsSOSC_of_scs_fullColRank`.
* Section 3.5, Eqs. (3.34)–(3.36): `posVarSet`, `negVarSet`, `zeroVarSet`,
  `scs_multiplier_characterization`.

## Formalization Notes

* In `arXiv:2502.04217v1`, Proposition 3.4 (`\label{prop:wellposedness}`, Section 3.2, p. 10) and
  subsequent prose write "full row rank" for $N_{\mathcal{A}} = (M_\perp)_{:, \mathcal{A}}$,
  whereas Eq. (3.22) uses positive definiteness of $N_{\mathcal{A}}^\top
  N_{\mathcal{A}}$, i.e., full column rank
  (`Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin`). When
  $|\mathcal{A}|$ exceeds the number of observed rows, $N_{\mathcal{A}}$ can have full row rank
  with a nontrivial kernel, refuting SOSC (`fullRowRank_not_holdsSOSC_counterexample`); the sharp
  full-column-rank statement is proved in `slackQP_holdsSOSC_of_scs_fullColRank`.
-/

public section

namespace Papers.arxiv_2502_04217

open scoped Matrix

/-! ### Part 1: LASSO Objective, Elastic Reformulation, and Standard-Form Slack QP -/

/-- The $\ell_1$-penalized least-squares (LASSO) objective function
$\frac{1}{2} \| b - M_\perp \beta \|_2^2 + \lambda \|\beta\|_1$ on $\mathbb{R}^n$. -/
noncomputable def lassoObj {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ) (β : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, (b i - (Mperp *ᵥ β) i) ^ 2) + lam * (∑ j, |β j|)

/-- Unfolding equation for `lassoObj`. -/
theorem lassoObj_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ) (β : Fin n → ℝ) :
    lassoObj Mperp b lam β =
      (1 / 2 : ℝ) * (∑ i, (b i - (Mperp *ᵥ β) i) ^ 2) + lam * (∑ j, |β j|) := by rfl

/-- Value of `lassoObj` at the origin $\beta = 0$. -/
@[simp, grind =]
theorem lassoObj_zero {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ) :
    lassoObj Mperp b lam 0 = (1 / 2 : ℝ) * ∑ i, (b i) ^ 2 := by simp [lassoObj]

/-- Nonnegativity of `lassoObj` when the penalty parameter satisfies `0 ≤ lam`. -/
theorem lassoObj_nonneg {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (β : Fin n → ℝ) : 0 ≤ lassoObj Mperp b lam β := by
  unfold lassoObj
  have h1 : 0 ≤ ∑ i, (b i - (Mperp *ᵥ β) i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ j, |β j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

/-- Continuity of the LASSO objective `lassoObj` on $\mathbb{R}^n$. -/
theorem continuous_lassoObj {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ) :
    Continuous (lassoObj Mperp b lam) := by
  unfold lassoObj
  refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_))
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).abs))
  have hmul : Continuous fun β : Fin n → ℝ ↦ (Mperp *ᵥ β) i := by
    simpa [Matrix.mulVec, dotProduct] using
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  exact (continuous_const.sub hmul).pow 2

/-- Existence of a global minimizer of `lassoObj` on $\mathbb{R}^n$ whenever `0 < lam`. -/
theorem exists_isMinOn_lassoObj {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ βStar : Fin n → ℝ, ∀ β, lassoObj Mperp b lam βStar ≤ lassoObj Mperp b lam β := by
  let R : ℝ := lassoObj Mperp b lam 0 / lam
  have hR : 0 ≤ R := div_nonneg (lassoObj_nonneg Mperp b hlam.le 0) hlam.le
  have h0mem : (0 : Fin n → ℝ) ∈ Metric.closedBall (0 : Fin n → ℝ) R := by simp [hR]
  obtain ⟨βStar, -, hβMin⟩ :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).exists_isMinOn ⟨0, h0mem⟩
      (continuous_lassoObj Mperp b lam).continuousOn
  refine ⟨βStar, fun β ↦ ?_⟩
  by_cases hball : β ∈ Metric.closedBall (0 : Fin n → ℝ) R
  · exact hβMin hball
  · have hnorm : R < ‖β‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hball
    have hlt_sum : R < ∑ j, |β j| := by
      obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ Finset.univ, R < ‖β j‖ := by
        by_contra! hall
        linarith [(pi_norm_le_iff_of_nonneg hR).2 fun j ↦ hall j (Finset.mem_univ j)]
      have hj₀' : R < |β j₀| := by simpa [Real.norm_eq_abs] using hj₀
      linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (β j)) (Finset.mem_univ j₀)]
    have hβStar0 : lassoObj Mperp b lam βStar ≤ lassoObj Mperp b lam 0 := hβMin h0mem
    have hlamR : lam * R = lassoObj Mperp b lam 0 := mul_div_cancel₀ _ hlam.ne'
    have hsq : 0 ≤ (1 / 2 : ℝ) * ∑ i, (b i - (Mperp *ᵥ β) i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    unfold lassoObj at hβStar0 hlamR ⊢
    nlinarith [mul_lt_mul_of_pos_left hlt_sum hlam]

/-- The linearized elastic objective function
$\frac{1}{2} \| b - M_\perp \beta \|_2^2 + \lambda e^\top z$ on
$\mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def elasticObj {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ) (β z : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, (b i - (Mperp *ᵥ β) i) ^ 2) + lam * (∑ j, z j)

/-- Unfolding equation for `elasticObj`. -/
theorem elasticObj_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ) (β z : Fin n → ℝ) :
    elasticObj Mperp b lam β z =
      (1 / 2 : ℝ) * (∑ i, (b i - (Mperp *ᵥ β) i) ^ 2) + lam * (∑ j, z j) := by rfl

/-- Evaluating `elasticObj` at $z_j = |\beta_j|$ recovers `lassoObj`. -/
@[simp, grind =]
theorem elasticObj_abs {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ) (β : Fin n → ℝ) :
    elasticObj Mperp b lam β (fun j ↦ |β j|) = lassoObj Mperp b lam β := by rfl

/-- Feasibility predicate $-z \leq \beta \leq z$ for the elastic LASSO reformulation. -/
def IsElasticFeasible {n : ℕ} (β z : Fin n → ℝ) : Prop :=
  ∀ j, -z j ≤ β j ∧ β j ≤ z j

/-- Unfolding equation for `IsElasticFeasible`. -/
theorem isElasticFeasible_def {n : ℕ} (β z : Fin n → ℝ) :
    IsElasticFeasible β z ↔ ∀ j, -z j ≤ β j ∧ β j ≤ z j := by rfl

/-- `IsElasticFeasible β z` holds if and only if $|\beta_j| \leq z_j$ for every coordinate $j$. -/
@[grind =]
theorem isElasticFeasible_iff_abs_le {n : ℕ} (β z : Fin n → ℝ) :
    IsElasticFeasible β z ↔ ∀ j, |β j| ≤ z j := by simp [IsElasticFeasible, abs_le]

/-- Setting $z_j = |\beta_j|$ always satisfies `IsElasticFeasible`. -/
@[simp]
theorem isElasticFeasible_abs {n : ℕ} (β : Fin n → ℝ) :
    IsElasticFeasible β (fun j ↦ |β j|) := by
  rw [isElasticFeasible_iff_abs_le]; exact fun _ ↦ le_rfl

/-- Feasibility predicate $z + \beta - s_1 = 0$, $z - \beta - s_2 = 0$, $(s_1, s_2) \geq 0$
for the standard-form slack quadratic program. -/
def IsSlackFeasible {n : ℕ} (β z s₁ s₂ : Fin n → ℝ) : Prop :=
  z + β - s₁ = 0 ∧ z - β - s₂ = 0 ∧ (∀ j, 0 ≤ s₁ j) ∧ (∀ j, 0 ≤ s₂ j)

/-- Unfolding equation for `IsSlackFeasible`. -/
theorem isSlackFeasible_def {n : ℕ} (β z s₁ s₂ : Fin n → ℝ) :
    IsSlackFeasible β z s₁ s₂ ↔
      z + β - s₁ = 0 ∧ z - β - s₂ = 0 ∧ (∀ j, 0 ≤ s₁ j) ∧ (∀ j, 0 ≤ s₂ j) := by rfl

/-- Equivalence between standard-form slack feasibility and elastic feasibility with explicit
slacks $s_1 = z + \beta$ and $s_2 = z - \beta$. -/
theorem isSlackFeasible_iff_isElasticFeasible {n : ℕ} (β z s₁ s₂ : Fin n → ℝ) :
    IsSlackFeasible β z s₁ s₂ ↔ s₁ = z + β ∧ s₂ = z - β ∧ IsElasticFeasible β z := by
  constructor
  · rintro ⟨h1, h2, hs1, hs2⟩
    have eq1 : s₁ = z + β := by
      ext j; have hj := congr_fun h1 j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj ⊢; linarith
    have eq2 : s₂ = z - β := by
      ext j; have hj := congr_fun h2 j; simp only [Pi.sub_apply, Pi.zero_apply] at hj ⊢; linarith
    refine ⟨eq1, eq2, fun j ↦ ?_⟩
    have h1j := hs1 j; have h2j := hs2 j
    rw [eq1] at h1j; rw [eq2] at h2j
    simp only [Pi.add_apply, Pi.sub_apply] at h1j h2j
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, hel⟩
    refine ⟨by ext j; simp, by ext j; simp, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj := (hel j).1; simp only [Pi.add_apply]; linarith
    · have hj := (hel j).2; simp only [Pi.sub_apply]; linarith

/-- Canonical slack-feasible lift $(\beta, |\beta|, |\beta| + \beta, |\beta| - \beta)$ of any
primal vector $\beta \in \mathbb{R}^n$. -/
theorem isSlackFeasible_abs {n : ℕ} (β : Fin n → ℝ) :
    IsSlackFeasible β (fun j ↦ |β j|) (fun j ↦ |β j| + β j) (fun j ↦ |β j| - β j) := by
  rw [isSlackFeasible_iff_isElasticFeasible]
  exact ⟨rfl, rfl, isElasticFeasible_abs β⟩

/-- For `0 ≤ lam`, $\beta^\star$ globally minimizes `lassoObj` if and only if
$(\beta^\star, |\beta^\star|)$ globally minimizes `elasticObj` over `IsElasticFeasible`. -/
theorem lassoObj_isMin_iff_elasticObj_isMin {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (βStar : Fin n → ℝ) :
    (∀ β, lassoObj Mperp b lam βStar ≤ lassoObj Mperp b lam β) ↔
      (∀ β z, IsElasticFeasible β z →
        elasticObj Mperp b lam βStar (fun j ↦ |βStar j|) ≤ elasticObj Mperp b lam β z) := by
  constructor
  · intro hMin β z hFeas
    rw [isElasticFeasible_iff_abs_le] at hFeas
    have hpen : lam * ∑ j, |β j| ≤ lam * ∑ j, z j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hFeas j) hlam
    have hβ := hMin β
    unfold elasticObj lassoObj at *
    linarith
  · intro hMin β
    simpa [elasticObj_abs] using hMin β (fun j ↦ |β j|) (isElasticFeasible_abs β)

/-- Minimizing `elasticObj` over `IsElasticFeasible` is equivalent to minimizing `elasticObj` over
`IsSlackFeasible`. -/
theorem elasticObj_isMin_iff_slack_isMin {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ) (βStar zStar : Fin n → ℝ) :
    (∀ β z, IsElasticFeasible β z →
      elasticObj Mperp b lam βStar zStar ≤ elasticObj Mperp b lam β z) ↔
      (∀ β z s₁ s₂, IsSlackFeasible β z s₁ s₂ →
        elasticObj Mperp b lam βStar zStar ≤ elasticObj Mperp b lam β z) := by
  refine ⟨fun hMin β z s₁ s₂ hS ↦
      hMin β z ((isSlackFeasible_iff_isElasticFeasible _ _ _ _).1 hS).2.2,
    fun hMin β z hEl ↦ hMin β z (z + β) (z - β) ?_⟩
  rw [isSlackFeasible_iff_isElasticFeasible]
  exact ⟨rfl, rfl, hEl⟩

/-- For `0 ≤ lam`, $\beta^\star$ globally minimizes `lassoObj` if and only if its canonical slack
lift $(\beta^\star, |\beta^\star|, |\beta^\star| + \beta^\star, |\beta^\star| - \beta^\star)$
globally minimizes `elasticObj` over `IsSlackFeasible`. -/
theorem lassoObj_isMin_iff_slack_isMin {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (βStar : Fin n → ℝ) :
    (∀ β, lassoObj Mperp b lam βStar ≤ lassoObj Mperp b lam β) ↔
      (∀ β z s₁ s₂, IsSlackFeasible β z s₁ s₂ →
        elasticObj Mperp b lam βStar (fun j ↦ |βStar j|) ≤ elasticObj Mperp b lam β z) :=
  (lassoObj_isMin_iff_elasticObj_isMin Mperp b hlam βStar).trans
    (elasticObj_isMin_iff_slack_isMin Mperp b lam βStar (fun j ↦ |βStar j|))

/-- When `0 < lam`, every global minimizer $(\beta^\star, z^\star, s_1^\star, s_2^\star)$ of
`elasticObj` over `IsSlackFeasible` satisfies $z^\star = |\beta^\star|$,
$s_1^\star = |\beta^\star| + \beta^\star$, $s_2^\star = |\beta^\star| - \beta^\star$, and
$\beta^\star$ globally minimizes `lassoObj`. -/
theorem eq_abs_of_isGlobalMin_slack {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {βStar zStar s₁Star s₂Star : Fin n → ℝ}
    (hFeas : IsSlackFeasible βStar zStar s₁Star s₂Star)
    (hMin : ∀ β z s₁ s₂, IsSlackFeasible β z s₁ s₂ →
      elasticObj Mperp b lam βStar zStar ≤ elasticObj Mperp b lam β z) :
    zStar = (fun j ↦ |βStar j|) ∧
      s₁Star = (fun j ↦ |βStar j| + βStar j) ∧
      s₂Star = (fun j ↦ |βStar j| - βStar j) ∧
      (∀ β, lassoObj Mperp b lam βStar ≤ lassoObj Mperp b lam β) := by
  obtain ⟨hs1, hs2, hEl⟩ :=
    (isSlackFeasible_iff_isElasticFeasible βStar zStar s₁Star s₂Star).1 hFeas
  rw [isElasticFeasible_iff_abs_le] at hEl
  have hle := hMin βStar (fun j ↦ |βStar j|) (fun j ↦ |βStar j| + βStar j)
    (fun j ↦ |βStar j| - βStar j) (isSlackFeasible_abs βStar)
  have hsum_le : ∑ j, zStar j ≤ ∑ j, |βStar j| := by unfold elasticObj at hle; nlinarith
  have hdiff_zero : ∀ j ∈ Finset.univ, zStar j - |βStar j| = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.2 (hEl j)).1 ?_
    have hnn : 0 ≤ ∑ j, (zStar j - |βStar j|) :=
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (hEl j)
    rw [Finset.sum_sub_distrib] at hnn ⊢
    linarith
  have hz : zStar = fun j ↦ |βStar j| := by ext j; linarith [hdiff_zero j (Finset.mem_univ j)]
  refine ⟨hz, by ext j; simp [hs1, hz], by ext j; simp [hs2, hz], ?_⟩
  rw [lassoObj_isMin_iff_slack_isMin Mperp b hlam.le βStar]
  simpa [hz] using hMin

/-! ### Part 2: Slack Lagrangian, Fréchet Derivatives, and KKT Optimality Equivalence -/

/-- The Lagrangian of the standard-form slack quadratic program:
$L(\beta, z, s_1, s_2, y_1, y_2, \nu_1, \nu_2) = \frac{1}{2}\|b - M_\perp \beta\|^2 +
\lambda e^\top z + y_1^\top (s_1 - \beta - z) + y_2^\top (s_2 - z + \beta) -
\nu_1^\top s_1 - \nu_2^\top s_2$. -/
noncomputable def slackLagrangian {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, (b i - (Mperp *ᵥ β) i) ^ 2) + lam * (∑ j, z j) +
    y₁ ⬝ᵥ (s₁ - β - z) + y₂ ⬝ᵥ (s₂ - z + β) - ν₁ ⬝ᵥ s₁ - ν₂ ⬝ᵥ s₂

/-- Unfolding equation for `slackLagrangian`. -/
theorem slackLagrangian_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    slackLagrangian Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ =
      (1 / 2 : ℝ) * (∑ i, (b i - (Mperp *ᵥ β) i) ^ 2) + lam * (∑ j, z j) +
        y₁ ⬝ᵥ (s₁ - β - z) + y₂ ⬝ᵥ (s₂ - z + β) - ν₁ ⬝ᵥ s₁ - ν₂ ⬝ᵥ s₂ := by rfl

/-- Primal gradient $\nabla_{(\beta, z, s_1, s_2)} L$ of the slack QP Lagrangian. -/
noncomputable def slackLagrangianGrad {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β _z _s₁ _s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂,
   (fun _ ↦ lam) - y₁ - y₂,
   y₁ - ν₁,
   y₂ - ν₂)

/-- Unfolding equation for `slackLagrangianGrad`. -/
@[simp, grind =]
theorem slackLagrangianGrad_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    slackLagrangianGrad Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ =
      (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂,
       (fun _ ↦ lam) - y₁ - y₂,
       y₁ - ν₁,
       y₂ - ν₂) := by rfl

private theorem transpose_mulVec_dotProduct {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (u : obs → ℝ) (v : Fin n → ℝ) :
    (Mperpᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mperp *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form identity $d_\beta^\top M_\perp^\top M_\perp d_\beta = \|M_\perp d_\beta\|_2^2$.
-/
theorem dotProduct_transpose_mulVec_self {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (dβ : Fin n → ℝ) :
    dβ ⬝ᵥ (Mperpᵀ *ᵥ (Mperp *ᵥ dβ)) = ∑ i, ((Mperp *ᵥ dβ) i) ^ 2 := by
  rw [dotProduct_comm, transpose_mulVec_dotProduct]
  simp [dotProduct, sq]

/-- Exact second-order directional Taylor expansion of `slackLagrangian` in primal perturbations
$(d_\beta, d_z, d_{s_1}, d_{s_2})$. -/
theorem slackLagrangian_add {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ dβ dz ds₁ ds₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    slackLagrangian Mperp b lam (β + dβ) (z + dz) (s₁ + ds₁) (s₂ + ds₂) y₁ y₂ ν₁ ν₂ =
      slackLagrangian Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ +
        ((Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) ⬝ᵥ dβ +
          ((fun _ ↦ lam) - y₁ - y₂) ⬝ᵥ dz +
          (y₁ - ν₁) ⬝ᵥ ds₁ +
          (y₂ - ν₂) ⬝ᵥ ds₂) +
        (1 / 2 : ℝ) * (dβ ⬝ᵥ (Mperpᵀ *ᵥ (Mperp *ᵥ dβ))) := by
  have hquad :
      (1 / 2 : ℝ) * (∑ i, (b i - (Mperp *ᵥ (β + dβ)) i) ^ 2) =
        (1 / 2 : ℝ) * (∑ i, (b i - (Mperp *ᵥ β) i) ^ 2) +
          (Mperpᵀ *ᵥ (Mperp *ᵥ β - b)) ⬝ᵥ dβ +
          (1 / 2 : ℝ) * (dβ ⬝ᵥ (Mperpᵀ *ᵥ (Mperp *ᵥ dβ))) := by
    rw [transpose_mulVec_dotProduct, dotProduct_transpose_mulVec_self]
    simp only [Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply, dotProduct, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  unfold slackLagrangian
  rw [hquad]
  have hlin :
      lam * (∑ j, (z + dz) j) + y₁ ⬝ᵥ (s₁ + ds₁ - (β + dβ) - (z + dz)) +
          y₂ ⬝ᵥ (s₂ + ds₂ - (z + dz) + (β + dβ)) - ν₁ ⬝ᵥ (s₁ + ds₁) - ν₂ ⬝ᵥ (s₂ + ds₂) +
          (Mperpᵀ *ᵥ (Mperp *ᵥ β - b)) ⬝ᵥ dβ =
        lam * (∑ j, z j) + y₁ ⬝ᵥ (s₁ - β - z) + y₂ ⬝ᵥ (s₂ - z + β) - ν₁ ⬝ᵥ s₁ - ν₂ ⬝ᵥ s₂ +
          ((Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) ⬝ᵥ dβ + ((fun _ ↦ lam) - y₁ - y₂) ⬝ᵥ dz +
            (y₁ - ν₁) ⬝ᵥ ds₁ + (y₂ - ν₂) ⬝ᵥ ds₂) := by
    simp only [dotProduct, Finset.mul_sum, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Continuous linear functional on $\mathbb{R}^{4n}$ induced by inner product with
`slackLagrangianGrad`. -/
noncomputable def slackLagrangianFDeriv {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦
        let g := slackLagrangianGrad Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂
        g.1 ⬝ᵥ d.1 + g.2.1 ⬝ᵥ d.2.1 + g.2.2.1 ⬝ᵥ d.2.2.1 + g.2.2.2 ⬝ᵥ d.2.2.2
      map_add' := fun d e ↦ by simp [dotProduct_add]; ring
      map_smul' := fun c d ↦ by simp [dotProduct_smul, smul_eq_mul]; ring }

/-- Evaluation of `slackLagrangianFDeriv` on a primal perturbation tuple
$(d_\beta, d_z, d_{s_1}, d_{s_2})$. -/
@[simp, grind =]
theorem slackLagrangianFDeriv_apply {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ dβ dz ds₁ ds₂ : Fin n → ℝ) :
    slackLagrangianFDeriv Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ (dβ, dz, ds₁, ds₂) =
      (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) ⬝ᵥ dβ +
        ((fun _ ↦ lam) - y₁ - y₂) ⬝ᵥ dz +
        (y₁ - ν₁) ⬝ᵥ ds₁ +
        (y₂ - ν₂) ⬝ᵥ ds₂ := by rfl

/-- Fréchet differentiability of `slackLagrangian` with respect to the primal variables
$(\beta, z, s_1, s_2)$, with derivative `slackLagrangianFDeriv`. -/
theorem hasFDerivAt_slackLagrangian {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    HasFDerivAt
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        slackLagrangian Mperp b lam p.1 p.2.1 p.2.2.1 p.2.2.2 y₁ y₂ ν₁ ν₂)
      (slackLagrangianFDeriv Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂)
      (β, z, s₁, s₂) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := (1 / 2 : ℝ) * ∑ i : obs, (∑ j : Fin n, |Mperp i j|) ^ 2
  have hbound : ∀ d : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      ‖slackLagrangian Mperp b lam (β + d.1) (z + d.2.1) (s₁ + d.2.2.1) (s₂ + d.2.2.2)
          y₁ y₂ ν₁ ν₂ -
        slackLagrangian Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ -
        slackLagrangianFDeriv Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ d‖ ≤ C * ‖d‖ ^ 2 := by
    intro ⟨dβ, dz, ds₁, ds₂⟩
    have hrem :
        slackLagrangian Mperp b lam (β + dβ) (z + dz) (s₁ + ds₁) (s₂ + ds₂) y₁ y₂ ν₁ ν₂ -
          slackLagrangian Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ -
          slackLagrangianFDeriv Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ (dβ, dz, ds₁, ds₂) =
        (1 / 2 : ℝ) * ∑ i, ((Mperp *ᵥ dβ) i) ^ 2 := by
      rw [slackLagrangian_add, slackLagrangianFDeriv_apply, dotProduct_transpose_mulVec_self]
      ring
    rw [hrem, Real.norm_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    have hd1 : ‖dβ‖ ≤ ‖(dβ, dz, ds₁, ds₂)‖ := norm_fst_le (dβ, dz, ds₁, ds₂)
    have hterm : ∀ i ∈ Finset.univ,
        ((Mperp *ᵥ dβ) i) ^ 2 ≤ (∑ j : Fin n, |Mperp i j|) ^ 2 * ‖(dβ, dz, ds₁, ds₂)‖ ^ 2 := by
      intro i _
      have habs : |(Mperp *ᵥ dβ) i| ≤ (∑ j : Fin n, |Mperp i j|) * ‖(dβ, dz, ds₁, ds₂)‖ := by
        calc |(Mperp *ᵥ dβ) i|
            = |∑ j : Fin n, Mperp i j * dβ j| := rfl
          _ ≤ ∑ j : Fin n, |Mperp i j * dβ j| :=
              Finset.abs_sum_le_sum_abs (fun j ↦ Mperp i j * dβ j) Finset.univ
          _ ≤ ∑ j : Fin n, |Mperp i j| * ‖(dβ, dz, ds₁, ds₂)‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm dβ j).trans hd1) (abs_nonneg _)
          _ = (∑ j : Fin n, |Mperp i j|) * ‖(dβ, dz, ds₁, ds₂)‖ := by rw [← Finset.sum_mul]
      have hnn : 0 ≤ (∑ j : Fin n, |Mperp i j|) * ‖(dβ, dz, ds₁, ds₂)‖ :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _)
      have hsq : ((Mperp *ᵥ dβ) i) ^ 2 ≤
          ((∑ j : Fin n, |Mperp i j|) * ‖(dβ, dz, ds₁, ds₂)‖) ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_nonneg hnn]; exact habs)
      simpa [mul_pow] using hsq
    calc (1 / 2 : ℝ) * ∑ i, ((Mperp *ᵥ dβ) i) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ i, (∑ j : Fin n, |Mperp i j|) ^ 2 * ‖(dβ, dz, ds₁, ds₂)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
      _ = C * ‖(dβ, dz, ds₁, ds₂)‖ ^ 2 := by simp only [C, ← Finset.sum_mul, mul_assoc]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hC1 : 0 < |C| + 1 := by positivity
  refine Metric.eventually_nhds_iff.2 ⟨ε / (|C| + 1), div_pos hε hC1, fun d hd ↦ ?_⟩
  rw [dist_zero_right] at hd
  calc ‖slackLagrangian Mperp b lam ((β, z, s₁, s₂) + d).1 ((β, z, s₁, s₂) + d).2.1
          ((β, z, s₁, s₂) + d).2.2.1 ((β, z, s₁, s₂) + d).2.2.2 y₁ y₂ ν₁ ν₂ -
        slackLagrangian Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ -
        slackLagrangianFDeriv Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ d‖
      ≤ C * ‖d‖ ^ 2 := hbound d
    _ ≤ (|C| + 1) * ‖d‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sq_nonneg _)
    _ = ((|C| + 1) * ‖d‖) * ‖d‖ := by ring
    _ ≤ ε * ‖d‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hC1).1 hd).le (norm_nonneg d)

/-- Continuous linear map on $\mathbb{R}^{4n}$ representing the primal Hessian operator
$\nabla^2_{(\beta, z, s_1, s_2)} L : (d_\beta, d_z, d_{s_1}, d_{s_2}) \mapsto
(M_\perp^\top M_\perp d_\beta, 0, 0, 0)$. -/
noncomputable def slackLagrangianHessian {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ]
      ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
  ContinuousLinearMap.prod
    ((((Matrix.mulVecLin Mperpᵀ).comp (Matrix.mulVecLin Mperp)).toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ _ _))
    0

/-- Evaluation of `slackLagrangianHessian` on $(d_\beta, d_z, d_{s_1}, d_{s_2})$. -/
@[simp, grind =]
theorem slackLagrangianHessian_apply {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (dβ dz ds₁ ds₂ : Fin n → ℝ) :
    slackLagrangianHessian Mperp (dβ, dz, ds₁, ds₂) =
      (Mperpᵀ *ᵥ (Mperp *ᵥ dβ), 0, 0, 0) := by rfl

/-- Fréchet derivative of `slackLagrangianGrad` in $(\beta, z, s_1, s_2)$ equals
`slackLagrangianHessian Mperp`. -/
theorem hasFDerivAt_slackLagrangianGrad {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    HasFDerivAt
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        slackLagrangianGrad Mperp b lam p.1 p.2.1 p.2.2.1 p.2.2.2 y₁ y₂ ν₁ ν₂)
      (slackLagrangianHessian Mperp)
      (β, z, s₁, s₂) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hzero :
      (fun h : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        slackLagrangianGrad Mperp b lam ((β, z, s₁, s₂) + h).1 ((β, z, s₁, s₂) + h).2.1
          ((β, z, s₁, s₂) + h).2.2.1 ((β, z, s₁, s₂) + h).2.2.2 y₁ y₂ ν₁ ν₂ -
        slackLagrangianGrad Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ -
        slackLagrangianHessian Mperp h) = 0 := by
    ext ⟨dβ, dz, ds₁, ds₂⟩ j
    · change (Mperpᵀ *ᵥ (Mperp *ᵥ (β + dβ) - b) - y₁ + y₂ -
          (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) - Mperpᵀ *ᵥ (Mperp *ᵥ dβ)) j = 0
      have hsub : Mperp *ᵥ (β + dβ) - b = (Mperp *ᵥ β - b) + Mperp *ᵥ dβ := by
        rw [Matrix.mulVec_add, add_sub_right_comm]
      rw [hsub, Matrix.mulVec_add]
      simp only [Pi.sub_apply, Pi.add_apply]; ring
    all_goals simp [slackLagrangianGrad, slackLagrangianHessian]
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- Karush–Kuhn–Tucker stationary, primal feasibility, dual nonnegativity, and complementarity
conditions for the standard-form slack quadratic program. -/
def IsKKTSolution {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) : Prop :=
  Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂ = 0 ∧
  (fun _ ↦ lam) - y₁ - y₂ = 0 ∧ y₁ - ν₁ = 0 ∧ y₂ - ν₂ = 0 ∧
  z + β - s₁ = 0 ∧ z - β - s₂ = 0 ∧
  (∀ j, 0 ≤ s₁ j) ∧ (∀ j, 0 ≤ ν₁ j) ∧ s₁ ⬝ᵥ ν₁ = 0 ∧
  (∀ j, 0 ≤ s₂ j) ∧ (∀ j, 0 ≤ ν₂ j) ∧ s₂ ⬝ᵥ ν₂ = 0

/-- Unfolding equation for `IsKKTSolution`. -/
theorem isKKTSolution_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ ↔
      Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂ = 0 ∧
      (fun _ ↦ lam) - y₁ - y₂ = 0 ∧ y₁ - ν₁ = 0 ∧ y₂ - ν₂ = 0 ∧
      z + β - s₁ = 0 ∧ z - β - s₂ = 0 ∧
      (∀ j, 0 ≤ s₁ j) ∧ (∀ j, 0 ≤ ν₁ j) ∧ s₁ ⬝ᵥ ν₁ = 0 ∧
      (∀ j, 0 ≤ s₂ j) ∧ (∀ j, 0 ≤ ν₂ j) ∧ s₂ ⬝ᵥ ν₂ = 0 := by rfl

/-- For componentwise nonnegative vectors $s, \nu \geq 0$, orthogonality $s^\top \nu = 0$ is
equivalent to componentwise complementarity $s_i \nu_i = 0$ for all $i$. -/
theorem dotProduct_eq_zero_iff_mul_eq_zero {ι : Type*} [Fintype ι] {s ν : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hν : ∀ i, 0 ≤ ν i) :
    s ⬝ᵥ ν = 0 ↔ ∀ i, s i * ν i = 0 := by
  simp only [dotProduct]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hs i) (hν i)]; simp

/-- Any KKT solution is primal feasible for the slack QP. -/
theorem IsKKTSolution.isSlackFeasible {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ}
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (h : IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂) :
    IsSlackFeasible β z s₁ s₂ :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

/-- Any KKT solution has vanishing primal Lagrangian gradient. -/
theorem IsKKTSolution.slackLagrangianGrad_eq_zero {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ}
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (h : IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂) :
    slackLagrangianGrad Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ = 0 := by
  rcases h with ⟨h1, h2, h3, h4, -⟩
  simp [slackLagrangianGrad, h1, h2, h3, h4]

/-- Exact convex optimality gap for `elasticObj` relative to any KKT solution. -/
theorem elasticObj_eq_add_gap_of_isKKTSolution {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ}
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star β z s₁ s₂ : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hFeas : IsSlackFeasible β z s₁ s₂) :
    elasticObj Mperp b lam β z =
      elasticObj Mperp b lam βStar zStar +
        (1 / 2 : ℝ) * (∑ i, ((Mperp *ᵥ (β - βStar)) i) ^ 2) +
        ν₁Star ⬝ᵥ s₁ + ν₂Star ⬝ᵥ s₂ := by
  have hL_pt : ∀ (β' z' s₁' s₂' : Fin n → ℝ), IsSlackFeasible β' z' s₁' s₂' →
      slackLagrangian Mperp b lam β' z' s₁' s₂' y₁Star y₂Star ν₁Star ν₂Star =
        elasticObj Mperp b lam β' z' - ν₁Star ⬝ᵥ s₁' - ν₂Star ⬝ᵥ s₂' := by
    rintro β' z' s₁' s₂' ⟨h1, h2, -, -⟩
    have eq1 : s₁' - β' - z' = 0 := by
      ext j; have hj := congr_fun h1 j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj ⊢; linarith
    have eq2 : s₂' - z' + β' = 0 := by
      ext j; have hj := congr_fun h2 j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj ⊢; linarith
    simp [slackLagrangian, elasticObj, eq1, eq2]
  have hTaylor := slackLagrangian_add Mperp b lam βStar zStar s₁Star s₂Star
    (β - βStar) (z - zStar) (s₁ - s₁Star) (s₂ - s₂Star) y₁Star y₂Star ν₁Star ν₂Star
  rw [add_sub_cancel, add_sub_cancel, add_sub_cancel, add_sub_cancel] at hTaylor
  have hFeasStar := hKKT.isSlackFeasible
  rcases hKKT with ⟨hg1, hg2, hg3, hg4, -, -, -, -, hc1, -, -, hc2⟩
  rw [hg1, hg2, hg3, hg4] at hTaylor
  simp only [zero_dotProduct, add_zero, dotProduct_transpose_mulVec_self] at hTaylor
  have hLStar := hL_pt βStar zStar s₁Star s₂Star hFeasStar
  rw [dotProduct_comm ν₁Star s₁Star, hc1, dotProduct_comm ν₂Star s₂Star, hc2] at hLStar
  linarith [hL_pt β z s₁ s₂ hFeas]

/-- Sufficiency of KKT conditions: any KKT solution is primal feasible and globally minimizes
`elasticObj` over `IsSlackFeasible`. -/
theorem isGlobalMin_of_isKKTSolution {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ}
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star) :
    IsSlackFeasible βStar zStar s₁Star s₂Star ∧
      ∀ β z s₁ s₂, IsSlackFeasible β z s₁ s₂ →
        elasticObj Mperp b lam βStar zStar ≤ elasticObj Mperp b lam β z := by
  refine ⟨hKKT.isSlackFeasible, fun β z s₁ s₂ hFeas ↦ ?_⟩
  rw [elasticObj_eq_add_gap_of_isKKTSolution hKKT hFeas]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ∑ i, ((Mperp *ᵥ (β - βStar)) i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hν1 : 0 ≤ ν₁Star ⬝ᵥ s₁ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hKKT.2.2.2.2.2.2.2.1 j) (hFeas.2.2.1 j)
  have hν2 : 0 ≤ ν₂Star ⬝ᵥ s₂ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hKKT.2.2.2.2.2.2.2.2.2.2.1 j) (hFeas.2.2.2 j)
  linarith

/-- Explicit closed-form formula for the unique multipliers of any KKT solution. -/
theorem IsKKTSolution.multipliers_eq {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ}
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂) :
    y₁ = (1 / 2 : ℝ) • ((fun _ ↦ lam) + Mperpᵀ *ᵥ (Mperp *ᵥ β - b)) ∧
      y₂ = (1 / 2 : ℝ) • ((fun _ ↦ lam) - Mperpᵀ *ᵥ (Mperp *ᵥ β - b)) ∧
      ν₁ = y₁ ∧ ν₂ = y₂ := by
  rcases hKKT with ⟨eq1, eq2, eq3, eq4, -⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j; have h1 := congr_fun eq1 j; have h2 := congr_fun eq2 j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    linarith
  · ext j; have h1 := congr_fun eq1 j; have h2 := congr_fun eq2 j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    linarith
  · ext j; have h3 := congr_fun eq3 j; simp only [Pi.sub_apply, Pi.zero_apply] at h3; linarith
  · ext j; have h4 := congr_fun eq4 j; simp only [Pi.sub_apply, Pi.zero_apply] at h4; linarith

private theorem nonpos_of_quad_ineq {a c B : ℝ} (hc : 0 ≤ c) (hB : 0 < B)
    (h : ∀ u, 0 < u → u ≤ B → 0 ≤ -u * a + (1 / 2 : ℝ) * c * u ^ 2) : a ≤ 0 := by
  by_contra! ha
  have hc1 : 0 < c + 1 := by positivity
  let u : ℝ := min B (a / (c + 1))
  have hu : 0 < u := lt_min hB (div_pos ha hc1)
  have hp := h u hu (min_le_left _ _)
  have hcu : c * u ≤ a := by
    calc c * u ≤ (c + 1) * u := mul_le_mul_of_nonneg_right (by linarith) hu.le
      _ ≤ (c + 1) * (a / (c + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc1.le
      _ = a := mul_div_cancel₀ _ hc1.ne'
  nlinarith [mul_neg_of_pos_of_neg hu (show -a + (1 / 2 : ℝ) * (c * u) < 0 by linarith)]

/-- Necessity of KKT conditions and multiplier uniqueness: for `0 ≤ lam`, at any global minimizer
$(\beta^\star, z^\star, s_1^\star, s_2^\star)$ of `elasticObj` over `IsSlackFeasible`, there exists
a unique multiplier tuple $(y_1^\star, y_2^\star, \nu_1^\star, \nu_2^\star)$ satisfying
`IsKKTSolution`, given explicitly by
$y_1^\star = \nu_1^\star = \frac{1}{2}(\lambda e + M_\perp^\top(M_\perp \beta^\star - b))$ and
$y_2^\star = \nu_2^\star = \frac{1}{2}(\lambda e - M_\perp^\top(M_\perp \beta^\star - b))$. -/
theorem existsUnique_multipliers_of_isGlobalMin {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {βStar zStar s₁Star s₂Star : Fin n → ℝ}
    (hFeas : IsSlackFeasible βStar zStar s₁Star s₂Star)
    (hMin : ∀ β z s₁ s₂, IsSlackFeasible β z s₁ s₂ →
      elasticObj Mperp b lam βStar zStar ≤ elasticObj Mperp b lam β z) :
    ∃! m : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star m.1 m.2.1 m.2.2.1 m.2.2.2 := by
  let g : Fin n → ℝ := Mperpᵀ *ᵥ (Mperp *ᵥ βStar - b)
  let y₁Star : Fin n → ℝ := (1 / 2 : ℝ) • ((fun _ ↦ lam) + g)
  let y₂Star : Fin n → ℝ := (1 / 2 : ℝ) • ((fun _ ↦ lam) - g)
  have hLassoMin : ∀ β, lassoObj Mperp b lam βStar ≤ lassoObj Mperp b lam β := fun β ↦ by
    have habs_le : ∀ i, |βStar i| ≤ zStar i :=
      (isElasticFeasible_iff_abs_le βStar zStar).1
        ((isSlackFeasible_iff_isElasticFeasible βStar zStar s₁Star s₂Star).1 hFeas).2.2
    have hsum : ∑ i, |βStar i| ≤ ∑ i, zStar i := Finset.sum_le_sum fun i _ ↦ habs_le i
    have hobj_abs_le : lassoObj Mperp b lam βStar ≤ elasticObj Mperp b lam βStar zStar := by
      unfold lassoObj elasticObj; nlinarith [mul_le_mul_of_nonneg_left hsum hlam]
    have h1 := hMin β (fun i ↦ |β i|) (fun i ↦ |β i| + β i) (fun i ↦ |β i| - β i)
      (isSlackFeasible_abs β)
    linarith [elasticObj_abs Mperp b lam β]
  have hpert : ∀ (j : Fin n) (t : ℝ),
      0 ≤ t * g j + (1 / 2 : ℝ) * (∑ i : obs, Mperp i j ^ 2) * t ^ 2 +
        lam * (|βStar j + t| - |βStar j|) := by
    intro j t; classical
    let dβ : Fin n → ℝ := t • Pi.single j 1
    have hstep := hLassoMin (βStar + dβ)
    have hTaylor := slackLagrangian_add Mperp b lam βStar 0 0 0 dβ 0 0 0 0 0 0 0
    simp only [slackLagrangian, zero_dotProduct, dotProduct_zero, add_zero, sub_zero] at hTaylor
    have hgdβ : g ⬝ᵥ dβ = t * g j := by rw [dotProduct_comm]; simp [dβ]
    have hquad_dβ : dβ ⬝ᵥ (Mperpᵀ *ᵥ (Mperp *ᵥ dβ)) = (∑ i : obs, Mperp i j ^ 2) * t ^ 2 := by
      rw [dotProduct_transpose_mulVec_self, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Mperp *ᵥ dβ) i = Mperp i j * t := by
        simp only [dβ, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [mul_comm]
      rw [hi]; ring
    have habs_diff : (∑ k, |(βStar + dβ) k|) - ∑ k, |βStar k| = |βStar j + t| - |βStar j| := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp [dβ]
      · exact fun k _ hkj ↦ by simp [dβ, Pi.single_eq_of_ne hkj]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    change _ = _ + g ⬝ᵥ dβ + _ at hTaylor
    rw [hgdβ, hquad_dβ] at hTaylor
    have hlam_abs : lam * ∑ k, |(βStar + dβ) k| =
        lam * ∑ k, |βStar k| + lam * (|βStar j + t| - |βStar j|) := by rw [← habs_diff]; ring
    unfold lassoObj at hstep; linarith
  have hCj : ∀ j : Fin n, 0 ≤ ∑ i : obs, Mperp i j ^ 2 := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_bounds : ∀ j : Fin n, 0 ≤ lam + g j ∧ 0 ≤ lam - g j := fun j ↦ by
    refine ⟨?_, ?_⟩
    · have hle := nonpos_of_quad_ineq (a := -(lam + g j)) (hCj j) zero_lt_one fun u hu _ ↦ by
        have habs : |βStar j + u| - |βStar j| ≤ u := by
          have htri := abs_add_le (βStar j) u; rw [abs_of_pos hu] at htri; linarith
        have hp := hpert j u
        have hring : -u * -(lam + g j) = u * g j + lam * u := by ring
        linarith [mul_le_mul_of_nonneg_left habs hlam]
      linarith
    · have hle := nonpos_of_quad_ineq (a := -(lam - g j)) (hCj j) zero_lt_one fun u hu _ ↦ by
        have habs : |βStar j + -u| - |βStar j| ≤ u := by
          have htri := abs_add_le (βStar j) (-u); rw [abs_neg, abs_of_pos hu] at htri; linarith
        have hp := hpert j (-u)
        have hring : -u * -(lam - g j) + (1 / 2 : ℝ) * (∑ i, Mperp i j ^ 2) * u ^ 2 =
            -u * g j + (1 / 2 : ℝ) * (∑ i, Mperp i j ^ 2) * (-u) ^ 2 + lam * u := by ring
        linarith [mul_le_mul_of_nonneg_left habs hlam]
      linarith
  have hy1_nn : ∀ j, 0 ≤ y₁Star j := fun j ↦ by
    simp only [y₁Star, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linarith [(hg_bounds j).1]
  have hy2_nn : ∀ j, 0 ≤ y₂Star j := fun j ↦ by
    simp only [y₂Star, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linarith [(hg_bounds j).2]
  have hcomp : s₁Star ⬝ᵥ y₁Star = 0 ∧ s₂Star ⬝ᵥ y₂Star = 0 := by
    rw [dotProduct_eq_zero_iff_mul_eq_zero hFeas.2.2.1 hy1_nn,
      dotProduct_eq_zero_iff_mul_eq_zero hFeas.2.2.2 hy2_nn]
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have hgj : g j = 0 := by linarith [hg_bounds j]
        simp [y₁Star, Pi.smul_apply, hgj]
      · have hgj : g j = 0 := by linarith [hg_bounds j]
        simp [y₂Star, Pi.smul_apply, hgj]
    · obtain ⟨-, hs1, hs2, -⟩ := eq_abs_of_isGlobalMin_slack Mperp b hlam_pos hFeas hMin
      constructor <;> intro j
      · by_cases hs1j : s₁Star j = 0
        · simp [hs1j]
        · have hβpos : 0 < βStar j := by
            by_contra! hle; exact hs1j (by simp [hs1, abs_of_nonpos hle])
          have hle := nonpos_of_quad_ineq (a := lam + g j) (hCj j) hβpos fun u _ _ ↦ by
            have hp := hpert j (-u)
            rw [show |βStar j + -u| - |βStar j| = -u by
              rw [abs_of_nonneg (by linarith), abs_of_pos hβpos]; ring] at hp
            linarith [show -u * (lam + g j) + (1 / 2 : ℝ) * (∑ i, Mperp i j ^ 2) * u ^ 2 =
              -u * g j + (1 / 2 : ℝ) * (∑ i, Mperp i j ^ 2) * (-u) ^ 2 + lam * -u by ring]
          have hy10 : y₁Star j = 0 := by
            simp only [y₁Star, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linarith [(hg_bounds j).1]
          simp [hy10]
      · by_cases hs2j : s₂Star j = 0
        · simp [hs2j]
        · have hβneg : βStar j < 0 := by
            by_contra! hge; exact hs2j (by simp [hs2, abs_of_nonneg hge])
          have hle := nonpos_of_quad_ineq (a := lam - g j) (hCj j) (neg_pos.2 hβneg) fun u _ _ ↦ by
            have hp := hpert j u
            rw [show |βStar j + u| - |βStar j| = -u by
              rw [abs_of_nonpos (by linarith), abs_of_neg hβneg]; ring] at hp
            linarith [show -u * (lam - g j) = u * g j + lam * -u by ring]
          have hy20 : y₂Star j = 0 := by
            simp only [y₂Star, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linarith [(hg_bounds j).2]
          simp [hy20]
  have hKKTStar : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star
      y₁Star y₂Star y₁Star y₂Star := by
    refine ⟨?_, ?_, sub_self _, sub_self _, hFeas.1, hFeas.2.1,
      hFeas.2.2.1, hy1_nn, hcomp.1, hFeas.2.2.2, hy2_nn, hcomp.2⟩ <;>
    · ext j; simp only [y₁Star, y₂Star, g, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]; ring
  refine ⟨(y₁Star, y₂Star, y₁Star, y₂Star), hKKTStar, ?_⟩
  rintro ⟨y₁, y₂, ν₁, ν₂⟩ hKKT
  obtain ⟨hy1, hy2, hν1, hν2⟩ := hKKT.multipliers_eq
  exact Prod.ext hy1 (Prod.ext hy2 (Prod.ext (hν1.trans hy1) (hν2.trans hy2)))

/-! ### Part 3: Active Sets, Sign Partition, LICQ, SOSC, SCS, and Well-Posedness -/

/-- The active inequality constraint set $\mathcal{B} = \{ j \in [2n] \mid s_j = 0 \}$ indexed by
`Fin n ⊕ Fin n`. -/
noncomputable def activeIneqSet {n : ℕ} (s₁ s₂ : Fin n → ℝ) : Finset (Fin n ⊕ Fin n) := by
  classical exact Finset.univ.filter fun j ↦ Sum.elim s₁ s₂ j = 0

/-- Membership characterization for `activeIneqSet`. -/
@[simp, grind =]
theorem mem_activeIneqSet {n : ℕ} {s₁ s₂ : Fin n → ℝ} {j : Fin n ⊕ Fin n} :
    j ∈ activeIneqSet s₁ s₂ ↔ Sum.elim s₁ s₂ j = 0 := by simp [activeIneqSet]

/-- The strictly active inequality constraint set
$\mathcal{B}_+ = \{ j \in \mathcal{B} \mid \exists (y, \nu) \text{ KKT},\; \nu_j > 0 \}$. -/
def strictActiveIneqSet {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ : Fin n → ℝ) : Set (Fin n ⊕ Fin n) :=
  {j | j ∈ activeIneqSet s₁ s₂ ∧
    ∃ y₁ y₂ ν₁ ν₂, IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ ∧
      0 < Sum.elim ν₁ ν₂ j}

/-- Membership characterization for `strictActiveIneqSet`. -/
@[simp, grind =]
theorem mem_strictActiveIneqSet {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ}
    {β z s₁ s₂ : Fin n → ℝ} {j : Fin n ⊕ Fin n} :
    j ∈ strictActiveIneqSet Mperp b lam β z s₁ s₂ ↔
      j ∈ activeIneqSet s₁ s₂ ∧
        ∃ y₁ y₂ ν₁ ν₂, IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ ∧
          0 < Sum.elim ν₁ ν₂ j := by rfl

/-- Active primal variable set $\mathcal{A} = \{ i \in [n] \mid |\beta_i| > 0 \}$. -/
noncomputable def activeVarSet {n : ℕ} (β : Fin n → ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ |β i| > 0

/-- Positive primal variable index set $\mathcal{I}_+ = \{ i \in [n] \mid \beta_i > 0 \}$. -/
noncomputable def posVarSet {n : ℕ} (β : Fin n → ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ β i > 0

/-- Negative primal variable index set $\mathcal{I}_- = \{ i \in [n] \mid \beta_i < 0 \}$. -/
noncomputable def negVarSet {n : ℕ} (β : Fin n → ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ β i < 0

/-- Inactive (zero) primal variable index set $\mathcal{I}_0 = \{ i \in [n] \mid \beta_i = 0 \}$. -/
noncomputable def zeroVarSet {n : ℕ} (β : Fin n → ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ β i = 0

/-- Membership characterization for `activeVarSet`. -/
@[simp, grind =]
theorem mem_activeVarSet {n : ℕ} {β : Fin n → ℝ} {i : Fin n} :
    i ∈ activeVarSet β ↔ |β i| > 0 := by simp [activeVarSet]

/-- Membership characterization for `posVarSet`. -/
@[simp, grind =]
theorem mem_posVarSet {n : ℕ} {β : Fin n → ℝ} {i : Fin n} :
    i ∈ posVarSet β ↔ 0 < β i := by simp [posVarSet]

/-- Membership characterization for `negVarSet`. -/
@[simp, grind =]
theorem mem_negVarSet {n : ℕ} {β : Fin n → ℝ} {i : Fin n} :
    i ∈ negVarSet β ↔ β i < 0 := by simp [negVarSet]

/-- Membership characterization for `zeroVarSet`. -/
@[simp, grind =]
theorem mem_zeroVarSet {n : ℕ} {β : Fin n → ℝ} {i : Fin n} :
    i ∈ zeroVarSet β ↔ β i = 0 := by simp [zeroVarSet]

/-- Pairwise disjointness of `posVarSet`, `negVarSet`, and `zeroVarSet`. -/
theorem signVarSets_disjoint {n : ℕ} (β : Fin n → ℝ) :
    Disjoint (posVarSet β) (negVarSet β) ∧
      Disjoint (posVarSet β) (zeroVarSet β) ∧
      Disjoint (negVarSet β) (zeroVarSet β) := by
  refine ⟨Finset.disjoint_left.2 fun i h1 h2 ↦ ?_,
    Finset.disjoint_left.2 fun i h1 h2 ↦ ?_,
    Finset.disjoint_left.2 fun i h1 h2 ↦ ?_⟩ <;>
    simp only [mem_posVarSet, mem_negVarSet, mem_zeroVarSet] at h1 h2 <;> linarith

/-- The active variable set decomposes as $\mathcal{A} = \mathcal{I}_+ \cup \mathcal{I}_-$. -/
theorem posVarSet_union_negVarSet {n : ℕ} (β : Fin n → ℝ) :
    posVarSet β ∪ negVarSet β = activeVarSet β := by
  ext i
  simp only [Finset.mem_union, mem_posVarSet, mem_negVarSet, mem_activeVarSet, gt_iff_lt, abs_pos]
  exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩

/-- Complement relation: $i \notin \mathcal{A}$ if and only if $i \in \mathcal{I}_0$. -/
@[grind =]
theorem notMem_activeVarSet_iff {n : ℕ} {β : Fin n → ℝ} {i : Fin n} :
    i ∉ activeVarSet β ↔ i ∈ zeroVarSet β := by simp [abs_pos]

/-- The sign sets $\mathcal{I}_+$, $\mathcal{I}_-$, and $\mathcal{I}_0$ cover `Fin n`. -/
theorem posVarSet_union_negVarSet_union_zeroVarSet {n : ℕ} (β : Fin n → ℝ) :
    posVarSet β ∪ negVarSet β ∪ zeroVarSet β = Finset.univ := by
  ext i; rw [posVarSet_union_negVarSet]; simp [abs_pos, ne_or_eq]

/-- For any slack-feasible point, $z_i > 0$ holds on every active variable $i \in \mathcal{A}$. -/
theorem z_pos_of_mem_activeVarSet {n : ℕ} {β z s₁ s₂ : Fin n → ℝ}
    (hFeas : IsSlackFeasible β z s₁ s₂) {i : Fin n} (hi : i ∈ activeVarSet β) :
    0 < z i := by
  have hEl := (isSlackFeasible_iff_isElasticFeasible β z s₁ s₂).1 hFeas |>.2.2
  exact lt_of_lt_of_le (mem_activeVarSet.1 hi) ((isElasticFeasible_iff_abs_le β z).1 hEl i)

/-- Active submatrix $N_{\mathcal{A}} = (M_\perp)_{:, \mathcal{A}}$ keeping only the columns in
$\mathcal{A}$. -/
def activeSubmatrix {obs : Type*} {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (𝒜 : Finset (Fin n)) :
    Matrix obs {j : Fin n // j ∈ 𝒜} ℝ :=
  fun r c ↦ Mperp r c.1

/-- Unfolding equation for `activeSubmatrix`. -/
theorem activeSubmatrix_def {obs : Type*} {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (𝒜 : Finset (Fin n)) :
    activeSubmatrix Mperp 𝒜 = fun r c ↦ Mperp r c.1 := by rfl

/-- Entrywise evaluation of `activeSubmatrix`. -/
@[simp, grind =]
theorem activeSubmatrix_apply {obs : Type*} {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (𝒜 : Finset (Fin n))
    (r : obs) (c : {j : Fin n // j ∈ 𝒜}) :
    activeSubmatrix Mperp 𝒜 r c = Mperp r c.1 := by rfl

/-- Packing four primal coordinate vectors $(\beta, z, s_1, s_2)$ into $\mathbb{R}^{4n}$ indexed by
`(Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)`. -/
def packPrimal4 {n : ℕ} (β z s₁ s₂ : Fin n → ℝ) :
    (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → ℝ :=
  Sum.elim (Sum.elim β z) (Sum.elim s₁ s₂)

/-- Full $4n \times 4n$ affine constraint Jacobian
$J = \begin{bmatrix} I & I & -I & 0 \\ -I & I & 0 & -I \\ 0 & 0 & I & 0 \\ 0 & 0 & 0 & I
\end{bmatrix}$ of $(g(\beta, z, s), h(\beta, z, s))$ with respect to $(\beta, z, s_1, s_2)$. -/
def slackConstraintJacobian (n : ℕ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 1 (-1) 1) (Matrix.fromBlocks (-1) 0 0 (-1))
    0 (Matrix.fromBlocks 1 0 0 1)

/-- Explicit inverse of `slackConstraintJacobian n`. -/
noncomputable def slackConstraintJacobianInv (n : ℕ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℝ :=
  let A0Inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks ((1 / 2 : ℝ) • 1) (-(1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
  Matrix.fromBlocks A0Inv A0Inv 0 (Matrix.fromBlocks 1 0 0 1)

/-- Action of `slackConstraintJacobian n` on `packPrimal4 β z s₁ s₂` recovers the equality and
inequality constraint vectors $((z + \beta - s_1, z - \beta - s_2), (s_1, s_2))$. -/
theorem slackConstraintJacobian_mulVec_packPrimal4 {n : ℕ} (β z s₁ s₂ : Fin n → ℝ) :
    slackConstraintJacobian n *ᵥ packPrimal4 β z s₁ s₂ =
      Sum.elim (Sum.elim (z + β - s₁) (z - β - s₂)) (Sum.elim s₁ s₂) := by
  ext (⟨k | k⟩ | ⟨k | k⟩) <;>
    simp [slackConstraintJacobian, packPrimal4, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec] <;>
    ring

private theorem blockA0_mul (n : ℕ) :
    let I : Matrix (Fin n) (Fin n) ℝ := 1
    let A0 := Matrix.fromBlocks I I (-I) I
    let A0Inv := Matrix.fromBlocks ((1 / 2 : ℝ) • I) (-(1 / 2 : ℝ) • I)
      ((1 / 2 : ℝ) • I) ((1 / 2 : ℝ) • I)
    A0 * A0Inv = 1 ∧ A0Inv * A0 = 1 := by
  intro I A0 A0Inv
  constructor <;>
  · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [I, Matrix.one_apply] <;> split_ifs <;> ring

/-- Right-inverse identity `slackConstraintJacobian n * slackConstraintJacobianInv n = 1`. -/
theorem slackConstraintJacobian_mul_inv (n : ℕ) :
    slackConstraintJacobian n * slackConstraintJacobianInv n = 1 := by
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hI2 : Matrix.fromBlocks I 0 0 I = 1 := Matrix.fromBlocks_one
  have hnegI2 : Matrix.fromBlocks (-I) 0 0 (-I) = -1 := by rw [← hI2, Matrix.fromBlocks_neg]; simp
  unfold slackConstraintJacobian slackConstraintJacobianInv; dsimp only
  change Matrix.fromBlocks (Matrix.fromBlocks I I (-I) I) (Matrix.fromBlocks (-I) 0 0 (-I)) 0
      (Matrix.fromBlocks I 0 0 I) * _ = 1
  rw [hI2, hnegI2, Matrix.fromBlocks_multiply, (blockA0_mul n).1]
  simp [Matrix.fromBlocks_one]

/-- Left-inverse identity `slackConstraintJacobianInv n * slackConstraintJacobian n = 1`. -/
theorem slackConstraintJacobianInv_mul (n : ℕ) :
    slackConstraintJacobianInv n * slackConstraintJacobian n = 1 := by
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hI2 : Matrix.fromBlocks I 0 0 I = 1 := Matrix.fromBlocks_one
  have hnegI2 : Matrix.fromBlocks (-I) 0 0 (-I) = -1 := by rw [← hI2, Matrix.fromBlocks_neg]; simp
  unfold slackConstraintJacobian slackConstraintJacobianInv; dsimp only
  change _ * Matrix.fromBlocks (Matrix.fromBlocks I I (-I) I) (Matrix.fromBlocks (-I) 0 0 (-I)) 0
      (Matrix.fromBlocks I 0 0 I) = 1
  rw [hI2, hnegI2, Matrix.fromBlocks_multiply, (blockA0_mul n).2]
  simp [Matrix.fromBlocks_one]

/-- The full $4n \times 4n$ affine constraint Jacobian `slackConstraintJacobian n` is invertible. -/
theorem isUnit_slackConstraintJacobian (n : ℕ) : IsUnit (slackConstraintJacobian n) :=
  ⟨⟨slackConstraintJacobian n, slackConstraintJacobianInv n,
    slackConstraintJacobian_mul_inv n, slackConstraintJacobianInv_mul n⟩, rfl⟩

/-- Gradient vector $\nabla g_i \in \mathbb{R}^{4n}$ of the $i$-th equality constraint. -/
def eqConstraintGrad {n : ℕ} (i : Fin n ⊕ Fin n) : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → ℝ :=
  slackConstraintJacobian n (Sum.inl i)

/-- Gradient vector $\nabla h_j \in \mathbb{R}^{4n}$ of the $j$-th inequality constraint. -/
def ineqConstraintGrad {n : ℕ} (j : Fin n ⊕ Fin n) : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → ℝ :=
  slackConstraintJacobian n (Sum.inr j)

/-- Indexed family of active constraint gradients
$\{\nabla g_i\}_{i \in [2n]} \sqcup \{\nabla h_j\}_{j \in \mathcal{B}}$ in $\mathbb{R}^{4n}$. -/
noncomputable def activeConstraintGrad {n : ℕ} (s₁ s₂ : Fin n → ℝ) :
    (Fin n ⊕ Fin n) ⊕ {j : Fin n ⊕ Fin n // j ∈ activeIneqSet s₁ s₂} →
      ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → ℝ) :=
  Sum.elim eqConstraintGrad (fun j ↦ ineqConstraintGrad j.1)

/-- Linear independence constraint qualification (LICQ): linear independence over $\mathbb{R}$ of
the equality constraint gradients together with the active inequality constraint gradients. -/
def HoldsLICQ {n : ℕ} (s₁ s₂ : Fin n → ℝ) : Prop := LinearIndependent ℝ (activeConstraintGrad s₁ s₂)

/-- Unfolding equation for `HoldsLICQ`. -/
theorem holdsLICQ_def {n : ℕ} (s₁ s₂ : Fin n → ℝ) :
    HoldsLICQ s₁ s₂ ↔ LinearIndependent ℝ (activeConstraintGrad s₁ s₂) := by rfl

/-- The standard-form slack QP satisfies LICQ unconditionally at every point. -/
theorem slackQP_holdsLICQ {n : ℕ} (s₁ s₂ : Fin n → ℝ) : HoldsLICQ s₁ s₂ := by
  have hFull : LinearIndependent ℝ (fun r ↦ slackConstraintJacobian n r) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hvec : c ᵥ* slackConstraintJacobian n = 0 := by
      ext col; simpa [Matrix.vecMul, dotProduct] using congr_fun hc col
    have hc0 : c = (c ᵥ* slackConstraintJacobian n) ᵥ* slackConstraintJacobianInv n := by
      rw [Matrix.vecMul_vecMul, slackConstraintJacobian_mul_inv, Matrix.vecMul_one]
    rw [hvec, Matrix.zero_vecMul] at hc0; exact congr_fun hc0
  have heq : activeConstraintGrad s₁ s₂ =
      (fun r ↦ slackConstraintJacobian n r) ∘ Sum.map id Subtype.val := by
    ext (i | j) col <;> rfl
  rw [HoldsLICQ, heq]
  exact hFull.comp _ (Function.Injective.sumMap Function.injective_id Subtype.val_injective)

/-- LICQ directly implies uniqueness of dual KKT multipliers $(y_1, y_2, \nu_1, \nu_2)$. -/
theorem kkt_multipliers_unique_of_holdsLICQ {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ}
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ y₁' y₂' ν₁' ν₂' : Fin n → ℝ}
    (hLICQ : HoldsLICQ s₁ s₂)
    (h1 : IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂)
    (h2 : IsKKTSolution Mperp b lam β z s₁ s₂ y₁' y₂' ν₁' ν₂') :
    y₁ = y₁' ∧ y₂ = y₂' ∧ ν₁ = ν₁' ∧ ν₂ = ν₂' := by
  rcases h1 with ⟨e1, e2, e3, e4, -, -, hs1, hν1, hc1, hs2, hν2, hc2⟩
  rcases h2 with ⟨f1, f2, f3, f4, -, -, -, hν1', hc1', -, hν2', hc2'⟩
  have hinact : ∀ (νa νb : Fin n → ℝ),
      (∀ k, 0 ≤ νa k) → s₁ ⬝ᵥ νa = 0 → (∀ k, 0 ≤ νb k) → s₂ ⬝ᵥ νb = 0 →
      ∀ j : Fin n ⊕ Fin n, j ∉ activeIneqSet s₁ s₂ → Sum.elim νa νb j = 0 := by
    intro νa νb hνa hca hνb hcb j hj; rw [mem_activeIneqSet] at hj
    cases j with
    | inl k =>
      exact (mul_eq_zero.1 ((dotProduct_eq_zero_iff_mul_eq_zero hs1 hνa).1 hca k)).resolve_left hj
    | inr k =>
      exact (mul_eq_zero.1 ((dotProduct_eq_zero_iff_mul_eq_zero hs2 hνb).1 hcb k)).resolve_left hj
  have hν_inact := hinact ν₁ ν₂ hν1 hc1 hν2 hc2
  have hν'_inact := hinact ν₁' ν₂' hν1' hc1' hν2' hc2'
  let coeff : (Fin n ⊕ Fin n) ⊕ {j : Fin n ⊕ Fin n // j ∈ activeIneqSet s₁ s₂} → ℝ :=
    Sum.elim (Sum.elim (y₁ - y₁') (y₂ - y₂')) (fun j ↦ Sum.elim (ν₁ - ν₁') (ν₂ - ν₂') j.1)
  have hcomb : ∑ idx, coeff idx • activeConstraintGrad s₁ s₂ idx = 0 := by
    ext col; rw [Finset.sum_apply, Fintype.sum_sum_type]
    have hsum_act :
        (∑ j : {j : Fin n ⊕ Fin n // j ∈ activeIneqSet s₁ s₂},
          Sum.elim (ν₁ - ν₁') (ν₂ - ν₂') j.1 * ineqConstraintGrad j.1 col) =
        ∑ j : Fin n ⊕ Fin n,
          Sum.elim (ν₁ - ν₁') (ν₂ - ν₂') j * ineqConstraintGrad j col := by
      rw [Finset.sum_coe_sort (activeIneqSet s₁ s₂)
        (fun j ↦ Sum.elim (ν₁ - ν₁') (ν₂ - ν₂') j * ineqConstraintGrad j col)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have h0a := hν_inact j hj; have h0b := hν'_inact j hj; cases j <;> simp_all
    simp only [coeff, activeConstraintGrad, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    rw [hsum_act]
    rcases col with (⟨k | k⟩ | ⟨k | k⟩)
    · have hk1 := congr_fun e1 k; have hk2 := congr_fun f1 k
      simp [eqConstraintGrad, ineqConstraintGrad, slackConstraintJacobian,
        Fintype.sum_sum_type, Matrix.one_apply] at hk1 hk2 ⊢; linarith
    · have hk1 := congr_fun e2 k; have hk2 := congr_fun f2 k
      simp [eqConstraintGrad, ineqConstraintGrad, slackConstraintJacobian,
        Fintype.sum_sum_type, Matrix.one_apply] at hk1 hk2 ⊢; linarith
    · have hk1 := congr_fun e3 k; have hk2 := congr_fun f3 k
      simp [eqConstraintGrad, ineqConstraintGrad, slackConstraintJacobian,
        Fintype.sum_sum_type, Matrix.one_apply] at hk1 hk2 ⊢; linarith
    · have hk1 := congr_fun e4 k; have hk2 := congr_fun f4 k
      simp [eqConstraintGrad, ineqConstraintGrad, slackConstraintJacobian,
        Fintype.sum_sum_type, Matrix.one_apply] at hk1 hk2 ⊢; linarith
  have hzero := (Fintype.linearIndependent_iff.1 hLICQ) coeff hcomb
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k; have hk := hzero (Sum.inl (Sum.inl k))
    simp only [coeff, Sum.elim_inl, Pi.sub_apply] at hk; linarith
  · ext k; have hk := hzero (Sum.inl (Sum.inr k))
    simp only [coeff, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply] at hk; linarith
  · ext k; by_cases hk_act : Sum.inl k ∈ activeIneqSet s₁ s₂
    · have hk := hzero (Sum.inr ⟨Sum.inl k, hk_act⟩)
      simp only [coeff, Sum.elim_inr, Sum.elim_inl, Pi.sub_apply] at hk; linarith
    · have h0a := hν_inact (Sum.inl k) hk_act; have h0b := hν'_inact (Sum.inl k) hk_act
      simp only [Sum.elim_inl] at h0a h0b; linarith
  · ext k; by_cases hk_act : Sum.inr k ∈ activeIneqSet s₁ s₂
    · have hk := hzero (Sum.inr ⟨Sum.inr k, hk_act⟩)
      simp only [coeff, Sum.elim_inr, Pi.sub_apply] at hk; linarith
    · have h0a := hν_inact (Sum.inr k) hk_act; have h0b := hν'_inact (Sum.inr k) hk_act
      simp only [Sum.elim_inr] at h0a h0b; linarith

/-- Critical cone of first-order feasible directions $(d_\beta, d_z, d_{s_1}, d_{s_2})$ at
$(\beta, z, s_1, s_2)$. -/
def InCriticalCone {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ dβ dz ds₁ ds₂ : Fin n → ℝ) : Prop :=
  dz + dβ - ds₁ = 0 ∧ dz - dβ - ds₂ = 0 ∧
  (∀ j ∈ strictActiveIneqSet Mperp b lam β z s₁ s₂, Sum.elim ds₁ ds₂ j = 0) ∧
  (∀ j, j ∈ activeIneqSet s₁ s₂ →
    j ∉ strictActiveIneqSet Mperp b lam β z s₁ s₂ → 0 ≤ Sum.elim ds₁ ds₂ j)

/-- Unfolding equation for `InCriticalCone`. -/
theorem inCriticalCone_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ dβ dz ds₁ ds₂ : Fin n → ℝ) :
    InCriticalCone Mperp b lam β z s₁ s₂ dβ dz ds₁ ds₂ ↔
      dz + dβ - ds₁ = 0 ∧ dz - dβ - ds₂ = 0 ∧
      (∀ j ∈ strictActiveIneqSet Mperp b lam β z s₁ s₂, Sum.elim ds₁ ds₂ j = 0) ∧
      (∀ j, j ∈ activeIneqSet s₁ s₂ →
        j ∉ strictActiveIneqSet Mperp b lam β z s₁ s₂ → 0 ≤ Sum.elim ds₁ ds₂ j) := by rfl

/-- Second-order sufficient condition (SOSC) at $(\beta, z, s_1, s_2)$: for all KKT multipliers
$(y_1, y_2, \nu_1, \nu_2)$, the primal Hessian quadratic form $\|M_\perp d_\beta\|_2^2$ is coercive
on `InCriticalCone`. -/
def HoldsSOSC {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ) (β z s₁ s₂ : Fin n → ℝ) : Prop :=
  ∀ y₁ y₂ ν₁ ν₂, IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
    ∃ α > 0, ∀ dβ dz ds₁ ds₂, InCriticalCone Mperp b lam β z s₁ s₂ dβ dz ds₁ ds₂ →
      α * (∑ i, dβ i ^ 2 + ∑ i, dz i ^ 2 + ∑ i, ds₁ i ^ 2 + ∑ i, ds₂ i ^ 2) ≤
        ∑ r, ((Mperp *ᵥ dβ) r) ^ 2

/-- Unfolding equation for `HoldsSOSC`. -/
theorem holdsSOSC_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ) (β z s₁ s₂ : Fin n → ℝ) :
    HoldsSOSC Mperp b lam β z s₁ s₂ ↔
      ∀ y₁ y₂ ν₁ ν₂, IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
        ∃ α > 0, ∀ dβ dz ds₁ ds₂, InCriticalCone Mperp b lam β z s₁ s₂ dβ dz ds₁ ds₂ →
          α * (∑ i, dβ i ^ 2 + ∑ i, dz i ^ 2 + ∑ i, ds₁ i ^ 2 + ∑ i, ds₂ i ^ 2) ≤
            ∑ r, ((Mperp *ᵥ dβ) r) ^ 2 := by rfl

/-- Strict complementarity condition (SCS): $s_{1,i} + \nu_{1,i} > 0$ and
$s_{2,i} + \nu_{2,i} > 0$ for all $i \in [n]$. -/
def HoldsSCS {n : ℕ} (s₁ s₂ ν₁ ν₂ : Fin n → ℝ) : Prop :=
  ∀ i, 0 < s₁ i + ν₁ i ∧ 0 < s₂ i + ν₂ i

/-- Unfolding equation for `HoldsSCS`. -/
theorem holdsSCS_def {n : ℕ} (s₁ s₂ ν₁ ν₂ : Fin n → ℝ) :
    HoldsSCS s₁ s₂ ν₁ ν₂ ↔ ∀ i, 0 < s₁ i + ν₁ i ∧ 0 < s₂ i + ν₂ i := by rfl

/-- Under strict complementarity at a KKT solution, the strictly active inequality set equals the
entire active inequality set: $\mathcal{B}_+ = \mathcal{B}$. -/
theorem strictActiveIneqSet_eq_activeIneqSet_of_scs {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ}
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂)
    (hSCS : HoldsSCS s₁ s₂ ν₁ ν₂) :
    strictActiveIneqSet Mperp b lam β z s₁ s₂ = (activeIneqSet s₁ s₂ : Set (Fin n ⊕ Fin n)) := by
  ext j; simp only [mem_strictActiveIneqSet, Finset.mem_coe, and_iff_left_iff_imp]
  intro hj; rw [mem_activeIneqSet] at hj; refine ⟨y₁, y₂, ν₁, ν₂, hKKT, ?_⟩
  cases j with
  | inl i => simp only [Sum.elim_inl] at hj ⊢; linarith [(hSCS i).1]
  | inr i => simp only [Sum.elim_inr] at hj ⊢; linarith [(hSCS i).2]

/-- Characterization of slack variables and bound multipliers across `posVarSet`, `negVarSet`, and
`zeroVarSet` at any KKT solution satisfying strict complementarity for `0 < lam`. -/
theorem scs_multiplier_characterization {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂)
    (hSCS : HoldsSCS s₁ s₂ ν₁ ν₂) :
    (∀ i ∈ posVarSet β, ν₁ i = 0 ∧ ν₂ i = lam ∧ s₁ i = 2 * β i ∧ s₂ i = 0) ∧
      (∀ i ∈ negVarSet β, ν₁ i = lam ∧ ν₂ i = 0 ∧ s₁ i = 0 ∧ s₂ i = -2 * β i) ∧
      (∀ i ∈ zeroVarSet β, 0 < ν₁ i ∧ 0 < ν₂ i ∧ ν₁ i + ν₂ i = lam ∧ s₁ i = 0 ∧ s₂ i = 0) := by
  obtain ⟨hFeas, hMin⟩ := isGlobalMin_of_isKKTSolution hKKT
  obtain ⟨-, hs1_eq, hs2_eq, -⟩ := eq_abs_of_isGlobalMin_slack Mperp b hlam hFeas hMin
  rcases hKKT with ⟨-, eq2, eq3, eq4, -, -, hs1_nn, hν1_nn, hc1, hs2_nn, hν2_nn, hc2⟩
  have hν_sum : ∀ i, ν₁ i + ν₂ i = lam := fun i ↦ by
    have h2 := congr_fun eq2 i; have h3 := congr_fun eq3 i; have h4 := congr_fun eq4 i
    simp only [Pi.sub_apply, Pi.zero_apply] at h2 h3 h4; linarith
  have hm1 := (dotProduct_eq_zero_iff_mul_eq_zero hs1_nn hν1_nn).1 hc1
  have hm2 := (dotProduct_eq_zero_iff_mul_eq_zero hs2_nn hν2_nn).1 hc2
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [mem_posVarSet] at hi
    have hs1i : s₁ i = 2 * β i := by simp only [hs1_eq, abs_of_pos hi]; ring
    have hν1i : ν₁ i = 0 := (mul_eq_zero.1 (hm1 i)).resolve_left (by linarith)
    exact ⟨hν1i, by linarith [hν_sum i], hs1i, by simp [hs2_eq, abs_of_pos hi]⟩
  · rw [mem_negVarSet] at hi
    have hs2i : s₂ i = -2 * β i := by simp only [hs2_eq, abs_of_neg hi]; ring
    have hν2i : ν₂ i = 0 := (mul_eq_zero.1 (hm2 i)).resolve_left (by linarith)
    exact ⟨by linarith [hν_sum i], hν2i, by simp [hs1_eq, abs_of_neg hi], hs2i⟩
  · rw [mem_zeroVarSet] at hi
    have hs1i : s₁ i = 0 := by simp [hs1_eq, hi]
    have hs2i : s₂ i = 0 := by simp [hs2_eq, hi]
    exact ⟨by linarith [(hSCS i).1], by linarith [(hSCS i).2], hν_sum i, hs1i, hs2i⟩

/-- SOSC at a KKT solution directly implies uniqueness of the primal global minimizer of
`elasticObj` over `IsSlackFeasible`. -/
theorem unique_primal_of_holdsSOSC {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ}
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSOSC : HoldsSOSC Mperp b lam βStar zStar s₁Star s₂Star)
    {β z s₁ s₂ : Fin n → ℝ}
    (hFeas : IsSlackFeasible β z s₁ s₂)
    (hOpt : elasticObj Mperp b lam β z ≤ elasticObj Mperp b lam βStar zStar) :
    β = βStar ∧ z = zStar ∧ s₁ = s₁Star ∧ s₂ = s₂Star := by
  have hFeasStar := hKKT.isSlackFeasible
  have hGap := elasticObj_eq_add_gap_of_isKKTSolution hKKT hFeas
  have hsq_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i, ((Mperp *ᵥ (β - βStar)) i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hν1_nn : 0 ≤ ν₁Star ⬝ᵥ s₁ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hKKT.2.2.2.2.2.2.2.1 j) (hFeas.2.2.1 j)
  have hν2_nn : 0 ≤ ν₂Star ⬝ᵥ s₂ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hKKT.2.2.2.2.2.2.2.2.2.2.1 j) (hFeas.2.2.2 j)
  have hsq_zero : ∑ i, ((Mperp *ᵥ (β - βStar)) i) ^ 2 = 0 := by nlinarith
  have hCone : InCriticalCone Mperp b lam βStar zStar s₁Star s₂Star
      (β - βStar) (z - zStar) (s₁ - s₁Star) (s₂ - s₂Star) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext j; have h1 := congr_fun hFeas.1 j; have h2 := congr_fun hFeasStar.1 j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
    · ext j; have h1 := congr_fun hFeas.2.1 j; have h2 := congr_fun hFeasStar.2.1 j
      simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
    · rintro j ⟨hj_act, y₁', y₂', ν₁', ν₂', hKKT', hν'_pos⟩
      rw [mem_activeIneqSet] at hj_act
      have hGap' := elasticObj_eq_add_gap_of_isKKTSolution hKKT' hFeas
      have hν1'_nn : 0 ≤ ν₁' ⬝ᵥ s₁ :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hKKT'.2.2.2.2.2.2.2.1 k) (hFeas.2.2.1 k)
      have hν2'_nn : 0 ≤ ν₂' ⬝ᵥ s₂ :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hKKT'.2.2.2.2.2.2.2.2.2.2.1 k) (hFeas.2.2.2 k)
      cases j with
      | inl k =>
        have hc1' : s₁ ⬝ᵥ ν₁' = 0 := by rw [dotProduct_comm]; linarith
        have hk := (dotProduct_eq_zero_iff_mul_eq_zero hFeas.2.2.1 hKKT'.2.2.2.2.2.2.2.1).1 hc1' k
        simp only [Sum.elim_inl] at hj_act hν'_pos ⊢
        simp [(mul_eq_zero.1 hk).resolve_right hν'_pos.ne', hj_act]
      | inr k =>
        have hc2' : s₂ ⬝ᵥ ν₂' = 0 := by rw [dotProduct_comm]; linarith
        have hk :=
          (dotProduct_eq_zero_iff_mul_eq_zero hFeas.2.2.2 hKKT'.2.2.2.2.2.2.2.2.2.2.1).1 hc2' k
        simp only [Sum.elim_inr] at hj_act hν'_pos ⊢
        simp [(mul_eq_zero.1 hk).resolve_right hν'_pos.ne', hj_act]
    · intro j hj_act _
      rw [mem_activeIneqSet] at hj_act
      cases j with
      | inl k =>
        simp only [Sum.elim_inl, Pi.sub_apply] at hj_act ⊢; simpa [hj_act] using hFeas.2.2.1 k
      | inr k =>
        simp only [Sum.elim_inr, Pi.sub_apply] at hj_act ⊢; simpa [hj_act] using hFeas.2.2.2 k
  obtain ⟨α, hα, hα_ineq⟩ := hSOSC y₁Star y₂Star ν₁Star ν₂Star hKKT
  have hnorm_le := hα_ineq (β - βStar) (z - zStar) (s₁ - s₁Star) (s₂ - s₂Star) hCone
  rw [hsq_zero] at hnorm_le
  have hs_dβ : 0 ≤ ∑ i, (β - βStar) i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_dz : 0 ≤ ∑ i, (z - zStar) i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_ds1 : 0 ≤ ∑ i, (s₁ - s₁Star) i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_ds2 : 0 ≤ ∑ i, (s₂ - s₂Star) i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have eq_of_sq_sum : ∀ {u v : Fin n → ℝ}, ∑ i, (u - v) i ^ 2 = 0 → u = v := fun {u v} huv ↦ by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ((u - v) i)).1 huv
    ext i; have hi := sq_eq_zero_iff.1 (hall i (Finset.mem_univ i))
    simp only [Pi.sub_apply] at hi; linarith
  exact ⟨eq_of_sq_sum (by nlinarith), eq_of_sq_sum (by nlinarith),
    eq_of_sq_sum (by nlinarith), eq_of_sq_sum (by nlinarith)⟩

private theorem exists_pos_sq_le_mulVec_sq_of_injective {obs ι : Type*} [Fintype obs] [Fintype ι]
    (N : Matrix obs ι ℝ) (hInj : Function.Injective N.mulVecLin) :
    ∃ c > 0, ∀ v : ι → ℝ, c * (∑ j, v j ^ 2) ≤ ∑ r, ((N *ᵥ v) r) ^ 2 := by
  by_cases hEmp : IsEmpty ι
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    rw [Finset.sum_eq_zero fun j _ ↦ (hEmp.false j).elim, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · obtain ⟨j₀⟩ := not_isEmpty_iff.1 hEmp
    classical
    let S : Set (ι → ℝ) := {v | ∑ j, v j ^ 2 = 1}
    have hS_sub : S ⊆ Metric.closedBall (0 : ι → ℝ) 1 := fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
      have hj : v j ^ 2 ≤ 1 ^ 2 := by
        rw [one_pow, ← hv]
        exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs] using abs_le.2 (abs_le_of_sq_le_sq' hj zero_le_one)
    have hCont_s : Continuous fun v : ι → ℝ ↦ ∑ j, v j ^ 2 :=
      continuous_finsetSum _ fun j _ ↦ (continuous_apply j).pow 2
    have hCont_q : Continuous fun v : ι → ℝ ↦ ∑ r, ((N *ᵥ v) r) ^ 2 :=
      continuous_finsetSum _ fun r _ ↦ by
        have hmul : Continuous fun v : ι → ℝ ↦ (N *ᵥ v) r := by
          simpa [Matrix.mulVec, dotProduct] using
            continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
        exact hmul.pow 2
    have hS_compact : IsCompact S :=
      (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset
        (isClosed_singleton.preimage hCont_s) hS_sub
    have hv₀ : (Pi.single j₀ (1 : ℝ) : ι → ℝ) ∈ S := by
      change ∑ j : ι, ((Pi.single j₀ (1 : ℝ) : ι → ℝ) j) ^ 2 = 1
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun hj ↦ absurd (Finset.mem_univ j₀) hj)]
      simp
    obtain ⟨vMin, hvMinS, hvMin⟩ := hS_compact.exists_isMinOn ⟨_, hv₀⟩ hCont_q.continuousOn
    let c : ℝ := ∑ r, ((N *ᵥ vMin) r) ^ 2
    have hc_pos : 0 < c := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hc0 ↦ ?_
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg ((N *ᵥ vMin) r)).1
        hc0.symm
      have hvMin0 : vMin = 0 := hInj <| by
        ext r; simpa [Matrix.mulVecLin_apply] using sq_eq_zero_iff.1 (hall r (Finset.mem_univ r))
      have h1 : (∑ j, vMin j ^ 2) = 1 := hvMinS
      simp [hvMin0] at h1
    refine ⟨c, hc_pos, fun v ↦ ?_⟩
    by_cases hv0 : ∑ j, v j ^ 2 = 0
    · rw [hv0, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hv_pos : 0 < ∑ j, v j ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hv0)
      let t : ℝ := Real.sqrt (∑ j, v j ^ 2)
      have ht : 0 < t := Real.sqrt_pos.2 hv_pos
      have ht_sq : t ^ 2 = ∑ j, v j ^ 2 := Real.sq_sqrt hv_pos.le
      have huS : t⁻¹ • v ∈ S := by
        change ∑ j, (t⁻¹ * v j) ^ 2 = 1
        have hsum_u : (∑ j, (t⁻¹ * v j) ^ 2) = t⁻¹ ^ 2 * ∑ j, v j ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_u, ← ht_sq]; field_simp [ht.ne']
      have hmv : c ≤ ∑ r, ((N *ᵥ (t⁻¹ • v)) r) ^ 2 := hvMin huS
      have hcu : c ≤ t⁻¹ ^ 2 * ∑ r, ((N *ᵥ v) r) ^ 2 := by
        simpa only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
          using hmv
      have hmul := mul_le_mul_of_nonneg_right hcu (sq_nonneg t)
      have hcancel : t⁻¹ ^ 2 * (∑ r, ((N *ᵥ v) r) ^ 2) * t ^ 2 = ∑ r, ((N *ᵥ v) r) ^ 2 := by
        field_simp [ht.ne']
      rw [hcancel, ht_sq] at hmul; linarith

/-- Critical-cone zero-block vanishing and squared-norm relations at any KKT solution satisfying
strict complementarity for `0 < lam`. -/
theorem criticalCone_norm_relations_of_scs {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star dβ dz ds₁ ds₂ : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hd : InCriticalCone Mperp b lam βStar zStar s₁Star s₂Star dβ dz ds₁ ds₂) :
    (∀ i ∈ zeroVarSet βStar, dβ i = 0 ∧ dz i = 0 ∧ ds₁ i = 0 ∧ ds₂ i = 0) ∧
    (∑ i, dz i ^ 2 = ∑ i, dβ i ^ 2) ∧
    (∑ i, ds₁ i ^ 2 + ∑ i, ds₂ i ^ 2 = 4 * ∑ i, dβ i ^ 2) ∧
    (∑ i, dβ i ^ 2 + ∑ i, dz i ^ 2 + ∑ i, ds₁ i ^ 2 + ∑ i, ds₂ i ^ 2 =
      6 * ∑ j : {j : Fin n // j ∈ activeVarSet βStar}, dβ j.1 ^ 2) := by
  have hBplus := strictActiveIneqSet_eq_activeIneqSet_of_scs hKKT hSCS
  obtain ⟨hPosChar, hNegChar, hZeroChar⟩ := scs_multiplier_characterization hlam hKKT hSCS
  rcases hd with ⟨eq1, eq2, hds_strict, -⟩
  rw [hBplus] at hds_strict
  have hds1_z : ∀ i, s₁Star i = 0 → ds₁ i = 0 := fun i hs1 ↦ by
    simpa using hds_strict (Sum.inl i) (by simp [hs1])
  have hds2_z : ∀ i, s₂Star i = 0 → ds₂ i = 0 := fun i hs2 ↦ by
    simpa using hds_strict (Sum.inr i) (by simp [hs2])
  have hzero : ∀ i ∈ zeroVarSet βStar, dβ i = 0 ∧ dz i = 0 ∧ ds₁ i = 0 ∧ ds₂ i = 0 := by
    intro i hi; obtain ⟨-, -, -, hs1i, hs2i⟩ := hZeroChar i hi
    have h1i := hds1_z i hs1i; have h2i := hds2_z i hs2i
    have he1 := congr_fun eq1 i; have he2 := congr_fun eq2 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, h1i, h2i] at he1 he2
    exact ⟨by linarith, by linarith, h1i, h2i⟩
  have hpt : ∀ i : Fin n, dz i ^ 2 = dβ i ^ 2 ∧ ds₁ i ^ 2 + ds₂ i ^ 2 = 4 * dβ i ^ 2 := fun i ↦ by
    have he1 := congr_fun eq1 i; have he2 := congr_fun eq2 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at he1 he2
    rcases lt_trichotomy (βStar i) 0 with hneg | h0 | hpos
    · have h1i := hds1_z i (hNegChar i (mem_negVarSet.2 hneg)).2.2.1
      rw [show dz i = -dβ i by linarith, h1i, show ds₂ i = -2 * dβ i by linarith]
      exact ⟨by ring, by ring⟩
    · obtain ⟨hdβi, hdzi, h1i, h2i⟩ := hzero i (mem_zeroVarSet.2 h0); simp [hdβi, hdzi, h1i, h2i]
    · have h2i := hds2_z i (hPosChar i (mem_posVarSet.2 hpos)).2.2.2
      rw [show dz i = dβ i by linarith, show ds₁ i = 2 * dβ i by linarith, h2i]
      exact ⟨by ring, by ring⟩
  have hsum_dz : ∑ i, dz i ^ 2 = ∑ i, dβ i ^ 2 := Finset.sum_congr rfl fun i _ ↦ (hpt i).1
  have hsum_ds : ∑ i, ds₁ i ^ 2 + ∑ i, ds₂ i ^ 2 = 4 * ∑ i, dβ i ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hpt i).2
  have hsum_act : ∑ i, dβ i ^ 2 = ∑ j : {j : Fin n // j ∈ activeVarSet βStar}, dβ j.1 ^ 2 := by
    rw [Finset.sum_coe_sort (activeVarSet βStar) (fun j ↦ dβ j ^ 2)]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp [(hzero i (notMem_activeVarSet_iff.1 hi)).1]).symm
  exact ⟨hzero, hsum_dz, hsum_ds, by linarith⟩

/-- Well-posedness of the slack QP under strict complementarity and full column rank of the active
submatrix $N_{\mathcal{A}}$ for `0 < lam`: critical-cone norm relations, `HoldsSOSC`, and unique
primal global optimality. -/
theorem slackQP_holdsSOSC_of_scs_fullColRank {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    (∀ dβ dz ds₁ ds₂, InCriticalCone Mperp b lam βStar zStar s₁Star s₂Star dβ dz ds₁ ds₂ →
      (∀ i ∈ zeroVarSet βStar, dβ i = 0 ∧ dz i = 0 ∧ ds₁ i = 0 ∧ ds₂ i = 0) ∧
      (∑ i, dz i ^ 2 = ∑ i, dβ i ^ 2) ∧
      (∑ i, ds₁ i ^ 2 + ∑ i, ds₂ i ^ 2 = 4 * ∑ i, dβ i ^ 2) ∧
      (∑ i, dβ i ^ 2 + ∑ i, dz i ^ 2 + ∑ i, ds₁ i ^ 2 + ∑ i, ds₂ i ^ 2 =
        6 * ∑ j : {j : Fin n // j ∈ activeVarSet βStar}, dβ j.1 ^ 2)) ∧
    HoldsSOSC Mperp b lam βStar zStar s₁Star s₂Star ∧
    (IsSlackFeasible βStar zStar s₁Star s₂Star ∧
      ∀ β z s₁ s₂, IsSlackFeasible β z s₁ s₂ →
        (elasticObj Mperp b lam βStar zStar ≤ elasticObj Mperp b lam β z ∧
          (elasticObj Mperp b lam β z ≤ elasticObj Mperp b lam βStar zStar →
            β = βStar ∧ z = zStar ∧ s₁ = s₁Star ∧ s₂ = s₂Star))) := by
  have hSOSC : HoldsSOSC Mperp b lam βStar zStar s₁Star s₂Star := by
    obtain ⟨c, hc_pos, hc_ineq⟩ :=
      exists_pos_sq_le_mulVec_sq_of_injective (activeSubmatrix Mperp (activeVarSet βStar)) hRank
    intro _ _ _ _ _
    refine ⟨c / 6, by positivity, fun dβ dz ds₁ ds₂ hd ↦ ?_⟩
    obtain ⟨hzero, -, -, htot⟩ := criticalCone_norm_relations_of_scs hlam hKKT hSCS hd
    have hmul_act : Mperp *ᵥ dβ =
        activeSubmatrix Mperp (activeVarSet βStar) *ᵥ
          fun j : {j : Fin n // j ∈ activeVarSet βStar} ↦ dβ j.1 := by
      ext r; simp only [Matrix.mulVec, dotProduct, activeSubmatrix_apply]
      rw [Finset.sum_coe_sort (activeVarSet βStar) (fun j ↦ Mperp r j * dβ j)]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        simp [(hzero i (notMem_activeVarSet_iff.1 hi)).1]).symm
    rw [htot, hmul_act]
    linarith [hc_ineq (fun j : {j : Fin n // j ∈ activeVarSet βStar} ↦ dβ j.1)]
  obtain ⟨hFeasStar, hMinStar⟩ := isGlobalMin_of_isKKTSolution hKKT
  exact ⟨fun _ _ _ _ ↦ criticalCone_norm_relations_of_scs hlam hKKT hSCS, hSOSC, hFeasStar,
    fun β z s₁ s₂ hFeas ↦ ⟨hMinStar β z s₁ s₂ hFeas,
      fun hOpt ↦ unique_primal_of_holdsSOSC hKKT hSOSC hFeas hOpt⟩⟩

/-- Counterexample showing that full row rank (`Function.Surjective N_𝒜.mulVecLin`) of the active
submatrix $N_{\mathcal{A}}$, even on a unit-row submatrix of the $2 \times 2$ orthogonal real-DFT
matrix with `0 < lam` and strict complementarity, does not suffice for `HoldsSOSC`. -/
theorem fullRowRank_not_holdsSOSC_counterexample :
    ∃ (Mperp : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (lam : ℝ)
      (βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin 2 → ℝ),
      0 < lam ∧ Mperp * Mperpᵀ = 1 ∧
      IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star ∧
      HoldsSCS s₁Star s₂Star ν₁Star ν₂Star ∧
      Function.Surjective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin ∧
      ¬ HoldsSOSC Mperp b lam βStar zStar s₁Star s₂Star := by
  let r2 : ℝ := Real.sqrt 2
  let Mperp : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ r2⁻¹
  let b : Fin 1 → ℝ := fun _ ↦ 2; let lam : ℝ := r2⁻¹
  let βStar : Fin 2 → ℝ := fun _ ↦ r2⁻¹; let s₁Star : Fin 2 → ℝ := fun _ ↦ r2
  let s₂Star : Fin 2 → ℝ := 0; let y₁Star : Fin 2 → ℝ := 0
  let y₂Star : Fin 2 → ℝ := fun _ ↦ r2⁻¹
  have hr2_pos : 0 < r2 := Real.sqrt_pos.2 (by norm_num)
  have hr2_sq : r2 * r2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv_sq : r2⁻¹ * r2⁻¹ = (1 / 2 : ℝ) := by field_simp [hr2_pos.ne']; linarith
  have h2inv : r2⁻¹ + r2⁻¹ = r2 := by field_simp [hr2_pos.ne']; linarith
  have hlam : 0 < lam := inv_pos.2 hr2_pos
  have horth : Mperp * Mperpᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j
    change ∑ k : Fin 2, Mperp 0 k * Mperp 0 k = 1
    simp [Mperp, hinv_sq]
  have hKKT : IsKKTSolution Mperp b lam βStar βStar s₁Star s₂Star y₁Star y₂Star y₁Star y₂Star := by
    refine ⟨?_, by ext j; simp [lam, y₁Star, y₂Star], sub_self _, sub_self _,
      by ext j; simp [βStar, s₁Star, h2inv], by ext j; simp [βStar, s₂Star],
      fun _ ↦ hr2_pos.le, fun _ ↦ le_rfl, by simp [s₁Star, y₁Star, dotProduct],
      fun _ ↦ le_rfl, fun _ ↦ hlam.le, by simp [s₂Star, y₂Star, dotProduct]⟩
    ext j
    simp only [Mperp, b, βStar, y₁Star, y₂Star, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hinv_sq]
    change r2⁻¹ * (1 / 2 + 1 / 2 - 2) - 0 + r2⁻¹ = 0; ring
  have hSCS : HoldsSCS s₁Star s₂Star y₁Star y₂Star := fun _ ↦
    ⟨by simpa [s₁Star, y₁Star] using hr2_pos, by simpa [s₂Star, y₂Star] using hr2_pos⟩
  have hSurj : Function.Surjective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin := by
    intro w
    have h0mem : (0 : Fin 2) ∈ activeVarSet βStar := by simp [βStar, hr2_pos.ne']
    refine ⟨fun c ↦ if c.1 = 0 then r2 * w 0 else 0, ?_⟩
    ext i; fin_cases i
    change ∑ c : {j : Fin 2 // j ∈ activeVarSet βStar},
        r2⁻¹ * (if c.1 = 0 then r2 * w 0 else 0) = w 0
    rw [Finset.sum_eq_single ⟨0, h0mem⟩
      (fun c _ hc ↦ by have hc0 : c.1 ≠ 0 := fun h ↦ hc (Subtype.ext h); simp [hc0])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]; field_simp [hr2_pos.ne']
  have hNotSOSC : ¬ HoldsSOSC Mperp b lam βStar βStar s₁Star s₂Star := by
    intro hSOSC
    obtain ⟨α, hα, hα_ineq⟩ := hSOSC y₁Star y₂Star y₁Star y₂Star hKKT
    let dβ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    let ds₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -2
    have hCone : InCriticalCone Mperp b lam βStar βStar s₁Star s₂Star dβ dβ ds₁ 0 := by
      refine ⟨by ext i; fin_cases i <;> simp [dβ, ds₁] <;> ring,
        by ext i; fin_cases i <;> simp [dβ], fun j hj ↦ ?_, fun j hj _ ↦ ?_⟩
      · have hj_act := mem_activeIneqSet.1 hj.1
        cases j with
        | inl i => simp only [Sum.elim_inl, s₁Star] at hj_act; exact absurd hj_act hr2_pos.ne'
        | inr i => simp
      · rw [mem_activeIneqSet] at hj
        cases j with
        | inl i => simp only [Sum.elim_inl, s₁Star] at hj; exact absurd hj hr2_pos.ne'
        | inr i => simp
    have hineq := hα_ineq dβ dβ ds₁ 0 hCone
    have hrhs : (∑ r : Fin 1, ((Mperp *ᵥ dβ) r) ^ 2) = 0 := by
      simp [Mperp, dβ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hlhs : (∑ i : Fin 2, dβ i ^ 2 + ∑ i : Fin 2, dβ i ^ 2 +
        ∑ i : Fin 2, ds₁ i ^ 2 + ∑ i : Fin 2, (0 : Fin 2 → ℝ) i ^ 2) = 12 := by
      simp [dβ, ds₁]; norm_num
    rw [hrhs, hlhs] at hineq; linarith
  exact ⟨Mperp, b, lam, βStar, βStar, s₁Star, s₂Star, y₁Star, y₂Star, y₁Star, y₂Star,
    hlam, horth, hKKT, hSCS, hSurj, hNotSOSC⟩

end Papers.arxiv_2502_04217
