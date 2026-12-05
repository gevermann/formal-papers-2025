module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijeth Hebbar, Cédric Langbort,
   "Revisiting Regret Benchmarks in Online Non-Stochastic Control", arXiv:2504.16581,
   https://arxiv.org/abs/2504.16581. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16581.System

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Simulation System and Source Discrepancy Counterexamples

This module provides:

1. **Concrete non-symmetric simulation system and joint non-vacuity witness**: explicit
   $3 \times 3$ non-symmetric state transition matrix `simMatrixA`, $3 \times 2$ input matrix
   `simMatrixB`, `ℓ²` operator-norm contraction `simMatrixA_l2_opNorm_le`, strong stability
   `simMatrixA_isStrongStable`, bounded input/disturbance balls `simInputSet` and `simDistSet`,
   nonzero initial state `simInitState`, time-varying quadratic convex stage costs `simQuadCost`,
   exact BIBO bound evaluation `simBiboBound_eq`, and the joint non-vacuity theorem
   `section5_joint_nonvacuity_witness`.
2. **Algorithm 1 rollout and compiled-source discrepancy counterexamples**: recursive formalization
   of the online projected gradient target-tracking controller (`alg1Pair`, `alg1Target`,
   `alg1State`, `alg1Input`), the literal unconditioned strong-stability predicate
   `SatisfiesPrintedStrongStability`, and four concrete counterexamples on genuine
   `EuclideanSpace ℝ (Fin N)` and `Matrix (Fin N) (Fin N) ℝ` carriers:
   - `erratum_ass1_lemma1_counterexample`: failure of the benchmark equivalence bound when the
     condition-number bound `‖H‖ * ‖H⁻¹‖ ≤ κ` is omitted from strong stability;
   - `erratum_ass1_thm1_counterexample`: failure of the undisturbed steady-state regret bound on
     a $12$-state nilpotent shift-register system when `‖H‖ * ‖H⁻¹‖ ≤ κ` is omitted;
   - `erratum_lemma2_counterexample`: failure of the target-drift bound without the state-norm
     factor `D`;
   - `erratum_thm2_proof_counterexample`: failure of the intermediate nominal trajectory norm bound
     `‖x̄_t‖ < D` and intermediate nominal regret bound in the disturbed proof while the
     disturbed constant-input regret bound itself holds.

## Main declarations

- `Papers.arxiv_2504_16581.simMatrixA`, `Papers.arxiv_2504_16581.simMatrixA_def`,
  `Papers.arxiv_2504_16581.simMatrixB`, `Papers.arxiv_2504_16581.simMatrixB_def`,
  `Papers.arxiv_2504_16581.simMatrixA_l2_opNorm_le`,
  `Papers.arxiv_2504_16581.simMatrixA_isStrongStable`,
  `Papers.arxiv_2504_16581.simInputSet`, `Papers.arxiv_2504_16581.simInputSet_def`,
  `Papers.arxiv_2504_16581.simDistSet`, `Papers.arxiv_2504_16581.simDistSet_def`,
  `Papers.arxiv_2504_16581.simInitState`, `Papers.arxiv_2504_16581.simInitState_def`,
  `Papers.arxiv_2504_16581.simTarget`, `Papers.arxiv_2504_16581.simTarget_def`,
  `Papers.arxiv_2504_16581.simQuadCost`, `Papers.arxiv_2504_16581.simQuadCost_def`,
  `Papers.arxiv_2504_16581.simQuadCost_apply`,
  `Papers.arxiv_2504_16581.simBiboBound_eq`,
  `Papers.arxiv_2504_16581.section5_joint_nonvacuity_witness`.
- `Papers.arxiv_2504_16581.alg1Pair`, `Papers.arxiv_2504_16581.alg1Target`,
  `Papers.arxiv_2504_16581.alg1Target_def`, `Papers.arxiv_2504_16581.alg1Target_zero`,
  `Papers.arxiv_2504_16581.alg1Target_succ`, `Papers.arxiv_2504_16581.alg1State`,
  `Papers.arxiv_2504_16581.alg1State_def`, `Papers.arxiv_2504_16581.alg1State_zero`,
  `Papers.arxiv_2504_16581.alg1State_succ`, `Papers.arxiv_2504_16581.alg1Input`,
  `Papers.arxiv_2504_16581.alg1Input_def`,
  `Papers.arxiv_2504_16581.alg1State_eq_disturbedTraj`,
  `Papers.arxiv_2504_16581.alg1Target_mem`, `Papers.arxiv_2504_16581.alg1Input_mem`.
- `Papers.arxiv_2504_16581.SatisfiesPrintedStrongStability`,
  `Papers.arxiv_2504_16581.SatisfiesPrintedStrongStability_def`,
  `Papers.arxiv_2504_16581.erratum_ass1_lemma1_counterexample`,
  `Papers.arxiv_2504_16581.erratum_ass1_thm1_counterexample`,
  `Papers.arxiv_2504_16581.erratum_lemma2_counterexample`,
  `Papers.arxiv_2504_16581.erratum_thm2_proof_counterexample`.

## Source correspondence

Corresponds to `root.tex`:
- Section `\label{sec:simu}`: `simMatrixA`, `simMatrixB`, `simQuadCost`,
  `section5_joint_nonvacuity_witness`.
- Assumption `\label{ass:strong_stab}`: `SatisfiesPrintedStrongStability`.
- Algorithm `\label{alg:OLC}`: `alg1Target`, `alg1State`, `alg1Input`.

## Formalization Notes

- Assumption `\label{ass:strong_stab}` omits `‖H‖ * ‖H⁻¹‖ ≤ κ`, without which both
  `\label{lem:equiv-regret}` (`erratum_ass1_lemma1_counterexample`) and
  `\label{thm:undist_regret_bound}` (`erratum_ass1_thm1_counterexample`) fail.
- Lemma `\label{lem:diff-z}` omits the state-norm bound factor `D` on the right-hand side of
  `‖z^{t+τ} - z^t‖ ≤ η τ L D` (`erratum_lemma2_counterexample`).
- The proof of `\label{thm:regret_bd_disturbed}` in Appendix `\label{app:proofs}` asserts that
  the undisturbed nominal trajectory satisfies `‖x̄_t‖ < D` and obeys the undisturbed regret
  bound; both intermediate assertions can fail (`erratum_thm2_proof_counterexample`) while the
  theorem's disturbed constant-input regret bound still holds.
-/

@[expose] public section

open Filter
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2504_16581

/-! ### Shared Euclidean Operator, Convexity, and Gradient Helpers -/

section Helpers

private lemma norm_eq_of_sq_eq {H : Type*} [SeminormedAddCommGroup H] {x : H} {r : ℝ}
    (hr : 0 ≤ r) (hsq : ‖x‖ ^ 2 = r ^ 2) : ‖x‖ = r := by
  have hmul : (‖x‖ - r) * (‖x‖ + r) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · linarith
  · linarith [norm_nonneg x]

private lemma l2_opNorm_le_of_mulEuclidean_sq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin q), ‖mulEuclidean A x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2) :
    ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def A, ← mulEuclidean_def A]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
  rw [mul_pow]
  exact hquad x

private lemma convexOn_inner_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : H) : ConvexOn ℝ Set.univ (fun x : H ↦ ⟪v, x⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [inner_add_right, inner_smul_right, smul_eq_mul]
  linarith

private lemma hasGradientAt_inner_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v x : H) :
    HasGradientAt (fun y : H ↦ ⟪v, y⟫_ℝ) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfn : (fun y : H ↦ ⟪v, y⟫_ℝ) = (InnerProductSpace.toDual ℝ H v) := by
    ext y
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hfn]
  exact (InnerProductSpace.toDual ℝ H v).hasFDerivAt

private lemma linear_cost_props {N : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (v₀ : EuclideanSpace ℝ (Fin N)) (D L : ℝ)
    (hf_eq : ∀ t y, f t y = ⟪v₀, y⟫_ℝ) (hv₀ : ‖v₀‖ ≤ L * D) :
    (∀ t, ConvexOn ℝ Set.univ (f t)) ∧ (∀ t, Differentiable ℝ (f t)) ∧
      (∀ t y, gradient (f t) y = v₀) ∧
      (∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D) := by
  have hconv : ∀ t, ConvexOn ℝ Set.univ (f t) := fun t ↦ by
    have hfn : f t = fun y ↦ ⟪v₀, y⟫_ℝ := funext (hf_eq t)
    rw [hfn]
    exact convexOn_inner_const v₀
  have hgrad_at : ∀ t y, HasGradientAt (f t) v₀ y := fun t y ↦ by
    have hfn : f t = fun z ↦ ⟪v₀, z⟫_ℝ := funext (hf_eq t)
    rw [hfn]
    exact hasGradientAt_inner_const v₀ y
  have hdiff : ∀ t, Differentiable ℝ (f t) := fun t y ↦ (hgrad_at t y).differentiableAt
  have hgrad_eq : ∀ t y, gradient (f t) y = v₀ := fun t y ↦ (hgrad_at t y).gradient
  have hgrad : ∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D := fun t y _ ↦ by
    rw [hgrad_eq t y]
    exact hv₀
  exact ⟨hconv, hdiff, hgrad_eq, hgrad⟩

private lemma convexOn_norm_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : H) : ConvexOn ℝ Set.univ (fun x : H ↦ ‖x - c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hlin : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    have h1 : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
    calc (a • x + b • y) - c
        = (a • x + b • y) - (a • c + b • c) := by rw [h1]
      _ = (a • x - a • c) + (b • y - b • c) := by abel
      _ = a • (x - c) + b • (y - c) := by rw [← smul_sub, ← smul_sub]
  rw [hlin, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  have hsub : 0 ≤ a * b * ‖(x - c) - (y - c)‖ ^ 2 := by positivity
  rw [norm_sub_sq_real] at hsub
  have ha1 : a - a ^ 2 = a * b := by
    calc a - a ^ 2 = a * (1 - a) := by ring
      _ = a * b := by rw [show 1 - a = b by linarith]
  have hb1 : b - b ^ 2 = a * b := by
    calc b - b ^ 2 = b * (1 - b) := by ring
      _ = a * b := by rw [show 1 - b = a by linarith]; ring
  simp only [smul_eq_mul]
  nlinarith

private lemma hasGradientAt_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c x : H) :
    HasGradientAt (fun y : H ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • (x - c)) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hrew : (fun h : H ↦ ‖(x + h) - c‖ ^ 2 - ‖x - c‖ ^ 2 - ⟪(2 : ℝ) • (x - c), h⟫_ℝ) =
      fun h : H ↦ ‖h‖ ^ 2 := by
    ext h
    rw [show (x + h) - c = (x - c) + h by abel, norm_add_sq_real, real_inner_smul_left]
    ring
  rw [hrew, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma norm_finOne_const (c : ℝ) :
    ‖(WithLp.toLp 2 (fun _ ↦ c) : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  refine norm_eq_of_sq_eq (abs_nonneg c) ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [sq_abs]

private lemma finOne_Icc_bundle (a b : ℝ) (hab : a ≤ b) :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | u.ofLp 0 ∈ Set.Icc a b}
    U.Nonempty ∧ IsClosed U ∧ Convex ℝ U ∧ Bornology.IsBounded U := by
  intro U
  refine ⟨⟨WithLp.toLp 2 (fun _ ↦ a), by change a ∈ Set.Icc a b; exact ⟨le_rfl, hab⟩⟩,
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0),
    fun _ hu _ hv _ _ hc hd hcd ↦ convex_Icc a b hu hv hc hd hcd, ?_⟩
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1)))
    (r := max |a| |b|)).subset fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have habs : |u.ofLp 0| ≤ max |a| |b| :=
    abs_le.mpr ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, hu.1],
      by linarith [le_abs_self b, le_max_right |a| |b|, hu.2]⟩
  refine (sq_le_sq₀ (norm_nonneg u) (le_trans (abs_nonneg a) (le_max_left _ _))).mp ?_
  rw [hsq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma steadyStateSet_zero_one {M : ℕ} (U : Set (EuclideanSpace ℝ (Fin M))) :
    steadyStateSet (0 : Matrix (Fin M) (Fin M) ℝ) 1 U = U := by
  ext z
  rw [mem_steadyStateSet_iff]
  simp only [mulEuclidean_zero, mulEuclidean_one, zero_apply,
    ContinuousLinearMap.id_apply, zero_add]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hz ↦ ⟨z, hz, rfl⟩⟩

end Helpers

/-! ### Section 5 Concrete `3 × 3` System and Joint Non-Vacuity Instantiation -/

section SimulationSystem

/-- State transition matrix $A_{\mathrm{sim}}$ for the $3$-state simulation system. -/
noncomputable def simMatrixA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 3.6, 0.2 / 3.6, 0], ![0, 1 / 3.6, 0.2 / 3.6], ![0.2 / 3.6, 0, 1 / 3.6]]

/-- Definitional characterization of `simMatrixA`. -/
theorem simMatrixA_def :
    simMatrixA =
      Matrix.of ![![1 / 3.6, 0.2 / 3.6, 0], ![0, 1 / 3.6, 0.2 / 3.6], ![0.2 / 3.6, 0, 1 / 3.6]] :=
  rfl

/-- Input matrix $B_{\mathrm{sim}}$ for the $3$-state, $2$-input simulation system. -/
def simMatrixB : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![0, 0], ![1, 0]]

/-- Definitional characterization of `simMatrixB`. -/
theorem simMatrixB_def :
    simMatrixB = Matrix.of ![![0, 1], ![0, 0], ![1, 0]] := rfl

private lemma simMatrixA_entries :
    simMatrixA 0 0 = 5 / 18 ∧ simMatrixA 0 1 = 1 / 18 ∧ simMatrixA 0 2 = 0 ∧
    simMatrixA 1 0 = 0 ∧ simMatrixA 1 1 = 5 / 18 ∧ simMatrixA 1 2 = 1 / 18 ∧
    simMatrixA 2 0 = 1 / 18 ∧ simMatrixA 2 1 = 0 ∧ simMatrixA 2 2 = 5 / 18 := by
  simp only [simMatrixA_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Euclidean `ℓ²` operator-norm bound `‖simMatrixA‖ ≤ 1 / 3`. -/
theorem simMatrixA_l2_opNorm_le : ‖simMatrixA‖ ≤ 1 / 3 := by
  refine l2_opNorm_le_of_mulEuclidean_sq simMatrixA (by norm_num) fun v ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, ofLp_mulEuclidean, Matrix.mulVec_apply, dotProduct,
    Fin.sum_univ_three, Matrix.row_apply]
  rcases simMatrixA_entries with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  set x₀ : ℝ := v.ofLp 0
  set x₁ : ℝ := v.ofLp 1
  set x₂ : ℝ := v.ofLp 2
  have hsq : 0 ≤ (5 / 324 : ℝ) * ((x₀ - x₁) ^ 2 + (x₁ - x₂) ^ 2 + (x₂ - x₀) ^ 2) := by
    positivity
  linarith

/-- Strong stability of `simMatrixA` with parameters `κ = 1` and `γ = 2 / 3`. -/
theorem simMatrixA_isStrongStable : Matrix.IsStrongStable simMatrixA 1 (2 / 3) :=
  Matrix.isStrongStable_of_l2_opNorm_le le_rfl (by norm_num) (by norm_num)
    (simMatrixA_l2_opNorm_le.trans (by norm_num))

private lemma simMatrixB_l2_opNorm_eq : ‖simMatrixB‖ = (1 : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine l2_opNorm_le_of_mulEuclidean_sq simMatrixB zero_le_one fun u ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [simMatrixB_def, dotProduct, Fin.sum_univ_two]
    linarith
  · let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hu₀ : ‖u₀‖ = 1 := by
      refine norm_eq_of_sq_eq zero_le_one ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [u₀]
    have hBu₀ : ‖mulEuclidean simMatrixB u₀‖ = 1 := by
      refine norm_eq_of_sq_eq zero_le_one ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [simMatrixB_def, u₀]
    have hle := norm_mulEuclidean_le simMatrixB u₀
    rw [hBu₀, hu₀, mul_one] at hle
    exact hle

/-- Bounded convex closed input set `simInputSet = Metric.closedBall 0 1` in `ℝ²`. -/
noncomputable def simInputSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

/-- Definitional characterization of `simInputSet`. -/
theorem simInputSet_def :
    simInputSet = (Metric.closedBall 0 1 : Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- Bounded convex closed disturbance set `simDistSet = Metric.closedBall 0 (1 / 5)` in `ℝ³`. -/
noncomputable def simDistSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall 0 (1 / 5)

/-- Definitional characterization of `simDistSet`. -/
theorem simDistSet_def :
    simDistSet = (Metric.closedBall 0 (1 / 5) : Set (EuclideanSpace ℝ (Fin 3))) := rfl

/-- Nonzero initial state `simInitState = (1, 0, 0)` for the simulation system. -/
noncomputable def simInitState : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- Definitional characterization of `simInitState`. -/
theorem simInitState_def :
    simInitState = WithLp.toLp 2 ![(1 : ℝ), 0, 0] := rfl

/-- Time-varying target state sequence `simTarget` for the simulation quadratic cost family. -/
noncomputable def simTarget (t : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  if Even t then WithLp.toLp 2 ![1, 0, 0] else WithLp.toLp 2 ![0, 1, 0]

/-- Definitional characterization of `simTarget`. -/
theorem simTarget_def (t : ℕ) :
    simTarget t =
      if Even t then WithLp.toLp 2 ![(1 : ℝ), 0, 0] else WithLp.toLp 2 ![(0 : ℝ), 1, 0] :=
  rfl

/-- Time-varying quadratic convex stage cost `simQuadCost t x = ‖x - simTarget t‖ ^ 2`. -/
noncomputable def simQuadCost (t : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x - simTarget t‖ ^ 2

/-- Definitional characterization of `simQuadCost`. -/
theorem simQuadCost_def (t : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    simQuadCost t x = ‖x - simTarget t‖ ^ 2 := rfl

/-- Pointwise evaluation of `simQuadCost`. -/
@[simp, grind =]
theorem simQuadCost_apply (t : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    simQuadCost t x = ‖x - simTarget t‖ ^ 2 := rfl

private lemma norm_finThree_e0 :
    ‖(WithLp.toLp 2 ![(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  refine norm_eq_of_sq_eq zero_le_one ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  norm_num

private lemma norm_finThree_e1 :
    ‖(WithLp.toLp 2 ![(0 : ℝ), 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  refine norm_eq_of_sq_eq zero_le_one ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  norm_num

private lemma sSup_norm_closedBall_finSucc (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    sSup (norm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r) = r := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, Metric.mem_closedBall_self hr, norm_zero⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [dist_zero_right] using Metric.mem_closedBall.mp hx
  · let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 r
    have hx₀_norm : ‖x₀‖ = r := by
      simp [x₀, Real.norm_eq_abs, abs_of_nonneg hr]
    have hx₀_mem : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r := by
      rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm]
    have hbdd :
        BddAbove (norm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r) := by
      refine ⟨r, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      simpa [dist_zero_right] using Metric.mem_closedBall.mp hx
    calc r = ‖x₀‖ := hx₀_norm.symm
      _ ≤ sSup (norm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r) :=
          le_csSup hbdd ⟨x₀, hx₀_mem, rfl⟩

/-- Exact evaluation of `biboBound` on the Section 5 simulation system:
`biboBound 1 (2 / 3) simMatrixB simInitState simInputSet simDistSet = 14 / 5`. -/
theorem simBiboBound_eq :
    biboBound 1 (2 / 3) simMatrixB simInitState simInputSet simDistSet = 14 / 5 := by
  rw [biboBound_def, simInitState_def, norm_finThree_e0, simMatrixB_l2_opNorm_eq,
    simInputSet_def, simDistSet_def, sSup_norm_closedBall_finSucc 1 zero_le_one,
    sSup_norm_closedBall_finSucc 2 (by norm_num)]
  norm_num

/-- Joint non-vacuity witness on the concrete non-symmetric $3 \times 3$ simulation system:
strong stability, nonemptiness/closedness/convexity/compactness of `steadyStateSet`, uniform
BIBO trajectory bounds, global convexity and differentiability of `simQuadCost`, and the
`‖gradient (simQuadCost t) x‖ ≤ L * D` gradient bound all hold simultaneously. -/
theorem section5_joint_nonvacuity_witness :
    let κ : ℝ := 1
    let γ : ℝ := 2 / 3
    let D : ℝ := biboBound κ γ simMatrixB simInitState simInputSet simDistSet
    let L : ℝ := 4
    simMatrixA ≠ simMatrixAᵀ ∧
    simInitState ≠ 0 ∧
    Matrix.IsStrongStable simMatrixA κ γ ∧
    simInputSet.Nonempty ∧ IsClosed simInputSet ∧ Convex ℝ simInputSet ∧
      Bornology.IsBounded simInputSet ∧
    simDistSet.Nonempty ∧ IsClosed simDistSet ∧ Convex ℝ simDistSet ∧
      Bornology.IsBounded simDistSet ∧
    (steadyStateSet simMatrixA simMatrixB simInputSet).Nonempty ∧
    IsClosed (steadyStateSet simMatrixA simMatrixB simInputSet) ∧
    Convex ℝ (steadyStateSet simMatrixA simMatrixB simInputSet) ∧
    IsCompact (steadyStateSet simMatrixA simMatrixB simInputSet) ∧
    (∀ (u : ℕ → EuclideanSpace ℝ (Fin 2)) (w : ℕ → EuclideanSpace ℝ (Fin 3)),
      (∀ t, u t ∈ simInputSet) → (∀ t, w t ∈ simDistSet) →
      ∀ t, ‖disturbedTraj simMatrixA simMatrixB simInitState u w t‖ ≤ D) ∧
    (∀ t, ConvexOn ℝ Set.univ (simQuadCost t)) ∧
    (∀ t, Differentiable ℝ (simQuadCost t)) ∧
    (0 ≤ L ∧ ∀ t x, ‖x‖ ≤ D → ‖gradient (simQuadCost t) x‖ ≤ L * D) := by
  intro κ γ D L
  have hA_nonsym : simMatrixA ≠ simMatrixAᵀ := by
    intro h
    have h01 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) h
    rcases simMatrixA_entries with ⟨_, h01_val, _, h10_val, _⟩
    simp only [Matrix.transpose_apply] at h01
    linarith
  have hinit_nz : simInitState ≠ 0 := by
    intro h
    have hnorm : ‖simInitState‖ = 0 := by rw [h, norm_zero]
    rw [simInitState_def, norm_finThree_e0] at hnorm
    norm_num at hnorm
  have hU_ne : simInputSet.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hU_cl : IsClosed simInputSet := Metric.isClosed_closedBall
  have hU_cv : Convex ℝ simInputSet := convex_closedBall 0 1
  have hU_bd : Bornology.IsBounded simInputSet := Metric.isBounded_closedBall
  have hW_ne : simDistSet.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hW_cl : IsClosed simDistSet := Metric.isClosed_closedBall
  have hW_cv : Convex ℝ simDistSet := convex_closedBall 0 (1 / 5)
  have hW_bd : Bornology.IsBounded simDistSet := Metric.isBounded_closedBall
  have hA_unit : IsUnit (1 - simMatrixA) := simMatrixA_isStrongStable.isUnit_one_sub
  have hX_ne : (steadyStateSet simMatrixA simMatrixB simInputSet).Nonempty :=
    steadyStateSet_nonempty simMatrixB hA_unit hU_ne
  have hX_cl : IsClosed (steadyStateSet simMatrixA simMatrixB simInputSet) :=
    steadyStateSet_isClosed simMatrixB hA_unit hU_cl hU_bd
  have hX_cv : Convex ℝ (steadyStateSet simMatrixA simMatrixB simInputSet) :=
    steadyStateSet_convex simMatrixA simMatrixB hU_cv
  have hX_cp : IsCompact (steadyStateSet simMatrixA simMatrixB simInputSet) :=
    steadyStateSet_isCompact simMatrixB hA_unit hU_cl hU_bd
  have hbibo : ∀ (u : ℕ → EuclideanSpace ℝ (Fin 2)) (w : ℕ → EuclideanSpace ℝ (Fin 3)),
      (∀ t, u t ∈ simInputSet) → (∀ t, w t ∈ simDistSet) →
      ∀ t, ‖disturbedTraj simMatrixA simMatrixB simInitState u w t‖ ≤ D :=
    fun u w hu hw t ↦ norm_disturbedTraj_le_biboBound simMatrixB simInitState
      simMatrixA_isStrongStable hU_bd hW_bd hu hw t
  have hconv : ∀ t, ConvexOn ℝ Set.univ (simQuadCost t) := by
    intro t
    have hfn : simQuadCost t = fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - simTarget t‖ ^ 2 := by
      ext x
      rw [simQuadCost_apply]
    rw [hfn]
    exact convexOn_norm_sub_sq (simTarget t)
  have hgrad_at : ∀ t x, HasGradientAt (simQuadCost t) ((2 : ℝ) • (x - simTarget t)) x := by
    intro t x
    have hfn : simQuadCost t = fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - simTarget t‖ ^ 2 := by
      ext y
      rw [simQuadCost_apply]
    rw [hfn]
    exact hasGradientAt_norm_sub_sq (simTarget t) x
  have hdiff : ∀ t, Differentiable ℝ (simQuadCost t) :=
    fun t x ↦ (hgrad_at t x).differentiableAt
  have hD_eq : D = 14 / 5 := simBiboBound_eq
  have hgrad_bd : 0 ≤ L ∧ ∀ t x, ‖x‖ ≤ D → ‖gradient (simQuadCost t) x‖ ≤ L * D := by
    refine ⟨by norm_num, fun t x hx ↦ ?_⟩
    rw [(hgrad_at t x).gradient, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
    have htarget : ‖simTarget t‖ = 1 := by
      rw [simTarget_def]
      split_ifs
      · exact norm_finThree_e0
      · exact norm_finThree_e1
    have htri : ‖x - simTarget t‖ ≤ ‖x‖ + ‖simTarget t‖ := norm_sub_le x (simTarget t)
    dsimp [L]
    linarith
  exact ⟨hA_nonsym, hinit_nz, simMatrixA_isStrongStable, hU_ne, hU_cl, hU_cv, hU_bd,
    hW_ne, hW_cl, hW_cv, hW_bd, hX_ne, hX_cl, hX_cv, hX_cp, hbibo, hconv, hdiff, hgrad_bd⟩

end SimulationSystem

/-! ### Algorithm 1 Trajectory and Compiled-Source Discrepancy Counterexamples -/

section AlgorithmAndErrata

section Alg1

variable {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
  (U : Set (EuclideanSpace ℝ (Fin M))) (x₁ z₀ : EuclideanSpace ℝ (Fin N)) (η : ℝ)
  (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin N))

/-- Coupled target-state and system-state trajectory pair `(z t, x t)` generated by Algorithm 1
with step size `η`, initial state `x₁`, initial target `z₀`, cost sequence `f`, and disturbance
sequence `w`. -/
noncomputable def alg1Pair : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)
  | 0 => (z₀, x₁)
  | t + 1 =>
      let p := alg1Pair t
      (Optimization.metricProj (steadyStateSet A B U) (p.1 - η • gradient (f t) p.2),
        mulEuclidean A p.2 + mulEuclidean B (steadyStateInput A B U p.1) + w t)

/-- Target-state iterate sequence `z t` generated by Algorithm 1. -/
noncomputable def alg1Target (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (alg1Pair A B U x₁ z₀ η f w t).1

/-- Definitional characterization of `alg1Target`. -/
theorem alg1Target_def (t : ℕ) :
    alg1Target A B U x₁ z₀ η f w t = (alg1Pair A B U x₁ z₀ η f w t).1 := rfl

/-- System-state trajectory `x t` generated by Algorithm 1. -/
noncomputable def alg1State (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (alg1Pair A B U x₁ z₀ η f w t).2

/-- Definitional characterization of `alg1State`. -/
theorem alg1State_def (t : ℕ) :
    alg1State A B U x₁ z₀ η f w t = (alg1Pair A B U x₁ z₀ η f w t).2 := rfl

/-- Control input sequence `u t` selected by Algorithm 1 via `steadyStateInput`. -/
noncomputable def alg1Input (t : ℕ) : EuclideanSpace ℝ (Fin M) :=
  steadyStateInput A B U (alg1Target A B U x₁ z₀ η f w t)

/-- Definitional characterization of `alg1Input`. -/
theorem alg1Input_def (t : ℕ) :
    alg1Input A B U x₁ z₀ η f w t = steadyStateInput A B U (alg1Target A B U x₁ z₀ η f w t) :=
  rfl

/-- Initial target state `alg1Target ... 0 = z₀`. -/
@[simp, grind =]
theorem alg1Target_zero : alg1Target A B U x₁ z₀ η f w 0 = z₀ := rfl

/-- Initial system state `alg1State ... 0 = x₁`. -/
@[simp, grind =]
theorem alg1State_zero : alg1State A B U x₁ z₀ η f w 0 = x₁ := rfl

/-- Projected gradient update step for `alg1Target`. -/
@[simp, grind =]
theorem alg1Target_succ (t : ℕ) :
    alg1Target A B U x₁ z₀ η f w (t + 1) =
      Optimization.metricProj (steadyStateSet A B U)
        (alg1Target A B U x₁ z₀ η f w t - η • gradient (f t) (alg1State A B U x₁ z₀ η f w t)) :=
  rfl

/-- One-step state transition equation for `alg1State`. -/
@[simp, grind =]
theorem alg1State_succ (t : ℕ) :
    alg1State A B U x₁ z₀ η f w (t + 1) =
      mulEuclidean A (alg1State A B U x₁ z₀ η f w t) +
        mulEuclidean B (alg1Input A B U x₁ z₀ η f w t) + w t :=
  rfl

/-- Identification of `alg1State` with `disturbedTraj` driven by `alg1Input`. -/
theorem alg1State_eq_disturbedTraj (t : ℕ) :
    alg1State A B U x₁ z₀ η f w t =
      disturbedTraj A B x₁ (alg1Input A B U x₁ z₀ η f w) w t := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

end Alg1

/-- Feasibility invariance of Algorithm 1 target states in `steadyStateSet A B U`. -/
theorem alg1Target_mem {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (x₁ : EuclideanSpace ℝ (Fin N)) {z₀ : EuclideanSpace ℝ (Fin N)}
    (hz₀ : z₀ ∈ steadyStateSet A B U) (η : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    alg1Target A B U x₁ z₀ η f w t ∈ steadyStateSet A B U := by
  induction t with
  | zero => exact hz₀
  | succ t _ =>
    rw [alg1Target_succ]
    exact Optimization.metricProj_mem (steadyStateSet_nonempty B hA hU_ne)
      (steadyStateSet_isClosed B hA hU_closed hU_bdd) (steadyStateSet_convex A B hU_conv) _

/-- Feasibility invariance of Algorithm 1 control inputs in `U`. -/
theorem alg1Input_mem {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))}
    (hA : IsUnit (1 - A)) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (x₁ : EuclideanSpace ℝ (Fin N)) {z₀ : EuclideanSpace ℝ (Fin N)}
    (hz₀ : z₀ ∈ steadyStateSet A B U) (η : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    alg1Input A B U x₁ z₀ η f w t ∈ U :=
  steadyStateInput_mem (alg1Target_mem B hA hU_ne hU_closed hU_conv hU_bdd x₁ hz₀ η f w t)

/-- Literal printed condition of the strong-stability assumption in the source (which omits
`‖H‖ * ‖H⁻¹‖ ≤ κ`): `0 < κ`, `0 < γ ≤ 1`, `IsUnit H.det`, `A = H * J * H⁻¹`, and
`‖J‖ ≤ 1 - γ`. -/
def SatisfiesPrintedStrongStability {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (κ γ : ℝ) : Prop :=
  0 < κ ∧ 0 < γ ∧ γ ≤ 1 ∧
    ∃ H J : Matrix (Fin N) (Fin N) ℝ, IsUnit H.det ∧ A = H * J * H⁻¹ ∧ ‖J‖ ≤ 1 - γ

/-- Definitional characterization of `SatisfiesPrintedStrongStability`. -/
theorem SatisfiesPrintedStrongStability_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (κ γ : ℝ) :
    SatisfiesPrintedStrongStability A κ γ ↔
      0 < κ ∧ 0 < γ ∧ γ ≤ 1 ∧
        ∃ H J : Matrix (Fin N) (Fin N) ℝ, IsUnit H.det ∧ A = H * J * H⁻¹ ∧ ‖J‖ ≤ 1 - γ :=
  Iff.rfl

/-- Counterexample showing that omitting `‖H‖ * ‖H⁻¹‖ ≤ κ` from strong stability falsifies
the `2 * κ * L * D ^ 2 / γ` benchmark-equivalence bound (`1 / 2 < 1` on a $1$-state system). -/
theorem erratum_ass1_lemma1_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {u₀}
    let x₁ : EuclideanSpace ℝ (Fin 1) := 0
    let T : ℕ := 1
    let γ : ℝ := 1
    let κ : ℝ := 1 / 4
    let L : ℝ := 1
    let D : ℝ := 1
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x.ofLp 0
    let x₁_traj : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x₁
    SatisfiesPrintedStrongStability A κ γ ∧
    U.Nonempty ∧ IsClosed U ∧ Convex ℝ U ∧ Bornology.IsBounded U ∧
    (∀ u, (∀ t, u t ∈ U) → ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D) ∧
    (∀ t, ConvexOn ℝ Set.univ (f t)) ∧ (∀ t, Differentiable ℝ (f t)) ∧ 0 ≤ L ∧
      (∀ t x, ‖x‖ ≤ D → ‖gradient (f t) x‖ ≤ L * D) ∧
    2 * κ * L * D ^ 2 / γ <
      constantInputRegret A B U x₁ 0 f x₁_traj T - steadyStateRegret A B U f x₁_traj T := by
  intro A B u₀ U x₁ T γ κ L D f x₁_traj
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [u₀] using norm_finOne_const 1
  have hstab : SatisfiesPrintedStrongStability A κ γ := by
    refine ⟨by norm_num, by norm_num, by norm_num [γ], 1, 0, by simp, by simp [A], ?_⟩
    simp [γ]
  have hU_ne : U.Nonempty := Set.singleton_nonempty u₀
  have hU_cl : IsClosed U := isClosed_singleton
  have hU_cv : Convex ℝ U := convex_singleton u₀
  have hU_bd : Bornology.IsBounded U := Bornology.isBounded_singleton
  have hD : ∀ u, (∀ t, u t ∈ U) → ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D := by
    intro u hu t
    cases t with
    | zero => simp [x₁, D]
    | succ s =>
      have hus : u s = u₀ := Set.mem_singleton_iff.mp (hu s)
      rw [undisturbedTraj_succ, hus]
      simp [A, B, hu₀_norm, D]
  have hf_eq : ∀ t x, f t x = ⟪u₀, x⟫_ℝ := fun t x ↦ by
    simp [f, u₀, PiLp.inner_apply]
  rcases linear_cost_props u₀ D L hf_eq (by rw [hu₀_norm]; norm_num [L, D]) with
    ⟨hf_conv, hf_diff, _, hf_grad⟩
  have hX_eq : steadyStateSet A B U = {u₀} := steadyStateSet_zero_one U
  have hRx : steadyStateRegret A B U f x₁_traj T = -1 := by
    rw [steadyStateRegret_def, hX_eq]
    simp [T, f, x₁_traj, x₁, u₀]
  have hRu : constantInputRegret A B U x₁ 0 f x₁_traj T = 0 := by
    rw [constantInputRegret_def]
    simp [T, f, x₁_traj, x₁, U]
  have hgap :
      2 * κ * L * D ^ 2 / γ <
        constantInputRegret A B U x₁ 0 f x₁_traj T - steadyStateRegret A B U f x₁_traj T := by
    rw [hRx, hRu]
    norm_num [κ, L, D, γ]
  exact ⟨hstab, hU_ne, hU_cl, hU_cv, hU_bd, hD, hf_conv, hf_diff, zero_le_one, hf_grad, hgap⟩

private noncomputable def erratumA : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 2 else 0

private noncomputable def erratumB : Matrix (Fin 12) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 11 then 1 else 0

private noncomputable def erratumH : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.diagonal fun i ↦ (8 : ℝ) ^ (11 - (i : ℕ))

private noncomputable def erratumJ : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 / 4 else 0

private lemma erratumH_det_isUnit : IsUnit erratumH.det := by
  rw [erratumH, Matrix.det_diagonal]
  exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by norm_num))

private lemma erratumH_inv :
    erratumH⁻¹ = Matrix.diagonal fun i : Fin 12 ↦ (1 / 8 : ℝ) ^ (11 - (i : ℕ)) := by
  apply Matrix.inv_eq_right_inv
  rw [erratumH, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i : Fin 12 ↦ (8 : ℝ) ^ (11 - (i : ℕ)) * (1 / 8 : ℝ) ^ (11 - (i : ℕ))) =
      fun _ ↦ 1 := by
    ext i
    rw [← mul_pow]
    norm_num
  rw [hdiag, Matrix.diagonal_one]

private lemma erratumA_eq_conj : erratumA = erratumH * erratumJ * erratumH⁻¹ := by
  rw [erratumH_inv]
  ext i j
  rw [erratumH, Matrix.mul_diagonal, Matrix.diagonal_mul, erratumA, erratumJ,
    Matrix.of_apply, Matrix.of_apply]
  split_ifs with hij
  · have hi : 11 - (i : ℕ) = (11 - (j : ℕ)) + 1 := by omega
    refine Eq.symm ?_
    calc (8 : ℝ) ^ (11 - (i : ℕ)) * (1 / 4) * (1 / 8 : ℝ) ^ (11 - (j : ℕ))
        = (8 : ℝ) ^ ((11 - (j : ℕ)) + 1) * (1 / 4) * (1 / 8 : ℝ) ^ (11 - (j : ℕ)) := by rw [hi]
      _ = 2 * ((8 : ℝ) * (1 / 8)) ^ (11 - (j : ℕ)) := by rw [pow_succ, mul_pow]; ring
      _ = 2 := by norm_num
  · simp

private lemma erratumA_isUnit_one_sub : IsUnit (1 - erratumA) := by
  have hpow : ∀ (k : ℕ) (i j : Fin 12), (erratumA ^ k) i j ≠ 0 → (i : ℕ) + k ≤ (j : ℕ) := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      simp only [pow_zero, Matrix.one_apply] at hij
      split_ifs at hij with heq
      · simp [heq]
      · exact absurd rfl hij
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      rcases mul_ne_zero_iff.mp hm with ⟨hm1, hm2⟩
      have h1 := ih i m hm1
      simp only [erratumA, Matrix.of_apply] at hm2
      split_ifs at hm2 with hmj
      · omega
      · exact absurd rfl hm2
  have hA12 : erratumA ^ 12 = 0 := by
    ext i j
    by_contra hij
    have hle := hpow 12 i j hij
    omega
  have hsum : Summable (fun k : ℕ ↦ erratumA ^ k) :=
    summable_of_ne_finset_zero (s := Finset.range 12) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, hA12, zero_mul]
  exact ⟨⟨1 - erratumA, ∑' k : ℕ, erratumA ^ k,
    hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩, rfl⟩

private lemma mulEuclidean_shift_apply {N : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (mulEuclidean (Matrix.of fun a b : Fin N ↦ if (a : ℕ) + 1 = (b : ℕ) then c else 0) v).ofLp i =
      if h : (i : ℕ) + 1 < N then c * v.ofLp ⟨(i : ℕ) + 1, h⟩ else 0 := by
  rw [ofLp_mulEuclidean, Matrix.mulVec_apply]
  split_ifs with hi
  · let j₀ : Fin N := ⟨(i : ℕ) + 1, hi⟩
    refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun hmem ↦ ?_)).trans ?_
    · have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
      simp [Matrix.of_apply, hne]
    · exact absurd (Finset.mem_univ j₀) hmem
    · simp [Matrix.of_apply, j₀]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun heq ↦ hi (heq ▸ j.isLt)
    simp [Matrix.of_apply, hne]

private lemma erratumJ_l2_opNorm_le : ‖erratumJ‖ ≤ 1 - (3 / 4 : ℝ) := by
  rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]
  refine l2_opNorm_le_of_mulEuclidean_sq erratumJ (by norm_num) fun v ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ i : Fin 12,
      ‖(mulEuclidean erratumJ v).ofLp i‖ ^ 2 =
        if h : (i : ℕ) + 1 < 12 then (1 / 16 : ℝ) * v.ofLp ⟨(i : ℕ) + 1, h⟩ ^ 2 else 0 := by
    intro i
    have hmul : (mulEuclidean erratumJ v).ofLp i =
        if h : (i : ℕ) + 1 < 12 then (1 / 4 : ℝ) * v.ofLp ⟨(i : ℕ) + 1, h⟩ else 0 :=
      mulEuclidean_shift_apply (1 / 4) v i
    rw [hmul]
    split_ifs
    · rw [Real.norm_eq_abs, sq_abs]
      ring
    · simp
  have hv_sq : ∀ j : Fin 12, ‖v.ofLp j‖ ^ 2 = v.ofLp j ^ 2 := fun j ↦ by
    rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hcoord, hv_sq]
  conv_lhs => rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [Fin.sum_univ_succ]
  have hlast : ¬ ((Fin.last 11 : Fin 12) : ℕ) + 1 < 12 := by decide
  rw [dite_eq_right hlast, add_zero]
  have hcast : ∀ k : Fin 11,
      (if h : ((k.castSucc : Fin 12) : ℕ) + 1 < 12 then
          (1 / 16 : ℝ) * v.ofLp ⟨((k.castSucc : Fin 12) : ℕ) + 1, h⟩ ^ 2 else 0) =
        (1 / 16 : ℝ) * v.ofLp k.succ ^ 2 := fun k ↦ by
    have hk : ((k.castSucc : Fin 12) : ℕ) + 1 < 12 := by
      simp only [Fin.val_castSucc]
      omega
    rw [dite_eq_left hk]
    congr 2
  simp_rw [hcast, ← Finset.mul_sum]
  have hv0 : 0 ≤ v.ofLp 0 ^ 2 := sq_nonneg _
  linarith

private lemma undisturbedTraj_erratum_coord (u : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ)
    (i : Fin 12) :
    (undisturbedTraj erratumA erratumB 0 u t).ofLp i =
      if 11 - (i : ℕ) < t then
        (2 : ℝ) ^ (11 - (i : ℕ)) * (u (t - 1 - (11 - (i : ℕ)))).ofLp 0
      else 0 := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [undisturbedTraj_succ, WithLp.ofLp_add, Pi.add_apply]
    have hA : (mulEuclidean erratumA (undisturbedTraj erratumA erratumB 0 u t)).ofLp i =
        if h : (i : ℕ) + 1 < 12 then
          (2 : ℝ) * (undisturbedTraj erratumA erratumB 0 u t).ofLp ⟨(i : ℕ) + 1, h⟩
        else 0 :=
      mulEuclidean_shift_apply 2 (undisturbedTraj erratumA erratumB 0 u t) i
    have hB : (mulEuclidean erratumB (u t)).ofLp i =
        if (i : ℕ) = 11 then (u t).ofLp 0 else 0 := by
      rw [ofLp_mulEuclidean, Matrix.mulVec_apply]
      simp only [dotProduct, Matrix.row_apply, erratumB, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      split_ifs <;> simp
    rw [hA, hB]
    by_cases hi11 : (i : ℕ) = 11
    · have hnot : ¬ (i : ℕ) + 1 < 12 := by omega
      have hlt : 11 - (i : ℕ) < t + 1 := by omega
      have hsub : t + 1 - 1 - (11 - (i : ℕ)) = t := by omega
      have hpow : 11 - (i : ℕ) = 0 := by omega
      rw [dite_eq_right hnot, ite_eq_left hi11, ite_eq_left hlt, hsub, hpow]
      simp
    · have hi_lt : (i : ℕ) + 1 < 12 := by omega
      rw [dite_eq_left hi_lt, ite_eq_right hi11, add_zero, ih ⟨(i : ℕ) + 1, hi_lt⟩]
      by_cases hlt : 11 - (i : ℕ) < t + 1
      · have hlt' : 11 - ((⟨(i : ℕ) + 1, hi_lt⟩ : Fin 12) : ℕ) < t := by
          simp only
          omega
        rw [ite_eq_left hlt', ite_eq_left hlt]
        have hexp : 11 - (i : ℕ) = (11 - ((⟨(i : ℕ) + 1, hi_lt⟩ : Fin 12) : ℕ)) + 1 := by
          simp only
          omega
        have hidx : t - 1 - (11 - ((⟨(i : ℕ) + 1, hi_lt⟩ : Fin 12) : ℕ)) =
            t + 1 - 1 - (11 - (i : ℕ)) := by
          simp only
          omega
        rw [hidx, hexp, pow_succ']
        ring
      · have hlt' : ¬ 11 - ((⟨(i : ℕ) + 1, hi_lt⟩ : Fin 12) : ℕ) < t := by
          simp only
          omega
        rw [ite_eq_right hlt', ite_eq_right hlt, mul_zero]

private lemma sum_four_pow_fin12 :
    ∑ i : Fin 12, (4 : ℝ) ^ (11 - (i : ℕ)) = (4 ^ 12 - 1 : ℝ) / 3 := by
  have hnat : ∑ i : Fin 12, 4 ^ (11 - (i : ℕ)) = 5592405 := by decide
  have hreal : ∑ i : Fin 12, (4 : ℝ) ^ (11 - (i : ℕ)) = 5592405 := by exact_mod_cast hnat
  rw [hreal]
  norm_num

/-- Counterexample showing that omitting `‖H‖ * ‖H⁻¹‖ ≤ κ` from strong stability falsifies
the undisturbed steady-state regret bound (`24576 > 22136.4 > RHS` on a $12$-state system). -/
theorem erratum_ass1_thm1_counterexample :
    let A : Matrix (Fin 12) (Fin 12) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 2 else 0
    let B : Matrix (Fin 12) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if (i : ℕ) = 11 then 1 else 0
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | u.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
    let x₁ : EuclideanSpace ℝ (Fin 12) := 0
    let z₀ : EuclideanSpace ℝ (Fin 12) := 0
    let T : ℕ := 12
    let γ : ℝ := 3 / 4
    let κ : ℝ := 1 / 100
    let D : ℝ := Real.sqrt ((4 ^ 12 - 1 : ℝ) / 3)
    let L : ℝ := 1 / D
    let f : ℕ → EuclideanSpace ℝ (Fin 12) → ℝ := fun _ x ↦ -(x.ofLp ⟨0, by decide⟩)
    let η : ℝ := 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))
    let x := alg1State A B U x₁ z₀ η f 0
    SatisfiesPrintedStrongStability A κ γ ∧
    U.Nonempty ∧ IsClosed U ∧ Convex ℝ U ∧ Bornology.IsBounded U ∧
      z₀ ∈ steadyStateSet A B U ∧
    (∀ u, (∀ t, u t ∈ U) → ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D) ∧
    (∀ t, ConvexOn ℝ Set.univ (f t)) ∧ (∀ t, Differentiable ℝ (f t)) ∧ 0 ≤ L ∧
      (∀ t x, ‖x‖ ≤ D → ‖gradient (f t) x‖ ≤ L * D) ∧
    (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) <
      steadyStateRegret A B U f x T := by
  intro A B U x₁ z₀ T γ κ D L f η x
  have hA_eq : A = erratumA := rfl
  have hB_eq : B = erratumB := rfl
  have hstab : SatisfiesPrintedStrongStability A κ γ :=
    ⟨by norm_num [κ], by norm_num [γ], by norm_num [γ], erratumH, erratumJ,
      erratumH_det_isUnit, erratumA_eq_conj, erratumJ_l2_opNorm_le⟩
  rcases finOne_Icc_bundle 0 1 (by norm_num) with ⟨hU_ne, hU_cl, hU_cv, hU_bd⟩
  have hz₀ : z₀ ∈ steadyStateSet A B U :=
    (mem_steadyStateSet_iff A B U z₀).mpr
      ⟨0, by change (0 : ℝ) ∈ Set.Icc 0 1; norm_num, by simp [z₀]⟩
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by norm_num)
  have hD_sq : D ^ 2 = (4 ^ 12 - 1 : ℝ) / 3 := Real.sq_sqrt (by norm_num)
  have hD : ∀ u, (∀ t, u t ∈ U) → ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D := by
    intro u hu t
    refine (sq_le_sq₀ (norm_nonneg _) hD_pos.le).mp ?_
    rw [hD_sq, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin 12,
        ‖(undisturbedTraj A B x₁ u t).ofLp i‖ ^ 2 ≤ (4 : ℝ) ^ (11 - (i : ℕ)) := by
      intro i
      rw [show x₁ = 0 by rfl, hA_eq, hB_eq, undisturbedTraj_erratum_coord]
      split_ifs with hlt
      · have hus := hu (t - 1 - (11 - (i : ℕ)))
        have habs : |(u (t - 1 - (11 - (i : ℕ)))).ofLp 0| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hus.1], hus.2⟩
        rw [Real.norm_eq_abs, sq_abs, mul_pow]
        have hpow4 : ((2 : ℝ) ^ (11 - (i : ℕ))) ^ 2 = (4 : ℝ) ^ (11 - (i : ℕ)) := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        have hu_sq : (u (t - 1 - (11 - (i : ℕ)))).ofLp 0 ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc ((2 : ℝ) ^ (11 - (i : ℕ))) ^ 2 * (u (t - 1 - (11 - (i : ℕ)))).ofLp 0 ^ 2
            = (4 : ℝ) ^ (11 - (i : ℕ)) * (u (t - 1 - (11 - (i : ℕ)))).ofLp 0 ^ 2 := by
              rw [hpow4]
          _ ≤ (4 : ℝ) ^ (11 - (i : ℕ)) * 1 :=
              mul_le_mul_of_nonneg_left hu_sq (by positivity)
          _ = (4 : ℝ) ^ (11 - (i : ℕ)) := mul_one _
      · simp
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq sum_four_pow_fin12
  let v₀ : EuclideanSpace ℝ (Fin 12) := EuclideanSpace.single ⟨0, by decide⟩ (-1 : ℝ)
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  have hf_eq : ∀ t y, f t y = ⟪v₀, y⟫_ℝ := fun t y ↦ by
    simp [f, v₀, PiLp.inner_apply]
  have hLD : L * D = 1 := by
    dsimp [L]
    field_simp [hD_pos.ne']
  rcases linear_cost_props v₀ D L hf_eq (by rw [hv₀_norm, hLD]) with
    ⟨hf_conv, hf_diff, _, hf_grad⟩
  have hL_nonneg : 0 ≤ L := by positivity
  have hx_zero : ∀ t < T, (x t).ofLp ⟨0, by decide⟩ = 0 := by
    intro t ht
    have hx_eq : x t = undisturbedTraj erratumA erratumB 0 (alg1Input A B U x₁ z₀ η f 0) t :=
      alg1State_eq_disturbedTraj A B U x₁ z₀ η f 0 t
    rw [hx_eq, undisturbedTraj_erratum_coord]
    have hnot : ¬ 11 - ((⟨0, by decide⟩ : Fin 12) : ℕ) < t := by
      simp only
      omega
    rw [ite_eq_right hnot]
  have hx_sum : ∑ t ∈ Finset.range T, f t (x t) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hxt := hx_zero t (Finset.mem_range.mp ht)
    dsimp only [f]
    rw [hxt, neg_zero]
  let uStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let zStar : EuclideanSpace ℝ (Fin 12) :=
    WithLp.toLp 2 (fun i : Fin 12 ↦ (2 : ℝ) ^ (11 - (i : ℕ)))
  have huStar : uStar ∈ U := by change (1 : ℝ) ∈ Set.Icc 0 1; norm_num
  have hzStar : zStar ∈ steadyStateSet A B U := by
    refine (mem_steadyStateSet_iff A B U zStar).mpr ⟨uStar, huStar, ?_⟩
    ext i
    rw [WithLp.ofLp_add, Pi.add_apply]
    have hAi : (mulEuclidean A zStar).ofLp i =
        if h : (i : ℕ) + 1 < 12 then (2 : ℝ) * zStar.ofLp ⟨(i : ℕ) + 1, h⟩ else 0 :=
      mulEuclidean_shift_apply 2 zStar i
    have hBi : (mulEuclidean B uStar).ofLp i = if (i : ℕ) = 11 then 1 else 0 := by
      rw [ofLp_mulEuclidean, Matrix.mulVec_apply]
      simp only [dotProduct, B, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, uStar, mul_one]
      rfl
    rw [hAi, hBi]
    by_cases hi11 : (i : ℕ) = 11
    · have hnot : ¬ (i : ℕ) + 1 < 12 := by omega
      rw [dite_eq_right hnot, ite_eq_left hi11, zero_add]
      simp [zStar, hi11]
    · have hi_lt : (i : ℕ) + 1 < 12 := by omega
      rw [dite_eq_left hi_lt, ite_eq_right hi11, add_zero]
      simp only [zStar]
      have hexp : 11 - (i : ℕ) = (11 - ((i : ℕ) + 1)) + 1 := by omega
      rw [hexp, pow_succ']
  have hzStar_sum : ∑ t ∈ Finset.range T, f t zStar = -24576 := by
    simp only [T, f, zStar]
    norm_num
  have hreg_ge : (24576 : ℝ) ≤ steadyStateRegret A B U f x T := by
    have hle := le_steadyStateRegret erratumA_isUnit_one_sub hU_cl hU_bd
      (fun t ↦ (hf_diff t).continuous) x T hzStar
    rw [hx_sum, hzStar_sum] at hle
    have hreg_eq : steadyStateRegret erratumA B U f x T = steadyStateRegret A B U f x T := rfl
    linarith
  have hD_le : D ≤ 2365 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt_le : Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) ≤ 7 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [T, κ]⟩
  have hLD2 : L * D ^ 2 = D := by
    dsimp [L]
    field_simp [hD_pos.ne']
  have hrhs_lt : (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) < 24576 := by
    rw [mul_assoc 2 L (D ^ 2), hLD2]
    have h1 : (2 * D / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) ≤
        (2 * (2365 : ℝ) / γ) * (7 / 2 + κ) :=
      mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by norm_num [γ]))
        (add_le_add hsqrt_le le_rfl) (by positivity) (by positivity)
    have h2 : (2 * (2365 : ℝ) / γ) * (7 / 2 + κ) < 24576 := by norm_num [γ, κ]
    exact lt_of_le_of_lt h1 h2
  exact ⟨hstab, hU_ne, hU_cl, hU_cv, hU_bd, hz₀, hD, hf_conv, hf_diff, hL_nonneg, hf_grad,
    lt_of_lt_of_le hrhs_lt hreg_ge⟩

/-- Counterexample showing that the target-drift bound fails without the state-norm factor `D`:
for `z₁ = metricProj (steadyStateSet A B U) (z₀ - η • gradient (f 0) x₁)`, `1 / 2 < ‖z₁ - z₀‖`
(`1 / 2 < 1`), whereas the corrected bound `‖z₁ - z₀‖ ≤ η * 1 * L * D = 1` holds. -/
theorem erratum_lemma2_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | u.ofLp 0 ∈ Set.Icc (-2 : ℝ) 2}
    let x₁ : EuclideanSpace ℝ (Fin 1) := 0
    let D : ℝ := 2
    let L : ℝ := 1
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ -2 * (x.ofLp 0)
    let z₀ : EuclideanSpace ℝ (Fin 1) := 0
    let η : ℝ := 1 / 2
    let z₁ : EuclideanSpace ℝ (Fin 1) :=
      Optimization.metricProj (steadyStateSet A B U) (z₀ - η • gradient (f 0) x₁)
    Matrix.IsStrongStable A 1 1 ∧
    U.Nonempty ∧ IsClosed U ∧ Convex ℝ U ∧ Bornology.IsBounded U ∧
      z₀ ∈ steadyStateSet A B U ∧
    (∀ u, (∀ t, u t ∈ U) → ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D) ∧
    (∀ t, ConvexOn ℝ Set.univ (f t)) ∧ (∀ t, Differentiable ℝ (f t)) ∧ 0 ≤ L ∧
      (∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D) ∧
    η * ((1 : ℕ) : ℝ) * L < ‖z₁ - z₀‖ ∧
    ‖z₁ - z₀‖ ≤ η * ((1 : ℕ) : ℝ) * L * D := by
  intro A B U x₁ D L f z₀ η z₁
  have hstab : Matrix.IsStrongStable A 1 1 :=
    Matrix.isStrongStable_of_l2_opNorm_le le_rfl zero_lt_one le_rfl (by simp [A])
  rcases finOne_Icc_bundle (-2) 2 (by norm_num) with ⟨hU_ne, hU_cl, hU_cv, hU_bd⟩
  have hX_eq : steadyStateSet A B U = U := steadyStateSet_zero_one U
  have hz₀ : z₀ ∈ steadyStateSet A B U := by
    rw [hX_eq]
    change (0 : ℝ) ∈ Set.Icc (-2) 2
    norm_num
  have hD : ∀ u, (∀ t, u t ∈ U) → ∀ t, ‖undisturbedTraj A B x₁ u t‖ ≤ D := by
    intro u hu t
    cases t with
    | zero => simp [x₁, D]
    | succ s =>
      rw [undisturbedTraj_succ]
      simp only [A, B, mulEuclidean_zero, mulEuclidean_one, zero_apply,
        ContinuousLinearMap.id_apply, zero_add]
      have hus := hu s
      have hsq : ‖u s‖ ^ 2 = (u s).ofLp 0 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp
      have habs : |(u s).ofLp 0| ≤ D :=
        abs_le.mpr ⟨by linarith [hus.1], by linarith [hus.2]⟩
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num [D])).mp ?_
      rw [hsq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-2 : ℝ))
  have hv₀_norm : ‖v₀‖ = 2 := by simpa [v₀] using norm_finOne_const (-2)
  have hf_eq : ∀ t y, f t y = ⟪v₀, y⟫_ℝ := fun t y ↦ by
    simp [f, v₀, PiLp.inner_apply]
    ring
  rcases linear_cost_props v₀ D L hf_eq (by rw [hv₀_norm]; norm_num [L, D]) with
    ⟨hf_conv, hf_diff, hf_grad_eq, hf_grad⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by simpa [e₀] using norm_finOne_const 1
  have hstep : z₀ - η • gradient (f 0) x₁ = e₀ := by
    rw [hf_grad_eq 0 x₁]
    ext i
    norm_num [z₀, η, v₀, e₀]
  have he₀_mem : e₀ ∈ steadyStateSet A B U := by
    rw [hX_eq]
    change (1 : ℝ) ∈ Set.Icc (-2) 2
    norm_num
  have hz₁_eq : z₁ = e₀ := by
    dsimp [z₁]
    rw [hstep, Optimization.metricProj_eq_self he₀_mem]
  have hnorm_diff : ‖z₁ - z₀‖ = 1 := by
    rw [hz₁_eq]
    simp [z₀, he₀_norm]
  have hlt : η * ((1 : ℕ) : ℝ) * L < ‖z₁ - z₀‖ := by
    rw [hnorm_diff]
    norm_num [η, L]
  have hle : ‖z₁ - z₀‖ ≤ η * ((1 : ℕ) : ℝ) * L * D := by
    rw [hnorm_diff]
    norm_num [η, L, D]
  exact ⟨hstab, hU_ne, hU_cl, hU_cv, hU_bd, hz₀, hD, hf_conv, hf_diff, zero_le_one, hf_grad,
    hlt, hle⟩

/-- Counterexample showing that in the disturbed control setting, the intermediate nominal state
norm bound `‖x̄_t‖ < D` (`1 < 99`) and the intermediate nominal regret bound (`2 * (√5 + 1) < 101`)
claimed in the proof can fail, while the disturbed constant-input regret bound itself holds. -/
theorem erratum_thm2_proof_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | u.ofLp 0 ∈ Set.Icc (99 : ℝ) 101}
    let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-100 : ℝ))
    let W : Set (EuclideanSpace ℝ (Fin 1)) := {w₀}
    let w : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ w₀
    let x₁ : EuclideanSpace ℝ (Fin 1) := 0
    let T : ℕ := 1
    let D : ℝ := 1
    let L : ℝ := 1
    let γ : ℝ := 1
    let κ : ℝ := 1
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ -(x.ofLp 0)
    let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (99 : ℝ))
    let η : ℝ := 2 * γ / (L * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))
    let x := alg1State A B U x₁ z₀ η f w
    let u₀ : EuclideanSpace ℝ (Fin 1) := z₀
    let xBar := undisturbedTraj A B x₁ (fun _ ↦ u₀)
    Matrix.IsStrongStable A κ γ ∧
    U.Nonempty ∧ IsClosed U ∧ Convex ℝ U ∧ Bornology.IsBounded U ∧
    W.Nonempty ∧ IsClosed W ∧ Convex ℝ W ∧ Bornology.IsBounded W ∧
    z₀ ∈ steadyStateSet A B U ∧
    (∀ (u : ℕ → EuclideanSpace ℝ (Fin 1)) (w' : ℕ → EuclideanSpace ℝ (Fin 1)),
      (∀ t, u t ∈ U) → (∀ t, w' t ∈ W) → ∀ t, ‖disturbedTraj A B x₁ u w' t‖ ≤ D) ∧
    (∀ t, ConvexOn ℝ Set.univ (f t)) ∧ (∀ t, Differentiable ℝ (f t)) ∧ 0 ≤ L ∧
      (∀ t y, ‖y‖ ≤ D → ‖gradient (f t) y‖ ≤ L * D) ∧
    D < ‖xBar 1‖ ∧
    (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) <
      steadyStateRegret A B U (nominalCost f (disturbanceTraj A w)) xBar T ∧
    constantInputRegret A B U x₁ w f x T ≤
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + 2 * κ) := by
  intro A B U w₀ W w x₁ T D L γ κ f z₀ η x u₀ xBar
  have hstab : Matrix.IsStrongStable A κ γ :=
    Matrix.isStrongStable_of_l2_opNorm_le le_rfl (by norm_num [γ]) (by norm_num [γ])
      (by simp [A, γ])
  rcases finOne_Icc_bundle 99 101 (by norm_num) with ⟨hU_ne, hU_cl, hU_cv, hU_bd⟩
  have hW_ne : W.Nonempty := Set.singleton_nonempty w₀
  have hW_cl : IsClosed W := isClosed_singleton
  have hW_cv : Convex ℝ W := convex_singleton w₀
  have hW_bd : Bornology.IsBounded W := Bornology.isBounded_singleton
  have hX_eq : steadyStateSet A B U = U := steadyStateSet_zero_one U
  have hz₀ : z₀ ∈ steadyStateSet A B U := by
    rw [hX_eq]
    change (99 : ℝ) ∈ Set.Icc 99 101
    norm_num
  have hD : ∀ (u : ℕ → EuclideanSpace ℝ (Fin 1)) (w' : ℕ → EuclideanSpace ℝ (Fin 1)),
      (∀ t, u t ∈ U) → (∀ t, w' t ∈ W) → ∀ t, ‖disturbedTraj A B x₁ u w' t‖ ≤ D := by
    intro u w' hu hw' t
    cases t with
    | zero => simp [x₁, D]
    | succ s =>
      have hw's : w' s = w₀ := Set.mem_singleton_iff.mp (hw' s)
      rw [disturbedTraj_succ, hw's]
      simp only [A, B, mulEuclidean_zero, mulEuclidean_one, zero_apply,
        ContinuousLinearMap.id_apply, zero_add]
      have hus := hu s
      have hsq : ‖u s + w₀‖ ^ 2 = ((u s).ofLp 0 + (-100 : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [w₀]
      have habs : |(u s).ofLp 0 + (-100 : ℝ)| ≤ D :=
        abs_le.mpr ⟨by linarith [hus.1], by linarith [hus.2]⟩
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num [D])).mp ?_
      rw [hsq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [v₀] using norm_finOne_const (-1)
  have hf_eq : ∀ t y, f t y = ⟪v₀, y⟫_ℝ := fun t y ↦ by
    simp [f, v₀, PiLp.inner_apply]
  rcases linear_cost_props v₀ D L hf_eq (by rw [hv₀_norm]; norm_num [L, D]) with
    ⟨hf_conv, hf_diff, _, hf_grad⟩
  have hxBar_norm : ‖xBar 1‖ = 99 := by
    have hxBar1 : xBar 1 = u₀ := by
      dsimp [xBar]
      rw [undisturbedTraj_succ]
      simp [A, B]
    rw [hxBar1]
    simpa [u₀, z₀] using norm_finOne_const 99
  have hD_lt : D < ‖xBar 1‖ := by
    rw [hxBar_norm]
    norm_num [D]
  have h1A : IsUnit (1 - A) := hstab.isUnit_one_sub
  have hg_diff : ∀ t, Differentiable ℝ (nominalCost f (disturbanceTraj A w) t) :=
    differentiable_nominalCost hf_diff (disturbanceTraj A w)
  let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (101 : ℝ))
  have hzStar : zStar ∈ steadyStateSet A B U := by
    rw [hX_eq]
    change (101 : ℝ) ∈ Set.Icc 99 101
    norm_num
  have hnom_reg :
      (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) <
        steadyStateRegret A B U (nominalCost f (disturbanceTraj A w)) xBar T := by
    have hle := le_steadyStateRegret h1A hU_cl hU_bd (fun t ↦ (hg_diff t).continuous)
      xBar T hzStar
    have hsum1 :
        ∑ t ∈ Finset.range T, nominalCost f (disturbanceTraj A w) t (xBar t) = 0 := by
      simp [T, nominalCost_apply, xBar, x₁, f]
    have hsum2 :
        ∑ t ∈ Finset.range T, nominalCost f (disturbanceTraj A w) t zStar = -101 := by
      simp [T, nominalCost_apply, f, zStar]
    rw [hsum1, hsum2] at hle
    have hsqrt5 : Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) < 5 / 2 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num [T, κ])
    have hmul : (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) < 101 := by
      dsimp [L, D, γ, κ]
      linarith
    linarith
  have hconst_reg :
      constantInputRegret A B U x₁ w f x T ≤
        (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + 2 * κ) := by
    have hle : constantInputRegret A B U x₁ w f x T ≤ 0 := by
      refine constantInputRegret_le_of_forall x₁ w hU_ne hU_cl hU_bd
        (fun t ↦ (hf_diff t).continuous) x T fun u _ ↦ ?_
      simp [T, x, x₁, f]
    have hrhs_nn : 0 ≤ (2 * L * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + 2 * κ) := by
      positivity
    exact hle.trans hrhs_nn
  exact ⟨hstab, hU_ne, hU_cl, hU_cv, hU_bd, hW_ne, hW_cl, hW_cv, hW_bd, hz₀, hD,
    hf_conv, hf_diff, zero_le_one, hf_grad, hD_lt, hnom_reg, hconst_reg⟩

end AlgorithmAndErrata

end Papers.arxiv_2504_16581
