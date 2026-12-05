module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Sven Leyffer, Dominic
   Yang, "An Alternating Direction Method of Multipliers for Topology Optimization",
   arXiv:2509.19888 (v2), https://arxiv.org/abs/2509.19888v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Papers.arxiv_2509_19888.ADMMSubproblems

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Funnel-Guided ADMM Algorithm, Trajectory Invariants, and Block Regularity

Funnel-guided Alternating Direction Method of Multipliers (ADMM) with adaptive penalty updates
(both the Section 2 Eqs. `(5)`–`(6)` subproblem formulation and the Appendix unscaled counterpart),
trajectory invariants, penalty-sequence dichotomy, block $C^1$ and Lipschitz regularity of the
reduced augmented Lagrangians, and $C^\infty$ / Lipschitz / weak-convexity regularity of SIMP
finite element compliance for TV-regularized topology optimization from Harsh Choudhary, Sven
Leyffer, and Dominic Yang, *"An Alternating Direction Method of Multipliers for Topology
Optimization"* (`arXiv:2509.19888v2`).

## Main declarations

- **Funnel threshold initialization, update, and contraction**:
  `Papers.arxiv_2509_19888.admmFunnelInit`,
  `Papers.arxiv_2509_19888.gamma_le_admmFunnelInit`,
  `Papers.arxiv_2509_19888.admmFunnelInit_pos`,
  `Papers.arxiv_2509_19888.norm_sub_sq_le_admmFunnelInit`,
  `Papers.arxiv_2509_19888.norm_sub_sq_lt_admmFunnelInit`,
  `Papers.arxiv_2509_19888.admmFunnelUpdate`,
  `Papers.arxiv_2509_19888.admmFunnelUpdate_pos`,
  `Papers.arxiv_2509_19888.sqInfeas_le_admmFunnelUpdate`,
  `Papers.arxiv_2509_19888.admmFunnelUpdate_le_self`,
  `Papers.arxiv_2509_19888.admmFunnelContraction`,
  `Papers.arxiv_2509_19888.admmFunnelContraction_mem_Ioo`,
  `Papers.arxiv_2509_19888.admmFunnelUpdate_le_contraction`,
  `Papers.arxiv_2509_19888.not_admmFunnelUpdate_le_zeta_mul_one_sub_beta`.
- **Funnel ADMM step relations, trajectories, and invariants**:
  `Papers.arxiv_2509_19888.IsFunnelADMMStopped`,
  `Papers.arxiv_2509_19888.IsFunnelADMMStep`,
  `Papers.arxiv_2509_19888.isFunnelADMMStep_iff_ite`,
  `Papers.arxiv_2509_19888.IsFunnelADMMStepSec2`,
  `Papers.arxiv_2509_19888.isFunnelADMMStepSec2_iff_neg_smul`,
  `Papers.arxiv_2509_19888.IsFunnelADMMStepFull`,
  `Papers.arxiv_2509_19888.isFunnelADMMStepFull_iff_isFunnelADMMStep`,
  `Papers.arxiv_2509_19888.exists_isFunnelADMMStep`,
  `Papers.arxiv_2509_19888.exists_isFunnelADMMStepSec2`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun`,
  `Papers.arxiv_2509_19888.exists_isFunnelADMMRun`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRunSec2`,
  `Papers.arxiv_2509_19888.exists_isFunnelADMMRunSec2`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun.mem_feasibleSets`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun.rho_succ_eq_or`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun.rho_pos`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun.monotone_rho`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun.tau_pos_and_norm_sub_sq_le`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun.antitone_tau`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun.accepted_step_spec`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun.rejected_step_spec`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun.rho_eventually_const_of_bddAbove`,
  `Papers.arxiv_2509_19888.IsFunnelADMMRun.rho_bddAbove_or_tendsto_atTop`.
- **Block $C^1$ regularity, block Lipschitz bounds, and SIMP FEM smoothness**:
  `Papers.arxiv_2509_19888.norm_le_sqrt_card_of_isRelaxedControl`,
  `Papers.arxiv_2509_19888.contDiffAt_augLagrangianRed_v`,
  `Papers.arxiv_2509_19888.contDiff_augLagrangianRed_v`,
  `Papers.arxiv_2509_19888.contDiffAt_augLagrangianSec2Red_v`,
  `Papers.arxiv_2509_19888.contDiff_augLagrangianSec2Red_v`,
  `Papers.arxiv_2509_19888.augLagBlockLipConst`,
  `Papers.arxiv_2509_19888.augLagBlockLipConstPos`,
  `Papers.arxiv_2509_19888.augLagBlockLipConstPos_pos`,
  `Papers.arxiv_2509_19888.augLagBlockLipConst_le_augLagBlockLipConstPos`,
  `Papers.arxiv_2509_19888.norm_augLagrangianRed_sub_le`,
  `Papers.arxiv_2509_19888.lipschitzOnWith_augLagrangianRed_v`,
  `Papers.arxiv_2509_19888.lipschitzOnWith_augLagrangianRed_v_pos`,
  `Papers.arxiv_2509_19888.contDiff_simpStiffnessMatrix_apply`,
  `Papers.arxiv_2509_19888.contDiff_simpEllipticOperator_apply`,
  `Papers.arxiv_2509_19888.contDiffAt_reducedState`,
  `Papers.arxiv_2509_19888.contDiffAt_reducedCompliance`,
  `Papers.arxiv_2509_19888.contDiff_reducedCompliance`,
  `Papers.arxiv_2509_19888.contDiffAt_reducedCompliance_simpStiffnessMatrix_unitSquareTwoTri`
  (and `_of_even`),
  `Papers.arxiv_2509_19888.contDiffAt_reducedCompliance_simpEllipticOperator_unitSquareTwoTri`
  (and `contDiff_` / `contDiffAt_` `_of_even`),
  `Papers.arxiv_2509_19888.exists_lipschitzOnWith_of_contDiffAt_relaxedFeasibleSet`,
  `Papers.arxiv_2509_19888.exists_isWeaklyConvexOn_of_contDiffAt_two_relaxedFeasibleSet`.

## Source correspondence

Anchored to `sn-article.tex` (v2):
- Section 2, Eqs. `(4)`–`(6)` (`\label{eq:aug_lagr}` lines 250–256, `\label{eq:subprob1}` lines
  260–269, `\label{eq:subproblem2}` lines 274–285) and Algorithm 1 (`\label{alg:admm_TO}`,
  lines 309–328; prose line 330): `admmFunnelInit`, `admmFunnelUpdate`, `admmFunnelContraction`,
  `IsFunnelADMMStopped`, `IsFunnelADMMStepSec2`, `isFunnelADMMStepSec2_iff_neg_smul`,
  `exists_isFunnelADMMStepSec2`, `IsFunnelADMMRunSec2`, `exists_isFunnelADMMRunSec2`,
  `IsFunnelADMMStep`, `IsFunnelADMMStepFull`, `isFunnelADMMStepFull_iff_isFunnelADMMStep`,
  `exists_isFunnelADMMStep`, `IsFunnelADMMRun`, `exists_isFunnelADMMRun`,
  `IsFunnelADMMRun.mem_feasibleSets`, `IsFunnelADMMRun.tau_pos_and_norm_sub_sq_le`,
  `IsFunnelADMMRun.antitone_tau`, `contDiffAt_augLagrangianSec2Red_v`,
  `contDiff_augLagrangianSec2Red_v`.
- Appendix, Assumption 1 (`\label{s:app}`, line 382; Assumption 1, lines 404–409):
  `contDiffAt_augLagrangianRed_v`, `contDiff_augLagrangianRed_v`,
  `contDiffAt_augLagrangianSec2Red_v`, `contDiff_augLagrangianSec2Red_v`,
  `augLagBlockLipConst`, `augLagBlockLipConstPos`, `augLagBlockLipConstPos_pos`,
  `norm_augLagrangianRed_sub_le`, `lipschitzOnWith_augLagrangianRed_v`,
  `lipschitzOnWith_augLagrangianRed_v_pos`, `contDiff_simpStiffnessMatrix_apply`,
  `contDiff_simpEllipticOperator_apply`, `contDiffAt_reducedCompliance`,
  `contDiff_reducedCompliance`,
  `contDiffAt_reducedCompliance_simpStiffnessMatrix_unitSquareTwoTri`,
  `contDiff_reducedCompliance_simpStiffnessMatrix_unitSquareTwoTri_of_even`,
  `contDiffAt_reducedCompliance_simpEllipticOperator_unitSquareTwoTri`,
  `contDiff_reducedCompliance_simpEllipticOperator_unitSquareTwoTri_of_even`,
  `contDiffAt_reducedCompliance_simpEllipticOperator_unitSquareTwoTri_of_even`,
  `exists_lipschitzOnWith_of_contDiffAt_relaxedFeasibleSet`,
  `exists_isWeaklyConvexOn_of_contDiffAt_two_relaxedFeasibleSet`.
- Appendix, Theorem 1 penalty dichotomy and Case (i) contraction factor (`\label{thm:conv_iters}`,
  lines 411–430): `admmFunnelContraction_mem_Ioo`, `admmFunnelUpdate_le_contraction`,
  `not_admmFunnelUpdate_le_zeta_mul_one_sub_beta`,
  `IsFunnelADMMRun.rho_eventually_const_of_bddAbove`,
  `IsFunnelADMMRun.rho_bddAbove_or_tendsto_atTop`.

## Formalization notes

- **Funnel contraction factor in Case (i) of Theorem 1 (`sn-article.tex` (v2),
  lines 424–430)**: expanding `(1 - ζ) τ^{(j)} + ζ β τ^{(j)}` gives `(1 - ζ (1 - β)) τ^{(j)}`
  rather than `-ζ (1 - β) τ^{(j)}` (line 428) or `θ := ζ (1 - β)` (line 430); see
  `not_admmFunnelUpdate_le_zeta_mul_one_sub_beta`. Because `admmFunnelContraction β ζ =
  1 - ζ * (1 - β) ∈ (0, 1)` for `β, ζ ∈ (0, 1)` (`admmFunnelContraction_mem_Ioo`), the geometric
  contraction factor remains strictly below `1` (`admmFunnelUpdate_le_contraction`).
- **Algorithm 1 pseudocode, trial variables, monotonicity, and penalty bound (`sn-article.tex`
  (v2), lines 309–330, 414)**:
  - Algorithm 1 computes trial minimizers `v^*` (line 314) and `w^*` (line 316, where the
    pseudocode still writes `v^{(j+1)}` in `Disc(w; v^{(j+1)}, λ^{(j)})` prior to assigning
    `v^{(j+1)}` on lines 319 and 322), tests `‖w^* - v^*‖_2^2 ≤ β τ^{(j)}` (line 318), and
    either accepts with `τ^{(j+1)} ← (1 - ζ) τ^{(j)} + ζ ‖w^* - v^*‖_2^2` and
    `λ^{(j+1)} ← λ^{(j)} + ρ^{(j)} (w^{(j+1)} - v^{(j+1)})` (lines 319–320) or rejects and
    sets `ρ^{(j+1)} ← c ρ^{(j)}` (lines 322–323); see `IsFunnelADMMStepSec2` (using Section 2
    Eqs. `(5)`–`(6)`, lines 260–285) and `IsFunnelADMMStep` (using the Appendix unscaled
    subproblems), bridged by `isFunnelADMMStepSec2_iff_neg_smul`.
  - The stopping guard `‖w^{(j)} - v^{(j)}‖_2^2 > δ(E)` (line 312) corresponds to negating
    `IsFunnelADMMStopped`.
  - Prose on line 330 calls `τ^{(j)}` a decreasing function, formalized as antitone
    (non-increasing) in `IsFunnelADMMRun.antitone_tau`, since equality holds on rejected steps
    (line 322) or when `‖w^* - v^*‖_2^2 = τ^{(j)}`.
  - Line 414 writes `ρ^{(j)} ≤ ρ̄ ≤ +∞` for a finite upper bound `ρ̄ < +∞`, formalized via
    `∃ ρBar : ℝ, ∀ j, ρSeq j ≤ ρBar` in `IsFunnelADMMRun.rho_bddAbove_or_tendsto_atTop`.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2509_19888

/-! ### 1. Funnel Threshold Initialization, Update, and Contraction Factor -/

section FunnelThreshold

section Init
variable {E : Type*} [Fintype E]

/-- Initial ADMM funnel threshold `τ₀ = max(1, ‖w₀ - v₀‖²) * γ` (`sn-article.tex`, Algorithm 1,
line 311; line 330). -/
noncomputable def admmFunnelInit (γ : ℝ) (v₀ w₀ : EuclideanSpace ℝ E) : ℝ :=
  max 1 (‖w₀ - v₀‖ ^ 2) * γ
lemma admmFunnelInit_def (γ : ℝ) (v₀ w₀ : EuclideanSpace ℝ E) :
    admmFunnelInit γ v₀ w₀ = max 1 (‖w₀ - v₀‖ ^ 2) * γ := rfl
@[simp, grind =] lemma admmFunnelInit_apply (γ : ℝ) (v₀ w₀ : EuclideanSpace ℝ E) :
    admmFunnelInit γ v₀ w₀ = max 1 (‖w₀ - v₀‖ ^ 2) * γ := rfl

/-- For `0 ≤ γ`, the initial funnel threshold is at least `γ`. -/
theorem gamma_le_admmFunnelInit {γ : ℝ} (hγ : 0 ≤ γ) (v₀ w₀ : EuclideanSpace ℝ E) :
    γ ≤ admmFunnelInit γ v₀ w₀ := by
  rw [admmFunnelInit_def]
  exact (one_mul γ).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ)

/-- Strict positivity of `admmFunnelInit γ v₀ w₀` whenever `0 < γ`. -/
theorem admmFunnelInit_pos {γ : ℝ} (hγ : 0 < γ) (v₀ w₀ : EuclideanSpace ℝ E) :
    0 < admmFunnelInit γ v₀ w₀ :=
  hγ.trans_le (gamma_le_admmFunnelInit hγ.le v₀ w₀)

/-- Initial funnel dominance `‖w₀ - v₀‖ ^ 2 ≤ admmFunnelInit γ v₀ w₀` for `1 ≤ γ`. -/
theorem norm_sub_sq_le_admmFunnelInit {γ : ℝ} (hγ : 1 ≤ γ) (v₀ w₀ : EuclideanSpace ℝ E) :
    ‖w₀ - v₀‖ ^ 2 ≤ admmFunnelInit γ v₀ w₀ := by
  rw [admmFunnelInit_def]
  have hMaxPos : (0 : ℝ) ≤ max 1 (‖w₀ - v₀‖ ^ 2) := zero_le_one.trans (le_max_left _ _)
  exact (le_max_right 1 (‖w₀ - v₀‖ ^ 2)).trans
    ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hγ hMaxPos))

/-- Strict initial funnel dominance `‖w₀ - v₀‖ ^ 2 < admmFunnelInit γ v₀ w₀` for `1 < γ`. -/
theorem norm_sub_sq_lt_admmFunnelInit {γ : ℝ} (hγ : 1 < γ) (v₀ w₀ : EuclideanSpace ℝ E) :
    ‖w₀ - v₀‖ ^ 2 < admmFunnelInit γ v₀ w₀ := by
  rw [admmFunnelInit_def]
  have hMaxPos : (0 : ℝ) < max 1 (‖w₀ - v₀‖ ^ 2) := zero_lt_one.trans_le (le_max_left _ _)
  exact (le_max_right 1 (‖w₀ - v₀‖ ^ 2)).trans_lt
    ((mul_one _).symm.trans_lt (mul_lt_mul_of_pos_left hγ hMaxPos))

end Init

/-- Convex-combination funnel tightening rule `τ' = (1 - ζ) * τ + ζ * sqInfeas`
(`sn-article.tex`, Algorithm 1, line 319; line 330). -/
def admmFunnelUpdate (ζ τ sqInfeas : ℝ) : ℝ := (1 - ζ) * τ + ζ * sqInfeas
lemma admmFunnelUpdate_def (ζ τ sqInfeas : ℝ) :
    admmFunnelUpdate ζ τ sqInfeas = (1 - ζ) * τ + ζ * sqInfeas := rfl
@[simp, grind =] lemma admmFunnelUpdate_apply (ζ τ sqInfeas : ℝ) :
    admmFunnelUpdate ζ τ sqInfeas = (1 - ζ) * τ + ζ * sqInfeas := rfl

/-- Strict positivity of `admmFunnelUpdate` when `0 ≤ ζ < 1`, `0 < τ`, and `0 ≤ sqInfeas`. -/
theorem admmFunnelUpdate_pos {ζ τ sqInfeas : ℝ} (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hτ : 0 < τ)
    (hSq : 0 ≤ sqInfeas) : 0 < admmFunnelUpdate ζ τ sqInfeas := by
  rw [admmFunnelUpdate_def]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hζ₁) hτ) (mul_nonneg hζ₀ hSq)

/-- The updated funnel threshold dominates `sqInfeas` whenever `ζ ≤ 1` and `sqInfeas ≤ τ`. -/
theorem sqInfeas_le_admmFunnelUpdate {ζ τ sqInfeas : ℝ} (hζ : ζ ≤ 1) (hSq : sqInfeas ≤ τ) :
    sqInfeas ≤ admmFunnelUpdate ζ τ sqInfeas := by rw [admmFunnelUpdate_def]; nlinarith

/-- The updated funnel threshold never exceeds `τ` whenever `0 ≤ ζ` and `sqInfeas ≤ τ`. -/
theorem admmFunnelUpdate_le_self {ζ τ sqInfeas : ℝ} (hζ : 0 ≤ ζ) (hSq : sqInfeas ≤ τ) :
    admmFunnelUpdate ζ τ sqInfeas ≤ τ := by rw [admmFunnelUpdate_def]; nlinarith

/-- Per-accepted-step funnel contraction factor `1 - ζ * (1 - β)` (cf. `θ := ζ * (1 - β)` in
Theorem 1, `sn-article.tex`, lines 424–430). -/
def admmFunnelContraction (β ζ : ℝ) : ℝ := 1 - ζ * (1 - β)
lemma admmFunnelContraction_def (β ζ : ℝ) : admmFunnelContraction β ζ = 1 - ζ * (1 - β) := rfl
@[simp, grind =] lemma admmFunnelContraction_apply (β ζ : ℝ) :
    admmFunnelContraction β ζ = 1 - ζ * (1 - β) := rfl

/-- For `β ∈ (0, 1)` and `ζ ∈ (0, 1)`, `admmFunnelContraction β ζ` lies strictly in `(0, 1)`. -/
theorem admmFunnelContraction_mem_Ioo {β ζ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) : admmFunnelContraction β ζ ∈ Ioo (0 : ℝ) 1 := by
  rw [admmFunnelContraction_def]
  exact ⟨by nlinarith [hβ.1, hβ.2, hζ.1, hζ.2], by nlinarith [hβ.2, hζ.1]⟩

/-- Repaired funnel contraction bound: when `0 ≤ ζ` and `sqInfeas ≤ β * τ`,
`admmFunnelUpdate ζ τ sqInfeas ≤ (1 - ζ * (1 - β)) * τ`. -/
theorem admmFunnelUpdate_le_contraction {β ζ τ sqInfeas : ℝ} (hζ : 0 ≤ ζ)
    (hAcc : sqInfeas ≤ β * τ) :
    admmFunnelUpdate ζ τ sqInfeas ≤ admmFunnelContraction β ζ * τ := by
  rw [admmFunnelUpdate_def, admmFunnelContraction_def]; nlinarith

/-- Concrete counterexample showing that for `β, ζ ∈ (0, 1)`, `τ > 0`, and `0 ≤ sqInfeas ≤ β * τ`,
`admmFunnelUpdate ζ τ sqInfeas` need not be bounded above by `(ζ * (1 - β)) * τ` or
`-(ζ * (1 - β)) * τ` (`sn-article.tex`, Theorem 1 proof, lines 428–430). -/
theorem not_admmFunnelUpdate_le_zeta_mul_one_sub_beta :
    ∃ β ∈ Ioo (0 : ℝ) 1, ∃ ζ ∈ Ioo (0 : ℝ) 1, ∃ τ > (0 : ℝ), ∃ sqInfeas ≥ (0 : ℝ),
      sqInfeas ≤ β * τ ∧
        ¬ admmFunnelUpdate ζ τ sqInfeas ≤ (ζ * (1 - β)) * τ ∧
        ¬ admmFunnelUpdate ζ τ sqInfeas ≤ -(ζ * (1 - β)) * τ :=
  ⟨1 / 2, by norm_num, 1 / 2, by norm_num, 2, by norm_num, 0, le_rfl, by norm_num,
    by norm_num [admmFunnelUpdate_def], by norm_num [admmFunnelUpdate_def]⟩

end FunnelThreshold

/-! ### 2. Funnel-Guided ADMM Step Relation, Trajectories, and Invariants -/

section FunnelADMMAlgorithm

section StepDefs
variable {E N : Type*} [Fintype E] [Fintype N]

/-- Primal-consensus stopping predicate `‖w - v‖² ≤ δ`, negating the loop continuation guard
`‖w^{(j)} - v^{(j)}‖² > δ(E)` (`sn-article.tex`, Algorithm 1, line 312). -/
def IsFunnelADMMStopped (δ : ℝ) (v w : EuclideanSpace ℝ E) : Prop := ‖w - v‖ ^ 2 ≤ δ
lemma isFunnelADMMStopped_def (δ : ℝ) (v w : EuclideanSpace ℝ E) :
    IsFunnelADMMStopped δ v w = (‖w - v‖ ^ 2 ≤ δ) := rfl
@[simp, grind =] lemma isFunnelADMMStopped_iff {δ : ℝ} {v w : EuclideanSpace ℝ E} :
    IsFunnelADMMStopped δ v w ↔ ‖w - v‖ ^ 2 ≤ δ := Iff.rfl

/-- One iteration of the reduced-space funnel-guided ADMM algorithm using the Appendix unscaled
subproblems `Cont` (`IsContRedSubprobOpt`) and `Disc` (`IsDiscSubprobOpt`) (`sn-article.tex`,
Algorithm 1, lines 309–328; Appendix, lines 389–402): solve `Cont` for `vStar` and `Disc` for
`wStar`, accept and tighten the funnel / update the multiplier if `‖wStar - vStar‖² ≤ β * τ`, and
otherwise reject and scale the penalty by `c`. -/
def IsFunnelADMMStep (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (vMax β ζ c : ℝ) (v w lam : EuclideanSpace ℝ E) (τ ρ : ℝ)
    (v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ) : Prop :=
  ∃ vStar wStar : EuclideanSpace ℝ E,
    IsContRedSubprobOpt φ vMax ρ w lam vStar ∧
    IsDiscSubprobOpt α adj s vMax ρ vStar lam wStar ∧
    ((‖wStar - vStar‖ ^ 2 ≤ β * τ ∧
        v' = vStar ∧ w' = wStar ∧ τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
        lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ) ∨
      (β * τ < ‖wStar - vStar‖ ^ 2 ∧
        v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ))

lemma isFunnelADMMStep_def (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (vMax β ζ c : ℝ) (v w lam : EuclideanSpace ℝ E) (τ ρ : ℝ)
    (v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ) :
    IsFunnelADMMStep φ α adj s vMax β ζ c v w lam τ ρ v' w' lam' τ' ρ' =
      ∃ vStar wStar : EuclideanSpace ℝ E,
        IsContRedSubprobOpt φ vMax ρ w lam vStar ∧
        IsDiscSubprobOpt α adj s vMax ρ vStar lam wStar ∧
        ((‖wStar - vStar‖ ^ 2 ≤ β * τ ∧
            v' = vStar ∧ w' = wStar ∧ τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
            lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ) ∨
          (β * τ < ‖wStar - vStar‖ ^ 2 ∧
            v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ)) := rfl

@[simp, grind =] lemma isFunnelADMMStep_iff {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax β ζ c : ℝ} {v w lam : EuclideanSpace ℝ E}
    {τ ρ : ℝ} {v' w' lam' : EuclideanSpace ℝ E} {τ' ρ' : ℝ} :
    IsFunnelADMMStep φ α adj s vMax β ζ c v w lam τ ρ v' w' lam' τ' ρ' ↔
      ∃ vStar wStar : EuclideanSpace ℝ E,
        IsContRedSubprobOpt φ vMax ρ w lam vStar ∧
        IsDiscSubprobOpt α adj s vMax ρ vStar lam wStar ∧
        ((‖wStar - vStar‖ ^ 2 ≤ β * τ ∧
            v' = vStar ∧ w' = wStar ∧ τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
            lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ) ∨
          (β * τ < ‖wStar - vStar‖ ^ 2 ∧
            v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ)) := Iff.rfl

/-- Conditional `if-then-else` reformulation of `IsFunnelADMMStep`. -/
theorem isFunnelADMMStep_iff_ite {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ} {adj : E → Finset E}
    {s : E → E → ℝ} {vMax β ζ c : ℝ} {v w lam : EuclideanSpace ℝ E} {τ ρ : ℝ}
    {v' w' lam' : EuclideanSpace ℝ E} {τ' ρ' : ℝ} :
    IsFunnelADMMStep φ α adj s vMax β ζ c v w lam τ ρ v' w' lam' τ' ρ' ↔
      ∃ vStar wStar : EuclideanSpace ℝ E,
        IsContRedSubprobOpt φ vMax ρ w lam vStar ∧
        IsDiscSubprobOpt α adj s vMax ρ vStar lam wStar ∧
        if ‖wStar - vStar‖ ^ 2 ≤ β * τ then
          v' = vStar ∧ w' = wStar ∧ τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
            lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ
        else
          v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ := by
  classical
  rw [isFunnelADMMStep_iff]
  refine exists_congr fun vStar ↦ exists_congr fun wStar ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  by_cases h : ‖wStar - vStar‖ ^ 2 ≤ β * τ
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

/-- One iteration of the Section 2 reduced-space funnel-guided ADMM algorithm (`sn-article.tex`,
Eqs. `(5)`–`(6)`, lines 260–285, and Algorithm 1, lines 309–328): solve `Cont`
(`IsContRedSubprobSec2Opt`) for `vStar` and `Disc` (`IsDiscSubprobSec2Opt`) for `wStar`, accept
and tighten the funnel / update the multiplier via `lam' = lam + ρ • (wStar - vStar)` (line 320)
if `‖wStar - vStar‖² ≤ β * τ`, and otherwise reject and scale the penalty by `c`. -/
def IsFunnelADMMStepSec2 (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (vMax β ζ c : ℝ) (v w lam : EuclideanSpace ℝ E) (τ ρ : ℝ)
    (v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ) : Prop :=
  ∃ vStar wStar : EuclideanSpace ℝ E,
    IsContRedSubprobSec2Opt φ vMax ρ w lam vStar ∧
    IsDiscSubprobSec2Opt α adj s vMax ρ vStar lam wStar ∧
    ((‖wStar - vStar‖ ^ 2 ≤ β * τ ∧
        v' = vStar ∧ w' = wStar ∧ τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
        lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ) ∨
      (β * τ < ‖wStar - vStar‖ ^ 2 ∧
        v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ))

lemma isFunnelADMMStepSec2_def (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (vMax β ζ c : ℝ) (v w lam : EuclideanSpace ℝ E) (τ ρ : ℝ)
    (v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ) :
    IsFunnelADMMStepSec2 φ α adj s vMax β ζ c v w lam τ ρ v' w' lam' τ' ρ' =
      ∃ vStar wStar : EuclideanSpace ℝ E,
        IsContRedSubprobSec2Opt φ vMax ρ w lam vStar ∧
        IsDiscSubprobSec2Opt α adj s vMax ρ vStar lam wStar ∧
        ((‖wStar - vStar‖ ^ 2 ≤ β * τ ∧
            v' = vStar ∧ w' = wStar ∧ τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
            lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ) ∨
          (β * τ < ‖wStar - vStar‖ ^ 2 ∧
            v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ)) := rfl

@[simp, grind =] lemma isFunnelADMMStepSec2_iff {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax β ζ c : ℝ} {v w lam : EuclideanSpace ℝ E}
    {τ ρ : ℝ} {v' w' lam' : EuclideanSpace ℝ E} {τ' ρ' : ℝ} :
    IsFunnelADMMStepSec2 φ α adj s vMax β ζ c v w lam τ ρ v' w' lam' τ' ρ' ↔
      ∃ vStar wStar : EuclideanSpace ℝ E,
        IsContRedSubprobSec2Opt φ vMax ρ w lam vStar ∧
        IsDiscSubprobSec2Opt α adj s vMax ρ vStar lam wStar ∧
        ((‖wStar - vStar‖ ^ 2 ≤ β * τ ∧
            v' = vStar ∧ w' = wStar ∧ τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
            lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ) ∨
          (β * τ < ‖wStar - vStar‖ ^ 2 ∧
            v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ)) := Iff.rfl

/-- Exact bridge relating `IsFunnelADMMStepSec2` to solving the Appendix unscaled subproblems
`IsContRedSubprobOpt` and `IsDiscSubprobOpt` at the negated rescaled multiplier `-(ρ • lam)`
while preserving the Algorithm 1 line 320 multiplier update `lam' = lam + ρ • (wStar - vStar)`. -/
theorem isFunnelADMMStepSec2_iff_neg_smul {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax β ζ c : ℝ} {v w lam : EuclideanSpace ℝ E}
    {τ ρ : ℝ} {v' w' lam' : EuclideanSpace ℝ E} {τ' ρ' : ℝ} :
    IsFunnelADMMStepSec2 φ α adj s vMax β ζ c v w lam τ ρ v' w' lam' τ' ρ' ↔
      ∃ vStar wStar : EuclideanSpace ℝ E,
        IsContRedSubprobOpt φ vMax ρ w (-(ρ • lam)) vStar ∧
        IsDiscSubprobOpt α adj s vMax ρ vStar (-(ρ • lam)) wStar ∧
        ((‖wStar - vStar‖ ^ 2 ≤ β * τ ∧
            v' = vStar ∧ w' = wStar ∧ τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
            lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ) ∨
          (β * τ < ‖wStar - vStar‖ ^ 2 ∧
            v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ)) := by
  simp only [isFunnelADMMStepSec2_iff,
    isContRedSubprobSec2Opt_iff_isContRedSubprobOpt_neg_smul,
    isDiscSubprobSec2Opt_iff_isDiscSubprobOpt_neg_smul]


/-- State-explicit PDE-constrained funnel ADMM step solving `IsContSubprobOpt` for `(uStar, vStar)`
and `IsDiscSubprobOpt` for `wStar`. -/
def IsFunnelADMMStepFull (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N)
    (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (vMax β ζ c : ℝ)
    (u : EuclideanSpace ℝ N) (v w lam : EuclideanSpace ℝ E) (τ ρ : ℝ)
    (u' : EuclideanSpace ℝ N) (v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ) : Prop :=
  ∃ (uStar : EuclideanSpace ℝ N) (vStar wStar : EuclideanSpace ℝ E),
    IsContSubprobOpt A f vMax ρ w lam uStar vStar ∧
    IsDiscSubprobOpt α adj s vMax ρ vStar lam wStar ∧
    ((‖wStar - vStar‖ ^ 2 ≤ β * τ ∧
        u' = uStar ∧ v' = vStar ∧ w' = wStar ∧
        τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
        lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ) ∨
      (β * τ < ‖wStar - vStar‖ ^ 2 ∧
        u' = u ∧ v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ))

lemma isFunnelADMMStepFull_def (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N)
    (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (vMax β ζ c : ℝ)
    (u : EuclideanSpace ℝ N) (v w lam : EuclideanSpace ℝ E) (τ ρ : ℝ)
    (u' : EuclideanSpace ℝ N) (v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ) :
    IsFunnelADMMStepFull A f α adj s vMax β ζ c u v w lam τ ρ u' v' w' lam' τ' ρ' =
      ∃ (uStar : EuclideanSpace ℝ N) (vStar wStar : EuclideanSpace ℝ E),
        IsContSubprobOpt A f vMax ρ w lam uStar vStar ∧
        IsDiscSubprobOpt α adj s vMax ρ vStar lam wStar ∧
        ((‖wStar - vStar‖ ^ 2 ≤ β * τ ∧
            u' = uStar ∧ v' = vStar ∧ w' = wStar ∧
            τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
            lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ) ∨
          (β * τ < ‖wStar - vStar‖ ^ 2 ∧
            u' = u ∧ v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ)) := rfl

@[simp, grind =] lemma isFunnelADMMStepFull_iff {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ} {vMax β ζ c : ℝ}
    {u : EuclideanSpace ℝ N} {v w lam : EuclideanSpace ℝ E} {τ ρ : ℝ}
    {u' : EuclideanSpace ℝ N} {v' w' lam' : EuclideanSpace ℝ E} {τ' ρ' : ℝ} :
    IsFunnelADMMStepFull A f α adj s vMax β ζ c u v w lam τ ρ u' v' w' lam' τ' ρ' ↔
      ∃ (uStar : EuclideanSpace ℝ N) (vStar wStar : EuclideanSpace ℝ E),
        IsContSubprobOpt A f vMax ρ w lam uStar vStar ∧
        IsDiscSubprobOpt α adj s vMax ρ vStar lam wStar ∧
        ((‖wStar - vStar‖ ^ 2 ≤ β * τ ∧
            u' = uStar ∧ v' = vStar ∧ w' = wStar ∧
            τ' = admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2) ∧
            lam' = lam + ρ • (wStar - vStar) ∧ ρ' = ρ) ∨
          (β * τ < ‖wStar - vStar‖ ^ 2 ∧
            u' = u ∧ v' = v ∧ w' = w ∧ τ' = τ ∧ lam' = lam ∧ ρ' = c * ρ)) := Iff.rfl

/-- Exact equivalence between `IsFunnelADMMStepFull` and `IsFunnelADMMStep (reducedCompliance A f)`
whenever `A` is nonsingular on `relaxedFeasibleSet vMax` and `(u, v)` solves `IsStateSol`. -/
theorem isFunnelADMMStepFull_iff_isFunnelADMMStep [DecidableEq N]
    {A : EuclideanSpace ℝ E → Matrix N N ℝ} {f : EuclideanSpace ℝ N} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax β ζ c : ℝ}
    (hUnit : ∀ z ∈ relaxedFeasibleSet vMax, IsUnit (A z))
    {u : EuclideanSpace ℝ N} {v w lam : EuclideanSpace ℝ E} (hv : v ∈ relaxedFeasibleSet vMax)
    (hu : IsStateSol A f v u) {τ ρ : ℝ}
    {u' : EuclideanSpace ℝ N} {v' w' lam' : EuclideanSpace ℝ E} {τ' ρ' : ℝ} :
    IsFunnelADMMStepFull A f α adj s vMax β ζ c u v w lam τ ρ u' v' w' lam' τ' ρ' ↔
      u' = reducedState A f v' ∧
        IsFunnelADMMStep (reducedCompliance A f) α adj s vMax β ζ c v w lam τ ρ
          v' w' lam' τ' ρ' := by
  have huEq : u = reducedState A f v := (isStateSol_iff_eq_reducedState (hUnit v hv)).mp hu
  rw [isFunnelADMMStepFull_iff, isFunnelADMMStep_iff]
  constructor
  · rintro ⟨uStar, vStar, wStar, hCont, hDisc, hBranch⟩
    obtain ⟨huStar, hContRed⟩ := (isContSubprobOpt_iff_isContRedSubprobOpt hUnit).mp hCont
    rcases hBranch with
      ⟨hLe, hu', hv', hw', hτ', hlam', hρ'⟩ | ⟨hGt, hu', hv', hw', hτ', hlam', hρ'⟩
    · exact ⟨by rw [hu', hv', huStar], vStar, wStar, hContRed, hDisc,
        Or.inl ⟨hLe, hv', hw', hτ', hlam', hρ'⟩⟩
    · exact ⟨by rw [hu', hv', huEq], vStar, wStar, hContRed, hDisc,
        Or.inr ⟨hGt, hv', hw', hτ', hlam', hρ'⟩⟩
  · rintro ⟨hu', vStar, wStar, hContRed, hDisc, hBranch⟩
    refine ⟨reducedState A f vStar, vStar, wStar,
      (isContSubprobOpt_iff_isContRedSubprobOpt hUnit).mpr ⟨rfl, hContRed⟩, hDisc, ?_⟩
    rcases hBranch with ⟨hLe, hv', hw', hτ', hlam', hρ'⟩ | ⟨hGt, hv', hw', hτ', hlam', hρ'⟩
    · exact Or.inl ⟨hLe, by rw [hu', hv'], hv', hw', hτ', hlam', hρ'⟩
    · exact Or.inr ⟨hGt, by rw [hu', hv', huEq], hv', hw', hτ', hlam', hρ'⟩

end StepDefs

section Trajectories
variable {E : Type*} [Fintype E]

private lemma exists_isFunnelADMMStep_of_nonempty {φ : EuclideanSpace ℝ E → ℝ} (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) {vMax : ℝ} (β ζ c : ℝ)
    (hRelNe : (relaxedFeasibleSet vMax : Set (EuclideanSpace ℝ E)).Nonempty)
    (hDiscNe : (discreteFeasibleSet vMax : Set (EuclideanSpace ℝ E)).Nonempty)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    (v w lam : EuclideanSpace ℝ E) (τ ρ : ℝ) :
    ∃ (v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ),
      IsFunnelADMMStep φ α adj s vMax β ζ c v w lam τ ρ v' w' lam' τ' ρ' := by
  have hContObj : ContinuousOn (contSubprobRedObj φ ρ w lam) (relaxedFeasibleSet vMax) :=
    (hφ.add (continuousOn_const.inner (continuousOn_const.sub continuousOn_id))).add
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).norm.pow 2))
  obtain ⟨vStar, hvStar, hMin⟩ :=
    (isCompact_relaxedFeasibleSet vMax).exists_isMinOn hRelNe hContObj
  have hCont : IsContRedSubprobOpt φ vMax ρ w lam vStar :=
    isContRedSubprobOpt_iff.mpr ⟨hvStar, fun z hz ↦ isMinOn_iff.mp hMin z hz⟩
  let F := (finite_discreteFeasibleSet (E := E) vMax).toFinset
  have hFne : F.Nonempty := let ⟨w₀, hw₀⟩ := hDiscNe; ⟨w₀, (Set.Finite.mem_toFinset _).mpr hw₀⟩
  obtain ⟨wStar, hwStarMem, hwStarMin⟩ :=
    F.exists_min_image (discSubprobObj α adj s ρ vStar lam) hFne
  have hDisc : IsDiscSubprobOpt α adj s vMax ρ vStar lam wStar :=
    isDiscSubprobOpt_iff.mpr ⟨(Set.Finite.mem_toFinset _).mp hwStarMem,
      fun z hz ↦ hwStarMin z ((Set.Finite.mem_toFinset _).mpr hz)⟩
  rcases le_or_gt (‖wStar - vStar‖ ^ 2) (β * τ) with hLe | hGt
  · exact ⟨vStar, wStar, lam + ρ • (wStar - vStar), admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2), ρ,
      vStar, wStar, hCont, hDisc, Or.inl ⟨hLe, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨v, w, lam, τ, c * ρ, vStar, wStar, hCont, hDisc, Or.inr ⟨hGt, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Existence of a valid funnel ADMM step from any iterate whenever `0 ≤ vMax` and `φ` is
continuous on `relaxedFeasibleSet vMax`. -/
theorem exists_isFunnelADMMStep {φ : EuclideanSpace ℝ E → ℝ} (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) {vMax : ℝ} (hvMax : 0 ≤ vMax) (β ζ c : ℝ)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    (v w lam : EuclideanSpace ℝ E) (τ ρ : ℝ) :
    ∃ (v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ),
      IsFunnelADMMStep φ α adj s vMax β ζ c v w lam τ ρ v' w' lam' τ' ρ' :=
  exists_isFunnelADMMStep_of_nonempty α adj s β ζ c
    (relaxedFeasibleSet_nonempty hvMax) (discreteFeasibleSet_nonempty hvMax) hφ v w lam τ ρ

/-- Infinite trajectory `(v^{(j)}, w^{(j)}, λ^{(j)}, τ^{(j)}, ρ^{(j)})` generated by the
funnel-guided ADMM algorithm from feasible initial `(v^{(0)}, w^{(0)})`. -/
def IsFunnelADMMRun (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (vMax γ β ζ c : ℝ) (vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E)
    (τSeq ρSeq : ℕ → ℝ) : Prop :=
  vSeq 0 ∈ relaxedFeasibleSet vMax ∧
    wSeq 0 ∈ discreteFeasibleSet vMax ∧
    τSeq 0 = admmFunnelInit γ (vSeq 0) (wSeq 0) ∧
    ∀ j : ℕ, IsFunnelADMMStep φ α adj s vMax β ζ c
      (vSeq j) (wSeq j) (lamSeq j) (τSeq j) (ρSeq j)
      (vSeq (j + 1)) (wSeq (j + 1)) (lamSeq (j + 1)) (τSeq (j + 1)) (ρSeq (j + 1))

lemma isFunnelADMMRun_def (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (vMax γ β ζ c : ℝ) (vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E)
    (τSeq ρSeq : ℕ → ℝ) :
    IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq =
      (vSeq 0 ∈ relaxedFeasibleSet vMax ∧ wSeq 0 ∈ discreteFeasibleSet vMax ∧
        τSeq 0 = admmFunnelInit γ (vSeq 0) (wSeq 0) ∧
        ∀ j : ℕ, IsFunnelADMMStep φ α adj s vMax β ζ c
          (vSeq j) (wSeq j) (lamSeq j) (τSeq j) (ρSeq j)
          (vSeq (j + 1)) (wSeq (j + 1)) (lamSeq (j + 1)) (τSeq (j + 1)) (ρSeq (j + 1))) := rfl

@[simp, grind =] lemma isFunnelADMMRun_iff {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax γ β ζ c : ℝ}
    {vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E} {τSeq ρSeq : ℕ → ℝ} :
    IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq ↔
      vSeq 0 ∈ relaxedFeasibleSet vMax ∧ wSeq 0 ∈ discreteFeasibleSet vMax ∧
        τSeq 0 = admmFunnelInit γ (vSeq 0) (wSeq 0) ∧
        ∀ j : ℕ, IsFunnelADMMStep φ α adj s vMax β ζ c
          (vSeq j) (wSeq j) (lamSeq j) (τSeq j) (ρSeq j)
          (vSeq (j + 1)) (wSeq (j + 1)) (lamSeq (j + 1)) (τSeq (j + 1)) (ρSeq (j + 1)) := Iff.rfl

/-- Existence of an infinite `IsFunnelADMMRun` rollout from any feasible initial controls
`(v₀, w₀)`, initial multiplier `lam₀`, and initial penalty `ρ₀` whenever `φ` is continuous on
`relaxedFeasibleSet vMax`. -/
theorem exists_isFunnelADMMRun {φ : EuclideanSpace ℝ E → ℝ} (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) {vMax : ℝ} (γ β ζ c : ℝ) (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    {v₀ w₀ : EuclideanSpace ℝ E} (hv₀ : v₀ ∈ relaxedFeasibleSet vMax)
    (hw₀ : w₀ ∈ discreteFeasibleSet vMax) (lam₀ : EuclideanSpace ℝ E) (ρ₀ : ℝ) :
    ∃ (vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E) (τSeq ρSeq : ℕ → ℝ),
      vSeq 0 = v₀ ∧ wSeq 0 = w₀ ∧ lamSeq 0 = lam₀ ∧ ρSeq 0 = ρ₀ ∧
        IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq := by
  classical
  let stepFn : EuclideanSpace ℝ E × EuclideanSpace ℝ E × EuclideanSpace ℝ E × ℝ × ℝ →
      EuclideanSpace ℝ E × EuclideanSpace ℝ E × EuclideanSpace ℝ E × ℝ × ℝ := fun st ↦
    let hEx := exists_isFunnelADMMStep_of_nonempty α adj s β ζ c ⟨v₀, hv₀⟩ ⟨w₀, hw₀⟩ hφ
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
    (hEx.choose, hEx.choose_spec.choose, hEx.choose_spec.choose_spec.choose,
      hEx.choose_spec.choose_spec.choose_spec.choose,
      hEx.choose_spec.choose_spec.choose_spec.choose_spec.choose)
  have hStepFn : ∀ st, IsFunnelADMMStep φ α adj s vMax β ζ c
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
      (stepFn st).1 (stepFn st).2.1 (stepFn st).2.2.1 (stepFn st).2.2.2.1 (stepFn st).2.2.2.2 :=
    fun st ↦ (exists_isFunnelADMMStep_of_nonempty α adj s β ζ c ⟨v₀, hv₀⟩ ⟨w₀, hw₀⟩ hφ
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
      ).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let traj : ℕ → EuclideanSpace ℝ E × EuclideanSpace ℝ E × EuclideanSpace ℝ E × ℝ × ℝ :=
    fun j ↦ Nat.rec (v₀, w₀, lam₀, admmFunnelInit γ v₀ w₀, ρ₀) (fun _ st ↦ stepFn st) j
  exact ⟨fun j ↦ (traj j).1, fun j ↦ (traj j).2.1, fun j ↦ (traj j).2.2.1,
    fun j ↦ (traj j).2.2.2.1, fun j ↦ (traj j).2.2.2.2, rfl, rfl, rfl, rfl,
    hv₀, hw₀, rfl, fun j ↦ hStepFn (traj j)⟩

private lemma exists_isFunnelADMMStepSec2_of_nonempty {φ : EuclideanSpace ℝ E → ℝ} (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) {vMax : ℝ} (β ζ c : ℝ)
    (hRelNe : (relaxedFeasibleSet vMax : Set (EuclideanSpace ℝ E)).Nonempty)
    (hDiscNe : (discreteFeasibleSet vMax : Set (EuclideanSpace ℝ E)).Nonempty)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    (v w lam : EuclideanSpace ℝ E) (τ ρ : ℝ) :
    ∃ (v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ),
      IsFunnelADMMStepSec2 φ α adj s vMax β ζ c v w lam τ ρ v' w' lam' τ' ρ' := by
  obtain ⟨_, _, _, _, _, hStep⟩ :=
    exists_isFunnelADMMStep_of_nonempty α adj s β ζ c hRelNe hDiscNe hφ v w (-(ρ • lam)) τ ρ
  obtain ⟨vStar, wStar, hCont, hDisc, hBranch⟩ := isFunnelADMMStep_iff.mp hStep
  rcases hBranch with ⟨hLe, _⟩ | ⟨hGt, _⟩
  · exact ⟨vStar, wStar, lam + ρ • (wStar - vStar), admmFunnelUpdate ζ τ (‖wStar - vStar‖ ^ 2), ρ,
      isFunnelADMMStepSec2_iff_neg_smul.mpr
        ⟨vStar, wStar, hCont, hDisc, Or.inl ⟨hLe, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · exact ⟨v, w, lam, τ, c * ρ,
      isFunnelADMMStepSec2_iff_neg_smul.mpr
        ⟨vStar, wStar, hCont, hDisc, Or.inr ⟨hGt, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

/-- Existence of a valid Section 2 funnel ADMM step (`IsFunnelADMMStepSec2`) from any iterate
whenever `0 ≤ vMax` and `φ` is continuous on `relaxedFeasibleSet vMax`. -/
theorem exists_isFunnelADMMStepSec2 {φ : EuclideanSpace ℝ E → ℝ} (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) {vMax : ℝ} (hvMax : 0 ≤ vMax) (β ζ c : ℝ)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    (v w lam : EuclideanSpace ℝ E) (τ ρ : ℝ) :
    ∃ (v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ),
      IsFunnelADMMStepSec2 φ α adj s vMax β ζ c v w lam τ ρ v' w' lam' τ' ρ' :=
  exists_isFunnelADMMStepSec2_of_nonempty α adj s β ζ c
    (relaxedFeasibleSet_nonempty hvMax) (discreteFeasibleSet_nonempty hvMax) hφ v w lam τ ρ

/-- Infinite trajectory `(v^{(j)}, w^{(j)}, λ^{(j)}, τ^{(j)}, ρ^{(j)})` generated by the Section 2
funnel-guided ADMM algorithm (`IsFunnelADMMStepSec2`) from feasible initial `(v^{(0)}, w^{(0)})`.
-/
def IsFunnelADMMRunSec2 (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (vMax γ β ζ c : ℝ) (vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E)
    (τSeq ρSeq : ℕ → ℝ) : Prop :=
  vSeq 0 ∈ relaxedFeasibleSet vMax ∧
    wSeq 0 ∈ discreteFeasibleSet vMax ∧
    τSeq 0 = admmFunnelInit γ (vSeq 0) (wSeq 0) ∧
    ∀ j : ℕ, IsFunnelADMMStepSec2 φ α adj s vMax β ζ c
      (vSeq j) (wSeq j) (lamSeq j) (τSeq j) (ρSeq j)
      (vSeq (j + 1)) (wSeq (j + 1)) (lamSeq (j + 1)) (τSeq (j + 1)) (ρSeq (j + 1))

lemma isFunnelADMMRunSec2_def (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (vMax γ β ζ c : ℝ) (vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E)
    (τSeq ρSeq : ℕ → ℝ) :
    IsFunnelADMMRunSec2 φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq =
      (vSeq 0 ∈ relaxedFeasibleSet vMax ∧ wSeq 0 ∈ discreteFeasibleSet vMax ∧
        τSeq 0 = admmFunnelInit γ (vSeq 0) (wSeq 0) ∧
        ∀ j : ℕ, IsFunnelADMMStepSec2 φ α adj s vMax β ζ c
          (vSeq j) (wSeq j) (lamSeq j) (τSeq j) (ρSeq j)
          (vSeq (j + 1)) (wSeq (j + 1)) (lamSeq (j + 1)) (τSeq (j + 1)) (ρSeq (j + 1))) := rfl

@[simp, grind =] lemma isFunnelADMMRunSec2_iff {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax γ β ζ c : ℝ}
    {vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E} {τSeq ρSeq : ℕ → ℝ} :
    IsFunnelADMMRunSec2 φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq ↔
      vSeq 0 ∈ relaxedFeasibleSet vMax ∧ wSeq 0 ∈ discreteFeasibleSet vMax ∧
        τSeq 0 = admmFunnelInit γ (vSeq 0) (wSeq 0) ∧
        ∀ j : ℕ, IsFunnelADMMStepSec2 φ α adj s vMax β ζ c
          (vSeq j) (wSeq j) (lamSeq j) (τSeq j) (ρSeq j)
          (vSeq (j + 1)) (wSeq (j + 1)) (lamSeq (j + 1)) (τSeq (j + 1)) (ρSeq (j + 1)) := Iff.rfl

/-- Existence of an infinite `IsFunnelADMMRunSec2` rollout from any feasible initial controls
`(v₀, w₀)`, initial multiplier `lam₀`, and initial penalty `ρ₀` whenever `φ` is continuous on
`relaxedFeasibleSet vMax`. -/
theorem exists_isFunnelADMMRunSec2 {φ : EuclideanSpace ℝ E → ℝ} (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) {vMax : ℝ} (γ β ζ c : ℝ) (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    {v₀ w₀ : EuclideanSpace ℝ E} (hv₀ : v₀ ∈ relaxedFeasibleSet vMax)
    (hw₀ : w₀ ∈ discreteFeasibleSet vMax) (lam₀ : EuclideanSpace ℝ E) (ρ₀ : ℝ) :
    ∃ (vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E) (τSeq ρSeq : ℕ → ℝ),
      vSeq 0 = v₀ ∧ wSeq 0 = w₀ ∧ lamSeq 0 = lam₀ ∧ ρSeq 0 = ρ₀ ∧
        IsFunnelADMMRunSec2 φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq := by
  classical
  let stepFn : EuclideanSpace ℝ E × EuclideanSpace ℝ E × EuclideanSpace ℝ E × ℝ × ℝ →
      EuclideanSpace ℝ E × EuclideanSpace ℝ E × EuclideanSpace ℝ E × ℝ × ℝ := fun st ↦
    let hEx := exists_isFunnelADMMStepSec2_of_nonempty α adj s β ζ c ⟨v₀, hv₀⟩ ⟨w₀, hw₀⟩ hφ
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
    (hEx.choose, hEx.choose_spec.choose, hEx.choose_spec.choose_spec.choose,
      hEx.choose_spec.choose_spec.choose_spec.choose,
      hEx.choose_spec.choose_spec.choose_spec.choose_spec.choose)
  have hStepFn : ∀ st, IsFunnelADMMStepSec2 φ α adj s vMax β ζ c
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
      (stepFn st).1 (stepFn st).2.1 (stepFn st).2.2.1 (stepFn st).2.2.2.1 (stepFn st).2.2.2.2 :=
    fun st ↦ (exists_isFunnelADMMStepSec2_of_nonempty α adj s β ζ c ⟨v₀, hv₀⟩ ⟨w₀, hw₀⟩ hφ
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
      ).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let traj : ℕ → EuclideanSpace ℝ E × EuclideanSpace ℝ E × EuclideanSpace ℝ E × ℝ × ℝ :=
    fun j ↦ Nat.rec (v₀, w₀, lam₀, admmFunnelInit γ v₀ w₀, ρ₀) (fun _ st ↦ stepFn st) j
  exact ⟨fun j ↦ (traj j).1, fun j ↦ (traj j).2.1, fun j ↦ (traj j).2.2.1,
    fun j ↦ (traj j).2.2.2.1, fun j ↦ (traj j).2.2.2.2, rfl, rfl, rfl, rfl,
    hv₀, hw₀, rfl, fun j ↦ hStepFn (traj j)⟩

section RunInvariants
variable {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ}
  {vMax γ β ζ c : ℝ} {vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E} {τSeq ρSeq : ℕ → ℝ}

/-- Every iterate `(vSeq j, wSeq j)` of `IsFunnelADMMRun` remains feasible. -/
theorem IsFunnelADMMRun.mem_feasibleSets
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq) (j : ℕ) :
    vSeq j ∈ relaxedFeasibleSet vMax ∧ wSeq j ∈ discreteFeasibleSet vMax := by
  induction j with
  | zero => exact ⟨hRun.1, hRun.2.1⟩
  | succ j ih =>
    obtain ⟨vStar, wStar, hCont, hDisc, hBranch⟩ := hRun.2.2.2 j
    rcases hBranch with ⟨_, hv', hw', _, _, _⟩ | ⟨_, hv', hw', _, _, _⟩
    · rw [hv', hw']; exact ⟨(isContRedSubprobOpt_iff.mp hCont).1, (isDiscSubprobOpt_iff.mp hDisc).1⟩
    · rw [hv', hw']; exact ih

/-- Every penalty step satisfies `ρSeq (j + 1) = ρSeq j ∨ ρSeq (j + 1) = c * ρSeq j`. -/
theorem IsFunnelADMMRun.rho_succ_eq_or
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq) (j : ℕ) :
    ρSeq (j + 1) = ρSeq j ∨ ρSeq (j + 1) = c * ρSeq j := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, hρ⟩ | ⟨_, _, _, _, _, hρ⟩⟩ := hRun.2.2.2 j
  · exact Or.inl hρ
  · exact Or.inr hρ

/-- Strict positivity `0 < ρSeq j` along `IsFunnelADMMRun` when `0 < c` and `0 < ρSeq 0`. -/
theorem IsFunnelADMMRun.rho_pos
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hc : 0 < c) (hρ₀ : 0 < ρSeq 0) (j : ℕ) : 0 < ρSeq j := by
  induction j with
  | zero => exact hρ₀
  | succ j ih =>
    rcases hRun.rho_succ_eq_or j with hEq | hMul
    · rwa [hEq]
    · rw [hMul]; exact mul_pos hc ih

/-- Monotonicity of `ρSeq` along `IsFunnelADMMRun` when `1 ≤ c` and `0 ≤ ρSeq 0`. -/
theorem IsFunnelADMMRun.monotone_rho
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hc : 1 ≤ c) (hρ₀ : 0 ≤ ρSeq 0) : Monotone ρSeq := by
  have hNonneg : ∀ j : ℕ, 0 ≤ ρSeq j := fun j ↦ by
    induction j with
    | zero => exact hρ₀
    | succ j ih =>
      rcases hRun.rho_succ_eq_or j with hEq | hMul
      · rwa [hEq]
      · rw [hMul]; exact mul_nonneg (zero_le_one.trans hc) ih
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rcases hRun.rho_succ_eq_or j with hEq | hMul
  · exact hEq.symm.le
  · rw [hMul]; exact (one_mul (ρSeq j)).symm.trans_le (mul_le_mul_of_nonneg_right hc (hNonneg j))

/-- Funnel invariant along `IsFunnelADMMRun`: when `1 ≤ γ`, `β ≤ 1`, and `0 ≤ ζ < 1`, every
iterate satisfies `0 < τSeq j` and `‖wSeq j - vSeq j‖ ^ 2 ≤ τSeq j`. -/
theorem IsFunnelADMMRun.tau_pos_and_norm_sub_sq_le
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hγ : 1 ≤ γ) (hβ : β ≤ 1) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1) (j : ℕ) :
    0 < τSeq j ∧ ‖wSeq j - vSeq j‖ ^ 2 ≤ τSeq j := by
  induction j with
  | zero =>
    rw [hRun.2.2.1]
    exact ⟨admmFunnelInit_pos (zero_lt_one.trans_le hγ) _ _, norm_sub_sq_le_admmFunnelInit hγ _ _⟩
  | succ j ih =>
    obtain ⟨vStar, wStar, _, _, hBranch⟩ := hRun.2.2.2 j
    rcases hBranch with ⟨hAcc, hv', hw', hτ', _, _⟩ | ⟨_, hv', hw', hτ', _, _⟩
    · rw [hv', hw', hτ']
      have hSqLe : ‖wStar - vStar‖ ^ 2 ≤ τSeq j :=
        hAcc.trans ((mul_le_mul_of_nonneg_right hβ ih.1.le).trans_eq (one_mul _))
      exact ⟨admmFunnelUpdate_pos hζ₀ hζ₁ ih.1 (sq_nonneg _),
        sqInfeas_le_admmFunnelUpdate hζ₁.le hSqLe⟩
    · rw [hv', hw', hτ']; exact ih

/-- Antitonicity `τSeq (j + 1) ≤ τSeq j` along `IsFunnelADMMRun` when `1 ≤ γ`, `β ≤ 1`, and
`0 ≤ ζ < 1` (`sn-article.tex`, line 330 calling `τ^{(j)}` a decreasing function). -/
theorem IsFunnelADMMRun.antitone_tau
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hγ : 1 ≤ γ) (hβ : β ≤ 1) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1) : Antitone τSeq := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  have hτPos := (hRun.tau_pos_and_norm_sub_sq_le hγ hβ hζ₀ hζ₁ j).1
  obtain ⟨_, _, _, _, ⟨hAcc, _, _, hτ', _, _⟩ | ⟨_, _, _, hτ', _, _⟩⟩ := hRun.2.2.2 j
  · rw [hτ']
    exact admmFunnelUpdate_le_self hζ₀
      (hAcc.trans ((mul_le_mul_of_nonneg_right hβ hτPos.le).trans_eq (one_mul _)))
  · exact hτ'.le

/-- On an accepted step (`ρSeq (j + 1) = ρSeq j`) when `1 < c` and `0 < ρSeq 0`, the new iterate
satisfies the `β`-funnel test and tightens `τSeq` while updating `lamSeq`. -/
theorem IsFunnelADMMRun.accepted_step_spec
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hc : 1 < c) (hρ₀ : 0 < ρSeq 0) {j : ℕ} (hAcc : ρSeq (j + 1) = ρSeq j) :
    ‖wSeq (j + 1) - vSeq (j + 1)‖ ^ 2 ≤ β * τSeq j ∧
      τSeq (j + 1) = admmFunnelUpdate ζ (τSeq j) (‖wSeq (j + 1) - vSeq (j + 1)‖ ^ 2) ∧
      lamSeq (j + 1) = lamSeq j + ρSeq j • (wSeq (j + 1) - vSeq (j + 1)) := by
  have hρPos := hRun.rho_pos (zero_lt_one.trans hc) hρ₀ j
  obtain ⟨_, _, _, _, ⟨hLe, hv', hw', hτ', hlam', _⟩ | ⟨_, _, _, _, _, hρ'⟩⟩ := hRun.2.2.2 j
  · rw [hv', hw']; exact ⟨hLe, hτ', hlam'⟩
  · exfalso; nlinarith [hAcc, hρ', hρPos, hc]

/-- On a rejected step (`ρSeq (j + 1) ≠ ρSeq j`), `(vSeq, wSeq, τSeq, lamSeq)` remain fixed and
`ρSeq (j + 1) = c * ρSeq j`. -/
theorem IsFunnelADMMRun.rejected_step_spec
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    {j : ℕ} (hRej : ρSeq (j + 1) ≠ ρSeq j) :
    vSeq (j + 1) = vSeq j ∧ wSeq (j + 1) = wSeq j ∧
      τSeq (j + 1) = τSeq j ∧ lamSeq (j + 1) = lamSeq j ∧ ρSeq (j + 1) = c * ρSeq j := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, hρ'⟩ | ⟨_, hv', hw', hτ', hlam', hρ'⟩⟩ := hRun.2.2.2 j
  · exact absurd hρ' hRej
  · exact ⟨hv', hw', hτ', hlam', hρ'⟩

private lemma tendsto_card_filter_range_atTop_of_infinite {S : Set ℕ} (hInf : S.Infinite)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ k, p k ↔ k ∈ S) :
    Tendsto (fun j : ℕ ↦ ((Finset.range j).filter p).card) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro m
  have hEx : ∃ J : ℕ, m ≤ ((Finset.range J).filter p).card := by
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨J, hJ⟩ := ih
      have hNotSub : ¬ S ⊆ ↑(Finset.range J) :=
        fun hSub ↦ hInf ((Finset.finite_toSet (Finset.range J)).subset hSub)
      obtain ⟨k, hkS, hkNot⟩ := Set.not_subset.mp hNotSub
      have hJk : J ≤ k := by simpa [Finset.mem_coe, Finset.mem_range] using hkNot
      have hpk : p k := (hp k).mpr hkS
      refine ⟨k + 1, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert]
      simp only [hpk, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter])]
      have hMono : ((Finset.range J).filter p).card ≤ ((Finset.range k).filter p).card :=
        Finset.card_le_card (Finset.filter_subset_filter p (Finset.range_mono hJk))
      omega
  obtain ⟨J, hJ⟩ := hEx
  exact ⟨J, fun j hj ↦ hJ.trans
    (Finset.card_le_card (Finset.filter_subset_filter p (Finset.range_mono hj)))⟩

private lemma tendsto_rho_atTop_of_infinite_rejections
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hc : 1 < c) (hρ₀ : 0 < ρSeq 0) (hInf : {k : ℕ | ρSeq (k + 1) ≠ ρSeq k}.Infinite) :
    Tendsto ρSeq atTop atTop := by
  classical
  let countR : ℕ → ℕ := fun j ↦ ((Finset.range j).filter (fun k ↦ ρSeq (k + 1) ≠ ρSeq k)).card
  have hLower : ∀ j : ℕ, c ^ countR j * ρSeq 0 ≤ ρSeq j := fun j ↦ by
    induction j with
    | zero => simp [countR]
    | succ j ih =>
      have hStepCard : countR (j + 1) =
          ((Finset.range (j + 1)).filter (fun k ↦ ρSeq (k + 1) ≠ ρSeq k)).card := rfl
      rw [hStepCard, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hj
      · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter]),
          (hRun.rejected_step_spec hj).2.2.2.2, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (zero_le_one.trans hc.le)
      · rwa [not_ne_iff.mp hj]
  exact tendsto_atTop_mono hLower <|
    ((tendsto_pow_atTop_atTop_of_one_lt hc).comp
      (tendsto_card_filter_range_atTop_of_infinite hInf _ fun _ ↦ Iff.rfl)).atTop_mul_const hρ₀

/-- When `1 < c`, `0 < ρSeq 0`, and `Set.range ρSeq` is bounded above, `ρSeq` is eventually
constant. -/
theorem IsFunnelADMMRun.rho_eventually_const_of_bddAbove
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hc : 1 < c) (hρ₀ : 0 < ρSeq 0) (hBdd : BddAbove (Set.range ρSeq)) :
    ∃ J : ℕ, ∀ j ≥ J, ρSeq j = ρSeq J := by
  classical
  let R : Set ℕ := {k : ℕ | ρSeq (k + 1) ≠ ρSeq k}
  by_cases hFin : R.Finite
  · refine ⟨hFin.toFinset.sup id + 1, fun j hj ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => rfl
    | succ d ih =>
      have hNotR : hFin.toFinset.sup id + 1 + d ∉ R := fun hMem ↦ by
        have hLe : hFin.toFinset.sup id + 1 + d ≤ hFin.toFinset.sup id :=
          Finset.le_sup (f := id) ((Set.Finite.mem_toFinset hFin).mpr hMem)
        omega
      exact (not_ne_iff.mp hNotR).trans (ih (Nat.le_add_right _ _))
  · exfalso
    have hTend := tendsto_rho_atTop_of_infinite_rejections hRun hc hρ₀ hFin
    obtain ⟨M, hM⟩ := hBdd
    obtain ⟨j, hj⟩ := (tendsto_atTop.mp hTend (M + 1)).exists
    linarith [hM ⟨j, rfl⟩]

/-- Exact dichotomy for the penalty sequence along `IsFunnelADMMRun` when `1 < c` and `0 < ρSeq 0`:
either `ρSeq` has a finite upper bound `ρBar` (line 414: `ρ^{(j)} ≤ ρ̄ ≤ +∞`), or `ρSeq` diverges
to `+∞` (`sn-article.tex`, Theorem 1, lines 411–417). -/
theorem IsFunnelADMMRun.rho_bddAbove_or_tendsto_atTop
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hc : 1 < c) (hρ₀ : 0 < ρSeq 0) :
    (∃ ρBar : ℝ, ∀ j : ℕ, ρSeq j ≤ ρBar) ∨ Tendsto ρSeq atTop atTop := by
  by_cases hBdd : BddAbove (Set.range ρSeq)
  · obtain ⟨ρBar, hρBar⟩ := hBdd
    exact Or.inl ⟨ρBar, fun j ↦ hρBar ⟨j, rfl⟩⟩
  · refine Or.inr (tendsto_rho_atTop_of_infinite_rejections hRun hc hρ₀ fun hFin ↦ hBdd ?_)
    refine ⟨ρSeq (hFin.toFinset.sup id + 1), ?_⟩
    rintro _ ⟨j, rfl⟩
    rcases le_or_gt j (hFin.toFinset.sup id + 1) with hj | hj
    · exact hRun.monotone_rho hc.le hρ₀.le hj
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj.le
      have hEq : ∀ m : ℕ, ρSeq (hFin.toFinset.sup id + 1 + m) =
          ρSeq (hFin.toFinset.sup id + 1) := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          have hNot : ¬ (ρSeq (hFin.toFinset.sup id + 1 + m + 1) ≠
              ρSeq (hFin.toFinset.sup id + 1 + m)) := fun hMem ↦ by
            have hLe : hFin.toFinset.sup id + 1 + m ≤ hFin.toFinset.sup id :=
              Finset.le_sup (f := id) ((Set.Finite.mem_toFinset hFin).mpr hMem)
            omega
          exact (not_ne_iff.mp hNot).trans ih
      exact (hEq d).le

end RunInvariants
end Trajectories
end FunnelADMMAlgorithm

/-! ### 3. Block Regularity, Block Lipschitz Continuity, and SIMP FEM Smoothness -/

section BlockRegularity

section AugLagRegularity
variable {E : Type*} [Fintype E]

/-- Pointwise `C^k` smoothness of the Appendix reduced augmented Lagrangian
`v ↦ augLagrangianRed φ α adj s ρ v wBar lamBar` whenever `φ` is `C^k` at `v₀`
(`sn-article.tex`, lines 400–409). -/
theorem contDiffAt_augLagrangianRed_v {φ : EuclideanSpace ℝ E → ℝ} {k : WithTop ℕ∞}
    {v₀ : EuclideanSpace ℝ E} (hφ : ContDiffAt ℝ k φ v₀) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ E) :
    ContDiffAt ℝ k (fun v ↦ augLagrangianRed φ α adj s ρ v wBar lamBar) v₀ := by
  have hSub : ContDiff ℝ k (fun v : EuclideanSpace ℝ E ↦ wBar - v) :=
    contDiff_const.sub contDiff_id
  have hLin : ContDiff ℝ k (fun v : EuclideanSpace ℝ E ↦ ⟪lamBar, wBar - v⟫_ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ E) lamBar).contDiff.comp hSub
  have hQuad : ContDiff ℝ k (fun v : EuclideanSpace ℝ E ↦ (ρ / 2) * ‖wBar - v‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp hSub)
  have hEq : (fun v ↦ augLagrangianRed φ α adj s ρ v wBar lamBar) =
      fun v ↦ φ v + discreteTV α adj s wBar + ⟪lamBar, wBar - v⟫_ℝ + (ρ / 2) * ‖wBar - v‖ ^ 2 := by
    ext v; rw [augLagrangianRed_def]
  rw [hEq]
  exact ((hφ.add contDiffAt_const).add hLin.contDiffAt).add hQuad.contDiffAt

/-- Global `C^k` smoothness of `v ↦ augLagrangianRed φ α adj s ρ v wBar lamBar` whenever `φ` is
globally `C^k` (`sn-article.tex`, lines 400–409). -/
theorem contDiff_augLagrangianRed_v {φ : EuclideanSpace ℝ E → ℝ} {k : WithTop ℕ∞}
    (hφ : ContDiff ℝ k φ) (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) :
    ContDiff ℝ k (fun v ↦ augLagrangianRed φ α adj s ρ v wBar lamBar) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_augLagrangianRed_v hφ.contDiffAt α adj s ρ wBar lamBar

/-- Pointwise `C^k` smoothness of the Section 2 scaled-quadratic reduced augmented Lagrangian
`v ↦ augLagrangianSec2Red φ α adj s ρ v wBar lamBar` (`sn-article.tex`, Eq. `(4)`,
lines 250–256; Assumption 1, lines 404–409) whenever `φ` is `C^k` at `v₀`. -/
theorem contDiffAt_augLagrangianSec2Red_v {φ : EuclideanSpace ℝ E → ℝ} {k : WithTop ℕ∞}
    {v₀ : EuclideanSpace ℝ E} (hφ : ContDiffAt ℝ k φ v₀) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ E) :
    ContDiffAt ℝ k (fun v ↦ augLagrangianSec2Red φ α adj s ρ v wBar lamBar) v₀ := by
  have hEq : (fun v ↦ augLagrangianSec2Red φ α adj s ρ v wBar lamBar) =
      fun v ↦ augLagrangianRed φ α adj s ρ v wBar (ρ • lamBar) :=
    funext fun v ↦ augLagrangianSec2Red_eq_augLagrangianRed_smul φ α adj s ρ v wBar lamBar
  rw [hEq]
  exact contDiffAt_augLagrangianRed_v hφ α adj s ρ wBar (ρ • lamBar)

/-- Global `C^k` smoothness of `v ↦ augLagrangianSec2Red φ α adj s ρ v wBar lamBar`
(`sn-article.tex`, Eq. `(4)`, lines 250–256; Assumption 1, lines 404–409) whenever `φ` is globally
`C^k`. -/
theorem contDiff_augLagrangianSec2Red_v {φ : EuclideanSpace ℝ E → ℝ} {k : WithTop ℕ∞}
    (hφ : ContDiff ℝ k φ) (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) :
    ContDiff ℝ k (fun v ↦ augLagrangianSec2Red φ α adj s ρ v wBar lamBar) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_augLagrangianSec2Red_v hφ.contDiffAt α adj s ρ wBar lamBar

/-- Explicit block-Lipschitz constant in `v` on `relaxedFeasibleSet vMax` for `augLagrangianRed`
when `φ` is `Lφ`-Lipschitz on `relaxedFeasibleSet vMax`. -/
noncomputable def augLagBlockLipConst (Lφ : ℝ≥0) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) : ℝ≥0 :=
  ⟨(Lφ : ℝ) + ‖lamBar‖ + |ρ| * (‖wBar‖ + Real.sqrt (Fintype.card E)), by positivity⟩

lemma augLagBlockLipConst_def (Lφ : ℝ≥0) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) :
    (augLagBlockLipConst Lφ ρ wBar lamBar : ℝ) =
      (Lφ : ℝ) + ‖lamBar‖ + |ρ| * (‖wBar‖ + Real.sqrt (Fintype.card E)) := rfl

@[simp, grind =] lemma coe_augLagBlockLipConst (Lφ : ℝ≥0) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) :
    (augLagBlockLipConst Lφ ρ wBar lamBar : ℝ) =
      (Lφ : ℝ) + ‖lamBar‖ + |ρ| * (‖wBar‖ + Real.sqrt (Fintype.card E)) := rfl

/-- Euclidean norm bound `‖v‖ ≤ √|E|` for every relaxed control `v ∈ [0, 1]^|E|`. -/
theorem norm_le_sqrt_card_of_isRelaxedControl {v : EuclideanSpace ℝ E}
    (hv : IsRelaxedControl v) : ‖v‖ ≤ Real.sqrt (Fintype.card E) := by
  rw [← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt (norm_sq_le_card_of_isRelaxedControl hv)

private lemma norm_sq_sub_norm_sq (x y : EuclideanSpace ℝ E) :
    ‖x‖ ^ 2 - ‖y‖ ^ 2 = ⟪x + y, x - y⟫_ℝ := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

/-- Explicit block-Lipschitz inequality for `v ↦ augLagrangianRed φ α adj s ρ v wBar lamBar` over
`relaxedFeasibleSet vMax`. -/
theorem norm_augLagrangianRed_sub_le {φ : EuclideanSpace ℝ E → ℝ} {Lφ : ℝ≥0} {vMax : ℝ}
    (hLip : LipschitzOnWith Lφ φ (relaxedFeasibleSet vMax)) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ E)
    {v₁ v₂ : EuclideanSpace ℝ E} (hv₁ : v₁ ∈ relaxedFeasibleSet vMax)
    (hv₂ : v₂ ∈ relaxedFeasibleSet vMax) :
    ‖augLagrangianRed φ α adj s ρ v₁ wBar lamBar -
        augLagrangianRed φ α adj s ρ v₂ wBar lamBar‖ ≤
      (augLagBlockLipConst Lφ ρ wBar lamBar : ℝ) * ‖v₁ - v₂‖ := by
  have hφBound : |φ v₁ - φ v₂| ≤ (Lφ : ℝ) * ‖v₁ - v₂‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul v₁ hv₁ v₂ hv₂
  have hLinBound : |⟪lamBar, wBar - v₁⟫_ℝ - ⟪lamBar, wBar - v₂⟫_ℝ| ≤ ‖lamBar‖ * ‖v₁ - v₂‖ := by
    rw [← inner_sub_right, show (wBar - v₁) - (wBar - v₂) = -(v₁ - v₂) by abel,
      inner_neg_right, abs_neg]
    exact abs_real_inner_le_norm lamBar (v₁ - v₂)
  have hQuadDiff : ‖wBar - v₁‖ ^ 2 - ‖wBar - v₂‖ ^ 2 =
      ⟪(wBar - v₁) + (wBar - v₂), v₂ - v₁⟫_ℝ :=
    (norm_sq_sub_norm_sq (wBar - v₁) (wBar - v₂)).trans
      (by rw [show (wBar - v₁) - (wBar - v₂) = v₂ - v₁ by abel])
  have hSumNorm : ‖(wBar - v₁) + (wBar - v₂)‖ ≤ 2 * (‖wBar‖ + Real.sqrt (Fintype.card E)) := by
    have hv₁N := norm_le_sqrt_card_of_isRelaxedControl hv₁.1
    have hv₂N := norm_le_sqrt_card_of_isRelaxedControl hv₂.1
    calc ‖(wBar - v₁) + (wBar - v₂)‖ ≤ ‖wBar - v₁‖ + ‖wBar - v₂‖ := norm_add_le _ _
      _ ≤ (‖wBar‖ + ‖v₁‖) + (‖wBar‖ + ‖v₂‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ 2 * (‖wBar‖ + Real.sqrt (Fintype.card E)) := by linarith
  have hQuadBound : |(ρ / 2) * (‖wBar - v₁‖ ^ 2 - ‖wBar - v₂‖ ^ 2)| ≤
      |ρ| * (‖wBar‖ + Real.sqrt (Fintype.card E)) * ‖v₁ - v₂‖ := by
    rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num, hQuadDiff]
    have hCS : |⟪(wBar - v₁) + (wBar - v₂), v₂ - v₁⟫_ℝ| ≤
        2 * (‖wBar‖ + Real.sqrt (Fintype.card E)) * ‖v₁ - v₂‖ := by
      calc |⟪(wBar - v₁) + (wBar - v₂), v₂ - v₁⟫_ℝ|
          ≤ ‖(wBar - v₁) + (wBar - v₂)‖ * ‖v₂ - v₁‖ := abs_real_inner_le_norm _ _
        _ = ‖(wBar - v₁) + (wBar - v₂)‖ * ‖v₁ - v₂‖ := by rw [norm_sub_rev]
        _ ≤ 2 * (‖wBar‖ + Real.sqrt (Fintype.card E)) * ‖v₁ - v₂‖ :=
            mul_le_mul_of_nonneg_right hSumNorm (norm_nonneg _)
    calc |ρ| / 2 * |⟪(wBar - v₁) + (wBar - v₂), v₂ - v₁⟫_ℝ|
        ≤ |ρ| / 2 * (2 * (‖wBar‖ + Real.sqrt (Fintype.card E)) * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = |ρ| * (‖wBar‖ + Real.sqrt (Fintype.card E)) * ‖v₁ - v₂‖ := by ring
  rw [Real.norm_eq_abs, augLagrangianRed_def, augLagrangianRed_def, coe_augLagBlockLipConst,
    show φ v₁ + discreteTV α adj s wBar + ⟪lamBar, wBar - v₁⟫_ℝ + (ρ / 2) * ‖wBar - v₁‖ ^ 2 -
        (φ v₂ + discreteTV α adj s wBar + ⟪lamBar, wBar - v₂⟫_ℝ + (ρ / 2) * ‖wBar - v₂‖ ^ 2) =
      (φ v₁ - φ v₂) + (⟪lamBar, wBar - v₁⟫_ℝ - ⟪lamBar, wBar - v₂⟫_ℝ) +
        (ρ / 2) * (‖wBar - v₁‖ ^ 2 - ‖wBar - v₂‖ ^ 2) by ring]
  linarith [abs_add_le ((φ v₁ - φ v₂) + (⟪lamBar, wBar - v₁⟫_ℝ - ⟪lamBar, wBar - v₂⟫_ℝ))
    ((ρ / 2) * (‖wBar - v₁‖ ^ 2 - ‖wBar - v₂‖ ^ 2)),
    abs_add_le (φ v₁ - φ v₂) (⟪lamBar, wBar - v₁⟫_ℝ - ⟪lamBar, wBar - v₂⟫_ℝ)]

/-- Block `LipschitzOnWith` regularity of `v ↦ augLagrangianRed φ α adj s ρ v wBar lamBar` on
`relaxedFeasibleSet vMax` whenever `φ` is `Lφ`-Lipschitz on `relaxedFeasibleSet vMax`. -/
theorem lipschitzOnWith_augLagrangianRed_v {φ : EuclideanSpace ℝ E → ℝ} {Lφ : ℝ≥0} {vMax : ℝ}
    (hLip : LipschitzOnWith Lφ φ (relaxedFeasibleSet vMax)) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ E) :
    LipschitzOnWith (augLagBlockLipConst Lφ ρ wBar lamBar)
      (fun v ↦ augLagrangianRed φ α adj s ρ v wBar lamBar) (relaxedFeasibleSet vMax) :=
  LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ by
    simpa [dist_eq_norm] using norm_augLagrangianRed_sub_le hLip α adj s ρ wBar lamBar hv₁ hv₂

/-- Strictly positive block-Lipschitz constant `L_v > 0` in `v` on `relaxedFeasibleSet vMax` for
`augLagrangianRed`, matching Assumption 1 (`L_v > 0`, `sn-article.tex`, lines 404–409) even when
`Lφ = 0`, `lamBar = 0`, and `ρ = 0`. -/
noncomputable def augLagBlockLipConstPos (Lφ : ℝ≥0) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) : ℝ≥0 :=
  ⟨(Lφ : ℝ) + ‖lamBar‖ + |ρ| * (‖wBar‖ + Real.sqrt (Fintype.card E)) + 1, by positivity⟩

lemma augLagBlockLipConstPos_def (Lφ : ℝ≥0) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) :
    (augLagBlockLipConstPos Lφ ρ wBar lamBar : ℝ) =
      (Lφ : ℝ) + ‖lamBar‖ + |ρ| * (‖wBar‖ + Real.sqrt (Fintype.card E)) + 1 := rfl

@[simp, grind =] lemma coe_augLagBlockLipConstPos (Lφ : ℝ≥0) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) :
    (augLagBlockLipConstPos Lφ ρ wBar lamBar : ℝ) =
      (Lφ : ℝ) + ‖lamBar‖ + |ρ| * (‖wBar‖ + Real.sqrt (Fintype.card E)) + 1 := rfl

/-- Strict positivity `0 < augLagBlockLipConstPos Lφ ρ wBar lamBar`. -/
theorem augLagBlockLipConstPos_pos (Lφ : ℝ≥0) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) :
    (0 : ℝ≥0) < augLagBlockLipConstPos Lφ ρ wBar lamBar := by
  change (0 : ℝ) < (augLagBlockLipConstPos Lφ ρ wBar lamBar : ℝ)
  rw [coe_augLagBlockLipConstPos]
  positivity

/-- Dominance `augLagBlockLipConst Lφ ρ wBar lamBar ≤ augLagBlockLipConstPos Lφ ρ wBar lamBar`. -/
theorem augLagBlockLipConst_le_augLagBlockLipConstPos (Lφ : ℝ≥0) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) :
    augLagBlockLipConst Lφ ρ wBar lamBar ≤ augLagBlockLipConstPos Lφ ρ wBar lamBar := by
  change (augLagBlockLipConst Lφ ρ wBar lamBar : ℝ) ≤
    (augLagBlockLipConstPos Lφ ρ wBar lamBar : ℝ)
  rw [coe_augLagBlockLipConst, coe_augLagBlockLipConstPos]
  linarith

/-- Block `LipschitzOnWith` regularity of `v ↦ augLagrangianRed φ α adj s ρ v wBar lamBar` on
`relaxedFeasibleSet vMax` with the strictly positive constant
`augLagBlockLipConstPos Lφ ρ wBar lamBar`. -/
theorem lipschitzOnWith_augLagrangianRed_v_pos {φ : EuclideanSpace ℝ E → ℝ} {Lφ : ℝ≥0} {vMax : ℝ}
    (hLip : LipschitzOnWith Lφ φ (relaxedFeasibleSet vMax)) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ E) :
    LipschitzOnWith (augLagBlockLipConstPos Lφ ρ wBar lamBar)
      (fun v ↦ augLagrangianRed φ α adj s ρ v wBar lamBar) (relaxedFeasibleSet vMax) :=
  (lipschitzOnWith_augLagrangianRed_v hLip α adj s ρ wBar lamBar).weaken
    (augLagBlockLipConst_le_augLagBlockLipConstPos Lφ ρ wBar lamBar)

end AugLagRegularity

/-! #### Smoothness, Lipschitz Continuity, and Weak Convexity of Reduced Compliance -/

section SimpStiffnessSmoothness
variable {E V N : Type*} [Fintype E] [DecidableEq V]

/-- Every matrix entry of `simpStiffnessMatrix` is `C^∞` (`ContDiff ℝ ⊤`) on
`EuclideanSpace ℝ E`. -/
theorem contDiff_simpStiffnessMatrix_apply
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (δ : ℝ) (p : ℕ)
    (r c : N) :
    ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ E ↦ simpStiffnessMatrix ι W freeNode δ p v r c) := by
  have hEntry : (fun v : EuclideanSpace ℝ E ↦ simpStiffnessMatrix ι W freeNode δ p v r c) =
      fun v ↦ ∑ e : E, ∑ i : Fin 3, ∑ j : Fin 3,
        if ι e i = freeNode r ∧ ι e j = freeNode c then (δ + (1 - δ) * (v e) ^ p) *
          FiniteElement.PlanarTriangle.localStiffnessEntry (W e) 1 i j else 0 := by
    ext v
    simp only [simpStiffnessMatrix_def, p1DirichletStiffnessMatrix_apply, simpConductivityNat_def]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs
    · simp only [FiniteElement.PlanarTriangle.localStiffnessEntry_def,
        FiniteElement.PlanarTriangle.quadForm2_def, Matrix.smul_apply, smul_eq_mul]; ring
    · rfl
  rw [hEntry]
  refine ContDiff.sum fun e _ ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  by_cases h : ι e i = freeNode r ∧ ι e j = freeNode c
  · simp only [h, and_self, ↓reduceIte]
    exact (contDiff_const.add (contDiff_const.mul
      ((contDiff_piLp_apply 2 (i := e)).pow p))).mul contDiff_const
  · simp only [h, ↓reduceIte]; exact contDiff_const

/-- Every matrix entry of `simpEllipticOperator` is `C^∞` (`ContDiff ℝ ⊤`) on
`EuclideanSpace ℝ E`. -/
theorem contDiff_simpEllipticOperator_apply
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (δ : ℝ) (p : ℕ)
    (r c : N) :
    ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ E ↦ simpEllipticOperator ι W freeNode δ p v r c) := by
  have hEntry : (fun v : EuclideanSpace ℝ E ↦ simpEllipticOperator ι W freeNode δ p v r c) =
      fun v ↦ -simpStiffnessMatrix ι W freeNode δ p v r c := by
    ext v; rw [simpEllipticOperator_apply]
  rw [hEntry]
  exact (contDiff_simpStiffnessMatrix_apply ι W freeNode δ p r c).neg

end SimpStiffnessSmoothness

section ReducedComplianceSmoothness
variable {E N : Type*} [Fintype E] [Fintype N] [DecidableEq N]

private lemma contDiffAt_matrix_det {A : EuclideanSpace ℝ E → Matrix N N ℝ} {k : WithTop ℕ∞}
    {v₀ : EuclideanSpace ℝ E} (hA : ∀ i j : N, ContDiffAt ℝ k (fun v ↦ A v i j) v₀) :
    ContDiffAt ℝ k (fun v ↦ (A v).det) v₀ := by
  have hEq : (fun v ↦ (A v).det) =
      fun v ↦ ∑ σ : Equiv.Perm N, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : N, A v (σ i) i := by
    ext v; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul ?_
  have hProdEq : (fun v : EuclideanSpace ℝ E ↦ ∏ i : N, A v (σ i) i) =
      ∏ i : N, fun v : EuclideanSpace ℝ E ↦ A v (σ i) i := by ext v; simp [Finset.prod_apply]
  rw [hProdEq]
  exact Finset.prod_induction _ (fun g : EuclideanSpace ℝ E → ℝ ↦ ContDiffAt ℝ k g v₀)
    (fun _ _ h₁ h₂ ↦ h₁.mul h₂) contDiffAt_const fun i _ ↦ hA (σ i) i

private lemma contDiffAt_matrix_inv_apply {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {k : WithTop ℕ∞} {v₀ : EuclideanSpace ℝ E}
    (hA : ∀ i j : N, ContDiffAt ℝ k (fun v ↦ A v i j) v₀) (hUnit : IsUnit (A v₀))
    (i j : N) : ContDiffAt ℝ k (fun v ↦ (A v)⁻¹ i j) v₀ := by
  have hDet : ContDiffAt ℝ k (fun v ↦ (A v).det) v₀ := contDiffAt_matrix_det hA
  have hDetNe : (A v₀).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det (A v₀)).mp hUnit |>.ne_zero
  have hAdj : ContDiffAt ℝ k (fun v ↦ (A v).adjugate i j) v₀ := by
    have hAdjEq : (fun v ↦ (A v).adjugate i j) =
        fun v ↦ ((A v).updateRow j (Pi.single i 1)).det := by
      ext v; exact Matrix.adjugate_apply (A v) i j
    rw [hAdjEq]
    refine contDiffAt_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [contDiffAt_const]
    · simp [hr, hA r c]
  have hInvEq : (fun v ↦ (A v)⁻¹ i j) = fun v ↦ ((A v).det)⁻¹ * (A v).adjugate i j := by
    ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hInvEq]
  exact (hDet.inv hDetNe).mul hAdj

/-- Pointwise `C^k` smoothness of `reducedState A f` at `v₀` whenever `A` is entrywise `C^k` at
`v₀` and `IsUnit (A v₀)`. -/
theorem contDiffAt_reducedState {A : EuclideanSpace ℝ E → Matrix N N ℝ} {k : WithTop ℕ∞}
    {v₀ : EuclideanSpace ℝ E} (hA : ∀ i j : N, ContDiffAt ℝ k (fun v ↦ A v i j) v₀)
    (hUnit : IsUnit (A v₀)) (f : EuclideanSpace ℝ N) :
    ContDiffAt ℝ k (reducedState A f) v₀ := by
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  have hCoord : (fun v ↦ reducedState A f v i) = fun v ↦ -(∑ j : N, (A v)⁻¹ i j * f j) := by
    ext v; rw [reducedState_ofLp]; simp [Matrix.mulVec, dotProduct]
  rw [hCoord]
  exact (ContDiffAt.sum fun j _ ↦
    (contDiffAt_matrix_inv_apply hA hUnit i j).mul contDiffAt_const).neg

/-- Pointwise `C^k` smoothness of `reducedCompliance A f` at `v₀` whenever `A` is entrywise `C^k`
at `v₀` and `IsUnit (A v₀)`. -/
theorem contDiffAt_reducedCompliance {A : EuclideanSpace ℝ E → Matrix N N ℝ} {k : WithTop ℕ∞}
    {v₀ : EuclideanSpace ℝ E} (hA : ∀ i j : N, ContDiffAt ℝ k (fun v ↦ A v i j) v₀)
    (hUnit : IsUnit (A v₀)) (f : EuclideanSpace ℝ N) :
    ContDiffAt ℝ k (reducedCompliance A f) v₀ := by
  have hEq : reducedCompliance A f =
      fun v ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ N) f) (reducedState A f v) := by
    ext v; rw [reducedCompliance_def, InnerProductSpace.toDual_apply_apply]
  rw [hEq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ N) f).contDiff.contDiffAt.comp v₀
    (contDiffAt_reducedState hA hUnit f)

/-- Global `C^k` smoothness of `reducedCompliance A f` on `EuclideanSpace ℝ E` whenever `A` is
globally entrywise `C^k` and everywhere nonsingular. -/
theorem contDiff_reducedCompliance {A : EuclideanSpace ℝ E → Matrix N N ℝ} {k : WithTop ℕ∞}
    (hA : ∀ i j : N, ContDiff ℝ k (fun v ↦ A v i j)) (hUnit : ∀ v, IsUnit (A v))
    (f : EuclideanSpace ℝ N) : ContDiff ℝ k (reducedCompliance A f) :=
  contDiff_iff_contDiffAt.mpr fun v₀ ↦
    contDiffAt_reducedCompliance (fun i j ↦ (hA i j).contDiffAt) (hUnit v₀) f

end ReducedComplianceSmoothness

section UnitSquareComplianceSmoothness

/-- On the `2`-element unit-square `P_1` mesh, `reducedCompliance` of `simpStiffnessMatrix` is
`C^∞` at every `v ∈ relaxedFeasibleSet vMax` (`0 < δ ≤ 1`, `p : ℕ`). -/
theorem contDiffAt_reducedCompliance_simpStiffnessMatrix_unitSquareTwoTri
    {δ vMax : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (p : ℕ) (f : EuclideanSpace ℝ (Fin 1))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ relaxedFeasibleSet vMax) :
    ContDiffAt ℝ ⊤
      (reducedCompliance
        (simpStiffnessMatrix unitSquareTwoTriIncidence unitSquareTwoTriMesh
          unitSquareSouthEastNode δ p) f) v :=
  contDiffAt_reducedCompliance
    (fun i j ↦ (contDiff_simpStiffnessMatrix_apply _ _ _ δ p i j).contDiffAt)
    (posDef_simpStiffnessMatrix_unitSquareTwoTri hδ₀ hδ₁ p hv).isUnit f

/-- For even SIMP exponents `Even p` (such as `p = 2`) and `0 < δ ≤ 1`, `reducedCompliance` of
`simpStiffnessMatrix` on `unitSquareTwoTriMesh` is globally `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_reducedCompliance_simpStiffnessMatrix_unitSquareTwoTri_of_even
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) {p : ℕ} (hp : Even p)
    (f : EuclideanSpace ℝ (Fin 1)) :
    ContDiff ℝ ⊤
      (reducedCompliance
        (simpStiffnessMatrix unitSquareTwoTriIncidence unitSquareTwoTriMesh
          unitSquareSouthEastNode δ p) f) := by
  refine contDiff_reducedCompliance
    (fun i j ↦ contDiff_simpStiffnessMatrix_apply _ _ _ δ p i j) (fun v ↦ ?_) f
  have hκPos : 0 < simpConductivityNat δ p (v 0) := by
    rw [simpConductivityNat_def]
    exact add_pos_of_pos_of_nonneg hδ₀ (mul_nonneg (sub_nonneg.mpr hδ₁) (hp.pow_nonneg (v 0)))
  refine (Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_).isUnit
  · change (simpStiffnessMatrix _ _ _ δ p v)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_p1DirichletStiffnessMatrix _ _ _ _
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    rw [star_trivial, show x ⬝ᵥ (simpStiffnessMatrix unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode δ p v *ᵥ x) = (1 / 2) * simpConductivityNat δ p (v 0) * (x 0) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, simpStiffnessMatrix_def,
        p1DirichletStiffnessMatrix_unitSquareTwoTri_apply]; ring]; positivity

/-- On the `2`-element unit-square `P_1` mesh, `reducedCompliance` of `simpEllipticOperator` is
`C^∞` at every `v ∈ relaxedFeasibleSet vMax` (`0 < δ ≤ 1`, `p : ℕ`). -/
theorem contDiffAt_reducedCompliance_simpEllipticOperator_unitSquareTwoTri
    {δ vMax : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (p : ℕ) (f : EuclideanSpace ℝ (Fin 1))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ relaxedFeasibleSet vMax) :
    ContDiffAt ℝ ⊤
      (reducedCompliance
        (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
          unitSquareSouthEastNode δ p) f) v :=
  contDiffAt_reducedCompliance
    (fun i j ↦ (contDiff_simpEllipticOperator_apply _ _ _ δ p i j).contDiffAt)
    (isUnit_simpEllipticOperator_unitSquareTwoTri hδ₀ hδ₁ p hv) f

/-- For even SIMP exponents `Even p` (such as `p = 2`) and `0 < δ ≤ 1`, `reducedCompliance` of
`simpEllipticOperator` on `unitSquareTwoTriMesh` is globally `C^∞` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_reducedCompliance_simpEllipticOperator_unitSquareTwoTri_of_even
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) {p : ℕ} (hp : Even p)
    (f : EuclideanSpace ℝ (Fin 1)) :
    ContDiff ℝ ⊤
      (reducedCompliance
        (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
          unitSquareSouthEastNode δ p) f) := by
  refine contDiff_reducedCompliance
    (fun i j ↦ contDiff_simpEllipticOperator_apply _ _ _ δ p i j) (fun v ↦ ?_) f
  have hκPos : 0 < simpConductivityNat δ p (v 0) := by
    rw [simpConductivityNat_def]
    exact add_pos_of_pos_of_nonneg hδ₀ (mul_nonneg (sub_nonneg.mpr hδ₁) (hp.pow_nonneg (v 0)))
  have hPosDef : (-simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode δ p v).PosDef := by
    rw [neg_simpEllipticOperator]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · change (simpStiffnessMatrix _ _ _ δ p v)ᴴ = _
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact isSymm_p1DirichletStiffnessMatrix _ _ _ _
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
      rw [star_trivial, show x ⬝ᵥ (simpStiffnessMatrix unitSquareTwoTriIncidence
        unitSquareTwoTriMesh unitSquareSouthEastNode δ p v *ᵥ x) =
          (1 / 2) * simpConductivityNat δ p (v 0) * (x 0) ^ 2 by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, simpStiffnessMatrix_def,
          p1DirichletStiffnessMatrix_unitSquareTwoTri_apply]; ring]; positivity
  exact neg_neg (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
    unitSquareSouthEastNode δ p v) ▸ hPosDef.isUnit.neg

/-- Pointwise `C^∞` smoothness of `reducedCompliance` of `simpEllipticOperator` on
`unitSquareTwoTriMesh` at every `v : EuclideanSpace ℝ (Fin 2)` for even SIMP exponents `Even p`
and `0 < δ ≤ 1`. -/
theorem contDiffAt_reducedCompliance_simpEllipticOperator_unitSquareTwoTri_of_even
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) {p : ℕ} (hp : Even p)
    (f : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ ⊤
      (reducedCompliance
        (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
          unitSquareSouthEastNode δ p) f) v :=
  (contDiff_reducedCompliance_simpEllipticOperator_unitSquareTwoTri_of_even
    hδ₀ hδ₁ hp f).contDiffAt

end UnitSquareComplianceSmoothness

section CompactDomainRegularity
variable {E : Type*} [Fintype E]

/-- Every functional `φ` that is `C^1` at all points of `relaxedFeasibleSet vMax` is Lipschitz on
`relaxedFeasibleSet vMax`. -/
theorem exists_lipschitzOnWith_of_contDiffAt_relaxedFeasibleSet {φ : EuclideanSpace ℝ E → ℝ}
    {vMax : ℝ} (hφ : ∀ v ∈ relaxedFeasibleSet vMax, ContDiffAt ℝ 1 φ v) :
    ∃ Lφ : ℝ≥0, LipschitzOnWith Lφ φ (relaxedFeasibleSet vMax) := by
  have hContFDeriv : ContinuousOn (fun v ↦ ‖fderiv ℝ φ v‖) (relaxedFeasibleSet vMax) :=
    fun v hv ↦ ((hφ v hv).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_relaxedFeasibleSet vMax).image_of_continuousOn hContFDeriv
    |>.isBounded.exists_pos_norm_le
  refine ⟨⟨M, hM.1.le⟩, LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_relaxedFeasibleSet vMax).norm_image_sub_le_of_norm_fderiv_le (C := M)
    (fun z hz ↦ (hφ z hz).differentiableAt one_ne_zero)
    (fun z hz ↦ by
      have hB := hM.2 ‖fderiv ℝ φ z‖ ⟨z, hz, rfl⟩
      rw [Real.norm_eq_abs] at hB
      exact (le_abs_self _).trans hB) hv₂ hv₁

/-- Every functional `φ` that is `C^2` at all points of `relaxedFeasibleSet vMax` satisfies
`IsWeaklyConvexOn (-2 * m) (relaxedFeasibleSet vMax) φ` for some finite `m : ℝ`. -/
theorem exists_isWeaklyConvexOn_of_contDiffAt_two_relaxedFeasibleSet
    {φ : EuclideanSpace ℝ E → ℝ} {vMax : ℝ}
    (hφ : ∀ v ∈ relaxedFeasibleSet vMax, ContDiffAt ℝ 2 φ v) :
    ∃ m : ℝ, NonsmoothOptimization.IsWeaklyConvexOn (-2 * m) (relaxedFeasibleSet vMax) φ := by
  have hDiff2 : ∀ v ∈ relaxedFeasibleSet vMax, ContDiffAt ℝ 1 (fderiv ℝ φ) v :=
    fun v hv ↦ (hφ v hv).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hCont2 : ContinuousOn (fun v ↦ ‖fderiv ℝ (fderiv ℝ φ) v‖) (relaxedFeasibleSet vMax) :=
    fun v hv ↦ ((hDiff2 v hv).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
  obtain ⟨M, hM⟩ :=
    (isCompact_relaxedFeasibleSet vMax).image_of_continuousOn hCont2 |>.isBounded.exists_pos_norm_le
  have hLipFDeriv : ∀ x ∈ relaxedFeasibleSet vMax, ∀ y ∈ relaxedFeasibleSet vMax,
      ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M * ‖x - y‖ := fun x hx y hy ↦
    (convex_relaxedFeasibleSet vMax).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hDiff2 z hz).differentiableAt one_ne_zero)
      (fun z hz ↦ by
        have hB := hM.2 ‖fderiv ℝ (fderiv ℝ φ) z‖ ⟨z, hz, rfl⟩
        rw [Real.norm_eq_abs] at hB
        exact (le_abs_self _).trans hB) hy hx
  refine ⟨-(M / 2), ?_⟩
  rw [show -2 * -(M / 2) = M by ring, NonsmoothOptimization.isWeaklyConvexOn_iff]
  refine ⟨convex_relaxedFeasibleSet vMax, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let ψ : ℝ → ℝ := fun t ↦ φ (y + t • (x - y)) + (M / 2) * ‖y + t • (x - y)‖ ^ 2
  have hSeg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ relaxedFeasibleSet vMax := fun t ht ↦ by
    rw [show y + t • (x - y) = t • x + (1 - t) • y by rw [sub_smul, one_smul, smul_sub]; abel]
    exact (convex_relaxedFeasibleSet vMax) hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have hDeriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ ((fderiv ℝ φ (y + t • (x - y))) (x - y) +
        M * ⟪y + t • (x - y), x - y⟫_ℝ) t := fun t ht ↦ by
    set z := y + t • (x - y)
    have hLine : HasDerivAt (fun r : ℝ ↦ y + r • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have h1 : HasDerivAt (fun r : ℝ ↦ φ (y + r • (x - y))) ((fderiv ℝ φ z) (x - y)) t :=
      ((hφ z (hSeg t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hLine
    have h2 : HasDerivAt (fun r : ℝ ↦ (M / 2) * ‖y + r • (x - y)‖ ^ 2)
        ((M / 2) * (((2 : ℕ) • innerSL ℝ z) (x - y))) t :=
      (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.comp_hasDerivAt t hLine).const_mul (M / 2))
    have hApp : ((2 : ℕ) • innerSL ℝ z) (x - y) = 2 * ⟪z, x - y⟫_ℝ := by
      rw [two_smul, add_apply, innerSL_apply_apply]; ring
    exact (h1.add h2).congr_deriv (by rw [hApp]; ring)
  have hMono : MonotoneOn (deriv ψ) (Icc 0 1) := fun s hs t ht hst ↦ by
    rw [(hDeriv s hs).deriv, (hDeriv t ht).deriv]
    set zs := y + s • (x - y); set zt := y + t • (x - y)
    have hDiffZ : zt - zs = (t - s) • (x - y) := by simp only [zs, zt]; module
    have hLipZ : ‖(fderiv ℝ φ zt - fderiv ℝ φ zs) (x - y)‖ ≤ M * (t - s) * ‖x - y‖ ^ 2 := by
      calc ‖(fderiv ℝ φ zt - fderiv ℝ φ zs) (x - y)‖
          ≤ ‖fderiv ℝ φ zt - fderiv ℝ φ zs‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖zt - zs‖) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (hLipFDeriv zt (hSeg t ht) zs (hSeg s hs)) (norm_nonneg _)
        _ = M * (t - s) * ‖x - y‖ ^ 2 := by
            rw [hDiffZ, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst)]; ring
    have hLower :
        -(M * (t - s) * ‖x - y‖ ^ 2) ≤ (fderiv ℝ φ zt) (x - y) - (fderiv ℝ φ zs) (x - y) := by
      have hAbs := (neg_le_abs _).trans
        (by simpa only [Real.norm_eq_abs, sub_apply] using hLipZ)
      linarith
    have hInnerDiff : M * ⟪zt, x - y⟫_ℝ - M * ⟪zs, x - y⟫_ℝ = M * (t - s) * ‖x - y‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, hDiffZ, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    linarith
  have hConvψ : ConvexOn ℝ (Icc 0 1) ψ :=
    (hMono.mono interior_subset).convexOn_of_deriv (convex_Icc 0 1)
      (fun t ht ↦ (hDeriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  have hEval := hConvψ.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hb ha (by linarith)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hEval
  have hCombo : y + a • (x - y) = a • x + b • y := by
    rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel
  dsimp only [ψ] at hEval
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, hCombo] at hEval
  linarith

end CompactDomainRegularity
end BlockRegularity

end Papers.arxiv_2509_19888
