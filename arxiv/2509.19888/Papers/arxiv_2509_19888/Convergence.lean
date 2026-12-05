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

public import Papers.arxiv_2509_19888.FunnelADMM

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Penalty Subproblem Localization and Asymptotic Convergence of Funnel ADMM

High-penalty localization of the continuous and discrete ADMM subproblems (Claims 1 and 2), uniform
one-cycle binary-anchor recovery, large-initial-penalty one-step acceptance and stopping, asymptotic
primal consensus convergence (`‖w^{(j)} - v^{(j)}‖² → 0`), finite-iteration termination under
positive stopping tolerance, specialization to the planar $P_1$ SIMP finite element compliance under
`simpEllipticOperator` (`A(v) = -K(v)`), and concrete non-degenerate intended-domain witnesses on
`EuclideanSpace ℝ (Fin 2)` from Harsh Choudhary, Sven Leyffer, and Dominic Yang, *"An Alternating
Direction Method of Multipliers for Topology Optimization"* (`arXiv:2509.19888v2`).

## Main declarations

- **High-penalty continuous subproblem localization (Claim 1)**:
  `Papers.arxiv_2509_19888.lagrangianNonQuadTerm`,
  `Papers.arxiv_2509_19888.lagrangianNonQuadTerm_self`,
  `Papers.arxiv_2509_19888.augLagrangianRed_eq_lagrangianNonQuadTerm_add_quad`,
  `Papers.arxiv_2509_19888.augLagrangianRed_self_eq_lagrangianNonQuadTerm_self`,
  `Papers.arxiv_2509_19888.lagrangianNonQuadTerm_ge_quad_of_isWeaklyConvexOn`,
  `Papers.arxiv_2509_19888.augLagrangianRed_ge_quad_lower_bound`,
  `Papers.arxiv_2509_19888.augLagrangianRed_sub_self_ge_quad`,
  `Papers.arxiv_2509_19888.augLagrangianRed_gt_self_of_norm_sub_gt`,
  `Papers.arxiv_2509_19888.norm_sub_le_of_isContRedSubprobOpt_quad_lower`,
  `Papers.arxiv_2509_19888.norm_sub_le_of_isContRedSubprobOpt_isWeaklyConvexOn`,
  `Papers.arxiv_2509_19888.exists_rho_norm_sub_lt_of_contDiffAt_two`,
  `Papers.arxiv_2509_19888.exists_rho_norm_sub_lt_of_isContRedSubprobOpt`,
  `Papers.arxiv_2509_19888.exists_rho_norm_sub_lt_of_isContSubprobOpt`.
- **High-penalty discrete subproblem distance minimization (Claim 2) and one-cycle recovery**:
  `Papers.arxiv_2509_19888.exists_min_norm_sub_sq_discreteFeasibleSet`,
  `Papers.arxiv_2509_19888.exists_rho_isDiscSubprobOpt_minimizes_norm_sub_sq`,
  `Papers.arxiv_2509_19888.isDiscSubprobOpt_eq_of_norm_sub_le_quarter`,
  `Papers.arxiv_2509_19888.exists_rho_isContRedSubprobOpt_and_isDiscSubprobOpt_eq_self`.
- **Asymptotic primal consensus convergence and finite stopping**:
  `Papers.arxiv_2509_19888.tendsto_infeasibility_zero_of_bddAbove_rho`,
  `Papers.arxiv_2509_19888.infinite_accepted_steps_of_isFunnelADMMRun`,
  `Papers.arxiv_2509_19888.tendsto_infeasibility_zero_of_isFunnelADMMRun`,
  `Papers.arxiv_2509_19888.tendsto_infeasibility_zero_of_uniform_beta_funnel`,
  `Papers.arxiv_2509_19888.tendsto_norm_sub_zero_of_isFunnelADMMRun`,
  `Papers.arxiv_2509_19888.exists_isFunnelADMMStopped_of_isFunnelADMMRun`,
  `Papers.arxiv_2509_19888.exists_rho_first_step_accepted_and_stopped`,
  `Papers.arxiv_2509_19888.tendsto_infeasibility_zero_simpEllipticOperator_unitSquareTwoTri`.
- **Concrete intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `Papers.arxiv_2509_19888.exists_nondegenerate_isFunnelADMMRun_unitSquareTwoTri`,
  `Papers.arxiv_2509_19888.exists_nondegenerate_isFunnelADMMRun_uniform_beta_funnel`,
  `Papers.arxiv_2509_19888.exists_isFunnelADMMRun_not_uniform_beta_funnel`.

## Source correspondence

Anchored to `sn-article.tex` (`v2`):
- Appendix, Claim 1 and `\eqref{eq:lagr_param}`–`\eqref{eq:lagr_quad}` (lines 435–513; Claim 1 on
  `\eqref{eq:subprob1}` at lines 453–455): `lagrangianNonQuadTerm`,
  `augLagrangianRed_eq_lagrangianNonQuadTerm_add_quad`,
  `augLagrangianRed_self_eq_lagrangianNonQuadTerm_self`,
  `lagrangianNonQuadTerm_ge_quad_of_isWeaklyConvexOn`, `augLagrangianRed_ge_quad_lower_bound`,
  `augLagrangianRed_sub_self_ge_quad`, `augLagrangianRed_gt_self_of_norm_sub_gt`,
  `norm_sub_le_of_isContRedSubprobOpt_quad_lower`,
  `norm_sub_le_of_isContRedSubprobOpt_isWeaklyConvexOn`,
  `exists_rho_norm_sub_lt_of_contDiffAt_two`,
  `exists_rho_norm_sub_lt_of_isContRedSubprobOpt`,
  `exists_rho_norm_sub_lt_of_isContSubprobOpt`.
- Appendix, Claim 2 (lines 515–561):
  `exists_min_norm_sub_sq_discreteFeasibleSet`,
  `exists_rho_isDiscSubprobOpt_minimizes_norm_sub_sq`,
  `isDiscSubprobOpt_eq_of_norm_sub_le_quarter`,
  `exists_rho_isContRedSubprobOpt_and_isDiscSubprobOpt_eq_self`.
- Appendix, Theorem 1 (`\label{thm:conv_iters}`, lines 411–430, 615), Algorithm 1 stopping rule
  (line 312, `\delta(E)`), and Section 3 large-initial-penalty note (line 342):
  `tendsto_infeasibility_zero_of_bddAbove_rho`,
  `infinite_accepted_steps_of_isFunnelADMMRun`, `tendsto_infeasibility_zero_of_isFunnelADMMRun`,
  `tendsto_infeasibility_zero_of_uniform_beta_funnel`,
  `tendsto_norm_sub_zero_of_isFunnelADMMRun`, `exists_isFunnelADMMStopped_of_isFunnelADMMRun`,
  `exists_rho_first_step_accepted_and_stopped`,
  `tendsto_infeasibility_zero_simpEllipticOperator_unitSquareTwoTri`,
  `exists_nondegenerate_isFunnelADMMRun_unitSquareTwoTri`,
  `exists_nondegenerate_isFunnelADMMRun_uniform_beta_funnel`.

## Formalization notes

- **Uniform sub-`β τ^{(j)}` and `ℒ^{(j)}` lower-bound hypotheses in Theorem 1 (`sn-article.tex`,
  v2, lines 411–419, 615)**: line 412 assumes `‖w^{(j+n)} - v^{(j+n)}‖_2^2 ≤ β τ^{(j)}` for all
  `j, n ∈ ℕ` and lower-boundedness of `{ℒ^{(j)}}`, where the two-index bound need not hold at
  `n = 0` when `1 < γ < 1 / β` and `‖w^{(0)} - v^{(0)}‖_2^2 ≥ 1`
  (`exists_isFunnelADMMRun_not_uniform_beta_funnel`), and line 615 writes `ρ → +∞` in place of
  `j → +∞` (line 418). Along any run `IsFunnelADMMRun` with `φ` continuous on
  `relaxedFeasibleSet vMax`, Claims 1 and 2 rule out eventually-all-rejected tails so infinitely
  many steps are accepted (`infinite_accepted_steps_of_isFunnelADMMRun`), rendering both
  `BddBelow {ℒ^{(j)}}` and `‖w^{(j+n)} - v^{(j+n)}‖_2^2 ≤ β τ^{(j)}` mathematically redundant.
  Accordingly, `tendsto_infeasibility_zero_of_isFunnelADMMRun` drops both extra assumptions, and
  `tendsto_infeasibility_zero_of_uniform_beta_funnel` retains only `hUniform` (without an unused
  `BddBelow` binder) while `exists_nondegenerate_isFunnelADMMRun_uniform_beta_funnel` non-vacuously
  inhabits `IsFunnelADMMRun`, `hUniform`, and `BddBelow {ℒ^{(j)}}` on the `P_1` SIMP model.
- **Appendix Claim 1 and Claim 2 notation conventions (`sn-article.tex`, v2, lines 462, 493, 513,
  545, 550, 553–560)**: line 462 omits the `1/2` factor on the quadratic Taylor term (modeled via
  `m * ‖v - w̄‖^2` matching `\eqref{eq:lagr_fin_v}` and `\eqref{eq:lagr_quad}` and bridged to
  `NonsmoothOptimization.IsWeaklyConvexOn (-2 * m)`), line 493 defines
  `\mathcal{B}_\varepsilon(\bw)` writing `\bw \in \{0, 1\}^{|E|}` for `\bv` and `(\rho/2 + c)` for
  `m + \rho/2`, line 513 writes `\rho / 2 + c` for `m + \rho / 2`, line 545 writes `\|w - v\|^2`
  for `\|w - v^*\|^2`, line 550 writes `+\rho \lambda(w - v^*)` for `+\lambda(w - v^*)`, and lines
  553–560 reverse the sign of `\bar{G}` (upper-bounding `G(w^*) - G(w)` instead of
  `G(w) - G(w^*)`) and write `\rho \ge 2 \bar{G} / m` where taking `\rho` strictly above
  `2 \bar{G} / m` excludes ties with non-minimizers
  (`exists_rho_isDiscSubprobOpt_minimizes_norm_sub_sq`).
-/

@[expose] public section

namespace Papers.arxiv_2509_19888

open Optimization Filter Set
open scoped Gradient InnerProductSpace NNReal Topology

/-! ### 1. High-Penalty Continuous Subproblem Localization (Claim 1) -/

section ClaimOne
variable {E : Type*} [Fintype E]

/-- Non-quadratic part `F_w(v) = φ(v) + discreteTV α adj s w + ⟪lam, w - v⟫_ℝ` of the reduced
augmented Lagrangian. -/
noncomputable def lagrangianNonQuadTerm (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (lam w v : EuclideanSpace ℝ E) : ℝ :=
  φ v + discreteTV α adj s w + ⟪lam, w - v⟫_ℝ
lemma lagrangianNonQuadTerm_def (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (lam w v : EuclideanSpace ℝ E) :
    lagrangianNonQuadTerm φ α adj s lam w v =
      φ v + discreteTV α adj s w + ⟪lam, w - v⟫_ℝ := rfl
@[simp, grind =] lemma lagrangianNonQuadTerm_apply (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (lam w v : EuclideanSpace ℝ E) :
    lagrangianNonQuadTerm φ α adj s lam w v =
      φ v + discreteTV α adj s w + ⟪lam, w - v⟫_ℝ := rfl

/-- At consensus `v = w`, `lagrangianNonQuadTerm` equals `φ w + discreteTV α adj s w`. -/
theorem lagrangianNonQuadTerm_self (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) (lam w : EuclideanSpace ℝ E) :
    lagrangianNonQuadTerm φ α adj s lam w w = φ w + discreteTV α adj s w := by simp

/-- Decomposition `ℒ(v, w, λ) = F_w(v) + (ρ / 2) * ‖w - v‖²` of `augLagrangianRed`. -/
theorem augLagrangianRed_eq_lagrangianNonQuadTerm_add_quad (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (v w lam : EuclideanSpace ℝ E) :
    augLagrangianRed φ α adj s ρ v w lam =
      lagrangianNonQuadTerm φ α adj s lam w v + (ρ / 2) * ‖w - v‖ ^ 2 := by
  rw [augLagrangianRed_def, lagrangianNonQuadTerm_def]

/-- At consensus `v = w`, `augLagrangianRed` equals `lagrangianNonQuadTerm` at `w`. -/
theorem augLagrangianRed_self_eq_lagrangianNonQuadTerm_self (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (w lam : EuclideanSpace ℝ E) :
    augLagrangianRed φ α adj s ρ w w lam = lagrangianNonQuadTerm φ α adj s lam w w := by
  rw [augLagrangianRed_eq_lagrangianNonQuadTerm_add_quad]; simp

/-- Bridge from `IsWeaklyConvexOn (-2 * m)` and `HasGradientAt φ gradφ wBar` to the quadratic lower
bound for `lagrangianNonQuadTerm` with gradient `gradφ - lamBar`. -/
theorem lagrangianNonQuadTerm_ge_quad_of_isWeaklyConvexOn {φ : EuclideanSpace ℝ E → ℝ}
    {m vMax : ℝ} {wBar gradφ : EuclideanSpace ℝ E}
    (hWC : NonsmoothOptimization.IsWeaklyConvexOn (-2 * m) (relaxedFeasibleSet vMax) φ)
    (hwBar : wBar ∈ relaxedFeasibleSet vMax) (hGrad : HasGradientAt φ gradφ wBar)
    (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (lamBar : EuclideanSpace ℝ E)
    {v : EuclideanSpace ℝ E} (hv : v ∈ relaxedFeasibleSet vMax) :
    lagrangianNonQuadTerm φ α adj s lamBar wBar wBar + ⟪gradφ - lamBar, v - wBar⟫_ℝ +
        m * ‖v - wBar‖ ^ 2 ≤
      lagrangianNonQuadTerm φ α adj s lamBar wBar v := by
  have hConv := NonsmoothOptimization.isWeaklyConvexOn_iff.mp hWC
  let g : ℝ → ℝ := fun t ↦ φ (wBar + t • (v - wBar)) - m * ‖wBar + t • (v - wBar)‖ ^ 2
  have hLine : HasDerivAt (fun t : ℝ ↦ wBar + t • (v - wBar)) (v - wBar) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - wBar)).const_add wBar
  have hGrad0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ E) gradφ)
      (wBar + (0 : ℝ) • (v - wBar)) := by
    simpa only [zero_smul, add_zero] using hGrad.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ φ (wBar + t • (v - wBar)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ E) gradφ) (v - wBar)) (0 : ℝ) :=
    hGrad0.comp_hasDerivAt (0 : ℝ) hLine
  have h2 : HasDerivAt (fun t : ℝ ↦ m * ‖wBar + t • (v - wBar)‖ ^ 2)
      (2 * m * ⟪wBar, v - wBar⟫_ℝ) (0 : ℝ) := by
    have hExpand : (fun t : ℝ ↦ m * ‖wBar + t • (v - wBar)‖ ^ 2) =
        fun t ↦ m * ‖wBar‖ ^ 2 + t * (2 * m * ⟪wBar, v - wBar⟫_ℝ) +
          t ^ 2 * (m * ‖v - wBar‖ ^ 2) := by
      ext t
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hExpand]
    have hLin : HasDerivAt (fun t : ℝ ↦ t * (2 * m * ⟪wBar, v - wBar⟫_ℝ))
        (1 * (2 * m * ⟪wBar, v - wBar⟫_ℝ)) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).mul_const _
    have hQuad : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (m * ‖v - wBar‖ ^ 2))
        (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * (m * ‖v - wBar‖ ^ 2)) (0 : ℝ) :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
    exact (((hasDerivAt_const (0 : ℝ) (m * ‖wBar‖ ^ 2)).add hLin).add hQuad).congr_deriv (by ring)
  have hDerivG : HasDerivAt g (⟪gradφ, v - wBar⟫_ℝ - 2 * m * ⟪wBar, v - wBar⟫_ℝ) (0 : ℝ) :=
    (h1.sub h2).congr_deriv (by rw [InnerProductSpace.toDual_apply_apply])
  have hSlopeLe : ∀ t ∈ Ioo (0 : ℝ) 1, (g t - g 0) / t ≤ g 1 - g 0 := fun t ht ↦ by
    have hSec := hConv.2 hv hwBar ht.1.le (sub_nonneg.mpr ht.2.le) (by ring)
    simp only [smul_eq_mul, show (-2 * m) / 2 = -m by ring] at hSec
    have hCombo : t • v + (1 - t) • wBar = wBar + t • (v - wBar) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hCombo] at hSec
    have hgt : g t ≤ t * g 1 + (1 - t) * g 0 := by
      simpa [g, sub_eq_add_neg, mul_comm m] using hSec
    rw [div_le_iff₀ ht.1]; nlinarith
  have hTendSlope : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (nhdsWithin 0 (Ioo 0 1))
      (nhds (⟪gradφ, v - wBar⟫_ℝ - 2 * m * ⟪wBar, v - wBar⟫_ℝ)) :=
    (hDerivG.tendsto_slope_zero_right.mono_left
      (nhdsWithin_mono 0 Ioo_subset_Ioi_self)).congr fun t ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  have hNeBot : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  have hLimLe : ⟪gradφ, v - wBar⟫_ℝ - 2 * m * ⟪wBar, v - wBar⟫_ℝ ≤ g 1 - g 0 :=
    le_of_tendsto hTendSlope (eventually_nhdsWithin_of_forall hSlopeLe)
  have hNormId : m * (‖v‖ ^ 2 - ‖wBar‖ ^ 2 - 2 * ⟪wBar, v - wBar⟫_ℝ) = m * ‖v - wBar‖ ^ 2 :=
    congrArg (m * ·) <| by
      have hAdd := norm_add_sq_real wBar (v - wBar)
      rw [add_sub_cancel] at hAdd; linarith
  have hφBound : φ wBar + ⟪gradφ, v - wBar⟫_ℝ + m * ‖v - wBar‖ ^ 2 ≤ φ v := by
    simp only [g, zero_smul, add_zero, one_smul, add_sub_cancel] at hLimLe
    linarith [hNormId]
  rw [lagrangianNonQuadTerm_def, lagrangianNonQuadTerm_def, sub_self, inner_zero_right, add_zero,
    inner_sub_left, show wBar - v = -(v - wBar) by abel, inner_neg_right]
  linarith

/-- Cauchy–Schwarz quadratic lower bound on `augLagrangianRed` given a quadratic lower bound on
`lagrangianNonQuadTerm`. -/
theorem augLagrangianRed_ge_quad_lower_bound {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {m ρ : ℝ}
    {wBar lamBar gradFw v : EuclideanSpace ℝ E}
    (hFw : lagrangianNonQuadTerm φ α adj s lamBar wBar wBar + ⟪gradFw, v - wBar⟫_ℝ +
        m * ‖v - wBar‖ ^ 2 ≤ lagrangianNonQuadTerm φ α adj s lamBar wBar v) :
    lagrangianNonQuadTerm φ α adj s lamBar wBar wBar - ‖gradFw‖ * ‖v - wBar‖ +
        (m + ρ / 2) * ‖v - wBar‖ ^ 2 ≤
      augLagrangianRed φ α adj s ρ v wBar lamBar := by
  rw [augLagrangianRed_eq_lagrangianNonQuadTerm_add_quad, norm_sub_rev wBar v]
  have hCS : -‖gradFw‖ * ‖v - wBar‖ ≤ ⟪gradFw, v - wBar⟫_ℝ := by
    rw [neg_mul]; exact neg_le_of_abs_le (abs_real_inner_le_norm gradFw (v - wBar))
  nlinarith

/-- Quadratic lower bound on the augmented Lagrangian difference
`augLagrangianRed φ α adj s ρ vStar wBar lamBar - augLagrangianRed φ α adj s ρ wBar wBar lamBar`. -/
theorem augLagrangianRed_sub_self_ge_quad {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {m ρ : ℝ}
    {wBar lamBar gradFw vStar : EuclideanSpace ℝ E}
    (hFw : lagrangianNonQuadTerm φ α adj s lamBar wBar wBar + ⟪gradFw, vStar - wBar⟫_ℝ +
        m * ‖vStar - wBar‖ ^ 2 ≤ lagrangianNonQuadTerm φ α adj s lamBar wBar vStar) :
    -‖gradFw‖ * ‖vStar - wBar‖ + (m + ρ / 2) * ‖vStar - wBar‖ ^ 2 ≤
      augLagrangianRed φ α adj s ρ vStar wBar lamBar -
        augLagrangianRed φ α adj s ρ wBar wBar lamBar := by
  rw [augLagrangianRed_self_eq_lagrangianNonQuadTerm_self]
  linarith [augLagrangianRed_ge_quad_lower_bound (ρ := ρ) hFw]

/-- Outside the closed ball of radius `‖gradFw‖ / (m + ρ / 2)` (`0 < m + ρ / 2`),
`augLagrangianRed` strictly exceeds its consensus value at `wBar`. -/
theorem augLagrangianRed_gt_self_of_norm_sub_gt {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {m ρ : ℝ}
    {wBar lamBar gradFw v : EuclideanSpace ℝ E} (hCurv : 0 < m + ρ / 2)
    (hFw : lagrangianNonQuadTerm φ α adj s lamBar wBar wBar + ⟪gradFw, v - wBar⟫_ℝ +
        m * ‖v - wBar‖ ^ 2 ≤ lagrangianNonQuadTerm φ α adj s lamBar wBar v)
    (hOut : ‖gradFw‖ / (m + ρ / 2) < ‖v - wBar‖) :
    augLagrangianRed φ α adj s ρ wBar wBar lamBar <
      augLagrangianRed φ α adj s ρ v wBar lamBar := by
  have hNormPos : 0 < ‖v - wBar‖ := (div_nonneg (norm_nonneg _) hCurv.le).trans_lt hOut
  have hMul : ‖gradFw‖ < ‖v - wBar‖ * (m + ρ / 2) := (div_lt_iff₀ hCurv).mp hOut
  have hPosQuad : 0 < -‖gradFw‖ * ‖v - wBar‖ + (m + ρ / 2) * ‖v - wBar‖ ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right hMul hNormPos]
  linarith [augLagrangianRed_sub_self_ge_quad (ρ := ρ) hFw]

/-- Hessian-ball localization of optimal solutions `vStar` to `Cont(v; wBar, lamBar)`: whenever
`wBar ∈ relaxedFeasibleSet vMax`, `0 < m + ρ / 2`, and the quadratic lower bound holds at `vStar`,
`‖vStar - wBar‖ ≤ ‖gradFw‖ / (m + ρ / 2)`. -/
theorem norm_sub_le_of_isContRedSubprobOpt_quad_lower {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax m ρ : ℝ}
    {wBar lamBar gradFw vStar : EuclideanSpace ℝ E}
    (hwBar : wBar ∈ relaxedFeasibleSet vMax)
    (hOpt : IsContRedSubprobOpt φ vMax ρ wBar lamBar vStar) (hCurv : 0 < m + ρ / 2)
    (hFw : lagrangianNonQuadTerm φ α adj s lamBar wBar wBar + ⟪gradFw, vStar - wBar⟫_ℝ +
        m * ‖vStar - wBar‖ ^ 2 ≤ lagrangianNonQuadTerm φ α adj s lamBar wBar vStar) :
    ‖vStar - wBar‖ ≤ ‖gradFw‖ / (m + ρ / 2) := by
  by_contra hGt
  push Not at hGt
  have hLt := augLagrangianRed_gt_self_of_norm_sub_gt hCurv hFw hGt
  have hLe := ((isContRedSubprobOpt_iff_augLagrangianRed_le φ α adj s vMax ρ wBar lamBar
    vStar).mp hOpt).2 wBar hwBar
  linarith

/-- Hessian-ball localization under `IsWeaklyConvexOn (-2 * m)` and `HasGradientAt φ gradφ wBar`:
for `0 < m + ρ / 2`, every optimal solution `vStar` of `Cont(v; wBar, lamBar)` satisfies
`‖vStar - wBar‖ ≤ ‖gradφ - lamBar‖ / (m + ρ / 2)`. -/
theorem norm_sub_le_of_isContRedSubprobOpt_isWeaklyConvexOn {φ : EuclideanSpace ℝ E → ℝ}
    {vMax m ρ : ℝ} {wBar lamBar gradφ vStar : EuclideanSpace ℝ E}
    (hWC : NonsmoothOptimization.IsWeaklyConvexOn (-2 * m) (relaxedFeasibleSet vMax) φ)
    (hwBar : wBar ∈ relaxedFeasibleSet vMax) (hGrad : HasGradientAt φ gradφ wBar)
    (hOpt : IsContRedSubprobOpt φ vMax ρ wBar lamBar vStar) (hCurv : 0 < m + ρ / 2) :
    ‖vStar - wBar‖ ≤ ‖gradφ - lamBar‖ / (m + ρ / 2) :=
  norm_sub_le_of_isContRedSubprobOpt_quad_lower (α := 0) (adj := fun _ ↦ ∅) (s := fun _ _ ↦ 0)
    hwBar hOpt hCurv
    (lagrangianNonQuadTerm_ge_quad_of_isWeaklyConvexOn hWC hwBar hGrad 0 (fun _ ↦ ∅)
      (fun _ _ ↦ 0) lamBar (isContRedSubprobOpt_iff.mp hOpt).1)

/-- Second-order Taylor / Hessian-ball proof of Claim 1 (`sn-article.tex`, lines 453–513):
when `φ` is `C^2` (`ContDiffAt ℝ 2`) on `relaxedFeasibleSet vMax` and `wBar ∈ relaxedFeasibleSet
vMax`, `exists_isWeaklyConvexOn_of_contDiffAt_two_relaxedFeasibleSet` produces a finite lower
curvature bound `m` and `norm_sub_le_of_isContRedSubprobOpt_isWeaklyConvexOn` bounds
`‖vStar - wBar‖ ≤ ‖∇ φ wBar - lamBar‖ / (m + ρ / 2)`, giving `‖vStar - wBar‖ < ε` for all
sufficiently large `ρ ≥ ρBar`. -/
theorem exists_rho_norm_sub_lt_of_contDiffAt_two {φ : EuclideanSpace ℝ E → ℝ} {vMax : ℝ}
    (hφ : ∀ v ∈ relaxedFeasibleSet vMax, ContDiffAt ℝ 2 φ v) {wBar : EuclideanSpace ℝ E}
    (hwBar : wBar ∈ relaxedFeasibleSet vMax) (lamBar : EuclideanSpace ℝ E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρBar > (0 : ℝ), ∀ ρ ≥ ρBar, ∀ vStar : EuclideanSpace ℝ E,
      IsContRedSubprobOpt φ vMax ρ wBar lamBar vStar → ‖vStar - wBar‖ < ε := by
  obtain ⟨m, hWC⟩ := exists_isWeaklyConvexOn_of_contDiffAt_two_relaxedFeasibleSet hφ
  have hGrad : HasGradientAt φ (∇ φ wBar) wBar :=
    ((hφ wBar hwBar).differentiableAt (by norm_num)).hasGradientAt
  let ρBar : ℝ := max 1 (2 * (|m| + (‖∇ φ wBar - lamBar‖ + 1) / ε))
  refine ⟨ρBar, lt_of_lt_of_le one_pos (le_max_left _ _), fun ρ hρ vStar hOpt ↦ ?_⟩
  have hBound1 : 2 * (|m| + (‖∇ φ wBar - lamBar‖ + 1) / ε) ≤ ρ :=
    (le_max_right _ _).trans hρ
  have hCurvPos : 0 < m + ρ / 2 := by
    have hAbs : -m ≤ |m| := neg_le_abs m
    have hDivPos : 0 < (‖∇ φ wBar - lamBar‖ + 1) / ε := by positivity
    linarith
  have hBall := norm_sub_le_of_isContRedSubprobOpt_isWeaklyConvexOn hWC hwBar hGrad hOpt hCurvPos
  have hEpsGt : (‖∇ φ wBar - lamBar‖ + 1) / ε ≤ m + ρ / 2 := by
    have hAbs : -m ≤ |m| := neg_le_abs m
    linarith
  have hNumLt : ‖∇ φ wBar - lamBar‖ < ε * (m + ρ / 2) := by
    have h1 : ‖∇ φ wBar - lamBar‖ + 1 ≤ (m + ρ / 2) * ε := (div_le_iff₀ hε).mp hEpsGt
    linarith
  exact hBall.trans_lt ((div_lt_iff₀ hCurvPos).mpr (by linarith))

/-- High-penalty concentration for the continuous ADMM subproblem without differentiability
assumptions: for any `wBar ∈ relaxedFeasibleSet vMax`, continuous `φ` on `relaxedFeasibleSet vMax`,
fixed `lamBar`, and `0 < ε`, there exists `ρBar > 0` such that for all `ρ ≥ ρBar`, every minimizer
`vStar` of `Cont(v; wBar, lamBar)` satisfies `‖vStar - wBar‖ < ε`. -/
theorem exists_rho_norm_sub_lt_of_isContRedSubprobOpt {φ : EuclideanSpace ℝ E → ℝ} {vMax : ℝ}
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax)) {wBar : EuclideanSpace ℝ E}
    (hwBar : wBar ∈ relaxedFeasibleSet vMax) (lamBar : EuclideanSpace ℝ E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρBar > (0 : ℝ), ∀ ρ ≥ ρBar, ∀ vStar : EuclideanSpace ℝ E,
      IsContRedSubprobOpt φ vMax ρ wBar lamBar vStar → ‖vStar - wBar‖ < ε := by
  obtain ⟨M, hM⟩ :=
    (isCompact_relaxedFeasibleSet vMax).image_of_continuousOn hφ |>.isBounded.exists_pos_norm_le
  let diamBound : ℝ := 2 * Real.sqrt (Fintype.card E)
  let C : ℝ := 2 * M + ‖lamBar‖ * diamBound
  let ρBar : ℝ := max 1 ((2 * C + 1) / ε ^ 2)
  refine ⟨ρBar, lt_of_lt_of_le one_pos (le_max_left _ _), fun ρ hρ vStar hOpt ↦ ?_⟩
  have hρPos : 0 < ρ := (lt_of_lt_of_le one_pos (le_max_left _ _)).trans_le hρ
  obtain ⟨hvStar, hMin⟩ := isContRedSubprobOpt_iff.mp hOpt
  have hLe := hMin wBar hwBar
  rw [contSubprobRedObj_def, contSubprobRedObj_def, sub_self, inner_zero_right, norm_zero] at hLe
  have hDiam : ‖wBar - vStar‖ ≤ diamBound := by
    have hwN := norm_le_sqrt_card_of_isRelaxedControl hwBar.1
    have hvN := norm_le_sqrt_card_of_isRelaxedControl hvStar.1
    calc ‖wBar - vStar‖ ≤ ‖wBar‖ + ‖vStar‖ := norm_sub_le _ _
      _ ≤ 2 * Real.sqrt (Fintype.card E) := by linarith
  have hφw : |φ wBar| ≤ M := by simpa [Real.norm_eq_abs] using hM.2 _ ⟨wBar, hwBar, rfl⟩
  have hφv : |φ vStar| ≤ M := by simpa [Real.norm_eq_abs] using hM.2 _ ⟨vStar, hvStar, rfl⟩
  have hInner : -⟪lamBar, wBar - vStar⟫_ℝ ≤ ‖lamBar‖ * diamBound :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hDiam (norm_nonneg _)))
  have hQuadLe : (ρ / 2) * ‖vStar - wBar‖ ^ 2 ≤ C := by
    rw [norm_sub_rev]
    linarith [le_abs_self (φ wBar), neg_abs_le (φ vStar)]
  have hMulε : 2 * C + 1 ≤ ρ * ε ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hε)).mp ((le_max_right _ _).trans hρ)
  have hSqLt : ‖vStar - wBar‖ ^ 2 < ε ^ 2 :=
    lt_of_mul_lt_mul_left (by linarith : ρ * ‖vStar - wBar‖ ^ 2 < ρ * ε ^ 2) hρPos.le
  nlinarith [norm_nonneg (vStar - wBar)]

/-- State-explicit Claim 1 directly on the PDE-constrained continuous ADMM subproblem
`\eqref{eq:subprob1}` (`sn-article.tex`, lines 453–455): whenever `A` is continuous and invertible
on `relaxedFeasibleSet vMax`, `wBar ∈ relaxedFeasibleSet vMax`, and `0 < ε`, there exists
`ρBar > 0` such that for all `ρ ≥ ρBar`, every optimal state-control pair `(uStar, vStar)` of
`IsContSubprobOpt` satisfies `‖vStar - wBar‖ < ε`. -/
theorem exists_rho_norm_sub_lt_of_isContSubprobOpt {N : Type*} [Fintype N] [DecidableEq N]
    {A : EuclideanSpace ℝ E → Matrix N N ℝ} (f : EuclideanSpace ℝ N) {vMax : ℝ}
    (hCont : ContinuousOn A (relaxedFeasibleSet vMax))
    (hUnit : ∀ v ∈ relaxedFeasibleSet vMax, IsUnit (A v)) {wBar : EuclideanSpace ℝ E}
    (hwBar : wBar ∈ relaxedFeasibleSet vMax) (lamBar : EuclideanSpace ℝ E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρBar > (0 : ℝ), ∀ ρ ≥ ρBar, ∀ (uStar : EuclideanSpace ℝ N) (vStar : EuclideanSpace ℝ E),
      IsContSubprobOpt A f vMax ρ wBar lamBar uStar vStar → ‖vStar - wBar‖ < ε := by
  obtain ⟨ρBar, hρBarPos, hRed⟩ :=
    exists_rho_norm_sub_lt_of_isContRedSubprobOpt
      (continuousOn_reducedCompliance f hCont hUnit) hwBar lamBar hε
  exact ⟨ρBar, hρBarPos, fun ρ hρ uStar vStar hOpt ↦
    hRed ρ hρ vStar ((isContSubprobOpt_iff_isContRedSubprobOpt hUnit).mp hOpt).2⟩

end ClaimOne

/-! ### 2. High-Penalty Discrete Subproblem Localization (Claim 2) and One-Cycle Recovery -/

section ClaimTwo
variable {E : Type*} [Fintype E]

/-- Existence of a binary control in `discreteFeasibleSet vMax` minimizing `‖w - vStar‖ ^ 2`
whenever `0 ≤ vMax`. -/
theorem exists_min_norm_sub_sq_discreteFeasibleSet {vMax : ℝ} (hvMax : 0 ≤ vMax)
    (vStar : EuclideanSpace ℝ E) :
    ∃ wMin ∈ discreteFeasibleSet vMax,
      ∀ w ∈ discreteFeasibleSet vMax, ‖wMin - vStar‖ ^ 2 ≤ ‖w - vStar‖ ^ 2 := by
  let F := (finite_discreteFeasibleSet (E := E) vMax).toFinset
  have hFne : F.Nonempty :=
    let ⟨w₀, hw₀⟩ := discreteFeasibleSet_nonempty (E := E) hvMax
    ⟨w₀, (Set.Finite.mem_toFinset _).mpr hw₀⟩
  obtain ⟨wMin, hwMinF, hwMinLe⟩ := F.exists_min_image (fun w ↦ ‖w - vStar‖ ^ 2) hFne
  exact ⟨wMin, (Set.Finite.mem_toFinset _).mp hwMinF,
    fun w hw ↦ hwMinLe w ((Set.Finite.mem_toFinset _).mpr hw)⟩

/-- High-penalty distance minimization for the discrete ADMM subproblem: for fixed `(vStar, lamBar)`
and `0 ≤ vMax`, there exists `ρBar > 0` such that for all `ρ ≥ ρBar`, every optimal solution
`wStar` of `Disc(w; vStar, lamBar)` minimizes `‖w - vStar‖ ^ 2` over `discreteFeasibleSet vMax`. -/
theorem exists_rho_isDiscSubprobOpt_minimizes_norm_sub_sq (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) {vMax : ℝ} (hvMax : 0 ≤ vMax) (vStar lamBar : EuclideanSpace ℝ E) :
    ∃ ρBar > (0 : ℝ), ∀ ρ ≥ ρBar, ∀ wStar : EuclideanSpace ℝ E,
      IsDiscSubprobOpt α adj s vMax ρ vStar lamBar wStar →
        ∀ w ∈ discreteFeasibleSet vMax, ‖wStar - vStar‖ ^ 2 ≤ ‖w - vStar‖ ^ 2 := by
  classical
  obtain ⟨wMin, hwMin, hwMinLe⟩ := exists_min_norm_sub_sq_discreteFeasibleSet hvMax vStar
  let F := (finite_discreteFeasibleSet (E := E) vMax).toFinset
  let B := F.filter (fun w ↦ ‖wMin - vStar‖ ^ 2 < ‖w - vStar‖ ^ 2)
  let G : EuclideanSpace ℝ E → ℝ := fun w ↦ discreteTV α adj s w + ⟪lamBar, w - vStar⟫_ℝ
  rcases B.eq_empty_or_nonempty with hEmpty | hBne
  · refine ⟨1, one_pos, fun ρ _ wStar hOpt w hw ↦ ?_⟩
    have hwStar := (isDiscSubprobOpt_iff.mp hOpt).1
    have hNotLt : ¬ ‖wMin - vStar‖ ^ 2 < ‖wStar - vStar‖ ^ 2 := fun hLt ↦ by
      have hMem : wStar ∈ B :=
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hwStar, hLt⟩
      rw [hEmpty] at hMem; exact Finset.notMem_empty _ hMem
    exact (not_lt.mp hNotLt).trans (hwMinLe w hw)
  · obtain ⟨wGap, hwGapB, hwGapMin⟩ :=
      B.exists_min_image (fun w ↦ ‖w - vStar‖ ^ 2 - ‖wMin - vStar‖ ^ 2) hBne
    let m : ℝ := ‖wGap - vStar‖ ^ 2 - ‖wMin - vStar‖ ^ 2
    have hmPos : 0 < m := sub_pos.mpr (Finset.mem_filter.mp hwGapB).2
    obtain ⟨wTop, _, hwTopMax⟩ := B.exists_max_image (fun w ↦ G wMin - G w) hBne
    let GBar : ℝ := max 0 (G wMin - G wTop)
    let ρBar : ℝ := max 1 (2 * GBar / m + 1)
    refine ⟨ρBar, lt_of_lt_of_le one_pos (le_max_left _ _), fun ρ hρ wStar hOpt w hw ↦ ?_⟩
    obtain ⟨hwStar, hOptLe⟩ := isDiscSubprobOpt_iff.mp hOpt
    by_cases hLt : ‖wMin - vStar‖ ^ 2 < ‖wStar - vStar‖ ^ 2
    · exfalso
      have hwStarB : wStar ∈ B :=
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hwStar, hLt⟩
      have hmLe : m ≤ ‖wStar - vStar‖ ^ 2 - ‖wMin - vStar‖ ^ 2 := hwGapMin wStar hwStarB
      have hGLe : G wMin - G wStar ≤ GBar := (hwTopMax wStar hwStarB).trans (le_max_right _ _)
      have hObjLe := hOptLe wMin hwMin
      rw [discSubprobObj_def, discSubprobObj_def] at hObjLe
      have hPenLe : (ρ / 2) * (‖wStar - vStar‖ ^ 2 - ‖wMin - vStar‖ ^ 2) ≤ G wMin - G wStar := by
        dsimp only [G]; linarith
      have hρGt : 2 * GBar / m < ρ := by linarith [le_max_right 1 (2 * GBar / m + 1)]
      have hMulGt : 2 * GBar < ρ * m := (div_lt_iff₀ hmPos).mp hρGt
      have hρPos : 0 < ρ := (lt_of_lt_of_le one_pos (le_max_left _ _)).trans_le hρ
      nlinarith [mul_le_mul_of_nonneg_left hmLe hρPos.le]
    · exact (not_lt.mp hLt).trans (hwMinLe w hw)

/-- Uniform binary-anchor recovery: if `wBar ∈ discreteFeasibleSet vMax` and
`‖vStar - wBar‖ ≤ 1 / 4`, then for every penalty `ρ` above an explicit threshold independent of
`vStar`, `wBar` is the unique optimal solution of `Disc(w; vStar, lamBar)`. -/
theorem isDiscSubprobOpt_eq_of_norm_sub_le_quarter (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) {vMax ρ : ℝ} {wBar vStar lamBar wStar : EuclideanSpace ℝ E}
    (hwBar : wBar ∈ discreteFeasibleSet vMax) (hvStar : ‖vStar - wBar‖ ≤ 1 / 4)
    (hρ : 4 * (((discreteTVLipConst α adj s : ℝ) + ‖lamBar‖) *
        (2 * Real.sqrt (Fintype.card E))) + 1 ≤ ρ)
    (hOpt : IsDiscSubprobOpt α adj s vMax ρ vStar lamBar wStar) :
    wStar = wBar := by
  obtain ⟨hwStar, hOptLe⟩ := isDiscSubprobOpt_iff.mp hOpt
  by_contra hNe
  have hBinDistSq : 1 ≤ ‖wStar - wBar‖ ^ 2 :=
    one_le_norm_sub_sq_of_mem_discreteFeasibleSet_ne hwStar hwBar hNe
  have hBinDist : 1 ≤ ‖wStar - wBar‖ := by nlinarith [norm_nonneg (wStar - wBar)]
  have hTri : ‖wStar - wBar‖ ≤ ‖wStar - vStar‖ + ‖vStar - wBar‖ := by
    rw [show wStar - wBar = (wStar - vStar) + (vStar - wBar) by abel]
    exact norm_add_le _ _
  have hwStarDist : 3 / 4 ≤ ‖wStar - vStar‖ := by linarith
  have hwBarDist : ‖wBar - vStar‖ ≤ 1 / 4 := by rwa [norm_sub_rev]
  have hGap : 1 / 2 ≤ ‖wStar - vStar‖ ^ 2 - ‖wBar - vStar‖ ^ 2 := by
    nlinarith [norm_nonneg (wStar - vStar), norm_nonneg (wBar - vStar)]
  have hDiam : ‖wBar - wStar‖ ≤ 2 * Real.sqrt (Fintype.card E) := by
    have h1 := norm_le_sqrt_card_of_isRelaxedControl
      (discreteFeasibleSet_subset_relaxedFeasibleSet vMax hwBar).1
    have h2 := norm_le_sqrt_card_of_isRelaxedControl
      (discreteFeasibleSet_subset_relaxedFeasibleSet vMax hwStar).1
    calc ‖wBar - wStar‖ ≤ ‖wBar‖ + ‖wStar‖ := norm_sub_le _ _
      _ ≤ 2 * Real.sqrt (Fintype.card E) := by linarith
  have hTVDiff : discreteTV α adj s wBar - discreteTV α adj s wStar ≤
      (discreteTVLipConst α adj s : ℝ) * (2 * Real.sqrt (Fintype.card E)) :=
    (le_abs_self _).trans ((abs_discreteTV_sub_le α adj s wBar wStar).trans
      (mul_le_mul_of_nonneg_left hDiam (NNReal.coe_nonneg _)))
  have hLinDiff : ⟪lamBar, wBar - vStar⟫_ℝ - ⟪lamBar, wStar - vStar⟫_ℝ ≤
      ‖lamBar‖ * (2 * Real.sqrt (Fintype.card E)) := by
    rw [← inner_sub_right, show (wBar - vStar) - (wStar - vStar) = wBar - wStar by abel]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hDiam (norm_nonneg _)))
  have hρPos : 0 < ρ := by
    have hNonneg : 0 ≤ ((discreteTVLipConst α adj s : ℝ) + ‖lamBar‖) *
        (2 * Real.sqrt (Fintype.card E)) := by positivity
    linarith
  have hObj := hOptLe wBar hwBar
  rw [discSubprobObj_def, discSubprobObj_def] at hObj
  nlinarith [mul_le_mul_of_nonneg_left hGap hρPos.le]

/-- Combined one-cycle subproblem consensus theorem: for any `wBar ∈ discreteFeasibleSet vMax`,
continuous `φ` on `relaxedFeasibleSet vMax`, fixed `lamBar`, and `0 < ε`, there exists `ρBar > 0`
such that for all `ρ ≥ ρBar`, solving `Cont(v; wBar, lamBar)` for `vStar` followed by
`Disc(w; vStar, lamBar)` for `wStar` yields `wStar = wBar` and `‖wStar - vStar‖ < ε`. -/
theorem exists_rho_isContRedSubprobOpt_and_isDiscSubprobOpt_eq_self
    {φ : EuclideanSpace ℝ E → ℝ} {vMax : ℝ} (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ)
    {wBar : EuclideanSpace ℝ E} (hwBar : wBar ∈ discreteFeasibleSet vMax)
    (lamBar : EuclideanSpace ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρBar > (0 : ℝ), ∀ ρ ≥ ρBar, ∀ vStar wStar : EuclideanSpace ℝ E,
      IsContRedSubprobOpt φ vMax ρ wBar lamBar vStar →
      IsDiscSubprobOpt α adj s vMax ρ vStar lamBar wStar →
        wStar = wBar ∧ ‖wStar - vStar‖ < ε := by
  let ε₀ : ℝ := min (1 / 4) ε
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) hε
  obtain ⟨ρCont, hρContPos, hContSmall⟩ :=
    exists_rho_norm_sub_lt_of_isContRedSubprobOpt hφ
      (discreteFeasibleSet_subset_relaxedFeasibleSet vMax hwBar) lamBar hε₀
  let ρDisc : ℝ := 4 * (((discreteTVLipConst α adj s : ℝ) + ‖lamBar‖) *
    (2 * Real.sqrt (Fintype.card E))) + 1
  refine ⟨max ρCont ρDisc, hρContPos.trans_le (le_max_left _ _),
    fun ρ hρ vStar wStar hOptV hOptW ↦ ?_⟩
  have hvLt : ‖vStar - wBar‖ < ε₀ := hContSmall ρ ((le_max_left _ _).trans hρ) vStar hOptV
  have hwEq : wStar = wBar :=
    isDiscSubprobOpt_eq_of_norm_sub_le_quarter α adj s hwBar
      (hvLt.le.trans (min_le_left _ _)) ((le_max_right _ _).trans hρ) hOptW
  refine ⟨hwEq, ?_⟩
  rw [hwEq, norm_sub_rev]
  exact hvLt.trans_le (min_le_right _ _)

end ClaimTwo

/-! ### 3. Asymptotic Primal Consensus Convergence and Finite Stopping -/

section ConvergenceTheorems

private lemma tendsto_zero_of_antitone_infinite_contraction {τSeq : ℕ → ℝ} {θ : ℝ}
    (hNonneg : ∀ j : ℕ, 0 ≤ τSeq j) (hAnti : Antitone τSeq)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hInf : {k : ℕ | τSeq (k + 1) ≤ θ * τSeq k}.Infinite) :
    Tendsto τSeq atTop (nhds 0) := by
  have hBdd : BddBelow (Set.range τSeq) := ⟨0, forall_mem_range.mpr hNonneg⟩
  have hTendL : Tendsto τSeq atTop (nhds (⨅ j, τSeq j)) := tendsto_atTop_ciInf hAnti hBdd
  have hLnonneg : 0 ≤ ⨅ j, τSeq j := le_ciInf hNonneg
  suffices hLe0 : (⨅ j, τSeq j) ≤ 0 by rwa [le_antisymm hLe0 hLnonneg] at hTendL
  by_contra hPos
  push Not at hPos
  rcases eq_or_lt_of_le hθ₀ with rfl | hθPos
  · obtain ⟨k, hk⟩ := hInf.nonempty
    have hkLe : τSeq (k + 1) ≤ 0 := by simpa using hk
    linarith [ciInf_le hBdd (k + 1)]
  · have hLtDiv : (⨅ j, τSeq j) < (⨅ j, τSeq j) / θ :=
      (lt_div_iff₀ hθPos).mpr (by nlinarith)
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp hTendL).2 _ hLtDiv)
    obtain ⟨k, hkS, hkGt⟩ := hInf.exists_gt K
    have hMulLt : θ * τSeq k < ⨅ j, τSeq j :=
      (mul_lt_mul_of_pos_left (hK k hkGt.le) hθPos).trans_eq (mul_div_cancel₀ _ hθPos.ne')
    have hInfLe : (⨅ j, τSeq j) ≤ τSeq (k + 1) := ciInf_le hBdd (k + 1)
    have hkContract : τSeq (k + 1) ≤ θ * τSeq k := hkS
    linarith

section AbstractRunConvergence
variable {E : Type*} [Fintype E]

/-- Bounded-penalty convergence of funnel-guided ADMM: if `Set.range ρSeq` is bounded above along
`IsFunnelADMMRun` (`1 ≤ γ`, `β, ζ ∈ (0, 1)`, `1 < c`, `0 < ρSeq 0`), then `τSeq` and
`‖wSeq j - vSeq j‖ ^ 2` converge to `0` as `j → ∞`. -/
theorem tendsto_infeasibility_zero_of_bddAbove_rho {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax γ β ζ c : ℝ}
    {vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E} {τSeq ρSeq : ℕ → ℝ}
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hγ : 1 ≤ γ) (hβ : β ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hc : 1 < c)
    (hρ₀ : 0 < ρSeq 0) (hBdd : BddAbove (Set.range ρSeq)) :
    Tendsto τSeq atTop (nhds 0) ∧
      Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) atTop (nhds 0) := by
  obtain ⟨J, hJ⟩ := hRun.rho_eventually_const_of_bddAbove hc hρ₀ hBdd
  have hθ := admmFunnelContraction_mem_Ioo hβ hζ
  have hInf : {k : ℕ | τSeq (k + 1) ≤ admmFunnelContraction β ζ * τSeq k}.Infinite :=
    (Set.Ici_infinite J).mono fun k hk ↦ by
      have hAccρ : ρSeq (k + 1) = ρSeq k :=
        (hJ (k + 1) (Nat.le_succ_of_le hk)).trans (hJ k hk).symm
      obtain ⟨hSqLe, hτUpd, _⟩ := hRun.accepted_step_spec hc hρ₀ hAccρ
      change τSeq (k + 1) ≤ admmFunnelContraction β ζ * τSeq k
      rw [hτUpd]
      exact admmFunnelUpdate_le_contraction hζ.1.le hSqLe
  have hInv := fun j ↦ hRun.tau_pos_and_norm_sub_sq_le hγ hβ.2.le hζ.1.le hζ.2 j
  have hτZero : Tendsto τSeq atTop (nhds 0) :=
    tendsto_zero_of_antitone_infinite_contraction (fun j ↦ (hInv j).1.le)
      (hRun.antitone_tau hγ hβ.2.le hζ.1.le hζ.2) hθ.1.le hθ.2 hInf
  exact ⟨hτZero, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hτZero
    (fun _ ↦ sq_nonneg _) (fun j ↦ (hInv j).2)⟩

/-- Along any `IsFunnelADMMRun` with `φ` continuous on `relaxedFeasibleSet vMax` (`1 ≤ γ`,
`β, ζ ∈ (0, 1)`, `1 < c`, `0 < ρSeq 0`), infinitely many steps are accepted. -/
theorem infinite_accepted_steps_of_isFunnelADMMRun {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax γ β ζ c : ℝ}
    {vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E} {τSeq ρSeq : ℕ → ℝ}
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    (hγ : 1 ≤ γ) (hβ : β ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hc : 1 < c)
    (hρ₀ : 0 < ρSeq 0) :
    {j : ℕ | ρSeq (j + 1) = ρSeq j}.Infinite := by
  classical
  intro hFin
  let J : ℕ := hFin.toFinset.sup id + 1
  have hAllRej : ∀ j ≥ J, ρSeq (j + 1) ≠ ρSeq j := fun j hj hEq ↦ by
    have hLe : j ≤ hFin.toFinset.sup id :=
      Finset.le_sup (f := id) ((Set.Finite.mem_toFinset hFin).mpr hEq)
    dsimp only [J] at hj
    omega
  have hFreeze : ∀ k : ℕ, wSeq (J + k) = wSeq J ∧ lamSeq (J + k) = lamSeq J ∧
      τSeq (J + k) = τSeq J ∧ ρSeq (J + k) = c ^ k * ρSeq J := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨_, hw', hτ', hlam', hρ'⟩ :=
        hRun.rejected_step_spec (hAllRej (J + k) (Nat.le_add_right J k))
      refine ⟨hw'.trans ih.1, hlam'.trans ih.2.1, hτ'.trans ih.2.2.1, ?_⟩
      rw [Nat.add_succ, hρ', ih.2.2.2, pow_succ', mul_assoc]
  have hwJ : wSeq J ∈ discreteFeasibleSet vMax := (hRun.mem_feasibleSets J).2
  have hβτPos : 0 < β * τSeq J :=
    mul_pos hβ.1 (hRun.tau_pos_and_norm_sub_sq_le hγ hβ.2.le hζ.1.le hζ.2 J).1
  obtain ⟨ρBar, _, hConsensus⟩ :=
    exists_rho_isContRedSubprobOpt_and_isDiscSubprobOpt_eq_self hφ α adj s hwJ (lamSeq J)
      (Real.sqrt_pos.mpr hβτPos)
  have hTendPow : Tendsto (fun k : ℕ ↦ c ^ k * ρSeq J) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const
      (hRun.rho_pos (zero_lt_one.trans hc) hρ₀ J)
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp hTendPow ρBar).exists
  obtain ⟨hwk, hlamk, hτk, hρk⟩ := hFreeze k
  obtain ⟨vStar, wStar, hOptV, hOptW, hBranch⟩ := isFunnelADMMStep_iff.mp (hRun.2.2.2 (J + k))
  rw [hwk, hlamk] at hOptV; rw [hlamk] at hOptW
  obtain ⟨_, hDistLt⟩ := hConsensus (ρSeq (J + k)) (by rwa [hρk]) vStar wStar hOptV hOptW
  have hSqLt : ‖wStar - vStar‖ ^ 2 < β * τSeq (J + k) := by
    rw [hτk, ← Real.sq_sqrt hβτPos.le]; nlinarith [norm_nonneg (wStar - vStar)]
  rcases hBranch with ⟨_, _, _, _, _, hρEq⟩ | ⟨hGt, _, _, _, _, _⟩
  · exact hAllRej (J + k) (Nat.le_add_right J k) hρEq
  · linarith

/-- Main asymptotic convergence theorem for the funnel-guided ADMM algorithm: along any trajectory
`IsFunnelADMMRun` with `φ` continuous on `relaxedFeasibleSet vMax` and parameters `1 < γ`,
`β, ζ ∈ (0, 1)`, `1 < c`, and `0 < ρSeq 0`, either `ρSeq` has a finite upper bound or
`ρSeq → +∞`, and in both cases `τSeq j → 0` and `‖wSeq j - vSeq j‖ ^ 2 → 0` as `j → ∞`. -/
theorem tendsto_infeasibility_zero_of_isFunnelADMMRun {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax γ β ζ c : ℝ}
    {vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E} {τSeq ρSeq : ℕ → ℝ}
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    (hγ : 1 < γ) (hβ : β ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hc : 1 < c)
    (hρ₀ : 0 < ρSeq 0) :
    ((∃ ρBar : ℝ, ∀ j : ℕ, ρSeq j ≤ ρBar) ∨ Tendsto ρSeq atTop atTop) ∧
      Tendsto τSeq atTop (nhds 0) ∧
      Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) atTop (nhds 0) := by
  have hInfAcc := infinite_accepted_steps_of_isFunnelADMMRun hRun hφ hγ.le hβ hζ hc hρ₀
  have hθ := admmFunnelContraction_mem_Ioo hβ hζ
  have hInfContract : {j : ℕ | τSeq (j + 1) ≤ admmFunnelContraction β ζ * τSeq j}.Infinite :=
    hInfAcc.mono fun j hj ↦ by
      obtain ⟨hSqLe, hτUpd, _⟩ := hRun.accepted_step_spec hc hρ₀ hj
      change τSeq (j + 1) ≤ admmFunnelContraction β ζ * τSeq j
      rw [hτUpd]
      exact admmFunnelUpdate_le_contraction hζ.1.le hSqLe
  have hInv := fun j ↦ hRun.tau_pos_and_norm_sub_sq_le hγ.le hβ.2.le hζ.1.le hζ.2 j
  have hτZero : Tendsto τSeq atTop (nhds 0) :=
    tendsto_zero_of_antitone_infinite_contraction (fun j ↦ (hInv j).1.le)
      (hRun.antitone_tau hγ.le hβ.2.le hζ.1.le hζ.2) hθ.1.le hθ.2 hInfContract
  exact ⟨hRun.rho_bddAbove_or_tendsto_atTop hc hρ₀, hτZero,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hτZero
      (fun _ ↦ sq_nonneg _) (fun j ↦ (hInv j).2)⟩

/-- Two-index `β`-funnel specialization of Theorem 1 (`\label{thm:conv_iters}`,
`sn-article.tex` v2, lines 411–419): `IsFunnelADMMRun` with continuous `φ` on
`relaxedFeasibleSet vMax` and the uniform two-index funnel condition
`∀ j n : ℕ, ‖wSeq (j + n) - vSeq (j + n)‖ ^ 2 ≤ β * τSeq j` (`1 < γ`, `β, ζ ∈ (0, 1)`, `1 < c`,
`0 < ρSeq 0`). The `BddBelow {ℒ^{(j)}}` hypothesis of `sn-article.tex:412` is omitted because
it is mathematically redundant in this compact finite-dimensional setting (not needed for infinite
step acceptance or `τSeq → 0`), and this specialization is superseded by
`tendsto_infeasibility_zero_of_isFunnelADMMRun`, which drops both `BddBelow {ℒ^{(j)}}` and
`hUniform`. -/
theorem tendsto_infeasibility_zero_of_uniform_beta_funnel {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax γ β ζ c : ℝ}
    {vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E} {τSeq ρSeq : ℕ → ℝ}
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    (hγ : 1 < γ) (hβ : β ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hc : 1 < c)
    (hρ₀ : 0 < ρSeq 0)
    (hUniform : ∀ j n : ℕ, ‖wSeq (j + n) - vSeq (j + n)‖ ^ 2 ≤ β * τSeq j) :
    ((∃ ρBar : ℝ, ∀ j : ℕ, ρSeq j ≤ ρBar) ∨ Tendsto ρSeq atTop atTop) ∧
      Tendsto τSeq atTop (nhds 0) ∧
      Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) atTop (nhds 0) := by
  rcases hRun.rho_bddAbove_or_tendsto_atTop hc hρ₀ with hBdd | _
  · obtain ⟨ρBar, hρBar⟩ := hBdd
    have hConv := tendsto_infeasibility_zero_of_bddAbove_rho hRun hγ.le hβ hζ hc hρ₀
      ⟨ρBar, Set.forall_mem_range.mpr hρBar⟩
    exact ⟨Or.inl ⟨ρBar, hρBar⟩, hConv⟩
  · have hConv := tendsto_infeasibility_zero_of_isFunnelADMMRun hRun hφ hγ hβ hζ hc hρ₀
    have hZero : Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hConv.2.1
        (fun _ ↦ sq_nonneg _)
        (fun j ↦ (hUniform j 0).trans
          (mul_le_of_le_one_left (hRun.tau_pos_and_norm_sub_sq_le hγ.le hβ.2.le
            hζ.1.le hζ.2 j).1.le hβ.2.le))
    exact ⟨hConv.1, hConv.2.1, hZero⟩

/-- Norm convergence `‖wSeq j - vSeq j‖ → 0` along any `IsFunnelADMMRun` with continuous `φ` on
`relaxedFeasibleSet vMax`. -/
theorem tendsto_norm_sub_zero_of_isFunnelADMMRun {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax γ β ζ c : ℝ}
    {vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E} {τSeq ρSeq : ℕ → ℝ}
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    (hγ : 1 < γ) (hβ : β ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hc : 1 < c)
    (hρ₀ : 0 < ρSeq 0) :
    Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖) atTop (nhds 0) := by
  have hSq := (tendsto_infeasibility_zero_of_isFunnelADMMRun hRun hφ hγ hβ hζ hc hρ₀).2.2
  simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hSq

/-- Finite-iteration termination of the Algorithm 1 stopping condition `‖wSeq j - vSeq j‖² ≤ δStop`
(`sn-article.tex` v2, line 312, `\delta(E)`) for any strictly positive tolerance `0 < δStop`. -/
theorem exists_isFunnelADMMStopped_of_isFunnelADMMRun {φ : EuclideanSpace ℝ E → ℝ} {α : ℝ}
    {adj : E → Finset E} {s : E → E → ℝ} {vMax γ β ζ c : ℝ}
    {vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ E} {τSeq ρSeq : ℕ → ℝ}
    (hRun : IsFunnelADMMRun φ α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax))
    (hγ : 1 < γ) (hβ : β ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hc : 1 < c)
    (hρ₀ : 0 < ρSeq 0) {δStop : ℝ} (hδ : 0 < δStop) :
    ∃ j : ℕ, IsFunnelADMMStopped δStop (vSeq j) (wSeq j) := by
  have hSq := (tendsto_infeasibility_zero_of_isFunnelADMMRun hRun hφ hγ hβ hζ hc hρ₀).2.2
  obtain ⟨j, hj⟩ := ((tendsto_order.mp hSq).2 δStop hδ).exists
  exact ⟨j, isFunnelADMMStopped_iff.mpr hj.le⟩

/-- Large-initial-penalty one-step acceptance and stopping (Section 3, `sn-article.tex` v2,
line 342; Algorithm 1 stopping rule, line 312): for continuous `φ` on `relaxedFeasibleSet vMax`,
`w₀ ∈ discreteFeasibleSet vMax`, fixed `lam₀`, and positive `β, τ₀, δStop`, there exists `ρBar > 0`
such that for every `ρ ≥ ρBar`, any funnel ADMM step `IsFunnelADMMStep` is immediately accepted
with `w' = w₀`, unchanged penalty `ρ' = ρ`, tightened funnel threshold, updated multiplier, and
satisfies `IsFunnelADMMStopped δStop v' w'`. -/
theorem exists_rho_first_step_accepted_and_stopped {φ : EuclideanSpace ℝ E → ℝ} {vMax : ℝ}
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax)) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) {w₀ : EuclideanSpace ℝ E} (hw₀ : w₀ ∈ discreteFeasibleSet vMax)
    (lam₀ : EuclideanSpace ℝ E) {β τ₀ δStop : ℝ} (hβ : 0 < β) (hτ₀ : 0 < τ₀)
    (hδ : 0 < δStop) :
    ∃ ρBar > (0 : ℝ), ∀ ρ ≥ ρBar,
      ∀ (ζ c : ℝ) (v₀ v' w' lam' : EuclideanSpace ℝ E) (τ' ρ' : ℝ),
        IsFunnelADMMStep φ α adj s vMax β ζ c v₀ w₀ lam₀ τ₀ ρ v' w' lam' τ' ρ' →
          v' ∈ relaxedFeasibleSet vMax ∧
          w' = w₀ ∧
          ‖w' - v'‖ ^ 2 ≤ β * τ₀ ∧
          τ' = admmFunnelUpdate ζ τ₀ (‖w' - v'‖ ^ 2) ∧
          lam' = lam₀ + ρ • (w' - v') ∧
          ρ' = ρ ∧
          IsFunnelADMMStopped δStop v' w' := by
  let m : ℝ := min δStop (β * τ₀)
  have hmPos : 0 < m := lt_min hδ (mul_pos hβ hτ₀)
  obtain ⟨ρBar, hρBarPos, hConsensus⟩ :=
    exists_rho_isContRedSubprobOpt_and_isDiscSubprobOpt_eq_self hφ α adj s hw₀ lam₀
      (Real.sqrt_pos.mpr hmPos)
  refine ⟨ρBar, hρBarPos, fun ρ hρ ζ c v₀ v' w' lam' τ' ρ' hStep ↦ ?_⟩
  obtain ⟨vStar, wStar, hOptV, hOptW, hBranch⟩ := isFunnelADMMStep_iff.mp hStep
  obtain ⟨hwStar, hDistLt⟩ := hConsensus ρ hρ vStar wStar hOptV hOptW
  have hSqLt : ‖wStar - vStar‖ ^ 2 < m := by
    rw [← Real.sq_sqrt hmPos.le]
    nlinarith [norm_nonneg (wStar - vStar)]
  have hSqLeβτ : ‖wStar - vStar‖ ^ 2 ≤ β * τ₀ := hSqLt.le.trans (min_le_right _ _)
  have hSqLeδ : ‖wStar - vStar‖ ^ 2 ≤ δStop := hSqLt.le.trans (min_le_left _ _)
  rcases hBranch with ⟨_, rfl, rfl, rfl, rfl, rfl⟩ | ⟨hGt, _⟩
  · exact ⟨(isContRedSubprobOpt_iff.mp hOptV).1, hwStar, hSqLeβτ, rfl, rfl, rfl,
      isFunnelADMMStopped_iff.mpr hSqLeδ⟩
  · linarith

end AbstractRunConvergence

/-- End-to-end asymptotic convergence specialized directly to the planar `P_1` SIMP FEM compliance
`reducedCompliance (simpEllipticOperator ...)` (`A(v) = -K(v)`) on `unitSquareTwoTriMesh` for
`0 < δ ≤ 1` and `p : ℕ`. -/
theorem tendsto_infeasibility_zero_simpEllipticOperator_unitSquareTwoTri
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (p : ℕ) (f : EuclideanSpace ℝ (Fin 1))
    {α : ℝ} {adj : Fin 2 → Finset (Fin 2)} {s : Fin 2 → Fin 2 → ℝ} {vMax γ β ζ c : ℝ}
    {vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {τSeq ρSeq : ℕ → ℝ}
    (hRun : IsFunnelADMMRun
      (reducedCompliance
        (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
          unitSquareSouthEastNode δ p) f)
      α adj s vMax γ β ζ c vSeq wSeq lamSeq τSeq ρSeq)
    (hγ : 1 < γ) (hβ : β ∈ Ioo (0 : ℝ) 1) (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hc : 1 < c)
    (hρ₀ : 0 < ρSeq 0) :
    ((∃ ρBar : ℝ, ∀ j : ℕ, ρSeq j ≤ ρBar) ∨ Tendsto ρSeq atTop atTop) ∧
      Tendsto τSeq atTop (nhds 0) ∧
      Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) atTop (nhds 0) :=
  tendsto_infeasibility_zero_of_isFunnelADMMRun hRun
    (continuousOn_reducedCompliance f
      (continuous_simpEllipticOperator _ _ _ δ p).continuousOn
      fun _ hv ↦ isUnit_simpEllipticOperator_unitSquareTwoTri hδ₀ hδ₁ p hv)
    hγ hβ hζ hc hρ₀

end ConvergenceTheorems

/-! ### 4. Concrete Intended-Domain Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

/-- Non-degenerate intended-domain witness on `unitSquareTwoTriMesh` under the elliptic operator
`simpEllipticOperator` (`A(v) = -K(v)`, `δ = 1 / 2`, cubic SIMP `p = 3`, unit thermal load,
positive TV weight `α = 1 / 10` with `IsGridEdgeWeight`, and `w₀ ≠ v₀` with positive initial
infeasibility and positive discrete TV) jointly inhabiting `IsFunnelADMMRun`,
smooth/Lipschitz/weakly-convex block regularity, and asymptotic consensus
`‖wSeq j - vSeq j‖ ^ 2 → 0`. -/
theorem exists_nondegenerate_isFunnelADMMRun_unitSquareTwoTri :
    let φ := reducedCompliance
      (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
        unitSquareSouthEastNode (1 / 2) 3) (WithLp.toLp 2 ![1])
    let adj : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
    let s : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    ∃ (vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (τSeq ρSeq : ℕ → ℝ),
      IsGridEdgeWeight adj s ∧
      wSeq 0 ≠ vSeq 0 ∧
      0 < discreteTV (1 / 10) adj s (wSeq 0) ∧
      (∀ v ∈ relaxedFeasibleSet (1 / 2), ContDiffAt ℝ ⊤ φ v) ∧
      (∃ Lφ : ℝ≥0, LipschitzOnWith Lφ φ (relaxedFeasibleSet (1 / 2))) ∧
      (∃ m : ℝ, NonsmoothOptimization.IsWeaklyConvexOn (-2 * m) (relaxedFeasibleSet (1 / 2)) φ) ∧
      IsFunnelADMMRun φ (1 / 10) adj s (1 / 2) 2 (1 / 2) (1 / 2) 2
        vSeq wSeq lamSeq τSeq ρSeq ∧
      Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) atTop (nhds 0) := by
  dsimp only
  let φ := reducedCompliance
    (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode (1 / 2) 3) (WithLp.toLp 2 ![1])
  let adj : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
  let s : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv₀ : v₀ ∈ relaxedFeasibleSet (1 / 2) := by
    rw [mem_relaxedFeasibleSet_iff, isRelaxedControl_iff, isVolumeFeasible_iff]
    refine ⟨fun e ↦ ?_, ?_⟩
    · fin_cases e <;> norm_num [v₀]
    · simp only [v₀, Fin.sum_univ_two]; norm_num
  have hw₀ : w₀ ∈ discreteFeasibleSet (1 / 2) := by
    rw [mem_discreteFeasibleSet_iff, isBinaryControl_iff, isVolumeFeasible_iff]
    refine ⟨fun e ↦ ?_, ?_⟩
    · fin_cases e <;> simp [w₀]
    · simp only [w₀, Fin.sum_univ_two]; norm_num
  have hContφ : ContinuousOn φ (relaxedFeasibleSet (1 / 2)) :=
    continuousOn_reducedCompliance _
      (continuous_simpEllipticOperator _ _ _ (1 / 2) 3).continuousOn fun _ hv ↦
        isUnit_simpEllipticOperator_unitSquareTwoTri (by norm_num) (by norm_num) 3 hv
  obtain ⟨vSeq, wSeq, lamSeq, τSeq, ρSeq, hvSeq0, hwSeq0, _, _, hRun⟩ :=
    exists_isFunnelADMMRun (1 / 10) adj s 2 (1 / 2) (1 / 2) 2 hContφ hv₀ hw₀ 0 1
  have hEntrySmooth : ∀ i j : Fin 1, ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
        unitSquareSouthEastNode (1 / 2) 3 z i j) := fun i j ↦ by
    have hEq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
          unitSquareSouthEastNode (1 / 2) 3 z i j) =
        fun z ↦ -((1 / 2 : ℝ) * (1 / 2 + (1 - 1 / 2 : ℝ) * (z 0) ^ 3)) := by
      ext z
      rw [Fin.eq_zero i, Fin.eq_zero j]
      change -(p1DirichletStiffnessMatrix unitSquareTwoTriIncidence unitSquareTwoTriMesh
        unitSquareSouthEastNode (fun e ↦ simpConductivityNat (1 / 2) 3 (z e)) 0 0) = _
      rw [p1DirichletStiffnessMatrix_unitSquareTwoTri_apply, simpConductivityNat_apply]
    rw [hEq]
    exact (contDiff_const.mul (contDiff_const.add
      (contDiff_const.mul ((contDiff_piLp_apply 2 (i := (0 : Fin 2))).pow 3)))).neg
  have hSmooth : ∀ v ∈ relaxedFeasibleSet (1 / 2), ContDiffAt ℝ ⊤ φ v := fun v hv ↦
    contDiffAt_reducedCompliance (fun i j ↦ (hEntrySmooth i j).contDiffAt)
      (isUnit_simpEllipticOperator_unitSquareTwoTri (by norm_num) (by norm_num) 3 hv) _
  refine ⟨vSeq, wSeq, lamSeq, τSeq, ρSeq,
    isGridEdgeWeight_iff.mpr fun _ _ _ ↦ Or.inl rfl,
    ?_, ?_, hSmooth,
    exists_lipschitzOnWith_of_contDiffAt_relaxedFeasibleSet
      (fun v hv ↦ (hSmooth v hv).of_le le_top),
    exists_isWeaklyConvexOn_of_contDiffAt_two_relaxedFeasibleSet
      (fun v hv ↦ (hSmooth v hv).of_le le_top),
    hRun,
    (tendsto_infeasibility_zero_simpEllipticOperator_unitSquareTwoTri
      (by norm_num) (by norm_num) 3 _ hRun (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith)).2.2⟩
  · rw [hvSeq0, hwSeq0]; intro hEq
    have h0 : w₀ 0 = v₀ 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hEq
    norm_num [v₀, w₀] at h0
  · rw [hwSeq0, discreteTV_def]
    simp only [Fin.sum_univ_two]
    norm_num [adj, s, w₀]

/-- Unconditional non-vacuous, non-stationary witness on `unitSquareTwoTriMesh` under the elliptic
operator `simpEllipticOperator` (`A(v) = -K(v)`, `δ = 1 / 2`, linear SIMP `p = 1`, nonzero unit
thermal load `f ≠ 0`, positive TV weight `α = 1 / 10` with `IsGridEdgeWeight`, `vMax = 1 / 2`,
`γ = 2`, `β = 1 / 2`, `ζ = 1 / 2`, `c = 2`, `ρ₀ = 1`) jointly inhabiting every hypothesis of
`tendsto_infeasibility_zero_of_uniform_beta_funnel` as well as `BddBelow {ℒ^{(j)}}` from
`sn-article.tex` (`v2`, line 412), with non-stationary initial controls `vSeq 0 = 0 ≠ wSeq 0`
(`wSeq 0 = ![1, 0]`, positive TV), step-0 update to consensus `(![1, 0], ![1, 0])`, and
`τSeq j = 2 * (1 / 2)^j`. -/
theorem exists_nondegenerate_isFunnelADMMRun_uniform_beta_funnel :
    let φ := reducedCompliance
      (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
        unitSquareSouthEastNode (1 / 2) 1) (WithLp.toLp 2 ![1])
    let adj : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
    let s : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    ∃ (vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (τSeq ρSeq : ℕ → ℝ),
      IsGridEdgeWeight adj s ∧
      0 < ρSeq 0 ∧
      wSeq 0 ≠ vSeq 0 ∧
      0 < discreteTV (1 / 10) adj s (wSeq 0) ∧
      ContinuousOn φ (relaxedFeasibleSet (1 / 2)) ∧
      IsFunnelADMMRun φ (1 / 10) adj s (1 / 2) 2 (1 / 2) (1 / 2) 2
        vSeq wSeq lamSeq τSeq ρSeq ∧
      BddBelow (Set.range fun j : ℕ ↦
        augLagrangianRed φ (1 / 10) adj s (ρSeq j) (vSeq j) (wSeq j) (lamSeq j)) ∧
      (∀ j n : ℕ, ‖wSeq (j + n) - vSeq (j + n)‖ ^ 2 ≤ (1 / 2 : ℝ) * τSeq j) ∧
      Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) atTop (nhds 0) := by
  dsimp only
  let A := simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
    unitSquareSouthEastNode (1 / 2) 1
  let f : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let φ := reducedCompliance A f
  let adj : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
  let s : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let w₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let vSeq : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | _ + 1 => w₁
  let wSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ w₁
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let τSeq : ℕ → ℝ := fun j ↦ 2 * (1 / 2 : ℝ) ^ j
  let ρSeq : ℕ → ℝ := fun _ ↦ 1
  have hw₁Disc : w₁ ∈ discreteFeasibleSet (1 / 2) := by
    rw [mem_discreteFeasibleSet_iff, isBinaryControl_iff, isVolumeFeasible_iff]
    refine ⟨fun e ↦ ?_, ?_⟩
    · fin_cases e <;> simp [w₁]
    · simp only [w₁, Fin.sum_univ_two]; norm_num
  have hw₁Rel : w₁ ∈ relaxedFeasibleSet (1 / 2) :=
    discreteFeasibleSet_subset_relaxedFeasibleSet (1 / 2) hw₁Disc
  have hContφ : ContinuousOn φ (relaxedFeasibleSet (1 / 2)) :=
    continuousOn_reducedCompliance f
      (continuous_simpEllipticOperator _ _ _ (1 / 2) 1).continuousOn fun _ hv ↦
        isUnit_simpEllipticOperator_unitSquareTwoTri (by norm_num) (by norm_num) 1 hv
  have hInvOne : ∀ (v : EuclideanSpace ℝ (Fin 2)), v ∈ relaxedFeasibleSet (1 / 2) →
      φ w₁ ≤ φ v := fun v hv ↦ by
    have hvRel := isRelaxedControl_iff.mp (mem_relaxedFeasibleSet_iff.mp hv).1
    have hv0 : 0 ≤ v 0 := (hvRel 0).1
    have hv01 : v 0 ≤ 1 := (hvRel 0).2
    have hMat : ∀ z : EuclideanSpace ℝ (Fin 2),
        A z = -(((1 + z 0) / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := fun z ↦ by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      change -(p1DirichletStiffnessMatrix unitSquareTwoTriIncidence unitSquareTwoTriMesh
        unitSquareSouthEastNode (fun e ↦ simpConductivityNat (1 / 2) 1 (z e)) 0 0) = _
      rw [p1DirichletStiffnessMatrix_unitSquareTwoTri_apply, simpConductivityNat_apply]
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      ring
    have hEval : ∀ z : EuclideanSpace ℝ (Fin 2), 0 ≤ z 0 → φ z = 4 / (1 + z 0) := fun z hz ↦ by
      have hc : -((1 + z 0) / 4) ≠ 0 := by linarith
      have hInv : (-(((1 + z 0) / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹ =
          (-((1 + z 0) / 4))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [← neg_smul]
        exact Matrix.inv_eq_right_inv <| by
          rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]
      rw [show φ z = reducedCompliance A f z from rfl, reducedCompliance_def,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [dotProduct, Fin.sum_univ_one]
      have hState : (reducedState A f z).ofLp 0 = ((1 + z 0) / 4)⁻¹ := by
        rw [reducedState_ofLp, hMat z, hInv, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp [f]
      have hf0 : f.ofLp 0 = 1 := rfl
      rw [hf0, hState, mul_one]
      have hDen : 1 + z 0 ≠ 0 := by linarith
      field_simp [hDen]
    have hEvalW1 : φ w₁ = 2 := by
      have hw10 : w₁ 0 = 1 := rfl
      rw [hEval w₁ (by norm_num [hw10]), hw10]
      norm_num
    rw [hEvalW1, hEval v hv0]
    have hPos : 0 < 1 + v 0 := by linarith
    rw [le_div_iff₀ hPos]
    linarith
  have hContOpt : IsContRedSubprobOpt φ (1 / 2) 1 w₁ 0 w₁ := by
    refine isContRedSubprobOpt_iff.mpr ⟨hw₁Rel, fun v hv ↦ ?_⟩
    rw [contSubprobRedObj_apply, contSubprobRedObj_apply]
    simp only [sub_self, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    have hLe : φ w₁ ≤ φ v := hInvOne v hv
    have hPen : 0 ≤ 1 / 2 * ‖w₁ - v‖ ^ 2 := by positivity
    linarith
  have hDiscOpt : IsDiscSubprobOpt (1 / 10) adj s (1 / 2) 1 w₁ 0 w₁ := by
    refine isDiscSubprobOpt_iff.mpr ⟨hw₁Disc, fun w hw ↦ ?_⟩
    rw [discSubprobObj_apply, discSubprobObj_apply]
    simp only [sub_self, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    have hTV₁ : discreteTV (1 / 10) adj s w₁ = 1 / 5 := by
      rw [discreteTV_def, Fin.sum_univ_two]
      norm_num [adj, s, w₁]
    have hTVw : discreteTV (1 / 10) adj s w = 2 * (1 / 10 : ℝ) * |w 0 - w 1| := by
      rw [discreteTV_def, Fin.sum_univ_two]
      simp only [adj, s, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_singleton, mul_one,
        abs_sub_comm (w 1) (w 0)]
      ring
    have hNormSq : ‖w - w₁‖ ^ 2 = (w 0 - 1) ^ 2 + (w 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [PiLp.sub_apply, w₁, Real.norm_eq_abs, sq_abs]
    rw [hTV₁, hTVw, hNormSq]
    rw [mem_discreteFeasibleSet_iff, isBinaryControl_iff, isVolumeFeasible_iff] at hw
    have hVol : w 0 + w 1 ≤ 1 := by
      have h := hw.2
      simp only [Fin.sum_univ_two, Fintype.card_fin] at h
      norm_num at h
      exact h
    rcases (isBinary_iff (w 0)).mp (hw.1 0) with h0 | h0 <;>
      rcases (isBinary_iff (w 1)).mp (hw.1 1) with h1 | h1
    · norm_num [h0, h1]
    · norm_num [h0, h1]
    · norm_num [h0, h1]
    · linarith
  have hNormInit : ‖wSeq 0 - vSeq 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [vSeq, wSeq, w₁]
  have hRun : IsFunnelADMMRun φ (1 / 10) adj s (1 / 2) 2 (1 / 2) (1 / 2) 2
      vSeq wSeq lamSeq τSeq ρSeq := by
    refine ⟨zero_mem_relaxedFeasibleSet (by norm_num), hw₁Disc, ?_, fun j ↦ ?_⟩
    · rw [admmFunnelInit_def, hNormInit]
      norm_num [τSeq]
    · refine ⟨w₁, w₁, hContOpt, hDiscOpt, Or.inl ⟨?_, rfl, rfl, ?_, by simp [lamSeq], rfl⟩⟩
      · have hτNonneg : 0 ≤ (1 / 2 : ℝ) * τSeq j := by dsimp [τSeq]; positivity
        simpa using hτNonneg
      · dsimp [τSeq]; simp; ring
  refine ⟨vSeq, wSeq, lamSeq, τSeq, ρSeq,
    isGridEdgeWeight_iff.mpr fun _ _ _ ↦ Or.inl rfl,
    by norm_num [ρSeq], ?_, ?_, hContφ, hRun, ?_, ?_, ?_⟩
  · intro hEq
    have h0 : wSeq 0 0 = vSeq 0 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hEq
    norm_num [vSeq, wSeq, w₁] at h0
  · rw [discreteTV_def, Fin.sum_univ_two]
    norm_num [adj, s, wSeq, w₁]
  · refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [augLagrangianRed_apply]
    have hφNonneg : 0 ≤ φ (vSeq j) :=
      reducedCompliance_nonneg_of_neg_posDef
        (neg_simpEllipticOperator_posDef_unitSquareTwoTri (by norm_num) (by norm_num) 1
          (hRun.mem_feasibleSets j).1)
    have hTVNonneg : 0 ≤ discreteTV (1 / 10) adj s (wSeq j) :=
      discreteTV_nonneg_of_isGridEdgeWeight (by norm_num)
        (isGridEdgeWeight_iff.mpr fun _ _ _ ↦ Or.inl rfl) (wSeq j)
    have hQuadNonneg : 0 ≤ ρSeq j / 2 * ‖wSeq j - vSeq j‖ ^ 2 := by
      dsimp [ρSeq]; positivity
    simp only [lamSeq, inner_zero_left]
    linarith
  · intro j n
    cases hjn : j + n with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hjn
      rw [hNormInit]
      norm_num [τSeq]
    | succ m =>
      have hτNonneg : 0 ≤ (1 / 2 : ℝ) * τSeq j := by dsimp [τSeq]; positivity
      simpa [vSeq, wSeq] using hτNonneg
  · exact tendsto_atTop_of_eventually_const (i₀ := 1) fun j hj ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
      simp [vSeq, wSeq]

/-- Concrete witness on `unitSquareTwoTriMesh` under `simpEllipticOperator` (`A(v) = -K(v)`)
showing that a valid trajectory `IsFunnelADMMRun` with `1 < γ`, `β, ζ ∈ (0, 1)`, `1 < c`, and
`0 < ρSeq 0` need not satisfy `∀ j n : ℕ, ‖wSeq (j + n) - vSeq (j + n)‖ ^ 2 ≤ β * τSeq j`
(violated at `j = 0, n = 0` when `γ = 3 / 2` and `β = 1 / 2`), even though
`‖wSeq j - vSeq j‖ ^ 2 → 0` still holds. -/
theorem exists_isFunnelADMMRun_not_uniform_beta_funnel :
    let φ := reducedCompliance
      (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
        unitSquareSouthEastNode (1 / 2) 3) (WithLp.toLp 2 ![1])
    let adj : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
    let s : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    ∃ (vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (τSeq ρSeq : ℕ → ℝ),
      0 < ρSeq 0 ∧
      IsFunnelADMMRun φ (1 / 10) adj s 1 (3 / 2) (1 / 2) (1 / 2) 2
        vSeq wSeq lamSeq τSeq ρSeq ∧
      ¬ (∀ j n : ℕ, ‖wSeq (j + n) - vSeq (j + n)‖ ^ 2 ≤ (1 / 2 : ℝ) * τSeq j) ∧
      Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) atTop (nhds 0) := by
  dsimp only
  let φ := reducedCompliance
    (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode (1 / 2) 3) (WithLp.toLp 2 ![1])
  let adj : Fin 2 → Finset (Fin 2) := ![{1}, {0}]
  let s : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := 0
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hv₀ : v₀ ∈ relaxedFeasibleSet 1 := zero_mem_relaxedFeasibleSet zero_le_one
  have hw₀ : w₀ ∈ discreteFeasibleSet 1 := by
    rw [mem_discreteFeasibleSet_iff, isBinaryControl_iff, isVolumeFeasible_iff]
    refine ⟨fun e ↦ ?_, ?_⟩
    · fin_cases e <;> simp [w₀]
    · simp only [w₀, Fin.sum_univ_two]; norm_num
  have hContφ : ContinuousOn φ (relaxedFeasibleSet 1) :=
    continuousOn_reducedCompliance _
      (continuous_simpEllipticOperator _ _ _ (1 / 2) 3).continuousOn fun _ hv ↦
        isUnit_simpEllipticOperator_unitSquareTwoTri (by norm_num) (by norm_num) 3 hv
  obtain ⟨vSeq, wSeq, lamSeq, τSeq, ρSeq, hvSeq0, hwSeq0, _, _, hRun⟩ :=
    exists_isFunnelADMMRun (1 / 10) adj s (3 / 2) (1 / 2) (1 / 2) 2 hContφ hv₀ hw₀ 0 1
  have hSq2 : ‖w₀ - v₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [v₀, w₀, Fin.sum_univ_two, PiLp.sub_apply, PiLp.zero_apply]
    norm_num
  refine ⟨vSeq, wSeq, lamSeq, τSeq, ρSeq, by linarith, hRun, ?_,
    (tendsto_infeasibility_zero_simpEllipticOperator_unitSquareTwoTri
      (by norm_num) (by norm_num) 3 _ hRun (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith)).2.2⟩
  intro hAll
  have h00 := hAll 0 0
  simp only [Nat.add_zero, (isFunnelADMMRun_iff.mp hRun).2.2.1, hvSeq0, hwSeq0,
    admmFunnelInit_def, hSq2] at h00
  norm_num at h00

end ConcreteWitnesses

end Papers.arxiv_2509_19888
