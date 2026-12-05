module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger,
   "Multi-fidelity Learning of Reduced Order Models for Parabolic PDE Constrained Optimization",
   arXiv:2503.21252, https://arxiv.org/abs/2503.21252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21252.MLErrorBounds
public import Papers.arxiv_2503_21252.ReducedBasisPod
public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Multi-Fidelity Relaxed Trust-Region Optimization with RB and ML Surrogates
Formalizes `RB_ML_1.tex` (`arXiv:2503.21252v1`), Section 5 (`sec:TR`,
`\label{eq:TR_subproblem}`–`\label{algo:inner_loop}`; see `Papers/arxiv_2503_21252/README.md` for
the pre-checkpoint trial index range $l \in \{n, \dots, n + l_{\mathrm{check}} - 1\}$): `boxProject`
(`boxProject_eq_metricProj`), `criticalityNorm` (`isApproxCritical_of_grad_error`),
`OuterTRDecision`/`outerTRDecision` (`easdc_of_sufficient_cond`,
`not_easdc_of_not_necessary_cond`, `outer_decrease_of_isAccepted`,
`ParabolicProblem.rbObjective_outer_decrease_of_isAccepted`), `rawSearchDir`/`searchDir`,
`backtrackTrial`/`IsArmijoStep` (`quadratic_upper_bound_of_lipschitz_grad`, `exists_agc_armijoStep`,
`exists_agc_armijoStep_searchDir`), `RBSurrogate`, `MLSubproblemSurrogate`,
`origTrustRegion`/`relaxedTrustRegion` (`subset_union_frontier_closedBall`,
`relaxedTrustRegion_eq_thickening`, `iterate_mem_relaxedTrustRegion_of_checkpoint`,
`backtrackTrial_mem_relaxedTrustRegion_of_lt_checkpoint`), `exists_rb_accurate_ml_retrained`, and
`InnerLoopState` (`inner_loop_objective_le_start`). -/

public section
noncomputable section
open scoped InnerProductSpace BigOperators Topology
namespace Papers.arxiv_2503_21252
open Optimization

/-! ### 1. Coordinatewise Box Projection and First-Order Criticality -/
section BoxExplicit
variable {P : ℕ} (L U : Fin P → ℝ)
/-- Coordinatewise clamping operator $P_{\mathcal{P}}(\mu)_j = \max(L_j, \min(\mu_j, U_j))$. -/
def boxProject (μ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  WithLp.toLp 2 fun j ↦ max (L j) (min (μ j) (U j))
@[simp, grind =] theorem boxProject_apply (μ : EuclideanSpace ℝ (Fin P)) (j : Fin P) :
    boxProject L U μ j = max (L j) (min (μ j) (U j)) := by rfl
private lemma abs_clamp_sub_le (l u a b : ℝ) : |max l (min a u) - max l (min b u)| ≤ |a - b| := by
  have hmin : |min a u - min b u| ≤ |a - b| := by
    cases le_total a u <;> cases le_total b u <;> simp only [min_eq_left, min_eq_right, *] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  cases le_total l (min a u) <;> cases le_total l (min b u) <;>
    simp only [max_eq_left, max_eq_right, *] <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (min a u - min b u), neg_abs_le (min a u - min b u), abs_nonneg (a - b)]
theorem norm_boxProject_sub_le (x y : EuclideanSpace ℝ (Fin P)) :
    ‖boxProject L U x - boxProject L U y‖ ≤ ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_; rw [PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun j _ ↦ ?_
  change ‖boxProject L U x j - boxProject L U y j‖ ^ 2 ≤ ‖x j - y j‖ ^ 2
  rw [boxProject_apply, boxProject_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (abs_clamp_sub_le (L j) (U j) (x j) (y j))
/-- Non-expansiveness ($1$-Lipschitz continuity) of `boxProject L U`. -/
theorem lipschitzWith_one_boxProject : LipschitzWith 1 (boxProject L U) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_boxProject_sub_le L U x y
/-- Projected-gradient criticality residual $\|\mu - P_{\mathcal{P}}(\mu - g)\|_{\mathbb{R}^P}$. -/
def criticalityNorm (g μ : EuclideanSpace ℝ (Fin P)) : ℝ := ‖μ - boxProject L U (μ - g)‖
/-- Approximate first-order criticality predicate on `euclideanBox L U`. -/
def IsApproxCritical (g : EuclideanSpace ℝ (Fin P)) (τ : ℝ) (μ : EuclideanSpace ℝ (Fin P)) : Prop :=
  μ ∈ euclideanBox L U ∧ criticalityNorm L U g μ ≤ τ
variable (g : EuclideanSpace ℝ (Fin P)) (τ : ℝ) (μ : EuclideanSpace ℝ (Fin P))
/-- Definitional unfolding of `criticalityNorm`. -/
theorem criticalityNorm_def : criticalityNorm L U g μ = ‖μ - boxProject L U (μ - g)‖ := by rfl
/-- Nonnegativity of `criticalityNorm`. -/
theorem criticalityNorm_nonneg : 0 ≤ criticalityNorm L U g μ := norm_nonneg _
@[simp, grind =] theorem isApproxCritical_iff :
    IsApproxCritical L U g τ μ ↔ μ ∈ euclideanBox L U ∧ criticalityNorm L U g μ ≤ τ := by rfl
end BoxExplicit
section BoxImplicit
variable {P : ℕ} {L U : Fin P → ℝ}
/-- Feasibility of the coordinatewise box projection `boxProject L U μ` inside `euclideanBox L U`.
-/
theorem boxProject_mem_euclideanBox (hLU : ∀ j, L j ≤ U j) (μ : EuclideanSpace ℝ (Fin P)) :
    boxProject L U μ ∈ euclideanBox L U := fun j ↦
  ⟨le_max_left _ _, max_le (hLU j) (min_le_right _ _)⟩
@[simp] theorem boxProject_eq_self {μ : EuclideanSpace ℝ (Fin P)} (hμ : μ ∈ euclideanBox L U) :
    boxProject L U μ = μ := by ext j; rw [boxProject_apply, min_eq_left (hμ j).2,
  max_eq_right (hμ j).1]
/-- Equivalence between coordinatewise box clamping `boxProject L U` and Hilbert metric projection
`Optimization.metricProj (euclideanBox L U)` when $L \le U$. -/
theorem boxProject_eq_metricProj (hLU : ∀ j, L j ≤ U j) (μ : EuclideanSpace ℝ (Fin P)) :
    boxProject L U μ = metricProj (euclideanBox L U) μ := by
  rw [eq_metricProj_iff (nonempty_euclideanBox_iff.mpr hLU) (isClosed_euclideanBox L U)
    (convex_euclideanBox L U)]; refine ⟨boxProject_mem_euclideanBox hLU μ, fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun j _ ↦ ?_
  change (y j - boxProject L U μ j) * (μ j - boxProject L U μ j) ≤ 0; by_cases h1 : μ j ≤ L j
  · rw [boxProject_apply, min_eq_left (h1.trans (hLU j)), max_eq_left h1]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hy j).1) (sub_nonpos.mpr h1)
  · by_cases h2 : U j ≤ μ j
    · rw [boxProject_apply, min_eq_right h2, max_eq_right (hLU j)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy j).2) (sub_nonneg.mpr h2)
    · push Not at h1 h2; rw [boxProject_apply, min_eq_left h2.le, max_eq_right h1.le, sub_self,
        mul_zero]
/-- Four-way first-order optimality equivalence on `euclideanBox L U` via
`Optimization.criticality_tfae`: vanishing criticality norm, variational inequality, negative
gradient in the normal cone, and vanishing projected gradient. -/
theorem criticalityNorm_eq_zero_tfae (hLU : ∀ j, L j ≤ U j) {μ : EuclideanSpace ℝ (Fin P)}
    (hμ : μ ∈ euclideanBox L U) (g : EuclideanSpace ℝ (Fin P)) :
    List.TFAE [criticalityNorm L U g μ = 0, ∀ ν ∈ euclideanBox L U, 0 ≤ ⟪g, ν - μ⟫_ℝ,
      -g ∈ normalCone (euclideanBox L U) μ, projectedGradient (euclideanBox L U) g μ = 0] := by
  have hbase := criticality_tfae (isClosed_euclideanBox L U) (convex_euclideanBox L U) hμ g
  have h1 : criticalityNorm L U g μ = 0 ↔ metricProj (euclideanBox L U) (μ - g) = μ := by
    rw [criticalityNorm_def, norm_eq_zero, sub_eq_zero, eq_comm, boxProject_eq_metricProj hLU]
  tfae_have 1 ↔ 2 := h1.trans (hbase.out 1 2); tfae_have 2 ↔ 3 := hbase.out 2 3
  tfae_have 3 ↔ 4 := hbase.out 3 4; tfae_finish
/-- Surrogate-to-FOM approximate criticality transfer: if $\mu$ is $\tau_{\mathrm{sub}}$-critical
for $g_{\mathrm{surr}}$ and $\|g_{\mathrm{surr}} - g_{\mathrm{FOM}}\| \le \Delta_g$, then $\mu$ is
$(\tau_{\mathrm{sub}} + \Delta_g)$-critical for $g_{\mathrm{FOM}}$. -/
theorem isApproxCritical_of_grad_error {gSurr gFOM μ : EuclideanSpace ℝ (Fin P)} {τ_sub Δg : ℝ}
    (hμ : μ ∈ euclideanBox L U) (hSurr : criticalityNorm L U gSurr μ ≤ τ_sub)
    (hErr : ‖gSurr - gFOM‖ ≤ Δg) : IsApproxCritical L U gFOM (τ_sub + Δg) μ := by
  refine ⟨hμ, ?_⟩; rw [criticalityNorm_def, show μ - boxProject L U (μ - gFOM) =
    (μ - boxProject L U (μ - gSurr)) + (boxProject L U (μ - gSurr) - boxProject L U (μ - gFOM))
      by abel]; have hbp := (norm_boxProject_sub_le L U (μ - gSurr) (μ - gFOM)).trans_eq
    (by rw [show (μ - gSurr) - (μ - gFOM) = gFOM - gSurr by abel, norm_sub_rev])
  exact (norm_add_le _ _).trans ((add_le_add le_rfl hbp).trans (add_le_add hSurr hErr))
end BoxImplicit

/-! ### 2. Outer Trust-Region Acceptance Logic and Exact Enrichment Reproduction -/
/-- Outcome of the outer trust-region step decision for a candidate iterate. -/
inductive OuterTRDecision where
  /-- Candidate accepted directly via the certified sufficient condition. -/ | acceptSufficient
  /-- Candidate rejected because the certified necessary condition fails. -/ | rejectNecessary
  /-- Candidate accepted after enrichment via error-aware decrease. -/ | acceptEASDC
  /-- Candidate rejected after enrichment when error-aware decrease fails. -/ | rejectEASDC
  deriving DecidableEq, Repr
/-- Boolean acceptance indicator for `OuterTRDecision`. -/
def OuterTRDecision.isAccepted : OuterTRDecision → Bool
  | .acceptSufficient | .acceptEASDC => true | .rejectNecessary | .rejectEASDC => false
@[simp] theorem OuterTRDecision.isAccepted_iff (d : OuterTRDecision) :
    d.isAccepted = true ↔ d = .acceptSufficient ∨ d = .acceptEASDC := by cases d <;> decide
/-- Three-stage outer trust-region acceptance rule with sufficient, necessary, and EASDC checks. -/
def outerTRDecision (jCurrAgc jCurrCand errCand jNextCand : ℝ) : OuterTRDecision :=
  if jCurrCand + errCand < jCurrAgc then .acceptSufficient
  else if ¬ (jCurrCand - errCand ≤ jCurrAgc) then .rejectNecessary
  else if jNextCand ≤ jCurrAgc then .acceptEASDC else .rejectEASDC
/-- Definitional unfolding of `outerTRDecision`. -/
theorem outerTRDecision_def (jCurrAgc jCurrCand errCand jNextCand : ℝ) :
    outerTRDecision jCurrAgc jCurrCand errCand jNextCand =
      if jCurrCand + errCand < jCurrAgc then .acceptSufficient
      else if ¬ (jCurrCand - errCand ≤ jCurrAgc) then .rejectNecessary
      else if jNextCand ≤ jCurrAgc then .acceptEASDC else .rejectEASDC := by rfl
section OuterProps
variable {jCurrStart jCurrAgc jCurrCand errCand jFOMCand jNextCand : ℝ}
/-- The certified sufficient condition implies strict EASDC upon exact FOM reproduction. -/
theorem easdc_of_sufficient_cond (hCert : |jCurrCand - jFOMCand| ≤ errCand)
    (hRepr : jNextCand = jFOMCand) (hSuff : jCurrCand + errCand < jCurrAgc) :
    jNextCand < jCurrAgc := by linarith [(abs_le.mp hCert).1]
/-- Failure of the certified necessary condition rules out EASDC upon exact FOM reproduction. -/
theorem not_easdc_of_not_necessary_cond (hCert : |jCurrCand - jFOMCand| ≤ errCand)
    (hRepr : jNextCand = jFOMCand) (hNotNec : ¬ (jCurrCand - errCand ≤ jCurrAgc)) :
    jCurrAgc < jNextCand := by linarith [(abs_le.mp hCert).2]
/-- Acceptance under `outerTRDecision` guarantees monotone outer decrease whenever the surrogate
bound and exact reproduction hold. -/
theorem outer_decrease_of_isAccepted (hCert : |jCurrCand - jFOMCand| ≤ errCand)
    (hRepr : jNextCand = jFOMCand) (hAgc : jCurrAgc ≤ jCurrStart)
    (hAcc : (outerTRDecision jCurrAgc jCurrCand errCand jNextCand).isAccepted = true) :
    jNextCand ≤ jCurrStart := by
  rw [outerTRDecision_def] at hAcc; split_ifs at hAcc with h1 _ h3 <;>
    simp only [OuterTRDecision.isAccepted_iff, reduceCtorEq, or_self] at hAcc
  · exact (easdc_of_sufficient_cond hCert hRepr h1).le.trans hAgc
  · exact h3.trans hAgc
end OuterProps
/-- Outer trust-region monotone decrease instantiated directly on `ParabolicProblem.rbObjective`
and `ParabolicProblem.rbObjErrBound` when the enriched space $V_{\mathrm{next}}$ contains the
high-fidelity primal and adjoint trajectories at $\mu_{\mathrm{cand}}$. -/
theorem ParabolicProblem.rbObjective_outer_decrease_of_isAccepted {V L D : Type*} {P K : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (prob : ParabolicProblem V L D P K) (V_curr V_next : Submodule ℝ V)
    [CompleteSpace V_curr] [CompleteSpace V_next] {μStart μAgc μCand : EuclideanSpace ℝ (Fin P)}
    (hu : ∀ i : Fin (K + 1), (prob.primalTrajectory μCand).val i ∈ V_next) (hp : ∀ i : Fin (K + 1),
      (prob.adjointTrajectory μCand (prob.primalTrajectory μCand)).val i ∈ V_next)
    (hAgc : prob.rbObjective V_curr μAgc ≤ prob.rbObjective V_curr μStart)
    (hAcc : (outerTRDecision (prob.rbObjective V_curr μAgc) (prob.rbObjective V_curr μCand)
      (prob.rbObjErrBound V_curr μCand) (prob.rbObjective V_next μCand)).isAccepted = true) :
    prob.rbObjective V_next μCand ≤ prob.rbObjective V_curr μStart :=
  outer_decrease_of_isAccepted (by rw [abs_sub_comm]; exact prob.abs_rbObjective_sub_le V_curr _)
    (by rw [ParabolicProblem.rbObjective_def, ParabolicProblem.reducedObjective_def,
      (prob.rb_reproduces_of_mem V_next hu hp).1]) hAgc hAcc

/-! ### 3. Safeguarded Quasi-Newton Direction and Projected Armijo Backtracking -/
section SearchDir
variable {P : ℕ} (HInv : Matrix (Fin P) (Fin P) ℝ)
/-- Safeguarded inverse-BFGS direction selecting $-\tilde{\mathcal{H}} g$ or $-g$. -/
def rawSearchDir (g : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  if dotProduct (-g.ofLp) (HInv.mulVec g.ofLp) < 0 then WithLp.toLp 2 (-(HInv.mulVec g.ofLp))
  else -g
/-- Definitional unfolding of `rawSearchDir`. -/
theorem rawSearchDir_def (g : EuclideanSpace ℝ (Fin P)) :
    rawSearchDir HInv g = if dotProduct (-g.ofLp) (HInv.mulVec g.ofLp) < 0 then
      WithLp.toLp 2 (-(HInv.mulVec g.ofLp)) else -g := by rfl
/-- Normalized search direction $\tilde{d} / \|\tilde{d}\|$ when $\tilde{d} \ne 0$, else $0$. -/
def searchDir (g : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  let d := rawSearchDir HInv g; if ‖d‖ ≠ 0 then ‖d‖⁻¹ • d else 0
/-- Definitional unfolding of `searchDir`. -/
theorem searchDir_def (g : EuclideanSpace ℝ (Fin P)) :
    searchDir HInv g = (let d := rawSearchDir HInv g; if ‖d‖ ≠ 0 then ‖d‖⁻¹ • d else 0) := by rfl
/-- Strict descent property $\langle g, \tilde{d} \rangle < 0$ for `rawSearchDir` when
$g \ne 0$. -/
theorem inner_rawSearchDir_lt_zero {g : EuclideanSpace ℝ (Fin P)} (hg : g ≠ 0) :
    ⟪g, rawSearchDir HInv g⟫_ℝ < 0 := by
  rw [rawSearchDir_def]
  split_ifs with h
  · convert h using 1
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (-(HInv.mulVec g.ofLp j)) * g.ofLp j = (-g.ofLp j) * HInv.mulVec g.ofLp j
    ring
  · rw [inner_neg_right, real_inner_self_eq_norm_sq, Left.neg_neg_iff]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg)
private lemma rawSearchDir_ne_zero {g : EuclideanSpace ℝ (Fin P)} (hg : g ≠ 0) :
    rawSearchDir HInv g ≠ 0 := fun h0 ↦ by
  have hlt := inner_rawSearchDir_lt_zero HInv hg; rw [h0, inner_zero_right] at hlt; linarith
/-- Strict descent property $\langle g, d \rangle < 0$ for the normalized `searchDir` when
$g \ne 0$. -/
theorem inner_searchDir_lt_zero {g : EuclideanSpace ℝ (Fin P)} (hg : g ≠ 0) :
    ⟪g, searchDir HInv g⟫_ℝ < 0 := by
  have hd := rawSearchDir_ne_zero HInv hg; rw [searchDir_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (norm_ne_zero_iff.mpr hd) h, real_inner_smul_right]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hd)) (inner_rawSearchDir_lt_zero _ hg)
/-- Unit norm $\|d\| = 1$ of `searchDir HInv g` whenever $g \ne 0$. -/
theorem norm_searchDir_eq_one {g : EuclideanSpace ℝ (Fin P)} (hg : g ≠ 0) :
    ‖searchDir HInv g‖ = 1 := by
  have hd := rawSearchDir_ne_zero HInv hg; rw [searchDir_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (norm_ne_zero_iff.mpr hd) h, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hd)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
/-- Universal norm bound $\|d\| \le 1$ for `searchDir HInv g`. -/
theorem norm_searchDir_le_one (g : EuclideanSpace ℝ (Fin P)) : ‖searchDir HInv g‖ ≤ 1 := by
  by_cases hg : g = 0; · simp [hg, searchDir_def, rawSearchDir_def]
  rw [norm_searchDir_eq_one HInv hg]
end SearchDir
section Backtracking
variable {P : ℕ}
/-- When the inverse-Hessian approximation `HInv` is positive definite and $g \ne 0$, the
safeguarded quasi-Newton formula selects the un-reverted direction $-\tilde{\mathcal{H}} g$. -/
theorem rawSearchDir_eq_neg_mulVec_of_posDef {HInv : Matrix (Fin P) (Fin P) ℝ} (hH : HInv.PosDef)
    {g : EuclideanSpace ℝ (Fin P)} (hg : g ≠ 0) :
    rawSearchDir HInv g = WithLp.toLp 2 (-(HInv.mulVec g.ofLp)) := by
  have hpos : 0 < dotProduct g.ofLp (HInv.mulVec g.ofLp) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos fun h0 ↦
      hg (PiLp.ext fun i ↦ congrFun h0 i)
  rw [rawSearchDir_def, ite_eq_left_iff.mpr fun h ↦ absurd (by rw [neg_dotProduct]; linarith) h]
private lemma searchDir_one_of_ne_zero {g : EuclideanSpace ℝ (Fin P)} (hg : g ≠ 0) :
    searchDir (1 : Matrix (Fin P) (Fin P) ℝ) g = -(‖g‖⁻¹ • g) := by
  have h1 : rawSearchDir (1 : Matrix (Fin P) (Fin P) ℝ) g = -g := by
    rw [rawSearchDir_eq_neg_mulVec_of_posDef Matrix.PosDef.one hg, Matrix.one_mulVec]; rfl
  have hnorm_ne : ‖-g‖ ≠ 0 := by simpa only [norm_neg] using norm_ne_zero_iff.mpr hg
  rw [searchDir_def, h1]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hnorm_ne h, norm_neg, smul_neg]
section ArmijoExplicit
variable (L U : Fin P → ℝ)
/-- Projected backtracking trial iterate $P_{\mathcal{P}}(\mu + \alpha_0 \kappa^k d)$. -/
def backtrackTrial (μ d : EuclideanSpace ℝ (Fin P)) (α0 κ_bt : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin P) := boxProject L U (μ + (α0 * κ_bt ^ k) • d)
/-- Definitional unfolding of `backtrackTrial`. -/
theorem backtrackTrial_def (μ d : EuclideanSpace ℝ (Fin P)) (α0 κ_bt : ℝ) (k : ℕ) :
    backtrackTrial L U μ d α0 κ_bt k = boxProject L U (μ + (α0 * κ_bt ^ k) • d) := by rfl
/-- Projected Armijo sufficient-decrease condition. -/
def IsArmijoStep (J : EuclideanSpace ℝ (Fin P) → ℝ) (μ d : EuclideanSpace ℝ (Fin P))
    (α0 κ_bt α_arm : ℝ) (k : ℕ) : Prop := α_arm / (α0 * κ_bt ^ k) *
  ‖μ - backtrackTrial L U μ d α0 κ_bt k‖ ^ 2 ≤ J μ - J (backtrackTrial L U μ d α0 κ_bt k)
/-- Constrained backtracking acceptance predicate with step-length cutoff and trust-region check. -/
def IsCutoffArmijoStep (J : EuclideanSpace ℝ (Fin P) → ℝ) (Tset : Set (EuclideanSpace ℝ (Fin P)))
    (μ d : EuclideanSpace ℝ (Fin P)) (α0 κ_bt α_arm ε_cutoff : ℝ) (k : ℕ) : Prop :=
  IsArmijoStep L U J μ d α0 κ_bt α_arm k ∧
    ε_cutoff ≤ ‖μ - backtrackTrial L U μ d α0 κ_bt k‖ ∧ backtrackTrial L U μ d α0 κ_bt k ∈ Tset
variable (J : EuclideanSpace ℝ (Fin P) → ℝ) (Tset : Set (EuclideanSpace ℝ (Fin P)))
  (μ d : EuclideanSpace ℝ (Fin P)) (α0 κ_bt α_arm ε_cutoff : ℝ) (k : ℕ)
@[simp, grind =] theorem isArmijoStep_iff : IsArmijoStep L U J μ d α0 κ_bt α_arm k ↔
    α_arm / (α0 * κ_bt ^ k) * ‖μ - backtrackTrial L U μ d α0 κ_bt k‖ ^ 2 ≤
      J μ - J (backtrackTrial L U μ d α0 κ_bt k) := by rfl
@[simp, grind =] theorem isCutoffArmijoStep_iff :
    IsCutoffArmijoStep L U J Tset μ d α0 κ_bt α_arm ε_cutoff k ↔
      IsArmijoStep L U J μ d α0 κ_bt α_arm k ∧ ε_cutoff ≤ ‖μ - backtrackTrial L U μ d α0 κ_bt k‖ ∧
        backtrackTrial L U μ d α0 κ_bt k ∈ Tset := by rfl
end ArmijoExplicit
variable {L U : Fin P → ℝ} {J : EuclideanSpace ℝ (Fin P) → ℝ} {μ d : EuclideanSpace ℝ (Fin P)}
  {α0 κ_bt α_arm : ℝ}
/-- Feasibility of every projected backtracking trial iterate in `euclideanBox L U`. -/
theorem backtrackTrial_mem_euclideanBox (hLU : ∀ j, L j ≤ U j) (μ d : EuclideanSpace ℝ (Fin P))
    (α0 κ_bt : ℝ) (k : ℕ) : backtrackTrial L U μ d α0 κ_bt k ∈ euclideanBox L U :=
  boxProject_mem_euclideanBox hLU _
/-- Monotone surrogate decrease along an accepted projected Armijo step. -/
theorem objective_le_of_isArmijoStep {k : ℕ} (hArm_nn : 0 ≤ α_arm) (hα0 : 0 < α0) (hκ : 0 < κ_bt)
    (hStep : IsArmijoStep L U J μ d α0 κ_bt α_arm k) :
    J (backtrackTrial L U μ d α0 κ_bt k) ≤ J μ := by
  rw [isArmijoStep_iff] at hStep; linarith [mul_nonneg (div_nonneg hArm_nn
    (mul_pos hα0 (pow_pos hκ k)).le) (sq_nonneg ‖μ - backtrackTrial L U μ d α0 κ_bt k‖)]
/-- Step displacement bound $\|P_{\mathcal{P}}(\mu + \alpha_0 \kappa^k d) - \mu\| \le
\alpha_0 \kappa^k$. -/
theorem norm_backtrackTrial_sub_le (hμ : μ ∈ euclideanBox L U) (hα0 : 0 ≤ α0) (hκ0 : 0 ≤ κ_bt)
    (hd : ‖d‖ ≤ 1) (k : ℕ) : ‖backtrackTrial L U μ d α0 κ_bt k - μ‖ ≤ α0 * κ_bt ^ k := by
  have hs : 0 ≤ α0 * κ_bt ^ k := mul_nonneg hα0 (pow_nonneg hκ0 k)
  calc ‖backtrackTrial L U μ d α0 κ_bt k - μ‖
      = ‖boxProject L U (μ + (α0 * κ_bt ^ k) • d) - boxProject L U μ‖ := by
          rw [backtrackTrial_def, boxProject_eq_self hμ]
    _ ≤ ‖(μ + (α0 * κ_bt ^ k) • d) - μ‖ := norm_boxProject_sub_le L U _ _
    _ = (α0 * κ_bt ^ k) * ‖d‖ := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs]
    _ ≤ α0 * κ_bt ^ k := mul_le_of_le_one_right hs hd
/-- Uniform initial-step displacement bound $\|P_{\mathcal{P}}(\mu + \alpha_0 \kappa^k d) - \mu\|
\le \alpha_0$ for $\kappa \in [0, 1]$. -/
theorem norm_backtrackTrial_sub_le_init (hμ : μ ∈ euclideanBox L U) (hα0 : 0 ≤ α0)
    (hκ0 : 0 ≤ κ_bt) (hκ1 : κ_bt ≤ 1) (hd : ‖d‖ ≤ 1) (k : ℕ) :
    ‖backtrackTrial L U μ d α0 κ_bt k - μ‖ ≤ α0 :=
  (norm_backtrackTrial_sub_le hμ hα0 hκ0 hd k).trans
    (mul_le_of_le_one_right hα0 (pow_le_one₀ hκ0 hκ1))
private lemma le_add_fderiv_add_div_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hconv : Convex ℝ Ω) {J : E → ℝ} {J' : E → E →L[ℝ] ℝ} {L_lip : ℝ}
    (hDeriv : ∀ z ∈ Ω, HasFDerivAt J (J' z) z)
    (hLip : ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, ∀ w : E, J' z₁ w - J' z₂ w ≤ L_lip * ‖z₁ - z₂‖ * ‖w‖)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) : J y ≤ J x + J' x (y - x) + (L_lip / 2) * ‖y - x‖ ^ 2 := by
  let v : E := y - x; have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ Ω := fun t ht ↦ by
    rw [show x + t • v = (1 - t) • x + t • y by dsimp [v]; rw [sub_smul, one_smul, smul_sub]; abel]
    exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let φ : ℝ → ℝ := fun t ↦ J (x + t • v) - t * J' x v - (L_lip / 2) * ‖v‖ ^ 2 * t ^ 2
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (J' (x + t • v) v - J' x v - L_lip * ‖v‖ ^ 2 * t) t := fun t ht ↦
    ((HasFDerivAt.comp_hasDerivAt t (hDeriv _ (hseg t ht))
      (by simpa using ((hasDerivAt_id t).smul_const v).const_add x)).sub
      (by simpa using (hasDerivAt_id t).mul_const (J' x v))).sub
      (by convert (hasDerivAt_pow 2 t).const_mul ((L_lip / 2) * ‖v‖ ^ 2) using 1; ring)
  have hanti : AntitoneOn φ (Set.Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hφ t (interior_subset ht)).deriv]; have hcs : J' (x + t • v) v - J' x v ≤
        L_lip * ‖v‖ ^ 2 * t := (hLip _ (hseg t (interior_subset ht)) x hx v).trans_eq <| by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (interior_subset ht).1]; ring
      linarith
  have h10 : φ 1 ≤ φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = J x := (by simp [φ])
  have hφ1 : φ 1 = J y - J' x (y - x) - (L_lip / 2) * ‖y - x‖ ^ 2 := (by simp [φ, v]); linarith
/-- Quadratic descent lemma for $C^1$ functionals with $L$-Lipschitz gradient on a convex set. -/
theorem quadratic_upper_bound_of_lipschitz_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hconv : Convex ℝ Ω)
    {J : E → ℝ} {gradJ : E → E} {L_lip : ℝ} (hGrad : ∀ z ∈ Ω, HasGradientAt J (gradJ z) z)
    (hLip : ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, ‖gradJ z₁ - gradJ z₂‖ ≤ L_lip * ‖z₁ - z₂‖) {x y : E}
    (hx : x ∈ Ω) (hy : y ∈ Ω) : J y ≤ J x + ⟪gradJ x, y - x⟫_ℝ + (L_lip / 2) * ‖y - x‖ ^ 2 := by
  have h := le_add_fderiv_add_div_two hconv (J' := fun z ↦ InnerProductSpace.toDual ℝ E (gradJ z))
    (fun z hz ↦ (hGrad z hz).hasFDerivAt) (fun z₁ hz₁ z₂ hz₂ w ↦ by
      rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
        ← inner_sub_left]; exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hLip z₁ hz₁ z₂ hz₂) (norm_nonneg w))) hx hy
  rwa [InnerProductSpace.toDual_apply_apply] at h
section AgcExistence
variable {gradJ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
private lemma exists_armijoStep_neg_smul_grad (hLU : ∀ j, L j ≤ U j) (hμ : μ ∈ euclideanBox L U)
    (hcrit : criticalityNorm L U (gradJ μ) μ ≠ 0) {c L_lip : ℝ} (hc : 0 < c) (hα0 : 0 < α0)
    (hκ0 : 0 < κ_bt) (hκ1 : κ_bt < 1) (hArm_lt : α_arm < 1 / c) (hL : 0 ≤ L_lip)
    (hGrad : ∀ z ∈ euclideanBox L U, HasGradientAt J (gradJ z) z) (hLip : ∀ z₁ ∈ euclideanBox L U,
      ∀ z₂ ∈ euclideanBox L U, ‖gradJ z₁ - gradJ z₂‖ ≤ L_lip * ‖z₁ - z₂‖) :
    ∃ k : ℕ, IsArmijoStep L U J μ (-(c • gradJ μ)) α0 κ_bt α_arm k ∧
      backtrackTrial L U μ (-(c • gradJ μ)) α0 κ_bt k ≠ μ := by
  let Ω := euclideanBox L U; let g := gradJ μ
  have hex_k : ∃ k : ℕ, (L_lip / 2) * (α0 * κ_bt ^ k) ≤ 1 / c - α_arm := by
    rcases eq_or_lt_of_le hL with rfl | _; · exact ⟨0, by linarith⟩
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (L_lip / 2) * (α0 * κ_bt ^ k)) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hκ0.le hκ1).const_mul α0).const_mul
        (L_lip / 2)
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (ge_mem_nhds (sub_pos.mpr hArm_lt))); exact ⟨k, hk k le_rfl⟩
  obtain ⟨k, hk⟩ := hex_k; let sk := α0 * κ_bt ^ k; have hsk : 0 < sk := mul_pos hα0 (pow_pos hκ0 k)
  have hpk_eq : backtrackTrial L U μ (-(c • g)) α0 κ_bt k = metricProj Ω (μ - (sk * c) • g) := by
    rw [backtrackTrial_def, boxProject_eq_metricProj hLU, smul_neg, smul_smul, ← sub_eq_add_neg]
  have hne : backtrackTrial L U μ (-(c • g)) α0 κ_bt k ≠ μ := by
    rw [hpk_eq]; intro heq; have hvi := (eq_metricProj_iff (nonempty_euclideanBox_iff.mpr hLU)
      (isClosed_euclideanBox L U) (convex_euclideanBox L U)).mp heq.symm
    refine hcrit (((criticalityNorm_eq_zero_tfae hLU hμ g).out 1 2).mpr fun ν hν ↦ ?_)
    have hle := hvi.2 ν hν; rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left] at hle
    nlinarith [mul_pos hsk hc]
  refine ⟨k, ?_, hne⟩; rw [isArmijoStep_iff]; set pk := backtrackTrial L U μ (-(c • g)) α0 κ_bt k
  have hquad := quadratic_upper_bound_of_lipschitz_grad (convex_euclideanBox L U)
    hGrad hLip hμ (backtrackTrial_mem_euclideanBox hLU μ (-(c • g)) α0 κ_bt k)
  have hdesc : ⟪g, pk - μ⟫_ℝ ≤ -(1 / (sk * c)) * ‖pk - μ‖ ^ 2 := by
    rw [hpk_eq]; exact inner_neg_smul_metricProj_le (isClosed_euclideanBox L U)
      (convex_euclideanBox L U) hμ g (mul_pos hsk hc)
  rw [norm_sub_rev pk μ] at hquad hdesc; have hcoeff : α_arm / sk ≤ 1 / (sk * c) - L_lip / 2 := by
    rw [div_le_iff₀ hsk]; have : (1 / (sk * c) - L_lip / 2) * sk = 1 / c - (L_lip / 2) * sk :=
      (by field_simp [hsk.ne', hc.ne']); linarith
  linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖μ - pk‖)]
/-- Existence of a non-stagnating projected Armijo step (approximate generalized Cauchy point)
along $-\nabla J(\mu)$ when $\mu$ is non-critical and $\alpha_{\mathrm{arm}} < 1$. -/
theorem exists_agc_armijoStep (hLU : ∀ j, L j ≤ U j) (hμ : μ ∈ euclideanBox L U)
    (hcrit : criticalityNorm L U (gradJ μ) μ ≠ 0) {L_lip : ℝ} (hα0 : 0 < α0) (hκ0 : 0 < κ_bt)
    (hκ1 : κ_bt < 1) (hArm1 : α_arm < 1) (hL : 0 ≤ L_lip)
    (hGrad : ∀ z ∈ euclideanBox L U, HasGradientAt J (gradJ z) z) (hLip : ∀ z₁ ∈ euclideanBox L U,
      ∀ z₂ ∈ euclideanBox L U, ‖gradJ z₁ - gradJ z₂‖ ≤ L_lip * ‖z₁ - z₂‖) :
    ∃ k : ℕ, IsArmijoStep L U J μ (-gradJ μ) α0 κ_bt α_arm k ∧
      backtrackTrial L U μ (-gradJ μ) α0 κ_bt k ≠ μ := by
  simpa only [one_smul] using exists_armijoStep_neg_smul_grad hLU hμ hcrit one_pos hα0 hκ0 hκ1
    (by simpa using hArm1) hL hGrad hLip
/-- Existence of a non-stagnating projected Armijo step (AGC) along the normalized steepest-descent
direction `searchDir 1 (gradJ μ)` when $\mu$ is non-critical and $0 < \alpha_{\mathrm{arm}} <
\|\nabla J(\mu)\|$. -/
theorem exists_agc_armijoStep_searchDir (hLU : ∀ j, L j ≤ U j) (hμ : μ ∈ euclideanBox L U)
    (hcrit : criticalityNorm L U (gradJ μ) μ ≠ 0) {L_lip : ℝ} (hα0 : 0 < α0) (hκ0 : 0 < κ_bt)
    (hκ1 : κ_bt < 1) (hArm0 : 0 < α_arm) (hArm_lt : α_arm < ‖gradJ μ‖) (hL : 0 ≤ L_lip)
    (hGrad : ∀ z ∈ euclideanBox L U, HasGradientAt J (gradJ z) z) (hLip : ∀ z₁ ∈ euclideanBox L U,
      ∀ z₂ ∈ euclideanBox L U, ‖gradJ z₁ - gradJ z₂‖ ≤ L_lip * ‖z₁ - z₂‖) :
    ∃ k : ℕ, IsArmijoStep L U J μ (searchDir 1 (gradJ μ)) α0 κ_bt α_arm k ∧
      backtrackTrial L U μ (searchDir 1 (gradJ μ)) α0 κ_bt k ≠ μ := by
  have hg_pos := lt_trans hArm0 hArm_lt; rw [searchDir_one_of_ne_zero (norm_ne_zero_iff.mp
    hg_pos.ne')]; exact exists_armijoStep_neg_smul_grad hLU hμ hcrit (inv_pos.mpr hg_pos) hα0 hκ0
    hκ1 (by simpa [one_div, inv_inv] using hArm_lt) hL hGrad hLip
end AgcExistence
end Backtracking

/-! ### 4. RB & ML Subproblem Surrogates, Relaxed Trust Region, and Inner Loop -/
/-- Reduced-basis subproblem surrogate storing a complete reduced subspace and snapshot history. -/
structure RBSurrogate (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : ℕ) where
  /-- Current reduced basis subspace $V_{\mathrm{RB}} \subseteq V$. -/ subspace : Submodule ℝ V
  /-- Completeness of `subspace`. -/ complete : CompleteSpace subspace
  /-- Ordered parameter history $(\mu_1, \dots, \mu_{N_{\mathrm{train}}})$. -/
  trainHistory : List (EuclideanSpace ℝ (Fin P))
namespace RBSurrogate
/-- Empty initial reduced-basis surrogate on $\bot$. -/
def empty (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : ℕ) : RBSurrogate V P :=
  { subspace := ⊥, complete := inferInstance, trainHistory := [] }
section Basic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : ℕ} (s : RBSurrogate V P)
/-- Extends `s.subspace` by primal and adjoint POD modes via `extendRBSubspace`. -/
def extendSubspace {rPr rAd : ℕ} (phiPr : Fin rPr → V) (phiAd : Fin rAd → V)
    [hcomp : CompleteSpace (ParabolicProblem.extendRBSubspace s.subspace phiPr phiAd)] :
    RBSurrogate V P := { subspace := ParabolicProblem.extendRBSubspace s.subspace phiPr phiAd
                         complete := hcomp, trainHistory := s.trainHistory }
/-- Monotonicity $V_{\mathrm{RB}}^{(i)} \subseteq V_{\mathrm{RB}}^{(i+1)}$ under
`extendSubspace`. -/
theorem subspace_le_extendSubspace {rPr rAd : ℕ} (phiPr : Fin rPr → V) (phiAd : Fin rAd → V)
    [CompleteSpace (ParabolicProblem.extendRBSubspace s.subspace phiPr phiAd)] :
    s.subspace ≤ (s.extendSubspace phiPr phiAd).subspace :=
  ParabolicProblem.le_extendRBSubspace s.subspace phiPr phiAd
/-- Appends a newly evaluated parameter $\mu$ to `trainHistory`. -/
def recordSample (μ : EuclideanSpace ℝ (Fin P)) : RBSurrogate V P :=
  { s with trainHistory := s.trainHistory ++ [μ] }
/-- Appends `μ` to `trainHistory` and retains only the last `maxSamples` parameters, modeling the
fixed-capacity sliding-window buffer of Definition 5.2(IV) and Subsection 6.2. -/
def recordWindowSample (maxSamples : ℕ) (μ : EuclideanSpace ℝ (Fin P)) : RBSurrogate V P :=
  let hist := s.trainHistory ++ [μ]
  { s with trainHistory := hist.drop (hist.length - maxSamples) }
@[simp] theorem recordWindowSample_length (maxSamples : ℕ) (μ : EuclideanSpace ℝ (Fin P)) :
    (s.recordWindowSample maxSamples μ).trainHistory.length =
      min (s.trainHistory.length + 1) maxSamples := by
  simp only [recordWindowSample, List.length_drop, List.length_append, List.length_singleton]
  omega
theorem recordWindowSample_eq_recordSample_of_lt {maxSamples : ℕ} (μ : EuclideanSpace ℝ (Fin P))
    (hlt : s.trainHistory.length < maxSamples) :
    s.recordWindowSample maxSamples μ = s.recordSample μ := by
  simp only [recordWindowSample, recordSample]
  have hzero : (s.trainHistory ++ [μ]).length - maxSamples = 0 := by
    rw [List.length_append, List.length_singleton]; omega
  rw [hzero, List.drop_zero]
private lemma forall_eq_of_append_singleton_eq_cons {α : Type*} :
    ∀ (a : α) (xs : List α) (b : α), xs ++ [b] = a :: xs → a = b ∧ ∀ z ∈ xs, z = b
  | a, [], b, h => by
    simp only [List.nil_append, List.cons.injEq, and_true] at h
    exact ⟨h.symm, fun _ hz ↦ by simp at hz⟩
  | a, y :: ys, b, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨hya, htail⟩ := h
    obtain ⟨hyb, hys⟩ := forall_eq_of_append_singleton_eq_cons y ys b htail
    refine ⟨hya.symm.trans hyb, fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact hyb
    · exact hys z hmem
/-- Shifting a full sliding window of length `maxSamples > 0` by a parameter `μ` that differs from
at least one parameter currently in the window produces a strictly distinct `trainHistory`. -/
theorem recordWindowSample_trainHistory_ne_of_exists_ne {maxSamples : ℕ} (hpos : 0 < maxSamples)
    (hlen : s.trainHistory.length = maxSamples) {μ : EuclideanSpace ℝ (Fin P)}
    (hne : ∃ ν ∈ s.trainHistory, ν ≠ μ) :
    (s.recordWindowSample maxSamples μ).trainHistory ≠ s.trainHistory := by
  cases hhist : s.trainHistory with
  | nil => simp [hhist] at hlen; omega
  | cons x xs =>
    have hdrop : (s.recordWindowSample maxSamples μ).trainHistory = xs ++ [μ] := by
      simp only [recordWindowSample, hhist, List.cons_append]
      have hlen' : xs.length + 1 = maxSamples := by simpa [hhist] using hlen
      rw [show (x :: (xs ++ [μ])).length - maxSamples = 1 by
        rw [List.length_cons, List.length_append, List.length_singleton]; omega,
        List.drop_succ_cons, List.drop_zero]
    rw [hdrop]
    intro heq
    obtain ⟨hx, hxs⟩ := forall_eq_of_append_singleton_eq_cons x xs μ heq
    rcases hne with ⟨ν, hmem, hne_ν⟩
    rw [hhist] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem_xs
    · exact hne_ν hx
    · exact hne_ν (hxs ν hmem_xs)
end Basic
section Eval
variable {V L D : Type*} {P K : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  (s : RBSurrogate V P) (prob : ParabolicProblem V L D P K)
local instance instCompleteSubspaceEval : CompleteSpace s.subspace := s.complete
/-- Evaluates $\mathcal{J}_{\mathrm{RB}}(\mu)$ on `s.subspace`. -/
def evalObjective (μ : EuclideanSpace ℝ (Fin P)) : ℝ := prob.rbObjective s.subspace μ
/-- Evaluates $\nabla_\mu \mathcal{J}_{\mathrm{RB}}(\mu)$ on `s.subspace`. -/
def evalGradient (aDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (fDeriv : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P))) (μ : EuclideanSpace ℝ (Fin P)) :
    EuclideanSpace ℝ (Fin P) := prob.rbGradient s.subspace aDeriv fDeriv regDeriv μ
/-- Certified objective error estimator $\Delta^{\mathcal{J}_{\mathrm{RB}}}(\mu)$. -/
def estObjective (μ : EuclideanSpace ℝ (Fin P)) : ℝ := prob.rbObjErrBound s.subspace μ
/-- Certified partial-derivative error estimator on `s.subspace`. -/
def estPartialDeriv (fDerivDir : StrongDual ℝ V) (gammaAUB : ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ := prob.rbGradErrBound s.subspace fDerivDir gammaAUB μ
/-- Certified objective accuracy $|\mathcal{J}_h(\mu) - \mathcal{J}_{\mathrm{RB}}(\mu)| \le
\Delta^{\mathcal{J}_{\mathrm{RB}}}(\mu)$ for `RBSurrogate`. -/
theorem abs_evalObjective_sub_le (μ : EuclideanSpace ℝ (Fin P)) :
    |prob.reducedObjective μ - s.evalObjective prob μ| ≤ s.estObjective prob μ :=
  prob.abs_rbObjective_sub_le s.subspace μ
/-- Flattened space-time RB DoF vector in $\mathbb{R}^{(K+1) N}$ relative to $\psi$. -/
def dofVector {N : ℕ} (psi : Fin N → V) (μ : EuclideanSpace ℝ (Fin P)) :
    EuclideanSpace ℝ (Fin ((K + 1) * N)) := WithLp.toLp 2 fun idx : Fin ((K + 1) * N) ↦
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 idx
  prob.rbDofCoeff s.subspace psi μ ⟨idx.val / N, (Nat.div_lt_iff_lt_mul hN).mpr idx.isLt⟩
    ⟨idx.val % N, Nat.mod_lt _ hN⟩
@[simp] theorem dofVector_mlDofIndex {N : ℕ} (psi : Fin N → V) (μ : EuclideanSpace ℝ (Fin P))
    (k : Fin (K + 1)) (n : Fin N) :
    s.dofVector prob psi μ (mlDofIndex K N k n) = prob.rbDofCoeff s.subspace psi μ k n := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 n
  rw [dofVector, PiLp.toLp_apply]; dsimp only
  congr 1 <;> apply Fin.ext <;> dsimp only <;> rw [mlDofIndex_val]
  · rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt n.isLt, add_zero]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt n.isLt]
/-- Assembled supervised training pairs $(\mu_j, \underline{u_{\mathrm{RB}}(\mu_j)})$. -/
def trainingSamples {N : ℕ} (psi : Fin N → V) :
    List (EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin ((K + 1) * N))) :=
  s.trainHistory.map fun μ ↦ (μ, s.dofVector prob psi μ)
/-- Shifting a full sliding window produces a strictly distinct list of supervised training pairs
whenever `μ` differs from at least one parameter in the previous window. -/
theorem trainingSamples_recordWindowSample_ne_of_exists_ne {N : ℕ} (psi : Fin N → V)
    {maxSamples : ℕ} (hpos : 0 < maxSamples) (hlen : s.trainHistory.length = maxSamples)
    {μ : EuclideanSpace ℝ (Fin P)} (hne : ∃ ν ∈ s.trainHistory, ν ≠ μ) :
    (s.recordWindowSample maxSamples μ).trainingSamples prob psi ≠
      s.trainingSamples prob psi := by
  intro heq
  apply s.recordWindowSample_trainHistory_ne_of_exists_ne hpos hlen hne
  have hfst := congrArg (List.map Prod.fst) heq
  simpa [trainingSamples, List.map_map, Function.comp_def] using hfst
end Eval
end RBSurrogate

/-- Subproblem ML surrogate $M^{(i,m)}_{\mathrm{ML}}$ (Section 5.2, Definition 5.3) storing its
learned operator $T^{(i,m)}$ together with the training dataset $\mathcal{M}_{\mathrm{train}}$
from its most recent training call. -/
structure MLSubproblemSurrogate (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P K N : ℕ) where
  /-- Underlying time-vectorized differentiable coefficient surrogate $T^{(i,m)}$. -/
  surrogate : MLSurrogate V P K N
  /-- Training dataset $\mathcal{M}_{\mathrm{train}}$ at the most recent training invocation, or
  `none` prior to the first training call. -/
  lastTrainSamples :
    Option (List (EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin ((K + 1) * N))))
namespace MLSubproblemSurrogate
section Basic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P K N : ℕ}
/-- Zero-operator initialization $T^{(i,0)} = 0$ prior to local training. -/
def initZero (basis : Fin N → V) : MLSubproblemSurrogate V P K N :=
  { surrogate :=
      { basis := basis
        T := 0
        TDeriv := 0
        hasFDerivAt_T := fun μ ↦ hasFDerivAt_const 0 μ
        zero_init := fun _ _ ↦ rfl
        zero_init_deriv := fun _ _ _ ↦ rfl }
    lastTrainSamples := none }
@[simp] theorem initZero_T (basis : Fin N → V) (μ : EuclideanSpace ℝ (Fin P)) :
    (initZero (P := P) (K := K) basis).surrogate.T μ = 0 := by rfl
@[simp] theorem initZero_lastTrainSamples (basis : Fin N → V) :
    (initZero (P := P) (K := K) basis).lastTrainSamples = none := by rfl
variable (m : MLSubproblemSurrogate V P K N)
  {samples : List (EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin ((K + 1) * N)))}
  (trainer : List (EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin ((K + 1) * N))) →
    MLSurrogate V P K N)
/-- Retrains `m` on `samples` whenever `samples` differs from the dataset recorded at the last
training call (`m.lastTrainSamples ≠ some samples`), and skips retraining unchanged otherwise
(Definition 5.3(III)). -/
def retrainIfChanged (samples : List (EuclideanSpace ℝ (Fin P) ×
    EuclideanSpace ℝ (Fin ((K + 1) * N)))) : MLSubproblemSurrogate V P K N :=
  if m.lastTrainSamples = some samples then m
  else { surrogate := trainer samples, lastTrainSamples := some samples }
/-- Retraining is skipped unchanged when the training dataset is identical to the previous
training call. -/
theorem retrainIfChanged_eq_self_of_eq (hEq : m.lastTrainSamples = some samples) :
    m.retrainIfChanged trainer samples = m := by simp [retrainIfChanged, hEq]
/-- Retraining updates `surrogate` and `lastTrainSamples` whenever the training dataset has
changed since the previous training call (or no training has occurred yet). -/
theorem retrainIfChanged_of_ne (hNe : m.lastTrainSamples ≠ some samples) :
    (m.retrainIfChanged trainer samples).surrogate = trainer samples ∧
      (m.retrainIfChanged trainer samples).lastTrainSamples = some samples := by
  simp [retrainIfChanged, hNe]
/-- Retraining is triggered whenever the sample count differs from the previous training call, or
prior to the first training call. -/
theorem retrainIfChanged_of_length_ne
    (hNe : ∀ prev, m.lastTrainSamples = some prev → samples.length ≠ prev.length) :
    (m.retrainIfChanged trainer samples).surrogate = trainer samples ∧
      (m.retrainIfChanged trainer samples).lastTrainSamples = some samples :=
  m.retrainIfChanged_of_ne trainer fun hEq ↦ hNe samples hEq rfl
end Basic
section Eval
variable {V L D : Type*} {P K N : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [NormedAddCommGroup L] [InnerProductSpace ℝ L] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] (m : MLSubproblemSurrogate V P K N) (prob : ParabolicProblem V L D P K)
/-- Evaluates $\mathcal{J}_{\mathrm{ML}}(\mu)$. -/
def evalObjective (μ : EuclideanSpace ℝ (Fin P)) : ℝ := m.surrogate.objectiveVal prob μ
/-- Evaluates $\nabla_\mu \mathcal{J}_{\mathrm{ML}}(\mu)$. -/
def evalGradient (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin P)))
    (μ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  m.surrogate.mlGradient prob regDeriv μ
/-- Under a fixed-length sliding training window of size $N_{\mathrm{train}} > 0$ (Definition
5.2(IV) and Subsection 6.2), shifting the window with a parameter distinct from at least one
sample in the window preserves the dataset length while still triggering retraining in
`retrainIfChanged`. -/
theorem retrainIfChanged_recordWindowSample (s : RBSurrogate V P) {psi : Fin N → V}
    (trainer : List (EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin ((K + 1) * N))) →
      MLSurrogate V P K N)
    {maxSamples : ℕ} (hpos : 0 < maxSamples) (hlen : s.trainHistory.length = maxSamples)
    {μ : EuclideanSpace ℝ (Fin P)} (hne : ∃ ν ∈ s.trainHistory, ν ≠ μ)
    (hLast : m.lastTrainSamples = some (s.trainingSamples prob psi)) :
    let sNext := s.recordWindowSample maxSamples μ
    let samplesNext := sNext.trainingSamples prob psi
    samplesNext.length = (s.trainingSamples prob psi).length ∧
      (m.retrainIfChanged trainer samplesNext).surrogate = trainer samplesNext ∧
      (m.retrainIfChanged trainer samplesNext).lastTrainSamples = some samplesNext := by
  intro sNext samplesNext
  have hlenEq : samplesNext.length = (s.trainingSamples prob psi).length := by
    simp [samplesNext, sNext, RBSurrogate.trainingSamples, hlen]
  have hNe : m.lastTrainSamples ≠ some samplesNext := by
    rw [hLast]
    intro heq
    exact s.trainingSamples_recordWindowSample_ne_of_exists_ne prob psi hpos hlen hne
      (Option.some.inj heq).symm
  exact ⟨hlenEq, m.retrainIfChanged_of_ne trainer hNe⟩
end Eval
end MLSubproblemSurrogate

section RelaxedTrustRegion
variable {P : ℕ}
/-- Relative objective error indicator $|\Delta^{\mathcal{J}}(\mu) / \mathcal{J}|$. -/
def relObjErrBound (estObj valObj : ℝ) : ℝ := |estObj / valObj|
/-- Definitional unfolding of `relObjErrBound`. -/
theorem relObjErrBound_def (estObj valObj : ℝ) :
    relObjErrBound estObj valObj = |estObj / valObj| := by rfl
/-- Certified reduced-basis sublevel trust region $\tilde{T}$. -/
def origTrustRegion (Pset : Set (EuclideanSpace ℝ (Fin P))) (relErr : EuclideanSpace ℝ (Fin P) → ℝ)
    (ε_L : ℝ) : Set (EuclideanSpace ℝ (Fin P)) := {μ ∈ Pset | relErr μ ≤ ε_L}
/-- Relaxed boundary-ball trust region intersecting $\mathcal{P}$. -/
def relaxedTrustRegion (Pset Ttilde : Set (EuclideanSpace ℝ (Fin P))) (κ : ℝ) :
    Set (EuclideanSpace ℝ (Fin P)) := (Ttilde ∪ ⋃ μ ∈ frontier Ttilde, Metric.closedBall μ κ) ∩ Pset
section TrustRegionDefs
variable (Pset Ttilde : Set (EuclideanSpace ℝ (Fin P))) (relErr : EuclideanSpace ℝ (Fin P) → ℝ)
  (ε_L κ : ℝ)
/-- Definitional unfolding of `origTrustRegion`. -/
theorem origTrustRegion_def : origTrustRegion Pset relErr ε_L = {μ ∈ Pset | relErr μ ≤ ε_L} := by
  rfl
/-- Definitional unfolding of `relaxedTrustRegion`. -/
theorem relaxedTrustRegion_def : relaxedTrustRegion Pset Ttilde κ =
    (Ttilde ∪ ⋃ μ ∈ frontier Ttilde, Metric.closedBall μ κ) ∩ Pset := by rfl
end TrustRegionDefs
section TrustRegionMem
variable {Pset Ttilde : Set (EuclideanSpace ℝ (Fin P))} {relErr : EuclideanSpace ℝ (Fin P) → ℝ}
  {ε_L κ : ℝ} {ν μ : EuclideanSpace ℝ (Fin P)}
@[simp, grind =] theorem mem_origTrustRegion_iff :
    μ ∈ origTrustRegion Pset relErr ε_L ↔ μ ∈ Pset ∧ relErr μ ≤ ε_L := by rfl
@[simp, grind =] theorem mem_relaxedTrustRegion_iff : ν ∈ relaxedTrustRegion Pset Ttilde κ ↔
    (ν ∈ Ttilde ∨ ∃ μ ∈ frontier Ttilde, ν ∈ Metric.closedBall μ κ) ∧ ν ∈ Pset := by
  simp [relaxedTrustRegion_def]
end TrustRegionMem
/-- Every point within Euclidean distance $\kappa$ of some point in $\tilde{T}$ belongs either to
$\tilde{T}$ or to the closed $\kappa$-ball around a boundary point $b \in \partial\tilde{T}$
along the joining segment. -/
theorem subset_union_frontier_closedBall (Ttilde : Set (EuclideanSpace ℝ (Fin P))) (κ : ℝ) :
    {ν : EuclideanSpace ℝ (Fin P) | ∃ μ ∈ Ttilde, ‖ν - μ‖ ≤ κ} ⊆
      Ttilde ∪ ⋃ b ∈ frontier Ttilde, Metric.closedBall b κ := by
  rintro ν ⟨μ, hμ, hdist⟩; by_cases hν : ν ∈ Ttilde; · exact Or.inl hν
  right; let γ : ℝ → EuclideanSpace ℝ (Fin P) := fun t ↦ (1 - t) • μ + t • ν
  have hγ : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const); let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ Ttilde}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hμ⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩; have hSbdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup S; have ht0 : 0 ≤ tStar := le_csSup hSbdd h0S
  have ht1 : tStar ≤ 1 := csSup_le hSne fun _ ht ↦ ht.1.2
  have hcl1 : γ tStar ∈ closure Ttilde := closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)
    (image_closure_subset_closure_image hγ ⟨tStar, csSup_mem_closure hSne hSbdd, rfl⟩)
  have hcl2 : γ tStar ∈ closure Ttildeᶜ := by
    rcases eq_or_lt_of_le ht1 with heq1 | hlt1
    · rw [show γ tStar = ν by simp [γ, heq1]]
      exact subset_closure hν
    · let seq : ℕ → ℝ := fun n ↦ min 1 (tStar + 1 / ((n : ℝ) + 1))
      have hadd := (tendsto_const_nhds (x := tStar)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hadd
      have hlim : Filter.Tendsto seq Filter.atTop (𝓝 tStar) := by
        simpa only [min_eq_right ht1] using (tendsto_const_nhds (x := (1 : ℝ))).min hadd
      refine mem_closure_of_tendsto (hγ.continuousAt.tendsto.comp hlim)
        (Filter.Eventually.of_forall fun n hmem ↦ ?_)
      have hgt : tStar < seq n := lt_min hlt1 (lt_add_of_pos_right tStar (by positivity))
      exact hgt.not_ge (le_csSup hSbdd ⟨⟨ht0.trans hgt.le, min_le_left _ _⟩, hmem⟩)
  refine Set.mem_biUnion (by rw [frontier_eq_closure_inter_closure]; exact ⟨hcl1, hcl2⟩) ?_
  rw [Metric.mem_closedBall, dist_eq_norm, show ν - γ tStar = (1 - tStar) • (ν - μ) by
    ext j; simp [γ]; ring, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
  exact (mul_le_mul_of_nonneg_right (by linarith : 1 - tStar ≤ 1) (norm_nonneg _)).trans
    (by rwa [one_mul])
/-- Sufficient distance-based membership criterion for `relaxedTrustRegion`. -/
theorem mem_relaxedTrustRegion_of_mem_of_norm_sub_le {Pset Ttilde : Set (EuclideanSpace ℝ (Fin P))}
    {κ : ℝ} {ν μ : EuclideanSpace ℝ (Fin P)} (hν : ν ∈ Pset) (hμ : μ ∈ Ttilde)
    (hdist : ‖ν - μ‖ ≤ κ) : ν ∈ relaxedTrustRegion Pset Ttilde κ :=
  ⟨subset_union_frontier_closedBall Ttilde κ ⟨μ, hμ, hdist⟩, hν⟩
/-- When $\tilde{T}$ is closed and $\kappa \ge 0$, the boundary-ball relaxed trust region coincides
exactly with the closed $\kappa$-thickening $\{\nu \in \mathcal{P} \mid \exists \mu \in \tilde{T},
\|\nu - \mu\| \le \kappa\}$. -/
theorem relaxedTrustRegion_eq_thickening (Pset : Set (EuclideanSpace ℝ (Fin P)))
    {Ttilde : Set (EuclideanSpace ℝ (Fin P))} (hClosed : IsClosed Ttilde) {κ : ℝ} (hκ : 0 ≤ κ) :
    relaxedTrustRegion Pset Ttilde κ = {ν ∈ Pset | ∃ μ ∈ Ttilde, ‖ν - μ‖ ≤ κ} := by
  ext ν; refine ⟨fun h ↦ ?_, fun ⟨hνP, μ, hμ, hdist⟩ ↦
    mem_relaxedTrustRegion_of_mem_of_norm_sub_le hνP hμ hdist⟩
  rcases mem_relaxedTrustRegion_iff.mp h with ⟨hU | ⟨b, hb, hball⟩, hνP⟩
  · exact ⟨hνP, ν, hU, by simp [hκ]⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hball
    exact ⟨hνP, b, hClosed.closure_eq ▸ frontier_subset_closure hb, hball⟩
private lemma norm_iterate_sub_checkpoint_le {μseq : ℕ → EuclideanSpace ℝ (Fin P)} {n : ℕ}
    {α0 : ℝ} (hα0 : 0 ≤ α0) : ∀ m : ℕ, (∀ j < m, ‖μseq (n + j + 1) - μseq (n + j)‖ ≤ α0) →
      ‖μseq (n + m) - μseq n‖ ≤ α0 * (m : ℝ)
  | 0, _ => by simp
  | m + 1, hstep => by
    have ih := norm_iterate_sub_checkpoint_le hα0 m fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    rw [show μseq (n + (m + 1)) - μseq n = (μseq (n + m + 1) - μseq (n + m)) +
      (μseq (n + m) - μseq n) by rw [show n + (m + 1) = n + m + 1 by omega]; abel]
    exact (norm_add_le _ _).trans
      ((add_le_add (hstep m (Nat.lt_succ_self m)) ih).trans_eq (by push_cast; ring))
variable {relErr : EuclideanSpace ℝ (Fin P) → ℝ} {ε_L α0 : ℝ} {μseq : ℕ → EuclideanSpace ℝ (Fin P)}
  {n l_check : ℕ}
/-- Accepted inner iterates $\mu^{(i,l)}$ for $n \le l \le n + l_{\mathrm{check}}$ remain inside
the relaxed trust region of radius $\alpha_0 l_{\mathrm{check}}$ whenever checkpoint $\mu^{(i,n)}$
lies in $\tilde{T}$. -/
theorem iterate_mem_relaxedTrustRegion_of_checkpoint {Pset : Set (EuclideanSpace ℝ (Fin P))}
    (hCheck : μseq n ∈ origTrustRegion Pset relErr ε_L) (hFeas : ∀ l, μseq l ∈ Pset) (hα0 : 0 ≤ α0)
    (hStep : ∀ j < l_check, ‖μseq (n + j + 1) - μseq (n + j)‖ ≤ α0) {l : ℕ} (hnl : n ≤ l)
    (hl : l ≤ n + l_check) :
    μseq l ∈ relaxedTrustRegion Pset (origTrustRegion Pset relErr ε_L) (α0 * (l_check : ℝ)) := by
  let m := l - n; have hml : m ≤ l_check := by omega
  rw [show l = n + m by omega]; refine mem_relaxedTrustRegion_of_mem_of_norm_sub_le (hFeas _) hCheck
    ((norm_iterate_sub_checkpoint_le hα0 m fun j hj ↦ hStep j (lt_of_lt_of_le hj hml)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hml) hα0))
/-- Every backtracking trial $\mu^{(i,l)}(k)$ for $n \le l < n + l_{\mathrm{check}}$ lies inside
the relaxed trust region of radius $\alpha_0 l_{\mathrm{check}}$ whenever checkpoint
$\mu^{(i,n)} \in \tilde{T}$, sharpening the boundary index from $n + l_{\mathrm{check}}$ to
$n + l_{\mathrm{check}} - 1$. -/
theorem backtrackTrial_mem_relaxedTrustRegion_of_lt_checkpoint {L U : Fin P → ℝ}
    (hLU : ∀ j, L j ≤ U j) {κ_bt : ℝ}
    (hCheck : μseq n ∈ origTrustRegion (euclideanBox L U) relErr ε_L)
    (hFeas : ∀ l, μseq l ∈ euclideanBox L U) (hα0 : 0 ≤ α0) (hκ0 : 0 ≤ κ_bt) (hκ1 : κ_bt ≤ 1)
    (hStep : ∀ j < l_check, ‖μseq (n + j + 1) - μseq (n + j)‖ ≤ α0)
    {d : EuclideanSpace ℝ (Fin P)} (hd : ‖d‖ ≤ 1) {l : ℕ} (hnl : n ≤ l) (hl : l < n + l_check)
    (k : ℕ) : backtrackTrial L U (μseq l) d α0 κ_bt k ∈ relaxedTrustRegion (euclideanBox L U)
      (origTrustRegion (euclideanBox L U) relErr ε_L) (α0 * (l_check : ℝ)) := by
  let m := l - n; have hm1 : m + 1 ≤ l_check := by omega
  refine mem_relaxedTrustRegion_of_mem_of_norm_sub_le
    (backtrackTrial_mem_euclideanBox hLU (μseq l) d α0 κ_bt k) hCheck ?_
  have htri : ‖backtrackTrial L U (μseq l) d α0 κ_bt k - μseq n‖ ≤
      ‖backtrackTrial L U (μseq l) d α0 κ_bt k - μseq l‖ + ‖μseq l - μseq n‖ := by
    rw [show backtrackTrial L U (μseq l) d α0 κ_bt k - μseq n =
      (backtrackTrial L U (μseq l) d α0 κ_bt k - μseq l) + (μseq l - μseq n) by abel]
    exact norm_add_le _ _
  have hbt := norm_backtrackTrial_sub_le_init (hFeas l) hα0 hκ0 hκ1 hd k
  have hit : ‖μseq l - μseq n‖ ≤ α0 * (m : ℝ) := by
    rw [show l = n + m by omega]; exact norm_iterate_sub_checkpoint_le hα0 m fun j hj ↦
      hStep j (lt_of_lt_of_le hj (Nat.le_of_succ_le hm1))
  have hsum : α0 + α0 * (m : ℝ) ≤ α0 * (l_check : ℝ) :=
    (by push_cast; ring : α0 + α0 * (m : ℝ) = α0 * ((m + 1 : ℕ) : ℝ)).trans_le
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm1) hα0)
  linarith
/-- Boundary counterexample at $l = n + l_{\mathrm{check}}$ showing that the trial inclusion in
`RB_ML_1.tex:791` fails at the next checkpoint index $l = n + l_{\mathrm{check}}$ before
re-checking membership in $\tilde{T}$. -/
theorem backtrackTrial_at_checkpoint_not_mem_relaxedTrustRegion :
    ∃ (L U : Fin 1 → ℝ) (relErr : EuclideanSpace ℝ (Fin 1) → ℝ) (ε_L α0 κ_bt : ℝ)
      (μseq : ℕ → EuclideanSpace ℝ (Fin 1)) (d : EuclideanSpace ℝ (Fin 1)) (n l_check : ℕ),
      (∀ j, L j ≤ U j) ∧ 0 < ε_L ∧ 0 < α0 ∧ 0 < κ_bt ∧ κ_bt < 1 ∧ 0 < l_check ∧
        μseq n ∈ origTrustRegion (euclideanBox L U) relErr ε_L ∧
        (∀ l, μseq l ∈ euclideanBox L U) ∧
        (∀ j < l_check, ‖μseq (n + j + 1) - μseq (n + j)‖ ≤ α0) ∧ ‖d‖ ≤ 1 ∧
        backtrackTrial L U (μseq (n + l_check)) d α0 κ_bt 0 ∉
          relaxedTrustRegion (euclideanBox L U) (origTrustRegion (euclideanBox L U) relErr ε_L)
            (α0 * (l_check : ℝ)) := by
  let L : Fin 1 → ℝ := fun _ ↦ 0
  let U : Fin 1 → ℝ := fun _ ↦ 3
  let relErr : EuclideanSpace ℝ (Fin 1) → ℝ := fun μ ↦ |μ 0|
  let ε_L : ℝ := 1 / 2
  let α0 : ℝ := 1
  let κ_bt : ℝ := 1 / 2
  let μseq : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun m ↦ WithLp.toLp 2 fun _ ↦ if m = 0 then 1 / 2 else 3 / 2
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  have hClosed : IsClosed (origTrustRegion (euclideanBox L U) relErr ε_L) :=
    (isClosed_euclideanBox L U).inter
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const)
  refine ⟨L, U, relErr, ε_L, α0, κ_bt, μseq, d, 0, 1, fun _ ↦ by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, Nat.one_pos, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ by simp [L, U, μseq]; norm_num, by simp [relErr, ε_L, μseq]⟩
  · intro l _; by_cases hl : l = 0 <;> simp [L, U, μseq, hl] <;> norm_num
  · intro j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [μseq]; norm_num
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [d]
  · rw [relaxedTrustRegion_eq_thickening _ hClosed (by norm_num)]
    rintro ⟨_, ν, hν, hdist⟩
    have htrial : backtrackTrial L U (μseq (0 + 1)) d α0 κ_bt 0 0 = 5 / 2 := by
      simp [backtrackTrial_def, boxProject_apply, μseq, d, L, U, α0, κ_bt]; norm_num
    have hνle : ν 0 ≤ 1 / 2 := by
      have hrel := hν.2
      simp only [relErr, ε_L] at hrel
      exact (abs_le.mp hrel).2
    have hge : 2 ≤ ‖backtrackTrial L U (μseq (0 + 1)) d α0 κ_bt 0 - ν‖ := by
      have hcoord : (2 : ℝ) ≤ |backtrackTrial L U (μseq (0 + 1)) d α0 κ_bt 0 0 - ν 0| := by
        rw [htrial, abs_of_nonneg (by linarith)]; linarith
      exact hcoord.trans (by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (backtrackTrial L U (μseq (0 + 1)) d
          α0 κ_bt 0 - ν) 0))
    have hκeq : α0 * ((1 : ℕ) : ℝ) = 1 := by simp [α0]
    linarith
end RelaxedTrustRegion

/-- Non-degenerate multi-fidelity separation witness: an RB surrogate accurately certifying
$\mu \in \tilde{T}$, an uninitialized ML surrogate failing the tolerance check, and successful
retraining via `MLSubproblemSurrogate.retrainIfChanged` restoring zero relative error on `V_RB`. -/
theorem exists_rb_accurate_ml_retrained :
    ∃ (prob : ParabolicProblem ℝ ℝ ℝ 1 1) (psi : Fin 1 → ℝ) (rbSurr : RBSurrogate ℝ 1)
      (mlInit : MLSubproblemSurrogate ℝ 1 1 1) (μ : EuclideanSpace ℝ (Fin 1))
      (trainer : List (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) → MLSurrogate ℝ 1 1 1),
      let ε_L : ℝ := 1 / 2; let rbRec := rbSurr.recordSample μ
      let mlRet := mlInit.retrainIfChanged trainer (rbRec.trainingSamples prob psi)
      0 < ε_L ∧ μ ∈ origTrustRegion prob.paramDomain
        (fun ν ↦ relObjErrBound (rbSurr.estObjective prob ν) (rbSurr.evalObjective prob ν)) ε_L ∧
      rbSurr.evalObjective prob μ ≠ 0 ∧ mlInit.evalObjective prob μ ≠ 0 ∧
      ε_L < relObjErrBound (prob.mlObjErrBound mlInit.surrogate μ) (mlInit.evalObjective prob μ) ∧
      mlRet.evalObjective prob μ ≠ 0 ∧
      relObjErrBound (prob.mlObjErrBound mlRet.surrogate μ) (mlRet.evalObjective prob μ) ≤ ε_L := by
  let prob : ParabolicProblem ℝ ℝ ℝ 1 1 :=
    { T := 1, T_pos := zero_lt_one, K_pos := zero_lt_one, ι := ContinuousLinearMap.id ℝ ℝ
      paramLow := fun _ ↦ 0, paramUp := fun _ ↦ 1, paramLow_le := fun _ ↦ zero_le_one
      a := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ, a_symm := fun _ w v ↦ mul_comm w v
      alphaLB := fun _ ↦ 1, alphaLB_pos := fun _ ↦ zero_lt_one
      a_coercive := fun _ v ↦ by change 1 * ‖v‖ ^ 2 ≤ v * v; rw [Real.norm_eq_abs, sq_abs]; linarith
      f := fun _ ↦ ContinuousLinearMap.id ℝ ℝ, b := fun _ ↦ 2, F := ContinuousLinearMap.id ℝ ℝ
      gRef := fun _ ↦ 0, reg := fun _ ↦ 1, lam := 1, lam_nonneg := zero_le_one }
  let psi : Fin 1 → ℝ := fun _ ↦ 1; have hpsi : Orthonormal ℝ psi :=
    ⟨fun _ ↦ norm_one, fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hmem : ∀ x : ℝ, x ∈ PaperLib.ReducedOrder.podSubspace psi := fun x ↦ by
    rw [PaperLib.ReducedOrder.podSubspace_def]; simpa only [psi, smul_eq_mul, mul_one] using
      Submodule.smul_mem _ x (Submodule.subset_span (s := Set.range psi) ⟨0, rfl⟩)
  let rbSurr : RBSurrogate ℝ 1 :=
    { subspace := PaperLib.ReducedOrder.podSubspace psi
      complete := inferInstance, trainHistory := [] }
  let mlInit := MLSubproblemSurrogate.initZero (P := 1) (K := 1) psi
  let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let trainer : List (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) → MLSurrogate ℝ 1 1 1 :=
    fun samples ↦ let y0 : EuclideanSpace ℝ (Fin 2) := match samples with
      | [] => 0 | (_, y) :: _ => WithLp.toLp 2 fun idx ↦ if idx.val = 0 then 0 else y idx
    { basis := psi, T := fun _ ↦ y0, TDeriv := fun _ ↦ 0, zero_init_deriv := fun _ _ _ ↦ rfl
      hasFDerivAt_T := fun ν ↦ hasFDerivAt_const y0 ν
      zero_init := fun _ n ↦ by cases samples <;> simp [y0, mlDofIndex_val, Fin.eq_zero n] }
  refine ⟨prob, psi, rbSurr, mlInit, μ, trainer, by norm_num, ?_⟩
  have hdt : prob.dt = 1 := by rw [ParabolicProblem.dt_def, timeStep_def]; norm_num
  let uEx : BochnerPrimal ℝ 1 := { val := fun i ↦ if i.val = 0 then 0 else 1, zero_at_start := rfl }
  have huEq : prob.primalTrajectory μ = uEx := (prob.eq_primalTrajectory_of_isPrimalSolution μ <| by
    rw [ParabolicProblem.isPrimalSolution_iff]; intro k v
    rw [Subsingleton.elim k 0, hdt]
    have hstep1 : uEx.step 0 = 1 := by simp [uEx, BochnerPrimal.step_def]
    have hprev0 : uEx.prevStep 0 = 0 := uEx.prevStep_zero
    rw [hstep1, hprev0]
    simp only [prob, inv_one, one_mul, sub_zero,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_apply', RCLike.inner_apply,
      conj_trivial]
    ring).symm
  have hJ_FOM : prob.reducedObjective μ = 2 := by
    rw [ParabolicProblem.reducedObjective_def, huEq, ParabolicProblem.objectiveVal_def, hdt,
      Fin.sum_univ_one]; change 1 * ‖(1 : ℝ) - 0‖ ^ 2 + 1 * 1 = 2; norm_num
  have hRB_rep := prob.rb_reproduces_of_mem (PaperLib.ReducedOrder.podSubspace psi) (μ := μ)
    (fun _ ↦ hmem _) (fun _ ↦ hmem _)
  have hRB_obj : rbSurr.evalObjective prob μ = 2 := by
    change prob.rbObjective (PaperLib.ReducedOrder.podSubspace psi) μ = 2
    rwa [ParabolicProblem.rbObjective_def, hRB_rep.1, ← ParabolicProblem.reducedObjective_def]
  have hRB_est : rbSurr.estObjective prob μ = 0 := (prob.rbErrBounds_eq_zero_of_mem
    (PaperLib.ReducedOrder.podSubspace psi) (μ := μ) (fun _ ↦ hmem _) (fun _ ↦ hmem _) 0 0).1
  have hML_init_obj : mlInit.evalObjective prob μ = 1 := by
    have hML0 : (mlInit.surrogate.stateTrajectory μ).step 0 = 0 := by
      rw [MLSurrogate.stateTrajectory_step, Fin.sum_univ_one, MLSubproblemSurrogate.initZero_T]
      simp
    rw [MLSubproblemSurrogate.evalObjective, MLSurrogate.objectiveVal_def,
      ParabolicProblem.objectiveVal_def, hdt, Fin.sum_univ_one, hML0]
    change 1 * ‖(0 : ℝ) - 0‖ ^ 2 + 1 * 1 = 1; norm_num
  have hML_init_est : 1 ≤ prob.mlObjErrBound mlInit.surrogate μ := by
    have hcert := prob.abs_mlObjective_sub_le mlInit.surrogate μ
    rw [hJ_FOM, ← MLSubproblemSurrogate.evalObjective, hML_init_obj] at hcert
    norm_num at hcert; exact hcert
  let rbRec := rbSurr.recordSample μ; let samples := rbRec.trainingSamples prob psi
  let mlRet := mlInit.retrainIfChanged trainer samples
  have hsamples_ne : mlInit.lastTrainSamples ≠ some samples := by
    simp [mlInit]
  have hdof1 : rbRec.dofVector prob psi μ (mlDofIndex 1 1 1 0) = 1 := by
    rw [RBSurrogate.dofVector_mlDofIndex]
    change prob.rbDofCoeff (PaperLib.ReducedOrder.podSubspace psi) psi μ 1 0 = 1
    have hexp := prob.rbPrimalTrajectory_val_eq_sum_orthonormal psi hpsi μ 1
    rw [Fin.sum_univ_one, hRB_rep.1, huEq] at hexp
    simpa only [uEx, psi, smul_eq_mul, mul_one, Fin.val_one, one_ne_zero, ↓reduceIte]
      using hexp.symm
  have htraj_eq : mlRet.surrogate.stateTrajectory μ = prob.primalTrajectory μ := by
    rw [(MLSubproblemSurrogate.retrainIfChanged_of_ne mlInit trainer hsamples_ne).1, huEq]
    ext k; fin_cases k; · simp [uEx]
    rw [MLSurrogate.stateTrajectory_val, Fin.sum_univ_one]
    have hidx_ne : mlDofIndex 1 1 1 0 ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; rw [mlDofIndex_val] at hv; norm_num at hv
    have hT1 : (trainer samples).T μ (mlDofIndex 1 1 1 0) = 1 := by simpa [trainer, samples,
      rbRec, RBSurrogate.trainingSamples, RBSurrogate.recordSample, rbSurr, hidx_ne] using hdof1
    change (trainer samples).T μ (mlDofIndex 1 1 1 0) • psi 0 = uEx.val 1; rw [hT1]; simp [psi, uEx]
  have hML_ret_obj : mlRet.evalObjective prob μ = 2 := by
    rwa [MLSubproblemSurrogate.evalObjective, MLSurrogate.objectiveVal_def, htraj_eq,
      ← ParabolicProblem.reducedObjective_def]
  have hML_ret_est : prob.mlObjErrBound mlRet.surrogate μ = 0 := by
    have hres : prob.primalResidual (prob.primalTrajectory μ) μ = 0 := funext fun k ↦
      prob.primalResidual_eq_zero_of_isPrimalSolution (prob.isPrimalSolution_primalTrajectory μ) k
    simp [ParabolicProblem.mlObjErrBound_def, ParabolicProblem.mlPrimalErrBound_def, htraj_eq,
      ParabolicProblem.primalErrBound_def, hres]
  refine ⟨⟨by rw [ParabolicProblem.mem_paramDomain_iff]; intro _; change (0 : ℝ) ≤ 1 / 2 ∧
    (1 / 2 : ℝ) ≤ 1; norm_num, ?_⟩, by linarith, by linarith, ?_, by linarith, ?_⟩
  · dsimp only; rw [relObjErrBound_def, hRB_est, hRB_obj]; norm_num
  · rw [relObjErrBound_def, hML_init_obj, div_one]; linarith [hML_init_est.trans (le_abs_self _)]
  · rw [relObjErrBound_def, hML_ret_est, hML_ret_obj]; norm_num

/-! ### 5. Trust-Region Shrinking and Inner Optimization Loop -/
/-- Trust-region tolerance and step-size radii $(\epsilon_L, \alpha_L)$. -/
structure TrustRegionRadii where
  /-- Relative error threshold $\epsilon_L$. -/ epsL : ℝ
  /-- Upper bound $\alpha_L$ on the initial backtracking step size. -/ alphaL : ℝ
/-- Geometric trust-region shrinking $(\beta_1 \epsilon_L, \beta_2 \alpha_L)$ on rejection. -/
def shrinkTrustRegionRadii (β1 β2 : ℝ) (r : TrustRegionRadii) : TrustRegionRadii :=
  { epsL := β1 * r.epsL, alphaL := β2 * r.alphaL }
/-- Strict contraction of both trust-region radii when $\beta_1, \beta_2 \in (0, 1)$. -/
theorem shrinkTrustRegionRadii_lt {β1 β2 : ℝ} {r : TrustRegionRadii} (hβ1_0 : 0 < β1)
    (hβ1_1 : β1 < 1) (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1) (heps : 0 < r.epsL) (hα : 0 < r.alphaL) :
    0 < (shrinkTrustRegionRadii β1 β2 r).epsL ∧ (shrinkTrustRegionRadii β1 β2 r).epsL < r.epsL ∧
      0 < (shrinkTrustRegionRadii β1 β2 r).alphaL ∧
      (shrinkTrustRegionRadii β1 β2 r).alphaL < r.alphaL :=
  ⟨mul_pos hβ1_0 heps, mul_lt_of_lt_one_left heps hβ1_1,
   mul_pos hβ2_0 hα, mul_lt_of_lt_one_left hα hβ2_1⟩
/-- Surrogate fidelity selector used at inner iteration $l$. -/
inductive ActiveSurrogateKind where
  /-- Certified Galerkin reduced-basis surrogate. -/ | rb
  /-- Fast machine-learning surrogate. -/ | ml
  deriving DecidableEq, Repr
/-- Selects `rb` during warm-up $l \le l_{\mathrm{warmup}}$ or after fallback, else `ml`. -/
def activeSurrogateKind (l l_warmup : ℕ) (useML : Bool) : ActiveSurrogateKind :=
  if l ≤ l_warmup ∨ ¬ useML then .rb else .ml
@[simp] theorem activeSurrogateKind_of_le_warmup {l l_warmup : ℕ} (hl : l ≤ l_warmup)
    (useML : Bool) : activeSurrogateKind l l_warmup useML = .rb := by simp [activeSurrogateKind, hl]
@[simp] theorem activeSurrogateKind_false (l l_warmup : ℕ) :
    activeSurrogateKind l l_warmup false = .rb := by simp [activeSurrogateKind]
@[simp] theorem activeSurrogateKind_of_gt_warmup {l l_warmup : ℕ} (hl : l_warmup < l) :
    activeSurrogateKind l l_warmup true = .ml := by simp [activeSurrogateKind, not_le.mpr hl]
/-- Periodic checkpoint test predicate $l \bmod l_{\mathrm{check}} = 0$. -/
def isCheckpoint (l l_check : ℕ) : Prop := l % l_check = 0
@[simp, grind =] theorem isCheckpoint_iff (l l_check : ℕ) :
    isCheckpoint l l_check ↔ l % l_check = 0 := by rfl
/-- State of the inner projected-BFGS subproblem solver. -/
structure InnerLoopState (P : ℕ) where
  /-- Current inner iteration counter $l$. -/ iter : ℕ
  /-- Current ML retraining counter $m$. -/ trainIter : ℕ
  /-- Current parameter iterate $\mu \in \mathbb{R}^P$. -/ param : EuclideanSpace ℝ (Fin P)
  /-- Current inverse-Hessian approximation. -/ invHessian : Matrix (Fin P) (Fin P) ℝ
  /-- Current search direction $d \in \mathbb{R}^P$. -/ dir : EuclideanSpace ℝ (Fin P)
  /-- Stagnation flag triggered on minimum step-size cutoff. -/ noProgress : Bool
  /-- Surrogate flag enabling ML evaluations past `l_warmup`. -/ useML : Bool
namespace InnerLoopState
variable {P : ℕ} {L U : Fin P → ℝ} (st : InnerLoopState P)
/-- Initial inner-loop state with identity inverse Hessian and steepest-descent direction. -/
def init (μ0 g0 : EuclideanSpace ℝ (Fin P)) : InnerLoopState P :=
  { iter := 0, trainIter := 0, param := μ0, invHessian := 1, dir := -g0
    noProgress := false, useML := true }
/-- Fallback transition resetting inverse Hessian to $I$, $d$ to $-g_{\mathrm{RB}}$, and `useML`. -/
def fallbackToRB (gRB : EuclideanSpace ℝ (Fin P)) : InnerLoopState P :=
  { st with invHessian := 1, dir := -gRB, noProgress := false, useML := false }
/-- Accepted inner-step transition advancing $l$ and $m$ and re-enabling `useML`. -/
def acceptStep (μNext : EuclideanSpace ℝ (Fin P)) (HNext : Matrix (Fin P) (Fin P) ℝ)
    (gNext : EuclideanSpace ℝ (Fin P)) : InnerLoopState P :=
  { iter := st.iter + 1, trainIter := st.trainIter + 1, param := μNext, invHessian := HNext
    dir := searchDir HNext gNext, noProgress := false, useML := true }
/-- Accepted BFGS inner step updating `invHessian` via `Optimization.bfgsInvUpdate` along step
$s = \mu_{\mathrm{next}} - \mu$ and gradient difference $y = g_{\mathrm{next}} - g$. -/
def acceptBfgsStep (μNext gCurr gNext : EuclideanSpace ℝ (Fin P)) : InnerLoopState P :=
  let HNext := bfgsInvUpdate st.invHessian (μNext.ofLp - st.param.ofLp) (gNext.ofLp - gCurr.ofLp)
  st.acceptStep μNext HNext gNext
/-- Hereditary positive definiteness of the updated inverse Hessian and strict descent of the
normalized BFGS direction under the curvature condition $y^\top s > 0$. -/
theorem posDef_acceptBfgsStep_and_descent {μNext gCurr gNext : EuclideanSpace ℝ (Fin P)}
    (hH : st.invHessian.PosDef) (hcurv : 0 < dotProduct (gNext.ofLp - gCurr.ofLp)
      (μNext.ofLp - st.param.ofLp)) (hg : gNext ≠ 0) :
    (st.acceptBfgsStep μNext gCurr gNext).invHessian.PosDef ∧
      ⟪gNext, (st.acceptBfgsStep μNext gCurr gNext).dir⟫_ℝ < 0 := by
  have hHnext : (bfgsInvUpdate st.invHessian (μNext.ofLp - st.param.ofLp)
      (gNext.ofLp - gCurr.ofLp)).PosDef := posDef_bfgsInvUpdate hH hcurv
  exact ⟨hHnext, inner_searchDir_lt_zero _ hg⟩
@[simp] theorem fallbackToRB_activeSurrogateKind (gRB : EuclideanSpace ℝ (Fin P)) (l_warmup : ℕ) :
    activeSurrogateKind (st.fallbackToRB gRB).iter l_warmup (st.fallbackToRB gRB).useML = .rb := by
  simp [fallbackToRB]
/-- Surrogate objective decrease across an accepted Armijo inner step. -/
theorem objective_acceptStep_le {J : EuclideanSpace ℝ (Fin P) → ℝ} {α0 κ_bt α_arm : ℝ} {k : ℕ}
    (hArm_nn : 0 ≤ α_arm) (hα0 : 0 < α0) (hκ : 0 < κ_bt)
    (hStep : IsArmijoStep L U J st.param st.dir α0 κ_bt α_arm k)
    (HNext : Matrix (Fin P) (Fin P) ℝ) (gNext : EuclideanSpace ℝ (Fin P)) :
    J (st.acceptStep (backtrackTrial L U st.param st.dir α0 κ_bt k) HNext gNext).param ≤
      J st.param := objective_le_of_isArmijoStep hArm_nn hα0 hκ hStep
/-- Surrogate objective decrease on the `RB`-fallback retry step after `ML` cutoff stagnation. -/
theorem objective_after_fallbackToRB_le {J_RB : EuclideanSpace ℝ (Fin P) → ℝ}
    (gRB : EuclideanSpace ℝ (Fin P)) {α0 κ_bt α_arm : ℝ} {k : ℕ}
    (hArm_nn : 0 ≤ α_arm) (hα0 : 0 < α0) (hκ : 0 < κ_bt)
    (hStep : IsArmijoStep L U J_RB (st.fallbackToRB gRB).param (st.fallbackToRB gRB).dir
      α0 κ_bt α_arm k) :
    J_RB (backtrackTrial L U (st.fallbackToRB gRB).param (st.fallbackToRB gRB).dir α0 κ_bt k) ≤
      J_RB st.param := objective_le_of_isArmijoStep hArm_nn hα0 hκ hStep
end InnerLoopState

/-- Monotonicity of the inner subproblem surrogate objective across any finite sequence of Armijo
steps: every consecutive transition decreases $J_{\mathrm{surr}}$ and
$J_{\mathrm{surr}}(\mu^{(i,L^{(i)})}) \le J_{\mathrm{surr}}(\mu^{(i,0)})$. -/
theorem inner_loop_objective_le_start {P : ℕ} {L U : Fin P → ℝ}
    {J_surr : EuclideanSpace ℝ (Fin P) → ℝ} {μseq dseq : ℕ → EuclideanSpace ℝ (Fin P)}
    {kseq : ℕ → ℕ} {α0 κ_bt α_arm : ℝ} (hArm_nn : 0 ≤ α_arm) (hα0 : 0 < α0) (hκ : 0 < κ_bt) :
    ∀ L_steps : ℕ, (∀ l < L_steps, μseq (l + 1) = backtrackTrial L U (μseq l) (dseq l) α0 κ_bt
      (kseq l) ∧ IsArmijoStep L U J_surr (μseq l) (dseq l) α0 κ_bt α_arm (kseq l)) →
      (∀ l < L_steps, J_surr (μseq (l + 1)) ≤ J_surr (μseq l)) ∧
        J_surr (μseq L_steps) ≤ J_surr (μseq 0)
  | 0, _ => ⟨fun _ hl ↦ absurd hl (Nat.not_lt_zero _), le_rfl⟩
  | m + 1, hsteps => by
    obtain ⟨hstep_prev, hstart_prev⟩ := inner_loop_objective_le_start hArm_nn hα0 hκ m
      fun l hl ↦ hsteps l (Nat.lt_succ_of_lt hl)
    obtain ⟨heq_m, harm_m⟩ := hsteps m (Nat.lt_succ_self m)
    have hdec_m : J_surr (μseq (m + 1)) ≤ J_surr (μseq m) := by
      rw [heq_m]; exact objective_le_of_isArmijoStep hArm_nn hα0 hκ harm_m
    refine ⟨fun l hl ↦ ?_, hdec_m.trans hstart_prev⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
    · exact hstep_prev l hlt
    · exact hdec_m

end Papers.arxiv_2503_21252
