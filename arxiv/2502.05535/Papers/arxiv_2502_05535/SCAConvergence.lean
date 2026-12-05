module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Juhwan Lee,
   Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, H. Vincent Poor, "Rate-Matching Framework for
   RSMA-Enabled Multibeam LEO Satellite Communications", arXiv:2502.05535 (v1),
   https://arxiv.org/abs/2502.05535v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05535/README.md.
-/

public import Papers.arxiv_2502_05535.ChannelModel
public import Papers.arxiv_2502_05535.ConvexApproximation

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# SCA Iteration Descent, Objective Convergence, and Non-Vacuity for RSMA Rate Matching

This module formalizes the successive convex approximation (SCA) subproblem optimality, iterative
descent and objective-value convergence, guaranteed positive-SINR initialization under arbitrary
nonzero channel estimates and positive power/noise budgets, and a concrete 3GPP NTN overloaded
4-feed, 5-user multibeam LEO satellite witness for rate-splitting multiple access (RSMA)
rate matching. The full Marks–Wright (1978) Karush–Kuhn–Tucker (KKT) stationary-point convergence
theorems for Algorithm 1 (`Remark 4`) are formalized downstream in
`Papers.arxiv_2502_05535.SCAStationarity`, `Papers.arxiv_2502_05535.SCAStationarityNLP`, and
`Papers.arxiv_2502_05535.SCAStationarityConvergence` (backed by
`PaperLib.Optimization.SuccessiveConvex.InnerApproxKKT`).

## Main declarations

* `Papers.arxiv_2502_05535.IsOptimalP5`, `Papers.arxiv_2502_05535.isOptimalP5_def`,
  `Papers.arxiv_2502_05535.isOptimalP5_iff`: global optimality predicate for the convex SCA
  subproblem `P₅` around reference iterate `ref`.
* `Papers.arxiv_2502_05535.scaRateMismatch`, `Papers.arxiv_2502_05535.scaRateMismatch_def`,
  `Papers.arxiv_2502_05535.scaStopCond`, `Papers.arxiv_2502_05535.scaStopCond_def`:
  iteration rate-mismatch residual `D^{[n]}` and stopping criterion.
* `Papers.arxiv_2502_05535.scaObjective_le_of_isOptimalP5`,
  `Papers.arxiv_2502_05535.isFeasibleP4Vars_of_isOptimalP5`,
  `Papers.arxiv_2502_05535.isFeasibleP5_self_of_isOptimalP5`: single-step objective descent,
  `P₄` feasibility preservation, and next-step self-feasibility.
* `Papers.arxiv_2502_05535.scaSeq_pos_sinr`, `Papers.arxiv_2502_05535.scaSeq_isFeasibleP4Vars`,
  `Papers.arxiv_2502_05535.scaSeq_isFeasibleP1`,
  `Papers.arxiv_2502_05535.scaSeq_antitone_objective`,
  `Papers.arxiv_2502_05535.scaSeq_tendsto_objective`: multi-step SCA sequence feasibility,
  monotone non-increasing objective descent, and convergence in `ℝ`.
* `Papers.arxiv_2502_05535.exists_pos_sinr_feasibleP4Vars`,
  `Papers.arxiv_2502_05535.exists_pos_sinr_isFeasibleP5_self`: guaranteed existence of a
  strictly-positive-SINR feasible initialization for `P₄` and `P₅` whenever `0 < Pt`, `0 < σnSq`,
  and every user has a nonzero channel estimate.
* `Papers.arxiv_2502_05535.ntn4x5Channel`, `Papers.arxiv_2502_05535.ntn4x5TargetRates`,
  `Papers.arxiv_2502_05535.ntn4x5_joint_feasibility_witness`: concrete 3GPP NTN Ka-band
  overloaded 4-feed, 5-user multibeam LEO satellite witness under nonzero feedback and estimation
  phase perturbations (`δfb = 5°`, `δce = 2°`), establishing joint non-vacuity of `P₁`, `P₂`,
  `P₄`, and `P₅` with strictly positive rates and SINR slacks.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`):

* Section III (`Algorithm 1`, lines 866–885): `IsOptimalP5`,
  `scaRateMismatch`, `scaStopCond`.
* Section III (`Remark 2`, lines 888–896): `exists_pos_sinr_feasibleP4Vars`,
  `exists_pos_sinr_isFeasibleP5_self`.
* Section III (`Remark 4`, `\textbf{(Convergence analysis)}`, lines 902–906):
  `scaObjective_le_of_isOptimalP5`, `scaSeq_pos_sinr`, `scaSeq_isFeasibleP4Vars`,
  `scaSeq_isFeasibleP1`, `scaSeq_antitone_objective`, `scaSeq_tendsto_objective` (with KKT
  stationary-point convergence proved downstream in `SCAStationarityConvergence`).
* Section IV (`Table 1`, `Fig. 2`–`Fig. 4`, lines 929–986): `ntn4x5Channel`,
  `ntn4x5TargetRates`, `ntn4x5_joint_feasibility_witness`.

## Formalization notes

None.
-/

@[expose] public section

open Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2502_05535

/-! ### Subproblem `P₅` Optimality and Algorithm 1 Stopping Criterion -/

/-- Global optimality predicate for the convex SCA rate-matching subproblem `P₅` (`Eq. (32)`)
around reference iterate `ref`. -/
noncomputable def IsOptimalP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (rTarget : κ → ℝ) (η : ℝ) (ref x : SCAVariables ι κ) : Prop :=
  IsFeasibleP5 hHat δfb δce σnSq Pt ref x ∧
    ∀ y : SCAVariables ι κ, IsFeasibleP5 hHat δfb δce σnSq Pt ref y →
      scaObjective rTarget η x ≤ scaObjective rTarget η y

/-- Definitional unfolding lemma for `IsOptimalP5`. -/
theorem isOptimalP5_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ)
    (ref x : SCAVariables ι κ) :
    IsOptimalP5 hHat δfb δce σnSq Pt rTarget η ref x =
      (IsFeasibleP5 hHat δfb δce σnSq Pt ref x ∧
        ∀ y : SCAVariables ι κ, IsFeasibleP5 hHat δfb δce σnSq Pt ref y →
          scaObjective rTarget η x ≤ scaObjective rTarget η y) :=
  rfl

/-- Characterization of `IsOptimalP5`. -/
@[simp, grind =]
theorem isOptimalP5_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ)
    (ref x : SCAVariables ι κ) :
    IsOptimalP5 hHat δfb δce σnSq Pt rTarget η ref x ↔
      IsFeasibleP5 hHat δfb δce σnSq Pt ref x ∧
        ∀ y : SCAVariables ι κ, IsFeasibleP5 hHat δfb δce σnSq Pt ref y →
          scaObjective rTarget η x ≤ scaObjective rTarget η y :=
  Iff.rfl

/-- Squared $L_2$ rate-mismatch residual `D^{[n]} = ‖rTarget - (c + α_p)‖₂²` tracked across SCA
iterations in `Algorithm 1`. -/
def scaRateMismatch {ι κ : Type*} [Fintype κ] (rTarget : κ → ℝ) (x : SCAVariables ι κ) : ℝ :=
  l2MismatchObjective rTarget (fun j ↦ x.commonShare j + x.privRateSlack j)

/-- Definitional unfolding lemma for `scaRateMismatch`. -/
theorem scaRateMismatch_def {ι κ : Type*} [Fintype κ] (rTarget : κ → ℝ)
    (x : SCAVariables ι κ) :
    scaRateMismatch rTarget x =
      l2MismatchObjective rTarget (fun j ↦ x.commonShare j + x.privRateSlack j) :=
  rfl

/-- Nonnegativity of `scaRateMismatch`. -/
theorem scaRateMismatch_nonneg {ι κ : Type*} [Fintype κ] (rTarget : κ → ℝ)
    (x : SCAVariables ι κ) :
    0 ≤ scaRateMismatch rTarget x :=
  l2MismatchObjective_nonneg rTarget _

/-- Stopping condition `|D^{[n]} - D^{[n-1]}| ≤ ε ∨ N ≤ n` of `Algorithm 1`. -/
def scaStopCond {ι κ : Type*} [Fintype κ] (rTarget : κ → ℝ) (ε : ℝ) (N : ℕ)
    (xPrev xCurr : SCAVariables ι κ) (n : ℕ) : Prop :=
  |scaRateMismatch rTarget xCurr - scaRateMismatch rTarget xPrev| ≤ ε ∨ N ≤ n

/-- Definitional unfolding lemma for `scaStopCond`. -/
theorem scaStopCond_def {ι κ : Type*} [Fintype κ] (rTarget : κ → ℝ) (ε : ℝ) (N : ℕ)
    (xPrev xCurr : SCAVariables ι κ) (n : ℕ) :
    scaStopCond rTarget ε N xPrev xCurr n =
      (|scaRateMismatch rTarget xCurr - scaRateMismatch rTarget xPrev| ≤ ε ∨ N ≤ n) :=
  rfl

/-! ### Single-Step Descent and Multi-Step SCA Convergence -/

/-- Any optimal solution `x` of `P₅` around a positive-SINR reference iterate `ref` has strictly
positive common-stream SINR slacks. -/
theorem commonSinrSlack_pos_of_isOptimalP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    {rTarget : κ → ℝ} {η : ℝ} {ref x : SCAVariables ι κ} {k : κ}
    (href : 0 < ref.commonSinrSlack k)
    (hopt : IsOptimalP5 hHat δfb δce σnSq Pt rTarget η ref x) :
    0 < x.commonSinrSlack k :=
  commonSinrSlack_pos_of_isFeasibleP5 href hopt.1

/-- Any optimal solution `x` of `P₅` around a positive-SINR reference iterate `ref` has strictly
positive private-stream SINR slacks. -/
theorem privSinrSlack_pos_of_isOptimalP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    {rTarget : κ → ℝ} {η : ℝ} {ref x : SCAVariables ι κ} {k : κ}
    (href : 0 < ref.privSinrSlack k)
    (hopt : IsOptimalP5 hHat δfb δce σnSq Pt rTarget η ref x) :
    0 < x.privSinrSlack k :=
  privSinrSlack_pos_of_isFeasibleP5 href hopt.1

/-- Any optimal solution `x` of `P₅` around a positive-SINR reference iterate `ref` is feasible
for the nonconvex auxiliary problem `P₄` when `0 < σnSq`. -/
theorem isFeasibleP4Vars_of_isOptimalP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {rTarget : κ → ℝ} {η : ℝ} {ref x : SCAVariables ι κ}
    (hcomm : ∀ k : κ, 0 < ref.commonSinrSlack k)
    (hpriv : ∀ k : κ, 0 < ref.privSinrSlack k)
    (hopt : IsOptimalP5 hHat δfb δce σnSq Pt rTarget η ref x) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt x :=
  isFeasibleP4Vars_of_isFeasibleP5 hσ hcomm hpriv hopt.1

/-- Any optimal solution `x` of `P₅` around a positive-SINR reference iterate `ref` is self-feasible
for the next SCA subproblem centered at `x` when `0 < σnSq`. -/
theorem isFeasibleP5_self_of_isOptimalP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {rTarget : κ → ℝ} {η : ℝ} {ref x : SCAVariables ι κ}
    (hcomm : ∀ k : κ, 0 < ref.commonSinrSlack k)
    (hpriv : ∀ k : κ, 0 < ref.privSinrSlack k)
    (hopt : IsOptimalP5 hHat δfb δce σnSq Pt rTarget η ref x) :
    IsFeasibleP5 hHat δfb δce σnSq Pt x x :=
  isFeasibleP5_self hσ hcomm hpriv hopt.1

/-- Single-step objective descent (`Remark 4`): if `ref` is self-feasible for `P₅` and `x` is
optimal for `P₅` around `ref`, then `scaObjective rTarget η x ≤ scaObjective rTarget η ref`. -/
theorem scaObjective_le_of_isOptimalP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    {rTarget : κ → ℝ} {η : ℝ} {ref x : SCAVariables ι κ}
    (href : IsFeasibleP5 hHat δfb δce σnSq Pt ref ref)
    (hopt : IsOptimalP5 hHat δfb δce σnSq Pt rTarget η ref x) :
    scaObjective rTarget η x ≤ scaObjective rTarget η ref :=
  hopt.2 ref href

/-- Along any SCA iteration sequence `x : ℕ → SCAVariables ι κ` initialized from a positive-SINR
feasible point `x 0` of `P₄`, strict positivity of all common and private SINR slacks persists at
every iteration `n : ℕ`. -/
theorem scaSeq_pos_sinr {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ} {rTarget : κ → ℝ} {η : ℝ}
    {x : ℕ → SCAVariables ι κ}
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (n : ℕ) :
    (∀ k : κ, 0 < (x n).commonSinrSlack k) ∧ (∀ k : κ, 0 < (x n).privSinrSlack k) := by
  induction n with
  | zero => exact ⟨hcomm0, hpriv0⟩
  | succ n ih =>
    exact ⟨fun k ↦ commonSinrSlack_pos_of_isOptimalP5 (ih.1 k) (hstep n),
      fun k ↦ privSinrSlack_pos_of_isOptimalP5 (ih.2 k) (hstep n)⟩

/-- Every iterate `x n` along an SCA sequence initialized from a positive-SINR `P₄`-feasible point
`x 0` is self-feasible for the next SCA subproblem centered at `x n`. -/
theorem scaSeq_isFeasibleP5_self {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {rTarget : κ → ℝ} {η : ℝ} {x : ℕ → SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (n : ℕ) :
    IsFeasibleP5 hHat δfb δce σnSq Pt (x n) (x n) := by
  cases n with
  | zero => exact isFeasibleP5_self_of_p4Vars hσ hcomm0 hpriv0 hinit
  | succ m =>
    have hpos := scaSeq_pos_sinr hcomm0 hpriv0 hstep m
    exact isFeasibleP5_self_of_isOptimalP5 hσ hpos.1 hpos.2 (hstep m)

/-- Every iterate `x n` along an SCA sequence initialized from a positive-SINR `P₄`-feasible point
`x 0` remains feasible for the nonconvex auxiliary problem `P₄`. -/
theorem scaSeq_isFeasibleP4Vars {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {rTarget : κ → ℝ} {η : ℝ} {x : ℕ → SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (n : ℕ) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt (x n) := by
  cases n with
  | zero => exact hinit
  | succ m =>
    have hpos := scaSeq_pos_sinr hcomm0 hpriv0 hstep m
    exact isFeasibleP4Vars_of_isOptimalP5 hσ hpos.1 hpos.2 (hstep m)

/-- Every iterate `x n` along an SCA sequence yields a feasible precoder and common-rate allocation
`((x n).precoder, (x n).commonShare)` for the original rate-matching problem `P₁`. -/
theorem scaSeq_isFeasibleP1 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {rTarget : κ → ℝ} {η : ℝ} {x : ℕ → SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (n : ℕ) :
    IsFeasibleP1 hHat δfb δce σnSq Pt (x n).precoder (x n).commonShare :=
  ⟨sum_commonShare_le_commonRate_of_isFeasibleP4Vars
      (scaSeq_isFeasibleP4Vars hσ hinit hcomm0 hpriv0 hstep n),
    (scaSeq_isFeasibleP4Vars hσ hinit hcomm0 hpriv0 hstep n).1,
    (scaSeq_isFeasibleP4Vars hσ hinit hcomm0 hpriv0 hstep n).2.1⟩

/-- Monotone non-increasing objective descent (`Remark 4`): the sequence of regularized objective
values `n ↦ scaObjective rTarget η (x n)` is antitone on `ℕ`. -/
theorem scaSeq_antitone_objective {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {rTarget : κ → ℝ} {η : ℝ} {x : ℕ → SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1))) :
    Antitone (fun n : ℕ ↦ scaObjective rTarget η (x n)) :=
  antitone_nat_of_succ_le fun n ↦
    scaObjective_le_of_isOptimalP5
      (scaSeq_isFeasibleP5_self hσ hinit hcomm0 hpriv0 hstep n) (hstep n)

/-- Lower boundedness of the SCA objective sequence (`Remark 4`) for `0 ≤ η ≤ 1`. -/
theorem scaSeq_objective_bddBelow {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (x : ℕ → SCAVariables ι κ) :
    BddBelow (Set.range fun n : ℕ ↦ scaObjective rTarget η (x n)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact scaObjective_nonneg rTarget hη0 hη1 (x n)⟩

/-- Convergence of the SCA objective sequence (`Remark 4`): for `0 < σnSq` and `0 ≤ η ≤ 1`, the
sequence `n ↦ scaObjective rTarget η (x n)` converges to its infimum `L ≥ 0`. -/
theorem scaSeq_tendsto_objective {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {rTarget : κ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1))) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun n : ℕ ↦ scaObjective rTarget η (x n)) Filter.atTop (𝓝 L) := by
  refine ⟨⨅ n : ℕ, scaObjective rTarget η (x n), ?_, ?_⟩
  · exact le_ciInf fun n ↦ scaObjective_nonneg rTarget hη0 hη1 (x n)
  · exact tendsto_atTop_ciInf
      (scaSeq_antitone_objective hσ hinit hcomm0 hpriv0 hstep)
      (scaSeq_objective_bddBelow rTarget hη0 hη1 x)

/-! ### Guaranteed Positive-SINR Feasibility of `P₄` and `P₅` (`Remark 2`) -/

private lemma exists_vec_forall_inner_ne_zero {ι κ : Type*} [Fintype ι] [Finite κ]
    (hHat : κ → EuclideanSpace ℂ ι) (hh : ∀ k : κ, hHat k ≠ 0) :
    ∃ v : EuclideanSpace ℂ ι, ‖v‖ ≤ 1 ∧ ∀ k : κ, ⟪hHat k, v⟫_ℂ ≠ 0 := by
  classical
  cases nonempty_fintype κ
  have hex : ∀ s : Finset κ, ∃ u : EuclideanSpace ℂ ι, ∀ k ∈ s, ⟪hHat k, u⟫_ℂ ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert k s hk ih =>
      obtain ⟨u, hu⟩ := ih
      let w : EuclideanSpace ℂ ι := hHat k
      let Z : κ → Set ℝ := fun j ↦ {t : ℝ | ⟪hHat j, u + (t : ℂ) • w⟫_ℂ = 0}
      have hfin : ∀ j ∈ insert k s, (Z j).Finite := by
        intro j hj
        have hlin : ∀ t : ℝ,
            ⟪hHat j, u + (t : ℂ) • w⟫_ℂ = ⟪hHat j, u⟫_ℂ + (t : ℂ) * ⟪hHat j, w⟫_ℂ := by
          intro t
          rw [inner_add_right, inner_smul_right]
        by_cases hbw : ⟪hHat j, w⟫_ℂ = 0
        · have ha_ne : ⟪hHat j, u⟫_ℂ ≠ 0 := by
            rcases Finset.mem_insert.mp hj with rfl | hjs
            · exact absurd (inner_self_eq_zero.mp hbw) (hh j)
            · exact hu j hjs
          have hempty : Z j = ∅ := by
            ext t
            simp only [Z, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rw [hlin t, hbw, mul_zero, add_zero]
            exact ha_ne
          rw [hempty]
          exact Set.finite_empty
        · refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
          simp only [Z, Set.mem_ofPred_eq, hlin] at ht₁ ht₂
          have hsub : ((t₁ - t₂ : ℝ) : ℂ) * ⟪hHat j, w⟫_ℂ = 0 := by
            calc
              ((t₁ - t₂ : ℝ) : ℂ) * ⟪hHat j, w⟫_ℂ
                = (⟪hHat j, u⟫_ℂ + (t₁ : ℂ) * ⟪hHat j, w⟫_ℂ) -
                    (⟪hHat j, u⟫_ℂ + (t₂ : ℂ) * ⟪hHat j, w⟫_ℂ) := by
                  push_cast
                  ring
              _ = 0 - 0 := by rw [ht₁, ht₂]
              _ = 0 := sub_zero 0
          rcases mul_eq_zero.mp hsub with hdiff | hbw0
          · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hdiff)
          · exact absurd hbw0 hbw
      have hunion_fin : (⋃ j ∈ insert k s, Z j).Finite :=
        (insert k s).finite_toSet.biUnion hfin
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hunion_fin).nonempty
      refine ⟨u + (t : ℂ) • w, fun j hj hzero ↦ ht.2 ?_⟩
      exact Set.mem_biUnion hj hzero
  obtain ⟨u, hu⟩ := hex Finset.univ
  let r : ℝ := (‖u‖ + 1)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  refine ⟨r • u, ?_, fun k ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
    dsimp only [r]
    rw [inv_mul_eq_div]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)
  · have hsmul : (r • u : EuclideanSpace ℂ ι) = (r : ℂ) • u := by
      ext m
      simp [Complex.real_smul]
    rw [hsmul, inner_smul_right]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (hu k (Finset.mem_univ k))

/-- Guaranteed strictly-positive-SINR feasibility of `P₄` (`Remark 2`): for any nonempty antenna
feed set `ι`, positive power budget `0 < Pt`, positive noise variance `0 < σnSq`, and nonzero
channel estimates `∀ k, hHat k ≠ 0`, there exists a feasible point `x` of `P₄` whose common and
private SINR slacks are strictly positive for every user. -/
theorem exists_pos_sinr_feasibleP4Vars {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (hh : ∀ k : κ, hHat k ≠ 0)
    (δfb δce : ℝ) {σnSq Pt : ℝ} (hσ : 0 < σnSq) (hPt : 0 < Pt) :
    ∃ x : SCAVariables ι κ,
      IsFeasibleP4Vars hHat δfb δce σnSq Pt x ∧
        (∀ k : κ, 0 < x.commonSinrSlack k) ∧
        (∀ k : κ, 0 < x.privSinrSlack k) := by
  obtain ⟨v, hv_norm, hv_inner⟩ := exists_vec_forall_inner_ne_zero hHat hh
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < 1 + Fintype.card κ := by positivity
  set s : ℝ := Real.sqrt (Pt / (Fintype.card ι * (1 + Fintype.card κ)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hPt (mul_pos hcard_pos hk_pos))
  have hs_sq : s ^ 2 = Pt / (Fintype.card ι * (1 + Fintype.card κ)) :=
    Real.sq_sqrt (div_pos hPt (mul_pos hcard_pos hk_pos)).le
  let P : RSMAPrecoder ι κ := ⟨s • v, fun _ ↦ s • v⟩
  let ac : κ → ℝ := fun k ↦
    quadForm (effectiveFeedbackMatrix (hHat k) δfb) P.common /
      (commonInterference (hHat k) δfb δce P + σnSq)
  let bp : κ → ℝ := fun k ↦
    quadForm (effectiveFeedbackMatrix (hHat k) δfb) (P.priv k) /
      (privateInterference (hHat k) δfb δce k P + σnSq)
  let x : SCAVariables ι κ := ⟨P, 0, 0, ac, bp⟩
  have hquad_pos : ∀ k : κ, 0 < quadForm (effectiveFeedbackMatrix (hHat k) δfb) (s • v) := by
    intro k
    rw [quadForm_effectiveFeedbackMatrix_eq]
    have hsmul : (s • v : EuclideanSpace ℂ ι) = (s : ℂ) • v := by
      ext m
      simp [Complex.real_smul]
    have hinner_ne : ⟪hHat k, s • v⟫_ℂ ≠ 0 := by
      rw [hsmul, inner_smul_right]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') (hv_inner k)
    have hnorm_sq : 0 < ‖⟪hHat k, s • v⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hinner_ne)
    have hexp : 0 < Real.exp (-δfb ^ 2) := Real.exp_pos _
    have h1 : 0 ≤ 1 - Real.exp (-δfb ^ 2) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg δfb)))
    have hsum : 0 ≤ ∑ m : ι, ‖(hHat k).ofLp m‖ ^ 2 * ‖(s • v).ofLp m‖ ^ 2 :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact add_pos_of_pos_of_nonneg (mul_pos hexp hnorm_sq) (mul_nonneg h1 hsum)
  have hac_pos : ∀ k : κ, 0 < ac k := fun k ↦
    div_pos (hquad_pos k) (add_pos_of_nonneg_of_pos (commonInterference_nonneg _ _ _ P) hσ)
  have hbp_pos : ∀ k : κ, 0 < bp k := fun k ↦
    div_pos (hquad_pos k) (add_pos_of_nonneg_of_pos (privateInterference_nonneg _ _ _ k P) hσ)
  refine ⟨x, ?_, hac_pos, hbp_pos⟩
  refine (isFeasibleP4Vars_iff hHat δfb δce σnSq Pt x).mpr
    ⟨fun _ ↦ le_rfl, fun m ↦ ?_, fun k ↦ ⟨(hac_pos k).le, (hbp_pos k).le, le_rfl⟩,
      fun k ↦ ?_, fun _ ↦ le_rfl, fun k ↦ ?_, fun _ ↦ le_rfl⟩
  · rw [perFeedPower_def]
    have hvm_le : ‖v.ofLp m‖ ≤ 1 := (PiLp.norm_apply_le v m).trans hv_norm
    have hvm_sq : ‖v.ofLp m‖ ^ 2 ≤ 1 := by
      calc
        ‖v.ofLp m‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvm_le 2
        _ = 1 := one_pow 2
    have hentry : ‖(s • v).ofLp m‖ ^ 2 = s ^ 2 * ‖v.ofLp m‖ ^ 2 := by
      simp only [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
    calc
      ‖P.common.ofLp m‖ ^ 2 + ∑ _k : κ, ‖(P.priv _k).ofLp m‖ ^ 2
        = s ^ 2 * ‖v.ofLp m‖ ^ 2 + ∑ _k : κ, s ^ 2 * ‖v.ofLp m‖ ^ 2 := by
          dsimp only [P]
          rw [hentry]
      _ = (1 + Fintype.card κ) * (s ^ 2 * ‖v.ofLp m‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ (1 + Fintype.card κ) * (s ^ 2 * 1) := by gcongr
      _ = Pt / Fintype.card ι := by
          rw [mul_one, hs_sq]
          field_simp
  · dsimp only [x]
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact Real.logb_nonneg one_lt_two (by linarith [(hac_pos k).le])
  · dsimp only [x]
    simp only [Pi.zero_apply]
    exact Real.logb_nonneg one_lt_two (by linarith [(hbp_pos k).le])

/-- Guaranteed strictly-positive-SINR self-feasibility of the convex SCA subproblem `P₅`:
whenever `ι` is nonempty, `0 < Pt`, `0 < σnSq`, and `∀ k, hHat k ≠ 0`, there exists a reference
iterate `x` with strictly positive SINR slacks that is feasible for `P₅` centered at `x`. -/
theorem exists_pos_sinr_isFeasibleP5_self {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (hh : ∀ k : κ, hHat k ≠ 0)
    (δfb δce : ℝ) {σnSq Pt : ℝ} (hσ : 0 < σnSq) (hPt : 0 < Pt) :
    ∃ x : SCAVariables ι κ,
      IsFeasibleP5 hHat δfb δce σnSq Pt x x ∧
        (∀ k : κ, 0 < x.commonSinrSlack k) ∧
        (∀ k : κ, 0 < x.privSinrSlack k) := by
  obtain ⟨x, hx4, hcomm, hpriv⟩ := exists_pos_sinr_feasibleP4Vars hHat hh δfb δce hσ hPt
  exact ⟨x, isFeasibleP5_self_of_p4Vars hσ hcomm hpriv hx4, hcomm, hpriv⟩

/-! ### Concrete 3GPP NTN 4×5 Overloaded Multibeam LEO Witness (`Section IV`, `Table 1`) -/

/-- Carrier wavelength `λ = 0.015` m (`20` GHz Ka-band) in the 3GPP NTN evaluation (`Table 1`). -/
def ntnKaWavelength : ℝ := 0.015

/-- Bandwidth `B = 400 × 10^6` Hz (`400` MHz) in the 3GPP NTN evaluation (`Table 1`). -/
def ntnBandwidth : ℝ := 400e6

/-- 3 dB beamwidth angle `θ_{3dB} = 1.7647°` in radians (`Table 1`). -/
noncomputable def ntnTheta3dB : ℝ := 1.7647 * Real.pi / 180

/-- Maximum satellite spot-beam gain `G_{max} = 10^{38.5 / 10}` (`38.5` dBi, `Table 1`). -/
noncomputable def ntnGMax : ℝ := (10 : ℝ) ^ ((38.5 : ℝ) / 10)

/-- User terminal antenna gain `G_R = 10^{39.7 / 10}` (`39.7` dBi, `Table 1`). -/
noncomputable def ntnGR : ℝ := (10 : ℝ) ^ ((39.7 : ℝ) / 10)

/-- Receiving system noise temperature `T_{sys} = 150` K (`Table 1`). -/
def ntnTSys : ℝ := 150

/-- Boltzmann constant `κ = 1.380649 × 10^{-23}` J/K. -/
def ntnBoltzmann : ℝ := 1.380649e-23

/-- LEO satellite slant range `d = 600 × 10^3` m (`600` km altitude, `Table 1`). -/
def ntnAltitude : ℝ := 600e3

/-- Total satellite transmit power budget `P_t = 4 × 10^{21.52 / 10} / 1000` W (`21.52` dBm per
feed across `N_t = 4` feeds). -/
noncomputable def ntnTotalPower : ℝ := 4 * (10 : ℝ) ^ ((21.52 : ℝ) / 10) / 1000

/-- Feedback phase-perturbation standard deviation `δ_{fb} = 5°` in radians. -/
noncomputable def ntnDeltaFb : ℝ := 5 * Real.pi / 180

/-- Estimation phase-perturbation standard deviation `δ_{ce} = 2°` in radians. -/
noncomputable def ntnDeltaCe : ℝ := 2 * Real.pi / 180

/-- Heterogeneous target traffic demand vector `r_{target} = [2, 2, 3, 3.5, 4]^T` bps/Hz across
`K = 5` users (`Section IV`). -/
def ntn4x5TargetRates : Fin 5 → ℝ := ![2, 2, 3, 3.5, 4]

/-- Concrete 4-feed, 5-user overloaded multibeam LEO channel matrix constructed from the physical
Bessel spot-beam gain, free-space path loss, and temperate European rain attenuation (`μ = -2.6` dB)
in `Section II-A` and `Table 1`. -/
noncomputable def ntn4x5Channel (k : Fin 5) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 fun m : Fin 4 ↦
    let θ : ℝ := if m.val = k.val % 4 then 0 else ntnTheta3dB / 2
    let g := beamGain ntnGMax (offAxisAngleParam θ ntnTheta3dB)
    let χ := rainAttenuationLinear (-2.6)
    channelCoeff g ntnGR ntnAltitude ntnKaWavelength ntnBoltzmann ntnTSys ntnBandwidth χ 0

/-- Every user channel vector in the 3GPP NTN 4×5 overloaded multibeam system is nonzero. -/
theorem ntn4x5Channel_ne_zero (k : Fin 5) : ntn4x5Channel k ≠ 0 := by
  let m₀ : Fin 4 := ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
  intro hzero
  have hm₀ : (ntn4x5Channel k).ofLp m₀ = 0 := by
    rw [hzero]
    rfl
  have hθ : (if m₀.val = k.val % 4 then (0 : ℝ) else ntnTheta3dB / 2) = 0 := by
    simp [m₀]
  have hg_pos : 0 < beamGain ntnGMax (offAxisAngleParam 0 ntnTheta3dB) := by
    rw [beamGain_offAxisAngleParam_zero_left]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) _
  have hgR_pos : 0 < ntnGR := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) _
  have hd_pos : 0 < ntnAltitude := by norm_num [ntnAltitude]
  have hw_pos : 0 < ntnKaWavelength := by norm_num [ntnKaWavelength]
  have hk_pos : 0 < ntnBoltzmann := by norm_num [ntnBoltzmann]
  have ht_pos : 0 < ntnTSys := by norm_num [ntnTSys]
  have hb_pos : 0 < ntnBandwidth := by norm_num [ntnBandwidth]
  have hχ_pos : 0 < rainAttenuationLinear (-2.6) := rainAttenuationLinear_pos _
  have hre_pos : 0 < ((ntn4x5Channel k).ofLp m₀).re := by
    dsimp only [ntn4x5Channel]
    rw [hθ, channelCoeff_zero_phase, Complex.ofReal_re]
    positivity
  rw [hm₀, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- Joint intended-domain witness for the 3GPP NTN 4-feed, 5-user overloaded multibeam LEO system
under nonzero feedback (`δfb = 5°`) and estimation (`δce = 2°`) phase perturbations (`Table 1`):
constructs an explicit `x : SCAVariables (Fin 4) (Fin 5)` satisfying `IsFeasibleP1`, `IsFeasibleP2`,
`IsFeasibleP4`, `IsFeasibleP4Vars`, and self-feasible `IsFeasibleP5` with strictly positive common
and private SINR slacks and strictly positive common and private achievable rates. -/
theorem ntn4x5_joint_feasibility_witness :
    ∃ x : SCAVariables (Fin 4) (Fin 5),
      IsFeasibleP1 ntn4x5Channel ntnDeltaFb ntnDeltaCe 1 ntnTotalPower
        x.precoder x.commonShare ∧
      IsFeasibleP2 ntn4x5Channel ntnDeltaFb ntnDeltaCe 1 ntnTotalPower
        x.precoder x.commonShare x.privRateSlack ∧
      IsFeasibleP4 ntn4x5Channel ntnDeltaFb ntnDeltaCe 1 ntnTotalPower
        x.precoder x.commonShare x.privRateSlack x.commonSinrSlack x.privSinrSlack ∧
      IsFeasibleP4Vars ntn4x5Channel ntnDeltaFb ntnDeltaCe 1 ntnTotalPower x ∧
      IsFeasibleP5 ntn4x5Channel ntnDeltaFb ntnDeltaCe 1 ntnTotalPower x x ∧
      (∀ k : Fin 5, 0 < x.commonSinrSlack k ∧ 0 < x.privSinrSlack k) ∧
      (∀ k : Fin 5,
        0 < commonRate (ntn4x5Channel k) ntnDeltaFb ntnDeltaCe 1 x.precoder ∧
        0 < privateRate (ntn4x5Channel k) ntnDeltaFb ntnDeltaCe k 1 x.precoder) := by
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hPt : 0 < ntnTotalPower := by
    rw [ntnTotalPower]
    positivity
  obtain ⟨x₀, hx4, hcomm, hpriv⟩ :=
    exists_pos_sinr_feasibleP4Vars ntn4x5Channel ntn4x5Channel_ne_zero ntnDeltaFb ntnDeltaCe hσ hPt
  have hx2 : IsFeasibleP2 ntn4x5Channel ntnDeltaFb ntnDeltaCe 1 ntnTotalPower
      x₀.precoder x₀.commonShare x₀.privRateSlack :=
    isFeasibleP2_of_isFeasibleP4 ((isFeasibleP4Vars_iff_isFeasibleP4 _ _ _ _ _ x₀).mp hx4)
  have hx1 : IsFeasibleP1 ntn4x5Channel ntnDeltaFb ntnDeltaCe 1 ntnTotalPower
      x₀.precoder x₀.commonShare :=
    isFeasibleP1_of_isFeasibleP2 hx2
  have hx4_unpacked : IsFeasibleP4 ntn4x5Channel ntnDeltaFb ntnDeltaCe 1 ntnTotalPower
      x₀.precoder x₀.commonShare x₀.privRateSlack x₀.commonSinrSlack x₀.privSinrSlack :=
    (isFeasibleP4Vars_iff_isFeasibleP4 _ _ _ _ _ x₀).mp hx4
  have hx5 : IsFeasibleP5 ntn4x5Channel ntnDeltaFb ntnDeltaCe 1 ntnTotalPower x₀ x₀ :=
    isFeasibleP5_self_of_p4Vars hσ hcomm hpriv hx4
  refine ⟨x₀, hx1, hx2, hx4_unpacked, hx4, hx5, fun k ↦ ⟨hcomm k, hpriv k⟩, fun k ↦ ⟨?_, ?_⟩⟩
  · have hcomm_le := (isFeasibleP4Vars_iff _ _ _ _ _ x₀).mp hx4 |>.2.2.2.2.1 k
    rw [commonRate_def]
    have hpos_sinr :
        0 < quadForm (effectiveFeedbackMatrix (ntn4x5Channel k) ntnDeltaFb) x₀.precoder.common /
          (commonInterference (ntn4x5Channel k) ntnDeltaFb ntnDeltaCe x₀.precoder + 1) :=
      (hcomm k).trans_le hcomm_le
    exact Real.logb_pos one_lt_two (by linarith)
  · have hpriv_le := (isFeasibleP4Vars_iff _ _ _ _ _ x₀).mp hx4 |>.2.2.2.2.2.2 k
    rw [privateRate_def]
    have hpos_sinr :
        0 < quadForm (effectiveFeedbackMatrix (ntn4x5Channel k) ntnDeltaFb) (x₀.precoder.priv k) /
          (privateInterference (ntn4x5Channel k) ntnDeltaFb ntnDeltaCe k x₀.precoder + 1) :=
      (hpriv k).trans_le hpriv_le
    exact Real.logb_pos one_lt_two (by linarith)

end Papers.arxiv_2502_05535
