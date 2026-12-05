module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and Line Roald,
"Electricity Market Bidding for Renewable Electrolyzer Plants: An Opportunity Cost Approach",
arXiv:2501.16844 (2025), https://arxiv.org/abs/2501.16844. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_16844.PiecewiseLinear
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DC Optimal Power Flow Market Clearing and Locational Marginal Prices

Formalization of Section III.D (Eqs. (13a)–(13f)) and the Locational Marginal Price (LMP)
duality and Renewable Electrolyzer Plant (REP) profit-optimality theorems of Section IV.E.2 from
Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and Line Roald, *Electricity Market
Bidding for Renewable Electrolyzer Plants: An Opportunity Cost Approach* (`arXiv:2501.16844`).

## Main declarations

- **DC OPF network and primal schedule**: `Papers.arxiv_2501_16844.DcOpfNetwork`,
  `Papers.arxiv_2501_16844.DcOpfSchedule`, `Papers.arxiv_2501_16844.DcOpfSchedule.totalCost`,
  `Papers.arxiv_2501_16844.DcOpfSchedule.systemGenerationCost`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.branchFlow`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.epigraphCost`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.IsFeasible`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.IsOptimal`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.sum_gen_eq_sum_demand`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.epigraphCost_le_cost`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.isOptimal_cost_eq_epigraph`.
- **Embedding a market-bidding REP into DC OPF**:
  `Papers.arxiv_2501_16844.DcOpfNetwork.IsRepBus`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.epigraphCost_rep_eq_opportunityCost`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.isOptimal_rep_cost_eq_opportunityCost`.
- **Dual problem, LMPs, KKT optimality, and strong duality**:
  `Papers.arxiv_2501_16844.DcOpfDual`, `Papers.arxiv_2501_16844.DcOpfNetwork.IsDualFeasible`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.dualObj`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.weak_duality`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.IsKKT`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.isOptimal_of_isKKT`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.exists_isKKT_of_isOptimal`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.generator_surplus_max_of_isKKT`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.rep_profit_max_of_isKKT`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.rep_operationalProfit_nonneg_of_isKKT`.

## Source correspondence

Corresponds to `2_Methodology.tex` (Section III.D, Eqs. (13a)–(13f)) and
`3_Results.tex` (Section IV.D.1 & IV.E.2):

- Eqs. (13a)–(13f): `DcOpfNetwork`, `DcOpfSchedule`,
  `DcOpfSchedule.totalCost`, `DcOpfNetwork.IsFeasible`, `DcOpfNetwork.IsOptimal`.
- Epigraph binding remark (Section III.D, line 275): `DcOpfNetwork.epigraphCost`,
  `DcOpfNetwork.isOptimal_cost_eq_epigraph`.
- LMP dual variable `\lambda_n^{\mathrm{DA}}` of Eq. (13c): `DcOpfDual`,
  `DcOpfNetwork.IsDualFeasible`, `DcOpfNetwork.weak_duality`,
  `DcOpfNetwork.exists_isKKT_of_isOptimal`.
- Section IV.D.1 (`\sum_{g \in \mathcal{G} \setminus \mathrm{REP}} c_g^{\mathrm{G}}`):
  `DcOpfSchedule.systemGenerationCost`.
- Section IV.E.2 (REP profit maximization & nonnegative operational profit under LMP clearing):
  `DcOpfNetwork.rep_profit_max_of_isKKT`, `DcOpfNetwork.rep_operationalProfit_nonneg_of_isKKT`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2501_16844

/-! ### DC Optimal Power Flow model -/

/-- A DC Optimal Power Flow (DC OPF) electricity market network on a finite bus set `N` with
per-bus piecewise-linear convex cost curves indexed by `Piece n` (nonempty). -/
structure DcOpfNetwork (N : Type*) [Fintype N] [DecidableEq N] where
  /-- Index type for the piecewise-linear cost segments at bus `n`. -/
  Piece : N → Type
  /-- Finiteness of cost segments at each bus `n`. -/
  pieceFintype : ∀ n, Fintype (Piece n)
  /-- Every generator has at least one cost segment. -/
  pieceNonempty : ∀ n, Nonempty (Piece n)
  /-- Piecewise-linear cost slope `\alpha_{n,i}` at bus `n`, segment `i`. -/
  slope : ∀ n, Piece n → ℝ
  /-- Piecewise-linear cost intercept `\beta_{n,i}` at bus `n`, segment `i`. -/
  intercept : ∀ n, Piece n → ℝ
  /-- Inflexible nodal electricity demand `P_n^{\mathrm{D}}`. -/
  demand : N → ℝ
  /-- Minimum generation limit `\underline{P}_n^{\mathrm{G}}` (negative for an importing REP). -/
  genMin : N → ℝ
  /-- Maximum generation limit `\bar{P}_n^{\mathrm{G}}`. -/
  genMax : N → ℝ
  /-- Symmetric branch susceptance `B_{nm} = 1 / X_{nm}` (`0` on non-edges). -/
  susceptance : N → N → ℝ
  /-- Symmetry of branch susceptance: `B_{nm} = B_{mn}`. -/
  susceptance_symm : ∀ n m, susceptance n m = susceptance m n
  /-- Symmetric nonnegative branch thermal flow limit `\bar{P}_{nm}`. -/
  flowLimit : N → N → ℝ
  /-- Nonnegativity of branch thermal limits. -/
  flowLimit_nonneg : ∀ n m, 0 ≤ flowLimit n m
  /-- Reference bus `n_{\mathrm{ref}}` where voltage angle is fixed to `0`. -/
  refNode : N

attribute [local instance] DcOpfNetwork.pieceFintype DcOpfNetwork.pieceNonempty

/-- Primal decision vector `(c^{\mathrm{G}}, p^{\mathrm{G}}, \theta)` for a DC OPF network. -/
@[ext]
structure DcOpfSchedule (N : Type*) where
  /-- Epigraph generation cost variable `c_n^{\mathrm{G}}` at bus `n`. -/
  cost : N → ℝ
  /-- Cleared power generation schedule `p_n^{\mathrm{G}}` at bus `n`. -/
  gen : N → ℝ
  /-- Nodal voltage phase angle `\theta_n` at bus `n`. -/
  angle : N → ℝ

namespace DcOpfSchedule

section Costs

variable {N : Type*} [Fintype N]

/-- Total DC OPF objective `\sum_{n \in \mathcal{N}} c_n^{\mathrm{G}}`. -/
def totalCost (s : DcOpfSchedule N) : ℝ :=
  ∑ n : N, s.cost n

/-- Definitional unfolding of `DcOpfSchedule.totalCost`. -/
theorem totalCost_def (s : DcOpfSchedule N) : s.totalCost = ∑ n : N, s.cost n := rfl

/-- System-wide cost of generation excluding a designated REP bus `repBus`:
`\sum_{n \neq \mathrm{repBus}} c_n^{\mathrm{G}}`. -/
def systemGenerationCost [DecidableEq N] (s : DcOpfSchedule N) (repBus : N) : ℝ :=
  ∑ n ∈ Finset.univ.erase repBus, s.cost n

/-- Definitional unfolding of `DcOpfSchedule.systemGenerationCost`. -/
theorem systemGenerationCost_def [DecidableEq N] (s : DcOpfSchedule N) (repBus : N) :
    s.systemGenerationCost repBus = ∑ n ∈ Finset.univ.erase repBus, s.cost n :=
  rfl

/-- Decomposition of the DC OPF objective into REP cost plus non-REP system generation cost. -/
theorem totalCost_eq_add_systemGenerationCost [DecidableEq N] (s : DcOpfSchedule N) (repBus : N) :
    s.totalCost = s.cost repBus + s.systemGenerationCost repBus := by
  rw [totalCost, systemGenerationCost, ← Finset.add_sum_erase _ _ (Finset.mem_univ repBus)]

end Costs

end DcOpfSchedule

namespace DcOpfNetwork

section Primal

variable {N : Type*} [Fintype N] [DecidableEq N] (net : DcOpfNetwork N)

/-- DC power flow on branch `(n, m)`:
`B_{nm} (\theta_n - \theta_m) = (\theta_n - \theta_m) / X_{nm}`. -/
def branchFlow (θ : N → ℝ) (n m : N) : ℝ :=
  net.susceptance n m * (θ n - θ m)

/-- Definitional unfolding of `branchFlow`. -/
theorem branchFlow_def (θ : N → ℝ) (n m : N) :
    net.branchFlow θ n m = net.susceptance n m * (θ n - θ m) :=
  rfl

/-- Branch flows are skew-symmetric: `f_{nm} = -f_{mn}`. -/
theorem branchFlow_skew (θ : N → ℝ) (n m : N) :
    net.branchFlow θ n m = -net.branchFlow θ m n := by
  simp only [branchFlow, net.susceptance_symm n m]
  ring

/-- The sum of all directed branch flows across the entire network vanishes identically. -/
theorem sum_branchFlow_eq_zero (θ : N → ℝ) :
    ∑ n : N, ∑ m : N, net.branchFlow θ n m = 0 := by
  have hswap : ∑ n : N, ∑ m : N, net.branchFlow θ n m =
      ∑ m : N, ∑ n : N, net.branchFlow θ n m := Finset.sum_comm
  have hneg : ∑ m : N, ∑ n : N, net.branchFlow θ n m =
      -(∑ n : N, ∑ m : N, net.branchFlow θ n m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact net.branchFlow_skew θ n m
  linarith

/-- Exact piecewise-linear convex cost envelope at bus `n`:
`\max_{i \in \mathcal{I}_n} (\alpha_{n,i} p + \beta_{n,i})`. -/
noncomputable def epigraphCost (n : N) (p : ℝ) : ℝ :=
  (Finset.univ.image fun i : net.Piece n ↦ net.slope n i * p + net.intercept n i).max'
    (Finset.univ_nonempty.image _)

/-- Definitional unfolding of `epigraphCost`. -/
theorem epigraphCost_def (n : N) (p : ℝ) :
    net.epigraphCost n p =
      (Finset.univ.image fun i : net.Piece n ↦ net.slope n i * p + net.intercept n i).max'
        (Finset.univ_nonempty.image _) :=
  rfl

/-- Upper-bound characterization of `epigraphCost`. -/
theorem epigraphCost_le_iff (n : N) (p c : ℝ) :
    net.epigraphCost n p ≤ c ↔ ∀ i : net.Piece n, net.slope n i * p + net.intercept n i ≤ c := by
  rw [epigraphCost, Finset.max'_le_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Every segment lower-bounds `epigraphCost`. -/
theorem piece_le_epigraphCost (n : N) (i : net.Piece n) (p : ℝ) :
    net.slope n i * p + net.intercept n i ≤ net.epigraphCost n p := by
  rw [epigraphCost]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun k : net.Piece n ↦ net.slope n k * p + net.intercept n k)
      (Finset.mem_univ i))

/-- Primal feasibility predicate for the DC OPF problem:
1. `epigraph`: `c_n^{\mathrm{G}} \ge \alpha_{n,i} p_n^{\mathrm{G}} + \beta_{n,i}` for all `n, i`;
2. `powerBalance`: `p_n^{\mathrm{G}} - P_n^{\mathrm{D}} = \sum_m B_{nm} (\theta_n - \theta_m)`;
3. `flowLower` and `flowUpper`: `-\bar{P}_{nm} \le B_{nm} (\theta_n - \theta_m) \le \bar{P}_{nm}`;
4. `genLower` and `genUpper`:
   `\underline{P}_n^{\mathrm{G}} \le p_n^{\mathrm{G}} \le \bar{P}_n^{\mathrm{G}}`;
5. `refAngle`: `\theta_{\mathrm{ref}} = 0`. -/
structure IsFeasible (s : DcOpfSchedule N) : Prop where
  /-- Epigraph linear cost lower bounds at every bus and piece. -/
  epigraph : ∀ n (i : net.Piece n), net.slope n i * s.gen n + net.intercept n i ≤ s.cost n
  /-- Nodal DC power balance equations. -/
  powerBalance : ∀ n, s.gen n - net.demand n = ∑ m : N, net.branchFlow s.angle n m
  /-- Lower branch thermal flow limits. -/
  flowLower : ∀ n m, -net.flowLimit n m ≤ net.branchFlow s.angle n m
  /-- Upper branch thermal flow limits. -/
  flowUpper : ∀ n m, net.branchFlow s.angle n m ≤ net.flowLimit n m
  /-- Lower generation capacity bounds. -/
  genLower : ∀ n, net.genMin n ≤ s.gen n
  /-- Upper generation capacity bounds. -/
  genUpper : ∀ n, s.gen n ≤ net.genMax n
  /-- Reference bus voltage phase angle normalization. -/
  refAngle : s.angle net.refNode = 0

/-- Primal optimality predicate for a DC OPF schedule minimizing `totalCost` over `IsFeasible`. -/
def IsOptimal (s : DcOpfSchedule N) : Prop :=
  net.IsFeasible s ∧ ∀ s', net.IsFeasible s' → s.totalCost ≤ s'.totalCost

/-- Definitional unfolding of `IsOptimal`. -/
theorem isOptimal_def (s : DcOpfSchedule N) :
    net.IsOptimal s =
      (net.IsFeasible s ∧ ∀ s', net.IsFeasible s' → s.totalCost ≤ s'.totalCost) :=
  rfl

/-- System-wide power conservation: every feasible DC OPF schedule satisfies
`\sum_n p_n^{\mathrm{G}} = \sum_n P_n^{\mathrm{D}}`. -/
theorem sum_gen_eq_sum_demand {s : DcOpfSchedule N} (hs : net.IsFeasible s) :
    ∑ n : N, s.gen n = ∑ n : N, net.demand n := by
  have hsum : ∑ n : N, (s.gen n - net.demand n) = 0 := by
    calc ∑ n : N, (s.gen n - net.demand n)
        = ∑ n : N, ∑ m : N, net.branchFlow s.angle n m :=
            Finset.sum_congr rfl fun n _ ↦ hs.powerBalance n
      _ = 0 := net.sum_branchFlow_eq_zero s.angle
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- For every feasible schedule, `epigraphCost n (s.gen n) ≤ s.cost n`. -/
theorem epigraphCost_le_cost {s : DcOpfSchedule N} (hs : net.IsFeasible s) (n : N) :
    net.epigraphCost n (s.gen n) ≤ s.cost n :=
  (net.epigraphCost_le_iff n (s.gen n) (s.cost n)).mpr (hs.epigraph n)

/-- Tightening every cost variable `s.cost n` down to `epigraphCost n (s.gen n)` preserves DC OPF
feasibility. -/
theorem isFeasible_tightened {s : DcOpfSchedule N} (hs : net.IsFeasible s) :
    net.IsFeasible ⟨fun n ↦ net.epigraphCost n (s.gen n), s.gen, s.angle⟩ where
  epigraph n i := net.piece_le_epigraphCost n i (s.gen n)
  powerBalance := hs.powerBalance
  flowLower := hs.flowLower
  flowUpper := hs.flowUpper
  genLower := hs.genLower
  genUpper := hs.genUpper
  refAngle := hs.refAngle

/-- Exact epigraph binding theorem: at any optimal DC OPF solution, the epigraph inequality binds
with equality at every bus `n`, i.e.,
`s.cost n = \max_{i \in \mathcal{I}_n} (\alpha_{n,i} p_n^{\mathrm{G}} + \beta_{n,i})`. -/
theorem isOptimal_cost_eq_epigraph {s : DcOpfSchedule N} (hopt : net.IsOptimal s) (n : N) :
    s.cost n = net.epigraphCost n (s.gen n) := by
  let sTight : DcOpfSchedule N := ⟨fun m ↦ net.epigraphCost m (s.gen m), s.gen, s.angle⟩
  have htight : net.IsFeasible sTight := net.isFeasible_tightened hopt.1
  have htot : s.totalCost ≤ sTight.totalCost := hopt.2 sTight htight
  have hsum_eq : ∑ m : N, (s.cost m - net.epigraphCost m (s.gen m)) = 0 := by
    have hge : 0 ≤ ∑ m : N, (s.cost m - net.epigraphCost m (s.gen m)) :=
      Finset.sum_nonneg fun m _ ↦ sub_nonneg.mpr (net.epigraphCost_le_cost hopt.1 m)
    rw [Finset.sum_sub_distrib] at hge ⊢
    simp only [DcOpfSchedule.totalCost, sTight] at htot
    linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    fun m _ ↦ sub_nonneg.mpr (net.epigraphCost_le_cost hopt.1 m)).mp hsum_eq n (Finset.mem_univ n)
  linarith

end Primal

/-! ### Embedding a market-bidding REP into DC OPF -/

section RepEmbedding

variable {N : Type*} [Fintype N] [DecidableEq N] (net : DcOpfNetwork N)

/-- Predicate stating that bus `n` of `net` represents a market-bidding Renewable Electrolyzer
Plant (REP) with concave piecewise-linear hydrogen production curve `C`, hydrogen price `lamH`,
available renewable power `pRES`, and active piece index `j`, configured with bid limits
`bidDomain pRES C.cap` and opportunity-cost slopes and intercepts `(oppSlope, oppIntercept)`. -/
def IsRepBus {k : ℕ} (n : N) (C : ConcavePwlCurve k) (lamH pRES : ℝ) (j : Fin (k + 1)) : Prop :=
  net.genMin n = bidLowerBound pRES C.cap ∧
  net.genMax n = pRES ∧
  ∃ e : net.Piece n ≃ Fin (k + 1),
    (∀ i : net.Piece n, net.slope n i = C.oppSlope lamH (e i)) ∧
    (∀ i : net.Piece n, net.intercept n i = C.oppIntercept lamH pRES j (e i))

/-- Definitional unfolding of `IsRepBus`. -/
theorem isRepBus_def {k : ℕ} (n : N) (C : ConcavePwlCurve k) (lamH pRES : ℝ) (j : Fin (k + 1)) :
    net.IsRepBus n C lamH pRES j =
      (net.genMin n = bidLowerBound pRES C.cap ∧
       net.genMax n = pRES ∧
       ∃ e : net.Piece n ≃ Fin (k + 1),
         (∀ i : net.Piece n, net.slope n i = C.oppSlope lamH (e i)) ∧
         (∀ i : net.Piece n, net.intercept n i = C.oppIntercept lamH pRES j (e i))) :=
  rfl

/-- At a REP bus, `net.epigraphCost n p` equals `C.oppEnvelope lamH pRES j p`, which in turn
equals `opportunityCost C.eval lamH C.cap pRES p` whenever `0 ≤ lamH` and `j` is active at
`pRES`. -/
theorem epigraphCost_rep_eq_opportunityCost {k : ℕ} {n : N} {C : ConcavePwlCurve k}
    {lamH pRES : ℝ} {j : Fin (k + 1)} (hrep : net.IsRepBus n C lamH pRES j)
    (hlam : 0 ≤ lamH) (hj : C.IsActiveExtPiece j pRES) (p : ℝ) :
    net.epigraphCost n p = opportunityCost C.eval lamH C.cap pRES p := by
  rcases hrep with ⟨_, _, e, hslope, hint⟩
  rw [← C.oppEnvelope_eq_opportunityCost hlam hj p]
  refine le_antisymm ?_ ?_
  · rw [net.epigraphCost_le_iff]
    intro i
    rw [hslope i, hint i]
    exact C.oppPiece_le_oppEnvelope lamH pRES j (e i) p
  · rw [C.oppEnvelope_le_iff]
    intro idx
    let i := e.symm idx
    have hpiece := net.piece_le_epigraphCost n i p
    rw [hslope i, hint i, Equiv.apply_symm_apply] at hpiece
    exact hpiece

/-- At an optimal DC OPF solution, the REP bus's cost variable `s.cost n` equals its exact
opportunity cost `opportunityCost C.eval lamH C.cap pRES (s.gen n)`. -/
theorem isOptimal_rep_cost_eq_opportunityCost {k : ℕ} {n : N} {C : ConcavePwlCurve k}
    {lamH pRES : ℝ} {j : Fin (k + 1)} (hrep : net.IsRepBus n C lamH pRES j)
    (hlam : 0 ≤ lamH) (hj : C.IsActiveExtPiece j pRES)
    {s : DcOpfSchedule N} (hopt : net.IsOptimal s) :
    s.cost n = opportunityCost C.eval lamH C.cap pRES (s.gen n) := by
  rw [net.isOptimal_cost_eq_epigraph hopt n,
    net.epigraphCost_rep_eq_opportunityCost hrep hlam hj (s.gen n)]

end RepEmbedding

end DcOpfNetwork

/-! ### Dual problem, Locational Marginal Prices (LMPs), KKT optimality, and strong duality -/

/-- Dual multiplier vector for the DC OPF linear program. The nodal multiplier `lmp n` is the
Locational Marginal Price `\lambda_n^{\mathrm{DA}}` associated with nodal power balance. -/
structure DcOpfDual (N : Type*) [Fintype N] [DecidableEq N] (net : DcOpfNetwork N) where
  /-- Convex-combination weights `\pi_{n,i} \ge 0` dual to epigraph cost inequalities. -/
  epiMult : ∀ n, net.Piece n → ℝ
  /-- Locational Marginal Price (LMP) `\lambda_n^{\mathrm{DA}}` dual to nodal power balance. -/
  lmp : N → ℝ
  /-- Dual multiplier `\mu^-_{nm} \ge 0` on lower branch thermal flow limits. -/
  flowMinMult : N → N → ℝ
  /-- Dual multiplier `\mu^+_{nm} \ge 0` on upper branch thermal flow limits. -/
  flowMaxMult : N → N → ℝ
  /-- Dual multiplier `\nu^-_n \ge 0` on lower generation capacity limits. -/
  genMinMult : N → ℝ
  /-- Dual multiplier `\nu^+_n \ge 0` on upper generation capacity limits. -/
  genMaxMult : N → ℝ
  /-- Dual multiplier `\rho` on the reference bus angle constraint `\theta_{\mathrm{ref}} = 0`. -/
  refMult : ℝ

namespace DcOpfNetwork

section Duality

variable {N : Type*} [Fintype N] [DecidableEq N] (net : DcOpfNetwork N)

/-- Dual feasibility for the DC OPF linear program: nonnegativity of inequality multipliers plus
stationarity of the Lagrangian with respect to `c_n^{\mathrm{G}}`, `p_n^{\mathrm{G}}`, and
`\theta_n`. -/
structure IsDualFeasible (d : DcOpfDual N net) : Prop where
  /-- Nonnegativity of epigraph multipliers. -/
  epiMult_nonneg : ∀ n i, 0 ≤ d.epiMult n i
  /-- Nonnegativity of lower flow limit multipliers. -/
  flowMinMult_nonneg : ∀ n m, 0 ≤ d.flowMinMult n m
  /-- Nonnegativity of upper flow limit multipliers. -/
  flowMaxMult_nonneg : ∀ n m, 0 ≤ d.flowMaxMult n m
  /-- Nonnegativity of lower generation limit multipliers. -/
  genMinMult_nonneg : ∀ n, 0 ≤ d.genMinMult n
  /-- Nonnegativity of upper generation limit multipliers. -/
  genMaxMult_nonneg : ∀ n, 0 ≤ d.genMaxMult n
  /-- Stationarity w.r.t. `c_n^{\mathrm{G}}`: `\sum_i \pi_{n,i} = 1`. -/
  stat_cost : ∀ n, ∑ i : net.Piece n, d.epiMult n i = 1
  /-- Stationarity w.r.t. `p_n^{\mathrm{G}}`:
  `\sum_i \pi_{n,i} \alpha_{n,i} - \lambda_n^{\mathrm{DA}} - \nu^-_n + \nu^+_n = 0`. -/
  stat_gen : ∀ n,
    (∑ i : net.Piece n, d.epiMult n i * net.slope n i) - d.lmp n - d.genMinMult n +
      d.genMaxMult n = 0
  /-- Stationarity w.r.t. `\theta_n` for every bus `n`. -/
  stat_angle : ∀ n,
    (∑ m : N, net.susceptance n m *
      ((d.lmp n - d.lmp m) + (d.flowMaxMult n m - d.flowMinMult n m) -
        (d.flowMaxMult m n - d.flowMinMult m n))) +
      (if n = net.refNode then d.refMult else 0) = 0

/-- Dual objective value of the DC OPF linear program. -/
def dualObj (d : DcOpfDual N net) : ℝ :=
  (∑ n : N, ∑ i : net.Piece n, d.epiMult n i * net.intercept n i) +
    (∑ n : N, d.lmp n * net.demand n) -
    (∑ n : N, ∑ m : N, (d.flowMinMult n m + d.flowMaxMult n m) * net.flowLimit n m) +
    (∑ n : N, (d.genMinMult n * net.genMin n - d.genMaxMult n * net.genMax n))

/-- Helper algebraic identity rewriting the bilinear angle-flow pairing across all branches. -/
private theorem sum_angle_pairing (θ : N → ℝ) (w : N → N → ℝ) :
    ∑ n : N, ∑ m : N, w n m * net.branchFlow θ n m =
      ∑ n : N, θ n * ∑ m : N, net.susceptance n m * (w n m - w m n) := by
  have h1 : ∑ n : N, ∑ m : N, w n m * net.branchFlow θ n m =
      (∑ n : N, ∑ m : N, w n m * net.susceptance n m * θ n) -
        ∑ n : N, ∑ m : N, w n m * net.susceptance n m * θ m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [branchFlow]
    ring
  have h2 : ∑ n : N, ∑ m : N, w n m * net.susceptance n m * θ m =
      ∑ n : N, ∑ m : N, w m n * net.susceptance n m * θ n := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [net.susceptance_symm m n]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Vanishing of the dual-weighted branch-flow sum under angle stationarity and reference-bus
normalization. -/
private theorem branchFlow_dual_sum_eq_zero {s : DcOpfSchedule N} {d : DcOpfDual N net}
    (hs : net.IsFeasible s) (hd : net.IsDualFeasible d) :
    (∑ n : N, ∑ m : N, d.lmp n * net.branchFlow s.angle n m) +
    (∑ n : N, ∑ m : N, d.flowMaxMult n m * net.branchFlow s.angle n m) -
    (∑ n : N, ∑ m : N, d.flowMinMult n m * net.branchFlow s.angle n m) = 0 := by
  have hang : ∑ n : N, s.angle n *
      ((∑ m : N, net.susceptance n m *
        ((d.lmp n - d.lmp m) + (d.flowMaxMult n m - d.flowMinMult n m) -
          (d.flowMaxMult m n - d.flowMinMult m n))) +
        (if n = net.refNode then d.refMult else 0)) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [hd.stat_angle n, mul_zero]
  have href : ∑ n : N, s.angle n * (if n = net.refNode then d.refMult else 0) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    split_ifs with hn
    · rw [hn, hs.refAngle, zero_mul]
    · rw [mul_zero]
  have hpair := net.sum_angle_pairing s.angle
    (fun n m ↦ d.lmp n + d.flowMaxMult n m - d.flowMinMult n m)
  have hpair_rhs :
      ∑ n : N, s.angle n * ∑ m : N, net.susceptance n m *
        ((d.lmp n + d.flowMaxMult n m - d.flowMinMult n m) -
          (d.lmp m + d.flowMaxMult m n - d.flowMinMult m n)) = 0 := by
    have heq :
        ∑ n : N, s.angle n * ∑ m : N, net.susceptance n m *
          ((d.lmp n + d.flowMaxMult n m - d.flowMinMult n m) -
            (d.lmp m + d.flowMaxMult m n - d.flowMinMult m n)) =
        ∑ n : N, s.angle n * ∑ m : N, net.susceptance n m *
          ((d.lmp n - d.lmp m) + (d.flowMaxMult n m - d.flowMinMult n m) -
            (d.flowMaxMult m n - d.flowMinMult m n)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [heq]
    have hsplit : ∑ n : N, s.angle n *
        ((∑ m : N, net.susceptance n m *
          ((d.lmp n - d.lmp m) + (d.flowMaxMult n m - d.flowMinMult n m) -
            (d.flowMaxMult m n - d.flowMinMult m n))) +
          (if n = net.refNode then d.refMult else 0)) =
        (∑ n : N, s.angle n * ∑ m : N, net.susceptance n m *
          ((d.lmp n - d.lmp m) + (d.flowMaxMult n m - d.flowMinMult n m) -
            (d.flowMaxMult m n - d.flowMinMult m n))) +
        ∑ n : N, s.angle n * (if n = net.refNode then d.refMult else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ mul_add _ _ _
    linarith
  have hflow_zero :
      ∑ n : N, ∑ m : N, (d.lmp n + d.flowMaxMult n m - d.flowMinMult n m) *
        net.branchFlow s.angle n m = 0 := by
    rw [hpair, hpair_rhs]
  have hrew :
      ∑ n : N, ∑ m : N, (d.lmp n + d.flowMaxMult n m - d.flowMinMult n m) *
        net.branchFlow s.angle n m =
      (∑ n : N, ∑ m : N, d.lmp n * net.branchFlow s.angle n m) +
      (∑ n : N, ∑ m : N, d.flowMaxMult n m * net.branchFlow s.angle n m) -
      (∑ n : N, ∑ m : N, d.flowMinMult n m * net.branchFlow s.angle n m) := by
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Exact primal-minus-dual gap decomposition for any primal schedule `s` and dual vector `d`
satisfying `IsDualFeasible`. -/
theorem primal_sub_dual_eq {s : DcOpfSchedule N} {d : DcOpfDual N net}
    (hs : net.IsFeasible s) (hd : net.IsDualFeasible d) :
    s.totalCost - net.dualObj d =
      (∑ n : N, ∑ i : net.Piece n,
        d.epiMult n i * (s.cost n - (net.slope n i * s.gen n + net.intercept n i))) +
      (∑ n : N, ∑ m : N,
        d.flowMinMult n m * (net.branchFlow s.angle n m + net.flowLimit n m)) +
      (∑ n : N, ∑ m : N,
        d.flowMaxMult n m * (net.flowLimit n m - net.branchFlow s.angle n m)) +
      (∑ n : N, d.genMinMult n * (s.gen n - net.genMin n)) +
      (∑ n : N, d.genMaxMult n * (net.genMax n - s.gen n)) := by
  have hcost : s.totalCost = ∑ n : N, ∑ i : net.Piece n, d.epiMult n i * s.cost n := by
    rw [DcOpfSchedule.totalCost]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_mul, hd.stat_cost n, one_mul]
  have hgen : ∑ n : N, s.gen n *
      ((∑ i : net.Piece n, d.epiMult n i * net.slope n i) - d.lmp n - d.genMinMult n +
        d.genMaxMult n) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by rw [hd.stat_gen n, mul_zero]
  have hbal : ∑ n : N, d.lmp n * (s.gen n - net.demand n) =
      ∑ n : N, ∑ m : N, d.lmp n * net.branchFlow s.angle n m :=
    Finset.sum_congr rfl fun n _ ↦ by rw [hs.powerBalance n, Finset.mul_sum]
  have hflow_expand := net.branchFlow_dual_sum_eq_zero hs hd
  have hgen_expand :
      (∑ n : N, ∑ i : net.Piece n, d.epiMult n i * net.slope n i * s.gen n) -
      (∑ n : N, d.lmp n * s.gen n) -
      (∑ n : N, d.genMinMult n * s.gen n) +
      (∑ n : N, d.genMaxMult n * s.gen n) = 0 := by
    have hterm : ∀ n : N,
        s.gen n * ((∑ i : net.Piece n, d.epiMult n i * net.slope n i) - d.lmp n -
          d.genMinMult n + d.genMaxMult n) =
        (∑ i : net.Piece n, d.epiMult n i * net.slope n i * s.gen n) -
          d.lmp n * s.gen n - d.genMinMult n * s.gen n + d.genMaxMult n * s.gen n := by
      intro n
      rw [mul_add, mul_sub, mul_sub, Finset.mul_sum]
      have hs1 : ∑ i : net.Piece n, s.gen n * (d.epiMult n i * net.slope n i) =
          ∑ i : net.Piece n, d.epiMult n i * net.slope n i * s.gen n :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs1]
      ring
    have hrew :
        ∑ n : N, s.gen n *
          ((∑ i : net.Piece n, d.epiMult n i * net.slope n i) - d.lmp n - d.genMinMult n +
            d.genMaxMult n) =
        (∑ n : N, ∑ i : net.Piece n, d.epiMult n i * net.slope n i * s.gen n) -
        (∑ n : N, d.lmp n * s.gen n) -
        (∑ n : N, d.genMinMult n * s.gen n) +
        (∑ n : N, d.genMaxMult n * s.gen n) := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hbal_expand :
      (∑ n : N, d.lmp n * s.gen n) - (∑ n : N, d.lmp n * net.demand n) =
        ∑ n : N, ∑ m : N, d.lmp n * net.branchFlow s.angle n m := by
    have hrew : ∑ n : N, d.lmp n * (s.gen n - net.demand n) =
        (∑ n : N, d.lmp n * s.gen n) - ∑ n : N, d.lmp n * net.demand n := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hepi_expand :
      ∑ n : N, ∑ i : net.Piece n,
        d.epiMult n i * (s.cost n - (net.slope n i * s.gen n + net.intercept n i)) =
      (∑ n : N, ∑ i : net.Piece n, d.epiMult n i * s.cost n) -
      (∑ n : N, ∑ i : net.Piece n, d.epiMult n i * net.slope n i * s.gen n) -
      (∑ n : N, ∑ i : net.Piece n, d.epiMult n i * net.intercept n i) := by
    have ht : ∀ n (i : net.Piece n),
        d.epiMult n i * (s.cost n - (net.slope n i * s.gen n + net.intercept n i)) =
        d.epiMult n i * s.cost n - d.epiMult n i * net.slope n i * s.gen n -
          d.epiMult n i * net.intercept n i := fun _ _ ↦ by ring
    simp only [ht, Finset.sum_sub_distrib]
  have hfmin_expand :
      ∑ n : N, ∑ m : N, d.flowMinMult n m * (net.branchFlow s.angle n m + net.flowLimit n m) =
      (∑ n : N, ∑ m : N, d.flowMinMult n m * net.branchFlow s.angle n m) +
      (∑ n : N, ∑ m : N, d.flowMinMult n m * net.flowLimit n m) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hfmax_expand :
      ∑ n : N, ∑ m : N, d.flowMaxMult n m * (net.flowLimit n m - net.branchFlow s.angle n m) =
      (∑ n : N, ∑ m : N, d.flowMaxMult n m * net.flowLimit n m) -
      (∑ n : N, ∑ m : N, d.flowMaxMult n m * net.branchFlow s.angle n m) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hgmin_expand :
      ∑ n : N, d.genMinMult n * (s.gen n - net.genMin n) =
      (∑ n : N, d.genMinMult n * s.gen n) - (∑ n : N, d.genMinMult n * net.genMin n) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hgmax_expand :
      ∑ n : N, d.genMaxMult n * (net.genMax n - s.gen n) =
      (∑ n : N, d.genMaxMult n * net.genMax n) - (∑ n : N, d.genMaxMult n * s.gen n) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hdual_expand : net.dualObj d =
      (∑ n : N, ∑ i : net.Piece n, d.epiMult n i * net.intercept n i) +
      (∑ n : N, d.lmp n * net.demand n) -
      ((∑ n : N, ∑ m : N, d.flowMinMult n m * net.flowLimit n m) +
        (∑ n : N, ∑ m : N, d.flowMaxMult n m * net.flowLimit n m)) +
      ((∑ n : N, d.genMinMult n * net.genMin n) -
        (∑ n : N, d.genMaxMult n * net.genMax n)) := by
    simp only [dualObj, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/-- **DC OPF weak duality**: for every primal feasible schedule `s` and dual feasible
price/multiplier vector `d`, `dualObj d ≤ s.totalCost`. -/
theorem weak_duality {s : DcOpfSchedule N} {d : DcOpfDual N net}
    (hs : net.IsFeasible s) (hd : net.IsDualFeasible d) :
    net.dualObj d ≤ s.totalCost := by
  have hgap := net.primal_sub_dual_eq hs hd
  have h1 : 0 ≤ ∑ n : N, ∑ i : net.Piece n,
      d.epiMult n i * (s.cost n - (net.slope n i * s.gen n + net.intercept n i)) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hd.epiMult_nonneg n i) (sub_nonneg.mpr (hs.epigraph n i))
  have h2 : 0 ≤ ∑ n : N, ∑ m : N,
      d.flowMinMult n m * (net.branchFlow s.angle n m + net.flowLimit n m) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hd.flowMinMult_nonneg n m) (by linarith [hs.flowLower n m])
  have h3 : 0 ≤ ∑ n : N, ∑ m : N,
      d.flowMaxMult n m * (net.flowLimit n m - net.branchFlow s.angle n m) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hd.flowMaxMult_nonneg n m) (sub_nonneg.mpr (hs.flowUpper n m))
  have h4 : 0 ≤ ∑ n : N, d.genMinMult n * (s.gen n - net.genMin n) :=
    Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hd.genMinMult_nonneg n) (sub_nonneg.mpr (hs.genLower n))
  have h5 : 0 ≤ ∑ n : N, d.genMaxMult n * (net.genMax n - s.gen n) :=
    Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hd.genMaxMult_nonneg n) (sub_nonneg.mpr (hs.genUpper n))
  linarith

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for the DC OPF linear program:
primal feasibility, dual feasibility, and complementary slackness on all inequality constraints. -/
structure IsKKT (s : DcOpfSchedule N) (d : DcOpfDual N net) : Prop where
  /-- Primal feasibility. -/
  primal : net.IsFeasible s
  /-- Dual feasibility. -/
  dual : net.IsDualFeasible d
  /-- Complementary slackness for epigraph cost inequalities. -/
  cs_epigraph : ∀ n i,
    d.epiMult n i * (s.cost n - (net.slope n i * s.gen n + net.intercept n i)) = 0
  /-- Complementary slackness for lower branch thermal flow limits. -/
  cs_flowLower : ∀ n m,
    d.flowMinMult n m * (net.branchFlow s.angle n m + net.flowLimit n m) = 0
  /-- Complementary slackness for upper branch thermal flow limits. -/
  cs_flowUpper : ∀ n m,
    d.flowMaxMult n m * (net.flowLimit n m - net.branchFlow s.angle n m) = 0
  /-- Complementary slackness for lower generation capacity limits. -/
  cs_genLower : ∀ n, d.genMinMult n * (s.gen n - net.genMin n) = 0
  /-- Complementary slackness for upper generation capacity limits. -/
  cs_genUpper : ∀ n, d.genMaxMult n * (net.genMax n - s.gen n) = 0

/-- KKT conditions imply zero duality gap `s.totalCost = dualObj d`. -/
theorem totalCost_eq_dualObj_of_isKKT {s : DcOpfSchedule N} {d : DcOpfDual N net}
    (hkkt : net.IsKKT s d) :
    s.totalCost = net.dualObj d := by
  have hgap := net.primal_sub_dual_eq hkkt.primal hkkt.dual
  have h1 : ∑ n : N, ∑ i : net.Piece n,
      d.epiMult n i * (s.cost n - (net.slope n i * s.gen n + net.intercept n i)) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun i _ ↦ hkkt.cs_epigraph n i
  have h2 : ∑ n : N, ∑ m : N,
      d.flowMinMult n m * (net.branchFlow s.angle n m + net.flowLimit n m) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ hkkt.cs_flowLower n m
  have h3 : ∑ n : N, ∑ m : N,
      d.flowMaxMult n m * (net.flowLimit n m - net.branchFlow s.angle n m) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ hkkt.cs_flowUpper n m
  have h4 : ∑ n : N, d.genMinMult n * (s.gen n - net.genMin n) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ hkkt.cs_genLower n
  have h5 : ∑ n : N, d.genMaxMult n * (net.genMax n - s.gen n) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ hkkt.cs_genUpper n
  linarith

/-- KKT sufficiency: any primal–dual pair `(s, d)` satisfying `IsKKT` yields a globally optimal
DC OPF schedule `s`. -/
theorem isOptimal_of_isKKT {s : DcOpfSchedule N} {d : DcOpfDual N net}
    (hkkt : net.IsKKT s d) :
    net.IsOptimal s := by
  refine ⟨hkkt.primal, fun s' hs' ↦ ?_⟩
  rw [net.totalCost_eq_dualObj_of_isKKT hkkt]
  exact net.weak_duality hs' hkkt.dual

/-- Zero duality gap implies KKT complementary slackness. -/
theorem isKKT_of_dualObj_eq {s : DcOpfSchedule N} {d : DcOpfDual N net}
    (hs : net.IsFeasible s) (hd : net.IsDualFeasible d) (heq : s.totalCost = net.dualObj d) :
    net.IsKKT s d := by
  have hgap := net.primal_sub_dual_eq hs hd
  have h1 : 0 ≤ ∑ n : N, ∑ i : net.Piece n,
      d.epiMult n i * (s.cost n - (net.slope n i * s.gen n + net.intercept n i)) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hd.epiMult_nonneg n i) (sub_nonneg.mpr (hs.epigraph n i))
  have h2 : 0 ≤ ∑ n : N, ∑ m : N,
      d.flowMinMult n m * (net.branchFlow s.angle n m + net.flowLimit n m) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hd.flowMinMult_nonneg n m) (by linarith [hs.flowLower n m])
  have h3 : 0 ≤ ∑ n : N, ∑ m : N,
      d.flowMaxMult n m * (net.flowLimit n m - net.branchFlow s.angle n m) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hd.flowMaxMult_nonneg n m) (sub_nonneg.mpr (hs.flowUpper n m))
  have h4 : 0 ≤ ∑ n : N, d.genMinMult n * (s.gen n - net.genMin n) :=
    Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hd.genMinMult_nonneg n) (sub_nonneg.mpr (hs.genLower n))
  have h5 : 0 ≤ ∑ n : N, d.genMaxMult n * (net.genMax n - s.gen n) :=
    Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hd.genMaxMult_nonneg n) (sub_nonneg.mpr (hs.genUpper n))
  have hz1 : ∑ n : N, ∑ i : net.Piece n,
      d.epiMult n i * (s.cost n - (net.slope n i * s.gen n + net.intercept n i)) = 0 := by linarith
  have hz2 : ∑ n : N, ∑ m : N,
      d.flowMinMult n m * (net.branchFlow s.angle n m + net.flowLimit n m) = 0 := by linarith
  have hz3 : ∑ n : N, ∑ m : N,
      d.flowMaxMult n m * (net.flowLimit n m - net.branchFlow s.angle n m) = 0 := by linarith
  have hz4 : ∑ n : N, d.genMinMult n * (s.gen n - net.genMin n) = 0 := by linarith
  have hz5 : ∑ n : N, d.genMaxMult n * (net.genMax n - s.gen n) = 0 := by linarith
  refine ⟨hs, hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i
    have hn := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hd.epiMult_nonneg m j) (sub_nonneg.mpr (hs.epigraph m j))).mp hz1 n
      (Finset.mem_univ n)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hd.epiMult_nonneg n j) (sub_nonneg.mpr (hs.epigraph n j))).mp hn i
      (Finset.mem_univ i)
  · intro n m
    have hn := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hd.flowMinMult_nonneg a b) (by linarith [hs.flowLower a b])).mp hz2 n
      (Finset.mem_univ n)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hd.flowMinMult_nonneg n b) (by linarith [hs.flowLower n b])).mp hn m
      (Finset.mem_univ m)
  · intro n m
    have hn := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hd.flowMaxMult_nonneg a b) (sub_nonneg.mpr (hs.flowUpper a b))).mp hz3 n
      (Finset.mem_univ n)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hd.flowMaxMult_nonneg n b) (sub_nonneg.mpr (hs.flowUpper n b))).mp hn m
      (Finset.mem_univ m)
  · intro n
    exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_nonneg (hd.genMinMult_nonneg m) (sub_nonneg.mpr (hs.genLower m))).mp hz4 n
      (Finset.mem_univ n)
  · intro n
    exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_nonneg (hd.genMaxMult_nonneg m) (sub_nonneg.mpr (hs.genUpper m))).mp hz5 n
      (Finset.mem_univ n)

/-! #### Affine Farkas LP encoding for unconditional strong duality -/

private abbrev LpVar (N : Type*) := N ⊕ N ⊕ N

private abbrev LpRow :=
  (Sigma net.Piece) ⊕
  (N ⊕ N) ⊕
  ((N × N) ⊕ (N × N)) ⊕
  (N ⊕ N) ⊕
  (Unit ⊕ Unit)

private def lpLaplacian (n m : N) : ℝ :=
  (if n = m then ∑ k : N, net.susceptance n k else 0) - net.susceptance n m

private noncomputable def lpMatrix : Matrix (LpRow net) (LpVar N) ℝ :=
  let rowEpi : Sigma net.Piece → LpVar N → ℝ := fun p ↦
    Sum.elim (fun n' ↦ if p.1 = n' then -1 else 0)
      (Sum.elim (fun n' ↦ if p.1 = n' then net.slope p.1 p.2 else 0) (fun _ ↦ 0))
  let rowPbLo : N → LpVar N → ℝ := fun n ↦
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun n' ↦ if n = n' then -1 else 0) (net.lpLaplacian n))
  let rowPbHi : N → LpVar N → ℝ := fun n ↦
    Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun n' ↦ if n = n' then 1 else 0) (fun m ↦ -net.lpLaplacian n m))
  let rowFlLo : N × N → LpVar N → ℝ := fun e ↦
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0)
      (fun k ↦ (if k = e.2 then net.susceptance e.1 e.2 else 0) -
        (if k = e.1 then net.susceptance e.1 e.2 else 0)))
  let rowFlHi : N × N → LpVar N → ℝ := fun e ↦
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0)
      (fun k ↦ (if k = e.1 then net.susceptance e.1 e.2 else 0) -
        (if k = e.2 then net.susceptance e.1 e.2 else 0)))
  let rowGnLo : N → LpVar N → ℝ := fun n ↦
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun n' ↦ if n = n' then -1 else 0) (fun _ ↦ 0))
  let rowGnHi : N → LpVar N → ℝ := fun n ↦
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun n' ↦ if n = n' then 1 else 0) (fun _ ↦ 0))
  let rowRfLo : Unit → LpVar N → ℝ := fun _ ↦
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun k ↦ if k = net.refNode then 1 else 0))
  let rowRfHi : Unit → LpVar N → ℝ := fun _ ↦
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun k ↦ if k = net.refNode then -1 else 0))
  Matrix.of
    (Sum.elim rowEpi
      (Sum.elim (Sum.elim rowPbLo rowPbHi)
        (Sum.elim (Sum.elim rowFlLo rowFlHi)
          (Sum.elim (Sum.elim rowGnLo rowGnHi) (Sum.elim rowRfLo rowRfHi)))))

private def lpRhs : LpRow net → ℝ :=
  Sum.elim (fun p : Sigma net.Piece ↦ -net.intercept p.1 p.2)
    (Sum.elim (Sum.elim (fun n ↦ -net.demand n) net.demand)
      (Sum.elim (Sum.elim (fun e : N × N ↦ net.flowLimit e.1 e.2)
          (fun e : N × N ↦ net.flowLimit e.1 e.2))
        (Sum.elim (Sum.elim (fun n ↦ -net.genMin n) net.genMax)
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)))))

private def lpObj : LpVar N → ℝ :=
  Sum.elim (fun _ ↦ -1) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))

private def toLpVec (x : DcOpfSchedule N) : LpVar N → ℝ :=
  Sum.elim x.cost (Sum.elim x.gen x.angle)

private def ofLpVec (z : LpVar N → ℝ) : DcOpfSchedule N :=
  ⟨fun n ↦ z (.inl n), fun n ↦ z (.inr (.inl n)), fun n ↦ z (.inr (.inr n))⟩

private def dualOfLpMult (u : LpRow net → ℝ) : DcOpfDual N net where
  epiMult n i := u (.inl ⟨n, i⟩)
  lmp n := u (.inr (.inl (.inl n))) - u (.inr (.inl (.inr n)))
  flowMinMult n m := u (.inr (.inr (.inl (.inl (n, m)))))
  flowMaxMult n m := u (.inr (.inr (.inl (.inr (n, m)))))
  genMinMult n := u (.inr (.inr (.inr (.inl (.inl n)))))
  genMaxMult n := u (.inr (.inr (.inr (.inl (.inr n)))))
  refMult := u (.inr (.inr (.inr (.inr (.inl ()))))) -
    u (.inr (.inr (.inr (.inr (.inr ())))))

private theorem sum_lpVar {M : Type*} [Fintype M] (f : LpVar M → ℝ) :
    ∑ v : LpVar M, f v = (∑ n : M, f (.inl n)) + (∑ n : M, f (.inr (.inl n))) +
      (∑ n : M, f (.inr (.inr n))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]

private theorem sum_lpRow (g : LpRow net → ℝ) :
    ∑ r : LpRow net, g r =
      (∑ n : N, ∑ i : net.Piece n, g (Sum.inl ⟨n, i⟩)) +
      (∑ n : N, g (Sum.inr (Sum.inl (Sum.inl n)))) +
      (∑ n : N, g (Sum.inr (Sum.inl (Sum.inr n)))) +
      (∑ a : N, ∑ b : N, g (Sum.inr (Sum.inr (Sum.inl (Sum.inl (a, b)))))) +
      (∑ a : N, ∑ b : N, g (Sum.inr (Sum.inr (Sum.inl (Sum.inr (a, b)))))) +
      (∑ n : N, g (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl n)))))) +
      (∑ n : N, g (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr n)))))) +
      g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) +
      g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have hu1 : ∑ x : Unit, g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) =
      g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) := Fintype.sum_unique _
  have hu2 : ∑ x : Unit, g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))) =
      g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) := Fintype.sum_unique _
  rw [hu1, hu2]
  ring

private theorem sum_lpLaplacian_mul (θ : N → ℝ) (n : N) :
    ∑ m : N, net.lpLaplacian n m * θ m = ∑ m : N, net.branchFlow θ n m := by
  simp only [lpLaplacian, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul, branchFlow, mul_sub]

private theorem lpMatrix_mulVec_le_iff (z : LpVar N → ℝ) :
    net.lpMatrix *ᵥ z ≤ net.lpRhs ↔ net.IsFeasible (ofLpVec z) := by
  have hA_epi : ∀ (n : N) (i : net.Piece n),
      (net.lpMatrix *ᵥ z) (.inl ⟨n, i⟩) =
        -(ofLpVec z).cost n + net.slope n i * (ofLpVec z).gen n := by
    intro n i; simp only [Matrix.mulVec, dotProduct]; rw [sum_lpVar]; simp [lpMatrix, ofLpVec]
  have hA_pbLo : ∀ n : N, (net.lpMatrix *ᵥ z) (.inr (.inl (.inl n))) =
      -(ofLpVec z).gen n + ∑ m : N, net.branchFlow (ofLpVec z).angle n m := by
    intro n; rw [← net.sum_lpLaplacian_mul (ofLpVec z).angle n]
    simp only [Matrix.mulVec, dotProduct]; rw [sum_lpVar]; simp [lpMatrix, ofLpVec]
  have hA_pbHi : ∀ n : N, (net.lpMatrix *ᵥ z) (.inr (.inl (.inr n))) =
      (ofLpVec z).gen n - ∑ m : N, net.branchFlow (ofLpVec z).angle n m := by
    intro n; rw [← net.sum_lpLaplacian_mul (ofLpVec z).angle n]
    simp only [Matrix.mulVec, dotProduct]; rw [sum_lpVar]; simp [lpMatrix, ofLpVec, sub_eq_add_neg]
  have hA_flLo : ∀ n m : N, (net.lpMatrix *ᵥ z) (.inr (.inr (.inl (.inl (n, m))))) =
      -net.branchFlow (ofLpVec z).angle n m := by
    intro n m; simp only [Matrix.mulVec, dotProduct]; rw [sum_lpVar]
    simp only [lpMatrix, ofLpVec, branchFlow, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_mul, ite_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hA_flHi : ∀ n m : N, (net.lpMatrix *ᵥ z) (.inr (.inr (.inl (.inr (n, m))))) =
      net.branchFlow (ofLpVec z).angle n m := by
    intro n m; simp only [Matrix.mulVec, dotProduct]; rw [sum_lpVar]
    simp only [lpMatrix, ofLpVec, branchFlow, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_mul, ite_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hA_gnLo : ∀ n : N, (net.lpMatrix *ᵥ z) (.inr (.inr (.inr (.inl (.inl n))))) =
      -(ofLpVec z).gen n := by
    intro n; simp only [Matrix.mulVec, dotProduct]; rw [sum_lpVar]; simp [lpMatrix, ofLpVec]
  have hA_gnHi : ∀ n : N, (net.lpMatrix *ᵥ z) (.inr (.inr (.inr (.inl (.inr n))))) =
      (ofLpVec z).gen n := by
    intro n; simp only [Matrix.mulVec, dotProduct]; rw [sum_lpVar]; simp [lpMatrix, ofLpVec]
  have hA_rfLo : (net.lpMatrix *ᵥ z) (.inr (.inr (.inr (.inr (.inl ()))))) =
      (ofLpVec z).angle net.refNode := by
    simp only [Matrix.mulVec, dotProduct]; rw [sum_lpVar]; simp [lpMatrix, ofLpVec]
  have hA_rfHi : (net.lpMatrix *ᵥ z) (.inr (.inr (.inr (.inr (.inr ()))))) =
      -(ofLpVec z).angle net.refNode := by
    simp only [Matrix.mulVec, dotProduct]; rw [sum_lpVar]; simp [lpMatrix, ofLpVec]
  constructor
  · intro hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n i; have h := hz (.inl ⟨n, i⟩); rw [hA_epi] at h
      simp only [lpRhs, Sum.elim_inl] at h; linarith
    · intro n
      have h1 := hz (.inr (.inl (.inl n))); have h2 := hz (.inr (.inl (.inr n)))
      rw [hA_pbLo] at h1; rw [hA_pbHi] at h2
      simp only [lpRhs, Sum.elim_inr, Sum.elim_inl] at h1 h2; linarith
    · intro n m; have h := hz (.inr (.inr (.inl (.inl (n, m)))))
      rw [hA_flLo] at h; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl] at h; linarith
    · intro n m; have h := hz (.inr (.inr (.inl (.inr (n, m)))))
      rw [hA_flHi] at h; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl] at h; linarith
    · intro n; have h := hz (.inr (.inr (.inr (.inl (.inl n)))))
      rw [hA_gnLo] at h; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl] at h; linarith
    · intro n; have h := hz (.inr (.inr (.inr (.inl (.inr n)))))
      rw [hA_gnHi] at h; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl] at h; linarith
    · have h1 := hz (.inr (.inr (.inr (.inr (.inl ())))))
      have h2 := hz (.inr (.inr (.inr (.inr (.inr ())))))
      rw [hA_rfLo] at h1; rw [hA_rfHi] at h2
      simp only [lpRhs, Sum.elim_inr, Sum.elim_inl] at h1 h2; linarith
  · intro hfeas r
    rcases r with ⟨n, i⟩ | (n | n) | ((⟨n, m⟩ | ⟨n, m⟩) | (n | n) | (⟨⟩ | ⟨⟩))
    · rw [hA_epi]; simp only [lpRhs, Sum.elim_inl]; linarith [hfeas.epigraph n i]
    · rw [hA_pbLo]; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl]; linarith [hfeas.powerBalance n]
    · rw [hA_pbHi]; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl]; linarith [hfeas.powerBalance n]
    · rw [hA_flLo]; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl]; linarith [hfeas.flowLower n m]
    · rw [hA_flHi]; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl]; linarith [hfeas.flowUpper n m]
    · rw [hA_gnLo]; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl]; linarith [hfeas.genLower n]
    · rw [hA_gnHi]; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl]; linarith [hfeas.genUpper n]
    · rw [hA_rfLo]; simp only [lpRhs, Sum.elim_inr, Sum.elim_inl]; linarith [hfeas.refAngle]
    · rw [hA_rfHi]; simp only [lpRhs, Sum.elim_inr]; linarith [hfeas.refAngle]

private theorem stat_angle_of_lpTranspose {u : LpRow net → ℝ}
    (hAu : net.lpMatrixᵀ *ᵥ u = lpObj) (n : N) :
    (∑ m : N, net.susceptance n m *
      (((net.dualOfLpMult u).lmp n - (net.dualOfLpMult u).lmp m) +
        ((net.dualOfLpMult u).flowMaxMult n m - (net.dualOfLpMult u).flowMinMult n m) -
        ((net.dualOfLpMult u).flowMaxMult m n - (net.dualOfLpMult u).flowMinMult m n))) +
      (if n = net.refNode then (net.dualOfLpMult u).refMult else 0) = 0 := by
  have h := congrFun hAu (.inr (.inr n))
  simp only [Matrix.mulVec, dotProduct] at h
  rw [net.sum_lpRow] at h
  simp only [lpMatrix, lpObj, Matrix.transpose_apply, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, add_zero] at h
  have hlmp1 : (∑ k : N, net.lpLaplacian k n * u (.inr (.inl (.inl k)))) =
      ∑ m : N, net.susceptance n m *
        (u (.inr (.inl (.inl n))) - u (.inr (.inl (.inl m)))) := by
    simp only [lpLaplacian, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_sub]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [net.susceptance_symm m n]
  have hlmp2 : (∑ k : N, -net.lpLaplacian k n * u (.inr (.inl (.inr k)))) =
      -(∑ m : N, net.susceptance n m *
        (u (.inr (.inl (.inr n))) - u (.inr (.inl (.inr m))))) := by
    simp only [neg_mul, Finset.sum_neg_distrib]; congr 1
    simp only [lpLaplacian, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_sub]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [net.susceptance_symm m n]
  have hfmin :
      (∑ a : N, ∑ b : N,
        ((if n = b then net.susceptance a b else 0) -
          (if n = a then net.susceptance a b else 0)) *
          u (.inr (.inr (.inl (.inl (a, b)))))) =
      ∑ m : N, net.susceptance n m *
        (u (.inr (.inr (.inl (.inl (m, n))))) - u (.inr (.inr (.inl (.inl (n, m)))))) := by
    simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hswap2 :
        (∑ a : N, ∑ b : N, if n = a then net.susceptance a b *
          u (.inr (.inr (.inl (.inl (a, b))))) else 0) =
        ∑ m : N, net.susceptance n m * u (.inr (.inr (.inl (.inl (n, m))))) := by
      have hs : ∀ a : N,
          (∑ b : N, if n = a then net.susceptance a b *
            u (.inr (.inr (.inl (.inl (a, b))))) else 0) =
          if n = a then ∑ b : N, net.susceptance a b *
            u (.inr (.inr (.inl (.inl (a, b))))) else 0 := by
        intro a; split_ifs <;> simp
      simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hswap2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [net.susceptance_symm m n, mul_sub]
  have hfmax :
      (∑ a : N, ∑ b : N,
        ((if n = a then net.susceptance a b else 0) -
          (if n = b then net.susceptance a b else 0)) *
          u (.inr (.inr (.inl (.inr (a, b)))))) =
      ∑ m : N, net.susceptance n m *
        (u (.inr (.inr (.inl (.inr (n, m))))) - u (.inr (.inr (.inl (.inr (m, n)))))) := by
    simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hswap2 :
        (∑ a : N, ∑ b : N, if n = a then net.susceptance a b *
          u (.inr (.inr (.inl (.inr (a, b))))) else 0) =
        ∑ m : N, net.susceptance n m * u (.inr (.inr (.inl (.inr (n, m))))) := by
      have hs : ∀ a : N,
          (∑ b : N, if n = a then net.susceptance a b *
            u (.inr (.inr (.inl (.inr (a, b))))) else 0) =
          if n = a then ∑ b : N, net.susceptance a b *
            u (.inr (.inr (.inl (.inr (a, b))))) else 0 := by
        intro a; split_ifs <;> simp
      simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hswap2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [net.susceptance_symm m n, mul_sub]
  have href1 :
      (if n = net.refNode then (1 : ℝ) else 0) * u (.inr (.inr (.inr (.inr (.inl ()))))) +
      (if n = net.refNode then (-1 : ℝ) else 0) * u (.inr (.inr (.inr (.inr (.inr ()))))) =
      if n = net.refNode then (net.dualOfLpMult u).refMult else 0 := by
    dsimp only [dualOfLpMult]; split_ifs <;> ring
  have hcomb :
      ∑ m : N, net.susceptance n m *
        (((net.dualOfLpMult u).lmp n - (net.dualOfLpMult u).lmp m) +
          ((net.dualOfLpMult u).flowMaxMult n m - (net.dualOfLpMult u).flowMinMult n m) -
          ((net.dualOfLpMult u).flowMaxMult m n - (net.dualOfLpMult u).flowMinMult m n)) =
      (∑ m : N, net.susceptance n m *
        (u (.inr (.inl (.inl n))) - u (.inr (.inl (.inl m))))) -
      (∑ m : N, net.susceptance n m *
        (u (.inr (.inl (.inr n))) - u (.inr (.inl (.inr m))))) +
      (∑ m : N, net.susceptance n m *
        (u (.inr (.inr (.inl (.inl (m, n))))) - u (.inr (.inr (.inl (.inl (n, m))))))) +
      (∑ m : N, net.susceptance n m *
        (u (.inr (.inr (.inl (.inr (n, m))))) - u (.inr (.inr (.inl (.inr (m, n))))))) := by
    dsimp only [dualOfLpMult]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

private theorem isDualFeasible_dualOfLpMult {u : LpRow net → ℝ}
    (hu0 : 0 ≤ u) (hAu : net.lpMatrixᵀ *ᵥ u = lpObj) :
    net.IsDualFeasible (net.dualOfLpMult u) := by
  refine ⟨fun n i ↦ hu0 _, fun n m ↦ hu0 _, fun n m ↦ hu0 _, fun n ↦ hu0 _, fun n ↦ hu0 _,
    ?_, ?_, net.stat_angle_of_lpTranspose hAu⟩
  · intro n
    have h := congrFun hAu (.inl n)
    simp only [Matrix.mulVec, dotProduct] at h
    rw [net.sum_lpRow] at h
    simp only [lpMatrix, lpObj, Matrix.transpose_apply, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero] at h
    have hite : ∀ m : N,
        (∑ i : net.Piece m, (if m = n then (-1 : ℝ) else 0) * u (.inl ⟨m, i⟩)) =
        if m = n then -(∑ i : net.Piece m, u (.inl ⟨m, i⟩)) else 0 := by
      intro m; split_ifs
      · simp [Finset.sum_neg_distrib]
      · simp
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    dsimp only [dualOfLpMult]; linarith
  · intro n
    have h := congrFun hAu (.inr (.inl n))
    simp only [Matrix.mulVec, dotProduct] at h
    rw [net.sum_lpRow] at h
    simp only [lpMatrix, lpObj, Matrix.transpose_apply, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
      ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    have hite' : (∑ m : N, ∑ i : net.Piece m,
        if m = n then net.slope m i * u (.inl ⟨m, i⟩) else 0) =
        ∑ i : net.Piece n, u (.inl ⟨n, i⟩) * net.slope n i := by
      have hstep : ∀ m : N,
          (∑ i : net.Piece m, if m = n then net.slope m i * u (.inl ⟨m, i⟩) else 0) =
          if m = n then ∑ i : net.Piece m, u (.inl ⟨m, i⟩) * net.slope m i else 0 := by
        intro m; split_ifs
        · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        · simp
      simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [hite'] at h
    dsimp only [dualOfLpMult]; linarith

/-- **Unconditional DC OPF strong duality (existence of optimal LMPs)**: every optimal DC OPF
schedule `s` admits a dual feasible price/multiplier vector `d` (giving Locational Marginal Prices
`d.lmp n`) satisfying `IsKKT s d` and `dualObj d = s.totalCost`. -/
theorem exists_isKKT_of_isOptimal {s : DcOpfSchedule N} (hopt : net.IsOptimal s) :
    ∃ d : DcOpfDual N net, net.IsKKT s d ∧ net.dualObj d = s.totalCost := by
  have hne : ∃ z : LpVar N → ℝ, net.lpMatrix *ᵥ z ≤ net.lpRhs := by
    refine ⟨toLpVec s, (net.lpMatrix_mulVec_le_iff (toLpVec s)).mpr ?_⟩
    simpa [toLpVec, ofLpVec] using hopt.1
  have hval : ∀ z : LpVar N → ℝ, net.lpMatrix *ᵥ z ≤ net.lpRhs →
      (lpObj : LpVar N → ℝ) ⬝ᵥ z ≤ -s.totalCost := by
    intro z hz
    have hopt_le := hopt.2 (ofLpVec z) ((net.lpMatrix_mulVec_le_iff z).mp hz)
    have hcz : (lpObj : LpVar N → ℝ) ⬝ᵥ z = -(ofLpVec z).totalCost := by
      simp only [dotProduct]; rw [sum_lpVar]; simp [lpObj, ofLpVec, DcOpfSchedule.totalCost]
    linarith
  obtain ⟨u, hu0, hAu, hub⟩ := (net.lpMatrix.farkas_affine hne lpObj (-s.totalCost)).mp hval
  let d := net.dualOfLpMult u
  have hd_feas : net.IsDualFeasible d := net.isDualFeasible_dualOfLpMult hu0 hAu
  have hdual_ge : s.totalCost ≤ net.dualObj d := by
    simp only [dotProduct] at hub
    rw [net.sum_lpRow] at hub
    simp only [lpRhs, Sum.elim_inl, Sum.elim_inr, mul_zero, add_zero, mul_neg] at hub
    have hd_rew : -net.dualObj d =
        (∑ n : N, ∑ i : net.Piece n, -(u (.inl ⟨n, i⟩) * net.intercept n i)) +
        ((∑ n : N, -(u (.inr (.inl (.inl n))) * net.demand n)) +
          ∑ n : N, u (.inr (.inl (.inr n))) * net.demand n) +
        ((∑ n : N, ∑ m : N, u (.inr (.inr (.inl (.inl (n, m))))) * net.flowLimit n m) +
          ∑ n : N, ∑ m : N, u (.inr (.inr (.inl (.inr (n, m))))) * net.flowLimit n m) +
        ((∑ n : N, -(u (.inr (.inr (.inr (.inl (.inl n))))) * net.genMin n)) +
          ∑ n : N, u (.inr (.inr (.inr (.inl (.inr n))))) * net.genMax n) := by
      simp only [dualObj, d, dualOfLpMult, sub_mul, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    linarith
  have heq : s.totalCost = net.dualObj d :=
    le_antisymm hdual_ge (net.weak_duality hopt.1 hd_feas)
  exact ⟨d, net.isKKT_of_dualObj_eq hopt.1 hd_feas heq, heq.symm⟩

/-- **Competitive market-clearing optimality (individual generator profit maximization)**: at any
KKT primal–dual DC OPF solution `(s, d)`, each generator `n` minimizes
`epigraphCost n p - d.lmp n * p` over its feasible capacity interval `[genMin n, genMax n]`. -/
theorem generator_surplus_max_of_isKKT {s : DcOpfSchedule N} {d : DcOpfDual N net}
    (hkkt : net.IsKKT s d) (n : N) {p : ℝ}
    (hpMin : net.genMin n ≤ p) (hpMax : p ≤ net.genMax n) :
    net.epigraphCost n (s.gen n) - d.lmp n * s.gen n ≤ net.epigraphCost n p - d.lmp n * p := by
  have hcost_eq : s.cost n = net.epigraphCost n (s.gen n) :=
    net.isOptimal_cost_eq_epigraph (net.isOptimal_of_isKKT hkkt) n
  have hcs_epi : s.cost n =
      ∑ i : net.Piece n, d.epiMult n i * (net.slope n i * s.gen n + net.intercept n i) := by
    have hsum := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ hkkt.cs_epigraph n i
    have hrew : ∑ i : net.Piece n,
        d.epiMult n i * (s.cost n - (net.slope n i * s.gen n + net.intercept n i)) =
        (∑ i : net.Piece n, d.epiMult n i) * s.cost n -
          ∑ i : net.Piece n, d.epiMult n i * (net.slope n i * s.gen n + net.intercept n i) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hkkt.dual.stat_cost n, one_mul] at hrew
    linarith
  have hepi_p : ∑ i : net.Piece n, d.epiMult n i * (net.slope n i * p + net.intercept n i) ≤
      net.epigraphCost n p := by
    calc ∑ i : net.Piece n, d.epiMult n i * (net.slope n i * p + net.intercept n i)
        ≤ ∑ i : net.Piece n, d.epiMult n i * net.epigraphCost n p :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (net.piece_le_epigraphCost n i p)
              (hkkt.dual.epiMult_nonneg n i)
      _ = (∑ i : net.Piece n, d.epiMult n i) * net.epigraphCost n p := (Finset.sum_mul _ _ _).symm
      _ = net.epigraphCost n p := by rw [hkkt.dual.stat_cost n, one_mul]
  have hdiff :
      (∑ i : net.Piece n, d.epiMult n i * (net.slope n i * p + net.intercept n i)) -
        (∑ i : net.Piece n, d.epiMult n i * (net.slope n i * s.gen n + net.intercept n i)) =
      (∑ i : net.Piece n, d.epiMult n i * net.slope n i) * (p - s.gen n) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hstat := hkkt.dual.stat_gen n
  have hcs_lo := hkkt.cs_genLower n
  have hcs_hi := hkkt.cs_genUpper n
  have hlo_nn : 0 ≤ d.genMinMult n * (p - net.genMin n) :=
    mul_nonneg (hkkt.dual.genMinMult_nonneg n) (sub_nonneg.mpr hpMin)
  have hhi_nn : 0 ≤ d.genMaxMult n * (net.genMax n - p) :=
    mul_nonneg (hkkt.dual.genMaxMult_nonneg n) (sub_nonneg.mpr hpMax)
  have hlinear :
      ((∑ i : net.Piece n, d.epiMult n i * net.slope n i) - d.lmp n) * (p - s.gen n) =
        d.genMinMult n * (p - net.genMin n) - d.genMinMult n * (s.gen n - net.genMin n) +
        d.genMaxMult n * (net.genMax n - p) - d.genMaxMult n * (net.genMax n - s.gen n) := by
    have hsub : (∑ i : net.Piece n, d.epiMult n i * net.slope n i) - d.lmp n =
        d.genMinMult n - d.genMaxMult n := by linarith
    rw [hsub]
    ring
  linarith

/-- **Market-bidding REP profit maximization**: at cleared nodal LMP `d.lmp n`, a market-bidding
REP achieves operational profit at least as high as any other feasible day-ahead schedule
`p ∈ bidDomain pRES C.cap` (including any feasible fixed-consumption dispatch at the same LMP). -/
theorem rep_profit_max_of_isKKT {k : ℕ} {n : N} {C : ConcavePwlCurve k}
    {lamH pRES : ℝ} {j : Fin (k + 1)} (hrep : net.IsRepBus n C lamH pRES j)
    (hlam : 0 ≤ lamH) (hj : C.IsActiveExtPiece j pRES)
    {s : DcOpfSchedule N} {d : DcOpfDual N net} (hkkt : net.IsKKT s d)
    {p : ℝ} (hp : p ∈ bidDomain pRES C.cap) :
    operationalProfit C.eval lamH C.cap pRES (d.lmp n) p ≤
      operationalProfit C.eval lamH C.cap pRES (d.lmp n) (s.gen n) := by
  have hmin_eq := hrep.1
  have hmax_eq := hrep.2.1
  refine operationalProfit_le_of_optimal hp fun q hq ↦ ?_
  rw [← net.epigraphCost_rep_eq_opportunityCost hrep hlam hj (s.gen n),
    ← net.epigraphCost_rep_eq_opportunityCost hrep hlam hj q]
  rw [mem_bidDomain_iff] at hq
  exact net.generator_surplus_max_of_isKKT hkkt n
    (by rw [hmin_eq]; exact hq.1) (by rw [hmax_eq]; exact hq.2)

/-- **Nonnegative operational profit of a market-bidding REP**: under DC OPF market clearing with
LMPs `d.lmp`, a market-bidding REP is always guaranteed nonnegative operational profit (and at
least its baseline hydrogen revenue `r_h(pRES)`). -/
theorem rep_operationalProfit_nonneg_of_isKKT {k : ℕ} {n : N} {C : ConcavePwlCurve k}
    {lamH pRES : ℝ} {j : Fin (k + 1)} (hrep : net.IsRepBus n C lamH pRES j)
    (hlam : 0 ≤ lamH) (hRES : 0 ≤ pRES) (hj : C.IsActiveExtPiece j pRES)
    {s : DcOpfSchedule N} {d : DcOpfDual N net} (hkkt : net.IsKKT s d) :
    0 ≤ operationalProfit C.eval lamH C.cap pRES (d.lmp n) (s.gen n) := by
  have hmin_eq := hrep.1
  have hmax_eq := hrep.2.1
  refine operationalProfit_nonneg_of_optimal hlam hRES C.cap_nonneg
    (fun x hx ↦ C.eval_nonneg hx.1) fun q hq ↦ ?_
  rw [← net.epigraphCost_rep_eq_opportunityCost hrep hlam hj (s.gen n),
    ← net.epigraphCost_rep_eq_opportunityCost hrep hlam hj q]
  rw [mem_bidDomain_iff] at hq
  exact net.generator_surplus_max_of_isKKT hkkt n
    (by rw [hmin_eq]; exact hq.1) (by rw [hmax_eq]; exact hq.2)

end Duality

end DcOpfNetwork

end Papers.arxiv_2501_16844
