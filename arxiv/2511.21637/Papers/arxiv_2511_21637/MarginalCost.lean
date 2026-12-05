module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Arctic Auctions, Linear
   Fisher Markets, and Rational Convex Programs", arXiv:2511.21637,
   https://arxiv.org/abs/2511.21637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21637.ConvexProgram
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Fisher Market with Constant Marginal Costs (Section 6)

Formalizes Section 6 of Vazirani (arXiv:2511.21637):

* **Definition 6** (`def.cost`): `MarginalCostMarket`, `goodSold`, `sellerRevenue`, `sellerProfit`,
  and `IsMarginalCostSolution`.
* **Convex Program `(eq.cost)`** and KKT conditions `(1)`–`(8)`: `costConvexObjective`,
  `IsCostPrimalFeasible`, `IsCostPositiveUtilityPrimal`, and `IsCostKKT`.
* **Section 6.1 Greedy Algorithm** (`sec.cost-alg`): `greedyPrices`, `greedyReturn`,
  `greedyAllocation`.
* **Theorem 5** (`thm.cost`): `MarginalCostMarket.exists_optimal_solution` proves that the greedy
  solution satisfies `IsCostKKT`, globally maximizes `(eq.cost)`, forms a market solution
  (`IsMarginalCostSolution`), achieves maximum seller revenue over all optimal primals of
  `(eq.cost)` (and over all market solutions with `p_j ≥ d_j`), and yields zero seller profit.
* **Theorem 6** (`thm.cost-RCP`): `RatMarginalCostMarket` and `costConvexProgram_isRCP` prove
  that `(eq.cost)` is a Rational Convex Program with explicit linear/quadratic bit-size bounds.

## Main results

* `Papers.«arxiv-2511.21637».MarginalCostMarket` (Definition 6)
* `Papers.«arxiv-2511.21637».MarginalCostMarket.IsCostKKT`
* `Papers.«arxiv-2511.21637».MarginalCostMarket.exists_optimal_solution` (Theorem 5)
* `Papers.«arxiv-2511.21637».costConvexProgram_isRCP` (Theorem 6)
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.GameTheory.Market Finset

/-! ### Definition 6, Convex Program `(eq.cost)`, and KKT Conditions -/

section CostDefs

variable {B G : Type*}

/-- **Definition 6** (`def.cost`): A Linear Fisher market with constant marginal costs for
production, consisting of buyer budgets and linear utilities (`auction : ArcticAuction B G`)
together with strictly positive marginal production costs `cost j = d_j > 0` for each good `j`
and unbounded supply. -/
@[ext]
structure MarginalCostMarket (B G : Type*) where
  /-- Underlying buyer budgets `m_i ≥ 0` and linear utilities `u_{ij} ≥ 0`. -/
  auction : ArcticAuction B G
  /-- Constant marginal production cost `d_j > 0` per unit of good `j`. -/
  cost : G → ℝ
  /-- Marginal production costs are strictly positive. -/
  cost_pos : ∀ j : G, 0 < cost j

namespace MarginalCostMarket

theorem cost_nonneg (M : MarginalCostMarket B G) (j : G) : 0 ≤ M.cost j :=
  (M.cost_pos j).le

/-- Amount `y_j = ∑_{i ∈ B} x_{ij}` of good `j` sold under allocation `x`. -/
def goodSold [Fintype B] (x : B → G → ℝ) (j : G) : ℝ :=
  ∑ i : B, x i j

theorem goodSold_eq_sum [Fintype B] (x : B → G → ℝ) (j : G) :
    goodSold x j = ∑ i : B, x i j := by rfl

/-- Seller's production cost `c_j(y_j) = d_j * y_j` for good `j`. -/
def prodCost (M : MarginalCostMarket B G) (j : G) (y : ℝ) : ℝ :=
  M.cost j * y

theorem prodCost_eq (M : MarginalCostMarket B G) (j : G) (y : ℝ) :
    M.prodCost j y = M.cost j * y := by rfl

/-- Seller's revenue `∑_{i ∈ B} m_i - ∑_{i ∈ B} s_i` (Definition 6). -/
def sellerRevenue [Fintype B] (M : MarginalCostMarket B G) (s : B → ℝ) : ℝ :=
  (∑ i : B, M.auction.budget i) - ∑ i : B, s i

theorem sellerRevenue_eq [Fintype B] (M : MarginalCostMarket B G) (s : B → ℝ) :
    M.sellerRevenue s = (∑ i : B, M.auction.budget i) - ∑ i : B, s i := by rfl

/-- Seller's profit `∑_{i ∈ B} m_i - ∑_{i ∈ B} s_i - ∑_{j ∈ G} d_j * y_j` (Definition 6). -/
def sellerProfit [Fintype B] [Fintype G] (M : MarginalCostMarket B G)
    (x : B → G → ℝ) (s : B → ℝ) : ℝ :=
  M.sellerRevenue s - ∑ j : G, M.prodCost j (goodSold x j)

theorem sellerProfit_eq [Fintype B] [Fintype G] (M : MarginalCostMarket B G)
    (x : B → G → ℝ) (s : B → ℝ) :
    M.sellerProfit x s =
      (∑ i : B, M.auction.budget i) - (∑ i : B, s i) - ∑ j : G, M.cost j * goodSold x j := by rfl

/-- Market solution for a Linear Fisher market with constant marginal costs (Definition 6):
positive prices `p`, every buyer receives a utility-maximizing bundle `(x_i, s_i)`, and every
buyer's money is either spent on goods or returned (`∑_j p_j x_{ij} + s_i = m_i`). -/
structure IsMarginalCostSolution [Fintype B] [Fintype G] (M : MarginalCostMarket B G)
    (x : B → G → ℝ) (s : B → ℝ) (p : G → ℝ) : Prop where
  /-- Prices are strictly positive. -/
  price_pos : ∀ j : G, 0 < p j
  /-- Every buyer gets a utility-maximizing bundle at prices `p`. -/
  buyer_opt : ∀ i : B, M.auction.IsUtilityMaximizing p i (x i) (s i)
  /-- Every buyer's money is spent on goods or returned. -/
  money_clear : ∀ i : B, ArcticAuction.bundleWorth p (x i) (s i) = M.auction.budget i

/-- Objective of convex program `(eq.cost)`:
`∑_{i ∈ B} m_i * log(w_i(x_i) + s_i) - ∑_{i ∈ B} s_i - ∑_{j ∈ G} d_j * y_j`
where `y_j = ∑_{i ∈ B} x_{ij}`. -/
noncomputable def costConvexObjective [Fintype B] [Fintype G] (M : MarginalCostMarket B G)
    (x : B → G → ℝ) (s : B → ℝ) : ℝ :=
  (∑ i : B, M.auction.budget i * Real.log (M.auction.totalUtility x s i)) -
    (∑ i : B, s i) - ∑ j : G, M.cost j * goodSold x j

theorem costConvexObjective_eq [Fintype B] [Fintype G] (M : MarginalCostMarket B G)
    (x : B → G → ℝ) (s : B → ℝ) :
    M.costConvexObjective x s =
      (∑ i : B, M.auction.budget i * Real.log (M.auction.totalUtility x s i)) -
        (∑ i : B, s i) - ∑ j : G, M.cost j * goodSold x j := by rfl

/-- Primal feasibility for `(eq.cost)`: `x_{ij} ≥ 0` and `s_i ≥ 0` (with `y_j = ∑_i x_{ij}`
and `s = ∑_i s_i` eliminating the equality constraints). -/
@[expose] def IsCostPrimalFeasible (x : B → G → ℝ) (s : B → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ ∀ i, 0 ≤ s i

/-- Effective positive-utility domain of `(eq.cost)`: `x_{ij} ≥ 0`, `s_i ≥ 0`, and
`w_i(x_i) + s_i > 0` for every buyer `i`. -/
@[expose] def IsCostPositiveUtilityPrimal [Fintype G] (M : MarginalCostMarket B G)
    (x : B → G → ℝ) (s : B → ℝ) : Prop :=
  IsCostPrimalFeasible x s ∧ ∀ i : B, 0 < M.auction.totalUtility x s i

/-- **KKT conditions `(1)`–`(8)`** for convex program `(eq.cost)` (`main.tex:1300-1309`). -/
structure IsCostKKT [Fintype B] [Fintype G] (M : MarginalCostMarket B G)
    (x : B → G → ℝ) (s : B → ℝ) (p : G → ℝ) (lam : ℝ) : Prop where
  /-- Primal feasibility and strictly positive buyer utility `w_i(x_i) + s_i > 0`. -/
  primal : M.IsCostPositiveUtilityPrimal x s
  /-- KKT (1): `d_j - p_j ≥ 0`. -/
  price_le_cost : ∀ j : G, p j ≤ M.cost j
  /-- KKT (2): `y_j > 0 → d_j = p_j`. -/
  sold_price_eq_cost : ∀ j : G, 0 < goodSold x j → p j = M.cost j
  /-- KKT (3): `1 - λ ≥ 0`. -/
  lam_le_one : lam ≤ 1
  /-- KKT (4): `s > 0 → λ = 1`. -/
  sum_s_slackness : 0 < ∑ i : B, s i → lam = 1
  /-- KKT (5): `m_i u_{ij} ≤ p_j (w_i(x_i) + s_i)`. -/
  stationarity_x : ∀ i j, M.auction.budget i * M.auction.utility i j ≤
    p j * M.auction.totalUtility x s i
  /-- KKT (6): `x_{ij} > 0 → m_i u_{ij} = p_j (w_i(x_i) + s_i)`. -/
  slackness_x : ∀ i j, 0 < x i j →
    M.auction.budget i * M.auction.utility i j = p j * M.auction.totalUtility x s i
  /-- KKT (7): `λ ≥ m_i / (w_i(x_i) + s_i)`. -/
  stationarity_s : ∀ i : B, M.auction.budget i / M.auction.totalUtility x s i ≤ lam
  /-- KKT (8): `s_i > 0 → λ = m_i / (w_i(x_i) + s_i)`. -/
  slackness_s : ∀ i : B, 0 < s i → lam = M.auction.budget i / M.auction.totalUtility x s i

end MarginalCostMarket

end CostDefs

/-! ### Section 6.1 Greedy Algorithm, KKT Characterization, and Theorem 5 -/

section TheoremCost

variable {B G : Type*} [Fintype B] [Fintype G]

namespace MarginalCostMarket

/-- Buyer `i`'s optimal utility value under `(eq.cost)` at marginal costs `d`:
`max (α_i(d)) 1 * m_i`. -/
noncomputable def optBuyerUtility (M : MarginalCostMarket B G) (i : B) : ℝ :=
  max (M.auction.mbpb M.cost i) 1 * M.auction.budget i

/-- Upper bound on the convex objective `(eq.cost)` for EVERY positive-utility primal feasible
`(x, s)`, together with exact per-buyer characterization of global optimality. -/
theorem costConvexObjective_le_opt (M : MarginalCostMarket B G)
    (hm : ∀ i : B, 0 < M.auction.budget i) {x : B → G → ℝ} {s : B → ℝ}
    (hfeas : M.IsCostPositiveUtilityPrimal x s) :
    M.costConvexObjective x s ≤
      ∑ i : B, (M.auction.budget i * Real.log (M.optBuyerUtility i) - M.auction.budget i) := by
  have hdecomp : M.costConvexObjective x s =
      ∑ i : B, (M.auction.budget i * Real.log (M.auction.totalUtility x s i) -
        (s i + ∑ j : G, M.cost j * x i j)) := by
    rw [costConvexObjective_eq]
    have hcost_sum : ∑ j : G, M.cost j * goodSold x j =
        ∑ i : B, ∑ j : G, M.cost j * x i j := by
      simp_rw [goodSold_eq_sum, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hcost_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdecomp]
  refine Finset.sum_le_sum fun i _ => ?_
  set A : ℝ := max (M.auction.mbpb M.cost i) 1
  have hA_ge1 : 1 ≤ A := le_max_right _ _
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos hA_ge1
  set E : ℝ := s i + ∑ j : G, M.cost j * x i j
  have hU_le : M.auction.totalUtility x s i ≤ A * E := by
    rw [ArcticAuction.totalUtility_eq_sum]
    have hgoods : ∑ j : G, M.auction.utility i j * x i j ≤
        A * ∑ j : G, M.cost j * x i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hbpb : M.auction.utility i j / M.cost j ≤ A := by
        rw [← M.auction.bangPerBuck_eq]
        exact (M.auction.bangPerBuck_le_mbpb M.cost i j).trans (le_max_left _ _)
      have hmul : M.auction.utility i j ≤ A * M.cost j := (div_le_iff₀ (M.cost_pos j)).mp hbpb
      have h1 := mul_le_mul_of_nonneg_right hmul (hfeas.1.1 i j)
      linarith
    have hs_le : s i ≤ A * s i := by nlinarith [hfeas.1.2 i]
    dsimp only [E]
    linarith
  have hE_pos : 0 < E := by
    by_contra hle; push Not at hle
    have hAE : A * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA_pos.le hle
    linarith [hfeas.2 i]
  have hlog1 : Real.log (M.auction.totalUtility x s i) ≤ Real.log (A * E) :=
    Real.log_le_log (hfeas.2 i) hU_le
  have hlog2 : Real.log (E / M.auction.budget i) ≤ E / M.auction.budget i - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hE_pos (hm i))
  have hlog_split : Real.log (A * E) =
      Real.log (M.optBuyerUtility i) + Real.log (E / M.auction.budget i) := by
    have hopt_pos : 0 < M.optBuyerUtility i := mul_pos hA_pos (hm i)
    rw [← Real.log_mul hopt_pos.ne' (div_pos hE_pos (hm i)).ne']
    congr 1
    dsimp only [optBuyerUtility, A]
    field_simp [(hm i).ne']
  have hmul_log : M.auction.budget i * Real.log (E / M.auction.budget i) ≤
      E - M.auction.budget i := by
    have h1 := mul_le_mul_of_nonneg_left hlog2 (hm i).le
    have h2 : M.auction.budget i * (E / M.auction.budget i - 1) = E - M.auction.budget i := by
      field_simp [(hm i).ne']
    linarith
  nlinarith [hm i]

/-- Every global maximizer `(x, s)` of `(eq.cost)` must return all of buyer `i`'s budget
(`s i = m_i`) whenever `α_i(d) < 1`. -/
theorem ret_eq_budget_of_isMaxOn_of_mbpb_lt_one (M : MarginalCostMarket B G)
    (hm : ∀ i : B, 0 < M.auction.budget i) {x : B → G → ℝ} {s : B → ℝ}
    (hfeas : M.IsCostPositiveUtilityPrimal x s)
    (hopt : M.costConvexObjective x s =
      ∑ i : B, (M.auction.budget i * Real.log (M.optBuyerUtility i) - M.auction.budget i))
    {i : B} (hlt : M.auction.mbpb M.cost i < 1) :
    s i = M.auction.budget i := by
  have hdecomp : M.costConvexObjective x s =
      ∑ b : B, (M.auction.budget b * Real.log (M.auction.totalUtility x s b) -
        (s b + ∑ j : G, M.cost j * x b j)) := by
    rw [costConvexObjective_eq]
    have hcost_sum : ∑ j : G, M.cost j * goodSold x j =
        ∑ b : B, ∑ j : G, M.cost j * x b j := by
      simp_rw [goodSold_eq_sum, Finset.mul_sum]; exact Finset.sum_comm
    rw [hcost_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hterm_le : ∀ b : B,
      M.auction.budget b * Real.log (M.auction.totalUtility x s b) -
        (s b + ∑ j : G, M.cost j * x b j) ≤
      M.auction.budget b * Real.log (M.optBuyerUtility b) - M.auction.budget b := by
    intro b
    set A : ℝ := max (M.auction.mbpb M.cost b) 1
    have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
    set E : ℝ := s b + ∑ j : G, M.cost j * x b j
    have hU_le : M.auction.totalUtility x s b ≤ A * E := by
      rw [ArcticAuction.totalUtility_eq_sum]
      have hgoods : ∑ j : G, M.auction.utility b j * x b j ≤ A * ∑ j : G, M.cost j * x b j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hbpb : M.auction.utility b j / M.cost j ≤ A := by
          rw [← M.auction.bangPerBuck_eq]
          exact (M.auction.bangPerBuck_le_mbpb M.cost b j).trans (le_max_left _ _)
        have hmul := (div_le_iff₀ (M.cost_pos j)).mp hbpb
        linarith [mul_le_mul_of_nonneg_right hmul (hfeas.1.1 b j)]
      have hs_le : s b ≤ A * s b := by
        nlinarith [hfeas.1.2 b, le_max_right (M.auction.mbpb M.cost b) 1]
      dsimp only [E]; linarith
    have hE_pos : 0 < E := by
      by_contra hle; push Not at hle
      linarith [hfeas.2 b, mul_nonpos_of_nonneg_of_nonpos hA_pos.le hle]
    have hlog1 := Real.log_le_log (hfeas.2 b) hU_le
    have hlog2 := Real.log_le_sub_one_of_pos (div_pos hE_pos (hm b))
    have hlog_split : Real.log (A * E) =
        Real.log (M.optBuyerUtility b) + Real.log (E / M.auction.budget b) := by
      have hopt_pos : 0 < M.optBuyerUtility b := mul_pos hA_pos (hm b)
      rw [← Real.log_mul hopt_pos.ne' (div_pos hE_pos (hm b)).ne']
      congr 1; dsimp only [optBuyerUtility, A]; field_simp [(hm b).ne']
    have hmul_log : M.auction.budget b * Real.log (E / M.auction.budget b) ≤
        E - M.auction.budget b := by
      have h1 := mul_le_mul_of_nonneg_left hlog2 (hm b).le
      have h2 : M.auction.budget b * (E / M.auction.budget b - 1) = E - M.auction.budget b := by
        field_simp [(hm b).ne']
      linarith
    nlinarith [hm b]
  have hterm_eq : M.auction.budget i * Real.log (M.auction.totalUtility x s i) -
      (s i + ∑ j : G, M.cost j * x i j) =
      M.auction.budget i * Real.log (M.optBuyerUtility i) - M.auction.budget i := by
    by_contra hne
    have hlt_i : M.auction.budget i * Real.log (M.auction.totalUtility x s i) -
        (s i + ∑ j : G, M.cost j * x i j) <
        M.auction.budget i * Real.log (M.optBuyerUtility i) - M.auction.budget i :=
      lt_of_le_of_ne (hterm_le i) hne
    have hsum_lt := Finset.sum_lt_sum (fun b _ => hterm_le b) ⟨i, Finset.mem_univ i, hlt_i⟩
    linarith [hdecomp, hopt]
  set E : ℝ := s i + ∑ j : G, M.cost j * x i j
  have hopt_i : M.optBuyerUtility i = M.auction.budget i := by
    simp [optBuyerUtility, max_eq_right hlt.le]
  have hU_le_E : M.auction.totalUtility x s i ≤ E := by
    rw [ArcticAuction.totalUtility_eq_sum]
    have hgoods : ∑ j : G, M.auction.utility i j * x i j ≤ ∑ j : G, M.cost j * x i j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hbpb : M.auction.utility i j / M.cost j ≤ 1 := by
        rw [← M.auction.bangPerBuck_eq]
        exact (M.auction.bangPerBuck_le_mbpb M.cost i j).trans hlt.le
      have hmul := (div_le_iff₀ (M.cost_pos j)).mp hbpb
      nlinarith [hfeas.1.1 i j]
    dsimp only [E]; linarith
  have hE_pos : 0 < E := lt_of_lt_of_le (hfeas.2 i) hU_le_E
  have hE_eq : E = M.auction.budget i := by
    by_contra hne
    have hlog1 : Real.log (M.auction.totalUtility x s i) ≤ Real.log E :=
      Real.log_le_log (hfeas.2 i) hU_le_E
    have hlog2 : Real.log (E / M.auction.budget i) < E / M.auction.budget i - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hE_pos (hm i)) (by
        intro hdiv; exact hne ((div_eq_one_iff_eq (hm i).ne').mp hdiv))
    have hlog_split : Real.log E =
        Real.log (M.auction.budget i) + Real.log (E / M.auction.budget i) := by
      rw [← Real.log_mul (hm i).ne' (div_pos hE_pos (hm i)).ne',
        mul_div_cancel₀ _ (hm i).ne']
    have hmul_log : M.auction.budget i * Real.log (E / M.auction.budget i) <
        E - M.auction.budget i := by
      have h1 := mul_lt_mul_of_pos_left hlog2 (hm i)
      have h2 : M.auction.budget i * (E / M.auction.budget i - 1) = E - M.auction.budget i := by
        field_simp [(hm i).ne']
      linarith
    rw [hopt_i] at hterm_eq
    nlinarith [hm i]
  have hU_eq : M.auction.totalUtility x s i = E := by
    by_contra hne
    have hU_lt : M.auction.totalUtility x s i < E := lt_of_le_of_ne hU_le_E hne
    have hlog_lt : Real.log (M.auction.totalUtility x s i) < Real.log E :=
      Real.log_lt_log (hfeas.2 i) hU_lt
    rw [hopt_i, ← hE_eq] at hterm_eq
    nlinarith [hm i]
  have hsum_zero : ∑ j : G, M.cost j * x i j = 0 := by
    by_contra hne
    have hpos : 0 < ∑ j : G, M.cost j * x i j :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_nonneg (M.cost_nonneg j) (hfeas.1.1 i j))
        (Ne.symm hne)
    have hgoods_lt : ∑ j : G, M.auction.utility i j * x i j < ∑ j : G, M.cost j * x i j := by
      have hle : ∑ j : G, M.auction.utility i j * x i j ≤
          M.auction.mbpb M.cost i * ∑ j : G, M.cost j * x i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hbpb : M.auction.utility i j / M.cost j ≤ M.auction.mbpb M.cost i := by
          rw [← M.auction.bangPerBuck_eq]; exact M.auction.bangPerBuck_le_mbpb M.cost i j
        have hmul := (div_le_iff₀ (M.cost_pos j)).mp hbpb
        linarith [mul_le_mul_of_nonneg_right hmul (hfeas.1.1 i j)]
      nlinarith
    rw [ArcticAuction.totalUtility_eq_sum] at hU_eq
    dsimp only [E] at hU_eq
    linarith
  dsimp only [E] at hE_eq
  linarith

/-- **Section 6.1 Greedy Algorithm** (`sec.cost-alg`): prices are set to marginal costs
`p_j = d_j`; buyers with `α_i(d) < 1` get full return `s_i = m_i`; buyers with `α_i(d) ≥ 1`
spend `m_i` on an arbitrary mbpb good `j*(i)` (`s_i = 0`, `x_{i, j*(i)} = m_i / d_{j*(i)}`). -/
def greedyPrices (M : MarginalCostMarket B G) : G → ℝ := M.cost

/-- Greedy returned money `s_i`: `m_i` if `α_i(d) < 1`, else `0`. -/
noncomputable def greedyReturn (M : MarginalCostMarket B G) : B → ℝ :=
  fun i => @ite _ (M.auction.mbpb M.cost i < 1) (Classical.propDecidable _) (M.auction.budget i) 0

/-- Greedy allocation `x_{ij}`: for buyers with `α_i(d) ≥ 1`, allocate `m_i / d_{j*(i)}` to a
chosen mbpb good `j*(i)`; for buyers with `α_i(d) < 1`, allocate `0`. -/
noncomputable def greedyAllocation [Nonempty G] (M : MarginalCostMarket B G) : B → G → ℝ :=
  fun i j =>
    @ite _ (M.auction.mbpb M.cost i < 1) (Classical.propDecidable _) 0
      (@ite _ (j = Classical.choose (M.auction.exists_mbpb_good M.cost i))
        (Classical.propDecidable _) (M.auction.budget i / M.cost j) 0)

/-- **Theorem 5** (`thm.cost`): For every Linear Fisher market with constant marginal costs
(`m_i > 0`, `d_j > 0`, nonempty `G`), the Section 6.1 greedy solution `(x*, s*, p* = d, λ = 1)`:
1. satisfies all 8 KKT conditions `IsCostKKT` of convex program `(eq.cost)`,
2. globally maximizes `(eq.cost)` over all positive-utility primal feasible `(x, s)`,
3. forms a market solution `IsMarginalCostSolution`,
4. maximizes seller revenue among all global maximizers of `(eq.cost)` AND among all market
   solutions with prices `p_j ≥ d_j`, and
5. achieves zero seller profit (`M.sellerProfit x* s* = 0`). -/
theorem exists_optimal_solution [Nonempty G] (M : MarginalCostMarket B G)
    (hm : ∀ i : B, 0 < M.auction.budget i) :
    let x := M.greedyAllocation
    let s := M.greedyReturn
    let p := M.greedyPrices
    M.IsCostKKT x s p 1 ∧
    (∀ x' s', M.IsCostPositiveUtilityPrimal x' s' →
      M.costConvexObjective x' s' ≤ M.costConvexObjective x s) ∧
    M.IsMarginalCostSolution x s p ∧
    (∀ x' s', M.IsCostPositiveUtilityPrimal x' s' →
      (∀ x'' s'', M.IsCostPositiveUtilityPrimal x'' s'' →
        M.costConvexObjective x'' s'' ≤ M.costConvexObjective x' s') →
      M.sellerRevenue s' ≤ M.sellerRevenue s) ∧
    (∀ x' s' p', M.IsMarginalCostSolution x' s' p' → (∀ j : G, M.cost j ≤ p' j) →
      M.sellerRevenue s' ≤ M.sellerRevenue s) ∧
    M.sellerProfit x s = 0 := by
  classical
  intro x s p
  let jStar : B → G := fun i => Classical.choose (M.auction.exists_mbpb_good M.cost i)
  have hjStar : ∀ i : B, M.auction.IsMbpbGood M.cost i (jStar i) := fun i =>
    Classical.choose_spec (M.auction.exists_mbpb_good M.cost i)
  have hx_nn : ∀ i j, 0 ≤ x i j := fun i j => by
    dsimp only [x, greedyAllocation]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hm i).le (M.cost_pos j).le
    · exact le_rfl
  have hs_nn : ∀ i, 0 ≤ s i := fun i => by
    dsimp only [s, greedyReturn]; split_ifs; exacts [(hm i).le, le_rfl]
  have hworth : ∀ i : B, ArcticAuction.bundleWorth p (x i) (s i) = M.auction.budget i := fun i => by
    rw [ArcticAuction.bundleWorth_eq_sum]
    dsimp only [x, s, p, greedyAllocation, greedyReturn, greedyPrices]
    by_cases hlt : M.auction.mbpb M.cost i < 1
    · simp [hlt]
    · simp only [hlt, ite_false, add_zero]
      have hterm : ∀ j : G, M.cost j *
          (if j = jStar i then M.auction.budget i / M.cost j else 0) =
          if j = jStar i then M.auction.budget i else 0 := fun j => by
        split_ifs with hj
        · exact mul_div_cancel₀ _ (M.cost_pos j).ne'
        · ring
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (jStar i))]
  have hU_eq : ∀ i : B, M.auction.totalUtility x s i = M.optBuyerUtility i := fun i => by
    rw [ArcticAuction.totalUtility_eq_sum, optBuyerUtility]
    dsimp only [x, s, greedyAllocation, greedyReturn]
    by_cases hlt : M.auction.mbpb M.cost i < 1
    · simp [hlt, max_eq_right hlt.le]
    · push Not at hlt
      simp only [not_lt.mpr hlt, ite_false, add_zero, max_eq_left hlt]
      have hterm : ∀ j : G, M.auction.utility i j *
          (if j = jStar i then M.auction.budget i / M.cost j else 0) =
          if j = jStar i then M.auction.mbpb M.cost i * M.auction.budget i else 0 := fun j => by
        split_ifs with hj
        · subst hj
          have hmbg := hjStar i
          rw [ArcticAuction.isMbpbGood_iff, M.auction.bangPerBuck_eq] at hmbg
          have hu : M.auction.utility i (jStar i) = M.auction.mbpb M.cost i * M.cost (jStar i) :=
            (div_eq_iff (M.cost_pos (jStar i)).ne').mp hmbg
          rw [hu]; field_simp [(M.cost_pos (jStar i)).ne']
        · ring
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (jStar i))]
  have hU_pos : ∀ i : B, 0 < M.auction.totalUtility x s i := fun i => by
    rw [hU_eq i, optBuyerUtility]
    exact mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (hm i)
  have hkkt : M.IsCostKKT x s p 1 := by
    refine ⟨⟨⟨hx_nn, hs_nn⟩, hU_pos⟩, fun _ => le_rfl, fun _ _ => rfl, le_rfl, fun _ => rfl,
      ?_, ?_, ?_, ?_⟩
    · intro i j
      rw [hU_eq i, optBuyerUtility]
      have hbpb : M.auction.utility i j / M.cost j ≤ max (M.auction.mbpb M.cost i) 1 := by
        rw [← M.auction.bangPerBuck_eq]
        exact (M.auction.bangPerBuck_le_mbpb M.cost i j).trans (le_max_left _ _)
      have hmul := (div_le_iff₀ (M.cost_pos j)).mp hbpb
      have h1 := mul_le_mul_of_nonneg_left hmul (hm i).le
      dsimp only [p, greedyPrices]; linarith
    · intro i j hxij
      dsimp only [x, greedyAllocation] at hxij
      have hge1 : 1 ≤ M.auction.mbpb M.cost i := by
        by_contra hlt; push Not at hlt; simp [hlt] at hxij
      have hj : j = jStar i := by
        by_contra hne
        dsimp only [jStar] at hne
        simp [not_lt.mpr hge1, hne] at hxij
      subst hj
      rw [hU_eq i, optBuyerUtility, max_eq_left hge1]
      have hmbg := hjStar i
      rw [ArcticAuction.isMbpbGood_iff, M.auction.bangPerBuck_eq] at hmbg
      have hu : M.auction.utility i (jStar i) = M.auction.mbpb M.cost i * M.cost (jStar i) :=
        (div_eq_iff (M.cost_pos (jStar i)).ne').mp hmbg
      dsimp only [p, greedyPrices]; rw [hu]; ring
    · intro i
      rw [div_le_one (hU_pos i), hU_eq i, optBuyerUtility]
      nlinarith [le_max_right (M.auction.mbpb M.cost i) 1, hm i]
    · intro i hsi
      dsimp only [s, greedyReturn] at hsi
      have hlt : M.auction.mbpb M.cost i < 1 := by
        by_contra hge; simp [hge] at hsi
      rw [hU_eq i, optBuyerUtility, max_eq_right hlt.le, one_mul, div_self (hm i).ne']
  have hobj_eq : M.costConvexObjective x s =
      ∑ i : B, (M.auction.budget i * Real.log (M.optBuyerUtility i) - M.auction.budget i) := by
    rw [costConvexObjective_eq]
    have hcost_sum : (∑ i : B, s i) + ∑ j : G, M.cost j * goodSold x j =
        ∑ i : B, M.auction.budget i := by
      have h1 : ∑ j : G, M.cost j * goodSold x j = ∑ i : B, ∑ j : G, M.cost j * x i j := by
        simp_rw [goodSold_eq_sum, Finset.mul_sum]; exact Finset.sum_comm
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        have hw := hworth i
        rw [ArcticAuction.bundleWorth_eq_sum] at hw
        dsimp only [p, greedyPrices] at hw
        linarith
    have hlog_sum : ∑ i : B, M.auction.budget i * Real.log (M.auction.totalUtility x s i) =
        ∑ i : B, M.auction.budget i * Real.log (M.optBuyerUtility i) :=
      Finset.sum_congr rfl fun i _ => by rw [hU_eq i]
    rw [hlog_sum, Finset.sum_sub_distrib]
    linarith
  have hmax : ∀ x' s', M.IsCostPositiveUtilityPrimal x' s' →
      M.costConvexObjective x' s' ≤ M.costConvexObjective x s := fun x' s' hf' =>
    (M.costConvexObjective_le_opt hm hf').trans hobj_eq.ge
  have hsol : M.IsMarginalCostSolution x s p := by
    refine ⟨M.cost_pos, fun i => ⟨⟨fun j => hx_nn i j, hs_nn i, (hworth i).le⟩, ?_⟩, hworth⟩
    intro y t ⟨hy_nn, ht_nn, hbud⟩
    rw [ArcticAuction.bundleWorth_eq_sum] at hbud
    rw [linearUtility_eq_sum, linearUtility_eq_sum, ← ArcticAuction.totalUtility_eq_sum,
      hU_eq i, optBuyerUtility]
    set A : ℝ := max (M.auction.mbpb M.cost i) 1
    have hgoods : ∑ j : G, M.auction.utility i j * y j ≤ A * ∑ j : G, M.cost j * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hbpb : M.auction.utility i j / M.cost j ≤ A := by
        rw [← M.auction.bangPerBuck_eq]
        exact (M.auction.bangPerBuck_le_mbpb M.cost i j).trans (le_max_left _ _)
      have hmul := (div_le_iff₀ (M.cost_pos j)).mp hbpb
      linarith [mul_le_mul_of_nonneg_right hmul (hy_nn j)]
    have ht_le : t ≤ A * t := by nlinarith [le_max_right (M.auction.mbpb M.cost i) 1]
    dsimp only [p, greedyPrices] at hbud
    nlinarith [le_max_right (M.auction.mbpb M.cost i) 1]
  have hrev_primal : ∀ x' s', M.IsCostPositiveUtilityPrimal x' s' →
      (∀ x'' s'', M.IsCostPositiveUtilityPrimal x'' s'' →
        M.costConvexObjective x'' s'' ≤ M.costConvexObjective x' s') →
      M.sellerRevenue s' ≤ M.sellerRevenue s := by
    intro x' s' hf' hopt'
    have hobj' : M.costConvexObjective x' s' =
        ∑ i : B, (M.auction.budget i * Real.log (M.optBuyerUtility i) - M.auction.budget i) :=
      le_antisymm (M.costConvexObjective_le_opt hm hf') (hobj_eq ▸ hopt' x s hkkt.primal)
    rw [sellerRevenue_eq, sellerRevenue_eq]
    suffices hsum : ∑ i : B, s i ≤ ∑ i : B, s' i by linarith
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [s, greedyReturn]
    split_ifs with hlt
    · exact (M.ret_eq_budget_of_isMaxOn_of_mbpb_lt_one hm hf' hobj' hlt).ge
    · exact hf'.1.2 i
  have hrev_market : ∀ x' s' p', M.IsMarginalCostSolution x' s' p' →
      (∀ j : G, M.cost j ≤ p' j) → M.sellerRevenue s' ≤ M.sellerRevenue s := by
    intro x' s' p' hsol' hp'
    rw [sellerRevenue_eq, sellerRevenue_eq]
    suffices hsum : ∑ i : B, s i ≤ ∑ i : B, s' i by linarith
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [s, greedyReturn]
    split_ifs with hlt
    · -- Buyer `i` has `α_i(p') ≤ α_i(d) < 1`, so any optimal bundle at `p'` has `s'_i = m_i`.
      have hopt_i := (hsol'.buyer_opt i).2 (fun _ => 0) (M.auction.budget i)
        ⟨fun _ => le_rfl, (hm i).le, by simp [ArcticAuction.bundleWorth_eq_sum]⟩
      have hmbpb_le : M.auction.mbpb p' i ≤ M.auction.mbpb M.cost i := by
        have hα_nn : 0 ≤ M.auction.mbpb M.cost i := by
          obtain ⟨j⟩ := ‹Nonempty G›
          exact (div_nonneg (M.auction.utility_nonneg i j) (M.cost_pos j).le).trans
            (by rw [← M.auction.bangPerBuck_eq]; exact M.auction.bangPerBuck_le_mbpb M.cost i j)
        apply M.auction.mbpb_le_of_forall p' i hα_nn
        intro j
        rw [M.auction.bangPerBuck_eq]
        calc M.auction.utility i j / p' j
            ≤ M.auction.utility i j / M.cost j :=
              div_le_div_of_nonneg_left (M.auction.utility_nonneg i j) (M.cost_pos j) (hp' j)
          _ ≤ M.auction.mbpb M.cost i := by
              rw [← M.auction.bangPerBuck_eq]; exact M.auction.bangPerBuck_le_mbpb M.cost i j
      have hmbpb_lt : M.auction.mbpb p' i < 1 := lt_of_le_of_lt hmbpb_le hlt
      have hgoods_le : ∑ j : G, M.auction.utility i j * x' i j ≤
          M.auction.mbpb p' i * ∑ j : G, p' j * x' i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hbpb : M.auction.utility i j / p' j ≤ M.auction.mbpb p' i := by
          rw [← M.auction.bangPerBuck_eq]; exact M.auction.bangPerBuck_le_mbpb p' i j
        have hmul := (div_le_iff₀ (hsol'.price_pos j)).mp hbpb
        linarith [mul_le_mul_of_nonneg_right hmul ((hsol'.buyer_opt i).1.1 j)]
      have hexp_nn : 0 ≤ ∑ j : G, p' j * x' i j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hsol'.price_pos j).le ((hsol'.buyer_opt i).1.1 j)
      have hmclear := hsol'.money_clear i
      rw [ArcticAuction.bundleWorth_eq_sum] at hmclear
      simp only [linearUtility_eq_sum, mul_zero, Finset.sum_const_zero, zero_add] at hopt_i
      nlinarith
    · exact (hsol'.buyer_opt i).1.2.1
  have hprofit : M.sellerProfit x s = 0 := by
    rw [sellerProfit_eq]
    have hcost_sum : ∑ j : G, M.cost j * goodSold x j = ∑ i : B, ∑ j : G, M.cost j * x i j := by
      simp_rw [goodSold_eq_sum, Finset.mul_sum]; exact Finset.sum_comm
    rw [hcost_sum]
    have hsum_eq : (∑ i : B, s i) + ∑ i : B, ∑ j : G, M.cost j * x i j =
        ∑ i : B, M.auction.budget i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        have hw := hworth i
        rw [ArcticAuction.bundleWorth_eq_sum] at hw
        dsimp only [p, greedyPrices] at hw
        linarith
    linarith
  exact ⟨hkkt, hmax, hsol, hrev_primal, hrev_market, hprofit⟩

end MarginalCostMarket

end TheoremCost

/-! ### Theorem 6 (`thm.cost-RCP`): Rational Convex Program for `(eq.cost)` -/

section TheoremCostRCP

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Rational-input instance of a Linear Fisher market with constant marginal costs. -/
structure RatMarginalCostMarket (B G : Type*) where
  /-- Underlying rational buyer budgets and utilities. -/
  auction : RatArcticAuction B G
  /-- Rational marginal production costs `d_j > 0`. -/
  cost : G → ℚ
  /-- Rational costs are strictly positive. -/
  cost_pos : ∀ j : G, 0 < cost j

/-- Embed a rational-input marginal-cost market into `ℝ`. -/
def RatMarginalCostMarket.toReal (M : RatMarginalCostMarket B G) : MarginalCostMarket B G where
  auction := M.auction.toArcticAuction
  cost := fun j => (M.cost j : ℝ)
  cost_pos := fun j => Rat.cast_pos.mpr (M.cost_pos j)

/-- Total binary input bit-size of a rational marginal-cost market. -/
def RatMarginalCostMarket.inputBitSize (M : RatMarginalCostMarket B G) : ℕ :=
  M.auction.inputBitSize + ∑ j : G, ratBitSize (M.cost j)

/-- Rational primal-dual solution `(x, s, p, λ)` for `(eq.cost)`. -/
structure CostRatSolution (B G : Type*) where
  /-- Rational allocation `x_{ij} ∈ ℚ`. -/
  x : B → G → ℚ
  /-- Rational returned money `s_i ∈ ℚ`. -/
  s : B → ℚ
  /-- Rational goods prices `p_j ∈ ℚ`. -/
  p : G → ℚ
  /-- Rational dual variable `λ ∈ ℚ`. -/
  lam : ℚ

/-- Total binary bit-size of a rational primal-dual solution for `(eq.cost)`. -/
def CostRatSolution.bitSize (sol : CostRatSolution B G) : ℕ :=
  (∑ i : B, ∑ j : G, ratBitSize (sol.x i j)) + (∑ i : B, ratBitSize (sol.s i)) +
    (∑ j : G, ratBitSize (sol.p j)) + ratBitSize sol.lam

/-- Rational bit-size bound for a quotient `q₁ / q₂` of rational numbers:
`ratBitSize (q₁ / q₂) ≤ ratBitSize q₁ + ratBitSize q₂`. -/
private theorem ratBitSize_qdiv_le (q₁ q₂ : ℚ) (hq₂ : q₂ ≠ 0) :
    ratBitSize (q₁ / q₂) ≤ ratBitSize q₁ + ratBitSize q₂ := by
  have hden_ne : (q₁.den : ℤ) * q₂.num ≠ 0 :=
    mul_ne_zero (Int.ofNat_ne_zero.mpr q₁.den_nz) (Rat.num_ne_zero.mpr hq₂)
  have hcast : q₁ / q₂ =
      ((q₁.num * (q₂.den : ℤ) : ℤ) : ℚ) / (((q₁.den : ℤ) * q₂.num : ℤ) : ℚ) := by
    have hq1 : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := (Rat.num_div_den q₁).symm
    have hq2 : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := (Rat.num_div_den q₂).symm
    conv_lhs => rw [hq1, hq2]
    have h1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have h2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    have h3 : (q₂.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq₂)
    push_cast; field_simp [h1, h2, h3]
  have hsz_mul : ∀ a b : ℕ, (a * b).size ≤ a.size + b.size := fun a b => by
    rw [Nat.size_le]
    calc a * b < 2 ^ a.size * 2 ^ b.size :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
      _ = 2 ^ (a.size + b.size) := (pow_add 2 _ _).symm
  rw [hcast]
  have hdiv := ratBitSize_div_le (q₁.num * (q₂.den : ℤ)) ((q₁.den : ℤ) * q₂.num) hden_ne
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hdiv
  have hs1 := hsz_mul q₁.num.natAbs q₂.den
  have hs2 := hsz_mul q₁.den q₂.num.natAbs
  rw [ratBitSize_eq q₁, ratBitSize_eq q₂]
  omega

/-- **Theorem 6** (`thm.cost-RCP`): Convex program `(eq.cost)` is a **Rational Convex Program**:
for every rational-input marginal-cost market with `m_i > 0`, `d_j > 0`, and nonempty `G`, there
exists an explicit rational primal-dual optimal KKT solution `(x, s, p, λ)` (computed by the
Section 6.1 greedy algorithm) whose binary bit-size is bounded polynomially in the input bit-size
(`≤ 4 * (M.inputBitSize + 1)²`). -/
theorem costConvexProgram_isRCP [Nonempty G] (M : RatMarginalCostMarket B G)
    (hm : ∀ i : B, 0 < M.auction.budget i) :
    ∃ sol : CostRatSolution B G,
      M.toReal.IsCostKKT (fun i j => (sol.x i j : ℝ)) (fun i => (sol.s i : ℝ))
        (fun j => (sol.p j : ℝ)) (sol.lam : ℝ) ∧
      (∀ x' s', M.toReal.IsCostPositiveUtilityPrimal x' s' →
        M.toReal.costConvexObjective x' s' ≤
          M.toReal.costConvexObjective (fun i j => (sol.x i j : ℝ)) (fun i => (sol.s i : ℝ))) ∧
      M.toReal.IsMarginalCostSolution (fun i j => (sol.x i j : ℝ)) (fun i => (sol.s i : ℝ))
        (fun j => (sol.p j : ℝ)) ∧
      M.toReal.sellerProfit (fun i j => (sol.x i j : ℝ)) (fun i => (sol.s i : ℝ)) = 0 ∧
      sol.bitSize ≤ 4 * (M.inputBitSize + 1) ^ 2 := by
  classical
  let jStar : B → G := fun i =>
    Classical.choose (M.toReal.auction.exists_mbpb_good M.toReal.cost i)
  let sol : CostRatSolution B G :=
    { x := fun i j =>
        if M.toReal.auction.mbpb M.toReal.cost i < 1 then 0
        else if j = jStar i then M.auction.budget i / M.cost j else 0
      s := fun i =>
        if M.toReal.auction.mbpb M.toReal.cost i < 1 then M.auction.budget i else 0
      p := M.cost
      lam := 1 }
  have hx_eq : (fun i j => (sol.x i j : ℝ)) = M.toReal.greedyAllocation := by
    ext i j
    dsimp only [sol, MarginalCostMarket.greedyAllocation, jStar, RatMarginalCostMarket.toReal]
    by_cases hlt : M.auction.toArcticAuction.mbpb (fun k => (M.cost k : ℝ)) i < 1
    · simp [hlt]
    · by_cases hj : j = Classical.choose
          (M.auction.toArcticAuction.exists_mbpb_good (fun k => (M.cost k : ℝ)) i)
      · simp [hlt, hj]
      · simp [hlt, hj]
  have hs_eq : (fun i => (sol.s i : ℝ)) = M.toReal.greedyReturn := by
    ext i
    dsimp only [sol, MarginalCostMarket.greedyReturn, RatMarginalCostMarket.toReal]
    by_cases hlt : M.auction.toArcticAuction.mbpb (fun k => (M.cost k : ℝ)) i < 1 <;> simp [hlt]
  have hp_eq : (fun j => (sol.p j : ℝ)) = M.toReal.greedyPrices := rfl
  have hlam_eq : (sol.lam : ℝ) = 1 := by simp [sol]
  have hm_real : ∀ i : B, 0 < M.toReal.auction.budget i := fun i => by
    dsimp only [RatMarginalCostMarket.toReal]
    rw [RatArcticAuction.toArcticAuction_budget]
    exact Rat.cast_pos.mpr (hm i)
  obtain ⟨hkkt, hmax, hsol, _, _, hprofit⟩ := M.toReal.exists_optimal_solution hm_real
  refine ⟨sol, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hx_eq, hs_eq, hp_eq, hlam_eq] using hkkt
  · simpa only [hx_eq, hs_eq] using hmax
  · simpa only [hx_eq, hs_eq, hp_eq] using hsol
  · simpa only [hx_eq, hs_eq] using hprofit
  · -- Polynomial (in fact linear-times-card, hence quadratic) bit-size bound!
    have hzero : ratBitSize 0 = 1 := by rw [ratBitSize_eq]; decide
    have hq_ge1 : ∀ q : ℚ, 1 ≤ ratBitSize q := fun q => by
      rw [ratBitSize_eq]
      have hden : 1 ≤ q.den.size := by
        have : 0 < q.den := q.den_pos
        exact Nat.pos_of_ne_zero fun h => by
          have := Nat.size_eq_zero.mp h; omega
      omega
    have hL_ge_BG : Fintype.card B * Fintype.card G ≤ M.inputBitSize := by
      have h1 : Fintype.card B * Fintype.card G ≤
          ∑ i : B, ∑ j : G, ratBitSize (M.auction.utility i j) := by
        calc Fintype.card B * Fintype.card G
            = ∑ _i : B, ∑ _j : G, 1 := by simp
          _ ≤ ∑ i : B, ∑ j : G, ratBitSize (M.auction.utility i j) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hq_ge1 _
      have h2 : ∑ i : B, ∑ j : G, ratBitSize (M.auction.utility i j) ≤ M.inputBitSize := by
        rw [RatMarginalCostMarket.inputBitSize, RatArcticAuction.inputBitSize_eq]
        omega
      exact h1.trans h2
    have hx_bound : ∑ i : B, ∑ j : G, ratBitSize (sol.x i j) ≤
        M.inputBitSize + M.inputBitSize + Fintype.card B * M.inputBitSize := by
      have hrow : ∀ i : B, ∑ j : G, ratBitSize (sol.x i j) ≤
          Fintype.card G + ratBitSize (M.auction.budget i) + ratBitSize (M.cost (jStar i)) := by
        intro i
        dsimp only [sol]
        by_cases hlt : M.toReal.auction.mbpb M.toReal.cost i < 1
        · simp only [hlt, ite_true, hzero, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          omega
        · simp only [hlt, ite_false]
          have hsplit : ∑ j : G, ratBitSize
                (if j = jStar i then M.auction.budget i / M.cost j else 0) =
              ratBitSize (M.auction.budget i / M.cost (jStar i)) +
                ∑ j ∈ Finset.univ.erase (jStar i), ratBitSize 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (jStar i))]
            simp only [ite_true]
            congr 1
            exact Finset.sum_congr rfl fun j hj => by
              simp [(Finset.mem_erase.mp hj).1]
          rw [hsplit]
          have hdiv := ratBitSize_qdiv_le (M.auction.budget i) (M.cost (jStar i))
            (M.cost_pos (jStar i)).ne'
          have herase : ∑ j ∈ Finset.univ.erase (jStar i), ratBitSize 0 ≤ Fintype.card G := by
            simp only [hzero, Finset.sum_const, smul_eq_mul, mul_one]
            exact Finset.card_le_univ _
          omega
      have hsum_row := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
      have hsum_bud : ∑ i : B, ratBitSize (M.auction.budget i) ≤ M.inputBitSize := by
        rw [RatMarginalCostMarket.inputBitSize, RatArcticAuction.inputBitSize_eq]; omega
      have hsum_cost : ∑ i : B, ratBitSize (M.cost (jStar i)) ≤
          Fintype.card B * M.inputBitSize := by
        calc ∑ i : B, ratBitSize (M.cost (jStar i))
            ≤ ∑ _i : B, ∑ j : G, ratBitSize (M.cost j) :=
              Finset.sum_le_sum fun i _ =>
                Finset.single_le_sum (f := fun j => ratBitSize (M.cost j))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ (jStar i))
          _ ≤ ∑ _i : B, M.inputBitSize := Finset.sum_le_sum fun _ _ => by
              dsimp only [RatMarginalCostMarket.inputBitSize]; omega
          _ = Fintype.card B * M.inputBitSize := by simp
      have hsum_G : ∑ _i : B, Fintype.card G = Fintype.card B * Fintype.card G := by simp
      simp only [Finset.sum_add_distrib, hsum_G] at hsum_row
      omega
    have hs_bound : ∑ i : B, ratBitSize (sol.s i) ≤ M.inputBitSize := by
      have h1 : ∑ i : B, ratBitSize (sol.s i) ≤ ∑ i : B, ratBitSize (M.auction.budget i) :=
        Finset.sum_le_sum fun i _ => by
          dsimp only [sol]; split_ifs
          · exact le_rfl
          · rw [hzero]; exact hq_ge1 _
      have h2 : ∑ i : B, ratBitSize (M.auction.budget i) ≤ M.inputBitSize := by
        rw [RatMarginalCostMarket.inputBitSize, RatArcticAuction.inputBitSize_eq]; omega
      exact h1.trans h2
    have hp_bound : ∑ j : G, ratBitSize (sol.p j) ≤ M.inputBitSize := by
      dsimp only [sol, RatMarginalCostMarket.inputBitSize]; omega
    have hB_le : Fintype.card B ≤ M.inputBitSize := by
      have h1 : Fintype.card B ≤ ∑ i : B, ratBitSize (M.auction.budget i) := by
        calc Fintype.card B = ∑ _i : B, 1 := by simp
          _ ≤ ∑ i : B, ratBitSize (M.auction.budget i) := Finset.sum_le_sum fun i _ => hq_ge1 _
      have h2 : ∑ i : B, ratBitSize (M.auction.budget i) ≤ M.inputBitSize := by
        rw [RatMarginalCostMarket.inputBitSize, RatArcticAuction.inputBitSize_eq]; omega
      exact h1.trans h2
    have hBM_le : Fintype.card B * M.inputBitSize ≤ M.inputBitSize ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ hB_le
    have hlam_sz : ratBitSize sol.lam = 2 := ratBitSize_one
    dsimp only [CostRatSolution.bitSize]
    nlinarith

end TheoremCostRCP

end Papers.arxiv_2511_21637
