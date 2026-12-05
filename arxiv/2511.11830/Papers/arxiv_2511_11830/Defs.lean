module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barış Ata, Wouter van Eekelen, Yuan Zhong,
   "A Computational Method for Solving the Stochastic Joint Replenishment Problem in High
   Dimensions", arXiv:2511.11830 (v2), https://arxiv.org/abs/2511.11830. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.ExitTimeVerification
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Core Model and HJB Definitions for High-Dimensional SJRP (`arXiv:2511.11830v2`)

Core mathematical objects for the stochastic joint replenishment problem (SJRP), concrete paper
test-problem instances, discrete-time MDP dynamics and Bellman operators, continuous-time impulse
control, the HJB quasi-variational inequality, and the reference jump-diffusion process from
`minor1.tex` (`arXiv:2511.11830v2`).

## Main declarations

* Cost structures & concrete cost/demand instances (§3, §6–7, App. D):
  `Papers.«arxiv-2511.11830».SJRPCosts`, `Papers.«arxiv-2511.11830».sjrpOrderCost`,
  `Papers.«arxiv-2511.11830».sjrpItemStateCost`, `Papers.«arxiv-2511.11830».sjrpStateCost`,
  `Papers.«arxiv-2511.11830».scaleCosts`, `Papers.«arxiv-2511.11830».sulemOneDimCosts`,
  `Papers.«arxiv-2511.11830».atkinsTwoDimBaseCosts`,
  `Papers.«arxiv-2511.11830».atkinsTwelveDimDemandRates`,
  `Papers.«arxiv-2511.11830».atkinsTwelveDimCosts`,
  `Papers.«arxiv-2511.11830».sjrpFiftyDimDemandRates`,
  `Papers.«arxiv-2511.11830».sjrpFiftyDimCosts`.
* Discrete-time SJRP & Bellman operators (§3, App. C.1):
  `Papers.«arxiv-2511.11830».intLatticeSet`, `Papers.«arxiv-2511.11830».nonnegIntOrderSet`,
  `Papers.«arxiv-2511.11830».discreteCumulativeDemand`,
  `Papers.«arxiv-2511.11830».discreteInventoryState`,
  `Papers.«arxiv-2511.11830».discreteDiscountedCost`,
  `Papers.«arxiv-2511.11830».discreteValueFunction`,
  `Papers.«arxiv-2511.11830».discreteBellmanActionCost`,
  `Papers.«arxiv-2511.11830».discreteBellmanZ`.
* Continuous-time impulse control, HJB QVI & stochastic identity (§3–4, App. A):
  `Papers.«arxiv-2511.11830».brownianCumulativeDemand`,
  `Papers.«arxiv-2511.11830».impulseControlledState`,
  `Papers.«arxiv-2511.11830».impulseDiscountedCost`,
  `Papers.«arxiv-2511.11830».impulseValueFunction`,
  `Papers.«arxiv-2511.11830».sjrpDiffusionOp`,
  `Papers.«arxiv-2511.11830».sjrpHJBOperatorTerm`,
  `Papers.«arxiv-2511.11830».nonnegOrderSet`,
  `Papers.«arxiv-2511.11830».sjrpHJBObstacleTerm`,
  `Papers.«arxiv-2511.11830».sjrpHJBEquation`,
  `Papers.«arxiv-2511.11830».sjrpRefStepPair`,
  `Papers.«arxiv-2511.11830».sjrpRefOrderSizes`,
  `Papers.«arxiv-2511.11830».sjrpRefPolicy`,
  `Papers.«arxiv-2511.11830».sjrpRefProcess`,
  `Papers.«arxiv-2511.11830».sjrpTargetFeasibleSet`,
  `Papers.«arxiv-2511.11830».sjrpItoRemainderA`,
  `Papers.«arxiv-2511.11830».sjrpItoRemainderB`.

## Source correspondence

* `minor1.tex` (`arXiv:2511.11830v2`): §3 (`eq:inv_cost`–
  `eq:impulsevaluefunction`), §4 (`eq:qvi`–`eq:keyidentityprop`), §6–7
  (`tab:atkins12item_description`–`tab:100dtest`), App. A (`eq:generalized_ito`, `eq:align_ito`,
  `lemma:derivation`), App. C.1 (`eq:bellman`, `eq:bellman_z`), App. D (`tab:lowtestbed`,
  `eq:discountedinventorycont`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset InnerProductSpace
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2511_11830

/-! ### Cost Parameters, Ordering Cost, and Inventory State Cost (§3) -/

section CostDefs

/-- Cost and discounting parameters for a $d$-item stochastic joint replenishment problem:
fixed setup cost `fixedCost`, item variable order costs `varCost`, unit holding costs `holdCost`,
unit backlog penalty costs `penaltyCost`, and discount factor/rate `discount`. -/
@[ext]
structure SJRPCosts (d : ℕ) where
  /-- Fixed ordering setup cost $c_0$. -/
  fixedCost : ℝ
  /-- Per-unit variable ordering costs $c = (c_1, \dots, c_d)$. -/
  varCost : EuclideanSpace ℝ (Fin d)
  /-- Per-unit holding costs $h = (h_1, \dots, h_d)$. -/
  holdCost : EuclideanSpace ℝ (Fin d)
  /-- Per-unit backlog penalty costs $p = (p_1, \dots, p_d)$. -/
  penaltyCost : EuclideanSpace ℝ (Fin d)
  /-- Discount factor $\gamma \in (0, 1)$ (discrete time) or rate $r > 0$ (continuous time). -/
  discount : ℝ

/-- Total ordering cost $c(y)$: `c₀ + ∑ i, c_i y_i` when `0 < ∑ i, y_i`, and `0` otherwise. -/
def sjrpOrderCost {d : ℕ} (C : SJRPCosts d) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < ∑ i : Fin d, y i then C.fixedCost + ∑ i : Fin d, C.varCost i * y i else 0

theorem sjrpOrderCost_def {d : ℕ} (C : SJRPCosts d) (y : EuclideanSpace ℝ (Fin d)) :
    sjrpOrderCost C y =
      if 0 < ∑ i : Fin d, y i then C.fixedCost + ∑ i : Fin d, C.varCost i * y i else 0  := by rfl

@[grind =]
theorem sjrpOrderCost_zero {d : ℕ} (C : SJRPCosts d) : sjrpOrderCost C 0 = 0 := by
  simp [sjrpOrderCost]

@[simp]
theorem sjrpOrderCost_of_sum_pos {d : ℕ} (C : SJRPCosts d) {y : EuclideanSpace ℝ (Fin d)}
    (hy : 0 < ∑ i : Fin d, y i) :
    sjrpOrderCost C y = C.fixedCost + ∑ i : Fin d, C.varCost i * y i :=
  ite_eq_left hy

@[simp]
theorem sjrpOrderCost_of_sum_nonpos {d : ℕ} (C : SJRPCosts d) {y : EuclideanSpace ℝ (Fin d)}
    (hy : ∑ i : Fin d, y i ≤ 0) :
    sjrpOrderCost C y = 0 :=
  ite_eq_right (not_lt.mpr hy)

/-- Single-item linear holding/backlog state cost (`eq:inv_cost`):
`h * x` if `0 ≤ x`, else `-p * x`. -/
def sjrpItemStateCost (h p x : ℝ) : ℝ :=
  if 0 ≤ x then h * x else -p * x

theorem sjrpItemStateCost_def (h p x : ℝ) :
    sjrpItemStateCost h p x = if 0 ≤ x then h * x else -p * x  := by rfl

@[grind =]
theorem sjrpItemStateCost_zero (h p : ℝ) : sjrpItemStateCost h p 0 = 0 := by
  simp [sjrpItemStateCost]

@[simp]
theorem sjrpItemStateCost_of_nonneg {h p x : ℝ} (hx : 0 ≤ x) :
    sjrpItemStateCost h p x = h * x :=
  ite_eq_left hx

@[simp]
theorem sjrpItemStateCost_of_neg {h p x : ℝ} (hx : x < 0) :
    sjrpItemStateCost h p x = -p * x :=
  ite_eq_right (not_le.mpr hx)

theorem sjrpItemStateCost_nonneg {h p x : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) :
    0 ≤ sjrpItemStateCost h p x := by
  by_cases hx : 0 ≤ x
  · simp [sjrpItemStateCost_of_nonneg hx, mul_nonneg hh hx]
  · have hxlt : x < 0 := not_le.mp hx
    rw [sjrpItemStateCost_of_neg hxlt]
    nlinarith

/-- Total inventory state cost $f(x) = \sum_{i=1}^d f_i(x_i)$. -/
def sjrpStateCost {d : ℕ} (C : SJRPCosts d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, sjrpItemStateCost (C.holdCost i) (C.penaltyCost i) (x i)

theorem sjrpStateCost_def {d : ℕ} (C : SJRPCosts d) (x : EuclideanSpace ℝ (Fin d)) :
    sjrpStateCost C x = ∑ i : Fin d, sjrpItemStateCost (C.holdCost i) (C.penaltyCost i) (x i) :=
  by rfl

@[simp, grind =]
theorem sjrpStateCost_zero {d : ℕ} (C : SJRPCosts d) : sjrpStateCost C 0 = 0 := by
  simp [sjrpStateCost]

theorem sjrpStateCost_nonneg {d : ℕ} (C : SJRPCosts d)
    (hh : ∀ i, 0 ≤ C.holdCost i) (hp : ∀ i, 0 ≤ C.penaltyCost i)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ sjrpStateCost C x :=
  Finset.sum_nonneg fun i _ ↦ sjrpItemStateCost_nonneg (hh i) (hp i)

/-- Positive cost scaling $\kappa \cdot C = (\kappa c_0, \kappa c, \kappa h, \kappa p)$ with the
same discount parameter `C.discount` (App. B.1). -/
def scaleCosts {d : ℕ} (κ : ℝ) (C : SJRPCosts d) : SJRPCosts d where
  fixedCost := κ * C.fixedCost
  varCost := κ • C.varCost
  holdCost := κ • C.holdCost
  penaltyCost := κ • C.penaltyCost
  discount := C.discount

@[simp, grind =]
theorem scaleCosts_fixedCost {d : ℕ} (κ : ℝ) (C : SJRPCosts d) :
    (scaleCosts κ C).fixedCost = κ * C.fixedCost  := by rfl

@[simp, grind =]
theorem scaleCosts_varCost {d : ℕ} (κ : ℝ) (C : SJRPCosts d) :
    (scaleCosts κ C).varCost = κ • C.varCost  := by rfl

@[simp, grind =]
theorem scaleCosts_holdCost {d : ℕ} (κ : ℝ) (C : SJRPCosts d) :
    (scaleCosts κ C).holdCost = κ • C.holdCost  := by rfl

@[simp, grind =]
theorem scaleCosts_penaltyCost {d : ℕ} (κ : ℝ) (C : SJRPCosts d) :
    (scaleCosts κ C).penaltyCost = κ • C.penaltyCost  := by rfl

@[simp, grind =]
theorem scaleCosts_discount {d : ℕ} (κ : ℝ) (C : SJRPCosts d) :
    (scaleCosts κ C).discount = C.discount  := by rfl

end CostDefs

/-! ### Concrete Non-Degenerate Paper Cost & Demand Instantiations (§6–7, App. D) -/

section ConcreteInstances

/-- One-dimensional Sulem validation parameters (`tab:lowtestbed`, App. D):
$r = 0.05$, $p = 2$, $h = 0.5$, $c = 1$, $c_0 = 1.5$. -/
def sulemOneDimCosts : SJRPCosts 1 where
  fixedCost := 1.5
  varCost := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  holdCost := WithLp.toLp 2 (fun _ ↦ (0.5 : ℝ))
  penaltyCost := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  discount := 0.05

theorem sulemOneDimCosts_def :
    sulemOneDimCosts =
      ⟨1.5, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), WithLp.toLp 2 (fun _ ↦ (0.5 : ℝ)),
        WithLp.toLp 2 (fun _ ↦ (2 : ℝ)), 0.05⟩  := by rfl

@[simp, grind =]
theorem sulemOneDimCosts_fixedCost : sulemOneDimCosts.fixedCost = 1.5  := by rfl

@[simp, grind =]
theorem sulemOneDimCosts_discount : sulemOneDimCosts.discount = 0.05  := by rfl

/-- Annual holding/backlog/variable/fixed cost parameters for the 2D base case
(`tab:atkins12item_description`, items 1 & 7 with $c_0 = 50$, $p = 50$, $h = 2$, $r = 0.05$). -/
def atkinsTwoDimBaseCosts : SJRPCosts 2 where
  fixedCost := 50
  varCost := WithLp.toLp 2 ![0.1, 0.4]
  holdCost := WithLp.toLp 2 ![2, 2]
  penaltyCost := WithLp.toLp 2 ![50, 50]
  discount := 0.05

theorem atkinsTwoDimBaseCosts_def :
    atkinsTwoDimBaseCosts =
      ⟨50, WithLp.toLp 2 ![0.1, 0.4], WithLp.toLp 2 ![2, 2],
        WithLp.toLp 2 ![50, 50], 0.05⟩  := by rfl

@[simp, grind =]
theorem atkinsTwoDimBaseCosts_fixedCost : atkinsTwoDimBaseCosts.fixedCost = 50  := by rfl

@[simp, grind =]
theorem atkinsTwoDimBaseCosts_discount : atkinsTwoDimBaseCosts.discount = 0.05  := by rfl

/-- Annual demand rates for the 12-item Atkins–Iyogun test problem
(`tab:atkins12item_description`). -/
def atkinsTwelveDimDemandRates : EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 ![40, 35, 40, 40, 40, 20, 20, 20, 28, 20, 20, 20]

theorem atkinsTwelveDimDemandRates_def :
    atkinsTwelveDimDemandRates =
      WithLp.toLp 2 ![40, 35, 40, 40, 40, 20, 20, 20, 28, 20, 20, 20]  := by rfl

/-- Cost parameters for the 12-item test problems (`tab:atkins12item_description`) with fixed cost
`c₀`, penalty `p`, holding cost `2`, and interest rate `r`. -/
def atkinsTwelveDimCosts (c₀ p r : ℝ) : SJRPCosts 12 where
  fixedCost := c₀
  varCost := WithLp.toLp 2 ![0.1, 0.1, 0.2, 0.2, 0.4, 0.2, 0.4, 0.4, 0.6, 0.6, 0.8, 0.8]
  holdCost := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  penaltyCost := WithLp.toLp 2 (fun _ ↦ p)
  discount := r

theorem atkinsTwelveDimCosts_def (c₀ p r : ℝ) :
    atkinsTwelveDimCosts c₀ p r =
      ⟨c₀, WithLp.toLp 2 ![0.1, 0.1, 0.2, 0.2, 0.4, 0.2, 0.4, 0.4, 0.6, 0.6, 0.8, 0.8],
        WithLp.toLp 2 (fun _ ↦ (2 : ℝ)), WithLp.toLp 2 (fun _ ↦ p), r⟩  := by rfl

@[simp, grind =]
theorem atkinsTwelveDimCosts_fixedCost (c₀ p r : ℝ) :
    (atkinsTwelveDimCosts c₀ p r).fixedCost = c₀  := by rfl

@[simp, grind =]
theorem atkinsTwelveDimCosts_discount (c₀ p r : ℝ) :
    (atkinsTwelveDimCosts c₀ p r).discount = r  := by rfl

/-- Annual demand rates for the 50-item three-group test problem (`tab:100dtest`):
items 1–15 have rate 50, items 16–30 have rate 25, and items 31–50 have rate 12.5. -/
def sjrpFiftyDimDemandRates : EuclideanSpace ℝ (Fin 50) :=
  WithLp.toLp 2 fun i : Fin 50 ↦
    if i.val < 15 then (50 : ℝ) else if i.val < 30 then 25 else 12.5

theorem sjrpFiftyDimDemandRates_def :
    sjrpFiftyDimDemandRates = WithLp.toLp 2 fun i : Fin 50 ↦
      if i.val < 15 then (50 : ℝ) else if i.val < 30 then 25 else 12.5  := by rfl

/-- Cost parameters for the 50-item three-group test problem (`tab:100dtest`). -/
def sjrpFiftyDimCosts (c₀ r : ℝ) : SJRPCosts 50 where
  fixedCost := c₀
  varCost := WithLp.toLp 2 fun i : Fin 50 ↦
    if i.val < 15 then (0.1 : ℝ) else if i.val < 30 then 0.2 else 0.4
  holdCost := WithLp.toLp 2 fun i : Fin 50 ↦
    if i.val < 15 then (1 : ℝ) else if i.val < 30 then 2 else 4
  penaltyCost := WithLp.toLp 2 fun i : Fin 50 ↦
    if i.val < 15 then (25 : ℝ) else if i.val < 30 then 50 else 100
  discount := r

theorem sjrpFiftyDimCosts_def (c₀ r : ℝ) :
    sjrpFiftyDimCosts c₀ r =
      ⟨c₀,
        WithLp.toLp 2 (fun i : Fin 50 ↦
          if i.val < 15 then (0.1 : ℝ) else if i.val < 30 then 0.2 else 0.4),
        WithLp.toLp 2 (fun i : Fin 50 ↦
          if i.val < 15 then (1 : ℝ) else if i.val < 30 then 2 else 4),
        WithLp.toLp 2 (fun i : Fin 50 ↦
          if i.val < 15 then (25 : ℝ) else if i.val < 30 then 50 else 100),
        r⟩  := by rfl

@[simp, grind =]
theorem sjrpFiftyDimCosts_fixedCost (c₀ r : ℝ) :
    (sjrpFiftyDimCosts c₀ r).fixedCost = c₀  := by rfl

@[simp, grind =]
theorem sjrpFiftyDimCosts_discount (c₀ r : ℝ) :
    (sjrpFiftyDimCosts c₀ r).discount = r  := by rfl

end ConcreteInstances

/-! ### Discrete-Time SJRP Dynamics & Bellman Operators (§3, App. C.1) -/

section DiscreteMDPDefs

/-- Integer lattice $\mathbb{Z}^d$ embedded in `EuclideanSpace ℝ (Fin d)` (App. C.1). -/
def intLatticeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, ∃ k : ℤ, x i = k}

@[grind =]
theorem mem_intLatticeSet {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ intLatticeSet d ↔ ∀ i : Fin d, ∃ k : ℤ, x i = k  := by rfl

/-- Nonnegative integer lattice $\mathbb{N}_0^d$ embedded in `EuclideanSpace ℝ (Fin d)`
(App. C.1). -/
def nonnegIntOrderSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, ∃ n : ℕ, y i = n}

@[grind =]
theorem mem_nonnegIntOrderSet {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ nonnegIntOrderSet d ↔ ∀ i : Fin d, ∃ n : ℕ, y i = n  := by rfl

/-- Cumulative demand $D(N) = \sum_{k=1}^N \xi(k)$ over periods $1, \dots, N$ (`eq:cumdemand`). -/
def discreteCumulativeDemand {d : ℕ} {Ω : Type*}
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.range n, ξ k ω

theorem discreteCumulativeDemand_def {d : ℕ} {Ω : Type*}
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    discreteCumulativeDemand ξ n ω = ∑ k ∈ Finset.range n, ξ k ω  := by rfl

@[simp, grind =]
theorem discreteCumulativeDemand_zero {d : ℕ} {Ω : Type*}
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    discreteCumulativeDemand ξ 0 ω = 0 := by
  simp [discreteCumulativeDemand]

theorem discreteCumulativeDemand_succ {d : ℕ} {Ω : Type*}
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    discreteCumulativeDemand ξ (n + 1) ω = discreteCumulativeDemand ξ n ω + ξ n ω := by
  simp [discreteCumulativeDemand, Finset.sum_range_succ]

/-- Discrete-time inventory evolution $X(N) = x + \sum_{k=0}^{N-1} (y_k - \xi_k)$
(`eq:inventorydynamics` and `eq:discrete_process`). -/
def discreteInventoryState {d : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d))
    (y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => x
  | n + 1, ω => discreteInventoryState x y ξ n ω + y n ω - ξ n ω

@[simp, grind =]
theorem discreteInventoryState_zero {d : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d))
    (y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    discreteInventoryState x y ξ 0 ω = x  := by rfl

theorem discreteInventoryState_succ {d : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d))
    (y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    discreteInventoryState x y ξ (n + 1) ω = discreteInventoryState x y ξ n ω + y n ω - ξ n ω :=
  by rfl

/-- Closed-form sum formula for discrete inventory state (`eq:discrete_process`):
$X(N) = x + \sum_{k=0}^{N-1} y(k) - D(N)$. -/
theorem discreteInventoryState_eq_sum {d : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d))
    (y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) :
    discreteInventoryState x y ξ N ω =
      x + (∑ k ∈ Finset.range N, y k ω) - discreteCumulativeDemand ξ N ω := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [discreteInventoryState_succ, ih, Finset.sum_range_succ, discreteCumulativeDemand_succ]
    abel

/-- Infinite-horizon expected total discounted discrete cost $J(x, u)$ (`eq:MDPobjective1`),
with discount factor `γ = C.discount`. -/
def discreteDiscountedCost {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (x : EuclideanSpace ℝ (Fin d))
    (y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ∑' n : ℕ, C.discount ^ n *
    (sjrpStateCost C (discreteInventoryState x y ξ (n + 1) ω) + sjrpOrderCost C (y n ω)) ∂P

theorem discreteDiscountedCost_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (x : EuclideanSpace ℝ (Fin d))
    (y ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    discreteDiscountedCost P C x y ξ = ∫ ω, ∑' n : ℕ, C.discount ^ n *
      (sjrpStateCost C (discreteInventoryState x y ξ (n + 1) ω) + sjrpOrderCost C (y n ω)) ∂P :=
  by rfl

/-- Optimal infinite-horizon discounted discrete-time value function
$J^*(x) = \inf_{u \in \mathcal{U}} J(x, u)$ (`eq:MDPvaluefunction`, §3). -/
def discreteValueFunction {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (x : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (U : Set (ℕ → Ω → EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf ((fun y : ℕ → Ω → EuclideanSpace ℝ (Fin d) ↦ discreteDiscountedCost P C x y ξ) '' U)

theorem discreteValueFunction_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (x : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (U : Set (ℕ → Ω → EuclideanSpace ℝ (Fin d))) :
    discreteValueFunction P C x ξ U =
      sInf ((fun y : ℕ → Ω → EuclideanSpace ℝ (Fin d) ↦ discreteDiscountedCost P C x y ξ) '' U) :=
  by rfl

/-- Bellman right-hand side `f(x') + c(y) + γ V(x')` averaged over next state `x' = x + y - ξ`
(`eq:bellman`, App. C.1). -/
def discreteBellmanActionCost {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, sjrpStateCost C (x + y - ξ ω) + sjrpOrderCost C y +
    C.discount * V (x + y - ξ ω) ∂P

theorem discreteBellmanActionCost_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    discreteBellmanActionCost P C ξ V x y =
      ∫ ω, sjrpStateCost C (x + y - ξ ω) + sjrpOrderCost C y +
        C.discount * V (x + y - ξ ω) ∂P  := by rfl

/-- Order-up-to Bellman objective equivalent to `eq:bellman` (`eq:bellman_z`, App. C.1):
$c(z - x) + \mathbb{E}[f(z - \xi) + \gamma V(z - \xi)]$. -/
def discreteBellmanZ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sjrpOrderCost C (z - x) + ∫ ω, sjrpStateCost C (z - ξ ω) + C.discount * V (z - ξ ω) ∂P

theorem discreteBellmanZ_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    discreteBellmanZ P C ξ V x z =
      sjrpOrderCost C (z - x) +
        ∫ ω, sjrpStateCost C (z - ξ ω) + C.discount * V (z - ξ ω) ∂P  := by rfl

end DiscreteMDPDefs

/-! ### Continuous-Time Impulse Control, HJB QVI, and Reference Process (§3–4, App. A) -/

section ContinuousAndReferenceDefs

/-- Continuous-time Gaussian cumulative demand $D(t) = \mu t + \sigma B(t)$
(`eq:browniandemand`). -/
def brownianCumulativeDemand {d d' : ℕ} {Ω : Type*}
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d')) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  t • μ + WithLp.toLp 2 (σ.mulVec (B t ω).ofLp)

theorem brownianCumulativeDemand_def {d d' : ℕ} {Ω : Type*}
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d')) (t : ℝ) (ω : Ω) :
    brownianCumulativeDemand μ σ B t ω = t • μ + WithLp.toLp 2 (σ.mulVec (B t ω).ofLp)  := by rfl

/-- Continuous-time controlled inventory state
$X^u(t) = x - \mu t - \sigma B(t) + \sum_{\tau_j \le t} y^{(j)}$ (`eq:continuous_process`). -/
def impulseControlledState {d d' : ℕ} {Ω : Type*}
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d')) (x : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  x - brownianCumulativeDemand μ σ B t ω + ∑' j : ℕ, if τ j ω ≤ t then y j ω else 0

theorem impulseControlledState_def {d d' : ℕ} {Ω : Type*}
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d')) (x : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) (ω : Ω) :
    impulseControlledState μ σ B x τ y t ω =
      x - brownianCumulativeDemand μ σ B t ω + ∑' j : ℕ, if τ j ω ≤ t then y j ω else 0  := by rfl

/-- Discounted expected cost $V(x, u)$ for an impulse control policy `(τ, y)`
(`eq:discountedinventorycont`). -/
def impulseDiscountedCost {d d' : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d')) (x : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, (∫ t in Ioi (0 : ℝ),
      Real.exp (-C.discount * t) *
        sjrpStateCost C (impulseControlledState μ σ B x τ y t ω)) +
    ∑' j : ℕ, Real.exp (-C.discount * τ j ω) * sjrpOrderCost C (y j ω) ∂P

theorem impulseDiscountedCost_def {d d' : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d')) (x : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    impulseDiscountedCost P C μ σ B x τ y =
      ∫ ω, (∫ t in Ioi (0 : ℝ),
          Real.exp (-C.discount * t) *
            sjrpStateCost C (impulseControlledState μ σ B x τ y t ω)) +
        ∑' j : ℕ, Real.exp (-C.discount * τ j ω) * sjrpOrderCost C (y j ω) ∂P  := by rfl

/-- Optimal impulse-control value function $V(x) = \inf_{u \in \mathcal{U}} V(x, u)$
(`eq:impulsevaluefunction`, §3). -/
def impulseValueFunction {d d' : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d'))
    (U : Set ((ℕ → Ω → ℝ) × (ℕ → Ω → EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun u : (ℕ → Ω → ℝ) × (ℕ → Ω → EuclideanSpace ℝ (Fin d)) ↦
    impulseDiscountedCost P C μ σ B x u.1 u.2) '' U)

theorem impulseValueFunction_def {d d' : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : SJRPCosts d) (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d'))
    (U : Set ((ℕ → Ω → ℝ) × (ℕ → Ω → EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) :
    impulseValueFunction P C μ σ B U x =
      sInf ((fun u : (ℕ → Ω → ℝ) × (ℕ → Ω → EuclideanSpace ℝ (Fin d)) ↦
        impulseDiscountedCost P C μ σ B x u.1 u.2) '' U)  := by rfl

/-- Infinitesimal diffusion operator
$\mathcal{L} V(x) = -\frac{1}{2} \mathrm{Tr}(\sigma \sigma^\top \mathrm{Hess}(V)(x))
+ \langle \mu, \nabla V(x) \rangle$ (`eq:qvi`). -/
def sjrpDiffusionOp {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 2 : ℝ) * Matrix.trace ((σ * σᵀ) * hessianMatrix V x) + ⟪μ, gradient V x⟫_ℝ

theorem sjrpDiffusionOp_def {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sjrpDiffusionOp μ σ V x =
      -(1 / 2 : ℝ) * Matrix.trace ((σ * σᵀ) * hessianMatrix V x) + ⟪μ, gradient V x⟫_ℝ  := by rfl

/-- No-action HJB term $(\mathcal{L} + r) V(x) - f(x)$ (`eq:qvi`). -/
def sjrpHJBOperatorTerm {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sjrpDiffusionOp μ σ V x + C.discount * V x - sjrpStateCost C x

theorem sjrpHJBOperatorTerm_def {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sjrpHJBOperatorTerm C μ σ V x =
      sjrpDiffusionOp μ σ V x + C.discount * V x - sjrpStateCost C x  := by rfl

/-- Nonnegative orthant `ℝ₊^d` of admissible order vectors in `EuclideanSpace ℝ (Fin d)`. -/
def nonnegOrderSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, 0 ≤ y i}

@[grind =]
theorem mem_nonnegOrderSet {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ nonnegOrderSet d ↔ ∀ i : Fin d, 0 ≤ y i  := by rfl

/-- Intervention HJB term $V(x) - \inf_{y \in \mathbb{R}_+^d} (V(x + y) + c(y))$ (`eq:qvi`). -/
def sjrpHJBObstacleTerm {d : ℕ} (C : SJRPCosts d)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  V x - sInf ((fun y ↦ V (x + y) + sjrpOrderCost C y) '' nonnegOrderSet d)

theorem sjrpHJBObstacleTerm_def {d : ℕ} (C : SJRPCosts d)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sjrpHJBObstacleTerm C V x =
      V x - sInf ((fun y ↦ V (x + y) + sjrpOrderCost C y) '' nonnegOrderSet d)  := by rfl

/-- Pointwise HJB quasi-variational inequality (`eq:qvi`):
$\max\{(\mathcal{L} + r)V(x) - f(x),\, V(x) - \inf_{y \ge 0}(V(x+y)+c(y))\} = 0$. -/
def sjrpHJBEquation {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  max (sjrpHJBOperatorTerm C μ σ V x) (sjrpHJBObstacleTerm C V x) = 0

@[simp, grind =]
theorem sjrpHJBEquation_iff {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sjrpHJBEquation C μ σ V x ↔
      max (sjrpHJBOperatorTerm C μ σ V x) (sjrpHJBObstacleTerm C V x) = 0  := by rfl

/-- Jointly recursive sequence `(X_j^-, Y_j)` for the reference policy `eq:uncontrolled_control`
at Poisson jump times `T_j`: `Y_j = max(Z_j - \tilde{X}(T_j-), ζ_j)` componentwise. -/
def sjrpRefStepPair {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (W : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℕ → ℝ) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 =>
    let xPre := x - T 0 • μ - W (T 0)
    let y0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ max (Z 0 i - xPre i) (ζ 0 i)
    (xPre, y0)
  | j + 1 =>
    let prev := sjrpRefStepPair x μ W T Z ζ j
    let xPre := prev.1 + prev.2 - (T (j + 1) - T j) • μ - (W (T (j + 1)) - W (T j))
    let yNext : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i ↦ max (Z (j + 1) i - xPre i) (ζ (j + 1) i)
    (xPre, yNext)

@[simp, grind =]
theorem sjrpRefStepPair_zero {d : ℕ} (x μ : EuclideanSpace ℝ (Fin d))
    (W : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℕ → ℝ) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d)) :
    sjrpRefStepPair x μ W T Z ζ 0 =
      let xPre := x - T 0 • μ - W (T 0)
      (xPre, WithLp.toLp 2 fun i ↦ max (Z 0 i - xPre i) (ζ 0 i))  := by rfl

theorem sjrpRefStepPair_succ {d : ℕ} (x μ : EuclideanSpace ℝ (Fin d))
    (W : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℕ → ℝ) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (j : ℕ) :
    sjrpRefStepPair x μ W T Z ζ (j + 1) =
      let prev := sjrpRefStepPair x μ W T Z ζ j
      let xPre := prev.1 + prev.2 - (T (j + 1) - T j) • μ - (W (T (j + 1)) - W (T j))
      (xPre, WithLp.toLp 2 fun i ↦ max (Z (j + 1) i - xPre i) (ζ (j + 1) i))  := by rfl

/-- Reference order vector $Y_j$ at jump $j$ (`eq:uncontrolled_control`). -/
def sjrpRefOrderSizes {d d' : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d')) (T : ℕ → Ω → ℝ)
    (Z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (j : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (sjrpRefStepPair x μ (fun t ↦ WithLp.toLp 2 (σ.mulVec (B t ω).ofLp))
    (fun k ↦ T k ω) (fun k ↦ Z k ω) (fun k ↦ ζ k ω) j).2

theorem sjrpRefOrderSizes_def {d d' : ℕ} {Ω : Type*} (x μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (B : ℝ → Ω → EuclideanSpace ℝ (Fin d'))
    (T : ℕ → Ω → ℝ) (Z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (j : ℕ) (ω : Ω) :
    sjrpRefOrderSizes x μ σ B T Z ζ j ω =
      (sjrpRefStepPair x μ (fun t ↦ WithLp.toLp 2 (σ.mulVec (B t ω).ofLp))
        (fun k ↦ T k ω) (fun k ↦ Z k ω) (fun k ↦ ζ k ω) j).2  := by rfl

/-- Reference cumulative control $U(t) = \sum_{j : T_j \le t} Y_j$ (`eq:uncontrolled_control`). -/
def sjrpRefPolicy {d d' : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d')) (T : ℕ → Ω → ℝ)
    (Z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑' j : ℕ, if T j ω ≤ t then sjrpRefOrderSizes x μ σ B T Z ζ j ω else 0

theorem sjrpRefPolicy_def {d d' : ℕ} {Ω : Type*} (x μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (B : ℝ → Ω → EuclideanSpace ℝ (Fin d'))
    (T : ℕ → Ω → ℝ) (Z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) (ω : Ω) :
    sjrpRefPolicy x μ σ B T Z ζ t ω =
      ∑' j : ℕ, if T j ω ≤ t then sjrpRefOrderSizes x μ σ B T Z ζ j ω else 0  := by rfl

/-- Reference jump-diffusion process $\tilde{X}(t) = x - \mu t - \sigma B(t) + U(t)$
(`eq:uncontrolled_reference`). -/
def sjrpRefProcess {d d' : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d')) (T : ℕ → Ω → ℝ)
    (Z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  x - brownianCumulativeDemand μ σ B t ω + sjrpRefPolicy x μ σ B T Z ζ t ω

theorem sjrpRefProcess_def {d d' : ℕ} {Ω : Type*} (x μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (B : ℝ → Ω → EuclideanSpace ℝ (Fin d'))
    (T : ℕ → Ω → ℝ) (Z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ) (ω : Ω) :
    sjrpRefProcess x μ σ B T Z ζ t ω =
      x - brownianCumulativeDemand μ σ B t ω + sjrpRefPolicy x μ σ B T Z ζ t ω  := by rfl

/-- Stochastic target feasible set $S$ in Eq. `eq:keyidentityprop` and Lemma `lemma:derivation`:
real numbers $v$ such that
$v - M_T \le e^{-r T} V(\tilde{X}(T)) + \int_0^T e^{-r t} f(\tilde{X}(t)) dt
+ \sum_{T_j \le T} c(Y_j) e^{-r T_j}$ holds $P$-a.s. -/
def sjrpTargetFeasibleSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (stochIntT termTerm holdTerm jumpCostTerm : Ω → ℝ) : Set ℝ :=
  {v : ℝ | ∀ᵐ ω ∂P, v - stochIntT ω ≤ termTerm ω + holdTerm ω + jumpCostTerm ω}

@[grind =]
theorem mem_sjrpTargetFeasibleSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {stochIntT termTerm holdTerm jumpCostTerm : Ω → ℝ} {v : ℝ} :
    v ∈ sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm ↔
      ∀ᵐ ω ∂P, v - stochIntT ω ≤ termTerm ω + holdTerm ω + jumpCostTerm ω  := by rfl

/-- Remainder term $A(\tilde{X}) = \int_0^T e^{-rt} [(\mathcal{L}+r)V - f](\tilde{X}(t-))\,dt$
(App. A). -/
def sjrpItoRemainderA {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Xleft : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) T, Real.exp (-C.discount * t) * sjrpHJBOperatorTerm C μ σ V (Xleft t)

theorem sjrpItoRemainderA_def {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Xleft : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    sjrpItoRemainderA C μ σ V Xleft T =
      ∫ t in Ioc (0 : ℝ) T, Real.exp (-C.discount * t) * sjrpHJBOperatorTerm C μ σ V (Xleft t) :=
  by rfl

/-- Remainder term
$B(\tilde{X}) = \sum_{j : T_j \le T} e^{-r T_j} [V(\tilde{X}(T_j-)) -
(V(\tilde{X}(T_j-)+Y_j) + c(Y_j))]$ (App. A). -/
def sjrpItoRemainderB {d : ℕ} (C : SJRPCosts d)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xleft Y : ℕ → EuclideanSpace ℝ (Fin d)) (Tarr : ℕ → ℝ) (T : ℝ) : ℝ :=
  ∑' j : ℕ, if Tarr j ≤ T then
    Real.exp (-C.discount * Tarr j) *
      (V (Xleft j) - (V (Xleft j + Y j) + sjrpOrderCost C (Y j)))
  else 0

theorem sjrpItoRemainderB_def {d : ℕ} (C : SJRPCosts d)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xleft Y : ℕ → EuclideanSpace ℝ (Fin d)) (Tarr : ℕ → ℝ) (T : ℝ) :
    sjrpItoRemainderB C V Xleft Y Tarr T =
      ∑' j : ℕ, if Tarr j ≤ T then
        Real.exp (-C.discount * Tarr j) *
          (V (Xleft j) - (V (Xleft j + Y j) + sjrpOrderCost C (Y j)))
      else 0  := by rfl

end ContinuousAndReferenceDefs

end Papers.arxiv_2511_11830

end
