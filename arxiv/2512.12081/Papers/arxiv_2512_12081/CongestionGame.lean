module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Semih Kara, Yasin Sonmez, Can Kizilkale, Alex Kurzhanskiy, Nuno C. Martins, and Murat Arcak,
"Congestion Reduction in EV Charger Placement Using Traffic Equilibrium Models",
arXiv:2512.12081 (v1), https://arxiv.org/abs/2512.12081. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Network.MultiCommodity
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# EV Charger Placement Congestion Game Model and Wardrop Equilibrium

This module formalizes the non-atomic congestion game model for electric vehicle (EV) routing and
charging station placement, establishing convexity of the extended Beckmann potential, first-order
equivalence between potential minimizers and Wardrop/Nash equilibria, existence of equilibria via
compactness, and a concrete three-vertex non-vacuity witness.

## Main declarations

- **Network links, agent categories, and charging/non-charging routes**:
  `Papers.arxiv_2512_12081.LinkId`, `Papers.arxiv_2512_12081.LinkDelay`,
  `Papers.arxiv_2512_12081.AgentCategory`, `Papers.arxiv_2512_12081.agentCategoryEquivFin3`,
  `Papers.arxiv_2512_12081.sum_agentCategory`, `Papers.arxiv_2512_12081.Route`,
  `Papers.arxiv_2512_12081.routeEquivSum`, `Papers.arxiv_2512_12081.Route.usesCharger`,
  `Papers.arxiv_2512_12081.Route.chargerNode`, `Papers.arxiv_2512_12081.Route.isAllowedFor`,
  `Papers.arxiv_2512_12081.feasibleRoutes`, `Papers.arxiv_2512_12081.Route.linkWeight`,
  `Papers.arxiv_2512_12081.Route.chargerWeight`.
- **Route flows, induced link/charger flows, costs, and Wardrop equilibrium**:
  `Papers.arxiv_2512_12081.RouteFlow`, `Papers.arxiv_2512_12081.linkFlowOfRoute`,
  `Papers.arxiv_2512_12081.chargerFlowOfRouteByCat`,
  `Papers.arxiv_2512_12081.chargerFlowOfRoute`, `Papers.arxiv_2512_12081.routeCost`,
  `Papers.arxiv_2512_12081.routeCost_F1`, `Papers.arxiv_2512_12081.routeCost_F2`,
  `Papers.arxiv_2512_12081.routeCost_F3`, `Papers.arxiv_2512_12081.routeCost_F3_nonCharging`,
  `Papers.arxiv_2512_12081.routeCost_F3_charging`,
  `Papers.arxiv_2512_12081.IsFeasibleRouteFlow`,
  `Papers.arxiv_2512_12081.isFeasibleRouteFlow_iff`,
  `Papers.arxiv_2512_12081.IsWardropEquilibrium`,
  `Papers.arxiv_2512_12081.isWardropEquilibrium_iff`,
  `Papers.arxiv_2512_12081.extendedPotential`, `Papers.arxiv_2512_12081.totalDelay`.
- **Potential convexity, equilibrium characterization, and existence**:
  `Papers.arxiv_2512_12081.convexOn_extendedPotential`,
  `Papers.arxiv_2512_12081.isWardropEquilibrium_of_isMinOn`,
  `Papers.arxiv_2512_12081.isMinOn_of_isWardropEquilibrium`,
  `Papers.arxiv_2512_12081.exists_wardropEquilibrium`.

## Source correspondence

Formalizes Section II and Section II-A of
`2025_version.tex` (`arXiv:2512.12081v1`):
- Road network, self-loop charging links, agent categories $F_1, F_2, F_3$, route sets $S_{(i,t)}$,
  and agent route cost functions $u^{(i,t)}$: `Papers.arxiv_2512_12081.AgentCategory`,
  `Papers.arxiv_2512_12081.Route`, `Papers.arxiv_2512_12081.feasibleRoutes`,
  `Papers.arxiv_2512_12081.routeCost`.
- Extended Beckmann potential `\eqref{eq:ExtendedPotential}` and route-space optimization problem
  `\eqref{eq:EPOPT}`: `Papers.arxiv_2512_12081.extendedPotential`,
  `Papers.arxiv_2512_12081.IsFeasibleRouteFlow`.
- Theorem 1: `Papers.arxiv_2512_12081.convexOn_extendedPotential`,
  `Papers.arxiv_2512_12081.isWardropEquilibrium_of_isMinOn`,
  `Papers.arxiv_2512_12081.isMinOn_of_isWardropEquilibrium`.
- Lemma 1 (existence of congestion-game equilibrium):
  `Papers.arxiv_2512_12081.exists_wardropEquilibrium`.

## Formalization Notes

Theorem 1 (`\label{prop:mainprop}`, lines 234–241) and Lemma 1 (lines 244–250) in
`arXiv:2512.12081v1` state only that link and charger delays are non-decreasing, without assuming
continuity on `[0, ∞)` (or left-continuity). A step-discontinuous monotone delay function can yield
a potential minimizer that is not a Wardrop equilibrium and an empty equilibrium set; see
`DiscontinuityErratum.lean` and `README.md#formalization-notes`. Continuity on `[0, ∞)` is
included here for `isWardropEquilibrium_of_isMinOn` and `exists_wardropEquilibrium`, while
`isMinOn_of_isWardropEquilibrium` requires only `MonotoneOn` on `[0, ∞)`.
-/

@[expose] public section

namespace Papers.arxiv_2512_12081

open Finset

/-! ### Road network links, agent categories, and routes -/

/-- Identifier of a directed road link in an arrow family `Q`, bundling tail, head, and arrow. -/
abbrev LinkId {V : Type*} (Q : V → V → Type*) := Σ u v, Q u v

/-- Link travel-time delay functions assigning a real-valued flow-delay curve `ℝ → ℝ` to each
directed link in `Q`. -/
abbrev LinkDelay {V : Type*} (Q : V → V → Type*) := TauCeti.Assignment Q (ℝ → ℝ)

/-- Charging-behavior categories of vehicle agents (`F1` non-charging, `F2` mandatory charging,
`F3` elastic charging). -/
inductive AgentCategory where
  | F1
  | F2
  | F3
  deriving DecidableEq, Repr

/-- Explicit equivalence between `AgentCategory` and `Fin 3`. -/
def agentCategoryEquivFin3 : AgentCategory ≃ Fin 3 where
  toFun | .F1 => 0 | .F2 => 1 | .F3 => 2
  invFun | ⟨0, _⟩ => .F1 | ⟨1, _⟩ => .F2 | ⟨2, _⟩ => .F3
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype AgentCategory := Fintype.ofEquiv (Fin 3) agentCategoryEquivFin3.symm

/-- Expanding a finite sum over `AgentCategory` into its three categories `F1`, `F2`, and `F3`. -/
theorem sum_agentCategory {M : Type*} [AddCommMonoid M] (g : AgentCategory → M) :
    ∑ t : AgentCategory, g t = g .F1 + g .F2 + g .F3 := by
  rw [← Equiv.sum_comp agentCategoryEquivFin3.symm]
  simp [Fin.sum_univ_three, agentCategoryEquivFin3, add_assoc]

/-- A route from origin `o` to destination `d` in road network `Q` with candidate charger nodes `S`:
either a non-charging simple path from `o` to `d`, or a charging route visiting station `v ∈ S`. -/
inductive Route {V : Type*} (Q : V → V → Type*) (S : Finset V) (o d : V) where
  | nonCharging (p : TauCeti.SimplePath Q o d) : Route Q S o d
  | charging (v : ↥S) (p₁ : TauCeti.SimplePath Q o v.1) (p₂ : TauCeti.SimplePath Q v.1 d) :
      Route Q S o d

section RouteDefs

variable {V : Type*} {Q : V → V → Type*} {S : Finset V} {o d : V}

/-- Equivalence decomposing `Route Q S o d` into non-charging simple paths and charging routes. -/
def routeEquivSum (Q : V → V → Type*) (S : Finset V) (o d : V) :
    Route Q S o d ≃
      TauCeti.SimplePath Q o d ⊕
        (Σ v : ↥S, TauCeti.SimplePath Q o v.1 × TauCeti.SimplePath Q v.1 d) where
  toFun | .nonCharging p => Sum.inl p | .charging v p₁ p₂ => Sum.inr ⟨v, p₁, p₂⟩
  invFun | Sum.inl p => .nonCharging p | Sum.inr ⟨v, p₁, p₂⟩ => .charging v p₁ p₂
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with p | ⟨v, p₁, p₂⟩ <;> rfl

instance instDecidableEqRoute [DecidableEq V] [∀ u v, DecidableEq (Q u v)] :
    DecidableEq (Route Q S o d) := by
  let _ : ∀ a b : V, DecidableEq (TauCeti.ArrowWalk Q a b) := fun a b ↦
    @Quiver.Path.instDecidableEq V ⟨Q⟩ _ (fun u v ↦ ‹∀ u v, DecidableEq (Q u v)› u v) a b
  exact Equiv.decidableEq (routeEquivSum Q S o d)

noncomputable instance instFintypeRoute [Fintype V] [∀ u v, Fintype (Q u v)] :
    Fintype (Route Q S o d) := by
  let _ : ∀ a b : V, Fintype (TauCeti.SimplePath Q a b) := fun a b ↦ Fintype.ofFinite _
  exact Fintype.ofEquiv _ (routeEquivSum Q S o d).symm

/-- Whether a route traverses a charging station self-loop. -/
def Route.usesCharger : Route Q S o d → Bool
  | .nonCharging _ => false
  | .charging _ _ _ => true

theorem Route.usesCharger_def (r : Route Q S o d) :
    r.usesCharger = match r with | .nonCharging _ => false | .charging _ _ _ => true := by
  cases r <;> rfl

@[simp, grind =] theorem Route.usesCharger_nonCharging (p : TauCeti.SimplePath Q o d) :
    (Route.nonCharging (S := S) p).usesCharger = false := rfl

@[simp, grind =] theorem Route.usesCharger_charging (v : ↥S) (p₁ : TauCeti.SimplePath Q o v.1)
    (p₂ : TauCeti.SimplePath Q v.1 d) : (Route.charging v p₁ p₂).usesCharger = true := rfl

/-- The candidate charging station visited by a route, or `none` for a non-charging route. -/
def Route.chargerNode : Route Q S o d → Option ↥S
  | .nonCharging _ => none
  | .charging v _ _ => some v

theorem Route.chargerNode_def (r : Route Q S o d) :
    r.chargerNode = match r with | .nonCharging _ => none | .charging v _ _ => some v := by
  cases r <;> rfl

@[simp, grind =] theorem Route.chargerNode_nonCharging (p : TauCeti.SimplePath Q o d) :
    (Route.nonCharging (S := S) p).chargerNode = none := rfl

@[simp, grind =] theorem Route.chargerNode_charging (v : ↥S) (p₁ : TauCeti.SimplePath Q o v.1)
    (p₂ : TauCeti.SimplePath Q v.1 d) : (Route.charging v p₁ p₂).chargerNode = some v := rfl

/-- Whether a route `r` is admissible for an agent of category `t`. -/
def Route.isAllowedFor (t : AgentCategory) (r : Route Q S o d) : Bool :=
  match t with | .F1 => !r.usesCharger | .F2 => r.usesCharger | .F3 => true

theorem Route.isAllowedFor_def (t : AgentCategory) (r : Route Q S o d) :
    r.isAllowedFor t = match t with
      | .F1 => !r.usesCharger | .F2 => r.usesCharger | .F3 => true := rfl

@[simp, grind =] theorem Route.isAllowedFor_F1 (r : Route Q S o d) :
    r.isAllowedFor .F1 = !r.usesCharger := rfl
@[simp, grind =] theorem Route.isAllowedFor_F2 (r : Route Q S o d) :
    r.isAllowedFor .F2 = r.usesCharger := rfl
@[simp, grind =] theorem Route.isAllowedFor_F3 (r : Route Q S o d) :
    r.isAllowedFor .F3 = true := rfl

/-- The finite set of feasible routes from `o` to `d` for agent category `t` with charger set `S`.
-/
noncomputable def feasibleRoutes (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    (S : Finset V) (o d : V) (t : AgentCategory) : Finset (Route Q S o d) :=
  Finset.univ.filter (fun r ↦ r.isAllowedFor t)

theorem feasibleRoutes_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    (S : Finset V) (o d : V) (t : AgentCategory) :
    feasibleRoutes Q S o d t = Finset.univ.filter (fun r ↦ r.isAllowedFor t) := rfl

@[simp, grind =] theorem mem_feasibleRoutes [Fintype V] [∀ u v, Fintype (Q u v)]
    {t : AgentCategory} {r : Route Q S o d} :
    r ∈ feasibleRoutes Q S o d t ↔ r.isAllowedFor t = true := by simp [feasibleRoutes_def]

/-- Link-incidence weight of a route `r` on arrow `e : Q u v`. -/
noncomputable def Route.linkWeight (r : Route Q S o d) {u v : V} (e : Q u v) : ℝ :=
  match r with
  | .nonCharging p => TauCeti.walkAssignment p.1 (1 : ℝ) e
  | .charging _ p₁ p₂ =>
      TauCeti.walkAssignment p₁.1 (1 : ℝ) e + TauCeti.walkAssignment p₂.1 (1 : ℝ) e

theorem Route.linkWeight_def (r : Route Q S o d) {u v : V} (e : Q u v) :
    r.linkWeight e = match r with
      | .nonCharging p => TauCeti.walkAssignment p.1 (1 : ℝ) e
      | .charging _ p₁ p₂ =>
          TauCeti.walkAssignment p₁.1 (1 : ℝ) e + TauCeti.walkAssignment p₂.1 (1 : ℝ) e := by
  cases r <;> rfl

@[simp, grind =] theorem Route.linkWeight_nonCharging (p : TauCeti.SimplePath Q o d)
    {u v : V} (e : Q u v) :
    (Route.nonCharging (S := S) p).linkWeight e = TauCeti.walkAssignment p.1 (1 : ℝ) e := rfl

@[simp, grind =] theorem Route.linkWeight_charging (w : ↥S) (p₁ : TauCeti.SimplePath Q o w.1)
    (p₂ : TauCeti.SimplePath Q w.1 d) {u v : V} (e : Q u v) :
    (Route.charging w p₁ p₂).linkWeight e =
      TauCeti.walkAssignment p₁.1 (1 : ℝ) e + TauCeti.walkAssignment p₂.1 (1 : ℝ) e := rfl

/-- Every route has nonnegative link-incidence weight on every arrow. -/
theorem Route.linkWeight_nonneg (r : Route Q S o d) {u v : V} (e : Q u v) :
    0 ≤ r.linkWeight e := by
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  cases r with
  | nonCharging p => exact TauCeti.walkAssignment_nonneg p.1 h1 u v e
  | charging _ p₁ p₂ =>
      exact add_nonneg (TauCeti.walkAssignment_nonneg p₁.1 h1 u v e)
        (TauCeti.walkAssignment_nonneg p₂.1 h1 u v e)

/-- Charger-incidence weight of a route `r` on candidate charging station `c : ↥S`. -/
def Route.chargerWeight [DecidableEq V] (r : Route Q S o d) (c : ↥S) : ℝ :=
  match r with | .nonCharging _ => 0 | .charging v _ _ => if v = c then 1 else 0

theorem Route.chargerWeight_def [DecidableEq V] (r : Route Q S o d) (c : ↥S) :
    r.chargerWeight c = match r with
      | .nonCharging _ => 0 | .charging v _ _ => if v = c then 1 else 0 := by
  cases r <;> rfl

@[simp, grind =] theorem Route.chargerWeight_nonCharging [DecidableEq V]
    (p : TauCeti.SimplePath Q o d) (c : ↥S) :
    (Route.nonCharging (S := S) p).chargerWeight c = 0 := rfl

@[simp, grind =] theorem Route.chargerWeight_charging [DecidableEq V] (v : ↥S)
    (p₁ : TauCeti.SimplePath Q o v.1) (p₂ : TauCeti.SimplePath Q v.1 d) (c : ↥S) :
    (Route.charging v p₁ p₂).chargerWeight c = if v = c then 1 else 0 := rfl

/-- Every route has nonnegative charger-incidence weight on every candidate station. -/
theorem Route.chargerWeight_nonneg [DecidableEq V] (r : Route Q S o d) (c : ↥S) :
    0 ≤ r.chargerWeight c := by
  cases r with
  | nonCharging _ => exact le_rfl
  | charging v _ _ => rw [Route.chargerWeight_charging]; split_ifs <;> norm_num

/-- Total charger weight of a non-charging route across all candidate stations is `0`. -/
theorem sum_chargerWeight_nonCharging [DecidableEq V]
    (p : TauCeti.SimplePath Q o d) :
    (∑ c : ↥S, (Route.nonCharging (S := S) p).chargerWeight c) = 0 := by simp

/-- Total charger weight of a charging route across all candidate stations is `1`. -/
theorem sum_chargerWeight_charging [DecidableEq V] (v : ↥S)
    (p₁ : TauCeti.SimplePath Q o v.1) (p₂ : TauCeti.SimplePath Q v.1 d) :
    (∑ c : ↥S, (Route.charging v p₁ p₂).chargerWeight c) = 1 := by simp [Finset.sum_ite_eq]

/-- Total charger weight of a route across all candidate stations equals `1` if it uses a charger
and `0` otherwise. -/
theorem sum_chargerWeight_eq_ite [DecidableEq V] (r : Route Q S o d) :
    (∑ c : ↥S, r.chargerWeight c) = if r.usesCharger then 1 else 0 := by cases r <;> simp

end RouteDefs

/-! ### Route flows, induced link and charger flows, costs, and equilibrium -/

/-- A route-flow assignment specifying the flow `f i t r` for each OD pair `i`, agent category `t`,
and route `r`. -/
abbrev RouteFlow {V : Type*} (Q : V → V → Type*) (S : Finset V) {N : ℕ} (O D : Fin N → V) :=
  ∀ (i : Fin N), AgentCategory → Route Q S (O i) (D i) → ℝ

section FlowsAndCosts

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
  {S : Finset V} {N : ℕ} {O D : Fin N → V}

/-- Aggregate road-link flow induced by a route flow `f`. -/
noncomputable def linkFlowOfRoute (f : RouteFlow Q S O D) : TauCeti.Assignment Q ℝ :=
  fun _ _ e ↦ ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r * r.linkWeight e

theorem linkFlowOfRoute_def (f : RouteFlow Q S O D) :
    linkFlowOfRoute f =
      fun _ _ e ↦ ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r * r.linkWeight e :=
  rfl

@[simp, grind =] theorem linkFlowOfRoute_apply (f : RouteFlow Q S O D) {u v : V} (e : Q u v) :
    linkFlowOfRoute f e =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r * r.linkWeight e := rfl

@[simp, grind =] theorem linkFlowOfRoute_zero : linkFlowOfRoute (0 : RouteFlow Q S O D) = 0 := by
  funext u v e; simp [linkFlowOfRoute_apply]

@[simp, grind =] theorem linkFlowOfRoute_add (f g : RouteFlow Q S O D) :
    linkFlowOfRoute (f + g) = linkFlowOfRoute f + linkFlowOfRoute g := by
  funext u v e; simp only [linkFlowOfRoute_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem linkFlowOfRoute_sub (f g : RouteFlow Q S O D) :
    linkFlowOfRoute (f - g) = linkFlowOfRoute f - linkFlowOfRoute g := by
  funext u v e; simp only [linkFlowOfRoute_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =] theorem linkFlowOfRoute_smul (a : ℝ) (f : RouteFlow Q S O D) :
    linkFlowOfRoute (a • f) = a • linkFlowOfRoute f := by
  funext u v e
  simp only [linkFlowOfRoute_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma linkFlowOfRoute_add_apply (f g : RouteFlow Q S O D) {u v : V} (e : Q u v) :
    linkFlowOfRoute (f + g) e = linkFlowOfRoute f e + linkFlowOfRoute g e := by
  rw [linkFlowOfRoute_add]; rfl

private lemma linkFlowOfRoute_sub_apply (f g : RouteFlow Q S O D) {u v : V} (e : Q u v) :
    linkFlowOfRoute (f - g) e = linkFlowOfRoute f e - linkFlowOfRoute g e := by
  rw [linkFlowOfRoute_sub]; rfl

private lemma linkFlowOfRoute_smul_apply (a : ℝ) (f : RouteFlow Q S O D) {u v : V} (e : Q u v) :
    linkFlowOfRoute (a • f) e = a * linkFlowOfRoute f e := by
  rw [linkFlowOfRoute_smul]; rfl

/-- Nonnegative route flows induce nonnegative aggregate link flows. -/
theorem linkFlowOfRoute_nonneg {f : RouteFlow Q S O D} (hf : ∀ i t r, 0 ≤ f i t r) :
    0 ≤ linkFlowOfRoute f := by
  intro u v e
  rw [linkFlowOfRoute_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hf i t r) (r.linkWeight_nonneg e)

section DecidableV

variable [DecidableEq V]

/-- Charger flow at station `c : ↥S` contributed by OD pair `i` and agent category `t`. -/
noncomputable def chargerFlowOfRouteByCat (f : RouteFlow Q S O D) (i : Fin N) (t : AgentCategory)
    (c : ↥S) : ℝ :=
  ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r * r.chargerWeight c

theorem chargerFlowOfRouteByCat_def (f : RouteFlow Q S O D) (i : Fin N) (t : AgentCategory)
    (c : ↥S) :
    chargerFlowOfRouteByCat f i t c =
      ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r * r.chargerWeight c := rfl

@[simp, grind =] theorem chargerFlowOfRouteByCat_zero (i : Fin N) (t : AgentCategory) (c : ↥S) :
    chargerFlowOfRouteByCat (0 : RouteFlow Q S O D) i t c = 0 := by
  simp [chargerFlowOfRouteByCat_def]

@[simp, grind =] theorem chargerFlowOfRouteByCat_add (f g : RouteFlow Q S O D) (i : Fin N)
    (t : AgentCategory) (c : ↥S) :
    chargerFlowOfRouteByCat (f + g) i t c =
      chargerFlowOfRouteByCat f i t c + chargerFlowOfRouteByCat g i t c := by
  simp [chargerFlowOfRouteByCat_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem chargerFlowOfRouteByCat_sub (f g : RouteFlow Q S O D) (i : Fin N)
    (t : AgentCategory) (c : ↥S) :
    chargerFlowOfRouteByCat (f - g) i t c =
      chargerFlowOfRouteByCat f i t c - chargerFlowOfRouteByCat g i t c := by
  simp [chargerFlowOfRouteByCat_def, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =] theorem chargerFlowOfRouteByCat_smul (a : ℝ) (f : RouteFlow Q S O D) (i : Fin N)
    (t : AgentCategory) (c : ↥S) :
    chargerFlowOfRouteByCat (a • f) i t c = a * chargerFlowOfRouteByCat f i t c := by
  simp [chargerFlowOfRouteByCat_def, mul_assoc, Finset.mul_sum]

/-- Nonnegative route flows induce nonnegative per-category charger flows. -/
theorem chargerFlowOfRouteByCat_nonneg {f : RouteFlow Q S O D} (hf : ∀ i t r, 0 ≤ f i t r)
    (i : Fin N) (t : AgentCategory) (c : ↥S) :
    0 ≤ chargerFlowOfRouteByCat f i t c := by
  rw [chargerFlowOfRouteByCat_def]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hf i t r) (r.chargerWeight_nonneg c)

/-- Total charger flow at station `c : ↥S` summed over all OD pairs and agent categories. -/
noncomputable def chargerFlowOfRoute (f : RouteFlow Q S O D) (c : ↥S) : ℝ :=
  ∑ i, ∑ t, chargerFlowOfRouteByCat f i t c

theorem chargerFlowOfRoute_def (f : RouteFlow Q S O D) (c : ↥S) :
    chargerFlowOfRoute f c = ∑ i, ∑ t, chargerFlowOfRouteByCat f i t c := rfl

@[simp, grind =] theorem chargerFlowOfRoute_zero (c : ↥S) :
    chargerFlowOfRoute (0 : RouteFlow Q S O D) c = 0 := by simp [chargerFlowOfRoute_def]

@[simp, grind =] theorem chargerFlowOfRoute_add (f g : RouteFlow Q S O D) (c : ↥S) :
    chargerFlowOfRoute (f + g) c = chargerFlowOfRoute f c + chargerFlowOfRoute g c := by
  simp [chargerFlowOfRoute_def, Finset.sum_add_distrib]

@[simp, grind =] theorem chargerFlowOfRoute_sub (f g : RouteFlow Q S O D) (c : ↥S) :
    chargerFlowOfRoute (f - g) c = chargerFlowOfRoute f c - chargerFlowOfRoute g c := by
  simp [chargerFlowOfRoute_def, Finset.sum_sub_distrib]

@[simp, grind =] theorem chargerFlowOfRoute_smul (a : ℝ) (f : RouteFlow Q S O D) (c : ↥S) :
    chargerFlowOfRoute (a • f) c = a * chargerFlowOfRoute f c := by
  simp [chargerFlowOfRoute_def, Finset.mul_sum]

/-- Nonnegative route flows induce nonnegative total charger flows. -/
theorem chargerFlowOfRoute_nonneg {f : RouteFlow Q S O D} (hf : ∀ i t r, 0 ≤ f i t r) (c : ↥S) :
    0 ≤ chargerFlowOfRoute f c := by
  rw [chargerFlowOfRoute_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦
    chargerFlowOfRouteByCat_nonneg hf i t c

/-- Route cost experienced by an agent of OD pair `i` and category `t` on route `r` under route
flow `f`. -/
noncomputable def routeCost (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f : RouteFlow Q S O D) (i : Fin N) (t : AgentCategory) (r : Route Q S (O i) (D i)) : ℝ :=
  (∑ u, ∑ v, ∑ e : Q u v, r.linkWeight e * dLink e (linkFlowOfRoute f e)) +
    (∑ c : ↥S, r.chargerWeight c * dCharger c.1 (chargerFlowOfRoute f c)) -
    (match t with | .F3 => if r.usesCharger then benefit i else 0 | _ => 0)

theorem routeCost_def (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f : RouteFlow Q S O D) (i : Fin N) (t : AgentCategory) (r : Route Q S (O i) (D i)) :
    routeCost dLink dCharger benefit f i t r =
      (∑ u, ∑ v, ∑ e : Q u v, r.linkWeight e * dLink e (linkFlowOfRoute f e)) +
        (∑ c : ↥S, r.chargerWeight c * dCharger c.1 (chargerFlowOfRoute f c)) -
        (match t with | .F3 => if r.usesCharger then benefit i else 0 | _ => 0) := rfl

/-- Route cost evaluation for category `F1`. -/
theorem routeCost_F1 (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f : RouteFlow Q S O D) (i : Fin N) (r : Route Q S (O i) (D i)) :
    routeCost dLink dCharger benefit f i .F1 r =
      (∑ u, ∑ v, ∑ e : Q u v, r.linkWeight e * dLink e (linkFlowOfRoute f e)) +
        (∑ c : ↥S, r.chargerWeight c * dCharger c.1 (chargerFlowOfRoute f c)) := by
  simp [routeCost_def]

/-- Route cost evaluation for category `F2`. -/
theorem routeCost_F2 (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f : RouteFlow Q S O D) (i : Fin N) (r : Route Q S (O i) (D i)) :
    routeCost dLink dCharger benefit f i .F2 r =
      (∑ u, ∑ v, ∑ e : Q u v, r.linkWeight e * dLink e (linkFlowOfRoute f e)) +
        (∑ c : ↥S, r.chargerWeight c * dCharger c.1 (chargerFlowOfRoute f c)) := by
  simp [routeCost_def]

/-- Route cost evaluation for category `F3`. -/
theorem routeCost_F3 (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f : RouteFlow Q S O D) (i : Fin N) (r : Route Q S (O i) (D i)) :
    routeCost dLink dCharger benefit f i .F3 r =
      (∑ u, ∑ v, ∑ e : Q u v, r.linkWeight e * dLink e (linkFlowOfRoute f e)) +
        (∑ c : ↥S, r.chargerWeight c * dCharger c.1 (chargerFlowOfRoute f c)) -
        (if r.usesCharger then benefit i else 0) := by
  simp [routeCost_def]

/-- Route cost evaluation for category `F3` on a non-charging route. -/
theorem routeCost_F3_nonCharging (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (benefit : Fin N → ℝ) (f : RouteFlow Q S O D) (i : Fin N)
    (p : TauCeti.SimplePath Q (O i) (D i)) :
    routeCost dLink dCharger benefit f i .F3 (.nonCharging p) =
      ∑ u, ∑ v, ∑ e : Q u v,
        (Route.nonCharging (S := S) p).linkWeight e * dLink e (linkFlowOfRoute f e) := by
  simp [routeCost_def]

/-- Route cost evaluation for category `F3` on a charging route via station `w : ↥S`. -/
theorem routeCost_F3_charging (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (benefit : Fin N → ℝ) (f : RouteFlow Q S O D) (i : Fin N) (w : ↥S)
    (p₁ : TauCeti.SimplePath Q (O i) w.1) (p₂ : TauCeti.SimplePath Q w.1 (D i)) :
    routeCost dLink dCharger benefit f i .F3 (.charging w p₁ p₂) =
      (∑ u, ∑ v, ∑ e : Q u v,
        (Route.charging w p₁ p₂).linkWeight e * dLink e (linkFlowOfRoute f e)) +
        dCharger w.1 (chargerFlowOfRoute f w) - benefit i := by
  simp [routeCost_def, Finset.sum_ite_eq]

end DecidableV

/-- Feasibility of a route flow `f` for OD/category demands `q`. -/
def IsFeasibleRouteFlow (q : Fin N → AgentCategory → ℝ) (f : RouteFlow Q S O D) : Prop :=
  (∀ i t r, 0 ≤ f i t r) ∧
    (∀ i t, (∀ r, r ∉ feasibleRoutes Q S (O i) (D i) t → f i t r = 0) ∧
      ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r = q i t)

theorem isFeasibleRouteFlow_def (q : Fin N → AgentCategory → ℝ) (f : RouteFlow Q S O D) :
    IsFeasibleRouteFlow q f ↔
      (∀ i t r, 0 ≤ f i t r) ∧
        (∀ i t, (∀ r, r ∉ feasibleRoutes Q S (O i) (D i) t → f i t r = 0) ∧
          ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r = q i t) := Iff.rfl

theorem isFeasibleRouteFlow_iff (q : Fin N → AgentCategory → ℝ) (f : RouteFlow Q S O D) :
    IsFeasibleRouteFlow q f ↔
      (∀ i t r, 0 ≤ f i t r) ∧
        (∀ i t r, r ∉ feasibleRoutes Q S (O i) (D i) t → f i t r = 0) ∧
        (∀ i t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r = q i t) := by
  rw [isFeasibleRouteFlow_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i t r hr ↦ (h2 i t).1 r hr, fun i t ↦ (h2 i t).2⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i t ↦ ⟨h2 i t, h3 i t⟩⟩⟩

theorem IsFeasibleRouteFlow.nonneg {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hf : IsFeasibleRouteFlow q f) (i : Fin N) (t : AgentCategory)
    (r : Route Q S (O i) (D i)) : 0 ≤ f i t r := hf.1 i t r

theorem IsFeasibleRouteFlow.eq_zero_of_notMem {q : Fin N → AgentCategory → ℝ}
    {f : RouteFlow Q S O D} (hf : IsFeasibleRouteFlow q f) (i : Fin N) (t : AgentCategory)
    {r : Route Q S (O i) (D i)} (hr : r ∉ feasibleRoutes Q S (O i) (D i) t) :
    f i t r = 0 := (hf.2 i t).1 r hr

theorem IsFeasibleRouteFlow.sum_eq {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hf : IsFeasibleRouteFlow q f) (i : Fin N) (t : AgentCategory) :
    ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r = q i t := (hf.2 i t).2

section PotentialAndEquilibrium

variable [DecidableEq V]

/-- Wardrop (non-atomic Nash) equilibrium condition: for every OD pair `i` and agent category `t`,
any feasible route `r₁` carrying positive flow achieves minimum route cost among all feasible
routes in `feasibleRoutes Q S (O i) (D i) t`. -/
def IsWardropEquilibrium (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f : RouteFlow Q S O D) : Prop :=
  ∀ (i : Fin N) (t : AgentCategory), ∀ r₁ ∈ feasibleRoutes Q S (O i) (D i) t,
    ∀ r₂ ∈ feasibleRoutes Q S (O i) (D i) t,
      0 < f i t r₁ → routeCost dLink dCharger benefit f i t r₁ ≤
        routeCost dLink dCharger benefit f i t r₂

theorem isWardropEquilibrium_def (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (benefit : Fin N → ℝ) (f : RouteFlow Q S O D) :
    IsWardropEquilibrium dLink dCharger benefit f ↔
      ∀ (i : Fin N) (t : AgentCategory), ∀ r₁ ∈ feasibleRoutes Q S (O i) (D i) t,
        ∀ r₂ ∈ feasibleRoutes Q S (O i) (D i) t,
          0 < f i t r₁ → routeCost dLink dCharger benefit f i t r₁ ≤
            routeCost dLink dCharger benefit f i t r₂ := Iff.rfl

theorem isWardropEquilibrium_iff (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (benefit : Fin N → ℝ) (f : RouteFlow Q S O D) :
    IsWardropEquilibrium dLink dCharger benefit f ↔
      ∀ (i : Fin N) (t : AgentCategory), ∀ r₁ ∈ feasibleRoutes Q S (O i) (D i) t,
        ∀ r₂ ∈ feasibleRoutes Q S (O i) (D i) t,
          0 < f i t r₁ → routeCost dLink dCharger benefit f i t r₁ ≤
            routeCost dLink dCharger benefit f i t r₂ := Iff.rfl

/-- Extended Beckmann potential function: sum of link delay integrals and charger delay integrals
minus total charging benefit accrued by `F3` agents. -/
noncomputable def extendedPotential (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (benefit : Fin N → ℝ) (f : RouteFlow Q S O D) : ℝ :=
  (∑ u, ∑ v, ∑ e : Q u v, ∫ x in (0 : ℝ)..(linkFlowOfRoute f e), dLink e x) +
    (∑ c : ↥S, ∫ x in (0 : ℝ)..(chargerFlowOfRoute f c), dCharger c.1 x) -
    (∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat f i .F3 c)

theorem extendedPotential_def (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (benefit : Fin N → ℝ) (f : RouteFlow Q S O D) :
    extendedPotential dLink dCharger benefit f =
      (∑ u, ∑ v, ∑ e : Q u v, ∫ x in (0 : ℝ)..(linkFlowOfRoute f e), dLink e x) +
        (∑ c : ↥S, ∫ x in (0 : ℝ)..(chargerFlowOfRoute f c), dCharger c.1 x) -
        (∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat f i .F3 c) := rfl

/-- Total user travel and charging delay across all road links and charging stations. -/
noncomputable def totalDelay (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (f : RouteFlow Q S O D) : ℝ :=
  (∑ u, ∑ v, ∑ e : Q u v, linkFlowOfRoute f e * dLink e (linkFlowOfRoute f e)) +
    (∑ c : ↥S, chargerFlowOfRoute f c * dCharger c.1 (chargerFlowOfRoute f c))

theorem totalDelay_def (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (f : RouteFlow Q S O D) :
    totalDelay dLink dCharger f =
      (∑ u, ∑ v, ∑ e : Q u v, linkFlowOfRoute f e * dLink e (linkFlowOfRoute f e)) +
        (∑ c : ↥S, chargerFlowOfRoute f c * dCharger c.1 (chargerFlowOfRoute f c)) := rfl

/-- Nonnegative route flows under nonnegative link and charger delays have nonnegative total delay.
-/
theorem totalDelay_nonneg {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ}
    (hdLink : ∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 ≤ dLink e x)
    (hdCharger : ∀ (c : ↥S) {x : ℝ}, 0 ≤ x → 0 ≤ dCharger c.1 x)
    {f : RouteFlow Q S O D} (hf : ∀ i t r, 0 ≤ f i t r) :
    0 ≤ totalDelay dLink dCharger f := by
  rw [totalDelay_def]
  refine add_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    Finset.sum_nonneg fun e _ ↦ ?_) (Finset.sum_nonneg fun c _ ↦ ?_)
  · exact mul_nonneg (linkFlowOfRoute_nonneg hf u v e) (hdLink e (linkFlowOfRoute_nonneg hf u v e))
  · exact mul_nonneg (chargerFlowOfRoute_nonneg hf c) (hdCharger c (chargerFlowOfRoute_nonneg hf c))

end PotentialAndEquilibrium

end FlowsAndCosts

/-! ### Monotone integral inequalities and convexity of the extended potential -/

section Convexity

private lemma mul_sub_le_integral_sub_of_monotoneOn {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_int : ∀ u : ℝ, 0 ≤ u → IntervalIntegrable g MeasureTheory.volume 0 u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    g a * (b - a) ≤ (∫ x in (0 : ℝ)..b, g x) - (∫ x in (0 : ℝ)..a, g x) := by
  rcases le_total a b with hab | hba
  · have hab_int : IntervalIntegrable g MeasureTheory.volume a b := by
      refine (hg_int b hb).mono_set ?_
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb]
      exact Set.Icc_subset_Icc_left ha
    have hsub : (∫ x in (0 : ℝ)..b, g x) - (∫ x in (0 : ℝ)..a, g x) = ∫ x in a..b, g x :=
      sub_eq_of_eq_add'
        (intervalIntegral.integral_add_adjacent_intervals (hg_int a ha) hab_int).symm
    rw [hsub]
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hab_int
      fun x hx ↦ hg_mono ha (ha.trans hx.1) hx.1
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  · have hba_int : IntervalIntegrable g MeasureTheory.volume b a := by
      refine (hg_int a ha).mono_set ?_
      rw [Set.uIcc_of_le hba, Set.uIcc_of_le ha]
      exact Set.Icc_subset_Icc_left hb
    have hadj : (∫ x in (0 : ℝ)..b, g x) + (∫ x in b..a, g x) = ∫ x in (0 : ℝ)..a, g x :=
      intervalIntegral.integral_add_adjacent_intervals (hg_int b hb) hba_int
    have hsym : (∫ x in a..b, g x) = -(∫ x in b..a, g x) := intervalIntegral.integral_symm b a
    have hmono := intervalIntegral.integral_mono_on hba hba_int intervalIntegrable_const
      fun x hx ↦ hg_mono (hb.trans hx.1) ha hx.2
    have hconst : ∫ x in b..a, g x ≤ g a * (a - b) := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
    linarith

private lemma convex_nonnegRouteFlow {V : Type*} {Q : V → V → Type*} {S : Finset V}
    {N : ℕ} {O D : Fin N → V} :
    Convex ℝ {f : RouteFlow Q S O D | ∀ i t r, 0 ≤ f i t r} := by
  intro f hf g hg a b ha hb _ i t r
  exact add_nonneg (mul_nonneg ha (hf i t r)) (mul_nonneg hb (hg i t r))

private lemma convexOn_finset_sum {E α : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (t : Finset α) {f : α → E → ℝ} (hf : ∀ a ∈ t, ConvexOn ℝ s (f a)) :
    ConvexOn ℝ s (fun x ↦ ∑ a ∈ t, f a x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hs
  | insert a t ha ih =>
      have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      refine ⟨hs, fun x hx y hy c d hc hd hcd ↦ ?_⟩
      have h1' : f a (c • x + d • y) ≤ c * f a x + d * f a y := h1.2 hx hy hc hd hcd
      have h2' : (∑ b ∈ t, f b (c • x + d • y)) ≤
          c * (∑ b ∈ t, f b x) + d * (∑ b ∈ t, f b y) := h2.2 hx hy hc hd hcd
      simp only [Finset.sum_insert ha, smul_eq_mul]
      linarith

private lemma convexOn_intervalIntegral_of_monotoneOn {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Ici 0)) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ ∫ x in (0 : ℝ)..t, g x) := by
  have hg_int : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable g MeasureTheory.volume 0 b := fun b hb ↦
    (hg_mono.mono (by rw [Set.uIcc_of_le hb]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  refine convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {x y z} hx hz hxy hyz ↦ ?_
  have hy : (0 : ℝ) ≤ y := hx.trans hxy.le
  have h1 := mul_sub_le_integral_sub_of_monotoneOn hg_mono hg_int hy hx
  have h2 := mul_sub_le_integral_sub_of_monotoneOn hg_mono hg_int hy hz
  rw [div_le_iff₀ (sub_pos.mpr hxy), div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hyz)]
  calc
    ((∫ s in (0 : ℝ)..y, g s) - ∫ s in (0 : ℝ)..x, g s) * (z - y) ≤
        (g y * (y - x)) * (z - y) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hyz.le)
    _ = (g y * (z - y)) * (y - x) := by ring
    _ ≤ ((∫ s in (0 : ℝ)..z, g s) - ∫ s in (0 : ℝ)..y, g s) * (y - x) :=
      mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hxy.le)

private lemma convexOn_comp_linearMap_cone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) (L : E →ₗ[ℝ] ℝ) (hL : ∀ x ∈ K, 0 ≤ L x)
    {F : ℝ → ℝ} (hF : ConvexOn ℝ (Set.Ici 0) F) :
    ConvexOn ℝ K (fun x ↦ F (L x)) := by
  refine ⟨hK, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  have hcomb : L (a • x + b • y) = a * L x + b * L y := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hcomb]
  exact hF.2 (hL x hx) (hL y hy) ha hb hab

/-- **Convexity of the extended Beckmann potential**: whenever every road-link delay `dLink e` and
charger delay `dCharger c.1` is monotone non-decreasing on `[0, ∞)`,
`extendedPotential dLink dCharger benefit` is convex on the cone of nonnegative route flows. -/
theorem convexOn_extendedPotential
    {V : Type*} [DecidableEq V] {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} (benefit : Fin N → ℝ)
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hdCharger_mono : ∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0)) :
    ConvexOn ℝ {f : RouteFlow Q S O D | ∀ i t r, 0 ≤ f i t r}
      (extendedPotential dLink dCharger benefit) := by
  have hcone : Convex ℝ {f : RouteFlow Q S O D | ∀ i t r, 0 ≤ f i t r} := convex_nonnegRouteFlow
  have hlink : ConvexOn ℝ {f : RouteFlow Q S O D | ∀ i t r, 0 ≤ f i t r}
      (fun f ↦ ∑ u, ∑ v, ∑ e : Q u v, ∫ x in (0 : ℝ)..(linkFlowOfRoute f e), dLink e x) := by
    refine convexOn_finset_sum hcone Finset.univ fun u _ ↦
      convexOn_finset_sum hcone Finset.univ fun v _ ↦
      convexOn_finset_sum hcone Finset.univ fun e _ ↦ ?_
    let L : RouteFlow Q S O D →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ linkFlowOfRoute f e
        map_add' := fun f g ↦ linkFlowOfRoute_add_apply f g e
        map_smul' := fun a f ↦ by
          rw [RingHom.id_apply, smul_eq_mul, linkFlowOfRoute_smul_apply] }
    exact convexOn_comp_linearMap_cone hcone L (fun f hf ↦ linkFlowOfRoute_nonneg hf u v e)
      (convexOn_intervalIntegral_of_monotoneOn (hdLink_mono e))
  have hcharger : ConvexOn ℝ {f : RouteFlow Q S O D | ∀ i t r, 0 ≤ f i t r}
      (fun f ↦ ∑ c : ↥S, ∫ x in (0 : ℝ)..(chargerFlowOfRoute f c), dCharger c.1 x) := by
    refine convexOn_finset_sum hcone Finset.univ fun c _ ↦ ?_
    let L : RouteFlow Q S O D →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ chargerFlowOfRoute f c
        map_add' := fun f g ↦ chargerFlowOfRoute_add f g c
        map_smul' := fun a f ↦ chargerFlowOfRoute_smul a f c }
    exact convexOn_comp_linearMap_cone hcone L (fun f hf ↦ chargerFlowOfRoute_nonneg hf c)
      (convexOn_intervalIntegral_of_monotoneOn (hdCharger_mono c))
  let Lben : RouteFlow Q S O D →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ -(∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat f i .F3 c)
      map_add' := fun f g ↦ by
        simp only [chargerFlowOfRouteByCat_add, mul_add, Finset.sum_add_distrib, neg_add]
      map_smul' := fun a f ↦ by
        simp only [chargerFlowOfRouteByCat_smul, RingHom.id_apply, smul_eq_mul, mul_neg]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hsum : extendedPotential dLink dCharger benefit =
      (fun f ↦ (∑ u, ∑ v, ∑ e : Q u v, ∫ x in (0 : ℝ)..(linkFlowOfRoute f e), dLink e x) +
        (∑ c : ↥S, ∫ x in (0 : ℝ)..(chargerFlowOfRoute f c), dCharger c.1 x)) + ⇑Lben := by
    funext f; simp [extendedPotential_def, Lben, sub_eq_add_neg]
  rw [hsum]
  exact (hlink.add hcharger).add (Lben.convexOn hcone)

end Convexity

/-! ### First-order optimality and Wardrop equilibrium equivalence -/

section OptimalityEquivalence

private noncomputable def extendNonneg (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then g x else g 0

private lemma continuous_extendNonneg {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    Continuous (extendNonneg g) :=
  continuous_if_le continuous_const continuous_id hg continuousOn_const
    fun x hx ↦ by subst hx; rfl

private lemma intervalIntegral_extendNonneg {g : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in (0 : ℝ)..u, extendNonneg g x) = ∫ x in (0 : ℝ)..u, g x := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hu] at hx
  dsimp only [extendNonneg]
  split_ifs with h0
  · rfl
  · exact False.elim (h0 hx.1)

private lemma hasDerivAt_integral_extendNonneg_affine {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in (0 : ℝ)..(a + t * b), extendNonneg g x) (g a * b) 0 := by
  have hc := continuous_extendNonneg hg
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 a)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h1 : HasDerivAt (fun y ↦ ∫ x in (0 : ℝ)..y, extendNonneg g x) (g a) (a + 0 * b) := by
    simpa [extendNonneg, ha] using hd
  have h2 : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa using HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) a)
      ((hasDerivAt_id' (0 : ℝ)).mul_const b)
  exact h1.comp 0 h2

private noncomputable def extendedPotentialAux {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f : RouteFlow Q S O D) : ℝ :=
  (∑ u, ∑ v, ∑ e : Q u v, ∫ x in (0 : ℝ)..(linkFlowOfRoute f e), extendNonneg (dLink e) x) +
    (∑ c : ↥S, ∫ x in (0 : ℝ)..(chargerFlowOfRoute f c), extendNonneg (dCharger c.1) x) -
    (∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat f i .F3 c)

private lemma extendedPotentialAux_eq {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    {f : RouteFlow Q S O D} (hf : ∀ i t r, 0 ≤ f i t r) :
    extendedPotentialAux dLink dCharger benefit f = extendedPotential dLink dCharger benefit f := by
  rw [extendedPotentialAux, extendedPotential_def]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun e _ ↦ intervalIntegral_extendNonneg (linkFlowOfRoute_nonneg hf u v e)
  · exact Finset.sum_congr rfl fun c _ ↦
      intervalIntegral_extendNonneg (chargerFlowOfRoute_nonneg hf c)

private lemma directional_deriv_formula {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f dir : RouteFlow Q S O D) :
    (∑ u, ∑ v, ∑ e : Q u v, dLink e (linkFlowOfRoute f e) * linkFlowOfRoute dir e) +
      (∑ c : ↥S, dCharger c.1 (chargerFlowOfRoute f c) * chargerFlowOfRoute dir c) -
      (∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat dir i .F3 c) =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
        dir i t r * routeCost dLink dCharger benefit f i t r := by
  have h1 : (∑ u, ∑ v, ∑ e : Q u v, dLink e (linkFlowOfRoute f e) * linkFlowOfRoute dir e) =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
        dir i t r * (∑ u, ∑ v, ∑ e : Q u v, r.linkWeight e * dLink e (linkFlowOfRoute f e)) := by
    simp only [linkFlowOfRoute_apply, Finset.mul_sum]
    have hs1 : ∀ u v : V,
        (∑ e : Q u v, ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          dLink e (linkFlowOfRoute f e) * (dir i t r * r.linkWeight e)) =
        ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          ∑ e : Q u v, dLink e (linkFlowOfRoute f e) * (dir i t r * r.linkWeight e) := by
      intro u v
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_comm]
    have hs2 : ∀ u : V,
        (∑ v : V, ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          ∑ e : Q u v, dLink e (linkFlowOfRoute f e) * (dir i t r * r.linkWeight e)) =
        ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          ∑ v : V, ∑ e : Q u v, dLink e (linkFlowOfRoute f e) * (dir i t r * r.linkWeight e) := by
      intro u
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_comm]
    calc
      (∑ u, ∑ v, ∑ e : Q u v, ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          dLink e (linkFlowOfRoute f e) * (dir i t r * r.linkWeight e))
        = ∑ u, ∑ v, ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
            ∑ e : Q u v, dLink e (linkFlowOfRoute f e) * (dir i t r * r.linkWeight e) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hs1 u v
      _ = ∑ u, ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
            ∑ v, ∑ e : Q u v, dLink e (linkFlowOfRoute f e) * (dir i t r * r.linkWeight e) :=
          Finset.sum_congr rfl fun u _ ↦ hs2 u
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦
            Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e _ ↦ by
              rw [← linkFlowOfRoute_apply]; ring
  have h2 : (∑ c : ↥S, dCharger c.1 (chargerFlowOfRoute f c) * chargerFlowOfRoute dir c) =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
        dir i t r * (∑ c : ↥S, r.chargerWeight c * dCharger c.1 (chargerFlowOfRoute f c)) := by
    simp only [chargerFlowOfRoute_def, chargerFlowOfRouteByCat_def, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have h3 : (∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat dir i .F3 c) =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
        dir i t r * (match t with | .F3 => if r.usesCharger then benefit i else 0 | _ => 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sum_agentCategory, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    simp only [chargerFlowOfRouteByCat_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hc : (∑ c : ↥S, benefit i * (dir i .F3 r * r.chargerWeight c)) =
        dir i .F3 r * (benefit i * ∑ c : ↥S, r.chargerWeight c) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hc, sum_chargerWeight_eq_ite]
    split_ifs <;> ring
  rw [h1, h2, h3]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun r _ ↦ ?_
  cases t <;> simp [routeCost_def, mul_sub, mul_add]

private lemma directional_cost_le_potential_sub
    {V : Type*} [DecidableEq V] {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} (benefit : Fin N → ℝ)
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hdLink_int : ∀ ⦃u v : V⦄ (e : Q u v) (b : ℝ),
      0 ≤ b → IntervalIntegrable (dLink e) MeasureTheory.volume 0 b)
    (hdCharger_mono : ∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0))
    (hdCharger_int : ∀ (c : ↥S) (b : ℝ),
      0 ≤ b → IntervalIntegrable (dCharger c.1) MeasureTheory.volume 0 b)
    {f₁ f₂ : RouteFlow Q S O D} (hf₁ : ∀ i t r, 0 ≤ f₁ i t r) (hf₂ : ∀ i t r, 0 ≤ f₂ i t r) :
    (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
      (f₂ i t r - f₁ i t r) * routeCost dLink dCharger benefit f₁ i t r) ≤
      extendedPotential dLink dCharger benefit f₂ -
        extendedPotential dLink dCharger benefit f₁ := by
  have hlink : (∑ u, ∑ v, ∑ e : Q u v,
        dLink e (linkFlowOfRoute f₁ e) * linkFlowOfRoute (f₂ - f₁) e) ≤
      (∑ u, ∑ v, ∑ e : Q u v, ∫ x in (0 : ℝ)..(linkFlowOfRoute f₂ e), dLink e x) -
        (∑ u, ∑ v, ∑ e : Q u v, ∫ x in (0 : ℝ)..(linkFlowOfRoute f₁ e), dLink e x) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
    rw [linkFlowOfRoute_sub_apply]
    exact mul_sub_le_integral_sub_of_monotoneOn (hdLink_mono e) (hdLink_int e)
      (linkFlowOfRoute_nonneg hf₁ u v e) (linkFlowOfRoute_nonneg hf₂ u v e)
  have hcharger : (∑ c : ↥S,
        dCharger c.1 (chargerFlowOfRoute f₁ c) * chargerFlowOfRoute (f₂ - f₁) c) ≤
      (∑ c : ↥S, ∫ x in (0 : ℝ)..(chargerFlowOfRoute f₂ c), dCharger c.1 x) -
        (∑ c : ↥S, ∫ x in (0 : ℝ)..(chargerFlowOfRoute f₁ c), dCharger c.1 x) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [chargerFlowOfRoute_sub]
    exact mul_sub_le_integral_sub_of_monotoneOn (hdCharger_mono c) (hdCharger_int c)
      (chargerFlowOfRoute_nonneg hf₁ c) (chargerFlowOfRoute_nonneg hf₂ c)
  have hben : (∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat (f₂ - f₁) i .F3 c) =
      (∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat f₂ i .F3 c) -
        (∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat f₁ i .F3 c) := by
    simp only [← Finset.sum_sub_distrib, chargerFlowOfRouteByCat_sub, mul_sub]
  have hdir : (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
      (f₂ i t r - f₁ i t r) * routeCost dLink dCharger benefit f₁ i t r) =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
        (f₂ - f₁) i t r * routeCost dLink dCharger benefit f₁ i t r := rfl
  rw [hdir, ← directional_deriv_formula dLink dCharger benefit f₁ (f₂ - f₁)]
  simp only [extendedPotential_def]
  linarith

private def pairShiftDir {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, DecidableEq (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (i : Fin N) (t : AgentCategory) (r₁ r₂ : Route Q S (O i) (D i)) : RouteFlow Q S O D :=
  fun i' t' r' ↦ if hi : i' = i then if t' = t then
    (if hi ▸ r' = r₂ then (1 : ℝ) else 0) + (if hi ▸ r' = r₁ then -1 else 0) else 0 else 0

@[simp] private lemma pairShiftDir_self {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, DecidableEq (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (i : Fin N) (t : AgentCategory) (r₁ r₂ r' : Route Q S (O i) (D i)) :
    pairShiftDir i t r₁ r₂ i t r' =
      (if r' = r₂ then (1 : ℝ) else 0) + (if r' = r₁ then -1 else 0) := by simp [pairShiftDir]

@[simp] private lemma pairShiftDir_of_ne_od {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, DecidableEq (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {i i' : Fin N} (hi : i' ≠ i) (t t' : AgentCategory)
    (r₁ r₂ : Route Q S (O i) (D i)) (r' : Route Q S (O i') (D i')) :
    pairShiftDir i t r₁ r₂ i' t' r' = 0 := by simp [pairShiftDir, hi]

@[simp] private lemma pairShiftDir_of_ne_cat {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, DecidableEq (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (i i' : Fin N) {t t' : AgentCategory} (ht : t' ≠ t)
    (r₁ r₂ : Route Q S (O i) (D i)) (r' : Route Q S (O i') (D i')) :
    pairShiftDir i t r₁ r₂ i' t' r' = 0 := by
  by_cases hi : i' = i <;> simp [pairShiftDir, hi, ht]

private lemma pair_shift_feasible {V : Type*} [DecidableEq V] {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {S : Finset V} {N : ℕ}
    {O D : Fin N → V} {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hf : IsFeasibleRouteFlow q f) {i : Fin N} {t : AgentCategory}
    {r₁ r₂ : Route Q S (O i) (D i)} (hr₁ : r₁ ∈ feasibleRoutes Q S (O i) (D i) t)
    (hr₂ : r₂ ∈ feasibleRoutes Q S (O i) (D i) t) (hne : r₁ ≠ r₂) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ f i t r₁) :
    IsFeasibleRouteFlow q (f + δ • pairShiftDir i t r₁ r₂) := by
  rw [isFeasibleRouteFlow_iff] at hf ⊢
  refine ⟨fun i' t' r' ↦ ?_, fun i' t' r' hr' ↦ ?_, fun i' t' ↦ ?_⟩
  · by_cases hi : i' = i
    · subst hi; by_cases ht : t' = t
      · subst ht; by_cases h2 : r' = r₂
        · subst h2
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairShiftDir_self, ↓reduceIte,
            hne.symm, add_zero, mul_one]
          linarith [hf.1 i' t' r', hδ0]
        · by_cases h1 : r' = r₁
          · subst h1
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairShiftDir_self, h2, ↓reduceIte,
              zero_add, mul_neg, mul_one]
            linarith [hδ1]
          · simp [pairShiftDir_self, h2, h1, hf.1 i' t' r']
      · simp [ht, hf.1 i' t' r']
    · simp [hi, hf.1 i' t' r']
  · by_cases hi : i' = i
    · subst hi; by_cases ht : t' = t
      · subst ht
        have h2 : r' ≠ r₂ := fun h ↦ hr' (h ▸ hr₂)
        have h1 : r' ≠ r₁ := fun h ↦ hr' (h ▸ hr₁)
        simp [h2, h1, hf.2.1 i' t' r' hr']
      · simp [ht, hf.2.1 i' t' r' hr']
    · simp [hi, hf.2.1 i' t' r' hr']
  · by_cases hi : i' = i
    · subst hi; by_cases ht : t' = t
      · subst ht
        have hsum_dir : (∑ r' ∈ feasibleRoutes Q S (O i') (D i') t',
            pairShiftDir i' t' r₁ r₂ i' t' r') = 0 := by
          simp only [pairShiftDir_self, Finset.sum_add_distrib, Finset.sum_ite_eq' _ r₂,
            Finset.sum_ite_eq' _ r₁, hr₁, hr₂, ↓reduceIte]
          ring
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hsum_dir, hf.2.2 i' t', mul_zero, add_zero]
      · simp [ht, hf.2.2 i' t']
    · simp [hi, hf.2.2 i' t']

private lemma pair_shift_deriv_val {V : Type*} [DecidableEq V] {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {S : Finset V} {N : ℕ}
    {O D : Fin N → V} (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f : RouteFlow Q S O D) {i : Fin N} {t : AgentCategory} {r₁ r₂ : Route Q S (O i) (D i)}
    (hr₁ : r₁ ∈ feasibleRoutes Q S (O i) (D i) t) (hr₂ : r₂ ∈ feasibleRoutes Q S (O i) (D i) t) :
    (∑ i', ∑ t', ∑ r' ∈ feasibleRoutes Q S (O i') (D i') t',
      pairShiftDir i t r₁ r₂ i' t' r' * routeCost dLink dCharger benefit f i' t' r') =
      routeCost dLink dCharger benefit f i t r₂ - routeCost dLink dCharger benefit f i t r₁ := by
  have hi : ∀ i' : Fin N, (∑ t', ∑ r' ∈ feasibleRoutes Q S (O i') (D i') t',
      pairShiftDir i t r₁ r₂ i' t' r' * routeCost dLink dCharger benefit f i' t' r') =
      if i' = i then
        routeCost dLink dCharger benefit f i t r₂ - routeCost dLink dCharger benefit f i t r₁
      else 0 := by
    intro i'; by_cases hii : i' = i
    · subst hii
      have ht : ∀ t' : AgentCategory, (∑ r' ∈ feasibleRoutes Q S (O i') (D i') t',
          pairShiftDir i' t r₁ r₂ i' t' r' * routeCost dLink dCharger benefit f i' t' r') =
          if t' = t then
            routeCost dLink dCharger benefit f i' t r₂ -
              routeCost dLink dCharger benefit f i' t r₁
          else 0 := by
        intro t'; by_cases htt : t' = t
        · subst htt
          have hr_eq : ∀ r' ∈ feasibleRoutes Q S (O i') (D i') t',
              pairShiftDir i' t' r₁ r₂ i' t' r' * routeCost dLink dCharger benefit f i' t' r' =
                (if r' = r₂ then routeCost dLink dCharger benefit f i' t' r₂ else 0) +
                  (if r' = r₁ then -routeCost dLink dCharger benefit f i' t' r₁ else 0) := by
            intro r' _; by_cases h2 : r' = r₂
            · subst h2; by_cases h1 : r' = r₁ <;> simp [h1]
            · by_cases h1 : r' = r₁
              · subst h1; simp [h2]
              · simp [h2, h1]
          rw [Finset.sum_congr rfl hr_eq, Finset.sum_add_distrib, Finset.sum_ite_eq' _ r₂,
            Finset.sum_ite_eq' _ r₁]
          simp [hr₁, hr₂, sub_eq_add_neg]
        · simp only [htt, ↓reduceIte]
          exact Finset.sum_eq_zero fun r' _ ↦ by simp [htt]
      simp [ht]
    · simp only [hii, ↓reduceIte]
      exact Finset.sum_eq_zero fun t' _ ↦ Finset.sum_eq_zero fun r' _ ↦ by simp [hii]
  simp [hi]

/-- **Potential minimizers are Wardrop equilibria**: if `f` is a feasible route flow minimizing
`extendedPotential dLink dCharger benefit` over all feasible route flows and all link and charger
delay functions are continuous on `[0, ∞)`, then `f` is a Wardrop equilibrium. -/
theorem isWardropEquilibrium_of_isMinOn
    {V : Type*} [DecidableEq V] {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hdLink_cont : ∀ ⦃u v : V⦄ (e : Q u v), ContinuousOn (dLink e) (Set.Ici 0))
    (hdCharger_cont : ∀ c : ↥S, ContinuousOn (dCharger c.1) (Set.Ici 0))
    (hf : IsFeasibleRouteFlow q f)
    (hmin : IsMinOn (extendedPotential dLink dCharger benefit) {g | IsFeasibleRouteFlow q g} f) :
    IsWardropEquilibrium dLink dCharger benefit f := by
  classical
  intro i t r₁ hr₁ r₂ hr₂ hpos
  rcases eq_or_ne r₁ r₂ with rfl | hne
  · exact le_rfl
  let dir := pairShiftDir i t r₁ r₂
  have hd_link : HasDerivAt
      (fun s : ℝ ↦ ∑ u, ∑ v, ∑ e : Q u v,
        ∫ x in (0 : ℝ)..(linkFlowOfRoute (f + s • dir) e), extendNonneg (dLink e) x)
      (∑ u, ∑ v, ∑ e : Q u v, dLink e (linkFlowOfRoute f e) * linkFlowOfRoute dir e) 0 := by
    refine HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ HasDerivAt.fun_sum fun e _ ↦ ?_
    have heq : (fun s : ℝ ↦ ∫ x in (0 : ℝ)..(linkFlowOfRoute (f + s • dir) e),
        extendNonneg (dLink e) x) =
        fun s : ℝ ↦ ∫ x in (0 : ℝ)..(linkFlowOfRoute f e + s * linkFlowOfRoute dir e),
          extendNonneg (dLink e) x := by
      funext s; rw [linkFlowOfRoute_add_apply, linkFlowOfRoute_smul_apply]
    rw [heq]
    exact hasDerivAt_integral_extendNonneg_affine (hdLink_cont e)
      (linkFlowOfRoute_nonneg hf.1 u v e) (linkFlowOfRoute dir e)
  have hd_charger : HasDerivAt
      (fun s : ℝ ↦ ∑ c : ↥S,
        ∫ x in (0 : ℝ)..(chargerFlowOfRoute (f + s • dir) c), extendNonneg (dCharger c.1) x)
      (∑ c : ↥S, dCharger c.1 (chargerFlowOfRoute f c) * chargerFlowOfRoute dir c) 0 := by
    refine HasDerivAt.fun_sum fun c _ ↦ ?_
    have heq : (fun s : ℝ ↦ ∫ x in (0 : ℝ)..(chargerFlowOfRoute (f + s • dir) c),
        extendNonneg (dCharger c.1) x) =
        fun s : ℝ ↦ ∫ x in (0 : ℝ)..(chargerFlowOfRoute f c + s * chargerFlowOfRoute dir c),
          extendNonneg (dCharger c.1) x := by
      funext s; rw [chargerFlowOfRoute_add, chargerFlowOfRoute_smul]
    rw [heq]
    exact hasDerivAt_integral_extendNonneg_affine (hdCharger_cont c)
      (chargerFlowOfRoute_nonneg hf.1 c) (chargerFlowOfRoute dir c)
  have hd_ben : HasDerivAt
      (fun s : ℝ ↦ ∑ c : ↥S, ∑ i' : Fin N,
        benefit i' * chargerFlowOfRouteByCat (f + s • dir) i' .F3 c)
      (∑ c : ↥S, ∑ i' : Fin N, benefit i' * chargerFlowOfRouteByCat dir i' .F3 c) 0 := by
    refine HasDerivAt.fun_sum fun c _ ↦ HasDerivAt.fun_sum fun i' _ ↦ ?_
    have heq : (fun s : ℝ ↦ benefit i' * chargerFlowOfRouteByCat (f + s • dir) i' .F3 c) =
        fun s : ℝ ↦ benefit i' * chargerFlowOfRouteByCat f i' .F3 c +
          s * (benefit i' * chargerFlowOfRouteByCat dir i' .F3 c) := by
      funext s; simp only [chargerFlowOfRouteByCat_add, chargerFlowOfRouteByCat_smul]; ring
    rw [heq]
    simpa using HasDerivAt.fun_add
      (hasDerivAt_const (0 : ℝ) (benefit i' * chargerFlowOfRouteByCat f i' .F3 c))
      ((hasDerivAt_id' (0 : ℝ)).mul_const (benefit i' * chargerFlowOfRouteByCat dir i' .F3 c))
  let ψ : ℝ → ℝ := fun s ↦ extendedPotentialAux dLink dCharger benefit (f + s • dir)
  have hd : HasDerivAt ψ
      (routeCost dLink dCharger benefit f i t r₂ -
        routeCost dLink dCharger benefit f i t r₁) 0 := by
    have hd0 := (hd_link.add hd_charger).sub hd_ben
    rw [directional_deriv_formula dLink dCharger benefit f dir,
      pair_shift_deriv_val dLink dCharger benefit f hr₁ hr₂] at hd0
    exact hd0
  have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ δ⁻¹ • (ψ (0 + δ) - ψ 0) := by
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    have hfeasδ := pair_shift_feasible hf hr₁ hr₂ hne hδ.1.le hδ.2.le
    have hle : extendedPotential dLink dCharger benefit f ≤
        extendedPotential dLink dCharger benefit (f + δ • dir) := hmin hfeasδ
    dsimp only [ψ]
    rw [zero_add, zero_smul, add_zero, extendedPotentialAux_eq dLink dCharger benefit hf.1,
      extendedPotentialAux_eq dLink dCharger benefit hfeasδ.1]
    exact smul_nonneg (inv_nonneg.mpr hδ.1.le) (sub_nonneg.mpr hle)
  linarith [ge_of_tendsto hd.tendsto_slope_zero_right hev]

/-- **Wardrop equilibria are potential minimizers**: whenever all road-link and charger delay
functions are monotone non-decreasing on `[0, ∞)`, every feasible Wardrop equilibrium `f`
minimizes `extendedPotential dLink dCharger benefit` over all feasible flows. -/
theorem isMinOn_of_isWardropEquilibrium
    {V : Type*} [DecidableEq V] {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hdCharger_mono : ∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0))
    (hf : IsFeasibleRouteFlow q f)
    (heq : IsWardropEquilibrium dLink dCharger benefit f) :
    IsMinOn (extendedPotential dLink dCharger benefit) {g | IsFeasibleRouteFlow q g} f := by
  intro g hg
  change extendedPotential dLink dCharger benefit f ≤ extendedPotential dLink dCharger benefit g
  have hfeas_g : IsFeasibleRouteFlow q g := hg
  have hdLink_int : ∀ ⦃u v : V⦄ (e : Q u v) (b : ℝ),
      0 ≤ b → IntervalIntegrable (dLink e) MeasureTheory.volume 0 b :=
    fun _ _ e b hb ↦ ((hdLink_mono e).mono
      (by rw [Set.uIcc_of_le hb]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hdCharger_int : ∀ (c : ↥S) (b : ℝ),
      0 ≤ b → IntervalIntegrable (dCharger c.1) MeasureTheory.volume 0 b :=
    fun c b hb ↦ ((hdCharger_mono c).mono
      (by rw [Set.uIcc_of_le hb]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hsub := directional_cost_le_potential_sub benefit hdLink_mono hdLink_int
    hdCharger_mono hdCharger_int hf.1 hfeas_g.1
  have hd_nonneg : 0 ≤ ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
      (g i t r - f i t r) * routeCost dLink dCharger benefit f i t r := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
    by_cases hpos_ex : ∃ r₀ ∈ feasibleRoutes Q S (O i) (D i) t, 0 < f i t r₀
    · obtain ⟨r₀, hr₀, hfr₀⟩ := hpos_ex
      have hterm : ∀ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (g i t r - f i t r) * routeCost dLink dCharger benefit f i t r₀ ≤
            (g i t r - f i t r) * routeCost dLink dCharger benefit f i t r := by
        intro r hr
        rcases eq_or_lt_of_le (hf.nonneg i t r) with hzero | hpos
        · rw [← hzero, sub_zero]
          exact mul_le_mul_of_nonneg_left (heq i t r₀ hr₀ r hr hfr₀) (hfeas_g.nonneg i t r)
        · have hcost_eq : routeCost dLink dCharger benefit f i t r =
              routeCost dLink dCharger benefit f i t r₀ :=
            le_antisymm (heq i t r hr r₀ hr₀ hpos) (heq i t r₀ hr₀ r hr hfr₀)
          rw [hcost_eq]
      have hsum_ge := Finset.sum_le_sum hterm
      have hsum_zero : (∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (g i t r - f i t r) * routeCost dLink dCharger benefit f i t r₀) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hfeas_g.sum_eq i t, hf.sum_eq i t, sub_self,
          zero_mul]
      linarith
    · push Not at hpos_ex
      have hf_zero : ∀ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r = 0 :=
        fun r hr ↦ le_antisymm (hpos_ex r hr) (hf.nonneg i t r)
      have hq_zero : q i t = 0 := (hf.sum_eq i t).symm.trans (Finset.sum_eq_zero hf_zero)
      have hg_zero : ∀ r ∈ feasibleRoutes Q S (O i) (D i) t, g i t r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hfeas_g.nonneg i t r).mp
          ((hfeas_g.sum_eq i t).trans hq_zero)
      refine le_of_eq (Finset.sum_eq_zero fun r hr ↦ ?_).symm
      simp [hf_zero r hr, hg_zero r hr]
  linarith

end OptimalityEquivalence

/-! ### Existence of Wardrop equilibrium -/

section Existence

private lemma continuous_finset_sum {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      convert (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) using 1
      ext x; exact Finset.sum_insert ha

private lemma continuousOn_finset_sum {X α : Type*} [TopologicalSpace X] {K : Set X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, ContinuousOn (f a) K) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      convert (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) using 1
      ext x; exact Finset.sum_insert ha

private lemma isWardropEquilibrium_of_isMinOn_monotone
    {V : Type*} [DecidableEq V] {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hdLink_cont : ∀ ⦃u v : V⦄ (e : Q u v), ContinuousOn (dLink e) (Set.Ici 0))
    (hdCharger_mono : ∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0))
    (hdCharger_cont : ∀ c : ↥S, ContinuousOn (dCharger c.1) (Set.Ici 0))
    (hf : IsFeasibleRouteFlow q f)
    (hmin : IsMinOn (extendedPotential dLink dCharger benefit) {g | IsFeasibleRouteFlow q g} f) :
    IsWardropEquilibrium dLink dCharger benefit f := by
  classical
  intro i t r₁ hr₁ r₂ hr₂ hpos
  rcases eq_or_ne r₁ r₂ with rfl | hne
  · exact le_rfl
  have hdLink_int : ∀ ⦃u v : V⦄ (e : Q u v) (b : ℝ),
      0 ≤ b → IntervalIntegrable (dLink e) MeasureTheory.volume 0 b :=
    fun _ _ e b hb ↦ (hdLink_cont e).mono Set.Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hb
  have hdCharger_int : ∀ (c : ↥S) (b : ℝ),
      0 ≤ b → IntervalIntegrable (dCharger c.1) MeasureTheory.volume 0 b :=
    fun c b hb ↦ (hdCharger_cont c).mono Set.Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hb
  let dir := pairShiftDir i t r₁ r₂
  let φ : ℝ → ℝ := fun δ ↦ routeCost dLink dCharger benefit (f + δ • dir) i t r₂ -
    routeCost dLink dCharger benefit (f + δ • dir) i t r₁
  have hcost_nonneg : ∀ δ ∈ Set.Ioo (0 : ℝ) (f i t r₁), 0 ≤ φ δ := by
    intro δ hδ
    have hfeasδ := pair_shift_feasible hf hr₁ hr₂ hne hδ.1.le hδ.2.le
    have hle : 0 ≤ extendedPotential dLink dCharger benefit (f + δ • dir) -
        extendedPotential dLink dCharger benefit f := sub_nonneg.mpr (hmin hfeasδ)
    have hsub := directional_cost_le_potential_sub benefit hdLink_mono hdLink_int
      hdCharger_mono hdCharger_int hfeasδ.1 hf.1
    have hdiff_eq : (∑ i', ∑ t', ∑ r' ∈ feasibleRoutes Q S (O i') (D i') t',
        (f i' t' r' - (f + δ • dir) i' t' r') *
          routeCost dLink dCharger benefit (f + δ • dir) i' t' r') = -δ * φ δ := by
      dsimp only [φ]
      rw [← pair_shift_deriv_val dLink dCharger benefit (f + δ • dir) hr₁ hr₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r' _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir]; ring
    rw [hdiff_eq] at hsub
    exact nonneg_of_mul_nonneg_right (by linarith) hδ.1
  have hcont_cost : ∀ r : Route Q S (O i) (D i),
      ContinuousOn (fun δ : ℝ ↦ routeCost dLink dCharger benefit (f + δ • dir) i t r)
        (Set.Icc 0 (f i t r₁)) := by
    intro r; simp only [routeCost_def]
    refine ((continuousOn_finset_sum _ fun u _ ↦ continuousOn_finset_sum _ fun v _ ↦
      continuousOn_finset_sum _ fun e _ ↦ continuousOn_const.mul ?_).add
      (continuousOn_finset_sum _ fun c _ ↦ continuousOn_const.mul ?_)).sub continuousOn_const
    · have hlin : Continuous (fun δ : ℝ ↦ linkFlowOfRoute f e + δ * linkFlowOfRoute dir e) := by
        fun_prop
      exact (hdLink_cont e).comp (hlin.congr fun δ ↦ by
          rw [linkFlowOfRoute_add_apply, linkFlowOfRoute_smul_apply]).continuousOn
        fun δ hδ ↦ linkFlowOfRoute_nonneg (pair_shift_feasible hf hr₁ hr₂ hne hδ.1 hδ.2).1 u v e
    · have hlin : Continuous (fun δ : ℝ ↦
          chargerFlowOfRoute f c + δ * chargerFlowOfRoute dir c) := by fun_prop
      exact (hdCharger_cont c).comp (hlin.congr fun δ ↦ by
          rw [chargerFlowOfRoute_add, chargerFlowOfRoute_smul]).continuousOn
        fun δ hδ ↦ chargerFlowOfRoute_nonneg (pair_shift_feasible hf hr₁ hr₂ hne hδ.1 hδ.2).1 c
  have hφ0 : φ 0 = routeCost dLink dCharger benefit f i t r₂ -
      routeCost dLink dCharger benefit f i t r₁ := by dsimp only [φ]; rw [zero_smul, add_zero]
  have htend : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hpos]
    have hcw := ((hcont_cost r₂).sub (hcont_cost r₁)).continuousWithinAt ⟨le_rfl, hpos.le⟩
    exact hcw.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ φ δ := by
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ; exact hcost_nonneg δ hδ
  linarith [hφ0 ▸ ge_of_tendsto htend hev]

private lemma exists_feasibleRouteFlow {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {q : Fin N → AgentCategory → ℝ} (hq_nonneg : ∀ i t, 0 ≤ q i t)
    (hq_nonempty : ∀ i t, 0 < q i t → (feasibleRoutes Q S (O i) (D i) t).Nonempty) :
    ∃ f : RouteFlow Q S O D, IsFeasibleRouteFlow q f := by
  classical
  let f : RouteFlow Q S O D := fun i t r ↦
    if h : 0 < q i t then if r = (hq_nonempty i t h).choose then q i t else 0 else 0
  refine ⟨f, (isFeasibleRouteFlow_iff q f).mpr ⟨fun i t r ↦ ?_, fun i t r hr ↦ ?_, fun i t ↦ ?_⟩⟩
  · dsimp only [f]; split_ifs <;> [exact hq_nonneg i t; exact le_rfl; exact le_rfl]
  · dsimp only [f]; split_ifs with h hchoose
    · exact False.elim (hr (hchoose ▸ (hq_nonempty i t h).choose_spec))
    · rfl
    · rfl
  · dsimp only [f]
    by_cases h : 0 < q i t
    · have hfun : (fun r ↦ if h' : 0 < q i t then
          if r = (hq_nonempty i t h').choose then q i t else 0 else 0) =
          fun r ↦ if r = (hq_nonempty i t h).choose then q i t else 0 := by
        funext r; split_ifs <;> rfl
      rw [hfun, Finset.sum_ite_eq' _ (hq_nonempty i t h).choose]
      split_ifs with hmem <;> [rfl; exact False.elim (hmem (hq_nonempty i t h).choose_spec)]
    · have hq0 : q i t = 0 := le_antisymm (not_lt.mp h) (hq_nonneg i t)
      have hfun : (fun r : Route Q S (O i) (D i) ↦ if h' : 0 < q i t then
          if r = (hq_nonempty i t h').choose then q i t else 0 else 0) = fun _ ↦ 0 := by
        funext r; split_ifs; rfl
      rw [hfun, Finset.sum_const_zero, hq0]

private lemma isCompact_feasibleRouteFlow {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {q : Fin N → AgentCategory → ℝ} (hq_nonneg : ∀ i t, 0 ≤ q i t) :
    IsCompact {f : RouteFlow Q S O D | IsFeasibleRouteFlow q f} := by
  let box : Set (RouteFlow Q S O D) :=
    {f | ∀ i, f i ∈ {g | ∀ t, g t ∈ {h | ∀ r, h r ∈ Set.Icc 0 (q i t)}}}
  have hbox : IsCompact box :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦
      isCompact_Icc
  have hsub : {f : RouteFlow Q S O D | IsFeasibleRouteFlow q f} ⊆ box := by
    intro f hf i t r
    refine ⟨hf.nonneg i t r, ?_⟩
    by_cases hr : r ∈ feasibleRoutes Q S (O i) (D i) t
    · exact (Finset.single_le_sum (fun r' _ ↦ hf.nonneg i t r') hr).trans_eq (hf.sum_eq i t)
    · rw [hf.eq_zero_of_notMem i t hr]; exact hq_nonneg i t
  have hproj : ∀ (i : Fin N) (t : AgentCategory) (r : Route Q S (O i) (D i)),
      Continuous (fun f : RouteFlow Q S O D ↦ f i t r) := fun i t r ↦ by fun_prop
  have hclosed : IsClosed {f : RouteFlow Q S O D | IsFeasibleRouteFlow q f} := by
    have heq : {f : RouteFlow Q S O D | IsFeasibleRouteFlow q f} =
        ((⋂ (i : Fin N) (t : AgentCategory) (r : Route Q S (O i) (D i)),
          {f : RouteFlow Q S O D | 0 ≤ f i t r}) ∩
        (⋂ (i : Fin N) (t : AgentCategory) (r : Route Q S (O i) (D i))
          (_ : r ∉ feasibleRoutes Q S (O i) (D i) t), {f : RouteFlow Q S O D | f i t r = 0})) ∩
        (⋂ (i : Fin N) (t : AgentCategory),
          {f : RouteFlow Q S O D | ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r = q i t}) := by
      ext f
      simp only [Set.mem_ofPred_eq, isFeasibleRouteFlow_iff, Set.mem_inter_iff, Set.mem_iInter,
        and_assoc]
    rw [heq]
    refine ((isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ isClosed_iInter fun r ↦ ?_).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ isClosed_iInter fun r ↦
        isClosed_iInter fun _ ↦ ?_)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ ?_)
    · exact isClosed_le continuous_const (hproj i t r)
    · exact isClosed_eq (hproj i t r) continuous_const
    · exact isClosed_eq (continuous_finset_sum _ fun r _ ↦ hproj i t r) continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

private lemma continuousOn_extendedPotential {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} (benefit : Fin N → ℝ)
    (hdLink_cont : ∀ ⦃u v : V⦄ (e : Q u v), ContinuousOn (dLink e) (Set.Ici 0))
    (hdCharger_cont : ∀ c : ↥S, ContinuousOn (dCharger c.1) (Set.Ici 0))
    (q : Fin N → AgentCategory → ℝ) :
    ContinuousOn (extendedPotential dLink dCharger benefit)
      {f : RouteFlow Q S O D | IsFeasibleRouteFlow q f} := by
  have hproj : ∀ (i : Fin N) (t : AgentCategory) (r : Route Q S (O i) (D i)),
      Continuous (fun f : RouteFlow Q S O D ↦ f i t r) := fun i t r ↦ by fun_prop
  have hlink_cont : ∀ {u v : V} (e : Q u v),
      Continuous (fun f : RouteFlow Q S O D ↦ linkFlowOfRoute f e) := by
    intro u v e; simp only [linkFlowOfRoute_apply]
    exact continuous_finset_sum _ fun i _ ↦ continuous_finset_sum _ fun t _ ↦
      continuous_finset_sum _ fun r _ ↦ (hproj i t r).mul continuous_const
  have hcharger_cat_cont : ∀ (i : Fin N) (t : AgentCategory) (c : ↥S),
      Continuous (fun f : RouteFlow Q S O D ↦ chargerFlowOfRouteByCat f i t c) := by
    intro i t c; simp only [chargerFlowOfRouteByCat_def]
    exact continuous_finset_sum _ fun r _ ↦ (hproj i t r).mul continuous_const
  have hcharger_cont : ∀ c : ↥S,
      Continuous (fun f : RouteFlow Q S O D ↦ chargerFlowOfRoute f c) := by
    intro c; simp only [chargerFlowOfRoute_def]
    exact continuous_finset_sum _ fun i _ ↦ continuous_finset_sum _ fun t _ ↦
      hcharger_cat_cont i t c
  have haux_cont :
      Continuous (extendedPotentialAux (Q := Q) (S := S) (O := O) (D := D)
        dLink dCharger benefit) := by
    unfold extendedPotentialAux
    refine ((continuous_finset_sum _ fun u _ ↦ continuous_finset_sum _ fun v _ ↦
      continuous_finset_sum _ fun e _ ↦ ?_).add
      (continuous_finset_sum _ fun c _ ↦ ?_)).sub
      (continuous_finset_sum _ fun c _ ↦ continuous_finset_sum _ fun i _ ↦
        continuous_const.mul (hcharger_cat_cont i .F3 c))
    · exact (intervalIntegral.differentiable_integral_of_continuous
        (continuous_extendNonneg (hdLink_cont e))).continuous.comp (hlink_cont e)
    · exact (intervalIntegral.differentiable_integral_of_continuous
        (continuous_extendNonneg (hdCharger_cont c))).continuous.comp (hcharger_cont c)
  exact haux_cont.continuousOn.congr fun f hf ↦
    (extendedPotentialAux_eq dLink dCharger benefit hf.1).symm

/-- **Existence of Wardrop equilibrium**: under monotone non-decreasing, continuous link and
charger delay functions on `[0, ∞)` and nonnegative demands `q` with nonempty feasible route sets
whenever demand is positive, there exists a feasible route flow `f` that is a Wardrop equilibrium.
-/
theorem exists_wardropEquilibrium
    {V : Type*} [DecidableEq V] {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} (benefit : Fin N → ℝ)
    {q : Fin N → AgentCategory → ℝ}
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hdLink_cont : ∀ ⦃u v : V⦄ (e : Q u v), ContinuousOn (dLink e) (Set.Ici 0))
    (hdCharger_mono : ∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0))
    (hdCharger_cont : ∀ c : ↥S, ContinuousOn (dCharger c.1) (Set.Ici 0))
    (hq_nonneg : ∀ i t, 0 ≤ q i t)
    (hq_nonempty : ∀ i t, 0 < q i t → (feasibleRoutes Q S (O i) (D i) t).Nonempty) :
    ∃ f : RouteFlow Q S O D,
      IsFeasibleRouteFlow q f ∧ IsWardropEquilibrium dLink dCharger benefit f := by
  obtain ⟨f₀, hf₀⟩ := exists_feasibleRouteFlow hq_nonneg hq_nonempty
  obtain ⟨f, hf_feas, hf_min⟩ := (isCompact_feasibleRouteFlow hq_nonneg).exists_isMinOn
    ⟨f₀, hf₀⟩ (continuousOn_extendedPotential benefit hdLink_cont hdCharger_cont q)
  exact ⟨f, hf_feas, isWardropEquilibrium_of_isMinOn_monotone
    hdLink_mono hdLink_cont hdCharger_mono hdCharger_cont hf_feas hf_min⟩

end Existence

end Papers.arxiv_2512_12081
