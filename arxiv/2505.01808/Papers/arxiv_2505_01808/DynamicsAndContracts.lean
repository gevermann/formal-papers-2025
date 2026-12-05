module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Vassos, Richard Lusby, Pierre Pinson,
   "Integrated optimization of operations and capacity planning under uncertainty for drayage
   procurement in container logistics", arXiv:2505.01808 (v1), https://arxiv.org/abs/2505.01808v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# System Dynamics, Portfolio Contracts, and Holding Costs for Drayage Procurement

This module formalizes the foundational state-space, exogenous-history, transition-dynamics,
portfolio-contract, and holding/backorder-cost structures for the drayage procurement problem.

## Main declarations

- `DrayageProcurement.State`: inventory state vector `(S_i : i ∈ I, S_j : j ∈ J)` equipped with its
  `ℝ`-vector-space structure and linear equivalence `stateEquivProd` to `(I → ℝ) × (J → ℝ)`.
- `DrayageProcurement.FlowRealization`: exogenous container inflows `Q_t` and outflows `D_t`.
- `DrayageProcurement.ExogHistory`, `DrayageProcurement.historyPrefix`, and
  `DrayageProcurement.historyEquivFun`: recursive `t`-fold exogenous history `\Phi_t` and its
  canonical equivalence with `Fin t → Z`.
- `DrayageProcurement.laneAllocationTotal`, `DrayageProcurement.nextState`,
  `DrayageProcurement.totalInventory`, `DrayageProcurement.totalInventory_nextState`, and
  `DrayageProcurement.nextState_convex_comb`: deterministic transition dynamics, total inventory
  conservation, and affine linearity in `(s, a)`.
- `DrayageProcurement.diracTransitionKernel` and `DrayageProcurement.integral_dirac_nextState`:
  discrete and measure-theoretic Dirac transition laws.
- `DrayageProcurement.PortfolioContract`, `DrayageProcurement.IsCompleteCover`, and
  `DrayageProcurement.linearReservationCost`: carrier option/portfolio contracts and linear
  capacity reservation costs with convexity and spot-carrier vanishing properties.
- `DrayageProcurement.posPart`, `DrayageProcurement.negPart`,
  `DrayageProcurement.linearEntryHolding`, `DrayageProcurement.piecewiseExitHolding`,
  `DrayageProcurement.totalHoldingCost`, and `DrayageProcurement.standardHoldingCost`: convex
  entry holding and exit holding/backorder cost functions, together with the non-monotonicity
  counterexample `DrayageProcurement.piecewiseExitHolding_not_monotone` for positive backorder
  costs.

## Source correspondence

Formalizes Section 3.1, Section 3.1.2,
Section 4.1, and Section 4.2 of
`draft.tex` (`arXiv:2505.01808v1`).

## Formalization Notes

In Section 4.1, the text describes the exit-point holding and backorder
cost `h_j(S_{j,t})` as "a convex and non-decreasing function of S_{j,t}", and immediately gives
the Boujemaa et al. specification `h_j(S_{j,t}) = CD_j S_{j,t}^+ + CB_j S_{j,t}^-` with
`CD_j > 0` and `CB_j > 0`. Whenever `CB_j > 0`, this piecewise-linear function is convex and
nonnegative but strictly decreasing on `(-∞, 0]`, hence not monotone non-decreasing on `ℝ`
(proved in `DrayageProcurement.piecewiseExitHolding_not_monotone`).
-/

public section

namespace Papers.arxiv_2505_01808.DrayageProcurement

/-! ### System state and vector-space structure -/

/-- Container inventory state `S_t = (S_{i,t} : i ∈ I, S_{j,t} : j ∈ J)` recording stock levels at
entry points `I` and exit points `J`. -/
@[ext]
structure State (I J : Type*) where
  /-- Container inventory at each entry location. -/
  entry : I → ℝ
  /-- Container inventory (positive) or backorder (negative) at each exit location. -/
  exit : J → ℝ

section StateAlgebra

variable {I J : Type*}

/-- Componentwise zero inventory state. -/
instance instZeroState : Zero (State I J) where
  zero := ⟨0, 0⟩

/-- Componentwise addition of inventory states. -/
instance instAddState : Add (State I J) where
  add s₁ s₂ := ⟨s₁.entry + s₂.entry, s₁.exit + s₂.exit⟩

/-- Componentwise negation of an inventory state. -/
instance instNegState : Neg (State I J) where
  neg s := ⟨-s.entry, -s.exit⟩

/-- Componentwise subtraction of inventory states. -/
instance instSubState : Sub (State I J) where
  sub s₁ s₂ := ⟨s₁.entry - s₂.entry, s₁.exit - s₂.exit⟩

/-- Componentwise real scalar multiplication on inventory states. -/
instance instSMulRealState : SMul ℝ (State I J) where
  smul c s := ⟨c • s.entry, c • s.exit⟩

@[simp]
theorem zero_entry (i : I) : (0 : State I J).entry i = 0 := by rfl

@[simp]
theorem zero_exit (j : J) : (0 : State I J).exit j = 0 := by rfl

@[simp]
theorem add_entry (s₁ s₂ : State I J) (i : I) :
    (s₁ + s₂).entry i = s₁.entry i + s₂.entry i := by rfl

@[simp]
theorem add_exit (s₁ s₂ : State I J) (j : J) :
    (s₁ + s₂).exit j = s₁.exit j + s₂.exit j := by rfl

@[simp]
theorem neg_entry (s : State I J) (i : I) : (-s).entry i = -s.entry i := by rfl

@[simp]
theorem neg_exit (s : State I J) (j : J) : (-s).exit j = -s.exit j := by rfl

@[simp]
theorem sub_entry (s₁ s₂ : State I J) (i : I) :
    (s₁ - s₂).entry i = s₁.entry i - s₂.entry i := by rfl

@[simp]
theorem sub_exit (s₁ s₂ : State I J) (j : J) :
    (s₁ - s₂).exit j = s₁.exit j - s₂.exit j := by rfl

@[simp]
theorem smul_entry (c : ℝ) (s : State I J) (i : I) :
    (c • s).entry i = c * s.entry i := by rfl

@[simp]
theorem smul_exit (c : ℝ) (s : State I J) (j : J) :
    (c • s).exit j = c * s.exit j := by rfl

/-- Additive commutative group structure on `State I J`. -/
instance instAddCommGroupState : AddCommGroup (State I J) where
  add_assoc a b c := by ext i <;> simp [add_assoc]
  zero_add a := by ext i <;> simp
  add_zero a := by ext i <;> simp
  add_comm a b := by ext i <;> simp [add_comm]
  sub_eq_add_neg a b := by ext i <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext i <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector-space structure on `State I J`. -/
instance instModuleRealState : Module ℝ (State I J) where
  one_smul a := by ext i <;> simp
  mul_smul c d a := by ext i <;> simp [mul_assoc]
  smul_zero c := by ext i <;> simp
  smul_add c a b := by ext i <;> simp [mul_add]
  add_smul c d a := by ext i <;> simp [add_mul]
  zero_smul a := by ext i <;> simp

/-- Canonical `ℝ`-linear equivalence identifying `State I J` with `(I → ℝ) × (J → ℝ)`. -/
def stateEquivProd : State I J ≃ₗ[ℝ] (I → ℝ) × (J → ℝ) where
  toFun s := (s.entry, s.exit)
  invFun p := ⟨p.1, p.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by cases p; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem stateEquivProd_apply (s : State I J) :
    stateEquivProd s = (s.entry, s.exit) := by
  rfl

@[simp]
theorem stateEquivProd_symm_apply (p : (I → ℝ) × (J → ℝ)) :
    stateEquivProd.symm p = ⟨p.1, p.2⟩ := by
  rfl

/-- Canonical Borel measurable space on `State I J` induced from `(I → ℝ) × (J → ℝ)`. -/
instance instMeasurableSpaceState : MeasurableSpace (State I J) :=
  MeasurableSpace.comap (fun s : State I J ↦ (s.entry, s.exit)) inferInstance

/-- Singletons are measurable in `State I J` for countable index sets `I` and `J`. -/
instance instMeasurableSingletonClassState [Countable I] [Countable J] :
    MeasurableSingletonClass (State I J) where
  measurableSet_singleton s := by
    have hinj : Function.Injective (fun x : State I J ↦ (x.entry, x.exit)) := by
      intro x y h
      cases x; cases y
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have hpre :
        (fun x : State I J ↦ (x.entry, x.exit)) ⁻¹' {(s.entry, s.exit)} = {s} := by
      ext x
      simp [hinj.eq_iff]
    rw [← hpre]
    exact ⟨{(s.entry, s.exit)}, measurableSet_singleton _, rfl⟩

end StateAlgebra

/-! ### Exogenous flow realizations and recursive histories -/

/-- Exogenous container flow realization `Z_t = (Q_t, D_t)` consisting of entry inflows `Q_t`
and exit outflows `D_t`. -/
@[ext]
structure FlowRealization (I J : Type*) where
  /-- Container inflows arriving at each entry point. -/
  inflow : I → ℝ
  /-- Container outflows departing from each exit point. -/
  outflow : J → ℝ

/-- Recursive `t`-fold exogenous history space `\mathcal{Z}^t` defined by
`\mathcal{Z}^0 = \{\emptyset\}` and `\mathcal{Z}^{t+1} = \mathcal{Z}^t \times \mathcal{Z}`. -/
@[expose]
def ExogHistory (Z : Type*) : ℕ → Type _
  | 0 => PUnit
  | t + 1 => ExogHistory Z t × Z

/-- Recursively builds the exogenous history `\Phi_t = (\Phi_{t-1}, Z_t)` from a length-`t`
sequence of realizations `z : Fin t → Z`. -/
def historyPrefix {Z : Type*} : ∀ {t : ℕ}, (Fin t → Z) → ExogHistory Z t
  | 0, _ => PUnit.unit
  | _ + 1, z => (historyPrefix (fun k ↦ z k.castSucc), z (Fin.last _))

/-- Extracts a length-`t` realization sequence `Fin t → Z` from a recursive history
`h : ExogHistory Z t`. -/
def historyToFun {Z : Type*} : ∀ {t : ℕ}, ExogHistory Z t → (Fin t → Z)
  | 0, _ => Fin.elim0
  | _ + 1, (h, z) => Fin.snoc (historyToFun h) z

theorem historyPrefix_zero {Z : Type*} (z : Fin 0 → Z) :
    historyPrefix z = PUnit.unit := by
  rfl

theorem historyPrefix_succ {Z : Type*} {t : ℕ} (z : Fin (t + 1) → Z) :
    historyPrefix z = (historyPrefix (fun k ↦ z k.castSucc), z (Fin.last t)) := by
  rfl

theorem historyToFun_zero {Z : Type*} (h : ExogHistory Z 0) :
    historyToFun h = Fin.elim0 := by
  rfl

theorem historyToFun_succ {Z : Type*} {t : ℕ} (h : ExogHistory Z t) (z : Z) :
    historyToFun (t := t + 1) (h, z) = Fin.snoc (historyToFun h) z := by
  rfl

private theorem historyPrefix_historyToFun {Z : Type*} :
    ∀ {t : ℕ} (h : ExogHistory Z t), historyPrefix (historyToFun h) = h
  | 0, PUnit.unit => rfl
  | t + 1, (h, z) => by
    rw [historyToFun_succ, historyPrefix_succ]
    refine Prod.ext ?_ ?_
    · simp only [Fin.snoc_castSucc]
      exact historyPrefix_historyToFun h
    · simp only [Fin.snoc_last]

private theorem historyToFun_historyPrefix {Z : Type*} :
    ∀ {t : ℕ} (z : Fin t → Z), historyToFun (historyPrefix z) = z
  | 0, z => funext fun i ↦ Fin.elim0 i
  | t + 1, z => by
    rw [historyPrefix_succ, historyToFun_succ, historyToFun_historyPrefix]
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro k
      simp [Fin.snoc_castSucc]

/-- Canonical equivalence between the recursive history space `ExogHistory Z t` and length-`t`
sequences `Fin t → Z`. -/
def historyEquivFun (Z : Type*) (t : ℕ) : ExogHistory Z t ≃ (Fin t → Z) where
  toFun := historyToFun
  invFun := historyPrefix
  left_inv := historyPrefix_historyToFun
  right_inv := historyToFun_historyPrefix

@[simp]
theorem historyEquivFun_apply {Z : Type*} {t : ℕ} (h : ExogHistory Z t) :
    historyEquivFun Z t h = historyToFun h := by
  rfl

@[simp]
theorem historyEquivFun_symm_apply {Z : Type*} {t : ℕ} (z : Fin t → Z) :
    (historyEquivFun Z t).symm z = historyPrefix z := by
  rfl

/-! ### Lane allocation and deterministic transition dynamics -/

section Dynamics

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Total drayage volume `∑_{(i,j)} a_{i,j}` transported across all lanes. -/
def laneAllocationTotal (a : I × J → ℝ) : ℝ :=
  ∑ p : I × J, a p

theorem laneAllocationTotal_def (a : I × J → ℝ) :
    laneAllocationTotal a = ∑ p : I × J, a p := by
  rfl

@[simp]
theorem laneAllocationTotal_zero :
    laneAllocationTotal (0 : I × J → ℝ) = 0 := by
  simp [laneAllocationTotal]

@[simp]
theorem laneAllocationTotal_add (a b : I × J → ℝ) :
    laneAllocationTotal (a + b) = laneAllocationTotal a + laneAllocationTotal b := by
  simp [laneAllocationTotal, Finset.sum_add_distrib]

@[simp]
theorem laneAllocationTotal_smul (c : ℝ) (a : I × J → ℝ) :
    laneAllocationTotal (c • a) = c * laneAllocationTotal a := by
  simp [laneAllocationTotal, Finset.mul_sum]

/-- Total container inventory across all entry and exit locations. -/
def totalInventory (s : State I J) : ℝ :=
  (∑ i : I, s.entry i) + (∑ j : J, s.exit j)

theorem totalInventory_def (s : State I J) :
    totalInventory s = (∑ i : I, s.entry i) + (∑ j : J, s.exit j) := by
  rfl

@[simp]
theorem totalInventory_zero : totalInventory (0 : State I J) = 0 := by
  simp [totalInventory]

@[simp]
theorem totalInventory_add (s₁ s₂ : State I J) :
    totalInventory (s₁ + s₂) = totalInventory s₁ + totalInventory s₂ := by
  simp only [totalInventory, add_entry, add_exit, Finset.sum_add_distrib]
  ring

@[simp]
theorem totalInventory_smul (c : ℝ) (s : State I J) :
    totalInventory (c • s) = c * totalInventory s := by
  simp only [totalInventory, smul_entry, smul_exit, ← Finset.mul_sum]
  ring

/-- Deterministic state transition `f_{S,t}(s, a, z)` updating entry inventories by
`s.entry i - ∑_j a (i, j) + z.inflow i` and exit inventories by
`s.exit j + ∑_i a (i, j) - z.outflow j`. -/
def nextState (s : State I J) (a : I × J → ℝ) (z : FlowRealization I J) : State I J where
  entry i := s.entry i - ∑ j : J, a (i, j) + z.inflow i
  exit j := s.exit j + ∑ i : I, a (i, j) - z.outflow j

@[simp]
theorem nextState_entry (s : State I J) (a : I × J → ℝ) (z : FlowRealization I J) (i : I) :
    (nextState s a z).entry i = s.entry i - ∑ j : J, a (i, j) + z.inflow i := by
  rfl

@[simp]
theorem nextState_exit (s : State I J) (a : I × J → ℝ) (z : FlowRealization I J) (j : J) :
    (nextState s a z).exit j = s.exit j + ∑ i : I, a (i, j) - z.outflow j := by
  rfl

/-- Total container inventory conservation under `nextState`: internal drayage transfers cancel
exactly, so total inventory changes only by net exogenous inflow minus outflow. -/
theorem totalInventory_nextState (s : State I J) (a : I × J → ℝ) (z : FlowRealization I J) :
    totalInventory (nextState s a z) =
      totalInventory s + (∑ i : I, z.inflow i) - (∑ j : J, z.outflow j) := by
  simp only [totalInventory, nextState_entry, nextState_exit, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hswap : ∑ i : I, ∑ j : J, a (i, j) = ∑ j : J, ∑ i : I, a (i, j) := Finset.sum_comm
  linarith

/-- Affine linearity of `nextState` in `(s, a)`: for fixed exogenous realization `z` and scalars
`u + v = 1`, `nextState` commutes with affine combinations of `(s, a)`. -/
theorem nextState_convex_comb (s₁ s₂ : State I J) (a₁ a₂ : I × J → ℝ)
    (z : FlowRealization I J) {u v : ℝ} (huv : u + v = 1) :
    nextState (u • s₁ + v • s₂) (u • a₁ + v • a₂) z =
      u • nextState s₁ a₁ z + v • nextState s₂ a₂ z := by
  ext i
  · simp only [nextState_entry, add_entry, smul_entry, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hz : z.inflow i = (u + v) * z.inflow i := by rw [huv, one_mul]
    linarith
  · simp only [nextState_exit, add_exit, smul_exit, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hz : z.outflow i = (u + v) * z.outflow i := by rw [huv, one_mul]
    linarith

/-- Measure-theoretic Dirac expectation for the deterministic transition kernel
`p_t(s' | s, a) = δ_{nextState s a z}(s')`. -/
theorem integral_dirac_nextState [MeasurableSpace (State I J)]
    [MeasurableSingletonClass (State I J)]
    (f : State I J → ℝ) (s : State I J) (a : I × J → ℝ) (z : FlowRealization I J) :
    ∫ s', f s' ∂(MeasureTheory.Measure.dirac (nextState s a z)) = f (nextState s a z) :=
  MeasureTheory.integral_dirac f (nextState s a z)

end Dynamics

section DiracKernel

/-- Discrete Dirac transition kernel assigning mass `1` to `next` and `0` to every other state. -/
def diracTransitionKernel {S : Type*} [DecidableEq S] (next : S) (s' : S) : ℝ :=
  if s' = next then 1 else 0

theorem diracTransitionKernel_def {S : Type*} [DecidableEq S] (next s' : S) :
    diracTransitionKernel next s' = if s' = next then 1 else 0 := by
  rfl

@[simp]
theorem diracTransitionKernel_self {S : Type*} [DecidableEq S] (next : S) :
    diracTransitionKernel next next = 1 := by
  simp [diracTransitionKernel]

theorem diracTransitionKernel_of_ne {S : Type*} [DecidableEq S] {next s' : S} (h : s' ≠ next) :
    diracTransitionKernel next s' = 0 := by
  simp [diracTransitionKernel, h]

/-- Nonnegativity of the discrete Dirac transition kernel. -/
theorem diracTransitionKernel_nonneg {S : Type*} [DecidableEq S] (next s' : S) :
    0 ≤ diracTransitionKernel next s' := by
  by_cases h : s' = next <;> simp [diracTransitionKernel, h]

/-- Expectation of any function `f` against the discrete Dirac transition kernel evaluates `f` at
the deterministic next state `next`. -/
@[simp]
theorem sum_diracTransitionKernel_mul {S : Type*} [Fintype S] [DecidableEq S]
    (next : S) (f : S → ℝ) :
    ∑ s' : S, diracTransitionKernel next s' * f s' = f next := by
  simp [diracTransitionKernel]

/-- The discrete Dirac transition kernel sums to `1` over any finite state space. -/
@[simp]
theorem diracTransitionKernel_sum_eq_one {S : Type*} [Fintype S] [DecidableEq S] (next : S) :
    ∑ s' : S, diracTransitionKernel next s' = 1 := by
  simp [diracTransitionKernel]

end DiracKernel

/-! ### Portfolio contracts and linear reservation costs -/

/-- Portfolio contract combining strategic option contracts and spot-market sources across a
planning horizon of length `τ`. Each source `k : K` serves a finite set of lanes `lanes k`, may be
designated as a spot carrier (`isSpot k`), has a per-period capacity reservation premium function
`premium k t : ℝ → ℝ`, and has per-period lane execution costs `execCost k t : I × J → ℝ`. -/
@[ext]
structure PortfolioContract (I J K : Type*) (τ : ℕ) where
  /-- Set of lanes `(i, j)` served by carrier source `k`. -/
  lanes : K → Finset (I × J)
  /-- Predicate identifying spot-market carrier sources (`k ∈ CO`). -/
  isSpot : K → Prop
  /-- Capacity reservation premium function `v_t^k : ℝ → ℝ` for carrier `k` at period `t`. -/
  premium : K → Fin τ → ℝ → ℝ
  /-- Lane execution cost `w_{i,j,t}^k` for carrier `k` at period `t` on lane `(i, j)`. -/
  execCost : K → Fin τ → I × J → ℝ

/-- Complete lane coverage condition `\bigcup_k \mathcal{L}(k) = I \times J`: every lane is served
by at least one carrier source in the portfolio contract. -/
def IsCompleteCover {I J K : Type*} {τ : ℕ} (c : PortfolioContract I J K τ) : Prop :=
  ∀ p : I × J, ∃ k : K, p ∈ c.lanes k

@[simp]
theorem isCompleteCover_iff {I J K : Type*} {τ : ℕ} (c : PortfolioContract I J K τ) :
    IsCompleteCover c ↔ ∀ p : I × J, ∃ k : K, p ∈ c.lanes k := by rfl

section ReservationCost

variable {K : Type*} [Fintype K] {τ : ℕ}

/-- Linear capacity reservation cost `v(x) = ∑_{t ∈ Fin τ} ∑_{k ∈ K} v_t^k x_t^k`. -/
def linearReservationCost (v : K → Fin τ → ℝ) (x : K → Fin τ → ℝ) : ℝ :=
  ∑ t : Fin τ, ∑ k : K, v k t * x k t

theorem linearReservationCost_def (v x : K → Fin τ → ℝ) :
    linearReservationCost v x = ∑ t : Fin τ, ∑ k : K, v k t * x k t := by
  rfl

@[simp]
theorem linearReservationCost_zero (v : K → Fin τ → ℝ) :
    linearReservationCost v 0 = 0 := by
  simp [linearReservationCost]

@[simp]
theorem linearReservationCost_add (v x y : K → Fin τ → ℝ) :
    linearReservationCost v (x + y) =
      linearReservationCost v x + linearReservationCost v y := by
  simp only [linearReservationCost, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
theorem linearReservationCost_smul (v : K → Fin τ → ℝ) (c : ℝ) (x : K → Fin τ → ℝ) :
    linearReservationCost v (c • x) = c * linearReservationCost v x := by
  simp only [linearReservationCost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Nonnegativity of `linearReservationCost` when unit premiums and reserved capacities are
nonnegative. -/
theorem linearReservationCost_nonneg {v x : K → Fin τ → ℝ}
    (hv : ∀ k t, 0 ≤ v k t) (hx : ∀ k t, 0 ≤ x k t) :
    0 ≤ linearReservationCost v x := by
  unfold linearReservationCost
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv k t) (hx k t)

/-- Convexity of the linear capacity reservation cost `x ↦ linearReservationCost v x` on any
convex feasible capacity set `X`. -/
theorem convexOn_linearReservationCost (v : K → Fin τ → ℝ)
    {X : Set (K → Fin τ → ℝ)} (hX : Convex ℝ X) :
    ConvexOn ℝ X (linearReservationCost v) := by
  refine ⟨hX, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [linearReservationCost_add, linearReservationCost_smul, smul_eq_mul, le_refl]

/-- Spot-market carriers incur zero reservation premium: if `v k t = 0` for every spot carrier
`k`, then modifying capacities only on spot carriers leaves `linearReservationCost` unchanged
(equivalently, `linearReservationCost v x = 0` whenever `x` is supported on spot carriers). -/
theorem linearReservationCost_spot_zero {I J : Type*} (c : PortfolioContract I J K τ)
    {v x : K → Fin τ → ℝ}
    (hspot_v : ∀ k, c.isSpot k → ∀ t, v k t = 0)
    (hsupp_x : ∀ k, ¬ c.isSpot k → ∀ t, x k t = 0) :
    linearReservationCost v x = 0 := by
  unfold linearReservationCost
  refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : c.isSpot k
  · simp [hspot_v k hk t]
  · simp [hsupp_x k hk t]

end ReservationCost

/-! ### Positive/negative parts and holding/backorder costs -/

/-- Positive part `x⁺ = max x 0` used for positive exit-hub inventory. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Negative part `x⁻ = -min x 0` used for exit-hub backorders. -/
def negPart (x : ℝ) : ℝ := -min x 0

theorem posPart_def (x : ℝ) : posPart x = max x 0 := by
  rfl

theorem negPart_def (x : ℝ) : negPart x = -min x 0 := by
  rfl

theorem posPart_zero : posPart 0 = 0 := by
  simp [posPart]

theorem negPart_zero : negPart 0 = 0 := by
  simp [negPart]

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := by
  exact le_max_right x 0

theorem negPart_nonneg (x : ℝ) : 0 ≤ negPart x := by
  simp [negPart]

theorem negPart_eq_max (x : ℝ) : negPart x = max (-x) 0 := by
  rw [negPart_def]
  rcases le_total x 0 with hx | hx
  · rw [min_eq_left hx, max_eq_left (neg_nonneg.mpr hx)]
  · rw [min_eq_right hx, max_eq_right (neg_nonpos.mpr hx), neg_zero]

theorem posPart_sub_negPart (x : ℝ) : posPart x - negPart x = x := by
  unfold posPart negPart
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, min_eq_left hx]
    ring
  · rw [max_eq_left hx, min_eq_right hx]
    ring

@[simp]
theorem posPart_eq_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x :=
  max_eq_left hx

@[simp]
theorem negPart_eq_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 := by
  simp [negPart, min_eq_right hx]

@[simp]
theorem posPart_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 :=
  max_eq_right hx

@[simp]
theorem negPart_eq_neg_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = -x := by
  simp [negPart, min_eq_left hx]

/-- Convexity of the positive part `x ↦ max x 0` on `ℝ`. -/
theorem convexOn_posPart : ConvexOn ℝ Set.univ posPart := by
  have h : posPart = (id : ℝ → ℝ) ⊔ fun _ ↦ (0 : ℝ) := funext fun _ ↦ rfl
  rw [h]
  exact (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)

/-- Convexity of the negative part `x ↦ -min x 0 = max (-x) 0` on `ℝ`. -/
theorem convexOn_negPart : ConvexOn ℝ Set.univ negPart := by
  have h : negPart = (fun x : ℝ ↦ -x) ⊔ fun _ ↦ (0 : ℝ) := funext negPart_eq_max
  rw [h]
  have hneg : ConvexOn ℝ Set.univ (fun x : ℝ ↦ -x) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  exact hneg.sup (convexOn_const 0 convex_univ)

/-- Linear entry-point holding cost `h_i(s) = CW_i * s`. -/
def linearEntryHolding (cw s : ℝ) : ℝ := cw * s

theorem linearEntryHolding_def (cw s : ℝ) : linearEntryHolding cw s = cw * s := by
  rfl

@[simp]
theorem linearEntryHolding_zero (cw : ℝ) : linearEntryHolding cw 0 = 0 := by
  simp [linearEntryHolding]

/-- Convexity of the linear entry-point holding cost `s ↦ cw * s` on `ℝ`. -/
theorem convexOn_linearEntryHolding (cw : ℝ) :
    ConvexOn ℝ Set.univ (linearEntryHolding cw) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [linearEntryHolding, smul_eq_mul]
  linarith

/-- Piecewise-linear exit-point holding and backorder cost `h_j(s) = CD_j s⁺ + CB_j s⁻`. -/
def piecewiseExitHolding (cd cb s : ℝ) : ℝ :=
  cd * posPart s + cb * negPart s

theorem piecewiseExitHolding_def (cd cb s : ℝ) :
    piecewiseExitHolding cd cb s = cd * posPart s + cb * negPart s := by
  rfl

@[simp]
theorem piecewiseExitHolding_zero (cd cb : ℝ) :
    piecewiseExitHolding cd cb 0 = 0 := by
  simp [piecewiseExitHolding]

/-- Nonnegativity of `piecewiseExitHolding` for nonnegative unit holding and backorder rates. -/
theorem piecewiseExitHolding_nonneg {cd cb : ℝ} (hcd : 0 ≤ cd) (hcb : 0 ≤ cb) (s : ℝ) :
    0 ≤ piecewiseExitHolding cd cb s :=
  add_nonneg (mul_nonneg hcd (posPart_nonneg s)) (mul_nonneg hcb (negPart_nonneg s))

/-- Convexity of `piecewiseExitHolding cd cb` on `ℝ` whenever `0 ≤ cd` and `0 ≤ cb`. -/
theorem convexOn_piecewiseExitHolding {cd cb : ℝ} (hcd : 0 ≤ cd) (hcb : 0 ≤ cb) :
    ConvexOn ℝ Set.univ (piecewiseExitHolding cd cb) := by
  have h1 : ConvexOn ℝ Set.univ (fun s ↦ cd * posPart s) := convexOn_posPart.smul hcd
  have h2 : ConvexOn ℝ Set.univ (fun s ↦ cb * negPart s) := convexOn_negPart.smul hcb
  exact h1.add h2

/-- Lower bound `cd * s ≤ piecewiseExitHolding cd cb s` when `0 ≤ cd` and `0 ≤ cb`. -/
theorem piecewiseExitHolding_ge_pos {cd cb : ℝ} (hcd : 0 ≤ cd) (hcb : 0 ≤ cb) (s : ℝ) :
    cd * s ≤ piecewiseExitHolding cd cb s := by
  unfold piecewiseExitHolding
  rcases le_total s 0 with hs | hs
  · rw [posPart_eq_zero_of_nonpos hs, negPart_eq_neg_of_nonpos hs]
    have h1 : cd * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcd hs
    have h2 : 0 ≤ cb * -s := mul_nonneg hcb (neg_nonneg.mpr hs)
    linarith
  · rw [posPart_eq_self_of_nonneg hs, negPart_eq_zero_of_nonneg hs]
    linarith

/-- Lower bound `-cb * s ≤ piecewiseExitHolding cd cb s` when `0 ≤ cd` and `0 ≤ cb`. -/
theorem piecewiseExitHolding_ge_neg {cd cb : ℝ} (hcd : 0 ≤ cd) (hcb : 0 ≤ cb) (s : ℝ) :
    -cb * s ≤ piecewiseExitHolding cd cb s := by
  unfold piecewiseExitHolding
  rcases le_total s 0 with hs | hs
  · rw [posPart_eq_zero_of_nonpos hs, negPart_eq_neg_of_nonpos hs]
    linarith
  · rw [posPart_eq_self_of_nonneg hs, negPart_eq_zero_of_nonneg hs]
    have h1 : -cb * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcb) hs
    have h2 : 0 ≤ cd * s := mul_nonneg hcd hs
    linarith

/-- Counterexample to monotonicity of the exit-point holding/backorder cost: whenever the unit
backorder cost `cb` is strictly positive, `piecewiseExitHolding cd cb` is strictly decreasing on
`(-∞, 0]` (e.g. `h(-1) = cb > 0 = h(0)`), hence not monotone non-decreasing on `ℝ`. -/
theorem piecewiseExitHolding_not_monotone (cd : ℝ) {cb : ℝ} (hcb : 0 < cb) :
    ¬ Monotone (piecewiseExitHolding cd cb) := by
  intro hmono
  have hle : piecewiseExitHolding cd cb (-1) ≤ piecewiseExitHolding cd cb 0 :=
    hmono (by norm_num : (-1 : ℝ) ≤ 0)
  have hm1 : piecewiseExitHolding cd cb (-1) = cb := by
    rw [piecewiseExitHolding, posPart_eq_zero_of_nonpos (by norm_num),
      negPart_eq_neg_of_nonpos (by norm_num)]
    ring
  rw [hm1, piecewiseExitHolding_zero] at hle
  linarith

section TotalHolding

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Total holding and backorder cost `h(s) = ∑_i hI_i(s.entry i) + ∑_j hJ_j(s.exit j)`. -/
def totalHoldingCost (hI : I → ℝ → ℝ) (hJ : J → ℝ → ℝ) (s : State I J) : ℝ :=
  (∑ i : I, hI i (s.entry i)) + (∑ j : J, hJ j (s.exit j))

theorem totalHoldingCost_def (hI : I → ℝ → ℝ) (hJ : J → ℝ → ℝ) (s : State I J) :
    totalHoldingCost hI hJ s = (∑ i : I, hI i (s.entry i)) + (∑ j : J, hJ j (s.exit j)) := by
  rfl

/-- Standard total holding cost combining linear entry holding `CW_i S_i` and piecewise-linear
exit holding/backorder cost `CD_j S_j⁺ + CB_j S_j⁻`. -/
def standardHoldingCost (cw : I → ℝ) (cd cb : J → ℝ) (s : State I J) : ℝ :=
  totalHoldingCost (fun i ↦ linearEntryHolding (cw i))
    (fun j ↦ piecewiseExitHolding (cd j) (cb j)) s

theorem standardHoldingCost_def (cw : I → ℝ) (cd cb : J → ℝ) (s : State I J) :
    standardHoldingCost cw cd cb s =
      (∑ i : I, linearEntryHolding (cw i) (s.entry i)) +
        (∑ j : J, piecewiseExitHolding (cd j) (cb j) (s.exit j)) := by
  rfl

/-- Convexity of `totalHoldingCost hI hJ` on `State I J` whenever every entry cost `hI i` and
every exit cost `hJ j` is convex on `ℝ`. -/
theorem convexOn_totalHoldingCost {hI : I → ℝ → ℝ} {hJ : J → ℝ → ℝ}
    (hhI : ∀ i, ConvexOn ℝ Set.univ (hI i)) (hhJ : ∀ j, ConvexOn ℝ Set.univ (hJ j)) :
    ConvexOn ℝ Set.univ (totalHoldingCost hI hJ) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  simp only [totalHoldingCost, add_entry, add_exit, smul_entry, smul_exit, smul_eq_mul,
    mul_add, Finset.mul_sum]
  have h1 : ∑ i : I, hI i (a * s₁.entry i + b * s₂.entry i) ≤
      ∑ i : I, (a * hI i (s₁.entry i) + b * hI i (s₂.entry i)) :=
    Finset.sum_le_sum fun i _ ↦ (hhI i).2 trivial trivial ha hb hab
  have h2 : ∑ j : J, hJ j (a * s₁.exit j + b * s₂.exit j) ≤
      ∑ j : J, (a * hJ j (s₁.exit j) + b * hJ j (s₂.exit j)) :=
    Finset.sum_le_sum fun j _ ↦ (hhJ j).2 trivial trivial ha hb hab
  simp only [Finset.sum_add_distrib] at h1 h2
  linarith

/-- Convexity of `standardHoldingCost cw cd cb` on `State I J` for nonnegative exit holding and
backorder coefficients `cd j ≥ 0` and `cb j ≥ 0`. -/
theorem convexOn_standardHoldingCost (cw : I → ℝ) {cd cb : J → ℝ}
    (hcd : ∀ j, 0 ≤ cd j) (hcb : ∀ j, 0 ≤ cb j) :
    ConvexOn ℝ Set.univ (standardHoldingCost cw cd cb) :=
  convexOn_totalHoldingCost
    (fun i ↦ convexOn_linearEntryHolding (cw i))
    (fun j ↦ convexOn_piecewiseExitHolding (hcd j) (hcb j))

/-- Nonnegativity of `standardHoldingCost cw cd cb s` when entry inventories and all unit cost
coefficients are nonnegative. -/
theorem standardHoldingCost_nonneg {cw : I → ℝ} {cd cb : J → ℝ} {s : State I J}
    (hcw : ∀ i, 0 ≤ cw i) (hcd : ∀ j, 0 ≤ cd j) (hcb : ∀ j, 0 ≤ cb j)
    (hs : ∀ i, 0 ≤ s.entry i) :
    0 ≤ standardHoldingCost cw cd cb s := by
  unfold standardHoldingCost totalHoldingCost linearEntryHolding
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcw i) (hs i))
    (Finset.sum_nonneg fun j _ ↦ piecewiseExitHolding_nonneg (hcd j) (hcb j) (s.exit j))

end TotalHolding

end Papers.arxiv_2505_01808.DrayageProcurement

end
