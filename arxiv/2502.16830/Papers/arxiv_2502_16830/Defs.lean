module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Christiane Barz, Alba V.
   Olivares-Nadal, "Dynamic Basis Function Generation for Network Revenue Management",
   arXiv:2502.16830 (v1), https://arxiv.org/abs/2502.16830. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Network Revenue Management Model, Bellman Equations, and Exact Linear Program

Core Network Revenue Management (NRM) Markov decision process, feasible state-action spaces,
Bellman optimality equations, and exact dynamic-programming linear program from Section 3.1 of
`arXiv:2502.16830v1` (Daniel Adelman, Christiane Barz, and Alba V. Olivares-Nadal, *Dynamic Basis
Function Generation for Network Revenue Management*):

1. **NRM Network & Feasible Spaces** (`\label{sec:NRM}`): finite-horizon network instance
   `NRMNetwork`, binary feasible actions `feasibleActions` (`\mathcal{U}_{\vx}`), period-indexed
   state spaces `stateSpace` (`\mathcal{X}_t`), full capacity box `stateGrid`, hypercube convex
   hulls `convStateGrid` and `convStateSpace` (`\mathrm{conv}(\mathcal{X}_t)`), feasible
   state-action pairs `feasiblePairs` (`\mathcal{F}_t`), and continuous LP relaxation
   `relaxedFeasiblePairs`.
2. **Bellman Optimality & Exact LP** (`\eqref{OE}`, `\eqref{LP}`): one-step Bellman expected return
   `bellmanRHS`, exact backward-induction value function `optValue` (`v_t^*`), and exact linear
   program feasibility/optimality `IsLPFeasible` and `IsLPOptimal`.

## Main declarations

- `Papers.«arxiv-2502.16830».realVec`, `unitStep`, `unitStepReal`, `NRMNetwork`
- `Papers.«arxiv-2502.16830».NRMNetwork.IsBinaryConsumption`, `IsValidArrivalProb`,
  `noArrivalProb`, `colVec`, `IsBinaryAction`, `IsFeasibleAction`, `feasibleActions`,
  `postSaleState`, `stateGrid`, `stateSpace`, `convStateGrid`, `convStateSpace`,
  `convexHull_realVec_stateGrid_eq_convStateGrid`, `feasiblePairs`, `relaxedFeasiblePairs`
- `Papers.«arxiv-2502.16830».NRMNetwork.bellmanRHS`, `optValue`, `optValue_eq_sup'`,
  `IsLPFeasible`, `IsLPOptimal`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Section 3.1 (`\label{sec:NRM}`, lines 310–345, `\eqref{OE}`, `\eqref{LP}`): `NRMNetwork`,
  `feasibleActions`, `stateSpace`, `convStateGrid`, `convStateSpace`,
  `convexHull_realVec_stateGrid_eq_convStateGrid`, `feasiblePairs`, `bellmanRHS`, `optValue`,
  `IsLPFeasible`, `IsLPOptimal`.
- Section 5.1 (line 701): coordinate unit increment `unitStep` / `unitStepReal` (`\vx^{+i}`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

/-! ### 1. Network Revenue Management Model and Feasible State-Action Spaces -/

/-- Real coordinate embedding `x ↦ (i ↦ (x i : ℝ))` for discrete resource or action vectors. -/
def realVec {ι : Type*} (x : ι → ℕ) : ι → ℝ := fun i ↦ (x i : ℝ)

lemma realVec_def {ι : Type*} (x : ι → ℕ) : realVec x = fun i ↦ (x i : ℝ) := by rfl

@[simp, grind =]
lemma realVec_apply {ι : Type*} (x : ι → ℕ) (i : ι) : realVec x i = (x i : ℝ) := by rfl

@[simp]
lemma realVec_zero {ι : Type*} : realVec (0 : ι → ℕ) = 0 := by
  ext i; simp

lemma realVec_injective {ι : Type*} : Function.Injective (realVec (ι := ι)) := by
  intro x y h
  ext i
  exact Nat.cast_injective (congrFun h i)

/-- Coordinate unit increment `x^{+i}` adding one unit to resource `i` while holding all `s ≠ i`
fixed (`Working_paper_version.tex`, line 701). -/
noncomputable def unitStep {ι : Type*} (i : ι) (x : ι → ℕ) : ι → ℕ := by
  classical
  exact Function.update x i (x i + 1)

@[simp]
lemma unitStep_self {ι : Type*} (i : ι) (x : ι → ℕ) : unitStep i x i = x i + 1 := by
  classical
  simp [unitStep]

lemma unitStep_of_ne {ι : Type*} {i s : ι} (h : s ≠ i) (x : ι → ℕ) :
    unitStep i x s = x s := by
  classical
  simp [unitStep, h]

/-- Real-coordinate unit increment `x + e_i` adding `1` in coordinate `i`. -/
noncomputable def unitStepReal {ι : Type*} (i : ι) (x : ι → ℝ) : ι → ℝ := by
  classical
  exact Function.update x i (x i + 1)

@[simp]
lemma unitStepReal_self {ι : Type*} (i : ι) (x : ι → ℝ) : unitStepReal i x i = x i + 1 := by
  classical
  simp [unitStepReal]

lemma unitStepReal_of_ne {ι : Type*} {i s : ι} (h : s ≠ i) (x : ι → ℝ) :
    unitStepReal i x s = x s := by
  classical
  simp [unitStepReal, h]

lemma unitStepReal_eq_add_single {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    unitStepReal i x = x + Pi.single i (1 : ℝ) := by
  ext s
  by_cases hs : s = i
  · subst hs; simp
  · rw [unitStepReal_of_ne hs, Pi.add_apply, Pi.single_eq_of_ne hs, add_zero]

@[simp]
lemma realVec_unitStep {ι : Type*} (i : ι) (x : ι → ℕ) :
    realVec (unitStep i x) = unitStepReal i (realVec x) := by
  ext s
  by_cases hs : s = i
  · subst hs; simp
  · rw [realVec_apply, unitStep_of_ne hs, unitStepReal_of_ne hs, realVec_apply]

/-- Finite-horizon discrete-time Network Revenue Management (NRM) problem over resource set `ιRes`,
product set `ιProd`, and selling horizon `τ` (`Working_paper_version.tex`, Section 3.1). Periods
`t ∈ {1, ..., τ}` are indexed `0`-based by `Fin τ` (`0` corresponds to `t = 1` and `τ - 1` to
`t = τ`). -/
@[ext]
structure NRMNetwork (ιRes ιProd : Type*) (τ : ℕ) where
  /-- Initial capacity `c_i` of each resource `i` at the start of period `1`. -/
  cap : ιRes → ℕ
  /-- Resource consumption matrix `A` (`consumption i j` is units of resource `i` used by `j`). -/
  consumption : Matrix ιRes ιProd ℕ
  /-- Customer request arrival probability `p_{t,j}` at period `t` for product `j`. -/
  arrivalProb : Fin τ → ιProd → ℝ
  /-- Revenue (fare) `f_j` generated when a request for product `j` is accepted. -/
  fare : ιProd → ℝ

namespace NRMNetwork

section Model

variable {ιRes ιProd : Type*} {τ : ℕ} (N : NRMNetwork ιRes ιProd τ)

/-- Binary incidence condition `a_{i,j} ∈ {0, 1}` on the consumption matrix `A`. -/
def IsBinaryConsumption : Prop :=
  ∀ i j, N.consumption i j = 0 ∨ N.consumption i j = 1

lemma isBinaryConsumption_def :
    N.IsBinaryConsumption = ∀ i j, N.consumption i j = 0 ∨ N.consumption i j = 1 := by rfl

@[simp, grind =]
lemma isBinaryConsumption_iff :
    N.IsBinaryConsumption ↔ ∀ i j, N.consumption i j = 0 ∨ N.consumption i j = 1 := by rfl

/-- Probability validity condition `0 ≤ p_{t,j}` and `∑_j p_{t,j} ≤ 1` at each period `t`. -/
def IsValidArrivalProb [Fintype ιProd] : Prop :=
  (∀ t j, 0 ≤ N.arrivalProb t j) ∧ ∀ t, ∑ j, N.arrivalProb t j ≤ 1

lemma isValidArrivalProb_def [Fintype ιProd] :
    N.IsValidArrivalProb =
      ((∀ t j, 0 ≤ N.arrivalProb t j) ∧ ∀ t, ∑ j, N.arrivalProb t j ≤ 1) := by rfl

@[simp, grind =]
lemma isValidArrivalProb_iff [Fintype ιProd] :
    N.IsValidArrivalProb ↔
      (∀ t j, 0 ≤ N.arrivalProb t j) ∧ ∀ t, ∑ j, N.arrivalProb t j ≤ 1 := by rfl

/-- Probability `1 - ∑_j p_{t,j}` that no customer arrives at period `t`. -/
def noArrivalProb [Fintype ιProd] (t : Fin τ) : ℝ :=
  1 - ∑ j, N.arrivalProb t j

lemma noArrivalProb_def [Fintype ιProd] (t : Fin τ) :
    N.noArrivalProb t = 1 - ∑ j, N.arrivalProb t j := by rfl

@[simp, grind =]
lemma noArrivalProb_apply [Fintype ιProd] (t : Fin τ) :
    N.noArrivalProb t = 1 - ∑ j, N.arrivalProb t j := by rfl

lemma noArrivalProb_nonneg [Fintype ιProd] (hp : N.IsValidArrivalProb) (t : Fin τ) :
    0 ≤ N.noArrivalProb t :=
  sub_nonneg.mpr (hp.2 t)

lemma sum_arrivalProb_add_noArrivalProb [Fintype ιProd] (t : Fin τ) :
    (∑ j, N.arrivalProb t j) + N.noArrivalProb t = 1 := by
  simp [noArrivalProb]

/-- Real-valued column `a_j ∈ ℝ^I` of the consumption matrix `A` for product `j`. -/
def colVec (j : ιProd) : ιRes → ℝ :=
  fun i ↦ (N.consumption i j : ℝ)

lemma colVec_def (j : ιProd) : N.colVec j = fun i ↦ (N.consumption i j : ℝ) := by rfl

@[simp, grind =]
lemma colVec_apply (j : ιProd) (i : ιRes) : N.colVec j i = (N.consumption i j : ℝ) := by rfl

/-- Binary action predicate `u_j ∈ {0, 1}` for all products `j`. -/
def IsBinaryAction (u : ιProd → ℕ) : Prop :=
  ∀ j, u j = 0 ∨ u j = 1

lemma isBinaryAction_def (u : ιProd → ℕ) :
    IsBinaryAction u = ∀ j, u j = 0 ∨ u j = 1 := by rfl

@[simp, grind =]
lemma isBinaryAction_iff {u : ιProd → ℕ} :
    IsBinaryAction u ↔ ∀ j, u j = 0 ∨ u j = 1 := by rfl

/-- Action feasibility predicate `u ∈ \mathcal{U}_{\vx}` (`u_j ∈ {0, 1}` and
`u_j a_{i,j} ≤ x_i`). -/
def IsFeasibleAction (x : ιRes → ℕ) (u : ιProd → ℕ) : Prop :=
  IsBinaryAction u ∧ ∀ i j, u j * N.consumption i j ≤ x i

lemma isFeasibleAction_def (x : ιRes → ℕ) (u : ιProd → ℕ) :
    N.IsFeasibleAction x u = (IsBinaryAction u ∧ ∀ i j, u j * N.consumption i j ≤ x i) := by rfl

@[simp, grind =]
lemma isFeasibleAction_iff {x : ιRes → ℕ} {u : ιProd → ℕ} :
    N.IsFeasibleAction x u ↔ IsBinaryAction u ∧ ∀ i j, u j * N.consumption i j ≤ x i := by rfl

lemma isFeasibleAction_zero (x : ιRes → ℕ) : N.IsFeasibleAction x 0 :=
  ⟨fun _ ↦ Or.inl rfl, fun _ _ ↦ by simp⟩

/-- Finite set `\mathcal{U}_{\vx}` of feasible accept/reject decisions at resource state `x`. -/
noncomputable def feasibleActions [Fintype ιProd] (x : ιRes → ℕ) : Finset (ιProd → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : ιProd ↦ Finset.range 2).filter fun u ↦
    ∀ i j, u j * N.consumption i j ≤ x i

@[simp, grind =]
lemma mem_feasibleActions_iff [Fintype ιProd] {x : ιRes → ℕ} {u : ιProd → ℕ} :
    u ∈ N.feasibleActions x ↔ N.IsFeasibleAction x u := by
  classical
  simp only [feasibleActions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    isFeasibleAction_iff, isBinaryAction_iff]
  refine ⟨fun ⟨h2, hle⟩ ↦ ⟨fun j ↦ by have hj := h2 j; omega, hle⟩,
    fun ⟨hbin, hle⟩ ↦ ⟨fun j ↦ by rcases hbin j with hj | hj <;> omega, hle⟩⟩

lemma zero_mem_feasibleActions [Fintype ιProd] (x : ιRes → ℕ) :
    (0 : ιProd → ℕ) ∈ N.feasibleActions x := by
  classical
  simp [feasibleActions]

lemma feasibleActions_nonempty [Fintype ιProd] (x : ιRes → ℕ) :
    (N.feasibleActions x).Nonempty :=
  ⟨0, N.zero_mem_feasibleActions x⟩

/-- Post-decision resource state `x - u_j a_j` after selling `u_j` units of product `j`. -/
def postSaleState (x : ιRes → ℕ) (j : ιProd) (u : ιProd → ℕ) : ιRes → ℕ :=
  fun i ↦ x i - u j * N.consumption i j

lemma postSaleState_def (x : ιRes → ℕ) (j : ιProd) (u : ιProd → ℕ) :
    N.postSaleState x j u = fun i ↦ x i - u j * N.consumption i j := by rfl

@[simp, grind =]
lemma postSaleState_apply (x : ιRes → ℕ) (j : ιProd) (u : ιProd → ℕ) (i : ιRes) :
    N.postSaleState x j u i = x i - u j * N.consumption i j := by rfl

@[simp]
lemma postSaleState_zero (x : ιRes → ℕ) (j : ιProd) :
    N.postSaleState x j 0 = x := by
  ext i; simp

lemma realVec_postSaleState {x : ιRes → ℕ} {u : ιProd → ℕ}
    (hu : ∀ i j, u j * N.consumption i j ≤ x i) (j : ιProd) :
    realVec (N.postSaleState x j u) = realVec x - (u j : ℝ) • N.colVec j := by
  ext i
  simp only [realVec_apply, postSaleState_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    colVec_apply]
  rw [Nat.cast_sub (hu i j), Nat.cast_mul]

/-- Full discrete capacity box `{0, ..., c_1} × ... × {0, ..., c_I}`. -/
noncomputable def stateGrid [Fintype ιRes] : Finset (ιRes → ℕ) := by
  classical
  exact Fintype.piFinset fun i ↦ Finset.range (N.cap i + 1)

@[simp, grind =]
lemma mem_stateGrid_iff [Fintype ιRes] {x : ιRes → ℕ} :
    x ∈ N.stateGrid ↔ ∀ i, x i ≤ N.cap i := by
  classical
  simp only [stateGrid, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

lemma cap_mem_stateGrid [Fintype ιRes] : N.cap ∈ N.stateGrid :=
  N.mem_stateGrid_iff.mpr fun _ ↦ le_rfl

lemma zero_mem_stateGrid [Fintype ιRes] : (0 : ιRes → ℕ) ∈ N.stateGrid :=
  N.mem_stateGrid_iff.mpr fun _ ↦ Nat.zero_le _

lemma postSaleState_mem_stateGrid [Fintype ιRes] {x : ιRes → ℕ} (hx : x ∈ N.stateGrid)
    (j : ιProd) (u : ιProd → ℕ) : N.postSaleState x j u ∈ N.stateGrid :=
  N.mem_stateGrid_iff.mpr fun i ↦ (Nat.sub_le _ _).trans (N.mem_stateGrid_iff.mp hx i)

/-- Period-`t` feasible state set `\mathcal{X}_t`: singleton `{c}` at `t = 1` (`t.val = 0`) and
full capacity box `{0, ..., c_1} × ... × {0, ..., c_I}` for `t ≥ 2` (`0 < t.val`). -/
noncomputable def stateSpace [Fintype ιRes] (t : Fin τ) : Finset (ιRes → ℕ) :=
  if t.val = 0 then {N.cap} else N.stateGrid

lemma stateSpace_of_val_eq_zero [Fintype ιRes] {t : Fin τ} (ht : t.val = 0) :
    N.stateSpace t = {N.cap} := by
  simp [stateSpace, ht]

@[simp]
lemma stateSpace_zero [NeZero τ] [Fintype ιRes] :
    N.stateSpace 0 = {N.cap} := by
  simp [stateSpace]

lemma stateSpace_of_pos [Fintype ιRes] {t : Fin τ} (ht : 0 < t.val) :
    N.stateSpace t = N.stateGrid := by
  simp [stateSpace, ht.ne']

@[simp, grind =]
lemma mem_stateSpace_iff [Fintype ιRes] {t : Fin τ} {x : ιRes → ℕ} :
    x ∈ N.stateSpace t ↔ (if t.val = 0 then x = N.cap else ∀ i, x i ≤ N.cap i) := by
  by_cases ht : t.val = 0 <;> simp [stateSpace, ht]

lemma cap_mem_stateSpace [Fintype ιRes] (t : Fin τ) : N.cap ∈ N.stateSpace t := by
  rw [mem_stateSpace_iff]
  split_ifs <;> simp

lemma stateSpace_subset_stateGrid [Fintype ιRes] (t : Fin τ) :
    N.stateSpace t ⊆ N.stateGrid := by
  intro x hx
  rw [mem_stateSpace_iff] at hx
  split_ifs at hx with ht
  · subst hx; exact N.cap_mem_stateGrid
  · exact N.mem_stateGrid_iff.mpr hx

/-- Continuous hypercube `conv(\mathcal{X}_t)` for `t ≥ 2`: `{x ∈ ℝ^I | ∀ i, 0 ≤ x_i ≤ c_i}`. -/
def convStateGrid : Set (ιRes → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ (N.cap i : ℝ)}

lemma convStateGrid_def :
    N.convStateGrid = {x | ∀ i, 0 ≤ x i ∧ x i ≤ (N.cap i : ℝ)} := by rfl

@[simp, grind =]
lemma mem_convStateGrid_iff {x : ιRes → ℝ} :
    x ∈ N.convStateGrid ↔ ∀ i, 0 ≤ x i ∧ x i ≤ (N.cap i : ℝ) := by rfl

lemma realVec_mem_convStateGrid [Fintype ιRes] {x : ιRes → ℕ} (hx : x ∈ N.stateGrid) :
    realVec x ∈ N.convStateGrid :=
  fun i ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (N.mem_stateGrid_iff.mp hx i)⟩

/-- The continuous capacity box `N.convStateGrid` is convex over `ℝ`. -/
theorem convex_convStateGrid : Convex ℝ N.convStateGrid := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : a * x i ≤ a * (N.cap i : ℝ) := mul_le_mul_of_nonneg_left (hx i).2 ha
  have h2 : b * y i ≤ b * (N.cap i : ℝ) := mul_le_mul_of_nonneg_left (hy i).2 hb
  have h3 : a * (N.cap i : ℝ) + b * (N.cap i : ℝ) = (N.cap i : ℝ) := by
    rw [← add_mul, hab, one_mul]
  exact ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), by linarith⟩

private lemma mem_convexHull_stateGrid_aux [Fintype ιRes] :
    ∀ (S : Finset ιRes) (y : ιRes → ℝ),
      (∀ i ∈ S, 0 ≤ y i ∧ y i ≤ (N.cap i : ℝ)) →
      (∀ i, i ∉ S → ∃ n : ℕ, n ≤ N.cap i ∧ y i = (n : ℝ)) →
      y ∈ convexHull ℝ (realVec '' (N.stateGrid : Set (ιRes → ℕ))) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y _ hnat
    have hall : ∀ i, ∃ n : ℕ, n ≤ N.cap i ∧ y i = (n : ℝ) :=
      fun i ↦ hnat i (Finset.notMem_empty i)
    refine subset_convexHull ℝ _ ⟨fun i ↦ (hall i).choose, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (N.mem_stateGrid_iff.mpr fun i ↦ (hall i).choose_spec.1)
    · ext i; exact ((hall i).choose_spec.2).symm
  | @insert i₀ S hi₀ ih =>
    intro y hbox hnat
    have hi₀_box := hbox i₀ (Finset.mem_insert_self i₀ S)
    by_cases hc : N.cap i₀ = 0
    · refine ih y (fun i hi ↦ hbox i (Finset.mem_insert_of_mem hi)) fun i hi ↦ ?_
      by_cases h_eq : i = i₀
      · subst h_eq
        refine ⟨0, Nat.zero_le _, ?_⟩
        rw [Nat.cast_zero]
        have h0 : (N.cap i : ℝ) = 0 := by exact_mod_cast hc
        linarith [hi₀_box.1, hi₀_box.2]
      · exact hnat i fun hm ↦ (Finset.mem_insert.mp hm).elim h_eq hi
    · have hc_pos : (0 : ℝ) < (N.cap i₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      let y₀ : ιRes → ℝ := Function.update y i₀ ((0 : ℕ) : ℝ)
      let y₁ : ιRes → ℝ := Function.update y i₀ (N.cap i₀ : ℝ)
      have hy₀ : y₀ ∈ convexHull ℝ (realVec '' (N.stateGrid : Set (ιRes → ℕ))) := by
        refine ih y₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
        · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
          simpa [y₀, Function.update_of_ne hne] using hbox i (Finset.mem_insert_of_mem hi)
        · by_cases h_eq : i = i₀
          · subst h_eq; exact ⟨0, Nat.zero_le _, by simp [y₀]⟩
          · obtain ⟨n, hn, hyn⟩ := hnat i fun hm ↦ (Finset.mem_insert.mp hm).elim h_eq hi
            exact ⟨n, hn, by simpa [y₀, Function.update_of_ne h_eq] using hyn⟩
      have hy₁ : y₁ ∈ convexHull ℝ (realVec '' (N.stateGrid : Set (ιRes → ℕ))) := by
        refine ih y₁ (fun i hi ↦ ?_) fun i hi ↦ ?_
        · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
          simpa [y₁, Function.update_of_ne hne] using hbox i (Finset.mem_insert_of_mem hi)
        · by_cases h_eq : i = i₀
          · subst h_eq; exact ⟨N.cap i, le_rfl, by simp [y₁]⟩
          · obtain ⟨n, hn, hyn⟩ := hnat i fun hm ↦ (Finset.mem_insert.mp hm).elim h_eq hi
            exact ⟨n, hn, by simpa [y₁, Function.update_of_ne h_eq] using hyn⟩
      let b : ℝ := y i₀ / (N.cap i₀ : ℝ)
      let a : ℝ := 1 - b
      have hb0 : 0 ≤ b := div_nonneg hi₀_box.1 hc_pos.le
      have hb1 : b ≤ 1 := (div_le_one hc_pos).mpr hi₀_box.2
      have ha0 : 0 ≤ a := sub_nonneg.mpr hb1
      have hab : a + b = 1 := sub_add_cancel 1 b
      have hcomb : a • y₀ + b • y₁ = y := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases h_eq : i = i₀
        · subst h_eq
          simp only [y₀, y₁, Function.update_self, Nat.cast_zero, mul_zero, zero_add, b]
          exact div_mul_cancel₀ (y i) hc_pos.ne'
        · simp only [y₀, y₁, Function.update_of_ne h_eq, ← add_mul, hab, one_mul]
      exact hcomb ▸ (convex_convexHull ℝ _) hy₀ hy₁ ha0 hb0 hab

/-- The continuous hypercube `N.convStateGrid` coincides with the `ℝ`-convex hull of the embedded
discrete capacity grid `realVec '' N.stateGrid` (`Working_paper_version.tex`, line 322). -/
theorem convexHull_realVec_stateGrid_eq_convStateGrid [Fintype ιRes] :
    convexHull ℝ (realVec '' (N.stateGrid : Set (ιRes → ℕ))) = N.convStateGrid := by
  refine Set.Subset.antisymm (convexHull_min ?_ N.convex_convStateGrid) fun y hy ↦
    N.mem_convexHull_stateGrid_aux Finset.univ y (fun i _ ↦ hy i)
      fun i hi ↦ absurd (Finset.mem_univ i) hi
  rintro _ ⟨x, hx, rfl⟩
  exact N.realVec_mem_convStateGrid (Finset.mem_coe.mp hx)

/-- Period-`t` convex hull `conv(\mathcal{X}_t)` of the feasible discrete state space
`N.stateSpace t` (`Working_paper_version.tex`, line 322). -/
noncomputable def convStateSpace [Fintype ιRes] (t : Fin τ) : Set (ιRes → ℝ) :=
  convexHull ℝ (realVec '' (N.stateSpace t : Set (ιRes → ℕ)))

lemma convStateSpace_def [Fintype ιRes] (t : Fin τ) :
    N.convStateSpace t = convexHull ℝ (realVec '' (N.stateSpace t : Set (ιRes → ℕ))) := by rfl

/-- At `t = 1` (`t.val = 0`), `conv(\mathcal{X}_1)` is the singleton `{realVec N.cap}`. -/
theorem convStateSpace_of_val_eq_zero [Fintype ιRes] {t : Fin τ} (ht : t.val = 0) :
    N.convStateSpace t = {realVec N.cap} := by
  rw [convStateSpace_def, N.stateSpace_of_val_eq_zero ht, Finset.coe_singleton, Set.image_singleton,
    convexHull_singleton]

/-- For `t ≥ 2` (`0 < t.val`), `conv(\mathcal{X}_t)` coincides with `N.convStateGrid`. -/
theorem convStateSpace_of_pos [Fintype ιRes] {t : Fin τ} (ht : 0 < t.val) :
    N.convStateSpace t = N.convStateGrid := by
  rw [convStateSpace_def, N.stateSpace_of_pos ht, N.convexHull_realVec_stateGrid_eq_convStateGrid]

/-- Period-`t` feasible state-action pairs
`\mathcal{F}_t = {(x, u) | x ∈ \mathcal{X}_t, u ∈ \mathcal{U}_x}`. -/
noncomputable def feasiblePairs [Fintype ιRes] [Fintype ιProd] (t : Fin τ) :
    Finset ((ιRes → ℕ) × (ιProd → ℕ)) := by
  classical
  exact (N.stateSpace t).biUnion fun x ↦ (N.feasibleActions x).map
    ⟨fun u ↦ (x, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩

@[simp, grind =]
lemma mem_feasiblePairs_iff [Fintype ιRes] [Fintype ιProd] {t : Fin τ}
    {p : (ιRes → ℕ) × (ιProd → ℕ)} :
    p ∈ N.feasiblePairs t ↔ p.1 ∈ N.stateSpace t ∧ N.IsFeasibleAction p.1 p.2 := by
  classical
  rcases p with ⟨x, u⟩
  simp only [feasiblePairs, Finset.mem_biUnion, Finset.mem_map, ← mem_feasibleActions_iff]
  constructor
  · rintro ⟨x', hx', u', hu', hpair⟩
    cases hpair
    exact ⟨hx', hu'⟩
  · rintro ⟨hx, hu⟩
    exact ⟨x, hx, u, hu, rfl⟩

lemma cap_zero_mem_feasiblePairs [Fintype ιRes] [Fintype ιProd] (t : Fin τ) :
    (N.cap, (0 : ιProd → ℕ)) ∈ N.feasiblePairs t :=
  N.mem_feasiblePairs_iff.mpr ⟨N.cap_mem_stateSpace t, N.isFeasibleAction_zero N.cap⟩

lemma feasiblePairs_nonempty [Fintype ιRes] [Fintype ιProd] (t : Fin τ) :
    (N.feasiblePairs t).Nonempty :=
  ⟨(N.cap, 0), N.cap_zero_mem_feasiblePairs t⟩

/-- Continuous LP relaxation of the feasible state-action region at period `t`:
`0 ≤ x_i ≤ c_i` (with `x_i = c_i` when `t.val = 0`), `0 ≤ u_j ≤ 1`, and `u_j a_{i,j} ≤ x_i`. -/
def relaxedFeasiblePairs (t : Fin τ) : Set ((ιRes → ℝ) × (ιProd → ℝ)) :=
  {p | (if t.val = 0 then ∀ i, p.1 i = (N.cap i : ℝ) else p.1 ∈ N.convStateGrid) ∧
    (∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ 1) ∧
    ∀ i j, p.2 j * (N.consumption i j : ℝ) ≤ p.1 i}

lemma relaxedFeasiblePairs_def (t : Fin τ) :
    N.relaxedFeasiblePairs t =
      {p | (if t.val = 0 then ∀ i, p.1 i = (N.cap i : ℝ) else p.1 ∈ N.convStateGrid) ∧
        (∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ 1) ∧
        ∀ i j, p.2 j * (N.consumption i j : ℝ) ≤ p.1 i} := by rfl

/-! ### 2. Bellman Optimality Equations (`OE`) and Exact Linear Program (`LP`) -/

/-- One-step Bellman expected value at `(t, x, u)` for a candidate value function
`v : Fin τ → (ιRes → ℕ) → ℝ` (`\eqref{OE}`, `\eqref{LP}`). -/
def bellmanRHS [Fintype ιProd] (v : Fin τ → (ιRes → ℕ) → ℝ) (t : Fin τ)
    (x : ιRes → ℕ) (u : ιProd → ℕ) : ℝ :=
  if h : t.val + 1 < τ then
    let tNext : Fin τ := ⟨t.val + 1, h⟩
    (∑ j, N.arrivalProb t j * (N.fare j * (u j : ℝ) + v tNext (N.postSaleState x j u))) +
      N.noArrivalProb t * v tNext x
  else
    ∑ j, N.arrivalProb t j * N.fare j * (u j : ℝ)

lemma bellmanRHS_def [Fintype ιProd] (v : Fin τ → (ιRes → ℕ) → ℝ) (t : Fin τ)
    (x : ιRes → ℕ) (u : ιProd → ℕ) :
    N.bellmanRHS v t x u =
      if h : t.val + 1 < τ then
        (∑ j, N.arrivalProb t j *
          (N.fare j * (u j : ℝ) + v ⟨t.val + 1, h⟩ (N.postSaleState x j u))) +
          N.noArrivalProb t * v ⟨t.val + 1, h⟩ x
      else
        ∑ j, N.arrivalProb t j * N.fare j * (u j : ℝ) := by rfl

@[simp]
lemma bellmanRHS_of_lt [Fintype ιProd] (v : Fin τ → (ιRes → ℕ) → ℝ) {t : Fin τ}
    (h : t.val + 1 < τ) (x : ιRes → ℕ) (u : ιProd → ℕ) :
    N.bellmanRHS v t x u =
      (∑ j, N.arrivalProb t j *
        (N.fare j * (u j : ℝ) + v ⟨t.val + 1, h⟩ (N.postSaleState x j u))) +
        N.noArrivalProb t * v ⟨t.val + 1, h⟩ x := by
  simp [bellmanRHS, h]

@[simp]
lemma bellmanRHS_of_not_lt [Fintype ιProd] (v : Fin τ → (ιRes → ℕ) → ℝ) {t : Fin τ}
    (h : ¬ (t.val + 1 < τ)) (x : ιRes → ℕ) (u : ιProd → ℕ) :
    N.bellmanRHS v t x u = ∑ j, N.arrivalProb t j * N.fare j * (u j : ℝ) := by
  simp [bellmanRHS, h]

private noncomputable def optValueAux [Fintype ιProd] (M : NRMNetwork ιRes ιProd τ)
    (t : ℕ) (ht : t < τ) (x : ιRes → ℕ) : ℝ :=
  (M.feasibleActions x).sup' (M.feasibleActions_nonempty x) fun u ↦
    if h : t + 1 < τ then
      (∑ j, M.arrivalProb ⟨t, ht⟩ j *
        (M.fare j * (u j : ℝ) + optValueAux M (t + 1) h (M.postSaleState x j u))) +
        M.noArrivalProb ⟨t, ht⟩ * optValueAux M (t + 1) h x
    else
      ∑ j, M.arrivalProb ⟨t, ht⟩ j * M.fare j * (u j : ℝ)
termination_by τ - t

/-- Exact dynamic-programming optimal value function `v_t^*(x)` defined by backward induction via
the Bellman optimality equations `\eqref{OE}` (`Working_paper_version.tex`, lines 330–333). -/
noncomputable def optValue [Fintype ιProd] (t : Fin τ) (x : ιRes → ℕ) : ℝ :=
  optValueAux N t.val t.isLt x

/-- Exact Bellman optimality equation `\eqref{OE}` satisfied by `N.optValue` at every `(t, x)`. -/
theorem optValue_eq_sup' [Fintype ιProd] (t : Fin τ) (x : ιRes → ℕ) :
    N.optValue t x =
      (N.feasibleActions x).sup' (N.feasibleActions_nonempty x)
        (N.bellmanRHS N.optValue t x) := by
  unfold optValue
  rw [optValueAux]
  rfl

/-- Feasibility of a value function `v` for the exact dynamic-programming linear program
`\eqref{LP}` (`Working_paper_version.tex`, lines 337–340). -/
def IsLPFeasible [Fintype ιRes] [Fintype ιProd] (v : Fin τ → (ιRes → ℕ) → ℝ) : Prop :=
  ∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, N.bellmanRHS v t p.1 p.2 ≤ v t p.1

lemma isLPFeasible_def [Fintype ιRes] [Fintype ιProd] (v : Fin τ → (ιRes → ℕ) → ℝ) :
    N.IsLPFeasible v =
      ∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, N.bellmanRHS v t p.1 p.2 ≤ v t p.1 := by rfl

@[simp, grind =]
lemma isLPFeasible_iff [Fintype ιRes] [Fintype ιProd] {v : Fin τ → (ιRes → ℕ) → ℝ} :
    N.IsLPFeasible v ↔
      ∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, N.bellmanRHS v t p.1 p.2 ≤ v t p.1 := by rfl

/-- Optimality for the exact linear program `\eqref{LP}` minimizing `v_1(c)` over `IsLPFeasible`. -/
def IsLPOptimal [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (v : Fin τ → (ιRes → ℕ) → ℝ) : Prop :=
  N.IsLPFeasible v ∧ ∀ v', N.IsLPFeasible v' → v 0 N.cap ≤ v' 0 N.cap

lemma isLPOptimal_def [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (v : Fin τ → (ιRes → ℕ) → ℝ) :
    N.IsLPOptimal v =
      (N.IsLPFeasible v ∧ ∀ v', N.IsLPFeasible v' → v 0 N.cap ≤ v' 0 N.cap) := by rfl

@[simp, grind =]
lemma isLPOptimal_iff [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {v : Fin τ → (ιRes → ℕ) → ℝ} :
    N.IsLPOptimal v ↔
      N.IsLPFeasible v ∧ ∀ v', N.IsLPFeasible v' → v 0 N.cap ≤ v' 0 N.cap := by rfl

end Model

end NRMNetwork

end Papers.arxiv_2502_16830
