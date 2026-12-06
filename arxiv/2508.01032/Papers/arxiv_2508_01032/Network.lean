module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Hosseini, Borzou Rostami, Mojtaba
   Araghi, "Service Time Window Design in Last-Mile Delivery", arXiv:2508.01032,
   https://arxiv.org/abs/2508.01032. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Topology.Algebra.Monoid

/-!
# Delivery Network, Service Time Window Costs, and Route Polytope

This module formalizes the foundational network model, arrival time and time window cost
functions, and the integrated routing polytope $S_{xy}$ from Sections 2 and 4 of
"Service Time Window Design in Last-Mile Delivery" (`arXiv:2508.01032`):

1. **Network carriers and window penalty weights** (`NetworkArc`, `Customer`,
   `TimeWindowWeights`): directed arc subtypes on a `Digraph V`, customer subtypes `k ≠ depot`,
   and penalty parameters $a_w, a_\ell, a_u \in (0, 1]$ with ratio sum
   $a_w / a_\ell + a_w / a_u$.
2. **Arrival time and window cost** (`arrivalTime`, `arrivalTimeVec`, `earliness`, `tardiness`,
   `windowCost`, `IsWindowFeasible`): linear arrival times on `EuclideanSpace ℝ A` (with
   continuity and Borel measurability), earliness/tardiness hinge penalties, weighted cost
   $\mathcal{H}^k$, and feasibility $0 \le \ell \le u$.
3. **Route polytope $S_{xy}$** (`IsRouteFlow`): subtour-free Hamiltonian cycle characterization via
   1-factor permutations (`IsRouteFlow.exists_succ`, `IsRouteFlow.oneFactorPerm`,
   `IsRouteFlow.exists_isDirectedCycle`, `IsRouteFlow.hasDirectedHamiltonCycle`), automatic
   integrality and cycle-prefix indicator structure (`IsRouteFlow.y_eq_cycle_prefix_indicator`,
   `IsRouteFlow.y_mem_zero_one`), the converse construction (`isRouteFlow_of_isDirectedCycle`),
   and non-vacuity and non-tautology witnesses on `Fin 3`.

All results are proved under standard Lean axioms.
-/

public section

open Finset

namespace Papers.arxiv_2508_01032

/-! ### Section 1: Delivery Network Carriers and Penalty Weights -/

section Carriers

/-- Directed arcs of a delivery network modeled by `D : Digraph V`. -/
abbrev NetworkArc {V : Type*} (D : Digraph V) : Type _ :=
  {a : V × V // D.Adj a.1 a.2}

/-- Customer vertices `V₀ = V \ {depot}` excluding the depot vertex. -/
abbrev Customer {V : Type*} (depot : V) : Type _ :=
  {k : V // k ≠ depot}

/-- Service time window penalty weights `a_w, a_ℓ, a_u ∈ (0, 1]` for a customer. -/
structure TimeWindowWeights where
  /-- Penalty weight `a_w` on time window width `u - ℓ`. -/
  aW : ℝ
  /-- Penalty weight `a_ℓ` on earliness. -/
  aL : ℝ
  /-- Penalty weight `a_u` on tardiness. -/
  aU : ℝ
  aW_pos : 0 < aW
  aL_pos : 0 < aL
  aU_pos : 0 < aU
  aW_le_one : aW ≤ 1
  aL_le_one : aL ≤ 1
  aU_le_one : aU ≤ 1

namespace TimeWindowWeights

/-- Sum of risk-tolerance ratios `a_w / a_ℓ + a_w / a_u`. -/
@[expose] noncomputable def ratioSum (w : TimeWindowWeights) : ℝ :=
  w.aW / w.aL + w.aW / w.aU

/-- Definitional unfolding of `TimeWindowWeights.ratioSum`. -/
lemma ratioSum_def (w : TimeWindowWeights) :
    w.ratioSum = w.aW / w.aL + w.aW / w.aU := rfl

/-- Nonnegativity of `aW`. -/
theorem aW_nonneg (w : TimeWindowWeights) : 0 ≤ w.aW := w.aW_pos.le

/-- Nonnegativity of `aL`. -/
theorem aL_nonneg (w : TimeWindowWeights) : 0 ≤ w.aL := w.aL_pos.le

/-- Nonnegativity of `aU`. -/
theorem aU_nonneg (w : TimeWindowWeights) : 0 ≤ w.aU := w.aU_pos.le

/-- Positivity of `TimeWindowWeights.ratioSum`. -/
theorem ratioSum_pos (w : TimeWindowWeights) : 0 < w.ratioSum :=
  add_pos (div_pos w.aW_pos w.aL_pos) (div_pos w.aW_pos w.aU_pos)

end TimeWindowWeights

end Carriers

/-! ### Section 2: Arrival Time, Hinge Metrics, and Window Cost -/

section ArrivalAndCost

/-- Arrival time `τ(y, t) = ∑ a, y a * t a` along route vector `y` and travel times
`t : EuclideanSpace ℝ A`. -/
@[expose] def arrivalTime {A : Type*} [Fintype A] (y : A → ℝ) (t : EuclideanSpace ℝ A) : ℝ :=
  ∑ a : A, y a * t.ofLp a

/-- Definitional unfolding of `arrivalTime`. -/
lemma arrivalTime_def {A : Type*} [Fintype A] (y : A → ℝ) (t : EuclideanSpace ℝ A) :
    arrivalTime y t = ∑ a : A, y a * t.ofLp a := rfl

/-- Arrival time `y ⬝ᵥ t` on plain coordinate vectors `y t : A → ℝ`. -/
@[expose] def arrivalTimeVec {A : Type*} [Fintype A] (y t : A → ℝ) : ℝ :=
  ∑ a : A, y a * t a

/-- Definitional unfolding of `arrivalTimeVec`. -/
lemma arrivalTimeVec_def {A : Type*} [Fintype A] (y t : A → ℝ) :
    arrivalTimeVec y t = ∑ a : A, y a * t a := rfl

/-- Identification of `arrivalTime y t` with the dot product `y ⬝ᵥ t.ofLp`. -/
@[simp] theorem arrivalTime_eq_dotProduct {A : Type*} [Fintype A]
    (y : A → ℝ) (t : EuclideanSpace ℝ A) :
    arrivalTime y t = y ⬝ᵥ t.ofLp := rfl

/-- Identification of `arrivalTimeVec y t` with the dot product `y ⬝ᵥ t`. -/
@[simp] theorem arrivalTimeVec_eq_dotProduct {A : Type*} [Fintype A] (y t : A → ℝ) :
    arrivalTimeVec y t = y ⬝ᵥ t := rfl

/-- Compatibility between `arrivalTime` and `arrivalTimeVec`. -/
theorem arrivalTime_eq_arrivalTimeVec {A : Type*} [Fintype A]
    (y : A → ℝ) (t : EuclideanSpace ℝ A) :
    arrivalTime y t = arrivalTimeVec y t.ofLp := rfl

/-- Inner-product representation `arrivalTime y t = inner ℝ (WithLp.toLp 2 y) t`. -/
theorem arrivalTime_eq_inner {A : Type*} [Fintype A]
    (y : A → ℝ) (t : EuclideanSpace ℝ A) :
    arrivalTime y t = inner ℝ (WithLp.toLp 2 y) t := by
  rw [arrivalTime_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- For fixed `y`, `arrivalTime y` is continuous on `EuclideanSpace ℝ A`. -/
theorem continuous_arrivalTime {A : Type*} [Fintype A] (y : A → ℝ) :
    Continuous (arrivalTime y) := by
  rw [show arrivalTime y = fun t : EuclideanSpace ℝ A ↦ ∑ a : A, y a * t.ofLp a from rfl]
  refine continuous_finsetSum _ fun a _ ↦ ?_
  exact continuous_const.mul ((continuous_apply a).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A ↦ ℝ)).continuous)

/-- For fixed `y`, `arrivalTime y` is Borel measurable on `EuclideanSpace ℝ A`. -/
theorem measurable_arrivalTime {A : Type*} [Fintype A] (y : A → ℝ) :
    Measurable (arrivalTime y) :=
  (continuous_arrivalTime y).measurable

/-- Nonnegativity of `arrivalTime y t` under componentwise nonnegativity. -/
theorem arrivalTime_nonneg {A : Type*} [Fintype A] {y : A → ℝ} {t : EuclideanSpace ℝ A}
    (hy : ∀ a, 0 ≤ y a) (ht : ∀ a, 0 ≤ t.ofLp a) : 0 ≤ arrivalTime y t :=
  sum_nonneg fun a _ ↦ mul_nonneg (hy a) (ht a)

/-- Earliness hinge metric `h_ℓ(τ, ℓ) = max (ℓ - τ) 0`. -/
@[expose] def earliness (τ l : ℝ) : ℝ := max (l - τ) 0

/-- Definitional unfolding of `earliness`. -/
lemma earliness_def (τ l : ℝ) : earliness τ l = max (l - τ) 0 := rfl

/-- Nonnegativity of `earliness`. -/
@[simp] theorem earliness_nonneg (τ l : ℝ) : 0 ≤ earliness τ l := le_max_right _ _

/-- `earliness τ l` vanishes whenever `l ≤ τ`. -/
@[simp] theorem earliness_eq_zero_of_le {τ l : ℝ} (h : l ≤ τ) : earliness τ l = 0 :=
  max_eq_right (sub_nonpos.mpr h)

/-- `earliness τ l` equals `l - τ` whenever `τ ≤ l`. -/
theorem earliness_eq_sub_of_le {τ l : ℝ} (h : τ ≤ l) : earliness τ l = l - τ :=
  max_eq_left (sub_nonneg.mpr h)

/-- Characterization of when `earliness τ l` vanishes. -/
theorem earliness_eq_zero_iff {τ l : ℝ} : earliness τ l = 0 ↔ l ≤ τ := by
  rw [earliness_def, max_eq_right_iff, sub_nonpos]

/-- Tardiness hinge metric `h_u(τ, u) = max (τ - u) 0`. -/
@[expose] def tardiness (τ u : ℝ) : ℝ := max (τ - u) 0

/-- Definitional unfolding of `tardiness`. -/
lemma tardiness_def (τ u : ℝ) : tardiness τ u = max (τ - u) 0 := rfl

/-- Nonnegativity of `tardiness`. -/
@[simp] theorem tardiness_nonneg (τ u : ℝ) : 0 ≤ tardiness τ u := le_max_right _ _

/-- `tardiness τ u` vanishes whenever `τ ≤ u`. -/
@[simp] theorem tardiness_eq_zero_of_le {τ u : ℝ} (h : τ ≤ u) : tardiness τ u = 0 :=
  max_eq_right (sub_nonpos.mpr h)

/-- `tardiness τ u` equals `τ - u` whenever `u ≤ τ`. -/
theorem tardiness_eq_sub_of_le {τ u : ℝ} (h : u ≤ τ) : tardiness τ u = τ - u :=
  max_eq_left (sub_nonneg.mpr h)

/-- Characterization of when `tardiness τ u` vanishes. -/
theorem tardiness_eq_zero_iff {τ u : ℝ} : tardiness τ u = 0 ↔ τ ≤ u := by
  rw [tardiness_def, max_eq_right_iff, sub_nonpos]

/-- Service time window cost `a_w * (u - ℓ) + a_ℓ * h_ℓ(ℓ) + a_u * h_u(u)`. -/
@[expose] def windowCost (aW aL aU : ℝ) (hL hU : ℝ → ℝ) (l u : ℝ) : ℝ :=
  aW * (u - l) + aL * hL l + aU * hU u

/-- Definitional unfolding of `windowCost`. -/
lemma windowCost_def (aW aL aU : ℝ) (hL hU : ℝ → ℝ) (l u : ℝ) :
    windowCost aW aL aU hL hU l u = aW * (u - l) + aL * hL l + aU * hU u := rfl

/-- Evaluation of `windowCost`. -/
@[simp] theorem windowCost_apply (aW aL aU : ℝ) (hL hU : ℝ → ℝ) (l u : ℝ) :
    windowCost aW aL aU hL hU l u = aW * (u - l) + aL * hL l + aU * hU u := rfl

/-- Feasibility of a service time window `[ℓ, u]`: `0 ≤ ℓ ∧ ℓ ≤ u`. -/
@[expose] def IsWindowFeasible (l u : ℝ) : Prop := 0 ≤ l ∧ l ≤ u

/-- Definitional unfolding of `IsWindowFeasible`. -/
lemma isWindowFeasible_def (l u : ℝ) : IsWindowFeasible l u = (0 ≤ l ∧ l ≤ u) := rfl

/-- Characterization of `IsWindowFeasible`. -/
@[simp, grind =] theorem isWindowFeasible_iff {l u : ℝ} :
    IsWindowFeasible l u ↔ 0 ≤ l ∧ l ≤ u := .rfl

/-- Lower bound nonnegativity from `IsWindowFeasible`. -/
theorem IsWindowFeasible.nonneg_left {l u : ℝ} (h : IsWindowFeasible l u) : 0 ≤ l := h.1

/-- Ordering `l ≤ u` from `IsWindowFeasible`. -/
theorem IsWindowFeasible.le {l u : ℝ} (h : IsWindowFeasible l u) : l ≤ u := h.2

/-- Upper bound nonnegativity from `IsWindowFeasible`. -/
theorem IsWindowFeasible.nonneg_right {l u : ℝ} (h : IsWindowFeasible l u) : 0 ≤ u :=
  h.1.trans h.2

end ArrivalAndCost

/-! ### Section 3: Route Polytope `S_xy` and Hamiltonian Cycle Characterization -/

section RoutePolytope

/-- Membership in the feasible route polytope `S_{xy}` (`eq:routes`): binary arc selection
`x ∈ {0, 1}^{|A|}`, nonnegative customer flow `y ≥ 0`, unit out-degree and in-degree constraints
on `x`, single-unit depot-to-customer flow conservation for `y^k`, and coupling `y^k ≤ x`. -/
@[expose] def IsRouteFlow {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (depot : V)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) : Prop :=
  (∀ a, x a = 0 ∨ x a = 1) ∧
  (∀ k a, 0 ≤ y k a) ∧
  (∀ i, (∑ a : NetworkArc D with a.1.1 = i, x a) = 1) ∧
  (∀ i, (∑ a : NetworkArc D with a.1.2 = i, x a) = 1) ∧
  (∀ k : Customer depot, ∀ i : V,
    (∑ a : NetworkArc D with a.1.1 = i, y k a) -
      (∑ a : NetworkArc D with a.1.2 = i, y k a) =
      if i = depot then 1 else if i = k.1 then -1 else 0) ∧
  (∀ k a, y k a ≤ x a)

/-- Definitional unfolding of `IsRouteFlow`. -/
lemma isRouteFlow_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (depot : V)
    (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ) :
    IsRouteFlow D depot x y =
      ((∀ a, x a = 0 ∨ x a = 1) ∧
      (∀ k a, 0 ≤ y k a) ∧
      (∀ i, (∑ a : NetworkArc D with a.1.1 = i, x a) = 1) ∧
      (∀ i, (∑ a : NetworkArc D with a.1.2 = i, x a) = 1) ∧
      (∀ k : Customer depot, ∀ i : V,
        (∑ a : NetworkArc D with a.1.1 = i, y k a) -
          (∑ a : NetworkArc D with a.1.2 = i, y k a) =
          if i = depot then 1 else if i = k.1 then -1 else 0) ∧
      (∀ k a, y k a ≤ x a)) := rfl

private lemma sum_out_eq_of_support {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (σ : V → V) (hσ : ∀ i, D.Adj i (σ i))
    (f : NetworkArc D → ℝ) (hf : ∀ a : NetworkArc D, a.1.2 ≠ σ a.1.1 → f a = 0) (i : V) :
    (∑ a : NetworkArc D with a.1.1 = i, f a) = f ⟨(i, σ i), hσ i⟩ := by
  have hmem : (⟨(i, σ i), hσ i⟩ : NetworkArc D) ∈
      univ.filter (fun a : NetworkArc D ↦ a.1.1 = i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  refine Finset.sum_eq_single _ (fun a ha hne ↦ ?_) (fun hn ↦ absurd hmem hn)
  have ha1 : a.1.1 = i := (Finset.mem_filter.mp ha).2
  exact hf a fun heq ↦ hne (Subtype.ext (Prod.ext ha1 (by simpa [ha1] using heq)))

private lemma sum_in_eq_of_support {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (σ : Equiv.Perm V) (hσ : ∀ i, D.Adj i (σ i))
    (f : NetworkArc D → ℝ) (hf : ∀ a : NetworkArc D, a.1.2 ≠ σ a.1.1 → f a = 0) (i : V) :
    (∑ a : NetworkArc D with a.1.2 = i, f a) =
      f ⟨(σ⁻¹ i, i), by simpa using hσ (σ⁻¹ i)⟩ := by
  let a₀ : NetworkArc D := ⟨(σ⁻¹ i, i), by simpa using hσ (σ⁻¹ i)⟩
  have hmem : a₀ ∈ univ.filter (fun a : NetworkArc D ↦ a.1.2 = i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  refine Finset.sum_eq_single a₀ (fun a ha hne ↦ ?_) (fun hn ↦ absurd hmem hn)
  have ha2 : a.1.2 = i := (Finset.mem_filter.mp ha).2
  refine hf a fun heq ↦ hne (Subtype.ext (Prod.ext ?_ ha2))
  refine σ.injective ?_
  simp [a₀, ← heq, ha2]

namespace IsRouteFlow

variable {V : Type*} [Fintype V] [DecidableEq V]
  {D : Digraph V} [DecidableRel D.Adj] {depot : V}
  {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}

/-- Binary integrality of `x` in `IsRouteFlow`. -/
theorem x_mem_zero_one (h : IsRouteFlow D depot x y) (a : NetworkArc D) :
    x a = 0 ∨ x a = 1 := h.1 a

/-- Nonnegativity of `y` in `IsRouteFlow`. -/
theorem y_nonneg (h : IsRouteFlow D depot x y) (k : Customer depot) (a : NetworkArc D) :
    0 ≤ y k a := h.2.1 k a

/-- Unit out-degree sum of `x` at vertex `i`. -/
theorem out_sum_x (h : IsRouteFlow D depot x y) (i : V) :
    (∑ a : NetworkArc D with a.1.1 = i, x a) = 1 := h.2.2.1 i

/-- Unit in-degree sum of `x` at vertex `i`. -/
theorem in_sum_x (h : IsRouteFlow D depot x y) (i : V) :
    (∑ a : NetworkArc D with a.1.2 = i, x a) = 1 := h.2.2.2.1 i

/-- Flow conservation for customer `k` at vertex `i`. -/
theorem flow_conservation (h : IsRouteFlow D depot x y) (k : Customer depot) (i : V) :
    (∑ a : NetworkArc D with a.1.1 = i, y k a) -
      (∑ a : NetworkArc D with a.1.2 = i, y k a) =
      if i = depot then 1 else if i = k.1 then -1 else 0 := h.2.2.2.2.1 k i

/-- Capacity coupling `y k a ≤ x a`. -/
theorem y_le_x (h : IsRouteFlow D depot x y) (k : Customer depot) (a : NetworkArc D) :
    y k a ≤ x a := h.2.2.2.2.2 k a

private lemma existsUnique_of_sum_eq_one {α : Type*} {S : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ S, f a = 0 ∨ f a = 1) (hsum : ∑ a ∈ S, f a = 1) :
    ∃! a, a ∈ S ∧ f a = 1 := by
  classical
  have hcard : ((S.filter fun a ↦ f a = 1).card : ℝ) = 1 := by
    calc ((S.filter fun a ↦ f a = 1).card : ℝ)
      _ = ∑ a ∈ S, if f a = 1 then (1 : ℝ) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          simp only [Nat.cast_one]
      _ = ∑ a ∈ S, f a := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rcases hf a ha with h0 | h1
          · simp [h0]
          · simp [h1]
      _ = 1 := hsum
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (Nat.cast_eq_one.mp hcard)
  have ha_mem : a ∈ S.filter fun b ↦ f b = 1 := ha ▸ Finset.mem_singleton_self a
  refine ⟨a, Finset.mem_filter.mp ha_mem, fun b hb ↦ ?_⟩
  have hb_mem : b ∈ S.filter fun c ↦ f c = 1 := Finset.mem_filter.mpr hb
  rw [ha, Finset.mem_singleton] at hb_mem
  exact hb_mem

/-- Every vertex `i` has a unique active outgoing arc `(i, j)` with `x = 1`. -/
theorem exists_succ (h : IsRouteFlow D depot x y) (i : V) :
    ∃! j : V, ∃ hij : D.Adj i j, x ⟨(i, j), hij⟩ = 1 := by
  obtain ⟨a, ⟨ha_src, ha_one⟩, ha_uniq⟩ :=
    existsUnique_of_sum_eq_one (fun a _ ↦ h.x_mem_zero_one a) (h.out_sum_x i)
  have ha_src' : a.1.1 = i := (Finset.mem_filter.mp ha_src).2
  refine ⟨a.1.2, ⟨ha_src' ▸ a.2, ?_⟩, fun j ⟨hij, hxj⟩ ↦ ?_⟩
  · have heq : (⟨(i, a.1.2), ha_src' ▸ a.2⟩ : NetworkArc D) = a :=
      Subtype.ext (Prod.ext ha_src'.symm rfl)
    rw [heq, ha_one]
  · have hmem : (⟨(i, j), hij⟩ : NetworkArc D) ∈ univ.filter (fun b : NetworkArc D ↦ b.1.1 = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact congrArg (fun b : NetworkArc D ↦ b.1.2) (ha_uniq ⟨(i, j), hij⟩ ⟨hmem, hxj⟩)

/-- Every vertex `j` has a unique active incoming arc `(i, j)` with `x = 1`. -/
theorem exists_pred (h : IsRouteFlow D depot x y) (j : V) :
    ∃! i : V, ∃ hij : D.Adj i j, x ⟨(i, j), hij⟩ = 1 := by
  obtain ⟨a, ⟨ha_dst, ha_one⟩, ha_uniq⟩ :=
    existsUnique_of_sum_eq_one (fun a _ ↦ h.x_mem_zero_one a) (h.in_sum_x j)
  have ha_dst' : a.1.2 = j := (Finset.mem_filter.mp ha_dst).2
  refine ⟨a.1.1, ⟨ha_dst' ▸ a.2, ?_⟩, fun i ⟨hij, hxj⟩ ↦ ?_⟩
  · have heq : (⟨(a.1.1, j), ha_dst' ▸ a.2⟩ : NetworkArc D) = a :=
      Subtype.ext (Prod.ext rfl ha_dst'.symm)
    rw [heq, ha_one]
  · have hmem : (⟨(i, j), hij⟩ : NetworkArc D) ∈ univ.filter (fun b : NetworkArc D ↦ b.1.2 = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact congrArg (fun b : NetworkArc D ↦ b.1.1) (ha_uniq ⟨(i, j), hij⟩ ⟨hmem, hxj⟩)

/-- The permutation `σ : Equiv.Perm V` mapping each vertex `i` to its unique active successor. -/
noncomputable def oneFactorPerm (h : IsRouteFlow D depot x y) : Equiv.Perm V := by
  classical
  let f : V → V := fun i ↦ (h.exists_succ i).choose
  have hf_spec : ∀ i : V, ∃ hij : D.Adj i (f i), x ⟨(i, f i), hij⟩ = 1 :=
    fun i ↦ (h.exists_succ i).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    obtain ⟨h₁, hx₁⟩ := hf_spec i₁
    obtain ⟨h₂, hx₂⟩ := hf_spec i₂
    exact (h.exists_pred (f i₂)).unique ⟨heq ▸ h₁, by simpa [heq] using hx₁⟩ ⟨h₂, hx₂⟩
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)

/-- `oneFactorPerm` is a directed 1-factor of `D`. -/
theorem isOneFactor_oneFactorPerm (h : IsRouteFlow D depot x y) :
    D.IsOneFactor h.oneFactorPerm :=
  Digraph.isOneFactor_iff.mpr fun i ↦ ((h.exists_succ i).choose_spec.1).choose

/-- Each active arc `(i, σ i)` has `x = 1`. -/
theorem x_oneFactorPerm_eq_one (h : IsRouteFlow D depot x y) (i : V) :
    x ⟨(i, h.oneFactorPerm i), h.isOneFactor_oneFactorPerm i⟩ = 1 :=
  ((h.exists_succ i).choose_spec.1).choose_spec

/-- An arc `a` has `x a = 1` if and only if `a.1.2 = h.oneFactorPerm a.1.1`. -/
theorem x_eq_one_iff (h : IsRouteFlow D depot x y) (a : NetworkArc D) :
    x a = 1 ↔ a.1.2 = h.oneFactorPerm a.1.1 := by
  constructor
  · intro hx
    exact (h.exists_succ a.1.1).unique ⟨a.2, hx⟩
      ⟨h.isOneFactor_oneFactorPerm a.1.1, h.x_oneFactorPerm_eq_one a.1.1⟩
  · intro heq
    have hsub : a = ⟨(a.1.1, h.oneFactorPerm a.1.1), h.isOneFactor_oneFactorPerm a.1.1⟩ :=
      Subtype.ext (Prod.ext rfl heq)
    rw [hsub, h.x_oneFactorPerm_eq_one a.1.1]

/-- Explicit `0`/`1` indicator formula for `x` via `h.oneFactorPerm`. -/
theorem x_eq_ite (h : IsRouteFlow D depot x y) (a : NetworkArc D) :
    x a = if a.1.2 = h.oneFactorPerm a.1.1 then 1 else 0 := by
  split_ifs with ha
  · exact (h.x_eq_one_iff a).mpr ha
  · exact (h.x_mem_zero_one a).resolve_right fun h1 ↦ ha ((h.x_eq_one_iff a).mp h1)

/-- Off the active 1-factor arcs, every customer flow `y k a` vanishes. -/
theorem y_eq_zero_of_ne (h : IsRouteFlow D depot x y) (k : Customer depot) {a : NetworkArc D}
    (ha : a.1.2 ≠ h.oneFactorPerm a.1.1) : y k a = 0 := by
  have hx0 : x a = 0 := by rw [h.x_eq_ite, ite_eq_right_iff.mpr fun h' ↦ absurd h' ha]
  linarith [h.y_nonneg k a, h.y_le_x k a]

/-- The `oneFactorPerm`-orbit starting at `depot` covers every vertex of `V` (no subtours). -/
theorem mem_permCycleList (h : IsRouteFlow D depot x y) (v : V) :
    v ∈ Digraph.permCycleList h.oneFactorPerm depot := by
  classical
  set σ := h.oneFactorPerm
  set S : Finset V := (Digraph.permCycleList σ depot).toFinset
  have hdepot : depot ∈ S :=
    List.mem_toFinset.mpr ((Digraph.mem_permCycleList_iff_sameCycle σ depot depot).mpr .rfl)
  have hS_inv : ∀ i : V, i ∈ S ↔ σ i ∈ S := fun i ↦ by
    simp only [S, List.mem_toFinset, Digraph.mem_permCycleList_iff_sameCycle]
    have hstep : σ.SameCycle i (σ i) := ⟨(1 : ℤ), by simp⟩
    exact ⟨fun hi ↦ hi.trans hstep, fun hsi ↦ hsi.trans hstep.symm⟩
  by_contra hv_not
  have hv_ne : v ≠ depot := fun heq ↦ hv_not (List.mem_toFinset.mp (by rw [heq]; exact hdepot))
  let k : Customer depot := ⟨v, hv_ne⟩
  have hsum := Finset.sum_congr (rfl : S = S) fun i _ ↦ h.flow_conservation k i
  have hRHS : (∑ i ∈ S, if i = depot then (1 : ℝ) else if i = k.1 then -1 else 0) = 1 := by
    have hk_not : k.1 ∉ S := fun hk ↦ hv_not (List.mem_toFinset.mp hk)
    calc (∑ i ∈ S, if i = depot then (1 : ℝ) else if i = k.1 then -1 else 0)
      _ = ∑ i ∈ S, if i = depot then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          split_ifs with hd hk
          · rfl
          · exact (hk_not (hk ▸ hi)).elim
          · rfl
      _ = 1 := by simp [Finset.sum_ite_eq', hdepot]
  have hout_collapse :
      (∑ i ∈ S, ∑ a : NetworkArc D with a.1.1 = i, y k a) =
        ∑ a : NetworkArc D, if a.1.1 ∈ S then y k a else 0 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [eq_comm]
  have hin_collapse :
      (∑ i ∈ S, ∑ a : NetworkArc D with a.1.2 = i, y k a) =
        ∑ a : NetworkArc D, if a.1.2 ∈ S then y k a else 0 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [eq_comm]
  have hLHS :
      (∑ i ∈ S, ((∑ a : NetworkArc D with a.1.1 = i, y k a) -
        (∑ a : NetworkArc D with a.1.2 = i, y k a))) = 0 := by
    rw [Finset.sum_sub_distrib, hout_collapse, hin_collapse, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.1.2 = σ a.1.1
    · simp only [ha, hS_inv a.1.1]
    · simp [h.y_eq_zero_of_ne k ha]
  rw [hLHS, hRHS] at hsum
  norm_num at hsum

/-- The `oneFactorPerm`-cycle from `depot` has length `Fintype.card V`. -/
theorem permCycleList_length (h : IsRouteFlow D depot x y) :
    (Digraph.permCycleList h.oneFactorPerm depot).length = Fintype.card V := by
  have hnd : (Digraph.permCycleList h.oneFactorPerm depot).Nodup :=
    Digraph.permCycleList_nodup h.oneFactorPerm depot
  have huniv : (Digraph.permCycleList h.oneFactorPerm depot).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v ↦ List.mem_toFinset.mpr (h.mem_permCycleList v)
  rw [← List.toFinset_card_of_nodup hnd, huniv, Finset.card_univ]

/-- The `oneFactorPerm`-cycle from `depot` starts with `depot`. -/
theorem permCycleList_head? (h : IsRouteFlow D depot x y) :
    (Digraph.permCycleList h.oneFactorPerm depot).head? = some depot := by
  have hcyc := h.isOneFactor_oneFactorPerm.isDirectedCycle_permCycleList depot
  have hpos : 0 < Function.minimalPeriod h.oneFactorPerm depot := by
    rw [← Digraph.permCycleList_length]
    exact hcyc.isDirectedPath.length_pos
  rw [List.head?_eq_some_head hcyc.ne_nil, Option.some.injEq, List.head_eq_getElem_zero]
  simp [Digraph.permCycleList_def]

/-- Every route flow `(x, y)` in `S_{xy}` induces a Hamiltonian directed cycle starting at
`depot`. -/
theorem exists_isDirectedCycle (h : IsRouteFlow D depot x y) :
    ∃ C : List V, D.IsDirectedCycle C ∧ C.length = Fintype.card V ∧ C.head? = some depot :=
  ⟨Digraph.permCycleList h.oneFactorPerm depot,
    h.isOneFactor_oneFactorPerm.isDirectedCycle_permCycleList depot,
    h.permCycleList_length, h.permCycleList_head?⟩

/-- Every route flow `(x, y)` in `S_{xy}` witnesses `D.HasDirectedHamiltonCycle`. -/
theorem hasDirectedHamiltonCycle (h : IsRouteFlow D depot x y) :
    D.HasDirectedHamiltonCycle :=
  let hcyc := h.isOneFactor_oneFactorPerm.isDirectedCycle_permCycleList depot
  hcyc.hasDirectedHamiltonCycle_of_length_eq_card h.permCycleList_length

private lemma out_sum_y_eq (h : IsRouteFlow D depot x y) (k : Customer depot) (i : V) :
    (∑ a : NetworkArc D with a.1.1 = i, y k a) =
      y k ⟨(i, h.oneFactorPerm i), h.isOneFactor_oneFactorPerm i⟩ :=
  sum_out_eq_of_support h.oneFactorPerm h.isOneFactor_oneFactorPerm (y k)
    (fun _ ha ↦ h.y_eq_zero_of_ne k ha) i

private lemma in_sum_y_eq (h : IsRouteFlow D depot x y) (k : Customer depot) (i : V) :
    (∑ a : NetworkArc D with a.1.2 = i, y k a) =
      y k ⟨(h.oneFactorPerm⁻¹ i, i), by
        simpa using h.isOneFactor_oneFactorPerm (h.oneFactorPerm⁻¹ i)⟩ :=
  sum_in_eq_of_support h.oneFactorPerm h.isOneFactor_oneFactorPerm (y k)
    (fun _ ha ↦ h.y_eq_zero_of_ne k ha) i

/-- Exact prefix-indicator characterization of `y k` along the Hamiltonian cycle from `depot`
(proving automatic integrality of `y` from `0 ≤ y ≤ x` and flow conservation). -/
theorem y_eq_cycle_prefix_indicator (h : IsRouteFlow D depot x y) (k : Customer depot) :
    let σ := h.oneFactorPerm
    let C := Digraph.permCycleList σ depot
    ∀ a : NetworkArc D,
      y k a = if a.1.2 = σ a.1.1 ∧ C.idxOf a.1.1 < C.idxOf k.1 then 1 else 0 := by
  intro σ C
  have hcyc := h.isOneFactor_oneFactorPerm.isDirectedCycle_permCycleList depot
  have hClen : C.length = Fintype.card V := h.permCycleList_length
  have hper : Function.minimalPeriod σ depot = Fintype.card V := by
    simpa [C, Digraph.permCycleList_length] using hClen
  have hC_get : ∀ {r : ℕ} (hr : r < Fintype.card V), C[r]'(hClen ▸ hr) = (σ^[r]) depot :=
    fun hr ↦ by simp [C, Digraph.permCycleList_def]
  have hC_idxOf : ∀ {r : ℕ} (hr : r < Fintype.card V), C.idxOf ((σ^[r]) depot) = r := by
    intro r hr
    have hidx : C.idxOf (C[r]'(hClen ▸ hr)) = r := by
      simpa [List.get_eq_getElem] using List.get_idxOf hcyc.nodup ⟨r, hClen ▸ hr⟩
    simpa [hC_get hr] using hidx
  have hk_mem : k.1 ∈ C := h.mem_permCycleList k.1
  let m : ℕ := C.idxOf k.1
  have hm_lt : m < Fintype.card V := hClen ▸ (List.idxOf_lt_length_iff.mpr hk_mem)
  have hm_eq : (σ^[m]) depot = k.1 := by
    rw [← hC_get hm_lt]; exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hk_mem)
  have hm_pos : 0 < m := by
    by_contra hm0
    exact k.2 (by simpa [show m = 0 by omega] using hm_eq.symm)
  let z : ℕ → ℝ := fun r ↦ y k ⟨(σ^[r] depot, σ (σ^[r] depot)), h.isOneFactor_oneFactorPerm _⟩
  have hz_ge : ∀ r, 0 ≤ z r := fun r ↦ h.y_nonneg k _
  have hz_le : ∀ r, z r ≤ 1 := fun r ↦ by
    have := h.y_le_x k ⟨(σ^[r] depot, σ (σ^[r] depot)), h.isOneFactor_oneFactorPerm _⟩
    rwa [h.x_oneFactorPerm_eq_one] at this
  have hN_pos : 0 < Fintype.card V := lt_trans hm_pos hm_lt
  have hpred_depot : σ⁻¹ depot = (σ^[Fintype.card V - 1]) depot := by
    apply σ.injective
    have hinv : σ (σ⁻¹ depot) = depot := by simp
    rw [hinv, ← Function.iterate_succ_apply' σ (Fintype.card V - 1) depot,
      show (Fintype.card V - 1).succ = Fintype.card V by omega, ← hper]
    exact Function.iterate_minimalPeriod.symm
  have hz0 : z 0 = 1 := by
    have hfc := h.flow_conservation k depot
    rw [h.out_sum_y_eq k depot, h.in_sum_y_eq k depot, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
      at hfc
    have ha_in : (⟨(h.oneFactorPerm⁻¹ depot, depot), by
        simpa using h.isOneFactor_oneFactorPerm (h.oneFactorPerm⁻¹ depot)⟩ : NetworkArc D) =
        ⟨((σ^[Fintype.card V - 1]) depot, σ ((σ^[Fintype.card V - 1]) depot)),
          h.isOneFactor_oneFactorPerm _⟩ :=
      Subtype.ext (Prod.ext hpred_depot (by simpa using congrArg σ hpred_depot))
    change z 0 - y k ⟨(h.oneFactorPerm⁻¹ depot, depot), _⟩ = 1 at hfc
    rw [ha_in] at hfc
    change z 0 - z (Fintype.card V - 1) = 1 at hfc
    linarith [hz_le 0, hz_ge (Fintype.card V - 1)]
  have hz_formula : ∀ r, r < Fintype.card V → z r = if r < m then 1 else 0 := by
    intro r
    induction r with
    | zero => intro _; simp [hm_pos, hz0]
    | succ r ih =>
      intro hr1
      have hr : r < Fintype.card V := by omega
      have ih' := ih hr
      have hne_depot : (σ^[r + 1]) depot ≠ depot := by
        intro heq
        have h0 : C.idxOf depot = 0 := by simpa using hC_idxOf hN_pos
        have hidx := congrArg C.idxOf heq
        rw [hC_idxOf hr1, h0] at hidx; omega
      have hfc := h.flow_conservation k ((σ^[r + 1]) depot)
      rw [h.out_sum_y_eq k _, h.in_sum_y_eq k _,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hne_depot] at hfc
      have hpred_r : h.oneFactorPerm⁻¹ ((σ^[r + 1]) depot) = (σ^[r]) depot := by
        simp [σ, Function.iterate_succ_apply']
      have ha_in : (⟨(h.oneFactorPerm⁻¹ ((σ^[r + 1]) depot), (σ^[r + 1]) depot), by
          simpa using h.isOneFactor_oneFactorPerm (h.oneFactorPerm⁻¹ ((σ^[r + 1]) depot))⟩ :
          NetworkArc D) =
          ⟨((σ^[r]) depot, σ ((σ^[r]) depot)), h.isOneFactor_oneFactorPerm _⟩ :=
        Subtype.ext (Prod.ext hpred_r (Function.iterate_succ_apply' σ r depot))
      have h_eq_k : (σ^[r + 1]) depot = k.1 ↔ r + 1 = m := by
        refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq, hm_eq]⟩
        have hidx := congrArg C.idxOf heq
        rwa [hC_idxOf hr1] at hidx
      change z (r + 1) - y k ⟨(h.oneFactorPerm⁻¹ ((σ^[r + 1]) depot), (σ^[r + 1]) depot), _⟩ = _
        at hfc
      rw [ha_in] at hfc
      change z (r + 1) - z r = if (σ^[r + 1]) depot = k.1 then -1 else 0 at hfc
      simp_rw [h_eq_k] at hfc
      by_cases hlt : r + 1 < m
      · have hr_lt : r < m := by omega
        have hne_m : r + 1 ≠ m := by omega
        simp only [hlt, ↓reduceIte, hr_lt, hne_m] at ih' hfc ⊢; linarith
      · by_cases heq_m : r + 1 = m
        · have hr_lt : r < m := by omega
          simp only [heq_m, lt_self_iff_false, ↓reduceIte, hr_lt] at ih' hfc ⊢; linarith
        · have hnot_r : ¬ r < m := by omega
          simp only [hlt, ↓reduceIte, hnot_r, heq_m] at ih' hfc ⊢; linarith
  intro a
  by_cases ha : a.1.2 = σ a.1.1
  · have ha_mem : a.1.1 ∈ C := h.mem_permCycleList a.1.1
    let r : ℕ := C.idxOf a.1.1
    have hr_lt : r < Fintype.card V := hClen ▸ (List.idxOf_lt_length_iff.mpr ha_mem)
    have hr_eq : (σ^[r]) depot = a.1.1 := by
      rw [← hC_get hr_lt]; exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha_mem)
    have ha_sub : a = ⟨((σ^[r]) depot, σ ((σ^[r]) depot)), h.isOneFactor_oneFactorPerm _⟩ :=
      Subtype.ext (Prod.ext hr_eq.symm (by rw [ha, hr_eq]))
    have hy_eq : y k a = z r := by rw [ha_sub]
    rw [hy_eq, hz_formula r hr_lt]; simp [ha, r, m]
  · simp [ha, h.y_eq_zero_of_ne k ha]

/-- Automatic `{0, 1}` integrality of `y` for every `(x, y)` in `IsRouteFlow`. -/
theorem y_mem_zero_one (h : IsRouteFlow D depot x y) (k : Customer depot) (a : NetworkArc D) :
    y k a = 0 ∨ y k a = 1 := by
  rw [h.y_eq_cycle_prefix_indicator k a]
  split_ifs <;> simp

end IsRouteFlow

/-- Arc indicator `x` associated with a vertex list `C`. -/
@[expose] def routeXOfCycle {V : Type*} [DecidableEq V] {D : Digraph V}
    (C : List V) (a : NetworkArc D) : ℝ :=
  if h : a.1.1 ∈ C then
    have hlen : 0 < C.length := lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.mpr h)
    if a.1.2 = C[(C.idxOf a.1.1 + 1) % C.length]'(Nat.mod_lt _ hlen) then 1 else 0
  else 0

/-- Definitional unfolding of `routeXOfCycle`. -/
lemma routeXOfCycle_def {V : Type*} [DecidableEq V] {D : Digraph V}
    (C : List V) (a : NetworkArc D) :
    routeXOfCycle C a =
      if h : a.1.1 ∈ C then
        have hlen : 0 < C.length := lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.mpr h)
        if a.1.2 = C[(C.idxOf a.1.1 + 1) % C.length]'(Nat.mod_lt _ hlen) then 1 else 0
      else 0 := rfl

/-- Customer path-prefix indicator `y^k` associated with a vertex list `C`. -/
@[expose] def routeYOfCycle {V : Type*} [DecidableEq V] {D : Digraph V} {depot : V}
    (C : List V) (k : Customer depot) (a : NetworkArc D) : ℝ :=
  if h : a.1.1 ∈ C then
    have hlen : 0 < C.length := lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.mpr h)
    if a.1.2 = C[(C.idxOf a.1.1 + 1) % C.length]'(Nat.mod_lt _ hlen) ∧
        C.idxOf a.1.1 < C.idxOf k.1 then 1 else 0
  else 0

/-- Definitional unfolding of `routeYOfCycle`. -/
lemma routeYOfCycle_def {V : Type*} [DecidableEq V] {D : Digraph V} {depot : V}
    (C : List V) (k : Customer depot) (a : NetworkArc D) :
    routeYOfCycle C k a =
      if h : a.1.1 ∈ C then
        have hlen : 0 < C.length := lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.mpr h)
        if a.1.2 = C[(C.idxOf a.1.1 + 1) % C.length]'(Nat.mod_lt _ hlen) ∧
            C.idxOf a.1.1 < C.idxOf k.1 then 1 else 0
      else 0 := rfl

private lemma permCycleList_next_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {depot : V}
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    (h : IsRouteFlow D depot x y) (v : V) :
    let σ := h.oneFactorPerm
    let C := Digraph.permCycleList σ depot
    have hmem : v ∈ C := h.mem_permCycleList v
    have hlen : 0 < C.length := lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.mpr hmem)
    C[(C.idxOf v + 1) % C.length]'(Nat.mod_lt _ hlen) = σ v := by
  intro σ C hmem hlen
  have hClen : C.length = Fintype.card V := h.permCycleList_length
  have hper : Function.minimalPeriod σ depot = Fintype.card V := by
    simpa [C, Digraph.permCycleList_length] using hClen
  let r : ℕ := C.idxOf v
  have hr_lt : r < C.length := List.idxOf_lt_length_iff.mpr hmem
  have hC_get : ∀ {s : ℕ} (hs : s < C.length), C[s]'hs = (σ^[s]) depot := fun {s} hs ↦ by
    simp [C, Digraph.permCycleList_def]
  have hv_eq : (σ^[r]) depot = v := by rw [← hC_get hr_lt]; exact List.getElem_idxOf hr_lt
  by_cases hlast : r + 1 < C.length
  · have hidx : C[(r + 1) % C.length]'(Nat.mod_lt _ hlen) = C[r + 1]'hlast := by
      simp [Nat.mod_eq_of_lt hlast]
    rw [hidx, hC_get hlast, Function.iterate_succ_apply' σ r depot, hv_eq]
  · have hrc : r + 1 = C.length := by omega
    have hidx : C[(r + 1) % C.length]'(Nat.mod_lt _ hlen) = C[0]'hlen := by simp [hrc]
    rw [hidx, hC_get hlen, Function.iterate_zero_apply]
    have hstep : σ ((σ^[r]) depot) = depot := by
      rw [← Function.iterate_succ_apply' σ r depot, show r.succ = C.length by omega, hClen, ← hper]
      exact Function.iterate_minimalPeriod
    rw [← hv_eq, hstep]

/-- Compatibility of `IsRouteFlow` with `routeXOfCycle` on `permCycleList`. -/
theorem IsRouteFlow.x_eq_routeX_of_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {depot : V}
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    (h : IsRouteFlow D depot x y) (a : NetworkArc D) :
    x a = routeXOfCycle (Digraph.permCycleList h.oneFactorPerm depot) a := by
  have ha_mem : a.1.1 ∈ Digraph.permCycleList h.oneFactorPerm depot := h.mem_permCycleList a.1.1
  rw [h.x_eq_ite, routeXOfCycle]
  simp only [ha_mem, ↓reduceDIte, permCycleList_next_eq h a.1.1]

/-- Compatibility of `IsRouteFlow` with `routeYOfCycle` on `permCycleList`. -/
theorem IsRouteFlow.y_eq_routeY_of_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {depot : V}
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    (h : IsRouteFlow D depot x y) (k : Customer depot) (a : NetworkArc D) :
    y k a = routeYOfCycle (Digraph.permCycleList h.oneFactorPerm depot) k a := by
  have ha_mem : a.1.1 ∈ Digraph.permCycleList h.oneFactorPerm depot := h.mem_permCycleList a.1.1
  rw [h.y_eq_cycle_prefix_indicator k a, routeYOfCycle]
  simp only [ha_mem, ↓reduceDIte, permCycleList_next_eq h a.1.1]

private lemma pred_cycle_idx_succ {r n : ℕ} (hr : r < n) :
    (((r + n - 1) % n) + 1) % n = r := by
  by_cases hr0 : r = 0
  · have h1 : (0 + n - 1) % n = n - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hr0, h1, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have h1 : (r + n - 1) % n = r - 1 := by
      rw [show r + n - 1 = (r - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hr]

private noncomputable def cyclePerm {V : Type*} [Fintype V] [DecidableEq V]
    (C : List V) (hnd : C.Nodup) (hlen : C.length = Fintype.card V)
    (hpos : 0 < C.length) : Equiv.Perm V :=
  have hmem : ∀ v : V, v ∈ C := fun v ↦ List.mem_toFinset.mp
    ((Finset.eq_univ_of_card C.toFinset (by rw [List.toFinset_card_of_nodup hnd, hlen])) ▸
      Finset.mem_univ v)
  let hidx_lt : ∀ v : V, C.idxOf v < C.length := fun v ↦ List.idxOf_lt_length_iff.mpr (hmem v)
  let hget_idx : ∀ v : V, C[C.idxOf v]'(hidx_lt v) = v := fun v ↦ List.getElem_idxOf (hidx_lt v)
  let hidx_get : ∀ {r : ℕ} (hr : r < C.length), C.idxOf (C[r]'hr) = r :=
    fun hr ↦ by simp [hnd]
  { toFun := fun v ↦ C[(C.idxOf v + 1) % C.length]'(Nat.mod_lt _ hpos)
    invFun := fun v ↦ C[(C.idxOf v + C.length - 1) % C.length]'(Nat.mod_lt _ hpos)
    left_inv := fun v ↦ by
      have hr : C.idxOf v < C.length := hidx_lt v
      have h1 : C.idxOf (C[(C.idxOf v + 1) % C.length]'(Nat.mod_lt _ hpos)) =
          (C.idxOf v + 1) % C.length := hidx_get (Nat.mod_lt _ hpos)
      have h2 : (((C.idxOf v + 1) % C.length) + C.length - 1) % C.length = C.idxOf v := by
        by_cases hlast : C.idxOf v + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlast,
            show C.idxOf v + 1 + C.length - 1 = C.idxOf v + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have hrc : C.idxOf v + 1 = C.length := by omega
          rw [hrc, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      calc C[(C.idxOf (C[(C.idxOf v + 1) % C.length]'(Nat.mod_lt _ hpos)) + C.length - 1) %
            C.length]'(Nat.mod_lt _ hpos)
        _ = C[C.idxOf v]'hr := by congr 1; rw [h1, h2]
        _ = v := hget_idx v
    right_inv := fun v ↦ by
      have hr : C.idxOf v < C.length := hidx_lt v
      have h1 : C.idxOf (C[(C.idxOf v + C.length - 1) % C.length]'(Nat.mod_lt _ hpos)) =
          (C.idxOf v + C.length - 1) % C.length := hidx_get (Nat.mod_lt _ hpos)
      calc C[(C.idxOf (C[(C.idxOf v + C.length - 1) % C.length]'(Nat.mod_lt _ hpos)) + 1) %
            C.length]'(Nat.mod_lt _ hpos)
        _ = C[C.idxOf v]'hr := by congr 1; rw [h1, pred_cycle_idx_succ hr]
        _ = v := hget_idx v }

/-- Converse characterization: every Hamiltonian directed cycle `C` starting at `depot` produces
a valid route flow `(routeXOfCycle C, routeYOfCycle C)` in `S_{xy}`. -/
theorem isRouteFlow_of_isDirectedCycle {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {depot : V} {C : List V}
    (hC : D.IsDirectedCycle C) (hlen : C.length = Fintype.card V)
    (hhead : C.head? = some depot) :
    IsRouteFlow D depot (routeXOfCycle C) (routeYOfCycle C) := by
  have hCpos : 0 < C.length := hC.isDirectedPath.length_pos
  let σ : Equiv.Perm V := cyclePerm C hC.nodup hlen hCpos
  have hmem : ∀ v : V, v ∈ C := fun v ↦ List.mem_toFinset.mp
    ((Finset.eq_univ_of_card C.toFinset (by rw [List.toFinset_card_of_nodup hC.nodup, hlen])) ▸
      Finset.mem_univ v)
  have hidx_lt : ∀ v : V, C.idxOf v < C.length := fun v ↦ List.idxOf_lt_length_iff.mpr (hmem v)
  have hget_idx : ∀ v : V, C[C.idxOf v]'(hidx_lt v) = v := fun v ↦ List.getElem_idxOf (hidx_lt v)
  have hidx_get : ∀ {r : ℕ} (hr : r < C.length), C.idxOf (C[r]'hr) = r :=
    fun hr ↦ by simp [hC.nodup]
  have hσ_adj : ∀ v : V, D.Adj v (σ v) := by
    intro v
    have hv := hidx_lt v
    have hsucc : D.Adj (C[C.idxOf v]'hv) (C[(C.idxOf v + 1) % C.length]'(Nat.mod_lt _ hCpos)) := by
      by_cases hlast : C.idxOf v + 1 < C.length
      · have hget : C[(C.idxOf v + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[C.idxOf v + 1]'hlast :=
          by simp [Nat.mod_eq_of_lt hlast]
        rw [hget]; exact List.isChain_iff_getElem.mp hC.isChain _ hlast
      · have hrc : C.idxOf v + 1 = C.length := by omega
        have hget : C[(C.idxOf v + 1) % C.length]'(Nat.mod_lt _ hCpos) = C[0]'hCpos := by
          simp [hrc]
        have h1 : C[C.idxOf v]'hv = C.getLast hC.ne_nil := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have h2 : C[0]'hCpos = C.head hC.ne_nil := (List.head_eq_getElem_zero hC.ne_nil).symm
        rw [hget, h1, h2]; exact hC.adj_getLast_head
    rwa [hget_idx v] at hsucc
  have hX_simp : ∀ a : NetworkArc D,
      routeXOfCycle C a = if a.1.2 = σ a.1.1 then 1 else 0 := fun a ↦ by
    simp [routeXOfCycle, hmem a.1.1, σ, cyclePerm]
  have hY_simp : ∀ (k : Customer depot) (a : NetworkArc D),
      routeYOfCycle C k a =
        if a.1.2 = σ a.1.1 ∧ C.idxOf a.1.1 < C.idxOf k.1 then 1 else 0 := fun k a ↦ by
    simp [routeYOfCycle, hmem a.1.1, σ, cyclePerm]
  have hdepot0 : C.idxOf depot = 0 := by
    have h0 : C[0]'hCpos = depot := by
      have := (List.head?_eq_some_head hC.ne_nil).symm.trans hhead
      rw [Option.some.injEq] at this
      simpa [List.head_eq_getElem_zero] using this
    rw [← h0]; exact hidx_get hCpos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; rw [hX_simp]; split_ifs <;> simp
  · intro k a; rw [hY_simp]; split_ifs <;> norm_num
  · intro i
    rw [sum_out_eq_of_support σ hσ_adj _ (fun a ha ↦ by simp [hX_simp, ha]) i, hX_simp]
    simp
  · intro i
    rw [sum_in_eq_of_support σ hσ_adj _ (fun a ha ↦ by simp [hX_simp, ha]) i, hX_simp]
    simp
  · intro k i
    rw [sum_out_eq_of_support σ hσ_adj _ (fun a ha ↦ by simp [hY_simp, ha]) i,
      sum_in_eq_of_support σ hσ_adj _ (fun a ha ↦ by simp [hY_simp, ha]) i,
      hY_simp, hY_simp]
    have hinv_self : σ (σ⁻¹ i) = i := by simp
    simp only [hinv_self, true_and]
    set r := C.idxOf i
    set m := C.idxOf k.1
    have hm_pos : 0 < m := by
      by_contra hm0
      exact k.2 (by
        calc k.1 = C[m]'(hidx_lt k.1) := (hget_idx k.1).symm
          _ = C[C.idxOf depot]'(hidx_lt depot) := by congr 1; omega
          _ = depot := hget_idx depot)
    have hm_lt : m < C.length := hidx_lt k.1
    have hr_lt : r < C.length := hidx_lt i
    have hinv_idx : C.idxOf (σ⁻¹ i) = (r + C.length - 1) % C.length :=
      hidx_get (Nat.mod_lt _ hCpos)
    rw [hinv_idx]
    by_cases hi_dep : i = depot
    · have hr0 : r = 0 := by dsimp [r]; rw [hi_dep, hdepot0]
      simp [hi_dep, hr0, hm_pos, show ¬ C.length - 1 < m by omega]
    · have hr_pos : 0 < r := by
        by_contra hr0
        exact hi_dep (by
          calc i = C[r]'hr_lt := (hget_idx i).symm
            _ = C[C.idxOf depot]'(hidx_lt depot) := by congr 1; omega
            _ = depot := hget_idx depot)
      have hpred_eq : (r + C.length - 1) % C.length = r - 1 := by
        rw [show r + C.length - 1 = (r - 1) + C.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hpred_eq]
      by_cases hi_k : i = k.1
      · have hrm : r = m := by dsimp [r, m]; rw [hi_k]
        have hk_ne_dep : k.1 ≠ depot := k.2
        simp [hi_k, hk_ne_dep, hrm, show m - 1 < m by omega]
      · have hne_rm : r ≠ m := fun heq ↦ hi_k (by
          calc i = C[r]'hr_lt := (hget_idx i).symm
            _ = C[m]'hm_lt := by congr 1
            _ = k.1 := hget_idx k.1)
        simp [hi_dep, hi_k, show r < m ↔ r - 1 < m by omega]
  · intro k a
    rw [hX_simp, hY_simp]
    by_cases h1 : a.1.2 = σ a.1.1 <;> by_cases h2 : C.idxOf a.1.1 < C.idxOf k.1 <;> simp [h1, h2]

end RoutePolytope

/-! ### Section 4: Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Decidable adjacency instance for `Digraph.completeDigraph` in witness proofs. -/
local instance instDecidableRelCompleteDigraph (V : Type*) :
    DecidableRel (Digraph.completeDigraph V).Adj :=
  Digraph.Top.adjDecidable V

/-- Decidable adjacency instance for `Digraph.emptyDigraph` in witness proofs. -/
local instance instDecidableRelEmptyDigraph (V : Type*) :
    DecidableRel (Digraph.emptyDigraph V).Adj :=
  Digraph.Bot.adjDecidable V

/-- Non-vacuity witness on `Fin 3`: `Digraph.completeDigraph (Fin 3)` with `depot = 0` admits
a feasible route flow `(x, y)` in `S_{xy}` supported on `[0, 1, 2]`. -/
theorem exists_isRouteFlow_completeDigraph_fin3 :
    ∃ (x : NetworkArc (Digraph.completeDigraph (Fin 3)) → ℝ)
      (y : Customer (0 : Fin 3) → NetworkArc (Digraph.completeDigraph (Fin 3)) → ℝ),
      IsRouteFlow (Digraph.completeDigraph (Fin 3)) (0 : Fin 3) x y := by
  let C : List (Fin 3) := [0, 1, 2]
  have hC : (Digraph.completeDigraph (Fin 3)).IsDirectedCycle C := by
    refine ⟨List.cons_ne_nil _ _, by decide, ?_, trivial⟩
    simp [C, List.isChain_cons_cons, Digraph.completeDigraph]
  exact ⟨routeXOfCycle C, routeYOfCycle C,
    isRouteFlow_of_isDirectedCycle hC (by decide) rfl⟩

/-- Non-tautology witness on `Fin 3`: `Digraph.emptyDigraph (Fin 3)` admits no route flow. -/
theorem not_exists_isRouteFlow_emptyDigraph_fin3 :
    ¬ ∃ (x : NetworkArc (Digraph.emptyDigraph (Fin 3)) → ℝ)
      (y : Customer (0 : Fin 3) → NetworkArc (Digraph.emptyDigraph (Fin 3)) → ℝ),
      IsRouteFlow (Digraph.emptyDigraph (Fin 3)) (0 : Fin 3) x y := by
  rintro ⟨x, y, h⟩
  have hsum := h.out_sum_x 0
  have hemp : (univ.filter fun a : NetworkArc (Digraph.emptyDigraph (Fin 3)) ↦ a.1.1 = 0) = ∅ := by
    ext a
    exact False.elim a.2
  rw [hemp, Finset.sum_empty] at hsum
  norm_num at hsum

end Witnesses

end Papers.arxiv_2508_01032
