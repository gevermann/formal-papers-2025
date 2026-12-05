/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Rosolia, Marc Bataillou Almagro, George
   Iosifidis, Martin Gross, Georgios Paschos, "Speed-Aware Network Design: A Parametric
   Optimization Approach", arXiv:2506.20216, https://arxiv.org/abs/2506.20216v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_20216/README.md.
-/

public import Papers.arxiv_2506_20216.Defs

import Mathlib.Topology.Order.Real

/-!
# Minimum-Cost MCND-U (`P₁`), Multicommodity Flow Conservation, and Speed Variables

Formalization of Section 3.1 (`\eqref{eq:prob_formulation_cost}`) and the dependent speed-variable
map (`\eqref{eq:speed_variable}`) of Rosolia et al. (`arXiv:2506.20216`):

1. **Unsplittable binary path selection**: predicate `IsBinaryPathSel` (`x_p ∈ {0, 1}` and
   `∑_{p ∈ P_k} x_p = 1`) and unique active path existence `existsUnique_activePath`.
2. **Induced multicommodity link flow & `TauCeti` excess conservation**: `arcFlow` on
   `TauCeti.Assignment Hom ℝ`, exact equality `arcFlow_eq_sum_pathsTraversing` with
   `∑_k ∑_{p ∈ P_{k ∋ e}} v_k x_p`, and vertex-by-vertex `TauCeti.excessAt` balance
   (`excessAt_arcFlow`, zero net excess at consolidation hubs `excessAt_arcFlow_hub`, supply
   `-∑_{o_k = o} v_k` at origins, demand `+∑_{d_k = d} v_k` at destinations).
3. **Minimum-cost MCND-U program (`P₁`)**: feasibility `IsFeasibleP1`, truck deployment cost
   `truckDeploymentCost`, optimal cost `optCostP1`, optimality `IsOptimalP1`, and optimal solution
   attainment `exists_isOptimalP1`.
4. **Dependent speed variables (`z_{od}`)**: `speedVarOfPathSel` (`∑_{p ∈ P_k} w_p x_p`),
   unit-interval bounds, binary integrality under `IsBinaryPathSel`, and exact equivalence between
   `z_{od} = 1` and selecting a short active path.

## Main declarations

- `Papers.arxiv_2506_20216.IsBinaryPathSel`, `Papers.arxiv_2506_20216.existsUnique_activePath`,
  `Papers.arxiv_2506_20216.activePath`: unsplittable path selection and unique chosen path.
- `Papers.arxiv_2506_20216.arcFlow`, `Papers.arxiv_2506_20216.arcFlow_eq_sum_pathsTraversing`,
  `Papers.arxiv_2506_20216.excessAt_arcFlow`, `Papers.arxiv_2506_20216.excessAt_arcFlow_hub`:
  multicommodity link flow and flow conservation.
- `Papers.arxiv_2506_20216.IsFeasibleP1`, `Papers.arxiv_2506_20216.truckDeploymentCost`,
  `Papers.arxiv_2506_20216.optCostP1`, `Papers.arxiv_2506_20216.IsOptimalP1`,
  `Papers.arxiv_2506_20216.exists_isOptimalP1`: minimum-cost MCND-U
  (`\eqref{eq:prob_formulation_cost}`).
- `Papers.arxiv_2506_20216.speedVarOfPathSel`,
  `Papers.arxiv_2506_20216.speedVarOfPathSel_eq_one_iff`: speed variable `z_{od}`
  (`\eqref{eq:speed_variable}`).

## Source correspondence

Corresponds to Section 3.1–3.2 (`\eqref{eq:prob_formulation_cost}` and `\eqref{eq:speed_variable}`)
of `arXiv:2506.20216` (`sec3-model.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open BigOperators Finset TauCeti

namespace Papers.arxiv_2506_20216

section Model

variable {V : Type*} {Hom : V → V → Type*}
  [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
  {N : TransportNetwork V Hom} {K : Type*} [Fintype K] [DecidableEq K]
  (D : CommodityDemand N K)

/-! ### 1. Unsplittable Binary Path Selection -/

/-- Unsplittable binary path selection constraint: `x_p ∈ {0, 1}` for all `k, p` and
`∑_{p ∈ P_k} x_p = 1` for every commodity `k ∈ K`. -/
def IsBinaryPathSel (x : ∀ k, D.PathId k → ℝ) : Prop :=
  (∀ k (p : D.PathId k), x k p = 0 ∨ x k p = 1) ∧ (∀ k, ∑ p : D.PathId k, x k p = 1)

/-- Characterization of `IsBinaryPathSel`. -/
@[simp, grind =]
lemma isBinaryPathSel_iff (x : ∀ k, D.PathId k → ℝ) :
    IsBinaryPathSel D x ↔
      (∀ k (p : D.PathId k), x k p = 0 ∨ x k p = 1) ∧ (∀ k, ∑ p : D.PathId k, x k p = 1) :=
  Iff.rfl

theorem isBinaryPathSel_nonneg {x : ∀ k, D.PathId k → ℝ} (hx : IsBinaryPathSel D x)
    (k : K) (p : D.PathId k) : 0 ≤ x k p := by
  rcases hx.1 k p with h0 | h1 <;> linarith

theorem isBinaryPathSel_le_one {x : ∀ k, D.PathId k → ℝ} (hx : IsBinaryPathSel D x)
    (k : K) (p : D.PathId k) : x k p ≤ 1 := by
  rcases hx.1 k p with h0 | h1 <;> linarith

/-- Under `IsBinaryPathSel`, each commodity `k ∈ K` is assigned a unique active path `p₀ ∈ P_k`
with `x k p₀ = 1` and `x k p = 0` for all `p ≠ p₀`. -/
theorem existsUnique_activePath {x : ∀ k, D.PathId k → ℝ} (hx : IsBinaryPathSel D x) (k : K) :
    ∃! p₀ : D.PathId k, x k p₀ = 1 ∧ ∀ p : D.PathId k, p ≠ p₀ → x k p = 0 := by
  have hex : ∃ p₀ : D.PathId k, x k p₀ = 1 := by
    by_contra hno
    push Not at hno
    have hzero : ∑ p : D.PathId k, x k p = 0 :=
      Finset.sum_eq_zero fun p _ ↦ (hx.1 k p).resolve_right (hno p)
    linarith [hx.2 k]
  obtain ⟨p₀, hp₀⟩ := hex
  have hother : ∀ p : D.PathId k, p ≠ p₀ → x k p = 0 := by
    intro p hpne
    have hsplit := Finset.add_sum_erase Finset.univ (x k) (Finset.mem_univ p₀)
    have hle : x k p ≤ ∑ q ∈ Finset.univ.erase p₀, x k q :=
      Finset.single_le_sum (fun q _ ↦ isBinaryPathSel_nonneg D hx k q)
        (Finset.mem_erase.mpr ⟨hpne, Finset.mem_univ p⟩)
    have hnonneg := isBinaryPathSel_nonneg D hx k p
    linarith [hx.2 k]
  refine ⟨p₀, ⟨hp₀, hother⟩, fun p₁ hp₁ ↦ ?_⟩
  by_contra hne
  linarith [hother p₁ hne, hp₁.1]

/-- The unique active path chosen for commodity `k` under `hx : IsBinaryPathSel D x`. -/
noncomputable def activePath {x : ∀ k, D.PathId k → ℝ} (hx : IsBinaryPathSel D x) (k : K) :
    D.PathId k :=
  Classical.choose (existsUnique_activePath D hx k)

theorem activePath_spec {x : ∀ k, D.PathId k → ℝ} (hx : IsBinaryPathSel D x) (k : K) :
    x k (activePath D hx k) = 1 ∧
      ∀ p : D.PathId k, p ≠ activePath D hx k → x k p = 0 :=
  (Classical.choose_spec (existsUnique_activePath D hx k)).1

theorem activePath_eq_one {x : ∀ k, D.PathId k → ℝ} (hx : IsBinaryPathSel D x) (k : K) :
    x k (activePath D hx k) = 1 :=
  (activePath_spec D hx k).1

theorem activePath_eq_zero_of_ne {x : ∀ k, D.PathId k → ℝ} (hx : IsBinaryPathSel D x) (k : K)
    {p : D.PathId k} (hp : p ≠ activePath D hx k) : x k p = 0 :=
  (activePath_spec D hx k).2 p hp

/-! ### 2. Induced Multicommodity Link Flow and Excess Conservation -/

/-- Multicommodity link flow `arcFlow D x : TauCeti.Assignment Hom ℝ` obtained by summing
`TauCeti.walkAssignment (D.pathWalk k p) (D.volume k * x k p)` across all commodities and paths. -/
noncomputable def arcFlow (x : ∀ k, D.PathId k → ℝ) : TauCeti.Assignment Hom ℝ :=
  fun _ _ e ↦ ∑ k : K, ∑ p : D.PathId k, walkAssignment (D.pathWalk k p) (D.volume k * x k p) e

/-- Definitional unfolding of `arcFlow`. -/
lemma arcFlow_def (x : ∀ k, D.PathId k → ℝ) :
    arcFlow D x =
      fun _ _ e ↦ ∑ k : K, ∑ p : D.PathId k,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e := rfl

@[simp, grind =]
lemma arcFlow_apply (x : ∀ k, D.PathId k → ℝ) {u v : V} (e : Hom u v) :
    arcFlow D x e =
      ∑ k : K, ∑ p : D.PathId k, walkAssignment (D.pathWalk k p) (D.volume k * x k p) e := rfl

/-- On every directed link `e`, `arcFlow D x e` equals the total commodity flow
`∑_{k ∈ K} ∑_{p ∈ P_{k ∋ e}} v_k x_p` appearing in `\eqref{eq:prob_formulation_cost}`. -/
theorem arcFlow_eq_sum_pathsTraversing (x : ∀ k, D.PathId k → ℝ) {u v : V} (e : Hom u v) :
    arcFlow D x e =
      ∑ k : K, ∑ p ∈ pathsTraversing D k e, D.volume k * x k p := by
  rw [arcFlow_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pathsTraversing_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [walkAssignment_pathWalk_eq_ite]
  by_cases hp : (⟨u, v, e⟩ : Σ a b, Hom a b) ∈ (D.pathWalk k p).arrows <;> simp [hp]

theorem arcFlow_nonneg {x : ∀ k, D.PathId k → ℝ} (hx : ∀ k p, 0 ≤ x k p) :
    0 ≤ arcFlow D x := by
  intro u v e
  rw [arcFlow_eq_sum_pathsTraversing]
  exact Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (D.volume_nonneg k) (hx k p)

/-- Vertex-wise net excess `TauCeti.excessAt (arcFlow D x) v` of the multicommodity path flow:
equal to incoming commodity volume minus outgoing commodity volume whenever `∑_p x_{k,p} = 1`. -/
theorem excessAt_arcFlow {x : ∀ k, D.PathId k → ℝ} (hx : ∀ k, ∑ p : D.PathId k, x k p = 1)
    (v : V) :
    excessAt (arcFlow D x) v =
      (∑ k ∈ Finset.univ.filter (fun k : K ↦ D.dest k = v), D.volume k) -
        (∑ k ∈ Finset.univ.filter (fun k : K ↦ D.origin k = v), D.volume k) := by
  rw [excessAt_def]
  have hin : (∑ w : V, ∑ e : Hom w v, arcFlow D x e) =
      ∑ k : K, ∑ p : D.PathId k, ∑ w : V, ∑ e : Hom w v,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e := by
    simp_rw [arcFlow_apply]
    have h1 : (∑ w : V, ∑ e : Hom w v, ∑ k : K, ∑ p : D.PathId k,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e) =
        ∑ w : V, ∑ k : K, ∑ e : Hom w v, ∑ p : D.PathId k,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e :=
      Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 : (∑ w : V, ∑ e : Hom w v, ∑ p : D.PathId k,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e) =
        ∑ w : V, ∑ p : D.PathId k, ∑ e : Hom w v,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e :=
      Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
    rw [h2, Finset.sum_comm]
  have hout : (∑ w : V, ∑ e : Hom v w, arcFlow D x e) =
      ∑ k : K, ∑ p : D.PathId k, ∑ w : V, ∑ e : Hom v w,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e := by
    simp_rw [arcFlow_apply]
    have h1 : (∑ w : V, ∑ e : Hom v w, ∑ k : K, ∑ p : D.PathId k,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e) =
        ∑ w : V, ∑ k : K, ∑ e : Hom v w, ∑ p : D.PathId k,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e :=
      Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 : (∑ w : V, ∑ e : Hom v w, ∑ p : D.PathId k,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e) =
        ∑ w : V, ∑ p : D.PathId k, ∑ e : Hom v w,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e :=
      Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
    rw [h2, Finset.sum_comm]
  rw [hin, hout, ← Finset.sum_sub_distrib]
  have hterm : (∑ k : K, ((∑ p : D.PathId k, ∑ w : V, ∑ e : Hom w v,
      walkAssignment (D.pathWalk k p) (D.volume k * x k p) e) -
      (∑ p : D.PathId k, ∑ w : V, ∑ e : Hom v w,
      walkAssignment (D.pathWalk k p) (D.volume k * x k p) e))) =
      ∑ k : K, ((if D.dest k = v then D.volume k else 0) -
        (if D.origin k = v then D.volume k else 0)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    have hex : (∑ p : D.PathId k, ((∑ w : V, ∑ e : Hom w v,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e) -
        (∑ w : V, ∑ e : Hom v w,
        walkAssignment (D.pathWalk k p) (D.volume k * x k p) e))) =
        ∑ p : D.PathId k, ((if v = D.dest k then D.volume k * x k p else 0) -
          (if v = D.origin k then D.volume k * x k p else 0)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← excessAt_def, excessAt_walkAssignment]
    rw [hex, Finset.sum_sub_distrib]
    have hd : (∑ p : D.PathId k, if v = D.dest k then D.volume k * x k p else 0) =
        if D.dest k = v then D.volume k else 0 := by
      by_cases hdv : D.dest k = v
      · simp [hdv, ← Finset.mul_sum, hx k]
      · have hvd : v ≠ D.dest k := Ne.symm hdv
        simp [hdv, hvd]
    have ho : (∑ p : D.PathId k, if v = D.origin k then D.volume k * x k p else 0) =
        if D.origin k = v then D.volume k else 0 := by
      by_cases hov : D.origin k = v
      · simp [hov, ← Finset.mul_sum, hx k]
      · have hvo : v ≠ D.origin k := Ne.symm hov
        simp [hov, hvo]
    rw [hd, ho]
  rw [hterm, Finset.sum_sub_distrib]
  simp [Finset.sum_filter]

/-- At every intermediate consolidation hub `h ∈ N.hubs`, the net flow excess of `arcFlow D x`
vanishes (`excessAt (arcFlow D x) h = 0`). -/
theorem excessAt_arcFlow_hub {x : ∀ k, D.PathId k → ℝ} (hx : ∀ k, ∑ p : D.PathId k, x k p = 1)
    {h : V} (hh : h ∈ N.hubs) :
    excessAt (arcFlow D x) h = 0 := by
  rw [excessAt_arcFlow D hx h]
  have hd : Finset.univ.filter (fun k : K ↦ D.dest k = h) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro rfl
    exact N.dest_ne_hub (D.dest_mem k) hh rfl
  have ho : Finset.univ.filter (fun k : K ↦ D.origin k = h) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro rfl
    exact N.origin_ne_hub (D.origin_mem k) hh rfl
  simp [hd, ho]

/-! ### 3. Minimum-Cost MCND-U (`P₁`) -/

/-- Total truck opening cost `∑_{e ∈ E} c_e y_e` of an integer truck deployment vector `y`. -/
def truckDeploymentCost (N : TransportNetwork V Hom) (y : TauCeti.Assignment Hom ℕ) : ℝ :=
  ∑ u : V, ∑ v : V, ∑ e : Hom u v, N.truckCost e * (y e : ℝ)

/-- Definitional unfolding of `truckDeploymentCost`. -/
lemma truckDeploymentCost_def (N : TransportNetwork V Hom) (y : TauCeti.Assignment Hom ℕ) :
    truckDeploymentCost N y = ∑ u : V, ∑ v : V, ∑ e : Hom u v, N.truckCost e * (y e : ℝ) := rfl

/-- Feasibility predicate for the minimum-cost MCND-U program `P₁`
(`\eqref{eq:prob_formulation_cost}`). -/
def IsFeasibleP1 (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) : Prop :=
  IsBinaryPathSel D x ∧ ∀ (u v : V) (e : Hom u v), arcFlow D x e ≤ N.truckCapacity e * (y e : ℝ)

/-- Characterization of `IsFeasibleP1`. -/
@[simp, grind =]
lemma isFeasibleP1_iff (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) :
    IsFeasibleP1 D x y ↔
      IsBinaryPathSel D x ∧
        ∀ (u v : V) (e : Hom u v), arcFlow D x e ≤ N.truckCapacity e * (y e : ℝ) :=
  Iff.rfl

/-- Optimal objective value of the minimum-cost MCND-U program `P₁`. -/
noncomputable def optCostP1 : ℝ :=
  sInf {cost : ℝ | ∃ x y, IsFeasibleP1 D x y ∧ truckDeploymentCost N y = cost}

/-- Definitional unfolding of `optCostP1`. -/
lemma optCostP1_def :
    optCostP1 D =
      sInf {cost : ℝ | ∃ x y, IsFeasibleP1 D x y ∧ truckDeploymentCost N y = cost} := rfl

/-- Global optimality of `(x, y)` for `P₁`. -/
def IsOptimalP1 (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) : Prop :=
  IsFeasibleP1 D x y ∧
    ∀ x' y', IsFeasibleP1 D x' y' → truckDeploymentCost N y ≤ truckDeploymentCost N y'

/-- Characterization of `IsOptimalP1`. -/
@[simp, grind =]
lemma isOptimalP1_iff (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) :
    IsOptimalP1 D x y ↔
      IsFeasibleP1 D x y ∧
        ∀ x' y', IsFeasibleP1 D x' y' → truckDeploymentCost N y ≤ truckDeploymentCost N y' :=
  Iff.rfl

/-- Canonical minimal integer truck deployment for a given link flow `f` under positive link
capacities: `⌈f(e) / V_e⌉₊`. -/
noncomputable def minTrucksForFlow (N : TransportNetwork V Hom) (f : TauCeti.Assignment Hom ℝ) :
    TauCeti.Assignment Hom ℕ :=
  fun _ _ e ↦ Nat.ceil (f e / N.truckCapacity e)

lemma minTrucksForFlow_def (N : TransportNetwork V Hom) (f : TauCeti.Assignment Hom ℝ) :
    minTrucksForFlow N f = fun _ _ e ↦ Nat.ceil (f e / N.truckCapacity e) := rfl

theorem flow_le_truckCapacity_mul_minTrucks (N : TransportNetwork V Hom)
    (hcap : ∀ u v (e : Hom u v), 0 < N.truckCapacity e) (f : TauCeti.Assignment Hom ℝ)
    {u v : V} (e : Hom u v) :
    f e ≤ N.truckCapacity e * (minTrucksForFlow N f e : ℝ) := by
  have hpos : 0 < N.truckCapacity e := hcap u v e
  have hceil : f e / N.truckCapacity e ≤ (Nat.ceil (f e / N.truckCapacity e) : ℝ) :=
    Nat.le_ceil _
  calc
    f e = N.truckCapacity e * (f e / N.truckCapacity e) := by field_simp [hpos.ne']
    _ ≤ N.truckCapacity e * (minTrucksForFlow N f e : ℝ) :=
      mul_le_mul_of_nonneg_left hceil hpos.le

theorem minTrucksForFlow_le (N : TransportNetwork V Hom)
    (hcap : ∀ u v (e : Hom u v), 0 < N.truckCapacity e) {f : TauCeti.Assignment Hom ℝ}
    {y : TauCeti.Assignment Hom ℕ} (hy : ∀ u v (e : Hom u v), f e ≤ N.truckCapacity e * (y e : ℝ))
    {u v : V} (e : Hom u v) :
    minTrucksForFlow N f e ≤ y e := by
  rw [minTrucksForFlow_def, Nat.ceil_le]
  exact (div_le_iff₀' (hcap u v e)).mpr (hy u v e)

/-- Binary path selection vector picking path `choice k` for each commodity `k`. -/
noncomputable def pathSelOfChoice (choice : ∀ k, D.PathId k) : ∀ k, D.PathId k → ℝ :=
  fun k p ↦ by classical exact if p = choice k then 1 else 0

lemma pathSelOfChoice_def (choice : ∀ k, D.PathId k) :
    pathSelOfChoice D choice = fun k p ↦ by classical exact if p = choice k then 1 else 0 := rfl

theorem isBinaryPathSel_pathSelOfChoice (choice : ∀ k, D.PathId k) :
    IsBinaryPathSel D (pathSelOfChoice D choice) := by
  classical
  refine ⟨fun k p ↦ ?_, fun k ↦ ?_⟩
  · by_cases hp : p = choice k <;> simp [pathSelOfChoice_def, hp]
  · simp [pathSelOfChoice_def]

theorem eq_pathSelOfChoice_of_isBinaryPathSel {x : ∀ k, D.PathId k → ℝ}
    (hx : IsBinaryPathSel D x) :
    x = pathSelOfChoice D (activePath D hx) := by
  classical
  ext k p
  rw [pathSelOfChoice_def]
  by_cases hp : p = activePath D hx k
  · simp [hp, activePath_eq_one D hx k]
  · simp [hp, activePath_eq_zero_of_ne D hx k hp]

/-- Whenever link truck costs are nonnegative and link truck capacities are positive, the
minimum-cost MCND-U problem `P₁` attains its global minimum at some feasible `(x*, y*)`. -/
theorem exists_isOptimalP1
    (hcost : ∀ u v (e : Hom u v), 0 ≤ N.truckCost e)
    (hcap : ∀ u v (e : Hom u v), 0 < N.truckCapacity e) :
    ∃ x y, IsOptimalP1 D x y := by
  let Choice := ∀ k : K, D.PathId k
  have hne : Nonempty Choice := ⟨fun k ↦ Classical.choice (D.pathId_nonempty k)⟩
  let yOf : Choice → TauCeti.Assignment Hom ℕ :=
    fun c ↦ minTrucksForFlow N (arcFlow D (pathSelOfChoice D c))
  obtain ⟨c₀, _, hc₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun c : Choice ↦ truckDeploymentCost N (yOf c)) Finset.univ_nonempty
  refine ⟨pathSelOfChoice D c₀, yOf c₀, ⟨isBinaryPathSel_pathSelOfChoice D c₀,
    fun u v e ↦ flow_le_truckCapacity_mul_minTrucks N hcap _ e⟩, fun x' y' hx'y' ↦ ?_⟩
  rcases hx'y' with ⟨hx', hcap'⟩
  let c' : Choice := activePath D hx'
  have hx'_eq : x' = pathSelOfChoice D c' := eq_pathSelOfChoice_of_isBinaryPathSel D hx'
  have hy_le : ∀ u v (e : Hom u v), (yOf c' e : ℝ) ≤ (y' e : ℝ) := fun u v e ↦ by
    exact Nat.cast_le.mpr (minTrucksForFlow_le N hcap (fun a b e' ↦ hx'_eq ▸ hcap' a b e') e)
  have hcost_le : truckDeploymentCost N (yOf c') ≤ truckDeploymentCost N y' := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      Finset.sum_le_sum fun e _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hy_le u v e) (hcost u v e)
  exact (hc₀_min c' (Finset.mem_univ c')).trans hcost_le

/-! ### 4. Dependent Speed Variables (`z_{od}`) -/

/-- Dependent Next-Day Delivery speed variable `z_{od} = ∑_{p ∈ P_k} w_p x_p`
(`\eqref{eq:speed_variable}`) for origin `o` and destination `d` (and `0` if `(o, d) ∉ K`). -/
noncomputable def speedVarOfPathSel (x : ∀ k, D.PathId k → ℝ) (d : V) (o : ↥N.origins) : ℝ :=
  if ho : o ∈ originsFor D d then
    let k := commodityOfOrigin D d o ho
    ∑ p : D.PathId k, pathShortWeight D k p * x k p
  else 0

/-- Definitional unfolding of `speedVarOfPathSel`. -/
lemma speedVarOfPathSel_def (x : ∀ k, D.PathId k → ℝ) (d : V) (o : ↥N.origins) :
    speedVarOfPathSel D x d o =
      if ho : o ∈ originsFor D d then
        let k := commodityOfOrigin D d o ho
        ∑ p : D.PathId k, pathShortWeight D k p * x k p
      else 0 := rfl

/-- On any commodity `k = (o, d) ∈ K`, `speedVarOfPathSel` equals `∑_{p ∈ P_k} w_p x_p`. -/
theorem speedVarOfPathSel_commodity (x : ∀ k, D.PathId k → ℝ) (k : K) :
    speedVarOfPathSel D x (D.dest k) ⟨D.origin k, D.origin_mem k⟩ =
      ∑ p : D.PathId k, pathShortWeight D k p * x k p := by
  have ho : (⟨D.origin k, D.origin_mem k⟩ : ↥N.origins) ∈ originsFor D (D.dest k) :=
    (mem_originsFor_iff D (D.dest k) ⟨D.origin k, D.origin_mem k⟩).mpr ⟨k, rfl, rfl⟩
  rw [speedVarOfPathSel_def]
  split_ifs
  have hk : commodityOfOrigin D (D.dest k) ⟨D.origin k, D.origin_mem k⟩ ho = k :=
    commodityOfOrigin_eq_of_eq D (D.dest k) ⟨D.origin k, D.origin_mem k⟩ ho rfl rfl
  rw [hk]

theorem speedVarOfPathSel_nonneg {x : ∀ k, D.PathId k → ℝ} (hx : ∀ k p, 0 ≤ x k p)
    (d : V) (o : ↥N.origins) : 0 ≤ speedVarOfPathSel D x d o := by
  classical
  rw [speedVarOfPathSel_def]
  split_ifs with ho
  · exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (pathShortWeight_nonneg D _ p) (hx _ p)
  · exact le_rfl

theorem speedVarOfPathSel_le_one {x : ∀ k, D.PathId k → ℝ} (hx0 : ∀ k p, 0 ≤ x k p)
    (hx1 : ∀ k, ∑ p : D.PathId k, x k p = 1) (d : V) (o : ↥N.origins) :
    speedVarOfPathSel D x d o ≤ 1 := by
  classical
  rw [speedVarOfPathSel_def]
  split_ifs with ho
  · set k := commodityOfOrigin D d o ho
    calc
      ∑ p : D.PathId k, pathShortWeight D k p * x k p
        ≤ ∑ p : D.PathId k, 1 * x k p :=
          Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_right (pathShortWeight_le_one D k p) (hx0 k p)
      _ = 1 := by simp [hx1 k]
  · exact zero_le_one

/-- Under unsplittable binary path selection `IsBinaryPathSel D x`, every speed variable
`z_{od}` is binary (`0` or `1`), and `z_{od} = 1` iff `(o, d) ∈ K` is routed on a short path. -/
theorem speedVarOfPathSel_eq_one_iff {x : ∀ k, D.PathId k → ℝ} (hx : IsBinaryPathSel D x)
    (d : V) (o : ↥N.origins) :
    speedVarOfPathSel D x d o = 1 ↔
      ∃ ho : o ∈ originsFor D d,
        IsShortWalk N (D.pathWalk (commodityOfOrigin D d o ho)
          (activePath D hx (commodityOfOrigin D d o ho))) := by
  classical
  rw [speedVarOfPathSel_def]
  split_ifs with ho
  · set k := commodityOfOrigin D d o ho
    set p₀ := activePath D hx k
    have hsum : (∑ p : D.PathId k, pathShortWeight D k p * x k p) = pathShortWeight D k p₀ := by
      rw [Finset.sum_eq_single p₀]
      · rw [activePath_eq_one D hx k, mul_one]
      · intro p _ hp
        rw [activePath_eq_zero_of_ne D hx k hp, mul_zero]
      · intro hp₀
        exact False.elim (hp₀ (Finset.mem_univ p₀))
    rw [hsum, pathShortWeight_def, shortWalkWeight_eq_one_iff]
    exact ⟨fun h ↦ ⟨ho, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [ho]

theorem speedVarOfPathSel_binary {x : ∀ k, D.PathId k → ℝ} (hx : IsBinaryPathSel D x)
    (d : V) (o : ↥N.origins) :
    speedVarOfPathSel D x d o = 0 ∨ speedVarOfPathSel D x d o = 1 := by
  classical
  rw [speedVarOfPathSel_def]
  split_ifs with ho
  · set k := commodityOfOrigin D d o ho
    set p₀ := activePath D hx k
    have hsum : (∑ p : D.PathId k, pathShortWeight D k p * x k p) = pathShortWeight D k p₀ := by
      rw [Finset.sum_eq_single p₀]
      · rw [activePath_eq_one D hx k, mul_one]
      · intro p _ hp
        rw [activePath_eq_zero_of_ne D hx k hp, mul_zero]
      · intro hp₀
        exact False.elim (hp₀ (Finset.mem_univ p₀))
    rw [hsum]
    exact pathShortWeight_binary D k p₀
  · exact Or.inl rfl

end Model

end Papers.arxiv_2506_20216
