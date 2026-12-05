module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Linh Nguyen, Tuan K. Do,
   Tzu-Chieh Wei, Trung V. Phan, "Quantum Algorithm for Estimating Ollivier-Ricci Curvature",
   arXiv:2512.09822, https://arxiv.org/abs/2512.09822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Classical Optimal Transport and Ollivier–Ricci Curvature

This module formalizes Section 2 (`sec: classicalalgorithm`) and Appendix A (`app:ORC_calc`) of
`arXiv:2512.09822` ("Quantum Algorithm for Estimating Ollivier-Ricci Curvature" by Nghiem, Nguyen,
Do, Wei, and Phan).

## Main definitions

* `Papers.arxiv_2512_09822.IsUniformTransportPlan`: feasible uniform optimal-transport plans
  `γ : Matrix ι κ ℝ` satisfying Eq. (2.4)–(2.6) (`main.tex:157-159`).
* `Papers.arxiv_2512_09822.transportCost`: linear transport objective
  `∑ i, ∑ j, d i j * γ i j` (Eq. (2.3)).
* `Papers.arxiv_2512_09822.earthMoverDist`: 1-Wasserstein / Earth Mover distance `W₁` as the
  minimum transport cost over `IsUniformTransportPlan`.
* `Papers.arxiv_2512_09822.exclNeighbors`: neighborhood `𝒩_x \ {y}` of a vertex `x` excluding
  an adjacent vertex `y`.
* `Papers.arxiv_2512_09822.edgeEarthMoverDist` and `Papers.arxiv_2512_09822.ollivierRicci`:
  edge Earth Mover distance `W₁(x, y)` and Ollivier–Ricci curvature
  `γ(x, y) = 1 - W₁(x, y) / d_G(x, y)` (Eq. (2.2), `main.tex:149`) on a `SimpleGraph.WeightedGraph`.

## Main results

* `exists_isUniformTransportPlan_eq_earthMoverDist`: compactness attainment of the optimal transport
  minimum.
* `le_earthMoverDist_of_dual`: Kantorovich / LP weak duality lower bound.
* `earthMoverDist_eq_inf_perm` and `edgeEarthMoverDist_eq_inf_perm`: Section 2, Item 3
  (`main.tex:186-188`) reducing the balanced case `p = q` to minimum-weight matching over
  permutations via Birkhoff's theorem (`Mathlib.Analysis.Convex.Birkhoff`).
* `earthMoverDist_of_decomposable`, `vertexDist_tree_three_edge`, and `edgeEarthMoverDist_isTree`:
  Section 2, Item 4 (`main.tex:193-197`) establishing Eq. (2.7) for decomposable costs and trees.
* `fig1_earthMoverDist`, `fig1Graph_edgeEarthMoverDist`, and `fig1Graph_ollivierRicci`: Appendix A
  (`main.tex:601-658`) verifying `W₁(x, y) = 25 / 12` and `γ(x, y) = -13 / 12` on both the explicit
  `3 × 4` distance matrix and a concrete 10-vertex unit-weight graph realizing Eq. (A1).
-/

public section

namespace Papers.arxiv_2512_09822

open SimpleGraph

/-! ### Uniform optimal transport and Earth Mover distance (Eq. (2.3)–(2.6)) -/

/-- A feasible transport plan transferring a uniform probability mass on `ι` to a uniform
probability mass on `κ`, matching Eq. (2.4)–(2.6) (`main.tex:157-159`). -/
structure IsUniformTransportPlan {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ : Matrix ι κ ℝ) : Prop where
  /-- All transport variables are nonnegative (`γᵢⱼ ≥ 0`). -/
  nonneg : ∀ i j, 0 ≤ γ i j
  /-- Each column sums to `1 / q` (`∑ᵢ γᵢⱼ = 1 / |κ|`). -/
  col_sum : ∀ j, ∑ i, γ i j = (Fintype.card κ : ℝ)⁻¹
  /-- Each row sums to `1 / p` (`∑ⱼ γᵢⱼ = 1 / |ι|`). -/
  row_sum : ∀ i, ∑ j, γ i j = (Fintype.card ι : ℝ)⁻¹

/-- The product (independent uniform) coupling `γᵢⱼ = 1 / (p * q)`. -/
noncomputable def uniformProductPlan (ι κ : Type*) [Fintype ι] [Fintype κ] : Matrix ι κ ℝ :=
  Matrix.of fun _ _ ↦ ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))⁻¹

theorem uniformProductPlan_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (i : ι) (j : κ) :
    uniformProductPlan ι κ i j = ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))⁻¹ := by
  rfl

/-- The uniform product plan is feasible whenever both supports are nonempty. -/
theorem isUniformTransportPlan_uniformProductPlan {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] : IsUniformTransportPlan (uniformProductPlan ι κ) where
  nonneg _ _ := by
    rw [uniformProductPlan_apply]
    positivity
  col_sum j := by
    simp only [uniformProductPlan_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hι]
  row_sum i := by
    simp only [uniformProductPlan_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hκ]

/-- Linear transport cost `∑ᵢ ∑ⱼ dᵢⱼ γᵢⱼ` from Eq. (2.3) (`main.tex:156`). -/
def transportCost {ι κ : Type*} [Fintype ι] [Fintype κ] (d : ι → κ → ℝ) (γ : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, d i j * γ i j

/-- The Earth Mover (1-Wasserstein) distance `W₁` for a finite cost matrix `d : ι → κ → ℝ`,
defined as the infimum of `transportCost d γ` over all `IsUniformTransportPlan γ`
(Eq. (2.3)–(2.6), `main.tex:156-159`). -/
noncomputable def earthMoverDist {ι κ : Type*} [Fintype ι] [Fintype κ] (d : ι → κ → ℝ) : ℝ :=
  sInf (transportCost d '' {γ : Matrix ι κ ℝ | IsUniformTransportPlan γ})

/-- Every entry of a feasible uniform transport plan lies in `[0, 1]`. -/
theorem IsUniformTransportPlan.le_one {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {γ : Matrix ι κ ℝ} (hγ : IsUniformTransportPlan γ) (i : ι) (j : κ) : γ i j ≤ 1 := by
  have h1 : γ i j ≤ ∑ j', γ i j' :=
    Finset.single_le_sum (fun j' _ ↦ hγ.nonneg i j') (Finset.mem_univ j)
  rw [hγ.row_sum i] at h1
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  exact h1.trans (inv_le_one_of_one_le₀ hcard)

/-- The set of feasible uniform transport plans is compact. -/
theorem isCompact_setOf_isUniformTransportPlan {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] :
    IsCompact {γ : Matrix ι κ ℝ | IsUniformTransportPlan γ} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : ι ↦
      Set.pi Set.univ fun _ : κ ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {γ : Matrix ι κ ℝ | IsUniformTransportPlan γ} ⊆
      Set.pi Set.univ fun _ : ι ↦ Set.pi Set.univ fun _ : κ ↦ Set.Icc (0 : ℝ) 1 := by
    intro γ hγ i _ j _
    exact ⟨hγ.nonneg i j, hγ.le_one i j⟩
  have hclosed : IsClosed {γ : Matrix ι κ ℝ | IsUniformTransportPlan γ} := by
    have heq : {γ : Matrix ι κ ℝ | IsUniformTransportPlan γ} =
        (⋂ i, ⋂ j, {γ : Matrix ι κ ℝ | 0 ≤ γ i j}) ∩
        (⋂ j, {γ : Matrix ι κ ℝ | ∑ i, γ i j = (Fintype.card κ : ℝ)⁻¹}) ∩
        (⋂ i, {γ : Matrix ι κ ℝ | ∑ j, γ i j = (Fintype.card ι : ℝ)⁻¹}) := by
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨⟨h.nonneg, h.col_sum⟩, h.row_sum⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [heq]
    have hcont : ∀ (i : ι) (j : κ), Continuous (fun γ : Matrix ι κ ℝ ↦ γ i j) := fun i j ↦
      (continuous_apply j).comp (continuous_apply i)
    refine ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (hcont i j)).inter
      (isClosed_iInter fun j ↦ isClosed_eq
        (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_eq
        (by fun_prop) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- `transportCost d` is continuous in the transport plan `γ`. -/
@[fun_prop]
theorem continuous_transportCost {ι κ : Type*} [Fintype ι] [Fintype κ] (d : ι → κ → ℝ) :
    Continuous (transportCost d) := by
  unfold transportCost
  have hcont : ∀ (i : ι) (j : κ), Continuous (fun γ : Matrix ι κ ℝ ↦ d i j * γ i j) := fun i j ↦
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
  fun_prop

/-- The optimal transport minimum `earthMoverDist d` is attained by a feasible transport plan. -/
theorem exists_isUniformTransportPlan_eq_earthMoverDist {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (d : ι → κ → ℝ) :
    ∃ γ : Matrix ι κ ℝ, IsUniformTransportPlan γ ∧ transportCost d γ = earthMoverDist d := by
  have hcomp := isCompact_setOf_isUniformTransportPlan (ι := ι) (κ := κ)
  have hne : {γ : Matrix ι κ ℝ | IsUniformTransportPlan γ}.Nonempty :=
    ⟨uniformProductPlan ι κ, isUniformTransportPlan_uniformProductPlan⟩
  obtain ⟨γ, hγ, hmin⟩ := hcomp.exists_isMinOn hne (continuous_transportCost d).continuousOn
  refine ⟨γ, hγ, ?_⟩
  have hbdd : BddBelow (transportCost d '' {γ : Matrix ι κ ℝ | IsUniformTransportPlan γ}) := by
    refine ⟨transportCost d γ, ?_⟩
    rintro _ ⟨γ', hγ', rfl⟩
    exact hmin hγ'
  refine le_antisymm ?_ (csInf_le hbdd ⟨γ, hγ, rfl⟩)
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨γ', hγ', rfl⟩
  exact hmin hγ'

/-- Any feasible uniform transport plan upper-bounds `earthMoverDist d`. -/
theorem earthMoverDist_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (d : ι → κ → ℝ) {γ : Matrix ι κ ℝ} (hγ : IsUniformTransportPlan γ) :
    earthMoverDist d ≤ transportCost d γ := by
  obtain ⟨γ₀, hγ₀, hmin⟩ := exists_isUniformTransportPlan_eq_earthMoverDist d
  have hbdd : BddBelow (transportCost d '' {γ : Matrix ι κ ℝ | IsUniformTransportPlan γ}) := by
    refine ⟨transportCost d γ₀, ?_⟩
    rintro _ ⟨γ', hγ', rfl⟩
    rw [hmin]
    exact csInf_le (isCompact_setOf_isUniformTransportPlan.image
      (continuous_transportCost d)).bddBelow ⟨γ', hγ', rfl⟩
  exact csInf_le hbdd ⟨γ, hγ, rfl⟩

/-- A lower bound valid for every feasible transport plan lower-bounds `earthMoverDist d`. -/
theorem le_earthMoverDist {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (d : ι → κ → ℝ) {c : ℝ} (hc : ∀ γ, IsUniformTransportPlan γ → c ≤ transportCost d γ) :
    c ≤ earthMoverDist d := by
  obtain ⟨γ₀, hγ₀, hmin⟩ := exists_isUniformTransportPlan_eq_earthMoverDist d
  rw [← hmin]
  exact hc γ₀ hγ₀

/-- Linear-programming (Kantorovich) weak duality for `earthMoverDist`: if potentials `u, v`
satisfy `u i + v j ≤ d i j` for all `i, j`, then `(1/p) ∑ u + (1/q) ∑ v ≤ W₁(d)`. -/
theorem le_earthMoverDist_of_dual {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (d : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) (huv : ∀ i j, u i + v j ≤ d i j) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i + (Fintype.card κ : ℝ)⁻¹ * ∑ j, v j ≤ earthMoverDist d := by
  refine le_earthMoverDist d fun γ hγ ↦ ?_
  have hstep : ∑ i, ∑ j, (u i + v j) * γ i j ≤ transportCost d γ := by
    unfold transportCost
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (huv i j) (hγ.nonneg i j)
  have heval : ∑ i, ∑ j, (u i + v j) * γ i j =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i + (Fintype.card κ : ℝ)⁻¹ * ∑ j, v j := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · calc ∑ i, ∑ j, u i * γ i j
          = ∑ i, u i * ∑ j, γ i j := by simp_rw [Finset.mul_sum]
        _ = ∑ i, u i * (Fintype.card ι : ℝ)⁻¹ := by simp_rw [hγ.row_sum]
        _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i := by
          rw [Finset.mul_sum]
          congr 1; ext i; ring
    · rw [Finset.sum_comm]
      calc ∑ j, ∑ i, v j * γ i j
          = ∑ j, v j * ∑ i, γ i j := by simp_rw [Finset.mul_sum]
        _ = ∑ j, v j * (Fintype.card κ : ℝ)⁻¹ := by simp_rw [hγ.col_sum]
        _ = (Fintype.card κ : ℝ)⁻¹ * ∑ j, v j := by
          rw [Finset.mul_sum]
          congr 1; ext j; ring
  linarith

/-- Nonnegative costs yield a nonnegative Earth Mover distance. -/
theorem earthMoverDist_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) : 0 ≤ earthMoverDist d :=
  le_earthMoverDist d fun _ hγ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd i j) (hγ.nonneg i j)

/-! ### Section 2, Item 3: Balanced case `p = q` via Birkhoff's theorem (`main.tex:186-188`) -/

/-- When `p = q`, rescaling `Γ = p • γ` identifies `IsUniformTransportPlan γ` with membership in
the Birkhoff polytope `doublyStochastic ℝ ι` (`main.tex:186`). -/
theorem isUniformTransportPlan_iff_smul_mem_doublyStochastic {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (γ : Matrix ι ι ℝ) :
    IsUniformTransportPlan γ ↔ ((Fintype.card ι : ℝ) • γ) ∈ doublyStochastic ℝ ι := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card ι : ℝ) ≠ 0 := hpos.ne'
  rw [mem_doublyStochastic]
  constructor
  · intro hγ
    refine ⟨fun i j ↦ mul_nonneg hpos.le (hγ.nonneg i j), ?_, ?_⟩
    · ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
        ← Finset.mul_sum, hγ.row_sum i, mul_inv_cancel₀ hne]
    · ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.one_apply, one_mul,
        ← Finset.mul_sum, hγ.col_sum j, mul_inv_cancel₀ hne]
  · rintro ⟨hnn, hrow, hcol⟩
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · have hij := hnn i j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact nonneg_of_mul_nonneg_right hij hpos
    · have hj := congrFun hcol j
      simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.one_apply, one_mul,
        ← Finset.mul_sum] at hj
      exact eq_inv_of_mul_eq_one_right hj
    · have hi := congrFun hrow i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
        ← Finset.mul_sum] at hi
      exact eq_inv_of_mul_eq_one_right hi

/-- Transport plan induced by a permutation `π : Equiv.Perm ι`, transferring `1 / p` mass from
`π j` to `j` (matching `∑ j, d (π j) j / p` in `main.tex:366`). -/
noncomputable def permTransportPlan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) : Matrix ι ι ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • (Equiv.Perm.permMatrix ℝ π⁻¹)

theorem isUniformTransportPlan_permTransportPlan {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (π : Equiv.Perm ι) : IsUniformTransportPlan (permTransportPlan π) := by
  rw [isUniformTransportPlan_iff_smul_mem_doublyStochastic, permTransportPlan, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  exact permMatrix_mem_doublyStochastic

/-- Transport cost of a permutation plan equals `(1 / p) ∑ j, d (π j) j`. -/
theorem transportCost_permTransportPlan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (π : Equiv.Perm ι) :
    transportCost d (permTransportPlan π) = (Fintype.card ι : ℝ)⁻¹ * ∑ j, d (π j) j := by
  unfold transportCost permTransportPlan
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ i, d i j * ((Fintype.card ι : ℝ)⁻¹ • Equiv.Perm.permMatrix ℝ π⁻¹) i j =
      if i = π j then (Fintype.card ι : ℝ)⁻¹ * d (π j) j else 0 := by
    intro i
    simp only [Matrix.smul_apply, smul_eq_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    by_cases h : i = π j
    · subst h
      simp [mul_comm]
    · have hne : π.symm i ≠ j := fun h' ↦ h (by rw [← h']; simp)
      simp [h, hne]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Section 2, Item 3 (`main.tex:186-188`)**: When `p = q`, by Birkhoff's theorem, the Earth
Mover distance `earthMoverDist d` equals the minimum over all permutations `π : Equiv.Perm ι` of
`(1 / p) ∑ j, d (π j) j`. -/
theorem earthMoverDist_eq_inf_perm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ι → ℝ) :
    earthMoverDist d =
      Finset.univ.inf' Finset.univ_nonempty
        (fun π : Equiv.Perm ι ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j, d (π j) j) := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card ι : ℝ) ≠ 0 := hpos.ne'
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro π _
    rw [← transportCost_permTransportPlan d π]
    exact earthMoverDist_le d (isUniformTransportPlan_permTransportPlan π)
  · refine le_earthMoverDist d fun γ hγ ↦ ?_
    have hds : ((Fintype.card ι : ℝ) • γ) ∈ doublyStochastic ℝ ι :=
      (isUniformTransportPlan_iff_smul_mem_doublyStochastic γ).mp hγ
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
    have hγ_eq : γ = ∑ σ : Equiv.Perm ι, w σ • permTransportPlan σ⁻¹ := by
      calc γ = (Fintype.card ι : ℝ)⁻¹ • ((Fintype.card ι : ℝ) • γ) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (Fintype.card ι : ℝ)⁻¹ • ∑ σ : Equiv.Perm ι, w σ • Equiv.Perm.permMatrix ℝ σ := by
            rw [hw_eq]
        _ = ∑ σ : Equiv.Perm ι, w σ • permTransportPlan σ⁻¹ := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [permTransportPlan, inv_inv, smul_comm]
    have hcost : transportCost d γ =
        ∑ σ : Equiv.Perm ι, w σ * ((Fintype.card ι : ℝ)⁻¹ * ∑ j, d (σ⁻¹ j) j) := by
      conv_lhs => rw [hγ_eq]
      unfold transportCost
      have hterm : ∀ i j,
          d i j * (∑ σ : Equiv.Perm ι, w σ • permTransportPlan σ⁻¹) i j =
          ∑ σ : Equiv.Perm ι, w σ * (d i j * permTransportPlan σ⁻¹ i j) := by
        intro i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hcomm : ∀ i, ∑ σ : Equiv.Perm ι, ∑ j, w σ * (d i j * permTransportPlan σ⁻¹ i j) =
          ∑ j, ∑ σ : Equiv.Perm ι, w σ * (d i j * permTransportPlan σ⁻¹ i j) := fun i ↦
        Finset.sum_comm
      calc ∑ j, ∑ i, ∑ σ : Equiv.Perm ι, w σ * (d i j * permTransportPlan σ⁻¹ i j)
          = ∑ j, ∑ σ : Equiv.Perm ι, ∑ i, w σ * (d i j * permTransportPlan σ⁻¹ i j) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ σ : Equiv.Perm ι, ∑ j, ∑ i, w σ * (d i j * permTransportPlan σ⁻¹ i j) :=
            Finset.sum_comm
        _ = ∑ σ : Equiv.Perm ι, w σ * transportCost d (permTransportPlan σ⁻¹) := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.sum_comm]
            unfold transportCost
            simp only [Finset.mul_sum]
        _ = ∑ σ : Equiv.Perm ι, w σ * ((Fintype.card ι : ℝ)⁻¹ * ∑ j, d (σ⁻¹ j) j) := by
            simp_rw [transportCost_permTransportPlan]
    rw [hcost]
    set m := Finset.univ.inf' Finset.univ_nonempty
      (fun π : Equiv.Perm ι ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j, d (π j) j)
    calc m = (∑ σ : Equiv.Perm ι, w σ) * m := by rw [hw_sum, one_mul]
      _ = ∑ σ : Equiv.Perm ι, w σ * m := Finset.sum_mul _ _ _
      _ ≤ ∑ σ : Equiv.Perm ι, w σ * ((Fintype.card ι : ℝ)⁻¹ * ∑ j, d (σ⁻¹ j) j) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ σ⁻¹)) (hw_nn σ)

/-- Attainment form of Birkhoff's reduction: there exists a permutation achieving `W₁(d)`. -/
theorem exists_perm_eq_earthMoverDist {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ι → ℝ) :
    ∃ π : Equiv.Perm ι, (Fintype.card ι : ℝ)⁻¹ * ∑ j, d (π j) j = earthMoverDist d := by
  classical
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun π : Equiv.Perm ι ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j, d (π j) j)
  exact ⟨π, hπ.symm.trans (earthMoverDist_eq_inf_perm d).symm⟩

/-! ### Section 2, Item 4: Decomposable costs and trees (Eq. (2.7), `main.tex:193-197`) -/

/-- **Section 2, Item 4 (`main.tex:193`)**: For any decomposable cost `d i j = e i + f j + C`,
every feasible transport plan has the same objective value
`(1/p) ∑ e + (1/q) ∑ f + C`. -/
theorem transportCost_of_decomposable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {d : ι → κ → ℝ} (e : ι → ℝ) (f : κ → ℝ) (C : ℝ)
    (hd : ∀ i j, d i j = e i + f j + C)
    {γ : Matrix ι κ ℝ} (hγ : IsUniformTransportPlan γ) :
    transportCost d γ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, e i + C + (Fintype.card κ : ℝ)⁻¹ * ∑ j, f j := by
  unfold transportCost
  simp_rw [hd, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, e i * γ i j = (Fintype.card ι : ℝ)⁻¹ * ∑ i, e i := by
    calc ∑ i, ∑ j, e i * γ i j
        = ∑ i, e i * ∑ j, γ i j := by simp_rw [Finset.mul_sum]
      _ = ∑ i, e i * (Fintype.card ι : ℝ)⁻¹ := by simp_rw [hγ.row_sum]
      _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, e i := by
        rw [Finset.mul_sum]; congr 1; ext i; ring
  have h2 : ∑ i, ∑ j, f j * γ i j = (Fintype.card κ : ℝ)⁻¹ * ∑ j, f j := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, f j * γ i j
        = ∑ j, f j * ∑ i, γ i j := by simp_rw [Finset.mul_sum]
      _ = ∑ j, f j * (Fintype.card κ : ℝ)⁻¹ := by simp_rw [hγ.col_sum]
      _ = (Fintype.card κ : ℝ)⁻¹ * ∑ j, f j := by
        rw [Finset.mul_sum]; congr 1; ext j; ring
  have h3 : ∑ i : ι, ∑ j : κ, C * γ i j = C := by
    have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ i : ι, ∑ j : κ, C * γ i j
        = ∑ i : ι, C * ∑ j : κ, γ i j := by simp_rw [Finset.mul_sum]
      _ = ∑ _i : ι, C * (Fintype.card ι : ℝ)⁻¹ := by simp_rw [hγ.row_sum]
      _ = (Fintype.card ι : ℝ) * (C * (Fintype.card ι : ℝ)⁻¹) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = C := by field_simp [hι]
  linarith

/-- Closed-form Earth Mover distance for decomposable costs (`main.tex:193`). -/
theorem earthMoverDist_of_decomposable {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    {d : ι → κ → ℝ} (e : ι → ℝ) (f : κ → ℝ) (C : ℝ)
    (hd : ∀ i j, d i j = e i + f j + C) :
    earthMoverDist d =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, e i + C + (Fintype.card κ : ℝ)⁻¹ * ∑ j, f j := by
  obtain ⟨γ, hγ, hmin⟩ := exists_isUniformTransportPlan_eq_earthMoverDist d
  rw [← hmin, transportCost_of_decomposable e f C hd hγ]

/-! ### Edge Earth Mover distance and Ollivier–Ricci curvature on weighted graphs -/

/-- The neighborhood `𝒩_x \ {y}` of `x` excluding `y`, as a subtype (`main.tex:152`). -/
abbrev exclNeighbors {V : Type*} (G : SimpleGraph V) (x y : V) : Type _ :=
  { z : V // G.Adj x z ∧ z ≠ y }

theorem card_filter_exclNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (Finset.univ.filter fun u : V ↦ G.Adj x u ∧ u ≠ y).card =
      Fintype.card (exclNeighbors G x y) := by
  simpa [exclNeighbors] using (Fintype.card_subtype (fun u : V ↦ G.Adj x u ∧ u ≠ y)).symm

/-- Geodesic distance matrix between `𝒩_x \ {y}` and `𝒩_y \ {x}` on a `SimpleGraph.WeightedGraph`.
-/
noncomputable def edgeNeighborDist {V : Type*} (W : WeightedGraph V) (x y : V) :
    exclNeighbors W.graph x y → exclNeighbors W.graph y x → ℝ :=
  fun u v ↦ vertexDist W.graph W.weight u.1 v.1

/-- Edge Earth Mover distance `W₁(x, y)` on a finite weighted graph (Eq. (2.3)–(2.6)). -/
noncomputable def edgeEarthMoverDist {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) [DecidableRel W.graph.Adj] (x y : V) : ℝ :=
  earthMoverDist (edgeNeighborDist W x y)

/-- Ollivier–Ricci curvature `γ(x, y) = 1 - W₁(x, y) / d_G(x, y)` associated with an edge `(x, y)`
(Eq. (2.2), `main.tex:149`). -/
noncomputable def ollivierRicci {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) [DecidableRel W.graph.Adj] (x y : V) : ℝ :=
  1 - edgeEarthMoverDist W x y / vertexDist W.graph W.weight x y

/-- Formula for Ollivier–Ricci curvature `γ(x, y) = 1 - W₁(x, y) / d_G(x, y)` (Eq. (2.2)). -/
theorem ollivierRicci_eq_one_sub_div {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) [DecidableRel W.graph.Adj] (x y : V) :
    ollivierRicci W x y = 1 - edgeEarthMoverDist W x y / vertexDist W.graph W.weight x y := by
  rw [ollivierRicci]

/-- In a finite weighted tree, the geodesic distance between adjacent vertices equals the edge
weight. -/
theorem vertexDist_eq_weight_of_isTree {V : Type*} [Finite V]
    (W : WeightedGraph V) (hT : W.graph.IsTree) {u v : V} (hadj : W.graph.Adj u v) :
    vertexDist W.graph W.weight u v = W.weight s(u, v) := by
  obtain ⟨p, hp, hlen⟩ := exists_isPath_walkLength_eq_vertexDist
    (fun _ _ h ↦ W.weight_nonneg h) (W.connected u v)
  have huniq : p = hadj.toWalk := by
    have hsub := hT.isAcyclic.subsingleton_path u v
    exact Subtype.ext_iff.mp (hsub.elim ⟨p, hp⟩ ⟨hadj.toWalk, Walk.IsPath.of_adj hadj⟩)
  rw [← hlen, huniq, walkLength_toWalk]

/-- In a finite weighted tree, for an edge `(x, y)` and neighbors `xᵢ ∈ 𝒩_x \ {y}` and
`yⱼ ∈ 𝒩_y \ {x}`, the unique path is `xᵢ - x - y - yⱼ`, so
`d_G(xᵢ, yⱼ) = d_G(xᵢ, x) + d_G(x, y) + d_G(y, yⱼ)` (`main.tex:193`). -/
theorem vertexDist_tree_three_edge {V : Type*} [Finite V]
    (W : WeightedGraph V) (hT : W.graph.IsTree) {x y xᵢ yⱼ : V}
    (hxy : W.graph.Adj x y) (hx : W.graph.Adj x xᵢ) (hx_ne : xᵢ ≠ y)
    (hy : W.graph.Adj y yⱼ) (hy_ne : yⱼ ≠ x) :
    vertexDist W.graph W.weight xᵢ yⱼ =
      vertexDist W.graph W.weight xᵢ x + vertexDist W.graph W.weight x y +
        vertexDist W.graph W.weight y yⱼ := by
  have hne_xy : x ≠ y := hxy.ne
  have hne_xix : xᵢ ≠ x := hx.symm.ne
  have hne_yyj : y ≠ yⱼ := hy.ne
  have hne_xiyj : xᵢ ≠ yⱼ := by
    intro heq
    subst heq
    have hpath2 : (Walk.cons hx.symm (Walk.cons hxy Walk.nil)).IsPath := by
      rw [Walk.isPath_def]
      simp [hne_xix, hx_ne, hne_xy]
    have hpath1 : (Walk.cons hy.symm Walk.nil).IsPath := Walk.IsPath.of_adj hy.symm
    have hEq := Subtype.ext_iff.mp
      ((hT.isAcyclic.subsingleton_path xᵢ y).elim ⟨_, hpath2⟩ ⟨_, hpath1⟩)
    have hlen := congrArg Walk.length hEq
    simp at hlen
  let w₃ : W.graph.Walk xᵢ yⱼ := Walk.cons hx.symm (Walk.cons hxy (Walk.cons hy Walk.nil))
  have hw₃_path : w₃.IsPath := by
    rw [Walk.isPath_def]
    simp [w₃, hne_xix, hx_ne, hne_xiyj, hne_xy, hy_ne.symm, hne_yyj]
  obtain ⟨p, hp, hlen⟩ := exists_isPath_walkLength_eq_vertexDist
    (fun _ _ h ↦ W.weight_nonneg h) (W.connected xᵢ yⱼ)
  have hp_eq : p = w₃ := Subtype.ext_iff.mp
    ((hT.isAcyclic.subsingleton_path xᵢ yⱼ).elim ⟨p, hp⟩ ⟨w₃, hw₃_path⟩)
  rw [← hlen, hp_eq]
  simp only [w₃, walkLength_cons, walkLength_nil, add_zero]
  rw [vertexDist_eq_weight_of_isTree W hT hx.symm,
    vertexDist_eq_weight_of_isTree W hT hxy,
    vertexDist_eq_weight_of_isTree W hT hy]
  ring

/-- **Section 2, Eq. (2.7) (`main.tex:195`)**: On a finite weighted tree, the Earth Mover distance
for an edge `(x, y)` with nonempty excluded neighborhoods is given in closed form by
`W₁(x, y) = (1/p) ∑ᵢ d_G(xᵢ, x) + d_G(x, y) + (1/q) ∑ⱼ d_G(y, yⱼ)`. -/
theorem edgeEarthMoverDist_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) [DecidableRel W.graph.Adj] (hT : W.graph.IsTree)
    {x y : V} (hxy : W.graph.Adj x y)
    [Nonempty (exclNeighbors W.graph x y)] [Nonempty (exclNeighbors W.graph y x)] :
    edgeEarthMoverDist W x y =
      (Fintype.card (exclNeighbors W.graph x y) : ℝ)⁻¹ *
        ∑ u : exclNeighbors W.graph x y, vertexDist W.graph W.weight u.1 x +
      vertexDist W.graph W.weight x y +
      (Fintype.card (exclNeighbors W.graph y x) : ℝ)⁻¹ *
        ∑ v : exclNeighbors W.graph y x, vertexDist W.graph W.weight y v.1 := by
  unfold edgeEarthMoverDist
  exact earthMoverDist_of_decomposable
    (fun u : exclNeighbors W.graph x y ↦ vertexDist W.graph W.weight u.1 x)
    (fun v : exclNeighbors W.graph y x ↦ vertexDist W.graph W.weight y v.1)
    (vertexDist W.graph W.weight x y)
    (fun u v ↦ by
      simpa [edgeNeighborDist, add_assoc, add_comm, add_left_comm] using
        vertexDist_tree_three_edge W hT hxy u.2.1 u.2.2 v.2.1 v.2.2)

/-- Closed-form Ollivier–Ricci curvature on a finite weighted tree. -/
theorem ollivierRicci_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) [DecidableRel W.graph.Adj] (hT : W.graph.IsTree)
    {x y : V} (hxy : W.graph.Adj x y)
    [Nonempty (exclNeighbors W.graph x y)] [Nonempty (exclNeighbors W.graph y x)] :
    ollivierRicci W x y =
      -((Fintype.card (exclNeighbors W.graph x y) : ℝ)⁻¹ *
          ∑ u : exclNeighbors W.graph x y, vertexDist W.graph W.weight u.1 x +
        (Fintype.card (exclNeighbors W.graph y x) : ℝ)⁻¹ *
          ∑ v : exclNeighbors W.graph y x, vertexDist W.graph W.weight y v.1) /
        vertexDist W.graph W.weight x y := by
  unfold ollivierRicci
  rw [edgeEarthMoverDist_isTree W hT hxy]
  have hdpos : 0 < vertexDist W.graph W.weight x y :=
    vertexDist_pos_of_ne W.weight_pos (W.connected x y) hxy.ne
  have hdne : vertexDist W.graph W.weight x y ≠ 0 := hdpos.ne'
  field_simp [hdne]
  ring

/-- **Section 2, Item 3 (Graph specialization, `main.tex:186-188`)**: When `p = q` via
equivalences `eX : Fin p ≃ exclNeighbors W.graph x y` and
`eY : Fin p ≃ exclNeighbors W.graph y x`, the edge Earth Mover distance equals the minimum over
all permutations `π` of `(1/p) ∑ j, d_G(x_{π j}, y_j)`. -/
theorem edgeEarthMoverDist_eq_inf_perm {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) [DecidableRel W.graph.Adj] {x y : V}
    {p : ℕ} [NeZero p]
    (eX : Fin p ≃ exclNeighbors W.graph x y) (eY : Fin p ≃ exclNeighbors W.graph y x) :
    edgeEarthMoverDist W x y =
      Finset.univ.inf' Finset.univ_nonempty
        (fun π : Equiv.Perm (Fin p) ↦
          (p : ℝ)⁻¹ * ∑ j : Fin p, vertexDist W.graph W.weight (eX (π j)).1 (eY j).1) := by
  let d' : Fin p → Fin p → ℝ := fun i j ↦ vertexDist W.graph W.weight (eX i).1 (eY j).1
  have hrew : edgeEarthMoverDist W x y = earthMoverDist d' := by
    have hcardX : Fintype.card (exclNeighbors W.graph x y) = p := by
      simpa using Fintype.card_congr eX.symm
    have hcardY : Fintype.card (exclNeighbors W.graph y x) = p := by
      simpa using Fintype.card_congr eY.symm
    unfold edgeEarthMoverDist earthMoverDist
    congr 1
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨Matrix.of fun i j ↦ γ (eX i) (eY j), ?_, ?_⟩
      · exact
          { nonneg := fun i j ↦ hγ.nonneg (eX i) (eY j)
            col_sum := fun j ↦ by
              simpa [Matrix.of_apply, hcardY] using
                (Equiv.sum_comp eX (fun u ↦ γ u (eY j))).trans (hγ.col_sum (eY j))
            row_sum := fun i ↦ by
              simpa [Matrix.of_apply, hcardX] using
                (Equiv.sum_comp eY (fun v ↦ γ (eX i) v)).trans (hγ.row_sum (eX i)) }
      · unfold transportCost
        rw [← Equiv.sum_comp eX]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp eY]
        rfl
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨Matrix.of fun u v ↦ γ (eX.symm u) (eY.symm v), ?_, ?_⟩
      · exact
          { nonneg := fun u v ↦ hγ.nonneg (eX.symm u) (eY.symm v)
            col_sum := fun v ↦ by
              simpa [Matrix.of_apply, hcardY] using
                (Equiv.sum_comp eX.symm (fun i ↦ γ i (eY.symm v))).trans (hγ.col_sum (eY.symm v))
            row_sum := fun u ↦ by
              simpa [Matrix.of_apply, hcardX] using
                (Equiv.sum_comp eY.symm (fun j ↦ γ (eX.symm u) j)).trans (hγ.row_sum (eX.symm u)) }
      · unfold transportCost
        rw [← Equiv.sum_comp eX.symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp eY.symm]
        simp [edgeNeighborDist, d']
  rw [hrew, earthMoverDist_eq_inf_perm d']
  simp only [Fintype.card_fin, d']

/-! ### Appendix A: Concrete ORC calculation for Fig. 1 (`main.tex:601-658`) -/

/-- The `3 × 4` geodesic distance matrix from Appendix A, Eq. (A1) (`main.tex:606-610`). -/
def fig1DistMatrix : Fin 3 → Fin 4 → ℝ
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 3 | 1, 3 => 3
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 3

/-- The optimal transport plan from Appendix A (`main.tex:651`). -/
noncomputable def fig1Plan : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 4 | 0, 3 => 1 / 12
    | 1, 2 => 1 / 6 | 1, 3 => 1 / 6
    | 2, 1 => 1 / 4 | 2, 2 => 1 / 12
    | _, _ => 0

theorem isUniformTransportPlan_fig1Plan : IsUniformTransportPlan fig1Plan where
  nonneg i j := by
    fin_cases i <;> fin_cases j <;> simp [fig1Plan]
  col_sum j := by
    fin_cases j <;> simp [fig1Plan, Fin.sum_univ_three] <;> norm_num
  row_sum i := by
    fin_cases i <;> simp [fig1Plan, Fin.sum_univ_four] <;> norm_num

theorem transportCost_fig1Plan : transportCost fig1DistMatrix fig1Plan = 25 / 12 := by
  simp [transportCost, fig1DistMatrix, fig1Plan, Fin.sum_univ_three, Fin.sum_univ_four]
  norm_num

/-- **Appendix A (`main.tex:650-653`)**: The exact Earth Mover distance of the `3 × 4` matrix in
Eq. (A1) is `25 / 12`, certified via Kantorovich dual potentials `u = (-1, 0, -1)` and
`v = (2, 3, 3, 3)`. -/
theorem fig1_earthMoverDist : earthMoverDist fig1DistMatrix = 25 / 12 := by
  refine le_antisymm ?_ ?_
  · rw [← transportCost_fig1Plan]
    exact earthMoverDist_le fig1DistMatrix isUniformTransportPlan_fig1Plan
  · let u : Fin 3 → ℝ := ![(-1 : ℝ), 0, -1]
    let v : Fin 4 → ℝ := ![(2 : ℝ), 3, 3, 3]
    have hdual : ∀ i j, u i + v j ≤ fig1DistMatrix i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [u, v, fig1DistMatrix] <;> norm_num
    have hle := le_earthMoverDist_of_dual fig1DistMatrix u v hdual
    have hval : (Fintype.card (Fin 3) : ℝ)⁻¹ * ∑ i, u i +
        (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ j, v j = 25 / 12 := by
      simp [u, v, Fin.sum_univ_three, Fin.sum_univ_four]
      norm_num
    linarith

/-- Computable Boolean adjacency predicate for the 10-vertex unit-weight graph realizing Appendix A
(`0 = x`, `1 = y`, `2..4 = x₁..x₃`, `5..8 = y₁..y₄`, `9 = z`). -/
@[expose] def fig1AdjBool (a b : Fin 10) : Bool :=
  let pair (u v : Fin 10) : Bool := (a == u && b == v) || (a == v && b == u)
  pair 0 1 || pair 0 2 || pair 0 3 || pair 0 4 ||
  pair 1 5 || pair 1 6 || pair 1 7 || pair 1 8 ||
  pair 2 5 || pair 2 3 || pair 5 8 ||
  pair 4 9 || pair 9 6 || pair 9 7

/-- Concrete 10-vertex simple graph realizing the edge `(x, y)` and all 12 geodesic distances of
Appendix A, Eq. (A1) (`main.tex:606-610`). -/
@[expose] def fig1SimpleGraph : SimpleGraph (Fin 10) where
  Adj a b := fig1AdjBool a b = true
  symm := ⟨fun a b h ↦ by revert a b h; decide⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

instance instDecidableRelFig1SimpleGraph : DecidableRel fig1SimpleGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (fig1AdjBool a b = true))

/-- `fig1SimpleGraph` is connected. -/
theorem fig1SimpleGraph_connected : fig1SimpleGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin 10, fig1SimpleGraph.Reachable 0 w from
    (h0 u).symm.trans (h0 v)
  intro w
  have h01 : fig1SimpleGraph.Adj 0 1 := by decide
  have h02 : fig1SimpleGraph.Adj 0 2 := by decide
  have h03 : fig1SimpleGraph.Adj 0 3 := by decide
  have h04 : fig1SimpleGraph.Adj 0 4 := by decide
  have h15 : fig1SimpleGraph.Adj 1 5 := by decide
  have h16 : fig1SimpleGraph.Adj 1 6 := by decide
  have h17 : fig1SimpleGraph.Adj 1 7 := by decide
  have h18 : fig1SimpleGraph.Adj 1 8 := by decide
  have h49 : fig1SimpleGraph.Adj 4 9 := by decide
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h02.reachable
  · exact h03.reachable
  · exact h04.reachable
  · exact h01.reachable.trans h15.reachable
  · exact h01.reachable.trans h16.reachable
  · exact h01.reachable.trans h17.reachable
  · exact h01.reachable.trans h18.reachable
  · exact h04.reachable.trans h49.reachable

/-- Unit-weight graph realization of Appendix A (`main.tex:601-658`). -/
@[expose] def fig1Graph : WeightedGraph (Fin 10) where
  graph := fig1SimpleGraph
  weight := fun _ ↦ 1
  weight_pos := fun _ _ _ ↦ by norm_num
  connected := fig1SimpleGraph_connected

instance instDecidableRelFig1Graph : DecidableRel fig1Graph.graph.Adj :=
  instDecidableRelFig1SimpleGraph

private lemma walkLength_unit_eq_length {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : walkLength (fun _ ↦ (1 : ℝ)) p = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons h q ih => simp [ih, add_comm]

private lemma exists_walk_length_eq_vertexDist_fig1 (u v : Fin 10) :
    ∃ p : fig1SimpleGraph.Walk u v,
      (p.length : ℝ) = vertexDist fig1SimpleGraph (fun _ ↦ 1) u v := by
  obtain ⟨p, -, hlen⟩ := exists_isPath_walkLength_eq_vertexDist
    (G := fig1SimpleGraph) (w := fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ by norm_num)
    (fig1SimpleGraph_connected u v)
  exact ⟨p, by rwa [← walkLength_unit_eq_length p]⟩

private lemma vertexDist_fig1Graph_ge_two {u v : Fin 10} (hne : u ≠ v)
    (hnadj : ¬fig1SimpleGraph.Adj u v) : 2 ≤ vertexDist fig1SimpleGraph (fun _ ↦ 1) u v := by
  obtain ⟨p, hlen⟩ := exists_walk_length_eq_vertexDist_fig1 u v
  rw [← hlen]
  cases p with
  | nil => exact absurd rfl hne
  | cons h1 q =>
    cases q with
    | nil => exact absurd h1 hnadj
    | cons h2 r =>
      have : (2 : ℕ) ≤ r.length + 2 := Nat.le_add_left 2 r.length
      exact_mod_cast this

private lemma vertexDist_fig1Graph_ge_three {u v : Fin 10} (hne : u ≠ v)
    (hnadj : ¬fig1SimpleGraph.Adj u v)
    (hn2 : ∀ w : Fin 10, ¬(fig1SimpleGraph.Adj u w ∧ fig1SimpleGraph.Adj w v)) :
    3 ≤ vertexDist fig1SimpleGraph (fun _ ↦ 1) u v := by
  obtain ⟨p, hlen⟩ := exists_walk_length_eq_vertexDist_fig1 u v
  rw [← hlen]
  cases p with
  | nil => exact absurd rfl hne
  | cons h1 q =>
    cases q with
    | nil => exact absurd h1 hnadj
    | cons h2 r =>
      cases r with
      | nil => exact absurd ⟨h1, h2⟩ (hn2 _)
      | cons h3 s =>
        have : (3 : ℕ) ≤ s.length + 3 := Nat.le_add_left 3 s.length
        exact_mod_cast this

private lemma vertexDist_fig1Graph_eq_one {u v : Fin 10} (h : fig1SimpleGraph.Adj u v) :
    vertexDist fig1SimpleGraph (fun _ ↦ 1) u v = 1 := by
  refine le_antisymm (vertexDist_adj_le (fun _ _ _ ↦ by norm_num) h) ?_
  obtain ⟨p, hlen⟩ := exists_walk_length_eq_vertexDist_fig1 u v
  rw [← hlen]
  cases p with
  | nil => exact absurd rfl h.ne
  | cons h1 q =>
    have : (1 : ℕ) ≤ q.length + 1 := Nat.le_add_left 1 q.length
    exact_mod_cast this

private lemma vertexDist_fig1Graph_eq_two {u w v : Fin 10}
    (hne : u ≠ v) (hnadj : ¬fig1SimpleGraph.Adj u v)
    (h1 : fig1SimpleGraph.Adj u w) (h2 : fig1SimpleGraph.Adj w v) :
    vertexDist fig1SimpleGraph (fun _ ↦ 1) u v = 2 := by
  refine le_antisymm ?_ (vertexDist_fig1Graph_ge_two hne hnadj)
  have hle := vertexDist_le (G := fig1SimpleGraph) (w := fun _ ↦ (1 : ℝ))
    (fun _ _ _ ↦ by norm_num) (Walk.cons h1 (Walk.cons h2 Walk.nil))
  simp only [walkLength_cons, walkLength_nil, add_zero] at hle
  linarith

private lemma vertexDist_fig1Graph_eq_three {u w₁ w₂ v : Fin 10}
    (hne : u ≠ v) (hnadj : ¬fig1SimpleGraph.Adj u v)
    (hn2 : ∀ w : Fin 10, ¬(fig1SimpleGraph.Adj u w ∧ fig1SimpleGraph.Adj w v))
    (h1 : fig1SimpleGraph.Adj u w₁) (h2 : fig1SimpleGraph.Adj w₁ w₂)
    (h3 : fig1SimpleGraph.Adj w₂ v) :
    vertexDist fig1SimpleGraph (fun _ ↦ 1) u v = 3 := by
  refine le_antisymm ?_ (vertexDist_fig1Graph_ge_three hne hnadj hn2)
  have hle := vertexDist_le (G := fig1SimpleGraph) (w := fun _ ↦ (1 : ℝ))
    (fun _ _ _ ↦ by norm_num) (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))
  simp only [walkLength_cons, walkLength_nil, add_zero] at hle
  linarith

/-- Equivalence enumerating `𝒩_x \ {y} = {x₁, x₂, x₃}` in `fig1Graph`. -/
def fig1ExclXEquiv : Fin 3 ≃ exclNeighbors fig1Graph.graph 0 1 where
  toFun
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨4, by decide⟩
  invFun u :=
    match u.1 with
    | 2 => 0
    | 3 => 1
    | _ => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv u := by
    rcases u with ⟨v, hv⟩
    fin_cases v <;> first | exact absurd hv (by decide) | rfl

/-- Equivalence enumerating `𝒩_y \ {x} = {y₁, y₂, y₃, y₄}` in `fig1Graph`. -/
def fig1ExclYEquiv : Fin 4 ≃ exclNeighbors fig1Graph.graph 1 0 where
  toFun
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨6, by decide⟩
    | 2 => ⟨7, by decide⟩
    | 3 => ⟨8, by decide⟩
  invFun v :=
    match v.1 with
    | 5 => 0
    | 6 => 1
    | 7 => 2
    | _ => 3
  left_inv j := by fin_cases j <;> rfl
  right_inv v := by
    rcases v with ⟨w, hw⟩
    fin_cases w <;> first | exact absurd hw (by decide) | rfl

/-- `fig1Graph` realizes all 12 geodesic distances of Appendix A, Eq. (A1) (`main.tex:606-610`). -/
theorem fig1Graph_neighborDist_eq (i : Fin 3) (j : Fin 4) :
    edgeNeighborDist fig1Graph 0 1 (fig1ExclXEquiv i) (fig1ExclYEquiv j) =
      fig1DistMatrix i j := by
  unfold edgeNeighborDist fig1Graph
  fin_cases i <;> fin_cases j <;>
    simp only [fig1ExclXEquiv, fig1ExclYEquiv, fig1DistMatrix]
  · exact vertexDist_fig1Graph_eq_one (by decide)
  · exact vertexDist_fig1Graph_eq_three (w₁ := 0) (w₂ := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact vertexDist_fig1Graph_eq_three (w₁ := 0) (w₂ := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact vertexDist_fig1Graph_eq_two (w := 5) (by decide) (by decide) (by decide) (by decide)
  · exact vertexDist_fig1Graph_eq_two (w := 2) (by decide) (by decide) (by decide) (by decide)
  · exact vertexDist_fig1Graph_eq_three (w₁ := 0) (w₂ := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact vertexDist_fig1Graph_eq_three (w₁ := 0) (w₂ := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact vertexDist_fig1Graph_eq_three (w₁ := 0) (w₂ := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact vertexDist_fig1Graph_eq_three (w₁ := 0) (w₂ := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact vertexDist_fig1Graph_eq_two (w := 9) (by decide) (by decide) (by decide) (by decide)
  · exact vertexDist_fig1Graph_eq_two (w := 9) (by decide) (by decide) (by decide) (by decide)
  · exact vertexDist_fig1Graph_eq_three (w₁ := 0) (w₂ := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- **Appendix A (`main.tex:653`)**: The edge Earth Mover distance on `fig1Graph` equals `25 / 12`.
-/
theorem fig1Graph_edgeEarthMoverDist : edgeEarthMoverDist fig1Graph 0 1 = 25 / 12 := by
  have hcardX : Fintype.card (exclNeighbors fig1Graph.graph 0 1) = 3 := by
    simpa using Fintype.card_congr fig1ExclXEquiv.symm
  have hcardY : Fintype.card (exclNeighbors fig1Graph.graph 1 0) = 4 := by
    simpa using Fintype.card_congr fig1ExclYEquiv.symm
  have heq : edgeEarthMoverDist fig1Graph 0 1 = earthMoverDist fig1DistMatrix := by
    unfold edgeEarthMoverDist earthMoverDist
    congr 1
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨Matrix.of fun i j ↦ γ (fig1ExclXEquiv i) (fig1ExclYEquiv j), ?_, ?_⟩
      · exact
          { nonneg := fun i j ↦ hγ.nonneg _ _
            col_sum := fun j ↦ by
              simpa [Matrix.of_apply, hcardY] using
                (Equiv.sum_comp fig1ExclXEquiv (fun u ↦ γ u (fig1ExclYEquiv j))).trans
                  (hγ.col_sum (fig1ExclYEquiv j))
            row_sum := fun i ↦ by
              simpa [Matrix.of_apply, hcardX] using
                (Equiv.sum_comp fig1ExclYEquiv (fun v ↦ γ (fig1ExclXEquiv i) v)).trans
                  (hγ.row_sum (fig1ExclXEquiv i)) }
      · unfold transportCost
        rw [← Equiv.sum_comp fig1ExclXEquiv]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp fig1ExclYEquiv]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [fig1Graph_neighborDist_eq i j]
        rfl
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨Matrix.of fun u v ↦ γ (fig1ExclXEquiv.symm u) (fig1ExclYEquiv.symm v), ?_, ?_⟩
      · exact
          { nonneg := fun u v ↦ hγ.nonneg _ _
            col_sum := fun v ↦ by
              simpa [Matrix.of_apply, hcardY] using
                (Equiv.sum_comp fig1ExclXEquiv.symm
                  (fun i ↦ γ i (fig1ExclYEquiv.symm v))).trans (hγ.col_sum _)
            row_sum := fun u ↦ by
              simpa [Matrix.of_apply, hcardX] using
                (Equiv.sum_comp fig1ExclYEquiv.symm
                  (fun j ↦ γ (fig1ExclXEquiv.symm u) j)).trans (hγ.row_sum _) }
      · unfold transportCost
        rw [← Equiv.sum_comp fig1ExclXEquiv.symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp fig1ExclYEquiv.symm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdist := fig1Graph_neighborDist_eq (fig1ExclXEquiv.symm i) (fig1ExclYEquiv.symm j)
        simp only [Equiv.apply_symm_apply] at hdist
        simp only [Matrix.of_apply]
        rw [hdist]
  rw [heq, fig1_earthMoverDist]

/-- **Appendix A, Eq. (A6) (`main.tex:656`)**: The Ollivier–Ricci curvature of edge `(x, y)` in
`fig1Graph` is `1 - (25 / 12) / 1 = -13 / 12`. -/
theorem fig1Graph_ollivierRicci : ollivierRicci fig1Graph 0 1 = -13 / 12 := by
  unfold ollivierRicci
  rw [fig1Graph_edgeEarthMoverDist]
  have hd : vertexDist fig1Graph.graph fig1Graph.weight 0 1 = 1 :=
    vertexDist_fig1Graph_eq_one (by decide)
  rw [hd]
  norm_num

end Papers.arxiv_2512_09822
