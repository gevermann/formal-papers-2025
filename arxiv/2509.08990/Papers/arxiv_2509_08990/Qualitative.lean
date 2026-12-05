module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Thomas Lewis, Dustin Nichols, "Numerical Approximation and Bifurcation
Results for an Elliptic Problem with Superlinear Subcritical Nonlinearity on the Boundary",
arXiv:2509.08990, https://arxiv.org/abs/2509.08990v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2509_08990.Problem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Qualitative Properties and A Priori Stability Bounds for Discrete Solutions

This module establishes the qualitative properties and a priori stability bounds for nonnegative
solutions of the discrete single-equation and coupled elliptic finite-difference boundary value
problems on rectangular grids `RectGrid N`: interior zero propagation, strict positivity of
modified and nontrivial solutions, the discrete maximum principle on smooth boundary nodes, the
a priori $L^\infty$ stability bound under superlinear boundary growth, the reduction of solutions
of the original problem to the $\rho = 0$ modified problem inside the order box, and the
corresponding qualitative extensions to the coupled discrete system.

## Main declarations

* `Papers.arxiv_2509_08990.eq_zero_neighbors_of_eq_zero_isInterior`,
  `eq_zero_on_isActive_of_isInterior_eq_zero`,
  `exists_isSmoothBoundary_eq_zero_of_isInterior_eq_zero`, `pos_on_isInterior_of_exists_pos`:
  interior zero propagation across the active grid via axial neighbor steps and Manhattan-distance
  induction.
* `Papers.arxiv_2509_08990.laplacian_nonpos_of_isMax_isInterior`,
  `not_isInterior_of_pos_of_isMax`, `exists_isSmoothBoundary_isMax_of_interior_eq`,
  `isSmoothBoundary_of_isMax_of_exists_pos`: general discrete maximum principle for nonnegative
  solutions of the interior equation $-\Delta_h u_h + u_h = 0$.
* `Papers.arxiv_2509_08990.exists_inward_neighbor_normalDeriv_eq`,
  `normalDeriv_le_div_hMin`: two-point inward-neighbor representation and upper bound for the
  discrete outward normal derivative on the smooth boundary.
* `Papers.arxiv_2509_08990.pos_of_isModifiedSingleFDSolution`: strict positivity on
  all active nodes for nonnegative solutions of the modified single-equation problem.
* `Papers.arxiv_2509_08990.isSmoothBoundary_of_isMax_of_isModifiedSingleFDSolution`,
  `exists_isSmoothBoundary_isMax_of_isModifiedSingleFDSolution`: discrete maximum principle for
  nonnegative solutions of the modified single-equation problem.
* `Papers.arxiv_2509_08990.pos_of_isSingleFDSolution_of_exists_pos`,
  `pos_of_isSingleFDSolution_of_pos_zero`,
  `isSmoothBoundary_of_isMax_of_isSingleFDSolution_of_exists_pos`,
  `exists_isSmoothBoundary_isMax_of_isSingleFDSolution`: positivity and discrete maximum principle
  for solutions of the unmodified single-equation problem (including the case $\rho = 0$ and
  $f(0) = 0$).
* `Papers.arxiv_2509_08990.le_apriori_const_of_isSingleFDSolution`,
  `sup'_le_apriori_const_of_isSingleFDSolution`,
  `exists_apriori_bound_of_satisfiesGrowthInfty`: a priori stability bound $u_h \le C$ on all
  active nodes under superlinear boundary growth.
* `Papers.arxiv_2509_08990.isModifiedSingleFDSolution_zero_of_isSingleFDSolution`,
  `cor_stability`, `cor_stability_of_satisfiesGrowthInfty`: every nonnegative solution of the
  original discrete problem yields a nonnegative solution of the $\rho = 0$ modified problem inside
  `orderBox G K` whenever $K \ge C h^* / h_*$ and $M_K \ge C$.
* `Papers.arxiv_2509_08990.pos_of_isModifiedCoupledFDSolution`,
  `isSmoothBoundary_of_isMax_of_isModifiedCoupledFDSolution`,
  `exists_isSmoothBoundary_isMax_of_isCoupledFDSolution`,
  `pos_of_isCoupledFDSolution_of_exists_pos`: positivity and discrete maximum principle extensions
  for the coupled discrete elliptic system.

## Source correspondence

`3-main-arXiv.tex`:
* Lemma 2.2 (`\label{lem:positivity}`, Section 2.2): `pos_of_isModifiedSingleFDSolution`.
* Lemma 2.3 (`\label{lem:discrete_max_principle}`, Section 2.2):
  `isSmoothBoundary_of_isMax_of_isModifiedSingleFDSolution`,
  `exists_isSmoothBoundary_isMax_of_isModifiedSingleFDSolution`.
* Remark 2.1 (`\label{rem:rhozero}`, Section 2.2): `exists_isSmoothBoundary_isMax_of_interior_eq`,
  `isSmoothBoundary_of_isMax_of_isSingleFDSolution_of_exists_pos`,
  `exists_isSmoothBoundary_isMax_of_isSingleFDSolution`,
  `pos_of_isSingleFDSolution_of_exists_pos`, `pos_of_isSingleFDSolution_of_pos_zero`.
* Theorem 2.1 (`\label{thm:stability}`, Section 2.2): `le_apriori_const_of_isSingleFDSolution`,
  `sup'_le_apriori_const_of_isSingleFDSolution`, `exists_apriori_bound_of_satisfiesGrowthInfty`.
* Corollary 2.1 (`\label{cor:stability}`, Section 2.2):
  `isModifiedSingleFDSolution_zero_of_isSingleFDSolution`, `cor_stability`,
  `cor_stability_of_satisfiesGrowthInfty`.
* Coupled-system extensions (`\eqref{d_sol}`, Section 4):
  `pos_of_isModifiedCoupledFDSolution`,
  `isSmoothBoundary_of_isMax_of_isModifiedCoupledFDSolution`,
  `exists_isSmoothBoundary_isMax_of_isCoupledFDSolution`,
  `pos_of_isCoupledFDSolution_of_exists_pos`.

## Formalization Notes

* In the proof of `\label{lem:positivity}` (Section 2.2), the lower-face normal derivative
  inequality is written with $\delta^+_{x_i, h_i} u_h(x_\alpha) > 0$ rather than
  $-\delta^+_{x_i, h_i} u_h(x_\alpha) > 0$; the deduced inequality
  $u_h(x_{\alpha + e_i}) < u_h(x_\alpha) = 0$ and the lemma statement are unaffected.
* The cutoff range $[\rho / \lambda, K / (\lambda h^*)]$ requires $\rho \le K / h^*$ (Section 2.2
  writes $\rho < K / h_*$), matching `mul_cutoffFun_mem_Icc` in `Problem.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2509_08990

section InteriorPropagation

variable {N : ℕ}

/-- If a grid function is nonnegative on active nodes, satisfies $-\Delta_h u + u = 0$ at an
interior node $\alpha$, and vanishes at $\alpha$, then it vanishes at every immediate axial
neighbor $\alpha \pm e_i$. -/
lemma eq_zero_neighbors_of_eq_zero_isInterior (G : RectGrid N) {u : G.Node → ℝ}
    (hu_nonneg : ∀ β, G.IsActive β → 0 ≤ u β)
    {α : G.Node} (hα : G.IsInterior α)
    (hα_eq : -G.laplacian u α + u α = 0)
    (huα : u α = 0) (i : Fin N) :
    u (G.shiftPos α i (hα i).2) = 0 ∧ u (G.shiftNeg α i (hα i).1) = 0 := by
  have hlap : G.laplacian u α = 0 := by linarith
  rw [G.laplacian_of_isInterior u hα] at hlap
  have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ (u (G.shiftPos α j (hα j).2) - 2 * u α + u (G.shiftNeg α j (hα j).1)) /
        G.step j ^ 2 := by
    intro j _
    have hp : 0 ≤ u (G.shiftPos α j (hα j).2) :=
      hu_nonneg _ (G.isActive_shiftPos_of_isInterior hα j)
    have hn : 0 ≤ u (G.shiftNeg α j (hα j).1) :=
      hu_nonneg _ (G.isActive_shiftNeg_of_isInterior hα j)
    have hs : 0 < G.step j ^ 2 := sq_pos_of_pos (G.step_pos j)
    have hnum : 0 ≤ u (G.shiftPos α j (hα j).2) - 2 * u α + u (G.shiftNeg α j (hα j).1) := by
      linarith
    exact div_nonneg hnum hs.le
  have hi_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hlap i (Finset.mem_univ i)
  have hsi_ne : G.step i ^ 2 ≠ 0 := (sq_pos_of_pos (G.step_pos i)).ne'
  have hnum_zero :
      u (G.shiftPos α i (hα i).2) - 2 * u α + u (G.shiftNeg α i (hα i).1) = 0 :=
    (div_eq_zero_iff.mp hi_zero).resolve_right hsi_ne
  have hp : 0 ≤ u (G.shiftPos α i (hα i).2) :=
    hu_nonneg _ (G.isActive_shiftPos_of_isInterior hα i)
  have hn : 0 ≤ u (G.shiftNeg α i (hα i).1) :=
    hu_nonneg _ (G.isActive_shiftNeg_of_isInterior hα i)
  exact ⟨by linarith, by linarith⟩

/-- Helper: zero propagation between any two interior nodes via Manhattan-distance induction. -/
private lemma eq_zero_of_isInterior_eq_zero_interior (G : RectGrid N) {u : G.Node → ℝ}
    (hu_nonneg : ∀ β, G.IsActive β → 0 ≤ u β)
    (hint : ∀ β, G.IsInterior β → -G.laplacian u β + u β = 0)
    {α β : G.Node} (hα : G.IsInterior α) (hβ : G.IsInterior β) (huα : u α = 0) :
    u β = 0 := by
  suffices h : ∀ k : ℕ, ∀ γ : G.Node, G.IsInterior γ → u γ = 0 →
      (∑ i : Fin N, Int.natAbs (((γ i : ℕ) : ℤ) - ((β i : ℕ) : ℤ))) = k → u β = 0 from
    h _ α hα huα rfl
  intro k
  induction k with
  | zero =>
    intro γ _ huγ hsum
    have hEq : γ = β := by
      funext i
      have hi : Int.natAbs (((γ i : ℕ) : ℤ) - ((β i : ℕ) : ℤ)) = 0 :=
        Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
      exact Fin.ext (by omega)
    rw [← hEq]
    exact huγ
  | succ k ih =>
    intro γ hγ huγ hsum
    have hne : ∃ i : Fin N, (γ i : ℕ) ≠ (β i : ℕ) := by
      by_contra hall
      push Not at hall
      have h0 : (∑ i : Fin N, Int.natAbs (((γ i : ℕ) : ℤ) - ((β i : ℕ) : ℤ))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hi : (γ i : ℕ) = (β i : ℕ) := hall i
          omega
      omega
    obtain ⟨i, hi⟩ := hne
    have hnb := eq_zero_neighbors_of_eq_zero_isInterior G hu_nonneg hγ (hint γ hγ) huγ i
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · let γ' : G.Node := G.shiftPos γ i (hγ i).2
      have hγ'_int : G.IsInterior γ' := by
        intro j
        by_cases hji : j = i
        · subst j
          have hγi := hγ i
          have hβi := hβ i
          have hval : (γ' i : ℕ) = (γ i : ℕ) + 1 := G.shiftPos_apply_same γ i (hγ i).2
          omega
        · dsimp only [γ']
          rw [G.shiftPos_apply_ne γ (hγ i).2 hji]
          exact hγ j
      have hsum' : (∑ j : Fin N, Int.natAbs (((γ' j : ℕ) : ℤ) - ((β j : ℕ) : ℤ))) = k := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun j : Fin N ↦ Int.natAbs (((γ j : ℕ) : ℤ) - ((β j : ℕ) : ℤ))) (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun j : Fin N ↦ Int.natAbs (((γ' j : ℕ) : ℤ) - ((β j : ℕ) : ℤ))) (Finset.mem_univ i)
        have herase :
            ∑ j ∈ Finset.univ.erase i, Int.natAbs (((γ' j : ℕ) : ℤ) - ((β j : ℕ) : ℤ)) =
              ∑ j ∈ Finset.univ.erase i, Int.natAbs (((γ j : ℕ) : ℤ) - ((β j : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          dsimp only [γ']
          rw [G.shiftPos_apply_ne γ (hγ i).2 (Finset.ne_of_mem_erase hj)]
        have hval : (γ' i : ℕ) = (γ i : ℕ) + 1 := G.shiftPos_apply_same γ i (hγ i).2
        omega
      exact ih γ' hγ'_int hnb.1 hsum'
    · let γ' : G.Node := G.shiftNeg γ i (hγ i).1
      have hγ'_int : G.IsInterior γ' := by
        intro j
        by_cases hji : j = i
        · subst j
          have hγi := hγ i
          have hβi := hβ i
          have hval : (γ' i : ℕ) = (γ i : ℕ) - 1 := G.shiftNeg_apply_same γ i (hγ i).1
          omega
        · dsimp only [γ']
          rw [G.shiftNeg_apply_ne γ (hγ i).1 hji]
          exact hγ j
      have hsum' : (∑ j : Fin N, Int.natAbs (((γ' j : ℕ) : ℤ) - ((β j : ℕ) : ℤ))) = k := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun j : Fin N ↦ Int.natAbs (((γ j : ℕ) : ℤ) - ((β j : ℕ) : ℤ))) (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun j : Fin N ↦ Int.natAbs (((γ' j : ℕ) : ℤ) - ((β j : ℕ) : ℤ))) (Finset.mem_univ i)
        have herase :
            ∑ j ∈ Finset.univ.erase i, Int.natAbs (((γ' j : ℕ) : ℤ) - ((β j : ℕ) : ℤ)) =
              ∑ j ∈ Finset.univ.erase i, Int.natAbs (((γ j : ℕ) : ℤ) - ((β j : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          dsimp only [γ']
          rw [G.shiftNeg_apply_ne γ (hγ i).1 (Finset.ne_of_mem_erase hj)]
        have hval : (γ' i : ℕ) = (γ i : ℕ) - 1 := G.shiftNeg_apply_same γ i (hγ i).1
        omega
      exact ih γ' hγ'_int hnb.2 hsum'

/-- Zero propagation across the active grid: if a grid function is nonnegative on active nodes,
satisfies $-\Delta_h u + u = 0$ on all interior nodes, and vanishes at some interior node
$\alpha$, then it vanishes at every active node. -/
theorem eq_zero_on_isActive_of_isInterior_eq_zero (G : RectGrid N) {u : G.Node → ℝ}
    (hu_nonneg : ∀ β, G.IsActive β → 0 ≤ u β)
    (hint : ∀ β, G.IsInterior β → -G.laplacian u β + u β = 0)
    {α : G.Node} (hα : G.IsInterior α) (huα : u α = 0) :
    ∀ β, G.IsActive β → u β = 0 := by
  intro β hβ
  rcases (G.isActive_iff β).mp hβ with hβ_int | hβ_sb
  · exact eq_zero_of_isInterior_eq_zero_interior G hu_nonneg hint hα hβ_int huα
  · have ⟨i, hi, _⟩ := hβ_sb
    rcases hi with hi | hi
    · let γ : G.Node := G.shiftPos β i (G.succ_lt_m_of_eq_zero hi)
      have hγ : G.IsInterior γ := G.isInterior_shiftPos_of_isSmoothBoundary_left hβ_sb hi
      have huγ : u γ = 0 :=
        eq_zero_of_isInterior_eq_zero_interior G hu_nonneg hint hα hγ huα
      have hnb := (eq_zero_neighbors_of_eq_zero_isInterior G hu_nonneg hγ (hint γ hγ) huγ i).2
      rw [G.shiftNeg_shiftPos β i (G.succ_lt_m_of_eq_zero hi) (hγ i).1] at hnb
      exact hnb
    · let γ : G.Node := G.shiftNeg β i (G.pos_of_succ_eq_m hi)
      have hγ : G.IsInterior γ := G.isInterior_shiftNeg_of_isSmoothBoundary_right hβ_sb hi
      have huγ : u γ = 0 :=
        eq_zero_of_isInterior_eq_zero_interior G hu_nonneg hint hα hγ huα
      have hnb := (eq_zero_neighbors_of_eq_zero_isInterior G hu_nonneg hγ (hint γ hγ) huγ i).1
      rw [G.shiftPos_shiftNeg β i (G.pos_of_succ_eq_m hi) (hγ i).2] at hnb
      exact hnb

/-- If a grid function on an $N$-dimensional grid ($N \ge 1$) is nonnegative on active nodes,
satisfies $-\Delta_h u + u = 0$ on all interior nodes, and vanishes at some interior node, then it
vanishes at some smooth boundary node. -/
lemma exists_isSmoothBoundary_eq_zero_of_isInterior_eq_zero (G : RectGrid N) [NeZero N]
    {u : G.Node → ℝ}
    (hu_nonneg : ∀ β, G.IsActive β → 0 ≤ u β)
    (hint : ∀ β, G.IsInterior β → -G.laplacian u β + u β = 0)
    {α : G.Node} (hα : G.IsInterior α) (huα : u α = 0) :
    ∃ β : G.Node, G.IsSmoothBoundary β ∧ u β = 0 := by
  obtain ⟨β, hβ⟩ := G.exists_isSmoothBoundary
  exact ⟨β, hβ, eq_zero_on_isActive_of_isInterior_eq_zero G hu_nonneg hint hα huα β (Or.inr hβ)⟩

/-- If a grid function is nonnegative on active nodes, satisfies $-\Delta_h u + u = 0$ on all
interior nodes, and is strictly positive at some active node, then it is strictly positive at every
interior node. -/
lemma pos_on_isInterior_of_exists_pos (G : RectGrid N) {u : G.Node → ℝ}
    (hu_nonneg : ∀ β, G.IsActive β → 0 ≤ u β)
    (hint : ∀ β, G.IsInterior β → -G.laplacian u β + u β = 0)
    (hpos : ∃ β, G.IsActive β ∧ 0 < u β) :
    ∀ α, G.IsInterior α → 0 < u α := by
  obtain ⟨β, hβ_act, hβ_pos⟩ := hpos
  intro α hα
  by_contra hle
  have hα_nonneg : 0 ≤ u α := hu_nonneg α (Or.inl hα)
  have huα : u α = 0 := le_antisymm (le_of_not_gt hle) hα_nonneg
  have hβ_zero := eq_zero_on_isActive_of_isInterior_eq_zero G hu_nonneg hint hα huα β hβ_act
  linarith

/-- At an interior maximizer of a grid function over active nodes, the discrete Laplacian is
nonpositive. -/
lemma laplacian_nonpos_of_isMax_isInterior (G : RectGrid N) {u : G.Node → ℝ}
    {α₀ : G.Node} (hα₀ : G.IsInterior α₀)
    (hmax : ∀ β, G.IsActive β → u β ≤ u α₀) :
    G.laplacian u α₀ ≤ 0 := by
  rw [G.laplacian_of_isInterior u hα₀]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hp : u (G.shiftPos α₀ i (hα₀ i).2) ≤ u α₀ :=
    hmax _ (G.isActive_shiftPos_of_isInterior hα₀ i)
  have hn : u (G.shiftNeg α₀ i (hα₀ i).1) ≤ u α₀ :=
    hmax _ (G.isActive_shiftNeg_of_isInterior hα₀ i)
  have hs : 0 < G.step i ^ 2 := sq_pos_of_pos (G.step_pos i)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le

/-- A grid function satisfying $-\Delta_h u + u = 0$ at an interior node $\alpha_0$ cannot attain a
strictly positive maximum over active nodes at $\alpha_0$. -/
lemma not_isInterior_of_pos_of_isMax (G : RectGrid N) {u : G.Node → ℝ}
    {α₀ : G.Node} (hα₀ : G.IsInterior α₀)
    (hα₀_eq : -G.laplacian u α₀ + u α₀ = 0)
    (hpos : 0 < u α₀)
    (hmax : ∀ β, G.IsActive β → u β ≤ u α₀) : False := by
  have hlap : G.laplacian u α₀ ≤ 0 := laplacian_nonpos_of_isMax_isInterior G hα₀ hmax
  linarith

/-- If a grid function satisfies $-\Delta_h u + u = 0$ on all interior nodes and is strictly
positive at some active node, then every active node attaining its maximum over active nodes lies
on the smooth boundary. -/
lemma isSmoothBoundary_of_isMax_of_exists_pos (G : RectGrid N) {u : G.Node → ℝ}
    (hint : ∀ β, G.IsInterior β → -G.laplacian u β + u β = 0)
    (hpos : ∃ β, G.IsActive β ∧ 0 < u β)
    {α₀ : G.Node} (hα₀ : G.IsActive α₀)
    (hmax : ∀ β, G.IsActive β → u β ≤ u α₀) :
    G.IsSmoothBoundary α₀ := by
  rcases (G.isActive_iff α₀).mp hα₀ with hα₀_int | hα₀_sb
  · obtain ⟨β, hβ_act, hβ_pos⟩ := hpos
    have hα₀_pos : 0 < u α₀ := lt_of_lt_of_le hβ_pos (hmax β hβ_act)
    exact False.elim
      (not_isInterior_of_pos_of_isMax G hα₀_int (hint α₀ hα₀_int) hα₀_pos hmax)
  · exact hα₀_sb

/-- Discrete maximum principle for the interior equation: any grid function on an $N$-dimensional
grid ($N \ge 1$) that is nonnegative on active nodes and satisfies $-\Delta_h u + u = 0$ on all
interior nodes attains its maximum over active nodes at some smooth boundary node. -/
theorem exists_isSmoothBoundary_isMax_of_interior_eq (G : RectGrid N) [NeZero N]
    {u : G.Node → ℝ}
    (hu_nonneg : ∀ β, G.IsActive β → 0 ≤ u β)
    (hint : ∀ β, G.IsInterior β → -G.laplacian u β + u β = 0) :
    ∃ α₀ : G.Node, G.IsSmoothBoundary α₀ ∧ ∀ β, G.IsActive β → u β ≤ u α₀ := by
  have hne : (Finset.univ : Finset G.ActiveNode).Nonempty :=
    Finset.univ_nonempty_iff.mpr G.nonempty_activeNode
  obtain ⟨⟨α₀, hα₀⟩, _, hmax_fin⟩ :=
    Finset.exists_max_image Finset.univ (fun p : G.ActiveNode ↦ u p.1) hne
  have hmax : ∀ β, G.IsActive β → u β ≤ u α₀ := fun β hβ ↦ hmax_fin ⟨β, hβ⟩ (Finset.mem_univ _)
  by_cases hpos : 0 < u α₀
  · exact ⟨α₀, isSmoothBoundary_of_isMax_of_exists_pos G hint ⟨α₀, hα₀, hpos⟩ hα₀ hmax, hmax⟩
  · have hα₀_zero : u α₀ = 0 := le_antisymm (le_of_not_gt hpos) (hu_nonneg α₀ hα₀)
    obtain ⟨γ, hγ⟩ := G.exists_isSmoothBoundary
    have hγ_zero : u γ = 0 :=
      le_antisymm (by linarith [hmax γ (Or.inr hγ)]) (hu_nonneg γ (Or.inr hγ))
    refine ⟨γ, hγ, fun β hβ ↦ ?_⟩
    linarith [hmax β hβ]

/-- At any smooth boundary node $\alpha$, there exist a boundary coordinate $i$ and an inward
interior neighbor $\gamma$ such that
$\nabla_h^* u(x_\alpha) \cdot \widehat{n} = (u(\alpha) - u(\gamma)) / h_i$. -/
lemma exists_inward_neighbor_normalDeriv_eq (G : RectGrid N) (u : G.Node → ℝ) {α : G.Node}
    (hα : G.IsSmoothBoundary α) :
    ∃ (i : Fin N) (γ : G.Node),
      G.IsInterior γ ∧ G.normalDeriv u α = (u α - u γ) / G.step i := by
  have ⟨i, hi, _⟩ := hα
  rcases hi with hi | hi
  · exact ⟨i, G.shiftPos α i (G.succ_lt_m_of_eq_zero hi),
      G.isInterior_shiftPos_of_isSmoothBoundary_left hα hi,
      G.normalDeriv_eq_sub_div_step_left u hα hi⟩
  · exact ⟨i, G.shiftNeg α i (G.pos_of_succ_eq_m hi),
      G.isInterior_shiftNeg_of_isSmoothBoundary_right hα hi,
      G.normalDeriv_eq_sub_div_step_right u hα hi⟩

/-- At any smooth boundary node $\alpha$ of an $N$-dimensional grid ($N \ge 1$), if $u$ is
nonnegative on active nodes, then
$\nabla_h^* u(x_\alpha) \cdot \widehat{n} \le u(\alpha) / h_*$. -/
lemma normalDeriv_le_div_hMin (G : RectGrid N) [NeZero N] {u : G.Node → ℝ}
    (hu_nonneg : ∀ β, G.IsActive β → 0 ≤ u β)
    {α : G.Node} (hα : G.IsSmoothBoundary α) :
    G.normalDeriv u α ≤ u α / G.hMin := by
  obtain ⟨i, γ, hγ_int, hnd⟩ := exists_inward_neighbor_normalDeriv_eq G u hα
  rw [hnd]
  have hγ_nonneg : 0 ≤ u γ := hu_nonneg γ (Or.inl hγ_int)
  have hα_nonneg : 0 ≤ u α := hu_nonneg α (Or.inr hα)
  have hstep1 : (u α - u γ) / G.step i ≤ u α / G.step i :=
    div_le_div_of_nonneg_right (by linarith) (G.step_pos i).le
  have hstep2 : u α / G.step i ≤ u α / G.hMin :=
    div_le_div_of_nonneg_left hα_nonneg G.hMin_pos (G.hMin_le_step i)
  exact hstep1.trans hstep2

/-- Helper: strict positivity on all active nodes whenever the outward normal derivative is
strictly positive at any smooth boundary node where $u$ vanishes. -/
private lemma pos_of_interior_eq_of_normalDeriv_pos_at_zero (G : RectGrid N) [NeZero N]
    {u : G.Node → ℝ}
    (hu_nonneg : ∀ β, G.IsActive β → 0 ≤ u β)
    (hint : ∀ β, G.IsInterior β → -G.laplacian u β + u β = 0)
    (hbdy_pos : ∀ β, G.IsSmoothBoundary β → u β = 0 → 0 < G.normalDeriv u β) :
    ∀ α, G.IsActive α → 0 < u α := by
  have hnot_sb_zero : ∀ β, G.IsSmoothBoundary β → u β ≠ 0 := by
    intro β hβ hβ0
    have hnd_pos : 0 < G.normalDeriv u β := hbdy_pos β hβ hβ0
    obtain ⟨i, γ, hγ_int, hnd⟩ := exists_inward_neighbor_normalDeriv_eq G u hβ
    rw [hnd, hβ0, zero_sub] at hnd_pos
    have hγ_nonneg : 0 ≤ u γ := hu_nonneg γ (Or.inl hγ_int)
    have hle : -u γ / G.step i ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (G.step_pos i).le
    linarith
  intro α hα
  by_contra hle
  have huα : u α = 0 := le_antisymm (le_of_not_gt hle) (hu_nonneg α hα)
  rcases (G.isActive_iff α).mp hα with hα_int | hα_sb
  · obtain ⟨β, hβ_sb, hβ0⟩ :=
      exists_isSmoothBoundary_eq_zero_of_isInterior_eq_zero G hu_nonneg hint hα_int huα
    exact hnot_sb_zero β hβ_sb hβ0
  · exact hnot_sb_zero α hα_sb huα

/-- Helper: strict positivity on all active nodes for any nontrivial nonnegative grid function
satisfying $-\Delta_h u + u = 0$ in the interior and $\nabla_h^* u \cdot \widehat{n} \ge 0$ at
smooth boundary zeros. -/
private lemma pos_of_interior_eq_of_normalDeriv_nonneg_of_exists_pos (G : RectGrid N)
    {u : G.Node → ℝ}
    (hu_nonneg : ∀ β, G.IsActive β → 0 ≤ u β)
    (hint : ∀ β, G.IsInterior β → -G.laplacian u β + u β = 0)
    (hbdy_nonneg : ∀ β, G.IsSmoothBoundary β → u β = 0 → 0 ≤ G.normalDeriv u β)
    (hpos : ∃ β, G.IsActive β ∧ 0 < u β) :
    ∀ α, G.IsActive α → 0 < u α := by
  have hint_pos := pos_on_isInterior_of_exists_pos G hu_nonneg hint hpos
  intro α hα
  rcases (G.isActive_iff α).mp hα with hα_int | hα_sb
  · exact hint_pos α hα_int
  · by_contra hle
    have huα : u α = 0 := le_antisymm (le_of_not_gt hle) (hu_nonneg α hα)
    have hnd_nonneg : 0 ≤ G.normalDeriv u α := hbdy_nonneg α hα_sb huα
    obtain ⟨i, γ, hγ_int, hnd⟩ := exists_inward_neighbor_normalDeriv_eq G u hα_sb
    rw [hnd, huα, zero_sub] at hnd_nonneg
    have hγ_pos : 0 < u γ := hint_pos γ hγ_int
    have hlt : -u γ / G.step i < 0 :=
      div_neg_of_neg_of_pos (by linarith) (G.step_pos i)
    linarith

end InteriorPropagation

section SingleQualitative

variable {N : ℕ}

/-- Strict positivity of nonnegative solutions to the modified discrete single-equation problem:
for $\lambda > 0$, $\rho > 0$, and $\rho \le K / h^*$, any nonnegative solution $u_h$ is strictly
positive on every active grid node. -/
theorem pos_of_isModifiedSingleFDSolution (G : RectGrid N) [NeZero N]
    {lam ρ K : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (hρK : ρ ≤ K / G.hMax)
    {f : ℝ → ℝ} {u : G.Node → ℝ}
    (hu_nonneg : ∀ α, G.IsActive α → 0 ≤ u α)
    (hu_sol : IsModifiedSingleFDSolution G lam ρ K f u) :
    ∀ α, G.IsActive α → 0 < u α := by
  obtain ⟨hint, hbdy⟩ := (isModifiedSingleFDSolution_iff G lam ρ K f u).mp hu_sol
  refine pos_of_interior_eq_of_normalDeriv_pos_at_zero G hu_nonneg hint fun β hβ _ ↦ ?_
  have hnd : G.normalDeriv u β = lam * cutoffFun lam G.hMax ρ K f (u β) := by
    linarith [hbdy β hβ]
  have hlo : ρ ≤ lam * cutoffFun lam G.hMax ρ K f (u β) :=
    (mul_cutoffFun_mem_Icc hlam G.hMax_pos hρK f (u β)).1
  linarith

/-- Every active maximizer of a nonnegative solution to the modified discrete single-equation
problem with $\lambda > 0$, $\rho > 0$, and $\rho \le K / h^*$ must lie on the smooth boundary. -/
theorem isSmoothBoundary_of_isMax_of_isModifiedSingleFDSolution (G : RectGrid N) [NeZero N]
    {lam ρ K : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (hρK : ρ ≤ K / G.hMax)
    {f : ℝ → ℝ} {u : G.Node → ℝ}
    (hu_nonneg : ∀ α, G.IsActive α → 0 ≤ u α)
    (hu_sol : IsModifiedSingleFDSolution G lam ρ K f u)
    {α₀ : G.Node} (hα₀ : G.IsActive α₀)
    (hmax : ∀ β, G.IsActive β → u β ≤ u α₀) :
    G.IsSmoothBoundary α₀ := by
  have hpos := pos_of_isModifiedSingleFDSolution G hlam hρ hρK hu_nonneg hu_sol α₀ hα₀
  have hint := ((isModifiedSingleFDSolution_iff G lam ρ K f u).mp hu_sol).1
  exact isSmoothBoundary_of_isMax_of_exists_pos G hint ⟨α₀, hα₀, hpos⟩ hα₀ hmax

/-- Discrete maximum principle for the modified single-equation problem: any nonnegative solution
with $\lambda > 0$, $\rho > 0$, and $\rho \le K / h^*$ attains its maximum over active nodes on
the smooth boundary. -/
theorem exists_isSmoothBoundary_isMax_of_isModifiedSingleFDSolution (G : RectGrid N) [NeZero N]
    {lam ρ K : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (hρK : ρ ≤ K / G.hMax)
    {f : ℝ → ℝ} {u : G.Node → ℝ}
    (hu_nonneg : ∀ α, G.IsActive α → 0 ≤ u α)
    (hu_sol : IsModifiedSingleFDSolution G lam ρ K f u) :
    ∃ α₀ : G.Node, G.IsSmoothBoundary α₀ ∧ ∀ β, G.IsActive β → u β ≤ u α₀ := by
  have hne : (Finset.univ : Finset G.ActiveNode).Nonempty :=
    Finset.univ_nonempty_iff.mpr G.nonempty_activeNode
  obtain ⟨⟨α₀, hα₀⟩, _, hmax_fin⟩ :=
    Finset.exists_max_image Finset.univ (fun p : G.ActiveNode ↦ u p.1) hne
  have hmax : ∀ β, G.IsActive β → u β ≤ u α₀ := fun β hβ ↦ hmax_fin ⟨β, hβ⟩ (Finset.mem_univ _)
  exact ⟨α₀,
    isSmoothBoundary_of_isMax_of_isModifiedSingleFDSolution G hlam hρ hρK hu_nonneg hu_sol hα₀ hmax,
    hmax⟩

/-- Discrete maximum principle for nontrivial solutions of the unmodified single-equation problem:
if $u_h$ solves the unmodified discrete problem and takes a strictly positive value at some active
node, then every active node attaining its maximum over active nodes lies on the smooth
boundary. -/
theorem isSmoothBoundary_of_isMax_of_isSingleFDSolution_of_exists_pos (G : RectGrid N)
    {lam : ℝ} {f : ℝ → ℝ} {u : G.Node → ℝ}
    (hu_sol : IsSingleFDSolution G lam f u)
    (hpos : ∃ β, G.IsActive β ∧ 0 < u β)
    {α₀ : G.Node} (hα₀ : G.IsActive α₀)
    (hmax : ∀ β, G.IsActive β → u β ≤ u α₀) :
    G.IsSmoothBoundary α₀ :=
  isSmoothBoundary_of_isMax_of_exists_pos G
    ((isSingleFDSolution_iff G lam f u).mp hu_sol).1 hpos hα₀ hmax

/-- Discrete maximum principle for the unmodified single-equation problem: any nonnegative solution
on an $N$-dimensional grid ($N \ge 1$) attains its maximum over active nodes on the smooth
boundary. -/
theorem exists_isSmoothBoundary_isMax_of_isSingleFDSolution (G : RectGrid N) [NeZero N]
    {lam : ℝ} {f : ℝ → ℝ} {u : G.Node → ℝ}
    (hu_nonneg : ∀ α, G.IsActive α → 0 ≤ u α)
    (hu_sol : IsSingleFDSolution G lam f u) :
    ∃ α₀ : G.Node, G.IsSmoothBoundary α₀ ∧ ∀ β, G.IsActive β → u β ≤ u α₀ :=
  exists_isSmoothBoundary_isMax_of_interior_eq G hu_nonneg
    ((isSingleFDSolution_iff G lam f u).mp hu_sol).1

/-- Strict positivity of nontrivial nonnegative solutions to the unmodified single-equation problem:
if $\lambda > 0$, $f(0) \ge 0$, and $u_h$ is a nonnegative solution that is strictly positive at
some active node, then $u_h$ is strictly positive at every active node (including the smooth
boundary, even when $f(0) = 0$). -/
theorem pos_of_isSingleFDSolution_of_exists_pos (G : RectGrid N)
    {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ} (hf0 : 0 ≤ f 0) {u : G.Node → ℝ}
    (hu_nonneg : ∀ α, G.IsActive α → 0 ≤ u α)
    (hu_sol : IsSingleFDSolution G lam f u)
    (hpos : ∃ β, G.IsActive β ∧ 0 < u β) :
    ∀ α, G.IsActive α → 0 < u α := by
  obtain ⟨hint, hbdy⟩ := (isSingleFDSolution_iff G lam f u).mp hu_sol
  refine pos_of_interior_eq_of_normalDeriv_nonneg_of_exists_pos G hu_nonneg hint
    (fun β hβ hβ0 ↦ ?_) hpos
  have hnd : G.normalDeriv u β = lam * f (u β) := by linarith [hbdy β hβ]
  rw [hnd, hβ0]
  exact mul_nonneg hlam.le hf0

/-- Strict positivity of all nonnegative solutions to the unmodified single-equation problem when
$\lambda > 0$ and $f(0) > 0$. -/
theorem pos_of_isSingleFDSolution_of_pos_zero (G : RectGrid N) [NeZero N]
    {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ} (hf0 : 0 < f 0) {u : G.Node → ℝ}
    (hu_nonneg : ∀ α, G.IsActive α → 0 ≤ u α)
    (hu_sol : IsSingleFDSolution G lam f u) :
    ∀ α, G.IsActive α → 0 < u α := by
  obtain ⟨hint, hbdy⟩ := (isSingleFDSolution_iff G lam f u).mp hu_sol
  refine pos_of_interior_eq_of_normalDeriv_pos_at_zero G hu_nonneg hint fun β hβ hβ0 ↦ ?_
  have hnd : G.normalDeriv u β = lam * f (u β) := by linarith [hbdy β hβ]
  rw [hnd, hβ0]
  exact mul_pos hlam hf0

end SingleQualitative

section StabilityBounds

variable {N : ℕ}

/-- A priori stability bound for nonnegative discrete solutions: if $\lambda > 0$, $C > 0$, and
$f(s) / s > 1 / (\lambda h_*)$ for all $s > C$, then every nonnegative solution $u_h$ of the
discrete single-equation problem satisfies $u_h(x_\alpha) \le C$ at every active node. -/
theorem le_apriori_const_of_isSingleFDSolution (G : RectGrid N) [NeZero N]
    {lam C : ℝ} (hlam : 0 < lam) (hC : 0 < C) {f : ℝ → ℝ}
    (hf : ∀ s, C < s → 1 / (lam * G.hMin) < f s / s)
    {u : G.Node → ℝ}
    (hu_nonneg : ∀ α, G.IsActive α → 0 ≤ u α)
    (hu_sol : IsSingleFDSolution G lam f u) :
    ∀ α, G.IsActive α → u α ≤ C := by
  obtain ⟨α₀, hα₀_sb, hmax⟩ :=
    exists_isSmoothBoundary_isMax_of_isSingleFDSolution G hu_nonneg hu_sol
  suffices hα₀_le : u α₀ ≤ C from fun α hα ↦ (hmax α hα).trans hα₀_le
  by_contra hgt
  have hC_lt : C < u α₀ := lt_of_not_ge hgt
  have hu0_pos : 0 < u α₀ := lt_trans hC hC_lt
  have hbdy := ((isSingleFDSolution_iff G lam f u).mp hu_sol).2 α₀ hα₀_sb
  have hnd_le : G.normalDeriv u α₀ ≤ u α₀ / G.hMin :=
    normalDeriv_le_div_hMin G hu_nonneg hα₀_sb
  have hlamf_le : lam * f (u α₀) ≤ u α₀ / G.hMin := by linarith
  have hhMin_pos : 0 < G.hMin := G.hMin_pos
  have hmul_le : lam * G.hMin * f (u α₀) ≤ u α₀ := by
    have h1 := mul_le_mul_of_nonneg_right hlamf_le hhMin_pos.le
    have h2 : u α₀ / G.hMin * G.hMin = u α₀ := div_mul_cancel₀ (u α₀) hhMin_pos.ne'
    linarith
  have hratio := hf (u α₀) hC_lt
  have hprod_pos : 0 < lam * G.hMin * u α₀ := by positivity
  have hmul_lt := mul_lt_mul_of_pos_right hratio hprod_pos
  have hlhs : 1 / (lam * G.hMin) * (lam * G.hMin * u α₀) = u α₀ := by
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hh_ne : G.hMin ≠ 0 := hhMin_pos.ne'
    field_simp [hlam_ne, hh_ne]
  have hrhs : f (u α₀) / u α₀ * (lam * G.hMin * u α₀) = lam * G.hMin * f (u α₀) := by
    have hu0_ne : u α₀ ≠ 0 := hu0_pos.ne'
    field_simp [hu0_ne]
  linarith

/-- Maximum-norm form of the a priori stability bound over all active grid nodes. -/
theorem sup'_le_apriori_const_of_isSingleFDSolution (G : RectGrid N) [NeZero N]
    {lam C : ℝ} (hlam : 0 < lam) (hC : 0 < C) {f : ℝ → ℝ}
    (hf : ∀ s, C < s → 1 / (lam * G.hMin) < f s / s)
    {u : G.Node → ℝ}
    (hu_nonneg : ∀ α, G.IsActive α → 0 ≤ u α)
    (hu_sol : IsSingleFDSolution G lam f u) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr G.nonempty_activeNode)
      (fun p : G.ActiveNode ↦ u p.1) ≤ C :=
  Finset.sup'_le _ _ fun p _ ↦
    le_apriori_const_of_isSingleFDSolution G hlam hC hf hu_nonneg hu_sol p.1 p.2

/-- Uniform a priori bound under the superlinear subcritical growth hypothesis
$\mathrm{(H)}_\infty$: for any $\lambda > 0$ there exists $C > 0$ bounding every nonnegative
discrete solution on all active nodes. -/
theorem exists_apriori_bound_of_satisfiesGrowthInfty (G : RectGrid N) [NeZero N]
    {lam p b : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : SatisfiesGrowthInfty N f p b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : G.Node → ℝ,
        (∀ α, G.IsActive α → 0 ≤ u α) →
        IsSingleFDSolution G lam f u →
        ∀ α, G.IsActive α → u α ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_apriori_const_of_satisfiesGrowthInfty hf (1 / (lam * G.hMin))
  exact ⟨C, hC, fun u hu_nonneg hu_sol ↦
    le_apriori_const_of_isSingleFDSolution G hlam hC (fun s hs ↦ hbound s hs) hu_nonneg hu_sol⟩

/-- Any nonnegative solution of the unmodified discrete single-equation problem automatically solves
the $\rho = 0$ modified problem whenever $f$ is nonnegative on $[0, \infty)$, $C > 0$ satisfies the
a priori superlinearity bound, and $K \ge C h^* / h_*$. -/
theorem isModifiedSingleFDSolution_zero_of_isSingleFDSolution (G : RectGrid N) [NeZero N]
    {lam C K : ℝ} (hlam : 0 < lam) (hC : 0 < C) {f : ℝ → ℝ}
    (hf_nonneg : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hf_bound : ∀ s, C < s → 1 / (lam * G.hMin) < f s / s)
    (hK : C * G.hMax / G.hMin ≤ K)
    {u : G.Node → ℝ}
    (hu_nonneg : ∀ α, G.IsActive α → 0 ≤ u α)
    (hu_sol : IsSingleFDSolution G lam f u) :
    IsModifiedSingleFDSolution G lam 0 K f u := by
  have hu_le_C := le_apriori_const_of_isSingleFDSolution G hlam hC hf_bound hu_nonneg hu_sol
  refine (isSingleFDSolution_iff_of_cutoffFun_eq G lam 0 K f u ?_).mp hu_sol
  intro α hα_sb
  have hlo : 0 / lam ≤ f (u α) := by
    rw [zero_div]
    exact hf_nonneg (u α) (hu_nonneg α (Or.inr hα_sb))
  have hhi : f (u α) ≤ K / (lam * G.hMax) := by
    have hbdy := ((isSingleFDSolution_iff G lam f u).mp hu_sol).2 α hα_sb
    have hnd_le : G.normalDeriv u α ≤ u α / G.hMin := normalDeriv_le_div_hMin G hu_nonneg hα_sb
    have hlamf_le : lam * f (u α) ≤ u α / G.hMin := by linarith
    have hu_div_le : u α / G.hMin ≤ C / G.hMin :=
      div_le_div_of_nonneg_right (hu_le_C α (Or.inr hα_sb)) G.hMin_pos.le
    have hC_div_le : C / G.hMin ≤ K / G.hMax := by
      have h1 := div_le_div_of_nonneg_right hK G.hMax_pos.le
      have h2 : C * G.hMax / G.hMin / G.hMax = C / G.hMin := by
        have hhMax_ne : G.hMax ≠ 0 := G.hMax_pos.ne'
        have hhMin_ne : G.hMin ≠ 0 := G.hMin_pos.ne'
        field_simp [hhMax_ne, hhMin_ne]
      linarith
    have hlamf_le_K : lam * f (u α) ≤ K / G.hMax :=
      hlamf_le.trans (hu_div_le.trans hC_div_le)
    have hdiv := div_le_div_of_nonneg_right hlamf_le_K hlam.le
    have hlhs : lam * f (u α) / lam = f (u α) := mul_div_cancel_left₀ (f (u α)) hlam.ne'
    have hrhs : K / G.hMax / lam = K / (lam * G.hMax) := by
      rw [div_div, mul_comm G.hMax lam]
    linarith
  exact (cutoffFun_eq_self_of_mem_Icc hlo hhi).symm

/-- Existence of a shared nonnegative solution to the $\rho = 0$ modified problem and the original
discrete problem inside `orderBox G K`: if a nonnegative solution to the original discrete problem
exists, $f$ is nonnegative on $[0, \infty)$, $C > 0$ satisfies the a priori superlinearity bound,
$K \ge C h^* / h_*$, and $M_K \ge C$, then there exists a globally nonnegative grid function in
`orderBox G K` solving both problems. -/
theorem cor_stability (G : RectGrid N) [NeZero N]
    {lam C K : ℝ} (hlam : 0 < lam) (hC : 0 < C) {f : ℝ → ℝ}
    (hf_nonneg : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hf_bound : ∀ s, C < s → 1 / (lam * G.hMin) < f s / s)
    (hK : C * G.hMax / G.hMin ≤ K)
    (hMK : C ≤ superBoundM G K)
    (hex : ∃ u : G.Node → ℝ,
      (∀ α, G.IsActive α → 0 ≤ u α) ∧ IsSingleFDSolution G lam f u) :
    ∃ u : G.Node → ℝ,
      (∀ α, 0 ≤ u α) ∧ u ∈ orderBox G K ∧
        IsModifiedSingleFDSolution G lam 0 K f u ∧ IsSingleFDSolution G lam f u := by
  obtain ⟨u, hu_nonneg, hu_sol⟩ := hex
  let u' : G.Node → ℝ := fun α ↦ if G.IsActive α then u α else 0
  have hu'_eq : ∀ α, G.IsActive α → u' α = u α := fun α hα ↦ by
    dsimp only [u']
    exact ite_eq_left_iff.mpr fun h ↦ absurd hα h
  have hu'_sol : IsSingleFDSolution G lam f u' :=
    (isSingleFDSolution_congr_active G lam f hu'_eq).mpr hu_sol
  have hu'_nonneg : ∀ α, 0 ≤ u' α := by
    intro α
    dsimp only [u']
    split_ifs with hα
    · exact hu_nonneg α hα
    · exact le_rfl
  have hu'_le_C : ∀ α, u' α ≤ C := by
    have hu_le_C := le_apriori_const_of_isSingleFDSolution G hlam hC hf_bound hu_nonneg hu_sol
    intro α
    dsimp only [u']
    split_ifs with hα
    · exact hu_le_C α hα
    · exact hC.le
  have hK_pos : 0 < K := by
    have hpos : 0 < C * G.hMax / G.hMin := by
      have hhMax := G.hMax_pos
      have hhMin := G.hMin_pos
      positivity
    linarith
  have hu'_box : u' ∈ orderBox G K := by
    rw [mem_orderBox_iff]
    intro α
    refine ⟨?_, ?_⟩
    · rw [subSol_def, Pi.zero_apply]
      exact hu'_nonneg α
    · rw [superSol_def]
      split_ifs
      · exact (hu'_le_C α).trans hMK
      · linarith [hu'_le_C α]
  have hu'_mod : IsModifiedSingleFDSolution G lam 0 K f u' :=
    isModifiedSingleFDSolution_zero_of_isSingleFDSolution G hlam hC hf_nonneg hf_bound hK
      (fun α _ ↦ hu'_nonneg α) hu'_sol
  exact ⟨u', hu'_nonneg, hu'_box, hu'_mod, hu'_sol⟩

/-- Corollary 2.1 directly from the superlinear subcritical growth hypothesis
$\mathrm{(H)}_\infty$: for any $\lambda > 0$, if $f$ satisfies $\mathrm{(H)}_\infty$ and is
nonnegative on $[0, \infty)$, and if a nonnegative discrete solution exists, then there exists an a
priori constant $C > 0$ with $f(s) / s > 1 / (\lambda h_*)$ for all $s > C$ such that parameters
$K > 0$ with $K \ge C h^* / h_*$ and $M_K \ge C$ exist and, for every such $K$, there exists a
globally nonnegative grid function in `orderBox G K` solving both the $\rho = 0$ modified problem
and the original discrete problem. -/
theorem cor_stability_of_satisfiesGrowthInfty (G : RectGrid N) [NeZero N]
    {lam p b : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf_growth : SatisfiesGrowthInfty N f p b)
    (hf_nonneg : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hex : ∃ u : G.Node → ℝ,
      (∀ α, G.IsActive α → 0 ≤ u α) ∧ IsSingleFDSolution G lam f u) :
    ∃ C : ℝ,
      0 < C ∧
      (∀ s, C < s → 1 / (lam * G.hMin) < f s / s) ∧
      (∃ K : ℝ, 0 < K ∧ C * G.hMax / G.hMin ≤ K ∧ C ≤ superBoundM G K) ∧
      ∀ K : ℝ, C * G.hMax / G.hMin ≤ K → C ≤ superBoundM G K →
        ∃ u : G.Node → ℝ,
          (∀ α, 0 ≤ u α) ∧ u ∈ orderBox G K ∧
            IsModifiedSingleFDSolution G lam 0 K f u ∧ IsSingleFDSolution G lam f u := by
  obtain ⟨C, hC, hf_bound⟩ :=
    exists_apriori_const_of_satisfiesGrowthInfty hf_growth (1 / (lam * G.hMin))
  refine ⟨C, hC, fun s hs ↦ hf_bound s hs, ?_, fun K hK hMK ↦
    cor_stability G hlam hC hf_nonneg (fun s hs ↦ hf_bound s hs) hK hMK hex⟩
  let K₀ : ℝ := max (C * G.hMax / G.hMin) (C * G.hMin ^ 2 / (2 * (N : ℝ)))
  have hK₀_left : C * G.hMax / G.hMin ≤ K₀ := le_max_left _ _
  have hK₀_right : C * G.hMin ^ 2 / (2 * (N : ℝ)) ≤ K₀ := le_max_right _ _
  have hhMax_pos : 0 < G.hMax := G.hMax_pos
  have hhMin_pos : 0 < G.hMin := G.hMin_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) hK₀_left
  have hMK₀ : C ≤ superBoundM G K₀ := by
    rw [superBoundM_def]
    have h1 : C * G.hMin ^ 2 / (2 * (N : ℝ)) / G.hMin ^ 2 ≤ K₀ / G.hMin ^ 2 :=
      div_le_div_of_nonneg_right hK₀_right (sq_pos_of_pos hhMin_pos).le
    have h2 : 2 * (N : ℝ) * (C * G.hMin ^ 2 / (2 * (N : ℝ)) / G.hMin ^ 2) ≤
        2 * (N : ℝ) * (K₀ / G.hMin ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hh_ne : G.hMin ≠ 0 := hhMin_pos.ne'
    have hC_eq : 2 * (N : ℝ) * (C * G.hMin ^ 2 / (2 * (N : ℝ)) / G.hMin ^ 2) = C := by
      field_simp [hN_ne, hh_ne]
    linarith
  exact ⟨K₀, hK₀_pos, hK₀_left, hMK₀⟩

end StabilityBounds

section CoupledQualitative

variable {N : ℕ}

/-- Positivity of nonnegative solutions to the modified discrete coupled system: if $\lambda > 0$,
$\rho > 0$, and $\rho \le K / h^*$, then both components of any nonnegative solution $(u_1, u_2)$
are strictly positive at every active grid node. -/
theorem pos_of_isModifiedCoupledFDSolution (G : RectGrid N) [NeZero N]
    {lam ρ K : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (hρK : ρ ≤ K / G.hMax)
    {f g : ℝ → ℝ} {u₁ u₂ : G.Node → ℝ}
    (hu₁_nonneg : ∀ α, G.IsActive α → 0 ≤ u₁ α)
    (hu₂_nonneg : ∀ α, G.IsActive α → 0 ≤ u₂ α)
    (hsol : IsModifiedCoupledFDSolution G lam ρ K f g u₁ u₂) :
    (∀ α, G.IsActive α → 0 < u₁ α) ∧ (∀ α, G.IsActive α → 0 < u₂ α) := by
  obtain ⟨hint₁, hint₂, hbdy₁, hbdy₂⟩ :=
    (isModifiedCoupledFDSolution_iff G lam ρ K f g u₁ u₂).mp hsol
  refine ⟨?_, ?_⟩
  · refine pos_of_interior_eq_of_normalDeriv_pos_at_zero G hu₁_nonneg hint₁ fun β hβ _ ↦ ?_
    have hnd : G.normalDeriv u₁ β = lam * cutoffFun lam G.hMax ρ K f (u₂ β) := by
      linarith [hbdy₁ β hβ]
    have hlo : ρ ≤ lam * cutoffFun lam G.hMax ρ K f (u₂ β) :=
      (mul_cutoffFun_mem_Icc hlam G.hMax_pos hρK f (u₂ β)).1
    linarith
  · refine pos_of_interior_eq_of_normalDeriv_pos_at_zero G hu₂_nonneg hint₂ fun β hβ _ ↦ ?_
    have hnd : G.normalDeriv u₂ β = lam * cutoffFun lam G.hMax ρ K g (u₁ β) := by
      linarith [hbdy₂ β hβ]
    have hlo : ρ ≤ lam * cutoffFun lam G.hMax ρ K g (u₁ β) :=
      (mul_cutoffFun_mem_Icc hlam G.hMax_pos hρK g (u₁ β)).1
    linarith

/-- Every active maximizer of either component of a nonnegative solution to the modified discrete
coupled system with $\lambda > 0$, $\rho > 0$, and $\rho \le K / h^*$ must lie on the smooth
boundary. -/
theorem isSmoothBoundary_of_isMax_of_isModifiedCoupledFDSolution (G : RectGrid N) [NeZero N]
    {lam ρ K : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (hρK : ρ ≤ K / G.hMax)
    {f g : ℝ → ℝ} {u₁ u₂ : G.Node → ℝ}
    (hu₁_nonneg : ∀ α, G.IsActive α → 0 ≤ u₁ α)
    (hu₂_nonneg : ∀ α, G.IsActive α → 0 ≤ u₂ α)
    (hsol : IsModifiedCoupledFDSolution G lam ρ K f g u₁ u₂) :
    (∀ α₁, G.IsActive α₁ → (∀ β, G.IsActive β → u₁ β ≤ u₁ α₁) → G.IsSmoothBoundary α₁) ∧
      (∀ α₂, G.IsActive α₂ → (∀ β, G.IsActive β → u₂ β ≤ u₂ α₂) → G.IsSmoothBoundary α₂) := by
  obtain ⟨hpos₁, hpos₂⟩ :=
    pos_of_isModifiedCoupledFDSolution G hlam hρ hρK hu₁_nonneg hu₂_nonneg hsol
  obtain ⟨hint₁, hint₂, _, _⟩ := (isModifiedCoupledFDSolution_iff G lam ρ K f g u₁ u₂).mp hsol
  exact ⟨fun α₁ hα₁ hmax₁ ↦
      isSmoothBoundary_of_isMax_of_exists_pos G hint₁ ⟨α₁, hα₁, hpos₁ α₁ hα₁⟩ hα₁ hmax₁,
    fun α₂ hα₂ hmax₂ ↦
      isSmoothBoundary_of_isMax_of_exists_pos G hint₂ ⟨α₂, hα₂, hpos₂ α₂ hα₂⟩ hα₂ hmax₂⟩

/-- Discrete maximum principle for the coupled system: both components of any nonnegative solution
$(u_1, u_2)$ to the discrete coupled boundary value problem on an $N$-dimensional grid ($N \ge 1$)
attain their maxima over active nodes on the smooth boundary. -/
theorem exists_isSmoothBoundary_isMax_of_isCoupledFDSolution (G : RectGrid N) [NeZero N]
    {lam : ℝ} {f g : ℝ → ℝ} {u₁ u₂ : G.Node → ℝ}
    (hu₁_nonneg : ∀ α, G.IsActive α → 0 ≤ u₁ α)
    (hu₂_nonneg : ∀ α, G.IsActive α → 0 ≤ u₂ α)
    (hsol : IsCoupledFDSolution G lam f g u₁ u₂) :
    (∃ α₁ : G.Node, G.IsSmoothBoundary α₁ ∧ ∀ β, G.IsActive β → u₁ β ≤ u₁ α₁) ∧
      (∃ α₂ : G.Node, G.IsSmoothBoundary α₂ ∧ ∀ β, G.IsActive β → u₂ β ≤ u₂ α₂) := by
  obtain ⟨hint₁, hint₂, _, _⟩ := (isCoupledFDSolution_iff G lam f g u₁ u₂).mp hsol
  exact ⟨exists_isSmoothBoundary_isMax_of_interior_eq G hu₁_nonneg hint₁,
    exists_isSmoothBoundary_isMax_of_interior_eq G hu₂_nonneg hint₂⟩

/-- Strict positivity of componentwise nontrivial nonnegative solutions to the discrete coupled
system: if $\lambda > 0$, $f$ and $g$ are nonnegative on $[0, \infty)$, and both components of a
nonnegative solution $(u_1, u_2)$ take a strictly positive value at some active node, then both
components are strictly positive at every active node. -/
theorem pos_of_isCoupledFDSolution_of_exists_pos (G : RectGrid N)
    {lam : ℝ} (hlam : 0 < lam) {f g : ℝ → ℝ}
    (hf_nonneg : ∀ s, 0 ≤ s → 0 ≤ f s) (hg_nonneg : ∀ s, 0 ≤ s → 0 ≤ g s)
    {u₁ u₂ : G.Node → ℝ}
    (hu₁_nonneg : ∀ α, G.IsActive α → 0 ≤ u₁ α)
    (hu₂_nonneg : ∀ α, G.IsActive α → 0 ≤ u₂ α)
    (hsol : IsCoupledFDSolution G lam f g u₁ u₂)
    (hpos₁ : ∃ β, G.IsActive β ∧ 0 < u₁ β)
    (hpos₂ : ∃ β, G.IsActive β ∧ 0 < u₂ β) :
    (∀ α, G.IsActive α → 0 < u₁ α) ∧ (∀ α, G.IsActive α → 0 < u₂ α) := by
  obtain ⟨hint₁, hint₂, hbdy₁, hbdy₂⟩ := (isCoupledFDSolution_iff G lam f g u₁ u₂).mp hsol
  refine ⟨?_, ?_⟩
  · refine pos_of_interior_eq_of_normalDeriv_nonneg_of_exists_pos G hu₁_nonneg hint₁
      (fun β hβ _ ↦ ?_) hpos₁
    have hnd : G.normalDeriv u₁ β = lam * f (u₂ β) := by linarith [hbdy₁ β hβ]
    rw [hnd]
    exact mul_nonneg hlam.le (hf_nonneg (u₂ β) (hu₂_nonneg β (Or.inr hβ)))
  · refine pos_of_interior_eq_of_normalDeriv_nonneg_of_exists_pos G hu₂_nonneg hint₂
      (fun β hβ _ ↦ ?_) hpos₂
    have hnd : G.normalDeriv u₂ β = lam * g (u₁ β) := by linarith [hbdy₂ β hβ]
    rw [hnd]
    exact mul_nonneg hlam.le (hg_nonneg (u₁ β) (hu₁_nonneg β (Or.inr hβ)))

end CoupledQualitative

end Papers.arxiv_2509_08990
