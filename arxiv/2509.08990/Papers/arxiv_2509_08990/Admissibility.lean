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
public import Mathlib.Data.Matrix.Basic
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Admissibility of Modified Discrete Boundary Value Problems

This module formalizes the finite-difference system matrix $A$ on active grid nodes, proves that
$A$ is a monotone nonsingular M-matrix via a direct discrete minimum principle, establishes the
discrete supersolution and subsolution inequalities for $\overline{u}_h$ and $\underline{u}_h$,
constructs the Schauder fixed-point operator $\mathcal{M}$, and proves admissibility (existence of
nonnegative solutions in the order box $\overline{\underline{S}}(\mathcal{T}_h)$) for both the
modified single-equation problem and its coupled-system extension.

## Main declarations

* `Papers.arxiv_2509_08990.restrictActive`, `extendActive`: restriction of a grid function to
  `G.ActiveNode` and zero-extension back to `G.Node`.
* `Papers.arxiv_2509_08990.fdMatrix`: finite-difference operator matrix $A$ on `G.ActiveNode`
  encoding $-\Delta_h w_h + w_h$ at interior nodes and $\nabla_h^* w_h \cdot \widehat{n}$ at smooth
  boundary nodes.
* `Papers.arxiv_2509_08990.fdMatrix_mulVec_of_isInterior`, `fdMatrix_mulVec_of_isSmoothBoundary`:
  exact action of `fdMatrix G` on active-node vectors.
* `Papers.arxiv_2509_08990.fdMatrix_isZMatrix`, `fdMatrix_nonneg_of_mulVec_nonneg`,
  `fdMatrix_isUnit`, `fdMatrix_isMonotone`, `fdMatrix_isNonsingularMMatrix`: Z-matrix,
  inverse-monotonicity, invertibility, monotonicity, and nonsingular M-matrix properties of
  `fdMatrix G`.
* `Papers.arxiv_2509_08990.superSol_strictInterior_eq`, `superSol_interior_ineq`,
  `superSol_normalDeriv_ge`, `mul_cutoffFun_le_superSol_normalDeriv`, `superSol_boundary_ineq`,
  `subSol_interior_eq`, `subSol_boundary_ineq`, `not_isModifiedSingleFDSolution_subSol`:
  supersolution and subsolution inequalities.
* `Papers.arxiv_2509_08990.rhsVec`, `existsUnique_linear_fd_solution`, `fixedPointMap`,
  `fixedPointMap_mapsTo_orderBox`, `continuousOn_fixedPointMap`,
  `exists_nonneg_isModifiedSingleFDSolution`: linearized right-hand side, unique active-node
  linear system solution, Schauder fixed-point operator $\mathcal{M}$, and existence of a
  nonnegative solution to the modified single-equation discrete problem in `orderBox G K`.
* `Papers.arxiv_2509_08990.coupledFixedPointMap`, `coupledFixedPointMap_mapsTo_orderBox`,
  `continuousOn_coupledFixedPointMap`, `exists_nonneg_isModifiedCoupledFDSolution`: product-box
  Schauder fixed-point construction and admissibility for the modified coupled discrete system.

## Source correspondence

`3-main-arXiv.tex`:
* Supersolution and subsolution verification, linear operator matrix $A$, unique solvability of
  $A \vec{w} = \vec{b}$, fixed-point operator $\mathcal{M}$ (`\eqref{cM_mapping}`), and
  admissibility of `\eqref{d_sol_single_tilde}` (Section 2.2):
  `fdMatrix`, `fdMatrix_isZMatrix`, `fdMatrix_isMonotone`, `fdMatrix_isNonsingularMMatrix`,
  `superSol_interior_ineq`, `superSol_boundary_ineq`, `subSol_interior_eq`,
  `subSol_boundary_ineq`, `not_isModifiedSingleFDSolution_subSol`,
  `existsUnique_linear_fd_solution`, `fixedPointMap`, `fixedPointMap_mapsTo_orderBox`,
  `continuousOn_fixedPointMap`, `exists_nonneg_isModifiedSingleFDSolution` (stated under the sharp
  cutoff-interval condition `0 ≤ ρ` and `ρ ≤ K / G.hMax`, which ensures
  $[\rho / \lambda, K / (\lambda h^*)]$ is nonempty and covers the $\rho \ge 0$ extension).
* Coupled-system admissibility extension (Section 4, `\eqref{d_sol}`):
  `coupledFixedPointMap`, `exists_nonneg_isModifiedCoupledFDSolution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_08990

open scoped Matrix

section ActiveOperators

variable {N : ℕ}

/-- Restriction of a grid function $w : \mathrm{Node}(G) \to \mathbb{R}$ to the active nodes
$\mathcal{T}_h \cap (\Omega \cup \widetilde{\partial\Omega})$. -/
def restrictActive (G : RectGrid N) (w : G.Node → ℝ) : G.ActiveNode → ℝ :=
  fun p ↦ w p.1

lemma restrictActive_def (G : RectGrid N) (w : G.Node → ℝ) :
    restrictActive G w = fun p ↦ w p.1 := rfl

@[simp, grind =]
lemma restrictActive_apply (G : RectGrid N) (w : G.Node → ℝ) (p : G.ActiveNode) :
    restrictActive G w p = w p.1 := rfl

/-- Extension of an active-node vector to all grid nodes by setting non-active (corner) nodes
to `0`. -/
def extendActive (G : RectGrid N) (x : G.ActiveNode → ℝ) (α : G.Node) : ℝ :=
  if h : G.IsActive α then x ⟨α, h⟩ else 0

lemma extendActive_def (G : RectGrid N) (x : G.ActiveNode → ℝ) (α : G.Node) :
    extendActive G x α = if h : G.IsActive α then x ⟨α, h⟩ else 0 := rfl

/-- On an active node, `extendActive` recovers the given active-node value. -/
lemma extendActive_of_isActive (G : RectGrid N) (x : G.ActiveNode → ℝ) {α : G.Node}
    (hα : G.IsActive α) : extendActive G x α = x ⟨α, hα⟩ := by
  rw [extendActive_def, dite_eq_left hα]

/-- On a non-active node, `extendActive` evaluates to `0`. -/
lemma extendActive_of_not_isActive (G : RectGrid N) (x : G.ActiveNode → ℝ) {α : G.Node}
    (hα : ¬ G.IsActive α) : extendActive G x α = 0 := by
  rw [extendActive_def, dite_eq_right hα]

/-- Restricting the zero-extension of an active-node vector returns the original vector. -/
@[simp]
lemma restrictActive_extendActive (G : RectGrid N) (x : G.ActiveNode → ℝ) :
    restrictActive G (extendActive G x) = x := by
  funext p
  rw [restrictActive_apply, extendActive_of_isActive G x p.2]

/-- The finite-difference operator matrix $A$ indexed by `G.ActiveNode`, encoding
$-\Delta_h w_h + w_h$ on interior rows and $\nabla_h^* w_h \cdot \widehat{n}$ on smooth boundary
rows. -/
noncomputable def fdMatrix (G : RectGrid N) : Matrix G.ActiveNode G.ActiveNode ℝ :=
  Matrix.of fun p q ↦
    if h : G.IsInterior p.1 then
      (if q = p then 1 + ∑ i : Fin N, 2 / G.step i ^ 2 else 0) +
        ∑ i : Fin N,
          ((if q.1 = G.shiftPos p.1 i (h i).2 then -1 / G.step i ^ 2 else 0) +
            (if q.1 = G.shiftNeg p.1 i (h i).1 then -1 / G.step i ^ 2 else 0))
    else
      ∑ i : Fin N,
        if h0 : (p.1 i : ℕ) = 0 then
          (if q = p then 1 / G.step i else 0) +
            (if q.1 = G.shiftPos p.1 i (G.succ_lt_m_of_eq_zero h0) then -1 / G.step i else 0)
        else if h1 : (p.1 i : ℕ) + 1 = G.m i then
          (if q = p then 1 / G.step i else 0) +
            (if q.1 = G.shiftNeg p.1 i (G.pos_of_succ_eq_m h1) then -1 / G.step i else 0)
        else 0

lemma fdMatrix_def (G : RectGrid N) :
    fdMatrix G = Matrix.of fun p q ↦
      if h : G.IsInterior p.1 then
        (if q = p then 1 + ∑ i : Fin N, 2 / G.step i ^ 2 else 0) +
          ∑ i : Fin N,
            ((if q.1 = G.shiftPos p.1 i (h i).2 then -1 / G.step i ^ 2 else 0) +
              (if q.1 = G.shiftNeg p.1 i (h i).1 then -1 / G.step i ^ 2 else 0))
      else
        ∑ i : Fin N,
          if h0 : (p.1 i : ℕ) = 0 then
            (if q = p then 1 / G.step i else 0) +
              (if q.1 = G.shiftPos p.1 i (G.succ_lt_m_of_eq_zero h0) then -1 / G.step i else 0)
          else if h1 : (p.1 i : ℕ) + 1 = G.m i then
            (if q = p then 1 / G.step i else 0) +
              (if q.1 = G.shiftNeg p.1 i (G.pos_of_succ_eq_m h1) then -1 / G.step i else 0)
          else 0 := rfl

private lemma sum_ite_val_eq (G : RectGrid N) (q₀ : G.ActiveNode) (c : ℝ)
    (x : G.ActiveNode → ℝ) :
    ∑ q : G.ActiveNode, (if q.1 = q₀.1 then c else 0) * x q = c * x q₀ := by
  rw [Finset.sum_eq_single q₀]
  · simp
  · intro q _ hq
    have hval : q.1 ≠ q₀.1 := fun h ↦ hq (Subtype.ext h)
    simp [hval]
  · intro hmem
    exact absurd (Finset.mem_univ q₀) hmem

/-- Action of `fdMatrix G` on an active-node vector `x` at an interior node `p`. -/
lemma fdMatrix_mulVec_apply_of_isInterior (G : RectGrid N) (x : G.ActiveNode → ℝ)
    {p : G.ActiveNode} (hp : G.IsInterior p.1) :
    (fdMatrix G *ᵥ x) p =
      x p +
        ∑ i : Fin N,
          (2 * x p - x ⟨G.shiftPos p.1 i (hp i).2, G.isActive_shiftPos_of_isInterior hp i⟩ -
            x ⟨G.shiftNeg p.1 i (hp i).1, G.isActive_shiftNeg_of_isInterior hp i⟩) /
            G.step i ^ 2 := by
  change ∑ q : G.ActiveNode, fdMatrix G p q * x q = _
  have hrow :
      ∀ q : G.ActiveNode,
        fdMatrix G p q * x q =
          (if q = p then 1 + ∑ i : Fin N, 2 / G.step i ^ 2 else 0) * x q +
            ((∑ i : Fin N, (if q.1 = G.shiftPos p.1 i (hp i).2 then -1 / G.step i ^ 2 else 0) *
                x q) +
              (∑ i : Fin N, (if q.1 = G.shiftNeg p.1 i (hp i).1 then -1 / G.step i ^ 2 else 0) *
                x q)) := by
    intro q
    simp only [fdMatrix_def, Matrix.of_apply, hp, ↓reduceDIte, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hdiag :
      ∑ q : G.ActiveNode,
          (if q = p then 1 + ∑ i : Fin N, 2 / G.step i ^ 2 else 0) * x q =
        (1 + ∑ i : Fin N, 2 / G.step i ^ 2) * x p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq; simp [hq]
    · intro hmem; exact absurd (Finset.mem_univ p) hmem
  have hpos_sum :
      ∑ q : G.ActiveNode,
          ∑ i : Fin N,
            (if q.1 = G.shiftPos p.1 i (hp i).2 then -1 / G.step i ^ 2 else 0) * x q =
        ∑ i : Fin N,
          (-1 / G.step i ^ 2) *
            x ⟨G.shiftPos p.1 i (hp i).2, G.isActive_shiftPos_of_isInterior hp i⟩ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sum_ite_val_eq G
      ⟨G.shiftPos p.1 i (hp i).2, G.isActive_shiftPos_of_isInterior hp i⟩ (-1 / G.step i ^ 2) x
  have hneg_sum :
      ∑ q : G.ActiveNode,
          ∑ i : Fin N,
            (if q.1 = G.shiftNeg p.1 i (hp i).1 then -1 / G.step i ^ 2 else 0) * x q =
        ∑ i : Fin N,
          (-1 / G.step i ^ 2) *
            x ⟨G.shiftNeg p.1 i (hp i).1, G.isActive_shiftNeg_of_isInterior hp i⟩ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sum_ite_val_eq G
      ⟨G.shiftNeg p.1 i (hp i).1, G.isActive_shiftNeg_of_isInterior hp i⟩ (-1 / G.step i ^ 2) x
  rw [hdiag, hpos_sum, hneg_sum, add_mul, one_mul, Finset.sum_mul, add_assoc,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Action of `fdMatrix G` on an active-node vector `x` at a smooth boundary node on a lower face
`(p.1 i : ℕ) = 0`. -/
lemma fdMatrix_mulVec_apply_of_isSmoothBoundary_left (G : RectGrid N) (x : G.ActiveNode → ℝ)
    {p : G.ActiveNode} (hp : G.IsSmoothBoundary p.1) {i : Fin N} (hi : (p.1 i : ℕ) = 0) :
    (fdMatrix G *ᵥ x) p =
      (x p -
        x ⟨G.shiftPos p.1 i (G.succ_lt_m_of_eq_zero hi),
          Or.inl (G.isInterior_shiftPos_of_isSmoothBoundary_left hp hi)⟩) / G.step i := by
  change ∑ q : G.ActiveNode, fdMatrix G p q * x q = _
  have hnot : ¬ G.IsInterior p.1 := hp.not_isInterior
  have hentry :
      ∀ q : G.ActiveNode,
        fdMatrix G p q =
          (if q = p then 1 / G.step i else 0) +
            (if q.1 = G.shiftPos p.1 i (G.succ_lt_m_of_eq_zero hi) then -1 / G.step i else 0) := by
    intro q
    simp only [fdMatrix_def, Matrix.of_apply, hnot, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp only [hi, ↓reduceDIte]
    · intro j _ hji
      have hj := hp.interior_of_ne (Or.inl hi) hji
      have hj0 : (p.1 j : ℕ) ≠ 0 := by omega
      have hj1 : (p.1 j : ℕ) + 1 ≠ G.m j := by omega
      simp [hj0, hj1]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  simp_rw [hentry, add_mul, Finset.sum_add_distrib]
  have hdiag : ∑ q : G.ActiveNode, (if q = p then 1 / G.step i else 0) * x q =
      (1 / G.step i) * x p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq; simp [hq]
    · intro hmem; exact absurd (Finset.mem_univ p) hmem
  have hin := sum_ite_val_eq G
    ⟨G.shiftPos p.1 i (G.succ_lt_m_of_eq_zero hi),
      Or.inl (G.isInterior_shiftPos_of_isSmoothBoundary_left hp hi)⟩ (-1 / G.step i) x
  rw [hdiag, hin]
  ring

/-- Action of `fdMatrix G` on an active-node vector `x` at a smooth boundary node on an upper face
`(p.1 i : ℕ) + 1 = G.m i`. -/
lemma fdMatrix_mulVec_apply_of_isSmoothBoundary_right (G : RectGrid N) (x : G.ActiveNode → ℝ)
    {p : G.ActiveNode} (hp : G.IsSmoothBoundary p.1) {i : Fin N} (hi : (p.1 i : ℕ) + 1 = G.m i) :
    (fdMatrix G *ᵥ x) p =
      (x p -
        x ⟨G.shiftNeg p.1 i (G.pos_of_succ_eq_m hi),
          Or.inl (G.isInterior_shiftNeg_of_isSmoothBoundary_right hp hi)⟩) / G.step i := by
  change ∑ q : G.ActiveNode, fdMatrix G p q * x q = _
  have hnot : ¬ G.IsInterior p.1 := hp.not_isInterior
  have hne0 : (p.1 i : ℕ) ≠ 0 := fun h0 ↦ G.not_zero_and_last p.1 i ⟨h0, hi⟩
  have hentry :
      ∀ q : G.ActiveNode,
        fdMatrix G p q =
          (if q = p then 1 / G.step i else 0) +
            (if q.1 = G.shiftNeg p.1 i (G.pos_of_succ_eq_m hi) then -1 / G.step i else 0) := by
    intro q
    simp only [fdMatrix_def, Matrix.of_apply, hnot, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp only [hne0, ↓reduceDIte, hi]
    · intro j _ hji
      have hj := hp.interior_of_ne (Or.inr hi) hji
      have hj0 : (p.1 j : ℕ) ≠ 0 := by omega
      have hj1 : (p.1 j : ℕ) + 1 ≠ G.m j := by omega
      simp [hj0, hj1]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  simp_rw [hentry, add_mul, Finset.sum_add_distrib]
  have hdiag : ∑ q : G.ActiveNode, (if q = p then 1 / G.step i else 0) * x q =
      (1 / G.step i) * x p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq; simp [hq]
    · intro hmem; exact absurd (Finset.mem_univ p) hmem
  have hin := sum_ite_val_eq G
    ⟨G.shiftNeg p.1 i (G.pos_of_succ_eq_m hi),
      Or.inl (G.isInterior_shiftNeg_of_isSmoothBoundary_right hp hi)⟩ (-1 / G.step i) x
  rw [hdiag, hin]
  ring

/-- On an interior node, `fdMatrix G *ᵥ restrictActive G w` equals `-G.laplacian w + w`. -/
lemma fdMatrix_mulVec_of_isInterior (G : RectGrid N) (w : G.Node → ℝ) {p : G.ActiveNode}
    (hp : G.IsInterior p.1) :
    (fdMatrix G *ᵥ restrictActive G w) p = -G.laplacian w p.1 + w p.1 := by
  rw [fdMatrix_mulVec_apply_of_isInterior G (restrictActive G w) hp,
    G.laplacian_of_isInterior w hp, restrictActive_apply, ← Finset.sum_neg_distrib, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [restrictActive_apply]
  ring

/-- On a smooth boundary node, `fdMatrix G *ᵥ restrictActive G w` equals `G.normalDeriv w`. -/
lemma fdMatrix_mulVec_of_isSmoothBoundary (G : RectGrid N) (w : G.Node → ℝ) {p : G.ActiveNode}
    (hp : G.IsSmoothBoundary p.1) :
    (fdMatrix G *ᵥ restrictActive G w) p = G.normalDeriv w p.1 := by
  have ⟨i, hi, _⟩ := hp
  rcases hi with hi | hi
  · rw [fdMatrix_mulVec_apply_of_isSmoothBoundary_left G (restrictActive G w) hp hi,
      G.normalDeriv_eq_sub_div_step_left w hp hi]
    rfl
  · rw [fdMatrix_mulVec_apply_of_isSmoothBoundary_right G (restrictActive G w) hp hi,
      G.normalDeriv_eq_sub_div_step_right w hp hi]
    rfl

end ActiveOperators

section MatrixProperties

variable {N : ℕ}

/-- The finite-difference operator matrix `fdMatrix G` is a Z-matrix (every off-diagonal entry is
nonpositive). -/
theorem fdMatrix_isZMatrix (G : RectGrid N) : (fdMatrix G).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro p q hpq
  have hqp : q ≠ p := hpq.symm
  rw [fdMatrix_def, Matrix.of_apply]
  by_cases hp : G.IsInterior p.1
  · rw [dite_eq_left hp, ite_eq_right hqp, zero_add]
    refine Finset.sum_nonpos fun i _ ↦ add_nonpos ?_ ?_
    · split_ifs
      · have hs : 0 < G.step i ^ 2 := sq_pos_of_pos (G.step_pos i)
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le
      · exact le_rfl
    · split_ifs
      · have hs : 0 < G.step i ^ 2 := sq_pos_of_pos (G.step_pos i)
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le
      · exact le_rfl
  · rw [dite_eq_right hp]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases h0 : (p.1 i : ℕ) = 0
    · rw [dite_eq_left h0, ite_eq_right hqp, zero_add]
      split_ifs
      · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (G.step_pos i).le
      · exact le_rfl
    · rw [dite_eq_right h0]
      by_cases h1 : (p.1 i : ℕ) + 1 = G.m i
      · rw [dite_eq_left h1, ite_eq_right hqp, zero_add]
        split_ifs
        · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (G.step_pos i).le
        · exact le_rfl
      · rw [dite_eq_right h1]

private lemma nonneg_of_isMin_of_isInterior (G : RectGrid N) {x : G.ActiveNode → ℝ}
    {p : G.ActiveNode} (hp : G.IsInterior p.1) (hmin : ∀ q, x p ≤ x q)
    (hAx : 0 ≤ (fdMatrix G *ᵥ x) p) : 0 ≤ x p := by
  rw [fdMatrix_mulVec_apply_of_isInterior G x hp] at hAx
  have hsum :
      ∑ i : Fin N,
        (2 * x p - x ⟨G.shiftPos p.1 i (hp i).2, G.isActive_shiftPos_of_isInterior hp i⟩ -
          x ⟨G.shiftNeg p.1 i (hp i).1, G.isActive_shiftNeg_of_isInterior hp i⟩) /
          G.step i ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hpos : x p ≤ x ⟨G.shiftPos p.1 i (hp i).2, G.isActive_shiftPos_of_isInterior hp i⟩ :=
      hmin _
    have hneg : x p ≤ x ⟨G.shiftNeg p.1 i (hp i).1, G.isActive_shiftNeg_of_isInterior hp i⟩ :=
      hmin _
    have hden : 0 < G.step i ^ 2 := sq_pos_of_pos (G.step_pos i)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  linarith

/-- Direct discrete minimum principle (inverse monotonicity) for `fdMatrix G`: if
$0 \le A x$, then $0 \le x$. -/
theorem fdMatrix_nonneg_of_mulVec_nonneg (G : RectGrid N) {x : G.ActiveNode → ℝ}
    (hx : 0 ≤ fdMatrix G *ᵥ x) : 0 ≤ x := by
  let _ : Nonempty G.ActiveNode := G.nonempty_activeNode
  obtain ⟨p₀, _, hmin⟩ := Finset.univ.exists_min_image x Finset.univ_nonempty
  have hmin' : ∀ q : G.ActiveNode, x p₀ ≤ x q := fun q ↦ hmin q (Finset.mem_univ q)
  have hp₀_nonneg : 0 ≤ x p₀ := by
    rcases p₀.2 with hint | hsb
    · exact nonneg_of_isMin_of_isInterior G hint hmin' (hx p₀)
    · have ⟨i, hi, _⟩ := hsb
      rcases hi with hi | hi
      · let q₀ : G.ActiveNode :=
          ⟨G.shiftPos p₀.1 i (G.succ_lt_m_of_eq_zero hi),
            Or.inl (G.isInterior_shiftPos_of_isSmoothBoundary_left hsb hi)⟩
        have hbd : 0 ≤ (x p₀ - x q₀) / G.step i := by
          simpa [q₀, fdMatrix_mulVec_apply_of_isSmoothBoundary_left G x hsb hi] using hx p₀
        have hle : x q₀ ≤ x p₀ := by
          have hsub : 0 ≤ x p₀ - x q₀ := (div_nonneg_iff.mp hbd).elim And.left fun h ↦
            absurd h.2 (not_le.mpr (G.step_pos i))
          linarith
        have hq₀_min : ∀ q : G.ActiveNode, x q₀ ≤ x q := fun q ↦ hle.trans (hmin' q)
        have hq₀_nonneg : 0 ≤ x q₀ :=
          nonneg_of_isMin_of_isInterior G
            (G.isInterior_shiftPos_of_isSmoothBoundary_left hsb hi) hq₀_min (hx q₀)
        linarith
      · let q₀ : G.ActiveNode :=
          ⟨G.shiftNeg p₀.1 i (G.pos_of_succ_eq_m hi),
            Or.inl (G.isInterior_shiftNeg_of_isSmoothBoundary_right hsb hi)⟩
        have hbd : 0 ≤ (x p₀ - x q₀) / G.step i := by
          simpa [q₀, fdMatrix_mulVec_apply_of_isSmoothBoundary_right G x hsb hi] using hx p₀
        have hle : x q₀ ≤ x p₀ := by
          have hsub : 0 ≤ x p₀ - x q₀ := (div_nonneg_iff.mp hbd).elim And.left fun h ↦
            absurd h.2 (not_le.mpr (G.step_pos i))
          linarith
        have hq₀_min : ∀ q : G.ActiveNode, x q₀ ≤ x q := fun q ↦ hle.trans (hmin' q)
        have hq₀_nonneg : 0 ≤ x q₀ :=
          nonneg_of_isMin_of_isInterior G
            (G.isInterior_shiftNeg_of_isSmoothBoundary_right hsb hi) hq₀_min (hx q₀)
        linarith
  intro p
  exact hp₀_nonneg.trans (hmin' p)

/-- Matrix-vector multiplication by `fdMatrix G` is injective. -/
theorem fdMatrix_mulVec_injective (G : RectGrid N) : Function.Injective (fdMatrix G).mulVec := by
  intro x y hxy
  have h1 : 0 ≤ fdMatrix G *ᵥ (x - y) := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have h2 : 0 ≤ fdMatrix G *ᵥ (y - x) := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hxy_ge := fdMatrix_nonneg_of_mulVec_nonneg G h1
  have hyx_ge := fdMatrix_nonneg_of_mulVec_nonneg G h2
  funext p
  have hp1 : 0 ≤ x p - y p := hxy_ge p
  have hp2 : 0 ≤ y p - x p := hyx_ge p
  linarith

/-- The finite-difference operator matrix `fdMatrix G` is invertible (`IsUnit`). -/
theorem fdMatrix_isUnit (G : RectGrid N) : IsUnit (fdMatrix G) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (fdMatrix_mulVec_injective G (by simpa using hAv))

/-- The finite-difference operator matrix `fdMatrix G` is monotone (invertible with entrywise
nonnegative inverse). -/
theorem fdMatrix_isMonotone (G : RectGrid N) : (fdMatrix G).IsMonotone :=
  Matrix.isMonotone_iff_forall_mulVec_nonneg.mpr
    ⟨fdMatrix_isUnit G, fun _ hx ↦ fdMatrix_nonneg_of_mulVec_nonneg G hx⟩

/-- The finite-difference operator matrix `fdMatrix G` is a nonsingular M-matrix. -/
theorem fdMatrix_isNonsingularMMatrix (G : RectGrid N) : (fdMatrix G).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isMonotone.mpr
    ⟨fdMatrix_isZMatrix G, fdMatrix_isMonotone G⟩

end MatrixProperties

section SuperSubInequalities

variable {N : ℕ}

/-- On strict interior nodes $\mathring{\mathcal{T}}_h$, the supersolution satisfies
$-\Delta_h \overline{u}_h + \overline{u}_h = M_K$. -/
lemma superSol_strictInterior_eq (G : RectGrid N) [NeZero N] (K : ℝ) {α : G.Node}
    (hα : G.IsStrictInterior α) :
    -G.laplacian (superSol G K) α + superSol G K α = superBoundM G K := by
  have hint : G.IsInterior α := hα.isInterior
  rw [G.laplacian_of_isInterior _ hint, superSol_of_isInterior G K hint]
  have hsum :
      ∑ i : Fin N,
        (superSol G K (G.shiftPos α i (hint i).2) - 2 * superBoundM G K +
          superSol G K (G.shiftNeg α i (hint i).1)) / G.step i ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [superSol_of_isInterior G K (G.isInterior_shiftPos_of_isStrictInterior hα i),
      superSol_of_isInterior G K (G.isInterior_shiftNeg_of_isStrictInterior hα i)]
    ring
  rw [hsum]
  ring

/-- At every interior node, the discrete supersolution $\overline{u}_h$ satisfies
$0 \le -\Delta_h \overline{u}_h + \overline{u}_h$. -/
theorem superSol_interior_ineq (G : RectGrid N) [NeZero N] {K : ℝ} (hK : 0 < K) {α : G.Node}
    (hα : G.IsInterior α) :
    0 ≤ -G.laplacian (superSol G K) α + superSol G K α := by
  rw [G.laplacian_of_isInterior _ hα, superSol_of_isInterior G K hα]
  have hbound : ∀ β : G.Node, superSol G K β ≤ superBoundM G K + K := by
    intro β
    rw [superSol_def]
    split_ifs <;> linarith
  have hterm :
      ∀ i : Fin N,
        (superSol G K (G.shiftPos α i (hα i).2) - 2 * superBoundM G K +
          superSol G K (G.shiftNeg α i (hα i).1)) / G.step i ^ 2 ≤
          2 * (K / G.hMin ^ 2) := by
    intro i
    have hnum :
        superSol G K (G.shiftPos α i (hα i).2) - 2 * superBoundM G K +
          superSol G K (G.shiftNeg α i (hα i).1) ≤ 2 * K := by
      linarith [hbound (G.shiftPos α i (hα i).2), hbound (G.shiftNeg α i (hα i).1)]
    have hstep_sq : 0 < G.step i ^ 2 := sq_pos_of_pos (G.step_pos i)
    have hhmin_sq : 0 < G.hMin ^ 2 := sq_pos_of_pos G.hMin_pos
    have hsq_le : G.hMin ^ 2 ≤ G.step i ^ 2 :=
      pow_le_pow_left₀ G.hMin_pos.le (G.hMin_le_step i) 2
    have h1 :
        (superSol G K (G.shiftPos α i (hα i).2) - 2 * superBoundM G K +
          superSol G K (G.shiftNeg α i (hα i).1)) / G.step i ^ 2 ≤ 2 * K / G.step i ^ 2 :=
      div_le_div_of_nonneg_right hnum hstep_sq.le
    have h2 : 2 * K / G.step i ^ 2 ≤ 2 * K / G.hMin ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hhmin_sq hsq_le
    linarith [show 2 * K / G.hMin ^ 2 = 2 * (K / G.hMin ^ 2) by ring]
  have hsum :
      ∑ i : Fin N,
        (superSol G K (G.shiftPos α i (hα i).2) - 2 * superBoundM G K +
          superSol G K (G.shiftNeg α i (hα i).1)) / G.step i ^ 2 ≤
        superBoundM G K := by
    calc
      ∑ i : Fin N,
          (superSol G K (G.shiftPos α i (hα i).2) - 2 * superBoundM G K +
            superSol G K (G.shiftNeg α i (hα i).1)) / G.step i ^ 2
        ≤ ∑ _i : Fin N, (2 * (K / G.hMin ^ 2)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (N : ℝ) * (2 * (K / G.hMin ^ 2)) := by simp
      _ = superBoundM G K := by rw [superBoundM_def]; ring
  linarith

/-- At every smooth boundary node, the discrete outward normal derivative of the supersolution
$\overline{u}_h$ is bounded below by $K / h^*$. -/
theorem superSol_normalDeriv_ge (G : RectGrid N) [NeZero N] {K : ℝ} (hK : 0 < K) {α : G.Node}
    (hα : G.IsSmoothBoundary α) :
    K / G.hMax ≤ G.normalDeriv (superSol G K) α := by
  have ⟨i, hi, _⟩ := hα
  rcases hi with hi | hi
  · rw [G.normalDeriv_eq_sub_div_step_left _ hα hi,
      superSol_of_isBoundary G K hα.isBoundary,
      superSol_of_isInterior G K (G.isInterior_shiftPos_of_isSmoothBoundary_left hα hi),
      add_sub_cancel_left]
    exact div_le_div_of_nonneg_left hK.le (G.step_pos i) (G.step_le_hMax i)
  · rw [G.normalDeriv_eq_sub_div_step_right _ hα hi,
      superSol_of_isBoundary G K hα.isBoundary,
      superSol_of_isInterior G K (G.isInterior_shiftNeg_of_isSmoothBoundary_right hα hi),
      add_sub_cancel_left]
    exact div_le_div_of_nonneg_left hK.le (G.step_pos i) (G.step_le_hMax i)

/-- For any real input `s`, the clamped boundary flux $\lambda \widetilde{f}(s)$ is bounded above
by the outward normal derivative of the supersolution $\overline{u}_h$ at every smooth boundary
node. -/
theorem mul_cutoffFun_le_superSol_normalDeriv (G : RectGrid N) [NeZero N] {lam ρ K : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hρK : ρ ≤ K / G.hMax) (f : ℝ → ℝ) (s : ℝ) {α : G.Node}
    (hα : G.IsSmoothBoundary α) :
    lam * cutoffFun lam G.hMax ρ K f s ≤ G.normalDeriv (superSol G K) α :=
  (mul_cutoffFun_mem_Icc hlam G.hMax_pos hρK f s).2.trans (superSol_normalDeriv_ge G hK hα)

/-- Supersolution boundary inequality: at every smooth boundary node,
$0 \le \nabla_h^* \overline{u}_h \cdot \widehat{n} - \lambda \widetilde{f}(\overline{u}_h)$. -/
theorem superSol_boundary_ineq (G : RectGrid N) [NeZero N] {lam ρ K : ℝ} (hlam : 0 < lam)
    (hK : 0 < K) (hρK : ρ ≤ K / G.hMax) (f : ℝ → ℝ) {α : G.Node} (hα : G.IsSmoothBoundary α) :
    0 ≤ G.normalDeriv (superSol G K) α -
      lam * cutoffFun lam G.hMax ρ K f (superSol G K α) :=
  sub_nonneg.mpr (mul_cutoffFun_le_superSol_normalDeriv G hlam hK hρK f (superSol G K α) hα)

/-- At every grid node, the discrete subsolution $\underline{u}_h \equiv 0$ satisfies
$-\Delta_h \underline{u}_h + \underline{u}_h = 0$. -/
lemma subSol_interior_eq (G : RectGrid N) (α : G.Node) :
    -G.laplacian (subSol G) α + subSol G α = 0 := by
  simp [subSol_def]

/-- At every grid node, the discrete outward normal derivative of the subsolution
$\underline{u}_h \equiv 0$ vanishes. -/
lemma subSol_normalDeriv_eq (G : RectGrid N) (α : G.Node) :
    G.normalDeriv (subSol G) α = 0 := by
  simp [subSol_def]

/-- Subsolution boundary inequality: at every grid node,
$\nabla_h^* \underline{u}_h \cdot \widehat{n} - \lambda \widetilde{f}(\underline{u}_h) \le -\rho$.
-/
theorem subSol_boundary_ineq (G : RectGrid N) [NeZero N] {lam ρ K : ℝ} (hlam : 0 < lam)
    (hρK : ρ ≤ K / G.hMax) (f : ℝ → ℝ) (α : G.Node) :
    G.normalDeriv (subSol G) α - lam * cutoffFun lam G.hMax ρ K f (subSol G α) ≤ -ρ := by
  rw [subSol_normalDeriv_eq]
  have hlo := (mul_cutoffFun_mem_Icc hlam G.hMax_pos hρK f (subSol G α)).1
  linarith

/-- When $\rho > 0$, the zero subsolution $\underline{u}_h \equiv 0$ is not a solution of the
modified single-equation problem. -/
theorem not_isModifiedSingleFDSolution_subSol (G : RectGrid N) [NeZero N] {lam ρ K : ℝ}
    (hlam : 0 < lam) (hρ : 0 < ρ) (hρK : ρ ≤ K / G.hMax) (f : ℝ → ℝ) :
    ¬ IsModifiedSingleFDSolution G lam ρ K f (subSol G) := by
  intro hsol
  obtain ⟨α, hα⟩ := G.exists_isSmoothBoundary
  have heq := hsol.2 α hα
  have hle := subSol_boundary_ineq G hlam hρK f α
  linarith

end SuperSubInequalities

section SingleAdmissibility

variable {N : ℕ}

/-- Right-hand side vector $\vec{b}(v_h)$ on `G.ActiveNode` for the linearized fixed-point problem:
`0` on interior nodes and $\lambda \widetilde{f}(v_h)$ on smooth boundary nodes. -/
noncomputable def rhsVec (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ)
    (v : G.Node → ℝ) (p : G.ActiveNode) : ℝ :=
  if G.IsInterior p.1 then 0 else lam * cutoffFun lam G.hMax ρ K f (v p.1)

lemma rhsVec_def (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ) (v : G.Node → ℝ)
    (p : G.ActiveNode) :
    rhsVec G lam ρ K f v p =
      if G.IsInterior p.1 then 0 else lam * cutoffFun lam G.hMax ρ K f (v p.1) := rfl

/-- On an interior node, `rhsVec` vanishes. -/
lemma rhsVec_of_isInterior (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ)
    (v : G.Node → ℝ) {p : G.ActiveNode} (hp : G.IsInterior p.1) :
    rhsVec G lam ρ K f v p = 0 := by
  rw [rhsVec_def, ite_eq_left hp]

/-- On a smooth boundary node, `rhsVec` evaluates to $\lambda \widetilde{f}(v_h)$. -/
lemma rhsVec_of_isSmoothBoundary (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ)
    (v : G.Node → ℝ) {p : G.ActiveNode} (hp : G.IsSmoothBoundary p.1) :
    rhsVec G lam ρ K f v p = lam * cutoffFun lam G.hMax ρ K f (v p.1) := by
  rw [rhsVec_def, ite_eq_right hp.not_isInterior]

/-- For any active-node right-hand side vector `b : G.ActiveNode → ℝ`, there exists a unique grid
function `w : G.Node → ℝ` vanishing at inactive nodes and satisfying
`fdMatrix G *ᵥ restrictActive G w = b`. -/
theorem existsUnique_linear_fd_solution (G : RectGrid N) (b : G.ActiveNode → ℝ) :
    ∃! w : G.Node → ℝ,
      (∀ α, ¬ G.IsActive α → w α = 0) ∧ fdMatrix G *ᵥ restrictActive G w = b := by
  have hdet : IsUnit (fdMatrix G).det :=
    (Matrix.isUnit_iff_isUnit_det (fdMatrix G)).mp (fdMatrix_isUnit G)
  have hex_eq :
      fdMatrix G *ᵥ restrictActive G (extendActive G ((fdMatrix G)⁻¹ *ᵥ b)) = b := by
    rw [restrictActive_extendActive, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (fdMatrix G) hdet, Matrix.one_mulVec]
  refine ⟨extendActive G ((fdMatrix G)⁻¹ *ᵥ b),
    ⟨fun α hα ↦ extendActive_of_not_isActive G _ hα, hex_eq⟩, ?_⟩
  rintro w ⟨hw_inact, hw_eq⟩
  have hact :
      restrictActive G w = restrictActive G (extendActive G ((fdMatrix G)⁻¹ *ᵥ b)) :=
    fdMatrix_mulVec_injective G (hw_eq.trans hex_eq.symm)
  funext α
  by_cases hα : G.IsActive α
  · exact congrFun hact ⟨α, hα⟩
  · rw [hw_inact α hα, extendActive_of_not_isActive G _ hα]

/-- Fixed-point operator $\mathcal{M} : (\mathrm{Node}(G) \to \mathbb{R}) \to
(\mathrm{Node}(G) \to \mathbb{R})$ mapping $v_h$ to the zero-extended unique active-node solution
$A^{-1} \vec{b}(v_h)$. -/
noncomputable def fixedPointMap (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ)
    (v : G.Node → ℝ) : G.Node → ℝ :=
  extendActive G ((fdMatrix G)⁻¹ *ᵥ rhsVec G lam ρ K f v)

lemma fixedPointMap_def (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ) (v : G.Node → ℝ) :
    fixedPointMap G lam ρ K f v = extendActive G ((fdMatrix G)⁻¹ *ᵥ rhsVec G lam ρ K f v) := rfl

/-- Applying `fdMatrix G` to the active restriction of `fixedPointMap G lam ρ K f v` recovers
`rhsVec G lam ρ K f v`. -/
lemma fdMatrix_mulVec_fixedPointMap (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ)
    (v : G.Node → ℝ) :
    fdMatrix G *ᵥ restrictActive G (fixedPointMap G lam ρ K f v) = rhsVec G lam ρ K f v := by
  have hdet : IsUnit (fdMatrix G).det :=
    (Matrix.isUnit_iff_isUnit_det (fdMatrix G)).mp (fdMatrix_isUnit G)
  rw [fixedPointMap_def, restrictActive_extendActive, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (fdMatrix G) hdet, Matrix.one_mulVec]

/-- For every interior node $\alpha$, $w_h = \mathcal{M} v_h$ satisfies
$-\Delta_h w_h(\alpha) + w_h(\alpha) = 0$. -/
lemma fixedPointMap_interior_eq (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ)
    (v : G.Node → ℝ) {α : G.Node} (hα : G.IsInterior α) :
    -G.laplacian (fixedPointMap G lam ρ K f v) α + fixedPointMap G lam ρ K f v α = 0 := by
  let p : G.ActiveNode := ⟨α, Or.inl hα⟩
  have h1 := fdMatrix_mulVec_of_isInterior G (fixedPointMap G lam ρ K f v) (p := p) hα
  have h2 := congrFun (fdMatrix_mulVec_fixedPointMap G lam ρ K f v) p
  rw [rhsVec_of_isInterior G lam ρ K f v (p := p) hα] at h2
  exact h1.symm.trans h2

/-- For every smooth boundary node $\alpha$, $w_h = \mathcal{M} v_h$ satisfies
$\nabla_h^* w_h(\alpha) \cdot \widehat{n} = \lambda \widetilde{f}(v_h(\alpha))$. -/
lemma fixedPointMap_boundary_eq (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f : ℝ → ℝ)
    (v : G.Node → ℝ) {α : G.Node} (hα : G.IsSmoothBoundary α) :
    G.normalDeriv (fixedPointMap G lam ρ K f v) α =
      lam * cutoffFun lam G.hMax ρ K f (v α) := by
  let p : G.ActiveNode := ⟨α, Or.inr hα⟩
  have h1 := fdMatrix_mulVec_of_isSmoothBoundary G (fixedPointMap G lam ρ K f v) (p := p) hα
  have h2 := congrFun (fdMatrix_mulVec_fixedPointMap G lam ρ K f v) p
  rw [rhsVec_of_isSmoothBoundary G lam ρ K f v (p := p) hα] at h2
  exact h1.symm.trans h2

/-- A grid function solves the modified single-equation discrete problem if and only if its active
restriction satisfies the matrix equation `restrictActive G u = (fdMatrix G)⁻¹ *ᵥ rhsVec ...`. -/
lemma isModifiedSingleFDSolution_iff_restrictActive_eq (G : RectGrid N) [NeZero N]
    (lam ρ K : ℝ) (f : ℝ → ℝ) (u : G.Node → ℝ) :
    IsModifiedSingleFDSolution G lam ρ K f u ↔
      restrictActive G u = (fdMatrix G)⁻¹ *ᵥ rhsVec G lam ρ K f u := by
  have hdet : IsUnit (fdMatrix G).det :=
    (Matrix.isUnit_iff_isUnit_det (fdMatrix G)).mp (fdMatrix_isUnit G)
  constructor
  · intro hsol
    have hAx : fdMatrix G *ᵥ restrictActive G u = rhsVec G lam ρ K f u := by
      funext p
      rcases p.2 with hint | hsb
      · rw [fdMatrix_mulVec_of_isInterior G u hint, rhsVec_of_isInterior G lam ρ K f u hint]
        exact hsol.1 p.1 hint
      · rw [fdMatrix_mulVec_of_isSmoothBoundary G u hsb,
          rhsVec_of_isSmoothBoundary G lam ρ K f u hsb]
        exact sub_eq_zero.mp (hsol.2 p.1 hsb)
    calc
      restrictActive G u
        = ((fdMatrix G)⁻¹ * fdMatrix G) *ᵥ restrictActive G u := by
            rw [Matrix.nonsing_inv_mul (fdMatrix G) hdet, Matrix.one_mulVec]
      _ = (fdMatrix G)⁻¹ *ᵥ (fdMatrix G *ᵥ restrictActive G u) := by
            rw [Matrix.mulVec_mulVec]
      _ = (fdMatrix G)⁻¹ *ᵥ rhsVec G lam ρ K f u := by rw [hAx]
  · intro heq
    have hAx : fdMatrix G *ᵥ restrictActive G u = rhsVec G lam ρ K f u := by
      rw [heq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (fdMatrix G) hdet, Matrix.one_mulVec]
    refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
    · let p : G.ActiveNode := ⟨α, Or.inl hα⟩
      have h1 := fdMatrix_mulVec_of_isInterior G u (p := p) hα
      have h2 := congrFun hAx p
      rw [rhsVec_of_isInterior G lam ρ K f u (p := p) hα] at h2
      exact h1.symm.trans h2
    · let p : G.ActiveNode := ⟨α, Or.inr hα⟩
      have h1 := fdMatrix_mulVec_of_isSmoothBoundary G u (p := p) hα
      have h2 := congrFun hAx p
      rw [rhsVec_of_isSmoothBoundary G lam ρ K f u (p := p) hα] at h2
      exact sub_eq_zero.mpr (h1.symm.trans h2)

/-- Every fixed point of `fixedPointMap G lam ρ K f` solves the modified single-equation discrete
problem. -/
theorem isModifiedSingleFDSolution_of_isFixedPt (G : RectGrid N) [NeZero N] (lam ρ K : ℝ)
    (f : ℝ → ℝ) {u : G.Node → ℝ} (hfix : Function.IsFixedPt (fixedPointMap G lam ρ K f) u) :
    IsModifiedSingleFDSolution G lam ρ K f u := by
  rw [isModifiedSingleFDSolution_iff_restrictActive_eq]
  have hEq : fixedPointMap G lam ρ K f u = u := hfix
  calc
    restrictActive G u = restrictActive G (fixedPointMap G lam ρ K f u) := by rw [hEq]
    _ = (fdMatrix G)⁻¹ *ᵥ rhsVec G lam ρ K f u := by
        rw [fixedPointMap_def, restrictActive_extendActive]

/-- For every grid function `v`, its image `fixedPointMap G lam ρ K f v` lies in the order box
`orderBox G K`. -/
theorem fixedPointMap_mem_orderBox (G : RectGrid N) [NeZero N] {lam ρ K : ℝ} (hlam : 0 < lam)
    (hK : 0 < K) (hρ : 0 ≤ ρ) (hρK : ρ ≤ K / G.hMax) (f : ℝ → ℝ) (v : G.Node → ℝ) :
    fixedPointMap G lam ρ K f v ∈ orderBox G K := by
  let w : G.Node → ℝ := fixedPointMap G lam ρ K f v
  have hmono : (fdMatrix G).IsMonotone := fdMatrix_isMonotone G
  have hlo_A :
      fdMatrix G *ᵥ restrictActive G (subSol G) ≤ fdMatrix G *ᵥ restrictActive G w := by
    intro p
    rw [fdMatrix_mulVec_fixedPointMap]
    rcases p.2 with hint | hsb
    · rw [fdMatrix_mulVec_of_isInterior G (subSol G) hint, subSol_interior_eq,
        rhsVec_of_isInterior G lam ρ K f v hint]
    · rw [fdMatrix_mulVec_of_isSmoothBoundary G (subSol G) hsb, subSol_normalDeriv_eq,
        rhsVec_of_isSmoothBoundary G lam ρ K f v hsb]
      exact hρ.trans (mul_cutoffFun_mem_Icc hlam G.hMax_pos hρK f (v p.1)).1
  have hhi_A :
      fdMatrix G *ᵥ restrictActive G w ≤ fdMatrix G *ᵥ restrictActive G (superSol G K) := by
    intro p
    rw [fdMatrix_mulVec_fixedPointMap]
    rcases p.2 with hint | hsb
    · rw [fdMatrix_mulVec_of_isInterior G (superSol G K) hint,
        rhsVec_of_isInterior G lam ρ K f v hint]
      exact superSol_interior_ineq G hK hint
    · rw [fdMatrix_mulVec_of_isSmoothBoundary G (superSol G K) hsb,
        rhsVec_of_isSmoothBoundary G lam ρ K f v hsb]
      exact mul_cutoffFun_le_superSol_normalDeriv G hlam hK hρK f (v p.1) hsb
  have hlo_act : restrictActive G (subSol G) ≤ restrictActive G w := hmono.le_of_mulVec_le hlo_A
  have hhi_act : restrictActive G w ≤ restrictActive G (superSol G K) :=
    hmono.le_of_mulVec_le hhi_A
  intro α
  by_cases hα : G.IsActive α
  · exact ⟨hlo_act ⟨α, hα⟩, hhi_act ⟨α, hα⟩⟩
  · have hw0 : fixedPointMap G lam ρ K f v α = 0 := extendActive_of_not_isActive G _ hα
    rw [hw0]
    exact ⟨le_rfl, (superSol_pos G hK α).le⟩

/-- The fixed-point operator `fixedPointMap G lam ρ K f` maps the order box `orderBox G K` into
itself. -/
theorem fixedPointMap_mapsTo_orderBox (G : RectGrid N) [NeZero N] {lam ρ K : ℝ} (hlam : 0 < lam)
    (hK : 0 < K) (hρ : 0 ≤ ρ) (hρK : ρ ≤ K / G.hMax) (f : ℝ → ℝ) :
    Set.MapsTo (fixedPointMap G lam ρ K f) (orderBox G K) (orderBox G K) :=
  fun v _ ↦ fixedPointMap_mem_orderBox G hlam hK hρ hρK f v

/-- Whenever `f` is continuous on $[0, \infty)$, the fixed-point operator `fixedPointMap` is
continuous on the order box `orderBox G K`. -/
theorem continuousOn_fixedPointMap (G : RectGrid N) [NeZero N] {lam ρ K : ℝ} (hlam : 0 < lam)
    (hρK : ρ ≤ K / G.hMax) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fixedPointMap G lam ρ K f) (orderBox G K) := by
  have hcut : ContinuousOn (cutoffFun lam G.hMax ρ K f) (Set.Ici 0) :=
    continuousOn_cutoffFun hlam hρK hf
  rw [continuousOn_pi]
  intro α
  by_cases hα : G.IsActive α
  · have heq :
        (fun v : G.Node → ℝ ↦ fixedPointMap G lam ρ K f v α) =
          fun v ↦ ∑ q : G.ActiveNode, (fdMatrix G)⁻¹ ⟨α, hα⟩ q * rhsVec G lam ρ K f v q := by
      funext v
      rw [fixedPointMap_def, extendActive_of_isActive G _ hα]
      rfl
    rw [heq]
    refine continuousOn_finsetSum Finset.univ fun q _ ↦ ?_
    refine continuousOn_const.mul ?_
    by_cases hq : G.IsInterior q.1
    · have hzero : (fun v : G.Node → ℝ ↦ rhsVec G lam ρ K f v q) = fun _ ↦ 0 := by
        funext v; exact rhsVec_of_isInterior G lam ρ K f v hq
      rw [hzero]
      exact continuousOn_const
    · have hbd :
          (fun v : G.Node → ℝ ↦ rhsVec G lam ρ K f v q) =
            fun v ↦ lam * cutoffFun lam G.hMax ρ K f (v q.1) := by
        funext v; rw [rhsVec_def, ite_eq_right hq]
      rw [hbd]
      have hmaps : Set.MapsTo (fun v : G.Node → ℝ ↦ v q.1) (orderBox G K) (Set.Ici 0) :=
        fun v hv ↦ (hv q.1).1
      exact continuousOn_const.mul (hcut.comp (continuous_apply q.1).continuousOn hmaps)
  · have hzero : (fun v : G.Node → ℝ ↦ fixedPointMap G lam ρ K f v α) = fun _ ↦ 0 := by
      funext v; exact extendActive_of_not_isActive G _ hα
    rw [hzero]
    exact continuousOn_const

/-- **Admissibility of the modified single-equation discrete problem**: for $\lambda > 0$,
$K > 0$, $0 \le \rho \le K / h^*$, and $f$ continuous on $[0, \infty)$, there exists a nonnegative
grid function $\widetilde{u}_h \in \overline{\underline{S}}(\mathcal{T}_h)$ solving the modified
discrete boundary value problem. -/
theorem exists_nonneg_isModifiedSingleFDSolution (G : RectGrid N) [NeZero N] {lam ρ K : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hρ : 0 ≤ ρ) (hρK : ρ ≤ K / G.hMax) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) :
    ∃ u : G.Node → ℝ,
      (∀ α, 0 ≤ u α) ∧ u ∈ orderBox G K ∧ IsModifiedSingleFDSolution G lam ρ K f u := by
  have hcomp : IsCompact (orderBox G K) := isCompact_orderBox G K
  have hconv : Convex ℝ (orderBox G K) := convex_orderBox G K
  have hne : (orderBox G K).Nonempty := orderBox_nonempty G hK
  have hcont : ContinuousOn (fixedPointMap G lam ρ K f) (orderBox G K) :=
    continuousOn_fixedPointMap G hlam hρK hf
  have hmaps : Set.MapsTo (fixedPointMap G lam ρ K f) (orderBox G K) (orderBox G K) :=
    fixedPointMap_mapsTo_orderBox G hlam hK hρ hρK f
  have himg : IsCompact (closure (fixedPointMap G lam ρ K f '' orderBox G K)) :=
    hcomp.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_subset_iff.mpr hmaps) hcomp.isClosed)
  obtain ⟨u, hu_mem, hfix⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn hcomp.isClosed hconv hne hcont hmaps himg
  exact ⟨u, fun α ↦ (hu_mem α).1, hu_mem, isModifiedSingleFDSolution_of_isFixedPt G lam ρ K f hfix⟩

end SingleAdmissibility

section CoupledAdmissibility

variable {N : ℕ}

/-- Cross-coupled fixed-point operator on `(G.Node → ℝ) × (G.Node → ℝ)` for the modified coupled
discrete boundary value system. -/
noncomputable def coupledFixedPointMap (G : RectGrid N) [NeZero N] (lam ρ K : ℝ)
    (f g : ℝ → ℝ) (v : (G.Node → ℝ) × (G.Node → ℝ)) : (G.Node → ℝ) × (G.Node → ℝ) :=
  (fixedPointMap G lam ρ K f v.2, fixedPointMap G lam ρ K g v.1)

lemma coupledFixedPointMap_def (G : RectGrid N) [NeZero N] (lam ρ K : ℝ) (f g : ℝ → ℝ)
    (v : (G.Node → ℝ) × (G.Node → ℝ)) :
    coupledFixedPointMap G lam ρ K f g v =
      (fixedPointMap G lam ρ K f v.2, fixedPointMap G lam ρ K g v.1) := rfl

/-- Every fixed point of `coupledFixedPointMap G lam ρ K f g` solves the modified coupled discrete
system. -/
theorem isModifiedCoupledFDSolution_of_isFixedPt (G : RectGrid N) [NeZero N] (lam ρ K : ℝ)
    (f g : ℝ → ℝ) {u : (G.Node → ℝ) × (G.Node → ℝ)}
    (hfix : Function.IsFixedPt (coupledFixedPointMap G lam ρ K f g) u) :
    IsModifiedCoupledFDSolution G lam ρ K f g u.1 u.2 := by
  have h1 : fixedPointMap G lam ρ K f u.2 = u.1 := congrArg Prod.fst hfix
  have h2 : fixedPointMap G lam ρ K g u.1 = u.2 := congrArg Prod.snd hfix
  refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · rw [← h1]; exact fixedPointMap_interior_eq G lam ρ K f u.2 hα
  · rw [← h2]; exact fixedPointMap_interior_eq G lam ρ K g u.1 hα
  · rw [← h1]; exact sub_eq_zero.mpr (fixedPointMap_boundary_eq G lam ρ K f u.2 hα)
  · rw [← h2]; exact sub_eq_zero.mpr (fixedPointMap_boundary_eq G lam ρ K g u.1 hα)

/-- The coupled fixed-point operator maps the product order box
`orderBox G K ×ˢ orderBox G K` into itself. -/
theorem coupledFixedPointMap_mapsTo_orderBox (G : RectGrid N) [NeZero N] {lam ρ K : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hρ : 0 ≤ ρ) (hρK : ρ ≤ K / G.hMax) (f g : ℝ → ℝ) :
    Set.MapsTo (coupledFixedPointMap G lam ρ K f g) (orderBox G K ×ˢ orderBox G K)
      (orderBox G K ×ˢ orderBox G K) :=
  fun v _ ↦
    ⟨fixedPointMap_mem_orderBox G hlam hK hρ hρK f v.2,
      fixedPointMap_mem_orderBox G hlam hK hρ hρK g v.1⟩

/-- Whenever `f` and `g` are continuous on $[0, \infty)$, the coupled fixed-point operator is
continuous on the product order box `orderBox G K ×ˢ orderBox G K`. -/
theorem continuousOn_coupledFixedPointMap (G : RectGrid N) [NeZero N] {lam ρ K : ℝ}
    (hlam : 0 < lam) (hρK : ρ ≤ K / G.hMax) {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Ici 0)) :
    ContinuousOn (coupledFixedPointMap G lam ρ K f g) (orderBox G K ×ˢ orderBox G K) := by
  have hf_cont : ContinuousOn (fixedPointMap G lam ρ K f) (orderBox G K) :=
    continuousOn_fixedPointMap G hlam hρK hf
  have hg_cont : ContinuousOn (fixedPointMap G lam ρ K g) (orderBox G K) :=
    continuousOn_fixedPointMap G hlam hρK hg
  have h1 :
      ContinuousOn (fun v : (G.Node → ℝ) × (G.Node → ℝ) ↦ fixedPointMap G lam ρ K f v.2)
        (orderBox G K ×ˢ orderBox G K) :=
    hf_cont.comp continuous_snd.continuousOn (fun _ hv ↦ hv.2)
  have h2 :
      ContinuousOn (fun v : (G.Node → ℝ) × (G.Node → ℝ) ↦ fixedPointMap G lam ρ K g v.1)
        (orderBox G K ×ˢ orderBox G K) :=
    hg_cont.comp continuous_fst.continuousOn (fun _ hv ↦ hv.1)
  exact h1.prodMk h2

/-- **Admissibility of the modified coupled discrete system**: for $\lambda > 0$, $K > 0$,
$0 \le \rho \le K / h^*$, and $f, g$ continuous on $[0, \infty)$, there exist nonnegative grid
functions $u_{1,h}, u_{2,h} \in \overline{\underline{S}}(\mathcal{T}_h)$ solving the modified
coupled discrete boundary value system. -/
theorem exists_nonneg_isModifiedCoupledFDSolution (G : RectGrid N) [NeZero N] {lam ρ K : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hρ : 0 ≤ ρ) (hρK : ρ ≤ K / G.hMax) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0)) :
    ∃ u₁ u₂ : G.Node → ℝ,
      (∀ α, 0 ≤ u₁ α) ∧ (∀ α, 0 ≤ u₂ α) ∧
        u₁ ∈ orderBox G K ∧ u₂ ∈ orderBox G K ∧
        IsModifiedCoupledFDSolution G lam ρ K f g u₁ u₂ := by
  let S : Set ((G.Node → ℝ) × (G.Node → ℝ)) := orderBox G K ×ˢ orderBox G K
  have hcomp : IsCompact S := (isCompact_orderBox G K).prod (isCompact_orderBox G K)
  have hconv : Convex ℝ S := (convex_orderBox G K).prod (convex_orderBox G K)
  have hne : S.Nonempty := (orderBox_nonempty G hK).prod (orderBox_nonempty G hK)
  have hcont : ContinuousOn (coupledFixedPointMap G lam ρ K f g) S :=
    continuousOn_coupledFixedPointMap G hlam hρK hf hg
  have hmaps : Set.MapsTo (coupledFixedPointMap G lam ρ K f g) S S :=
    coupledFixedPointMap_mapsTo_orderBox G hlam hK hρ hρK f g
  have himg : IsCompact (closure (coupledFixedPointMap G lam ρ K f g '' S)) :=
    hcomp.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_subset_iff.mpr hmaps) hcomp.isClosed)
  obtain ⟨u, hu_mem, hfix⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn hcomp.isClosed hconv hne hcont hmaps himg
  exact ⟨u.1, u.2, fun α ↦ (hu_mem.1 α).1, fun α ↦ (hu_mem.2 α).1, hu_mem.1, hu_mem.2,
    isModifiedCoupledFDSolution_of_isFixedPt G lam ρ K f g hfix⟩

end CoupledAdmissibility

end Papers.arxiv_2509_08990
