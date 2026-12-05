module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Thomas Lewis, Dustin Nichols, "Numerical Approximation and Bifurcation
Results for an Elliptic Problem with Superlinear Subcritical Nonlinearity on the Boundary",
arXiv:2509.08990, https://arxiv.org/abs/2509.08990v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular Finite-Difference Grids and Discrete Differential Operators

This module formalizes rectangular Cartesian finite-difference grids on an $N$-rectangle
$\Omega = \prod_{i=1}^N (a_i, b_i) \subset \mathbb{R}^N$, node classifications (interior,
boundary, smooth boundary, active, and strict interior), coordinate neighbor shifts, continuous
and discrete first- and second-order difference operators, the discrete outward normal derivative
$\nabla_h^* u_h \cdot \widehat{n}$, and the second-order discrete Laplacian $\Delta_h$.

## Main declarations

* `Papers.arxiv_2509_08990.RectGrid`: $N$-dimensional rectangular grid with step sizes
  `RectGrid.step`, extremal mesh sizes `RectGrid.hMax` and `RectGrid.hMin`, multi-index nodes
  `RectGrid.Node`, coordinate embedding `RectGrid.point`, and total cardinality
  `RectGrid.cardNodes`.
* `Papers.arxiv_2509_08990.RectGrid.IsInterior`, `RectGrid.IsBoundary`,
  `RectGrid.IsSmoothBoundary`, `RectGrid.IsActive`, `RectGrid.ActiveNode`,
  `RectGrid.IsStrictInterior`, and `RectGrid.outwardSign`: node classification predicates and
  outward unit normal component signs.
* `Papers.arxiv_2509_08990.RectGrid.shiftPos` and `RectGrid.shiftNeg`: coordinate
  neighbor shifts together with point-update formulas and active/interior closure lemmas.
* `Papers.arxiv_2509_08990.fwdDiffCont`, `bwdDiffCont`, `centDiffCont`,
  `secondDiffCont`, `laplacianCont`: difference operators for functions on $\mathbb{R}^N$.
* `Papers.arxiv_2509_08990.RectGrid.fwdDiff`, `RectGrid.bwdDiff`,
  `RectGrid.centDiff`, `RectGrid.secondDiff`, `RectGrid.laplacian`, `RectGrid.normalGrad`, and
  `RectGrid.normalDeriv`: grid-function difference operators, smoothness/boundary evaluations,
  linearity, active-node congruence, and agreement with the continuous operators on sampled
  functions.
* `Papers.arxiv_2509_08990.unitIntervalGrid`: concrete 1D grid on $(0, 1)$.

## Source correspondence

`3-main-arXiv.tex`, Section 2.1:
* Grid geometry, step sizes $h_i$, $h^*$, $h_*$, nodes $x_\alpha$, and cardinality $M$:
  `RectGrid`, `RectGrid.step`, `RectGrid.hMax`, `RectGrid.hMin`, `RectGrid.Node`,
  `RectGrid.point`, `RectGrid.cardNodes`.
* Node subsets $\mathcal{T}_h \cap \Omega$, $\mathcal{T}_h \cap \partial\Omega$,
  $\mathcal{T}_h \cap \widetilde{\partial\Omega}$,
  $\mathcal{T}_h \cap (\Omega \cup \widetilde{\partial\Omega})$, and $\mathring{\mathcal{T}}_h$:
  `RectGrid.IsInterior`, `RectGrid.IsBoundary`, `RectGrid.IsSmoothBoundary`, `RectGrid.IsActive`,
  `RectGrid.IsStrictInterior`.
* Continuous and discrete first-order differences (`\eqref{cdiff}`, `\eqref{grid}`):
  `fwdDiffCont`, `bwdDiffCont`, `centDiffCont`, `RectGrid.fwdDiff`, `RectGrid.bwdDiff`,
  `RectGrid.centDiff`.
* Discrete outward normal gradient and normal derivative ($\nabla_h^*$,
  $\nabla_h^* u_h \cdot \widehat{n}$): `RectGrid.outwardSign`, `RectGrid.normalGrad`,
  `RectGrid.normalDeriv`.
* Continuous and discrete second-order differences and Laplacian (`\eqref{cdiff2}`,
  `\eqref{grid2}`): `secondDiffCont`, `laplacianCont`, `RectGrid.secondDiff`,
  `RectGrid.laplacian`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_08990

/-- An $N$-dimensional Cartesian finite-difference grid on the nondegenerate open $N$-rectangle
$\Omega = \prod_{i=1}^N (a_i, b_i)$ with $m_i \ge 4$ grid points in each coordinate direction. -/
@[ext]
structure RectGrid (N : ℕ) where
  /-- Lower endpoints $a_i$ of the $N$-rectangle. -/
  a : Fin N → ℝ
  /-- Upper endpoints $b_i$ of the $N$-rectangle. -/
  b : Fin N → ℝ
  /-- Strict ordering $a_i < b_i$ in every coordinate direction. -/
  ab_lt : ∀ i, a i < b i
  /-- Number of grid points $m_i$ in each coordinate direction. -/
  m : Fin N → ℕ
  /-- Discretization lower bound $m_i \ge 4$ in every coordinate direction. -/
  four_le_m : ∀ i, 4 ≤ m i

section ContinuousOperators

variable {N : ℕ}

/-- Forward difference operator $\delta^+_{x_i, h_i} u(x) = (u(x + h_i e_i) - u(x)) / h_i$ for a
function $u : \mathbb{R}^N \to \mathbb{R}$. -/
noncomputable def fwdDiffCont (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ) (x : Fin N → ℝ) : ℝ :=
  (u (Function.update x i (x i + hi)) - u x) / hi

lemma fwdDiffCont_def (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ) (x : Fin N → ℝ) :
    fwdDiffCont u i hi x = (u (Function.update x i (x i + hi)) - u x) / hi := rfl

/-- Backward difference operator $\delta^-_{x_i, h_i} u(x) = (u(x) - u(x - h_i e_i)) / h_i$ for a
function $u : \mathbb{R}^N \to \mathbb{R}$. -/
noncomputable def bwdDiffCont (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ) (x : Fin N → ℝ) : ℝ :=
  (u x - u (Function.update x i (x i - hi))) / hi

lemma bwdDiffCont_def (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ) (x : Fin N → ℝ) :
    bwdDiffCont u i hi x = (u x - u (Function.update x i (x i - hi))) / hi := rfl

/-- Central difference operator
$\delta_{x_i, h_i} u(x) = (\delta^+_{x_i, h_i} u(x) + \delta^-_{x_i, h_i} u(x)) / 2$ for a
function $u : \mathbb{R}^N \to \mathbb{R}$. -/
noncomputable def centDiffCont (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ) (x : Fin N → ℝ) : ℝ :=
  (fwdDiffCont u i hi x + bwdDiffCont u i hi x) / 2

lemma centDiffCont_def (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ) (x : Fin N → ℝ) :
    centDiffCont u i hi x = (fwdDiffCont u i hi x + bwdDiffCont u i hi x) / 2 := rfl

/-- Second-order central difference operator
$\delta^2_{x_i, h_i} u(x) = (u(x + h_i e_i) - 2 u(x) + u(x - h_i e_i)) / h_i^2$ for a function
$u : \mathbb{R}^N \to \mathbb{R}$. -/
noncomputable def secondDiffCont (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ) (x : Fin N → ℝ) : ℝ :=
  (u (Function.update x i (x i + hi)) - 2 * u x + u (Function.update x i (x i - hi))) / hi ^ 2

lemma secondDiffCont_def (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ) (x : Fin N → ℝ) :
    secondDiffCont u i hi x =
      (u (Function.update x i (x i + hi)) - 2 * u x +
        u (Function.update x i (x i - hi))) / hi ^ 2 := rfl

/-- Second-order discrete Laplacian $\Delta_h u(x) = \sum_{i=1}^N \delta^2_{x_i, h_i} u(x)$ for a
function $u : \mathbb{R}^N \to \mathbb{R}$. -/
noncomputable def laplacianCont (u : (Fin N → ℝ) → ℝ) (h : Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, secondDiffCont u i (h i) x

lemma laplacianCont_def (u : (Fin N → ℝ) → ℝ) (h : Fin N → ℝ) (x : Fin N → ℝ) :
    laplacianCont u h x = ∑ i : Fin N, secondDiffCont u i (h i) x := rfl

/-- Equivalent symmetric form of the central difference operator
$\delta_{x_i, h_i} u(x) = (u(x + h_i e_i) - u(x - h_i e_i)) / (2 h_i)$. -/
lemma centDiffCont_eq (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ) (x : Fin N → ℝ) :
    centDiffCont u i hi x =
      (u (Function.update x i (x i + hi)) - u (Function.update x i (x i - hi))) / (2 * hi) := by
  rw [centDiffCont_def, fwdDiffCont_def, bwdDiffCont_def]
  by_cases h0 : hi = 0
  · simp [h0]
  · field_simp [h0]; ring

/-- The second-order central difference equals the forward difference of the backward difference. -/
lemma secondDiffCont_eq_fwdDiffCont_bwdDiffCont (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ)
    (x : Fin N → ℝ) :
    secondDiffCont u i hi x = fwdDiffCont (bwdDiffCont u i hi) i hi x := by
  rw [secondDiffCont_def, fwdDiffCont_def, bwdDiffCont_def, bwdDiffCont_def]
  have hupd :
      Function.update (Function.update x i (x i + hi)) i
        (Function.update x i (x i + hi) i - hi) = x := by
    simp [Function.update_idem, Function.update_eq_self]
  rw [hupd]
  by_cases h0 : hi = 0
  · simp [h0]
  · field_simp [h0]; ring

/-- The second-order central difference equals the backward difference of the forward difference. -/
lemma secondDiffCont_eq_bwdDiffCont_fwdDiffCont (u : (Fin N → ℝ) → ℝ) (i : Fin N) (hi : ℝ)
    (x : Fin N → ℝ) :
    secondDiffCont u i hi x = bwdDiffCont (fwdDiffCont u i hi) i hi x := by
  rw [secondDiffCont_def, bwdDiffCont_def, fwdDiffCont_def, fwdDiffCont_def]
  have hupd :
      Function.update (Function.update x i (x i - hi)) i
        (Function.update x i (x i - hi) i + hi) = x := by
    simp [Function.update_idem, Function.update_eq_self]
  rw [hupd]
  by_cases h0 : hi = 0
  · simp [h0]
  · field_simp [h0]; ring

end ContinuousOperators

namespace RectGrid

section Geometry

variable {N : ℕ}

/-- Mesh spacing $h_i = (b_i - a_i) / (m_i - 1)$ in coordinate direction $i$. -/
noncomputable def step (G : RectGrid N) (i : Fin N) : ℝ :=
  (G.b i - G.a i) / ((G.m i : ℝ) - 1)

lemma step_def (G : RectGrid N) (i : Fin N) :
    G.step i = (G.b i - G.a i) / ((G.m i : ℝ) - 1) := rfl

/-- Every coordinate step size $h_i$ is strictly positive. -/
lemma step_pos (G : RectGrid N) (i : Fin N) : 0 < G.step i := by
  rw [step_def]
  have hab : 0 < G.b i - G.a i := sub_pos.mpr (G.ab_lt i)
  have hm : (4 : ℝ) ≤ (G.m i : ℝ) := by exact_mod_cast G.four_le_m i
  exact div_pos hab (by linarith)

/-- Every coordinate step size $h_i$ is nonzero. -/
lemma step_ne_zero (G : RectGrid N) (i : Fin N) : G.step i ≠ 0 := (G.step_pos i).ne'

/-- Multiplying the coordinate step size $h_i$ by $m_i - 1$ recovers the side length $b_i - a_i$. -/
lemma m_sub_one_mul_step (G : RectGrid N) (i : Fin N) :
    ((G.m i : ℝ) - 1) * G.step i = G.b i - G.a i := by
  rw [step_def]
  have hm : (4 : ℝ) ≤ (G.m i : ℝ) := by exact_mod_cast G.four_le_m i
  have hm_ne : (G.m i : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hm_ne]

/-- Maximum coordinate mesh spacing $h^* = \max_i h_i$ for $N \ge 1$. -/
noncomputable def hMax (G : RectGrid N) [NeZero N] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty G.step

lemma hMax_def (G : RectGrid N) [NeZero N] :
    G.hMax = Finset.univ.sup' Finset.univ_nonempty G.step := rfl

/-- Every coordinate step size is bounded above by $h^*$. -/
lemma step_le_hMax (G : RectGrid N) [NeZero N] (i : Fin N) : G.step i ≤ G.hMax :=
  Finset.le_sup' G.step (Finset.mem_univ i)

/-- The maximum step size $h^*$ is attained in some coordinate direction. -/
lemma exists_step_eq_hMax (G : RectGrid N) [NeZero N] : ∃ i : Fin N, G.step i = G.hMax := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty G.step
  exact ⟨i, hi.symm⟩

/-- The maximum mesh spacing $h^*$ is strictly positive. -/
lemma hMax_pos (G : RectGrid N) [NeZero N] : 0 < G.hMax :=
  lt_of_lt_of_le (G.step_pos 0) (G.step_le_hMax 0)

/-- Minimum coordinate mesh spacing $h_* = \min_i h_i$ for $N \ge 1$. -/
noncomputable def hMin (G : RectGrid N) [NeZero N] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty G.step

lemma hMin_def (G : RectGrid N) [NeZero N] :
    G.hMin = Finset.univ.inf' Finset.univ_nonempty G.step := rfl

/-- The minimum step size $h_*$ bounds every coordinate step size from below. -/
lemma hMin_le_step (G : RectGrid N) [NeZero N] (i : Fin N) : G.hMin ≤ G.step i :=
  Finset.inf'_le G.step (Finset.mem_univ i)

/-- The minimum step size $h_*$ is attained in some coordinate direction. -/
lemma exists_step_eq_hMin (G : RectGrid N) [NeZero N] : ∃ i : Fin N, G.step i = G.hMin := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty G.step
  exact ⟨i, hi.symm⟩

/-- The minimum mesh spacing $h_*$ is strictly positive. -/
lemma hMin_pos (G : RectGrid N) [NeZero N] : 0 < G.hMin := by
  obtain ⟨i, hi⟩ := G.exists_step_eq_hMin
  rw [← hi]
  exact G.step_pos i

/-- The minimum step size does not exceed the maximum step size: $h_* \le h^*$. -/
lemma hMin_le_hMax (G : RectGrid N) [NeZero N] : G.hMin ≤ G.hMax :=
  (G.hMin_le_step 0).trans (G.step_le_hMax 0)

/-- Zero-indexed multi-index node $\alpha$ with $0 \le \alpha_i < m_i$ in each coordinate $i$.
Index `0` corresponds to the left endpoint $a_i$ and `m i - 1` to the right endpoint $b_i$. -/
abbrev Node (G : RectGrid N) : Type := (i : Fin N) → Fin (G.m i)

/-- Physical grid point $x_\alpha \in \overline{\Omega} \subset \mathbb{R}^N$ associated with
multi-index node $\alpha$. -/
noncomputable def point (G : RectGrid N) (α : G.Node) : Fin N → ℝ :=
  fun i ↦ G.a i + ((α i : ℕ) : ℝ) * G.step i

lemma point_def (G : RectGrid N) (α : G.Node) :
    G.point α = fun i ↦ G.a i + ((α i : ℕ) : ℝ) * G.step i := rfl

@[simp, grind =]
lemma point_apply (G : RectGrid N) (α : G.Node) (i : Fin N) :
    G.point α i = G.a i + ((α i : ℕ) : ℝ) * G.step i := rfl

/-- Distinct multi-indices map to distinct physical grid points in $\mathbb{R}^N$. -/
lemma point_injective (G : RectGrid N) : Function.Injective G.point := by
  intro α β h
  funext i
  have hi : G.a i + ((α i : ℕ) : ℝ) * G.step i = G.a i + ((β i : ℕ) : ℝ) * G.step i :=
    congrFun h i
  have hmul : ((α i : ℕ) : ℝ) * G.step i = ((β i : ℕ) : ℝ) * G.step i := add_left_cancel hi
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (G.step_ne_zero i) hmul))

/-- Every grid point coordinate lies in the closed interval $[a_i, b_i]$. -/
lemma point_mem_Icc (G : RectGrid N) (α : G.Node) (i : Fin N) :
    G.a i ≤ G.point α i ∧ G.point α i ≤ G.b i := by
  rw [point_apply]
  have hs : 0 < G.step i := G.step_pos i
  have hle_nat : (α i : ℕ) + 1 ≤ G.m i := (α i).isLt
  have hle_real : ((α i : ℕ) : ℝ) ≤ (G.m i : ℝ) - 1 := by
    have h1 : ((α i : ℕ) : ℝ) + 1 ≤ (G.m i : ℝ) := by exact_mod_cast hle_nat
    linarith
  have htop := G.m_sub_one_mul_step i
  constructor
  · have hnonneg : 0 ≤ ((α i : ℕ) : ℝ) * G.step i := by positivity
    linarith
  · have hmul : ((α i : ℕ) : ℝ) * G.step i ≤ ((G.m i : ℝ) - 1) * G.step i :=
      mul_le_mul_of_nonneg_right hle_real hs.le
    linarith

/-- A node with coordinate index `0` in direction $i$ lies on the lower face $x_i = a_i$. -/
lemma point_zero_eq_a (G : RectGrid N) (α : G.Node) (i : Fin N) (h : (α i : ℕ) = 0) :
    G.point α i = G.a i := by
  simp [point_apply, h]

/-- A node with coordinate index `m i - 1` in direction $i$ lies on the upper face $x_i = b_i$. -/
lemma point_last_eq_b (G : RectGrid N) (α : G.Node) (i : Fin N) (h : (α i : ℕ) + 1 = G.m i) :
    G.point α i = G.b i := by
  rw [point_apply]
  have hval : ((α i : ℕ) : ℝ) = (G.m i : ℝ) - 1 := by
    have h1 : ((α i : ℕ) : ℝ) + 1 = (G.m i : ℝ) := by exact_mod_cast h
    linarith
  rw [hval, G.m_sub_one_mul_step i]
  ring

/-- A node coordinate $x_{\alpha, i}$ equals the lower endpoint $a_i$ if and only if
$\alpha_i = 0$. -/
lemma point_eq_a_iff (G : RectGrid N) (α : G.Node) (i : Fin N) :
    G.point α i = G.a i ↔ (α i : ℕ) = 0 := by
  refine ⟨fun h ↦ ?_, G.point_zero_eq_a α i⟩
  rw [point_apply] at h
  have hmul : ((α i : ℕ) : ℝ) * G.step i = 0 := by linarith
  have h0 : ((α i : ℕ) : ℝ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (G.step_ne_zero i)
  exact Nat.cast_eq_zero.mp h0

/-- A node coordinate $x_{\alpha, i}$ equals the upper endpoint $b_i$ if and only if
$\alpha_i + 1 = m_i$. -/
lemma point_eq_b_iff (G : RectGrid N) (α : G.Node) (i : Fin N) :
    G.point α i = G.b i ↔ (α i : ℕ) + 1 = G.m i := by
  refine ⟨fun h ↦ ?_, G.point_last_eq_b α i⟩
  rw [point_apply] at h
  have htop := G.m_sub_one_mul_step i
  have hmul : (((α i : ℕ) : ℝ) - ((G.m i : ℝ) - 1)) * G.step i = 0 := by linarith
  have hsub : ((α i : ℕ) : ℝ) - ((G.m i : ℝ) - 1) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (G.step_ne_zero i)
  have hcast : ((α i : ℕ) + 1 : ℕ) = G.m i := by
    have hr : (((α i : ℕ) + 1 : ℕ) : ℝ) = (G.m i : ℝ) := by push_cast; linarith
    exact Nat.cast_injective hr
  exact hcast

/-- Total number of grid nodes $M = \prod_{i=1}^N m_i$. -/
def cardNodes (G : RectGrid N) : ℕ := ∏ i : Fin N, G.m i

lemma cardNodes_def (G : RectGrid N) : G.cardNodes = ∏ i : Fin N, G.m i := rfl

/-- The finite cardinality of `G.Node` equals `G.cardNodes`. -/
lemma card_node_eq (G : RectGrid N) : Fintype.card G.Node = G.cardNodes := by
  simp [cardNodes_def]

end Geometry

section Classification

variable {N : ℕ}

/-- Predicate stating that node $\alpha$ lies in the open interior $\mathcal{T}_h \cap \Omega$. -/
def IsInterior (G : RectGrid N) (α : G.Node) : Prop :=
  ∀ i : Fin N, 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i

lemma isInterior_def (G : RectGrid N) (α : G.Node) :
    G.IsInterior α ↔ ∀ i : Fin N, 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i := Iff.rfl

@[simp, grind =]
lemma isInterior_iff (G : RectGrid N) (α : G.Node) :
    G.IsInterior α ↔ ∀ i : Fin N, 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i := Iff.rfl

/-- Decidability of `RectGrid.IsInterior`. -/
instance instDecidablePredIsInterior (G : RectGrid N) : DecidablePred G.IsInterior :=
  fun α ↦ inferInstanceAs (Decidable (∀ i : Fin N, 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i))

/-- A node is interior if and only if every coordinate of $x_\alpha$ lies strictly in
$(a_i, b_i)$. -/
lemma isInterior_iff_point_mem_Ioo (G : RectGrid N) (α : G.Node) :
    G.IsInterior α ↔ ∀ i, G.a i < G.point α i ∧ G.point α i < G.b i := by
  rw [isInterior_iff]
  constructor
  · intro h i
    obtain ⟨h0, h1⟩ := h i
    rw [point_apply]
    have hs : 0 < G.step i := G.step_pos i
    have h0r : (0 : ℝ) < ((α i : ℕ) : ℝ) := by exact_mod_cast h0
    have h1r : ((α i : ℕ) : ℝ) < (G.m i : ℝ) - 1 := by
      have h1' : ((α i : ℕ) : ℝ) + 1 < (G.m i : ℝ) := by exact_mod_cast h1
      linarith
    have htop := G.m_sub_one_mul_step i
    exact ⟨by linarith [mul_pos h0r hs], by linarith [mul_lt_mul_of_pos_right h1r hs]⟩
  · intro h i
    obtain ⟨ha, hb⟩ := h i
    rw [point_apply] at ha hb
    have hs : 0 < G.step i := G.step_pos i
    have htop := G.m_sub_one_mul_step i
    constructor
    · have hmul : 0 < ((α i : ℕ) : ℝ) * G.step i := by linarith
      have h0r : (0 : ℝ) < ((α i : ℕ) : ℝ) := (pos_iff_pos_of_mul_pos hmul).mpr hs
      exact_mod_cast h0r
    · have hmul : ((α i : ℕ) : ℝ) * G.step i < ((G.m i : ℝ) - 1) * G.step i := by linarith
      have h1r : ((α i : ℕ) : ℝ) < (G.m i : ℝ) - 1 := lt_of_mul_lt_mul_right hmul hs.le
      have h1' : ((α i : ℕ) : ℝ) + 1 < (G.m i : ℝ) := by linarith
      exact_mod_cast h1'

/-- Predicate stating that node $\alpha$ lies on the boundary
$\mathcal{T}_h \cap \partial\Omega$. -/
def IsBoundary (G : RectGrid N) (α : G.Node) : Prop :=
  ∃ i : Fin N, (α i : ℕ) = 0 ∨ (α i : ℕ) + 1 = G.m i

lemma isBoundary_def (G : RectGrid N) (α : G.Node) :
    G.IsBoundary α ↔ ∃ i : Fin N, (α i : ℕ) = 0 ∨ (α i : ℕ) + 1 = G.m i := Iff.rfl

@[simp, grind =]
lemma isBoundary_iff (G : RectGrid N) (α : G.Node) :
    G.IsBoundary α ↔ ∃ i : Fin N, (α i : ℕ) = 0 ∨ (α i : ℕ) + 1 = G.m i := Iff.rfl

/-- Decidability of `RectGrid.IsBoundary`. -/
instance instDecidablePredIsBoundary (G : RectGrid N) : DecidablePred G.IsBoundary :=
  fun α ↦ inferInstanceAs (Decidable (∃ i : Fin N, (α i : ℕ) = 0 ∨ (α i : ℕ) + 1 = G.m i))

/-- A node lies on the boundary if and only if at least one coordinate of $x_\alpha$ equals
$a_i$ or $b_i$. -/
lemma isBoundary_iff_point (G : RectGrid N) (α : G.Node) :
    G.IsBoundary α ↔ ∃ i : Fin N, G.point α i = G.a i ∨ G.point α i = G.b i := by
  simp only [isBoundary_iff, G.point_eq_a_iff, G.point_eq_b_iff]

/-- A node lies on the boundary if and only if it is not an interior node. -/
lemma isBoundary_iff_not_isInterior (G : RectGrid N) (α : G.Node) :
    G.IsBoundary α ↔ ¬ G.IsInterior α := by
  rw [isBoundary_iff, isInterior_iff]
  push Not
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, fun h0 ↦ by omega⟩
    · exact ⟨i, fun _ ↦ by omega⟩
  · rintro ⟨i, hi⟩
    have hlt : (α i : ℕ) < G.m i := (α i).isLt
    by_cases h0 : (α i : ℕ) = 0
    · exact ⟨i, Or.inl h0⟩
    · have hge := hi (Nat.pos_of_ne_zero h0)
      exact ⟨i, Or.inr (by omega)⟩

/-- No single coordinate can simultaneously be at the lower and upper endpoints, since
$m_i \ge 4$. -/
lemma not_zero_and_last (G : RectGrid N) (α : G.Node) (i : Fin N) :
    ¬ ((α i : ℕ) = 0 ∧ (α i : ℕ) + 1 = G.m i) := by
  have hm := G.four_le_m i
  omega

/-- Predicate stating that node $\alpha$ lies on the smooth part of the boundary
$\mathcal{T}_h \cap \widetilde{\partial\Omega}$, i.e., exactly one coordinate is on a face. -/
def IsSmoothBoundary (G : RectGrid N) (α : G.Node) : Prop :=
  ∃! i : Fin N, (α i : ℕ) = 0 ∨ (α i : ℕ) + 1 = G.m i

lemma isSmoothBoundary_def (G : RectGrid N) (α : G.Node) :
    G.IsSmoothBoundary α ↔ ∃! i : Fin N, (α i : ℕ) = 0 ∨ (α i : ℕ) + 1 = G.m i := Iff.rfl

@[simp, grind =]
lemma isSmoothBoundary_iff (G : RectGrid N) (α : G.Node) :
    G.IsSmoothBoundary α ↔ ∃! i : Fin N, (α i : ℕ) = 0 ∨ (α i : ℕ) + 1 = G.m i := Iff.rfl

/-- A node lies on the smooth boundary if and only if a unique coordinate of $x_\alpha$ equals
$a_i$ or $b_i$. -/
lemma isSmoothBoundary_iff_point (G : RectGrid N) (α : G.Node) :
    G.IsSmoothBoundary α ↔ ∃! i : Fin N, G.point α i = G.a i ∨ G.point α i = G.b i := by
  simp only [isSmoothBoundary_iff, G.point_eq_a_iff, G.point_eq_b_iff]

/-- Decidability of `RectGrid.IsSmoothBoundary`. -/
instance instDecidablePredIsSmoothBoundary (G : RectGrid N) : DecidablePred G.IsSmoothBoundary :=
  fun α ↦ inferInstanceAs
    (Decidable (∃ i : Fin N, ((α i : ℕ) = 0 ∨ (α i : ℕ) + 1 = G.m i) ∧
      ∀ j : Fin N, ((α j : ℕ) = 0 ∨ (α j : ℕ) + 1 = G.m j) → j = i))

/-- Every smooth boundary node is a boundary node. -/
lemma IsSmoothBoundary.isBoundary {G : RectGrid N} {α : G.Node} (h : G.IsSmoothBoundary α) :
    G.IsBoundary α := by
  obtain ⟨i, hi, _⟩ := h
  exact ⟨i, hi⟩

/-- No smooth boundary node is an interior node. -/
lemma IsSmoothBoundary.not_isInterior {G : RectGrid N} {α : G.Node} (h : G.IsSmoothBoundary α) :
    ¬ G.IsInterior α :=
  (G.isBoundary_iff_not_isInterior α).mp h.isBoundary

/-- In dimension $N = 1$, every boundary node is a smooth boundary node. -/
lemma isSmoothBoundary_iff_isBoundary_of_one (G : RectGrid 1) (α : G.Node) :
    G.IsSmoothBoundary α ↔ G.IsBoundary α := by
  refine ⟨IsSmoothBoundary.isBoundary, ?_⟩
  rintro ⟨i, hi⟩
  exact ⟨i, hi, fun j _ ↦ Subsingleton.elim j i⟩

/-- Any two boundary coordinates of a smooth boundary node coincide. -/
lemma IsSmoothBoundary.eq_of_boundary {G : RectGrid N} {α : G.Node} (h : G.IsSmoothBoundary α)
    {i j : Fin N} (hi : (α i : ℕ) = 0 ∨ (α i : ℕ) + 1 = G.m i)
    (hj : (α j : ℕ) = 0 ∨ (α j : ℕ) + 1 = G.m j) : i = j := by
  obtain ⟨k, _, hk⟩ := h
  exact (hk i hi).trans (hk j hj).symm

/-- Every coordinate distinct from the boundary coordinate of a smooth boundary node is strictly
interior. -/
lemma IsSmoothBoundary.interior_of_ne {G : RectGrid N} {α : G.Node} (h : G.IsSmoothBoundary α)
    {i j : Fin N} (hi : (α i : ℕ) = 0 ∨ (α i : ℕ) + 1 = G.m i) (hji : j ≠ i) :
    0 < (α j : ℕ) ∧ (α j : ℕ) + 1 < G.m j := by
  have hlt : (α j : ℕ) < G.m j := (α j).isLt
  have h0 : (α j : ℕ) ≠ 0 := fun h0 ↦ hji (h.eq_of_boundary (Or.inl h0) hi)
  have h1 : (α j : ℕ) + 1 ≠ G.m j := fun h1 ↦ hji (h.eq_of_boundary (Or.inr h1) hi)
  omega

/-- A smooth boundary node cannot simultaneously lie on a lower face in coordinate $i$ and an
upper face in coordinate $j$ (using uniqueness of the boundary face and $m_i \ge 4$). -/
lemma IsSmoothBoundary.not_left_and_right {G : RectGrid N} {α : G.Node} (h : G.IsSmoothBoundary α)
    (i j : Fin N) : ¬ ((α i : ℕ) = 0 ∧ (α j : ℕ) + 1 = G.m j) := by
  rintro ⟨hi, hj⟩
  have hij : i = j := h.eq_of_boundary (Or.inl hi) (Or.inr hj)
  subst hij
  exact G.not_zero_and_last α i ⟨hi, hj⟩

/-- Predicate stating that node $\alpha$ is active, i.e.,
$x_\alpha \in \mathcal{T}_h \cap (\Omega \cup \widetilde{\partial\Omega})$. -/
def IsActive (G : RectGrid N) (α : G.Node) : Prop :=
  G.IsInterior α ∨ G.IsSmoothBoundary α

lemma isActive_def (G : RectGrid N) (α : G.Node) :
    G.IsActive α ↔ G.IsInterior α ∨ G.IsSmoothBoundary α := Iff.rfl

@[simp, grind =]
lemma isActive_iff (G : RectGrid N) (α : G.Node) :
    G.IsActive α ↔ G.IsInterior α ∨ G.IsSmoothBoundary α := Iff.rfl

/-- Decidability of `RectGrid.IsActive`. -/
instance instDecidablePredIsActive (G : RectGrid N) : DecidablePred G.IsActive :=
  fun α ↦ inferInstanceAs (Decidable (G.IsInterior α ∨ G.IsSmoothBoundary α))

/-- Subtype of active grid nodes $\mathcal{T}_h \cap (\Omega \cup \widetilde{\partial\Omega})$. -/
abbrev ActiveNode (G : RectGrid N) : Type := {α : G.Node // G.IsActive α}

/-- Every rectangular grid admits at least one interior node. -/
lemma exists_isInterior (G : RectGrid N) : ∃ α : G.Node, G.IsInterior α := by
  refine ⟨fun i ↦ ⟨1, by have hm := G.four_le_m i; omega⟩, fun i ↦ ?_⟩
  have hm := G.four_le_m i
  dsimp only
  omega

/-- Every rectangular grid of dimension $N \ge 1$ admits at least one smooth boundary node. -/
lemma exists_isSmoothBoundary (G : RectGrid N) [NeZero N] :
    ∃ α : G.Node, G.IsSmoothBoundary α := by
  let α : G.Node := fun i ↦
    if i = 0 then ⟨0, by have hm := G.four_le_m i; omega⟩
    else ⟨1, by have hm := G.four_le_m i; omega⟩
  refine ⟨α, 0, Or.inl (by simp [α]), fun j hj ↦ ?_⟩
  by_contra hne
  have hval : (α j : ℕ) = 1 := by simp [α, hne]
  have hm := G.four_le_m j
  omega

/-- Every rectangular grid has at least one active node. -/
lemma nonempty_activeNode (G : RectGrid N) : Nonempty G.ActiveNode := by
  obtain ⟨α, hα⟩ := G.exists_isInterior
  exact ⟨⟨α, Or.inl hα⟩⟩

/-- Predicate for the strict interior subgrid $\mathring{\mathcal{T}}_h$ of nodes whose immediate
axial neighbors all remain in $\Omega$. -/
def IsStrictInterior (G : RectGrid N) (α : G.Node) : Prop :=
  ∀ i : Fin N, 1 < (α i : ℕ) ∧ (α i : ℕ) + 2 < G.m i

lemma isStrictInterior_def (G : RectGrid N) (α : G.Node) :
    G.IsStrictInterior α ↔ ∀ i : Fin N, 1 < (α i : ℕ) ∧ (α i : ℕ) + 2 < G.m i := Iff.rfl

@[simp, grind =]
lemma isStrictInterior_iff (G : RectGrid N) (α : G.Node) :
    G.IsStrictInterior α ↔ ∀ i : Fin N, 1 < (α i : ℕ) ∧ (α i : ℕ) + 2 < G.m i := Iff.rfl

/-- Decidability of `RectGrid.IsStrictInterior`. -/
instance instDecidablePredIsStrictInterior (G : RectGrid N) : DecidablePred G.IsStrictInterior :=
  fun α ↦ inferInstanceAs (Decidable (∀ i : Fin N, 1 < (α i : ℕ) ∧ (α i : ℕ) + 2 < G.m i))

/-- Every strict interior node is an interior node. -/
lemma IsStrictInterior.isInterior {G : RectGrid N} {α : G.Node} (h : G.IsStrictInterior α) :
    G.IsInterior α := fun i ↦ by have hi := h i; omega

/-- Outward unit normal component $\widehat{n}_i(x_\alpha) \in \{-1, 0, 1\}$ in coordinate
direction $i$: `-1` at the lower face, `1` at the upper face, and `0` in the interior. -/
def outwardSign (G : RectGrid N) (α : G.Node) (i : Fin N) : ℝ :=
  if (α i : ℕ) = 0 then -1 else if (α i : ℕ) + 1 = G.m i then 1 else 0

lemma outwardSign_def (G : RectGrid N) (α : G.Node) (i : Fin N) :
    G.outwardSign α i =
      if (α i : ℕ) = 0 then -1 else if (α i : ℕ) + 1 = G.m i then 1 else 0 := rfl

/-- `outwardSign` equals `-1` on the lower face `(α i : ℕ) = 0`. -/
lemma outwardSign_of_zero (G : RectGrid N) (α : G.Node) (i : Fin N) (h : (α i : ℕ) = 0) :
    G.outwardSign α i = -1 := by
  simp [outwardSign_def, h]

/-- `outwardSign` equals `1` on the upper face `(α i : ℕ) + 1 = G.m i`. -/
lemma outwardSign_of_last (G : RectGrid N) (α : G.Node) (i : Fin N) (h : (α i : ℕ) + 1 = G.m i) :
    G.outwardSign α i = 1 := by
  have hne : (α i : ℕ) ≠ 0 := fun h0 ↦ G.not_zero_and_last α i ⟨h0, h⟩
  simp [outwardSign_def, hne, h]

/-- `outwardSign` equals `0` whenever coordinate $i$ is strictly interior. -/
lemma outwardSign_of_interior (G : RectGrid N) (α : G.Node) (i : Fin N)
    (h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i) : G.outwardSign α i = 0 := by
  have h0 : (α i : ℕ) ≠ 0 := by omega
  have h1 : (α i : ℕ) + 1 ≠ G.m i := by omega
  simp [outwardSign_def, h0, h1]

end Classification

section NeighborShifts

variable {N : ℕ}

/-- A zero coordinate index can always be incremented within `Fin (G.m i)`. -/
lemma succ_lt_m_of_eq_zero (G : RectGrid N) {α : G.Node} {i : Fin N} (h : (α i : ℕ) = 0) :
    (α i : ℕ) + 1 < G.m i := by
  have hm := G.four_le_m i; omega

/-- A top coordinate index `(α i : ℕ) + 1 = G.m i` is strictly positive. -/
lemma pos_of_succ_eq_m (G : RectGrid N) {α : G.Node} {i : Fin N} (h : (α i : ℕ) + 1 = G.m i) :
    0 < (α i : ℕ) := by
  have hm := G.four_le_m i; omega

/-- Forward neighbor node $\alpha + e_i$ in coordinate direction $i$. -/
def shiftPos (G : RectGrid N) (α : G.Node) (i : Fin N) (h : (α i : ℕ) + 1 < G.m i) : G.Node :=
  Function.update α i ⟨(α i : ℕ) + 1, h⟩

lemma shiftPos_def (G : RectGrid N) (α : G.Node) (i : Fin N) (h : (α i : ℕ) + 1 < G.m i) :
    G.shiftPos α i h = Function.update α i ⟨(α i : ℕ) + 1, h⟩ := rfl

/-- Backward neighbor node $\alpha - e_i$ in coordinate direction $i$. -/
def shiftNeg (G : RectGrid N) (α : G.Node) (i : Fin N) (h : 0 < (α i : ℕ)) : G.Node :=
  Function.update α i ⟨(α i : ℕ) - 1, Nat.lt_trans (Nat.sub_lt h Nat.one_pos) (α i).isLt⟩

lemma shiftNeg_def (G : RectGrid N) (α : G.Node) (i : Fin N) (h : 0 < (α i : ℕ)) :
    G.shiftNeg α i h =
      Function.update α i ⟨(α i : ℕ) - 1, Nat.lt_trans (Nat.sub_lt h Nat.one_pos) (α i).isLt⟩ :=
  rfl

@[simp, grind =]
lemma shiftPos_apply_same (G : RectGrid N) (α : G.Node) (i : Fin N) (h : (α i : ℕ) + 1 < G.m i) :
    (G.shiftPos α i h i : ℕ) = (α i : ℕ) + 1 := by
  simp [shiftPos_def]

@[simp, grind =]
lemma shiftPos_apply_ne (G : RectGrid N) (α : G.Node) {i j : Fin N} (h : (α i : ℕ) + 1 < G.m i)
    (hji : j ≠ i) : G.shiftPos α i h j = α j := by
  simp [shiftPos_def, hji]

@[simp, grind =]
lemma shiftNeg_apply_same (G : RectGrid N) (α : G.Node) (i : Fin N) (h : 0 < (α i : ℕ)) :
    (G.shiftNeg α i h i : ℕ) = (α i : ℕ) - 1 := by
  simp [shiftNeg_def]

@[simp, grind =]
lemma shiftNeg_apply_ne (G : RectGrid N) (α : G.Node) {i j : Fin N} (h : 0 < (α i : ℕ))
    (hji : j ≠ i) : G.shiftNeg α i h j = α j := by
  simp [shiftNeg_def, hji]

/-- Shifting forward produces a node distinct from $\alpha$. -/
lemma shiftPos_ne (G : RectGrid N) (α : G.Node) (i : Fin N) (h : (α i : ℕ) + 1 < G.m i) :
    G.shiftPos α i h ≠ α := by
  intro heq
  have hval := congrArg (fun β : G.Node ↦ (β i : ℕ)) heq
  simp only [shiftPos_apply_same] at hval; omega

/-- Shifting backward produces a node distinct from $\alpha$. -/
lemma shiftNeg_ne (G : RectGrid N) (α : G.Node) (i : Fin N) (h : 0 < (α i : ℕ)) :
    G.shiftNeg α i h ≠ α := by
  intro heq
  have hval := congrArg (fun β : G.Node ↦ (β i : ℕ)) heq
  simp only [shiftNeg_apply_same] at hval; omega

/-- Forward and backward neighbors in the same coordinate direction are distinct. -/
lemma shiftPos_ne_shiftNeg (G : RectGrid N) (α : G.Node) (i : Fin N)
    (hp : (α i : ℕ) + 1 < G.m i) (hn : 0 < (α i : ℕ)) :
    G.shiftPos α i hp ≠ G.shiftNeg α i hn := by
  intro heq
  have hval := congrArg (fun β : G.Node ↦ (β i : ℕ)) heq
  simp only [shiftPos_apply_same, shiftNeg_apply_same] at hval; omega

/-- Forward neighbors in distinct coordinate directions are distinct. -/
lemma shiftPos_ne_shiftPos_of_ne (G : RectGrid N) (α : G.Node) {i j : Fin N} (hij : i ≠ j)
    (hi : (α i : ℕ) + 1 < G.m i) (hj : (α j : ℕ) + 1 < G.m j) :
    G.shiftPos α i hi ≠ G.shiftPos α j hj := by
  intro heq
  have hval := congrArg (fun β : G.Node ↦ (β i : ℕ)) heq
  simp only [shiftPos_apply_same, shiftPos_apply_ne G α hj hij] at hval; omega

/-- Backward neighbors in distinct coordinate directions are distinct. -/
lemma shiftNeg_ne_shiftNeg_of_ne (G : RectGrid N) (α : G.Node) {i j : Fin N} (hij : i ≠ j)
    (hi : 0 < (α i : ℕ)) (hj : 0 < (α j : ℕ)) :
    G.shiftNeg α i hi ≠ G.shiftNeg α j hj := by
  intro heq
  have hval := congrArg (fun β : G.Node ↦ (β i : ℕ)) heq
  simp only [shiftNeg_apply_same, shiftNeg_apply_ne G α hj hij] at hval; omega

/-- Forward and backward neighbors in distinct coordinate directions are distinct. -/
lemma shiftPos_ne_shiftNeg_of_ne (G : RectGrid N) (α : G.Node) {i j : Fin N} (hij : i ≠ j)
    (hi : (α i : ℕ) + 1 < G.m i) (hj : 0 < (α j : ℕ)) :
    G.shiftPos α i hi ≠ G.shiftNeg α j hj := by
  intro heq
  have hval := congrArg (fun β : G.Node ↦ (β i : ℕ)) heq
  simp only [shiftPos_apply_same, shiftNeg_apply_ne G α hj hij] at hval; omega

/-- `shiftNeg` is a left inverse to `shiftPos` in the same coordinate direction. -/
@[simp, grind =]
lemma shiftNeg_shiftPos (G : RectGrid N) (α : G.Node) (i : Fin N) (hp : (α i : ℕ) + 1 < G.m i)
    (hn : 0 < (G.shiftPos α i hp i : ℕ)) :
    G.shiftNeg (G.shiftPos α i hp) i hn = α := by
  funext j
  by_cases hji : j = i
  · subst j; exact Fin.ext (by simp)
  · simp [hji]

/-- `shiftPos` is a left inverse to `shiftNeg` in the same coordinate direction. -/
@[simp, grind =]
lemma shiftPos_shiftNeg (G : RectGrid N) (α : G.Node) (i : Fin N) (hn : 0 < (α i : ℕ))
    (hp : (G.shiftNeg α i hn i : ℕ) + 1 < G.m i) :
    G.shiftPos (G.shiftNeg α i hn) i hp = α := by
  funext j
  by_cases hji : j = i
  · subst j; exact Fin.ext (by simp only [shiftPos_apply_same, shiftNeg_apply_same]; omega)
  · simp [hji]

/-- Coordinate formula for the physical point of a forward neighbor $\alpha + e_i$. -/
lemma point_shiftPos (G : RectGrid N) (α : G.Node) (i j : Fin N) (h : (α i : ℕ) + 1 < G.m i) :
    G.point (G.shiftPos α i h) j = G.point α j + if j = i then G.step i else 0 := by
  by_cases hji : j = i
  · subst j; simp only [point_apply, shiftPos_apply_same, ↓reduceIte]; push_cast; ring
  · simp [point_apply, hji]

/-- Coordinate formula for the physical point of a backward neighbor $\alpha - e_i$. -/
lemma point_shiftNeg (G : RectGrid N) (α : G.Node) (i j : Fin N) (h : 0 < (α i : ℕ)) :
    G.point (G.shiftNeg α i h) j = G.point α j - if j = i then G.step i else 0 := by
  by_cases hji : j = i
  · subst j
    simp only [point_apply, shiftNeg_apply_same, ↓reduceIte]
    rw [Nat.cast_sub (Nat.succ_le_of_lt h)]
    push_cast; ring
  · simp [point_apply, hji]

/-- Vector update formula for the physical point of a forward neighbor $\alpha + e_i$. -/
lemma point_shiftPos_eq_update (G : RectGrid N) (α : G.Node) (i : Fin N)
    (h : (α i : ℕ) + 1 < G.m i) :
    G.point (G.shiftPos α i h) = Function.update (G.point α) i (G.point α i + G.step i) := by
  funext j
  rw [G.point_shiftPos α i j h]
  by_cases hji : j = i
  · subst j; simp
  · simp [hji]

/-- Vector update formula for the physical point of a backward neighbor $\alpha - e_i$. -/
lemma point_shiftNeg_eq_update (G : RectGrid N) (α : G.Node) (i : Fin N) (h : 0 < (α i : ℕ)) :
    G.point (G.shiftNeg α i h) = Function.update (G.point α) i (G.point α i - G.step i) := by
  funext j
  rw [G.point_shiftNeg α i j h]
  by_cases hji : j = i
  · subst j; simp
  · simp [hji]

/-- Any forward neighbor of an interior node is an active node (interior or smooth boundary). -/
lemma isActive_shiftPos_of_isInterior (G : RectGrid N) {α : G.Node} (hα : G.IsInterior α)
    (i : Fin N) : G.IsActive (G.shiftPos α i (hα i).2) := by
  by_cases htop : (α i : ℕ) + 2 < G.m i
  · left
    intro j
    by_cases hji : j = i
    · subst j; simp only [shiftPos_apply_same]; omega
    · rw [G.shiftPos_apply_ne α (hα i).2 hji]; exact hα j
  · right
    have hi := (hα i).2
    refine ⟨i, Or.inr (by simp only [shiftPos_apply_same]; omega), fun j hj ↦ ?_⟩
    by_contra hji
    dsimp only at hj
    rw [G.shiftPos_apply_ne α (hα i).2 hji] at hj
    have hj_int := hα j; omega

/-- Any backward neighbor of an interior node is an active node (interior or smooth boundary). -/
lemma isActive_shiftNeg_of_isInterior (G : RectGrid N) {α : G.Node} (hα : G.IsInterior α)
    (i : Fin N) : G.IsActive (G.shiftNeg α i (hα i).1) := by
  by_cases hbot : 1 < (α i : ℕ)
  · left
    intro j
    by_cases hji : j = i
    · subst j; simp only [shiftNeg_apply_same]; have hi := (hα i).2; omega
    · rw [G.shiftNeg_apply_ne α (hα i).1 hji]; exact hα j
  · right
    have hi := (hα i).1
    refine ⟨i, Or.inl (by simp only [shiftNeg_apply_same]; omega), fun j hj ↦ ?_⟩
    by_contra hji
    dsimp only at hj
    rw [G.shiftNeg_apply_ne α (hα i).1 hji] at hj
    have hj_int := hα j; omega

/-- Any forward neighbor of a strict interior node is an interior node. -/
lemma isInterior_shiftPos_of_isStrictInterior (G : RectGrid N) {α : G.Node}
    (hα : G.IsStrictInterior α) (i : Fin N) :
    G.IsInterior (G.shiftPos α i (hα.isInterior i).2) := by
  intro j
  by_cases hji : j = i
  · subst j; simp only [shiftPos_apply_same]; have hi := hα i; omega
  · rw [G.shiftPos_apply_ne α (hα.isInterior i).2 hji]; exact hα.isInterior j

/-- Any backward neighbor of a strict interior node is an interior node. -/
lemma isInterior_shiftNeg_of_isStrictInterior (G : RectGrid N) {α : G.Node}
    (hα : G.IsStrictInterior α) (i : Fin N) :
    G.IsInterior (G.shiftNeg α i (hα.isInterior i).1) := by
  intro j
  by_cases hji : j = i
  · subst j; simp only [shiftNeg_apply_same]; have hi := hα i; omega
  · rw [G.shiftNeg_apply_ne α (hα.isInterior i).1 hji]; exact hα.isInterior j

/-- An interior node belongs to the strict interior subgrid $\mathring{\mathcal{T}}_h$ if and only
if all of its immediate axial neighbors are interior nodes. -/
lemma isStrictInterior_iff_neighbors_isInterior (G : RectGrid N) {α : G.Node}
    (hα : G.IsInterior α) :
    G.IsStrictInterior α ↔
      ∀ i : Fin N, G.IsInterior (G.shiftPos α i (hα i).2) ∧
        G.IsInterior (G.shiftNeg α i (hα i).1) := by
  constructor
  · intro h i
    exact ⟨G.isInterior_shiftPos_of_isStrictInterior h i,
      G.isInterior_shiftNeg_of_isStrictInterior h i⟩
  · intro h i
    have hp := (h i).1 i
    have hn := (h i).2 i
    simp only [shiftPos_apply_same] at hp
    simp only [shiftNeg_apply_same] at hn
    omega

/-- Stepping inward from a smooth boundary node on a lower face yields an interior node. -/
lemma isInterior_shiftPos_of_isSmoothBoundary_left (G : RectGrid N) {α : G.Node}
    (hα : G.IsSmoothBoundary α) {i : Fin N} (hi : (α i : ℕ) = 0) :
    G.IsInterior (G.shiftPos α i (G.succ_lt_m_of_eq_zero hi)) := by
  intro j
  by_cases hji : j = i
  · subst j; simp only [shiftPos_apply_same]; have hm := G.four_le_m i; omega
  · rw [G.shiftPos_apply_ne α (G.succ_lt_m_of_eq_zero hi) hji]
    exact hα.interior_of_ne (Or.inl hi) hji

/-- Stepping inward from a smooth boundary node on an upper face yields an interior node. -/
lemma isInterior_shiftNeg_of_isSmoothBoundary_right (G : RectGrid N) {α : G.Node}
    (hα : G.IsSmoothBoundary α) {i : Fin N} (hi : (α i : ℕ) + 1 = G.m i) :
    G.IsInterior (G.shiftNeg α i (G.pos_of_succ_eq_m hi)) := by
  intro j
  by_cases hji : j = i
  · subst j; simp only [shiftNeg_apply_same]; have hm := G.four_le_m i; omega
  · rw [G.shiftNeg_apply_ne α (G.pos_of_succ_eq_m hi) hji]
    exact hα.interior_of_ne (Or.inr hi) hji

end NeighborShifts

section DiscreteOperators

variable {N : ℕ}

/-- Discrete forward difference operator $\delta^+_{x_i, h_i} u_h(x_\alpha)$ for a grid function
$u : \mathrm{Node}(G) \to \mathbb{R}$, totalized to `0` on the upper face where $\alpha + e_i$ is
out of bounds. -/
noncomputable def fwdDiff (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) : ℝ :=
  if h : (α i : ℕ) + 1 < G.m i then (u (G.shiftPos α i h) - u α) / G.step i else 0

lemma fwdDiff_def (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.fwdDiff u i α =
      if h : (α i : ℕ) + 1 < G.m i then (u (G.shiftPos α i h) - u α) / G.step i else 0 := rfl

/-- Evaluation of `fwdDiff` when the forward neighbor exists. -/
lemma fwdDiff_of_lt (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node)
    (h : (α i : ℕ) + 1 < G.m i) :
    G.fwdDiff u i α = (u (G.shiftPos α i h) - u α) / G.step i := by
  simp [fwdDiff_def, h]

/-- `fwdDiff` vanishes by convention on the upper face `(α i : ℕ) + 1 = G.m i`. -/
lemma fwdDiff_of_last (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node)
    (h : (α i : ℕ) + 1 = G.m i) : G.fwdDiff u i α = 0 := by
  have hnot : ¬ (α i : ℕ) + 1 < G.m i := by omega
  simp [fwdDiff_def, hnot]

/-- Discrete backward difference operator $\delta^-_{x_i, h_i} u_h(x_\alpha)$ for a grid function
$u : \mathrm{Node}(G) \to \mathbb{R}$, totalized to `0` on the lower face where $\alpha - e_i$ is
out of bounds. -/
noncomputable def bwdDiff (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) : ℝ :=
  if h : 0 < (α i : ℕ) then (u α - u (G.shiftNeg α i h)) / G.step i else 0

lemma bwdDiff_def (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.bwdDiff u i α =
      if h : 0 < (α i : ℕ) then (u α - u (G.shiftNeg α i h)) / G.step i else 0 := rfl

/-- Evaluation of `bwdDiff` when the backward neighbor exists. -/
lemma bwdDiff_of_pos (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node)
    (h : 0 < (α i : ℕ)) :
    G.bwdDiff u i α = (u α - u (G.shiftNeg α i h)) / G.step i := by
  simp [bwdDiff_def, h]

/-- `bwdDiff` vanishes by convention on the lower face `(α i : ℕ) = 0`. -/
lemma bwdDiff_of_zero (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node)
    (h : (α i : ℕ) = 0) : G.bwdDiff u i α = 0 := by
  have hnot : ¬ 0 < (α i : ℕ) := by omega
  simp [bwdDiff_def, hnot]

/-- Discrete central difference operator
$\delta_{x_i, h_i} u_h(x_\alpha) = (\delta^+_{x_i, h_i} u_h(x_\alpha) +
\delta^-_{x_i, h_i} u_h(x_\alpha)) / 2$. -/
noncomputable def centDiff (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) : ℝ :=
  (G.fwdDiff u i α + G.bwdDiff u i α) / 2

lemma centDiff_def (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.centDiff u i α = (G.fwdDiff u i α + G.bwdDiff u i α) / 2 := rfl

/-- Symmetric form of `centDiff` whenever coordinate $i$ is strictly interior. -/
lemma centDiff_of_interior (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node)
    (h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i) :
    G.centDiff u i α = (u (G.shiftPos α i h.2) - u (G.shiftNeg α i h.1)) / (2 * G.step i) := by
  rw [centDiff_def, G.fwdDiff_of_lt u i α h.2, G.bwdDiff_of_pos u i α h.1]
  have hs : G.step i ≠ 0 := G.step_ne_zero i
  field_simp [hs]; ring

/-- Second-order central difference operator $\delta^2_{x_i, h_i} u_h(x_\alpha)$ for a grid function
$u : \mathrm{Node}(G) \to \mathbb{R}$, totalized to `0` when coordinate $i$ lies on a face. -/
noncomputable def secondDiff (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) : ℝ :=
  if h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i then
    (u (G.shiftPos α i h.2) - 2 * u α + u (G.shiftNeg α i h.1)) / G.step i ^ 2
  else 0

lemma secondDiff_def (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.secondDiff u i α =
      if h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i then
        (u (G.shiftPos α i h.2) - 2 * u α + u (G.shiftNeg α i h.1)) / G.step i ^ 2
      else 0 := rfl

/-- Evaluation of `secondDiff` whenever coordinate $i$ is strictly interior. -/
lemma secondDiff_of_interior (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node)
    (h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i) :
    G.secondDiff u i α =
      (u (G.shiftPos α i h.2) - 2 * u α + u (G.shiftNeg α i h.1)) / G.step i ^ 2 := by
  simp [secondDiff_def, h]

/-- `secondDiff` vanishes by convention when coordinate $i$ lies on a face. -/
lemma secondDiff_of_not_interior (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node)
    (h : ¬ (0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i)) : G.secondDiff u i α = 0 := by
  simp [secondDiff_def, h]

/-- Expression of `secondDiff` as the difference of forward and backward differences divided by
$h_i$. -/
lemma secondDiff_eq_sub_div_step_of_interior (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N)
    (α : G.Node) (h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i) :
    G.secondDiff u i α = (G.fwdDiff u i α - G.bwdDiff u i α) / G.step i := by
  rw [G.secondDiff_of_interior u i α h, G.fwdDiff_of_lt u i α h.2, G.bwdDiff_of_pos u i α h.1]
  have hs : G.step i ≠ 0 := G.step_ne_zero i
  field_simp [hs]; ring

/-- On an interior coordinate, `secondDiff` equals the forward difference of the backward
difference. -/
lemma secondDiff_eq_fwdDiff_bwdDiff_of_interior (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N)
    (α : G.Node) (h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i) :
    G.secondDiff u i α = G.fwdDiff (G.bwdDiff u i) i α := by
  rw [G.secondDiff_eq_sub_div_step_of_interior u i α h,
    G.fwdDiff_of_lt (G.bwdDiff u i) i α h.2]
  have hpos : 0 < (G.shiftPos α i h.2 i : ℕ) := by simp only [shiftPos_apply_same]; omega
  rw [G.bwdDiff_of_pos u i (G.shiftPos α i h.2) hpos, G.shiftNeg_shiftPos α i h.2 hpos,
    G.fwdDiff_of_lt u i α h.2]

/-- On an interior coordinate, `secondDiff` equals the backward difference of the forward
difference. -/
lemma secondDiff_eq_bwdDiff_fwdDiff_of_interior (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N)
    (α : G.Node) (h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i) :
    G.secondDiff u i α = G.bwdDiff (G.fwdDiff u i) i α := by
  rw [G.secondDiff_eq_sub_div_step_of_interior u i α h,
    G.bwdDiff_of_pos (G.fwdDiff u i) i α h.1]
  have hlt : (G.shiftNeg α i h.1 i : ℕ) + 1 < G.m i := by simp only [shiftNeg_apply_same]; omega
  rw [G.fwdDiff_of_lt u i (G.shiftNeg α i h.1) hlt, G.shiftPos_shiftNeg α i h.1 hlt,
    G.bwdDiff_of_pos u i α h.1]

/-- Second-order discrete Laplacian $\Delta_h u_h(x_\alpha) = \sum_{i=1}^N
\delta^2_{x_i, h_i} u_h(x_\alpha)$. -/
noncomputable def laplacian (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) : ℝ :=
  ∑ i : Fin N, G.secondDiff u i α

lemma laplacian_def (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) :
    G.laplacian u α = ∑ i : Fin N, G.secondDiff u i α := rfl

/-- Explicit stencil expansion of the discrete Laplacian at an interior node. -/
lemma laplacian_of_isInterior (G : RectGrid N) (u : G.Node → ℝ) {α : G.Node}
    (hα : G.IsInterior α) :
    G.laplacian u α =
      ∑ i : Fin N,
        (u (G.shiftPos α i (hα i).2) - 2 * u α + u (G.shiftNeg α i (hα i).1)) / G.step i ^ 2 := by
  rw [laplacian_def]
  exact Finset.sum_congr rfl fun i _ ↦ G.secondDiff_of_interior u i α (hα i)

/-- One-sided discrete gradient component $[\nabla_h^* u_h(x_\alpha)]_i$ used to form the discrete
outward normal derivative without sampling outside $\overline{\Omega}$. -/
noncomputable def normalGrad (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) (i : Fin N) : ℝ :=
  if G.outwardSign α i < 0 then G.fwdDiff u i α
  else if 0 < G.outwardSign α i then G.bwdDiff u i α
  else G.centDiff u i α

lemma normalGrad_def (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) (i : Fin N) :
    G.normalGrad u α i =
      if G.outwardSign α i < 0 then G.fwdDiff u i α
      else if 0 < G.outwardSign α i then G.bwdDiff u i α
      else G.centDiff u i α := rfl

/-- On a lower face `(α i : ℕ) = 0`, `normalGrad` selects the forward difference. -/
lemma normalGrad_of_zero (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) (i : Fin N)
    (h : (α i : ℕ) = 0) : G.normalGrad u α i = G.fwdDiff u i α := by
  rw [normalGrad_def, G.outwardSign_of_zero α i h]; simp

/-- On an upper face `(α i : ℕ) + 1 = G.m i`, `normalGrad` selects the backward difference. -/
lemma normalGrad_of_last (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) (i : Fin N)
    (h : (α i : ℕ) + 1 = G.m i) : G.normalGrad u α i = G.bwdDiff u i α := by
  rw [normalGrad_def, G.outwardSign_of_last α i h]; simp

/-- In an interior coordinate, `normalGrad` selects the central difference. -/
lemma normalGrad_of_interior (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) (i : Fin N)
    (h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i) : G.normalGrad u α i = G.centDiff u i α := by
  rw [normalGrad_def, G.outwardSign_of_interior α i h]; simp

/-- Discrete outward normal derivative
$\nabla_h^* u_h(x_\alpha) \cdot \widehat{n}(x_\alpha) =
\sum_{i=1}^N [\nabla_h^* u_h(x_\alpha)]_i \widehat{n}_i(x_\alpha)$. -/
noncomputable def normalDeriv (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) : ℝ :=
  ∑ i : Fin N, G.normalGrad u α i * G.outwardSign α i

lemma normalDeriv_def (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) :
    G.normalDeriv u α = ∑ i : Fin N, G.normalGrad u α i * G.outwardSign α i := rfl

/-- At any interior node, `normalDeriv` evaluates to `0` since all `outwardSign` components
vanish. -/
lemma normalDeriv_of_isInterior (G : RectGrid N) (u : G.Node → ℝ) {α : G.Node}
    (hα : G.IsInterior α) : G.normalDeriv u α = 0 := by
  rw [normalDeriv_def]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [G.outwardSign_of_interior α i (hα i), mul_zero]

/-- At a smooth boundary node on the lower face `(α i : ℕ) = 0`, the discrete outward normal
derivative equals `-G.fwdDiff u i α`. -/
lemma normalDeriv_eq_neg_fwdDiff (G : RectGrid N) (u : G.Node → ℝ) {α : G.Node}
    (hα : G.IsSmoothBoundary α) {i : Fin N} (hi : (α i : ℕ) = 0) :
    G.normalDeriv u α = -G.fwdDiff u i α := by
  rw [normalDeriv_def, Finset.sum_eq_single i]
  · rw [G.normalGrad_of_zero u α i hi, G.outwardSign_of_zero α i hi]; ring
  · intro j _ hji
    rw [G.outwardSign_of_interior α j (hα.interior_of_ne (Or.inl hi) hji), mul_zero]
  · exact fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem

/-- At a smooth boundary node on the upper face `(α i : ℕ) + 1 = G.m i`, the discrete outward
normal derivative equals `G.bwdDiff u i α`. -/
lemma normalDeriv_eq_bwdDiff (G : RectGrid N) (u : G.Node → ℝ) {α : G.Node}
    (hα : G.IsSmoothBoundary α) {i : Fin N} (hi : (α i : ℕ) + 1 = G.m i) :
    G.normalDeriv u α = G.bwdDiff u i α := by
  rw [normalDeriv_def, Finset.sum_eq_single i]
  · rw [G.normalGrad_of_last u α i hi, G.outwardSign_of_last α i hi, mul_one]
  · intro j _ hji
    rw [G.outwardSign_of_interior α j (hα.interior_of_ne (Or.inr hi) hji), mul_zero]
  · exact fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem

/-- Explicit two-point quotient formula for `normalDeriv` at a smooth boundary node on a lower
face. -/
lemma normalDeriv_eq_sub_div_step_left (G : RectGrid N) (u : G.Node → ℝ) {α : G.Node}
    (hα : G.IsSmoothBoundary α) {i : Fin N} (hi : (α i : ℕ) = 0) :
    G.normalDeriv u α = (u α - u (G.shiftPos α i (G.succ_lt_m_of_eq_zero hi))) / G.step i := by
  rw [G.normalDeriv_eq_neg_fwdDiff u hα hi, G.fwdDiff_of_lt u i α (G.succ_lt_m_of_eq_zero hi)]
  ring

/-- Explicit two-point quotient formula for `normalDeriv` at a smooth boundary node on an upper
face. -/
lemma normalDeriv_eq_sub_div_step_right (G : RectGrid N) (u : G.Node → ℝ) {α : G.Node}
    (hα : G.IsSmoothBoundary α) {i : Fin N} (hi : (α i : ℕ) + 1 = G.m i) :
    G.normalDeriv u α = (u α - u (G.shiftNeg α i (G.pos_of_succ_eq_m hi))) / G.step i := by
  rw [G.normalDeriv_eq_bwdDiff u hα hi, G.bwdDiff_of_pos u i α (G.pos_of_succ_eq_m hi)]

end DiscreteOperators

section Linearity

variable {N : ℕ}

@[simp]
lemma fwdDiff_zero (G : RectGrid N) (i : Fin N) (α : G.Node) : G.fwdDiff 0 i α = 0 := by
  simp [fwdDiff_def]

lemma fwdDiff_add (G : RectGrid N) (u v : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.fwdDiff (u + v) i α = G.fwdDiff u i α + G.fwdDiff v i α := by
  simp only [fwdDiff_def, Pi.add_apply]; split_ifs <;> ring

lemma fwdDiff_neg (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.fwdDiff (-u) i α = -G.fwdDiff u i α := by
  simp only [fwdDiff_def, Pi.neg_apply]; split_ifs <;> ring

lemma fwdDiff_sub (G : RectGrid N) (u v : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.fwdDiff (u - v) i α = G.fwdDiff u i α - G.fwdDiff v i α := by
  simp only [fwdDiff_def, Pi.sub_apply]; split_ifs <;> ring

lemma fwdDiff_smul (G : RectGrid N) (c : ℝ) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.fwdDiff (c • u) i α = c * G.fwdDiff u i α := by
  simp only [fwdDiff_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp]
lemma fwdDiff_const (G : RectGrid N) (c : ℝ) (i : Fin N) (α : G.Node) :
    G.fwdDiff (fun _ ↦ c) i α = 0 := by
  simp [fwdDiff_def]

@[simp]
lemma bwdDiff_zero (G : RectGrid N) (i : Fin N) (α : G.Node) : G.bwdDiff 0 i α = 0 := by
  simp [bwdDiff_def]

lemma bwdDiff_add (G : RectGrid N) (u v : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.bwdDiff (u + v) i α = G.bwdDiff u i α + G.bwdDiff v i α := by
  simp only [bwdDiff_def, Pi.add_apply]; split_ifs <;> ring

lemma bwdDiff_neg (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.bwdDiff (-u) i α = -G.bwdDiff u i α := by
  simp only [bwdDiff_def, Pi.neg_apply]; split_ifs <;> ring

lemma bwdDiff_sub (G : RectGrid N) (u v : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.bwdDiff (u - v) i α = G.bwdDiff u i α - G.bwdDiff v i α := by
  simp only [bwdDiff_def, Pi.sub_apply]; split_ifs <;> ring

lemma bwdDiff_smul (G : RectGrid N) (c : ℝ) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.bwdDiff (c • u) i α = c * G.bwdDiff u i α := by
  simp only [bwdDiff_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp]
lemma bwdDiff_const (G : RectGrid N) (c : ℝ) (i : Fin N) (α : G.Node) :
    G.bwdDiff (fun _ ↦ c) i α = 0 := by
  simp [bwdDiff_def]

@[simp]
lemma centDiff_zero (G : RectGrid N) (i : Fin N) (α : G.Node) : G.centDiff 0 i α = 0 := by
  simp [centDiff_def]

lemma centDiff_add (G : RectGrid N) (u v : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.centDiff (u + v) i α = G.centDiff u i α + G.centDiff v i α := by
  rw [centDiff_def, centDiff_def, centDiff_def, G.fwdDiff_add, G.bwdDiff_add]; ring

lemma centDiff_neg (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.centDiff (-u) i α = -G.centDiff u i α := by
  rw [centDiff_def, centDiff_def, G.fwdDiff_neg, G.bwdDiff_neg]; ring

lemma centDiff_sub (G : RectGrid N) (u v : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.centDiff (u - v) i α = G.centDiff u i α - G.centDiff v i α := by
  rw [centDiff_def, centDiff_def, centDiff_def, G.fwdDiff_sub, G.bwdDiff_sub]; ring

lemma centDiff_smul (G : RectGrid N) (c : ℝ) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.centDiff (c • u) i α = c * G.centDiff u i α := by
  rw [centDiff_def, centDiff_def, G.fwdDiff_smul, G.bwdDiff_smul]; ring

@[simp]
lemma centDiff_const (G : RectGrid N) (c : ℝ) (i : Fin N) (α : G.Node) :
    G.centDiff (fun _ ↦ c) i α = 0 := by
  simp [centDiff_def]

@[simp]
lemma secondDiff_zero (G : RectGrid N) (i : Fin N) (α : G.Node) : G.secondDiff 0 i α = 0 := by
  simp [secondDiff_def]

lemma secondDiff_add (G : RectGrid N) (u v : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.secondDiff (u + v) i α = G.secondDiff u i α + G.secondDiff v i α := by
  simp only [secondDiff_def, Pi.add_apply]; split_ifs <;> ring

lemma secondDiff_neg (G : RectGrid N) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.secondDiff (-u) i α = -G.secondDiff u i α := by
  simp only [secondDiff_def, Pi.neg_apply]; split_ifs <;> ring

lemma secondDiff_sub (G : RectGrid N) (u v : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.secondDiff (u - v) i α = G.secondDiff u i α - G.secondDiff v i α := by
  simp only [secondDiff_def, Pi.sub_apply]; split_ifs <;> ring

lemma secondDiff_smul (G : RectGrid N) (c : ℝ) (u : G.Node → ℝ) (i : Fin N) (α : G.Node) :
    G.secondDiff (c • u) i α = c * G.secondDiff u i α := by
  simp only [secondDiff_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp]
lemma secondDiff_const (G : RectGrid N) (c : ℝ) (i : Fin N) (α : G.Node) :
    G.secondDiff (fun _ ↦ c) i α = 0 := by
  simp only [secondDiff_def]; split_ifs <;> ring

@[simp]
lemma laplacian_zero (G : RectGrid N) (α : G.Node) : G.laplacian 0 α = 0 := by
  simp [laplacian_def]

lemma laplacian_add (G : RectGrid N) (u v : G.Node → ℝ) (α : G.Node) :
    G.laplacian (u + v) α = G.laplacian u α + G.laplacian v α := by
  simp only [laplacian_def, G.secondDiff_add, Finset.sum_add_distrib]

lemma laplacian_neg (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) :
    G.laplacian (-u) α = -G.laplacian u α := by
  simp only [laplacian_def, G.secondDiff_neg, Finset.sum_neg_distrib]

lemma laplacian_sub (G : RectGrid N) (u v : G.Node → ℝ) (α : G.Node) :
    G.laplacian (u - v) α = G.laplacian u α - G.laplacian v α := by
  simp only [laplacian_def, G.secondDiff_sub, Finset.sum_sub_distrib]

lemma laplacian_smul (G : RectGrid N) (c : ℝ) (u : G.Node → ℝ) (α : G.Node) :
    G.laplacian (c • u) α = c * G.laplacian u α := by
  simp only [laplacian_def, G.secondDiff_smul, Finset.mul_sum]

@[simp]
lemma laplacian_const (G : RectGrid N) (c : ℝ) (α : G.Node) :
    G.laplacian (fun _ ↦ c) α = 0 := by
  simp [laplacian_def]

@[simp]
lemma normalGrad_zero (G : RectGrid N) (α : G.Node) (i : Fin N) : G.normalGrad 0 α i = 0 := by
  simp [normalGrad_def]

lemma normalGrad_add (G : RectGrid N) (u v : G.Node → ℝ) (α : G.Node) (i : Fin N) :
    G.normalGrad (u + v) α i = G.normalGrad u α i + G.normalGrad v α i := by
  simp only [normalGrad_def]
  split_ifs
  · exact G.fwdDiff_add u v i α
  · exact G.bwdDiff_add u v i α
  · exact G.centDiff_add u v i α

lemma normalGrad_neg (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) (i : Fin N) :
    G.normalGrad (-u) α i = -G.normalGrad u α i := by
  simp only [normalGrad_def]
  split_ifs
  · exact G.fwdDiff_neg u i α
  · exact G.bwdDiff_neg u i α
  · exact G.centDiff_neg u i α

lemma normalGrad_sub (G : RectGrid N) (u v : G.Node → ℝ) (α : G.Node) (i : Fin N) :
    G.normalGrad (u - v) α i = G.normalGrad u α i - G.normalGrad v α i := by
  simp only [normalGrad_def]
  split_ifs
  · exact G.fwdDiff_sub u v i α
  · exact G.bwdDiff_sub u v i α
  · exact G.centDiff_sub u v i α

lemma normalGrad_smul (G : RectGrid N) (c : ℝ) (u : G.Node → ℝ) (α : G.Node) (i : Fin N) :
    G.normalGrad (c • u) α i = c * G.normalGrad u α i := by
  simp only [normalGrad_def]
  split_ifs
  · exact G.fwdDiff_smul c u i α
  · exact G.bwdDiff_smul c u i α
  · exact G.centDiff_smul c u i α

@[simp]
lemma normalGrad_const (G : RectGrid N) (c : ℝ) (α : G.Node) (i : Fin N) :
    G.normalGrad (fun _ ↦ c) α i = 0 := by
  simp [normalGrad_def]

@[simp]
lemma normalDeriv_zero (G : RectGrid N) (α : G.Node) : G.normalDeriv 0 α = 0 := by
  simp [normalDeriv_def]

lemma normalDeriv_add (G : RectGrid N) (u v : G.Node → ℝ) (α : G.Node) :
    G.normalDeriv (u + v) α = G.normalDeriv u α + G.normalDeriv v α := by
  simp only [normalDeriv_def, G.normalGrad_add, add_mul, Finset.sum_add_distrib]

lemma normalDeriv_neg (G : RectGrid N) (u : G.Node → ℝ) (α : G.Node) :
    G.normalDeriv (-u) α = -G.normalDeriv u α := by
  simp only [normalDeriv_def, G.normalGrad_neg, neg_mul, Finset.sum_neg_distrib]

lemma normalDeriv_sub (G : RectGrid N) (u v : G.Node → ℝ) (α : G.Node) :
    G.normalDeriv (u - v) α = G.normalDeriv u α - G.normalDeriv v α := by
  simp only [normalDeriv_def, G.normalGrad_sub, sub_mul, Finset.sum_sub_distrib]

lemma normalDeriv_smul (G : RectGrid N) (c : ℝ) (u : G.Node → ℝ) (α : G.Node) :
    G.normalDeriv (c • u) α = c * G.normalDeriv u α := by
  simp only [normalDeriv_def, G.normalGrad_smul, mul_assoc, Finset.mul_sum]

@[simp]
lemma normalDeriv_const (G : RectGrid N) (c : ℝ) (α : G.Node) :
    G.normalDeriv (fun _ ↦ c) α = 0 := by
  simp [normalDeriv_def]

/-- At an interior node, the discrete Laplacian depends only on values on active nodes. -/
lemma laplacian_congr_of_eqOn_isActive (G : RectGrid N) {u v : G.Node → ℝ}
    (huv : ∀ β, G.IsActive β → u β = v β) {α : G.Node} (hα : G.IsInterior α) :
    G.laplacian u α = G.laplacian v α := by
  rw [G.laplacian_of_isInterior u hα, G.laplacian_of_isInterior v hα]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [huv α (Or.inl hα), huv _ (G.isActive_shiftPos_of_isInterior hα i),
    huv _ (G.isActive_shiftNeg_of_isInterior hα i)]

/-- At a smooth boundary node, the discrete outward normal derivative depends only on values on
active nodes. -/
lemma normalDeriv_congr_of_eqOn_isActive (G : RectGrid N) {u v : G.Node → ℝ}
    (huv : ∀ β, G.IsActive β → u β = v β) {α : G.Node} (hα : G.IsSmoothBoundary α) :
    G.normalDeriv u α = G.normalDeriv v α := by
  have ⟨i, hi, _⟩ := hα
  rcases hi with hi | hi
  · rw [G.normalDeriv_eq_sub_div_step_left u hα hi, G.normalDeriv_eq_sub_div_step_left v hα hi,
      huv α (Or.inr hα),
      huv _ (Or.inl (G.isInterior_shiftPos_of_isSmoothBoundary_left hα hi))]
  · rw [G.normalDeriv_eq_sub_div_step_right u hα hi, G.normalDeriv_eq_sub_div_step_right v hα hi,
      huv α (Or.inr hα),
      huv _ (Or.inl (G.isInterior_shiftNeg_of_isSmoothBoundary_right hα hi))]

end Linearity

section ContinuousAgreement

variable {N : ℕ}

/-- The grid forward difference of a sampled function agrees with `fwdDiffCont` wherever the
forward neighbor exists. -/
lemma fwdDiff_comp_point (G : RectGrid N) (u : (Fin N → ℝ) → ℝ) (i : Fin N) (α : G.Node)
    (h : (α i : ℕ) + 1 < G.m i) :
    G.fwdDiff (fun β ↦ u (G.point β)) i α = fwdDiffCont u i (G.step i) (G.point α) := by
  rw [G.fwdDiff_of_lt _ i α h, fwdDiffCont_def, G.point_shiftPos_eq_update α i h]

/-- The grid backward difference of a sampled function agrees with `bwdDiffCont` wherever the
backward neighbor exists. -/
lemma bwdDiff_comp_point (G : RectGrid N) (u : (Fin N → ℝ) → ℝ) (i : Fin N) (α : G.Node)
    (h : 0 < (α i : ℕ)) :
    G.bwdDiff (fun β ↦ u (G.point β)) i α = bwdDiffCont u i (G.step i) (G.point α) := by
  rw [G.bwdDiff_of_pos _ i α h, bwdDiffCont_def, G.point_shiftNeg_eq_update α i h]

/-- The grid central difference of a sampled function agrees with `centDiffCont` whenever
coordinate $i$ is strictly interior. -/
lemma centDiff_comp_point (G : RectGrid N) (u : (Fin N → ℝ) → ℝ) (i : Fin N) (α : G.Node)
    (h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i) :
    G.centDiff (fun β ↦ u (G.point β)) i α = centDiffCont u i (G.step i) (G.point α) := by
  rw [centDiff_def, centDiffCont_def, G.fwdDiff_comp_point u i α h.2,
    G.bwdDiff_comp_point u i α h.1]

/-- The grid second difference of a sampled function agrees with `secondDiffCont` whenever
coordinate $i$ is strictly interior. -/
lemma secondDiff_comp_point (G : RectGrid N) (u : (Fin N → ℝ) → ℝ) (i : Fin N) (α : G.Node)
    (h : 0 < (α i : ℕ) ∧ (α i : ℕ) + 1 < G.m i) :
    G.secondDiff (fun β ↦ u (G.point β)) i α = secondDiffCont u i (G.step i) (G.point α) := by
  rw [G.secondDiff_of_interior _ i α h, secondDiffCont_def,
    G.point_shiftPos_eq_update α i h.2, G.point_shiftNeg_eq_update α i h.1]

/-- The discrete Laplacian of a sampled function agrees with `laplacianCont` at every interior
node. -/
lemma laplacian_comp_point (G : RectGrid N) (u : (Fin N → ℝ) → ℝ) {α : G.Node}
    (hα : G.IsInterior α) :
    G.laplacian (fun β ↦ u (G.point β)) α = laplacianCont u G.step (G.point α) := by
  rw [laplacian_def, laplacianCont_def]
  exact Finset.sum_congr rfl fun i _ ↦ G.secondDiff_comp_point u i α (hα i)

end ContinuousAgreement

end RectGrid

section UnitInterval

/-- Concrete one-dimensional uniform rectangular grid on the unit interval $(0, 1)$ with $m \ge 4$
nodes. -/
def unitIntervalGrid (m : ℕ) (hm : 4 ≤ m) : RectGrid 1 where
  a := fun _ ↦ 0
  b := fun _ ↦ 1
  ab_lt := fun _ ↦ zero_lt_one
  m := fun _ ↦ m
  four_le_m := fun _ ↦ hm

@[simp]
lemma unitIntervalGrid_a (m : ℕ) (hm : 4 ≤ m) (i : Fin 1) : (unitIntervalGrid m hm).a i = 0 := rfl

@[simp]
lemma unitIntervalGrid_b (m : ℕ) (hm : 4 ≤ m) (i : Fin 1) : (unitIntervalGrid m hm).b i = 1 := rfl

@[simp]
lemma unitIntervalGrid_m (m : ℕ) (hm : 4 ≤ m) (i : Fin 1) : (unitIntervalGrid m hm).m i = m := rfl

/-- Mesh spacing of `unitIntervalGrid` is `1 / (m - 1)`. -/
lemma unitIntervalGrid_step (m : ℕ) (hm : 4 ≤ m) (i : Fin 1) :
    (unitIntervalGrid m hm).step i = 1 / ((m : ℝ) - 1) := by
  simp [RectGrid.step_def]

/-- Minimum mesh spacing of `unitIntervalGrid` is `1 / (m - 1)`. -/
lemma unitIntervalGrid_hMin (m : ℕ) (hm : 4 ≤ m) :
    (unitIntervalGrid m hm).hMin = 1 / ((m : ℝ) - 1) := by
  obtain ⟨i, hi⟩ := (unitIntervalGrid m hm).exists_step_eq_hMin
  rw [← hi, unitIntervalGrid_step]

/-- Maximum mesh spacing of `unitIntervalGrid` is `1 / (m - 1)`. -/
lemma unitIntervalGrid_hMax (m : ℕ) (hm : 4 ≤ m) :
    (unitIntervalGrid m hm).hMax = 1 / ((m : ℝ) - 1) := by
  obtain ⟨i, hi⟩ := (unitIntervalGrid m hm).exists_step_eq_hMax
  rw [← hi, unitIntervalGrid_step]

/-- Physical grid point formula for `unitIntervalGrid`. -/
lemma unitIntervalGrid_point (m : ℕ) (hm : 4 ≤ m) (α : (unitIntervalGrid m hm).Node) (i : Fin 1) :
    (unitIntervalGrid m hm).point α i = ((α i : ℕ) : ℝ) / ((m : ℝ) - 1) := by
  rw [RectGrid.point_apply, unitIntervalGrid_a, unitIntervalGrid_step, zero_add, mul_one_div]

/-- Total node count of `unitIntervalGrid` is `m`. -/
lemma unitIntervalGrid_cardNodes (m : ℕ) (hm : 4 ≤ m) :
    (unitIntervalGrid m hm).cardNodes = m := by
  simp [RectGrid.cardNodes_def]

end UnitInterval

end Papers.arxiv_2509_08990
