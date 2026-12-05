module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Liu, Xiongbo Zheng, Xiaole Li, Mingze
   Ji, "A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption
   via Integral Method with Variational Limit", arXiv:2507.06551,
   https://arxiv.org/abs/2507.06551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_06551.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Dirichlet Boundary Treatments, Isotherm Regularization, and Numerical Examples

Section 2 isotherm verification (`(H1)`/`(H4)`), Section 3.3.2 Dirichlet schemes (`HOS1-D` and
`HOS2-D`) with quantitative $O(h^4)$ consistency bounds, Crank–Nicolson time stepping, regularized
Freundlich sorption `phiEps`, error norms, and Section 5 Examples 1–6.

## Formalization Notes

* **Erratum #5 (`hos2dStagDiffCellToNodeHat`, `Manuscript.tex:793-797`)**: For $\lambda = 0$, the
  interior stencil $\delta Z_i$ requires $2 \le i \le J - 2$ (not $1 \le i \le J - 2$), and the
  left-boundary formula approximates $Z_x$ at node $x_1$ (`i = 1`), not `i = 0`. Both
  `hos2dStagDiffCellToNodeHat` and its $O(h^4)$ bound use `i = 1` and `2 ≤ i ≤ J - 2`.
* `Manuscript.tex:711` writes $c_x = z/D$ instead of $-z/D = c_x$; discrete equations
  (`Manuscript.tex:764, 803`) use the consistent sign $\delta C + \hat{\mathcal{A}}(Z/D) = 0$.
-/

public section

namespace Papers.arxiv_2507_06551

open scoped BigOperators

/-! ### 1. Dirichlet Boundary Stencil Weights and Moment-Matching Uniqueness -/

section DirichletWeights

/-- Left-boundary averaging weights $(l_1, l_2, l_3, l_4)$ on `{1/2, 3/2, 5/2, 7/2}` for
`HOS1-D` and `HOS2-D` (`Manuscript.tex:736`). -/
noncomputable def hos1dL (m : ℝ) : Fin 4 → ℝ :=
  ![(6 + m ^ 2) / 6, -5 * m ^ 2 / 12, m ^ 2 / 3, -m ^ 2 / 12]
theorem hos1dL_def (m : ℝ) :
    hos1dL m = ![(6 + m ^ 2) / 6, -5 * m ^ 2 / 12, m ^ 2 / 3, -m ^ 2 / 12] := by rfl
@[simp, grind =] theorem hos1dL_apply (m : ℝ) (j : Fin 4) :
    hos1dL m j = ![(6 + m ^ 2) / 6, -5 * m ^ 2 / 12, m ^ 2 / 3, -m ^ 2 / 12] j := by rfl

/-- Left-boundary node-centered derivative weights $(k_0, k_1, k_2, k_3, k_4)$ centered at $x_1$
for `HOS1-D` (`Manuscript.tex:737`). -/
noncomputable def hos1dK (m : ℝ) : Fin 5 → ℝ :=
  ![(-2 - m ^ 2) / 8, 5 * (-2 + m ^ 2) / 12, (3 - m ^ 2) / 2, (-2 + m ^ 2) / 4, (2 - m ^ 2) / 24]
theorem hos1dK_def (m : ℝ) : hos1dK m = ![(-2 - m ^ 2) / 8, 5 * (-2 + m ^ 2) / 12,
    (3 - m ^ 2) / 2, (-2 + m ^ 2) / 4, (2 - m ^ 2) / 24] := by rfl
@[simp, grind =] theorem hos1dK_apply (m : ℝ) (j : Fin 5) : hos1dK m j = ![(-2 - m ^ 2) / 8,
    5 * (-2 + m ^ 2) / 12, (3 - m ^ 2) / 2, (-2 + m ^ 2) / 4, (2 - m ^ 2) / 24] j := by rfl

/-- Left-boundary staggered derivative weights $(g_0, g_1, g_2, g_3, g_4)$ centered at $x_{1/2}$
for `HOS2-D` (`Manuscript.tex:776-777`). -/
noncomputable def hos2dG (m : ℝ) : Fin 5 → ℝ :=
  ![(-11 - 2 * m ^ 2) / 12, (17 + 14 * m ^ 2) / 24, -(3 * (-1 + 2 * m ^ 2)) / 8,
    5 * (-1 + 2 * m ^ 2) / 24, (1 - 2 * m ^ 2) / 24]
theorem hos2dG_def (m : ℝ) : hos2dG m = ![(-11 - 2 * m ^ 2) / 12, (17 + 14 * m ^ 2) / 24,
    -(3 * (-1 + 2 * m ^ 2)) / 8, 5 * (-1 + 2 * m ^ 2) / 24, (1 - 2 * m ^ 2) / 24] := by rfl
@[simp, grind =] theorem hos2dG_apply (m : ℝ) (j : Fin 5) : hos2dG m j = ![(-11 - 2 * m ^ 2) / 12,
    (17 + 14 * m ^ 2) / 24, -(3 * (-1 + 2 * m ^ 2)) / 8, 5 * (-1 + 2 * m ^ 2) / 24,
    (1 - 2 * m ^ 2) / 24] j := by rfl

theorem hos1dL_moments (m : ℝ) :
    (∑ r : Fin 4, hos1dL m r = 1) ∧ (∑ r : Fin 4, (r : ℝ) * hos1dL m r = 0) ∧
    (∑ r : Fin 4, ((r : ℝ) ^ 2 / 2) * hos1dL m r = m ^ 2 / 12) ∧
    (∑ r : Fin 4, ((r : ℝ) ^ 3 / 6) * hos1dL m r = 0) := by
  simp only [Fin.sum_univ_four, hos1dL_apply]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring
theorem hos1dL_unique {m : ℝ} {l : Fin 4 → ℝ}
    (h0 : ∑ r : Fin 4, l r = 1) (h1 : ∑ r : Fin 4, (r : ℝ) * l r = 0)
    (h2 : ∑ r : Fin 4, ((r : ℝ) ^ 2 / 2) * l r = m ^ 2 / 12)
    (h3 : ∑ r : Fin 4, ((r : ℝ) ^ 3 / 6) * l r = 0) : l = hos1dL m := by
  simp only [Fin.sum_univ_four] at h0 h1 h2 h3
  ext j; fin_cases j <;> simp only [hos1dL_apply] <;> norm_num at h0 h1 h2 h3 ⊢ <;> linarith

theorem hos1dK_moments (m : ℝ) :
    (∑ r : Fin 5, hos1dK m r = 0) ∧ (∑ r : Fin 5, ((r : ℝ) - 1) * hos1dK m r = 1) ∧
    (∑ r : Fin 5, (((r : ℝ) - 1) ^ 2 / 2) * hos1dK m r = 0) ∧
    (∑ r : Fin 5, (((r : ℝ) - 1) ^ 3 / 6) * hos1dK m r = m ^ 2 / 12) ∧
    (∑ r : Fin 5, (((r : ℝ) - 1) ^ 4 / 24) * hos1dK m r = 0) := by
  simp only [Fin.sum_univ_five, hos1dK_apply]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring
theorem hos1dK_unique {m : ℝ} {k : Fin 5 → ℝ}
    (h0 : ∑ r : Fin 5, k r = 0) (h1 : ∑ r : Fin 5, ((r : ℝ) - 1) * k r = 1)
    (h2 : ∑ r : Fin 5, (((r : ℝ) - 1) ^ 2 / 2) * k r = 0)
    (h3 : ∑ r : Fin 5, (((r : ℝ) - 1) ^ 3 / 6) * k r = m ^ 2 / 12)
    (h4 : ∑ r : Fin 5, (((r : ℝ) - 1) ^ 4 / 24) * k r = 0) : k = hos1dK m := by
  simp only [Fin.sum_univ_five] at h0 h1 h2 h3 h4
  ext j; fin_cases j <;> simp only [hos1dK_apply] <;> norm_num at h0 h1 h2 h3 h4 ⊢ <;> linarith

theorem hos2dG_moments (m : ℝ) :
    (∑ r : Fin 5, hos2dG m r = 0) ∧ (∑ r : Fin 5, ((r : ℝ) - 1 / 2) * hos2dG m r = 1) ∧
    (∑ r : Fin 5, (((r : ℝ) - 1 / 2) ^ 2 / 2) * hos2dG m r = 0) ∧
    (∑ r : Fin 5, (((r : ℝ) - 1 / 2) ^ 3 / 6) * hos2dG m r = m ^ 2 / 12) ∧
    (∑ r : Fin 5, (((r : ℝ) - 1 / 2) ^ 4 / 24) * hos2dG m r = 0) := by
  simp only [Fin.sum_univ_five, hos2dG_apply]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring
theorem hos2dG_unique {m : ℝ} {g : Fin 5 → ℝ}
    (h0 : ∑ r : Fin 5, g r = 0) (h1 : ∑ r : Fin 5, ((r : ℝ) - 1 / 2) * g r = 1)
    (h2 : ∑ r : Fin 5, (((r : ℝ) - 1 / 2) ^ 2 / 2) * g r = 0)
    (h3 : ∑ r : Fin 5, (((r : ℝ) - 1 / 2) ^ 3 / 6) * g r = m ^ 2 / 12)
    (h4 : ∑ r : Fin 5, (((r : ℝ) - 1 / 2) ^ 4 / 24) * g r = 0) : g = hos2dG m := by
  simp only [Fin.sum_univ_five] at h0 h1 h2 h3 h4
  ext j; fin_cases j <;> simp only [hos2dG_apply] <;> norm_num at h0 h1 h2 h3 h4 ⊢ <;> linarith

theorem hos1dL_hos1M : hos1dL hos1M = ![26 / 24, -5 / 24, 4 / 24, -1 / 24] := by
  ext j; fin_cases j <;> simp only [hos1dL_apply, hos1M_sq] <;> norm_num
theorem hos1dK_hos1M : hos1dK hos1M = ![-5 / 16, -10 / 16, 20 / 16, -6 / 16, 1 / 16] := by
  ext j; fin_cases j <;> simp only [hos1dK_apply, hos1M_sq] <;> norm_num
theorem hos1dL_hos2M : hos1dL hos2M = ![8 / 6, -5 / 6, 4 / 6, -1 / 6] := by
  ext j; fin_cases j <;> simp only [hos1dL_apply, hos2M_sq] <;> norm_num
theorem hos2dG_hos2M : hos2dG hos2M = ![-10 / 8, 15 / 8, -9 / 8, 5 / 8, -1 / 8] := by
  ext j; fin_cases j <;> simp only [hos2dG_apply, hos2M_sq] <;> norm_num

end DirichletWeights

/-! ### 2. Finite-Domain Dirichlet Operators and Discrete Schemes -/

section DirichletSchemes

/-- Interior node-centered averaging $\mathcal{A} v_i$ for `HOS1-D` (`1 ≤ i ≤ J - 1`). -/
noncomputable def hos1dNodeAvg {J : ℕ} (v : Fin (J + 1) → ℝ) (i : Fin (J + 1)) : ℝ :=
  if h : 1 ≤ i.val ∧ i.val ≤ J - 1 then
    (v ⟨i.val + 1, by omega⟩ + 22 * v i + v ⟨i.val - 1, by omega⟩) / 24 else 0
theorem hos1dNodeAvg_def {J : ℕ} (v : Fin (J + 1) → ℝ) : hos1dNodeAvg v = fun i ↦
    if h : 1 ≤ i.val ∧ i.val ≤ J - 1 then
      (v ⟨i.val + 1, by omega⟩ + 22 * v i + v ⟨i.val - 1, by omega⟩) / 24 else 0 := by rfl
@[simp, grind =] theorem hos1dNodeAvg_apply {J : ℕ} (v : Fin (J + 1) → ℝ) (i : Fin (J + 1)) :
    hos1dNodeAvg v i = if h : 1 ≤ i.val ∧ i.val ≤ J - 1 then
      (v ⟨i.val + 1, by omega⟩ + 22 * v i + v ⟨i.val - 1, by omega⟩) / 24 else 0 := by rfl
/-- Boundary-modified cell-center averaging $\hat{\mathcal{A}}$ for `HOS1-D` (`4 ≤ J`). -/
noncomputable def hos1dAvgHat {J : ℕ} (hJ : 4 ≤ J) (v : Fin J → ℝ) (i : Fin J) : ℝ :=
  if h0 : i.val = 0 then (26 * v ⟨0, by omega⟩ - 5 * v ⟨1, by omega⟩ + 4 * v ⟨2, by omega⟩ -
    v ⟨3, by omega⟩) / 24 else if hR : i.val = J - 1 then (26 * v ⟨J - 1, by omega⟩ -
    5 * v ⟨J - 2, by omega⟩ + 4 * v ⟨J - 3, by omega⟩ - v ⟨J - 4, by omega⟩) / 24 else
    (v ⟨i.val + 1, by omega⟩ + 22 * v i + v ⟨i.val - 1, by omega⟩) / 24
theorem hos1dAvgHat_def {J : ℕ} (hJ : 4 ≤ J) (v : Fin J → ℝ) : hos1dAvgHat hJ v = fun i ↦
    if h0 : i.val = 0 then (26 * v ⟨0, by omega⟩ - 5 * v ⟨1, by omega⟩ + 4 * v ⟨2, by omega⟩ -
    v ⟨3, by omega⟩) / 24 else if hR : i.val = J - 1 then (26 * v ⟨J - 1, by omega⟩ -
    5 * v ⟨J - 2, by omega⟩ + 4 * v ⟨J - 3, by omega⟩ - v ⟨J - 4, by omega⟩) / 24 else
    (v ⟨i.val + 1, by omega⟩ + 22 * v i + v ⟨i.val - 1, by omega⟩) / 24 := by rfl
@[simp, grind =] theorem hos1dAvgHat_apply {J : ℕ} (hJ : 4 ≤ J) (v : Fin J → ℝ) (i : Fin J) :
    hos1dAvgHat hJ v i = if h0 : i.val = 0 then (26 * v ⟨0, by omega⟩ - 5 * v ⟨1, by omega⟩ +
    4 * v ⟨2, by omega⟩ - v ⟨3, by omega⟩) / 24 else if hR : i.val = J - 1 then
    (26 * v ⟨J - 1, by omega⟩ - 5 * v ⟨J - 2, by omega⟩ + 4 * v ⟨J - 3, by omega⟩ -
    v ⟨J - 4, by omega⟩) / 24 else (v ⟨i.val + 1, by omega⟩ + 22 * v i +
    v ⟨i.val - 1, by omega⟩) / 24 := by rfl
/-- Boundary-modified node-centered derivative $\hat{\mathcal{H}}$ for `HOS1-D` (`4 ≤ J`). -/
noncomputable def hos1dNodeDiffHat {J : ℕ} (hJ : 4 ≤ J) (h : ℝ)
    (w : Fin (J + 1) → ℝ) (i : Fin (J + 1)) : ℝ :=
  if h1 : i.val = 1 then (-5 * w ⟨0, by omega⟩ - 10 * w ⟨1, by omega⟩ + 20 * w ⟨2, by omega⟩ -
    6 * w ⟨3, by omega⟩ + w ⟨4, by omega⟩) / (16 * h) else if hR : i.val = J - 1 then
    (5 * w ⟨J, by omega⟩ + 10 * w ⟨J - 1, by omega⟩ - 20 * w ⟨J - 2, by omega⟩ +
    6 * w ⟨J - 3, by omega⟩ - w ⟨J - 4, by omega⟩) / (16 * h) else if hInt :
    2 ≤ i.val ∧ i.val ≤ J - 2 then (w ⟨i.val - 2, by omega⟩ - 10 * w ⟨i.val - 1, by omega⟩ +
    10 * w ⟨i.val + 1, by omega⟩ - w ⟨i.val + 2, by omega⟩) / (16 * h) else 0
theorem hos1dNodeDiffHat_def {J : ℕ} (hJ : 4 ≤ J) (h : ℝ) (w : Fin (J + 1) → ℝ) :
    hos1dNodeDiffHat hJ h w = fun i ↦ if h1 : i.val = 1 then (-5 * w ⟨0, by omega⟩ -
    10 * w ⟨1, by omega⟩ + 20 * w ⟨2, by omega⟩ - 6 * w ⟨3, by omega⟩ + w ⟨4, by omega⟩) /
    (16 * h) else if hR : i.val = J - 1 then (5 * w ⟨J, by omega⟩ + 10 * w ⟨J - 1, by omega⟩ -
    20 * w ⟨J - 2, by omega⟩ + 6 * w ⟨J - 3, by omega⟩ - w ⟨J - 4, by omega⟩) / (16 * h) else
    if hInt : 2 ≤ i.val ∧ i.val ≤ J - 2 then (w ⟨i.val - 2, by omega⟩ -
    10 * w ⟨i.val - 1, by omega⟩ + 10 * w ⟨i.val + 1, by omega⟩ - w ⟨i.val + 2, by omega⟩) /
    (16 * h) else 0 := by rfl
@[simp, grind =] theorem hos1dNodeDiffHat_apply {J : ℕ} (hJ : 4 ≤ J) (h : ℝ)
    (w : Fin (J + 1) → ℝ) (i : Fin (J + 1)) : hos1dNodeDiffHat hJ h w i = if h1 : i.val = 1 then
    (-5 * w ⟨0, by omega⟩ - 10 * w ⟨1, by omega⟩ + 20 * w ⟨2, by omega⟩ - 6 * w ⟨3, by omega⟩ +
    w ⟨4, by omega⟩) / (16 * h) else if hR : i.val = J - 1 then (5 * w ⟨J, by omega⟩ +
    10 * w ⟨J - 1, by omega⟩ - 20 * w ⟨J - 2, by omega⟩ + 6 * w ⟨J - 3, by omega⟩ -
    w ⟨J - 4, by omega⟩) / (16 * h) else if hInt : 2 ≤ i.val ∧ i.val ≤ J - 2 then
    (w ⟨i.val - 2, by omega⟩ - 10 * w ⟨i.val - 1, by omega⟩ + 10 * w ⟨i.val + 1, by omega⟩ -
    w ⟨i.val + 2, by omega⟩) / (16 * h) else 0 := by rfl
/-- Staggered node-to-cell derivative $\delta C_{i+1/2} = (C_{i+1} - C_i)/h$ for `HOS1-D`. -/
noncomputable def hos1dStagDiff {J : ℕ} (h : ℝ) (w : Fin (J + 1) → ℝ) (i : Fin J) : ℝ :=
  (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩) / h
theorem hos1dStagDiff_def {J : ℕ} (h : ℝ) (w : Fin (J + 1) → ℝ) :
    hos1dStagDiff h w = fun i ↦ (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩) / h := by rfl
@[simp, grind =] theorem hos1dStagDiff_apply {J : ℕ} (h : ℝ) (w : Fin (J + 1) → ℝ) (i : Fin J) :
    hos1dStagDiff h w i = (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩) / h := by rfl
/-- Staggered cell-to-node derivative $\delta Z_i = (Z_{i+1/2} - Z_{i-1/2})/h$ for `HOS1-D`. -/
noncomputable def hos1dStagDiffCellToNode {J : ℕ} (h : ℝ) (z : Fin J → ℝ)
    (i : Fin (J + 1)) : ℝ :=
  if hi : 1 ≤ i.val ∧ i.val ≤ J - 1 then (z ⟨i.val, by omega⟩ - z ⟨i.val - 1, by omega⟩) / h
  else 0
theorem hos1dStagDiffCellToNode_def {J : ℕ} (h : ℝ) (z : Fin J → ℝ) :
    hos1dStagDiffCellToNode h z = fun i ↦ if hi : 1 ≤ i.val ∧ i.val ≤ J - 1 then
      (z ⟨i.val, by omega⟩ - z ⟨i.val - 1, by omega⟩) / h else 0 := by rfl
@[simp, grind =] theorem hos1dStagDiffCellToNode_apply {J : ℕ} (h : ℝ) (z : Fin J → ℝ)
    (i : Fin (J + 1)) : hos1dStagDiffCellToNode h z i = if hi : 1 ≤ i.val ∧ i.val ≤ J - 1 then
      (z ⟨i.val, by omega⟩ - z ⟨i.val - 1, by omega⟩) / h else 0 := by rfl

/-- Interior node-centered averaging $\mathcal{A} v_i$ for `HOS2-D` (`1 ≤ i ≤ J - 1`). -/
noncomputable def hos2dNodeAvg {J : ℕ} (v : Fin (J + 1) → ℝ) (i : Fin (J + 1)) : ℝ :=
  if h : 1 ≤ i.val ∧ i.val ≤ J - 1 then
    (v ⟨i.val + 1, by omega⟩ + 4 * v i + v ⟨i.val - 1, by omega⟩) / 6 else 0
theorem hos2dNodeAvg_def {J : ℕ} (v : Fin (J + 1) → ℝ) : hos2dNodeAvg v = fun i ↦
    if h : 1 ≤ i.val ∧ i.val ≤ J - 1 then
      (v ⟨i.val + 1, by omega⟩ + 4 * v i + v ⟨i.val - 1, by omega⟩) / 6 else 0 := by rfl
@[simp, grind =] theorem hos2dNodeAvg_apply {J : ℕ} (v : Fin (J + 1) → ℝ) (i : Fin (J + 1)) :
    hos2dNodeAvg v i = if h : 1 ≤ i.val ∧ i.val ≤ J - 1 then
      (v ⟨i.val + 1, by omega⟩ + 4 * v i + v ⟨i.val - 1, by omega⟩) / 6 else 0 := by rfl
/-- Interior node-centered derivative $\mathcal{H} w_i = (w_{i+1} - w_{i-1})/(2h)$
for `HOS2-D`. -/
noncomputable def hos2dNodeDiff {J : ℕ} (h : ℝ) (w : Fin (J + 1) → ℝ) (i : Fin (J + 1)) : ℝ :=
  if hi : 1 ≤ i.val ∧ i.val ≤ J - 1 then
    (w ⟨i.val + 1, by omega⟩ - w ⟨i.val - 1, by omega⟩) / (2 * h) else 0
theorem hos2dNodeDiff_def {J : ℕ} (h : ℝ) (w : Fin (J + 1) → ℝ) : hos2dNodeDiff h w = fun i ↦
    if hi : 1 ≤ i.val ∧ i.val ≤ J - 1 then
      (w ⟨i.val + 1, by omega⟩ - w ⟨i.val - 1, by omega⟩) / (2 * h) else 0 := by rfl
@[simp, grind =] theorem hos2dNodeDiff_apply {J : ℕ} (h : ℝ) (w : Fin (J + 1) → ℝ)
    (i : Fin (J + 1)) : hos2dNodeDiff h w i = if hi : 1 ≤ i.val ∧ i.val ≤ J - 1 then
      (w ⟨i.val + 1, by omega⟩ - w ⟨i.val - 1, by omega⟩) / (2 * h) else 0 := by rfl
/-- Boundary-modified cell-center averaging $\hat{\mathcal{A}}$ for `HOS2-D` (`4 ≤ J`). -/
noncomputable def hos2dAvgHat {J : ℕ} (hJ : 4 ≤ J) (v : Fin J → ℝ) (i : Fin J) : ℝ :=
  if h0 : i.val = 0 then (8 * v ⟨0, by omega⟩ - 5 * v ⟨1, by omega⟩ + 4 * v ⟨2, by omega⟩ -
    v ⟨3, by omega⟩) / 6 else if hR : i.val = J - 1 then (8 * v ⟨J - 1, by omega⟩ -
    5 * v ⟨J - 2, by omega⟩ + 4 * v ⟨J - 3, by omega⟩ - v ⟨J - 4, by omega⟩) / 6 else
    (v ⟨i.val + 1, by omega⟩ + 4 * v i + v ⟨i.val - 1, by omega⟩) / 6
theorem hos2dAvgHat_def {J : ℕ} (hJ : 4 ≤ J) (v : Fin J → ℝ) : hos2dAvgHat hJ v = fun i ↦
    if h0 : i.val = 0 then (8 * v ⟨0, by omega⟩ - 5 * v ⟨1, by omega⟩ + 4 * v ⟨2, by omega⟩ -
    v ⟨3, by omega⟩) / 6 else if hR : i.val = J - 1 then (8 * v ⟨J - 1, by omega⟩ -
    5 * v ⟨J - 2, by omega⟩ + 4 * v ⟨J - 3, by omega⟩ - v ⟨J - 4, by omega⟩) / 6 else
    (v ⟨i.val + 1, by omega⟩ + 4 * v i + v ⟨i.val - 1, by omega⟩) / 6 := by rfl
@[simp, grind =] theorem hos2dAvgHat_apply {J : ℕ} (hJ : 4 ≤ J) (v : Fin J → ℝ) (i : Fin J) :
    hos2dAvgHat hJ v i = if h0 : i.val = 0 then (8 * v ⟨0, by omega⟩ - 5 * v ⟨1, by omega⟩ +
    4 * v ⟨2, by omega⟩ - v ⟨3, by omega⟩) / 6 else if hR : i.val = J - 1 then
    (8 * v ⟨J - 1, by omega⟩ - 5 * v ⟨J - 2, by omega⟩ + 4 * v ⟨J - 3, by omega⟩ -
    v ⟨J - 4, by omega⟩) / 6 else (v ⟨i.val + 1, by omega⟩ + 4 * v i +
    v ⟨i.val - 1, by omega⟩) / 6 := by rfl
/-- Boundary-modified node-to-cell staggered derivative ($\lambda = 1/2$) for `HOS2-D`
(`4 ≤ J`). -/
noncomputable def hos2dStagDiffNodeToCellHat {J : ℕ} (hJ : 4 ≤ J) (h : ℝ)
    (w : Fin (J + 1) → ℝ) (i : Fin J) : ℝ :=
  if h0 : i.val = 0 then (-10 * w ⟨0, by omega⟩ + 15 * w ⟨1, by omega⟩ - 9 * w ⟨2, by omega⟩ +
    5 * w ⟨3, by omega⟩ - w ⟨4, by omega⟩) / (8 * h) else if hR : i.val = J - 1 then
    (10 * w ⟨J, by omega⟩ - 15 * w ⟨J - 1, by omega⟩ + 9 * w ⟨J - 2, by omega⟩ -
    5 * w ⟨J - 3, by omega⟩ + w ⟨J - 4, by omega⟩) / (8 * h) else (-5 * w ⟨i.val, by omega⟩ +
    5 * w ⟨i.val + 1, by omega⟩ + w ⟨i.val + 2, by omega⟩ - w ⟨i.val - 1, by omega⟩) / (8 * h)
theorem hos2dStagDiffNodeToCellHat_def {J : ℕ} (hJ : 4 ≤ J) (h : ℝ) (w : Fin (J + 1) → ℝ) :
    hos2dStagDiffNodeToCellHat hJ h w = fun i ↦ if h0 : i.val = 0 then (-10 * w ⟨0, by omega⟩ +
    15 * w ⟨1, by omega⟩ - 9 * w ⟨2, by omega⟩ + 5 * w ⟨3, by omega⟩ - w ⟨4, by omega⟩) /
    (8 * h) else if hR : i.val = J - 1 then (10 * w ⟨J, by omega⟩ - 15 * w ⟨J - 1, by omega⟩ +
    9 * w ⟨J - 2, by omega⟩ - 5 * w ⟨J - 3, by omega⟩ + w ⟨J - 4, by omega⟩) / (8 * h) else
    (-5 * w ⟨i.val, by omega⟩ + 5 * w ⟨i.val + 1, by omega⟩ + w ⟨i.val + 2, by omega⟩ -
    w ⟨i.val - 1, by omega⟩) / (8 * h) := by rfl
@[simp, grind =] theorem hos2dStagDiffNodeToCellHat_apply {J : ℕ} (hJ : 4 ≤ J) (h : ℝ)
    (w : Fin (J + 1) → ℝ) (i : Fin J) : hos2dStagDiffNodeToCellHat hJ h w i = if h0 : i.val = 0
    then (-10 * w ⟨0, by omega⟩ + 15 * w ⟨1, by omega⟩ - 9 * w ⟨2, by omega⟩ +
    5 * w ⟨3, by omega⟩ - w ⟨4, by omega⟩) / (8 * h) else if hR : i.val = J - 1 then
    (10 * w ⟨J, by omega⟩ - 15 * w ⟨J - 1, by omega⟩ + 9 * w ⟨J - 2, by omega⟩ -
    5 * w ⟨J - 3, by omega⟩ + w ⟨J - 4, by omega⟩) / (8 * h) else (-5 * w ⟨i.val, by omega⟩ +
    5 * w ⟨i.val + 1, by omega⟩ + w ⟨i.val + 2, by omega⟩ - w ⟨i.val - 1, by omega⟩) /
    (8 * h) := by rfl
/-- Boundary-modified cell-to-node staggered derivative ($\lambda = 0$) for `HOS2-D` (`5 ≤ J`),
using repaired left-boundary `i = 1` and `2 ≤ i ≤ J - 2` (Erratum #5). -/
noncomputable def hos2dStagDiffCellToNodeHat {J : ℕ} (hJ : 5 ≤ J) (h : ℝ)
    (z : Fin J → ℝ) (i : Fin (J + 1)) : ℝ :=
  if h1 : i.val = 1 then (-10 * z ⟨0, by omega⟩ + 15 * z ⟨1, by omega⟩ - 9 * z ⟨2, by omega⟩ +
    5 * z ⟨3, by omega⟩ - z ⟨4, by omega⟩) / (8 * h) else if hR : i.val = J - 1 then
    (10 * z ⟨J - 1, by omega⟩ - 15 * z ⟨J - 2, by omega⟩ + 9 * z ⟨J - 3, by omega⟩ -
    5 * z ⟨J - 4, by omega⟩ + z ⟨J - 5, by omega⟩) / (8 * h) else if hInt :
    2 ≤ i.val ∧ i.val ≤ J - 2 then (-5 * z ⟨i.val - 1, by omega⟩ + 5 * z ⟨i.val, by omega⟩ +
    z ⟨i.val + 1, by omega⟩ - z ⟨i.val - 2, by omega⟩) / (8 * h) else 0
theorem hos2dStagDiffCellToNodeHat_def {J : ℕ} (hJ : 5 ≤ J) (h : ℝ) (z : Fin J → ℝ) :
    hos2dStagDiffCellToNodeHat hJ h z = fun i ↦ if h1 : i.val = 1 then (-10 * z ⟨0, by omega⟩ +
    15 * z ⟨1, by omega⟩ - 9 * z ⟨2, by omega⟩ + 5 * z ⟨3, by omega⟩ - z ⟨4, by omega⟩) /
    (8 * h) else if hR : i.val = J - 1 then (10 * z ⟨J - 1, by omega⟩ -
    15 * z ⟨J - 2, by omega⟩ + 9 * z ⟨J - 3, by omega⟩ - 5 * z ⟨J - 4, by omega⟩ +
    z ⟨J - 5, by omega⟩) / (8 * h) else if hInt : 2 ≤ i.val ∧ i.val ≤ J - 2 then
    (-5 * z ⟨i.val - 1, by omega⟩ + 5 * z ⟨i.val, by omega⟩ + z ⟨i.val + 1, by omega⟩ -
    z ⟨i.val - 2, by omega⟩) / (8 * h) else 0 := by rfl
@[simp, grind =] theorem hos2dStagDiffCellToNodeHat_apply {J : ℕ} (hJ : 5 ≤ J) (h : ℝ)
    (z : Fin J → ℝ) (i : Fin (J + 1)) : hos2dStagDiffCellToNodeHat hJ h z i = if h1 : i.val = 1
    then (-10 * z ⟨0, by omega⟩ + 15 * z ⟨1, by omega⟩ - 9 * z ⟨2, by omega⟩ +
    5 * z ⟨3, by omega⟩ - z ⟨4, by omega⟩) / (8 * h) else if hR : i.val = J - 1 then
    (10 * z ⟨J - 1, by omega⟩ - 15 * z ⟨J - 2, by omega⟩ + 9 * z ⟨J - 3, by omega⟩ -
    5 * z ⟨J - 4, by omega⟩ + z ⟨J - 5, by omega⟩) / (8 * h) else if hInt :
    2 ≤ i.val ∧ i.val ≤ J - 2 then (-5 * z ⟨i.val - 1, by omega⟩ + 5 * z ⟨i.val, by omega⟩ +
    z ⟨i.val + 1, by omega⟩ - z ⟨i.val - 2, by omega⟩) / (8 * h) else 0 := by rfl

/-- Full solution predicate for the `HOS1-D` Dirichlet scheme (`Manuscript.tex:762-765`). -/
def IsHos1dSolution {J : ℕ} (hJ : 4 ≤ J) (h dt : ℝ) (φ : ℝ → ℝ) (u : Fin (J + 1) → ℝ)
    (D : Fin J → ℝ) (f : ℕ → Fin (J + 1) → ℝ) (gL gR : ℕ → ℝ) (C : ℕ → Fin (J + 1) → ℝ)
    (Z : ℕ → Fin J → ℝ) (N : ℕ) : Prop :=
  (∀ n < N, ∀ i : Fin (J + 1), 1 ≤ i.val ∧ i.val ≤ J - 1 →
    hos1dNodeAvg (fun j ↦ (C (n + 1) j - C n j) / dt) i + hos1dNodeAvg (fun j ↦
      (φ (C (n + 1) j) - φ (C n j)) / dt) i + hos1dStagDiffCellToNode h (Z (n + 1)) i =
      -hos1dNodeDiffHat hJ h (fun j ↦ u j * C n j) i + hos1dNodeAvg (f (n + 1)) i) ∧
  (∀ n ≤ N, ∀ i : Fin J, hos1dStagDiff h (C n) i + hos1dAvgHat hJ (fun j ↦ Z n j / D j) i = 0) ∧
  (∀ n < N, C (n + 1) ⟨0, by omega⟩ = gL (n + 1) ∧ C (n + 1) ⟨J, by omega⟩ = gR (n + 1))
@[simp, grind =] theorem isHos1dSolution_iff {J : ℕ} (hJ : 4 ≤ J) (h dt : ℝ) (φ : ℝ → ℝ)
    (u : Fin (J + 1) → ℝ) (D : Fin J → ℝ) (f : ℕ → Fin (J + 1) → ℝ) (gL gR : ℕ → ℝ)
    (C : ℕ → Fin (J + 1) → ℝ) (Z : ℕ → Fin J → ℝ) (N : ℕ) :
    IsHos1dSolution hJ h dt φ u D f gL gR C Z N ↔
      (∀ n < N, ∀ i : Fin (J + 1), 1 ≤ i.val ∧ i.val ≤ J - 1 →
        hos1dNodeAvg (fun j ↦ (C (n + 1) j - C n j) / dt) i + hos1dNodeAvg (fun j ↦
          (φ (C (n + 1) j) - φ (C n j)) / dt) i + hos1dStagDiffCellToNode h (Z (n + 1)) i =
          -hos1dNodeDiffHat hJ h (fun j ↦ u j * C n j) i + hos1dNodeAvg (f (n + 1)) i) ∧
      (∀ n ≤ N, ∀ i : Fin J,
        hos1dStagDiff h (C n) i + hos1dAvgHat hJ (fun j ↦ Z n j / D j) i = 0) ∧
      (∀ n < N, C (n + 1) ⟨0, by omega⟩ = gL (n + 1) ∧ C (n + 1) ⟨J, by omega⟩ = gR (n + 1)) := by
  rfl

/-- Full solution predicate for `HOS2-D` (`Manuscript.tex:801-804`, Erratum #5). -/
def IsHos2dSolution {J : ℕ} (hJ : 5 ≤ J) (h dt : ℝ) (φ : ℝ → ℝ) (u : Fin (J + 1) → ℝ)
    (D : Fin J → ℝ) (f : ℕ → Fin (J + 1) → ℝ) (gL gR : ℕ → ℝ) (C : ℕ → Fin (J + 1) → ℝ)
    (Z : ℕ → Fin J → ℝ) (N : ℕ) : Prop :=
  (∀ n < N, ∀ i : Fin (J + 1), 1 ≤ i.val ∧ i.val ≤ J - 1 →
    hos2dNodeAvg (fun j ↦ (C (n + 1) j - C n j) / dt) i + hos2dNodeAvg (fun j ↦
      (φ (C (n + 1) j) - φ (C n j)) / dt) i + hos2dStagDiffCellToNodeHat hJ h (Z (n + 1)) i =
      -hos2dNodeDiff h (fun j ↦ u j * C n j) i + hos2dNodeAvg (f (n + 1)) i) ∧
  (∀ n ≤ N, ∀ i : Fin J, hos2dStagDiffNodeToCellHat (by omega) h (C n) i +
    hos2dAvgHat (by omega) (fun j ↦ Z n j / D j) i = 0) ∧
  (∀ n < N, C (n + 1) ⟨0, by omega⟩ = gL (n + 1) ∧ C (n + 1) ⟨J, by omega⟩ = gR (n + 1))
@[simp, grind =] theorem isHos2dSolution_iff {J : ℕ} (hJ : 5 ≤ J) (h dt : ℝ) (φ : ℝ → ℝ)
    (u : Fin (J + 1) → ℝ) (D : Fin J → ℝ) (f : ℕ → Fin (J + 1) → ℝ) (gL gR : ℕ → ℝ)
    (C : ℕ → Fin (J + 1) → ℝ) (Z : ℕ → Fin J → ℝ) (N : ℕ) :
    IsHos2dSolution hJ h dt φ u D f gL gR C Z N ↔
      (∀ n < N, ∀ i : Fin (J + 1), 1 ≤ i.val ∧ i.val ≤ J - 1 →
        hos2dNodeAvg (fun j ↦ (C (n + 1) j - C n j) / dt) i + hos2dNodeAvg (fun j ↦
          (φ (C (n + 1) j) - φ (C n j)) / dt) i + hos2dStagDiffCellToNodeHat hJ h (Z (n + 1)) i =
          -hos2dNodeDiff h (fun j ↦ u j * C n j) i + hos2dNodeAvg (f (n + 1)) i) ∧
      (∀ n ≤ N, ∀ i : Fin J, hos2dStagDiffNodeToCellHat (by omega) h (C n) i +
        hos2dAvgHat (by omega) (fun j ↦ Z n j / D j) i = 0) ∧
      (∀ n < N, C (n + 1) ⟨0, by omega⟩ = gL (n + 1) ∧ C (n + 1) ⟨J, by omega⟩ = gR (n + 1)) := by
  rfl

end DirichletSchemes

/-! ### 3. Quantitative `O(h^4)` Consistency Bounds for `HOS1-D` and `HOS2-D` -/

section DirichletConsistency

/-- Dirichlet grid node coordinate $x_i = x_L + i h$ on `Fin (J + 1)`. -/
def dirichletNode (xL h : ℝ) {J : ℕ} (i : Fin (J + 1)) : ℝ := xL + (i.val : ℝ) * h
theorem dirichletNode_def (xL h : ℝ) {J : ℕ} :
    dirichletNode (J := J) xL h = fun i ↦ xL + (i.val : ℝ) * h := by rfl
@[simp, grind =] theorem dirichletNode_apply (xL h : ℝ) {J : ℕ} (i : Fin (J + 1)) :
    dirichletNode xL h i = xL + (i.val : ℝ) * h := by rfl

/-- Dirichlet cell-center coordinate $x_{i+1/2} = x_L + (i + 1/2) h$ on `Fin J`. -/
noncomputable def dirichletCenter (xL h : ℝ) {J : ℕ} (i : Fin J) : ℝ :=
  xL + ((i.val : ℝ) + 1 / 2) * h
theorem dirichletCenter_def (xL h : ℝ) {J : ℕ} :
    dirichletCenter (J := J) xL h = fun i ↦ xL + ((i.val : ℝ) + 1 / 2) * h := by rfl
@[simp, grind =] theorem dirichletCenter_apply (xL h : ℝ) {J : ℕ} (i : Fin J) :
    dirichletCenter xL h i = xL + ((i.val : ℝ) + 1 / 2) * h := by rfl
private lemma mem_Icc_shift {xL h : ℝ} {J : ℕ} (hh : 0 ≤ h) (c σ : ℝ) (h0 : 0 ≤ c + σ)
    (hJ : c + σ ≤ J) : xL + c * h + σ * h ∈ Set.Icc xL (xL + (J : ℝ) * h) := by
  rw [show xL + c * h + σ * h = xL + (c + σ) * h by ring]; exact ⟨by nlinarith, by nlinarith⟩
private lemma xL_mem_Icc {xL h : ℝ} (hh : 0 ≤ h) (J : ℕ) : xL ∈ Set.Icc xL (xL + (J : ℝ) * h) :=
  ⟨le_rfl, by nlinarith [Nat.cast_nonneg (α := ℝ) J]⟩
private lemma rs (a b : ℕ) (h : b ≤ a) : ((a - b : ℕ) : ℝ) = a - b := Nat.cast_sub h
private lemma radd (a b : ℕ) : ((a + b : ℕ) : ℝ) = a + b := by push_cast; rfl
private lemma rle4 {J : ℕ} (h : 4 ≤ J) : (4 : ℝ) ≤ J := by exact_mod_cast h
private lemma rle5 {J : ℕ} (h : 5 ≤ J) : (5 : ℝ) ≤ J := by exact_mod_cast h
private lemma rle1 {i : ℕ} (h : 1 ≤ i) : (1 : ℝ) ≤ i := by exact_mod_cast h
private lemma rle2 {i : ℕ} (h : 2 ≤ i) : (2 : ℝ) ≤ i := by exact_mod_cast h
private lemma radd1_le {i J : ℕ} (h : i + 1 ≤ J) : (i : ℝ) + 1 ≤ J := by exact_mod_cast h
private lemma radd2_le {i J : ℕ} (h : i + 2 ≤ J) : (i : ℝ) + 2 ≤ J := by exact_mod_cast h
private lemma one_le_sub1 (J : ℕ) (h : 2 ≤ J) : 1 ≤ (1 : ℕ) ∧ 1 ≤ J - 1 := ⟨le_rfl, by omega⟩
private lemma sub1_le_sub1 (J : ℕ) (h : 2 ≤ J) : 1 ≤ J - 1 ∧ J - 1 ≤ J - 1 := ⟨by omega, le_rfl⟩
private lemma sub2_bounds {i J : ℕ} (h : 2 ≤ i ∧ i ≤ J - 2) : 1 ≤ i ∧ i ≤ J - 1 :=
  ⟨by omega, by omega⟩
private lemma sub_add1 (J : ℕ) (h : 1 ≤ J) : J - 1 + 1 = J := by omega
private lemma sub_sub1 (J : ℕ) (h : 2 ≤ J) : J - 1 - 1 = J - 2 := by omega
private lemma rs4 {J : ℕ} (h : 4 ≤ J) : ((J - 1 : ℕ) : ℝ) = J - 1 ∧
    ((J - 2 : ℕ) : ℝ) = J - 2 ∧ ((J - 3 : ℕ) : ℝ) = J - 3 ∧ ((J - 4 : ℕ) : ℝ) = J - 4 :=
  ⟨by rw [rs J 1 (by omega)]; norm_num, by rw [rs J 2 (by omega)]; norm_num,
    by rw [rs J 3 (by omega)]; norm_num, by rw [rs J 4 h]; norm_num⟩
private lemma fin_eq {n k : ℕ} (hk : k < n) {i : Fin n} (hi : i.val = k) : i = ⟨k, hk⟩ :=
  Fin.ext hi
private lemma mh4_nonneg {w : ℝ → ℝ} {xL h M : ℝ} {J : ℕ} (hh : 0 < h)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) : 0 ≤ M * h ^ 4 :=
  mul_nonneg ((abs_nonneg _).trans (hM xL (xL_mem_Icc hh.le J))) (pow_nonneg hh.le 4)

private lemma taylor4_bound {w : ℝ → ℝ} {a b M x₀ y : ℝ}
    (hw : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv 5 w t| ≤ M)
    (hx₀ : x₀ ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |w y - (w x₀ + iteratedDeriv 1 w x₀ * (y - x₀) + iteratedDeriv 2 w x₀ * (y - x₀) ^ 2 / 2 +
      iteratedDeriv 3 w x₀ * (y - x₀) ^ 3 / 6 +
      iteratedDeriv 4 w x₀ * (y - x₀) ^ 4 / 24)| ≤ M * |y - x₀| ^ 5 / 120 := by
  have hsub := Set.uIcc_subset_Icc hx₀ hy
  have hb := TauCeti.abs_sub_taylorWithinEval_le (f := w) (n := 4) (M := M)
    (fun t ht ↦ hw t (hsub ht)) (fun t ht ↦ hM t (hsub (Set.Ioo_subset_Icc_self ht)))
  rw [show taylorWithinEval w 4 Set.univ x₀ y = w x₀ + iteratedDeriv 1 w x₀ * (y - x₀) +
      iteratedDeriv 2 w x₀ * (y - x₀) ^ 2 / 2 + iteratedDeriv 3 w x₀ * (y - x₀) ^ 3 / 6 +
      iteratedDeriv 4 w x₀ * (y - x₀) ^ 4 / 24 by
    simp only [taylor_within_apply, iteratedDerivWithin_univ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul]; norm_num; ring] at hb
  simpa [Nat.factorial] using hb

private lemma taylor3_deriv_bound {w : ℝ → ℝ} {a b M x₀ y : ℝ}
    (hw : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv 5 w t| ≤ M)
    (hx₀ : x₀ ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |deriv w y - (iteratedDeriv 1 w x₀ + iteratedDeriv 2 w x₀ * (y - x₀) +
      iteratedDeriv 3 w x₀ * (y - x₀) ^ 2 / 2 +
      iteratedDeriv 4 w x₀ * (y - x₀) ^ 3 / 6)| ≤ M * |y - x₀| ^ 4 / 24 := by
  have hsub := Set.uIcc_subset_Icc hx₀ hy
  have hb := TauCeti.abs_sub_taylorWithinEval_le (f := deriv w) (n := 3) (M := M)
    (fun t ht ↦ (hw t (hsub ht)).derivWithin (m := 4) (by norm_num))
    (fun t ht ↦ by rw [← iteratedDeriv_succ']; exact hM t (hsub (Set.Ioo_subset_Icc_self ht)))
  rw [show taylorWithinEval (deriv w) 3 Set.univ x₀ y = iteratedDeriv 1 w x₀ +
      iteratedDeriv 2 w x₀ * (y - x₀) + iteratedDeriv 3 w x₀ * (y - x₀) ^ 2 / 2 +
      iteratedDeriv 4 w x₀ * (y - x₀) ^ 3 / 6 by
    simp only [taylor_within_apply, iteratedDerivWithin_univ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, smul_eq_mul, ← iteratedDeriv_succ']
    norm_num; ring] at hb
  simpa [Nat.factorial] using hb

private lemma imvl_stencil_consistency {m k : ℕ} (α σ : Fin m → ℝ) (β τ : Fin k → ℝ)
    {w : ℝ → ℝ} {xL h M C L R : ℝ} {J : ℕ} (hh : 0 < h)
    (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M)
    (c₀ lo hi : ℝ) (h0 : 0 ≤ c₀ + lo) (h1 : c₀ + hi ≤ J)
    (hL : L = ∑ p, α p * deriv w (xL + c₀ * h + σ p * h))
    (hR : R = (∑ q, β q * w (xL + c₀ * h + τ q * h)) / h)
    (hlo : lo ≤ 0 := by norm_num) (hhi : 0 ≤ hi := by norm_num)
    (hσ : ∀ p, lo ≤ σ p ∧ σ p ≤ hi := by intro p; fin_cases p <;> norm_num)
    (hτ : ∀ q, lo ≤ τ q ∧ τ q ≤ hi := by intro q; fin_cases q <;> norm_num)
    (hm : (∑ q, β q = 0) ∧ (∑ p, α p = ∑ q, β q * τ q) ∧
      (∑ p, α p * σ p = ∑ q, β q * τ q ^ 2 / 2) ∧
      (∑ p, α p * σ p ^ 2 / 2 = ∑ q, β q * τ q ^ 3 / 6) ∧
      (∑ p, α p * σ p ^ 3 / 6 = ∑ q, β q * τ q ^ 4 / 24) ∧
      (∑ p, |α p| * |σ p| ^ 4 / 24) + (∑ q, |β q| * |τ q| ^ 5 / 120) ≤ C := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_two, Fin.sum_univ_three,
          Fin.sum_univ_four, Fin.sum_univ_five] <;> norm_num) :
    |L - R| ≤ C * M * h ^ 4 := by
  let x₀ := xL + c₀ * h
  have hx₀ : x₀ ∈ Set.Icc xL (xL + (J : ℝ) * h) := ⟨by nlinarith, by nlinarith⟩
  let P3 : ℝ → ℝ := fun y ↦ iteratedDeriv 1 w x₀ + iteratedDeriv 2 w x₀ * y +
    iteratedDeriv 3 w x₀ * y ^ 2 / 2 + iteratedDeriv 4 w x₀ * y ^ 3 / 6
  let P4 : ℝ → ℝ := fun y ↦ w x₀ + iteratedDeriv 1 w x₀ * y + iteratedDeriv 2 w x₀ * y ^ 2 / 2 +
    iteratedDeriv 3 w x₀ * y ^ 3 / 6 + iteratedDeriv 4 w x₀ * y ^ 4 / 24
  have hpoly : ∑ p, α p * P3 (σ p * h) = (∑ q, β q * P4 (τ q * h)) / h := by
    have hP3 : ∑ p, α p * P3 (σ p * h) = (∑ p, α p) * iteratedDeriv 1 w x₀ + (∑ p, α p * σ p) *
        (iteratedDeriv 2 w x₀ * h) + (∑ p, α p * σ p ^ 2 / 2) * (iteratedDeriv 3 w x₀ * h ^ 2) +
        (∑ p, α p * σ p ^ 3 / 6) * (iteratedDeriv 4 w x₀ * h ^ 3) := by
      simp only [P3, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs : ∑ q, β q * P4 (τ q * h) = (∑ q, β q) * w x₀ + ((∑ q, β q * τ q) *
        iteratedDeriv 1 w x₀ + (∑ q, β q * τ q ^ 2 / 2) * (iteratedDeriv 2 w x₀ * h) +
        (∑ q, β q * τ q ^ 3 / 6) * (iteratedDeriv 3 w x₀ * h ^ 2) +
        (∑ q, β q * τ q ^ 4 / 24) * (iteratedDeriv 4 w x₀ * h ^ 3)) * h := by
      simp only [P4, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hP3, hs, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1]; field_simp [hh.ne']; ring
  have hdiff : L - R = (∑ p, α p * (deriv w (x₀ + σ p * h) - P3 (σ p * h))) -
      (∑ q, β q * (w (x₀ + τ q * h) - P4 (τ q * h))) / h := by
    rw [hL, hR]; simp only [mul_sub, Finset.sum_sub_distrib, sub_div, hpoly]; ring
  have hb1 : |∑ p, α p * (deriv w (x₀ + σ p * h) - P3 (σ p * h))| ≤
      (∑ p, |α p| * |σ p| ^ 4 / 24) * M * h ^ 4 := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    have hd := taylor3_deriv_bound hw hM hx₀
      (mem_Icc_shift hh.le c₀ (σ p) (by linarith [(hσ p).1]) (by linarith [(hσ p).2]))
    rw [show x₀ + σ p * h - x₀ = σ p * h by ring, abs_mul, abs_of_pos hh] at hd
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (by simpa only [P3, mul_pow] using hd)
      (abs_nonneg _)).trans_eq (by ring)
  have hb2 : |(∑ q, β q * (w (x₀ + τ q * h) - P4 (τ q * h))) / h| ≤
      (∑ q, |β q| * |τ q| ^ 5 / 120) * M * h ^ 4 := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    have hwq := taylor4_bound hw hM hx₀
      (mem_Icc_shift hh.le c₀ (τ q) (by linarith [(hτ q).1]) (by linarith [(hτ q).2]))
    rw [show x₀ + τ q * h - x₀ = τ q * h by ring, abs_mul, abs_of_pos hh] at hwq
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (by simpa only [P4, mul_pow] using hwq)
      (abs_nonneg _)).trans_eq (by ring)
  rw [hdiff]; linarith [abs_sub (∑ p, α p * (deriv w (x₀ + σ p * h) - P3 (σ p * h)))
    ((∑ q, β q * (w (x₀ + τ q * h) - P4 (τ q * h))) / h),
    mul_le_mul_of_nonneg_right hm.2.2.2.2.2 (mh4_nonneg hh hM)]

/-- Quantitative $O(h^4)$ truncation error for `HOS1-D` Eq. 2 at left boundary `i = 0`. -/
theorem hos1dAvgHat_sub_hos1dStagDiff_left {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) :
    |hos1dAvgHat hJ (fun j ↦ deriv w (dirichletCenter xL h j)) (⟨0, by omega⟩ : Fin J) -
      hos1dStagDiff h (fun j ↦ w (dirichletNode xL h j)) (⟨0, by omega⟩ : Fin J)| ≤
      (167 / 640 : ℝ) * M * h ^ 4 :=
  imvl_stencil_consistency ![26 / 24, -5 / 24, 4 / 24, -1 / 24] ![0, 1, 2, 3] ![-1, 1]
    ![-1 / 2, 1 / 2] hh hw hM (1 / 2) (-1 / 2) 3 (by norm_num) (by linarith [rle4 hJ])
    (by simp [Fin.sum_univ_four]; ring_nf) (by simp [Fin.sum_univ_two]; ring_nf)
/-- Quantitative $O(h^4)$ truncation error for `HOS1-D` Eq. 2 at right boundary `i = J - 1`. -/
theorem hos1dAvgHat_sub_hos1dStagDiff_right {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) :
    |hos1dAvgHat hJ (fun j ↦ deriv w (dirichletCenter xL h j)) (⟨J - 1, by omega⟩ : Fin J) -
      hos1dStagDiff h (fun j ↦ w (dirichletNode xL h j)) (⟨J - 1, by omega⟩ : Fin J)| ≤
      (167 / 640 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![26 / 24, -5 / 24, 4 / 24, -1 / 24] ![0, -1, -2, -3] ![-1, 1]
    ![-1 / 2, 1 / 2] hh hw hM ((J : ℝ) - 1 / 2) (-3) (1 / 2) (by linarith [rle4 hJ]) (by linarith)
    ?_ (by simp [Fin.sum_univ_two, sub_add1 J (by omega), rs J 1 (by omega)]; ring_nf)
  rw [hos1dAvgHat_apply, dite_eq_right (by omega : J - 1 ≠ 0), dite_eq_left rfl]
  simp [Fin.sum_univ_four, rs4 hJ]; ring_nf
/-- Quantitative $O(h^4)$ truncation error for `HOS1-D` Eq. 2 at interior `1 ≤ i ≤ J - 2`. -/
theorem hos1dAvgHat_sub_hos1dStagDiff_interior {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M)
    {i : Fin J} (hi0 : i.val ≠ 0) (hiR : i.val ≠ J - 1) :
    |hos1dAvgHat hJ (fun j ↦ deriv w (dirichletCenter xL h j)) i -
      hos1dStagDiff h (fun j ↦ w (dirichletNode xL h j)) i| ≤ (23 / 5760 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![1 / 24, 22 / 24, 1 / 24] ![-1, 0, 1] ![-1, 1] ![-1 / 2, 1 / 2]
    hh hw hM ((i.val : ℝ) + 1 / 2) (-1) 1 (by linarith [rle1 (by omega : 1 ≤ i.val)])
    (by linarith [radd2_le (by omega : i.val + 2 ≤ J)])
    ?_ (by simp [Fin.sum_univ_two, radd i.val 1]; ring_nf)
  rw [hos1dAvgHat_apply, dite_eq_right hi0, dite_eq_right hiR]
  simp [Fin.sum_univ_three, rs i.val 1 (by omega), radd i.val 1]; ring_nf
/-- Uniform $O(h^4)$ truncation error for `HOS1-D` Eq. 2 across all cells `i : Fin J`. -/
theorem hos1dAvgHat_sub_hos1dStagDiff_bound {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) (i : Fin J) :
    |hos1dAvgHat hJ (fun j ↦ deriv w (dirichletCenter xL h j)) i -
      hos1dStagDiff h (fun j ↦ w (dirichletNode xL h j)) i| ≤ (167 / 640 : ℝ) * M * h ^ 4 := by
  by_cases h0 : i.val = 0
  · rw [fin_eq (by omega) h0]; exact hos1dAvgHat_sub_hos1dStagDiff_left hJ hh hw hM
  · by_cases hR : i.val = J - 1
    · rw [fin_eq (by omega) hR]; exact hos1dAvgHat_sub_hos1dStagDiff_right hJ hh hw hM
    · exact (hos1dAvgHat_sub_hos1dStagDiff_interior hJ hh hw hM h0 hR).trans
        (by nlinarith [mh4_nonneg hh hM])

/-- Quantitative $O(h^4)$ truncation error for `HOS1-D` Eq. 1 diffusion at `1 ≤ i ≤ J - 1`. -/
theorem hos1dNodeAvg_sub_hos1dStagDiffCellToNode_bound {J : ℕ} {xL h M : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M)
    {i : Fin (J + 1)} (hi : 1 ≤ i.val ∧ i.val ≤ J - 1) :
    |hos1dNodeAvg (fun j ↦ deriv w (dirichletNode xL h j)) i -
      hos1dStagDiffCellToNode h (fun j ↦ w (dirichletCenter xL h j)) i| ≤
      (23 / 5760 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![1 / 24, 22 / 24, 1 / 24] ![-1, 0, 1] ![-1, 1] ![-1 / 2, 1 / 2]
    hh hw hM (i.val : ℝ) (-1) 1 (by linarith [rle1 hi.1])
    (by linarith [radd1_le (by omega : i.val + 1 ≤ J)]) ?_ ?_
  · rw [hos1dNodeAvg_apply, dite_eq_left hi]
    simp [Fin.sum_univ_three, rs i.val 1 hi.1, radd i.val 1]; ring_nf
  · rw [hos1dStagDiffCellToNode_apply, dite_eq_left hi]
    simp [Fin.sum_univ_two, rs i.val 1 hi.1]; ring_nf

/-- Quantitative $O(h^4)$ truncation error for `HOS1-D` Eq. 1 advection at `i = 1`. -/
theorem hos1dNodeAvg_sub_hos1dNodeDiffHat_left {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) :
    |hos1dNodeAvg (fun j ↦ deriv w (dirichletNode xL h j)) (⟨1, by omega⟩ : Fin (J + 1)) -
      hos1dNodeDiffHat hJ h (fun j ↦ w (dirichletNode xL h j)) (⟨1, by omega⟩ : Fin (J + 1))| ≤
      (35 / 144 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![1 / 24, 22 / 24, 1 / 24] ![-1, 0, 1]
    ![-5 / 16, -10 / 16, 20 / 16, -6 / 16, 1 / 16] ![-1, 0, 1, 2, 3]
    hh hw hM 1 (-1) 3 (by norm_num) (by linarith [rle4 hJ])
    ?_ (by simp [Fin.sum_univ_five]; ring_nf)
  rw [hos1dNodeAvg_apply, dite_eq_left (one_le_sub1 J (by omega))]
  simp [Fin.sum_univ_three]; ring_nf
/-- Quantitative $O(h^4)$ truncation error for `HOS1-D` Eq. 1 advection at `i = J - 1`. -/
theorem hos1dNodeAvg_sub_hos1dNodeDiffHat_right {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) :
    |hos1dNodeAvg (fun j ↦ deriv w (dirichletNode xL h j)) (⟨J - 1, by omega⟩ : Fin (J + 1)) -
      hos1dNodeDiffHat hJ h (fun j ↦ w (dirichletNode xL h j))
        (⟨J - 1, by omega⟩ : Fin (J + 1))| ≤ (35 / 144 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![1 / 24, 22 / 24, 1 / 24] ![-1, 0, 1]
    ![5 / 16, 10 / 16, -20 / 16, 6 / 16, -1 / 16] ![1, 0, -1, -2, -3] hh hw hM ((J : ℝ) - 1)
    (-3) 1 (by linarith [rle4 hJ]) (by linarith) ?_ ?_
  · rw [hos1dNodeAvg_apply, dite_eq_left (sub1_le_sub1 J (by omega))]
    simp [Fin.sum_univ_three, sub_add1 J (by omega), sub_sub1 J (by omega), rs4 hJ]; ring_nf
  · rw [hos1dNodeDiffHat_apply, dite_eq_right (by omega : J - 1 ≠ 1), dite_eq_left rfl]
    simp [Fin.sum_univ_five, rs4 hJ]; ring_nf
/-- Quantitative $O(h^4)$ truncation error for `HOS1-D` Eq. 1 advection at `2 ≤ i ≤ J - 2`. -/
theorem hos1dNodeAvg_sub_hos1dNodeDiffHat_interior {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M)
    {i : Fin (J + 1)} (hi : 2 ≤ i.val ∧ i.val ≤ J - 2) :
    |hos1dNodeAvg (fun j ↦ deriv w (dirichletNode xL h j)) i -
      hos1dNodeDiffHat hJ h (fun j ↦ w (dirichletNode xL h j)) i| ≤
      (17 / 360 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![1 / 24, 22 / 24, 1 / 24] ![-1, 0, 1]
    ![1 / 16, -10 / 16, 10 / 16, -1 / 16] ![-2, -1, 1, 2] hh hw hM (i.val : ℝ) (-2) 2
    (by linarith [rle2 hi.1]) (by linarith [radd2_le (by omega : i.val + 2 ≤ J)]) ?_ ?_
  · rw [hos1dNodeAvg_apply, dite_eq_left (sub2_bounds hi)]
    simp [Fin.sum_univ_three, rs i.val 1 (by omega), radd i.val 1]; ring_nf
  · rw [hos1dNodeDiffHat_apply, dite_eq_right (by omega : i.val ≠ 1),
      dite_eq_right (by omega : i.val ≠ J - 1), dite_eq_left hi]
    simp [Fin.sum_univ_four, rs i.val 1 (by omega), rs i.val 2 (by omega),
      radd i.val 1, radd i.val 2]; ring_nf
/-- Uniform $O(h^4)$ truncation error for `HOS1-D` Eq. 1 advection across `1 ≤ i ≤ J - 1`. -/
theorem hos1dNodeAvg_sub_hos1dNodeDiffHat_bound {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M)
    {i : Fin (J + 1)} (hi : 1 ≤ i.val ∧ i.val ≤ J - 1) :
    |hos1dNodeAvg (fun j ↦ deriv w (dirichletNode xL h j)) i -
      hos1dNodeDiffHat hJ h (fun j ↦ w (dirichletNode xL h j)) i| ≤
      (35 / 144 : ℝ) * M * h ^ 4 := by
  by_cases h1 : i.val = 1
  · rw [fin_eq (by omega) h1]; exact hos1dNodeAvg_sub_hos1dNodeDiffHat_left hJ hh hw hM
  · by_cases hR : i.val = J - 1
    · rw [fin_eq (by omega) hR]; exact hos1dNodeAvg_sub_hos1dNodeDiffHat_right hJ hh hw hM
    · exact (hos1dNodeAvg_sub_hos1dNodeDiffHat_interior hJ hh hw hM ⟨by omega, by omega⟩).trans
        (by nlinarith [mh4_nonneg hh hM])

/-- Quantitative $O(h^4)$ truncation error for `HOS2-D` Eq. 2 at left boundary `i = 0`. -/
theorem hos2dAvgHat_sub_hos2dStagDiffNodeToCellHat_left {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ}
    (hh : 0 < h) {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) :
    |hos2dAvgHat hJ (fun j ↦ deriv w (dirichletCenter xL h j)) (⟨0, by omega⟩ : Fin J) -
      hos2dStagDiffNodeToCellHat hJ h (fun j ↦ w (dirichletNode xL h j))
        (⟨0, by omega⟩ : Fin J)| ≤ (16661 / 7680 : ℝ) * M * h ^ 4 :=
  imvl_stencil_consistency ![8 / 6, -5 / 6, 4 / 6, -1 / 6] ![0, 1, 2, 3]
    ![-10 / 8, 15 / 8, -9 / 8, 5 / 8, -1 / 8] ![-1 / 2, 1 / 2, 3 / 2, 5 / 2, 7 / 2]
    hh hw hM (1 / 2) (-1 / 2) (7 / 2) (by norm_num) (by linarith [rle4 hJ])
    (by simp [Fin.sum_univ_four]; ring_nf) (by simp [Fin.sum_univ_five]; ring_nf)
/-- Quantitative $O(h^4)$ truncation error for `HOS2-D` Eq. 2 at right boundary `i = J - 1`. -/
theorem hos2dAvgHat_sub_hos2dStagDiffNodeToCellHat_right {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ}
    (hh : 0 < h) {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) :
    |hos2dAvgHat hJ (fun j ↦ deriv w (dirichletCenter xL h j)) (⟨J - 1, by omega⟩ : Fin J) -
      hos2dStagDiffNodeToCellHat hJ h (fun j ↦ w (dirichletNode xL h j))
        (⟨J - 1, by omega⟩ : Fin J)| ≤ (16661 / 7680 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![8 / 6, -5 / 6, 4 / 6, -1 / 6] ![0, -1, -2, -3]
    ![10 / 8, -15 / 8, 9 / 8, -5 / 8, 1 / 8] ![1 / 2, -1 / 2, -3 / 2, -5 / 2, -7 / 2]
    hh hw hM ((J : ℝ) - 1 / 2) (-7 / 2) (1 / 2) (by linarith [rle4 hJ]) (by linarith) ?_ ?_
  · rw [hos2dAvgHat_apply, dite_eq_right (by omega : J - 1 ≠ 0), dite_eq_left rfl]
    simp [Fin.sum_univ_four, rs4 hJ]; ring_nf
  · rw [hos2dStagDiffNodeToCellHat_apply, dite_eq_right (by omega : J - 1 ≠ 0), dite_eq_left rfl]
    simp [Fin.sum_univ_five, rs4 hJ]; ring_nf
/-- Quantitative $O(h^4)$ truncation error for `HOS2-D` Eq. 2 at interior `1 ≤ i ≤ J - 2`. -/
theorem hos2dAvgHat_sub_hos2dStagDiffNodeToCellHat_interior {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ}
    (hh : 0 < h) {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M)
    {i : Fin J} (hi0 : i.val ≠ 0) (hiR : i.val ≠ J - 1) :
    |hos2dAvgHat hJ (fun j ↦ deriv w (dirichletCenter xL h j)) i -
      hos2dStagDiffNodeToCellHat hJ h (fun j ↦ w (dirichletNode xL h j)) i| ≤
      (173 / 5760 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![1 / 6, 4 / 6, 1 / 6] ![-1, 0, 1]
    ![-1 / 8, -5 / 8, 5 / 8, 1 / 8] ![-3 / 2, -1 / 2, 1 / 2, 3 / 2] hh hw hM
    ((i.val : ℝ) + 1 / 2) (-3 / 2) (3 / 2) (by linarith [rle1 (by omega : 1 ≤ i.val)])
    (by linarith [radd2_le (by omega : i.val + 2 ≤ J)]) ?_ ?_
  · rw [hos2dAvgHat_apply, dite_eq_right hi0, dite_eq_right hiR]
    simp [Fin.sum_univ_three, rs i.val 1 (by omega), radd i.val 1]; ring_nf
  · rw [hos2dStagDiffNodeToCellHat_apply, dite_eq_right hi0, dite_eq_right hiR]
    simp [Fin.sum_univ_four, rs i.val 1 (by omega), radd i.val 1, radd i.val 2]; ring_nf
/-- Uniform $O(h^4)$ truncation error for `HOS2-D` Eq. 2 across all cells `i : Fin J`. -/
theorem hos2dAvgHat_sub_hos2dStagDiffNodeToCellHat_bound {J : ℕ} (hJ : 4 ≤ J) {xL h M : ℝ}
    (hh : 0 < h) {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) (i : Fin J) :
    |hos2dAvgHat hJ (fun j ↦ deriv w (dirichletCenter xL h j)) i -
      hos2dStagDiffNodeToCellHat hJ h (fun j ↦ w (dirichletNode xL h j)) i| ≤
      (16661 / 7680 : ℝ) * M * h ^ 4 := by
  by_cases h0 : i.val = 0
  · rw [fin_eq (by omega) h0]; exact hos2dAvgHat_sub_hos2dStagDiffNodeToCellHat_left hJ hh hw hM
  · by_cases hR : i.val = J - 1
    · rw [fin_eq (by omega) hR]
      exact hos2dAvgHat_sub_hos2dStagDiffNodeToCellHat_right hJ hh hw hM
    · exact (hos2dAvgHat_sub_hos2dStagDiffNodeToCellHat_interior hJ hh hw hM h0 hR).trans
        (by nlinarith [mh4_nonneg hh hM])

/-- Quantitative $O(h^4)$ truncation error for `HOS2-D` Eq. 1 diffusion (`i = 1`, Erratum #5). -/
theorem hos2dNodeAvg_sub_hos2dStagDiffCellToNodeHat_left {J : ℕ} (hJ : 5 ≤ J) {xL h M : ℝ}
    (hh : 0 < h) {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) :
    |hos2dNodeAvg (fun j ↦ deriv w (dirichletNode xL h j)) (⟨1, by omega⟩ : Fin (J + 1)) -
      hos2dStagDiffCellToNodeHat hJ h (fun j ↦ w (dirichletCenter xL h j))
        (⟨1, by omega⟩ : Fin (J + 1))| ≤ (26303 / 23040 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![1 / 6, 4 / 6, 1 / 6] ![-1, 0, 1]
    ![-10 / 8, 15 / 8, -9 / 8, 5 / 8, -1 / 8] ![-1 / 2, 1 / 2, 3 / 2, 5 / 2, 7 / 2]
    hh hw hM 1 (-1) (7 / 2) (by norm_num) (by linarith [rle5 hJ])
    ?_ (by simp [Fin.sum_univ_five]; ring_nf)
  rw [hos2dNodeAvg_apply, dite_eq_left (one_le_sub1 J (by omega))]
  simp [Fin.sum_univ_three]; ring_nf
/-- Quantitative $O(h^4)$ truncation error for `HOS2-D` Eq. 1 diffusion at `i = J - 1`. -/
theorem hos2dNodeAvg_sub_hos2dStagDiffCellToNodeHat_right {J : ℕ} (hJ : 5 ≤ J) {xL h M : ℝ}
    (hh : 0 < h) {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M) :
    |hos2dNodeAvg (fun j ↦ deriv w (dirichletNode xL h j)) (⟨J - 1, by omega⟩ : Fin (J + 1)) -
      hos2dStagDiffCellToNodeHat hJ h (fun j ↦ w (dirichletCenter xL h j))
        (⟨J - 1, by omega⟩ : Fin (J + 1))| ≤ (26303 / 23040 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![1 / 6, 4 / 6, 1 / 6] ![-1, 0, 1]
    ![10 / 8, -15 / 8, 9 / 8, -5 / 8, 1 / 8] ![1 / 2, -1 / 2, -3 / 2, -5 / 2, -7 / 2]
    hh hw hM ((J : ℝ) - 1) (-7 / 2) 1 (by linarith [rle5 hJ]) (by linarith) ?_ ?_
  · rw [hos2dNodeAvg_apply, dite_eq_left (sub1_le_sub1 J (by omega))]
    simp [Fin.sum_univ_three, sub_add1 J (by omega), sub_sub1 J (by omega),
      rs4 (by omega : 4 ≤ J)]; ring_nf
  · rw [hos2dStagDiffCellToNodeHat_apply, dite_eq_right (by omega : J - 1 ≠ 1), dite_eq_left rfl]
    simp [Fin.sum_univ_five, rs4 (by omega : 4 ≤ J), rs J 5 hJ]; ring_nf
/-- Quantitative $O(h^4)$ truncation error for `HOS2-D` Eq. 1 diffusion at `2 ≤ i ≤ J - 2`. -/
theorem hos2dNodeAvg_sub_hos2dStagDiffCellToNodeHat_interior {J : ℕ} (hJ : 5 ≤ J) {xL h M : ℝ}
    (hh : 0 < h) {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M)
    {i : Fin (J + 1)} (hi : 2 ≤ i.val ∧ i.val ≤ J - 2) :
    |hos2dNodeAvg (fun j ↦ deriv w (dirichletNode xL h j)) i -
      hos2dStagDiffCellToNodeHat hJ h (fun j ↦ w (dirichletCenter xL h j)) i| ≤
      (173 / 5760 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![1 / 6, 4 / 6, 1 / 6] ![-1, 0, 1]
    ![-1 / 8, -5 / 8, 5 / 8, 1 / 8] ![-3 / 2, -1 / 2, 1 / 2, 3 / 2] hh hw hM (i.val : ℝ)
    (-3 / 2) (3 / 2) (by linarith [rle2 hi.1]) (by linarith [radd2_le (by omega : i.val + 2 ≤ J)])
    ?_ ?_
  · rw [hos2dNodeAvg_apply, dite_eq_left (sub2_bounds hi)]
    simp [Fin.sum_univ_three, rs i.val 1 (by omega), radd i.val 1]; ring_nf
  · rw [hos2dStagDiffCellToNodeHat_apply, dite_eq_right (by omega : i.val ≠ 1),
      dite_eq_right (by omega : i.val ≠ J - 1), dite_eq_left hi]
    simp [Fin.sum_univ_four, rs i.val 1 (by omega), rs i.val 2 (by omega), radd i.val 1]
    ring_nf
/-- Uniform $O(h^4)$ truncation error for `HOS2-D` Eq. 1 diffusion across `1 ≤ i ≤ J - 1`. -/
theorem hos2dNodeAvg_sub_hos2dStagDiffCellToNodeHat_bound {J : ℕ} (hJ : 5 ≤ J) {xL h M : ℝ}
    (hh : 0 < h) {w : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M)
    {i : Fin (J + 1)} (hi : 1 ≤ i.val ∧ i.val ≤ J - 1) :
    |hos2dNodeAvg (fun j ↦ deriv w (dirichletNode xL h j)) i -
      hos2dStagDiffCellToNodeHat hJ h (fun j ↦ w (dirichletCenter xL h j)) i| ≤
      (26303 / 23040 : ℝ) * M * h ^ 4 := by
  by_cases h1 : i.val = 1
  · rw [fin_eq (by omega) h1]; exact hos2dNodeAvg_sub_hos2dStagDiffCellToNodeHat_left hJ hh hw hM
  · by_cases hR : i.val = J - 1
    · rw [fin_eq (by omega) hR]
      exact hos2dNodeAvg_sub_hos2dStagDiffCellToNodeHat_right hJ hh hw hM
    · exact (hos2dNodeAvg_sub_hos2dStagDiffCellToNodeHat_interior hJ hh hw hM
        ⟨by omega, by omega⟩).trans (by nlinarith [mh4_nonneg hh hM])

/-- Quantitative $O(h^4)$ truncation error for `HOS2-D` Eq. 1 advection at `1 ≤ i ≤ J - 1`. -/
theorem hos2dNodeAvg_sub_hos2dNodeDiff_bound {J : ℕ} {xL h M : ℝ} (hh : 0 < h) {w : ℝ → ℝ}
    (hw : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), ContDiffAt ℝ 5 w t)
    (hM : ∀ t ∈ Set.Icc xL (xL + (J : ℝ) * h), |iteratedDeriv 5 w t| ≤ M)
    {i : Fin (J + 1)} (hi : 1 ≤ i.val ∧ i.val ≤ J - 1) :
    |hos2dNodeAvg (fun j ↦ deriv w (dirichletNode xL h j)) i -
      hos2dNodeDiff h (fun j ↦ w (dirichletNode xL h j)) i| ≤ (1 / 45 : ℝ) * M * h ^ 4 := by
  refine imvl_stencil_consistency ![1 / 6, 4 / 6, 1 / 6] ![-1, 0, 1] ![-1 / 2, 1 / 2] ![-1, 1]
    hh hw hM (i.val : ℝ) (-1) 1 (by linarith [rle1 hi.1])
    (by linarith [radd1_le (by omega : i.val + 1 ≤ J)]) ?_ ?_
  · rw [hos2dNodeAvg_apply, dite_eq_left hi]
    simp [Fin.sum_univ_three, rs i.val 1 hi.1, radd i.val 1]; ring_nf
  · rw [hos2dNodeDiff_apply, dite_eq_left hi]
    simp [Fin.sum_univ_two, rs i.val 1 hi.1, radd i.val 1]; ring_nf

end DirichletConsistency

/-! ### 4. Crank–Nicolson Time Discretization (`Section 5.1`) -/

section CrankNicolson
variable {J : ℕ}
/-- Crank–Nicolson half-step time average $v_i^{n+1/2} = (v_i^{n+1} + v_i^n)/2$. -/
noncomputable def cnAvg (v : ℕ → ZMod J → ℝ) (n : ℕ) (i : ZMod J) : ℝ := (v (n + 1) i + v n i) / 2
theorem cnAvg_def (v : ℕ → ZMod J → ℝ) (n : ℕ) :
    cnAvg v n = fun i ↦ (v (n + 1) i + v n i) / 2 := by rfl
@[simp, grind =] theorem cnAvg_apply (v : ℕ → ZMod J → ℝ) (n : ℕ) (i : ZMod J) :
    cnAvg v n i = (v (n + 1) i + v n i) / 2 := by rfl
/-- Crank–Nicolson time difference $(v_i^{n+1} - v_i^n)/\Delta t$. -/
noncomputable def cnTimeDiff (dt : ℝ) (v : ℕ → ZMod J → ℝ) (n : ℕ) (i : ZMod J) : ℝ :=
  (v (n + 1) i - v n i) / dt
theorem cnTimeDiff_def (dt : ℝ) (v : ℕ → ZMod J → ℝ) (n : ℕ) :
    cnTimeDiff dt v n = fun i ↦ (v (n + 1) i - v n i) / dt := by rfl
@[simp, grind =] theorem cnTimeDiff_apply (dt : ℝ) (v : ℕ → ZMod J → ℝ) (n : ℕ) (i : ZMod J) :
    cnTimeDiff dt v n i = (v (n + 1) i - v n i) / dt := by rfl
theorem cnTimeDiff_eq_timeDiff (dt : ℝ) (v : ℕ → ZMod J → ℝ) (n : ℕ) :
    cnTimeDiff dt v n = timeDiff dt v n := by ext i; simp only [cnTimeDiff_apply, timeDiff_apply]
/-- Crank–Nicolson block-centered IMVL scheme (`Manuscript.tex:1154-1156`). -/
def IsCrankNicolsonSolution (m a2 mStar h dt : ℝ)
    (invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ)) (φ : ℝ → ℝ) (u D : ZMod J → ℝ)
    (f C Z : ℕ → ZMod J → ℝ) (N : ℕ) : Prop :=
  (∀ n < N, avgOp J m a2 (cnTimeDiff dt C n) +
      avgOp J m a2 (cnTimeDiff dt (fun k i ↦ φ (C k i)) n) +
      stagDiffCellToNodeOp J m h (cnAvg Z n) = -(avgOp J m a2 (invAvgStar
      (nodeDiffOp J mStar h (fun i ↦ u i * cnAvg C n i)))) + avgOp J m a2 (cnAvg f n)) ∧
  (∀ n ≤ N, PeriodicSchemeEq2 m a2 h D (C n) (Z n))
@[simp, grind =] theorem isCrankNicolsonSolution_iff (m a2 mStar h dt : ℝ)
    (invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ)) (φ : ℝ → ℝ) (u D : ZMod J → ℝ)
    (f C Z : ℕ → ZMod J → ℝ) (N : ℕ) :
    IsCrankNicolsonSolution m a2 mStar h dt invAvgStar φ u D f C Z N ↔
      (∀ n < N, avgOp J m a2 (cnTimeDiff dt C n) +
        avgOp J m a2 (cnTimeDiff dt (fun k i ↦ φ (C k i)) n) +
        stagDiffCellToNodeOp J m h (cnAvg Z n) = -(avgOp J m a2 (invAvgStar
        (nodeDiffOp J mStar h (fun i ↦ u i * cnAvg C n i)))) + avgOp J m a2 (cnAvg f n)) ∧
      (∀ n ≤ N, PeriodicSchemeEq2 m a2 h D (C n) (Z n)) := by rfl
private lemma sum_zmod_add [NeZero J] (v : ZMod J → ℝ) (s : ZMod J) :
    ∑ i : ZMod J, v (i + s) = ∑ i : ZMod J, v i := Equiv.sum_comp (Equiv.addRight s) v
private lemma sum_avgOp_eq [NeZero J] (m a2 : ℝ) (v : ZMod J → ℝ) :
    ∑ i : ZMod J, avgOp J m a2 v i = ∑ i : ZMod J, v i := by
  simp only [avgOp_apply, Finset.sum_add_distrib, ← Finset.mul_sum, sub_eq_add_neg]
  rw [sum_zmod_add v (-2), sum_zmod_add v (-1), sum_zmod_add v 1, sum_zmod_add v 2]
  linear_combination (∑ i : ZMod J, v i) * (coeffA_sum m a2)
private lemma sum_nodeDiffOp_eq_zero [NeZero J] (m h : ℝ) (w : ZMod J → ℝ) :
    ∑ i : ZMod J, nodeDiffOp J m h w i = 0 := by
  simp only [nodeDiffOp_apply, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]; rw [sum_zmod_add w 2, sum_zmod_add w 1]
  simp only [sub_eq_add_neg, sum_zmod_add]; ring
private lemma sum_stagDiffCellToNodeOp_eq_zero [NeZero J] (m h : ℝ) (z : ZMod J → ℝ) :
    ∑ i : ZMod J, stagDiffCellToNodeOp J m h z i = 0 := by
  simp only [stagDiffCellToNodeOp_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]; rw [sum_zmod_add z 1]
  simp only [sub_eq_add_neg, sum_zmod_add]; ring
private lemma periodic_mass_conservation [NeZero J] {m a2 mStar a2Star h dt : ℝ}
    (hdt : dt ≠ 0) {invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ)}
    (hinv : ∀ g, avgOp J mStar a2Star (invAvgStar g) = g)
    (φ : ℝ → ℝ) (C z fTerm uTerm : ℕ → ZMod J → ℝ) {N : ℕ}
    (hstepEq : ∀ k < N, avgOp J m a2 (fun i ↦ (C (k + 1) i - C k i) / dt) +
      avgOp J m a2 (fun i ↦ (φ (C (k + 1) i) - φ (C k i)) / dt) +
      stagDiffCellToNodeOp J m h (z k) =
      -(avgOp J m a2 (invAvgStar (nodeDiffOp J mStar h (uTerm k)))) + avgOp J m a2 (fTerm k))
    {n : ℕ} (hn : n < N) :
    ∑ i : ZMod J, C (n + 1) i * h + ∑ i : ZMod J, φ (C (n + 1) i) * h =
      ∑ i : ZMod J, C 0 i * h + ∑ i : ZMod J, φ (C 0 i) * h +
        ∑ k ∈ Finset.range (n + 1), ∑ i : ZMod J, dt * (fTerm k i * h) := by
  have hstep : ∀ k < N, (∑ i : ZMod J, C (k + 1) i * h + ∑ i : ZMod J, φ (C (k + 1) i) * h) -
      (∑ i : ZMod J, C k i * h + ∑ i : ZMod J, φ (C k i) * h) =
        ∑ i : ZMod J, dt * (fTerm k i * h) := fun k hk ↦ by
    have heq := congrArg (fun g : ZMod J → ℝ ↦ ∑ i : ZMod J, g i) (hstepEq k hk)
    have hinv0 : ∑ i : ZMod J, invAvgStar (nodeDiffOp J mStar h (uTerm k)) i = 0 := by
      have h1 := sum_avgOp_eq mStar a2Star (invAvgStar (nodeDiffOp J mStar h (uTerm k)))
      rw [hinv, sum_nodeDiffOp_eq_zero] at h1; exact h1.symm
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sum_avgOp_eq, sum_stagDiffCellToNodeOp_eq_zero, add_zero, hinv0, neg_zero, zero_add,
      ← Finset.sum_div, Finset.sum_sub_distrib] at heq
    have hmul := congrArg (fun x : ℝ ↦ x * dt * h) heq
    field_simp [hdt] at hmul; simp only [← Finset.sum_mul, ← Finset.mul_sum]; linarith [hmul]
  have htel := Finset.sum_congr rfl fun k hk ↦
    hstep k (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hn)
  rw [Finset.sum_range_sub (fun k ↦ ∑ i : ZMod J, C k i * h + ∑ i : ZMod J, φ (C k i) * h)]
    at htel; linarith
/-- Discrete mass conservation for the Crank–Nicolson IMVL scheme. -/
theorem crankNicolson_mass_conservation [NeZero J] {m a2 mStar a2Star h dt : ℝ} (hdt : dt ≠ 0)
    {invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ)}
    (hinv : ∀ g, avgOp J mStar a2Star (invAvgStar g) = g)
    {φ : ℝ → ℝ} {u D : ZMod J → ℝ} {f C Z : ℕ → ZMod J → ℝ} {N : ℕ}
    (hsol : IsCrankNicolsonSolution m a2 mStar h dt invAvgStar φ u D f C Z N)
    {n : ℕ} (hn : n < N) :
    ∑ i : ZMod J, C (n + 1) i * h + ∑ i : ZMod J, φ (C (n + 1) i) * h =
      ∑ i : ZMod J, C 0 i * h + ∑ i : ZMod J, φ (C 0 i) * h +
        ∑ k ∈ Finset.range (n + 1), ∑ i : ZMod J, dt * (cnAvg f k i * h) :=
  periodic_mass_conservation hdt hinv φ C (fun k ↦ cnAvg Z k) (fun k ↦ cnAvg f k)
    (fun k i ↦ u i * cnAvg C k i) (fun k hk ↦ by simpa [cnTimeDiff_def] using
      ((isCrankNicolsonSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol).1 k hk) hn

end CrankNicolson

/-! ### 5. Adsorption Isotherms `(H1)`/`(H4)` and Regularized Freundlich Sorption -/

section IsothermsAndPhiEps

private lemma holder_of_le_bound {f : ℝ → ℝ} {C α : ℝ}
    (h : ∀ a b, a ≤ b → 0 ≤ f b - f a ∧ f b - f a ≤ C * (b - a) ^ α) (a b : ℝ) :
    |f a - f b| ≤ C * |a - b| ^ α := by
  rcases le_total a b with hab | hba
  · have ⟨h0, h1⟩ := h a b hab
    rwa [abs_sub_comm (f a), abs_sub_comm a, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hab)]
  · have ⟨h0, h1⟩ := h b a hba; rwa [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hba)]

theorem linearIsotherm_isModelH1 {Kd : ℝ} (hKd : 0 ≤ Kd) : IsModelH1 (linearIsotherm Kd) := by
  rw [isModelH1_iff, isHolderContinuousOnReal_iff]
  refine ⟨⟨Kd, 1, hKd, one_pos, le_rfl, fun a b ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · simp only [linearIsotherm_apply, Real.rpow_one, ← mul_sub, abs_mul, abs_of_nonneg hKd]; rfl
  · simp only [linearIsotherm_apply]; exact mul_le_mul_of_nonneg_left hab hKd
theorem linearIsotherm_isModelH4 {Kd : ℝ} (hKd : 0 ≤ Kd) : IsModelH4 (linearIsotherm Kd) :=
  isModelH4_of_continuous_monotone
    (by rw [linearIsotherm_def]; exact continuous_const.mul continuous_id)
    ((isModelH1_iff _).mp (linearIsotherm_isModelH1 hKd)).2 (by simp [linearIsotherm_apply])

private lemma langmuir_neg (KL Sm c : ℝ) :
    langmuirIsothermSigned KL Sm (-c) = -langmuirIsothermSigned KL Sm c := by
  simp only [langmuirIsothermSigned_apply, abs_neg]; ring
private lemma langmuir_nonneg_sub {KL Sm a b : ℝ} (hKL : 0 < KL) (hSm : 0 ≤ Sm) (ha : 0 ≤ a)
    (hab : a ≤ b) : 0 ≤ langmuirIsothermSigned KL Sm b - langmuirIsothermSigned KL Sm a ∧
      langmuirIsothermSigned KL Sm b - langmuirIsothermSigned KL Sm a ≤ KL * Sm * (b - a) := by
  simp only [langmuirIsothermSigned_apply]
  have hb := ha.trans hab; have ha0 := mul_nonneg hKL.le ha; have hb0 := mul_nonneg hKL.le hb
  rw [abs_of_nonneg ha, abs_of_nonneg hb, div_sub_div _ _ (by linarith) (by linarith),
    show KL * Sm * b * (1 + KL * a) - (1 + KL * b) * (KL * Sm * a) = KL * Sm * (b - a) by ring]
  have hnum : 0 ≤ KL * Sm * (b - a) := mul_nonneg (mul_nonneg hKL.le hSm) (sub_nonneg.mpr hab)
  exact ⟨div_nonneg hnum (by nlinarith), div_le_self hnum (by nlinarith)⟩
private lemma langmuirSigned_sub_of_le {KL Sm a b : ℝ} (hKL : 0 < KL) (hSm : 0 ≤ Sm)
    (hab : a ≤ b) : 0 ≤ langmuirIsothermSigned KL Sm b - langmuirIsothermSigned KL Sm a ∧
      langmuirIsothermSigned KL Sm b - langmuirIsothermSigned KL Sm a ≤ KL * Sm * (b - a) := by
  by_cases ha : 0 ≤ a
  · exact langmuir_nonneg_sub hKL hSm ha hab
  · by_cases hb : b ≤ 0
    · have h := langmuir_nonneg_sub hKL hSm (by linarith : 0 ≤ -b) (by linarith : -b ≤ -a)
      rw [langmuir_neg, langmuir_neg] at h; simpa [sub_eq_add_neg, add_comm] using h
    · have h1 := langmuir_nonneg_sub hKL hSm le_rfl (by linarith : 0 ≤ b)
      have h2 := langmuir_nonneg_sub hKL hSm le_rfl (by linarith : 0 ≤ -a)
      have h0 : langmuirIsothermSigned KL Sm 0 = 0 := by simp [langmuirIsothermSigned_apply]
      rw [langmuir_neg] at h2; rw [h0, sub_zero] at h1 h2; exact ⟨by linarith, by linarith⟩
theorem langmuirIsothermSigned_isModelH1 {KL Sm : ℝ} (hKL : 0 < KL) (hSm : 0 ≤ Sm) :
    IsModelH1 (langmuirIsothermSigned KL Sm) := by
  rw [isModelH1_iff, isHolderContinuousOnReal_iff]
  refine ⟨⟨KL * Sm, 1, mul_nonneg hKL.le hSm, one_pos, le_rfl, fun a b ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · simpa [Real.rpow_one] using holder_of_le_bound (C := KL * Sm) (α := 1)
      (fun x y hxy ↦ by simpa [Real.rpow_one] using langmuirSigned_sub_of_le hKL hSm hxy) a b
  · linarith [(langmuirSigned_sub_of_le hKL hSm hab).1]
theorem langmuirIsothermSigned_isModelH4 {KL Sm : ℝ} (hKL : 0 < KL) (hSm : 0 ≤ Sm) :
    IsModelH4 (langmuirIsothermSigned KL Sm) :=
  isModelH4_of_continuous_monotone (by rw [langmuirIsothermSigned_def]; exact
    (continuous_const.mul continuous_id).div (continuous_const.add
      (continuous_const.mul continuous_abs)) fun c ↦ by positivity)
    ((isModelH1_iff _).mp (langmuirIsothermSigned_isModelH1 hKL hSm)).2
    (by simp [langmuirIsothermSigned_apply])

private lemma freundlich_neg {KF α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    freundlichIsothermSigned KF α (-c) = -freundlichIsothermSigned KF α c := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · simp [freundlichIsothermSigned_apply, not_le.mpr h, (by linarith : 0 ≤ -c)]
  · simp [freundlichIsothermSigned_apply, Real.zero_rpow hα]
  · simp [freundlichIsothermSigned_apply, h.le, not_le.mpr (by linarith : -c < 0)]
private lemma freundlich_nonneg_sub {KF α a b : ℝ} (hKF : 0 ≤ KF) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ freundlichIsothermSigned KF α b - freundlichIsothermSigned KF α a ∧
      freundlichIsothermSigned KF α b - freundlichIsothermSigned KF α a ≤ KF * (b - a) ^ α := by
  have hb := ha.trans hab
  simp only [freundlichIsothermSigned_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hb h),
    ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
  have hadd := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hα0.le hα1
  rw [add_sub_cancel] at hadd
  exact ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hα0.le) hKF),
    by linarith [mul_le_mul_of_nonneg_left (by linarith : b ^ α - a ^ α ≤ (b - a) ^ α) hKF]⟩
private lemma freundlichSigned_sub_of_le {KF α a b : ℝ} (hKF : 0 ≤ KF) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hab : a ≤ b) :
    0 ≤ freundlichIsothermSigned KF α b - freundlichIsothermSigned KF α a ∧
      freundlichIsothermSigned KF α b - freundlichIsothermSigned KF α a ≤
        2 * KF * (b - a) ^ α := by
  have hba : 0 ≤ KF * (b - a) ^ α := mul_nonneg hKF (Real.rpow_nonneg (sub_nonneg.mpr hab) α)
  by_cases ha : 0 ≤ a
  · have h := freundlich_nonneg_sub hKF hα0 hα1 ha hab; exact ⟨h.1, by linarith⟩
  · by_cases hb : b ≤ 0
    · have h := freundlich_nonneg_sub hKF hα0 hα1 (by linarith : 0 ≤ -b) (by linarith : -b ≤ -a)
      rw [freundlich_neg hα0.ne', freundlich_neg hα0.ne', show -a - -b = b - a by ring] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have h1 := freundlich_nonneg_sub hKF hα0 hα1 le_rfl (by linarith : 0 ≤ b)
      have h2 := freundlich_nonneg_sub hKF hα0 hα1 le_rfl (by linarith : 0 ≤ -a)
      have hz : freundlichIsothermSigned KF α 0 = 0 := by
        simp [freundlichIsothermSigned_apply, Real.zero_rpow hα0.ne']
      rw [freundlich_neg hα0.ne'] at h2; simp only [hz, sub_zero] at h1 h2
      have hb'' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith : 0 ≤ b) (by linarith : b ≤ b - a) hα0.le) hKF
      have ha'' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith : 0 ≤ -a) (by linarith : -a ≤ b - a) hα0.le) hKF
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
theorem freundlichIsothermSigned_isModelH1 {KF α : ℝ} (hKF : 0 ≤ KF) (hα0 : 0 < α)
    (hα1 : α ≤ 1) : IsModelH1 (freundlichIsothermSigned KF α) := by
  rw [isModelH1_iff, isHolderContinuousOnReal_iff]
  exact ⟨⟨2 * KF, α, by linarith, hα0, hα1, holder_of_le_bound (C := 2 * KF) (α := α)
      (fun x y hxy ↦ freundlichSigned_sub_of_le hKF hα0 hα1 hxy)⟩,
    fun a b hab ↦ by linarith [(freundlichSigned_sub_of_le hKF hα0 hα1 hab).1]⟩
theorem freundlichIsothermSigned_isModelH4 {KF α : ℝ} (hKF : 0 ≤ KF) (hα0 : 0 < α)
    (hα1 : α ≤ 1) : IsModelH4 (freundlichIsothermSigned KF α) := by
  refine isModelH4_of_continuous_monotone ?_
    ((isModelH1_iff _).mp (freundlichIsothermSigned_isModelH1 hKF hα0 hα1)).2
    (by simp [freundlichIsothermSigned_apply, Real.zero_rpow hα0.ne'])
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · refine ContinuousOn.congr (f := fun c : ℝ ↦ -(KF * (-c) ^ α)) (fun c _ ↦
      (continuousAt_const.mul (continuousAt_id.neg.rpow_const (Or.inr hα0.le))).neg
        |>.continuousWithinAt) fun c (hc : c ≤ 0) ↦ ?_
    rw [freundlichIsothermSigned_apply]; split_ifs with h0
    · simp [show c = 0 by linarith, Real.zero_rpow hα0.ne']
    · rfl
  · exact ContinuousOn.congr (f := fun c : ℝ ↦ KF * c ^ α) (fun c _ ↦ (continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inr hα0.le))).continuousWithinAt) fun c (hc : 0 ≤ c) ↦ by
      simp [freundlichIsothermSigned_apply, hc]
theorem adsorptionTerm_isModelH1 {rhob n : ℝ} {φ : ℝ → ℝ} (hr : 0 ≤ rhob) (hn : 0 < n)
    (hφ : IsModelH1 φ) : IsModelH1 (adsorptionTerm rhob n φ) := by
  rw [isModelH1_iff, isHolderContinuousOnReal_iff] at hφ ⊢
  obtain ⟨⟨C, α, hC, hα0, hα1, hbd⟩, hmono⟩ := hφ; have hsc : 0 ≤ rhob / n := div_nonneg hr hn.le
  refine ⟨⟨(rhob / n) * C, α, mul_nonneg hsc hC, hα0, hα1, fun a b ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · simp only [adsorptionTerm_apply, ← mul_sub, abs_mul, abs_of_nonneg hsc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbd a b) hsc
  · simp only [adsorptionTerm_apply]; exact mul_le_mul_of_nonneg_left (hmono hab) hsc
theorem adsorptionTerm_isModelH4 {rhob n : ℝ} {φ : ℝ → ℝ} (hr : 0 ≤ rhob) (hn : 0 < n)
    (hφ : IsModelH4 φ) : IsModelH4 (adsorptionTerm rhob n φ) :=
  isModelH4_of_continuous_monotone
    (by rw [adsorptionTerm_def]; exact continuous_const.mul hφ.continuous_phi)
    (fun a b hab ↦ by simp only [adsorptionTerm_apply]; exact
      mul_le_mul_of_nonneg_left (hφ.monotone_phi hab) (div_nonneg hr hn.le))
    (by simp [adsorptionTerm_apply, hφ.phi_zero])
/-- Regularized Freundlich sorption $\phi_\varepsilon(c)$ (`Example 4`,
`Manuscript.tex:1360-1366`). -/
noncomputable def phiEps (p eps c : ℝ) : ℝ :=
  if eps < c then c ^ p else p * eps ^ (p - 1) * c + (1 - p) * eps ^ p
theorem phiEps_def (p eps : ℝ) : phiEps p eps = fun c ↦
    if eps < c then c ^ p else p * eps ^ (p - 1) * c + (1 - p) * eps ^ p := by rfl
@[simp, grind =] theorem phiEps_apply (p eps c : ℝ) : phiEps p eps c =
    if eps < c then c ^ p else p * eps ^ (p - 1) * c + (1 - p) * eps ^ p := by rfl
private lemma rpow_sub_one_mul {x p : ℝ} (hx : x ≠ 0) : x ^ (p - 1) * x = x ^ p := by
  rw [← Real.rpow_add_one hx, sub_add_cancel]
private lemma phiEps_at_eps {p eps : ℝ} (heps : 0 < eps) : phiEps p eps eps = eps ^ p := by
  simp only [phiEps_apply, lt_irrefl, ↓reduceIte]; rw [mul_assoc, rpow_sub_one_mul heps.ne']; ring
theorem phiEps_continuous {p eps : ℝ} (hp : 0 < p) (heps : 0 < eps) :
    Continuous (phiEps p eps) := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := eps)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · exact ContinuousOn.congr (f := fun c : ℝ ↦ p * eps ^ (p - 1) * c + (1 - p) * eps ^ p)
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      fun c (hc : c ≤ eps) ↦ by simp [phiEps_apply, not_lt.mpr hc]
  · refine ContinuousOn.congr (f := fun c : ℝ ↦ c ^ p) (fun c _ ↦
      (continuousAt_id.rpow_const (Or.inr hp.le)).continuousWithinAt) fun c (hc : eps ≤ c) ↦ ?_
    rcases eq_or_lt_of_le hc with rfl | hlt
    · exact phiEps_at_eps heps
    · simp [phiEps_apply, hlt]
theorem phiEps_monotone {p eps : ℝ} (hp : 0 < p) (heps : 0 < eps) : Monotone (phiEps p eps) := by
  intro a b hab
  have hslope : 0 ≤ p * eps ^ (p - 1) := mul_nonneg hp.le (Real.rpow_nonneg heps.le _)
  rcases lt_or_ge eps a with ha | ha <;> rcases lt_or_ge eps b with hb | hb
  · simp only [phiEps_apply, ha, hb, ↓reduceIte]
    exact Real.rpow_le_rpow (heps.le.trans ha.le) hab hp.le
  · linarith
  · have h1 : phiEps p eps a ≤ phiEps p eps eps := by
      simp only [phiEps_apply, not_lt.mpr ha, lt_irrefl, ↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_left ha hslope]
    refine h1.trans ?_
    rw [phiEps_at_eps heps]; simp only [phiEps_apply, hb, ↓reduceIte]
    exact Real.rpow_le_rpow heps.le hb.le hp.le
  · simp only [phiEps_apply, not_lt.mpr ha, not_lt.mpr hb, ↓reduceIte]
    nlinarith [mul_le_mul_of_nonneg_left hab hslope]
private lemma rpow_sub_eq_mvt {p a b : ℝ} (hp0 : 0 < p) (ha : 0 ≤ a) (hab : a < b) :
    ∃ ξ ∈ Set.Ioo a b, b ^ p - a ^ p = p * ξ ^ (p - 1) * (b - a) := by
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p) (fun t ↦ p * t ^ (p - 1))
    hab (fun x _ ↦ (continuousAt_id.rpow_const (Or.inr hp0.le)).continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_lt hx.1).ne'))
  exact ⟨ξ, hξ, (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hs.symm⟩
theorem phiEps_lipschitz {p eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps) (a b : ℝ) :
    |phiEps p eps a - phiEps p eps b| ≤ p * eps ^ (p - 1) * |a - b| := by
  have hge : ∀ x y : ℝ, eps ≤ x → x ≤ y → y ^ p - x ^ p ≤ p * eps ^ (p - 1) * (y - x) := by
    intro x y hx hxy; rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, heq⟩ := rpow_sub_eq_mvt hp0 (heps.le.trans hx) hlt
      rw [heq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos heps (hx.trans hξ.1.le) (sub_nonpos.mpr hp1)) hp0.le)
        (sub_nonneg.mpr hlt.le)
  have hle : ∀ x y : ℝ, x ≤ y →
      phiEps p eps y - phiEps p eps x ≤ p * eps ^ (p - 1) * (y - x) := by
    intro x y hxy; rcases lt_or_ge eps x with hx | hx
    · simp only [phiEps_apply, hx, hx.trans_le hxy, ↓reduceIte]; exact hge x y hx.le hxy
    · rcases lt_or_ge eps y with hy | hy
      · have h1 : phiEps p eps eps - phiEps p eps x = p * eps ^ (p - 1) * (eps - x) := by
          simp only [phiEps_apply, lt_irrefl, not_lt.mpr hx, ↓reduceIte]; ring
        have h2 : phiEps p eps y - phiEps p eps eps ≤ p * eps ^ (p - 1) * (y - eps) := by
          rw [phiEps_at_eps heps]; simp only [phiEps_apply, hy, ↓reduceIte]
          exact hge eps y le_rfl hy.le
        linarith
      · simp only [phiEps_apply, not_lt.mpr hx, not_lt.mpr hy, ↓reduceIte]; linarith
  simpa [Real.rpow_one] using holder_of_le_bound (f := phiEps p eps) (C := p * eps ^ (p - 1))
    (α := 1) (fun x y hxy ↦ ⟨sub_nonneg.mpr (phiEps_monotone hp0 heps hxy), by
      simpa [Real.rpow_one] using hle x y hxy⟩) a b
theorem phiEps_sub_rpow_bounds {p eps c : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (heps : 0 < eps)
    (hc : 0 ≤ c) : 0 ≤ phiEps p eps c - c ^ p ∧ phiEps p eps c - c ^ p ≤ (1 - p) * eps ^ p := by
  have hnn : 0 ≤ (1 - p) * eps ^ p :=
    mul_nonneg (sub_nonneg.mpr hp1.le) (Real.rpow_nonneg heps.le p)
  have hchord : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ eps →
      p * eps ^ (p - 1) * (b - a) ≤ b ^ p - a ^ p := fun a b ha hab hbe ↦ by
    obtain ⟨ξ, hξ, heq⟩ := rpow_sub_eq_mvt hp0 ha hab
    rw [heq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (ha.trans_lt hξ.1) (hξ.2.le.trans hbe) (sub_nonpos.mpr hp1.le))
      hp0.le) (sub_nonneg.mpr hab.le)
  rcases lt_or_ge eps c with hlt | hlt
  · simp only [phiEps_apply, hlt, ↓reduceIte, sub_self]; exact ⟨le_rfl, hnn⟩
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp only [phiEps_apply, not_lt.mpr hlt, ↓reduceIte, Real.zero_rpow hp0.ne']
      constructor <;> linarith
    · rcases eq_or_lt_of_le hlt with rfl | hceps
      · rw [phiEps_at_eps heps, sub_self]; exact ⟨le_rfl, hnn⟩
      · simp only [phiEps_apply, not_lt.mpr hlt, ↓reduceIte]
        have hc_ge := hchord 0 c le_rfl hcpos hlt
        rw [Real.zero_rpow hp0.ne', sub_zero, sub_zero] at hc_ge
        have heps_c := hchord c eps hcpos.le hceps le_rfl
        rw [mul_sub, mul_assoc, rpow_sub_one_mul heps.ne'] at heps_c
        exact ⟨by linarith, by linarith⟩

end IsothermsAndPhiEps

/-! ### 6. Error Norms, Mass Error, and Section 5 Examples 1–6 -/

section ErrorNormsAndExamples

/-- Discrete $L^2$ error norm $\varepsilon_2 = \|P - p\|$ (`Manuscript.tex:1135-1136`). -/
noncomputable def errL2 {J : ℕ} [NeZero J] (h : ℝ) (num exact : ZMod J → ℝ) : ℝ :=
  gridNorm h (num - exact)
theorem errL2_def {J : ℕ} [NeZero J] (h : ℝ) (num : ZMod J → ℝ) :
    errL2 h num = fun exact ↦ gridNorm h (num - exact) := by rfl
@[simp, grind =] theorem errL2_apply {J : ℕ} [NeZero J] (h : ℝ) (num exact : ZMod J → ℝ) :
    errL2 h num exact = gridNorm h (num - exact) := by rfl

/-- Discrete $L^\infty$ error norm $\varepsilon_\infty = \max_i |P_i - p_i|$
(`Manuscript.tex:1135-1136`). -/
noncomputable def errLInf {J : ℕ} [NeZero J] (num exact : ZMod J → ℝ) : ℝ :=
  gridMaxNorm (num - exact)
theorem errLInf_def {J : ℕ} [NeZero J] (num : ZMod J → ℝ) :
    errLInf num = fun exact ↦ gridMaxNorm (num - exact) := by rfl
@[simp, grind =] theorem errLInf_apply {J : ℕ} [NeZero J] (num exact : ZMod J → ℝ) :
    errLInf num exact = gridMaxNorm (num - exact) := by rfl

/-- Discrete mass conservation error $\varepsilon_{\mathrm{Mass}}$
(`Manuscript.tex:1140-1141`). -/
noncomputable def massError {J : ℕ} [NeZero J] (h dt : ℝ) (φ : ℝ → ℝ)
    (f C : ℕ → ZMod J → ℝ) (n : ℕ) : ℝ :=
  |∑ i : ZMod J, C (n + 1) i * h + ∑ i : ZMod J, φ (C (n + 1) i) * h -
    ∑ i : ZMod J, C 0 i * h - ∑ i : ZMod J, φ (C 0 i) * h -
    ∑ k ∈ Finset.range (n + 1), ∑ i : ZMod J, dt * (f (k + 1) i * h)|
theorem massError_def {J : ℕ} [NeZero J] (h dt : ℝ) (φ : ℝ → ℝ) (f C : ℕ → ZMod J → ℝ) :
    massError h dt φ f C = fun n ↦ |∑ i : ZMod J, C (n + 1) i * h +
      ∑ i : ZMod J, φ (C (n + 1) i) * h - ∑ i : ZMod J, C 0 i * h -
      ∑ i : ZMod J, φ (C 0 i) * h -
      ∑ k ∈ Finset.range (n + 1), ∑ i : ZMod J, dt * (f (k + 1) i * h)| := by rfl
@[simp, grind =] theorem massError_apply {J : ℕ} [NeZero J] (h dt : ℝ) (φ : ℝ → ℝ)
    (f C : ℕ → ZMod J → ℝ) (n : ℕ) : massError h dt φ f C n = |∑ i : ZMod J, C (n + 1) i * h +
      ∑ i : ZMod J, φ (C (n + 1) i) * h - ∑ i : ZMod J, C 0 i * h -
      ∑ i : ZMod J, φ (C 0 i) * h -
      ∑ k ∈ Finset.range (n + 1), ∑ i : ZMod J, dt * (f (k + 1) i * h)| := by rfl
/-- Mass error vanishes identically for periodic IMVL (`Theorem 4.1`,
`Manuscript.tex:1138-1142`). -/
theorem massError_eq_zero {J : ℕ} [NeZero J] {m a2 mStar a2Star h dt : ℝ} (hdt : dt ≠ 0)
    {invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ)}
    (hinv : ∀ g, avgOp J mStar a2Star (invAvgStar g) = g)
    {φ : ℝ → ℝ} {u D : ZMod J → ℝ} {f C Z : ℕ → ZMod J → ℝ} {N : ℕ}
    (hsol : IsPeriodicSchemeSolution m a2 mStar h dt invAvgStar φ u D f C Z N)
    {n : ℕ} (hn : n < N) : massError h dt φ f C n = 0 := by
  have hcon := periodic_mass_conservation hdt hinv φ C (fun k ↦ Z (k + 1)) (fun k ↦ f (k + 1))
    (fun k i ↦ u i * C k i) (fun k hk ↦ by
      have h1 := ((isPeriodicSchemeSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol).1 k hk
      rw [periodicSchemeEq1_iff] at h1; simpa [timeDiff_def] using h1) hn
  rw [massError_apply, abs_eq_zero]; linarith

/-! #### Example 1 (Periodic Langmuir, `Manuscript.tex:1145-1147`) -/
/-- Advection velocity. -/ noncomputable def ex1U (x : ℝ) : ℝ := Real.sin (2 * x)
/-- Dispersion. -/ noncomputable def ex1D (x : ℝ) : ℝ := (1 / 10 : ℝ) * (Real.cos (2 * x) + 2)
/-- Isotherm. -/ noncomputable def ex1Phi (c : ℝ) : ℝ := langmuirIsothermSigned 6 (5 / 6) c
/-- Exact concentration. -/
noncomputable def ex1ExactC (x t : ℝ) : ℝ := Real.exp (-t) * (Real.sin (2 * x) + 1) / 2
/-- Initial data. -/ noncomputable def ex1C0 (x : ℝ) : ℝ := (Real.sin (2 * x) + 1) / 2
/-- Manufactured source term. -/
noncomputable def ex1ExactF (x t : ℝ) : ℝ :=
  -(1 + 5 / (1 + 6 * ex1ExactC x t) ^ 2) * ex1ExactC x t +
    Real.exp (-t) * Real.cos (2 * x) * (2 * Real.sin (2 * x) + 1) +
    (2 / 5 : ℝ) * Real.exp (-t) * Real.sin (2 * x) * (Real.cos (2 * x) + 1)
theorem ex1U_def : ex1U = fun x ↦ Real.sin (2 * x) := by rfl
@[simp, grind =] theorem ex1U_apply (x : ℝ) : ex1U x = Real.sin (2 * x) := by rfl
theorem ex1D_def : ex1D = fun x ↦ (1 / 10 : ℝ) * (Real.cos (2 * x) + 2) := by rfl
@[simp, grind =] theorem ex1D_apply (x : ℝ) :
    ex1D x = (1 / 10 : ℝ) * (Real.cos (2 * x) + 2) := by rfl
theorem ex1Phi_def : ex1Phi = langmuirIsothermSigned 6 (5 / 6) := by rfl
@[simp, grind =] theorem ex1Phi_apply (c : ℝ) : ex1Phi c = 5 * c / (1 + 6 * |c|) := by
  rw [ex1Phi_def, langmuirIsothermSigned_apply]; norm_num
theorem ex1ExactC_def : ex1ExactC = fun x t ↦ Real.exp (-t) * (Real.sin (2 * x) + 1) / 2 := by rfl
@[simp, grind =] theorem ex1ExactC_apply (x t : ℝ) :
    ex1ExactC x t = Real.exp (-t) * (Real.sin (2 * x) + 1) / 2 := by rfl
theorem ex1C0_def : ex1C0 = fun x ↦ (Real.sin (2 * x) + 1) / 2 := by rfl
@[simp, grind =] theorem ex1C0_apply (x : ℝ) : ex1C0 x = (Real.sin (2 * x) + 1) / 2 := by rfl
theorem ex1ExactF_def : ex1ExactF = fun x t ↦ -(1 + 5 / (1 + 6 * ex1ExactC x t) ^ 2) *
    ex1ExactC x t + Real.exp (-t) * Real.cos (2 * x) * (2 * Real.sin (2 * x) + 1) +
    (2 / 5 : ℝ) * Real.exp (-t) * Real.sin (2 * x) * (Real.cos (2 * x) + 1) := by rfl
@[simp, grind =] theorem ex1ExactF_apply (x t : ℝ) : ex1ExactF x t =
    -(1 + 5 / (1 + 6 * ex1ExactC x t) ^ 2) * ex1ExactC x t +
    Real.exp (-t) * Real.cos (2 * x) * (2 * Real.sin (2 * x) + 1) +
    (2 / 5 : ℝ) * Real.exp (-t) * Real.sin (2 * x) * (Real.cos (2 * x) + 1) := by rfl
theorem ex1Phi_eq_of_nonneg {c : ℝ} (hc : 0 ≤ c) : ex1Phi c = 5 * c / (1 + 6 * c) := by
  simp [ex1Phi_apply, abs_of_nonneg hc]
theorem ex1_isModelH1 : IsModelH1 ex1Phi :=
  langmuirIsothermSigned_isModelH1 (by norm_num) (by norm_num)
theorem ex1_isModelH4 : IsModelH4 ex1Phi :=
  langmuirIsothermSigned_isModelH4 (by norm_num) (by norm_num)
private lemma mul_add_4pi (x : ℝ) :
    2 * (x + 2 * Real.pi) = (2 * x + 2 * Real.pi) + 2 * Real.pi := by ring
theorem ex1_isModelH2 : IsModelH2 (2 * Real.pi) ex1C0 := by
  rw [isModelH2_iff]; refine ⟨by rw [ex1C0_def]; exact ((Real.continuous_sin.comp
    (continuous_const.mul continuous_id)).add continuous_const).div_const 2 |>.continuousOn,
    fun x _ ↦ by simp only [ex1C0_apply]; linarith [Real.neg_one_le_sin (2 * x)]⟩
theorem ex1_isModelH3 : IsModelH3 (2 * Real.pi) (1 / 10) (3 / 10) ex1U ex1D := by
  rw [isModelH3_iff]; refine ⟨by norm_num, by norm_num, fun x ↦ ?_, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [ex1U_apply, mul_add_4pi, Real.sin_add_two_pi]
  · rw [ex1U_def]; exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · simp only [ex1D_apply, mul_add_4pi, Real.cos_add_two_pi]
  · simp only [ex1D_apply]; refine ⟨?_, ?_⟩ <;>
      nlinarith [Real.neg_one_le_cos (2 * x), Real.cos_le_one (2 * x)]
theorem ex1_initial_eq (x : ℝ) : ex1ExactC x 0 = ex1C0 x := by simp [ex1ExactC_apply, ex1C0_apply]
theorem ex1_periodic (t : ℝ) : Function.Periodic (fun x ↦ ex1ExactC x t) (2 * Real.pi) :=
  fun x ↦ by simp only [ex1ExactC_apply, mul_add_4pi, Real.sin_add_two_pi]
private lemma hasDerivAt_langmuirSigned_of_nonneg {KL Sm c : ℝ} (hKL : 0 < KL) (hc : 0 ≤ c) :
    HasDerivAt (langmuirIsothermSigned KL Sm) (KL * Sm / (1 + KL * c) ^ 2) c := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [mul_zero, add_zero, one_pow, div_one, hasDerivAt_iff_tendsto_slope]
    have hc0 : ContinuousAt (fun x : ℝ ↦ KL * Sm * (1 + KL * |x|)⁻¹) 0 := continuousAt_const.mul
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id.abs)).inv₀ (by simp))
    refine (by simpa using hc0.continuousWithinAt.tendsto : Filter.Tendsto
      (fun x : ℝ ↦ KL * Sm * (1 + KL * |x|)⁻¹) (nhdsWithin 0 {0}ᶜ) (nhds (KL * Sm))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    simp only [slope_def_field, langmuirIsothermSigned_apply, mul_zero, zero_div, sub_zero]
    field_simp [hx]
  · have hev : langmuirIsothermSigned KL Sm =ᶠ[nhds c] fun x ↦ KL * Sm * x / (1 + KL * x) :=
      Filter.Eventually.mono (Ioi_mem_nhds hcpos) fun x hx ↦ by
        simp [langmuirIsothermSigned_apply, abs_of_pos hx]
    exact ((((hasDerivAt_id c).const_mul (KL * Sm)).div
      (((hasDerivAt_id c).const_mul KL).const_add 1) (by nlinarith : 1 + KL * c ≠ 0)).congr_deriv
      (by simp; ring)).congr_of_eventuallyEq hev
private lemma hasDerivAt_sin_two (x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (2 * y)) (2 * Real.cos (2 * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
private lemma hasDerivAt_cos_two (x : ℝ) :
    HasDerivAt (fun y ↦ Real.cos (2 * y)) (-2 * Real.sin (2 * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
theorem ex1_pde_identity (x t : ℝ) :
    deriv (fun τ ↦ ex1ExactC x τ) t + deriv (fun τ ↦ ex1Phi (ex1ExactC x τ)) t +
      deriv (fun ξ ↦ ex1U ξ * ex1ExactC ξ t - ex1D ξ * deriv (fun y ↦ ex1ExactC y t) ξ) x =
      ex1ExactF x t := by
  have hc0 : 0 ≤ ex1ExactC x t := by
    simp only [ex1ExactC_apply]; exact div_nonneg (mul_nonneg (Real.exp_pos _).le
      (by linarith [Real.neg_one_le_sin (2 * x)])) (by norm_num)
  have hdt : HasDerivAt (fun τ ↦ ex1ExactC x τ) (-ex1ExactC x t) t :=
    ((((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).mul_const
      (Real.sin (2 * x) + 1)).div_const 2).congr_deriv (by simp [ex1ExactC_apply]; ring)
  have hdphi : HasDerivAt (fun τ ↦ ex1Phi (ex1ExactC x τ))
      (-(5 / (1 + 6 * ex1ExactC x t) ^ 2) * ex1ExactC x t) t :=
    ((hasDerivAt_langmuirSigned_of_nonneg (KL := 6) (Sm := 5 / 6) (by norm_num) hc0).comp t
      hdt).congr_deriv (by norm_num)
  have hdc : ∀ ξ, HasDerivAt (fun y ↦ ex1ExactC y t) (Real.exp (-t) * Real.cos (2 * ξ)) ξ :=
    fun ξ ↦ ((((hasDerivAt_sin_two ξ).add_const 1).const_mul (Real.exp (-t))).div_const
      2).congr_deriv (by ring)
  simp_rw [fun ξ ↦ (hdc ξ).deriv, ex1U_apply, ex1D_apply, ex1ExactF_apply]
  have hflux : HasDerivAt (fun ξ ↦ Real.sin (2 * ξ) * ex1ExactC ξ t -
      (1 / 10 : ℝ) * (Real.cos (2 * ξ) + 2) * (Real.exp (-t) * Real.cos (2 * ξ))) _ x :=
    ((hasDerivAt_sin_two x).mul (hdc x)).sub
      ((((hasDerivAt_cos_two x).add_const 2).const_mul (1 / 10 : ℝ)).mul
        ((hasDerivAt_cos_two x).const_mul (Real.exp (-t))))
  rw [hdt.deriv, hdphi.deriv, hflux.deriv]; simp only [ex1ExactC_apply]; ring

/-! #### Example 2 (Periodic Freundlich, `Manuscript.tex:1245-1247`) -/
/-- Advection velocity. -/ noncomputable def ex2U (x : ℝ) : ℝ := Real.cos (2 * x)
/-- Dispersion. -/ noncomputable def ex2D (x : ℝ) : ℝ := 1 / 2 * Real.sin (2 * x) + 1
/-- Isotherm. -/ noncomputable def ex2Phi (c : ℝ) : ℝ := freundlichIsothermSigned 1 (1 / 3) c
/-- Exact concentration. -/
noncomputable def ex2ExactC (x t : ℝ) : ℝ := (3 : ℝ) ^ (Real.cos (2 * x + t) - 1)
/-- Initial data. -/ noncomputable def ex2C0 (x : ℝ) : ℝ := (3 : ℝ) ^ (Real.cos (2 * x) - 1)
theorem ex2U_def : ex2U = fun x ↦ Real.cos (2 * x) := by rfl
@[simp, grind =] theorem ex2U_apply (x : ℝ) : ex2U x = Real.cos (2 * x) := by rfl
theorem ex2D_def : ex2D = fun x ↦ 1 / 2 * Real.sin (2 * x) + 1 := by rfl
@[simp, grind =] theorem ex2D_apply (x : ℝ) : ex2D x = 1 / 2 * Real.sin (2 * x) + 1 := by rfl
theorem ex2Phi_def : ex2Phi = freundlichIsothermSigned 1 (1 / 3) := by rfl
@[simp, grind =]
theorem ex2Phi_apply (c : ℝ) : ex2Phi c = freundlichIsothermSigned 1 (1 / 3) c := by rfl
theorem ex2ExactC_def : ex2ExactC = fun x t ↦ (3 : ℝ) ^ (Real.cos (2 * x + t) - 1) := by rfl
@[simp, grind =] theorem ex2ExactC_apply (x t : ℝ) :
    ex2ExactC x t = (3 : ℝ) ^ (Real.cos (2 * x + t) - 1) := by rfl
theorem ex2C0_def : ex2C0 = fun x ↦ (3 : ℝ) ^ (Real.cos (2 * x) - 1) := by rfl
@[simp, grind =]
theorem ex2C0_apply (x : ℝ) : ex2C0 x = (3 : ℝ) ^ (Real.cos (2 * x) - 1) := by rfl
theorem ex2_isModelH1 : IsModelH1 ex2Phi :=
  freundlichIsothermSigned_isModelH1 (by norm_num) (by norm_num) (by norm_num)
theorem ex2_isModelH4 : IsModelH4 ex2Phi :=
  freundlichIsothermSigned_isModelH4 (by norm_num) (by norm_num) (by norm_num)
theorem ex2_isModelH2 : IsModelH2 Real.pi ex2C0 := by
  rw [isModelH2_iff]; refine ⟨by rw [ex2C0_def]; exact ((continuous_const).rpow
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub continuous_const)
    fun _ ↦ Or.inl (by norm_num)).continuousOn, fun x _ ↦ by simp only [ex2C0_apply]; positivity⟩
theorem ex2_isModelH3 : IsModelH3 Real.pi (1 / 2) (3 / 2) ex2U ex2D := by
  rw [isModelH3_iff]; refine ⟨by norm_num, by norm_num, fun x ↦ ?_, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [ex2U_apply, mul_add, Real.cos_add_two_pi]
  · rw [ex2U_def]; exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · simp only [ex2D_apply, mul_add, Real.sin_add_two_pi]
  · simp only [ex2D_apply]
    refine ⟨?_, ?_⟩ <;> linarith [Real.neg_one_le_sin (2 * x), Real.sin_le_one (2 * x)]
theorem ex2_initial_eq (x : ℝ) : ex2ExactC x 0 = ex2C0 x := by simp [ex2ExactC_apply, ex2C0_apply]
theorem ex2_periodic (t : ℝ) : Function.Periodic (fun x ↦ ex2ExactC x t) Real.pi := fun x ↦ by
  simp only [ex2ExactC_apply]
  rw [show 2 * (x + Real.pi) + t = (2 * x + t) + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-! #### Examples 3–6 (Dirichlet Linear, Freundlich, Langmuir, Pb Soil Column) -/
/-- Advection velocity. -/ noncomputable def ex3U (_ : ℝ) : ℝ := 3 / 20
/-- Dispersion. -/ noncomputable def ex3D (_ : ℝ) : ℝ := 27 / 200
/-- Isotherm. -/ noncomputable def ex3Phi (c : ℝ) : ℝ := linearIsotherm (7 / 10) c
/-- Exact solution. -/ noncomputable def ex3ExactC (x t : ℝ) : ℝ := Real.exp t * (Real.cos x) ^ 2
/-- Initial data. -/ noncomputable def ex3C0 (x : ℝ) : ℝ := (Real.cos x) ^ 2
/-- Left Dirichlet data. -/ noncomputable def ex3GL (t : ℝ) : ℝ := ex3ExactC 0 t
/-- Right Dirichlet data. -/ noncomputable def ex3GR (t : ℝ) : ℝ := ex3ExactC 4 t
/-- Manufactured source term. -/
noncomputable def ex3ExactF (x t : ℝ) : ℝ := Real.exp t *
  ((197 / 100 : ℝ) * (Real.cos x) ^ 2 - (27 / 100 : ℝ) * (Real.sin x) ^ 2 -
    (3 / 10 : ℝ) * Real.cos x * Real.sin x)
theorem ex3U_def : ex3U = fun _ ↦ (3 / 20 : ℝ) := by rfl
@[simp, grind =] theorem ex3U_apply (x : ℝ) : ex3U x = (3 / 20 : ℝ) := by rfl
theorem ex3D_def : ex3D = fun _ ↦ (27 / 200 : ℝ) := by rfl
@[simp, grind =] theorem ex3D_apply (x : ℝ) : ex3D x = (27 / 200 : ℝ) := by rfl
theorem ex3Phi_def : ex3Phi = linearIsotherm (7 / 10) := by rfl
@[simp, grind =] theorem ex3Phi_apply (c : ℝ) : ex3Phi c = (7 / 10 : ℝ) * c := by
  rw [ex3Phi_def, linearIsotherm_apply]
theorem ex3ExactC_def : ex3ExactC = fun x t ↦ Real.exp t * (Real.cos x) ^ 2 := by rfl
@[simp, grind =] theorem ex3ExactC_apply (x t : ℝ) :
    ex3ExactC x t = Real.exp t * (Real.cos x) ^ 2 := by rfl
theorem ex3C0_def : ex3C0 = fun x ↦ (Real.cos x) ^ 2 := by rfl
@[simp, grind =] theorem ex3C0_apply (x : ℝ) : ex3C0 x = (Real.cos x) ^ 2 := by rfl
theorem ex3GL_def : ex3GL = fun t ↦ ex3ExactC 0 t := by rfl
@[simp, grind =] theorem ex3GL_apply (t : ℝ) : ex3GL t = ex3ExactC 0 t := by rfl
theorem ex3GR_def : ex3GR = fun t ↦ ex3ExactC 4 t := by rfl
@[simp, grind =] theorem ex3GR_apply (t : ℝ) : ex3GR t = ex3ExactC 4 t := by rfl
theorem ex3ExactF_def : ex3ExactF = fun x t ↦ Real.exp t * ((197 / 100 : ℝ) * (Real.cos x) ^ 2 -
    (27 / 100 : ℝ) * (Real.sin x) ^ 2 - (3 / 10 : ℝ) * Real.cos x * Real.sin x) := by rfl
@[simp, grind =] theorem ex3ExactF_apply (x t : ℝ) : ex3ExactF x t = Real.exp t *
    ((197 / 100 : ℝ) * (Real.cos x) ^ 2 - (27 / 100 : ℝ) * (Real.sin x) ^ 2 -
      (3 / 10 : ℝ) * Real.cos x * Real.sin x) := by rfl
theorem ex3_isModelH1 : IsModelH1 ex3Phi := linearIsotherm_isModelH1 (by norm_num)
theorem ex3_isModelH4 : IsModelH4 ex3Phi := linearIsotherm_isModelH4 (by norm_num)
theorem ex3_initial_eq (x : ℝ) : ex3ExactC x 0 = ex3C0 x := by simp
theorem ex3_pde_identity (x t : ℝ) :
    deriv (fun τ ↦ ex3ExactC x τ) t + deriv (fun τ ↦ ex3Phi (ex3ExactC x τ)) t +
      deriv (fun ξ ↦ ex3U ξ * ex3ExactC ξ t - ex3D ξ * deriv (fun y ↦ ex3ExactC y t) ξ) x =
      ex3ExactF x t := by
  simp only [ex3U_apply, ex3D_apply, ex3Phi_apply, ex3ExactC_apply, ex3ExactF_apply]
  have hdt := (Real.hasDerivAt_exp t).mul_const ((Real.cos x) ^ 2)
  have hdphi := hdt.const_mul (7 / 10 : ℝ)
  have hdc : ∀ ξ, HasDerivAt (fun y ↦ Real.exp t * (Real.cos y) ^ 2)
      (-2 * Real.exp t * Real.cos ξ * Real.sin ξ) ξ := fun ξ ↦
    (((Real.hasDerivAt_cos ξ).pow 2).const_mul (Real.exp t)).congr_deriv (by ring)
  simp_rw [fun ξ ↦ (hdc ξ).deriv]
  have hdcx : HasDerivAt (fun ξ ↦ -2 * Real.exp t * Real.cos ξ * Real.sin ξ) _ x :=
    (((Real.hasDerivAt_cos x).mul (Real.hasDerivAt_sin x)).const_mul
      (-2 * Real.exp t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by simp only [Pi.mul_apply]; ring)
  have hflux : HasDerivAt (fun ξ ↦ (3 / 20 : ℝ) * (Real.exp t * (Real.cos ξ) ^ 2) -
      (27 / 200 : ℝ) * (-2 * Real.exp t * Real.cos ξ * Real.sin ξ)) _ x :=
    ((hdc x).const_mul (3 / 20 : ℝ)).sub (hdcx.const_mul (27 / 200 : ℝ))
  rw [hdt.deriv, hdphi.deriv, hflux.deriv]; ring
/-- Advection velocity. -/ noncomputable def ex4U (x : ℝ) : ℝ := x
/-- Dispersion. -/ noncomputable def ex4D (x : ℝ) : ℝ := x ^ 2 + 1
/-- Isotherm. -/ noncomputable def ex4Phi (c : ℝ) : ℝ := freundlichIsothermSigned 1 (1 / 3) c
/-- Regularized Freundlich isotherm. -/
noncomputable def ex4PhiEps (c : ℝ) : ℝ := phiEps (1 / 3) (1e-10) c
/-- Exact solution. -/
noncomputable def ex4ExactC (x t : ℝ) : ℝ := Real.exp (-t) * (Real.tanh (2 * x)) ^ 2
/-- Initial data. -/ noncomputable def ex4C0 (x : ℝ) : ℝ := (Real.tanh (2 * x)) ^ 2
/-- Left Dirichlet data. -/ noncomputable def ex4GL (t : ℝ) : ℝ := ex4ExactC (-3) t
/-- Right Dirichlet data. -/ noncomputable def ex4GR (t : ℝ) : ℝ := ex4ExactC 3 t
theorem ex4U_def : ex4U = fun x ↦ x := by rfl
@[simp, grind =] theorem ex4U_apply (x : ℝ) : ex4U x = x := by rfl
theorem ex4D_def : ex4D = fun x ↦ x ^ 2 + 1 := by rfl
@[simp, grind =] theorem ex4D_apply (x : ℝ) : ex4D x = x ^ 2 + 1 := by rfl
theorem ex4Phi_def : ex4Phi = freundlichIsothermSigned 1 (1 / 3) := by rfl
@[simp, grind =]
theorem ex4Phi_apply (c : ℝ) : ex4Phi c = freundlichIsothermSigned 1 (1 / 3) c := by rfl
theorem ex4PhiEps_def : ex4PhiEps = phiEps (1 / 3) (1e-10) := by rfl
@[simp, grind =]
theorem ex4PhiEps_apply (c : ℝ) : ex4PhiEps c = phiEps (1 / 3) (1e-10) c := by rfl
theorem ex4ExactC_def : ex4ExactC = fun x t ↦ Real.exp (-t) * (Real.tanh (2 * x)) ^ 2 := by rfl
@[simp, grind =] theorem ex4ExactC_apply (x t : ℝ) :
    ex4ExactC x t = Real.exp (-t) * (Real.tanh (2 * x)) ^ 2 := by rfl
theorem ex4C0_def : ex4C0 = fun x ↦ (Real.tanh (2 * x)) ^ 2 := by rfl
@[simp, grind =] theorem ex4C0_apply (x : ℝ) : ex4C0 x = (Real.tanh (2 * x)) ^ 2 := by rfl
theorem ex4GL_def : ex4GL = fun t ↦ ex4ExactC (-3) t := by rfl
@[simp, grind =] theorem ex4GL_apply (t : ℝ) : ex4GL t = ex4ExactC (-3) t := by rfl
theorem ex4GR_def : ex4GR = fun t ↦ ex4ExactC 3 t := by rfl
@[simp, grind =] theorem ex4GR_apply (t : ℝ) : ex4GR t = ex4ExactC 3 t := by rfl
theorem ex4_isModelH1 : IsModelH1 ex4Phi :=
  freundlichIsothermSigned_isModelH1 (by norm_num) (by norm_num) (by norm_num)
theorem ex4_isModelH4 : IsModelH4 ex4Phi :=
  freundlichIsothermSigned_isModelH4 (by norm_num) (by norm_num) (by norm_num)
theorem ex4_initial_eq (x : ℝ) : ex4ExactC x 0 = ex4C0 x := by simp
theorem ex4PhiEps_error {c : ℝ} (hc : 0 ≤ c) : 0 ≤ ex4PhiEps c - c ^ (1 / 3 : ℝ) ∧
    ex4PhiEps c - c ^ (1 / 3 : ℝ) ≤ (2 / 3 : ℝ) * (1e-10 : ℝ) ^ (1 / 3 : ℝ) := by
  have h := phiEps_sub_rpow_bounds (p := 1 / 3) (eps := 1e-10)
    (by norm_num) (by norm_num) (by norm_num) hc
  rw [show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num] at h; simpa [ex4PhiEps_apply] using h
/-- Advection velocity. -/ noncomputable def ex5U (x : ℝ) : ℝ := x
/-- Dispersion. -/ noncomputable def ex5D (x : ℝ) : ℝ := x / 10
/-- Isotherm. -/ noncomputable def ex5Phi (c : ℝ) : ℝ := langmuirIsothermSigned 1 1 c
/-- Exact $c$. -/ noncomputable def ex5ExactC (x t : ℝ) : ℝ := Real.exp (-t) * (Real.sin x) ^ 2
/-- Initial data. -/ noncomputable def ex5C0 (x : ℝ) : ℝ := (Real.sin x) ^ 2
/-- Left Dirichlet data. -/ noncomputable def ex5GL (t : ℝ) : ℝ := ex5ExactC 0 t
/-- Right Dirichlet data. -/ noncomputable def ex5GR (t : ℝ) : ℝ := ex5ExactC 6 t
/-- Manufactured source term. -/
noncomputable def ex5ExactF (x t : ℝ) : ℝ := -(1 + 1 / (1 + ex5ExactC x t) ^ 2) * ex5ExactC x t +
  Real.exp (-t) * ((Real.sin x) ^ 2 + (2 * x - 1 / 5 : ℝ) * Real.sin x * Real.cos x -
    (x / 5 : ℝ) * ((Real.cos x) ^ 2 - (Real.sin x) ^ 2))
theorem ex5U_def : ex5U = fun x ↦ x := by rfl
@[simp, grind =] theorem ex5U_apply (x : ℝ) : ex5U x = x := by rfl
theorem ex5D_def : ex5D = fun x ↦ x / 10 := by rfl
@[simp, grind =] theorem ex5D_apply (x : ℝ) : ex5D x = x / 10 := by rfl
theorem ex5Phi_def : ex5Phi = langmuirIsothermSigned 1 1 := by rfl
@[simp, grind =] theorem ex5Phi_apply (c : ℝ) : ex5Phi c = c / (1 + |c|) := by
  rw [ex5Phi_def, langmuirIsothermSigned_apply]; norm_num
theorem ex5ExactC_def : ex5ExactC = fun x t ↦ Real.exp (-t) * (Real.sin x) ^ 2 := by rfl
@[simp, grind =] theorem ex5ExactC_apply (x t : ℝ) :
    ex5ExactC x t = Real.exp (-t) * (Real.sin x) ^ 2 := by rfl
theorem ex5C0_def : ex5C0 = fun x ↦ (Real.sin x) ^ 2 := by rfl
@[simp, grind =] theorem ex5C0_apply (x : ℝ) : ex5C0 x = (Real.sin x) ^ 2 := by rfl
theorem ex5GL_def : ex5GL = fun t ↦ ex5ExactC 0 t := by rfl
@[simp, grind =] theorem ex5GL_apply (t : ℝ) : ex5GL t = ex5ExactC 0 t := by rfl
theorem ex5GR_def : ex5GR = fun t ↦ ex5ExactC 6 t := by rfl
@[simp, grind =] theorem ex5GR_apply (t : ℝ) : ex5GR t = ex5ExactC 6 t := by rfl
theorem ex5ExactF_def : ex5ExactF = fun x t ↦ -(1 + 1 / (1 + ex5ExactC x t) ^ 2) *
    ex5ExactC x t + Real.exp (-t) * ((Real.sin x) ^ 2 +
    (2 * x - 1 / 5 : ℝ) * Real.sin x * Real.cos x -
    (x / 5 : ℝ) * ((Real.cos x) ^ 2 - (Real.sin x) ^ 2)) := by rfl
@[simp, grind =] theorem ex5ExactF_apply (x t : ℝ) : ex5ExactF x t =
    -(1 + 1 / (1 + ex5ExactC x t) ^ 2) * ex5ExactC x t + Real.exp (-t) * ((Real.sin x) ^ 2 +
    (2 * x - 1 / 5 : ℝ) * Real.sin x * Real.cos x -
    (x / 5 : ℝ) * ((Real.cos x) ^ 2 - (Real.sin x) ^ 2)) := by rfl
theorem ex5_isModelH1 : IsModelH1 ex5Phi := langmuirIsothermSigned_isModelH1 one_pos zero_le_one
theorem ex5_isModelH4 : IsModelH4 ex5Phi := langmuirIsothermSigned_isModelH4 one_pos zero_le_one
theorem ex5_initial_eq (x : ℝ) : ex5ExactC x 0 = ex5C0 x := by simp
theorem ex5_pde_identity (x t : ℝ) :
    deriv (fun τ ↦ ex5ExactC x τ) t + deriv (fun τ ↦ ex5Phi (ex5ExactC x τ)) t +
      deriv (fun ξ ↦ ex5U ξ * ex5ExactC ξ t - ex5D ξ * deriv (fun y ↦ ex5ExactC y t) ξ) x =
      ex5ExactF x t := by
  have hc0 : 0 ≤ ex5ExactC x t := by simp only [ex5ExactC_apply]; positivity
  have hdt : HasDerivAt (fun τ ↦ ex5ExactC x τ) (-ex5ExactC x t) t :=
    ((((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).mul_const
      ((Real.sin x) ^ 2))).congr_deriv (by simp [ex5ExactC_apply])
  have hdphi : HasDerivAt (fun τ ↦ ex5Phi (ex5ExactC x τ))
      (-(1 / (1 + ex5ExactC x t) ^ 2) * ex5ExactC x t) t :=
    ((hasDerivAt_langmuirSigned_of_nonneg (KL := 1) (Sm := 1) one_pos hc0).comp t hdt).congr_deriv
      (by ring)
  have hdc : ∀ ξ, HasDerivAt (fun y ↦ ex5ExactC y t)
      (2 * Real.exp (-t) * Real.sin ξ * Real.cos ξ) ξ := fun ξ ↦
    (((Real.hasDerivAt_sin ξ).pow 2).const_mul (Real.exp (-t))).congr_deriv (by ring)
  simp_rw [fun ξ ↦ (hdc ξ).deriv, ex5U_apply, ex5D_apply, ex5ExactF_apply]
  have hdcx : HasDerivAt (fun ξ ↦ 2 * Real.exp (-t) * Real.sin ξ * Real.cos ξ) _ x :=
    (((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).const_mul
      (2 * Real.exp (-t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by simp only [Pi.mul_apply]; ring)
  have hflux : HasDerivAt (fun ξ ↦ ξ * ex5ExactC ξ t -
      ξ / 10 * (2 * Real.exp (-t) * Real.sin ξ * Real.cos ξ)) _ x :=
    ((hasDerivAt_id x).mul (hdc x)).sub (((hasDerivAt_id x).div_const 10).mul hdcx)
  rw [hdt.deriv, hdphi.deriv, hflux.deriv]; simp only [ex5ExactC_apply, id_eq]; ring
/-- Soil bulk density. -/ def ex6Rhob : ℝ := 1500
/-- Advection velocity. -/ noncomputable def ex6U (_ : ℝ) : ℝ := 12 / 1000
/-- Dispersion. -/ noncomputable def ex6D (_ : ℝ) : ℝ := 17477 / 100000
/-- Porosity. -/ noncomputable def ex6N : ℝ := 3 / 10
/-- Langmuir affinity. -/ noncomputable def ex6KL : ℝ := 26 / 10
/-- Sorption capacity. -/ noncomputable def ex6Sm : ℝ := 3 / 10000
/-- Soil column adsorption term. -/
noncomputable def ex6Phi (c : ℝ) : ℝ :=
  adsorptionTerm ex6Rhob ex6N (langmuirIsothermSigned ex6KL ex6Sm) c
/-- Initial data. -/ def ex6C0 (_ : ℝ) : ℝ := 0
/-- Inlet concentration. -/ def ex6Inlet (_ : ℝ) : ℝ := 100
theorem ex6U_def : ex6U = fun _ ↦ (12 / 1000 : ℝ) := by rfl
@[simp, grind =] theorem ex6U_apply (x : ℝ) : ex6U x = (12 / 1000 : ℝ) := by rfl
theorem ex6D_def : ex6D = fun _ ↦ (17477 / 100000 : ℝ) := by rfl
@[simp, grind =] theorem ex6D_apply (x : ℝ) : ex6D x = (17477 / 100000 : ℝ) := by rfl
theorem ex6Phi_def :
    ex6Phi = adsorptionTerm ex6Rhob ex6N (langmuirIsothermSigned ex6KL ex6Sm) := by rfl
@[simp, grind =] theorem ex6Phi_apply (c : ℝ) :
    ex6Phi c = adsorptionTerm ex6Rhob ex6N (langmuirIsothermSigned ex6KL ex6Sm) c := by rfl
theorem ex6C0_def : ex6C0 = fun _ ↦ (0 : ℝ) := by rfl
@[simp, grind =] theorem ex6C0_apply (x : ℝ) : ex6C0 x = 0 := by rfl
theorem ex6Inlet_def : ex6Inlet = fun _ ↦ (100 : ℝ) := by rfl
@[simp, grind =] theorem ex6Inlet_apply (t : ℝ) : ex6Inlet t = 100 := by rfl
theorem ex6_isModelH1 : IsModelH1 ex6Phi :=
  adsorptionTerm_isModelH1 (by norm_num [ex6Rhob]) (by norm_num [ex6N])
    (langmuirIsothermSigned_isModelH1 (by norm_num [ex6KL]) (by norm_num [ex6Sm]))
theorem ex6_isModelH4 : IsModelH4 ex6Phi :=
  adsorptionTerm_isModelH4 (by norm_num [ex6Rhob]) (by norm_num [ex6N])
    (langmuirIsothermSigned_isModelH4 (by norm_num [ex6KL]) (by norm_num [ex6Sm]))
theorem ex6_isModelH2 {xR : ℝ} : IsModelH2 xR ex6C0 := by
  rw [isModelH2_iff]; exact ⟨continuousOn_const, fun _ _ ↦ le_rfl⟩
end ErrorNormsAndExamples

end Papers.arxiv_2507_06551
