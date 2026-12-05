module

/- Source paper attribution (adapted work):
   Title: A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model
   Creators: Z. I. Ali, M. A. Abebe
   Source: arXiv:2512.06214 (2025-12-05), https://arxiv.org/abs/2512.06214
   Copyright: Copyright © 2025 Z. I. Ali, M. A. Abebe
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2512_06214.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crank–Nicolson Discretization, Matrix Formulation, and Free-Boundary Elimination

Formalization of Sections 2.3 and 2.4 of Z. I. Ali and M. A. Abebe,
*A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model*
(`arXiv:2512.06214`, `cranck_Minyahil_30_07_2023_Final.tex`):

1. **Grid discretization API (Section 2.3, lines 211–240)**:
   definitional equations and positivity/boundary properties for `CNGrid`.
2. **Crank–Nicolson scheme coefficients and interior equations (`\eqref{13a}`–`\eqref{13b}`,
   lines 277–292)**:
   `schemeWeight_def`, `schemeWeight_pos`, `coeffA_def`, `coeffC_def`, `coeffB_def`,
   `coeffA_add_coeffC_add_coeffB`, and `cnInteriorEq_iff_weightedEq`.
3. **Tridiagonal matrix formulation (`\eqref{axw}`–`\eqref{axw1}`, lines 469–523) and the
   $t_{n+1}$-shifted implicit step**:
   `tridiagMatrix_apply`, `mulVec_tridiagMatrix_add_boundary`,
   `correctedCNWeightedLHS_eq_sub_history`, `correctedCN_step_matrix_eq`, and
   `correctedCN_step_inv_eq`.
4. **Boundary elimination at $m = 0$ and free-boundary update (`\eqref{eq15}`–`\eqref{x_f}`,
   lines 430–551)**:
   `ghostElimination_bdry_eq`, `xfConsistentNumer`, `xfConsistentDenom`, `xfDenominator`,
   `xfConsistentDenom_ne_zero`, `xfConsistentUpdate_eq_div`, `xfConsistentUpdate_pos_and_le`,
   `xfConsistentDenom_grid_ne_zero`, `xfConsistentUpdate_grid_eq_div`,
   `xfConsistentUpdate_grid_pos_and_le`, `xfDenominator_zero_witness`, and
   `xfConsistentUpdate_witness`.
-/

public section

namespace Papers.arxiv_2512_06214

noncomputable section

/-! ### 1. Crank–Nicolson Spatial and Temporal Grid API -/

lemma CNGrid.Δy_def (g : CNGrid) : g.Δy = g.Y / (g.M : ℝ) := rfl

lemma CNGrid.Δτ_def (g : CNGrid) : g.Δτ = g.μ * g.Δy ^ 2 := rfl

lemma CNGrid.yNode_def (g : CNGrid) (m : ℕ) : g.yNode m = (m : ℝ) * g.Δy := rfl

lemma CNGrid.tauNode_def (g : CNGrid) (n : ℕ) : g.tauNode n = (n : ℝ) * g.Δτ := rfl

lemma CNGrid.numTimeSteps_def (g : CNGrid) (T : ℝ) :
    g.numTimeSteps T = Nat.ceil (T / g.Δτ) := rfl

lemma CNGrid.Δy_pos (g : CNGrid) : 0 < g.Δy := by
  rw [CNGrid.Δy_def]
  have hM_pos : (0 : ℝ) < (g.M : ℝ) := Nat.cast_pos.mpr (by have := g.hM; omega)
  exact div_pos g.hY hM_pos

lemma CNGrid.Δτ_pos (g : CNGrid) : 0 < g.Δτ :=
  mul_pos g.hμ (sq_pos_of_pos g.Δy_pos)

lemma CNGrid.gridRatio_eq (g : CNGrid) : g.Δτ / g.Δy ^ 2 = g.μ := by
  rw [CNGrid.Δτ_def]
  have hdy : g.Δy ≠ 0 := g.Δy_pos.ne'
  field_simp [hdy]

@[simp, grind =]
lemma CNGrid.yNode_zero (g : CNGrid) : g.yNode 0 = 0 := by simp [CNGrid.yNode_def]

@[simp, grind =]
lemma CNGrid.yNode_last (g : CNGrid) : g.yNode g.M = g.Y := by
  rw [CNGrid.yNode_def, CNGrid.Δy_def]
  have hM_ne : (g.M : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := g.hM; omega)).ne'
  field_simp [hM_ne]

/-! ### 2. Crank–Nicolson Coefficients and Interior Difference Equations -/

lemma schemeWeight_def (α Δτ : ℝ) :
    schemeWeight α Δτ = Δτ * α / (Real.exp ((α / (1 - α)) * Δτ) - 1) := rfl

lemma schemeWeight_pos {α Δτ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔτ : 0 < Δτ) :
    0 < schemeWeight α Δτ := by
  rw [schemeWeight_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have harg : 0 < (α / (1 - α)) * Δτ := mul_pos (div_pos hα0 h1α) hΔτ
  have hden : 0 < Real.exp ((α / (1 - α)) * Δτ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr harg)
  exact div_pos (mul_pos hΔτ hα0) hden

lemma coeffA_def (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ) :
    coeffA p α Δy Δτ xfPrev xfNext =
      schemeWeight α Δτ *
        (p.σ ^ 2 / (4 * Δy ^ 2) + (p.r - p.σ ^ 2 / 2) / (4 * Δy) +
          (xfNext - xfPrev) / (4 * Δy * Δτ * xfPrev)) := rfl

lemma coeffC_def (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ) :
    coeffC p α Δy Δτ xfPrev xfNext =
      schemeWeight α Δτ *
        (p.σ ^ 2 / (4 * Δy ^ 2) - (p.r - p.σ ^ 2 / 2) / (4 * Δy) -
          (xfNext - xfPrev) / (4 * Δy * Δτ * xfPrev)) := rfl

lemma coeffB_def (p : BlackScholesParams) (α Δy Δτ : ℝ) :
    coeffB p α Δy Δτ = -(schemeWeight α Δτ / 2) * (p.σ ^ 2 / Δy ^ 2 + p.r) := rfl

/-- Exact sum identity `A_n + C_n + B = -(schemeWeight α Δτ / 2) * r`. -/
lemma coeffA_add_coeffC_add_coeffB (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ) :
    coeffA p α Δy Δτ xfPrev xfNext + coeffC p α Δy Δτ xfPrev xfNext + coeffB p α Δy Δτ =
      -(schemeWeight α Δτ / 2) * p.r := by
  rw [coeffA_def, coeffC_def, coeffB_def]
  ring

lemma cnInteriorLHS_def (α Δτ : ℝ) (v : ℕ → ℕ → ℝ) (n m : ℕ) :
    cnInteriorLHS α Δτ v n m =
      ((Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α)) *
        ∑ k ∈ Finset.Icc 1 n, (v (n + 1 - k) m - v (n - k) m) *
          Real.exp (-(α / (1 - α)) * (k : ℝ) * Δτ) := rfl

lemma cnSpatialHalfAvg_def (p : BlackScholesParams) (Δy Δτ xfPrev xfNext : ℝ)
    (v : ℕ → ℕ → ℝ) (n m : ℕ) :
    cnSpatialHalfAvg p Δy Δτ xfPrev xfNext v n m =
      (1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * p.σ ^ 2 *
            ((v (n + 1) (m + 1) - 2 * v (n + 1) m + v (n + 1) (m - 1)) / Δy ^ 2) +
          (p.r - p.σ ^ 2 / 2) * ((v (n + 1) (m + 1) - v (n + 1) (m - 1)) / (2 * Δy)) -
          p.r * v (n + 1) m +
          ((xfNext - xfPrev) / (Δτ * xfPrev)) *
            ((v (n + 1) (m + 1) - v (n + 1) (m - 1)) / (2 * Δy)) +
          (1 / 2 : ℝ) * p.σ ^ 2 * ((v n (m + 1) - 2 * v n m + v n (m - 1)) / Δy ^ 2) +
          (p.r - p.σ ^ 2 / 2) * ((v n (m + 1) - v n (m - 1)) / (2 * Δy)) +
          ((xfNext - xfPrev) / (Δτ * xfPrev)) *
            ((v n (m + 1) - v n (m - 1)) / (2 * Δy)) -
          p.r * v n m) := rfl

lemma cnWeightedLHS_def (α Δτ : ℝ) (v : ℕ → ℕ → ℝ) (n m : ℕ) :
    cnWeightedLHS α Δτ v n m =
      ∑ k ∈ Finset.Icc 1 n, (v (n + 1 - k) m - v (n - k) m) *
        Real.exp (-(α / (1 - α)) * (k : ℝ) * Δτ) := rfl

lemma cnWeightedRHS_def (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ)
    (v : ℕ → ℕ → ℝ) (n m : ℕ) :
    cnWeightedRHS p α Δy Δτ xfPrev xfNext v n m =
      coeffA p α Δy Δτ xfPrev xfNext * v (n + 1) (m + 1) +
        coeffB p α Δy Δτ * v (n + 1) m +
        coeffC p α Δy Δτ xfPrev xfNext * v (n + 1) (m - 1) +
        coeffA p α Δy Δτ xfPrev xfNext * v n (m + 1) +
        coeffB p α Δy Δτ * v n m +
        coeffC p α Δy Δτ xfPrev xfNext * v n (m - 1) := rfl

/-- Exact algebraic equivalence between `\eqref{13a}` and `\eqref{13b}` (lines 277–285). -/
theorem cnInteriorEq_iff_weightedEq (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔτ : 0 < Δτ) (xfPrev xfNext : ℝ)
    (v : ℕ → ℕ → ℝ) (n m : ℕ) :
    cnInteriorLHS α Δτ v n m = cnSpatialHalfAvg p Δy Δτ xfPrev xfNext v n m ↔
      cnWeightedLHS α Δτ v n m = cnWeightedRHS p α Δy Δτ xfPrev xfNext v n m := by
  have hw_pos : 0 < schemeWeight α Δτ := schemeWeight_pos hα0 hα1 hΔτ
  have hw_ne : schemeWeight α Δτ ≠ 0 := hw_pos.ne'
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have harg : 0 < (α / (1 - α)) * Δτ := mul_pos (div_pos hα0 h1α) hΔτ
  have hexp_ne : Real.exp ((α / (1 - α)) * Δτ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr harg)).ne'
  have h_inv : (Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α) = (schemeWeight α Δτ)⁻¹ := by
    rw [schemeWeight_def]; field_simp [hΔτ.ne', hα0.ne', hexp_ne]
  have h_lhs : cnInteriorLHS α Δτ v n m =
      (schemeWeight α Δτ)⁻¹ * cnWeightedLHS α Δτ v n m := by
    rw [cnInteriorLHS_def, cnWeightedLHS_def, h_inv]
  have h_rhs : cnWeightedRHS p α Δy Δτ xfPrev xfNext v n m =
      schemeWeight α Δτ * cnSpatialHalfAvg p Δy Δτ xfPrev xfNext v n m := by
    rw [cnWeightedRHS_def, cnSpatialHalfAvg_def, coeffA_def, coeffB_def, coeffC_def]
    ring
  rw [h_lhs]
  constructor <;> intro h
  · have h1 := congr_arg (fun z ↦ schemeWeight α Δτ * z) h
    simpa [mul_inv_cancel_left₀ hw_ne, h_rhs] using h1
  · rw [h_rhs] at h
    have h1 := congr_arg (fun z ↦ (schemeWeight α Δτ)⁻¹ * z) h
    simpa [inv_mul_cancel_left₀ hw_ne] using h1

/-! ### 3. Tridiagonal Matrix Operator and $t_{n+1}$-Shifted Implicit Step -/

lemma tridiagMatrix_apply (K : ℕ) (sub diag sup : ℝ) (i j : Fin K) :
    tridiagMatrix K sub diag sup i j =
      if i.1 = j.1 then diag
      else if i.1 + 1 = j.1 then sup
      else if j.1 + 1 = i.1 then sub
      else 0 := by
  change Matrix.tridiagonalMatrix (fun _ ↦ sub) (fun _ ↦ diag) (fun _ ↦ sup) K i j = _
  rw [Matrix.tridiagonalMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Matrix–vector product identity connecting `tridiagMatrix` and `boundaryVec` to the pointwise
three-point stencil `sub * v(m - 1) + diag * v(m) + sup * v(m + 1)` on interior nodes
`m = i + 1` (`1 ≤ m ≤ M - 1`). -/
theorem mulVec_tridiagMatrix_add_boundary {M : ℕ} (hM : 2 ≤ M)
    (sub diag sup : ℝ) (v : ℕ → ℝ) (i : Fin (M - 1)) :
    (Matrix.mulVec (tridiagMatrix (M - 1) sub diag sup) (fun j : Fin (M - 1) ↦ v (j.1 + 1))) i +
        boundaryVec (M - 1) sub sup (v 0) (v M) i =
      sup * v (i.1 + 2) + diag * v (i.1 + 1) + sub * v i.1 := by
  have hM_eq : M - 1 + 1 = M := by omega
  dsimp only [Matrix.mulVec, dotProduct]
  simp only [tridiagMatrix_apply, boundaryVec_apply]
  have h_split : ∀ j : Fin (M - 1),
      (if i.1 = j.1 then diag else if i.1 + 1 = j.1 then sup
        else if j.1 + 1 = i.1 then sub else 0) * v (j.1 + 1) =
      (if j = i then diag * v (i.1 + 1) else 0) +
        (if j.1 = i.1 + 1 then sup * v (i.1 + 2) else 0) +
        (if j.1 + 1 = i.1 then sub * v i.1 else 0) := by
    intro j
    split_ifs <;> try simp only [add_zero, zero_add, zero_mul]
    all_goals first | omega |
      exact congrArg (fun k ↦ diag * v k) (by omega) |
      exact congrArg (fun k ↦ sup * v k) (by omega) |
      exact congrArg (fun k ↦ sub * v k) (by omega)
  simp_rw [h_split, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have s2 : (∑ j : Fin (M - 1), if j.1 = i.1 + 1 then sup * v (i.1 + 2) else 0) =
      if i.1 + 1 < M - 1 then sup * v (i.1 + 2) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k = i.1 + 1 then sup * v (i.1 + 2) else 0),
      Finset.sum_ite_eq']
    simp [Finset.mem_range]
  have s3 : (∑ j : Fin (M - 1), if j.1 + 1 = i.1 then sub * v i.1 else 0) =
      if 0 < i.1 then sub * v i.1 else 0 := by
    have h_eq : ∀ j : Fin (M - 1),
        (if j.1 + 1 = i.1 then sub * v i.1 else 0) =
          if 0 < i.1 then (if j.1 = i.1 - 1 then sub * v i.1 else 0) else 0 := by
      intro j; split_ifs <;> first | rfl | omega
    simp_rw [h_eq]
    by_cases hi0 : 0 < i.1
    · simp only [hi0, ite_true]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k = i.1 - 1 then sub * v i.1 else 0),
        Finset.sum_ite_eq']
      have hlt : i.1 - 1 < M - 1 := by omega
      simp [Finset.mem_range, hlt]
    · simp [hi0]
  rw [s2, s3]
  have hi_lt := i.2
  split_ifs <;> first | omega |
    (rw [congrArg v (by omega : i.1 = 0), congrArg v (by omega : i.1 + 2 = M)]; ring) |
    (rw [congrArg v (by omega : i.1 = 0)]; ring) |
    (rw [congrArg v (by omega : i.1 + 2 = M)]; ring) | ring

lemma correctedCNWeightedLHS_def (α Δτ : ℝ) (v : ℕ → ℕ → ℝ) (n m : ℕ) :
    correctedCNWeightedLHS α Δτ v n m =
      ∑ k ∈ Finset.Icc 1 (n + 1), (v (n + 2 - k) m - v (n + 1 - k) m) *
        Real.exp (-(α / (1 - α)) * (k : ℝ) * Δτ) := rfl

/-- Exact telescoping identity rewriting `correctedCNWeightedLHS` in terms of `v (n + 1)` and
non-negative memory weights `q ^ j * (1 - q)` on `v (n + 1 - j)` (for `1 ≤ j ≤ n`) and
`q ^ (n + 1)` on `v 0`, where `q = exp (-(α / (1 - α)) * Δτ)`. -/
theorem correctedCNWeightedLHS_eq_sub_history (α Δτ : ℝ) (v : ℕ → ℕ → ℝ) (n m : ℕ) :
    let q := Real.exp (-(α / (1 - α)) * Δτ)
    correctedCNWeightedLHS α Δτ v n m =
      q * v (n + 1) m -
        (∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * v (n + 1 - j) m) -
        q ^ (n + 1) * v 0 m := by
  intro q
  have hq_pow : ∀ k : ℕ, Real.exp (-(α / (1 - α)) * (k : ℝ) * Δτ) = q ^ k := fun k ↦ by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [correctedCNWeightedLHS_def]
  simp_rw [hq_pow, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ k ∈ Finset.Icc 1 (n + 1), v (n + 2 - k) m * q ^ k =
      q * v (n + 1) m + ∑ j ∈ Finset.Icc 1 n, q ^ (j + 1) * v (n + 1 - j) m := by
    have hsplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), show n + 2 - 1 = n + 1 by omega, pow_one,
      mul_comm (v (n + 1) m) q]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩, by omega⟩) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · rw [Finset.mem_Icc] at hk
      rw [show k - 1 + 1 = k by omega, show n + 1 - (k - 1) = n + 2 - k by omega, mul_comm]
  have h2 : ∑ k ∈ Finset.Icc 1 (n + 1), v (n + 1 - k) m * q ^ k =
      (∑ j ∈ Finset.Icc 1 n, q ^ j * v (n + 1 - j) m) + q ^ (n + 1) * v 0 m := by
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, mul_comm (v 0 m) (q ^ (n + 1)),
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  have hdiff : (∑ j ∈ Finset.Icc 1 n, q ^ (j + 1) * v (n + 1 - j) m) -
      (∑ j ∈ Finset.Icc 1 n, q ^ j * v (n + 1 - j) m) =
      -(∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * v (n + 1 - j) m) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]; ring
  linarith

/-- Matrix-vector step equation (`\eqref{axw}`) for the $t_{n+1}$-shifted implicit Crank–Nicolson
scheme, expressing `(q I - W_n) V_{n+1}` in terms of `boundaryVec`, the exponential memory
history sum, and level-`n` grid values. -/
theorem correctedCN_step_matrix_eq (p : BlackScholesParams) {M : ℕ} (hM : 2 ≤ M)
    (α Δy Δτ xfPrev xfNext : ℝ) (v : ℕ → ℕ → ℝ) (n : ℕ)
    (hscheme : ∀ m, 1 ≤ m → m ≤ M - 1 →
      correctedCNWeightedLHS α Δτ v n m = cnWeightedRHS p α Δy Δτ xfPrev xfNext v n m)
    (i : Fin (M - 1)) :
    let q := Real.exp (-(α / (1 - α)) * Δτ)
    let A := coeffA p α Δy Δτ xfPrev xfNext
    let B := coeffB p α Δy Δτ
    let C := coeffC p α Δy Δτ xfPrev xfNext
    (Matrix.mulVec (tridiagMatrix (M - 1) (-C) (q - B) (-A))
        (fun j : Fin (M - 1) ↦ v (n + 1) (j.1 + 1))) i =
      (∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * v (n + 1 - j) (i.1 + 1)) +
        q ^ (n + 1) * v 0 (i.1 + 1) +
        A * v n (i.1 + 2) + B * v n (i.1 + 1) + C * v n i.1 -
        boundaryVec (M - 1) (-C) (-A) (v (n + 1) 0) (v (n + 1) M) i := by
  intro q A B C
  have h_mv := mulVec_tridiagMatrix_add_boundary hM (-C) (q - B) (-A) (v (n + 1)) i
  have h_sch := hscheme (i.1 + 1) (by omega) (by have := i.2; omega)
  rw [correctedCNWeightedLHS_eq_sub_history, cnWeightedRHS_def] at h_sch
  rw [show i.1 + 1 + 1 = i.1 + 2 by omega, show i.1 + 1 - 1 = i.1 by omega] at h_sch
  dsimp only [q, A, B, C] at *
  linarith

/-- Explicit matrix-inverse form (`\eqref{axw1}`) of the $t_{n+1}$-shifted Crank–Nicolson step
when the tridiagonal system matrix `tridiagMatrix (M - 1) (-C) (q - B) (-A)` is a unit. -/
theorem correctedCN_step_inv_eq (p : BlackScholesParams) {M : ℕ} (hM : 2 ≤ M)
    (α Δy Δτ xfPrev xfNext : ℝ) (v : ℕ → ℕ → ℝ) (n : ℕ)
    (hscheme : ∀ m, 1 ≤ m → m ≤ M - 1 →
      correctedCNWeightedLHS α Δτ v n m = cnWeightedRHS p α Δy Δτ xfPrev xfNext v n m)
    (hunit : IsUnit (tridiagMatrix (M - 1) (-coeffC p α Δy Δτ xfPrev xfNext)
      (Real.exp (-(α / (1 - α)) * Δτ) - coeffB p α Δy Δτ) (-coeffA p α Δy Δτ xfPrev xfNext))) :
    let q := Real.exp (-(α / (1 - α)) * Δτ)
    let A := coeffA p α Δy Δτ xfPrev xfNext
    let B := coeffB p α Δy Δτ
    let C := coeffC p α Δy Δτ xfPrev xfNext
    (fun j : Fin (M - 1) ↦ v (n + 1) (j.1 + 1)) =
      Matrix.mulVec (tridiagMatrix (M - 1) (-C) (q - B) (-A))⁻¹
        (fun i : Fin (M - 1) ↦
          (∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * v (n + 1 - j) (i.1 + 1)) +
            q ^ (n + 1) * v 0 (i.1 + 1) +
            A * v n (i.1 + 2) + B * v n (i.1 + 1) + C * v n i.1 -
            boundaryVec (M - 1) (-C) (-A) (v (n + 1) 0) (v (n + 1) M) i) := by
  intro q A B C
  let W := tridiagMatrix (M - 1) (-C) (q - B) (-A)
  have h_vec := funext (correctedCN_step_matrix_eq p hM α Δy Δτ xfPrev xfNext v n hscheme)
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hunit
  calc (fun j : Fin (M - 1) ↦ v (n + 1) (j.1 + 1))
      = Matrix.mulVec (W⁻¹ * W) _ := by rw [Matrix.nonsing_inv_mul W hdet, Matrix.one_mulVec]
    _ = Matrix.mulVec W⁻¹ (Matrix.mulVec W _) := (Matrix.mulVec_mulVec _ W⁻¹ W).symm
    _ = Matrix.mulVec W⁻¹ _ := by rw [h_vec]

/-! ### 4. Boundary Elimination and Free-Boundary Update -/

/-- Consistent numerator `Ω₁` for the free-boundary update `X_f^{n+1}` obtained from
central ghost-node elimination at `m = 0` and the `m = 1` interior step. -/
def xfConsistentNumer (p : BlackScholesParams) (α Δy Δτ : ℝ)
    (v2n v2n1 v0n v0n1 xfn : ℝ) (histV histXf : ℝ) : ℝ :=
  histV - schemeWeight α Δτ *
    ((p.σ ^ 2 / (4 * Δy ^ 2)) * (v2n1 + v0n1 + v2n + v0n) +
      ((p.r - p.σ ^ 2 / 2) / (4 * Δy) - 1 / (4 * Δy * Δτ)) * (v2n1 - v0n1 + v2n - v0n) -
      ((p.σ ^ 2 / Δy ^ 2 + p.r) / 2) *
        ((2 * Δy ^ 2 / p.σ ^ 2) * (-histXf - (p.σ ^ 2 / 2) * xfn - xfn / Δτ + p.r) -
          (Δy + 1) * xfn + 2))

lemma xfConsistentNumer_def (p : BlackScholesParams) (α Δy Δτ : ℝ)
    (v2n v2n1 v0n v0n1 xfn histV histXf : ℝ) :
    xfConsistentNumer p α Δy Δτ v2n v2n1 v0n v0n1 xfn histV histXf =
      histV - schemeWeight α Δτ *
        ((p.σ ^ 2 / (4 * Δy ^ 2)) * (v2n1 + v0n1 + v2n + v0n) +
          ((p.r - p.σ ^ 2 / 2) / (4 * Δy) - 1 / (4 * Δy * Δτ)) * (v2n1 - v0n1 + v2n - v0n) -
          ((p.σ ^ 2 / Δy ^ 2 + p.r) / 2) *
            ((2 * Δy ^ 2 / p.σ ^ 2) * (-histXf - (p.σ ^ 2 / 2) * xfn - xfn / Δτ + p.r) -
              (Δy + 1) * xfn + 2)) := by
  rw [xfConsistentNumer]

/-- Consistent denominator `Ω₂` for the free-boundary update `X_f^{n+1}`. -/
def xfConsistentDenom (p : BlackScholesParams) (α Δy Δτ : ℝ)
    (v2n v2n1 v0n v0n1 xfn : ℝ) : ℝ :=
  (schemeWeight α Δτ / 2) *
    ((v2n1 - v0n1 + v2n - v0n) / (2 * Δτ * Δy * xfn) -
      (p.σ ^ 2 / Δy ^ 2 + p.r) * (2 * Δy ^ 2 / (Δτ * p.σ ^ 2) - (Δy + 1)))

lemma xfConsistentDenom_def (p : BlackScholesParams) (α Δy Δτ : ℝ)
    (v2n v2n1 v0n v0n1 xfn : ℝ) :
    xfConsistentDenom p α Δy Δτ v2n v2n1 v0n v0n1 xfn =
      (schemeWeight α Δτ / 2) *
        ((v2n1 - v0n1 + v2n - v0n) / (2 * Δτ * Δy * xfn) -
          (p.σ ^ 2 / Δy ^ 2 + p.r) * (2 * Δy ^ 2 / (Δτ * p.σ ^ 2) - (Δy + 1))) := by
  rw [xfConsistentDenom]

/-- Printed denominator `Ω₂` from `\eqref{x_f}` (lines 538 and 546), which omits `Δy` in
`Δy + 1`. -/
def xfDenominator (p : BlackScholesParams) (α Δy Δτ : ℝ)
    (v2n v2n1 v0n v0n1 xfn : ℝ) : ℝ :=
  (schemeWeight α Δτ / 2) *
    ((v2n1 - v0n1 + v2n - v0n) / (2 * Δτ * Δy * xfn) -
      (p.σ ^ 2 / Δy ^ 2 + p.r) * (2 * Δy ^ 2 / (Δτ * p.σ ^ 2) - 1))

lemma xfDenominator_def (p : BlackScholesParams) (α Δy Δτ : ℝ)
    (v2n v2n1 v0n v0n1 xfn : ℝ) :
    xfDenominator p α Δy Δτ v2n v2n1 v0n v0n1 xfn =
      (schemeWeight α Δτ / 2) *
        ((v2n1 - v0n1 + v2n - v0n) / (2 * Δτ * Δy * xfn) -
          (p.σ ^ 2 / Δy ^ 2 + p.r) * (2 * Δy ^ 2 / (Δτ * p.σ ^ 2) - 1)) := by
  rw [xfDenominator]

/-- Algebraic elimination of the ghost node `v^{-1}` at `m = 0` (`\eqref{eq16}`–`\eqref{eq17}`). -/
theorem ghostElimination_bdry_eq (p : BlackScholesParams) {Δy Δτ xfn xfNext : ℝ}
    (hΔy : Δy ≠ 0) {v1n v1n1 v0n v0n1 vNeg1n vNeg1n1 histXf : ℝ}
    (h_grad : (v1n1 - vNeg1n1 + v1n - vNeg1n) / (2 * Δy) = -(xfNext + xfn))
    (hv0n : v0n = 1 - xfn) (hv0n1 : v0n1 = 1 - xfNext)
    (h_pde : -histXf - (1 / 2) * p.σ ^ 2 *
        (((v1n1 - 2 * v0n1 + vNeg1n1) / Δy ^ 2 + (v1n - 2 * v0n + vNeg1n) / Δy ^ 2) / 2) -
        (p.σ ^ 2 / 2) * xfn + (xfNext - xfn) / Δτ + p.r = 0) :
    v1n1 + v1n =
      (2 * Δy ^ 2 / p.σ ^ 2) * (-histXf - (p.σ ^ 2 / 2) * xfn + (xfNext - xfn) / Δτ + p.r) -
        (Δy + 1) * (xfNext + xfn) + 2 := by
  have hσ : p.σ ≠ 0 := p.hσ.ne'
  have hghost : vNeg1n1 + vNeg1n = v1n1 + v1n + 2 * Δy * (xfNext + xfn) := by
    have h1 : v1n1 - vNeg1n1 + v1n - vNeg1n = -(xfNext + xfn) * (2 * Δy) :=
      (div_eq_iff (mul_ne_zero (by norm_num) hΔy)).mp h_grad
    linarith
  have havg :
      ((v1n1 - 2 * v0n1 + vNeg1n1) / Δy ^ 2 + (v1n - 2 * v0n + vNeg1n) / Δy ^ 2) / 2 =
        (v1n1 + v1n + (Δy + 1) * (xfNext + xfn) - 2) / Δy ^ 2 := by
    rw [hv0n, hv0n1]
    field_simp [hΔy]
    linear_combination hghost
  rw [havg] at h_pde
  have h_pde' :
      (p.σ ^ 2 / (2 * Δy ^ 2)) * (v1n1 + v1n + (Δy + 1) * (xfNext + xfn) - 2) =
        -histXf - (p.σ ^ 2 / 2) * xfn + (xfNext - xfn) / Δτ + p.r := by
    have h_alg : (1 / 2 : ℝ) * p.σ ^ 2 *
        ((v1n1 + v1n + (Δy + 1) * (xfNext + xfn) - 2) / Δy ^ 2) =
        (p.σ ^ 2 / (2 * Δy ^ 2)) * (v1n1 + v1n + (Δy + 1) * (xfNext + xfn) - 2) := by ring
    linarith
  calc v1n1 + v1n
      = (v1n1 + v1n + (Δy + 1) * (xfNext + xfn) - 2) - (Δy + 1) * (xfNext + xfn) + 2 := by ring
    _ = (2 * Δy ^ 2 / p.σ ^ 2) *
          ((p.σ ^ 2 / (2 * Δy ^ 2)) * (v1n1 + v1n + (Δy + 1) * (xfNext + xfn) - 2)) -
          (Δy + 1) * (xfNext + xfn) + 2 := by
        field_simp [hΔy, hσ]
    _ = (2 * Δy ^ 2 / p.σ ^ 2) * (-histXf - (p.σ ^ 2 / 2) * xfn + (xfNext - xfn) / Δτ + p.r) -
          (Δy + 1) * (xfNext + xfn) + 2 := by
        rw [h_pde']

private lemma xfConsistentDenom_neg (p : BlackScholesParams) {α Δy Δτ xfn : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) (hxfn : 0 < xfn)
    {v2n v2n1 v0n v0n1 : ℝ} (hmono_n : v2n ≤ v0n) (hmono_n1 : v2n1 ≤ v0n1)
    (hcfl : Δτ * p.σ ^ 2 * (Δy + 1) < 2 * Δy ^ 2) :
    xfConsistentDenom p α Δy Δτ v2n v2n1 v0n v0n1 xfn < 0 := by
  rw [xfConsistentDenom_def]
  have hw : 0 < schemeWeight α Δτ := schemeWeight_pos hα0 hα1 hΔτ
  have hden_pos : 0 < 2 * Δτ * Δy * xfn := by positivity
  have hterm1 : (v2n1 - v0n1 + v2n - v0n) / (2 * Δτ * Δy * xfn) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
  have hfac1 : 0 < p.σ ^ 2 / Δy ^ 2 + p.r :=
    add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos p.hσ) (sq_pos_of_pos hΔy)) p.hr
  have hfac2 : 0 < 2 * Δy ^ 2 / (Δτ * p.σ ^ 2) - (Δy + 1) := by
    have hden2 : 0 < Δτ * p.σ ^ 2 := mul_pos hΔτ (sq_pos_of_pos p.hσ)
    rw [sub_pos, lt_div_iff₀ hden2]
    linarith
  have hprod : 0 < (p.σ ^ 2 / Δy ^ 2 + p.r) * (2 * Δy ^ 2 / (Δτ * p.σ ^ 2) - (Δy + 1)) :=
    mul_pos hfac1 hfac2
  exact mul_neg_of_pos_of_neg (div_pos hw (by norm_num)) (by linarith)

/-- **Nonvanishing of the free-boundary denominator `Ω₂`** (Section 2.4, line 549): whenever
`v` is spatially non-increasing at `m = 0, 2` (`v2n ≤ v0n` and `v2n1 ≤ v0n1`), `xfn > 0`, and
`Δτ * p.σ ^ 2 * (Δy + 1) < 2 * Δy ^ 2`, we have `xfConsistentDenom < 0` and hence
`xfConsistentDenom ≠ 0`. -/
theorem xfConsistentDenom_ne_zero (p : BlackScholesParams) {α Δy Δτ xfn : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) (hxfn : 0 < xfn)
    {v2n v2n1 v0n v0n1 : ℝ} (hmono_n : v2n ≤ v0n) (hmono_n1 : v2n1 ≤ v0n1)
    (hcfl : Δτ * p.σ ^ 2 * (Δy + 1) < 2 * Δy ^ 2) :
    xfConsistentDenom p α Δy Δτ v2n v2n1 v0n v0n1 xfn ≠ 0 :=
  (xfConsistentDenom_neg p hα0 hα1 hΔy hΔτ hxfn hmono_n hmono_n1 hcfl).ne

/-- **Free-boundary elimination theorem** (`\eqref{eq16}`–`\eqref{x_f}`): eliminating the ghost
node `v^{-1}` via the smooth-pasting condition at `m = 0` and substituting `v^1_{n+1} + v^1_n` into
the `m = 1` interior equation reduces `X_f^{n+1}` to `xfConsistentNumer / xfConsistentDenom`
whenever `xfConsistentDenom ≠ 0`. -/
theorem xfConsistentUpdate_eq_div (p : BlackScholesParams) {α Δy Δτ xfn xfNext : ℝ}
    (hΔy : Δy ≠ 0) (hΔτ : Δτ ≠ 0) (hxfn : xfn ≠ 0)
    {v2n v2n1 v1n v1n1 v0n v0n1 histV histXf : ℝ}
    (h_bdry : v1n1 + v1n =
      (2 * Δy ^ 2 / p.σ ^ 2) * (-histXf - (p.σ ^ 2 / 2) * xfn + (xfNext - xfn) / Δτ + p.r) -
        (Δy + 1) * (xfNext + xfn) + 2)
    (h_m1 : histV =
      coeffA p α Δy Δτ xfn xfNext * (v2n1 + v2n) +
        coeffB p α Δy Δτ * (v1n1 + v1n) +
        coeffC p α Δy Δτ xfn xfNext * (v0n1 + v0n))
    (hden : xfConsistentDenom p α Δy Δτ v2n v2n1 v0n v0n1 xfn ≠ 0) :
    xfNext =
      xfConsistentNumer p α Δy Δτ v2n v2n1 v0n v0n1 xfn histV histXf /
        xfConsistentDenom p α Δy Δτ v2n v2n1 v0n v0n1 xfn := by
  have hσ : p.σ ≠ 0 := p.hσ.ne'
  have hlin : xfConsistentDenom p α Δy Δτ v2n v2n1 v0n v0n1 xfn * xfNext =
      xfConsistentNumer p α Δy Δτ v2n v2n1 v0n v0n1 xfn histV histXf := by
    rw [xfConsistentDenom_def, xfConsistentNumer_def, h_m1, h_bdry, coeffA_def, coeffB_def,
      coeffC_def]
    field_simp [hΔy, hΔτ, hxfn, hσ]
    ring
  exact eq_div_of_mul_eq hden (by rwa [mul_comm])

/-- Positivity (`0 < X_f^{n+1}`) and non-increasing (`X_f^{n+1} ≤ X_f^n`) criteria for the
consistent free-boundary update when `xfConsistentDenom < 0`. -/
theorem xfConsistentUpdate_pos_and_le (p : BlackScholesParams) {α Δy Δτ xfn xfNext : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) (hxfn : 0 < xfn)
    {v2n v2n1 v1n v1n1 v0n v0n1 histV histXf : ℝ}
    (hmono_n : v2n ≤ v0n) (hmono_n1 : v2n1 ≤ v0n1)
    (hcfl : Δτ * p.σ ^ 2 * (Δy + 1) < 2 * Δy ^ 2)
    (h_bdry : v1n1 + v1n =
      (2 * Δy ^ 2 / p.σ ^ 2) * (-histXf - (p.σ ^ 2 / 2) * xfn + (xfNext - xfn) / Δτ + p.r) -
        (Δy + 1) * (xfNext + xfn) + 2)
    (h_m1 : histV =
      coeffA p α Δy Δτ xfn xfNext * (v2n1 + v2n) +
        coeffB p α Δy Δτ * (v1n1 + v1n) +
        coeffC p α Δy Δτ xfn xfNext * (v0n1 + v0n)) :
    (0 < xfNext ↔ xfConsistentNumer p α Δy Δτ v2n v2n1 v0n v0n1 xfn histV histXf < 0) ∧
      (xfNext ≤ xfn ↔
        xfn * xfConsistentDenom p α Δy Δτ v2n v2n1 v0n v0n1 xfn ≤
          xfConsistentNumer p α Δy Δτ v2n v2n1 v0n v0n1 xfn histV histXf) := by
  have hden_neg : xfConsistentDenom p α Δy Δτ v2n v2n1 v0n v0n1 xfn < 0 :=
    xfConsistentDenom_neg p hα0 hα1 hΔy hΔτ hxfn hmono_n hmono_n1 hcfl
  have hxf_eq : xfNext =
      xfConsistentNumer p α Δy Δτ v2n v2n1 v0n v0n1 xfn histV histXf /
        xfConsistentDenom p α Δy Δτ v2n v2n1 v0n v0n1 xfn :=
    xfConsistentUpdate_eq_div p hΔy.ne' hΔτ.ne' hxfn.ne' h_bdry h_m1 hden_neg.ne
  rw [hxf_eq]
  refine ⟨?_, div_le_iff_of_neg hden_neg⟩
  constructor <;> intro h
  · by_contra hge
    push Not at hge
    linarith [div_nonpos_of_nonneg_of_nonpos hge hden_neg.le]
  · exact div_pos_of_neg_of_neg h hden_neg

/-- Grid-indexed `xfConsistentDenom_ne_zero` evaluated on `v : ℕ → ℕ → ℝ` and `xf : ℕ → ℝ`. -/
theorem xfConsistentDenom_grid_ne_zero (p : BlackScholesParams) {α Δy Δτ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) (v : ℕ → ℕ → ℝ) (xf : ℕ → ℝ) (n : ℕ)
    (hxfn : 0 < xf n) (hmono_n : v n 2 ≤ v n 0) (hmono_n1 : v (n + 1) 2 ≤ v (n + 1) 0)
    (hcfl : Δτ * p.σ ^ 2 * (Δy + 1) < 2 * Δy ^ 2) :
    xfConsistentDenom p α Δy Δτ (v n 2) (v (n + 1) 2) (v n 0) (v (n + 1) 0) (xf n) ≠ 0 :=
  xfConsistentDenom_ne_zero p hα0 hα1 hΔy hΔτ hxfn hmono_n hmono_n1 hcfl

/-- Grid-indexed `xfConsistentUpdate_eq_div` evaluated on `v : ℕ → ℕ → ℝ` and `xf : ℕ → ℝ`. -/
theorem xfConsistentUpdate_grid_eq_div (p : BlackScholesParams) {α Δy Δτ : ℝ} (hΔy : Δy ≠ 0)
    (hΔτ : Δτ ≠ 0) (v : ℕ → ℕ → ℝ) (xf : ℕ → ℝ) (n : ℕ) (hxfn : xf n ≠ 0) {histV histXf : ℝ}
    (h_bdry : v (n + 1) 1 + v n 1 =
      (2 * Δy ^ 2 / p.σ ^ 2) *
          (-histXf - (p.σ ^ 2 / 2) * xf n + (xf (n + 1) - xf n) / Δτ + p.r) -
        (Δy + 1) * (xf (n + 1) + xf n) + 2)
    (h_m1 : histV = coeffA p α Δy Δτ (xf n) (xf (n + 1)) * (v (n + 1) 2 + v n 2) +
      coeffB p α Δy Δτ * (v (n + 1) 1 + v n 1) +
      coeffC p α Δy Δτ (xf n) (xf (n + 1)) * (v (n + 1) 0 + v n 0))
    (hden : xfConsistentDenom p α Δy Δτ
      (v n 2) (v (n + 1) 2) (v n 0) (v (n + 1) 0) (xf n) ≠ 0) :
    xf (n + 1) = xfConsistentNumer p α Δy Δτ
        (v n 2) (v (n + 1) 2) (v n 0) (v (n + 1) 0) (xf n) histV histXf /
      xfConsistentDenom p α Δy Δτ (v n 2) (v (n + 1) 2) (v n 0) (v (n + 1) 0) (xf n) :=
  xfConsistentUpdate_eq_div p hΔy hΔτ hxfn h_bdry h_m1 hden

/-- Grid-indexed `xfConsistentUpdate_pos_and_le` evaluated on `v : ℕ → ℕ → ℝ` and `xf : ℕ → ℝ`. -/
theorem xfConsistentUpdate_grid_pos_and_le (p : BlackScholesParams) {α Δy Δτ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) (v : ℕ → ℕ → ℝ) (xf : ℕ → ℝ) (n : ℕ)
    (hxfn : 0 < xf n) {histV histXf : ℝ} (hmono_n : v n 2 ≤ v n 0)
    (hmono_n1 : v (n + 1) 2 ≤ v (n + 1) 0) (hcfl : Δτ * p.σ ^ 2 * (Δy + 1) < 2 * Δy ^ 2)
    (h_bdry : v (n + 1) 1 + v n 1 =
      (2 * Δy ^ 2 / p.σ ^ 2) *
          (-histXf - (p.σ ^ 2 / 2) * xf n + (xf (n + 1) - xf n) / Δτ + p.r) -
        (Δy + 1) * (xf (n + 1) + xf n) + 2)
    (h_m1 : histV = coeffA p α Δy Δτ (xf n) (xf (n + 1)) * (v (n + 1) 2 + v n 2) +
      coeffB p α Δy Δτ * (v (n + 1) 1 + v n 1) +
      coeffC p α Δy Δτ (xf n) (xf (n + 1)) * (v (n + 1) 0 + v n 0)) :
    (0 < xf (n + 1) ↔ xfConsistentNumer p α Δy Δτ
      (v n 2) (v (n + 1) 2) (v n 0) (v (n + 1) 0) (xf n) histV histXf < 0) ∧
    (xf (n + 1) ≤ xf n ↔ xf n * xfConsistentDenom p α Δy Δτ
      (v n 2) (v (n + 1) 2) (v n 0) (v (n + 1) 0) (xf n) ≤ xfConsistentNumer p α Δy Δτ
      (v n 2) (v (n + 1) 2) (v n 0) (v (n + 1) 0) (xf n) histV histXf) :=
  xfConsistentUpdate_pos_and_le p hα0 hα1 hΔy hΔτ hxfn hmono_n hmono_n1 hcfl h_bdry h_m1

/-- Concrete witness showing that at `Δτ = 2 * Δy^2 / σ^2` on `paperBenchmarkParams` with flat
boundary values, the printed denominator `xfDenominator` vanishes while `xfConsistentDenom` is
strictly positive and nonzero. -/
theorem xfDenominator_zero_witness :
    let dy : ℝ := 1 / 10
    let dt : ℝ := 2 * dy ^ 2 / paperBenchmarkParams.σ ^ 2
    xfDenominator paperBenchmarkParams (1 / 2) dy dt 0 0 0 0 1 = 0 ∧
      0 < xfConsistentDenom paperBenchmarkParams (1 / 2) dy dt 0 0 0 0 1 ∧
      xfConsistentDenom paperBenchmarkParams (1 / 2) dy dt 0 0 0 0 1 ≠ 0 := by
  intro dy dt
  have hdt_eq : dt = 1 / 2 := by
    dsimp only [dt, dy]; simp only [paperBenchmarkParams_σ]; norm_num
  have hsw : 0 < schemeWeight (1 / 2) dt := by
    rw [hdt_eq]; exact schemeWeight_pos (by norm_num) (by norm_num) (by norm_num)
  have h1 : xfDenominator paperBenchmarkParams (1 / 2) dy dt 0 0 0 0 1 = 0 := by
    rw [xfDenominator_def, hdt_eq]; dsimp only [dy]
    simp only [paperBenchmarkParams_σ, paperBenchmarkParams_r]; norm_num
  have h2 : 0 < xfConsistentDenom paperBenchmarkParams (1 / 2) dy dt 0 0 0 0 1 := by
    rw [xfConsistentDenom_def, hdt_eq]; dsimp only [dy]
    simp only [paperBenchmarkParams_σ, paperBenchmarkParams_r]; norm_num
    rw [hdt_eq] at hsw; linarith
  exact ⟨h1, h2, h2.ne'⟩

/-- Unconditional joint non-degenerate witness for `xfConsistentDenom_ne_zero` and
`xfConsistentUpdate_eq_div` on `paperBenchmarkParams`. -/
theorem xfConsistentUpdate_witness :
    let α : ℝ := 1 / 2
    let dy : ℝ := 1 / 10
    let dt : ℝ := 1 / 4
    let xfn : ℝ := 4 / 5
    let xfNext : ℝ := 3 / 4
    let v2n : ℝ := 1 / 10
    let v2n1 : ℝ := 1 / 8
    let v1n : ℝ := 1 / 10
    let v1n1 : ℝ := 14 / 125
    let v0n : ℝ := 1 / 5
    let v0n1 : ℝ := 1 / 4
    let histXf : ℝ := 1 / 20
    let histV : ℝ :=
      coeffA paperBenchmarkParams α dy dt xfn xfNext * (v2n1 + v2n) +
        coeffB paperBenchmarkParams α dy dt * (v1n1 + v1n) +
        coeffC paperBenchmarkParams α dy dt xfn xfNext * (v0n1 + v0n)
    xfConsistentDenom paperBenchmarkParams α dy dt v2n v2n1 v0n v0n1 xfn ≠ 0 ∧
      xfNext =
        xfConsistentNumer paperBenchmarkParams α dy dt v2n v2n1 v0n v0n1 xfn histV histXf /
          xfConsistentDenom paperBenchmarkParams α dy dt v2n v2n1 v0n v0n1 xfn := by
  intro α dy dt xfn xfNext v2n v2n1 v1n v1n1 v0n v0n1 histXf histV
  have hcfl : dt * paperBenchmarkParams.σ ^ 2 * (dy + 1) < 2 * dy ^ 2 := by
    dsimp only [dt, dy]; simp only [paperBenchmarkParams_σ]; norm_num
  have hden : xfConsistentDenom paperBenchmarkParams α dy dt v2n v2n1 v0n v0n1 xfn ≠ 0 :=
    xfConsistentDenom_ne_zero paperBenchmarkParams (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcfl
  have h_bdry : v1n1 + v1n =
      (2 * dy ^ 2 / paperBenchmarkParams.σ ^ 2) *
        (-histXf - (paperBenchmarkParams.σ ^ 2 / 2) * xfn +
          (xfNext - xfn) / dt + paperBenchmarkParams.r) -
        (dy + 1) * (xfNext + xfn) + 2 := by
    dsimp only [dy, dt, xfn, xfNext, v1n, v1n1, histXf]
    simp only [paperBenchmarkParams_σ, paperBenchmarkParams_r]; norm_num
  exact ⟨hden, xfConsistentUpdate_eq_div paperBenchmarkParams (by norm_num) (by norm_num)
    (by norm_num) h_bdry rfl hden⟩

end

end Papers.arxiv_2512_06214
