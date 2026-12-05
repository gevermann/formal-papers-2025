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

public import Papers.arxiv_2507_06551.Defs
public import PaperLib.Analysis.Fourier.CyclicPlancherel

import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Periodic Discrete Operator Properties, Mass Conservation, and Fourier Comparison

Properties of the periodic circulant IMVL discrete operators on `ZMod J → ℝ` (`[NeZero J]`),
under standard Lean axioms:

* **Operator algebra, symmetry, and commutativity**: zero-sum and sum-preservation identities,
  circulant commutativity of `avgOp`, `nodeDiffOp`, `stagDiffCellToNodeOp`, and
  `stagDiffNodeToCellOp`, and symmetry of `avgOp`.
* **Lemma 4.1 & `avgInvOp`**: inner product and squared $L^2$ bounds in terms
  of the repaired coercivity radius `coercivityRadius` and `upperRadius`, injectivity of `avgOp`,
  and construction of the inverse averaging operator `avgInvOp`.
* **Lemma 4.3**: commutativity, symmetry, positive definiteness, sum
  preservation, and norm bounds for `avgInvOp`.
* **Theorem 4.1 & 4-equation equivalence**: discrete mass conservation
  `mass_conservation` and equivalence `firstOrder_iff_reduced` between the 4-equation first-order
  formulation and the reduced 2-equation formulation.
* **Lemma 4.2**: discrete integration by parts for staggered differences.
* **Lemma 4.4**: $O(h^{-2})$ $L^2$ bound for `nodeDiffOp`.
* **Lemma 4.5**: convex integral functional `upsilon` and its four
  inequalities under `(H4)` for all real arguments.
* **Discrete Fourier comparison**: `h`-independent bound on `nodeDiffOp J mStar h (u * g)` in
  terms of `stagDiffNodeToCellOp J m h g` and `g` for `m ^ 2 < 7 / 2` and Lipschitz periodic `u`,
  plus `periodic_contDiff_bounds` for `C^1` periodic velocities.

## Source correspondence

* Section 4.1 (`Manuscript.tex:817-865`): Theorem 4.1 (`mass_conservation`).
* Section 4.2 (`Manuscript.tex:866-950, 1011-1035`): Lemmas 4.1–4.5.

## Formalization Notes

* Lemma 4.1 (`\label{lem-3.1}`, `Manuscript.tex:869`) omits absolute values in `R_a`; the bounds
  here use the repaired `coercivityRadius m a2 = coeffA0 m a2 - 2*|coeffA1 m a2| - 2*|a2|`.
* The paper bounds `\mathcal{H}(u C)` via Lemma 4.4 with an `h^{-2}` factor; the discrete
  Fourier comparison lemma supplies the mesh-independent bound needed for stability and
  convergence when `m ^ 2 < 7 / 2`.
-/

public section

namespace Papers.arxiv_2507_06551

open scoped BigOperators Matrix ZMod

/-! ### 1. Index-Shift Helpers, Sum Identities, Symmetry, and Commutativity -/

section OperatorAlgebra

private lemma sum_add_const {J : ℕ} [NeZero J] (v : ZMod J → ℝ) (k : ZMod J) :
    ∑ i : ZMod J, v (i + k) = ∑ i : ZMod J, v i :=
  Fintype.sum_equiv (Equiv.addRight k) _ _ fun _ ↦ rfl

private lemma sum_sub_const {J : ℕ} [NeZero J] (v : ZMod J → ℝ) (k : ZMod J) :
    ∑ i : ZMod J, v (i - k) = ∑ i : ZMod J, v i := by
  simpa only [sub_eq_add_neg] using sum_add_const v (-k)

private lemma sum_sq_add {J : ℕ} [NeZero J] (v : ZMod J → ℝ) (k : ZMod J) :
    ∑ i : ZMod J, (v (i + k)) ^ 2 = ∑ i : ZMod J, (v i) ^ 2 :=
  sum_add_const (fun x ↦ (v x) ^ 2) k

private lemma sum_sq_sub {J : ℕ} [NeZero J] (v : ZMod J → ℝ) (k : ZMod J) :
    ∑ i : ZMod J, (v (i - k)) ^ 2 = ∑ i : ZMod J, (v i) ^ 2 :=
  sum_sub_const (fun x ↦ (v x) ^ 2) k

private lemma sum_shift_mul {J : ℕ} [NeZero J] (f g : ZMod J → ℝ) (k : ZMod J) :
    ∑ i : ZMod J, f (i - k) * g i = ∑ i : ZMod J, f i * g (i + k) :=
  Fintype.sum_equiv (Equiv.subRight k) _ _ fun i ↦ by
    simp [Equiv.subRight_apply]

private lemma sum_add_mul {J : ℕ} [NeZero J] (f g : ZMod J → ℝ) (k : ZMod J) :
    ∑ i : ZMod J, f (i + k) * g i = ∑ i : ZMod J, f i * g (i - k) :=
  Fintype.sum_equiv (Equiv.addRight k) _ _ fun i ↦ by simp

private lemma circulant_mulVec_comm {J : ℕ} [NeZero J] (k₁ k₂ v : ZMod J → ℝ) :
    Matrix.circulant k₁ *ᵥ (Matrix.circulant k₂ *ᵥ v) =
      Matrix.circulant k₂ *ᵥ (Matrix.circulant k₁ *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.circulant_mul_comm, ← Matrix.mulVec_mulVec]

/-- The periodic averaging operator preserves the discrete sum over `ZMod J`. -/
theorem sum_avgOp (J : ℕ) [NeZero J] (m a2 : ℝ) (v : ZMod J → ℝ) :
    ∑ i : ZMod J, avgOp J m a2 v i = ∑ i : ZMod J, v i := by
  simp only [avgOp_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sub_const, sum_add_const]
  have hsum := coeffA_sum m a2
  linear_combination (∑ i : ZMod J, v i) * hsum

/-- The periodic node-centered difference operator has zero sum over `ZMod J`. -/
theorem sum_nodeDiffOp (J : ℕ) [NeZero J] (m h : ℝ) (w : ZMod J → ℝ) :
    ∑ i : ZMod J, nodeDiffOp J m h w i = 0 := by
  simp only [nodeDiffOp_apply, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_add_const, sum_sub_const]
  ring

/-- The periodic cell-to-node staggered difference operator has zero sum over `ZMod J`. -/
theorem sum_stagDiffCellToNodeOp (J : ℕ) [NeZero J] (m h : ℝ) (z : ZMod J → ℝ) :
    ∑ i : ZMod J, stagDiffCellToNodeOp J m h z i = 0 := by
  simp only [stagDiffCellToNodeOp_apply, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_add_const, sum_sub_const]
  ring

/-- The periodic node-to-cell staggered difference operator has zero sum over `ZMod J`. -/
theorem sum_stagDiffNodeToCellOp (J : ℕ) [NeZero J] (m h : ℝ) (c : ZMod J → ℝ) :
    ∑ i : ZMod J, stagDiffNodeToCellOp J m h c i = 0 := by
  simp only [stagDiffNodeToCellOp_apply, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_add_const, sum_sub_const]
  ring

/-- Symmetry of the averaging operator `avgOp` with respect to `gridInner`. -/
theorem avgOp_symm (J : ℕ) [NeZero J] (m a2 h : ℝ) (C₁ C₂ : ZMod J → ℝ) :
    gridInner h (avgOp J m a2 C₁) C₂ = gridInner h C₁ (avgOp J m a2 C₂) := by
  simp only [gridInner_apply, avgOp_apply]
  congr 1
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  have hpull : ∀ (a : ℝ) (f g : ZMod J → ℝ),
      ∑ i : ZMod J, f i * (a * g i) = a * ∑ i : ZMod J, f i * g i := fun a f g ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [mul_assoc, ← Finset.mul_sum, hpull]
  rw [sum_shift_mul C₁ C₂ 2, sum_shift_mul C₁ C₂ 1,
    sum_add_mul C₁ C₂ 1, sum_add_mul C₁ C₂ 2]
  ring

/-- Any two periodic averaging operators commute. -/
theorem avgOp_comm (J : ℕ) [NeZero J] (m₁ a2₁ m₂ a2₂ : ℝ) (v : ZMod J → ℝ) :
    avgOp J m₁ a2₁ (avgOp J m₂ a2₂ v) = avgOp J m₂ a2₂ (avgOp J m₁ a2₁ v) := by
  rw [avgOp_eq_circulant_mulVec, avgOp_eq_circulant_mulVec,
    avgOp_eq_circulant_mulVec, avgOp_eq_circulant_mulVec]
  exact circulant_mulVec_comm _ _ v

/-- `avgOp` commutes with `nodeDiffOp`. -/
theorem avgOp_nodeDiffOp_comm (J : ℕ) [NeZero J] (m a2 m' h : ℝ) (v : ZMod J → ℝ) :
    avgOp J m a2 (nodeDiffOp J m' h v) = nodeDiffOp J m' h (avgOp J m a2 v) := by
  rw [avgOp_eq_circulant_mulVec, nodeDiffOp_eq_circulant_mulVec,
    nodeDiffOp_eq_circulant_mulVec, avgOp_eq_circulant_mulVec]
  exact circulant_mulVec_comm _ _ v

/-- `avgOp` commutes with `stagDiffCellToNodeOp`. -/
theorem avgOp_stagDiffCellToNodeOp_comm (J : ℕ) [NeZero J] (m a2 m' h : ℝ) (z : ZMod J → ℝ) :
    avgOp J m a2 (stagDiffCellToNodeOp J m' h z) =
      stagDiffCellToNodeOp J m' h (avgOp J m a2 z) := by
  rw [avgOp_eq_circulant_mulVec, stagDiffCellToNodeOp_eq_circulant_mulVec,
    stagDiffCellToNodeOp_eq_circulant_mulVec, avgOp_eq_circulant_mulVec]
  exact circulant_mulVec_comm _ _ z

/-- `avgOp` commutes with `stagDiffNodeToCellOp`. -/
theorem avgOp_stagDiffNodeToCellOp_comm (J : ℕ) [NeZero J] (m a2 m' h : ℝ) (c : ZMod J → ℝ) :
    avgOp J m a2 (stagDiffNodeToCellOp J m' h c) =
      stagDiffNodeToCellOp J m' h (avgOp J m a2 c) := by
  rw [avgOp_eq_circulant_mulVec, stagDiffNodeToCellOp_eq_circulant_mulVec,
    stagDiffNodeToCellOp_eq_circulant_mulVec, avgOp_eq_circulant_mulVec]
  exact circulant_mulVec_comm _ _ c

end OperatorAlgebra

/-! ### 2. Lemma 4.1, Injectivity, and `avgInvOp` -/

section Lemma41AndInverse

private lemma abs_mul_le_half_sum_sq (a x y : ℝ) :
    a * x * y ≤ |a| * (x ^ 2 / 2 + y ^ 2 / 2) := by
  have h1 : a * x * y ≤ |a| * (|x| * |y|) := by
    calc a * x * y ≤ |a * x * y| := le_abs_self _
      _ = |a| * (|x| * |y|) := by rw [abs_mul, abs_mul, mul_assoc]
  have hsq : 0 ≤ (|x| - |y|) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs, sq_abs] at hsq
  have h3 : |x| * |y| ≤ x ^ 2 / 2 + y ^ 2 / 2 := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg a))

private lemma neg_abs_mul_le (a x y : ℝ) :
    -(|a| * (x ^ 2 / 2 + y ^ 2 / 2)) ≤ a * x * y := by
  have h := abs_mul_le_half_sum_sq (-a) x y
  rw [abs_neg] at h
  linarith

private lemma weighted_sum_sq_five (w₁ w₂ w₃ w₄ w₅ y₁ y₂ y₃ y₄ y₅ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) (hw₅ : 0 ≤ w₅) :
    (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ + w₄ * y₄ + w₅ * y₅) ^ 2 ≤
      (w₁ + w₂ + w₃ + w₄ + w₅) *
        (w₁ * y₁ ^ 2 + w₂ * y₂ ^ 2 + w₃ * y₃ ^ 2 + w₄ * y₄ ^ 2 + w₅ * y₅ ^ 2) := by
  have hnonneg :
      0 ≤ w₁ * w₂ * (y₁ - y₂) ^ 2 + w₁ * w₃ * (y₁ - y₃) ^ 2 +
        w₁ * w₄ * (y₁ - y₄) ^ 2 + w₁ * w₅ * (y₁ - y₅) ^ 2 +
        w₂ * w₃ * (y₂ - y₃) ^ 2 + w₂ * w₄ * (y₂ - y₄) ^ 2 +
        w₂ * w₅ * (y₂ - y₅) ^ 2 + w₃ * w₄ * (y₃ - y₄) ^ 2 +
        w₃ * w₅ * (y₃ - y₅) ^ 2 + w₄ * w₅ * (y₄ - y₅) ^ 2 := by
    positivity
  linarith

private lemma sum_avg_mul_ge {J : ℕ} [NeZero J] (m a2 : ℝ) (C : ZMod J → ℝ) :
    coercivityRadius m a2 * ∑ i : ZMod J, (C i) ^ 2 ≤
      ∑ i : ZMod J, avgOp J m a2 C i * C i := by
  have hpt : ∀ i : ZMod J,
      coeffA0 m a2 * (C i) ^ 2 -
          |coeffA2 a2| * ((C (i - 2)) ^ 2 / 2 + (C i) ^ 2 / 2) -
          |coeffA1 m a2| * ((C (i - 1)) ^ 2 / 2 + (C i) ^ 2 / 2) -
          |coeffA1 m a2| * ((C (i + 1)) ^ 2 / 2 + (C i) ^ 2 / 2) -
          |coeffA2 a2| * ((C (i + 2)) ^ 2 / 2 + (C i) ^ 2 / 2) ≤
        avgOp J m a2 C i * C i := fun i ↦ by
    simp only [avgOp_apply]
    linarith [neg_abs_mul_le (coeffA2 a2) (C (i - 2)) (C i),
      neg_abs_mul_le (coeffA1 m a2) (C (i - 1)) (C i),
      neg_abs_mul_le (coeffA1 m a2) (C (i + 1)) (C i),
      neg_abs_mul_le (coeffA2 a2) (C (i + 2)) (C i)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod J))) fun i _ ↦ hpt i
  simp only [div_eq_mul_inv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [sum_sq_sub C 2, sum_sq_sub C 1, sum_sq_add C 1, sum_sq_add C 2] at hsum
  rw [coercivityRadius_apply]
  linarith

private lemma sum_avg_mul_le {J : ℕ} [NeZero J] (m a2 : ℝ) (C : ZMod J → ℝ) :
    ∑ i : ZMod J, avgOp J m a2 C i * C i ≤
      upperRadius m a2 * ∑ i : ZMod J, (C i) ^ 2 := by
  have hpt : ∀ i : ZMod J,
      avgOp J m a2 C i * C i ≤
        |coeffA0 m a2| * (C i) ^ 2 +
          |coeffA2 a2| * ((C (i - 2)) ^ 2 / 2 + (C i) ^ 2 / 2) +
          |coeffA1 m a2| * ((C (i - 1)) ^ 2 / 2 + (C i) ^ 2 / 2) +
          |coeffA1 m a2| * ((C (i + 1)) ^ 2 / 2 + (C i) ^ 2 / 2) +
          |coeffA2 a2| * ((C (i + 2)) ^ 2 / 2 + (C i) ^ 2 / 2) := fun i ↦ by
    simp only [avgOp_apply]
    have h0 : coeffA0 m a2 * C i * C i ≤ |coeffA0 m a2| * (C i) ^ 2 := by
      nlinarith [le_abs_self (coeffA0 m a2), sq_nonneg (C i)]
    linarith [abs_mul_le_half_sum_sq (coeffA2 a2) (C (i - 2)) (C i),
      abs_mul_le_half_sum_sq (coeffA1 m a2) (C (i - 1)) (C i),
      abs_mul_le_half_sum_sq (coeffA1 m a2) (C (i + 1)) (C i),
      abs_mul_le_half_sum_sq (coeffA2 a2) (C (i + 2)) (C i)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod J))) fun i _ ↦ hpt i
  simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [sum_sq_sub C 2, sum_sq_sub C 1, sum_sq_add C 1, sum_sq_add C 2] at hsum
  rw [upperRadius_apply]
  linarith

/-- Lower inner-product bound in Lemma 4.1. -/
theorem coercivityRadius_mul_gridNormSq_le_gridInner_avgOp (J : ℕ) [NeZero J]
    (m a2 : ℝ) {h : ℝ} (hh : 0 ≤ h) (C : ZMod J → ℝ) :
    coercivityRadius m a2 * gridNormSq h C ≤ gridInner h (avgOp J m a2 C) C := by
  rw [gridNormSq_eq_sum_sq, gridInner_apply]
  have hmul := mul_le_mul_of_nonneg_left (sum_avg_mul_ge m a2 C) hh
  linarith

/-- Upper inner-product bound in Lemma 4.1. -/
theorem gridInner_avgOp_le_upperRadius_mul_gridNormSq (J : ℕ) [NeZero J]
    (m a2 : ℝ) {h : ℝ} (hh : 0 ≤ h) (C : ZMod J → ℝ) :
    gridInner h (avgOp J m a2 C) C ≤ upperRadius m a2 * gridNormSq h C := by
  rw [gridNormSq_eq_sum_sq, gridInner_apply]
  have hmul := mul_le_mul_of_nonneg_left (sum_avg_mul_le m a2 C) hh
  linarith

/-- Lower $L^2$-norm bound in Lemma 4.1. -/
theorem coercivityRadius_sq_mul_gridNormSq_le_gridNormSq_avgOp (J : ℕ) [NeZero J]
    (m a2 : ℝ) {h : ℝ} (hh : 0 ≤ h) (hm : 0 ≤ coercivityRadius m a2) (C : ZMod J → ℝ) :
    (coercivityRadius m a2) ^ 2 * gridNormSq h C ≤ gridNormSq h (avgOp J m a2 C) := by
  have hN : 0 ≤ gridNormSq h C := gridNormSq_nonneg hh C
  rcases eq_or_lt_of_le hN with hN0 | hNpos
  · rw [← hN0, mul_zero]
    exact gridNormSq_nonneg hh (avgOp J m a2 C)
  · have hinner := coercivityRadius_mul_gridNormSq_le_gridInner_avgOp J m a2 hh C
    have hsq1 : (coercivityRadius m a2 * gridNormSq h C) ^ 2 ≤
        (gridInner h (avgOp J m a2 C) C) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hm hN) hinner 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (avgOp J m a2 C) C
    have hcs_grid : (gridInner h (avgOp J m a2 C) C) ^ 2 ≤
        gridNormSq h (avgOp J m a2 C) * gridNormSq h C := by
      rw [gridInner_apply, gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]
      nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg h)]
    have hprod : (coercivityRadius m a2) ^ 2 * gridNormSq h C * gridNormSq h C ≤
        gridNormSq h (avgOp J m a2 C) * gridNormSq h C := by
      nlinarith
    exact le_of_mul_le_mul_right hprod hNpos

/-- Upper $L^2$-norm bound in Lemma 4.1. -/
theorem gridNormSq_avgOp_le_upperRadius_sq_mul_gridNormSq (J : ℕ) [NeZero J]
    (m a2 : ℝ) {h : ℝ} (hh : 0 ≤ h) (C : ZMod J → ℝ) :
    gridNormSq h (avgOp J m a2 C) ≤ (upperRadius m a2) ^ 2 * gridNormSq h C := by
  have hpt : ∀ i : ZMod J,
      (avgOp J m a2 C i) ^ 2 ≤
        upperRadius m a2 *
          (|coeffA2 a2| * (C (i - 2)) ^ 2 + |coeffA1 m a2| * (C (i - 1)) ^ 2 +
            |coeffA0 m a2| * (C i) ^ 2 + |coeffA1 m a2| * (C (i + 1)) ^ 2 +
            |coeffA2 a2| * (C (i + 2)) ^ 2) := fun i ↦ by
    have htri : |avgOp J m a2 C i| ≤
        |coeffA2 a2| * |C (i - 2)| + |coeffA1 m a2| * |C (i - 1)| +
          |coeffA0 m a2| * |C i| + |coeffA1 m a2| * |C (i + 1)| +
          |coeffA2 a2| * |C (i + 2)| := by
      rw [avgOp_apply]
      have h1 := abs_add_le (coeffA2 a2 * C (i - 2) + coeffA1 m a2 * C (i - 1) +
        coeffA0 m a2 * C i + coeffA1 m a2 * C (i + 1)) (coeffA2 a2 * C (i + 2))
      have h2 := abs_add_le (coeffA2 a2 * C (i - 2) + coeffA1 m a2 * C (i - 1) +
        coeffA0 m a2 * C i) (coeffA1 m a2 * C (i + 1))
      have h3 := abs_add_le (coeffA2 a2 * C (i - 2) + coeffA1 m a2 * C (i - 1))
        (coeffA0 m a2 * C i)
      have h4 := abs_add_le (coeffA2 a2 * C (i - 2)) (coeffA1 m a2 * C (i - 1))
      simp only [abs_mul] at h1 h2 h3 h4 ⊢
      linarith
    have hsq1 : (avgOp J m a2 C i) ^ 2 ≤
        (|coeffA2 a2| * |C (i - 2)| + |coeffA1 m a2| * |C (i - 1)| +
          |coeffA0 m a2| * |C i| + |coeffA1 m a2| * |C (i + 1)| +
          |coeffA2 a2| * |C (i + 2)|) ^ 2 := by
      rw [← sq_abs (avgOp J m a2 C i)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hsq2 := weighted_sum_sq_five |coeffA2 a2| |coeffA1 m a2| |coeffA0 m a2|
      |coeffA1 m a2| |coeffA2 a2| |C (i - 2)| |C (i - 1)| |C i| |C (i + 1)| |C (i + 2)|
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    simp only [sq_abs] at hsq2
    rw [show |coeffA2 a2| + |coeffA1 m a2| + |coeffA0 m a2| + |coeffA1 m a2| + |coeffA2 a2| =
      upperRadius m a2 by rw [upperRadius_apply]; ring] at hsq2
    exact hsq1.trans hsq2
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod J))) fun i _ ↦ hpt i
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  rw [sum_sq_sub C 2, sum_sq_sub C 1, sum_sq_add C 1, sum_sq_add C 2] at hsum
  rw [gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]
  have hmul := mul_le_mul_of_nonneg_left hsum hh
  have hr : upperRadius m a2 *
      (|coeffA2 a2| * ∑ i : ZMod J, (C i) ^ 2 + |coeffA1 m a2| * ∑ i : ZMod J, (C i) ^ 2 +
        |coeffA0 m a2| * ∑ i : ZMod J, (C i) ^ 2 + |coeffA1 m a2| * ∑ i : ZMod J, (C i) ^ 2 +
        |coeffA2 a2| * ∑ i : ZMod J, (C i) ^ 2) =
      (upperRadius m a2) ^ 2 * ∑ i : ZMod J, (C i) ^ 2 := by
    rw [upperRadius_apply]; ring
  rw [hr] at hmul
  linarith

/-- Injectivity of `avgOp J m a2` whenever `0 < coercivityRadius m a2`. -/
theorem avgOp_injective (J : ℕ) [NeZero J] {m a2 : ℝ} (hm : 0 < coercivityRadius m a2) :
    Function.Injective (avgOp J m a2) := by
  rw [injective_iff_map_eq_zero]
  intro C hC
  have hlow := coercivityRadius_mul_gridNormSq_le_gridInner_avgOp J m a2 zero_le_one C
  rw [hC, gridInner_zero_left] at hlow
  have hnn : 0 ≤ gridNormSq 1 C := gridNormSq_nonneg zero_le_one C
  have heq0 : gridNormSq 1 C = 0 := le_antisymm (by nlinarith) hnn
  rw [gridNormSq_eq_sum_sq, one_mul] at heq0
  have hsq : ∀ i ∈ (Finset.univ : Finset (ZMod J)), (C i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (C i)).mp heq0
  ext i
  exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))

/-- Inverse averaging operator $\mathcal{A}(m, a_2)^{-1}$ on `ZMod J → ℝ`. -/
noncomputable def avgInvOp (J : ℕ) [NeZero J] (m a2 : ℝ) (hm : 0 < coercivityRadius m a2) :
    (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ) :=
  ((linEquivOfInj (avgOp J m a2) (avgOp_injective J hm)).symm :
    (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))

theorem avgInvOp_def (J : ℕ) [NeZero J] (m a2 : ℝ) (hm : 0 < coercivityRadius m a2) :
    avgInvOp J m a2 hm =
      ((linEquivOfInj (avgOp J m a2) (avgOp_injective J hm)).symm :
        (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ)) := by rfl

@[simp]
theorem avgOp_avgInvOp (J : ℕ) [NeZero J] {m a2 : ℝ} (hm : 0 < coercivityRadius m a2)
    (C : ZMod J → ℝ) :
    avgOp J m a2 (avgInvOp J m a2 hm C) = C :=
  linEquivOfInj_apply_symm (avgOp J m a2) (avgOp_injective J hm) C

@[simp]
theorem avgInvOp_avgOp (J : ℕ) [NeZero J] {m a2 : ℝ} (hm : 0 < coercivityRadius m a2)
    (C : ZMod J → ℝ) :
    avgInvOp J m a2 hm (avgOp J m a2 C) = C :=
  linEquivOfInj_symm_apply (avgOp J m a2) (avgOp_injective J hm) C

theorem avgInvOp_injective (J : ℕ) [NeZero J] {m a2 : ℝ} (hm : 0 < coercivityRadius m a2) :
    Function.Injective (avgInvOp J m a2 hm) :=
  (linEquivOfInj (avgOp J m a2) (avgOp_injective J hm)).symm.injective

theorem avgInvOp_surjective (J : ℕ) [NeZero J] {m a2 : ℝ} (hm : 0 < coercivityRadius m a2) :
    Function.Surjective (avgInvOp J m a2 hm) :=
  (linEquivOfInj (avgOp J m a2) (avgOp_injective J hm)).symm.surjective

end Lemma41AndInverse

/-! ### 3. Lemma 4.3: Properties of `avgInvOp` -/

section Lemma43

/-- `avgInvOp` commutes with any `avgOp`. -/
theorem avgInvOp_avgOp_comm (J : ℕ) [NeZero J] {m a2 : ℝ} (hm : 0 < coercivityRadius m a2)
    (m' a2' : ℝ) (C : ZMod J → ℝ) :
    avgInvOp J m a2 hm (avgOp J m' a2' C) = avgOp J m' a2' (avgInvOp J m a2 hm C) := by
  apply avgOp_injective J hm
  rw [avgOp_avgInvOp, avgOp_comm, avgOp_avgInvOp]

/-- Any two inverse averaging operators commute. -/
theorem avgInvOp_comm (J : ℕ) [NeZero J] {m₁ a2₁ m₂ a2₂ : ℝ}
    (hm₁ : 0 < coercivityRadius m₁ a2₁) (hm₂ : 0 < coercivityRadius m₂ a2₂) (C : ZMod J → ℝ) :
    avgInvOp J m₁ a2₁ hm₁ (avgInvOp J m₂ a2₂ hm₂ C) =
      avgInvOp J m₂ a2₂ hm₂ (avgInvOp J m₁ a2₁ hm₁ C) := by
  apply avgOp_injective J hm₂
  rw [avgOp_avgInvOp, ← avgInvOp_avgOp_comm, avgOp_avgInvOp]

/-- `avgInvOp` commutes with `nodeDiffOp`. -/
theorem avgInvOp_nodeDiffOp_comm (J : ℕ) [NeZero J] {m a2 : ℝ}
    (hm : 0 < coercivityRadius m a2) (m' h : ℝ) (C : ZMod J → ℝ) :
    avgInvOp J m a2 hm (nodeDiffOp J m' h C) = nodeDiffOp J m' h (avgInvOp J m a2 hm C) := by
  apply avgOp_injective J hm
  rw [avgOp_avgInvOp, avgOp_nodeDiffOp_comm, avgOp_avgInvOp]

/-- `avgInvOp` commutes with `stagDiffCellToNodeOp`. -/
theorem avgInvOp_stagDiffCellToNodeOp_comm (J : ℕ) [NeZero J] {m a2 : ℝ}
    (hm : 0 < coercivityRadius m a2) (m' h : ℝ) (Z : ZMod J → ℝ) :
    avgInvOp J m a2 hm (stagDiffCellToNodeOp J m' h Z) =
      stagDiffCellToNodeOp J m' h (avgInvOp J m a2 hm Z) := by
  apply avgOp_injective J hm
  rw [avgOp_avgInvOp, avgOp_stagDiffCellToNodeOp_comm, avgOp_avgInvOp]

/-- `avgInvOp` commutes with `stagDiffNodeToCellOp`. -/
theorem avgInvOp_stagDiffNodeToCellOp_comm (J : ℕ) [NeZero J] {m a2 : ℝ}
    (hm : 0 < coercivityRadius m a2) (m' h : ℝ) (C : ZMod J → ℝ) :
    avgInvOp J m a2 hm (stagDiffNodeToCellOp J m' h C) =
      stagDiffNodeToCellOp J m' h (avgInvOp J m a2 hm C) := by
  apply avgOp_injective J hm
  rw [avgOp_avgInvOp, avgOp_stagDiffNodeToCellOp_comm, avgOp_avgInvOp]

/-- Symmetry of `avgInvOp` with respect to `gridInner`. -/
theorem avgInvOp_symm (J : ℕ) [NeZero J] {m a2 : ℝ} (hm : 0 < coercivityRadius m a2)
    (h : ℝ) (C₁ C₂ : ZMod J → ℝ) :
    gridInner h (avgInvOp J m a2 hm C₁) C₂ = gridInner h C₁ (avgInvOp J m a2 hm C₂) := by
  have h1 : avgOp J m a2 (avgInvOp J m a2 hm C₂) = C₂ := avgOp_avgInvOp J hm C₂
  have h2 : avgOp J m a2 (avgInvOp J m a2 hm C₁) = C₁ := avgOp_avgInvOp J hm C₁
  conv_lhs => rw [← h1]
  rw [← avgOp_symm, h2]

/-- Nonnegativity of `gridInner h (avgInvOp ... C) C` for `0 ≤ h`. -/
theorem gridInner_avgInvOp_nonneg (J : ℕ) [NeZero J] {m a2 h : ℝ}
    (hm : 0 < coercivityRadius m a2) (hh : 0 ≤ h) (C : ZMod J → ℝ) :
    0 ≤ gridInner h (avgInvOp J m a2 hm C) C := by
  have hC : avgOp J m a2 (avgInvOp J m a2 hm C) = C := avgOp_avgInvOp J hm C
  conv_rhs => rhs; rw [← hC]
  rw [gridInner_symm]
  have hlow := coercivityRadius_mul_gridNormSq_le_gridInner_avgOp J m a2 hh (avgInvOp J m a2 hm C)
  exact (mul_nonneg hm.le (gridNormSq_nonneg hh _)).trans hlow

/-- Positive definiteness of `avgInvOp` for `0 < h` and `C ≠ 0`. -/
theorem gridInner_avgInvOp_pos (J : ℕ) [NeZero J] {m a2 h : ℝ}
    (hm : 0 < coercivityRadius m a2) (hh : 0 < h) {C : ZMod J → ℝ} (hC0 : C ≠ 0) :
    0 < gridInner h (avgInvOp J m a2 hm C) C := by
  have hC : avgOp J m a2 (avgInvOp J m a2 hm C) = C := avgOp_avgInvOp J hm C
  have hX0 : avgInvOp J m a2 hm C ≠ 0 := fun h0 ↦ hC0 (by rw [← hC, h0, map_zero])
  have hne : ∃ i : ZMod J, avgInvOp J m a2 hm C i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX0 (funext hall)
  rcases hne with ⟨i₀, hi₀⟩
  have hsum_pos : 0 < ∑ i : ZMod J, (avgInvOp J m a2 hm C i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hnorm_pos : 0 < gridNormSq h (avgInvOp J m a2 hm C) := by
    rw [gridNormSq_eq_sum_sq]; exact mul_pos hh hsum_pos
  have hlow :=
    coercivityRadius_mul_gridNormSq_le_gridInner_avgOp J m a2 hh.le (avgInvOp J m a2 hm C)
  conv_rhs => rhs; rw [← hC]
  rw [gridInner_symm]
  exact lt_of_lt_of_le (mul_pos hm hnorm_pos) hlow

/-- `avgInvOp` preserves the discrete sum over `ZMod J`. -/
theorem sum_avgInvOp (J : ℕ) [NeZero J] {m a2 : ℝ} (hm : 0 < coercivityRadius m a2)
    (C : ZMod J → ℝ) :
    ∑ i : ZMod J, avgInvOp J m a2 hm C i = ∑ i : ZMod J, C i := by
  rw [← sum_avgOp J m a2 (avgInvOp J m a2 hm C), avgOp_avgInvOp]

/-- Lower $L^2$-norm bound for `avgInvOp` in Lemma 4.3. -/
theorem le_gridNormSq_avgInvOp (J : ℕ) [NeZero J] {m a2 h : ℝ}
    (hm : 0 < coercivityRadius m a2) (hh : 0 ≤ h) (C : ZMod J → ℝ) :
    (upperRadius m a2)⁻¹ ^ 2 * gridNormSq h C ≤ gridNormSq h (avgInvOp J m a2 hm C) := by
  have hub_pos : 0 < upperRadius m a2 := lt_of_lt_of_le hm (coercivityRadius_le_upperRadius m a2)
  have hC : gridNormSq h C ≤ (upperRadius m a2) ^ 2 * gridNormSq h (avgInvOp J m a2 hm C) := by
    conv_lhs => rw [← avgOp_avgInvOp J hm C]
    exact gridNormSq_avgOp_le_upperRadius_sq_mul_gridNormSq J m a2 hh (avgInvOp J m a2 hm C)
  rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hub_pos)]
  linarith

/-- Upper $L^2$-norm bound for `avgInvOp` in Lemma 4.3. -/
theorem gridNormSq_avgInvOp_le (J : ℕ) [NeZero J] {m a2 h : ℝ}
    (hm : 0 < coercivityRadius m a2) (hh : 0 ≤ h) (C : ZMod J → ℝ) :
    gridNormSq h (avgInvOp J m a2 hm C) ≤ (coercivityRadius m a2)⁻¹ ^ 2 * gridNormSq h C := by
  have hC :
      (coercivityRadius m a2) ^ 2 * gridNormSq h (avgInvOp J m a2 hm C) ≤ gridNormSq h C := by
    conv_rhs => rw [← avgOp_avgInvOp J hm C]
    exact coercivityRadius_sq_mul_gridNormSq_le_gridNormSq_avgOp J m a2 hh hm.le
      (avgInvOp J m a2 hm C)
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hm)]
  linarith

end Lemma43

/-! ### 4. Theorem 4.1 and Four-Equation Equivalence -/

section MassAndEquivalence

/-- Single-step discrete mass balance (`\eqref{eq-mass_4}`) under `PeriodicSchemeEq1`. -/
theorem mass_conservation_step (J : ℕ) [NeZero J] {m a2 mStar a2Star h dt : ℝ}
    (hmStar : 0 < coercivityRadius mStar a2Star) (hdt : 0 < dt)
    {φ : ℝ → ℝ} {u f C Z : ℕ → ZMod J → ℝ} {k : ℕ}
    (heq : PeriodicSchemeEq1 m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ u f C Z k) :
    (∑ i : ZMod J, C (k + 1) i * h + ∑ i : ZMod J, φ (C (k + 1) i) * h) -
        (∑ i : ZMod J, C k i * h + ∑ i : ZMod J, φ (C k i) * h) =
      ∑ i : ZMod J, f (k + 1) i * h * dt := by
  rw [periodicSchemeEq1_iff] at heq
  have hsum := congrArg (fun v : ZMod J → ℝ ↦ ∑ i : ZMod J, v i) heq
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_avgOp, sum_stagDiffCellToNodeOp, sum_avgInvOp, sum_nodeDiffOp,
    neg_zero, zero_add, add_zero] at hsum
  simp only [timeDiff_apply, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib] at hsum
  have hdt0 : dt ≠ 0 := hdt.ne'
  have hscaled : (∑ i : ZMod J, C (k + 1) i - ∑ i : ZMod J, C k i) +
      (∑ i : ZMod J, φ (C (k + 1) i) - ∑ i : ZMod J, φ (C k i)) =
      (∑ i : ZMod J, f (k + 1) i) * dt := by
    have hmul := congrArg (· * dt) hsum
    simpa only [add_mul, mul_assoc, inv_mul_cancel₀ hdt0, mul_one] using hmul
  have hmul_h := congrArg (· * h) hscaled
  simp only [add_mul, sub_mul, Finset.sum_mul] at hmul_h
  have hrhs : ∑ i : ZMod J, f (k + 1) i * dt * h = ∑ i : ZMod J, f (k + 1) i * h * dt :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrhs] at hmul_h
  linarith

/-- Theorem 4.1: discrete mass conservation for the periodic IMVL scheme. -/
theorem mass_conservation (J : ℕ) [NeZero J] {m a2 mStar a2Star h dt : ℝ}
    (hmStar : 0 < coercivityRadius mStar a2Star) (hdt : 0 < dt)
    {φ : ℝ → ℝ} {u D : ZMod J → ℝ} {f C Z : ℕ → ZMod J → ℝ} {N n : ℕ}
    (hsol : IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar)
      φ u D f C Z N)
    (hn : n < N) :
    ∑ i : ZMod J, C (n + 1) i * h + ∑ i : ZMod J, φ (C (n + 1) i) * h =
      ∑ i : ZMod J, C 0 i * h + ∑ i : ZMod J, φ (C 0 i) * h +
        ∑ k ∈ Finset.range (n + 1), ∑ i : ZMod J, f (k + 1) i * h * dt := by
  rw [isPeriodicSchemeSolution_iff] at hsol
  let M : ℕ → ℝ := fun k ↦ ∑ i : ZMod J, C k i * h + ∑ i : ZMod J, φ (C k i) * h
  have hstep : ∀ k ∈ Finset.range (n + 1),
      M (k + 1) - M k = ∑ i : ZMod J, f (k + 1) i * h * dt := fun k hk ↦
    mass_conservation_step J hmStar hdt (hsol.1 k (lt_of_lt_of_le (Finset.mem_range.mp hk) hn))
  have hsum := Finset.sum_congr rfl hstep
  rw [Finset.sum_range_sub M (n + 1)] at hsum
  dsimp only [M] at hsum
  linarith

/-- Equivalence of the 4-equation first-order discrete scheme and the reduced 2-equation scheme
under explicit elimination `Q n = avgInvOp ... (stagDiffCellToNodeOp ... (Z n))` and
`P n = avgInvOpStar ... (nodeDiffOp ... (u * C n))`. -/
theorem firstOrder_iff_reduced (J : ℕ) [NeZero J] {m a2 mStar a2Star h dt : ℝ}
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (φ : ℝ → ℝ) (u D : ZMod J → ℝ) (f C Z : ℕ → ZMod J → ℝ) (N : ℕ) :
    IsPeriodicFirstOrderSolution m a2 mStar a2Star h dt φ u D f C Z
        (fun n ↦ avgInvOp J mStar a2Star hmStar (nodeDiffOp J mStar h (fun i ↦ u i * C n i)))
        (fun n ↦ avgInvOp J m a2 hm (stagDiffCellToNodeOp J m h (Z n))) N ↔
      IsPeriodicSchemeSolution m a2 mStar h dt
        (avgInvOp J mStar a2Star hmStar) φ u D f C Z N := by
  rw [isPeriodicFirstOrderSolution_iff, isPeriodicSchemeSolution_iff]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    refine ⟨?_, ?_⟩
    · intro n hn
      rw [periodicSchemeEq1_iff]
      have hn' := congrArg (avgOp J m a2) (h1 n hn)
      simp only [map_add, avgOp_avgInvOp] at hn'
      rw [← hn']
      abel
    · intro n hn
      rw [periodicSchemeEq2_iff, h2 n hn]
      abel
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, fun _ _ ↦ avgOp_avgInvOp J hm _, fun _ _ ↦ avgOp_avgInvOp J hmStar _⟩
    · intro n hn
      apply avgOp_injective J hm
      have hn' := h1 n hn
      rw [periodicSchemeEq1_iff] at hn'
      simp only [map_add, avgOp_avgInvOp]
      rw [hn']
      abel
    · intro n hn
      have hn' := h2 n hn
      rw [periodicSchemeEq2_iff] at hn'
      exact eq_neg_of_add_eq_zero_right hn'

/-- Existential equivalence eliminating auxiliary fluxes `P` and `Q` between the 4-equation
first-order scheme and the reduced 2-equation scheme. -/
theorem exists_firstOrder_iff_reduced (J : ℕ) [NeZero J] {m a2 mStar a2Star h dt : ℝ}
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (φ : ℝ → ℝ) (u D : ZMod J → ℝ) (f C Z : ℕ → ZMod J → ℝ) (N : ℕ) :
    (∃ P Q : ℕ → ZMod J → ℝ,
        IsPeriodicFirstOrderSolution m a2 mStar a2Star h dt φ u D f C Z P Q N) ↔
      IsPeriodicSchemeSolution m a2 mStar h dt
        (avgInvOp J mStar a2Star hmStar) φ u D f C Z N := by
  constructor
  · rintro ⟨P, Q, hsol⟩
    rw [isPeriodicFirstOrderSolution_iff] at hsol
    rcases hsol with ⟨h1, h2, h3, h4⟩
    rw [isPeriodicSchemeSolution_iff]
    refine ⟨?_, ?_⟩
    · intro n hn
      rw [periodicSchemeEq1_iff]
      have hn' := congrArg (avgOp J m a2) (h1 n hn)
      simp only [map_add] at hn'
      rw [h3 (n + 1) (Nat.succ_le_of_lt hn)] at hn'
      have hP : P n =
          avgInvOp J mStar a2Star hmStar (nodeDiffOp J mStar h (fun i ↦ u i * C n i)) := by
        apply avgOp_injective J hmStar
        rw [avgOp_avgInvOp, h4 n hn]
      rw [hP] at hn'
      rw [← hn']
      abel
    · intro n hn
      rw [periodicSchemeEq2_iff, h2 n hn]
      abel
  · intro hsol
    exact ⟨_, _, (firstOrder_iff_reduced J hm hmStar φ u D f C Z N).mpr hsol⟩

end MassAndEquivalence

/-! ### 5. Lemma 4.2 and Lemma 4.4 -/

section Lemma42AndLemma44

/-- Lemma 4.2: discrete skew-adjointness between `stagDiffCellToNodeOp` and
`stagDiffNodeToCellOp` under `gridInner`. -/
theorem gridInner_stagDiffCellToNodeOp (J : ℕ) [NeZero J] (m h : ℝ) (Z C : ZMod J → ℝ) :
    gridInner h (stagDiffCellToNodeOp J m h Z) C =
      -gridInner h Z (stagDiffNodeToCellOp J m h C) := by
  by_cases hh : h = 0
  · simp [hh, gridInner_apply]
  · simp only [gridInner_apply, stagDiffCellToNodeOp_apply, stagDiffNodeToCellOp_apply,
      div_eq_mul_inv]
    have hL : h * ∑ i : ZMod J, (coeffB2 m * Z (i + 1) + coeffB1 m * Z i -
          coeffB1 m * Z (i - 1) - coeffB2 m * Z (i - 2)) * h⁻¹ * C i =
        ∑ i : ZMod J, (coeffB2 m * Z (i + 1) + coeffB1 m * Z i -
          coeffB1 m * Z (i - 1) - coeffB2 m * Z (i - 2)) * C i := by
      have hpull : ∑ i : ZMod J, (coeffB2 m * Z (i + 1) + coeffB1 m * Z i -
            coeffB1 m * Z (i - 1) - coeffB2 m * Z (i - 2)) * h⁻¹ * C i =
          h⁻¹ * ∑ i : ZMod J, (coeffB2 m * Z (i + 1) + coeffB1 m * Z i -
            coeffB1 m * Z (i - 1) - coeffB2 m * Z (i - 2)) * C i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hpull, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
    have hR : h * ∑ i : ZMod J, Z i * ((coeffB2 m * C (i + 2) + coeffB1 m * C (i + 1) -
          coeffB1 m * C i - coeffB2 m * C (i - 1)) * h⁻¹) =
        ∑ i : ZMod J, Z i * (coeffB2 m * C (i + 2) + coeffB1 m * C (i + 1) -
          coeffB1 m * C i - coeffB2 m * C (i - 1)) := by
      have hpull : ∑ i : ZMod J, Z i * ((coeffB2 m * C (i + 2) + coeffB1 m * C (i + 1) -
            coeffB1 m * C i - coeffB2 m * C (i - 1)) * h⁻¹) =
          h⁻¹ * ∑ i : ZMod J, Z i * (coeffB2 m * C (i + 2) + coeffB1 m * C (i + 1) -
            coeffB1 m * C i - coeffB2 m * C (i - 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hpull, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
    rw [hL, hR]
    have hpull : ∀ (a : ℝ) (f g : ZMod J → ℝ),
        ∑ i : ZMod J, f i * (a * g i) = a * ∑ i : ZMod J, f i * g i := fun a f g ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [sub_mul, add_mul, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hpull]
    rw [sum_add_mul Z C 1, sum_shift_mul Z C 1, sum_shift_mul Z C 2]
    ring

private lemma weighted_sum_sq_four (w₁ w₂ w₃ w₄ y₁ y₂ y₃ y₄ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) :
    (w₁ * y₁ + w₂ * y₂ + w₃ * y₃ + w₄ * y₄) ^ 2 ≤
      (w₁ + w₂ + w₃ + w₄) *
        (w₁ * y₁ ^ 2 + w₂ * y₂ ^ 2 + w₃ * y₃ ^ 2 + w₄ * y₄ ^ 2) := by
  have hnonneg :
      0 ≤ w₁ * w₂ * (y₁ - y₂) ^ 2 + w₁ * w₃ * (y₁ - y₃) ^ 2 + w₁ * w₄ * (y₁ - y₄) ^ 2 +
        w₂ * w₃ * (y₂ - y₃) ^ 2 + w₂ * w₄ * (y₂ - y₄) ^ 2 + w₃ * w₄ * (y₃ - y₄) ^ 2 := by
    positivity
  linarith

/-- Lemma 4.4: $L^2$-norm bound for the node-centered difference operator. -/
theorem gridNormSq_nodeDiffOp_le (J : ℕ) [NeZero J] {m h : ℝ} (hh : 0 < h) (g : ZMod J → ℝ) :
    gridNormSq h (nodeDiffOp J m h g) ≤ (advectionBoundConst m / h ^ 2) * gridNormSq h g := by
  have hpt : ∀ i : ZMod J,
      (coeffD2 m * g (i + 2) + coeffD1 m * g (i + 1) -
          coeffD1 m * g (i - 1) - coeffD2 m * g (i - 2)) ^ 2 ≤
        (2 * (|coeffD1 m| + |coeffD2 m|)) *
          (|coeffD2 m| * (g (i + 2)) ^ 2 + |coeffD1 m| * (g (i + 1)) ^ 2 +
            |coeffD1 m| * (g (i - 1)) ^ 2 + |coeffD2 m| * (g (i - 2)) ^ 2) := fun i ↦ by
    have h1 := abs_sub (coeffD2 m * g (i + 2) + coeffD1 m * g (i + 1) -
      coeffD1 m * g (i - 1)) (coeffD2 m * g (i - 2))
    have h2 := abs_sub (coeffD2 m * g (i + 2) + coeffD1 m * g (i + 1))
      (coeffD1 m * g (i - 1))
    have h3 := abs_add_le (coeffD2 m * g (i + 2)) (coeffD1 m * g (i + 1))
    simp only [abs_mul] at h1 h2 h3
    have hsq1 :
        (coeffD2 m * g (i + 2) + coeffD1 m * g (i + 1) -
            coeffD1 m * g (i - 1) - coeffD2 m * g (i - 2)) ^ 2 ≤
          (|coeffD2 m| * |g (i + 2)| + |coeffD1 m| * |g (i + 1)| +
            |coeffD1 m| * |g (i - 1)| + |coeffD2 m| * |g (i - 2)|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have hsq2 := weighted_sum_sq_four |coeffD2 m| |coeffD1 m| |coeffD1 m| |coeffD2 m|
      |g (i + 2)| |g (i + 1)| |g (i - 1)| |g (i - 2)|
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    simp only [sq_abs] at hsq2
    rw [show |coeffD2 m| + |coeffD1 m| + |coeffD1 m| + |coeffD2 m| =
      2 * (|coeffD1 m| + |coeffD2 m|) by ring] at hsq2
    exact hsq1.trans hsq2
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod J))) fun i _ ↦ hpt i
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  rw [sum_sq_add g 2, sum_sq_add g 1, sum_sq_sub g 1, sum_sq_sub g 2] at hsum
  have hr : 2 * (|coeffD1 m| + |coeffD2 m|) *
      (|coeffD2 m| * ∑ i : ZMod J, (g i) ^ 2 + |coeffD1 m| * ∑ i : ZMod J, (g i) ^ 2 +
        |coeffD1 m| * ∑ i : ZMod J, (g i) ^ 2 + |coeffD2 m| * ∑ i : ZMod J, (g i) ^ 2) =
      advectionBoundConst m * ∑ i : ZMod J, (g i) ^ 2 := by
    rw [advectionBoundConst_eq_four_mul_sq]; ring
  rw [hr] at hsum
  rw [gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]
  simp only [nodeDiffOp_apply, div_pow, ← Finset.sum_div]
  have hdiv := div_le_div_of_nonneg_right hsum (sq_pos_of_pos hh).le
  have hmul := mul_le_mul_of_nonneg_left hdiv hh.le
  exact hmul.trans_eq (by ring)

end Lemma42AndLemma44

/-! ### 6. Lemma 4.5: Convex Integral Functional `upsilon` -/

section Lemma45

/-- The convex integral functional $\Upsilon(s) = \psi(s) s - \int_0^s \psi(\tau)\,d\tau$
of Lemma 4.5. -/
noncomputable def upsilon (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  psiFn φ s * s - ∫ t in (0 : ℝ)..s, psiFn φ t

theorem upsilon_def (φ : ℝ → ℝ) :
    upsilon φ = fun s ↦ psiFn φ s * s - ∫ t in (0 : ℝ)..s, psiFn φ t := by rfl

@[simp, grind =]
theorem upsilon_apply (φ : ℝ → ℝ) (s : ℝ) :
    upsilon φ s = psiFn φ s * s - ∫ t in (0 : ℝ)..s, psiFn φ t := by rfl

theorem upsilon_zero (φ : ℝ → ℝ) : upsilon φ 0 = 0 := by
  simp [upsilon_apply]

/-- Difference identity `\eqref{eq-Upsilon}` for `upsilon` valid for all $a, b \in \mathbb{R}$. -/
theorem upsilon_sub_eq {φ : ℝ → ℝ} (hcont : Continuous (psiFn φ)) (a b : ℝ) :
    upsilon φ b - upsilon φ a =
      (psiFn φ b - psiFn φ a) * b - ∫ t in a..b, (psiFn φ t - psiFn φ a) := by
  have hadd : (∫ t in a..(0 : ℝ), psiFn φ t) + (∫ t in (0 : ℝ)..b, psiFn φ t) =
      ∫ t in a..b, psiFn φ t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)
  have hsymm : ∫ t in a..(0 : ℝ), psiFn φ t = -∫ t in (0 : ℝ)..a, psiFn φ t :=
    intervalIntegral.integral_symm 0 a
  have hsub : ∫ t in a..b, (psiFn φ t - psiFn φ a) =
      (∫ t in a..b, psiFn φ t) - ∫ _t in a..b, psiFn φ a :=
    intervalIntegral.integral_sub (hcont.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
  rw [upsilon_apply, upsilon_apply, hsub, ← hadd, hsymm]
  ring

/-- First inequality of Lemma 4.5:
$\frac{1}{2} s^2 \le \Upsilon(s)$ for all $s \in \mathbb{R}$ under `(H4)`. -/
theorem half_sq_le_upsilon {φ : ℝ → ℝ} (h4 : IsModelH4 φ) (s : ℝ) :
    1 / 2 * s ^ 2 ≤ upsilon φ s := by
  have hcont : Continuous (psiFn φ) := ((isModelH4_iff φ).mp h4).1
  have hmono : Monotone φ := h4.monotone_phi
  have hid : ∀ a b : ℝ, ∫ t in a..b, t = (b ^ 2 - a ^ 2) / 2 := fun a b ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t ↦ t)
      (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp))
      (continuous_id.intervalIntegrable a b)
    linarith [hftc]
  rcases le_total 0 s with hs | hs
  · have hu : upsilon φ s = ∫ t in (0 : ℝ)..s, (psiFn φ s - psiFn φ t) := by
      rw [upsilon_apply, intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 s)
        (hcont.intervalIntegrable 0 s), intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        mul_comm]
    have hlin : ∫ t in (0 : ℝ)..s, (s - t) = 1 / 2 * s ^ 2 := by
      calc ∫ t in (0 : ℝ)..s, (s - t)
          = (∫ _t in (0 : ℝ)..s, s) - ∫ t in (0 : ℝ)..s, t :=
            intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 s)
              (continuous_id.intervalIntegrable 0 s)
        _ = 1 / 2 * s ^ 2 := by
            rw [intervalIntegral.integral_const, hid 0 s, sub_zero, smul_eq_mul]
            ring
    rw [hu, ← hlin]
    refine intervalIntegral.integral_mono_on hs
      (Continuous.intervalIntegrable (by continuity) 0 s)
      ((continuous_const.sub hcont).intervalIntegrable 0 s) fun t ht ↦ ?_
    simp only [psiFn_apply]
    linarith [hmono ht.2]
  · have hu : upsilon φ s = ∫ t in s..(0 : ℝ), (psiFn φ t - psiFn φ s) := by
      rw [upsilon_apply, intervalIntegral.integral_symm s 0,
        intervalIntegral.integral_sub (hcont.intervalIntegrable s 0)
          (continuous_const.intervalIntegrable s 0),
        intervalIntegral.integral_const, zero_sub, smul_eq_mul]
      ring
    have hlin : ∫ t in s..(0 : ℝ), (t - s) = 1 / 2 * s ^ 2 := by
      calc ∫ t in s..(0 : ℝ), (t - s)
          = (∫ t in s..(0 : ℝ), t) - ∫ _t in s..(0 : ℝ), s :=
            intervalIntegral.integral_sub (continuous_id.intervalIntegrable s 0)
              (continuous_const.intervalIntegrable s 0)
        _ = 1 / 2 * s ^ 2 := by
            rw [hid s 0, intervalIntegral.integral_const, zero_sub, smul_eq_mul]
            ring
    rw [hu, ← hlin]
    refine intervalIntegral.integral_mono_on hs
      (Continuous.intervalIntegrable (by continuity) s 0)
      ((hcont.sub continuous_const).intervalIntegrable s 0) fun t ht ↦ ?_
    simp only [psiFn_apply]
    linarith [hmono ht.1]

/-- Second inequality of Lemma 4.5:
$\Upsilon(s) \le \psi(s) s$ for all $s \in \mathbb{R}$ under `(H4)`. -/
theorem upsilon_le_psiFn_mul {φ : ℝ → ℝ} (h4 : IsModelH4 φ) (s : ℝ) :
    upsilon φ s ≤ psiFn φ s * s := by
  have h4' := (isModelH4_iff φ).mp h4
  have hmono : Monotone (psiFn φ) := h4'.2.2.1.monotone
  have hz : psiFn φ 0 = 0 := h4'.2.1
  rw [upsilon_apply]
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..s, psiFn φ t := by
    rcases le_total 0 s with hs | hs
    · exact intervalIntegral.integral_nonneg hs fun t ht ↦ hz ▸ hmono ht.1
    · rw [intervalIntegral.integral_symm s 0, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hs fun t ht ↦ ?_
      have hle : psiFn φ t ≤ psiFn φ 0 := hmono ht.2
      rw [hz] at hle
      linarith
  linarith

/-- Third inequality of Lemma 4.5:
$\psi(s) s \le \psi(s)^2$ for all $s \in \mathbb{R}$ under `(H4)`. -/
theorem psiFn_mul_le_psiFn_sq {φ : ℝ → ℝ} (h4 : IsModelH4 φ) (s : ℝ) :
    psiFn φ s * s ≤ (psiFn φ s) ^ 2 := by
  have hmono : Monotone φ := h4.monotone_phi
  have hz : φ 0 = 0 := h4.phi_zero
  have hdiff : (psiFn φ s) ^ 2 - psiFn φ s * s = (s + φ s) * φ s := by
    simp only [psiFn_apply]; ring
  have hnonneg : 0 ≤ (s + φ s) * φ s := by
    rcases le_total 0 s with hs | hs
    · have hphi : 0 ≤ φ s := hz ▸ hmono hs
      exact mul_nonneg (add_nonneg hs hphi) hphi
    · have hphi : φ s ≤ 0 := hz ▸ hmono hs
      exact mul_nonneg_of_nonpos_of_nonpos (add_nonpos hs hphi) hphi
  linarith

/-- Fourth inequality of Lemma 4.5 (`\label{lem-yinyong}`, `\eqref{eq-Upsilon}`):
$\Upsilon(b) - \Upsilon(a) \le (\psi(b) - \psi(a)) b$ for all $a, b \in \mathbb{R}$
under `(H4)`. -/
theorem upsilon_sub_le_psiFn_sub_mul {φ : ℝ → ℝ} (h4 : IsModelH4 φ) (a b : ℝ) :
    upsilon φ b - upsilon φ a ≤ (psiFn φ b - psiFn φ a) * b := by
  have h4' := (isModelH4_iff φ).mp h4
  have hmono : Monotone (psiFn φ) := h4'.2.2.1.monotone
  rw [upsilon_sub_eq h4'.1 a b]
  have hint_nonneg : 0 ≤ ∫ t in a..b, (psiFn φ t - psiFn φ a) := by
    rcases le_total a b with hab | hba
    · exact intervalIntegral.integral_nonneg hab fun t ht ↦ sub_nonneg.mpr (hmono ht.1)
    · rw [intervalIntegral.integral_symm b a, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hba fun t ht ↦ ?_
      linarith [hmono ht.2]
  linarith

end Lemma45

/-! ### 7. Discrete Fourier Comparison Lemma (`m ^ 2 < 7 / 2`) -/

section DiscreteFourierComparison

/-- Derive global uniform $L^\infty$ and Lipschitz bounds for a periodic $C^1$ function on `ℝ`. -/
theorem periodic_contDiff_bounds {u : ℝ → ℝ} {xR : ℝ} (hxR : 0 < xR)
    (hper : Function.Periodic u xR) (hcd : ContDiff ℝ 1 u) :
    ∃ Lu Lu' : ℝ, 0 ≤ Lu ∧ 0 ≤ Lu' ∧
      (∀ x : ℝ, |u x| ≤ Lu) ∧ (∀ x y : ℝ, |u x - u y| ≤ Lu' * |x - y|) := by
  have hne : (Set.Icc 0 xR).Nonempty := Set.nonempty_Icc.mpr hxR.le
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn hne hcd.continuous.abs.continuousOn
  obtain ⟨x₁, -, hx₁⟩ :=
    isCompact_Icc.exists_isMaxOn hne (hcd.continuous_deriv le_rfl).abs.continuousOn
  refine ⟨|u x₀|, |deriv u x₁|, abs_nonneg _, abs_nonneg _, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hyu⟩ := hper.exists_mem_Ico₀ hxR x
    exact hyu ▸ hx₀ (Set.Ico_subset_Icc_self hy)
  · have hper_du : Function.Periodic (deriv u) xR := by
      intro x
      have hd := congrArg (fun f : ℝ → ℝ ↦ deriv f x) (funext fun t ↦ hper t)
      rw [deriv_comp_add_const] at hd
      exact hd
    have hbound : ∀ x : ℝ, ‖deriv u x‖₊ ≤ (|deriv u x₁|).toNNReal := fun x ↦ by
      obtain ⟨y, hy, hyd⟩ := hper_du.exists_mem_Ico₀ hxR x
      change (‖deriv u x‖ : ℝ) ≤ ((|deriv u x₁|).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (abs_nonneg _), Real.norm_eq_abs, hyd]
      exact hx₁ (Set.Ico_subset_Icc_self hy)
    have hlip := lipschitzWith_of_nnNorm_deriv_le (hcd.differentiable one_ne_zero) hbound
    intro x y
    have hdist := hlip.dist_le_mul x y
    simp only [Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _)] at hdist
    exact hdist

private lemma abs_periodic_gridNode_sub_le {J : ℕ} [NeZero J] {u : ℝ → ℝ} {xR Lu' : ℝ}
    (hxR : 0 < xR) (hper : Function.Periodic u xR)
    (hlip : ∀ x y : ℝ, |u x - u y| ≤ Lu' * |x - y|) (i : ZMod J) (s : ℤ) :
    |u (gridNode xR J (i + (s : ZMod J)).val) - u (gridNode xR J i.val)| ≤
      Lu' * (|(s : ℝ)| * (xR / J)) := by
  have hdvd : (J : ℤ) ∣ ((i + (s : ZMod J)).val : ℤ) - ((i.val : ℤ) + s) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
  rcases hdvd with ⟨q, hq⟩
  have hval_r : ((i + (s : ZMod J)).val : ℝ) = (i.val : ℝ) + (s : ℝ) + (J : ℝ) * (q : ℝ) := by
    have hq' : ((i + (s : ZMod J)).val : ℤ) = (i.val : ℤ) + s + (J : ℤ) * q := by linarith
    exact_mod_cast hq'
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  have hnode :
      gridNode xR J (i + (s : ZMod J)).val =
        ((i.val : ℝ) + (s : ℝ)) * (xR / J) + q • xR := by
    rw [gridNode_apply, hval_r, zsmul_eq_mul]
    field_simp
  rw [hnode, hper.zsmul q (((i.val : ℝ) + (s : ℝ)) * (xR / J)), gridNode_apply]
  have hle := hlip (((i.val : ℝ) + (s : ℝ)) * (xR / J)) ((i.val : ℝ) * (xR / J))
  rw [show ((i.val : ℝ) + (s : ℝ)) * (xR / J) - (i.val : ℝ) * (xR / J) = (s : ℝ) * (xR / J) by
    ring, abs_mul, abs_of_nonneg (div_nonneg hxR.le (Nat.cast_nonneg J))] at hle
  exact hle

private lemma dft_shift_int {J : ℕ} [NeZero J] (f : ZMod J → ℂ) (s : ℤ) (k : ZMod J) :
    𝓕 (fun j ↦ f (j + (s : ZMod J))) k = ZMod.stdAddChar ((s : ZMod J) * k) * 𝓕 f k := by
  have htr : (fun j : ZMod J ↦ f (j + (s : ZMod J))) =
      ZMod.cyclicTranslate (-(s : ZMod J)) f := by
    ext j; rw [ZMod.cyclicTranslate_apply, sub_neg_eq_add]
  rw [htr, ZMod.dft_cyclicTranslate, smul_eq_mul, neg_mul, neg_neg]

private lemma stag_multiplier_lower_bound (m : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    min 1 ((7 - 2 * m ^ 2) / 6) * ‖z - 1‖ ≤
      ‖(coeffB2 m : ℂ) * z ^ 2 + (coeffB1 m : ℂ) * z -
        (coeffB1 m : ℂ) - (coeffB2 m : ℂ) * z⁻¹‖ := by
  set b₁ := coeffB1 m
  set b₂ := coeffB2 m
  set cMin := min 1 ((7 - 2 * m ^ 2) / 6)
  have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hz_inv : z⁻¹ = (starRingEnd ℂ) z :=
    inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj, hnsq, Complex.ofReal_one])
  have hz_ne : z ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, norm_zero] at hz; exact hz)
  have hfac : (b₂ : ℂ) * z ^ 2 + (b₁ : ℂ) * z - (b₁ : ℂ) - (b₂ : ℂ) * z⁻¹ =
      (z - 1) * ((b₂ : ℂ) * z + ((b₁ + b₂ : ℝ) : ℂ) + (b₂ : ℂ) * z⁻¹) := by
    calc (b₂ : ℂ) * z ^ 2 + (b₁ : ℂ) * z - (b₁ : ℂ) - (b₂ : ℂ) * z⁻¹
        = (b₂ : ℂ) * z ^ 2 + (b₁ : ℂ) * z + (b₂ : ℂ) * (z * z⁻¹) -
            (b₂ : ℂ) - (b₁ : ℂ) - (b₂ : ℂ) * z⁻¹ := by rw [mul_inv_cancel₀ hz_ne]; ring
      _ = (z - 1) * ((b₂ : ℂ) * z + ((b₁ + b₂ : ℝ) : ℂ) + (b₂ : ℂ) * z⁻¹) := by
          push_cast; ring
  have hnsq_sub : ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h := hnsq
    rw [Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linarith
  have hnorm_sub_le : ‖z - 1‖ ^ 2 ≤ 4 := by
    have h1 : ‖z - 1‖ ≤ 2 := (norm_sub_le z 1).trans (by rw [hz, norm_one]; norm_num)
    nlinarith [norm_nonneg (z - 1)]
  set M : ℂ := (b₂ : ℂ) * z + ((b₁ + b₂ : ℝ) : ℂ) + (b₂ : ℂ) * z⁻¹
  have hM_re : M.re = 1 - b₂ * ‖z - 1‖ ^ 2 := by
    have hsum_b : b₁ + 3 * b₂ = 1 := coeffB_weighted_sum m
    simp only [M, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hz_inv, Complex.conj_re]
    calc b₂ * z.re + (b₁ + b₂) + b₂ * z.re = 2 * (b₂ * z.re) + (b₁ + b₂) := by ring
      _ = 2 * (b₂ * z.re) + (b₁ + 3 * b₂ - 2 * b₂) := by ring
      _ = 1 - b₂ * (2 * (1 - z.re)) := by rw [hsum_b]; ring
      _ = 1 - b₂ * ‖z - 1‖ ^ 2 := by rw [hnsq_sub]
  have h14 : 1 - 4 * b₂ = (7 - 2 * m ^ 2) / 6 := by simp only [b₂, coeffB2_apply]; ring
  have hcMin_le_re : cMin ≤ M.re := by
    rw [hM_re]
    rcases le_or_gt b₂ 0 with hb₂ | hb₂
    · exact (min_le_left _ _).trans (by nlinarith [sq_nonneg ‖z - 1‖])
    · exact (min_le_right _ _).trans (by rw [← h14]; nlinarith)
  have hcMin_le_norm : cMin ≤ ‖M‖ := hcMin_le_re.trans (abs_le.mp (Complex.abs_re_le_norm M)).2
  rw [hfac, norm_mul, mul_comm ‖z - 1‖ ‖M‖]
  exact mul_le_mul_of_nonneg_right hcMin_le_norm (norm_nonneg _)

private lemma gridNormSq_le_of_dft_bound {J : ℕ} [NeZero J] {h K : ℝ} (hh : 0 ≤ h)
    (f₁ f₂ : ZMod J → ℝ)
    (hdft : ∀ k : ZMod J, ‖𝓕 (fun j ↦ (f₁ j : ℂ)) k‖ ≤ K * ‖𝓕 (fun j ↦ (f₂ j : ℂ)) k‖) :
    gridNormSq h f₁ ≤ K ^ 2 * gridNormSq h f₂ := by
  have hp1 := ZMod.sum_norm_dft_sq_eq (fun j ↦ (f₁ j : ℂ))
  have hp2 := ZMod.sum_norm_dft_sq_eq (fun j ↦ (f₂ j : ℂ))
  have hnorm_sq : ∀ f : ZMod J → ℝ,
      ∑ j : ZMod J, ‖(f j : ℂ)‖ ^ 2 = ∑ j : ZMod J, (f j) ^ 2 := fun f ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq] at hp1 hp2
  have hsum_dft :
      ∑ k : ZMod J, ‖𝓕 (fun j ↦ (f₁ j : ℂ)) k‖ ^ 2 ≤
        K ^ 2 * ∑ k : ZMod J, ‖𝓕 (fun j ↦ (f₂ j : ℂ)) k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hdft k) 2
  rw [hp1, hp2] at hsum_dft
  have hspatial : ∑ j : ZMod J, (f₁ j) ^ 2 ≤ K ^ 2 * ∑ j : ZMod J, (f₂ j) ^ 2 :=
    le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr (NeZero.pos J))
  rw [gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]
  have hmul := mul_le_mul_of_nonneg_left hspatial hh
  linarith

private lemma stag_dft_formula {J : ℕ} [NeZero J] (m h : ℝ) (g : ZMod J → ℝ) (k : ZMod J) :
    𝓕 (fun j ↦ (stagDiffNodeToCellOp J m h g j : ℂ)) k =
      (((coeffB2 m : ℂ) * (ZMod.stdAddChar k) ^ 2 + (coeffB1 m : ℂ) * ZMod.stdAddChar k -
          (coeffB1 m : ℂ) - (coeffB2 m : ℂ) * (ZMod.stdAddChar k)⁻¹) / (h : ℂ)) *
        𝓕 (fun j ↦ (g j : ℂ)) k := by
  have hfun : (fun j : ZMod J ↦ (stagDiffNodeToCellOp J m h g j : ℂ)) =
      (h : ℂ)⁻¹ • ((coeffB2 m : ℂ) • (fun j ↦ (g (j + ((2 : ℤ) : ZMod J)) : ℂ)) +
        (coeffB1 m : ℂ) • (fun j ↦ (g (j + ((1 : ℤ) : ZMod J)) : ℂ)) -
        (coeffB1 m : ℂ) • (fun j ↦ (g j : ℂ)) -
        (coeffB2 m : ℂ) • (fun j ↦ (g (j + ((-1 : ℤ) : ZMod J)) : ℂ))) := by
    ext j
    rw [stagDiffNodeToCellOp_apply]
    push_cast
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
      ← sub_eq_add_neg, div_eq_inv_mul]
  rw [hfun]
  simp only [map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  rw [dft_shift_int (fun j ↦ (g j : ℂ)) 2 k,
    dft_shift_int (fun j ↦ (g j : ℂ)) 1 k,
    dft_shift_int (fun j ↦ (g j : ℂ)) (-1) k]
  have hc2 : ZMod.stdAddChar (((2 : ℤ) : ZMod J) * k) = (ZMod.stdAddChar k) ^ 2 := by
    rw [show (((2 : ℤ) : ZMod J) * k) = k + k by push_cast; ring, AddChar.map_add_eq_mul, sq]
  have hc1 : ZMod.stdAddChar (((1 : ℤ) : ZMod J) * k) = ZMod.stdAddChar k := by simp
  have hcm1 : ZMod.stdAddChar (((-1 : ℤ) : ZMod J) * k) = (ZMod.stdAddChar k)⁻¹ := by
    rw [show (((-1 : ℤ) : ZMod J) * k) = -k by push_cast; ring, AddChar.map_neg_eq_inv]
  rw [hc2, hc1, hcm1, div_eq_mul_inv]
  ring

private lemma centralDiff_dft_formula {J : ℕ} [NeZero J] (h : ℝ) (g : ZMod J → ℝ)
    (s : ℤ) (k : ZMod J) :
    𝓕 (fun j ↦ (((g (j + (s : ZMod J)) - g (j - (s : ZMod J))) / h : ℝ) : ℂ)) k =
      ((ZMod.stdAddChar ((s : ZMod J) * k) -
          (ZMod.stdAddChar ((s : ZMod J) * k))⁻¹) / (h : ℂ)) *
        𝓕 (fun j ↦ (g j : ℂ)) k := by
  have hfun :
      (fun j : ZMod J ↦ (((g (j + (s : ZMod J)) - g (j - (s : ZMod J))) / h : ℝ) : ℂ)) =
        (h : ℂ)⁻¹ • ((fun j ↦ (g (j + (s : ZMod J)) : ℂ)) -
          (fun j ↦ (g (j + ((-s : ℤ) : ZMod J)) : ℂ))) := by
    ext j
    push_cast
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← sub_eq_add_neg,
      div_eq_inv_mul]
  rw [hfun]
  simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [dft_shift_int (fun j ↦ (g j : ℂ)) s k, dft_shift_int (fun j ↦ (g j : ℂ)) (-s) k]
  have hcm : ZMod.stdAddChar (((-s : ℤ) : ZMod J) * k) =
      (ZMod.stdAddChar ((s : ZMod J) * k))⁻¹ := by
    rw [show (((-s : ℤ) : ZMod J) * k) = -((s : ZMod J) * k) by push_cast; ring,
      AddChar.map_neg_eq_inv]
  rw [hcm, div_eq_mul_inv]
  ring

private lemma norm_sub_inv_le_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - z⁻¹‖ ≤ 2 * ‖z - 1‖ := by
  have hz_ne : z ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, norm_zero] at hz; exact hz)
  have hfac : z - z⁻¹ = (z - 1) * (1 + z⁻¹) := by
    calc z - z⁻¹ = z + z * z⁻¹ - 1 - z⁻¹ := by rw [mul_inv_cancel₀ hz_ne]; ring
      _ = (z - 1) * (1 + z⁻¹) := by ring
  have hle2 : ‖1 + z⁻¹‖ ≤ 2 :=
    (norm_add_le 1 z⁻¹).trans (by rw [norm_one, norm_inv, hz, inv_one]; norm_num)
  rw [hfac, norm_mul, mul_comm ‖z - 1‖ _]
  exact mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)

private lemma gridNormSq_centralDiff_le {J : ℕ} [NeZero J] {m h : ℝ} (hm : m ^ 2 < 7 / 2)
    (hh : 0 ≤ h) (g : ZMod J → ℝ) (s : ℤ) (hs1 : s = 1 ∨ s = 2) :
    gridNormSq h (fun i ↦ (g (i + (s : ZMod J)) - g (i - (s : ZMod J))) / h) ≤
      (2 * |(s : ℝ)| / min 1 ((7 - 2 * m ^ 2) / 6)) ^ 2 *
        gridNormSq h (stagDiffNodeToCellOp J m h g) := by
  set cMin := min 1 ((7 - 2 * m ^ 2) / 6)
  have hcMin_pos : 0 < cMin := lt_min one_pos (by linarith)
  refine gridNormSq_le_of_dft_bound hh _ _ fun k ↦ ?_
  rw [centralDiff_dft_formula, stag_dft_formula]
  set z : ℂ := ZMod.stdAddChar k
  have hz : ‖z‖ = 1 := (ZMod.stdAddChar (N := J)).norm_apply k
  have hnum : ‖ZMod.stdAddChar ((s : ZMod J) * k) - (ZMod.stdAddChar ((s : ZMod J) * k))⁻¹‖ ≤
      2 * |(s : ℝ)| * ‖z - 1‖ := by
    rcases hs1 with rfl | rfl
    · simpa [z] using norm_sub_inv_le_of_norm_eq_one hz
    · have hc2 : ZMod.stdAddChar (((2 : ℤ) : ZMod J) * k) = z ^ 2 := by
        rw [show (((2 : ℤ) : ZMod J) * k) = k + k by push_cast; ring, AddChar.map_add_eq_mul, sq]
      rw [hc2, show z ^ 2 - (z ^ 2)⁻¹ = (z + z⁻¹) * (z - z⁻¹) by rw [← inv_pow]; ring, norm_mul]
      have hsum2 : ‖z + z⁻¹‖ ≤ 2 :=
        (norm_add_le z z⁻¹).trans (by rw [hz, norm_inv, hz, inv_one]; norm_num)
      have h1 := norm_sub_inv_le_of_norm_eq_one hz
      calc ‖z + z⁻¹‖ * ‖z - z⁻¹‖ ≤ 2 * (2 * ‖z - 1‖) :=
            mul_le_mul hsum2 h1 (norm_nonneg _) zero_le_two
        _ = 2 * |((2 : ℤ) : ℝ)| * ‖z - 1‖ := by
            rw [show |((2 : ℤ) : ℝ)| = 2 by norm_num]; ring
  have hlow := stag_multiplier_lower_bound m z hz
  have hcomp :
      ‖ZMod.stdAddChar ((s : ZMod J) * k) - (ZMod.stdAddChar ((s : ZMod J) * k))⁻¹‖ ≤
        (2 * |(s : ℝ)| / cMin) *
          ‖(coeffB2 m : ℂ) * z ^ 2 + (coeffB1 m : ℂ) * z -
            (coeffB1 m : ℂ) - (coeffB2 m : ℂ) * z⁻¹‖ := by
    have hmul : (2 * |(s : ℝ)| / cMin) * (cMin * ‖z - 1‖) ≤
        (2 * |(s : ℝ)| / cMin) *
          ‖(coeffB2 m : ℂ) * z ^ 2 + (coeffB1 m : ℂ) * z -
            (coeffB1 m : ℂ) - (coeffB2 m : ℂ) * z⁻¹‖ :=
      mul_le_mul_of_nonneg_left hlow
        (div_nonneg (mul_nonneg zero_le_two (abs_nonneg (s : ℝ))) hcMin_pos.le)
    have heq : (2 * |(s : ℝ)| / cMin) * (cMin * ‖z - 1‖) = 2 * |(s : ℝ)| * ‖z - 1‖ := by
      field_simp [hcMin_pos.ne']
    linarith
  simp only [norm_mul, norm_div]
  have hrhs :
      (2 * |(s : ℝ)| / cMin) *
          (‖(coeffB2 m : ℂ) * z ^ 2 + (coeffB1 m : ℂ) * z -
              (coeffB1 m : ℂ) - (coeffB2 m : ℂ) * z⁻¹‖ / ‖(h : ℂ)‖ *
            ‖𝓕 (fun j ↦ (g j : ℂ)) k‖) =
        ((2 * |(s : ℝ)| / cMin) *
          ‖(coeffB2 m : ℂ) * z ^ 2 + (coeffB1 m : ℂ) * z -
            (coeffB1 m : ℂ) - (coeffB2 m : ℂ) * z⁻¹‖) / ‖(h : ℂ)‖ *
          ‖𝓕 (fun j ↦ (g j : ℂ)) k‖ := by ring
  rw [hrhs]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hcomp (norm_nonneg _)) (norm_nonneg _)

/-- Discrete Fourier comparison lemma: for `m ^ 2 < 7 / 2` and `xR`-periodic Lipschitz `u`,
`gridNormSq h (nodeDiffOp J mStar h (fun i ↦ uGrid i * g i))` is bounded by explicit constants
independent of `J` and `h` times `gridNormSq h (stagDiffNodeToCellOp J m h g)` and
`gridNormSq h g`. -/
theorem gridNormSq_nodeDiffOp_mul_le (J : ℕ) [NeZero J] {m mStar xR h Lu Lu' : ℝ}
    (hm : m ^ 2 < 7 / 2) (hxR : 0 < xR) (hh : h = xR / J)
    {u : ℝ → ℝ} (hper : Function.Periodic u xR)
    (hbdd : ∀ x : ℝ, |u x| ≤ Lu) (hlip : ∀ x y : ℝ, |u x - u y| ≤ Lu' * |x - y|)
    (g : ZMod J → ℝ) :
    gridNormSq h (nodeDiffOp J mStar h (fun i ↦ u (gridNode xR J i.val) * g i)) ≤
      (16 * ((coeffD1 mStar) ^ 2 + 4 * (coeffD2 mStar) ^ 2) * Lu ^ 2 /
          (min 1 ((7 - 2 * m ^ 2) / 6)) ^ 2) *
          gridNormSq h (stagDiffNodeToCellOp J m h g) +
        (16 * ((coeffD1 mStar) ^ 2 + 4 * (coeffD2 mStar) ^ 2) * Lu' ^ 2) * gridNormSq h g := by
  subst hh
  have hh_pos : 0 < xR / J := div_pos hxR (Nat.cast_pos.mpr (NeZero.pos J))
  have hh_ne : xR / J ≠ 0 := hh_pos.ne'
  set uGrid : ZMod J → ℝ := fun i ↦ u (gridNode xR J i.val)
  set d₁ := coeffD1 mStar
  set d₂ := coeffD2 mStar
  set diff1 : ZMod J → ℝ := fun i ↦ (g (i + 1) - g (i - 1)) / (xR / J)
  set diff2 : ZMod J → ℝ := fun i ↦ (g (i + 2) - g (i - 2)) / (xR / J)
  set A : ZMod J → ℝ := fun i ↦ d₁ * uGrid i * diff1 i + d₂ * uGrid i * diff2 i
  set B : ZMod J → ℝ := fun i ↦
    d₁ * ((uGrid (i + 1) - uGrid i) / (xR / J)) * g (i + 1) -
      d₁ * ((uGrid (i - 1) - uGrid i) / (xR / J)) * g (i - 1) +
      d₂ * ((uGrid (i + 2) - uGrid i) / (xR / J)) * g (i + 2) -
      d₂ * ((uGrid (i - 2) - uGrid i) / (xR / J)) * g (i - 2)
  have hsplit : ∀ i : ZMod J,
      nodeDiffOp J mStar (xR / J) (fun j ↦ uGrid j * g j) i = A i + B i := fun i ↦ by
    simp only [nodeDiffOp_apply, A, B, diff1, diff2]
    field_simp [hh_ne]; ring
  have hnorm_split : gridNormSq (xR / J) (nodeDiffOp J mStar (xR / J) (fun j ↦ uGrid j * g j)) ≤
      2 * gridNormSq (xR / J) A + 2 * gridNormSq (xR / J) B := by
    rw [gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]
    have hpt : ∀ i : ZMod J,
        (nodeDiffOp J mStar (xR / J) (fun j ↦ uGrid j * g j) i) ^ 2 ≤
          2 * (A i) ^ 2 + 2 * (B i) ^ 2 := fun i ↦ by
      rw [hsplit i]; nlinarith [sq_nonneg (A i - B i)]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod J))) fun i _ ↦ hpt i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith [mul_le_mul_of_nonneg_left hsum hh_pos.le]
  have hA_grid : gridNormSq (xR / J) A ≤
      2 * (d₁ * Lu) ^ 2 * gridNormSq (xR / J) diff1 +
        2 * (d₂ * Lu) ^ 2 * gridNormSq (xR / J) diff2 := by
    have hA_pt : ∀ i : ZMod J,
        (A i) ^ 2 ≤ 2 * (d₁ * Lu) ^ 2 * (diff1 i) ^ 2 + 2 * (d₂ * Lu) ^ 2 * (diff2 i) ^ 2 :=
      fun i ↦ by
        have hu : (uGrid i) ^ 2 ≤ Lu ^ 2 := by
          rw [← sq_abs (uGrid i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd _) 2
        have h1 : (d₁ * uGrid i * diff1 i) ^ 2 ≤ (d₁ * Lu) ^ 2 * (diff1 i) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg d₁))
            (sq_nonneg (diff1 i))]
        have h2 : (d₂ * uGrid i * diff2 i) ^ 2 ≤ (d₂ * Lu) ^ 2 * (diff2 i) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg d₂))
            (sq_nonneg (diff2 i))]
        dsimp only [A]
        nlinarith [sq_nonneg (d₁ * uGrid i * diff1 i - d₂ * uGrid i * diff2 i)]
    rw [gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod J))) fun i _ ↦ hA_pt i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith [mul_le_mul_of_nonneg_left hsum hh_pos.le]
  have hd1 : gridNormSq (xR / J) diff1 ≤
      (2 / min 1 ((7 - 2 * m ^ 2) / 6)) ^ 2 *
        gridNormSq (xR / J) (stagDiffNodeToCellOp J m (xR / J) g) := by
    simpa [diff1] using gridNormSq_centralDiff_le hm hh_pos.le g 1 (Or.inl rfl)
  have hd2 : gridNormSq (xR / J) diff2 ≤
      (4 / min 1 ((7 - 2 * m ^ 2) / 6)) ^ 2 *
        gridNormSq (xR / J) (stagDiffNodeToCellOp J m (xR / J) g) := by
    simpa [diff2, show (2 : ℝ) * 2 = 4 by norm_num] using
      gridNormSq_centralDiff_le hm hh_pos.le g 2 (Or.inr rfl)
  have hA_final : gridNormSq (xR / J) A ≤
      (8 * (d₁ ^ 2 + 4 * d₂ ^ 2) * Lu ^ 2 / (min 1 ((7 - 2 * m ^ 2) / 6)) ^ 2) *
        gridNormSq (xR / J) (stagDiffNodeToCellOp J m (xR / J) g) := by
    have h1 := mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ 2 * (d₁ * Lu) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ 2 * (d₂ * Lu) ^ 2)
    have hcomb : 2 * (d₁ * Lu) ^ 2 * ((2 / min 1 ((7 - 2 * m ^ 2) / 6)) ^ 2 *
          gridNormSq (xR / J) (stagDiffNodeToCellOp J m (xR / J) g)) +
        2 * (d₂ * Lu) ^ 2 * ((4 / min 1 ((7 - 2 * m ^ 2) / 6)) ^ 2 *
          gridNormSq (xR / J) (stagDiffNodeToCellOp J m (xR / J) g)) =
        (8 * (d₁ ^ 2 + 4 * d₂ ^ 2) * Lu ^ 2 / (min 1 ((7 - 2 * m ^ 2) / 6)) ^ 2) *
          gridNormSq (xR / J) (stagDiffNodeToCellOp J m (xR / J) g) := by ring
    linarith
  have hdiff_u : ∀ (i : ZMod J) (s : ℤ),
      ((uGrid (i + (s : ZMod J)) - uGrid i) / (xR / J)) ^ 2 ≤ (Lu' * |(s : ℝ)|) ^ 2 := by
    intro i s
    have habs : |(uGrid (i + (s : ZMod J)) - uGrid i) / (xR / J)| ≤ Lu' * |(s : ℝ)| := by
      rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
      have hsub := abs_periodic_gridNode_sub_le hxR hper hlip i s
      linarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hB_pt : ∀ i : ZMod J,
      (B i) ^ 2 ≤
        4 * (d₁ ^ 2 * Lu' ^ 2 * (g (i + 1)) ^ 2 + d₁ ^ 2 * Lu' ^ 2 * (g (i - 1)) ^ 2 +
          4 * d₂ ^ 2 * Lu' ^ 2 * (g (i + 2)) ^ 2 + 4 * d₂ ^ 2 * Lu' ^ 2 * (g (i - 2)) ^ 2) :=
    fun i ↦ by
      have hb1 : ((uGrid (i + 1) - uGrid i) / (xR / J)) ^ 2 ≤ Lu' ^ 2 := by
        simpa using hdiff_u i 1
      have hbm1 : ((uGrid (i - 1) - uGrid i) / (xR / J)) ^ 2 ≤ Lu' ^ 2 := by
        simpa [sub_eq_add_neg] using hdiff_u i (-1)
      have hb2 : ((uGrid (i + 2) - uGrid i) / (xR / J)) ^ 2 ≤ 4 * Lu' ^ 2 := by
        have h := hdiff_u i 2
        simpa [show ((2 : ℤ) : ZMod J) = 2 by simp, show |(2 : ℝ)| = 2 by norm_num,
          show (Lu' * 2) ^ 2 = 4 * Lu' ^ 2 by ring] using h
      have hbm2 : ((uGrid (i - 2) - uGrid i) / (xR / J)) ^ 2 ≤ 4 * Lu' ^ 2 := by
        have h := hdiff_u i (-2)
        simpa [sub_eq_add_neg, show |(-2 : ℝ)| = 2 by norm_num,
          show (Lu' * 2) ^ 2 = 4 * Lu' ^ 2 by ring] using h
      have h4sq : ∀ x₁ x₂ x₃ x₄ : ℝ,
          (x₁ - x₂ + x₃ - x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := fun x₁ x₂ x₃ x₄ ↦
        by nlinarith [sq_nonneg ((x₁ - x₂) - (x₃ - x₄)), sq_nonneg (x₁ + x₂), sq_nonneg (x₃ + x₄)]
      have hB4 := h4sq
        (d₁ * ((uGrid (i + 1) - uGrid i) / (xR / J)) * g (i + 1))
        (d₁ * ((uGrid (i - 1) - uGrid i) / (xR / J)) * g (i - 1))
        (d₂ * ((uGrid (i + 2) - uGrid i) / (xR / J)) * g (i + 2))
        (d₂ * ((uGrid (i - 2) - uGrid i) / (xR / J)) * g (i - 2))
      have ht1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb1 (sq_nonneg d₁))
        (sq_nonneg (g (i + 1)))
      have htm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbm1 (sq_nonneg d₁))
        (sq_nonneg (g (i - 1)))
      have ht2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 (sq_nonneg d₂))
        (sq_nonneg (g (i + 2)))
      have htm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbm2 (sq_nonneg d₂))
        (sq_nonneg (g (i - 2)))
      dsimp only [B]
      nlinarith
  have hB_final : gridNormSq (xR / J) B ≤
      8 * (d₁ ^ 2 + 4 * d₂ ^ 2) * Lu' ^ 2 * gridNormSq (xR / J) g := by
    rw [gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod J))) fun i _ ↦ hB_pt i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [sum_sq_add g 1, sum_sq_sub g 1, sum_sq_add g 2, sum_sq_sub g 2] at hsum
    linarith [mul_le_mul_of_nonneg_left hsum hh_pos.le]
  have htot := hnorm_split.trans (add_le_add (mul_le_mul_of_nonneg_left hA_final zero_le_two)
    (mul_le_mul_of_nonneg_left hB_final zero_le_two))
  exact le_trans htot (le_of_eq (by ring))

end DiscreteFourierComparison

end Papers.arxiv_2507_06551
