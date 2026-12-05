module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Szekeres
   Universes with GUP corrections", arXiv:2502.11189 (v1), https://arxiv.org/abs/2502.11189,
   DOI: https://doi.org/10.1016/j.jheap.2025.100357. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11189.Defs
public import Papers.arxiv_2502_11189.StationaryPoints
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.ODE.Linear

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Operator.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Stability Analysis of Stationary Points `P₁` to `P₄`

Characteristic polynomials, asymptotic eigenvalue bounds, discrepancy refutations, and repairs for
`P₁`, `P₂`, `P₂Exact`, `P₃`, and `P₄` of `szekeresGUPField` (`arXiv:2502.11189v1`), proved under
standard Lean axioms:
* `szekeresGUPJacobianLin`, `charpoly_fin_three`, `eval_charpoly_fin_three`,
  `exists_hasEigenvalue_Icc`, `exists_hasEigenvalue_fderiv_factor_Icc` (IVT helpers);
* `P₁` exact spectrum and global stability (`stableSubspace_P1_eq_top` for `|β| < 1 / 5`);
* `P₂` and `P₂Exact` erratum (`(15 + 8 * β) / 5`), repair `(5 + 24 * β) / 15`, and saddle proofs;
* `P₃` hyperbolic source (`eigenvalues_P3_source` for `|β| ≤ 1 / 20`);
* `P₄` erratum (`-(5 - 23 * β) / 4`), repair `-(5 + 23 * β) / 20`, and saddle classification.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_11189

/-! ### Private algebraic and sign-bound helpers -/

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i | 0 => h0 | 1 => h1 | 2 => h2

private lemma abs_mul_pow_le {β r : ℝ} (hβ : |β| ≤ r) (c : ℝ) (n : ℕ) :
    |c * β ^ n| ≤ |c| * r ^ n := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg β) hβ n) (abs_nonneg c)

private lemma poly4_tail_abs_le {β r : ℝ} (hβ : |β| ≤ r) (c1 c2 c3 c4 : ℝ) :
    |c1 * β + c2 * β ^ 2 + c3 * β ^ 3 + c4 * β ^ 4| ≤
      |c1| * r + |c2| * r ^ 2 + |c3| * r ^ 3 + |c4| * r ^ 4 := by
  have h1 : |c1 * β| ≤ |c1| * r := by simpa only [pow_one] using abs_mul_pow_le hβ c1 1
  have h2 := abs_mul_pow_le hβ c2 2; have h3 := abs_mul_pow_le hβ c3 3
  have h4 := abs_mul_pow_le hβ c4 4
  exact (abs_add_le _ _).trans (by
    linarith [abs_add_le (c1 * β + c2 * β ^ 2) (c3 * β ^ 3), abs_add_le (c1 * β) (c2 * β ^ 2)])

private lemma poly4_pos_eq {β r x : ℝ} (hβ : |β| ≤ r) (c0 c1 c2 c3 c4 : ℝ)
    (hx : x = c0 + c1 * β + c2 * β ^ 2 + c3 * β ^ 3 + c4 * β ^ 4)
    (hb : |c1| * r + |c2| * r ^ 2 + |c3| * r ^ 3 + |c4| * r ^ 4 < c0) : 0 < x := by
  have h := (abs_le.mp (poly4_tail_abs_le hβ c1 c2 c3 c4)).1; linarith

private lemma poly4_neg_eq {β r x : ℝ} (hβ : |β| ≤ r) (c0 c1 c2 c3 c4 : ℝ)
    (hx : x = c0 + c1 * β + c2 * β ^ 2 + c3 * β ^ 3 + c4 * β ^ 4)
    (hb : |c1| * r + |c2| * r ^ 2 + |c3| * r ^ 3 + |c4| * r ^ 4 < -c0) : x < 0 := by
  have h := (abs_le.mp (poly4_tail_abs_le hβ c1 c2 c3 c4)).2; linarith

private lemma abs_sub_cubic_le_of_twentieth {β c2 c3 M : ℝ} (hβ : |β| ≤ 1 / 20)
    (hM : |c2| + |c3| / 20 ≤ M) : |c2 * β ^ 2 + c3 * β ^ 3| ≤ M * β ^ 2 := by
  have h1 : |c3 * β| ≤ |c3| * (1 / 20) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hβ (abs_nonneg c3)
  have h2 : |c2 + c3 * β| ≤ M := (abs_add_le c2 (c3 * β)).trans (by linarith [(abs_le.mp h1).2])
  rw [show c2 * β ^ 2 + c3 * β ^ 3 = (c2 + c3 * β) * β ^ 2 by ring, abs_mul,
    abs_of_nonneg (sq_nonneg β)]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg β)

private lemma hasEigenvalue_of_charpoly_left {M : Matrix (Fin 3) (Fin 3) ℝ} {r : ℝ}
    {Q : Polynomial ℝ} (hcp : M.charpoly = (Polynomial.X - Polynomial.C r) * Q) :
    Module.End.HasEigenvalue M.toLin' r := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hcp,
    Polynomial.IsRoot.def]; simp

private lemma not_hasEigenvalue_of_charpoly_mul {M : Matrix (Fin 3) (Fin 3) ℝ} {r μ : ℝ}
    {Q : Polynomial ℝ} (hcp : M.charpoly = (Polynomial.X - Polynomial.C r) * Q)
    (h1 : μ - r ≠ 0) (h2 : Q.eval μ ≠ 0) : ¬ Module.End.HasEigenvalue M.toLin' μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hcp,
    Polynomial.IsRoot.def]; simp [h1, h2]

/-! ### First-order linearized Jacobian and IVT eigenvalue helpers -/

/-- First-order `O(β²)`-truncated Jacobian along a first-order expansion `p0 + β • p1`,
retaining the constant and `β`-linear terms of `szekeresGUPJacobian β (p0 + β • p1)`. -/
def szekeresGUPJacobianLin (β : ℝ) (p0 p1 : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (2 * p0 0 + 36 * p0 1 ^ 2 - 1) / 3 +
        β * (2 * p0 0 - 36 * p0 1 ^ 2 + 72 * p0 1 * p1 1 + 2 * p1 0 - 5) / 3
    | 0, 1 => 24 * p0 0 * p0 1 + β * 24 * (p0 0 * p1 1 + p1 0 * p0 1 - p0 0 * p0 1)
    | 0, 2 => 0
    | 1, 0 => p0 1 / 6 + β * (p0 1 + p1 1) / 6
    | 1, 1 => (p0 0 + 12 * p0 1 + 108 * p0 1 ^ 2 - 2) / 6 +
        β * (p0 0 - 108 * p0 1 ^ 2 + 216 * p0 1 * p1 1 + 12 * p1 1 + p1 0 - 2) / 6
    | 1, 2 => -(1 + 2 * β)
    | 2, 0 => (2 * p0 2 - p0 1) / 6 + β * (2 * p0 2 - p0 1 + 2 * p1 2 - p1 1) / 6
    | 2, 1 => (144 * p0 1 * p0 2 - 18 * p0 2 - p0 0) / 6 +
        β * (144 * p0 1 * p1 2 + 144 * p0 2 * p1 1 - 144 * p0 1 * p0 2 -
          18 * p0 2 - 18 * p1 2 - p0 0 - p1 0) / 6
    | 2, 2 => (36 * p0 1 ^ 2 - 9 * p0 1 + p0 0 - 1) / 3 +
        β * (p0 0 - 36 * p0 1 ^ 2 + 72 * p0 1 * p1 1 - 9 * p0 1 + p1 0 - 9 * p1 1 - 5) / 3

@[simp]
theorem szekeresGUPJacobianLin_apply (β : ℝ) (p0 p1 : Fin 3 → ℝ) (i j : Fin 3) :
    szekeresGUPJacobianLin β p0 p1 i j = match i, j with
      | 0, 0 => (2 * p0 0 + 36 * p0 1 ^ 2 - 1) / 3 +
          β * (2 * p0 0 - 36 * p0 1 ^ 2 + 72 * p0 1 * p1 1 + 2 * p1 0 - 5) / 3
      | 0, 1 => 24 * p0 0 * p0 1 + β * 24 * (p0 0 * p1 1 + p1 0 * p0 1 - p0 0 * p0 1)
      | 0, 2 => 0
      | 1, 0 => p0 1 / 6 + β * (p0 1 + p1 1) / 6
      | 1, 1 => (p0 0 + 12 * p0 1 + 108 * p0 1 ^ 2 - 2) / 6 +
          β * (p0 0 - 108 * p0 1 ^ 2 + 216 * p0 1 * p1 1 + 12 * p1 1 + p1 0 - 2) / 6
      | 1, 2 => -(1 + 2 * β)
      | 2, 0 => (2 * p0 2 - p0 1) / 6 + β * (2 * p0 2 - p0 1 + 2 * p1 2 - p1 1) / 6
      | 2, 1 => (144 * p0 1 * p0 2 - 18 * p0 2 - p0 0) / 6 +
          β * (144 * p0 1 * p1 2 + 144 * p0 2 * p1 1 - 144 * p0 1 * p0 2 -
            18 * p0 2 - 18 * p1 2 - p0 0 - p1 0) / 6
      | 2, 2 => (36 * p0 1 ^ 2 - 9 * p0 1 + p0 0 - 1) / 3 +
          β * (p0 0 - 36 * p0 1 ^ 2 + 72 * p0 1 * p1 1 - 9 * p0 1 + p1 0 - 9 * p1 1 - 5) / 3 := by
  rfl

/-- Every entry of `szekeresGUPJacobian β (p0 + β • p1) - szekeresGUPJacobianLin β p0 p1` is of
order `O(β²)`, uniformly in `β` with coefficients `a, b` depending only on `p0, p1, i, j`. -/
theorem szekeresGUPJacobian_sub_lin_entry (p0 p1 : Fin 3 → ℝ) (i j : Fin 3) :
    ∃ a b : ℝ, ∀ β : ℝ,
      szekeresGUPJacobian β (p0 + β • p1) i j - szekeresGUPJacobianLin β p0 p1 i j =
        β ^ 2 * (a + b * β) := by
  fin_cases i <;> fin_cases j <;>
    simp only [szekeresGUPJacobian_apply, szekeresGUPJacobianLin_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  · refine ⟨12 * p1 1 ^ 2 - 24 * p0 1 * p1 1 + 2 / 3 * p1 0, -12 * p1 1 ^ 2, fun β ↦ by ring⟩
  · refine ⟨24 * (p1 0 * p1 1 - p0 0 * p1 1 - p1 0 * p0 1), -24 * p1 0 * p1 1, fun β ↦ by ring⟩
  · exact ⟨0, 0, fun β ↦ by ring⟩
  · exact ⟨p1 1 / 6, 0, fun β ↦ by ring⟩
  · refine ⟨18 * p1 1 ^ 2 - 36 * p0 1 * p1 1 + p1 0 / 6, -18 * p1 1 ^ 2, fun β ↦ by ring⟩
  · exact ⟨0, 0, fun β ↦ by ring⟩
  · exact ⟨(2 * p1 2 - p1 1) / 6, 0, fun β ↦ by ring⟩
  · refine ⟨24 * (p1 1 * p1 2 - p0 1 * p1 2 - p0 2 * p1 1) - 3 * p1 2 - p1 0 / 6,
      -24 * p1 1 * p1 2, fun β ↦ by ring⟩
  · refine ⟨12 * p1 1 ^ 2 - 24 * p0 1 * p1 1 + p1 0 / 3 - 3 * p1 1, -12 * p1 1 ^ 2,
      fun β ↦ by ring⟩

/-- Explicit characteristic polynomial expansion for any `3 × 3` real matrix. -/
theorem charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) *
          (Polynomial.X - Polynomial.C (M 2 2)) -
        (Polynomial.X - Polynomial.C (M 0 0)) * Polynomial.C (M 1 2) * Polynomial.C (M 2 1) -
        Polynomial.C (M 0 1) * Polynomial.C (M 1 0) * (Polynomial.X - Polynomial.C (M 2 2)) -
        Polynomial.C (M 0 1) * Polynomial.C (M 1 2) * Polynomial.C (M 2 0) -
        Polynomial.C (M 0 2) * Polynomial.C (M 1 0) * Polynomial.C (M 2 1) -
        Polynomial.C (M 0 2) * (Polynomial.X - Polynomial.C (M 1 1)) * Polynomial.C (M 2 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, zero_sub]
  ring

/-- Evaluation of the characteristic polynomial of a `3 × 3` real matrix at `μ`. -/
theorem eval_charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) :
    M.charpoly.eval μ =
      (μ - M 0 0) * (μ - M 1 1) * (μ - M 2 2) -
        (μ - M 0 0) * M 1 2 * M 2 1 - M 0 1 * M 1 0 * (μ - M 2 2) -
        M 0 1 * M 1 2 * M 2 0 - M 0 2 * M 1 0 * M 2 1 - M 0 2 * (μ - M 1 1) * M 2 0 := by
  rw [charpoly_fin_three]; simp

/-- Intermediate value root localization on `[l, u]` under `P.eval l * P.eval u ≤ 0`. -/
theorem exists_isRoot_Icc {P : Polynomial ℝ} (l u : ℝ) (hlu : l ≤ u)
    (hsign : P.eval l * P.eval u ≤ 0) : ∃ μ ∈ Set.Icc l u, P.IsRoot μ := by
  rcases mul_nonpos_iff.mp hsign with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · exact intermediate_value_Icc' hlu P.continuous.continuousOn ⟨hu, hl⟩
  · exact intermediate_value_Icc hlu P.continuous.continuousOn ⟨hl, hu⟩

/-- Intermediate value eigenvalue localization for a `3 × 3` matrix on `[l, u]`. -/
theorem exists_hasEigenvalue_Icc {M : Matrix (Fin 3) (Fin 3) ℝ} (l u : ℝ) (hlu : l ≤ u)
    (hsign : M.charpoly.eval l * M.charpoly.eval u ≤ 0) :
    ∃ μ ∈ Set.Icc l u, Module.End.HasEigenvalue M.toLin' μ := by
  obtain ⟨μ, hμ, hroot⟩ := exists_isRoot_Icc l u hlu hsign
  refine ⟨μ, hμ, ?_⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']; exact hroot

/-- Equivalence between eigenvalues of `fderiv ℝ (szekeresGUPField β) x` and eigenvalues of
`(szekeresGUPJacobian β x).toLin'`. -/
theorem hasEigenvalue_fderiv_szekeresGUPField_iff {β : ℝ} {x : Fin 3 → ℝ} {μ : ℝ} :
    Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) x : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ ↔
      Module.End.HasEigenvalue (szekeresGUPJacobian β x).toLin' μ := by
  rw [fderiv_szekeresGUPField, LinearMap.coe_toContinuousLinearMap]

/-- Intermediate value eigenvalue localization for `fderiv ℝ (szekeresGUPField β) x` from a
polynomial factor `F * Q` of the Jacobian characteristic polynomial. -/
theorem exists_hasEigenvalue_fderiv_factor_Icc {β : ℝ} {x : Fin 3 → ℝ} {F Q : Polynomial ℝ}
    (l u : ℝ) (hlu : l ≤ u) (hfac : (szekeresGUPJacobian β x).charpoly = F * Q)
    (hsign : Q.eval l * Q.eval u ≤ 0) :
    ∃ μ ∈ Set.Icc l u, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) x : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ := by
  obtain ⟨μ, hμ, hroot⟩ := exists_isRoot_Icc l u hlu hsign
  refine ⟨μ, hμ, ?_⟩
  rw [hasEigenvalue_fderiv_szekeresGUPField_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', hfac, Polynomial.IsRoot.def, Polynomial.eval_mul]
  rw [Polynomial.IsRoot.def] at hroot; rw [hroot, mul_zero]

private lemma hasEig_Icc_pm {β r : ℝ} (hβ : |β| ≤ r) {x : Fin 3 → ℝ} {F Q : Polynomial ℝ}
    (hfac : (szekeresGUPJacobian β x).charpoly = F * Q) (l u : ℝ)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ) (hlu : l ≤ u := by linarith [sq_nonneg β])
    (hl : Q.eval l = β ^ 2 * (a0 + a1 * β + a2 * β ^ 2 + a3 * β ^ 3 + a4 * β ^ 4) := by
      simp; ring)
    (ha : |a1| * r + |a2| * r ^ 2 + |a3| * r ^ 3 + |a4| * r ^ 4 ≤ a0 := by norm_num)
    (hu : Q.eval u = β ^ 2 * (b0 + b1 * β + b2 * β ^ 2 + b3 * β ^ 3 + b4 * β ^ 4) := by
      simp; ring)
    (hb : |b1| * r + |b2| * r ^ 2 + |b3| * r ^ 3 + |b4| * r ^ 4 ≤ -b0 := by norm_num) :
    ∃ μ ∈ Set.Icc l u, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) x : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ := by
  have ha' := (abs_le.mp (poly4_tail_abs_le hβ a1 a2 a3 a4)).1
  have hb' := (abs_le.mp (poly4_tail_abs_le hβ b1 b2 b3 b4)).2
  exact exists_hasEigenvalue_fderiv_factor_Icc l u hlu hfac (mul_nonpos_of_nonneg_of_nonpos
    (by rw [hl]; exact mul_nonneg (sq_nonneg β) (by linarith))
    (by rw [hu]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) (by linarith)))

private lemma hasEig_Icc_mp {β r : ℝ} (hβ : |β| ≤ r) {x : Fin 3 → ℝ} {F Q : Polynomial ℝ}
    (hfac : (szekeresGUPJacobian β x).charpoly = F * Q) (l u : ℝ)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ) (hlu : l ≤ u := by linarith [sq_nonneg β])
    (hl : Q.eval l = β ^ 2 * (a0 + a1 * β + a2 * β ^ 2 + a3 * β ^ 3 + a4 * β ^ 4) := by
      simp; ring)
    (ha : |a1| * r + |a2| * r ^ 2 + |a3| * r ^ 3 + |a4| * r ^ 4 ≤ -a0 := by norm_num)
    (hu : Q.eval u = β ^ 2 * (b0 + b1 * β + b2 * β ^ 2 + b3 * β ^ 3 + b4 * β ^ 4) := by
      simp; ring)
    (hb : |b1| * r + |b2| * r ^ 2 + |b3| * r ^ 3 + |b4| * r ^ 4 ≤ b0 := by norm_num) :
    ∃ μ ∈ Set.Icc l u, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) x : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ := by
  have ha' := (abs_le.mp (poly4_tail_abs_le hβ a1 a2 a3 a4)).2
  have hb' := (abs_le.mp (poly4_tail_abs_le hβ b1 b2 b3 b4)).1
  exact exists_hasEigenvalue_fderiv_factor_Icc l u hlu hfac (mul_nonpos_of_nonpos_of_nonneg
    (by rw [hl]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) (by linarith))
    (by rw [hu]; exact mul_nonneg (sq_nonneg β) (by linarith)))

/-! ### Stationary point `P₁ = (0, 0, 0)` -/

/-- At `P₁ = (0, 0, 0)`, the exact Jacobian agrees with the linearized Jacobian. -/
theorem szekeresGUPJacobian_P1_eq_lin (β : ℝ) :
    szekeresGUPJacobian β (P1 β) = szekeresGUPJacobianLin β (P1 0) 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Exact characteristic polynomial of the Jacobian at `P₁ = (0, 0, 0)`. -/
theorem charpoly_P1 (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobian β (P1 β)) =
      (Polynomial.X - Polynomial.C (-(1 + 5 * β) / 3)) ^ 2 *
        (Polynomial.X - Polynomial.C (-(1 + β) / 3)) := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Exact characterization of the real eigenvalues at `P₁`. -/
theorem hasEigenvalue_P1_iff (β μ : ℝ) :
    Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P1 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ ↔
      μ = -(1 + 5 * β) / 3 ∨ μ = -(1 + β) / 3 := by
  rw [hasEigenvalue_fderiv_szekeresGUPField_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', charpoly_P1, Polynomial.IsRoot.def]
  simp [mul_eq_zero, sub_eq_zero]

/-- For `|β| < 1 / 5`, every eigenvalue of the linearization at `P₁` is strictly negative, and
both `-(1 + 5 * β) / 3` and `-(1 + β) / 3` are realized as negative eigenvalues. -/
theorem eigenvalues_P1_lt_zero {β : ℝ} (hβ : |β| < 1 / 5) :
    (∀ μ : ℝ, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P1 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ → μ < 0) ∧
    (Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P1 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      (-(1 + 5 * β) / 3) ∧ -(1 + 5 * β) / 3 < 0) ∧
    (Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P1 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      (-(1 + β) / 3) ∧ -(1 + β) / 3 < 0) := by
  have := abs_lt.mp hβ
  refine ⟨fun μ hμ ↦ ?_, ⟨(hasEigenvalue_P1_iff β _).mpr (Or.inl rfl), by linarith⟩,
    ⟨(hasEigenvalue_P1_iff β _).mpr (Or.inr rfl), by linarith⟩⟩
  rcases (hasEigenvalue_P1_iff β μ).mp hμ with rfl | rfl <;> linarith

private lemma fderiv_P1_apply (β : ℝ) (w : Fin 3 → ℝ) :
    fderiv ℝ (szekeresGUPField β) (P1 β) w =
      ![-(1 + 5 * β) / 3 * w 0, -(1 + β) / 3 * w 1 - (1 + 2 * β) * w 2,
        -(1 + 5 * β) / 3 * w 2] := by
  rw [fderiv_szekeresGUPField, funext_iff]
  refine forall_fin3 ?_ ?_ ?_ <;>
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, szekeresGUPJacobian_apply, P1_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> ring

private lemma tendsto_exp_neg_mul_atTop {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun t : ℝ ↦ Real.exp (r * t)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hr)

private lemma hasDerivAt_exp_mul (r c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s) * c) (r * (Real.exp (r * t) * c)) t :=
  (((hasDerivAt_id' t).const_mul r).exp.mul_const c).congr_deriv (by ring)

private lemma mem_stableSubspace_P1 {β : ℝ} (hβ : |β| < 1 / 5) (v : Fin 3 → ℝ) (z1 : ℝ → ℝ)
    (hz1_0 : z1 0 = v 1)
    (hz1_deriv : ∀ t : ℝ, HasDerivAt z1
      (-(1 + β) / 3 * z1 t - (1 + 2 * β) * (Real.exp (-(1 + 5 * β) / 3 * t) * v 2)) t)
    (hz1_lim : Filter.Tendsto z1 Filter.atTop (nhds 0)) :
    v ∈ (fderiv ℝ (szekeresGUPField β) (P1 β)).stableSubspace := by
  have := abs_lt.mp hβ; let a : ℝ := -(1 + 5 * β) / 3
  have ha : a < 0 := by dsimp [a]; linarith
  let z : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.exp (a * t) * v 0, z1 t, Real.exp (a * t) * v 2]
  rw [ContinuousLinearMap.mem_stableSubspace]
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (fderiv ℝ (szekeresGUPField β) (P1 β) (z t)) t := by
    intro t; rw [hasDerivAt_pi]
    refine forall_fin3 ?_ ?_ ?_ <;> simp only [fderiv_P1_apply, z, a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · exact hasDerivAt_exp_mul a (v 0) t
    · exact hz1_deriv t
    · exact hasDerivAt_exp_mul a (v 2) t
  have heq : ∀ᶠ t in Filter.atTop,
      NormedSpace.exp (t • fderiv ℝ (szekeresGUPField β) (P1 β)) v = z t := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← show z 0 = v by ext i; fin_cases i <;> simp [z, hz1_0]]
    exact (ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      (continuous_iff_continuousAt.mpr fun s ↦ (hz_deriv s).continuousAt).continuousOn
      (fun s _ ↦ (hz_deriv s).hasDerivWithinAt) ht).symm
  have hz_lim : Filter.Tendsto z Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]; refine forall_fin3
      (by simpa [z] using (tendsto_exp_neg_mul_atTop ha).mul_const (v 0))
      (by simpa [z] using hz1_lim)
      (by simpa [z] using (tendsto_exp_neg_mul_atTop ha).mul_const (v 2))
  exact hz_lim.congr' (heq.mono fun _ h ↦ h.symm)

/-- Global linear asymptotic stability of `P₁`: for `|β| < 1 / 5`, the stable subspace of the
linearized operator `fderiv ℝ (szekeresGUPField β) (P1 β)` is the entire space `⊤`. -/
theorem stableSubspace_P1_eq_top {β : ℝ} (hβ : |β| < 1 / 5) :
    (fderiv ℝ (szekeresGUPField β) (P1 β)).stableSubspace = ⊤ := by
  rw [Submodule.eq_top_iff']; intro v; have := abs_lt.mp hβ
  by_cases hβ0 : β = 0
  · subst hβ0; have ha0 : (-1 / 3 : ℝ) < 0 := by norm_num
    refine mem_stableSubspace_P1 hβ v (fun t ↦ Real.exp (-1 / 3 * t) * (v 1 - t * v 2))
      (by simp) (fun t ↦ ?_) ?_
    · have hlin : HasDerivAt (fun s : ℝ ↦ v 1 - s * v 2) (-v 2) t :=
        ((hasDerivAt_const t (v 1)).sub ((hasDerivAt_id' t).mul_const (v 2))).congr_deriv
          (by ring)
      exact (((hasDerivAt_id' t).const_mul (-1 / 3 : ℝ)).exp.mul hlin).congr_deriv
        (by simp only [add_zero, mul_zero]; ring)
    · have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-1 / 3 * t) * v 1) Filter.atTop (nhds 0) :=
        by simpa using (tendsto_exp_neg_mul_atTop ha0).mul_const (v 1)
      have h1 : Filter.Tendsto (fun t : ℝ ↦ (t / 3) ^ 1 * Real.exp (-(t / 3)) * (3 * v 2))
          Filter.atTop (nhds 0) := by
        simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))).mul_const (3 * v 2)
      simpa [sub_zero] using Filter.Tendsto.congr
        (fun t ↦ show Real.exp (-1 / 3 * t) * v 1 -
          (t / 3) ^ 1 * Real.exp (-(t / 3)) * (3 * v 2) =
          Real.exp (-1 / 3 * t) * (v 1 - t * v 2) by ring) (h0.sub h1)
  · let a : ℝ := -(1 + 5 * β) / 3; let b : ℝ := -(1 + β) / 3; let c : ℝ := -(1 + 2 * β)
    have ha : a < 0 := by dsimp [a]; linarith
    have hb : b < 0 := by dsimp [b]; linarith
    have hab : a - b ≠ 0 := by dsimp [a, b]; intro h; exact hβ0 (by linarith)
    let k : ℝ := c * v 2 / (a - b)
    have hk : k * (a - b) = c * v 2 := div_mul_cancel₀ _ hab
    refine mem_stableSubspace_P1 hβ v
      (fun t ↦ Real.exp (b * t) * (v 1 - k) + Real.exp (a * t) * k) (by simp) (fun t ↦ ?_) ?_
    · refine ((hasDerivAt_exp_mul b (v 1 - k) t).add (hasDerivAt_exp_mul a k t)).congr_deriv ?_
      calc
        b * (Real.exp (b * t) * (v 1 - k)) + a * (Real.exp (a * t) * k)
          = b * (Real.exp (b * t) * (v 1 - k) + Real.exp (a * t) * k) +
              k * (a - b) * Real.exp (a * t) := by ring
        _ = b * (Real.exp (b * t) * (v 1 - k) + Real.exp (a * t) * k) +
              c * v 2 * Real.exp (a * t) := by rw [hk]
        _ = -(1 + β) / 3 * (Real.exp (b * t) * (v 1 - k) + Real.exp (a * t) * k) -
              (1 + 2 * β) * (Real.exp (-(1 + 5 * β) / 3 * t) * v 2) := by
            dsimp [a, b, c]; ring
    · simpa using ((tendsto_exp_neg_mul_atTop hb).mul_const (v 1 - k)).add
        ((tendsto_exp_neg_mul_atTop ha).mul_const k)

/-! ### Stationary points `P₂ = (1 + 4β, 0, 0)` and `P₂Exact` -/

/-- Quadratic factor of the characteristic polynomial of `szekeresGUPJacobian β (P2 β)`. -/
def quadFactorP2 (β : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 + Polynomial.C (1 / 6 - β / 2 - 2 * β ^ 2) * Polynomial.X +
    Polynomial.C (-1 / 6 - 7 / 6 * β - 23 / 9 * β ^ 2 - 2 / 3 * β ^ 3 + 8 / 9 * β ^ 4)

@[simp]
theorem eval_quadFactorP2 (β μ : ℝ) :
    (quadFactorP2 β).eval μ = μ ^ 2 + (1 / 6 - β / 2 - 2 * β ^ 2) * μ +
      (-1 / 6 - 7 / 6 * β - 23 / 9 * β ^ 2 - 2 / 3 * β ^ 3 + 8 / 9 * β ^ 4) := by
  unfold quadFactorP2; simp

/-- Quadratic factor of the characteristic polynomial at `P2Exact β` and its linearization. -/
def quadFactorP2Exact (β : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 + Polynomial.C (1 / 6 - β / 2) * Polynomial.X +
    Polynomial.C (-1 / 6 - 7 / 6 * β - 5 / 3 * β ^ 2)

@[simp]
theorem eval_quadFactorP2Exact (β μ : ℝ) :
    (quadFactorP2Exact β).eval μ = μ ^ 2 + (1 / 6 - β / 2) * μ +
      (-1 / 6 - 7 / 6 * β - 5 / 3 * β ^ 2) := by unfold quadFactorP2Exact; simp

/-- Exact characteristic polynomial factorization at `P₂`. -/
theorem charpoly_P2 (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobian β (P2 β)) =
      (Polynomial.X - Polynomial.C ((1 + 5 * β + 8 * β ^ 2) / 3)) * quadFactorP2 β := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Exact characteristic polynomial factorization at `P₂Exact` for `1 + β ≠ 0`. -/
theorem charpoly_P2Exact {β : ℝ} (hβ : 1 + β ≠ 0) :
    Matrix.charpoly (szekeresGUPJacobian β (P2Exact β)) =
      (Polynomial.X - Polynomial.C ((1 + 5 * β) / 3)) * quadFactorP2Exact β := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; field_simp [hβ]; ring

/-- Characteristic polynomial factorization of the `O(β²)`-truncated linearized Jacobian at
`P₂`. -/
theorem charpoly_P2_lin (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobianLin β ![1, 0, 0] ![4, 0, 0]) =
      (Polynomial.X - Polynomial.C ((1 + 5 * β) / 3)) * quadFactorP2Exact β := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Erratum refutation for the third eigenvalue claimed at `P₂`: neither at `β = 0` (`μ = 3`) nor
for any `|β| ≤ 1 / 10` is `(15 + 8 * β) / 5` an eigenvalue of the Jacobian at `P₂`, of its
first-order truncation, or of the Jacobian at `P₂Exact`. -/
theorem P2_eigenvalue_paper_erratum :
    (¬ Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField 0) (P2 0) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) 3) ∧
    (¬ Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField 0) (P2Exact 0) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) 3) ∧
    (∀ β : ℝ, |β| ≤ 1 / 10 →
      ¬ Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P2 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
        ((15 + 8 * β) / 5) ∧
      ¬ Module.End.HasEigenvalue (szekeresGUPJacobianLin β ![1, 0, 0] ![4, 0, 0]).toLin'
        ((15 + 8 * β) / 5) ∧
      ¬ Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P2Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
        ((15 + 8 * β) / 5)) := by
  refine ⟨hasEigenvalue_fderiv_szekeresGUPField_iff.not.mpr
      (not_hasEigenvalue_of_charpoly_mul (charpoly_P2 0) (by norm_num) (by simp; norm_num)),
    hasEigenvalue_fderiv_szekeresGUPField_iff.not.mpr
      (not_hasEigenvalue_of_charpoly_mul (charpoly_P2Exact (by norm_num))
        (by norm_num) (by simp; norm_num)),
    fun β hβ ↦ ?_⟩
  have := abs_le.mp hβ; have h1β : 1 + β ≠ 0 := by linarith
  have hl1 : 0 < (15 + 8 * β) / 5 - (1 + 5 * β + 8 * β ^ 2) / 3 :=
    poly4_pos_eq hβ (8 / 3) (-1 / 15) (-8 / 3) 0 0 (by ring) (by norm_num)
  have hl2 : 0 < (15 + 8 * β) / 5 - (1 + 5 * β) / 3 := by linarith
  have hq1 : 0 < (quadFactorP2 β).eval ((15 + 8 * β) / 5) :=
    poly4_pos_eq hβ (28 / 3) (36 / 5) (-1529 / 225) (-58 / 15) (8 / 9) (by simp; ring)
      (by norm_num)
  have hq2 : 0 < (quadFactorP2Exact β).eval ((15 + 8 * β) / 5) :=
    poly4_pos_eq hβ (28 / 3) (36 / 5) (7 / 75) 0 0 (by simp; ring) (by norm_num)
  exact ⟨hasEigenvalue_fderiv_szekeresGUPField_iff.not.mpr
      (not_hasEigenvalue_of_charpoly_mul (charpoly_P2 β) hl1.ne' hq1.ne'),
    not_hasEigenvalue_of_charpoly_mul (charpoly_P2_lin β) hl2.ne' hq2.ne',
    hasEigenvalue_fderiv_szekeresGUPField_iff.not.mpr
      (not_hasEigenvalue_of_charpoly_mul (charpoly_P2Exact h1β) hl2.ne' hq2.ne')⟩

/-- Exact `O(β²)` residuals of the repaired first-order eigenvalues `-(5 + 11 * β) / 10` and
`(5 + 24 * β) / 15` in the quadratic factors at `P₂` and `P₂Exact`. -/
theorem P2_repaired_eigenvalue_residual (β : ℝ) :
    (quadFactorP2 β).eval (-(5 + 11 * β) / 10) =
      β ^ 2 * (46 / 225 + 23 / 15 * β + 8 / 9 * β ^ 2) ∧
    (quadFactorP2 β).eval ((5 + 24 * β) / 15) =
      β ^ 2 * (-329 / 225 - 58 / 15 * β + 8 / 9 * β ^ 2) ∧
    (quadFactorP2Exact β).eval (-(5 + 11 * β) / 10) = β ^ 2 * (7 / 75) ∧
    (quadFactorP2Exact β).eval ((5 + 24 * β) / 15) = β ^ 2 * (7 / 75) := by
  simp only [eval_quadFactorP2, eval_quadFactorP2Exact]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Hyperbolic saddle classification at `P₂`: for `|β| ≤ 1 / 20`, the Jacobian at `P₂` has the
exact positive eigenvalue `(1 + 5 * β + 8 * β ^ 2) / 3`, a negative eigenvalue `μ₂` within
`β²` of `-(5 + 11 * β) / 10`, and a positive eigenvalue `μ₃` within `3 * β²` of
`(5 + 24 * β) / 15`. When `0 < |β| ≤ 1 / 100`, all three eigenvalues are distinct. -/
theorem eigenvalues_P2_saddle {β : ℝ} (hβ : |β| ≤ 1 / 20) :
    Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P2 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      ((1 + 5 * β + 8 * β ^ 2) / 3) ∧
      0 < (1 + 5 * β + 8 * β ^ 2) / 3 ∧
    (∃ μ₂ ∈ Set.Icc (-(5 + 11 * β) / 10 - β ^ 2) (-(5 + 11 * β) / 10 + β ^ 2),
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P2 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂ ∧ μ₂ < 0) ∧
    (∃ μ₃ ∈ Set.Icc ((5 + 24 * β) / 15 - 3 * β ^ 2) ((5 + 24 * β) / 15 + 3 * β ^ 2),
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P2 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃ ∧ 0 < μ₃ ∧
      (β ≠ 0 → |β| ≤ 1 / 100 → μ₃ ≠ (1 + 5 * β + 8 * β ^ 2) / 3)) := by
  have := abs_le.mp hβ; have hsq : β ^ 2 ≤ 1 / 400 := by nlinarith
  have h1 := hasEigenvalue_fderiv_szekeresGUPField_iff.mpr
    (hasEigenvalue_of_charpoly_left (charpoly_P2 β))
  obtain ⟨μ₂, hμ₂, hev₂⟩ := hasEig_Icc_pm hβ (charpoly_P2 β)
    (-(5 + 11 * β) / 10 - β ^ 2) (-(5 + 11 * β) / 10 + β ^ 2)
    (467 / 450) (127 / 30) (35 / 9) 0 0 (-283 / 450) (-7 / 6) (-1 / 9) 0 0
  obtain ⟨μ₃, hμ₃, hev₃⟩ := hasEig_Icc_mp hβ (charpoly_P2 β)
    ((5 + 24 * β) / 15 - 3 * β ^ 2) ((5 + 24 * β) / 15 + 3 * β ^ 2)
    (-1783 / 450) (-359 / 30) (143 / 9) 0 0 (467 / 450) (127 / 30) (35 / 9) 0 0
  refine ⟨h1, by nlinarith [sq_nonneg β], ⟨μ₂, hμ₂, hev₂, by linarith [hμ₂.2]⟩,
    ⟨μ₃, hμ₃, hev₃, by linarith [hμ₃.1], fun hne h100 ↦ ?_⟩⟩
  have := abs_le.mp h100
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact (lt_of_lt_of_le (by nlinarith :
      (1 + 5 * β + 8 * β ^ 2) / 3 < (5 + 24 * β) / 15 - 3 * β ^ 2) hμ₃.1).ne'
  · exact (lt_of_le_of_lt hμ₃.2 (by nlinarith :
      (5 + 24 * β) / 15 + 3 * β ^ 2 < (1 + 5 * β + 8 * β ^ 2) / 3)).ne

/-- Hyperbolic saddle classification at `P₂Exact`: for `|β| ≤ 1 / 20`, `P₂Exact β` has the
positive eigenvalue `(1 + 5 * β) / 3`, a negative eigenvalue `μ₂` within `β²` of
`-(5 + 11 * β) / 10`, and a positive eigenvalue `μ₃` within `3 * β²` of `(5 + 24 * β) / 15`. -/
theorem eigenvalues_P2Exact_saddle {β : ℝ} (hβ : |β| ≤ 1 / 20) :
    Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P2Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      ((1 + 5 * β) / 3) ∧
      0 < (1 + 5 * β) / 3 ∧
    (∃ μ₂ ∈ Set.Icc (-(5 + 11 * β) / 10 - β ^ 2) (-(5 + 11 * β) / 10 + β ^ 2),
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P2Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂ ∧ μ₂ < 0) ∧
    (∃ μ₃ ∈ Set.Icc ((5 + 24 * β) / 15 - 3 * β ^ 2) ((5 + 24 * β) / 15 + 3 * β ^ 2),
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P2Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃ ∧
      0 < μ₃) := by
  have := abs_le.mp hβ; have hsq : β ^ 2 ≤ 1 / 400 := by nlinarith
  have h1β : 1 + β ≠ 0 := by linarith
  have h1 := hasEigenvalue_fderiv_szekeresGUPField_iff.mpr
    (hasEigenvalue_of_charpoly_left (charpoly_P2Exact h1β))
  obtain ⟨μ₂, hμ₂, hev₂⟩ := hasEig_Icc_pm hβ (charpoly_P2Exact h1β)
    (-(5 + 11 * β) / 10 - β ^ 2) (-(5 + 11 * β) / 10 + β ^ 2)
    (139 / 150) (27 / 10) 1 0 0 (-37 / 50) (-27 / 10) 1 0 0
  obtain ⟨μ₃, hμ₃, hev₃⟩ := hasEig_Icc_mp hβ (charpoly_P2Exact h1β)
    ((5 + 24 * β) / 15 - 3 * β ^ 2) ((5 + 24 * β) / 15 + 3 * β ^ 2)
    (-361 / 150) (-81 / 10) 9 0 0 (389 / 150) (81 / 10) 9 0 0
  exact ⟨h1, by linarith, ⟨μ₂, hμ₂, hev₂, by linarith [hμ₂.2]⟩,
    ⟨μ₃, hμ₃, hev₃, by linarith [hμ₃.1]⟩⟩

/-! ### Stationary point `P₃ = (0, 1/3 + 4β/5, 2/9 + 49β/45)` -/

/-- Quadratic factor of the characteristic polynomial of `szekeresGUPJacobian β (P3 β)`. -/
def quadFactorP3 (β : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 +
    Polynomial.C (-7 / 3 - 133 / 15 * β - 4 / 5 * β ^ 2 + 96 / 5 * β ^ 3) * Polynomial.X +
    Polynomial.C (10 / 9 + 427 / 45 * β + 3731 / 225 * β ^ 2 - 44362 / 1125 * β ^ 3 -
      210112 / 1875 * β ^ 4 - 1152 / 625 * β ^ 5 + 55296 / 625 * β ^ 6)

@[simp]
theorem eval_quadFactorP3 (β μ : ℝ) :
    (quadFactorP3 β).eval μ = μ ^ 2 +
      (-7 / 3 - 133 / 15 * β - 4 / 5 * β ^ 2 + 96 / 5 * β ^ 3) * μ +
      (10 / 9 + 427 / 45 * β + 3731 / 225 * β ^ 2 - 44362 / 1125 * β ^ 3 -
        210112 / 1875 * β ^ 4 - 1152 / 625 * β ^ 5 + 55296 / 625 * β ^ 6) := by
  unfold quadFactorP3; simp

/-- Exact characteristic polynomial factorization at `P₃`. -/
theorem charpoly_P3 (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobian β (P3 β)) =
      (Polynomial.X - Polynomial.C ((25 + 85 * β + 32 * β ^ 2 - 192 * β ^ 3) / 25)) *
        quadFactorP3 β := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Characteristic polynomial factorization of the `O(β²)`-truncated linearized Jacobian at
`P₃`. -/
theorem charpoly_P3_lin (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobianLin β ![0, 1 / 3, 2 / 9] ![0, 4 / 5, 49 / 45]) =
      (Polynomial.X - Polynomial.C (1 + 17 / 5 * β)) *
        (Polynomial.X ^ 2 + Polynomial.C (-7 / 3 - 133 / 15 * β) * Polynomial.X +
          Polynomial.C (10 / 9 + 427 / 45 * β + 218 / 15 * β ^ 2)) := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Hyperbolic source classification at `P₃`: for `|β| ≤ 1 / 20`, every real eigenvalue of
`fderiv ℝ (szekeresGUPField β) (P3 β)` is strictly positive, and the operator admits three
distinct positive eigenvalues matching `1 + 17 / 5 * β`, `2 / 3 + 161 / 45 * β`, and
`5 / 3 + 238 / 45 * β` up to `O(β²)`. -/
theorem eigenvalues_P3_source {β : ℝ} (hβ : |β| ≤ 1 / 20) :
    (∀ μ : ℝ, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P3 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ → 0 < μ) ∧
    (let μ₁ := (25 + 85 * β + 32 * β ^ 2 - 192 * β ^ 3) / 25;
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P3 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₁ ∧
      |μ₁ - (1 + 17 / 5 * β)| ≤ 2 * β ^ 2 ∧
      ∃ μ₂ ∈ Set.Icc (2 / 3 + 161 / 45 * β - 5 * β ^ 2) (2 / 3 + 161 / 45 * β + 5 * β ^ 2),
        Module.End.HasEigenvalue
          (fderiv ℝ (szekeresGUPField β) (P3 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂ ∧
      ∃ μ₃ ∈ Set.Icc (5 / 3 + 238 / 45 * β - 5 * β ^ 2) (5 / 3 + 238 / 45 * β + 5 * β ^ 2),
        Module.End.HasEigenvalue
          (fderiv ℝ (szekeresGUPField β) (P3 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃ ∧
      0 < μ₂ ∧ μ₂ < μ₁ ∧ μ₁ < μ₃) := by
  have hc1_neg : -7 / 3 - 133 / 15 * β - 4 / 5 * β ^ 2 + 96 / 5 * β ^ 3 < 0 :=
    poly4_neg_eq hβ (-7 / 3) (-133 / 15) (-4 / 5) (96 / 5) 0 (by ring) (by norm_num)
  have hc0_pos : 0 < 10 / 9 + 427 / 45 * β + 3731 / 225 * β ^ 2 - 44362 / 1125 * β ^ 3 -
      210112 / 1875 * β ^ 4 - 1152 / 625 * β ^ 5 + 55296 / 625 * β ^ 6 := by
    have hlo := poly4_pos_eq hβ (991 / 900) (427 / 45) (3731 / 225) (-44362 / 1125)
      (-210112 / 1875) (by rfl) (by norm_num)
    have h5 : |(-1152 / 625 : ℝ) * β ^ 5| ≤ 9 / 15625000 :=
      (abs_mul_pow_le hβ _ 5).trans (by norm_num)
    have h6 : |(55296 / 625 : ℝ) * β ^ 6| ≤ 54 / 1953125 :=
      (abs_mul_pow_le hβ _ 6).trans (by norm_num)
    linarith [(abs_le.mp h5).1, (abs_le.mp h6).1]
  have hμ₁_pos : 0 < (25 + 85 * β + 32 * β ^ 2 - 192 * β ^ 3) / 25 :=
    poly4_pos_eq hβ 1 (17 / 5) (32 / 25) (-192 / 25) 0 (by ring) (by norm_num)
  have hall : ∀ μ : ℝ, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P3 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ → 0 < μ := by
    intro μ hμ; by_contra hle; have hμ0 : μ ≤ 0 := not_lt.mp hle
    have hq : 0 < (quadFactorP3 β).eval μ := by
      rw [eval_quadFactorP3]
      have := mul_nonneg_of_nonpos_of_nonpos hc1_neg.le hμ0; nlinarith [sq_nonneg μ]
    exact hasEigenvalue_fderiv_szekeresGUPField_iff.not.mpr
      (not_hasEigenvalue_of_charpoly_mul (charpoly_P3 β) (by linarith) hq.ne') hμ
  have h1 := hasEigenvalue_fderiv_szekeresGUPField_iff.mpr
    (hasEigenvalue_of_charpoly_left (charpoly_P3 β))
  have h1_err : |(25 + 85 * β + 32 * β ^ 2 - 192 * β ^ 3) / 25 - (1 + 17 / 5 * β)| ≤
      2 * β ^ 2 := by
    rw [show (25 + 85 * β + 32 * β ^ 2 - 192 * β ^ 3) / 25 - (1 + 17 / 5 * β) =
      (32 / 25 : ℝ) * β ^ 2 + (-192 / 25) * β ^ 3 by ring]
    exact abs_sub_cubic_le_of_twentieth hβ (by norm_num)
  obtain ⟨μ₂, hμ₂, hev₂⟩ := hasEig_Icc_pm hβ (charpoly_P3 β)
    (2 / 3 + 161 / 45 * β - 5 * β ^ 2) (2 / 3 + 161 / 45 * β + 5 * β ^ 2)
    (4306 / 2025) (-23557 / 1125) (-8979 / 625) (-61152 / 625) (55296 / 625)
    (-15944 / 2025) (-14269 / 375) (-13979 / 625) (58848 / 625) (55296 / 625)
  obtain ⟨μ₃, hμ₃, hev₃⟩ := hasEig_Icc_mp hβ (charpoly_P3 β)
    (5 / 3 + 238 / 45 * β - 5 * β ^ 2) (5 / 3 + 238 / 45 * β + 5 * β ^ 2)
    (-17564 / 2025) (-22747 / 1125) (34663 / 1875) (-61152 / 625) (55296 / 625)
    (2686 / 2025) (-3497 / 1125) (19663 / 1875) (58848 / 625) (55296 / 625)
  have := abs_le.mp hβ; have hsq : β ^ 2 ≤ 1 / 400 := by nlinarith
  have hμ₁_sep := abs_le.mp h1_err
  exact ⟨hall, h1, h1_err, ⟨μ₂, hμ₂, hev₂, ⟨μ₃, hμ₃, hev₃,
    by linarith [hμ₂.1], by linarith [hμ₂.2, hμ₁_sep.1], by linarith [hμ₃.1, hμ₁_sep.2]⟩⟩⟩

/-! ### Stationary point `P₄ = (0, -(1/12 + 3β/10), 1/32 + 13β/160)` -/

/-- Quadratic factor of the characteristic polynomial of `szekeresGUPJacobian β (P4 β)`. -/
def quadFactorP4 (β : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 +
    Polynomial.C (3 / 8 + 19 / 120 * β - 21 / 10 * β ^ 2 + 27 / 10 * β ^ 3) * Polynomial.X +
    Polynomial.C (-5 / 32 - 39 / 40 * β - 1827 / 800 * β ^ 2 - 111 / 1000 * β ^ 3 +
      11673 / 5000 * β ^ 4 - 7533 / 2500 * β ^ 5 + 2187 / 1250 * β ^ 6)

@[simp]
theorem eval_quadFactorP4 (β μ : ℝ) :
    (quadFactorP4 β).eval μ = μ ^ 2 +
      (3 / 8 + 19 / 120 * β - 21 / 10 * β ^ 2 + 27 / 10 * β ^ 3) * μ +
      (-5 / 32 - 39 / 40 * β - 1827 / 800 * β ^ 2 - 111 / 1000 * β ^ 3 +
        11673 / 5000 * β ^ 4 - 7533 / 2500 * β ^ 5 + 2187 / 1250 * β ^ 6) := by
  unfold quadFactorP4; simp

/-- Exact characteristic polynomial factorization at `P₄`. -/
theorem charpoly_P4 (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobian β (P4 β)) =
      (Polynomial.X - Polynomial.C ((-25 - 115 * β + 48 * β ^ 2 - 108 * β ^ 3) / 100)) *
        quadFactorP4 β := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Characteristic polynomial factorization of the `O(β²)`-truncated linearized Jacobian at
`P₄`. -/
theorem charpoly_P4_lin (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobianLin β ![0, -1 / 12, 1 / 32] ![0, -3 / 10, 13 / 160]) =
      (Polynomial.X - Polynomial.C (-(5 + 23 * β) / 20)) *
        (Polynomial.X ^ 2 + Polynomial.C (3 / 8 + 19 / 120 * β) * Polynomial.X +
          Polynomial.C (-5 / 32 - 39 / 40 * β - 53 / 40 * β ^ 2)) := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Erratum refutation and repair for the first eigenvalue claimed at `P₄`: `-(5 - 23 * β) / 4`
is neither an eigenvalue at `β = 0` (`-5 / 4`), nor for any `|β| ≤ 1 / 12` (in either the exact
Jacobian or its first-order truncation), while the repaired formula `-(5 + 23 * β) / 20` is an
exact eigenvalue of the linearized Jacobian and matches the exact first eigenvalue up to
`O(β²)`. -/
theorem P4_eigenvalue_paper_erratum :
    (¬ Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField 0) (P4 0) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (-5 / 4)) ∧
    (∀ β : ℝ, |β| ≤ 1 / 12 →
      ¬ Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P4 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
        (-(5 - 23 * β) / 4) ∧
      ¬ Module.End.HasEigenvalue
        (szekeresGUPJacobianLin β ![0, -1 / 12, 1 / 32] ![0, -3 / 10, 13 / 160]).toLin'
        (-(5 - 23 * β) / 4)) ∧
    (∀ β : ℝ, Module.End.HasEigenvalue
      (szekeresGUPJacobianLin β ![0, -1 / 12, 1 / 32] ![0, -3 / 10, 13 / 160]).toLin'
      (-(5 + 23 * β) / 20) ∧
      (-25 - 115 * β + 48 * β ^ 2 - 108 * β ^ 3) / 100 - -(5 + 23 * β) / 20 =
        β ^ 2 * (12 / 25 - 27 / 25 * β)) := by
  refine ⟨hasEigenvalue_fderiv_szekeresGUPField_iff.not.mpr
      (not_hasEigenvalue_of_charpoly_mul (charpoly_P4 0) (by norm_num) (by simp; norm_num)),
    fun β hβ ↦ ?_,
    fun β ↦ ⟨hasEigenvalue_of_charpoly_left (charpoly_P4_lin β), by ring⟩⟩
  have := abs_le.mp hβ; have ht : 0 ≤ 1 / 12 - β := by linarith
  have hl1 : -(5 - 23 * β) / 4 - (-25 - 115 * β + 48 * β ^ 2 - 108 * β ^ 3) / 100 < 0 :=
    poly4_neg_eq hβ (-1) (69 / 10) (-12 / 25) (27 / 25) 0 (by ring) (by norm_num)
  have hl2 : -(5 - 23 * β) / 4 - -(5 + 23 * β) / 20 < 0 := by linarith
  have hq1 : 0 < (quadFactorP4 β).eval (-(5 - 23 * β) / 4) := by
    let t := 1 / 12 - β
    have hpos : 0 < 7142191 / 138240000 + 22913767 / 2880000 * t +
        29905819 / 960000 * t ^ 2 + 6123 / 625 * t ^ 3 + 335727 / 20000 * t ^ 4 +
        2673 / 1250 * t ^ 5 + 2187 / 1250 * t ^ 6 := by positivity
    convert hpos using 1; simp only [eval_quadFactorP4, t]; ring
  have hq2 : 0 < (Polynomial.X ^ 2 + Polynomial.C (3 / 8 + 19 / 120 * β) * Polynomial.X +
      Polynomial.C (-5 / 32 - 39 / 40 * β - 53 / 40 * β ^ 2)).eval
      (-(5 - 23 * β) / 4) := by
    let t := 1 / 12 - β
    have hpos : 0 < 667 / 13824 + 22897 / 2880 * t + 15671 / 480 * t ^ 2 := by positivity
    convert hpos using 1; simp [t]; ring
  exact ⟨hasEigenvalue_fderiv_szekeresGUPField_iff.not.mpr
      (not_hasEigenvalue_of_charpoly_mul (charpoly_P4 β) hl1.ne hq1.ne'),
    not_hasEigenvalue_of_charpoly_mul (charpoly_P4_lin β) hl2.ne hq2.ne'⟩

/-- Hyperbolic saddle classification at `P₄`: for `|β| ≤ 1 / 20`, the linearization at `P₄` has
two strictly negative eigenvalues `μ₂ < μ₁ < 0` and one strictly positive eigenvalue `μ₃ > 0`,
matching `-(5 + 23 * β) / 20`, `-5 / 8 - 1031 / 840 * β`, and `1 / 4 + 449 / 420 * β` up to
`O(β²)`. -/
theorem eigenvalues_P4_saddle {β : ℝ} (hβ : |β| ≤ 1 / 20) :
    (let μ₁ := (-25 - 115 * β + 48 * β ^ 2 - 108 * β ^ 3) / 100;
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P4 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₁ ∧
        |μ₁ - -(5 + 23 * β) / 20| ≤ 2 * β ^ 2 ∧
      (∃ μ₂ ∈ Set.Icc (-5 / 8 - 1031 / 840 * β - 2 * β ^ 2) (-5 / 8 - 1031 / 840 * β + 2 * β ^ 2),
        Module.End.HasEigenvalue
          (fderiv ℝ (szekeresGUPField β) (P4 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂ ∧
        ∃ μ₃ ∈ Set.Icc (1 / 4 + 449 / 420 * β - 2 * β ^ 2) (1 / 4 + 449 / 420 * β + 2 * β ^ 2),
          Module.End.HasEigenvalue
            (fderiv ℝ (szekeresGUPField β) (P4 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃ ∧
          μ₂ < μ₁ ∧ μ₁ < 0 ∧ 0 < μ₃)) := by
  have := abs_le.mp hβ; have hsq : β ^ 2 ≤ 1 / 400 := by nlinarith
  have h1 := hasEigenvalue_fderiv_szekeresGUPField_iff.mpr
    (hasEigenvalue_of_charpoly_left (charpoly_P4 β))
  have h1_err : |(-25 - 115 * β + 48 * β ^ 2 - 108 * β ^ 3) / 100 - -(5 + 23 * β) / 20| ≤
      2 * β ^ 2 := by
    rw [show (-25 - 115 * β + 48 * β ^ 2 - 108 * β ^ 3) / 100 - -(5 + 23 * β) / 20 =
      (12 / 25 : ℝ) * β ^ 2 + (-27 / 25) * β ^ 3 by ring]
    exact abs_sub_cubic_le_of_twentieth hβ (by norm_num)
  obtain ⟨μ₂, hμ₂, hev₂⟩ := hasEig_Icc_pm hβ (charpoly_P4 β)
    (-5 / 8 - 1031 / 840 * β - 2 * β ^ 2) (-5 / 8 - 1031 / 840 * β + 2 * β ^ 2)
    (368831 / 176400) (37603 / 7000) (505447 / 70000) (-21033 / 2500) (2187 / 1250)
    (-248569 / 176400) (-26697 / 7000) (-82553 / 70000) (5967 / 2500) (2187 / 1250)
  obtain ⟨μ₃, hμ₃, hev₃⟩ := hasEig_Icc_mp hβ (charpoly_P4 β)
    (1 / 4 + 449 / 420 * β - 2 * β ^ 2) (1 / 4 + 449 / 420 * β + 2 * β ^ 2)
    (-35794 / 11025) (-43917 / 7000) (58717 / 4375) (-21033 / 2500) (2187 / 1250)
    (5587 / 22050) (20383 / 7000) (21967 / 4375) (5967 / 2500) (2187 / 1250)
  have hμ₁_sep := abs_le.mp h1_err
  exact ⟨h1, h1_err, ⟨μ₂, hμ₂, hev₂, ⟨μ₃, hμ₃, hev₃,
    by linarith [hμ₂.2, hμ₁_sep.1], by linarith [hμ₁_sep.2], by linarith [hμ₃.1]⟩⟩⟩

end Papers.arxiv_2502_11189
