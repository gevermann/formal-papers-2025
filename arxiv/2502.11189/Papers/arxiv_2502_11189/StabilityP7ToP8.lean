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
public import Papers.arxiv_2502_11189.StabilityP1ToP4
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Stability Analysis of Stationary Points `P₇` and `P₈` and Global Summary

Characteristic polynomials, exact and asymptotic eigenvalue classifications, saddle proofs,
discrepancy refutations, and global phase-space summaries for `P₇`, `P₈`, and their exact
counterparts `P₇Exact` and `P₈Exact` (`arXiv:2502.11189v1`), proved under standard Lean axioms.

## Main declarations

* `charpoly_P7`, `eigenvalues_P7_saddle`, `P7_not_source_erratum`, `eigenvalues_P7Exact_saddle`:
  hyperbolic saddle classification of `P₇`/`P₇Exact` and refutation of the `P₇` source claim.
* `charpoly_P8`, `eigenvalues_P8_saddle`, `P8_not_source_erratum`, `eigenvalues_P8Exact_saddle`:
  hyperbolic saddle classification of `P₈`/`P₈Exact` and refutation of the `P₈` source claim.
* `stationaryPoints_zero_recover_seven`, `stationaryPoints_distinct_of_ne_zero`,
  `no_flat_vacuum_stationary_point_of_ne_zero`: seven undeformed equilibria (`P₇(0) = P₆(0)`),
  eight distinct equilibria for `β ≠ 0`, and absence of flat vacuum (Kasner) equilibria.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_11189

/-! ### Private algebraic and interval-arithmetic helpers -/

private lemma poly4_tail_abs_le {β r : ℝ} (hβ : |β| ≤ r) (c1 c2 c3 c4 : ℝ) :
    |c1 * β + c2 * β ^ 2 + c3 * β ^ 3 + c4 * β ^ 4| ≤
      |c1| * r + |c2| * r ^ 2 + |c3| * r ^ 3 + |c4| * r ^ 4 := by
  have h1 : |c1 * β| ≤ |c1| * r := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hβ (abs_nonneg c1)
  have h2 : |c2 * β ^ 2| ≤ |c2| * r ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg β) hβ 2) (abs_nonneg c2)
  have h3 : |c3 * β ^ 3| ≤ |c3| * r ^ 3 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg β) hβ 3) (abs_nonneg c3)
  have h4 : |c4 * β ^ 4| ≤ |c4| * r ^ 4 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg β) hβ 4) (abs_nonneg c4)
  exact (abs_add_le _ _).trans (by
    linarith only [h1, h2, h3, h4, abs_add_le (c1 * β + c2 * β ^ 2) (c3 * β ^ 3),
      abs_add_le (c1 * β) (c2 * β ^ 2)])

private lemma abs_mul_pow_le {β r : ℝ} (hβ : |β| ≤ r) (c : ℝ) (n : ℕ) :
    |c * β ^ n| ≤ |c| * r ^ n := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg β) hβ n) (abs_nonneg c)

private lemma poly4_pos_eq {β r x : ℝ} (hβ : |β| ≤ r) (c0 c1 c2 c3 c4 : ℝ)
    (hx : x = c0 + c1 * β + c2 * β ^ 2 + c3 * β ^ 3 + c4 * β ^ 4)
    (hb : |c1| * r + |c2| * r ^ 2 + |c3| * r ^ 3 + |c4| * r ^ 4 < c0) : 0 < x := by
  have h := (abs_le.mp (poly4_tail_abs_le hβ c1 c2 c3 c4)).1
  linarith

private lemma poly4_neg_eq {β r x : ℝ} (hβ : |β| ≤ r) (c0 c1 c2 c3 c4 : ℝ)
    (hx : x = c0 + c1 * β + c2 * β ^ 2 + c3 * β ^ 3 + c4 * β ^ 4)
    (hb : |c1| * r + |c2| * r ^ 2 + |c3| * r ^ 3 + |c4| * r ^ 4 < -c0) : x < 0 := by
  have h := (abs_le.mp (poly4_tail_abs_le hβ c1 c2 c3 c4)).2
  linarith

private lemma abs_sub_cubic_le_of_tenth {β c2 c3 M : ℝ} (hβ : |β| ≤ 1 / 10)
    (hM : |c2| + |c3| / 10 ≤ M) : |c2 * β ^ 2 + c3 * β ^ 3| ≤ M * β ^ 2 := by
  have h1 : |c3 * β| ≤ |c3| * (1 / 10) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hβ (abs_nonneg c3)
  have h2 : |c2 + c3 * β| ≤ M := (abs_add_le c2 (c3 * β)).trans (by linarith [(abs_le.mp h1).2])
  rw [show c2 * β ^ 2 + c3 * β ^ 3 = (c2 + c3 * β) * β ^ 2 by ring, abs_mul,
    abs_of_nonneg (sq_nonneg β)]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg β)

private lemma hasEigenvalue_of_charpoly_left {M : Matrix (Fin 3) (Fin 3) ℝ} {r : ℝ}
    {Q : Polynomial ℝ} (hcp : M.charpoly = (Polynomial.X - Polynomial.C r) * Q) :
    Module.End.HasEigenvalue M.toLin' r := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hcp,
    Polynomial.IsRoot.def]
  simp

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

private lemma hasEigenvalue_fderiv_Icc {β : ℝ} {x : Fin 3 → ℝ} (l u : ℝ) (hlu : l ≤ u)
    (hsign : (szekeresGUPJacobian β x).charpoly.eval l *
      (szekeresGUPJacobian β x).charpoly.eval u ≤ 0) :
    ∃ μ ∈ Set.Icc l u, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) x : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ := by
  obtain ⟨μ, hμ, hev⟩ := exists_hasEigenvalue_Icc l u hlu hsign
  exact ⟨μ, hμ, hasEigenvalue_fderiv_szekeresGUPField_iff.mpr hev⟩

private lemma iv_mul_bounds {x y a b c d : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : a * y ≤ x * y ∧ x * y ≤ b * y ∨ b * y ≤ x * y ∧ x * y ≤ a * y := by
    rcases le_total 0 y with h | h
    · exact Or.inl ⟨mul_le_mul_of_nonneg_right hx.1 h, mul_le_mul_of_nonneg_right hx.2 h⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_right hx.2 h, mul_le_mul_of_nonpos_right hx.1 h⟩
  have h2 : a * c ≤ a * y ∧ a * y ≤ a * d ∨ a * d ≤ a * y ∧ a * y ≤ a * c := by
    rcases le_total 0 a with h | h
    · exact Or.inl ⟨mul_le_mul_of_nonneg_left hy.1 h, mul_le_mul_of_nonneg_left hy.2 h⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_left hy.2 h, mul_le_mul_of_nonpos_left hy.1 h⟩
  have h3 : b * c ≤ b * y ∧ b * y ≤ b * d ∨ b * d ≤ b * y ∧ b * y ≤ b * c := by
    rcases le_total 0 b with h | h
    · exact Or.inl ⟨mul_le_mul_of_nonneg_left hy.1 h, mul_le_mul_of_nonneg_left hy.2 h⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_left hy.2 h, mul_le_mul_of_nonpos_left hy.1 h⟩
  constructor
  · rcases h1 with ⟨hl, _⟩ | ⟨hl, _⟩
    · rcases h2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> grind
    · rcases h3 with ⟨hb, _⟩ | ⟨hb, _⟩ <;> grind
  · rcases h1 with ⟨_, hr⟩ | ⟨_, hr⟩
    · rcases h3 with ⟨_, hb⟩ | ⟨_, hb⟩ <;> grind
    · rcases h2 with ⟨_, ha⟩ | ⟨_, ha⟩ <;> grind

/-! ### Stationary point `P₇ = (-4β, 1/6 + 5β/6, 2β/9)` and `P₇Exact` -/

/-- Quadratic factor of the characteristic polynomial of `szekeresGUPJacobian β (P7 β)`. -/
def quadFactorP7 (β : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 +
    Polynomial.C (-1 / 2 - 23 / 6 * β - 55 / 6 * β ^ 2 + 125 / 6 * β ^ 3) * Polynomial.X +
    Polynomial.C (2 / 3 * β + 73 / 18 * β ^ 2 + 109 / 9 * β ^ 3 - 214 / 9 * β ^ 4 -
      875 / 9 * β ^ 5 + 625 / 6 * β ^ 6)

@[simp]
theorem eval_quadFactorP7 (β μ : ℝ) :
    (quadFactorP7 β).eval μ = μ ^ 2 +
      (-1 / 2 - 23 / 6 * β - 55 / 6 * β ^ 2 + 125 / 6 * β ^ 3) * μ +
      (2 / 3 * β + 73 / 18 * β ^ 2 + 109 / 9 * β ^ 3 - 214 / 9 * β ^ 4 -
        875 / 9 * β ^ 5 + 625 / 6 * β ^ 6) := by
  unfold quadFactorP7; simp

/-- Exact characteristic polynomial factorization at `P₇`. -/
theorem charpoly_P7 (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobian β (P7 β)) =
      (Polynomial.X - Polynomial.C (-1 / 2 - 3 * β + 7 / 6 * β ^ 2 - 25 / 3 * β ^ 3)) *
        quadFactorP7 β := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Characteristic polynomial factorization of the `O(β²)`-truncated linearized Jacobian at
`P₇`. -/
theorem charpoly_P7_lin (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobianLin β ![0, 1 / 6, 0] ![-4, 5 / 6, 2 / 9]) =
      (Polynomial.X - Polynomial.C (-1 / 2 - 3 * β)) *
        (Polynomial.X ^ 2 + Polynomial.C (-1 / 2 - 23 / 6 * β) * Polynomial.X +
          Polynomial.C (2 / 3 * β - 22 / 9 * β ^ 2)) := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Hyperbolic saddle classification at `P₇` for `|β| ≤ 1 / 20`: the Jacobian has exact negative
eigenvalue `μ₁ = -1/2 - 3β + 7/6 β^2 - 25/3 β^3 < 0`, a small eigenvalue `μ₂` within `2 β^2` of
`4β/3` (negative when `β < 0`, positive when `β > 0`), and a positive eigenvalue `μ₃` within
`10 β^2` of `(1 + 5β)/2`. -/
theorem eigenvalues_P7_saddle {β : ℝ} (hβ : |β| ≤ 1 / 20) :
    (let μ₁ := -1 / 2 - 3 * β + 7 / 6 * β ^ 2 - 25 / 3 * β ^ 3
     Module.End.HasEigenvalue
       (fderiv ℝ (szekeresGUPField β) (P7 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₁ ∧
     |μ₁ - (-1 / 2 - 3 * β)| ≤ 2 * β ^ 2 ∧ μ₁ < 0 ∧
     (∃ μ₂ ∈ Set.Icc (4 / 3 * β - 2 * β ^ 2) (4 / 3 * β + 2 * β ^ 2),
       Module.End.HasEigenvalue
         (fderiv ℝ (szekeresGUPField β) (P7 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂ ∧
       (β < 0 → μ₂ < 0) ∧ (0 < β → 0 < μ₂)) ∧
     (∃ μ₃ ∈ Set.Icc ((1 + 5 * β) / 2 - 10 * β ^ 2) ((1 + 5 * β) / 2 + 10 * β ^ 2),
       Module.End.HasEigenvalue
         (fderiv ℝ (szekeresGUPField β) (P7 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃ ∧
       0 < μ₃)) := by
  have hβ10 : |β| ≤ 1 / 10 := le_trans hβ (by norm_num)
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 400 := by nlinarith
  have h1 := hasEigenvalue_fderiv_szekeresGUPField_iff.mpr
    (hasEigenvalue_of_charpoly_left (charpoly_P7 β))
  have h1_neg : -1 / 2 - 3 * β + 7 / 6 * β ^ 2 - 25 / 3 * β ^ 3 < 0 :=
    poly4_neg_eq hβ (-1 / 2) (-3) (7 / 6) (-25 / 3) 0 (by ring) (by norm_num)
  have h1_err : |(-1 / 2 - 3 * β + 7 / 6 * β ^ 2 - 25 / 3 * β ^ 3) - (-1 / 2 - 3 * β)| ≤
      2 * β ^ 2 := by
    rw [show (-1 / 2 - 3 * β + 7 / 6 * β ^ 2 - 25 / 3 * β ^ 3) - (-1 / 2 - 3 * β) =
      (7 / 6 : ℝ) * β ^ 2 + (-25 / 3) * β ^ 3 by ring]
    exact abs_sub_cubic_le_of_tenth hβ10 (by norm_num)
  obtain ⟨μ₂, hμ₂, hev₂⟩ := hasEig_Icc_pm hβ (charpoly_P7 β)
    (4 / 3 * β - 2 * β ^ 2) (4 / 3 * β + 2 * β ^ 2)
    (31 / 18) (20 / 9) (79 / 3) (-1250 / 9) (625 / 6)
    (-5 / 18) (-22 / 9) (-31 / 3) (-500 / 9) (625 / 6)
  obtain ⟨μ₃, hμ₃, hev₃⟩ := hasEig_Icc_mp hβ (charpoly_P7 β)
    ((1 + 5 * β) / 2 - 10 * β ^ 2) ((1 + 5 * β) / 2 + 10 * β ^ 2)
    (-319 / 36) (-217 / 18) (7919 / 36) (-2750 / 9) (625 / 6)
    (41 / 36) (203 / 18) (1319 / 36) (1000 / 9) (625 / 6)
  refine ⟨h1, h1_err, h1_neg, ⟨μ₂, hμ₂, hev₂, ?_, ?_⟩, ⟨μ₃, hμ₃, hev₃, ?_⟩⟩
  · intro hn
    have hle := hμ₂.2
    have hquad : 4 / 3 * β + 2 * β ^ 2 < 0 := by
      rw [show 4 / 3 * β + 2 * β ^ 2 = β * (4 / 3 + 2 * β) by ring]
      exact mul_neg_of_neg_of_pos hn (by linarith)
    linarith
  · intro hp
    have hge := hμ₂.1
    have hquad : 0 < 4 / 3 * β - 2 * β ^ 2 := by
      rw [show 4 / 3 * β - 2 * β ^ 2 = β * (4 / 3 - 2 * β) by ring]
      exact mul_pos hp (by linarith)
    linarith
  · linarith [hμ₃.1]

/-- Refutation of the `P₇` source claim (`main.tex` line 546): for every `|β| ≤ 1 / 20`, `P₇`
possesses both a strictly negative eigenvalue and a strictly positive eigenvalue (hence is a
saddle point, never a source). In the physically accepted regime `β < 0`, two eigenvalues are
strictly negative. -/
theorem P7_not_source_erratum {β : ℝ} (hβ : |β| ≤ 1 / 20) :
    (∃ μ_neg μ_pos : ℝ,
      μ_neg < 0 ∧ 0 < μ_pos ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P7 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ_neg ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P7 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ_pos) ∧
    (β < 0 → ∃ μ₁ μ₂ μ₃ : ℝ, μ₁ < 0 ∧ μ₂ < 0 ∧ 0 < μ₃ ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P7 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₁ ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P7 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂ ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P7 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃) := by
  obtain ⟨h1, _, h1_neg, ⟨μ₂, _, hev₂, h2_neg, _⟩, ⟨μ₃, _, hev₃, h3_pos⟩⟩ :=
    eigenvalues_P7_saddle hβ
  exact ⟨⟨_, μ₃, h1_neg, h3_pos, h1, hev₃⟩, fun hn ↦ ⟨_, μ₂, μ₃, h1_neg, h2_neg hn, h3_pos,
    h1, hev₂, hev₃⟩⟩

private lemma abs_s7Exact_sub_le_of_fiftieth {β : ℝ} (hβ : |β| ≤ 1 / 50) :
    |s7Exact β - (1 / 6 + 5 / 6 * β)| ≤ β ^ 2 := by
  have h10 : |β| ≤ 1 / 10 := le_trans hβ (by norm_num)
  have hnorm := norm_P7Exact_sub_P7 h10
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hnorm
  have h1 := hnorm 1
  simp only [Pi.sub_apply, P7Exact_apply, P7_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Real.norm_eq_abs] at h1
  set s := s7Exact β
  set s0 := 1 / 6 + 5 / 6 * β
  obtain ⟨hβ_lo, hβ_hi⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 2500 := by nlinarith only [hβ_lo, hβ_hi]
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp h1
  have hq := s7Exact_quad h10
  have hfac : (s - s0) * (18 * (1 + β - 4 * β ^ 2) * (s + s0) + 3 * (1 - 2 * β - 3 * β ^ 2)) =
      β ^ 2 * (5 * β + 1) * (10 * β + 1) := by
    dsimp [s, s0]
    linear_combination hq
  have hden : (6 : ℝ) ≤ 18 * (1 + β - 4 * β ^ 2) * (s + s0) + 3 * (1 - 2 * β - 3 * β ^ 2) := by
    have hsum : (1 / 4 : ℝ) ≤ s + s0 := by
      dsimp [s0] at hd_lo ⊢; linarith only [hβ_lo, hsq, hd_lo]
    have hcoeff : (9 / 10 : ℝ) ≤ 1 + β - 4 * β ^ 2 := by linarith only [hβ_lo, hsq]
    nlinarith only [hsum, hcoeff, hβ_hi, hsq]
  have hnum : |β ^ 2 * (5 * β + 1) * (10 * β + 1)| ≤ 2 * β ^ 2 := by
    have hp : |(5 * β + 1) * (10 * β + 1)| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith only [hβ_lo, hβ_hi]
    rw [show β ^ 2 * (5 * β + 1) * (10 * β + 1) = β ^ 2 * ((5 * β + 1) * (10 * β + 1)) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg β), mul_comm]
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg β)
  have hden_pos : 0 < 18 * (1 + β - 4 * β ^ 2) * (s + s0) + 3 * (1 - 2 * β - 3 * β ^ 2) :=
    by linarith only [hden]
  have heq_div : s - s0 = (β ^ 2 * (5 * β + 1) * (10 * β + 1)) /
      (18 * (1 + β - 4 * β ^ 2) * (s + s0) + 3 * (1 - 2 * β - 3 * β ^ 2)) :=
    eq_div_of_mul_eq hden_pos.ne' hfac
  rw [heq_div, abs_div, abs_of_pos hden_pos]
  calc |β ^ 2 * (5 * β + 1) * (10 * β + 1)| /
        (18 * (1 + β - 4 * β ^ 2) * (s + s0) + 3 * (1 - 2 * β - 3 * β ^ 2))
      ≤ (2 * β ^ 2) / 6 := div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ ≤ β ^ 2 := by linarith only [sq_nonneg β]

private lemma eval_charpoly_fin3_iv (M : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (j00l j00h j01l j01h j10l j10h j11l j11h j12l j12h j20l j20h j21l j21h j22l j22h : ℝ)
    (hm02 : M 0 2 = 0)
    (h00 : j00l ≤ M 0 0 ∧ M 0 0 ≤ j00h) (h01 : j01l ≤ M 0 1 ∧ M 0 1 ≤ j01h)
    (h10 : j10l ≤ M 1 0 ∧ M 1 0 ≤ j10h) (h11 : j11l ≤ M 1 1 ∧ M 1 1 ≤ j11h)
    (h12 : j12l ≤ M 1 2 ∧ M 1 2 ≤ j12h) (h20 : j20l ≤ M 2 0 ∧ M 2 0 ≤ j20h)
    (h21 : j21l ≤ M 2 1 ∧ M 2 1 ≤ j21h) (h22 : j22l ≤ M 2 2 ∧ M 2 2 ≤ j22h) :
    let m0 := (μ - j00h, μ - j00l)
    let m1 := (μ - j11h, μ - j11l)
    let m2 := (μ - j22h, μ - j22l)
    let p12 := (min (min (m1.1 * m2.1) (m1.1 * m2.2)) (min (m1.2 * m2.1) (m1.2 * m2.2)),
                max (max (m1.1 * m2.1) (m1.1 * m2.2)) (max (m1.2 * m2.1) (m1.2 * m2.2)))
    let q12 := (min (min (j12l * j21l) (j12l * j21h)) (min (j12h * j21l) (j12h * j21h)),
                max (max (j12l * j21l) (j12l * j21h)) (max (j12h * j21l) (j12h * j21h)))
    let d1 := (p12.1 - q12.2, p12.2 - q12.1)
    let t1 := (min (min (m0.1 * d1.1) (m0.1 * d1.2)) (min (m0.2 * d1.1) (m0.2 * d1.2)),
               max (max (m0.1 * d1.1) (m0.1 * d1.2)) (max (m0.2 * d1.1) (m0.2 * d1.2)))
    let p10 := (min (min (j10l * m2.1) (j10l * m2.2)) (min (j10h * m2.1) (j10h * m2.2)),
                max (max (j10l * m2.1) (j10l * m2.2)) (max (j10h * m2.1) (j10h * m2.2)))
    let q20 := (min (min (j12l * j20l) (j12l * j20h)) (min (j12h * j20l) (j12h * j20h)),
                max (max (j12l * j20l) (j12l * j20h)) (max (j12h * j20l) (j12h * j20h)))
    let d2 := (p10.1 + q20.1, p10.2 + q20.2)
    let t2 := (min (min (j01l * d2.1) (j01l * d2.2)) (min (j01h * d2.1) (j01h * d2.2)),
               max (max (j01l * d2.1) (j01l * d2.2)) (max (j01h * d2.1) (j01h * d2.2)))
    t1.1 - t2.2 ≤ M.charpoly.eval μ ∧ M.charpoly.eval μ ≤ t1.2 - t2.1 := by
  intro m0 m1 m2 p12 q12 d1 t1 p10 q20 d2 t2
  have hm0 : m0.1 ≤ μ - M 0 0 ∧ μ - M 0 0 ≤ m0.2 := ⟨by linarith, by linarith⟩
  have hm1 : m1.1 ≤ μ - M 1 1 ∧ μ - M 1 1 ≤ m1.2 := ⟨by linarith, by linarith⟩
  have hm2 : m2.1 ≤ μ - M 2 2 ∧ μ - M 2 2 ≤ m2.2 := ⟨by linarith, by linarith⟩
  have hp12 := iv_mul_bounds hm1 hm2
  have hq12 := iv_mul_bounds h12 h21
  have hd1 : d1.1 ≤ (μ - M 1 1) * (μ - M 2 2) - M 1 2 * M 2 1 ∧
      (μ - M 1 1) * (μ - M 2 2) - M 1 2 * M 2 1 ≤ d1.2 := by
    change p12.1 - q12.2 ≤ _ ∧ _ ≤ p12.2 - q12.1
    exact ⟨by linarith only [hp12.1, hq12.2], by linarith only [hp12.2, hq12.1]⟩
  have ht1 := iv_mul_bounds hm0 hd1
  have hp10 := iv_mul_bounds h10 hm2
  have hq20 := iv_mul_bounds h12 h20
  have hd2 : d2.1 ≤ M 1 0 * (μ - M 2 2) + M 1 2 * M 2 0 ∧
      M 1 0 * (μ - M 2 2) + M 1 2 * M 2 0 ≤ d2.2 := by
    change p10.1 + q20.1 ≤ _ ∧ _ ≤ p10.2 + q20.2
    exact ⟨by linarith only [hp10.1, hq20.1], by linarith only [hp10.2, hq20.2]⟩
  have ht2 := iv_mul_bounds h01 hd2
  have hid : (μ - M 0 0) * (μ - M 1 1) * (μ - M 2 2) - (μ - M 0 0) * M 1 2 * M 2 1 -
      M 0 1 * M 1 0 * (μ - M 2 2) - M 0 1 * M 1 2 * M 2 0 - 0 * M 1 0 * M 2 1 -
      0 * (μ - M 1 1) * M 2 0 =
      (μ - M 0 0) * ((μ - M 1 1) * (μ - M 2 2) - M 1 2 * M 2 1) -
        M 0 1 * (M 1 0 * (μ - M 2 2) + M 1 2 * M 2 0) := by ring
  rw [eval_charpoly_fin_three, hm02]
  exact ⟨by linarith only [ht1.1, ht2.2, hid], by linarith only [ht1.2, ht2.1, hid]⟩

private def p7F1 (β s : ℝ) : ℝ := 36 * β * s ^ 2 + 5 * β - 36 * s ^ 2 + 1

private def p7F2 (β s : ℝ) : ℝ :=
  216 * β ^ 2 * s ^ 2 + 18 * β ^ 2 * s + 10 * β ^ 2 -
    54 * β * s ^ 2 + 12 * β * s + 7 * β - 54 * s ^ 2 - 6 * s + 1

private def p7G (β s : ℝ) : ℝ :=
  7776 * β ^ 2 * s ^ 4 + 648 * β ^ 2 * s ^ 3 + 792 * β ^ 2 * s ^ 2 +
    18 * β ^ 2 * s + 8 * β ^ 2 - 1944 * β * s ^ 4 + 432 * β * s ^ 3 + 810 * β * s ^ 2 -
    5 * β - 1944 * s ^ 4 - 216 * s ^ 3 + 90 * s ^ 2 + 6 * s - 1

private def p7G0 (β s0 : ℝ) : ℝ :=
  (7776 * β ^ 2 - 1944 * β - 1944) * s0 ^ 4 +
    (648 * β ^ 2 + 432 * β - 216) * s0 ^ 3 + (792 * β ^ 2 + 810 * β + 90) * s0 ^ 2 +
    (18 * β ^ 2 + 6) * s0 + (8 * β ^ 2 - 5 * β - 1)

private lemma p7F1_bd {β s : ℝ} (hβ : |β| ≤ 1 / 200)
    (hds : |s - (1 / 6 + 5 / 6 * β)| ≤ β ^ 2) (hs_abs : |s| ≤ 1 / 5) :
    |p7F1 β s + 4 * β| ≤ 32 * β ^ 2 := by
  let s0 : ℝ := 1 / 6 + 5 / 6 * β
  let dS : ℝ := s - s0
  obtain ⟨hβ_lo, hβ_hi⟩ := abs_le.mp hβ
  have hs0_abs : |s0| ≤ 1 / 5 := by
    dsimp [s0]; rw [abs_le]; exact ⟨by linarith only [hβ_lo], by linarith only [hβ_hi]⟩
  have h1mb : |1 - β| ≤ 11 / 10 := by
    rw [abs_le]; exact ⟨by linarith only [hβ_hi], by linarith only [hβ_lo]⟩
  have hsum : |s + s0| ≤ 2 / 5 := (abs_add_le s s0).trans (by linarith only [hs_abs, hs0_abs])
  have hf1_eq : p7F1 β s + 4 * β =
      -36 * (1 - β) * dS * (s + s0) + (-15 * β ^ 2 + 25 * β ^ 3) := by
    dsimp [p7F1, s0, dS]; ring
  have ht1 : |-36 * (1 - β) * dS * (s + s0)| ≤ 16 * β ^ 2 := by
    rw [show -36 * (1 - β) * dS * (s + s0) = -(((36 : ℝ) * (1 - β) * (s + s0)) * dS) by ring,
      abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 36)]
    have hc : 36 * |1 - β| * |s + s0| ≤ 16 := by
      nlinarith only [h1mb, hsum, abs_nonneg (1 - β), abs_nonneg (s + s0)]
    exact (mul_le_mul hc hds (abs_nonneg dS) (by norm_num)).trans (by linarith only [sq_nonneg β])
  have ht2 : |-15 * β ^ 2 + 25 * β ^ 3| ≤ 16 * β ^ 2 := by
    have hid : -15 * β ^ 2 + 25 * β ^ 3 = β ^ 2 * (-15 + 25 * β) := by ring
    have hb : |-15 + 25 * β| ≤ 16 := by
      rw [abs_le]; constructor <;> linarith only [hβ_lo, hβ_hi]
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg β), mul_comm]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg β)
  rw [hf1_eq]
  exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])

private lemma p7F2_neg {β s : ℝ} (hβ : |β| ≤ 1 / 200)
    (hS : 1 / 6 - 1 / 150 ≤ s ∧ s ≤ 1 / 6 + 1 / 150)
    (hS_sq : 1 / 36 - 1 / 400 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 / 36 + 1 / 400) :
    p7F2 β s < 0 := by
  obtain ⟨hβ_lo, hβ_hi⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 40000 := by nlinarith only [hβ_lo, hβ_hi]
  have hs_abs : |s| ≤ 1 / 5 := by
    rw [abs_le]; exact ⟨by linarith only [hS.1], by linarith only [hS.2]⟩
  obtain ⟨hsl, hsr⟩ := abs_le.mp hs_abs
  have hs2_le : s ^ 2 ≤ 1 / 25 := by nlinarith only [hsl, hsr]
  have hp1 : |216 * β ^ 2 * s ^ 2| ≤ 1 / 100 := by
    rw [abs_le]; constructor <;> nlinarith only [hsq, hs2_le, sq_nonneg β, sq_nonneg s]
  have hp2 : |18 * β ^ 2 * s| ≤ 1 / 100 := by
    rw [abs_le]; constructor <;> nlinarith only [hsq, hsl, hsr, sq_nonneg β]
  have hp3 : |54 * β * s ^ 2| ≤ 1 / 50 := by
    rw [abs_le]; constructor <;> nlinarith only [hβ_lo, hβ_hi, hs2_le, sq_nonneg s]
  have hp4 : |12 * β * s| ≤ 1 / 50 := by
    rw [abs_le]; constructor <;> nlinarith only [hβ_lo, hβ_hi, hsl, hsr]
  obtain ⟨h1a, h1b⟩ := abs_le.mp hp1
  obtain ⟨h2a, h2b⟩ := abs_le.mp hp2
  obtain ⟨h3a, h3b⟩ := abs_le.mp hp3
  obtain ⟨h4a, h4b⟩ := abs_le.mp hp4
  dsimp [p7F2]
  linarith only [h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, hβ_lo, hβ_hi, hsq, hS.1, hS.2,
    hS_sq.1, hS_sq.2]

private lemma p7G_err_bd {β s : ℝ} (hβ : |β| ≤ 1 / 200)
    (hds : |s - (1 / 6 + 5 / 6 * β)| ≤ β ^ 2) (hs_abs : |s| ≤ 1 / 5) :
    |(β - 1) * p7G β s + 3 * β| ≤ 310 * β ^ 2 := by
  let s0 : ℝ := 1 / 6 + 5 / 6 * β
  let dS : ℝ := s - s0
  obtain ⟨hβ_lo, hβ_hi⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 40000 := by nlinarith only [hβ_lo, hβ_hi]
  have hs0_abs : |s0| ≤ 1 / 5 := by
    dsimp [s0]; rw [abs_le]; exact ⟨by linarith only [hβ_lo], by linarith only [hβ_hi]⟩
  have hg0_bd : |(β - 1) * p7G0 β s0 + 3 * β| ≤ 30 * β ^ 2 := by
    have hid : (β - 1) * p7G0 β s0 + 3 * β =
        β ^ 2 * (-53 / 2 + 17 * β - 225 * β ^ 2 - 2200 * β ^ 3 - 2625 / 2 * β ^ 4 +
          3750 * β ^ 5) := by
      dsimp [p7G0, s0]; ring
    have h4 : |17 * β + (-225) * β ^ 2 + (-2200) * β ^ 3 + (-2625 / 2) * β ^ 4| ≤ 1 := by
      refine (poly4_tail_abs_le hβ 17 (-225) (-2200) (-2625 / 2)).trans ?_
      norm_num
    have h5 : |3750 * β ^ 5| ≤ 1 := (abs_mul_pow_le hβ 3750 5).trans (by norm_num)
    have h12 : |(-53 / 2 : ℝ) +
        (17 * β + (-225) * β ^ 2 + (-2200) * β ^ 3 + (-2625 / 2) * β ^ 4)| ≤ 55 / 2 :=
      (abs_add_le _ _).trans (by linarith only [show |(-53 / 2 : ℝ)| = 53 / 2 by norm_num, h4])
    have hcore : |-53 / 2 + 17 * β - 225 * β ^ 2 - 2200 * β ^ 3 - 2625 / 2 * β ^ 4 +
        3750 * β ^ 5| ≤ 30 := by
      have hp : -53 / 2 + 17 * β - 225 * β ^ 2 - 2200 * β ^ 3 - 2625 / 2 * β ^ 4 +
          3750 * β ^ 5 =
          ((-53 / 2 : ℝ) + (17 * β + (-225) * β ^ 2 + (-2200) * β ^ 3 + (-2625 / 2) * β ^ 4)) +
            3750 * β ^ 5 := by ring
      rw [hp]
      exact (abs_add_le _ _).trans (by linarith only [h12, h5])
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg β), mul_comm]
    exact mul_le_mul_of_nonneg_right hcore (sq_nonneg β)
  have hg_sub_bd : |(β - 1) * (p7G β s - p7G0 β s0)| ≤ 280 * β ^ 2 := by
    have hs2_abs : |s ^ 2| ≤ 1 / 25 := by
      calc |s ^ 2| = |s| * |s| := by rw [sq, abs_mul]
        _ ≤ (1 / 5) * (1 / 5) := mul_le_mul hs_abs hs_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 25 := by norm_num
    have hs02_abs : |s0 ^ 2| ≤ 1 / 25 := by
      calc |s0 ^ 2| = |s0| * |s0| := by rw [sq, abs_mul]
        _ ≤ (1 / 5) * (1 / 5) := mul_le_mul hs0_abs hs0_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 25 := by norm_num
    have hs3_abs : |s ^ 3| ≤ 1 / 125 := by
      calc |s ^ 3| = |s ^ 2| * |s| := by rw [show s ^ 3 = s ^ 2 * s by ring, abs_mul]
        _ ≤ (1 / 25) * (1 / 5) := mul_le_mul hs2_abs hs_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 125 := by norm_num
    have hs03_abs : |s0 ^ 3| ≤ 1 / 125 := by
      calc |s0 ^ 3| = |s0 ^ 2| * |s0| := by rw [show s0 ^ 3 = s0 ^ 2 * s0 by ring, abs_mul]
        _ ≤ (1 / 25) * (1 / 5) := mul_le_mul hs02_abs hs0_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 125 := by norm_num
    have hs2s0 : |s ^ 2 * s0| ≤ 1 / 125 := by
      calc |s ^ 2 * s0| = |s ^ 2| * |s0| := abs_mul _ _
        _ ≤ (1 / 25) * (1 / 5) := mul_le_mul hs2_abs hs0_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 125 := by norm_num
    have hss02 : |s * s0 ^ 2| ≤ 1 / 125 := by
      calc |s * s0 ^ 2| = |s| * |s0 ^ 2| := abs_mul _ _
        _ ≤ (1 / 5) * (1 / 25) := mul_le_mul hs_abs hs02_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 125 := by norm_num
    have hP3 : |s ^ 3 + s ^ 2 * s0 + s * s0 ^ 2 + s0 ^ 3| ≤ 4 / 125 := by
      exact (abs_add_le _ _).trans (by
        linarith only [abs_add_le (s ^ 3 + s ^ 2 * s0) (s * s0 ^ 2),
          abs_add_le (s ^ 3) (s ^ 2 * s0), hs3_abs, hs2s0, hss02, hs03_abs])
    have hss0 : |s * s0| ≤ 1 / 25 := by
      calc |s * s0| = |s| * |s0| := abs_mul _ _
        _ ≤ (1 / 5) * (1 / 5) := mul_le_mul hs_abs hs0_abs (abs_nonneg _) (by norm_num)
        _ = 1 / 25 := by norm_num
    have hP2 : |s ^ 2 + s * s0 + s0 ^ 2| ≤ 3 / 25 :=
      (abs_add_le _ _).trans (by
        linarith only [abs_add_le (s ^ 2) (s * s0), hs2_abs, hss0, hs02_abs])
    have hP1 : |s + s0| ≤ 2 / 5 := (abs_add_le s s0).trans (by linarith only [hs_abs, hs0_abs])
    have hA4 : |7776 * β ^ 2 - 1944 * β - 1944| ≤ 2000 := by
      rw [abs_le]; constructor <;> nlinarith only [hβ_lo, hβ_hi, hsq, sq_nonneg β]
    have hA3 : |648 * β ^ 2 + 432 * β - 216| ≤ 225 := by
      rw [abs_le]; constructor <;> nlinarith only [hβ_lo, hβ_hi, hsq, sq_nonneg β]
    have hA2 : |792 * β ^ 2 + 810 * β + 90| ≤ 100 := by
      rw [abs_le]; constructor <;> nlinarith only [hβ_lo, hβ_hi, hsq, sq_nonneg β]
    have hA1 : |18 * β ^ 2 + 6| ≤ 7 := by
      rw [abs_le]; constructor <;> nlinarith only [hsq, sq_nonneg β]
    let L : ℝ :=
      (7776 * β ^ 2 - 1944 * β - 1944) * (s ^ 3 + s ^ 2 * s0 + s * s0 ^ 2 + s0 ^ 3) +
      (648 * β ^ 2 + 432 * β - 216) * (s ^ 2 + s * s0 + s0 ^ 2) +
      (792 * β ^ 2 + 810 * β + 90) * (s + s0) + (18 * β ^ 2 + 6)
    have hdiff_g : p7G β s - p7G0 β s0 = dS * L := by
      dsimp [p7G, p7G0, L, dS]; ring
    have hL : |L| ≤ 140 := by
      have m4 := mul_le_mul hA4 hP3 (abs_nonneg _) (by positivity)
      have m3 := mul_le_mul hA3 hP2 (abs_nonneg _) (by positivity)
      have m2 := mul_le_mul hA2 hP1 (abs_nonneg _) (by positivity)
      rw [← abs_mul] at m4 m3 m2
      dsimp [L]
      exact (abs_add_le _ _).trans (by
        linarith only [m4, m3, m2, hA1, abs_add_le
          ((7776 * β ^ 2 - 1944 * β - 1944) * (s ^ 3 + s ^ 2 * s0 + s * s0 ^ 2 + s0 ^ 3) +
            (648 * β ^ 2 + 432 * β - 216) * (s ^ 2 + s * s0 + s0 ^ 2))
          ((792 * β ^ 2 + 810 * β + 90) * (s + s0)),
          abs_add_le
            ((7776 * β ^ 2 - 1944 * β - 1944) * (s ^ 3 + s ^ 2 * s0 + s * s0 ^ 2 + s0 ^ 3))
            ((648 * β ^ 2 + 432 * β - 216) * (s ^ 2 + s * s0 + s0 ^ 2))])
    have hb1 : |β - 1| ≤ 2 := by
      rw [abs_le]; exact ⟨by linarith only [hβ_lo], by linarith only [hβ_hi]⟩
    rw [hdiff_g, show (β - 1) * (dS * L) = ((β - 1) * L) * dS by ring, abs_mul, abs_mul]
    have hfac : |β - 1| * |L| ≤ 280 := by
      calc |β - 1| * |L| ≤ 2 * 140 := mul_le_mul hb1 hL (abs_nonneg _) (by norm_num)
        _ = 280 := by norm_num
    exact (mul_le_mul hfac hds (abs_nonneg dS) (by norm_num)).trans (by linarith only [sq_nonneg β])
  rw [show (β - 1) * p7G β s + 3 * β =
      ((β - 1) * p7G0 β s0 + 3 * β) + (β - 1) * (p7G β s - p7G0 β s0) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hg0_bd, hg_sub_bd])

/-- Exact hyperbolic saddle classification at `P₇Exact` for `β ≠ 0`, `|β| ≤ 1 / 200`, locating
every eigenvalue in open intervals so hyperbolicity (`μ₂ ≠ 0`) holds strictly. -/
theorem eigenvalues_P7Exact_saddle {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 200) :
    (∃ μ₁ ∈ Set.Ioo (-1 : ℝ) (-1 / 4),
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P7Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₁) ∧
    (∃ μ₃ ∈ Set.Ioo (1 / 4 : ℝ) 1,
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P7Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃) ∧
    (β < 0 → ∃ μ₂ ∈ Set.Ioo (2 * β) 0,
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P7Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂) ∧
    (0 < β → ∃ μ₂ ∈ Set.Ioo 0 (2 * β),
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P7Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂) := by
  have h50 : |β| ≤ 1 / 50 := le_trans hβ (by norm_num)
  have h10 : |β| ≤ 1 / 10 := le_trans hβ (by norm_num)
  have hnorm := norm_P7Exact_sub_P7 h10
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hnorm
  have hd0 := hnorm 0
  have hd1 := hnorm 1
  have hd2 := hnorm 2
  simp only [Pi.sub_apply, P7Exact_apply, P7_apply, Real.norm_eq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hd0 hd1 hd2
  obtain ⟨hβ_lo, hβ_hi⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 40000 := by nlinarith only [hβ_lo, hβ_hi]
  have h1β : 1 + β ≠ 0 := by linarith only [hβ_lo]
  have h2β : 1 + 2 * β ≠ 0 := by linarith only [hβ_lo]
  have hds := abs_s7Exact_sub_le_of_fiftieth h50
  set s := s7Exact β
  set dS := s - (1 / 6 + 5 / 6 * β)
  set J := szekeresGUPJacobian β (P7Exact β)
  obtain ⟨hd0_lo, hd0_hi⟩ := abs_le.mp hd0
  obtain ⟨hd2_lo, hd2_hi⟩ := abs_le.mp hd2
  have hom : |P7Exact β 0| ≤ 21 / 1000 := by
    simp only [P7Exact_apply, Matrix.cons_val_zero]
    change |nonVacuumOmOfS β s| ≤ 21 / 1000
    rw [abs_le]; constructor <;> linarith only [hβ_lo, hβ_hi, hsq, hd0_lo, hd0_hi]
  have hS : 1 / 6 - 1 / 150 ≤ P7Exact β 1 ∧ P7Exact β 1 ≤ 1 / 6 + 1 / 150 := by
    simp only [P7Exact_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    change 1 / 6 - 1 / 150 ≤ s ∧ s ≤ 1 / 6 + 1 / 150
    obtain ⟨hds_lo, hds_hi⟩ := abs_le.mp hds
    have hs_eq : s = 1 / 6 + 5 / 6 * β + dS := by dsimp [dS]; ring
    rw [hs_eq]
    constructor <;> linarith only [hβ_lo, hβ_hi, hsq, hds_lo, hds_hi]
  have hA : |P7Exact β 2| ≤ 1 / 400 := by
    simp only [P7Exact_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    change |nonVacuumAOfS β s| ≤ 1 / 400
    rw [abs_le]; constructor <;> linarith only [hβ_lo, hβ_hi, hsq, hd2_lo, hd2_hi]
  obtain ⟨hom_lo, hom_hi⟩ := abs_le.mp hom
  obtain ⟨hA_lo, hA_hi⟩ := abs_le.mp hA
  have hS_sq : 1 / 36 - 1 / 400 ≤ P7Exact β 1 ^ 2 ∧ P7Exact β 1 ^ 2 ≤ 1 / 36 + 1 / 400 := by
    constructor <;> nlinarith only [hS.1, hS.2]
  have h00 : -1 / 10 ≤ J 0 0 ∧ J 0 0 ≤ 1 / 10 := by
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> nlinarith only [hβ_lo, hβ_hi, hom_lo, hom_hi, hS_sq.1, hS_sq.2]
  have h01 : -1 / 10 ≤ J 0 1 ∧ J 0 1 ≤ 1 / 10 := by
    have hprod : |P7Exact β 0 * P7Exact β 1| ≤ 4 / 1000 := by
      have h1a : |P7Exact β 1| ≤ 18 / 100 := by
        rw [abs_le]; exact ⟨by linarith only [hS.1], by linarith only [hS.2]⟩
      rw [abs_mul]
      calc |P7Exact β 0| * |P7Exact β 1|
          ≤ (21 / 1000) * (18 / 100) :=
            mul_le_mul hom h1a (abs_nonneg _) (by positivity)
        _ ≤ 4 / 1000 := by norm_num
    have h24 : |24 * (1 - β) * (P7Exact β 0 * P7Exact β 1)| ≤ 1 / 10 := by
      have hmul : 24 * (1 - β) * (P7Exact β 0 * P7Exact β 1) =
          (24 * (1 - β)) * (P7Exact β 0 * P7Exact β 1) := by ring
      rw [hmul, abs_mul]
      have h24b : |24 * (1 - β)| ≤ 25 := by
        have h1b : |1 - β| ≤ 25 / 24 := by
          rw [abs_le]; exact ⟨by linarith only [hβ_hi], by linarith only [hβ_lo]⟩
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith only [h1b]
      calc |24 * (1 - β)| * |P7Exact β 0 * P7Exact β 1|
          ≤ 25 * (4 / 1000) := mul_le_mul h24b hprod (abs_nonneg _) (by positivity)
        _ = 1 / 10 := by norm_num
    have hj : J 0 1 = 24 * (1 - β) * (P7Exact β 0 * P7Exact β 1) := by
      simp only [J, szekeresGUPJacobian_apply]; ring
    obtain ⟨h24l, h24r⟩ := abs_le.mp h24
    rw [hj]
    exact ⟨by linarith only [h24l], by linarith only [h24r]⟩
  have h10j : 1 / 50 ≤ J 1 0 ∧ J 1 0 ≤ 1 / 30 := by
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> nlinarith only [hβ_lo, hβ_hi, hS.1, hS.2]
  have h11 : 4 / 10 ≤ J 1 1 ∧ J 1 1 ≤ 6 / 10 := by
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> nlinarith only [hβ_lo, hβ_hi, hom_lo, hom_hi, hS.1, hS.2, hS_sq.1, hS_sq.2]
  have h12 : -101 / 100 ≤ J 1 2 ∧ J 1 2 ≤ -99 / 100 := by
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> linarith only [hβ_lo, hβ_hi]
  have h20 : -1 / 25 ≤ J 2 0 ∧ J 2 0 ≤ -1 / 50 := by
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> nlinarith only [hβ_lo, hβ_hi, hS.1, hS.2, hA_lo, hA_hi]
  have h21 : -1 / 50 ≤ J 2 1 ∧ J 2 1 ≤ 1 / 50 := by
    simp only [J, szekeresGUPJacobian_apply]
    have hp1 : |P7Exact β 2 * (72 * P7Exact β 1 - 9)| ≤ 1 / 100 := by
      rw [abs_le]; constructor <;> nlinarith only [hA_lo, hA_hi, hS.1, hS.2]
    have hp2 : |P7Exact β 2 * (9 + 72 * P7Exact β 1)| ≤ 1 / 10 := by
      rw [abs_le]; constructor <;> nlinarith only [hA_lo, hA_hi, hS.1, hS.2]
    obtain ⟨hp1l, hp1r⟩ := abs_le.mp hp1
    obtain ⟨hp2l, hp2r⟩ := abs_le.mp hp2
    constructor <;> nlinarith only [hp1l, hp1r, hp2l, hp2r, hom_lo, hom_hi, hβ_lo, hβ_hi]
  have h22 : -3 / 5 ≤ J 2 2 ∧ J 2 2 ≤ -2 / 5 := by
    simp only [J, szekeresGUPJacobian_apply]
    have hx1 : 9 * P7Exact β 1 * (4 * P7Exact β 1 - 1) =
        36 * P7Exact β 1 ^ 2 - 9 * P7Exact β 1 := by ring
    have hx2 : 9 * P7Exact β 1 * (1 + 4 * P7Exact β 1) =
        36 * P7Exact β 1 ^ 2 + 9 * P7Exact β 1 := by ring
    rw [hx1, hx2]
    constructor <;> nlinarith only [hS_sq.1, hS_sq.2, hS.1, hS.2, hom_lo, hom_hi, hβ_lo, hβ_hi]
  have hm02 : J 0 2 = 0 := by simp [J, szekeresGUPJacobian_apply]
  have hcp_neg1 : J.charpoly.eval (-1) < 0 := by
    have hiv := eval_charpoly_fin3_iv J (-1) (-1 / 10) (1 / 10) (-1 / 10) (1 / 10)
      (1 / 50) (1 / 30) (4 / 10) (6 / 10) (-101 / 100) (-99 / 100)
      (-1 / 25) (-1 / 50) (-1 / 50) (1 / 50) (-3 / 5) (-2 / 5)
      hm02 h00 h01 h10j h11 h12 h20 h21 h22
    norm_num at hiv; linarith only [hiv.2]
  have hcp_negQ : 0 < J.charpoly.eval (-1 / 4) := by
    have hiv := eval_charpoly_fin3_iv J (-1 / 4) (-1 / 10) (1 / 10) (-1 / 10) (1 / 10)
      (1 / 50) (1 / 30) (4 / 10) (6 / 10) (-101 / 100) (-99 / 100)
      (-1 / 25) (-1 / 50) (-1 / 50) (1 / 50) (-3 / 5) (-2 / 5)
      hm02 h00 h01 h10j h11 h12 h20 h21 h22
    norm_num at hiv; linarith only [hiv.1]
  have hcp_posQ : J.charpoly.eval (1 / 4) < 0 := by
    have hiv := eval_charpoly_fin3_iv J (1 / 4) (-1 / 10) (1 / 10) (-1 / 10) (1 / 10)
      (1 / 50) (1 / 30) (4 / 10) (6 / 10) (-101 / 100) (-99 / 100)
      (-1 / 25) (-1 / 50) (-1 / 50) (1 / 50) (-3 / 5) (-2 / 5)
      hm02 h00 h01 h10j h11 h12 h20 h21 h22
    norm_num at hiv; linarith only [hiv.2]
  have hcp_one : 0 < J.charpoly.eval 1 := by
    have hiv := eval_charpoly_fin3_iv J 1 (-1 / 10) (1 / 10) (-1 / 10) (1 / 10)
      (1 / 50) (1 / 30) (4 / 10) (6 / 10) (-101 / 100) (-99 / 100)
      (-1 / 25) (-1 / 50) (-1 / 50) (1 / 50) (-3 / 5) (-2 / 5)
      hm02 h00 h01 h10j h11 h12 h20 h21 h22
    norm_num at hiv; linarith only [hiv.1]
  have hom_eq : P7Exact β 0 = ((1 + 5 * β) - 36 * (1 - β) * s ^ 2) / (1 + β) := by
    simp [P7Exact_apply, nonVacuumOmOfS_apply, s]
  have hs_eq : P7Exact β 1 = s := by simp [P7Exact_apply, s]
  have hA_eq : P7Exact β 2 = s * (3 * β + 6 * s - 1) / (6 * (1 + 2 * β)) := by
    simp only [P7Exact_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      nonVacuumAOfS_apply, nonVacuumOmOfS_apply, s]
    field_simp [h1β, h2β]
    ring
  have hcp0_eq : 18 * J.charpoly.eval 0 = p7F1 β s * p7F2 β s := by
    simp only [J, eval_charpoly_fin_three, szekeresGUPJacobian_apply, p7F1, p7F2]
    rw [hom_eq, hs_eq, hA_eq]
    field_simp [h1β, h2β]
    ring
  have hcp2B_eq : 18 * J.charpoly.eval (2 * β) = (β - 1) * p7G β s := by
    simp only [J, eval_charpoly_fin_three, szekeresGUPJacobian_apply, p7G]
    rw [hom_eq, hs_eq, hA_eq]
    field_simp [h1β, h2β]
    ring
  have hs_abs : |s| ≤ 1 / 5 := by rw [abs_le]; exact ⟨by linarith [hS.1], by linarith [hS.2]⟩
  have hS' : 1 / 6 - 1 / 150 ≤ s ∧ s ≤ 1 / 6 + 1 / 150 := by simpa [hs_eq] using hS
  have hS_sq' : 1 / 36 - 1 / 400 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 / 36 + 1 / 400 := by
    simpa [hs_eq] using hS_sq
  have hf1_bd := p7F1_bd hβ hds hs_abs
  have hf2_neg := p7F2_neg hβ hS' hS_sq'
  have h2B_err : |18 * J.charpoly.eval (2 * β) + 3 * β| ≤ 310 * β ^ 2 := by
    rw [hcp2B_eq]; exact p7G_err_bd hβ hds hs_abs
  have hRootIoo : ∀ l u : ℝ, ∀ μ ∈ Set.Icc l u,
      J.charpoly.eval l ≠ 0 → J.charpoly.eval u ≠ 0 →
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P7Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ →
      μ ∈ Set.Ioo l u := by
    intro l u μ hμ hl hu hev
    rw [hasEigenvalue_fderiv_szekeresGUPField_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
      Matrix.charpoly_toLin', Polynomial.IsRoot.def] at hev
    refine ⟨lt_of_le_of_ne hμ.1 fun h ↦ hl ?_, lt_of_le_of_ne hμ.2 fun h ↦ hu ?_⟩
    · rw [h]; exact hev
    · rw [← h]; exact hev
  refine ⟨?_, ?_, fun hn ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨μ₁, hμ₁, hev₁⟩ := hasEigenvalue_fderiv_Icc (-1) (-1 / 4) (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg hcp_neg1.le hcp_negQ.le)
    exact ⟨μ₁, hRootIoo _ _ μ₁ hμ₁ hcp_neg1.ne hcp_negQ.ne' hev₁, hev₁⟩
  · obtain ⟨μ₃, hμ₃, hev₃⟩ := hasEigenvalue_fderiv_Icc (1 / 4) 1 (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg hcp_posQ.le hcp_one.le)
    exact ⟨μ₃, hRootIoo _ _ μ₃ hμ₃ hcp_posQ.ne hcp_one.ne' hev₃, hev₃⟩
  · have hf1_pos : 0 < p7F1 β s := by
      have h1 := (abs_le.mp hf1_bd).1
      have hpos : 0 < -4 * β - 32 * β ^ 2 := by
        rw [show -4 * β - 32 * β ^ 2 = (-β) * (4 + 32 * β) by ring]
        exact mul_pos (neg_pos.mpr hn) (by linarith only [hβ_lo])
      linarith only [h1, hpos]
    have hz0 : J.charpoly.eval 0 < 0 := by
      have hmul : 18 * J.charpoly.eval 0 < 0 := by
        rw [hcp0_eq]; exact mul_neg_of_pos_of_neg hf1_pos hf2_neg
      linarith only [hmul]
    have hz2B : 0 < J.charpoly.eval (2 * β) := by
      have h1 := (abs_le.mp h2B_err).1
      have hpos : 0 < -3 * β - 310 * β ^ 2 := by
        rw [show -3 * β - 310 * β ^ 2 = (-β) * (3 + 310 * β) by ring]
        exact mul_pos (neg_pos.mpr hn) (by linarith only [hβ_lo])
      linarith only [h1, hpos]
    obtain ⟨μ₂, hμ₂, hev₂⟩ := hasEigenvalue_fderiv_Icc (2 * β) 0 (by linarith only [hn])
      (mul_nonpos_of_nonneg_of_nonpos hz2B.le hz0.le)
    exact ⟨μ₂, hRootIoo _ _ μ₂ hμ₂ hz2B.ne' hz0.ne hev₂, hev₂⟩
  · have hf1_neg : p7F1 β s < 0 := by
      have h2 := (abs_le.mp hf1_bd).2
      have hneg : -4 * β + 32 * β ^ 2 < 0 := by
        rw [show -4 * β + 32 * β ^ 2 = β * (-4 + 32 * β) by ring]
        exact mul_neg_of_pos_of_neg hp (by linarith only [hβ_hi])
      linarith only [h2, hneg]
    have hz0 : 0 < J.charpoly.eval 0 := by
      have hmul : 0 < 18 * J.charpoly.eval 0 := by
        rw [hcp0_eq]; exact mul_pos_of_neg_of_neg hf1_neg hf2_neg
      linarith only [hmul]
    have hz2B : J.charpoly.eval (2 * β) < 0 := by
      have h2 := (abs_le.mp h2B_err).2
      have hneg : -3 * β + 310 * β ^ 2 < 0 := by
        rw [show -3 * β + 310 * β ^ 2 = β * (-3 + 310 * β) by ring]
        exact mul_neg_of_pos_of_neg hp (by linarith only [hβ_hi])
      linarith only [h2, hneg]
    obtain ⟨μ₂, hμ₂, hev₂⟩ := hasEigenvalue_fderiv_Icc 0 (2 * β) (by linarith only [hp])
      (mul_nonpos_of_nonneg_of_nonpos hz0.le hz2B.le)
    exact ⟨μ₂, hRootIoo _ _ μ₂ hμ₂ hz0.ne' hz2B.ne hev₂, hev₂⟩

/-! ### Stationary point `P₈ = (-3 + 4β, -(1+β)/3, 1/6 - 2β/9)` and `P₈Exact` -/

/-- Quadratic factor of the characteristic polynomial of `szekeresGUPJacobian β (P8 β)`. -/
def quadFactorP8 (β : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 +
    Polynomial.C (1 / 2 - 3 / 2 * β + 10 / 3 * β ^ 3) * Polynomial.X +
    Polynomial.C (-1 / 2 - β + 67 / 18 * β ^ 2 + 2 / 3 * β ^ 3 - 16 / 3 * β ^ 4 +
      8 / 9 * β ^ 5 + 8 / 3 * β ^ 6)

@[simp]
theorem eval_quadFactorP8 (β μ : ℝ) :
    (quadFactorP8 β).eval μ = μ ^ 2 +
      (1 / 2 - 3 / 2 * β + 10 / 3 * β ^ 3) * μ +
      (-1 / 2 - β + 67 / 18 * β ^ 2 + 2 / 3 * β ^ 3 - 16 / 3 * β ^ 4 +
        8 / 9 * β ^ 5 + 8 / 3 * β ^ 6) := by
  unfold quadFactorP8; simp

/-- Exact characteristic polynomial factorization at `P₈`. -/
theorem charpoly_P8 (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobian β (P8 β)) =
      (Polynomial.X - Polynomial.C (1 + 2 * β + β ^ 2 - 4 / 3 * β ^ 3)) *
        quadFactorP8 β := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Characteristic polynomial factorization of the `O(β²)`-truncated linearized Jacobian at
`P₈`. -/
theorem charpoly_P8_lin (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobianLin β ![-3, -1 / 3, 1 / 6] ![4, -1 / 3, -2 / 9]) =
      (Polynomial.X - Polynomial.C (1 + 2 * β)) *
        (Polynomial.X - Polynomial.C (-1 + β / 3)) *
        (Polynomial.X - Polynomial.C (1 / 2 + 7 / 6 * β)) := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Hyperbolic saddle classification at `P₈` for `|β| ≤ 1 / 20`: the Jacobian has exact positive
eigenvalue `μ₁ = 1 + 2β + β^2 - 4/3 β^3 > 0`, a strictly negative eigenvalue `μ₂` within `3 β^2`
of `-1 + β/3`, and a strictly positive eigenvalue `μ₃` within `3 β^2` of `1/2 + 7/6 β`. -/
theorem eigenvalues_P8_saddle {β : ℝ} (hβ : |β| ≤ 1 / 20) :
    (let μ₁ := 1 + 2 * β + β ^ 2 - 4 / 3 * β ^ 3
     Module.End.HasEigenvalue
       (fderiv ℝ (szekeresGUPField β) (P8 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₁ ∧
     |μ₁ - (1 + 2 * β)| ≤ 2 * β ^ 2 ∧ 0 < μ₁ ∧
     (∃ μ₂ ∈ Set.Icc (-1 + β / 3 - 3 * β ^ 2) (-1 + β / 3 + 3 * β ^ 2),
       Module.End.HasEigenvalue
         (fderiv ℝ (szekeresGUPField β) (P8 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂ ∧
       μ₂ < 0) ∧
     (∃ μ₃ ∈ Set.Icc (1 / 2 + 7 / 6 * β - 3 * β ^ 2) (1 / 2 + 7 / 6 * β + 3 * β ^ 2),
       Module.End.HasEigenvalue
         (fderiv ℝ (szekeresGUPField β) (P8 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃ ∧
       0 < μ₃)) := by
  have hβ10 : |β| ≤ 1 / 10 := le_trans hβ (by norm_num)
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 400 := by nlinarith
  have h1 := hasEigenvalue_fderiv_szekeresGUPField_iff.mpr
    (hasEigenvalue_of_charpoly_left (charpoly_P8 β))
  have h1_pos : 0 < 1 + 2 * β + β ^ 2 - 4 / 3 * β ^ 3 :=
    poly4_pos_eq hβ 1 2 1 (-4 / 3) 0 (by ring) (by norm_num)
  have h1_err : |(1 + 2 * β + β ^ 2 - 4 / 3 * β ^ 3) - (1 + 2 * β)| ≤ 2 * β ^ 2 := by
    rw [show (1 + 2 * β + β ^ 2 - 4 / 3 * β ^ 3) - (1 + 2 * β) =
      (1 : ℝ) * β ^ 2 + (-4 / 3) * β ^ 3 by ring]
    exact abs_sub_cubic_le_of_tenth hβ10 (by norm_num)
  obtain ⟨μ₂, hμ₂, hev₂⟩ := hasEig_Icc_pm hβ (charpoly_P8 β)
    (-1 + β / 3 - 3 * β ^ 2) (-1 + β / 3 + 3 * β ^ 2)
    (47 / 6) (-1 / 6) (43 / 9) (-82 / 9) (8 / 3)
    (-7 / 6) (-31 / 6) (43 / 9) (98 / 9) (8 / 3)
  obtain ⟨μ₃, hμ₃, hev₃⟩ := hasEig_Icc_mp hβ (charpoly_P8 β)
    (1 / 2 + 7 / 6 * β - 3 * β ^ 2) (1 / 2 + 7 / 6 * β + 3 * β ^ 2)
    (-7 / 6) (-1 / 6) (68 / 9) (-82 / 9) (8 / 3)
    (47 / 6) (29 / 6) (68 / 9) (98 / 9) (8 / 3)
  exact ⟨h1, h1_err, h1_pos, ⟨μ₂, hμ₂, hev₂, by linarith [hμ₂.2]⟩,
    ⟨μ₃, hμ₃, hev₃, by linarith [hμ₃.1]⟩⟩

/-- Refutation of the `P₈` source claim (`main.tex` line 552): for every `|β| ≤ 1 / 20`, `P₈`
always has a strictly negative eigenvalue `μ₂ < 0` alongside two positive eigenvalues (so `P₈`
is an unstable saddle point, not a source). -/
theorem P8_not_source_erratum {β : ℝ} (hβ : |β| ≤ 1 / 20) :
    ∃ μ_neg μ_pos1 μ_pos2 : ℝ,
      μ_neg < 0 ∧ 0 < μ_pos1 ∧ 0 < μ_pos2 ∧ μ_pos1 ≠ μ_pos2 ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P8 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ_neg ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P8 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ_pos1 ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P8 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ_pos2 := by
  obtain ⟨h1, h1_err, h1_pos, ⟨μ₂, _, hev₂, h2_neg⟩, ⟨μ₃, hμ₃, hev₃, h3_pos⟩⟩ :=
    eigenvalues_P8_saddle hβ
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 400 := by nlinarith
  have h1_sep := abs_le.mp h1_err
  have hne : μ₃ ≠ 1 + 2 * β + β ^ 2 - 4 / 3 * β ^ 3 := by
    intro heq
    have hlo : 1 + 2 * β + β ^ 2 - 4 / 3 * β ^ 3 ≥ 1 + 2 * β - 2 * β ^ 2 := by linarith [h1_sep.1]
    have hhi : μ₃ ≤ 1 / 2 + 7 / 6 * β + 3 * β ^ 2 := hμ₃.2
    linarith
  exact ⟨μ₂, μ₃, _, h2_neg, h3_pos, h1_pos, hne, hev₂, hev₃, h1⟩

/-- Exact hyperbolic saddle classification at `P₈Exact` for `|β| ≤ 1 / 1000`: the Jacobian has
one strictly negative eigenvalue in `(-2, 0)` and two distinct strictly positive eigenvalues in
`(0, 3/4)` and `(3/4, 2)`. -/
theorem eigenvalues_P8Exact_saddle {β : ℝ} (hβ : |β| ≤ 1 / 1000) :
    (∃ μ_neg ∈ Set.Ioo (-2 : ℝ) 0,
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P8Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ_neg) ∧
    (∃ μ_pos1 ∈ Set.Ioo (0 : ℝ) (3 / 4),
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P8Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ_pos1) ∧
    (∃ μ_pos2 ∈ Set.Ioo (3 / 4 : ℝ) 2,
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P8Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ_pos2) := by
  have h10 : |β| ≤ 1 / 10 := le_trans hβ (by norm_num)
  have hnorm := norm_P8Exact_sub_P8 h10
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hnorm
  have hd0 := hnorm 0
  have hd1 := hnorm 1
  have hd2 := hnorm 2
  simp only [Pi.sub_apply, P8Exact_apply, P8_apply, Real.norm_eq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hd0 hd1 hd2
  obtain ⟨hβ_lo, hβ_hi⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 1000000 := by nlinarith only [hβ_lo, hβ_hi]
  obtain ⟨hd0_lo, hd0_hi⟩ := abs_le.mp hd0
  obtain ⟨hd1_lo, hd1_hi⟩ := abs_le.mp hd1
  obtain ⟨hd2_lo, hd2_hi⟩ := abs_le.mp hd2
  set J := szekeresGUPJacobian β (P8Exact β)
  have hom : -3 - 42 / 10000 ≤ P8Exact β 0 ∧ P8Exact β 0 ≤ -3 + 42 / 10000 := by
    simp only [P8Exact_apply, Matrix.cons_val_zero]
    constructor <;> linarith only [hβ_lo, hβ_hi, hsq, hd0_lo, hd0_hi]
  have hS : -1 / 3 - 52 / 100000 ≤ P8Exact β 1 ∧ P8Exact β 1 ≤ -1 / 3 + 52 / 100000 := by
    simp only [P8Exact_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor <;> linarith only [hβ_lo, hβ_hi, hsq, hd1_lo, hd1_hi]
  have hA : 1 / 6 - 40 / 100000 ≤ P8Exact β 2 ∧ P8Exact β 2 ≤ 1 / 6 + 40 / 100000 := by
    simp only [P8Exact_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    constructor <;> linarith only [hβ_lo, hβ_hi, hsq, hd2_lo, hd2_hi]
  have hS_sq : 1 / 9 - 4 / 10000 ≤ P8Exact β 1 ^ 2 ∧ P8Exact β 1 ^ 2 ≤ 1 / 9 + 4 / 10000 := by
    constructor <;> nlinarith only [hS.1, hS.2]
  have h00 : -1014 / 1000 ≤ J 0 0 ∧ J 0 0 ≤ -986 / 1000 := by
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> nlinarith only [hβ_lo, hβ_hi, hom.1, hom.2, hS_sq.1, hS_sq.2]
  have h01 : 239 / 10 ≤ J 0 1 ∧ J 0 1 ≤ 241 / 10 := by
    have hom3 : -42 / 10000 ≤ P8Exact β 0 + 3 ∧ P8Exact β 0 + 3 ≤ 42 / 10000 :=
      ⟨by linarith only [hom.1], by linarith only [hom.2]⟩
    have hS3 : -52 / 100000 ≤ P8Exact β 1 + 1 / 3 ∧ P8Exact β 1 + 1 / 3 ≤ 52 / 100000 :=
      ⟨by linarith only [hS.1], by linarith only [hS.2]⟩
    have hprod : 1 - 31 / 10000 ≤ P8Exact β 0 * P8Exact β 1 ∧
        P8Exact β 0 * P8Exact β 1 ≤ 1 + 31 / 10000 := by
      have hid : P8Exact β 0 * P8Exact β 1 =
          1 + (P8Exact β 0 + 3) * P8Exact β 1 - 3 * (P8Exact β 1 + 1 / 3) := by ring
      rw [hid]
      constructor <;> nlinarith only [hom3.1, hom3.2, hS.1, hS.2, hS3.1, hS3.2]
    have hj : J 0 1 = 24 * (1 - β) * (P8Exact β 0 * P8Exact β 1) := by
      simp only [J, szekeresGUPJacobian_apply]; ring
    rw [hj]
    have h24 : 24 - 24 / 1000 ≤ 24 * (1 - β) ∧ 24 * (1 - β) ≤ 24 + 24 / 1000 :=
      ⟨by linarith only [hβ_hi], by linarith only [hβ_lo]⟩
    constructor <;> nlinarith only [hprod.1, hprod.2, h24.1, h24.2]
  have h10j : -56 / 1000 ≤ J 1 0 ∧ J 1 0 ≤ -55 / 1000 := by
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> nlinarith only [hβ_lo, hβ_hi, hS.1, hS.2]
  have h11 : 491 / 1000 ≤ J 1 1 ∧ J 1 1 ≤ 509 / 1000 := by
    have hS3 : -52 / 100000 ≤ P8Exact β 1 + 1 / 3 ∧ P8Exact β 1 + 1 / 3 ≤ 52 / 100000 :=
      ⟨by linarith only [hS.1], by linarith only [hS.2]⟩
    have hid : 12 * P8Exact β 1 + 108 * P8Exact β 1 ^ 2 =
        8 + (P8Exact β 1 + 1 / 3) * (-60 + 108 * (P8Exact β 1 + 1 / 3)) := by ring
    have hquad : 8 - 32 / 1000 ≤ 12 * P8Exact β 1 + 108 * P8Exact β 1 ^ 2 ∧
        12 * P8Exact β 1 + 108 * P8Exact β 1 ^ 2 ≤ 8 + 32 / 1000 := by
      rw [hid]
      constructor <;> nlinarith only [hS3.1, hS3.2]
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> nlinarith only [hβ_lo, hβ_hi, hom.1, hom.2, hquad.1, hquad.2,
      hS_sq.1, hS_sq.2]
  have h12 : -1002 / 1000 ≤ J 1 2 ∧ J 1 2 ≤ -998 / 1000 := by
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> linarith only [hβ_lo, hβ_hi]
  have h20 : 110 / 1000 ≤ J 2 0 ∧ J 2 0 ≤ 112 / 1000 := by
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> nlinarith only [hβ_lo, hβ_hi, hS.1, hS.2, hA.1, hA.2]
  have h21 : -1345 / 1000 ≤ J 2 1 ∧ J 2 1 ≤ -1322 / 1000 := by
    have hA6 : -40 / 100000 ≤ P8Exact β 2 - 1 / 6 ∧ P8Exact β 2 - 1 / 6 ≤ 40 / 100000 :=
      ⟨by linarith only [hA.1], by linarith only [hA.2]⟩
    have hS3 : -52 / 100000 ≤ P8Exact β 1 + 1 / 3 ∧ P8Exact β 1 + 1 / 3 ≤ 52 / 100000 :=
      ⟨by linarith only [hS.1], by linarith only [hS.2]⟩
    have hmain : -11 - 40 / 1000 ≤ 2 * P8Exact β 2 * (72 * P8Exact β 1 - 9) ∧
        2 * P8Exact β 2 * (72 * P8Exact β 1 - 9) ≤ -11 + 40 / 1000 := by
      have hid : 2 * P8Exact β 2 * (72 * P8Exact β 1 - 9) =
          -11 + 2 * (P8Exact β 2 - 1 / 6) * (72 * P8Exact β 1 - 9) +
            24 * (P8Exact β 1 + 1 / 3) := by ring
      rw [hid]
      constructor <;> nlinarith only [hA6.1, hA6.2, hS.1, hS.2, hS3.1, hS3.2]
    have hp2 : -6 ≤ 2 * P8Exact β 2 * (9 + 72 * P8Exact β 1) ∧
        2 * P8Exact β 2 * (9 + 72 * P8Exact β 1) ≤ -4 := by
      constructor <;> nlinarith only [hA.1, hA.2, hS.1, hS.2]
    simp only [J, szekeresGUPJacobian_apply]
    constructor <;> nlinarith only [hmain.1, hmain.2, hp2.1, hp2.2, hom.1, hom.2, hβ_lo, hβ_hi]
  have h22 : 988 / 1000 ≤ J 2 2 ∧ J 2 2 ≤ 1013 / 1000 := by
    have hS3 : -52 / 100000 ≤ P8Exact β 1 + 1 / 3 ∧ P8Exact β 1 + 1 / 3 ≤ 52 / 100000 :=
      ⟨by linarith only [hS.1], by linarith only [hS.2]⟩
    have hx1 : 9 * P8Exact β 1 * (4 * P8Exact β 1 - 1) =
        7 + (P8Exact β 1 + 1 / 3) * (-33 + 36 * (P8Exact β 1 + 1 / 3)) := by ring
    have hq1 : 7 - 18 / 1000 ≤ 9 * P8Exact β 1 * (4 * P8Exact β 1 - 1) ∧
        9 * P8Exact β 1 * (4 * P8Exact β 1 - 1) ≤ 7 + 18 / 1000 := by
      rw [hx1]
      constructor <;> nlinarith only [hS3.1, hS3.2]
    have hx2 : 9 * P8Exact β 1 * (1 + 4 * P8Exact β 1) =
        36 * P8Exact β 1 ^ 2 + 9 * P8Exact β 1 := by ring
    simp only [J, szekeresGUPJacobian_apply]
    rw [hx2]
    constructor <;> nlinarith only [hq1.1, hq1.2, hS_sq.1, hS_sq.2, hS.1, hS.2,
      hom.1, hom.2, hβ_lo, hβ_hi]
  have hm02 : J 0 2 = 0 := by simp [J, szekeresGUPJacobian_apply]
  have hcp_neg2 : J.charpoly.eval (-2) < 0 := by
    have hiv := eval_charpoly_fin3_iv J (-2) (-1014 / 1000) (-986 / 1000) (239 / 10) (241 / 10)
      (-56 / 1000) (-55 / 1000) (491 / 1000) (509 / 1000) (-1002 / 1000) (-998 / 1000)
      (110 / 1000) (112 / 1000) (-1345 / 1000) (-1322 / 1000) (988 / 1000) (1013 / 1000)
      hm02 h00 h01 h10j h11 h12 h20 h21 h22
    norm_num at hiv; linarith only [hiv.2]
  have hcp_zero : 0 < J.charpoly.eval 0 := by
    have hiv := eval_charpoly_fin3_iv J 0 (-1014 / 1000) (-986 / 1000) (239 / 10) (241 / 10)
      (-56 / 1000) (-55 / 1000) (491 / 1000) (509 / 1000) (-1002 / 1000) (-998 / 1000)
      (110 / 1000) (112 / 1000) (-1345 / 1000) (-1322 / 1000) (988 / 1000) (1013 / 1000)
      hm02 h00 h01 h10j h11 h12 h20 h21 h22
    norm_num at hiv; linarith only [hiv.1]
  have hcp_threeQ : J.charpoly.eval (3 / 4) < 0 := by
    have hiv := eval_charpoly_fin3_iv J (3 / 4) (-1014 / 1000) (-986 / 1000) (239 / 10) (241 / 10)
      (-56 / 1000) (-55 / 1000) (491 / 1000) (509 / 1000) (-1002 / 1000) (-998 / 1000)
      (110 / 1000) (112 / 1000) (-1345 / 1000) (-1322 / 1000) (988 / 1000) (1013 / 1000)
      hm02 h00 h01 h10j h11 h12 h20 h21 h22
    norm_num at hiv; linarith only [hiv.2]
  have hcp_two : 0 < J.charpoly.eval 2 := by
    have hiv := eval_charpoly_fin3_iv J 2 (-1014 / 1000) (-986 / 1000) (239 / 10) (241 / 10)
      (-56 / 1000) (-55 / 1000) (491 / 1000) (509 / 1000) (-1002 / 1000) (-998 / 1000)
      (110 / 1000) (112 / 1000) (-1345 / 1000) (-1322 / 1000) (988 / 1000) (1013 / 1000)
      hm02 h00 h01 h10j h11 h12 h20 h21 h22
    norm_num at hiv; linarith only [hiv.1]
  have hRootIoo : ∀ l u : ℝ, ∀ μ ∈ Set.Icc l u,
      J.charpoly.eval l ≠ 0 → J.charpoly.eval u ≠ 0 →
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P8Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ →
      μ ∈ Set.Ioo l u := by
    intro l u μ hμ hl hu hev
    rw [hasEigenvalue_fderiv_szekeresGUPField_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
      Matrix.charpoly_toLin', Polynomial.IsRoot.def] at hev
    refine ⟨lt_of_le_of_ne hμ.1 fun h ↦ hl ?_, lt_of_le_of_ne hμ.2 fun h ↦ hu ?_⟩
    · rw [h]; exact hev
    · rw [← h]; exact hev
  obtain ⟨μ_neg, hμ_neg, hev_neg⟩ := hasEigenvalue_fderiv_Icc (-2) 0 (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg hcp_neg2.le hcp_zero.le)
  obtain ⟨μ_pos1, hμ_pos1, hev_pos1⟩ := hasEigenvalue_fderiv_Icc 0 (3 / 4) (by norm_num)
    (mul_nonpos_of_nonneg_of_nonpos hcp_zero.le hcp_threeQ.le)
  obtain ⟨μ_pos2, hμ_pos2, hev_pos2⟩ := hasEigenvalue_fderiv_Icc (3 / 4) 2 (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg hcp_threeQ.le hcp_two.le)
  exact ⟨⟨μ_neg, hRootIoo _ _ μ_neg hμ_neg hcp_neg2.ne hcp_zero.ne' hev_neg, hev_neg⟩,
    ⟨μ_pos1, hRootIoo _ _ μ_pos1 hμ_pos1 hcp_zero.ne' hcp_threeQ.ne hev_pos1, hev_pos1⟩,
    ⟨μ_pos2, hRootIoo _ _ μ_pos2 hμ_pos2 hcp_threeQ.ne hcp_two.ne' hev_pos2, hev_pos2⟩⟩

/-! ### Global phase-space summary claims (`main.tex` lines 555–568) -/

private lemma injective_vec7 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4)
    (h05 : x0 ≠ x5) (h06 : x0 ≠ x6)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5) (h16 : x1 ≠ x6)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6)
    (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h56 : x5 ≠ x6) :
    Function.Injective ![x0, x1, x2, x3, x4, x5, x6] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h04 | exact absurd hij.symm h04
    | exact absurd hij h05 | exact absurd hij.symm h05
    | exact absurd hij h06 | exact absurd hij.symm h06
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h14 | exact absurd hij.symm h14
    | exact absurd hij h15 | exact absurd hij.symm h15
    | exact absurd hij h16 | exact absurd hij.symm h16
    | exact absurd hij h23 | exact absurd hij.symm h23
    | exact absurd hij h24 | exact absurd hij.symm h24
    | exact absurd hij h25 | exact absurd hij.symm h25
    | exact absurd hij h26 | exact absurd hij.symm h26
    | exact absurd hij h34 | exact absurd hij.symm h34
    | exact absurd hij h35 | exact absurd hij.symm h35
    | exact absurd hij h36 | exact absurd hij.symm h36
    | exact absurd hij h45 | exact absurd hij.symm h45
    | exact absurd hij h46 | exact absurd hij.symm h46
    | exact absurd hij h56 | exact absurd hij.symm h56

private lemma ne_of_coord0 {x y : Fin 3 → ℝ} (h : x 0 ≠ y 0) : x ≠ y :=
  fun heq ↦ h (congr_fun heq 0)

private lemma ne_of_coord1 {x y : Fin 3 → ℝ} (h : x 1 ≠ y 1) : x ≠ y :=
  fun heq ↦ h (congr_fun heq 1)

/-- At `β = 0`, `P₇(0) = P₆(0)` and the remaining seven points `P₁, P₂, P₃, P₄, P₅, P₆, P₈` form
seven pairwise distinct exact stationary points of the undeformed Szekeres system. -/
theorem stationaryPoints_zero_recover_seven :
    P7 0 = P6 0 ∧
      (let pts : Fin 7 → Fin 3 → ℝ :=
        ![P1 0, P2 0, P3 0, P4 0, P5 0, P6 0, P8 0]
       (∀ i : Fin 7, szekeresGUPField 0 (pts i) = 0) ∧ Function.Injective pts) := by
  refine ⟨P7_zero_eq_P6_zero, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp
    · exact szekeresGUPField_P1 0
    · rw [szekeresGUPField_P2]; ext j; fin_cases j <;> simp
    · rw [szekeresGUPField_P3]; ext j; fin_cases j <;> simp
    · rw [szekeresGUPField_P4]; ext j; fin_cases j <;> simp
    · rw [szekeresGUPField_P5]; ext j; fin_cases j <;> simp
    · rw [szekeresGUPField_P6]; ext j; fin_cases j <;> simp
    · rw [szekeresGUPField_P8]; ext j; fin_cases j <;> simp
  · exact injective_vec7 _ _ _ _ _ _ _
      (ne_of_coord0 (by simp))
      (ne_of_coord1 (by simp))
      (ne_of_coord1 (by simp))
      (ne_of_coord1 (by simp; norm_num))
      (ne_of_coord1 (by simp))
      (ne_of_coord0 (by simp))
      (ne_of_coord0 (by simp))
      (ne_of_coord0 (by simp))
      (ne_of_coord0 (by simp))
      (ne_of_coord0 (by simp))
      (ne_of_coord0 (by simp; norm_num))
      (ne_of_coord1 (by simp; norm_num))
      (ne_of_coord1 (by simp; norm_num))
      (ne_of_coord1 (by simp))
      (ne_of_coord0 (by simp))
      (ne_of_coord1 (by simp; norm_num))
      (ne_of_coord1 (by simp; norm_num))
      (ne_of_coord0 (by simp))
      (ne_of_coord1 (by simp; norm_num))
      (ne_of_coord0 (by simp))
      (ne_of_coord0 (by simp))

private lemma injective_vec8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4)
    (h05 : x0 ≠ x5) (h06 : x0 ≠ x6) (h07 : x0 ≠ x7)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h16 : x1 ≠ x6) (h17 : x1 ≠ x7)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6) (h27 : x2 ≠ x7)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6) (h37 : x3 ≠ x7)
    (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h47 : x4 ≠ x7)
    (h56 : x5 ≠ x6) (h57 : x5 ≠ x7) (h67 : x6 ≠ x7) :
    Function.Injective ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h04 | exact absurd hij.symm h04
    | exact absurd hij h05 | exact absurd hij.symm h05
    | exact absurd hij h06 | exact absurd hij.symm h06
    | exact absurd hij h07 | exact absurd hij.symm h07
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h14 | exact absurd hij.symm h14
    | exact absurd hij h15 | exact absurd hij.symm h15
    | exact absurd hij h16 | exact absurd hij.symm h16
    | exact absurd hij h17 | exact absurd hij.symm h17
    | exact absurd hij h23 | exact absurd hij.symm h23
    | exact absurd hij h24 | exact absurd hij.symm h24
    | exact absurd hij h25 | exact absurd hij.symm h25
    | exact absurd hij h26 | exact absurd hij.symm h26
    | exact absurd hij h27 | exact absurd hij.symm h27
    | exact absurd hij h34 | exact absurd hij.symm h34
    | exact absurd hij h35 | exact absurd hij.symm h35
    | exact absurd hij h36 | exact absurd hij.symm h36
    | exact absurd hij h37 | exact absurd hij.symm h37
    | exact absurd hij h45 | exact absurd hij.symm h45
    | exact absurd hij h46 | exact absurd hij.symm h46
    | exact absurd hij h47 | exact absurd hij.symm h47
    | exact absurd hij h56 | exact absurd hij.symm h56
    | exact absurd hij h57 | exact absurd hij.symm h57
    | exact absurd hij h67 | exact absurd hij.symm h67

/-- For `β ≠ 0` with `|β| ≤ 1 / 20`, all eight exact stationary points `P₁` and
`P₂Exact..P₈Exact` (as well as all eight perturbative points `P₁..P₈`) are pairwise distinct. -/
theorem stationaryPoints_distinct_of_ne_zero {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 20) :
    let exactPts : Fin 8 → Fin 3 → ℝ :=
      ![P1 β, P2Exact β, P3Exact β, P4Exact β, P5Exact β, P6Exact β, P7Exact β, P8Exact β]
    let approxPts : Fin 8 → Fin 3 → ℝ :=
      ![P1 β, P2 β, P3 β, P4 β, P5 β, P6 β, P7 β, P8 β]
    (∀ i : Fin 8, szekeresGUPField β (exactPts i) = 0) ∧
      Function.Injective exactPts ∧ Function.Injective approxPts := by
  have h10 : |β| ≤ 1 / 10 := le_trans hβ (by norm_num)
  obtain ⟨hβ_lo, hβ_hi⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 400 := by nlinarith only [hβ_lo, hβ_hi]
  have hp2 := norm_P2Exact_sub_P2 h10
  have hp3 := norm_P3Exact_sub_P3 h10
  have hp4 := norm_P4Exact_sub_P4 h10
  have hp5 := norm_P5Exact_sub_P5 h10
  have hp6 := norm_P6Exact_sub_P6 h10
  have hp7 := norm_P7Exact_sub_P7 h10
  have hp8 := norm_P8Exact_sub_P8 h10
  have h70 := abs_P7Exact_zero_sub_P7_zero h10
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hp2 hp3 hp4 hp5 hp6 hp7 hp8
  have hp70_ne : P7Exact β 0 ≠ 0 := by
    simp only [P7_apply, Matrix.cons_val_zero] at h70
    obtain ⟨h70l, h70r⟩ := abs_le.mp h70
    intro h0
    rcases lt_or_gt_of_ne hβ0 with hn | hp
    · nlinarith only [h70l, h70r, h0, hn, hβ_lo]
    · nlinarith only [h70l, h70r, h0, hp, hβ_hi]
  have h20 : 3 / 4 < P2Exact β 0 := by
    have h := hp2 0
    simp only [Pi.sub_apply, P2_apply, Matrix.cons_val_zero, Real.norm_eq_abs] at h
    have ha := abs_le.mp h
    linarith only [ha.1, hβ_lo, hsq]
  have hr34_lo : 45 / 10 ≤ Real.sqrt (25 + 82 * β - 71 * β ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hβ_lo, hβ_hi, hsq])
  have hr34_hi : Real.sqrt (25 + 82 * β - 71 * β ^ 2) ≤ 54 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 54 / 10)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hβ_lo, hβ_hi, hsq, sq_nonneg β])
  have h31 : 1 / 4 < P3Exact β 1 := by
    simp only [P3Exact_apply, Matrix.cons_val_one, Matrix.cons_val_zero, s3Exact_apply]
    rw [lt_div_iff₀ (by linarith only [hβ_hi])]
    linarith only [hβ_lo, hβ_hi, hr34_lo]
  have h41_lo : -1 / 6 < P4Exact β 1 := by
    simp only [P4Exact_apply, Matrix.cons_val_one, Matrix.cons_val_zero, s4Exact_apply]
    rw [lt_div_iff₀ (by linarith only [hβ_hi])]
    linarith only [hβ_lo, hβ_hi, hr34_hi]
  have h41_hi : P4Exact β 1 < -1 / 30 := by
    simp only [P4Exact_apply, Matrix.cons_val_one, Matrix.cons_val_zero, s4Exact_apply]
    rw [div_lt_iff₀ (by linarith only [hβ_hi])]
    linarith only [hβ_lo, hβ_hi, hr34_lo]
  have h51 : P5Exact β 1 < -1 / 4 := by
    have h := hp5 1
    simp only [Pi.sub_apply, P5_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Real.norm_eq_abs] at h
    have ha := abs_le.mp h
    linarith only [ha.2, hβ_lo, hsq]
  have h61_lo : 1 / 10 < P6Exact β 1 := by
    have h := hp6 1
    simp only [Pi.sub_apply, P6_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Real.norm_eq_abs] at h
    have ha := abs_le.mp h
    linarith only [ha.1, hβ_lo, hsq]
  have h61_hi : P6Exact β 1 < 1 / 5 := by
    have h := hp6 1
    simp only [Pi.sub_apply, P6_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Real.norm_eq_abs] at h
    have ha := abs_le.mp h
    linarith only [ha.2, hβ_hi, hsq]
  have hcu_bd : -(1 / 8000 : ℝ) ≤ β ^ 3 ∧ β ^ 3 ≤ 1 / 8000 := by
    rw [← abs_le, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg β) hβ 3).trans (by norm_num)
  have hqu_bd : 0 ≤ β ^ 4 ∧ β ^ 4 ≤ 1 / 160000 := by
    refine ⟨by positivity, ?_⟩
    rw [show β ^ 4 = (β ^ 2) ^ 2 by ring]
    nlinarith only [hsq, sq_nonneg β]
  have hr78_lo : 29 / 10 + 10 * β ≤ Real.sqrt (disc78 β) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [disc78_apply]
    linarith only [hβ_lo, hβ_hi, hsq, sq_nonneg β, hcu_bd.1, hcu_bd.2, hqu_bd.1, hqu_bd.2,
      show (29 / 10 + 10 * β) ^ 2 = 841 / 100 + 58 * β + 100 * β ^ 2 by ring]
  have hr78_hi : Real.sqrt (disc78 β) ≤ 31 / 10 + 10 * β := by
    rw [← Real.sqrt_sq (by linarith only [hβ_lo] : 0 ≤ 31 / 10 + 10 * β)]
    refine Real.sqrt_le_sqrt ?_
    rw [disc78_apply]
    linarith only [hβ_lo, hβ_hi, hsq, sq_nonneg β, hcu_bd.1, hcu_bd.2, hqu_bd.1, hqu_bd.2,
      show (31 / 10 + 10 * β) ^ 2 = 961 / 100 + 62 * β + 100 * β ^ 2 by ring]
  have hden78 : 0 < 36 * (1 + β - 4 * β ^ 2) := by linarith only [hβ_lo, hsq]
  have h71_lo : 1 / 10 < P7Exact β 1 := by
    simp only [P7Exact_apply, Matrix.cons_val_one, Matrix.cons_val_zero, s7Exact_apply]
    rw [lt_div_iff₀ hden78]
    linarith only [hβ_lo, hβ_hi, hsq, sq_nonneg β, hr78_lo]
  have h71_hi : P7Exact β 1 < 1 / 4 := by
    simp only [P7Exact_apply, Matrix.cons_val_one, Matrix.cons_val_zero, s7Exact_apply]
    rw [div_lt_iff₀ hden78]
    linarith only [hβ_lo, hβ_hi, hsq, sq_nonneg β, hr78_hi]
  have h80 : P8Exact β 0 < -2 := by
    have h := hp8 0
    simp only [Pi.sub_apply, P8_apply, Matrix.cons_val_zero, Real.norm_eq_abs] at h
    have ha := abs_le.mp h
    linarith only [ha.2, hβ_hi, hsq]
  have h70_bd : |P7Exact β 0| < 1 / 2 := by
    simp only [P7_apply, Matrix.cons_val_zero] at h70
    obtain ⟨h70l, h70r⟩ := abs_le.mp h70
    rw [abs_lt]; exact ⟨by linarith only [h70l, hβ_hi, hsq], by linarith only [h70r, hβ_lo, hsq]⟩
  obtain ⟨h70_lo, h70_hi⟩ := abs_lt.mp h70_bd
  have h10_0 : P1 β 0 = 0 := by simp
  have h11_0 : P1 β 1 = 0 := by simp
  have h21_0 : P2Exact β 1 = 0 := by simp
  have h30_0 : P3Exact β 0 = 0 := by simp
  have h40_0 : P4Exact β 0 = 0 := by simp
  have h50_0 : P5Exact β 0 = 0 := by simp
  have h60_0 : P6Exact β 0 = 0 := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp
    · exact szekeresGUPField_P1 β
    · exact szekeresGUPField_P2Exact (by linarith only [hβ_lo])
    · exact szekeresGUPField_P3Exact h10
    · exact szekeresGUPField_P4Exact h10
    · exact szekeresGUPField_P5Exact h10
    · exact szekeresGUPField_P6Exact h10
    · exact szekeresGUPField_P7Exact h10
    · exact szekeresGUPField_P8Exact h10
  · refine injective_vec8 _ _ _ _ _ _ _ _
      (ne_of_coord0 (by linarith only [h10_0, h20]))
      (ne_of_coord1 (by linarith only [h11_0, h31]))
      (ne_of_coord1 (by linarith only [h11_0, h41_hi]))
      (ne_of_coord1 (by linarith only [h11_0, h51]))
      (ne_of_coord1 (by linarith only [h11_0, h61_lo]))
      (ne_of_coord1 (by linarith only [h11_0, h71_lo]))
      (ne_of_coord0 (by linarith only [h10_0, h80]))
      (ne_of_coord0 (by linarith only [h20, h30_0]))
      (ne_of_coord0 (by linarith only [h20, h40_0]))
      (ne_of_coord0 (by linarith only [h20, h50_0]))
      (ne_of_coord0 (by linarith only [h20, h60_0]))
      (ne_of_coord0 (by linarith only [h20, h70_hi]))
      (ne_of_coord0 (by linarith only [h20, h80]))
      (ne_of_coord1 (by linarith only [h31, h41_hi]))
      (ne_of_coord1 (by linarith only [h31, h51]))
      (ne_of_coord1 (by linarith only [h31, h61_hi]))
      (ne_of_coord1 (by linarith only [h31, h71_hi]))
      (ne_of_coord0 (by linarith only [h30_0, h80]))
      (ne_of_coord1 (by linarith only [h41_lo, h51]))
      (ne_of_coord1 (by linarith only [h41_hi, h61_lo]))
      (ne_of_coord1 (by linarith only [h41_hi, h71_lo]))
      (ne_of_coord0 (by linarith only [h40_0, h80]))
      (ne_of_coord1 (by linarith only [h51, h61_lo]))
      (ne_of_coord1 (by linarith only [h51, h71_lo]))
      (ne_of_coord0 (by linarith only [h50_0, h80]))
      (ne_of_coord0 (by rw [h60_0]; exact hp70_ne.symm))
      (ne_of_coord0 (by linarith only [h60_0, h80]))
      (ne_of_coord0 (by linarith only [h70_lo, h80]))
  · have ha10 : P1 β 0 = 0 := by simp
    have ha11 : P1 β 1 = 0 := by simp
    have ha20 : P2 β 0 = 1 + 4 * β := by simp
    have ha30 : P3 β 0 = 0 := by simp
    have ha31 : P3 β 1 = 1 / 3 + 4 / 5 * β := by simp
    have ha40 : P4 β 0 = 0 := by simp
    have ha41 : P4 β 1 = -(1 / 12 + 3 / 10 * β) := by simp
    have ha50 : P5 β 0 = 0 := by simp
    have ha51 : P5 β 1 = -(1 + β) / 3 := by simp
    have ha60 : P6 β 0 = 0 := by simp
    have ha61 : P6 β 1 = (1 + β) / 6 := by simp
    have ha70 : P7 β 0 = -4 * β := by simp
    have ha71 : P7 β 1 = 1 / 6 + 5 / 6 * β := by simp
    have ha80 : P8 β 0 = -3 + 4 * β := by simp
    exact injective_vec8 _ _ _ _ _ _ _ _
      (ne_of_coord0 (by linarith only [ha10, ha20, hβ_lo]))
      (ne_of_coord1 (by linarith only [ha11, ha31, hβ_lo]))
      (ne_of_coord1 (by linarith only [ha11, ha41, hβ_lo]))
      (ne_of_coord1 (by linarith only [ha11, ha51, hβ_lo]))
      (ne_of_coord1 (by linarith only [ha11, ha61, hβ_lo]))
      (ne_of_coord1 (by linarith only [ha11, ha71, hβ_lo]))
      (ne_of_coord0 (by linarith only [ha10, ha80, hβ_hi]))
      (ne_of_coord0 (by linarith only [ha20, ha30, hβ_lo]))
      (ne_of_coord0 (by linarith only [ha20, ha40, hβ_lo]))
      (ne_of_coord0 (by linarith only [ha20, ha50, hβ_lo]))
      (ne_of_coord0 (by linarith only [ha20, ha60, hβ_lo]))
      (ne_of_coord0 (by linarith only [ha20, ha70, hβ_lo, hβ_hi]))
      (ne_of_coord0 (by linarith only [ha20, ha80]))
      (ne_of_coord1 (by linarith only [ha31, ha41, hβ_lo]))
      (ne_of_coord1 (by linarith only [ha31, ha51, hβ_lo]))
      (ne_of_coord1 (by linarith only [ha31, ha61, hβ_lo, hβ_hi]))
      (ne_of_coord1 (by linarith only [ha31, ha71, hβ_hi]))
      (ne_of_coord0 (by linarith only [ha30, ha80, hβ_hi]))
      (ne_of_coord1 (by linarith only [ha41, ha51, hβ_lo, hβ_hi]))
      (ne_of_coord1 (by linarith only [ha41, ha61, hβ_lo]))
      (ne_of_coord1 (by linarith only [ha41, ha71, hβ_lo]))
      (ne_of_coord0 (by linarith only [ha40, ha80, hβ_hi]))
      (ne_of_coord1 (by linarith only [ha51, ha61, hβ_lo]))
      (ne_of_coord1 (by linarith only [ha51, ha71, hβ_lo]))
      (ne_of_coord0 (by linarith only [ha50, ha80, hβ_hi]))
      (ne_of_coord0 (fun h ↦ hβ0 (by linarith only [ha60, ha70, h])))
      (ne_of_coord0 (by linarith only [ha60, ha80, hβ_hi]))
      (ne_of_coord0 (by linarith only [ha70, ha80, hβ_lo, hβ_hi]))

/-- Absence of spatially flat vacuum (Kasner-like) stationary points for `β ≠ 0` with
`|β| < 2 / 3`: no state `x = (0, Σ, A)` satisfying `omegaR x = 0` (`9 Σ^2 = 1`) is a
stationary point of `szekeresGUPField β`. -/
theorem no_flat_vacuum_stationary_point_of_ne_zero {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| < 2 / 3)
    (x : Fin 3 → ℝ) (hx0 : x 0 = 0) (hR : omegaR x = 0) :
    szekeresGUPField β x ≠ 0 := by
  intro heq
  rw [omegaR_apply, hx0] at hR
  have hsq : x 1 ^ 2 = 1 / 9 := by linarith
  have hs : x 1 = 1 / 3 ∨ x 1 = -1 / 3 := by
    rcases mul_eq_zero.mp (show (x 1 - 1 / 3) * (x 1 + 1 / 3) = 0 by linarith) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have h1 := congr_fun heq 1
  have h2 := congr_fun heq 2
  rw [Pi.zero_apply, szekeresGUPField_one, hx0] at h1
  rw [Pi.zero_apply, szekeresGUPField_two, hx0] at h2
  have helim : ((9 * x 1 * (4 * x 1 - 1) - 1) - β * (5 + 9 * x 1 * (1 + 4 * x 1))) *
      (x 1 * (-2 + 6 * x 1 * (1 + 6 * x 1) + β * (-2 - 36 * x 1 ^ 2))) = 0 := by
    have hcomb : ((9 * x 1 * (4 * x 1 - 1) - 1) - β * (5 + 9 * x 1 * (1 + 4 * x 1))) *
        (6 * (szekeresGUPField β x 1)) +
        3 * (1 + 2 * β) * (6 * (szekeresGUPField β x 2)) =
        2 * x 1 * (18 * (1 - β) * x 1 ^ 2 + 3 * x 1 - (1 + β)) *
          (36 * (1 - β) * x 1 ^ 2 - 9 * (1 + β) * x 1 - (1 + 5 * β)) := by
      rw [szekeresGUPField_one, szekeresGUPField_two, hx0]; ring
    have hzero : 6 * (szekeresGUPField β x 1) = 0 ∧ 6 * (szekeresGUPField β x 2) = 0 := by
      rw [szekeresGUPField_one, szekeresGUPField_two, hx0]
      exact ⟨by linarith, by linarith⟩
    have hpoly : 2 * x 1 * (18 * (1 - β) * x 1 ^ 2 + 3 * x 1 - (1 + β)) *
        (36 * (1 - β) * x 1 ^ 2 - 9 * (1 + β) * x 1 - (1 + 5 * β)) = 0 := by
      rw [← hcomb, hzero.1, hzero.2]; ring
    have helim_eq : ((9 * x 1 * (4 * x 1 - 1) - 1) - β * (5 + 9 * x 1 * (1 + 4 * x 1))) *
        (x 1 * (-2 + 6 * x 1 * (1 + 6 * x 1) + β * (-2 - 36 * x 1 ^ 2))) =
        2 * x 1 * (18 * (1 - β) * x 1 ^ 2 + 3 * x 1 - (1 + β)) *
          (36 * (1 - β) * x 1 ^ 2 - 9 * (1 + β) * x 1 - (1 + 5 * β)) := by ring
    linarith [hpoly, helim_eq]
  obtain ⟨_, _⟩ := abs_lt.mp hβ
  rcases hs with hs1 | hs2
  · rw [hs1] at helim
    have helim1 : -8 * β * (2 - 3 * β) = 0 := by
      have hid : ((9 * (1 / 3 : ℝ) * (4 * (1 / 3) - 1) - 1) -
          β * (5 + 9 * (1 / 3) * (1 + 4 * (1 / 3)))) *
          ((1 / 3) * (-2 + 6 * (1 / 3) * (1 + 6 * (1 / 3)) + β * (-2 - 36 * (1 / 3) ^ 2))) =
          -8 * β * (2 - 3 * β) := by ring
      linarith [helim, hid]
    rcases mul_eq_zero.mp helim1 with h8 | h23
    · exact hβ0 (by linarith)
    · linarith
  · rw [hs2] at helim
    have helim2 : 12 * β * (1 - β) = 0 := by
      have hid : ((9 * (-1 / 3 : ℝ) * (4 * (-1 / 3) - 1) - 1) -
          β * (5 + 9 * (-1 / 3) * (1 + 4 * (-1 / 3)))) *
          ((-1 / 3) * (-2 + 6 * (-1 / 3) * (1 + 6 * (-1 / 3)) + β * (-2 - 36 * (-1 / 3) ^ 2))) =
          12 * β * (1 - β) := by ring
      linarith [helim, hid]
    rcases mul_eq_zero.mp helim2 with h12 | h1b
    · exact hβ0 (by linarith)
    · linarith

end Papers.arxiv_2502_11189
