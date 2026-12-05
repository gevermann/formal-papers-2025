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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Stationary Points and Jacobian of the GUP-Modified Szekeres System

Formalization of the stationary point analysis for the 3D dimensionless GUP-modified Szekeres
dynamical system (`szekeresGUPField`) in Section 4 of
`main.tex` (`arXiv:2502.11189v1`), proved under standard Lean
axioms.

## Main results

* `szekeresGUPField_P1`..`szekeresGUPField_P8`, `norm_szekeresGUPField_P2`..`P8`: exact
  stationarity of `P₁` and `O(β²)` residual expansions and norm bounds for `P₂`..`P₈`.
* `s3Exact_quad`..`s8Exact_quad`, `szekeresGUPField_P2Exact`..`szekeresGUPField_P8Exact`,
  `norm_P2Exact_sub_P2`..`norm_P8Exact_sub_P8`: exact algebraic stationarity of
  `P₂Exact`..`P₈Exact` and `O(β²)` approximation bounds to `P₂`..`P₈` on `|β| ≤ 1 / 10`.
* `omegaR_P1`..`omegaR_P8`, `qTildeDimless_P1`..`qTildeDimless_P8`: exact spatial curvature and
  deceleration parameter formulas, including refutations `omegaR_P3_erratum` and
  `omegaR_P4_erratum` of the misstated formulas for `Ω_R(P₃)` and `Ω_R(P₄)`, together with
  physical acceptance criteria for `P₁`, `P₇`, `P₇Exact`, `P₈`, and `P₈Exact`.
* `szekeresGUPField_hasFDerivAt`, `fderiv_szekeresGUPField`: Fréchet differentiability of
  `szekeresGUPField β` with derivative `(szekeresGUPJacobian β x).toLin'.toContinuousLinearMap`.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_11189

/-! ### Private algebraic and analytic helpers -/

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | 0 => h0 | 1 => h1 | 2 => h2

private lemma pi_norm_fin3_le {v : Fin 3 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |v 0| ≤ r) (h1 : |v 1| ≤ r) (h2 : |v 2| ≤ r) : ‖v‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  exact forall_fin3 (by simpa [Real.norm_eq_abs] using h0)
    (by simpa [Real.norm_eq_abs] using h1) (by simpa [Real.norm_eq_abs] using h2)

private lemma abs_sq_quad_le {β x a b c M : ℝ} (hβ : |β| ≤ 1)
    (hx : x = β ^ 2 * (a + b * β + c * β ^ 2)) (hM : |a| + |b| + |c| ≤ M) :
    |x| ≤ M * β ^ 2 := by
  have hβ2 : β ^ 2 ≤ 1 := by nlinarith [abs_le.mp hβ]
  have hb : |b * β| ≤ |b| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) hβ
  have hc : |c * β ^ 2| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]; exact mul_le_of_le_one_right (abs_nonneg c) hβ2
  have hq : |a + b * β + c * β ^ 2| ≤ M :=
    (abs_add_le _ _).trans (by linarith [abs_add_le a (b * β)])
  rw [hx, abs_mul, abs_of_nonneg (sq_nonneg β), mul_comm]
  exact mul_le_mul_of_nonneg_right hq (sq_nonneg β)

private lemma norm_sq_vec3_le {β M x0 x1 x2 a0 b0 c0 a1 b1 c1 a2 b2 c2 : ℝ} (hβ : |β| ≤ 1)
    (hM : 0 ≤ M) (hx0 : x0 = β ^ 2 * (a0 + b0 * β + c0 * β ^ 2))
    (hx1 : x1 = β ^ 2 * (a1 + b1 * β + c1 * β ^ 2))
    (hx2 : x2 = β ^ 2 * (a2 + b2 * β + c2 * β ^ 2))
    (hm0 : |a0| + |b0| + |c0| ≤ M) (hm1 : |a1| + |b1| + |c1| ≤ M)
    (hm2 : |a2| + |b2| + |c2| ≤ M) : ‖![x0, x1, x2]‖ ≤ M * β ^ 2 :=
  pi_norm_fin3_le (by positivity) (abs_sq_quad_le hβ hx0 hm0)
    (abs_sq_quad_le hβ hx1 hm1) (abs_sq_quad_le hβ hx2 hm2)

private lemma abs_div_le_of_bounds {a b M m C : ℝ} (hm : 0 < m) (hmb : m ≤ b)
    (ha : |a| ≤ M) (hC : M / m ≤ C) : |a / b| ≤ C := by
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hm hmb)]
  exact (div_le_div₀ (le_trans (abs_nonneg a) ha) ha hm hmb).trans hC

private lemma abs_sq_quad_tenth {β x a b c M : ℝ} (hβ : |β| ≤ 1 / 10)
    (hx : x = β ^ 2 * (a + b * β + c * β ^ 2)) (hM : |a| + |b| / 10 + |c| / 100 ≤ M) :
    |x| ≤ M * β ^ 2 := by
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  have hb : |b * β| ≤ |b| / 10 := by rw [abs_mul]; nlinarith [abs_nonneg b]
  have hc : |c * β ^ 2| ≤ |c| / 100 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]; nlinarith [abs_nonneg c]
  have hq : |a + b * β + c * β ^ 2| ≤ M :=
    (abs_add_le _ _).trans (by linarith [abs_add_le a (b * β)])
  rw [hx, abs_mul, abs_of_nonneg (sq_nonneg β), mul_comm]
  exact mul_le_mul_of_nonneg_right hq (sq_nonneg β)

private lemma abs_div_sq_quad_tenth {β x b_den m a b c M C : ℝ} (hβ : |β| ≤ 1 / 10)
    (hm : 0 < m) (hmb : m ≤ b_den) (hx : x = β ^ 2 * (a + b * β + c * β ^ 2) / b_den)
    (hM : |a| + |b| / 10 + |c| / 100 ≤ M) (hC : M / m ≤ C) : |x| ≤ C * β ^ 2 := by
  rw [hx]
  refine abs_div_le_of_bounds hm hmb (abs_sq_quad_tenth hβ rfl hM) ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hC (sq_nonneg β)

private lemma abs_sqrt_sub_le {d u m e : ℝ} (hd : 0 ≤ d) (hm : 0 < m)
    (hden : m ≤ Real.sqrt d + u) (he : |d - u ^ 2| ≤ e) : |Real.sqrt d - u| ≤ e / m := by
  have hmul : (Real.sqrt d - u) * (Real.sqrt d + u) = d - u ^ 2 := by nlinarith [Real.sq_sqrt hd]
  rw [eq_div_of_mul_eq (by linarith) hmul]
  exact abs_div_le_of_bounds hm hden he (le_refl _)

private lemma small_beta_bounds {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    (9 / 10 : ℝ) ≤ 1 - β ∧ (9 / 10 : ℝ) ≤ 1 + β ∧ (4 / 5 : ℝ) ≤ 1 + 2 * β ∧
      (43 / 50 : ℝ) ≤ 1 + β - 4 * β ^ 2 := by
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma disc34_nonneg {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    (16 : ℝ) ≤ 25 + 82 * β - 71 * β ^ 2 := by
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  linarith

private lemma disc56_nonneg {β : ℝ} (hβ : |β| ≤ 1 / 10) : (8 : ℝ) ≤ 9 - 8 * β ^ 2 := by
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  linarith

private lemma disc78_nonneg {β : ℝ} (hβ : |β| ≤ 1 / 10) : (4 : ℝ) ≤ disc78 β := by
  rw [disc78_apply]
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  have hcu : |β ^ 3| ≤ 1 / 1000 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hβ 3).trans (by norm_num)
  have hqu : β ^ 4 ≤ 1 / 10000 := by nlinarith
  obtain ⟨_, _⟩ := abs_le.mp hcu
  rcases le_or_gt (-1 / 20) β with hge | hlt
  · have hlin : (25 / 4 : ℝ) ≤ (3 + 10 * β) ^ 2 := by nlinarith
    linarith [show (3 + 10 * β) ^ 2 + 2 * β ^ 2 - 132 * β ^ 3 - 311 * β ^ 4 =
      9 + 60 * β + 102 * β ^ 2 - 132 * β ^ 3 - 311 * β ^ 4 by ring, sq_nonneg β]
  · have hlin : (4 : ℝ) ≤ (3 + 10 * β) ^ 2 := by nlinarith
    have hrem : 0 ≤ β ^ 2 * (2 - 132 * β - 311 * β ^ 2) := mul_nonneg (sq_nonneg β) (by linarith)
    linarith [show (3 + 10 * β) ^ 2 + β ^ 2 * (2 - 132 * β - 311 * β ^ 2) =
      9 + 60 * β + 102 * β ^ 2 - 132 * β ^ 3 - 311 * β ^ 4 by ring]

private lemma abs_vacuumAOfS_sub {β s s0 : ℝ} (hβ : |β| ≤ 1 / 10)
    (hs : |s| ≤ 1) (hs0 : |s0| ≤ 1) : |vacuumAOfS β s - vacuumAOfS β s0| ≤ 30 * |s - s0| := by
  have hden := (small_beta_bounds hβ).2.2.1
  have hne : 1 + 2 * β ≠ 0 := by linarith
  have hdiff : vacuumAOfS β s - vacuumAOfS β s0 = (s - s0) * ((-2 - 2 * β + 6 * (s + s0) +
      36 * (1 - β) * (s ^ 2 + s * s0 + s0 ^ 2)) / (6 * (1 + 2 * β))) := by
    simp only [vacuumAOfS_apply]; field_simp; ring
  obtain ⟨_, _⟩ := abs_le.mp hβ
  obtain ⟨_, _⟩ := abs_le.mp hs
  obtain ⟨_, _⟩ := abs_le.mp hs0
  have hss0 : |s * s0| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg s0]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs02 : s0 ^ 2 ≤ 1 := by nlinarith
  obtain ⟨_, _⟩ := abs_le.mp hss0
  have hpoly : |s ^ 2 + s * s0 + s0 ^ 2| ≤ 3 := by
    rw [abs_le]; exact ⟨by nlinarith [sq_nonneg s, sq_nonneg s0], by linarith⟩
  have h36 : |36 * (1 - β) * (s ^ 2 + s * s0 + s0 ^ 2)| ≤ 120 := by
    rw [abs_mul]
    have : |36 * (1 - β)| ≤ 40 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (s ^ 2 + s * s0 + s0 ^ 2)]
  have h0 : |-2 - 2 * β + 6 * (s + s0)| ≤ 15 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hnum : |-2 - 2 * β + 6 * (s + s0) + 36 * (1 - β) * (s ^ 2 + s * s0 + s0 ^ 2)| ≤ 140 :=
    (abs_add_le _ _).trans (by linarith)
  have hdiv := abs_div_le_of_bounds (by norm_num : (0 : ℝ) < 24 / 5)
    (by linarith : (24 / 5 : ℝ) ≤ 6 * (1 + 2 * β)) hnum (by norm_num : (140 : ℝ) / (24 / 5) ≤ 30)
  rw [hdiff, abs_mul, mul_comm (30 : ℝ)]
  exact mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)

private lemma nonVacuumAOfS_eq {β s : ℝ} (hβ : 1 + β ≠ 0) :
    nonVacuumAOfS β s = s * (3 * β + 6 * s - 1) / (6 * (1 + 2 * β)) := by
  simp only [nonVacuumAOfS_apply, nonVacuumOmOfS_apply]
  by_cases h2 : 1 + 2 * β = 0 <;> [simp [h2]; (field_simp; ring)]

private lemma abs_nonVacuumAOfS_sub {β s s0 : ℝ} (hβ : |β| ≤ 1 / 10)
    (hs : |s| ≤ 1) (hs0 : |s0| ≤ 1) :
    |nonVacuumAOfS β s - nonVacuumAOfS β s0| ≤ 4 * |s - s0| := by
  have hb1 := (small_beta_bounds hβ).2.1
  have hb2 := (small_beta_bounds hβ).2.2.1
  have h1 : 1 + β ≠ 0 := by linarith
  have h2 : 1 + 2 * β ≠ 0 := by linarith
  rw [nonVacuumAOfS_eq h1, nonVacuumAOfS_eq h1]
  have hdiff : s * (3 * β + 6 * s - 1) / (6 * (1 + 2 * β)) -
      s0 * (3 * β + 6 * s0 - 1) / (6 * (1 + 2 * β)) =
      (s - s0) * ((6 * (s + s0) + 3 * β - 1) / (6 * (1 + 2 * β))) := by field_simp; ring
  obtain ⟨_, _⟩ := abs_le.mp hβ
  obtain ⟨_, _⟩ := abs_le.mp hs
  obtain ⟨_, _⟩ := abs_le.mp hs0
  have hnum : |6 * (s + s0) + 3 * β - 1| ≤ 15 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hdiv := abs_div_le_of_bounds (by norm_num : (0 : ℝ) < 24 / 5)
    (by linarith : (24 / 5 : ℝ) ≤ 6 * (1 + 2 * β)) hnum (by norm_num : (15 : ℝ) / (24 / 5) ≤ 4)
  rw [hdiff, abs_mul, mul_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)

private lemma abs_nonVacuumOmOfS_sub {β s s0 : ℝ} (hβ : |β| ≤ 1 / 10)
    (hs : |s| ≤ 1) (hs0 : |s0| ≤ 1) :
    |nonVacuumOmOfS β s - nonVacuumOmOfS β s0| ≤ 88 * |s - s0| := by
  have hb1 := (small_beta_bounds hβ).2.1
  have h1 : 1 + β ≠ 0 := by linarith
  have hdiff : nonVacuumOmOfS β s - nonVacuumOmOfS β s0 =
      (s - s0) * (-36 * (1 - β) * (s + s0) / (1 + β)) := by
    simp only [nonVacuumOmOfS_apply]; field_simp; ring
  obtain ⟨_, _⟩ := abs_le.mp hβ
  obtain ⟨_, _⟩ := abs_le.mp hs
  obtain ⟨_, _⟩ := abs_le.mp hs0
  have hnum : |-36 * (1 - β) * (s + s0)| ≤ 396 / 5 := by
    have h36 : |36 * (1 - β)| ≤ 198 / 5 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hss : |s + s0| ≤ 2 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
    rw [show -36 * (1 - β) * (s + s0) = -(36 * (1 - β) * (s + s0)) by ring, abs_neg, abs_mul]
    nlinarith [abs_nonneg (36 * (1 - β)), abs_nonneg (s + s0)]
  have hdiv := abs_div_le_of_bounds (by norm_num : (0 : ℝ) < 9 / 10) hb1 hnum
    (by norm_num : (396 / 5 : ℝ) / (9 / 10) ≤ 88)
  rw [hdiff, abs_mul, mul_comm (88 : ℝ)]
  exact mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)

/-! ### Exact and `O(β²)` stationarity of `P₁..P₈` -/

/-- The origin `P₁ = (0, 0, 0)` is an exact stationary point of `szekeresGUPField` for all `β`. -/
theorem szekeresGUPField_P1 (β : ℝ) : szekeresGUPField β (P1 β) = 0 := by
  ext i; fin_cases i <;> simp

/-- Exact `O(β²)` residual of `szekeresGUPField β` at `P₂`. -/
theorem szekeresGUPField_P2 (β : ℝ) :
    szekeresGUPField β (P2 β) = ![β ^ 2 * (4 / 3 + 16 / 3 * β), 0, 0] := by
  rw [funext_iff]; exact forall_fin3 (by simp; ring) (by simp) (by simp)

/-- Exact `O(β²)` residual of `szekeresGUPField β` at `P₃`. -/
theorem szekeresGUPField_P3 (β : ℝ) :
    szekeresGUPField β (P3 β) =
      ![0, β ^ 2 * (98 / 225 - 96 / 125 * β - 384 / 125 * β ^ 2),
        β ^ 2 * (-56 / 225 - 3292 / 1125 * β - 3136 / 375 * β ^ 2)] := by
  rw [funext_iff]; exact forall_fin3 (by simp) (by simp; ring) (by simp; ring)

/-- Exact `O(β²)` residual of `szekeresGUPField β` at `P₄`. -/
theorem szekeresGUPField_P4 (β : ℝ) :
    szekeresGUPField β (P4 β) =
      ![0, β ^ 2 * (-7 / 100 - 27 / 1000 * β + 81 / 500 * β ^ 2),
        β ^ 2 * (69 / 1600 + 627 / 8000 * β - 351 / 4000 * β ^ 2)] := by
  rw [funext_iff]; exact forall_fin3 (by simp) (by simp; ring) (by simp; ring)

/-- Exact `O(β²)` residual of `szekeresGUPField β` at `P₅`. -/
theorem szekeresGUPField_P5 (β : ℝ) :
    szekeresGUPField β (P5 β) = ![0, β ^ 2 * (2 / 9 * (1 + β) ^ 2), 0] := by
  rw [funext_iff]; exact forall_fin3 (by simp) (by simp; ring) (by simp)

/-- Exact `O(β²)` residual of `szekeresGUPField β` at `P₆`. -/
theorem szekeresGUPField_P6 (β : ℝ) :
    szekeresGUPField β (P6 β) = ![0, β ^ 2 * (-(1 + β) ^ 2 / 36), 0] := by
  rw [funext_iff]; exact forall_fin3 (by simp) (by simp; ring) (by simp)

/-- Exact `O(β²)` residual of `szekeresGUPField β` at `P₇`. -/
theorem szekeresGUPField_P7 (β : ℝ) :
    szekeresGUPField β (P7 β) =
      ![β ^ 2 * (-44 / 3 * β + 100 / 3 * β ^ 2),
        β ^ 2 * (35 / 36 + 5 / 6 * β - 125 / 36 * β ^ 2),
        β ^ 2 * (22 / 27 * β - 50 / 27 * β ^ 2)] := by
  rw [funext_iff]; exact forall_fin3 (by simp; ring) (by simp; ring) (by simp; ring)

/-- Exact `O(β²)` residual of `szekeresGUPField β` at `P₈`. -/
theorem szekeresGUPField_P8 (β : ℝ) :
    szekeresGUPField β (P8 β) =
      ![β ^ 2 * (4 * β - 16 / 3 * β ^ 2),
        β ^ 2 * (7 / 18 + 2 / 9 * β + 2 / 9 * β ^ 2),
        β ^ 2 * (-2 / 9 * β + 8 / 27 * β ^ 2)] := by
  rw [funext_iff]; exact forall_fin3 (by simp; ring) (by simp; ring) (by simp; ring)

/-- Norm bound `‖szekeresGUPField β (P₂ β)‖ ≤ 7 * β²` for `|β| ≤ 1`. -/
theorem norm_szekeresGUPField_P2 {β : ℝ} (hβ : |β| ≤ 1) :
    ‖szekeresGUPField β (P2 β)‖ ≤ 7 * β ^ 2 := by
  rw [szekeresGUPField_P2]
  exact norm_sq_vec3_le hβ (by norm_num) (a0 := 4 / 3) (b0 := 16 / 3) (c0 := 0) (a1 := 0)
    (b1 := 0) (c1 := 0) (a2 := 0) (b2 := 0) (c2 := 0)
    (by ring) (by ring) (by ring) (by norm_num) (by norm_num) (by norm_num)

/-- Norm bound `‖szekeresGUPField β (P₃ β)‖ ≤ 12 * β²` for `|β| ≤ 1`. -/
theorem norm_szekeresGUPField_P3 {β : ℝ} (hβ : |β| ≤ 1) :
    ‖szekeresGUPField β (P3 β)‖ ≤ 12 * β ^ 2 := by
  rw [szekeresGUPField_P3]
  exact norm_sq_vec3_le hβ (by norm_num) (a0 := 0) (b0 := 0) (c0 := 0) (a1 := 98 / 225)
    (b1 := -96 / 125) (c1 := -384 / 125) (a2 := -56 / 225) (b2 := -3292 / 1125)
    (c2 := -3136 / 375) (by ring) (by ring) (by ring) (by norm_num) (by norm_num) (by norm_num)

/-- Norm bound `‖szekeresGUPField β (P₄ β)‖ ≤ β²` for `|β| ≤ 1`. -/
theorem norm_szekeresGUPField_P4 {β : ℝ} (hβ : |β| ≤ 1) :
    ‖szekeresGUPField β (P4 β)‖ ≤ β ^ 2 := by
  rw [szekeresGUPField_P4, ← one_mul (β ^ 2)]
  exact norm_sq_vec3_le (M := 1) hβ (by norm_num) (a0 := 0) (b0 := 0) (c0 := 0) (a1 := -7 / 100)
    (b1 := -27 / 1000) (c1 := 81 / 500) (a2 := 69 / 1600) (b2 := 627 / 8000) (c2 := -351 / 4000)
    (by ring) (by ring) (by ring) (by norm_num) (by norm_num) (by norm_num)

/-- Norm bound `‖szekeresGUPField β (P₅ β)‖ ≤ β²` for `|β| ≤ 1`. -/
theorem norm_szekeresGUPField_P5 {β : ℝ} (hβ : |β| ≤ 1) :
    ‖szekeresGUPField β (P5 β)‖ ≤ β ^ 2 := by
  rw [szekeresGUPField_P5, ← one_mul (β ^ 2)]
  exact norm_sq_vec3_le (M := 1) hβ (by norm_num) (a0 := 0) (b0 := 0) (c0 := 0) (a1 := 2 / 9)
    (b1 := 4 / 9) (c1 := 2 / 9) (a2 := 0) (b2 := 0) (c2 := 0)
    (by ring) (by ring) (by ring) (by norm_num) (by norm_num) (by norm_num)

/-- Norm bound `‖szekeresGUPField β (P₆ β)‖ ≤ β²` for `|β| ≤ 1`. -/
theorem norm_szekeresGUPField_P6 {β : ℝ} (hβ : |β| ≤ 1) :
    ‖szekeresGUPField β (P6 β)‖ ≤ β ^ 2 := by
  rw [szekeresGUPField_P6, ← one_mul (β ^ 2)]
  exact norm_sq_vec3_le (M := 1) hβ (by norm_num) (a0 := 0) (b0 := 0) (c0 := 0) (a1 := -1 / 36)
    (b1 := -1 / 18) (c1 := -1 / 36) (a2 := 0) (b2 := 0) (c2 := 0)
    (by ring) (by ring) (by ring) (by norm_num) (by norm_num) (by norm_num)

/-- Norm bound `‖szekeresGUPField β (P₇ β)‖ ≤ 48 * β²` for `|β| ≤ 1`. -/
theorem norm_szekeresGUPField_P7 {β : ℝ} (hβ : |β| ≤ 1) :
    ‖szekeresGUPField β (P7 β)‖ ≤ 48 * β ^ 2 := by
  rw [szekeresGUPField_P7]
  exact norm_sq_vec3_le hβ (by norm_num) (a0 := 0) (b0 := -44 / 3) (c0 := 100 / 3)
    (a1 := 35 / 36) (b1 := 5 / 6) (c1 := -125 / 36) (a2 := 0) (b2 := 22 / 27) (c2 := -50 / 27)
    (by ring) (by ring) (by ring) (by norm_num) (by norm_num) (by norm_num)

/-- Norm bound `‖szekeresGUPField β (P₈ β)‖ ≤ 10 * β²` for `|β| ≤ 1`. -/
theorem norm_szekeresGUPField_P8 {β : ℝ} (hβ : |β| ≤ 1) :
    ‖szekeresGUPField β (P8 β)‖ ≤ 10 * β ^ 2 := by
  rw [szekeresGUPField_P8]
  exact norm_sq_vec3_le hβ (by norm_num) (a0 := 0) (b0 := 4) (c0 := -16 / 3) (a1 := 7 / 18)
    (b1 := 2 / 9) (c1 := 2 / 9) (a2 := 0) (b2 := -2 / 9) (c2 := 8 / 27)
    (by ring) (by ring) (by ring) (by norm_num) (by norm_num) (by norm_num)

/-! ### Exact stationary points `P₂Exact..P₈Exact` and `O(β²)` approximation bounds -/

/-- Quadratic identity satisfied by `s3Exact β` for `|β| ≤ 1 / 10`. -/
theorem s3Exact_quad {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    36 * (1 - β) * (s3Exact β) ^ 2 - 9 * (1 + β) * s3Exact β - (1 + 5 * β) = 0 := by
  have hd : 0 ≤ 25 + 82 * β - 71 * β ^ 2 := by linarith [disc34_nonneg hβ]
  have h1m : 1 - β ≠ 0 := by linarith [(small_beta_bounds hβ).1]
  rw [s3Exact_apply]; set r := Real.sqrt (25 + 82 * β - 71 * β ^ 2)
  have hr : r ^ 2 = 25 + 82 * β - 71 * β ^ 2 := Real.sq_sqrt hd
  field_simp; linear_combination 324 * hr

/-- Quadratic identity satisfied by `s4Exact β` for `|β| ≤ 1 / 10`. -/
theorem s4Exact_quad {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    36 * (1 - β) * (s4Exact β) ^ 2 - 9 * (1 + β) * s4Exact β - (1 + 5 * β) = 0 := by
  have hd : 0 ≤ 25 + 82 * β - 71 * β ^ 2 := by linarith [disc34_nonneg hβ]
  have h1m : 1 - β ≠ 0 := by linarith [(small_beta_bounds hβ).1]
  rw [s4Exact_apply]; set r := Real.sqrt (25 + 82 * β - 71 * β ^ 2)
  have hr : r ^ 2 = 25 + 82 * β - 71 * β ^ 2 := Real.sq_sqrt hd
  field_simp; linear_combination 324 * hr

/-- Quadratic identity satisfied by `s5Exact β` for `|β| ≤ 1 / 10`. -/
theorem s5Exact_quad {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    18 * (1 - β) * (s5Exact β) ^ 2 + 3 * s5Exact β - (1 + β) = 0 := by
  have hd : 0 ≤ 9 - 8 * β ^ 2 := by linarith [disc56_nonneg hβ]
  have h1m : 1 - β ≠ 0 := by linarith [(small_beta_bounds hβ).1]
  rw [s5Exact_apply]; set r := Real.sqrt (9 - 8 * β ^ 2)
  have hr : r ^ 2 = 9 - 8 * β ^ 2 := Real.sq_sqrt hd
  field_simp; linear_combination 18 * hr

/-- Quadratic identity satisfied by `s6Exact β` for `|β| ≤ 1 / 10`. -/
theorem s6Exact_quad {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    18 * (1 - β) * (s6Exact β) ^ 2 + 3 * s6Exact β - (1 + β) = 0 := by
  have hd : 0 ≤ 9 - 8 * β ^ 2 := by linarith [disc56_nonneg hβ]
  have h1m : 1 - β ≠ 0 := by linarith [(small_beta_bounds hβ).1]
  rw [s6Exact_apply]; set r := Real.sqrt (9 - 8 * β ^ 2)
  have hr : r ^ 2 = 9 - 8 * β ^ 2 := Real.sq_sqrt hd
  field_simp; linear_combination 18 * hr

/-- Quadratic identity satisfied by `s7Exact β` for `|β| ≤ 1 / 10`. -/
theorem s7Exact_quad {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    18 * (1 + β - 4 * β ^ 2) * (s7Exact β) ^ 2 +
      3 * (1 - 2 * β - 3 * β ^ 2) * s7Exact β - (1 + 7 * β + 10 * β ^ 2) = 0 := by
  have hd : 0 ≤ disc78 β := by linarith [disc78_nonneg hβ]
  rw [s7Exact_apply]; set D := 1 + β - 4 * β ^ 2
  have hD : D ≠ 0 := by linarith [(small_beta_bounds hβ).2.2.2]
  set r := Real.sqrt (disc78 β)
  have hr : r ^ 2 = 9 + 60 * β + 102 * β ^ 2 - 132 * β ^ 3 - 311 * β ^ 4 := by
    rw [← disc78_apply]; exact Real.sq_sqrt hd
  field_simp; linear_combination 162 * hr

/-- Quadratic identity satisfied by `s8Exact β` for `|β| ≤ 1 / 10`. -/
theorem s8Exact_quad {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    18 * (1 + β - 4 * β ^ 2) * (s8Exact β) ^ 2 +
      3 * (1 - 2 * β - 3 * β ^ 2) * s8Exact β - (1 + 7 * β + 10 * β ^ 2) = 0 := by
  have hd : 0 ≤ disc78 β := by linarith [disc78_nonneg hβ]
  rw [s8Exact_apply]; set D := 1 + β - 4 * β ^ 2
  have hD : D ≠ 0 := by linarith [(small_beta_bounds hβ).2.2.2]
  set r := Real.sqrt (disc78 β)
  have hr : r ^ 2 = 9 + 60 * β + 102 * β ^ 2 - 132 * β ^ 3 - 311 * β ^ 4 := by
    rw [← disc78_apply]; exact Real.sq_sqrt hd
  field_simp; linear_combination 162 * hr

private lemma szekeresGUPField_vac_eq {β S : ℝ} (h2 : 1 + 2 * β ≠ 0) :
    szekeresGUPField β ![0, S, vacuumAOfS β S] =
      ![0, 0, S * (18 * (1 - β) * S ^ 2 + 3 * S - (1 + β)) *
        (36 * (1 - β) * S ^ 2 - 9 * (1 + β) * S - (1 + 5 * β)) / (9 * (1 + 2 * β))] := by
  rw [funext_iff]
  exact forall_fin3 (by simp) (by simp; field_simp; ring) (by simp; field_simp; ring)

private lemma szekeresGUPField_nonVac_eq {β S : ℝ} (h1 : 1 + β ≠ 0) (h2 : 1 + 2 * β ≠ 0) :
    szekeresGUPField β ![nonVacuumOmOfS β S, S, nonVacuumAOfS β S] =
      ![0, 0, S * (18 * (1 + β - 4 * β ^ 2) * S ^ 2 +
        3 * (1 - 2 * β - 3 * β ^ 2) * S - (1 + 7 * β + 10 * β ^ 2)) / (6 * (1 + 2 * β))] := by
  have h2' : 1 + β * 2 ≠ 0 := fun h ↦ h2 (by linarith)
  rw [funext_iff]
  refine forall_fin3 ?_ ?_ ?_
  · simp only [szekeresGUPField_zero, nonVacuumOmOfS_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [h1]; ring
  · simp only [szekeresGUPField_one, nonVacuumAOfS_eq h1, nonVacuumOmOfS_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [h1, h2, h2']; ring
  · simp only [szekeresGUPField_two, nonVacuumAOfS_eq h1, nonVacuumOmOfS_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [h1, h2, h2']; ring

/-- Exact stationarity of `P₂Exact β` for `β ≠ -1`. -/
theorem szekeresGUPField_P2Exact {β : ℝ} (hβ : β ≠ -1) :
    szekeresGUPField β (P2Exact β) = 0 := by
  have h1 : 1 + β ≠ 0 := by intro h; apply hβ; linarith
  rw [funext_iff]; exact forall_fin3 (by simp; field_simp; ring) (by simp) (by simp)

/-- Exact stationarity of `P₃Exact β` for `|β| ≤ 1 / 10`. -/
theorem szekeresGUPField_P3Exact {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    szekeresGUPField β (P3Exact β) = 0 := by
  have h2 : 1 + 2 * β ≠ 0 := by linarith [(small_beta_bounds hβ).2.2.1]
  rw [P3Exact_apply, szekeresGUPField_vac_eq h2, s3Exact_quad hβ]; simp

/-- Exact stationarity of `P₄Exact β` for `|β| ≤ 1 / 10`. -/
theorem szekeresGUPField_P4Exact {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    szekeresGUPField β (P4Exact β) = 0 := by
  have h2 : 1 + 2 * β ≠ 0 := by linarith [(small_beta_bounds hβ).2.2.1]
  rw [P4Exact_apply, szekeresGUPField_vac_eq h2, s4Exact_quad hβ]; simp

/-- Exact stationarity of `P₅Exact β` for `|β| ≤ 1 / 10`. -/
theorem szekeresGUPField_P5Exact {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    szekeresGUPField β (P5Exact β) = 0 := by
  rw [funext_iff]; refine forall_fin3 (by simp) ?_ (by simp)
  simp only [Pi.zero_apply, P5Exact_apply, szekeresGUPField_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linear_combination (1 / 3) * s5Exact β * s5Exact_quad hβ

/-- Exact stationarity of `P₆Exact β` for `|β| ≤ 1 / 10`. -/
theorem szekeresGUPField_P6Exact {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    szekeresGUPField β (P6Exact β) = 0 := by
  rw [funext_iff]; refine forall_fin3 (by simp) ?_ (by simp)
  simp only [Pi.zero_apply, P6Exact_apply, szekeresGUPField_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linear_combination (1 / 3) * s6Exact β * s6Exact_quad hβ

/-- Exact stationarity of `P₇Exact β` for `|β| ≤ 1 / 10`. -/
theorem szekeresGUPField_P7Exact {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    szekeresGUPField β (P7Exact β) = 0 := by
  have h1 : 1 + β ≠ 0 := by linarith [(small_beta_bounds hβ).2.1]
  have h2 : 1 + 2 * β ≠ 0 := by linarith [(small_beta_bounds hβ).2.2.1]
  rw [P7Exact_apply, szekeresGUPField_nonVac_eq h1 h2, s7Exact_quad hβ]; simp

/-- Exact stationarity of `P₈Exact β` for `|β| ≤ 1 / 10`. -/
theorem szekeresGUPField_P8Exact {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    szekeresGUPField β (P8Exact β) = 0 := by
  have h1 : 1 + β ≠ 0 := by linarith [(small_beta_bounds hβ).2.1]
  have h2 : 1 + 2 * β ≠ 0 := by linarith [(small_beta_bounds hβ).2.2.1]
  rw [P8Exact_apply, szekeresGUPField_nonVac_eq h1 h2, s8Exact_quad hβ]; simp

private lemma abs_sqrt34_sub_le {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    |Real.sqrt (25 + 82 * β - 71 * β ^ 2) - (5 + 41 / 5 * β)| ≤ 18 * β ^ 2 := by
  have hd := disc34_nonneg hβ
  have hsqrt : 4 ≤ Real.sqrt (25 + 82 * β - 71 * β ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have he := abs_sq_quad_tenth hβ
    (show (25 + 82 * β - 71 * β ^ 2) - (5 + 41 / 5 * β) ^ 2 =
      β ^ 2 * (-3456 / 25 + 0 * β + 0 * β ^ 2) by ring)
    (M := 139) (by norm_num)
  exact (abs_sqrt_sub_le (by linarith) (by norm_num : (0 : ℝ) < 8) (by linarith) he).trans
    (by linarith [sq_nonneg β])

private lemma abs_sqrt56_sub_le {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    |Real.sqrt (9 - 8 * β ^ 2) - 3| ≤ 3 * β ^ 2 := by
  have hd := disc56_nonneg hβ
  have he : |(9 - 8 * β ^ 2) - 3 ^ 2| ≤ 8 * β ^ 2 := by
    rw [show (9 - 8 * β ^ 2) - 3 ^ 2 = -(8 * β ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
  exact (abs_sqrt_sub_le (by linarith) (by norm_num : (0 : ℝ) < 3)
    (by linarith [Real.sqrt_nonneg (9 - 8 * β ^ 2)]) he).trans (by linarith [sq_nonneg β])

private lemma abs_sqrt78_sub_le {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    |Real.sqrt (disc78 β) - (3 + 10 * β)| ≤ 5 * β ^ 2 := by
  have hd := disc78_nonneg hβ
  have hsqrt : 2 ≤ Real.sqrt (disc78 β) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have he := abs_sq_quad_tenth hβ
    (show disc78 β - (3 + 10 * β) ^ 2 = β ^ 2 * (2 + (-132) * β + (-311) * β ^ 2) by
      rw [disc78_apply]; ring)
    (M := 19) (by norm_num)
  exact (abs_sqrt_sub_le (by linarith) (by norm_num : (0 : ℝ) < 4) (by linarith) he).trans
    (by linarith [sq_nonneg β])

private lemma abs_s7Exact_sub {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    |s7Exact β - (1 / 6 + 5 / 6 * β)| ≤ β ^ 2 := by
  have hb := (small_beta_bounds hβ).2.2.2
  rw [s7Exact_apply]; set D := 1 + β - 4 * β ^ 2; have hD : D ≠ 0 := by linarith
  have hrel : (-3 * (1 - 2 * β - 3 * β ^ 2) + 3 * Real.sqrt (disc78 β)) / (36 * D) -
      (1 / 6 + 5 / 6 * β) =
      (3 * (Real.sqrt (disc78 β) - (3 + 10 * β)) + (3 * β ^ 2 + 120 * β ^ 3)) / (36 * D) := by
    field_simp; dsimp [D]; ring
  have h3 := abs_sq_quad_tenth hβ (show 3 * β ^ 2 + 120 * β ^ 3 = β ^ 2 * (3 + 120 * β + 0 * β ^ 2)
    by ring) (M := 15) (by norm_num)
  have hr := abs_sqrt78_sub_le hβ
  have hnum : |3 * (Real.sqrt (disc78 β) - (3 + 10 * β)) + (3 * β ^ 2 + 120 * β ^ 3)| ≤
      30 * β ^ 2 := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  rw [hrel]
  exact abs_div_le_of_bounds (by norm_num : (0 : ℝ) < 30) (by linarith) hnum
    (by linarith [sq_nonneg β])

private lemma norm_vac_sub_le {β s sa a : ℝ} (hβ : |β| ≤ 1 / 10)
    (hs : |s - sa| ≤ 2 * β ^ 2) (hsa : |sa| ≤ 1 / 2) (ha0 : |vacuumAOfS β sa - a| ≤ β ^ 2) :
    ‖![0, s, vacuumAOfS β s] - ![0, sa, a]‖ ≤ 61 * β ^ 2 := by
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  have hse : |s| ≤ 1 := by
    obtain ⟨_, _⟩ := abs_le.mp hs
    obtain ⟨_, _⟩ := abs_le.mp hsa
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hlip := abs_vacuumAOfS_sub hβ hse (le_trans hsa (by norm_num))
  refine pi_norm_fin3_le (by positivity)
    (by simp only [Pi.sub_apply, Matrix.cons_val_zero, sub_self, abs_zero]; positivity)
    (by change |s - sa| ≤ _; linarith [sq_nonneg β])
    (by change |vacuumAOfS β s - a| ≤ _
        exact (abs_sub_le _ (vacuumAOfS β sa) _).trans (by linarith))

/-- Approximation bound `‖P₂Exact β - P₂ β‖ ≤ 5 * β²` for `|β| ≤ 1 / 10`. -/
theorem norm_P2Exact_sub_P2 {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    ‖P2Exact β - P2 β‖ ≤ 5 * β ^ 2 := by
  have h1 := (small_beta_bounds hβ).2.1
  have hne : 1 + β ≠ 0 := by linarith
  refine pi_norm_fin3_le (by positivity) ?_
    (by simp only [Pi.sub_apply, P2Exact_apply, P2_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, sub_self, abs_zero]; positivity)
    (by simp only [Pi.sub_apply, P2Exact_apply, P2_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, sub_self, abs_zero]; positivity)
  rw [Pi.sub_apply, P2Exact_apply, P2_apply]
  change |(1 + 5 * β) / (1 + β) - (1 + 4 * β)| ≤ 5 * β ^ 2
  exact abs_div_sq_quad_tenth hβ (by norm_num : (0 : ℝ) < 9 / 10) h1
    (b_den := 1 + β) (a := -4) (b := 0) (c := 0)
    (by field_simp; ring) (M := 4) (by norm_num) (by norm_num)

/-- Approximation bound `‖P₃Exact β - P₃ β‖ ≤ 61 * β²` for `|β| ≤ 1 / 10`. -/
theorem norm_P3Exact_sub_P3 {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    ‖P3Exact β - P3 β‖ ≤ 61 * β ^ 2 := by
  have hb := (small_beta_bounds hβ).1; have hb2 := (small_beta_bounds hβ).2.2.1
  have h1m : 1 - β ≠ 0 := by linarith
  have hs : |s3Exact β - (1 / 3 + 4 / 5 * β)| ≤ 2 * β ^ 2 := by
    rw [s3Exact_apply]; set r := Real.sqrt (25 + 82 * β - 71 * β ^ 2)
    have hrel : (9 * (1 + β) + 3 * r) / (72 * (1 - β)) - (1 / 3 + 4 / 5 * β) =
        (3 * (r - (5 + 41 / 5 * β)) + 288 / 5 * β ^ 2) / (72 * (1 - β)) := by field_simp; ring
    have hr := abs_sqrt34_sub_le hβ
    have hnum : |3 * (r - (5 + 41 / 5 * β)) + 288 / 5 * β ^ 2| ≤ 112 * β ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (by positivity : 0 ≤ 288 / 5 * β ^ 2)]
      linarith [sq_nonneg β]
    rw [hrel]
    exact abs_div_le_of_bounds (by norm_num : (0 : ℝ) < 64) (by linarith) hnum
      (by linarith [sq_nonneg β])
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsa : |1 / 3 + 4 / 5 * β| ≤ 1 / 2 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have ha0 : |vacuumAOfS β (1 / 3 + 4 / 5 * β) - (2 / 9 + 49 / 45 * β)| ≤ β ^ 2 := by
    simp only [vacuumAOfS_apply]; set d2 := 1 + 2 * β; have hd2 : d2 ≠ 0 := by linarith
    rw [← one_mul (β ^ 2)]
    exact abs_div_sq_quad_tenth (C := 1) hβ (by norm_num : (0 : ℝ) < 1800) (by linarith)
      (b_den := 2250 * d2) (a := 980) (b := -1728) (c := -6912)
      (by field_simp [hd2]; ring) (M := 1250) (by norm_num) (by norm_num)
  rw [P3Exact_apply, P3_apply]; exact norm_vac_sub_le hβ hs hsa ha0

/-- Approximation bound `‖P₄Exact β - P₄ β‖ ≤ 61 * β²` for `|β| ≤ 1 / 10`. -/
theorem norm_P4Exact_sub_P4 {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    ‖P4Exact β - P4 β‖ ≤ 61 * β ^ 2 := by
  have hb := (small_beta_bounds hβ).1; have hb2 := (small_beta_bounds hβ).2.2.1
  have h1m : 1 - β ≠ 0 := by linarith
  have hs : |s4Exact β - -(1 / 12 + 3 / 10 * β)| ≤ 2 * β ^ 2 := by
    rw [s4Exact_apply]; set r := Real.sqrt (25 + 82 * β - 71 * β ^ 2)
    have hrel : (9 * (1 + β) - 3 * r) / (72 * (1 - β)) - -(1 / 12 + 3 / 10 * β) =
        (-3 * (r - (5 + 41 / 5 * β)) - 108 / 5 * β ^ 2) / (72 * (1 - β)) := by field_simp; ring
    have hr := abs_sqrt34_sub_le hβ
    have hnum : |-3 * (r - (5 + 41 / 5 * β)) - 108 / 5 * β ^ 2| ≤ 76 * β ^ 2 := by
      rw [sub_eq_add_neg]; refine (abs_add_le _ _).trans ?_
      rw [abs_neg, show (-3 : ℝ) * (r - (5 + 41 / 5 * β)) = -(3 * (r - (5 + 41 / 5 * β))) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num),
        abs_of_nonneg (by positivity : 0 ≤ 108 / 5 * β ^ 2)]
      linarith [sq_nonneg β]
    rw [hrel]
    exact abs_div_le_of_bounds (by norm_num : (0 : ℝ) < 64) (by linarith) hnum
      (by linarith [sq_nonneg β])
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsa : |-(1 / 12 + 3 / 10 * β)| ≤ 1 / 2 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have ha0 : |vacuumAOfS β (-(1 / 12 + 3 / 10 * β)) - (1 / 32 + 13 / 160 * β)| ≤ β ^ 2 := by
    simp only [vacuumAOfS_apply]; set d2 := 1 + 2 * β; have hd2 : d2 ≠ 0 := by linarith
    rw [← one_mul (β ^ 2)]
    exact abs_div_sq_quad_tenth (C := 1) hβ (by norm_num : (0 : ℝ) < 800) (by linarith)
      (b_den := 1000 * d2) (a := -70) (b := -27) (c := 162)
      (by field_simp [hd2]; ring) (M := 75) (by norm_num) (by norm_num)
  rw [P4Exact_apply, P4_apply]; exact norm_vac_sub_le hβ hs hsa ha0

/-- Approximation bound `‖P₅Exact β - P₅ β‖ ≤ β²` for `|β| ≤ 1 / 10`. -/
theorem norm_P5Exact_sub_P5 {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    ‖P5Exact β - P5 β‖ ≤ β ^ 2 := by
  have hb := (small_beta_bounds hβ).1; have h1m : 1 - β ≠ 0 := by linarith
  refine pi_norm_fin3_le (by positivity)
    (by simp only [Pi.sub_apply, P5Exact_apply, P5_apply, Matrix.cons_val_zero,
      sub_self, abs_zero]; positivity)
    ?_
    (by simp only [Pi.sub_apply, P5Exact_apply, P5_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, sub_self, abs_zero]; positivity)
  rw [Pi.sub_apply, P5Exact_apply, P5_apply]; change |s5Exact β - -(1 + β) / 3| ≤ β ^ 2
  rw [s5Exact_apply]; set r := Real.sqrt (9 - 8 * β ^ 2)
  have hrel : (-1 - r) / (12 * (1 - β)) - -(1 + β) / 3 =
      (-(r - 3) - 4 * β ^ 2) / (12 * (1 - β)) := by field_simp; ring
  have hr := abs_sqrt56_sub_le hβ
  have hnum : |-(r - 3) - 4 * β ^ 2| ≤ 7 * β ^ 2 := by
    rw [sub_eq_add_neg]; refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 4 * β ^ 2)]; linarith
  rw [hrel]
  exact abs_div_le_of_bounds (by norm_num : (0 : ℝ) < 10) (by linarith) hnum
    (by linarith [sq_nonneg β])

/-- Approximation bound `‖P₆Exact β - P₆ β‖ ≤ β²` for `|β| ≤ 1 / 10`. -/
theorem norm_P6Exact_sub_P6 {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    ‖P6Exact β - P6 β‖ ≤ β ^ 2 := by
  have hb := (small_beta_bounds hβ).1; have h1m : 1 - β ≠ 0 := by linarith
  refine pi_norm_fin3_le (by positivity)
    (by simp only [Pi.sub_apply, P6Exact_apply, P6_apply, Matrix.cons_val_zero,
      sub_self, abs_zero]; positivity)
    ?_
    (by simp only [Pi.sub_apply, P6Exact_apply, P6_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, sub_self, abs_zero]; positivity)
  rw [Pi.sub_apply, P6Exact_apply, P6_apply]; change |s6Exact β - (1 + β) / 6| ≤ β ^ 2
  rw [s6Exact_apply]; set r := Real.sqrt (9 - 8 * β ^ 2)
  have hrel : (-1 + r) / (12 * (1 - β)) - (1 + β) / 6 =
      ((r - 3) + 2 * β ^ 2) / (12 * (1 - β)) := by field_simp; ring
  have hr := abs_sqrt56_sub_le hβ
  have hnum : |(r - 3) + 2 * β ^ 2| ≤ 5 * β ^ 2 := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg (by positivity : 0 ≤ 2 * β ^ 2)]; linarith
  rw [hrel]
  exact abs_div_le_of_bounds (by norm_num : (0 : ℝ) < 10) (by linarith) hnum
    (by linarith [sq_nonneg β])

/-- Componentwise bound `|P₇Exact β 0 - P₇ β 0| ≤ 79 / 2 * β²` for `|β| ≤ 1 / 10`. -/
theorem abs_P7Exact_zero_sub_P7_zero {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    |P7Exact β 0 - P7 β 0| ≤ 79 / 2 * β ^ 2 := by
  have hb1 := (small_beta_bounds hβ).2.1; have h1 : 1 + β ≠ 0 := by linarith
  have hs := abs_s7Exact_sub hβ; obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  have hsa : |1 / 6 + 5 / 6 * β| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hse : |s7Exact β| ≤ 1 := by
    obtain ⟨_, _⟩ := abs_le.mp hs; obtain ⟨_, _⟩ := abs_le.mp hsa
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hlip := abs_nonVacuumOmOfS_sub hβ hse hsa
  have hdiff1 : |nonVacuumOmOfS β (s7Exact β) - nonVacuumOmOfS β (1 / 6 + 5 / 6 * β)| ≤
      49 / 2 * β ^ 2 := by
    have hsum : |s7Exact β + (1 / 6 + 5 / 6 * β)| ≤ 11 / 20 := by
      obtain ⟨_, _⟩ := abs_le.mp hs; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have heq : nonVacuumOmOfS β (s7Exact β) - nonVacuumOmOfS β (1 / 6 + 5 / 6 * β) =
        (s7Exact β - (1 / 6 + 5 / 6 * β)) *
          (-36 * (1 - β) * (s7Exact β + (1 / 6 + 5 / 6 * β)) / (1 + β)) := by
      simp only [nonVacuumOmOfS_apply]; field_simp; ring
    have h36 : |36 * (1 - β)| ≤ 198 / 5 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hnum : |-36 * (1 - β) * (s7Exact β + (1 / 6 + 5 / 6 * β))| ≤ 1089 / 50 := by
      rw [show -36 * (1 - β) * (s7Exact β + (1 / 6 + 5 / 6 * β)) =
        -(36 * (1 - β) * (s7Exact β + (1 / 6 + 5 / 6 * β))) by ring, abs_neg, abs_mul]
      exact (mul_le_mul h36 hsum (abs_nonneg _) (by positivity)).trans (by norm_num)
    have hfac := abs_div_le_of_bounds (by norm_num : (0 : ℝ) < 9 / 10) hb1 hnum
      (by norm_num : (1089 / 50 : ℝ) / (9 / 10) ≤ 49 / 2)
    rw [heq, abs_mul, mul_comm (49 / 2 : ℝ)]
    exact mul_le_mul hs hfac (abs_nonneg _) (by positivity)
  have hdiff2 : |nonVacuumOmOfS β (1 / 6 + 5 / 6 * β) - (-4 * β)| ≤ 15 * β ^ 2 := by
    simp only [nonVacuumOmOfS_apply]
    exact abs_div_sq_quad_tenth hβ (by norm_num : (0 : ℝ) < 9 / 10) hb1
      (b_den := 1 + β) (a := -11) (b := 25) (c := 0)
      (by field_simp; ring) (M := 27 / 2) (by norm_num) (by norm_num)
  simp only [P7Exact_apply, P7_apply, Matrix.cons_val_zero]
  exact (abs_sub_le _ (nonVacuumOmOfS β (1 / 6 + 5 / 6 * β)) _).trans (by linarith)

/-- Approximation bound `‖P₇Exact β - P₇ β‖ ≤ 40 * β²` for `|β| ≤ 1 / 10`. -/
theorem norm_P7Exact_sub_P7 {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    ‖P7Exact β - P7 β‖ ≤ 40 * β ^ 2 := by
  have hb1 := (small_beta_bounds hβ).2.1; have hb2 := (small_beta_bounds hβ).2.2.1
  have h1 : 1 + β ≠ 0 := by linarith
  have hs := abs_s7Exact_sub hβ; obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  have hsa : |1 / 6 + 5 / 6 * β| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hse : |s7Exact β| ≤ 1 := by
    obtain ⟨_, _⟩ := abs_le.mp hs; obtain ⟨_, _⟩ := abs_le.mp hsa
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hlip := abs_nonVacuumAOfS_sub hβ hse hsa
  have ha0 : |nonVacuumAOfS β (1 / 6 + 5 / 6 * β) - 2 * β / 9| ≤ β ^ 2 := by
    rw [nonVacuumAOfS_eq h1]; set d2 := 1 + 2 * β; have hd2 : d2 ≠ 0 := by linarith
    rw [← one_mul (β ^ 2)]
    exact abs_div_sq_quad_tenth (C := 1) hβ (by norm_num : (0 : ℝ) < 12 / 5) (by linarith)
      (b_den := 3 * d2) (a := 2) (b := 0) (c := 0)
      (by field_simp [hd2]; ring) (M := 2) (by norm_num) (by norm_num)
  have h0 : |(P7Exact β - P7 β) 0| ≤ 40 * β ^ 2 := by
    rw [Pi.sub_apply]
    exact (abs_P7Exact_zero_sub_P7_zero hβ).trans (by linarith [sq_nonneg β])
  refine pi_norm_fin3_le (by positivity) h0 ?_ ?_
  · rw [Pi.sub_apply, P7Exact_apply, P7_apply]; change |s7Exact β - (1 / 6 + 5 / 6 * β)| ≤ _
    linarith [sq_nonneg β]
  · rw [Pi.sub_apply, P7Exact_apply, P7_apply]
    change |nonVacuumAOfS β (s7Exact β) - 2 * β / 9| ≤ _
    exact (abs_sub_le _ (nonVacuumAOfS β (1 / 6 + 5 / 6 * β)) _).trans (by linarith [sq_nonneg β])

/-- Approximation bound `‖P₈Exact β - P₈ β‖ ≤ 177 * β²` for `|β| ≤ 1 / 10`. -/
theorem norm_P8Exact_sub_P8 {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    ‖P8Exact β - P8 β‖ ≤ 177 * β ^ 2 := by
  have hb1 := (small_beta_bounds hβ).2.1; have hb2 := (small_beta_bounds hβ).2.2.1
  have hb3 := (small_beta_bounds hβ).2.2.2
  have h1 : 1 + β ≠ 0 := by linarith
  obtain ⟨_, _⟩ := abs_le.mp hβ; have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  have hs : |s8Exact β - -(1 + β) / 3| ≤ 2 * β ^ 2 := by
    rw [s8Exact_apply]; set D := 1 + β - 4 * β ^ 2; have hD : D ≠ 0 := by linarith
    set r := Real.sqrt (disc78 β)
    have hrel : (-3 * (1 - 2 * β - 3 * β ^ 2) - 3 * r) / (36 * D) - -(1 + β) / 3 =
        (-3 * (r - (3 + 10 * β)) + (-27 * β ^ 2 - 48 * β ^ 3)) / (36 * D) := by
      field_simp; dsimp [D]; ring
    have h27 := abs_sq_quad_tenth hβ (show -27 * β ^ 2 - 48 * β ^ 3 =
      β ^ 2 * (-27 + (-48) * β + 0 * β ^ 2) by ring) (M := 32) (by norm_num)
    have hr := abs_sqrt78_sub_le hβ
    have hnum : |-3 * (r - (3 + 10 * β)) + (-27 * β ^ 2 - 48 * β ^ 3)| ≤ 47 * β ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [show -3 * (r - (3 + 10 * β)) = -(3 * (r - (3 + 10 * β))) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num)]
      linarith
    rw [hrel]
    exact abs_div_le_of_bounds (by norm_num : (0 : ℝ) < 30) (by linarith) hnum
      (by linarith [sq_nonneg β])
  have hsa : |-(1 + β) / 3| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hse : |s8Exact β| ≤ 1 := by
    obtain ⟨_, _⟩ := abs_le.mp hs; obtain ⟨_, _⟩ := abs_le.mp hsa
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hlip_om := abs_nonVacuumOmOfS_sub hβ hse hsa
  have hlip_a := abs_nonVacuumAOfS_sub hβ hse hsa
  have hom0 : |nonVacuumOmOfS β (-(1 + β) / 3) - (-3 + 4 * β)| ≤ β ^ 2 := by
    simp only [nonVacuumOmOfS_apply]
    rw [← one_mul (β ^ 2)]
    exact abs_div_sq_quad_tenth (C := 1) hβ (by norm_num : (0 : ℝ) < 9 / 10) hb1
      (b_den := 1 + β) (a := 0) (b := 4) (c := 0)
      (by field_simp [h1]; ring) (M := 9 / 10) (by norm_num) (by norm_num)
  have ha0 : |nonVacuumAOfS β (-(1 + β) / 3) - (1 / 6 - 2 / 9 * β)| ≤ β ^ 2 := by
    rw [nonVacuumAOfS_eq h1]; set d2 := 1 + 2 * β; have hd2 : d2 ≠ 0 := by linarith
    rw [← one_mul (β ^ 2)]
    exact abs_div_sq_quad_tenth (C := 1) hβ (by norm_num : (0 : ℝ) < 72 / 5) (by linarith)
      (b_den := 18 * d2) (a := 7) (b := 0) (c := 0)
      (by field_simp [hd2]; ring) (M := 7) (by norm_num) (by norm_num)
  refine pi_norm_fin3_le (by positivity) ?_ ?_ ?_
  · rw [Pi.sub_apply, P8Exact_apply, P8_apply]
    change |nonVacuumOmOfS β (s8Exact β) - (-3 + 4 * β)| ≤ _
    exact (abs_sub_le _ (nonVacuumOmOfS β (-(1 + β) / 3)) _).trans (by linarith)
  · rw [Pi.sub_apply, P8Exact_apply, P8_apply]; change |s8Exact β - -(1 + β) / 3| ≤ _
    linarith [sq_nonneg β]
  · rw [Pi.sub_apply, P8Exact_apply, P8_apply]
    change |nonVacuumAOfS β (s8Exact β) - (1 / 6 - 2 / 9 * β)| ≤ _
    exact (abs_sub_le _ (nonVacuumAOfS β (-(1 + β) / 3)) _).trans (by linarith [sq_nonneg β])

/-- In the undeformed limit `β = 0`, `P₇` coincides with `P₆`. -/
theorem P7_zero_eq_P6_zero : P7 0 = P6 0 := by ext i; fin_cases i <;> simp

/-! ### Physical parameters `Ω_R`, `q̃`, discrepancy refutations, and acceptance conditions -/

/-- Exact spatial curvature parameter at `P₁`. -/
theorem omegaR_P1 (β : ℝ) : omegaR (P1 β) = -1 := by simp

/-- Exact deceleration parameter at `P₁`. -/
theorem qTildeDimless_P1 (β : ℝ) : qTildeDimless β (P1 β) = -β := by simp

/-- Cosmic acceleration at `P₁` (`q̃ < 0`) holds if and only if `0 < β`. -/
theorem P1_is_accelerating_iff (β : ℝ) : qTildeDimless β (P1 β) < 0 ↔ 0 < β := by simp

/-- Exact spatial curvature parameter at `P₂`. -/
theorem omegaR_P2 (β : ℝ) : omegaR (P2 β) = 4 * β := by simp

/-- Exact deceleration parameter at `P₂` (`O(β)` linear part plus `O(β²)` remainder). -/
theorem qTildeDimless_P2 (β : ℝ) :
    qTildeDimless β (P2 β) = (1 + 3 * β) / 2 + 2 * β ^ 2 := by simp; ring

/-- Exact spatial curvature parameter at `P₃`. -/
theorem omegaR_P3 (β : ℝ) : omegaR (P3 β) = 24 / 5 * β + 144 / 25 * β ^ 2 := by simp; ring

/-- Refutation of the misstated `Ω_R(P₃) = 8 β / 5` formula at `β = 1`. -/
theorem omegaR_P3_erratum : omegaR (P3 1) ≠ 8 / 5 * 1 := by rw [omegaR_P3]; norm_num

/-- Refutation of `Ω_R(P₃) = 8 β / 5` on `0 < |β| ≤ 1 / 10`. -/
theorem omegaR_P3_ne_paper {β : ℝ} (h0 : β ≠ 0) (h1 : |β| ≤ 1 / 10) :
    omegaR (P3 β) ≠ 8 / 5 * β := by
  rw [omegaR_P3]; intro h
  rcases mul_eq_zero.mp (by linarith : β * (16 / 5 + 144 / 25 * β) = 0) with rfl | hlin
  · exact h0 rfl
  · obtain ⟨_, _⟩ := abs_le.mp h1; linarith

/-- Exact deceleration parameter at `P₃` (`O(β)` linear part plus `O(β²)` remainder). -/
theorem qTildeDimless_P3 (β : ℝ) :
    qTildeDimless β (P3 β) = 2 + 33 / 5 * β + (48 / 25 * β ^ 2 - 288 / 25 * β ^ 3) := by
  simp; ring

/-- Exact spatial curvature parameter at `P₄`. -/
theorem omegaR_P4 (β : ℝ) :
    omegaR (P4 β) = -15 / 16 + 9 / 20 * β + 81 / 100 * β ^ 2 := by simp; ring

/-- Refutation of the misstated constant and linear terms in `Ω_R(P₄) = -5 / 16 + 3 β / 20`. -/
theorem omegaR_P4_erratum : omegaR (P4 0) = -15 / 16 ∧ omegaR (P4 0) ≠ -5 / 16 := by
  rw [omegaR_P4]; norm_num

/-- Refutation of `Ω_R(P₄) = -5 / 16 + 3 β / 20` on `|β| ≤ 1 / 10`. -/
theorem omegaR_P4_ne_paper {β : ℝ} (h1 : |β| ≤ 1 / 10) :
    omegaR (P4 β) ≠ -5 / 16 + 3 / 20 * β := by
  rw [omegaR_P4]
  obtain ⟨_, _⟩ := abs_le.mp h1
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  intro h; linarith

/-- Exact deceleration parameter at `P₄` (`O(β)` linear part plus `O(β²)` remainder). -/
theorem qTildeDimless_P4 (β : ℝ) :
    qTildeDimless β (P4 β) = (5 - 9 * β) / 40 + (18 / 25 * β ^ 2 - 81 / 50 * β ^ 3) := by
  simp; ring

/-- Exact spatial curvature parameter at `P₅`. -/
theorem omegaR_P5 (β : ℝ) : omegaR (P5 β) = 2 * β + β ^ 2 := by simp; ring

/-- Exact deceleration parameter at `P₅` (`O(β)` linear part plus `O(β²)` remainder). -/
theorem qTildeDimless_P5 (β : ℝ) :
    qTildeDimless β (P5 β) = 2 + β + (-2 * β ^ 2 - 2 * β ^ 3) := by simp; ring

/-- Exact spatial curvature parameter at `P₆`. -/
theorem omegaR_P6 (β : ℝ) : omegaR (P6 β) = -3 / 4 + β / 2 + β ^ 2 / 4 := by simp; ring

/-- Exact deceleration parameter at `P₆` (`O(β)` linear part plus `O(β²)` remainder). -/
theorem qTildeDimless_P6 (β : ℝ) :
    qTildeDimless β (P6 β) = (1 - β) / 2 + (-β ^ 2 / 2 - β ^ 3 / 2) := by simp; ring

/-- Exact spatial curvature parameter at `P₇`. -/
theorem omegaR_P7 (β : ℝ) : omegaR (P7 β) = -3 / 4 - 3 / 2 * β + 25 / 4 * β ^ 2 := by
  simp; ring

/-- Exact deceleration parameter at `P₇` (`O(β)` linear part plus `O(β²)` remainder). -/
theorem qTildeDimless_P7 (β : ℝ) :
    qTildeDimless β (P7 β) = (1 + 3 * β) / 2 + (11 / 2 * β ^ 2 - 25 / 2 * β ^ 3) := by
  simp; ring

/-- Exact spatial curvature parameter at `P₈`. -/
theorem omegaR_P8 (β : ℝ) : omegaR (P8 β) = -3 + 6 * β + β ^ 2 := by simp; ring

/-- Exact deceleration parameter at `P₈` (`O(β)` linear part plus `O(β²)` remainder). -/
theorem qTildeDimless_P8 (β : ℝ) :
    qTildeDimless β (P8 β) = (1 + 3 * β) / 2 - 2 * β ^ 3 := by simp; ring

/-- Stationary point `P₇` is physically accepted (`Ω_m > 0`) if and only if `β < 0`. -/
theorem P7_physically_accepted_iff (β : ℝ) : 0 < P7 β 0 ↔ β < 0 := by
  simp only [P7_apply, Matrix.cons_val_zero]; constructor <;> intro h <;> linarith

/-- Exact stationary point `P₇Exact` is physically accepted (`Ω_m > 0`) on `|β| ≤ 1 / 10`
if and only if `β < 0`. -/
theorem P7Exact_physically_accepted_iff {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    0 < P7Exact β 0 ↔ β < 0 := by
  have herr := abs_P7Exact_zero_sub_P7_zero hβ
  simp only [P7_apply, Matrix.cons_val_zero] at herr
  obtain ⟨_, _⟩ := abs_le.mp herr; obtain ⟨_, _⟩ := abs_le.mp hβ
  constructor
  · intro hpos; by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · linarith
    · have hbd : 0 < β * (4 - 79 / 2 * β) := mul_pos hgt (by linarith); linarith
  · intro hneg
    have hbd : 0 < (-β) * (4 + 79 / 2 * β) := mul_pos (neg_pos.mpr hneg) (by linarith); linarith

/-- Stationary point `P₈` is non-physical (`Ω_m < 0`) for `|β| ≤ 1 / 2`. -/
theorem P8_non_physical {β : ℝ} (hβ : |β| ≤ 1 / 2) : P8 β 0 < 0 := by
  simp only [P8_apply, Matrix.cons_val_zero]; linarith [(abs_le.mp hβ).2]

/-- Exact stationary point `P₈Exact` is non-physical (`Ω_m < 0`) for `|β| ≤ 1 / 10`. -/
theorem P8Exact_non_physical {β : ℝ} (hβ : |β| ≤ 1 / 10) : P8Exact β 0 < 0 := by
  have hnorm := norm_P8Exact_sub_P8 hβ
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hnorm
  have h0 := hnorm 0
  simp only [Pi.sub_apply, P8_apply, Matrix.cons_val_zero, Real.norm_eq_abs] at h0
  obtain ⟨_, _⟩ := abs_le.mp hβ; have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  linarith [(abs_le.mp h0).2]

/-! ### Fréchet differentiability and Jacobian of `szekeresGUPField` -/

/-- `szekeresGUPField β` is Fréchet differentiable everywhere with derivative given by
`(szekeresGUPJacobian β x).toLin'.toContinuousLinearMap`. -/
theorem szekeresGUPField_hasFDerivAt (β : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (szekeresGUPField β)
      (szekeresGUPJacobian β x).toLin'.toContinuousLinearMap x := by
  have hx0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) (ContinuousLinearMap.proj (R := ℝ) 0) x :=
    hasFDerivAt_apply 0 x
  have hx1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) (ContinuousLinearMap.proj (R := ℝ) 1) x :=
    hasFDerivAt_apply 1 x
  have hx2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) (ContinuousLinearMap.proj (R := ℝ) 2) x :=
    hasFDerivAt_apply 2 x
  have hc (c : ℝ) : HasFDerivAt (fun _ : Fin 3 → ℝ ↦ c) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_const c x
  have hpi : HasFDerivAt (fun y i ↦ szekeresGUPField β y i)
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj i ∘L
          (szekeresGUPJacobian β x).toLin'.toContinuousLinearMap) x := by
    refine hasFDerivAt_pi.mpr (forall_fin3 ?_ ?_ ?_)
    · have h1 :=
        (hx0.mul ((((hx1.pow 2).const_mul 36).add hx0).sub (hc 1))).const_mul (1 / 3 : ℝ)
      have h2 :=
        ((hx0.mul ((hx0.sub (hc 5)).sub ((hx1.pow 2).const_mul 36))).const_mul β).const_mul
          (1 / 3 : ℝ)
      convert h1.add h2 using 1
      · funext y
        simp only [szekeresGUPField_zero, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
      · ext v
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          add_apply, sub_apply, smul_apply, zero_apply, Pi.add_apply, Pi.sub_apply,
          smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
          szekeresGUPJacobian_apply]
        ring
    · have h61 := (hx1.const_mul 6).mul ((hc 1).add (hx1.const_mul 6))
      have h1 := ((hx1.mul ((hx0.sub (hc 2)).add h61)).const_mul (1 / 6 : ℝ)).sub hx2
      have h2 := ((hx1.mul ((hx0.sub (hc 2)).sub ((hx1.pow 2).const_mul 36))).sub
        (hx2.const_mul 12)).const_mul (β / 6)
      convert h1.add h2 using 1
      · funext y
        simp only [szekeresGUPField_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
      · ext v
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          add_apply, sub_apply, smul_apply, zero_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
          smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
          szekeresGUPJacobian_apply]
        ring
    · have h91 := (hx1.const_mul 9).mul ((hx1.const_mul 4).sub (hc 1))
      have h92 := (hx1.const_mul 9).mul ((hc 1).add (hx1.const_mul 4))
      have h1 := ((((hx2.const_mul 2).mul ((h91.add hx0).sub (hc 1))).sub
        (hx1.mul hx0)).const_mul (1 / 6 : ℝ))
      have h2 := (((((hx2.const_mul 2).mul (((hc 5).add h92).sub hx0)).add
        (hx1.mul hx0)).const_mul (β / 6)))
      convert h1.sub h2 using 1
      · funext y
        simp only [szekeresGUPField_two, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
      · ext v
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          add_apply, sub_apply, smul_apply, zero_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
          smul_eq_mul, szekeresGUPJacobian_apply]
        ring
  convert hpi using 1
  ext v i
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- `szekeresGUPField β` is globally differentiable on `Fin 3 → ℝ`. -/
theorem differentiable_szekeresGUPField (β : ℝ) : Differentiable ℝ (szekeresGUPField β) :=
  fun x ↦ (szekeresGUPField_hasFDerivAt β x).differentiableAt

/-- The Fréchet derivative `fderiv ℝ (szekeresGUPField β) x` equals
`(szekeresGUPJacobian β x).toLin'.toContinuousLinearMap`. -/
theorem fderiv_szekeresGUPField (β : ℝ) (x : Fin 3 → ℝ) :
    fderiv ℝ (szekeresGUPField β) x = (szekeresGUPJacobian β x).toLin'.toContinuousLinearMap :=
  (szekeresGUPField_hasFDerivAt β x).fderiv

end Papers.arxiv_2502_11189
