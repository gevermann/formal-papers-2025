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
# Linear Stability Analysis of Stationary Points `P₅` and `P₆`

Characteristic polynomials, exact and asymptotic eigenvalue classifications, unstable-subspace
and saddle proofs, and erratum refutation for the vacuum `(0, S, 0)` stationary points `P₅`,
`P₅Exact`, `P₆`, and `P₆Exact` of `szekeresGUPField` (`arXiv:2502.11189v1`), proved under
standard Lean axioms.

## Main declarations

* `charpoly_vac_zero_S`, `hasEigenvalue_vac_zero_S_iff`: exact three-linear factorization and
  eigenvalue characterization at any vacuum `(0, S, 0)` state.
* `charpoly_P5`, `charpoly_P5_lin`, `hasEigenvalue_P5_iff`, `eigenvalues_P5_source`,
  `unstableSubspace_P5_eq_top`, `P5_not_saddle_erratum`, `eigenvalues_P5Exact_source`:
  source classification of `P₅`/`P₅Exact` and refutation of the `P₅` saddle claim.
* `charpoly_P6`, `charpoly_P6_lin`, `hasEigenvalue_P6_iff`, `hasEigenvalue_P6_zero`,
  `eigenvalues_P6_saddle`, `eigenvalues_P6Exact_saddle`: non-hyperbolic zero eigenvalue at
  `β = 0` and hyperbolic saddle classification of `P₆` and `P₆Exact` for `β ≠ 0`.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_11189

/-! ### Private algebraic, ODE, and sign-bound helpers -/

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
  have h2 := abs_mul_pow_le hβ c2 2
  have h3 := abs_mul_pow_le hβ c3 3
  have h4 := abs_mul_pow_le hβ c4 4
  exact (abs_add_le _ _).trans (by
    linarith [abs_add_le (c1 * β + c2 * β ^ 2) (c3 * β ^ 3), abs_add_le (c1 * β) (c2 * β ^ 2)])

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

private def coupledExp (α γ u₀ w₀ s : ℝ) : ℝ :=
  if α = γ then (u₀ + w₀ * s) * Real.exp (γ * s)
  else u₀ * Real.exp (γ * s) + (w₀ / (α - γ)) * (Real.exp (α * s) - Real.exp (γ * s))

private lemma coupledExp_zero (α γ u₀ w₀ : ℝ) : coupledExp α γ u₀ w₀ 0 = u₀ := by
  rw [coupledExp]; split_ifs <;> simp

private lemma hasDerivAt_exp_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (Real.exp (r * t) * r) t := by
  simpa using ((hasDerivAt_id t).const_mul r).exp

private lemma hasDerivAt_coupledExp (α γ u₀ w₀ t : ℝ) :
    HasDerivAt (coupledExp α γ u₀ w₀)
      (γ * coupledExp α γ u₀ w₀ t + w₀ * Real.exp (α * t)) t := by
  by_cases h : α = γ
  · subst h
    have hl : HasDerivAt (fun s : ℝ ↦ u₀ + w₀ * s) w₀ t := by
      simpa using ((hasDerivAt_id t).const_mul w₀).const_add u₀
    refine ((hl.mul (hasDerivAt_exp_mul α t)).congr_of_eventuallyEq (.of_forall fun s ↦ ?_))
      |>.congr_deriv ?_
    · simp [coupledExp]
    · simp only [coupledExp, ↓reduceIte]; ring
  · have hd := ((hasDerivAt_exp_mul γ t).const_mul u₀).add
      (((hasDerivAt_exp_mul α t).sub (hasDerivAt_exp_mul γ t)).const_mul (w₀ / (α - γ)))
    refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [coupledExp, h]
    · have hne : α - γ ≠ 0 := sub_ne_zero.mpr h
      simp only [coupledExp, h, ↓reduceIte]; field_simp; ring

private lemma tendsto_exp_mul_atTop_nhds_zero {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun s : ℝ ↦ Real.exp (r * s)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hr)

private lemma tendsto_mul_exp_mul_atTop_nhds_zero {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun s : ℝ ↦ s * Real.exp (r * s)) Filter.atTop (nhds 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Filter.tendsto_id.const_mul_atTop (neg_pos.mpr hr))).const_mul (-r)⁻¹
  rw [mul_zero] at h1
  refine h1.congr fun s ↦ ?_
  simp only [Function.comp_apply, id_eq, pow_one, neg_mul, neg_neg]
  field_simp [hr.ne]

private lemma tendsto_coupledExp_zero {α γ : ℝ} (hα : α < 0) (hγ : γ < 0) (u₀ w₀ : ℝ) :
    Filter.Tendsto (coupledExp α γ u₀ w₀) Filter.atTop (nhds 0) := by
  by_cases h : α = γ
  · have heq : coupledExp α γ u₀ w₀ =
        fun s ↦ u₀ * Real.exp (γ * s) + w₀ * (s * Real.exp (γ * s)) := by
      funext s; rw [coupledExp]; simp only [h, ↓reduceIte]; ring
    rw [heq]
    simpa using ((tendsto_exp_mul_atTop_nhds_zero hγ).const_mul u₀).add
      ((tendsto_mul_exp_mul_atTop_nhds_zero hγ).const_mul w₀)
  · have heq : coupledExp α γ u₀ w₀ = fun s ↦
        u₀ * Real.exp (γ * s) + (w₀ / (α - γ)) * (Real.exp (α * s) - Real.exp (γ * s)) := by
      funext s; rw [coupledExp]; simp only [h, ↓reduceIte]
    rw [heq]
    simpa using ((tendsto_exp_mul_atTop_nhds_zero hγ).const_mul u₀).add
      (((tendsto_exp_mul_atTop_nhds_zero hα).sub
        (tendsto_exp_mul_atTop_nhds_zero hγ)).const_mul (w₀ / (α - γ)))

/-! ### Exact factorization at any vacuum `(0, S, 0)` stationary point -/

/-- Exact three-linear factorization of the characteristic polynomial of `szekeresGUPJacobian`
at any vacuum shear-only state `![0, S, 0]`. -/
theorem charpoly_vac_zero_S (β S : ℝ) :
    Matrix.charpoly (szekeresGUPJacobian β ![0, S, 0]) =
      (Polynomial.X - Polynomial.C ((36 * (1 - β) * S ^ 2 - (1 + 5 * β)) / 3)) *
        (Polynomial.X - Polynomial.C (18 * (1 - β) * S ^ 2 + 2 * S - (1 + β) / 3)) *
        (Polynomial.X - Polynomial.C (12 * (1 - β) * S ^ 2 - 3 * (1 + β) * S -
          (1 + 5 * β) / 3)) := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Exact real-eigenvalue characterization at any vacuum shear-only state `![0, S, 0]`. -/
theorem hasEigenvalue_vac_zero_S_iff (β S μ : ℝ) :
    Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) ![0, S, 0] : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ ↔
      μ = (36 * (1 - β) * S ^ 2 - (1 + 5 * β)) / 3 ∨
        μ = 18 * (1 - β) * S ^ 2 + 2 * S - (1 + β) / 3 ∨
        μ = 12 * (1 - β) * S ^ 2 - 3 * (1 + β) * S - (1 + 5 * β) / 3 := by
  rw [hasEigenvalue_fderiv_szekeresGUPField_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', charpoly_vac_zero_S, Polynomial.IsRoot.def]
  simp [mul_eq_zero, sub_eq_zero]
  tauto

/-! ### Stationary point `P₅ = (0, -(1+β)/3, 0)` and `P₅Exact` -/

/-- Exact characteristic polynomial factorization at `P₅`. -/
theorem charpoly_P5 (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobian β (P5 β)) =
      (Polynomial.X - Polynomial.C (1 - β / 3 - 4 / 3 * β ^ 2 - 4 / 3 * β ^ 3)) *
        (Polynomial.X - Polynomial.C (1 + β - 2 * β ^ 2 - 2 * β ^ 3)) *
        (Polynomial.X - Polynomial.C (2 + 5 / 3 * β - 1 / 3 * β ^ 2 - 4 / 3 * β ^ 3)) := by
  rw [P5_apply, charpoly_vac_zero_S]
  refine congr_arg₂ (· * ·) (congr_arg₂ (· * ·) ?_ ?_) ?_ <;>
    · congr 1; congr 1; ring

/-- Characteristic polynomial factorization of the `O(β²)`-truncated linearized Jacobian at
`P₅`. -/
theorem charpoly_P5_lin (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobianLin β ![0, -1 / 3, 0] ![0, -1 / 3, 0]) =
      (Polynomial.X - Polynomial.C (1 - β / 3)) *
        (Polynomial.X - Polynomial.C (1 + β)) *
        (Polynomial.X - Polynomial.C (2 + 5 / 3 * β)) := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Exact real-eigenvalue characterization at `P₅`. -/
theorem hasEigenvalue_P5_iff (β μ : ℝ) :
    Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P5 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ ↔
      μ = 1 - β / 3 - 4 / 3 * β ^ 2 - 4 / 3 * β ^ 3 ∨
        μ = 1 + β - 2 * β ^ 2 - 2 * β ^ 3 ∨
        μ = 2 + 5 / 3 * β - 1 / 3 * β ^ 2 - 4 / 3 * β ^ 3 := by
  rw [P5_apply, hasEigenvalue_vac_zero_S_iff]
  constructor <;> rintro (h | h | h)
  · left; linarith [show (36 * (1 - β) * (-(1 + β) / 3) ^ 2 - (1 + 5 * β)) / 3 =
      1 - β / 3 - 4 / 3 * β ^ 2 - 4 / 3 * β ^ 3 by ring]
  · right; left; linarith [show 18 * (1 - β) * (-(1 + β) / 3) ^ 2 + 2 * (-(1 + β) / 3) -
      (1 + β) / 3 = 1 + β - 2 * β ^ 2 - 2 * β ^ 3 by ring]
  · right; right; linarith [show 12 * (1 - β) * (-(1 + β) / 3) ^ 2 -
      3 * (1 + β) * (-(1 + β) / 3) - (1 + 5 * β) / 3 =
      2 + 5 / 3 * β - 1 / 3 * β ^ 2 - 4 / 3 * β ^ 3 by ring]
  · left; linarith [show (36 * (1 - β) * (-(1 + β) / 3) ^ 2 - (1 + 5 * β)) / 3 =
      1 - β / 3 - 4 / 3 * β ^ 2 - 4 / 3 * β ^ 3 by ring]
  · right; left; linarith [show 18 * (1 - β) * (-(1 + β) / 3) ^ 2 + 2 * (-(1 + β) / 3) -
      (1 + β) / 3 = 1 + β - 2 * β ^ 2 - 2 * β ^ 3 by ring]
  · right; right; linarith [show 12 * (1 - β) * (-(1 + β) / 3) ^ 2 -
      3 * (1 + β) * (-(1 + β) / 3) - (1 + 5 * β) / 3 =
      2 + 5 / 3 * β - 1 / 3 * β ^ 2 - 4 / 3 * β ^ 3 by ring]

/-- Hyperbolic source classification at `P₅`: for `|β| ≤ 1 / 10`, all real eigenvalues of
`fderiv ℝ (szekeresGUPField β) (P5 β)` are strictly positive, and the three exact eigenvalues
match `1 - β / 3`, `1 + β`, and `2 + 5 / 3 * β` up to `O(β²)`. -/
theorem eigenvalues_P5_source {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    (∀ μ : ℝ, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P5 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ → 0 < μ) ∧
    (let μ₁ := 1 - β / 3 - 4 / 3 * β ^ 2 - 4 / 3 * β ^ 3
     let μ₂ := 1 + β - 2 * β ^ 2 - 2 * β ^ 3
     let μ₃ := 2 + 5 / 3 * β - 1 / 3 * β ^ 2 - 4 / 3 * β ^ 3
     Module.End.HasEigenvalue
       (fderiv ℝ (szekeresGUPField β) (P5 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₁ ∧
     Module.End.HasEigenvalue
       (fderiv ℝ (szekeresGUPField β) (P5 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂ ∧
     Module.End.HasEigenvalue
       (fderiv ℝ (szekeresGUPField β) (P5 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃ ∧
     |μ₁ - (1 - β / 3)| ≤ 2 * β ^ 2 ∧ |μ₂ - (1 + β)| ≤ 3 * β ^ 2 ∧
       |μ₃ - (2 + 5 / 3 * β)| ≤ 2 * β ^ 2 ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ 0 < μ₃) := by
  have h1 : 0 < 1 - β / 3 - 4 / 3 * β ^ 2 - 4 / 3 * β ^ 3 :=
    poly4_pos_eq hβ 1 (-1 / 3) (-4 / 3) (-4 / 3) 0 (by ring) (by norm_num)
  have h2 : 0 < 1 + β - 2 * β ^ 2 - 2 * β ^ 3 :=
    poly4_pos_eq hβ 1 1 (-2) (-2) 0 (by ring) (by norm_num)
  have h3 : 0 < 2 + 5 / 3 * β - 1 / 3 * β ^ 2 - 4 / 3 * β ^ 3 :=
    poly4_pos_eq hβ 2 (5 / 3) (-1 / 3) (-4 / 3) 0 (by ring) (by norm_num)
  refine ⟨fun μ hμ ↦ ?_, ?_⟩
  · rcases (hasEigenvalue_P5_iff β μ).mp hμ with rfl | rfl | rfl <;> assumption
  · refine ⟨(hasEigenvalue_P5_iff β _).mpr (Or.inl rfl),
      (hasEigenvalue_P5_iff β _).mpr (Or.inr (Or.inl rfl)),
      (hasEigenvalue_P5_iff β _).mpr (Or.inr (Or.inr rfl)), ?_, ?_, ?_, h1, h2, h3⟩
    · rw [show (1 - β / 3 - 4 / 3 * β ^ 2 - 4 / 3 * β ^ 3) - (1 - β / 3) =
        (-4 / 3 : ℝ) * β ^ 2 + (-4 / 3) * β ^ 3 by ring]
      exact abs_sub_cubic_le_of_tenth hβ (by norm_num)
    · rw [show (1 + β - 2 * β ^ 2 - 2 * β ^ 3) - (1 + β) =
        (-2 : ℝ) * β ^ 2 + (-2) * β ^ 3 by ring]
      exact abs_sub_cubic_le_of_tenth hβ (by norm_num)
    · rw [show (2 + 5 / 3 * β - 1 / 3 * β ^ 2 - 4 / 3 * β ^ 3) - (2 + 5 / 3 * β) =
        (-1 / 3 : ℝ) * β ^ 2 + (-4 / 3) * β ^ 3 by ring]
      exact abs_sub_cubic_le_of_tenth hβ (by norm_num)

private lemma fderiv_P5_apply (β : ℝ) (w : Fin 3 → ℝ) :
    fderiv ℝ (szekeresGUPField β) (P5 β) w =
      ![(1 - β / 3 - 4 / 3 * β ^ 2 - 4 / 3 * β ^ 3) * w 0,
        -(1 + β) ^ 2 / 18 * w 0 + (1 + β - 2 * β ^ 2 - 2 * β ^ 3) * w 1 - (1 + 2 * β) * w 2,
        (1 + β) ^ 2 / 18 * w 0 +
          (2 + 5 / 3 * β - 1 / 3 * β ^ 2 - 4 / 3 * β ^ 3) * w 2] := by
  rw [fderiv_szekeresGUPField, funext_iff]
  refine forall_fin3 ?_ ?_ ?_ <;>
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, szekeresGUPJacobian_apply, P5_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> ring

/-- Global linear instability (`unstableSubspace = ⊤`) at `P₅` for `|β| ≤ 1 / 10`. -/
theorem unstableSubspace_P5_eq_top {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    (fderiv ℝ (szekeresGUPField β) (P5 β)).unstableSubspace = ⊤ := by
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fderiv ℝ (szekeresGUPField β) (P5 β)
  rw [← ContinuousLinearMap.stableSubspace_neg, Submodule.eq_top_iff']
  intro v
  rw [ContinuousLinearMap.mem_stableSubspace]
  let a : ℝ := -(1 - β / 3 - 4 / 3 * β ^ 2 - 4 / 3 * β ^ 3)
  let b : ℝ := -(1 + β - 2 * β ^ 2 - 2 * β ^ 3)
  let c : ℝ := -(2 + 5 / 3 * β - 1 / 3 * β ^ 2 - 4 / 3 * β ^ 3)
  let j10 : ℝ := -(1 + β) ^ 2 / 18
  let j20 : ℝ := (1 + β) ^ 2 / 18
  let j12 : ℝ := -(1 + 2 * β)
  have ha : a < 0 := neg_lt_zero.mpr (poly4_pos_eq hβ 1 (-1 / 3) (-4 / 3) (-4 / 3) 0
    (by ring) (by norm_num))
  have hb : b < 0 := neg_lt_zero.mpr (poly4_pos_eq hβ 1 1 (-2) (-2) 0 (by ring) (by norm_num))
  have hc : c < 0 := neg_lt_zero.mpr (poly4_pos_eq hβ 2 (5 / 3) (-1 / 3) (-4 / 3) 0
    (by ring) (by norm_num))
  have hac : a - c ≠ 0 := by
    have hpos : 0 < a - c := poly4_pos_eq hβ 1 2 1 0 0 (by dsimp [a, c]; ring) (by norm_num)
    exact hpos.ne'
  let k2 : ℝ := (-j20 * v 0) / (a - c)
  have hk2 : k2 * (a - c) = -j20 * v 0 := div_mul_cancel₀ _ hac
  let z2 : ℝ → ℝ := fun t ↦ (v 2 - k2) * Real.exp (c * t) + k2 * Real.exp (a * t)
  let z1 : ℝ → ℝ := fun t ↦
    coupledExp a b (v 1) (-j10 * v 0 - j12 * k2) t +
      coupledExp c b 0 (-j12 * (v 2 - k2)) t
  let z : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.exp (a * t) * v 0, z1 t, z2 t]
  have hz0 : z 0 = v := by
    ext i; fin_cases i <;> simp [z, z1, z2, coupledExp_zero]
  have hz2_deriv : ∀ t : ℝ, HasDerivAt z2 (c * z2 t - j20 * (Real.exp (a * t) * v 0)) t := by
    intro t
    refine (((hasDerivAt_exp_mul c t).const_mul (v 2 - k2)).add
      ((hasDerivAt_exp_mul a t).const_mul k2)).congr_deriv ?_
    calc
      (v 2 - k2) * (Real.exp (c * t) * c) + k2 * (Real.exp (a * t) * a)
        = c * z2 t + k2 * (a - c) * Real.exp (a * t) := by dsimp [z2]; ring
      _ = c * z2 t + (-j20 * v 0) * Real.exp (a * t) := by rw [hk2]
      _ = c * z2 t - j20 * (Real.exp (a * t) * v 0) := by ring
  have hz1_deriv : ∀ t : ℝ,
      HasDerivAt z1 (-j10 * (Real.exp (a * t) * v 0) + b * z1 t - j12 * z2 t) t := by
    intro t
    refine ((hasDerivAt_coupledExp a b (v 1) (-j10 * v 0 - j12 * k2) t).add
      (hasDerivAt_coupledExp c b 0 (-j12 * (v 2 - k2)) t)).congr_deriv ?_
    dsimp [z1, z2]; ring
  have hz_deriv : ∀ t : ℝ, HasDerivAt z ((-A) (z t)) t := by
    intro t
    rw [hasDerivAt_pi]
    refine forall_fin3 ?_ ?_ ?_
    · refine ((hasDerivAt_exp_mul a t).mul_const (v 0)).congr_deriv ?_
      dsimp only [A]
      rw [neg_apply, Pi.neg_apply, fderiv_P5_apply]
      simp [z, a]; ring
    · refine (hz1_deriv t).congr_deriv ?_
      dsimp only [A]
      rw [neg_apply, Pi.neg_apply, fderiv_P5_apply]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      dsimp [j10, b, j12]; ring
    · refine (hz2_deriv t).congr_deriv ?_
      dsimp only [A]
      rw [neg_apply, Pi.neg_apply, fderiv_P5_apply]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      dsimp [j20, c]; ring
  have heq : ∀ᶠ t in Filter.atTop, NormedSpace.exp (t • (-A)) v = z t := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← hz0]
    exact (ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      (continuous_iff_continuousAt.mpr fun s ↦ (hz_deriv s).continuousAt).continuousOn
      (fun s _ ↦ (hz_deriv s).hasDerivWithinAt) ht).symm
  have hz_lim : Filter.Tendsto z Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    refine forall_fin3 ?_ ?_ ?_
    · simpa [z, Pi.zero_apply] using (tendsto_exp_mul_atTop_nhds_zero ha).mul_const (v 0)
    · simpa [z, z1, Pi.zero_apply] using
        (tendsto_coupledExp_zero ha hb (v 1) (-j10 * v 0 - j12 * k2)).add
          (tendsto_coupledExp_zero hc hb 0 (-j12 * (v 2 - k2)))
    · simpa [z, z2, Pi.zero_apply] using
        ((tendsto_exp_mul_atTop_nhds_zero hc).const_mul (v 2 - k2)).add
          ((tendsto_exp_mul_atTop_nhds_zero ha).const_mul k2)
  exact hz_lim.congr' (heq.mono fun _ h ↦ h.symm)

/-- Refutation of the source claim that `P₅` is always a saddle point: for all `|β| ≤ 1 / 10`,
`P₅` has no negative or zero eigenvalues, and all eigenvalues are strictly positive. -/
theorem P5_not_saddle_erratum {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    ¬ ∃ μ : ℝ, μ ≤ 0 ∧ Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P5 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ := by
  rintro ⟨μ, hle, hμ⟩
  exact absurd ((eigenvalues_P5_source hβ).1 μ hμ) (not_lt.mpr hle)

/-- Exact source classification at `P₅Exact`: for `|β| ≤ 1 / 10`, every real eigenvalue of
`fderiv ℝ (szekeresGUPField β) (P5Exact β)` is strictly positive. -/
theorem eigenvalues_P5Exact_source {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    ∀ μ : ℝ, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P5Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ → 0 < μ := by
  have hnorm := norm_P5Exact_sub_P5 hβ
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hnorm
  have h1 := hnorm 1
  simp only [Pi.sub_apply, P5Exact_apply, P5_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Real.norm_eq_abs] at h1
  set s := s5Exact β
  set s0 := -(1 + β) / 3
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith
  obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp h1
  have hs0_abs : |s0| ≤ 1 / 2 := by dsimp [s0]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hs_abs : |s| ≤ 1 / 2 := by
    dsimp [s0] at hs_lo hs_hi
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hss0 : |s + s0| ≤ 1 := (abs_add_le s s0).trans (by linarith)
  have hs2 : |s ^ 2 - s0 ^ 2| ≤ β ^ 2 := by
    rw [show s ^ 2 - s0 ^ 2 = (s - s0) * (s + s0) by ring, abs_mul]
    nlinarith [abs_nonneg (s - s0), abs_nonneg (s + s0)]
  obtain ⟨hss0_lo, hss0_hi⟩ := abs_le.mp hs2
  have he1 : 0 < (36 * (1 - β) * s ^ 2 - (1 + 5 * β)) / 3 := by
    have hv := poly4_pos_eq (x := (36 * (1 - β) * s0 ^ 2 - (1 + 5 * β)) / 3 - 1 / 2)
      hβ (1 / 2) (-1 / 3) (-4 / 3) (-4 / 3) 0 (by dsimp [s0]; ring) (by norm_num)
    nlinarith
  have he2 : 0 < 18 * (1 - β) * s ^ 2 + 2 * s - (1 + β) / 3 := by
    have hv := poly4_pos_eq (x := 18 * (1 - β) * s0 ^ 2 + 2 * s0 - (1 + β) / 3 - 1 / 2)
      hβ (1 / 2) 1 (-2) (-2) 0 (by dsimp [s0]; ring) (by norm_num)
    nlinarith
  have he3 : 0 < 12 * (1 - β) * s ^ 2 - 3 * (1 + β) * s - (1 + 5 * β) / 3 := by
    have hv := poly4_pos_eq (x := 12 * (1 - β) * s0 ^ 2 - 3 * (1 + β) * s0 - (1 + 5 * β) / 3 - 1)
      hβ 1 (5 / 3) (-1 / 3) (-4 / 3) 0 (by dsimp [s0]; ring) (by norm_num)
    nlinarith
  intro μ hμ
  rw [P5Exact_apply, hasEigenvalue_vac_zero_S_iff] at hμ
  rcases hμ with rfl | rfl | rfl <;> assumption

/-! ### Stationary point `P₆ = (0, (1+β)/6, 0)` and `P₆Exact` -/

/-- Exact characteristic polynomial factorization at `P₆`. -/
theorem charpoly_P6 (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobian β (P6 β)) =
      (Polynomial.X - Polynomial.C (-4 / 3 * β - β ^ 2 / 3 - β ^ 3 / 3)) *
        (Polynomial.X - Polynomial.C ((1 + β - β ^ 2 - β ^ 3) / 2)) *
        (Polynomial.X - Polynomial.C (-1 / 2 - 7 / 3 * β - 5 / 6 * β ^ 2 - β ^ 3 / 3)) := by
  rw [P6_apply, charpoly_vac_zero_S]
  refine congr_arg₂ (· * ·) (congr_arg₂ (· * ·) ?_ ?_) ?_ <;>
    · congr 1; congr 1; ring

/-- Characteristic polynomial factorization of the `O(β²)`-truncated linearized Jacobian at
`P₆`. -/
theorem charpoly_P6_lin (β : ℝ) :
    Matrix.charpoly (szekeresGUPJacobianLin β ![0, 1 / 6, 0] ![0, 1 / 6, 0]) =
      (Polynomial.X - Polynomial.C (-4 / 3 * β)) *
        (Polynomial.X - Polynomial.C ((1 + β) / 2)) *
        (Polynomial.X - Polynomial.C (-1 / 2 - 7 / 3 * β)) := by
  refine Polynomial.funext fun μ ↦ by simp [eval_charpoly_fin_three]; ring

/-- Exact real-eigenvalue characterization at `P₆`. -/
theorem hasEigenvalue_P6_iff (β μ : ℝ) :
    Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P6 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ ↔
      μ = -4 / 3 * β - β ^ 2 / 3 - β ^ 3 / 3 ∨
        μ = (1 + β - β ^ 2 - β ^ 3) / 2 ∨
        μ = -1 / 2 - 7 / 3 * β - 5 / 6 * β ^ 2 - β ^ 3 / 3 := by
  rw [hasEigenvalue_fderiv_szekeresGUPField_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', charpoly_P6, Polynomial.IsRoot.def]
  simp [mul_eq_zero, sub_eq_zero]
  tauto

/-- In the undeformed limit `β = 0`, `P₆` has a zero eigenvalue (non-hyperbolic equilibrium),
contrasting with the hyperbolic saddle behavior for `β ≠ 0`. -/
theorem hasEigenvalue_P6_zero :
    Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField 0) (P6 0) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) 0 := by
  rw [hasEigenvalue_P6_iff]
  left; norm_num

/-- Hyperbolic saddle classification at `P₆` (for `β ≠ 0`, `|β| ≤ 1 / 10`): one positive
eigenvalue matching `(1 + β) / 2`, one negative eigenvalue matching `-1 / 2 - 7 / 3 * β`, and a
third eigenvalue matching `-4 / 3 * β` (negative for `β > 0`, positive for `β < 0`). -/
theorem eigenvalues_P6_saddle {β : ℝ} (hβ : |β| ≤ 1 / 10) :
    (let μ₁ := -4 / 3 * β - β ^ 2 / 3 - β ^ 3 / 3
     let μ₂ := (1 + β - β ^ 2 - β ^ 3) / 2
     let μ₃ := -1 / 2 - 7 / 3 * β - 5 / 6 * β ^ 2 - β ^ 3 / 3
     Module.End.HasEigenvalue
       (fderiv ℝ (szekeresGUPField β) (P6 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₁ ∧
     Module.End.HasEigenvalue
       (fderiv ℝ (szekeresGUPField β) (P6 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂ ∧
     Module.End.HasEigenvalue
       (fderiv ℝ (szekeresGUPField β) (P6 β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃ ∧
     |μ₁ - (-4 / 3 * β)| ≤ β ^ 2 ∧ |μ₂ - (1 + β) / 2| ≤ β ^ 2 ∧
       |μ₃ - (-1 / 2 - 7 / 3 * β)| ≤ β ^ 2 ∧
     0 < μ₂ ∧ μ₃ < 0 ∧ (0 < β → μ₁ < 0) ∧ (β < 0 → 0 < μ₁)) := by
  obtain ⟨_, _⟩ := abs_le.mp hβ
  have h2 : 0 < (1 + β - β ^ 2 - β ^ 3) / 2 :=
    poly4_pos_eq hβ (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 (by ring) (by norm_num)
  have h3 : -1 / 2 - 7 / 3 * β - 5 / 6 * β ^ 2 - β ^ 3 / 3 < 0 :=
    poly4_neg_eq hβ (-1 / 2) (-7 / 3) (-5 / 6) (-1 / 3) 0 (by ring) (by norm_num)
  refine ⟨(hasEigenvalue_P6_iff β _).mpr (Or.inl rfl),
    (hasEigenvalue_P6_iff β _).mpr (Or.inr (Or.inl rfl)),
    (hasEigenvalue_P6_iff β _).mpr (Or.inr (Or.inr rfl)), ?_, ?_, ?_, h2, h3, ?_, ?_⟩
  · rw [show (-4 / 3 * β - β ^ 2 / 3 - β ^ 3 / 3) - (-4 / 3 * β) =
      (-1 / 3 : ℝ) * β ^ 2 + (-1 / 3) * β ^ 3 by ring]
    simpa only [one_mul] using
      abs_sub_cubic_le_of_tenth (c2 := -1 / 3) (c3 := -1 / 3) (M := 1) hβ (by norm_num)
  · rw [show (1 + β - β ^ 2 - β ^ 3) / 2 - (1 + β) / 2 =
      (-1 / 2 : ℝ) * β ^ 2 + (-1 / 2) * β ^ 3 by ring]
    simpa only [one_mul] using
      abs_sub_cubic_le_of_tenth (c2 := -1 / 2) (c3 := -1 / 2) (M := 1) hβ (by norm_num)
  · rw [show (-1 / 2 - 7 / 3 * β - 5 / 6 * β ^ 2 - β ^ 3 / 3) - (-1 / 2 - 7 / 3 * β) =
      (-5 / 6 : ℝ) * β ^ 2 + (-1 / 3) * β ^ 3 by ring]
    simpa only [one_mul] using
      abs_sub_cubic_le_of_tenth (c2 := -5 / 6) (c3 := -1 / 3) (M := 1) hβ (by norm_num)
  · intro hpos
    have hfac : 4 + β + β ^ 2 > 0 := by nlinarith
    rw [show -4 / 3 * β - β ^ 2 / 3 - β ^ 3 / 3 = -(β * (4 + β + β ^ 2) / 3) by ring]
    exact neg_lt_zero.mpr (div_pos (mul_pos hpos hfac) (by norm_num))
  · intro hneg
    have hfac : 4 + β + β ^ 2 > 0 := by nlinarith
    rw [show -4 / 3 * β - β ^ 2 / 3 - β ^ 3 / 3 = (-β) * (4 + β + β ^ 2) / 3 by ring]
    exact div_pos (mul_pos (neg_pos.mpr hneg) hfac) (by norm_num)

/-- Exact hyperbolic saddle classification at `P₆Exact` for `β ≠ 0`, `|β| ≤ 1 / 10`: exhibits
three pairwise distinct real eigenvalues `μ₃ < μ₁ < μ₂` exhausting the real spectrum of the
Jacobian at `P₆Exact`, with `μ₂ > 0`, `μ₃ < 0`, and `μ₁` flipping sign with `-β` (`μ₁ < 0` for
`β > 0` and `μ₁ > 0` for `β < 0`). -/
theorem eigenvalues_P6Exact_saddle {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 10) :
    ∃ μ₁ μ₂ μ₃ : ℝ,
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P6Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₁ ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P6Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₂ ∧
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P6Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ₃ ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPField β) (P6Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ →
        μ = μ₁ ∨ μ = μ₂ ∨ μ = μ₃) ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ ∧ μ₃ < μ₁ ∧ μ₁ < μ₂ ∧
      0 < μ₂ ∧ μ₃ < 0 ∧ (0 < β → μ₁ < 0) ∧ (β < 0 → 0 < μ₁) ∧ μ₁ ≠ 0 := by
  have hnorm := norm_P6Exact_sub_P6 hβ
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hnorm
  have h1 := hnorm 1
  simp only [Pi.sub_apply, P6Exact_apply, P6_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Real.norm_eq_abs] at h1
  set s := s6Exact β
  set s0 := (1 + β) / 6
  obtain ⟨hβ_lo, hβ_hi⟩ := abs_le.mp hβ
  have hsq : β ^ 2 ≤ 1 / 100 := by nlinarith only [hβ_lo, hβ_hi]
  obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp h1
  have hs0_abs : |s0| ≤ 1 / 2 := by dsimp [s0]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hs_abs : |s| ≤ 1 / 2 := by
    dsimp [s0] at hs_lo hs_hi
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hss0 : |s + s0| ≤ 1 := (abs_add_le s s0).trans (by linarith)
  have hs2 : |s ^ 2 - s0 ^ 2| ≤ β ^ 2 := by
    rw [show s ^ 2 - s0 ^ 2 = (s - s0) * (s + s0) by ring, abs_mul]
    nlinarith [abs_nonneg (s - s0), abs_nonneg (s + s0)]
  obtain ⟨hs2_lo, hs2_hi⟩ := abs_le.mp hs2
  let μ₁ := (36 * (1 - β) * s ^ 2 - (1 + 5 * β)) / 3
  let μ₂ := 18 * (1 - β) * s ^ 2 + 2 * s - (1 + β) / 3
  let μ₃ := 12 * (1 - β) * s ^ 2 - 3 * (1 + β) * s - (1 + 5 * β) / 3
  have hquad := s6Exact_quad hβ
  have hlin : μ₁ = (1 - 3 * β - 6 * s) / 3 := by
    dsimp [μ₁]; linear_combination (2 / 3 : ℝ) * hquad
  have hμ₁_lo : -1 / 5 < μ₁ := by
    dsimp [s0] at hs_lo hs_hi; linarith
  have hμ₁_hi : μ₁ < 1 / 5 := by
    dsimp [s0] at hs_lo hs_hi; linarith
  have hμ₂_gt : 1 / 5 < μ₂ := by
    have hv := poly4_pos_eq (x := 18 * (1 - β) * s0 ^ 2 + 2 * s0 - (1 + β) / 3 - 11 / 25)
      hβ (1 / 2 - 11 / 25) (1 / 2) (-1 / 2) (-1 / 2) 0 (by dsimp [s0]; ring) (by norm_num)
    have hdiff1 : -18 * (1 - β) * (s ^ 2 - s0 ^ 2) ≤ 198 / 1000 := by
      nlinarith only [hβ_lo, hβ_hi, hs2_lo, hsq, sq_nonneg β]
    have hdiff2 : -2 * (s - s0) ≤ 2 / 100 := by linarith only [hs_lo, hsq]
    have hsplit : μ₂ = (18 * (1 - β) * s0 ^ 2 + 2 * s0 - (1 + β) / 3) +
        18 * (1 - β) * (s ^ 2 - s0 ^ 2) + 2 * (s - s0) := by
      dsimp [μ₂]; ring
    linarith
  have hμ₂ : 0 < μ₂ := by linarith
  have hμ₁_lt_μ₂ : μ₁ < μ₂ := by linarith
  have hμ₃ : μ₃ < 0 := by
    have hv := poly4_neg_eq (x := 12 * (1 - β) * s0 ^ 2 - 3 * (1 + β) * s0 - (1 + 5 * β) / 3 +
        1 / 5) hβ (-3 / 10) (-7 / 3) (-5 / 6) (-1 / 3) 0 (by dsimp [s0]; ring) (by norm_num)
    have hdiff1 : 12 * (1 - β) * (s ^ 2 - s0 ^ 2) ≤ 132 / 1000 := by
      nlinarith only [hβ_lo, hβ_hi, hs2_hi, hsq, sq_nonneg β]
    have hdiff2 : -3 * (1 + β) * (s - s0) ≤ 33 / 1000 := by
      nlinarith only [hβ_lo, hβ_hi, hs_lo, hsq, sq_nonneg β]
    have hsplit : μ₃ = (12 * (1 - β) * s0 ^ 2 - 3 * (1 + β) * s0 - (1 + 5 * β) / 3) +
        12 * (1 - β) * (s ^ 2 - s0 ^ 2) - 3 * (1 + β) * (s - s0) := by
      dsimp [μ₃]; ring
    linarith
  have hd : 0 ≤ 9 - 8 * β ^ 2 := by nlinarith
  have h1m : 1 - β ≠ 0 := by linarith
  have hnum : μ₁ = (3 - 8 * β + 6 * β ^ 2 - Real.sqrt (9 - 8 * β ^ 2)) / (6 * (1 - β)) := by
    rw [hlin]
    change (1 - 3 * β - 6 * s6Exact β) / 3 = _
    rw [s6Exact_apply]
    field_simp
    ring
  have hden_pos : 0 < 6 * (1 - β) := by linarith
  have hconj_pos : 0 < 3 - 8 * β + 6 * β ^ 2 + Real.sqrt (9 - 8 * β ^ 2) := by
    have hr := Real.sqrt_nonneg (9 - 8 * β ^ 2)
    linarith [sq_nonneg β]
  have hrat : (3 - 8 * β + 6 * β ^ 2 - Real.sqrt (9 - 8 * β ^ 2)) *
      (3 - 8 * β + 6 * β ^ 2 + Real.sqrt (9 - 8 * β ^ 2)) =
      12 * β * (β - 1) * (3 * β ^ 2 - 5 * β + 4) := by
    have hr2 := Real.sq_sqrt hd
    linear_combination -hr2
  have hpoly_pos : 0 < 3 * β ^ 2 - 5 * β + 4 := by nlinarith [sq_nonneg β]
  have hpos_of : 0 < β → μ₁ < 0 := by
    intro hp
    rw [hnum]
    refine div_neg_of_neg_of_pos ?_ hden_pos
    have hneg_prod : (3 - 8 * β + 6 * β ^ 2 - Real.sqrt (9 - 8 * β ^ 2)) *
        (3 - 8 * β + 6 * β ^ 2 + Real.sqrt (9 - 8 * β ^ 2)) < 0 := by
      rw [hrat]
      have hb1 : β - 1 < 0 := by linarith
      nlinarith
    exact (mul_neg_iff.mp hneg_prod).elim (fun h ↦ absurd h.2 hconj_pos.not_gt) (fun h ↦ h.1)
  have hneg_of : β < 0 → 0 < μ₁ := by
    intro hn
    rw [hnum]
    refine div_pos ?_ hden_pos
    have hpos_prod : 0 < (3 - 8 * β + 6 * β ^ 2 - Real.sqrt (9 - 8 * β ^ 2)) *
        (3 - 8 * β + 6 * β ^ 2 + Real.sqrt (9 - 8 * β ^ 2)) := by
      rw [hrat]
      have hb1 : β - 1 < 0 := by linarith
      nlinarith
    exact (mul_pos_iff.mp hpos_prod).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 hconj_pos.not_gt)
  have hne : μ₁ ≠ 0 := by
    rcases lt_or_gt_of_ne hβ0 with hn | hp
    · exact (hneg_of hn).ne'
    · exact (hpos_of hp).ne
  have hμ₃_lt_μ₁ : μ₃ < μ₁ := by
    rcases lt_or_gt_of_ne hβ0 with hn | hp
    · linarith [hneg_of hn]
    · have hμ₃_pos_β : μ₃ < -1 / 5 := by
        have h0 : 12 * (1 - β) * s0 ^ 2 - 3 * (1 + β) * s0 - (1 + 5 * β) / 3 < -1 / 2 := by
          rw [show 12 * (1 - β) * s0 ^ 2 - 3 * (1 + β) * s0 - (1 + 5 * β) / 3 =
            -1 / 2 - β * (7 / 3 + 5 / 6 * β + β ^ 2 / 3) by dsimp [s0]; ring]
          have hpos : 0 < 7 / 3 + 5 / 6 * β + β ^ 2 / 3 := by
            nlinarith only [hβ_lo, sq_nonneg β]
          nlinarith only [hp, hpos]
        have hdiff1 : 12 * (1 - β) * (s ^ 2 - s0 ^ 2) ≤ 132 / 1000 := by
          nlinarith only [hβ_lo, hβ_hi, hs2_hi, hsq, sq_nonneg β]
        have hdiff2 : -3 * (1 + β) * (s - s0) ≤ 33 / 1000 := by
          nlinarith only [hβ_lo, hβ_hi, hs_lo, hsq, sq_nonneg β]
        have hsplit : μ₃ = (12 * (1 - β) * s0 ^ 2 - 3 * (1 + β) * s0 - (1 + 5 * β) / 3) +
            12 * (1 - β) * (s ^ 2 - s0 ^ 2) - 3 * (1 + β) * (s - s0) := by
          dsimp [μ₃]; ring
        linarith
      linarith
  have h12 : μ₁ ≠ μ₂ := hμ₁_lt_μ₂.ne
  have h13 : μ₁ ≠ μ₃ := hμ₃_lt_μ₁.ne'
  have h23 : μ₂ ≠ μ₃ := (hμ₃_lt_μ₁.trans hμ₁_lt_μ₂).ne'
  have hexh : ∀ μ : ℝ, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPField β) (P6Exact β) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) μ →
      μ = μ₁ ∨ μ = μ₂ ∨ μ = μ₃ := by
    intro μ hμ
    rw [P6Exact_apply, hasEigenvalue_vac_zero_S_iff] at hμ
    exact hμ
  refine ⟨μ₁, μ₂, μ₃, ?_, ?_, ?_, hexh, h12, h13, h23, hμ₃_lt_μ₁, hμ₁_lt_μ₂, hμ₂, hμ₃,
    hpos_of, hneg_of, hne⟩
  · rw [P6Exact_apply, hasEigenvalue_vac_zero_S_iff]; exact Or.inl rfl
  · rw [P6Exact_apply, hasEigenvalue_vac_zero_S_iff]; exact Or.inr (Or.inl rfl)
  · rw [P6Exact_apply, hasEigenvalue_vac_zero_S_iff]; exact Or.inr (Or.inr rfl)

end Papers.arxiv_2502_11189
