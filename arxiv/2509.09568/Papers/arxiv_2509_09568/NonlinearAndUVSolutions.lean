module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_09568.CanonicalAnsatz
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Separation.Hausdorff

/-!
# Nonlinear `z`-Dependent, `v`-Dependent, and `u`-Dependent Canonical Realizations

This module formalizes the nonlinear `z`-dependent phase-space realization (Possibility 3) and the
`v`-dependent and `u`-dependent canonical realizations of the Snyder-de Sitter Poisson algebra
from Sections 2.1, 2.2, and 2.3 of `arXiv:2509.09568v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_09568.zNonlinRad`, `Papers.arxiv_2509_09568.zNonlinA`,
  `Papers.arxiv_2509_09568.zNonlinB`, `Papers.arxiv_2509_09568.zNonlinC`,
  `Papers.arxiv_2509_09568.zNonlinD`, `Papers.arxiv_2509_09568.zNonlinX`,
  `Papers.arxiv_2509_09568.zNonlinXCon`, `Papers.arxiv_2509_09568.zNonlinP`,
  `Papers.arxiv_2509_09568.zNonlinPCon`, `Papers.arxiv_2509_09568.zNonlinM`,
  `Papers.arxiv_2509_09568.zNonlinK1`, `Papers.arxiv_2509_09568.zNonlinK2`,
  `Papers.arxiv_2509_09568.zNonlinK3`, `Papers.arxiv_2509_09568.zNonlinK1Printed`:
  nonlinear `z`-dependent realization maps, invariant ratio `m`, and mixed-bracket coefficients.
- `Papers.arxiv_2509_09568.areAnsatzCoefficients_zNonlin`,
  `Papers.arxiv_2509_09568.isSnyderBrackets_zNonlin_alpha_zero`,
  `Papers.arxiv_2509_09568.isDeSitterBrackets_zNonlin_beta_zero`,
  `Papers.arxiv_2509_09568.ansatz_invZ_eq`,
  `Papers.arxiv_2509_09568.zNonlin_invZ_eq_of_pos`,
  `Papers.arxiv_2509_09568.zNonlin_invZ_eq_of_neg`,
  `Papers.arxiv_2509_09568.canonicalBracket_zNonlinX_zNonlinP`,
  `Papers.arxiv_2509_09568.canonicalBracket_zNonlinX_zNonlinP_m`: global master-system
  satisfaction, flat/commutative limits, inverse `z(m)` branches, and exact mixed bracket.
- `Papers.arxiv_2509_09568.areAnsatzCoefficients_vOnly_iff`,
  `Papers.arxiv_2509_09568.areAnsatzCoefficients_vOnly_sqrt`,
  `Papers.arxiv_2509_09568.areAnsatzCoefficients_vDep`,
  `Papers.arxiv_2509_09568.vDep_leftInv`, `Papers.arxiv_2509_09568.vDep_rightInv`,
  `Papers.arxiv_2509_09568.not_exists_tendsto_vDepP_beta_zero`,
  `Papers.arxiv_2509_09568.canonicalBracket_vDepX_vDepP_darboux`,
  `Papers.arxiv_2509_09568.canonicalBracket_vDepX_vDepP_factored`,
  `Papers.arxiv_2509_09568.canonicalBracket_vDepX_vDepP`,
  `Papers.arxiv_2509_09568.isSnyderDeSitterBrackets_vDep`: `v`-dependent realization.
- `Papers.arxiv_2509_09568.areAnsatzCoefficients_uOnly_iff`,
  `Papers.arxiv_2509_09568.areAnsatzCoefficients_uOnly_sqrt`,
  `Papers.arxiv_2509_09568.areAnsatzCoefficients_uDep`,
  `Papers.arxiv_2509_09568.uDep_leftInv`, `Papers.arxiv_2509_09568.uDep_rightInv`,
  `Papers.arxiv_2509_09568.not_exists_tendsto_uDepX_alpha_zero`,
  `Papers.arxiv_2509_09568.canonicalBracket_uDepX_uDepP_darboux`,
  `Papers.arxiv_2509_09568.canonicalBracket_uDepX_uDepP`,
  `Papers.arxiv_2509_09568.isSnyderDeSitterBrackets_uDep`: `u`-dependent realization.

## Source correspondence

- Section 2.1, Possibility 3, lines 727–768:
  `zNonlinRad`, `zNonlinA`, `zNonlinB`, `zNonlinC`, `zNonlinD`, `zNonlinX`, `zNonlinP`,
  `zNonlinM`, `areAnsatzCoefficients_zNonlin`, `isSnyderBrackets_zNonlin_alpha_zero`,
  `isDeSitterBrackets_zNonlin_beta_zero`, `ansatz_invZ_eq`, `zNonlin_invZ_linear_eq`,
  `zNonlin_invZ_sqrt_eq`, `zNonlin_invZ_eq_of_pos`, `zNonlinD_eq_of_invZ_pos`,
  `zNonlinC_eq_of_invZ_pos`, `zNonlin_invZ_eq_of_neg`, `zNonlinD_eq_of_invZ_neg`,
  `zNonlinC_eq_of_invZ_neg`, `canonicalBracket_zNonlinX_zNonlinP_darboux`,
  `canonicalBracket_zNonlinX_zNonlinP`, `canonicalBracket_zNonlinX_zNonlinP_m`.
- Section 2.2, lines 770–805:
  `areAnsatzCoefficients_vOnly_iff`, `areAnsatzCoefficients_vOnly_sqrt`,
  `areAnsatzCoefficients_vDep`, `vDep_leftInv`, `vDep_rightInv`,
  `not_exists_tendsto_vDepP_beta_zero`, `canonicalBracket_vDepX_vDepP_darboux`,
  `canonicalBracket_vDepX_vDepP_factored`, `canonicalBracket_vDepX_vDepP`,
  `isSnyderDeSitterBrackets_vDep`.
- Section 2.3, lines 807–832: `areAnsatzCoefficients_uOnly_iff`,
  `areAnsatzCoefficients_uOnly_sqrt`, `areAnsatzCoefficients_uDep`, `uDep_leftInv`,
  `uDep_rightInv`, `not_exists_tendsto_uDepX_alpha_zero`, `canonicalBracket_uDepX_uDepP_darboux`,
  `canonicalBracket_uDepX_uDepP`, `isSnyderDeSitterBrackets_uDep`.

## Formalization Notes

- **Section 2.1, Possibility 3, Eq. (`\label{z}`, line 750) and line 754**: Whenever `x · p ≠ 0`,
  `m z = √(1 + 4 α^2 β^2 z^2) > 0`, so `z = (m^2 - 4 α^2 β^2)^{-1/2}` holds on `0 < z` (`0 < m`),
  whereas `z = -(m^2 - 4 α^2 β^2)^{-1/2}` holds on `z < 0` (`m < 0`).
- **Section 2.1, Possibility 3, lines 759–766**: Including the `c^2` contribution from `ξ̄_μ ξ̄_ν`
  yields the exact constant coefficient `k_1 = α^2` rather than the printed `zNonlinK1Printed`.
- **Section 2.2, lines 801–803**: The true sign of the `M_{μν}` term on lines 801–802 is
  `- α β (ȳ_μ ξ̄_ν - ξ̄_μ ȳ_ν) = - α β (x_μ p_ν - x_ν p_μ)`, yielding `+ 2 α β p_μ x_ν`.
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators InnerProductSpace Topology

/-! ### 0. Internal Bilinear and Singular-Limit Helpers -/

section InternalHelpers

private theorem not_exists_tendsto_div_add_nhdsWithin_zero {c g₀ h₀ : ℝ}
    {g h : ℝ → ℝ} (hc : c ≠ 0) (hg₀ : g₀ ≠ 0)
    (hg : Filter.Tendsto g (𝓝[≠] 0) (𝓝 g₀)) (hh : Filter.Tendsto h (𝓝[≠] 0) (𝓝 h₀)) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun t ↦ (c / t) * g t + h t) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hdiv : Filter.Tendsto (fun t ↦ (c / t) * g t) (𝓝[≠] 0) (𝓝 (L - h₀)) := by
    simpa only [add_sub_cancel_right] using hL.sub hh
  have hid : Filter.Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ t * ((c / t) * g t)) =ᶠ[𝓝[≠] 0] fun t ↦ c * g t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0); field_simp
  have heq : 0 * (L - h₀) = c * g₀ :=
    tendsto_nhds_unique_of_eventuallyEq (hid.mul hdiv) (tendsto_const_nhds.mul hg) hev
  rw [zero_mul] at heq
  exact mul_ne_zero hc hg₀ heq.symm

variable {ι : Type*} [Fintype ι]

private theorem lowerVec_add (η : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    lowerVec η (u + v) = lowerVec η u + lowerVec η v := by
  ext μ; simp only [lowerVec_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

private theorem lowerVec_smul (η : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    lowerVec η (c • v) = c • lowerVec η v := by
  ext μ; simp only [lowerVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

private theorem minkowskiInner_add_right (η : Matrix ι ι ℝ) (u v₁ v₂ : EuclideanSpace ℝ ι) :
    minkowskiInner η u (v₁ + v₂) = minkowskiInner η u v₁ + minkowskiInner η u v₂ := by
  rw [← inner_lowerVec_right, lowerVec_add, inner_add_right, inner_lowerVec_right,
    inner_lowerVec_right]

private theorem minkowskiInner_sub_left (η : Matrix ι ι ℝ) (u₁ u₂ v : EuclideanSpace ℝ ι) :
    minkowskiInner η (u₁ - u₂) v = minkowskiInner η u₁ v - minkowskiInner η u₂ v := by
  rw [← inner_lowerVec_right, ← inner_lowerVec_right, ← inner_lowerVec_right, inner_sub_left]

private theorem minkowskiInner_smul_left (η : Matrix ι ι ℝ) (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    minkowskiInner η (c • u) v = c * minkowskiInner η u v := by
  rw [← inner_lowerVec_right, ← inner_lowerVec_right, real_inner_smul_left]

private theorem minkowskiInner_smul_right (η : Matrix ι ι ℝ) (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    minkowskiInner η u (c • v) = c * minkowskiInner η u v := by
  rw [← inner_lowerVec_right, lowerVec_smul, real_inner_smul_right, inner_lowerVec_right]

private theorem minkowskiInner_sub_right (η : Matrix ι ι ℝ) (u v₁ v₂ : EuclideanSpace ℝ ι) :
    minkowskiInner η u (v₁ - v₂) = minkowskiInner η u v₁ - minkowskiInner η u v₂ := by
  rw [sub_eq_add_neg, minkowskiInner_add_right, ← neg_one_smul ℝ v₂, minkowskiInner_smul_right]
  ring

private theorem minkowskiNormSq_smul (η : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    minkowskiNormSq η (c • v) = c ^ 2 * minkowskiNormSq η v := by
  rw [minkowskiNormSq_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiNormSq_def]; ring

private theorem minkowskiInner_fst_raiseVec_snd [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    minkowskiInner η w.1 (raiseVec η w.2) = invZ w := by
  rw [← inner_lowerVec_right, lowerVec_raiseVec hη, ← invZ_eq_inner]

private theorem minkowskiInner_lowerVec_fst_snd [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    minkowskiInner η (lowerVec η w.1) w.2 = invZ w := by
  have h := minkowskiInner_lowerVec_lowerVec hη w.1 (raiseVec η w.2)
  rw [lowerVec_raiseVec hη, minkowskiInner_fst_raiseVec_snd hη] at h; exact h

end InternalHelpers

/-! ### 1. Nonlinear `z`-Dependent Realization: Possibility 3 -/

section Possibility3

/-- Repaired constant coefficient `k_1 = α^2` of `x_μ x_ν` in `{x_μ, p_ν}` for Possibility 3. -/
def zNonlinK1 (α : ℝ) : ℝ := α ^ 2
theorem zNonlinK1_def : zNonlinK1 = fun α : ℝ ↦ α ^ 2 := funext fun α ↦ by rw [zNonlinK1]
@[simp, grind =] theorem zNonlinK1_apply (α : ℝ) : zNonlinK1 α = α ^ 2 := by rw [zNonlinK1_def]

/-- Constant coefficient `k_2 = β^2` of `p_μ p_ν` in `{x_μ, p_ν}` for Possibility 3. -/
def zNonlinK2 (β : ℝ) : ℝ := β ^ 2
theorem zNonlinK2_def : zNonlinK2 = fun β : ℝ ↦ β ^ 2 := funext fun β ↦ by rw [zNonlinK2]
@[simp, grind =] theorem zNonlinK2_apply (β : ℝ) : zNonlinK2 β = β ^ 2 := by rw [zNonlinK2_def]

/-- Coefficient `k_3(m) = -4 α^2 β^2 / m` of `x_ν p_μ` in `{x_μ, p_ν}` for Possibility 3. -/
noncomputable def zNonlinK3 (α β m : ℝ) : ℝ := -(4 * α ^ 2 * β ^ 2) / m
theorem zNonlinK3_def (α β : ℝ) : zNonlinK3 α β = fun m : ℝ ↦ -(4 * α ^ 2 * β ^ 2) / m :=
  funext fun m ↦ by rw [zNonlinK3]
@[simp, grind =] theorem zNonlinK3_apply (α β m : ℝ) :
    zNonlinK3 α β m = -(4 * α ^ 2 * β ^ 2) / m := by rw [zNonlinK3_def]

/-- Literal printed expression `(α^2 / 2) (m + √(m^2 - 4 α^2 β^2)) / √(m^2 - 4 α^2 β^2)` for
`k_1(m)` in Possibility 3 (omitting the `c^2` contribution from `ξ̄_μ ξ̄_ν`). -/
noncomputable def zNonlinK1Printed (α β m : ℝ) : ℝ :=
  (α ^ 2 / 2) * (m + Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2)) /
    Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2)
theorem zNonlinK1Printed_def (α β : ℝ) :
    zNonlinK1Printed α β = fun m : ℝ ↦
      (α ^ 2 / 2) * (m + Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2)) /
        Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2) := funext fun m ↦ by rw [zNonlinK1Printed]
@[simp, grind =] theorem zNonlinK1Printed_apply (α β m : ℝ) :
    zNonlinK1Printed α β m =
      (α ^ 2 / 2) * (m + Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2)) /
        Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2) := by rw [zNonlinK1Printed_def]

/-- Constant unit coefficient function `a(w) = 1` of Possibility 3. -/
def zNonlinA {ι : Type*} (w : PhaseSpace ι) : ℝ := let _ := w; 1
theorem zNonlinA_def {ι : Type*} : zNonlinA (ι := ι) = fun _ : PhaseSpace ι ↦ 1 :=
  funext fun w ↦ by rw [zNonlinA]
@[simp, grind =] theorem zNonlinA_apply {ι : Type*} (w : PhaseSpace ι) : zNonlinA w = 1 := by
  rw [zNonlinA_def]

variable {ι : Type*} [Fintype ι]

/-- Strictly positive radical `√(1 + 4 α^2 β^2 z^2)` governing Possibility 3. -/
noncomputable def zNonlinRad (α β : ℝ) (w : PhaseSpace ι) : ℝ :=
  Real.sqrt (1 + 4 * α ^ 2 * β ^ 2 * invZ w ^ 2)
theorem zNonlinRad_def (α β : ℝ) :
    zNonlinRad (ι := ι) α β = fun w : PhaseSpace ι ↦
      Real.sqrt (1 + 4 * α ^ 2 * β ^ 2 * invZ w ^ 2) := funext fun w ↦ by rw [zNonlinRad]
@[simp, grind =] theorem zNonlinRad_apply (α β : ℝ) (w : PhaseSpace ι) :
    zNonlinRad α β w = Real.sqrt (1 + 4 * α ^ 2 * β ^ 2 * invZ w ^ 2) := by rw [zNonlinRad_def]

/-- Strict positivity `0 < 1 + 4 α^2 β^2 z^2` of the radicand for all `α, β, w`. -/
theorem zNonlinRad_arg_pos (α β : ℝ) (w : PhaseSpace ι) :
    0 < 1 + 4 * α ^ 2 * β ^ 2 * invZ w ^ 2 := by positivity

/-- Lower bound `1 ≤ √(1 + 4 α^2 β^2 z^2)` for all `α, β, w`. -/
theorem one_le_zNonlinRad (α β : ℝ) (w : PhaseSpace ι) : 1 ≤ zNonlinRad α β w := by
  rw [zNonlinRad_apply]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + 4 * α ^ 2 * β ^ 2 * invZ w ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4 * α ^ 2 * β ^ 2 * invZ w ^ 2 by positivity])

/-- Strict positivity `0 < zNonlinRad α β w` for all `α, β, w`. -/
theorem zNonlinRad_pos (α β : ℝ) (w : PhaseSpace ι) : 0 < zNonlinRad α β w :=
  lt_of_lt_of_le zero_lt_one (one_le_zNonlinRad α β w)

/-- Strict positivity `0 < 1 + zNonlinRad α β w` for all `α, β, w`. -/
theorem one_add_zNonlinRad_pos (α β : ℝ) (w : PhaseSpace ι) : 0 < 1 + zNonlinRad α β w := by
  linarith [zNonlinRad_pos α β w]

/-- Square identity `zNonlinRad α β w ^ 2 = 1 + 4 α^2 β^2 z^2`. -/
theorem zNonlinRad_sq (α β : ℝ) (w : PhaseSpace ι) :
    zNonlinRad α β w ^ 2 = 1 + 4 * α ^ 2 * β ^ 2 * invZ w ^ 2 := by
  rw [zNonlinRad_apply]; exact Real.sq_sqrt (zNonlinRad_arg_pos α β w).le

/-- Linear coefficient `b(w) = β^2 z(w)` of Possibility 3. -/
def zNonlinB (β : ℝ) (w : PhaseSpace ι) : ℝ := β ^ 2 * invZ w
theorem zNonlinB_def (β : ℝ) : zNonlinB (ι := ι) β = fun w : PhaseSpace ι ↦ β ^ 2 * invZ w :=
  funext fun w ↦ by rw [zNonlinB]
@[simp, grind =] theorem zNonlinB_apply (β : ℝ) (w : PhaseSpace ι) :
    zNonlinB β w = β ^ 2 * invZ w := by rw [zNonlinB_def]

/-- Nonlinear coefficient `d(w) = (1 + √(1 + 4 α^2 β^2 z^2)) / 2` of Possibility 3. -/
noncomputable def zNonlinD (α β : ℝ) (w : PhaseSpace ι) : ℝ := (1 + zNonlinRad α β w) / 2
theorem zNonlinD_def (α β : ℝ) :
    zNonlinD (ι := ι) α β = fun w : PhaseSpace ι ↦ (1 + zNonlinRad α β w) / 2 :=
  funext fun w ↦ by rw [zNonlinD]
@[simp, grind =] theorem zNonlinD_apply (α β : ℝ) (w : PhaseSpace ι) :
    zNonlinD α β w = (1 + zNonlinRad α β w) / 2 := by rw [zNonlinD_def]

/-- Nonlinear coefficient `c(w) = 2 α^2 z / (1 + √(1 + 4 α^2 β^2 z^2))` of Possibility 3. -/
noncomputable def zNonlinC (α β : ℝ) (w : PhaseSpace ι) : ℝ :=
  2 * α ^ 2 * invZ w / (1 + zNonlinRad α β w)
theorem zNonlinC_def (α β : ℝ) :
    zNonlinC (ι := ι) α β = fun w : PhaseSpace ι ↦
      2 * α ^ 2 * invZ w / (1 + zNonlinRad α β w) := funext fun w ↦ by rw [zNonlinC]
@[simp, grind =] theorem zNonlinC_apply (α β : ℝ) (w : PhaseSpace ι) :
    zNonlinC α β w = 2 * α ^ 2 * invZ w / (1 + zNonlinRad α β w) := by rw [zNonlinC_def]

/-- Covariant position coordinate map `x_μ = ȳ_μ + β^2 z ξ̄_μ` of Possibility 3. -/
def zNonlinX (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  ansatzX η zNonlinA (zNonlinB β) μ w
theorem zNonlinX_def (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    zNonlinX η β μ = ansatzX η zNonlinA (zNonlinB β) μ := funext fun w ↦ by rw [zNonlinX]
@[simp, grind =] theorem zNonlinX_apply (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zNonlinX η β μ w = coordYCov η μ w + β ^ 2 * invZ w * coordXi μ w := by
  rw [zNonlinX_def, ansatzX_apply, zNonlinA_apply, zNonlinB_apply, one_mul]

/-- Contravariant position coordinate map `x^μ = ȳ^μ + β^2 z ξ̄^μ` of Possibility 3. -/
def zNonlinXCon (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordY μ w + β ^ 2 * invZ w * coordXiCon η μ w
theorem zNonlinXCon_def (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    zNonlinXCon η β μ = fun w : PhaseSpace ι ↦ coordY μ w + β ^ 2 * invZ w * coordXiCon η μ w :=
  funext fun w ↦ by rw [zNonlinXCon]
@[simp, grind =] theorem zNonlinXCon_apply (η : Matrix ι ι ℝ) (β : ℝ)
    (μ : ι) (w : PhaseSpace ι) :
    zNonlinXCon η β μ w = coordY μ w + β ^ 2 * invZ w * coordXiCon η μ w := by
  rw [zNonlinXCon_def]

/-- Covariant momentum coordinate map `p_μ = c(z) ȳ_μ + d(z) ξ̄_μ` of Possibility 3. -/
noncomputable def zNonlinP (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  ansatzP η (zNonlinC α β) (zNonlinD α β) μ w
theorem zNonlinP_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    zNonlinP η α β μ = ansatzP η (zNonlinC α β) (zNonlinD α β) μ :=
  funext fun w ↦ by rw [zNonlinP]
@[simp, grind =] theorem zNonlinP_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zNonlinP η α β μ w = zNonlinC α β w * coordYCov η μ w + zNonlinD α β w * coordXi μ w := by
  rw [zNonlinP_def, ansatzP_apply]

/-- Contravariant momentum coordinate map `p^μ = c(z) ȳ^μ + d(z) ξ̄^μ` of Possibility 3. -/
noncomputable def zNonlinPCon (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  zNonlinC α β w * coordY μ w + zNonlinD α β w * coordXiCon η μ w
theorem zNonlinPCon_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    zNonlinPCon η α β μ = fun w : PhaseSpace ι ↦
      zNonlinC α β w * coordY μ w + zNonlinD α β w * coordXiCon η μ w :=
  funext fun w ↦ by rw [zNonlinPCon]
@[simp, grind =] theorem zNonlinPCon_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (μ : ι) (w : PhaseSpace ι) :
    zNonlinPCon η α β μ w = zNonlinC α β w * coordY μ w + zNonlinD α β w * coordXiCon η μ w := by
  rw [zNonlinPCon_def]

/-- Bundled covariant position vector `x_μ(w)` of Possibility 3. -/
def zNonlinXVec (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ zNonlinX η β μ w
theorem zNonlinXVec_def (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) :
    zNonlinXVec η β w = WithLp.toLp 2 fun μ ↦ zNonlinX η β μ w := by rw [zNonlinXVec]
@[simp, grind =] theorem zNonlinXVec_apply (η : Matrix ι ι ℝ) (β : ℝ)
    (w : PhaseSpace ι) (μ : ι) :
    zNonlinXVec η β w μ = zNonlinX η β μ w := by rw [zNonlinXVec_def]

/-- Bundled covariant momentum vector `p_μ(w)` of Possibility 3. -/
noncomputable def zNonlinPVec (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ zNonlinP η α β μ w
theorem zNonlinPVec_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    zNonlinPVec η α β w = WithLp.toLp 2 fun μ ↦ zNonlinP η α β μ w := by rw [zNonlinPVec]
@[simp, grind =] theorem zNonlinPVec_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (w : PhaseSpace ι) (μ : ι) :
    zNonlinPVec η α β w μ = zNonlinP η α β μ w := by rw [zNonlinPVec_def]

/-- Invariant ratio `m = (1 + α^2 x^2 + β^2 p^2) / (x · p)` for Possibility 3. -/
noncomputable def zNonlinM (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) : ℝ :=
  (1 + α ^ 2 * minkowskiNormSq η xCov + β ^ 2 * minkowskiNormSq η pCov) /
    minkowskiInner η xCov pCov
theorem zNonlinM_def (η : Matrix ι ι ℝ) (α β : ℝ) (xCov : EuclideanSpace ℝ ι) :
    zNonlinM η α β xCov = fun pCov : EuclideanSpace ℝ ι ↦
      (1 + α ^ 2 * minkowskiNormSq η xCov + β ^ 2 * minkowskiNormSq η pCov) /
        minkowskiInner η xCov pCov := funext fun pCov ↦ by rw [zNonlinM]
@[simp, grind =] theorem zNonlinM_apply (η : Matrix ι ι ℝ) (α β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) :
    zNonlinM η α β xCov pCov =
      (1 + α ^ 2 * minkowskiNormSq η xCov + β ^ 2 * minkowskiNormSq η pCov) /
        minkowskiInner η xCov pCov := by rw [zNonlinM_def]

/-- Exact product identity `c(z) d(z) = α^2 z` for Possibility 3. -/
theorem zNonlinC_mul_zNonlinD (α β : ℝ) (w : PhaseSpace ι) :
    zNonlinC α β w * zNonlinD α β w = α ^ 2 * invZ w := by
  have hne : 1 + zNonlinRad α β w ≠ 0 := (one_add_zNonlinRad_pos α β w).ne'
  rw [zNonlinC_apply, zNonlinD_apply]; field_simp

/-- Product identity `b(z) c(z) = (√(1 + 4 α^2 β^2 z^2) - 1) / 2` for Possibility 3. -/
theorem zNonlinB_mul_zNonlinC (α β : ℝ) (w : PhaseSpace ι) :
    zNonlinB β w * zNonlinC α β w = (zNonlinRad α β w - 1) / 2 := by
  have hne : 1 + zNonlinRad α β w ≠ 0 := (one_add_zNonlinRad_pos α β w).ne'
  rw [zNonlinB_apply, zNonlinC_apply]; field_simp
  linear_combination -zNonlinRad_sq α β w

/-- Exact unimodular determinant identity `a(z) d(z) - b(z) c(z) = 1` for Possibility 3. -/
theorem zNonlin_det_eq_one (α β : ℝ) (w : PhaseSpace ι) :
    zNonlinA w * zNonlinD α β w - zNonlinB β w * zNonlinC α β w = 1 := by
  rw [zNonlinA_apply, one_mul, zNonlinD_apply, zNonlinB_mul_zNonlinC]; ring

/-- At `α = 0`, the momentum coordinate of Possibility 3 reduces identically to `ξ̄_μ`. -/
theorem zNonlinP_alpha_zero (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zNonlinP η 0 β μ w = coordXi μ w := by
  simp [zNonlinP_apply, zNonlinC_apply, zNonlinD_apply, zNonlinRad_apply]

/-- Continuity limit `lim_{α → 0} zNonlinP η α β μ w = ξ̄_μ(w)` in the flat limit. -/
theorem tendsto_zNonlinP_alpha_zero (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    Filter.Tendsto (fun α ↦ zNonlinP η α β μ w) (𝓝 0) (𝓝 (coordXi μ w)) := by
  have hcont : Continuous (fun α : ℝ ↦ zNonlinP η α β μ w) := by
    simp only [zNonlinP_apply, zNonlinC_apply, zNonlinD_apply, zNonlinRad_apply]
    refine Continuous.add ?_ ?_
    · refine Continuous.mul (Continuous.div (by fun_prop) ?_ fun α ↦ ?_) continuous_const
      · exact continuous_const.add (Real.continuous_sqrt.comp (by fun_prop))
      · exact (one_add_zNonlinRad_pos α β w).ne'
    · exact ((continuous_const.add (Real.continuous_sqrt.comp (by fun_prop))).div_const 2).mul
        continuous_const
  simpa only [zNonlinP_alpha_zero] using hcont.tendsto 0

/-- At `β = 0`, the position coordinate of Possibility 3 reduces identically to `ȳ_μ`. -/
theorem zNonlinX_beta_zero (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    zNonlinX η 0 μ w = coordYCov η μ w := by simp [zNonlinX_apply]

/-- At `β = 0`, the momentum coordinate of Possibility 3 reduces to `α^2 z ȳ_μ + ξ̄_μ`. -/
theorem zNonlinP_beta_zero (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) (w : PhaseSpace ι) :
    zNonlinP η α 0 μ w = α ^ 2 * invZ w * coordYCov η μ w + coordXi μ w := by
  have h1 : Real.sqrt (1 + 4 * α ^ 2 * 0 ^ 2 * invZ w ^ 2) = 1 := by norm_num
  rw [zNonlinP_apply, zNonlinC_apply, zNonlinD_apply, zNonlinRad_apply, h1]; ring

/-- Continuity limit `lim_{β → 0} zNonlinX η β μ w = ȳ_μ(w)` in the commutative limit. -/
theorem tendsto_zNonlinX_beta_zero (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    Filter.Tendsto (fun β ↦ zNonlinX η β μ w) (𝓝 0) (𝓝 (coordYCov η μ w)) := by
  have hcont : Continuous (fun β : ℝ ↦ zNonlinX η β μ w) := by
    simp only [zNonlinX_apply]; fun_prop
  simpa only [zNonlinX_beta_zero] using hcont.tendsto 0

/-- Continuity limit `lim_{β → 0} zNonlinP η α β μ w = α^2 z ȳ_μ + ξ̄_μ` in the commutative
limit. -/
theorem tendsto_zNonlinP_beta_zero (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) (w : PhaseSpace ι) :
    Filter.Tendsto (fun β : ℝ ↦ zNonlinP η α β μ w) (𝓝 0)
      (𝓝 (α ^ 2 * invZ w * coordYCov η μ w + coordXi μ w)) := by
  have hcont : Continuous (fun β : ℝ ↦ zNonlinP η α β μ w) := by
    simp only [zNonlinP_apply, zNonlinC_apply, zNonlinD_apply, zNonlinRad_apply]
    refine Continuous.add ?_ ?_
    · refine Continuous.mul (Continuous.div (by fun_prop) ?_ fun β ↦ ?_) continuous_const
      · exact continuous_const.add (Real.continuous_sqrt.comp (by fun_prop))
      · exact (one_add_zNonlinRad_pos α β w).ne'
    · exact ((continuous_const.add (Real.continuous_sqrt.comp (by fun_prop))).div_const 2).mul
        continuous_const
  simpa only [zNonlinP_beta_zero] using hcont.tendsto 0

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Raising `zNonlinX` with `η` recovers `zNonlinXCon` under `IsMinkowskiMetric η`. -/
theorem zNonlinXCon_eq_sum_eta_zNonlinX (hη : IsMinkowskiMetric η) (β : ℝ)
    (μ : ι) (w : PhaseSpace ι) :
    zNonlinXCon η β μ w = ∑ ρ, η μ ρ * zNonlinX η β ρ w := by
  have hy : coordY μ w = ∑ ρ, η μ ρ * coordYCov η ρ w := by
    simpa only [raiseVec_apply, coordYCov_apply, coordY_apply] using
      (raiseVec_lowerVec_apply hη w.1 μ).symm
  rw [zNonlinXCon_apply, hy, coordXiCon_eq_sum]
  simp only [zNonlinX_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by ring

/-- Raising `zNonlinP` with `η` recovers `zNonlinPCon` under `IsMinkowskiMetric η`. -/
theorem zNonlinPCon_eq_sum_eta_zNonlinP (hη : IsMinkowskiMetric η) (α β : ℝ)
    (μ : ι) (w : PhaseSpace ι) :
    zNonlinPCon η α β μ w = ∑ ρ, η μ ρ * zNonlinP η α β ρ w := by
  have hy : coordY μ w = ∑ ρ, η μ ρ * coordYCov η ρ w := by
    simpa only [raiseVec_apply, coordYCov_apply, coordY_apply] using
      (raiseVec_lowerVec_apply hη w.1 μ).symm
  rw [zNonlinPCon_apply, hy, coordXiCon_eq_sum]
  simp only [zNonlinP_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by ring

private theorem hasInvariantPartials_zNonlinRad (α β : ℝ) (w : PhaseSpace ι) :
    HasInvariantPartials η (zNonlinRad α β) w 0 0
      (4 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) := by
  have hz : HasInvariantPartials η invZ w 0 0 1 := hasInvariantPartials_invZ η w
  have hz2 : HasInvariantPartials η (fun w' ↦ invZ w' ^ 2) w 0 0 (2 * invZ w) := by
    have hmul := hz.mul hz
    have hfn : (fun w' : PhaseSpace ι ↦ invZ w' * invZ w') = fun w' ↦ invZ w' ^ 2 :=
      funext fun w' ↦ (sq (invZ w')).symm
    rw [hfn] at hmul; convert hmul using 1 <;> ring
  have harg : HasInvariantPartials η
      (fun w' ↦ 1 + 4 * α ^ 2 * β ^ 2 * invZ w' ^ 2) w 0 0 (8 * α ^ 2 * β ^ 2 * invZ w) := by
    convert (hasInvariantPartials_const η 1 w).add (hz2.const_mul (4 * α ^ 2 * β ^ 2)) using 1 <;>
      ring
  have hsqrt := harg.sqrt (zNonlinRad_arg_pos α β w).ne'
  rw [← zNonlinRad_def, ← zNonlinRad_apply] at hsqrt
  have hS : zNonlinRad α β w ≠ 0 := (zNonlinRad_pos α β w).ne'
  convert hsqrt using 1
  · ring
  · ring
  · field_simp; ring

/-- Master PDE-algebraic verification `AreAnsatzCoefficients` for Possibility 3, valid globally
for all `α, β ∈ ℝ` and all `w : PhaseSpace ι`. -/
theorem areAnsatzCoefficients_zNonlin (α β : ℝ) (w : PhaseSpace ι) :
    AreAnsatzCoefficients η α β
      zNonlinA (zNonlinB β) (zNonlinC α β) (zNonlinD α β) w
      0 0 0 0 0 (β ^ 2)
      0 0 (2 * α ^ 2 / (zNonlinRad α β w * (1 + zNonlinRad α β w)))
      0 0 (2 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) := by
  have hS : zNonlinRad α β w ≠ 0 := (zNonlinRad_pos α β w).ne'
  have hS1 : 1 + zNonlinRad α β w ≠ 0 := (one_add_zNonlinRad_pos α β w).ne'
  have hS_sq := zNonlinRad_sq α β w
  have ha : HasInvariantPartials η zNonlinA w 0 0 0 := by
    rw [zNonlinA_def]; exact hasInvariantPartials_const η 1 w
  have hb : HasInvariantPartials η (zNonlinB β) w 0 0 (β ^ 2) := by
    rw [zNonlinB_def]; simpa using (hasInvariantPartials_invZ η w).const_mul (β ^ 2)
  have hrad := hasInvariantPartials_zNonlinRad (η := η) α β w
  have hden : HasInvariantPartials η (fun w' : PhaseSpace ι ↦ 1 + zNonlinRad α β w') w 0 0
      (4 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) := by
    convert (hasInvariantPartials_const η 1 w).add hrad using 1 <;> ring
  have hd : HasInvariantPartials η (zNonlinD α β) w 0 0
      (2 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) := by
    have hfn : zNonlinD (ι := ι) α β = fun w' ↦ (1 / 2 : ℝ) * (1 + zNonlinRad α β w') :=
      funext fun w' ↦ by rw [zNonlinD_apply]; ring
    rw [hfn]; convert hden.const_mul (1 / 2 : ℝ) using 1
    · ring
    · ring
    · field_simp; ring
  have hc : HasInvariantPartials η (zNonlinC α β) w 0 0
      (2 * α ^ 2 / (zNonlinRad α β w * (1 + zNonlinRad α β w))) := by
    rw [zNonlinC_def]
    have hnum : HasInvariantPartials η (fun w' : PhaseSpace ι ↦ 2 * α ^ 2 * invZ w') w 0 0
        (2 * α ^ 2) := by simpa using (hasInvariantPartials_invZ η w).const_mul (2 * α ^ 2)
    convert hnum.div hden hS1 using 1
    · ring
    · ring
    · field_simp; linear_combination -α ^ 2 * hS_sq
  refine ⟨ha, hb, hc, hd, ?_, ?_, zNonlin_det_eq_one α β w⟩
  · rw [zNonlinA_apply]; ring
  · rw [zNonlinC_apply, zNonlinD_apply]; field_simp; linear_combination -2 * α ^ 2 * hS_sq

/-- Position-position Poisson bracket `{x_μ, x_ν} = β^2 (x_μ p_ν - x_ν p_μ)` for Possibility 3. -/
theorem canonicalBracket_zNonlinX_zNonlinX (hη : IsMinkowskiMetric η)
    (α β : ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (zNonlinX η β μ) (zNonlinX η β ν) w =
      β ^ 2 * (zNonlinX η β μ w * zNonlinP η α β ν w -
        zNonlinX η β ν w * zNonlinP η α β μ w) := by
  have hs := areAnsatzCoefficients_zNonlin (η := η) α β w
  simpa only [← zNonlinX_def, ← zNonlinP_def] using hs.canonicalBracket_ansatzX_ansatzX hη μ ν

/-- Momentum-momentum Poisson bracket `{p_μ, p_ν} = α^2 (x_μ p_ν - x_ν p_μ)` for Possibility 3. -/
theorem canonicalBracket_zNonlinP_zNonlinP (hη : IsMinkowskiMetric η)
    (α β : ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (zNonlinP η α β μ) (zNonlinP η α β ν) w =
      α ^ 2 * (zNonlinX η β μ w * zNonlinP η α β ν w -
        zNonlinX η β ν w * zNonlinP η α β μ w) := by
  have hs := areAnsatzCoefficients_zNonlin (η := η) α β w
  simpa only [← zNonlinX_def, ← zNonlinP_def] using hs.canonicalBracket_ansatzP_ansatzP hη μ ν

/-- General unimodular inverse identity `z = (a d + b c) (x · p) - a b p^2 - c d x^2` whenever
`a(w) d(w) - b(w) c(w) = 1`. -/
theorem ansatz_invZ_eq (hη : IsMinkowskiMetric η) (a b c d : PhaseSpace ι → ℝ)
    (w : PhaseSpace ι) (hdet : a w * d w - b w * c w = 1) :
    let xCov : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ ansatzX η a b μ w
    let pCov : EuclideanSpace ℝ ι := WithLp.toLp 2 fun μ ↦ ansatzP η c d μ w
    invZ w = (a w * d w + b w * c w) * minkowskiInner η xCov pCov -
      a w * b w * minkowskiNormSq η pCov - c w * d w * minkowskiNormSq η xCov := by
  intro xCov pCov
  have hdet_ne : a w * d w - b w * c w ≠ 0 := by rw [hdet]; exact one_ne_zero
  have hy : lowerVec η w.1 = d w • xCov - b w • pCov := by
    ext μ; have h := ansatz_inv_coordYCov η a b c d μ w hdet_ne
    rw [hdet, div_one, coordYCov_apply] at h
    simpa [xCov, pCov, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hxi : w.2 = a w • pCov - c w • xCov := by
    ext μ; have h := ansatz_inv_coordXi η a b c d μ w hdet_ne
    rw [hdet, div_one, coordXi_apply] at h
    simpa [xCov, pCov, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using h
  rw [← minkowskiInner_lowerVec_fst_snd hη w, hy, hxi,
    minkowskiInner_sub_left, minkowskiInner_sub_right, minkowskiInner_sub_right]
  simp only [minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_comm hη pCov xCov, ← minkowskiNormSq_def]; ring

/-- Linear-in-`d` identity `z = (2 d - 1) (x · p) - β^2 z p^2 - α^2 z x^2` for Possibility 3. -/
theorem zNonlin_invZ_linear_eq (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι) :
    invZ w = (2 * zNonlinD α β w - 1) *
        minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) -
      β ^ 2 * invZ w * minkowskiNormSq η (zNonlinPVec η α β w) -
      α ^ 2 * invZ w * minkowskiNormSq η (zNonlinXVec η β w) := by
  have hdet := zNonlin_det_eq_one α β w
  have hz := ansatz_invZ_eq hη zNonlinA (zNonlinB β) (zNonlinC α β) (zNonlinD α β) w hdet
  have hx : (WithLp.toLp 2 fun μ ↦ ansatzX η zNonlinA (zNonlinB β) μ w) = zNonlinXVec η β w := by
    ext μ; simp
  have hp : (WithLp.toLp 2 fun μ ↦ ansatzP η (zNonlinC α β) (zNonlinD α β) μ w) =
      zNonlinPVec η α β w := by ext μ; simp
  rw [hx, hp, zNonlinC_mul_zNonlinD] at hz
  have had_bc : zNonlinA w * zNonlinD α β w + zNonlinB β w * zNonlinC α β w =
      2 * zNonlinD α β w - 1 := by rw [zNonlinA_apply] at hdet ⊢; linarith
  rw [had_bc, zNonlinA_apply, one_mul, zNonlinB_apply] at hz; exact hz

/-- Square-root balance identity `(1 + α^2 x^2 + β^2 p^2) z = √(1 + 4 α^2 β^2 z^2) (x · p)` for
Possibility 3. -/
theorem zNonlin_invZ_sqrt_eq (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι) :
    (1 + α ^ 2 * minkowskiNormSq η (zNonlinXVec η β w) +
        β ^ 2 * minkowskiNormSq η (zNonlinPVec η α β w)) * invZ w =
      zNonlinRad α β w * minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) := by
  have hlin := zNonlin_invZ_linear_eq hη α β w
  have hd : 2 * zNonlinD α β w - 1 = zNonlinRad α β w := by rw [zNonlinD_apply]; ring
  rw [hd] at hlin; linarith

/-- Whenever `x · p ≠ 0`, `m · z = √(1 + 4 α^2 β^2 z^2)`. -/
theorem zNonlinM_mul_invZ_eq_rad (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (hxp : minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) ≠ 0) :
    zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w) * invZ w = zNonlinRad α β w := by
  rw [zNonlinM_apply, div_mul_eq_mul_div, div_eq_iff hxp]; exact zNonlin_invZ_sqrt_eq hη α β w

/-- Whenever `x · p ≠ 0`, `0 < m^2 - 4 α^2 β^2` and `(m^2 - 4 α^2 β^2) z^2 = 1`. -/
theorem zNonlinM_disc_mul_sq_eq_one (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (hxp : minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) ≠ 0) :
    0 < zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w) ^ 2 - 4 * α ^ 2 * β ^ 2 ∧
      (zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w) ^ 2 - 4 * α ^ 2 * β ^ 2) *
        invZ w ^ 2 = 1 := by
  set m := zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w)
  have hmz : m * invZ w = zNonlinRad α β w := zNonlinM_mul_invZ_eq_rad hη α β w hxp
  have hz_ne : invZ w ≠ 0 := fun hz0 ↦
    (zNonlinRad_pos α β w).ne (by rw [hz0, mul_zero] at hmz; exact hmz)
  have heq : (m ^ 2 - 4 * α ^ 2 * β ^ 2) * invZ w ^ 2 = 1 := by
    linear_combination (m * invZ w + zNonlinRad α β w) * hmz + zNonlinRad_sq α β w
  exact ⟨by nlinarith [sq_pos_of_ne_zero hz_ne], heq⟩

/-- Positive-branch inverse formula `z = (√(m^2 - 4 α^2 β^2))⁻¹` when `0 < z` and `x · p ≠ 0`. -/
theorem zNonlin_invZ_eq_of_pos (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (hz : 0 < invZ w) (hxp : minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) ≠ 0) :
    let m := zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w)
    0 < m ∧ 0 < m ^ 2 - 4 * α ^ 2 * β ^ 2 ∧
      invZ w = (Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2))⁻¹ := by
  intro m
  obtain ⟨hdisc, heq⟩ := zNonlinM_disc_mul_sq_eq_one hη α β w hxp
  have hmz : m * invZ w = zNonlinRad α β w := zNonlinM_mul_invZ_eq_rad hη α β w hxp
  have hm_pos : 0 < m := by nlinarith [zNonlinRad_pos α β w]
  set R := Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hdisc
  have hRz_sq : (R * invZ w) ^ 2 = 1 := by
    linear_combination invZ w ^ 2 * Real.sq_sqrt hdisc.le + heq
  have hRz_one : R * invZ w = 1 :=
    (sq_eq_one_iff.mp hRz_sq).resolve_right (by linarith [mul_pos hR_pos hz])
  have hR_ne : R ≠ 0 := hR_pos.ne'
  exact ⟨hm_pos, hdisc, by field_simp; linarith⟩

/-- Positive-branch formula `d = (√(m^2 - 4 α^2 β^2) + m) / (2 √(m^2 - 4 α^2 β^2))` when `0 < z`
and `x · p ≠ 0`. -/
theorem zNonlinD_eq_of_invZ_pos (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (hz : 0 < invZ w) (hxp : minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) ≠ 0) :
    let m := zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w)
    zNonlinD α β w = (Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2) + m) /
      (2 * Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2)) := by
  intro m
  obtain ⟨_, hdisc, hz_eq⟩ := zNonlin_invZ_eq_of_pos hη α β w hz hxp
  have hR_ne : Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdisc).ne'
  rw [zNonlinD_apply, ← zNonlinM_mul_invZ_eq_rad hη α β w hxp, hz_eq]; field_simp; ring

/-- Positive-branch formula `c = 2 α^2 / (√(m^2 - 4 α^2 β^2) + m)` when `0 < z` and
`x · p ≠ 0`. -/
theorem zNonlinC_eq_of_invZ_pos (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (hz : 0 < invZ w) (hxp : minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) ≠ 0) :
    let m := zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w)
    zNonlinC α β w = 2 * α ^ 2 / (Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2) + m) := by
  intro m
  obtain ⟨hm_pos, hdisc, hz_eq⟩ := zNonlin_invZ_eq_of_pos hη α β w hz hxp
  set R := Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hdisc
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hRm_ne : R + m ≠ 0 := (add_pos hR_pos hm_pos).ne'
  have hS1_ne : 1 + zNonlinRad α β w ≠ 0 := (one_add_zNonlinRad_pos α β w).ne'
  rw [zNonlinC_apply, div_eq_div_iff hS1_ne hRm_ne,
    ← zNonlinM_mul_invZ_eq_rad hη α β w hxp, hz_eq]
  field_simp; ring

/-- Negative-branch inverse formula `z = -(√(m^2 - 4 α^2 β^2))⁻¹` when `z < 0` and `x · p ≠ 0`. -/
theorem zNonlin_invZ_eq_of_neg (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (hz : invZ w < 0) (hxp : minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) ≠ 0) :
    let m := zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w)
    m < 0 ∧ 0 < m ^ 2 - 4 * α ^ 2 * β ^ 2 ∧
      invZ w = -(Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2))⁻¹ := by
  intro m
  obtain ⟨hdisc, heq⟩ := zNonlinM_disc_mul_sq_eq_one hη α β w hxp
  have hmz : m * invZ w = zNonlinRad α β w := zNonlinM_mul_invZ_eq_rad hη α β w hxp
  have hm_neg : m < 0 := by nlinarith [zNonlinRad_pos α β w]
  set R := Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hdisc
  have hRz_sq : (R * invZ w) ^ 2 = 1 := by
    linear_combination invZ w ^ 2 * Real.sq_sqrt hdisc.le + heq
  have hRz_neg_one : R * invZ w = -1 :=
    (sq_eq_one_iff.mp hRz_sq).resolve_left (by linarith [mul_neg_of_pos_of_neg hR_pos hz])
  have hR_ne : R ≠ 0 := hR_pos.ne'
  exact ⟨hm_neg, hdisc, by field_simp; linarith⟩

/-- Negative-branch formula `d = (√(m^2 - 4 α^2 β^2) - m) / (2 √(m^2 - 4 α^2 β^2))` when `z < 0`
and `x · p ≠ 0`. -/
theorem zNonlinD_eq_of_invZ_neg (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (hz : invZ w < 0) (hxp : minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) ≠ 0) :
    let m := zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w)
    zNonlinD α β w = (Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2) - m) /
      (2 * Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2)) := by
  intro m
  obtain ⟨_, hdisc, hz_eq⟩ := zNonlin_invZ_eq_of_neg hη α β w hz hxp
  have hR_ne : Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdisc).ne'
  rw [zNonlinD_apply, ← zNonlinM_mul_invZ_eq_rad hη α β w hxp, hz_eq]; field_simp; ring

/-- Negative-branch formula `c = -2 α^2 / (√(m^2 - 4 α^2 β^2) - m)` when `z < 0` and
`x · p ≠ 0`. -/
theorem zNonlinC_eq_of_invZ_neg (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (hz : invZ w < 0) (hxp : minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) ≠ 0) :
    let m := zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w)
    zNonlinC α β w = -(2 * α ^ 2) / (Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2) - m) := by
  intro m
  obtain ⟨hm_neg, hdisc, hz_eq⟩ := zNonlin_invZ_eq_of_neg hη α β w hz hxp
  set R := Real.sqrt (m ^ 2 - 4 * α ^ 2 * β ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hdisc
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hRm_ne : R - m ≠ 0 := (sub_pos.mpr (lt_trans hm_neg hR_pos)).ne'
  have hS1_ne : 1 + zNonlinRad α β w ≠ 0 := (one_add_zNonlinRad_pos α β w).ne'
  rw [zNonlinC_apply, div_eq_div_iff hS1_ne hRm_ne,
    ← zNonlinM_mul_invZ_eq_rad hη α β w hxp, hz_eq]
  field_simp; ring

/-- Darboux-variable expansion of `{x_μ, p_ν}` for Possibility 3:
`{x_μ, p_ν} = η_{μν} + (2 α^2 / (S (1 + S))) ȳ_μ ȳ_ν + (2 α^2 β^2 z / S) (ȳ_μ ξ̄_ν - ξ̄_μ ȳ_ν)
  + (β^2 (1 + S) / (2 S)) ξ̄_μ ξ̄_ν`, where `S = √(1 + 4 α^2 β^2 z^2)`. -/
theorem canonicalBracket_zNonlinX_zNonlinP_darboux (hη : IsMinkowskiMetric η)
    (α β : ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (zNonlinX η β μ) (zNonlinP η α β ν) w =
      η μ ν + (2 * α ^ 2 / (zNonlinRad α β w * (1 + zNonlinRad α β w))) *
          coordYCov η μ w * coordYCov η ν w +
        (2 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) *
          (coordYCov η μ w * coordXi ν w - coordXi μ w * coordYCov η ν w) +
        (β ^ 2 * (1 + zNonlinRad α β w) / (2 * zNonlinRad α β w)) *
          coordXi μ w * coordXi ν w := by
  have hs := areAnsatzCoefficients_zNonlin (η := η) α β w
  have hac : canonicalBracket zNonlinA (zNonlinC α β) w = 0 := by
    rw [hs.ha.canonicalBracket_eq hη hs.hc]; ring
  have had : canonicalBracket zNonlinA (zNonlinD α β) w = 0 := by
    rw [hs.ha.canonicalBracket_eq hη hs.hd]; ring
  have hbc : canonicalBracket (zNonlinB β) (zNonlinC α β) w = 0 := by
    rw [hs.hb.canonicalBracket_eq hη hs.hc]; ring
  have hbd : canonicalBracket (zNonlinB β) (zNonlinD α β) w = 0 := by
    rw [hs.hb.canonicalBracket_eq hη hs.hd]; ring
  rw [zNonlinX_def, zNonlinP_def, canonicalBracket_ansatzX_ansatzP hη hs.ha hs.hb hs.hc hs.hd μ ν,
    hac, had, hbc, hbd, hs.eq_s3, zNonlinA_apply, zNonlinB_apply, zNonlinC_apply, zNonlinD_apply]
  simp only [mul_zero, add_zero, zero_add, sub_zero, zero_sub, one_mul]
  have hS : zNonlinRad α β w ≠ 0 := (zNonlinRad_pos α β w).ne'
  have hS1 : 1 + zNonlinRad α β w ≠ 0 := (one_add_zNonlinRad_pos α β w).ne'
  field_simp
  linear_combination
    (coordXi μ w * coordXi ν w * β ^ 2 * (1 + zNonlinRad α β w)) * zNonlinRad_sq α β w

/-- Global physical-variable mixed Poisson bracket identity for Possibility 3:
`{x_μ, p_ν} = η_{μν} + α^2 x_μ x_ν + β^2 p_μ p_ν - (4 α^2 β^2 z / √(1 + 4 α^2 β^2 z^2)) x_ν p_μ`,
valid for all `α, β ∈ ℝ` and all `w : PhaseSpace ι`. -/
theorem canonicalBracket_zNonlinX_zNonlinP (hη : IsMinkowskiMetric η)
    (α β : ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (zNonlinX η β μ) (zNonlinP η α β ν) w =
      η μ ν + α ^ 2 * zNonlinX η β μ w * zNonlinX η β ν w +
        β ^ 2 * zNonlinP η α β μ w * zNonlinP η α β ν w -
        (4 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) *
          zNonlinX η β ν w * zNonlinP η α β μ w := by
  rw [canonicalBracket_zNonlinX_zNonlinP_darboux hη α β μ ν w]
  have hS : zNonlinRad α β w ≠ 0 := (zNonlinRad_pos α β w).ne'
  have hS1 : 1 + zNonlinRad α β w ≠ 0 := (one_add_zNonlinRad_pos α β w).ne'
  have hS_sq := zNonlinRad_sq α β w
  have hcd := zNonlinC_mul_zNonlinD α β w
  have hbc := zNonlinB_mul_zNonlinC α β w
  have hx : ∀ τ, zNonlinX η β τ w = coordYCov η τ w + zNonlinB β w * coordXi τ w := fun τ ↦ by
    rw [zNonlinX_apply, zNonlinB_apply]
  rw [hx μ, hx ν, zNonlinP_apply η α β μ w, zNonlinP_apply η α β ν w]
  have hc1 : α ^ 2 + β ^ 2 * zNonlinC α β w ^ 2 -
      (4 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) * zNonlinC α β w =
      2 * α ^ 2 / (zNonlinRad α β w * (1 + zNonlinRad α β w)) := by
    have hbc2 : β ^ 2 * zNonlinC α β w ^ 2 =
        α ^ 2 * (zNonlinRad α β w - 1) / (1 + zNonlinRad α β w) := by
      rw [zNonlinC_apply]; field_simp; linear_combination -α ^ 2 * hS_sq
    have hbc_z : β ^ 2 * invZ w * zNonlinC α β w = (zNonlinRad α β w - 1) / 2 := by
      rwa [← zNonlinB_apply]
    have h4 : (4 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) * zNonlinC α β w =
        2 * α ^ 2 * (zNonlinRad α β w - 1) / zNonlinRad α β w := by
      calc (4 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) * zNonlinC α β w =
          (4 * α ^ 2 / zNonlinRad α β w) * (β ^ 2 * invZ w * zNonlinC α β w) := by ring
        _ = 2 * α ^ 2 * (zNonlinRad α β w - 1) / zNonlinRad α β w := by rw [hbc_z]; ring
    rw [hbc2, h4]; field_simp; ring
  have hc2 : α ^ 2 * zNonlinB β w + β ^ 2 * (zNonlinC α β w * zNonlinD α β w) -
      (4 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) * (zNonlinB β w * zNonlinC α β w) =
      2 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w := by
    rw [hcd, hbc, zNonlinB_apply]; field_simp; ring
  have hc3 : α ^ 2 * zNonlinB β w + β ^ 2 * (zNonlinC α β w * zNonlinD α β w) -
      (4 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) * zNonlinD α β w =
      -(2 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) := by
    rw [hcd, zNonlinB_apply, zNonlinD_apply]; field_simp; ring
  have hc4 : α ^ 2 * zNonlinB β w ^ 2 + β ^ 2 * zNonlinD α β w ^ 2 -
      (4 * α ^ 2 * β ^ 2 * invZ w / zNonlinRad α β w) * (zNonlinB β w * zNonlinD α β w) =
      β ^ 2 * (1 + zNonlinRad α β w) / (2 * zNonlinRad α β w) := by
    rw [zNonlinB_apply, zNonlinD_apply]; field_simp
    linear_combination β ^ 2 * (2 + zNonlinRad α β w) * hS_sq
  linear_combination
    -(coordYCov η μ w * coordYCov η ν w) * hc1 - (coordYCov η μ w * coordXi ν w) * hc2 -
      (coordXi μ w * coordYCov η ν w) * hc3 - (coordXi μ w * coordXi ν w) * hc4

/-- Invariant-ratio form of `{x_μ, p_ν}` for Possibility 3 whenever `x · p ≠ 0`:
`{x_μ, p_ν} = η_{μν} + k_1 x_μ x_ν + k_2 p_μ p_ν + k_3(m) x_ν p_μ` with repaired `k_1 = α^2`,
`k_2 = β^2`, and `k_3(m) = -4 α^2 β^2 / m`. -/
theorem canonicalBracket_zNonlinX_zNonlinP_m (hη : IsMinkowskiMetric η)
    (α β : ℝ) (μ ν : ι) (w : PhaseSpace ι)
    (hxp : minkowskiInner η (zNonlinXVec η β w) (zNonlinPVec η α β w) ≠ 0) :
    let m := zNonlinM η α β (zNonlinXVec η β w) (zNonlinPVec η α β w)
    canonicalBracket (zNonlinX η β μ) (zNonlinP η α β ν) w =
      η μ ν + zNonlinK1 α * zNonlinX η β μ w * zNonlinX η β ν w +
        zNonlinK2 β * zNonlinP η α β μ w * zNonlinP η α β ν w +
        zNonlinK3 α β m * zNonlinX η β ν w * zNonlinP η α β μ w := by
  intro m
  have hmz : m * invZ w = zNonlinRad α β w := zNonlinM_mul_invZ_eq_rad hη α β w hxp
  have hm_ne : m ≠ 0 := fun hm0 ↦
    (zNonlinRad_pos α β w).ne (by rw [hm0, zero_mul] at hmz; exact hmz)
  have hz_ne : invZ w ≠ 0 := fun hz0 ↦
    (zNonlinRad_pos α β w).ne (by rw [hz0, mul_zero] at hmz; exact hmz)
  have hS_ne : zNonlinRad α β w ≠ 0 := (zNonlinRad_pos α β w).ne'
  rw [canonicalBracket_zNonlinX_zNonlinP hη α β μ ν w, zNonlinK1_apply, zNonlinK2_apply,
    zNonlinK3_apply, ← hmz]
  field_simp; ring

/-- In the flat limit `α = 0`, Possibility 3 satisfies `IsSnyderBrackets`. -/
theorem isSnyderBrackets_zNonlin_alpha_zero (hη : IsMinkowskiMetric η)
    (β : ℝ) (w : PhaseSpace ι) :
    IsSnyderBrackets η β (zNonlinX η β) (zNonlinP η 0 β) w where
  xx μ ν := canonicalBracket_zNonlinX_zNonlinX hη 0 β μ ν w
  pp μ ν := by simpa using canonicalBracket_zNonlinP_zNonlinP hη 0 β μ ν w
  xp μ ν := by simpa using canonicalBracket_zNonlinX_zNonlinP hη 0 β μ ν w

/-- In the commutative limit `β = 0`, Possibility 3 satisfies `IsDeSitterBrackets`. -/
theorem isDeSitterBrackets_zNonlin_beta_zero (hη : IsMinkowskiMetric η)
    (α : ℝ) (w : PhaseSpace ι) :
    IsDeSitterBrackets η α (zNonlinX η 0) (zNonlinP η α 0) w where
  xx μ ν := by simpa using canonicalBracket_zNonlinX_zNonlinX hη α 0 μ ν w
  pp μ ν := canonicalBracket_zNonlinP_zNonlinP hη α 0 μ ν w
  xp μ ν := by simpa using canonicalBracket_zNonlinX_zNonlinP hη α 0 μ ν w

end Possibility3

/-! ### 2. `v`-Dependent Realization -/

section VDependent

variable {ι : Type*} [Fintype ι]

/-- Bundled covariant position vector `x_μ(w)` of the `v`-dependent realization. -/
noncomputable def vDepXVec (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ vDepX η β μ w
theorem vDepXVec_def (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) :
    vDepXVec η β w = WithLp.toLp 2 fun μ ↦ vDepX η β μ w := by rw [vDepXVec]
@[simp, grind =] theorem vDepXVec_apply (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) (μ : ι) :
    vDepXVec η β w μ = vDepX η β μ w := by rw [vDepXVec_def]

/-- Bundled covariant momentum vector `p_μ(w)` of the `v`-dependent realization. -/
noncomputable def vDepPVec (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ vDepP η α β μ w
theorem vDepPVec_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    vDepPVec η α β w = WithLp.toLp 2 fun μ ↦ vDepP η α β μ w := by rw [vDepPVec]
@[simp, grind =] theorem vDepPVec_apply (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) (μ : ι) :
    vDepPVec η α β w μ = vDepP η α β μ w := by rw [vDepPVec_def]

private theorem vDepX_eq_ansatzX (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    vDepX η β μ =
      ansatzX η (fun w' ↦ Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w'.2)) (fun _ ↦ 0) μ := by
  ext w; simp [vDepX_apply, ansatzX_apply, mul_comm]

private theorem vDepP_eq_ansatzP (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    vDepP η α β μ =
      ansatzP η (fun w' ↦ -(α / β) * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w'.2))
        (fun w' ↦ 1 / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w'.2)) μ := by
  ext w; simp only [vDepP_apply, ansatzP_apply]; ring

/-- Key covariant linear combination `β p_μ + α x_μ = (β / √(1 - β^2 ξ̄^2)) ξ̄_μ` when `β ≠ 0`. -/
theorem vDep_linComb_cov (η : Matrix ι ι ℝ) {α β : ℝ} (hβ : β ≠ 0) (μ : ι) (w : PhaseSpace ι)
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    β * vDepP η α β μ w + α * vDepX η β μ w =
      (β / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)) * coordXi μ w := by
  have hS : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  rw [vDepP_apply, vDepX_apply]; field_simp; ring

private theorem vDep_linComb_vec (η : Matrix ι ι ℝ) {α β : ℝ} (hβ : β ≠ 0) (w : PhaseSpace ι)
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    β • vDepPVec η α β w + α • vDepXVec η β w =
      (β / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)) • w.2 := by
  ext μ; simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vDepPVec_apply, vDepXVec_apply,
    coordXi_apply] using vDep_linComb_cov η hβ μ w hdom

/-- Reciprocal norm identity `1 + (β p + α x)^2 = (1 - β^2 ξ̄^2)⁻¹` on `0 < 1 - β^2 ξ̄^2`. -/
theorem vDep_one_add_normSq_linComb (η : Matrix ι ι ℝ) {α β : ℝ} (hβ : β ≠ 0) (w : PhaseSpace ι)
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    1 + minkowskiNormSq η (β • vDepPVec η α β w + α • vDepXVec η β w) =
      (1 - β ^ 2 * minkowskiNormSq η w.2)⁻¹ := by
  have hS_ne : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hdom_ne : 1 - β ^ 2 * minkowskiNormSq η w.2 ≠ 0 := hdom.ne'
  rw [vDep_linComb_vec η hβ w hdom, minkowskiNormSq_smul]; field_simp
  rw [Real.sq_sqrt hdom.le]; ring

/-- Non-existence of a finite commutative limit `β → 0` (`β ≠ 0`) for `vDepP` whenever `α ≠ 0` and
`ȳ_μ(w) ≠ 0`. -/
theorem not_exists_tendsto_vDepP_beta_zero (η : Matrix ι ι ℝ) {α : ℝ} (hα : α ≠ 0)
    (μ : ι) (w : PhaseSpace ι) (hy : coordYCov η μ w ≠ 0) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun β ↦ vDepP η α β μ w) (𝓝[≠] 0) (𝓝 L) := by
  have heq : (fun β ↦ vDepP η α β μ w) = fun β ↦
      ((-α) / β) * (coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)) +
        coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by
    ext β; rw [vDepP_apply]; ring
  rw [heq]
  have hg : Continuous (fun β : ℝ ↦
      coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)) :=
    continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))
  have hg0 : Filter.Tendsto
      (fun β : ℝ ↦ coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2))
      (𝓝[≠] 0) (𝓝 (coordYCov η μ w)) := by simpa using (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh_at : ContinuousAt
      (fun β : ℝ ↦ coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)) 0 :=
    continuousAt_const.div ((Real.continuous_sqrt.comp (by fun_prop)).continuousAt) (by norm_num)
  have hh0 : Filter.Tendsto
      (fun β : ℝ ↦ coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2))
      (𝓝[≠] 0) (𝓝 (coordXi μ w)) := by simpa using hh_at.tendsto.mono_left nhdsWithin_le_nhds
  exact not_exists_tendsto_div_add_nhdsWithin_zero (neg_ne_zero.mpr hα) hy hg0 hh0

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Any two phase-space functions depending only on `v` commute under `canonicalBracket`. -/
theorem HasInvariantPartials.canonicalBracket_eq_zero_of_vOnly (hη : IsMinkowskiMetric η)
    {a b : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {dva dvb : ℝ}
    (ha : HasInvariantPartials η a w 0 dva 0) (hb : HasInvariantPartials η b w 0 dvb 0) :
    canonicalBracket a b w = 0 := by rw [ha.canonicalBracket_eq hη hb]; ring

/-- When `(a, b, c, d)` depend only on `v`, `AreAnsatzCoefficients` reduces to `-a ∂_v a = β^2`,
`-c ∂_v c = α^2`, and `a d - b c = 1`. -/
theorem areAnsatzCoefficients_vOnly_iff {α β : ℝ} {a b c d : PhaseSpace ι → ℝ}
    {w : PhaseSpace ι} {dva dvb dvc dvd : ℝ}
    (ha : HasInvariantPartials η a w 0 dva 0) (hb : HasInvariantPartials η b w 0 dvb 0)
    (hc : HasInvariantPartials η c w 0 dvc 0) (hd : HasInvariantPartials η d w 0 dvd 0) :
    AreAnsatzCoefficients η α β a b c d w 0 dva 0 0 dvb 0 0 dvc 0 0 dvd 0 ↔
      -a w * dva = β ^ 2 ∧ -c w * dvc = α ^ 2 ∧ a w * d w - b w * c w = 1 := by
  constructor
  · rintro ⟨_, _, _, _, hs1, hs2, hs3⟩; exact ⟨by linarith, by linarith, hs3⟩
  · rintro ⟨hs1, hs2, hs3⟩; exact ⟨ha, hb, hc, hd, by linarith, by linarith, hs3⟩

/-- General square-root family `a = √(k_1 - 2 β^2 v)`, `b = 0`, `c = s √(k_2 - 2 α^2 v)`
(`s^2 = 1`), `d = 1 / √(k_1 - 2 β^2 v)` solving the `v`-dependent master system. -/
theorem areAnsatzCoefficients_vOnly_sqrt (hη : IsMinkowskiMetric η)
    {α β k₁ k₂ s : ℝ} {w : PhaseSpace ι} (hs : s ^ 2 = 1)
    (hk₁ : 0 < k₁ - 2 * β ^ 2 * invV η w) (hk₂ : 0 < k₂ - 2 * α ^ 2 * invV η w) :
    AreAnsatzCoefficients η α β
      (fun w' ↦ Real.sqrt (k₁ - 2 * β ^ 2 * invV η w')) (fun _ ↦ 0)
      (fun w' ↦ s * Real.sqrt (k₂ - 2 * α ^ 2 * invV η w'))
      (fun w' ↦ 1 / Real.sqrt (k₁ - 2 * β ^ 2 * invV η w')) w
      0 (-(β ^ 2) / Real.sqrt (k₁ - 2 * β ^ 2 * invV η w)) 0 0 0 0
      0 (-(s * α ^ 2) / Real.sqrt (k₂ - 2 * α ^ 2 * invV η w)) 0
      0 (β ^ 2 / Real.sqrt (k₁ - 2 * β ^ 2 * invV η w) ^ 3) 0 := by
  have hA_ne : Real.sqrt (k₁ - 2 * β ^ 2 * invV η w) ≠ 0 := (Real.sqrt_pos.mpr hk₁).ne'
  have hC_ne : Real.sqrt (k₂ - 2 * α ^ 2 * invV η w) ≠ 0 := (Real.sqrt_pos.mpr hk₂).ne'
  have hv := hasInvariantPartials_invV hη w
  have hg₁ : HasInvariantPartials η
      (fun w' ↦ k₁ - 2 * β ^ 2 * invV η w') w 0 (-(2 * β ^ 2)) 0 := by
    simpa using (hasInvariantPartials_const η k₁ w).sub (hv.const_mul (2 * β ^ 2))
  have hg₂ : HasInvariantPartials η
      (fun w' ↦ k₂ - 2 * α ^ 2 * invV η w') w 0 (-(2 * α ^ 2)) 0 := by
    simpa using (hasInvariantPartials_const η k₂ w).sub (hv.const_mul (2 * α ^ 2))
  have ha : HasInvariantPartials η (fun w' ↦ Real.sqrt (k₁ - 2 * β ^ 2 * invV η w')) w
      0 (-(β ^ 2) / Real.sqrt (k₁ - 2 * β ^ 2 * invV η w)) 0 := by
    convert hg₁.sqrt hk₁.ne' using 1
    · ring
    · field_simp
    · ring
  have hb : HasInvariantPartials η (fun _ ↦ (0 : ℝ)) w 0 0 0 := hasInvariantPartials_const η 0 w
  have hc : HasInvariantPartials η (fun w' ↦ s * Real.sqrt (k₂ - 2 * α ^ 2 * invV η w')) w
      0 (-(s * α ^ 2) / Real.sqrt (k₂ - 2 * α ^ 2 * invV η w)) 0 := by
    convert (hg₂.sqrt hk₂.ne').const_mul s using 1
    · ring
    · field_simp
    · ring
  have hd : HasInvariantPartials η (fun w' ↦ 1 / Real.sqrt (k₁ - 2 * β ^ 2 * invV η w')) w
      0 (β ^ 2 / Real.sqrt (k₁ - 2 * β ^ 2 * invV η w) ^ 3) 0 := by
    convert (hasInvariantPartials_const η 1 w).div ha hA_ne using 1
    · ring
    · field_simp; ring
    · ring
  rw [areAnsatzCoefficients_vOnly_iff ha hb hc hd]
  exact ⟨by field_simp, by field_simp; linear_combination α ^ 2 * hs, by field_simp; ring⟩

/-- Master PDE-algebraic verification `AreAnsatzCoefficients` for the `v`-dependent realization
(`k_1 = 1`, `k_2 = α^2 / β^2`, `c = -(α/β) a`) on `0 < 1 - β^2 ξ̄^2` when `β ≠ 0`. -/
theorem areAnsatzCoefficients_vDep (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (w : PhaseSpace ι) (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    let a : PhaseSpace ι → ℝ := fun w' ↦ Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w'.2)
    let S := Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)
    AreAnsatzCoefficients η α β
      a (fun _ ↦ 0) (fun w' ↦ -(α / β) * a w') (fun w' ↦ 1 / a w') w
      0 (-(β ^ 2) / S) 0 0 0 0 0 (α * β / S) 0 0 (β ^ 2 / S ^ 3) 0 := by
  intro a S
  have ha_eq : a = fun w' ↦ Real.sqrt (1 - 2 * β ^ 2 * invV η w') := by
    ext w'; dsimp only [a]; rw [invV_eq_minkowskiNormSq]; ring_nf
  have hS_eq : S = Real.sqrt (1 - 2 * β ^ 2 * invV η w) := by
    dsimp only [S]; rw [invV_eq_minkowskiNormSq]; ring_nf
  have hk₁ : 0 < 1 - 2 * β ^ 2 * invV η w := by rw [invV_eq_minkowskiNormSq]; linarith
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hv := hasInvariantPartials_invV hη w
  have hg : HasInvariantPartials η (fun w' ↦ 1 - 2 * β ^ 2 * invV η w') w 0 (-(2 * β ^ 2)) 0 := by
    simpa using (hasInvariantPartials_const η 1 w).sub (hv.const_mul (2 * β ^ 2))
  have ha : HasInvariantPartials η a w 0 (-(β ^ 2) / S) 0 := by
    rw [ha_eq, hS_eq]; convert hg.sqrt hk₁.ne' using 1
    · ring
    · field_simp
    · ring
  have hb : HasInvariantPartials η (fun _ ↦ (0 : ℝ)) w 0 0 0 := hasInvariantPartials_const η 0 w
  have hc : HasInvariantPartials η (fun w' ↦ -(α / β) * a w') w 0 (α * β / S) 0 := by
    convert ha.const_mul (-(α / β)) using 1
    · ring
    · field_simp
    · ring
  have ha_w : a w = S := rfl
  have hd : HasInvariantPartials η (fun w' ↦ 1 / a w') w 0 (β ^ 2 / S ^ 3) 0 := by
    convert (hasInvariantPartials_const η 1 w).div ha (ha_w ▸ hS_ne) using 1
    · ring
    · rw [ha_w]; field_simp; ring
    · ring
  rw [areAnsatzCoefficients_vOnly_iff ha hb hc hd, ha_w]
  exact ⟨by field_simp, by field_simp, by field_simp; ring⟩

/-- Two-sided left inverse and forward domain preservation for the `v`-dependent realization on
`{w | 0 < 1 - β^2 ξ̄^2}` when `β ≠ 0`. -/
theorem vDep_leftInv (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0) (w : PhaseSpace ι)
    (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    let xCov := vDepXVec η β w
    let pCov := vDepPVec η α β w
    0 < 1 + minkowskiNormSq η (β • pCov + α • xCov) ∧
      (raiseVec η (vDepInvY η α β xCov pCov), vDepInvXi η α β xCov pCov) = w := by
  intro xCov pCov
  have hnorm := vDep_one_add_normSq_linComb η (α := α) hβ w hdom
  have hdom' : 0 < 1 + minkowskiNormSq η (β • pCov + α • xCov) := by
    rw [hnorm]; exact inv_pos.mpr hdom
  have hS_ne : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hsqrt_inv : Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov)) =
      (Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2))⁻¹ := by rw [hnorm, Real.sqrt_inv]
  have hy_cov : vDepInvY η α β xCov pCov = lowerVec η w.1 := by
    ext μ; rw [vDepInvY_apply, hsqrt_inv, vDepXVec_apply, vDepX_apply, coordYCov_apply]
    field_simp
  have hxi : vDepInvXi η α β xCov pCov = w.2 := by
    ext μ; rw [vDepInvXi_apply, hsqrt_inv]
    simp only [xCov, pCov, vDepPVec_apply, vDepXVec_apply]
    rw [vDep_linComb_cov η (α := α) hβ μ w hdom, coordXi_apply]; field_simp
  exact ⟨hdom', Prod.ext (by rw [hy_cov, raiseVec_lowerVec hη]) hxi⟩

/-- Two-sided right inverse and inverse domain preservation for the `v`-dependent realization on
`{(xCov, pCov) | 0 < 1 + (β p + α x)^2}` when `β ≠ 0`. -/
theorem vDep_rightInv (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (xCov pCov : EuclideanSpace ℝ ι)
    (hdom : 0 < 1 + minkowskiNormSq η (β • pCov + α • xCov)) :
    let w' : PhaseSpace ι := (raiseVec η (vDepInvY η α β xCov pCov), vDepInvXi η α β xCov pCov)
    0 < 1 - β ^ 2 * minkowskiNormSq η w'.2 ∧
      vDepXVec η β w' = xCov ∧ vDepPVec η α β w' = pCov := by
  intro w'
  set u := β • pCov + α • xCov
  set R := Real.sqrt (1 + minkowskiNormSq η u)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hdom
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hR_sq : R ^ 2 = 1 + minkowskiNormSq η u := Real.sq_sqrt hdom.le
  have hxi_vec : w'.2 = (1 / (β * R)) • u := by
    ext μ; simp only [w', vDepInvXi_apply, u, R, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp
  have hdom_eq : 1 - β ^ 2 * minkowskiNormSq η w'.2 = (R ^ 2)⁻¹ := by
    rw [hxi_vec, minkowskiNormSq_smul]
    have hnu : minkowskiNormSq η u = R ^ 2 - 1 := by linarith [hR_sq]
    rw [hnu]; field_simp; ring
  have hsqrt_eq : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w'.2) = R⁻¹ := by
    rw [hdom_eq, Real.sqrt_inv, Real.sqrt_sq hR_pos.le]
  have hy_cov : ∀ μ, coordYCov η μ w' = xCov μ * R := fun μ ↦ by
    simp only [w', coordYCov_apply, lowerVec_raiseVec hη, vDepInvY_apply, u, R]
  refine ⟨by rw [hdom_eq]; positivity, ?_, ?_⟩
  · ext μ; rw [vDepXVec_apply, vDepX_apply, hy_cov μ, hsqrt_eq]; field_simp
  · ext μ; rw [vDepPVec_apply, vDepP_apply, hy_cov μ, hsqrt_eq]
    have hxi_μ : coordXi μ w' = (1 / β) * (β * pCov μ + α * xCov μ) / R := by
      simp only [w', coordXi_apply, vDepInvXi_apply, u, R]
    rw [hxi_μ]; field_simp; ring

/-- Repaired Darboux-variable expansion of `{x_μ, p_ν}` for the `v`-dependent realization:
`{x_μ, p_ν} = η_{μν} - α β (ȳ_μ ξ̄_ν - ξ̄_μ ȳ_ν) + β^2 ξ̄_μ ξ̄_ν / (1 - β^2 ξ̄^2)`. -/
theorem canonicalBracket_vDepX_vDepP_darboux (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (μ ν : ι) (w : PhaseSpace ι) (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    canonicalBracket (vDepX η β μ) (vDepP η α β ν) w =
      η μ ν - α * β * (coordYCov η μ w * coordXi ν w - coordXi μ w * coordYCov η ν w) +
        β ^ 2 * coordXi μ w * coordXi ν w / (1 - β ^ 2 * minkowskiNormSq η w.2) := by
  have hs := areAnsatzCoefficients_vDep hη (α := α) hβ w hdom
  have hS_ne : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hdom_ne : 1 - β ^ 2 * minkowskiNormSq η w.2 ≠ 0 := hdom.ne'
  rw [vDepX_eq_ansatzX, vDepP_eq_ansatzP,
    canonicalBracket_ansatzX_ansatzP hη hs.ha hs.hb hs.hc hs.hd μ ν,
    hs.ha.canonicalBracket_eq_zero_of_vOnly hη hs.hc,
    hs.ha.canonicalBracket_eq_zero_of_vOnly hη hs.hd,
    hs.hb.canonicalBracket_eq_zero_of_vOnly hη hs.hc,
    hs.hb.canonicalBracket_eq_zero_of_vOnly hη hs.hd, hs.eq_s3]
  dsimp only; simp only [mul_zero, add_zero, zero_add, sub_zero, zero_sub, one_mul]
  field_simp; rw [Real.sq_sqrt hdom.le]; ring

/-- Repaired factored physical-variable expansion of `{x_μ, p_ν}` for the `v`-dependent
realization:
`{x_μ, p_ν} = η_{μν} - α β (x_μ p_ν - x_ν p_μ) + β^2 (p_μ + (α/β) x_μ) (p_ν + (α/β) x_ν)`. -/
theorem canonicalBracket_vDepX_vDepP_factored (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (μ ν : ι) (w : PhaseSpace ι) (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    canonicalBracket (vDepX η β μ) (vDepP η α β ν) w =
      η μ ν - α * β * (vDepX η β μ w * vDepP η α β ν w - vDepX η β ν w * vDepP η α β μ w) +
        β ^ 2 * (vDepP η α β μ w + (α / β) * vDepX η β μ w) *
          (vDepP η α β ν w + (α / β) * vDepX η β ν w) := by
  rw [canonicalBracket_vDepX_vDepP_darboux hη hβ μ ν w hdom]
  have hS_ne : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hdom_ne : 1 - β ^ 2 * minkowskiNormSq η w.2 ≠ 0 := hdom.ne'
  simp only [vDepX_apply, vDepP_apply]; field_simp; rw [Real.sq_sqrt hdom.le]; ring

/-- Exact Snyder-de Sitter mixed Poisson bracket `{x_μ, p_ν}` for the `v`-dependent
realization. -/
theorem canonicalBracket_vDepX_vDepP (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (μ ν : ι) (w : PhaseSpace ι) (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    canonicalBracket (vDepX η β μ) (vDepP η α β ν) w =
      η μ ν + β ^ 2 * vDepP η α β μ w * vDepP η α β ν w +
        α ^ 2 * vDepX η β μ w * vDepX η β ν w +
        2 * α * β * vDepP η α β μ w * vDepX η β ν w := by
  rw [canonicalBracket_vDepX_vDepP_factored hη hβ μ ν w hdom]; field_simp; ring

/-- The `v`-dependent realization `(vDepX, vDepP)` satisfies `IsSnyderDeSitterBrackets` on
`0 < 1 - β^2 ξ̄^2` whenever `β ≠ 0`. -/
theorem isSnyderDeSitterBrackets_vDep (hη : IsMinkowskiMetric η) {α β : ℝ} (hβ : β ≠ 0)
    (w : PhaseSpace ι) (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    IsSnyderDeSitterBrackets η α β (vDepX η β) (vDepP η α β) w where
  xx μ ν := by
    have hs := areAnsatzCoefficients_vDep hη (α := α) hβ w hdom
    simpa only [← vDepX_eq_ansatzX, ← vDepP_eq_ansatzP] using
      hs.canonicalBracket_ansatzX_ansatzX hη μ ν
  pp μ ν := by
    have hs := areAnsatzCoefficients_vDep hη (α := α) hβ w hdom
    simpa only [← vDepX_eq_ansatzX, ← vDepP_eq_ansatzP] using
      hs.canonicalBracket_ansatzP_ansatzP hη μ ν
  xp μ ν := canonicalBracket_vDepX_vDepP hη hβ μ ν w hdom

end VDependent

/-! ### 3. `u`-Dependent Realization -/

section UDependent

variable {ι : Type*} [Fintype ι]

/-- Bundled covariant position vector `x_μ(w)` of the `u`-dependent realization. -/
noncomputable def uDepXVec (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ uDepX η α β μ w
theorem uDepXVec_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    uDepXVec η α β w = WithLp.toLp 2 fun μ ↦ uDepX η α β μ w := by rw [uDepXVec]
@[simp, grind =] theorem uDepXVec_apply (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) (μ : ι) :
    uDepXVec η α β w μ = uDepX η α β μ w := by rw [uDepXVec_def]

/-- Bundled covariant momentum vector `p_μ(w)` of the `u`-dependent realization. -/
noncomputable def uDepPVec (η : Matrix ι ι ℝ) (α : ℝ) (w : PhaseSpace ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ uDepP η α μ w
theorem uDepPVec_def (η : Matrix ι ι ℝ) (α : ℝ) (w : PhaseSpace ι) :
    uDepPVec η α w = WithLp.toLp 2 fun μ ↦ uDepP η α μ w := by rw [uDepPVec]
@[simp, grind =] theorem uDepPVec_apply (η : Matrix ι ι ℝ) (α : ℝ) (w : PhaseSpace ι) (μ : ι) :
    uDepPVec η α w μ = uDepP η α μ w := by rw [uDepPVec_def]

private theorem uDepX_eq_ansatzX (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    uDepX η α β μ =
      ansatzX η (fun w' ↦ 1 / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w'.1))
        (fun w' ↦ -(β / α) * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w'.1)) μ := by
  ext w; simp only [uDepX_apply, ansatzX_apply]; ring

private theorem uDepP_eq_ansatzP (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) :
    uDepP η α μ =
      ansatzP η (fun _ ↦ 0) (fun w' ↦ Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w'.1)) μ := by
  ext w; simp [uDepP_apply, ansatzP_apply, mul_comm]

/-- Key covariant linear combination `β p_μ + α x_μ = (α / √(1 - α^2 ỹ^2)) ỹ_μ` when `α ≠ 0`. -/
theorem uDep_linComb_cov (η : Matrix ι ι ℝ) {α : ℝ} (β : ℝ) (hα : α ≠ 0) (μ : ι)
    (w : PhaseSpace ι) (hdom : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    β * uDepP η α μ w + α * uDepX η α β μ w =
      (α / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)) * coordYCov η μ w := by
  have hS : Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  rw [uDepP_apply, uDepX_apply]; field_simp; ring

private theorem uDep_linComb_vec (η : Matrix ι ι ℝ) {α : ℝ} (β : ℝ) (hα : α ≠ 0)
    (w : PhaseSpace ι) (hdom : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    β • uDepPVec η α w + α • uDepXVec η α β w =
      (α / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)) • lowerVec η w.1 := by
  ext μ; simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uDepPVec_apply, uDepXVec_apply,
    coordYCov_apply] using uDep_linComb_cov η β hα μ w hdom

/-- Non-existence of a finite flat limit `α → 0` (`α ≠ 0`) for `uDepX` whenever `β ≠ 0` and
`ξ̃_μ(w) ≠ 0`. -/
theorem not_exists_tendsto_uDepX_alpha_zero (η : Matrix ι ι ℝ) {β : ℝ} (hβ : β ≠ 0)
    (μ : ι) (w : PhaseSpace ι) (hxi : coordXi μ w ≠ 0) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun α ↦ uDepX η α β μ w) (𝓝[≠] 0) (𝓝 L) := by
  have heq : (fun α ↦ uDepX η α β μ w) = fun α ↦
      ((-β) / α) * (coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)) +
        coordYCov η μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) := by
    ext α; rw [uDepX_apply]; ring
  rw [heq]
  have hg : Continuous (fun α : ℝ ↦
      coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)) :=
    continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))
  have hg0 : Filter.Tendsto
      (fun α : ℝ ↦ coordXi μ w * Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1))
      (𝓝[≠] 0) (𝓝 (coordXi μ w)) := by simpa using (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh_at : ContinuousAt
      (fun α : ℝ ↦ coordYCov η μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)) 0 :=
    continuousAt_const.div ((Real.continuous_sqrt.comp (by fun_prop)).continuousAt) (by norm_num)
  have hh0 : Filter.Tendsto
      (fun α : ℝ ↦ coordYCov η μ w / Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1))
      (𝓝[≠] 0) (𝓝 (coordYCov η μ w)) := by simpa using hh_at.tendsto.mono_left nhdsWithin_le_nhds
  exact not_exists_tendsto_div_add_nhdsWithin_zero (neg_ne_zero.mpr hβ) hxi hg0 hh0

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Any two phase-space functions depending only on `u` commute under `canonicalBracket`. -/
theorem HasInvariantPartials.canonicalBracket_eq_zero_of_uOnly (hη : IsMinkowskiMetric η)
    {a b : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {dua dub : ℝ}
    (ha : HasInvariantPartials η a w dua 0 0) (hb : HasInvariantPartials η b w dub 0 0) :
    canonicalBracket a b w = 0 := by rw [ha.canonicalBracket_eq hη hb]; ring

/-- When `(a, b, c, d)` depend only on `u`, `AreAnsatzCoefficients` reduces to `-b ∂_u b = β^2`,
`-d ∂_u d = α^2`, and `a d - b c = 1`. -/
theorem areAnsatzCoefficients_uOnly_iff {α β : ℝ} {a b c d : PhaseSpace ι → ℝ}
    {w : PhaseSpace ι} {dua dub duc dud : ℝ}
    (ha : HasInvariantPartials η a w dua 0 0) (hb : HasInvariantPartials η b w dub 0 0)
    (hc : HasInvariantPartials η c w duc 0 0) (hd : HasInvariantPartials η d w dud 0 0) :
    AreAnsatzCoefficients η α β a b c d w dua 0 0 dub 0 0 duc 0 0 dud 0 0 ↔
      -b w * dub = β ^ 2 ∧ -d w * dud = α ^ 2 ∧ a w * d w - b w * c w = 1 := by
  constructor
  · rintro ⟨_, _, _, _, hs1, hs2, hs3⟩; exact ⟨by linarith, by linarith, hs3⟩
  · rintro ⟨hs1, hs2, hs3⟩; exact ⟨ha, hb, hc, hd, by linarith, by linarith, hs3⟩

/-- General square-root family `a = 1 / √(k_4 - 2 α^2 u)`, `b = s √(k_3 - 2 β^2 u)` (`s^2 = 1`),
`c = 0`, `d = √(k_4 - 2 α^2 u)` solving the `u`-dependent master system. -/
theorem areAnsatzCoefficients_uOnly_sqrt (hη : IsMinkowskiMetric η)
    {α β k₃ k₄ s : ℝ} {w : PhaseSpace ι} (hs : s ^ 2 = 1)
    (hk₃ : 0 < k₃ - 2 * β ^ 2 * invU η w) (hk₄ : 0 < k₄ - 2 * α ^ 2 * invU η w) :
    AreAnsatzCoefficients η α β
      (fun w' ↦ 1 / Real.sqrt (k₄ - 2 * α ^ 2 * invU η w'))
      (fun w' ↦ s * Real.sqrt (k₃ - 2 * β ^ 2 * invU η w')) (fun _ ↦ 0)
      (fun w' ↦ Real.sqrt (k₄ - 2 * α ^ 2 * invU η w')) w
      (α ^ 2 / Real.sqrt (k₄ - 2 * α ^ 2 * invU η w) ^ 3) 0 0
      (-(s * β ^ 2) / Real.sqrt (k₃ - 2 * β ^ 2 * invU η w)) 0 0 0 0 0
      (-(α ^ 2) / Real.sqrt (k₄ - 2 * α ^ 2 * invU η w)) 0 0 := by
  have hB_ne : Real.sqrt (k₃ - 2 * β ^ 2 * invU η w) ≠ 0 := (Real.sqrt_pos.mpr hk₃).ne'
  have hD_ne : Real.sqrt (k₄ - 2 * α ^ 2 * invU η w) ≠ 0 := (Real.sqrt_pos.mpr hk₄).ne'
  have hu := hasInvariantPartials_invU hη w
  have hg₃ : HasInvariantPartials η
      (fun w' ↦ k₃ - 2 * β ^ 2 * invU η w') w (-(2 * β ^ 2)) 0 0 := by
    simpa using (hasInvariantPartials_const η k₃ w).sub (hu.const_mul (2 * β ^ 2))
  have hg₄ : HasInvariantPartials η
      (fun w' ↦ k₄ - 2 * α ^ 2 * invU η w') w (-(2 * α ^ 2)) 0 0 := by
    simpa using (hasInvariantPartials_const η k₄ w).sub (hu.const_mul (2 * α ^ 2))
  have hd : HasInvariantPartials η (fun w' ↦ Real.sqrt (k₄ - 2 * α ^ 2 * invU η w')) w
      (-(α ^ 2) / Real.sqrt (k₄ - 2 * α ^ 2 * invU η w)) 0 0 := by
    convert hg₄.sqrt hk₄.ne' using 1
    · field_simp
    · ring
    · ring
  have hb : HasInvariantPartials η (fun w' ↦ s * Real.sqrt (k₃ - 2 * β ^ 2 * invU η w')) w
      (-(s * β ^ 2) / Real.sqrt (k₃ - 2 * β ^ 2 * invU η w)) 0 0 := by
    convert (hg₃.sqrt hk₃.ne').const_mul s using 1
    · field_simp
    · ring
    · ring
  have hc : HasInvariantPartials η (fun _ ↦ (0 : ℝ)) w 0 0 0 := hasInvariantPartials_const η 0 w
  have ha : HasInvariantPartials η (fun w' ↦ 1 / Real.sqrt (k₄ - 2 * α ^ 2 * invU η w')) w
      (α ^ 2 / Real.sqrt (k₄ - 2 * α ^ 2 * invU η w) ^ 3) 0 0 := by
    convert (hasInvariantPartials_const η 1 w).div hd hD_ne using 1
    · field_simp; ring
    · ring
    · ring
  rw [areAnsatzCoefficients_uOnly_iff ha hb hc hd]
  exact ⟨by field_simp; linear_combination β ^ 2 * hs, by field_simp, by field_simp; ring⟩

/-- Master PDE-algebraic verification `AreAnsatzCoefficients` for the `u`-dependent realization
(`k_4 = 1`, `k_3 = β^2 / α^2`, `b = -(β/α) d`) on `0 < 1 - α^2 ỹ^2` when `α ≠ 0`. -/
theorem areAnsatzCoefficients_uDep (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0)
    (w : PhaseSpace ι) (hdom : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    let d : PhaseSpace ι → ℝ := fun w' ↦ Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w'.1)
    let S := Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1)
    AreAnsatzCoefficients η α β
      (fun w' ↦ 1 / d w') (fun w' ↦ -(β / α) * d w') (fun _ ↦ 0) d w
      (α ^ 2 / S ^ 3) 0 0 (α * β / S) 0 0 0 0 0 (-(α ^ 2) / S) 0 0 := by
  intro d S
  have hd_eq : d = fun w' ↦ Real.sqrt (1 - 2 * α ^ 2 * invU η w') := by
    ext w'; dsimp only [d]; rw [invU_eq_minkowskiNormSq]; ring_nf
  have hS_eq : S = Real.sqrt (1 - 2 * α ^ 2 * invU η w) := by
    dsimp only [S]; rw [invU_eq_minkowskiNormSq]; ring_nf
  have hk₄ : 0 < 1 - 2 * α ^ 2 * invU η w := by rw [invU_eq_minkowskiNormSq]; linarith
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hu := hasInvariantPartials_invU hη w
  have hg : HasInvariantPartials η (fun w' ↦ 1 - 2 * α ^ 2 * invU η w') w (-(2 * α ^ 2)) 0 0 := by
    simpa using (hasInvariantPartials_const η 1 w).sub (hu.const_mul (2 * α ^ 2))
  have hd : HasInvariantPartials η d w (-(α ^ 2) / S) 0 0 := by
    rw [hd_eq, hS_eq]; convert hg.sqrt hk₄.ne' using 1
    · field_simp
    · ring
    · ring
  have hb : HasInvariantPartials η (fun w' ↦ -(β / α) * d w') w (α * β / S) 0 0 := by
    convert hd.const_mul (-(β / α)) using 1
    · field_simp
    · ring
    · ring
  have hc : HasInvariantPartials η (fun _ ↦ (0 : ℝ)) w 0 0 0 := hasInvariantPartials_const η 0 w
  have hd_w : d w = S := rfl
  have ha : HasInvariantPartials η (fun w' ↦ 1 / d w') w (α ^ 2 / S ^ 3) 0 0 := by
    convert (hasInvariantPartials_const η 1 w).div hd (hd_w ▸ hS_ne) using 1
    · rw [hd_w]; field_simp; ring
    · ring
    · ring
  rw [areAnsatzCoefficients_uOnly_iff ha hb hc hd, hd_w]
  exact ⟨by field_simp, by field_simp, by field_simp; ring⟩

/-- Reciprocal norm identity `1 + (β p + α x)^2 = (1 - α^2 ỹ^2)⁻¹` on `0 < 1 - α^2 ỹ^2`. -/
theorem uDep_one_add_normSq_linComb (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0)
    (w : PhaseSpace ι) (hdom : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    1 + minkowskiNormSq η (β • uDepPVec η α w + α • uDepXVec η α β w) =
      (1 - α ^ 2 * minkowskiNormSq η w.1)⁻¹ := by
  have hS_ne : Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hdom_ne : 1 - α ^ 2 * minkowskiNormSq η w.1 ≠ 0 := hdom.ne'
  rw [uDep_linComb_vec η β hα w hdom, minkowskiNormSq_smul, minkowskiNormSq_lowerVec hη]
  field_simp; rw [Real.sq_sqrt hdom.le]; ring

/-- Two-sided left inverse and forward domain preservation for the `u`-dependent realization on
`{w | 0 < 1 - α^2 ỹ^2}` when `α ≠ 0`. -/
theorem uDep_leftInv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0) (w : PhaseSpace ι)
    (hdom : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    let xCov := uDepXVec η α β w
    let pCov := uDepPVec η α w
    0 < 1 + minkowskiNormSq η (β • pCov + α • xCov) ∧
      (raiseVec η (uDepInvY η α β xCov pCov), uDepInvXi η α β xCov pCov) = w := by
  intro xCov pCov
  have hnorm := uDep_one_add_normSq_linComb hη (β := β) hα w hdom
  have hdom' : 0 < 1 + minkowskiNormSq η (β • pCov + α • xCov) := by
    rw [hnorm]; exact inv_pos.mpr hdom
  have hS_ne : Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hsqrt_inv : Real.sqrt (1 + minkowskiNormSq η (β • pCov + α • xCov)) =
      (Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1))⁻¹ := by rw [hnorm, Real.sqrt_inv]
  have hy_cov : uDepInvY η α β xCov pCov = lowerVec η w.1 := by
    ext μ; rw [uDepInvY_apply, hsqrt_inv]
    have hnum : α * xCov μ + β * pCov μ = β * uDepP η α μ w + α * uDepX η α β μ w := by
      simp only [xCov, pCov, uDepXVec_apply, uDepPVec_apply]; ring
    rw [hnum, uDep_linComb_cov η β hα μ w hdom, coordYCov_apply]; field_simp
  have hxi : uDepInvXi η α β xCov pCov = w.2 := by
    ext μ; rw [uDepInvXi_apply, hsqrt_inv, uDepPVec_apply, uDepP_apply, coordXi_apply]; field_simp
  exact ⟨hdom', Prod.ext (by rw [hy_cov, raiseVec_lowerVec hη]) hxi⟩

/-- Two-sided right inverse and inverse domain preservation for the `u`-dependent realization on
`{(xCov, pCov) | 0 < 1 + (β p + α x)^2}` when `α ≠ 0`. -/
theorem uDep_rightInv (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0)
    (xCov pCov : EuclideanSpace ℝ ι)
    (hdom : 0 < 1 + minkowskiNormSq η (β • pCov + α • xCov)) :
    let w' : PhaseSpace ι := (raiseVec η (uDepInvY η α β xCov pCov), uDepInvXi η α β xCov pCov)
    0 < 1 - α ^ 2 * minkowskiNormSq η w'.1 ∧
      uDepXVec η α β w' = xCov ∧ uDepPVec η α w' = pCov := by
  intro w'
  set u := β • pCov + α • xCov
  set R := Real.sqrt (1 + minkowskiNormSq η u)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hdom
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hR_sq : R ^ 2 = 1 + minkowskiNormSq η u := Real.sq_sqrt hdom.le
  have hy_vec : uDepInvY η α β xCov pCov = (1 / (α * R)) • u := by
    ext μ; simp only [uDepInvY_apply, u, R, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp; ring
  have hdom_eq : 1 - α ^ 2 * minkowskiNormSq η w'.1 = (R ^ 2)⁻¹ := by
    simp only [w', minkowskiNormSq_raiseVec hη, hy_vec, minkowskiNormSq_smul]
    have hnu : minkowskiNormSq η u = R ^ 2 - 1 := by linarith [hR_sq]
    rw [hnu]; field_simp; ring
  have hsqrt_eq : Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w'.1) = R⁻¹ := by
    rw [hdom_eq, Real.sqrt_inv, Real.sqrt_sq hR_pos.le]
  have hy_cov : ∀ μ, coordYCov η μ w' = (α * xCov μ + β * pCov μ) / (α * R) := fun μ ↦ by
    simp only [w', coordYCov_apply, lowerVec_raiseVec hη, uDepInvY_apply, u, R]
  have hxi_μ : ∀ μ, coordXi μ w' = pCov μ * R := fun μ ↦ by
    simp only [w', coordXi_apply, uDepInvXi_apply, u, R]
  refine ⟨by rw [hdom_eq]; positivity, ?_, ?_⟩
  · ext μ; rw [uDepXVec_apply, uDepX_apply, hy_cov μ, hxi_μ μ, hsqrt_eq]; field_simp; ring
  · ext μ; rw [uDepPVec_apply, uDepP_apply, hxi_μ μ, hsqrt_eq]; field_simp

/-- Darboux-variable expansion of `{x_μ, p_ν}` for the `u`-dependent realization:
`{x_μ, p_ν} = η_{μν} - α β (ỹ_μ ξ̃_ν - ξ̃_μ ỹ_ν) + α^2 ỹ_μ ỹ_ν / (1 - α^2 ỹ^2)`. -/
theorem canonicalBracket_uDepX_uDepP_darboux (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0)
    (μ ν : ι) (w : PhaseSpace ι) (hdom : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    canonicalBracket (uDepX η α β μ) (uDepP η α ν) w =
      η μ ν - α * β * (coordYCov η μ w * coordXi ν w - coordXi μ w * coordYCov η ν w) +
        α ^ 2 * coordYCov η μ w * coordYCov η ν w / (1 - α ^ 2 * minkowskiNormSq η w.1) := by
  have hs := areAnsatzCoefficients_uDep hη (β := β) hα w hdom
  have hS_ne : Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hdom_ne : 1 - α ^ 2 * minkowskiNormSq η w.1 ≠ 0 := hdom.ne'
  rw [uDepX_eq_ansatzX, uDepP_eq_ansatzP,
    canonicalBracket_ansatzX_ansatzP hη hs.ha hs.hb hs.hc hs.hd μ ν,
    hs.ha.canonicalBracket_eq_zero_of_uOnly hη hs.hc,
    hs.ha.canonicalBracket_eq_zero_of_uOnly hη hs.hd,
    hs.hb.canonicalBracket_eq_zero_of_uOnly hη hs.hc,
    hs.hb.canonicalBracket_eq_zero_of_uOnly hη hs.hd, hs.eq_s3]
  dsimp only; simp only [mul_zero, add_zero, zero_add, sub_zero, zero_sub, one_mul]
  field_simp; rw [Real.sq_sqrt hdom.le]; ring

/-- Exact Snyder-de Sitter mixed Poisson bracket `{x_μ, p_ν}` for the `u`-dependent
realization. -/
theorem canonicalBracket_uDepX_uDepP (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0)
    (μ ν : ι) (w : PhaseSpace ι) (hdom : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    canonicalBracket (uDepX η α β μ) (uDepP η α ν) w =
      η μ ν + β ^ 2 * uDepP η α μ w * uDepP η α ν w +
        α ^ 2 * uDepX η α β μ w * uDepX η α β ν w +
        2 * α * β * uDepP η α μ w * uDepX η α β ν w := by
  rw [canonicalBracket_uDepX_uDepP_darboux hη hα μ ν w hdom]
  have hS_ne : Real.sqrt (1 - α ^ 2 * minkowskiNormSq η w.1) ≠ 0 := (Real.sqrt_pos.mpr hdom).ne'
  have hdom_ne : 1 - α ^ 2 * minkowskiNormSq η w.1 ≠ 0 := hdom.ne'
  simp only [uDepX_apply, uDepP_apply]; field_simp; rw [Real.sq_sqrt hdom.le]; ring

/-- The `u`-dependent realization `(uDepX, uDepP)` satisfies `IsSnyderDeSitterBrackets` on
`0 < 1 - α^2 ỹ^2` whenever `α ≠ 0`. -/
theorem isSnyderDeSitterBrackets_uDep (hη : IsMinkowskiMetric η) {α β : ℝ} (hα : α ≠ 0)
    (w : PhaseSpace ι) (hdom : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) :
    IsSnyderDeSitterBrackets η α β (uDepX η α β) (uDepP η α) w where
  xx μ ν := by
    have hs := areAnsatzCoefficients_uDep hη (β := β) hα w hdom
    simpa only [← uDepX_eq_ansatzX, ← uDepP_eq_ansatzP] using
      hs.canonicalBracket_ansatzX_ansatzX hη μ ν
  pp μ ν := by
    have hs := areAnsatzCoefficients_uDep hη (β := β) hα w hdom
    simpa only [← uDepX_eq_ansatzX, ← uDepP_eq_ansatzP] using
      hs.canonicalBracket_ansatzP_ansatzP hη μ ν
  xp μ ν := canonicalBracket_uDepX_uDepP hη hα μ ν w hdom

end UDependent

end Papers.arxiv_2509_09568
end
