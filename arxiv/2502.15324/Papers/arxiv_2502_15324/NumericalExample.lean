module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Functional equation arising
   in behavioral sciences: solvability and collocation scheme in Hölder spaces",
   arXiv:2502.15324, https://arxiv.org/abs/2502.15324, DOI:
   https://doi.org/10.1016/j.apnum.2025.02.010. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_15324.CollocationUniformRate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.MetricSpace.Holder

/-!
# Numerical Example: Exact Cusp Solution and Log-Free Uniform Convergence

Formalizes the concrete cusp benchmark from Section 5 of *Functional equation arising in
behavioral sciences: solvability and collocation scheme in Hölder spaces*:

1. **Exact cusp benchmark**: `exactCusp`, the non-differentiable symmetric cusp function
   `f(t) = (1 / 2 - |t - 1 / 2|) ^ γ` in `vanishingSubspace γ 0 1 zero_le_one`, together with its
   exact `γ`-Hölder seminorm `seminorm_exactCusp_eq_one`, anchored norm `norm_exactCusp_eq_one`,
   supremum norm `supNorm_exactCusp`, and non-triviality `exactCusp_ne_zero`.
2. **Coefficient family and contraction analysis**: `sec5Phi`, `sec5Phi1`, `sec5Phi2`, exact norm
   evaluations (`norm_sec5Phi`, `norm_sec5Phi1`, `norm_sec5Phi2`), closed-form contraction constant
   `sec5_contraction_const_eq`, sharp parameter range `sec5_contraction_lt_iff` and
   `sec5_contraction_lt`, and manufactured right-hand side `sec5RHS` with exact solution recovery
   `sec5RHS_solver_eq_exactCusp` and unique collocation approximation `sec5CollocationApprox`.
3. **Log-free `O(N ^ (-γ))` uniform convergence**: `supNorm_exactCusp_sub_sec5CollocationApprox_le`
   proves that although `exactCusp` belongs only to `H_0^γ[0, 1]` and fails to lie in `H^β[0, 1]`
   for any `β > γ`, its piecewise smooth `C^2` regularity away from `{0, 1 / 2, 1}` combines with
   the geometric shell envelope `supNorm_le_of_shell_bound` to yield true log-free `O(N ^ (-γ))`
   uniform convergence across `[0, 1]`.
4. **Concrete parameter instantiation**: `inhabited_sec5_example` instantiates `γ = 1 / 2` and
   `α = 1 / 100` end-to-end.

## Main declarations

* `Papers.arxiv_2502_15324.exactCusp`, `Papers.arxiv_2502_15324.exactCusp_apply`,
  `Papers.arxiv_2502_15324.seminorm_exactCusp_eq_one`,
  `Papers.arxiv_2502_15324.norm_exactCusp_eq_one`, `Papers.arxiv_2502_15324.supNorm_exactCusp`,
  `Papers.arxiv_2502_15324.exactCusp_ne_zero`: exact cusp function in `H_0^γ[0, 1]` and its norm
  properties.
* `Papers.arxiv_2502_15324.sec5Phi`, `Papers.arxiv_2502_15324.sec5Phi1`,
  `Papers.arxiv_2502_15324.sec5Phi2`, `Papers.arxiv_2502_15324.norm_sec5Phi`,
  `Papers.arxiv_2502_15324.norm_sec5Phi1`, `Papers.arxiv_2502_15324.norm_sec5Phi2`: concrete
  affine delay and weight coefficients.
* `Papers.arxiv_2502_15324.sec5_contraction_const_eq`,
  `Papers.arxiv_2502_15324.sec5_repaired_bound_lt_one`,
  `Papers.arxiv_2502_15324.sec5_repaired_bound_le_two`,
  `Papers.arxiv_2502_15324.sec5_contraction_lt`,
  `Papers.arxiv_2502_15324.sec5_contraction_lt_iff`,
  `Papers.arxiv_2502_15324.sec5_printed_exponent_not_contraction`: contraction constant identity,
  repaired parameter threshold, and refutation of the printed exponent.
* `Papers.arxiv_2502_15324.sec5RHS`, `Papers.arxiv_2502_15324.sec5RHS_solver_eq_exactCusp`,
  `Papers.arxiv_2502_15324.sec5CollocationApprox`,
  `Papers.arxiv_2502_15324.existsUnique_sec5CollocationApprox`: manufactured nonhomogeneous
  right-hand side and collocation approximation.
* `Papers.arxiv_2502_15324.supNorm_exactCusp_sub_sec5CollocationApprox_le`,
  `Papers.arxiv_2502_15324.inhabited_sec5_example`: log-free `O(N ^ (-γ))` uniform error bound and
  concrete `γ = 1 / 2, α = 1 / 100` benchmark check.

## Source correspondence

Corresponds to Section 5 of `collocationHolder.tex`:
* `\eqref{eqn:ExactFunction0}` and `\label{fig:ExactFunction0}`: `exactCusp`, `exactCusp_apply`,
  `seminorm_exactCusp_eq_one`, `norm_exactCusp_eq_one`, `exactCusp_ne_zero`.
* Lines 705–712 (coefficient choices and norm computations): `sec5Phi`, `sec5Phi1`, `sec5Phi2`,
  `norm_sec5Phi`, `norm_sec5Phi1`, `norm_sec5Phi2`, `sec5_contraction_const_eq`,
  `sec5_contraction_lt`, `sec5RHS`, `sec5RHS_solver_eq_exactCusp`, `sec5CollocationApprox`.
* `\label{fig:Error0}` (order-`γ` uniform collocation convergence):
  `supNorm_exactCusp_sub_sec5CollocationApprox_le`, `inhabited_sec5_example`.

## Formalization Notes

* Line 707 (`arXiv:2502.15324v1`): The displayed parameter interval prints
  `α ∈ (0, (2 ^ (2 - γ) * (1 + 2 ^ (1 - γ))) ^ (-γ))` with exponent `-γ` instead of `-1 / γ`.
  Since `2 * ‖φ‖_γ * (‖φ₂‖_1 ^ γ + (‖φ₁‖_1 - φ₁(0)) ^ γ) = 2 ^ (2 - γ) * α ^ γ`
  (`sec5_contraction_const_eq`), solving `2 ^ (2 - γ) * α ^ γ < (1 + 2 ^ (1 - γ))⁻¹` for `α > 0`
  yields the exponent `-1 / γ` (`sec5_contraction_lt_iff`). For `γ = 1 / 2` and `α = 1 / 4`, `α`
  lies strictly inside the printed interval `(0, (2 ^ (3 / 2) * (1 + √2)) ^ (-1 / 2))`, yet the
  contraction constant equals `√2 > 1` (`sec5_printed_exponent_not_contraction`).
-/

@[expose] public section

noncomputable section
namespace Papers.arxiv_2502_15324

open Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Exact Cusp Function (`exactCusp`) -/

section ExactCusp

private lemma exactCusp_inner_nonneg (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 / 2 : ℝ) - |(t : ℝ) - 1 / 2| := by
  have habs : |(t : ℝ) - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  linarith

/-- The symmetric cusp expression `t ↦ (1 / 2 - |t - 1 / 2|) ^ γ` is `γ`-Hölder with constant `1`
on `Set.Icc (0 : ℝ) 1` for `γ ≤ 1`. -/
theorem holderWith_exactCuspFun {γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    HolderWith 1 γ (fun t : Set.Icc (0 : ℝ) 1 ↦ ((1 / 2 : ℝ) - |(t : ℝ) - 1 / 2|) ^ (γ : ℝ)) := by
  have hc : HolderWith 1 γ (fun x : ℝ ↦ |x| ^ (γ : ℝ)) := by
    simpa only [Real.norm_eq_abs] using TauCeti.holderWith_norm_rpow (E := ℝ) hγ1
  have hdom : HolderOnWith 1 γ (fun x : ℝ ↦ ((1 / 2 : ℝ) - |x - 1 / 2|) ^ (γ : ℝ))
      (Set.Icc (0 : ℝ) 1) := by
    refine HolderOnWith.of_dist_le fun t ht s hs ↦ ?_
    have ht0 : 0 ≤ (1 / 2 : ℝ) - |t - 1 / 2| := exactCusp_inner_nonneg ⟨t, ht⟩
    have hs0 : 0 ≤ (1 / 2 : ℝ) - |s - 1 / 2| := exactCusp_inner_nonneg ⟨s, hs⟩
    have hd := hc.dist_le ((1 / 2 : ℝ) - |t - 1 / 2|) ((1 / 2 : ℝ) - |s - 1 / 2|)
    rw [abs_of_nonneg ht0, abs_of_nonneg hs0, Real.dist_eq, Real.dist_eq, NNReal.coe_one,
      one_mul] at hd
    have hsub : |((1 / 2 : ℝ) - |t - 1 / 2|) - ((1 / 2 : ℝ) - |s - 1 / 2|)| ≤ |t - s| := by
      rw [show ((1 / 2 : ℝ) - |t - 1 / 2|) - ((1 / 2 : ℝ) - |s - 1 / 2|) =
        |s - 1 / 2| - |t - 1 / 2| by ring]
      exact (abs_abs_sub_abs_le_abs_sub (s - 1 / 2) (t - 1 / 2)).trans_eq (by
        rw [show (s - 1 / 2) - (t - 1 / 2) = s - t by ring, abs_sub_comm])
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact hd.trans (Real.rpow_le_rpow (abs_nonneg _) hsub γ.coe_nonneg)
  exact hdom.holderWith

/-- The symmetric cusp function `t ↦ (1 / 2 - |t - 1 / 2|) ^ γ` on `[0, 1]` as an element of the
homogeneous boundary subspace `vanishingSubspace γ 0 1 zero_le_one` for `0 < γ ≤ 1`. -/
def exactCusp (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : vanishingSubspace γ 0 1 zero_le_one :=
  ⟨HolderInterval.ofHolderWith hγ0 (holderWith_exactCuspFun hγ1), by
    rw [mem_vanishingSubspace_iff]
    have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hγ0).ne'
    exact ⟨by rw [HolderInterval.ofHolderWith_apply]; norm_num [Real.zero_rpow hγ_ne],
      by rw [HolderInterval.ofHolderWith_apply]; norm_num [Real.zero_rpow hγ_ne]⟩⟩

@[simp, grind =] theorem exactCusp_apply (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (t : Set.Icc (0 : ℝ) 1) :
    (exactCusp γ hγ0 hγ1 : HolderInterval γ 0 1) t = (1 / 2 - |(t : ℝ) - 1 / 2|) ^ (γ : ℝ) := by
  rw [exactCusp]; exact HolderInterval.ofHolderWith_apply hγ0 (holderWith_exactCuspFun hγ1) t

/-- Exact `γ`-Hölder seminorm `(exactCusp γ hγ0 hγ1).1.seminorm = 1` on `[0, 1]`, attaining
equality between `t = 1 / 2` and `s = 0`. -/
@[simp] theorem seminorm_exactCusp_eq_one (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (exactCusp γ hγ0 hγ1 : HolderInterval γ 0 1).seminorm = 1 := by
  refine le_antisymm ?_ ?_
  · rw [exactCusp]
    exact_mod_cast HolderInterval.seminorm_ofHolderWith_le hγ0 (holderWith_exactCuspFun hγ1)
  · let t_mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let t_zero : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    have hd := (exactCusp γ hγ0 hγ1 : HolderInterval γ 0 1).holderWith.dist_le t_mid t_zero
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, exactCusp_apply, exactCusp_apply,
      ← HolderInterval.seminorm_def] at hd
    have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hγ0).ne'
    have hmid : ((1 / 2 : ℝ) - |(t_mid : ℝ) - 1 / 2|) ^ (γ : ℝ) = (1 / 2 : ℝ) ^ (γ : ℝ) := by
      dsimp only [t_mid]; norm_num
    have hzero : ((1 / 2 : ℝ) - |(t_zero : ℝ) - 1 / 2|) ^ (γ : ℝ) = 0 := by
      dsimp only [t_zero]; norm_num [Real.zero_rpow hγ_ne]
    have hdist : |(t_mid : ℝ) - t_zero| = 1 / 2 := by dsimp only [t_mid, t_zero]; norm_num
    have hpos : 0 < (1 / 2 : ℝ) ^ (γ : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [hmid, hzero, sub_zero, abs_of_pos hpos, hdist] at hd
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hd) hpos

/-- Exact anchored `γ`-Hölder norm `‖(exactCusp γ hγ0 hγ1 : HolderInterval γ 0 1)‖ = 1`. -/
@[simp] theorem norm_exactCusp_eq_one (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ‖(exactCusp γ hγ0 hγ1 : HolderInterval γ 0 1)‖ = 1 := by
  rw [norm_coe_eq_seminorm, seminorm_exactCusp_eq_one]

/-- Exact uniform supremum norm of `exactCusp`: `(exactCusp γ hγ0 hγ1).1.supNorm = (1 / 2) ^ γ`. -/
@[simp] theorem supNorm_exactCusp (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (exactCusp γ hγ0 hγ1 : HolderInterval γ 0 1).supNorm = (1 / 2 : ℝ) ^ (γ : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine (exactCusp γ hγ0 hγ1 : HolderInterval γ 0 1).supNorm_le (by positivity) fun t ↦ ?_
    rw [exactCusp_apply, abs_of_nonneg (Real.rpow_nonneg (exactCusp_inner_nonneg t) _)]
    exact Real.rpow_le_rpow (exactCusp_inner_nonneg t) (sub_le_self _ (abs_nonneg _)) γ.coe_nonneg
  · let t_mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    have hle := (exactCusp γ hγ0 hγ1 : HolderInterval γ 0 1).abs_apply_le_supNorm t_mid
    rw [exactCusp_apply] at hle
    have hmid : |((1 / 2 : ℝ) - |(t_mid : ℝ) - 1 / 2|) ^ (γ : ℝ)| = (1 / 2 : ℝ) ^ (γ : ℝ) := by
      dsimp only [t_mid]
      rw [sub_self, abs_zero, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
    rwa [hmid] at hle

/-- The cusp function `exactCusp γ hγ0 hγ1` is nonzero in `vanishingSubspace γ 0 1 zero_le_one`,
taking value `(1 / 2) ^ γ > 0` at `t = 1 / 2`. -/
theorem exactCusp_ne_zero (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : exactCusp γ hγ0 hγ1 ≠ 0 := by
  intro h0
  have hval := DFunLike.congr_fun (congrArg Subtype.val h0) ⟨1 / 2, by norm_num⟩
  rw [exactCusp_apply, Submodule.coe_zero, HolderInterval.zero_apply] at hval
  have hpos : 0 < ((1 / 2 : ℝ) - |(1 / 2 : ℝ) - 1 / 2|) ^ (γ : ℝ) := by
    rw [sub_self, abs_zero, sub_zero]; exact Real.rpow_pos_of_pos (by norm_num) _
  exact hpos.ne' hval

end ExactCusp

/-! ### 2. Coefficient Family, Norm Computations, and Contraction Threshold -/

section Coefficients

/-- Weight coefficient `φ(x) = x` on `[0, 1]` in `HolderInterval γ 0 1` (`0 < γ ≤ 1`). -/
def sec5Phi (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : HolderInterval γ 0 1 := idInterval γ hγ0 hγ1

/-- Definitional formula for `sec5Phi`. -/
theorem sec5Phi_def (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    sec5Phi γ hγ0 hγ1 = idInterval γ hγ0 hγ1 := rfl

@[simp, grind =] theorem sec5Phi_apply (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (t : Set.Icc (0 : ℝ) 1) : sec5Phi γ hγ0 hγ1 t = t := idInterval_apply γ hγ0 hγ1 t

/-- `sec5Phi γ hγ0 hγ1` belongs to `boundarySet γ 0 1 zero_le_one`. -/
theorem sec5Phi_mem_boundarySet (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    sec5Phi γ hγ0 hγ1 ∈ boundarySet γ 0 1 zero_le_one := idInterval_mem_boundarySet γ hγ0 hγ1

/-- Exact anchored `γ`-Hölder norm `‖sec5Phi γ hγ0 hγ1‖ = 1`. -/
@[simp] theorem norm_sec5Phi (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ‖sec5Phi γ hγ0 hγ1‖ = 1 := norm_idInterval γ hγ0 hγ1

/-- First affine delay map `φ₁(x) = 1 - (α / 2) * (1 - x) = (α / 2) * x + (1 - α / 2)` in
`HolderInterval 1 0 1`. -/
def sec5Phi1 (α : ℝ) : HolderInterval 1 0 1 := affineInterval (α / 2) (1 - α / 2)

/-- Definitional formula for `sec5Phi1`. -/
theorem sec5Phi1_def (α : ℝ) : sec5Phi1 α = affineInterval (α / 2) (1 - α / 2) := rfl

@[simp, grind =] theorem sec5Phi1_apply (α : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    sec5Phi1 α t = 1 - α / 2 * (1 - (t : ℝ)) := by
  rw [sec5Phi1_def, affineInterval_apply]; ring

/-- For `0 ≤ α ≤ 2`, `sec5Phi1 α` maps `[0, 1]` into `[0, 1]`. -/
theorem sec5Phi1_mem_Icc {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (t : Set.Icc (0 : ℝ) 1) :
    sec5Phi1 α t ∈ Set.Icc (0 : ℝ) 1 :=
  affineInterval_right_mem_Icc (by linarith) (by linarith) t

/-- Left endpoint value `sec5Phi1 α 0 = 1 - α / 2`. -/
theorem sec5Phi1_zero (α : ℝ) :
    sec5Phi1 α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 1 - α / 2 := by
  rw [sec5Phi1_apply]; norm_num

/-- Right endpoint value `sec5Phi1 α 1 = 1`. -/
theorem sec5Phi1_one (α : ℝ) :
    sec5Phi1 α ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1 := by
  rw [sec5Phi1_apply]; norm_num

/-- For `0 ≤ α ≤ 2`, the anchored Lipschitz norm of `sec5Phi1 α` equals `1`. -/
theorem norm_sec5Phi1 {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) : ‖sec5Phi1 α‖ = 1 :=
  norm_affineInterval_right (by linarith) (by linarith)

/-- Exact Lipschitz seminorm `(sec5Phi1 α).seminorm = |α| / 2`. -/
@[simp] theorem seminorm_sec5Phi1 (α : ℝ) : (sec5Phi1 α).seminorm = |α| / 2 := by
  have hn := HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one (sec5Phi1 α)
  rw [sec5Phi1_def, norm_affineInterval, ← sec5Phi1_def, sec5Phi1_zero, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hn
  linarith

/-- Second affine delay map `φ₂(x) = (α / 2) * x` in `HolderInterval 1 0 1`. -/
def sec5Phi2 (α : ℝ) : HolderInterval 1 0 1 := affineInterval (α / 2) 0

/-- Definitional formula for `sec5Phi2`. -/
theorem sec5Phi2_def (α : ℝ) : sec5Phi2 α = affineInterval (α / 2) 0 := rfl

@[simp, grind =] theorem sec5Phi2_apply (α : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    sec5Phi2 α t = α / 2 * (t : ℝ) := by
  rw [sec5Phi2_def, affineInterval_apply, add_zero]

/-- For `0 ≤ α ≤ 2`, `sec5Phi2 α` maps `[0, 1]` into `[0, 1]`. -/
theorem sec5Phi2_mem_Icc {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (t : Set.Icc (0 : ℝ) 1) :
    sec5Phi2 α t ∈ Set.Icc (0 : ℝ) 1 :=
  affineInterval_left_mem_Icc (by linarith) (by linarith) t

/-- Left endpoint value `sec5Phi2 α 0 = 0`. -/
theorem sec5Phi2_zero (α : ℝ) :
    sec5Phi2 α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  rw [sec5Phi2_apply]; norm_num

/-- For `0 ≤ α`, the anchored Lipschitz norm of `sec5Phi2 α` equals `α / 2`. -/
theorem norm_sec5Phi2 {α : ℝ} (hα0 : 0 ≤ α) : ‖sec5Phi2 α‖ = α / 2 :=
  norm_affineInterval_left (by linarith)

/-- Exact Lipschitz seminorm `(sec5Phi2 α).seminorm = |α| / 2`. -/
@[simp] theorem seminorm_sec5Phi2 (α : ℝ) : (sec5Phi2 α).seminorm = |α| / 2 := by
  have hn := HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one (sec5Phi2 α)
  rw [sec5Phi2_def, norm_affineInterval, ← sec5Phi2_def, sec5Phi2_zero, abs_zero, zero_add,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hn
  linarith

/-- Closed-form evaluation of the nonlocal contraction constant for `sec5Phi`, `sec5Phi1`, and
`sec5Phi2` when `0 < γ ≤ 1` and `0 ≤ α ≤ 2`. -/
theorem sec5_contraction_const_eq {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    2 * ‖sec5Phi γ hγ0 hγ1‖ *
        (‖sec5Phi2 α‖ ^ (γ : ℝ) +
          (‖sec5Phi1 α‖ - sec5Phi1 α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) =
      (2 : ℝ) ^ (2 - (γ : ℝ)) * α ^ (γ : ℝ) := by
  rw [norm_sec5Phi, norm_sec5Phi2 hα0, norm_sec5Phi1 hα0 hα2, sec5Phi1_zero,
    show 1 - (1 - α / 2) = α / 2 by ring]
  have hdiv : (α / 2) ^ (γ : ℝ) = α ^ (γ : ℝ) / (2 : ℝ) ^ (γ : ℝ) :=
    Real.div_rpow hα0 (by norm_num) _
  have h2pow : (4 : ℝ) / (2 : ℝ) ^ (γ : ℝ) = (2 : ℝ) ^ (2 - (γ : ℝ)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub (by norm_num)]
  calc
    2 * 1 * ((α / 2) ^ (γ : ℝ) + (α / 2) ^ (γ : ℝ))
        = (4 / (2 : ℝ) ^ (γ : ℝ)) * α ^ (γ : ℝ) := by rw [hdiv]; ring
    _ = (2 : ℝ) ^ (2 - (γ : ℝ)) * α ^ (γ : ℝ) := by rw [h2pow]

/-- For `0 < γ < 1`, the repaired collocation parameter threshold
`(2 ^ (2 - γ) * (1 + 2 ^ (1 - γ))) ^ (-1 / γ)` is strictly less than `1 / 4`. -/
theorem sec5_repaired_bound_lt_quarter {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ_lt : γ < 1) :
    ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ)) < 1 / 4 := by
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ0
  have hγ1 : (γ : ℝ) < 1 := by exact_mod_cast hγ_lt
  have h2_2g : (2 : ℝ) < (2 : ℝ) ^ (2 - (γ : ℝ)) := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : (1 : ℝ) < 2 - (γ : ℝ))
    rwa [Real.rpow_one] at hlt
  have h2_1g : (1 : ℝ) < (2 : ℝ) ^ (1 - (γ : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  set B := (2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))
  have hB_gt4 : 4 < B := by dsimp only [B]; nlinarith
  have hexp_lt : -1 / (γ : ℝ) < -1 := by
    have h1 : 1 < 1 / (γ : ℝ) := (one_lt_div hγpos).mpr hγ1
    rw [neg_div]; linarith
  have hpow_lt : B ^ (-1 / (γ : ℝ)) < B ^ (-1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith) hexp_lt
  have hinv_lt : B ^ (-1 : ℝ) < 1 / 4 := by
    rw [Real.rpow_neg_one, one_div]
    exact inv_strictAnti₀ (by norm_num) hB_gt4
  exact hpow_lt.trans hinv_lt

/-- Every `α` below the repaired threshold `(2 ^ (2 - γ) * (1 + 2 ^ (1 - γ))) ^ (-1 / γ)`
satisfies `α < 1`. -/
theorem sec5_repaired_bound_lt_one {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ_lt : γ < 1) {α : ℝ}
    (hα : α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ))) :
    α < 1 :=
  (hα.trans (sec5_repaired_bound_lt_quarter hγ0 hγ_lt)).trans (by norm_num)

/-- Every `α` below the repaired threshold `(2 ^ (2 - γ) * (1 + 2 ^ (1 - γ))) ^ (-1 / γ)`
satisfies `α ≤ 2`, ensuring `sec5Phi1 α` and `sec5Phi2 α` map `[0, 1]` into `[0, 1]`. -/
theorem sec5_repaired_bound_le_two {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ_lt : γ < 1) {α : ℝ}
    (hα : α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ))) :
    α ≤ 2 :=
  (sec5_repaired_bound_lt_one hγ0 hγ_lt hα).le.trans (by norm_num)

/-- For `0 < γ < 1` and `0 < α < (2 ^ (2 - γ) * (1 + 2 ^ (1 - γ))) ^ (-1 / γ)`, the collocation
contraction inequality `< (1 + 2 ^ (1 - γ))⁻¹` holds for `sec5Phi`, `sec5Phi1`, and `sec5Phi2`. -/
theorem sec5_contraction_lt {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ_lt : γ < 1)
    {α : ℝ} (hα0 : 0 < α)
    (hα : α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ))) :
    2 * ‖sec5Phi γ hγ0 hγ_lt.le‖ *
        (‖sec5Phi2 α‖ ^ (γ : ℝ) +
          (‖sec5Phi1 α‖ - sec5Phi1 α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹ := by
  have hα2 : α ≤ 2 := sec5_repaired_bound_le_two hγ0 hγ_lt hα
  rw [sec5_contraction_const_eq hγ0 hγ_lt.le hα0.le hα2]
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ0
  have h2pos : 0 < (2 : ℝ) ^ (2 - (γ : ℝ)) := by positivity
  have h1pos : 0 < 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) := by positivity
  set B := (2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))
  have hBpos : 0 < B := mul_pos h2pos h1pos
  have hpow : α ^ (γ : ℝ) < (B ^ (-1 / (γ : ℝ))) ^ (γ : ℝ) :=
    Real.rpow_lt_rpow hα0.le hα hγpos
  have hBinv : (B ^ (-1 / (γ : ℝ))) ^ (γ : ℝ) = B⁻¹ := by
    rw [← Real.rpow_mul hBpos.le,
      show (-1 / (γ : ℝ)) * (γ : ℝ) = -1 by field_simp [hγpos.ne'], Real.rpow_neg_one]
  rw [hBinv] at hpow
  calc
    (2 : ℝ) ^ (2 - (γ : ℝ)) * α ^ (γ : ℝ)
        < (2 : ℝ) ^ (2 - (γ : ℝ)) * B⁻¹ := mul_lt_mul_of_pos_left hpow h2pos
    _ = (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹ := by
      dsimp only [B]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]

/-- Sharp characterization of the collocation contraction condition for `sec5Phi`, `sec5Phi1`,
and `sec5Phi2` on `0 < γ ≤ 1` and `0 ≤ α ≤ 2`: the contraction constant is strictly below
`(1 + 2 ^ (1 - γ))⁻¹` if and only if `α < (2 ^ (2 - γ) * (1 + 2 ^ (1 - γ))) ^ (-1 / γ)`. -/
theorem sec5_contraction_lt_iff {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    2 * ‖sec5Phi γ hγ0 hγ1‖ *
        (‖sec5Phi2 α‖ ^ (γ : ℝ) +
          (‖sec5Phi1 α‖ - sec5Phi1 α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹ ↔
      α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ)) := by
  rw [sec5_contraction_const_eq hγ0 hγ1 hα0 hα2]
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ0
  have h2pos : 0 < (2 : ℝ) ^ (2 - (γ : ℝ)) := by positivity
  have h1pos : 0 < 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) := by positivity
  set B := (2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))
  have hBpos : 0 < B := mul_pos h2pos h1pos
  have hBinv : (B ^ (-1 / (γ : ℝ))) ^ (γ : ℝ) = B⁻¹ := by
    rw [← Real.rpow_mul hBpos.le,
      show (-1 / (γ : ℝ)) * (γ : ℝ) = -1 by field_simp [hγpos.ne'], Real.rpow_neg_one]
  constructor
  · intro hlt
    have hpow : α ^ (γ : ℝ) < B⁻¹ := by
      have hm := mul_lt_mul_of_pos_left hlt (inv_pos.mpr h2pos)
      rwa [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul, ← mul_inv] at hm
    rw [← hBinv] at hpow
    by_contra! hge
    exact not_lt_of_ge (Real.rpow_le_rpow (by positivity) hge hγpos.le) hpow
  · intro hlt
    have hpow : α ^ (γ : ℝ) < B⁻¹ := by
      rw [← hBinv]
      exact Real.rpow_lt_rpow hα0 hlt hγpos
    calc
      (2 : ℝ) ^ (2 - (γ : ℝ)) * α ^ (γ : ℝ)
          < (2 : ℝ) ^ (2 - (γ : ℝ)) * B⁻¹ := mul_lt_mul_of_pos_left hpow h2pos
      _ = (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹ := by
        dsimp only [B]
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]

/-- Concrete witness refuting the exponent `-γ` in `(2 ^ (2 - γ) * (1 + 2 ^ (1 - γ))) ^ (-γ)`:
at `γ = 1 / 2` and `α = 1 / 4`, `0 < α ≤ 2` and `α` lies strictly inside the interval with
exponent `-γ`, yet the contraction constant equals `√2 > 1 > (1 + 2 ^ (1 - γ))⁻¹`. -/
theorem sec5_printed_exponent_not_contraction :
    let γ : ℝ≥0 := 1 / 2
    let hγ0 : 0 < γ := by norm_num
    let hγ1 : γ ≤ 1 := by norm_num
    let α : ℝ := 1 / 4
    0 < α ∧ α ≤ 2 ∧
      α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-(γ : ℝ)) ∧
      1 < 2 * ‖sec5Phi γ hγ0 hγ1‖ *
        (‖sec5Phi2 α‖ ^ (γ : ℝ) +
          (‖sec5Phi1 α‖ - sec5Phi1 α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) ∧
      ¬ (2 * ‖sec5Phi γ hγ0 hγ1‖ *
          (‖sec5Phi2 α‖ ^ (γ : ℝ) +
            (‖sec5Phi1 α‖ - sec5Phi1 α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
        (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) := by
  intro γ hγ0 hγ1 α
  have hγcoe : (γ : ℝ) = 1 / 2 := by norm_num [γ]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt2_gt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h1g : (2 : ℝ) ^ (1 - (γ : ℝ)) = Real.sqrt 2 := by
    rw [hγcoe, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h2g : (2 : ℝ) ^ (2 - (γ : ℝ)) = 2 * Real.sqrt 2 := by
    rw [hγcoe, show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  set B := (2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))
  have hB_pos : 0 < B := by positivity
  have hB_lt16 : B < 16 := by dsimp only [B]; rw [h2g, h1g]; nlinarith
  have hα_lt_printed : α < B ^ (-(γ : ℝ)) := by
    rw [hγcoe, Real.rpow_neg hB_pos.le, ← Real.sqrt_eq_rpow,
      show (α : ℝ) = (4 : ℝ)⁻¹ by norm_num [α]]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr hB_pos)
      ((Real.sqrt_lt' (by norm_num)).mpr (by linarith))
  have hconst : 2 * ‖sec5Phi γ hγ0 hγ1‖ *
      (‖sec5Phi2 α‖ ^ (γ : ℝ) +
        (‖sec5Phi1 α‖ - sec5Phi1 α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) =
      Real.sqrt 2 := by
    rw [sec5_contraction_const_eq hγ0 hγ1 (by norm_num [α]) (by norm_num [α]), h2g, hγcoe,
      ← Real.sqrt_eq_rpow, show (α : ℝ) = (1 / 2) ^ 2 by norm_num [α], Real.sqrt_sq (by norm_num)]
    ring
  have hinv_le1 : (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  exact ⟨by norm_num [α], by norm_num [α], hα_lt_printed, by linarith, by linarith⟩

/-- Manufactured right-hand side `k = exactCusp - T(exactCusp)` in
`vanishingSubspace γ 0 1 zero_le_one` producing `exactCusp` as the exact solution of
`f = T f + k`. -/
def sec5RHS (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (α : ℝ) (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    vanishingSubspace γ 0 1 zero_le_one :=
  exactCusp γ hγ0 hγ1 -
    nonlocalOpVanishing (sec5Phi γ hγ0 hγ1) (sec5Phi1 α) (sec5Phi2 α)
      (sec5Phi1_mem_Icc hα0 hα2) (sec5Phi2_mem_Icc hα0 hα2)
      (sec5Phi_mem_boundarySet γ hγ0 hγ1) (sec5Phi1_one α) (sec5Phi2_zero α)
      (exactCusp γ hγ0 hγ1)

/-- Definitional formula for `sec5RHS`. -/
theorem sec5RHS_def (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (α : ℝ) (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    sec5RHS γ hγ0 hγ1 α hα0 hα2 =
      exactCusp γ hγ0 hγ1 -
        nonlocalOpVanishing (sec5Phi γ hγ0 hγ1) (sec5Phi1 α) (sec5Phi2 α)
          (sec5Phi1_mem_Icc hα0 hα2) (sec5Phi2_mem_Icc hα0 hα2)
          (sec5Phi_mem_boundarySet γ hγ0 hγ1) (sec5Phi1_one α) (sec5Phi2_zero α)
          (exactCusp γ hγ0 hγ1) := rfl

@[simp, grind =] theorem sec5RHS_apply (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (α : ℝ) (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (t : Set.Icc (0 : ℝ) 1) :
    (sec5RHS γ hγ0 hγ1 α hα0 hα2 : HolderInterval γ 0 1) t =
      (exactCusp γ hγ0 hγ1 : HolderInterval γ 0 1) t -
        nonlocalOp (sec5Phi γ hγ0 hγ1) (sec5Phi1 α) (sec5Phi2 α)
          (sec5Phi1_mem_Icc hα0 hα2) (sec5Phi2_mem_Icc hα0 hα2)
          (exactCusp γ hγ0 hγ1 : HolderInterval γ 0 1) t := rfl

/-- Applying `nonhomogeneousSolver` to `sec5RHS` recovers `exactCusp` whenever the nonlocal
operator is a contraction on `vanishingSubspace γ 0 1 zero_le_one`. -/
theorem sec5RHS_solver_eq_exactCusp {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hcontr : 2 * ‖sec5Phi γ hγ0 hγ1‖ *
        (‖sec5Phi2 α‖ ^ (γ : ℝ) +
          (‖sec5Phi1 α‖ - sec5Phi1 α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) < 1) :
    nonhomogeneousSolver
        (sec5Phi1_mem_Icc hα0 hα2) (sec5Phi2_mem_Icc hα0 hα2)
        (sec5Phi_mem_boundarySet γ hγ0 hγ1) (sec5Phi1_one α) (sec5Phi2_zero α) hcontr
        (sec5RHS γ hγ0 hγ1 α hα0 hα2) =
      exactCusp γ hγ0 hγ1 := by
  symm
  rw [← eq_nonlocalOpVanishing_add_iff (sec5Phi1_mem_Icc hα0 hα2) (sec5Phi2_mem_Icc hα0 hα2)
    (sec5Phi_mem_boundarySet γ hγ0 hγ1) (sec5Phi1_one α) (sec5Phi2_zero α) hcontr, sec5RHS_def]
  abel

/-- Unique uniform-grid piecewise linear collocation approximation `f_h` in
`vanishingSubspace γ 0 1 zero_le_one` for the manufactured cusp problem with `N ≥ 1` cells. -/
def sec5CollocationApprox (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ_lt : γ < 1)
    (α : ℝ) (hα0 : 0 < α)
    (hα : α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ)))
    (N : ℕ) (hN : 0 < N) : vanishingSubspace γ 0 1 zero_le_one :=
  collocationApprox hγ_lt.le N hN
    (sec5Phi1_mem_Icc hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))
    (sec5Phi2_mem_Icc hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))
    (sec5Phi_mem_boundarySet γ hγ0 hγ_lt.le) (sec5Phi1_one α) (sec5Phi2_zero α)
    (sec5_contraction_lt hγ0 hγ_lt hα0 hα)
    (sec5RHS γ hγ0 hγ_lt.le α hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))

/-- Definitional formula for `sec5CollocationApprox`. -/
theorem sec5CollocationApprox_def (γ : ℝ≥0) (hγ0 : 0 < γ) (hγ_lt : γ < 1)
    (α : ℝ) (hα0 : 0 < α)
    (hα : α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ)))
    (N : ℕ) (hN : 0 < N) :
    sec5CollocationApprox γ hγ0 hγ_lt α hα0 hα N hN =
      collocationApprox hγ_lt.le N hN
        (sec5Phi1_mem_Icc hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))
        (sec5Phi2_mem_Icc hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))
        (sec5Phi_mem_boundarySet γ hγ0 hγ_lt.le) (sec5Phi1_one α) (sec5Phi2_zero α)
        (sec5_contraction_lt hγ0 hγ_lt hα0 hα)
        (sec5RHS γ hγ0 hγ_lt.le α hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα)) := rfl

/-- Unique existence of the piecewise linear collocation solution `sec5CollocationApprox` for every
grid size `N ≥ 1`. -/
theorem existsUnique_sec5CollocationApprox {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ_lt : γ < 1)
    {α : ℝ} (hα0 : 0 < α)
    (hα : α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ)))
    (N : ℕ) (hN : 0 < N) :
    ∃! f_h : vanishingSubspace γ 0 1 zero_le_one,
      IsCollocationApprox hγ_lt.le N hN (sec5Phi γ hγ0 hγ_lt.le) (sec5Phi1 α) (sec5Phi2 α)
        (sec5Phi1_mem_Icc hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))
        (sec5Phi2_mem_Icc hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))
        (sec5RHS γ hγ0 hγ_lt.le α hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα)).1 f_h.1 ∧
      f_h = sec5CollocationApprox γ hγ0 hγ_lt α hα0 hα N hN :=
  existsUnique_collocationApprox hγ_lt.le N hN
    (sec5Phi1_mem_Icc hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))
    (sec5Phi2_mem_Icc hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))
    (sec5Phi_mem_boundarySet γ hγ0 hγ_lt.le) (sec5Phi1_one α) (sec5Phi2_zero α)
    (sec5_contraction_lt hγ0 hγ_lt hα0 hα)
    (sec5RHS γ hγ0 hγ_lt.le α hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))

end Coefficients

/-! ### 3. Log-Free `O(N ^ (-γ))` Uniform Convergence for `exactCusp` -/

section UniformConvergence

private lemma exp_three_fifths_lt_two : Real.exp (3 / 5) < 2 := by
  have hpow : (Real.exp (3 / 5)) ^ 5 < (2 : ℝ) ^ 5 := by
    have h1 : (Real.exp (3 / 5)) ^ 5 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := pow_lt_pow_left₀
      (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le (by decide)
    rw [h1, h2]; linarith
  exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hpow

private lemma cusp_rpow_algebra {γ d h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    (2 : ℝ) ^ (-2 : ℝ) * d ^ (γ - 2) * h ^ (2 : ℝ) =
      (2 : ℝ) ^ (-γ) * h ^ γ * (h / (2 * d)) ^ (2 - γ) := by
  have h2d : 0 < 2 * d := by positivity
  rw [Real.div_rpow hh.le h2d.le, Real.mul_rpow (by norm_num) hd.le]
  have hh_split : h ^ γ * h ^ (2 - γ) = h ^ (2 : ℝ) := by
    rw [← Real.rpow_add hh, add_sub_cancel]
  have h2_split : (2 : ℝ) ^ (-γ) / (2 : ℝ) ^ (2 - γ) = (2 : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), show -γ - (2 - γ) = -2 by ring]
  have hd_inv : (d ^ (2 - γ))⁻¹ = d ^ (γ - 2) := by
    rw [← Real.rpow_neg hd.le, show -(2 - γ) = γ - 2 by ring]
  calc
    (2 : ℝ) ^ (-2 : ℝ) * d ^ (γ - 2) * h ^ (2 : ℝ)
        = ((2 : ℝ) ^ (-γ) / (2 : ℝ) ^ (2 - γ)) * (d ^ (2 - γ))⁻¹ *
            (h ^ γ * h ^ (2 - γ)) := by rw [h2_split, hd_inv, hh_split]
    _ = (2 : ℝ) ^ (-γ) * h ^ γ *
          (h ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) * d ^ (2 - γ))) := by
      simp only [div_eq_mul_inv, mul_inv]; ring

private lemma cusp_branch_lineMap_error_le {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ_lt : γ < 1)
    {a b d t : ℝ} (hd : 0 < d) (hda : d ≤ a) (hab : a < b) (ht : t ∈ Set.Icc a b) :
    |AffineMap.lineMap (a ^ (γ : ℝ)) (b ^ (γ : ℝ)) ((t - a) / (b - a)) - t ^ (γ : ℝ)| ≤
      (2 : ℝ) ^ (-(γ : ℝ)) * (γ : ℝ) * (1 - (γ : ℝ)) * (b - a) ^ (γ : ℝ) *
        ((b - a) / (2 * d)) ^ (2 - (γ : ℝ)) := by
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ0
  have hγ1 : (γ : ℝ) < 1 := by exact_mod_cast hγ_lt
  let u : ℝ → ℝ := fun x ↦ x ^ (γ : ℝ)
  let u' : ℝ → ℝ := fun x ↦ (γ : ℝ) * x ^ ((γ : ℝ) - 1)
  let u'' : ℝ → ℝ := fun x ↦ (γ : ℝ) * (((γ : ℝ) - 1) * x ^ ((γ : ℝ) - 2))
  let L : ℝ := (γ : ℝ) * (1 - (γ : ℝ)) * d ^ ((γ : ℝ) - 2)
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg hγpos.le (by linarith)) (Real.rpow_nonneg hd.le _)
  have hu_deriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt u (u' x) (Set.Icc a b) x := fun x hx ↦ by
    have hxpos : 0 < x := hd.trans_le (hda.trans hx.1)
    exact (Real.hasDerivAt_rpow_const (p := (γ : ℝ)) (Or.inl hxpos.ne')).hasDerivWithinAt
  have hu'_deriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt u' (u'' x) (Set.Icc a b) x := fun x hx ↦ by
    have hxpos : 0 < x := hd.trans_le (hda.trans hx.1)
    have hd1 := (Real.hasDerivAt_rpow_const (x := x) (p := (γ : ℝ) - 1)
      (Or.inl hxpos.ne')).const_mul (γ : ℝ)
    rw [show (γ : ℝ) - 1 - 1 = (γ : ℝ) - 2 by ring] at hd1
    exact hd1.hasDerivWithinAt
  have hu''_le : ∀ x ∈ Set.Icc a b, ‖u'' x‖ ≤ L := fun x hx ↦ by
    have hxpos : 0 < x := hd.trans_le (hda.trans hx.1)
    rw [Real.norm_eq_abs]
    dsimp only [u'', L]
    rw [abs_mul, abs_mul, abs_of_pos hγpos,
      show |(γ : ℝ) - 1| = 1 - (γ : ℝ) by rw [abs_of_neg (by linarith)]; ring,
      abs_of_pos (Real.rpow_pos_of_pos hxpos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hd (hda.trans hx.1) (by linarith))
      (mul_nonneg hγpos.le (by linarith))
  let L_nn : ℝ≥0 := ⟨L, hL0⟩
  have hu'_lip : HolderOnWith L_nn 1 u' (Set.Icc a b) := by
    refine HolderOnWith.of_dist_le fun s hs y hy ↦ ?_
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      hu'_deriv hu''_le hy hs
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, Real.rpow_one]
    exact hmvt
  let Q := IntervalSubdivision.uniform hab.le 1 one_pos
  have hQ_bd := IntervalSubdivision.norm_piecewiseLinear_sub_le_of_hasDerivWithinAt_holderOnWith
    hab Q one_pos hu_deriv hu'_lip ht
  have h0_eq : (⟨0, Q.hn⟩ : Fin Q.n).castSucc = 0 := Fin.ext rfl
  have h1_eq : (⟨0, Q.hn⟩ : Fin Q.n).succ = Fin.last Q.n := Fin.ext rfl
  have hQ_eq : Q.piecewiseLinear u t =
      AffineMap.lineMap (a ^ (γ : ℝ)) (b ^ (γ : ℝ)) ((t - a) / (b - a)) := by
    have hi : t ∈ Set.Icc (Q.pts (⟨0, Q.hn⟩ : Fin Q.n).castSucc)
        (Q.pts (⟨0, Q.hn⟩ : Fin Q.n).succ) := by
      rwa [h0_eq, h1_eq, Q.pts_zero, Q.pts_last]
    rw [Q.piecewiseLinear_eq_lineMap u ⟨0, Q.hn⟩ hi, h0_eq, h1_eq, Q.pts_zero, Q.pts_last]
  have hQ_mesh : Q.mesh = b - a := by
    dsimp only [Q]; rw [IntervalSubdivision.mesh_uniform, Nat.cast_one, div_one]
  rw [hQ_eq, hQ_mesh, Real.norm_eq_abs, show (L_nn : ℝ) = L from rfl,
    show (1 : ℝ) + (1 : ℝ≥0) = 2 by norm_num] at hQ_bd
  refine hQ_bd.trans_eq ?_
  dsimp only [L]
  have halg := cusp_rpow_algebra (γ := (γ : ℝ)) hd (sub_pos.mpr hab)
  calc
    (2 : ℝ) ^ (-2 : ℝ) * ((γ : ℝ) * (1 - (γ : ℝ)) * d ^ ((γ : ℝ) - 2)) * (b - a) ^ (2 : ℝ)
        = (γ : ℝ) * (1 - (γ : ℝ)) *
            ((2 : ℝ) ^ (-2 : ℝ) * d ^ ((γ : ℝ) - 2) * (b - a) ^ (2 : ℝ)) := by ring
    _ = (γ : ℝ) * (1 - (γ : ℝ)) *
          ((2 : ℝ) ^ (-(γ : ℝ)) * (b - a) ^ (γ : ℝ) * ((b - a) / (2 * d)) ^ (2 - (γ : ℝ))) := by
      rw [halg]
    _ = (2 : ℝ) ^ (-(γ : ℝ)) * (γ : ℝ) * (1 - (γ : ℝ)) * (b - a) ^ (γ : ℝ) *
          ((b - a) / (2 * d)) ^ (2 - (γ : ℝ)) := by ring

private lemma exactCusp_shell_proj_error_le {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ_lt : γ < 1)
    {N : ℕ} (hN : 0 < N) {M : ℝ} (hM_ge : 2 / (N : ℝ) ≤ M)
    {t : Set.Icc (0 : ℝ) 1} (ht_gt : M < min (t : ℝ) (1 - t))
    (ht_lt : min (t : ℝ) (1 - t) < 1 / 4) :
    |((exactCusp γ hγ0 hγ_lt.le : HolderInterval γ 0 1) -
        projOp zero_lt_one N hN hγ_lt.le (exactCusp γ hγ0 hγ_lt.le)) t| ≤
      (2 : ℝ) ^ (-(γ : ℝ)) * (γ : ℝ) * (1 - (γ : ℝ)) * (1 / (N : ℝ)) ^ (γ : ℝ) *
        ((1 / (N : ℝ)) / M) ^ (2 - (γ : ℝ)) := by
  let f := (exactCusp γ hγ0 hγ_lt.le : HolderInterval γ 0 1)
  let P := IntervalSubdivision.uniform zero_lt_one.le N hN
  obtain ⟨i, hti⟩ := P.exists_mem_Icc t.2
  let t₀ := P.pts i.castSucc; let t₁ := P.pts i.succ
  have hti' : (t : ℝ) ∈ Set.Icc t₀ t₁ := hti
  have hlen : t₁ - t₀ = 1 / (N : ℝ) := by
    have hl := IntervalSubdivision.uniform_cell_length zero_lt_one.le N hN i
    rw [sub_zero] at hl; exact hl
  have h2N : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
  have h1N_pos : 0 < 1 / (N : ℝ) := by positivity
  have ht₀₁ : t₀ < t₁ := by linarith
  have hM_pos : 0 < M := (by positivity : 0 < 2 / (N : ℝ)).trans_le hM_ge
  have hd_pos : 0 < (1 / 2 : ℝ) * M := by positivity
  have hproj : projOp zero_lt_one N hN hγ_lt.le f t =
      AffineMap.lineMap (f ⟨t₀, P.pts_mem_Icc i.castSucc⟩) (f ⟨t₁, P.pts_mem_Icc i.succ⟩)
        (((t : ℝ) - t₀) / (1 / (N : ℝ))) := by
    have hp := projOp_apply_eq_lineMap zero_lt_one N hN hγ_lt.le f i t hti
    rw [sub_zero] at hp; exact hp
  rw [HolderInterval.sub_apply, abs_sub_comm, hproj]
  rcases le_total (t : ℝ) (1 - t) with htl | htr
  · rw [min_eq_left htl] at ht_gt ht_lt
    have h1N_lt : 1 / (N : ℝ) < (t : ℝ) / 2 := by linarith [hM_ge, h2N]
    have ht₀_ge : (1 / 2 : ℝ) * M ≤ t₀ := by linarith [hti'.1, hti'.2]
    have ht₁_le : t₁ ≤ 1 / 2 := by linarith [hti'.1, hti'.2]
    have hleft_val : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ≤ 1 / 2 → f x = (x : ℝ) ^ (γ : ℝ) := by
      intro x hx; dsimp only [f]
      rw [exactCusp_apply, abs_of_nonpos (by linarith),
        show (1 / 2 : ℝ) - -((x : ℝ) - 1 / 2) = x by ring]
    rw [hleft_val ⟨t₀, P.pts_mem_Icc i.castSucc⟩ (ht₀₁.le.trans ht₁_le),
      hleft_val ⟨t₁, P.pts_mem_Icc i.succ⟩ ht₁_le, hleft_val t (hti'.2.trans ht₁_le)]
    have hbd := cusp_branch_lineMap_error_le hγ0 hγ_lt hd_pos ht₀_ge ht₀₁ hti'
    rwa [hlen, show 2 * ((1 / 2 : ℝ) * M) = M by ring] at hbd
  · rw [min_eq_right htr] at ht_gt ht_lt
    have h1N_lt : 1 / (N : ℝ) < (1 - (t : ℝ)) / 2 := by linarith [hM_ge, h2N]
    have ht₁_ge : (1 / 2 : ℝ) * M ≤ 1 - t₁ := by linarith [hti'.1, hti'.2]
    have ht₀_ge_half : 1 / 2 ≤ t₀ := by linarith [hti'.1, hti'.2]
    have hright_val : ∀ x : Set.Icc (0 : ℝ) 1, 1 / 2 ≤ (x : ℝ) → f x = (1 - (x : ℝ)) ^ (γ : ℝ) := by
      intro x hx; dsimp only [f]
      rw [exactCusp_apply, abs_of_nonneg (by linarith),
        show (1 / 2 : ℝ) - ((x : ℝ) - 1 / 2) = 1 - x by ring]
    rw [hright_val ⟨t₀, P.pts_mem_Icc i.castSucc⟩ ht₀_ge_half,
      hright_val ⟨t₁, P.pts_mem_Icc i.succ⟩ (ht₀_ge_half.trans ht₀₁.le),
      hright_val t (ht₀_ge_half.trans hti'.1)]
    set a' := 1 - t₁; set b' := 1 - t₀; set t' := 1 - (t : ℝ)
    have ha'b' : a' < b' := by dsimp only [a', b']; linarith
    have hlen' : b' - a' = 1 / (N : ℝ) := by dsimp only [a', b']; linarith
    have ht'_mem : t' ∈ Set.Icc a' b' := ⟨by dsimp only [a', t']; linarith [hti'.2],
      by dsimp only [b', t']; linarith [hti'.1]⟩
    have hline_symm : AffineMap.lineMap (b' ^ (γ : ℝ)) (a' ^ (γ : ℝ))
          (((t : ℝ) - t₀) / (1 / (N : ℝ))) =
        AffineMap.lineMap (a' ^ (γ : ℝ)) (b' ^ (γ : ℝ)) ((t' - a') / (b' - a')) := by
      rw [← hlen, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have h1 : (t' - a') / (b' - a') = 1 - ((t : ℝ) - t₀) / (t₁ - t₀) := by
        dsimp only [a', b', t']; field_simp [(sub_pos.mpr ht₀₁).ne']; ring
      rw [h1]; ring
    rw [hline_symm, hlen']
    have hbd := cusp_branch_lineMap_error_le hγ0 hγ_lt hd_pos ht₁_ge ha'b' ht'_mem
    rwa [hlen', show 2 * ((1 / 2 : ℝ) * M) = M by ring] at hbd

private lemma shell_ratio_sum_le {γ : ℝ≥0} (hγ_lt : γ < 1) {q : ℝ} (hq0 : 0 < q)
    (hq14 : q < 1 / 4) {N : ℕ} (hN : 0 < N) :
    ∃ K : ℕ, q * ((3 / 2 : ℝ) * q) ^ K ≤ 2 / (N : ℝ) ∧
      ∑ m ∈ Finset.range K,
          ((1 / (N : ℝ)) / max (2 / (N : ℝ)) (q * ((3 / 2 : ℝ) * q) ^ (m + 1))) ^
            (2 - (γ : ℝ)) ≤
        (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) * (13 / 5) := by
  classical
  let r_seq : ℕ → ℝ := fun k ↦ q * ((3 / 2 : ℝ) * q) ^ k
  have hexK : ∃ k : ℕ, r_seq k ≤ 2 / (N : ℝ) := by
    let K_max := Nat.ceil (Real.log (N : ℝ) / Real.log (8 / 3))
    have hlog_pos : 0 < Real.log (8 / 3) := Real.log_pos (by norm_num)
    have hlog_le := (div_le_iff₀ hlog_pos).mp
      (Nat.le_ceil (Real.log (N : ℝ) / Real.log (8 / 3)))
    have hexp_le : (N : ℝ) ≤ (8 / 3 : ℝ) ^ K_max := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [← Real.exp_log hNpos, ← Real.exp_log (by positivity : (0 : ℝ) < (8 / 3 : ℝ) ^ K_max),
        Real.log_pow]
      exact Real.exp_le_exp.mpr hlog_le
    have h38_pow : (3 / 8 : ℝ) ^ K_max ≤ 1 / (N : ℝ) := by
      rw [show (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
      exact inv_anti₀ (by positivity) hexp_le
    refine ⟨K_max, ?_⟩
    dsimp only [r_seq]
    exact (mul_le_mul (by linarith : q ≤ 1)
      (pow_le_pow_left₀ (by positivity) (by linarith : (3 / 2 : ℝ) * q ≤ 3 / 8) K_max)
      (by positivity) zero_le_one).trans
      ((one_mul _).le.trans (h38_pow.trans (by gcongr; norm_num)))
  let K := Nat.find hexK
  have hK : r_seq K ≤ 2 / (N : ℝ) := Nat.find_spec hexK
  have hK_min : ∀ k < K, 2 / (N : ℝ) < r_seq k := fun k hk ↦ not_le.mp (Nat.find_min hexK hk)
  refine ⟨K, hK, ?_⟩
  let w : ℕ → ℝ := fun m ↦
    ((1 / (N : ℝ)) / max (2 / (N : ℝ)) (r_seq (m + 1))) ^ (2 - (γ : ℝ))
  change ∑ m ∈ Finset.range K, w m ≤ (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) * (13 / 5)
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [hK0, Finset.range_zero, Finset.sum_empty]
    positivity
  · set K' := K - 1
    have hK_eq : K = K' + 1 := (Nat.sub_add_cancel hKpos).symm
    have hK'_lt : K' < K := by omega
    have hrK' : 2 / (N : ℝ) < r_seq K' := hK_min K' hK'_lt
    have h2N : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hw_last : w K' = (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) := by
      dsimp only [w]
      rw [← hK_eq, max_eq_left hK, show (1 / (N : ℝ)) / (2 / (N : ℝ)) = 1 / 2 by
        field_simp [hN_ne]]
    have hγ1 : (γ : ℝ) ≤ 1 := by exact_mod_cast hγ_lt.le
    have hw_lt : ∀ m ∈ Finset.range K',
        w m ≤ (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) * (3 / 8 : ℝ) ^ (K' - 1 - m) := by
      intro m hm
      have hm_lt : m < K' := Finset.mem_range.mp hm
      have hsplit : K' = (m + 1) + (K' - 1 - m) := by omega
      have hr_pos : 0 < r_seq (m + 1) := by dsimp only [r_seq]; positivity
      have hr_eq : r_seq K' = r_seq (m + 1) * ((3 / 2 : ℝ) * q) ^ (K' - 1 - m) := by
        dsimp only [r_seq]
        conv_lhs => rw [hsplit, pow_add]
        ring
      have hratio_le : (1 / (N : ℝ)) / max (2 / (N : ℝ)) (r_seq (m + 1)) ≤
          (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ (K' - 1 - m) := by
        have h1 : (1 / (N : ℝ)) / max (2 / (N : ℝ)) (r_seq (m + 1)) ≤
            (1 / (N : ℝ)) / r_seq (m + 1) :=
          div_le_div_of_nonneg_left (by positivity) hr_pos (le_max_right _ _)
        have h2 : (1 / (N : ℝ)) / r_seq (m + 1) ≤
            ((1 / 2 : ℝ) * r_seq K') / r_seq (m + 1) :=
          div_le_div_of_nonneg_right (by linarith [hrK', h2N]) hr_pos.le
        have h3 : ((1 / 2 : ℝ) * r_seq K') / r_seq (m + 1) =
            (1 / 2 : ℝ) * ((3 / 2 : ℝ) * q) ^ (K' - 1 - m) := by
          rw [hr_eq]; field_simp [hr_pos.ne']
        have h4 : ((3 / 2 : ℝ) * q) ^ (K' - 1 - m) ≤ (3 / 8 : ℝ) ^ (K' - 1 - m) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        exact h1.trans (h2.trans (h3.le.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))))
      have hpow1 : ((3 / 8 : ℝ) ^ (K' - 1 - m)) ^ (2 - (γ : ℝ)) ≤
          (3 / 8 : ℝ) ^ (K' - 1 - m) := by
        have hle := Real.rpow_le_rpow_of_exponent_ge
          (x := (3 / 8 : ℝ) ^ (K' - 1 - m)) (y := 2 - (γ : ℝ)) (z := 1)
          (pow_pos (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num)) (by linarith)
        rwa [Real.rpow_one] at hle
      dsimp only [w]
      calc
        ((1 / (N : ℝ)) / max (2 / (N : ℝ)) (r_seq (m + 1))) ^ (2 - (γ : ℝ))
            ≤ ((1 / 2 : ℝ) * (3 / 8 : ℝ) ^ (K' - 1 - m)) ^ (2 - (γ : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hratio_le (by linarith)
        _ = (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) *
              ((3 / 8 : ℝ) ^ (K' - 1 - m)) ^ (2 - (γ : ℝ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) * (3 / 8 : ℝ) ^ (K' - 1 - m) :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
    have hgeom : ∑ m ∈ Finset.range K', (3 / 8 : ℝ) ^ (K' - 1 - m) ≤ 8 / 5 := by
      rw [Finset.sum_range_reflect (fun j ↦ (3 / 8 : ℝ) ^ j) K',
        geom_sum_eq (by norm_num : (3 / 8 : ℝ) ≠ 1),
        show ((3 / 8 : ℝ) ^ K' - 1) / (3 / 8 - 1) = (8 / 5 : ℝ) * (1 - (3 / 8 : ℝ) ^ K') by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) K']
    rw [hK_eq, Finset.sum_range_succ, hw_last]
    calc
      (∑ m ∈ Finset.range K', w m) + (1 / 2 : ℝ) ^ (2 - (γ : ℝ))
          ≤ (∑ m ∈ Finset.range K',
              (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) * (3 / 8 : ℝ) ^ (K' - 1 - m)) +
            (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) := add_le_add (Finset.sum_le_sum hw_lt) le_rfl
      _ = (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) *
            (∑ m ∈ Finset.range K', (3 / 8 : ℝ) ^ (K' - 1 - m)) +
          (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) * (8 / 5) + (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity)) le_rfl
      _ = (1 / 2 : ℝ) ^ (2 - (γ : ℝ)) * (13 / 5) := by ring

/-- Log-free `O(N ^ (-γ))` uniform collocation convergence for the exact cusp solution `exactCusp`:
for `0 < γ < 1` and `0 < α < (2 ^ (2 - γ) * (1 + 2 ^ (1 - γ))) ^ (-1 / γ)`, there exists `C > 0`
independent of `N` such that `‖exactCusp - sec5CollocationApprox‖_∞ ≤ C * (1 / N) ^ γ` for all
`N ≥ 1`. -/
theorem supNorm_exactCusp_sub_sec5CollocationApprox_le
    {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ_lt : γ < 1)
    {α : ℝ} (hα0 : 0 < α)
    (hα : α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ))) :
    ∃ C > 0, ∀ (N : ℕ) (hN : 0 < N),
      ((exactCusp γ hγ0 hγ_lt.le).1 -
        (sec5CollocationApprox γ hγ0 hγ_lt α hα0 hα N hN).1).supNorm ≤
        C * (1 / (N : ℝ)) ^ (γ : ℝ) := by
  have hα2 : α ≤ 2 := sec5_repaired_bound_le_two hγ0 hγ_lt hα
  have hα14 : α < 1 / 4 := hα.trans (sec5_repaired_bound_lt_quarter hγ0 hγ_lt)
  let φ := sec5Phi γ hγ0 hγ_lt.le; let φ₁ := sec5Phi1 α; let φ₂ := sec5Phi2 α
  have hφ₁ := sec5Phi1_mem_Icc hα0.le hα2; have hφ₂ := sec5Phi2_mem_Icc hα0.le hα2
  have hφ := sec5Phi_mem_boundarySet γ hγ0 hγ_lt.le
  have hcontr := sec5_contraction_lt hγ0 hγ_lt hα0 hα
  let k := sec5RHS γ hγ0 hγ_lt.le α hα0.le hα2; let f := exactCusp γ hγ0 hγ_lt.le
  have hf_sol : nonhomogeneousSolver hφ₁ hφ₂ hφ (sec5Phi1_one α) (sec5Phi2_zero α)
      (contraction_lt_one_of_collocation hcontr) k = f :=
    sec5RHS_solver_eq_exactCusp hγ0 hγ_lt.le hα0.le hα2 (contraction_lt_one_of_collocation hcontr)
  have hq_eq : max φ₁.seminorm φ₂.seminorm = α / 2 := by
    dsimp only [φ₁, φ₂]; rw [seminorm_sec5Phi1, seminorm_sec5Phi2, max_self, abs_of_pos hα0]
  have hq0 : 0 < α / 2 := by linarith
  have hq14 : α / 2 < 1 / 4 := by linarith
  have hprod_lt1 : (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) *
      (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))) < 1 := by
    have hp : 0 < 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) := by positivity
    simpa only [mul_inv_cancel₀ hp.ne'] using mul_lt_mul_of_pos_left hcontr hp
  let C_H : ℝ := (1 - (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) *
      (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))⁻¹ * (2 : ℝ) ^ (2 - (γ : ℝ))
  have hCH_pos : 0 < C_H := mul_pos (inv_pos.mpr (sub_pos.mpr hprod_lt1)) (by positivity)
  have hexp_pos : 0 < 2 - Real.exp (3 / 5) := sub_pos.mpr exp_three_fifths_lt_two
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ0
  have h1mγ_pos : 0 < 1 - (γ : ℝ) := sub_pos.mpr (by exact_mod_cast hγ_lt)
  let C_shell : ℝ := (2 : ℝ) ^ (-(γ : ℝ)) * (γ : ℝ) * (1 - (γ : ℝ)) *
    ((1 / 2 : ℝ) ^ (2 - (γ : ℝ)) * (13 / 5))
  let C : ℝ := (2 : ℝ) ^ (-(γ : ℝ)) + 2 * (2 - Real.exp (3 / 5))⁻¹ *
    (2 * (2 : ℝ) ^ (γ : ℝ) * C_H + 2 * C_shell)
  refine ⟨C, by positivity, fun N hN ↦ ?_⟩
  let f_h := sec5CollocationApprox γ hγ0 hγ_lt α hα0 hα N hN
  let e : vanishingSubspace γ 0 1 zero_le_one := f - f_h
  let r : HolderInterval γ 0 1 := f.1 - projOp zero_lt_one N hN hγ_lt.le f.1
  have he_decomp : (e : HolderInterval γ 0 1) =
      r + projOp zero_lt_one N hN hγ_lt.le (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ e.1) := by
    have hsub := sub_collocationApprox_eq_add hγ_lt.le N hN hφ₁ hφ₂ hφ
      (sec5Phi1_one α) (sec5Phi2_zero α) hcontr k
    rwa [hf_sol] at hsub
  have he_norm : ‖e.1‖ ≤ C_H := by
    have hbd := norm_sub_collocationApprox_le_k0_self hγ0 hγ_lt.le N hN hφ₁ hφ₂ hφ
      (sec5Phi1_one α) (sec5Phi2_zero α) hcontr k
    rwa [hf_sol, norm_exactCusp_eq_one, mul_one] at hbd
  obtain ⟨K, hK_raw, hsum_w⟩ := shell_ratio_sum_le hγ_lt hq0 hq14 hN
  have hK : max φ₁.seminorm φ₂.seminorm *
      ((3 / 2 : ℝ) * max φ₁.seminorm φ₂.seminorm) ^ K ≤ 2 / (N : ℝ) := by rwa [hq_eq]
  let E_top : ℝ := (2 : ℝ) ^ (-(γ : ℝ)) * (1 / (N : ℝ)) ^ (γ : ℝ)
  have hE_top : ∀ t : Set.Icc (0 : ℝ) 1,
      max φ₁.seminorm φ₂.seminorm < min (t : ℝ) (1 - t) → |r t| ≤ E_top := by
    intro t _
    have hsup := supNorm_projOp_sub_le_k0 hγ0 hγ_lt.le N hN f.1
    rw [norm_exactCusp_eq_one, mul_one] at hsup
    have hpt : |r t| = |(projOp zero_lt_one N hN hγ_lt.le f.1 - f.1) t| := by
      dsimp only [r]; rw [HolderInterval.sub_apply, HolderInterval.sub_apply, abs_sub_comm]
    rw [hpt]; exact ((projOp zero_lt_one N hN hγ_lt.le f.1 - f.1).abs_apply_le_supNorm t).trans hsup
  let A_N : ℝ := (2 : ℝ) ^ (-(γ : ℝ)) * (γ : ℝ) * (1 - (γ : ℝ)) * (1 / (N : ℝ)) ^ (γ : ℝ)
  have hAN_nn : 0 ≤ A_N := by positivity
  let E_shell : ℕ → ℝ := fun m ↦
    A_N * ((1 / (N : ℝ)) / max (2 / (N : ℝ)) ((α / 2) * ((3 / 2 : ℝ) * (α / 2)) ^ (m + 1))) ^
      (2 - (γ : ℝ))
  have hE_shell : ∀ m < K, 0 ≤ E_shell m ∧ ∀ t : Set.Icc (0 : ℝ) 1,
      max (2 / (N : ℝ)) (max φ₁.seminorm φ₂.seminorm *
        ((3 / 2 : ℝ) * max φ₁.seminorm φ₂.seminorm) ^ (m + 1)) < min (t : ℝ) (1 - t) →
      min (t : ℝ) (1 - t) ≤ max φ₁.seminorm φ₂.seminorm *
        ((3 / 2 : ℝ) * max φ₁.seminorm φ₂.seminorm) ^ m → |r t| ≤ E_shell m := by
    intro m _
    refine ⟨by dsimp only [E_shell]; positivity, fun t ht_gt ht_le ↦ ?_⟩
    rw [hq_eq] at ht_gt ht_le
    have hrm_lt : (α / 2) * ((3 / 2 : ℝ) * (α / 2)) ^ m < 1 / 4 := by
      nlinarith [pow_le_one₀ (n := m) (by positivity : 0 ≤ (3 / 2 : ℝ) * (α / 2)) (by linarith)]
    exact exactCusp_shell_proj_error_le hγ0 hγ_lt hN (le_max_left _ _) ht_gt (ht_le.trans_lt hrm_lt)
  have hshell := supNorm_le_of_shell_bound hγ0 hγ_lt hφ₁ hφ₂ hφ (sec5Phi1_one α) (sec5Phi2_zero α)
    hcontr N hN e r he_decomp K hK E_top (by positivity) hE_top E_shell hE_shell
  have hφ_norm : ‖φ‖ = 1 := norm_sec5Phi γ hγ0 hγ_lt.le
  have hsum_Eshell : ∑ m ∈ Finset.range K, E_shell m ≤ C_shell * (1 / (N : ℝ)) ^ (γ : ℝ) := by
    dsimp only [E_shell]
    rw [← Finset.mul_sum]
    calc
      A_N * ∑ m ∈ Finset.range K,
          ((1 / (N : ℝ)) / max (2 / (N : ℝ)) ((α / 2) * ((3 / 2 : ℝ) * (α / 2)) ^ (m + 1))) ^
            (2 - (γ : ℝ))
          ≤ A_N * ((1 / 2 : ℝ) ^ (2 - (γ : ℝ)) * (13 / 5)) :=
        mul_le_mul_of_nonneg_left hsum_w hAN_nn
      _ = C_shell * (1 / (N : ℝ)) ^ (γ : ℝ) := by dsimp only [A_N, C_shell]; ring
  have h2N_pow : (2 / (N : ℝ)) ^ (γ : ℝ) = (2 : ℝ) ^ (γ : ℝ) * (1 / (N : ℝ)) ^ (γ : ℝ) := by
    rw [show (2 : ℝ) / (N : ℝ) = 2 * (1 / (N : ℝ)) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
  have hbot_le : (2 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖ ≤
      (2 : ℝ) ^ (γ : ℝ) * C_H * (1 / (N : ℝ)) ^ (γ : ℝ) := by
    rw [h2N_pow]
    calc
      (2 : ℝ) ^ (γ : ℝ) * (1 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖
          ≤ (2 : ℝ) ^ (γ : ℝ) * (1 / (N : ℝ)) ^ (γ : ℝ) * C_H :=
        mul_le_mul_of_nonneg_left he_norm (by positivity)
      _ = (2 : ℝ) ^ (γ : ℝ) * C_H * (1 / (N : ℝ)) ^ (γ : ℝ) := by ring
  rw [hφ_norm, mul_one] at hshell
  change e.1.supNorm ≤ C * (1 / (N : ℝ)) ^ (γ : ℝ)
  have hcoeff_nn : 0 ≤ 2 * (2 - Real.exp (3 / 5))⁻¹ := by positivity
  calc
    e.1.supNorm ≤ E_top + 2 * (2 - Real.exp (3 / 5))⁻¹ *
        (2 * ((2 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖) + 2 * ∑ m ∈ Finset.range K, E_shell m) := by
      simpa only [mul_assoc] using hshell
    _ ≤ E_top + 2 * (2 - Real.exp (3 / 5))⁻¹ *
          (2 * ((2 : ℝ) ^ (γ : ℝ) * C_H * (1 / (N : ℝ)) ^ (γ : ℝ)) +
            2 * (C_shell * (1 / (N : ℝ)) ^ (γ : ℝ))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hbot_le (by norm_num : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left hsum_Eshell (by norm_num : (0 : ℝ) ≤ 2))) hcoeff_nn)
    _ = C * (1 / (N : ℝ)) ^ (γ : ℝ) := by dsimp only [E_top, C]; ring

end UniformConvergence

/-! ### 4. Concrete Instantiated Numerical Benchmark (`γ = 1 / 2`, `α = 1 / 100`) -/

section ConcreteExample

/-- Concrete end-to-end instantiation of the cusp numerical benchmark at `γ = 1 / 2` and
`α = 1 / 100`: verifies `1 / 100 < (2 ^ (3 / 2) * (1 + √2)) ^ (-2)`, non-triviality and unit
`H^{1/2}`-norm of `exactCusp`, unique collocation solvability for all `N ≥ 1`, and log-free
`O(N ^ (-1 / 2))` uniform error decay. -/
theorem inhabited_sec5_example :
    let γ : ℝ≥0 := 1 / 2
    let hγ0 : 0 < γ := by norm_num
    let hγ_lt : γ < 1 := by norm_num
    let α : ℝ := 1 / 100
    let hα0 : 0 < α := by norm_num
    (1 / 100 : ℝ) < ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.sqrt 2)) ^ (-2 : ℝ) ∧
      ∃ hα : α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ)),
        exactCusp γ hγ0 hγ_lt.le ≠ 0 ∧
        ‖(exactCusp γ hγ0 hγ_lt.le : HolderInterval γ 0 1)‖ = 1 ∧
        (∀ (N : ℕ) (hN : 0 < N), ∃! f_h : vanishingSubspace γ 0 1 zero_le_one,
          IsCollocationApprox hγ_lt.le N hN (sec5Phi γ hγ0 hγ_lt.le) (sec5Phi1 α) (sec5Phi2 α)
            (sec5Phi1_mem_Icc hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))
            (sec5Phi2_mem_Icc hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα))
            (sec5RHS γ hγ0 hγ_lt.le α hα0.le (sec5_repaired_bound_le_two hγ0 hγ_lt hα)).1 f_h.1 ∧
          f_h = sec5CollocationApprox γ hγ0 hγ_lt α hα0 hα N hN) ∧
        (∃ C > 0, ∀ (N : ℕ) (hN : 0 < N),
          ((exactCusp γ hγ0 hγ_lt.le).1 -
            (sec5CollocationApprox γ hγ0 hγ_lt α hα0 hα N hN).1).supNorm ≤
            C * (1 / (N : ℝ)) ^ (1 / 2 : ℝ)) := by
  intro γ hγ0 hγ_lt α hα0
  have hγcoe : (γ : ℝ) = 1 / 2 := by norm_num [γ]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  set B₀ := (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.sqrt 2)
  have hB₀_pos : 0 < B₀ := by positivity
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hB₀_lt10 : B₀ < 10 := by
    have hprod : 2 * Real.sqrt 2 * (1 + Real.sqrt 2) = 2 * Real.sqrt 2 + 4 := by
      linear_combination 2 * hsq2
    dsimp only [B₀]; rw [h2_32, hprod]; linarith
  have hα_explicit : (1 / 100 : ℝ) < B₀ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hB₀_pos.le, Real.rpow_natCast,
      show (1 / 100 : ℝ) = ((10 : ℝ) ^ 2)⁻¹ by norm_num]
    exact inv_strictAnti₀ (pow_pos hB₀_pos 2) (pow_lt_pow_left₀ hB₀_lt10 hB₀_pos.le (by decide))
  have hB_eq : ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ)) =
      B₀ ^ (-2 : ℝ) := by
    dsimp only [B₀]
    rw [hγcoe, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (-1 : ℝ) / (1 / 2) = -2 by norm_num,
      Real.sqrt_eq_rpow]
  have hα : α < ((2 : ℝ) ^ (2 - (γ : ℝ)) * (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))) ^ (-1 / (γ : ℝ)) := by
    rw [hB_eq]; exact hα_explicit
  obtain ⟨C, hC_pos, hC⟩ := supNorm_exactCusp_sub_sec5CollocationApprox_le hγ0 hγ_lt hα0 hα
  refine ⟨hα_explicit, hα, exactCusp_ne_zero γ hγ0 hγ_lt.le, norm_exactCusp_eq_one γ hγ0 hγ_lt.le,
    fun N hN ↦ existsUnique_sec5CollocationApprox hγ0 hγ_lt hα0 hα N hN, C, hC_pos,
    fun N hN ↦ ?_⟩
  simpa only [hγcoe] using hC N hN

end ConcreteExample

end Papers.arxiv_2502_15324

end
