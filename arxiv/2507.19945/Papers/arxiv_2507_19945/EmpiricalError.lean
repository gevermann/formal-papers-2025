module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Zhen Hao, Liu Liu, "A
   Bi-fidelity numerical method for velocity discretization of Boltzmann equations",
   arXiv:2507.19945, https://arxiv.org/abs/2507.19945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Error Estimation and Phase-Space Relative Error

This module formalizes the empirical error estimation theory and phase-space relative error metrics
for the bi-fidelity velocity discretization of Boltzmann equations under standard Lean axioms.
Discrete velocity-indexed ensembles `f : ι → EuclideanSpace ℝ (Fin N_x)` assign a spatial vector in
`ℝ^{N_x}` with the Euclidean `ℓ²` norm to each velocity node. For a selected finite subset
`γ : Finset ι`, we formalize `U(γ)`, `P_{U(γ)}`, `d(f(v), U(γ))`, velocity-wise relative error,
relative projective distance, in-plane relative error, balance ratio `R_e(v)`, similarity ratio
`R_s`, empirical error bound `\mathcal{E}^{n+1}`, and phase-space `ℓ¹` relative error `\mathscr{E}`.

## Main declarations

* `Papers.arxiv_2507_19945.ensembleSubspace`, `Papers.arxiv_2507_19945.ensembleSubspaceProj`,
  `Papers.arxiv_2507_19945.subspaceDist`: selected subspace `U(γ)`, orthogonal projection
  `P_{U(γ)}`, and distance `d(f(v), U(γ))`, with Pythagorean decomposition and subset antitonicity.
* `Papers.arxiv_2507_19945.relError`, `Papers.arxiv_2507_19945.relSubspaceDist`,
  `Papers.arxiv_2507_19945.inPlaneRelError`, `Papers.arxiv_2507_19945.inPlaneBalanceRatio`,
  `Papers.arxiv_2507_19945.maxRelSubspaceDist`: velocity-wise relative error quantities and
  maximum relative subspace distance.
* `Papers.arxiv_2507_19945.relError_le_relSubspaceDist_add_inPlaneRelError`,
  `Papers.arxiv_2507_19945.relSubspaceDist_add_inPlaneRelError_eq`,
  `Papers.arxiv_2507_19945.relError_le_max_relSubspaceDist_mul`,
  `Papers.arxiv_2507_19945.relError_sq_eq_of_mem_ensembleSubspace`: relative error decomposition,
  pointwise factorization, repaired maximum bound, and exact Pythagorean identity on `U_H(γ)`.
* `Papers.arxiv_2507_19945.exists_strict_lt_in_empirical_error_lemma`,
  `Papers.arxiv_2507_19945.exists_pos_relError_with_zero_subspaceDist`: explicit strictly
  positive counterexamples establishing sharpness of the repaired inequality and `d^H > 0`.
* `Papers.arxiv_2507_19945.similarityRatio`, `Papers.arxiv_2507_19945.empiricalErrorBound`,
  `Papers.arxiv_2507_19945.empiricalErrorBoundLeaveLast`,
  `Papers.arxiv_2507_19945.relError_le_similarityRatio_mul_empiricalErrorBound`,
  `Papers.arxiv_2507_19945.relError_le_const_mul_empiricalErrorBound`: similarity ratio `R_s`,
  empirical error surrogates, and empirical error upper bounds.
* `Papers.arxiv_2507_19945.phaseSpaceL1Norm`, `Papers.arxiv_2507_19945.phaseSpaceRelL1Error`,
  `Papers.arxiv_2507_19945.phaseSpaceL1Norm_sub_equiv_sup_norm`: phase-space `ℓ¹` norm and
  relative error with two-sided finite-grid equivalence against `max_ℓ ‖fH ℓ - fB ℓ‖`.

## Source correspondence

* `4_Analysis.tex`, `\label{section:empirical_error_estimation}` (lines 197–259):
  `\label{lemma:empirical_error_bound}`, and `\label{equation:empirical_error_bound}`.
* `5_Numerics.tex`, `\label{equation:error_vs_maxSelect}` (lines 70–88): `phaseSpaceL1Norm`,
  `phaseSpaceRelL1Error`, `phaseSpaceL1Norm_sub_equiv_sup_norm`, and
  `phaseSpaceRelL1Error_le_sqrt_mul_of_relError_le`.

## Formalization Notes

* In `arXiv:2507.19945` (`4_Analysis.tex`, line 216), the
  display writes `=` where `≤` is required when bounding the pointwise relative distance by its
  velocity-grid maximum, and divides by `d^H(f_H^{n+1}(v), U_H(\gamma^{n+1}))` without requiring
  `d^H > 0` off `U_H(\gamma^{n+1})`. We prove `relSubspaceDist_add_inPlaneRelError_eq` when
  `subspaceDist fH γ v ≠ 0`, `relError_le_max_relSubspaceDist_mul` with `≤` when
  `0 < subspaceDist fH γ v`, and strictly positive counterexamples
  (`exists_strict_lt_in_empirical_error_lemma`, `exists_pos_relError_with_zero_subspaceDist`).
* In `4_Analysis.tex`, `\label{equation:re}` (line 235) writes outer norm bars around scalar `d^H`,
  and `\label{equation:empirical_error}` (line 246) evaluates `R_e(v_{\mathrm{end}})` at
  `v_{\mathrm{end}} ∈ \gamma^{n+1}` (`d^H = 0` on `\gamma^{n+1}`). We formalize both
  `empiricalErrorBound` on `γ` and `empiricalErrorBoundLeaveLast` on `γ.erase vEnd` following
  Gao–Zhu–Wang (2020).
-/

@[expose] public section

namespace Papers.arxiv_2507_19945

noncomputable section

variable {ι : Type*} {N_x : ℕ}

/-- The linear subspace `U(γ)` of `EuclideanSpace ℝ (Fin N_x)` spanned by `{f v | v ∈ γ}`. -/
def ensembleSubspace (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N_x)) := Submodule.span ℝ (f '' (γ : Set ι))

theorem ensembleSubspace_def (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    ensembleSubspace f γ = Submodule.span ℝ (f '' (γ : Set ι)) := rfl

@[simp, grind =]
theorem ensembleSubspace_empty (f : ι → EuclideanSpace ℝ (Fin N_x)) :
    ensembleSubspace f ∅ = ⊥ := by simp [ensembleSubspace]

/-- Every selected velocity node `v ∈ γ` has its spatial vector `f v` in `ensembleSubspace f γ`. -/
theorem mem_ensembleSubspace_of_mem {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v : ι}
    (hv : v ∈ γ) : f v ∈ ensembleSubspace f γ :=
  Submodule.subset_span ⟨v, Finset.mem_coe.mpr hv, rfl⟩

/-- Enlarging the selected velocity set `γ` enlarges `ensembleSubspace f γ`. -/
theorem ensembleSubspace_mono {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ₁ γ₂ : Finset ι}
    (h : γ₁ ⊆ γ₂) : ensembleSubspace f γ₁ ≤ ensembleSubspace f γ₂ :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

/-- Any linear combination `∑ k ∈ γ, c k • f k` belongs to `ensembleSubspace f γ`. -/
theorem sum_smul_mem_ensembleSubspace (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (c : ι → ℝ) : (∑ k ∈ γ, c k • f k) ∈ ensembleSubspace f γ :=
  Submodule.sum_mem _ fun _ hk ↦ Submodule.smul_mem _ _ (mem_ensembleSubspace_of_mem hk)

/-- The `ℓ²`-orthogonal projection `P_{U(γ)}` of `u` onto `ensembleSubspace f γ`. -/
def ensembleSubspaceProj (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (u : EuclideanSpace ℝ (Fin N_x)) : EuclideanSpace ℝ (Fin N_x) :=
  (ensembleSubspace f γ).starProjection u

theorem ensembleSubspaceProj_def (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (u : EuclideanSpace ℝ (Fin N_x)) :
    ensembleSubspaceProj f γ u = (ensembleSubspace f γ).starProjection u := rfl

@[simp]
theorem ensembleSubspaceProj_mem (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (u : EuclideanSpace ℝ (Fin N_x)) : ensembleSubspaceProj f γ u ∈ ensembleSubspace f γ :=
  Submodule.starProjection_apply_mem (ensembleSubspace f γ) u

@[simp, grind =]
theorem ensembleSubspaceProj_empty (f : ι → EuclideanSpace ℝ (Fin N_x))
    (u : EuclideanSpace ℝ (Fin N_x)) : ensembleSubspaceProj f ∅ u = 0 := by
  simp [ensembleSubspaceProj]

/-- Orthogonal projection onto `ensembleSubspace f γ` fixes `u` iff `u ∈ ensembleSubspace f γ`. -/
theorem ensembleSubspaceProj_eq_self_iff {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι}
    {u : EuclideanSpace ℝ (Fin N_x)} :
    ensembleSubspaceProj f γ u = u ↔ u ∈ ensembleSubspace f γ :=
  Submodule.starProjection_eq_self_iff

/-- At any selected velocity node `v ∈ γ`, the orthogonal projection fixes `f v`. -/
theorem ensembleSubspaceProj_eq_self_of_mem {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι}
    {v : ι} (hv : v ∈ γ) : ensembleSubspaceProj f γ (f v) = f v :=
  ensembleSubspaceProj_eq_self_iff.mpr (mem_ensembleSubspace_of_mem hv)

/-- The residual `u - ensembleSubspaceProj f γ u` is orthogonal to `ensembleSubspace f γ`. -/
theorem inner_sub_ensembleSubspaceProj_eq_zero {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι}
    (u : EuclideanSpace ℝ (Fin N_x)) {w : EuclideanSpace ℝ (Fin N_x)}
    (hw : w ∈ ensembleSubspace f γ) : inner ℝ (u - ensembleSubspaceProj f γ u) w = 0 :=
  Submodule.starProjection_inner_eq_zero u w hw

/-- Orthogonal projection onto `ensembleSubspace f γ` is norm non-increasing. -/
theorem norm_ensembleSubspaceProj_le (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (u : EuclideanSpace ℝ (Fin N_x)) : ‖ensembleSubspaceProj f γ u‖ ≤ ‖u‖ :=
  (ensembleSubspace f γ).norm_starProjection_apply_le u

/-- The Euclidean projective distance `d(f(v), U(γ)) = ‖f v - P_{U(γ)}(f v)‖`. -/
def subspaceDist (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) : ℝ :=
  ‖f v - ensembleSubspaceProj f γ (f v)‖

theorem subspaceDist_def (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    subspaceDist f γ v = ‖f v - ensembleSubspaceProj f γ (f v)‖ := rfl

@[simp, grind =]
theorem subspaceDist_empty (f : ι → EuclideanSpace ℝ (Fin N_x)) (v : ι) :
    subspaceDist f ∅ v = ‖f v‖ := by simp [subspaceDist]

/-- The projective distance `subspaceDist f γ v` is nonnegative. -/
theorem subspaceDist_nonneg (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    0 ≤ subspaceDist f γ v := norm_nonneg _

/-- Exact Pythagorean decomposition of `‖f v - w‖ ^ 2` for any `w ∈ ensembleSubspace f γ`. -/
theorem norm_sub_sq_eq_subspaceDist_sq_add {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι}
    (v : ι) {w : EuclideanSpace ℝ (Fin N_x)} (hw : w ∈ ensembleSubspace f γ) :
    ‖f v - w‖ ^ 2 = subspaceDist f γ v ^ 2 + ‖ensembleSubspaceProj f γ (f v) - w‖ ^ 2 := by
  have horth := inner_sub_ensembleSubspaceProj_eq_zero (f v)
    (Submodule.sub_mem _ (ensembleSubspaceProj_mem f γ (f v)) hw)
  have hsplit : f v - w =
      (f v - ensembleSubspaceProj f γ (f v)) + (ensembleSubspaceProj f γ (f v) - w) := by abel
  rw [hsplit, subspaceDist, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

/-- Pythagorean decomposition `‖f v‖ ^ 2 = ‖P_{U(γ)}(f v)‖ ^ 2 + d(f(v), U(γ)) ^ 2`. -/
theorem norm_sq_eq_ensembleSubspaceProj_sq_add_subspaceDist_sq
    (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    ‖f v‖ ^ 2 = ‖ensembleSubspaceProj f γ (f v)‖ ^ 2 + subspaceDist f γ v ^ 2 := by
  simpa [sub_zero, add_comm] using
    norm_sub_sq_eq_subspaceDist_sq_add (f := f) (γ := γ) v (Submodule.zero_mem _)

/-- Best-approximation property: `subspaceDist f γ v ≤ ‖f v - w‖` for `w ∈ ensembleSubspace f γ`. -/
theorem subspaceDist_le_norm_sub_of_mem {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι}
    (v : ι) {w : EuclideanSpace ℝ (Fin N_x)} (hw : w ∈ ensembleSubspace f γ) :
    subspaceDist f γ v ≤ ‖f v - w‖ := by
  refine (sq_le_sq₀ (subspaceDist_nonneg f γ v) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_eq_subspaceDist_sq_add v hw]
  linarith [sq_nonneg ‖ensembleSubspaceProj f γ (f v) - w‖]

/-- The projective distance `subspaceDist f γ v` never exceeds `‖f v‖`. -/
theorem subspaceDist_le_norm (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    subspaceDist f γ v ≤ ‖f v‖ := by
  simpa using subspaceDist_le_norm_sub_of_mem (f := f) (γ := γ) v (Submodule.zero_mem _)

/-- `subspaceDist f γ v = 0` if and only if `f v ∈ ensembleSubspace f γ`. -/
@[simp]
theorem subspaceDist_eq_zero_iff {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v : ι} :
    subspaceDist f γ v = 0 ↔ f v ∈ ensembleSubspace f γ := by
  rw [subspaceDist, norm_eq_zero, sub_eq_zero, eq_comm, ensembleSubspaceProj_eq_self_iff]

/-- `0 < subspaceDist f γ v` if and only if `f v ∉ ensembleSubspace f γ`. -/
theorem subspaceDist_pos_iff {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v : ι} :
    0 < subspaceDist f γ v ↔ f v ∉ ensembleSubspace f γ := by
  rw [lt_iff_le_and_ne, and_iff_right (subspaceDist_nonneg f γ v), ne_comm, ne_eq]
  exact not_congr subspaceDist_eq_zero_iff

/-- At any selected velocity node `v ∈ γ`, the projective distance vanishes. -/
theorem subspaceDist_eq_zero_of_mem {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v : ι}
    (hv : v ∈ γ) : subspaceDist f γ v = 0 :=
  subspaceDist_eq_zero_iff.mpr (mem_ensembleSubspace_of_mem hv)

/-- Subset antitonicity: `γ₁ ⊆ γ₂` implies `subspaceDist f γ₂ v ≤ subspaceDist f γ₁ v`. -/
theorem subspaceDist_le_of_subset {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ₁ γ₂ : Finset ι}
    (h : γ₁ ⊆ γ₂) (v : ι) : subspaceDist f γ₂ v ≤ subspaceDist f γ₁ v :=
  subspaceDist_le_norm_sub_of_mem v
    (ensembleSubspace_mono h (ensembleSubspaceProj_mem f γ₁ (f v)))

/-- Nonzero projective distance implies `f v ≠ 0`. -/
theorem ne_zero_of_subspaceDist_ne_zero {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι}
    {v : ι} (hd : subspaceDist f γ v ≠ 0) : f v ≠ 0 :=
  fun h0 ↦ hd (subspaceDist_eq_zero_iff.mpr (h0 ▸ Submodule.zero_mem _))

/-- Strictly positive projective distance implies `0 < ‖f v‖`. -/
theorem norm_pos_of_subspaceDist_pos {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v : ι}
    (hd : 0 < subspaceDist f γ v) : 0 < ‖f v‖ :=
  lt_of_lt_of_le hd (subspaceDist_le_norm f γ v)

/-- Pointwise spatial `ℓ²` relative error `‖fH v - fB v‖ / ‖fH v‖` at velocity node `v`. -/
def relError (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (v : ι) : ℝ := ‖fH v - fB v‖ / ‖fH v‖

theorem relError_def (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (v : ι) :
    relError fH fB v = ‖fH v - fB v‖ / ‖fH v‖ := rfl

/-- Pointwise relative error is nonnegative. -/
theorem relError_nonneg (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (v : ι) :
    0 ≤ relError fH fB v := div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp, grind =]
theorem relError_self (f : ι → EuclideanSpace ℝ (Fin N_x)) (v : ι) : relError f f v = 0 := by
  simp [relError]

/-- When `fH v ≠ 0`, `relError fH fB v * ‖fH v‖ = ‖fH v - fB v‖`. -/
theorem relError_mul_norm_eq {fH : ι → EuclideanSpace ℝ (Fin N_x)}
    (fB : ι → EuclideanSpace ℝ (Fin N_x)) {v : ι} (hfH : fH v ≠ 0) :
    relError fH fB v * ‖fH v‖ = ‖fH v - fB v‖ :=
  div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hfH)

/-- When `fH v ≠ 0`, `relError fH fB v = 0` if and only if `fH v = fB v`. -/
theorem relError_eq_zero_iff_of_ne_zero {fH fB : ι → EuclideanSpace ℝ (Fin N_x)} {v : ι}
    (hfH : fH v ≠ 0) : relError fH fB v = 0 ↔ fH v = fB v := by
  rw [relError, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]; exact or_iff_left hfH

/-- Relative projective distance `d(f(v), U(γ)) / ‖f(v)‖` at velocity node `v`. -/
def relSubspaceDist (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) : ℝ :=
  subspaceDist f γ v / ‖f v‖

theorem relSubspaceDist_def (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    relSubspaceDist f γ v = subspaceDist f γ v / ‖f v‖ := rfl

/-- Relative projective distance is nonnegative. -/
theorem relSubspaceDist_nonneg (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    0 ≤ relSubspaceDist f γ v := div_nonneg (subspaceDist_nonneg f γ v) (norm_nonneg _)

/-- Relative projective distance never exceeds `1`. -/
theorem relSubspaceDist_le_one (f : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    relSubspaceDist f γ v ≤ 1 :=
  div_le_one_of_le₀ (subspaceDist_le_norm f γ v) (norm_nonneg _)

/-- At any selected velocity node `v ∈ γ`, `relSubspaceDist f γ v = 0`. -/
theorem relSubspaceDist_eq_zero_of_mem {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v : ι}
    (hv : v ∈ γ) : relSubspaceDist f γ v = 0 := by
  simp [relSubspaceDist, subspaceDist_eq_zero_of_mem hv]

/-- `0 < relSubspaceDist f γ v` if and only if `0 < subspaceDist f γ v`. -/
theorem relSubspaceDist_pos_iff {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v : ι} :
    0 < relSubspaceDist f γ v ↔ 0 < subspaceDist f γ v := by
  refine ⟨fun h ↦ ?_, fun hd ↦ div_pos hd (norm_pos_of_subspaceDist_pos hd)⟩
  by_contra hle
  have h0 : subspaceDist f γ v = 0 := le_antisymm (not_lt.mp hle) (subspaceDist_nonneg f γ v)
  simp [relSubspaceDist, h0] at h

/-- Subset antitonicity: `γ₁ ⊆ γ₂` implies `relSubspaceDist f γ₂ v ≤ relSubspaceDist f γ₁ v`. -/
theorem relSubspaceDist_le_of_subset {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ₁ γ₂ : Finset ι}
    (h : γ₁ ⊆ γ₂) (v : ι) : relSubspaceDist f γ₂ v ≤ relSubspaceDist f γ₁ v :=
  div_le_div_of_nonneg_right (subspaceDist_le_of_subset h v) (norm_nonneg _)

/-- In-plane relative error `‖P_{U_H(γ)}(fH v) - fB v‖ / ‖fH v‖`. -/
def inPlaneRelError (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) : ℝ :=
  ‖ensembleSubspaceProj fH γ (fH v) - fB v‖ / ‖fH v‖

theorem inPlaneRelError_def (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    inPlaneRelError fH fB γ v = ‖ensembleSubspaceProj fH γ (fH v) - fB v‖ / ‖fH v‖ := rfl

/-- In-plane relative error is nonnegative. -/
theorem inPlaneRelError_nonneg (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    0 ≤ inPlaneRelError fH fB γ v := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Balance ratio `R_e(v) = ‖P_{U_H(γ)}(fH v) - fB v‖ / d^H(fH v, U_H(γ))`. -/
def inPlaneBalanceRatio (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) : ℝ :=
  ‖ensembleSubspaceProj fH γ (fH v) - fB v‖ / subspaceDist fH γ v

theorem inPlaneBalanceRatio_def (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    inPlaneBalanceRatio fH fB γ v =
      ‖ensembleSubspaceProj fH γ (fH v) - fB v‖ / subspaceDist fH γ v := rfl

/-- `inPlaneBalanceRatio fH fB γ v` is nonnegative. -/
theorem inPlaneBalanceRatio_nonneg (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    (v : ι) : 0 ≤ inPlaneBalanceRatio fH fB γ v :=
  div_nonneg (norm_nonneg _) (subspaceDist_nonneg fH γ v)

/-- Maximum relative projective distance `max_{w ∈ ι} relSubspaceDist f γ w` across `ι`. -/
def maxRelSubspaceDist [Fintype ι] [Nonempty ι] (f : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun w ↦ relSubspaceDist f γ w)

theorem maxRelSubspaceDist_def [Fintype ι] [Nonempty ι] (f : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) : maxRelSubspaceDist f γ =
      Finset.univ.sup' Finset.univ_nonempty (fun w ↦ relSubspaceDist f γ w) := rfl

/-- Pointwise relative projective distance is bounded above by `maxRelSubspaceDist f γ`. -/
theorem le_maxRelSubspaceDist [Fintype ι] [Nonempty ι] (f : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) (v : ι) : relSubspaceDist f γ v ≤ maxRelSubspaceDist f γ :=
  Finset.le_sup' (fun w ↦ relSubspaceDist f γ w) (Finset.mem_univ v)

/-- `maxRelSubspaceDist f γ ≤ B` iff `relSubspaceDist f γ w ≤ B` for every `w : ι`. -/
theorem maxRelSubspaceDist_le_iff [Fintype ι] [Nonempty ι] {f : ι → EuclideanSpace ℝ (Fin N_x)}
    {γ : Finset ι} {B : ℝ} :
    maxRelSubspaceDist f γ ≤ B ↔ ∀ w : ι, relSubspaceDist f γ w ≤ B := by simp [maxRelSubspaceDist]

/-- `maxRelSubspaceDist f γ` is nonnegative. -/
theorem maxRelSubspaceDist_nonneg [Fintype ι] [Nonempty ι] (f : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) : 0 ≤ maxRelSubspaceDist f γ := by
  obtain ⟨v⟩ := ‹Nonempty ι›
  exact le_trans (relSubspaceDist_nonneg f γ v) (le_maxRelSubspaceDist f γ v)

/-- `maxRelSubspaceDist f γ` never exceeds `1`. -/
theorem maxRelSubspaceDist_le_one [Fintype ι] [Nonempty ι] (f : ι → EuclideanSpace ℝ (Fin N_x))
    (γ : Finset ι) : maxRelSubspaceDist f γ ≤ 1 :=
  maxRelSubspaceDist_le_iff.mpr (relSubspaceDist_le_one f γ)

/-- Subset antitonicity: `γ₁ ⊆ γ₂` implies `maxRelSubspaceDist f γ₂ ≤ maxRelSubspaceDist f γ₁`. -/
theorem maxRelSubspaceDist_le_of_subset [Fintype ι] [Nonempty ι]
    {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ₁ γ₂ : Finset ι} (h : γ₁ ⊆ γ₂) :
    maxRelSubspaceDist f γ₂ ≤ maxRelSubspaceDist f γ₁ :=
  maxRelSubspaceDist_le_iff.mpr fun w ↦
    le_trans (relSubspaceDist_le_of_subset h w) (le_maxRelSubspaceDist f γ₁ w)

private theorem norm_sub_le_subspaceDist_add_inPlane
    (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    ‖fH v - fB v‖ ≤ subspaceDist fH γ v + ‖ensembleSubspaceProj fH γ (fH v) - fB v‖ := by
  have hsplit : fH v - fB v =
      (fH v - ensembleSubspaceProj fH γ (fH v)) + (ensembleSubspaceProj fH γ (fH v) - fB v) := by
    abel
  rw [hsplit, subspaceDist]; exact norm_add_le _ _

/-- Decomposition of the pointwise relative error into relative projective distance plus in-plane
relative error via orthogonal projection onto `ensembleSubspace fH γ`. -/
theorem relError_le_relSubspaceDist_add_inPlaneRelError
    (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (v : ι) :
    relError fH fB v ≤ relSubspaceDist fH γ v + inPlaneRelError fH fB γ v := by
  rw [relError, relSubspaceDist, inPlaneRelError, ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_subspaceDist_add_inPlane fH fB γ v) (norm_nonneg _)

/-- Guarded strict-division companion for the relative error decomposition when `fH v ≠ 0`,
certifying `0 < ‖fH v‖` and cleared-denominator equality. -/
theorem relError_le_relSubspaceDist_add_inPlaneRelError_of_ne_zero
    {fH : ι → EuclideanSpace ℝ (Fin N_x)} (fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι)
    {v : ι} (hfH : fH v ≠ 0) :
    0 < ‖fH v‖ ∧ relError fH fB v * ‖fH v‖ = ‖fH v - fB v‖ ∧
      relError fH fB v ≤ relSubspaceDist fH γ v + inPlaneRelError fH fB γ v := by
  have hpos : 0 < ‖fH v‖ := norm_pos_iff.mpr hfH
  refine ⟨hpos, relError_mul_norm_eq fB hfH, ?_⟩
  rw [relError, relSubspaceDist, inPlaneRelError, ← add_div, div_le_div_iff_of_pos_right hpos]
  exact norm_sub_le_subspaceDist_add_inPlane fH fB γ v

/-- Exact pointwise factorization of relative projective distance plus in-plane relative error
when `subspaceDist fH γ v ≠ 0`. -/
theorem relSubspaceDist_add_inPlaneRelError_eq
    {fH : ι → EuclideanSpace ℝ (Fin N_x)} (fB : ι → EuclideanSpace ℝ (Fin N_x)) {γ : Finset ι}
    {v : ι} (hd : subspaceDist fH γ v ≠ 0) :
    relSubspaceDist fH γ v + inPlaneRelError fH fB γ v =
      relSubspaceDist fH γ v * (1 + inPlaneBalanceRatio fH fB γ v) := by
  have hnorm : ‖fH v‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_of_subspaceDist_ne_zero hd)
  rw [relSubspaceDist, inPlaneRelError, inPlaneBalanceRatio]; field_simp [hd, hnorm]

/-- Upper bound replacing the pointwise relative projective distance factor by the velocity-grid
maximum `maxRelSubspaceDist fH γ` when `0 < subspaceDist fH γ v`. -/
theorem relSubspaceDist_add_inPlaneRelError_le_max_mul [Fintype ι] [Nonempty ι]
    {fH : ι → EuclideanSpace ℝ (Fin N_x)} (fB : ι → EuclideanSpace ℝ (Fin N_x)) {γ : Finset ι}
    {v : ι} (hd : 0 < subspaceDist fH γ v) :
    relSubspaceDist fH γ v + inPlaneRelError fH fB γ v ≤
      maxRelSubspaceDist fH γ * (1 + inPlaneBalanceRatio fH fB γ v) := by
  rw [relSubspaceDist_add_inPlaneRelError_eq fB (ne_of_gt hd)]
  exact mul_le_mul_of_nonneg_right (le_maxRelSubspaceDist fH γ v)
    (by linarith [inPlaneBalanceRatio_nonneg fH fB γ v])

/-- Repaired relative error bound: whenever `0 < subspaceDist fH γ v`, `relError fH fB v` is at
most `maxRelSubspaceDist fH γ * (1 + inPlaneBalanceRatio fH fB γ v)`. -/
theorem relError_le_max_relSubspaceDist_mul [Fintype ι] [Nonempty ι]
    {fH : ι → EuclideanSpace ℝ (Fin N_x)} (fB : ι → EuclideanSpace ℝ (Fin N_x)) {γ : Finset ι}
    {v : ι} (hd : 0 < subspaceDist fH γ v) :
    relError fH fB v ≤ maxRelSubspaceDist fH γ * (1 + inPlaneBalanceRatio fH fB γ v) :=
  le_trans (relError_le_relSubspaceDist_add_inPlaneRelError fH fB γ v)
    (relSubspaceDist_add_inPlaneRelError_le_max_mul fB hd)

/-- Companion relative error bound under `∀ w, fH w ≠ 0` and `0 < subspaceDist fH γ v`, certifying
strictly positive norms `‖fH w‖` across all velocity nodes in `maxRelSubspaceDist fH γ`. -/
theorem relError_le_max_relSubspaceDist_mul_of_forall_ne_zero [Fintype ι] [Nonempty ι]
    {fH : ι → EuclideanSpace ℝ (Fin N_x)} (fB : ι → EuclideanSpace ℝ (Fin N_x)) {γ : Finset ι}
    {v : ι} (hfH : ∀ w, fH w ≠ 0) (hd : 0 < subspaceDist fH γ v) :
    (∀ w, 0 < ‖fH w‖ ∧ relSubspaceDist fH γ w * ‖fH w‖ = subspaceDist fH γ w) ∧
      relError fH fB v ≤ maxRelSubspaceDist fH γ * (1 + inPlaneBalanceRatio fH fB γ v) :=
  ⟨fun w ↦ ⟨norm_pos_iff.mpr (hfH w), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hfH w))⟩,
    relError_le_max_relSubspaceDist_mul fB hd⟩

/-- Exact Pythagorean identity for the squared relative error whenever `fB v` belongs to
`ensembleSubspace fH γ`: the residual `fH v - ensembleSubspaceProj fH γ (fH v)` is orthogonal to
`ensembleSubspaceProj fH γ (fH v) - fB v` in `EuclideanSpace ℝ (Fin N_x)`. -/
theorem relError_sq_eq_of_mem_ensembleSubspace
    {fH fB : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v : ι}
    (hfB : fB v ∈ ensembleSubspace fH γ) :
    relError fH fB v ^ 2 = relSubspaceDist fH γ v ^ 2 + inPlaneRelError fH fB γ v ^ 2 := by
  rw [relError, relSubspaceDist, inPlaneRelError, div_pow, div_pow, div_pow, ← add_div,
    norm_sub_sq_eq_subspaceDist_sq_add v hfB]

section ErrataCounterexamples

private theorem norm_vec3_eq {a b c r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 + c ^ 2 = r ^ 2) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simpa using h

private theorem norm_vec2_eq {a b r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simpa using h

private theorem ensembleSubspaceProj_singleton_eq {ι : Type*} {N_x : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin N_x)) (k : ι) (u : EuclideanSpace ℝ (Fin N_x)) (c : ℝ)
    (horth : inner ℝ (u - c • f k) (f k) = 0) : ensembleSubspaceProj f {k} u = c • f k := by
  have hk : c • f k ∈ ensembleSubspace f {k} :=
    Submodule.smul_mem _ c (mem_ensembleSubspace_of_mem (Finset.mem_singleton_self k))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hk fun w hw ↦ ?_
  have hspan : ensembleSubspace f {k} = ℝ ∙ f k := by simp [ensembleSubspace]
  rw [hspan, Submodule.mem_span_singleton] at hw
  rcases hw with ⟨t, rfl⟩; rw [inner_smul_right, horth, mul_zero]

/-- Explicit strictly positive velocity-grid counterexample showing that replacing the pointwise
relative projective distance by its velocity-grid maximum yields a strict inequality `<`: for
`fH, fB : Fin 3 → EuclideanSpace ℝ (Fin 3)` and `γ = {0}`, every coordinate of `fH` and `fB` is
strictly positive, `fB w ∈ ensembleSubspace fH γ` for all `w`, `0 < ‖fH w‖` for all `w`, and
`0 < subspaceDist fH γ v` at both non-selected points `v ∈ {1, 2}`, yet at `v = 1` the left-hand
sum (`16 / 13`) is strictly less than the maximum-multiplied right-hand side (`48 / 25`). -/
theorem exists_strict_lt_in_empirical_error_lemma :
    ∃ (fH fB : Fin 3 → EuclideanSpace ℝ (Fin 3)) (γ : Finset (Fin 3)),
      γ = {0} ∧ (∀ w i, 0 < fH w i) ∧ (∀ w i, 0 < fB w i) ∧
      (∀ w, fB w ∈ ensembleSubspace fH γ) ∧ (∀ w, 0 < ‖fH w‖) ∧
      0 < subspaceDist fH γ 1 ∧ 0 < subspaceDist fH γ 2 ∧
      relSubspaceDist fH γ 1 + inPlaneRelError fH fB γ 1 <
        maxRelSubspaceDist fH γ * (1 + inPlaneBalanceRatio fH fB γ 1) := by
  let fH : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 2, 2], !₂[22, 29, 14], !₂[10, 11, 2]]
  let fB : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 2, 2]
  let γ : Finset (Fin 3) := {0}
  have hn0 : ‖fH 0‖ = 3 := norm_vec3_eq (by norm_num) (by norm_num)
  have hn1 : ‖fH 1‖ = 39 := norm_vec3_eq (by norm_num) (by norm_num)
  have hn2 : ‖fH 2‖ = 15 := norm_vec3_eq (by norm_num) (by norm_num)
  have hp1 : ensembleSubspaceProj fH γ (fH 1) = (12 : ℝ) • fH 0 :=
    ensembleSubspaceProj_singleton_eq fH 0 (fH 1) 12
      (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [fH]; norm_num)
  have hp2 : ensembleSubspaceProj fH γ (fH 2) = (4 : ℝ) • fH 0 :=
    ensembleSubspaceProj_singleton_eq fH 0 (fH 2) 4
      (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [fH]; norm_num)
  have hd1 : subspaceDist fH γ 1 = 15 := by
    have hsub : fH 1 - (12 : ℝ) • fH 0 = !₂[10, 5, -10] := by
      ext i; fin_cases i <;> simp [fH] <;> norm_num
    rw [subspaceDist, hp1, hsub]; exact norm_vec3_eq (by norm_num) (by norm_num)
  have hd2 : subspaceDist fH γ 2 = 9 := by
    have hsub : fH 2 - (4 : ℝ) • fH 0 = !₂[6, 3, -6] := by
      ext i; fin_cases i <;> simp [fH] <;> norm_num
    rw [subspaceDist, hp2, hsub]; exact norm_vec3_eq (by norm_num) (by norm_num)
  have hip1 : ‖ensembleSubspaceProj fH γ (fH 1) - fB 1‖ = 33 := by
    have hsub : (12 : ℝ) • fH 0 - fB 1 = !₂[11, 22, 22] := by
      ext i; fin_cases i <;> simp [fH, fB] <;> norm_num
    rw [hp1, hsub]; exact norm_vec3_eq (by norm_num) (by norm_num)
  have hmax : maxRelSubspaceDist fH γ = 3 / 5 := by
    refine le_antisymm (maxRelSubspaceDist_le_iff.mpr fun | 0 => ?_ | 1 => ?_ | 2 => ?_) ?_
    · have hd0 := relSubspaceDist_eq_zero_of_mem (f := fH) (Finset.mem_singleton_self 0); linarith
    · rw [relSubspaceDist, hd1, hn1]; norm_num
    · rw [relSubspaceDist, hd2, hn2]; norm_num
    · have hle2 := le_maxRelSubspaceDist fH γ 2; rw [relSubspaceDist, hd2, hn2] at hle2; linarith
  refine ⟨fH, fB, γ, rfl, ?_, ?_, fun _ ↦ mem_ensembleSubspace_of_mem (Finset.mem_singleton_self 0),
    fun | 0 => by linarith | 1 => by linarith | 2 => by linarith, by linarith, by linarith, ?_⟩
  · intro w i; fin_cases w <;> fin_cases i <;> simp [fH]
  · intro _ i; fin_cases i <;> simp [fB]
  · rw [relSubspaceDist, inPlaneRelError, inPlaneBalanceRatio, hd1, hn1, hip1, hmax]; norm_num

/-- Explicit strictly positive ensemble demonstrating that `0 < subspaceDist fH γ v` is essential
when dividing by `subspaceDist fH γ v`: for `fH, fB : Fin 3 → EuclideanSpace ℝ (Fin 2)` and
`γ = {0, 1}`, `{fH 0, fH 1}` spans `EuclideanSpace ℝ (Fin 2)` so `subspaceDist fH γ v = 0` for all
`v` and `maxRelSubspaceDist fH γ = 0`, while every coordinate of `fH` and `fB` is strictly
positive, `fB w ∈ ensembleSubspace fH γ`, and `0 < relError fH fB 2`. -/
theorem exists_pos_relError_with_zero_subspaceDist :
    ∃ (fH fB : Fin 3 → EuclideanSpace ℝ (Fin 2)) (γ : Finset (Fin 3)),
      γ = {0, 1} ∧ ensembleSubspace fH γ = ⊤ ∧
      (∀ w i, 0 < fH w i) ∧ (∀ w i, 0 < fB w i) ∧
      (∀ w, fB w ∈ ensembleSubspace fH γ) ∧ (∀ w, 0 < ‖fH w‖) ∧
      (∀ v, subspaceDist fH γ v = 0) ∧ 0 < relError fH fB 2 ∧
      maxRelSubspaceDist fH γ * (1 + inPlaneBalanceRatio fH fB γ 2) < relError fH fB 2 := by
  let fH : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[3, 4], !₂[4, 3], !₂[6, 8]]
  let fB : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[3, 4]
  let γ : Finset (Fin 3) := {0, 1}
  have htop : ensembleSubspace fH γ = ⊤ := by
    rw [eq_top_iff]; intro u _
    have h0 : fH 0 ∈ ensembleSubspace fH γ := mem_ensembleSubspace_of_mem (by simp [γ])
    have h1 : fH 1 ∈ ensembleSubspace fH γ := mem_ensembleSubspace_of_mem (by simp [γ])
    have hu : u = ((4 * u 1 - 3 * u 0) / 7) • fH 0 + ((4 * u 0 - 3 * u 1) / 7) • fH 1 := by
      ext i; fin_cases i <;> simp [fH] <;> ring
    rw [hu]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  have hd_zero : ∀ v, subspaceDist fH γ v = 0 := fun v ↦
    subspaceDist_eq_zero_iff.mpr (htop.symm ▸ Submodule.mem_top)
  have hmax_zero : maxRelSubspaceDist fH γ = 0 :=
    le_antisymm (maxRelSubspaceDist_le_iff.mpr fun w ↦ by simp [relSubspaceDist, hd_zero w])
      (maxRelSubspaceDist_nonneg fH γ)
  have hn0 : ‖fH 0‖ = 5 := norm_vec2_eq (by norm_num) (by norm_num)
  have hn1 : ‖fH 1‖ = 5 := norm_vec2_eq (by norm_num) (by norm_num)
  have hn2 : ‖fH 2‖ = 10 := norm_vec2_eq (by norm_num) (by norm_num)
  have hrel2 : relError fH fB 2 = 1 / 2 := by
    have hsub : fH 2 - fB 2 = !₂[3, 4] := by ext i; fin_cases i <;> simp [fH, fB] <;> norm_num
    rw [relError, hn2, hsub, norm_vec2_eq (r := 5) (by norm_num) (by norm_num)]; norm_num
  refine ⟨fH, fB, γ, rfl, htop, ?_, ?_, fun _ ↦ htop.symm ▸ Submodule.mem_top,
    fun | 0 => by linarith | 1 => by linarith | 2 => by linarith, hd_zero, by linarith, ?_⟩
  · intro w i; fin_cases w <;> fin_cases i <;> simp [fH]
  · intro _ i; fin_cases i <;> simp [fB]
  · rw [hmax_zero, zero_mul, hrel2]; norm_num

end ErrataCounterexamples

section SimilarityRatioAndEmpiricalBound

variable {ι : Type*} {N_x : ℕ}

/-- Similarity ratio `R_s = maxRelSubspaceDist fH γ / maxRelSubspaceDist fL γ`. -/
def similarityRatio [Fintype ι] [Nonempty ι]
    (fH fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) : ℝ :=
  maxRelSubspaceDist fH γ / maxRelSubspaceDist fL γ

theorem similarityRatio_def [Fintype ι] [Nonempty ι]
    (fH fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) :
    similarityRatio fH fL γ = maxRelSubspaceDist fH γ / maxRelSubspaceDist fL γ := rfl

/-- `similarityRatio fH fL γ` is nonnegative. -/
theorem similarityRatio_nonneg [Fintype ι] [Nonempty ι]
    (fH fL : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) : 0 ≤ similarityRatio fH fL γ :=
  div_nonneg (maxRelSubspaceDist_nonneg fH γ) (maxRelSubspaceDist_nonneg fL γ)

/-- When `0 < maxRelSubspaceDist f γ`, `similarityRatio f f γ = 1`. -/
theorem similarityRatio_self [Fintype ι] [Nonempty ι]
    {f : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} (hf : 0 < maxRelSubspaceDist f γ) :
    similarityRatio f f γ = 1 := div_self (ne_of_gt hf)

/-- When `0 < maxRelSubspaceDist fL γ`, `maxRelSubspaceDist fH γ` factors as
`similarityRatio fH fL γ * maxRelSubspaceDist fL γ`. -/
theorem maxRelSubspaceDist_eq_similarityRatio_mul [Fintype ι] [Nonempty ι]
    (fH : ι → EuclideanSpace ℝ (Fin N_x)) {fL : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι}
    (hL : 0 < maxRelSubspaceDist fL γ) :
    maxRelSubspaceDist fH γ = similarityRatio fH fL γ * maxRelSubspaceDist fL γ :=
  (div_mul_cancel₀ _ (ne_of_gt hL)).symm

/-- Pointwise relative error bound in terms of `similarityRatio fH fL γ`, low-fidelity maximum
relative projective distance, and `inPlaneBalanceRatio fH fB γ v`. -/
theorem relError_le_similarityRatio_mul_lf_max [Fintype ι] [Nonempty ι]
    {fH fL : ι → EuclideanSpace ℝ (Fin N_x)} (fB : ι → EuclideanSpace ℝ (Fin N_x)) {γ : Finset ι}
    {v : ι} (hL : 0 < maxRelSubspaceDist fL γ) (hd : 0 < subspaceDist fH γ v) :
    relError fH fB v ≤ similarityRatio fH fL γ *
      (maxRelSubspaceDist fL γ * (1 + inPlaneBalanceRatio fH fB γ v)) := by
  rw [← mul_assoc, ← maxRelSubspaceDist_eq_similarityRatio_mul fH hL]
  exact relError_le_max_relSubspaceDist_mul fB hd

/-- Empirical error bound `\mathcal{E}^{n+1} = maxRelSubspaceDist fL γ * (1 + R_e(vEnd))`. -/
def empiricalErrorBound [Fintype ι] [Nonempty ι]
    (fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (vEnd : ι) : ℝ :=
  maxRelSubspaceDist fL γ * (1 + inPlaneBalanceRatio fH fB γ vEnd)

theorem empiricalErrorBound_def [Fintype ι] [Nonempty ι]
    (fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (vEnd : ι) :
    empiricalErrorBound fH fL fB γ vEnd =
      maxRelSubspaceDist fL γ * (1 + inPlaneBalanceRatio fH fB γ vEnd) := rfl

/-- `empiricalErrorBound fH fL fB γ vEnd` is nonnegative. -/
theorem empiricalErrorBound_nonneg [Fintype ι] [Nonempty ι]
    (fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (vEnd : ι) :
    0 ≤ empiricalErrorBound fH fL fB γ vEnd :=
  mul_nonneg (maxRelSubspaceDist_nonneg fL γ)
    (by linarith [inPlaneBalanceRatio_nonneg fH fB γ vEnd])

/-- Leave-last-out empirical error bound evaluating `inPlaneBalanceRatio` at `vEnd` against
`γ.erase vEnd`, so `vEnd ∈ γ` retains positive distance when `fH vEnd ∉ U_H(γ.erase vEnd)`. -/
def empiricalErrorBoundLeaveLast [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (vEnd : ι) : ℝ :=
  maxRelSubspaceDist fL γ * (1 + inPlaneBalanceRatio fH fB (γ.erase vEnd) vEnd)

theorem empiricalErrorBoundLeaveLast_def [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (vEnd : ι) :
    empiricalErrorBoundLeaveLast fH fL fB γ vEnd =
      maxRelSubspaceDist fL γ * (1 + inPlaneBalanceRatio fH fB (γ.erase vEnd) vEnd) := rfl

/-- `empiricalErrorBoundLeaveLast fH fL fB γ vEnd` is nonnegative. -/
theorem empiricalErrorBoundLeaveLast_nonneg [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)) (γ : Finset ι) (vEnd : ι) :
    0 ≤ empiricalErrorBoundLeaveLast fH fL fB γ vEnd :=
  mul_nonneg (maxRelSubspaceDist_nonneg fL γ)
    (by linarith [inPlaneBalanceRatio_nonneg fH fB (γ.erase vEnd) vEnd])

/-- When `vEnd ∉ γ`, `empiricalErrorBoundLeaveLast` coincides with `empiricalErrorBound`. -/
theorem empiricalErrorBoundLeaveLast_eq_of_notMem [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)) {γ : Finset ι} {vEnd : ι} (hv : vEnd ∉ γ) :
    empiricalErrorBoundLeaveLast fH fL fB γ vEnd = empiricalErrorBound fH fL fB γ vEnd := by
  simp [empiricalErrorBoundLeaveLast, empiricalErrorBound, Finset.erase_eq_of_notMem hv]

/-- Multiplicative bound of `relError fH fB v` by `similarityRatio * empiricalErrorBound` when
`0 < maxRelSubspaceDist fL γ`, `0 < subspaceDist fH γ v`, and `R_e(v) ≤ R_e(vEnd)`. -/
theorem relError_le_similarityRatio_mul_empiricalErrorBound [Fintype ι] [Nonempty ι]
    {fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v vEnd : ι}
    (hL : 0 < maxRelSubspaceDist fL γ) (hd : 0 < subspaceDist fH γ v)
    (hRe : inPlaneBalanceRatio fH fB γ v ≤ inPlaneBalanceRatio fH fB γ vEnd) :
    relError fH fB v ≤ similarityRatio fH fL γ * empiricalErrorBound fH fL fB γ vEnd :=
  le_trans (relError_le_similarityRatio_mul_lf_max fB hL hd)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hL))
      (similarityRatio_nonneg fH fL γ))

/-- Quantitative empirical error bound: when `similarityRatio fH fL γ ≤ C_s`, `relError fH fB v` is
at most `C_s * empiricalErrorBound fH fL fB γ vEnd`. -/
theorem relError_le_const_mul_empiricalErrorBound [Fintype ι] [Nonempty ι]
    {fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v vEnd : ι} {C_s : ℝ}
    (hL : 0 < maxRelSubspaceDist fL γ) (hd : 0 < subspaceDist fH γ v)
    (hRe : inPlaneBalanceRatio fH fB γ v ≤ inPlaneBalanceRatio fH fB γ vEnd)
    (hRs : similarityRatio fH fL γ ≤ C_s) :
    relError fH fB v ≤ C_s * empiricalErrorBound fH fL fB γ vEnd :=
  le_trans (relError_le_similarityRatio_mul_empiricalErrorBound hL hd hRe)
    (mul_le_mul_of_nonneg_right hRs (empiricalErrorBound_nonneg fH fL fB γ vEnd))

/-- Near-unit similarity ratio corollary: if `|similarityRatio fH fL γ - 1| ≤ η`, then
`relError fH fB v ≤ (1 + η) * empiricalErrorBound fH fL fB γ vEnd`. -/
theorem relError_le_one_add_mul_empiricalErrorBound [Fintype ι] [Nonempty ι]
    {fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v vEnd : ι} {η : ℝ}
    (hL : 0 < maxRelSubspaceDist fL γ) (hd : 0 < subspaceDist fH γ v)
    (hRe : inPlaneBalanceRatio fH fB γ v ≤ inPlaneBalanceRatio fH fB γ vEnd)
    (hRs : |similarityRatio fH fL γ - 1| ≤ η) :
    relError fH fB v ≤ (1 + η) * empiricalErrorBound fH fL fB γ vEnd :=
  relError_le_const_mul_empiricalErrorBound hL hd hRe (by linarith [(abs_le.mp hRs).2])

/-- Leave-last-out empirical error bound theorem when
`inPlaneBalanceRatio fH fB γ v ≤ inPlaneBalanceRatio fH fB (γ.erase vEnd) vEnd`. -/
theorem relError_le_similarityRatio_mul_empiricalErrorBoundLeaveLast
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v vEnd : ι}
    (hL : 0 < maxRelSubspaceDist fL γ) (hd : 0 < subspaceDist fH γ v)
    (hRe : inPlaneBalanceRatio fH fB γ v ≤ inPlaneBalanceRatio fH fB (γ.erase vEnd) vEnd) :
    relError fH fB v ≤ similarityRatio fH fL γ * empiricalErrorBoundLeaveLast fH fL fB γ vEnd :=
  le_trans (relError_le_similarityRatio_mul_lf_max fB hL hd)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hL))
      (similarityRatio_nonneg fH fL γ))

/-- Quantitative leave-last-out empirical error bound when `similarityRatio fH fL γ ≤ C_s`. -/
theorem relError_le_const_mul_empiricalErrorBoundLeaveLast
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {fH fL fB : ι → EuclideanSpace ℝ (Fin N_x)} {γ : Finset ι} {v vEnd : ι} {C_s : ℝ}
    (hL : 0 < maxRelSubspaceDist fL γ) (hd : 0 < subspaceDist fH γ v)
    (hRe : inPlaneBalanceRatio fH fB γ v ≤ inPlaneBalanceRatio fH fB (γ.erase vEnd) vEnd)
    (hRs : similarityRatio fH fL γ ≤ C_s) :
    relError fH fB v ≤ C_s * empiricalErrorBoundLeaveLast fH fL fB γ vEnd :=
  le_trans (relError_le_similarityRatio_mul_empiricalErrorBoundLeaveLast hL hd hRe)
    (mul_le_mul_of_nonneg_right hRs (empiricalErrorBoundLeaveLast_nonneg fH fL fB γ vEnd))

end SimilarityRatioAndEmpiricalBound

section PhaseSpaceL1Error

variable {ι : Type*} {N_x : ℕ}

/-- Discrete phase-space `ℓ¹` norm `∑ ℓ : ι, ∑ i : Fin N_x, |f ℓ i|` across velocity and space. -/
def phaseSpaceL1Norm [Fintype ι] (f : ι → EuclideanSpace ℝ (Fin N_x)) : ℝ :=
  ∑ ℓ : ι, ∑ i : Fin N_x, |f ℓ i|

theorem phaseSpaceL1Norm_def [Fintype ι] (f : ι → EuclideanSpace ℝ (Fin N_x)) :
    phaseSpaceL1Norm f = ∑ ℓ : ι, ∑ i : Fin N_x, |f ℓ i| := rfl

/-- `phaseSpaceL1Norm f` is nonnegative. -/
theorem phaseSpaceL1Norm_nonneg [Fintype ι] (f : ι → EuclideanSpace ℝ (Fin N_x)) :
    0 ≤ phaseSpaceL1Norm f := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem phaseSpaceL1Norm_zero [Fintype ι] :
    phaseSpaceL1Norm (0 : ι → EuclideanSpace ℝ (Fin N_x)) = 0 := by simp [phaseSpaceL1Norm]

@[simp]
theorem phaseSpaceL1Norm_neg [Fintype ι] (f : ι → EuclideanSpace ℝ (Fin N_x)) :
    phaseSpaceL1Norm (-f) = phaseSpaceL1Norm f := by simp [phaseSpaceL1Norm]

/-- Positive homogeneity of `phaseSpaceL1Norm`. -/
theorem phaseSpaceL1Norm_smul [Fintype ι] (c : ℝ) (f : ι → EuclideanSpace ℝ (Fin N_x)) :
    phaseSpaceL1Norm (c • f) = |c| * phaseSpaceL1Norm f := by
  simp_rw [phaseSpaceL1Norm, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
    ← Finset.mul_sum]

/-- Definiteness: `phaseSpaceL1Norm f = 0` if and only if `f = 0` everywhere on the grid. -/
@[simp]
theorem phaseSpaceL1Norm_eq_zero_iff [Fintype ι] {f : ι → EuclideanSpace ℝ (Fin N_x)} :
    phaseSpaceL1Norm f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ phaseSpaceL1Norm_zero⟩
  rw [phaseSpaceL1Norm,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _] at h
  ext ℓ i
  have hℓ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp (h ℓ (Finset.mem_univ ℓ))
  exact abs_eq_zero.mp (hℓ i (Finset.mem_univ i))

/-- `0 < phaseSpaceL1Norm f` if and only if `f ≠ 0`. -/
theorem phaseSpaceL1Norm_pos_iff [Fintype ι] {f : ι → EuclideanSpace ℝ (Fin N_x)} :
    0 < phaseSpaceL1Norm f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (phaseSpaceL1Norm_nonneg f), ne_comm, ne_eq]
  exact not_congr phaseSpaceL1Norm_eq_zero_iff

/-- Subadditivity (triangle inequality) of `phaseSpaceL1Norm`. -/
theorem phaseSpaceL1Norm_triangle [Fintype ι] (f g : ι → EuclideanSpace ℝ (Fin N_x)) :
    phaseSpaceL1Norm (f + g) ≤ phaseSpaceL1Norm f + phaseSpaceL1Norm g := by
  rw [phaseSpaceL1Norm, phaseSpaceL1Norm, phaseSpaceL1Norm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ abs_add_le (f ℓ i) (g ℓ i)

/-- Symmetry of `phaseSpaceL1Norm` on differences. -/
theorem phaseSpaceL1Norm_sub_comm [Fintype ι] (f g : ι → EuclideanSpace ℝ (Fin N_x)) :
    phaseSpaceL1Norm (f - g) = phaseSpaceL1Norm (g - f) := by
  rw [← neg_sub g f, phaseSpaceL1Norm_neg]

/-- Metric triangle inequality for `phaseSpaceL1Norm` on differences. -/
theorem phaseSpaceL1Norm_sub_triangle [Fintype ι] (f g h : ι → EuclideanSpace ℝ (Fin N_x)) :
    phaseSpaceL1Norm (f - h) ≤ phaseSpaceL1Norm (f - g) + phaseSpaceL1Norm (g - h) := by
  rw [(sub_add_sub_cancel f g h).symm]; exact phaseSpaceL1Norm_triangle (f - g) (g - h)

/-- Global phase-space `ℓ¹` relative error `\mathscr{E} = ‖fH - fB‖_{ℓ¹} / ‖fH‖_{ℓ¹}`. -/
def phaseSpaceRelL1Error [Fintype ι] (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) : ℝ :=
  phaseSpaceL1Norm (fH - fB) / phaseSpaceL1Norm fH

theorem phaseSpaceRelL1Error_def [Fintype ι] (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) :
    phaseSpaceRelL1Error fH fB = phaseSpaceL1Norm (fH - fB) / phaseSpaceL1Norm fH := rfl

/-- `phaseSpaceRelL1Error fH fB` is nonnegative. -/
theorem phaseSpaceRelL1Error_nonneg [Fintype ι] (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) :
    0 ≤ phaseSpaceRelL1Error fH fB :=
  div_nonneg (phaseSpaceL1Norm_nonneg _) (phaseSpaceL1Norm_nonneg _)

@[simp, grind =]
theorem phaseSpaceRelL1Error_self [Fintype ι] (f : ι → EuclideanSpace ℝ (Fin N_x)) :
    phaseSpaceRelL1Error f f = 0 := by simp [phaseSpaceRelL1Error]

/-- When `fH ≠ 0`, `phaseSpaceRelL1Error fH fB = 0` if and only if `fH = fB`. -/
theorem phaseSpaceRelL1Error_eq_zero_iff_of_ne_zero [Fintype ι]
    {fH fB : ι → EuclideanSpace ℝ (Fin N_x)} (hfH : fH ≠ 0) :
    phaseSpaceRelL1Error fH fB = 0 ↔ fH = fB := by
  rw [phaseSpaceRelL1Error, div_eq_zero_iff, phaseSpaceL1Norm_eq_zero_iff,
    phaseSpaceL1Norm_eq_zero_iff, sub_eq_zero]; exact or_iff_left hfH

private theorem euclidean_norm_le_sum_abs (u : EuclideanSpace ℝ (Fin N_x)) :
    ‖u‖ ≤ ∑ i : Fin N_x, |u i| := by
  refine (sq_le_sq₀ (norm_nonneg u) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_congr rfl fun i _ ↦ (sq_abs (u i)).symm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

private theorem sum_abs_le_sqrt_mul_euclidean_norm (u : EuclideanSpace ℝ (Fin N_x)) :
    (∑ i : Fin N_x, |u i|) ≤ Real.sqrt N_x * ‖u‖ := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  calc
    (∑ i : Fin N_x, |u i|) ^ 2 = (∑ i : Fin N_x, (1 : ℝ) * |u i|) ^ 2 := by simp
    _ ≤ (∑ _i : Fin N_x, (1 : ℝ) ^ 2) * ∑ i : Fin N_x, |u i| ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ |u i|)
    _ = (N_x : ℝ) * ‖u‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [sq_abs]
    _ = (Real.sqrt N_x * ‖u‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N_x)]

/-- Lower bound comparing `max_ℓ ‖fH ℓ - fB ℓ‖` against `phaseSpaceL1Norm (fH - fB)`. -/
theorem sup_norm_sub_le_phaseSpaceL1Norm [Fintype ι] [Nonempty ι]
    (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) :
    Finset.univ.sup' Finset.univ_nonempty (fun ℓ ↦ ‖fH ℓ - fB ℓ‖) ≤ phaseSpaceL1Norm (fH - fB) :=
  Finset.sup'_le _ _ fun ℓ _ ↦ le_trans (euclidean_norm_le_sum_abs ((fH - fB) ℓ))
    (Finset.single_le_sum (f := fun m ↦ ∑ i : Fin N_x, |(fH - fB) m i|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ℓ))

/-- Upper bound comparing `phaseSpaceL1Norm (fH - fB)` against `max_ℓ ‖fH ℓ - fB ℓ‖` via spatial
Cauchy–Schwarz and summation over the finite velocity grid. -/
theorem phaseSpaceL1Norm_sub_le_card_mul_sqrt_mul_sup_norm [Fintype ι] [Nonempty ι]
    (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) :
    phaseSpaceL1Norm (fH - fB) ≤ (Fintype.card ι : ℝ) * Real.sqrt N_x *
      Finset.univ.sup' Finset.univ_nonempty (fun ℓ ↦ ‖fH ℓ - fB ℓ‖) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun ℓ ↦ ‖fH ℓ - fB ℓ‖)
  calc
    phaseSpaceL1Norm (fH - fB) ≤ ∑ ℓ : ι, Real.sqrt N_x * ‖fH ℓ - fB ℓ‖ :=
      Finset.sum_le_sum fun ℓ _ ↦ sum_abs_le_sqrt_mul_euclidean_norm ((fH - fB) ℓ)
    _ ≤ ∑ _ℓ : ι, Real.sqrt N_x * M := Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun m ↦ ‖fH m - fB m‖) (Finset.mem_univ ℓ)) (Real.sqrt_nonneg _)
    _ = (Fintype.card ι : ℝ) * Real.sqrt N_x * M := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Two-sided norm equivalence on finite phase-space grids between `phaseSpaceL1Norm (fH - fB)`
and `max_ℓ ‖fH ℓ - fB ℓ‖`. -/
theorem phaseSpaceL1Norm_sub_equiv_sup_norm [Fintype ι] [Nonempty ι]
    (fH fB : ι → EuclideanSpace ℝ (Fin N_x)) :
    Finset.univ.sup' Finset.univ_nonempty (fun ℓ ↦ ‖fH ℓ - fB ℓ‖) ≤ phaseSpaceL1Norm (fH - fB) ∧
      phaseSpaceL1Norm (fH - fB) ≤ (Fintype.card ι : ℝ) * Real.sqrt N_x *
        Finset.univ.sup' Finset.univ_nonempty (fun ℓ ↦ ‖fH ℓ - fB ℓ‖) :=
  ⟨sup_norm_sub_le_phaseSpaceL1Norm fH fB,
    phaseSpaceL1Norm_sub_le_card_mul_sqrt_mul_sup_norm fH fB⟩

/-- Dimension-free velocity aggregation bound: if `fH ℓ ≠ 0` and `relError fH fB ℓ ≤ ε` for every
`ℓ : ι`, then `phaseSpaceRelL1Error fH fB ≤ Real.sqrt N_x * ε`. -/
theorem phaseSpaceRelL1Error_le_sqrt_mul_of_relError_le [Fintype ι] [Nonempty ι]
    {fH fB : ι → EuclideanSpace ℝ (Fin N_x)} {ε : ℝ}
    (hfH : ∀ ℓ, fH ℓ ≠ 0) (hrel : ∀ ℓ, relError fH fB ℓ ≤ ε) :
    phaseSpaceRelL1Error fH fB ≤ Real.sqrt N_x * ε := by
  obtain ⟨ℓ₀⟩ := ‹Nonempty ι›
  have hε : 0 ≤ ε := le_trans (relError_nonneg fH fB ℓ₀) (hrel ℓ₀)
  have hl1_pos : 0 < phaseSpaceL1Norm fH :=
    phaseSpaceL1Norm_pos_iff.mpr fun h0 ↦ hfH ℓ₀ (congr_fun h0 ℓ₀)
  rw [phaseSpaceRelL1Error, div_le_iff₀ hl1_pos]
  calc
    phaseSpaceL1Norm (fH - fB) ≤ ∑ ℓ : ι, Real.sqrt N_x * ‖fH ℓ - fB ℓ‖ :=
      Finset.sum_le_sum fun ℓ _ ↦ sum_abs_le_sqrt_mul_euclidean_norm ((fH - fB) ℓ)
    _ ≤ ∑ ℓ : ι, Real.sqrt N_x * (ε * ‖fH ℓ‖) :=
      Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (norm_pos_iff.mpr (hfH ℓ))).mp (hrel ℓ)) (Real.sqrt_nonneg _)
    _ ≤ ∑ ℓ : ι, Real.sqrt N_x * (ε * ∑ i : Fin N_x, |fH ℓ i|) :=
      Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (euclidean_norm_le_sum_abs (fH ℓ)) hε) (Real.sqrt_nonneg _)
    _ = Real.sqrt N_x * ε * phaseSpaceL1Norm fH := by
      simp_rw [phaseSpaceL1Norm, ← mul_assoc, ← Finset.mul_sum]

end PhaseSpaceL1Error

end

end Papers.arxiv_2507_19945
