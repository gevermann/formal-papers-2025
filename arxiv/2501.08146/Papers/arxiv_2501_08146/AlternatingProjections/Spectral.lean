module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral Decomposition and Vanilla Convergence of Alternating Projections

Formalizes the vanilla alternating projections spectral analysis from Section 7 ("Acceleration of
alternating projections") of Yushen Huang and Yifan Sun, *Proximal Flow Inspired Multi-Step
Methods* (`arXiv:2501.08146v1`), on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `projMap`, `altProjOp`, `altProjResidual`: orthogonal projection onto closed subspaces,
  alternating projection operator `Π₁ ∘ Π₂`, and residual `I - Π₁ Π₂`.
* `altProjRestrict`, `altProjEigenBasis`, `altProjEigenvalues`, `altProjEigenVec`,
  `altProjConditionGap`: symmetric restriction to `C₁`, orthonormal eigenbasis diagonalizing
  `(Π₁ Π₂)|_{C₁}`, and conditioning gap `ρ = min {1 - λ : λ < 1}`.
* `vanillaAltProj_residual_bound_of_mem_left`, `vanillaAltProj_residual_bound`: exact
  non-asymptotic and exponential convergence bounds for vanilla alternating projections.
* `counterexample_projMap_eigenvalue_line13`: refutation of the preprint claim that projection
  eigenvalues lie in `{-1, 1}`.

## Source correspondence

Anchored to `altproj_proof.tex` (`arXiv:2501.08146v1`, compiled
lines 1--32).

## Formalization Notes

* Line 13: orthogonal projection eigenvalues lie in `{0, 1}`, not `{-1, 1}`
  (`counterexample_projMap_eigenvalue_line13`).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_08146

/-! ### Orthogonal Projections, Spectral Analysis, and Vanilla Rate -/

section VanillaAltProj

/-- Orthogonal projection onto a closed linear subspace `C ⊆ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def projMap {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := C.starProjection

/-- Definitional unfolding of `projMap`. -/
theorem projMap_def {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    projMap C = C.starProjection := by rfl

/-- Pointwise evaluation of `projMap`. -/
@[simp, grind =] theorem projMap_apply {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : projMap C x = C.starProjection x := by rfl

/-- Alternating projection operator `P = Π₁ ∘ Π₂` onto `C₁` after `C₂`. -/
noncomputable def altProjOp {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  C₁.starProjection.comp C₂.starProjection

/-- Definitional unfolding of `altProjOp`. -/
theorem altProjOp_def {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    altProjOp C₁ C₂ = C₁.starProjection.comp C₂.starProjection := by rfl

/-- Pointwise evaluation of `altProjOp`. -/
@[simp, grind =] theorem altProjOp_apply {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    altProjOp C₁ C₂ x = C₁.starProjection (C₂.starProjection x) := by rfl

/-- Alternating projection residual `r(x) = (I - Π₁ Π₂) x`. -/
noncomputable def altProjResidual {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := x - altProjOp C₁ C₂ x

/-- Definitional unfolding of `altProjResidual`. -/
theorem altProjResidual_def {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : altProjResidual C₁ C₂ x = x - altProjOp C₁ C₂ x := by rfl

/-- Idempotence of `projMap`. -/
lemma projMap_idem {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : projMap C (projMap C x) = projMap C x :=
  C.starProjection_eq_self_iff.2 (C.starProjection_apply_mem x)

/-- Non-expansiveness of `altProjOp C₁ C₂`. -/
lemma norm_altProjOp_apply_le {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ‖altProjOp C₁ C₂ x‖ ≤ ‖x‖ :=
  (C₁.norm_starProjection_apply_le _).trans (C₂.norm_starProjection_apply_le x)

/-- The image of `altProjOp C₁ C₂` lies in `C₁`. -/
lemma altProjOp_mem_left {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : altProjOp C₁ C₂ x ∈ C₁ := C₁.starProjection_apply_mem _

/-- Every vector in `C₁ ⊓ C₂` is fixed by `altProjOp C₁ C₂`. -/
lemma altProjOp_eq_self_of_mem_inf {n : ℕ} {C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C₁ ⊓ C₂) : altProjOp C₁ C₂ x = x := by
  rw [altProjOp_apply, C₂.starProjection_eq_self_iff.2 hx.2, C₁.starProjection_eq_self_iff.2 hx.1]

/-- Real eigenvalues of an orthogonal projection lie in `{0, 1}`, never `-1`. -/
theorem eigenvalues_projMap_zero_or_one {n : ℕ}
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {lam : ℝ}
    (hlam : Module.End.HasEigenvalue (projMap C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) lam) : lam = 0 ∨ lam = 1 := by
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hv_eq : projMap C v = lam • v := Module.End.mem_eigenspace_iff.1 hv.1
  have hidem := projMap_idem C v; rw [hv_eq, map_smul, hv_eq, smul_smul] at hidem
  have hzero : (lam * lam - lam) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.2 hidem
  rcases smul_eq_zero.1 hzero with hmul | hv0
  · rcases mul_eq_zero.1 (by linear_combination hmul : lam * (lam - 1) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  · exact absurd hv0 hv.2

/-- Restriction of `Π₁ ∘ Π₂` to `C₁`, yielding a symmetric positive-semidefinite contraction. -/
noncomputable def altProjRestrict {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    C₁ →ₗ[ℝ] C₁ where
  toFun u := ⟨altProjOp C₁ C₂ u, altProjOp_mem_left C₁ C₂ u⟩
  map_add' u v := by ext; simp [map_add]
  map_smul' c u := by ext; simp [map_smul]

/-- Ambient value of `altProjRestrict`. -/
@[simp] theorem coe_altProjRestrict_apply {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (u : C₁) :
    ((altProjRestrict C₁ C₂ u : C₁) : EuclideanSpace ℝ (Fin n)) = altProjOp C₁ C₂ u := by rfl

/-- Symmetry of `altProjRestrict` on `C₁`: `⟪Π₁ Π₂ u, v⟫ = ⟪u, Π₁ Π₂ v⟫` for `u, v ∈ C₁`. -/
theorem isSymmetric_altProjRestrict {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (altProjRestrict C₁ C₂).IsSymmetric := fun u v ↦ by
  simp only [Submodule.coe_inner, coe_altProjRestrict_apply, altProjOp_apply]
  rw [C₁.inner_starProjection_left_eq_right, C₁.starProjection_eq_self_iff.2 v.2,
    C₂.inner_starProjection_left_eq_right, ← C₁.inner_starProjection_left_eq_right]
  nth_rw 1 [← C₁.starProjection_eq_self_iff.2 u.2]

/-- Quadratic form identity: `⟪altProjRestrict C₁ C₂ u, u⟫ = ‖C₂.starProjection u‖ ^ 2`. -/
theorem inner_altProjRestrict_self_eq {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (u : C₁) :
    ⟪altProjRestrict C₁ C₂ u, u⟫ = ‖C₂.starProjection u‖ ^ 2 := by
  simp only [Submodule.coe_inner, coe_altProjRestrict_apply, altProjOp_apply]
  rw [C₁.inner_starProjection_left_eq_right, C₁.starProjection_eq_self_iff.2 u.2,
    ← real_inner_self_eq_norm_sq, ← C₂.inner_starProjection_left_eq_right,
    C₂.starProjection_eq_self_iff.2 (C₂.starProjection_apply_mem _)]

/-- Orthonormal eigenbasis of `C₁` diagonalizing `altProjRestrict C₁ C₂`. -/
noncomputable def altProjEigenBasis {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    OrthonormalBasis (Fin (Module.finrank ℝ C₁)) ℝ C₁ :=
  (isSymmetric_altProjRestrict C₁ C₂).eigenvectorBasis rfl

/-- Definitional unfolding of `altProjEigenBasis`. -/
theorem altProjEigenBasis_def {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    altProjEigenBasis C₁ C₂ = (isSymmetric_altProjRestrict C₁ C₂).eigenvectorBasis rfl := by rfl

/-- Eigenvalues of `altProjRestrict C₁ C₂` on `C₁`, sorted in nonincreasing order. -/
noncomputable def altProjEigenvalues {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Fin (Module.finrank ℝ C₁) → ℝ :=
  (isSymmetric_altProjRestrict C₁ C₂).eigenvalues rfl

/-- Definitional unfolding of `altProjEigenvalues`. -/
theorem altProjEigenvalues_def {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    altProjEigenvalues C₁ C₂ = (isSymmetric_altProjRestrict C₁ C₂).eigenvalues rfl := by rfl

/-- The `i`-th ambient orthonormal eigenvector in `C₁ ⊆ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def altProjEigenVec {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin (Module.finrank ℝ C₁)) : EuclideanSpace ℝ (Fin n) := altProjEigenBasis C₁ C₂ i

/-- Definitional unfolding of `altProjEigenVec`. -/
theorem altProjEigenVec_def {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin (Module.finrank ℝ C₁)) :
    altProjEigenVec C₁ C₂ i = altProjEigenBasis C₁ C₂ i := by rfl

/-- Every ambient eigenvector `altProjEigenVec C₁ C₂ i` lies in `C₁`. -/
lemma altProjEigenVec_mem_left {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin (Module.finrank ℝ C₁)) : altProjEigenVec C₁ C₂ i ∈ C₁ := (altProjEigenBasis C₁ C₂ i).2

/-- The ambient eigenvectors `altProjEigenVec C₁ C₂` are orthonormal. -/
lemma orthonormal_altProjEigenVec {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Orthonormal ℝ (altProjEigenVec C₁ C₂) := by
  have ho := (altProjEigenBasis C₁ C₂).orthonormal
  exact ⟨fun i ↦ by change ‖(altProjEigenBasis C₁ C₂ i : C₁)‖ = 1; exact ho.1 i,
    fun i j h ↦ by simpa [altProjEigenVec_def, Submodule.coe_inner] using ho.2 h⟩

/-- Action of `altProjOp C₁ C₂` on each ambient eigenvector. -/
theorem altProjOp_apply_eigenVec {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin (Module.finrank ℝ C₁)) :
    altProjOp C₁ C₂ (altProjEigenVec C₁ C₂ i) =
      altProjEigenvalues C₁ C₂ i • altProjEigenVec C₁ C₂ i :=
  congrArg Subtype.val ((isSymmetric_altProjRestrict C₁ C₂).apply_eigenvectorBasis rfl i)

/-- Each eigenvalue equals `‖Π₂ v_i‖²`. -/
theorem altProjEigenvalues_eq_norm_sq {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin (Module.finrank ℝ C₁)) :
    altProjEigenvalues C₁ C₂ i = ‖C₂.starProjection (altProjEigenVec C₁ C₂ i)‖ ^ 2 := by
  have h := (isSymmetric_altProjRestrict C₁ C₂).apply_eigenvectorBasis rfl i
  have hnorm : ‖(isSymmetric_altProjRestrict C₁ C₂).eigenvectorBasis rfl i‖ = 1 :=
    (altProjEigenBasis C₁ C₂).orthonormal.1 i
  have hin : ⟪altProjRestrict C₁ C₂ ((isSymmetric_altProjRestrict C₁ C₂).eigenvectorBasis rfl i),
      (isSymmetric_altProjRestrict C₁ C₂).eigenvectorBasis rfl i⟫ =
      altProjEigenvalues C₁ C₂ i := by
    rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]; rfl
  rw [← hin, inner_altProjRestrict_self_eq]; rfl

/-- Every eigenvalue of `(Π₁ Π₂)|_{C₁}` lies in `[0, 1]`. -/
theorem altProjEigenvalues_mem_Icc {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin (Module.finrank ℝ C₁)) : altProjEigenvalues C₁ C₂ i ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, altProjEigenvalues_eq_norm_sq]; refine ⟨sq_nonneg _, ?_⟩
  have hle := C₂.norm_starProjection_apply_le (altProjEigenVec C₁ C₂ i)
  rw [(orthonormal_altProjEigenVec C₁ C₂).1 i] at hle
  nlinarith [norm_nonneg (C₂.starProjection (altProjEigenVec C₁ C₂ i))]

/-- An eigenvalue equals `1` iff the corresponding eigenvector lies in `C₂`. -/
theorem altProjEigenvalues_eq_one_iff {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin (Module.finrank ℝ C₁)) :
    altProjEigenvalues C₁ C₂ i = 1 ↔ altProjEigenVec C₁ C₂ i ∈ C₂ := by
  rw [altProjEigenvalues_eq_norm_sq, C₂.mem_iff_norm_starProjection,
    (orthonormal_altProjEigenVec C₁ C₂).1 i]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (C₂.starProjection (altProjEigenVec C₁ C₂ i))],
    fun h ↦ by rw [h, one_pow]⟩

/-- Inclusion `C₁ ≤ C₂` holds iff all eigenvalues of `(Π₁ Π₂)|_{C₁}` equal `1`. -/
theorem le_iff_forall_altProjEigenvalues_eq_one {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    C₁ ≤ C₂ ↔ ∀ i, altProjEigenvalues C₁ C₂ i = 1 := by
  refine ⟨fun h i ↦ (altProjEigenvalues_eq_one_iff C₁ C₂ i).2
    (h (altProjEigenVec_mem_left C₁ C₂ i)), fun h x hx ↦ ?_⟩
  have hx_coe : x = ∑ i, (altProjEigenBasis C₁ C₂).repr ⟨x, hx⟩ i • altProjEigenVec C₁ C₂ i := by
    simpa [altProjEigenVec_def] using
      (congrArg Subtype.val ((altProjEigenBasis C₁ C₂).sum_repr ⟨x, hx⟩)).symm
  rw [hx_coe]
  exact C₂.sum_mem fun i _ ↦ C₂.smul_mem _ ((altProjEigenvalues_eq_one_iff C₁ C₂ i).1 (h i))

/-- Problem conditioning gap `ρ = min {1 - λ : λ < 1}` over eigenvalues of `(Π₁ Π₂)|_{C₁}`,
or `1` when `C₁ ≤ C₂` (all eigenvalues on `C₁` equal `1`). -/
noncomputable def altProjConditionGap {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  if h : ∃ i : Fin (Module.finrank ℝ C₁), altProjEigenvalues C₁ C₂ i < 1 then
    ((Finset.univ.filter fun i ↦ altProjEigenvalues C₁ C₂ i < 1).image
      fun i ↦ 1 - altProjEigenvalues C₁ C₂ i).min' (by
        obtain ⟨i, hi⟩ := h
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩)
  else 1

/-- Positivity of `altProjConditionGap C₁ C₂`. -/
theorem altProjConditionGap_pos {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 < altProjConditionGap C₁ C₂ := by
  classical
  dsimp [altProjConditionGap]; split_ifs with h
  · rw [Finset.lt_min'_iff]; intro r hr
    rcases Finset.mem_image.1 hr with ⟨i, hi, rfl⟩; linarith [(Finset.mem_filter.1 hi).2]
  · exact zero_lt_one

/-- Upper bound `altProjConditionGap C₁ C₂ ≤ 1`. -/
theorem altProjConditionGap_le_one {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    altProjConditionGap C₁ C₂ ≤ 1 := by
  classical
  dsimp [altProjConditionGap]; split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have hmem : 1 - altProjEigenvalues C₁ C₂ i ∈ (Finset.univ.filter fun j ↦
        altProjEigenvalues C₁ C₂ j < 1).image fun j ↦ 1 - altProjEigenvalues C₁ C₂ j :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    exact (Finset.min'_le _ _ hmem).trans (by linarith [(altProjEigenvalues_mem_Icc C₁ C₂ i).1])
  · exact le_rfl

/-- Every eigenvalue is either `1` or at most `1 - altProjConditionGap C₁ C₂`. -/
theorem altProjEigenvalues_eq_one_or_le_one_sub_gap {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin (Module.finrank ℝ C₁)) :
    altProjEigenvalues C₁ C₂ i = 1 ∨
      altProjEigenvalues C₁ C₂ i ≤ 1 - altProjConditionGap C₁ C₂ := by
  classical
  rcases eq_or_lt_of_le (altProjEigenvalues_mem_Icc C₁ C₂ i).2 with heq | hlt
  · exact Or.inl heq
  · right; have hex : ∃ j, altProjEigenvalues C₁ C₂ j < 1 := ⟨i, hlt⟩
    have hgap : altProjConditionGap C₁ C₂ ≤ 1 - altProjEigenvalues C₁ C₂ i := by
      dsimp [altProjConditionGap]; split_ifs
      exact Finset.min'_le _ _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩))
    linarith

/-- When `C₁ ≤ C₂`, `altProjConditionGap C₁ C₂ = 1`. -/
theorem altProjConditionGap_eq_one_of_le {n : ℕ}
    {C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : C₁ ≤ C₂) :
    altProjConditionGap C₁ C₂ = 1 := by
  have hall := (le_iff_forall_altProjEigenvalues_eq_one C₁ C₂).1 h
  have hno : ¬ ∃ i, altProjEigenvalues C₁ C₂ i < 1 := fun ⟨i, hi⟩ ↦ by linarith [hall i]
  simp [altProjConditionGap, hno]

/-- Exact value of `altProjConditionGap` from the largest eigenvalue `< 1`. -/
lemma altProjConditionGap_eq_of_set {n : ℕ}
    {C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    (hr : r ∈ Set.range (altProjEigenvalues C₁ C₂)) (hr1 : r < 1)
    (hle : ∀ i, altProjEigenvalues C₁ C₂ i = 1 ∨ altProjEigenvalues C₁ C₂ i ≤ r) :
    altProjConditionGap C₁ C₂ = 1 - r := by
  obtain ⟨i0, hi0⟩ := hr
  have hub : altProjConditionGap C₁ C₂ ≤ 1 - r := by
    rcases altProjEigenvalues_eq_one_or_le_one_sub_gap C₁ C₂ i0 with heq | hsub
    · linarith
    · linarith
  have hlb : 1 - r ≤ altProjConditionGap C₁ C₂ := by
    dsimp [altProjConditionGap]; split_ifs
    · rw [Finset.le_min'_iff]; rintro _ hm; rcases Finset.mem_image.1 hm with ⟨i, hi, rfl⟩
      rcases hle i with heq | hler <;> linarith [(Finset.mem_filter.1 hi).2]
    · rename_i h; exact absurd ⟨i0, by linarith⟩ h
  exact le_antisymm hub hlb

private lemma altProjOp_pow_apply_of_mem_left {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ C₁) (k : ℕ) :
    (altProjOp C₁ C₂ ^ k) x =
      ∑ i, (altProjEigenvalues C₁ C₂ i ^ k *
        (altProjEigenBasis C₁ C₂).repr ⟨x, hx⟩ i) • altProjEigenVec C₁ C₂ i := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, one_mul]
    simpa [altProjEigenVec_def] using
      (congrArg Subtype.val ((altProjEigenBasis C₁ C₂).sum_repr ⟨x, hx⟩)).symm
  | succ k ih =>
    rw [pow_succ']; change altProjOp C₁ C₂ ((altProjOp C₁ C₂ ^ k) x) = _; rw [ih, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, altProjOp_apply_eigenVec, smul_smul, pow_succ']; ring_nf

private lemma altProjResidual_pow_apply_of_mem_left {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ C₁) (k : ℕ) :
    altProjResidual C₁ C₂ ((altProjOp C₁ C₂ ^ k) x) =
      ∑ i, ((1 - altProjEigenvalues C₁ C₂ i) * altProjEigenvalues C₁ C₂ i ^ k *
        (altProjEigenBasis C₁ C₂).repr ⟨x, hx⟩ i) • altProjEigenVec C₁ C₂ i := by
  rw [altProjResidual_def, altProjOp_pow_apply_of_mem_left C₁ C₂ hx k, map_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, altProjOp_apply_eigenVec, smul_smul, ← sub_smul]; congr 1; ring

/-- Parseval squared-norm identity along the orthonormal eigenbasis `altProjEigenVec C₁ C₂`. -/
lemma norm_sq_sum_smul_altProjEigenVec {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin (Module.finrank ℝ C₁) → ℝ) :
    ‖∑ i, a i • altProjEigenVec C₁ C₂ i‖ ^ 2 = ∑ i, a i ^ 2 := by
  let b := altProjEigenBasis C₁ C₂; let u : C₁ := b.repr.symm (WithLp.toLp 2 a)
  have hu_coe : (u : EuclideanSpace ℝ (Fin n)) = ∑ i, a i • altProjEigenVec C₁ C₂ i := by
    simpa [u, b, altProjEigenVec_def] using
      (congrArg Subtype.val (b.sum_repr_symm (WithLp.toLp 2 a))).symm
  have hnorm : ‖(u : EuclideanSpace ℝ (Fin n))‖ = ‖WithLp.toLp 2 a‖ := b.repr.symm.norm_map _
  rw [← hu_coe, hnorm, EuclideanSpace.real_norm_sq_eq]

/-- Global residual bound `‖r(x)‖ ≤ 2 ‖x‖`. -/
theorem norm_altProjResidual_le_two_mul {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ‖altProjResidual C₁ C₂ x‖ ≤ 2 * ‖x‖ := by
  rw [altProjResidual_def]
  linarith [norm_sub_le x (altProjOp C₁ C₂ x), norm_altProjOp_apply_le C₁ C₂ x]

/-- Exact non-asymptotic and exponential residual convergence for vanilla alternating projections
starting from `x₀ ∈ C₁`. -/
theorem vanillaAltProj_residual_bound_of_mem_left {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ C₁) (k : ℕ) :
    let ρ := altProjConditionGap C₁ C₂
    ‖altProjResidual C₁ C₂ ((altProjOp C₁ C₂ ^ k) x₀)‖ ≤ (1 - ρ) ^ k * ‖x₀‖ ∧
      ‖altProjResidual C₁ C₂ ((altProjOp C₁ C₂ ^ k) x₀)‖ ≤ Real.exp (-ρ * k) * ‖x₀‖ := by
  intro ρ; have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.2 (altProjConditionGap_le_one C₁ C₂)
  have hpow : ‖altProjResidual C₁ C₂ ((altProjOp C₁ C₂ ^ k) x₀)‖ ≤ (1 - ρ) ^ k * ‖x₀‖ := by
    rw [altProjResidual_pow_apply_of_mem_left C₁ C₂ hx₀ k]
    have hx_norm : ‖x₀‖ ^ 2 = ∑ i, ((altProjEigenBasis C₁ C₂).repr ⟨x₀, hx₀⟩ i) ^ 2 := by
      rw [show ‖x₀‖ = ‖(⟨x₀, hx₀⟩ : C₁)‖ from rfl,
        ((altProjEigenBasis C₁ C₂).repr.norm_map _).symm, EuclideanSpace.real_norm_sq_eq]
    have hsq : ‖∑ i, ((1 - altProjEigenvalues C₁ C₂ i) * altProjEigenvalues C₁ C₂ i ^ k *
        (altProjEigenBasis C₁ C₂).repr ⟨x₀, hx₀⟩ i) • altProjEigenVec C₁ C₂ i‖ ^ 2 ≤
        ((1 - ρ) ^ k * ‖x₀‖) ^ 2 := by
      rw [norm_sq_sum_smul_altProjEigenVec, mul_pow, hx_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; have hIcc := altProjEigenvalues_mem_Icc C₁ C₂ i
      have hcoeff : ((1 - altProjEigenvalues C₁ C₂ i) * altProjEigenvalues C₁ C₂ i ^ k) ^ 2 ≤
          ((1 - ρ) ^ k) ^ 2 := by
        rcases altProjEigenvalues_eq_one_or_le_one_sub_gap C₁ C₂ i with heq | hle
        · rw [heq, sub_self, zero_mul, zero_pow two_ne_zero]; positivity
        · have := pow_le_pow_left₀ hIcc.1 hle k
          exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hIcc.2) (pow_nonneg hIcc.1 k))
            (by nlinarith [hIcc.1, pow_nonneg hIcc.1 k, pow_nonneg h1ρ_nn k]) 2
      nlinarith [mul_le_mul_of_nonneg_right hcoeff
        (sq_nonneg ((altProjEigenBasis C₁ C₂).repr ⟨x₀, hx₀⟩ i))]
    exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
  refine ⟨hpow, hpow.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  calc (1 - ρ) ^ k ≤ Real.exp (-ρ) ^ k :=
        pow_le_pow_left₀ h1ρ_nn (by linarith [Real.add_one_le_exp (-ρ)]) k
    _ = Real.exp (-ρ * k) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Residual contraction for `x ∈ C₁`. -/
theorem norm_altProjResidual_le_of_mem_left {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ C₁) : ‖altProjResidual C₁ C₂ x‖ ≤ ‖x‖ := by
  simpa using (vanillaAltProj_residual_bound_of_mem_left C₁ C₂ hx 0).1

/-- Vanilla alternating projections convergence for arbitrary starting vector `x₀` and `k ≥ 1`. -/
theorem vanillaAltProj_residual_bound {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    let ρ := altProjConditionGap C₁ C₂
    ‖altProjResidual C₁ C₂ ((altProjOp C₁ C₂ ^ k) x₀)‖ ≤ (1 - ρ) ^ (k - 1) * ‖x₀‖ ∧
      ‖altProjResidual C₁ C₂ ((altProjOp C₁ C₂ ^ k) x₀)‖ ≤
        Real.exp (-ρ * ((k - 1 : ℕ) : ℝ)) * ‖x₀‖ := by
  intro ρ; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨h1, h2⟩ := vanillaAltProj_residual_bound_of_mem_left C₁ C₂ (altProjOp_mem_left C₁ C₂ x₀) m
  have hnorm := norm_altProjOp_apply_le C₁ C₂ x₀
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.2 (altProjConditionGap_le_one C₁ C₂)
  rw [show (altProjOp C₁ C₂ ^ (m + 1)) x₀ = (altProjOp C₁ C₂ ^ m) (altProjOp C₁ C₂ x₀) by
    rw [pow_succ]; rfl]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left hnorm (pow_nonneg h1ρ_nn m)),
    h2.trans (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le)⟩

private lemma eigen_mem_range_of_diag_basis {n ι : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (b : Module.Basis (Fin ι) ℝ C₁)
    (ev : Fin ι → ℝ) (hb : ∀ k, altProjRestrict C₁ C₂ (b k) = ev k • b k)
    {w : C₁} (hw : w ≠ 0) {lam : ℝ} (hlam : altProjRestrict C₁ C₂ w = lam • w) :
    lam ∈ Set.range ev := by
  have hw_repr : w = ∑ k, b.repr w k • b k := (b.sum_repr w).symm
  obtain ⟨j, hj⟩ : ∃ j, b.repr w j ≠ 0 := by
    by_contra h; push Not at h; apply hw; rw [hw_repr]; simp [h]
  have hT : altProjRestrict C₁ C₂ w = ∑ k, (ev k * b.repr w k) • b k := by
    conv_lhs => rw [hw_repr, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hb k, smul_smul, mul_comm]
  have hR : lam • w = ∑ k, (lam * b.repr w k) • b k := by
    conv_lhs => rw [hw_repr, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  have hsum : ∑ k, (ev k * b.repr w k - lam * b.repr w k) • b k = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hT, ← hR, hlam, sub_self]
  have h0 := linearIndependent_iff'.1 b.linearIndependent Finset.univ _ hsum j (Finset.mem_univ j)
  rcases mul_eq_zero.1 (by linear_combination h0 : (ev j - lam) * b.repr w j = 0) with h | h
  · exact ⟨j, by linarith⟩
  · exact absurd h hj

/-- Spectral range identification from an explicit orthonormal eigenbasis of `C₁`. -/
lemma range_altProjEigenvalues_eq_of_orthonormal {n m : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hm : Module.finrank ℝ C₁ = m)
    {u : Fin m → EuclideanSpace ℝ (Fin n)} (hu_mem : ∀ j, u j ∈ C₁) (hu_orth : Orthonormal ℝ u)
    {d : Fin m → ℝ} (hu_eig : ∀ j, altProjOp C₁ C₂ (u j) = d j • u j) :
    Set.range (altProjEigenvalues C₁ C₂) = Set.range d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have : IsEmpty (Fin (Module.finrank ℝ C₁)) := by rw [hm]; infer_instance
    simp [Set.range_eq_empty]
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩; let uSub : Fin m → C₁ := fun j ↦ ⟨u j, hu_mem j⟩
  have huSub_orth : Orthonormal ℝ uSub := ⟨fun j ↦ by simpa [uSub] using hu_orth.1 j,
    fun i j h ↦ by simpa [uSub, Submodule.coe_inner] using hu_orth.2 h⟩
  let b := basisOfLinearIndependentOfCardEqFinrank huSub_orth.linearIndependent (by simp [hm])
  have hb_apply : ∀ k, b k = uSub k := fun k ↦ by simp [b]
  let eb := altProjEigenBasis C₁ C₂; ext r; constructor
  · rintro ⟨i, rfl⟩
    exact eigen_mem_range_of_diag_basis C₁ C₂ b d
      (fun k ↦ by rw [hb_apply]; exact Subtype.ext (hu_eig k))
      (eb.orthonormal.ne_zero i) ((isSymmetric_altProjRestrict C₁ C₂).apply_eigenvectorBasis rfl i)
  · rintro ⟨j, rfl⟩
    exact eigen_mem_range_of_diag_basis C₁ C₂ eb.toBasis (altProjEigenvalues C₁ C₂)
      (fun k ↦ (isSymmetric_altProjRestrict C₁ C₂).apply_eigenvectorBasis rfl k)
      (huSub_orth.ne_zero j) (Subtype.ext (hu_eig j))

section VanillaErrata

/-- Counterexample showing eigenvalues of orthogonal projections lie in `{0, 1}` (not `{-1, 1}`). -/
theorem counterexample_projMap_eigenvalue_line13 :
    Module.End.HasEigenvalue (projMap (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) 0 ∧
      (0 : ℝ) ∉ ({-1, 1} : Set ℝ) ∧ ∀ {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
        ¬ Module.End.HasEigenvalue (projMap C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)) (-1) := by
  refine ⟨?_, by norm_num, fun C h ↦ ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := EuclideanSpace.single 0 (1 : ℝ)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]; simp
    · intro h0; have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h0; norm_num at this
  · rcases eigenvalues_projMap_zero_or_one C h with h0 | h1 <;> norm_num at *

end VanillaErrata

end VanillaAltProj

end Papers.arxiv_2501_08146
