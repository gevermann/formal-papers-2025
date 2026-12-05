module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Nang Thieu and
   Nguyen Dong Yen, "The Hartman-Stampacchia Theorem and the Maximum
   Displacements of Nonvanishing Continuous Vector-Valued Functions",
   arXiv:2502.00746, https://arxiv.org/abs/2502.00746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2502_00746.Defs

import PaperLib.Topology.FixedPoint.InfiniteDimensionalBall
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Bounded Maximum and Generalized Maximum Displacements in Infinite Dimensions

This module constructs nonvanishing continuous vector-valued maps with bounded maximum displacement
on arbitrary infinite-dimensional real normed spaces via radial clamping onto the closed unit ball,
establishes the affirmative solution to Ricceri's Question 6 on real Hilbert spaces with an
arbitrary infinite-dimensional linear subspace `F ⊆ E`, and provides concrete sequence-space
witnesses on `lp (fun _ : ℕ ↦ ℝ) ⊤` and `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

* `NormedSpace.radialClamp_mem_unitClosedBall`, `NormedSpace.radialClampedDisplacement`,
  `NormedSpace.radialClampedDisplacement_def`,
  `NormedSpace.radialClampedDisplacement_of_mem_closedBall`,
  `NormedSpace.radialClampedDisplacement_of_notMem_closedBall`,
  `NormedSpace.continuous_radialClampedDisplacement`,
  `NormedSpace.radialClampedDisplacement_ne_zero`,
  `NormedSpace.norm_sub_radialClampedDisplacement_le_one`, and
  `NormedSpace.globalMaxDisplacement_radialClampedDisplacement_le_one`: radial-clamping extension
  `ψ x = x - f ((max 1 ‖x‖)⁻¹ • x)` of a continuous self-map `f` of the closed unit ball to all of
  `E`, with continuity, nonvanishing for fixed-point-free `f`, and global maximum displacement at
  most `1`.
* `NormedSpace.exists_continuous_nonvanishing_norm_sub_le_one`,
  `NormedSpace.exists_continuous_nonvanishing_globalMaxDisplacement_le_one`, and
  `NormedSpace.lp_top_bounded_displacement_witness`: every infinite-dimensional real normed space
  (without assuming completeness) admits a continuous everywhere-nonvanishing self-map with global
  maximum displacement at most `1`, instantiated concretely on `lp (fun _ : ℕ ↦ ℝ) ⊤`.
* `InnerProductSpace.exists_continuous_forall_exists_inner_ne_zero_le_one`: in any
  infinite-dimensional real inner product space `H`, there exists a continuous map `φ : H → H`
  satisfying `∀ x, ∃ y, ⟪φ x, y⟫ ≠ 0` and `NormedSpace.globalMaxDisplacement φ ≤ 1`, showing that
  finite-dimensionality of the test subspace is essential for infinite maximum displacement.
* `InnerProductSpace.exists_continuous_and_linear_genMaxDisplacement_le_one` and
  `InnerProductSpace.exists_continuous_and_linear_genMaxDisplacement_lt_top`: for any real Hilbert
  space `E` and any infinite-dimensional linear subspace `F ⊆ E`, there exist a continuous map
  `ψ : E → StrongDual ℝ E` and a continuous linear operator `φ : E →L[ℝ] StrongDual ℝ E` satisfying
  `∀ y : E, ∃ x ∈ F, ψ y x ≠ 0`, `∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0`, and
  `NormedSpace.globalGenMaxDisplacement φ ψ ≤ 1` (hence `< ⊤`).
* `InnerProductSpace.not_finiteDimensional_lp_nat_two`, `InnerProductSpace.lpTwoSpanSingle`,
  `InnerProductSpace.lpTwoSpanSingle_def`,
  `InnerProductSpace.not_finiteDimensional_lpTwoSpanSingle`,
  `InnerProductSpace.lpTwoSpanSingle_orthogonal_eq_bot`,
  `InnerProductSpace.lpTwoSpanSingle_sup_orthogonal_ne_top`,
  `InnerProductSpace.not_isClosed_lpTwoSpanSingle`, and
  `InnerProductSpace.lpTwoSpanSingle_question6_witness`: infinite-dimensionality of
  `lp (fun _ : ℕ ↦ ℝ) 2` and its finitely-supported coordinate span `lpTwoSpanSingle`, verification
  that `lpTwoSpanSingleᗮ = ⊥` and `lpTwoSpanSingle ⊔ lpTwoSpanSingleᗮ ≠ ⊤` (so `lpTwoSpanSingle` is
  not closed), and a concrete Question 6 witness on `(lp (fun _ : ℕ ↦ ℝ) 2, lpTwoSpanSingle)`.

## Source correspondence

* `main.tex` (`arXiv:2502.00746`):
  * Section 4.2, Remark on lines 571–572
    (`InnerProductSpace.exists_continuous_forall_exists_inner_ne_zero_le_one`).
  * Section 4.5, `\label{thm_1-6}` and `\eqref{supremum_a2}`–`\eqref{f_tilde}` on lines 728–786
    (`NormedSpace.radialClampedDisplacement`,
    `NormedSpace.radialClampedDisplacement_of_mem_closedBall`,
    `NormedSpace.radialClampedDisplacement_of_notMem_closedBall`,
    `NormedSpace.continuous_radialClampedDisplacement`,
    `NormedSpace.radialClampedDisplacement_ne_zero`,
    `NormedSpace.norm_sub_radialClampedDisplacement_le_one`,
    `NormedSpace.globalMaxDisplacement_radialClampedDisplacement_le_one`,
    `NormedSpace.exists_continuous_nonvanishing_norm_sub_le_one`,
    `NormedSpace.exists_continuous_nonvanishing_globalMaxDisplacement_le_one`,
    `NormedSpace.lp_top_bounded_displacement_witness`).
  * Section 4.5, Question 6 (lines 717–723) and `\label{thm_2-6}` with
    `\eqref{psi_F}`–`\eqref{norms_2}` on lines 791–828
    (`InnerProductSpace.exists_continuous_and_linear_genMaxDisplacement_le_one`,
    `InnerProductSpace.exists_continuous_and_linear_genMaxDisplacement_lt_top`,
    `InnerProductSpace.not_finiteDimensional_lp_nat_two`,
    `InnerProductSpace.lpTwoSpanSingle_question6_witness`).

## Formalization notes

* In `main.tex` (`arXiv:2502.00746`), line 795 of the proof of
  `\label{thm_2-6}` writes `E = F ⊕ F^\perp` and takes the orthogonal projection of the Hilbert
  space `E` onto an arbitrary infinite-dimensional linear subspace `F ⊆ E`. When `F` is not closed,
  `F` need not admit an orthogonal projection and `F ⊔ Fᗮ` can be a proper subspace of `E`, as
  witnessed on `E = lp (fun _ : ℕ ↦ ℝ) 2` by the infinite-dimensional coordinate-span subspace
  `F = InnerProductSpace.lpTwoSpanSingle`, which satisfies `Fᗮ = ⊥`
  (`InnerProductSpace.lpTwoSpanSingle_orthogonal_eq_bot`) and `F ⊔ Fᗮ ≠ ⊤`
  (`InnerProductSpace.lpTwoSpanSingle_sup_orthogonal_ne_top`). Projecting instead onto the closed
  subspace `F.topologicalClosure` and separating nonzero vectors in `F.topologicalClosure` against
  elements of `F` establishes `\label{thm_2-6}` unconditionally for every infinite-dimensional
  linear subspace `F ⊆ E` without adding a closedness hypothesis
  (`InnerProductSpace.exists_continuous_and_linear_genMaxDisplacement_le_one`,
  `InnerProductSpace.exists_continuous_and_linear_genMaxDisplacement_lt_top`, and
  `InnerProductSpace.lpTwoSpanSingle_question6_witness`).
-/

public section

namespace Papers.arxiv_2502_00746

open scoped ENNReal NNReal

namespace NormedSpace

section RadialClamping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every vector `x` in a real normed space `E`, radial clamping `(max 1 ‖x‖)⁻¹ • x` belongs to
the closed unit ball `Metric.closedBall (0 : E) 1`. -/
theorem radialClamp_mem_unitClosedBall (x : E) :
    (max (1 : ℝ) ‖x‖)⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
  have hpos : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)
  rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (inv_mul_le_iff₀ hpos).mpr (by rw [mul_one]; exact le_max_right 1 ‖x‖)

/-- The radially clamped displacement map `ψ : E → E` associated with a continuous self-map `f` of
the closed unit ball `Metric.closedBall (0 : E) 1`, defined by
`ψ x = x - f ((max 1 ‖x‖)⁻¹ • x)`. -/
noncomputable def radialClampedDisplacement
    (f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1)) (x : E) : E :=
  x - (f ⟨(max (1 : ℝ) ‖x‖)⁻¹ • x, radialClamp_mem_unitClosedBall x⟩ : E)

/-- Explicit formula for `NormedSpace.radialClampedDisplacement` in terms of radial clamping onto
`Metric.closedBall (0 : E) 1`. -/
theorem radialClampedDisplacement_def
    (f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1)) (x : E) :
    radialClampedDisplacement f x =
      x - (f ⟨(max (1 : ℝ) ‖x‖)⁻¹ • x, radialClamp_mem_unitClosedBall x⟩ : E) := by
  rfl

/-- Inside the closed unit ball `Metric.closedBall (0 : E) 1`,
`NormedSpace.radialClampedDisplacement f x` evaluates to `x - f x`. -/
theorem radialClampedDisplacement_of_mem_closedBall
    (f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) 1) :
    radialClampedDisplacement f x = x - (f ⟨x, hx⟩ : E) := by
  have hclamp : (⟨(max (1 : ℝ) ‖x‖)⁻¹ • x, radialClamp_mem_unitClosedBall x⟩ :
      Metric.closedBall (0 : E) 1) = ⟨x, hx⟩ := by
    apply Subtype.ext
    change (max (1 : ℝ) ‖x‖)⁻¹ • x = x
    rw [max_eq_left (mem_closedBall_zero_iff.mp hx), inv_one, one_smul]
  rw [radialClampedDisplacement_def, hclamp]

/-- Outside the closed unit ball `Metric.closedBall (0 : E) 1`,
`NormedSpace.radialClampedDisplacement f x` evaluates to `x - f (‖x‖⁻¹ • x)`. -/
theorem radialClampedDisplacement_of_notMem_closedBall
    (f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1))
    {x : E} (hx : x ∉ Metric.closedBall (0 : E) 1) :
    radialClampedDisplacement f x =
      x - (f ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_unitClosedBall x⟩ : E) := by
  have hx_gt : 1 < ‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
  have hclamp : (⟨(max (1 : ℝ) ‖x‖)⁻¹ • x, radialClamp_mem_unitClosedBall x⟩ :
      Metric.closedBall (0 : E) 1) = ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_unitClosedBall x⟩ := by
    apply Subtype.ext
    change (max (1 : ℝ) ‖x‖)⁻¹ • x = ‖x‖⁻¹ • x
    rw [max_eq_right hx_gt.le]
  rw [radialClampedDisplacement_def, hclamp]

/-- The radially clamped displacement map `NormedSpace.radialClampedDisplacement f` is continuous on
all of `E`. -/
@[fun_prop]
theorem continuous_radialClampedDisplacement
    (f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1)) :
    Continuous (radialClampedDisplacement f) := by
  have hclamp_cont : Continuous fun x : E ↦
      (⟨(max (1 : ℝ) ‖x‖)⁻¹ • x, radialClamp_mem_unitClosedBall x⟩ :
        Metric.closedBall (0 : E) 1) :=
    (((continuous_const.max continuous_norm).inv₀ fun x ↦
      (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖x‖)).ne').smul continuous_id).subtype_mk
      radialClamp_mem_unitClosedBall
  exact continuous_id.sub (continuous_subtype_val.comp (f.continuous.comp hclamp_cont))

/-- If `f` has no fixed point on `Metric.closedBall (0 : E) 1`, then
`NormedSpace.radialClampedDisplacement f` is everywhere nonvanishing on `E`. -/
theorem radialClampedDisplacement_ne_zero
    {f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1)}
    (hf : ∀ u, ¬ Function.IsFixedPt f u) (x : E) :
    radialClampedDisplacement f x ≠ 0 := by
  by_cases hx : x ∈ Metric.closedBall (0 : E) 1
  · rw [radialClampedDisplacement_of_mem_closedBall f hx, sub_ne_zero]
    intro heq
    exact hf ⟨x, hx⟩ (Subtype.ext heq.symm)
  · rw [radialClampedDisplacement_of_notMem_closedBall f hx, sub_ne_zero]
    intro heq
    have hx_gt : 1 < ‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
    have hf_le : ‖(f ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_unitClosedBall x⟩ : E)‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (f ⟨‖x‖⁻¹ • x, inv_norm_smul_mem_unitClosedBall x⟩).2
    rw [← heq] at hf_le
    linarith

/-- For every `y : E`, the displacement `‖y - radialClampedDisplacement f y‖` is at most `1`. -/
theorem norm_sub_radialClampedDisplacement_le_one
    (f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1)) (y : E) :
    ‖y - radialClampedDisplacement f y‖ ≤ 1 := by
  rw [radialClampedDisplacement_def, sub_sub_cancel]
  exact mem_closedBall_zero_iff.mp
    (f ⟨(max (1 : ℝ) ‖y‖)⁻¹ • y, radialClamp_mem_unitClosedBall y⟩).2

/-- For any continuous self-map `f` of `Metric.closedBall (0 : E) 1`, the global maximum
displacement of `NormedSpace.radialClampedDisplacement f` is at most `1`. -/
theorem globalMaxDisplacement_radialClampedDisplacement_le_one
    (f : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1)) :
    globalMaxDisplacement (radialClampedDisplacement f) ≤ 1 := by
  rw [globalMaxDisplacement_le_one_iff]
  intro x
  rw [norm_sub_rev]
  exact norm_sub_radialClampedDisplacement_le_one f x

/-- In every infinite-dimensional real normed space `E` (not necessarily complete), there exists a
continuous everywhere-nonvanishing map `ψ : E → E` satisfying `‖y - ψ y‖ ≤ 1` for all `y : E`. -/
theorem exists_continuous_nonvanishing_norm_sub_le_one (hE : ¬ FiniteDimensional ℝ E) :
    ∃ ψ : E → E, Continuous ψ ∧ (∀ x, ψ x ≠ 0) ∧ ∀ y, ‖y - ψ y‖ ≤ 1 := by
  obtain ⟨f, hf⟩ := Metric.exists_continuousMap_unitClosedBall_no_fixedPt_of_infiniteDimensional hE
  exact ⟨radialClampedDisplacement f, continuous_radialClampedDisplacement f,
    radialClampedDisplacement_ne_zero hf, norm_sub_radialClampedDisplacement_le_one f⟩

/-- In every infinite-dimensional real normed space `E` (not necessarily complete), there exists a
continuous everywhere-nonvanishing map `ψ : E → E` with `NormedSpace.globalMaxDisplacement ψ ≤ 1`.
-/
theorem exists_continuous_nonvanishing_globalMaxDisplacement_le_one
    (hE : ¬ FiniteDimensional ℝ E) :
    ∃ ψ : E → E, Continuous ψ ∧ (∀ x, ψ x ≠ 0) ∧ globalMaxDisplacement ψ ≤ 1 := by
  obtain ⟨f, hf⟩ := Metric.exists_continuousMap_unitClosedBall_no_fixedPt_of_infiniteDimensional hE
  exact ⟨radialClampedDisplacement f, continuous_radialClampedDisplacement f,
    radialClampedDisplacement_ne_zero hf, globalMaxDisplacement_radialClampedDisplacement_le_one f⟩

end RadialClamping

/-- Concrete infinite-dimensional Banach-space witness on `lp (fun _ : ℕ ↦ ℝ) ⊤`: there exists a
continuous everywhere-nonvanishing self-map with global maximum displacement at most `1`. -/
theorem lp_top_bounded_displacement_witness :
    ∃ ψ : lp (fun _ : ℕ ↦ ℝ) ⊤ → lp (fun _ : ℕ ↦ ℝ) ⊤,
      Continuous ψ ∧ (∀ x, ψ x ≠ 0) ∧ globalMaxDisplacement ψ ≤ 1 :=
  exists_continuous_nonvanishing_globalMaxDisplacement_le_one
    Metric.not_finiteDimensional_lp_nat_top

end NormedSpace

namespace InnerProductSpace

section PreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In every infinite-dimensional real inner product space `H`, there exists a continuous map
`φ : H → H` that is nonvanishing with respect to `H` (`∀ x, ∃ y, ⟪φ x, y⟫ ≠ 0`) and satisfies
`NormedSpace.globalMaxDisplacement φ ≤ 1`, showing that finite-dimensionality of the test subspace
is essential for infinite maximum displacement. -/
theorem exists_continuous_forall_exists_inner_ne_zero_le_one (hH : ¬ FiniteDimensional ℝ H) :
    ∃ φ : H → H,
      Continuous φ ∧
      (∀ x : H, ∃ y : H, inner ℝ (φ x) y ≠ 0) ∧
      NormedSpace.globalMaxDisplacement φ ≤ 1 := by
  obtain ⟨φ, hcont, hne, hdisp⟩ :=
    NormedSpace.exists_continuous_nonvanishing_globalMaxDisplacement_le_one hH
  refine ⟨φ, hcont, fun x ↦ ⟨φ x, ?_⟩, hdisp⟩
  exact inner_self_ne_zero.mpr (hne x)

end PreHilbert

section HilbertQuestion6

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For any real Hilbert space `E` and any infinite-dimensional linear subspace `F ⊆ E` (which need
not be closed, and whose infinite-dimensionality automatically forces `E` to be
infinite-dimensional), there exist a continuous map `ψ : E → StrongDual ℝ E` and a continuous linear
operator `φ : E →L[ℝ] StrongDual ℝ E` such that:
1. for every `y : E`, there exists `x ∈ F` with `ψ y x ≠ 0`,
2. for every nonzero `x ∈ F`, there exists `y : E` with `φ y x ≠ 0`, and
3. `NormedSpace.globalGenMaxDisplacement φ ψ ≤ 1`. -/
theorem exists_continuous_and_linear_genMaxDisplacement_le_one
    {F : Submodule ℝ E} (hF : ¬ FiniteDimensional ℝ F) :
    ∃ (ψ : E → StrongDual ℝ E) (φ : E →L[ℝ] StrongDual ℝ E),
      Continuous ψ ∧
      (∀ y : E, ∃ x ∈ F, ψ y x ≠ 0) ∧
      (∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0) ∧
      NormedSpace.globalGenMaxDisplacement φ ψ ≤ 1 := by
  let K : Submodule ℝ E := F.topologicalClosure
  have hFK : F ≤ K := F.le_topologicalClosure
  have hK_inf : ¬ FiniteDimensional ℝ K := fun hK_fd ↦
    hF (Module.Finite.of_injective (Submodule.inclusion hFK) (Submodule.inclusion_injective hFK))
  have : CompleteSpace K := F.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨ψK, hψK_cont, hψK_ne, hψK_bound⟩ :=
    NormedSpace.exists_continuous_nonvanishing_norm_sub_le_one hK_inf
  let πK : E → K := fun x ↦ ⟨K.starProjection x, K.starProjection_apply_mem x⟩
  have hπK_cont : Continuous πK := K.starProjection.continuous.subtype_mk K.starProjection_apply_mem
  let ψ₀ : E → E := fun x ↦ (x - K.starProjection x) + (ψK (πK x) : E)
  have hψ₀_cont : Continuous ψ₀ :=
    (continuous_id.sub K.starProjection.continuous).add
      (continuous_subtype_val.comp (hψK_cont.comp hπK_cont))
  let ψ : E → StrongDual ℝ E := fun y ↦ InnerProductSpace.toDual ℝ E (ψ₀ y)
  let φ : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap
  refine ⟨ψ, φ, (InnerProductSpace.toDual ℝ E).continuous.comp hψ₀_cont, ?_, ?_, ?_⟩
  · intro y
    let w : E := (ψK (πK y) : E)
    have hw_ne : w ≠ 0 := Subtype.coe_ne_coe.mpr (hψK_ne (πK y))
    have hw_mem : w ∈ K := (ψK (πK y)).2
    have hex : ∃ x ∈ F, inner ℝ w x ≠ 0 := by
      by_contra! hall
      have hF_ker : F ≤ LinearMap.ker (innerSL ℝ w).toLinearMap := fun x hx ↦ by
        simpa using hall x hx
      have hK_ker : K ≤ LinearMap.ker (innerSL ℝ w).toLinearMap :=
        F.topologicalClosure_minimal hF_ker (innerSL ℝ w).isClosed_ker
      have hww : inner ℝ w w = 0 := by simpa using hK_ker hw_mem
      exact hw_ne (inner_self_eq_zero.mp hww)
    obtain ⟨x, hxF, hwx⟩ := hex
    refine ⟨x, hxF, ?_⟩
    have horth : inner ℝ (y - K.starProjection y) x = 0 :=
      K.starProjection_inner_eq_zero y x (hFK hxF)
    change InnerProductSpace.toDual ℝ E (ψ₀ y) x ≠ 0
    rw [InnerProductSpace.toDual_apply_apply, inner_add_left, horth, zero_add]
    exact hwx
  · intro x _ hx0
    refine ⟨x, ?_⟩
    change InnerProductSpace.toDual ℝ E x x ≠ 0
    rw [InnerProductSpace.toDual_apply_apply]
    exact inner_self_ne_zero.mpr hx0
  · have hφ_eq : (φ : E → StrongDual ℝ E) = fun x ↦ InnerProductSpace.toDual ℝ E x := rfl
    rw [hφ_eq, NormedSpace.globalGenMaxDisplacement_toDual_id ψ₀,
      NormedSpace.globalMaxDisplacement_le_one_iff]
    intro y
    have hsub : ψ₀ y - y = (ψK (πK y) : E) - (πK y : E) := by
      dsimp [ψ₀, πK]
      abel
    rw [hsub, norm_sub_rev]
    exact hψK_bound (πK y)

/-- For any real Hilbert space `E` and any infinite-dimensional linear subspace `F ⊆ E` (whose
infinite-dimensionality automatically forces `E` to be infinite-dimensional), there exist a
continuous map `ψ : E → StrongDual ℝ E` and a continuous linear operator
`φ : E →L[ℝ] StrongDual ℝ E` such that `∀ y : E, ∃ x ∈ F, ψ y x ≠ 0`,
`∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0`, and `NormedSpace.globalGenMaxDisplacement φ ψ < ⊤`. -/
theorem exists_continuous_and_linear_genMaxDisplacement_lt_top
    {F : Submodule ℝ E} (hF : ¬ FiniteDimensional ℝ F) :
    ∃ (ψ : E → StrongDual ℝ E) (φ : E →L[ℝ] StrongDual ℝ E),
      Continuous ψ ∧
      (∀ y : E, ∃ x ∈ F, ψ y x ≠ 0) ∧
      (∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0) ∧
      NormedSpace.globalGenMaxDisplacement φ ψ < ⊤ := by
  obtain ⟨ψ, φ, hcont, ha3, hb3, hle⟩ := exists_continuous_and_linear_genMaxDisplacement_le_one hF
  exact ⟨ψ, φ, hcont, ha3, hb3, hle.trans_lt ENNReal.one_lt_top⟩

end HilbertQuestion6

section LpTwoWitnesses

/-- The real Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  exact Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite

/-- The linear subspace of `lp (fun _ : ℕ ↦ ℝ) 2` spanned by the standard unit coordinate vectors
`lp.single 2 k 1` (`k : ℕ`), consisting of finitely supported sequences in `ℓ²(ℕ, ℝ)`. -/
noncomputable def lpTwoSpanSingle : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Submodule.span ℝ (Set.range fun k : ℕ ↦ lp.single 2 k (1 : ℝ))

/-- Explicit span formula for `InnerProductSpace.lpTwoSpanSingle`. -/
theorem lpTwoSpanSingle_def :
    lpTwoSpanSingle = Submodule.span ℝ (Set.range fun k : ℕ ↦ lp.single 2 k (1 : ℝ)) := by
  rfl

/-- The coordinate-span subspace `InnerProductSpace.lpTwoSpanSingle` in `lp (fun _ : ℕ ↦ ℝ) 2` is
not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lpTwoSpanSingle :
    ¬ FiniteDimensional ℝ lpTwoSpanSingle := by
  intro hfin
  let e : ℕ → lpTwoSpanSingle := fun k ↦
    ⟨lp.single 2 k (1 : ℝ), Submodule.subset_span ⟨k, rfl⟩⟩
  have hcomp : lpTwoSpanSingle.subtype ∘ e = fun k : ℕ ↦ lp.single 2 k (1 : ℝ) := rfl
  have hli : LinearIndependent ℝ e := by
    apply LinearIndependent.of_comp lpTwoSpanSingle.subtype
    rw [hcomp]
    exact lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)
  exact Infinite.not_finite hli.finite

/-- The orthogonal complement of `InnerProductSpace.lpTwoSpanSingle` in `lp (fun _ : ℕ ↦ ℝ) 2` is
`⊥`. -/
theorem lpTwoSpanSingle_orthogonal_eq_bot :
    lpTwoSpanSingleᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  ext k
  have hk_mem : lp.single 2 k (1 : ℝ) ∈ lpTwoSpanSingle :=
    Submodule.subset_span ⟨k, rfl⟩
  have hinner : inner ℝ (lp.single 2 k (1 : ℝ)) v = 0 :=
    (Submodule.mem_orthogonal lpTwoSpanSingle v).mp hv _ hk_mem
  rw [lp.inner_single_left] at hinner
  simpa using hinner

/-- In `lp (fun _ : ℕ ↦ ℝ) 2`, the algebraic sum `lpTwoSpanSingle ⊔ lpTwoSpanSingleᗮ` is strictly
smaller than `⊤`, demonstrating that an arbitrary infinite-dimensional subspace `F` of a Hilbert
space `E` need not satisfy `E = F ⊕ Fᗮ`. -/
theorem lpTwoSpanSingle_sup_orthogonal_ne_top :
    lpTwoSpanSingle ⊔ lpTwoSpanSingleᗮ ≠ ⊤ := by
  rw [lpTwoSpanSingle_orthogonal_eq_bot, sup_bot_eq]
  intro htop
  let finSuppSubmodule : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    { carrier := {z | (Function.support (z : ℕ → ℝ)).Finite}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, lp.coeFn_zero]
        exact Set.finite_empty.subset (by simp)
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, lp.coeFn_add]
        exact (ha.union hb).subset (Function.support_add _ _)
      smul_mem' := fun c {a} ha ↦ by
        rw [Set.mem_ofPred_eq, lp.coeFn_smul]
        exact ha.subset fun k hk ↦ mt (fun hak ↦ by simp [hak]) hk }
  have hspan_le : lpTwoSpanSingle ≤ finSuppSubmodule := by
    rw [lpTwoSpanSingle_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change (Function.support (lp.single 2 k (1 : ℝ) : ℕ → ℝ)).Finite
    rw [lp.coeFn_single]
    exact (Set.finite_singleton k).subset Pi.support_single_subset
  have hgeom_mem : Memℓp (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
    refine Memℓp.of_norm_le_geometric (C := 1) (r := 1 / 2) (by norm_num) (by norm_num)
      (fun k ↦ ?_) (by norm_num)
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ (1 / 2 : ℝ) ^ k, hgeom_mem⟩
  have hv_fin : (Function.support (v : ℕ → ℝ)).Finite :=
    hspan_le (htop.symm ▸ Submodule.mem_top)
  have hsupp_univ : Function.support (v : ℕ → ℝ) = Set.univ := by
    ext k
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    change (1 / 2 : ℝ) ^ k ≠ 0
    positivity
  rw [hsupp_univ] at hv_fin
  exact Set.infinite_univ hv_fin

/-- The infinite-dimensional subspace `InnerProductSpace.lpTwoSpanSingle` is not closed in
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem not_isClosed_lpTwoSpanSingle :
    ¬ IsClosed (lpTwoSpanSingle : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hclosed
  have : CompleteSpace lpTwoSpanSingle := hclosed.completeSpace_coe
  exact lpTwoSpanSingle_sup_orthogonal_ne_top Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Concrete Hilbert-space witness on `E = lp (fun _ : ℕ ↦ ℝ) 2` and the non-closed
infinite-dimensional coordinate-span subspace `F = InnerProductSpace.lpTwoSpanSingle` exhibiting a
continuous `ψ` and continuous linear `φ` separating `F` with
`NormedSpace.globalGenMaxDisplacement φ ψ ≤ 1`. -/
theorem lpTwoSpanSingle_question6_witness :
    ∃ (ψ : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (φ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      Continuous ψ ∧
      (∀ y : lp (fun _ : ℕ ↦ ℝ) 2, ∃ x ∈ lpTwoSpanSingle, ψ y x ≠ 0) ∧
      (∀ x ∈ lpTwoSpanSingle, x ≠ 0 → ∃ y : lp (fun _ : ℕ ↦ ℝ) 2, φ y x ≠ 0) ∧
      NormedSpace.globalGenMaxDisplacement φ ψ ≤ 1 :=
  exists_continuous_and_linear_genMaxDisplacement_le_one not_finiteDimensional_lpTwoSpanSingle

end LpTwoWitnesses

end InnerProductSpace

end Papers.arxiv_2502_00746
