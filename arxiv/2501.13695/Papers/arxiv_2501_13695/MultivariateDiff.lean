module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2501_13695.ConesAndAmann
public import Papers.arxiv_2501_13695.OneVarCharacterizations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Multivariate Differential Characterizations and Examples (Sections 1 and 2)

Formalization of Section 2 and the multivariate examples of Sections 1 and 2 of Constantin P.
Niculescu, *Old and New on Strongly Subadditive/Superadditive Functions* (`arXiv:2501.13695`),
under standard Lean axioms:

- **Theorem 3**: vector-valued first-order differential
  characterizations `isStronglySuperadditiveOnCone_iff_fderiv_mono` and
  `isStronglySubadditiveOnCone_iff_fderiv_anti` between ordered Banach spaces with closed target
  cone, their scalar specializations `isStronglySubadditiveOn_iff_fderiv_anti` and
  `isStronglySuperadditiveOn_iff_fderiv_mono`, and the finite-dimensional `intrinsicInterior`
  variants `isStronglySubadditiveOn_iff_fderivWithin_intrinsicInterior_anti` and
  `isStronglySuperadditiveOn_iff_fderivWithin_intrinsicInterior_mono`.
- **Corollary 1**: strong superadditivity of `f ↦ ‖f‖ ^ p.toReal` (equivalently
  `f ↦ ∫ t, |f t| ^ p.toReal`) on the nonnegative cone of `MeasureTheory.Lp ℝ p volume` for
  `1 < p.toReal` and `p ≠ ⊤`.
- **Theorem 4**: second-order partial-derivative
  characterizations `isStronglySubadditiveOn_piNonnegCone_iff_iteratedFDeriv_nonpos` and
  `isStronglySuperadditiveOn_piNonnegCone_iff_iteratedFDeriv_nonneg` on `ℝ₊ⁿ`, the global `ℝⁿ`
  characterizations `isStronglySubadditiveOn_univ_iff_of_contDiff` and
  `isStronglySuperadditiveOn_univ_iff_of_contDiff`, and the counterexample
  `not_isStronglySubadditiveOn_univ_neg_sq`.
- **Multivariate examples and counterexamples**: concavity without strong subadditivity, explicit
  differential formula, and non-monotonicity of the differential for `x ↦ √(x₀ x₁)`; positive
  linear functional compositions on arbitrary ordered vector spaces; strong subadditivity of
  Shannon entropy `x ↦ -∑ i, x i * log (x i)`; strong superadditivity of `‖x‖²`, inner products,
  and nonnegative-coefficient polynomials with zero constant term; monotone convex/concave
  compositions; and off-diagonal Hessian nonpositivity versus diagonal obstruction for pairwise
  differences and Jensen gaps.
-/

@[expose] public section

namespace Papers.arxiv_2501_13695

open Filter Set Topology
open scoped ENNReal MeasureTheory

/-! ### 1. First-Order Differential Characterizations on Cones (Theorem 3) -/

section FirstOrderCone

private lemma add_mem_interior_convexCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {CE : ConvexCone ℝ E} {u a : E} (hu : u ∈ CE) (ha : a ∈ interior (CE : Set E)) :
    u + a ∈ interior (CE : Set E) := by
  refine mem_interior.mpr ⟨(fun x : E ↦ -u + x) ⁻¹' interior (CE : Set E), ?_,
    isOpen_interior.preimage (continuous_const.add continuous_id), by simpa using ha⟩
  intro x hx
  simpa using CE.add_mem hu (interior_subset hx)

private lemma fderiv_diffOpVec_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CE : ConvexCone ℝ E} {Φ : E → F}
    (hΦ_diff : DifferentiableOn ℝ Φ (interior (CE : Set E)))
    {u a : E} (hu : u ∈ CE) (ha : a ∈ interior (CE : Set E)) :
    DifferentiableAt ℝ (diffOpVec u Φ) a ∧
      fderiv ℝ (diffOpVec u Φ) a = fderiv ℝ Φ (u + a) - fderiv ℝ Φ a := by
  have hd1 : DifferentiableAt ℝ Φ (u + a) :=
    hΦ_diff.differentiableAt (isOpen_interior.mem_nhds (add_mem_interior_convexCone hu ha))
  have hd2 : DifferentiableAt ℝ Φ a := hΦ_diff.differentiableAt (isOpen_interior.mem_nhds ha)
  have hsub : HasFDerivAt (diffOpVec u Φ) (fderiv ℝ Φ (u + a) - fderiv ℝ Φ a) a :=
    (hd1.hasFDerivAt.comp a ((hasFDerivAt_id a).const_add u)).sub hd2.hasFDerivAt
  exact ⟨hsub.differentiableAt, hsub.fderiv⟩

/-- **Theorem 3 (vector-valued strong superadditivity via differential monotonicity)**: for
normed spaces `E, F` with convex cones `CE ⊆ E` (`0 ∈ CE`,
nonempty interior) and closed `CF ⊆ F`, a map `Φ : E → F` continuous on `CE` and differentiable on
`interior CE` is cone-strongly superadditive if and only if `-Φ 0 ∈ CF` and its Fréchet derivative
`fderiv ℝ Φ` is monotone on `interior CE` with respect to the cone orders. -/
theorem isStronglySuperadditiveOnCone_iff_fderiv_mono {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CE : ConvexCone ℝ E} {CF : ConvexCone ℝ F}
    (h0 : (0 : E) ∈ CE)
    (hCE_int : (interior (CE : Set E)).Nonempty)
    (hCF_closed : IsClosed (CF : Set F))
    {Φ : E → F} (hΦ_cont : ContinuousOn Φ (CE : Set E))
    (hΦ_diff : DifferentiableOn ℝ Φ (interior (CE : Set E))) :
    IsStronglySuperadditiveOnCone CE CF Φ ↔
      -Φ 0 ∈ CF ∧
        ∀ ⦃x y : E⦄, x ∈ interior (CE : Set E) → y ∈ interior (CE : Set E) →
          y - x ∈ CE → ∀ w ∈ CE, fderiv ℝ Φ y w - fderiv ℝ Φ x w ∈ CF := by
  rw [isStronglySuperadditiveOnCone_iff_zero_neg_mem h0]
  refine and_congr_right' ?_
  have hstep : ∀ u ∈ CE,
      (∀ ⦃v₁ v₂ : E⦄, v₁ ∈ CE → v₂ ∈ CE → v₂ - v₁ ∈ CE →
        diffOpVec u Φ v₂ - diffOpVec u Φ v₁ ∈ CF) ↔
      ∀ a ∈ interior (CE : Set E), ∀ w ∈ CE, fderiv ℝ Φ (u + a) w - fderiv ℝ Φ a w ∈ CF := by
    intro u hu
    have hcont_u : ContinuousOn (diffOpVec u Φ) (CE : Set E) :=
      (hΦ_cont.comp (continuous_const.add continuous_id).continuousOn
        (fun v hv ↦ CE.add_mem hu hv)).sub hΦ_cont
    have ham := amann_monotoneOn_iff_fderiv_nonneg (CE := CE) (CF := CF)
      hCF_closed CE.convex hCE_int hcont_u
      (fun a ha ↦ (fderiv_diffOpVec_apply hΦ_diff hu ha).1.differentiableWithinAt)
    refine ham.trans ⟨fun h a ha w hw ↦ ?_, fun h a ha w hw ↦ ?_⟩
    · have h1 := h a ha w hw
      rwa [(fderiv_diffOpVec_apply hΦ_diff hu ha).2, sub_apply] at h1
    · rw [(fderiv_diffOpVec_apply hΦ_diff hu ha).2, sub_apply]
      exact h a ha w hw
  refine ⟨fun h x y hx hy hxy w hw ↦ ?_, fun h x y z hx hy hz ↦ ?_⟩
  · have hmono : ∀ ⦃v₁ v₂ : E⦄, v₁ ∈ CE → v₂ ∈ CE → v₂ - v₁ ∈ CE →
        diffOpVec (y - x) Φ v₂ - diffOpVec (y - x) Φ v₁ ∈ CF := by
      intro v₁ v₂ hv₁ hv₂ hv
      have hEq : diffOpVec (y - x) Φ v₂ - diffOpVec (y - x) Φ v₁ =
          (Φ ((y - x) + (v₂ - v₁) + v₁) + Φ v₁) -
            (Φ ((y - x) + v₁) + Φ ((v₂ - v₁) + v₁)) := by
        rw [diffOpVec_def, diffOpVec_def, add_assoc, sub_add_cancel]; abel
      rw [hEq]
      exact h hxy hv hv₁
    have h2 := (hstep (y - x) hxy).mp hmono x hx w hw
    rwa [sub_add_cancel] at h2
  · have hderiv_u : ∀ a ∈ interior (CE : Set E), ∀ w ∈ CE,
        fderiv ℝ Φ (x + a) w - fderiv ℝ Φ a w ∈ CF := fun a ha w hw ↦
      h ha (add_mem_interior_convexCone hx ha) (by simpa using hx) w hw
    have h1 := (hstep x hx).mpr hderiv_u hz (CE.add_mem hy hz) (by simpa using hy)
    have hEq : diffOpVec x Φ (y + z) - diffOpVec x Φ z =
        (Φ (x + y + z) + Φ z) - (Φ (x + z) + Φ (y + z)) := by
      rw [diffOpVec_def, diffOpVec_def, ← add_assoc]; abel
    rwa [hEq] at h1

/-- **Theorem 3 (vector-valued strong subadditivity via differential antitonicity)**: for normed
spaces `E, F` with convex cones `CE ⊆ E` (`0 ∈ CE`,
nonempty interior) and closed `CF ⊆ F`, a map `Φ : E → F` continuous on `CE` and differentiable on
`interior CE` is cone-strongly subadditive if and only if `Φ 0 ∈ CF` and its Fréchet derivative
`fderiv ℝ Φ` is antitone on `interior CE` with respect to the cone orders. -/
theorem isStronglySubadditiveOnCone_iff_fderiv_anti {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CE : ConvexCone ℝ E} {CF : ConvexCone ℝ F}
    (h0 : (0 : E) ∈ CE)
    (hCE_int : (interior (CE : Set E)).Nonempty)
    (hCF_closed : IsClosed (CF : Set F))
    {Φ : E → F} (hΦ_cont : ContinuousOn Φ (CE : Set E))
    (hΦ_diff : DifferentiableOn ℝ Φ (interior (CE : Set E))) :
    IsStronglySubadditiveOnCone CE CF Φ ↔
      Φ 0 ∈ CF ∧
        ∀ ⦃x y : E⦄, x ∈ interior (CE : Set E) → y ∈ interior (CE : Set E) →
          y - x ∈ CE → ∀ w ∈ CE, fderiv ℝ Φ x w - fderiv ℝ Φ y w ∈ CF := by
  have hneg_fd : ∀ a ∈ interior (CE : Set E), fderiv ℝ (-Φ) a = -fderiv ℝ Φ a := fun a ha ↦
    ((hΦ_diff.differentiableAt (isOpen_interior.mem_nhds ha)).hasFDerivAt.neg).fderiv
  rw [← neg_neg Φ, ← isStronglySuperadditiveOnCone_iff_neg,
    isStronglySuperadditiveOnCone_iff_fderiv_mono h0 hCE_int hCF_closed hΦ_cont.neg hΦ_diff.neg]
  simp only [Pi.neg_apply, neg_neg]
  refine and_congr_right' ⟨fun h x y hx hy hxy w hw ↦ ?_, fun h x y hx hy hxy w hw ↦ ?_⟩
  · have h1 := h hx hy hxy w hw
    rw [hneg_fd x hx, hneg_fd y hy, neg_apply, neg_apply, sub_neg_eq_add, neg_add_eq_sub] at h1
    exact h1
  · rw [hneg_fd x hx, hneg_fd y hy, neg_apply, neg_apply, sub_neg_eq_add, neg_add_eq_sub]
    exact h hx hy hxy w hw

/-- **Theorem 3 (strong superadditivity via differential monotonicity)**:
on a convex cone `CE` with `0 ∈ CE` and nonempty interior, a function `Φ : E → ℝ` continuous on
`CE` and differentiable on `interior CE` is strongly superadditive on `CE` if and only if
`Φ 0 ≤ 0` and its differential `fderiv ℝ Φ` is monotone along `CE` on `interior CE`. -/
theorem isStronglySuperadditiveOn_iff_fderiv_mono {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    (hCE_int : (interior (CE : Set E)).Nonempty)
    {Φ : E → ℝ} (hΦ_cont : ContinuousOn Φ (CE : Set E))
    (hΦ_diff : DifferentiableOn ℝ Φ (interior (CE : Set E))) :
    IsStronglySuperadditiveOn CE Φ ↔
      Φ 0 ≤ 0 ∧
        ∀ ⦃x y : E⦄, x ∈ interior (CE : Set E) → y ∈ interior (CE : Set E) →
          y - x ∈ CE → ∀ w ∈ CE, fderiv ℝ Φ x w ≤ fderiv ℝ Φ y w := by
  rw [← isStronglySuperadditiveOnCone_nonnegConeReal_iff,
    isStronglySuperadditiveOnCone_iff_fderiv_mono h0 hCE_int isClosed_Ici hΦ_cont hΦ_diff]
  simp only [mem_nonnegConeReal, neg_nonneg, sub_nonneg]

/-- **Theorem 3 (strong subadditivity via differential antitonicity)**:
on a convex cone `CE` with `0 ∈ CE` and nonempty interior, a function `Φ : E → ℝ` continuous on
`CE` and differentiable on `interior CE` is strongly subadditive on `CE` if and only if
`0 ≤ Φ 0` and its differential `fderiv ℝ Φ` is antitone along `CE` on `interior CE`. -/
theorem isStronglySubadditiveOn_iff_fderiv_anti {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    (hCE_int : (interior (CE : Set E)).Nonempty)
    {Φ : E → ℝ} (hΦ_cont : ContinuousOn Φ (CE : Set E))
    (hΦ_diff : DifferentiableOn ℝ Φ (interior (CE : Set E))) :
    IsStronglySubadditiveOn CE Φ ↔
      0 ≤ Φ 0 ∧
        ∀ ⦃x y : E⦄, x ∈ interior (CE : Set E) → y ∈ interior (CE : Set E) →
          y - x ∈ CE → ∀ w ∈ CE, fderiv ℝ Φ y w ≤ fderiv ℝ Φ x w := by
  rw [← isStronglySubadditiveOnCone_nonnegConeReal_iff,
    isStronglySubadditiveOnCone_iff_fderiv_anti h0 hCE_int isClosed_Ici hΦ_cont hΦ_diff]
  simp only [mem_nonnegConeReal, sub_nonneg]

/-- A nonempty closed convex cone contains the origin. -/
theorem zero_mem_convexCone_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {CE : ConvexCone ℝ E} (hclosed : IsClosed (CE : Set E)) (hne : (CE : Set E).Nonempty) :
    (0 : E) ∈ CE := by
  obtain ⟨x, hx⟩ := hne
  have ht0 : Tendsto (fun t : ℝ ↦ t • x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t • x) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • x)) :=
      (tendsto_id.smul_const x).mono_left nhdsWithin_le_nhds
    rwa [zero_smul] at h1
  exact hclosed.mem_of_tendsto ht0
    (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ CE.smul_mem (mem_Ioi.mp ht) hx)

private lemma add_mem_intrinsicInterior_convexCone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {CE : ConvexCone ℝ E} {u a : E} (hu : u ∈ CE) (ha : a ∈ intrinsicInterior ℝ (CE : Set E)) :
    u + a ∈ intrinsicInterior ℝ (CE : Set E) := by
  let φ : E ≃ᵃ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E (2 : ℝ) two_ne_zero).toAffineEquiv
  have himg : φ '' (CE : Set E) = (CE : Set E) := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨(1 / 2 : ℝ) • y, CE.smul_mem one_half_pos hy, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩; exact CE.smul_mem zero_lt_two hx
    · change (2 : ℝ) • ((1 / 2 : ℝ) • y) = y
      rw [smul_smul]; norm_num
  have h2a : (2 : ℝ) • a ∈ intrinsicInterior ℝ (CE : Set E) := by
    have hmem : φ a ∈ φ '' intrinsicInterior ℝ (CE : Set E) := ⟨a, ha, rfl⟩
    rwa [← φ.intrinsicInterior_image (CE : Set E), himg] at hmem
  have h2u : (2 : ℝ) • u ∈ intrinsicClosure ℝ (CE : Set E) :=
    subset_intrinsicClosure (CE.smul_mem zero_lt_two hu)
  rcases eq_or_ne ((2 : ℝ) • a) ((2 : ℝ) • u) with heq | hne
  · have hua : u + a = (2 : ℝ) • a := by
      have h1 : (2 : ℝ) • (u + a) = (2 : ℝ) • ((2 : ℝ) • a) := by
        rw [smul_add, ← heq]; module
      exact smul_right_injective E two_ne_zero h1
    rwa [hua]
  · exact CE.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      h2a h2u ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩

private lemma eventually_add_smul_mem_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    {a w : E} (ha : a ∈ intrinsicInterior ℝ (CE : Set E)) (hw : w ∈ CE) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), a + t • w ∈ intrinsicInterior ℝ (CE : Set E) := by
  rcases mem_intrinsicInterior.mp ha with ⟨a₀, ha₀, rfl⟩
  have hw_dir : w ∈ (affineSpan ℝ (CE : Set E)).direction := by
    rw [direction_affineSpan]; simpa using vsub_mem_vectorSpan ℝ hw h0
  let γ : ℝ → affineSpan ℝ (CE : Set E) := fun t ↦
    ⟨(a₀ : E) + t • w, by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hw_dir) a₀.2⟩
  have hγ_cont : Continuous γ :=
    IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_const.add (continuous_id.smul continuous_const))
  have hnhds : γ ⁻¹' interior ((↑) ⁻¹' (CE : Set E)) ∈ 𝓝 (0 : ℝ) :=
    hγ_cont.continuousAt.preimage_mem_nhds
      (by convert isOpen_interior.mem_nhds ha₀; ext; simp [γ])
  filter_upwards [hnhds] with t ht
  exact ⟨γ t, ht, rfl⟩

private lemma hasDerivAt_line_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE) {Φ : E → ℝ}
    (hΦ_diff : DifferentiableOn ℝ Φ (intrinsicInterior ℝ (CE : Set E)))
    {a w : E} (ha : a ∈ intrinsicInterior ℝ (CE : Set E)) (hw : w ∈ CE) :
    HasDerivAt (fun t : ℝ ↦ Φ (a + t • w))
      (fderivWithin ℝ Φ (intrinsicInterior ℝ (CE : Set E)) a w) 0 :=
  (hΦ_diff a ha).hasFDerivWithinAt.comp_hasDerivAt_of_eq 0
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a)
    (eventually_add_smul_mem_intrinsicInterior h0 ha hw) (by simp)

private lemma hasDerivAt_diffOp_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE) {Φ : E → ℝ}
    (hΦ_diff : DifferentiableOn ℝ Φ (intrinsicInterior ℝ (CE : Set E)))
    {u a w : E} (hu : u ∈ CE) (ha : a ∈ intrinsicInterior ℝ (CE : Set E)) (hw : w ∈ CE) :
    HasDerivAt (fun t : ℝ ↦ diffOp u Φ (a + t • w))
      (fderivWithin ℝ Φ (intrinsicInterior ℝ (CE : Set E)) (u + a) w -
        fderivWithin ℝ Φ (intrinsicInterior ℝ (CE : Set E)) a w) 0 := by
  let I := intrinsicInterior ℝ (CE : Set E)
  have hua : u + a ∈ I := add_mem_intrinsicInterior_convexCone hu ha
  have hline1 : HasDerivAt (fun t : ℝ ↦ u + (a + t • w)) w 0 := by
    have h1 : (fun t : ℝ ↦ u + (a + t • w)) = fun t : ℝ ↦ (u + a) + t • w := by
      ext t; rw [add_assoc]
    rw [h1]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (u + a)
  have hmem1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), u + (a + t • w) ∈ I := by
    filter_upwards [eventually_add_smul_mem_intrinsicInterior h0 ha hw] with t ht
    exact add_mem_intrinsicInterior_convexCone hu ht
  exact ((hΦ_diff (u + a) hua).hasFDerivWithinAt.comp_hasDerivAt_of_eq 0 hline1 hmem1 (by simp)).sub
    (hasDerivAt_line_intrinsicInterior h0 hΦ_diff ha hw)

/-- **Finite-dimensional `intrinsicInterior` version of Theorem 3 (strong superadditivity)**:
when `E` is finite-dimensional and `CE` is a convex cone with `0 ∈ CE` (for example, a nonempty
closed cone with empty ambient interior such as `Sym⁺(N, ℝ)` inside `Matrix (Fin N) (Fin N) ℝ`),
`Φ : E → ℝ` continuous on `CE` and differentiable on `intrinsicInterior ℝ CE` is strongly
superadditive on `CE` if and only if `Φ 0 ≤ 0` and `fderivWithin ℝ Φ (intrinsicInterior ℝ CE)` is
monotone along `CE`. -/
theorem isStronglySuperadditiveOn_iff_fderivWithin_intrinsicInterior_mono {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    {Φ : E → ℝ} (hΦ_cont : ContinuousOn Φ (CE : Set E))
    (hΦ_diff : DifferentiableOn ℝ Φ (intrinsicInterior ℝ (CE : Set E))) :
    IsStronglySuperadditiveOn CE Φ ↔
      Φ 0 ≤ 0 ∧
        ∀ ⦃x y : E⦄, x ∈ intrinsicInterior ℝ (CE : Set E) →
          y ∈ intrinsicInterior ℝ (CE : Set E) → y - x ∈ CE →
          ∀ w ∈ CE,
            fderivWithin ℝ Φ (intrinsicInterior ℝ (CE : Set E)) x w ≤
              fderivWithin ℝ Φ (intrinsicInterior ℝ (CE : Set E)) y w := by
  let I := intrinsicInterior ℝ (CE : Set E)
  rw [isStronglySuperadditiveOn_iff_zero_nonpos h0]
  refine and_congr_right' ⟨fun h x y hx hy hxy w hw ↦ ?_, fun h x y z hx hy hz ↦ ?_⟩
  · have hder := hasDerivAt_diffOp_intrinsicInterior h0 hΦ_diff hxy hx hw
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (diffOp (y - x) Φ (x + t • w) - diffOp (y - x) Φ x))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderivWithin ℝ Φ I ((y - x) + x) w - fderivWithin ℝ Φ I x w)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
        (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt (mem_Ioi.mp ht)))
      rwa [show slope (fun t : ℝ ↦ diffOp (y - x) Φ (x + t • w)) 0 =
        fun t : ℝ ↦ t⁻¹ * (diffOp (y - x) Φ (x + t • w) - diffOp (y - x) Φ x) from
        funext fun t ↦ by dsimp [slope]; simp] at h1
    have hnonneg : 0 ≤ fderivWithin ℝ Φ I ((y - x) + x) w - fderivWithin ℝ Φ I x w := by
      refine isClosed_Ici.mem_of_tendsto hsl ?_
      filter_upwards [self_mem_nhdsWithin,
        (eventually_add_smul_mem_intrinsicInterior h0 hx hw).filter_mono nhdsWithin_le_nhds]
        with t (ht : 0 < t) hmem
      have hxt' : x + t • w = t • w + x := add_comm _ _
      rw [mem_Ici, diffOp_def, diffOp_def, hxt', ← add_assoc]
      have h2 := h hxy (CE.smul_mem ht hw) (intrinsicInterior_subset hx)
      exact mul_nonneg (inv_nonneg.mpr ht.le) (by linarith)
    rw [sub_add_cancel] at hnonneg; linarith
  · have hcont_x : ContinuousOn (diffOp x Φ) (CE : Set E) :=
      (hΦ_cont.comp (continuous_const.add continuous_id).continuousOn
        (fun v hv ↦ CE.add_mem hx hv)).sub hΦ_cont
    have ham := amann_monotoneOn_of_intrinsicInterior (CE := CE) (CF := nonnegConeReal)
      isClosed_Ici CE.convex hcont_x (fun a ha w hw _ ↦
        ⟨fderivWithin ℝ Φ I (x + a) w - fderivWithin ℝ Φ I a w,
          sub_nonneg.mpr (h ha (add_mem_intrinsicInterior_convexCone hx ha)
            (by simpa using hx) w hw),
          hasDerivAt_diffOp_intrinsicInterior h0 hΦ_diff hx ha hw⟩)
    have h1 := ham hz (CE.add_mem hy hz) (by simpa using hy)
    rw [mem_nonnegConeReal, diffOp_def, diffOp_def, ← add_assoc] at h1
    linarith

/-- **Finite-dimensional `intrinsicInterior` version of Theorem 3 (strong subadditivity)**. -/
theorem isStronglySubadditiveOn_iff_fderivWithin_intrinsicInterior_anti {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    {Φ : E → ℝ} (hΦ_cont : ContinuousOn Φ (CE : Set E))
    (hΦ_diff : DifferentiableOn ℝ Φ (intrinsicInterior ℝ (CE : Set E))) :
    IsStronglySubadditiveOn CE Φ ↔
      0 ≤ Φ 0 ∧
        ∀ ⦃x y : E⦄, x ∈ intrinsicInterior ℝ (CE : Set E) →
          y ∈ intrinsicInterior ℝ (CE : Set E) → y - x ∈ CE →
          ∀ w ∈ CE,
            fderivWithin ℝ Φ (intrinsicInterior ℝ (CE : Set E)) y w ≤
              fderivWithin ℝ Φ (intrinsicInterior ℝ (CE : Set E)) x w := by
  let I := intrinsicInterior ℝ (CE : Set E)
  have hneg_val : ∀ a ∈ I, ∀ w ∈ CE,
      fderivWithin ℝ (-Φ) I a w = -fderivWithin ℝ Φ I a w := fun a ha w hw ↦
    (hasDerivAt_line_intrinsicInterior h0 hΦ_diff.neg ha hw).unique
      (hasDerivAt_line_intrinsicInterior h0 hΦ_diff ha hw).neg
  rw [← neg_neg Φ, ← isStronglySuperadditiveOn_iff_neg,
    isStronglySuperadditiveOn_iff_fderivWithin_intrinsicInterior_mono h0 hΦ_cont.neg hΦ_diff.neg]
  simp only [Pi.neg_apply, neg_nonpos, neg_neg]
  refine and_congr_right' ⟨fun h x y hx hy hxy w hw ↦ ?_, fun h x y hx hy hxy w hw ↦ ?_⟩
  · have h1 := h hx hy hxy w hw
    rw [hneg_val x hx w hw, hneg_val y hy w hw] at h1
    linarith
  · rw [hneg_val x hx w hw, hneg_val y hy w hw]
    linarith [h hx hy hxy w hw]

end FirstOrderCone

/-! ### 2. Strong Superadditivity of the `Lᵖ` Norm Power (Corollary 1) -/

section LpSuperadditivity

/-- The cone of almost-everywhere nonnegative functions in `MeasureTheory.Lp ℝ p μ`. -/
def lpNonnegCone {α : Type*} [MeasurableSpace α] (p : ℝ≥0∞) (μ : MeasureTheory.Measure α) :
    ConvexCone ℝ (MeasureTheory.Lp ℝ p μ) where
  carrier := {f | 0 ≤ᵐ[μ] f}
  smul_mem' c hc f hf := by
    filter_upwards [hf, MeasureTheory.Lp.coeFn_smul c f] with x hfx hsmul
    rw [hsmul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc.le hfx
  add_mem' f hf g hg := by
    filter_upwards [hf, hg, MeasureTheory.Lp.coeFn_add f g] with x hfx hgx hadd
    rw [hadd, Pi.add_apply]
    exact add_nonneg hfx hgx

@[simp]
theorem mem_lpNonnegCone {α : Type*} [MeasurableSpace α] {p : ℝ≥0∞}
    {μ : MeasureTheory.Measure α} {f : MeasureTheory.Lp ℝ p μ} :
    f ∈ lpNonnegCone p μ ↔ 0 ≤ᵐ[μ] f :=
  Iff.rfl

theorem zero_mem_lpNonnegCone {α : Type*} [MeasurableSpace α] (p : ℝ≥0∞)
    (μ : MeasureTheory.Measure α) :
    (0 : MeasureTheory.Lp ℝ p μ) ∈ lpNonnegCone p μ := by
  rw [mem_lpNonnegCone]
  have h0 : ((0 : MeasureTheory.Lp ℝ p μ) : α → ℝ) =ᵐ[μ] 0 := MeasureTheory.Lp.coeFn_zero ℝ p μ
  filter_upwards [h0] with x hx
  rw [hx]

/-- For `0 < p.toReal` and `p ≠ ⊤`, `‖f‖ ^ p.toReal = ∫ t, |f t| ^ p.toReal ∂μ` for every
`f : MeasureTheory.Lp ℝ p μ`. -/
theorem lp_norm_rpow_eq_integral {α : Type*} [MeasurableSpace α] {p : ℝ≥0∞}
    {μ : MeasureTheory.Measure α} (hp : 0 < p.toReal) (hptop : p ≠ ⊤)
    (f : MeasureTheory.Lp ℝ p μ) :
    ‖f‖ ^ p.toReal = ∫ t, |f t| ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hp0 hptop
      (MeasureTheory.Lp.aestronglyMeasurable f),
    ← Real.rpow_mul (MeasureTheory.integral_nonneg fun _ ↦ by positivity),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  simp_rw [Real.norm_eq_abs]

/-- **Corollary 1**: for every `p ∈ (1, ∞)`, `Φ(f) = ‖f‖ ^ p.toReal` (equivalently
`∫ t, |f t| ^ p.toReal`) is strongly superadditive on the nonnegative cone of
`MeasureTheory.Lp ℝ p volume`. -/
theorem lp_rpow_isStronglySuperadditiveOn {p : ℝ≥0∞} (hp : 1 < p.toReal) (hptop : p ≠ ⊤) :
    IsStronglySuperadditiveOn (lpNonnegCone p (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (fun f : MeasureTheory.Lp ℝ p MeasureTheory.volume ↦ ‖f‖ ^ p.toReal) ∧
    IsStronglySuperadditiveOn (lpNonnegCone p (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (fun f : MeasureTheory.Lp ℝ p MeasureTheory.volume ↦ ∫ t : ℝ, |f t| ^ p.toReal) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume
  have hp_pos : 0 < p.toReal := by linarith
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp_pos
  have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ p.toReal) (Ici 0) :=
    ContinuousOn.rpow continuousOn_id continuousOn_const fun _ _ ↦ Or.inr hp_pos
  have hrpow_ssa : IsStronglySuperadditiveOn nonnegConeReal (fun t : ℝ ↦ t ^ p.toReal) := by
    rw [isStronglySuperadditiveOn_Ici_zero_iff hrpow_cont]
    exact ⟨convexOn_rpow (by linarith), by simp [Real.zero_rpow hp_pos.ne']⟩
  have hint : ∀ f : MeasureTheory.Lp ℝ p μ,
      MeasureTheory.Integrable (fun t : ℝ ↦ |f t| ^ p.toReal) μ := fun f ↦ by
    simpa only [Real.norm_eq_abs] using (MeasureTheory.Lp.memLp f).integrable_norm_rpow hp0 hptop
  have hmain : IsStronglySuperadditiveOn (lpNonnegCone p μ)
      (fun f : MeasureTheory.Lp ℝ p μ ↦ ‖f‖ ^ p.toReal) := by
    rw [isStronglySuperadditiveOn_iff_zero_nonpos (zero_mem_lpNonnegCone p μ)]
    refine ⟨by simp [Real.zero_rpow hp_pos.ne'], fun f g h hf hg hh ↦ ?_⟩
    rw [lp_norm_rpow_eq_integral hp_pos hptop (f + h),
      lp_norm_rpow_eq_integral hp_pos hptop (g + h),
      lp_norm_rpow_eq_integral hp_pos hptop (f + g + h),
      lp_norm_rpow_eq_integral hp_pos hptop h,
      ← MeasureTheory.integral_add (hint (f + h)) (hint (g + h)),
      ← MeasureTheory.integral_add (hint (f + g + h)) (hint h)]
    refine MeasureTheory.integral_mono_ae ((hint (f + h)).add (hint (g + h)))
      ((hint (f + g + h)).add (hint h)) ?_
    filter_upwards [hf, hg, hh,
      MeasureTheory.Lp.coeFn_add f h,
      MeasureTheory.Lp.coeFn_add g h,
      MeasureTheory.Lp.coeFn_add (f + g) h,
      MeasureTheory.Lp.coeFn_add f g] with t hft hgt hht hfh hgh hfgh hfg
    have hfgh' : (f + g + h) t = f t + g t + h t := by
      rw [hfgh, Pi.add_apply, hfg, Pi.add_apply]
    simp only [Pi.add_apply, hfh, hgh, hfgh',
      abs_of_nonneg (add_nonneg hft hht),
      abs_of_nonneg (add_nonneg hgt hht),
      abs_of_nonneg (add_nonneg (add_nonneg hft hgt) hht),
      abs_of_nonneg hht]
    exact hrpow_ssa.2 (mem_nonnegConeReal.mpr hft) (mem_nonnegConeReal.mpr hgt)
      (mem_nonnegConeReal.mpr hht)
  refine ⟨hmain, ?_⟩
  have heq : (fun f : MeasureTheory.Lp ℝ p μ ↦ ∫ t : ℝ, |f t| ^ p.toReal) =
      fun f : MeasureTheory.Lp ℝ p μ ↦ ‖f‖ ^ p.toReal := by
    ext f; exact (lp_norm_rpow_eq_integral hp_pos hptop f).symm
  rwa [heq]

end LpSuperadditivity

/-! ### 3. Second-Order Characterization on `ℝ₊ⁿ` and `ℝⁿ` (Theorem 4) -/

section SecondOrderRn

/-- The nonnegative orthant `ℝ₊ⁿ = {x : Fin n → ℝ | ∀ i, 0 ≤ x i}`
as a `ConvexCone ℝ (Fin n → ℝ)`. -/
def piNonnegCone (n : ℕ) : ConvexCone ℝ (Fin n → ℝ) where
  carrier := {x | ∀ i, 0 ≤ x i}
  smul_mem' _ hc _ hx i := mul_nonneg hc.le (hx i)
  add_mem' _ hx _ hy i := add_nonneg (hx i) (hy i)

/-- The strictly positive orthant `ℝ₊₊ⁿ = {x : Fin n → ℝ | ∀ i, 0 < x i}`. -/
def piPosSet (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

@[simp]
theorem mem_piNonnegCone {n : ℕ} {x : Fin n → ℝ} : x ∈ piNonnegCone n ↔ ∀ i, 0 ≤ x i := Iff.rfl

@[simp]
theorem mem_piPosSet {n : ℕ} {x : Fin n → ℝ} : x ∈ piPosSet n ↔ ∀ i, 0 < x i := Iff.rfl

/-- The strictly positive orthant `ℝ₊₊ⁿ = {x : Fin n → ℝ | ∀ i, 0 < x i}`
as a `ConvexCone ℝ (Fin n → ℝ)`. -/
def piPosCone (n : ℕ) : ConvexCone ℝ (Fin n → ℝ) where
  carrier := piPosSet n
  add_mem' _ hx _ hy i := add_pos (hx i) (hy i)
  smul_mem' _ hc _ hx i := mul_pos hc (hx i)

@[simp]
theorem mem_piPosCone {n : ℕ} {x : Fin n → ℝ} : x ∈ piPosCone n ↔ ∀ i, 0 < x i := Iff.rfl

theorem zero_mem_piNonnegCone (n : ℕ) : (0 : Fin n → ℝ) ∈ piNonnegCone n := fun _ ↦ le_rfl

theorem interior_piNonnegCone (n : ℕ) :
    interior (piNonnegCone n : Set (Fin n → ℝ)) = piPosSet n := by
  have hpi : (piNonnegCone n : Set (Fin n → ℝ)) = Set.pi univ (fun _ : Fin n ↦ Ici (0 : ℝ)) := by
    ext x
    simp only [SetLike.mem_coe, mem_piNonnegCone, Set.mem_pi, mem_univ, mem_Ici, forall_true_left]
  rw [hpi, interior_pi_set (Set.toFinite univ)]
  ext x
  simp only [Set.mem_pi, mem_univ, interior_Ici, mem_Ioi, forall_true_left, mem_piPosSet]

theorem isOpen_piPosSet (n : ℕ) : IsOpen (piPosSet n) := by
  rw [← interior_piNonnegCone n]; exact isOpen_interior

theorem convex_piPosSet (n : ℕ) : Convex ℝ (piPosSet n) := by
  rw [← interior_piNonnegCone n]; exact (piNonnegCone n).convex.interior

theorem nonempty_piPosSet (n : ℕ) : (piPosSet n).Nonempty := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- Bilinear coordinate expansion of the second Fréchet derivative on `Fin n → ℝ`. -/
theorem iteratedFDeriv_two_pi_eq_sum {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (z u w : Fin n → ℝ) :
    iteratedFDeriv ℝ 2 Φ z ![u, w] =
      ∑ i : Fin n, ∑ j : Fin n,
        u i * w j * iteratedFDeriv ℝ 2 Φ z ![Pi.single i 1, Pi.single j 1] := by
  have hu : u = ∑ i : Fin n, u i • Pi.single i 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hw : w = ∑ j : Fin n, w j • Pi.single j 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_lhs => rw [hu, hw]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivAt_fderiv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) {Φ : E → ℝ} (hC2 : ContDiffOn ℝ 2 Φ S)
    {z : E} (hz : z ∈ S) (u w : E) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ Φ (z + t • u) w)
      (iteratedFDeriv ℝ 2 Φ z ![u, w]) 0 := by
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
    ((hC2.fderiv_of_isOpen hS le_rfl).differentiableOn one_ne_zero).differentiableAt
      (hS.mem_nhds hz)
  have happly : HasFDerivAt (fun y : E ↦ fderiv ℝ Φ y w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ Φ) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z hdiff1.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have hc : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Φ (z + t • u) w)
      (((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ Φ) z)) u) 0 :=
    happly.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa [iteratedFDeriv_two_apply] using hc

private lemma tendsto_rslope_of_hasDerivAt {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
    (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt (mem_Ioi.mp ht)))
  rwa [show slope g 0 = fun t : ℝ ↦ t⁻¹ * (g t - g 0) from
    funext fun t ↦ by dsimp [slope]; simp] at h1

private lemma hasDerivAt_fderiv_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) {Φ : E → ℝ} (hC2 : ContDiffOn ℝ 2 Φ S)
    {x u w : E} {t : ℝ} (ht : x + t • u ∈ S) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ Φ (x + s • u) w)
      (iteratedFDeriv ℝ 2 Φ (x + t • u) ![u, w]) t := by
  convert (hasDerivAt_fderiv_line hS hC2 ht u w).comp_of_eq t
    ((hasDerivAt_id t).sub_const t) (sub_self t).symm using 1
  · ext s; dsimp; congr 2; module
  · simp

/-- **Theorem 4 (strong superadditivity on `ℝ₊ⁿ` via second partial derivatives)**: a function
`Φ : (Fin n → ℝ) → ℝ` continuous on
`piNonnegCone n` and `C²` on `piPosSet n` is strongly superadditive on `piNonnegCone n` if and
only if `Φ 0 ≤ 0` and all second-order partial derivatives
`iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1]` are nonnegative on `piPosSet n`. -/
theorem isStronglySuperadditiveOn_piNonnegCone_iff_iteratedFDeriv_nonneg {n : ℕ}
    {Φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn Φ (piNonnegCone n : Set (Fin n → ℝ)))
    (hC2 : ContDiffOn ℝ 2 Φ (piPosSet n)) :
    IsStronglySuperadditiveOn (piNonnegCone n) Φ ↔
      Φ 0 ≤ 0 ∧
        ∀ x ∈ piPosSet n, ∀ i j : Fin n,
          0 ≤ iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] := by
  have hint_eq := interior_piNonnegCone n
  have hdiff : DifferentiableOn ℝ Φ (interior (piNonnegCone n : Set (Fin n → ℝ))) := by
    rw [hint_eq]; exact hC2.differentiableOn (by norm_num)
  rw [isStronglySuperadditiveOn_iff_fderiv_mono (zero_mem_piNonnegCone n)
    (by rw [hint_eq]; exact nonempty_piPosSet n) hcont hdiff, hint_eq]
  refine and_congr_right' ⟨fun hmono x hx i j ↦ ?_, fun hhess x y hx hy hxy w hw ↦ ?_⟩
  · let ei : Fin n → ℝ := Pi.single i 1
    let ej : Fin n → ℝ := Pi.single j 1
    have hei : ei ∈ piNonnegCone n := fun k ↦ by
      simp only [ei, Pi.single_apply]; split_ifs <;> norm_num
    have hej : ej ∈ piNonnegCone n := fun k ↦ by
      simp only [ej, Pi.single_apply]; split_ifs <;> norm_num
    refine isClosed_Ici.mem_of_tendsto
      (tendsto_rslope_of_hasDerivAt (hasDerivAt_fderiv_line (isOpen_piPosSet n) hC2 hx ei ej)) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hxt : x + t • ei ∈ piPosSet n := fun k ↦ by
      have hxk : 0 < x k := hx k
      have heik : 0 ≤ ei k := hei k
      change 0 < x k + t * ei k; nlinarith
    have hle := hmono hx hxt (by rw [add_sub_cancel_left]; exact (piNonnegCone n).smul_mem ht hei)
      ej hej
    exact mul_nonneg (inv_nonneg.mpr ht.le) (by simp; linarith)
  · let u := y - x
    let g : ℝ → ℝ := fun t ↦ fderiv ℝ Φ (x + t • u) w
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • u ∈ piPosSet n := fun t ht ↦ by
      have hcomb : x + t • u = (1 - t) • x + t • y := by simp only [u]; module
      rw [hcomb]; exact convex_piPosSet n hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hg_der : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (iteratedFDeriv ℝ 2 Φ (x + t • u) ![u, w]) t := fun t ht ↦
      hasDerivAt_fderiv_seg (isOpen_piPosSet n) hC2 (hseg t ht)
    have hg_mono : MonotoneOn g (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hg_der t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [(hg_der t (interior_subset ht)).deriv, iteratedFDeriv_two_pi_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hxy i) (hw j)) (hhess _ (hseg t (interior_subset ht)) i j)
    have h01 := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simpa [g, u] using h01

/-- **Theorem 4 (strong subadditivity on `ℝ₊ⁿ` via second partial derivatives)**. -/
theorem isStronglySubadditiveOn_piNonnegCone_iff_iteratedFDeriv_nonpos {n : ℕ}
    {Φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn Φ (piNonnegCone n : Set (Fin n → ℝ)))
    (hC2 : ContDiffOn ℝ 2 Φ (piPosSet n)) :
    IsStronglySubadditiveOn (piNonnegCone n) Φ ↔
      0 ≤ Φ 0 ∧
        ∀ x ∈ piPosSet n, ∀ i j : Fin n,
          iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] ≤ 0 := by
  rw [← neg_neg Φ, ← isStronglySuperadditiveOn_iff_neg,
    isStronglySuperadditiveOn_piNonnegCone_iff_iteratedFDeriv_nonneg hcont.neg hC2.neg]
  simp only [Pi.neg_apply, neg_nonpos, neg_neg, iteratedFDeriv_neg]
  exact and_congr_right' (forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ neg_nonneg)

/-- **Theorem 4 (`C²(ℝⁿ)` variant on `ℝ₊ⁿ`)**. -/
theorem isStronglySuperadditiveOn_piNonnegCone_iff_of_contDiff {n : ℕ}
    {Φ : (Fin n → ℝ) → ℝ} (hC2 : ContDiff ℝ 2 Φ) :
    IsStronglySuperadditiveOn (piNonnegCone n) Φ ↔
      Φ 0 ≤ 0 ∧
        ∀ x ∈ piPosSet n, ∀ i j : Fin n,
          0 ≤ iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] :=
  isStronglySuperadditiveOn_piNonnegCone_iff_iteratedFDeriv_nonneg
    hC2.continuous.continuousOn hC2.contDiffOn

/-- **Theorem 4 (`C²(ℝⁿ)` strong subadditivity variant on `ℝ₊ⁿ`)**. -/
theorem isStronglySubadditiveOn_piNonnegCone_iff_of_contDiff {n : ℕ}
    {Φ : (Fin n → ℝ) → ℝ} (hC2 : ContDiff ℝ 2 Φ) :
    IsStronglySubadditiveOn (piNonnegCone n) Φ ↔
      0 ≤ Φ 0 ∧
        ∀ x ∈ piPosSet n, ∀ i j : Fin n,
          iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] ≤ 0 :=
  isStronglySubadditiveOn_piNonnegCone_iff_iteratedFDeriv_nonpos
    hC2.continuous.continuousOn hC2.contDiffOn

/-- **Theorem 4 (`C²(ℝⁿ)` global variant on `⊤`)**: on the entire space `ℝⁿ`, a `C²` function is
strongly subadditive if and only if `0 ≤ Φ 0` and all second partial derivatives vanish
identically (i.e. `Φ` is affine with `Φ 0 ≥ 0`). -/
theorem isStronglySubadditiveOn_univ_iff_of_contDiff {n : ℕ}
    {Φ : (Fin n → ℝ) → ℝ} (hC2 : ContDiff ℝ 2 Φ) :
    IsStronglySubadditiveOn (⊤ : ConvexCone ℝ (Fin n → ℝ)) Φ ↔
      0 ≤ Φ 0 ∧
        ∀ x : Fin n → ℝ, ∀ i j : Fin n,
          iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] = 0 := by
  have hint_top : interior ((⊤ : ConvexCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)) = univ :=
    interior_univ
  rw [isStronglySubadditiveOn_iff_fderiv_anti (CE := ⊤) trivial
    (by rw [hint_top]; exact ⟨0, trivial⟩) hC2.continuous.continuousOn
    (hC2.differentiable (by norm_num)).differentiableOn, hint_top]
  refine and_congr_right' ⟨fun hanti x i j ↦ ?_, fun hzero x y _ _ _ w _ ↦ ?_⟩
  · have hsign : ∀ s : ℝ,
        iteratedFDeriv ℝ 2 Φ x ![s • Pi.single i 1, Pi.single j 1] ≤ 0 := fun s ↦ by
      refine isClosed_Iic.mem_of_tendsto (tendsto_rslope_of_hasDerivAt
        (hasDerivAt_fderiv_line isOpen_univ hC2.contDiffOn (mem_univ x)
          (s • Pi.single i 1) (Pi.single j 1))) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hle := hanti (mem_univ x) (mem_univ (x + t • (s • Pi.single i 1))) trivial
        (Pi.single j 1) trivial
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (by simp; linarith)
    have hpos := hsign 1
    have hneg := hsign (-1)
    simp only [one_smul, neg_smul, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_neg, neg_apply] at hpos hneg
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  · let u := y - x
    let g : ℝ → ℝ := fun t ↦ fderiv ℝ Φ (x + t • u) w
    have hg_der : ∀ t : ℝ, HasDerivAt g (iteratedFDeriv ℝ 2 Φ (x + t • u) ![u, w]) t := fun t ↦
      hasDerivAt_fderiv_seg isOpen_univ hC2.contDiffOn (mem_univ _)
    have hg_anti : AntitoneOn g (Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hg_der t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_der t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hg_der t).deriv, iteratedFDeriv_two_pi_eq_sum]; simp [hzero])
    simpa [g, u] using hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

/-- **Theorem 4 (`C²(ℝⁿ)` global superadditive variant on `⊤`)**: on the entire space `ℝⁿ`, a `C²`
function is strongly superadditive if and only if `Φ 0 ≤ 0` and all second partial derivatives
vanish identically (i.e. `Φ` is affine with `Φ 0 ≤ 0`). -/
theorem isStronglySuperadditiveOn_univ_iff_of_contDiff {n : ℕ}
    {Φ : (Fin n → ℝ) → ℝ} (hC2 : ContDiff ℝ 2 Φ) :
    IsStronglySuperadditiveOn (⊤ : ConvexCone ℝ (Fin n → ℝ)) Φ ↔
      Φ 0 ≤ 0 ∧
        ∀ x : Fin n → ℝ, ∀ i j : Fin n,
          iteratedFDeriv ℝ 2 Φ x ![Pi.single i 1, Pi.single j 1] = 0 := by
  have hneg : ContDiff ℝ 2 (-Φ) := hC2.neg
  rw [isStronglySuperadditiveOn_iff_neg, isStronglySubadditiveOn_univ_iff_of_contDiff hneg]
  simp only [Pi.neg_apply, neg_nonneg, iteratedFDeriv_neg, neg_apply, neg_eq_zero]

private lemma iteratedFDeriv_two_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x u w : E) :
    iteratedFDeriv ℝ 2 (g ∘ L) x ![u, w] = deriv (deriv g) (L x) * L u * L w := by
  have hfd1 : ∀ y : E, fderiv ℝ (g ∘ L) y = deriv g (L y) • L := fun y ↦ by
    have hg1 : DifferentiableAt ℝ g (L y) := (hg.differentiable (by norm_num)).differentiableAt
    rw [(hg1.hasDerivAt.hasFDerivAt.comp y L.hasFDerivAt).fderiv]
    ext v; simp [mul_comm]
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show fderiv ℝ (fderiv ℝ (g ∘ L)) x = fderiv ℝ (fun y : E ↦ deriv g (L y) • L) x from
    congrArg (fderiv ℝ · x) (funext hfd1)]
  have hdg_diff : DifferentiableAt ℝ (deriv g) (L x) :=
    ((contDiff_succ_iff_deriv.mp hg).2.2.differentiable one_ne_zero).differentiableAt
  have hscal : HasFDerivAt (fun y : E ↦ deriv g (L y)) (deriv (deriv g) (L x) • L) x := by
    convert hdg_diff.hasDerivAt.hasFDerivAt.comp x L.hasFDerivAt using 1
    · rfl
    · exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
  rw [(hscal.smul_const L).fderiv, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

/-- **Theorem 4 (`ℝⁿ` counterexample)**: on the full space `⊤ : ConvexCone ℝ (Fin 1 → ℝ)`,
`Φ x = -(x 0) ^ 2` is `C²`, satisfies `0 ≤ Φ 0` and has nonpositive second partial derivatives
everywhere (`-2 ≤ 0`), yet fails strong subadditivity on `⊤` because
`Δ₁ Δ_{-1} Φ(0) = 2 > 0`. -/
theorem not_isStronglySubadditiveOn_univ_neg_sq :
    ContDiff ℝ 2 (fun x : Fin 1 → ℝ ↦ -(x 0) ^ 2) ∧
    0 ≤ (fun x : Fin 1 → ℝ ↦ -(x 0) ^ 2) 0 ∧
    (∀ x : Fin 1 → ℝ, ∀ i j : Fin 1,
      iteratedFDeriv ℝ 2 (fun y : Fin 1 → ℝ ↦ -(y 0) ^ 2) x
        ![Pi.single i 1, Pi.single j 1] ≤ 0) ∧
    0 < secondDiffOp (![1] : Fin 1 → ℝ) (![-1] : Fin 1 → ℝ)
      (fun x : Fin 1 → ℝ ↦ -(x 0) ^ 2) (![0] : Fin 1 → ℝ) ∧
    ¬ IsStronglySubadditiveOn (⊤ : ConvexCone ℝ (Fin 1 → ℝ))
      (fun x : Fin 1 → ℝ ↦ -(x 0) ^ 2) := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  let g : ℝ → ℝ := fun t ↦ -t ^ 2
  have hgC2 : ContDiff ℝ 2 g := by fun_prop
  have hfun : (fun x : Fin 1 → ℝ ↦ -(x 0) ^ 2) = g ∘ L := rfl
  have hderiv1 : deriv g = fun t : ℝ ↦ -(2 * t) := by
    ext t
    have h1 : HasDerivAt g (-(2 * t ^ (2 - 1))) t := (hasDerivAt_pow 2 t).neg
    simpa using h1.deriv
  have hderiv2 : ∀ t : ℝ, deriv (deriv g) t = -2 := fun t ↦ by
    rw [hderiv1]
    simp
  have hpos : 0 < secondDiffOp (![1] : Fin 1 → ℝ) (![-1] : Fin 1 → ℝ)
      (fun x : Fin 1 → ℝ ↦ -(x 0) ^ 2) (![0] : Fin 1 → ℝ) := by
    rw [secondDiffOp_eq]; norm_num
  refine ⟨by rw [hfun]; exact hgC2.comp L.contDiff, by simp, fun x i j ↦ ?_, hpos, fun h ↦ ?_⟩
  · fin_cases i; fin_cases j
    rw [hfun, iteratedFDeriv_two_comp_clm L hgC2, hderiv2]
    simp [L]
  · have hle := ((isStronglySubadditiveOn_iff_secondDiffOp_nonpos
      (⊤ : ConvexCone ℝ (Fin 1 → ℝ)) _).mp h).2
      (x := (![1] : Fin 1 → ℝ)) (y := (![-1] : Fin 1 → ℝ)) (z := (![0] : Fin 1 → ℝ))
      trivial trivial trivial
    linarith

end SecondOrderRn

/-! ### 4. Concrete Multivariate Examples and Counterexamples (Sections 1 and 2) -/

section MultivariateExamples

/-- **Section 1 counterexample**: `Φ(x₀, x₁) = √(x₀ x₁)` is concave on `ℝ₊²` and vanishes at
`(0, 0)`, yet is not strongly subadditive on `ℝ₊²`: for `x = (1/3, 1/3)`, `y = (1/3, 2/3)`, and
`z = (0, 0)`, `secondDiffOp x y Φ z > 0`. -/
theorem sqrt_mul_concave_and_not_stronglySubadditive :
    ConcaveOn ℝ (piNonnegCone 2 : Set (Fin 2 → ℝ))
        (fun x : Fin 2 → ℝ ↦ Real.sqrt (x 0 * x 1)) ∧
      Real.sqrt ((0 : Fin 2 → ℝ) 0 * (0 : Fin 2 → ℝ) 1) = 0 ∧
      0 < secondDiffOp (![1 / 3, 1 / 3] : Fin 2 → ℝ) (![1 / 3, 2 / 3] : Fin 2 → ℝ)
        (fun x : Fin 2 → ℝ ↦ Real.sqrt (x 0 * x 1)) (![0, 0] : Fin 2 → ℝ) ∧
      ¬ IsStronglySubadditiveOn (piNonnegCone 2)
        (fun x : Fin 2 → ℝ ↦ Real.sqrt (x 0 * x 1)) := by
  let Φ : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.sqrt (x 0 * x 1)
  have hconc : ConcaveOn ℝ (piNonnegCone 2 : Set (Fin 2 → ℝ)) Φ := by
    refine ⟨(piNonnegCone 2).convex, fun x hx y hy a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, Φ]
    refine Real.le_sqrt_of_sq_le ?_
    have hamgm : 2 * Real.sqrt (x 0 * y 1) * Real.sqrt (y 0 * x 1) ≤ x 0 * y 1 + y 0 * x 1 := by
      have h1 := two_mul_le_add_sq (Real.sqrt (x 0 * y 1)) (Real.sqrt (y 0 * x 1))
      rwa [Real.sq_sqrt (mul_nonneg (hx 0) (hy 1)), Real.sq_sqrt (mul_nonneg (hy 0) (hx 1))] at h1
    have hprod : Real.sqrt (x 0 * x 1) * Real.sqrt (y 0 * y 1) =
        Real.sqrt (x 0 * y 1) * Real.sqrt (y 0 * x 1) := by
      rw [← Real.sqrt_mul (mul_nonneg (hx 0) (hx 1)), ← Real.sqrt_mul (mul_nonneg (hx 0) (hy 1))]
      congr 1; ring
    have hexp : (a * Real.sqrt (x 0 * x 1) + b * Real.sqrt (y 0 * y 1)) ^ 2 =
        a ^ 2 * (x 0 * x 1) + b ^ 2 * (y 0 * y 1) +
          a * b * (2 * Real.sqrt (x 0 * y 1) * Real.sqrt (y 0 * x 1)) := by
      calc (a * Real.sqrt (x 0 * x 1) + b * Real.sqrt (y 0 * y 1)) ^ 2
          = a ^ 2 * Real.sqrt (x 0 * x 1) ^ 2 + b ^ 2 * Real.sqrt (y 0 * y 1) ^ 2 +
              a * b * (2 * (Real.sqrt (x 0 * x 1) * Real.sqrt (y 0 * y 1))) := by ring
        _ = _ := by
          rw [Real.sq_sqrt (mul_nonneg (hx 0) (hx 1)), Real.sq_sqrt (mul_nonneg (hy 0) (hy 1)),
            hprod]; ring
    have hrhs : (a * x 0 + b * y 0) * (a * x 1 + b * y 1) =
        a ^ 2 * (x 0 * x 1) + b ^ 2 * (y 0 * y 1) + a * b * (x 0 * y 1 + y 0 * x 1) := by ring
    rw [hexp, hrhs]; nlinarith [mul_nonneg ha hb]
  let vx : Fin 2 → ℝ := ![1 / 3, 1 / 3]
  let vy : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let vz : Fin 2 → ℝ := ![0, 0]
  have hpos_diff : 0 < secondDiffOp vx vy Φ vz := by
    rw [secondDiffOp_eq]; dsimp only [Φ]
    rw [show (vx + vy + vz) 0 * (vx + vy + vz) 1 = 2 / 3 by simp [vx, vy, vz]; norm_num,
      show (vx + vz) 0 * (vx + vz) 1 = 1 / 9 by simp [vx, vz]; norm_num,
      show (vy + vz) 0 * (vy + vz) 1 = 2 / 9 by simp [vy, vz]; norm_num,
      show vz 0 * vz 1 = 0 by simp [vz], Real.sqrt_zero,
      show Real.sqrt (1 / 9) = 1 / 3 by
        rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show Real.sqrt (2 / 9) = Real.sqrt 2 / 3 by
        rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
    have h89 : 2 * Real.sqrt 2 < 3 := by
      have : Real.sqrt 8 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] at this
      linarith
    have hsq_lt : (1 + Real.sqrt 2) ^ 2 < (3 * Real.sqrt (2 / 3)) ^ 2 := by
      calc (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by
            rw [add_sq, Real.sq_sqrt (by norm_num)]; ring
        _ < 6 := by linarith
        _ = (3 * Real.sqrt (2 / 3)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (2 / 3)]
  refine ⟨hconc, by simp, hpos_diff, fun hssa ↦ ?_⟩
  have hle := ((isStronglySubadditiveOn_iff_secondDiffOp_nonpos (piNonnegCone 2) Φ).mp hssa).2
    (x := vx) (y := vy) (z := vz) (fun i ↦ by fin_cases i <;> dsimp [vx] <;> norm_num)
    (fun i ↦ by fin_cases i <;> dsimp [vy] <;> norm_num) (fun i ↦ by fin_cases i <;> simp [vz])
  linarith

/-- **Section 1 explicit differential formula**: on the strictly positive orthant `ℝ₊₊²`, the
Fréchet derivative of `y ↦ √(y₀ y₁)` at `x` applied to `v` equals
`(x₁ / (2√(x₀ x₁))) v₀ + (x₀ / (2√(x₀ x₁))) v₁`. -/
theorem fderiv_sqrt_mul_apply {x : Fin 2 → ℝ} (hx : x ∈ piPosSet 2) (v : Fin 2 → ℝ) :
    fderiv ℝ (fun y : Fin 2 → ℝ ↦ Real.sqrt (y 0 * y 1)) x v =
      (x 1 / (2 * Real.sqrt (x 0 * x 1))) * v 0 +
        (x 0 / (2 * Real.sqrt (x 0 * x 1))) * v 1 := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hprod : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 * y 1) (x 0 • p1 + x 1 • p0) x :=
    p0.hasFDerivAt.mul p1.hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (x 0 * x 1))) (x 0 * x 1) :=
    Real.hasDerivAt_sqrt (mul_pos (hx 0) (hx 1)).ne'
  have hcomp : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.sqrt (y 0 * y 1))
      ((1 / (2 * Real.sqrt (x 0 * x 1))) • (x 0 • p1 + x 1 • p0)) x :=
    hsqrt.comp_hasFDerivAt x hprod
  rw [hcomp.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, p0, p1,
    ContinuousLinearMap.proj_apply]
  ring

/-- **Section 1 non-monotonicity of the differential of `√(x₀ x₁)`**: on `piPosSet 2`, the
differential `x ↦ fderiv ℝ (fun u ↦ √(u₀ u₁)) x` is neither monotone nor antitone with respect
to the cone order `S ≤ T ↔ ∀ z ∈ piNonnegCone 2, S z ≤ T z` on `L(ℝ², ℝ)`. -/
theorem sqrt_mul_fderiv_not_monotone_and_not_antitone :
    (¬ ∀ ⦃x y : Fin 2 → ℝ⦄, x ∈ piPosSet 2 → y ∈ piPosSet 2 → y - x ∈ piNonnegCone 2 →
        ∀ z ∈ piNonnegCone 2,
          fderiv ℝ (fun u : Fin 2 → ℝ ↦ Real.sqrt (u 0 * u 1)) x z ≤
            fderiv ℝ (fun u : Fin 2 → ℝ ↦ Real.sqrt (u 0 * u 1)) y z) ∧
    (¬ ∀ ⦃x y : Fin 2 → ℝ⦄, x ∈ piPosSet 2 → y ∈ piPosSet 2 → y - x ∈ piNonnegCone 2 →
        ∀ z ∈ piNonnegCone 2,
          fderiv ℝ (fun u : Fin 2 → ℝ ↦ Real.sqrt (u 0 * u 1)) y z ≤
            fderiv ℝ (fun u : Fin 2 → ℝ ↦ Real.sqrt (u 0 * u 1)) x z) := by
  let vx : Fin 2 → ℝ := ![1, 1]
  let vy : Fin 2 → ℝ := ![4, 1]
  have hx : vx ∈ piPosSet 2 := fun i ↦ by fin_cases i <;> dsimp [vx] <;> norm_num
  have hy : vy ∈ piPosSet 2 := fun i ↦ by fin_cases i <;> dsimp [vy] <;> norm_num
  have hxy : vy - vx ∈ piNonnegCone 2 := fun i ↦ by
    fin_cases i <;> simp [vx, vy]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun hmono ↦ ?_, fun hanti ↦ ?_⟩
  · have hle := hmono hx hy hxy (![1, 0] : Fin 2 → ℝ) (fun i ↦ by fin_cases i <;> norm_num)
    rw [fderiv_sqrt_mul_apply hx, fderiv_sqrt_mul_apply hy] at hle
    simp only [vx, vy, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Real.sqrt_one,
      hsqrt4] at hle
    norm_num at hle
  · have hle := hanti hx hy hxy (![0, 1] : Fin 2 → ℝ) (fun i ↦ by fin_cases i <;> norm_num)
    rw [fderiv_sqrt_mul_apply hx, fderiv_sqrt_mul_apply hy] at hle
    simp only [vx, vy, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Real.sqrt_one,
      hsqrt4] at hle
    norm_num at hle

/-- Any finite sum of strongly subadditive functions on a convex cone is strongly subadditive. -/
theorem isStronglySubadditiveOn_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : ConvexCone ℝ E) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, IsStronglySubadditiveOn C (f i)) :
    IsStronglySubadditiveOn C (fun x : E ↦ ∑ i ∈ s, f i x) := by
  refine ⟨fun x y hx hy ↦ ?_, fun x y z hx hy hz ↦ ?_⟩
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i hi ↦ (hf i hi).1 hx hy
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hx hy hz

/-- **Section 1 example**: the Shannon entropy `x ↦ -∑ i : Fin n, x i * Real.log (x i)` is
strongly subadditive on `ℝ₊ⁿ`. -/
theorem shannonEntropy_isStronglySubadditiveOn (n : ℕ) :
    IsStronglySubadditiveOn (piNonnegCone n)
      (fun x : Fin n → ℝ ↦ -∑ i : Fin n, x i * Real.log (x i)) := by
  have h1 := neg_shift_mul_log_isStronglySubadditiveOn (α := 0) (by simp)
  simp only [add_zero] at h1
  rw [show (fun x : Fin n → ℝ ↦ -∑ i : Fin n, x i * Real.log (x i)) =
    fun x : Fin n → ℝ ↦ ∑ i : Fin n, (-x i * Real.log (x i)) from
    funext fun x ↦ by simp [Finset.sum_neg_distrib]]
  exact isStronglySubadditiveOn_sum (piNonnegCone n) Finset.univ _ fun i _ ↦
    ⟨fun x y hx hy ↦ h1.1 (hx i) (hy i), fun x y z hx hy hz ↦ h1.2 (hx i) (hy i) (hz i)⟩

/-- **Section 1 example**: `x ↦ ‖x‖ ^ 2` is strongly superadditive on any cone `CE` in a real
inner product space with `0 ∈ CE` on which the inner product is nonnegative. -/
theorem normSq_isStronglySuperadditiveOn_of_inner_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    (hinner : ∀ ⦃x y : E⦄, x ∈ CE → y ∈ CE → 0 ≤ @inner ℝ E _ x y) :
    IsStronglySuperadditiveOn CE (fun x : E ↦ ‖x‖ ^ 2) := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos h0]
  refine ⟨by simp, fun x y z hx hy _ ↦ ?_⟩
  have h1 : ‖x + y + z‖ ^ 2 = ‖x + z‖ ^ 2 + 2 * @inner ℝ E _ (x + z) y + ‖y‖ ^ 2 := by
    rw [show x + y + z = (x + z) + y by abel]; exact norm_add_sq_real (x + z) y
  have h2 : ‖y + z‖ ^ 2 = ‖z‖ ^ 2 + 2 * @inner ℝ E _ z y + ‖y‖ ^ 2 := by
    rw [add_comm y z]; exact norm_add_sq_real z y
  have h3 := inner_add_left (𝕜 := ℝ) x z y
  have hxy := hinner hx hy
  linarith

/-- **Section 1 example**: `x ↦ ∑ i : Fin n, x i ^ 2` is strongly superadditive on `ℝ₊ⁿ`. -/
theorem sumSq_isStronglySuperadditiveOn (n : ℕ) :
    IsStronglySuperadditiveOn (piNonnegCone n) (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i ^ 2) := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (zero_mem_piNonnegCone n)]
  refine ⟨by simp, fun x y z hx hy _ ↦ ?_⟩
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by have := hx i; have := hy i; nlinarith

/-- Product of two convex cones `CE × CF` in `E × F`. -/
def prodCone {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (CE : ConvexCone ℝ E) (CF : ConvexCone ℝ F) : ConvexCone ℝ (E × F) where
  carrier := (CE : Set E) ×ˢ (CF : Set F)
  smul_mem' _ hc _ hp := ⟨CE.smul_mem hc hp.1, CF.smul_mem hc hp.2⟩
  add_mem' _ hp _ hq := ⟨CE.add_mem hp.1 hq.1, CF.add_mem hp.2 hq.2⟩

/-- **Section 1 & 2 example**: the inner product `(x, y) ↦ ⟪x, y⟫` is strongly superadditive on
`CE × CE` whenever `0 ∈ CE` and `⟪u, v⟫ ≥ 0` for all `u, v ∈ CE`. -/
theorem inner_isStronglySuperadditiveOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    (hinner : ∀ ⦃x y : E⦄, x ∈ CE → y ∈ CE → 0 ≤ @inner ℝ E _ x y) :
    IsStronglySuperadditiveOn (prodCone CE CE) (fun p : E × E ↦ @inner ℝ E _ p.1 p.2) := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (show (0 : E × E) ∈ prodCone CE CE from ⟨h0, h0⟩)]
  refine ⟨by simp, fun x y z hx hy _ ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
  linarith [hinner hx.1 hy.2, hinner hy.1 hx.2]

/-- **Section 1 & 2 example**: the Euclidean inner product `(x, y) ↦ ∑ i, x i * y i` is strongly
superadditive on `ℝ₊ⁿ × ℝ₊ⁿ`. -/
theorem piInner_isStronglySuperadditiveOn (n : ℕ) :
    IsStronglySuperadditiveOn (prodCone (piNonnegCone n) (piNonnegCone n))
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, p.1 i * p.2 i) := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos
    (show (0 : (Fin n → ℝ) × (Fin n → ℝ)) ∈ prodCone (piNonnegCone n) (piNonnegCone n) from
      ⟨zero_mem_piNonnegCone n, zero_mem_piNonnegCone n⟩)]
  refine ⟨by simp, fun x y z hx hy _ ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    have := hx.1 i; have := hx.2 i; have := hy.1 i; have := hy.2 i; nlinarith

/-- **Section 1 composition principle (superadditive)**: if `φ : E → ℝ` is nonnegative and
strongly superadditive on `CE` with `0 ∈ CE`, and `f : ℝ → ℝ` is monotone, convex, and continuous
on `[0, ∞)` with `f 0 ≤ 0`, then `f ∘ φ` is strongly superadditive on `CE`. -/
theorem comp_convex_superadditive_isStronglySuperadditiveOn {E : Type*}
    [AddCommGroup E] [Module ℝ E] {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    {φ : E → ℝ} (hφ_ssa : IsStronglySuperadditiveOn CE φ) (hφ_nonneg : ∀ x ∈ CE, 0 ≤ φ x)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0)) (hf_conv : ConvexOn ℝ (Ici 0) f)
    (hf_cont : ContinuousOn f (Ici 0)) (hf0 : f 0 ≤ 0) :
    IsStronglySuperadditiveOn CE (f ∘ φ) := by
  have hf_ssa : IsStronglySuperadditiveOn nonnegConeReal f :=
    (isStronglySuperadditiveOn_Ici_zero_iff hf_cont).mpr ⟨hf_conv, hf0⟩
  have hφ0_eq : φ 0 = 0 := le_antisymm (by have h := hφ_ssa.1 h0 h0; rw [add_zero] at h; linarith)
    (hφ_nonneg 0 h0)
  rw [isStronglySuperadditiveOn_iff_zero_nonpos h0]
  refine ⟨by simpa [hφ0_eq] using hf0, fun x y z hx hy hz ↦ ?_⟩
  have hxyz := hφ_ssa.2 hx hy hz
  set a := φ (x + z) - φ z; set b := φ (y + z) - φ z; set c := φ z
  have ha : 0 ≤ a := by dsimp [a]; linarith [hφ_ssa.1 hx hz, hφ_nonneg x hx]
  have hb : 0 ≤ b := by dsimp [b]; linarith [hφ_ssa.1 hy hz, hφ_nonneg y hy]
  have hc : 0 ≤ c := hφ_nonneg z hz
  have hstep1 := hf_ssa.2 (mem_nonnegConeReal.mpr ha) (mem_nonnegConeReal.mpr hb)
    (mem_nonnegConeReal.mpr hc)
  have hstep2 := hf_mono (mem_Ici.mpr (by linarith))
    (mem_Ici.mpr (hφ_nonneg _ (CE.add_mem (CE.add_mem hx hy) hz)))
    (show a + b + c ≤ φ (x + y + z) by dsimp [a, b, c]; linarith)
  simp only [Function.comp_apply]
  rw [← sub_add_cancel (φ (x + z)) (φ z), ← sub_add_cancel (φ (y + z)) (φ z)]
  linarith

private lemma monotone_of_isStronglySubadditiveOn_nonneg {E : Type*}
    [AddCommGroup E] [Module ℝ E] {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    {φ : E → ℝ} (hφ_ssa : IsStronglySubadditiveOn CE φ) (hφ_nonneg : ∀ x ∈ CE, 0 ≤ φ x)
    {x z : E} (hx : x ∈ CE) (hz : z ∈ CE) :
    φ z ≤ φ (x + z) := by
  have hiter : ∀ k : ℕ,
      k • x ∈ CE ∧ φ (k • x + z) + (k : ℝ) * φ z ≤ φ z + (k : ℝ) * φ (x + z) := by
    intro k; induction k with
    | zero => exact ⟨by simpa using h0, by simp⟩
    | succ k ih =>
      have hstep := hφ_ssa.2 hx ih.1 hz
      rw [show x + k • x + z = (k + 1) • x + z by rw [succ_nsmul', add_assoc]] at hstep
      refine ⟨by rw [succ_nsmul]; exact CE.add_mem ih.1 hx, ?_⟩
      push_cast; linarith [ih.2]
  by_contra hlt; push Not at hlt
  set d := φ z - φ (x + z)
  have hd : 0 < d := sub_pos.mpr hlt
  let N : ℕ := Nat.floor (φ z / d) + 1
  have hN_lt : φ z < (N : ℝ) * d := (div_lt_iff₀ hd).mp (by simpa [N] using Nat.lt_floor_add_one _)
  have hN := (hiter N).2
  have hnonneg : 0 ≤ φ (N • x + z) := hφ_nonneg _ (CE.add_mem (hiter N).1 hz)
  have hdiff : (N : ℝ) * d = (N : ℝ) * φ z - (N : ℝ) * φ (x + z) := by dsimp [d]; ring
  linarith

/-- **Section 1 composition principle (subadditive)**: if `φ : E → ℝ` is nonnegative and
strongly subadditive on `CE` with `0 ∈ CE`, and `f : ℝ → ℝ` is monotone, concave, and continuous
on `[0, ∞)` with `0 ≤ f 0`, then `f ∘ φ` is strongly subadditive on `CE`. -/
theorem comp_concave_subadditive_isStronglySubadditiveOn {E : Type*}
    [AddCommGroup E] [Module ℝ E] {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    {φ : E → ℝ} (hφ_ssa : IsStronglySubadditiveOn CE φ) (hφ_nonneg : ∀ x ∈ CE, 0 ≤ φ x)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0)) (hf_conc : ConcaveOn ℝ (Ici 0) f)
    (hf_cont : ContinuousOn f (Ici 0)) (hf0 : 0 ≤ f 0) :
    IsStronglySubadditiveOn CE (f ∘ φ) := by
  have hf_ssa : IsStronglySubadditiveOn nonnegConeReal f :=
    (isStronglySubadditiveOn_Ici_zero_iff hf_cont).mpr ⟨hf_conc, hf0⟩
  rw [isStronglySubadditiveOn_iff_zero_nonneg h0]
  refine ⟨hf0.trans (hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hφ_nonneg 0 h0))
    (nonneg_zero_of_isSubadditiveOn hφ_ssa.1 h0)), fun x y z hx hy hz ↦ ?_⟩
  have hxz := monotone_of_isStronglySubadditiveOn_nonneg h0 hφ_ssa hφ_nonneg hx hz
  have hyz := monotone_of_isStronglySubadditiveOn_nonneg h0 hφ_ssa hφ_nonneg hy hz
  have hxyz := hφ_ssa.2 hx hy hz
  set a := φ (x + z) - φ z; set b := φ (y + z) - φ z; set c := φ z
  have ha : 0 ≤ a := sub_nonneg.mpr hxz
  have hb : 0 ≤ b := sub_nonneg.mpr hyz
  have hc : 0 ≤ c := hφ_nonneg z hz
  have h1 := hf_mono (mem_Ici.mpr (hφ_nonneg _ (CE.add_mem (CE.add_mem hx hy) hz)))
    (mem_Ici.mpr (by linarith)) (show φ (x + y + z) ≤ a + b + c by dsimp [a, b, c]; linarith)
  have h2 := hf_ssa.2 (mem_nonnegConeReal.mpr ha) (mem_nonnegConeReal.mpr hb)
    (mem_nonnegConeReal.mpr hc)
  simp only [Function.comp_apply]
  rw [← sub_add_cancel (φ (x + z)) (φ z), ← sub_add_cancel (φ (y + z)) (φ z)]
  dsimp [c] at h2; linarith

/-- **Section 1 positive linear functional composition (concave case)**: on any real vector space
`E` with convex cone `CE` containing `0`, if `ℓ : E →ₗ[ℝ] ℝ` is nonnegative on `CE` and
`f : ℝ → ℝ` is concave and continuous on `[0, ∞)` with `0 ≤ f 0` (without requiring monotonicity
of `f`), then `x ↦ f (ℓ x)` is strongly subadditive on `CE`. -/
theorem comp_concave_posLinear_isStronglySubadditiveOn {E : Type*}
    [AddCommGroup E] [Module ℝ E] {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ x ∈ CE, 0 ≤ ℓ x) {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Ici 0) f) (hf_cont : ContinuousOn f (Ici 0)) (hf0 : 0 ≤ f 0) :
    IsStronglySubadditiveOn CE (fun x : E ↦ f (ℓ x)) := by
  have hf_ssa : IsStronglySubadditiveOn nonnegConeReal f :=
    (isStronglySubadditiveOn_Ici_zero_iff hf_cont).mpr ⟨hf_conc, hf0⟩
  rw [isStronglySubadditiveOn_iff_zero_nonneg h0]
  refine ⟨by simpa [map_zero] using hf0, fun x y z hx hy hz ↦ ?_⟩
  simpa only [map_add] using hf_ssa.2 (mem_nonnegConeReal.mpr (hℓ x hx))
    (mem_nonnegConeReal.mpr (hℓ y hy)) (mem_nonnegConeReal.mpr (hℓ z hz))

/-- **Section 1 positive linear functional composition (convex case)**: on any real vector space
`E` with convex cone `CE` containing `0`, if `ℓ : E →ₗ[ℝ] ℝ` is nonnegative on `CE` and
`f : ℝ → ℝ` is convex and continuous on `[0, ∞)` with `f 0 ≤ 0` (without requiring monotonicity
of `f`), then `x ↦ f (ℓ x)` is strongly superadditive on `CE`. -/
theorem comp_convex_posLinear_isStronglySuperadditiveOn {E : Type*}
    [AddCommGroup E] [Module ℝ E] {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ x ∈ CE, 0 ≤ ℓ x) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Ici 0) f) (hf_cont : ContinuousOn f (Ici 0)) (hf0 : f 0 ≤ 0) :
    IsStronglySuperadditiveOn CE (fun x : E ↦ f (ℓ x)) := by
  have hf_ssup : IsStronglySuperadditiveOn nonnegConeReal f :=
    (isStronglySuperadditiveOn_Ici_zero_iff hf_cont).mpr ⟨hf_conv, hf0⟩
  rw [isStronglySuperadditiveOn_iff_zero_nonpos h0]
  refine ⟨by simpa [map_zero] using hf0, fun x y z hx hy hz ↦ ?_⟩
  simpa only [map_add] using hf_ssup.2 (mem_nonnegConeReal.mpr (hℓ x hx))
    (mem_nonnegConeReal.mpr (hℓ y hy)) (mem_nonnegConeReal.mpr (hℓ z hz))

/-- **Section 1 positive linear functional composition (concave case)**: for `a ∈ ℝ₊ⁿ` and
`f : ℝ → ℝ` concave and continuous on `[0, ∞)` with `0 ≤ f 0` (without requiring monotonicity of
`f`), `x ↦ f (∑ i, x i * a i)` is strongly subadditive on `ℝ₊ⁿ`. -/
theorem comp_concave_inner_isStronglySubadditiveOn {n : ℕ} {a : Fin n → ℝ}
    (ha : a ∈ piNonnegCone n) {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Ici 0) f) (hf_cont : ContinuousOn f (Ici 0)) (hf0 : 0 ≤ f 0) :
    IsStronglySubadditiveOn (piNonnegCone n)
      (fun x : Fin n → ℝ ↦ f (∑ i : Fin n, x i * a i)) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin n, x i * a i
      map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [mul_assoc, Finset.mul_sum] }
  exact comp_concave_posLinear_isStronglySubadditiveOn (zero_mem_piNonnegCone n) L
    (fun x hx ↦ by
      change 0 ≤ ∑ i : Fin n, x i * a i
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (ha i))
    hf_conc hf_cont hf0

/-- **Section 1 positive linear functional composition (convex case)**: for `a ∈ ℝ₊ⁿ` and
`f : ℝ → ℝ` convex and continuous on `[0, ∞)` with `f 0 ≤ 0` (without requiring monotonicity of
`f`), `x ↦ f (∑ i, x i * a i)` is strongly superadditive on `ℝ₊ⁿ`. -/
theorem comp_convex_inner_isStronglySuperadditiveOn {n : ℕ} {a : Fin n → ℝ}
    (ha : a ∈ piNonnegCone n) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Ici 0) f) (hf_cont : ContinuousOn f (Ici 0)) (hf0 : f 0 ≤ 0) :
    IsStronglySuperadditiveOn (piNonnegCone n)
      (fun x : Fin n → ℝ ↦ f (∑ i : Fin n, x i * a i)) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin n, x i * a i
      map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [mul_assoc, Finset.mul_sum] }
  exact comp_convex_posLinear_isStronglySuperadditiveOn (zero_mem_piNonnegCone n) L
    (fun x hx ↦ by
      change 0 ≤ ∑ i : Fin n, x i * a i
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (ha i))
    hf_conv hf_cont hf0

/-- **Section 2 pairwise difference sum (off-diagonal Hessian nonpositivity / submodularity)**:
for `Φ(x) = ∑_{i < j} f_{i,j}(x_i - x_j)` with each `f_{i,j} ∈ C²(ℝ)` convex, all off-diagonal
second-order partial derivatives (`a ≠ b`) are nonpositive everywhere on `ℝⁿ`. (Diagonal second
partial derivatives `a = b` are nonnegative rather than nonpositive, so `Φ` is submodular
without in general being strongly subadditive.) -/
theorem pairDiffSum_offDiag_iteratedFDeriv_nonpos {n : ℕ} (f : Fin n → Fin n → ℝ → ℝ)
    (hfC2 : ∀ i j, ContDiff ℝ 2 (f i j))
    (hfConv : ∀ i j, ConvexOn ℝ univ (f i j))
    (x : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    iteratedFDeriv ℝ 2
      (fun y : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j (y i - y j))
      x ![Pi.single a 1, Pi.single b 1] ≤ 0 := by
  let L : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i j ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hterm_c2 : ∀ i j : Fin n, ContDiff ℝ 2 (f i j ∘ L i j) :=
    fun i j ↦ (hfC2 i j).comp (L i j).contDiff
  have houter := congrFun (iteratedFDeriv_sum (u := Finset.univ)
    (f := fun i y ↦ ∑ j ∈ Finset.Ioi i, (f i j ∘ L i j) y)
    (fun i _ ↦ ContDiff.sum fun j _ ↦ hterm_c2 i j)) x
  have hinner : ∀ i : Fin n,
      iteratedFDeriv ℝ 2 (fun y : Fin n → ℝ ↦ ∑ j ∈ Finset.Ioi i, (f i j ∘ L i j) y) x =
        ∑ j ∈ Finset.Ioi i, iteratedFDeriv ℝ 2 (f i j ∘ L i j) x := fun i ↦ by
    simpa [Finset.sum_apply] using congrFun (iteratedFDeriv_sum (u := Finset.Ioi i)
      (f := fun j ↦ f i j ∘ L i j) (fun j _ ↦ hterm_c2 i j)) x
  change iteratedFDeriv ℝ 2
    (fun y : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (f i j ∘ L i j) y) x _ ≤ 0
  rw [houter]; simp only [Finset.sum_apply, sum_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [hinner i]; simp only [sum_apply]
  refine Finset.sum_nonpos fun j hj ↦ ?_
  rw [iteratedFDeriv_two_comp_clm (L i j) (hfC2 i j)]
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  have hconv_d2 : 0 ≤ deriv (deriv (f i j)) (L i j x) :=
    (monotoneOn_univ.mp ((hfConv i j).monotoneOn_deriv
      (fun z _ ↦ ((hfC2 i j).differentiable (by norm_num)).differentiableAt))).deriv_nonneg
  have hprod_nonpos : L i j (Pi.single a 1) * L i j (Pi.single b 1) ≤ 0 := by
    simp only [L, sub_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
    split_ifs <;> simp_all
  nlinarith

/-- Concrete witness that `Φ(x) = ∑_{i < j} f_{i,j}(x_i - x_j)` with `f_{i,j}` `C²` and convex
need not be strongly subadditive on `ℝ₊ⁿ` because diagonal second derivatives `∂²Φ/∂xᵢ² ≥ 0`
can be strictly positive (`Φ(x₀, x₁) = (x₀ - x₁)²` gives `Δ_{(1,0)} Δ_{(1,0)} Φ(0, 0) = 2 > 0`). -/
theorem pairDiffSum_not_stronglySubadditive :
    ∃ (f : Fin 2 → Fin 2 → ℝ → ℝ),
      (∀ i j, ContDiff ℝ 2 (f i j)) ∧
      (∀ i j, ConvexOn ℝ univ (f i j)) ∧
      (∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, f i j 0) = 0 ∧
      ¬ IsStronglySubadditiveOn (piNonnegCone 2)
        (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, f i j (y i - y j)) := by
  refine ⟨fun _ _ t ↦ t ^ 2, fun _ _ ↦ by fun_prop,
    fun _ _ ↦ Even.convexOn_pow (by decide : Even 2), by simp, fun h ↦ ?_⟩
  have hle := ((isStronglySubadditiveOn_iff_secondDiffOp_nonpos (piNonnegCone 2) _).mp h).2
    (x := (![1, 0] : Fin 2 → ℝ)) (y := (![1, 0] : Fin 2 → ℝ)) (z := (![0, 0] : Fin 2 → ℝ))
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp)
  rw [secondDiffOp_eq] at hle
  have hval : ∀ y : Fin 2 → ℝ,
      (∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, (y i - y j) ^ 2) = (y 0 - y 1) ^ 2 := fun y ↦ by
    rw [Fin.sum_univ_two]
    simp [show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  simp only [hval, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  norm_num at hle

/-- **Section 2 Jensen gap (off-diagonal Hessian nonpositivity / submodularity)**:
for `Ψ(x) = f(∑ i, w i * x i) - ∑ i, w i * f(x i)` with `f ∈ C²(ℝ)` concave and `w i ≥ 0`,
all off-diagonal second-order partial derivatives (`a ≠ b`) are nonpositive everywhere on `ℝⁿ`. -/
theorem jensenGap_offDiag_iteratedFDeriv_nonpos {n : ℕ} {f : ℝ → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfConc : ConcaveOn ℝ univ f) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    iteratedFDeriv ℝ 2
      (fun y : Fin n → ℝ ↦ f (∑ i : Fin n, w i * y i) - ∑ i : Fin n, w i * f (y i))
      x ![Pi.single a 1, Pi.single b 1] ≤ 0 := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin n, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hL_apply : ∀ y : Fin n → ℝ, L y = ∑ i : Fin n, w i * y i := fun y ↦ by
    simp [L, sum_apply, smul_eq_mul]
  let P : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hfun : (fun y : Fin n → ℝ ↦ f (∑ i : Fin n, w i * y i) - ∑ i : Fin n, w i * f (y i)) =
      (f ∘ L) - fun y : Fin n → ℝ ↦ ∑ i : Fin n, (w i • (f ∘ P i)) y := by
    ext y; simp [hL_apply, P, smul_eq_mul]
  have hsum_fderiv :
      iteratedFDeriv ℝ 2 (fun y : Fin n → ℝ ↦ ∑ i : Fin n, (w i • (f ∘ P i)) y) x =
        ∑ i : Fin n, iteratedFDeriv ℝ 2 (w i • (f ∘ P i)) x := by
    simpa [Finset.sum_apply] using congrFun (iteratedFDeriv_sum (u := Finset.univ)
      (f := fun i ↦ w i • (f ∘ P i))
      (fun i _ ↦ contDiff_const.mul (hfC2.comp (P i).contDiff))) x
  rw [hfun, congrFun (iteratedFDeriv_sub (f := f ∘ L)
    (g := fun y : Fin n → ℝ ↦ ∑ i : Fin n, (w i • (f ∘ P i)) y) (hfC2.comp L.contDiff)
    (ContDiff.sum fun i _ ↦ contDiff_const.mul (hfC2.comp (P i).contDiff))) x,
    Pi.sub_apply, hsum_fderiv]
  simp only [sub_apply, sum_apply]
  have hd2_nonpos : deriv (deriv f) (L x) ≤ 0 := by
    have hneg : 0 ≤ deriv (-deriv f) (L x) :=
      (monotoneOn_univ.mp ((hfConc.antitoneOn_deriv
        (fun z _ ↦ (hfC2.differentiable (by norm_num)).differentiableAt)).neg)).deriv_nonneg
        (x := L x)
    have hdg_diff : DifferentiableAt ℝ (deriv f) (L x) :=
      ((contDiff_succ_iff_deriv.mp hfC2).2.2.differentiable one_ne_zero).differentiableAt
    rw [hdg_diff.hasDerivAt.neg.deriv] at hneg; linarith
  have hterm_zero : ∀ i : Fin n,
      iteratedFDeriv ℝ 2 (w i • (f ∘ P i)) x ![Pi.single a 1, Pi.single b 1] = 0 := by
    intro i
    rw [iteratedFDeriv_const_smul_apply (hfC2.comp (P i).contDiff).contDiffAt,
      smul_apply, smul_eq_mul, iteratedFDeriv_two_comp_clm (P i) hfC2]
    simp only [P, ContinuousLinearMap.proj_apply, Pi.single_apply]; split_ifs <;> simp_all
  rw [iteratedFDeriv_two_comp_clm L hfC2]
  simp only [hterm_zero, Finset.sum_const_zero, sub_zero, hL_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hL_apply] at hd2_nonpos
  have hwab : 0 ≤ w a * w b := mul_nonneg (hw a) (hw b)
  nlinarith

/-- Concrete witness that the Jensen gap `Ψ(x) = f(∑ i, w i * x i) - ∑ i, w i * f(x i)` for
concave `f ∈ C²(ℝ)` and `w i ≥ 0` need not be strongly subadditive on `ℝ₊ⁿ` (`f(t) = -t²` and
`w = (1/2, 1/2)` gives `Δ_{(1,0)} Δ_{(1,0)} Ψ(0, 0) = 1/2 > 0`). -/
theorem jensenGap_not_stronglySubadditive :
    ∃ (f : ℝ → ℝ) (w : Fin 2 → ℝ),
      ContDiff ℝ 2 f ∧
      ConcaveOn ℝ univ f ∧
      (∀ i, 0 ≤ w i) ∧
      (∑ i : Fin 2, w i) = 1 ∧
      (f (∑ i : Fin 2, w i * (0 : Fin 2 → ℝ) i) - ∑ i : Fin 2, w i * f ((0 : Fin 2 → ℝ) i)) = 0 ∧
      ¬ IsStronglySubadditiveOn (piNonnegCone 2)
        (fun y : Fin 2 → ℝ ↦ f (∑ i : Fin 2, w i * y i) - ∑ i : Fin 2, w i * f (y i)) := by
  refine ⟨fun t ↦ -t ^ 2, ![1 / 2, 1 / 2], by fun_prop,
    (Even.convexOn_pow (by decide : Even 2)).neg,
    fun i ↦ by fin_cases i <;> simp, by simp [Fin.sum_univ_two]; norm_num, by simp, fun h ↦ ?_⟩
  have hle := ((isStronglySubadditiveOn_iff_secondDiffOp_nonpos (piNonnegCone 2) _).mp h).2
    (x := (![1, 0] : Fin 2 → ℝ)) (y := (![1, 0] : Fin 2 → ℝ)) (z := (![0, 0] : Fin 2 → ℝ))
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp)
  rw [secondDiffOp_eq] at hle; simp [Fin.sum_univ_two] at hle; norm_num at hle

private lemma nonneg_mono_secondDiff_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {CE : ConvexCone ℝ E} {f g : E → ℝ}
    (hf0 : ∀ x ∈ CE, 0 ≤ f x) (hf1 : ∀ ⦃x z : E⦄, x ∈ CE → z ∈ CE → f z ≤ f (x + z))
    (hf2 : ∀ ⦃x y z : E⦄, x ∈ CE → y ∈ CE → z ∈ CE → f (x + z) + f (y + z) ≤ f (x + y + z) + f z)
    (hg0 : ∀ x ∈ CE, 0 ≤ g x) (hg1 : ∀ ⦃x z : E⦄, x ∈ CE → z ∈ CE → g z ≤ g (x + z))
    (hg2 : ∀ ⦃x y z : E⦄, x ∈ CE → y ∈ CE → z ∈ CE →
      g (x + z) + g (y + z) ≤ g (x + y + z) + g z) :
    (∀ x ∈ CE, 0 ≤ f x * g x) ∧
    (∀ ⦃x z : E⦄, x ∈ CE → z ∈ CE → f z * g z ≤ f (x + z) * g (x + z)) ∧
    (∀ ⦃x y z : E⦄, x ∈ CE → y ∈ CE → z ∈ CE →
      f (x + z) * g (x + z) + f (y + z) * g (y + z) ≤
        f (x + y + z) * g (x + y + z) + f z * g z) := by
  refine ⟨fun x hx ↦ mul_nonneg (hf0 x hx) (hg0 x hx),
    fun x z hx hz ↦ mul_le_mul (hf1 hx hz) (hg1 hx hz) (hg0 z hz) (hf0 _ (CE.add_mem hx hz)),
    fun x y z hx hy hz ↦ ?_⟩
  set A := f (x + z) - f z
  set B := f (y + z) - f z
  set C := f (x + y + z) + f z - f (x + z) - f (y + z)
  set A' := g (x + z) - g z
  set B' := g (y + z) - g z
  set C' := g (x + y + z) + g z - g (x + z) - g (y + z)
  have hA : 0 ≤ A := sub_nonneg.mpr (hf1 hx hz)
  have hB : 0 ≤ B := sub_nonneg.mpr (hf1 hy hz)
  have hC : 0 ≤ C := by dsimp [C]; linarith [hf2 hx hy hz]
  have hA' : 0 ≤ A' := sub_nonneg.mpr (hg1 hx hz)
  have hB' : 0 ≤ B' := sub_nonneg.mpr (hg1 hy hz)
  have hC' : 0 ≤ C' := by dsimp [C']; linarith [hg2 hx hy hz]
  have hfz : 0 ≤ f z := hf0 z hz
  have hgz : 0 ≤ g z := hg0 z hz
  have hid : f (x + y + z) * g (x + y + z) + f z * g z -
      (f (x + z) * g (x + z) + f (y + z) * g (y + z)) =
      f z * C' + g z * C + A * B' + B * A' + (A + B) * C' + C * (A' + B' + C') := by
    dsimp [A, B, C, A', B', C']; ring
  have hnn : 0 ≤ f z * C' + g z * C + A * B' + B * A' + (A + B) * C' + C * (A' + B' + C') := by
    positivity
  linarith

private lemma monomial_nonneg_mono_secondDiff {n : ℕ} (d : Fin n →₀ ℕ) :
    (∀ x ∈ piNonnegCone n, 0 ≤ ∏ i : Fin n, x i ^ d i) ∧
    (∀ ⦃x z : Fin n → ℝ⦄, x ∈ piNonnegCone n → z ∈ piNonnegCone n →
      ∏ i : Fin n, z i ^ d i ≤ ∏ i : Fin n, (x + z) i ^ d i) ∧
    (∀ ⦃x y z : Fin n → ℝ⦄, x ∈ piNonnegCone n → y ∈ piNonnegCone n → z ∈ piNonnegCone n →
      ∏ i : Fin n, (x + z) i ^ d i + ∏ i : Fin n, (y + z) i ^ d i ≤
        ∏ i : Fin n, (x + y + z) i ^ d i + ∏ i : Fin n, z i ^ d i) := by
  have hpow : ∀ (i : Fin n) (k : ℕ),
      (∀ x ∈ piNonnegCone n, 0 ≤ x i ^ k) ∧
      (∀ ⦃x z : Fin n → ℝ⦄, x ∈ piNonnegCone n → z ∈ piNonnegCone n →
        z i ^ k ≤ (x + z) i ^ k) ∧
      (∀ ⦃x y z : Fin n → ℝ⦄, x ∈ piNonnegCone n → y ∈ piNonnegCone n → z ∈ piNonnegCone n →
        (x + z) i ^ k + (y + z) i ^ k ≤ (x + y + z) i ^ k + z i ^ k) := by
    intro i k
    induction k with
    | zero => exact ⟨fun _ _ ↦ by norm_num, fun _ _ _ _ ↦ by norm_num,
      fun _ _ _ _ _ _ ↦ by norm_num⟩
    | succ k ih =>
      have hcoord :
          (∀ x ∈ piNonnegCone n, 0 ≤ x i) ∧
          (∀ ⦃x z : Fin n → ℝ⦄, x ∈ piNonnegCone n → z ∈ piNonnegCone n → z i ≤ (x + z) i) ∧
          (∀ ⦃x y z : Fin n → ℝ⦄, x ∈ piNonnegCone n → y ∈ piNonnegCone n → z ∈ piNonnegCone n →
            (x + z) i + (y + z) i ≤ (x + y + z) i + z i) :=
        ⟨fun x hx ↦ hx i, fun x z hx _ ↦ by simp only [Pi.add_apply]; linarith [hx i],
          fun x y z _ _ _ ↦ by simp only [Pi.add_apply]; linarith⟩
      simpa only [pow_succ] using
        nonneg_mono_secondDiff_mul ih.1 ih.2.1 ih.2.2 hcoord.1 hcoord.2.1 hcoord.2.2
  have hprod : ∀ s : Finset (Fin n),
      (∀ x ∈ piNonnegCone n, 0 ≤ ∏ i ∈ s, x i ^ d i) ∧
      (∀ ⦃x z : Fin n → ℝ⦄, x ∈ piNonnegCone n → z ∈ piNonnegCone n →
        ∏ i ∈ s, z i ^ d i ≤ ∏ i ∈ s, (x + z) i ^ d i) ∧
      (∀ ⦃x y z : Fin n → ℝ⦄, x ∈ piNonnegCone n → y ∈ piNonnegCone n → z ∈ piNonnegCone n →
        ∏ i ∈ s, (x + z) i ^ d i + ∏ i ∈ s, (y + z) i ^ d i ≤
          ∏ i ∈ s, (x + y + z) i ^ d i + ∏ i ∈ s, z i ^ d i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ _ ↦ by norm_num, fun _ _ _ _ ↦ by norm_num, fun _ _ _ _ _ _ ↦ by norm_num⟩
    | @insert a s ha ih =>
      have hmul := nonneg_mono_secondDiff_mul (hpow a (d a)).1 (hpow a (d a)).2.1
        (hpow a (d a)).2.2 ih.1 ih.2.1 ih.2.2
      simpa only [Finset.prod_insert ha] using hmul
  exact hprod Finset.univ

/-- **Section 2 polynomial example**: every multivariate polynomial `P : MvPolynomial (Fin n) ℝ`
with nonnegative coefficients and zero constant term defines a strongly superadditive function on
`ℝ₊ⁿ`. -/
theorem mvPolynomial_nonneg_coeffs_isStronglySuperadditiveOn {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ)
    (hcoeff : ∀ d, 0 ≤ P.coeff d) (hconst : P.coeff 0 = 0) :
    IsStronglySuperadditiveOn (piNonnegCone n)
      (fun x : Fin n → ℝ ↦ MvPolynomial.eval x P) := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (zero_mem_piNonnegCone n)]
  refine ⟨?_, fun x y z hx hy hz ↦ ?_⟩
  · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hconst]
  · simp only [MvPolynomial.eval_eq', ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hmon := (monomial_nonneg_mono_secondDiff d).2.2 hx hy hz
    have hc := hcoeff d
    nlinarith

end MultivariateExamples

end Papers.arxiv_2501_13695
