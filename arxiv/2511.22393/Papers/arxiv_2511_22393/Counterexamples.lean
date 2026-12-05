module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Haddad, C. Hugo Jiménez, Rafael
   Villa, "Centroids of sections of convex bodies and Lusternik-Schnirelmann category",
   arXiv:2511.22393 (v1), https://arxiv.org/abs/2511.22393v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2511_22393.Defs
public import Papers.arxiv_2511_22393.SectionVolume

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Concrete Counterexamples for Compiled Statement Discrepancies in `arXiv:2511.22393v1`

This module constructs concrete two-dimensional convex bodies and functions in
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms, verifying every standing and local
assumption alongside the negation of the literal un-repaired statement for the three statement
discrepancies in Julian Haddad, C. Hugo Jiménez, and Rafael Villa, *"Centroids of sections of
convex bodies and Lusternik-Schnirelmann category"* (`arXiv:2511.22393v1`).

## Main declarations

* `unitDisk2`, `unitBasis0Sphere2`, `counterexample_halfspaceVolume_time_deriv_sign`: on the unit
  disk `closedBall 0 1 ⊆ ℝ²` in direction `e₀ = (1, 0)` at `t = 1 / 2`, the halfspace slice volume
  satisfies `0 < V(t, x) < vol₂(K)` and `∂V/∂t (t, x) = -vol₁(K ∩ H_{t, x})`, whereas the unsigned
  derivative `vol₁(K ∩ H_{t, x})` does not hold.
* `unitSquare2`, `constOneSphere`, `not_isSphereC1_cappedVolume_unitSquare2`,
  `counterexample_cappedVolume_not_isSphereC1`: for the symmetric convex body `[-1, 1]² ⊆ ℝ²` and
  constant positive `C^1` function `h ≡ 1` on `S¹`, the capped volume `V_{K, h}` fails to be `C^1`
  on `S¹` when the interior-slice condition `0 < V_{K, h}(v) < vol_n(K)` is omitted.
* `shearedSlab2`, `sectionVolume_shearedSlab2_inter_pos_of_isSupportingHyperplane`,
  `sectionCentroid_shearedSlab2_mem_frontier_unitDisk2_iff`,
  `counterexample_main_theorem_subset_not_interior`: for the origin-symmetric strictly convex unit
  disk `L = closedBall 0 1 ⊆ ℝ²` and origin-symmetric convex body
  `K = {x ∈ ℝ² : |x₀| ≤ 1 ∧ |x₁ - x₀| ≤ 3}` with `L ⊆ K` (where `L ⊈ interior K`), every
  supporting hyperplane `H` of `L` meets `K` in a segment of strictly positive length, yet only the
  single antipodal pair `H = {x : ±x₁ = 1}` satisfies `c(K ∩ H) ∈ ∂L`, so two distinct antipodal
  pairs do not exist.

## Source correspondence

* Section 1 (`main_2.tex`, line 186): sign in the displayed partial
  derivative with respect to `t` of `V(t, x) = vol_n({y ∈ K : ⟪y, x⟫ ≥ t})`, witnessed by
  `counterexample_halfspaceVolume_time_deriv_sign`.
* Section 1 (`main_2.tex`, lines 264–270): interior-slice hypothesis
  `0 < V_{K, h}(v) < vol_n(K)` needed for `C^1` regularity of `V_{K, h}` on `S^{n-1}`, witnessed by
  `counterexample_cappedVolume_not_isSphereC1`.
* Introduction (`main_2.tex`, lines 115–120): strict containment
  `L ⊆ interior K` versus boundary-touching containment `L ⊆ K`, witnessed by
  `counterexample_main_theorem_subset_not_interior`.
-/

public section

open Convex MeasureTheory Metric Set Filter
open TauCeti.PDE (IsSupportingHyperplane)
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2511_22393

/-! ### Two-dimensional coordinate helpers -/

section CoordHelpers

private theorem norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

private theorem abs_coord_le_norm_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    |x 0| ≤ ‖x‖ ∧ |x 1| ≤ ‖x‖ := by
  have hsq := norm_sq_fin2 x
  have h0 : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by rw [sq_abs, hsq]; nlinarith [sq_nonneg (x 1)]
  have h1 : |x 1| ^ 2 ≤ ‖x‖ ^ 2 := by rw [sq_abs, hsq]; nlinarith [sq_nonneg (x 0)]
  exact ⟨(abs_le_of_sq_le_sq' h0 (norm_nonneg x)).2,
    (abs_le_of_sq_le_sq' h1 (norm_nonneg x)).2⟩

private theorem continuous_coord_fin2 (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private theorem abs_combo_le {a b x y B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : |x| ≤ B) (hy : |y| ≤ B) : |a * x + b * y| ≤ B :=
  calc |a * x + b * y|
      ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = B := by rw [← add_mul, hab, one_mul]

private noncomputable def mkSphereFin2 (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![a, b], by
    rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_fin2]
    simp [hab]⟩

end CoordHelpers

/-! ### Unit disk and sign in the time derivative of `halfspaceVolume` -/

section HalfspaceSignCounterexample

/-- The closed unit disk `closedBall 0 1` in `ℝ²`. -/
noncomputable def unitDisk2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall 0 1

/-- Definitional unfolding of `unitDisk2`. -/
theorem unitDisk2_def :
    unitDisk2 = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

/-- Membership in `unitDisk2` characterized by Euclidean norm at most `1`. -/
@[simp, grind =]
theorem mem_unitDisk2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitDisk2 ↔ ‖x‖ ≤ 1 := by
  rw [unitDisk2_def, mem_closedBall_zero_iff]

/-- The closed unit disk `unitDisk2` is a convex body in `ℝ²`. -/
theorem isConvexBody_unitDisk2 : IsConvexBody unitDisk2 := by
  rw [unitDisk2_def]
  exact isConvexBody_closedBall 0 zero_lt_one

/-- The closed unit disk `unitDisk2` is an origin-symmetric convex body in `ℝ²`. -/
theorem isCenteredSymmetricConvexBody_unitDisk2 : IsCenteredSymmetricConvexBody unitDisk2 := by
  rw [unitDisk2_def]
  exact isCenteredSymmetricConvexBody_closedBall zero_lt_one

/-- The closed unit disk `unitDisk2` is a strictly convex body in `ℝ²`. -/
theorem isStrictlyConvexBody_unitDisk2 : IsStrictlyConvexBody unitDisk2 := by
  rw [unitDisk2_def]
  exact isStrictlyConvexBody_closedBall 0 zero_lt_one

/-- A point belongs to `frontier unitDisk2` if and only if its Euclidean norm equals `1`. -/
theorem mem_frontier_unitDisk2_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ frontier unitDisk2 ↔ ‖z‖ = 1 := by
  rw [unitDisk2_def]
  constructor
  · rintro ⟨hz_cl, hz_nint⟩
    rw [isClosed_closedBall.closure_eq, mem_closedBall_zero_iff] at hz_cl
    have hz_ge : ¬ ‖z‖ < 1 := fun hlt ↦
      hz_nint (ball_subset_interior_closedBall (mem_ball_zero_iff.mpr hlt))
    linarith
  · intro hz1
    refine ⟨subset_closure (mem_closedBall_zero_iff.mpr hz1.le), fun hz_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
    let y : EuclideanSpace ℝ (Fin 2) := (1 + ε / 2) • z
    have hy_diff : y - z = (ε / 2) • z := by
      dsimp only [y]
      rw [add_smul, one_smul]
      abel
    have hy_ball : y ∈ ball z ε := by
      rw [mem_ball, dist_eq_norm, hy_diff, norm_smul, Real.norm_of_nonneg (by positivity), hz1,
        mul_one]
      exact half_lt_self hε
    have hy_le : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp (hball hy_ball)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hz1, mul_one] at hy_le
    linarith

/-- The first standard basis vector `(1, 0)` viewed as a point of the unit circle `S¹ ⊆ ℝ²`. -/
noncomputable def unitBasis0Sphere2 : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Definitional unfolding of `unitBasis0Sphere2`. -/
theorem unitBasis0Sphere2_def :
    unitBasis0Sphere2 = ⟨EuclideanSpace.single 0 1, by simp⟩ := by rfl

/-- Coercion of `unitBasis0Sphere2` to `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem coe_unitBasis0Sphere2 :
    (unitBasis0Sphere2 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := by rfl

/-- On the origin-symmetric unit disk `unitDisk2 ⊆ ℝ²` in unit direction `e₀ = (1, 0)` at height
`t = 1 / 2 > 0`, the halfspace slice volume satisfies `0 < V(t, e₀) < vol₂(unitDisk2)` and has
time derivative `-vol₁(unitDisk2 ∩ H_{t, e₀})`, so the unsigned quantity
`vol₁(unitDisk2 ∩ H_{t, e₀})` is not the derivative of `s ↦ V(s, e₀)` at `t`. -/
theorem counterexample_halfspaceVolume_time_deriv_sign :
    IsCenteredSymmetricConvexBody unitDisk2 ∧
      IsConvexBody unitDisk2 ∧
      (0 : ℝ) < 1 / 2 ∧
      0 < halfspaceVolume unitDisk2 (1 / 2) unitBasis0Sphere2 ∧
      halfspaceVolume unitDisk2 (1 / 2) unitBasis0Sphere2 < volume.real unitDisk2 ∧
      HasDerivAt (fun s : ℝ ↦ halfspaceVolume unitDisk2 s unitBasis0Sphere2)
        (-sectionVolume (unitDisk2 ∩ hyperplane (1 / 2) unitBasis0Sphere2)) (1 / 2) ∧
      ¬ HasDerivAt (fun s : ℝ ↦ halfspaceVolume unitDisk2 s unitBasis0Sphere2)
        (sectionVolume (unitDisk2 ∩ hyperplane (1 / 2) unitBasis0Sphere2)) (1 / 2) := by
  have hsymm : IsCenteredSymmetricConvexBody unitDisk2 := isCenteredSymmetricConvexBody_unitDisk2
  have hK : IsConvexBody unitDisk2 := isConvexBody_of_isCenteredSymmetricConvexBody hsymm
  have hx : ‖(unitBasis0Sphere2 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp unitBasis0Sphere2.2
  let z : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (unitBasis0Sphere2 : EuclideanSpace ℝ (Fin 2))
  have hz_int : z ∈ interior unitDisk2 := by
    rw [unitDisk2_def]
    refine ball_subset_interior_closedBall (mem_ball_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hx, mul_one]
    norm_num
  have hz_hyp : z ∈ hyperplane (1 / 2) (unitBasis0Sphere2 : EuclideanSpace ℝ (Fin 2)) := by
    rw [mem_hyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq, hx]
    norm_num
  obtain ⟨hpos, hlt⟩ :=
    (inter_interior_hyperplane_nonempty_iff_of_isConvexBody hK hx).mp ⟨z, hz_int, hz_hyp⟩
  exact ⟨hsymm, hK, by norm_num, hpos, hlt,
    hasDerivAt_halfspaceVolume_left_of_isConvexBody hK hx hpos hlt,
    not_hasDerivAt_halfspaceVolume_left_pos_of_isConvexBody hK hx hpos hlt⟩

end HalfspaceSignCounterexample

/-! ### Unit square and failure of `C^1` regularity without the interior-slice condition -/

section CappedVolumeRegularityCounterexample

/-- The origin-symmetric closed unit square `[-1, 1]²` in `ℝ²`. -/
def unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}

/-- Definitional unfolding of `unitSquare2`. -/
theorem unitSquare2_def :
    unitSquare2 = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by rfl

/-- Coordinatewise characterization of membership in `unitSquare2`. -/
@[simp, grind =]
theorem mem_unitSquare2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare2 ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by rfl

/-- The constant positive function `v ↦ 1` on the unit circle `S¹ ⊆ ℝ²`. -/
def constOneSphere : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
  fun _ ↦ 1

/-- Definitional unfolding of `constOneSphere`. -/
theorem constOneSphere_def :
    constOneSphere = fun _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ) := by rfl

/-- Evaluation of `constOneSphere` at any `v ∈ S¹`. -/
@[simp, grind =]
theorem constOneSphere_apply (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    constOneSphere v = 1 := by rfl

/-- The closed unit square `unitSquare2` is a convex body in `ℝ²`. -/
theorem isConvexBody_unitSquare2 : IsConvexBody unitSquare2 := by
  rw [isConvexBody_iff]
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, ?_, ?_⟩
  · rw [mem_unitSquare2_iff] at hx hy ⊢
    exact ⟨by simpa using abs_combo_le ha hb hab hx.1 hy.1,
      by simpa using abs_combo_le ha hb hab hx.2 hy.2⟩
  · have hclosed : IsClosed unitSquare2 := by
      rw [unitSquare2_def]
      exact (isClosed_le (continuous_coord_fin2 0).abs continuous_const).inter
        (isClosed_le (continuous_coord_fin2 1).abs continuous_const)
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset hclosed
      fun x hx ↦ ?_
    rw [mem_unitSquare2_iff] at hx
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [norm_sq_fin2]
      have h0 : (x 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hx.1, abs_nonneg (x 0)]
      have h1 : (x 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hx.2, abs_nonneg (x 1)]
      linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  · have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ unitSquare2 := fun x hx ↦ by
      rw [mem_ball_zero_iff] at hx
      obtain ⟨h0, h1⟩ := abs_coord_le_norm_fin2 x
      exact mem_unitSquare2_iff.mpr ⟨h0.trans hx.le, h1.trans hx.le⟩
    exact ⟨0, isOpen_ball.subset_interior_iff.mpr hsub (mem_ball_self zero_lt_one)⟩

/-- The closed unit square `unitSquare2` is an origin-symmetric convex body in `ℝ²`. -/
theorem isCenteredSymmetricConvexBody_unitSquare2 :
    IsCenteredSymmetricConvexBody unitSquare2 := by
  rw [isCenteredSymmetricConvexBody_iff_isConvexBody_and_neg_eq]
  refine ⟨isConvexBody_unitSquare2, ?_⟩
  ext x
  simp [Set.mem_neg]

/-- The constant function `constOneSphere` on `S¹` is `C^1`. -/
theorem isSphereC1_constOneSphere : IsSphereC1 constOneSphere := by
  rw [isSphereC1_def]
  exact ⟨univ, fun _ ↦ 1, isOpen_univ, subset_univ _, contDiffOn_const, fun _ ↦ rfl⟩

/-- The constant function `constOneSphere` is strictly positive on `S¹`. -/
theorem constOneSphere_pos (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    0 < constOneSphere v := by
  simp

private theorem volume_rect_fin2 {a₀ b₀ : ℝ} (h₀ : a₀ ≤ b₀) (a₁ b₁ : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let I : Fin 2 → Set ℝ := ![Icc a₀ b₀, Icc a₁ b₁]
  have hpre : {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} =
      e ⁻¹' (univ.pi I) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two]
    rfl
  rw [hpre, hmp.measure_preimage_emb e.measurableEmbedding]
  change Measure.pi (fun _ : Fin 2 ↦ volume) (univ.pi I) =
    ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁))
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp only [I, Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h₀)]

/-- For the origin-symmetric convex body `unitSquare2 = [-1, 1]² ⊆ ℝ²` and the constant positive
`C^1` function `constOneSphere ≡ 1` on `S¹`, `cappedVolume unitSquare2 constOneSphere` is not
`C^1` on `S¹`. -/
theorem not_isSphereC1_cappedVolume_unitSquare2 :
    ¬ IsSphereC1 (cappedVolume unitSquare2 constOneSphere) := by
  intro hf
  rw [isSphereC1_def] at hf
  obtain ⟨U, g, hU_open, hSU, hg_c1, hgf⟩ := hf
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  let e₁ : E := WithLp.toLp 2 ![0, 1]
  let γ : ℝ → E := fun s ↦ e₀ + s • e₁
  let u : ℝ → E := fun s ↦ (Real.sqrt (1 + s ^ 2))⁻¹ • γ s
  have hγ_coord : ∀ s : ℝ, (γ s) 0 = 1 ∧ (γ s) 1 = s := fun s ↦ by
    dsimp only [E, γ, e₀, e₁]
    simp
  have hsqrt_pos : ∀ s : ℝ, 0 < Real.sqrt (1 + s ^ 2) := fun s ↦
    Real.sqrt_pos.mpr (by positivity)
  have hu_mem : ∀ s : ℝ, u s ∈ sphere (0 : E) 1 := fun s ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hnorm_γ : ‖γ s‖ = Real.sqrt (1 + s ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (γ s)), norm_sq_fin2, (hγ_coord s).1, (hγ_coord s).2]
      ring_nf
    rw [hnorm_γ, inv_mul_cancel₀ (hsqrt_pos s).ne']
  have hu0 : u 0 = e₀ := by simp [u, γ]
  have hg_diff : DifferentiableAt ℝ g (u 0) :=
    (hg_c1.differentiableOn one_ne_zero (u 0) (hSU (hu_mem 0))).differentiableAt
      (hU_open.mem_nhds (hSU (hu_mem 0)))
  have hu_diff : DifferentiableAt ℝ u 0 := by
    have hpoly : DifferentiableAt ℝ (fun s : ℝ ↦ 1 + s ^ 2) 0 :=
      (differentiableAt_const (1 : ℝ)).add (differentiableAt_id.pow 2)
    have hsqrt_diff : DifferentiableAt ℝ (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) 0 :=
      (Real.hasDerivAt_sqrt (by norm_num : (1 + (0 : ℝ) ^ 2) ≠ 0)).differentiableAt.comp 0 hpoly
    have hinv_diff : DifferentiableAt ℝ (fun s : ℝ ↦ (Real.sqrt (1 + s ^ 2))⁻¹) 0 :=
      hsqrt_diff.inv (by norm_num)
    have hγ_diff : DifferentiableAt ℝ γ 0 :=
      (differentiableAt_const e₀).add (differentiableAt_id.smul_const e₁)
    exact hinv_diff.smul hγ_diff
  let φ : ℝ → ℝ := fun s ↦ g (u s)
  have hφ_diff : DifferentiableAt ℝ φ 0 := hg_diff.comp 0 hu_diff
  have hφ_eq : ∀ s : ℝ, φ s = halfspaceVolume unitSquare2 1 (u s) := fun s ↦ by
    let v : sphere (0 : E) 1 := ⟨u s, hu_mem s⟩
    change g v = halfspaceVolume unitSquare2 1 (u s)
    rw [hgf v, cappedVolume_def, constOneSphere_apply]
  have hφ_nonneg : ∀ s : ℝ, 0 ≤ φ s := fun s ↦ by
    rw [hφ_eq]; exact halfspaceVolume_nonneg unitSquare2 1 (u s)
  have hφ0 : φ 0 = 0 := by
    rw [hφ_eq 0, hu0, halfspaceVolume_def]
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
      have h1 : e₀ 0 = 0 := by simp [h0]
      simp [e₀] at h1
    obtain ⟨A, hA_eq, -, hcoatom⟩ :=
      (isAffineHyperplane_def (hyperplane 1 e₀)).mp (isAffineHyperplane_hyperplane 1 he₀_ne)
    have hA_ne : A ≠ ⊤ := fun htop ↦ hcoatom.1 (by simp [htop])
    have hvol_hyp : volume (hyperplane 1 e₀) = 0 := by
      rw [← hA_eq]; exact Measure.addHaar_affineSubspace volume A hA_ne
    have hsub : {y ∈ unitSquare2 | 1 ≤ ⟪y, e₀⟫} ⊆ hyperplane 1 e₀ := fun y ⟨hy_sq, hy_ge⟩ ↦ by
      rw [mem_unitSquare2_iff] at hy_sq
      rw [inner_fin2] at hy_ge
      simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
        add_zero] at hy_ge
      rw [mem_hyperplane_iff, inner_fin2]
      simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
      exact le_antisymm (abs_le.mp hy_sq.1).2 hy_ge
    have hvol_zero : volume {y ∈ unitSquare2 | 1 ≤ ⟪y, e₀⟫} = 0 :=
      measure_mono_null hsub hvol_hyp
    rw [measureReal_def, hvol_zero, ENNReal.toReal_zero]
  have hmin : IsLocalMin φ 0 := Eventually.of_forall fun s ↦ by rw [hφ0]; exact hφ_nonneg s
  have hderiv0 : HasDerivAt φ 0 0 := by
    have hd := hφ_diff.hasDerivAt
    rwa [hmin.deriv_eq_zero] at hd
  have hφ_lower : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), s / 16 ≤ φ s := by
    rintro s ⟨hs_pos, hs_lt⟩
    let R : Set E := {y : E | y 0 ∈ Icc (1 - s / 4) 1 ∧ y 1 ∈ Icc (3 / 4) 1}
    have hR_sub : R ⊆ {y ∈ unitSquare2 | 1 ≤ ⟪y, u s⟫} := by
      rintro y ⟨⟨hy0_lo, hy0_hi⟩, ⟨hy1_lo, hy1_hi⟩⟩
      refine ⟨mem_unitSquare2_iff.mpr ⟨abs_le.mpr ⟨by linarith, hy0_hi⟩,
        abs_le.mpr ⟨by linarith, hy1_hi⟩⟩, ?_⟩
      change 1 ≤ ⟪y, (Real.sqrt (1 + s ^ 2))⁻¹ • γ s⟫
      rw [inner_smul_right, inner_fin2, (hγ_coord s).1, (hγ_coord s).2, mul_one]
      have hlin : 1 + s / 2 ≤ y 0 + y 1 * s := by
        linarith [mul_le_mul_of_nonneg_right hy1_lo hs_pos.le]
      have hsqrt_le : Real.sqrt (1 + s ^ 2) ≤ y 0 + y 1 * s :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      exact (le_inv_mul_iff₀ (hsqrt_pos s)).mpr (by linarith)
    have hR_vol : volume R = ENNReal.ofReal (s / 16) := by
      rw [volume_rect_fin2 (by linarith)]
      congr 1; ring
    have hslice_fin : volume {y ∈ unitSquare2 | 1 ≤ ⟪y, u s⟫} ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono (sep_subset unitSquare2 _))
        isConvexBody_unitSquare2.volume_ne_top.lt_top).ne
    have hle := ENNReal.toReal_mono hslice_fin (measure_mono hR_sub)
    rw [hR_vol, ENNReal.toReal_ofReal (by positivity)] at hle
    rwa [hφ_eq s, halfspaceVolume_def]
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 4)⁻¹
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim0 : Tendsto (fun k : ℕ ↦ ‖a k - 0‖⁻¹ * ‖φ (a k) - φ 0 - (a k - 0) • (0 : ℝ)‖)
      atTop (𝓝 0) :=
    (hasDerivAt_iff_tendsto.mp hderiv0).comp ha_tendsto
  have hge : ∀ k : ℕ, (1 / 16 : ℝ) ≤
      ‖a k - 0‖⁻¹ * ‖φ (a k) - φ 0 - (a k - 0) • (0 : ℝ)‖ := fun k ↦ by
    have hak_pos : 0 < a k := by positivity
    have hak_lt : a k < 1 / 2 := by
      dsimp only [a]
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hφ_ak : a k / 16 ≤ φ (a k) := hφ_lower (a k) ⟨hak_pos, hak_lt⟩
    rw [sub_zero, smul_zero, sub_zero, hφ0, sub_zero, Real.norm_of_nonneg hak_pos.le,
      Real.norm_of_nonneg (hφ_nonneg (a k))]
    calc (1 / 16 : ℝ)
        = (a k)⁻¹ * (a k / 16) := by field_simp
      _ ≤ (a k)⁻¹ * φ (a k) := mul_le_mul_of_nonneg_left hφ_ak (inv_nonneg.mpr hak_pos.le)
  have hbad : (1 / 16 : ℝ) ≤ 0 := ge_of_tendsto hlim0 (Eventually.of_forall hge)
  linarith

/-- Concrete counterexample showing that for the origin-symmetric convex body
`unitSquare2 = [-1, 1]² ⊆ ℝ²` and the constant positive `C^1` function `constOneSphere ≡ 1` on
`S¹`, every literal hypothesis holds while `cappedVolume unitSquare2 constOneSphere` fails to be
`C^1` on `S¹` without the interior-slice condition `0 < V_{K, h}(v) < vol_n(K)`. -/
theorem counterexample_cappedVolume_not_isSphereC1 :
    IsCenteredSymmetricConvexBody unitSquare2 ∧
      IsConvexBody unitSquare2 ∧
      IsSphereC1 constOneSphere ∧
      (∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < constOneSphere v) ∧
      ¬ IsSphereC1 (cappedVolume unitSquare2 constOneSphere) :=
  ⟨isCenteredSymmetricConvexBody_unitSquare2, isConvexBody_unitSquare2,
    isSphereC1_constOneSphere, constOneSphere_pos, not_isSphereC1_cappedVolume_unitSquare2⟩

end CappedVolumeRegularityCounterexample

/-! ### Sheared slab and `L ⊆ K` versus `L ⊆ interior K` in the main theorem -/

section MainTheoremCounterexample

/-- The origin-symmetric sheared parallelogram `{x ∈ ℝ² : |x₀| ≤ 1 ∧ |x₁ - x₀| ≤ 3}`. -/
def shearedSlab2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ 1 ∧ |x 1 - x 0| ≤ 3}

/-- Definitional unfolding of `shearedSlab2`. -/
theorem shearedSlab2_def :
    shearedSlab2 = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1 - x 0| ≤ 3} := by rfl

/-- Characterization of membership in `shearedSlab2`. -/
@[simp, grind =]
theorem mem_shearedSlab2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shearedSlab2 ↔ |x 0| ≤ 1 ∧ |x 1 - x 0| ≤ 3 := by rfl

/-- The closed unit disk `unitDisk2` is contained in `shearedSlab2`. -/
theorem unitDisk2_subset_shearedSlab2 : unitDisk2 ⊆ shearedSlab2 := fun x hx ↦ by
  rw [mem_unitDisk2_iff] at hx
  obtain ⟨h0, h1⟩ := abs_coord_le_norm_fin2 x
  refine mem_shearedSlab2_iff.mpr ⟨h0.trans hx, ?_⟩
  calc |x 1 - x 0|
      ≤ |x 1| + |x 0| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (h1.trans hx) (h0.trans hx)
    _ ≤ 3 := by norm_num

/-- The closed unit disk `unitDisk2` is not contained in `interior shearedSlab2`, since they touch
along the vertical boundary points `(±1, 0)`. -/
theorem not_unitDisk2_subset_interior_shearedSlab2 :
    ¬ (unitDisk2 ⊆ interior shearedSlab2) := by
  intro hsub
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hp_norm : ‖p‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg p), norm_sq_fin2]; simp [p]
  have hp_disk : p ∈ unitDisk2 := mem_unitDisk2_iff.mpr hp_norm.le
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hsub hp_disk))
  let q : EuclideanSpace ℝ (Fin 2) := (1 + ε / 2) • p
  have hq_diff : q - p = (ε / 2) • p := by
    dsimp only [q]
    rw [add_smul, one_smul]
    abel
  have hq_ball : q ∈ ball p ε := by
    rw [mem_ball, dist_eq_norm, hq_diff, norm_smul, Real.norm_of_nonneg (by positivity),
      hp_norm, mul_one]
    exact half_lt_self hε
  have hq_mem : |q 0| ≤ 1 := (mem_shearedSlab2_iff.mp (hball hq_ball)).1
  have hq0 : q 0 = 1 + ε / 2 := by simp [q, p]
  rw [hq0, abs_of_nonneg (by positivity)] at hq_mem
  linarith

/-- The sheared parallelogram `shearedSlab2` is a convex body in `ℝ²`. -/
theorem isConvexBody_shearedSlab2 : IsConvexBody shearedSlab2 := by
  rw [isConvexBody_iff]
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, ?_, ?_⟩
  · rw [mem_shearedSlab2_iff] at hx hy ⊢
    refine ⟨by simpa using abs_combo_le ha hb hab hx.1 hy.1, ?_⟩
    have hlin : (a • x + b • y) 1 - (a • x + b • y) 0 =
        a * (x 1 - x 0) + b * (y 1 - y 0) := by simp; ring
    rw [hlin]
    exact abs_combo_le ha hb hab hx.2 hy.2
  · have hclosed : IsClosed shearedSlab2 := by
      rw [shearedSlab2_def]
      exact (isClosed_le (continuous_coord_fin2 0).abs continuous_const).inter
        (isClosed_le ((continuous_coord_fin2 1).sub (continuous_coord_fin2 0)).abs
          continuous_const)
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5).of_isClosed_subset hclosed
      fun x hx ↦ ?_
    rw [mem_shearedSlab2_iff] at hx
    rw [mem_closedBall_zero_iff]
    have hx1 : |x 1| ≤ 4 := by
      calc |x 1| = |(x 1 - x 0) + x 0| := by ring_nf
        _ ≤ |x 1 - x 0| + |x 0| := abs_add_le _ _
        _ ≤ 3 + 1 := add_le_add hx.2 hx.1
        _ = 4 := by norm_num
    have hsq : ‖x‖ ^ 2 ≤ (5 : ℝ) ^ 2 := by
      rw [norm_sq_fin2]
      have h0 : (x 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hx.1, abs_nonneg (x 0)]
      have h1 : (x 1) ^ 2 ≤ 16 := by rw [← sq_abs]; nlinarith [hx1, abs_nonneg (x 1)]
      linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  · exact isConvexBody_unitDisk2.nonempty_interior.mono
      (interior_mono unitDisk2_subset_shearedSlab2)

/-- The sheared parallelogram `shearedSlab2` is an origin-symmetric convex body in `ℝ²`. -/
theorem isCenteredSymmetricConvexBody_shearedSlab2 :
    IsCenteredSymmetricConvexBody shearedSlab2 := by
  rw [isCenteredSymmetricConvexBody_iff_isConvexBody_and_neg_eq]
  refine ⟨isConvexBody_shearedSlab2, ?_⟩
  ext x
  simp only [Set.mem_neg, mem_shearedSlab2_iff, PiLp.neg_apply, abs_neg]
  rw [show -x 1 - -x 0 = -(x 1 - x 0) by ring, abs_neg]

private def rot90Fin2 (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-u 1, u 0]

private theorem rot90Fin2_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    rot90Fin2 u 0 = -u 1 := rfl

private theorem rot90Fin2_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    rot90Fin2 u 1 = u 0 := rfl

private theorem norm_rot90Fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖rot90Fin2 u‖ = ‖u‖ := by
  have hsq : ‖rot90Fin2 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_fin2, norm_sq_fin2, rot90Fin2_apply_zero, rot90Fin2_apply_one]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem inner_rot90Fin2_self (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, rot90Fin2 u⟫ = 0 := by
  rw [inner_fin2, rot90Fin2_apply_zero, rot90Fin2_apply_one]
  ring

private def perpUnitFin2 (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (ℝ ∙ (v : EuclideanSpace ℝ (Fin 2)))ᗮ :=
  ⟨rot90Fin2 v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_rot90Fin2_self v)⟩

private theorem norm_perpUnitFin2 (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖perpUnitFin2 v‖ = 1 := by
  change ‖rot90Fin2 v‖ = 1
  exact (norm_rot90Fin2 v).trans (mem_sphere_zero_iff_norm.mp v.2)

private noncomputable def perpIsoFin2 (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ℝ ≃ₗᵢ[ℝ] (ℝ ∙ (v : EuclideanSpace ℝ (Fin 2)))ᗮ where
  toLinearMap :=
    { toFun := fun s ↦ s • perpUnitFin2 v
      map_add' := fun s t ↦ add_smul s t (perpUnitFin2 v)
      map_smul' := fun c s ↦ by simp [mul_smul] }
  invFun u := ⟪rot90Fin2 v, (u : EuclideanSpace ℝ (Fin 2))⟫
  left_inv s := by
    change ⟪rot90Fin2 v, s • rot90Fin2 v⟫ = s
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_rot90Fin2,
      mem_sphere_zero_iff_norm.mp v.2]
    ring
  right_inv u := by
    apply Subtype.ext
    change ⟪rot90Fin2 v, (u : EuclideanSpace ℝ (Fin 2))⟫ • rot90Fin2 v =
      (u : EuclideanSpace ℝ (Fin 2))
    have hv_sq : ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        ((v : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
      rw [← norm_sq_fin2, mem_sphere_zero_iff_norm.mp v.2, one_pow]
    have hu_orth : (v : EuclideanSpace ℝ (Fin 2)) 0 * (u : EuclideanSpace ℝ (Fin 2)) 0 +
        (v : EuclideanSpace ℝ (Fin 2)) 1 * (u : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
      rwa [inner_fin2] at h
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, inner_fin2, rot90Fin2_apply_zero,
        rot90Fin2_apply_one]
      have hsub : (v : EuclideanSpace ℝ (Fin 2)) 1 * (u : EuclideanSpace ℝ (Fin 2)) 1 =
          -((v : EuclideanSpace ℝ (Fin 2)) 0 * (u : EuclideanSpace ℝ (Fin 2)) 0) := by linarith
      calc (-(v : EuclideanSpace ℝ (Fin 2)) 1 * (u : EuclideanSpace ℝ (Fin 2)) 0 +
              (v : EuclideanSpace ℝ (Fin 2)) 0 * (u : EuclideanSpace ℝ (Fin 2)) 1) *
            -(v : EuclideanSpace ℝ (Fin 2)) 1
          = ((v : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 * (u : EuclideanSpace ℝ (Fin 2)) 0 -
              (v : EuclideanSpace ℝ (Fin 2)) 0 *
                ((v : EuclideanSpace ℝ (Fin 2)) 1 * (u : EuclideanSpace ℝ (Fin 2)) 1) := by ring
        _ = (((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((v : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) *
              (u : EuclideanSpace ℝ (Fin 2)) 0 := by rw [hsub]; ring
        _ = (u : EuclideanSpace ℝ (Fin 2)) 0 := by rw [hv_sq, one_mul]
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, inner_fin2, rot90Fin2_apply_zero,
        rot90Fin2_apply_one]
      have hsub : (v : EuclideanSpace ℝ (Fin 2)) 0 * (u : EuclideanSpace ℝ (Fin 2)) 0 =
          -((v : EuclideanSpace ℝ (Fin 2)) 1 * (u : EuclideanSpace ℝ (Fin 2)) 1) := by linarith
      calc (-(v : EuclideanSpace ℝ (Fin 2)) 1 * (u : EuclideanSpace ℝ (Fin 2)) 0 +
              (v : EuclideanSpace ℝ (Fin 2)) 0 * (u : EuclideanSpace ℝ (Fin 2)) 1) *
            (v : EuclideanSpace ℝ (Fin 2)) 0
          = -(v : EuclideanSpace ℝ (Fin 2)) 1 *
              ((v : EuclideanSpace ℝ (Fin 2)) 0 * (u : EuclideanSpace ℝ (Fin 2)) 0) +
              ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 * (u : EuclideanSpace ℝ (Fin 2)) 1 := by ring
        _ = (((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((v : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) *
              (u : EuclideanSpace ℝ (Fin 2)) 1 := by rw [hsub]; ring
        _ = (u : EuclideanSpace ℝ (Fin 2)) 1 := by rw [hv_sq, one_mul]
  norm_map' s := by
    change ‖s • perpUnitFin2 v‖ = ‖s‖
    rw [norm_smul, norm_perpUnitFin2, mul_one]

private def slabSliceSet (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : Set ℝ :=
  {s : ℝ | (v : EuclideanSpace ℝ (Fin 2)) + s • rot90Fin2 v ∈ shearedSlab2}

private theorem mem_slabSliceSet_iff {v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} {s : ℝ} :
    s ∈ slabSliceSet v ↔
      |(v : EuclideanSpace ℝ (Fin 2)) 0 - s * (v : EuclideanSpace ℝ (Fin 2)) 1| ≤ 1 ∧
      |((v : EuclideanSpace ℝ (Fin 2)) 1 - (v : EuclideanSpace ℝ (Fin 2)) 0) +
        s * ((v : EuclideanSpace ℝ (Fin 2)) 0 + (v : EuclideanSpace ℝ (Fin 2)) 1)| ≤ 3 := by
  simp only [slabSliceSet, mem_ofPred_eq, mem_shearedSlab2_iff, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, rot90Fin2_apply_zero, rot90Fin2_apply_one]
  rw [show (v : EuclideanSpace ℝ (Fin 2)) 0 + s * -(v : EuclideanSpace ℝ (Fin 2)) 1 =
      (v : EuclideanSpace ℝ (Fin 2)) 0 - s * (v : EuclideanSpace ℝ (Fin 2)) 1 by ring,
    show (v : EuclideanSpace ℝ (Fin 2)) 1 + s * (v : EuclideanSpace ℝ (Fin 2)) 0 -
      ((v : EuclideanSpace ℝ (Fin 2)) 0 - s * (v : EuclideanSpace ℝ (Fin 2)) 1) =
      ((v : EuclideanSpace ℝ (Fin 2)) 1 - (v : EuclideanSpace ℝ (Fin 2)) 0) +
        s * ((v : EuclideanSpace ℝ (Fin 2)) 0 + (v : EuclideanSpace ℝ (Fin 2)) 1) by ring]

private theorem slabSliceSet_neg (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    slabSliceSet (-v) = slabSliceSet v := by
  ext s
  rw [mem_slabSliceSet_iff, mem_slabSliceSet_iff]
  have hc0 : ((-v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2)) 0 =
      -((v : EuclideanSpace ℝ (Fin 2)) 0) := rfl
  have hc1 : ((-v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2)) 1 =
      -((v : EuclideanSpace ℝ (Fin 2)) 1) := rfl
  rw [hc0, hc1,
    show -((v : EuclideanSpace ℝ (Fin 2)) 0) - s * -((v : EuclideanSpace ℝ (Fin 2)) 1) =
      -((v : EuclideanSpace ℝ (Fin 2)) 0 - s * (v : EuclideanSpace ℝ (Fin 2)) 1) by ring,
    show (-((v : EuclideanSpace ℝ (Fin 2)) 1) - -((v : EuclideanSpace ℝ (Fin 2)) 0)) +
      s * (-((v : EuclideanSpace ℝ (Fin 2)) 0) + -((v : EuclideanSpace ℝ (Fin 2)) 1)) =
      -(((v : EuclideanSpace ℝ (Fin 2)) 1 - (v : EuclideanSpace ℝ (Fin 2)) 0) +
        s * ((v : EuclideanSpace ℝ (Fin 2)) 0 + (v : EuclideanSpace ℝ (Fin 2)) 1)) by ring,
    abs_neg, abs_neg]

private theorem exists_ball_subset_slabSliceSet
    {v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} {s₀ : ℝ}
    (hc1 : |(v : EuclideanSpace ℝ (Fin 2)) 0 - s₀ * (v : EuclideanSpace ℝ (Fin 2)) 1| < 1)
    (hc2 : |((v : EuclideanSpace ℝ (Fin 2)) 1 - (v : EuclideanSpace ℝ (Fin 2)) 0) +
      s₀ * ((v : EuclideanSpace ℝ (Fin 2)) 0 + (v : EuclideanSpace ℝ (Fin 2)) 1)| < 3) :
    ∃ ε > 0, ball s₀ ε ⊆ slabSliceSet v := by
  let U : Set ℝ :=
    {s : ℝ | |(v : EuclideanSpace ℝ (Fin 2)) 0 - s * (v : EuclideanSpace ℝ (Fin 2)) 1| < 1 ∧
      |((v : EuclideanSpace ℝ (Fin 2)) 1 - (v : EuclideanSpace ℝ (Fin 2)) 0) +
        s * ((v : EuclideanSpace ℝ (Fin 2)) 0 + (v : EuclideanSpace ℝ (Fin 2)) 1)| < 3}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const.sub (continuous_id.mul continuous_const)).abs
      continuous_const).inter
      (isOpen_lt (continuous_const.add (continuous_id.mul continuous_const)).abs continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds ⟨hc1, hc2⟩)
  exact ⟨ε, hε, fun s hs ↦ mem_slabSliceSet_iff.mpr ⟨(hball hs).1.le, (hball hs).2.le⟩⟩

private theorem slabSliceSet_eq_Icc_and_lt (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    slabSliceSet v = Icc (sInf (slabSliceSet v)) (sSup (slabSliceSet v)) ∧
      sInf (slabSliceSet v) < sSup (slabSliceSet v) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hv_norm : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hclosed : IsClosed (slabSliceSet v) :=
    isConvexBody_shearedSlab2.isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const))
  have hbdd : Bornology.IsBounded (slabSliceSet v) := by
    refine (isBounded_Icc (-5 : ℝ) 5).subset fun s hs ↦ ?_
    rw [slabSliceSet, mem_ofPred_eq, mem_shearedSlab2_iff] at hs
    have hz1 : |((v : E) + s • rot90Fin2 v) 1| ≤ 4 := by
      calc |((v : E) + s • rot90Fin2 v) 1|
          = |(((v : E) + s • rot90Fin2 v) 1 - ((v : E) + s • rot90Fin2 v) 0) +
              ((v : E) + s • rot90Fin2 v) 0| := by ring_nf
        _ ≤ _ + _ := abs_add_le _ _
        _ ≤ 3 + 1 := add_le_add hs.2 hs.1
        _ = 4 := by norm_num
    have hpyth : ‖(v : E) + s • rot90Fin2 v‖ ^ 2 = 1 + s ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, inner_rot90Fin2_self, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_rot90Fin2, hv_norm]
      ring
    have htot : ‖(v : E) + s • rot90Fin2 v‖ ^ 2 ≤ 17 := by
      rw [norm_sq_fin2]
      have h0 : (((v : E) + s • rot90Fin2 v) 0) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [hs.1, abs_nonneg (((v : E) + s • rot90Fin2 v) 0)]
      have h1 : (((v : E) + s • rot90Fin2 v) 1) ^ 2 ≤ 16 := by
        rw [← sq_abs]; nlinarith [hz1, abs_nonneg (((v : E) + s • rot90Fin2 v) 1)]
      linarith
    have hs_sq : s ^ 2 ≤ (5 : ℝ) ^ 2 := by linarith
    exact abs_le_of_sq_le_sq' hs_sq (by positivity)
  have hcmp : IsCompact (slabSliceSet v) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  have hconv : Convex ℝ (slabSliceSet v) := fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ by
    have hcomb : (v : E) + (a * s₁ + b * s₂) • rot90Fin2 v =
        a • ((v : E) + s₁ • rot90Fin2 v) + b • ((v : E) + s₂ • rot90Fin2 v) := by
      calc (v : E) + (a * s₁ + b * s₂) • rot90Fin2 v
          = (a + b) • (v : E) + (a * s₁ + b * s₂) • rot90Fin2 v := by rw [hab, one_smul]
        _ = a • ((v : E) + s₁ • rot90Fin2 v) + b • ((v : E) + s₂ • rot90Fin2 v) := by
              rw [add_smul, add_smul, mul_smul, mul_smul, smul_add, smul_add]; abel
    change (v : E) + (a * s₁ + b * s₂) • rot90Fin2 v ∈ shearedSlab2
    rw [hcomb]
    exact isConvexBody_shearedSlab2.convex hs₁ hs₂ ha hb hab
  have h0_mem : (0 : ℝ) ∈ slabSliceSet v := by
    change (v : E) + (0 : ℝ) • rot90Fin2 v ∈ shearedSlab2
    rw [zero_smul, add_zero]
    exact unitDisk2_subset_shearedSlab2 (mem_unitDisk2_iff.mpr hv_norm.le)
  have hJ_eq : slabSliceSet v = Icc (sInf (slabSliceSet v)) (sSup (slabSliceSet v)) :=
    Subset.antisymm (fun s hs ↦ ⟨csInf_le hcmp.bddBelow hs, le_csSup hcmp.bddAbove hs⟩)
      (hconv.ordConnected.out (hcmp.sInf_mem ⟨0, h0_mem⟩) (hcmp.sSup_mem ⟨0, h0_mem⟩))
  refine ⟨hJ_eq, ?_⟩
  obtain ⟨hv0_le, hv1_le⟩ := abs_coord_le_norm_fin2 (v : E)
  rw [hv_norm] at hv0_le hv1_le
  rcases lt_or_eq_of_le hv0_le with hv0_lt | hv0_eq
  · have hc2 : |((v : E) 1 - (v : E) 0) + 0 * ((v : E) 0 + (v : E) 1)| < 3 := by
      rw [ zero_mul, add_zero]
      exact (abs_sub _ _).trans_lt (by linarith)
    obtain ⟨ε, hε, hball⟩ :=
      exists_ball_subset_slabSliceSet (by simpa using hv0_lt) hc2
    have hε_mem : ε / 2 ∈ slabSliceSet v := hball <| by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    exact (csInf_le hcmp.bddBelow h0_mem).trans_lt
      ((half_pos hε).trans_le (le_csSup hcmp.bddAbove hε_mem))
  · have hv1_zero : (v : E) 1 = 0 := by
      have hsq := norm_sq_fin2 (v : E)
      rw [hv_norm, ← sq_abs ((v : E) 0), hv0_eq] at hsq
      nlinarith
    have h1_mem : (1 : ℝ) ∈ slabSliceSet v := by
      rw [mem_slabSliceSet_iff, hv1_zero]
      simp [hv0_eq]
    exact (csInf_le hcmp.bddBelow h0_mem).trans_lt
      (zero_lt_one.trans_le (le_csSup hcmp.bddAbove h1_mem))

private theorem setIntegral_id_Icc {a b : ℝ} (hab : a ≤ b) :
    ∫ s in Icc a b, s = (b - a) * ((a + b) / 2) := by
  let m : ℝ := (a + b) / 2
  let ρ : ℝ → ℝ := fun s ↦ (a + b) - s
  have hmp : MeasurePreserving ρ volume volume :=
    Measure.measurePreserving_sub_left volume (a + b)
  have hemb : MeasurableEmbedding ρ := by
    have hfun : ρ = ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (a + b))) := by
      funext s; simp [ρ, sub_eq_add_neg]
    rw [hfun]
    exact ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (a + b))).measurableEmbedding
  have hpre : ρ ⁻¹' Icc a b = Icc a b := by
    ext s
    simp only [ρ, mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hrefl := hmp.setIntegral_preimage_emb hemb (fun t : ℝ ↦ t - m) (Icc a b)
  rw [hpre] at hrefl
  have hfun : (fun s : ℝ ↦ ρ s - m) = fun s : ℝ ↦ -(s - m) := by
    funext s; dsimp [ρ, m]; ring
  simp_rw [hfun] at hrefl
  rw [integral_neg] at hrefl
  have hsub_zero : ∫ s in Icc a b, (s - m) = 0 := by linarith
  have hint_sub : IntegrableOn (fun s : ℝ ↦ s - m) (Icc a b) volume :=
    (continuous_id.sub continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hint_const : IntegrableOn (fun _ : ℝ ↦ m) (Icc a b) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hsplit : (fun s : ℝ ↦ s) = fun s : ℝ ↦ (s - m) + m := by funext s; ring
  rw [hsplit, integral_add hint_sub hint_const, hsub_zero, zero_add, setIntegral_const,
    smul_eq_mul, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem sectionVolume_and_centroid_shearedSlab2
    (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sectionVolume (shearedSlab2 ∩ hyperplane 1 (v : EuclideanSpace ℝ (Fin 2))) =
        sSup (slabSliceSet v) - sInf (slabSliceSet v) ∧
      sectionCentroid shearedSlab2 (hyperplane 1 (v : EuclideanSpace ℝ (Fin 2))) =
        (v : EuclideanSpace ℝ (Fin 2)) +
          ((sInf (slabSliceSet v) + sSup (slabSliceSet v)) / 2) • rot90Fin2 v := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  obtain ⟨hJ_eq, hab_lt⟩ := slabSliceSet_eq_Icc_and_lt v
  set a : ℝ := sInf (slabSliceSet v)
  set b : ℝ := sSup (slabSliceSet v)
  let φ := perpIsoFin2 v
  have hmp : MeasurePreserving φ volume volume := φ.measurePreserving
  have hemb : MeasurableEmbedding φ := φ.toHomeomorph.measurableEmbedding
  let U : Set (ℝ ∙ (v : E))ᗮ := {u : (ℝ ∙ (v : E))ᗮ | (u : E) + (1 : ℝ) • (v : E) ∈ shearedSlab2}
  have hφ_eq : ∀ s : ℝ, ((φ s : (ℝ ∙ (v : E))ᗮ) : E) + (1 : ℝ) • (v : E) =
      (v : E) + s • rot90Fin2 v := fun s ↦ by
    change s • rot90Fin2 v + (1 : ℝ) • (v : E) = (v : E) + s • rot90Fin2 v
    rw [one_smul, add_comm]
  have hpre : φ ⁻¹' U = slabSliceSet v := by
    ext s
    change ((φ s : (ℝ ∙ (v : E))ᗮ) : E) + (1 : ℝ) • (v : E) ∈ shearedSlab2 ↔
      (v : E) + s • rot90Fin2 v ∈ shearedSlab2
    rw [hφ_eq s]
  have hvol : sectionVolume (shearedSlab2 ∩ hyperplane 1 (v : E)) = b - a := by
    rw [sectionVolume_inter_hyperplane_eq shearedSlab2 1 hv]
    change volume.real U = b - a
    rw [measureReal_def, ← hmp.measure_preimage_emb hemb U, hpre, hJ_eq, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab_lt.le)]
  refine ⟨hvol, ?_⟩
  have hint_eq : ∫ z in shearedSlab2 ∩ hyperplane 1 (v : E), z ∂μHE[2 - 1] =
      (b - a) • (v : E) + ((b - a) * ((a + b) / 2)) • rot90Fin2 v := by
    rw [setIntegral_inter_hyperplane_eq shearedSlab2 1 hv (fun z ↦ z)]
    change ∫ u in U, ((u : E) + (1 : ℝ) • (v : E)) = _
    rw [← hmp.setIntegral_preimage_emb hemb
        (fun u : (ℝ ∙ (v : E))ᗮ ↦ (u : E) + (1 : ℝ) • (v : E)) U, hpre, hJ_eq]
    simp_rw [hφ_eq]
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (v : E)) (Icc a b) volume :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    have hint2 : IntegrableOn (fun s : ℝ ↦ s • rot90Fin2 v) (Icc a b) volume :=
      (continuous_id.smul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_add hint1 hint2, setIntegral_const, integral_smul_const,
      setIntegral_id_Icc hab_lt.le, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab_lt.le), mul_smul]
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab_lt.ne'
  rw [sectionCentroid_def, hvol, hint_eq, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ hba_ne, one_smul, inv_mul_cancel_left₀ hba_ne]

/-- Every supporting hyperplane `H` of `unitDisk2` intersects `shearedSlab2` in a one-dimensional
segment of strictly positive length, ensuring `sectionCentroid shearedSlab2 H` is never a division
by zero. -/
theorem sectionVolume_shearedSlab2_inter_pos_of_isSupportingHyperplane
    {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : IsSupportingHyperplane unitDisk2 H) :
    0 < sectionVolume (shearedSlab2 ∩ H) := by
  obtain ⟨v, rfl⟩ := (isSupportingHyperplane_iff_exists_sphere isConvexBody_unitDisk2).mp hH
  have hsup : supportFun unitDisk2 (v : EuclideanSpace ℝ (Fin 2)) = 1 := by
    rw [unitDisk2_def, supportFun_closedBall zero_le_one,
      mem_sphere_zero_iff_norm.mp v.2, mul_one]
  rw [hsup, (sectionVolume_and_centroid_shearedSlab2 v).1]
  exact sub_pos.mpr (slabSliceSet_eq_Icc_and_lt v).2

private theorem sum_endpoints_ne_zero_of_pos_coord
    {v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hv0_ne : (v : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0)
    (hv1_pos : 0 < (v : EuclideanSpace ℝ (Fin 2)) 1) :
    sInf (slabSliceSet v) + sSup (slabSliceSet v) ≠ 0 := by
  intro hsum
  obtain ⟨hJ_eq, hab_lt⟩ := slabSliceSet_eq_Icc_and_lt v
  set L₀ : ℝ := sSup (slabSliceSet v)
  have ha_eq : sInf (slabSliceSet v) = -L₀ := by linarith
  have hL₀_pos : 0 < L₀ := by linarith
  have hpos_mem : L₀ ∈ slabSliceSet v := by rw [hJ_eq, ha_eq]; exact ⟨by linarith, le_rfl⟩
  have hneg_mem : -L₀ ∈ slabSliceSet v := by rw [hJ_eq, ha_eq]; exact ⟨le_rfl, by linarith⟩
  set v₀ : ℝ := (v : EuclideanSpace ℝ (Fin 2)) 0
  set v₁ : ℝ := (v : EuclideanSpace ℝ (Fin 2)) 1
  have hv_sq : v₀ ^ 2 + v₁ ^ 2 = 1 := by
    dsimp [v₀, v₁]
    rw [← norm_sq_fin2, mem_sphere_zero_iff_norm.mp v.2, one_pow]
  have hv0_sq_lt : v₀ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hv1_pos]
  have hv1_sq_lt : v₁ ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero hv0_ne]
  have hv0_abs_lt : |v₀| < 1 := by
    by_contra! hge
    have h1 : 1 ≤ v₀ ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  have hv1_lt_one : v₁ < 1 := by nlinarith
  rcases lt_trichotomy v₀ 0 with hv0_neg | hv0_zero | hv0_pos
  · have hv0_gt : -1 < v₀ := (abs_lt.mp hv0_abs_lt).1
    have hp_cond := (mem_slabSliceSet_iff.mp hpos_mem).1
    change |v₀ - L₀ * v₁| ≤ 1 at hp_cond
    have hL₀_v1 : L₀ * v₁ ≤ 1 + v₀ := by linarith [(abs_le.mp hp_cond).1]
    have hL₀_lt_one : L₀ < 1 := by
      have hmul : L₀ * v₁ * (1 - v₀) ≤ v₁ ^ 2 := by
        calc L₀ * v₁ * (1 - v₀)
            ≤ (1 + v₀) * (1 - v₀) := mul_le_mul_of_nonneg_right hL₀_v1 (by linarith)
          _ = 1 - v₀ ^ 2 := by ring
          _ = v₁ ^ 2 := by linarith
      nlinarith
    have hc1 : |v₀ - (-L₀) * v₁| < 1 := abs_lt.mpr ⟨by nlinarith, by linarith⟩
    have hc2 : |(v₁ - v₀) + (-L₀) * (v₀ + v₁)| < 3 := by
      have hd1 : |v₁ - v₀| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hd2 : |v₀ + v₁| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      calc |(v₁ - v₀) + (-L₀) * (v₀ + v₁)|
          ≤ |v₁ - v₀| + |(-L₀) * (v₀ + v₁)| := abs_add_le _ _
        _ = |v₁ - v₀| + L₀ * |v₀ + v₁| := by rw [abs_mul, abs_neg, abs_of_pos hL₀_pos]
        _ < 2 + 1 * 1 := by nlinarith [abs_nonneg (v₀ + v₁)]
        _ = 3 := by norm_num
    obtain ⟨ε, hε, hball⟩ := exists_ball_subset_slabSliceSet hc1 hc2
    have hout : -L₀ - ε / 2 ∈ slabSliceSet v := hball <| by
      rw [mem_ball, Real.dist_eq, show -L₀ - ε / 2 - -L₀ = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    rw [hJ_eq, ha_eq] at hout
    linarith [hout.1]
  · exact hv0_ne hv0_zero
  · have hv0_lt_one : v₀ < 1 := (abs_lt.mp hv0_abs_lt).2
    have hn_cond := (mem_slabSliceSet_iff.mp hneg_mem).1
    change |v₀ - (-L₀) * v₁| ≤ 1 at hn_cond
    have hL₀_v1 : L₀ * v₁ ≤ 1 - v₀ := by linarith [(abs_le.mp hn_cond).2]
    have hL₀_lt_one : L₀ < 1 := by
      have hmul : L₀ * v₁ * (1 + v₀) ≤ v₁ ^ 2 := by
        calc L₀ * v₁ * (1 + v₀)
            ≤ (1 - v₀) * (1 + v₀) := mul_le_mul_of_nonneg_right hL₀_v1 (by linarith)
          _ = 1 - v₀ ^ 2 := by ring
          _ = v₁ ^ 2 := by linarith
      nlinarith
    have hc1 : |v₀ - L₀ * v₁| < 1 := abs_lt.mpr ⟨by linarith, by nlinarith⟩
    have hc2 : |(v₁ - v₀) + L₀ * (v₀ + v₁)| < 3 := by
      have hd1 : |v₁ - v₀| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hd2 : |v₀ + v₁| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      calc |(v₁ - v₀) + L₀ * (v₀ + v₁)|
          ≤ |v₁ - v₀| + |L₀ * (v₀ + v₁)| := abs_add_le _ _
        _ = |v₁ - v₀| + L₀ * |v₀ + v₁| := by rw [abs_mul, abs_of_pos hL₀_pos]
        _ < 1 + 1 * 2 := by nlinarith [abs_nonneg (v₀ + v₁)]
        _ = 3 := by norm_num
    obtain ⟨ε, hε, hball⟩ := exists_ball_subset_slabSliceSet hc1 hc2
    have hout : L₀ + ε / 2 ∈ slabSliceSet v := hball <| by
      rw [mem_ball, Real.dist_eq, show L₀ + ε / 2 - L₀ = ε / 2 by ring,
        abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    rw [hJ_eq] at hout
    linarith [hout.2]

/-- For a supporting hyperplane `H` of `unitDisk2`, `sectionCentroid shearedSlab2 H` lies on
`frontier unitDisk2` if and only if `H` is one of the two horizontal supporting lines
`hyperplane 1 (WithLp.toLp 2 ![0, 1])` or `hyperplane 1 (WithLp.toLp 2 ![0, -1])`. -/
theorem sectionCentroid_shearedSlab2_mem_frontier_unitDisk2_iff
    {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : IsSupportingHyperplane unitDisk2 H) :
    sectionCentroid shearedSlab2 H ∈ frontier unitDisk2 ↔
      H = hyperplane 1 (WithLp.toLp 2 ![0, 1]) ∨
        H = hyperplane 1 (WithLp.toLp 2 ![0, -1]) := by
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨v, rfl⟩ := (isSupportingHyperplane_iff_exists_sphere isConvexBody_unitDisk2).mp hH
  have hv_norm : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hsup : supportFun unitDisk2 (v : E) = 1 := by
    rw [unitDisk2_def, supportFun_closedBall zero_le_one, hv_norm, mul_one]
  rw [hsup, mem_frontier_unitDisk2_iff, (sectionVolume_and_centroid_shearedSlab2 v).2]
  have hnorm_cent : ∀ c : ℝ, ‖(v : E) + c • rot90Fin2 v‖ = 1 ↔ c = 0 := fun c ↦ by
    have hpyth : ‖(v : E) + c • rot90Fin2 v‖ ^ 2 = 1 + c ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, inner_rot90Fin2_self, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_rot90Fin2, hv_norm]
      ring
    exact ⟨fun h1 ↦ by rw [h1, one_pow] at hpyth; nlinarith,
      by rintro rfl; rw [zero_smul, add_zero, hv_norm]⟩
  rw [hnorm_cent, div_eq_zero_iff]
  simp only [two_ne_zero, or_false]
  constructor
  · intro hsum
    have hv_sq : ((v : E) 0) ^ 2 + ((v : E) 1) ^ 2 = 1 := by
      rw [← norm_sq_fin2, hv_norm, one_pow]
    by_cases hv0 : (v : E) 0 = 0
    · rw [hv0] at hv_sq
      have hv1_cases : (v : E) 1 = 1 ∨ (v : E) 1 = -1 := by
        have hfac : ((v : E) 1 - 1) * ((v : E) 1 + 1) = 0 := by linarith
        exact (mul_eq_zero.mp hfac).imp (fun h ↦ by linarith) (fun h ↦ by linarith)
      rcases hv1_cases with hv1 | hv1
      · left; congr 1; ext i; fin_cases i <;> simp [hv0, hv1]
      · right; congr 1; ext i; fin_cases i <;> simp [hv0, hv1]
    · rcases lt_trichotomy ((v : E) 1) 0 with hv1_neg | hv1_zero | hv1_pos
      · have hnv0 : ((-v : sphere (0 : E) 1) : E) 0 ≠ 0 := by
          change -((v : E) 0) ≠ 0; exact neg_ne_zero.mpr hv0
        have hnv1 : 0 < ((-v : sphere (0 : E) 1) : E) 1 := by
          change 0 < -((v : E) 1); linarith
        have hne := sum_endpoints_ne_zero_of_pos_coord hnv0 hnv1
        rw [slabSliceSet_neg] at hne
        exact absurd hsum hne
      · have hv0_abs : |(v : E) 0| = 1 := by
          rw [hv1_zero] at hv_sq
          have hsq : |(v : E) 0| ^ 2 = 1 ^ 2 := by rw [sq_abs]; linarith
          exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
        have hJ_explicit : slabSliceSet v = Icc (-2) 4 := by
          ext s
          rw [mem_slabSliceSet_iff, hv1_zero, Set.mem_Icc]
          simp only [mul_zero, sub_zero, zero_sub, add_zero, hv0_abs, le_refl, true_and]
          rw [show -(v : E) 0 + s * (v : E) 0 = (v : E) 0 * (s - 1) by ring,
            abs_mul, hv0_abs, one_mul, abs_le]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [hJ_explicit, csInf_Icc (by norm_num), csSup_Icc (by norm_num)] at hsum
        norm_num at hsum
      · exact absurd hsum (sum_endpoints_ne_zero_of_pos_coord hv0 hv1_pos)
  · intro hH_eq
    have hv0 : (v : E) 0 = 0 ∧ |(v : E) 1| = 1 := by
      rcases hH_eq with hpos | hneg
      · let e_up := mkSphereFin2 0 1 (by norm_num)
        have hsup_up : supportFun unitDisk2 (e_up : E) = 1 := by
          rw [unitDisk2_def, supportFun_closedBall zero_le_one,
            mem_sphere_zero_iff_norm.mp e_up.2, mul_one]
        have heq_hyp : hyperplane (supportFun unitDisk2 v) (v : E) =
            hyperplane (supportFun unitDisk2 e_up) (e_up : E) := by
          rw [hsup, hsup_up]; exact hpos
        have hveq := congrArg Subtype.val
          (hyperplane_supportFun_inj isConvexBody_unitDisk2 heq_hyp)
        rw [hveq]; simp [e_up, mkSphereFin2]
      · let e_dn := mkSphereFin2 0 (-1) (by norm_num)
        have hsup_dn : supportFun unitDisk2 (e_dn : E) = 1 := by
          rw [unitDisk2_def, supportFun_closedBall zero_le_one,
            mem_sphere_zero_iff_norm.mp e_dn.2, mul_one]
        have heq_hyp : hyperplane (supportFun unitDisk2 v) (v : E) =
            hyperplane (supportFun unitDisk2 e_dn) (e_dn : E) := by
          rw [hsup, hsup_dn]; exact hneg
        have hveq := congrArg Subtype.val
          (hyperplane_supportFun_inj isConvexBody_unitDisk2 heq_hyp)
        rw [hveq]; simp [e_dn, mkSphereFin2]
    have hJ_explicit : slabSliceSet v = Icc (-1) 1 := by
      ext s
      rw [mem_slabSliceSet_iff, hv0.1, Set.mem_Icc]
      simp only [zero_sub, sub_zero, zero_add]
      rw [abs_neg, abs_mul, hv0.2, mul_one, show (v : E) 1 + s * (v : E) 1 =
          (v : E) 1 * (1 + s) by ring, abs_mul, hv0.2, one_mul, abs_le, abs_le]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, by linarith, by linarith⟩⟩
    rw [hJ_explicit, csInf_Icc (by norm_num), csSup_Icc (by norm_num)]
    ring

/-- Concrete two-dimensional counterexample showing that for the origin-symmetric convex body
`shearedSlab2` and the origin-symmetric strictly convex body `unitDisk2` with
`unitDisk2 ⊆ shearedSlab2` (touching on the boundary), every supporting hyperplane `H` of
`unitDisk2` meets `shearedSlab2` in a non-degenerate segment of positive length, yet every
supporting hyperplane `H` of `unitDisk2` with `sectionCentroid shearedSlab2 H ∈ frontier unitDisk2`
belongs to the single antipodal pair `{hyperplane 1 (0, 1), hyperplane 1 (0, -1)}`, so two distinct
antipodal pairs do not exist unless `L ⊆ interior K` is assumed. -/
theorem counterexample_main_theorem_subset_not_interior :
    IsCenteredSymmetricConvexBody shearedSlab2 ∧
      IsCenteredSymmetricConvexBody unitDisk2 ∧
      IsStrictlyConvexBody unitDisk2 ∧
      unitDisk2 ⊆ shearedSlab2 ∧
      (∀ H : Set (EuclideanSpace ℝ (Fin 2)),
        IsSupportingHyperplane unitDisk2 H → 0 < sectionVolume (shearedSlab2 ∩ H)) ∧
      (∀ H : Set (EuclideanSpace ℝ (Fin 2)),
        IsSupportingHyperplane unitDisk2 H →
        sectionCentroid shearedSlab2 H ∈ frontier unitDisk2 →
        H = hyperplane 1 (WithLp.toLp 2 ![0, 1]) ∨
          H = hyperplane 1 (WithLp.toLp 2 ![0, -1])) ∧
      ¬ ∃ H : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)),
          (∀ i, IsSupportingHyperplane unitDisk2 (H i) ∧
            sectionCentroid shearedSlab2 (H i) ∈ frontier unitDisk2) ∧
          ∀ i j, i ≠ j →
            ({H i, -H i} : Set (Set (EuclideanSpace ℝ (Fin 2)))) ≠ {H j, -H j} := by
  refine ⟨isCenteredSymmetricConvexBody_shearedSlab2, isCenteredSymmetricConvexBody_unitDisk2,
    isStrictlyConvexBody_unitDisk2, unitDisk2_subset_shearedSlab2,
    fun _ hH ↦ sectionVolume_shearedSlab2_inter_pos_of_isSupportingHyperplane hH,
    fun _ hH hcent ↦ (sectionCentroid_shearedSlab2_mem_frontier_unitDisk2_iff hH).mp hcent, ?_⟩
  rintro ⟨H, hH, hdist⟩
  let Hp : Set (EuclideanSpace ℝ (Fin 2)) := hyperplane 1 (WithLp.toLp 2 ![0, 1])
  let Hm : Set (EuclideanSpace ℝ (Fin 2)) := hyperplane 1 (WithLp.toLp 2 ![0, -1])
  have hneg_pos : -Hp = Hm := by
    dsimp [Hp, Hm]
    rw [neg_hyperplane]
    congr 1
    ext i; fin_cases i <;> simp
  have hneg_neg : -Hm = Hp := by
    rw [← hneg_pos, neg_neg]
  have hpair_eq : ∀ i : Fin 2,
      ({H i, -H i} : Set (Set (EuclideanSpace ℝ (Fin 2)))) = {Hp, Hm} := fun i ↦ by
    rcases (sectionCentroid_shearedSlab2_mem_frontier_unitDisk2_iff (hH i).1).mp (hH i).2 with
      hi | hi
    · rw [hi, hneg_pos]
    · rw [hi, hneg_neg, Set.pair_comm]
  exact hdist 0 1 (by decide) ((hpair_eq 0).trans (hpair_eq 1).symm)

end MainTheoremCounterexample

end Papers.arxiv_2511_22393
