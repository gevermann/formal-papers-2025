module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_18669.OptimalRatio

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme

/-!
# Shared Euclidean, Polarity, and Flag-Symmetry Helpers for Sporadic Polytopes

Reusable Euclidean coordinate constructors, sign-flip and coordinate-permutation linear isometries,
extreme-point and polar-duality lemmas, tight-edge criteria, and base-flag orbit criteria for
regular polytopes, shared across the regular icosahedron, regular dodecahedron, and regular
$24$-cell modules of `Papers.arxiv-2505.18669`.

## Main declarations

- **Coordinate helpers**: `spSgn`, `spVec3`, `spVec4`, `spE3Inner`, `spE3NormSq`, `spE4Inner`,
  `spE4NormSq`, `spSignFlip`, `spCoordPerm`, `spConvex_combo4`.
- **Polytope, polarity, and symmetry helpers**: `spLinearIsometryEquiv_image_convexHull`,
  `spExtremePoints_convexHull_of_norm_eq`, `spZero_mem_convexHull_of_neg_mem`,
  `spHasCentroidAtOrigin_of_neg_mem`, `spIsFullDimensional_of_basis_mem`,
  `spZero_mem_interior_of_neg_mem`, `spPolar_duality_of_halfspace`,
  `spIsRegularPolytope_smul_of_pos`, `spIsEdge_of_tight_two`,
  `spFacet_eq_inter_dualVert_of_halfspace`, `spIsKFace_image_linearIsometryEquiv`,
  `spKFace_zero_eq_singleton`, `spTriangle_face_classify`,
  `spIsRegularPolytope_of_orbit_base_flag`.

## Source correspondence

Internal supporting lemmas for Sections 4.1, 5, and 6 of `main.tex`.
-/

@[expose] public section

open Set TopologicalSpace Metric
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2505_18669

/-- Sign function mapping `true ↦ 1` and `false ↦ -1`. -/
def spSgn (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `spSgn`. -/
lemma spSgn_def (b : Bool) : spSgn b = if b then 1 else -1 := rfl

@[simp] lemma spSgn_true : spSgn true = 1 := rfl
@[simp] lemma spSgn_false : spSgn false = -1 := rfl

/-- Squaring `spSgn b` always yields `1`. -/
lemma spSgn_sq (b : Bool) : spSgn b ^ 2 = 1 := by cases b <;> norm_num

/-- Product formula for `spSgn`. -/
lemma spSgn_mul_spSgn (a b : Bool) : spSgn a * spSgn b = spSgn (a == b) := by
  cases a <;> cases b <;> norm_num

/-- Absolute value of `spSgn b` is `1`. -/
lemma spSgn_abs (b : Bool) : |spSgn b| = 1 := by cases b <;> norm_num

/-- Construct a point in `EuclideanSpace ℝ (Fin 3)` from three coordinates. -/
def spVec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c

/-- Definitional unfolding of `spVec3`. -/
lemma spVec3_def (a b c : ℝ) :
    spVec3 a b c = WithLp.toLp 2 fun i : Fin 3 ↦
      match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c := rfl

@[simp] lemma spVec3_0 (a b c : ℝ) : spVec3 a b c 0 = a := rfl
@[simp] lemma spVec3_1 (a b c : ℝ) : spVec3 a b c 1 = b := rfl
@[simp] lemma spVec3_2 (a b c : ℝ) : spVec3 a b c 2 = c := rfl

@[simp] lemma spVec3_fin0 (a b c : ℝ) : spVec3 a b c ⟨0, by decide⟩ = a := rfl
@[simp] lemma spVec3_fin1 (a b c : ℝ) : spVec3 a b c ⟨1, by decide⟩ = b := rfl
@[simp] lemma spVec3_fin2 (a b c : ℝ) : spVec3 a b c ⟨2, by decide⟩ = c := rfl

/-- Coordinate formula for the inner product in `EuclideanSpace ℝ (Fin 3)`. -/
lemma spE3Inner (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Coordinate formula for the squared norm in `EuclideanSpace ℝ (Fin 3)`. -/
lemma spE3NormSq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 ↦ ℝ) x, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- Construct a point in `EuclideanSpace ℝ (Fin 4)` from four coordinates. -/
def spVec4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦
    match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

/-- Definitional unfolding of `spVec4`. -/
lemma spVec4_def (a b c d : ℝ) :
    spVec4 a b c d = WithLp.toLp 2 fun i : Fin 4 ↦
      match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d := rfl

@[simp] lemma spVec4_0 (a b c d : ℝ) : spVec4 a b c d 0 = a := rfl
@[simp] lemma spVec4_1 (a b c d : ℝ) : spVec4 a b c d 1 = b := rfl
@[simp] lemma spVec4_2 (a b c d : ℝ) : spVec4 a b c d 2 = c := rfl
@[simp] lemma spVec4_3 (a b c d : ℝ) : spVec4 a b c d 3 = d := rfl

@[simp] lemma spVec4_fin0 (a b c d : ℝ) : spVec4 a b c d ⟨0, by decide⟩ = a := rfl
@[simp] lemma spVec4_fin1 (a b c d : ℝ) : spVec4 a b c d ⟨1, by decide⟩ = b := rfl
@[simp] lemma spVec4_fin2 (a b c d : ℝ) : spVec4 a b c d ⟨2, by decide⟩ = c := rfl
@[simp] lemma spVec4_fin3 (a b c d : ℝ) : spVec4 a b c d ⟨3, by decide⟩ = d := rfl

/-- Coordinate formula for the inner product in `EuclideanSpace ℝ (Fin 4)`. -/
lemma spE4Inner (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Coordinate formula for the squared norm in `EuclideanSpace ℝ (Fin 4)`. -/
lemma spE4NormSq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 4 ↦ ℝ) x, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

/-- Coordinatewise sign-flip linear isometry on `EuclideanSpace ℝ (Fin d)`. -/
def spSignFlip {d : ℕ} (s : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i ↦ spSgn (s i) * x i
  invFun x := WithLp.toLp 2 fun i ↦ spSgn (s i) * x i
  left_inv x := by
    ext i
    change spSgn (s i) * (spSgn (s i) * x i) = x i
    rw [← mul_assoc, ← sq, spSgn_sq, one_mul]
  right_inv x := by
    ext i
    change spSgn (s i) * (spSgn (s i) * x i) = x i
    rw [← mul_assoc, ← sq, spSgn_sq, one_mul]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖spSgn (s i) * x i‖ ^ 2 = ‖x i‖ ^ 2
    rw [norm_mul, mul_pow, Real.norm_eq_abs (spSgn (s i)), spSgn_abs, one_pow, one_mul]

/-- Coordinate evaluation of `spSignFlip`. -/
@[simp] lemma spSignFlip_apply {d : ℕ} (s : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : spSignFlip s x i = spSgn (s i) * x i := rfl

/-- Coordinate-permutation linear isometry on `EuclideanSpace ℝ (Fin d)`. -/
def spCoordPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i ↦ x (σ i)
  invFun x := WithLp.toLp 2 fun i ↦ x (σ.symm i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [PiLp.norm_sq_eq_of_L2]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Coordinate evaluation of `spCoordPerm`. -/
@[simp] lemma spCoordPerm_apply {d : ℕ} (σ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : spCoordPerm σ x i = x (σ i) := rfl

/-- Four-point convex combination membership lemma. -/
lemma spConvex_combo4 {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
    (hP : Convex ℝ P) {x₀ x₁ x₂ x₃ : E} (hx₀ : x₀ ∈ P) (hx₁ : x₁ ∈ P)
    (hx₂ : x₂ ∈ P) (hx₃ : x₃ ∈ P) {c₀ c₁ c₂ c₃ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hsum : c₀ + c₁ + c₂ + c₃ = 1) :
    c₀ • x₀ + c₁ • x₁ + c₂ • x₂ + c₃ • x₃ ∈ P := by
  let w : Fin 4 → ℝ := ![c₀, c₁, c₂, c₃]
  let z : Fin 4 → E := ![x₀, x₁, x₂, x₃]
  have hz := hP.sum_mem (t := Finset.univ) (w := w) (z := z)
    (fun i _ ↦ by fin_cases i <;> assumption) (by simp [w, Fin.sum_univ_four]; linarith)
    (fun i _ ↦ by fin_cases i <;> assumption)
  simpa [w, z, Fin.sum_univ_four, add_assoc] using hz

/-- Five-point convex combination membership lemma. -/
lemma spConvex_combo5 {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
    (hP : Convex ℝ P) {x₀ x₁ x₂ x₃ x₄ : E} (hx₀ : x₀ ∈ P) (hx₁ : x₁ ∈ P)
    (hx₂ : x₂ ∈ P) (hx₃ : x₃ ∈ P) (hx₄ : x₄ ∈ P) {c₀ c₁ c₂ c₃ c₄ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hsum : c₀ + c₁ + c₂ + c₃ + c₄ = 1) :
    c₀ • x₀ + c₁ • x₁ + c₂ • x₂ + c₃ • x₃ + c₄ • x₄ ∈ P := by
  let w : Fin 5 → ℝ := ![c₀, c₁, c₂, c₃, c₄]
  let z : Fin 5 → E := ![x₀, x₁, x₂, x₃, x₄]
  have hz := hP.sum_mem (t := Finset.univ) (w := w) (z := z)
    (fun i _ ↦ by fin_cases i <;> assumption) (by simp [w, Fin.sum_univ_five]; linarith)
    (fun i _ ↦ by fin_cases i <;> assumption)
  simpa [w, z, Fin.sum_univ_five, add_assoc] using hz

/-- A linear isometry mapping a finite generator set `S` into itself preserves `convexHull ℝ S`. -/
lemma spLinearIsometryEquiv_image_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E ≃ₗᵢ[ℝ] E) (S : Finset E) (hgS : ∀ v ∈ S, g v ∈ S) :
    (g : E → E) '' convexHull ℝ (S : Set E) = convexHull ℝ (S : Set E) := by
  classical
  have hS_eq : (g : E → E) '' (S : Set E) = (S : Set E) := by
    have hfin : (S.image g) = S := Finset.eq_of_subset_of_card_le
      (fun w hw ↦ by rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩; exact hgS v hv)
      (by rw [Finset.card_image_of_injective S g.injective])
    rw [← Finset.coe_image, hfin]
  have hmap := g.toLinearEquiv.toLinearMap.toAffineMap.image_convexHull (S : Set E)
  have hcoe : (g.toLinearEquiv.toLinearMap.toAffineMap : E → E) = g := rfl
  rw [hcoe] at hmap
  rw [hmap, hS_eq]

/-- Every point of a constant-norm finite generator set `V` is an extreme point of
`convexHull ℝ V`. -/
lemma spExtremePoints_convexHull_of_norm_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : Finset E} {R : ℝ} (hR : 0 < R)
    (hnorm : ∀ v ∈ V, ‖v‖ = R) :
    (convexHull ℝ (V : Set E)).extremePoints ℝ = (V : Set E) := by
  have hball : convexHull ℝ (V : Set E) ⊆ Metric.closedBall (0 : E) R :=
    convexHull_min (fun v hv ↦ by simp [Metric.mem_closedBall, dist_zero_right, hnorm v hv])
      (convex_closedBall 0 R)
  refine Subset.antisymm extremePoints_convexHull_subset fun v hv ↦ ?_
  refine mem_extremePoints.mpr ⟨subset_convexHull ℝ (V : Set E) hv, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hmix⟩
  have hx₁R : ‖x₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hball hx₁
  have hx₂R : ‖x₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hball hx₂
  have hvR : ‖v‖ = R := hnorm v (Finset.mem_coe.mp hv)
  have h1 : ⟪x₁, v⟫ ≤ R ^ 2 := (real_inner_le_norm x₁ v).trans
    (by simpa [hvR, sq] using mul_le_mul hx₁R hvR.le (norm_nonneg v) hR.le)
  have h2 : ⟪x₂, v⟫ ≤ R ^ 2 := (real_inner_le_norm x₂ v).trans
    (by simpa [hvR, sq] using mul_le_mul hx₂R hvR.le (norm_nonneg v) hR.le)
  have hsum : a * ⟪x₁, v⟫ + b * ⟪x₂, v⟫ = R ^ 2 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hmix,
      real_inner_self_eq_norm_sq, hvR]
  have heq1 : ⟪x₁, v⟫ = R ^ 2 := by nlinarith
  have heq2 : ⟪x₂, v⟫ = R ^ 2 := by nlinarith
  have hsq1 : ‖x₁ - v‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, heq1, hvR]; nlinarith [sq_le_sq' (by linarith [norm_nonneg x₁]) hx₁R]
  have hsq2 : ‖x₂ - v‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, heq2, hvR]; nlinarith [sq_le_sq' (by linarith [norm_nonneg x₂]) hx₂R]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (x₁ - v)])
    (norm_nonneg _))), sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg (x₂ - v)]) (norm_nonneg _)))⟩

/-- Origin membership in the convex hull of a nonempty negation-invariant finite set. -/
lemma spZero_mem_convexHull_of_neg_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Finset E} (hVne : V.Nonempty) (hneg : ∀ v ∈ V, -v ∈ V) :
    (0 : E) ∈ convexHull ℝ (V : Set E) := by
  obtain ⟨v, hv⟩ := hVne
  have h := (convex_convexHull ℝ (V : Set E)) (subset_convexHull ℝ (V : Set E) hv)
    (subset_convexHull ℝ (V : Set E) (hneg v hv)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [show (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 by module] at h

/-- A negation-invariant finite vertex set has vertex centroid at the origin. -/
lemma spHasCentroidAtOrigin_of_neg_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} {V : Finset E} (hVne : V.Nonempty)
    (hVext : P.extremePoints ℝ = (V : Set E)) (hneg : ∀ v ∈ V, -v ∈ V) :
    Convex.HasCentroidAtOrigin P := by
  classical
  refine ⟨V, hVne, hVext.symm, ?_⟩
  have hneg_map : V.image (-·) = V := Finset.eq_of_subset_of_card_le
    (fun w hw ↦ by rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩; exact hneg v hv)
    (by rw [Finset.card_image_of_injective V neg_injective])
  have hsum : ∑ v ∈ V, v = 0 := by
    have h1 : ∑ v ∈ V, (-v) = ∑ v ∈ V, v := by
      simpa [hneg_map] using (Finset.sum_image (f := id) (s := V) (g := (-·))
        (fun a _ b _ h ↦ neg_injective h)).symm
    rw [Finset.sum_neg_distrib] at h1
    exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
      (by rw [two_smul]; nth_rw 1 [← h1]; abel)
  rw [Finset.centroid_eq_centerMass V hVne id, Finset.centerMass]
  simp only [Finset.centroidWeights_apply, id_eq]
  rw [← Finset.smul_sum, hsum, smul_zero, smul_zero]

/-- Full-dimensionality criterion from `0 ∈ P` and scaled coordinate basis vectors in `P`. -/
lemma spIsFullDimensional_of_basis_mem {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ P) {r : ℝ} (hr : r ≠ 0)
    (he : ∀ i : Fin d, r • EuclideanSpace.single i 1 ∈ P) :
    Convex.IsFullDimensional P := by
  rw [Convex.isFullDimensional_iff, eq_top_iff]
  intro x _
  have hmem_single (i : Fin d) : EuclideanSpace.single i (1 : ℝ) ∈ (affineSpan ℝ P).direction := by
    have hsub := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P (he i))
      (subset_affineSpan ℝ P h0)
    rw [vsub_eq_sub, sub_zero] at hsub
    simpa [smul_smul, inv_mul_cancel₀ hr] using (affineSpan ℝ P).direction.smul_mem r⁻¹ hsub
  have hx_dir : x ∈ (affineSpan ℝ P).direction := by
    have hx_sum : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
    rw [hx_sum]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem_single i)
  simpa using AffineSubspace.vadd_mem_of_mem_direction hx_dir (subset_affineSpan ℝ P h0)

/-- A full-dimensional negation-invariant polytope contains the origin in its interior. -/
lemma spZero_mem_interior_of_neg_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    (hfull : Convex.IsFullDimensional P) (hneg : -P = P) : (0 : E) ∈ interior P := by
  obtain ⟨x, hx⟩ := hP.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hfull
  have hnx : -x ∈ interior P := by
    have himg : (Homeomorph.neg E : E → E) '' P = -P := by
      ext y; simp only [mem_image, mem_neg]
      exact ⟨fun ⟨z, hz, hzx⟩ ↦ by change -z = y at hzx; subst hzx; simpa using hz,
        fun hy ↦ ⟨-y, hy, by change -(-y) = y; simp⟩⟩
    have h := (Homeomorph.neg E).image_interior P
    rw [himg, hneg] at h
    have hmem : -x ∈ (Homeomorph.neg E : E → E) '' interior P := ⟨x, hx, rfl⟩
    rwa [h] at hmem
  have hmid := hP.convex.interior hx hnx (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 by module] at hmid

/-- Mutual scaled one-sided polar duality from a finite half-space presentation. -/
lemma spPolar_duality_of_halfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {P : Set E} {U : Finset E} {C : ℝ}
    (hC : 0 < C) (h0U : (0 : E) ∈ convexHull ℝ (U : Set E))
    (hP_eq : P = {x : E | ∀ u ∈ U, ⟪x, u⟫ ≤ C}) :
    P = C • InnerProductSpace.oneSidedPolar (convexHull ℝ (U : Set E)) ∧
      convexHull ℝ (U : Set E) = C • InnerProductSpace.oneSidedPolar P := by
  have h1 : P = C • InnerProductSpace.oneSidedPolar (convexHull ℝ (U : Set E)) := by
    rw [hP_eq, InnerProductSpace.oneSidedPolar_convexHull]; ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hC.ne', InnerProductSpace.mem_oneSidedPolar, mem_ofPred_eq]
    exact forall₂_congr fun u _ ↦ by
      rw [real_inner_smul_right, real_inner_comm, inv_mul_le_iff₀ hC, mul_one]
  have hQ_cl : IsClosed (convexHull ℝ (U : Set E)) :=
    (U.finite_toSet.isCompact_convexHull ℝ).isClosed
  have h2 : convexHull ℝ (U : Set E) = C • InnerProductSpace.oneSidedPolar P := by
    have hp := congrArg (fun S ↦ C • InnerProductSpace.oneSidedPolar S) h1
    rw [InnerProductSpace.oneSidedPolar_smul hC,
      InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hQ_cl
        (convex_convexHull ℝ (U : Set E)) h0U,
      smul_smul, mul_inv_cancel₀ hC.ne', one_smul] at hp
    exact hp.symm
  exact ⟨h1, h2⟩

/-- Positive scalar multiples of regular polytopes remain regular polytopes. -/
lemma spIsRegularPolytope_smul_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) {P : Set E}
    (hP : Convex.IsRegularPolytope P) : Convex.IsRegularPolytope (c • P) := by
  classical
  let sc : E ≃ᴬ[ℝ] E := ContinuousLinearEquiv.toContinuousAffineEquiv
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E c hc.ne'
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have hsc_img (S : Set E) : (sc : E → E) '' S = c • S := by
    ext y; simp only [mem_image, mem_smul_set]; rfl
  have hsc_inv_img (S : Set E) : (sc.symm : E → E) '' S = c⁻¹ • S := by
    ext y; simp only [mem_image, mem_smul_set]; rfl
  have hpoly : Convex.IsPolytope (c • P) := by
    obtain ⟨S, rfl⟩ := hP.1; refine ⟨S.image (c • ·), ?_⟩
    have himg_S : (sc : E → E) '' (S : Set E) = ((S.image (c • ·)) : Set E) := by
      rw [Finset.coe_image, hsc_img]; ext y; simp [mem_smul_set]
    have himg_conv : (sc : E → E) '' convexHull ℝ (S : Set E) =
        convexHull ℝ ((sc : E → E) '' (S : Set E)) :=
      sc.toAffineEquiv.toAffineMap.image_convexHull (S : Set E)
    rw [← himg_S, ← himg_conv, hsc_img]
  refine ⟨hpoly, (hP.2.1.image (c • ·)).mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩), ?_⟩
  intro C₁ C₂ hC₁ hC₂
  have hface_iff (F : Set E) : Convex.IsFace (c • P) F ↔ Convex.IsFace P (c⁻¹ • F) := by
    rw [Convex.isFace_iff, Convex.isFace_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← hsc_img P] at h
      have hb := h.image_continuousAffineEquiv sc.symm
      have hsc_id : (sc.symm : E → E) '' ((sc : E → E) '' P) = P := by ext x; simp
      rwa [hsc_id, hsc_inv_img] at hb
    · have hf := h.image_continuousAffineEquiv sc
      rwa [hsc_img, hsc_img, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hf
  have hflag_map : ∀ C : Set (Set E), Convex.IsFlag (c • P) C →
      Convex.IsFlag P ((fun F : Set E ↦ c⁻¹ • F) '' C) := fun C hC ↦
    ⟨by rintro _ ⟨F, hFC, rfl⟩; exact (hface_iff F).mp (hC.1 hFC),
     by rintro _ ⟨A, hAC, rfl⟩ _ ⟨B, hBC, rfl⟩ hne
        exact (hC.2.1 hAC hBC fun h ↦ hne (h ▸ rfl)).imp Set.smul_set_mono Set.smul_set_mono,
     fun D hD_sub hD_ch hCD ↦ by
       let D' : Set (Set E) := (fun F : Set E ↦ c • F) '' D
       have hCD' := hC.2.2 D' (by
           rintro _ ⟨G, hGD, rfl⟩
           change Convex.IsFace (c • P) (c • G)
           rw [hface_iff, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]; exact hD_sub hGD)
         (by rintro _ ⟨A, hAD, rfl⟩ _ ⟨B, hBD, rfl⟩ hne
             exact (hD_ch hAD hBD fun h ↦ hne (h ▸ rfl)).imp Set.smul_set_mono Set.smul_set_mono)
         fun F hFC ↦ ⟨c⁻¹ • F, hCD ⟨F, hFC, rfl⟩, by
           change c • (c⁻¹ • F) = F; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩
       rw [hCD']; ext G; simp only [D', mem_image, exists_exists_and_eq_and, smul_smul,
         inv_mul_cancel₀ hc.ne', one_smul, exists_eq_right]⟩
  obtain ⟨g, hgP, hgC⟩ := hP.2.2 ((fun F : Set E ↦ c⁻¹ • F) '' C₁)
    ((fun F : Set E ↦ c⁻¹ • F) '' C₂) (hflag_map C₁ hC₁) (hflag_map C₂ hC₂)
  let gc : E ≃ᵃⁱ[ℝ] E :=
    { toFun := fun x ↦ g.linearIsometryEquiv x + c • g 0
      invFun := fun y ↦ g.linearIsometryEquiv.symm (y - c • g 0)
      left_inv := fun x ↦ by simp, right_inv := fun y ↦ by simp
      linear := g.linearIsometryEquiv.toLinearEquiv
      map_vadd' := fun p v ↦ by
        change g.linearIsometryEquiv (v + p) + c • g 0 =
          g.linearIsometryEquiv v + (g.linearIsometryEquiv p + c • g 0)
        rw [g.linearIsometryEquiv.map_add]; abel
      norm_map := fun v ↦ g.linearIsometryEquiv.norm_map v }
  have hgc_apply (x : E) : gc x = c • g (c⁻¹ • x) := by
    have hgx : g (c⁻¹ • x) = g.linearIsometryEquiv (c⁻¹ • x) + g 0 := by
      simpa [vadd_eq_add] using g.map_vadd 0 (c⁻¹ • x)
    change g.linearIsometryEquiv x + c • g 0 = c • g (c⁻¹ • x)
    rw [hgx, smul_add, map_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hgc_img (S : Set E) : gc '' (c • S) = c • (g '' S) := by
    ext y; simp only [mem_image, mem_smul_set, hgc_apply]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      exact ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
  refine ⟨gc, by rw [hgc_img, hgP], ?_⟩; ext F; simp only [mem_image]; constructor
  · rintro ⟨F₁, hF₁C₁, rfl⟩
    have hF₁' : g '' (c⁻¹ • F₁) ∈ (fun F : Set E ↦ c⁻¹ • F) '' C₂ := by
      rw [← hgC]; exact ⟨c⁻¹ • F₁, ⟨F₁, hF₁C₁, rfl⟩, rfl⟩
    obtain ⟨F₂, hF₂C₂, hF₂eq⟩ := hF₁'
    have himg : gc '' F₁ = c • (g '' (c⁻¹ • F₁)) := by
      nth_rw 1 [← show c • (c⁻¹ • F₁) = F₁ by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]]
      exact hgc_img _
    rwa [himg, ← hF₂eq, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  · intro hFC₂
    have hcF : c⁻¹ • F ∈ (fun F : Set E ↦ c⁻¹ • F) '' C₂ := ⟨F, hFC₂, rfl⟩
    rw [← hgC] at hcF
    rcases hcF with ⟨_, ⟨F₁, hF₁C₁, rfl⟩, hF₁eq⟩
    refine ⟨F₁, hF₁C₁, ?_⟩
    have h1 : gc '' F₁ = c • (g '' (c⁻¹ • F₁)) := by
      nth_rw 1 [← show c • (c⁻¹ • F₁) = F₁ by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]]
      exact hgc_img _
    rw [h1, hF₁eq, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- Tight-two-vertex linear functional criterion for an edge of a finite convex hull. -/
lemma spIsEdge_of_tight_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} {V : Finset E} (hPV : P = convexHull ℝ (V : Set E))
    {u v : E} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (l : E →L[ℝ] ℝ) (C : ℝ) (hlu : l u = C) (hlv : l v = C)
    (hlt : ∀ w ∈ V, w ≠ u → w ≠ v → l w < C) :
    Convex.IsEdge P (segment ℝ u v) := by
  classical
  have hle_V : ∀ w ∈ V, l w ≤ C := fun w hw ↦ by
    by_cases hwu : w = u; · exact (hwu ▸ hlu).le
    · by_cases hwv : w = v; · exact (hwv ▸ hlv).le
      · exact (hlt w hw hwu hwv).le
  have hle_P : ∀ x ∈ P, l x ≤ C := fun x hx ↦
    convexHull_min (fun w hw ↦ hle_V w (Finset.mem_coe.mp hw))
      ((convex_Iic C).linear_preimage l.toLinearMap) (hPV ▸ hx)
  have hseg_eq : segment ℝ u v = {x ∈ P | l x = C} := by
    refine Subset.antisymm ?_ ?_
    · rw [← convexHull_pair]
      refine convexHull_min (fun x hx ↦ ?_) (hPV ▸ (convex_convexHull ℝ (V : Set E)).inter
        ((convex_singleton C).linear_preimage l.toLinearMap))
      rcases hx with rfl | rfl
      · exact ⟨hPV ▸ subset_convexHull ℝ (V : Set E) (Finset.mem_coe.mpr hu), hlu⟩
      · exact ⟨hPV ▸ subset_convexHull ℝ (V : Set E) (Finset.mem_coe.mpr hv), hlv⟩
    · rintro x ⟨hxP, hlx⟩; rw [hPV] at hxP
      obtain ⟨w, hw_nn, hw_sum, rfl⟩ := Finset.mem_convexHull'.mp hxP
      have hterm_nn : ∀ y ∈ V, 0 ≤ w y * (C - l y) := fun y hy ↦
        mul_nonneg (hw_nn y hy) (sub_nonneg.mpr (hle_V y hy))
      have hsum_zero : ∑ y ∈ V, w y * (C - l y) = 0 := by
        calc ∑ y ∈ V, w y * (C - l y)
            = ∑ y ∈ V, (w y * C - w y * l y) := Finset.sum_congr rfl fun y _ ↦ mul_sub _ _ _
          _ = (∑ y ∈ V, w y) * C - l (∑ y ∈ V, w y • y) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, map_sum]
              congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, smul_eq_mul]
          _ = 0 := by rw [hw_sum, one_mul, hlx, sub_self]
      have hw_other : ∀ y ∈ V, y ≠ u → y ≠ v → w y = 0 := fun y hy hyu hyv ↦ by
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero y hy
        exact (mul_eq_zero.mp hzero).resolve_right (sub_pos.mpr (hlt y hy hyu hyv)).ne'
      have hsub_uv : ({u, v} : Finset E) ⊆ V := fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hzero_uv : ∀ y ∈ V, y ∉ ({u, v} : Finset E) → w y = 0 := fun y hy hyuv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyuv
        exact hw_other y hy hyuv.1 hyuv.2
      have hcomb_w : w u + w v = 1 := by
        rw [← hw_sum, ← Finset.sum_subset hsub_uv hzero_uv, Finset.sum_pair huv]
      have hcomb_vec : ∑ y ∈ V, w y • y = w u • u + w v • v := by
        rw [← Finset.sum_subset hsub_uv fun y hy hnot ↦ by rw [hzero_uv y hy hnot, zero_smul],
          Finset.sum_pair huv]
      rw [hcomb_vec]; exact ⟨w u, w v, hw_nn u hu, hw_nn v hv, hcomb_w, rfl⟩
  rw [Convex.isEdge_iff, Convex.isKFace_iff]
  refine ⟨?_, ⟨u, left_mem_segment ℝ u v⟩, ?_⟩
  · rw [Convex.isFace_iff, hseg_eq]; intro _; refine ⟨l, ?_⟩
    ext x; simp only [mem_ofPred_eq]
    exact and_congr_right fun _ ↦
      ⟨fun h y hy ↦ h ▸ hle_P y hy,
       fun hmax ↦ le_antisymm (hle_P x ‹_›)
         (hlu ▸ hmax u (hPV ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hu)))⟩
  · rw [Convex.affineDim_def]
    have hsp : vectorSpan ℝ (segment ℝ u v) = ℝ ∙ (v - u) := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr
        (vsub_mem_vectorSpan ℝ (right_mem_segment ℝ u v) (left_mem_segment ℝ u v))))
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ⟨a₁, b₁, -, -, hab₁, rfl⟩, b, ⟨a₂, b₂, -, -, hab₂, rfl⟩, rfl⟩
      have hdiff : (a₁ • u + b₁ • v) -ᵥ (a₂ • u + b₂ • v) = (b₁ - b₂) • (v - u) := by
        rw [vsub_eq_sub, show a₁ = 1 - b₁ by linarith, show a₂ = 1 - b₂ by linarith]; module
      change (a₁ • u + b₁ • v) -ᵥ (a₂ • u + b₂ • v) ∈ ℝ ∙ (v - u)
      rw [hdiff]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
    rw [hsp, finrank_span_singleton (sub_ne_zero.mpr huv.symm)]

/-- Every facet of `P` is cut out by some vertex `u ∈ U` of a scaled polar vertex set. -/
lemma spFacet_eq_inter_dualVert_of_halfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} {U : Finset E} {C : ℝ}
    (hC : 0 < C) (hP_poly : Convex.IsPolytope P) (h0P : (0 : E) ∈ interior P)
    (hU_ext : (convexHull ℝ (U : Set E)).extremePoints ℝ = (U : Set E))
    (hQ_eq : convexHull ℝ (U : Set E) = C • InnerProductSpace.oneSidedPolar P)
    {H : Set E} (hH : Convex.IsFacet P H) : ∃ u ∈ U, H = {x ∈ P | ⟪x, u⟫ = C} := by
  have : Nontrivial E := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hdimP : Convex.affineDim P = 0 :=
      Convex.affineDim_eq_zero_iff_subsingleton.mpr Set.subsingleton_of_subsingleton
    have hfac := hH.2.2.2; omega
  obtain ⟨w, hw_ext, hw_df⟩ :=
    Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP_poly h0P hH
  have hw_img : w ∈ (C⁻¹ • ·) '' (U : Set E) := by
    have hpol : InnerProductSpace.oneSidedPolar P = C⁻¹ • convexHull ℝ (U : Set E) := by
      rw [hQ_eq, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
    rw [hpol] at hw_ext
    let sc : E ≃ᵃ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E C⁻¹ (inv_ne_zero hC.ne')).toAffineEquiv
    have hsc_img (S : Set E) : (sc : E → E) '' S = C⁻¹ • S := by
      ext y; simp only [mem_image, mem_smul_set]; rfl
    rw [← hsc_img, ← extremePoints_image_affineEquiv sc, hU_ext, hsc_img] at hw_ext
    simpa [mem_smul_set] using hw_ext
  rcases hw_img with ⟨u, huU, rfl⟩
  refine ⟨u, Finset.mem_coe.mp huU, ?_⟩
  have hinv := Convex.dualFace_dualFace_of_zero_mem_interior hP_poly h0P hH.isFace
  rw [hw_df] at hinv; rw [← hinv]; ext x
  simp only [Convex.mem_dualFace_iff, mem_singleton_iff, forall_eq, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm]
  exact ⟨fun h ↦ by have := congrArg (C * ·) h; rwa [← mul_assoc, mul_inv_cancel₀ hC.ne',
    one_mul, mul_one] at this, fun h ↦ by rw [h, inv_mul_cancel₀ hC.ne']⟩

/-- Linear isometries preserve `Convex.affineDim`. -/
lemma spAffineDim_image_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E ≃ₗᵢ[ℝ] E) (S : Set E) :
    Convex.affineDim ((g : E → E) '' S) = Convex.affineDim S := by
  rw [Convex.affineDim_def, Convex.affineDim_def]
  have hmap : vectorSpan ℝ ((g : E → E) '' S) =
      (vectorSpan ℝ S).map g.toLinearEquiv.toLinearMap := by
    simpa [LinearIsometryEquiv.coe_toLinearEquiv] using
      (g.toLinearEquiv.toLinearMap.toAffineMap.map_vectorSpan (s := S)).symm
  rw [hmap, g.toLinearEquiv.finrank_map_eq]

/-- Linear isometries preserving `P` preserve `k`-faces of `P`. -/
lemma spIsKFace_image_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P F : Set E} (g : E ≃ₗᵢ[ℝ] E) (hgP : (g : E → E) '' P = P)
    {i : ℕ} (hF : Convex.IsKFace P i F) : Convex.IsKFace P i ((g : E → E) '' F) := by
  obtain ⟨hface, hne, hdim⟩ := Convex.isKFace_iff.mp hF
  rw [Convex.isFace_iff] at hface
  have hface' : Convex.IsFace P ((g : E → E) '' F) := by
    rw [Convex.isFace_iff, ← hgP]
    exact hface.image_continuousAffineEquiv g.toAffineIsometryEquiv.toContinuousAffineEquiv
  exact Convex.isKFace_iff.mpr ⟨hface', hne.image _,
    (spAffineDim_image_linearIsometryEquiv g F).trans hdim⟩

/-- A `0`-face of a polytope is a vertex singleton. -/
lemma spKFace_zero_eq_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F : Set E} (hK : Convex.IsKFace P 0 F) :
    ∃ v ∈ P.extremePoints ℝ, F = {v} := by
  obtain ⟨hF, hFne, hdim⟩ := Convex.isKFace_iff.mp hK
  obtain ⟨v, hvF⟩ := hFne
  have hFv : F = {v} := Subset.antisymm
    (fun w hw ↦ mem_singleton_iff.mpr ((Convex.affineDim_eq_zero_iff_subsingleton.mp hdim) hw hvF))
    (singleton_subset_iff.mpr hvF)
  have hv_ext : v ∈ P.extremePoints ℝ := by
    have := hF.isExtreme; rwa [hFv, isExtreme_singleton] at this
  exact ⟨v, hv_ext, hFv⟩

/-- Classify a `0`-face and `1`-face nested inside a triangular `2`-face with vertices `a, b, c`. -/
lemma spTriangle_face_classify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {T : Set E} (hT_face : Convex.IsFace P T) (hT_dim : Convex.affineDim T = 2)
    (hT_ext : P.extremePoints ℝ ∩ T = {a, b, c})
    {F₁ F₀ : Set E} (hF₁ : Convex.IsKFace P 1 F₁) (hF₀ : Convex.IsKFace P 0 F₀)
    (h01 : F₀ ⊆ F₁) (h1T : F₁ ⊆ T) :
    ∃ v ∈ ({a, b, c} : Set E), ∃ w ∈ ({a, b, c} : Set E),
      v ≠ w ∧ F₀ = {v} ∧ F₁ = segment ℝ v w := by
  obtain ⟨v, hv_ext, rfl⟩ := spKFace_zero_eq_singleton hF₀
  have hvT : v ∈ P.extremePoints ℝ ∩ T := ⟨hv_ext, h1T (h01 (mem_singleton v))⟩
  rw [hT_ext] at hvT
  have hF₁_face := (Convex.isKFace_iff.mp hF₁).1
  have hF₁_dim := (Convex.isKFace_iff.mp hF₁).2.2
  let S := P.extremePoints ℝ ∩ F₁
  have hF₁_hull : F₁ = convexHull ℝ S := Convex.IsFace.eq_convexHull_extremePoints hP hF₁_face
  have hS_sub : S ⊆ {a, b, c} := fun x hx ↦ hT_ext ▸ ⟨hx.1, h1T hx.2⟩
  have hvS : v ∈ S := ⟨hv_ext, h01 (mem_singleton v)⟩
  have hSne : S ≠ {a, b, c} := fun heq ↦ by
    have hTeq : T = F₁ := by
      rw [Convex.IsFace.eq_convexHull_extremePoints hP hT_face, hT_ext, hF₁_hull, heq]
    rw [hTeq] at hT_dim; omega
  obtain ⟨w, hwS, hwv⟩ : ∃ w ∈ S, w ≠ v := by
    by_contra hnone; push Not at hnone
    have hSeq : S = {v} := Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (hnone x hx))
      (singleton_subset_iff.mpr hvS)
    rw [hSeq, convexHull_singleton] at hF₁_hull
    rw [hF₁_hull, Convex.affineDim_singleton] at hF₁_dim; omega
  have hS_eq : S = {v, w} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (pair_subset hvS hwS)
    by_contra hnot; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have hsub3 : ({v, w, x} : Set E) ⊆ S := by
      rintro z (rfl | rfl | rfl); exacts [hvS, hwS, hx]
    have hcard_abc : ({a, b, c} : Set E).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
    have hcard_vwx : ({v, w, x} : Set E).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hwv, Ne.symm hnot.1]),
        Set.ncard_pair (Ne.symm hnot.2)]
    have habc_fin : ({a, b, c} : Set E).Finite := by simp
    have hvwx_eq := Set.eq_of_subset_of_ncard_le (hsub3.trans hS_sub) (by omega) habc_fin
    exact hSne (Subset.antisymm hS_sub (hvwx_eq ▸ hsub3))
  refine ⟨v, hvT, w, hS_sub hwS, hwv.symm, rfl, ?_⟩
  rw [hF₁_hull, hS_eq, convexHull_pair]

/-- Orbit-to-base-flag criterion for `Convex.IsRegularPolytope`. -/
lemma spIsRegularPolytope_of_orbit_base_flag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    (hfull : Convex.IsFullDimensional P) (C₀ : Set (Set E))
    (hstep : ∀ C : Set (Set E), Convex.IsFlag P C →
      ∃ g : E ≃ₗᵢ[ℝ] E, (g : E → E) '' P = P ∧
        (Set.image g.toAffineIsometryEquiv) '' C = C₀) :
    Convex.IsRegularPolytope P := by
  refine ⟨hP, hfull.nonempty, fun C₁ C₂ hC₁ hC₂ ↦ ?_⟩
  obtain ⟨g₁, hg₁P, hg₁C⟩ := hstep C₁ hC₁
  obtain ⟨g₂, hg₂P, hg₂C⟩ := hstep C₂ hC₂
  let g : E ≃ᵃⁱ[ℝ] E := (g₁.trans g₂.symm).toAffineIsometryEquiv
  have hg_img (S : Set E) : g '' S = (g₂.symm : E → E) '' ((g₁ : E → E) '' S) := by
    ext x; simp only [g, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      LinearIsometryEquiv.trans_apply, mem_image, exists_exists_and_eq_and]
  have hg₂_symm_P : (g₂.symm : E → E) '' P = P := by nth_rw 1 [← hg₂P]; ext x; simp
  have hgP : g '' P = P := by rw [hg_img, hg₁P, hg₂_symm_P]
  have hgC : (Set.image g) '' C₁ = C₂ := by
    have hcomp : (Set.image g) '' C₁ = (Set.image g₂.symm.toAffineIsometryEquiv) ''
        ((Set.image g₁.toAffineIsometryEquiv) '' C₁) := by
      ext F; simp only [mem_image, exists_exists_and_eq_and,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv]
      exact exists_congr fun G ↦ and_congr_right fun _ ↦ by rw [hg_img]
    have hret : (Set.image g₂.symm.toAffineIsometryEquiv) ''
        ((Set.image g₂.toAffineIsometryEquiv) '' C₂) = C₂ := by
      ext F; simp only [mem_image, exists_exists_and_eq_and,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv]; constructor
      · rintro ⟨G, hG, rfl⟩; convert hG using 1; ext x; simp
      · intro hF; refine ⟨F, hF, ?_⟩; ext x; simp
    rw [hcomp, hg₁C, ← hg₂C, hret]
  exact ⟨g, hgP, hgC⟩

end Papers.arxiv_2505_18669
