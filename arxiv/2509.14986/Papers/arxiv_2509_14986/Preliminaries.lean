module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Eduardo Lucas,
   Javier Martín Goñi, "A discrete approach to Zhang's projection inequality",
   arXiv:2509.14986 (v1), https://arxiv.org/abs/2509.14986v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.Geometry.Symmetrization.Basic
public import PaperLib.Geometry.Convex.LatticeBrunnMinkowski.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Preliminaries for Discrete Approaches to Zhang's Projection Inequality

Coordinate decomposition `ℝ^n = ℝ^{n-1} × ℝ` along `e_n`, 1D fiber slices and fiber lengths, the
hybrid measure `dμ = dG_{n-1} ⊗ dm_1` with hypograph identities, Steiner symmetrization
`S_{e_n}(K)` for bounded convex sets, and the Section 4 preliminary lemmas (`lem:MuSteiner`,
`lem:muyGn` with TikZ `fig:1`, and opening examples) from Alonso-Gutiérrez, Lucas, and
Martín Goñi (`arXiv:2509.14986`, v1).
-/

@[expose] public section

namespace Papers.arxiv_2509_14986

open Convex Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise Topology

/-! ### 1. Coordinate Decomposition `ℝ^n = ℝ^{n-1} × ℝ` -/

section CoordinateDecomposition

/-- Orthogonal coordinate projection `P_{e_n^\perp} : ℝ^n →L[ℝ] ℝ^{n-1}`. -/
noncomputable def projCoord (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin (n - 1) ↦ x (Fin.castLE (Nat.sub_le n 1) i))
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

@[simp] theorem projCoord_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    projCoord n x i = x (Fin.castLE (Nat.sub_le n 1) i) := rfl

/-- Isometric embedding `ℝ^{n-1} →L[ℝ] ℝ^n` into `e_n^\perp`. -/
noncomputable def embedHyperplane (n : ℕ) :
    EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (fun j : Fin n ↦ if h : j.1 < n - 1 then y ⟨j.1, h⟩ else 0)
      map_add' := fun _ _ ↦ by
        ext j; simp only [PiLp.add_apply]; by_cases h : j.1 < n - 1 <;> simp [h]
      map_smul' := fun _ _ ↦ by
        ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        by_cases h : j.1 < n - 1 <;> simp [h] }

theorem embedHyperplane_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin (n - 1))) (j : Fin n) :
    embedHyperplane n y j = if h : j.1 < n - 1 then y ⟨j.1, h⟩ else 0 := rfl
@[simp] theorem projCoord_embedHyperplane (n : ℕ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    projCoord n (embedHyperplane n y) = y := by
  ext i; simp [projCoord_apply, embedHyperplane_apply, i.isLt]
theorem projCoord_surjective (n : ℕ) : Function.Surjective (projCoord n) :=
  fun y ↦ ⟨embedHyperplane n y, projCoord_embedHyperplane n y⟩
theorem embedHyperplane_injective (n : ℕ) : Function.Injective (embedHyperplane n) :=
  fun _ _ h ↦ by simpa using congrArg (projCoord n) h
theorem isBounded_projCoord {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) : Bornology.IsBounded (projCoord n '' A) :=
  (projCoord n).lipschitzWith.isBounded_image hA

/-- The coordinate projection of a convex body is a convex body (including at `n = 1`). -/
theorem isConvexBody_projCoord {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) : IsConvexBody (projCoord n '' K) :=
  ⟨hK.convex.linear_image (projCoord n).toLinearMap, hK.isCompact.image (projCoord n).continuous,
    let ⟨p, hp⟩ := hK.nonempty_interior
    ⟨projCoord n p, interior_maximal (image_mono interior_subset)
      ((projCoord n).toLinearMap.isOpenMap_of_finiteDimensional
        (projCoord_surjective n) _ isOpen_interior) ⟨p, hp, rfl⟩⟩⟩

/-- Append an integer last coordinate `k` to `z : Fin (n - 1) → ℤ`. -/
def snocInt (n : ℕ) (z : Fin (n - 1) → ℤ) (k : ℤ) : Fin n → ℤ :=
  fun j ↦ if h : j.1 < n - 1 then z ⟨j.1, h⟩ else k
/-- Drop the last integer coordinate from `w : Fin n → ℤ`. -/
def initInt (n : ℕ) (w : Fin n → ℤ) : Fin (n - 1) → ℤ :=
  fun i ↦ w (Fin.castLE (Nat.sub_le n 1) i)
@[simp] theorem initInt_snocInt (n : ℕ) (z : Fin (n - 1) → ℤ) (k : ℤ) :
    initInt n (snocInt n z k) = z := funext fun i ↦ by simp [initInt, snocInt, i.isLt]
theorem projCoord_intVecToEuclidean (n : ℕ) (w : Fin n → ℤ) :
    projCoord n (intVecToEuclidean n w) = intVecToEuclidean (n - 1) (initInt n w) := by ext i; rfl

/-- The `(n - 1)`-dimensional open unit cube `C_{n-1} = (-1, 1)^{n-1} × {0} ⊆ ℝ^n`. -/
noncomputable def embeddedOpenCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  embedHyperplane n '' openSymmUnitCube (n - 1)
theorem zero_mem_embeddedOpenCube (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ embeddedOpenCube n :=
  ⟨0, zero_mem_openSymmUnitCube (n - 1), map_zero _⟩
theorem isBounded_embeddedOpenCube (n : ℕ) : Bornology.IsBounded (embeddedOpenCube n) :=
  (embedHyperplane n).lipschitzWith.isBounded_image (isBounded_openSymmUnitCube (n - 1))
theorem convex_embeddedOpenCube (n : ℕ) : Convex ℝ (embeddedOpenCube n) :=
  (convex_openSymmUnitCube (n - 1)).linear_image (embedHyperplane n).toLinearMap
@[simp] theorem projCoord_image_embeddedOpenCube (n : ℕ) :
    projCoord n '' embeddedOpenCube n = openSymmUnitCube (n - 1) := by
  rw [embeddedOpenCube, ← image_comp, show projCoord n ∘ embedHyperplane n = id from
    funext (projCoord_embedHyperplane n), image_id]
theorem projCoord_image_add_embeddedOpenCube (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    projCoord n '' (A + embeddedOpenCube n) = projCoord n '' A + openSymmUnitCube (n - 1) := by
  rw [image_add (projCoord n), projCoord_image_embeddedOpenCube]

section
variable (n : ℕ) [NeZero n]

/-- The last coordinate index `n - 1` in `Fin n` for `n ≥ 1`. -/
def lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
@[simp] theorem lastIdx_val : (lastIdx n : ℕ) = n - 1 := rfl
private theorem eq_lastIdx_of_not_lt {j : Fin n} (h : ¬ j.1 < n - 1) : j = lastIdx n :=
  Fin.ext (by have := j.isLt; rw [lastIdx_val]; omega)

/-- The last canonical basis vector `e_n ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lastBasisVec : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (lastIdx n) (1 : ℝ)
theorem lastBasisVec_def : lastBasisVec n = EuclideanSpace.single (lastIdx n) (1 : ℝ) := rfl
@[simp] theorem lastBasisVec_apply (i : Fin n) :
    lastBasisVec n i = if i = lastIdx n then 1 else 0 := by rw [lastBasisVec_def, PiLp.single_apply]
theorem lastBasisVec_apply_lastIdx : lastBasisVec n (lastIdx n) = 1 := by simp
@[simp] theorem norm_lastBasisVec : ‖lastBasisVec n‖ = 1 := by
  simp [lastBasisVec_def, PiLp.norm_single]
theorem lastBasisVec_ne_zero : lastBasisVec n ≠ 0 := fun h ↦ by
  have h1 := norm_lastBasisVec n; rw [h, norm_zero] at h1; norm_num at h1
@[simp] theorem inner_lastBasisVec (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, lastBasisVec n⟫_ℝ = x (lastIdx n) := by
  simp [lastBasisVec_def, EuclideanSpace.inner_single_right]
@[simp] theorem inner_lastBasisVec_left (x : EuclideanSpace ℝ (Fin n)) :
    ⟪lastBasisVec n, x⟫_ℝ = x (lastIdx n) := by rw [real_inner_comm, inner_lastBasisVec]
@[simp] theorem projCoord_lastBasisVec : projCoord n (lastBasisVec n) = 0 := by
  ext i; simp [show Fin.castLE (Nat.sub_le n 1) i ≠ lastIdx n from
    fun h ↦ Nat.ne_of_lt i.isLt (congrArg Fin.val h)]
@[simp] theorem embedHyperplane_apply_lastIdx (y : EuclideanSpace ℝ (Fin (n - 1))) :
    embedHyperplane n y (lastIdx n) = 0 := by rw [embedHyperplane_apply]; simp
theorem inner_embedHyperplane_lastBasisVec (y : EuclideanSpace ℝ (Fin (n - 1))) :
    ⟪embedHyperplane n y, lastBasisVec n⟫_ℝ = 0 := by
  rw [inner_lastBasisVec, embedHyperplane_apply_lastIdx]

theorem embedHyperplane_add_lastIdx_smul (x : EuclideanSpace ℝ (Fin n)) :
    embedHyperplane n (projCoord n x) + x (lastIdx n) • lastBasisVec n = x := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, embedHyperplane_apply,
    lastBasisVec_apply]
  by_cases h : j.1 < n - 1
  · simp [h, show j ≠ lastIdx n from fun heq ↦ by rw [heq, lastIdx_val] at h; exact lt_irrefl _ h]
  · simp [eq_lastIdx_of_not_lt n h]

theorem orthComplProj_lastBasisVec (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanGeometry.orthComplProj (lastBasisVec n) x = embedHyperplane n (projCoord n x) := by
  rw [EuclideanGeometry.orthComplProj_apply_of_norm_eq_one (norm_lastBasisVec n),
    inner_lastBasisVec_left]
  exact sub_eq_of_eq_add (embedHyperplane_add_lastIdx_smul n x).symm

@[simp] theorem norm_embedHyperplane (y : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖embedHyperplane n y‖ = ‖y‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hsq : ‖embedHyperplane (m + 1) y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have h0 : embedHyperplane (m + 1) y (Fin.last m) = 0 := embedHyperplane_apply_lastIdx (m + 1) y
    have h1 : ∀ i : Fin m, embedHyperplane (m + 1) y i.castSucc = y i := fun i ↦ by
      rw [embedHyperplane_apply]; simp [i.isLt]
    simp [h0, h1]
  nlinarith [norm_nonneg (embedHyperplane (m + 1) y), norm_nonneg y]

private theorem norm_sq_coordSplit (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    ‖embedHyperplane n y + t • lastBasisVec n‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, norm_embedHyperplane, norm_smul, norm_lastBasisVec, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_smul_right, inner_embedHyperplane_lastBasisVec]; ring

/-- Continuous linear equivalence splitting `ℝ^n` into `ℝ^{n-1} × ℝ`. -/
noncomputable def coordSplitEquiv :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) × ℝ where
  toFun x := (projCoord n x, x (lastIdx n))
  invFun p := embedHyperplane n p.1 + p.2 • lastBasisVec n
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv := embedHyperplane_add_lastIdx_smul n
  right_inv _ := by ext <;> simp
  continuous_toFun :=
    (projCoord n).continuous.prodMk (EuclideanSpace.proj (lastIdx n)).continuous
  continuous_invFun :=
    ((embedHyperplane n).continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
@[simp] theorem coordSplitEquiv_apply (x : EuclideanSpace ℝ (Fin n)) :
    coordSplitEquiv n x = (projCoord n x, x (lastIdx n)) := rfl
@[simp] theorem coordSplitEquiv_symm_apply (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    (coordSplitEquiv n).symm p = embedHyperplane n p.1 + p.2 • lastBasisVec n := rfl

/-- `coordSplitEquiv n` preserves Lebesgue measure from `ℝ^n` to `ℝ^{n-1} × ℝ`. -/
theorem measurePreserving_coordSplitEquiv :
    MeasurePreserving (coordSplitEquiv n) volume (volume.prod volume) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have h := (((PiLp.volume_preserving_toLp (Fin m)).prod (MeasurePreserving.id volume)).comp
    Measure.measurePreserving_swap).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).comp
      (PiLp.volume_preserving_ofLp (Fin (m + 1))))
  have heq : ((Prod.map (WithLp.toLp 2) id ∘ Prod.swap) ∘
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)) ∘ WithLp.ofLp) =
      ⇑(coordSplitEquiv (m + 1)) := funext fun x ↦ Prod.ext (by
    ext i; exact congrArg (fun k ↦ x k) (by ext; simp [Fin.succAbove_last])) rfl
  rwa [heq] at h
theorem measurePreserving_coordSplitEquiv_symm :
    MeasurePreserving (coordSplitEquiv n).symm (volume.prod volume) volume :=
  (measurePreserving_coordSplitEquiv n).symm (coordSplitEquiv n).toHomeomorph.toMeasurableEquiv
end

theorem embedHyperplane_projCoord_of_mem_orth {n : ℕ} [NeZero n] (y : (ℝ ∙ lastBasisVec n)ᗮ) :
    embedHyperplane n (projCoord n y.1) = y.1 := by
  have hy0 : y.1 (lastIdx n) = 0 := by
    rw [← inner_lastBasisVec]; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
  simpa [hy0] using embedHyperplane_add_lastIdx_smul n y.1

section
variable (n : ℕ) [NeZero n]

/-- Linear isometry equivalence identifying `(ℝ ∙ e_n)ᗮ` with `ℝ^{n-1}`. -/
noncomputable def hyperplaneEquiv :
    (ℝ ∙ lastBasisVec n)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) where
  toFun y := projCoord n y.1
  invFun z := ⟨embedHyperplane n z,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (inner_embedHyperplane_lastBasisVec n z)⟩
  map_add' _ _ := map_add (projCoord n) _ _
  map_smul' _ _ := map_smul (projCoord n) _ _
  left_inv y := Subtype.ext (embedHyperplane_projCoord_of_mem_orth y)
  right_inv := projCoord_embedHyperplane n
  norm_map' y := by
    change ‖projCoord n y.1‖ = ‖y.1‖
    rw [← norm_embedHyperplane n, embedHyperplane_projCoord_of_mem_orth y]
@[simp] theorem hyperplaneEquiv_apply (y : (ℝ ∙ lastBasisVec n)ᗮ) :
    hyperplaneEquiv n y = projCoord n y.1 := rfl
@[simp] theorem hyperplaneEquiv_symm_apply (z : EuclideanSpace ℝ (Fin (n - 1))) :
    ((hyperplaneEquiv n).symm z : EuclideanSpace ℝ (Fin n)) = embedHyperplane n z := rfl

/-- `K.projArea e_n` equals the `(n - 1)`-dimensional Lebesgue volume of `projCoord n '' K`. -/
theorem projArea_lastBasisVec_eq_volumeReal_projCoord
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    K.projArea (lastBasisVec n) = volume.real (projCoord n '' (K : Set _)) := by
  rw [ConvexBody.projArea_def, norm_lastBasisVec, one_mul, measureReal_def, measureReal_def]
  have hpre : (hyperplaneEquiv n).toMeasurableEquiv ⁻¹' (projCoord n '' (K : Set _)) =
      Subtype.val ⁻¹' ((ℝ ∙ lastBasisVec n)ᗮ.starProjection '' (K : Set _)) := by
    ext y; simp only [mem_preimage, mem_image, LinearIsometryEquiv.coe_toMeasurableEquiv,
      hyperplaneEquiv_apply, ← EuclideanGeometry.orthComplProj_def]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by
        rw [orthComplProj_lastBasisVec, hxy, embedHyperplane_projCoord_of_mem_orth]⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by
        rw [orthComplProj_lastBasisVec] at hxy; simpa using congrArg (projCoord n) hxy⟩⟩
  rw [← hpre, (hyperplaneEquiv n).measurePreserving.measure_preimage_equiv
    (f := (hyperplaneEquiv n).toMeasurableEquiv)]

/-- Extract the last integer coordinate of `w : Fin n → ℤ`. -/
def lastInt (w : Fin n → ℤ) : ℤ := w (lastIdx n)
@[simp] theorem lastInt_snocInt (z : Fin (n - 1) → ℤ) (k : ℤ) :
    lastInt n (snocInt n z k) = k := by simp [lastInt, snocInt]
@[simp] theorem snocInt_initInt_lastInt (w : Fin n → ℤ) :
    snocInt n (initInt n w) (lastInt n w) = w := funext fun j ↦ by
  simp only [snocInt, initInt, lastInt]; split_ifs with h <;> [rfl; rw [eq_lastIdx_of_not_lt n h]]
/-- Equivalence `(Fin n → ℤ) ≃ (Fin (n - 1) → ℤ) × ℤ` splitting off the last coordinate. -/
def intSplitEquiv : (Fin n → ℤ) ≃ (Fin (n - 1) → ℤ) × ℤ where
  toFun w := (initInt n w, lastInt n w)
  invFun p := snocInt n p.1 p.2
  left_inv := snocInt_initInt_lastInt n
  right_inv p := Prod.ext (initInt_snocInt n p.1 p.2) (lastInt_snocInt n p.1 p.2)

theorem intVecToEuclidean_snocInt (z : Fin (n - 1) → ℤ) (k : ℤ) :
    intVecToEuclidean n (snocInt n z k) =
      embedHyperplane n (intVecToEuclidean (n - 1) z) + (k : ℝ) • lastBasisVec n := by
  ext j; by_cases h : j.1 < n - 1
  · simp [intVecToEuclidean_apply, embedHyperplane_apply, snocInt, h,
      show j ≠ lastIdx n from fun heq ↦ by rw [heq, lastIdx_val] at h; exact lt_irrefl _ h]
  · simp [intVecToEuclidean_apply, embedHyperplane_apply, snocInt, eq_lastIdx_of_not_lt n h]
theorem coordSplitEquiv_intVecToEuclidean (w : Fin n → ℤ) :
    coordSplitEquiv n (intVecToEuclidean n w) =
      (intVecToEuclidean (n - 1) (initInt n w), (lastInt n w : ℝ)) :=
  Prod.ext (projCoord_intVecToEuclidean n w) rfl
end

theorem mem_embeddedOpenCube_iff {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ embeddedOpenCube n ↔ projCoord n x ∈ openSymmUnitCube (n - 1) ∧ x (lastIdx n) = 0 :=
  ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨by simpa using hy, embedHyperplane_apply_lastIdx n y⟩,
   fun ⟨hy, hx0⟩ ↦ ⟨projCoord n x, hy, by simpa [hx0] using embedHyperplane_add_lastIdx_smul n x⟩⟩

end CoordinateDecomposition

/-! ### 2. Fiber Slices & Lengths (`\vol_1(K ∩ (y + ⟨e_n⟩))`) -/

section FiberSlices

/-- One-dimensional fiber slice `{t : ℝ | embedHyperplane n y + t • e_n ∈ A}`. -/
def fiberSlice (n : ℕ) [NeZero n] (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin (n - 1))) : Set ℝ :=
  {t : ℝ | embedHyperplane n y + t • lastBasisVec n ∈ A}
/-- One-dimensional fiber length `\vol_1(A ∩ (y + ⟨e_n⟩))`. -/
noncomputable def fiberLength (n : ℕ) [NeZero n] (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin (n - 1))) : ℝ := volume.real (fiberSlice n A y)
theorem fiberLength_def (n : ℕ) [NeZero n] (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin (n - 1))) : fiberLength n A y = volume.real (fiberSlice n A y) :=
  rfl

private theorem isometry_lineEmbed (n : ℕ) [NeZero n] (y : EuclideanSpace ℝ (Fin (n - 1))) :
    Isometry (fun t : ℝ ↦ embedHyperplane n y + t • lastBasisVec n) :=
  Isometry.of_dist_eq fun _ _ ↦ by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, norm_lastBasisVec,
      mul_one, Real.norm_eq_abs, Real.dist_eq]

variable {n : ℕ} [NeZero n] {A B K : Set (EuclideanSpace ℝ (Fin n))}

@[simp] theorem mem_fiberSlice_iff {y : EuclideanSpace ℝ (Fin (n - 1))} {t : ℝ} :
    t ∈ fiberSlice n A y ↔ embedHyperplane n y + t • lastBasisVec n ∈ A := Iff.rfl

theorem fiberSlice_convex (hA : Convex ℝ A) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    Convex ℝ (fiberSlice n A y) := fun s hs t ht a b ha hb hab ↦ by
  rw [mem_fiberSlice_iff] at hs ht ⊢; convert hA hs ht ha hb hab using 1
  calc embedHyperplane n y + (a * s + b * t) • lastBasisVec n
      = (a + b) • embedHyperplane n y + (a * s + b * t) • lastBasisVec n := by rw [hab, one_smul]
    _ = _ := by module
theorem fiberSlice_isCompact (hA : IsCompact A) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    IsCompact (fiberSlice n A y) := (isometry_lineEmbed n y).isClosedEmbedding.isCompact_preimage hA
theorem fiberSlice_isBounded (hA : Bornology.IsBounded A) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    Bornology.IsBounded (fiberSlice n A y) :=
  let ⟨R, hR⟩ := hA.exists_norm_le
  (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨R, fun t ht ↦ by
    simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (embedHyperplane n y + t • lastBasisVec n) (lastIdx n)).trans (hR _ ht)⟩
theorem fiberSlice_nonempty_iff {y : EuclideanSpace ℝ (Fin (n - 1))} :
    (fiberSlice n A y).Nonempty ↔ y ∈ projCoord n '' A :=
  ⟨fun ⟨_, ht⟩ ↦ ⟨_, ht, by simp⟩, fun ⟨x, hx, h⟩ ↦
    ⟨x (lastIdx n), by rwa [mem_fiberSlice_iff, ← h, embedHyperplane_add_lastIdx_smul]⟩⟩
theorem fiberSlice_eq_empty_of_notMem_projCoord {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : y ∉ projCoord n '' A) : fiberSlice n A y = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (mt fiberSlice_nonempty_iff.mp hy)
theorem fiberSlice_measurableSet_of_convex (hA : Convex ℝ A) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    MeasurableSet (fiberSlice n A y) := (fiberSlice_convex hA y).ordConnected.measurableSet

private theorem Ioo_subset_and_subset_Icc {I : Set ℝ}
    (hIc : Convex ℝ I) (hIb : Bornology.IsBounded I) (hIne : I.Nonempty) :
    Ioo (sInf I) (sSup I) ⊆ I ∧ I ⊆ Icc (sInf I) (sSup I) :=
  ⟨fun _ ht ↦ let ⟨_, ha, h1⟩ := exists_lt_of_csInf_lt hIne ht.1
      let ⟨_, hb, h2⟩ := exists_lt_of_lt_csSup hIne ht.2
      hIc.ordConnected.out ha hb ⟨h1.le, h2.le⟩,
   fun _ ht ↦ ⟨csInf_le hIb.bddBelow ht, le_csSup hIb.bddAbove ht⟩⟩
private theorem volume_eq_ofReal_sSup_sub_sInf {I : Set ℝ}
    (hIc : Convex ℝ I) (hIb : Bornology.IsBounded I) (hIne : I.Nonempty) :
    volume I = ENNReal.ofReal (sSup I - sInf I) :=
  have ⟨h1, h2⟩ := Ioo_subset_and_subset_Icc hIc hIb hIne
  le_antisymm ((measure_mono h2).trans_eq Real.volume_Icc)
    (Real.volume_Ioo.symm.trans_le (measure_mono h1))

theorem fiberLength_eq_sSup_sub_sInf (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K)
    {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : y ∈ projCoord n '' K) :
    fiberLength n K y = sSup (fiberSlice n K y) - sInf (fiberSlice n K y) := by
  have hne := fiberSlice_nonempty_iff.mpr hy; have hIb := fiberSlice_isBounded hKb y
  rw [fiberLength_def, measureReal_def,
    volume_eq_ofReal_sSup_sub_sInf (fiberSlice_convex hKc y) hIb hne,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (csInf_le_csSup hne hIb.bddBelow hIb.bddAbove))]
theorem fiberLength_nonneg (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin (n - 1))) : 0 ≤ fiberLength n A y := measureReal_nonneg
theorem fiberLength_mono (hAB : A ⊆ B) (hBb : Bornology.IsBounded B)
    (y : EuclideanSpace ℝ (Fin (n - 1))) : fiberLength n A y ≤ fiberLength n B y :=
  measureReal_mono (fun _ ht ↦ hAB ht) (fiberSlice_isBounded hBb y).measure_lt_top.ne
theorem fiberLength_eq_zero_of_notMem_projCoord {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : y ∉ projCoord n '' A) : fiberLength n A y = 0 := by
  rw [fiberLength_def, fiberSlice_eq_empty_of_notMem_projCoord hy, measureReal_empty]

theorem fiberSlice_smul_pos (A : Set (EuclideanSpace ℝ (Fin n))) {c : ℝ} (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin (n - 1))) : fiberSlice n (c • A) (c • y) = c • fiberSlice n A y := by
  ext t; simp only [mem_fiberSlice_iff, mem_smul_set]
  exact ⟨fun ⟨x, hx, hcx⟩ ↦ ⟨c⁻¹ * t, by rwa [show embedHyperplane n y + (c⁻¹ * t) •
        lastBasisVec n = x from smul_right_injective _ hc.ne' (by
          dsimp only; rw [smul_add, ← map_smul, smul_smul, mul_inv_cancel_left₀ hc.ne', hcx])],
      mul_inv_cancel_left₀ hc.ne' t⟩,
    fun ⟨_, hs, h⟩ ↦ ⟨_, hs, by rw [← h, smul_add, map_smul, smul_smul]; rfl⟩⟩
theorem fiberLength_smul_pos (A : Set (EuclideanSpace ℝ (Fin n))) {c : ℝ} (hc : 0 < c)
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    fiberLength n (c • A) (c • y) = c * fiberLength n A y := by
  rw [fiberLength_def, fiberSlice_smul_pos A hc y, measureReal_def,
    Measure.addHaar_smul_of_nonneg volume hc.le, Module.finrank_self, pow_one,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← measureReal_def, fiberLength_def]

theorem fiberLength_vadd (v : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    fiberLength n (v +ᵥ A) y = fiberLength n A (y - projCoord n v) := by
  have hslice : fiberSlice n (v +ᵥ A) y = v (lastIdx n) +ᵥ fiberSlice n A (y - projCoord n v) := by
    ext t; simp only [mem_fiberSlice_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    rw [show -v + (embedHyperplane n y + t • lastBasisVec n) =
        embedHyperplane n (y - projCoord n v) + (-v (lastIdx n) + t) • lastBasisVec n by
      rw [map_sub, add_smul, neg_smul]; conv_lhs => rw [← embedHyperplane_add_lastIdx_smul n v]
      abel]
  rw [fiberLength_def, hslice, measureReal_def, measure_vadd, ← measureReal_def, fiberLength_def]
theorem fiberLength_vadd_embedHyperplane (v : EuclideanSpace ℝ (Fin (n - 1)))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    fiberLength n (embedHyperplane n v +ᵥ A) y = fiberLength n A (y - v) := by
  rw [fiberLength_vadd, projCoord_embedHyperplane]
theorem fiberLength_vadd_lastBasisVec (r : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    fiberLength n (r • lastBasisVec n +ᵥ A) y = fiberLength n A y := by
  rw [fiberLength_vadd, map_smul, projCoord_lastBasisVec, smul_zero, sub_zero]

/-- Concavity of `y ↦ fiberLength n K y` on `P_{e_n^\perp}(K)` for bounded convex `K`. -/
theorem concaveOn_fiberLength (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K) :
    ConcaveOn ℝ (projCoord n '' K) (fiberLength n K) := by
  have hP := hKc.linear_image (projCoord n).toLinearMap
  refine ⟨hP, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  set I₁ := fiberSlice n K y₁; set I₂ := fiberSlice n K y₂
  set I := fiberSlice n K (a • y₁ + b • y₂)
  have hne₁ := fiberSlice_nonempty_iff.mpr hy₁; have hne₂ := fiberSlice_nonempty_iff.mpr hy₂
  have hIb := fiberSlice_isBounded hKb (a • y₁ + b • y₂)
  have hcomb : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, a * t₁ + b * t₂ ∈ I := fun t₁ ht₁ t₂ ht₂ ↦ by
    rw [mem_fiberSlice_iff] at ht₁ ht₂ ⊢; convert hKc ht₁ ht₂ ha hb hab using 1
    rw [map_add, map_smul, map_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
  have hsup1 : ∀ {c : ℝ} {S : Set ℝ} {M : ℝ}, 0 ≤ c → S.Nonempty → (∀ t ∈ S, c * t ≤ M) →
      c * sSup S ≤ M := fun hc hS h ↦ by
    rcases eq_or_lt_of_le hc with rfl | hc'
    · obtain ⟨t, ht⟩ := hS; simpa using h t ht
    · exact (le_div_iff₀' hc').mp (csSup_le hS fun t ht ↦ (le_div_iff₀' hc').mpr (h t ht))
  have hinf1 : ∀ {c : ℝ} {S : Set ℝ} {m : ℝ}, 0 ≤ c → S.Nonempty → (∀ t ∈ S, m ≤ c * t) →
      m ≤ c * sInf S := fun hc hS h ↦ by
    rcases eq_or_lt_of_le hc with rfl | hc'
    · obtain ⟨t, ht⟩ := hS; simpa using h t ht
    · exact (div_le_iff₀' hc').mp (le_csInf hS fun t ht ↦ (div_le_iff₀' hc').mpr (h t ht))
  have hsup : a * sSup I₁ + b * sSup I₂ ≤ sSup I := by
    linarith [hsup1 hb hne₂ fun t₂ ht₂ ↦ le_sub_iff_add_le'.mpr <| le_sub_iff_add_le.mp <|
      hsup1 ha hne₁ fun t₁ ht₁ ↦ le_sub_iff_add_le.mpr (le_csSup hIb.bddAbove (hcomb _ ht₁ _ ht₂))]
  have hinf : sInf I ≤ a * sInf I₁ + b * sInf I₂ := by
    linarith [hinf1 hb hne₂ fun t₂ ht₂ ↦ sub_le_iff_le_add'.mpr <| sub_le_iff_le_add.mp <|
      hinf1 ha hne₁ fun t₁ ht₁ ↦ sub_le_iff_le_add.mpr (csInf_le hIb.bddBelow (hcomb _ ht₁ _ ht₂))]
  rw [smul_eq_mul, smul_eq_mul, fiberLength_eq_sSup_sub_sInf hKc hKb hy₁,
    fiberLength_eq_sSup_sub_sInf hKc hKb hy₂,
    fiberLength_eq_sSup_sub_sInf hKc hKb (hP hy₁ hy₂ ha hb hab)]; linarith

theorem measurable_fiberLength (hA : MeasurableSet A) : Measurable (fiberLength n A) :=
  ENNReal.measurable_toReal.comp
    (measurable_measure_prodMk_left (hA.preimage (coordSplitEquiv n).symm.continuous.measurable))

/-- For compact convex `K`, `fiberLength n K` is upper semicontinuous on `ℝ^{n-1}`. -/
theorem upperSemicontinuous_fiberLength (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    UpperSemicontinuous (fiberLength n K) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]; intro c
  by_cases hc : c ≤ 0
  · rw [show fiberLength n K ⁻¹' Ici c = Set.univ from
      eq_univ_of_forall fun y ↦ hc.trans (fiberLength_nonneg K y)]; exact isClosed_univ
  let P : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p ∈ K ×ˢ K | projCoord n p.1 = projCoord n p.2 ∧ c ≤ p.2 (lastIdx n) - p.1 (lastIdx n)}
  have hP : IsCompact P := (hKc.prod hKc).inter_right <|
    (isClosed_eq ((projCoord n).continuous.comp continuous_fst)
      ((projCoord n).continuous.comp continuous_snd)).inter
    (isClosed_le continuous_const (((EuclideanSpace.proj (lastIdx n)).continuous.comp
      continuous_snd).sub ((EuclideanSpace.proj (lastIdx n)).continuous.comp continuous_fst)))
  rw [show fiberLength n K ⁻¹' Ici c = (fun p ↦ projCoord n p.1) '' P by
    ext y; simp only [mem_preimage, mem_Ici, mem_image]
    refine ⟨fun hy ↦ ?_, fun ⟨⟨x₁, x₂⟩, ⟨⟨hx₁, hx₂⟩, hproj, hdiff⟩, h⟩ ↦ ?_⟩
    · have hyP : y ∈ projCoord n '' K := by
        by_contra hnot; rw [fiberLength_eq_zero_of_notMem_projCoord hnot] at hy; linarith
      have hI := fiberSlice_isCompact hKc y; have hne := fiberSlice_nonempty_iff.mpr hyP
      exact ⟨(embedHyperplane n y + sInf (fiberSlice n K y) • lastBasisVec n,
        embedHyperplane n y + sSup (fiberSlice n K y) • lastBasisVec n),
        ⟨⟨hI.isClosed.csInf_mem hne hI.bddBelow, hI.isClosed.csSup_mem hne hI.bddAbove⟩,
          by simp, by simpa [fiberLength_eq_sSup_sub_sInf hKconv hKc.isBounded hyP] using hy⟩,
        by simp⟩
    · subst h
      exact hdiff.trans <| (show x₂ (lastIdx n) - x₁ (lastIdx n) =
          volume.real (Icc (x₁ (lastIdx n)) (x₂ (lastIdx n))) by
        rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]).trans_le <|
        measureReal_mono (fun _ ht ↦ (fiberSlice_convex hKconv _).ordConnected.out
          (by rwa [mem_fiberSlice_iff, embedHyperplane_add_lastIdx_smul])
          (by rwa [mem_fiberSlice_iff, hproj, embedHyperplane_add_lastIdx_smul]) ht)
          (fiberSlice_isCompact hKc _).measure_lt_top.ne]
  exact (hP.image ((projCoord n).continuous.comp continuous_fst)).isClosed

theorem integrableOn_fiberLength_rpow (hKm : MeasurableSet K) (hKb : Bornology.IsBounded K)
    {q : ℝ} (hq : 0 ≤ q) (s : Set (EuclideanSpace ℝ (Fin (n - 1)))) (hs : volume s ≠ ∞) :
    IntegrableOn (fun y ↦ (fiberLength n K y) ^ q) s volume := by
  obtain ⟨R, hRpos, hR⟩ := hKb.exists_pos_norm_lt
  refine (integrableOn_const (C := (2 * R) ^ q) hs).mono'
    ((measurable_fiberLength hKm).pow_const q).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (fiberLength_nonneg K y) q)]
  refine Real.rpow_le_rpow (fiberLength_nonneg K y)
    ((measureReal_mono (fun t ht ↦ abs_le.mp <| by
        simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (embedHyperplane n y + t • lastBasisVec n) (lastIdx n)).trans
            (hR _ ht).le) isCompact_Icc.measure_lt_top.ne).trans_eq ?_) hq
  rw [measureReal_def, Real.volume_Icc, show R - -R = 2 * R by ring,
    ENNReal.toReal_ofReal (by positivity)]
theorem integrableOn_fiberLength (hKc : IsCompact K) :
    IntegrableOn (fiberLength n K) (projCoord n '' K) volume := by
  simpa using integrableOn_fiberLength_rpow hKc.measurableSet hKc.isBounded zero_le_one
    (projCoord n '' K) (hKc.image (projCoord n).continuous).measure_lt_top.ne

theorem integral_fiberLength_eq_volumeReal_univ (hAm : MeasurableSet A)
    (hAb : Bornology.IsBounded A) : ∫ y, fiberLength n A y = volume.real A := by
  have hpre := hAm.preimage (coordSplitEquiv n).symm.continuous.measurable
  have hm : Measurable (fun y ↦ volume (fiberSlice n A y)) := measurable_measure_prodMk_left hpre
  rw [measureReal_def, show volume A = ∫⁻ y, volume (fiberSlice n A y) ∂volume by
      rw [← (measurePreserving_coordSplitEquiv_symm n).measure_preimage hAm.nullMeasurableSet,
        Measure.prod_apply hpre]; rfl,
    ← integral_toReal hm.aemeasurable
      (ae_of_all _ fun y ↦ (fiberSlice_isBounded hAb y).measure_lt_top)]; rfl
theorem integral_fiberLength_eq_volumeReal (hKc : IsCompact K) :
    ∫ y in projCoord n '' K, fiberLength n K y = volume.real K := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy ↦
      fiberLength_eq_zero_of_notMem_projCoord hy,
    integral_fiberLength_eq_volumeReal_univ hKc.measurableSet hKc.isBounded]

/-- Overlap fiber length: `fiberLength n (K ∩ (r e_n + K)) y = max (fiberLength n K y - r) 0`. -/
theorem fiberLength_inter_vadd_lastBasisVec (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K)
    {r : ℝ} (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    fiberLength n (K ∩ (r • lastBasisVec n +ᵥ K)) y = max (fiberLength n K y - r) 0 := by
  have hslice : fiberSlice n (K ∩ (r • lastBasisVec n +ᵥ K)) y =
      fiberSlice n K y ∩ (r +ᵥ fiberSlice n K y) := by
    ext t; simp only [mem_fiberSlice_iff, mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact and_congr_right fun _ ↦ by
      rw [show -(r • lastBasisVec n) + (embedHyperplane n y + t • lastBasisVec n) =
        embedHyperplane n y + (-r + t) • lastBasisVec n by rw [add_smul, neg_smul]; abel]
  set I := fiberSlice n K y
  rcases I.eq_empty_or_nonempty with hIempty | hIne
  · rw [fiberLength_def, fiberLength_def, hslice, show fiberSlice n K y = ∅ from hIempty,
      hIempty, empty_inter, measureReal_empty, zero_sub, max_eq_right (neg_nonpos.mpr hr)]
  · have ⟨hIoo, hIcc⟩ := Ioo_subset_and_subset_Icc (fiberSlice_convex hKc y)
      (fiberSlice_isBounded hKb y) hIne
    set a := sInf I; set b := sSup I
    have hvol : volume (I ∩ (r +ᵥ I)) = ENNReal.ofReal (b - (a + r)) :=
      le_antisymm ((measure_mono (s := I ∩ (r +ᵥ I)) (t := Icc (a + r) b) fun t ht ↦
          ⟨by have h2 := hIcc (mem_vadd_set_iff_neg_vadd_mem.mp ht.2); rw [vadd_eq_add] at h2
              linarith [h2.1], (hIcc ht.1).2⟩).trans_eq Real.volume_Icc)
        (Real.volume_Ioo.symm.trans_le (measure_mono (s := Ioo (a + r) b) (t := I ∩ (r +ᵥ I))
          fun t ht ↦ ⟨hIoo ⟨by linarith [ht.1], ht.2⟩, mem_vadd_set_iff_neg_vadd_mem.mpr <| by
            rw [vadd_eq_add]; exact hIoo ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩))
    rw [fiberLength_def, hslice, measureReal_def, hvol, ENNReal.toReal_ofReal',
      fiberLength_eq_sSup_sub_sInf hKc hKb (fiberSlice_nonempty_iff.mp hIne), sub_add_eq_sub_sub]

/-- Every convex body admits a translate whose fiber length along `e_n` is maximized at `0`. -/
theorem exists_vadd_max_fiberLength_at_zero (hK : IsConvexBody K) :
    ∃ v : EuclideanSpace ℝ (Fin n), ∀ y, fiberLength n (v +ᵥ K) y ≤ fiberLength n (v +ᵥ K) 0 := by
  obtain ⟨y₀, _, hmax⟩ := ((upperSemicontinuous_fiberLength hK.isCompact
    hK.convex).upperSemicontinuousOn (projCoord n '' K)).exists_isMaxOn (hK.nonempty.image _)
    (hK.isCompact.image (projCoord n).continuous)
  refine ⟨-embedHyperplane n y₀, fun y ↦ ?_⟩
  rw [fiberLength_vadd, fiberLength_vadd, map_neg, projCoord_embedHyperplane,
    sub_neg_eq_add, sub_neg_eq_add, zero_add]
  by_cases hy : y + y₀ ∈ projCoord n '' K
  · exact hmax hy
  · rw [fiberLength_eq_zero_of_notMem_projCoord hy]; exact fiberLength_nonneg K y₀

end FiberSlices

/-! ### 3. Hybrid Measure `dμ = dG_{n-1} ⊗ dm_1` & Hypograph Identities -/

section HybridMeasure

/-- The hybrid measure `dμ = dG_{n-1} ⊗ dm_1` on `ℝ^n = ℝ^{n-1} × ℝ` (`eq:DefinitionMu`). -/
noncomputable def hybridMeasure (n : ℕ) [NeZero n] : Measure (EuclideanSpace ℝ (Fin n)) :=
  Measure.map (coordSplitEquiv n).symm ((latticeMeasure (n - 1)).prod volume)
theorem hybridMeasure_def (n : ℕ) [NeZero n] : hybridMeasure n =
    Measure.map (coordSplitEquiv n).symm ((latticeMeasure (n - 1)).prod volume) := rfl

private noncomputable def hybridEmb (n : ℕ) [NeZero n] :
    (Fin (n - 1) → ℤ) × ℝ → EuclideanSpace ℝ (Fin n) :=
  fun p ↦ embedHyperplane n (intVecToEuclidean (n - 1) p.1) + p.2 • lastBasisVec n

private theorem measurableEmbedding_hybridEmb (n : ℕ) [NeZero n] :
    MeasurableEmbedding (hybridEmb n) where
  injective := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext
    (intVecToEuclidean_injective (n - 1) (by simpa [hybridEmb] using congrArg (projCoord n) h))
    (by simpa [hybridEmb] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v (lastIdx n)) h)
  measurable := (coordSplitEquiv n).symm.continuous.measurable.comp
    ((measurable_of_countable _).prodMap measurable_id)
  measurableSet_image' s hs := by
    rw [show hybridEmb n '' s = ⋃ z : Fin (n - 1) → ℤ, (fun t : ℝ ↦
        embedHyperplane n (intVecToEuclidean (n - 1) z) + t • lastBasisVec n) '' (Prod.mk z ⁻¹' s)
      by ext x; simp only [mem_image, mem_iUnion, mem_preimage, Prod.exists, hybridEmb]]
    exact MeasurableSet.iUnion fun z ↦
      (isometry_lineEmbed n _).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
        (hs.preimage measurable_prodMk_left)

private theorem hybridMeasure_eq_map_prod (n : ℕ) [NeZero n] :
    hybridMeasure n = Measure.map (hybridEmb n) (Measure.count.prod volume) := by
  have h1 : (latticeMeasure (n - 1)).prod (volume : Measure ℝ) =
      Measure.map (Prod.map (intVecToEuclidean (n - 1)) id) (Measure.count.prod volume) := by
    simpa [latticeMeasure_def] using
      Measure.map_prod_map (Measure.count : Measure (Fin (n - 1) → ℤ)) (volume : Measure ℝ)
        (measurable_of_countable (intVecToEuclidean (n - 1))) measurable_id
  rw [hybridMeasure_def, h1, Measure.map_map (coordSplitEquiv n).symm.continuous.measurable
    ((measurable_of_countable _).prodMap measurable_id)]; rfl

variable {n : ℕ} [NeZero n] {A B K : Set (EuclideanSpace ℝ (Fin n))}

private theorem hybridMeasure_ae_eq_image_preimage (A : Set (EuclideanSpace ℝ (Fin n))) :
    A =ᵐ[hybridMeasure n] hybridEmb n '' (hybridEmb n ⁻¹' A) := by
  have hψ := measurableEmbedding_hybridEmb n
  have hcompl : hybridMeasure n (Set.range (hybridEmb n))ᶜ = 0 := by
    rw [hybridMeasure_eq_map_prod, Measure.map_apply hψ.measurable hψ.measurableSet_range.compl,
      show hybridEmb n ⁻¹' (Set.range (hybridEmb n))ᶜ = ∅ by ext; simp, measure_empty]
  have hsub : A \ hybridEmb n '' (hybridEmb n ⁻¹' A) ⊆ (Set.range (hybridEmb n))ᶜ := by
    rintro x ⟨h1, h2⟩ ⟨p, rfl⟩; exact h2 ⟨p, h1, rfl⟩
  exact ae_eq_set.mpr ⟨measure_mono_null hsub hcompl,
    by rw [Set.sdiff_eq_empty.mpr (image_preimage_subset _ _), measure_empty]⟩

/-- Countable-sum formula for `hybridMeasure n A` whenever all lattice fibers are measurable. -/
theorem hybridMeasure_apply_eq_tsum
    (hmeas : ∀ z : Fin (n - 1) → ℤ, MeasurableSet (fiberSlice n A (intVecToEuclidean (n - 1) z))) :
    hybridMeasure n A =
      ∑' z : Fin (n - 1) → ℤ, volume (fiberSlice n A (intVecToEuclidean (n - 1) z)) := by
  have hψ := measurableEmbedding_hybridEmb n
  have hpre_m : MeasurableSet (hybridEmb n ⁻¹' A) := by
    rw [show hybridEmb n ⁻¹' A =
        ⋃ z : Fin (n - 1) → ℤ, {z} ×ˢ fiberSlice n A (intVecToEuclidean (n - 1) z) by
      ext ⟨z, t⟩; simp [hybridEmb]]
    exact MeasurableSet.iUnion fun z ↦ (measurableSet_singleton z).prod (hmeas z)
  rw [measure_congr (hybridMeasure_ae_eq_image_preimage A), hybridMeasure_eq_map_prod,
    Measure.map_apply hψ.measurable (hψ.measurableSet_image.mpr hpre_m),
    preimage_image_eq _ hψ.injective, Measure.prod_apply hpre_m, lintegral_count]; rfl
theorem hybridMeasure_ne_top_of_isBounded (hA : Bornology.IsBounded A) :
    hybridMeasure n A ≠ ∞ := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0; refine ne_top_of_le_ne_top ?_ (measure_mono hR)
  have hKc := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hKc.isBounded)
  rw [hybridMeasure_apply_eq_tsum fun _ ↦ (fiberSlice_isCompact hKc _).measurableSet,
    tsum_eq_sum (s := hfin.toFinset) fun _ hz ↦ by
      rw [fiberSlice_eq_empty_of_notMem_projCoord (by simpa [Set.Finite.mem_toFinset] using hz),
        measure_empty]]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ (fiberSlice_isCompact hKc _).measure_lt_top.ne
theorem hybridMeasure_real_nonneg (A : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ (hybridMeasure n).real A := measureReal_nonneg
theorem hybridMeasure_real_mono (hAB : A ⊆ B) (hBb : Bornology.IsBounded B) :
    (hybridMeasure n).real A ≤ (hybridMeasure n).real B :=
  measureReal_mono hAB (hybridMeasure_ne_top_of_isBounded hBb)
theorem hybridMeasure_real_eq_zero_of_disjoint_proj
    (hdisj : Disjoint (projCoord n '' A) (euclideanIntPoints (n - 1))) :
    (hybridMeasure n).real A = 0 := by
  have hfib : ∀ z, fiberSlice n A (intVecToEuclidean (n - 1) z) = ∅ := fun z ↦
    fiberSlice_eq_empty_of_notMem_projCoord fun h ↦ Set.disjoint_left.mp hdisj h ⟨z, rfl⟩
  rw [measureReal_def,
    hybridMeasure_apply_eq_tsum fun z ↦ by rw [hfib z]; exact MeasurableSet.empty]; simp [hfib]

/-- Finite-sum formula for `(hybridMeasure n).real A` over any `Finset` covering the integer
lattice points in `projCoord n '' A` (`eq:DefinitionMu`). -/
theorem hybridMeasure_real_eq_sum_finset (hAb : Bornology.IsBounded A)
    (hmeas : ∀ z : Fin (n - 1) → ℤ, MeasurableSet (fiberSlice n A (intVecToEuclidean (n - 1) z)))
    {s : Finset (Fin (n - 1) → ℤ)}
    (hs : intVecToEuclidean (n - 1) ⁻¹' (projCoord n '' A) ⊆ (s : Set _)) :
    (hybridMeasure n).real A = ∑ z ∈ s, fiberLength n A (intVecToEuclidean (n - 1) z) := by
  rw [measureReal_def, hybridMeasure_apply_eq_tsum hmeas,
    tsum_eq_sum (s := s) fun z hz ↦ by
      rw [fiberSlice_eq_empty_of_notMem_projCoord (fun h ↦ hz (hs h)), measure_empty],
    ENNReal.toReal_sum fun _ _ ↦ (fiberSlice_isBounded hAb _).measure_lt_top.ne]; rfl
theorem hybridMeasure_real_eq_sum (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    (hybridMeasure n).real A = ∑ z ∈ (finite_preimage_intVecToEuclidean_of_isBounded
      (isBounded_projCoord hAb)).toFinset, fiberLength n A (intVecToEuclidean (n - 1) z) :=
  hybridMeasure_real_eq_sum_finset hAb
    (fun _ ↦ hAm.preimage (isometry_lineEmbed n _).continuous.measurable)
    (fun _ hz ↦ (Set.Finite.mem_toFinset _).mpr hz)
theorem hybridMeasure_real_eq_sum_of_convex (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K) :
    (hybridMeasure n).real K = ∑ z ∈ (finite_preimage_intVecToEuclidean_of_isBounded
      (isBounded_projCoord hKb)).toFinset, fiberLength n K (intVecToEuclidean (n - 1) z) :=
  hybridMeasure_real_eq_sum_finset hKb (fun _ ↦ fiberSlice_measurableSet_of_convex hKc _)
    (fun _ hz ↦ (Set.Finite.mem_toFinset _).mpr hz)

/-- Integration against `hybridMeasure n` on `A` decomposes into a finite sum of 1D fiber
integrals (`eq:DefinitionMu`). -/
theorem setIntegral_hybridMeasure_eq_sum
    (hmeas : ∀ z : Fin (n - 1) → ℤ, MeasurableSet (fiberSlice n A (intVecToEuclidean (n - 1) z)))
    {s : Finset (Fin (n - 1) → ℤ)}
    (hs : intVecToEuclidean (n - 1) ⁻¹' (projCoord n '' A) ⊆ (s : Set _))
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ z ∈ s, IntegrableOn
      (fun t : ℝ ↦ g (embedHyperplane n (intVecToEuclidean (n - 1) z) + t • lastBasisVec n))
      (fiberSlice n A (intVecToEuclidean (n - 1) z)) volume) :
    ∫ x in A, g x ∂(hybridMeasure n) =
      ∑ z ∈ s, ∫ t in fiberSlice n A (intVecToEuclidean (n - 1) z),
        g (embedHyperplane n (intVecToEuclidean (n - 1) z) + t • lastBasisVec n) := by
  have hψ := measurableEmbedding_hybridEmb n
  let Q : (Fin (n - 1) → ℤ) → Set ((Fin (n - 1) → ℤ) × ℝ) :=
    fun z ↦ {z} ×ˢ fiberSlice n A (intVecToEuclidean (n - 1) z)
  have hpre : hybridEmb n ⁻¹' A = ⋃ z ∈ s, Q z := by
    ext ⟨z, t⟩; simp only [mem_preimage, mem_iUnion, Q, mem_prod, mem_singleton_iff]
    exact ⟨fun ht ↦ ⟨z, hs (by change _ ∈ projCoord n '' A; exact ⟨_, ht, by simp [hybridEmb]⟩),
      rfl, ht⟩, fun ⟨_, _, hw, ht⟩ ↦ hw ▸ ht⟩
  have hQ : ∀ z, (Measure.count.prod volume).restrict (Q z) = Measure.map (Prod.mk z)
      (volume.restrict (fiberSlice n A (intVecToEuclidean (n - 1) z))) := fun z ↦ by
    rw [← Measure.prod_restrict, Measure.restrict_singleton, Measure.count_singleton, one_smul,
      Measure.dirac_prod]
  rw [setIntegral_congr_set (hybridMeasure_ae_eq_image_preimage A), hybridMeasure_eq_map_prod,
    hψ.setIntegral_map g (hybridEmb n '' (hybridEmb n ⁻¹' A)),
    preimage_image_eq _ hψ.injective, hpre,
    integral_biUnion_finset s (fun z _ ↦ (measurableSet_singleton z).prod (hmeas z))
      (fun z _ w _ hzw ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ hzw (h1.1.symm.trans h2.1))
      (fun z hz ↦ by
        rw [IntegrableOn, hQ z, (measurableEmbedding_prodMk_left z).integrable_map_iff]
        exact hg z hz)]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [hQ z, (measurableEmbedding_prodMk_left z).integral_map]; rfl

/-- Hypograph `\hyp(f) = {(x, t) ∈ ℝ^{n+1} : 0 ≤ t ≤ f(x)}` (Section 1). -/
def hypograph (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | 0 ≤ x (lastIdx (n + 1)) ∧ x (lastIdx (n + 1)) ≤ f (projCoord (n + 1) x)}
@[simp] theorem mem_hypograph_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} : x ∈ hypograph n f ↔
      0 ≤ x (lastIdx (n + 1)) ∧ x (lastIdx (n + 1)) ≤ f (projCoord (n + 1) x) := Iff.rfl
@[simp] theorem fiberSlice_hypograph (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : fiberSlice (n + 1) (hypograph n f) y = Icc 0 (f y) := by
  ext t
  simp only [mem_fiberSlice_iff, mem_hypograph_iff, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, embedHyperplane_apply_lastIdx, lastBasisVec_apply_lastIdx, mul_one, zero_add,
    map_add, projCoord_embedHyperplane, map_smul, projCoord_lastBasisVec, smul_zero, add_zero]

/-- Hypograph integral identity (Section 1, L207): `μ(\hyp(f)) = ∫_A f dG_n`. -/
theorem hybridMeasure_real_hypograph_eq_integral {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAb : Bornology.IsBounded A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hf_supp : ∀ y, y ∉ A → f y = 0) :
    (hybridMeasure (n + 1)).real (hypograph n f) = ∫ y in A, f y ∂(latticeMeasure n) := by
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded hAb
  rw [measureReal_def,
    hybridMeasure_apply_eq_tsum fun _ ↦ by rw [fiberSlice_hypograph]; exact measurableSet_Icc]
  change (∑' z : Fin n → ℤ,
      volume (fiberSlice (n + 1) (hypograph n f) (intVecToEuclidean n z))).toReal = _
  simp_rw [fiberSlice_hypograph, Real.volume_Icc, sub_zero]
  rw [tsum_eq_sum (s := hfin.toFinset) fun z hz ↦ by
      rw [hf_supp _ (by simpa [Set.Finite.mem_toFinset] using hz), ENNReal.ofReal_zero],
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top, setIntegral_latticeMeasure_eq_sum hfin]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal (hf_nn _)

/-- Hypograph indicator identity (Section 1, L203): `μ(\hyp(χ_A)) = G_n(A)`. -/
theorem hybridMeasure_real_hypograph_indicator_eq_latticePointCount {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAb : Bornology.IsBounded A) :
    (hybridMeasure (n + 1)).real (hypograph n (A.indicator fun _ ↦ (1 : ℝ))) =
      (latticePointCount n A : ℝ) := by
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded hAb
  rw [hybridMeasure_real_hypograph_eq_integral hAb
      (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
      (fun y hy ↦ Set.indicator_of_notMem hy _), setIntegral_latticeMeasure_eq_sum hfin,
    Finset.sum_congr rfl fun z hz ↦
      Set.indicator_of_mem (mem_preimage.mp (hfin.mem_toFinset.mp hz)) _,
    Finset.sum_const, nsmul_eq_mul, mul_one, latticePointCount_def,
    Set.ncard_eq_toFinset_card _ hfin]

end HybridMeasure

/-! ### 4. Steiner Symmetrization `S_{e_n}(K)` -/

section SteinerSymm

/-- Steiner symmetrization `S_{e_n}(K)` (`eq:SteinerSymmetrization`). -/
def steinerSymm (n : ℕ) [NeZero n] (K : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ t₁ t₂ : ℝ, embedHyperplane n (projCoord n x) + t₁ • lastBasisVec n ∈ K ∧
    embedHyperplane n (projCoord n x) + t₂ • lastBasisVec n ∈ K ∧ x (lastIdx n) = (t₁ - t₂) / 2}

theorem projCoord_image_steinerSymm (n : ℕ) [NeZero n] (K : Set (EuclideanSpace ℝ (Fin n))) :
    projCoord n '' steinerSymm n K = projCoord n '' K :=
  Set.ext fun _ ↦ ⟨fun ⟨_, ⟨_, _, ht₁, _, _⟩, h⟩ ↦ ⟨_, ht₁, by simpa using h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨embedHyperplane n (projCoord n x),
      ⟨x (lastIdx n), x (lastIdx n), by simpa [embedHyperplane_add_lastIdx_smul] using hx,
        by simpa [embedHyperplane_add_lastIdx_smul] using hx, by simp⟩, by simpa using h⟩⟩

section
variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

theorem mem_steinerSymm_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ steinerSymm n K ↔ ∃ t₁ t₂ : ℝ,
      embedHyperplane n (projCoord n x) + t₁ • lastBasisVec n ∈ K ∧
      embedHyperplane n (projCoord n x) + t₂ • lastBasisVec n ∈ K ∧
      x (lastIdx n) = (t₁ - t₂) / 2 := Iff.rfl

theorem convex_steinerSymm (hK : Convex ℝ K) : Convex ℝ (steinerSymm n K) := by
  rintro x ⟨t₁, t₂, ht₁, ht₂, htx⟩ y ⟨s₁, s₂, hs₁, hs₂, hsy⟩ a b ha hb hab
  refine ⟨a * t₁ + b * s₁, a * t₂ + b * s₂, ?_, ?_, by
    change a * x (lastIdx n) + b * y (lastIdx n) = _; rw [htx, hsy]; ring⟩
  · convert hK ht₁ hs₁ ha hb hab using 1; simp only [map_add, map_smul, add_smul, smul_add,
      smul_smul]; abel
  · convert hK ht₂ hs₂ ha hb hab using 1; simp only [map_add, map_smul, add_smul, smul_add,
      smul_smul]; abel
theorem isBounded_steinerSymm (hKb : Bornology.IsBounded K) :
    Bornology.IsBounded (steinerSymm n K) := by
  obtain ⟨R, _, hR⟩ := hKb.exists_pos_norm_lt
  refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
    ⟨R, fun x ⟨t₁, t₂, ht₁, ht₂, htx⟩ ↦ ?_⟩
  have h1 : ‖projCoord n x‖ ^ 2 + t₁ ^ 2 ≤ R ^ 2 :=
    (norm_sq_coordSplit n _ _).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hR _ ht₁).le 2)
  have h2 : ‖projCoord n x‖ ^ 2 + t₂ ^ 2 ≤ R ^ 2 :=
    (norm_sq_coordSplit n _ _).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hR _ ht₂).le 2)
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
    rw [← embedHyperplane_add_lastIdx_smul n x, norm_sq_coordSplit n, htx]
    nlinarith [sq_nonneg (t₁ + t₂)]
  rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg x]

private theorem fiberSlice_steinerSymm_subset_Icc (hKb : Bornology.IsBounded K)
    (y : EuclideanSpace ℝ (Fin (n - 1))) : fiberSlice n (steinerSymm n K) y ⊆
      Icc (-((sSup (fiberSlice n K y) - sInf (fiberSlice n K y)) / 2))
        ((sSup (fiberSlice n K y) - sInf (fiberSlice n K y)) / 2) := by
  rintro t ⟨t₁, t₂, ht₁, ht₂, hteq⟩
  simp only [map_add, projCoord_embedHyperplane, map_smul, projCoord_lastBasisVec,
    smul_zero, add_zero] at ht₁ ht₂
  have hIb := fiberSlice_isBounded hKb y; have ht' : t = (t₁ - t₂) / 2 := by simpa using hteq
  exact ⟨by linarith [csInf_le hIb.bddBelow ht₁, le_csSup hIb.bddAbove ht₂],
    by linarith [le_csSup hIb.bddAbove ht₁, csInf_le hIb.bddBelow ht₂]⟩

/-- Steiner symmetrization preserves every 1D fiber length of a bounded convex set `K`. -/
theorem fiberLength_steinerSymm (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    fiberLength n (steinerSymm n K) y = fiberLength n K y := by
  by_cases hy : y ∈ projCoord n '' K
  · set I := fiberSlice n K y; set a := sInf I; set b := sSup I; set L := b - a
    have hIc := fiberSlice_convex hKc y; have hIb := fiberSlice_isBounded hKb y
    have hIne := fiberSlice_nonempty_iff.mpr hy
    have hIoo_sub : Ioo (-(L / 2)) (L / 2) ⊆ fiberSlice n (steinerSymm n K) y := fun t ht ↦ by
      have habs : |t| < L / 2 := abs_lt.mpr ht
      obtain ⟨u, huI, hua⟩ := exists_lt_of_csInf_lt hIne (by linarith : a < a + (L / 2 - |t|) / 2)
      obtain ⟨v, hvI, hvb⟩ := exists_lt_of_lt_csSup hIne (by linarith : b - (L / 2 - |t|) / 2 < b)
      have htb := abs_lt.mp (by linarith : |t| < (v - u) / 2)
      exact ⟨(u + v) / 2 + t, (u + v) / 2 - t,
        by simpa using hIc.ordConnected.out huI hvI ⟨by linarith, by linarith⟩,
        by simpa using hIc.ordConnected.out huI hvI ⟨by linarith, by linarith⟩, by simp⟩
    have hvol : volume (fiberSlice n (steinerSymm n K) y) = ENNReal.ofReal L :=
      le_antisymm ((measure_mono (fiberSlice_steinerSymm_subset_Icc hKb y)).trans_eq
          (by rw [Real.volume_Icc]; congr 1; ring))
        ((by rw [Real.volume_Ioo]; congr 1; ring : ENNReal.ofReal L = _).trans_le
          (measure_mono hIoo_sub))
    rw [fiberLength_def, measureReal_def, hvol,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (csInf_le_csSup hIne hIb.bddBelow hIb.bddAbove)),
      fiberLength_eq_sSup_sub_sInf hKc hKb hy]
  · rw [fiberLength_eq_zero_of_notMem_projCoord (by rwa [projCoord_image_steinerSymm]),
      fiberLength_eq_zero_of_notMem_projCoord hy]

theorem fiberSlice_steinerSymm_of_isCompact_convex (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : y ∈ projCoord n '' K) :
    fiberSlice n (steinerSymm n K) y = Icc (-(fiberLength n K y / 2)) (fiberLength n K y / 2) := by
  rw [fiberLength_eq_sSup_sub_sInf hKconv hKc.isBounded hy]
  refine Subset.antisymm (fiberSlice_steinerSymm_subset_Icc hKc.isBounded y) fun t ht ↦ ?_
  set I := fiberSlice n K y; have hI := fiberSlice_isCompact hKc y
  have hne := fiberSlice_nonempty_iff.mpr hy
  have ha := hI.isClosed.csInf_mem hne hI.bddBelow; have hb := hI.isClosed.csSup_mem hne hI.bddAbove
  have hIc := (fiberSlice_convex hKconv y).ordConnected
  exact ⟨(sInf I + sSup I) / 2 + t, (sInf I + sSup I) / 2 - t,
    by simpa using hIc.out ha hb ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    by simpa using hIc.out ha hb ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

/-- Characterization of `S_{e_n}(K)` for compact convex `K` (`eq:SteinerSymmetrization2`). -/
theorem mem_steinerSymm_iff_of_isCompact_convex (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ steinerSymm n K ↔
      projCoord n x ∈ projCoord n '' K ∧ |x (lastIdx n)| ≤ fiberLength n K (projCoord n x) / 2 := by
  have hmem : x ∈ steinerSymm n K ↔
      x (lastIdx n) ∈ fiberSlice n (steinerSymm n K) (projCoord n x) := by
    rw [mem_fiberSlice_iff, embedHyperplane_add_lastIdx_smul]
  refine ⟨fun hx ↦ ?_, fun ⟨hproj, habs⟩ ↦ hmem.mpr <| by
      rw [fiberSlice_steinerSymm_of_isCompact_convex hKc hKconv hproj, Set.mem_Icc]
      exact abs_le.mp habs⟩
  have hproj : projCoord n x ∈ projCoord n '' K := projCoord_image_steinerSymm n K ▸ ⟨x, hx, rfl⟩
  have ht := hmem.mp hx
  rw [fiberSlice_steinerSymm_of_isCompact_convex hKc hKconv hproj, Set.mem_Icc, ← abs_le] at ht
  exact ⟨hproj, ht⟩

/-- Bridge to canonical `Set.steinerSymmetral (lastBasisVec n) K` for compact convex `K`. -/
theorem steinerSymm_eq_setSteinerSymmetral (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    steinerSymm n K = Set.steinerSymmetral (lastBasisVec n) K := by
  ext x
  rw [mem_steinerSymm_iff_of_isCompact_convex hKc hKconv,
    Set.mem_steinerSymmetral_iff_of_ne_zero (lastBasisVec_ne_zero n),
    show Set.steinerLineSection (lastBasisVec n) K x = fiberSlice n K (projCoord n x) by
      ext t; simp [Set.mem_steinerLineSection_iff, orthComplProj_lastBasisVec],
    norm_lastBasisVec, inv_one, one_smul, inner_lastBasisVec_left, fiberSlice_nonempty_iff]
  exact and_congr_right fun hproj ↦ by rw [fiberLength_eq_sSup_sub_sInf hKconv hKc.isBounded hproj]
theorem isCompact_steinerSymm (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    IsCompact (steinerSymm n K) := by
  rw [steinerSymm_eq_setSteinerSymmetral hKc hKconv]
  exact Set.isCompact_steinerSymmetral (lastBasisVec n) hKc hKconv
theorem volume_real_steinerSymm (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    volume.real (steinerSymm n K) = volume.real K := by
  rw [← integral_fiberLength_eq_volumeReal_univ (isCompact_steinerSymm hKc hKconv).measurableSet
      (isBounded_steinerSymm hKc.isBounded),
    ← integral_fiberLength_eq_volumeReal_univ hKc.measurableSet hKc.isBounded]
  exact integral_congr_ae (ae_of_all _ fun y ↦ fiberLength_steinerSymm hKconv hKc.isBounded y)
theorem isConvexBody_steinerSymm (hK : IsConvexBody K) : IsConvexBody (steinerSymm n K) := by
  have hc := convex_steinerSymm hK.convex; have hk := isCompact_steinerSymm hK.isCompact hK.convex
  refine ⟨hc, hk, ?_⟩; by_contra h
  have hsub : steinerSymm n K ⊆ frontier (steinerSymm n K) := fun x hx ↦
    ⟨subset_closure hx, by simp [Set.not_nonempty_iff_eq_empty.mp h]⟩
  have hpos := hK.volumeReal_pos
  rw [← volume_real_steinerSymm hK.isCompact hK.convex, measureReal_def,
    measure_mono_null hsub (hc.addHaar_frontier volume)] at hpos; simp at hpos

theorem steinerSymm_smul_nonneg (K : Set (EuclideanSpace ℝ (Fin n))) {c : ℝ} (hc : 0 ≤ c) :
    steinerSymm n (c • K) = c • steinerSymm n K := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · ext x; simp [steinerSymm]
    · ext x; simp only [mem_steinerSymm_iff, mem_smul_set, zero_smul]
      refine ⟨fun ⟨t₁, t₂, ⟨_, _, h1⟩, ⟨_, _, h2⟩, htx⟩ ↦ ⟨embedHyperplane n (projCoord n x₀),
          ⟨x₀ (lastIdx n), x₀ (lastIdx n), by simpa [embedHyperplane_add_lastIdx_smul] using hx₀,
            by simpa [embedHyperplane_add_lastIdx_smul] using hx₀, by simp⟩, ?_⟩,
        fun ⟨_, _, h⟩ ↦ h ▸ ⟨0, 0, ⟨x₀, hx₀, by simp⟩, ⟨x₀, hx₀, by simp⟩, by simp⟩⟩
      have hp : projCoord n x = 0 := by simpa using congrArg (projCoord n) h1.symm
      have ht1 : t₁ = 0 := by simpa using congrArg (· (lastIdx n)) h1.symm
      have ht2 : t₂ = 0 := by simpa using congrArg (· (lastIdx n)) h2.symm
      rw [← embedHyperplane_add_lastIdx_smul n x, hp, htx, ht1, ht2]; simp
  · ext x; simp only [mem_steinerSymm_iff, mem_smul_set]
    have hmul : ∀ (t : ℝ) (z : EuclideanSpace ℝ (Fin n)),
        c • z = embedHyperplane n (projCoord n x) + t • lastBasisVec n →
        embedHyperplane n (projCoord n (c⁻¹ • x)) + (c⁻¹ * t) • lastBasisVec n = z :=
      fun t z hz ↦ smul_right_injective _ hc'.ne' (by
        dsimp only; rw [smul_add, map_smul, map_smul, smul_smul, smul_smul,
          mul_inv_cancel₀ hc'.ne', one_smul, mul_inv_cancel_left₀ hc'.ne', hz])
    exact ⟨fun ⟨t₁, t₂, ⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, h2⟩, htx⟩ ↦
        ⟨c⁻¹ • x, ⟨c⁻¹ * t₁, c⁻¹ * t₂, by rwa [hmul t₁ x₁ h1], by rwa [hmul t₂ x₂ h2],
          by change c⁻¹ * x (lastIdx n) = _; rw [htx]; ring⟩,
          by rw [smul_smul, mul_inv_cancel₀ hc'.ne', one_smul]⟩,
      fun ⟨y, ⟨t₁, t₂, ht₁, ht₂, hty⟩, h⟩ ↦ h ▸ ⟨c * t₁, c * t₂,
        ⟨_, ht₁, by rw [smul_add, map_smul, map_smul, smul_smul]⟩,
        ⟨_, ht₂, by rw [smul_add, map_smul, map_smul, smul_smul]⟩,
        by change c * y (lastIdx n) = _; rw [hty]; ring⟩⟩

/-- Minkowski-sum inclusion (`eq:SteinerSymmetrizationInclusion`):
`S_{e_n}(K) + S_{e_n}(L) ⊆ S_{e_n}(K + L)`. -/
theorem steinerSymm_add_subset (K L : Set (EuclideanSpace ℝ (Fin n))) :
    steinerSymm n K + steinerSymm n L ⊆ steinerSymm n (K + L) := by
  rintro _ ⟨x, ⟨t₁, t₂, ht₁, ht₂, htx⟩, y, ⟨s₁, s₂, hs₁, hs₂, hsy⟩, rfl⟩
  exact ⟨t₁ + s₁, t₂ + s₂, ⟨_, ht₁, _, hs₁, by simp only [map_add, add_smul]; abel⟩,
    ⟨_, ht₂, _, hs₂, by simp only [map_add, add_smul]; abel⟩,
    by change x (lastIdx n) + y (lastIdx n) = _; rw [htx, hsy]; ring⟩
end

theorem steinerSymm_embeddedOpenCube (n : ℕ) [NeZero n] :
    steinerSymm n (embeddedOpenCube n) = embeddedOpenCube n := by
  ext x; rw [mem_steinerSymm_iff, mem_embeddedOpenCube_iff]
  refine ⟨fun ⟨_, _, ht₁, ht₂, htx⟩ ↦ ?_, fun ⟨hy, hx0⟩ ↦
    ⟨0, 0, by simpa [mem_embeddedOpenCube_iff] using hy,
      by simpa [mem_embeddedOpenCube_iff] using hy, by simp [hx0]⟩⟩
  simp only [mem_embeddedOpenCube_iff, map_add, projCoord_embedHyperplane, map_smul,
    projCoord_lastBasisVec, smul_zero, add_zero, PiLp.add_apply, PiLp.smul_apply,
    embedHyperplane_apply_lastIdx, lastBasisVec_apply_lastIdx, smul_eq_mul, mul_one,
    zero_add] at ht₁ ht₂
  exact ⟨ht₁.1, by rw [htx, ht₁.2, ht₂.2]; ring⟩

end SteinerSymm

/-! ### 5. Paper Lemmas `lem:MuSteiner`, `lem:muyGn` (TikZ `fig:1`), & Section 4 Examples -/

section SectionFourLemmas

variable {n : ℕ} [NeZero n] {K M : Set (EuclideanSpace ℝ (Fin n))}

/-- **Lemma `lem:MuSteiner` (part 1)**: `μ(S_{e_n}(K)) = μ(K)` for bounded convex `K`. -/
theorem hybridMeasure_real_steinerSymm (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K) :
    (hybridMeasure n).real (steinerSymm n K) = (hybridMeasure n).real K := by
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hKb)
  rw [hybridMeasure_real_eq_sum_finset (isBounded_steinerSymm hKb)
      (fun _ ↦ fiberSlice_measurableSet_of_convex (convex_steinerSymm hKc) _) (s := hfin.toFinset)
      (fun _ hz ↦ (Set.Finite.mem_toFinset _).mpr (by rwa [projCoord_image_steinerSymm] at hz)),
    hybridMeasure_real_eq_sum_of_convex hKc hKb]
  exact Finset.sum_congr rfl fun _ _ ↦ fiberLength_steinerSymm hKc hKb _

/-- **Lemma `lem:MuSteiner` (part 2)**: `μ(S_{e_n}(K) + C_{n-1}) ≤ μ(K + C_{n-1})`. -/
theorem hybridMeasure_real_steinerSymm_add_cube_le (hKc : Convex ℝ K)
    (hKb : Bornology.IsBounded K) :
    (hybridMeasure n).real (steinerSymm n K + embeddedOpenCube n) ≤
      (hybridMeasure n).real (K + embeddedOpenCube n) :=
  (hybridMeasure_real_mono (by
      conv_lhs => rw [← steinerSymm_embeddedOpenCube n]
      exact steinerSymm_add_subset K (embeddedOpenCube n))
    (isBounded_steinerSymm (hKb.add (isBounded_embeddedOpenCube n)))).trans_eq
    (hybridMeasure_real_steinerSymm (hKc.add (convex_embeddedOpenCube n))
      (hKb.add (isBounded_embeddedOpenCube n)))

private theorem finite_int_preimage_of_isBounded {I : Set ℝ} (hIb : Bornology.IsBounded I) :
    ((Int.cast : ℤ → ℝ) ⁻¹' I).Finite :=
  let ⟨R, hR⟩ := hIb.exists_norm_le
  (Finset.Icc ⌊-R⌋ ⌈R⌉).finite_toSet.subset fun k hk ↦ by
    have h := abs_le.mp (by simpa [Real.norm_eq_abs] using hR (k : ℝ) hk)
    exact Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩

/-- 1D lower bound (TikZ `fig:1`, top & middle): `|I ∩ ℤ| - 1 ≤ \vol_1(I)`. -/
private theorem intCount_sub_one_le_volumeReal {I : Set ℝ}
    (hIc : Convex ℝ I) (hIb : Bornology.IsBounded I) :
    ((((Int.cast : ℤ → ℝ) ⁻¹' I).ncard : ℝ) - 1) ≤ volume.real I := by
  have hfin := finite_int_preimage_of_isBounded hIb; rw [Set.ncard_eq_toFinset_card _ hfin]
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    linarith [measureReal_nonneg (μ := (volume : Measure ℝ)) (s := I)]
  · set m := hfin.toFinset.min' hne; set M := hfin.toFinset.max' hne
    have hmM : m ≤ M := Finset.min'_le _ _ (Finset.max'_mem _ hne)
    have hcard : (hfin.toFinset.card : ℝ) ≤ (M : ℝ) + 1 - (m : ℝ) := by
      exact_mod_cast (show (hfin.toFinset.card : ℤ) ≤ M + 1 - m by
        have h1 : (hfin.toFinset.card : ℤ) ≤ ((Finset.Icc m M).card : ℤ) := by
          exact_mod_cast Finset.card_le_card fun k hk ↦
            Finset.mem_Icc.mpr ⟨Finset.min'_le _ k hk, Finset.le_max' _ k hk⟩
        linarith [Int.card_Icc_of_le m M (by omega)])
    have hvol : (M : ℝ) - (m : ℝ) ≤ volume.real I :=
      (show (M : ℝ) - (m : ℝ) = volume.real (Icc (m : ℝ) (M : ℝ)) by
        rw [measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by exact_mod_cast sub_nonneg.mpr hmM)]).trans_le <|
        measureReal_mono (fun _ ht ↦ hIc.ordConnected.out
          (hfin.mem_toFinset.mp (Finset.min'_mem _ hne))
          (hfin.mem_toFinset.mp (Finset.max'_mem _ hne)) ht) hIb.measure_lt_top.ne
    linarith

/-- 1D upper bound (TikZ `fig:1`, middle & bottom): `\vol_1(I) ≤ |I ∩ ℤ| + 1`. -/
private theorem volumeReal_le_intCount_add_one {I : Set ℝ}
    (hIc : Convex ℝ I) (hIb : Bornology.IsBounded I) :
    volume.real I ≤ (((Int.cast : ℤ → ℝ) ⁻¹' I).ncard : ℝ) + 1 := by
  have hfin := finite_int_preimage_of_isBounded hIb; rw [Set.ncard_eq_toFinset_card _ hfin]
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp only [measureReal_empty]; positivity
  · have ⟨hIoo, _⟩ := Ioo_subset_and_subset_Icc hIc hIb hIne
    set a := sInf I; set b := sSup I; set p : ℤ := ⌊a⌋; set q : ℤ := ⌈b⌉
    rw [measureReal_def, volume_eq_ofReal_sSup_sub_sInf hIc hIb hIne,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (csInf_le_csSup hIne hIb.bddBelow hIb.bddAbove))]
    have hsub : Finset.Icc (p + 1) (q - 1) ⊆ hfin.toFinset := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [Set.Finite.mem_toFinset, mem_preimage]
      have hk1 : (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk2 : (k : ℝ) ≤ (q : ℝ) - 1 := by exact_mod_cast hk.2
      exact hIoo ⟨by linarith [Int.lt_floor_add_one a], by linarith [Int.ceil_lt_add_one b]⟩
    have hqp : (q : ℝ) - (p : ℝ) ≤ (hfin.toFinset.card : ℝ) + 1 := by
      exact_mod_cast (show (q : ℤ) - p ≤ (hfin.toFinset.card : ℤ) + 1 by
        by_cases hle : p + 1 ≤ q - 1
        · have h1 : ((Finset.Icc (p + 1) (q - 1)).card : ℤ) ≤ (hfin.toFinset.card : ℤ) :=
            by exact_mod_cast Finset.card_le_card hsub
          have h2 := Int.card_Icc_of_le (p + 1) (q - 1) (by omega); omega
        · omega)
    linarith [Int.floor_le a, Int.le_ceil b]

private theorem sum_fiber_intCount_eq_latticePointCount (hKb : Bornology.IsBounded K) :
    ∑ z ∈ (finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hKb)).toFinset,
        ((Int.cast : ℤ → ℝ) ⁻¹' fiberSlice n K (intVecToEuclidean (n - 1) z)).ncard =
      latticePointCount n K := by
  have hfinK := finite_preimage_intVecToEuclidean_of_isBounded hKb
  have hfinF : ∀ z, ((Int.cast : ℤ → ℝ) ⁻¹' fiberSlice n K (intVecToEuclidean (n - 1) z)).Finite :=
    fun _ ↦ finite_int_preimage_of_isBounded (fiberSlice_isBounded hKb _)
  rw [latticePointCount_def, Set.ncard_eq_toFinset_card _ hfinK]
  simp_rw [fun z ↦ Set.ncard_eq_toFinset_card _ (hfinF z)]; rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ snocInt n p.1 p.2) (fun p hp ↦ by
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
      rw [Set.Finite.mem_toFinset, mem_preimage, intVecToEuclidean_snocInt]; exact hp.2)
    (fun _ _ _ _ h ↦ Sigma.ext (by simpa using congrArg (initInt n) h)
      (heq_of_eq (by simpa using congrArg (lastInt n) h)))
    (fun w hw ↦ ⟨⟨initInt n w, lastInt n w⟩, by
      rw [Set.Finite.mem_toFinset, mem_preimage] at hw
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, mem_preimage,
        mem_preimage, mem_fiberSlice_iff]
      exact ⟨⟨_, hw, projCoord_intVecToEuclidean n w⟩,
        by rwa [← intVecToEuclidean_snocInt, snocInt_initInt_lastInt]⟩,
      snocInt_initInt_lastInt n w⟩)

/-- **Lemma `lem:muyGn` (part 1, lower bound)**:
`G_n(K) - G_{n-1}(P_{e_n^\perp}(K)) ≤ μ(K)` for bounded convex `K`. -/
theorem latticePointCount_sub_proj_le_hybridMeasure_real (hKc : Convex ℝ K)
    (hKb : Bornology.IsBounded K) : (latticePointCount n K : ℝ) -
      (latticePointCount (n - 1) (projCoord n '' K) : ℝ) ≤ (hybridMeasure n).real K := by
  have hfinP := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hKb)
  rw [hybridMeasure_real_eq_sum_of_convex hKc hKb]
  have hle := Finset.sum_le_sum (s := hfinP.toFinset) fun z _ ↦
    intCount_sub_one_le_volumeReal (fiberSlice_convex hKc (intVecToEuclidean (n - 1) z))
      (fiberSlice_isBounded hKb _)
  rwa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
    sum_fiber_intCount_eq_latticePointCount hKb, ← Set.ncard_eq_toFinset_card _ hfinP] at hle

/-- **Lemma `lem:muyGn` (part 1, upper bound)**:
`μ(K) ≤ G_n(K) + G_{n-1}(P_{e_n^\perp}(K))` for bounded convex `K`. -/
theorem hybridMeasure_real_le_latticePointCount_add_proj (hKc : Convex ℝ K)
    (hKb : Bornology.IsBounded K) : (hybridMeasure n).real K ≤ (latticePointCount n K : ℝ) +
      (latticePointCount (n - 1) (projCoord n '' K) : ℝ) := by
  have hfinP := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hKb)
  rw [hybridMeasure_real_eq_sum_of_convex hKc hKb]
  have hle := Finset.sum_le_sum (s := hfinP.toFinset) fun z _ ↦
    volumeReal_le_intCount_add_one (fiberSlice_convex hKc (intVecToEuclidean (n - 1) z))
      (fiberSlice_isBounded hKb _)
  rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
    sum_fiber_intCount_eq_latticePointCount hKb, ← Set.ncard_eq_toFinset_card _ hfinP] at hle

private theorem tendsto_proj_latticePointCount_div_rpow_zero (hK : IsConvexBody K)
    (hMb : Bornology.IsBounded M) (h0M : (0 : EuclideanSpace ℝ (Fin n)) ∈ M) :
    Tendsto (fun r : ℝ ↦ (latticePointCount (n - 1) (projCoord n '' (r • K + M)) : ℝ) / r ^ n)
      atTop (𝓝 0) := by
  have hPK := isConvexBody_projCoord hK
  have hlim := tendsto_inv_atTop_zero.mul <| tendsto_latticePointCount_smul_add_div_rpow
    hPK.isBounded (hPK.convex.addHaar_frontier volume) (isBounded_projCoord hMb)
    ⟨0, h0M, map_zero _⟩
  rw [zero_mul] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩); dsimp only
  rw [image_add (projCoord n), image_smul_set (projCoord n) r K, show r ^ n = r ^ (n - 1) * r by
      conv_lhs => rw [← Nat.sub_add_cancel (NeZero.one_le (n := n)), pow_succ]]
  field_simp [show r ≠ 0 by linarith]

/-- **Lemma `lem:muyGn` (part 2)**: for any convex body `K ⊆ ℝ^n` and bounded `M ∋ 0`,
`μ(r K + M) / r^n → \vol_n(K)` as `r → ∞`. -/
theorem tendsto_hybridMeasure_real_smul_add_div_rpow (hK : IsConvexBody K)
    (hMb : Bornology.IsBounded M) (h0M : (0 : EuclideanSpace ℝ (Fin n)) ∈ M) :
    Tendsto (fun r : ℝ ↦ (hybridMeasure n).real (r • K + M) / r ^ n)
      atTop (𝓝 (volume.real K)) := by
  obtain ⟨R, hRpos, hRM⟩ := hMb.exists_pos_norm_lt
  have hlo : Tendsto (fun r : ℝ ↦ ((latticePointCount n (r • K) : ℝ) -
      (latticePointCount (n - 1) (projCoord n '' (r • K)) : ℝ)) / r ^ n)
      atTop (𝓝 (volume.real K)) := by
    have h2 : Tendsto (fun r : ℝ ↦
        (latticePointCount (n - 1) (projCoord n '' (r • K)) : ℝ) / r ^ n) atTop (𝓝 0) := by
      simpa using tendsto_proj_latticePointCount_div_rpow_zero hK Bornology.isBounded_singleton
        (mem_singleton (0 : EuclideanSpace ℝ (Fin n)))
    simpa [sub_div] using (tendsto_latticePointCount_smul_div_rpow_of_convex hK.convex
      hK.isBounded).sub h2
  have hhi : Tendsto (fun r : ℝ ↦ ((latticePointCount n (r • K + closedBall 0 R) : ℝ) +
      (latticePointCount (n - 1) (projCoord n '' (r • K + closedBall 0 R)) : ℝ)) / r ^ n)
      atTop (𝓝 (volume.real K)) := by
    simpa [add_div] using (tendsto_latticePointCount_smul_add_div_rpow hK.isBounded
      (hK.convex.addHaar_frontier volume) isBounded_closedBall (mem_closedBall_self hRpos.le)).add
      (tendsto_proj_latticePointCount_div_rpow_zero hK isBounded_closedBall
        (mem_closedBall_self hRpos.le))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (eventually_atTop.mpr ⟨1, fun r hr ↦ div_le_div_of_nonneg_right
      ((latticePointCount_sub_proj_le_hybridMeasure_real (hK.convex.smul r)
        (hK.isBounded.smul₀ r)).trans (hybridMeasure_real_mono
        (fun x hx ↦ ⟨x, hx, 0, h0M, add_zero x⟩) ((hK.isBounded.smul₀ r).add hMb)))
      (pow_nonneg (by linarith) n)⟩)
    (eventually_atTop.mpr ⟨1, fun r hr ↦ div_le_div_of_nonneg_right
      ((hybridMeasure_real_mono (add_subset_add_left fun x hx ↦
          mem_closedBall_zero_iff.mpr (hRM x hx).le)
        ((hK.isBounded.smul₀ r).add isBounded_closedBall)).trans
        (hybridMeasure_real_le_latticePointCount_add_proj
          ((hK.convex.smul r).add (convex_closedBall 0 R))
          ((hK.isBounded.smul₀ r).add isBounded_closedBall)))
      (pow_nonneg (by linarith) n)⟩)

/-- Section 4 opening example (L604): `K = [-2, 2] × [1/3, 1/2] ⊆ ℝ^2` is a convex body disjoint
from `ℤ^2` yet having `μ(K) > 0`. -/
theorem exists_convexBody_disjoint_int_hybridMeasure_pos :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConvexBody K ∧ K ∩ euclideanIntPoints 2 = ∅ ∧ 0 < (hybridMeasure 2).real K := by
  let S : Set (EuclideanSpace ℝ (Fin 1) × ℝ) := closedBall 0 2 ×ˢ Icc (1 / 3 : ℝ) (1 / 2)
  let K : Set (EuclideanSpace ℝ (Fin 2)) := (coordSplitEquiv 2) ⁻¹' S
  have hKc : Convex ℝ K := ((convex_closedBall 0 2).prod (convex_Icc _ _)).linear_preimage
    (coordSplitEquiv 2).toLinearMap
  have hKcomp : IsCompact K := by
    rw [show K = (coordSplitEquiv 2).symm '' S from
      ((coordSplitEquiv 2).toHomeomorph.image_symm_eq_preimage S).symm]
    exact ((isCompact_closedBall 0 2).prod isCompact_Icc).image (coordSplitEquiv 2).symm.continuous
  refine ⟨K, ⟨hKc, hKcomp, ⟨(coordSplitEquiv 2).symm (0, 5 / 12), interior_maximal
    (preimage_mono (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self))
    ((isOpen_ball.prod isOpen_Ioo).preimage (coordSplitEquiv 2).continuous) (by simp; norm_num)⟩⟩,
    ?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨hxK, z, rfl⟩
    rcases le_or_gt (z 1) 0 with h | h
    · linarith [show (z 1 : ℝ) ≤ 0 by exact_mod_cast h, show (1 / 3 : ℝ) ≤ (z 1 : ℝ) from hxK.2.1]
    · linarith [show (1 : ℝ) ≤ (z 1 : ℝ) by exact_mod_cast h, show (z 1 : ℝ) ≤ 1 / 2 from hxK.2.2]
  · rw [hybridMeasure_real_eq_sum_of_convex hKc hKcomp.isBounded]
    have hfib0 : fiberSlice 2 K (intVecToEuclidean 1 0) = Icc (1 / 3 : ℝ) (1 / 2) := by
      ext t; change coordSplitEquiv 2 _ ∈ S ↔ _
      rw [show coordSplitEquiv 2 (embedHyperplane 2 (intVecToEuclidean 1 0) + t • lastBasisVec 2) =
        (0, t) by rw [map_zero]; exact (coordSplitEquiv 2).apply_symm_apply (0, t)]; simp [S]
    have h0mem : (0 : Fin 1 → ℤ) ∈ (finite_preimage_intVecToEuclidean_of_isBounded
        (isBounded_projCoord hKcomp.isBounded)).toFinset :=
      (Set.Finite.mem_toFinset _).mpr (fiberSlice_nonempty_iff.mp ⟨1 / 2, by rw [hfib0]; norm_num⟩)
    have hlen0 : fiberLength 2 K (intVecToEuclidean 1 0) = 1 / 6 := by
      rw [fiberLength_def, hfib0, measureReal_def, Real.volume_Icc]; norm_num
    linarith [Finset.single_le_sum (fun z _ ↦ fiberLength_nonneg K (intVecToEuclidean 1 z)) h0mem]

/-- Section 4 opening example (L606): `K = closedBall (1/2, 0) (1/2) ⊆ ℝ^2` is a convex body
meeting `ℤ^2` yet having `μ(K) = 0`. -/
theorem exists_convexBody_inter_int_hybridMeasure_zero :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConvexBody K ∧ (K ∩ euclideanIntPoints 2).Nonempty ∧ (hybridMeasure 2).real K = 0 := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  let K := Metric.closedBall c (1 / 2)
  have hKbody := isConvexBody_closedBall c (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨K, hKbody, ⟨0, by
    rw [Metric.mem_closedBall, dist_zero_left]
    have hsq : ‖c‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c]
    nlinarith [norm_nonneg c], 0, map_zero _⟩, ?_⟩
  rw [hybridMeasure_real_eq_sum_of_convex hKbody.convex hKbody.isBounded]
  refine Finset.sum_eq_zero fun z _ ↦ le_antisymm ?_ (fiberLength_nonneg K _)
  have hsub : fiberSlice 2 K (intVecToEuclidean 1 z) ⊆ {0} := fun t ht ↦ by
    set p := embedHyperplane 2 (intVecToEuclidean 1 z) + t • lastBasisVec 2 - c
    have hsq : ‖p‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [K, dist_eq_norm] using ht) 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    have hp0 : p 0 = (z 0 : ℝ) - 1 / 2 := by
      change embedHyperplane 2 (intVecToEuclidean 1 z) 0 + t * lastBasisVec 2 0 - c 0 = _
      rw [embedHyperplane_apply, lastBasisVec_apply]; simp [lastIdx, c]
    have hp1 : p 1 = t := by
      change embedHyperplane 2 (intVecToEuclidean 1 z) 1 + t * lastBasisVec 2 1 - c 1 = _
      rw [embedHyperplane_apply, lastBasisVec_apply]; simp [lastIdx, c]
    rw [hp0, hp1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
    have hodd : (1 : ℝ) ≤ (2 * (z 0 : ℝ) - 1) ^ 2 := by
      exact_mod_cast (show (1 : ℤ) ≤ (2 * z 0 - 1) ^ 2 by
        rcases le_or_gt (z 0) 0 with h | h <;> nlinarith)
    exact mem_singleton_iff.mpr (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg t)))
  rw [fiberLength_def, measureReal_def]
  exact le_trans (ENNReal.toReal_mono (by simp) (measure_mono hsub)) (by simp)

end SectionFourLemmas

end Papers.arxiv_2509_14986
