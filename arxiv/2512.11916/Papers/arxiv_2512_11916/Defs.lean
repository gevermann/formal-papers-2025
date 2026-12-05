module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Daras, "Conformal
   dimensionality reduction / increase", arXiv:2512.11916 (v1),
   https://arxiv.org/abs/2512.11916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.Sets.Opens

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Core Definitions for Conformal Dimensionality Reduction / Increase (`arXiv:2512.11916v1`)

Shared core definitions and coordinate evaluation lemmas for Nicholas J. Daras,
*Conformal dimensionality reduction / increase* (`arXiv:2512.11916v1`).
-/

public section

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_11916

/-! ### North Pole, Punctured Hypersphere, and Equatorial Embedding -/

/-- The North Pole $\mathsf{N} = (0, \dots, 0, 1)$ on $\mathcal{S}^D \subset \mathbb{R}^{D+1}$. -/
@[expose] def northPole (D : ℕ) : EuclideanSpace ℝ (Fin (D + 1)) :=
  EuclideanSpace.single (Fin.last D) (1 : ℝ)

theorem northPole_def (D : ℕ) :
    northPole D = EuclideanSpace.single (Fin.last D) (1 : ℝ) :=
  rfl

@[simp]
theorem northPole_apply_castSucc (D : ℕ) (i : Fin D) :
    northPole D (Fin.castSucc i) = 0 := by
  simp [northPole, (Fin.castSucc_lt_last i).ne]

@[simp]
theorem northPole_apply_last (D : ℕ) :
    northPole D (Fin.last D) = 1 := by
  simp [northPole]

theorem norm_northPole (D : ℕ) : ‖northPole D‖ = 1 := by
  simp [northPole]

theorem northPole_mem_sphere (D : ℕ) :
    northPole D ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 := by
  simp [norm_northPole]

/-- The North-Pole-punctured unit hypersphere $\mathcal{S}^D \setminus \{\mathsf{N}\}$. -/
@[expose] def puncturedSphereOpens (D : ℕ) :
    TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) where
  carrier := {χ | (χ : EuclideanSpace ℝ (Fin (D + 1))) ≠ northPole D}
  is_open' := continuous_subtype_val.isOpen_preimage {northPole D}ᶜ isOpen_compl_singleton

/-- Abbreviation for the punctured unit hypersphere $\mathcal{S}^D \setminus \{\mathsf{N}\}$. -/
abbrev PuncturedSphere (D : ℕ) := puncturedSphereOpens D

@[ext]
theorem puncturedSphere_ext {D : ℕ} {χ₁ χ₂ : PuncturedSphere D}
    (h : (χ₁ : EuclideanSpace ℝ (Fin (D + 1))) = χ₂) : χ₁ = χ₂ :=
  Subtype.ext (Subtype.ext h)

/-- Canonical linear isometric embedding of $\mathbb{R}^D$ into $\mathbb{R}^{D+1}$ as the
equatorial hyperplane $\{x_{D+1} = 0\}$. -/
@[expose] def equatorialEmbed (D : ℕ) :
    EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (D + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc x 0)
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp

@[simp]
theorem equatorialEmbed_apply_castSucc (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    equatorialEmbed D x (Fin.castSucc i) = x i := by
  simp [equatorialEmbed]

@[simp]
theorem equatorialEmbed_apply_last (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    equatorialEmbed D x (Fin.last D) = 0 := by
  simp [equatorialEmbed]

theorem norm_equatorialEmbed (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    ‖equatorialEmbed D x‖ = ‖x‖ :=
  (equatorialEmbed D).norm_map x

theorem inner_equatorialEmbed (D : ℕ) (x y : EuclideanSpace ℝ (Fin D)) :
    ⟪equatorialEmbed D x, equatorialEmbed D y⟫ = ⟪x, y⟫ :=
  (equatorialEmbed D).inner_map_map x y

/-! ### Stereographic Projection and Inverse Coordinate Maps -/

/-- Ambient formula for $\mathcal{P}_D(\chi)_i = \chi_i / (1 - \chi_{D+1})$. -/
@[expose] def stereoProjAmbient (D : ℕ) (χ : EuclideanSpace ℝ (Fin (D + 1))) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun i : Fin D ↦ χ (Fin.castSucc i) / (1 - χ (Fin.last D)))

@[simp]
theorem stereoProjAmbient_apply (D : ℕ) (χ : EuclideanSpace ℝ (Fin (D + 1))) (i : Fin D) :
    stereoProjAmbient D χ i = χ (Fin.castSucc i) / (1 - χ (Fin.last D)) :=
  rfl

/-- Generalized stereographic projection
$\mathcal{P}_D : \mathcal{S}^D \setminus \{\mathsf{N}\} \to \mathbb{R}^D$. -/
@[expose] def stereoProj (D : ℕ) (χ : PuncturedSphere D) : EuclideanSpace ℝ (Fin D) :=
  stereoProjAmbient D χ.1.1

theorem stereoProj_def (D : ℕ) (χ : PuncturedSphere D) :
    stereoProj D χ = stereoProjAmbient D χ.1.1 :=
  rfl

@[simp]
theorem stereoProj_apply (D : ℕ) (χ : PuncturedSphere D) (i : Fin D) :
    stereoProj D χ i =
      (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.castSucc i) /
        (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) :=
  rfl

/-- Ambient formula for inverse generalized stereographic projection $\mathcal{P}_D^{-1}$. -/
@[expose] def stereoInvAmbient (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin (D + 1)) :=
  WithLp.toLp 2
    (Fin.snoc (fun i : Fin D ↦ 2 * x i / (‖x‖ ^ 2 + 1))
      ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)))

theorem stereoInvAmbient_def (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    stereoInvAmbient D x =
      WithLp.toLp 2
        (Fin.snoc (fun i : Fin D ↦ 2 * x i / (‖x‖ ^ 2 + 1))
          ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1))) :=
  rfl

@[simp]
theorem stereoInvAmbient_apply_castSucc (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    stereoInvAmbient D x (Fin.castSucc i) = 2 * x i / (‖x‖ ^ 2 + 1) := by
  simp [stereoInvAmbient]

@[simp]
theorem stereoInvAmbient_apply_last (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    stereoInvAmbient D x (Fin.last D) = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  simp [stereoInvAmbient]

/-- Linear conformal scaling factor $2 / (\|u\|^2 + 1)$ of $\mathcal{P}_D^{-1}$ at
$u \in \mathbb{R}^D$. -/
@[expose] def conformalFactorInv (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) : ℝ :=
  2 / (‖u‖ ^ 2 + 1)

theorem conformalFactorInv_def (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    conformalFactorInv D u = 2 / (‖u‖ ^ 2 + 1) :=
  rfl

/-! ### Finite Datasets, Dimensionality Reduction, and Dimensionality Increase -/

/-- A dataset of $n$ points in $\mathbb{R}^{D+1}$, indexed by `Fin n`. -/
abbrev Dataset (n D : ℕ) : Type :=
  Fin n → EuclideanSpace ℝ (Fin (D + 1))

/-- Empirical mean vector $\frac{1}{n} \sum_{\nu=1}^n \mathbf{x}^{(\nu)}$ of a dataset. -/
@[expose] def datasetMean (n D : ℕ) (X : Dataset n D) : EuclideanSpace ℝ (Fin (D + 1)) :=
  (n : ℝ)⁻¹ • ∑ ν : Fin n, X ν

theorem datasetMean_def (n D : ℕ) (X : Dataset n D) :
    datasetMean n D X = (n : ℝ)⁻¹ • ∑ ν : Fin n, X ν :=
  rfl

@[simp]
theorem datasetMean_apply (n D : ℕ) (X : Dataset n D) (i : Fin (D + 1)) :
    datasetMean n D X i = (n : ℝ)⁻¹ * ∑ ν : Fin n, X ν i := by
  simp [datasetMean, Finset.sum_apply]

/-- Radial normalization $x \mapsto \|x\|^{-1} x$ in $\mathbb{R}^{m+1}$. -/
@[expose] def radialNormalize (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  ‖x‖⁻¹ • x

theorem radialNormalize_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    radialNormalize m x = ‖x‖⁻¹ • x :=
  rfl

@[simp]
theorem radialNormalize_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    radialNormalize m x i = ‖x‖⁻¹ * x i :=
  rfl

/-- Single-step radial-stereographic reduction from $\mathbb{R}^{m+1}$ to $\mathbb{R}^m$. -/
@[expose] def stereoReduceStep (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin m) :=
  stereoProjAmbient m (radialNormalize m x)

theorem stereoReduceStep_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    stereoReduceStep m x = stereoProjAmbient m (radialNormalize m x) :=
  rfl

/-- Iterated radial-stereographic dimensionality reduction from $\mathbb{R}^{D+1}$ to
$\mathbb{R}^{d+1}$. -/
@[expose] def stereoReduce (D d : ℕ) :
    EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
  match D with
  | 0 => fun x ↦
    if h : d = 0 then WithLp.toLp 2 (fun i : Fin (d + 1) ↦ x ⟨i.1, by omega⟩) else 0
  | D' + 1 => fun x ↦
    if h : d = D' + 1 then WithLp.toLp 2 (fun i : Fin (d + 1) ↦ x ⟨i.1, by omega⟩)
    else if d ≤ D' then stereoReduce D' d (stereoReduceStep (D' + 1) x)
    else 0

/-- Dataset-level application of iterated radial-stereographic dimensionality reduction. -/
@[expose] def stereoReduceDataset {n : ℕ} (D d : ℕ) (X : Dataset n D) : Dataset n d :=
  fun ν ↦ stereoReduce D d (X ν)

theorem stereoReduceDataset_def {n : ℕ} (D d : ℕ) (X : Dataset n D) :
    stereoReduceDataset D d X = fun ν ↦ stereoReduce D d (X ν) :=
  rfl

@[simp]
theorem stereoReduceDataset_apply {n : ℕ} (D d : ℕ) (X : Dataset n D) (ν : Fin n) :
    stereoReduceDataset D d X ν = stereoReduce D d (X ν) :=
  rfl

/-- Arithmetic operation count $n \sum_{k=0}^{D - d - 1} (4(D - k) + 5)$ of `stereoReduce`. -/
@[expose] def reductionOpsCount (n D d : ℕ) : ℕ :=
  n * ∑ k ∈ Finset.range (D - d), (4 * (D - k) + 5)

theorem reductionOpsCount_def (n D d : ℕ) :
    reductionOpsCount n D d = n * ∑ k ∈ Finset.range (D - d), (4 * (D - k) + 5) :=
  rfl

/-- Single-step inverse stereographic lifting from $\mathbb{R}^{m+1}$ into $\mathbb{R}^{m+2}$. -/
@[expose] def stereoIncreaseStep (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 2)) :=
  stereoInvAmbient (m + 1)

theorem stereoIncreaseStep_def (m : ℕ) :
    stereoIncreaseStep m = stereoInvAmbient (m + 1) :=
  rfl

@[simp]
theorem stereoIncreaseStep_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    stereoIncreaseStep m x = stereoInvAmbient (m + 1) x :=
  rfl

/-- Iterated inverse-stereographic lifting from $\mathbb{R}^{D+1}$ into $\mathbb{R}^{D'+1}$. -/
@[expose] def stereoIncrease (D : ℕ) :
    ∀ D' : ℕ, EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin (D' + 1))
  | 0, x => if h : D = 0 then h ▸ x else 0
  | D' + 1, x =>
    if h : D = D' + 1 then h ▸ x
    else if D ≤ D' then stereoIncreaseStep D' (stereoIncrease D D' x)
    else 0

/-- Dataset-level application of iterated inverse-stereographic dimensionality increase. -/
@[expose] def stereoIncreaseDataset {n : ℕ} (D D' : ℕ) (X : Dataset n D) : Dataset n D' :=
  fun ν ↦ stereoIncrease D D' (X ν)

theorem stereoIncreaseDataset_def {n : ℕ} (D D' : ℕ) (X : Dataset n D) :
    stereoIncreaseDataset D D' X = fun ν ↦ stereoIncrease D D' (X ν) :=
  rfl

@[simp]
theorem stereoIncreaseDataset_apply {n : ℕ} (D D' : ℕ) (X : Dataset n D) (ν : Fin n) :
    stereoIncreaseDataset D D' X ν = stereoIncrease D D' (X ν) :=
  rfl

/-- Total arithmetic operation count $n \sum_{\ell=D}^{D'-1} (4\ell + 8)$ of `stereoIncrease`. -/
@[expose] def increaseOpsCount (n D D' : ℕ) : ℕ :=
  n * ∑ l ∈ Finset.Ico D D', (4 * l + 8)

theorem increaseOpsCount_def (n D D' : ℕ) :
    increaseOpsCount n D D' = n * ∑ l ∈ Finset.Ico D D', (4 * l + 8) :=
  rfl

/-- Property that a map preserves all Euclidean angles formed at vertices of triples of points. -/
@[expose] def IsPointAnglePreserving {D D' : ℕ}
    (f : EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin (D' + 1))) : Prop :=
  ∀ x₀ x₁ x₂ : EuclideanSpace ℝ (Fin (D + 1)),
    InnerProductGeometry.angle (f x₀ - f x₁) (f x₂ - f x₁) =
      InnerProductGeometry.angle (x₀ - x₁) (x₂ - x₁)

@[simp, grind =]
theorem isPointAnglePreserving_iff {D D' : ℕ}
    (f : EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin (D' + 1))) :
    IsPointAnglePreserving f ↔
      ∀ x₀ x₁ x₂ : EuclideanSpace ℝ (Fin (D + 1)),
        InnerProductGeometry.angle (f x₀ - f x₁) (f x₂ - f x₁) =
          InnerProductGeometry.angle (x₀ - x₁) (x₂ - x₁) :=
  Iff.rfl

/-- Property that a map preserves all central Euclidean angles between pairs of vectors. -/
@[expose] def IsCentralAnglePreserving {D D' : ℕ}
    (f : EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin (D' + 1))) : Prop :=
  ∀ u₀ u₁ : EuclideanSpace ℝ (Fin (D + 1)),
    InnerProductGeometry.angle (f u₀) (f u₁) = InnerProductGeometry.angle u₀ u₁

@[simp, grind =]
theorem isCentralAnglePreserving_iff {D D' : ℕ}
    (f : EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin (D' + 1))) :
    IsCentralAnglePreserving f ↔
      ∀ u₀ u₁ : EuclideanSpace ℝ (Fin (D + 1)),
        InnerProductGeometry.angle (f u₀) (f u₁) = InnerProductGeometry.angle u₀ u₁ :=
  Iff.rfl

end Papers.arxiv_2512_11916
