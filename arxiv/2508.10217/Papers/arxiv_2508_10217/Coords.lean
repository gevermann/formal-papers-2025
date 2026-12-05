module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Diatta, M. Ciss, A. S. Diallo, "Ricci
   Solitons on a family of three dimensional Lorentzian Walker manifolds", arXiv:2508.10217,
   https://arxiv.org/abs/2508.10217. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Coordinate Model Space, Partial Derivatives, and Open Boxes on `ℝ³`

This module sets up the 3-dimensional real coordinate model `(t, x, y)` on
`EuclideanSpace ℝ (Fin 3)`, coordinate partial derivatives `∂_t, ∂_x, ∂_y`, Schwarz mixed-partial
symmetry, open rectangular boxes `(t₀, t₁) × (x₀, x₁) × (y₀, y₁)`, coordinate slice maps, and
line-integration lemmas used throughout the formalization of Diatta, Ciss, and Diallo
(`arXiv:2508.10217`).

## Main declarations

* `Papers.arxiv_2508_10217.E3`, `Papers.arxiv_2508_10217.I3`: the 3-dimensional Euclidean model
  space `(t, x, y)` and its boundaryless model with corners.
* `Papers.arxiv_2508_10217.mkWalkerPt`, `Papers.arxiv_2508_10217.walkerBasis`,
  `Papers.arxiv_2508_10217.projE3`, `Papers.arxiv_2508_10217.walkerTangentEquiv`: coordinate
  points, standard basis, projections, and tangent-space equivalence on open subsets `U ⊆ E3`.
* `Papers.arxiv_2508_10217.partialCoord`, `Papers.arxiv_2508_10217.partialT`,
  `Papers.arxiv_2508_10217.partialX`, `Papers.arxiv_2508_10217.partialY`: coordinate partial
  derivatives, smoothness preservation, and Schwarz symmetry (`partialCoord_comm`).
* `Papers.arxiv_2508_10217.walkerBox3`, `Papers.arxiv_2508_10217.sliceTMap`,
  `Papers.arxiv_2508_10217.sliceXMap`, `Papers.arxiv_2508_10217.sliceTXMap`: open coordinate
  boxes, slice projections, and integration along coordinate lines
  (`eq_sliceT_of_partialT_eq_zero`, `eq_sliceX_of_partialX_eq_zero`,
  `eq_affineX_of_partialX_eq_const`).

## Source correspondence

* Section 2 of Diatta, Ciss, and Diallo (`arXiv:2508.10217`):
  local coordinates `(t, x, y)` on an open subset `𝒪 ⊂ ℝ³`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter Metric Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2508_10217

/-! ### 1. Coordinate Model Space `(t, x, y)` -/

/-- The 3-dimensional real Euclidean coordinate space `(t, x, y)`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The canonical boundaryless model with corners on `E3`. -/
abbrev I3 : ModelWithCorners ℝ E3 E3 := 𝓘(ℝ, E3)

/-- Constructs a point `(t, x, y) : E3` in Walker coordinates. -/
def mkWalkerPt (t x y : ℝ) : E3 := !₂[t, x, y]

theorem mkWalkerPt_def (t x y : ℝ) : mkWalkerPt t x y = !₂[t, x, y] := by rfl

@[simp, grind =]
theorem mkWalkerPt_zero (t x y : ℝ) : mkWalkerPt t x y 0 = t := by
  simp [mkWalkerPt_def]

@[simp, grind =]
theorem mkWalkerPt_one (t x y : ℝ) : mkWalkerPt t x y 1 = x := by
  simp [mkWalkerPt_def]

@[simp, grind =]
theorem mkWalkerPt_two (t x y : ℝ) : mkWalkerPt t x y 2 = y := by
  simp [mkWalkerPt_def]

@[simp]
theorem mkWalkerPt_eta (p : E3) : mkWalkerPt (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> simp

theorem mkWalkerPt_inj {t₁ x₁ y₁ t₂ x₂ y₂ : ℝ} :
    mkWalkerPt t₁ x₁ y₁ = mkWalkerPt t₂ x₂ y₂ ↔ t₁ = t₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrArg (fun p : E3 ↦ p 0) h
    · simpa using congrArg (fun p : E3 ↦ p 1) h
    · simpa using congrArg (fun p : E3 ↦ p 2) h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The standard orthonormal coordinate basis `(∂_t, ∂_x, ∂_y)` of `E3`. -/
def walkerBasis : Module.Basis (Fin 3) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

theorem walkerBasis_def :
    walkerBasis = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by rfl

@[simp]
theorem walkerBasis_apply (i j : Fin 3) :
    walkerBasis i j = if i = j then (1 : ℝ) else 0 := by
  rw [walkerBasis_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem walkerBasis_zero : walkerBasis 0 = mkWalkerPt 1 0 0 := by
  ext i; fin_cases i <;> simp

theorem walkerBasis_one : walkerBasis 1 = mkWalkerPt 0 1 0 := by
  ext i; fin_cases i <;> simp

theorem walkerBasis_two : walkerBasis 2 = mkWalkerPt 0 0 1 := by
  ext i; fin_cases i <;> simp

/-- The `i`-th continuous linear coordinate projection on `E3`. -/
def projE3 (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

theorem projE3_def (i : Fin 3) : projE3 i = EuclideanSpace.proj i := by rfl

@[simp, grind =]
theorem projE3_apply (i : Fin 3) (v : E3) : projE3 i v = v i := by rfl

theorem projE3_walkerBasis (i j : Fin 3) :
    projE3 i (walkerBasis j) = if i = j then (1 : ℝ) else 0 := by
  rw [projE3_apply, walkerBasis_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ (fun q : E3 ↦ q i) := by
  have h : (fun q : E3 ↦ q i) = projE3 i := funext fun q ↦ (projE3_apply i q).symm
  rw [h]
  exact (projE3 i).contDiff

theorem contDiffOn_coord (i : Fin 3) (s : Set E3) : ContDiffOn ℝ ∞ (fun q : E3 ↦ q i) s :=
  (contDiff_coord i).contDiffOn

theorem differentiableAt_coord (i : Fin 3) (p : E3) :
    DifferentiableAt ℝ (fun q : E3 ↦ q i) p :=
  (contDiff_coord i).differentiable (by simp) p

/-- Canonical identification between `TangentSpace I3 p` on an open subset `U : Opens E3` and the
coordinate vector space `E3`. -/
def walkerTangentEquiv {U : Opens E3} (p : U) : TangentSpace I3 p ≃L[ℝ] E3 :=
  (tangentSpaceOpenEquiv (I := I3) p).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E3))

theorem walkerTangentEquiv_def {U : Opens E3} (p : U) :
    walkerTangentEquiv p =
      (tangentSpaceOpenEquiv (I := I3) p).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E3)) := by
  rfl

theorem walkerTangentEquiv_apply {U : Opens E3} (p : U) (v : TangentSpace I3 p) :
    walkerTangentEquiv p v = v := by
  rw [walkerTangentEquiv_def, ContinuousLinearEquiv.trans_apply, NormedSpace.fromTangentSpace_apply,
    tangentSpaceOpenEquiv_apply]

theorem walkerTangentEquiv_symm_apply {U : Opens E3} (p : U) (v : E3) :
    (walkerTangentEquiv p).symm v = v := by
  have h : (walkerTangentEquiv p).symm v =
      (tangentSpaceOpenEquiv (I := I3) p).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E3)).symm v) := rfl
  rw [h, tangentSpaceOpenEquiv_symm_apply, NormedSpace.fromTangentSpace_symm_apply]

/-- Decomposition of any vector `v : E3` in the standard coordinate basis. -/
theorem eq_sum_walkerBasis (v : E3) :
    v = v 0 • walkerBasis 0 + v 1 • walkerBasis 1 + v 2 • walkerBasis 2 := by
  ext i; fin_cases i <;> simp

/-- Bilinear evaluation on `E3` expanded in the standard coordinate basis `(e₀, e₁, e₂)`. -/
theorem clm2_apply_walkerBasis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E3 →L[ℝ] E3 →L[ℝ] F) (u v : E3) :
    B u v =
      (u 0 * v 0) • B (walkerBasis 0) (walkerBasis 0) +
      (u 0 * v 1) • B (walkerBasis 0) (walkerBasis 1) +
      (u 0 * v 2) • B (walkerBasis 0) (walkerBasis 2) +
      (u 1 * v 0) • B (walkerBasis 1) (walkerBasis 0) +
      (u 1 * v 1) • B (walkerBasis 1) (walkerBasis 1) +
      (u 1 * v 2) • B (walkerBasis 1) (walkerBasis 2) +
      (u 2 * v 0) • B (walkerBasis 2) (walkerBasis 0) +
      (u 2 * v 1) • B (walkerBasis 2) (walkerBasis 1) +
      (u 2 * v 2) • B (walkerBasis 2) (walkerBasis 2) := by
  conv_lhs => rw [eq_sum_walkerBasis u, eq_sum_walkerBasis v]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul]
  simp only [mul_comm (v _)]
  abel

/-! ### 2. Coordinate Partial Derivatives and Schwarz Symmetry -/

/-- The `i`-th coordinate partial derivative `∂_i φ` at `p : E3`. -/
def partialCoord (i : Fin 3) (φ : E3 → ℝ) (p : E3) : ℝ :=
  fderiv ℝ φ p (walkerBasis i)

theorem partialCoord_def (i : Fin 3) (φ : E3 → ℝ) (p : E3) :
    partialCoord i φ p = fderiv ℝ φ p (walkerBasis i) := by rfl

/-- Partial derivative with respect to `t` (`∂_t φ`). -/
def partialT (φ : E3 → ℝ) (p : E3) : ℝ := partialCoord 0 φ p

/-- Partial derivative with respect to `x` (`∂_x φ`). -/
def partialX (φ : E3 → ℝ) (p : E3) : ℝ := partialCoord 1 φ p

/-- Partial derivative with respect to `y` (`∂_y φ`). -/
def partialY (φ : E3 → ℝ) (p : E3) : ℝ := partialCoord 2 φ p

theorem partialT_def (φ : E3 → ℝ) (p : E3) : partialT φ p = partialCoord 0 φ p := by rfl
theorem partialX_def (φ : E3 → ℝ) (p : E3) : partialX φ p = partialCoord 1 φ p := by rfl
theorem partialY_def (φ : E3 → ℝ) (p : E3) : partialY φ p = partialCoord 2 φ p := by rfl

theorem partialT_eq (φ : E3 → ℝ) : partialT φ = partialCoord 0 φ := funext (partialT_def φ)
theorem partialX_eq (φ : E3 → ℝ) : partialX φ = partialCoord 1 φ := funext (partialX_def φ)
theorem partialY_eq (φ : E3 → ℝ) : partialY φ = partialCoord 2 φ := funext (partialY_def φ)

theorem differentiableAt_of_contDiffOn {φ : E3 → ℝ} {U : Opens E3}
    (hφ : ContDiffOn ℝ ∞ φ (U : Set E3)) {p : E3} (hp : p ∈ (U : Set E3)) :
    DifferentiableAt ℝ φ p :=
  (hφ.contDiffAt (U.isOpen.mem_nhds hp)).differentiableAt (by simp)

theorem contDiffOn_partialCoord {φ : E3 → ℝ} {U : Opens E3}
    (hφ : ContDiffOn ℝ ∞ φ (U : Set E3)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (partialCoord i φ) (U : Set E3) := by
  intro p hp
  have hAt : ContDiffAt ℝ ∞ φ p := hφ.contDiffAt (U.isOpen.mem_nhds hp)
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ φ) p :=
    hAt.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)
  exact (hdf.clm_apply contDiffAt_const).contDiffWithinAt

theorem contDiffAt_partialCoord {φ : E3 → ℝ} {p : E3}
    (hφ : ContDiffAt ℝ ∞ φ p) (i : Fin 3) :
    ContDiffAt ℝ ∞ (partialCoord i φ) p :=
  (hφ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiffAt_const

theorem contDiffOn_partialT {φ : E3 → ℝ} {U : Opens E3} (hφ : ContDiffOn ℝ ∞ φ (U : Set E3)) :
    ContDiffOn ℝ ∞ (partialT φ) (U : Set E3) :=
  contDiffOn_partialCoord hφ 0

theorem contDiffOn_partialX {φ : E3 → ℝ} {U : Opens E3} (hφ : ContDiffOn ℝ ∞ φ (U : Set E3)) :
    ContDiffOn ℝ ∞ (partialX φ) (U : Set E3) :=
  contDiffOn_partialCoord hφ 1

theorem contDiffOn_partialY {φ : E3 → ℝ} {U : Opens E3} (hφ : ContDiffOn ℝ ∞ φ (U : Set E3)) :
    ContDiffOn ℝ ∞ (partialY φ) (U : Set E3) :=
  contDiffOn_partialCoord hφ 2

/-- Schwarz symmetry of mixed coordinate partial derivatives for smooth functions on `U`. -/
theorem partialCoord_comm {φ : E3 → ℝ} {U : Opens E3}
    (hφ : ContDiffOn ℝ ∞ φ (U : Set E3)) {p : E3} (hp : p ∈ (U : Set E3)) (i j : Fin 3) :
    partialCoord i (partialCoord j φ) p = partialCoord j (partialCoord i φ) p := by
  have hAt : ContDiffAt ℝ ∞ φ p := hφ.contDiffAt (U.isOpen.mem_nhds hp)
  have hsymm : IsSymmSndFDerivAt ℝ φ p :=
    hAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hAt.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiableAt (by simp)
  have heq (k l : Fin 3) :
      partialCoord k (partialCoord l φ) p =
        fderiv ℝ (fderiv ℝ φ) p (walkerBasis k) (walkerBasis l) := by
    change fderiv ℝ (fun y ↦ (fderiv ℝ φ y) (walkerBasis l)) p (walkerBasis k) = _
    rw [fderiv_clm_apply hdf (differentiableAt_const (walkerBasis l))]
    simp
  rw [heq i j, heq j i]
  exact hsymm.eq (walkerBasis i) (walkerBasis j)

theorem partialCoord_congr_of_eventuallyEq {φ ψ : E3 → ℝ} {p : E3}
    (h : φ =ᶠ[𝓝 p] ψ) (i : Fin 3) :
    partialCoord i φ p = partialCoord i ψ p := by
  simp only [partialCoord_def, h.fderiv_eq]

theorem partialCoord_eqOn_of_eqOn {φ ψ : E3 → ℝ} {U : Opens E3}
    (h : Set.EqOn φ ψ (U : Set E3)) (i : Fin 3) :
    Set.EqOn (partialCoord i φ) (partialCoord i ψ) (U : Set E3) := fun _ hp ↦
  partialCoord_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hp) h) i

theorem partialT_eqOn_of_eqOn {φ ψ : E3 → ℝ} {U : Opens E3}
    (h : Set.EqOn φ ψ (U : Set E3)) :
    Set.EqOn (partialT φ) (partialT ψ) (U : Set E3) := by
  rw [partialT_eq, partialT_eq]
  exact partialCoord_eqOn_of_eqOn h 0

theorem partialX_eqOn_of_eqOn {φ ψ : E3 → ℝ} {U : Opens E3}
    (h : Set.EqOn φ ψ (U : Set E3)) :
    Set.EqOn (partialX φ) (partialX ψ) (U : Set E3) := by
  rw [partialX_eq, partialX_eq]
  exact partialCoord_eqOn_of_eqOn h 1

theorem partialY_eqOn_of_eqOn {φ ψ : E3 → ℝ} {U : Opens E3}
    (h : Set.EqOn φ ψ (U : Set E3)) :
    Set.EqOn (partialY φ) (partialY ψ) (U : Set E3) := by
  rw [partialY_eq, partialY_eq]
  exact partialCoord_eqOn_of_eqOn h 2

@[simp]
theorem partialCoord_const (i : Fin 3) (c : ℝ) (p : E3) :
    partialCoord i (fun _ ↦ c) p = 0 := by
  simp [partialCoord_def]

theorem partialCoord_const_fun (i : Fin 3) (c : ℝ) :
    partialCoord i (fun _ ↦ c) = fun _ ↦ 0 :=
  funext (partialCoord_const i c)

@[simp]
theorem partialT_const (c : ℝ) (p : E3) : partialT (fun _ ↦ c) p = 0 := by
  rw [partialT_def, partialCoord_const]

@[simp]
theorem partialX_const (c : ℝ) (p : E3) : partialX (fun _ ↦ c) p = 0 := by
  rw [partialX_def, partialCoord_const]

@[simp]
theorem partialY_const (c : ℝ) (p : E3) : partialY (fun _ ↦ c) p = 0 := by
  rw [partialY_def, partialCoord_const]

theorem partialT_const_fun (c : ℝ) : partialT (fun _ ↦ c) = fun _ ↦ 0 :=
  funext (partialT_const c)

theorem partialX_const_fun (c : ℝ) : partialX (fun _ ↦ c) = fun _ ↦ 0 :=
  funext (partialX_const c)

theorem partialY_const_fun (c : ℝ) : partialY (fun _ ↦ c) = fun _ ↦ 0 :=
  funext (partialY_const c)

theorem partialCoord_eq_zero_of_eqOn_zero {φ : E3 → ℝ} {U : Opens E3}
    (h : ∀ q ∈ (U : Set E3), φ q = 0) (i : Fin 3) {p : E3} (hp : p ∈ (U : Set E3)) :
    partialCoord i φ p = 0 :=
  (partialCoord_eqOn_of_eqOn (ψ := fun _ ↦ 0) h i hp).trans (partialCoord_const i 0 p)

@[simp]
theorem partialCoord_proj (i j : Fin 3) (p : E3) :
    partialCoord i (fun q : E3 ↦ q j) p = if i = j then 1 else 0 := by
  have hf : HasFDerivAt (projE3 j : E3 → ℝ) (projE3 j) p := (projE3 j).hasFDerivAt
  change fderiv ℝ (projE3 j : E3 → ℝ) p (walkerBasis i) = _
  rw [hf.fderiv, projE3_walkerBasis]
  fin_cases i <;> fin_cases j <;> simp

theorem partialCoord_add {φ ψ : E3 → ℝ} {p : E3}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) (i : Fin 3) :
    partialCoord i (fun y ↦ φ y + ψ y) p = partialCoord i φ p + partialCoord i ψ p := by
  simp only [partialCoord_def, fderiv_fun_add hφ hψ, add_apply]

theorem partialCoord_sub {φ ψ : E3 → ℝ} {p : E3}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) (i : Fin 3) :
    partialCoord i (fun y ↦ φ y - ψ y) p = partialCoord i φ p - partialCoord i ψ p := by
  simp only [partialCoord_def, fderiv_fun_sub hφ hψ, sub_apply]

theorem partialCoord_neg (φ : E3 → ℝ) (p : E3) (i : Fin 3) :
    partialCoord i (fun y ↦ -φ y) p = -partialCoord i φ p := by
  change fderiv ℝ (-φ) p (walkerBasis i) = _
  simp only [partialCoord_def, fderiv_neg, neg_apply]

theorem partialCoord_const_mul (c : ℝ) {φ : E3 → ℝ} {p : E3}
    (hφ : DifferentiableAt ℝ φ p) (i : Fin 3) :
    partialCoord i (fun y ↦ c * φ y) p = c * partialCoord i φ p := by
  have hsmul : (fun y ↦ c * φ y) = c • φ := rfl
  rw [partialCoord_def, hsmul, fderiv_const_smul hφ, smul_apply, smul_eq_mul, partialCoord_def]

theorem partialCoord_mul {φ ψ : E3 → ℝ} {p : E3}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) (i : Fin 3) :
    partialCoord i (fun y ↦ φ y * ψ y) p =
      partialCoord i φ p * ψ p + φ p * partialCoord i ψ p := by
  simp only [partialCoord_def, fderiv_fun_mul hφ hψ, add_apply, smul_apply, smul_eq_mul]
  ring

theorem partialCoord_line_hasDerivAt {φ : E3 → ℝ} {p : E3}
    (hφ : DifferentiableAt ℝ φ p) (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ φ (p + s • walkerBasis i)) (partialCoord i φ p) (0 : ℝ) := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • walkerBasis i) (walkerBasis i) (0 : ℝ) := by
    have h0 : HasDerivAt (fun s : ℝ ↦ p + s • walkerBasis i)
        (0 + (1 : ℝ) • walkerBasis i) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const (walkerBasis i))
    simpa only [zero_add, one_smul] using h0
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ p) (p + (0 : ℝ) • walkerBasis i) := by
    simpa only [zero_smul, add_zero] using hφ.hasFDerivAt
  have hc := hφ0.comp_hasDerivAt (0 : ℝ) hline
  simpa only [partialCoord_def, Function.comp_def, mul_one] using hc

theorem partialT_eq_of_hasDerivAt {φ : E3 → ℝ} {t x y r : ℝ}
    (hφ : DifferentiableAt ℝ φ (mkWalkerPt t x y))
    (hd : HasDerivAt (fun s : ℝ ↦ φ (mkWalkerPt s x y)) r t) :
    partialT φ (mkWalkerPt t x y) = r := by
  have heq : (fun s : ℝ ↦ φ (mkWalkerPt (t + s) x y)) =
      fun s : ℝ ↦ φ (mkWalkerPt t x y + s • walkerBasis 0) := by
    funext s; congr 1; ext i; fin_cases i <;> simp [walkerBasis_zero]
  have hd' : HasDerivAt (fun s : ℝ ↦ φ (mkWalkerPt s x y)) r (t + (0 : ℝ)) := by
    simpa only [add_zero] using hd
  have hd0 : HasDerivAt (fun s : ℝ ↦ φ (mkWalkerPt (t + s) x y)) r (0 : ℝ) := by
    have ht : HasDerivAt (fun s : ℝ ↦ t + s) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add t
    simpa only [Function.comp_def, mul_one] using hd'.comp (0 : ℝ) ht
  rw [heq] at hd0
  exact (partialCoord_line_hasDerivAt hφ 0).unique hd0

theorem partialX_eq_of_hasDerivAt {φ : E3 → ℝ} {t x y r : ℝ}
    (hφ : DifferentiableAt ℝ φ (mkWalkerPt t x y))
    (hd : HasDerivAt (fun s : ℝ ↦ φ (mkWalkerPt t s y)) r x) :
    partialX φ (mkWalkerPt t x y) = r := by
  have heq : (fun s : ℝ ↦ φ (mkWalkerPt t (x + s) y)) =
      fun s : ℝ ↦ φ (mkWalkerPt t x y + s • walkerBasis 1) := by
    funext s; congr 1; ext i; fin_cases i <;> simp [walkerBasis_one]
  have hd' : HasDerivAt (fun s : ℝ ↦ φ (mkWalkerPt t s y)) r (x + (0 : ℝ)) := by
    simpa only [add_zero] using hd
  have hd0 : HasDerivAt (fun s : ℝ ↦ φ (mkWalkerPt t (x + s) y)) r (0 : ℝ) := by
    have hx : HasDerivAt (fun s : ℝ ↦ x + s) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add x
    simpa only [Function.comp_def, mul_one] using hd'.comp (0 : ℝ) hx
  rw [heq] at hd0
  exact (partialCoord_line_hasDerivAt hφ 1).unique hd0

theorem partialY_eq_of_hasDerivAt {φ : E3 → ℝ} {t x y r : ℝ}
    (hφ : DifferentiableAt ℝ φ (mkWalkerPt t x y))
    (hd : HasDerivAt (fun s : ℝ ↦ φ (mkWalkerPt t x s)) r y) :
    partialY φ (mkWalkerPt t x y) = r := by
  have heq : (fun s : ℝ ↦ φ (mkWalkerPt t x (y + s))) =
      fun s : ℝ ↦ φ (mkWalkerPt t x y + s • walkerBasis 2) := by
    funext s; congr 1; ext i; fin_cases i <;> simp [walkerBasis_two]
  have hd' : HasDerivAt (fun s : ℝ ↦ φ (mkWalkerPt t x s)) r (y + (0 : ℝ)) := by
    simpa only [add_zero] using hd
  have hd0 : HasDerivAt (fun s : ℝ ↦ φ (mkWalkerPt t x (y + s))) r (0 : ℝ) := by
    have hy : HasDerivAt (fun s : ℝ ↦ y + s) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add y
    simpa only [Function.comp_def, mul_one] using hd'.comp (0 : ℝ) hy
  rw [heq] at hd0
  exact (partialCoord_line_hasDerivAt hφ 2).unique hd0

theorem partialT_eq_deriv {φ : E3 → ℝ} {t x y : ℝ}
    (hφ : DifferentiableAt ℝ φ (mkWalkerPt t x y)) :
    partialT φ (mkWalkerPt t x y) = deriv (fun s : ℝ ↦ φ (mkWalkerPt s x y)) t := by
  have hline : DifferentiableAt ℝ (fun s : ℝ ↦ mkWalkerPt s x y) t := by
    have : (fun s : ℝ ↦ mkWalkerPt s x y) = fun s ↦ mkWalkerPt 0 x y + s • walkerBasis 0 := by
      funext s; ext i; fin_cases i <;> simp
    rw [this]
    exact (differentiableAt_const _).add (differentiableAt_id.smul_const _)
  exact partialT_eq_of_hasDerivAt hφ (hφ.comp t hline).hasDerivAt

theorem partialX_eq_deriv {φ : E3 → ℝ} {t x y : ℝ}
    (hφ : DifferentiableAt ℝ φ (mkWalkerPt t x y)) :
    partialX φ (mkWalkerPt t x y) = deriv (fun s : ℝ ↦ φ (mkWalkerPt t s y)) x := by
  have hline : DifferentiableAt ℝ (fun s : ℝ ↦ mkWalkerPt t s y) x := by
    have : (fun s : ℝ ↦ mkWalkerPt t s y) = fun s ↦ mkWalkerPt t 0 y + s • walkerBasis 1 := by
      funext s; ext i; fin_cases i <;> simp
    rw [this]
    exact (differentiableAt_const _).add (differentiableAt_id.smul_const _)
  exact partialX_eq_of_hasDerivAt hφ (hφ.comp x hline).hasDerivAt

theorem partialY_eq_deriv {φ : E3 → ℝ} {t x y : ℝ}
    (hφ : DifferentiableAt ℝ φ (mkWalkerPt t x y)) :
    partialY φ (mkWalkerPt t x y) = deriv (fun s : ℝ ↦ φ (mkWalkerPt t x s)) y := by
  have hline : DifferentiableAt ℝ (fun s : ℝ ↦ mkWalkerPt t x s) y := by
    have : (fun s : ℝ ↦ mkWalkerPt t x s) = fun s ↦ mkWalkerPt t x 0 + s • walkerBasis 2 := by
      funext s; ext i; fin_cases i <;> simp
    rw [this]
    exact (differentiableAt_const _).add (differentiableAt_id.smul_const _)
  exact partialY_eq_of_hasDerivAt hφ (hφ.comp y hline).hasDerivAt

/-! ### 3. Open Rectangular Coordinate Boxes and Integration Lemmas -/

/-- Open rectangular coordinate box `(t₀, t₁) × (x₀, x₁) × (y₀, y₁)` in `E3`. -/
def walkerBox3 (t₀ t₁ x₀ x₁ y₀ y₁ : ℝ) : Opens E3 where
  carrier := {p : E3 | p 0 ∈ Set.Ioo t₀ t₁ ∧ p 1 ∈ Set.Ioo x₀ x₁ ∧ p 2 ∈ Set.Ioo y₀ y₁}
  is_open' := by
    rw [show {p : E3 | p 0 ∈ Set.Ioo t₀ t₁ ∧ p 1 ∈ Set.Ioo x₀ x₁ ∧ p 2 ∈ Set.Ioo y₀ y₁} =
        ((projE3 0 ⁻¹' Set.Ioo t₀ t₁) ∩
          ((projE3 1 ⁻¹' Set.Ioo x₀ x₁) ∩ (projE3 2 ⁻¹' Set.Ioo y₀ y₁))) by
      ext p; simp]
    refine IsOpen.inter ((projE3 0).continuous.isOpen_preimage _ isOpen_Ioo) ?_
    exact IsOpen.inter ((projE3 1).continuous.isOpen_preimage _ isOpen_Ioo)
      ((projE3 2).continuous.isOpen_preimage _ isOpen_Ioo)

@[simp, grind =]
theorem mem_walkerBox3 (t₀ t₁ x₀ x₁ y₀ y₁ : ℝ) (p : E3) :
    p ∈ walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ ↔
      p 0 ∈ Set.Ioo t₀ t₁ ∧ p 1 ∈ Set.Ioo x₀ x₁ ∧ p 2 ∈ Set.Ioo y₀ y₁ := by
  rfl

theorem walkerBox3_convex (t₀ t₁ x₀ x₁ y₀ y₁ : ℝ) :
    Convex ℝ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) := by
  intro p hp q hq a b ha hb hab
  simp only [SetLike.mem_coe, mem_walkerBox3, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp hq ⊢
  refine ⟨?_, ?_, ?_⟩
  · exact convex_Ioo t₀ t₁ hp.1 hq.1 ha hb hab
  · exact convex_Ioo x₀ x₁ hp.2.1 hq.2.1 ha hb hab
  · exact convex_Ioo y₀ y₁ hp.2.2 hq.2.2 ha hb hab

/-- Connectedness of an open rectangular coordinate box. -/
instance walkerBox3_preconnectedSpace (t₀ t₁ x₀ x₁ y₀ y₁ : ℝ) :
    PreconnectedSpace (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁) :=
  Subtype.preconnectedSpace (walkerBox3_convex t₀ t₁ x₀ x₁ y₀ y₁).isPreconnected

/-- The midpoint of `walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁`, inhabiting the box whenever
`t₀ < t₁`, `x₀ < x₁`, `y₀ < y₁`. -/
def walkerBox3Mid (t₀ t₁ x₀ x₁ y₀ y₁ : ℝ) : E3 :=
  mkWalkerPt ((t₀ + t₁) / 2) ((x₀ + x₁) / 2) ((y₀ + y₁) / 2)

theorem walkerBox3Mid_def (t₀ t₁ x₀ x₁ y₀ y₁ : ℝ) :
    walkerBox3Mid t₀ t₁ x₀ x₁ y₀ y₁ =
      mkWalkerPt ((t₀ + t₁) / 2) ((x₀ + x₁) / 2) ((y₀ + y₁) / 2) := by rfl

theorem walkerBox3Mid_mem {t₀ t₁ x₀ x₁ y₀ y₁ : ℝ}
    (ht : t₀ < t₁) (hx : x₀ < x₁) (hy : y₀ < y₁) :
    walkerBox3Mid t₀ t₁ x₀ x₁ y₀ y₁ ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) := by
  simp only [SetLike.mem_coe, walkerBox3Mid_def, mem_walkerBox3, mkWalkerPt_zero, mkWalkerPt_one,
    mkWalkerPt_two, Set.mem_Ioo]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Slice map freezing the `t`-coordinate to `tStar`. -/
def sliceTMap (tStar : ℝ) (p : E3) : E3 := mkWalkerPt tStar (p 1) (p 2)

/-- Slice map freezing the `x`-coordinate to `xStar`. -/
def sliceXMap (xStar : ℝ) (p : E3) : E3 := mkWalkerPt (p 0) xStar (p 2)

/-- Slice map freezing both `t` and `x` to `(tStar, xStar)`. -/
def sliceTXMap (tStar xStar : ℝ) (p : E3) : E3 := mkWalkerPt tStar xStar (p 2)

theorem sliceTMap_def (tStar : ℝ) (p : E3) :
    sliceTMap tStar p = mkWalkerPt tStar (p 1) (p 2) := by rfl

theorem sliceXMap_def (xStar : ℝ) (p : E3) :
    sliceXMap xStar p = mkWalkerPt (p 0) xStar (p 2) := by rfl

theorem sliceTXMap_def (tStar xStar : ℝ) (p : E3) :
    sliceTXMap tStar xStar p = mkWalkerPt tStar xStar (p 2) := by rfl

@[simp, grind =]
theorem sliceTMap_apply (tStar : ℝ) (p : E3) :
    sliceTMap tStar p = mkWalkerPt tStar (p 1) (p 2) := by rfl

@[simp, grind =]
theorem sliceXMap_apply (xStar : ℝ) (p : E3) :
    sliceXMap xStar p = mkWalkerPt (p 0) xStar (p 2) := by rfl

@[simp, grind =]
theorem sliceTXMap_apply (tStar xStar : ℝ) (p : E3) :
    sliceTXMap tStar xStar p = mkWalkerPt tStar xStar (p 2) := by rfl

theorem sliceXMap_sliceTMap (xStar tStar : ℝ) (p : E3) :
    sliceXMap xStar (sliceTMap tStar p) = sliceTXMap tStar xStar p := by
  simp

theorem contDiff_sliceTMap (tStar : ℝ) : ContDiff ℝ ∞ (sliceTMap tStar) := by
  have heq : sliceTMap tStar = fun p : E3 ↦
      mkWalkerPt tStar 0 0 + p 1 • walkerBasis 1 + p 2 • walkerBasis 2 := by
    funext p; ext i; fin_cases i <;> simp
  rw [heq]
  exact ((contDiff_const.add ((projE3 1).contDiff.smul contDiff_const)).add
    ((projE3 2).contDiff.smul contDiff_const))

theorem contDiff_sliceXMap (xStar : ℝ) : ContDiff ℝ ∞ (sliceXMap xStar) := by
  have heq : sliceXMap xStar = fun p : E3 ↦
      mkWalkerPt 0 xStar 0 + p 0 • walkerBasis 0 + p 2 • walkerBasis 2 := by
    funext p; ext i; fin_cases i <;> simp
  rw [heq]
  exact ((contDiff_const.add ((projE3 0).contDiff.smul contDiff_const)).add
    ((projE3 2).contDiff.smul contDiff_const))

theorem contDiff_sliceTXMap (tStar xStar : ℝ) : ContDiff ℝ ∞ (sliceTXMap tStar xStar) := by
  have heq : sliceTXMap tStar xStar = fun p : E3 ↦
      mkWalkerPt tStar xStar 0 + p 2 • walkerBasis 2 := by
    funext p; ext i; fin_cases i <;> simp
  rw [heq]
  exact (contDiff_const.add ((projE3 2).contDiff.smul contDiff_const))

theorem contDiffOn_comp_sliceT {t₀ t₁ x₀ x₁ y₀ y₁ tStar : ℝ} (htStar : tStar ∈ Set.Ioo t₀ t₁)
    {φ : E3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3)) :
    ContDiffOn ℝ ∞ (fun p ↦ φ (sliceTMap tStar p)) (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) :=
  hφ.comp (contDiff_sliceTMap tStar).contDiffOn fun p hp ↦ by
    simp only [SetLike.mem_coe, mem_walkerBox3, sliceTMap_apply, mkWalkerPt_zero, mkWalkerPt_one,
      mkWalkerPt_two] at hp ⊢
    exact ⟨htStar, hp.2.1, hp.2.2⟩

theorem contDiffOn_comp_sliceX {t₀ t₁ x₀ x₁ y₀ y₁ xStar : ℝ} (hxStar : xStar ∈ Set.Ioo x₀ x₁)
    {φ : E3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3)) :
    ContDiffOn ℝ ∞ (fun p ↦ φ (sliceXMap xStar p)) (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) :=
  hφ.comp (contDiff_sliceXMap xStar).contDiffOn fun p hp ↦ by
    simp only [SetLike.mem_coe, mem_walkerBox3, sliceXMap_apply, mkWalkerPt_zero, mkWalkerPt_one,
      mkWalkerPt_two] at hp ⊢
    exact ⟨hp.1, hxStar, hp.2.2⟩

theorem contDiffOn_comp_sliceTX {t₀ t₁ x₀ x₁ y₀ y₁ tStar xStar : ℝ}
    (htStar : tStar ∈ Set.Ioo t₀ t₁) (hxStar : xStar ∈ Set.Ioo x₀ x₁)
    {φ : E3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3)) :
    ContDiffOn ℝ ∞ (fun p ↦ φ (sliceTXMap tStar xStar p))
      (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) :=
  hφ.comp (contDiff_sliceTXMap tStar xStar).contDiffOn fun p hp ↦ by
    simp only [SetLike.mem_coe, mem_walkerBox3, sliceTXMap_apply, mkWalkerPt_zero, mkWalkerPt_one,
      mkWalkerPt_two] at hp ⊢
    exact ⟨htStar, hxStar, hp.2.2⟩

theorem partialT_comp_sliceT_eq_zero {t₀ t₁ x₀ x₁ y₀ y₁ tStar : ℝ}
    (htStar : tStar ∈ Set.Ioo t₀ t₁) {φ : E3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    {p : E3} (hp : p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3)) :
    partialT (fun q ↦ φ (sliceTMap tStar q)) p = 0 := by
  have hdiff : DifferentiableAt ℝ (fun q ↦ φ (sliceTMap tStar q)) p :=
    differentiableAt_of_contDiffOn (contDiffOn_comp_sliceT htStar hφ) hp
  rw [← mkWalkerPt_eta p] at hdiff ⊢
  refine partialT_eq_of_hasDerivAt hdiff ?_
  simpa using hasDerivAt_const (p 0) (φ (mkWalkerPt tStar (p 1) (p 2)))

theorem partialX_comp_sliceX_eq_zero {t₀ t₁ x₀ x₁ y₀ y₁ xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo x₀ x₁) {φ : E3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    {p : E3} (hp : p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3)) :
    partialX (fun q ↦ φ (sliceXMap xStar q)) p = 0 := by
  have hdiff : DifferentiableAt ℝ (fun q ↦ φ (sliceXMap xStar q)) p :=
    differentiableAt_of_contDiffOn (contDiffOn_comp_sliceX hxStar hφ) hp
  rw [← mkWalkerPt_eta p] at hdiff ⊢
  refine partialX_eq_of_hasDerivAt hdiff ?_
  simpa using hasDerivAt_const (p 1) (φ (mkWalkerPt (p 0) xStar (p 2)))

theorem partialT_comp_sliceTX_eq_zero {t₀ t₁ x₀ x₁ y₀ y₁ tStar xStar : ℝ}
    (htStar : tStar ∈ Set.Ioo t₀ t₁) (hxStar : xStar ∈ Set.Ioo x₀ x₁) {φ : E3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    {p : E3} (hp : p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3)) :
    partialT (fun q ↦ φ (sliceTXMap tStar xStar q)) p = 0 := by
  have hdiff : DifferentiableAt ℝ (fun q ↦ φ (sliceTXMap tStar xStar q)) p :=
    differentiableAt_of_contDiffOn (contDiffOn_comp_sliceTX htStar hxStar hφ) hp
  rw [← mkWalkerPt_eta p] at hdiff ⊢
  refine partialT_eq_of_hasDerivAt hdiff ?_
  simpa using hasDerivAt_const (p 0) (φ (mkWalkerPt tStar xStar (p 2)))

theorem partialX_comp_sliceTX_eq_zero {t₀ t₁ x₀ x₁ y₀ y₁ tStar xStar : ℝ}
    (htStar : tStar ∈ Set.Ioo t₀ t₁) (hxStar : xStar ∈ Set.Ioo x₀ x₁) {φ : E3 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    {p : E3} (hp : p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3)) :
    partialX (fun q ↦ φ (sliceTXMap tStar xStar q)) p = 0 := by
  have hdiff : DifferentiableAt ℝ (fun q ↦ φ (sliceTXMap tStar xStar q)) p :=
    differentiableAt_of_contDiffOn (contDiffOn_comp_sliceTX htStar hxStar hφ) hp
  rw [← mkWalkerPt_eta p] at hdiff ⊢
  refine partialX_eq_of_hasDerivAt hdiff ?_
  simpa using hasDerivAt_const (p 1) (φ (mkWalkerPt tStar xStar (p 2)))

private theorem line_contDiff_T (x y : ℝ) : ContDiff ℝ ∞ (fun s : ℝ ↦ mkWalkerPt s x y) := by
  have : (fun s : ℝ ↦ mkWalkerPt s x y) = fun s ↦ mkWalkerPt 0 x y + s • walkerBasis 0 := by
    funext s; ext i; fin_cases i <;> simp
  rw [this]; exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem line_contDiff_X (t y : ℝ) : ContDiff ℝ ∞ (fun s : ℝ ↦ mkWalkerPt t s y) := by
  have : (fun s : ℝ ↦ mkWalkerPt t s y) = fun s ↦ mkWalkerPt t 0 y + s • walkerBasis 1 := by
    funext s; ext i; fin_cases i <;> simp
  rw [this]; exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem line_contDiff_Y (t x : ℝ) : ContDiff ℝ ∞ (fun s : ℝ ↦ mkWalkerPt t x s) := by
  have : (fun s : ℝ ↦ mkWalkerPt t x s) = fun s ↦ mkWalkerPt t x 0 + s • walkerBasis 2 := by
    funext s; ext i; fin_cases i <;> simp
  rw [this]; exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- If `∂_t G = 0` on `walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁`, then `G` is independent of `t` on that box. -/
theorem eq_const_alongT_of_partialT_eq_zero {t₀ t₁ x₀ x₁ y₀ y₁ : ℝ}
    {G : E3 → ℝ} (hG : ContDiffOn ℝ ∞ G (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hd : ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialT G p = 0)
    {t t' x y : ℝ} (ht : t ∈ Set.Ioo t₀ t₁) (ht' : t' ∈ Set.Ioo t₀ t₁)
    (hx : x ∈ Set.Ioo x₀ x₁) (hy : y ∈ Set.Ioo y₀ y₁) :
    G (mkWalkerPt t x y) = G (mkWalkerPt t' x y) := by
  let g : ℝ → ℝ := fun s ↦ G (mkWalkerPt s x y)
  have hg : DifferentiableOn ℝ g (Set.Ioo t₀ t₁) := by
    intro s hs
    have hmem : mkWalkerPt s x y ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) := by
      rw [SetLike.mem_coe, mem_walkerBox3]; simp [hs, hx, hy]
    exact ((differentiableAt_of_contDiffOn hG hmem).comp s
      ((line_contDiff_T x y).differentiable (by simp) s)).differentiableWithinAt
  have hgd : Set.EqOn (deriv g) 0 (Set.Ioo t₀ t₁) := by
    intro s hs
    have hmem : mkWalkerPt s x y ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) := by
      rw [SetLike.mem_coe, mem_walkerBox3]; simp [hs, hx, hy]
    rw [Pi.zero_apply, ← partialT_eq_deriv (differentiableAt_of_contDiffOn hG hmem)]
    exact hd _ hmem
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg hgd ht ht'

/-- If `∂_x G = 0` on `walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁`, then `G` is independent of `x` on that box. -/
theorem eq_const_alongX_of_partialX_eq_zero {t₀ t₁ x₀ x₁ y₀ y₁ : ℝ}
    {G : E3 → ℝ} (hG : ContDiffOn ℝ ∞ G (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hd : ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialX G p = 0)
    {t x x' y : ℝ} (ht : t ∈ Set.Ioo t₀ t₁) (hx : x ∈ Set.Ioo x₀ x₁)
    (hx' : x' ∈ Set.Ioo x₀ x₁) (hy : y ∈ Set.Ioo y₀ y₁) :
    G (mkWalkerPt t x y) = G (mkWalkerPt t x' y) := by
  let g : ℝ → ℝ := fun s ↦ G (mkWalkerPt t s y)
  have hg : DifferentiableOn ℝ g (Set.Ioo x₀ x₁) := by
    intro s hs
    have hmem : mkWalkerPt t s y ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) := by
      rw [SetLike.mem_coe, mem_walkerBox3]; simp [ht, hs, hy]
    exact ((differentiableAt_of_contDiffOn hG hmem).comp s
      ((line_contDiff_X t y).differentiable (by simp) s)).differentiableWithinAt
  have hgd : Set.EqOn (deriv g) 0 (Set.Ioo x₀ x₁) := by
    intro s hs
    have hmem : mkWalkerPt t s y ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) := by
      rw [SetLike.mem_coe, mem_walkerBox3]; simp [ht, hs, hy]
    rw [Pi.zero_apply, ← partialX_eq_deriv (differentiableAt_of_contDiffOn hG hmem)]
    exact hd _ hmem
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg hgd hx hx'

/-- If `∂_y G = 0` on `walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁`, then `G` is independent of `y` on that box. -/
theorem eq_const_alongY_of_partialY_eq_zero {t₀ t₁ x₀ x₁ y₀ y₁ : ℝ}
    {G : E3 → ℝ} (hG : ContDiffOn ℝ ∞ G (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hd : ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialY G p = 0)
    {t x y y' : ℝ} (ht : t ∈ Set.Ioo t₀ t₁) (hx : x ∈ Set.Ioo x₀ x₁)
    (hy : y ∈ Set.Ioo y₀ y₁) (hy' : y' ∈ Set.Ioo y₀ y₁) :
    G (mkWalkerPt t x y) = G (mkWalkerPt t x y') := by
  let g : ℝ → ℝ := fun s ↦ G (mkWalkerPt t x s)
  have hg : DifferentiableOn ℝ g (Set.Ioo y₀ y₁) := by
    intro s hs
    have hmem : mkWalkerPt t x s ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) := by
      rw [SetLike.mem_coe, mem_walkerBox3]; simp [ht, hx, hs]
    exact ((differentiableAt_of_contDiffOn hG hmem).comp s
      ((line_contDiff_Y t x).differentiable (by simp) s)).differentiableWithinAt
  have hgd : Set.EqOn (deriv g) 0 (Set.Ioo y₀ y₁) := by
    intro s hs
    have hmem : mkWalkerPt t x s ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) := by
      rw [SetLike.mem_coe, mem_walkerBox3]; simp [ht, hx, hs]
    rw [Pi.zero_apply, ← partialY_eq_deriv (differentiableAt_of_contDiffOn hG hmem)]
    exact hd _ hmem
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg hgd hy hy'

theorem eq_sliceT_of_partialT_eq_zero {t₀ t₁ x₀ x₁ y₀ y₁ tStar : ℝ}
    (htStar : tStar ∈ Set.Ioo t₀ t₁)
    {G : E3 → ℝ} (hG : ContDiffOn ℝ ∞ G (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hd : ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialT G p = 0)
    {p : E3} (hp : p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3)) :
    G p = G (sliceTMap tStar p) := by
  rw [SetLike.mem_coe, mem_walkerBox3] at hp
  conv_lhs => rw [← mkWalkerPt_eta p]
  exact eq_const_alongT_of_partialT_eq_zero hG hd hp.1 htStar hp.2.1 hp.2.2

theorem eq_sliceX_of_partialX_eq_zero {t₀ t₁ x₀ x₁ y₀ y₁ xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo x₀ x₁)
    {G : E3 → ℝ} (hG : ContDiffOn ℝ ∞ G (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hd : ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialX G p = 0)
    {p : E3} (hp : p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3)) :
    G p = G (sliceXMap xStar p) := by
  rw [SetLike.mem_coe, mem_walkerBox3] at hp
  conv_lhs => rw [← mkWalkerPt_eta p]
  exact eq_const_alongX_of_partialX_eq_zero hG hd hp.1 hp.2.1 hxStar hp.2.2

theorem eq_affineX_of_partialX_eq_const {t₀ t₁ x₀ x₁ y₀ y₁ xStar c : ℝ}
    (hxStar : xStar ∈ Set.Ioo x₀ x₁)
    {B : E3 → ℝ} (hB : ContDiffOn ℝ ∞ B (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3))
    (hd : ∀ p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialX B p = c)
    {p : E3} (hp : p ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3)) :
    B p = c * p 1 + (B (sliceXMap xStar p) - c * xStar) := by
  let R : E3 → ℝ := fun q ↦ B q - c * q 1
  have hR : ContDiffOn ℝ ∞ R (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3) :=
    hB.sub (contDiff_const.mul (projE3 1).contDiff).contDiffOn
  have hRd : ∀ q ∈ (walkerBox3 t₀ t₁ x₀ x₁ y₀ y₁ : Set E3), partialX R q = 0 := by
    intro q hq
    have hBq := differentiableAt_of_contDiffOn hB hq
    have hxq : DifferentiableAt ℝ (fun y : E3 ↦ c * y 1) q :=
      (differentiableAt_const c).mul (projE3 1).differentiableAt
    have hmul : partialCoord 1 (fun y : E3 ↦ c * y 1) q = c := by
      have h1 : partialCoord 1 (fun y : E3 ↦ c * projE3 1 y) q =
          c * partialCoord 1 (projE3 1) q :=
        partialCoord_const_mul c (projE3 1).differentiableAt 1
      change partialCoord 1 (fun y : E3 ↦ c * projE3 1 y) q = c
      rw [h1]
      change c * partialCoord 1 (fun y : E3 ↦ y 1) q = c
      simp
    rw [partialX_def, partialCoord_sub hBq hxq 1, hmul]
    change partialX B q - c = 0
    rw [hd q hq, sub_self]
  have heq := eq_sliceX_of_partialX_eq_zero hxStar hR hRd hp
  have hs : sliceXMap xStar p 1 = xStar := by simp
  dsimp only [R] at heq
  rw [hs] at heq
  linarith

end Papers.arxiv_2508_10217

end
