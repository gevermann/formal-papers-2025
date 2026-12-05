module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.EisensteinCM
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import PaperLib.LinearAlgebra.Projectivization.CrossRatio
import Mathlib.GroupTheory.IndexNormal

/-!
# Projective stabilizers, Eisenstein embeddings, and $A_4$/$S_4$ recognition

This module provides shared infrastructure for analyzing automorphism groups of finite point sets
on the projective line $\mathbb{P}^1_K$ (`OnePoint K`):

* Helpers for Mathlib's canonical setwise stabilizer `MulAction.stabilizer PGL(2, K) S` (under
  `open scoped Pointwise`): `mem_pglStabilizer_iff`, `mem_pglStabilizer_of_finite`,
  `pglStabilizerToPerm`, and its injectivity when `S` has at least three distinct points.
* `pglOfMat`, `RingHom.mapPGL`, and `ptOfVec`: matrix and ring-homomorphism lifting into
  `PGL(2, K)` and `OnePoint K`, reducing matrix identities and Möbius actions over
  `EisensteinInt` or `GaussianInt` to decidable ring arithmetic.
* `eisensteinToComplex`: injective ring embedding from the canonical Eisenstein integers
  $\mathbb{Z}[\omega]$ (`EisensteinInt`) into $\mathbb{C}$ for any $t \in \mathbb{C}$
  satisfying $t^2 + t + 1 = 0$.
* Group-theoretic recognition lemmas for `alternatingGroup (Fin 4)` and `Equiv.Perm (Fin 4)`.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped MatrixGroups Pointwise

section SetwiseStabilizer

variable {K : Type*} [Field K] [DecidableEq K]

/-- Membership in `MulAction.stabilizer PGL(2, K) S` means preserving `S` bijectively under
`PGL(2, K)`. -/
theorem mem_pglStabilizer_iff {S : Set (OnePoint K)} {γ : PGL(2, K)} :
    γ ∈ MulAction.stabilizer PGL(2, K) S ↔ ∀ z : OnePoint K, γ • z ∈ S ↔ z ∈ S := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h z
    calc γ • z ∈ S ↔ γ • z ∈ γ • S := by rw [h]
      _ ↔ z ∈ S := Set.smul_mem_smul_set_iff
  · intro h
    ext w
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← h (γ⁻¹ • w), smul_inv_smul]

private lemma mem_pglStabilizer_iff_image {S : Set (OnePoint K)} {γ : PGL(2, K)} :
    γ ∈ MulAction.stabilizer PGL(2, K) S ↔ (fun z ↦ γ • z) '' S = S := by
  rw [MulAction.mem_stabilizer_iff, Set.image_smul]

/-- When `S` is finite, forward invariance `∀ z ∈ S, γ • z ∈ S` suffices for
`MulAction.stabilizer PGL(2, K) S`. -/
theorem mem_pglStabilizer_of_finite {S : Set (OnePoint K)} (hS : S.Finite) {γ : PGL(2, K)}
    (hγ : ∀ z ∈ S, γ • z ∈ S) : γ ∈ MulAction.stabilizer PGL(2, K) S := by
  have : Finite S := hS
  let f : S → S := fun z ↦ ⟨γ • z.1, hγ z.1 z.2⟩
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (MulAction.injective γ (congrArg Subtype.val hab))
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hf
  rw [mem_pglStabilizer_iff]
  intro z
  refine ⟨fun hz ↦ ?_, hγ z⟩
  obtain ⟨⟨w, hw⟩, hfw⟩ := hsurj ⟨γ • z, hz⟩
  rwa [← MulAction.injective γ (congrArg Subtype.val hfw)]

/-- For a finite subset `S`, `γ ∈ MulAction.stabilizer PGL(2, K) S` holds iff `γ` maps `S` into
`S`. -/
theorem mem_pglStabilizer_iff_of_finite {S : Set (OnePoint K)} (hS : S.Finite) {γ : PGL(2, K)} :
    γ ∈ MulAction.stabilizer PGL(2, K) S ↔ ∀ z ∈ S, γ • z ∈ S :=
  ⟨fun h z hz ↦ (mem_pglStabilizer_iff.mp h z).mpr hz, mem_pglStabilizer_of_finite hS⟩

/-- The induced permutation representation of `MulAction.stabilizer PGL(2, K) S` on `S`. -/
def pglStabilizerToPerm (S : Set (OnePoint K)) :
    MulAction.stabilizer PGL(2, K) S →* Equiv.Perm S where
  toFun γ :=
    { toFun := fun z ↦ ⟨(γ : PGL(2, K)) • z.1, (mem_pglStabilizer_iff.mp γ.2 z.1).mpr z.2⟩
      invFun := fun z ↦ ⟨(γ⁻¹ : MulAction.stabilizer PGL(2, K) S).1 • z.1,
        (mem_pglStabilizer_iff.mp (inv_mem γ.2) z.1).mpr z.2⟩
      left_inv := fun z ↦ Subtype.ext (inv_smul_smul (γ : PGL(2, K)) z.1)
      right_inv := fun z ↦ Subtype.ext (smul_inv_smul (γ : PGL(2, K)) z.1) }
  map_one' := by ext z; simp
  map_mul' γ₁ γ₂ := by ext z; simp [mul_smul]

/-- Value of the permutation induced by `pglStabilizerToPerm S` on `S`. -/
@[simp]
theorem pglStabilizerToPerm_apply_coe (S : Set (OnePoint K))
    (γ : MulAction.stabilizer PGL(2, K) S) (z : S) :
    ((pglStabilizerToPerm S γ z : S) : OnePoint K) = (γ : PGL(2, K)) • (z : OnePoint K) := by
  rfl

/-- If `S` contains at least three pairwise distinct points, then `pglStabilizerToPerm S` is
injective. -/
theorem pglStabilizerToPerm_injective {S : Set (OnePoint K)}
    (h3 : ∃ z₁ z₂ z₃ : OnePoint K,
      z₁ ∈ S ∧ z₂ ∈ S ∧ z₃ ∈ S ∧ z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃) :
    Function.Injective (pglStabilizerToPerm S) := by
  obtain ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃, h₁₂, h₁₃, h₂₃⟩ := h3
  intro γ₁ γ₂ hγ
  have eq₁ : (γ₁ : PGL(2, K)) • z₁ = (γ₂ : PGL(2, K)) • z₁ :=
    congrArg Subtype.val (Equiv.Perm.congr_fun hγ ⟨z₁, hz₁⟩)
  have eq₂ : (γ₁ : PGL(2, K)) • z₂ = (γ₂ : PGL(2, K)) • z₂ :=
    congrArg Subtype.val (Equiv.Perm.congr_fun hγ ⟨z₂, hz₂⟩)
  have eq₃ : (γ₁ : PGL(2, K)) • z₃ = (γ₂ : PGL(2, K)) • z₃ :=
    congrArg Subtype.val (Equiv.Perm.congr_fun hγ ⟨z₃, hz₃⟩)
  have hu := OnePoint.existsUnique_pgl_smul_three h₁₂ h₁₃ h₂₃
    ((MulAction.injective (γ₁ : PGL(2, K))).ne h₁₂)
    ((MulAction.injective (γ₁ : PGL(2, K))).ne h₁₃)
    ((MulAction.injective (γ₁ : PGL(2, K))).ne h₂₃)
  exact Subtype.ext (hu.unique ⟨rfl, rfl, rfl⟩ ⟨eq₁.symm, eq₂.symm, eq₃.symm⟩)

/-- Setwise stabilizer `MulAction.stabilizer PGL(2, K) S` of `S : Set (OnePoint K)`. -/
abbrev stabSetPGL (S : Set (OnePoint K)) : Subgroup PGL(2, K) :=
  MulAction.stabilizer PGL(2, K) S

/-- Membership in `stabSetPGL S`. -/
theorem mem_stabSetPGL_iff {S : Set (OnePoint K)} {γ : PGL(2, K)} :
    γ ∈ stabSetPGL S ↔ ∀ z : OnePoint K, γ • z ∈ S ↔ z ∈ S :=
  mem_pglStabilizer_iff

/-- For finite `S`, forward invariance implies membership in `stabSetPGL S`. -/
theorem mem_stabSetPGL_of_finite {S : Set (OnePoint K)} (hS : S.Finite) {γ : PGL(2, K)}
    (hγ : ∀ z ∈ S, γ • z ∈ S) : γ ∈ stabSetPGL S :=
  mem_pglStabilizer_of_finite hS hγ

/-- Permutation representation of `stabSetPGL S` on `S`. -/
abbrev stabSetPGL.toPerm (S : Set (OnePoint K)) :
    stabSetPGL S →* Equiv.Perm S :=
  pglStabilizerToPerm S

/-- Action of `stabSetPGL.toPerm S`. -/
theorem stabSetPGL.toPerm_apply_coe (S : Set (OnePoint K))
    (γ : stabSetPGL S) (z : S) :
    ((stabSetPGL.toPerm S γ z : S) : OnePoint K) = (γ : PGL(2, K)) • (z : OnePoint K) :=
  pglStabilizerToPerm_apply_coe S γ z

/-- Injectivity of `stabSetPGL.toPerm S` when `S` has at least three distinct points. -/
theorem stabSetPGL.toPerm_injective {S : Set (OnePoint K)}
    (h3 : ∃ z₁ z₂ z₃ : OnePoint K,
      z₁ ∈ S ∧ z₂ ∈ S ∧ z₃ ∈ S ∧ z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃) :
    Function.Injective (stabSetPGL.toPerm S) :=
  pglStabilizerToPerm_injective h3

end SetwiseStabilizer

section MatrixLifting

/-- Lift a `2 × 2` nonsingular matrix over a field `K` to `PGL(2, K)`. -/
def pglOfMat {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    PGL(2, K) :=
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM)

/-- Unapplied definitional equality for `pglOfMat`. -/
theorem pglOfMat_def {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    pglOfMat M hM = Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM) := by
  rfl

/-- Action of `pglOfMat M hM` on `OnePoint.infty`. -/
@[simp]
theorem pglOfMat_smul_infty {K : Type*} [Field K] [DecidableEq K]
    (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    pglOfMat M hM • (OnePoint.infty : OnePoint K) =
      if M 1 0 = 0 then OnePoint.infty else ((M 0 0 / M 1 0 : K) : OnePoint K) := by
  rw [pglOfMat_def, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]
  rfl

/-- Action of `pglOfMat M hM` on an affine point `(z : OnePoint K)`. -/
@[simp]
theorem pglOfMat_smul_coe {K : Type*} [Field K] [DecidableEq K]
    (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) (z : K) :
    pglOfMat M hM • (z : OnePoint K) =
      if M 1 0 * z + M 1 1 = 0 then OnePoint.infty
      else (((M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1) : K) : OnePoint K) := by
  rw [pglOfMat_def, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  rfl

/-- The identity matrix maps to `1` in `PGL(2, K)`. -/
@[simp]
theorem pglOfMat_one {K : Type*} [Field K] :
    pglOfMat (1 : Matrix (Fin 2) (Fin 2) K) (by simp) = 1 := by
  rw [pglOfMat_def]
  have h1 : Matrix.GeneralLinearGroup.mkOfDetNeZero (1 : Matrix (Fin 2) (Fin 2) K) (by simp) = 1 :=
    Units.ext rfl
  rw [h1, map_one]

/-- Multiplication in `PGL(2, K)` corresponds to matrix multiplication. -/
@[simp]
theorem pglOfMat_mul {K : Type*} [Field K] (M N : Matrix (Fin 2) (Fin 2) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    pglOfMat M hM * pglOfMat N hN =
      pglOfMat (M * N) (by rw [Matrix.det_mul]; exact mul_ne_zero hM hN) := by
  rw [pglOfMat_def, pglOfMat_def, pglOfMat_def, ← map_mul]
  congr 1
  exact Units.ext rfl

/-- Powers in `PGL(2, K)` correspond to matrix powers. -/
@[simp]
theorem pglOfMat_pow {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0)
    (n : ℕ) :
    pglOfMat M hM ^ n = pglOfMat (M ^ n) (by rw [Matrix.det_pow]; exact pow_ne_zero n hM) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pglOfMat_mul]; congr 1

/-- `pglOfMat M hM = 1` iff `M` is a scalar matrix. -/
theorem pglOfMat_eq_one_iff {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hM : M.det ≠ 0) :
    pglOfMat M hM = 1 ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  rw [pglOfMat_def, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    have hm : (Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) K) = M :=
      congrArg Units.val hu
    have h01 := congrFun (congrFun hm 0) 1
    have h10 := congrFun (congrFun hm 1) 0
    have h00 := congrFun (congrFun hm 0) 0
    have h11 := congrFun (congrFun hm 1) 1
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h01 h10 h00 h11
    exact ⟨h01.symm, h10.symm, h00.symm.trans h11⟩
  · rintro ⟨h01, h10, hdiag⟩
    have h00 : M 0 0 ≠ 0 := by
      intro h0
      rw [Matrix.det_fin_two, h0, h01, zero_mul, zero_mul, sub_zero] at hM
      exact hM rfl
    refine ⟨Units.mk0 (M 0 0) h00, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag]

/-- Two matrices define the same element of `PGL(2, K)` iff one is a scalar multiple of the
other. -/
theorem pglOfMat_eq_iff {K : Type*} [Field K] (M N : Matrix (Fin 2) (Fin 2) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    pglOfMat M hM = pglOfMat N hN ↔ ∃ c : K, c ≠ 0 ∧ c • M = N := by
  rw [pglOfMat_def, pglOfMat_def, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u.1, u.ne_zero, ?_⟩
    have hm : ((Matrix.GeneralLinearGroup.mkOfDetNeZero M hM *
        Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) = N := congrArg Units.val hu
    ext i j
    simpa [mul_comm] using congrFun (congrFun hm i) j
  · rintro ⟨c, hc, hMN⟩
    refine ⟨Units.mk0 c hc, Units.ext ?_⟩
    ext i j
    simpa [mul_comm] using congrFun (congrFun hMN i) j

/-- An injective ring homomorphism `φ : R →+* K` into a field preserves matrix non-singularity. -/
theorem matrix_lift_det_ne_zero {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (hφ : Function.Injective φ) {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (hM : M.det ≠ 0) : (M.map φ).det ≠ 0 := by
  change (φ.mapMatrix M).det ≠ 0
  rw [← RingHom.map_det]
  exact fun h ↦ hM (hφ (h.trans (map_zero φ).symm))

/-- Lifting a nonsingular matrix over `GaussianInt` to `ℂ` yields a nonzero determinant. -/
theorem gaussianInt_matrix_lift_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n GaussianInt) (hM : M.det ≠ 0) :
    (M.map GaussianInt.toComplex).det ≠ 0 :=
  matrix_lift_det_ne_zero GaussianInt.toComplex GaussianInt.toComplex_injective M hM

/-- Lift a `2 × 2` matrix over a ring `R` along `φ : R →+* K` to `PGL(2, K)`. -/
def RingHom.mapPGL {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)
    (M : Matrix (Fin 2) (Fin 2) R) (hM : φ M.det ≠ 0) : PGL(2, K) :=
  pglOfMat (M.map φ) (by change (φ.mapMatrix M).det ≠ 0; rwa [← RingHom.map_det])

/-- Unapplied definitional equality for `RingHom.mapPGL`. -/
theorem RingHom.mapPGL_def {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)
    (M : Matrix (Fin 2) (Fin 2) R) (hM : φ M.det ≠ 0) :
    RingHom.mapPGL φ M hM =
      pglOfMat (M.map φ) (by change (φ.mapMatrix M).det ≠ 0; rwa [← RingHom.map_det]) := by
  rfl

/-- Multiplication of `RingHom.mapPGL` lifts corresponds to matrix multiplication over `R`. -/
@[simp]
theorem RingHom.mapPGL_mul {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)
    (M N : Matrix (Fin 2) (Fin 2) R) (hM : φ M.det ≠ 0) (hN : φ N.det ≠ 0) :
    RingHom.mapPGL φ M hM * RingHom.mapPGL φ N hN =
      RingHom.mapPGL φ (M * N) (by rw [Matrix.det_mul, map_mul]; exact mul_ne_zero hM hN) := by
  rw [RingHom.mapPGL_def, RingHom.mapPGL_def, RingHom.mapPGL_def, pglOfMat_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

/-- Powers of `RingHom.mapPGL` lifts correspond to matrix powers over `R`. -/
@[simp]
theorem RingHom.mapPGL_pow {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)
    (M : Matrix (Fin 2) (Fin 2) R) (hM : φ M.det ≠ 0) (n : ℕ) :
    RingHom.mapPGL φ M hM ^ n =
      RingHom.mapPGL φ (M ^ n) (by rw [Matrix.det_pow, map_pow]; exact pow_ne_zero n hM) := by
  induction n with
  | zero =>
    rw [pow_zero, RingHom.mapPGL_def]
    refine pglOfMat_one.symm.trans ?_
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, RingHom.mapPGL_mul]
    congr 1

/-- For injective `φ : R →+* K`, `RingHom.mapPGL φ M hM = 1` iff `M` is scalar over `R`. -/
theorem RingHom.mapPGL_eq_one_iff {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)
    (hφ : Function.Injective φ) (M : Matrix (Fin 2) (Fin 2) R) (hM : φ M.det ≠ 0) :
    RingHom.mapPGL φ M hM = 1 ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  rw [RingHom.mapPGL_def, pglOfMat_eq_one_iff]
  simp only [Matrix.map_apply]
  refine ⟨fun ⟨h01, h10, hdiag⟩ ↦ ⟨hφ (h01.trans (map_zero φ).symm),
    hφ (h10.trans (map_zero φ).symm), hφ hdiag⟩,
    fun ⟨h01, h10, hdiag⟩ ↦ ⟨by rw [h01, map_zero], by rw [h10, map_zero], by rw [hdiag]⟩⟩

/-- Projective point `(u : v)` on `OnePoint K` from a homogeneous pair over `R`. -/
def ptOfVec {R K : Type*} [CommRing R] [Field K] [DecidableEq K]
    (φ : R →+* K) (u v : R) : OnePoint K :=
  if φ v = 0 then OnePoint.infty else ((φ u / φ v : K) : OnePoint K)

/-- Unapplied definitional equality for `ptOfVec`. -/
theorem ptOfVec_def {R K : Type*} [CommRing R] [Field K] [DecidableEq K]
    (φ : R →+* K) (u v : R) :
    ptOfVec φ u v = if φ v = 0 then OnePoint.infty else ((φ u / φ v : K) : OnePoint K) := by
  rfl

/-- `ptOfVec φ u 0` is `OnePoint.infty`. -/
@[simp]
theorem ptOfVec_zero {R K : Type*} [CommRing R] [Field K] [DecidableEq K]
    (φ : R →+* K) (u : R) : ptOfVec φ u 0 = OnePoint.infty := by
  simp [ptOfVec_def]

/-- When `φ v ≠ 0`, `ptOfVec φ u v` is the affine point `φ u / φ v`. -/
theorem ptOfVec_of_ne_zero {R K : Type*} [CommRing R] [Field K] [DecidableEq K]
    (φ : R →+* K) {u v : R} (hv : φ v ≠ 0) :
    ptOfVec φ u v = ((φ u / φ v : K) : OnePoint K) := by
  simp [ptOfVec_def, hv]

/-- Action of `RingHom.mapPGL φ M hM` on `ptOfVec φ u v` corresponds to matrix-vector
multiplication over `R`. -/
theorem RingHom.mapPGL_smul_ptOfVec {R K : Type*} [CommRing R] [Field K] [DecidableEq K]
    (φ : R →+* K) (M : Matrix (Fin 2) (Fin 2) R) (hM : φ M.det ≠ 0) (u v : R)
    (huv : φ u ≠ 0 ∨ φ v ≠ 0) :
    RingHom.mapPGL φ M hM • ptOfVec φ u v =
      ptOfVec φ (M 0 0 * u + M 0 1 * v) (M 1 0 * u + M 1 1 * v) := by
  rw [RingHom.mapPGL_def, ptOfVec_def, ptOfVec_def]
  by_cases hv : φ v = 0
  · have hu : φ u ≠ 0 := huv.resolve_right (not_not.mpr hv)
    simp only [hv, ↓reduceIte, pglOfMat_smul_infty, Matrix.map_apply, map_add, map_mul,
      mul_zero, add_zero, mul_eq_zero, hu, or_false]
    by_cases h10 : φ (M 1 0) = 0
    · simp [h10]
    · simp [h10, mul_div_mul_right _ _ hu]
  · simp only [hv, ↓reduceIte, pglOfMat_smul_coe, Matrix.map_apply, map_add, map_mul]
    have hd : φ (M 1 0) * (φ u / φ v) + φ (M 1 1) =
        (φ (M 1 0) * φ u + φ (M 1 1) * φ v) / φ v := by
      field_simp [hv]
    by_cases hden : φ (M 1 0) * φ u + φ (M 1 1) * φ v = 0
    · have h0 : φ (M 1 0) * (φ u / φ v) + φ (M 1 1) = 0 := by rw [hd, hden, zero_div]
      simp [hden, h0]
    · have hne : φ (M 1 0) * (φ u / φ v) + φ (M 1 1) ≠ 0 := by
        rw [hd]; exact div_ne_zero hden hv
      simp only [hne, hden, ↓reduceIte, OnePoint.coe_eq_coe]
      field_simp [hv, hden, hne]

/-- Equality criterion for `ptOfVec` under an injective `φ : R →+* K`. -/
theorem ptOfVec_eq_iff {R K : Type*} [CommRing R] [Field K] [DecidableEq K]
    (φ : R →+* K) (hφ : Function.Injective φ) {u v u' v' : R}
    (huv : u ≠ 0 ∨ v ≠ 0) (huv' : u' ≠ 0 ∨ v' ≠ 0) :
    ptOfVec φ u v = ptOfVec φ u' v' ↔ u * v' = u' * v := by
  have hzero : ∀ x : R, φ x = 0 ↔ x = 0 := fun x ↦
    ⟨fun hx ↦ hφ (hx.trans (map_zero φ).symm), fun hx ↦ hx ▸ map_zero φ⟩
  rw [ptOfVec_def, ptOfVec_def]
  by_cases hv : v = 0 <;> by_cases hv' : v' = 0
  · simp [hv, hv']
  · have hu : u ≠ 0 := huv.resolve_right (not_not.mpr hv)
    have hφv' : φ v' ≠ 0 := fun h ↦ hv' ((hzero v').mp h)
    simp only [hv, map_zero, hφv', ↓reduceIte, mul_zero]
    refine ⟨fun h ↦ False.elim (OnePoint.infty_ne_coe _ h), fun h ↦ ?_⟩
    have hmul : φ u * φ v' = 0 := by rw [← map_mul, h, map_zero]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd ((hzero u).mp h1) hu
    · exact absurd h2 hφv'
  · have hu' : u' ≠ 0 := huv'.resolve_right (not_not.mpr hv')
    have hφv : φ v ≠ 0 := fun h ↦ hv ((hzero v).mp h)
    simp only [hφv, hv', map_zero, ↓reduceIte, mul_zero]
    refine ⟨fun h ↦ False.elim (OnePoint.coe_ne_infty _ h), fun h ↦ ?_⟩
    have hmul : φ u' * φ v = 0 := by rw [← map_mul, ← h, map_zero]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd ((hzero u').mp h1) hu'
    · exact absurd h2 hφv
  · have hφv : φ v ≠ 0 := fun h ↦ hv ((hzero v).mp h)
    have hφv' : φ v' ≠ 0 := fun h ↦ hv' ((hzero v').mp h)
    simp only [hφv, hφv', ↓reduceIte, OnePoint.coe_eq_coe, div_eq_div_iff hφv hφv',
      ← map_mul]
    exact ⟨fun h ↦ hφ h, fun h ↦ congrArg φ h⟩

end MatrixLifting

section Eisenstein

/-- Ring homomorphism sending `EisensteinInt` to `ℂ` via any `t : ℂ` with `t ^ 2 + t + 1 = 0`. -/
noncomputable def eisensteinToComplex (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    EisensteinInt →+* ℂ :=
  (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1)
    ⟨t, by
      calc t * t = t ^ 2 := (sq t).symm
        _ = -(t + 1) := eq_neg_of_add_eq_zero_left (by linear_combination ht)
        _ = (-1 : ℤ) • (1 : ℂ) + (-1 : ℤ) • t := by simp [neg_smul, add_comm]⟩).toRingHom

/-- Unapplied definitional equality for `eisensteinToComplex`. -/
theorem eisensteinToComplex_def (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    eisensteinToComplex t ht =
      (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1)
        ⟨t, by
          calc t * t = t ^ 2 := (sq t).symm
            _ = -(t + 1) := eq_neg_of_add_eq_zero_left (by linear_combination ht)
            _ = (-1 : ℤ) • (1 : ℂ) + (-1 : ℤ) • t := by simp [neg_smul, add_comm]⟩).toRingHom := by
  rfl

/-- Evaluation of `eisensteinToComplex` on an element `x`. -/
theorem eisensteinToComplex_apply (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (x : EisensteinInt) :
    eisensteinToComplex t ht x = (x.re : ℂ) + (x.im : ℂ) * t := by
  simp [eisensteinToComplex_def, zsmul_eq_mul]

/-- `eisensteinToComplex t ht` maps `QuadraticAlgebra.omega` to `t`. -/
theorem eisensteinToComplex_omega (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    eisensteinToComplex t ht (QuadraticAlgebra.omega : EisensteinInt) = t := by
  rw [eisensteinToComplex_apply]
  simp

/-- `eisensteinToComplex t ht` is injective for any `t : ℂ` with `t ^ 2 + t + 1 = 0`. -/
theorem eisensteinToComplex_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (eisensteinToComplex t ht) := by
  have him : t.im ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re ht
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
      h0, mul_zero, sub_zero] at hre
    nlinarith [sq_nonneg (t.re + 1 / 2)]
  intro x y hxy
  simp only [eisensteinToComplex_apply] at hxy
  have him_eq := congrArg Complex.im hxy
  simp only [Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im,
    Complex.intCast_re, zero_mul, add_zero] at him_eq
  have hb : x.im = y.im := Int.cast_injective (mul_right_cancel₀ him him_eq)
  have ha : x.re = y.re := Int.cast_injective (by rw [hb] at hxy; exact add_right_cancel hxy)
  exact QuadraticAlgebra.ext ha hb

/-- Any nonzero `x : EisensteinInt` maps to a nonzero complex number under
`eisensteinToComplex t ht`. -/
theorem eisensteinToComplex_ne_zero (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {x : EisensteinInt} (hx : x ≠ 0) : eisensteinToComplex t ht x ≠ 0 :=
  fun h ↦ hx (eisensteinToComplex_injective t ht (h.trans (map_zero _).symm))

end Eisenstein

section GroupRecognition

/-- Any subgroup of `alternatingGroup (Fin 4)` containing an element of order `2` and an element
of order `3` equals `⊤`. -/
theorem subgroup_alternatingGroup_fin_four_eq_top_of_orders
    {H : Subgroup (alternatingGroup (Fin 4))} {x y : alternatingGroup (Fin 4)}
    (hx : x ∈ H) (hx1 : x ≠ 1) (hx2 : x ^ 2 = 1)
    (hy : y ∈ H) (hy1 : y ≠ 1) (hy3 : y ^ 3 = 1) : H = ⊤ := by
  have hox : orderOf (⟨x, hx⟩ : H) = 2 := by
    have hne : (⟨x, hx⟩ : H) ≠ 1 := fun h ↦ hx1 (congrArg Subtype.val h)
    exact ((Nat.Prime.dvd_iff_eq Nat.prime_two (mt orderOf_eq_one_iff.mp hne)).mp
      (orderOf_dvd_iff_pow_eq_one.mpr (show (⟨x, hx⟩ : H) ^ 2 = 1 from Subtype.ext hx2))).symm
  have hoy : orderOf (⟨y, hy⟩ : H) = 3 := by
    have hne : (⟨y, hy⟩ : H) ≠ 1 := fun h ↦ hy1 (congrArg Subtype.val h)
    exact ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 3) (mt orderOf_eq_one_iff.mp hne)).mp
      (orderOf_dvd_iff_pow_eq_one.mpr (show (⟨y, hy⟩ : H) ^ 3 = 1 from Subtype.ext hy3))).symm
  have h6dvd : 6 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 2) (n := 3) (by decide)
    (by rw [← hox]; exact orderOf_dvd_natCard _) (by rw [← hoy]; exact orderOf_dvd_natCard _)
  have ha4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  have hdvd12 : Nat.card H ∣ 12 := by
    rw [← ha4]
    exact Subgroup.card_subgroup_dvd_card H
  have hcard : Nat.card H = 6 ∨ Nat.card H = 12 := by
    rcases h6dvd with ⟨k, hk⟩
    have hpos : 0 < k := by have := Nat.card_pos (α := H); omega
    have hk2 : k ≤ 2 := Nat.le_of_dvd (by norm_num)
      ((Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 6)).mp (hk ▸ hdvd12))
    interval_cases k <;> omega
  rcases hcard with h6 | h12
  · have hidx : H.index = 2 := by
      have hm := Subgroup.index_mul_card H; rw [h6, ha4] at hm; omega
    have hnorm : H.Normal := Subgroup.normal_of_index_eq_two hidx
    have hsq : ∀ g : alternatingGroup (Fin 4), g ^ 2 ∈ H := fun g ↦ by
      rw [← QuotientGroup.eq_one_iff]
      have hq : Nat.card (alternatingGroup (Fin 4) ⧸ H) = 2 := by
        simpa [Subgroup.index_eq_card] using hidx
      have hp := pow_card_eq_one' (x := (g : alternatingGroup (Fin 4) ⧸ H))
      rw [hq] at hp
      exact hp
    rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro c hc
    have hc3 : c ^ 3 = 1 := Subtype.ext <| by
      change (c : Equiv.Perm (Fin 4)) ^ 3 = 1
      rw [← Equiv.Perm.IsThreeCycle.orderOf hc]
      exact pow_orderOf_eq_one _
    have hc_eq : c = (c ^ 2) ^ 2 := by
      calc c = 1 * c := (one_mul c).symm
        _ = c ^ 3 * c := by rw [hc3]
        _ = (c ^ 2) ^ 2 := by group
    rw [hc_eq]
    exact Subgroup.pow_mem H (hsq c) 2
  · exact Subgroup.eq_top_of_card_eq H (h12.trans ha4.symm)

/-- Any strict overgroup of `alternatingGroup (Fin 4)` in `Equiv.Perm (Fin 4)` equals `⊤`. -/
theorem subgroup_perm_fin_four_eq_top_of_alternating_lt {H : Subgroup (Equiv.Perm (Fin 4))}
    (hH : alternatingGroup (Fin 4) < H) : H = ⊤ := by
  have hdvd : H.index ∣ (alternatingGroup (Fin 4)).index := Subgroup.index_dvd_of_le hH.le
  rw [alternatingGroup.index_eq_two] at hdvd
  have hpos : 0 < H.index := Subgroup.index_pos
  have hle : H.index ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases hi : H.index
  · exact Subgroup.index_eq_one.mp hi
  · exact absurd (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hi) hH.ne'

/-- Any proper subgroup of `Equiv.Perm (Fin 4)` containing `alternatingGroup (Fin 4)` equals
`alternatingGroup (Fin 4)`. -/
theorem subgroup_perm_fin_four_eq_alternating_of_le_ne_top {H : Subgroup (Equiv.Perm (Fin 4))}
    (hle : alternatingGroup (Fin 4) ≤ H) (hne : H ≠ ⊤) : H = alternatingGroup (Fin 4) := by
  by_contra hne_alt
  exact hne (subgroup_perm_fin_four_eq_top_of_alternating_lt (lt_of_le_of_ne hle (Ne.symm hne_alt)))

/-- Any subgroup of `Equiv.Perm (Fin 4)` of cardinality at least `24` equals `⊤`. -/
theorem subgroup_perm_fin_four_eq_top_of_order_24 {H : Subgroup (Equiv.Perm (Fin 4))}
    (hH : 24 ≤ Nat.card H) : H = ⊤ := by
  have hcard : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hle : Nat.card H ≤ Nat.card (Equiv.Perm (Fin 4)) := by
    rw [← Subgroup.card_top (G := Equiv.Perm (Fin 4))]
    exact Subgroup.card_le_of_le le_top
  exact Subgroup.eq_top_of_card_eq H (le_antisymm hle (hcard ▸ hH))

/-- Any subgroup of `Equiv.Perm (Fin 4)` containing an element of order `3` and an element of
order `4` equals `⊤`. -/
theorem subgroup_perm_fin_four_eq_top_of_orders {H : Subgroup (Equiv.Perm (Fin 4))}
    {x y : Equiv.Perm (Fin 4)} (hx : x ∈ H) (hx1 : x ≠ 1) (hx3 : x ^ 3 = 1)
    (hy : y ∈ H) (hy2 : y ^ 2 ≠ 1) (hy4 : y ^ 4 = 1) : H = ⊤ := by
  have hox : orderOf (⟨x, hx⟩ : H) = 3 := by
    have hne : (⟨x, hx⟩ : H) ≠ 1 := fun h ↦ hx1 (congrArg Subtype.val h)
    exact ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 3) (mt orderOf_eq_one_iff.mp hne)).mp
      (orderOf_dvd_iff_pow_eq_one.mpr (show (⟨x, hx⟩ : H) ^ 3 = 1 from Subtype.ext hx3))).symm
  have hoy : orderOf (⟨y, hy⟩ : H) = 4 := by
    have hdvd : orderOf (⟨y, hy⟩ : H) ∣ 4 :=
      orderOf_dvd_iff_pow_eq_one.mpr (show (⟨y, hy⟩ : H) ^ 4 = 1 from Subtype.ext hy4)
    have hpos : 0 < orderOf (⟨y, hy⟩ : H) := orderOf_pos _
    have hle : orderOf (⟨y, hy⟩ : H) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases ho : orderOf (⟨y, hy⟩ : H)
    · have hy1 : y = 1 := congrArg Subtype.val (orderOf_eq_one_iff.mp ho)
      exact absurd (by rw [hy1, one_pow]) hy2
    · exact absurd (congrArg Subtype.val (ho ▸ pow_orderOf_eq_one (⟨y, hy⟩ : H))) hy2
    · norm_num [ho] at hdvd
    · rfl
  have h12dvd : 12 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3) (n := 4) (by decide)
    (by rw [← hox]; exact orderOf_dvd_natCard (⟨x, hx⟩ : H))
    (by
      conv_lhs => rw [← hoy]
      exact orderOf_dvd_natCard (⟨y, hy⟩ : H))
  have hs4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hdvd24 : Nat.card H ∣ 24 := by
    rw [← hs4]; exact Subgroup.card_subgroup_dvd_card H
  have hcard : Nat.card H = 12 ∨ Nat.card H = 24 := by
    rcases h12dvd with ⟨k, hk⟩
    have hpos : 0 < k := by have := Nat.card_pos (α := H); omega
    have hk2 : k ≤ 2 := Nat.le_of_dvd (by norm_num)
      ((Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 12)).mp (hk ▸ hdvd24))
    interval_cases k <;> omega
  rcases hcard with h12 | h24
  · have hidx : H.index = 2 := by
      have hm := Subgroup.index_mul_card H; rw [h12, hs4] at hm; omega
    have halt : H = alternatingGroup (Fin 4) := Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx
    rw [halt] at hy
    have hct := alternatingGroup.mem_kleinFour_of_order_two_pow (by simp) hy
      (orderOf_dvd_iff_pow_eq_one.mpr hy4 : orderOf y ∣ 2 ^ 2)
    have hy_kf : (⟨y, hy⟩ : alternatingGroup (Fin 4)) ∈ alternatingGroup.kleinFour (Fin 4) := by
      have hset := alternatingGroup.coe_kleinFour_of_card_eq_four (α := Fin 4) (by simp)
      rw [Set.ext_iff] at hset
      refine (hset ⟨y, hy⟩).mpr ?_
      rcases hct with h | h
      · exact Or.inl (Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp h))
      · exact Or.inr h
    have hexp : Monoid.exponent (alternatingGroup.kleinFour (Fin 4)) = 2 :=
      alternatingGroup.exponent_kleinFour_of_card_eq_four (by simp)
    have hpow := Monoid.pow_exponent_eq_one (⟨⟨y, hy⟩, hy_kf⟩ : alternatingGroup.kleinFour (Fin 4))
    rw [hexp] at hpow
    have hsq : y ^ 2 = 1 :=
      congrArg (fun z : alternatingGroup.kleinFour (Fin 4) ↦ ((z : alternatingGroup (Fin 4)) :
        Equiv.Perm (Fin 4))) hpow
    exact absurd hsq hy2
  · exact subgroup_perm_fin_four_eq_top_of_order_24 (le_of_eq h24.symm)

/-- An injective homomorphism from `H` to `Equiv.Perm (Fin 4)` with `24 ≤ Nat.card H` yields an
isomorphism `H ≃* Equiv.Perm (Fin 4)`. -/
noncomputable def mulEquivPermFinFourOfCard {G : Type*} [Group G] (H : Subgroup G)
    (f : H →* Equiv.Perm (Fin 4)) (hf : Function.Injective f)
    (hcard : 24 ≤ Nat.card H) : H ≃* Equiv.Perm (Fin 4) :=
  have hrange : f.range = ⊤ := by
    apply subgroup_perm_fin_four_eq_top_of_order_24
    have hcongr : Nat.card f.range = Nat.card H :=
      (Nat.card_congr (Equiv.ofInjective f hf)).symm
    omega
  MulEquiv.ofBijective f ⟨hf, MonoidHom.range_eq_top.mp hrange⟩

/-- If `f : H →* Equiv.Perm (Fin 4)` is injective and `H` contains elements `a, b` generating a
subgroup of cardinality at least `24`, then `H ≃* Equiv.Perm (Fin 4)`. -/
theorem equiv_perm_fin_four_of_two_generators {G : Type*} [Group G] (H : Subgroup G)
    (f : H →* Equiv.Perm (Fin 4)) (hf : Function.Injective f)
    {a b : H} (hab : 24 ≤ Nat.card (Subgroup.closure ({a, b} : Set H))) :
    Nonempty (H ≃* Equiv.Perm (Fin 4)) := by
  have : Finite H := Finite.of_injective f hf
  have hle : Nat.card (Subgroup.closure ({a, b} : Set H)) ≤ Nat.card H := by
    rw [← Subgroup.card_top (G := H)]
    exact Subgroup.card_le_of_le le_top
  exact ⟨mulEquivPermFinFourOfCard H f hf (hab.trans hle)⟩

/-- If `K ≤ H` has `K ≃* Equiv.Perm (Fin 4)` and `H` is finite of cardinality `≤ 24`, then
`H ≃* Equiv.Perm (Fin 4)`. -/
theorem equiv_perm_fin_four_of_le_card {G : Type*} [Group G] {K H : Subgroup G}
    (hKH : K ≤ H) [Finite H] (hH : Nat.card H ≤ 24)
    (e : K ≃* Equiv.Perm (Fin 4)) : Nonempty (H ≃* Equiv.Perm (Fin 4)) := by
  have hk24 : Nat.card K = 24 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]; decide
  have hle : Nat.card K ≤ Nat.card H := Subgroup.card_le_of_le hKH
  have heq : Nat.card K = Nat.card H := le_antisymm hle (hH.trans hk24.symm.le)
  have hbij : Function.Bijective (Subgroup.inclusion hKH) :=
    (Nat.bijective_iff_injective_and_card (Subgroup.inclusion hKH)).mpr
      ⟨Subgroup.inclusion_injective hKH, heq⟩
  exact ⟨(MulEquiv.ofBijective (Subgroup.inclusion hKH) hbij).symm.trans e⟩

end GroupRecognition

end Papers.arxiv_2511_05454
