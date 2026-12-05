module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Pierre Marchand, Axel
   Modave, Timothée Raynaud, "Preconditioning of GMRES for Helmholtz problems with quasimodes",
   arXiv:2511.04512 (v1), https://arxiv.org/abs/2511.04512v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Deflation

/-!
# Domain Decomposition Preconditioning with Deflation

Formalization of Section 3 of *"Preconditioning of GMRES for Helmholtz problems with quasimodes"*
(`arXiv:2511.04512v1`) under standard Lean axioms, stated directly on canonical matrix deflation
and ORAS operators from `PaperLib.NumericalAnalysis.LinearAlgebra.Deflation`:

1. **ORAS partition of unity & preconditioner**: `IsPartitionOfUnity`, `orasPrecondInv`,
   partition reconstruction, and non-overlapping local-solve invertibility and inverse identity.
2. **Deflation matrices (`def:def`)**: `deflationGram`, `deflationLift`, `leftDeflationProj`,
   `rightDeflationProj`, and Gram nonsingularity (`isUnit_deflationGram_of_ker_inf_range_eq_bot`).
3. **Projectors & subspace annihilation**: `deflationProj_idempotent_and_intertwine`, explicit
   complementary vector splittings, and direct-sum complements `IsCompl`.
4. **Adapted deflation preconditioner & deflated linear system (`eq:deflatedLinearSystem`)**:
   `adaptedDeflationPrecond`, `DeflatedLinearSystem`, exact solvability equivalence, and
   spectral/residual action on complementary vectors orthogonal to `Z`.
5. **Nonsingularity (`eq:singularSystem`) & eigenvector deflation**:
   `eq_singularSystem_nonsingular_iff` (García Ramos–Kehl–Nabben) and
   `eigenvector_deflation_gram_nonsingular` (`(A * P_adef) * Z = Z`).
6. **Witnesses**: non-Hermitian complex ORAS + eigenvector deflation witness and `Fin 2`
   sharpness counterexample for singular `P_adef` with invertible `E`.
-/

public section

namespace Papers.arxiv_2511_04512

open scoped Matrix

/-! ### 1. Partition of Unity and One-Level ORAS Preconditioner -/

section ORAS
variable {S I : Type*} [Fintype S] {L : S → Type*} [∀ s, Fintype (L s)]

/-- Domain decomposition partition of unity `I = ∑ s, R_sᵀ D_s R_s` with diagonal `D_s`. -/
@[expose] def IsPartitionOfUnity [DecidableEq I] (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) : Prop :=
  Matrix.IsPartitionOfUnity R D
/-- Equivalence between `IsPartitionOfUnity` and `Matrix.IsPartitionOfUnity`. -/
theorem isPartitionOfUnity_def [DecidableEq I] (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) :
    IsPartitionOfUnity R D ↔ Matrix.IsPartitionOfUnity R D := Iff.rfl
/-- Characterization of `IsPartitionOfUnity`. -/
@[simp, grind =] theorem isPartitionOfUnity_iff [DecidableEq I] (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) :
    IsPartitionOfUnity R D ↔ (∀ s, (D s).IsDiag) ∧ ∑ s, (R s)ᵀ * D s * R s = 1 := Iff.rfl
/-- Each weight matrix `D s` in a partition of unity is symmetric. -/
theorem IsPartitionOfUnity.isSymm_weight [DecidableEq I] {R : ∀ s, Matrix (L s) I ℝ}
    {D : ∀ s, Matrix (L s) (L s) ℝ} (hRD : IsPartitionOfUnity R D) (s : S) : (D s).IsSymm :=
  Matrix.IsPartitionOfUnity.isSymm_weight hRD s
/-- Lifting a real partition of unity into `ℂ` preserves `∑ s, R_sᵀ D_s R_s = 1`. -/
theorem IsPartitionOfUnity.sum_map_ofReal [DecidableEq I] {R : ∀ s, Matrix (L s) I ℝ}
    {D : ∀ s, Matrix (L s) (L s) ℝ} (hRD : IsPartitionOfUnity R D) :
    ∑ s, ((R s).map Complex.ofReal)ᵀ * (D s).map Complex.ofReal *
      (R s).map Complex.ofReal = 1 :=
  Matrix.IsPartitionOfUnity.sum_map_ofReal hRD
/-- A partition of unity reconstructs every global real vector `x : I → ℝ`. -/
theorem IsPartitionOfUnity.sum_mulVec_eq_self [DecidableEq I] [Fintype I]
    {R : ∀ s, Matrix (L s) I ℝ} {D : ∀ s, Matrix (L s) (L s) ℝ}
    (hRD : IsPartitionOfUnity R D) (x : I → ℝ) :
    ∑ s, (R s)ᵀ *ᵥ (D s *ᵥ (R s *ᵥ x)) = x :=
  Matrix.IsPartitionOfUnity.sum_mulVec_eq_self hRD x

/-- For non-overlapping restrictions (`R_s R_sᵀ = 1` and `R_s R_tᵀ = 0` for `s ≠ t`), every
partition-of-unity weight matrix collapses to `D s = 1`. -/
theorem IsPartitionOfUnity.eq_one_of_orthogonal [DecidableEq I] [Fintype I]
    [∀ s, DecidableEq (L s)] {R : ∀ s, Matrix (L s) I ℝ} {D : ∀ s, Matrix (L s) (L s) ℝ}
    (hRD : IsPartitionOfUnity R D) (hortho : ∀ s, R s * (R s)ᵀ = 1)
    (hdisj : ∀ s t, s ≠ t → R s * (R t)ᵀ = 0) (s : S) : D s = 1 := by
  classical
  have hmul : R s * (∑ t, (R t)ᵀ * D t * R t) * (R s)ᵀ = R s * (1 : Matrix I I ℝ) * (R s)ᵀ := by
    rw [hRD.2]
  rw [Matrix.mul_one, hortho s, Matrix.mul_sum, Matrix.sum_mul] at hmul
  have hsingle : ∀ t : S, R s * ((R t)ᵀ * D t * R t) * (R s)ᵀ = if t = s then D s else 0 := by
    intro t
    split_ifs with hts
    · subst hts
      simp only [← Matrix.mul_assoc, hortho t, Matrix.one_mul]
      rw [Matrix.mul_assoc, hortho t, Matrix.mul_one]
    · calc R s * ((R t)ᵀ * D t * R t) * (R s)ᵀ
          = R s * (R t)ᵀ * D t * (R t * (R s)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hdisj t s hts, Matrix.mul_zero]
  have hsum : ∑ t, R s * ((R t)ᵀ * D t * R t) * (R s)ᵀ = D s := by simp [hsingle]
  rw [hsum] at hmul; exact hmul

/-- The one-level ORAS preconditioner inverse `M_oras⁻¹ = ∑ s, R_sᵀ D_s B_s⁻¹ R_s`. -/
@[expose] noncomputable def orasPrecondInv [∀ s, DecidableEq (L s)] (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) (B : ∀ s, Matrix (L s) (L s) ℂ) : Matrix I I ℂ :=
  Matrix.complexOrasInv R D B
/-- Definitional expansion of `orasPrecondInv` as the subdomain sum. -/
theorem orasPrecondInv_def [∀ s, DecidableEq (L s)] (R : ∀ s, Matrix (L s) I ℝ)
    (D : ∀ s, Matrix (L s) (L s) ℝ) (B : ∀ s, Matrix (L s) (L s) ℂ) :
    orasPrecondInv R D B =
      ∑ s, ((R s).map Complex.ofReal)ᵀ * (D s).map Complex.ofReal * (B s)⁻¹ *
        (R s).map Complex.ofReal := rfl
/-- Reduction of `orasPrecondInv` to canonical `Matrix.complexOrasInv`. -/
@[simp, grind =] theorem orasPrecondInv_apply [∀ s, DecidableEq (L s)]
    (R : ∀ s, Matrix (L s) I ℝ) (D : ∀ s, Matrix (L s) (L s) ℝ)
    (B : ∀ s, Matrix (L s) (L s) ℂ) :
    orasPrecondInv R D B = Matrix.complexOrasInv R D B := rfl
/-- When `(R, D)` is a partition of unity and each local solve is `1`, `M_oras⁻¹ = 1`. -/
theorem orasPrecondInv_one_of_isPartitionOfUnity [DecidableEq I] [∀ s, DecidableEq (L s)]
    {R : ∀ s, Matrix (L s) I ℝ} {D : ∀ s, Matrix (L s) (L s) ℝ}
    (hRD : IsPartitionOfUnity R D) : orasPrecondInv R D (fun _ ↦ 1) = 1 :=
  Matrix.complexOrasInv_one_of_isPartitionOfUnity hRD

private lemma map_ofReal_mul {m n p : Type*} [Fintype n] (X : Matrix m n ℝ) (Y : Matrix n p ℝ) :
    X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
private lemma map_ofReal_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℝ).map Complex.ofReal = (1 : Matrix m m ℂ) := by
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
private lemma map_ofReal_transpose {m n : Type*} (X : Matrix m n ℝ) :
    (X.map Complex.ofReal)ᵀ = Xᵀ.map Complex.ofReal := rfl

/-- For non-overlapping subdomains (`R_s R_tᵀ = 0` for `s ≠ t`, `R_s R_sᵀ = 1`) with `D_s = 1`
and invertible local matrices `B_s`, `M_oras⁻¹` is a left inverse of `∑ s, R_sᵀ B_s R_s`. -/
theorem orasPrecondInv_mul_sum_eq_one [DecidableEq I] [Fintype I] [∀ s, DecidableEq (L s)]
    {R : ∀ s, Matrix (L s) I ℝ} {B : ∀ s, Matrix (L s) (L s) ℂ}
    (hPOU : IsPartitionOfUnity R (fun _ ↦ 1)) (hortho : ∀ s, R s * (R s)ᵀ = 1)
    (hdisj : ∀ s t, s ≠ t → R s * (R t)ᵀ = 0) (hB : ∀ s, IsUnit (B s)) :
    orasPrecondInv R (fun _ ↦ 1) B *
        (∑ s, ((R s).map Complex.ofReal)ᵀ * B s * (R s).map Complex.ofReal) = 1 := by
  classical
  let Rc : ∀ s, Matrix (L s) I ℂ := fun s ↦ (R s).map Complex.ofReal
  rw [orasPrecondInv_apply, Matrix.complexOrasInv_eq_sum_transpose_mul_inv, Finset.sum_mul]
  have hterm : ∀ s : S,
      ((Rc s)ᵀ * (B s)⁻¹ * Rc s) * (∑ t, (Rc t)ᵀ * B t * Rc t) = (Rc s)ᵀ * Rc s := by
    intro s
    rw [Finset.mul_sum]
    have hinner : ∀ t : S,
        ((Rc s)ᵀ * (B s)⁻¹ * Rc s) * ((Rc t)ᵀ * B t * Rc t) =
          if t = s then (Rc s)ᵀ * Rc s else 0 := by
      intro t
      have hRt : Rc s * (Rc t)ᵀ = (R s * (R t)ᵀ).map Complex.ofReal := by
        simp only [Rc, map_ofReal_transpose, map_ofReal_mul]
      split_ifs with hts
      · subst hts
        have h1 : Rc t * (Rc t)ᵀ = 1 := by rw [hRt, hortho t, map_ofReal_one]
        have hBinv : (B t)⁻¹ * B t = 1 :=
          Matrix.nonsing_inv_mul _ ((B t).isUnit_iff_isUnit_det.mp (hB t))
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Rc t), h1, Matrix.one_mul, ← Matrix.mul_assoc (B t)⁻¹, hBinv,
          Matrix.one_mul]
      · have h0 : Rc s * (Rc t)ᵀ = 0 := by
          rw [hRt, hdisj s t (Ne.symm hts)]; ext i j; simp
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Rc s), h0, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
    simp [hinner]
  simp only [hterm, Rc]
  simpa only [map_ofReal_one, Matrix.mul_one] using hPOU.sum_map_ofReal
/-- For non-overlapping subdomains (`R_s R_tᵀ = 0` for `s ≠ t`, `R_s R_sᵀ = 1`) with `D_s = 1`
and invertible local matrices `B_s`, `M_oras⁻¹` is nonsingular. -/
theorem isUnit_orasPrecondInv_of_orthogonal [DecidableEq I] [Fintype I]
    [∀ s, DecidableEq (L s)] {R : ∀ s, Matrix (L s) I ℝ} {B : ∀ s, Matrix (L s) (L s) ℂ}
    (hPOU : IsPartitionOfUnity R (fun _ ↦ 1)) (hortho : ∀ s, R s * (R s)ᵀ = 1)
    (hdisj : ∀ s t, s ≠ t → R s * (R t)ᵀ = 0) (hB : ∀ s, IsUnit (B s)) :
    IsUnit (orasPrecondInv R (fun _ ↦ 1) B) :=
  isUnit_iff_exists_inv.mpr ⟨_, orasPrecondInv_mul_sum_eq_one hPOU hortho hdisj hB⟩
end ORAS

/-! ### 2. Deflation Matrices (`def:def`) and Gram Nonsingularity -/

section DeflationDefs
variable {I J R : Type*} [Fintype I]

/-- The **deflation Gram matrix** `E = Zᴴ A Z`. -/
@[expose] def deflationGram [Semiring R] [StarRing R] (A : Matrix I I R) (Z : Matrix I J R) :
    Matrix J J R := Matrix.deflationGram A Z
/-- Definitional expansion of `deflationGram`. -/
theorem deflationGram_def [Semiring R] [StarRing R] (A : Matrix I I R) (Z : Matrix I J R) :
    deflationGram A Z = Zᴴ * A * Z := rfl
/-- Reduction of `deflationGram` to `Matrix.deflationGram`. -/
@[simp, grind =] theorem deflationGram_apply [Semiring R] [StarRing R]
    (A : Matrix I I R) (Z : Matrix I J R) : deflationGram A Z = Matrix.deflationGram A Z := rfl

section LiftAndProjectors
variable [Fintype J] [DecidableEq J] [CommRing R] [StarRing R]
/-- The **deflation lift** `Q = Z E⁻¹ Zᴴ`. -/
@[expose] noncomputable def deflationLift (A : Matrix I I R) (Z : Matrix I J R) :
    Matrix I I R := Matrix.deflationLift A Z
/-- Definitional expansion of `deflationLift`. -/
theorem deflationLift_def (A : Matrix I I R) (Z : Matrix I J R) :
    deflationLift A Z = Z * (deflationGram A Z)⁻¹ * Zᴴ := rfl
/-- Reduction of `deflationLift` to `Matrix.deflationLift`. -/
@[simp, grind =] theorem deflationLift_apply (A : Matrix I I R) (Z : Matrix I J R) :
    deflationLift A Z = Matrix.deflationLift A Z := rfl

variable [DecidableEq I]
/-- The **left deflation projector** `P_def = I - A Q`. -/
@[expose] noncomputable def leftDeflationProj (A : Matrix I I R) (Z : Matrix I J R) :
    Matrix I I R := Matrix.leftDeflationProj A Z
/-- Definitional expansion of `leftDeflationProj`. -/
theorem leftDeflationProj_def (A : Matrix I I R) (Z : Matrix I J R) :
    leftDeflationProj A Z = 1 - A * deflationLift A Z := rfl
/-- Reduction of `leftDeflationProj` to `Matrix.leftDeflationProj`. -/
@[simp, grind =] theorem leftDeflationProj_apply (A : Matrix I I R) (Z : Matrix I J R) :
    leftDeflationProj A Z = Matrix.leftDeflationProj A Z := rfl
/-- The **right deflation projector** `Q_def = I - Q A`. -/
@[expose] noncomputable def rightDeflationProj (A : Matrix I I R) (Z : Matrix I J R) :
    Matrix I I R := Matrix.rightDeflationProj A Z
/-- Definitional expansion of `rightDeflationProj`. -/
theorem rightDeflationProj_def (A : Matrix I I R) (Z : Matrix I J R) :
    rightDeflationProj A Z = 1 - deflationLift A Z * A := rfl
/-- Reduction of `rightDeflationProj` to `Matrix.rightDeflationProj`. -/
@[simp, grind =] theorem rightDeflationProj_apply (A : Matrix I I R) (Z : Matrix I J R) :
    rightDeflationProj A Z = Matrix.rightDeflationProj A Z := rfl
/-- The **adapted deflation preconditioner** `P_adef = M_inv P_def + Q`. -/
@[expose] noncomputable def adaptedDeflationPrecond (M_inv A : Matrix I I R) (Z : Matrix I J R) :
    Matrix I I R := Matrix.adaptedDeflationPrecond M_inv A Z
/-- Definitional expansion of `adaptedDeflationPrecond`. -/
theorem adaptedDeflationPrecond_def (M_inv A : Matrix I I R) (Z : Matrix I J R) :
    adaptedDeflationPrecond M_inv A Z = M_inv * leftDeflationProj A Z + deflationLift A Z := rfl
/-- Reduction of `adaptedDeflationPrecond` to `Matrix.adaptedDeflationPrecond`. -/
@[simp, grind =] theorem adaptedDeflationPrecond_apply (M_inv A : Matrix I I R)
    (Z : Matrix I J R) :
    adaptedDeflationPrecond M_inv A Z = Matrix.adaptedDeflationPrecond M_inv A Z := rfl
end LiftAndProjectors
end DeflationDefs

section GramNonsingularity
variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field K] [StarRing K]
/-- Invertibility of `E = Zᴴ A Z` iff `ker Zᴴ ⊓ range (A Z) = ⊥` (invertible `A`, full `Z`). -/
theorem isUnit_deflationGram_iff_ker_inf_range_eq_bot {A : Matrix I I K} {Z : Matrix I J K}
    (hA : IsUnit A) (hZ : Function.Injective Z.mulVec) :
    IsUnit (deflationGram A Z) ↔
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ :=
  Matrix.isUnit_deflationGram_iff_ker_inf_range_eq_bot hA hZ
/-- Forward direction (`def:def`): under `IsUnit A`, full column rank `Z`, and
`ker Zᴴ ⊓ range (A Z) = ⊥`, `E = Zᴴ A Z` is invertible. -/
theorem isUnit_deflationGram_of_ker_inf_range_eq_bot {A : Matrix I I K} {Z : Matrix I J K}
    (hA : IsUnit A) (hZ : Function.Injective Z.mulVec)
    (hbot : LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥) :
    IsUnit (deflationGram A Z) :=
  (isUnit_deflationGram_iff_ker_inf_range_eq_bot hA hZ).mpr hbot
end GramNonsingularity

/-! ### 3. Projector Calculus, Complementary Splittings, and Annihilation -/

section Projectors
variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq J] [CommRing R] [StarRing R]

/-- The lift term `(A Q) *ᵥ x` lies in `range (A Z)`. -/
theorem mul_deflationLift_mulVec_mem_range (A : Matrix I I R) (Z : Matrix I J R) (x : I → R) :
    (A * deflationLift A Z) *ᵥ x ∈ LinearMap.range (A * Z).mulVecLin := by
  refine ⟨(deflationGram A Z)⁻¹ *ᵥ (Zᴴ *ᵥ x), ?_⟩
  simp only [Matrix.mulVecLin_apply, deflationLift_def, deflationGram_def,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
/-- The lift term `(Q A) *ᵥ x` lies in `range Z`. -/
theorem deflationLift_mul_mulVec_mem_range (A : Matrix I I R) (Z : Matrix I J R) (x : I → R) :
    (deflationLift A Z * A) *ᵥ x ∈ LinearMap.range Z.mulVecLin := by
  refine ⟨(deflationGram A Z)⁻¹ *ᵥ (Zᴴ *ᵥ (A *ᵥ x)), ?_⟩
  simp only [Matrix.mulVecLin_apply, deflationLift_def, deflationGram_def,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

section SquareProjectors
variable [DecidableEq I]
/-- Pointwise left complementary decomposition `x = P_def x + (A Q) x`. -/
theorem mulVec_eq_leftDeflationProj_add (A : Matrix I I R) (Z : Matrix I J R) (x : I → R) :
    x = leftDeflationProj A Z *ᵥ x + (A * deflationLift A Z) *ᵥ x := by
  rw [leftDeflationProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
/-- Pointwise right complementary decomposition `x = Q_def x + (Q A) x`. -/
theorem mulVec_eq_rightDeflationProj_add (A : Matrix I I R) (Z : Matrix I J R) (x : I → R) :
    x = rightDeflationProj A Z *ᵥ x + (deflationLift A Z * A) *ᵥ x := by
  rw [rightDeflationProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
/-- When `E` is invertible, `P_def` projects onto `range P_def = ker Zᴴ` as a direct-sum
complement of `range (A Z) = ker P_def`. -/
theorem isCompl_range_leftDeflationProj {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) :
    IsCompl (LinearMap.range (leftDeflationProj A Z).mulVecLin)
      (LinearMap.range (A * Z).mulVecLin) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro w ⟨⟨y, hy⟩, ⟨u, hu⟩⟩
    have hPw : leftDeflationProj A Z *ᵥ w = 0 := by
      rw [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, leftDeflationProj_apply,
        Matrix.leftDeflationProj_mul_mul_right hE, Matrix.zero_mulVec]
    have hP2 : leftDeflationProj A Z *ᵥ w = w := by
      rw [← hy, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, leftDeflationProj_apply,
        Matrix.leftDeflationProj_mul_self hE]
    exact hP2.symm.trans hPw
  · rw [codisjoint_iff, eq_top_iff]; intro x _; rw [mulVec_eq_leftDeflationProj_add A Z x]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ x))
      (Submodule.mem_sup_right (mul_deflationLift_mulVec_mem_range A Z x))
/-- When `E` is invertible, `Q_def` projects onto `range Q_def = ker (Zᴴ A)` as a direct-sum
complement of `range Z = ker Q_def`. -/
theorem isCompl_range_rightDeflationProj {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) :
    IsCompl (LinearMap.range (rightDeflationProj A Z).mulVecLin)
      (LinearMap.range Z.mulVecLin) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro w ⟨⟨y, hy⟩, ⟨u, hu⟩⟩
    have hQw : rightDeflationProj A Z *ᵥ w = 0 := by
      rw [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, rightDeflationProj_apply,
        Matrix.rightDeflationProj_mul_right hE, Matrix.zero_mulVec]
    have hQ2 : rightDeflationProj A Z *ᵥ w = w := by
      rw [← hy, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, rightDeflationProj_apply,
        Matrix.rightDeflationProj_mul_self hE]
    exact hQ2.symm.trans hQw
  · rw [codisjoint_iff, eq_top_iff]; intro x _; rw [mulVec_eq_rightDeflationProj_add A Z x]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ x))
      (Submodule.mem_sup_right (deflationLift_mul_mulVec_mem_range A Z x))
/-- Master projector, range/kernel, and annihilation theorem for `P_def` and `Q_def` when
`E = Zᴴ A Z` is invertible. -/
theorem deflationProj_idempotent_and_intertwine {A : Matrix I I R} {Z : Matrix I J R}
    (hE : IsUnit (deflationGram A Z)) :
    leftDeflationProj A Z * leftDeflationProj A Z = leftDeflationProj A Z ∧
      rightDeflationProj A Z * rightDeflationProj A Z = rightDeflationProj A Z ∧
      leftDeflationProj A Z * A = A * rightDeflationProj A Z ∧
      LinearMap.range (leftDeflationProj A Z).mulVecLin = LinearMap.ker Zᴴ.mulVecLin ∧
      LinearMap.ker (leftDeflationProj A Z).mulVecLin = LinearMap.range (A * Z).mulVecLin ∧
      LinearMap.range (rightDeflationProj A Z).mulVecLin = LinearMap.ker (Zᴴ * A).mulVecLin ∧
      LinearMap.ker (rightDeflationProj A Z).mulVecLin = LinearMap.range Z.mulVecLin ∧
      leftDeflationProj A Z * (A * Z) = 0 ∧
      rightDeflationProj A Z * Z = 0 ∧
      (leftDeflationProj A Z * A) * Z = 0 ∧
      (A * rightDeflationProj A Z) * Z = 0 := by
  have hPZ := Matrix.leftDeflationProj_mul_mul_right hE
  have hQZ := Matrix.rightDeflationProj_mul_right hE
  refine ⟨Matrix.leftDeflationProj_mul_self hE, Matrix.rightDeflationProj_mul_self hE,
    Matrix.leftDeflationProj_mul_eq_mul_rightDeflationProj A Z,
    Matrix.range_mulVecLin_leftDeflationProj hE, Matrix.ker_mulVecLin_leftDeflationProj hE,
    Matrix.range_mulVecLin_rightDeflationProj hE, Matrix.ker_mulVecLin_rightDeflationProj hE,
    hPZ, hQZ, ?_, ?_⟩
  · rw [Matrix.mul_assoc, leftDeflationProj_apply, hPZ]
  · rw [Matrix.mul_assoc, rightDeflationProj_apply, hQZ, Matrix.mul_zero]
end SquareProjectors
end Projectors

/-! ### 4. Adapted Deflation Preconditioner and Deflated Linear System -/

section DeflatedSystem
variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

section CommRingSystem
variable [CommRing K] [StarRing K]

/-- Right-preconditioned deflated system (`eq:deflatedLinearSystem`):
`A P_adef u = b` and `x = P_adef u`. -/
@[expose] def DeflatedLinearSystem (M_inv A : Matrix I I K) (Z : Matrix I J K)
    (b u x : I → K) : Prop :=
  (A * adaptedDeflationPrecond M_inv A Z) *ᵥ u = b ∧
    x = adaptedDeflationPrecond M_inv A Z *ᵥ u
/-- Definitional expansion of `DeflatedLinearSystem`. -/
theorem deflatedLinearSystem_def (M_inv A : Matrix I I K) (Z : Matrix I J K)
    (b u x : I → K) :
    DeflatedLinearSystem M_inv A Z b u x ↔
      (A * adaptedDeflationPrecond M_inv A Z) *ᵥ u = b ∧
        x = adaptedDeflationPrecond M_inv A Z *ᵥ u := Iff.rfl
/-- Characterization of `DeflatedLinearSystem` via `Matrix.adaptedDeflationPrecond`. -/
@[simp, grind =] theorem deflatedLinearSystem_iff (M_inv A : Matrix I I K) (Z : Matrix I J K)
    (b u x : I → K) :
    DeflatedLinearSystem M_inv A Z b u x ↔
      (A * Matrix.adaptedDeflationPrecond M_inv A Z) *ᵥ u = b ∧
        x = Matrix.adaptedDeflationPrecond M_inv A Z *ᵥ u := by
  rw [deflatedLinearSystem_def, adaptedDeflationPrecond_apply]
/-- Any solution `(u, x)` of the deflated linear system solves `A x = b`. -/
theorem DeflatedLinearSystem.solves {M_inv A : Matrix I I K} {Z : Matrix I J K}
    {b u x : I → K} (h : DeflatedLinearSystem M_inv A Z b u x) : A *ᵥ x = b := by
  rcases h with ⟨hu, rfl⟩; rwa [← Matrix.mulVec_mulVec] at hu
/-- When `P_adef` is invertible, `x` solves `A x = b` iff `(P_adef⁻¹ x, x)` solves the deflated
system. -/
theorem deflatedLinearSystem_inv_mulVec_iff {M_inv A : Matrix I I K} {Z : Matrix I J K}
    (hP : IsUnit (adaptedDeflationPrecond M_inv A Z)) (b x : I → K) :
    DeflatedLinearSystem M_inv A Z b ((adaptedDeflationPrecond M_inv A Z)⁻¹ *ᵥ x) x ↔
      A *ᵥ x = b := by
  have hdet := (adaptedDeflationPrecond M_inv A Z).isUnit_iff_isUnit_det.mp hP
  have hmul : adaptedDeflationPrecond M_inv A Z * (adaptedDeflationPrecond M_inv A Z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  rw [deflatedLinearSystem_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    hmul, Matrix.mul_one, Matrix.one_mulVec]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
/-- Left residual deflation identity `P_def *ᵥ (A *ᵥ x) = A *ᵥ (Q_def *ᵥ x)`. -/
theorem leftDeflationProj_mulVec_mulVec (A : Matrix I I K) (Z : Matrix I J K) (x : I → K) :
    leftDeflationProj A Z *ᵥ (A *ᵥ x) = A *ᵥ (rightDeflationProj A Z *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, leftDeflationProj_apply,
    rightDeflationProj_apply, Matrix.leftDeflationProj_mul_eq_mul_rightDeflationProj]
/-- On any `v ∈ ker Zᴴ`, `Q *ᵥ v = 0`, `P_def *ᵥ v = v`, `P_adef *ᵥ v = M_inv *ᵥ v`, and
`(A * P_adef) *ᵥ v = (A * M_inv) *ᵥ v`. -/
theorem adaptedDeflationPrecond_mulVec_of_ker_conjTranspose (M_inv A : Matrix I I K)
    {Z : Matrix I J K} {v : I → K} (hv : Zᴴ *ᵥ v = 0) :
    deflationLift A Z *ᵥ v = 0 ∧ leftDeflationProj A Z *ᵥ v = v ∧
      adaptedDeflationPrecond M_inv A Z *ᵥ v = M_inv *ᵥ v ∧
      (A * adaptedDeflationPrecond M_inv A Z) *ᵥ v = (A * M_inv) *ᵥ v := by
  have hQ : deflationLift A Z *ᵥ v = 0 := by
    rw [deflationLift_def, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hPdef : leftDeflationProj A Z *ᵥ v = v := by
    rw [leftDeflationProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hQ, Matrix.mulVec_zero, sub_zero]
  have hPadef : adaptedDeflationPrecond M_inv A Z *ᵥ v = M_inv *ᵥ v := by
    rw [adaptedDeflationPrecond_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hPdef, hQ,
      add_zero]
  refine ⟨hQ, hPdef, hPadef, ?_⟩
  rw [← Matrix.mulVec_mulVec, hPadef, Matrix.mulVec_mulVec]
/-- On `w` with `Zᴴ *ᵥ (A *ᵥ w) = 0`, `Q` annihilates `A *ᵥ w`, `P_def` fixes `A *ᵥ w`, and
`(A * P_adef) *ᵥ (A *ᵥ w) = (A * M_inv) *ᵥ (A *ᵥ w)`. -/
theorem mul_adaptedDeflationPrecond_mulVec_mulVec_of_ker (M_inv A : Matrix I I K)
    {Z : Matrix I J K} {w : I → K} (hw : Zᴴ *ᵥ (A *ᵥ w) = 0) :
    deflationLift A Z *ᵥ (A *ᵥ w) = 0 ∧ leftDeflationProj A Z *ᵥ (A *ᵥ w) = A *ᵥ w ∧
      (A * adaptedDeflationPrecond M_inv A Z) *ᵥ (A *ᵥ w) = (A * M_inv) *ᵥ (A *ᵥ w) :=
  let h := adaptedDeflationPrecond_mulVec_of_ker_conjTranspose M_inv A hw
  ⟨h.1, h.2.1, h.2.2.2⟩
/-- Preservation of complementary eigenvectors: if `Zᴴ *ᵥ (A *ᵥ w) = 0` and
`(M_inv * A) *ᵥ w = μ • w`, then `(A * P_adef) *ᵥ (A *ᵥ w) = μ • (A *ᵥ w)`. -/
theorem mul_adaptedDeflationPrecond_eigenvector_of_ker (M_inv A : Matrix I I K)
    {Z : Matrix I J K} {w : I → K} {μ : K} (hw : Zᴴ *ᵥ (A *ᵥ w) = 0)
    (heig : (M_inv * A) *ᵥ w = μ • w) :
    (A * adaptedDeflationPrecond M_inv A Z) *ᵥ (A *ᵥ w) = μ • (A *ᵥ w) := by
  rw [(mul_adaptedDeflationPrecond_mulVec_mulVec_of_ker M_inv A hw).2.2, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
end CommRingSystem

section FieldSystem
variable [Field K] [StarRing K]
/-- Exact solvability equivalence `(∃ u, (A * P_adef) *ᵥ u = b) ↔ (∃ x, A *ᵥ x = b)` when
`P_adef` is invertible. -/
theorem exists_mul_adaptedDeflationPrecond_mulVec_eq_iff {M_inv A : Matrix I I K}
    {Z : Matrix I J K} (hP : IsUnit (adaptedDeflationPrecond M_inv A Z)) (b : I → K) :
    (∃ u : I → K, (A * adaptedDeflationPrecond M_inv A Z) *ᵥ u = b) ↔
      (∃ x : I → K, A *ᵥ x = b) :=
  Matrix.exists_mul_adaptedDeflationPrecond_mulVec_eq_iff hP b
end FieldSystem
end DeflatedSystem

/-! ### 5. Nonsingularity (`eq:singularSystem`) and Eigenvector Deflation -/

section SingularSystemAndEigenvectors
variable {S I J 𝕜 : Type*} [Fintype S] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {L : S → Type*} [∀ s, Fintype (L s)] [∀ s, DecidableEq (L s)]

/-- **García Ramos–Kehl–Nabben nonsingularity (`eq:singularSystem`)**: given invertible `A` and
`M_oras⁻¹ = orasPrecondInv R D B` with full-column-rank `Z`, both `E = Zᴴ A Z` and `A P_adef`
are invertible iff `ker Zᴴ ⊓ range (A Z) = ⊥` and `ker Zᴴ ⊓ range (M_oras Z) = ⊥`, where
`M_oras = (M_oras⁻¹)⁻¹`. -/
theorem eq_singularSystem_nonsingular_iff {R : ∀ s, Matrix (L s) I ℝ}
    {D : ∀ s, Matrix (L s) (L s) ℝ} {B : ∀ s, Matrix (L s) (L s) ℂ}
    {A : Matrix I I ℂ} {Z : Matrix I J ℂ} (hA : IsUnit A)
    (hMinv : IsUnit (orasPrecondInv R D B)) (hZ : Function.Injective Z.mulVec) :
    IsUnit (deflationGram A Z) ∧
        IsUnit (A * adaptedDeflationPrecond (orasPrecondInv R D B) A Z) ↔
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ ∧
        LinearMap.ker Zᴴ.mulVecLin ⊓
          LinearMap.range ((orasPrecondInv R D B)⁻¹ * Z).mulVecLin = ⊥ :=
  Matrix.isUnit_mul_adaptedDeflationPrecond_complexOrasInv_iff hA hMinv hZ
/-- Nonsingularity of `P_adef` with ORAS preconditioner given invertible `M_oras⁻¹` and `E`. -/
theorem isUnit_adaptedDeflationPrecond_oras_iff {R : ∀ s, Matrix (L s) I ℝ}
    {D : ∀ s, Matrix (L s) (L s) ℝ} {B : ∀ s, Matrix (L s) (L s) ℂ}
    {A : Matrix I I ℂ} {Z : Matrix I J ℂ} (hMinv : IsUnit (orasPrecondInv R D B))
    (hZ : Function.Injective Z.mulVec) (hE : IsUnit (deflationGram A Z)) :
    IsUnit (adaptedDeflationPrecond (orasPrecondInv R D B) A Z) ↔
      LinearMap.ker Zᴴ.mulVecLin ⊓
        LinearMap.range ((orasPrecondInv R D B)⁻¹ * Z).mulVecLin = ⊥ :=
  Matrix.isUnit_adaptedDeflationPrecond_complexOrasInv_iff hMinv hZ hE
/-- Eigenvalue-`1` shift `(A * P_adef) * Z = Z` for deflated eigenvectors `A * Z = Z * diag`. -/
theorem mul_adaptedDeflationPrecond_mul_of_mul_eq_mul_diagonal [RCLike 𝕜] (M_inv : Matrix I I 𝕜)
    {A : Matrix I I 𝕜} {Z : Matrix I J 𝕜} {lam : J → 𝕜}
    (hA : IsUnit A) (hZ : Function.Injective Z.mulVec)
    (heig : A * Z = Z * Matrix.diagonal lam) :
    (A * adaptedDeflationPrecond M_inv A Z) * Z = Z :=
  Matrix.mul_adaptedDeflationPrecond_mul_of_mul_eq_mul_diagonal M_inv hA hZ heig
/-- **Eigenvector deflation**: if `A` is invertible, `Z` has full column rank, and
`A * Z = Z * diagonal lam`, then `ker Zᴴ ⊓ range (A Z) = ⊥`, `E = Zᴴ A Z` is invertible,
`(P_def A) Z = 0`, `(A Q_def) Z = 0`, and `(A P_adef) Z = Z` (eigenvalue-`1` shift). -/
theorem eigenvector_deflation_gram_nonsingular [RCLike 𝕜] (M_inv : Matrix I I 𝕜)
    {A : Matrix I I 𝕜} {Z : Matrix I J 𝕜} {lam : J → 𝕜}
    (hA : IsUnit A) (hZ : Function.Injective Z.mulVec)
    (heig : A * Z = Z * Matrix.diagonal lam) :
    LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ ∧
      IsUnit (deflationGram A Z) ∧
      (leftDeflationProj A Z * A) * Z = 0 ∧
      (A * rightDeflationProj A Z) * Z = 0 ∧
      (A * adaptedDeflationPrecond M_inv A Z) * Z = Z :=
  ⟨Matrix.ker_conjTranspose_inf_range_mul_eq_bot_of_mul_eq_mul_diagonal heig,
    Matrix.isUnit_deflationGram_of_mul_eq_mul_diagonal hA hZ heig,
    Matrix.leftDeflationProj_mul_mul_eq_zero_of_mul_eq_mul_diagonal hA hZ heig,
    Matrix.mul_rightDeflationProj_mul_eq_zero_of_mul_eq_mul_diagonal hA hZ heig,
    mul_adaptedDeflationPrecond_mul_of_mul_eq_mul_diagonal M_inv hA hZ heig⟩
/-- Combining eigenvector deflation with the second condition of `eq:singularSystem` makes both
`E` and `A * P_adef` invertible while shifting deflated eigenvectors to eigenvalue `1`. -/
theorem oras_eigenvector_deflation_nonsingular {R : ∀ s, Matrix (L s) I ℝ}
    {D : ∀ s, Matrix (L s) (L s) ℝ} {B : ∀ s, Matrix (L s) (L s) ℂ}
    {A : Matrix I I ℂ} {Z : Matrix I J ℂ} {lam : J → ℂ}
    (hA : IsUnit A) (hMinv : IsUnit (orasPrecondInv R D B))
    (hZ : Function.Injective Z.mulVec) (heig : A * Z = Z * Matrix.diagonal lam)
    (hMZ : LinearMap.ker Zᴴ.mulVecLin ⊓
      LinearMap.range ((orasPrecondInv R D B)⁻¹ * Z).mulVecLin = ⊥) :
    IsUnit (deflationGram A Z) ∧
      IsUnit (A * adaptedDeflationPrecond (orasPrecondInv R D B) A Z) ∧
      (A * adaptedDeflationPrecond (orasPrecondInv R D B) A Z) * Z = Z := by
  have hev := eigenvector_deflation_gram_nonsingular (orasPrecondInv R D B) hA hZ heig
  have hunit := (eq_singularSystem_nonsingular_iff hA hMinv hZ).mpr ⟨hev.1, hMZ⟩
  exact ⟨hunit.1, hunit.2, hev.2.2.2.2⟩
end SingularSystemAndEigenvectors

/-! ### 6. Concrete Non-Hermitian Complex Witnesses -/

section Witnesses
/-- Active non-Hermitian complex ORAS and eigenvector-deflation witness on `Fin 3` with `Fin 2`
overlapping subdomains. -/
theorem exists_nonHermitian_oras_adaptedDeflation_witness :
    ∃ (R : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ) (D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ)
      (Z : Matrix (Fin 3) (Fin 2) ℂ) (lam : Fin 2 → ℂ),
      IsPartitionOfUnity R D ∧ (∀ s, IsUnit (B s) ∧ ¬ (B s).IsHermitian) ∧
      IsUnit A ∧ ¬ A.IsHermitian ∧
      IsUnit (orasPrecondInv R D B) ∧ ¬ (orasPrecondInv R D B).IsHermitian ∧
      Function.Injective Z.mulVec ∧ A * Z = Z * Matrix.diagonal lam ∧
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ ∧
      LinearMap.ker Zᴴ.mulVecLin ⊓
        LinearMap.range ((orasPrecondInv R D B)⁻¹ * Z).mulVecLin = ⊥ ∧
      IsUnit (deflationGram A Z) ∧
      IsUnit (A * adaptedDeflationPrecond (orasPrecondInv R D B) A Z) ∧
      (A * adaptedDeflationPrecond (orasPrecondInv R D B) A Z) * Z = Z :=
  Matrix.exists_nonHermitian_oras_adaptedDeflation_witness
/-- Sharpness counterexample on `Fin 2`: invertible `E = Zᴴ A Z` alone does not guarantee
invertibility of `P_adef` or `A P_adef` when `ker Zᴴ ⊓ range (M Z) ≠ ⊥`. -/
theorem exists_adaptedDeflationPrecond_singular_of_isUnit_deflationGram_fin_two :
    ∃ (A M : Matrix (Fin 2) (Fin 2) ℂ) (Z : Matrix (Fin 2) (Fin 1) ℂ),
      IsUnit A ∧ ¬ A.IsHermitian ∧ IsUnit M ∧ ¬ M.IsHermitian ∧
      Function.Injective Z.mulVec ∧
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (A * Z).mulVecLin = ⊥ ∧
      IsUnit (deflationGram A Z) ∧
      LinearMap.ker Zᴴ.mulVecLin ⊓ LinearMap.range (M * Z).mulVecLin ≠ ⊥ ∧
      ¬ IsUnit (adaptedDeflationPrecond M⁻¹ A Z) ∧
      (adaptedDeflationPrecond M⁻¹ A Z).det = 0 ∧
      (A * adaptedDeflationPrecond M⁻¹ A Z).det = 0 :=
  Matrix.exists_adaptedDeflationPrecond_singular_of_isUnit_deflationGram_fin_two
end Witnesses

end Papers.arxiv_2511_04512
