module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.SpinChain
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Combinatorics.Young.HookLength.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RepresentationTheory.FDRep
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Section 5: Symmetric-Group QFT, Row Sampling, and Column Sampling

This module formalizes the quantum Fourier transform and state-preparation identities of Section 5
of Bravyi–Gosset–Havlicek–Schatzki (`arXiv:2501.12579`):

* Unitary irreducible Specht representations `unitarySpechtRep lam` of `Sₙ` of dimension
  `irrepDim lam = d_λ = n! / ∏ hookLength` (`main.tex:712`), constructed via Weyl's unitarian
  trick on the positive-definite Gram matrix `G = ∑_g R(g)ᴴ R(g)`.
* The symmetric-group Quantum Fourier Transform `symQFT n` (`Eq. eq4`, `main.tex:666`) and its
  inverse `symQFT_symm_ket` (`main.tex:674`), proved unitary via Schur orthogonality.
* Central conjugacy-class sum `∑_{h ∈ C_g} ρ_λ(h) = (|C_g| χ_λ(g) / d_λ) I` (`Eqs. central_element`,
  `normalization`, `main.tex:689-697`).
* Row-sampling state preparation `|C_g⟩ ↦ |θ_g⟩ ↦ |ω_g⟩` matching `|ψ_g⟩ / ‖ψ_g‖` (`Eqs. psi_8`,
  `eq:rowsamp`, `main.tex:682-728`) via an explicit disentangling unitary `disentangleUnitary`.
* Column-sampling state preparation `|θ_λ⟩ ↦ |ω_λ⟩ = QFT_n† |θ_λ⟩` (`Eq. eq:colsamp`,
  `main.tex:734-748`).
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators Matrix ComplexConjugate ComplexOrder InnerProductSpace

/-! ### Part 1: Unitary Specht irreducible representations and Schur orthogonality -/

/-- Dimension `d_λ = dim_ℂ S^λ` of the irreducible complex Specht representation labeled by
`lam ⊢ n`. -/
noncomputable def irrepDim {n : ℕ} (lam : n.Partition) : ℕ :=
  Module.finrank ℂ (TauCeti.spechtModuleℂ lam)

theorem irrepDim_eq_finrank_rat {n : ℕ} (lam : n.Partition) :
    irrepDim lam = Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) := by
  rw [irrepDim, TauCeti.finrank_spechtModuleℂ]

theorem irrepDim_eq_standardCount {n : ℕ} (lam : n.Partition) :
    irrepDim lam = TauCeti.standardCount (YoungDiagram.ofPartition lam) := by
  rw [irrepDim_eq_finrank_rat, TauCeti.finrank_spechtModule]

/-- **Hook-length formula** (`main.tex:712`): `d_λ = n! / ∏_{c ∈ λ} h(c)`. -/
theorem irrepDim_eq_factorial_div_prod_hookLength {n : ℕ} (lam : n.Partition) :
    irrepDim lam =
      n.factorial /
        ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
          (YoungDiagram.ofPartition lam).hookLength c := by
  rw [irrepDim_eq_finrank_rat]
  exact TauCeti.finrank_spechtModule_eq_factorial_div_prod_hookLength lam

theorem irrepDim_pos {n : ℕ} (lam : n.Partition) : 0 < irrepDim lam := by
  rw [irrepDim_eq_standardCount]
  exact TauCeti.standardCount_pos _

theorem sum_irrepDim_sq (n : ℕ) :
    ∑ lam : n.Partition, (irrepDim lam) ^ 2 = n.factorial := by
  simp_rw [irrepDim_eq_finrank_rat]
  exact TauCeti.sum_finrank_spechtModule_sq n

/-- Chosen basis of the complex Specht module `TauCeti.spechtModuleℂ lam`. -/
private noncomputable def rawSpechtBasis {n : ℕ} (lam : n.Partition) :
    Module.Basis (Fin (irrepDim lam)) ℂ (TauCeti.spechtModuleℂ lam) :=
  Module.finBasisOfFinrankEq ℂ (TauCeti.spechtModuleℂ lam) rfl

/-- Matrix of `g ∈ Sₙ` acting on `TauCeti.spechtModuleℂ lam` in `rawSpechtBasis lam`. -/
private noncomputable def rawSpechtMat {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ :=
  LinearMap.toMatrix (rawSpechtBasis lam) (rawSpechtBasis lam) ((TauCeti.spechtModuleℂ lam).ρ g)

private theorem rawSpechtMat_one {n : ℕ} (lam : n.Partition) :
    rawSpechtMat lam 1 = 1 := by
  simp [rawSpechtMat]

private theorem rawSpechtMat_mul {n : ℕ} (lam : n.Partition) (g h : Equiv.Perm (Fin n)) :
    rawSpechtMat lam (g * h) = rawSpechtMat lam g * rawSpechtMat lam h := by
  simp [rawSpechtMat, map_mul, LinearMap.toMatrix_mul]

/-- The group-averaged Gram matrix `G = ∑_{g ∈ Sₙ} R(g)ᴴ R(g)`. -/
private noncomputable def gramMat {n : ℕ} (lam : n.Partition) :
    Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ :=
  ∑ g : Equiv.Perm (Fin n), (rawSpechtMat lam g)ᴴ * rawSpechtMat lam g

private theorem gramMat_posDef {n : ℕ} (lam : n.Partition) : (gramMat lam).PosDef := by
  have hsplit :
      gramMat lam =
        (1 : Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ) +
          ∑ g ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            (rawSpechtMat lam g)ᴴ * rawSpechtMat lam g := by
    rw [gramMat, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n))),
      rawSpechtMat_one, Matrix.conjTranspose_one, one_mul]
  rw [hsplit]
  refine Matrix.PosDef.add_posSemidef Matrix.PosDef.one ?_
  refine Finset.sum_induction (fun g => (rawSpechtMat lam g)ᴴ * rawSpechtMat lam g)
    Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
    (fun g _ => Matrix.posSemidef_conjTranspose_mul_self _)

private theorem gramMat_conj_invariant {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    (rawSpechtMat lam g)ᴴ * gramMat lam * rawSpechtMat lam g = gramMat lam := by
  simp only [gramMat, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_bij (fun h _ => h * g) (fun _ _ => Finset.mem_univ _)
    (fun h₁ _ h₂ _ hEq => mul_right_cancel hEq)
    (fun h _ => ⟨h * g⁻¹, Finset.mem_univ _, by simp⟩) fun h _ => ?_
  rw [rawSpechtMat_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Positive-definite Hermitian square root `P` of `gramMat lam` (`P * P = gramMat lam`). -/
private noncomputable def gramSqrt {n : ℕ} (lam : n.Partition) :
    Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ :=
  let hG := (gramMat_posDef lam).isHermitian
  let U : Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ := hG.eigenvectorUnitary
  U * Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ)) * Uᴴ

/-- Inverse positive-definite Hermitian square root `P⁻¹` of `gramMat lam`. -/
private noncomputable def gramSqrtInv {n : ℕ} (lam : n.Partition) :
    Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ :=
  let hG := (gramMat_posDef lam).isHermitian
  let U : Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ := hG.eigenvectorUnitary
  U * Matrix.diagonal (fun i => (((Real.sqrt (hG.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ

private theorem gramSqrt_conjTranspose {n : ℕ} (lam : n.Partition) :
    (gramSqrt lam)ᴴ = gramSqrt lam := by
  simp only [gramSqrt, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

private theorem gramSqrtInv_conjTranspose {n : ℕ} (lam : n.Partition) :
    (gramSqrtInv lam)ᴴ = gramSqrtInv lam := by
  simp only [gramSqrtInv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

private theorem gramSqrt_mul_self {n : ℕ} (lam : n.Partition) :
    gramSqrt lam * gramSqrt lam = gramMat lam := by
  let hpos := gramMat_posDef lam
  let hG := hpos.isHermitian
  let U : Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ := hG.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.prop)
  have hspec : gramMat lam = U * Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hG.spectral_theorem
  dsimp only [gramSqrt]
  calc
    U * Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ)) * Uᴴ)
      = U * Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
        rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ)) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        by_cases h : i = j
        · subst h
          simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (hpos.eigenvalues_pos i).le]
        · simp [Matrix.diagonal_apply_ne _ h]
    _ = gramMat lam := hspec.symm

private theorem gramSqrt_mul_inv {n : ℕ} (lam : n.Partition) :
    gramSqrt lam * gramSqrtInv lam = 1 := by
  let hpos := gramMat_posDef lam
  let hG := hpos.isHermitian
  let U : Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ := hG.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.prop)
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.prop)
  dsimp only [gramSqrt, gramSqrtInv]
  calc
    U * Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (((Real.sqrt (hG.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ)
      = U * Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (((Real.sqrt (hG.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => (((Real.sqrt (hG.eigenvalues i))⁻¹ : ℝ) : ℂ))) * Uᴴ := by
        rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * 1 * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2
        have hdiag :
            (fun i => ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ) *
              (((Real.sqrt (hG.eigenvalues i))⁻¹ : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
          funext i
          rw [← Complex.ofReal_mul,
            mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos.eigenvalues_pos i)).ne', Complex.ofReal_one]
        rw [hdiag, Matrix.diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, hUU']

private theorem gramSqrtInv_mul {n : ℕ} (lam : n.Partition) :
    gramSqrtInv lam * gramSqrt lam = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp (gramSqrt_mul_inv lam)

/-- The `d_λ × d_λ` unitary matrix `ρ_λ(g) = P R_λ(g) P⁻¹` of the irreducible Specht
representation `lam ⊢ n`, with `(i, j)`-entry `⟨i | ρ_λ(g) | j⟩`. -/
noncomputable def unitarySpechtMat {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ :=
  gramSqrt lam * rawSpechtMat lam g * gramSqrtInv lam

theorem unitarySpechtMat_one {n : ℕ} (lam : n.Partition) :
    unitarySpechtMat lam 1 = 1 := by
  rw [unitarySpechtMat, rawSpechtMat_one, Matrix.mul_one, gramSqrt_mul_inv]

theorem unitarySpechtMat_mul {n : ℕ} (lam : n.Partition) (g h : Equiv.Perm (Fin n)) :
    unitarySpechtMat lam (g * h) = unitarySpechtMat lam g * unitarySpechtMat lam h := by
  simp only [unitarySpechtMat, rawSpechtMat_mul]
  calc
    gramSqrt lam * (rawSpechtMat lam g * rawSpechtMat lam h) * gramSqrtInv lam
      = gramSqrt lam * rawSpechtMat lam g * 1 * rawSpechtMat lam h * gramSqrtInv lam := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = gramSqrt lam * rawSpechtMat lam g * (gramSqrtInv lam * gramSqrt lam) *
          rawSpechtMat lam h * gramSqrtInv lam := by rw [gramSqrtInv_mul]
    _ = gramSqrt lam * rawSpechtMat lam g * gramSqrtInv lam *
          (gramSqrt lam * rawSpechtMat lam h * gramSqrtInv lam) := by
        simp only [Matrix.mul_assoc]

theorem unitarySpechtMat_mem_unitaryGroup {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    unitarySpechtMat lam g ∈ Matrix.unitaryGroup (Fin (irrepDim lam)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  let P := gramSqrt lam
  let Q := gramSqrtInv lam
  let R := rawSpechtMat lam g
  have hPh : Pᴴ = P := gramSqrt_conjTranspose lam
  have hQh : Qᴴ = Q := gramSqrtInv_conjTranspose lam
  have hPP : P * P = gramMat lam := gramSqrt_mul_self lam
  have hPQ : P * Q = 1 := gramSqrt_mul_inv lam
  have hQP : Q * P = 1 := gramSqrtInv_mul lam
  have hG : Rᴴ * gramMat lam * R = gramMat lam := gramMat_conj_invariant lam g
  change (P * R * Q)ᴴ * (P * R * Q) = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh, hQh]
  calc
    Q * (Rᴴ * P) * (P * R * Q)
      = Q * (Rᴴ * (P * P) * R) * Q := by simp only [Matrix.mul_assoc]
    _ = Q * gramMat lam * Q := by rw [hPP, hG]
    _ = (Q * P) * (P * Q) := by rw [← hPP]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hQP, hPQ, Matrix.one_mul]

theorem unitarySpechtMat_conjTranspose {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    (unitarySpechtMat lam g)ᴴ = unitarySpechtMat lam g⁻¹ := by
  have h1 : (unitarySpechtMat lam g)ᴴ * unitarySpechtMat lam g = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (unitarySpechtMat_mem_unitaryGroup lam g)
  calc
    (unitarySpechtMat lam g)ᴴ
      = (unitarySpechtMat lam g)ᴴ * 1 := (Matrix.mul_one _).symm
    _ = (unitarySpechtMat lam g)ᴴ * (unitarySpechtMat lam g * unitarySpechtMat lam g⁻¹) := by
        rw [← unitarySpechtMat_mul, mul_inv_cancel, unitarySpechtMat_one]
    _ = ((unitarySpechtMat lam g)ᴴ * unitarySpechtMat lam g) * unitarySpechtMat lam g⁻¹ := by
        rw [Matrix.mul_assoc]
    _ = unitarySpechtMat lam g⁻¹ := by rw [h1, Matrix.one_mul]

/-- The unitary group homomorphism `ρ_λ : Sₙ →* U(d_λ)` realizing the Specht irrep `lam`. -/
noncomputable def unitarySpechtRep {n : ℕ} (lam : n.Partition) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin (irrepDim lam)) ℂ where
  toFun g := ⟨unitarySpechtMat lam g, unitarySpechtMat_mem_unitaryGroup lam g⟩
  map_one' := Subtype.ext (unitarySpechtMat_one lam)
  map_mul' g h := Subtype.ext (unitarySpechtMat_mul lam g h)

theorem unitarySpechtRep_coe {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    ((unitarySpechtRep lam g : Matrix.unitaryGroup (Fin (irrepDim lam)) ℂ) :
      Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ) = unitarySpechtMat lam g := by rfl

/-- The trace of `ρ_λ(g)` equals the integer-valued Specht character `χ_λ(g)`. -/
theorem trace_unitarySpechtMat_eq_spechtChar {n : ℕ} (lam : n.Partition)
    (g : Equiv.Perm (Fin n)) :
    (unitarySpechtMat lam g).trace = (TauCeti.spechtChar lam g : ℂ) := by
  rw [unitarySpechtMat, Matrix.trace_mul_cycle, gramSqrtInv_mul, Matrix.one_mul, rawSpechtMat,
    ← LinearMap.trace_eq_matrix_trace ℂ (rawSpechtBasis lam)]
  exact TauCeti.character_spechtModuleℂ_intCast lam g

/-- Convert a matrix intertwining `unitarySpechtMat lam₁` and `unitarySpechtMat lam₂` into a
morphism `spechtModuleℂ lam₂ ⟶ spechtModuleℂ lam₁` in `FDRep ℂ (Equiv.Perm (Fin n))`. -/
private noncomputable def intertwinerToFDRepHom {n : ℕ} {lam₁ lam₂ : n.Partition}
    (M : Matrix (Fin (irrepDim lam₁)) (Fin (irrepDim lam₂)) ℂ)
    (hM : ∀ g : Equiv.Perm (Fin n),
      unitarySpechtMat lam₁ g * M = M * unitarySpechtMat lam₂ g) :
    TauCeti.spechtModuleℂ lam₂ ⟶ TauCeti.spechtModuleℂ lam₁ :=
  let M' : Matrix (Fin (irrepDim lam₁)) (Fin (irrepDim lam₂)) ℂ :=
    gramSqrtInv lam₁ * M * gramSqrt lam₂
  let f : (TauCeti.spechtModuleℂ lam₂) →ₗ[ℂ] (TauCeti.spechtModuleℂ lam₁) :=
    (LinearMap.toMatrix (rawSpechtBasis lam₂) (rawSpechtBasis lam₁)).symm M'
  have hcomm : ∀ g : Equiv.Perm (Fin n),
      f.comp ((TauCeti.spechtModuleℂ lam₂).ρ g) =
        ((TauCeti.spechtModuleℂ lam₁).ρ g).comp f := by
    intro g
    apply (LinearMap.toMatrix (rawSpechtBasis lam₂) (rawSpechtBasis lam₁)).injective
    rw [LinearMap.toMatrix_comp (rawSpechtBasis lam₂) (rawSpechtBasis lam₂) (rawSpechtBasis lam₁),
      LinearMap.toMatrix_comp (rawSpechtBasis lam₂) (rawSpechtBasis lam₁) (rawSpechtBasis lam₁)]
    simp only [f, LinearEquiv.apply_symm_apply]
    change M' * rawSpechtMat lam₂ g = rawSpechtMat lam₁ g * M'
    have h1 := congrArg (fun X => gramSqrtInv lam₁ * X * gramSqrt lam₂) (hM g)
    dsimp only [unitarySpechtMat] at h1
    have hL :
        gramSqrtInv lam₁ * (gramSqrt lam₁ * rawSpechtMat lam₁ g * gramSqrtInv lam₁ * M) *
          gramSqrt lam₂ = rawSpechtMat lam₁ g * M' := by
      calc
        gramSqrtInv lam₁ * (gramSqrt lam₁ * rawSpechtMat lam₁ g * gramSqrtInv lam₁ * M) *
            gramSqrt lam₂
          = (gramSqrtInv lam₁ * gramSqrt lam₁) * rawSpechtMat lam₁ g *
              (gramSqrtInv lam₁ * M * gramSqrt lam₂) := by simp only [Matrix.mul_assoc]
        _ = rawSpechtMat lam₁ g * M' := by rw [gramSqrtInv_mul, Matrix.one_mul]
    have hR :
        gramSqrtInv lam₁ * (M * (gramSqrt lam₂ * rawSpechtMat lam₂ g * gramSqrtInv lam₂)) *
          gramSqrt lam₂ = M' * rawSpechtMat lam₂ g := by
      calc
        gramSqrtInv lam₁ * (M * (gramSqrt lam₂ * rawSpechtMat lam₂ g * gramSqrtInv lam₂)) *
            gramSqrt lam₂
          = (gramSqrtInv lam₁ * M * gramSqrt lam₂) * rawSpechtMat lam₂ g *
              (gramSqrtInv lam₂ * gramSqrt lam₂) := by simp only [Matrix.mul_assoc]
        _ = M' * rawSpechtMat lam₂ g := by rw [gramSqrtInv_mul, Matrix.mul_one]
    rw [hL, hR] at h1
    exact h1.symm
  ⟨CategoryTheory.InducedCategory.homMk (ModuleCat.ofHom f), fun g => by
    apply CategoryTheory.InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    exact hcomm g⟩

private theorem intertwiner_eq_zero_of_ne {n : ℕ} {lam₁ lam₂ : n.Partition} (hne : lam₁ ≠ lam₂)
    (M : Matrix (Fin (irrepDim lam₁)) (Fin (irrepDim lam₂)) ℂ)
    (hM : ∀ g : Equiv.Perm (Fin n),
      unitarySpechtMat lam₁ g * M = M * unitarySpechtMat lam₂ g) : M = 0 := by
  have hfin : Module.finrank ℂ (TauCeti.spechtModuleℂ lam₂ ⟶ TauCeti.spechtModuleℂ lam₁) = 0 := by
    rw [FDRep.finrank_hom_simple_simple, TauCeti.spechtModuleℂ_iso_iff, ite_eq_right hne.symm]
  have hsub : Subsingleton (TauCeti.spechtModuleℂ lam₂ ⟶ TauCeti.spechtModuleℂ lam₁) :=
    Module.finrank_zero_iff.mp hfin
  have hF0 : intertwinerToFDRepHom M hM = 0 := Subsingleton.elim _ _
  have hlin : (LinearMap.toMatrix (rawSpechtBasis lam₂) (rawSpechtBasis lam₁)).symm
      (gramSqrtInv lam₁ * M * gramSqrt lam₂) = 0 := by
    have h1 := congrArg (fun F => F.hom.hom.hom) hF0
    simpa [intertwinerToFDRepHom] using h1
  have hM'0 : gramSqrtInv lam₁ * M * gramSqrt lam₂ = 0 := by
    simpa using congrArg (LinearMap.toMatrix (rawSpechtBasis lam₂) (rawSpechtBasis lam₁)) hlin
  calc
    M = (gramSqrt lam₁ * gramSqrtInv lam₁) * M * (gramSqrt lam₂ * gramSqrtInv lam₂) := by
        rw [gramSqrt_mul_inv, gramSqrt_mul_inv, Matrix.one_mul, Matrix.mul_one]
    _ = gramSqrt lam₁ * (gramSqrtInv lam₁ * M * gramSqrt lam₂) * gramSqrtInv lam₂ := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hM'0, Matrix.mul_zero, Matrix.zero_mul]

private theorem intertwiner_eq_trace_div_smul_one {n : ℕ} {lam : n.Partition}
    (M : Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ)
    (hM : ∀ g : Equiv.Perm (Fin n),
      unitarySpechtMat lam g * M = M * unitarySpechtMat lam g) :
    M = (M.trace / (irrepDim lam : ℂ)) • 1 := by
  have hfin : Module.finrank ℂ (TauCeti.spechtModuleℂ lam ⟶ TauCeti.spechtModuleℂ lam) = 1 := by
    rw [FDRep.finrank_hom_simple_simple, TauCeti.spechtModuleℂ_iso_iff, ite_eq_left rfl]
  have hid_ne : (CategoryTheory.CategoryStruct.id (TauCeti.spechtModuleℂ lam)) ≠ 0 := by
    intro h0
    have h1 : (LinearMap.id (R := ℂ) (M := TauCeti.spechtModuleℂ lam)) = 0 := by
      simpa using congrArg (fun F => F.hom.hom.hom) h0
    have hnt : Nontrivial (TauCeti.spechtModuleℂ lam) :=
      Module.nontrivial_of_finrank_pos (irrepDim_pos lam)
    obtain ⟨x, hx⟩ := exists_ne (0 : TauCeti.spechtModuleℂ lam)
    exact hx (by simpa using congrArg (fun f => f x) h1)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hid_ne).mp hfin (intertwinerToFDRepHom M hM)
  have hM' : gramSqrtInv lam * M * gramSqrt lam = c • 1 := by
    have hlin :
        (LinearMap.toMatrix (rawSpechtBasis lam) (rawSpechtBasis lam)).symm
            (gramSqrtInv lam * M * gramSqrt lam) = c • LinearMap.id := by
      have h1 := congrArg (fun F => F.hom.hom.hom) hc
      exact h1.symm
    have hmat := congrArg (LinearMap.toMatrix (rawSpechtBasis lam) (rawSpechtBasis lam)) hlin
    simpa [map_smul] using hmat
  have hMc : M = c • 1 := by
    calc
      M = (gramSqrt lam * gramSqrtInv lam) * M * (gramSqrt lam * gramSqrtInv lam) := by
          rw [gramSqrt_mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = gramSqrt lam * (gramSqrtInv lam * M * gramSqrt lam) * gramSqrtInv lam := by
          simp only [Matrix.mul_assoc]
      _ = gramSqrt lam * (c • 1) * gramSqrtInv lam := by rw [hM']
      _ = c • (gramSqrt lam * gramSqrtInv lam) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = c • 1 := by rw [gramSqrt_mul_inv]
  have htr : M.trace = c * (irrepDim lam : ℂ) := by
    rw [hMc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hd : (irrepDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos lam).ne'
  have hc_eq : c = M.trace / (irrepDim lam : ℂ) := by
    rw [htr, mul_div_cancel_right₀ c hd]
  rw [← hc_eq]
  exact hMc

/-- First Schur orthogonality relation for the unitary matrix coefficients `unitarySpechtMat`. -/
theorem unitarySpechtMat_schur_self {n : ℕ} (lam : n.Partition)
    (i j k l : Fin (irrepDim lam)) :
    ∑ g : Equiv.Perm (Fin n),
        unitarySpechtMat lam g i j * conj (unitarySpechtMat lam g k l) =
      ((n.factorial : ℂ) / (irrepDim lam : ℂ)) *
        ((if j = l then (1 : ℂ) else 0) * (if i = k then (1 : ℂ) else 0)) := by
  let E : Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ := Matrix.single j l 1
  let M : Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ :=
    ∑ g : Equiv.Perm (Fin n), unitarySpechtMat lam g * E * unitarySpechtMat lam g⁻¹
  have hM : ∀ h : Equiv.Perm (Fin n), unitarySpechtMat lam h * M = M * unitarySpechtMat lam h := by
    intro h
    simp only [M, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_bij (fun g _ => h * g) (fun _ _ => Finset.mem_univ _)
      (fun g₁ _ g₂ _ hEq => mul_left_cancel hEq)
      (fun g _ => ⟨h⁻¹ * g, Finset.mem_univ _, by simp⟩) fun g _ => ?_
    have hmul : unitarySpechtMat lam (h * g) * E * unitarySpechtMat lam (h * g)⁻¹ *
        unitarySpechtMat lam h =
        unitarySpechtMat lam h * (unitarySpechtMat lam g * E * unitarySpechtMat lam g⁻¹) := by
      rw [unitarySpechtMat_mul, mul_inv_rev, unitarySpechtMat_mul]
      calc
        unitarySpechtMat lam h * unitarySpechtMat lam g * E *
            (unitarySpechtMat lam g⁻¹ * unitarySpechtMat lam h⁻¹) * unitarySpechtMat lam h
          = unitarySpechtMat lam h * (unitarySpechtMat lam g * E * unitarySpechtMat lam g⁻¹) *
              (unitarySpechtMat lam h⁻¹ * unitarySpechtMat lam h) := by
            simp only [Matrix.mul_assoc]
        _ = unitarySpechtMat lam h * (unitarySpechtMat lam g * E * unitarySpechtMat lam g⁻¹) := by
            rw [← unitarySpechtMat_mul, inv_mul_cancel, unitarySpechtMat_one, Matrix.mul_one]
    exact hmul.symm
  have hM_eq := intertwiner_eq_trace_div_smul_one M hM
  have htr : M.trace = (n.factorial : ℂ) * (if j = l then 1 else 0) := by
    dsimp only [M]
    rw [Matrix.trace_sum]
    have heach : ∀ g : Equiv.Perm (Fin n),
        (unitarySpechtMat lam g * E * unitarySpechtMat lam g⁻¹).trace =
          if j = l then 1 else 0 := by
      intro g
      rw [Matrix.trace_mul_cycle, ← unitarySpechtMat_mul, inv_mul_cancel, unitarySpechtMat_one,
        Matrix.one_mul]
      simp only [E, Matrix.trace, Matrix.diag, Matrix.single]
      by_cases hjl : j = l
      · subst hjl
        rw [ite_eq_left rfl, Finset.sum_eq_single j]
        · simp
        · intro r _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hjl, Finset.sum_eq_zero]
        intro r _
        have : ¬(j = r ∧ l = r) := fun ⟨h1, h2⟩ => hjl (h1.trans h2.symm)
        simp [this]
    rw [Finset.sum_congr rfl fun g _ => heach g, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hMik : M i k =
      ∑ g : Equiv.Perm (Fin n),
        unitarySpechtMat lam g i j * conj (unitarySpechtMat lam g k l) := by
    simp only [M, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← unitarySpechtMat_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single l]
    · rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [E, Matrix.single, Matrix.conjTranspose_apply]
      · intro r _ hne; simp [E, Matrix.single, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hne
      rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro s _; simp [E, Matrix.single, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hMik, hM_eq, htr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- Second Schur orthogonality relation for distinct Specht irreps `lam₁ ≠ lam₂`. -/
theorem unitarySpechtMat_schur_distinct {n : ℕ} {lam₁ lam₂ : n.Partition} (hne : lam₁ ≠ lam₂)
    (i j : Fin (irrepDim lam₁)) (k l : Fin (irrepDim lam₂)) :
    ∑ g : Equiv.Perm (Fin n),
        unitarySpechtMat lam₁ g i j * conj (unitarySpechtMat lam₂ g k l) = 0 := by
  let E : Matrix (Fin (irrepDim lam₁)) (Fin (irrepDim lam₂)) ℂ := Matrix.single j l 1
  let M : Matrix (Fin (irrepDim lam₁)) (Fin (irrepDim lam₂)) ℂ :=
    ∑ g : Equiv.Perm (Fin n), unitarySpechtMat lam₁ g * E * unitarySpechtMat lam₂ g⁻¹
  have hM : ∀ h : Equiv.Perm (Fin n),
      unitarySpechtMat lam₁ h * M = M * unitarySpechtMat lam₂ h := by
    intro h
    simp only [M, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_bij (fun g _ => h * g) (fun _ _ => Finset.mem_univ _)
      (fun g₁ _ g₂ _ hEq => mul_left_cancel hEq)
      (fun g _ => ⟨h⁻¹ * g, Finset.mem_univ _, by simp⟩) fun g _ => ?_
    have hmul : unitarySpechtMat lam₁ (h * g) * E * unitarySpechtMat lam₂ (h * g)⁻¹ *
        unitarySpechtMat lam₂ h =
        unitarySpechtMat lam₁ h * (unitarySpechtMat lam₁ g * E * unitarySpechtMat lam₂ g⁻¹) := by
      rw [unitarySpechtMat_mul, mul_inv_rev, unitarySpechtMat_mul]
      calc
        unitarySpechtMat lam₁ h * unitarySpechtMat lam₁ g * E *
            (unitarySpechtMat lam₂ g⁻¹ * unitarySpechtMat lam₂ h⁻¹) * unitarySpechtMat lam₂ h
          = unitarySpechtMat lam₁ h * (unitarySpechtMat lam₁ g * E * unitarySpechtMat lam₂ g⁻¹) *
              (unitarySpechtMat lam₂ h⁻¹ * unitarySpechtMat lam₂ h) := by
            simp only [Matrix.mul_assoc]
        _ = unitarySpechtMat lam₁ h *
              (unitarySpechtMat lam₁ g * E * unitarySpechtMat lam₂ g⁻¹) := by
            rw [← unitarySpechtMat_mul, inv_mul_cancel, unitarySpechtMat_one, Matrix.mul_one]
    exact hmul.symm
  have hM0 := intertwiner_eq_zero_of_ne hne M hM
  have hMik : M i k =
      ∑ g : Equiv.Perm (Fin n),
        unitarySpechtMat lam₁ g i j * conj (unitarySpechtMat lam₂ g k l) := by
    simp only [M, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← unitarySpechtMat_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single l]
    · rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [E, Matrix.single, Matrix.conjTranspose_apply]
      · intro r _ hne'; simp [E, Matrix.single, hne'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hne'
      rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro s _; simp [E, Matrix.single, hne'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hMik, hM0, Matrix.zero_apply]

/-! ### Part 2: Quantum Fourier Transform over `Sₙ` (`Eq. eq4`, `main.tex:666-676`) -/

/-- Output basis index `|λ, i, j⟩` of `QFT_n` over `Sₙ`, ranging over `λ ⊢ n` and
`i, j ∈ Fin (irrepDim λ)`. -/
abbrev QFTIndex (n : ℕ) :=
  Σ lam : n.Partition, Fin (irrepDim lam) × Fin (irrepDim lam)

theorem card_qftIndex (n : ℕ) : Fintype.card (QFTIndex n) = n.factorial := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, ← sq]
  exact sum_irrepDim_sq n

/-- The `QFT_n` matrix with entry `⟨λ, i, j | QFT_n | g⟩ = √(d_λ / n!) ⟨i | ρ_λ(g) | j⟩`
(`Eq. eq4`, `main.tex:666`). -/
noncomputable def symQFTMatrix (n : ℕ) : Matrix (QFTIndex n) (Equiv.Perm (Fin n)) ℂ :=
  Matrix.of fun idx g =>
    ((Real.sqrt ((irrepDim idx.1 : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
      unitarySpechtMat idx.1 g idx.2.1 idx.2.2

theorem symQFTMatrix_apply (n : ℕ) (lam : n.Partition) (i j : Fin (irrepDim lam))
    (g : Equiv.Perm (Fin n)) :
    symQFTMatrix n ⟨lam, (i, j)⟩ g =
      ((Real.sqrt ((irrepDim lam : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
        unitarySpechtMat lam g i j := by rfl

theorem symQFTMatrix_mul_conjTranspose (n : ℕ) :
    symQFTMatrix n * (symQFTMatrix n)ᴴ = 1 := by
  ext ⟨lam₁, ⟨i, j⟩⟩ ⟨lam₂, ⟨k, l⟩⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hpull :
      (∑ g : Equiv.Perm (Fin n),
          symQFTMatrix n ⟨lam₁, (i, j)⟩ g * (symQFTMatrix n)ᴴ g ⟨lam₂, (k, l)⟩) =
        (((Real.sqrt ((irrepDim lam₁ : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((irrepDim lam₂ : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ)) *
        ∑ g : Equiv.Perm (Fin n),
          unitarySpechtMat lam₁ g i j * conj (unitarySpechtMat lam₂ g k l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.conjTranspose_apply, symQFTMatrix_apply, symQFTMatrix_apply, Complex.star_def,
      map_mul, Complex.conj_ofReal]
    ring
  rw [hpull]
  by_cases hlam : lam₁ = lam₂
  · subst hlam
    rw [unitarySpechtMat_schur_self]
    have hsq :
        ((Real.sqrt ((irrepDim lam₁ : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((irrepDim lam₁ : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) =
          (irrepDim lam₁ : ℂ) / (n.factorial : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hd : (irrepDim lam₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos lam₁).ne'
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hsq, ← mul_assoc]
    have hcancel :
        ((irrepDim lam₁ : ℂ) / (n.factorial : ℂ)) *
          ((n.factorial : ℂ) / (irrepDim lam₁ : ℂ)) = 1 := by field_simp
    rw [hcancel, one_mul]
    by_cases hij : (⟨lam₁, (i, j)⟩ : QFTIndex n) = ⟨lam₁, (k, l)⟩
    · have hik : i = k := by cases hij; rfl
      have hjl : j = l := by cases hij; rfl
      simp [hik, hjl]
    · rw [ite_eq_right hij]
      by_cases hjl : j = l
      · have hik : i ≠ k := fun h => hij (by subst hjl; subst h; rfl)
        simp [hjl, hik]
      · simp [hjl]
  · rw [unitarySpechtMat_schur_distinct hlam, mul_zero]
    have hne : (⟨lam₁, (i, j)⟩ : QFTIndex n) ≠ ⟨lam₂, (k, l)⟩ := fun h =>
      hlam (congrArg Sigma.fst h)
    rw [ite_eq_right hne]

theorem conjTranspose_mul_symQFTMatrix (n : ℕ) :
    (symQFTMatrix n)ᴴ * symQFTMatrix n = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq (QFTIndex n) (Equiv.Perm (Fin n)) ℂ
    (by rw [card_qftIndex, Fintype.card_perm, Fintype.card_fin])).mp
    (symQFTMatrix_mul_conjTranspose n)

/-- The Quantum Fourier Transform `QFT_n : ℂ[Sₙ] ≃ₗᵢ ⨁_{λ ⊢ n} ℂ^{d_λ} ⊗ ℂ^{d_λ}` as a unitary
linear isometry equivalence (`Eq. eq4`, `main.tex:666`). -/
noncomputable def symQFT (n : ℕ) :
    EuclideanSpace ℂ (Equiv.Perm (Fin n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (QFTIndex n) :=
  { toFun := fun v => WithLp.toLp 2 (symQFTMatrix n *ᵥ v.ofLp)
    invFun := fun w => WithLp.toLp 2 ((symQFTMatrix n)ᴴ *ᵥ w.ofLp)
    map_add' := fun u v => by ext idx; simp [Matrix.mulVec_add]
    map_smul' := fun c v => by ext idx; simp [Matrix.mulVec_smul]
    left_inv := fun v => by
      ext g
      change ((symQFTMatrix n)ᴴ *ᵥ (symQFTMatrix n *ᵥ v.ofLp)) g = v.ofLp g
      rw [Matrix.mulVec_mulVec, conjTranspose_mul_symQFTMatrix, Matrix.one_mulVec]
    right_inv := fun w => by
      ext idx
      change (symQFTMatrix n *ᵥ ((symQFTMatrix n)ᴴ *ᵥ w.ofLp)) idx = w.ofLp idx
      rw [Matrix.mulVec_mulVec, symQFTMatrix_mul_conjTranspose, Matrix.one_mulVec]
    norm_map' := fun v => by
      change ‖WithLp.toLp 2 (symQFTMatrix n *ᵥ v.ofLp)‖ = ‖v‖
      have hinner :
          ⟪WithLp.toLp 2 (symQFTMatrix n *ᵥ v.ofLp),
              WithLp.toLp 2 (symQFTMatrix n *ᵥ v.ofLp)⟫_ℂ = ⟪v, v⟫_ℂ := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        have hstep1 :
            (∑ idx : QFTIndex n,
                ⟪(WithLp.toLp 2 (symQFTMatrix n *ᵥ v.ofLp)).ofLp idx,
                  (WithLp.toLp 2 (symQFTMatrix n *ᵥ v.ofLp)).ofLp idx⟫_ℂ) =
            ∑ idx : QFTIndex n, ∑ g : Equiv.Perm (Fin n), ∑ h : Equiv.Perm (Fin n),
              (conj (symQFTMatrix n idx h) * symQFTMatrix n idx g) *
                (v.ofLp g * conj (v.ofLp h)) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          change (symQFTMatrix n *ᵥ v.ofLp) idx * conj ((symQFTMatrix n *ᵥ v.ofLp) idx) = _
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
        calc
          ∑ idx : QFTIndex n,
              ⟪(WithLp.toLp 2 (symQFTMatrix n *ᵥ v.ofLp)).ofLp idx,
                (WithLp.toLp 2 (symQFTMatrix n *ᵥ v.ofLp)).ofLp idx⟫_ℂ
            = ∑ idx : QFTIndex n, ∑ g : Equiv.Perm (Fin n), ∑ h : Equiv.Perm (Fin n),
                (conj (symQFTMatrix n idx h) * symQFTMatrix n idx g) *
                  (v.ofLp g * conj (v.ofLp h)) := hstep1
          _ = ∑ g : Equiv.Perm (Fin n), ∑ h : Equiv.Perm (Fin n),
                (∑ idx : QFTIndex n, conj (symQFTMatrix n idx h) * symQFTMatrix n idx g) *
                  (v.ofLp g * conj (v.ofLp h)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h _ => by rw [Finset.sum_mul]
          _ = ∑ g : Equiv.Perm (Fin n), ∑ h : Equiv.Perm (Fin n),
                (if h = g then (1 : ℂ) else 0) * (v.ofLp g * conj (v.ofLp h)) := by
              refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
              have hent := congrFun (congrFun (conjTranspose_mul_symQFTMatrix n) h) g
              rw [Matrix.mul_apply, Matrix.one_apply] at hent
              have hent' :
                  (∑ idx : QFTIndex n, conj (symQFTMatrix n idx h) * symQFTMatrix n idx g) =
                    if h = g then 1 else 0 := by
                simpa [Matrix.conjTranspose_apply, Complex.star_def] using hent
              rw [hent']
          _ = ∑ g : Equiv.Perm (Fin n), ⟪v.ofLp g, v.ofLp g⟫_ℂ := by
              refine Finset.sum_congr rfl fun g _ => ?_
              simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte]
              rfl
      have hre := congrArg Complex.re hinner
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] at hre
      have hnn1 : 0 ≤ ‖WithLp.toLp 2 (symQFTMatrix n *ᵥ v.ofLp)‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖v‖ := norm_nonneg _
      nlinarith }

theorem symQFT_apply (n : ℕ) (v : EuclideanSpace ℂ (Equiv.Perm (Fin n))) (idx : QFTIndex n) :
    (symQFT n v).ofLp idx = (symQFTMatrix n *ᵥ v.ofLp) idx := by rfl

theorem symQFT_symm_apply (n : ℕ) (w : EuclideanSpace ℂ (QFTIndex n)) (g : Equiv.Perm (Fin n)) :
    ((symQFT n).symm w).ofLp g = ((symQFTMatrix n)ᴴ *ᵥ w.ofLp) g := by rfl

/-- **Eq. `eq4` (`main.tex:666`)**: action of `QFT_n` on a permutation basis state `|g⟩`. -/
theorem symQFT_ket (n : ℕ) (g : Equiv.Perm (Fin n)) :
    symQFT n (EuclideanSpace.single g 1) =
      ∑ idx : QFTIndex n,
        (((Real.sqrt ((irrepDim idx.1 : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
          unitarySpechtMat idx.1 g idx.2.1 idx.2.2) •
          EuclideanSpace.single idx 1 := by
  ext ⟨lam, ⟨i, j⟩⟩
  rw [symQFT_apply, Matrix.mulVec, dotProduct]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq, symQFTMatrix_apply]

/-- **Inverse QFT (`main.tex:674`)**: action of `QFT_n†` on `|λ, i, j⟩`. -/
theorem symQFT_symm_ket (n : ℕ) (lam : n.Partition) (i j : Fin (irrepDim lam)) :
    (symQFT n).symm (EuclideanSpace.single (⟨lam, (i, j)⟩ : QFTIndex n) 1) =
      ((Real.sqrt ((irrepDim lam : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) •
        ∑ g : Equiv.Perm (Fin n),
          conj (unitarySpechtMat lam g i j) • EuclideanSpace.single g 1 := by
  ext g
  rw [symQFT_symm_apply, Matrix.mulVec, dotProduct]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
    symQFTMatrix_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 3: Conjugacy class sum (`Eqs. central_element, normalization`) -/

/-- The conjugacy class `C_g = {h ∈ Sₙ : IsConj g h}` of a permutation `g ∈ Sₙ`. -/
def conjClassFinset {n : ℕ} (g : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun h => IsConj g h

theorem mem_conjClassFinset {n : ℕ} {g h : Equiv.Perm (Fin n)} :
    h ∈ conjClassFinset g ↔ IsConj g h := by
  simp [conjClassFinset]

/-- Orbit-stabilizer identity `|C_g| · |E_g| = n!` (`main.tex:793`). -/
theorem card_conjClassFinset_mul_centralizerSize {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (conjClassFinset g).card * centralizerSize g = n.factorial := by
  have h := TauCeti.card_isConj_mul_zPart g
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← centralizerSize_eq_zPart] at h
  simpa [conjClassFinset, Fintype.card_fin] using h

theorem card_conjClassFinset_pos {n : ℕ} (g : Equiv.Perm (Fin n)) :
    0 < (conjClassFinset g).card :=
  Finset.card_pos.mpr ⟨g, mem_conjClassFinset.mpr (IsConj.refl g)⟩

/-- **Eqs. `central_element` and `normalization` (`main.tex:689-697`)**:
`∑_{h ∈ C_g} ρ_λ(h) = (|C_g| · χ_λ(g) / d_λ) · I_{d_λ}`. -/
theorem sum_conjClass_unitarySpechtMat {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    ∑ h ∈ conjClassFinset g, unitarySpechtMat lam h =
      (((conjClassFinset g).card : ℂ) * (TauCeti.spechtChar lam g : ℂ) / (irrepDim lam : ℂ)) •
        (1 : Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ) := by
  let S : Matrix (Fin (irrepDim lam)) (Fin (irrepDim lam)) ℂ :=
    ∑ h ∈ conjClassFinset g, unitarySpechtMat lam h
  have hcomm : ∀ τ : Equiv.Perm (Fin n),
      unitarySpechtMat lam τ * S = S * unitarySpechtMat lam τ := by
    intro τ
    simp only [S, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_bij (fun h _ => τ * h * τ⁻¹) ?_ ?_ ?_ ?_
    · intro h hh
      rw [mem_conjClassFinset] at hh ⊢
      exact hh.trans (isConj_iff.mpr ⟨τ, rfl⟩)
    · intro h₁ _ h₂ _ hEq
      have := congrArg (fun x => τ⁻¹ * x * τ) hEq
      simpa [mul_assoc] using this
    · intro h hh
      refine ⟨τ⁻¹ * h * τ, ?_, by simp [mul_assoc]⟩
      rw [mem_conjClassFinset] at hh ⊢
      exact hh.trans (isConj_iff.mpr ⟨τ⁻¹, by simp [mul_assoc]⟩)
    · intro h _
      rw [← unitarySpechtMat_mul, ← unitarySpechtMat_mul]
      congr 1
      simp [mul_assoc]
  have hschur := intertwiner_eq_trace_div_smul_one S hcomm
  have htr : S.trace = ((conjClassFinset g).card : ℂ) * (TauCeti.spechtChar lam g : ℂ) := by
    dsimp only [S]
    rw [Matrix.trace_sum]
    have heach : ∀ h ∈ conjClassFinset g,
        (unitarySpechtMat lam h).trace = (TauCeti.spechtChar lam g : ℂ) := fun h hh => by
      rw [trace_unitarySpechtMat_eq_spechtChar,
        TauCeti.spechtChar_eq_of_isConj lam (mem_conjClassFinset.mp hh).symm]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
  rw [htr] at hschur
  exact hschur

/-! ### Part 4: Row sampling (`|C_g⟩`, `|θ_g⟩`, `𝒰`, `|ω_g⟩`, `Eq. eq:rowsamp`) -/

/-- The conjugacy-class subset state `|C_g⟩ = |C_g|^{-1/2} ∑_{h ∈ C_g} |h⟩` (`main.tex:657`). -/
noncomputable def conjClassState {n : ℕ} (g : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ (Equiv.Perm (Fin n)) :=
  ((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
    ∑ h ∈ conjClassFinset g, EuclideanSpace.single h 1

theorem conjClassState_apply {n : ℕ} (g h : Equiv.Perm (Fin n)) :
    (conjClassState g).ofLp h =
      if h ∈ conjClassFinset g then ((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹
      else 0 := by
  simp only [conjClassState, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  by_cases hh : h ∈ conjClassFinset g
  · rw [ite_eq_left hh, Finset.sum_eq_single h]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hh hnot
  · rw [ite_eq_right hh, Finset.sum_eq_zero, mul_zero]
    intro k hk
    have hne : h ≠ k := fun heq => hh (heq ▸ hk)
    simp [hne]

theorem norm_conjClassState {n : ℕ} (g : Equiv.Perm (Fin n)) : ‖conjClassState g‖ = 1 := by
  have hpos : (0 : ℝ) < ((conjClassFinset g).card : ℝ) :=
    Nat.cast_pos.mpr (card_conjClassFinset_pos g)
  have hsq : ‖conjClassState g‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [conjClassState_apply]
    have hterm : ∀ h : Equiv.Perm (Fin n),
        ‖if h ∈ conjClassFinset g then ((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹
          else 0‖ ^ 2 =
          if h ∈ conjClassFinset g then ((conjClassFinset g).card : ℝ)⁻¹ else 0 := by
      intro h
      split_ifs
      · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hpos.le]
      · simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  have hnn : 0 ≤ ‖conjClassState g‖ := norm_nonneg _
  nlinarith

/-- The state `|θ_g⟩ = QFT_n |C_g⟩` (`Eq. psi_8`, `main.tex:682`). -/
noncomputable def thetaRowState {n : ℕ} (g : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ (QFTIndex n) :=
  symQFT n (conjClassState g)

/-- **Eq. `psi_8` & `main.tex:702`**:
`|θ_g⟩ = √(|C_g| / n!) ∑_{λ ⊢ n} χ_λ(g) |λ⟩ ⊗ |φ_λ⟩`. -/
theorem thetaRowState_apply {n : ℕ} (g : Equiv.Perm (Fin n)) (lam : n.Partition)
    (i j : Fin (irrepDim lam)) :
    (thetaRowState g).ofLp ⟨lam, (i, j)⟩ =
      if i = j then
        ((Real.sqrt ((centralizerSize g : ℝ) * (irrepDim lam : ℝ)) : ℝ) : ℂ)⁻¹ *
          (TauCeti.spechtChar lam g : ℂ)
      else 0 := by
  rw [thetaRowState, symQFT_apply, Matrix.mulVec, dotProduct]
  simp_rw [conjClassState_apply, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
    symQFTMatrix_apply]
  have hpull :
      (∑ h ∈ conjClassFinset g,
          ((Real.sqrt ((irrepDim lam : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
            unitarySpechtMat lam h i j *
            ((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹) =
        ((Real.sqrt ((irrepDim lam : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ *
        (∑ h ∈ conjClassFinset g, unitarySpechtMat lam h) i j := by
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => by ring
  rw [hpull, sum_conjClass_unitarySpechtMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have hcard_pos : (0 : ℝ) < ((conjClassFinset g).card : ℝ) :=
      Nat.cast_pos.mpr (card_conjClassFinset_pos g)
    have hcent_pos : (0 : ℝ) < (centralizerSize g : ℝ) :=
      Nat.cast_pos.mpr (centralizerSize_pos g)
    have hd_pos : (0 : ℝ) < (irrepDim lam : ℝ) :=
      Nat.cast_pos.mpr (irrepDim_pos lam)
    have hfac_eq : (n.factorial : ℝ) = ((conjClassFinset g).card : ℝ) * (centralizerSize g : ℝ) :=
      by exact_mod_cast (card_conjClassFinset_mul_centralizerSize g).symm
    have hreal :
        Real.sqrt ((irrepDim lam : ℝ) / (n.factorial : ℝ)) *
          (Real.sqrt ((conjClassFinset g).card : ℝ))⁻¹ *
          ((conjClassFinset g).card : ℝ) / (irrepDim lam : ℝ) =
        (Real.sqrt ((centralizerSize g : ℝ) * (irrepDim lam : ℝ)))⁻¹ := by
      rw [hfac_eq, Real.sqrt_div hd_pos.le,
        Real.sqrt_mul hcard_pos.le (centralizerSize g : ℝ),
        Real.sqrt_mul hcent_pos.le (irrepDim lam : ℝ)]
      have hsq_c : Real.sqrt ((conjClassFinset g).card : ℝ) ^ 2 = ((conjClassFinset g).card : ℝ) :=
        Real.sq_sqrt hcard_pos.le
      have hsq_d : Real.sqrt (irrepDim lam : ℝ) ^ 2 = (irrepDim lam : ℝ) :=
        Real.sq_sqrt hd_pos.le
      have hc0 : Real.sqrt ((conjClassFinset g).card : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr hcard_pos).ne'
      have he0 : Real.sqrt (centralizerSize g : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr hcent_pos).ne'
      have hd0 : Real.sqrt (irrepDim lam : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr hd_pos).ne'
      field_simp
      rw [hsq_c, hsq_d]
      ring
    have hcoeff := congrArg (fun r : ℝ => (r : ℂ)) hreal
    push_cast at hcoeff
    calc
      ((Real.sqrt ((irrepDim lam : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ *
          (((conjClassFinset g).card : ℂ) * (TauCeti.spechtChar lam g : ℂ) /
            (irrepDim lam : ℂ))
        = (((Real.sqrt ((irrepDim lam : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ *
            ((conjClassFinset g).card : ℂ) / (irrepDim lam : ℂ)) *
          (TauCeti.spechtChar lam g : ℂ) := by ring
      _ = ((Real.sqrt ((centralizerSize g : ℝ) * (irrepDim lam : ℝ)) : ℝ) : ℂ)⁻¹ *
          (TauCeti.spechtChar lam g : ℂ) := by rw [hcoeff]
  · simp [hij]

/-- The maximally entangled state `|φ_λ⟩ = d_λ^{-1/2} ∑_{i} |i, i⟩` (`main.tex:706`). -/
noncomputable def phiState {n : ℕ} (lam : n.Partition) :
    EuclideanSpace ℂ (Fin (irrepDim lam) × Fin (irrepDim lam)) :=
  ((Real.sqrt (irrepDim lam : ℝ) : ℝ) : ℂ)⁻¹ •
    ∑ i : Fin (irrepDim lam), EuclideanSpace.single (i, i) 1

theorem phiState_apply {n : ℕ} (lam : n.Partition) (i j : Fin (irrepDim lam)) :
    (phiState lam).ofLp (i, j) =
      if i = j then ((Real.sqrt (irrepDim lam : ℝ) : ℝ) : ℂ)⁻¹ else 0 := by
  simp only [phiState, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hij, Finset.sum_eq_zero, mul_zero]
    intro k _
    have : ¬(i = k ∧ j = k) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
    simp [this]

theorem norm_phiState {n : ℕ} (lam : n.Partition) : ‖phiState lam‖ = 1 := by
  have hd_pos : (0 : ℝ) < (irrepDim lam : ℝ) := Nat.cast_pos.mpr (irrepDim_pos lam)
  have hsq : ‖phiState lam‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner : ∀ i : Fin (irrepDim lam),
        ∑ j : Fin (irrepDim lam), ‖(phiState lam).ofLp (i, j)‖ ^ 2 = (irrepDim lam : ℝ)⁻¹ := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [phiState_apply, ite_eq_left rfl, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hd_pos.le]
      · intro j _ hne; rw [phiState_apply, ite_eq_right hne.symm]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hd_pos.ne'
  have hnn : 0 ≤ ‖phiState lam‖ := norm_nonneg _
  nlinarith

/-- Householder reflection on `ℂ^{d × d}` exchanging `|0, 0⟩` and `|φ_λ⟩` (`d = irrepDim lam`). -/
private noncomputable def blockDisentangle {n : ℕ} (lam : n.Partition) :
    EuclideanSpace ℂ (Fin (irrepDim lam) × Fin (irrepDim lam)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (irrepDim lam) × Fin (irrepDim lam)) :=
  let d := irrepDim lam
  let hd : 0 < d := irrepDim_pos lam
  let u : EuclideanSpace ℂ (Fin d × Fin d) := EuclideanSpace.single (⟨0, hd⟩, ⟨0, hd⟩) 1
  let v : EuclideanSpace ℂ (Fin d × Fin d) := phiState lam
  if h1 : d = 1 then
    LinearIsometryEquiv.refl ℂ _
  else
    let w : EuclideanSpace ℂ (Fin d × Fin d) := u - v
    let c : ℂ := ((2 / ‖w‖ ^ 2 : ℝ) : ℂ)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have huv : u = v := sub_eq_zero.mp hw0
      have h00 := congrArg (fun x => x.ofLp (⟨0, hd⟩, ⟨0, hd⟩)) huv
      dsimp only [u, v] at h00
      rw [phiState_apply] at h00
      simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at h00
      have hsqrt : Real.sqrt (d : ℝ) = 1 := by
        have hinv : ((Real.sqrt (d : ℝ) : ℝ) : ℂ) = 1 := inv_eq_one.mp h00.symm
        exact Complex.ofReal_injective hinv
      have hd1 : (d : ℝ) = 1 := by
        have := congrArg (· ^ 2) hsqrt
        simpa [Real.sq_sqrt (Nat.cast_nonneg d)] using this
      exact h1 (by exact_mod_cast hd1)
    have hwnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hinner_w : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    let f : EuclideanSpace ℂ (Fin d × Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d × Fin d) :=
      { toFun := fun x => x - (c * ⟪w, x⟫_ℂ) • w
        map_add' := fun x y => by
          rw [inner_add_right, mul_add, add_smul]; abel
        map_smul' := fun a x => by
          rw [inner_smul_right, RingHom.id_apply,
            show c * (a * ⟪w, x⟫_ℂ) = a * (c * ⟪w, x⟫_ℂ) by ring, mul_smul, ← smul_sub] }
    have hinv : ∀ x, f (f x) = x := by
      intro x
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_right, inner_smul_right, hinner_w]
      have hc_mul : c * ((‖w‖ ^ 2 : ℝ) : ℂ) = 2 := by
        dsimp only [c]
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hwnorm_pos.ne']
        norm_num
      have hcancel : c * (⟪w, x⟫_ℂ - c * ⟪w, x⟫_ℂ * ((‖w‖ ^ 2 : ℝ) : ℂ)) = -(c * ⟪w, x⟫_ℂ) := by
        calc
          c * (⟪w, x⟫_ℂ - c * ⟪w, x⟫_ℂ * ((‖w‖ ^ 2 : ℝ) : ℂ))
            = c * ⟪w, x⟫_ℂ - (c * ((‖w‖ ^ 2 : ℝ) : ℂ)) * (c * ⟪w, x⟫_ℂ) := by ring
          _ = c * ⟪w, x⟫_ℂ - 2 * (c * ⟪w, x⟫_ℂ) := by rw [hc_mul]
          _ = -(c * ⟪w, x⟫_ℂ) := by ring
      rw [hcancel, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        have hre := congrArg Complex.re (show ⟪f x, f x⟫_ℂ = ⟪x, x⟫_ℂ by
          dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, hinner_w]
          have hcconj : starRingEnd ℂ c = c := Complex.conj_ofReal _
          have hcm : c * ((‖w‖ ^ 2 : ℝ) : ℂ) = 2 := by
            dsimp only [c]
            rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hwnorm_pos.ne']
            norm_num
          simp only [map_mul, hcconj, inner_conj_symm]
          calc
            ⟪x, x⟫_ℂ - c * ⟪w, x⟫_ℂ * ⟪x, w⟫_ℂ -
                (c * ⟪x, w⟫_ℂ * ⟪w, x⟫_ℂ - c * ⟪x, w⟫_ℂ * (c * ⟪w, x⟫_ℂ * ((‖w‖ ^ 2 : ℝ) : ℂ)))
              = ⟪x, x⟫_ℂ - 2 * (c * ⟪w, x⟫_ℂ * ⟪x, w⟫_ℂ) +
                  (c * ((‖w‖ ^ 2 : ℝ) : ℂ)) * (c * ⟪w, x⟫_ℂ * ⟪x, w⟫_ℂ) := by ring
            _ = ⟪x, x⟫_ℂ - 2 * (c * ⟪w, x⟫_ℂ * ⟪x, w⟫_ℂ) +
                  2 * (c * ⟪w, x⟫_ℂ * ⟪x, w⟫_ℂ) := by rw [hcm]
            _ = ⟪x, x⟫_ℂ := by ring)
        simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
          Complex.ofReal_re] using hre
      have hnn1 : 0 ≤ ‖f x‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
      nlinarith
    { toLinearEquiv :=
        { toLinearMap := f
          invFun := f
          left_inv := hinv
          right_inv := hinv }
      norm_map' := hnorm }

private theorem blockDisentangle_zero {n : ℕ} (lam : n.Partition) :
    blockDisentangle lam (EuclideanSpace.single (⟨0, irrepDim_pos lam⟩, ⟨0, irrepDim_pos lam⟩) 1) =
      phiState lam := by
  let d := irrepDim lam
  let hd : 0 < d := irrepDim_pos lam
  let u : EuclideanSpace ℂ (Fin d × Fin d) := EuclideanSpace.single (⟨0, hd⟩, ⟨0, hd⟩) 1
  let v : EuclideanSpace ℂ (Fin d × Fin d) := phiState lam
  dsimp only [blockDisentangle]
  split_ifs with h1
  · ext ⟨i, j⟩
    have hi : i = ⟨0, hd⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, hd⟩ := Fin.ext (by omega)
    subst hi; subst hj
    simp [phiState_apply, h1]
  · change u - (((2 / ‖u - v‖ ^ 2 : ℝ) : ℂ) * ⟪u - v, u⟫_ℂ) • (u - v) = v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, EuclideanSpace.single, PiLp.norm_single]
    have hv_norm : ‖v‖ = 1 := norm_phiState lam
    have huv : ⟪u, v⟫_ℂ = ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ := by
      dsimp only [u, v]
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      exact (phiState_apply lam ⟨0, hd⟩ ⟨0, hd⟩).trans (ite_eq_left rfl)
    have hvu : ⟪v, u⟫_ℂ = ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [← inner_conj_symm, huv, map_inv₀, Complex.conj_ofReal]
    have hwu : ⟪u - v, u⟫_ℂ = ((1 - (Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hu_norm, hvu]
      push_cast; ring
    have hw_sq_real : ‖u - v‖ ^ 2 = 2 * (1 - (Real.sqrt (d : ℝ))⁻¹) := by
      rw [norm_sub_sq (𝕜 := ℂ), hu_norm, hv_norm, huv]
      simp only [RCLike.re_to_complex, ← Complex.ofReal_inv, Complex.ofReal_re]
      ring
    have h1sub_pos : 0 < 1 - (Real.sqrt (d : ℝ))⁻¹ := by
      have hd2 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
      have hsq1 : 1 < Real.sqrt (d : ℝ) := by
        rw [Real.lt_sqrt zero_le_one]; simpa using hd2
      have hinv_lt : (Real.sqrt (d : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq1
      linarith
    have hcoeff : ((2 / ‖u - v‖ ^ 2 : ℝ) : ℂ) * ⟪u - v, u⟫_ℂ = 1 := by
      rw [hwu, ← Complex.ofReal_mul, hw_sq_real]
      have hne : 1 - (Real.sqrt (d : ℝ))⁻¹ ≠ 0 := h1sub_pos.ne'
      have : (2 / (2 * (1 - (Real.sqrt (d : ℝ))⁻¹))) * (1 - (Real.sqrt (d : ℝ))⁻¹) = 1 := by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hne]
        norm_num
      rw [this, Complex.ofReal_one]
    rw [hcoeff, one_smul, sub_sub_cancel]

/-- The block-diagonal disentangling unitary `𝒰` (`main.tex:708`) mapping `|λ, 0, 0⟩ ↦ |λ⟩ ⊗ |φ_λ⟩`
on `⨁_{λ ⊢ n} ℂ^{d_λ} ⊗ ℂ^{d_λ}`. -/
noncomputable def disentangleUnitary (n : ℕ) :
    EuclideanSpace ℂ (QFTIndex n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (QFTIndex n) :=
  { toFun := fun ψ =>
      WithLp.toLp 2 fun idx =>
        (blockDisentangle idx.1 (WithLp.toLp 2 fun p => ψ.ofLp ⟨idx.1, p⟩)).ofLp idx.2
    invFun := fun ψ =>
      WithLp.toLp 2 fun idx =>
        ((blockDisentangle idx.1).symm (WithLp.toLp 2 fun p => ψ.ofLp ⟨idx.1, p⟩)).ofLp idx.2
    map_add' := fun ψ₁ ψ₂ => by
      ext ⟨lam, p⟩
      have hadd :
          (WithLp.toLp 2 fun q => (ψ₁ + ψ₂).ofLp ⟨lam, q⟩) =
            (WithLp.toLp 2 fun q => ψ₁.ofLp ⟨lam, q⟩) +
            (WithLp.toLp 2 fun q => ψ₂.ofLp ⟨lam, q⟩) := by ext q; rfl
      change (blockDisentangle lam (WithLp.toLp 2 fun q => (ψ₁ + ψ₂).ofLp ⟨lam, q⟩)).ofLp p = _
      rw [hadd, map_add]
      rfl
    map_smul' := fun c ψ => by
      ext ⟨lam, p⟩
      have hsmul :
          (WithLp.toLp 2 fun q => (c • ψ).ofLp ⟨lam, q⟩) =
            c • (WithLp.toLp 2 fun q => ψ.ofLp ⟨lam, q⟩) := by ext q; rfl
      change (blockDisentangle lam (WithLp.toLp 2 fun q => (c • ψ).ofLp ⟨lam, q⟩)).ofLp p = _
      rw [hsmul, map_smul]
      rfl
    left_inv := fun ψ => by
      ext ⟨lam, p⟩
      change ((blockDisentangle lam).symm
        (WithLp.toLp 2 fun q =>
          (blockDisentangle lam (WithLp.toLp 2 fun r => ψ.ofLp ⟨lam, r⟩)).ofLp q)).ofLp p = _
      have heq : (WithLp.toLp 2 fun q =>
          (blockDisentangle lam (WithLp.toLp 2 fun r => ψ.ofLp ⟨lam, r⟩)).ofLp q) =
          blockDisentangle lam (WithLp.toLp 2 fun r => ψ.ofLp ⟨lam, r⟩) := by ext q; rfl
      rw [heq, LinearIsometryEquiv.symm_apply_apply]
    right_inv := fun ψ => by
      ext ⟨lam, p⟩
      change (blockDisentangle lam
        (WithLp.toLp 2 fun q =>
          ((blockDisentangle lam).symm (WithLp.toLp 2 fun r => ψ.ofLp ⟨lam, r⟩)).ofLp q)).ofLp p = _
      have heq : (WithLp.toLp 2 fun q =>
          ((blockDisentangle lam).symm (WithLp.toLp 2 fun r => ψ.ofLp ⟨lam, r⟩)).ofLp q) =
          (blockDisentangle lam).symm (WithLp.toLp 2 fun r => ψ.ofLp ⟨lam, r⟩) := by ext q; rfl
      rw [heq, LinearIsometryEquiv.apply_symm_apply]
    norm_map' := fun ψ => by
      change ‖WithLp.toLp 2 (fun idx : QFTIndex n =>
        (blockDisentangle idx.1 (WithLp.toLp 2 fun p => ψ.ofLp ⟨idx.1, p⟩)).ofLp idx.2)‖ = ‖ψ‖
      have hsq :
          ‖WithLp.toLp 2 (fun idx : QFTIndex n =>
            (blockDisentangle idx.1 (WithLp.toLp 2 fun p => ψ.ofLp ⟨idx.1, p⟩)).ofLp idx.2)‖ ^ 2 =
          ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma,
          Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun lam _ => ?_
        let slice : EuclideanSpace ℂ (Fin (irrepDim lam) × Fin (irrepDim lam)) :=
          WithLp.toLp 2 fun p => ψ.ofLp ⟨lam, p⟩
        have h1 : ∑ p : Fin (irrepDim lam) × Fin (irrepDim lam),
            ‖(blockDisentangle lam slice).ofLp p‖ ^ 2 = ‖blockDisentangle lam slice‖ ^ 2 :=
          (EuclideanSpace.norm_sq_eq _).symm
        have h2 : ∑ p : Fin (irrepDim lam) × Fin (irrepDim lam),
            ‖slice.ofLp p‖ ^ 2 = ‖slice‖ ^ 2 :=
          (EuclideanSpace.norm_sq_eq _).symm
        simpa [slice] using h1.trans (by rw [LinearIsometryEquiv.norm_map, ← h2])
      have hnn1 : 0 ≤ ‖WithLp.toLp 2 (fun idx : QFTIndex n =>
          (blockDisentangle idx.1 (WithLp.toLp 2 fun p => ψ.ofLp ⟨idx.1, p⟩)).ofLp idx.2)‖ :=
        norm_nonneg _
      have hnn2 : 0 ≤ ‖ψ‖ := norm_nonneg _
      nlinarith }

/-- `𝒰 |λ, 0, 0⟩ = |λ⟩ ⊗ |φ_λ⟩` (`main.tex:708`). -/
theorem disentangleUnitary_apply_zero {n : ℕ} (lam : n.Partition) :
    disentangleUnitary n
        (EuclideanSpace.single (⟨lam, (⟨0, irrepDim_pos lam⟩, ⟨0, irrepDim_pos lam⟩)⟩ : QFTIndex n)
          1) =
      ∑ i : Fin (irrepDim lam),
        ((Real.sqrt (irrepDim lam : ℝ) : ℝ) : ℂ)⁻¹ •
          EuclideanSpace.single (⟨lam, (i, i)⟩ : QFTIndex n) 1 := by
  ext ⟨lam', ⟨i, j⟩⟩
  change (blockDisentangle lam' (WithLp.toLp 2 fun p =>
    (EuclideanSpace.single (⟨lam, (⟨0, irrepDim_pos lam⟩, ⟨0, irrepDim_pos lam⟩)⟩ : QFTIndex n)
      1).ofLp ⟨lam', p⟩)).ofLp (i, j) = _
  by_cases hlam : lam' = lam
  · subst hlam
    have hslice : (WithLp.toLp 2 fun p =>
        (EuclideanSpace.single
          (⟨lam', (⟨0, irrepDim_pos lam'⟩, ⟨0, irrepDim_pos lam'⟩)⟩ : QFTIndex n) (1 : ℂ)).ofLp
          ⟨lam', p⟩) =
        EuclideanSpace.single (⟨0, irrepDim_pos lam'⟩, ⟨0, irrepDim_pos lam'⟩) (1 : ℂ) := by
      ext p
      simp [EuclideanSpace.single, PiLp.single_apply]
    rw [hslice, blockDisentangle_zero, phiState_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, Sigma.mk.injEq, heq_eq_eq,
      true_and, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hij, Finset.sum_eq_zero]
      intro k _
      have : ¬(i = k ∧ j = k) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [this]
  · have hslice : (WithLp.toLp 2 fun p =>
        (EuclideanSpace.single
          (⟨lam, (⟨0, irrepDim_pos lam⟩, ⟨0, irrepDim_pos lam⟩)⟩ : QFTIndex n) (1 : ℂ)).ofLp
          ⟨lam', p⟩) =
        (0 : EuclideanSpace ℂ (Fin (irrepDim lam') × Fin (irrepDim lam'))) := by
      ext p
      have hne : (⟨lam', p⟩ : QFTIndex n) ≠
          ⟨lam, (⟨0, irrepDim_pos lam⟩, ⟨0, irrepDim_pos lam⟩)⟩ := fun h =>
        hlam (congrArg Sigma.fst h)
      simp [EuclideanSpace.single, hne]
    rw [hslice, map_zero]
    simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (⟨lam', (i, j)⟩ : QFTIndex n) ≠ ⟨lam, (k, k)⟩ := fun h =>
      hlam (congrArg Sigma.fst h)
    simp [hne]

/-- **Disentangling `|θ_g⟩` (`main.tex:715-719`)**:
`𝒰⁻¹ |θ_g⟩ = ∑_{λ ⊢ n} (χ_λ(g) / √|E_g|) |λ, 0, 0⟩`. -/
theorem disentangleUnitary_symm_thetaRowState {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (disentangleUnitary n).symm (thetaRowState g) =
      ∑ lam : n.Partition,
        (((Real.sqrt (centralizerSize g : ℝ) : ℝ) : ℂ)⁻¹ * (TauCeti.spechtChar lam g : ℂ)) •
          EuclideanSpace.single
            (⟨lam, (⟨0, irrepDim_pos lam⟩, ⟨0, irrepDim_pos lam⟩)⟩ : QFTIndex n) 1 := by
  rw [LinearIsometryEquiv.symm_apply_eq, map_sum]
  ext ⟨lam, ⟨i, j⟩⟩
  rw [thetaRowState_apply]
  simp only [map_smul, disentangleUnitary_apply_zero, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single lam]
  · by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one]
        rw [Real.sqrt_mul (Nat.cast_nonneg (centralizerSize g)) (irrepDim lam : ℝ),
          Complex.ofReal_mul, mul_inv]
        ring
      · intro k _ hne
        have hne' : (⟨lam, (i, i)⟩ : QFTIndex n) ≠ ⟨lam, (k, k)⟩ := fun h => by
          cases h; exact hne rfl
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hij, Finset.sum_eq_zero, mul_zero]
      intro k _
      have hne' : (⟨lam, (i, j)⟩ : QFTIndex n) ≠ ⟨lam, (k, k)⟩ := fun h => by
        cases h; exact hij rfl
      simp [hne']
  · intro lam' _ hne
    rw [Finset.sum_eq_zero, mul_zero]
    intro k _
    have hne' : (⟨lam, (i, j)⟩ : QFTIndex n) ≠ ⟨lam', (k, k)⟩ := fun h =>
      hne (congrArg Sigma.fst h).symm
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The normalized row-sampling state `|ω_g⟩ = |E_g|^{-1/2} ∑_{λ ⊢ n} χ_λ(g) |λ⟩` obtained by
tracing out the second register of `𝒰⁻¹ |θ_g⟩` (`main.tex:717-719`). -/
noncomputable def omegaRowState {n : ℕ} (g : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ n.Partition :=
  WithLp.toLp 2 fun lam =>
    ((Real.sqrt (centralizerSize g : ℝ) : ℝ) : ℂ)⁻¹ * (TauCeti.spechtChar lam g : ℂ)

theorem omegaRowState_apply {n : ℕ} (g : Equiv.Perm (Fin n)) (lam : n.Partition) :
    (omegaRowState g).ofLp lam =
      ((Real.sqrt (centralizerSize g : ℝ) : ℝ) : ℂ)⁻¹ * (TauCeti.spechtChar lam g : ℂ) := by rfl

theorem norm_omegaRowState {n : ℕ} (g : Equiv.Perm (Fin n)) : ‖omegaRowState g‖ = 1 := by
  have hcent_pos : (0 : ℝ) < (centralizerSize g : ℝ) :=
    Nat.cast_pos.mpr (centralizerSize_pos g)
  have hsq : ‖omegaRowState g‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ lam : n.Partition,
        ‖(omegaRowState g).ofLp lam‖ ^ 2 =
          (TauCeti.spechtChar lam g : ℝ) ^ 2 / (centralizerSize g : ℝ) := by
      intro lam
      rw [omegaRowState_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hcent_pos.le,
        Complex.norm_intCast, sq_abs, div_eq_inv_mul]
    simp_rw [hterm, ← Finset.sum_div]
    have hsum : (∑ lam : n.Partition, (TauCeti.spechtChar lam g : ℝ) ^ 2) =
        (centralizerSize g : ℝ) := by
      have h1 := norm_sq_psiState_eq_sum_sq_spechtChar g
      have h2 := norm_sq_psiState_eq_centralizerSize g
      linarith
    rw [hsum, div_self hcent_pos.ne']
  have hnn : 0 ≤ ‖omegaRowState g‖ := norm_nonneg _
  nlinarith

/-- **Normalized `|ψ_g⟩` match (`main.tex:721`)**: under the bit-string encoding `λ ↦ x_{λ+τ}`,
the amplitudes of `|ω_g⟩` coincide exactly with `|ψ_g⟩ / ‖ψ_g‖`. -/
theorem omegaRowState_eq_normalized_psiState {n : ℕ} (g : Equiv.Perm (Fin n))
    (lam : n.Partition) :
    (omegaRowState g).ofLp lam =
      ((‖psiState g‖ : ℝ) : ℂ)⁻¹ * (psiState g).ofLp (betaBitString lam) := by
  have hnorm : ‖psiState g‖ = Real.sqrt (centralizerSize g : ℝ) := by
    have hsq := norm_sq_psiState_eq_centralizerSize g
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [omegaRowState_apply, psiState_betaBitString_eq_spechtChar, hnorm]

/-- **Eq. `eq:rowsamp` (`main.tex:726`)**: measuring `|ω_g⟩` in the standard basis samples
`λ ⊢ n` with probability `P_g(λ) = χ_λ(g)² / |E_g|`. -/
theorem rowSampling_prob_eq_norm_sq {n : ℕ} (g : Equiv.Perm (Fin n)) (lam : n.Partition) :
    ‖(omegaRowState g).ofLp lam‖ ^ 2 = (rowSamplingPMF g lam).toReal := by
  have hcent_pos : (0 : ℝ) < (centralizerSize g : ℝ) :=
    Nat.cast_pos.mpr (centralizerSize_pos g)
  rw [omegaRowState_apply, rowSamplingPMF_apply_toReal, norm_mul, mul_pow, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hcent_pos.le, Complex.norm_intCast, sq_abs, div_eq_inv_mul]

/-! ### Part 5: Column sampling (`|θ_λ⟩`, `|ω_λ⟩`, `Eq. eq:colsamp`) -/

/-- The initial state `|θ_λ⟩ = d_λ^{-1/2} ∑_{i} |λ, i, i⟩` (`main.tex:735`). -/
noncomputable def thetaColState {n : ℕ} (lam : n.Partition) :
    EuclideanSpace ℂ (QFTIndex n) :=
  ((Real.sqrt (irrepDim lam : ℝ) : ℝ) : ℂ)⁻¹ •
    ∑ i : Fin (irrepDim lam), EuclideanSpace.single (⟨lam, (i, i)⟩ : QFTIndex n) 1

theorem thetaColState_apply {n : ℕ} (lam : n.Partition) (idx : QFTIndex n) :
    (thetaColState lam).ofLp idx =
      if idx.1 = lam ∧ idx.2.1 = idx.2.2 then
        ((Real.sqrt (irrepDim lam : ℝ) : ℝ) : ℂ)⁻¹
      else 0 := by
  rcases idx with ⟨lam', ⟨i, j⟩⟩
  simp only [thetaColState, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  by_cases h : lam' = lam ∧ i = j
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single i]
    · simp
    · intro k _ hne
      have hne' : (⟨lam', (i, i)⟩ : QFTIndex n) ≠ ⟨lam', (k, k)⟩ := fun heq => by
        cases heq; exact hne rfl
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right h, Finset.sum_eq_zero, mul_zero]
    intro k _
    have hne' : (⟨lam', (i, j)⟩ : QFTIndex n) ≠ ⟨lam, (k, k)⟩ := fun heq => by
      cases heq; exact h ⟨rfl, rfl⟩
    simp [hne']

theorem norm_thetaColState {n : ℕ} (lam : n.Partition) : ‖thetaColState lam‖ = 1 := by
  have hd_pos : (0 : ℝ) < (irrepDim lam : ℝ) := Nat.cast_pos.mpr (irrepDim_pos lam)
  have hsq : ‖thetaColState lam‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    rw [Finset.sum_eq_single lam]
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin (irrepDim lam),
          ∑ j : Fin (irrepDim lam), ‖(thetaColState lam).ofLp ⟨lam, (i, j)⟩‖ ^ 2 =
            (irrepDim lam : ℝ)⁻¹ := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [thetaColState_apply, ite_eq_left ⟨rfl, rfl⟩, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hd_pos.le]
        · intro j _ hne
          rw [thetaColState_apply, ite_eq_right (fun hc => hne hc.2.symm)]
          simp
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hd_pos.ne'
    · intro lam' _ hne
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [thetaColState_apply, ite_eq_right (fun hc => hne hc.1)]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnn : 0 ≤ ‖thetaColState lam‖ := norm_nonneg _
  nlinarith

/-- The column-sampling state `|ω_λ⟩ = QFT_n† |θ_λ⟩` (`main.tex:739`). -/
noncomputable def omegaColState {n : ℕ} (lam : n.Partition) :
    EuclideanSpace ℂ (Equiv.Perm (Fin n)) :=
  (symQFT n).symm (thetaColState lam)

/-- **Column-sampling amplitude identity (`main.tex:739`)**:
`|ω_λ⟩ = (n!)^{-1/2} ∑_{g ∈ Sₙ} χ_λ(g) |g⟩`. -/
theorem omegaColState_apply {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    (omegaColState lam).ofLp g =
      ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)⁻¹ * (TauCeti.spechtChar lam g : ℂ) := by
  rw [omegaColState, symQFT_symm_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single lam]
  · rw [Fintype.sum_prod_type]
    have hdiag : ∀ i : Fin (irrepDim lam),
        (∑ j : Fin (irrepDim lam),
            (symQFTMatrix n)ᴴ g ⟨lam, (i, j)⟩ * (thetaColState lam).ofLp ⟨lam, (i, j)⟩) =
          ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)⁻¹ * conj (unitarySpechtMat lam g i i) := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [thetaColState_apply, ite_eq_left ⟨rfl, rfl⟩, Matrix.conjTranspose_apply,
          symQFTMatrix_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hd_pos : (0 : ℝ) < (irrepDim lam : ℝ) := Nat.cast_pos.mpr (irrepDim_pos lam)
        have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        have hreal :
            Real.sqrt ((irrepDim lam : ℝ) / (n.factorial : ℝ)) *
              (Real.sqrt (irrepDim lam : ℝ))⁻¹ =
            (Real.sqrt (n.factorial : ℝ))⁻¹ := by
          rw [Real.sqrt_div hd_pos.le]
          have hd0 : Real.sqrt (irrepDim lam : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
          field_simp
        have hc := congrArg (fun r : ℝ => (r : ℂ)) hreal
        push_cast at hc
        calc
          ((Real.sqrt ((irrepDim lam : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
              conj (unitarySpechtMat lam g i i) *
              ((Real.sqrt (irrepDim lam : ℝ) : ℝ) : ℂ)⁻¹
            = (((Real.sqrt ((irrepDim lam : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt (irrepDim lam : ℝ) : ℝ) : ℂ)⁻¹) *
              conj (unitarySpechtMat lam g i i) := by ring
          _ = ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)⁻¹ * conj (unitarySpechtMat lam g i i) := by
              rw [hc]
      · intro j _ hne
        rw [thetaColState_apply, ite_eq_right (fun hc => hne hc.2.symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag, ← Finset.mul_sum, ← map_sum]
    have htr : (∑ i : Fin (irrepDim lam), unitarySpechtMat lam g i i) =
        (TauCeti.spechtChar lam g : ℂ) := by
      simpa [Matrix.trace, Matrix.diag] using trace_unitarySpechtMat_eq_spechtChar lam g
    rw [htr, map_intCast]
  · intro lam' _ hne
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [thetaColState_apply, ite_eq_right (fun hc => hne hc.1), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem norm_omegaColState {n : ℕ} (lam : n.Partition) : ‖omegaColState lam‖ = 1 := by
  rw [omegaColState, LinearIsometryEquiv.norm_map, norm_thetaColState]

/-- **Eq. `eq:colsamp` (`main.tex:745`)**: measuring `|ω_λ⟩` in the standard basis samples
`g ∈ Sₙ` with probability `P_λ(g) = χ_λ(g)² / n!`. -/
theorem colSampling_prob_eq_norm_sq {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    ‖(omegaColState lam).ofLp g‖ ^ 2 = (colSamplingPMF lam g).toReal := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [omegaColState_apply, colSamplingPMF_apply_toReal, norm_mul, mul_pow, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hfac_pos.le, Complex.norm_intCast, sq_abs, div_eq_inv_mul]

end Papers.arxiv_2501_12579
