module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ladecký, Ivana Pultarová, François
   Bignonnet, Indre Jödicke, Jan Zeman, Lars Pastewka, "Jacobi-accelerated FFT-based solver for
   smooth high-contrast data", arXiv:2508.02613, https://arxiv.org/abs/2508.02613. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02613.ElasticityFormulation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.BlockCirculantSpectral
public import PaperLib.Analysis.Fourier.DiscreteTorus
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Left vs. Symmetric Preconditioning and Discrete Green's Operator via FFT

Formalization of general left-vs-symmetric preconditioning equivalence
(`\label{eq:prec_lin_system_general}`, Footnote 2) and the discrete Green's operator
preconditioner from Ladecký et al., arXiv:2508.02613 (`Ladecky_et_al_arxiv.tex`), using
standard Lean axioms.

## Main declarations

- **Left vs. symmetric preconditioning** (Footnote 2):
  `isSymm_cfcSqrt`, `isUnit_cfcSqrt_of_posDef`, `posDef_cfcSqrt`, `leftPrecond_iff_symmPrecond`,
  `isSymm_symmPrecond`, `invPrecond_iff_pcgPrecondMatrix`, `isSymm_pcgPrecondMatrix`,
  `posSemidef_pcgPrecondMatrix`, `psdPrecond_of_split`.
- **Green preconditioner, discrete torus DFT, and block-circulant FFT**:
  `greenOp`, `isSymm_greenOp`, `posSemidef_greenOp`, `mul_greenOp_comm`, `ker_greenOp_eq_ker`,
  `greenOp_mulVec_Kref_eq_self_of_orthog`, `Kref_mulVec_greenOp_eq_self_of_orthog`, `TorusGrid`,
  `IsPeriodicBlockMatrix`, `torusAddChar`, `torusAddCharEquiv`,
  `dft_torusAddChar_const_eq_piDFT`, `finOneTorusEquiv`,
  `isPeriodicBlockMatrix_finOne_iff_blockRowCirculant`,
  `blockRowCirculant_eq_isPeriodicBlockMatrix`,
  `alg1ImpulseKernel`, `alg1FourierBlock`, `alg1FourierGreen`, `alg1GreenApply`,
  `isPeriodicBlockMatrix_dft_diagonalize`, `isHermitian_alg1FourierBlock`,
  `posSemidef_alg1FourierBlock`, `alg1FourierBlock_zero_eq_zero`,
  `isUnit_alg1FourierBlock_of_ne_zero`, `posDef_alg1FourierBlock_of_ne_zero`,
  `alg1GreenApply_eq_greenOp_mulVec`, `finOne_periodicBlockMatrix_blockCirculantDFT`.

## Source correspondence

- `Ladecky_et_al_arxiv.tex:469-473` (`\label{eq:prec_lin_system_general}`, Footnote 2):
  `leftPrecond_iff_symmPrecond`, `isSymm_symmPrecond`, `invPrecond_iff_pcgPrecondMatrix`,
  `isSymm_pcgPrecondMatrix`, `posSemidef_pcgPrecondMatrix`, `psdPrecond_of_split`.
- `Ladecky_et_al_arxiv.tex:485-554`: `greenOp`, `alg1ImpulseKernel`,
  `alg1FourierBlock`, `alg1FourierGreen`, `alg1GreenApply`, `alg1GreenApply_eq_greenOp_mulVec`,
  `finOne_periodicBlockMatrix_blockCirculantDFT`.
-/

public section

namespace Papers.arxiv_2508_02613

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-! ### 1. Left vs Symmetric Preconditioning -/

section LeftAndSymmPrecond

section WithoutDecidable
variable {ι : Type*} [Fintype ι]

/-- Symmetry of the matrix square root `CFC.sqrt M` for any real square matrix `M`. -/
theorem isSymm_cfcSqrt (M : Matrix ι ι ℝ) :
    let _ := Classical.decEq ι
    (CFC.sqrt M).IsSymm := by
  let _ := Classical.decEq ι
  have hh : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian
  exact Matrix.isHermitian_iff_isSymm.1 hh

/-- Positive definiteness of the matrix square root `CFC.sqrt M` when `M` is SPD. -/
theorem posDef_cfcSqrt {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    let _ := Classical.decEq ι
    (CFC.sqrt M).PosDef := by
  let _ := Classical.decEq ι
  refine Matrix.posDef_iff_posSemidef_and_mulVec_injective.2 ⟨?_, ?_⟩
  · exact Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)
  · have hdet : (CFC.sqrt M).det ≠ 0 := by
      have hsq := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg)
      rw [Matrix.det_mul] at hsq
      intro h0
      rw [h0, mul_zero] at hsq
      exact hM.det_pos.ne hsq
    exact Matrix.mulVec_injective_iff_isUnit.2
      ((CFC.sqrt M).isUnit_iff_isUnit_det.2 hdet.isUnit)

/-- Split-preconditioned implication for a general PSD inverse preconditioner `G`:
`(G¹/² K G¹/²) *ᵥ z = G¹/² *ᵥ f` implies `G *ᵥ (K *ᵥ (G¹/² *ᵥ z)) = G *ᵥ f`. -/
theorem psdPrecond_of_split (K : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : G.PosSemidef)
    {z f : ι → ℝ} :
    let _ := Classical.decEq ι
    (CFC.sqrt G * K * CFC.sqrt G) *ᵥ z = CFC.sqrt G *ᵥ f →
    G *ᵥ (K *ᵥ (CFC.sqrt G *ᵥ z)) = G *ᵥ f := by
  intro _ hz
  have hsq : CFC.sqrt G * CFC.sqrt G = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  calc G *ᵥ (K *ᵥ (CFC.sqrt G *ᵥ z))
      = (CFC.sqrt G * CFC.sqrt G) *ᵥ (K *ᵥ (CFC.sqrt G *ᵥ z)) := by rw [hsq]
    _ = CFC.sqrt G *ᵥ ((CFC.sqrt G * K * CFC.sqrt G) *ᵥ z) := by
        simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = CFC.sqrt G *ᵥ (CFC.sqrt G *ᵥ f) := by rw [hz]
    _ = G *ᵥ f := by rw [Matrix.mulVec_mulVec, hsq]

end WithoutDecidable

section WithDecidable
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Invertibility of the matrix square root `CFC.sqrt M` when `M` is SPD. -/
theorem isUnit_cfcSqrt_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    IsUnit (CFC.sqrt M) := by
  have hdet : (CFC.sqrt M).det ≠ 0 := by
    have hsq := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg)
    rw [Matrix.det_mul] at hsq
    intro h0
    rw [h0, mul_zero] at hsq
    exact hM.det_pos.ne hsq
  exact (CFC.sqrt M).isUnit_iff_isUnit_det.2 hdet.isUnit

/-- Equivalence between left preconditioning `M⁻¹ *ᵥ (K *ᵥ δu) = M⁻¹ *ᵥ f` and symmetric
preconditioning `(M⁻¹/² K M⁻¹/²) *ᵥ (M¹/² *ᵥ δu) = M⁻¹/² *ᵥ f` for SPD `M`. -/
theorem leftPrecond_iff_symmPrecond (K : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (δu f : ι → ℝ) :
    let Mhalf := CFC.sqrt M
    let MinvHalf := (CFC.sqrt M)⁻¹
    M⁻¹ *ᵥ (K *ᵥ δu) = M⁻¹ *ᵥ f ↔
      (MinvHalf * K * MinvHalf) *ᵥ (Mhalf *ᵥ δu) = MinvHalf *ᵥ f := by
  intro Mhalf MinvHalf
  have hS_unit : IsUnit Mhalf := isUnit_cfcSqrt_of_posDef hM
  have hSdet : IsUnit Mhalf.det := Mhalf.isUnit_iff_isUnit_det.1 hS_unit
  have hMinv : M⁻¹ = MinvHalf * MinvHalf := Matrix.inv_eq_right_inv <| by
    rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg,
      show Mhalf * Mhalf * (MinvHalf * MinvHalf) = Mhalf * ((Mhalf * MinvHalf) * MinvHalf) by
        simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv Mhalf hSdet, Matrix.one_mul, Matrix.mul_nonsing_inv Mhalf hSdet]
  have hMinv_unit : IsUnit MinvHalf :=
    MinvHalf.isUnit_iff_isUnit_det.2 (by rw [Matrix.det_nonsing_inv]; exact hSdet.ringInverse)
  have hMinv_inj : Function.Injective MinvHalf.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 hMinv_unit
  have hcancel : MinvHalf *ᵥ (Mhalf *ᵥ δu) = δu := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mhalf hSdet, Matrix.one_mulVec]
  rw [hMinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMinv_inj.eq_iff,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcancel]

/-- Symmetry of `M⁻¹/² * K * M⁻¹/²` whenever `K` is symmetric. -/
theorem isSymm_symmPrecond {K : Matrix ι ι ℝ} (hK : K.IsSymm) (M : Matrix ι ι ℝ) :
    ((CFC.sqrt M)⁻¹ * K * (CFC.sqrt M)⁻¹).IsSymm := by
  have hS : ((CFC.sqrt M)⁻¹).IsSymm := by
    have hh : (CFC.sqrt M).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian
    exact Matrix.isHermitian_iff_isSymm.1 hh.inv
  rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul, hS.eq, hK.eq,
    ← Matrix.mul_assoc]

/-- Equivalence between inverse preconditioning `P *ᵥ (K *ᵥ δu) = P *ᵥ f` and split
preconditioning `K.pcgPrecondMatrix P *ᵥ ((CFC.sqrt P)⁻¹ *ᵥ δu) = CFC.sqrt P *ᵥ f`. -/
theorem invPrecond_iff_pcgPrecondMatrix (K : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (δu f : ι → ℝ) :
    P *ᵥ (K *ᵥ δu) = P *ᵥ f ↔
      K.pcgPrecondMatrix P *ᵥ ((CFC.sqrt P)⁻¹ *ᵥ δu) = CFC.sqrt P *ᵥ f := by
  have hS_unit : IsUnit (CFC.sqrt P) := isUnit_cfcSqrt_of_posDef hP
  have hSdet : IsUnit (CFC.sqrt P).det := (CFC.sqrt P).isUnit_iff_isUnit_det.1 hS_unit
  have hS_inj : Function.Injective (CFC.sqrt P).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 hS_unit
  have hPeq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hcancel : CFC.sqrt P *ᵥ ((CFC.sqrt P)⁻¹ *ᵥ δu) = δu := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (CFC.sqrt P) hSdet, Matrix.one_mulVec]
  calc P *ᵥ (K *ᵥ δu) = P *ᵥ f
      ↔ (CFC.sqrt P * CFC.sqrt P) *ᵥ (K *ᵥ δu) = (CFC.sqrt P * CFC.sqrt P) *ᵥ f := by
        rw [hPeq]
    _ ↔ CFC.sqrt P *ᵥ (CFC.sqrt P *ᵥ (K *ᵥ δu)) = CFC.sqrt P *ᵥ (CFC.sqrt P *ᵥ f) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ ↔ CFC.sqrt P *ᵥ (K *ᵥ δu) = CFC.sqrt P *ᵥ f := hS_inj.eq_iff
    _ ↔ K.pcgPrecondMatrix P *ᵥ ((CFC.sqrt P)⁻¹ *ᵥ δu) = CFC.sqrt P *ᵥ f := by
        rw [Matrix.pcgPrecondMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hcancel]

/-- Symmetry of the split-preconditioned matrix `K.pcgPrecondMatrix P` when `K` is symmetric. -/
theorem isSymm_pcgPrecondMatrix {K : Matrix ι ι ℝ} (hK : K.IsSymm) (P : Matrix ι ι ℝ) :
    (K.pcgPrecondMatrix P).IsSymm := by
  have hS := isSymm_cfcSqrt P
  rw [Matrix.IsSymm, Matrix.pcgPrecondMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    hS.eq, hK.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `K.pcgPrecondMatrix P` when `K` is positive semidefinite. -/
theorem posSemidef_pcgPrecondMatrix {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (P : Matrix ι ι ℝ) :
    (K.pcgPrecondMatrix P).PosSemidef := by
  rw [Matrix.pcgPrecondMatrix_def]
  have hS : (CFC.sqrt P)ᴴ = CFC.sqrt P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_cfcSqrt P).eq]
  simpa only [hS] using hK.mul_mul_conjTranspose_same (CFC.sqrt P)

end WithDecidable

end LeftAndSymmPrecond

/-! ### 2. Green Preconditioner, Discrete Torus DFT, and Block-Circulant FFT -/

section GreenOperator

variable {ι : Type*} [Fintype ι]

/-- Discrete Green's operator `G = Kref⁺`, defined as the Moore–Penrose pseudoinverse of the
reference stiffness matrix `Kref`. -/
noncomputable def greenOp (Kref : Matrix ι ι ℝ) : Matrix ι ι ℝ := Kref.pinv

theorem greenOp_def (Kref : Matrix ι ι ℝ) : greenOp Kref = Kref.pinv := by
  unfold greenOp; rfl

/-- `greenOp Kref` is the Moore–Penrose generalized inverse of `Kref`. -/
theorem greenOp_isMoorePenrose (Kref : Matrix ι ι ℝ) :
    Matrix.IsMoorePenroseInverse Kref (greenOp Kref) :=
  Matrix.isMoorePenroseInverse_pinv Kref

/-- Symmetry of `greenOp Kref` when `Kref` is symmetric. -/
theorem isSymm_greenOp {Kref : Matrix ι ι ℝ} (hK : Kref.IsSymm) : (greenOp Kref).IsSymm := by
  rw [Matrix.IsSymm, greenOp_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.pinv_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hK.eq]

/-- Positive semidefiniteness of `greenOp Kref` when `Kref` is positive semidefinite. -/
theorem posSemidef_greenOp {Kref : Matrix ι ι ℝ} (hK : Kref.PosSemidef) :
    (greenOp Kref).PosSemidef := by
  have hKs : Kref.IsSymm := Matrix.isHermitian_iff_isSymm.1 hK.isHermitian
  have hGs : (greenOp Kref)ᴴ = greenOp Kref := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_greenOp hKs).eq]
  have hfac : (greenOp Kref)ᴴ * Kref * greenOp Kref = greenOp Kref := by
    rw [hGs, greenOp_def, Matrix.pinv_mul_self_mul_pinv]
  rw [← hfac]
  exact hK.conjTranspose_mul_mul_same (greenOp Kref)

/-- Commutation `Kref * greenOp Kref = greenOp Kref * Kref` for symmetric `Kref`. -/
theorem mul_greenOp_comm {Kref : Matrix ι ι ℝ} (hK : Kref.IsSymm) :
    Kref * greenOp Kref = greenOp Kref * Kref := by
  have hh := (Matrix.isHermitian_mul_pinv Kref).eq
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← greenOp_def,
    (isSymm_greenOp hK).eq, hK.eq] at hh
  exact hh.symm

/-- Kernel equivalence `greenOp Kref *ᵥ v = 0 ↔ Kref *ᵥ v = 0` for symmetric `Kref`. -/
theorem ker_greenOp_eq_ker {Kref : Matrix ι ι ℝ} (hK : Kref.IsSymm) (v : ι → ℝ) :
    greenOp Kref *ᵥ v = 0 ↔ Kref *ᵥ v = 0 := by
  constructor
  · intro hv
    have h1 : Kref = Kref * Kref * greenOp Kref := by
      calc Kref = Kref * greenOp Kref * Kref := (Matrix.mul_pinv_mul_self Kref).symm
        _ = Kref * (greenOp Kref * Kref) := Matrix.mul_assoc _ _ _
        _ = Kref * (Kref * greenOp Kref) := by rw [mul_greenOp_comm hK]
        _ = Kref * Kref * greenOp Kref := (Matrix.mul_assoc _ _ _).symm
    rw [h1, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  · intro hv
    have h2 : greenOp Kref = greenOp Kref * greenOp Kref * Kref := by
      calc greenOp Kref = greenOp Kref * Kref * greenOp Kref :=
            (Matrix.pinv_mul_self_mul_pinv Kref).symm
        _ = greenOp Kref * (Kref * greenOp Kref) := Matrix.mul_assoc _ _ _
        _ = greenOp Kref * (greenOp Kref * Kref) := by rw [mul_greenOp_comm hK]
        _ = greenOp Kref * greenOp Kref * Kref := (Matrix.mul_assoc _ _ _).symm
    rw [h2, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- On vectors orthogonal to `ker Kref`, `greenOp Kref *ᵥ (Kref *ᵥ u) = u`. -/
theorem greenOp_mulVec_Kref_eq_self_of_orthog {Kref : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∀ z, Kref *ᵥ z = 0 → z ⬝ᵥ u = 0) :
    greenOp Kref *ᵥ (Kref *ᵥ u) = u := by
  let r : ι → ℝ := u - greenOp Kref *ᵥ (Kref *ᵥ u)
  have hKr : Kref *ᵥ r = 0 := by
    dsimp [r]
    rw [Matrix.mulVec_sub, greenOp_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_pinv_mul_self, sub_self]
  have hru : r ⬝ᵥ u = 0 := hu r hKr
  have hrGK : r ⬝ᵥ (greenOp Kref *ᵥ (Kref *ᵥ u)) = 0 := by
    have hsym : (greenOp Kref * Kref)ᵀ = greenOp Kref * Kref := by
      rw [greenOp_def]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isHermitian_pinv_mul Kref).eq
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym,
      ← Matrix.mulVec_mulVec, hKr, Matrix.mulVec_zero, zero_dotProduct]
  have hrr : r ⬝ᵥ r = 0 := by
    calc r ⬝ᵥ r = r ⬝ᵥ u - r ⬝ᵥ (greenOp Kref *ᵥ (Kref *ᵥ u)) := dotProduct_sub r _ _
      _ = 0 := by rw [hru, hrGK, sub_zero]
  have hr0 : r = 0 := dotProduct_self_eq_zero.1 hrr
  exact (sub_eq_zero.1 hr0).symm

/-- For symmetric `Kref` and `f ⊥ ker Kref`, `Kref *ᵥ (greenOp Kref *ᵥ f) = f`. -/
theorem Kref_mulVec_greenOp_eq_self_of_orthog {Kref : Matrix ι ι ℝ} (hK : Kref.IsSymm)
    {f : ι → ℝ} (hf : ∀ z, Kref *ᵥ z = 0 → z ⬝ᵥ f = 0) :
    Kref *ᵥ (greenOp Kref *ᵥ f) = f := by
  rw [Matrix.mulVec_mulVec, mul_greenOp_comm hK, ← Matrix.mulVec_mulVec]
  exact greenOp_mulVec_Kref_eq_self_of_orthog hf

end GreenOperator

section DiscreteTorusFourier

/-- Regular `d`-dimensional periodic nodal grid `∏ α, ℤ / (N α) ℤ`. -/
abbrev TorusGrid {d : ℕ} (N : Fin d → ℕ) := (α : Fin d) → ZMod (N α)

/-- A block matrix on `Fin d × TorusGrid N` is periodic block-shift invariant if each block
`(α, p), (β, q)` depends only on `(α, 0)` and `(β, q - p)`. -/
def IsPeriodicBlockMatrix {d : ℕ} (N : Fin d → ℕ)
    (A : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ) : Prop :=
  ∀ α β p q, A (α, p) (β, q) = A (α, 0) (β, q - p)

theorem isPeriodicBlockMatrix_def {d : ℕ} (N : Fin d → ℕ)
    (A : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ) :
    IsPeriodicBlockMatrix N A = ∀ α β p q, A (α, p) (β, q) = A (α, 0) (β, q - p) := by
  unfold IsPeriodicBlockMatrix; rfl

@[simp, grind =]
theorem isPeriodicBlockMatrix_iff {d : ℕ} (N : Fin d → ℕ)
    (A : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ) :
    IsPeriodicBlockMatrix N A ↔ ∀ α β p q, A (α, p) (β, q) = A (α, 0) (β, q - p) := by
  unfold IsPeriodicBlockMatrix; exact Iff.rfl

/-- Additive character on `TorusGrid N` associated to frequency `ξ : TorusGrid N`. -/
noncomputable def torusAddChar {d : ℕ} (N : Fin d → ℕ) [∀ α, NeZero (N α)]
    (ξ : TorusGrid N) : AddChar (TorusGrid N) ℂ where
  toFun p := ∏ α : Fin d, ZMod.stdAddChar (ξ α * p α)
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by
    simp only [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem torusAddChar_def {d : ℕ} (N : Fin d → ℕ) [∀ α, NeZero (N α)] (ξ : TorusGrid N) :
    (torusAddChar N ξ : TorusGrid N → ℂ) =
      fun p ↦ ∏ α : Fin d, ZMod.stdAddChar (ξ α * p α) := by
  unfold torusAddChar; rfl

@[simp, grind =]
theorem torusAddChar_apply {d : ℕ} (N : Fin d → ℕ) [∀ α, NeZero (N α)]
    (ξ p : TorusGrid N) :
    torusAddChar N ξ p = ∏ α : Fin d, ZMod.stdAddChar (ξ α * p α) := by
  unfold torusAddChar; rfl

private lemma torusAddChar_zero_left {d : ℕ} (N : Fin d → ℕ) [∀ α, NeZero (N α)] :
    torusAddChar N 0 = 0 := by ext p; simp

private lemma torusAddChar_add_left {d : ℕ} (N : Fin d → ℕ) [∀ α, NeZero (N α)]
    (ξ₁ ξ₂ : TorusGrid N) :
    torusAddChar N (ξ₁ + ξ₂) = torusAddChar N ξ₁ + torusAddChar N ξ₂ := by
  ext p
  simp only [AddChar.add_apply, torusAddChar_apply, Pi.add_apply, add_mul,
    AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

private lemma torusAddChar_injective {d : ℕ} (N : Fin d → ℕ) [∀ α, NeZero (N α)] :
    Function.Injective (torusAddChar N) := by
  classical
  intro ξ₁ ξ₂ h
  ext α
  let eα : TorusGrid N := Pi.single (M := fun β ↦ ZMod (N β)) α (1 : ZMod (N α))
  have hα := DFunLike.congr_fun h eα
  simp only [torusAddChar_apply] at hα
  have hev : ∀ ξ : TorusGrid N,
      (∏ β : Fin d, (ZMod.stdAddChar (ξ β * eα β) : ℂ)) =
        ZMod.stdAddChar (ξ α) := fun ξ ↦ by
    rw [Finset.prod_eq_single α]
    · dsimp [eα]; simp
    · intro β _ hβα
      have h0 : eα β = 0 := Pi.single_eq_of_ne (M := fun γ ↦ ZMod (N γ)) hβα (1 : ZMod (N α))
      rw [h0, mul_zero, AddChar.map_zero_eq_one]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  rw [hev ξ₁, hev ξ₂] at hα
  exact ZMod.injective_stdAddChar hα

private noncomputable def torusAddCharHom {d : ℕ} (N : Fin d → ℕ) [∀ α, NeZero (N α)] :
    TorusGrid N →+ AddChar (TorusGrid N) ℂ where
  toFun := torusAddChar N
  map_zero' := torusAddChar_zero_left N
  map_add' := torusAddChar_add_left N

/-- Explicit Pontryagin self-duality isomorphism `TorusGrid N ≃+ AddChar (TorusGrid N) ℂ`. -/
noncomputable def torusAddCharEquiv {d : ℕ} (N : Fin d → ℕ) [∀ α, NeZero (N α)] :
    TorusGrid N ≃+ AddChar (TorusGrid N) ℂ :=
  AddEquiv.ofBijective (torusAddCharHom N) <| by
    classical
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨torusAddChar_injective N, AddChar.card_eq.symm⟩

theorem torusAddCharEquiv_def {d : ℕ} (N : Fin d → ℕ) [∀ α, NeZero (N α)] :
    (torusAddCharEquiv N : TorusGrid N → AddChar (TorusGrid N) ℂ) = torusAddChar N := by
  ext ξ p; unfold torusAddCharEquiv torusAddCharHom; rfl

@[simp, grind =]
theorem torusAddCharEquiv_apply {d : ℕ} (N : Fin d → ℕ) [∀ α, NeZero (N α)]
    (ξ : TorusGrid N) : torusAddCharEquiv N ξ = torusAddChar N ξ := by
  unfold torusAddCharEquiv torusAddCharHom; rfl

/-- On a uniform grid `N = fun _ ↦ n`, `AddChar.dft` at `torusAddChar` matches `ZMod.piDFT`. -/
theorem dft_torusAddChar_const_eq_piDFT {d n : ℕ} [NeZero n]
    (f : TorusGrid (fun _ : Fin d ↦ n) → ℂ) (ξ : TorusGrid (fun _ : Fin d ↦ n)) :
    AddChar.dft f (torusAddCharEquiv (fun _ : Fin d ↦ n) ξ) = ZMod.piDFT f ξ := by
  have hchar : torusAddChar (fun _ : Fin d ↦ n) ξ = ZMod.piAddChar n ξ := by
    ext p
    rw [torusAddChar_apply, ZMod.piAddChar_apply, dotProduct]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, Finset.prod_insert ha, ih]
  rw [torusAddCharEquiv_apply, hchar, ZMod.piDFT_def]

/-- Index reindexing equivalence between `Fin 1 × TorusGrid (fun _ ↦ n)` and `Fin n × Fin 1`. -/
def finOneTorusEquiv (n : ℕ) [NeZero n] :
    Fin 1 × TorusGrid (fun _ : Fin 1 ↦ n) ≃ Fin n × Fin 1 where
  toFun p := ((ZMod.finEquiv n).symm (p.2 0), p.1)
  invFun q := (q.2, fun _ ↦ ZMod.finEquiv n q.1)
  left_inv p := Prod.ext rfl (funext fun x ↦ by
    simp only [RingEquiv.apply_symm_apply]; exact congrArg p.2 (Fin.eq_zero x).symm)
  right_inv q := Prod.ext (RingEquiv.symm_apply_apply _ _) rfl

@[simp]
theorem finOneTorusEquiv_apply {n : ℕ} [NeZero n]
    (p : Fin 1 × TorusGrid (fun _ : Fin 1 ↦ n)) :
    finOneTorusEquiv n p = ((ZMod.finEquiv n).symm (p.2 0), p.1) := by
  unfold finOneTorusEquiv; rfl

@[simp]
theorem finOneTorusEquiv_symm_apply {n : ℕ} [NeZero n] (q : Fin n × Fin 1) :
    (finOneTorusEquiv n).symm q = (q.2, fun _ ↦ ZMod.finEquiv n q.1) := by
  unfold finOneTorusEquiv; rfl

/-- In `d = 1`, `IsPeriodicBlockMatrix` holds iff reindexing by `finOneTorusEquiv n` gives a
`Matrix.blockRowCirculant` matrix. -/
theorem isPeriodicBlockMatrix_finOne_iff_blockRowCirculant {n : ℕ} [NeZero n]
    (A : Matrix (Fin 1 × TorusGrid (fun _ : Fin 1 ↦ n))
      (Fin 1 × TorusGrid (fun _ : Fin 1 ↦ n)) ℝ) :
    IsPeriodicBlockMatrix (fun _ : Fin 1 ↦ n) A ↔
      ∃ b : Fin n → Matrix (Fin 1) (Fin 1) ℝ,
        A.reindex (finOneTorusEquiv n) (finOneTorusEquiv n) = Matrix.blockRowCirculant b := by
  constructor
  · intro hA
    refine ⟨fun k ↦ Matrix.of fun α β ↦ A (α, 0) (β, fun _ ↦ ZMod.finEquiv n k), ?_⟩
    ext ⟨i, α⟩ ⟨j, β⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finOneTorusEquiv_symm_apply,
      Matrix.blockRowCirculant_apply, Matrix.of_apply, map_sub]
    rw [hA α β]
    exact congrArg (A (α, 0)) (Prod.ext rfl (funext fun γ ↦ by rw [Fin.eq_zero γ]; rfl))
  · rintro ⟨b, hb⟩ α β p q
    have h1 := congrFun (congrFun hb ((ZMod.finEquiv n).symm (p 0), α))
      ((ZMod.finEquiv n).symm (q 0), β)
    have h2 := congrFun (congrFun hb (0, α)) ((ZMod.finEquiv n).symm ((q - p) 0), β)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finOneTorusEquiv_symm_apply,
      Matrix.blockRowCirculant_apply, RingEquiv.apply_symm_apply, map_zero, map_sub, sub_zero,
      Pi.sub_apply] at h1 h2
    have hp : (fun _ : Fin 1 ↦ p 0) = p := funext fun γ ↦ by rw [Fin.eq_zero γ]
    have hq : (fun _ : Fin 1 ↦ q 0) = q := funext fun γ ↦ by rw [Fin.eq_zero γ]
    have hqp : (fun _ : Fin 1 ↦ q 0 - p 0) = q - p :=
      funext fun γ ↦ by rw [Fin.eq_zero γ]; rfl
    have hzero : (fun _ : Fin 1 ↦ (0 : ZMod n)) = 0 := rfl
    simpa only [hp, hq, hqp, hzero] using h1.trans h2.symm

/-- Any `1`-D `blockRowCirculant b` matrix reindexes back to a `1`-D periodic block matrix. -/
theorem blockRowCirculant_eq_isPeriodicBlockMatrix {n : ℕ} [NeZero n]
    (b : Fin n → Matrix (Fin 1) (Fin 1) ℝ) :
    IsPeriodicBlockMatrix (fun _ : Fin 1 ↦ n)
      ((Matrix.blockRowCirculant b).reindex (finOneTorusEquiv n).symm
        (finOneTorusEquiv n).symm) := by
  rw [isPeriodicBlockMatrix_finOne_iff_blockRowCirculant]
  exact ⟨b, by ext ⟨i, α⟩ ⟨j, β⟩; simp⟩

end DiscreteTorusFourier

section Algorithm1Green

variable {d : ℕ} {N : Fin d → ℕ} [∀ α, NeZero (N α)]

/-- Unit impulse response kernel of the reference operator `Kref` in Fourier assembly. -/
def alg1ImpulseKernel (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (p : TorusGrid N) (α β : Fin d) : ℝ :=
  (Kref *ᵥ Pi.single (β, (0 : TorusGrid N)) 1) (α, p)

theorem alg1ImpulseKernel_def (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (p : TorusGrid N) (α β : Fin d) :
    alg1ImpulseKernel Kref p α β = (Kref *ᵥ Pi.single (β, (0 : TorusGrid N)) 1) (α, p) := by
  unfold alg1ImpulseKernel; rfl

@[simp, grind =]
theorem alg1ImpulseKernel_apply (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (p : TorusGrid N) (α β : Fin d) :
    alg1ImpulseKernel Kref p α β = Kref (α, p) (β, 0) := by
  rw [alg1ImpulseKernel_def, Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl

/-- Component-wise DFT of the impulse responses yielding the local `d × d` block at character
`χ`. -/
noncomputable def alg1FourierBlock
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (χ : AddChar (TorusGrid N) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun α β ↦ AddChar.dft (fun x ↦ (alg1ImpulseKernel Kref x α β : ℂ)) χ

theorem alg1FourierBlock_def
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (χ : AddChar (TorusGrid N) ℂ) :
    alg1FourierBlock Kref χ =
      Matrix.of fun α β ↦ AddChar.dft (fun x ↦ (alg1ImpulseKernel Kref x α β : ℂ)) χ := by
  unfold alg1FourierBlock; rfl

@[simp, grind =]
theorem alg1FourierBlock_apply
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (χ : AddChar (TorusGrid N) ℂ) (α β : Fin d) :
    alg1FourierBlock Kref χ α β =
      AddChar.dft (fun x ↦ (alg1ImpulseKernel Kref x α β : ℂ)) χ := by
  unfold alg1FourierBlock; rfl

/-- Fourier-space Green block, setting the zero frequency to `0` and inverting `d × d` blocks
at nonzero frequencies. -/
noncomputable def alg1FourierGreen
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (χ : AddChar (TorusGrid N) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  if χ = 0 then 0 else (alg1FourierBlock Kref χ)⁻¹

theorem alg1FourierGreen_def
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (χ : AddChar (TorusGrid N) ℂ) :
    alg1FourierGreen Kref χ = if χ = 0 then 0 else (alg1FourierBlock Kref χ)⁻¹ := by
  unfold alg1FourierGreen; rfl

@[simp]
theorem alg1FourierGreen_zero (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ) :
    alg1FourierGreen Kref 0 = 0 := by simp [alg1FourierGreen_def]

@[simp]
theorem alg1FourierGreen_of_ne_zero
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    {χ : AddChar (TorusGrid N) ℂ} (hχ : χ ≠ 0) :
    alg1FourierGreen Kref χ = (alg1FourierBlock Kref χ)⁻¹ := by
  simp [alg1FourierGreen_def, hχ]

/-- FFT-based Green preconditioner application `F⁻¹ Ĝ F f`. -/
noncomputable def alg1GreenApply
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (f : Fin d × TorusGrid N → ℂ) : Fin d × TorusGrid N → ℂ :=
  fun (α, p) ↦ AddChar.dftInv
    (fun χ ↦ ∑ β : Fin d, alg1FourierGreen Kref χ α β * AddChar.dft (fun q ↦ f (β, q)) χ) p

theorem alg1GreenApply_def
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (f : Fin d × TorusGrid N → ℂ) :
    alg1GreenApply Kref f = fun (α, p) ↦ AddChar.dftInv (fun χ ↦
      ∑ β : Fin d, alg1FourierGreen Kref χ α β * AddChar.dft (fun q ↦ f (β, q)) χ) p := by
  unfold alg1GreenApply; rfl

@[simp, grind =]
theorem alg1GreenApply_apply
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (f : Fin d × TorusGrid N → ℂ) (α : Fin d) (p : TorusGrid N) :
    alg1GreenApply Kref f (α, p) = AddChar.dftInv
      (fun χ ↦ ∑ β : Fin d, alg1FourierGreen Kref χ α β * AddChar.dft (fun q ↦ f (β, q)) χ)
      p := by
  unfold alg1GreenApply; rfl

private lemma isPeriodicBlockMatrix_mulVec_eq_discreteConv
    {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref) (u : Fin d × TorusGrid N → ℂ)
    (α : Fin d) (p : TorusGrid N) :
    (Kref.map Complex.ofReal *ᵥ u) (α, p) =
      ∑ β : Fin d, AddChar.discreteConv (fun q ↦ u (β, q))
        (fun x ↦ (alg1ImpulseKernel Kref x α β : ℂ)) p := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [AddChar.discreteConv_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hk : Kref (α, p) (β, q) = alg1ImpulseKernel Kref (p - q) α β := by
    rw [alg1ImpulseKernel_apply, hPer α β p q, hPer α β (p - q) 0, zero_sub, neg_sub]
  rw [Matrix.map_apply, hk, mul_comm]

private lemma isPeriodicBlockMatrix_dft_diagonalize_complex
    {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref) (u : Fin d × TorusGrid N → ℂ)
    (χ : AddChar (TorusGrid N) ℂ) (α : Fin d) :
    AddChar.dft (fun p ↦ (Kref.map Complex.ofReal *ᵥ u) (α, p)) χ =
      ∑ β : Fin d, alg1FourierBlock Kref χ α β * AddChar.dft (fun q ↦ u (β, q)) χ := by
  have hfun : (fun p ↦ (Kref.map Complex.ofReal *ᵥ u) (α, p)) =
      ∑ β : Fin d, AddChar.discreteConv (fun q ↦ u (β, q))
        (fun x ↦ (alg1ImpulseKernel Kref x α β : ℂ)) := by
    ext p; simpa using isPeriodicBlockMatrix_mulVec_eq_discreteConv hPer u α p
  rw [hfun, ← AddChar.dftLM_apply, map_sum]
  simp only [Finset.sum_apply, AddChar.dftLM_apply, AddChar.dft_discreteConv_apply,
    alg1FourierBlock_apply, mul_comm]

/-- For a periodic block matrix `Kref`, the DFT block-diagonalizes `Kref *ᵥ u` into local
`d × d` matrix multiplications by `alg1FourierBlock Kref χ`. -/
theorem isPeriodicBlockMatrix_dft_diagonalize
    {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref) (u : Fin d × TorusGrid N → ℝ)
    (χ : AddChar (TorusGrid N) ℂ) (α : Fin d) :
    AddChar.dft (fun p ↦ ((Kref *ᵥ u) (α, p) : ℂ)) χ =
      ∑ β : Fin d, alg1FourierBlock Kref χ α β * AddChar.dft (fun q ↦ (u (β, q) : ℂ)) χ := by
  have hcoe : (fun p ↦ ((Kref *ᵥ u) (α, p) : ℂ)) =
      fun p ↦ (Kref.map Complex.ofReal *ᵥ fun z ↦ (u z : ℂ)) (α, p) := by
    ext p; simp [Matrix.mulVec, dotProduct]
  rw [hcoe]
  exact isPeriodicBlockMatrix_dft_diagonalize_complex hPer (fun z ↦ (u z : ℂ)) χ α

/-- When `Kref` is symmetric and periodic, every Fourier block `alg1FourierBlock Kref χ` is
Hermitian. -/
theorem isHermitian_alg1FourierBlock
    {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref) (hSymm : Kref.IsSymm)
    (χ : AddChar (TorusGrid N) ℂ) : (alg1FourierBlock Kref χ).IsHermitian := by
  ext α β
  simp only [Matrix.conjTranspose_apply, alg1FourierBlock_apply, AddChar.dft_apply, smul_eq_mul,
    star_sum, star_mul', RCLike.star_def, Complex.conj_ofReal]
  rw [← Fintype.sum_equiv (Equiv.neg (TorusGrid N)) _ _ fun x ↦ ?_]
  have hstar : starRingEnd ℂ (χ (- -x)) = χ (-x) := by
    rw [neg_neg, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]
  have hker : alg1ImpulseKernel Kref (-x) β α = alg1ImpulseKernel Kref x α β := by
    rw [alg1ImpulseKernel_apply, alg1ImpulseKernel_apply]
    have hs := hSymm.apply (α, 0) (β, -x)
    change Kref (β, -x) (α, 0) = Kref (α, 0) (β, -x) at hs
    rw [hs, hPer α β 0 (-x), sub_zero, hPer α β x 0, zero_sub]
  rw [Equiv.neg_apply, hstar, hker]

private lemma map_ofReal_mulVec_wave {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref) (χ₀ : AddChar (TorusGrid N) ℂ) (y : Fin d → ℂ) :
    Kref.map Complex.ofReal *ᵥ (fun (β, q) ↦ χ₀ q * y β) =
      fun (α, p) ↦ χ₀ p * (alg1FourierBlock Kref χ₀ *ᵥ y) α := by
  let u : Fin d × TorusGrid N → ℂ := fun (β, q) ↦ χ₀ q * y β
  have hdft_u : ∀ β χ, AddChar.dft (fun q ↦ u (β, q)) χ =
      if χ = χ₀ then (Fintype.card (TorusGrid N) : ℂ) * y β else 0 := fun β χ ↦ by
    rw [AddChar.dft_apply]
    have hsum : (∑ q : TorusGrid N, χ (-q) * (χ₀ q * y β)) =
        (∑ q : TorusGrid N, star (χ q) * χ₀ q) * y β := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, ← RCLike.star_def]; ring
    simp only [u, smul_eq_mul, hsum, AddChar.sum_star_mul_eq_ite]
    split_ifs <;> simp
  ext ⟨α, p⟩
  have hinv := AddChar.dftInv_dft_apply (fun p ↦ (Kref.map Complex.ofReal *ᵥ u) (α, p)) p
  rw [← hinv, AddChar.dftInv_apply, smul_eq_mul]
  have hterm : ∀ χ : AddChar (TorusGrid N) ℂ,
      χ p • AddChar.dft (fun q ↦ (Kref.map Complex.ofReal *ᵥ u) (α, q)) χ =
        if χ = χ₀ then
          (Fintype.card (TorusGrid N) : ℂ) * (χ₀ p * (alg1FourierBlock Kref χ₀ *ᵥ y) α)
        else 0 := fun χ ↦ by
    rw [isPeriodicBlockMatrix_dft_diagonalize_complex hPer u χ α]
    simp_rw [hdft_u]
    by_cases hχ : χ = χ₀
    · subst hχ
      simp only [↓reduceIte, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_; ring
    · simp [hχ]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcard : (Fintype.card (TorusGrid N) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [inv_mul_cancel_left₀ hcard]

private lemma im_star_dotProduct_mulVec_eq_zero {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (x : n → ℂ) : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
  have h1 : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
    calc star (star x ⬝ᵥ (M *ᵥ x))
        = star (M *ᵥ x) ⬝ᵥ x := (star_dotProduct (M *ᵥ x) x).symm
      _ = (star x ᵥ* Mᴴ) ⬝ᵥ x := by rw [star_mulVec]
      _ = star x ⬝ᵥ (Mᴴ *ᵥ x) := (dotProduct_mulVec _ _ _).symm
      _ = star x ⬝ᵥ (M *ᵥ x) := by rw [hM.eq]
  exact Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using h1)

/-- When `Kref` is periodic and PSD, every Fourier block `alg1FourierBlock Kref χ` is PSD. -/
theorem posSemidef_alg1FourierBlock
    {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref) (hK : Kref.PosSemidef)
    (χ : AddChar (TorusGrid N) ℂ) : (alg1FourierBlock Kref χ).PosSemidef := by
  have hSymm : Kref.IsSymm := Matrix.isHermitian_iff_isSymm.1 hK.isHermitian
  have hB_herm : (alg1FourierBlock Kref χ).IsHermitian :=
    isHermitian_alg1FourierBlock hPer hSymm χ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hB_herm fun y ↦
    Complex.nonneg_iff.2 ⟨?_, (im_star_dotProduct_mulVec_eq_zero hB_herm y).symm⟩
  let u : Fin d × TorusGrid N → ℂ := fun (β, q) ↦ χ q * y β
  have hu_nn : 0 ≤ (star u ⬝ᵥ (Kref.map Complex.ofReal *ᵥ u)).re := by
    have hK_c_herm : (Kref.map Complex.ofReal).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
        Complex.conj_ofReal, hSymm.apply j i]
    have hK_c : (Kref.map Complex.ofReal).PosSemidef := by
      have hre : ∀ v : Fin d × TorusGrid N → ℂ,
          (star v ⬝ᵥ (Kref.map Complex.ofReal *ᵥ v)).re =
            (fun i ↦ (v i).re) ⬝ᵥ (Kref *ᵥ (fun i ↦ (v i).re)) +
            (fun i ↦ (v i).im) ⬝ᵥ (Kref *ᵥ (fun i ↦ (v i).im)) := fun v ↦ by
        rw [dotProduct]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum, Pi.star_apply,
          RCLike.star_def, Matrix.map_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero,
          zero_mul, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hK_c_herm fun v ↦
        Complex.nonneg_iff.2 ⟨?_, (im_star_dotProduct_mulVec_eq_zero hK_c_herm v).symm⟩
      rw [hre v]
      exact add_nonneg (by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg _)
        (by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg _)
    exact (RCLike.nonneg_iff.mp (hK_c.dotProduct_mulVec_nonneg u)).1
  have hwave : star u ⬝ᵥ (Kref.map Complex.ofReal *ᵥ u) =
      (Fintype.card (TorusGrid N) : ℂ) * (star y ⬝ᵥ (alg1FourierBlock Kref χ *ᵥ y)) := by
    rw [map_ofReal_mulVec_wave hPer χ y, dotProduct, Fintype.sum_prod_type]
    have hpt : ∀ α p, star (u (α, p)) * (χ p * (alg1FourierBlock Kref χ *ᵥ y) α) =
        star (y α) * (alg1FourierBlock Kref χ *ᵥ y) α := fun α p ↦ by
      have h1 : star (χ p) * χ p = 1 := by
        rw [RCLike.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv,
          ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      calc star (u (α, p)) * (χ p * (alg1FourierBlock Kref χ *ᵥ y) α)
          = (star (χ p) * χ p) * (star (y α) * (alg1FourierBlock Kref χ *ᵥ y) α) := by
            simp only [u, star_mul']; ring
        _ = star (y α) * (alg1FourierBlock Kref χ *ᵥ y) α := by rw [h1, one_mul]
    simp only [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, dotProduct,
      Pi.star_apply]
  rw [hwave] at hu_nn
  have hcard_pos : (0 : ℝ) < Fintype.card (TorusGrid N) := Nat.cast_pos.2 Fintype.card_pos
  have hre_mul : ((Fintype.card (TorusGrid N) : ℂ) *
      (star y ⬝ᵥ (alg1FourierBlock Kref χ *ᵥ y))).re =
      (Fintype.card (TorusGrid N) : ℝ) * (star y ⬝ᵥ (alg1FourierBlock Kref χ *ᵥ y)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rw [hre_mul] at hu_nn
  exact nonneg_of_mul_nonneg_right hu_nn hcard_pos

/-- Under `ker Kref = constTranslation`, the zero-frequency Fourier block vanishes. -/
theorem alg1FourierBlock_zero_eq_zero
    {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref)
    (hKer : ∀ v, Kref *ᵥ v = 0 ↔ ∃ c : Fin d → ℝ, v = constTranslation c) :
    alg1FourierBlock Kref 0 = 0 := by
  classical
  ext α β
  rw [alg1FourierBlock_apply, AddChar.dft_apply_zero, Matrix.zero_apply]
  have hconst : Kref *ᵥ constTranslation (N := TorusGrid N) (Pi.single β 1) = 0 :=
    (hKer _).2 ⟨Pi.single β 1, rfl⟩
  have h0 : ((Kref *ᵥ constTranslation (N := TorusGrid N) (Pi.single β 1)) (α, 0) : ℂ) = 0 := by
    simp [hconst]
  rw [← h0, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hsum_β : ∑ γ : Fin d, ∑ q : TorusGrid N,
      Kref (α, 0) (γ, q) * Pi.single (M := fun _ ↦ ℝ) β (1 : ℝ) γ =
      ∑ q : TorusGrid N, Kref (α, 0) (β, q) := by
    rw [Finset.sum_eq_single β]
    · simp
    · intro γ _ hγβ; simp [Pi.single_eq_of_ne hγβ]
    · intro hmem; exact absurd (Finset.mem_univ β) hmem
  simp only [constTranslation_apply] at hsum_β ⊢
  rw [hsum_β, Complex.ofReal_sum]
  refine Fintype.sum_equiv (Equiv.neg (TorusGrid N)) _ _ fun x ↦ ?_
  rw [Equiv.neg_apply, alg1ImpulseKernel_apply, hPer α β x 0, zero_sub]

/-- Under `ker Kref = constTranslation`, every nonzero-frequency Fourier block is invertible. -/
theorem isUnit_alg1FourierBlock_of_ne_zero
    {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref)
    (hKer : ∀ v, Kref *ᵥ v = 0 ↔ ∃ c : Fin d → ℝ, v = constTranslation c)
    {χ : AddChar (TorusGrid N) ℂ} (hχ : χ ≠ 0) :
    IsUnit (alg1FourierBlock Kref χ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (alg1FourierBlock Kref χ).mulVecLin
  rw [injective_iff_map_eq_zero (alg1FourierBlock Kref χ).mulVecLin]
  intro y hy
  rw [Matrix.mulVecLin_apply] at hy
  have hK0 : Kref.map Complex.ofReal *ᵥ (fun (β, q) ↦ χ q * y β) = 0 := by
    rw [map_ofReal_mulVec_wave hPer χ y, hy]; ext ⟨α, p⟩; simp
  have hRe : Kref *ᵥ (fun (β, q) ↦ (χ q * y β).re) = 0 := by
    ext ⟨α, p⟩
    have h0 := congrArg Complex.re (congrFun hK0 (α, p))
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using h0
  have hIm : Kref *ᵥ (fun (β, q) ↦ (χ q * y β).im) = 0 := by
    ext ⟨α, p⟩
    have h0 := congrArg Complex.im (congrFun hK0 (α, p))
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using h0
  obtain ⟨cRe, hcRe⟩ := (hKer _).1 hRe
  obtain ⟨cIm, hcIm⟩ := (hKer _).1 hIm
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : TorusGrid N, χ q₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (AddChar.ext χ 0 fun q ↦ hall q)
  ext β
  have hq0 : χ q₀ * y β = y β := by
    have h1 : χ q₀ * y β = (cRe β : ℂ) + Complex.I * (cIm β : ℂ) :=
      Complex.ext (by simpa [constTranslation_apply] using congrFun hcRe (β, q₀))
        (by simpa [constTranslation_apply] using congrFun hcIm (β, q₀))
    have h0 : y β = (cRe β : ℂ) + Complex.I * (cIm β : ℂ) := by
      refine Complex.ext ?_ ?_
      · simpa [constTranslation_apply] using congrFun hcRe (β, 0)
      · simpa [constTranslation_apply] using congrFun hcIm (β, 0)
    exact h1.trans h0.symm
  have hmul : (χ q₀ - 1) * y β = 0 := by linear_combination hq0
  exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hq₀)

/-- Under `Kref.PosSemidef` and `ker Kref = constTranslation`, every nonzero-frequency Fourier
block is strictly positive definite. -/
theorem posDef_alg1FourierBlock_of_ne_zero
    {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref) (hK : Kref.PosSemidef)
    (hKer : ∀ v, Kref *ᵥ v = 0 ↔ ∃ c : Fin d → ℝ, v = constTranslation c)
    {χ : AddChar (TorusGrid N) ℂ} (hχ : χ ≠ 0) :
    (alg1FourierBlock Kref χ).PosDef :=
  Matrix.posDef_iff_posSemidef_and_mulVec_injective.2
    ⟨posSemidef_alg1FourierBlock hPer hK χ,
      Matrix.mulVec_injective_iff_isUnit.2 (isUnit_alg1FourierBlock_of_ne_zero hPer hKer hχ)⟩

private lemma dft_alg1GreenApply
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (f : Fin d × TorusGrid N → ℂ) (χ : AddChar (TorusGrid N) ℂ) (α : Fin d) :
    AddChar.dft (fun p ↦ alg1GreenApply Kref f (α, p)) χ =
      ∑ β : Fin d, alg1FourierGreen Kref χ α β * AddChar.dft (fun q ↦ f (β, q)) χ := by
  exact AddChar.dft_dftInv_apply
    (fun ψ ↦ ∑ β : Fin d, alg1FourierGreen Kref ψ α β * AddChar.dft (fun q ↦ f (β, q)) ψ) χ

/-- **Correctness of Algorithm 1**: for a periodic block matrix `Kref` with kernel equal to
`constTranslation`, Fourier inversion of `alg1FourierGreen` matches the exact Moore–Penrose
pseudoinverse `greenOp Kref`. -/
theorem alg1GreenApply_eq_greenOp_mulVec
    {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref)
    (hKer : ∀ v, Kref *ᵥ v = 0 ↔ ∃ c : Fin d → ℝ, v = constTranslation c)
    (f : Fin d × TorusGrid N → ℝ) :
    alg1GreenApply Kref (fun p ↦ (f p : ℂ)) = fun p ↦ ((greenOp Kref *ᵥ f) p : ℂ) := by
  classical
  let Kℂ := Kref.map Complex.ofReal
  let Gmat : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℂ :=
    Matrix.of fun i j ↦ alg1GreenApply Kref (Pi.single j (1 : ℂ)) i
  have hGmat_mulVec : ∀ v : Fin d × TorusGrid N → ℂ, Gmat *ᵥ v = alg1GreenApply Kref v := by
    intro v
    have hlin : ∀ c : ℂ, ∀ u : Fin d × TorusGrid N → ℂ,
        alg1GreenApply Kref (c • u) = c • alg1GreenApply Kref u := fun c u ↦ by
      ext ⟨α, p⟩
      simp only [alg1GreenApply_apply, Pi.smul_apply, AddChar.dftInv_apply, smul_eq_mul]
      have hd : ∀ (β : Fin d) (χ : AddChar (TorusGrid N) ℂ),
          AddChar.dft (fun q ↦ c * u (β, q)) χ = c * AddChar.dft (fun q ↦ u (β, q)) χ :=
        fun β χ ↦ congrFun (AddChar.dft_smul c (fun q ↦ u (β, q))) χ
      rw [← mul_assoc (c : ℂ)]
      simp only [hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      ring
    have hadd : ∀ u₁ u₂ : Fin d × TorusGrid N → ℂ,
        alg1GreenApply Kref (u₁ + u₂) = alg1GreenApply Kref u₁ + alg1GreenApply Kref u₂ := by
      intro u₁ u₂; ext ⟨α, p⟩
      simp only [alg1GreenApply_apply, Pi.add_apply, AddChar.dftInv_apply, smul_eq_mul]
      have hd : ∀ β χ, AddChar.dft (fun q ↦ u₁ (β, q) + u₂ (β, q)) χ =
          AddChar.dft (fun q ↦ u₁ (β, q)) χ + AddChar.dft (fun q ↦ u₂ (β, q)) χ := fun β χ ↦
        congrFun (AddChar.dft_add (fun q ↦ u₁ (β, q)) (fun q ↦ u₂ (β, q))) χ
      simp only [hd, mul_add, Finset.sum_add_distrib]
    have hv : v = ∑ j, v j • Pi.single j (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hmap : alg1GreenApply Kref v = ∑ j, v j • alg1GreenApply Kref (Pi.single j (1 : ℂ)) := by
      conv_lhs => rw [hv]
      induction (Finset.univ : Finset (Fin d × TorusGrid N)) using Finset.induction_on with
      | empty => ext ⟨α, p⟩; simp [alg1GreenApply_apply]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hadd, hlin, ih, Finset.sum_insert ha]
    ext i
    rw [hmap, Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Gmat, mul_comm]
  have hB0 : alg1FourierBlock Kref 0 = 0 := alg1FourierBlock_zero_eq_zero hPer hKer
  have hBunit : ∀ χ ≠ 0, IsUnit (alg1FourierBlock Kref χ) :=
    fun χ hχ ↦ isUnit_alg1FourierBlock_of_ne_zero hPer hKer hχ
  have hblock1 : ∀ χ, alg1FourierBlock Kref χ * alg1FourierGreen Kref χ * alg1FourierBlock Kref χ =
      alg1FourierBlock Kref χ := fun χ ↦ by
    by_cases hχ : χ = 0
    · subst hχ; simp [hB0]
    · have hdet : IsUnit (alg1FourierBlock Kref χ).det :=
        (Matrix.isUnit_iff_isUnit_det _).1 (hBunit χ hχ)
      rw [alg1FourierGreen_of_ne_zero _ hχ, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hblock2 : ∀ χ, alg1FourierGreen Kref χ * alg1FourierBlock Kref χ * alg1FourierGreen Kref χ =
      alg1FourierGreen Kref χ := fun χ ↦ by
    by_cases hχ : χ = 0
    · subst hχ; simp
    · have hdet : IsUnit (alg1FourierBlock Kref χ).det :=
        (Matrix.isUnit_iff_isUnit_det _).1 (hBunit χ hχ)
      rw [alg1FourierGreen_of_ne_zero _ hχ, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hblockKG : ∀ χ, alg1FourierBlock Kref χ * alg1FourierGreen Kref χ =
      if χ = 0 then 0 else (1 : Matrix (Fin d) (Fin d) ℂ) := fun χ ↦ by
    by_cases hχ : χ = 0
    · subst hχ; simp [hB0]
    · have hdet : IsUnit (alg1FourierBlock Kref χ).det :=
        (Matrix.isUnit_iff_isUnit_det _).1 (hBunit χ hχ)
      rw [ite_eq_right hχ, alg1FourierGreen_of_ne_zero _ hχ,
        Matrix.mul_nonsing_inv _ hdet]
  have hblockGK : ∀ χ, alg1FourierGreen Kref χ * alg1FourierBlock Kref χ =
      if χ = 0 then 0 else (1 : Matrix (Fin d) (Fin d) ℂ) := fun χ ↦ by
    by_cases hχ : χ = 0
    · subst hχ; simp
    · have hdet : IsUnit (alg1FourierBlock Kref χ).det :=
        (Matrix.isUnit_iff_isUnit_det _).1 (hBunit χ hχ)
      rw [ite_eq_right hχ, alg1FourierGreen_of_ne_zero _ hχ,
        Matrix.nonsing_inv_mul _ hdet]
  have hdft_eq : ∀ u v : Fin d × TorusGrid N → ℂ,
      (∀ α χ, AddChar.dft (fun p ↦ u (α, p)) χ = AddChar.dft (fun p ↦ v (α, p)) χ) →
      u = v := fun u v h ↦ by
    ext ⟨α, p⟩
    have h1 := congrFun (congrFun (funext fun α ↦ funext fun χ ↦ h α χ) α)
    have hinv := congrArg (fun g ↦ AddChar.dftInv g p) (funext h1)
    rwa [AddChar.dftInv_dft_apply, AddChar.dftInv_dft_apply] at hinv
  have hdft_G : ∀ v χ α, AddChar.dft (fun p ↦ (Gmat *ᵥ v) (α, p)) χ =
      (alg1FourierGreen Kref χ *ᵥ fun β ↦ AddChar.dft (fun q ↦ v (β, q)) χ) α := fun v χ α ↦ by
    rw [hGmat_mulVec, dft_alg1GreenApply]; rfl
  have hdft_K : ∀ v χ α, AddChar.dft (fun p ↦ (Kℂ *ᵥ v) (α, p)) χ =
      (alg1FourierBlock Kref χ *ᵥ fun β ↦ AddChar.dft (fun q ↦ v (β, q)) χ) α :=
    fun v χ α ↦ isPeriodicBlockMatrix_dft_diagonalize_complex hPer v χ α
  have hMP1 : Kℂ * Gmat * Kℂ = Kℂ := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    simp only [Matrix.toLin'_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    refine hdft_eq _ _ fun α χ ↦ ?_
    rw [hdft_K]
    have hvec : (fun β ↦ AddChar.dft (fun q ↦ (Gmat *ᵥ (Kℂ *ᵥ v)) (β, q)) χ) =
        (alg1FourierGreen Kref χ * alg1FourierBlock Kref χ) *ᵥ
          fun β ↦ AddChar.dft (fun q ↦ v (β, q)) χ := by
      ext β; rw [hdft_G, ← Matrix.mulVec_mulVec]; congr 1; ext γ; exact hdft_K v χ γ
    rw [hvec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hblock1 χ]; exact (hdft_K v χ α).symm
  have hMP2 : Gmat * Kℂ * Gmat = Gmat := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    simp only [Matrix.toLin'_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    refine hdft_eq _ _ fun α χ ↦ ?_
    rw [hdft_G]
    have hvec : (fun β ↦ AddChar.dft (fun q ↦ (Kℂ *ᵥ (Gmat *ᵥ v)) (β, q)) χ) =
        (alg1FourierBlock Kref χ * alg1FourierGreen Kref χ) *ᵥ
          fun β ↦ AddChar.dft (fun q ↦ v (β, q)) χ := by
      ext β; rw [hdft_K, ← Matrix.mulVec_mulVec]; congr 1; ext γ; exact hdft_G v χ γ
    rw [hvec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hblock2 χ]; exact (hdft_G v χ α).symm
  have hKG_eq_GK : Kℂ * Gmat = Gmat * Kℂ := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ hdft_eq _ _ fun α χ ↦ ?_)
    simp only [Matrix.toLin'_apply]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdft_K, hdft_G]
    have hL : (fun β ↦ AddChar.dft (fun q ↦ (Gmat *ᵥ v) (β, q)) χ) =
        alg1FourierGreen Kref χ *ᵥ fun β ↦ AddChar.dft (fun q ↦ v (β, q)) χ := by
      ext β; exact hdft_G v χ β
    have hR : (fun β ↦ AddChar.dft (fun q ↦ (Kℂ *ᵥ v) (β, q)) χ) =
        alg1FourierBlock Kref χ *ᵥ fun β ↦ AddChar.dft (fun q ↦ v (β, q)) χ := by
      ext β; exact hdft_K v χ β
    rw [hL, hR, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hblockKG χ, hblockGK χ]
  have hKG_herm : (Kℂ * Gmat).IsHermitian := by
    have hpair : ∀ v w : Fin d × TorusGrid N → ℂ,
        star v ⬝ᵥ ((Kℂ * Gmat) *ᵥ w) = star ((Kℂ * Gmat) *ᵥ v) ⬝ᵥ w := by
      intro v w
      have hcard : (Fintype.card (TorusGrid N) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hL : (Fintype.card (TorusGrid N) : ℂ) * (star v ⬝ᵥ ((Kℂ * Gmat) *ᵥ w)) =
          ∑ α : Fin d, ∑ χ : AddChar (TorusGrid N) ℂ,
            (if χ = 0 then (0 : ℂ) else 1) *
              (star (AddChar.dft (fun p ↦ v (α, p)) χ) * AddChar.dft (fun p ↦ w (α, p)) χ) := by
        rw [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hpl := (AddChar.sum_inner_dft_eq (fun p ↦ v (α, p))
          (fun p ↦ ((Kℂ * Gmat) *ᵥ w) (α, p))).symm
        simp only [RCLike.inner_apply] at hpl
        simp_rw [Pi.star_apply, RCLike.star_def, mul_comm (starRingEnd ℂ _)]
        rw [hpl]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [← Matrix.mulVec_mulVec, hdft_K]
        have hgw : (fun β ↦ AddChar.dft (fun q ↦ (Gmat *ᵥ w) (β, q)) χ) =
            alg1FourierGreen Kref χ *ᵥ fun β ↦ AddChar.dft (fun q ↦ w (β, q)) χ := by
          ext β; exact hdft_G w χ β
        rw [hgw, Matrix.mulVec_mulVec, hblockKG χ]
        by_cases hχ : χ = 0
        · simp [hχ]
        · simp [hχ, mul_comm]
      have hR : (Fintype.card (TorusGrid N) : ℂ) * (star ((Kℂ * Gmat) *ᵥ v) ⬝ᵥ w) =
          ∑ α : Fin d, ∑ χ : AddChar (TorusGrid N) ℂ,
            (if χ = 0 then (0 : ℂ) else 1) *
              (star (AddChar.dft (fun p ↦ v (α, p)) χ) * AddChar.dft (fun p ↦ w (α, p)) χ) := by
        rw [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hpl := (AddChar.sum_inner_dft_eq (fun p ↦ ((Kℂ * Gmat) *ᵥ v) (α, p))
          (fun p ↦ w (α, p))).symm
        simp only [RCLike.inner_apply] at hpl
        simp_rw [Pi.star_apply, RCLike.star_def, mul_comm (starRingEnd ℂ _)]
        rw [hpl]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [← Matrix.mulVec_mulVec, hdft_K]
        have hgv : (fun β ↦ AddChar.dft (fun q ↦ (Gmat *ᵥ v) (β, q)) χ) =
            alg1FourierGreen Kref χ *ᵥ fun β ↦ AddChar.dft (fun q ↦ v (β, q)) χ := by
          ext β; exact hdft_G v χ β
        rw [hgv, Matrix.mulVec_mulVec, hblockKG χ]
        by_cases hχ : χ = 0
        · simp [hχ]
        · simp [hχ, mul_comm]
      exact mul_left_cancel₀ hcard (hL.trans hR.symm)
    ext i j
    have hij := hpair (Pi.single j 1) (Pi.single i 1)
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      dotProduct, Pi.star_apply, RCLike.star_def] at hij
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun h ↦ (h (Finset.mem_univ j)).elim)] at hij
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun h ↦ (h (Finset.mem_univ i)).elim)] at hij
    have hij' : (Kℂ * Gmat) j i = starRingEnd ℂ ((Kℂ * Gmat) i j) := by simpa using hij
    rw [Matrix.conjTranspose_apply, RCLike.star_def]
    exact (congrArg (starRingEnd ℂ) hij').trans (starRingEnd_self_apply _)
  have hMP : Matrix.IsMoorePenroseInverse Kℂ Gmat :=
    ⟨hMP1, hMP2, hKG_herm, hKG_eq_GK ▸ hKG_herm⟩
  have hGmat_pinv : Gmat = Kℂ.pinv := hMP.eq_pinv
  have hpinv_map : Matrix.IsMoorePenroseInverse Kℂ ((greenOp Kref).map Complex.ofReal) := by
    have hKmp := greenOp_isMoorePenrose Kref
    have hmap_mul : ∀ (A B : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ),
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
      fun A B ↦ by ext i j; simp [Matrix.mul_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc Kℂ * (greenOp Kref).map Complex.ofReal * Kℂ
          = (Kref * greenOp Kref * Kref).map Complex.ofReal := by
            simp only [Kℂ, hmap_mul]
        _ = Kℂ := by rw [hKmp.1]
    · calc (greenOp Kref).map Complex.ofReal * Kℂ * (greenOp Kref).map Complex.ofReal
          = (greenOp Kref * Kref * greenOp Kref).map Complex.ofReal := by
            simp only [Kℂ, hmap_mul]
        _ = (greenOp Kref).map Complex.ofReal := by rw [hKmp.2.1]
    · have h3 := hKmp.2.2.1
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Kℂ, RCLike.star_def,
        Matrix.mul_apply]
      have h3' := congrArg Complex.ofReal (h3.apply i j)
      simpa [Matrix.conjTranspose_apply, Matrix.mul_apply] using h3'
    · have h4 := hKmp.2.2.2
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Kℂ, RCLike.star_def,
        Matrix.mul_apply]
      have h4' := congrArg Complex.ofReal (h4.apply i j)
      simpa [Matrix.conjTranspose_apply, Matrix.mul_apply] using h4'
  have hGeq : Gmat = (greenOp Kref).map Complex.ofReal := hGmat_pinv.trans hpinv_map.eq_pinv.symm
  rw [← hGmat_mulVec, hGeq]
  ext p
  simp [Matrix.mulVec, dotProduct]

/-- For a `1`-D periodic block matrix reindexed as `Matrix.blockRowCirculant b`, the `j`-th
Fourier block of `Matrix.blockCirculantDFT` matches `alg1FourierBlock` at `torusAddChar`. -/
theorem finOne_periodicBlockMatrix_blockCirculantDFT {n : ℕ} [NeZero n]
    {Kref : Matrix (Fin 1 × TorusGrid (fun _ : Fin 1 ↦ n))
      (Fin 1 × TorusGrid (fun _ : Fin 1 ↦ n)) ℝ}
    {b : Fin n → Matrix (Fin 1) (Fin 1) ℝ}
    (hb : Kref.reindex (finOneTorusEquiv n) (finOneTorusEquiv n) = Matrix.blockRowCirculant b) :
    (Matrix.blockCirculantDFT n (Fin 1))⁻¹ *
        ((Kref.reindex (finOneTorusEquiv n) (finOneTorusEquiv n)).map Complex.ofReal) *
        Matrix.blockCirculantDFT n (Fin 1) =
      (Matrix.blockDiagonal (Matrix.blockCirculantBlock fun k ↦ (b k).map Complex.ofReal)).reindex
        (Equiv.prodComm (Fin 1) (Fin n)) (Equiv.prodComm (Fin 1) (Fin n)) ∧
      ∀ j : Fin n,
        Matrix.blockCirculantBlock (fun k ↦ (b k).map Complex.ofReal) j =
          alg1FourierBlock Kref (torusAddChar (fun _ : Fin 1 ↦ n) (fun _ ↦ ZMod.finEquiv n j)) := by
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [hb, Matrix.blockRowCirculant_map]
    exact Matrix.inv_blockCirculantDFT_mul_blockRowCirculant_mul _
  · ext α β
    rw [Matrix.blockCirculantBlock_apply, alg1FourierBlock_apply, AddChar.dft_apply]
    let e : Fin n ≃ TorusGrid (fun _ : Fin 1 ↦ n) :=
      { toFun := fun k _ ↦ -ZMod.finEquiv n k
        invFun := fun x ↦ (ZMod.finEquiv n).symm (-x 0)
        left_inv := fun k ↦ by simp
        right_inv := fun x ↦ funext fun γ ↦ by rw [Fin.eq_zero γ]; simp }
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    dsimp only [e]
    have hroot : (Matrix.circulantRoot n j) ^ (k : ℕ) =
        (torusAddChar (fun _ : Fin 1 ↦ n) (fun _ ↦ ZMod.finEquiv n j))
          (-fun _ : Fin 1 ↦ -ZMod.finEquiv n k) := by
      rw [torusAddChar_apply, Fin.prod_univ_one, Pi.neg_apply, neg_neg,
        Matrix.circulantRoot_def, ← Complex.exp_nat_mul]
      have harg : (k : ℕ) * (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) / (n : ℂ)) =
          2 * Real.pi * Complex.I * ((((j : ℕ) * (k : ℕ) : ℤ) : ℂ)) / (n : ℂ) := by
        push_cast; ring
      have hfin : ∀ r : Fin n, ((r.val : ℕ) : ZMod n) = ZMod.finEquiv n r := fun r ↦ by
        cases n with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ m =>
          change ((ZMod.finEquiv (m + 1) r).val : ZMod (m + 1)) = ZMod.finEquiv (m + 1) r
          exact ZMod.natCast_zmod_val _
      rw [harg, ← ZMod.stdAddChar_coe]
      congr 1
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hfin j, hfin k]
    have hbk : b k α β = alg1ImpulseKernel Kref (fun _ : Fin 1 ↦ -ZMod.finEquiv n k) α β := by
      have h1 := congrFun (congrFun hb (0, α)) (k, β)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finOneTorusEquiv_symm_apply,
        Matrix.blockRowCirculant_apply, sub_zero, map_zero] at h1
      have hsymm : Kref (α, 0) (β, fun _ ↦ ZMod.finEquiv n k) =
          Kref (α, fun _ ↦ -ZMod.finEquiv n k) (β, 0) := by
        have hper := (isPeriodicBlockMatrix_finOne_iff_blockRowCirculant Kref).2 ⟨b, hb⟩
        rw [hper α β 0 _, hper α β _ 0]
        exact congrArg (Kref (α, 0)) (Prod.ext rfl (funext fun γ ↦ by simp))
      rw [alg1ImpulseKernel_apply, ← hsymm, ← h1]; rfl
    rw [Matrix.map_apply, hroot, smul_eq_mul, hbk]
    rfl

end Algorithm1Green

end Papers.arxiv_2508_02613
