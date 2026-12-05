module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anti Maria Aader, Viktor Abramov, Olga
   Liivapuu, "Associative ternary algebras and ternary Lie algebras at cube roots of unity",
   arXiv:2510.23433, https://arxiv.org/abs/2510.23433v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.LinearAlgebra.Projection
public import Papers.arxiv_2510_23433.CubicMatrixSubalgebras
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Direct Sum Structure of `𝔗₀` and Four-Block Decomposition of `𝔐ᶜ₂` (Theorem 4)

Formalization of Theorem 4 and the four-block decomposition in Section 5B of `arXiv:2510.23433v1`
(lines 894–913) under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:
- Theorem 4 (`preprint.tex:894–908`): internal direct sum decomposition `𝔗₀ = ⟨G₂, G₃, G₄⟩ ⊕
  ⟨G₁, G₅, G₆⟩` (`isCompl_cubicT0_G234_G156`, `cubicT0LinearEquivProd`) into two isomorphic
  `3`-dimensional ternary subalgebras (`cubicSubalgG234`, `cubicSubalgG156`,
  `cubicSubalgG234EquivG156`), together with all `8` nontrivial bracket relations on both summands,
  including the repaired relation `[G₄, G₂, G₄] = -(3 / (4 * √2)) • G₃` (`br_G4_G2_G4_eq`) and
  explicit disproof of the printed `G₄` subscript (`br_G4_G2_G4_ne_printed`).
- Four-block internal direct sum decomposition `𝔐ᶜ₂ = ⟨G₁, G₂⟩ ⊕ ⟨G₃, G₄⟩ ⊕ ⟨G₅, G₆⟩ ⊕ ⟨G₇, G₈⟩`
  (`preprint.tex:909–913`) via `DirectSum.IsInternal` (`cubicFourBlocks`,
  `isInternal_cubicFourBlocks`), identifying the first three blocks with `TwoDimTypeII ω` and the
  fourth with the Abelian algebra `TwoDimTypeI ω` (`cubicFourBlocks_classification`).

## Source correspondence & errata
`preprint.tex` (`arXiv:2510.23433v1`), Section 5B, lines 894–913:
- Lines 894–908 (Theorem 4 + `[G₄, G₂, G₄]` erratum): `br_G2_G3_G2_eq`..`br_G4_G3_G2_eq`,
  `br_G4_G2_G4_ne_printed`, `br_G1_G5_G1_eq`..`br_G6_G5_G1_eq`, `cubicSubalgG234`,
  `cubicSubalgG156`, `cubicSubalgG234EquivG156`, `isCompl_cubicT0_G234_G156`,
  `cubicT0LinearEquivProd`.
- Lines 909–913: `cubicFourBlocks`, `isInternal_cubicFourBlocks`,
  `isTernarySubalgebra_cubicFourBlocks`, `cubicFourBlocks_classification`.
-/

public section

namespace Papers.arxiv_2510_23433

open Complex BigOperators

/-! ### Part 1: Structure of `𝔗₀ = ⟨G₂, G₃, G₄⟩ ⊕ ⟨G₁, G₅, G₆⟩` (Theorem 4) -/

private theorem csqrt2_sq_eq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [sq]; norm_cast; exact Real.mul_self_sqrt (by norm_num)

private theorem csqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

private theorem c0_sq : (-(Complex.I * (Real.sqrt 2 : ℂ) / 4)) ^ 2 = -1 / 8 := by
  ring_nf; rw [Complex.I_sq, csqrt2_sq_eq]; ring

private theorem br_F2_G2_F2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicF2 ω) (cubicG ω 2) (cubicF2 ω) =
      (1 / 4 : ℂ) • cubicG ω 2 - (3 * Complex.I / 4) • cubicG ω 3 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicF2_apply, cubicG_apply_two, cubicG_apply_three,
        CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      ring1

private theorem br_F2_G3_F2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicF2 ω) (cubicG ω 3) (cubicF2 ω) =
      -(3 * Complex.I / 4) • cubicG ω 2 - (9 / 4 : ℂ) • cubicG ω 3 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicF2_apply, cubicG_apply_two, cubicG_apply_three,
        CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      first | ring1 | (ring_nf; simp only [Complex.I_sq]; first | done | ring1)

private theorem br_G2_F2_G2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 2) (cubicF2 ω) (cubicG ω 2) = (-1 / 2 : ℂ) • cubicG ω 3 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicF2_apply, cubicG_apply_two, cubicG_apply_three,
        CubicOmegaLie.smul_apply,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      first | ring1 | (ring_nf; simp only [Complex.I_sq]; first | done | ring1)

private theorem br_G3_F2_G3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 3) (cubicF2 ω) (cubicG ω 3) = -(3 * Complex.I / 2) • cubicG ω 2 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicF2_apply, cubicG_apply_two, cubicG_apply_three,
        CubicOmegaLie.smul_apply,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      first | ring1 | (ring_nf; simp only [Complex.I_sq]; first | done | ring1)

private theorem br_F2_G2_G3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicF2 ω) (cubicG ω 2) (cubicG ω 3) =
      (-1 / 2 : ℂ) • cubicG ω 2 - (3 * Complex.I * ω / 2) • cubicG ω 3 := by
  ext i j k; let _ := cubicMulTernar 2; rw [CubicOmegaLie.br_apply, omegaCommutator_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply, cubicMulTernar_br,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, cubicMul_apply, toCubicMatrix_apply,
      cubicF2_apply, cubicG_apply_two, cubicG_apply_three, Fin.sum_univ_two, Fin.mk_zero,
      Fin.mk_one, mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
      mkCube2_101, mkCube2_111, cubic_star_cubeRoot_sub hω] <;>
    ring1

private theorem br_G3_G2_F2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 3) (cubicG ω 2) (cubicF2 ω) =
      (-1 / 2 : ℂ) • cubicG ω 2 - (3 * Complex.I * star ω / 2) • cubicG ω 3 := by
  ext i j k; let _ := cubicMulTernar 2; rw [CubicOmegaLie.br_apply, omegaCommutator_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply, cubicMulTernar_br,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, cubicMul_apply, toCubicMatrix_apply,
      cubicF2_apply, cubicG_apply_two, cubicG_apply_three, Fin.sum_univ_two, Fin.mk_zero,
      Fin.mk_one, mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
      mkCube2_101, mkCube2_111, cubic_star_cubeRoot_sub hω] <;>
    ring1

private theorem c0_mul_neg_half :
    -(Complex.I * (Real.sqrt 2 : ℂ) / 4) * (-1 / 2) = Complex.I / (4 * (Real.sqrt 2 : ℂ)) := by
  field_simp [csqrt2_ne_zero]; ring_nf; rw [csqrt2_sq_eq]

private theorem c0_mul_neg_three_I_half :
    -(Complex.I * (Real.sqrt 2 : ℂ) / 4) * -(3 * Complex.I / 2) =
      -(3 / (4 * (Real.sqrt 2 : ℂ))) := by
  field_simp [csqrt2_ne_zero]; rw [Complex.I_sq, csqrt2_sq_eq]; ring

private theorem c0_mul_neg_three_I_mul (z : ℂ) :
    -(Complex.I * (Real.sqrt 2 : ℂ) / 4) * (3 * Complex.I * z / 2) =
      3 * z / (4 * (Real.sqrt 2 : ℂ)) := by
  field_simp [csqrt2_ne_zero]; rw [Complex.I_sq, csqrt2_sq_eq]; ring

/-- First relation of Theorem 4: `[G₂, G₃, G₂] = (-1/32) G₃ + (3i/32) G₄`. -/
theorem br_G2_G3_G2_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 1) (cubicG ω 2) (cubicG ω 1) =
      -(1 / 32 : ℂ) • cubicG ω 2 + (3 * Complex.I / 32) • cubicG ω 3 := by
  rw [cubicG_one, CubicOmegaLie.br_smul_left, CubicOmegaLie.br_smul_right, smul_smul, ← sq, c0_sq,
    br_F2_G2_F2 hω, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1 <;> congr 1 <;> ring

/-- Second relation of Theorem 4: `[G₃, G₂, G₃] = (i / (4 √2)) G₄`. -/
theorem br_G3_G2_G3_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 2) (cubicG ω 1) (cubicG ω 2) =
      (Complex.I / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 3 := by
  rw [cubicG_one, CubicOmegaLie.br_smul_mid, br_G2_F2_G2 hω, smul_smul, c0_mul_neg_half]

/-- Third relation of Theorem 4: `[G₂, G₄, G₂] = (3i/32) G₃ + (9/32) G₄`. -/
theorem br_G2_G4_G2_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 1) (cubicG ω 3) (cubicG ω 1) =
      (3 * Complex.I / 32) • cubicG ω 2 + (9 / 32 : ℂ) • cubicG ω 3 := by
  rw [cubicG_one, CubicOmegaLie.br_smul_left, CubicOmegaLie.br_smul_right, smul_smul, ← sq, c0_sq,
    br_F2_G3_F2 hω, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1 <;> congr 1 <;> ring

/-- Repaired fourth relation of Theorem 4 (`preprint.tex:902`): `[G₄, G₂, G₄] = -(3/(4√2)) G₃`
(replacing the printed `G₄` in the source formula). -/
theorem br_G4_G2_G4_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 3) (cubicG ω 1) (cubicG ω 3) =
      -(3 / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 2 := by
  rw [cubicG_one, CubicOmegaLie.br_smul_mid, br_G3_F2_G3 hω, smul_smul, c0_mul_neg_three_I_half]

/-- Explicit counterexample disproving the printed `G₄` subscript in `preprint.tex:902`:
`[G₄, G₂, G₄] ≠ -(3/(4√2)) G₄` on `CubicOmegaLie ω 2`. -/
theorem br_G4_G2_G4_ne_printed {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 3) (cubicG ω 1) (cubicG ω 3) ≠
      -(3 / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 3 := by
  intro heq
  rw [br_G4_G2_G4_eq hω] at heq
  have h2 := congrArg (fun X ↦ (cubicGBasis ω).repr X 2) heq
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← cubicGBasis_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at h2
  have h32 : (Finsupp.single (3 : Fin 8) (1 : ℂ)) 2 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  rw [h32, mul_zero, neg_eq_zero] at h2
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) csqrt2_ne_zero) h2

/-- Fifth relation of Theorem 4: `[G₃, G₄, G₃] = G₄`. -/
theorem br_G3_G4_G3_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 2) (cubicG ω 3) (cubicG ω 2) = cubicG ω 3 :=
  typeII_br_23_left hω

/-- Sixth relation of Theorem 4: `[G₄, G₃, G₄] = G₃`. -/
theorem br_G4_G3_G4_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 3) (cubicG ω 2) (cubicG ω 3) = cubicG ω 2 :=
  typeII_br_23_right hω

/-- Seventh relation of Theorem 4: `[G₂, G₃, G₄] = (i/(4√2)) G₃ - (3ω/(4√2)) G₄`. -/
theorem br_G2_G3_G4_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 1) (cubicG ω 2) (cubicG ω 3) =
      (Complex.I / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 2 -
      (3 * ω / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 3 := by
  rw [cubicG_one, CubicOmegaLie.br_smul_left, br_F2_G2_G3 hω, smul_sub, smul_smul, smul_smul,
    c0_mul_neg_half, c0_mul_neg_three_I_mul]

/-- Eighth relation of Theorem 4: `[G₄, G₃, G₂] = (i/(4√2)) G₃ - (3 ω̄/(4√2)) G₄`. -/
theorem br_G4_G3_G2_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 3) (cubicG ω 2) (cubicG ω 1) =
      (Complex.I / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 2 -
      (3 * star ω / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 3 := by
  rw [cubicG_one, CubicOmegaLie.br_smul_right, br_G3_G2_F2 hω, smul_sub, smul_smul, smul_smul,
    c0_mul_neg_half, c0_mul_neg_three_I_mul]

/-- First `(G₁, G₅, G₆)` relation via `cubicSwapAut`: `[G₁, G₅, G₁] = -(1/32) G₅ + (3i/32) G₆`. -/
theorem br_G1_G5_G1_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 0) (cubicG ω 4) (cubicG ω 0) =
      -(1 / 32 : ℂ) • cubicG ω 4 + (3 * Complex.I / 32) • cubicG ω 5 := by
  have h := congrArg (cubicSwapAut ω) (br_G2_G3_G2_eq hω)
  rwa [ComplexTernaryOmegaLieEquiv.map_br, cubicSwapAut_G1, cubicSwapAut_G2,
    ComplexTernaryOmegaLieEquiv.map_add, ComplexTernaryOmegaLieEquiv.map_smul,
    ComplexTernaryOmegaLieEquiv.map_smul, cubicSwapAut_G2, cubicSwapAut_G3] at h

/-- Second `(G₁, G₅, G₆)` relation via `cubicSwapAut`: `[G₅, G₁, G₅] = (i/(4√2)) G₆`. -/
theorem br_G5_G1_G5_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 4) (cubicG ω 0) (cubicG ω 4) =
      (Complex.I / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 5 := by
  have h := congrArg (cubicSwapAut ω) (br_G3_G2_G3_eq hω)
  rwa [ComplexTernaryOmegaLieEquiv.map_br, cubicSwapAut_G1, cubicSwapAut_G2,
    ComplexTernaryOmegaLieEquiv.map_smul, cubicSwapAut_G3] at h

/-- Third `(G₁, G₅, G₆)` relation via `cubicSwapAut`: `[G₁, G₆, G₁] = (3i/32) G₅ + (9/32) G₆`. -/
theorem br_G1_G6_G1_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 0) (cubicG ω 5) (cubicG ω 0) =
      (3 * Complex.I / 32) • cubicG ω 4 + (9 / 32 : ℂ) • cubicG ω 5 := by
  have h := congrArg (cubicSwapAut ω) (br_G2_G4_G2_eq hω)
  rwa [ComplexTernaryOmegaLieEquiv.map_br, cubicSwapAut_G1, cubicSwapAut_G3,
    ComplexTernaryOmegaLieEquiv.map_add, ComplexTernaryOmegaLieEquiv.map_smul,
    ComplexTernaryOmegaLieEquiv.map_smul, cubicSwapAut_G2, cubicSwapAut_G3] at h

/-- Fourth `(G₁, G₅, G₆)` relation via `cubicSwapAut`: `[G₆, G₁, G₆] = -(3/(4√2)) G₅`. -/
theorem br_G6_G1_G6_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 5) (cubicG ω 0) (cubicG ω 5) =
      -(3 / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 4 := by
  have h := congrArg (cubicSwapAut ω) (br_G4_G2_G4_eq hω)
  rwa [ComplexTernaryOmegaLieEquiv.map_br, cubicSwapAut_G1, cubicSwapAut_G3,
    ComplexTernaryOmegaLieEquiv.map_smul, cubicSwapAut_G2] at h

/-- Fifth `(G₁, G₅, G₆)` relation via `cubicSwapAut`: `[G₅, G₆, G₅] = G₆`. -/
theorem br_G5_G6_G5_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 4) (cubicG ω 5) (cubicG ω 4) = cubicG ω 5 := by
  have h := congrArg (cubicSwapAut ω) (br_G3_G4_G3_eq hω)
  rwa [ComplexTernaryOmegaLieEquiv.map_br, cubicSwapAut_G2, cubicSwapAut_G3] at h

/-- Sixth `(G₁, G₅, G₆)` relation via `cubicSwapAut`: `[G₆, G₅, G₆] = G₅`. -/
theorem br_G6_G5_G6_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 5) (cubicG ω 4) (cubicG ω 5) = cubicG ω 4 := by
  have h := congrArg (cubicSwapAut ω) (br_G4_G3_G4_eq hω)
  rwa [ComplexTernaryOmegaLieEquiv.map_br, cubicSwapAut_G2, cubicSwapAut_G3] at h

/-- Seventh `(G₁, G₅, G₆)` relation: `[G₁, G₅, G₆] = (i/(4√2)) G₅ - (3ω/(4√2)) G₆`. -/
theorem br_G1_G5_G6_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 0) (cubicG ω 4) (cubicG ω 5) =
      (Complex.I / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 4 -
      (3 * ω / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 5 := by
  have h := congrArg (cubicSwapAut ω) (br_G2_G3_G4_eq hω)
  rwa [ComplexTernaryOmegaLieEquiv.map_br, cubicSwapAut_G1, cubicSwapAut_G2, cubicSwapAut_G3,
    cubicSwapAut_sub, ComplexTernaryOmegaLieEquiv.map_smul,
    ComplexTernaryOmegaLieEquiv.map_smul, cubicSwapAut_G2, cubicSwapAut_G3] at h

/-- Eighth `(G₁, G₅, G₆)` relation: `[G₆, G₅, G₁] = (i/(4√2)) G₅ - (3 ω̄/(4√2)) G₆`. -/
theorem br_G6_G5_G1_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 5) (cubicG ω 4) (cubicG ω 0) =
      (Complex.I / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 4 -
      (3 * star ω / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 5 := by
  have h := congrArg (cubicSwapAut ω) (br_G4_G3_G2_eq hω)
  rwa [ComplexTernaryOmegaLieEquiv.map_br, cubicSwapAut_G1, cubicSwapAut_G2, cubicSwapAut_G3,
    cubicSwapAut_sub, ComplexTernaryOmegaLieEquiv.map_smul,
    ComplexTernaryOmegaLieEquiv.map_smul, cubicSwapAut_G2, cubicSwapAut_G3] at h

private theorem isTernarySubalgebra_triple {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (i₀ i₁ i₂ : Fin 8)
    (h010 : Ternar.br (cubicG ω i₀) (cubicG ω i₁) (cubicG ω i₀) ∈ cubicGSpan ω {i₀, i₁, i₂})
    (h101 : Ternar.br (cubicG ω i₁) (cubicG ω i₀) (cubicG ω i₁) ∈ cubicGSpan ω {i₀, i₁, i₂})
    (h020 : Ternar.br (cubicG ω i₀) (cubicG ω i₂) (cubicG ω i₀) ∈ cubicGSpan ω {i₀, i₁, i₂})
    (h202 : Ternar.br (cubicG ω i₂) (cubicG ω i₀) (cubicG ω i₂) ∈ cubicGSpan ω {i₀, i₁, i₂})
    (h121 : Ternar.br (cubicG ω i₁) (cubicG ω i₂) (cubicG ω i₁) ∈ cubicGSpan ω {i₀, i₁, i₂})
    (h212 : Ternar.br (cubicG ω i₂) (cubicG ω i₁) (cubicG ω i₂) ∈ cubicGSpan ω {i₀, i₁, i₂})
    (h012 : Ternar.br (cubicG ω i₀) (cubicG ω i₁) (cubicG ω i₂) ∈ cubicGSpan ω {i₀, i₁, i₂})
    (h210 : Ternar.br (cubicG ω i₂) (cubicG ω i₁) (cubicG ω i₀) ∈ cubicGSpan ω {i₀, i₁, i₂}) :
    IsTernarySubalgebra (cubicGSpan ω {i₀, i₁, i₂}) := by
  rw [cubicGSpan_def]
  refine isTernarySubalgebra_span ?_
  intro a ha b hb c hc
  rw [← cubicGSpan_def]
  have hmem : ∀ {x : CubicOmegaLie ω 2},
      x ∈ cubicG ω '' (({i₀, i₁, i₂} : Finset (Fin 8)) : Set (Fin 8)) →
      x = cubicG ω i₀ ∨ x = cubicG ω i₁ ∨ x = cubicG ω i₂ := by
    rintro _ ⟨m, hm, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp
  have hc1 : ∀ x y z, Ternar.br x y z ∈ cubicGSpan ω {i₀, i₁, i₂} →
      Ternar.br y z x ∈ cubicGSpan ω {i₀, i₁, i₂} := fun x y z h ↦ by
    rw [cubic_br_cyclic_shift_one hω]; exact Submodule.smul_mem _ _ h
  have hc2 : ∀ x y z, Ternar.br x y z ∈ cubicGSpan ω {i₀, i₁, i₂} →
      Ternar.br z x y ∈ cubicGSpan ω {i₀, i₁, i₂} := fun x y z h ↦ by
    rw [cubic_br_cyclic_shift_two hω]; exact Submodule.smul_mem _ _ h
  rcases hmem ha with rfl | rfl | rfl <;> rcases hmem hb with rfl | rfl | rfl <;>
      rcases hmem hc with rfl | rfl | rfl
  · rw [cubic_br_self_self_eq_zero hω]; exact Submodule.zero_mem _
  · exact hc2 _ _ _ h010
  · exact hc2 _ _ _ h020
  · exact h010
  · exact hc1 _ _ _ h101
  · exact h012
  · exact h020
  · exact hc2 _ _ _ h210
  · exact hc1 _ _ _ h202
  · exact hc1 _ _ _ h010
  · exact h101
  · exact hc1 _ _ _ h210
  · exact hc2 _ _ _ h101
  · rw [cubic_br_self_self_eq_zero hω]; exact Submodule.zero_mem _
  · exact hc2 _ _ _ h121
  · exact hc1 _ _ _ h012
  · exact h121
  · exact hc1 _ _ _ h212
  · exact hc1 _ _ _ h020
  · exact hc2 _ _ _ h012
  · exact h202
  · exact h210
  · exact hc1 _ _ _ h121
  · exact h212
  · exact hc2 _ _ _ h202
  · exact hc2 _ _ _ h212
  · rw [cubic_br_self_self_eq_zero hω]; exact Submodule.zero_mem _

/-- `⟨G₂, G₃, G₄⟩` (`cubicGSpan ω {1, 2, 3}`) is a ternary subalgebra of `CubicOmegaLie ω 2`. -/
theorem isTernarySubalgebra_cubicGSpan_G234 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    IsTernarySubalgebra (cubicGSpan ω {1, 2, 3}) := by
  refine isTernarySubalgebra_triple hω 1 2 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [br_G2_G3_G2_eq hω]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
      (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
  · rw [br_G3_G2_G3_eq hω]
    exact Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide))
  · rw [br_G2_G4_G2_eq hω]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
      (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
  · rw [br_G4_G2_G4_eq hω]
    exact Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide))
  · rw [br_G3_G4_G3_eq hω]; exact cubicG_mem_cubicGSpan ω (by decide)
  · rw [br_G4_G3_G4_eq hω]; exact cubicG_mem_cubicGSpan ω (by decide)
  · rw [br_G2_G3_G4_eq hω]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
      (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
  · rw [br_G4_G3_G2_eq hω]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
      (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))

/-- `⟨G₁, G₅, G₆⟩` (`cubicGSpan ω {0, 4, 5}`) is a ternary subalgebra of `CubicOmegaLie ω 2`. -/
theorem isTernarySubalgebra_cubicGSpan_G156 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    IsTernarySubalgebra (cubicGSpan ω {0, 4, 5}) := by
  refine isTernarySubalgebra_triple hω 0 4 5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [br_G1_G5_G1_eq hω]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
      (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
  · rw [br_G5_G1_G5_eq hω]
    exact Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide))
  · rw [br_G1_G6_G1_eq hω]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
      (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
  · rw [br_G6_G1_G6_eq hω]
    exact Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide))
  · rw [br_G5_G6_G5_eq hω]; exact cubicG_mem_cubicGSpan ω (by decide)
  · rw [br_G6_G5_G6_eq hω]; exact cubicG_mem_cubicGSpan ω (by decide)
  · rw [br_G1_G5_G6_eq hω]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
      (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
  · rw [br_G6_G5_G1_eq hω]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))
      (Submodule.smul_mem _ _ (cubicG_mem_cubicGSpan ω (by decide)))

/-- The 3-dimensional ternary `ω`-Lie subalgebra `⟨G₂, G₃, G₄⟩` of `CubicOmegaLie ω 2`. -/
noncomputable def cubicSubalgG234 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω 2) :=
  TernaryOmegaLieSubalgebra.ofSubmodule (cubicGSpan ω {1, 2, 3})
    (isTernarySubalgebra_cubicGSpan_G234 hω)

/-- The 3-dimensional ternary `ω`-Lie subalgebra `⟨G₁, G₅, G₆⟩` of `CubicOmegaLie ω 2`. -/
noncomputable def cubicSubalgG156 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω 2) :=
  TernaryOmegaLieSubalgebra.ofSubmodule (cubicGSpan ω {0, 4, 5})
    (isTernarySubalgebra_cubicGSpan_G156 hω)

@[simp] theorem toSubmodule_cubicSubalgG234 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (cubicSubalgG234 hω).toSubmodule = cubicGSpan ω {1, 2, 3} :=
  TernaryOmegaLieSubalgebra.toSubmodule_ofSubmodule _ _

@[simp] theorem toSubmodule_cubicSubalgG156 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (cubicSubalgG156 hω).toSubmodule = cubicGSpan ω {0, 4, 5} :=
  TernaryOmegaLieSubalgebra.toSubmodule_ofSubmodule _ _

/-- Dimension `finrank ℂ (cubicSubalgG234 hω) = 3`. -/
theorem finrank_cubicSubalgG234 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Module.finrank ℂ (cubicSubalgG234 hω) = 3 := by
  change Module.finrank ℂ (TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω)
    (cubicGSpan ω {1, 2, 3}) (isTernarySubalgebra_cubicGSpan_G234 hω)) = 3
  rw [(ofSubmoduleLinearEquiv (cubicGSpan ω {1, 2, 3})
    (isTernarySubalgebra_cubicGSpan_G234 hω)).finrank_eq, finrank_cubicGSpan]
  decide

/-- Dimension `finrank ℂ (cubicSubalgG156 hω) = 3`. -/
theorem finrank_cubicSubalgG156 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Module.finrank ℂ (cubicSubalgG156 hω) = 3 := by
  change Module.finrank ℂ (TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω)
    (cubicGSpan ω {0, 4, 5}) (isTernarySubalgebra_cubicGSpan_G156 hω)) = 3
  rw [(ofSubmoduleLinearEquiv (cubicGSpan ω {0, 4, 5})
    (isTernarySubalgebra_cubicGSpan_G156 hω)).finrank_eq, finrank_cubicGSpan]
  decide

/-- Canonical `ℂ`-linear inclusion `cubicT0 ω →ₗ[ℂ] CubicOmegaLie ω 2`. -/
def cubicT0Subtype (ω : ℂ) : cubicT0 ω →ₗ[ℂ] CubicOmegaLie ω 2 where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem cubicT0Subtype_apply (ω : ℂ) (x : cubicT0 ω) :
    cubicT0Subtype ω x = (x : CubicOmegaLie ω 2) := by rfl

private theorem cubicGSpan_le_cubicT0 {ω : ℂ} {I : Finset (Fin 8)} (hI : ∀ m ∈ I, m.val < 6) :
    cubicGSpan ω I ≤ (cubicT0 ω).toSubmodule := by
  rw [cubicGSpan_def, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  rw [SetLike.mem_coe, TernaryOmegaLieSubalgebra.mem_toSubmodule, mem_cubicT0_iff_repr]
  have hm6 := hI m hm
  rw [← cubicGBasis_apply, Module.Basis.repr_self]
  exact ⟨Finsupp.single_eq_of_ne (fun h ↦ by subst h; omega),
    Finsupp.single_eq_of_ne (fun h ↦ by subst h; omega)⟩

private theorem isTernarySubalgebra_comap_cubicT0 {ω : ℂ} (I : Finset (Fin 8))
    (hsub : IsTernarySubalgebra (cubicGSpan ω I)) :
    IsTernarySubalgebra ((cubicGSpan ω I).comap (cubicT0Subtype ω)) :=
  (isTernarySubalgebra_iff _).mpr fun a b c ha hb hc ↦ by
    rw [Submodule.mem_comap, cubicT0Subtype_apply] at ha hb hc ⊢
    rw [TernaryOmegaLieSubalgebra.coe_br]
    exact (isTernarySubalgebra_iff _).mp hsub ha hb hc

/-- `⟨G₂, G₃, G₄⟩` realized as a 3-dimensional subalgebra of `cubicT0 ω`. -/
noncomputable def cubicT0SubalgG234 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    TernaryOmegaLieSubalgebra ω (cubicT0 ω) :=
  TernaryOmegaLieSubalgebra.ofSubmodule ((cubicGSpan ω {1, 2, 3}).comap (cubicT0Subtype ω))
    (isTernarySubalgebra_comap_cubicT0 {1, 2, 3} (isTernarySubalgebra_cubicGSpan_G234 hω))

/-- `⟨G₁, G₅, G₆⟩` realized as a 3-dimensional subalgebra of `cubicT0 ω`. -/
noncomputable def cubicT0SubalgG156 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    TernaryOmegaLieSubalgebra ω (cubicT0 ω) :=
  TernaryOmegaLieSubalgebra.ofSubmodule ((cubicGSpan ω {0, 4, 5}).comap (cubicT0Subtype ω))
    (isTernarySubalgebra_comap_cubicT0 {0, 4, 5} (isTernarySubalgebra_cubicGSpan_G156 hω))

@[simp] theorem toSubmodule_cubicT0SubalgG234 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (cubicT0SubalgG234 hω).toSubmodule = (cubicGSpan ω {1, 2, 3}).comap (cubicT0Subtype ω) :=
  TernaryOmegaLieSubalgebra.toSubmodule_ofSubmodule _ _

@[simp] theorem toSubmodule_cubicT0SubalgG156 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (cubicT0SubalgG156 hω).toSubmodule = (cubicGSpan ω {0, 4, 5}).comap (cubicT0Subtype ω) :=
  TernaryOmegaLieSubalgebra.toSubmodule_ofSubmodule _ _

private noncomputable def cubicSubalgComapEquiv {ω : ℂ} {I : Finset (Fin 8)}
    (hle : cubicGSpan ω I ≤ (cubicT0 ω).toSubmodule) :
    ((cubicGSpan ω I).comap (cubicT0Subtype ω)) ≃ₗ[ℂ] cubicGSpan ω I where
  toFun x := ⟨x.1.1, Submodule.mem_comap.mp x.2⟩
  invFun x := ⟨⟨x.1, hle x.2⟩, Submodule.mem_comap.mpr x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def t0SubalgLinearEquivSubmodule {ω : ℂ}
    (M : Submodule ℂ (cubicT0 ω)) (hM : IsTernarySubalgebra M) :
    TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) M hM ≃ₗ[ℂ] M where
  toFun x := ⟨x.1, TernaryOmegaLieSubalgebra.mem_ofSubmodule.mp x.2⟩
  invFun x := ⟨x.1, TernaryOmegaLieSubalgebra.mem_ofSubmodule.mpr x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finrank_G234_indices (m : Fin 8) (hm : m ∈ ({1, 2, 3} : Finset (Fin 8))) :
    m.val < 6 := by
  revert m hm; decide

private theorem finrank_G156_indices (m : Fin 8) (hm : m ∈ ({0, 4, 5} : Finset (Fin 8))) :
    m.val < 6 := by
  revert m hm; decide

/-- Dimension `finrank ℂ (cubicT0SubalgG234 hω) = 3`. -/
theorem finrank_cubicT0SubalgG234 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Module.finrank ℂ (cubicT0SubalgG234 hω) = 3 := by
  have heq : cubicT0SubalgG234 hω ≃ₗ[ℂ] cubicGSpan ω {1, 2, 3} :=
    (t0SubalgLinearEquivSubmodule _ _).trans
      (cubicSubalgComapEquiv (cubicGSpan_le_cubicT0 finrank_G234_indices))
  rw [heq.finrank_eq, finrank_cubicGSpan]; decide

/-- Dimension `finrank ℂ (cubicT0SubalgG156 hω) = 3`. -/
theorem finrank_cubicT0SubalgG156 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Module.finrank ℂ (cubicT0SubalgG156 hω) = 3 := by
  have heq : cubicT0SubalgG156 hω ≃ₗ[ℂ] cubicGSpan ω {0, 4, 5} :=
    (t0SubalgLinearEquivSubmodule _ _).trans
      (cubicSubalgComapEquiv (cubicGSpan_le_cubicT0 finrank_G156_indices))
  rw [heq.finrank_eq, finrank_cubicGSpan]; decide

private theorem cubicSwapAut_mem_G156_iff {ω : ℂ} {X : CubicOmegaLie ω 2} :
    cubicSwapAut ω X ∈ cubicGSpan ω {0, 4, 5} ↔ X ∈ cubicGSpan ω {1, 2, 3} := by
  simp only [mem_cubicGSpan_iff, repr_cubicSwapAut, Finset.mem_insert, Finset.mem_singleton,
    not_or]
  constructor
  · rintro h m ⟨hm1, hm2, hm3⟩
    fin_cases m
    · exact h 1 ⟨by decide, by decide, by decide⟩
    · exact absurd rfl hm1
    · exact absurd rfl hm2
    · exact absurd rfl hm3
    · exact h 2 ⟨by decide, by decide, by decide⟩
    · exact h 3 ⟨by decide, by decide, by decide⟩
    · exact h 7 ⟨by decide, by decide, by decide⟩
    · exact h 6 ⟨by decide, by decide, by decide⟩
  · rintro h m ⟨hm0, hm4, hm5⟩
    fin_cases m
    · exact absurd rfl hm0
    · exact h 0 ⟨by decide, by decide, by decide⟩
    · exact h 4 ⟨by decide, by decide, by decide⟩
    · exact h 5 ⟨by decide, by decide, by decide⟩
    · exact absurd rfl hm4
    · exact absurd rfl hm5
    · exact h 7 ⟨by decide, by decide, by decide⟩
    · exact h 6 ⟨by decide, by decide, by decide⟩

/-- Explicit ternary `ω`-Lie isomorphism `⟨G₂, G₃, G₄⟩ ≃ ⟨G₁, G₅, G₆⟩` obtained by restricting
`cubicSwapAut ω`, mapping `G₂ ↦ G₁`, `G₃ ↦ G₅`, `G₄ ↦ G₆`. -/
noncomputable def cubicSubalgG234EquivG156 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    ComplexTernaryOmegaLieEquiv (cubicSubalgG234 hω) (cubicSubalgG156 hω) where
  toFun x := ⟨cubicSwapAut ω x.1, by
    change cubicSwapAut ω x.1 ∈ (cubicSubalgG156 hω).toSubmodule
    rw [toSubmodule_cubicSubalgG156 hω]
    exact cubicSwapAut_mem_G156_iff.mpr (by
      have hx := TernaryOmegaLieSubalgebra.mem_toSubmodule.mpr x.2
      rwa [toSubmodule_cubicSubalgG234 hω] at hx)⟩
  invFun y := ⟨cubicSwapAut ω y.1, by
    change cubicSwapAut ω y.1 ∈ (cubicSubalgG234 hω).toSubmodule
    rw [toSubmodule_cubicSubalgG234 hω, ← cubicSwapAut_mem_G156_iff]
    have hinvol : cubicSwapAut ω (cubicSwapAut ω y.1) = y.1 :=
      CubicOmegaLie.ext fun i j k ↦ by simp [cubicSwapAut_apply]
    rw [hinvol]
    have hy := TernaryOmegaLieSubalgebra.mem_toSubmodule.mpr y.2
    rwa [toSubmodule_cubicSubalgG156 hω] at hy⟩
  map_add' _ _ := Subtype.ext ((cubicSwapAut ω).map_add _ _)
  map_smul' _ _ := Subtype.ext ((cubicSwapAut ω).map_smul _ _)
  left_inv _ := Subtype.ext (CubicOmegaLie.ext fun i j k ↦ by simp [cubicSwapAut_apply])
  right_inv _ := Subtype.ext (CubicOmegaLie.ext fun i j k ↦ by simp [cubicSwapAut_apply])
  map_br' _ _ _ := Subtype.ext ((cubicSwapAut ω).map_br _ _ _)

@[simp] theorem coe_cubicSubalgG234EquivG156 {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (x : cubicSubalgG234 hω) :
    ((cubicSubalgG234EquivG156 hω x : cubicSubalgG156 hω) : CubicOmegaLie ω 2) =
      cubicSwapAut ω x := by
  rfl

/-- Sum decomposition `⟨G₂, G₃, G₄⟩ ⊔ ⟨G₁, G₅, G₆⟩ = (cubicT0 ω).toSubmodule`. -/
theorem cubicGSpan_G234_sup_G156 (ω : ℂ) :
    cubicGSpan ω {1, 2, 3} ⊔ cubicGSpan ω {0, 4, 5} = (cubicT0 ω).toSubmodule := by
  rw [cubicGSpan_def, cubicGSpan_def, ← Submodule.span_union, ← Set.image_union,
    ← Finset.coe_union, toSubmodule_cubicT0_eq_span]
  have hu : (({1, 2, 3} ∪ {0, 4, 5} : Finset (Fin 8)) : Set (Fin 8)) =
      ({0, 1, 2, 3, 4, 5} : Set (Fin 8)) := by
    ext m; fin_cases m <;> decide
  rw [hu]

/-- Trivial intersection `⟨G₂, G₃, G₄⟩ ⊓ ⟨G₁, G₅, G₆⟩ = ⊥`. -/
theorem cubicGSpan_G234_inf_G156 (ω : ℂ) :
    cubicGSpan ω {1, 2, 3} ⊓ cubicGSpan ω {0, 4, 5} = ⊥ := by
  rw [← disjoint_iff]
  have himg1 : cubicG ω '' (({1, 2, 3} : Finset (Fin 8)) : Set (Fin 8)) =
      (cubicGBasis ω) '' (({1, 2, 3} : Finset (Fin 8)) : Set (Fin 8)) := by
    ext x; simp
  have himg2 : cubicG ω '' (({0, 4, 5} : Finset (Fin 8)) : Set (Fin 8)) =
      (cubicGBasis ω) '' (({0, 4, 5} : Finset (Fin 8)) : Set (Fin 8)) := by
    ext x; simp
  rw [cubicGSpan_def, cubicGSpan_def, himg1, himg2]
  exact (cubicGBasis ω).linearIndependent.disjoint_span_image (by
    rw [Set.disjoint_iff]; intro m ⟨h1, h2⟩; revert m h1 h2; decide)

/-- Internal direct sum `IsCompl` inside `cubicT0 ω` (`𝔗₀ = ⟨G₂, G₃, G₄⟩ ⊕ ⟨G₁, G₅, G₆⟩`). -/
theorem isCompl_cubicT0_G234_G156 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    IsCompl (cubicT0SubalgG234 hω).toSubmodule (cubicT0SubalgG156 hω).toSubmodule := by
  rw [toSubmodule_cubicT0SubalgG234, toSubmodule_cubicT0SubalgG156, isCompl_iff]
  constructor
  · rw [disjoint_iff, ← Submodule.comap_inf, cubicGSpan_G234_inf_G156,
      Submodule.comap_bot, LinearMap.ker_eq_bot.mpr Subtype.coe_injective]
  · rw [codisjoint_iff]
    refine le_antisymm le_top fun x _ ↦ ?_
    have hx : (x : CubicOmegaLie ω 2) ∈ cubicGSpan ω {1, 2, 3} ⊔ cubicGSpan ω {0, 4, 5} := by
      rw [cubicGSpan_G234_sup_G156]; exact x.2
    rw [Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, huv⟩ := hx
    have huT0 : u ∈ cubicT0 ω := cubicGSpan_le_cubicT0 finrank_G234_indices hu
    have hvT0 : v ∈ cubicT0 ω := cubicGSpan_le_cubicT0 finrank_G156_indices hv
    rw [Submodule.mem_sup]
    refine ⟨⟨u, huT0⟩, ?_, ⟨v, hvT0⟩, ?_, Subtype.ext huv⟩
    · rw [Submodule.mem_comap, cubicT0Subtype_apply]; exact hu
    · rw [Submodule.mem_comap, cubicT0Subtype_apply]; exact hv

/-- `ℂ`-linear equivalence `𝔗₀ ≃ₗ[ℂ] (⟨G₂, G₃, G₄⟩ × ⟨G₁, G₅, G₆⟩)` witnessing Theorem 4. -/
noncomputable def cubicT0LinearEquivProd {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    cubicT0 ω ≃ₗ[ℂ] (cubicSubalgG234 hω × cubicSubalgG156 hω) :=
  let e1 : (cubicT0SubalgG234 hω).toSubmodule ≃ₗ[ℂ] cubicSubalgG234 hω :=
    (LinearEquiv.ofEq _ _ (toSubmodule_cubicT0SubalgG234 hω)).trans
      ((cubicSubalgComapEquiv (cubicGSpan_le_cubicT0 finrank_G234_indices)).trans
        ((ofSubmoduleLinearEquiv (cubicGSpan ω {1, 2, 3})
          (isTernarySubalgebra_cubicGSpan_G234 hω)).symm.trans
            (LinearEquiv.ofEq _ _ rfl)))
  let e2 : (cubicT0SubalgG156 hω).toSubmodule ≃ₗ[ℂ] cubicSubalgG156 hω :=
    (LinearEquiv.ofEq _ _ (toSubmodule_cubicT0SubalgG156 hω)).trans
      ((cubicSubalgComapEquiv (cubicGSpan_le_cubicT0 finrank_G156_indices)).trans
        ((ofSubmoduleLinearEquiv (cubicGSpan ω {0, 4, 5})
          (isTernarySubalgebra_cubicGSpan_G156 hω)).symm.trans
            (LinearEquiv.ofEq _ _ rfl)))
  (Submodule.prodEquivOfIsCompl _ _ (isCompl_cubicT0_G234_G156 hω)).symm.trans
    (LinearEquiv.prodCongr e1 e2)

/-! ### Part 2: Four-Block Direct Sum Decomposition of `𝔐ᶜ₂` -/

/-- The four 2-dimensional coordinate subspaces `⟨G₁, G₂⟩`, `⟨G₃, G₄⟩`, `⟨G₅, G₆⟩`, `⟨G₇, G₈⟩`
of `CubicOmegaLie ω 2`. -/
noncomputable def cubicFourBlocks (ω : ℂ) : Fin 4 → Submodule ℂ (CubicOmegaLie ω 2)
  | 0 => cubicGPairSpan ω 0 1
  | 1 => cubicGPairSpan ω 2 3
  | 2 => cubicGPairSpan ω 4 5
  | 3 => cubicGPairSpan ω 6 7

/-- Definitional unfolding of `cubicFourBlocks`. -/
theorem cubicFourBlocks_def (ω : ℂ) :
    cubicFourBlocks ω = fun b : Fin 4 ↦ match b with
      | 0 => cubicGPairSpan ω 0 1
      | 1 => cubicGPairSpan ω 2 3
      | 2 => cubicGPairSpan ω 4 5
      | 3 => cubicGPairSpan ω 6 7 := by
  funext b; fin_cases b <;> rfl

@[simp] theorem cubicFourBlocks_zero (ω : ℂ) : cubicFourBlocks ω 0 = cubicGPairSpan ω 0 1 := by
  rw [cubicFourBlocks_def]
@[simp] theorem cubicFourBlocks_one (ω : ℂ) : cubicFourBlocks ω 1 = cubicGPairSpan ω 2 3 := by
  rw [cubicFourBlocks_def]
@[simp] theorem cubicFourBlocks_two (ω : ℂ) : cubicFourBlocks ω 2 = cubicGPairSpan ω 4 5 := by
  rw [cubicFourBlocks_def]
@[simp] theorem cubicFourBlocks_three (ω : ℂ) : cubicFourBlocks ω 3 = cubicGPairSpan ω 6 7 := by
  rw [cubicFourBlocks_def]

private def cubicBlockFinset : Fin 4 → Finset (Fin 8)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {4, 5}
  | 3 => {6, 7}

private theorem cubicFourBlocks_eq_span (ω : ℂ) (b : Fin 4) :
    cubicFourBlocks ω b =
      Submodule.span ℂ ((cubicGBasis ω) '' (cubicBlockFinset b : Set (Fin 8))) := by
  have himg : ∀ i j : Fin 8, cubicGPairSpan ω i j =
      Submodule.span ℂ ((cubicGBasis ω) '' (({i, j} : Finset (Fin 8)) : Set (Fin 8))) :=
    fun i j ↦ by rw [cubicGPairSpan_def]; congr 1; ext x; simp
  fin_cases b
  · exact (cubicFourBlocks_zero ω).trans (himg 0 1)
  · exact (cubicFourBlocks_one ω).trans (himg 2 3)
  · exact (cubicFourBlocks_two ω).trans (himg 4 5)
  · exact (cubicFourBlocks_three ω).trans (himg 6 7)

/-- Internal direct sum decomposition `𝔐ᶜ₂ = ⟨G₁, G₂⟩ ⊕ ⟨G₃, G₄⟩ ⊕ ⟨G₅, G₆⟩ ⊕ ⟨G₇, G₈⟩`
(`preprint.tex:909–913`). -/
theorem isInternal_cubicFourBlocks (ω : ℂ) : DirectSum.IsInternal (cubicFourBlocks ω) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro b
    have hdisj : Disjoint (cubicBlockFinset b : Set (Fin 8))
        (⋃ j : Fin 4, ⋃ (_ : j ≠ b), (cubicBlockFinset j : Set (Fin 8))) := by
      rw [Set.disjoint_iff]
      intro m ⟨hm1, hm2⟩
      simp only [Set.mem_iUnion, Finset.mem_coe] at hm2
      rcases hm2 with ⟨j, hj, hm2⟩
      fin_cases b <;> fin_cases j <;> revert m hm1 hm2 hj <;> decide
    have hsp : (⨆ j : Fin 4, ⨆ (_ : j ≠ b), cubicFourBlocks ω j) =
        Submodule.span ℂ ((cubicGBasis ω) ''
          (⋃ j : Fin 4, ⋃ (_ : j ≠ b), (cubicBlockFinset j : Set (Fin 8)))) := by
      simp_rw [cubicFourBlocks_eq_span, Submodule.iSup_span, Set.image_iUnion]
    rw [cubicFourBlocks_eq_span, hsp]
    exact (cubicGBasis ω).linearIndependent.disjoint_span_image hdisj
  · have hsp : (⨆ b : Fin 4, cubicFourBlocks ω b) =
        Submodule.span ℂ ((cubicGBasis ω) ''
          (⋃ b : Fin 4, (cubicBlockFinset b : Set (Fin 8)))) := by
      simp_rw [cubicFourBlocks_eq_span, Submodule.iSup_span, Set.image_iUnion]
    have hu : (⋃ b : Fin 4, (cubicBlockFinset b : Set (Fin 8))) = Set.univ := by
      ext m; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
      fin_cases m
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨3, by decide⟩
    rw [hsp, hu, Set.image_univ, (cubicGBasis ω).span_eq]

private noncomputable def subalgCongr {ω : ℂ}
    {A B : TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω 2)}
    (hAB : A.toSubmodule = B.toSubmodule) :
    ComplexTernaryOmegaLieEquiv A B where
  toFun x := ⟨x.1, by
    rw [← TernaryOmegaLieSubalgebra.mem_toSubmodule, ← hAB,
      TernaryOmegaLieSubalgebra.mem_toSubmodule]
    exact x.2⟩
  invFun y := ⟨y.1, by
    rw [← TernaryOmegaLieSubalgebra.mem_toSubmodule, hAB,
      TernaryOmegaLieSubalgebra.mem_toSubmodule]
    exact y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  map_br' _ _ _ := rfl

/-- Each of the four coordinate blocks `cubicFourBlocks ω b` is a ternary subalgebra. -/
theorem isTernarySubalgebra_cubicFourBlocks {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (b : Fin 4) : IsTernarySubalgebra (cubicFourBlocks ω b) := by
  fin_cases b
  · change IsTernarySubalgebra (cubicFourBlocks ω 0); rw [cubicFourBlocks_zero]
    exact isTernarySubalgebra_cubicGPairSpan_of_mem_typeII hω
      (by rw [cubicTypeIIPairs_def]; decide)
  · change IsTernarySubalgebra (cubicFourBlocks ω 1); rw [cubicFourBlocks_one]
    exact isTernarySubalgebra_cubicGPairSpan_of_mem_typeII hω
      (by rw [cubicTypeIIPairs_def]; decide)
  · change IsTernarySubalgebra (cubicFourBlocks ω 2); rw [cubicFourBlocks_two]
    exact isTernarySubalgebra_cubicGPairSpan_of_mem_typeII hω
      (by rw [cubicTypeIIPairs_def]; decide)
  · change IsTernarySubalgebra (cubicFourBlocks ω 3); rw [cubicFourBlocks_three]
    exact isTernarySubalgebra_cubicGPairSpan_of_mem_abelian hω
      (by rw [cubicAbelianPairs_def]; decide)

/-- Complete algebraic identification of the four blocks of `cubicFourBlocks ω`:
each block is a 2D ternary subalgebra, blocks `0, 1, 2` are isomorphic to `TwoDimTypeII ω`, and
block `3` (`⟨G₇, G₈⟩`) is Abelian and isomorphic to `TwoDimTypeI ω`. -/
theorem cubicFourBlocks_classification {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (∀ b : Fin 4, IsTernarySubalgebra (cubicFourBlocks ω b)) ∧
    Nonempty (ComplexTernaryOmegaLieEquiv
      (TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) (cubicFourBlocks ω 0)
        (isTernarySubalgebra_cubicFourBlocks hω 0)) (TwoDimTypeII ω)) ∧
    Nonempty (ComplexTernaryOmegaLieEquiv
      (TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) (cubicFourBlocks ω 1)
        (isTernarySubalgebra_cubicFourBlocks hω 1)) (TwoDimTypeII ω)) ∧
    Nonempty (ComplexTernaryOmegaLieEquiv
      (TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) (cubicFourBlocks ω 2)
        (isTernarySubalgebra_cubicFourBlocks hω 2)) (TwoDimTypeII ω)) ∧
    ((∀ x y z : cubicFourBlocks ω 3, Ternar.br (x : CubicOmegaLie ω 2) y z = 0) ∧
      Nonempty (ComplexTernaryOmegaLieEquiv
        (TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) (cubicFourBlocks ω 3)
          (isTernarySubalgebra_cubicFourBlocks hω 3)) (TwoDimTypeI ω))) := by
  have h01 : (0, 1) ∈ cubicTypeIIPairs := by rw [cubicTypeIIPairs_def]; decide
  have h23 : (2, 3) ∈ cubicTypeIIPairs := by rw [cubicTypeIIPairs_def]; decide
  have h45 : (4, 5) ∈ cubicTypeIIPairs := by rw [cubicTypeIIPairs_def]; decide
  have h67 : (6, 7) ∈ cubicAbelianPairs := by rw [cubicAbelianPairs_def]; decide
  refine ⟨isTernarySubalgebra_cubicFourBlocks hω, ?_, ?_, ?_, ⟨fun x y z ↦ ?_, ?_⟩⟩
  · exact ⟨(subalgCongr
      (A := TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) (cubicFourBlocks ω 0)
        (isTernarySubalgebra_cubicFourBlocks hω 0))
      (B := cubicTypeIIPairSubalg hω 0 1 h01)
      (by rw [TernaryOmegaLieSubalgebra.toSubmodule_ofSubmodule, cubicFourBlocks_zero,
        toSubmodule_cubicTypeIIPairSubalg])).trans
      (cubicTypeIIPairSubalgEquivTypeII hω 0 1 h01)⟩
  · exact ⟨(subalgCongr
      (A := TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) (cubicFourBlocks ω 1)
        (isTernarySubalgebra_cubicFourBlocks hω 1))
      (B := cubicTypeIIPairSubalg hω 2 3 h23)
      (by rw [TernaryOmegaLieSubalgebra.toSubmodule_ofSubmodule, cubicFourBlocks_one,
        toSubmodule_cubicTypeIIPairSubalg])).trans
      (cubicTypeIIPairSubalgEquivTypeII hω 2 3 h23)⟩
  · exact ⟨(subalgCongr
      (A := TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) (cubicFourBlocks ω 2)
        (isTernarySubalgebra_cubicFourBlocks hω 2))
      (B := cubicTypeIIPairSubalg hω 4 5 h45)
      (by rw [TernaryOmegaLieSubalgebra.toSubmodule_ofSubmodule, cubicFourBlocks_two,
        toSubmodule_cubicTypeIIPairSubalg])).trans
      (cubicTypeIIPairSubalgEquivTypeII hω 4 5 h45)⟩
  · have h3 := cubicFourBlocks_three ω
    have hx : (x : CubicOmegaLie ω 2) ∈ cubicAbelianPairSubalg hω 6 7 h67 := by
      rw [← TernaryOmegaLieSubalgebra.mem_toSubmodule, toSubmodule_cubicAbelianPairSubalg, ← h3]
      exact x.2
    have hy : (y : CubicOmegaLie ω 2) ∈ cubicAbelianPairSubalg hω 6 7 h67 := by
      rw [← TernaryOmegaLieSubalgebra.mem_toSubmodule, toSubmodule_cubicAbelianPairSubalg, ← h3]
      exact y.2
    have hz : (z : CubicOmegaLie ω 2) ∈ cubicAbelianPairSubalg hω 6 7 h67 := by
      rw [← TernaryOmegaLieSubalgebra.mem_toSubmodule, toSubmodule_cubicAbelianPairSubalg, ← h3]
      exact z.2
    exact Subtype.ext_iff.mp (cubicAbelianPairSubalg_br_eq_zero hω 6 7 h67
      ⟨x.1, hx⟩ ⟨y.1, hy⟩ ⟨z.1, hz⟩)
  · exact ⟨(subalgCongr
      (A := TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) (cubicFourBlocks ω 3)
        (isTernarySubalgebra_cubicFourBlocks hω 3))
      (B := cubicAbelianPairSubalg hω 6 7 h67)
      (by rw [TernaryOmegaLieSubalgebra.toSubmodule_ofSubmodule, cubicFourBlocks_three,
        toSubmodule_cubicAbelianPairSubalg])).trans
      (cubicAbelianPairSubalgEquivTypeI hω 6 7 h67)⟩

end Papers.arxiv_2510_23433
