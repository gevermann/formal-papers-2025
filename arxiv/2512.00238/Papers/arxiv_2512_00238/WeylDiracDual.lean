module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. T. Cavalcanti, J. M. Hoff da Silva, "A
   unified approach to spinor duals via Clifford algebras and $G_Ω$ groups", arXiv:2512.00238
   (v1), https://arxiv.org/abs/2512.00238v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2512_00238.AlgebraicSpinors
public import Papers.arxiv_2512_00238.DiracMatrices

/-!
# Generalized Dirac Duals `Δ`, Multivector Form, and Refutation of Theorem 2.2

Formalization of Section 2 (`\label{formulacao}`, Equations (1) and (3), Theorem 2.1, and the
refutation and sharp reversal characterization of Theorem 2.2) of Cavalcanti and Hoff da
Silva (`arXiv:2512.00238v1`).

## Main declarations

* `Papers.arxiv_2512_00238.generalSpinorDual` and
  `Papers.arxiv_2512_00238.generalSpinorDual_eq_conjTranspose_mul`: the generalized spinor dual
  `ψ⋆ = (h ψ)ᴴ = ψᴴ h` (Equation (1), `\eqref{gdual}`).
* `Papers.arxiv_2512_00238.IsAdmissibleDelta`: the Hermitian-adjoint condition
  `Δᴴ γ^0 = γ^0 Δ` (Equation `\eqref{delta}`).
* `Papers.arxiv_2512_00238.isAdmissibleDelta_blockFour_iff` and
  `Papers.arxiv_2512_00238.isAdmissibleDelta_iff_entries` (**Theorem 2.1**): block structure
  `Δ = [[A, B], [C, Aᴴ]]` with `Bᴴ = B`, `Cᴴ = C`, and explicit 16-real-parameter entries.
* `Papers.arxiv_2512_00238.tauGammaZero`, `Papers.arxiv_2512_00238.bivectorSigma`, and
  `Papers.arxiv_2512_00238.multivectorExpansion`: the anti-involution `τ(X) = γ^0 Xᴴ γ^0`,
  bivector generators `σ^{μν} = (i/2)[γ^μ, γ^ν]`, and general multivector expansion
  (Equation (3), `\eqref{gen_A}`).
* `Papers.arxiv_2512_00238.tauGammaZero_weylCliffordRealHom` and
  `Papers.arxiv_2512_00238.isAdmissibleDelta_weylCliffordRealHom_iff_reverse`: sharp
  characterization of real Clifford admissibility (`reverse x = x`).
* `Papers.arxiv_2512_00238.isAdmissibleDelta_not_mul_closed`,
  `Papers.arxiv_2512_00238.theorem_2_2_disproof`, and
  `Papers.arxiv_2512_00238.isAdmissibleDelta_nonvacuity`: refutation of Theorem 2.2
  (both directions and non-closure under multiplication) together with standing non-vacuity.

## Source correspondence

* Equation (1) (`\eqref{gdual}`): `generalSpinorDual`, `generalSpinorDual_eq_conjTranspose_mul`.
* Theorem 2.1 (`thmTEMA`, `\eqref{delta}`): `IsAdmissibleDelta`, `isAdmissibleDelta_blockFour_iff`,
  `isAdmissibleDelta_iff_entries`.
* Equation (3) (`\eqref{gen_A}`): `bivectorSigma`, `multivectorExpansion`,
  `tauGammaZero_multivectorExpansion`.
* Theorem 2.2 (`thmTEMA`): `tauGammaZero`, `tauGammaZero_weylGamma`,
  `tauGammaZero_bivectorSigma`, `tauGammaZero_trivector`, `tauGammaZero_volume_and_gammaFive`,
  `tauGammaZero_weylCliffordRealHom`, `isAdmissibleDelta_weylCliffordRealHom_iff_reverse`,
  `isAdmissibleDelta_not_mul_closed`, `theorem_2_2_disproof`, `isAdmissibleDelta_nonvacuity`.

## Formalization notes

See `Papers/arxiv_2512_00238/README.md` (`## Formalization Notes`) regarding the refutation of
Theorem 2.2 (`\label{A_real}`, lines 346–369), the pseudoscalar normalization
`γ^0 γ^1 γ^2 γ^3 = i γ_5` (Equation (2) vs line 344), and the Hermitian-conjugation sign on
unscaled trivectors (lines 361–365).
-/

public section

namespace Papers.arxiv_2512_00238

open CliffordAlgebra Complex Matrix TauCeti
open scoped Matrix TensorProduct

/-! ### Generalized Dirac Dual `Δ` and Theorem 2.1 (Equation (1), `\eqref{delta}`) -/

/-- General spinor dual `ψ⋆ = (h ψ)ᴴ` for a column spinor `ψ : Matrix (Fin 4) (Fin 1) ℂ`
and matrix `h : Matrix (Fin 4) (Fin 4) ℂ` (Equation (1), `\eqref{gdual}`). -/
def generalSpinorDual (h : Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : Matrix (Fin 4) (Fin 1) ℂ) : Matrix (Fin 1) (Fin 4) ℂ :=
  (h * ψ)ᴴ

/-- Definition of `generalSpinorDual`. -/
theorem generalSpinorDual_def (h : Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : Matrix (Fin 4) (Fin 1) ℂ) :
    generalSpinorDual h ψ = (h * ψ)ᴴ := by rfl

/-- When `h` is Hermitian (`hᴴ = h`), `generalSpinorDual h ψ = ψᴴ * h`
(Equation `\eqref{gdual}`). -/
theorem generalSpinorDual_eq_conjTranspose_mul {h : Matrix (Fin 4) (Fin 4) ℂ}
    (hh : hᴴ = h) (ψ : Matrix (Fin 4) (Fin 1) ℂ) :
    generalSpinorDual h ψ = ψᴴ * h := by
  rw [generalSpinorDual_def, Matrix.conjTranspose_mul, hh]

/-- Admissibility condition `Δᴴ γ^0 = γ^0 Δ` for a dual operator `h = γ^0 Δ`
(Equation `\eqref{delta}`). -/
def IsAdmissibleDelta (Δ : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  Δᴴ * weylGamma 0 = weylGamma 0 * Δ

/-- Definition of `IsAdmissibleDelta`. -/
theorem isAdmissibleDelta_def (Δ : Matrix (Fin 4) (Fin 4) ℂ) :
    IsAdmissibleDelta Δ ↔ Δᴴ * weylGamma 0 = weylGamma 0 * Δ := by rfl

/-- `h = γ^0 Δ` is Hermitian if and only if `Δ` satisfies `Δᴴ γ^0 = γ^0 Δ`
(Equation `\eqref{delta}`). -/
theorem conjTranspose_weylGammaZero_mul_eq_iff (Δ : Matrix (Fin 4) (Fin 4) ℂ) :
    (weylGamma 0 * Δ)ᴴ = weylGamma 0 * Δ ↔ IsAdmissibleDelta Δ := by
  rw [Matrix.conjTranspose_mul, weylGamma_zero_conjTranspose, isAdmissibleDelta_def]

/-- **Theorem 2.1**: A block matrix `Δ = [[A, B], [C, D]]` satisfies `Δᴴ γ^0 = γ^0 Δ` if and only
if `D = Aᴴ`, `Bᴴ = B`, and `Cᴴ = C`. -/
theorem isAdmissibleDelta_blockFour_iff (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    IsAdmissibleDelta (blockFour A B C D) ↔ D = Aᴴ ∧ Bᴴ = B ∧ Cᴴ = C := by
  rw [isAdmissibleDelta_def, weylGamma_zero_eq, blockFour_conjTranspose, blockFour_mul,
    blockFour_mul]
  simp only [zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        [simpa using (congrFun (congrFun h 0) 2).symm;
         simpa using (congrFun (congrFun h 0) 3).symm;
         simpa using (congrFun (congrFun h 1) 2).symm;
         simpa using (congrFun (congrFun h 1) 3).symm]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        [simpa using congrFun (congrFun h 2) 2;
         simpa using congrFun (congrFun h 2) 3;
         simpa using congrFun (congrFun h 3) 2;
         simpa using congrFun (congrFun h 3) 3]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        [simpa using congrFun (congrFun h 0) 0;
         simpa using congrFun (congrFun h 0) 1;
         simpa using congrFun (congrFun h 1) 0;
         simpa using congrFun (congrFun h 1) 1]
  · rintro ⟨rfl, hB, hC⟩
    rw [hB, hC, Matrix.conjTranspose_conjTranspose]

/-- **Theorem 2.1 (Explicit 16-real-parameter entry form)**: `IsAdmissibleDelta Δ` holds if and
only if `Δ` has the explicit entrywise structure of Section 2 (`a₁₃, a₃₁, a₂₄, a₄₂ ∈ ℝ`). -/
theorem isAdmissibleDelta_iff_entries (Δ : Matrix (Fin 4) (Fin 4) ℂ) :
    IsAdmissibleDelta Δ ↔
      (Δ 0 2).im = 0 ∧ (Δ 2 0).im = 0 ∧ (Δ 1 3).im = 0 ∧ (Δ 3 1).im = 0 ∧
      Δ 1 2 = star (Δ 0 3) ∧ Δ 3 0 = star (Δ 2 1) ∧
      Δ 2 2 = star (Δ 0 0) ∧ Δ 2 3 = star (Δ 1 0) ∧
      Δ 3 2 = star (Δ 0 1) ∧ Δ 3 3 = star (Δ 1 1) := by
  have hdecomp : Δ = blockFour
      (matTwo (Δ 0 0) (Δ 0 1) (Δ 1 0) (Δ 1 1))
      (matTwo (Δ 0 2) (Δ 0 3) (Δ 1 2) (Δ 1 3))
      (matTwo (Δ 2 0) (Δ 2 1) (Δ 3 0) (Δ 3 1))
      (matTwo (Δ 2 2) (Δ 2 3) (Δ 3 2) (Δ 3 3)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;> simp
  conv_lhs => rw [hdecomp, isAdmissibleDelta_blockFour_iff]
  constructor
  · rintro ⟨hD, hB, hC⟩
    have e02 := congrFun (congrFun hB 0) 0
    have e13 := congrFun (congrFun hB 1) 1
    have e12 := congrFun (congrFun hB 1) 0
    have e20 := congrFun (congrFun hC 0) 0
    have e31 := congrFun (congrFun hC 1) 1
    have e30 := congrFun (congrFun hC 1) 0
    have e22 := congrFun (congrFun hD 0) 0
    have e23 := congrFun (congrFun hD 0) 1
    have e32 := congrFun (congrFun hD 1) 0
    have e33 := congrFun (congrFun hD 1) 1
    simp only [Matrix.conjTranspose_apply, matTwo_apply_zero_zero, matTwo_apply_zero_one,
      matTwo_apply_one_zero, matTwo_apply_one_one] at e02 e13 e12 e20 e31 e30 e22 e23 e32 e33
    refine ⟨?_, ?_, ?_, ?_, e12.symm, e30.symm, e22, e23, e32, e33⟩
    · have := congrArg Complex.im e02
      simp at this
      linarith
    · have := congrArg Complex.im e20
      simp at this
      linarith
    · have := congrArg Complex.im e13
      simp at this
      linarith
    · have := congrArg Complex.im e31
      simp at this
      linarith
  · rintro ⟨h02, h20, h13, h31, h12, h30, h22, h23, h32, h33⟩
    have s02 : starRingEnd ℂ (Δ 0 2) = Δ 0 2 := Complex.ext rfl (by simp [h02])
    have s20 : starRingEnd ℂ (Δ 2 0) = Δ 2 0 := Complex.ext rfl (by simp [h20])
    have s13 : starRingEnd ℂ (Δ 1 3) = Δ 1 3 := Complex.ext rfl (by simp [h13])
    have s31 : starRingEnd ℂ (Δ 3 1) = Δ 3 1 := Complex.ext rfl (by simp [h31])
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> dsimp <;> simp [h22, h23, h32, h33]
    · ext i j
      fin_cases i <;> fin_cases j <;> dsimp <;> simp [Complex.star_def, s02, s13, h12]
    · ext i j
      fin_cases i <;> fin_cases j <;> dsimp <;> simp [Complex.star_def, s20, s31, h30]

/-! ### Multivector Action of `τ(X) = γ^0 Xᴴ γ^0` (Equation (3) and Theorem 2.2) -/

/-- The conjugate-linear anti-involution `τ(X) = γ^0 Xᴴ γ^0` on `M_4(ℂ)` characterizing
admissible dual operators `Δ` via `τ(Δ) = Δ`. -/
def tauGammaZero (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  weylGamma 0 * Xᴴ * weylGamma 0

/-- Definition of `tauGammaZero`. -/
theorem tauGammaZero_def (X : Matrix (Fin 4) (Fin 4) ℂ) :
    tauGammaZero X = weylGamma 0 * Xᴴ * weylGamma 0 := by rfl

/-- `IsAdmissibleDelta Δ` is equivalent to `tauGammaZero Δ = Δ`. -/
theorem isAdmissibleDelta_iff_tauGammaZero (Δ : Matrix (Fin 4) (Fin 4) ℂ) :
    IsAdmissibleDelta Δ ↔ tauGammaZero Δ = Δ := by
  rw [isAdmissibleDelta_def, tauGammaZero_def]
  constructor
  · intro h
    rw [mul_assoc, h, ← mul_assoc, weylGamma_zero_mul_self, one_mul]
  · intro h
    calc
      Δᴴ * weylGamma 0 = weylGamma 0 * (weylGamma 0 * Δᴴ * weylGamma 0) := by
          simp only [← mul_assoc, weylGamma_zero_mul_self, one_mul]
      _ = weylGamma 0 * Δ := by rw [h]

/-- `tauGammaZero` is an involution. -/
@[simp]
theorem tauGammaZero_involutive (X : Matrix (Fin 4) (Fin 4) ℂ) :
    tauGammaZero (tauGammaZero X) = X := by
  simp only [tauGammaZero_def, Matrix.conjTranspose_mul, weylGamma_zero_conjTranspose,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc (weylGamma 0) (weylGamma 0), weylGamma_zero_mul_self, one_mul, mul_one]

/-- `tauGammaZero` reverses multiplication. -/
theorem tauGammaZero_mul (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    tauGammaZero (X * Y) = tauGammaZero Y * tauGammaZero X := by
  simp only [tauGammaZero_def, Matrix.conjTranspose_mul]
  calc
    weylGamma 0 * (Yᴴ * Xᴴ) * weylGamma 0
        = (weylGamma 0 * Yᴴ * weylGamma 0) * (weylGamma 0 * Xᴴ * weylGamma 0) := by
            simp only [mul_assoc, ← mul_assoc (weylGamma 0) (weylGamma 0),
              weylGamma_zero_mul_self, one_mul]

/-- `tauGammaZero` is conjugate-linear (`τ(z • X) = star z • τ(X)`). -/
@[simp]
theorem tauGammaZero_smul (z : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    tauGammaZero (z • X) = star z • tauGammaZero X := by
  simp [tauGammaZero_def, Matrix.conjTranspose_smul]

/-- `tauGammaZero` is `ℝ`-linear (`τ(r • X) = r • τ(X)`). -/
theorem tauGammaZero_smul_real (r : ℝ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    tauGammaZero (r • X) = r • tauGammaZero X := by
  rw [← Complex.coe_smul, tauGammaZero_smul, Complex.star_def, Complex.conj_ofReal,
    Complex.coe_smul]

/-- `tauGammaZero` preserves `0`. -/
@[simp]
theorem tauGammaZero_zero : tauGammaZero 0 = 0 := by
  simp [tauGammaZero_def]

/-- `tauGammaZero` is additive. -/
@[simp]
theorem tauGammaZero_add (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    tauGammaZero (X + Y) = tauGammaZero X + tauGammaZero Y := by
  simp [tauGammaZero_def, Matrix.conjTranspose_add, mul_add, add_mul]

/-- `tauGammaZero` commutes with negation. -/
@[simp]
theorem tauGammaZero_neg (X : Matrix (Fin 4) (Fin 4) ℂ) :
    tauGammaZero (-X) = -tauGammaZero X := by
  simp [tauGammaZero_def]

/-- `tauGammaZero` commutes with subtraction. -/
@[simp]
theorem tauGammaZero_sub (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    tauGammaZero (X - Y) = tauGammaZero X - tauGammaZero Y := by
  simp [tauGammaZero_def, Matrix.conjTranspose_sub, mul_sub, sub_mul]

/-- `tauGammaZero` fixes `1`. -/
@[simp]
theorem tauGammaZero_one : tauGammaZero 1 = 1 := by
  simp [tauGammaZero_def]

/-- `tauGammaZero` fixes every `γ^μ` (grade 1). -/
@[simp]
theorem tauGammaZero_weylGamma (μ : Fin 4) : tauGammaZero (weylGamma μ) = weylGamma μ :=
  weylGammaZero_mul_conjTranspose_mul_weylGammaZero μ

/-- The bivector generators `σ^{μν} = (i/2)[γ^μ, γ^ν]` (Equation (3)). -/
noncomputable def bivectorSigma (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (I / 2) • (weylGamma μ * weylGamma ν - weylGamma ν * weylGamma μ)

/-- Definition of `bivectorSigma`. -/
theorem bivectorSigma_def (μ ν : Fin 4) :
    bivectorSigma μ ν = (I / 2) • (weylGamma μ * weylGamma ν - weylGamma ν * weylGamma μ) := by rfl

/-- For `μ ≠ ν`, `σ^{μν} = i γ^μ γ^ν`. -/
theorem bivectorSigma_eq_I_smul_mul {μ ν : Fin 4} (hμν : μ ≠ ν) :
    bivectorSigma μ ν = I • (weylGamma μ * weylGamma ν) := by
  have hac : weylGamma ν * weylGamma μ = -(weylGamma μ * weylGamma ν) := by
    have h := weylGamma_anticomm ν μ
    simp only [hμν.symm, ↓reduceIte, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [bivectorSigma_def, hac, sub_neg_eq_add, ← two_smul ℂ (weylGamma μ * weylGamma ν), smul_smul]
  have hc : (I / 2 : ℂ) * 2 = I := by ring
  rw [hc]

/-- `tauGammaZero` fixes every bivector generator `σ^{μν}` (grade 2). -/
@[simp]
theorem tauGammaZero_bivectorSigma (μ ν : Fin 4) :
    tauGammaZero (bivectorSigma μ ν) = bivectorSigma μ ν := by
  rw [bivectorSigma_def, tauGammaZero_smul]
  have hstar : star (I / 2 : ℂ) = -(I / 2) := by
    simp [div_eq_mul_inv]
  rw [hstar, tauGammaZero_sub, tauGammaZero_mul, tauGammaZero_mul,
    tauGammaZero_weylGamma, tauGammaZero_weylGamma, neg_smul, ← smul_neg, neg_sub]

/-- For distinct indices `μ, ν, δ`, `γ^μ γ^ν γ^δ` is negated by `tauGammaZero`, while the
Hermitian-covariant trivector basis element `i γ^μ γ^ν γ^δ` is fixed by `tauGammaZero`. -/
theorem tauGammaZero_trivector {μ ν δ : Fin 4} (hμν : μ ≠ ν) (hνδ : ν ≠ δ) (hμδ : μ ≠ δ) :
    tauGammaZero (weylGamma μ * weylGamma ν * weylGamma δ) =
      -(weylGamma μ * weylGamma ν * weylGamma δ) ∧
    tauGammaZero (I • (weylGamma μ * weylGamma ν * weylGamma δ)) =
      I • (weylGamma μ * weylGamma ν * weylGamma δ) := by
  have hac1 : weylGamma ν * weylGamma μ = -(weylGamma μ * weylGamma ν) := by
    have h := weylGamma_anticomm ν μ
    simp only [hμν.symm, ↓reduceIte, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hac2 : weylGamma δ * weylGamma μ = -(weylGamma μ * weylGamma δ) := by
    have h := weylGamma_anticomm δ μ
    simp only [hμδ.symm, ↓reduceIte, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hac3 : weylGamma δ * weylGamma ν = -(weylGamma ν * weylGamma δ) := by
    have h := weylGamma_anticomm δ ν
    simp only [hνδ.symm, ↓reduceIte, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hraw : tauGammaZero (weylGamma μ * weylGamma ν * weylGamma δ) =
      -(weylGamma μ * weylGamma ν * weylGamma δ) := by
    rw [tauGammaZero_mul, tauGammaZero_mul, tauGammaZero_weylGamma, tauGammaZero_weylGamma,
      tauGammaZero_weylGamma]
    calc
      weylGamma δ * (weylGamma ν * weylGamma μ)
          = weylGamma δ * (-(weylGamma μ * weylGamma ν)) := by rw [hac1]
      _ = -((weylGamma δ * weylGamma μ) * weylGamma ν) := by simp only [mul_neg, mul_assoc]
      _ = -((-(weylGamma μ * weylGamma δ)) * weylGamma ν) := by rw [hac2]
      _ = weylGamma μ * (weylGamma δ * weylGamma ν) := by simp only [neg_mul, neg_neg, mul_assoc]
      _ = weylGamma μ * (-(weylGamma ν * weylGamma δ)) := by rw [hac3]
      _ = -(weylGamma μ * weylGamma ν * weylGamma δ) := by simp only [mul_neg, mul_assoc]
  refine ⟨hraw, ?_⟩
  rw [tauGammaZero_smul, Complex.star_def, Complex.conj_I, hraw, neg_smul, smul_neg, neg_neg]

/-- `tauGammaZero` fixes the pseudoscalar `γ^0 γ^1 γ^2 γ^3` (grade 4), whereas
`tauGammaZero γ_5 = -γ_5`. -/
theorem tauGammaZero_volume_and_gammaFive :
    tauGammaZero (weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3) =
      weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3 ∧
    tauGammaZero weylGammaFive = -weylGammaFive := by
  have h5 : tauGammaZero weylGammaFive = -weylGammaFive := by
    rw [tauGammaZero_def, weylGammaFive_def, weylGamma_zero_eq, blockFour_conjTranspose,
      blockFour_mul, blockFour_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;> simp
  refine ⟨?_, h5⟩
  rw [weylGamma_ordered_prod_eq_I_smul_weylGammaFive, tauGammaZero_smul, Complex.star_def,
    Complex.conj_I, h5, neg_smul, smul_neg, neg_neg]

/-- General multivector expansion in `M_4(ℂ)` over
`{1, γ^μ, σ^{μν}, γ^μ γ^ν γ^δ, γ^5}` with `γ^5 = γ^0 γ^1 γ^2 γ^3`
(Equation (3), `\eqref{gen_A}`, line 344). -/
noncomputable def multivectorExpansion (α β : ℂ) (a : Fin 4 → ℂ)
    (B : Fin 4 → Fin 4 → ℂ) (c : Fin 4 → Fin 4 → Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  α • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
    (∑ μ : Fin 4, a μ • weylGamma μ) +
    (∑ μ : Fin 4, ∑ ν : Fin 4, B μ ν • bivectorSigma μ ν) +
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4,
      if μ ≠ ν ∧ ν ≠ δ ∧ μ ≠ δ then
        c μ ν δ • (weylGamma μ * weylGamma ν * weylGamma δ)
      else 0) +
    β • (weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3)

/-- Definition of `multivectorExpansion`. -/
theorem multivectorExpansion_def (α β : ℂ) (a : Fin 4 → ℂ)
    (B : Fin 4 → Fin 4 → ℂ) (c : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    multivectorExpansion α β a B c =
      α • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (∑ μ : Fin 4, a μ • weylGamma μ) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, B μ ν • bivectorSigma μ ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4,
          if μ ≠ ν ∧ ν ≠ δ ∧ μ ≠ δ then
            c μ ν δ • (weylGamma μ * weylGamma ν * weylGamma δ)
          else 0) +
        β • (weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3) := by rfl

private lemma tauGammaZero_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 4) (Fin 4) ℂ) :
    tauGammaZero (∑ x ∈ s, f x) = ∑ x ∈ s, tauGammaZero (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Action of `τ(X) = γ^0 Xᴴ γ^0` on Equation (3) (`\eqref{gen_A}`, with
`γ^5 = γ^0 γ^1 γ^2 γ^3` from line 344): it conjugates all coefficients, fixes
`{1, γ^μ, σ^{μν}, γ^5}`, and negates unscaled trivectors `γ^μ γ^ν γ^δ`. -/
theorem tauGammaZero_multivectorExpansion (α β : ℂ) (a : Fin 4 → ℂ)
    (B : Fin 4 → Fin 4 → ℂ) (c : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    tauGammaZero (multivectorExpansion α β a B c) =
      star α • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (∑ μ : Fin 4, star (a μ) • weylGamma μ) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, star (B μ ν) • bivectorSigma μ ν) -
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4,
          if μ ≠ ν ∧ ν ≠ δ ∧ μ ≠ δ then
            star (c μ ν δ) • (weylGamma μ * weylGamma ν * weylGamma δ)
          else 0) +
        star β • (weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3) := by
  rw [multivectorExpansion_def]
  simp only [tauGammaZero_add, tauGammaZero_smul, tauGammaZero_one, tauGammaZero_sum,
    tauGammaZero_weylGamma, tauGammaZero_bivectorSigma, tauGammaZero_volume_and_gammaFive.1,
    sub_eq_add_neg, add_assoc]
  congr 4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  split_ifs with h
  · rw [tauGammaZero_smul, (tauGammaZero_trivector h.1 h.2.1 h.2.2).1, smul_neg]
  · simp

/-! ### Sharp Reversal Law, Non-Vacuity, and Disproof of Theorem 2.2 -/

/-- Under the Weyl representation `Cl(1,3) →ₐ[ℝ] M_4(ℂ)`, the adjoint involution
`τ(X) = γ^0 Xᴴ γ^0` corresponds exactly to Clifford reversal `CliffordAlgebra.reverse`. -/
theorem tauGammaZero_weylCliffordRealHom (x : CliffordOneThree) :
    tauGammaZero (weylCliffordRealHom x) =
      weylCliffordRealHom (reverse (Q := realCliffordForm 1 3) x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      have hr : (reverse (Q := realCliffordForm 1 3)) (algebraMap ℝ CliffordOneThree r) =
          algebraMap ℝ CliffordOneThree r := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, reverse.map_one]
      rw [hr, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, tauGammaZero_smul_real,
        tauGammaZero_one]
  | ι v =>
      have hv : v = ∑ μ : Fin 4, v μ • Pi.single μ (1 : ℝ) := by
        ext μ
        fin_cases μ <;> simp [Fin.sum_univ_four]
      have hv_rev : reverse (Q := realCliffordForm 1 3) (ι (realCliffordForm 1 3) v) =
          ι (realCliffordForm 1 3) v := reverse_ι v
      rw [hv_rev, hv, map_sum, map_sum, tauGammaZero_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, map_smul, weylCliffordRealHom_ι_single, tauGammaZero_smul_real,
        tauGammaZero_weylGamma]
  | mul a b iha ihb =>
      rw [map_mul, reverse.map_mul, map_mul, tauGammaZero_mul, iha, ihb]
  | add a b iha ihb =>
      rw [map_add, map_add, map_add, tauGammaZero_add, iha, ihb]

/-- An element `weylCliffordRealHom x` of the real Clifford algebra `Cl(1,3) ↪ M_4(ℂ)` is
admissible (`IsAdmissibleDelta`) if and only if `x` is invariant under Clifford reversal
(`reverse x = x`). -/
theorem isAdmissibleDelta_weylCliffordRealHom_iff_reverse (x : CliffordOneThree) :
    IsAdmissibleDelta (weylCliffordRealHom x) ↔
      reverse (Q := realCliffordForm 1 3) x = x := by
  rw [isAdmissibleDelta_iff_tauGammaZero, tauGammaZero_weylCliffordRealHom,
    weylCliffordRealHom_injective.eq_iff]

private lemma weylCliffordBasis_sq (μ : Fin 4) :
    ι (realCliffordForm 1 3) (Pi.single μ 1) * ι (realCliffordForm 1 3) (Pi.single μ 1) =
      algebraMap ℝ CliffordOneThree (realCliffordWeight 1 3 μ) := by
  rw [ι_sq_scalar, realCliffordForm_apply_single, one_pow, mul_one]

private lemma weylGamma_sq_of_pos {μ : Fin 4} (hμ : 1 ≤ (μ : ℕ)) :
    weylGamma μ * weylGamma μ = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := weylGamma_anticomm μ μ
  simp only [↓reduceIte, realCliffordWeight_of_le (p := 1) (q := 3) (i := μ) hμ] at h
  have h2 : (2 : ℂ) • (weylGamma μ * weylGamma μ) =
      (2 : ℂ) • (-1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    calc
      (2 : ℂ) • (weylGamma μ * weylGamma μ)
          = weylGamma μ * weylGamma μ + weylGamma μ * weylGamma μ := two_smul _ _
      _ = (2 * (-1 : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by simpa using h
      _ = (2 : ℂ) • (-1 : Matrix (Fin 4) (Fin 4) ℂ) := by
            rw [mul_neg, mul_one, neg_smul, smul_neg]
  exact smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) (two_ne_zero : (2 : ℂ) ≠ 0) h2

private lemma bivectorSigma_zero_pos_sq {μ : Fin 4} (h0μ : (0 : Fin 4) ≠ μ) (hμ : 1 ≤ (μ : ℕ)) :
    bivectorSigma 0 μ * bivectorSigma 0 μ = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h0 : bivectorSigma 0 μ = I • (weylGamma 0 * weylGamma μ) :=
    bivectorSigma_eq_I_smul_mul h0μ
  have hswap : weylGamma μ * weylGamma 0 = -(weylGamma 0 * weylGamma μ) := by
    have h := weylGamma_anticomm μ 0
    simp only [h0μ.symm, ↓reduceIte, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hprod_sq : (weylGamma 0 * weylGamma μ) * (weylGamma 0 * weylGamma μ) = 1 := by
    calc
      (weylGamma 0 * weylGamma μ) * (weylGamma 0 * weylGamma μ)
          = weylGamma 0 * (weylGamma μ * weylGamma 0) * weylGamma μ := by simp only [mul_assoc]
      _ = weylGamma 0 * (-(weylGamma 0 * weylGamma μ)) * weylGamma μ := by rw [hswap]
      _ = -((weylGamma 0 * weylGamma 0) * (weylGamma μ * weylGamma μ)) := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(1 * (-1)) := by rw [weylGamma_zero_mul_self, weylGamma_sq_of_pos hμ]
      _ = 1 := by simp
  rw [h0, smul_mul_smul_comm, I_mul_I, hprod_sq, neg_smul, one_smul]

private lemma bivectorSigma_zero_one_sq :
    bivectorSigma 0 1 * bivectorSigma 0 1 = -(1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  bivectorSigma_zero_pos_sq (by decide) (by decide)

private lemma bivectorSigma_zero_one_not_mem_range :
    bivectorSigma 0 1 ∉ Set.range weylCliffordRealHom := by
  rintro ⟨x, hx⟩
  let e₀ : CliffordOneThree := ι (realCliffordForm 1 3) (Pi.single 0 1)
  let e₁ : CliffordOneThree := ι (realCliffordForm 1 3) (Pi.single 1 1)
  have hbiv : bivectorSigma 0 1 = I • (weylGamma 0 * weylGamma 1) :=
    bivectorSigma_eq_I_smul_mul (by decide)
  have hEq : complexCliffordOneThreeEquivMatrixFour (1 ⊗ₜ[ℝ] x) =
      complexCliffordOneThreeEquivMatrixFour (I ⊗ₜ[ℝ] (e₀ * e₁)) := by
    simp only [complexCliffordOneThreeEquivMatrixFour_apply,
      complexCliffordOneThreeToMatrixFour_tmul, one_smul, hx, hbiv]
    congr 1
    simp [e₀, e₁]
  have hten : (1 : ℂ) ⊗ₜ[ℝ] x = I ⊗ₜ[ℝ] (e₀ * e₁) :=
    complexCliffordOneThreeEquivMatrixFour.injective hEq
  let reMap : ℂ →ₗ[ℝ] ℝ :=
    { toFun := Complex.re
      map_add' := Complex.add_re
      map_smul' := fun r z => by simp }
  have hx0 : x = 0 := by
    have hre := congrArg (TensorProduct.lid ℝ CliffordOneThree)
      (congrArg (reMap.rTensor CliffordOneThree) hten)
    simpa [reMap] using hre
  have hzero : bivectorSigma 0 1 = 0 := by
    rw [← hx, hx0, map_zero]
  have hbad : (0 : Matrix (Fin 4) (Fin 4) ℂ) = -1 := by
    calc
      (0 : Matrix (Fin 4) (Fin 4) ℂ) = bivectorSigma 0 1 * bivectorSigma 0 1 := by simp [hzero]
      _ = -1 := bivectorSigma_zero_one_sq
  have : (0 : ℂ) = -1 := congrFun (congrFun hbad 0) 0
  norm_num at this

private lemma clifford_e1_mul_e2_sq :
    let e₁₂ := ι (realCliffordForm 1 3) (Pi.single 1 1) * ι (realCliffordForm 1 3) (Pi.single 2 1)
    e₁₂ * e₁₂ = -1 := by
  let e₁ : CliffordOneThree := ι (realCliffordForm 1 3) (Pi.single 1 1)
  let e₂ : CliffordOneThree := ι (realCliffordForm 1 3) (Pi.single 2 1)
  have he₁_sq : e₁ * e₁ = -1 := by
    simpa [e₁, realCliffordWeight_of_le (p := 1) (q := 3) (i := (1 : Fin 4)) (by decide)]
      using weylCliffordBasis_sq 1
  have he₂_sq : e₂ * e₂ = -1 := by
    simpa [e₂, realCliffordWeight_of_le (p := 1) (q := 3) (i := (2 : Fin 4)) (by decide)]
      using weylCliffordBasis_sq 2
  have hac : e₂ * e₁ = -(e₁ * e₂) := by
    have h := clifford_anticomm 1 3 (Pi.single 2 1) (Pi.single 1 1)
    have hpol : QuadraticMap.polar (realCliffordForm 1 3) (Pi.single 2 1) (Pi.single 1 1) = 0 := by
      rw [polar_realCliffordForm_single]
      simp
    rw [hpol, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  calc
    (e₁ * e₂) * (e₁ * e₂) = e₁ * (e₂ * e₁) * e₂ := by simp only [mul_assoc]
    _ = e₁ * (-(e₁ * e₂)) * e₂ := by rw [hac]
    _ = -((e₁ * e₁) * (e₂ * e₂)) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -((-1) * (-1)) := by rw [he₁_sq, he₂_sq]
    _ = -1 := by simp

private lemma clifford_e1_mul_e2_not_admissible :
    ¬ IsAdmissibleDelta
      (weylCliffordRealHom
        (ι (realCliffordForm 1 3) (Pi.single 1 1) * ι (realCliffordForm 1 3) (Pi.single 2 1))) := by
  let e₁ : CliffordOneThree := ι (realCliffordForm 1 3) (Pi.single 1 1)
  let e₂ : CliffordOneThree := ι (realCliffordForm 1 3) (Pi.single 2 1)
  have hac : e₂ * e₁ = -(e₁ * e₂) := by
    have h := clifford_anticomm 1 3 (Pi.single 2 1) (Pi.single 1 1)
    have hpol : QuadraticMap.polar (realCliffordForm 1 3) (Pi.single 2 1) (Pi.single 1 1) = 0 := by
      rw [polar_realCliffordForm_single]
      simp
    rw [hpol, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hrev_ne : reverse (Q := realCliffordForm 1 3) (e₁ * e₂) ≠ e₁ * e₂ := by
    intro h
    rw [reverse.map_mul, reverse_ι, reverse_ι] at h
    change e₂ * e₁ = e₁ * e₂ at h
    rw [hac] at h
    have h2 : (2 : ℝ) • (e₁ * e₂) = (2 : ℝ) • (0 : CliffordOneThree) := by
      calc
        (2 : ℝ) • (e₁ * e₂) = e₁ * e₂ + e₁ * e₂ := two_smul _ _
        _ = (e₁ * e₂) + (-(e₁ * e₂)) := congrArg (e₁ * e₂ + ·) h.symm
        _ = 0 := add_neg_cancel _
        _ = (2 : ℝ) • (0 : CliffordOneThree) := (smul_zero _).symm
    have hz : e₁ * e₂ = 0 := smul_right_injective CliffordOneThree (two_ne_zero : (2 : ℝ) ≠ 0) h2
    have hbad : (0 : CliffordOneThree) = -1 := by
      calc
        (0 : CliffordOneThree) = (e₁ * e₂) * (e₁ * e₂) := by simp [hz]
        _ = -1 := clifford_e1_mul_e2_sq
    have hm : weylCliffordRealHom (0 : CliffordOneThree) = weylCliffordRealHom (-1) :=
      congrArg weylCliffordRealHom hbad
    rw [map_zero, map_neg, map_one] at hm
    have : (0 : ℂ) = -1 := congrFun (congrFun hm 0) 0
    norm_num at this
  rw [isAdmissibleDelta_weylCliffordRealHom_iff_reverse]
  exact hrev_ne

/-- Admissible dual operators are not closed under matrix multiplication: `σ^{01}` and `σ^{02}`
are invertible and admissible, whereas their product `σ^{01} σ^{02} = γ^1 γ^2` fails
`IsAdmissibleDelta`. -/
theorem isAdmissibleDelta_not_mul_closed :
    ∃ Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ,
      IsUnit Δ₁ ∧ IsUnit Δ₂ ∧ IsAdmissibleDelta Δ₁ ∧ IsAdmissibleDelta Δ₂ ∧
      ¬ IsAdmissibleDelta (Δ₁ * Δ₂) := by
  have h01 : bivectorSigma 0 1 = I • (weylGamma 0 * weylGamma 1) :=
    bivectorSigma_eq_I_smul_mul (by decide)
  have h02 : bivectorSigma 0 2 = I • (weylGamma 0 * weylGamma 2) :=
    bivectorSigma_eq_I_smul_mul (by decide)
  have h10 : weylGamma 1 * weylGamma 0 = -(weylGamma 0 * weylGamma 1) := by
    have h := weylGamma_anticomm 1 0
    simp only [Fin.reduceEq, ↓reduceIte, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hprod : bivectorSigma 0 1 * bivectorSigma 0 2 = weylGamma 1 * weylGamma 2 := by
    rw [h01, h02, smul_mul_smul_comm, I_mul_I]
    calc
      (-1 : ℂ) • ((weylGamma 0 * weylGamma 1) * (weylGamma 0 * weylGamma 2))
          = -(weylGamma 0 * (weylGamma 1 * weylGamma 0) * weylGamma 2) := by
              simp only [neg_smul, one_smul, mul_assoc]
      _ = -(weylGamma 0 * (-(weylGamma 0 * weylGamma 1)) * weylGamma 2) := by rw [h10]
      _ = (weylGamma 0 * weylGamma 0) * weylGamma 1 * weylGamma 2 := by
            simp only [mul_neg, neg_neg, neg_mul, mul_assoc]
      _ = weylGamma 1 * weylGamma 2 := by rw [weylGamma_zero_mul_self, one_mul]
  have hu₁ : IsUnit (bivectorSigma 0 1) :=
    ⟨⟨bivectorSigma 0 1, -bivectorSigma 0 1,
      by rw [mul_neg, bivectorSigma_zero_one_sq, neg_neg],
      by rw [neg_mul, bivectorSigma_zero_one_sq, neg_neg]⟩, rfl⟩
  have h02_sq : bivectorSigma 0 2 * bivectorSigma 0 2 = -1 :=
    bivectorSigma_zero_pos_sq (by decide) (by decide)
  have hu₂ : IsUnit (bivectorSigma 0 2) :=
    ⟨⟨bivectorSigma 0 2, -bivectorSigma 0 2,
      by rw [mul_neg, h02_sq, neg_neg], by rw [neg_mul, h02_sq, neg_neg]⟩, rfl⟩
  have hnot : ¬ IsAdmissibleDelta (weylGamma 1 * weylGamma 2) := by
    have hmap :
        weylCliffordRealHom
            (ι (realCliffordForm 1 3) (Pi.single 1 1) * ι (realCliffordForm 1 3) (Pi.single 2 1)) =
          weylGamma 1 * weylGamma 2 := by
      simp
    rw [← hmap]
    exact clifford_e1_mul_e2_not_admissible
  refine ⟨bivectorSigma 0 1, bivectorSigma 0 2, hu₁, hu₂, ?_, ?_, ?_⟩
  · rw [isAdmissibleDelta_iff_tauGammaZero, tauGammaZero_bivectorSigma]
  · rw [isAdmissibleDelta_iff_tauGammaZero, tauGammaZero_bivectorSigma]
  · rw [hprod]
    exact hnot

/-- **Refutation of Theorem 2.2** (`\label{A_real}`, lines 346–369): under all standing
hypotheses (`IsAdmissibleDelta`, `IsUnit Δ` / `det Δ ≠ 0`, and the Weyl representation
`weylCliffordRealHom : Cl(1,3) →ₐ[ℝ] M_4(ℂ)`), neither correspondence holds:
1. There exists an invertible admissible dual matrix (`σ^{01} = i γ^0 γ^1`) outside the image of
   `Cl(1,3)`;
2. There exists a unit `u ∈ Cl(1,3)ˣ` (`e₁ e₂`) whose matrix image `γ^1 γ^2` violates
   `IsAdmissibleDelta`;
3. Admissible invertible `Δ` matrices are not closed under multiplication. -/
theorem theorem_2_2_disproof :
    (∃ Δ : Matrix (Fin 4) (Fin 4) ℂ,
      IsUnit Δ ∧ Δ.det ≠ 0 ∧ IsAdmissibleDelta Δ ∧ Δ ∉ Set.range weylCliffordRealHom) ∧
    (∃ u : CliffordOneThreeˣ, ¬ IsAdmissibleDelta (weylCliffordRealHom (u : CliffordOneThree))) ∧
    (∃ Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ,
      IsUnit Δ₁ ∧ IsUnit Δ₂ ∧ IsAdmissibleDelta Δ₁ ∧ IsAdmissibleDelta Δ₂ ∧
      ¬ IsAdmissibleDelta (Δ₁ * Δ₂)) := by
  have hΔ_unit : IsUnit (bivectorSigma 0 1) :=
    ⟨⟨bivectorSigma 0 1, -bivectorSigma 0 1,
      by rw [mul_neg, bivectorSigma_zero_one_sq, neg_neg],
      by rw [neg_mul, bivectorSigma_zero_one_sq, neg_neg]⟩, rfl⟩
  have hΔ_det : (bivectorSigma 0 1).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (bivectorSigma 0 1)).mp hΔ_unit).ne_zero
  let e₁₂ : CliffordOneThree :=
    ι (realCliffordForm 1 3) (Pi.single 1 1) * ι (realCliffordForm 1 3) (Pi.single 2 1)
  let u : CliffordOneThreeˣ :=
    ⟨e₁₂, -e₁₂,
      by rw [mul_neg, clifford_e1_mul_e2_sq, neg_neg],
      by rw [neg_mul, clifford_e1_mul_e2_sq, neg_neg]⟩
  refine ⟨⟨bivectorSigma 0 1, hΔ_unit, hΔ_det, ?_, bivectorSigma_zero_one_not_mem_range⟩,
    ⟨u, clifford_e1_mul_e2_not_admissible⟩, isAdmissibleDelta_not_mul_closed⟩
  rw [isAdmissibleDelta_iff_tauGammaZero, tauGammaZero_bivectorSigma]

/-- Standing-hypothesis non-vacuity for Section 2 (`IsAdmissibleDelta`, `IsUnit Δ`, `det Δ ≠ 0`):
both `γ^0` (inside `Set.range weylCliffordRealHom`) and `σ^{01}` (outside
`Set.range weylCliffordRealHom`) are non-identity invertible admissible dual operators. -/
theorem isAdmissibleDelta_nonvacuity :
    ∃ Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ,
      Δ₁ ≠ 1 ∧ IsUnit Δ₁ ∧ Δ₁.det ≠ 0 ∧ IsAdmissibleDelta Δ₁ ∧
        Δ₁ ∈ Set.range weylCliffordRealHom ∧
      Δ₂ ≠ 1 ∧ IsUnit Δ₂ ∧ Δ₂.det ≠ 0 ∧ IsAdmissibleDelta Δ₂ ∧
        Δ₂ ∉ Set.range weylCliffordRealHom := by
  have hu₁ : IsUnit (weylGamma 0) :=
    ⟨⟨weylGamma 0, weylGamma 0, weylGamma_zero_mul_self, weylGamma_zero_mul_self⟩, rfl⟩
  have hne₁ : weylGamma 0 ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [weylGamma_zero_eq] at this
  have hdet₁ : (weylGamma 0).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (weylGamma 0)).mp hu₁).ne_zero
  have hadm₁ : IsAdmissibleDelta (weylGamma 0) := by
    rw [isAdmissibleDelta_iff_tauGammaZero, tauGammaZero_weylGamma]
  have hmem₁ : weylGamma 0 ∈ Set.range weylCliffordRealHom :=
    ⟨ι (realCliffordForm 1 3) (Pi.single 0 1), weylCliffordRealHom_ι_single 0⟩
  have hu₂ : IsUnit (bivectorSigma 0 1) :=
    ⟨⟨bivectorSigma 0 1, -bivectorSigma 0 1,
      by rw [mul_neg, bivectorSigma_zero_one_sq, neg_neg],
      by rw [neg_mul, bivectorSigma_zero_one_sq, neg_neg]⟩, rfl⟩
  have hne₂ : bivectorSigma 0 1 ≠ 1 := by
    intro h
    have hbad : (1 : Matrix (Fin 4) (Fin 4) ℂ) = -1 := by
      calc
        (1 : Matrix (Fin 4) (Fin 4) ℂ) = bivectorSigma 0 1 * bivectorSigma 0 1 := by simp [h]
        _ = -1 := bivectorSigma_zero_one_sq
    have : (1 : ℂ) = -1 := congrFun (congrFun hbad 0) 0
    norm_num at this
  have hdet₂ : (bivectorSigma 0 1).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (bivectorSigma 0 1)).mp hu₂).ne_zero
  have hadm₂ : IsAdmissibleDelta (bivectorSigma 0 1) := by
    rw [isAdmissibleDelta_iff_tauGammaZero, tauGammaZero_bivectorSigma]
  exact ⟨weylGamma 0, bivectorSigma 0 1, hne₁, hu₁, hdet₁, hadm₁, hmem₁,
    hne₂, hu₂, hdet₂, hadm₂, bivectorSigma_zero_one_not_mem_range⟩

end Papers.arxiv_2512_00238
