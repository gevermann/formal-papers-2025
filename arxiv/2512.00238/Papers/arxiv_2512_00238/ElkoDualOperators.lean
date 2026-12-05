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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2512_00238.DualMappingGroups

/-!
# Elko Reference Dual Operator and Table 1 Dual Mapping Elements

Formalization of Section 3.1 Table 1 and the Appendix of Cavalcanti and Hoff da Silva
(`arXiv:2512.00238v1`).

## Main declarations

* `Papers.arxiv_2512_00238.elkoXiDagger` and `Papers.arxiv_2512_00238.elkoXi`: the explicit
  momentum-space Elko reference dual operator `Ξ†(p^μ)` and `Ξ(p^μ)` from the Appendix, shown to
  satisfy `IsReferenceDualMatrix` on the mass shell `E² - p² = m²`.
* `Papers.arxiv_2512_00238.dualMapG`, `dualMapF`, `dualMapFAppendix`, `dualMapH`, and
  `dualMapHInv`: the Table 1 dual mapping elements `𝒢(φ)`, `ℱ(θ, φ)`, `ℋ(p^μ)`, and
  `ℋ⁻¹(p^μ)` together with their Appendix matrix representations and admissibility proofs.
* `Papers.arxiv_2512_00238.dualMapF_mul_dualMapG`, `commute_dualMapF_dualMapG`,
  `dualMapG_mul_elkoXiDagger`, `commute_dualMapG_elkoXiDagger`, and `dualMapH_mul_dualMapHInv`:
  Table 1 algebraic identities and commutation relations.

## Source correspondence

* Section 3.1, Table 1: `dualMapG`, `dualMapF`, `dualMapF_mul_dualMapG`,
  `elkoXiDagger`, `dualMapG_mul_elkoXiDagger`, `dualMapH`, `dualMapHInv`,
  `dualMapHInv_eq_conjTranspose_conjugate`, `dualMapH_mul_dualMapHInv`.
* Appendix: `elkoXiUpperBlock`, `elkoXiLowerBlock`, `elkoXiDagger`,
  `dualMapG_eq_matrix`, `dualMapF_eq_I_smul_appendixMatrix`, `dualMapFAppendix_mul_self`,
  `dualMapH_eq_matrix`, `dualMapHInv_eq_matrix`.

## Formalization notes

See `Papers/arxiv_2512_00238/README.md` (`## Formalization Notes`) regarding the missing factor
of `i` in the Appendix matrix display of `ℱ(θ, φ)` (lines 667–674 vs Table 1 row 2), the
missing `m⁻⁴` prefactor in the Appendix matrix display of `ℋ⁻¹` (lines 718–725 vs Table 1 row 7),
and the Section 3.1 Elko counterexample `omegaSpinorDual_elko_counterexample` to unconditioned
Equation (4).
-/

public section

namespace Papers.arxiv_2512_00238

open Complex Matrix
open scoped Matrix

/-! ### Algebraic closure lemmas for `IsAdmissibleOmega` -/

private lemma weylGamma_zero_mul_mul (X : Matrix (Fin 4) (Fin 4) ℂ) :
    weylGamma 0 * (weylGamma 0 * X) = X := by
  rw [← mul_assoc, weylGamma_zero_mul_self, one_mul]

private lemma ref_mul_mul {Ξ : Matrix (Fin 4) (Fin 4) ℂ} (hΞ : IsReferenceDualMatrix Ξ)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    Ξ * (Ξ * X) = X := by
  rw [← mul_assoc, hΞ.mul_self, one_mul]

/-- `IsAdmissibleOmega Ξ` is closed under real scalar multiplication. -/
theorem isAdmissibleOmega_smul_real {Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ}
    (hΩ : IsAdmissibleOmega Ξ Ω) (r : ℝ) :
    IsAdmissibleOmega Ξ ((r : ℂ) • Ω) := by
  rw [isAdmissibleOmega_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (isAdmissibleOmega_def Ξ Ω).mp hΩ]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- `IsAdmissibleOmega Ξ` is closed under addition. -/
theorem isAdmissibleOmega_add {Ξ Ω₁ Ω₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (h₁ : IsAdmissibleOmega Ξ Ω₁) (h₂ : IsAdmissibleOmega Ξ Ω₂) :
    IsAdmissibleOmega Ξ (Ω₁ + Ω₂) := by
  rw [isAdmissibleOmega_def, Matrix.conjTranspose_add, (isAdmissibleOmega_def Ξ Ω₁).mp h₁,
    (isAdmissibleOmega_def Ξ Ω₂).mp h₂]
  simp only [Matrix.mul_add, Matrix.add_mul]

/-- `IsAdmissibleOmega Ξ` is closed under subtraction. -/
theorem isAdmissibleOmega_sub {Ξ Ω₁ Ω₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (h₁ : IsAdmissibleOmega Ξ Ω₁) (h₂ : IsAdmissibleOmega Ξ Ω₂) :
    IsAdmissibleOmega Ξ (Ω₁ - Ω₂) := by
  rw [isAdmissibleOmega_def, Matrix.conjTranspose_sub, (isAdmissibleOmega_def Ξ Ω₁).mp h₁,
    (isAdmissibleOmega_def Ξ Ω₂).mp h₂]
  simp only [Matrix.mul_sub, Matrix.sub_mul]

/-- `γ^0 Ξ` is an admissible dual mapping whenever `Ξ` is a reference dual matrix. -/
theorem isAdmissibleOmega_weylGammaZero_mul {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) :
    IsAdmissibleOmega Ξ (weylGamma 0 * Ξ) := by
  rw [isAdmissibleOmega_def, hΞ.conjTranspose_weylGammaZero_mul]
  simp only [mul_assoc, weylGamma_zero_mul_mul, ref_mul_mul hΞ]

/-- `Ξ γ^0` is an admissible dual mapping whenever `Ξ` is a reference dual matrix. -/
theorem isAdmissibleOmega_mul_weylGammaZero {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) :
    IsAdmissibleOmega Ξ (Ξ * weylGamma 0) := by
  rw [isAdmissibleOmega_def, hΞ.conjTranspose_mul_weylGammaZero]
  simp only [mul_assoc, weylGamma_zero_mul_mul, hΞ.mul_self, mul_one]

/-- `Ξᴴ = γ^0 Ξ γ^0` is an admissible dual mapping whenever `Ξ` is a reference dual matrix
(Table 1 row 4). -/
theorem isAdmissibleOmega_conjTranspose {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) :
    IsAdmissibleOmega Ξ Ξᴴ := by
  rw [isAdmissibleOmega_def, Matrix.conjTranspose_conjTranspose, hΞ.conjTranspose_eq]
  simp only [mul_assoc, weylGamma_zero_mul_mul, ref_mul_mul hΞ]

/-! ### Explicit Elko Reference Dual Matrix `Ξ(p^μ)` (Appendix `\label{matrices}`) -/

private lemma star_exp_I_mul (φ : ℝ) :
    star (Complex.exp (I * (φ : ℂ))) = Complex.exp (-(I * (φ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [mul_comm]

private lemma star_exp_neg_I_mul (φ : ℝ) :
    star (Complex.exp (-(I * (φ : ℂ)))) = Complex.exp (I * (φ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [mul_comm]

private lemma exp_I_mul_mul_neg (φ : ℝ) :
    Complex.exp (I * (φ : ℂ)) * Complex.exp (-(I * (φ : ℂ))) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma exp_neg_I_mul_mul (φ : ℝ) :
    Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ)) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma sin_sq_add_cos_sq_complex (θ : ℝ) :
    (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq θ

/-- Upper-left `2 × 2` block of `Ξ†(p^μ)` in the Appendix. -/
noncomputable def elkoXiUpperBlock (m E p θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(I / (m : ℂ))) • matTwo
    ((p : ℂ) * (Real.sin θ : ℂ))
    (Complex.exp (-(I * (φ : ℂ))) * ((E : ℂ) - (p : ℂ) * (Real.cos θ : ℂ)))
    (-Complex.exp (I * (φ : ℂ)) * ((E : ℂ) + (p : ℂ) * (Real.cos θ : ℂ)))
    (-((p : ℂ) * (Real.sin θ : ℂ)))

/-- Definition of `elkoXiUpperBlock`. -/
theorem elkoXiUpperBlock_def (m E p θ φ : ℝ) :
    elkoXiUpperBlock m E p θ φ =
      (-(I / (m : ℂ))) • matTwo
        ((p : ℂ) * (Real.sin θ : ℂ))
        (Complex.exp (-(I * (φ : ℂ))) * ((E : ℂ) - (p : ℂ) * (Real.cos θ : ℂ)))
        (-Complex.exp (I * (φ : ℂ)) * ((E : ℂ) + (p : ℂ) * (Real.cos θ : ℂ)))
        (-((p : ℂ) * (Real.sin θ : ℂ))) := by rfl

/-- Lower-right `2 × 2` block of `Ξ†(p^μ)` in the Appendix. -/
noncomputable def elkoXiLowerBlock (m E p θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(I / (m : ℂ))) • matTwo
    (-((p : ℂ) * (Real.sin θ : ℂ)))
    (Complex.exp (-(I * (φ : ℂ))) * ((E : ℂ) + (p : ℂ) * (Real.cos θ : ℂ)))
    (-Complex.exp (I * (φ : ℂ)) * ((E : ℂ) - (p : ℂ) * (Real.cos θ : ℂ)))
    ((p : ℂ) * (Real.sin θ : ℂ))

/-- Definition of `elkoXiLowerBlock`. -/
theorem elkoXiLowerBlock_def (m E p θ φ : ℝ) :
    elkoXiLowerBlock m E p θ φ =
      (-(I / (m : ℂ))) • matTwo
        (-((p : ℂ) * (Real.sin θ : ℂ)))
        (Complex.exp (-(I * (φ : ℂ))) * ((E : ℂ) + (p : ℂ) * (Real.cos θ : ℂ)))
        (-Complex.exp (I * (φ : ℂ)) * ((E : ℂ) - (p : ℂ) * (Real.cos θ : ℂ)))
        ((p : ℂ) * (Real.sin θ : ℂ)) := by rfl

/-- Explicit Hermitian-conjugate Elko dual operator `Ξ†(p^μ)` from the Appendix. -/
noncomputable def elkoXiDagger (m E p θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  blockFour (elkoXiUpperBlock m E p θ φ) 0 0 (elkoXiLowerBlock m E p θ φ)

/-- Definition of `elkoXiDagger`. -/
theorem elkoXiDagger_def (m E p θ φ : ℝ) :
    elkoXiDagger m E p θ φ =
      blockFour (elkoXiUpperBlock m E p θ φ) 0 0 (elkoXiLowerBlock m E p θ φ) := by rfl

/-- The Elko reference dual operator `Ξ(p^μ) = (Ξ†(p^μ))ᴴ`. -/
noncomputable def elkoXi (m E p θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (elkoXiDagger m E p θ φ)ᴴ

/-- Definition of `elkoXi`. -/
theorem elkoXi_def (m E p θ φ : ℝ) :
    elkoXi m E p θ φ = (elkoXiDagger m E p θ φ)ᴴ := by rfl

/-- `(elkoXiUpperBlock m E p θ φ)ᴴ = elkoXiLowerBlock m E p θ φ`. -/
theorem elkoXiUpperBlock_conjTranspose (m E p θ φ : ℝ) :
    (elkoXiUpperBlock m E p θ φ)ᴴ = elkoXiLowerBlock m E p θ φ := by
  have hstar : star (-(I / (m : ℂ))) = I / (m : ℂ) := by
    simp [div_eq_mul_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [elkoXiUpperBlock, elkoXiLowerBlock, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, matTwo_apply_zero_zero, matTwo_apply_zero_one,
      matTwo_apply_one_zero, matTwo_apply_one_one, star_mul', star_neg, star_add, star_sub, hstar,
      star_exp_I_mul, star_exp_neg_I_mul, Complex.star_def, Complex.conj_ofReal] <;>
    ring

/-- `(elkoXiLowerBlock m E p θ φ)ᴴ = elkoXiUpperBlock m E p θ φ`. -/
theorem elkoXiLowerBlock_conjTranspose (m E p θ φ : ℝ) :
    (elkoXiLowerBlock m E p θ φ)ᴴ = elkoXiUpperBlock m E p θ φ := by
  rw [← elkoXiUpperBlock_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Explicit block decomposition of `elkoXi m E p θ φ`. -/
theorem elkoXi_eq_blockFour (m E p θ φ : ℝ) :
    elkoXi m E p θ φ =
      blockFour (elkoXiLowerBlock m E p θ φ) 0 0 (elkoXiUpperBlock m E p θ φ) := by
  rw [elkoXi, elkoXiDagger, blockFour_conjTranspose, Matrix.conjTranspose_zero,
    elkoXiUpperBlock_conjTranspose, elkoXiLowerBlock_conjTranspose]

private lemma elkoXiLowerBlock_mul_self_eq_upper (m E p θ φ : ℝ) :
    elkoXiLowerBlock m E p θ φ * elkoXiLowerBlock m E p θ φ =
      elkoXiUpperBlock m E p θ φ * elkoXiUpperBlock m E p θ φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [elkoXiLowerBlock, elkoXiUpperBlock, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, matTwo_apply_zero_zero,
      matTwo_apply_zero_one, matTwo_apply_one_zero, matTwo_apply_one_one] <;>
    ring

private lemma weylGammaZero_mul_elkoXi_sq_mul_weylGammaZero (m E p θ φ : ℝ) :
    weylGamma 0 * elkoXi m E p θ φ * (elkoXi m E p θ φ * weylGamma 0) =
      elkoXi m E p θ φ * weylGamma 0 * (weylGamma 0 * elkoXi m E p θ φ) := by
  have hL : weylGamma 0 * elkoXi m E p θ φ * (elkoXi m E p θ φ * weylGamma 0) =
      blockFour (elkoXiUpperBlock m E p θ φ * elkoXiUpperBlock m E p θ φ) 0 0
        (elkoXiLowerBlock m E p θ φ * elkoXiLowerBlock m E p θ φ) := by
    rw [elkoXi_eq_blockFour, weylGamma_zero_eq, blockFour_mul, blockFour_mul, blockFour_mul]
    simp only [zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  have hR : elkoXi m E p θ φ * weylGamma 0 * (weylGamma 0 * elkoXi m E p θ φ) =
      blockFour (elkoXiLowerBlock m E p θ φ * elkoXiLowerBlock m E p θ φ) 0 0
        (elkoXiUpperBlock m E p θ φ * elkoXiUpperBlock m E p θ φ) := by
    rw [elkoXi_eq_blockFour, weylGamma_zero_eq, blockFour_mul, blockFour_mul, blockFour_mul]
    simp only [zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  rw [hL, hR, elkoXiLowerBlock_mul_self_eq_upper]

/-- On the mass shell `E² - p² = m²` (`m ≠ 0`), `(elkoXiUpperBlock)² = I_2`. -/
theorem elkoXiUpperBlock_mul_self {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    elkoXiUpperBlock m E p θ φ * elkoXiUpperBlock m E p θ φ = 1 := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hshellC : (E : ℂ) ^ 2 - (p : ℂ) ^ 2 = (m : ℂ) ^ 2 := by exact_mod_cast hshell
  have htrig := sin_sq_add_cos_sq_complex θ
  have hscale : (-(I / (m : ℂ))) * (-(I / (m : ℂ))) = -((m : ℂ) ^ 2)⁻¹ := by
    field_simp [hmC]
    simp [sq]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [elkoXiUpperBlock, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.zero_eta, matTwo_apply_zero_zero, matTwo_apply_zero_one,
      matTwo_apply_one_zero, Matrix.one_apply_eq]
    have hdiag : -(I / (m : ℂ)) * ((p : ℂ) * (Real.sin θ : ℂ)) *
          (-(I / (m : ℂ)) * ((p : ℂ) * (Real.sin θ : ℂ))) +
        -(I / (m : ℂ)) * (Complex.exp (-(I * (φ : ℂ))) * ((E : ℂ) - (p : ℂ) * (Real.cos θ : ℂ))) *
          (-(I / (m : ℂ)) *
            (-Complex.exp (I * (φ : ℂ)) * ((E : ℂ) + (p : ℂ) * (Real.cos θ : ℂ)))) =
        (-(I / (m : ℂ))) * (-(I / (m : ℂ))) *
          (((p : ℂ) * (Real.sin θ : ℂ)) ^ 2 -
            (Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ))) *
              ((E : ℂ) ^ 2 - (p : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2)) := by ring
    rw [hdiag, hscale, exp_neg_I_mul_mul, one_mul]
    have hnum : ((p : ℂ) * (Real.sin θ : ℂ)) ^ 2 -
        ((E : ℂ) ^ 2 - (p : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2) =
        (p : ℂ) ^ 2 * ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) - (E : ℂ) ^ 2 := by ring
    rw [hnum, htrig, mul_one, show (p : ℂ) ^ 2 - (E : ℂ) ^ 2 = -((m : ℂ) ^ 2) by
      linear_combination -hshellC]
    field_simp [hmC]
  · simp [elkoXiUpperBlock, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [elkoXiUpperBlock, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp only [elkoXiUpperBlock, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.mk_one, matTwo_apply_zero_one, matTwo_apply_one_zero,
      matTwo_apply_one_one, Matrix.one_apply_eq]
    have hdiag : -(I / (m : ℂ)) *
          (-Complex.exp (I * (φ : ℂ)) * ((E : ℂ) + (p : ℂ) * (Real.cos θ : ℂ))) *
          (-(I / (m : ℂ)) *
            (Complex.exp (-(I * (φ : ℂ))) * ((E : ℂ) - (p : ℂ) * (Real.cos θ : ℂ)))) +
        -(I / (m : ℂ)) * (-((p : ℂ) * (Real.sin θ : ℂ))) *
          (-(I / (m : ℂ)) * (-((p : ℂ) * (Real.sin θ : ℂ)))) =
        (-(I / (m : ℂ))) * (-(I / (m : ℂ))) *
          (((p : ℂ) * (Real.sin θ : ℂ)) ^ 2 -
            (Complex.exp (I * (φ : ℂ)) * Complex.exp (-(I * (φ : ℂ)))) *
              ((E : ℂ) ^ 2 - (p : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2)) := by ring
    rw [hdiag, hscale, exp_I_mul_mul_neg, one_mul]
    have hnum : ((p : ℂ) * (Real.sin θ : ℂ)) ^ 2 -
        ((E : ℂ) ^ 2 - (p : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2) =
        (p : ℂ) ^ 2 * ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) - (E : ℂ) ^ 2 := by ring
    rw [hnum, htrig, mul_one, show (p : ℂ) ^ 2 - (E : ℂ) ^ 2 = -((m : ℂ) ^ 2) by
      linear_combination -hshellC]
    field_simp [hmC]

/-- On the mass shell `E² - p² = m²` (`m ≠ 0`), `(elkoXiLowerBlock)² = I_2`. -/
theorem elkoXiLowerBlock_mul_self {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    elkoXiLowerBlock m E p θ φ * elkoXiLowerBlock m E p θ φ = 1 := by
  calc
    elkoXiLowerBlock m E p θ φ * elkoXiLowerBlock m E p θ φ
        = (elkoXiUpperBlock m E p θ φ * elkoXiUpperBlock m E p θ φ)ᴴ := by
            rw [Matrix.conjTranspose_mul, elkoXiUpperBlock_conjTranspose]
    _ = 1 := by rw [elkoXiUpperBlock_mul_self hm hshell, Matrix.conjTranspose_one]

/-- On the mass shell `E² - p² = m²` (`m ≠ 0`), `(Ξ†)² = I_4`. -/
theorem elkoXiDagger_mul_self {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    elkoXiDagger m E p θ φ * elkoXiDagger m E p θ φ = 1 := by
  rw [elkoXiDagger, blockFour_mul]
  simp only [zero_mul, mul_zero, add_zero, zero_add,
    elkoXiUpperBlock_mul_self hm hshell, elkoXiLowerBlock_mul_self hm hshell, blockFour_one]

/-- On the mass shell `E² - p² = m²` (`m ≠ 0`), `Ξ² = I_4`. -/
theorem elkoXi_mul_self {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    elkoXi m E p θ φ * elkoXi m E p θ φ = 1 := by
  rw [elkoXi, ← Matrix.conjTranspose_mul, elkoXiDagger_mul_self hm hshell, Matrix.conjTranspose_one]

/-- Table 1 row 4: `Ξ†(p^μ) = γ^0 Ξ(p^μ) γ^0`. -/
theorem elkoXi_conjTranspose_eq (m E p θ φ : ℝ) :
    (elkoXi m E p θ φ)ᴴ = weylGamma 0 * elkoXi m E p θ φ * weylGamma 0 := by
  conv_lhs => rw [elkoXi_def, Matrix.conjTranspose_conjTranspose, elkoXiDagger_def]
  conv_rhs => rw [elkoXi_eq_blockFour, weylGamma_zero_eq, blockFour_mul, blockFour_mul]
  simp only [zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]

/-- The momentum-space Elko dual operator `Ξ(p^μ)` is a genuine `IsReferenceDualMatrix` on the
mass shell `E² - p² = m²` (`m ≠ 0`). -/
theorem isReferenceDualMatrix_elkoXi {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    IsReferenceDualMatrix (elkoXi m E p θ φ) where
  mul_self := elkoXi_mul_self hm hshell θ φ
  conjTranspose_eq := elkoXi_conjTranspose_eq m E p θ φ

/-! ### Table 1 Dual Mapping Elements and Appendix Matrix Forms -/

/-- Dual mapping element `𝒢(φ) = (m / (2 E)) {γ^0, Ξ}` (Section 3.1, Table 1 row 1). -/
noncomputable def dualMapG (m E p θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((m / (2 * E) : ℝ) : ℂ) •
    (weylGamma 0 * elkoXi m E p θ φ + elkoXi m E p θ φ * weylGamma 0)

/-- Definition of `dualMapG`. -/
theorem dualMapG_def (m E p θ φ : ℝ) :
    dualMapG m E p θ φ =
      ((m / (2 * E) : ℝ) : ℂ) •
        (weylGamma 0 * elkoXi m E p θ φ + elkoXi m E p θ φ * weylGamma 0) := by rfl

/-- Dual mapping element `ℱ(θ, φ) = (m / (2 p)) [γ^0, Ξ]` (Section 3.1, Table 1 row 2). -/
noncomputable def dualMapF (m E p θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((m / (2 * p) : ℝ) : ℂ) •
    (weylGamma 0 * elkoXi m E p θ φ - elkoXi m E p θ φ * weylGamma 0)

/-- Definition of `dualMapF`. -/
theorem dualMapF_def (m E p θ φ : ℝ) :
    dualMapF m E p θ φ =
      ((m / (2 * p) : ℝ) : ℂ) •
        (weylGamma 0 * elkoXi m E p θ φ - elkoXi m E p θ φ * weylGamma 0) := by rfl

/-- The matrix printed for `ℱ(θ, φ)` in the Appendix (lines 667–674), which satisfies
`dualMapF m E p θ φ = I • dualMapFAppendix θ φ` and `(dualMapFAppendix θ φ)² = -I_4`. -/
noncomputable def dualMapFAppendix (θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  blockFour 0
    (matTwo (-(Real.sin θ : ℂ)) (Complex.exp (-(I * (φ : ℂ))) * (Real.cos θ : ℂ))
      (Complex.exp (I * (φ : ℂ)) * (Real.cos θ : ℂ)) (Real.sin θ : ℂ))
    (matTwo (Real.sin θ : ℂ) (-Complex.exp (-(I * (φ : ℂ))) * (Real.cos θ : ℂ))
      (-Complex.exp (I * (φ : ℂ)) * (Real.cos θ : ℂ)) (-(Real.sin θ : ℂ)))
    0

/-- Definition of `dualMapFAppendix`. -/
theorem dualMapFAppendix_def (θ φ : ℝ) :
    dualMapFAppendix θ φ =
      blockFour 0
        (matTwo (-(Real.sin θ : ℂ)) (Complex.exp (-(I * (φ : ℂ))) * (Real.cos θ : ℂ))
          (Complex.exp (I * (φ : ℂ)) * (Real.cos θ : ℂ)) (Real.sin θ : ℂ))
        (matTwo (Real.sin θ : ℂ) (-Complex.exp (-(I * (φ : ℂ))) * (Real.cos θ : ℂ))
          (-Complex.exp (I * (φ : ℂ)) * (Real.cos θ : ℂ)) (-(Real.sin θ : ℂ)))
        0 := by rfl

/-- Dual mapping element `ℋ(p^μ) = m² Ξ Ξ†` (Section 3.1, Table 1 row 6). -/
noncomputable def dualMapH (m E p θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((m ^ 2 : ℝ) : ℂ) • (elkoXi m E p θ φ * elkoXiDagger m E p θ φ)

/-- Definition of `dualMapH`. -/
theorem dualMapH_def (m E p θ φ : ℝ) :
    dualMapH m E p θ φ =
      ((m ^ 2 : ℝ) : ℂ) • (elkoXi m E p θ φ * elkoXiDagger m E p θ φ) := by rfl

/-- Dual mapping element `ℋ⁻¹(p^μ) = m⁻² Ξ† Ξ` (Section 3.1, Table 1 row 7). -/
noncomputable def dualMapHInv (m E p θ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (((m⁻¹) ^ 2 : ℝ) : ℂ) • (elkoXiDagger m E p θ φ * elkoXi m E p θ φ)

/-- Definition of `dualMapHInv`. -/
theorem dualMapHInv_def (m E p θ φ : ℝ) :
    dualMapHInv m E p θ φ =
      (((m⁻¹) ^ 2 : ℝ) : ℂ) • (elkoXiDagger m E p θ φ * elkoXi m E p θ φ) := by rfl

private lemma elkoXiUpperBlock_add_lowerBlock {m E p : ℝ} (hm : m ≠ 0) (θ φ : ℝ) :
    elkoXiUpperBlock m E p θ φ + elkoXiLowerBlock m E p θ φ =
      ((2 * E / m : ℝ) : ℂ) •
        matTwo 0 (-I * Complex.exp (-(I * (φ : ℂ)))) (I * Complex.exp (I * (φ : ℂ))) 0 := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elkoXiUpperBlock, elkoXiLowerBlock, Complex.ofReal_div, Complex.ofReal_mul] <;>
    field_simp [hmC] <;> ring

private lemma elkoXiUpperBlock_sub_lowerBlock {m E p : ℝ} (hm : m ≠ 0) (θ φ : ℝ) :
    elkoXiUpperBlock m E p θ φ - elkoXiLowerBlock m E p θ φ =
      (((2 * p / m : ℝ) : ℂ) * I) •
        matTwo (-(Real.sin θ : ℂ)) (Complex.exp (-(I * (φ : ℂ))) * (Real.cos θ : ℂ))
          (Complex.exp (I * (φ : ℂ)) * (Real.cos θ : ℂ)) (Real.sin θ : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elkoXiUpperBlock, elkoXiLowerBlock, Complex.ofReal_div, Complex.ofReal_mul] <;>
    field_simp [hmC] <;> ring

/-- Appendix explicit matrix form of `𝒢(φ)` (lines 652–657). -/
theorem dualMapG_eq_matrix {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (θ φ : ℝ) :
    dualMapG m E p θ φ =
      let B := matTwo 0 (-I * Complex.exp (-(I * (φ : ℂ)))) (I * Complex.exp (I * (φ : ℂ))) 0
      blockFour 0 B B 0 := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hEC : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE
  have hcancel : ((m / (2 * E) : ℝ) : ℂ) * ((2 * E / m : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [hmC, hEC]
  rw [dualMapG, elkoXi_eq_blockFour, weylGamma_zero_eq, blockFour_mul, blockFour_mul, blockFour_add]
  simp only [zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one, add_comm
    (elkoXiLowerBlock m E p θ φ) (elkoXiUpperBlock m E p θ φ),
    elkoXiUpperBlock_add_lowerBlock hm θ φ, smul_blockFour, smul_zero, smul_smul, hcancel,
    one_smul]

/-- `𝒢(φ)² = I_4` (Table 2). -/
theorem dualMapG_mul_self {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (θ φ : ℝ) :
    dualMapG m E p θ φ * dualMapG m E p θ φ = 1 := by
  rw [dualMapG_eq_matrix hm hE θ φ, blockFour_mul, blockFour_one]
  simp only [zero_mul, mul_zero, zero_add, add_zero]
  have hB : matTwo 0 (-I * Complex.exp (-(I * (φ : ℂ)))) (I * Complex.exp (I * (φ : ℂ))) 0 *
      matTwo 0 (-I * Complex.exp (-(I * (φ : ℂ)))) (I * Complex.exp (I * (φ : ℂ))) 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        matTwo_apply_zero_zero, matTwo_apply_zero_one, matTwo_apply_one_zero, matTwo_apply_one_one,
        mul_zero, zero_mul, add_zero, zero_add]
    · rw [Matrix.one_apply_eq]
      trans -(I * I) * (Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ)))
      · ring
      · rw [I_mul_I, exp_neg_I_mul_mul]; norm_num
    · rw [Matrix.one_apply_ne (by decide)]
    · rw [Matrix.one_apply_ne (by decide)]
    · rw [Matrix.one_apply_eq]
      trans -(I * I) * (Complex.exp (I * (φ : ℂ)) * Complex.exp (-(I * (φ : ℂ))))
      · ring
      · rw [I_mul_I, exp_I_mul_mul_neg]; norm_num
  rw [hB]

/-- Relationship between `dualMapF m E p θ φ` (Table 1 row 2) and the Appendix matrix
`dualMapFAppendix θ φ` (lines 667–674): `ℱ(θ, φ) = i · dualMapFAppendix(θ, φ)`. -/
theorem dualMapF_eq_I_smul_appendixMatrix {m E p : ℝ} (hm : m ≠ 0) (hp : p ≠ 0) (θ φ : ℝ) :
    dualMapF m E p θ φ = I • dualMapFAppendix θ φ := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hcancel : ((m / (2 * p) : ℝ) : ℂ) * (((2 * p / m : ℝ) : ℂ) * I) = I := by
    push_cast
    field_simp [hmC, hpC]
  have hsub_rev : elkoXiLowerBlock m E p θ φ - elkoXiUpperBlock m E p θ φ =
      -(elkoXiUpperBlock m E p θ φ - elkoXiLowerBlock m E p θ φ) :=
    (neg_sub _ _).symm
  rw [dualMapF, elkoXi_eq_blockFour, weylGamma_zero_eq, blockFour_mul, blockFour_mul]
  simp only [zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
  rw [blockFour_sub, sub_zero, hsub_rev,
    elkoXiUpperBlock_sub_lowerBlock hm θ φ, smul_blockFour, smul_zero, smul_neg, smul_smul,
    hcancel, dualMapFAppendix, smul_blockFour, smul_zero]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The unscaled Appendix matrix `dualMapFAppendix θ φ` squares to `-I_4` (whereas
`dualMapF = I • dualMapFAppendix` squares to `+I_4`). -/
theorem dualMapFAppendix_mul_self (θ φ : ℝ) :
    dualMapFAppendix θ φ * dualMapFAppendix θ φ = -1 := by
  let F₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    matTwo (-(Real.sin θ : ℂ)) (Complex.exp (-(I * (φ : ℂ))) * (Real.cos θ : ℂ))
      (Complex.exp (I * (φ : ℂ)) * (Real.cos θ : ℂ)) (Real.sin θ : ℂ)
  let F₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    matTwo (Real.sin θ : ℂ) (-Complex.exp (-(I * (φ : ℂ))) * (Real.cos θ : ℂ))
      (-Complex.exp (I * (φ : ℂ)) * (Real.cos θ : ℂ)) (-(Real.sin θ : ℂ))
  have hF₂ : F₂ = -F₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [F₁, F₂, Matrix.neg_apply, Fin.zero_eta, Fin.mk_one, matTwo_apply_zero_zero,
        matTwo_apply_zero_one, matTwo_apply_one_zero, matTwo_apply_one_one, neg_neg, neg_mul]
  have htrig := sin_sq_add_cos_sq_complex θ
  have hF₁ : F₁ * F₁ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [F₁, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        matTwo_apply_zero_zero, matTwo_apply_zero_one, matTwo_apply_one_zero, matTwo_apply_one_one]
    · rw [Matrix.one_apply_eq]
      trans (Real.sin θ : ℂ) ^ 2 +
          (Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ))) * (Real.cos θ : ℂ) ^ 2
      · ring
      · rw [exp_neg_I_mul_mul, one_mul, htrig]
    · rw [Matrix.one_apply_ne (by decide)]; ring
    · rw [Matrix.one_apply_ne (by decide)]; ring
    · rw [Matrix.one_apply_eq]
      trans (Complex.exp (I * (φ : ℂ)) * Complex.exp (-(I * (φ : ℂ)))) * (Real.cos θ : ℂ) ^ 2 +
          (Real.sin θ : ℂ) ^ 2
      · ring
      · rw [exp_I_mul_mul_neg, one_mul, add_comm, htrig]
  rw [dualMapFAppendix_def]
  change blockFour 0 F₁ F₂ 0 * blockFour 0 F₁ F₂ 0 = -1
  rw [blockFour_mul, hF₂]
  simp only [zero_mul, mul_zero, zero_add, add_zero, mul_neg, neg_mul, hF₁, blockFour_one,
    blockFour_neg, neg_zero]

/-- `ℱ(θ, φ)² = I_4` (Table 2). -/
theorem dualMapF_mul_self {m E p : ℝ} (hm : m ≠ 0) (hp : p ≠ 0) (θ φ : ℝ) :
    dualMapF m E p θ φ * dualMapF m E p θ φ = 1 := by
  rw [dualMapF_eq_I_smul_appendixMatrix hm hp θ φ, smul_mul_smul_comm, I_mul_I,
    dualMapFAppendix_mul_self, neg_smul, one_smul, neg_neg]

/-- Table 1 row 3: `ℱ(θ, φ) 𝒢(φ) = (m² / (4 E p)) [Ξ†, Ξ]`. -/
theorem dualMapF_mul_dualMapG (m E p θ φ : ℝ) :
    dualMapF m E p θ φ * dualMapG m E p θ φ =
      ((m ^ 2 / (4 * E * p) : ℝ) : ℂ) •
        (elkoXiDagger m E p θ φ * elkoXi m E p θ φ -
          elkoXi m E p θ φ * elkoXiDagger m E p θ φ) := by
  have hcoeff : ((m / (2 * p) : ℝ) : ℂ) * ((m / (2 * E) : ℝ) : ℂ) =
      ((m ^ 2 / (4 * E * p) : ℝ) : ℂ) := by
    push_cast
    ring
  have hxiD : elkoXiDagger m E p θ φ = weylGamma 0 * elkoXi m E p θ φ * weylGamma 0 := by
    rw [← elkoXi_conjTranspose_eq, elkoXi, Matrix.conjTranspose_conjTranspose]
  have hsq := weylGammaZero_mul_elkoXi_sq_mul_weylGammaZero m E p θ φ
  rw [dualMapF, dualMapG, smul_mul_smul_comm, hcoeff, hxiD]
  congr 1
  simp only [Matrix.sub_mul, Matrix.mul_add]
  simp only [mul_assoc] at hsq ⊢
  rw [hsq]
  abel

/-- `ℱ(θ, φ)` and `𝒢(φ)` commute (Table 2). -/
theorem commute_dualMapF_dualMapG (m E p θ φ : ℝ) :
    Commute (dualMapF m E p θ φ) (dualMapG m E p θ φ) := by
  have hsq := weylGammaZero_mul_elkoXi_sq_mul_weylGammaZero m E p θ φ
  rw [Commute, SemiconjBy, dualMapF, dualMapG, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm ((m / (2 * p) : ℝ) : ℂ)]
  congr 1
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub]
  simp only [mul_assoc] at hsq ⊢
  rw [hsq]
  abel

/-- Table 1 row 5: `𝒢(φ) Ξ†(p^μ) = (m / (2 E)) (Ξ† Ξ + I_4) γ^0`. -/
theorem dualMapG_mul_elkoXiDagger {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    dualMapG m E p θ φ * elkoXiDagger m E p θ φ =
      ((m / (2 * E) : ℝ) : ℂ) •
        (elkoXiDagger m E p θ φ * elkoXi m E p θ φ + 1) * weylGamma 0 := by
  have hΞ := isReferenceDualMatrix_elkoXi hm hshell θ φ
  have hxiD : elkoXiDagger m E p θ φ = weylGamma 0 * elkoXi m E p θ φ * weylGamma 0 := by
    rw [← elkoXi_conjTranspose_eq, elkoXi, Matrix.conjTranspose_conjTranspose]
  rw [dualMapG, Matrix.smul_mul, Matrix.smul_mul, hxiD]
  congr 1
  simp only [Matrix.add_mul, one_mul, mul_assoc, weylGamma_zero_mul_mul, ref_mul_mul hΞ, add_comm]

/-- `𝒢(φ)` and `Ξ†(p^μ)` commute (Table 2). -/
theorem commute_dualMapG_elkoXiDagger {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    Commute (dualMapG m E p θ φ) (elkoXiDagger m E p θ φ) := by
  have hxiD : elkoXiDagger m E p θ φ = weylGamma 0 * elkoXi m E p θ φ * weylGamma 0 := by
    rw [← elkoXi_conjTranspose_eq, elkoXi, Matrix.conjTranspose_conjTranspose]
  rw [Commute, SemiconjBy, dualMapG_mul_elkoXiDagger hm hshell, dualMapG, Matrix.smul_mul,
    Matrix.mul_smul, hxiD]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, one_mul, mul_assoc, weylGamma_zero_mul_mul,
    elkoXi_mul_self hm hshell, mul_one, add_comm]

/-- Appendix explicit matrix form of `ℋ(p^μ)` (lines 701–708). -/
theorem dualMapH_eq_matrix {m E p : ℝ} (hm : m ≠ 0) (θ φ : ℝ) :
    dualMapH m E p θ φ =
      let H₁ := matTwo
        ((E : ℂ) ^ 2 + 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)
        (2 * Complex.exp (-(I * (φ : ℂ))) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
        (2 * Complex.exp (I * (φ : ℂ)) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
        ((E : ℂ) ^ 2 - 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)
      let H₂ := matTwo
        ((E : ℂ) ^ 2 - 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)
        (-2 * Complex.exp (-(I * (φ : ℂ))) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
        (-2 * Complex.exp (I * (φ : ℂ)) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
        ((E : ℂ) ^ 2 + 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)
      blockFour H₁ 0 0 H₂ := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have htrig := sin_sq_add_cos_sq_complex θ
  have hscale : ((m ^ 2 : ℝ) : ℂ) * ((-(I / (m : ℂ))) * (-(I / (m : ℂ)))) = -1 := by
    push_cast
    field_simp [hmC]
    simp [sq]
  rw [dualMapH, elkoXi_eq_blockFour, elkoXiDagger, blockFour_mul, smul_blockFour]
  simp only [zero_mul, mul_zero, zero_add, add_zero, smul_zero]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [elkoXiLowerBlock, elkoXiUpperBlock, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, matTwo_apply_zero_zero,
        matTwo_apply_zero_one, matTwo_apply_one_zero, matTwo_apply_one_one, smul_eq_mul]
    · trans ((m ^ 2 : ℝ) : ℂ) * ((-(I / (m : ℂ))) * (-(I / (m : ℂ)))) *
          (-(((p : ℂ) * (Real.sin θ : ℂ)) ^ 2 +
            (Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ))) *
              ((E : ℂ) + (p : ℂ) * (Real.cos θ : ℂ)) ^ 2))
      · ring
      · rw [hscale, exp_neg_I_mul_mul, one_mul]
        linear_combination (p : ℂ) ^ 2 * htrig
    · linear_combination (-2 * Complex.exp (-(I * (φ : ℂ))) * (E : ℂ) * (p : ℂ) *
        (Real.sin θ : ℂ)) * hscale
    · linear_combination (-2 * Complex.exp (I * (φ : ℂ)) * (E : ℂ) * (p : ℂ) *
        (Real.sin θ : ℂ)) * hscale
    · trans ((m ^ 2 : ℝ) : ℂ) * ((-(I / (m : ℂ))) * (-(I / (m : ℂ)))) *
          (-((Complex.exp (I * (φ : ℂ)) * Complex.exp (-(I * (φ : ℂ)))) *
              ((E : ℂ) - (p : ℂ) * (Real.cos θ : ℂ)) ^ 2 +
            ((p : ℂ) * (Real.sin θ : ℂ)) ^ 2))
      · ring
      · rw [hscale, exp_I_mul_mul_neg, one_mul]
        linear_combination (p : ℂ) ^ 2 * htrig
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [elkoXiLowerBlock, elkoXiUpperBlock, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, matTwo_apply_zero_zero,
        matTwo_apply_zero_one, matTwo_apply_one_zero, matTwo_apply_one_one, smul_eq_mul]
    · trans ((m ^ 2 : ℝ) : ℂ) * ((-(I / (m : ℂ))) * (-(I / (m : ℂ)))) *
          (-(((p : ℂ) * (Real.sin θ : ℂ)) ^ 2 +
            (Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ))) *
              ((E : ℂ) - (p : ℂ) * (Real.cos θ : ℂ)) ^ 2))
      · ring
      · rw [hscale, exp_neg_I_mul_mul, one_mul]
        linear_combination (p : ℂ) ^ 2 * htrig
    · linear_combination (2 * Complex.exp (-(I * (φ : ℂ))) * (E : ℂ) * (p : ℂ) *
        (Real.sin θ : ℂ)) * hscale
    · linear_combination (2 * Complex.exp (I * (φ : ℂ)) * (E : ℂ) * (p : ℂ) *
        (Real.sin θ : ℂ)) * hscale
    · trans ((m ^ 2 : ℝ) : ℂ) * ((-(I / (m : ℂ))) * (-(I / (m : ℂ)))) *
          (-((Complex.exp (I * (φ : ℂ)) * Complex.exp (-(I * (φ : ℂ)))) *
              ((E : ℂ) + (p : ℂ) * (Real.cos θ : ℂ)) ^ 2 +
            ((p : ℂ) * (Real.sin θ : ℂ)) ^ 2))
      · ring
      · rw [hscale, exp_I_mul_mul_neg, one_mul]
        linear_combination (p : ℂ) ^ 2 * htrig

/-- Table 1 row 7: `ℋ⁻¹(p^μ) = m⁻⁴ γ^0 ℋ(p^μ) γ^0`. -/
theorem dualMapHInv_eq_conjTranspose_conjugate {m E p : ℝ} (hm : m ≠ 0) (θ φ : ℝ) :
    dualMapHInv m E p θ φ =
      (((m⁻¹) ^ 4 : ℝ) : ℂ) • (weylGamma 0 * dualMapH m E p θ φ * weylGamma 0) := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hscale : (((m⁻¹) ^ 4 : ℝ) : ℂ) * ((m ^ 2 : ℝ) : ℂ) = (((m⁻¹) ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [hmC]
  have hxiD : elkoXiDagger m E p θ φ = weylGamma 0 * elkoXi m E p θ φ * weylGamma 0 := by
    rw [← elkoXi_conjTranspose_eq, elkoXi, Matrix.conjTranspose_conjTranspose]
  rw [dualMapH, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hscale, dualMapHInv]
  congr 1
  rw [hxiD]
  simp only [mul_assoc, weylGamma_zero_mul_self, mul_one]

/-- Appendix explicit matrix form of `ℋ⁻¹(p^μ)` (lines 718–725), restoring the omitted `m⁻⁴`
prefactor. -/
theorem dualMapHInv_eq_matrix {m E p : ℝ} (hm : m ≠ 0) (θ φ : ℝ) :
    dualMapHInv m E p θ φ =
      let H₁_inv := matTwo
        ((E : ℂ) ^ 2 - 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)
        (-2 * Complex.exp (-(I * (φ : ℂ))) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
        (-2 * Complex.exp (I * (φ : ℂ)) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
        ((E : ℂ) ^ 2 + 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)
      let H₂_inv := matTwo
        ((E : ℂ) ^ 2 + 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)
        (2 * Complex.exp (-(I * (φ : ℂ))) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
        (2 * Complex.exp (I * (φ : ℂ)) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
        ((E : ℂ) ^ 2 - 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)
      (((m⁻¹) ^ 4 : ℝ) : ℂ) • blockFour H₁_inv 0 0 H₂_inv := by
  rw [dualMapHInv_eq_conjTranspose_conjugate hm, dualMapH_eq_matrix hm, weylGamma_zero_eq,
    blockFour_mul, blockFour_mul]
  simp only [zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]

/-- `ℋ(p^μ)` and `ℋ⁻¹(p^μ)` are two-sided matrix inverses when `m ≠ 0` and `E² - p² = m²`. -/
theorem dualMapH_mul_dualMapHInv {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    dualMapH m E p θ φ * dualMapHInv m E p θ φ = 1 ∧
    dualMapHInv m E p θ φ * dualMapH m E p θ φ = 1 := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hscale : ((m ^ 2 : ℝ) : ℂ) * (((m⁻¹) ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [hmC]
  have hscale' : (((m⁻¹) ^ 2 : ℝ) : ℂ) * ((m ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [hmC]
  refine ⟨?_, ?_⟩
  · rw [dualMapH, dualMapHInv, smul_mul_smul_comm, hscale, one_smul]
    simp only [mul_assoc]
    rw [← mul_assoc (elkoXiDagger m E p θ φ) (elkoXiDagger m E p θ φ),
      elkoXiDagger_mul_self hm hshell, one_mul, elkoXi_mul_self hm hshell]
  · rw [dualMapHInv, dualMapH, smul_mul_smul_comm, hscale', one_smul]
    simp only [mul_assoc]
    rw [← mul_assoc (elkoXi m E p θ φ) (elkoXi m E p θ φ),
      elkoXi_mul_self hm hshell, one_mul, elkoXiDagger_mul_self hm hshell]

/-- `𝒢(φ)` satisfies the admissibility restriction `Ωᴴ = Ξ γ^0 Ω γ^0 Ξ`. -/
theorem isAdmissibleOmega_dualMapG {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    IsAdmissibleOmega (elkoXi m E p θ φ) (dualMapG m E p θ φ) := by
  have hΞ := isReferenceDualMatrix_elkoXi hm hshell θ φ
  exact isAdmissibleOmega_smul_real
    (isAdmissibleOmega_add (isAdmissibleOmega_weylGammaZero_mul hΞ)
      (isAdmissibleOmega_mul_weylGammaZero hΞ)) _

/-- `ℱ(θ, φ)` satisfies the admissibility restriction `Ωᴴ = Ξ γ^0 Ω γ^0 Ξ`. -/
theorem isAdmissibleOmega_dualMapF {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    IsAdmissibleOmega (elkoXi m E p θ φ) (dualMapF m E p θ φ) := by
  have hΞ := isReferenceDualMatrix_elkoXi hm hshell θ φ
  exact isAdmissibleOmega_smul_real
    (isAdmissibleOmega_sub (isAdmissibleOmega_weylGammaZero_mul hΞ)
      (isAdmissibleOmega_mul_weylGammaZero hΞ)) _

/-- `Ξ†(p^μ)` satisfies the admissibility restriction `Ωᴴ = Ξ γ^0 Ω γ^0 Ξ`. -/
theorem isAdmissibleOmega_elkoXiDagger {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    IsAdmissibleOmega (elkoXi m E p θ φ) (elkoXiDagger m E p θ φ) := by
  have hΞ := isReferenceDualMatrix_elkoXi hm hshell θ φ
  simpa [elkoXi, Matrix.conjTranspose_conjTranspose] using isAdmissibleOmega_conjTranspose hΞ

/-- `ℋ(p^μ)` satisfies the admissibility restriction `Ωᴴ = Ξ γ^0 Ω γ^0 Ξ`. -/
theorem isAdmissibleOmega_dualMapH {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    IsAdmissibleOmega (elkoXi m E p θ φ) (dualMapH m E p θ φ) := by
  have hΞ := isReferenceDualMatrix_elkoXi hm hshell θ φ
  have hxiD : elkoXiDagger m E p θ φ = weylGamma 0 * elkoXi m E p θ φ * weylGamma 0 := by
    rw [← elkoXi_conjTranspose_eq, elkoXi, Matrix.conjTranspose_conjTranspose]
  have hprod : elkoXi m E p θ φ * elkoXiDagger m E p θ φ =
      (elkoXi m E p θ φ * weylGamma 0) * (elkoXi m E p θ φ * weylGamma 0) := by
    rw [hxiD]; simp only [mul_assoc]
  rw [dualMapH, hprod]
  exact isAdmissibleOmega_smul_real
    ((isAdmissibleOmega_mul_iff_commute hΞ (isAdmissibleOmega_mul_weylGammaZero hΞ)
      (isAdmissibleOmega_mul_weylGammaZero hΞ)).mpr rfl) _

/-- `ℋ⁻¹(p^μ)` satisfies the admissibility restriction `Ωᴴ = Ξ γ^0 Ω γ^0 Ξ`. -/
theorem isAdmissibleOmega_dualMapHInv {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    IsAdmissibleOmega (elkoXi m E p θ φ) (dualMapHInv m E p θ φ) := by
  have hΞ := isReferenceDualMatrix_elkoXi hm hshell θ φ
  have hxiD : elkoXiDagger m E p θ φ = weylGamma 0 * elkoXi m E p θ φ * weylGamma 0 := by
    rw [← elkoXi_conjTranspose_eq, elkoXi, Matrix.conjTranspose_conjTranspose]
  have hprod : elkoXiDagger m E p θ φ * elkoXi m E p θ φ =
      (weylGamma 0 * elkoXi m E p θ φ) * (weylGamma 0 * elkoXi m E p θ φ) := by
    rw [hxiD]; simp only [mul_assoc]
  rw [dualMapHInv, hprod]
  exact isAdmissibleOmega_smul_real
    ((isAdmissibleOmega_mul_iff_commute hΞ (isAdmissibleOmega_weylGammaZero_mul hΞ)
      (isAdmissibleOmega_weylGammaZero_mul hΞ)).mpr rfl) _

/-- Concrete Section 3.1 Elko counterexample to the unconditioned second equality of Eq. (4)
(`\label{dualmap}`, lines 379–380) at on-shell parameters `(m, E, p, θ, φ) = (4, 5, 3, 0, 0)`,
with `Ξ = elkoXi 4 5 3 0 0`, `Ω = elkoXiDagger 4 5 3 0 0`, and `ψ = e₀`. -/
theorem omegaSpinorDual_elko_counterexample :
    let Ξ := elkoXi 4 5 3 0 0
    let Ω := elkoXiDagger 4 5 3 0 0
    let ψ : Matrix (Fin 4) (Fin 1) ℂ := Matrix.of (fun i _ => if i = 0 then 1 else 0)
    IsReferenceDualMatrix Ξ ∧ IsUnit Ω ∧ IsAdmissibleOmega Ξ Ω ∧
      omegaSpinorDual Ξ Ω ψ ≠ ψᴴ * weylGamma 0 * Ξ * Ω := by
  have hm : (4 : ℝ) ≠ 0 := by norm_num
  have hshell : (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 := by norm_num
  let Ξ := elkoXi 4 5 3 0 0
  let Ω := elkoXiDagger 4 5 3 0 0
  let ψ : Matrix (Fin 4) (Fin 1) ℂ := Matrix.of (fun i _ => if i = 0 then 1 else 0)
  have hΞ : IsReferenceDualMatrix Ξ := isReferenceDualMatrix_elkoXi hm hshell 0 0
  have hΩsq : Ω * Ω = 1 := elkoXiDagger_mul_self hm hshell 0 0
  have hunit : IsUnit Ω := ⟨⟨Ω, Ω, hΩsq, hΩsq⟩, rfl⟩
  have hadm : IsAdmissibleOmega Ξ Ω := isAdmissibleOmega_elkoXiDagger hm hshell 0 0
  refine ⟨hΞ, hunit, hadm, ?_⟩
  intro heq
  have h02 := congrFun (congrFun heq 0) 2
  rw [omegaSpinorDual_eq_conjTranspose_mul hΞ hadm ψ] at h02
  have h02' :
      I / 4 * ((5 : ℂ) - 3) * (-I / 4 * (5 + 3)) =
        -I / 4 * (3 - 5) * (I / 4 * (3 - 5)) := by
    simpa [Ξ, Ω, ψ, elkoXi, elkoXiDagger, elkoXiUpperBlock, elkoXiLowerBlock,
      weylGamma_zero_eq, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] using h02
  have hI : I * I = (-1 : ℂ) := Complex.I_mul_I
  have hfalse : (1 : ℂ) = 1 / 4 := by
    calc
      (1 : ℂ) = -(I * I) := by rw [hI]; norm_num
      _ = I / 4 * ((5 : ℂ) - 3) * (-I / 4 * (5 + 3)) := by ring
      _ = -I / 4 * (3 - 5) * (I / 4 * (3 - 5)) := h02'
      _ = -(I * I) / 4 := by ring
      _ = 1 / 4 := by rw [hI]; norm_num
  norm_num at hfalse

end Papers.arxiv_2512_00238
