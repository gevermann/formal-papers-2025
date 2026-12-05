module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan O'Loughlin, "Describing the Numerical
   Range and $C$-Numerical Range of Matrices via Their Unitary Orbits and the Joukowsky
   Transform", arXiv:2504.05481, https://arxiv.org/abs/2504.05481. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05481.Defs

import Papers.arxiv_2504_05481.JoukowskyTwo

/-!
# Numerical Ranges of $3 \times 3$ Matrices via the Joukowsky Transform

For $3 \times 3$ complex matrices, this module formalizes the zero-diagonal unitary reduction, the
three-Joukowsky parametric description of the numerical range, the closed-form elliptical numerical
range on the four-parameter subspace with $a_{23} = a_{32} = 0$ (together with a compiling disproof
of the source's halved semi-axes), the self-commutator determinant obstruction to unitary
equivalence with a $(2 \times 2) \oplus (1 \times 1)$ direct sum, and the worked $3 \times 3$
examples.

## Main declarations

- `Matrix.zeroDiagThree`, `Matrix.eq_zeroDiagThree_of_diag_eq_zero`,
  `Matrix.exists_zero_diag_mem_unitaryOrbit_sub_trace_div_three`: zero-diagonal $3 \times 3$
  matrix constructor and Horn--Johnson trace-shift reduction.
- `Matrix.numericalRange_fin_three_of_diag_eq_zero`, `Matrix.numericalRange_zeroDiagThree`:
  parametric representation of $W(A)$ in terms of three weighted Joukowsky transforms.
- `Complex.combinedEllipseAngle`, `Complex.combinedEllipseEigPlus`,
  `Complex.combinedEllipseEigMinus`, `Complex.combined_ellipse_discriminant_nonneg`,
  `Complex.combinedEllipseEigMinus_nonneg`,
  `Complex.combinedEllipseEigMinus_le_combinedEllipseEigPlus`,
  `Complex.combinedEllipseEigPlus_nonneg`: combined-ellipse angle and squared semi-axes with
  unconditional nonnegativity and ordering guards.
- `Matrix.numericalRange_fin_three_eq_ellipseSet`,
  `Matrix.frontier_numericalRange_fin_three_eq_ellipseBoundary`,
  `Matrix.numericalRange_zeroDiagThree_eq_ellipseSet`,
  `Matrix.frontier_numericalRange_zeroDiagThree_eq_ellipseBoundary`,
  `Matrix.exists_counterexample_halved_ellipse_fin_three`: repaired elliptical numerical range for
  zero-diagonal $3 \times 3$ matrices with $a_{23} = a_{32} = 0$ and compiling disproof of the
  halved formula.
- `Matrix.blockDiagTwoOne`, `Matrix.numericalRange_blockDiagTwoOne`,
  `Matrix.det_conjTranspose_mul_sub_eq_zero_of_mem_unitaryOrbit_blockDiagTwoOne`,
  `Matrix.conjTranspose_mul_sub_zeroDiagThree`,
  `Matrix.exists_zeroDiagThree_notMem_unitaryOrbit_blockDiagTwoOne`: $(2 \times 2) \oplus
  (1 \times 1)$ direct sums, convex-hull numerical range, and self-commutator determinant
  obstruction.
- `Matrix.numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero`,
  `Matrix.frontier_numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero`,
  `Matrix.numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero_ne_halved`,
  `Matrix.frontier_numericalRange_offDiagTwo_two_I_four_I`,
  `Complex.combinedEllipseEigPlus_six_two_zero_three_one_pi_div_two`,
  `Complex.combinedEllipseEigMinus_six_two_zero_three_one_pi_div_two`,
  `Complex.combinedEllipseAngle_six_two_zero_three_one_pi_div_two`,
  `Matrix.numericalRange_zeroDiagThree_eight_two_I_four_four_I`,
  `Matrix.frontier_numericalRange_zeroDiagThree_eight_two_I_four_four_I`,
  `Matrix.numericalRange_zeroDiagThree_eight_two_I_four_four_I_ne_halved`,
  `Matrix.zeroDiagThree_eight_two_I_four_four_I_notMem_unitaryOrbit_blockDiagTwoOne`: explicit
  worked $3 \times 3$ evaluations, halved-formula disproofs, and unitary irreducibility.

## Source correspondence

- `main.tex`, Section 2.2 (`\label{2.2}`, lines 366--760):
  - Zero-diagonal $3 \times 3$ reduction (`\label{embed}`, `\label{Athmain}`, lines 369--393):
    `Matrix.zeroDiagThree`, `Matrix.eq_zeroDiagThree_of_diag_eq_zero`,
    `Matrix.exists_zero_diag_mem_unitaryOrbit_sub_trace_div_three`.
  - Support-function preliminaries (`\label{ellipsesupport}`, lines 398--430):
    `Complex.planarSupportFun_ellipseBoundary_exp_I`, `Complex.planarSupportFun_ellipseSet_exp_I`,
    and `Complex.eq_of_planarSupportFun_eq` (in `Papers/arxiv_2504_05481/Defs.lean`), combined here
    with `Complex.combinedEllipseAngle`, `Complex.combinedEllipseEigPlus`, and
    `Complex.combinedEllipseEigMinus`.
  - Three-Joukowsky parameterization (`\label{3by3J}`(a), `\label{finalJ3by3}`, lines 436--456,
    494--535): `Matrix.numericalRange_fin_three_of_diag_eq_zero`,
    `Matrix.numericalRange_zeroDiagThree`.
  - Elliptical numerical range for $a_{23} = a_{32} = 0$ (`\label{3by3J}`(b),
    `\label{supportnumrange}`, `\label{support2}`, `\label{M}`, `\label{lambda12}`, lines 460--488,
    538--700): `Complex.combinedEllipseAngle`, `Complex.combinedEllipseEigPlus`,
    `Complex.combinedEllipseEigMinus`, `Complex.combined_ellipse_discriminant_nonneg`,
    `Complex.combinedEllipseEigMinus_nonneg`,
    `Complex.combinedEllipseEigMinus_le_combinedEllipseEigPlus`,
    `Matrix.numericalRange_fin_three_eq_ellipseSet`,
    `Matrix.frontier_numericalRange_fin_three_eq_ellipseBoundary`,
    `Matrix.numericalRange_zeroDiagThree_eq_ellipseSet`,
    `Matrix.frontier_numericalRange_zeroDiagThree_eq_ellipseBoundary`,
    `Matrix.exists_counterexample_halved_ellipse_fin_three`.
  - Block-diagonal direct sum and self-commutator obstruction (lines 705--736):
    `Matrix.blockDiagTwoOne`, `Matrix.numericalRange_blockDiagTwoOne`,
    `Matrix.det_conjTranspose_mul_sub_eq_zero_of_mem_unitaryOrbit_blockDiagTwoOne`,
    `Matrix.conjTranspose_mul_sub_zeroDiagThree`,
    `Matrix.exists_zeroDiagThree_notMem_unitaryOrbit_blockDiagTwoOne`.
  - Worked $3 \times 3$ examples (Examples 2.2--2.3, lines 741--758):
    `Matrix.numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero`,
    `Matrix.frontier_numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero`,
    `Matrix.numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero_ne_halved`,
    `Matrix.frontier_numericalRange_offDiagTwo_two_I_four_I`,
    `Complex.combinedEllipseEigPlus_six_two_zero_three_one_pi_div_two`,
    `Complex.combinedEllipseEigMinus_six_two_zero_three_one_pi_div_two`,
    `Complex.combinedEllipseAngle_six_two_zero_three_one_pi_div_two`,
    `Matrix.numericalRange_zeroDiagThree_eight_two_I_four_four_I`,
    `Matrix.frontier_numericalRange_zeroDiagThree_eight_two_I_four_four_I`,
    `Matrix.numericalRange_zeroDiagThree_eight_two_I_four_four_I_ne_halved`,
    `Matrix.zeroDiagThree_eight_two_I_four_four_I_notMem_unitaryOrbit_blockDiagTwoOne`.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace Pointwise ComplexConjugate

section ComplexDecls
open Complex

namespace Papers.arxiv_2504_05481

namespace Complex

/-! ### Combined Ellipse Angle, Eigenvalues, and Unconditional Square-Root Guards -/

section CombinedEllipse

private def combinedAnisotropyVec (A B α C D β : ℝ) : ℂ :=
  ((A ^ 2 - B ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * α : ℝ)) +
    ((C ^ 2 - D ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * β : ℝ))

private lemma exp_I_mul_ofReal_re_im (t : ℝ) :
    (Complex.exp (Complex.I * t)).re = Real.cos t ∧
      (Complex.exp (Complex.I * t)).im = Real.sin t := by
  have hexp : Complex.exp (Complex.I * t) = Real.cos t + Complex.I * Real.sin t := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      mul_comm _ Complex.I]
  rw [hexp]
  constructor <;>
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.I_im] <;>
    ring

private lemma norm_sq_combinedAnisotropyVec (A B α C D β : ℝ) :
    ‖combinedAnisotropyVec A B α C D β‖ ^ 2 =
      (A ^ 2 - B ^ 2) ^ 2 + (C ^ 2 - D ^ 2) ^ 2 +
        2 * (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) * Real.cos (2 * (α - β)) := by
  obtain ⟨hcα, hsα⟩ := exp_I_mul_ofReal_re_im (2 * α)
  obtain ⟨hcβ, hsβ⟩ := exp_I_mul_ofReal_re_im (2 * β)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [combinedAnisotropyVec, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, hcα, hsα,
    hcβ, hsβ]
  have hcos : Real.cos (2 * (α - β)) =
      Real.cos (2 * α) * Real.cos (2 * β) + Real.sin (2 * α) * Real.sin (2 * β) := by
    rw [show 2 * (α - β) = 2 * α - 2 * β by ring, Real.cos_sub]
  rw [hcos]
  linear_combination (A ^ 2 - B ^ 2) ^ 2 * Real.cos_sq_add_sin_sq (2 * α) +
    (C ^ 2 - D ^ 2) ^ 2 * Real.cos_sq_add_sin_sq (2 * β)

private lemma norm_combinedAnisotropyVec_le (A B α C D β : ℝ) :
    ‖combinedAnisotropyVec A B α C D β‖ ≤ A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 := by
  have htri : ‖combinedAnisotropyVec A B α C D β‖ ≤ |A ^ 2 - B ^ 2| + |C ^ 2 - D ^ 2| := by
    calc ‖combinedAnisotropyVec A B α C D β‖
        ≤ ‖((A ^ 2 - B ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ))‖ +
            ‖((C ^ 2 - D ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * β : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ = |A ^ 2 - B ^ 2| + |C ^ 2 - D ^ 2| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal,
            mul_one, mul_one]
  have hab : |A ^ 2 - B ^ 2| ≤ A ^ 2 + B ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg A, sq_nonneg B], by nlinarith [sq_nonneg A, sq_nonneg B]⟩
  have hcd : |C ^ 2 - D ^ 2| ≤ C ^ 2 + D ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg C, sq_nonneg D], by nlinarith [sq_nonneg C, sq_nonneg D]⟩
  linarith

/-- Principal-axis rotation angle
`(1 / 2) * arg((A^2 - B^2) * exp(2iα) + (C^2 - D^2) * exp(2iβ))` of the ellipse whose squared
support function is the sum of the squared support functions of two centered ellipses with
semi-axes `(A, B)` at angle `α` and `(C, D)` at angle `β`. -/
def combinedEllipseAngle (A B α C D β : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (((A ^ 2 - B ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * α : ℝ)) +
      ((C ^ 2 - D ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * β : ℝ))).arg

/-- Definitional expansion of `Complex.combinedEllipseAngle`. -/
theorem combinedEllipseAngle_def (A B α C D β : ℝ) :
    combinedEllipseAngle A B α C D β =
      (1 / 2 : ℝ) *
        (((A ^ 2 - B ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * α : ℝ)) +
          ((C ^ 2 - D ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * β : ℝ))).arg := by rfl

/-- Larger eigenvalue `λ₁` of the $2 \times 2$ real symmetric matrix governing the sum of squared
support functions of two centered ellipses with parameters `(A, B, α)` and `(C, D, β)`. -/
def combinedEllipseEigPlus (A B α C D β : ℝ) : ℝ :=
  (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) / 2 +
    (1 / 2) *
      √((A ^ 2 - B ^ 2) ^ 2 + (C ^ 2 - D ^ 2) ^ 2 +
        2 * (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) * Real.cos (2 * (α - β)))

/-- Definitional expansion of `Complex.combinedEllipseEigPlus`. -/
theorem combinedEllipseEigPlus_def (A B α C D β : ℝ) :
    combinedEllipseEigPlus A B α C D β =
      (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) / 2 +
        (1 / 2) *
          √((A ^ 2 - B ^ 2) ^ 2 + (C ^ 2 - D ^ 2) ^ 2 +
            2 * (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) * Real.cos (2 * (α - β))) := by rfl

/-- Smaller eigenvalue `λ₂` of the $2 \times 2$ real symmetric matrix governing the sum of squared
support functions of two centered ellipses with parameters `(A, B, α)` and `(C, D, β)`. -/
def combinedEllipseEigMinus (A B α C D β : ℝ) : ℝ :=
  (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) / 2 -
    (1 / 2) *
      √((A ^ 2 - B ^ 2) ^ 2 + (C ^ 2 - D ^ 2) ^ 2 +
        2 * (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) * Real.cos (2 * (α - β)))

/-- Definitional expansion of `Complex.combinedEllipseEigMinus`. -/
theorem combinedEllipseEigMinus_def (A B α C D β : ℝ) :
    combinedEllipseEigMinus A B α C D β =
      (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) / 2 -
        (1 / 2) *
          √((A ^ 2 - B ^ 2) ^ 2 + (C ^ 2 - D ^ 2) ^ 2 +
            2 * (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) * Real.cos (2 * (α - β))) := by rfl

/-- Unconditional nonnegativity of the discriminant inside `Complex.combinedEllipseEigPlus` and
`Complex.combinedEllipseEigMinus` for all real parameters `A, B, α, C, D, β`. -/
theorem combined_ellipse_discriminant_nonneg (A B α C D β : ℝ) :
    0 ≤ (A ^ 2 - B ^ 2) ^ 2 + (C ^ 2 - D ^ 2) ^ 2 +
      2 * (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) * Real.cos (2 * (α - β)) := by
  rw [← norm_sq_combinedAnisotropyVec]
  positivity

/-- Unconditional nonnegativity of the smaller eigenvalue `Complex.combinedEllipseEigMinus` for all
real parameters `A, B, α, C, D, β`. -/
theorem combinedEllipseEigMinus_nonneg (A B α C D β : ℝ) :
    0 ≤ combinedEllipseEigMinus A B α C D β := by
  rw [combinedEllipseEigMinus_def, ← norm_sq_combinedAnisotropyVec,
    Real.sqrt_sq (norm_nonneg _)]
  linarith [norm_combinedAnisotropyVec_le A B α C D β]

/-- Ordering between the combined-ellipse eigenvalues:
`combinedEllipseEigMinus A B α C D β ≤ combinedEllipseEigPlus A B α C D β`. -/
theorem combinedEllipseEigMinus_le_combinedEllipseEigPlus (A B α C D β : ℝ) :
    combinedEllipseEigMinus A B α C D β ≤ combinedEllipseEigPlus A B α C D β := by
  rw [combinedEllipseEigMinus_def, combinedEllipseEigPlus_def]
  linarith [Real.sqrt_nonneg ((A ^ 2 - B ^ 2) ^ 2 + (C ^ 2 - D ^ 2) ^ 2 +
    2 * (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) * Real.cos (2 * (α - β)))]

/-- Unconditional nonnegativity of the larger eigenvalue `Complex.combinedEllipseEigPlus` for all
real parameters `A, B, α, C, D, β`. -/
theorem combinedEllipseEigPlus_nonneg (A B α C D β : ℝ) :
    0 ≤ combinedEllipseEigPlus A B α C D β :=
  (combinedEllipseEigMinus_nonneg A B α C D β).trans
    (combinedEllipseEigMinus_le_combinedEllipseEigPlus A B α C D β)

private lemma weighted_cos_sq_add_sin_sq_eq (p q θ φ : ℝ) :
    p * Real.cos (φ - θ) ^ 2 + q * Real.sin (φ - θ) ^ 2 =
      (p + q) / 2 + (1 / 2) *
        (((p - q : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * θ : ℝ)) *
          Complex.exp (-Complex.I * (2 * φ : ℝ))).re := by
  have hexp : Complex.exp (Complex.I * (2 * θ : ℝ)) * Complex.exp (-Complex.I * (2 * φ : ℝ)) =
      Complex.exp (Complex.I * ((2 * (θ - φ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  obtain ⟨hre, _⟩ := exp_I_mul_ofReal_re_im (2 * (θ - φ))
  have hmul_re : (((p - q : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * θ : ℝ)) *
      Complex.exp (-Complex.I * (2 * φ : ℝ))).re = (p - q) * Real.cos (2 * (φ - θ)) := by
    rw [mul_assoc, hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hre, show 2 * (θ - φ) = -(2 * (φ - θ)) by ring, Real.cos_neg]
  rw [hmul_re, Real.sin_sq, Real.cos_two_mul]
  ring

private lemma combined_ellipse_sq_sum_eq (A B α C D β φ : ℝ) :
    (A ^ 2 * Real.cos (φ - α) ^ 2 + B ^ 2 * Real.sin (φ - α) ^ 2) +
      (C ^ 2 * Real.cos (φ - β) ^ 2 + D ^ 2 * Real.sin (φ - β) ^ 2) =
      √(combinedEllipseEigPlus A B α C D β) ^ 2 *
        Real.cos (φ - combinedEllipseAngle A B α C D β) ^ 2 +
      √(combinedEllipseEigMinus A B α C D β) ^ 2 *
        Real.sin (φ - combinedEllipseAngle A B α C D β) ^ 2 := by
  set W : ℂ := combinedAnisotropyVec A B α C D β
  set γ : ℝ := combinedEllipseAngle A B α C D β
  have hsq_plus := Real.sq_sqrt (combinedEllipseEigPlus_nonneg A B α C D β)
  have hsq_minus := Real.sq_sqrt (combinedEllipseEigMinus_nonneg A B α C D β)
  have hsqrt_W : √((A ^ 2 - B ^ 2) ^ 2 + (C ^ 2 - D ^ 2) ^ 2 +
      2 * (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) * Real.cos (2 * (α - β))) = ‖W‖ := by
    rw [← norm_sq_combinedAnisotropyVec, Real.sqrt_sq (norm_nonneg W)]
  have hW_polar : ((‖W‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * γ : ℝ)) = W := by
    have h2γ : (2 * γ : ℝ) = W.arg := by
      rw [show γ = (1 / 2 : ℝ) * W.arg from combinedEllipseAngle_def A B α C D β]; ring
    rw [h2γ, mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I W
  rw [hsq_plus, hsq_minus, weighted_cos_sq_add_sin_sq_eq (A ^ 2) (B ^ 2) α φ,
    weighted_cos_sq_add_sin_sq_eq (C ^ 2) (D ^ 2) β φ,
    weighted_cos_sq_add_sin_sq_eq (combinedEllipseEigPlus A B α C D β)
      (combinedEllipseEigMinus A B α C D β) γ φ]
  have hsum : combinedEllipseEigPlus A B α C D β + combinedEllipseEigMinus A B α C D β =
      A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 := by
    rw [combinedEllipseEigPlus_def, combinedEllipseEigMinus_def]; ring
  have hdiff : combinedEllipseEigPlus A B α C D β - combinedEllipseEigMinus A B α C D β = ‖W‖ := by
    rw [combinedEllipseEigPlus_def, combinedEllipseEigMinus_def, hsqrt_W]; ring
  rw [hsum, hdiff, hW_polar]
  have hre_add : (W * Complex.exp (-Complex.I * (2 * φ : ℝ))).re =
      (((A ^ 2 - B ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * α : ℝ)) *
        Complex.exp (-Complex.I * (2 * φ : ℝ))).re +
      (((C ^ 2 - D ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (2 * β : ℝ)) *
        Complex.exp (-Complex.I * (2 * φ : ℝ))).re := by
    dsimp only [W, combinedAnisotropyVec]
    rw [add_mul, Complex.add_re]
  rw [hre_add]
  ring

/-- Explicit evaluation of `Complex.combinedEllipseEigPlus 6 2 0 3 1 (Real.pi / 2)`. -/
theorem combinedEllipseEigPlus_six_two_zero_three_one_pi_div_two :
    combinedEllipseEigPlus 6 2 0 3 1 (Real.pi / 2) = 37 := by
  rw [combinedEllipseEigPlus_def, show (2 : ℝ) * (0 - Real.pi / 2) = -Real.pi by ring,
    Real.cos_neg, Real.cos_pi,
    show ((6 : ℝ) ^ 2 - 2 ^ 2) ^ 2 + (3 ^ 2 - 1 ^ 2) ^ 2 +
      2 * (6 ^ 2 - 2 ^ 2) * (3 ^ 2 - 1 ^ 2) * (-1) = 24 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Explicit evaluation of `Complex.combinedEllipseEigMinus 6 2 0 3 1 (Real.pi / 2)`. -/
theorem combinedEllipseEigMinus_six_two_zero_three_one_pi_div_two :
    combinedEllipseEigMinus 6 2 0 3 1 (Real.pi / 2) = 13 := by
  rw [combinedEllipseEigMinus_def, show (2 : ℝ) * (0 - Real.pi / 2) = -Real.pi by ring,
    Real.cos_neg, Real.cos_pi,
    show ((6 : ℝ) ^ 2 - 2 ^ 2) ^ 2 + (3 ^ 2 - 1 ^ 2) ^ 2 +
      2 * (6 ^ 2 - 2 ^ 2) * (3 ^ 2 - 1 ^ 2) * (-1) = 24 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Explicit evaluation of `Complex.combinedEllipseAngle 6 2 0 3 1 (Real.pi / 2)`. -/
theorem combinedEllipseAngle_six_two_zero_three_one_pi_div_two :
    combinedEllipseAngle 6 2 0 3 1 (Real.pi / 2) = 0 := by
  rw [combinedEllipseAngle_def]
  have hexp0 : Complex.exp (Complex.I * (2 * (0 : ℂ))) = 1 := by simp
  have hexp_pi : Complex.exp (Complex.I * (2 * ((Real.pi : ℂ) / 2))) = -1 := by
    rw [show Complex.I * (2 * ((Real.pi : ℂ) / 2)) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  push_cast
  rw [hexp0, hexp_pi]
  have hval : ((6 : ℂ) ^ 2 - 2 ^ 2) * 1 + ((3 : ℂ) ^ 2 - 1 ^ 2) * (-1) = ((24 : ℝ) : ℂ) := by
    norm_num
  rw [hval, Complex.arg_ofReal_of_nonneg (by norm_num), mul_zero]

end CombinedEllipse

end Complex

end Papers.arxiv_2504_05481

end ComplexDecls

section MatrixDecls
open Matrix

namespace Papers.arxiv_2504_05481

namespace Matrix

/-! ### Zero-Diagonal $3 \times 3$ Matrices and Trace-Shift Unitary Reduction -/

section ZeroDiagThree

/-- The zero-diagonal $3 \times 3$ complex matrix with off-diagonal entries `a₁₂, a₁₃` in row `0`,
`a₂₁, a₂₃` in row `1`, and `a₃₁, a₃₂` in row `2`. -/
def zeroDiagThree (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then a₁₂ else if j = 2 then a₁₃ else 0)
    else if i = 1 then (if j = 0 then a₂₁ else if j = 2 then a₂₃ else 0)
    else (if j = 0 then a₃₁ else if j = 1 then a₃₂ else 0)

/-- Definitional expansion of `Matrix.zeroDiagThree`. -/
theorem zeroDiagThree_def (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then a₁₂ else if j = 2 then a₁₃ else 0)
        else if i = 1 then (if j = 0 then a₂₁ else if j = 2 then a₂₃ else 0)
        else (if j = 0 then a₃₁ else if j = 1 then a₃₂ else 0) := by rfl

@[simp, grind =] theorem zeroDiagThree_zero_zero (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ 0 0 = 0 := by rfl

@[simp, grind =] theorem zeroDiagThree_zero_one (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ 0 1 = a₁₂ := by rfl

@[simp, grind =] theorem zeroDiagThree_zero_two (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ 0 2 = a₁₃ := by rfl

@[simp, grind =] theorem zeroDiagThree_one_zero (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ 1 0 = a₂₁ := by rfl

@[simp, grind =] theorem zeroDiagThree_one_one (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ 1 1 = 0 := by rfl

@[simp, grind =] theorem zeroDiagThree_one_two (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ 1 2 = a₂₃ := by rfl

@[simp, grind =] theorem zeroDiagThree_two_zero (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ 2 0 = a₃₁ := by rfl

@[simp, grind =] theorem zeroDiagThree_two_one (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ 2 1 = a₃₂ := by rfl

@[simp, grind =] theorem zeroDiagThree_two_two (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ 2 2 = 0 := by rfl

/-- Every diagonal entry of `Matrix.zeroDiagThree` is zero. -/
theorem zeroDiagThree_apply_self (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) (i : Fin 3) :
    zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ i i = 0 := by
  fin_cases i <;> rfl

/-- Every `Matrix.zeroDiagThree` matrix has trace zero. -/
@[simp, grind =]
theorem trace_zeroDiagThree (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    (zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three]

/-- Every $3 \times 3$ complex matrix with zero diagonal equals `Matrix.zeroDiagThree` applied to
its six off-diagonal entries. -/
theorem eq_zeroDiagThree_of_diag_eq_zero {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ i : Fin 3, A i i = 0) :
    A = zeroDiagThree (A 0 1) (A 0 2) (A 1 0) (A 1 2) (A 2 0) (A 2 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA]

/-- Every $3 \times 3$ complex matrix `A` has a zero-diagonal unitary conjugate `B` of its
traceless part `A - (tr(A) / 3) • 1` such that `W(A)` is the translate of `W(B)` by `tr(A) / 3`. -/
theorem exists_zero_diag_mem_unitaryOrbit_sub_trace_div_three (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ∃ B ∈ (A - (A.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).unitaryOrbit,
      (∀ i : Fin 3, B i i = 0) ∧
        A.numericalRange = (fun z : ℂ ↦ z + A.trace / 3) '' B.numericalRange := by
  set A₀ : Matrix (Fin 3) (Fin 3) ℂ := A - (A.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have htr : A₀.trace = 0 := by
    simp only [A₀, trace_sub, trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring
  obtain ⟨B, hB_orb, hB_diag⟩ :=
    (exists_mem_unitaryOrbit_diag_eq_zero_iff_trace_eq_zero A₀).mpr htr
  refine ⟨B, hB_orb, hB_diag, ?_⟩
  have hA_eq : A = (1 : ℂ) • A₀ + (A.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by simp [A₀]
  conv_lhs => rw [hA_eq]
  rw [numericalRange_smul_add_smul_one, ← numericalRange_eq_of_mem_unitaryOrbit hB_orb]
  simp

end ZeroDiagThree

/-! ### Three-Joukowsky Parameterization of Zero-Diagonal $3 \times 3$ Numerical Ranges -/

section JoukowskyThree

private lemma euclidean_norm_eq_one_iff {n : Type*} [Fintype n] (x : EuclideanSpace ℂ n) :
    ‖x‖ = 1 ↔ ∑ i : n, ‖x.ofLp i‖ ^ 2 = 1 := by
  have hinner : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((∑ i : n, ‖x.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
    calc ((‖x‖ ^ 2 : ℝ) : ℂ)
        = (‖x‖ : ℂ) ^ 2 := Complex.ofReal_pow _ 2
      _ = ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq_to_K x).symm
      _ = ∑ i : n, ⟪x.ofLp i, x.ofLp i⟫_ℂ := PiLp.inner_apply x x
      _ = ∑ i : n, ((‖x.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
      _ = ((∑ i : n, ‖x.ofLp i‖ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
  have hsq : ‖x‖ ^ 2 = ∑ i : n, ‖x.ofLp i‖ ^ 2 := Complex.ofReal_injective hinner
  rw [← hsq]
  exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg x]⟩

private lemma inner_exp_neg_I_smul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (φ : ℝ) :
    ⟪Complex.exp (-Complex.I * φ) • x,
      A.toEuclideanLin (Complex.exp (-Complex.I * φ) • x)⟫_ℂ =
      ⟪x, A.toEuclideanLin x⟫_ℂ := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
    show -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, Complex.ofReal_one, one_pow, one_mul]

private lemma exists_mem_Icc_polar (w : ℂ) :
    ∃ ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), w = (‖w‖ : ℂ) * Complex.exp (Complex.I * ψ) := by
  have hpolar : w = (‖w‖ : ℂ) * Complex.exp (Complex.I * w.arg) := by
    rw [mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  have harg := Complex.arg_mem_Ioc w
  by_cases hnonneg : 0 ≤ w.arg
  · exact ⟨w.arg, ⟨hnonneg, by linarith [harg.2, Real.pi_pos]⟩, hpolar⟩
  · refine ⟨w.arg + 2 * Real.pi, ⟨by linarith [harg.1, Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ?_⟩
    push_cast
    rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = (2 * Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
    exact hpolar

private lemma exists_mem_Icc_pi_div_two_cos_sin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  refine ⟨Real.arccos a, ⟨Real.arccos_nonneg a, Real.arccos_le_pi_div_two.mpr ha⟩,
    Real.cos_arccos (by linarith) ha1, ?_⟩
  rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]

private def sphericalVecThree (θ₁ θ₂ ψ₂ ψ₃ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2
    ![(Real.cos θ₁ : ℂ),
      (Real.sin θ₁ * Real.cos θ₂ : ℝ) * Complex.exp (Complex.I * ψ₂),
      (Real.sin θ₁ * Real.sin θ₂ : ℝ) * Complex.exp (Complex.I * ψ₃)]

private lemma norm_sphericalVecThree (θ₁ θ₂ ψ₂ ψ₃ : ℝ) :
    ‖sphericalVecThree θ₁ θ₂ ψ₂ ψ₃‖ = 1 := by
  rw [euclidean_norm_eq_one_iff, Fin.sum_univ_three]
  simp only [sphericalVecThree, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, mul_one, mul_pow, sq_abs]
  linear_combination Real.cos_sq_add_sin_sq θ₁ + Real.sin θ₁ ^ 2 * Real.cos_sq_add_sin_sq θ₂

private lemma conj_exp_I_mul_ofReal (t : ℝ) :
    conj (Complex.exp (Complex.I * t)) = Complex.exp (-Complex.I * t) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma dotProduct_sphericalVecThree_of_diag_eq_zero {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ i : Fin 3, A i i = 0) (θ₁ θ₂ ψ₂ ψ₃ : ℝ) :
    star (sphericalVecThree θ₁ θ₂ ψ₂ ψ₃).ofLp ⬝ᵥ A *ᵥ (sphericalVecThree θ₁ θ₂ ψ₂ ψ₃).ofLp =
      (Real.sin θ₁ * Real.cos θ₁ : ℝ) *
        ((Real.cos θ₂ : ℝ) *
          Complex.weightedJoukowsky (A 0 1) (A 1 0) (Complex.exp (Complex.I * ψ₂)) +
        (Real.sin θ₂ : ℝ) *
          Complex.weightedJoukowsky (A 0 2) (A 2 0) (Complex.exp (Complex.I * ψ₃))) +
      (Real.sin θ₁ ^ 2 * Real.sin θ₂ * Real.cos θ₂ : ℝ) *
        Complex.weightedJoukowsky (A 1 2) (A 2 1)
          (Complex.exp (Complex.I * (ψ₃ - ψ₂))) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_three, sphericalVecThree, WithLp.ofLp_toLp,
    Pi.star_apply, Complex.star_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hA 0, hA 1, hA 2, zero_mul, add_zero, zero_add, map_mul,
    Complex.conj_ofReal, conj_exp_I_mul_ofReal, Complex.weightedJoukowsky_exp_mul_I,
    Complex.ofReal_mul, Complex.ofReal_pow]
  have hexp₁ : Complex.exp (-Complex.I * ψ₂) * Complex.exp (Complex.I * ψ₃) =
      Complex.exp (Complex.I * (ψ₃ - ψ₂)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp₂ : Complex.exp (-Complex.I * ψ₃) * Complex.exp (Complex.I * ψ₂) =
      Complex.exp (-Complex.I * (ψ₃ - ψ₂)) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination
    (Real.sin θ₁ : ℂ) ^ 2 * (Real.sin θ₂ : ℂ) * (Real.cos θ₂ : ℂ) * A 1 2 * hexp₁ +
    (Real.sin θ₁ : ℂ) ^ 2 * (Real.sin θ₂ : ℂ) * (Real.cos θ₂ : ℂ) * A 2 1 * hexp₂

/-- Parametric characterization of the numerical range of any $3 \times 3$ complex matrix `A` with
zero diagonal (`∀ i, A i i = 0`) in terms of three weighted Joukowsky transforms over spherical
angles `θ₁, θ₂ ∈ [0, π / 2]` and phases `ψ₂, ψ₃ ∈ [0, 2π]`. -/
theorem numericalRange_fin_three_of_diag_eq_zero {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ i : Fin 3, A i i = 0) :
    A.numericalRange =
      {z : ℂ | ∃ θ₁ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        ∃ θ₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        ∃ ψ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∃ ψ₃ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          (Real.sin θ₁ * Real.cos θ₁ : ℝ) *
            ((Real.cos θ₂ : ℝ) *
              Complex.weightedJoukowsky (A 0 1) (A 1 0) (Complex.exp (Complex.I * ψ₂)) +
            (Real.sin θ₂ : ℝ) *
              Complex.weightedJoukowsky (A 0 2) (A 2 0) (Complex.exp (Complex.I * ψ₃))) +
          (Real.sin θ₁ ^ 2 * Real.sin θ₂ * Real.cos θ₂ : ℝ) *
            Complex.weightedJoukowsky (A 1 2) (A 2 1)
              (Complex.exp (Complex.I * (ψ₃ - ψ₂))) = z} := by
  ext z
  rw [mem_numericalRange_iff_exists_dotProduct, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hz⟩ ↦ ?_, fun ⟨θ₁, hθ₁, θ₂, hθ₂, ψ₂, hψ₂, ψ₃, hψ₃, hz⟩ ↦ ?_⟩
  · obtain ⟨φ₁, _, hx0⟩ := exists_mem_Icc_polar (x.ofLp 0)
    let y : EuclideanSpace ℂ (Fin 3) := Complex.exp (-Complex.I * φ₁) • x
    have hy_dot : star y.ofLp ⬝ᵥ A *ᵥ y.ofLp = z := by
      have hconv (v : EuclideanSpace ℂ (Fin 3)) :
          ⟪v, A.toEuclideanLin v⟫_ℂ = star v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
        simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
          dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [← hconv, inner_exp_neg_I_smul, hconv, hz]
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul,
        show -Complex.I * (φ₁ : ℂ) = Complex.I * ((-φ₁ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, one_mul, hx]
    have hy0 : y.ofLp 0 = (‖x.ofLp 0‖ : ℂ) := by
      change Complex.exp (-Complex.I * φ₁) * x.ofLp 0 = (‖x.ofLp 0‖ : ℂ)
      conv_lhs => rw [hx0]
      rw [← mul_assoc, mul_comm (Complex.exp (-Complex.I * φ₁)) (‖x.ofLp 0‖ : ℂ), mul_assoc,
        ← Complex.exp_add, show -Complex.I * (φ₁ : ℂ) + Complex.I * (φ₁ : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one]
    have hy0_norm : ‖y.ofLp 0‖ = ‖x.ofLp 0‖ := by simp [hy0]
    have hsum : ‖y.ofLp 0‖ ^ 2 + ‖y.ofLp 1‖ ^ 2 + ‖y.ofLp 2‖ ^ 2 = 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using (euclidean_norm_eq_one_iff y).mp hy_norm
    let s : ℝ := √(‖y.ofLp 1‖ ^ 2 + ‖y.ofLp 2‖ ^ 2)
    have hs_sq : s ^ 2 = ‖y.ofLp 1‖ ^ 2 + ‖y.ofLp 2‖ ^ 2 := Real.sq_sqrt (by positivity)
    obtain ⟨θ₁, hθ₁, hcos₁, hsin₁⟩ :=
      exists_mem_Icc_pi_div_two_cos_sin (a := ‖y.ofLp 0‖) (b := s) (norm_nonneg _)
        (Real.sqrt_nonneg _) (by linarith)
    have hθ₂_ex : ∃ θ₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        Real.sin θ₁ * Real.cos θ₂ = ‖y.ofLp 1‖ ∧ Real.sin θ₁ * Real.sin θ₂ = ‖y.ofLp 2‖ := by
      by_cases hs0 : s = 0
      · have hy1_zero : ‖y.ofLp 1‖ = 0 := by nlinarith [sq_nonneg ‖y.ofLp 1‖, sq_nonneg ‖y.ofLp 2‖]
        have hy2_zero : ‖y.ofLp 2‖ = 0 := by nlinarith [sq_nonneg ‖y.ofLp 1‖, sq_nonneg ‖y.ofLp 2‖]
        have hsin0 : Real.sin θ₁ = 0 := hsin₁.trans hs0
        exact ⟨0, ⟨le_rfl, by positivity⟩, by rw [hsin0, zero_mul, hy1_zero],
          by rw [hsin0, zero_mul, hy2_zero]⟩
      · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        have hq : (‖y.ofLp 1‖ / s) ^ 2 + (‖y.ofLp 2‖ / s) ^ 2 = 1 := by
          rw [div_pow, div_pow, ← add_div, ← hs_sq, div_self (pow_ne_zero 2 hs_pos.ne')]
        obtain ⟨θ₂, hθ₂, hcos₂, hsin₂⟩ :=
          exists_mem_Icc_pi_div_two_cos_sin (by positivity) (by positivity) hq
        exact ⟨θ₂, hθ₂, by rw [hsin₁, hcos₂, mul_div_cancel₀ _ hs_pos.ne'],
          by rw [hsin₁, hsin₂, mul_div_cancel₀ _ hs_pos.ne']⟩
    obtain ⟨θ₂, hθ₂, hr₁, hr₂⟩ := hθ₂_ex
    obtain ⟨ψ₂, hψ₂, hy1⟩ := exists_mem_Icc_polar (y.ofLp 1)
    obtain ⟨ψ₃, hψ₃, hy2⟩ := exists_mem_Icc_polar (y.ofLp 2)
    have hy_eq : y = sphericalVecThree θ₁ θ₂ ψ₂ ψ₃ := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i
      · change y.ofLp 0 = (sphericalVecThree θ₁ θ₂ ψ₂ ψ₃).ofLp 0
        rw [hy0, ← hy0_norm, ← hcos₁]
        rfl
      · change y.ofLp 1 = (sphericalVecThree θ₁ θ₂ ψ₂ ψ₃).ofLp 1
        rw [hy1, ← hr₁]
        rfl
      · change y.ofLp 2 = (sphericalVecThree θ₁ θ₂ ψ₂ ψ₃).ofLp 2
        rw [hy2, ← hr₂]
        rfl
    refine ⟨θ₁, hθ₁, θ₂, hθ₂, ψ₂, hψ₂, ψ₃, hψ₃, ?_⟩
    rw [← dotProduct_sphericalVecThree_of_diag_eq_zero hA, ← hy_eq, hy_dot]
  · exact ⟨sphericalVecThree θ₁ θ₂ ψ₂ ψ₃, norm_sphericalVecThree θ₁ θ₂ ψ₂ ψ₃,
      (dotProduct_sphericalVecThree_of_diag_eq_zero hA θ₁ θ₂ ψ₂ ψ₃).trans hz⟩

/-- Three-Joukowsky parameterization of `(zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂).numericalRange`
directly in terms of its six off-diagonal entries. -/
theorem numericalRange_zeroDiagThree (a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℂ) :
    (zeroDiagThree a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂).numericalRange =
      {z : ℂ | ∃ θ₁ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        ∃ θ₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        ∃ ψ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∃ ψ₃ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          (Real.sin θ₁ * Real.cos θ₁ : ℝ) *
            ((Real.cos θ₂ : ℝ) *
              Complex.weightedJoukowsky a₁₂ a₂₁ (Complex.exp (Complex.I * ψ₂)) +
            (Real.sin θ₂ : ℝ) *
              Complex.weightedJoukowsky a₁₃ a₃₁ (Complex.exp (Complex.I * ψ₃))) +
          (Real.sin θ₁ ^ 2 * Real.sin θ₂ * Real.cos θ₂ : ℝ) *
            Complex.weightedJoukowsky a₂₃ a₃₂
              (Complex.exp (Complex.I * (ψ₃ - ψ₂))) = z} := by
  rw [numericalRange_fin_three_of_diag_eq_zero (zeroDiagThree_apply_self _ _ _ _ _ _)]
  simp only [zeroDiagThree_zero_one, zeroDiagThree_one_zero, zeroDiagThree_zero_two,
    zeroDiagThree_two_zero, zeroDiagThree_one_two, zeroDiagThree_two_one]

end JoukowskyThree

/-! ### Elliptical Numerical Range for $a_{23} = a_{32} = 0$ and Halved-Formula Counterexample -/

section EllipticalSubspace

private lemma eq_convexHull_frontier {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) :
    K = convexHull ℝ (frontier K) := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨_, _, w₀, hw₀, _⟩ := Complex.subset_radial_frontier_of_isCompact hK hp₀ hp₀
  have hw₀_K : w₀ ∈ K := hK.isClosed.closure_eq ▸ hw₀.1
  refine Subset.antisymm ?_
    (convexHull_min (frontier_subset_closure.trans hK.isClosed.closure_eq.subset) hconv)
  conv_lhs => rw [Complex.eq_radial_frontier_of_isCompact_of_convex hK hconv hw₀_K]
  rintro _ ⟨r, ⟨hr0, hr1⟩, w, hw, rfl⟩
  exact (convex_convexHull ℝ (frontier K)) (subset_convexHull ℝ _ hw₀) (subset_convexHull ℝ _ hw)
    (sub_nonneg.mpr hr1) hr0 (sub_add_cancel 1 r)

private lemma planarSupportFun_frontier_eq {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) (φ : ℝ) :
    Complex.planarSupportFun (frontier K) φ = Complex.planarSupportFun K φ := by
  conv_rhs => rw [eq_convexHull_frontier hK hconv hne, Complex.planarSupportFun_convexHull]

private lemma planarSupportFun_joukowsky_Icc_eq_two_mul (b c : ℂ) (φ : ℝ) :
    Complex.planarSupportFun
        ((fun ψ : ℝ ↦ Complex.weightedJoukowsky b c (Complex.exp (Complex.I * ψ))) ''
          Set.Icc 0 (2 * Real.pi)) φ =
      2 * Complex.planarSupportFun (frontier (offDiagTwo b c).numericalRange) φ := by
  rw [← Complex.image_weightedJoukowsky_sphere_one_eq_image_Icc,
    planarSupportFun_frontier_eq (isCompact_numericalRange _) (convex_numericalRange _)
      (numericalRange_nonempty_iff.mpr inferInstance),
    numericalRange_offDiagTwo, Complex.planarSupportFun_smul_of_nonneg _ (by norm_num),
    Complex.planarSupportFun_convexHull]
  ring

private lemma planarSupportFun_numericalRange_fin_three_of_zero {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hdiag : ∀ i : Fin 3, M i i = 0) (h12_zero : M 1 2 = 0) (h21_zero : M 2 1 = 0) (φ : ℝ) :
    Complex.planarSupportFun M.numericalRange φ =
      √((Complex.planarSupportFun (frontier (offDiagTwo (M 0 1) (M 1 0)).numericalRange) φ) ^ 2 +
        (Complex.planarSupportFun
          (frontier (offDiagTwo (M 0 2) (M 2 0)).numericalRange) φ) ^ 2) := by
  set J₁ : Set ℂ :=
    (fun ψ : ℝ ↦ Complex.weightedJoukowsky (M 0 1) (M 1 0) (Complex.exp (Complex.I * ψ))) ''
      Set.Icc 0 (2 * Real.pi)
  set J₂ : Set ℂ :=
    (fun ψ : ℝ ↦ Complex.weightedJoukowsky (M 0 2) (M 2 0) (Complex.exp (Complex.I * ψ))) ''
      Set.Icc 0 (2 * Real.pi)
  have hJ₁_comp : IsCompact J₁ :=
    isCompact_Icc.image (by simp_rw [Complex.weightedJoukowsky_exp_mul_I]; fun_prop)
  have hJ₂_comp : IsCompact J₂ :=
    isCompact_Icc.image (by simp_rw [Complex.weightedJoukowsky_exp_mul_I]; fun_prop)
  have hJ₁_ne : J₁.Nonempty := (Set.nonempty_Icc.mpr (by positivity)).image _
  have hJ₂_ne : J₂.Nonempty := (Set.nonempty_Icc.mpr (by positivity)).image _
  set h₁ : ℝ := Complex.planarSupportFun J₁ φ
  set h₂ : ℝ := Complex.planarSupportFun J₂ φ
  have hh₁_eq : h₁ =
      2 * Complex.planarSupportFun (frontier (offDiagTwo (M 0 1) (M 1 0)).numericalRange) φ :=
    planarSupportFun_joukowsky_Icc_eq_two_mul (M 0 1) (M 1 0) φ
  have hh₂_eq : h₂ =
      2 * Complex.planarSupportFun (frontier (offDiagTwo (M 0 2) (M 2 0)).numericalRange) φ :=
    planarSupportFun_joukowsky_Icc_eq_two_mul (M 0 2) (M 2 0) φ
  have hh_nonneg (b c : ℂ) :
      0 ≤ Complex.planarSupportFun (frontier (offDiagTwo b c).numericalRange) φ := by
    have h0_mem : (0 : ℂ) ∈ (offDiagTwo b c).numericalRange := by
      simpa using diag_mem_numericalRange (offDiagTwo b c) 0
    have h0_le := Complex.le_planarSupportFun (isCompact_numericalRange _).isBounded h0_mem φ
    rwa [zero_mul, Complex.zero_re, ← planarSupportFun_frontier_eq (isCompact_numericalRange _)
      (convex_numericalRange _) (numericalRange_nonempty_iff.mpr inferInstance)] at h0_le
  have hh₁_nonneg : 0 ≤ h₁ := by linarith [hh_nonneg (M 0 1) (M 1 0)]
  have hh₂_nonneg : 0 ≤ h₂ := by linarith [hh_nonneg (M 0 2) (M 2 0)]
  set R : ℝ := √(h₁ ^ 2 + h₂ ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = h₁ ^ 2 + h₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hJ_zero : ∀ z : ℂ, Complex.weightedJoukowsky (M 1 2) (M 2 1) z = 0 := fun z ↦ by
    rw [h12_zero, h21_zero, Complex.weightedJoukowsky_def]; simp
  have hlin_re (a b c : ℝ) (w₁ w₂ : ℂ) :
      (((a : ℂ) * ((b : ℂ) * w₁ + (c : ℂ) * w₂)) * Complex.exp (-Complex.I * φ)).re =
        a * (b * (w₁ * Complex.exp (-Complex.I * φ)).re +
          c * (w₂ * Complex.exp (-Complex.I * φ)).re) := by
    have hsplit : ((a : ℂ) * ((b : ℂ) * w₁ + (c : ℂ) * w₂)) * Complex.exp (-Complex.I * φ) =
        ((a * b : ℝ) : ℂ) * (w₁ * Complex.exp (-Complex.I * φ)) +
          ((a * c : ℝ) : ℂ) * (w₂ * Complex.exp (-Complex.I * φ)) := by
      simp only [Complex.ofReal_mul]; ring
    simp only [hsplit, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hgreat : IsGreatest
      ((fun z : ℂ ↦ (z * Complex.exp (-Complex.I * φ)).re) '' M.numericalRange) ((1 / 2) * R) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨w₁, ⟨ψ₂, hψ₂, rfl⟩, hw₁_eq⟩, _⟩ :=
        Complex.isGreatest_planarSupportFun hJ₁_comp hJ₁_ne φ
      obtain ⟨⟨w₂, ⟨ψ₃, hψ₃, rfl⟩, hw₂_eq⟩, _⟩ :=
        Complex.isGreatest_planarSupportFun hJ₂_comp hJ₂_ne φ
      dsimp only at hw₁_eq hw₂_eq
      have hθ₂_att : ∃ θ₂ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
          Real.cos θ₂ * h₁ + Real.sin θ₂ * h₂ = R := by
        by_cases hR0 : R = 0
        · have hh₁0 : h₁ = 0 := by nlinarith [sq_nonneg h₁, sq_nonneg h₂]
          have hh₂0 : h₂ = 0 := by nlinarith [sq_nonneg h₁, sq_nonneg h₂]
          exact ⟨0, ⟨le_rfl, by positivity⟩, by simp [hR0, hh₁0, hh₂0]⟩
        · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
          have hq : (h₁ / R) ^ 2 + (h₂ / R) ^ 2 = 1 := by
            rw [div_pow, div_pow, ← add_div, ← hR_sq, div_self (pow_ne_zero 2 hR_pos.ne')]
          obtain ⟨θ₂, hθ₂, hc₂, hs₂⟩ :=
            exists_mem_Icc_pi_div_two_cos_sin (by positivity) (by positivity) hq
          refine ⟨θ₂, hθ₂, ?_⟩
          rw [hc₂, hs₂]
          calc h₁ / R * h₁ + h₂ / R * h₂ = (h₁ ^ 2 + h₂ ^ 2) / R := by ring
            _ = R ^ 2 / R := by rw [hR_sq]
            _ = R := by rw [sq, mul_div_cancel_left₀ _ hR_pos.ne']
      obtain ⟨θ₂, hθ₂, hθ₂_val⟩ := hθ₂_att
      have hθ₁_prod : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
        rw [Real.sin_pi_div_four, Real.cos_pi_div_four, ← sq, div_pow, Real.sq_sqrt zero_le_two]
        norm_num
      let z₀ : ℂ := ((1 / 2 : ℝ) : ℂ) *
        ((Real.cos θ₂ : ℂ) * Complex.weightedJoukowsky (M 0 1) (M 1 0)
            (Complex.exp (Complex.I * ψ₂)) +
          (Real.sin θ₂ : ℂ) * Complex.weightedJoukowsky (M 0 2) (M 2 0)
            (Complex.exp (Complex.I * ψ₃)))
      refine ⟨z₀, ?_, ?_⟩
      · rw [numericalRange_fin_three_of_diag_eq_zero hdiag]
        refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, θ₂, hθ₂, ψ₂, hψ₂, ψ₃,
          hψ₃, ?_⟩
        rw [hJ_zero, mul_zero, add_zero, hθ₁_prod]
      · dsimp only [z₀]
        rw [hlin_re, hw₁_eq, hw₂_eq, hθ₂_val]
    · rintro _ ⟨z, hz, rfl⟩
      rw [numericalRange_fin_three_of_diag_eq_zero hdiag] at hz
      obtain ⟨θ₁, hθ₁, θ₂, hθ₂, ψ₂, hψ₂, ψ₃, hψ₃, rfl⟩ := hz
      rw [hJ_zero, mul_zero, add_zero]
      have hs₁ : 0 ≤ Real.sin θ₁ :=
        Real.sin_nonneg_of_mem_Icc ⟨hθ₁.1, by linarith [hθ₁.2, Real.pi_pos]⟩
      have hc₁ : 0 ≤ Real.cos θ₁ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩
      have hs₂ : 0 ≤ Real.sin θ₂ :=
        Real.sin_nonneg_of_mem_Icc ⟨hθ₂.1, by linarith [hθ₂.2, Real.pi_pos]⟩
      have hc₂ : 0 ≤ Real.cos θ₂ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩
      have hprod₁_nonneg : 0 ≤ Real.sin θ₁ * Real.cos θ₁ := mul_nonneg hs₁ hc₁
      have hprod₁_le : Real.sin θ₁ * Real.cos θ₁ ≤ 1 / 2 := by
        nlinarith [Real.cos_sq_add_sin_sq θ₁, sq_nonneg (Real.sin θ₁ - Real.cos θ₁)]
      have hw₁_le := Complex.le_planarSupportFun hJ₁_comp.isBounded ⟨ψ₂, hψ₂, rfl⟩ φ
      have hw₂_le := Complex.le_planarSupportFun hJ₂_comp.isBounded ⟨ψ₃, hψ₃, rfl⟩ φ
      have hcs_sq : (Real.cos θ₂ * h₁ + Real.sin θ₂ * h₂) ^ 2 ≤ R ^ 2 := by
        rw [hR_sq]
        nlinarith [Real.cos_sq_add_sin_sq θ₂, sq_nonneg (Real.cos θ₂ * h₂ - Real.sin θ₂ * h₁)]
      have hcs : Real.cos θ₂ * h₁ + Real.sin θ₂ * h₂ ≤ R := by
        nlinarith [mul_nonneg hc₂ hh₁_nonneg, mul_nonneg hs₂ hh₂_nonneg]
      dsimp only
      rw [hlin_re]
      calc (Real.sin θ₁ * Real.cos θ₁) *
            (Real.cos θ₂ *
              (Complex.weightedJoukowsky (M 0 1) (M 1 0) (Complex.exp (Complex.I * ψ₂)) *
                Complex.exp (-Complex.I * φ)).re +
            Real.sin θ₂ *
              (Complex.weightedJoukowsky (M 0 2) (M 2 0) (Complex.exp (Complex.I * ψ₃)) *
                Complex.exp (-Complex.I * φ)).re)
          ≤ (Real.sin θ₁ * Real.cos θ₁) * (Real.cos θ₂ * h₁ + Real.sin θ₂ * h₂) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hw₁_le hc₂)
                (mul_le_mul_of_nonneg_left hw₂_le hs₂))
              hprod₁_nonneg
        _ ≤ (Real.sin θ₁ * Real.cos θ₁) * R := mul_le_mul_of_nonneg_left hcs hprod₁_nonneg
        _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_right hprod₁_le hR_nonneg
  rw [Complex.planarSupportFun_def, hgreat.csSup_eq]
  dsimp only [R]
  rw [hh₁_eq, hh₂_eq]
  set u₁ : ℝ := Complex.planarSupportFun (frontier (offDiagTwo (M 0 1) (M 1 0)).numericalRange) φ
  set u₂ : ℝ := Complex.planarSupportFun (frontier (offDiagTwo (M 0 2) (M 2 0)).numericalRange) φ
  rw [show (2 * u₁) ^ 2 + (2 * u₂) ^ 2 = (2 : ℝ) ^ 2 * (u₁ ^ 2 + u₂ ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  ring

/-- **Elliptical numerical range for $3 \times 3$ matrices with $a_{23} = a_{32} = 0$**: if `M` has
zero diagonal, `M 1 2 = 0`, `M 2 1 = 0`, and the $2 \times 2$ principal off-diagonal blocks in
positions `{0, 1}` and `{0, 2}` have numerical-range boundaries equal to the centered ellipses with
parameters `(A, B, α)` and `(C, D, β)`, then `M.numericalRange` is the solid centered ellipse at
angle `Complex.combinedEllipseAngle A B α C D β` with semi-axes
`√(Complex.combinedEllipseEigPlus A B α C D β)` and
`√(Complex.combinedEllipseEigMinus A B α C D β)`. -/
theorem numericalRange_fin_three_eq_ellipseSet {M : Matrix (Fin 3) (Fin 3) ℂ}
    {A B α C D β : ℝ} (hdiag : ∀ i : Fin 3, M i i = 0) (h12_zero : M 1 2 = 0)
    (h21_zero : M 2 1 = 0)
    (h12 : frontier (offDiagTwo (M 0 1) (M 1 0)).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * α)) A B)
    (h13 : frontier (offDiagTwo (M 0 2) (M 2 0)).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * β)) C D) :
    M.numericalRange =
      Complex.ellipseSet 0
        (Complex.exp (Complex.I * Complex.combinedEllipseAngle A B α C D β))
        √(Complex.combinedEllipseEigPlus A B α C D β)
        √(Complex.combinedEllipseEigMinus A B α C D β) := by
  refine Complex.eq_of_planarSupportFun_eq (isCompact_numericalRange M) (convex_numericalRange M)
    (numericalRange_nonempty_iff.mpr inferInstance) (Complex.isCompact_ellipseSet _ _ _ _)
    (Complex.convex_ellipseSet _ _ _ _) (Complex.ellipseSet_nonempty _ _ _ _) fun φ _ ↦ ?_
  rw [planarSupportFun_numericalRange_fin_three_of_zero hdiag h12_zero h21_zero φ, h12, h13,
    Complex.planarSupportFun_ellipseBoundary_exp_I, Complex.planarSupportFun_ellipseBoundary_exp_I,
    Complex.planarSupportFun_ellipseSet_exp_I, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Complex.combined_ellipse_sq_sum_eq]

/-- Topological frontier form of `Matrix.numericalRange_fin_three_eq_ellipseSet`: under the same
hypotheses, `frontier M.numericalRange` is the ellipse boundary centered at `0` at angle
`Complex.combinedEllipseAngle A B α C D β` with semi-axes
`√(Complex.combinedEllipseEigPlus A B α C D β)` and
`√(Complex.combinedEllipseEigMinus A B α C D β)`. -/
theorem frontier_numericalRange_fin_three_eq_ellipseBoundary {M : Matrix (Fin 3) (Fin 3) ℂ}
    {A B α C D β : ℝ} (hdiag : ∀ i : Fin 3, M i i = 0) (h12_zero : M 1 2 = 0)
    (h21_zero : M 2 1 = 0)
    (h12 : frontier (offDiagTwo (M 0 1) (M 1 0)).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * α)) A B)
    (h13 : frontier (offDiagTwo (M 0 2) (M 2 0)).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * β)) C D) :
    frontier M.numericalRange =
      Complex.ellipseBoundary 0
        (Complex.exp (Complex.I * Complex.combinedEllipseAngle A B α C D β))
        √(Complex.combinedEllipseEigPlus A B α C D β)
        √(Complex.combinedEllipseEigMinus A B α C D β) := by
  rw [numericalRange_fin_three_eq_ellipseSet hdiag h12_zero h21_zero h12 h13]
  exact Complex.frontier_ellipseSet (Complex.norm_exp_I_mul_ofReal _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

/-- Specialization of `Matrix.numericalRange_fin_three_eq_ellipseSet` to
`Matrix.zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0`. -/
theorem numericalRange_zeroDiagThree_eq_ellipseSet {a₁₂ a₁₃ a₂₁ a₃₁ : ℂ} {A B α C D β : ℝ}
    (h12 : frontier (offDiagTwo a₁₂ a₂₁).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * α)) A B)
    (h13 : frontier (offDiagTwo a₁₃ a₃₁).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * β)) C D) :
    (zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0).numericalRange =
      Complex.ellipseSet 0
        (Complex.exp (Complex.I * Complex.combinedEllipseAngle A B α C D β))
        √(Complex.combinedEllipseEigPlus A B α C D β)
        √(Complex.combinedEllipseEigMinus A B α C D β) :=
  numericalRange_fin_three_eq_ellipseSet (zeroDiagThree_apply_self _ _ _ _ _ _) rfl rfl h12 h13

/-- Specialization of `Matrix.frontier_numericalRange_fin_three_eq_ellipseBoundary` to
`Matrix.zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0`. -/
theorem frontier_numericalRange_zeroDiagThree_eq_ellipseBoundary {a₁₂ a₁₃ a₂₁ a₃₁ : ℂ}
    {A B α C D β : ℝ}
    (h12 : frontier (offDiagTwo a₁₂ a₂₁).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * α)) A B)
    (h13 : frontier (offDiagTwo a₁₃ a₃₁).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * β)) C D) :
    frontier (zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0).numericalRange =
      Complex.ellipseBoundary 0
        (Complex.exp (Complex.I * Complex.combinedEllipseAngle A B α C D β))
        √(Complex.combinedEllipseEigPlus A B α C D β)
        √(Complex.combinedEllipseEigMinus A B α C D β) :=
  frontier_numericalRange_fin_three_eq_ellipseBoundary (zeroDiagThree_apply_self _ _ _ _ _ _) rfl
    rfl h12 h13

private lemma frontier_numericalRange_offDiagTwo_two_zero :
    frontier (offDiagTwo 2 0).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * (0 : ℝ))) 1 1 := by
  have harg2 : (2 : ℂ).arg = 0 := by simp
  rw [frontier_numericalRange_offDiagTwo_eq_ellipseBoundary, harg2, Complex.arg_zero,
    show ‖(2 : ℂ)‖ = 2 by norm_num, norm_zero]
  norm_num

private lemma frontier_numericalRange_offDiagTwo_zero_two :
    frontier (offDiagTwo 0 2).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * (0 : ℝ))) 1 1 := by
  have harg2 : (2 : ℂ).arg = 0 := by simp
  rw [frontier_numericalRange_offDiagTwo_eq_ellipseBoundary, Complex.arg_zero, harg2, norm_zero,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  norm_num

private lemma combinedEllipse_one_one_zero_one_one_zero :
    Complex.combinedEllipseAngle 1 1 0 1 1 0 = 0 ∧
      Complex.combinedEllipseEigPlus 1 1 0 1 1 0 = 2 ∧
      Complex.combinedEllipseEigMinus 1 1 0 1 1 0 = 2 := by
  refine ⟨by simp [Complex.combinedEllipseAngle_def], ?_, ?_⟩
  · rw [Complex.combinedEllipseEigPlus_def]; norm_num
  · rw [Complex.combinedEllipseEigMinus_def]; norm_num

/-- **Disproof of the halved semi-axis formula**: there exist a $3 \times 3$ complex
matrix `M` (`zeroDiagThree 2 0 0 0 2 0`) and real parameters `A = B = C = D = 1`, `α = β = 0`
satisfying all hypotheses of the elliptical numerical-range criterion (`∀ i, M i i = 0`,
`M 1 2 = 0`, `M 2 1 = 0`, `0 ≤ A, B, C, D`, `α, β ∈ [0, 2π]`, and the two $2 \times 2$
numerical-range boundary equations), yet neither `M.numericalRange` nor `frontier M.numericalRange`
equals the halved ellipse with semi-axes `√λ₁ / 2` and `√λ₂ / 2`. -/
theorem exists_counterexample_halved_ellipse_fin_three :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℂ) (A B α C D β : ℝ),
      (∀ i : Fin 3, M i i = 0) ∧
      M 1 2 = 0 ∧
      M 2 1 = 0 ∧
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧
      α ∈ Set.Icc 0 (2 * Real.pi) ∧
      β ∈ Set.Icc 0 (2 * Real.pi) ∧
      frontier (offDiagTwo (M 0 1) (M 1 0)).numericalRange =
        Complex.ellipseBoundary 0 (Complex.exp (Complex.I * α)) A B ∧
      frontier (offDiagTwo (M 0 2) (M 2 0)).numericalRange =
        Complex.ellipseBoundary 0 (Complex.exp (Complex.I * β)) C D ∧
      M.numericalRange ≠
        Complex.ellipseSet 0
          (Complex.exp (Complex.I * Complex.combinedEllipseAngle A B α C D β))
          (√(Complex.combinedEllipseEigPlus A B α C D β) / 2)
          (√(Complex.combinedEllipseEigMinus A B α C D β) / 2) ∧
      frontier M.numericalRange ≠
        Complex.ellipseBoundary 0
          (Complex.exp (Complex.I * Complex.combinedEllipseAngle A B α C D β))
          (√(Complex.combinedEllipseEigPlus A B α C D β) / 2)
          (√(Complex.combinedEllipseEigMinus A B α C D β) / 2) := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := zeroDiagThree 2 0 0 0 2 0
  obtain ⟨hγ, heig₁, heig₂⟩ := combinedEllipse_one_one_zero_one_one_zero
  have hsqrt2_mem : ((√2 : ℝ) : ℂ) ∈ M.numericalRange := by
    rw [mem_numericalRange_iff_exists_dotProduct]
    let h : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 ![((1 / √2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
    have hsq2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hh_norm : ‖h‖ = 1 := by
      rw [euclidean_norm_eq_one_iff, Fin.sum_univ_three]
      simp only [h, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsq2]
      norm_num
    refine ⟨h, hh_norm, ?_⟩
    simp only [dotProduct, mulVec, Fin.sum_univ_three, h, M, Pi.star_apply,
      Complex.star_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zeroDiagThree_zero_zero, zeroDiagThree_zero_one, zeroDiagThree_zero_two,
      zeroDiagThree_one_zero, zeroDiagThree_one_one, zeroDiagThree_one_two, zeroDiagThree_two_zero,
      zeroDiagThree_two_one, zeroDiagThree_two_two, Complex.conj_ofReal]
    have hval : (2 : ℝ) / √2 = √2 := by
      calc (2 : ℝ) / √2 = (√2 * √2) / √2 := by rw [Real.mul_self_sqrt zero_le_two]
        _ = √2 := mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)
    conv_rhs => rw [← hval]
    push_cast
    ring
  have hsqrt2_not_half : ((√2 : ℝ) : ℂ) ∉ Complex.ellipseSet 0 1 (√2 / 2) (√2 / 2) := by
    have hpos : 0 < √2 / 2 := by positivity
    rw [Complex.mem_ellipseSet_zero_one_iff hpos hpos]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    have hdiv : √2 / (√2 / 2) = 2 := by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [hdiv]; norm_num
  have hne_set : M.numericalRange ≠
      Complex.ellipseSet 0
        (Complex.exp (Complex.I * Complex.combinedEllipseAngle 1 1 0 1 1 0))
        (√(Complex.combinedEllipseEigPlus 1 1 0 1 1 0) / 2)
        (√(Complex.combinedEllipseEigMinus 1 1 0 1 1 0) / 2) := by
    rw [hγ, heig₁, heig₂, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    exact fun heq ↦ hsqrt2_not_half (heq ▸ hsqrt2_mem)
  have hne_fr : frontier M.numericalRange ≠
      Complex.ellipseBoundary 0
        (Complex.exp (Complex.I * Complex.combinedEllipseAngle 1 1 0 1 1 0))
        (√(Complex.combinedEllipseEigPlus 1 1 0 1 1 0) / 2)
        (√(Complex.combinedEllipseEigMinus 1 1 0 1 1 0) / 2) := by
    rw [hγ, heig₁, heig₂, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    intro hfr
    have hset : M.numericalRange = Complex.ellipseSet 0 1 (√2 / 2) (√2 / 2) := by
      rw [eq_convexHull_frontier (isCompact_numericalRange M) (convex_numericalRange M)
        (numericalRange_nonempty_iff.mpr inferInstance), hfr, ← Complex.ellipseSet_def]
    exact hsqrt2_not_half (hset ▸ hsqrt2_mem)
  exact ⟨M, 1, 1, 0, 1, 1, 0, zeroDiagThree_apply_self _ _ _ _ _ _, rfl, rfl, zero_le_one,
    zero_le_one, zero_le_one, zero_le_one, ⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩,
    frontier_numericalRange_offDiagTwo_two_zero, frontier_numericalRange_offDiagTwo_zero_two,
    hne_set, hne_fr⟩

end EllipticalSubspace

/-! ### Block-Diagonal Direct Sum and Unitary-Inequivalence Obstruction -/

section BlockDiagObstruction

/-- Direct sum `B ⊕ b` embedding a $2 \times 2$ complex matrix `B` in the upper-left `{0, 1}` block
and a scalar `b : ℂ` at `(2, 2)`. -/
def blockDiagTwoOne (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 then
      if hj : j.1 < 2 then B ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = 2 ∧ j = 2 then b else 0

/-- Definitional expansion of `Matrix.blockDiagTwoOne`. -/
theorem blockDiagTwoOne_def (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    blockDiagTwoOne B b =
      Matrix.of fun i j ↦
        if hi : i.1 < 2 then
          if hj : j.1 < 2 then B ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else
          if i = 2 ∧ j = 2 then b else 0 := by rfl

@[simp, grind =] theorem blockDiagTwoOne_zero_zero (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    blockDiagTwoOne B b 0 0 = B 0 0 := by rfl

@[simp, grind =] theorem blockDiagTwoOne_zero_one (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    blockDiagTwoOne B b 0 1 = B 0 1 := by rfl

@[simp, grind =] theorem blockDiagTwoOne_zero_two (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    blockDiagTwoOne B b 0 2 = 0 := by rfl

@[simp, grind =] theorem blockDiagTwoOne_one_zero (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    blockDiagTwoOne B b 1 0 = B 1 0 := by rfl

@[simp, grind =] theorem blockDiagTwoOne_one_one (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    blockDiagTwoOne B b 1 1 = B 1 1 := by rfl

@[simp, grind =] theorem blockDiagTwoOne_one_two (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    blockDiagTwoOne B b 1 2 = 0 := by rfl

@[simp, grind =] theorem blockDiagTwoOne_two_zero (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    blockDiagTwoOne B b 2 0 = 0 := by rfl

@[simp, grind =] theorem blockDiagTwoOne_two_one (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    blockDiagTwoOne B b 2 1 = 0 := by rfl

@[simp, grind =] theorem blockDiagTwoOne_two_two (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    blockDiagTwoOne B b 2 2 = b := by rfl

@[simp, grind =]
theorem conjTranspose_blockDiagTwoOne (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    (blockDiagTwoOne B b)ᴴ = blockDiagTwoOne Bᴴ (conj b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem blockDiagTwoOne_mul_blockDiagTwoOne (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) (b₁ b₂ : ℂ) :
    blockDiagTwoOne B₁ b₁ * blockDiagTwoOne B₂ b₂ = blockDiagTwoOne (B₁ * B₂) (b₁ * b₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

@[simp, grind =]
theorem blockDiagTwoOne_sub_blockDiagTwoOne (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) (b₁ b₂ : ℂ) :
    blockDiagTwoOne B₁ b₁ - blockDiagTwoOne B₂ b₂ = blockDiagTwoOne (B₁ - B₂) (b₁ - b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem det_blockDiagTwoOne (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    (blockDiagTwoOne B b).det = B.det * b := by
  simp only [Matrix.det_fin_three, Matrix.det_fin_two, Fin.isValue, blockDiagTwoOne_zero_zero,
    blockDiagTwoOne_zero_one, blockDiagTwoOne_zero_two, blockDiagTwoOne_one_zero,
    blockDiagTwoOne_one_one, blockDiagTwoOne_one_two, blockDiagTwoOne_two_zero,
    blockDiagTwoOne_two_one, blockDiagTwoOne_two_two]
  ring

/-- The numerical range of the block-diagonal direct sum `Matrix.blockDiagTwoOne B b` is the convex
hull `convexHull ℝ (B.numericalRange ∪ {b})`. -/
theorem numericalRange_blockDiagTwoOne (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    (blockDiagTwoOne B b).numericalRange = convexHull ℝ (B.numericalRange ∪ {b}) := by
  refine Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff_exists_dotProduct.mp hz
    have hsum : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2 = 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using (euclidean_norm_eq_one_iff x).mp hx
    let r : ℝ := ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
    let s : ℝ := ‖x.ofLp 2‖ ^ 2
    have hr_nonneg : 0 ≤ r := by positivity
    have hs_nonneg : 0 ≤ s := by positivity
    let u : Fin 2 → ℂ := ![x.ofLp 0, x.ofLp 1]
    have hdot : star x.ofLp ⬝ᵥ blockDiagTwoOne B b *ᵥ x.ofLp = star u ⬝ᵥ B *ᵥ u + s • b := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, Fin.sum_univ_two, u, s,
        Pi.star_apply, Complex.star_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        blockDiagTwoOne_zero_zero, blockDiagTwoOne_zero_one, blockDiagTwoOne_zero_two,
        blockDiagTwoOne_one_zero, blockDiagTwoOne_one_one, blockDiagTwoOne_one_two,
        blockDiagTwoOne_two_zero, blockDiagTwoOne_two_one, blockDiagTwoOne_two_two, zero_mul,
        add_zero, zero_add, Complex.real_smul, Complex.ofReal_pow]
      rw [← mul_assoc (conj (x.ofLp 2)) b (x.ofLp 2), mul_comm (conj (x.ofLp 2)) b, mul_assoc,
        Complex.conj_mul', mul_comm b]
    rw [hdot]
    have hb_mem : b ∈ convexHull ℝ (B.numericalRange ∪ {b}) :=
      subset_convexHull ℝ _ (Or.inr (Set.mem_singleton b))
    by_cases hr0 : r = 0
    · have hx0 : x.ofLp 0 = 0 :=
        norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖])
      have hx1 : x.ofLp 1 = 0 :=
        norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖])
      have hs1 : s = 1 := by linarith
      have hu0 : u = 0 := by ext i; fin_cases i <;> simp [u, hx0, hx1]
      simpa [hu0, hs1] using hb_mem
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      let y : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 fun i ↦ ((1 / √r : ℝ) : ℂ) * u i
      have hsqr : (1 / √r : ℝ) ^ 2 = 1 / r := by rw [div_pow, one_pow, Real.sq_sqrt hr_pos.le]
      have hy_norm : ‖y‖ = 1 := by
        rw [euclidean_norm_eq_one_iff, Fin.sum_univ_two]
        simp only [y, u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hsqr]
        rw [← mul_add, show ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 = r by rfl, one_div_mul_cancel hr0]
      let w : ℂ := star y.ofLp ⬝ᵥ B *ᵥ y.ofLp
      have hw_mem : w ∈ convexHull ℝ (B.numericalRange ∪ {b}) :=
        subset_convexHull ℝ _
          (Or.inl (mem_numericalRange_iff_exists_dotProduct.mpr ⟨y, hy_norm, rfl⟩))
      have hscale : star u ⬝ᵥ B *ᵥ u = r • w := by
        simp only [w, y, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply,
          Complex.star_def, map_mul, Complex.conj_ofReal, Complex.real_smul]
        have hmul : (r : ℂ) * ((1 / √r : ℝ) : ℂ) * ((1 / √r : ℝ) : ℂ) = 1 := by
          rw [mul_assoc, ← Complex.ofReal_mul, ← sq, hsqr, ← Complex.ofReal_mul,
            mul_one_div_cancel hr0, Complex.ofReal_one]
        linear_combination (conj (u 0) * (B 0 0 * u 0 + B 0 1 * u 1) +
          conj (u 1) * (B 1 0 * u 0 + B 1 1 * u 1)) * hmul.symm
      rw [hscale]
      exact (convex_convexHull ℝ _) hw_mem hb_mem hr_nonneg hs_nonneg hsum
  · refine convexHull_min (Set.union_subset ?_ ?_) (convex_numericalRange _)
    · have hsub : (blockDiagTwoOne B b).submatrix Fin.castSuccEmb Fin.castSuccEmb = B := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have hsub_range := numericalRange_submatrix_subset (blockDiagTwoOne B b) Fin.castSuccEmb
      rwa [hsub] at hsub_range
    · rw [Set.singleton_subset_iff]
      simpa using diag_mem_numericalRange (blockDiagTwoOne B b) 2

/-- **Self-commutator determinant obstruction**: if a $3 \times 3$ complex matrix `A` is unitarily
equivalent to a block-diagonal direct sum `Matrix.blockDiagTwoOne B b`, then its self-commutator
`Aᴴ * A - A * Aᴴ` has determinant `0`. -/
theorem det_conjTranspose_mul_sub_eq_zero_of_mem_unitaryOrbit_blockDiagTwoOne
    {A : Matrix (Fin 3) (Fin 3) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ} {b : ℂ}
    (hA : A ∈ (blockDiagTwoOne B b).unitaryOrbit) :
    (Aᴴ * A - A * Aᴴ).det = 0 := by
  obtain ⟨U, hU, rfl⟩ := mem_unitaryOrbit_iff.mp hA
  set M : Matrix (Fin 3) (Fin 3) ℂ := blockDiagTwoOne B b
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hcomm_orb :
      (Uᴴ * M * U)ᴴ * (Uᴴ * M * U) - (Uᴴ * M * U) * (Uᴴ * M * U)ᴴ ∈
        (Mᴴ * M - M * Mᴴ).unitaryOrbit := by
    rw [mem_unitaryOrbit_iff]
    refine ⟨U, hU, ?_⟩
    have h1 : (Uᴴ * M * U)ᴴ * (Uᴴ * M * U) = Uᴴ * (Mᴴ * M) * U := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
    have h2 : (Uᴴ * M * U) * (Uᴴ * M * U)ᴴ = Uᴴ * (M * Mᴴ) * U := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  rw [det_eq_of_mem_unitaryOrbit hcomm_orb]
  simp only [M, conjTranspose_blockDiagTwoOne, blockDiagTwoOne_mul_blockDiagTwoOne,
    blockDiagTwoOne_sub_blockDiagTwoOne, mul_comm (conj b) b, sub_self, det_blockDiagTwoOne,
    mul_zero]

/-- Explicit $3 \times 3$ entrywise formula for the self-commutator `Aᴴ * A - A * Aᴴ` of
`A = Matrix.zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0`. -/
theorem conjTranspose_mul_sub_zeroDiagThree (a₁₂ a₁₃ a₂₁ a₃₁ : ℂ) :
    (zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0)ᴴ * zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0 -
      zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0 * (zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0)ᴴ =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then ((‖a₂₁‖ ^ 2 + ‖a₃₁‖ ^ 2 - (‖a₁₂‖ ^ 2 + ‖a₁₃‖ ^ 2) : ℝ) : ℂ)
        else if i = 1 ∧ j = 1 then ((‖a₁₂‖ ^ 2 - ‖a₂₁‖ ^ 2 : ℝ) : ℂ)
        else if i = 1 ∧ j = 2 then conj a₁₂ * a₁₃ - a₂₁ * conj a₃₁
        else if i = 2 ∧ j = 1 then conj a₁₃ * a₁₂ - a₃₁ * conj a₂₁
        else if i = 2 ∧ j = 2 then ((‖a₁₃‖ ^ 2 - ‖a₃₁‖ ^ 2 : ℝ) : ℂ)
        else 0 := by
  have hconj_mul : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  have hmul_conj : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [mul_comm, hconj_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hconj_mul, hmul_conj]

private lemma det_selfCommutator_eight_two_I_four_four_I :
    ((zeroDiagThree 8 (2 * Complex.I) 4 0 (4 * Complex.I) 0)ᴴ *
      zeroDiagThree 8 (2 * Complex.I) 4 0 (4 * Complex.I) 0 -
      zeroDiagThree 8 (2 * Complex.I) 4 0 (4 * Complex.I) 0 *
        (zeroDiagThree 8 (2 * Complex.I) 4 0 (4 * Complex.I) 0)ᴴ).det = 57600 := by
  rw [conjTranspose_mul_sub_zeroDiagThree, Matrix.det_fin_three]
  have hn8 : ‖(8 : ℂ)‖ = 8 := by norm_num
  have hn4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have hn2I : ‖2 * Complex.I‖ = 2 := by simp
  have hn4I : ‖4 * Complex.I‖ = 4 := by simp
  simp only [Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, Fin.reduceEq, and_false,
    false_and, hn8, hn4, hn2I, hn4I, map_ofNat, map_mul, Complex.conj_I]
  push_cast
  linear_combination -36864 * Complex.I_mul_I

/-- `zeroDiagThree 8 (2 * I) 4 0 (4 * I) 0` is not unitarily equivalent to any block-diagonal
direct sum `Matrix.blockDiagTwoOne B b`. -/
theorem zeroDiagThree_eight_two_I_four_four_I_notMem_unitaryOrbit_blockDiagTwoOne
    (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) :
    zeroDiagThree 8 (2 * Complex.I) 4 0 (4 * Complex.I) 0 ∉ (blockDiagTwoOne B b).unitaryOrbit := by
  intro hmem
  have h0 := det_conjTranspose_mul_sub_eq_zero_of_mem_unitaryOrbit_blockDiagTwoOne hmem
  rw [det_selfCommutator_eight_two_I_four_four_I] at h0
  norm_num at h0

/-- Existence of parameters `(a₁₂, a₁₃, a₂₁, a₃₁)` such that `zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0`
has an elliptical numerical range yet a nonzero self-commutator determinant, and therefore lies
outside the unitary orbit of every $(2 \times 2) \oplus (1 \times 1)$ direct sum
`Matrix.blockDiagTwoOne B b`. -/
theorem exists_zeroDiagThree_notMem_unitaryOrbit_blockDiagTwoOne :
    ∃ a₁₂ a₁₃ a₂₁ a₃₁ : ℂ,
      ((zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0)ᴴ * zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0 -
        zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0 * (zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0)ᴴ).det ≠ 0 ∧
      ∀ (B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ),
        zeroDiagThree a₁₂ a₁₃ a₂₁ 0 a₃₁ 0 ∉ (blockDiagTwoOne B b).unitaryOrbit := by
  refine ⟨8, 2 * Complex.I, 4, 4 * Complex.I, ?_,
    zeroDiagThree_eight_two_I_four_four_I_notMem_unitaryOrbit_blockDiagTwoOne⟩
  rw [det_selfCommutator_eight_two_I_four_four_I]
  norm_num

end BlockDiagObstruction

/-! ### Worked $3 \times 3$ Examples -/

section WorkedExamples

private lemma ellipseSet_zero_one_self_eq_closedBall {r : ℝ} (hr : 0 < r) :
    Complex.ellipseSet 0 1 r r = Metric.closedBall 0 r := by
  ext z
  rw [Complex.mem_ellipseSet_zero_one_iff hr hr, Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [div_pow, div_pow, ← add_div, ← hnorm_sq, div_le_one (sq_pos_of_pos hr)]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩

private lemma ellipseBoundary_zero_one_self_eq_sphere {r : ℝ} (hr : 0 < r) :
    Complex.ellipseBoundary 0 1 r r = Metric.sphere 0 r := by
  ext z
  rw [Complex.mem_ellipseBoundary_zero_one_iff hr hr, Metric.mem_sphere, dist_zero_right]
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [div_pow, div_pow, ← add_div, ← hnorm_sq, div_eq_one_iff_eq (pow_ne_zero 2 hr.ne')]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by rw [h]⟩

/-- The numerical range of `zeroDiagThree 2 0 0 0 2 0` is the closed disk of radius `√2` centered
at the origin. -/
theorem numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero :
    (zeroDiagThree 2 0 0 0 2 0).numericalRange = Metric.closedBall 0 √2 := by
  obtain ⟨hγ, heig₁, heig₂⟩ := combinedEllipse_one_one_zero_one_one_zero
  rw [numericalRange_zeroDiagThree_eq_ellipseSet frontier_numericalRange_offDiagTwo_two_zero
    frontier_numericalRange_offDiagTwo_zero_two, hγ, heig₁, heig₂, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, ellipseSet_zero_one_self_eq_closedBall (Real.sqrt_pos.mpr zero_lt_two)]

/-- The topological frontier of `(zeroDiagThree 2 0 0 0 2 0).numericalRange` is the circle of
radius `√2` centered at the origin. -/
theorem frontier_numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero :
    frontier (zeroDiagThree 2 0 0 0 2 0).numericalRange = Metric.sphere 0 √2 := by
  obtain ⟨hγ, heig₁, heig₂⟩ := combinedEllipse_one_one_zero_one_one_zero
  rw [frontier_numericalRange_zeroDiagThree_eq_ellipseBoundary
    frontier_numericalRange_offDiagTwo_two_zero frontier_numericalRange_offDiagTwo_zero_two, hγ,
    heig₁, heig₂, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    ellipseBoundary_zero_one_self_eq_sphere (Real.sqrt_pos.mpr zero_lt_two)]

/-- The numerical range of `zeroDiagThree 2 0 0 0 2 0` does not equal the halved disk
`Metric.closedBall 0 (√2 / 2)`. -/
theorem numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero_ne_halved :
    (zeroDiagThree 2 0 0 0 2 0).numericalRange ≠ Metric.closedBall 0 (√2 / 2) := by
  rw [numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero]
  intro heq
  have hmem : ((√2 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) √2 := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
  rw [heq, Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2)] at hmem
  linarith [Real.sqrt_pos.mpr zero_lt_two]

/-- The boundary of `(offDiagTwo (2 * I) (4 * I)).numericalRange` is the centered ellipse boundary
oriented along `exp (I * (π / 2))` with semi-axes `3` and `1`. -/
theorem frontier_numericalRange_offDiagTwo_two_I_four_I :
    frontier (offDiagTwo (2 * Complex.I) (4 * Complex.I)).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * (Real.pi / 2))) 3 1 := by
  have harg2I : (2 * Complex.I).arg = Real.pi / 2 := by
    simpa using (Complex.arg_real_mul Complex.I (r := (2 : ℝ)) zero_lt_two).trans Complex.arg_I
  have harg4I : (4 * Complex.I).arg = Real.pi / 2 := by
    simpa using (Complex.arg_real_mul Complex.I (r := (4 : ℝ)) (by norm_num)).trans Complex.arg_I
  rw [frontier_numericalRange_offDiagTwo_eq_ellipseBoundary, harg2I, harg4I,
    show ‖2 * Complex.I‖ = 2 by simp, show ‖4 * Complex.I‖ = 4 by simp]
  congr 1 <;> push_cast <;> norm_num

/-- The numerical range of `zeroDiagThree 8 (2 * I) 4 0 (4 * I) 0` is the solid axis-aligned
centered ellipse with semi-axes `√37` and `√13`. -/
theorem numericalRange_zeroDiagThree_eight_two_I_four_four_I :
    (zeroDiagThree 8 (2 * Complex.I) 4 0 (4 * Complex.I) 0).numericalRange =
      Complex.ellipseSet 0 1 √37 √13 := by
  have h12 : frontier (offDiagTwo 8 4).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * (0 : ℝ))) 6 2 := by
    simpa using frontier_numericalRange_offDiagTwo_eight_four
  have h13 : frontier (offDiagTwo (2 * Complex.I) (4 * Complex.I)).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) 3 1 := by
    simpa using frontier_numericalRange_offDiagTwo_two_I_four_I
  rw [numericalRange_zeroDiagThree_eq_ellipseSet h12 h13,
    Complex.combinedEllipseAngle_six_two_zero_three_one_pi_div_two,
    Complex.combinedEllipseEigPlus_six_two_zero_three_one_pi_div_two,
    Complex.combinedEllipseEigMinus_six_two_zero_three_one_pi_div_two,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- The topological frontier of `(zeroDiagThree 8 (2 * I) 4 0 (4 * I) 0).numericalRange` is the
axis-aligned centered ellipse boundary with semi-axes `√37` and `√13`. -/
theorem frontier_numericalRange_zeroDiagThree_eight_two_I_four_four_I :
    frontier (zeroDiagThree 8 (2 * Complex.I) 4 0 (4 * Complex.I) 0).numericalRange =
      Complex.ellipseBoundary 0 1 √37 √13 := by
  rw [numericalRange_zeroDiagThree_eight_two_I_four_four_I]
  exact Complex.frontier_ellipseSet norm_one (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The numerical range of `zeroDiagThree 8 (2 * I) 4 0 (4 * I) 0` does not equal the halved solid
ellipse `Complex.ellipseSet 0 1 (√37 / 2) (√13 / 2)`. -/
theorem numericalRange_zeroDiagThree_eight_two_I_four_four_I_ne_halved :
    (zeroDiagThree 8 (2 * Complex.I) 4 0 (4 * Complex.I) 0).numericalRange ≠
      Complex.ellipseSet 0 1 (√37 / 2) (√13 / 2) := by
  rw [numericalRange_zeroDiagThree_eight_two_I_four_four_I]
  intro heq
  have hmem : ((√37 : ℝ) : ℂ) ∈ Complex.ellipseSet 0 1 √37 √13 := by
    refine Complex.subset_ellipseSet 0 1 √37 √13 ?_
    rw [Complex.ellipseBoundary_def]
    exact ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩
  rw [heq, Complex.mem_ellipseSet_zero_one_iff (by positivity) (by positivity)] at hmem
  simp only [Complex.ofReal_re, Complex.ofReal_im] at hmem
  have hdiv : √37 / (√37 / 2) = 2 := by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 37)).ne']
  rw [hdiv] at hmem
  norm_num at hmem

end WorkedExamples

end Matrix

end Papers.arxiv_2504_05481

end MatrixDecls
