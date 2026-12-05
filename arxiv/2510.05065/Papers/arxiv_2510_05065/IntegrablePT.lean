module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Abhinav, Partha Guha, Indranil
   Mukherjee, "Quasi-integrability from PT-symmetry", arXiv:2510.05065 (v1),
   https://arxiv.org/abs/2510.05065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05065.IntroConservation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $\mathcal{PT}$-Structure of Integrability and Zero Curvature (Section 1)

Formalizes the zero-curvature and Lax-pair part of Section 1 (`\label{Se1}`) of Abhinav, Guha,
and Mukherjee: matrix $\mathcal{PT}$-conjugation, Pauli $\mathcal{PT}$-parities (`E55`, `E56`),
space-time derivative commutation, $\mathcal{PT}$-covariance of the zero-curvature tensor (`Eq3`,
`Eq4`), $\mathcal{PT}$-invariance and unbroken-sector selection of the KdV equation (`E25`,
`Eq5`), and $\mathcal{PT}$-oddness of the KdV Lax pair (`Eq6a`, `Eq6`).

## Main results

- `ptMat_involutive`, `ptMat_add`, `ptMat_neg`, `ptMat_sub`, `ptMat_mul`, `ptMat_lieBracket`,
  `ptMat_smul_real`, `ptMat_smul_complex`: algebraic properties of matrix $\mathcal{PT}$
  conjugation.
- `ptMat_sigmaPlus`, `ptMat_sigmaMinus`, `ptMat_sigmaZ`, `ptMat_sigmaX`, `ptMat_sigmaY`,
  `ptMat_eq_pauli_conj`, `lieBracket_sigmaPlus_sigmaMinus`, `lieBracket_sigmaZ_sigmaPlus`,
  `lieBracket_sigmaZ_sigmaMinus`: Pauli $\mathcal{PT}$-parities (`E55`, `E56`) and
  $\mathfrak{sl}(2)$ commutators.
- `deriv_x_ptScalar`, `deriv_t_ptScalar`, `iteratedDeriv_x_ptScalar`, `deriv_x_ptReal`,
  `deriv_t_ptReal`, `iteratedDeriv_x_ptReal`, `fieldDerivX_ptField`, `fieldDerivT_ptField`:
  space-time derivative commutation with $\mathcal{PT}$.
- `ptField_zeroCurvature`, `ptZeroCurvature_eq_zeroCurvature_of_ptOdd`, `ptField_kdvLaxA`,
  `ptField_kdvLaxB`: $\mathcal{PT}$-covariance of the zero-curvature tensor (`Eq3`, `Eq4`).
- `ptScalar_kdvResidual`, `kdvResidual_ptOdd_selection`,
  `ptField_kdvLaxA_add_self_of_isPTOddScalar`, `zeroCurvature_kdvLax`,
  `zeroCurvature_kdvLax_eq_zero_iff`, `zeroCurvature_kdvLax_negB`,
  `eq6a_e25_sign_counterexample`, `isPTOddField_kdvLaxA_of_isPTEvenScalar`,
  `isPTOddField_kdvLaxB_of_isPTEvenScalar`: KdV $\mathcal{PT}$-invariance (`E25`, `Eq5`) and Lax
  pair $\mathcal{PT}$-oddness (`Eq6a`, `Eq6`).

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Section 1
  (`\label{Se1}`, lines 120–156, equations `Eq3`–`E55`).

## Formalization notes

- In `Eq6a`, the KdV Lax pair $(A, B)$ produces zero-curvature equation
  $u_t + u u_x + u_{xxx} = 0$, whereas `E25` writes $u_t = u u_x + u_{xxx}$; switching
  $B \mapsto -B$ (`zeroCurvature_kdvLax_negB`) aligns with `E25`, and
  `eq6a_e25_sign_counterexample` exhibits a global $\mathcal{PT}$-even 1-soliton solution of
  `Eq6a` violating `E25`.
-/

namespace Papers.arxiv_2510_05065

open Complex Matrix

public section

/-! ### Algebraic properties of matrix $\mathcal{PT}$-conjugation -/

/-- Entrywise expansion of `ptMat` on $2 \times 2$ complex matrices. -/
private lemma ptMat_entry (M : Mat2) (i j : Fin 2) :
    ptMat M i j = (if i = j then (1 : ℂ) else -1) * star (M i j) := by
  rw [ptMat_def]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]

/-- Matrix $\mathcal{PT}$-conjugation is an involution. -/
theorem ptMat_involutive (M : Mat2) : ptMat (ptMat M) = M := by
  ext i j
  rw [ptMat_entry, ptMat_entry]
  fin_cases i <;> fin_cases j <;> simp

/-- Matrix $\mathcal{PT}$-conjugation sends zero to zero. -/
theorem ptMat_zero : ptMat 0 = 0 := by
  ext i j
  simp [ptMat_entry]

/-- Matrix $\mathcal{PT}$-conjugation vanishes if and only if its argument vanishes. -/
theorem ptMat_eq_zero_iff {M : Mat2} : ptMat M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ptMat_zero⟩
  have h' := congrArg ptMat h
  rwa [ptMat_involutive, ptMat_zero] at h'

/-- Matrix $\mathcal{PT}$-conjugation is additive. -/
theorem ptMat_add (A B : Mat2) : ptMat (A + B) = ptMat A + ptMat B := by
  ext i j
  rw [Matrix.add_apply, ptMat_entry, ptMat_entry, ptMat_entry]
  simp [mul_add]

/-- Matrix $\mathcal{PT}$-conjugation commutes with negation. -/
theorem ptMat_neg (A : Mat2) : ptMat (-A) = -ptMat A := by
  ext i j
  simp [ptMat_entry]

/-- Matrix $\mathcal{PT}$-conjugation preserves differences. -/
theorem ptMat_sub (A B : Mat2) : ptMat (A - B) = ptMat A - ptMat B := by
  rw [sub_eq_add_neg, ptMat_add, ptMat_neg, ← sub_eq_add_neg]

/-- Matrix $\mathcal{PT}$-conjugation is a ring endomorphism on
$\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
theorem ptMat_mul (A B : Mat2) : ptMat (A * B) = ptMat A * ptMat B := by
  ext i j
  rw [ptMat_entry, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    ptMat_entry, ptMat_entry, ptMat_entry, ptMat_entry]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Matrix $\mathcal{PT}$-conjugation preserves the $\mathfrak{sl}(2)$ Lie bracket. -/
theorem ptMat_lieBracket (A B : Mat2) :
    ptMat (lieBracket A B) = lieBracket (ptMat A) (ptMat B) := by
  rw [lieBracket_def, lieBracket_def, ptMat_sub, ptMat_mul, ptMat_mul]

/-- Matrix $\mathcal{PT}$-conjugation is $\mathbb{R}$-linear. -/
theorem ptMat_smul_real (r : ℝ) (M : Mat2) : ptMat ((r : ℂ) • M) = (r : ℂ) • ptMat M := by
  ext i j
  rw [ptMat_entry, Matrix.smul_apply, Matrix.smul_apply, ptMat_entry, smul_eq_mul, smul_eq_mul]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Matrix $\mathcal{PT}$-conjugation is conjugate-$\mathbb{C}$-linear. -/
theorem ptMat_smul_complex (c : ℂ) (M : Mat2) : ptMat (c • M) = star c • ptMat M := by
  ext i j
  rw [ptMat_entry, Matrix.smul_apply, Matrix.smul_apply, ptMat_entry, smul_eq_mul, smul_eq_mul]
  simp only [star_mul]
  ring

/-! ### Pauli matrix $\mathcal{PT}$-parities (`E55`, `E56`) and $\mathfrak{sl}(2)$ commutators -/

/-- Raising ladder matrix $\sigma_+$ is $\mathcal{PT}$-odd (`E56`). -/
theorem ptMat_sigmaPlus : ptMat sigmaPlus = -sigmaPlus := by
  ext i j; rw [ptMat_entry]; fin_cases i <;> fin_cases j <;> simp

/-- Lowering ladder matrix $\sigma_-$ is $\mathcal{PT}$-odd (`E56`). -/
theorem ptMat_sigmaMinus : ptMat sigmaMinus = -sigmaMinus := by
  ext i j; rw [ptMat_entry]; fin_cases i <;> fin_cases j <;> simp

/-- Third Pauli matrix $\sigma_z = \sigma_3$ is $\mathcal{PT}$-even (`E56`). -/
theorem ptMat_sigmaZ : ptMat sigmaZ = sigmaZ := by
  ext i j; rw [ptMat_entry]; fin_cases i <;> fin_cases j <;> simp

/-- First Pauli matrix $\sigma_x$ is $\mathcal{PT}$-odd. -/
theorem ptMat_sigmaX : ptMat sigmaX = -sigmaX := by
  ext i j; rw [ptMat_entry]; fin_cases i <;> fin_cases j <;> simp

/-- Second Pauli matrix $\sigma_y$ is $\mathcal{PT}$-even under $\sigma_z (\cdot)^* \sigma_z$. -/
theorem ptMat_sigmaY : ptMat sigmaY = sigmaY := by
  ext i j; rw [ptMat_entry]; fin_cases i <;> fin_cases j <;> simp

/-- Realization of $\mathcal{PT}$-conjugation via $\mathcal{P} = \sigma_x$ and
$\mathcal{T} = \sigma_y K$: $(\sigma_x \sigma_y) M^* (\sigma_x \sigma_y)^{-1} =
\sigma_z M^* \sigma_z$ (`E55`). -/
theorem ptMat_eq_pauli_conj (M : Mat2) :
    (sigmaX * sigmaY) * matConj M * (sigmaX * sigmaY)⁻¹ = ptMat M := by
  have hsq : (sigmaX * sigmaY) * (-(sigmaX * sigmaY)) = (1 : Mat2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  have hinv : (sigmaX * sigmaY)⁻¹ = -(sigmaX * sigmaY) :=
    Matrix.inv_eq_right_inv hsq
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ptMat_def, matConj_def, Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead,
      Matrix.vecTail, Fin.sum_univ_two] <;>
    · ring_nf
      simp [Complex.I_sq]

/-- Commutator $[\sigma_+, \sigma_-] = \sigma_z$ in $\mathfrak{sl}(2)$. -/
theorem lieBracket_sigmaPlus_sigmaMinus : lieBracket sigmaPlus sigmaMinus = sigmaZ := by
  ext i j; rw [lieBracket_def]; fin_cases i <;> fin_cases j <;> simp

/-- Commutator $[\sigma_z, \sigma_+] = 2\sigma_+$ in $\mathfrak{sl}(2)$. -/
theorem lieBracket_sigmaZ_sigmaPlus : lieBracket sigmaZ sigmaPlus = (2 : ℂ) • sigmaPlus := by
  ext i j; rw [lieBracket_def]; fin_cases i <;> fin_cases j <;> simp; ring

/-- Commutator $[\sigma_z, \sigma_-] = -2\sigma_-$ in $\mathfrak{sl}(2)$. -/
theorem lieBracket_sigmaZ_sigmaMinus :
    lieBracket sigmaZ sigmaMinus = (-2 : ℂ) • sigmaMinus := by
  ext i j; rw [lieBracket_def]; fin_cases i <;> fin_cases j <;> simp; ring

/-! ### Space-time derivative commutation with `ptScalar`, `ptReal`, and `ptField` -/

/-- Spatial derivative commutes with `ptScalar` up to a minus sign. -/
theorem deriv_x_ptScalar (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    deriv (fun y ↦ ptScalar u y t) x = -star (deriv (fun y ↦ u y (-t)) (-x)) :=
  deriv_x_ptScalar_uncond u x t

/-- Temporal derivative commutes with `ptScalar` up to a minus sign. -/
theorem deriv_t_ptScalar (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    deriv (fun s ↦ ptScalar u x s) t = -star (deriv (fun s ↦ u (-x) s) (-t)) :=
  deriv_t_ptScalar_uncond u x t

/-- Higher-order spatial derivative commutes with `ptScalar` with sign $(-1)^n$. -/
theorem iteratedDeriv_x_ptScalar (n : ℕ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    iteratedDeriv n (fun y ↦ ptScalar u y t) x =
      (-1 : ℂ) ^ n * star (iteratedDeriv n (fun y ↦ u y (-t)) (-x)) :=
  iteratedDeriv_x_ptScalar_uncond n u x t

/-- Spatial derivative commutes with `ptReal` up to a minus sign. -/
theorem deriv_x_ptReal (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    deriv (fun y ↦ ptReal u y t) x = -deriv (fun y ↦ u y (-t)) (-x) := by
  rw [ptReal_def, ← iteratedDeriv_one, iteratedDeriv_comp_neg 1 (fun y ↦ u y (-t)) x,
    iteratedDeriv_one]
  simp

/-- Temporal derivative commutes with `ptReal` up to a minus sign. -/
theorem deriv_t_ptReal (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    deriv (fun s ↦ ptReal u x s) t = -deriv (fun s ↦ u (-x) s) (-t) := by
  rw [ptReal_def, ← iteratedDeriv_one, iteratedDeriv_comp_neg 1 (fun s ↦ u (-x) s) t,
    iteratedDeriv_one]
  simp

/-- Higher-order spatial derivative commutes with `ptReal` with sign $(-1)^n$. -/
theorem iteratedDeriv_x_ptReal (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv n (fun y ↦ ptReal u y t) x =
      (-1 : ℝ) ^ n * iteratedDeriv n (fun y ↦ u y (-t)) (-x) := by
  rw [ptReal_def, iteratedDeriv_comp_neg n (fun y ↦ u y (-t)) x]
  simp

/-- Entrywise spatial derivative commutes with `ptField` up to a minus sign. -/
theorem fieldDerivX_ptField (M : ℝ → ℝ → Mat2) (x t : ℝ) :
    fieldDerivX (ptField M) x t = -ptField (fieldDerivX M) x t := by
  ext i j
  simp only [fieldDerivX_apply, Matrix.neg_apply, ptField_apply, ptMat_entry]
  rw [deriv_const_mul_field, deriv_star_uncond, ← iteratedDeriv_one,
    iteratedDeriv_comp_neg 1 (fun y ↦ M y (-t) i j) x, iteratedDeriv_one]
  simp [mul_neg]

/-- Entrywise temporal derivative commutes with `ptField` up to a minus sign. -/
theorem fieldDerivT_ptField (M : ℝ → ℝ → Mat2) (x t : ℝ) :
    fieldDerivT (ptField M) x t = -ptField (fieldDerivT M) x t := by
  ext i j
  simp only [fieldDerivT_apply, Matrix.neg_apply, ptField_apply, ptMat_entry]
  rw [deriv_const_mul_field, deriv_star_uncond, ← iteratedDeriv_one,
    iteratedDeriv_comp_neg 1 (fun s ↦ M (-x) s i j) t, iteratedDeriv_one]
  simp [mul_neg]

/-! ### $\mathcal{PT}$-covariance of the zero-curvature tensor (`Eq3`, `Eq4`) -/

/-- $\mathcal{PT}$-transformation of the zero-curvature tensor (`Eq3`). -/
theorem ptField_zeroCurvature (A B : ℝ → ℝ → Mat2) (x t : ℝ) :
    ptField (zeroCurvature A B) x t = ptZeroCurvature A B x t := by
  rw [ptField_apply, zeroCurvature_def, ptMat_add, ptMat_sub, ptMat_lieBracket,
    ptZeroCurvature_def, fieldDerivT_ptField, fieldDerivX_ptField, ptField_apply, ptField_apply,
    ptField_apply, ptField_apply]
  abel

/-- For $\mathcal{PT}$-odd Lax pairs $(A, B)$, `ptZeroCurvature A B` coincides with
`zeroCurvature A B` (`Eq4`). -/
theorem ptZeroCurvature_eq_zeroCurvature_of_ptOdd {A B : ℝ → ℝ → Mat2}
    (hA : IsPTOddField A) (hB : IsPTOddField B) (x t : ℝ) :
    ptZeroCurvature A B x t = zeroCurvature A B x t := by
  have hAfun : ptField A = fun y s ↦ -A y s := funext fun y ↦ funext (hA y)
  have hBfun : ptField B = fun y s ↦ -B y s := funext fun y ↦ funext (hB y)
  have hdA : fieldDerivT (ptField A) x t = -fieldDerivT A x t := by
    ext i j
    rw [hAfun, fieldDerivT_apply, Matrix.neg_apply, fieldDerivT_apply]
    have hneg : (fun s ↦ (-A x s) i j) = fun s ↦ (-1 : ℂ) * A x s i j := by
      funext s
      simp
    rw [hneg, deriv_const_mul_field]
    ring
  have hdB : fieldDerivX (ptField B) x t = -fieldDerivX B x t := by
    ext i j
    rw [hBfun, fieldDerivX_apply, Matrix.neg_apply, fieldDerivX_apply]
    have hneg : (fun y ↦ (-B y t) i j) = fun y ↦ (-1 : ℂ) * B y t i j := by
      funext y
      simp
    rw [hneg, deriv_const_mul_field]
    ring
  rw [ptZeroCurvature_def, hdA, hdB, hA x t, hB x t, zeroCurvature_def]
  simp only [lieBracket_def, neg_neg, neg_mul, mul_neg]
  abel

/-- Zero curvature of $(A, B)$ is equivalent to vanishing of `ptZeroCurvature A B`. -/
theorem zeroCurvature_eq_zero_iff_ptZeroCurvature_eq_zero (A B : ℝ → ℝ → Mat2) :
    zeroCurvature A B = 0 ↔ ptZeroCurvature A B = 0 := by
  constructor
  · intro h
    funext x t
    rw [← ptField_zeroCurvature, ptField_apply, h, Pi.zero_apply, Pi.zero_apply, ptMat_zero]
    rfl
  · intro h
    funext x t
    have hpt : ptZeroCurvature A B (-x) (-t) = 0 := congrFun (congrFun h (-x)) (-t)
    rw [← ptField_zeroCurvature, ptField_apply, neg_neg, neg_neg, ptMat_eq_zero_iff] at hpt
    exact hpt

/-- For $\mathcal{PT}$-odd Lax pairs $(A, B)$, zero curvature is preserved under
$(A, B) \mapsto (-A^{\mathcal{PT}}, -B^{\mathcal{PT}})$ (`Eq3`, `Eq4`). -/
theorem zeroCurvature_eq_zero_iff_neg_ptField_of_ptOdd {A B : ℝ → ℝ → Mat2}
    (hA : IsPTOddField A) (hB : IsPTOddField B) :
    zeroCurvature A B = 0 ↔
      zeroCurvature (fun x t ↦ -ptField A x t) (fun x t ↦ -ptField B x t) = 0 := by
  have hA' : (fun x t ↦ -ptField A x t) = A := funext fun x ↦ funext fun t ↦ by rw [hA x t, neg_neg]
  have hB' : (fun x t ↦ -ptField B x t) = B := funext fun x ↦ funext fun t ↦ by rw [hB x t, neg_neg]
  rw [hA', hB']

/-- Functional $\mathcal{PT}$-oddness of the spatial KdV Lax component (`Eq4`):
$A(u)^{\mathcal{PT}}(x, t) = -A(u^{\mathcal{PT}})(x, t)$ for an arbitrary field $u$. -/
theorem ptField_kdvLaxA (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    ptField (kdvLaxA u) x t = -kdvLaxA (ptScalar u) x t := by
  rw [ptField_apply, kdvLaxA_def, kdvLaxA_def, ptMat_sub, ptMat_sigmaPlus, ptMat_smul_complex,
    ptMat_sigmaMinus, star_div₀]
  simp only [star_ofNat, ptScalar_apply]
  module

/-- Functional $\mathcal{PT}$-oddness of the temporal KdV Lax component (`Eq4`):
$B(u)^{\mathcal{PT}}(x, t) = -B(u^{\mathcal{PT}})(x, t)$ for an arbitrary field $u$. -/
theorem ptField_kdvLaxB (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    ptField (kdvLaxB u) x t = -kdvLaxB (ptScalar u) x t := by
  have h1 : star (deriv (fun y ↦ u y (-t)) (-x)) = -deriv (fun y ↦ ptScalar u y t) x := by
    have h := deriv_x_ptScalar_uncond u x t
    linear_combination h
  have h2 : star (iteratedDeriv 2 (fun y ↦ u y (-t)) (-x)) =
      iteratedDeriv 2 (fun y ↦ ptScalar u y t) x := by
    have h := iteratedDeriv_x_ptScalar_uncond 2 u x t
    simpa using h.symm
  rw [ptField_apply, kdvLaxB_def, kdvLaxB_def, ptMat_smul_complex, ptMat_add, ptMat_sub,
    ptMat_smul_complex, ptMat_smul_complex, ptMat_smul_complex, ptMat_sigmaZ, ptMat_sigmaPlus,
    ptMat_sigmaMinus]
  simp only [star_div₀, star_ofNat, star_mul, star_add, star_pow, ptScalar_apply, h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-! ### KdV $\mathcal{PT}$-invariance (`E25`, `Eq5`) and KdV Lax pair (`Eq6a`, `Eq6`) -/

/-- The KdV differential polynomial transforms as $\mathcal{PT}(u_t - u u_x - u_{xxx}) =
-(u^{\mathcal{PT}}_t - u^{\mathcal{PT}} u^{\mathcal{PT}}_x - u^{\mathcal{PT}}_{xxx})$ (`E25`). -/
theorem ptScalar_kdvResidual (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    ptScalar (kdvResidual u) x t = -kdvResidual (ptScalar u) x t := by
  rw [ptScalar_apply, kdvResidual_def, kdvResidual_def, deriv_t_ptScalar_uncond, ptScalar_apply,
    deriv_x_ptScalar_uncond, iteratedDeriv_x_ptScalar_uncond]
  simp only [star_sub, star_mul, Odd.neg_one_pow (by decide : Odd 3)]
  ring

/-- The KdV equation is invariant under $u \mapsto u^{\mathcal{PT}}$ (`E25`). -/
theorem kdvResidual_ptScalar_eq_zero_iff (u : ℝ → ℝ → ℂ) :
    kdvResidual (ptScalar u) = 0 ↔ kdvResidual u = 0 := by
  constructor
  · intro h
    funext x t
    have hpt : ptScalar (kdvResidual u) (-x) (-t) = 0 := by
      rw [ptScalar_kdvResidual, h]
      simp
    rw [ptScalar_apply, neg_neg, neg_neg, star_eq_zero] at hpt
    exact hpt
  · intro h
    funext x t
    rw [← neg_neg (kdvResidual (ptScalar u) x t), ← ptScalar_kdvResidual, ptScalar_apply, h]
    simp

/-- In the sign-flipped sector $u^{\mathcal{PT}} = -u$, the KdV equation holds simultaneously for
$u$ and $u^{\mathcal{PT}}$ if and only if the nonlinear convection term $u u_x$ vanishes (`Eq5`). -/
theorem kdvResidual_ptOdd_selection {u : ℝ → ℝ → ℂ} (hu : IsPTOddScalar u) (x t : ℝ) :
    kdvResidual (ptScalar u) x t + kdvResidual u x t = -2 * u x t * deriv (fun y ↦ u y t) x := by
  have hpt : ptScalar u = -u := funext fun y ↦ funext (hu y)
  have hdt : deriv (fun s ↦ (-u) x s) t = -deriv (fun s ↦ u x s) t := by
    have hfn : (fun s ↦ (-u) x s) = fun s ↦ (-1 : ℂ) * u x s := funext fun _ ↦ by simp
    rw [hfn, deriv_const_mul_field]
    ring
  have hdx : deriv (fun y ↦ (-u) y t) x = -deriv (fun y ↦ u y t) x := by
    have hfn : (fun y ↦ (-u) y t) = fun y ↦ (-1 : ℂ) * u y t := funext fun _ ↦ by simp
    rw [hfn, deriv_const_mul_field]
    ring
  have hd3 : iteratedDeriv 3 (fun y ↦ (-u) y t) x = -iteratedDeriv 3 (fun y ↦ u y t) x := by
    have hfn : (fun y ↦ (-u) y t) = fun y ↦ (-1 : ℂ) * u y t := funext fun _ ↦ by simp
    rw [hfn, iteratedDeriv_const_mul_uncond]
    ring
  rw [hpt, kdvResidual_def, kdvResidual_def, hdt, hdx, hd3]
  simp only [Pi.neg_apply]
  ring

/-- Explicit Lax obstruction in the sign-flipped sector $u^{\mathcal{PT}} = -u$ (`Eq5`):
$A(u)^{\mathcal{PT}} + A(u) = -\frac{u}{3}\sigma_-$. -/
theorem ptField_kdvLaxA_add_self_of_isPTOddScalar {u : ℝ → ℝ → ℂ}
    (hu : IsPTOddScalar u) (x t : ℝ) :
    ptField (kdvLaxA u) x t + kdvLaxA u x t = -((u x t / 3) • sigmaMinus) := by
  have hpt : ptScalar u = -u := funext fun y ↦ funext (hu y)
  rw [ptField_kdvLaxA, hpt, kdvLaxA_def, kdvLaxA_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Spatial derivative of `kdvLaxB u` for $C^3_x$ fields. -/
private lemma fieldDerivX_kdvLaxB {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hx : ContDiff ℝ 3 (fun y ↦ u y t)) :
    fieldDerivX (kdvLaxB u) x t =
      (1 / 6 : ℂ) •
        (iteratedDeriv 2 (fun y ↦ u y t) x • sigmaZ -
          (2 * deriv (fun y ↦ u y t) x) • sigmaPlus +
          (iteratedDeriv 3 (fun y ↦ u y t) x +
            (2 * u x t * deriv (fun y ↦ u y t) x) / 3) • sigmaMinus) := by
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y t) x :=
    (hx.differentiable (by decide)).differentiableAt
  have hx2 : ContDiff ℝ 2 (fun y ↦ u y t) := hx.of_le (by decide)
  have hu1 : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x :=
    hx2.differentiable_deriv_two.differentiableAt
  have hu2 : DifferentiableAt ℝ (iteratedDeriv 2 (fun y ↦ u y t)) x := by
    have h2 : ContDiff ℝ 1 (deriv (deriv (fun y ↦ u y t))) := hx.deriv'.deriv'
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (h2.differentiable (by decide)).differentiableAt
  have hd_ux : HasDerivAt (deriv (fun y ↦ u y t)) (iteratedDeriv 2 (fun y ↦ u y t) x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hu1.hasDerivAt
  have hd_uxx : HasDerivAt (iteratedDeriv 2 (fun y ↦ u y t))
      (iteratedDeriv 3 (fun y ↦ u y t) x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact hu2.hasDerivAt
  have hd_entry (i j : Fin 2) :
      HasDerivAt
        (fun y ↦ deriv (fun z ↦ u z t) y * sigmaZ i j - (2 * u y t) * sigmaPlus i j +
          (iteratedDeriv 2 (fun z ↦ u z t) y + (1 / 3 : ℂ) * u y t ^ 2) * sigmaMinus i j)
        (iteratedDeriv 2 (fun y ↦ u y t) x * sigmaZ i j -
          (2 * deriv (fun y ↦ u y t) x) * sigmaPlus i j +
          (iteratedDeriv 3 (fun y ↦ u y t) x +
            (1 / 3 : ℂ) * (2 * u x t ^ 1 * deriv (fun y ↦ u y t) x)) * sigmaMinus i j) x :=
    ((hd_ux.mul_const _).sub ((hu0.hasDerivAt.const_mul (2 : ℂ)).mul_const _)).add
      ((hd_uxx.add ((hu0.hasDerivAt.pow 2).const_mul (1 / 3 : ℂ))).mul_const _)
  ext i j
  rw [fieldDerivX_apply]
  have hfun : (fun y ↦ kdvLaxB u y t i j) =
      fun y ↦ (1 / 6 : ℂ) *
        (deriv (fun z ↦ u z t) y * sigmaZ i j - (2 * u y t) * sigmaPlus i j +
          (iteratedDeriv 2 (fun z ↦ u z t) y + (1 / 3 : ℂ) * u y t ^ 2) * sigmaMinus i j) := by
    funext y
    rw [kdvLaxB_def, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hfun, deriv_const_mul_field, (hd_entry i j).deriv]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Temporal derivative of `kdvLaxA u`. -/
private lemma fieldDerivT_kdvLaxA (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    fieldDerivT (kdvLaxA u) x t = (-(deriv (fun s ↦ u x s) t / 6)) • sigmaMinus := by
  ext i j
  rw [fieldDerivT_apply, Matrix.smul_apply, smul_eq_mul]
  have hfun : (fun s ↦ kdvLaxA u x s i j) =
      fun s ↦ sigmaPlus i j + (-(sigmaMinus i j / 6)) * u x s := by
    funext s
    rw [kdvLaxA_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfun, deriv_const_add, deriv_const_mul_field]
  ring

/-- Zero-curvature identity for the KdV Lax pair (`Eq6a`):
$F_{tx} = -\frac{1}{6}(u_t + u u_x + u_{xxx})\sigma_-$. -/
theorem zeroCurvature_kdvLax {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hx : ContDiff ℝ 3 (fun y ↦ u y t)) :
    zeroCurvature (kdvLaxA u) (kdvLaxB u) x t =
      (-(deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x +
        iteratedDeriv 3 (fun y ↦ u y t) x) / 6) • sigmaMinus := by
  rw [zeroCurvature_def, fieldDerivT_kdvLaxA, fieldDerivX_kdvLaxB hx,
    kdvLaxA_def, kdvLaxB_def, lieBracket_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Equivalence of the zero-curvature condition for the literal KdV Lax pair `(kdvLaxA, kdvLaxB)`
in `Eq6a` and $u_t + u u_x + u_{xxx} = 0$. -/
theorem zeroCurvature_kdvLax_eq_zero_iff {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hx : ContDiff ℝ 3 (fun y ↦ u y t)) :
    zeroCurvature (kdvLaxA u) (kdvLaxB u) x t = 0 ↔
      deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x +
        iteratedDeriv 3 (fun y ↦ u y t) x = 0 := by
  rw [zeroCurvature_kdvLax hx]
  constructor
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.smul_apply, sigmaMinus_eq_of, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply,
      smul_eq_mul] at h10
    linear_combination -6 * h10
  · intro h
    simp [h]

/-- Sign-aligned KdV Lax pair `(kdvLaxA u, -kdvLaxB u)` matching `E25`
($u_t = u u_x + u_{xxx}$): $F_{tx} = -\frac{1}{6}(u_t - u u_x - u_{xxx})\sigma_-$. -/
theorem zeroCurvature_kdvLax_negB {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hx : ContDiff ℝ 3 (fun y ↦ u y t)) :
    zeroCurvature (kdvLaxA u) (fun y s ↦ -kdvLaxB u y s) x t =
      (-(kdvResidual u x t) / 6) • sigmaMinus := by
  have hdB : fieldDerivX (fun y s ↦ -kdvLaxB u y s) x t = -fieldDerivX (kdvLaxB u) x t := by
    ext i j
    rw [fieldDerivX_apply, Matrix.neg_apply, fieldDerivX_apply]
    have hfun : (fun y ↦ (-kdvLaxB u y t) i j) = fun y ↦ (-1 : ℂ) * kdvLaxB u y t i j :=
      funext fun _ ↦ by simp
    rw [hfun, deriv_const_mul_field]
    ring
  rw [zeroCurvature_def, fieldDerivT_kdvLaxA, hdB, fieldDerivX_kdvLaxB hx,
    kdvLaxA_def, kdvLaxB_def, kdvResidual_def, lieBracket_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Real-to-complex lifting for real-variable derivatives. -/
private lemma deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ ↦ ((f y : ℝ) : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hns : ¬DifferentiableAt ℝ (fun y : ℝ ↦ ((f y : ℝ) : ℂ)) x := by
      intro hcf
      have hcomp := Complex.reCLM.differentiableAt.comp x hcf
      have hre : (⇑Complex.reCLM ∘ fun y : ℝ ↦ ((f y : ℝ) : ℂ)) = f :=
        funext fun y ↦ Complex.ofReal_re (f y)
      rw [hre] at hcomp
      exact hf hcomp
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hns,
      Complex.ofReal_zero]

/-- Derivative of the real soliton profile $f(\theta) = 12 \mathrm{sech}^2 \theta$. -/
private lemma solitonProfile_hasDerivAt (theta : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 12 * (Real.cosh z)⁻¹ ^ 2)
      (-24 * Real.sinh theta * (Real.cosh theta)⁻¹ ^ 3) theta := by
  have hcosh : HasDerivAt Real.cosh (Real.sinh theta) theta := Real.hasDerivAt_cosh theta
  have hne : Real.cosh theta ≠ 0 := (Real.cosh_pos theta).ne'
  have hinv := (hcosh.inv hne).pow 2
  convert hinv.const_mul (12 : ℝ) using 1
  simp only [Pi.inv_apply, Nat.cast_ofNat, div_eq_mul_inv, (inv_pow _ 2).symm]
  norm_num
  ring

/-- Second derivative of $f(\theta) = 12 \mathrm{sech}^2 \theta$. -/
private lemma solitonProfile_secondDeriv (theta : ℝ) :
    HasDerivAt (fun z : ℝ ↦ -24 * Real.sinh z * (Real.cosh z)⁻¹ ^ 3)
      (48 * (Real.cosh theta)⁻¹ ^ 2 - 72 * (Real.cosh theta)⁻¹ ^ 4) theta := by
  have hsinh : HasDerivAt Real.sinh (Real.cosh theta) theta := Real.hasDerivAt_sinh theta
  have hcosh : HasDerivAt Real.cosh (Real.sinh theta) theta := Real.hasDerivAt_cosh theta
  have hne : Real.cosh theta ≠ 0 := (Real.cosh_pos theta).ne'
  have h1 := (hsinh.const_mul (-24 : ℝ)).mul ((hcosh.inv hne).pow 3)
  have hid : Real.sinh theta ^ 2 = Real.cosh theta ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq theta]
  have hcancel : Real.cosh theta * (Real.cosh theta)⁻¹ = 1 := mul_inv_cancel₀ hne
  convert h1 using 1
  simp only [Pi.inv_apply, Pi.pow_apply, Nat.cast_ofNat, div_eq_mul_inv, (inv_pow _ 2).symm]
  norm_num
  have hsplit : -(24 * Real.cosh theta * (Real.cosh theta ^ 3)⁻¹) =
      -24 * (Real.cosh theta * (Real.cosh theta)⁻¹) * (Real.cosh theta ^ 2)⁻¹ := by
    rw [← inv_pow, ← inv_pow]
    ring
  rw [hsplit, hcancel, ← inv_pow, ← inv_pow]
  have hsinh_sq : 24 * Real.sinh theta * (3 * (Real.cosh theta)⁻¹ ^ 2 *
      (Real.sinh theta * (Real.cosh theta)⁻¹ ^ 2)) =
      72 * Real.sinh theta ^ 2 * (Real.cosh theta)⁻¹ ^ 4 := by ring
  rw [hsinh_sq, hid]
  linear_combination -72 * (Real.cosh theta * (Real.cosh theta)⁻¹ + 1) *
    (Real.cosh theta)⁻¹ ^ 2 * hcancel

/-- Third derivative of $f(\theta) = 12 \mathrm{sech}^2 \theta$. -/
private lemma solitonProfile_thirdDeriv (theta : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 48 * (Real.cosh z)⁻¹ ^ 2 - 72 * (Real.cosh z)⁻¹ ^ 4)
      (-96 * Real.sinh theta * (Real.cosh theta)⁻¹ ^ 3 +
        288 * Real.sinh theta * (Real.cosh theta)⁻¹ ^ 5) theta := by
  have hcosh : HasDerivAt Real.cosh (Real.sinh theta) theta := Real.hasDerivAt_cosh theta
  have hne : Real.cosh theta ≠ 0 := (Real.cosh_pos theta).ne'
  have h1 := ((hcosh.inv hne).pow 2).const_mul (48 : ℝ)
  have h2 := ((hcosh.inv hne).pow 4).const_mul (72 : ℝ)
  convert h1.sub h2 using 1
  simp only [Pi.inv_apply, Nat.cast_ofNat, div_eq_mul_inv, (inv_pow _ 2).symm]
  norm_num
  ring

/-- Global witness that the literal Lax pair `(kdvLaxA u, kdvLaxB u)` of `Eq6a` satisfies
$F_{tx} = 0$ everywhere on the $\mathcal{PT}$-even decaying KdV 1-soliton
$u(x, t) = 12 \mathrm{sech}^2(x - 4t)$ while `kdvResidual u 1 0 ≠ 0` (`E25` vs `Eq6a`). -/
theorem eq6a_e25_sign_counterexample :
    let u : ℝ → ℝ → ℂ := fun x t ↦ ((12 * (Real.cosh (x - 4 * t))⁻¹ ^ 2 : ℝ) : ℂ)
    IsPTEvenScalar u ∧
      (∀ x t : ℝ, zeroCurvature (kdvLaxA u) (kdvLaxB u) x t = 0) ∧
      kdvResidual u 1 0 ≠ 0 := by
  intro u
  have hdx_fn : ∀ y s : ℝ, deriv (fun z ↦ u z s) y =
      ((-24 * Real.sinh (y - 4 * s) * (Real.cosh (y - 4 * s))⁻¹ ^ 3 : ℝ) : ℂ) := by
    intro y s
    have hlin : HasDerivAt (fun z : ℝ ↦ z - 4 * s) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (4 * s)
    have hd := ((solitonProfile_hasDerivAt (y - 4 * s)).comp y hlin).deriv
    rw [deriv_ofReal_comp (fun z : ℝ ↦ 12 * (Real.cosh (z - 4 * s))⁻¹ ^ 2) y]
    exact congrArg Complex.ofReal (hd.trans (mul_one _))
  have hdt_fn : ∀ y s : ℝ, deriv (fun r ↦ u y r) s =
      ((96 * Real.sinh (y - 4 * s) * (Real.cosh (y - 4 * s))⁻¹ ^ 3 : ℝ) : ℂ) := by
    intro y s
    have hlin : HasDerivAt (fun r : ℝ ↦ y - 4 * r) (-4) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ y - 4 * r) (0 - 4 * 1) s :=
        (hasDerivAt_const s y).sub ((hasDerivAt_id s).const_mul (4 : ℝ))
      convert h1 using 1
      ring
    have hd := ((solitonProfile_hasDerivAt (y - 4 * s)).comp s hlin).deriv
    rw [deriv_ofReal_comp (fun r : ℝ ↦ 12 * (Real.cosh (y - 4 * r))⁻¹ ^ 2) s]
    exact congrArg Complex.ofReal (hd.trans (by ring))
  have hdx2_fn : ∀ y s : ℝ, iteratedDeriv 2 (fun z ↦ u z s) y =
      ((48 * (Real.cosh (y - 4 * s))⁻¹ ^ 2 - 72 * (Real.cosh (y - 4 * s))⁻¹ ^ 4 : ℝ) : ℂ) := by
    intro y s
    have hlin : HasDerivAt (fun z : ℝ ↦ z - 4 * s) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (4 * s)
    have hd := ((solitonProfile_secondDeriv (y - 4 * s)).comp y hlin).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun z ↦ hdx_fn z s, deriv_ofReal_comp]
    exact congrArg Complex.ofReal (hd.trans (mul_one _))
  have hdx3_fn : ∀ y s : ℝ, iteratedDeriv 3 (fun z ↦ u z s) y =
      ((-96 * Real.sinh (y - 4 * s) * (Real.cosh (y - 4 * s))⁻¹ ^ 3 +
        288 * Real.sinh (y - 4 * s) * (Real.cosh (y - 4 * s))⁻¹ ^ 5 : ℝ) : ℂ) := by
    intro y s
    have hlin : HasDerivAt (fun z : ℝ ↦ z - 4 * s) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (4 * s)
    have hd := ((solitonProfile_thirdDeriv (y - 4 * s)).comp y hlin).deriv
    rw [iteratedDeriv_succ, funext fun z ↦ hdx2_fn z s, deriv_ofReal_comp]
    exact congrArg Complex.ofReal (hd.trans (mul_one _))
  refine ⟨?_, ?_, ?_⟩
  · intro x t
    simp only [ptScalar_apply, u, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inj]
    have harg : -x - 4 * -t = -(x - 4 * t) := by ring
    rw [harg, Real.cosh_neg]
  · intro x t
    have hx : ContDiff ℝ 3 (fun y ↦ u y t) := by
      have hne : ∀ y : ℝ, Real.cosh (y - 4 * t) ≠ 0 := fun y ↦ (Real.cosh_pos _).ne'
      have hsub : ContDiff ℝ 3 (fun y : ℝ ↦ y - 4 * t) := contDiff_id.sub contDiff_const
      have hinv : ContDiff ℝ 3 (fun y : ℝ ↦ (Real.cosh (y - 4 * t))⁻¹) :=
        (Real.contDiff_cosh.comp hsub).inv hne
      exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hinv.pow 2))
    rw [zeroCurvature_kdvLax_eq_zero_iff hx, hdt_fn, hdx_fn, hdx3_fn]
    simp only [u, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
    ring
  · rw [kdvResidual_def, hdt_fn, hdx_fn, hdx3_fn]
    simp only [u, mul_zero, sub_zero, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ne_eq,
      Complex.ofReal_eq_zero]
    have hval :
        96 * Real.sinh 1 * (Real.cosh 1)⁻¹ ^ 3 -
          12 * (Real.cosh 1)⁻¹ ^ 2 * (-24 * Real.sinh 1 * (Real.cosh 1)⁻¹ ^ 3) -
          (-96 * Real.sinh 1 * (Real.cosh 1)⁻¹ ^ 3 +
            288 * Real.sinh 1 * (Real.cosh 1)⁻¹ ^ 5) =
        192 * Real.sinh 1 * (Real.cosh 1)⁻¹ ^ 3 := by ring
    rw [hval]
    have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
    have hc : 0 < (Real.cosh 1)⁻¹ ^ 3 := pow_pos (inv_pos.mpr (Real.cosh_pos 1)) 3
    positivity

/-- In the $\mathcal{PT}$-even sector $u^{\mathcal{PT}} = u$, the spatial KdV Lax component $A$ is
$\mathcal{PT}$-odd (`Eq6`). -/
theorem isPTOddField_kdvLaxA_of_isPTEvenScalar {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u) :
    IsPTOddField (kdvLaxA u) := by
  intro x t
  have hpt : ptScalar u = u := funext fun y ↦ funext (hu y)
  rw [ptField_kdvLaxA, hpt]

/-- In the $\mathcal{PT}$-even sector $u^{\mathcal{PT}} = u$, the temporal KdV Lax component $B$ is
$\mathcal{PT}$-odd (`Eq6`). -/
theorem isPTOddField_kdvLaxB_of_isPTEvenScalar {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u) :
    IsPTOddField (kdvLaxB u) := by
  intro x t
  have hpt : ptScalar u = u := funext fun y ↦ funext (hu y)
  rw [ptField_kdvLaxB, hpt]

end

end Papers.arxiv_2510_05065
