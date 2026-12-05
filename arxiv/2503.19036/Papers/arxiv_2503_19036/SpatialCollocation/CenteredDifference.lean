module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2503_19036.SpatialCollocation.PeriodicCollocation

import PaperLib.NumericalAnalysis.FiniteDifference.Propagator
import PaperLib.NumericalAnalysis.FiniteDifference.Stencil

/-!
# Second-Order Centered-Difference Operator and Spectral Analysis

This module specializes the periodic Lagrange collocation framework to the three-node (`n = 3`)
second-order centered difference operator $D'$, establishes its padding invariance, antisymmetry
($\nu = 0$), symmetry ($c = 0$), closed-form DFT eigenvalues $\lambda'_\eta$, and strict open
left-half-plane spectrum for $\nu > 0$ and $\eta \not\equiv 0 \pmod{N + 1}$, and includes the
witness refuting the printed $+2$ center-entry typo in the source numerical experiments section.

## Main declarations

* `lagrangeFirstDerivWeight_one`, `lagrangeSecondDerivWeight_one`
* `centeredFirstDerivWeight`, `centeredSecondDerivWeight`, `centeredDiffWeight`,
  `centeredDiffMatrix`, `centeredDiffMatrix_eq_one`
* `centeredDiffEigenvalue`, `centeredDiffMatrix_mulVec_dftModeVec`,
  `centeredDiffMatrix_diagonalize`
* `centeredDiffMatrix_transpose_of_diff_zero`, `centeredDiffMatrix_isSymm_of_adv_zero`,
  `centeredDiffEigenvalue_re_neg_iff`
* `centeredSecondDerivWeightSourceTypo`, `centeredDiffWeightSourceTypo`,
  `centeredDiffMatrixSourceTypo`, `centeredDiffMatrixSourceTypo_mulVec_ones`,
  `centeredDiffEigenvalueSourceTypo_zero_pos`

## Source correspondence

`main.tex` (`arXiv:2503.19036`), Section "Numerical Experiments": second-order centered operator
$D'$ and its eigenvalues $\lambda'$.

## Formalization Notes

* The displayed second-derivative stencil vector $\mathbf{w}_2'$ in Section "Numerical
  Experiments" prints `+2` at the center instead of `-2`, placing constants outside $\ker(D')$
  (`centeredDiffMatrixSourceTypo_mulVec_ones`, `centeredDiffEigenvalueSourceTypo_zero_pos`).
* For $\nu > 0$, the zero mode has real part `0` rather than strictly negative real part
  (`centeredDiffEigenvalue_zero_mod`, `centeredDiffEigenvalue_re_neg_iff`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2503_19036

/-! ### 1. Second-Order Centered-Difference Operator and Spectral Analysis -/

section CenteredDifference

private lemma sum_fin_centered3 {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 1 ≤ m)
    (f : Fin (2 * m + 1) → M)
    (hf : ∀ j : Fin (2 * m + 1), j.1 + 1 ≠ m → j.1 ≠ m → j.1 ≠ m + 1 → f j = 0) :
    (∑ j : Fin (2 * m + 1), f j) =
      f ⟨m - 1, by omega⟩ + f ⟨m, by omega⟩ + f ⟨m + 1, by omega⟩ := by
  let leftIdx : Fin (2 * m + 1) := ⟨m - 1, by omega⟩
  let midIdx : Fin (2 * m + 1) := ⟨m, by omega⟩
  let rightIdx : Fin (2 * m + 1) := ⟨m + 1, by omega⟩
  have hlm : leftIdx ≠ midIdx := by simp [Fin.ext_iff, leftIdx, midIdx]; omega
  have hlr : leftIdx ≠ rightIdx := by simp [Fin.ext_iff, leftIdx, rightIdx]
  have hmr : midIdx ≠ rightIdx := by simp [Fin.ext_iff, midIdx, rightIdx]
  rw [← Finset.sum_subset (Finset.subset_univ {leftIdx, midIdx, rightIdx}) ?_]
  · rw [Finset.sum_insert (by simp [hlm, hlr]), Finset.sum_insert (by simp [hmr]),
      Finset.sum_singleton, add_assoc]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, leftIdx, midIdx, rightIdx]
      at hj; push Not at hj; exact hf j (by omega) (by omega) (by omega)

/-- Exact first- and second-derivative Lagrange collocation weights for `m = 1` (`n = 3`). -/
theorem lagrangeFirstDerivWeight_one :
    lagrangeFirstDerivWeight 1 = ![-(1 / 2 : ℝ), 0, 1 / 2] := by
  have huniv : unitCenteredStencil 1 = NumericalAnalysis.uniform3Nodes (0 : ℝ) 1 := by
    ext j; simp [unitCenteredStencil_apply, NumericalAnalysis.uniform3Nodes_apply]
  have hf := NumericalAnalysis.fornbergDiffMatrix_uniform3_one (0 : ℝ) (one_ne_zero (α := ℝ))
  ext j; have he := congrFun (congrFun hf 1) j
  rw [← huniv, NumericalAnalysis.fornbergDiffMatrix_apply,
    NumericalAnalysis.uniform3Diff1Matrix_apply] at he
  have hmid : unitCenteredStencil 1 (1 : Fin 3) = 0 := by simp [unitCenteredStencil_apply]
  simp only [lagrangeFirstDerivWeight_def]; simpa [hmid] using he

theorem lagrangeSecondDerivWeight_one :
    lagrangeSecondDerivWeight 1 = ![(1 : ℝ), -2, 1] := by
  have huniv : unitCenteredStencil 1 = NumericalAnalysis.uniform3Nodes (0 : ℝ) 1 := by
    ext j; simp [unitCenteredStencil_apply, NumericalAnalysis.uniform3Nodes_apply]
  have hf := NumericalAnalysis.fornbergDiffMatrix_uniform3_two (0 : ℝ) (one_ne_zero (α := ℝ))
  ext j; have he := congrFun (congrFun hf 1) j
  rw [← huniv, NumericalAnalysis.fornbergDiffMatrix_apply,
    NumericalAnalysis.uniform3Diff2Matrix_apply] at he
  have hmid : unitCenteredStencil 1 (1 : Fin 3) = 0 := by simp [unitCenteredStencil_apply]
  simp only [lagrangeSecondDerivWeight_def]; simpa [hmid] using he

/-- Padded second-order centered first-derivative stencil weights on `Fin (2 * m + 1)`. -/
noncomputable def centeredFirstDerivWeight (m : ℕ) (j : Fin (2 * m + 1)) : ℝ :=
  if j.1 + 1 = m then -(1 / 2) else if j.1 = m + 1 then 1 / 2 else 0
/-- Padded second-order centered second-derivative stencil weights on `Fin (2 * m + 1)`. -/
noncomputable def centeredSecondDerivWeight (m : ℕ) (j : Fin (2 * m + 1)) : ℝ :=
  if j.1 + 1 = m then 1 else if j.1 = m then -2 else if j.1 = m + 1 then 1 else 0
theorem centeredFirstDerivWeight_def (m : ℕ) (j : Fin (2 * m + 1)) :
    centeredFirstDerivWeight m j =
      if j.1 + 1 = m then -(1 / 2) else if j.1 = m + 1 then 1 / 2 else 0 := rfl
theorem centeredSecondDerivWeight_def (m : ℕ) (j : Fin (2 * m + 1)) :
    centeredSecondDerivWeight m j =
      if j.1 + 1 = m then 1 else if j.1 = m then -2 else if j.1 = m + 1 then 1 else 0 := rfl
theorem centeredFirstDerivWeight_one :
    centeredFirstDerivWeight 1 = lagrangeFirstDerivWeight 1 := by
  rw [lagrangeFirstDerivWeight_one]; ext j; fin_cases j <;> simp [centeredFirstDerivWeight_def]
theorem centeredSecondDerivWeight_one :
    centeredSecondDerivWeight 1 = lagrangeSecondDerivWeight 1 := by
  rw [lagrangeSecondDerivWeight_one]; ext j; fin_cases j <;> simp [centeredSecondDerivWeight_def]
theorem centeredFirstDerivWeight_rev {m : ℕ} (hm : 1 ≤ m) :
    centeredFirstDerivWeight m ∘ Fin.rev = -centeredFirstDerivWeight m := by
  ext j; have hr : (Fin.rev j).1 = 2 * m + 1 - (j.1 + 1) := Fin.val_rev j
  have hle : j.1 ≤ 2 * m := Nat.le_of_lt_succ j.isLt
  simp only [Function.comp_apply, Pi.neg_apply, centeredFirstDerivWeight_def, hr]
  split_ifs <;> first | omega | ring
theorem centeredSecondDerivWeight_rev {m : ℕ} (hm : 1 ≤ m) :
    centeredSecondDerivWeight m ∘ Fin.rev = centeredSecondDerivWeight m := by
  ext j; have hr : (Fin.rev j).1 = 2 * m + 1 - (j.1 + 1) := Fin.val_rev j
  have hle : j.1 ≤ 2 * m := Nat.le_of_lt_succ j.isLt
  simp only [Function.comp_apply, centeredSecondDerivWeight_def, hr]
  split_ifs <;> first | omega | norm_num

/-- Combined second-order centered-difference stencil weights `-(c / h_x) w_1' + (ν / h_x^2) w_2'`.
-/
noncomputable def centeredDiffWeight (P c ν : ℝ) (N m : ℕ) : Fin (2 * m + 1) → ℝ :=
  combinedStencilWeight c ν (gridSpacing P N)
    (centeredFirstDerivWeight m) (centeredSecondDerivWeight m)
/-- Second-order centered-difference periodic differentiation matrix `D'` on `Fin (N + 1)`. -/
noncomputable def centeredDiffMatrix (P c ν : ℝ) (N m : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := diffMatrix N m (centeredDiffWeight P c ν N m)
theorem centeredDiffWeight_def (P c ν : ℝ) (N m : ℕ) :
    centeredDiffWeight P c ν N m = combinedStencilWeight c ν (gridSpacing P N)
      (centeredFirstDerivWeight m) (centeredSecondDerivWeight m) := rfl
theorem centeredDiffMatrix_def (P c ν : ℝ) (N m : ℕ) :
    centeredDiffMatrix P c ν N m = diffMatrix N m (centeredDiffWeight P c ν N m) := rfl
theorem centeredDiffWeight_one (P c ν : ℝ) (N : ℕ) :
    centeredDiffWeight P c ν N 1 = combinedStencilWeight c ν (gridSpacing P N)
      (lagrangeFirstDerivWeight 1) (lagrangeSecondDerivWeight 1) := by
  rw [centeredDiffWeight_def, centeredFirstDerivWeight_one, centeredSecondDerivWeight_one]

/-- Padding invariance: for every `1 ≤ m`, `centeredDiffMatrix P c ν N m` equals
`centeredDiffMatrix P c ν N 1`. -/
theorem centeredDiffMatrix_eq_one (P c ν : ℝ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    centeredDiffMatrix P c ν N m = centeredDiffMatrix P c ν N 1 := by
  ext k l
  simp only [centeredDiffMatrix_def, diffMatrix_apply, centeredDiffWeight_def,
    combinedStencilWeight_apply, centeredFirstDerivWeight_def, centeredSecondDerivWeight_def]
  rw [sum_fin_centered3 hm _ (fun j h1 h2 h3 ↦ by simp [h1, h2, h3]), Fin.sum_univ_three]
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hL : periodicStencilCol N m k ⟨m - 1, by omega⟩ = periodicStencilCol N 1 k 0 := by
    ext; simp only [periodicStencilCol_def, Fin.val_zero, Nat.cast_zero]; rw [hm1]; simp
  have hM : periodicStencilCol N m k ⟨m, by omega⟩ = periodicStencilCol N 1 k 1 := by
    ext; simp [periodicStencilCol_def]
  have hR : periodicStencilCol N m k ⟨m + 1, by omega⟩ = periodicStencilCol N 1 k 2 := by
    ext; simp only [periodicStencilCol_def]; push_cast; simp; ring_nf
  have hL1 : (m - 1) + 1 = m := by omega
  have hM1 : ¬ m + 1 = m := by omega
  have hM2 : ¬ m = m + 1 := by omega
  have hR1 : ¬ (m + 1) + 1 = m := by omega
  rw [hL, hM, hR]
  simp only [Fin.val_zero, Fin.val_one, hL1, hM1, hM2, hR1, ite_true, ite_false]; norm_num

/-- Closed-form eigenvalue `λ'_η` of `centeredDiffMatrix`. -/
noncomputable def centeredDiffEigenvalue (P c ν : ℝ) (N : ℕ) (η : ℤ) : ℂ :=
  -Complex.I * ((c / gridSpacing P N : ℝ) : ℂ) *
      (Real.sin (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)) : ℂ) -
    ((4 * ν / gridSpacing P N ^ 2 : ℝ) : ℂ) *
      (Real.sin (Real.pi * (η : ℝ) / (N + 1 : ℝ)) ^ 2 : ℂ)
theorem centeredDiffEigenvalue_def (P c ν : ℝ) (N : ℕ) (η : ℤ) :
    centeredDiffEigenvalue P c ν N η = -Complex.I * ((c / gridSpacing P N : ℝ) : ℂ) *
        (Real.sin (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)) : ℂ) -
      ((4 * ν / gridSpacing P N ^ 2 : ℝ) : ℂ) *
        (Real.sin (Real.pi * (η : ℝ) / (N + 1 : ℝ)) ^ 2 : ℂ) := rfl
theorem centeredDiffEigenvalue_eq_cos_sub_one (P c ν : ℝ) (N : ℕ) (η : ℤ) :
    centeredDiffEigenvalue P c ν N η = -Complex.I * ((c / gridSpacing P N : ℝ) : ℂ) *
        (Real.sin (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)) : ℂ) +
      ((2 * ν / gridSpacing P N ^ 2 : ℝ) : ℂ) *
        ((Real.cos (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)) - 1 : ℝ) : ℂ) := by
  rw [centeredDiffEigenvalue_def]
  have hcos : Real.cos (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)) - 1 =
      -(2 * Real.sin (Real.pi * (η : ℝ) / (N + 1 : ℝ)) ^ 2) := by
    rw [show 2 * Real.pi * (η : ℝ) / (N + 1 : ℝ) = 2 * (Real.pi * (η : ℝ) / (N + 1 : ℝ)) by ring,
      Real.cos_two_mul, Real.cos_sq']; ring
  rw [hcos]; push_cast; ring

private lemma exp_sub_exp_neg_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma exp_add_exp_neg_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
  rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Closed-form identification of the eigenvalues of `centeredDiffMatrix P c ν N m` (`1 ≤ m`). -/
theorem diffMatrixEigenvalue_centeredDiffWeight (P c ν : ℝ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (η : ℤ) :
    diffMatrixEigenvalue N m (centeredDiffWeight P c ν N m) η =
      centeredDiffEigenvalue P c ν N η := by
  rw [centeredDiffWeight_def, combinedStencilWeight_def, diffMatrixEigenvalue_add,
    diffMatrixEigenvalue_smul, diffMatrixEigenvalue_smul]
  set θ : ℝ := 2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)
  have hθ_minus : 2 * Real.pi * Complex.I * ((((m - 1 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℂ) *
      (η : ℂ) / (N + 1 : ℂ) = -(θ : ℂ) * Complex.I := by
    rw [show ((m - 1 : ℕ) : ℤ) - (m : ℤ) = -1 by omega]; simp only [θ]; push_cast; ring
  have hθ_mid : 2 * Real.pi * Complex.I * (((m : ℤ) - (m : ℤ) : ℤ) : ℂ) *
      (η : ℂ) / (N + 1 : ℂ) = 0 := by simp
  have hθ_plus : 2 * Real.pi * Complex.I * ((((m + 1 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℂ) *
      (η : ℂ) / (N + 1 : ℂ) = (θ : ℂ) * Complex.I := by
    rw [show ((m + 1 : ℕ) : ℤ) - (m : ℤ) = 1 by omega]; simp only [θ]; push_cast; ring
  have hL1 : m - 1 + 1 = m := by omega
  have hM1 : ¬ m + 1 = m := by omega
  have hM2 : ¬ m = m + 1 := by omega
  have hR1 : ¬ m + 1 + 1 = m := by omega
  have heig1 : diffMatrixEigenvalue N m (centeredFirstDerivWeight m) η =
      Complex.I * (Real.sin θ : ℂ) := by
    rw [diffMatrixEigenvalue_def, sum_fin_centered3 hm _ (fun j h1 _ h3 ↦ by
      simp [centeredFirstDerivWeight_def, h1, h3])]
    simp only [centeredFirstDerivWeight_def, hL1, hM1, hM2, hR1, ite_true, ite_false]
    rw [hθ_minus, hθ_plus]
    have hsin := exp_sub_exp_neg_mul_I θ
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_zero, zero_mul, add_zero]
    linear_combination (1 / 2 : ℂ) * hsin
  have heig2 : diffMatrixEigenvalue N m (centeredSecondDerivWeight m) η =
      2 * ((Real.cos θ - 1 : ℝ) : ℂ) := by
    rw [diffMatrixEigenvalue_def, sum_fin_centered3 hm _ (fun j h1 h2 h3 ↦ by
      simp [centeredSecondDerivWeight_def, h1, h2, h3])]
    simp only [centeredSecondDerivWeight_def, hL1, hM1, hR1, ite_true, ite_false]
    rw [hθ_minus, hθ_mid, hθ_plus, Complex.exp_zero]
    have hcos := exp_add_exp_neg_mul_I θ
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_sub]
    linear_combination hcos
  rw [heig1, heig2, centeredDiffEigenvalue_eq_cos_sub_one]
  simp only [θ, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]; ring

theorem centeredDiffMatrix_mulVec_dftModeVec (P c ν : ℝ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (η : ℤ) :
    (centeredDiffMatrix P c ν N m).map Complex.ofReal *ᵥ dftModeVec N η =
      centeredDiffEigenvalue P c ν N η • dftModeVec N η := by
  rw [centeredDiffMatrix_def, diffMatrix_mulVec_dftModeVec,
    diffMatrixEigenvalue_centeredDiffWeight P c ν N hm η]

theorem centeredDiffMatrix_diagonalize (P c ν : ℝ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (dftUnitaryMatrix N)ᴴ * (centeredDiffMatrix P c ν N m).map Complex.ofReal * dftUnitaryMatrix N =
      Matrix.diagonal (fun r ↦ centeredDiffEigenvalue P c ν N (centeredFreqRep N r)) := by
  rw [centeredDiffMatrix_def, dftUnitaryMatrix_diagonalize]
  congr 1; ext r; exact diffMatrixEigenvalue_centeredDiffWeight P c ν N hm (centeredFreqRep N r)

/-- When `ν = 0`, `centeredDiffMatrix` is antisymmetric (`(D')ᵀ = -D'`) and eigenvalues are
purely imaginary. -/
theorem centeredDiffMatrix_transpose_of_diff_zero (P c : ℝ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (centeredDiffMatrix P c 0 N m)ᵀ = -centeredDiffMatrix P c 0 N m := by
  rw [centeredDiffMatrix_def, diffMatrix_transpose, ← diffMatrix_neg]; congr 1; ext j
  simp only [Function.comp_apply, Pi.neg_apply, centeredDiffWeight_def, combinedStencilWeight_apply,
    zero_div, zero_mul, add_zero]
  have hrev := congrFun (centeredFirstDerivWeight_rev hm) j
  simp only [Function.comp_apply, Pi.neg_apply] at hrev; rw [hrev]; ring

theorem centeredDiffEigenvalue_re_of_diff_zero (P c : ℝ) (N : ℕ) (η : ℤ) :
    (centeredDiffEigenvalue P c 0 N η).re = 0 := by
  simp only [centeredDiffEigenvalue_def, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
    sub_zero, Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, Complex.ofReal_re,
    Complex.ofReal_im]

theorem centeredDiffEigenvalue_im_pos_witness {P c : ℝ} (hP : 0 < P) (hc : 0 < c)
    {N : ℕ} (hN : 2 ≤ N) :
    (centeredDiffEigenvalue P c 0 N 1).im < 0 ∧ (centeredDiffEigenvalue P c 0 N 1).im ≠ 0 := by
  have him : (centeredDiffEigenvalue P c 0 N 1).im =
      -(c / gridSpacing P N * Real.sin (2 * Real.pi / (N + 1 : ℝ))) := by
    simp only [centeredDiffEigenvalue_def, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
      sub_zero, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Int.cast_one, mul_one]; ring
  have hlt : 2 * Real.pi / (N + 1 : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)]
    have h3 : (3 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast (by omega : 3 ≤ N + 1)
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  have hneg : -(c / gridSpacing P N * Real.sin (2 * Real.pi / (N + 1 : ℝ))) < 0 := by
    have := div_pos hc (gridSpacing_pos hP N); nlinarith
  rw [him]; exact ⟨hneg, hneg.ne⟩

/-- When `c = 0`, `centeredDiffMatrix` is symmetric (`(D')ᵀ = D'`) and eigenvalues are real. -/
theorem centeredDiffMatrix_isSymm_of_adv_zero (P ν : ℝ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (centeredDiffMatrix P 0 ν N m).IsSymm := by
  rw [Matrix.IsSymm, centeredDiffMatrix_def, diffMatrix_transpose]; congr 1; ext j
  simp only [Function.comp_apply, centeredDiffWeight_def, combinedStencilWeight_apply,
    zero_div, neg_zero, zero_mul, zero_add]
  have hrev := congrFun (centeredSecondDerivWeight_rev hm) j
  simp only [Function.comp_apply] at hrev; rw [hrev]

@[simp] theorem centeredDiffEigenvalue_im_of_adv_zero (P ν : ℝ) (N : ℕ) (η : ℤ) :
    (centeredDiffEigenvalue P 0 ν N η).im = 0 := by
  rw [centeredDiffEigenvalue_def, ← Complex.ofReal_pow]
  simp only [zero_div, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.neg_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

@[simp] theorem centeredDiffEigenvalue_re (P c ν : ℝ) (N : ℕ) (η : ℤ) :
    (centeredDiffEigenvalue P c ν N η).re =
      -(4 * ν / gridSpacing P N ^ 2) * Real.sin (Real.pi * (η : ℝ) / (N + 1 : ℝ)) ^ 2 := by
  rw [centeredDiffEigenvalue_def, ← Complex.ofReal_pow]
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
    Complex.ofReal_re, Complex.ofReal_im]; ring

theorem centeredDiffEigenvalue_re_nonpos {ν : ℝ} (hν : 0 ≤ ν) (P c : ℝ) (N : ℕ) (η : ℤ) :
    (centeredDiffEigenvalue P c ν N η).re ≤ 0 := by
  rw [centeredDiffEigenvalue_re]
  have h1 : 0 ≤ 4 * ν / gridSpacing P N ^ 2 := by positivity
  have h2 : 0 ≤ Real.sin (Real.pi * (η : ℝ) / (N + 1 : ℝ)) ^ 2 := sq_nonneg _
  nlinarith

private lemma sin_pi_mul_div_eq_zero_iff (N : ℕ) (η : ℤ) :
    Real.sin (Real.pi * (η : ℝ) / (N + 1 : ℝ)) = 0 ↔ (η : ZMod (N + 1)) = 0 := by
  rw [Real.sin_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  constructor
  · rintro ⟨k, hk⟩
    have hmul : Real.pi * (η : ℝ) = Real.pi * ((k : ℝ) * (N + 1 : ℝ)) := by
      rw [eq_div_iff hN_pos.ne'] at hk; linarith
    have hreal : (η : ℝ) = ((k * (N + 1 : ℤ) : ℤ) : ℝ) := by
      have h' := mul_left_cancel₀ Real.pi_ne_zero hmul; push_cast; exact h'
    exact ⟨k, by rw [Int.cast_injective hreal]; push_cast; ring⟩
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    have hk' : (η : ℝ) = ((N + 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rw [hk']; push_cast; field_simp [hN_pos.ne']

theorem centeredDiffEigenvalue_zero_mod (P c ν : ℝ) (N : ℕ) {η : ℤ}
    (hη : (η : ZMod (N + 1)) = 0) : centeredDiffEigenvalue P c ν N η = 0 := by
  have hsin1 := (sin_pi_mul_div_eq_zero_iff N η).mpr hη
  have hsin2 : Real.sin (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (η : ℝ) / (N + 1 : ℝ) = 2 * (Real.pi * (η : ℝ) / (N + 1 : ℝ)) by ring,
      Real.sin_two_mul, hsin1, mul_zero, zero_mul]
  rw [centeredDiffEigenvalue_def, hsin1, hsin2]; simp

/-- Strict open left half-plane characterization for `0 < P` and `0 < ν`:
`(centeredDiffEigenvalue P c ν N η).re < 0 ↔ (η : ZMod (N + 1)) ≠ 0`. -/
theorem centeredDiffEigenvalue_re_neg_iff {P ν : ℝ} (hP : 0 < P) (hν : 0 < ν) (c : ℝ)
    (N : ℕ) (η : ℤ) :
    (centeredDiffEigenvalue P c ν N η).re < 0 ↔ (η : ZMod (N + 1)) ≠ 0 := by
  rw [centeredDiffEigenvalue_re]
  have hsp := gridSpacing_ne_zero hP N
  have hcoeff : 0 < 4 * ν / gridSpacing P N ^ 2 := by positivity
  constructor
  · intro hlt h0; rw [(sin_pi_mul_div_eq_zero_iff N η).mpr h0] at hlt; simp at hlt
  · intro hne
    have hsin_ne : Real.sin (Real.pi * (η : ℝ) / (N + 1 : ℝ)) ≠ 0 :=
      fun h0 ↦ hne ((sin_pi_mul_div_eq_zero_iff N η).mp h0)
    have hsq := sq_pos_of_ne_zero hsin_ne; nlinarith

end CenteredDifference

/-! ### 2. Literal Source Sign Discrepancy Witness for Second-Derivative Stencil -/

section SourceTypoWitness

/-- Second-derivative stencil weight vector `[0^T, 1, 2, 1, 0^T]^T` carrying `+2` at the
center instead of `-2`, used as a discrepancy witness. -/
noncomputable def centeredSecondDerivWeightSourceTypo (m : ℕ) (j : Fin (2 * m + 1)) : ℝ :=
  if j.1 + 1 = m then 1 else if j.1 = m then 2 else if j.1 = m + 1 then 1 else 0
theorem centeredSecondDerivWeightSourceTypo_def (m : ℕ) (j : Fin (2 * m + 1)) :
    centeredSecondDerivWeightSourceTypo m j =
      if j.1 + 1 = m then 1 else if j.1 = m then 2 else if j.1 = m + 1 then 1 else 0 := rfl
/-- Combined stencil weights using the literal `+2` center entry from
`centeredSecondDerivWeightSourceTypo`. -/
noncomputable def centeredDiffWeightSourceTypo (P c ν : ℝ) (N m : ℕ) : Fin (2 * m + 1) → ℝ :=
  combinedStencilWeight c ν (gridSpacing P N)
    (centeredFirstDerivWeight m) (centeredSecondDerivWeightSourceTypo m)
/-- Periodic differentiation matrix constructed from `centeredDiffWeightSourceTypo`. -/
noncomputable def centeredDiffMatrixSourceTypo (P c ν : ℝ) (N m : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := diffMatrix N m (centeredDiffWeightSourceTypo P c ν N m)

theorem centeredSecondDerivWeightSourceTypo_one_ne :
    centeredSecondDerivWeightSourceTypo 1 ≠ lagrangeSecondDerivWeight 1 := by
  intro heq; have h1 := congrFun heq 1; rw [lagrangeSecondDerivWeight_one] at h1
  simp [centeredSecondDerivWeightSourceTypo_def] at h1; norm_num at h1

theorem centeredDiffMatrixSourceTypo_mulVec_ones {P ν : ℝ} (hP : 0 < P) (hν : 0 < ν)
    (c : ℝ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (k : Fin (N + 1)) :
    (centeredDiffMatrixSourceTypo P c ν N m *ᵥ (fun _ ↦ (1 : ℝ))) k =
      4 * ν / gridSpacing P N ^ 2 ∧
      0 < (centeredDiffMatrixSourceTypo P c ν N m *ᵥ (fun _ ↦ (1 : ℝ))) k := by
  rw [centeredDiffMatrixSourceTypo, diffMatrix_mulVec]
  have hsum : (∑ j : Fin (2 * m + 1), centeredDiffWeightSourceTypo P c ν N m j * 1) =
      4 * ν / gridSpacing P N ^ 2 := by
    rw [sum_fin_centered3 hm _ (fun j h1 h2 h3 ↦ by
      simp [centeredDiffWeightSourceTypo, combinedStencilWeight_apply,
        centeredFirstDerivWeight_def, centeredSecondDerivWeightSourceTypo_def, h1, h2, h3])]
    have hL1 : m - 1 + 1 = m := by omega
    have hM1 : ¬ m + 1 = m := by omega
    have hM2 : ¬ m = m + 1 := by omega
    have hR1 : ¬ m + 1 + 1 = m := by omega
    simp only [centeredDiffWeightSourceTypo, combinedStencilWeight_apply,
      centeredFirstDerivWeight_def, centeredSecondDerivWeightSourceTypo_def,
      hL1, hM1, hM2, hR1, ite_true, ite_false, mul_one]; ring
  have hsp := gridSpacing_pos hP N; exact ⟨hsum, by rw [hsum]; positivity⟩

theorem centeredDiffEigenvalueSourceTypo_zero_pos {P ν : ℝ} (hP : 0 < P) (hν : 0 < ν)
    (c : ℝ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    diffMatrixEigenvalue N m (centeredDiffWeightSourceTypo P c ν N m) 0 =
      ((4 * ν / gridSpacing P N ^ 2 : ℝ) : ℂ) ∧
      0 < (diffMatrixEigenvalue N m (centeredDiffWeightSourceTypo P c ν N m) 0).re := by
  have heig : diffMatrixEigenvalue N m (centeredDiffWeightSourceTypo P c ν N m) 0 =
      ((∑ j : Fin (2 * m + 1), centeredDiffWeightSourceTypo P c ν N m j : ℝ) : ℂ) := by
    simp [diffMatrixEigenvalue_def]
  have hsum : (∑ j : Fin (2 * m + 1), centeredDiffWeightSourceTypo P c ν N m j) =
      4 * ν / gridSpacing P N ^ 2 := by
    have hmul := (centeredDiffMatrixSourceTypo_mulVec_ones hP hν c N hm ⟨0, Nat.succ_pos N⟩).1
    rw [centeredDiffMatrixSourceTypo, diffMatrix_mulVec] at hmul
    simpa only [mul_one] using hmul
  have hsp := gridSpacing_pos hP N
  rw [heig, hsum]; exact ⟨rfl, by simp only [Complex.ofReal_re]; positivity⟩

end SourceTypoWitness

end Papers.arxiv_2503_19036
