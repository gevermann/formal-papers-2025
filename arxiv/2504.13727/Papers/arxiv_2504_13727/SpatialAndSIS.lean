module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wan, Robert Rosenbaum,
   "High-dimensional dynamics in low-dimensional networks", arXiv:2504.13727,
   https://arxiv.org/abs/2504.13727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spatial Circulant Networks and Epidemiological SIS Model (`arXiv:2504.13727`)

This module formalizes Sections 5–6 of Yue Wan and Robert Rosenbaum, *"High-dimensional
dynamics in low-dimensional networks"* (`arXiv:2504.13727`):

1. **Periodic spatial symmetric circulant networks & real DFT modes** (Section 5, L807–818):
   real cosine/sine modes `fourierCosMode`, `fourierSinMode`, eigenvalue formula
   `fourierEigenvalue`, symmetric circulant EP criterion `isEP_rowCirculant_of_neg_eq`,
   eigenmode action, `ℓ²` suppression bound `norm_smoothFourierResponse_le`, asymptotic decay
   `tendsto_norm_smoothFourierResponse`, non-suppression of disordered modes
   `norm_disorderedMode_response_ge`, and periodic Gaussian kernel `periodicGaussianKernel`.
2. **Epidemiological SIS quenched mean-field ODE** (Section 6, Eqs. `SISa`, `SISx`, L828–864):
   `sisVectorField`, `[0, 1]^N` positive invariance (`sis_box_invariant_of_bounded`,
   `sis_box_invariant_autonomous`, `sis_box_invariant_of_nonneg_force`), effective
   connectivity Jacobian `sisEffectiveMatrix`, effective input matrix `sisInputMatrix`,
   and the non-equivalence witness `exists_sisEffectiveMatrix_ne_smul`.

## Main declarations

* `fourierCosMode`, `fourierSinMode`, `fourierEigenvalue`,
  `isEP_rowCirculant_of_neg_eq`, `rowCirculant_mulVec_fourierCosMode`,
  `rowCirculant_mulVec_fourierSinMode`, `smoothFourierCombination`,
  `smoothFourierResponse`, `norm_smoothFourierResponse_le`,
  `tendsto_norm_smoothFourierResponse`, `norm_disorderedMode_response_ge`,
  `periodicDist`, `periodicGaussianKernel`,
  `isEP_rowCirculant_periodicGaussianKernel`,
  `tendsto_fourierEigenvalue_periodicGaussianKernel`.
* `sisVectorField`, `sisEffectiveMatrix`, `sisInputMatrix`,
  `sis_box_invariant_of_bounded`, `sis_box_invariant_autonomous`,
  `sis_box_invariant_of_nonneg_force`, `hasFDerivAt_sisVectorField_state`,
  `hasFDerivAt_sisVectorField_full`, `hasFDerivAt_sisVectorField_input`,
  `exists_sisEffectiveMatrix_ne_smul`.

## Source correspondence

* Section 5 (L807–818): `fourierCosMode`, `fourierSinMode`,
  `periodicGaussianKernel`, `norm_smoothFourierResponse_le`,
  `norm_disorderedMode_response_ge`.
* Section 6 (L828–864): `sisVectorField`, `sisEffectiveMatrix`, `sisInputMatrix`,
  `sis_box_invariant_of_bounded`, `hasFDerivAt_sisVectorField_state`,
  `hasFDerivAt_sisVectorField_input`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology

/-! ### 1. Periodic Spatial Symmetric Circulant Networks (`L807–818`) -/

namespace Papers.arxiv_2504_13727
section SpatialCirculant

/-- Real discrete cosine mode `cos (2π m i / N)` on `Fin N`. -/
noncomputable def fourierCosMode (N m : ℕ) : Fin N → ℝ :=
  fun i ↦ Real.cos (2 * Real.pi * (m : ℝ) * (i : ℝ) / (N : ℝ))
/-- Definitional expansion of `fourierCosMode`. -/
theorem fourierCosMode_def (N m : ℕ) : fourierCosMode N m =
    fun i : Fin N ↦ Real.cos (2 * Real.pi * (m : ℝ) * (i : ℝ) / (N : ℝ)) := rfl
/-- Coordinatewise evaluation of `fourierCosMode`. -/
@[simp, grind =] theorem fourierCosMode_apply (N m : ℕ) (i : Fin N) :
    fourierCosMode N m i = Real.cos (2 * Real.pi * (m : ℝ) * (i : ℝ) / (N : ℝ)) := rfl

/-- Real discrete sine mode `sin (2π m i / N)` on `Fin N`. -/
noncomputable def fourierSinMode (N m : ℕ) : Fin N → ℝ :=
  fun i ↦ Real.sin (2 * Real.pi * (m : ℝ) * (i : ℝ) / (N : ℝ))
/-- Definitional expansion of `fourierSinMode`. -/
theorem fourierSinMode_def (N m : ℕ) : fourierSinMode N m =
    fun i : Fin N ↦ Real.sin (2 * Real.pi * (m : ℝ) * (i : ℝ) / (N : ℝ)) := rfl
/-- Coordinatewise evaluation of `fourierSinMode`. -/
@[simp, grind =] theorem fourierSinMode_apply (N m : ℕ) (i : Fin N) :
    fourierSinMode N m i = Real.sin (2 * Real.pi * (m : ℝ) * (i : ℝ) / (N : ℝ)) := rfl

/-- Real eigenvalue `∑ k, a k * cos (2π m k / N)` of a symmetric circulant `rowCirculant a`. -/
noncomputable def fourierEigenvalue {N : ℕ} (a : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ k : Fin N, a k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ))
/-- Definitional expansion of `fourierEigenvalue`. -/
theorem fourierEigenvalue_def {N : ℕ} (a : Fin N → ℝ) (m : ℕ) : fourierEigenvalue a m =
    ∑ k : Fin N, a k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)) := rfl

/-- Symmetry criterion: if `∀ k, a (-k) = a k`, then `rowCirculant a` is symmetric and EP. -/
theorem transpose_rowCirculant_of_neg_eq {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, a (-k) = a k) :
    (Matrix.rowCirculant a)ᵀ = Matrix.rowCirculant a := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.rowCirculant_apply, Matrix.rowCirculant_apply,
    ← neg_sub i j, ha]

/-- Every real symmetric circulant matrix (`∀ k, a (-k) = a k`) is EP. -/
theorem isEP_rowCirculant_of_neg_eq {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, a (-k) = a k) : (Matrix.rowCirculant a).IsEP :=
  (show (Matrix.rowCirculant a).IsHermitian from transpose_rowCirculant_of_neg_eq ha).isEP

private lemma val_add_fin_eq_sub_or_add {N : ℕ} [NeZero N] (k i : Fin N) :
    (((k + i : Fin N) : ℕ) : ℝ) = (k : ℝ) + (i : ℝ) ∨
      (((k + i : Fin N) : ℕ) : ℝ) = (k : ℝ) + (i : ℝ) - (N : ℝ) := by
  have hval : ((k + i : Fin N) : ℕ) = (k.1 + i.1) % N := Fin.val_add k i
  have hlt : k.1 + i.1 < 2 * N := by omega
  by_cases h : k.1 + i.1 < N
  · left; rw [hval, Nat.mod_eq_of_lt h]; push_cast; ring
  · right
    have hge : N ≤ k.1 + i.1 := le_of_not_gt h
    have hm : (k.1 + i.1) % N = k.1 + i.1 - N := by
      have := Nat.mod_add_div (k.1 + i.1) N
      have hd : (k.1 + i.1) / N = 1 :=
        Nat.le_antisymm (Nat.div_lt_of_lt_mul (by omega) |> Nat.lt_succ_iff.mp)
          (Nat.div_pos hge (NeZero.pos N))
      rw [hd, mul_one] at this; omega
    rw [hval, hm, Nat.cast_sub hge]; push_cast; ring

private lemma val_neg_fin_eq_zero_or_sub {N : ℕ} [NeZero N] (k : Fin N) :
    (((-k : Fin N) : ℕ) : ℝ) = -(k : ℝ) ∨
      (((-k : Fin N) : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; left; simp
  · right
    have hk_pos : 0 < k.1 := Fin.pos_iff_ne_zero.mpr hk0
    have hval : ((-k : Fin N) : ℕ) = N - k.1 := by
      rw [Fin.val_neg']
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval, Nat.cast_sub k.isLt.le]

private lemma cos_fourierAngle_add {N : ℕ} [NeZero N] (m : ℕ) (k i : Fin N) :
    Real.cos (2 * Real.pi * (m : ℝ) * (((k + i : Fin N) : ℕ) : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (m : ℝ) * ((k : ℝ) + (i : ℝ)) / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases val_add_fin_eq_sub_or_add k i with h | h
  · rw [h]
  · rw [h]
    have hdiff : 2 * Real.pi * (m : ℝ) * ((k : ℝ) + (i : ℝ) - (N : ℝ)) / (N : ℝ) =
        2 * Real.pi * (m : ℝ) * ((k : ℝ) + (i : ℝ)) / (N : ℝ) - (m : ℕ) * (2 * Real.pi) := by
      field_simp [hN]
    rw [hdiff, Real.cos_sub_nat_mul_two_pi]

private lemma sin_fourierAngle_add {N : ℕ} [NeZero N] (m : ℕ) (k i : Fin N) :
    Real.sin (2 * Real.pi * (m : ℝ) * (((k + i : Fin N) : ℕ) : ℝ) / (N : ℝ)) =
      Real.sin (2 * Real.pi * (m : ℝ) * ((k : ℝ) + (i : ℝ)) / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases val_add_fin_eq_sub_or_add k i with h | h
  · rw [h]
  · rw [h]
    have hdiff : 2 * Real.pi * (m : ℝ) * ((k : ℝ) + (i : ℝ) - (N : ℝ)) / (N : ℝ) =
        2 * Real.pi * (m : ℝ) * ((k : ℝ) + (i : ℝ)) / (N : ℝ) - (m : ℕ) * (2 * Real.pi) := by
      field_simp [hN]
    rw [hdiff, Real.sin_sub_nat_mul_two_pi]

private lemma sin_fourierAngle_neg {N : ℕ} [NeZero N] (m : ℕ) (k : Fin N) :
    Real.sin (2 * Real.pi * (m : ℝ) * (((-k : Fin N) : ℕ) : ℝ) / (N : ℝ)) =
      -Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases val_neg_fin_eq_zero_or_sub k with h | h
  · rw [h]; simp [mul_neg, neg_div, Real.sin_neg]
  · rw [h]
    have hdiff : 2 * Real.pi * (m : ℝ) * ((N : ℝ) - (k : ℝ)) / (N : ℝ) =
        -(2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)) + (m : ℕ) * (2 * Real.pi) := by
      field_simp [hN]; ring
    rw [hdiff, Real.sin_add_nat_mul_two_pi, Real.sin_neg]

private lemma cos_fourierAngle_neg {N : ℕ} [NeZero N] (m : ℕ) (k : Fin N) :
    Real.cos (2 * Real.pi * (m : ℝ) * (((-k : Fin N) : ℕ) : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases val_neg_fin_eq_zero_or_sub k with h | h
  · rw [h]; simp [mul_neg, neg_div, Real.cos_neg]
  · rw [h]
    have hdiff : 2 * Real.pi * (m : ℝ) * ((N : ℝ) - (k : ℝ)) / (N : ℝ) =
        -(2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)) + (m : ℕ) * (2 * Real.pi) := by
      field_simp [hN]; ring
    rw [hdiff, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

private lemma sum_sin_eq_zero_of_neg_eq {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, a (-k) = a k) (m : ℕ) :
    ∑ k : Fin N, a k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)) = 0 := by
  let S := ∑ k : Fin N, a k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ))
  have hneg : S = -S := by
    dsimp only [S]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (Fin N))]
    have hterm : ∑ k : Fin N, a (-k) * Real.sin (2 * Real.pi * (m : ℝ) * (((-k : Fin N) : ℕ) : ℝ) /
          (N : ℝ)) = -∑ k : Fin N, a k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ha k, sin_fourierAngle_neg m k, mul_neg]
    exact hterm
  linarith

private lemma rowCirculant_mulVec_apply {N : ℕ} [NeZero N] (a x : Fin N → ℝ) (i : Fin N) :
    (Matrix.rowCirculant a *ᵥ x) i = ∑ k : Fin N, a k * x (k + i) := by
  rw [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (Equiv.addRight i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.rowCirculant_apply]

/-- Cosine eigenmode equation: `rowCirculant a *ᵥ fourierCosMode N m = fourierEigenvalue a m •
fourierCosMode N m` whenever `∀ k, a (-k) = a k`. -/
theorem rowCirculant_mulVec_fourierCosMode {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, a (-k) = a k) (m : ℕ) :
    Matrix.rowCirculant a *ᵥ fourierCosMode N m =
      fourierEigenvalue a m • fourierCosMode N m := by
  ext i
  rw [rowCirculant_mulVec_apply, Pi.smul_apply, smul_eq_mul, fourierCosMode_apply,
    fourierEigenvalue_def]
  let θ_i := 2 * Real.pi * (m : ℝ) * (i : ℝ) / (N : ℝ)
  have hcos : ∑ k : Fin N, a k * fourierCosMode N m (k + i) =
      (∑ k : Fin N, a k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ))) * Real.cos θ_i -
      (∑ k : Fin N, a k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ))) * Real.sin θ_i := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierCosMode_apply, cos_fourierAngle_add]
    have hsplit : 2 * Real.pi * (m : ℝ) * ((k : ℝ) + (i : ℝ)) / (N : ℝ) =
        2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ) + θ_i := by
      dsimp only [θ_i]; ring
    rw [hsplit, Real.cos_add]; ring
  rw [hcos, sum_sin_eq_zero_of_neg_eq ha m, zero_mul, sub_zero]

/-- Sine eigenmode equation: `rowCirculant a *ᵥ fourierSinMode N m = fourierEigenvalue a m •
fourierSinMode N m` whenever `∀ k, a (-k) = a k`. -/
theorem rowCirculant_mulVec_fourierSinMode {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, a (-k) = a k) (m : ℕ) :
    Matrix.rowCirculant a *ᵥ fourierSinMode N m =
      fourierEigenvalue a m • fourierSinMode N m := by
  ext i
  rw [rowCirculant_mulVec_apply, Pi.smul_apply, smul_eq_mul, fourierSinMode_apply,
    fourierEigenvalue_def]
  let θ_i := 2 * Real.pi * (m : ℝ) * (i : ℝ) / (N : ℝ)
  have hsin : ∑ k : Fin N, a k * fourierSinMode N m (k + i) =
      (∑ k : Fin N, a k * Real.sin (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ))) * Real.cos θ_i +
      (∑ k : Fin N, a k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ))) * Real.sin θ_i := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierSinMode_apply, sin_fourierAngle_add]
    have hsplit : 2 * Real.pi * (m : ℝ) * ((k : ℝ) + (i : ℝ)) / (N : ℝ) =
        2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ) + θ_i := by
      dsimp only [θ_i]; ring
    rw [hsplit, Real.sin_add]; ring
  rw [hsin, sum_sin_eq_zero_of_neg_eq ha m, zero_mul, zero_add]

private lemma dft_exp_sum_eq_ite {N : ℕ} [NeZero N] (k : ℤ) :
    ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
  have hsum : ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) =
      ∑ j ∈ Finset.range N, ω ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hsum]
  by_cases hdiv : (N : ℤ) ∣ k
  · simp only [hdiv, ↓reduceIte]
    rcases hdiv with ⟨q, rfl⟩
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have harg : 2 * Real.pi * Complex.I * ((N : ℤ) * q : ℤ) / (N : ℂ) =
          q * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hN]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω1]
  · simp only [hdiv, ↓reduceIte]
    have hωne : ω ≠ 1 := fun h1 ↦ by
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq : (k : ℂ) = (q : ℂ) * (N : ℂ) := by
        have h1' : (2 * Real.pi * Complex.I) * ((k : ℂ) / (N : ℂ)) =
            (2 * Real.pi * Complex.I) * (q : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((k : ℂ) / (N : ℂ))
              = 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by ring
            _ = q * (2 * Real.pi * Complex.I) := hq
            _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
        exact (div_eq_iff hN).mp (mul_left_cancel₀ h2pi h1')
      have heqZ : k = (N : ℤ) * q := by
        exact_mod_cast (show (k : ℂ) = ((N : ℤ) * q : ℤ) by push_cast; rw [heq]; ring)
      exact hdiv ⟨q, heqZ⟩
    rw [geom_sum_eq hωne]
    have hωN : ω ^ N = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hωN]

private lemma sum_cos_eq_ite {N : ℕ} [NeZero N] (k : ℤ) :
    ∑ j : Fin N, Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ k then (N : ℝ) else 0 := by
  have hre := congrArg Complex.re (dft_exp_sum_eq_ite (N := N) k)
  rw [Complex.re_sum] at hre
  have hlhs : ∑ j : Fin N, (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) /
        (N : ℂ))).re =
      ∑ j : Fin N, Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : 2 * ↑Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) =
        ↑(2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at hre
  refine hre.trans ?_
  split_ifs <;> simp

private lemma sum_sin_eq_zero {N : ℕ} [NeZero N] (k : ℤ) :
    ∑ j : Fin N, Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) = 0 := by
  have him := congrArg Complex.im (dft_exp_sum_eq_ite (N := N) k)
  rw [Complex.im_sum] at him
  have hlhs : ∑ j : Fin N, (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) /
        (N : ℂ))).im =
      ∑ j : Fin N, Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : 2 * ↑Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) =
        ↑(2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at him
  refine him.trans ?_
  split_ifs <;> simp

private lemma fourierAngle_add (N m₁ m₂ : ℕ) (j : Fin N) :
    2 * Real.pi * (((m₁ : ℤ) + m₂ : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) =
      2 * Real.pi * (m₁ : ℝ) * (j : ℝ) / (N : ℝ) +
        2 * Real.pi * (m₂ : ℝ) * (j : ℝ) / (N : ℝ) := by push_cast; ring

private lemma fourierAngle_sub (N m₁ m₂ : ℕ) (j : Fin N) :
    2 * Real.pi * (((m₁ : ℤ) - m₂ : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) =
      2 * Real.pi * (m₁ : ℝ) * (j : ℝ) / (N : ℝ) -
        2 * Real.pi * (m₂ : ℝ) * (j : ℝ) / (N : ℝ) := by push_cast; ring

private lemma not_dvd_sub_of_lt {N m₁ m₂ : ℕ} (h12 : m₁ ≠ m₂) (hm : m₁ + m₂ < N) :
    ¬ ((N : ℤ) ∣ (m₁ : ℤ) - m₂) := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; omega
  rcases le_or_gt q (-1) with hqn | hqp
  · have : (N : ℤ) * q ≤ (N : ℤ) * (-1) := mul_le_mul_of_nonneg_left hqn (by omega); omega
  · have : (N : ℤ) * 1 ≤ (N : ℤ) * q := mul_le_mul_of_nonneg_left (by omega) (by omega); omega

private lemma dotProduct_cos_cos_eq_zero {N : ℕ} [NeZero N] {m₁ m₂ : ℕ}
    (h12 : m₁ ≠ m₂) (hm : m₁ + m₂ < N) :
    fourierCosMode N m₁ ⬝ᵥ fourierCosMode N m₂ = 0 := by
  have hsum : fourierCosMode N m₁ ⬝ᵥ fourierCosMode N m₂ =
      (1 / 2 : ℝ) * (∑ j : Fin N, Real.cos (2 * Real.pi * ((m₁ : ℤ) + m₂ : ℤ) * (j : ℝ) / (N : ℝ)) +
        ∑ j : Fin N, Real.cos (2 * Real.pi * ((m₁ : ℤ) - m₂ : ℤ) * (j : ℝ) / (N : ℝ))) := by
    rw [dotProduct, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [fourierCosMode_apply, fourierAngle_add, fourierAngle_sub, Real.cos_add, Real.cos_sub]
    ring
  rw [hsum, sum_cos_eq_ite ((m₁ : ℤ) + m₂), sum_cos_eq_ite ((m₁ : ℤ) - m₂)]
  have hnot1 : ¬ ((N : ℤ) ∣ (m₁ : ℤ) + m₂) := fun hd ↦ by
    have := Int.le_of_dvd (by omega) hd; omega
  simp [hnot1, not_dvd_sub_of_lt h12 hm]

private lemma dotProduct_sin_sin_eq_zero {N : ℕ} [NeZero N] {m₁ m₂ : ℕ}
    (h12 : m₁ ≠ m₂) (hm : m₁ + m₂ < N) :
    fourierSinMode N m₁ ⬝ᵥ fourierSinMode N m₂ = 0 := by
  have hsum : fourierSinMode N m₁ ⬝ᵥ fourierSinMode N m₂ =
      (1 / 2 : ℝ) * (∑ j : Fin N, Real.cos (2 * Real.pi * ((m₁ : ℤ) - m₂ : ℤ) * (j : ℝ) / (N : ℝ)) -
        ∑ j : Fin N, Real.cos (2 * Real.pi * ((m₁ : ℤ) + m₂ : ℤ) * (j : ℝ) / (N : ℝ))) := by
    rw [dotProduct, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [fourierSinMode_apply, fourierAngle_add, fourierAngle_sub, Real.cos_add, Real.cos_sub]
    ring
  rw [hsum, sum_cos_eq_ite ((m₁ : ℤ) - m₂), sum_cos_eq_ite ((m₁ : ℤ) + m₂)]
  have hnot1 : ¬ ((N : ℤ) ∣ (m₁ : ℤ) + m₂) := fun hd ↦ by
    have := Int.le_of_dvd (by omega) hd; omega
  simp [hnot1, not_dvd_sub_of_lt h12 hm]

private lemma dotProduct_cos_sin_eq_zero {N : ℕ} [NeZero N] {m₁ m₂ : ℕ} :
    fourierCosMode N m₁ ⬝ᵥ fourierSinMode N m₂ = 0 := by
  have hsum : fourierCosMode N m₁ ⬝ᵥ fourierSinMode N m₂ =
      (1 / 2 : ℝ) * (∑ j : Fin N, Real.sin (2 * Real.pi * ((m₁ : ℤ) + m₂ : ℤ) * (j : ℝ) / (N : ℝ)) -
        ∑ j : Fin N, Real.sin (2 * Real.pi * ((m₁ : ℤ) - m₂ : ℤ) * (j : ℝ) / (N : ℝ))) := by
    rw [dotProduct, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [fourierCosMode_apply, fourierSinMode_apply, fourierAngle_add, fourierAngle_sub,
      Real.sin_add, Real.sin_sub]
    ring
  rw [hsum, sum_sin_eq_zero, sum_sin_eq_zero]; ring

/-- Smooth low-frequency Fourier combination `∑ m ≤ M, (α m • cos m + β m • sin m)`. -/
noncomputable def smoothFourierCombination {N : ℕ} (M : ℕ) (α β : ℕ → ℝ) : Fin N → ℝ :=
  ∑ m ∈ Finset.range (M + 1), (α m • fourierCosMode N m + β m • fourierSinMode N m)
/-- Definitional expansion of `smoothFourierCombination`. -/
theorem smoothFourierCombination_def {N : ℕ} (M : ℕ) (α β : ℕ → ℝ) :
    smoothFourierCombination (N := N) M α β =
      ∑ m ∈ Finset.range (M + 1), (α m • fourierCosMode N m + β m • fourierSinMode N m) := rfl

/-- Exact steady-state response `∑ m ≤ M, (1 - λₘ)⁻¹ • (α m • cos m + β m • sin m)` solving
`(1 - rowCirculant a) *ᵥ z = x`. -/
noncomputable def smoothFourierResponse {N : ℕ} (a : Fin N → ℝ) (M : ℕ) (α β : ℕ → ℝ) :
    Fin N → ℝ :=
  ∑ m ∈ Finset.range (M + 1),
    ((1 - fourierEigenvalue a m)⁻¹ • (α m • fourierCosMode N m + β m • fourierSinMode N m))
/-- Definitional expansion of `smoothFourierResponse`. -/
theorem smoothFourierResponse_def {N : ℕ} (a : Fin N → ℝ) (M : ℕ) (α β : ℕ → ℝ) :
    smoothFourierResponse a M α β = ∑ m ∈ Finset.range (M + 1),
      ((1 - fourierEigenvalue a m)⁻¹ • (α m • fourierCosMode N m + β m • fourierSinMode N m)) :=
  rfl

/-- Exact linear-response solution `(1 - rowCirculant a) *ᵥ smoothFourierResponse a M α β =
smoothFourierCombination M α β` whenever `fourierEigenvalue a m ≠ 1` for `m ≤ M`. -/
theorem one_sub_rowCirculant_mulVec_smoothFourierResponse {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, a (-k) = a k) (M : ℕ) (hne : ∀ m ≤ M, fourierEigenvalue a m ≠ 1) (α β : ℕ → ℝ) :
    (1 - Matrix.rowCirculant a) *ᵥ smoothFourierResponse a M α β =
      smoothFourierCombination M α β := by
  rw [smoothFourierResponse_def, smoothFourierCombination_def, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h1m : 1 - fourierEigenvalue a m ≠ 0 := sub_ne_zero.mpr (hne m hm_le).symm
  have hmode :
      (1 - Matrix.rowCirculant a) *ᵥ (α m • fourierCosMode N m + β m • fourierSinMode N m) =
      (1 - fourierEigenvalue a m) • (α m • fourierCosMode N m + β m • fourierSinMode N m) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
      rowCirculant_mulVec_fourierCosMode ha m, rowCirculant_mulVec_fourierSinMode ha m]
    ext i; simp; ring
  rw [Matrix.mulVec_smul, hmode, smul_smul, inv_mul_cancel₀ h1m, one_smul]

private lemma norm_sq_sum_fourier_modes {N M : ℕ} [NeZero N] (hMN : 2 * M < N) (c s : ℕ → ℝ) :
    ‖WithLp.toLp 2 (∑ m ∈ Finset.range (M + 1),
        (c m • fourierCosMode N m + s m • fourierSinMode N m))‖ ^ 2 =
      ∑ m ∈ Finset.range (M + 1),
        ‖WithLp.toLp 2 (c m • fourierCosMode N m + s m • fourierSinMode N m)‖ ^ 2 := by
  let g : ℕ → EuclideanSpace ℝ (Fin N) :=
    fun m ↦ WithLp.toLp 2 (c m • fourierCosMode N m + s m • fourierSinMode N m)
  have htoLp : WithLp.toLp 2 (∑ m ∈ Finset.range (M + 1),
      (c m • fourierCosMode N m + s m • fourierSinMode N m)) = ∑ m ∈ Finset.range (M + 1), g m := by
    ext i; simp [g, Finset.sum_apply]
  have hortho : Set.Pairwise (↑(Finset.range (M + 1)) : Set ℕ) fun m₁ m₂ ↦
      @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (g m₁) (g m₂) = 0 := by
    intro m₁ hm₁ m₂ hm₂ h12
    have hm1 : m₁ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
    have hm2 : m₂ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (g m₁) (g m₂) =
        c m₁ * c m₂ * (fourierCosMode N m₁ ⬝ᵥ fourierCosMode N m₂) +
        c m₁ * s m₂ * (fourierCosMode N m₁ ⬝ᵥ fourierSinMode N m₂) +
        s m₁ * c m₂ * (fourierSinMode N m₁ ⬝ᵥ fourierCosMode N m₂) +
        s m₁ * s m₂ * (fourierSinMode N m₁ ⬝ᵥ fourierSinMode N m₂) := by
      simp only [g, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
      simp_rw [add_mul, mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : ∑ x : Fin N, c m₂ * fourierCosMode N m₂ x * (c m₁ * fourierCosMode N m₁ x) =
          ∑ i : Fin N, c m₁ * c m₂ * (fourierCosMode N m₁ i * fourierCosMode N m₂ i) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ x : Fin N, s m₂ * fourierSinMode N m₂ x * (c m₁ * fourierCosMode N m₁ x) =
          ∑ i : Fin N, c m₁ * s m₂ * (fourierCosMode N m₁ i * fourierSinMode N m₂ i) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      have h3 : ∑ x : Fin N, c m₂ * fourierCosMode N m₂ x * (s m₁ * fourierSinMode N m₁ x) =
          ∑ i : Fin N, s m₁ * c m₂ * (fourierSinMode N m₁ i * fourierCosMode N m₂ i) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      have h4 : ∑ x : Fin N, s m₂ * fourierSinMode N m₂ x * (s m₁ * fourierSinMode N m₁ x) =
          ∑ i : Fin N, s m₁ * s m₂ * (fourierSinMode N m₁ i * fourierSinMode N m₂ i) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, h3, h4]
      ring
    rw [hinner, dotProduct_cos_cos_eq_zero h12 (by omega),
      dotProduct_sin_sin_eq_zero h12 (by omega), dotProduct_cos_sin_eq_zero,
      dotProduct_comm (fourierSinMode N m₁), dotProduct_cos_sin_eq_zero]
    ring
  have hsq : ∀ (S : Finset ℕ), Set.Pairwise (S : Set ℕ)
      (fun m₁ m₂ ↦ @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (g m₁) (g m₂) = 0) →
      ‖∑ m ∈ S, g m‖ ^ 2 = ∑ m ∈ S, ‖g m‖ ^ 2 := by
    intro S
    classical
    refine Finset.induction_on S (by simp) fun a S ha ih hpw ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have haS : @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (g a) (∑ m ∈ S, g m) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun b hb ↦ hpw (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    rw [norm_add_sq_real, haS, mul_zero, add_zero, ih (hpw.mono (Finset.subset_insert a S))]
  rw [htoLp]; exact hsq _ hortho

/-- **Suppression of smooth spatial inputs**: if `2 * M < N` and every mode `m ≤ M`
has `|fourierEigenvalue a m| ≥ Λ > 1`, then the `ℓ²` response satisfies `‖z‖ ≤ (Λ - 1)⁻¹ ‖x‖`. -/
theorem norm_smoothFourierResponse_le {N : ℕ} [NeZero N] (a : Fin N → ℝ) {M : ℕ}
    (hMN : 2 * M < N) {Λ : ℝ} (hΛ1 : 1 < Λ) (hΛ : ∀ m ≤ M, Λ ≤ |fourierEigenvalue a m|)
    (α β : ℕ → ℝ) :
    ‖WithLp.toLp 2 (smoothFourierResponse a M α β)‖ ≤
      (Λ - 1)⁻¹ * ‖WithLp.toLp 2 (smoothFourierCombination (N := N) M α β)‖ := by
  have hΛpos : 0 < Λ - 1 := sub_pos.mpr hΛ1
  let c : ℕ → ℝ := fun m ↦ (1 - fourierEigenvalue a m)⁻¹ * α m
  let s : ℕ → ℝ := fun m ↦ (1 - fourierEigenvalue a m)⁻¹ * β m
  have hresp : smoothFourierResponse a M α β =
      ∑ m ∈ Finset.range (M + 1), (c m • fourierCosMode N m + s m • fourierSinMode N m) := by
    rw [smoothFourierResponse_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [c, s, smul_add, smul_smul]
  rw [hresp]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_sum_fourier_modes hMN c s, mul_pow, smoothFourierCombination_def,
    norm_sq_sum_fourier_modes hMN α β, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have heq : WithLp.toLp 2 (c m • fourierCosMode N m + s m • fourierSinMode N m) =
      (1 - fourierEigenvalue a m)⁻¹ •
        WithLp.toLp 2 (α m • fourierCosMode N m + β m • fourierSinMode N m) := by
    ext i; simp [c, s]; ring
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow]
  have hge : Λ - 1 ≤ |1 - fourierEigenvalue a m| := by
    have htri : |fourierEigenvalue a m| - 1 ≤ |1 - fourierEigenvalue a m| := by
      have h := abs_sub_abs_le_abs_sub (fourierEigenvalue a m) 1
      rw [abs_one, abs_sub_comm] at h; exact h
    linarith [hΛ m hm_le]
  have hinv : |1 - fourierEigenvalue a m|⁻¹ ≤ (Λ - 1)⁻¹ := inv_anti₀ hΛpos hge
  have hsq_inv : |1 - fourierEigenvalue a m|⁻¹ ^ 2 ≤ (Λ - 1)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinv 2
  exact mul_le_mul_of_nonneg_right hsq_inv (sq_nonneg _)

/-- **Asymptotic suppression of smooth inputs**: if `∀ m ≤ M, |λₘ(aₙ)| → ∞`, then the `ℓ²` norm of
the smooth Fourier response tends to `0`. -/
theorem tendsto_norm_smoothFourierResponse {N M : ℕ} [NeZero N] (hMN : 2 * M < N)
    (aSeq : ℕ → Fin N → ℝ)
    (hdiv : ∀ m ≤ M, Tendsto (fun n ↦ |fourierEigenvalue (aSeq n) m|) atTop atTop)
    (α β : ℕ → ℝ) :
    Tendsto (fun n ↦ ‖WithLp.toLp 2 (smoothFourierResponse (aSeq n) M α β)‖) atTop (𝓝 0) := by
  let Xnorm := ‖WithLp.toLp 2 (smoothFourierCombination (N := N) M α β)‖
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Λ : ℝ := 1 + (Xnorm + 1) / ε + 1
  have hΛ1 : 1 < Λ := by
    dsimp only [Λ]
    have hpos : 0 < (Xnorm + 1) / ε :=
      div_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one) hε
    linarith
  have hΛbound : (Λ - 1)⁻¹ * Xnorm < ε := by
    have hden : 0 < (Xnorm + 1) / ε + 1 := by positivity
    have h1 : (Λ - 1)⁻¹ * Xnorm = Xnorm / ((Xnorm + 1) / ε + 1) := by
      dsimp only [Λ]; ring
    rw [h1, div_lt_iff₀ hden]
    have hlt : Xnorm < Xnorm + 1 := lt_add_one Xnorm
    have heq : (Xnorm + 1) = ε * ((Xnorm + 1) / ε) := by field_simp [hε.ne']
    nlinarith [mul_pos hε (by norm_num : (0 : ℝ) < 1)]
  have hforAll : ∀ m : ℕ, m ≤ M → ∃ N₀ : ℕ, ∀ n ≥ N₀, Λ ≤ |fourierEigenvalue (aSeq n) m| :=
    fun m hm ↦ eventually_atTop.mp (tendsto_atTop.mp (hdiv m hm) Λ)
  choose fN hfN using hforAll
  let N₀ := Finset.sup (Finset.range (M + 1)) fun m ↦ if h : m ≤ M then fN m h else 0
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hN₀ : ∀ m ≤ M, Λ ≤ |fourierEigenvalue (aSeq n) m| := fun m hm ↦ by
    have hmem : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    have hle : fN m hm ≤ N₀ := by
      have := Finset.le_sup (f := fun m ↦ if h : m ≤ M then fN m h else 0) hmem
      simpa [hm] using this
    exact hfN m hm n (hle.trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact (norm_smoothFourierResponse_le (aSeq n) hMN hΛ1 hN₀ α β).trans_lt hΛbound

/-- **Non-suppression of disordered / weakly coupled modes**: if `|fourierEigenvalue a m| ≤ δ`,
`fourierEigenvalue a m ≠ 1`, and `(1 - rowCirculant a) *ᵥ z = x` for `x = α • cos m + β • sin m`,
then `(1 + δ)⁻¹ * ‖x‖ ≤ ‖z‖`. -/
theorem norm_disorderedMode_response_ge {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, a (-k) = a k) {m : ℕ} {δ : ℝ}
    (hlam : |fourierEigenvalue a m| ≤ δ) (hne : fourierEigenvalue a m ≠ 1) (α β : ℝ) :
    let x := α • fourierCosMode N m + β • fourierSinMode N m
    let z := (1 - fourierEigenvalue a m)⁻¹ • x
    (1 - Matrix.rowCirculant a) *ᵥ z = x ∧
      (1 + δ)⁻¹ * ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 z‖ := by
  intro x z
  have h1 : 1 - fourierEigenvalue a m ≠ 0 := sub_ne_zero.mpr hne.symm
  have hmode : (1 - Matrix.rowCirculant a) *ᵥ x = (1 - fourierEigenvalue a m) • x := by
    simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
      rowCirculant_mulVec_fourierCosMode ha m, rowCirculant_mulVec_fourierSinMode ha m]
    ext i; simp; ring
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_smul, hmode, smul_smul, inv_mul_cancel₀ h1, one_smul]
  · have hle : |1 - fourierEigenvalue a m| ≤ 1 + δ := by
      calc |1 - fourierEigenvalue a m| ≤ |1| + |fourierEigenvalue a m| := abs_sub _ _
        _ ≤ 1 + δ := by simp [hlam]
    have hinv : (1 + δ)⁻¹ ≤ |1 - fourierEigenvalue a m|⁻¹ := inv_anti₀ (abs_pos.mpr h1) hle
    have hz_eq : WithLp.toLp 2 z = (1 - fourierEigenvalue a m)⁻¹ • WithLp.toLp 2 x := rfl
    rw [hz_eq, norm_smul, Real.norm_eq_abs, abs_inv]
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

/-- Periodic circular distance `min (k / N) (1 - k / N)` on `[0, 1)`. -/
noncomputable def periodicDist (N : ℕ) (k : Fin N) : ℝ := min ((k : ℝ) / N) (1 - (k : ℝ) / N)
/-- Definitional expansion of `periodicDist`. -/
theorem periodicDist_def (N : ℕ) (k : Fin N) :
    periodicDist N k = min ((k : ℝ) / N) (1 - (k : ℝ) / N) := rfl

/-- Symmetry of periodic circular distance under negation `-k : Fin N`. -/
theorem periodicDist_neg {N : ℕ} [NeZero N] (k : Fin N) :
    periodicDist N (-k) = periodicDist N k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [periodicDist_def, periodicDist_def]
  rcases val_neg_fin_eq_zero_or_sub k with h | h
  · have hk0 : (k : ℝ) = 0 := by
      have : (((-k : Fin N) : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
      have : (k : ℝ) ≥ 0 := Nat.cast_nonneg _
      linarith
    simp [h, hk0]
  · rw [h]
    have h1 : ((N : ℝ) - (k : ℝ)) / (N : ℝ) = 1 - (k : ℝ) / (N : ℝ) := by field_simp [hN]
    have h2 : 1 - (1 - (k : ℝ) / (N : ℝ)) = (k : ℝ) / (N : ℝ) := by ring
    rw [h1, h2, min_comm]

/-- Periodic Gaussian spatial kernel `c * exp (-(periodicDist N k)^2 / (2 σ^2))`. -/
noncomputable def periodicGaussianKernel (N : ℕ) (c σ : ℝ) : Fin N → ℝ :=
  fun k ↦ c * Real.exp (-(periodicDist N k) ^ 2 / (2 * σ ^ 2))
/-- Definitional expansion of `periodicGaussianKernel`. -/
theorem periodicGaussianKernel_def (N : ℕ) (c σ : ℝ) : periodicGaussianKernel N c σ =
    fun k : Fin N ↦ c * Real.exp (-(periodicDist N k) ^ 2 / (2 * σ ^ 2)) := rfl
/-- Entrywise evaluation of `periodicGaussianKernel`. -/
@[simp, grind =] theorem periodicGaussianKernel_apply (N : ℕ) (c σ : ℝ) (k : Fin N) :
    periodicGaussianKernel N c σ k = c * Real.exp (-(periodicDist N k) ^ 2 / (2 * σ ^ 2)) := rfl

/-- The periodic Gaussian kernel is symmetric under `k ↦ -k`. -/
theorem periodicGaussianKernel_neg (N : ℕ) [NeZero N] (c σ : ℝ) (k : Fin N) :
    periodicGaussianKernel N c σ (-k) = periodicGaussianKernel N c σ k := by
  simp [periodicDist_neg]

/-- Every periodic Gaussian circulant matrix `rowCirculant (periodicGaussianKernel N c σ)` is EP. -/
theorem isEP_rowCirculant_periodicGaussianKernel (N : ℕ) [NeZero N] (c σ : ℝ) :
    (Matrix.rowCirculant (periodicGaussianKernel N c σ)).IsEP :=
  isEP_rowCirculant_of_neg_eq (periodicGaussianKernel_neg N c σ)

private lemma fourierEigenvalue_periodicGaussianKernel_pos_of_small_width {N : ℕ} [NeZero N]
    {σ : ℝ} (_hσ : 0 < σ) (hwidth : ∀ k : Fin N, k ≠ 0 →
      (N : ℝ) * Real.exp (-(periodicDist N k) ^ 2 / (2 * σ ^ 2)) < 1 / 2) (m : ℕ) :
    0 < fourierEigenvalue (periodicGaussianKernel N 1 σ) m := by
  rw [fourierEigenvalue_def]
  have hsplit : ∑ k : Fin N, periodicGaussianKernel N 1 σ k *
        Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)) =
      1 + ∑ k ∈ Finset.univ.erase 0, periodicGaussianKernel N 1 σ k *
        Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    simp [periodicGaussianKernel_apply, periodicDist_def]
  have htail : -(1 / 2 : ℝ) ≤ ∑ k ∈ Finset.univ.erase 0, periodicGaussianKernel N 1 σ k *
      Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)) := by
    have hbound : ∑ k ∈ Finset.univ.erase 0,
        |periodicGaussianKernel N 1 σ k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ))| ≤
        1 / 2 := by
      have hterm : ∀ k ∈ Finset.univ.erase 0,
          |periodicGaussianKernel N 1 σ k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ))| ≤
          1 / (2 * (N : ℝ)) := by
        intro k hk
        have hkne : k ≠ 0 := (Finset.mem_erase.mp hk).1
        rw [abs_mul, periodicGaussianKernel_apply, one_mul,
          abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(periodicDist N k) ^ 2 / (2 * σ ^ 2)) *
              |Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ))|
            ≤ Real.exp (-(periodicDist N k) ^ 2 / (2 * σ ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
          _ = Real.exp (-(periodicDist N k) ^ 2 / (2 * σ ^ 2)) := mul_one _
          _ ≤ 1 / (2 * (N : ℝ)) := by
              have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
              rw [le_div_iff₀ (by positivity)]
              nlinarith [hwidth k hkne]
      have hcard : (Finset.univ.erase (0 : Fin N)).card ≤ N := by
        simp
      calc ∑ k ∈ Finset.univ.erase 0,
              |periodicGaussianKernel N 1 σ k *
                Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ))|
          ≤ ∑ _k ∈ Finset.univ.erase 0, (1 / (2 * (N : ℝ))) := Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase (0 : Fin N)).card : ℝ) * (1 / (2 * (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (1 / (2 * (N : ℝ))) := by gcongr
        _ = 1 / 2 := by
            have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
            field_simp [hNpos.ne']
    have habs := Finset.abs_sum_le_sum_abs (fun k : Fin N ↦
      periodicGaussianKernel N 1 σ k * Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / (N : ℝ)))
      (Finset.univ.erase 0)
    linarith [(abs_le.mp (habs.trans hbound)).1]
  linarith

/-- For a narrow periodic Gaussian kernel (`|cSeq n| → ∞`), all mode eigenvalues diverge to `+∞`. -/
theorem tendsto_fourierEigenvalue_periodicGaussianKernel {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 0 < σ)
    (hwidth : ∀ k : Fin N, k ≠ 0 →
      (N : ℝ) * Real.exp (-(periodicDist N k) ^ 2 / (2 * σ ^ 2)) < 1 / 2)
    (cSeq : ℕ → ℝ) (hc : Tendsto (fun n ↦ |cSeq n|) atTop atTop) (m : ℕ) :
    Tendsto (fun n ↦ |fourierEigenvalue (periodicGaussianKernel N (cSeq n) σ) m|) atTop atTop := by
  have hpos : 0 < fourierEigenvalue (periodicGaussianKernel N 1 σ) m :=
    fourierEigenvalue_periodicGaussianKernel_pos_of_small_width hσ hwidth m
  have heig : ∀ n, |fourierEigenvalue (periodicGaussianKernel N (cSeq n) σ) m| =
      |cSeq n| * fourierEigenvalue (periodicGaussianKernel N 1 σ) m := fun n ↦ by
    have hmul : fourierEigenvalue (periodicGaussianKernel N (cSeq n) σ) m =
        cSeq n * fourierEigenvalue (periodicGaussianKernel N 1 σ) m := by
      simp only [fourierEigenvalue_def, periodicGaussianKernel_apply, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, abs_mul, abs_of_pos hpos]
  simp [heig, hc.atTop_mul_const hpos]

end SpatialCirculant

/-! ### 5. Epidemiological SIS Quenched Mean-Field Model (`Eqs. SISa`, `SISx`, L828–864) -/

section SISModel

/-- Vector field `-zᵢ + γ (1 - zᵢ) ((Q *ᵥ z)ᵢ + xᵢ zᵢ)` of the quenched mean-field SIS model. -/
def sisVectorField {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ) (z x : Fin N → ℝ) :
    Fin N → ℝ := fun i ↦ -z i + γ * (1 - z i) * ((Q *ᵥ z) i + x i * z i)
/-- Definitional expansion of `sisVectorField`. -/
theorem sisVectorField_def {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ) (z x : Fin N → ℝ) :
    sisVectorField γ Q z x = fun i ↦ -z i + γ * (1 - z i) * ((Q *ᵥ z) i + x i * z i) := rfl
/-- Coordinatewise evaluation of `sisVectorField`. -/
@[simp, grind =] theorem sisVectorField_apply {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (z x : Fin N → ℝ) (i : Fin N) :
    sisVectorField γ Q z x i = -z i + γ * (1 - z i) * ((Q *ᵥ z) i + x i * z i) := rfl
/-- Setting `x = 0` in `sisVectorField` recovers the autonomous SIS vector field. -/
theorem sisVectorField_zero {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    sisVectorField γ Q z 0 = fun i ↦ -z i + γ * (1 - z i) * (Q *ᵥ z) i := by
  ext i; simp
/-- The disease-free state `z = 0` is an equilibrium of `sisVectorField` for every input. -/
@[simp, grind =] theorem sisVectorField_zero_state {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) : sisVectorField γ Q 0 x = 0 := by ext i; simp

/-- Effective connectivity matrix `W_eff = -γ diag(Q z₀) + γ diag(1 - z₀) Q` at `z₀`. -/
def sisEffectiveMatrix {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ) (z₀ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  -(γ • Matrix.diagonal (Q *ᵥ z₀)) + γ • Matrix.diagonal (fun i ↦ 1 - z₀ i) * Q
/-- Definitional expansion of `sisEffectiveMatrix`. -/
theorem sisEffectiveMatrix_def {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ) (z₀ : Fin N → ℝ) :
    sisEffectiveMatrix γ Q z₀ =
      -(γ • Matrix.diagonal (Q *ᵥ z₀)) + γ • Matrix.diagonal (fun i ↦ 1 - z₀ i) * Q := rfl
/-- Entrywise evaluation of `sisEffectiveMatrix`. -/
@[simp, grind =] theorem sisEffectiveMatrix_apply {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (z₀ : Fin N → ℝ) (i j : Fin N) :
    sisEffectiveMatrix γ Q z₀ i j =
      (if i = j then -(γ * (Q *ᵥ z₀) i) else 0) + γ * (1 - z₀ i) * Q i j := by
  simp only [sisEffectiveMatrix_def, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
  have h1 : -(γ * if i = j then (Q *ᵥ z₀) i else 0) = if i = j then -(γ * (Q *ᵥ z₀) i) else 0 := by
    split_ifs <;> ring
  have h2 : ∑ x : Fin N, γ * ((if i = x then 1 - z₀ i else 0) * Q x j) =
      γ * ((1 - z₀ i) * Q i j) := by
    rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [h1, h2]
/-- At the disease-free state `z₀ = 0`, `sisEffectiveMatrix γ Q 0` equals `γ • Q`. -/
@[simp] theorem sisEffectiveMatrix_zero {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ) :
    sisEffectiveMatrix γ Q 0 = γ • Q := by ext i j; simp

/-- Effective input matrix `B_eff = γ diag((1 - z₀) ∘ z₀)` at `z₀`. -/
def sisInputMatrix {N : ℕ} (γ : ℝ) (z₀ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  γ • Matrix.diagonal (fun i ↦ (1 - z₀ i) * z₀ i)
/-- Definitional expansion of `sisInputMatrix`. -/
theorem sisInputMatrix_def {N : ℕ} (γ : ℝ) (z₀ : Fin N → ℝ) :
    sisInputMatrix γ z₀ = γ • Matrix.diagonal (fun i ↦ (1 - z₀ i) * z₀ i) := rfl
/-- Entrywise evaluation of `sisInputMatrix`. -/
@[simp, grind =] theorem sisInputMatrix_apply {N : ℕ} (γ : ℝ) (z₀ : Fin N → ℝ) (i j : Fin N) :
    sisInputMatrix γ z₀ i j = if i = j then γ * ((1 - z₀ i) * z₀ i) else 0 := by
  simp [sisInputMatrix_def, Matrix.diagonal_apply]
/-- At `z₀ = 0`, the effective input matrix `sisInputMatrix γ 0` vanishes. -/
@[simp] theorem sisInputMatrix_zero {N : ℕ} (γ : ℝ) :
    sisInputMatrix γ (0 : Fin N → ℝ) = 0 := by ext i j; simp

private lemma exists_first_exit_deriv_nonpos {N : ℕ} {T : ℝ} {w : Fin N → ℝ → ℝ}
    (hw_cont : ∀ i, ContinuousOn (w i) (Set.Icc 0 T))
    (hw0 : ∀ i, 0 < w i 0) (hneg : ∃ t₀ ∈ Set.Icc 0 T, ∃ i₀, w i₀ t₀ < 0) :
    ∃ tstar ∈ Set.Ioo 0 T, ∃ i : Fin N,
      w i tstar = 0 ∧ (∀ j : Fin N, 0 ≤ w j tstar) ∧
        ∀ w' : ℝ, HasDerivAt (w i) w' tstar → w' ≤ 0 := by
  rcases hneg with ⟨t₀, ht₀, i₀, hi₀⟩
  let S : Set ℝ := ⋃ i : Fin N, (Set.Icc 0 T ∩ (w i) ⁻¹' Set.Iic 0)
  have hS_closed : IsClosed S := isClosed_iUnion_of_finite fun i ↦
    (hw_cont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht₀S : t₀ ∈ S := Set.mem_iUnion.mpr ⟨i₀, ⟨ht₀, hi₀.le⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ by
    rcases Set.mem_iUnion.mp hs with ⟨_, hs_mem⟩; exact hs_mem.1.1⟩
  let tstar := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem ⟨t₀, ht₀S⟩ hS_bdd
  rcases Set.mem_iUnion.mp htstar_mem with ⟨i, htstar_Icc, hwi_le⟩
  have htstar_pos : 0 < tstar := by
    refine lt_of_le_of_ne htstar_Icc.1 (fun h0 ↦ ?_)
    have h1 := hw0 i; rw [h0] at h1
    have hle0 : w i tstar ≤ 0 := Set.mem_Iic.mp (Set.mem_preimage.mp hwi_le)
    linarith
  have hpos_before : ∀ s ∈ Set.Ico 0 tstar, ∀ j : Fin N, 0 < w j s := fun s hs j ↦ by
    by_contra hnot
    have hsS : s ∈ S := Set.mem_iUnion.mpr
      ⟨j, ⟨⟨hs.1, hs.2.le.trans htstar_Icc.2⟩, not_lt.mp hnot⟩⟩
    exact (not_le_of_gt hs.2) (csInf_le hS_bdd hsS)
  have hw_ge : ∀ j : Fin N, 0 ≤ w j tstar := fun j ↦ by
    have hcont : ContinuousWithinAt (w j) (Set.Ico 0 tstar) tstar :=
      (hw_cont j tstar htstar_Icc).mono (fun s hs ↦ ⟨hs.1, hs.2.le.trans htstar_Icc.2⟩)
    have hne : (𝓝[Set.Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos_before s hs j).le)
  have htstar_lt_t0 : tstar < t₀ := by
    refine lt_of_le_of_ne (csInf_le hS_bdd ht₀S) (fun heq ↦ ?_)
    have h1 := hw_ge i₀; rw [heq] at h1; linarith
  have htstar_Ioo : tstar ∈ Set.Ioo 0 T := ⟨htstar_pos, htstar_lt_t0.trans_le ht₀.2⟩
  have hwi_eq : w i tstar = 0 := le_antisymm hwi_le (hw_ge i)
  refine ⟨tstar, htstar_Ioo, i, hwi_eq, hw_ge, fun w' hwd ↦ ?_⟩
  by_contra hw'_pos
  have hw'_gt : 0 < w' := not_le.mp hw'_pos
  have hslope : Tendsto (slope (w i) tstar) (𝓝[<] tstar) (𝓝 w') :=
    hwd.tendsto_slope.mono_left (nhdsWithin_mono tstar fun _ hs ↦ ne_of_lt hs)
  obtain ⟨s, hs_pos, hs_Ico⟩ :=
    ((hslope.eventually (lt_mem_nhds hw'_gt)).and (Ico_mem_nhdsLT htstar_pos)).exists
  have hslope_eq : slope (w i) tstar s = (s - tstar)⁻¹ * w i s := by
    simp [slope, vsub_eq_sub, hwi_eq, smul_eq_mul]
  rw [hslope_eq] at hs_pos
  have hinv_neg : (s - tstar)⁻¹ < 0 := inv_neg''.mpr (sub_neg.mpr hs_Ico.2)
  nlinarith [hpos_before s hs_Ico i]

private lemma sis_coord_deriv {N : ℕ} {τ γ : ℝ} {Q : Matrix (Fin N) (Fin N) ℝ}
    {z x : ℝ → (Fin N → ℝ)} {tstar : ℝ}
    (hz : HasDerivAt z (τ⁻¹ • sisVectorField γ Q (z tstar) (x tstar)) tstar) (i : Fin N) :
    HasDerivAt (fun t ↦ z t i) (τ⁻¹ * sisVectorField γ Q (z tstar) (x tstar) i) tstar :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
    (x := z tstar)).comp_hasDerivAt tstar hz

/-- **Nonnegativity invariance of the forced SIS ODE under bounded forcing**: if `τ > 0`, `γ > 0`,
`∀ i j, 0 ≤ Q i j`, `z 0 ≥ 0`, and `x` is bounded on `[0, T]`, then any solution `z` stays
nonnegative on `[0, T]`. -/
theorem sis_nonneg_invariant_of_bounded {N : ℕ} {T τ γ : ℝ} (_hT : 0 ≤ T) (hτ : 0 < τ)
    (hγ : 0 < γ) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    {z x : ℝ → (Fin N → ℝ)} (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_ode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt z (τ⁻¹ • sisVectorField γ Q (z t) (x t)) t)
    (hz0 : ∀ i, 0 ≤ z 0 i) (hx : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i, |x t i| ≤ C) :
    ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ z t i := by
  rcases hx with ⟨C₀, hC₀⟩
  let C : ℝ := max C₀ 0
  have hC : ∀ t ∈ Set.Icc 0 T, ∀ i, |x t i| ≤ C := fun t ht i ↦
    (hC₀ t ht i).trans (le_max_left _ _)
  let R_Q : ℝ := ∑ i : Fin N, ∑ j : Fin N, Q i j
  have hRQ : 0 ≤ R_Q := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hQ i j
  have hrow_le : ∀ i : Fin N, ∑ j : Fin N, Q i j ≤ R_Q := fun i ↦
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ hQ i' j) (Finset.mem_univ i)
  let K : ℝ := (2 * γ * (R_Q + C)) / τ
  have hK : 0 ≤ K := by have hC0 : 0 ≤ C := le_max_right _ _; positivity
  have hshift_nonneg : ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-(K * T)) →
      ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ z t i + ε * Real.exp (K * t) := by
    intro ε hε hε_le
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨t₀, ht₀, i₀, hi₀⟩
    let w : Fin N → ℝ → ℝ := fun i t ↦ z t i + ε * Real.exp (K * t)
    have hw_cont : ∀ i, ContinuousOn (w i) (Set.Icc 0 T) := fun i ↦
      ((continuous_apply i).comp_continuousOn hz_cont).add
        (continuousOn_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    have hw0 : ∀ i, 0 < w i 0 := fun i ↦ by
      simp only [w, mul_zero, Real.exp_zero, mul_one]; linarith [hz0 i]
    obtain ⟨tstar, htstar, i, hwi_eq, hw_ge, hderiv_le⟩ :=
      exists_first_exit_deriv_nonpos hw_cont hw0 ⟨t₀, ht₀, i₀, hi₀⟩
    let δ : ℝ := ε * Real.exp (K * tstar)
    have hδ_pos : 0 < δ := mul_pos hε (Real.exp_pos _)
    have hδ_le_one : δ ≤ 1 := by
      have hKT : K * tstar ≤ K * T := mul_le_mul_of_nonneg_left htstar.2.le hK
      calc δ = ε * Real.exp (K * tstar) := rfl
        _ ≤ Real.exp (-(K * T)) * Real.exp (K * T) :=
            mul_le_mul hε_le (Real.exp_le_exp.mpr hKT) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hzt_eq : z tstar i = -δ := by linarith [show w i tstar = 0 from hwi_eq]
    have hzt_ge : ∀ j, -δ ≤ z tstar j := fun j ↦ by linarith [hw_ge j]
    have hQz_ge : -(R_Q * δ) ≤ (Q *ᵥ z tstar) i := by
      calc -(R_Q * δ) ≤ -((∑ j : Fin N, Q i j) * δ) := by gcongr; exact hrow_le i
        _ = ∑ j : Fin N, Q i j * (-δ) := by rw [← Finset.sum_mul]; ring
        _ ≤ ∑ j : Fin N, Q i j * z tstar j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hzt_ge j) (hQ i j)
    have hxz_ge : -(C * δ) ≤ x tstar i * z tstar i := by
      rw [hzt_eq]
      have habs := hC tstar (Set.Ioo_subset_Icc_self htstar) i
      nlinarith [(abs_le.mp habs).1, (abs_le.mp habs).2, hδ_pos]
    have h1z_le : 1 - z tstar i ≤ 2 := by linarith [hzt_eq, hδ_le_one]
    have h1z_pos : 0 < 1 - z tstar i := by linarith [hzt_eq, hδ_pos]
    have hprod_ge : -(τ * K * δ) ≤
        γ * (1 - z tstar i) * ((Q *ᵥ z tstar) i + x tstar i * z tstar i) := by
      have hforce : -((R_Q + C) * δ) ≤ (Q *ᵥ z tstar) i + x tstar i * z tstar i := by
        linarith [hQz_ge, hxz_ge]
      have hτK : τ * K = 2 * γ * (R_Q + C) := by dsimp only [K]; field_simp [hτ.ne']
      calc -(τ * K * δ) = γ * 2 * (-((R_Q + C) * δ)) := by rw [hτK]; ring
        _ ≤ γ * (1 - z tstar i) * (-((R_Q + C) * δ)) := by
            have hneg' : -((R_Q + C) * δ) ≤ 0 := by
              have hC0 : 0 ≤ C := le_max_right _ _
              nlinarith [hRQ, hC0, hδ_pos]
            exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left h1z_le hγ.le) hneg'
        _ ≤ γ * (1 - z tstar i) * ((Q *ᵥ z tstar) i + x tstar i * z tstar i) :=
            mul_le_mul_of_nonneg_left hforce (mul_pos hγ h1z_pos).le
    have hz_coord := sis_coord_deriv (hz_ode tstar htstar) i
    have hexp_deriv : HasDerivAt (fun t ↦ ε * Real.exp (K * t)) (K * δ) tstar := by
      have hmul : HasDerivAt (fun t : ℝ ↦ K * t) K tstar := by
        simpa using (hasDerivAt_id tstar).const_mul K
      convert (hmul.exp.const_mul ε) using 1
      dsimp only [δ]; ring
    have hw'_le : τ⁻¹ * sisVectorField γ Q (z tstar) (x tstar) i + K * δ ≤ 0 :=
      hderiv_le _ (hz_coord.add hexp_deriv)
    have hdrift_pos : 0 < τ⁻¹ * sisVectorField γ Q (z tstar) (x tstar) i + K * δ := by
      rw [sisVectorField_apply]
      have hnum_pos : 0 < -z tstar i +
          γ * (1 - z tstar i) * ((Q *ᵥ z tstar) i + x tstar i * z tstar i) + τ * K * δ := by
        linarith [hzt_eq, hprod_ge, hδ_pos]
      calc τ⁻¹ * (-z tstar i + γ * (1 - z tstar i) * ((Q *ᵥ z tstar) i + x tstar i * z tstar i)) +
            K * δ
          = τ⁻¹ * (-z tstar i + γ * (1 - z tstar i) * ((Q *ᵥ z tstar) i + x tstar i * z tstar i) +
              τ * K * δ) := by field_simp [hτ.ne']
        _ > 0 := mul_pos (inv_pos.mpr hτ) hnum_pos
    linarith
  intro t ht i
  by_contra hneg
  have hneg' : z t i < 0 := not_le.mp hneg
  let ε : ℝ := min (Real.exp (-(K * T))) ((-z t i) / (2 * Real.exp (K * t)))
  have hε_pos : 0 < ε := lt_min (Real.exp_pos _) (div_pos (neg_pos.mpr hneg') (by positivity))
  have hε_le2 : ε * Real.exp (K * t) ≤ (-z t i) / 2 := by
    calc ε * Real.exp (K * t)
        ≤ ((-z t i) / (2 * Real.exp (K * t))) * Real.exp (K * t) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = (-z t i) / 2 := by field_simp [(Real.exp_pos _).ne']
  linarith [hshift_nonneg ε hε_pos (min_le_left _ _) t ht i, hε_le2]

/-- **Upper-bound invariance `z ≤ 1` of the forced SIS ODE under bounded forcing**:
if `τ > 0`, `γ > 0`,
`z 0 ≤ 1`, and `x` is bounded on `[0, T]`, then any solution `z` stays `≤ 1` on `[0, T]`. -/
theorem sis_le_one_invariant_of_bounded {N : ℕ} {T τ γ : ℝ} (_hT : 0 ≤ T) (hτ : 0 < τ)
    (hγ : 0 < γ) (Q : Matrix (Fin N) (Fin N) ℝ)
    {z x : ℝ → (Fin N → ℝ)} (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_ode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt z (τ⁻¹ • sisVectorField γ Q (z t) (x t)) t)
    (hz0 : ∀ i, z 0 i ≤ 1) (hx : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i, |x t i| ≤ C) :
    ∀ t ∈ Set.Icc 0 T, ∀ i, z t i ≤ 1 := by
  rcases hx with ⟨C₀, hC₀⟩
  let C : ℝ := max C₀ 0
  have hC : ∀ t ∈ Set.Icc 0 T, ∀ i, |x t i| ≤ C := fun t ht i ↦
    (hC₀ t ht i).trans (le_max_left _ _)
  have hcompact : IsCompact (z '' Set.Icc 0 T) := isCompact_Icc.image_of_continuousOn hz_cont
  obtain ⟨Bz₀, hBz₀⟩ := hcompact.isBounded.exists_norm_le
  let Bz : ℝ := max Bz₀ 0
  have hBz : ∀ t ∈ Set.Icc 0 T, ∀ i, |z t i| ≤ Bz := fun t ht i ↦ by
    have hnorm : ‖z t‖ ≤ Bz₀ := hBz₀ (z t) ⟨t, ht, rfl⟩
    exact ((norm_le_pi_norm (z t) i).trans hnorm).trans (le_max_left _ _)
  let R_Q : ℝ := ∑ i : Fin N, ∑ j : Fin N, |Q i j|
  have hrow_le : ∀ i : Fin N, ∑ j : Fin N, |Q i j| ≤ R_Q := fun i ↦
    Finset.single_le_sum (f := fun i' : Fin N ↦ ∑ j : Fin N, |Q i' j|)
      (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  let M : ℝ := R_Q * Bz + C * Bz
  have hM : 0 ≤ M := by
    have hRQ : 0 ≤ R_Q := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hBz0 : 0 ≤ Bz := le_max_right _ _; have hC0 : 0 ≤ C := le_max_right _ _; positivity
  have hforce_le : ∀ t ∈ Set.Icc 0 T, ∀ i, |(Q *ᵥ z t) i + x t i * z t i| ≤ M := fun t ht i ↦ by
    have hQz : |(Q *ᵥ z t) i| ≤ R_Q * Bz := by
      calc |(Q *ᵥ z t) i| = |∑ j : Fin N, Q i j * z t j| := rfl
        _ ≤ ∑ j : Fin N, |Q i j * z t j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin N, |Q i j| * |z t j| := by simp only [abs_mul]
        _ ≤ ∑ j : Fin N, |Q i j| * Bz :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hBz t ht j) (abs_nonneg _)
        _ = (∑ j : Fin N, |Q i j|) * Bz := (Finset.sum_mul _ _ _).symm
        _ ≤ R_Q * Bz := mul_le_mul_of_nonneg_right (hrow_le i) (le_max_right _ _)
    have hxz : |x t i * z t i| ≤ C * Bz := by
      rw [abs_mul]; exact mul_le_mul (hC t ht i) (hBz t ht i) (abs_nonneg _) (le_max_right _ _)
    exact (abs_add_le _ _).trans (add_le_add hQz hxz)
  have hshift_le : ∀ ε : ℝ, 0 < ε → γ * ε * M < 1 / 2 →
      ∀ t ∈ Set.Icc 0 T, ∀ i, z t i ≤ 1 + ε := by
    intro ε hε hε_small
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨t₀, ht₀, i₀, hi₀⟩
    let w : Fin N → ℝ → ℝ := fun i t ↦ (1 + ε) - z t i
    have hw_cont : ∀ i, ContinuousOn (w i) (Set.Icc 0 T) := fun i ↦
      continuousOn_const.sub ((continuous_apply i).comp_continuousOn hz_cont)
    have hw0 : ∀ i, 0 < w i 0 := fun i ↦ by dsimp only [w]; linarith [hz0 i]
    obtain ⟨tstar, htstar, i, hwi_eq, _, hderiv_le⟩ :=
      exists_first_exit_deriv_nonpos hw_cont hw0 ⟨t₀, ht₀, i₀, by dsimp only [w]; linarith⟩
    have hzt_eq : z tstar i = 1 + ε := by dsimp only [w] at hwi_eq; linarith
    have hz_coord := sis_coord_deriv (hz_ode tstar htstar) i
    have hw_deriv : HasDerivAt (w i)
        (-(τ⁻¹ * sisVectorField γ Q (z tstar) (x tstar) i)) tstar :=
      ((hasDerivAt_const tstar (1 + ε)).sub hz_coord).congr_deriv (by ring)
    have hw'_le := hderiv_le _ hw_deriv
    have hbound : γ * (1 - z tstar i) * ((Q *ᵥ z tstar) i + x tstar i * z tstar i) ≤ γ * ε * M := by
      have h1z : 1 - z tstar i = -ε := by rw [hzt_eq]; ring
      rw [h1z]
      have hfm := (abs_le.mp (hforce_le tstar (Set.Ioo_subset_Icc_self htstar) i)).1
      nlinarith [mul_pos hγ hε]
    have hpos : 0 < -(τ⁻¹ * sisVectorField γ Q (z tstar) (x tstar) i) := by
      rw [sisVectorField_apply, ← mul_neg]
      have hnum : 0 < -(-z tstar i +
          γ * (1 - z tstar i) * ((Q *ᵥ z tstar) i + x tstar i * z tstar i)) := by
        linarith [hzt_eq, hbound, hε_small, hε]
      exact mul_pos (inv_pos.mpr hτ) hnum
    linarith
  intro t ht i
  by_contra hgt
  have hgt' : 1 < z t i := not_le.mp hgt
  let ε : ℝ := min ((z t i - 1) / 2) (1 / (4 * (γ * (M + 1))))
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hε_small : γ * ε * M < 1 / 2 := by
    have hle2 : γ * ε * M ≤ γ * (1 / (4 * (γ * (M + 1)))) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hγ.le) hM
    have heq : γ * (1 / (4 * (γ * (M + 1)))) * M = M / (4 * (M + 1)) := by field_simp [hγ.ne']
    rw [heq] at hle2
    have hlt : M / (4 * (M + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hle2.trans_lt hlt
  linarith [hshift_le ε hε_pos hε_small t ht i, show ε ≤ (z t i - 1) / 2 from min_le_left _ _]

/-- **Positive invariance of `[0, 1]^N` for the forced SIS ODE under bounded forcing**. -/
theorem sis_box_invariant_of_bounded {N : ℕ} {T τ γ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ)
    (hγ : 0 < γ) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    {z x : ℝ → (Fin N → ℝ)} (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_ode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt z (τ⁻¹ • sisVectorField γ Q (z t) (x t)) t)
    (hz0 : ∀ i, 0 ≤ z 0 i ∧ z 0 i ≤ 1) (hx : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i, |x t i| ≤ C) :
    ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ z t i ∧ z t i ≤ 1 := fun t ht i ↦
  ⟨sis_nonneg_invariant_of_bounded hT hτ hγ hQ hz_cont hz_ode (fun j ↦ (hz0 j).1) hx t ht i,
   sis_le_one_invariant_of_bounded hT hτ hγ Q hz_cont hz_ode (fun j ↦ (hz0 j).2) hx t ht i⟩

/-- **Positive invariance of `[0, 1]^N` for the autonomous SIS ODE (`x = 0`)**. -/
theorem sis_box_invariant_autonomous {N : ℕ} {T τ γ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ)
    (hγ : 0 < γ) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    {z : ℝ → (Fin N → ℝ)} (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_ode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt z (τ⁻¹ • sisVectorField γ Q (z t) 0) t)
    (hz0 : ∀ i, 0 ≤ z 0 i ∧ z 0 i ≤ 1) :
    ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ z t i ∧ z t i ≤ 1 :=
  sis_box_invariant_of_bounded hT hτ hγ hQ hz_cont hz_ode hz0 ⟨0, fun _ _ _ ↦ by simp⟩

/-- **Positive invariance of `[0, 1]^N` under nonnegative force `(Q *ᵥ z) i + x i * z i ≥ 0`**. -/
theorem sis_box_invariant_of_nonneg_force {N : ℕ} {T τ γ : ℝ} (_hT : 0 ≤ T) (hτ : 0 < τ)
    (hγ : 0 < γ) (Q : Matrix (Fin N) (Fin N) ℝ)
    {z x : ℝ → (Fin N → ℝ)} (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_ode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt z (τ⁻¹ • sisVectorField γ Q (z t) (x t)) t)
    (hz0 : ∀ i, 0 ≤ z 0 i ∧ z 0 i ≤ 1)
    (hforce : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ (Q *ᵥ z t) i + x t i * z t i) :
    ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ z t i ∧ z t i ≤ 1 := by
  have hlow : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ z t i + ε := by
    intro ε hε
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨t₀, ht₀, i₀, hi₀⟩
    let w : Fin N → ℝ → ℝ := fun i t ↦ z t i + ε
    have hw_cont : ∀ i, ContinuousOn (w i) (Set.Icc 0 T) := fun i ↦
      ((continuous_apply i).comp_continuousOn hz_cont).add continuousOn_const
    have hw0 : ∀ i, 0 < w i 0 := fun i ↦ by dsimp only [w]; linarith [(hz0 i).1]
    obtain ⟨tstar, htstar, i, hwi_eq, _, hderiv_le⟩ :=
      exists_first_exit_deriv_nonpos hw_cont hw0 ⟨t₀, ht₀, i₀, hi₀⟩
    have hzt_eq : z tstar i = -ε := by dsimp only [w] at hwi_eq; linarith
    have hz_coord := sis_coord_deriv (hz_ode tstar htstar) i
    have hw'_le := hderiv_le _ (hz_coord.add_const ε)
    have hforce_t := hforce tstar (Set.Ioo_subset_Icc_self htstar) i
    have h1z : 0 < 1 - z tstar i := by linarith [hzt_eq, hε]
    have hdrift_pos : 0 < τ⁻¹ * sisVectorField γ Q (z tstar) (x tstar) i := by
      rw [sisVectorField_apply]
      have hprod : 0 ≤ γ * (1 - z tstar i) * ((Q *ᵥ z tstar) i + x tstar i * z tstar i) :=
        mul_nonneg (mul_pos hγ h1z).le hforce_t
      exact mul_pos (inv_pos.mpr hτ) (by linarith [hzt_eq, hε, hprod])
    linarith
  have hup : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc 0 T, ∀ i, z t i ≤ 1 + ε := by
    intro ε hε
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨t₀, ht₀, i₀, hi₀⟩
    let w : Fin N → ℝ → ℝ := fun i t ↦ (1 + ε) - z t i
    have hw_cont : ∀ i, ContinuousOn (w i) (Set.Icc 0 T) := fun i ↦
      continuousOn_const.sub ((continuous_apply i).comp_continuousOn hz_cont)
    have hw0 : ∀ i, 0 < w i 0 := fun i ↦ by dsimp only [w]; linarith [(hz0 i).2]
    obtain ⟨tstar, htstar, i, hwi_eq, _, hderiv_le⟩ :=
      exists_first_exit_deriv_nonpos hw_cont hw0 ⟨t₀, ht₀, i₀, by dsimp only [w]; linarith⟩
    have hzt_eq : z tstar i = 1 + ε := by dsimp only [w] at hwi_eq; linarith
    have hz_coord := sis_coord_deriv (hz_ode tstar htstar) i
    have hw_deriv : HasDerivAt (w i)
        (-(τ⁻¹ * sisVectorField γ Q (z tstar) (x tstar) i)) tstar :=
      ((hasDerivAt_const tstar (1 + ε)).sub hz_coord).congr_deriv (by ring)
    have hw'_le := hderiv_le _ hw_deriv
    have hforce_t := hforce tstar (Set.Ioo_subset_Icc_self htstar) i
    have h1z : 1 - z tstar i < 0 := by linarith [hzt_eq, hε]
    have hdrift_pos : 0 < -(τ⁻¹ * sisVectorField γ Q (z tstar) (x tstar) i) := by
      rw [sisVectorField_apply, ← mul_neg]
      have hprod : γ * (1 - z tstar i) * ((Q *ᵥ z tstar) i + x tstar i * z tstar i) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ.le h1z.le) hforce_t
      exact mul_pos (inv_pos.mpr hτ) (by linarith [hzt_eq, hε, hprod])
    linarith
  intro t ht i
  refine ⟨?_, ?_⟩
  · by_contra hlt; linarith [hlow ((-z t i) / 2) (by linarith [not_le.mp hlt]) t ht i]
  · by_contra hgt; linarith [hup ((z t i - 1) / 2) (by linarith [not_le.mp hgt]) t ht i]

/-- **Effective connectivity Jacobian**: the Fréchet derivative of
`z ↦ sisVectorField γ Q z 0 + z` at `z₀` equals `sisEffectiveMatrix γ Q z₀`. -/
theorem hasFDerivAt_sisVectorField_state {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (z₀ : Fin N → ℝ) :
    HasFDerivAt (fun z ↦ sisVectorField γ Q z 0 + z)
      (LinearMap.toContinuousLinearMap (sisEffectiveMatrix γ Q z₀).mulVecLin) z₀ := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hf : HasFDerivAt (fun z : Fin N → ℝ ↦ γ * (1 - z i))
      ((-γ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) z₀ := by
    have h1 : HasFDerivAt (fun z : Fin N → ℝ ↦ 1 - z i)
        (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)) z₀ := by
      convert (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z₀).sub
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt (x := z₀))
        using 1
      · ext; rfl
      · ext; simp
    convert h1.const_mul γ using 1
    ext v; simp
  have hg : HasFDerivAt (fun z : Fin N → ℝ ↦ (Q *ᵥ z) i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
        (LinearMap.toContinuousLinearMap Q.mulVecLin)) z₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
      (x := Q *ᵥ z₀)).comp z₀ (LinearMap.toContinuousLinearMap Q.mulVecLin).hasFDerivAt
  have hprod := hf.mul hg
  have heval : ∀ z : Fin N → ℝ, sisVectorField γ Q z 0 i + z i =
      (γ * (1 - z i)) * ((Q *ᵥ z) i) := fun z ↦ by simp
  have hclm : (γ * (1 - z₀ i)) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
          (LinearMap.toContinuousLinearMap Q.mulVecLin)) +
      ((Q *ᵥ z₀) i) • ((-γ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
        (LinearMap.toContinuousLinearMap (sisEffectiveMatrix γ Q z₀).mulVecLin) := by
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sisEffectiveMatrix_apply, add_mul,
      Finset.sum_add_distrib]
    have hdiag : ∑ x : Fin N, (if i = x then -(γ * ∑ x_1, Q i x_1 * z₀ x_1) else 0) * v x =
        -(γ * ∑ x_1, Q i x_1 * z₀ x_1) * v i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hQsum : ∑ j : Fin N, γ * (1 - z₀ i) * Q i j * v j =
        γ * (1 - z₀ i) * ∑ j : Fin N, Q i j * v j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiag, hQsum]; ring
  rw [hclm] at hprod
  convert hprod using 1
  ext z; simp

/-- Full Jacobian of `z ↦ sisVectorField γ Q z 0` at `z₀` is `-1 + sisEffectiveMatrix γ Q z₀`. -/
theorem hasFDerivAt_sisVectorField_full {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (z₀ : Fin N → ℝ) :
    HasFDerivAt (fun z ↦ sisVectorField γ Q z 0)
      (LinearMap.toContinuousLinearMap (-1 + sisEffectiveMatrix γ Q z₀).mulVecLin) z₀ := by
  have h := (hasFDerivAt_sisVectorField_state γ Q z₀).sub (hasFDerivAt_id (𝕜 := ℝ) z₀)
  have hclm : LinearMap.toContinuousLinearMap (sisEffectiveMatrix γ Q z₀).mulVecLin -
      ContinuousLinearMap.id ℝ (Fin N → ℝ) =
      LinearMap.toContinuousLinearMap (-1 + sisEffectiveMatrix γ Q z₀).mulVecLin := by
    ext v i; simp [sub_eq_add_neg, add_comm]
  rw [hclm] at h
  convert h using 1
  ext z i; simp [sub_eq_add_neg]; ring

/-- **Effective input matrix**: the Fréchet derivative of `x ↦ sisVectorField γ Q z₀ x`
at any `x₀` (in particular `x₀ = 0`) equals `sisInputMatrix γ z₀`. -/
theorem hasFDerivAt_sisVectorField_input {N : ℕ} (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (z₀ x₀ : Fin N → ℝ) :
    HasFDerivAt (fun x ↦ sisVectorField γ Q z₀ x)
      (LinearMap.toContinuousLinearMap (sisInputMatrix γ z₀).mulVecLin) x₀ := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hlin := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
    (x := x₀)).const_mul (γ * (1 - z₀ i) * z₀ i)
  have ha : HasFDerivAt (fun x : Fin N → ℝ ↦
        (-z₀ i + γ * (1 - z₀ i) * (Q *ᵥ z₀) i) + γ * (1 - z₀ i) * z₀ i * x i)
      ((γ * (1 - z₀ i) * z₀ i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) x₀ := by
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) (-z₀ i + γ * (1 - z₀ i) * (Q *ᵥ z₀) i) x₀).add hlin
    convert h0 using 1
    · ext x; simp [add_assoc]
    · simp
  have heval : ∀ x : Fin N → ℝ, sisVectorField γ Q z₀ x i =
      (-z₀ i + γ * (1 - z₀ i) * (Q *ᵥ z₀) i) + γ * (1 - z₀ i) * z₀ i * x i := fun x ↦ by
    simp [sisVectorField_apply]; ring
  have hclm : (γ * (1 - z₀ i) * z₀ i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
        (LinearMap.toContinuousLinearMap (sisInputMatrix γ z₀).mulVecLin) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, sisInputMatrix_apply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [mul_assoc]
  rw [hclm] at ha
  convert ha using 1
  ext x; exact heval x

/-- At a non-uniform endemic state `z₀ ≠ 0`, `sisEffectiveMatrix γ Q z₀` genuinely differs
from the naive connectivity `γ • Q`. -/
theorem exists_sisEffectiveMatrix_ne_smul :
    ∃ (N : ℕ) (γ : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ) (z₀ : Fin N → ℝ),
      0 < γ ∧ (∀ i j, 0 ≤ Q i j) ∧ (∀ i, 0 ≤ z₀ i ∧ z₀ i ≤ 1) ∧
        sisEffectiveMatrix γ Q z₀ ≠ γ • Q := by
  refine ⟨2, 1, 1, fun i ↦ if i = 0 then (1 : ℝ) / 2 else 0, one_pos, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [sisEffectiveMatrix_apply, Matrix.mulVec, dotProduct] at h00
    norm_num at h00

end SISModel
end Papers.arxiv_2504_13727
