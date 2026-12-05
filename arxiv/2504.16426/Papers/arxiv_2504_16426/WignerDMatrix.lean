module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Hazazi Ahmad Sumadi, Nurisya Mohd
   Shah, Umair Abdul Halim, Hishamuddin Zainuddin, "Qubit Geometry through Holomorphic
   Quantization", arXiv:2504.16426 (v1), https://arxiv.org/abs/2504.16426v1, DOI:
   https://doi.org/10.2478/qic-2025-0022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2504_16426.RiemannSphere
public import Papers.arxiv_2504_16426.SpinRepresentation
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Hilbert Inner Product, Wigner D-Matrices, and Jacobi Polynomials

Formalization of Section 3.2 Part 2 of `arXiv:2504.16426v1` under standard Lean axioms:
1. Spin-`1/2` (`d = 1`) Casimir eigenvalue `3 / 4` and `spinSpaceOp3 1` eigenfunctions
   (`main.tex:427`).
2. Weighted monomial inner product `spinInner d` on `SpinSpace d`, orthonormality of
   `spinBasis d`, exact Fubini–Study Hilbert-space integral identity, and `SU(2)` unitarity of
   `spinRep d`.
3. Representation matrix entries `spinMatrixEntry d g k j`, polynomial
   coefficient expansion, unitary group and homomorphism laws, and differential operator pairing
   (`spinDualOp` and `paperDiffPairing`, `\label{DIF}` / `\label{NormIn}`).
4. Euler angle parametrization `su2Euler θ₃ θ₂ θ₃'`, Rodrigues formula `jacobiPoly_rodrigues_eq`
   for `Polynomial.jacobiPoly`, exact Wigner D-matrix expression
   `spinMatrixEntry_su2Euler_eq_jacobiPoly`, and `θ₂ = 0, π` boundary cases.
5. Explicit discrepancy witnesses `erratum_innerproduct_formula` and
   `erratum_mat22_formula`.
-/

public section

namespace Papers.arxiv_2504_16426

open Polynomial Matrix TauCeti TauCeti.SU2 MeasureTheory
open scoped Topology

noncomputable section

/-! ### 1. Spin-1/2 Casimir and `S₃` eigenfunctions (`main.tex:427`) -/

/-- General Casimir identity on `SpinSpace d`: `S₁² + S₂² + S₃² = (d / 2) (d / 2 + 1) I`. -/
theorem spinSpaceCasimir_eq (d : ℕ) :
    (spinSpaceOp1 d) ^ 2 + (spinSpaceOp2 d) ^ 2 + (spinSpaceOp3 d) ^ 2 =
      (((d : ℂ) / 2) * ((d : ℂ) / 2 + 1)) • 1 := by
  refine LinearMap.ext fun ψ ↦ Subtype.ext ?_
  have h := LinearMap.congr_fun (spinCasimir_eq ((d : ℂ) / 2)) ψ.1
  simpa only [Submodule.coe_add, SetLike.val_smul, LinearMap.add_apply, mul_apply_eq_comp, sq,
    coe_spinSpaceOp1_apply, coe_spinSpaceOp2_apply, coe_spinSpaceOp3_apply, LinearMap.smul_apply,
    one_apply_eq_self] using h

/-- Spin-`1/2` (`d = 1`) Casimir identity (`main.tex:427`): `S₁² + S₂² + S₃² = (3 / 4) I`. -/
theorem spinCasimir_one_eq :
    (spinSpaceOp1 1) ^ 2 + (spinSpaceOp2 1) ^ 2 + (spinSpaceOp3 1) ^ 2 = (3 / 4 : ℂ) • 1 := by
  simpa (config := { decide := false }) using (spinSpaceCasimir_eq 1).trans (by norm_num)

@[simp]
theorem spinBasis_one_zero : spinBasis 1 0 = degreeLT.basis ℂ 2 0 := by
  simp [spinBasis_def]

@[simp]
theorem spinBasis_one_one : spinBasis 1 1 = degreeLT.basis ℂ 2 1 := by
  simp [spinBasis_def]

/-- Spin-`1/2` (`d = 1`) eigenfunctions of `spinSpaceOp3 1` (`main.tex:427`): `1` and `c₀ • 1` have
eigenvalue `-1 / 2`, while `z` and `c₁ • z` have eigenvalue `+1 / 2`. -/
theorem spinSpaceOp3_one_eigenfunctions (c₀ c₁ : ℂ) :
    spinSpaceOp3 1 (degreeLT.basis ℂ 2 0) = (-1 / 2 : ℂ) • degreeLT.basis ℂ 2 0 ∧
      spinSpaceOp3 1 (degreeLT.basis ℂ 2 1) = (1 / 2 : ℂ) • degreeLT.basis ℂ 2 1 ∧
      spinSpaceOp3 1 (c₀ • spinBasis 1 0) = (-1 / 2 : ℂ) • (c₀ • spinBasis 1 0) ∧
      spinSpaceOp3 1 (c₁ • spinBasis 1 1) = (1 / 2 : ℂ) • (c₁ • spinBasis 1 1) := by
  have h0 : spinSpaceOp3 1 (spinBasis 1 0) = (-1 / 2 : ℂ) • spinBasis 1 0 := by
    simpa (config := { decide := false }) using (spinSpaceOp3_spinBasis 1 0).trans (by norm_num)
  have h1 : spinSpaceOp3 1 (spinBasis 1 1) = (1 / 2 : ℂ) • spinBasis 1 1 := by
    simpa (config := { decide := false }) using (spinSpaceOp3_spinBasis 1 1).trans (by norm_num)
  refine ⟨by simpa using h0, by simpa using h1, ?_, ?_⟩
  · rw [map_smul, h0, smul_comm]
  · rw [map_smul, h1, smul_comm]

/-! ### 2. Hermitian inner product on `SpinSpace d` -/

/-- Exact Hermitian inner product on `SpinSpace d`:
`⟨φ, ψ⟩ = ∑ k, k! (d - k)! conj(φ_k) ψ_k`. -/
def spinInner (d : ℕ) (φ ψ : SpinSpace d) : ℂ :=
  ∑ k : Fin (d + 1),
    (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℂ) *
      star (φ.1.coeff k) * ψ.1.coeff k

theorem spinInner_def (d : ℕ) (φ ψ : SpinSpace d) :
    spinInner d φ ψ = ∑ k : Fin (d + 1),
      (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℂ) *
        star (φ.1.coeff k) * ψ.1.coeff k := (rfl)

theorem spinInner_add_left (d : ℕ) (φ₁ φ₂ ψ : SpinSpace d) :
    spinInner d (φ₁ + φ₂) ψ = spinInner d φ₁ ψ + spinInner d φ₂ ψ := by
  simp only [spinInner_def, Submodule.coe_add, coeff_add, star_add, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem spinInner_smul_left (d : ℕ) (c : ℂ) (φ ψ : SpinSpace d) :
    spinInner d (c • φ) ψ = star c * spinInner d φ ψ := by
  simp only [spinInner_def, SetLike.val_smul, smul_eq_C_mul, coeff_C_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem spinInner_add_right (d : ℕ) (φ ψ₁ ψ₂ : SpinSpace d) :
    spinInner d φ (ψ₁ + ψ₂) = spinInner d φ ψ₁ + spinInner d φ ψ₂ := by
  simp only [spinInner_def, Submodule.coe_add, coeff_add, mul_add, Finset.sum_add_distrib]

theorem spinInner_smul_right (d : ℕ) (c : ℂ) (φ ψ : SpinSpace d) :
    spinInner d φ (c • ψ) = c * spinInner d φ ψ := by
  simp only [spinInner_def, SetLike.val_smul, smul_eq_C_mul, coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

@[simp]
theorem spinInner_zero_left (d : ℕ) (ψ : SpinSpace d) : spinInner d 0 ψ = 0 := by
  simp [spinInner_def]

@[simp]
theorem spinInner_zero_right (d : ℕ) (φ : SpinSpace d) : spinInner d φ 0 = 0 := by
  simp [spinInner_def]

theorem star_spinInner (d : ℕ) (φ ψ : SpinSpace d) :
    star (spinInner d φ ψ) = spinInner d ψ φ := by
  simp only [spinInner_def, star_sum, star_mul', star_natCast, star_star]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

theorem spinInner_self_re_nonneg (d : ℕ) (ψ : SpinSpace d) : 0 ≤ (spinInner d ψ ψ).re := by
  rw [spinInner_def, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [mul_assoc, star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

private theorem natDegree_lt_succ_of_mem_spinSpace {d : ℕ} (ψ : SpinSpace d) :
    ψ.1.natDegree < d + 1 := by
  by_cases hψ : ψ.1 = 0
  · simp [hψ]
  · exact (natDegree_lt_iff_degree_lt hψ).mpr (by simpa [Nat.cast_add] using mem_degreeLT.mp ψ.2)

theorem spinInner_self_eq_zero_iff (d : ℕ) (ψ : SpinSpace d) :
    spinInner d ψ ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact spinInner_zero_left d 0⟩
  have hre : (spinInner d ψ ψ).re = 0 := by rw [h, Complex.zero_re]
  rw [spinInner_def, Complex.re_sum, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ ?_] at hre
  · apply Subtype.ext
    by_contra hne
    have hlt := natDegree_lt_succ_of_mem_spinSpace ψ
    have hk := hre ⟨ψ.1.natDegree, hlt⟩ (Finset.mem_univ _)
    rw [mul_assoc, star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hk
    have hfac : (0 : ℝ) <
        ((ψ.1.natDegree.factorial * (d - ψ.1.natDegree).factorial : ℕ) : ℝ) := by positivity
    have hnsq : ‖ψ.1.coeff ψ.1.natDegree‖ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left hfac.ne')
    exact leadingCoeff_ne_zero.mpr hne (norm_eq_zero.mp hnsq)
  · rw [mul_assoc, star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity

theorem spinInner_eq_sum_spinBasis_repr (d : ℕ) (φ ψ : SpinSpace d) :
    spinInner d φ ψ =
      ∑ k : Fin (d + 1), star ((spinBasis d).repr φ k) * (spinBasis d).repr ψ k := by
  rw [spinInner_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [spinBasis_repr_apply, spinBasis_repr_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def]
  have hsq : ((Real.sqrt (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℝ) : ℂ)) ^ 2 =
      (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [← hsq]
  ring

@[simp]
theorem spinInner_spinBasis (d : ℕ) (k j : Fin (d + 1)) :
    spinInner d (spinBasis d k) (spinBasis d j) = if k = j then 1 else 0 := by
  rw [spinInner_eq_sum_spinBasis_repr]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

theorem spinInner_spinBasis_left (d : ℕ) (k : Fin (d + 1)) (ψ : SpinSpace d) :
    spinInner d (spinBasis d k) ψ = (spinBasis d).repr ψ k := by
  rw [spinInner_eq_sum_spinBasis_repr]
  refine (Finset.sum_eq_single k (fun m _ hmk ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans
    (by simp [Module.Basis.repr_self])
  simp [Module.Basis.repr_self, hmk.symm]

/-! ### 3. Exact Fubini–Study Hilbert-space integral identity -/

private theorem integrable_fubiniStudyDensity :
    Integrable OnePoint.fubiniStudyDensity (volume : Measure ℂ) :=
  Integrable.of_integral_ne_zero (by rw [OnePoint.integral_fubiniStudyDensity]; exact one_ne_zero)

private theorem norm_monomial_fubiniStudy_le {d k j : ℕ} (hk : k ≤ d) (hj : j ≤ d) (z : ℂ) :
    ‖star (z ^ k) * z ^ j * (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ) *
      (OnePoint.fubiniStudyDensity z : ℂ)‖ ≤ OnePoint.fubiniStudyDensity z := by
  set r : ℝ := ‖z‖
  have h1r : 1 ≤ 1 + r ^ 2 := by nlinarith [norm_nonneg z]
  have hpow_le : ∀ m ≤ d, r ^ (2 * m) ≤ (1 + r ^ 2) ^ d := fun m hm ↦ by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg r) (by linarith) m).trans (pow_le_pow_right₀ h1r hm)
  have ham : r ^ k * r ^ j ≤ (1 + r ^ 2) ^ d := by
    have h2 := two_mul_le_add_sq (r ^ k) (r ^ j)
    have hk2 : (r ^ k) ^ 2 = r ^ (2 * k) := by ring
    have hj2 : (r ^ j) ^ 2 = r ^ (2 * j) := by ring
    linarith [hpow_le k hk, hpow_le j hj]
  have hden : 0 < (1 + r ^ 2) ^ d := by positivity
  have hfs : 0 < OnePoint.fubiniStudyDensity z := OnePoint.fubiniStudyDensity_pos z
  rw [← Complex.ofReal_inv]
  simp only [norm_mul, norm_star, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hden.le), Real.norm_of_nonneg hfs.le]
  calc r ^ k * r ^ j * ((1 + r ^ 2) ^ d)⁻¹ * OnePoint.fubiniStudyDensity z
      ≤ (1 + r ^ 2) ^ d * ((1 + r ^ 2) ^ d)⁻¹ * OnePoint.fubiniStudyDensity z := by gcongr
    _ = OnePoint.fubiniStudyDensity z := by rw [mul_inv_cancel₀ hden.ne', one_mul]

private theorem integrable_monomial_fubiniStudy {d k j : ℕ} (hk : k ≤ d) (hj : j ≤ d) :
    Integrable (fun z : ℂ ↦ star (z ^ k) * z ^ j * (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ) *
      (OnePoint.fubiniStudyDensity z : ℂ)) (volume : Measure ℂ) := by
  refine integrable_fubiniStudyDensity.mono' ?_ (Filter.Eventually.of_forall
    (norm_monomial_fubiniStudy_le hk hj))
  have hfs : Continuous OnePoint.fubiniStudyDensity :=
    (OnePoint.contDiff_fubiniStudyDensity (n := ⊤)).continuous
  have hinv : Continuous (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ)) := by
    fun_prop (disch := intro z; exact Complex.ofReal_ne_zero.mpr (by positivity))
  have hcont : Continuous (fun z : ℂ ↦ star (z ^ k) * z ^ j * (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ) *
      (OnePoint.fubiniStudyDensity z : ℂ)) := by fun_prop
  exact hcont.aestronglyMeasurable

private theorem integral_Ioo_neg_pi_pi_exp_int_mul_I (m : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((m : ℂ) * Complex.I * θ) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [two_mul]
  · simp only [hm, ↓reduceIte]
    set c : ℂ := (m : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * t)) (Complex.exp (c * θ)) θ :=
      fun θ _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
          simpa using (hasDerivAt_id θ).ofReal_comp.const_mul c
        convert h1.cexp.const_mul c⁻¹ using 1
        field_simp
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * t)) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_pi : Complex.exp (c * Real.pi) = (-1 : ℂ) ^ m := by
      rw [show c * Real.pi = (m : ℂ) * (Real.pi * Complex.I) by dsimp [c]; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hexp_neg : Complex.exp (c * (-Real.pi : ℝ)) = (-1 : ℂ) ^ m := by
      rw [show c * ((-Real.pi : ℝ) : ℂ) = ((-m : ℤ) : ℂ) * (Real.pi * Complex.I) by
          dsimp [c]; push_cast; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I, _root_.zpow_neg]
      have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← mul_zpow]
        norm_num
      exact inv_eq_of_mul_eq_one_left hsq
    rw [hexp_pi, hexp_neg, sub_self]

private theorem integral_Ioi_radial_beta (d k : ℕ) (hk : k ≤ d) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * k + 1) * (1 + r ^ 2) ^ (-(d + 2 : ℝ)) =
      ((k.factorial * (d - k).factorial : ℕ) : ℝ) / (2 * ((d + 1).factorial : ℝ)) := by
  have hs : (0 : ℝ) < (2 * k + 2 : ℕ) := by positivity
  have hsr : ((2 * k + 2 : ℕ) : ℝ) < ((2 * d + 4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * k + 2 < 2 * d + 4)
  have h := TauCeti.integral_rpow_mul_one_add_sq_rpow hs hsr
  have hint : ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * k + 1) * (1 + r ^ 2) ^ (-(d + 2 : ℝ)) =
      ∫ r in Set.Ioi (0 : ℝ),
        r ^ (((2 * k + 2 : ℕ) : ℝ) - 1) * (1 + r ^ 2) ^ (-(((2 * d + 4 : ℕ) : ℝ)) / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [show ((2 * k + 2 : ℕ) : ℝ) - 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, show -(((2 * d + 4 : ℕ) : ℝ)) / 2 = -(d + 2 : ℝ) by push_cast; ring]
  rw [hint, h]
  have ha : ((2 * k + 2 : ℕ) : ℝ) / 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hb : (((2 * d + 4 : ℕ) : ℝ) - ((2 * k + 2 : ℕ) : ℝ)) / 2 = ((d - k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add (d - k) 1, Nat.cast_sub hk]
    push_cast; ring
  rw [ha, hb, ProbabilityTheory.beta,
    show ((k + 1 : ℕ) : ℝ) + ((d - k + 1 : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) by
      rw [Nat.cast_add (d - k) 1, Nat.cast_sub hk]; push_cast; ring,
    Nat.cast_add k 1, Nat.cast_add (d - k) 1, Nat.cast_one,
    show ((d + 2 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  push_cast
  ring

private theorem integral_monomial_fubiniStudy {d k j : ℕ} (hk : k ≤ d) :
    ∫ z : ℂ, star (z ^ k) * z ^ j * (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ) *
      (OnePoint.fubiniStudyDensity z : ℂ) =
      if k = j then (((k.factorial * (d - k).factorial : ℕ) : ℂ) / ((d + 1).factorial : ℂ))
      else 0 := by
  let F : ℂ → ℂ := fun z ↦ star (z ^ k) * z ^ j * (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ) *
    (OnePoint.fubiniStudyDensity z : ℂ)
  change ∫ z : ℂ, F z = _
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  let R : ℝ → ℝ := fun r ↦ r ^ (k + j + 1) * (1 + r ^ 2) ^ (-(d + 2 : ℝ))
  let Θ : ℝ → ℂ := fun θ ↦ (Real.pi : ℂ)⁻¹ *
    Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * θ)
  have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • F (Complex.polarCoord.symm p) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, (R p.1 : ℂ) * Θ p.2 := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    rcases p with ⟨r, θ⟩
    have hr : 0 < r := hp.1
    have hpc : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp (Complex.I * θ) := by
      rw [Complex.polarCoord_symm_apply]; dsimp only
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm]; dsimp only; exact abs_of_pos hr
    have hstar : star ((r : ℂ) * Complex.exp (Complex.I * θ)) =
        (r : ℂ) * Complex.exp (-(Complex.I * θ)) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, mul_comm]
    have hpow_rad : r ^ (k + j + 1) * (1 + r ^ 2) ^ (-(d + 2 : ℝ)) =
        r ^ (k + j + 1) * ((1 + r ^ 2) ^ (d + 2))⁻¹ := by
      congr 1
      rw [show -(d + 2 : ℝ) = -((d + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    dsimp only [F, R, Θ]
    rw [OnePoint.fubiniStudyDensity_def, hnorm, hpc, Complex.real_smul, hpow_rad, star_pow,
      hstar, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    have hexp : Complex.exp ((k : ℂ) * -(Complex.I * θ)) *
        Complex.exp ((j : ℂ) * (Complex.I * θ)) =
        Complex.exp (((j : ℂ) - (k : ℂ)) * Complex.I * θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hrad : (r : ℂ) * ((r : ℂ) ^ k * (r : ℂ) ^ j) = (r : ℂ) ^ (k + j + 1) := by
      rw [show k + j + 1 = 1 + k + j by omega, pow_add, pow_add, pow_one]; ring
    rw [show (r : ℂ) * (((r : ℂ) ^ k * Complex.exp ((k : ℂ) * -(Complex.I * θ))) *
        ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * (Complex.I * θ))) *
        ((1 + (r : ℂ) ^ 2) ^ d)⁻¹ * ((Real.pi : ℂ) * (1 + (r : ℂ) ^ 2) ^ 2)⁻¹) =
      ((r : ℂ) * ((r : ℂ) ^ k * (r : ℂ) ^ j)) *
        (((1 + (r : ℂ) ^ 2) ^ d)⁻¹ * ((Real.pi : ℂ) * (1 + (r : ℂ) ^ 2) ^ 2)⁻¹) *
        (Complex.exp ((k : ℂ) * -(Complex.I * θ)) *
          Complex.exp ((j : ℂ) * (Complex.I * θ))) by ring,
      hrad, hexp, pow_add (1 + (r : ℂ) ^ 2) d 2, mul_inv, mul_inv]
    ring
  have hprod : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, (R p.1 : ℂ) * Θ p.2) =
      ((∫ r in Set.Ioi (0 : ℝ), R r : ℝ) : ℂ) * (∫ θ in Set.Ioo (-Real.pi) Real.pi, Θ θ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (fun r : ℝ ↦ (R r : ℂ)) Θ]
    congr 1
    exact integral_ofReal
  have hang : ∫ θ in Set.Ioo (-Real.pi) Real.pi, Θ θ = if k = j then (2 : ℂ) else 0 := by
    dsimp only [Θ]
    rw [integral_const_mul, integral_Ioo_neg_pi_pi_exp_int_mul_I]
    rcases eq_or_ne k j with rfl | hkj
    · simp only [sub_self, ↓reduceIte]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
    · have hne : ((j : ℤ) - (k : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkj.symm)
      simp [hkj, hne]
  rw [hcongr, hprod, hang]
  rcases eq_or_ne k j with rfl | hkj
  · simp only [↓reduceIte]
    have hrad_val : ∫ r in Set.Ioi (0 : ℝ), R r =
        ((k.factorial * (d - k).factorial : ℕ) : ℝ) / (2 * ((d + 1).factorial : ℝ)) := by
      simpa [R, two_mul] using integral_Ioi_radial_beta d k hk
    rw [hrad_val]
    push_cast
    ring
  · simp [hkj]

/-- **Exact Fubini–Study Hilbert-space inner product identity**: for every `d : ℕ` and
`φ, ψ : SpinSpace d`, integrating `conj(φ(z)) ψ(z) / (1 + |z|²)^d` against
`OnePoint.fubiniStudyDensity` and multiplying by `(d + 1)!` equals `spinInner d φ ψ`. -/
theorem integral_fubiniStudy_spinInner (d : ℕ) (φ ψ : SpinSpace d) :
    ((d + 1).factorial : ℂ) *
      ∫ z : ℂ, star (φ.1.eval z) * ψ.1.eval z * (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ) *
        (OnePoint.fubiniStudyDensity z : ℂ) =
    spinInner d φ ψ := by
  let f : ℕ → ℕ → ℂ → ℂ := fun k j z ↦
    star (z ^ k) * z ^ j * (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ) * (OnePoint.fubiniStudyDensity z : ℂ)
  have hpoly_eval (p : SpinSpace d) (z : ℂ) :
      p.1.eval z = ∑ k : Fin (d + 1), p.1.coeff k * z ^ (k : ℕ) := by
    rw [eval_eq_sum_range' (natDegree_lt_succ_of_mem_spinSpace p),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ p.1.coeff k * z ^ k)]
  have hexpand : (fun z : ℂ ↦ star (φ.1.eval z) * ψ.1.eval z *
      (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ) * (OnePoint.fubiniStudyDensity z : ℂ)) =
      fun z : ℂ ↦ ∑ k : Fin (d + 1), ∑ j : Fin (d + 1),
        (star (φ.1.coeff k) * ψ.1.coeff j) * f (k : ℕ) (j : ℕ) z := by
    ext z
    rw [hpoly_eval φ z, hpoly_eval ψ z, star_sum]
    simp_rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [star_mul', f]
    ring
  have hint_term (k j : Fin (d + 1)) :
      Integrable (fun z : ℂ ↦ (star (φ.1.coeff k) * ψ.1.coeff j) * f (k : ℕ) (j : ℕ) z)
        (volume : Measure ℂ) :=
    (integrable_monomial_fubiniStudy (Nat.lt_succ_iff.mp k.isLt)
      (Nat.lt_succ_iff.mp j.isLt)).const_mul _
  have hint_inner (k : Fin (d + 1)) :
      Integrable (fun z : ℂ ↦ ∑ j : Fin (d + 1),
        (star (φ.1.coeff k) * ψ.1.coeff j) * f (k : ℕ) (j : ℕ) z) (volume : Measure ℂ) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_term k j
  rw [hexpand, MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_inner k]
  simp_rw [MeasureTheory.integral_finsetSum (s := (Finset.univ : Finset (Fin (d + 1))))
    (fun j _ ↦ hint_term _ j), MeasureTheory.integral_const_mul]
  have hterm : ∀ k : Fin (d + 1),
      (∑ j : Fin (d + 1), star (φ.1.coeff k) * ψ.1.coeff j * ∫ z : ℂ, f (k : ℕ) (j : ℕ) z) =
      (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℂ) /
        ((d + 1).factorial : ℂ) * star (φ.1.coeff k) * ψ.1.coeff k := by
    intro k
    refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
    · have hij := integral_monomial_fubiniStudy (Nat.lt_succ_iff.mp k.isLt) (j := (j : ℕ))
      simp only [Fin.val_injective.ne hjk.symm, ↓reduceIte] at hij
      change star (φ.1.coeff k) * ψ.1.coeff j *
        (∫ z : ℂ, star (z ^ (k : ℕ)) * z ^ (j : ℕ) * (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ) *
          (OnePoint.fubiniStudyDensity z : ℂ)) = 0
      rw [hij, mul_zero]
    · have hij := integral_monomial_fubiniStudy (Nat.lt_succ_iff.mp k.isLt) (j := (k : ℕ))
      simp only [↓reduceIte] at hij
      change star (φ.1.coeff k) * ψ.1.coeff k *
        (∫ z : ℂ, star (z ^ (k : ℕ)) * z ^ (k : ℕ) * (((1 + ‖z‖ ^ 2) ^ d : ℝ)⁻¹ : ℂ) *
          (OnePoint.fubiniStudyDensity z : ℂ)) = _
      rw [hij]
      ring
  simp_rw [hterm, Finset.mul_sum, spinInner_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : ((d + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-! ### 4. Unitarity of `spinRep d` via spin coherent states -/

private theorem spinCoherent_mem (d : ℕ) (a b : ℂ) :
    (C a + C b * X) ^ d ∈ degreeLT ℂ (d + 1) := by
  have hnat1 : (C a + C b * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
  have hnatd : ((C a + C b * X) ^ d).natDegree ≤ d :=
    (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left d hnat1)
  exact mem_degreeLT.mpr (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_lt hnatd (Nat.lt_succ_self d))))

private def spinCoherent (d : ℕ) (a b : ℂ) : SpinSpace d :=
  ⟨(C a + C b * X) ^ d, spinCoherent_mem d a b⟩

private theorem spinCoherent_coeff (d : ℕ) (a b : ℂ) {k : ℕ} (hk : k ≤ d) :
    (spinCoherent d a b).1.coeff k = (d.choose k : ℂ) * a ^ (d - k) * b ^ k := by
  dsimp only [spinCoherent]
  rw [add_comm, add_pow, finsetSum_coeff]
  refine (Finset.sum_eq_single k (fun m _ hmk ↦ ?_) (fun hk' ↦
    absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk')).trans ?_
  · simp_rw [mul_pow, ← C_pow, ← C_eq_natCast]
    rw [show C (b ^ m) * X ^ m * C (a ^ (d - m)) * C (d.choose m : ℂ) =
        C (b ^ m) * C (a ^ (d - m)) * C (d.choose m : ℂ) * X ^ m by ring,
      ← map_mul, ← map_mul, coeff_C_mul, coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hmk), mul_zero]
  · simp_rw [mul_pow, ← C_pow, ← C_eq_natCast]
    rw [show C (b ^ k) * X ^ k * C (a ^ (d - k)) * C (d.choose k : ℂ) =
        C (b ^ k) * C (a ^ (d - k)) * C (d.choose k : ℂ) * X ^ k by ring,
      ← map_mul, ← map_mul, coeff_C_mul, coeff_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    ring

private theorem spinInner_spinCoherent (d : ℕ) (a₁ b₁ a₂ b₂ : ℂ) :
    spinInner d (spinCoherent d a₁ b₁) (spinCoherent d a₂ b₂) =
      (d.factorial : ℂ) * (star a₁ * a₂ + star b₁ * b₂) ^ d := by
  rw [spinInner_def, Fin.sum_univ_eq_sum_range (fun k ↦
    ((k.factorial * (d - k).factorial : ℕ) : ℂ) *
      star ((spinCoherent d a₁ b₁).1.coeff k) * (spinCoherent d a₂ b₂).1.coeff k),
    add_comm (star a₁ * a₂) (star b₁ * b₂), add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [spinCoherent_coeff d a₁ b₁ hkd, spinCoherent_coeff d a₂ b₂ hkd]
  have hfac : ((k.factorial * (d - k).factorial : ℕ) : ℂ) * (d.choose k : ℂ) =
      (d.factorial : ℂ) := by
    exact_mod_cast (by
      rw [mul_comm (k.factorial * (d - k).factorial), ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hkd :
      k.factorial * (d - k).factorial * d.choose k = d.factorial)
  simp only [star_mul', star_pow, star_natCast, mul_pow]
  calc ((k.factorial * (d - k).factorial : ℕ) : ℂ) *
        ((d.choose k : ℂ) * star a₁ ^ (d - k) * star b₁ ^ k) *
        ((d.choose k : ℂ) * a₂ ^ (d - k) * b₂ ^ k)
      = ((k.factorial * (d - k).factorial : ℕ) : ℂ) * (d.choose k : ℂ) *
          (star a₁ ^ (d - k) * a₂ ^ (d - k)) * (star b₁ ^ k * b₂ ^ k) * (d.choose k : ℂ) := by
          ring
    _ = _ := by rw [hfac]; ring

private theorem spinInner_spinCoherent_one (d : ℕ) (w : ℂ) (ψ : SpinSpace d) :
    spinInner d (spinCoherent d 1 (star w)) ψ = (d.factorial : ℂ) * ψ.1.eval w := by
  rw [spinInner_def, Fin.sum_univ_eq_sum_range (fun k ↦
    ((k.factorial * (d - k).factorial : ℕ) : ℂ) *
      star ((spinCoherent d 1 (star w)).1.coeff k) * ψ.1.coeff k),
    eval_eq_sum_range' (natDegree_lt_succ_of_mem_spinSpace ψ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [spinCoherent_coeff d 1 (star w) hkd]
  have hfac : ((k.factorial * (d - k).factorial : ℕ) : ℂ) * (d.choose k : ℂ) =
      (d.factorial : ℂ) := by
    exact_mod_cast (by
      rw [mul_comm (k.factorial * (d - k).factorial), ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hkd :
      k.factorial * (d - k).factorial * d.choose k = d.factorial)
  simp only [one_pow, mul_one, star_mul', star_natCast, star_pow, star_star]
  linear_combination (w ^ k * ψ.1.coeff k) * hfac

private theorem spinRep_spinCoherent (d : ℕ) (g : TauCeti.SU2) (a b : ℂ) :
    spinRep d g (spinCoherent d a b) =
      spinCoherent d (a * star (su2Alpha g) - b * star (su2Beta g))
        (a * su2Beta g + b * su2Alpha g) := by
  apply Subtype.ext
  rw [spinRep_apply, coe_spinRepLinear_apply]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      C ((spinCoherent d a b).1.coeff k) *
        (C (su2Alpha g) * X - C (star (su2Beta g))) ^ k *
        (C (su2Beta g) * X + C (star (su2Alpha g))) ^ (d - k) =
      (C b * (C (su2Alpha g) * X - C (star (su2Beta g)))) ^ k *
        (C a * (C (su2Beta g) * X + C (star (su2Alpha g)))) ^ (d - k) *
        (d.choose k : ℂ[X]) := by
    intro k hk
    rw [spinCoherent_coeff d a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
    simp only [map_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← add_pow]
  dsimp only [spinCoherent]
  congr 1
  simp only [map_sub, map_add, map_mul]
  ring

private theorem spinInner_spinRep_spinCoherent (d : ℕ) (g : TauCeti.SU2) (a₁ b₁ a₂ b₂ : ℂ) :
    spinInner d (spinRep d g (spinCoherent d a₁ b₁)) (spinRep d g (spinCoherent d a₂ b₂)) =
      spinInner d (spinCoherent d a₁ b₁) (spinCoherent d a₂ b₂) := by
  rw [spinRep_spinCoherent, spinRep_spinCoherent, spinInner_spinCoherent, spinInner_spinCoherent]
  congr 2
  have hunit : su2Alpha g * star (su2Alpha g) + su2Beta g * star (su2Beta g) = 1 := by
    have h := normSq_su2Alpha_add_su2Beta g
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    have h1 : su2Alpha g * star (su2Alpha g) = ((‖su2Alpha g‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : su2Beta g * star (su2Beta g) = ((‖su2Beta g‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, ← Complex.ofReal_add, h, Complex.ofReal_one]
  simp only [star_sub, star_add, star_mul', star_star]
  linear_combination (star a₁ * a₂ + star b₁ * b₂) * hunit

private theorem span_spinCoherent_eq_top (d : ℕ) :
    Submodule.span ℂ (Set.range fun t : ℂ ↦ spinCoherent d 1 t) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let η : SpinSpace d := ⟨∑ k : Fin (d + 1),
    C (star (f (degreeLT.basis ℂ (d + 1) k)) /
      (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℂ)) * X ^ (k : ℕ),
    Submodule.sum_mem _ fun k _ ↦ by
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (mem_degreeLT.mpr
        ((degree_X_pow_le _).trans_lt (by exact_mod_cast k.isLt)))⟩
  have hη_basis : ∀ j : Fin (d + 1),
      spinInner d η (degreeLT.basis ℂ (d + 1) j) = f (degreeLT.basis ℂ (d + 1) j) := by
    intro j
    rw [spinInner_def]
    refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
    · simp [degreeLT.basis_val, coeff_X_pow, Fin.val_injective.ne hkj]
    · have hcoeff : η.1.coeff j = star (f (degreeLT.basis ℂ (d + 1) j)) /
          (((j : ℕ).factorial * (d - (j : ℕ)).factorial : ℕ) : ℂ) := by
        dsimp only [η]
        rw [finsetSum_coeff]
        refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
          (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
        · simp [Fin.val_injective.ne hkj.symm]
        · simp
      simp only [degreeLT.basis_val, coeff_X_pow, ↓reduceIte, mul_one, hcoeff, star_div₀, star_star,
        star_natCast]
      have hne0 : (((j : ℕ).factorial * (d - (j : ℕ)).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
      field_simp
  have hη : ∀ ψ : SpinSpace d, spinInner d η ψ = f ψ := by
    intro ψ
    have hsp : ψ ∈ Submodule.span ℂ (Set.range (degreeLT.basis ℂ (d + 1))) := by
      rw [(degreeLT.basis ℂ (d + 1)).span_eq]; trivial
    refine Submodule.span_induction (p := fun x _ ↦ spinInner d η x = f x) ?_ ?_ ?_ ?_ hsp
    · rintro _ ⟨j, rfl⟩; exact hη_basis j
    · simp
    · intro x y _ _ hx hy; rw [spinInner_add_right, map_add, hx, hy]
    · intro c x _ hx; rw [spinInner_smul_right, map_smul, smul_eq_mul, hx]
  have hη_eval : ∀ w : ℂ, η.1.eval w = 0 := by
    intro w
    have hker : spinCoherent d 1 (star w) ∈ LinearMap.ker f :=
      hfk (Submodule.subset_span ⟨star w, rfl⟩)
    rw [LinearMap.mem_ker, ← hη, ← star_spinInner, spinInner_spinCoherent_one] at hker
    have hmul : (d.factorial : ℂ) * η.1.eval w = 0 := by
      simpa using congrArg star hker
    exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hη0 : η = 0 := Subtype.ext (Polynomial.funext fun w ↦ by simpa using hη_eval w)
  apply hf0
  ext ψ
  rw [← hη ψ, hη0, spinInner_zero_left, LinearMap.zero_apply]

/-- **Unitarity of `spinRep d`**: `spinRep d g` preserves `spinInner d` for every `d : ℕ` and
every `g : TauCeti.SU2`. -/
theorem spinInner_spinRep (d : ℕ) (g : TauCeti.SU2) (φ ψ : SpinSpace d) :
    spinInner d (spinRep d g φ) (spinRep d g ψ) = spinInner d φ ψ := by
  have hmem : ∀ x : SpinSpace d, x ∈ Submodule.span ℂ (Set.range fun t : ℂ ↦ spinCoherent d 1 t) :=
    fun x ↦ by rw [span_spinCoherent_eq_top d]; trivial
  refine Submodule.span_induction
    (p := fun x _ ↦ ∀ y, spinInner d (spinRep d g x) (spinRep d g y) = spinInner d x y)
    (fun x hx y ↦ ?_) (fun y ↦ by simp)
    (fun x₁ x₂ _ _ hx₁ hx₂ y ↦ by simp only [map_add, spinInner_add_left, hx₁, hx₂])
    (fun c x _ hx y ↦ by simp only [map_smul, spinInner_smul_left, hx])
    (hmem φ) ψ
  rcases hx with ⟨t₁, rfl⟩
  refine Submodule.span_induction
    (p := fun y _ ↦
      spinInner d (spinRep d g (spinCoherent d 1 t₁)) (spinRep d g y) =
        spinInner d (spinCoherent d 1 t₁) y)
    (fun y hy ↦ ?_) (by simp)
    (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by simp only [map_add, spinInner_add_right, hy₁, hy₂])
    (fun c y _ hy ↦ by simp only [map_smul, spinInner_smul_right, hy])
    (hmem y)
  rcases hy with ⟨t₂, rfl⟩
  exact spinInner_spinRep_spinCoherent d g 1 t₁ 1 t₂

/-! ### 5. Representation matrix entries and differential pairing -/

/-- Matrix entry `⟨spinBasis d k, spinRep d g (spinBasis d j)⟩` of `spinRep d g`. -/
def spinMatrixEntry (d : ℕ) (g : TauCeti.SU2) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun k j ↦ spinInner d (spinBasis d k) (spinRep d g (spinBasis d j))

theorem spinMatrixEntry_def (d : ℕ) (g : TauCeti.SU2) (k j : Fin (d + 1)) :
    spinMatrixEntry d g k j = spinInner d (spinBasis d k) (spinRep d g (spinBasis d j)) := (rfl)

theorem spinMatrixEntry_eq_repr (d : ℕ) (g : TauCeti.SU2) (k j : Fin (d + 1)) :
    spinMatrixEntry d g k j = (spinBasis d).repr (spinRep d g (spinBasis d j)) k :=
  spinInner_spinBasis_left d k _

theorem spinMatrixEntry_eq_toMatrix (d : ℕ) (g : TauCeti.SU2) :
    spinMatrixEntry d g = LinearMap.toMatrix (spinBasis d) (spinBasis d) (spinRep d g) := by
  ext k j
  rw [spinMatrixEntry_eq_repr, LinearMap.toMatrix_apply]

theorem spinMatrixEntry_eq_coeff (d : ℕ) (g : TauCeti.SU2) (k j : Fin (d + 1)) :
    spinMatrixEntry d g k j =
      (Real.sqrt (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℝ) /
        Real.sqrt (((j : ℕ).factorial * (d - (j : ℕ)).factorial : ℕ) : ℝ) : ℂ) *
      ((C (su2Alpha g) * X - C (star (su2Beta g))) ^ (j : ℕ) *
        (C (su2Beta g) * X + C (star (su2Alpha g))) ^ (d - (j : ℕ))).coeff (k : ℕ) := by
  rw [spinMatrixEntry_eq_repr, spinBasis_repr_apply, spinRep_apply, spinBasis_def, map_smul,
    SetLike.val_smul, coe_spinRepLinear_basis, smul_eq_C_mul, coeff_C_mul]
  push_cast
  ring

@[simp]
theorem spinMatrixEntry_one (d : ℕ) : spinMatrixEntry d 1 = 1 := by
  rw [spinMatrixEntry_eq_toMatrix, map_one, LinearMap.toMatrix_one]

theorem spinMatrixEntry_mul (d : ℕ) (g h : TauCeti.SU2) :
    spinMatrixEntry d (g * h) = spinMatrixEntry d g * spinMatrixEntry d h := by
  rw [spinMatrixEntry_eq_toMatrix, map_mul, LinearMap.toMatrix_mul,
    ← spinMatrixEntry_eq_toMatrix, ← spinMatrixEntry_eq_toMatrix]

theorem spinMatrixEntry_conjTranspose_mul_self (d : ℕ) (g : TauCeti.SU2) :
    star (spinMatrixEntry d g) * spinMatrixEntry d g = 1 := by
  ext k j
  rw [Matrix.mul_apply]
  have hterm : ∀ m : Fin (d + 1),
      star (spinMatrixEntry d g) k m * spinMatrixEntry d g m j =
      star ((spinBasis d).repr (spinRep d g (spinBasis d k)) m) *
        (spinBasis d).repr (spinRep d g (spinBasis d j)) m := fun m ↦ by
    rw [Matrix.star_apply, spinMatrixEntry_eq_repr, spinMatrixEntry_eq_repr]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, ← spinInner_eq_sum_spinBasis_repr,
    spinInner_spinRep, spinInner_spinBasis]
  simp [Matrix.one_apply]

/-- `spinMatrixEntry d g` is a unitary `(d + 1) × (d + 1)` matrix for every `g : TauCeti.SU2`. -/
theorem spinMatrixEntry_mem_unitaryGroup (d : ℕ) (g : TauCeti.SU2) :
    spinMatrixEntry d g ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (spinMatrixEntry_conjTranspose_mul_self d g)

theorem spinMatrixEntry_mul_conjTranspose_self (d : ℕ) (g : TauCeti.SU2) :
    spinMatrixEntry d g * star (spinMatrixEntry d g) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (spinMatrixEntry_mem_unitaryGroup d g)

@[simp]
theorem spinMatrixEntry_inv (d : ℕ) (g : TauCeti.SU2) :
    spinMatrixEntry d g⁻¹ = star (spinMatrixEntry d g) := by
  have h1 : spinMatrixEntry d g⁻¹ * spinMatrixEntry d g = 1 := by
    rw [← spinMatrixEntry_mul, inv_mul_cancel, spinMatrixEntry_one]
  calc spinMatrixEntry d g⁻¹
      = spinMatrixEntry d g⁻¹ * (spinMatrixEntry d g * star (spinMatrixEntry d g)) := by
          rw [spinMatrixEntry_mul_conjTranspose_self, mul_one]
    _ = (spinMatrixEntry d g⁻¹ * spinMatrixEntry d g) * star (spinMatrixEntry d g) := by
          rw [mul_assoc]
    _ = star (spinMatrixEntry d g) := by rw [h1, one_mul]

/-- Normalized differential dual functional on `SpinSpace d` at index `k`:
`√((d - k)! / k!) (d/dz)^k ψ |_{z=0}`. -/
def spinDualOp (d : ℕ) (k : Fin (d + 1)) (ψ : SpinSpace d) : ℂ :=
  ((Real.sqrt (((d - (k : ℕ)).factorial : ℝ) / ((k : ℕ).factorial : ℝ))) : ℂ) *
    ((Polynomial.derivative^[(k : ℕ)] ψ.1).eval 0)

theorem spinDualOp_def (d : ℕ) (k : Fin (d + 1)) (ψ : SpinSpace d) :
    spinDualOp d k ψ =
      ((Real.sqrt (((d - (k : ℕ)).factorial : ℝ) / ((k : ℕ).factorial : ℝ))) : ℂ) *
        ((Polynomial.derivative^[(k : ℕ)] ψ.1).eval 0) := (rfl)

private theorem eval_zero_iterate_derivative (p : ℂ[X]) (k : ℕ) :
    (Polynomial.derivative^[k] p).eval 0 = (k.factorial : ℂ) * p.coeff k := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]

theorem spinDualOp_eq_spinInner (d : ℕ) (k : Fin (d + 1)) (ψ : SpinSpace d) :
    spinDualOp d k ψ = spinInner d (spinBasis d k) ψ := by
  rw [spinDualOp_def, eval_zero_iterate_derivative, spinInner_spinBasis_left,
    spinBasis_repr_apply, ← mul_assoc]
  congr 1
  have hkpos : (0 : ℝ) < ((k : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdnonneg : (0 : ℝ) ≤ ((d - (k : ℕ)).factorial : ℝ) := Nat.cast_nonneg _
  have hR : Real.sqrt (((d - (k : ℕ)).factorial : ℝ) / ((k : ℕ).factorial : ℝ)) *
      ((k : ℕ).factorial : ℝ) =
      Real.sqrt (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℝ) := by
    have hsq : Real.sqrt ((k : ℕ).factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
    rw [Real.sqrt_div hdnonneg, Nat.cast_mul, Real.sqrt_mul hkpos.le]
    field_simp
    rw [Real.sq_sqrt hkpos.le]
  exact_mod_cast hR

@[simp]
theorem spinDualOp_spinBasis (d : ℕ) (k j : Fin (d + 1)) :
    spinDualOp d k (spinBasis d j) = if k = j then 1 else 0 := by
  rw [spinDualOp_eq_spinInner, spinInner_spinBasis]

/-- Unnormalized differential pairing (`\label{DIF}` / `\label{NormIn}`) at index `k`:
`(d - k)! conj(c) (d/dz)^k ψ |_{z=0}`. -/
def paperDiffPairing (d : ℕ) (k : Fin (d + 1)) (c : ℂ) (ψ : SpinSpace d) : ℂ :=
  ((d - (k : ℕ)).factorial : ℂ) * star c * (Polynomial.derivative^[(k : ℕ)] ψ.1).eval 0

theorem paperDiffPairing_def (d : ℕ) (k : Fin (d + 1)) (c : ℂ) (ψ : SpinSpace d) :
    paperDiffPairing d k c ψ =
      ((d - (k : ℕ)).factorial : ℂ) * star c * (Polynomial.derivative^[(k : ℕ)] ψ.1).eval 0 :=
  (rfl)

theorem paperDiffPairing_coeff (d : ℕ) (k : Fin (d + 1)) (c : ℂ) (ψ : SpinSpace d) :
    paperDiffPairing d k c ψ =
      (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℂ) * star c * ψ.1.coeff k := by
  rw [paperDiffPairing_def, eval_zero_iterate_derivative]
  push_cast
  ring

theorem sum_paperDiffPairing_eq_spinInner (d : ℕ) (φ ψ : SpinSpace d) :
    ∑ k : Fin (d + 1), paperDiffPairing d k (φ.1.coeff k) ψ = spinInner d φ ψ := by
  simp_rw [paperDiffPairing_coeff, spinInner_def]

/-! ### 6. Euler angles, Jacobi Rodrigues formula, and Wigner D-matrix -/

/-- Euler angle parametrization `su2Exp3 θ₃ * su2Exp2 θ₂ * su2Exp3 θ₃'` of `SU(2)`. -/
def su2Euler (θ₃ θ₂ θ₃' : ℝ) : TauCeti.SU2 :=
  su2Exp3 θ₃ * su2Exp2 θ₂ * su2Exp3 θ₃'

theorem su2Euler_def (θ₃ θ₂ θ₃' : ℝ) :
    su2Euler θ₃ θ₂ θ₃' = su2Exp3 θ₃ * su2Exp2 θ₂ * su2Exp3 θ₃' := (rfl)

@[simp]
theorem su2Alpha_su2Euler (θ₃ θ₂ θ₃' : ℝ) :
    su2Alpha (su2Euler θ₃ θ₂ θ₃') =
      Complex.exp (Complex.I * ((θ₃ + θ₃') / 2)) * Real.cos (θ₂ / 2) := by
  rw [su2Euler_def, su2Alpha_mul, su2Beta_mul, su2Alpha_mul]
  simp only [su2Alpha_su2Exp3, su2Beta_su2Exp3, su2Alpha_su2Exp2, su2Beta_su2Exp2,
    zero_mul, mul_zero, sub_zero, star_zero]
  rw [mul_right_comm _ (Real.cos (θ₂ / 2) : ℂ) _, ← Complex.exp_add]
  congr 2
  push_cast
  ring

@[simp]
theorem su2Beta_su2Euler (θ₃ θ₂ θ₃' : ℝ) :
    su2Beta (su2Euler θ₃ θ₂ θ₃') =
      Complex.exp (Complex.I * ((θ₃ - θ₃') / 2)) * Real.sin (θ₂ / 2) := by
  rw [su2Euler_def, su2Beta_mul, su2Alpha_mul, su2Beta_mul]
  simp only [su2Alpha_su2Exp3, su2Beta_su2Exp3, su2Alpha_su2Exp2, su2Beta_su2Exp2,
    zero_mul, mul_zero, sub_zero, zero_add, add_zero, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_right_comm _ (Real.sin (θ₂ / 2) : ℂ) _, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem iterate_derivative_one_sub_pow {K : Type*} [Field K] (j m : ℕ) :
    (Polynomial.derivative^[m] ((1 - X : K[X]) ^ j)) =
      C ((-1 : K) ^ m * (j.descFactorial m : K)) * (1 - X) ^ (j - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow, derivative_sub,
      derivative_one, derivative_X, zero_sub]
    rcases le_or_gt j m with hjm | hmj
    · simp [Nat.sub_eq_zero_of_le hjm]
    · rw [show j - m - 1 = j - (m + 1) by omega, Nat.descFactorial_succ]
      push_cast
      simp only [map_mul, map_neg, map_one, map_pow, map_natCast]
      ring

private theorem iterate_derivative_one_add_pow {K : Type*} [Field K] (n m : ℕ) :
    (Polynomial.derivative^[m] ((1 + X : K[X]) ^ n)) =
      C ((n.descFactorial m : K)) * (1 + X) ^ (n - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow, derivative_add,
      derivative_one, derivative_X, zero_add, mul_one]
    rcases le_or_gt n m with hnm | hmn
    · simp [Nat.sub_eq_zero_of_le hnm]
    · rw [show n - m - 1 = n - (m + 1) by omega, Nat.descFactorial_succ]
      push_cast
      simp only [map_mul, map_natCast]
      ring

/-- **Rodrigues formula for `Polynomial.jacobiPoly`**: for `j ≤ d` and `x ≠ ±1` in any
characteristic-zero field `K`,
`((-1)^k / (2^k k!)) * (d/dx)^k [(1 - x)^j (1 + x)^(d - j)] =
  (1 - x)^(j - k) (1 + x)^(d - k - j) P_k^{(j - k, d - k - j)}(x)`. -/
theorem jacobiPoly_rodrigues_eq {K : Type*} [Field K] [CharZero K]
    (d j k : ℕ) (hj : j ≤ d) {x : K} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    ((-1 : K) ^ k / (2 ^ k * (k.factorial : K))) *
      ((Polynomial.derivative^[k] ((1 - X) ^ j * (1 + X) ^ (d - j))).eval x) =
    ((1 - x) ^ ((j : ℤ) - k)) * ((1 + x) ^ ((d : ℤ) - k - j)) *
      (Polynomial.jacobiPoly K ((j : K) - k) (((d : ℤ) - k - j : ℤ) : K) k).eval x := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have h2_ne : (2 : K) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hx1' : 1 + x ≠ 0 := by intro h; apply hxm1; linear_combination h
  rw [Polynomial.iterate_derivative_mul, ← Finset.sum_range_reflect _ (k + 1),
    Polynomial.jacobiPoly_def, eval_finsetSum, eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  have hkm_ne : ((k - m).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos (k - m)).ne'
  rw [show k + 1 - 1 - m = k - m by omega, show k - (k - m) = m by omega, nsmul_eq_mul,
    iterate_derivative_one_sub_pow, iterate_derivative_one_add_pow]
  simp only [eval_mul, eval_C, eval_natCast, eval_pow, eval_sub, eval_add, eval_one, eval_X]
  have hch1 : Ring.choose (((j : K) - k) + k) m =
      (j.descFactorial m : K) / (m.factorial : K) := by
    rw [sub_add_cancel, Ring.choose_natCast]
    have hd : (j.descFactorial m : K) = (m.factorial : K) * (j.choose m : K) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose j m
    rw [hd, mul_div_cancel_left₀ _ hm_ne]
  have hch2 : Ring.choose (((((d : ℤ) - k - j : ℤ) : K)) + k) (k - m) =
      ((d - j).descFactorial (k - m) : K) / ((k - m).factorial : K) := by
    have hdj : ((((d : ℤ) - k - j : ℤ) : K)) + k = ((d - j : ℕ) : K) := by
      rw [Nat.cast_sub hj]; push_cast; ring
    rw [hdj, Ring.choose_natCast]
    have hd : ((d - j).descFactorial (k - m) : K) =
        ((k - m).factorial : K) * ((d - j).choose (k - m) : K) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (d - j) (k - m)
    rw [hd, mul_div_cancel_left₀ _ hkm_ne]
  rw [hch1, hch2]
  by_cases hmj : j < m
  · simp [Nat.descFactorial_of_lt hmj]
  by_cases hkm : d - j < k - m
  · simp [Nat.descFactorial_of_lt hkm]
  push Not at hmj hkm
  have hpow1 : (1 - x) ^ ((j : ℤ) - k) * ((2 : K)⁻¹ * (x - 1)) ^ (k - m) =
      ((2 : K)⁻¹) ^ (k - m) * (-1 : K) ^ (k - m) * (1 - x) ^ (j - m) := by
    rw [show x - 1 = -(1 - x) by ring, mul_pow, neg_pow (1 - x)]
    have hz : (1 - x) ^ ((j : ℤ) - k) * (1 - x) ^ (k - m) = (1 - x) ^ (j - m) := by
      rw [← zpow_natCast (1 - x) (k - m), ← zpow_add₀ h1x,
        show ((j : ℤ) - k) + ((k - m : ℕ) : ℤ) = ((j - m : ℕ) : ℤ) by
          rw [Nat.cast_sub hmk, Nat.cast_sub hmj]; ring,
        zpow_natCast]
    linear_combination ((2 : K)⁻¹) ^ (k - m) * (-1 : K) ^ (k - m) * hz
  have hpow2 : (1 + x) ^ ((d : ℤ) - k - j) * ((2 : K)⁻¹ * (x + 1)) ^ m =
      ((2 : K)⁻¹) ^ m * (1 + x) ^ (d - j - (k - m)) := by
    rw [show x + 1 = 1 + x by ring, mul_pow]
    have hz : (1 + x) ^ ((d : ℤ) - k - j) * (1 + x) ^ m = (1 + x) ^ (d - j - (k - m)) := by
      rw [← zpow_natCast (1 + x) m, ← zpow_add₀ hx1',
        show ((d : ℤ) - k - j) + (m : ℤ) = ((d - j - (k - m) : ℕ) : ℤ) by
          rw [Nat.cast_sub (by omega : k - m ≤ d - j), Nat.cast_sub hj,
            Nat.cast_sub hmk]; ring,
        zpow_natCast]
    linear_combination ((2 : K)⁻¹) ^ m * hz
  have hbin : (k.choose m : K) * (m.factorial : K) * ((k - m).factorial : K) =
      (k.factorial : K) := by
    have hnat : k.choose m * m.factorial * (k - m).factorial = k.factorial :=
      Nat.choose_mul_factorial_mul_factorial hmk
    exact_mod_cast hnat
  have hbin_div : (k.choose m : K) / (k.factorial : K) =
      ((m.factorial : K) * ((k - m).factorial : K))⁻¹ := by
    rw [← hbin, mul_assoc, div_mul_cancel_left₀ (by
      have : 0 < k.choose m := Nat.choose_pos hmk
      exact Nat.cast_ne_zero.mpr this.ne')]
  have hneg_eq : (-1 : K) ^ (k - m) = (-1 : K) ^ k * (-1 : K) ^ m := by
    have h1 : (-1 : K) ^ m * (-1 : K) ^ (k - m) = (-1 : K) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hmk]
    have h2 : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : K) ^ (k - m)
        = ((-1 : K) ^ m * (-1 : K) ^ m) * (-1 : K) ^ (k - m) := by rw [h2, one_mul]
      _ = (-1 : K) ^ m * ((-1 : K) ^ m * (-1 : K) ^ (k - m)) := by ring
      _ = (-1 : K) ^ k * (-1 : K) ^ m := by rw [h1, mul_comm]
  have h2_eq : ((2 : K)⁻¹) ^ (k - m) * ((2 : K)⁻¹) ^ m = (2 ^ k)⁻¹ := by
    rw [← pow_add, Nat.sub_add_cancel hmk, inv_pow]
  rw [Nat.choose_symm hmk]
  calc ((-1 : K) ^ k / (2 ^ k * (k.factorial : K))) *
        ((k.choose m : K) * (((-1 : K) ^ m * (j.descFactorial m : K) * (1 - x) ^ (j - m)) *
          (((d - j).descFactorial (k - m) : K) * (1 + x) ^ (d - j - (k - m)))))
      = ((k.choose m : K) / (k.factorial : K)) *
          (((-1 : K) ^ k * (-1 : K) ^ m) * (2 ^ k)⁻¹ *
            ((j.descFactorial m : K) * ((d - j).descFactorial (k - m) : K)) *
            ((1 - x) ^ (j - m) * (1 + x) ^ (d - j - (k - m)))) := by ring
    _ = ((j.descFactorial m : K) / (m.factorial : K) *
          (((d - j).descFactorial (k - m) : K) / ((k - m).factorial : K))) *
          ((-1 : K) ^ k * (-1 : K) ^ m * (2 ^ k)⁻¹ *
            ((1 - x) ^ (j - m) * (1 + x) ^ (d - j - (k - m)))) := by
          rw [hbin_div, mul_inv]
          ring
    _ = ((1 - x) ^ ((j : ℤ) - k)) * ((1 + x) ^ ((d : ℤ) - k - j)) *
          (((j.descFactorial m : K) / (m.factorial : K) *
            (((d - j).descFactorial (k - m) : K) / ((k - m).factorial : K))) *
            ((2 : K)⁻¹ * (x - 1)) ^ (k - m) * ((2 : K)⁻¹ * (x + 1)) ^ m) := by
          rw [show ((1 - x) ^ ((j : ℤ) - k)) * ((1 + x) ^ ((d : ℤ) - k - j)) *
              (((j.descFactorial m : K) / (m.factorial : K) *
                (((d - j).descFactorial (k - m) : K) / ((k - m).factorial : K))) *
                ((2 : K)⁻¹ * (x - 1)) ^ (k - m) * ((2 : K)⁻¹ * (x + 1)) ^ m) =
              ((j.descFactorial m : K) / (m.factorial : K) *
                (((d - j).descFactorial (k - m) : K) / ((k - m).factorial : K))) *
                (((1 - x) ^ ((j : ℤ) - k) * ((2 : K)⁻¹ * (x - 1)) ^ (k - m)) *
                  ((1 + x) ^ ((d : ℤ) - k - j) * ((2 : K)⁻¹ * (x + 1)) ^ m)) by ring,
            hpow1, hpow2,
            show ((j.descFactorial m : K) / (m.factorial : K) *
                (((d - j).descFactorial (k - m) : K) / ((k - m).factorial : K))) *
                ((((2 : K)⁻¹) ^ (k - m) * (-1 : K) ^ (k - m) * (1 - x) ^ (j - m)) *
                  (((2 : K)⁻¹) ^ m * (1 + x) ^ (d - j - (k - m)))) =
              ((j.descFactorial m : K) / (m.factorial : K) *
                (((d - j).descFactorial (k - m) : K) / ((k - m).factorial : K))) *
                ((-1 : K) ^ (k - m) * (((2 : K)⁻¹) ^ (k - m) * ((2 : K)⁻¹) ^ m) *
                  ((1 - x) ^ (j - m) * (1 + x) ^ (d - j - (k - m)))) by ring,
            hneg_eq, h2_eq]

private theorem iterate_derivative_comp_linear {K : Type*} [Field K]
    (P : K[X]) (a b : K) (k : ℕ) :
    Polynomial.derivative^[k] (P.comp (C a * X + C b)) =
      C (a ^ k) * (Polynomial.derivative^[k] P).comp (C a * X + C b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp, derivative_add,
      derivative_C_mul, derivative_X, mul_one, derivative_C, add_zero,
      Function.iterate_succ_apply', pow_succ, map_mul]
    ring

private theorem coeff_trig_bin_eq_jacobi {d j k : ℕ} (hj : j ≤ d) (hk : k ≤ d)
    {c s : ℂ} (hc : c ≠ 0) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) :
    ((C c * X - C s) ^ j * (C s * X + C c) ^ (d - j)).coeff k =
      (-1 : ℂ) ^ (k + j) * (s ^ ((j : ℤ) - k)) * (c ^ ((d : ℤ) - k - j)) *
        (Polynomial.jacobiPoly ℂ ((j : ℂ) - k) (((d : ℤ) - k - j : ℤ) : ℂ) k).eval
          (c ^ 2 - s ^ 2) := by
  let P : ℂ[X] := (C c * X - C s) ^ j * (C s * X + C c) ^ (d - j)
  let Q : ℂ[X] := (1 - X) ^ j * (1 + X) ^ (d - j)
  let A : ℂ[X] := C (2 * c * s) * X + C (c ^ 2 - s ^ 2)
  have h1A : (1 - X : ℂ[X]).comp A = C (-2 * s) * (C c * X - C s) := by
    have h1 : (1 : ℂ[X]) = C (c ^ 2 + s ^ 2) := by rw [hcs, map_one]
    simp only [A, sub_comp, one_comp, X_comp, map_sub, map_mul, map_neg, map_ofNat]
    rw [h1]
    simp only [map_add, map_pow]
    ring
  have h2A : (1 + X : ℂ[X]).comp A = C (2 * c) * (C s * X + C c) := by
    have h1 : (1 : ℂ[X]) = C (c ^ 2 + s ^ 2) := by rw [hcs, map_one]
    simp only [A, add_comp, one_comp, X_comp, map_sub, map_mul, map_ofNat]
    rw [h1]
    simp only [map_add, map_pow]
    ring
  have hQA : Q.comp A = C ((-2 * s) ^ j * (2 * c) ^ (d - j)) * P := by
    dsimp only [Q, P]
    rw [mul_comp, pow_comp, pow_comp, h1A, h2A, mul_pow, mul_pow, ← C_pow, ← C_pow, map_mul]
    ring
  have h2s : (-2 * s : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hs
  have h2c : (2 * c : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hc
  have hP_eq : P = C (((-2 * s) ^ j * (2 * c) ^ (d - j))⁻¹) * Q.comp A := by
    rw [hQA, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ h2s)
      (pow_ne_zero _ h2c)), map_one, one_mul]
  have hderivP : (Polynomial.derivative^[k] P).eval 0 =
      (((-2 * s) ^ j * (2 * c) ^ (d - j))⁻¹) * (2 * c * s) ^ k *
        (Polynomial.derivative^[k] Q).eval (c ^ 2 - s ^ 2) := by
    rw [hP_eq, iterate_derivative_C_mul, iterate_derivative_comp_linear]
    simp
    ring
  have hx1 : (c ^ 2 - s ^ 2 : ℂ) ≠ 1 := by
    intro h
    have hs0 : 2 * s ^ 2 = 0 := by linear_combination hcs - h
    exact hs (sq_eq_zero_iff.mp (by linear_combination hs0 / 2))
  have hxm1 : (c ^ 2 - s ^ 2 : ℂ) ≠ -1 := by
    intro h
    have hc0 : 2 * c ^ 2 = 0 := by linear_combination hcs + h
    exact hc (sq_eq_zero_iff.mp (by linear_combination hc0 / 2))
  have hrod := jacobiPoly_rodrigues_eq d j k hj hx1 hxm1
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hQ_eval : (Polynomial.derivative^[k] Q).eval (c ^ 2 - s ^ 2) =
      (-1 : ℂ) ^ k * 2 ^ k * (k.factorial : ℂ) *
        ((1 - (c ^ 2 - s ^ 2)) ^ ((j : ℤ) - k)) *
        ((1 + (c ^ 2 - s ^ 2)) ^ ((d : ℤ) - k - j)) *
        (Polynomial.jacobiPoly ℂ ((j : ℂ) - k) (((d : ℤ) - k - j : ℤ) : ℂ) k).eval
          (c ^ 2 - s ^ 2) := by
    dsimp only [Q]
    calc (Polynomial.derivative^[k] ((1 - X) ^ j * (1 + X) ^ (d - j))).eval (c ^ 2 - s ^ 2)
        = ((-1 : ℂ) ^ k * 2 ^ k * (k.factorial : ℂ)) *
            (((-1 : ℂ) ^ k / (2 ^ k * (k.factorial : ℂ))) *
              (Polynomial.derivative^[k] ((1 - X) ^ j * (1 + X) ^ (d - j))).eval
                (c ^ 2 - s ^ 2)) := by
            rw [← mul_assoc]
            field_simp [hk_ne, pow_ne_zero k h2_ne]
            rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = _ := by rw [hrod]; ring
  have h1sub : 1 - (c ^ 2 - s ^ 2) = 2 * s ^ 2 := by linear_combination -hcs
  have h1add : 1 + (c ^ 2 - s ^ 2) = 2 * c ^ 2 := by linear_combination -hcs
  have hcoeffP : P.coeff k = (k.factorial : ℂ)⁻¹ * (Polynomial.derivative^[k] P).eval 0 := by
    rw [eval_zero_iterate_derivative, inv_mul_cancel_left₀ hk_ne]
  change P.coeff k = _
  rw [hcoeffP, hderivP, hQ_eval, h1sub, h1add]
  have hz_s : (2 * s ^ 2) ^ ((j : ℤ) - k) = (2 : ℂ) ^ ((j : ℤ) - k) * s ^ (2 * ((j : ℤ) - k)) := by
    rw [mul_zpow, ← zpow_natCast s 2, ← _root_.zpow_mul]
    norm_cast
  have hz_c : (2 * c ^ 2) ^ ((d : ℤ) - k - j) =
      (2 : ℂ) ^ ((d : ℤ) - k - j) * c ^ (2 * ((d : ℤ) - k - j)) := by
    rw [mul_zpow, ← zpow_natCast c 2, ← _root_.zpow_mul]
    norm_cast
  have hz_2s : (-2 * s) ^ j = (-1 : ℂ) ^ j * 2 ^ j * s ^ j := by
    rw [show (-2 * s : ℂ) = (-1) * 2 * s by ring, mul_pow, mul_pow]
  have hz_2c : (2 * c) ^ (d - j) = (2 : ℂ) ^ (d - j) * c ^ (d - j) := mul_pow 2 c (d - j)
  have hz_2cs : (2 * c * s) ^ k = (2 : ℂ) ^ k * c ^ k * s ^ k := by
    rw [mul_pow, mul_pow]
  rw [hz_s, hz_c, hz_2s, hz_2c, hz_2cs]
  have hpow2 : (2 : ℂ) ^ j * (2 : ℂ) ^ (d - j) = (2 : ℂ) ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have h2_cancel : ((2 : ℂ) ^ d)⁻¹ * (2 : ℂ) ^ k * (2 : ℂ) ^ k *
      (2 : ℂ) ^ ((j : ℤ) - k) * (2 : ℂ) ^ ((d : ℤ) - k - j) = 1 := by
    rw [← zpow_natCast (2 : ℂ) d, ← _root_.zpow_neg, ← zpow_natCast (2 : ℂ) k, ← zpow_add₀ h2_ne,
      ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne]
    convert zpow_zero (2 : ℂ) using 2
    ring
  have hs_cancel : (s ^ j)⁻¹ * s ^ k * s ^ (2 * ((j : ℤ) - k)) = s ^ ((j : ℤ) - k) := by
    rw [← zpow_natCast s j, ← _root_.zpow_neg, ← zpow_natCast s k, ← zpow_add₀ hs, ← zpow_add₀ hs]
    congr 1; ring
  have hc_cancel : (c ^ (d - j))⁻¹ * c ^ k * c ^ (2 * ((d : ℤ) - k - j)) =
      c ^ ((d : ℤ) - k - j) := by
    rw [← zpow_natCast c (d - j), ← _root_.zpow_neg, ← zpow_natCast c k, ← zpow_add₀ hc,
      ← zpow_add₀ hc, Nat.cast_sub hj]
    congr 1; ring
  have hneg1 : ((-1 : ℂ) ^ j)⁻¹ * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k + j) := by
    have hinv : ((-1 : ℂ) ^ j)⁻¹ = (-1 : ℂ) ^ j := by
      have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      exact inv_eq_of_mul_eq_one_left hsq
    rw [hinv, pow_add, mul_comm]
  calc (k.factorial : ℂ)⁻¹ *
        ((((-1 : ℂ) ^ j * 2 ^ j * s ^ j * (2 ^ (d - j) * c ^ (d - j)))⁻¹ *
            (2 ^ k * c ^ k * s ^ k)) *
          ((-1 : ℂ) ^ k * 2 ^ k * (k.factorial : ℂ) *
            ((2 : ℂ) ^ ((j : ℤ) - k) * s ^ (2 * ((j : ℤ) - k))) *
            ((2 : ℂ) ^ ((d : ℤ) - k - j) * c ^ (2 * ((d : ℤ) - k - j))) *
            (Polynomial.jacobiPoly ℂ ((j : ℂ) - k) (((d : ℤ) - k - j : ℤ) : ℂ) k).eval
              (c ^ 2 - s ^ 2)))
      = ((k.factorial : ℂ)⁻¹ * (k.factorial : ℂ)) *
          (((-1 : ℂ) ^ j)⁻¹ * (-1 : ℂ) ^ k) *
          ((((2 : ℂ) ^ j * (2 : ℂ) ^ (d - j))⁻¹ * (2 : ℂ) ^ k * (2 : ℂ) ^ k *
            (2 : ℂ) ^ ((j : ℤ) - k) * (2 : ℂ) ^ ((d : ℤ) - k - j))) *
          ((s ^ j)⁻¹ * s ^ k * s ^ (2 * ((j : ℤ) - k))) *
          ((c ^ (d - j))⁻¹ * c ^ k * c ^ (2 * ((d : ℤ) - k - j))) *
          (Polynomial.jacobiPoly ℂ ((j : ℂ) - k) (((d : ℤ) - k - j : ℤ) : ℂ) k).eval
            (c ^ 2 - s ^ 2) := by
          simp only [mul_inv]; ring
    _ = _ := by
          rw [inv_mul_cancel₀ hk_ne, one_mul, hneg1, hpow2, h2_cancel, mul_one,
            hs_cancel, hc_cancel]

private theorem coeff_comp_C_mul_X_aux {K : Type*} [Field K] (Q : K[X]) (a : K) (k : ℕ) :
    (Q.comp (C a * X)).coeff k = Q.coeff k * a ^ k := by
  induction Q using Polynomial.induction_on' generalizing k with
  | add P R hp hr => simp [add_comp, hp, hr, add_mul]
  | monomial n r =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow,
      coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [Ne.symm hnk]

private theorem coeff_su2Euler_eq_trig_bin (d : ℕ) (k j : Fin (d + 1)) (θ₃ θ₂ θ₃' : ℝ) :
    ((C (su2Alpha (su2Euler θ₃ θ₂ θ₃')) * X - C (star (su2Beta (su2Euler θ₃ θ₂ θ₃')))) ^ (j : ℕ) *
      (C (su2Beta (su2Euler θ₃ θ₂ θ₃')) * X +
        C (star (su2Alpha (su2Euler θ₃ θ₂ θ₃')))) ^ (d - (j : ℕ))).coeff (k : ℕ) =
      Complex.exp (Complex.I * ((((k : ℂ) - (d : ℂ) / 2) * θ₃ +
        ((j : ℂ) - (d : ℂ) / 2) * θ₃'))) *
      ((C (Real.cos (θ₂ / 2) : ℂ) * X - C (Real.sin (θ₂ / 2) : ℂ)) ^ (j : ℕ) *
        (C (Real.sin (θ₂ / 2) : ℂ) * X +
          C (Real.cos (θ₂ / 2) : ℂ)) ^ (d - (j : ℕ))).coeff (k : ℕ) := by
  set e3 : ℂ := Complex.exp (Complex.I * θ₃)
  set em : ℂ := Complex.exp (-(Complex.I * ((θ₃ - θ₃') / 2)))
  set ep : ℂ := Complex.exp (-(Complex.I * ((θ₃ + θ₃') / 2)))
  set c : ℂ := (Real.cos (θ₂ / 2) : ℂ)
  set s : ℂ := (Real.sin (θ₂ / 2) : ℂ)
  have hstar_a : star (su2Alpha (su2Euler θ₃ θ₂ θ₃')) = ep * c := by
    rw [su2Alpha_su2Euler, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_I, map_div₀, map_ofNat]
    simp [ep, c, mul_comm]
  have hstar_b : star (su2Beta (su2Euler θ₃ θ₂ θ₃')) = em * s := by
    rw [su2Beta_su2Euler, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_I, map_div₀, map_ofNat]
    simp [em, s, mul_comm]
  have ha_eq : su2Alpha (su2Euler θ₃ θ₂ θ₃') = em * e3 * c := by
    rw [su2Alpha_su2Euler]
    congr 1
    rw [← Complex.exp_add]
    congr 1; ring
  have hb_eq : su2Beta (su2Euler θ₃ θ₂ θ₃') = ep * e3 * s := by
    rw [su2Beta_su2Euler]
    congr 1
    rw [← Complex.exp_add]
    congr 1; ring
  have hfac1 : C (su2Alpha (su2Euler θ₃ θ₂ θ₃')) * X - C (star (su2Beta (su2Euler θ₃ θ₂ θ₃'))) =
      C em * (C c * (C e3 * X) - C s) := by
    rw [ha_eq, hstar_b]; simp only [map_mul]; ring
  have hfac2 : C (su2Beta (su2Euler θ₃ θ₂ θ₃')) * X + C (star (su2Alpha (su2Euler θ₃ θ₂ θ₃'))) =
      C ep * (C s * (C e3 * X) + C c) := by
    rw [hb_eq, hstar_a]; simp only [map_mul]; ring
  let Q : ℂ[X] := (C c * X - C s) ^ (j : ℕ) * (C s * X + C c) ^ (d - (j : ℕ))
  have hpoly : (C (su2Alpha (su2Euler θ₃ θ₂ θ₃')) * X -
        C (star (su2Beta (su2Euler θ₃ θ₂ θ₃')))) ^ (j : ℕ) *
      (C (su2Beta (su2Euler θ₃ θ₂ θ₃')) * X +
        C (star (su2Alpha (su2Euler θ₃ θ₂ θ₃')))) ^ (d - (j : ℕ)) =
      C (em ^ (j : ℕ) * ep ^ (d - (j : ℕ))) * Q.comp (C e3 * X) := by
    rw [hfac1, hfac2, mul_pow, mul_pow, ← C_pow, ← C_pow]
    dsimp only [Q]
    rw [mul_comp, pow_comp, pow_comp, sub_comp, add_comp, mul_comp, mul_comp, C_comp, C_comp,
      X_comp]
    simp only [map_mul]
    ring
  rw [hpoly, coeff_C_mul, coeff_comp_C_mul_X_aux, mul_left_comm _ (Q.coeff (k : ℕ)) _,
    mul_comm (Q.coeff (k : ℕ)) _]
  congr 1
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hdj : ((d - (j : ℕ) : ℕ) : ℂ) = (d : ℂ) - (j : ℂ) :=
    Nat.cast_sub (Nat.lt_succ_iff.mp j.isLt)
  rw [hdj]
  ring

/-- **Exact Wigner D-matrix formula in terms of `Polynomial.jacobiPoly`** (`\label{MAT22}` repair):
for `sin(θ₂ / 2) ≠ 0` and `cos(θ₂ / 2) ≠ 0`, `spinMatrixEntry d (su2Euler θ₃ θ₂ θ₃') k j` equals
`(-1)^(k+j) √(k!(d-k)!/(j!(d-j)!)) exp(i((k-d/2)θ₃+(j-d/2)θ₃'))`
`* sin(θ₂/2)^(j-k) cos(θ₂/2)^(d-k-j) P_k^{(j-k, d-k-j)}(cos θ₂)`. -/
theorem spinMatrixEntry_su2Euler_eq_jacobiPoly (d : ℕ) (k j : Fin (d + 1))
    (θ₃ θ₂ θ₃' : ℝ) (hsin : Real.sin (θ₂ / 2) ≠ 0) (hcos : Real.cos (θ₂ / 2) ≠ 0) :
    spinMatrixEntry d (su2Euler θ₃ θ₂ θ₃') k j =
      (-1 : ℂ) ^ ((k : ℕ) + (j : ℕ)) *
        ((Real.sqrt ((((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℝ) /
          (((j : ℕ).factorial * (d - (j : ℕ)).factorial : ℕ) : ℝ)) : ℂ)) *
        Complex.exp (Complex.I * ((((k : ℂ) - (d : ℂ) / 2) * θ₃ +
          ((j : ℂ) - (d : ℂ) / 2) * θ₃'))) *
        ((Real.sin (θ₂ / 2) : ℂ) ^ ((j : ℤ) - (k : ℕ))) *
        ((Real.cos (θ₂ / 2) : ℂ) ^ ((d : ℤ) - (k : ℕ) - (j : ℕ))) *
        (Polynomial.jacobiPoly ℂ ((j : ℂ) - (k : ℂ))
          ((((d : ℤ) - (k : ℕ) - (j : ℕ) : ℤ) : ℂ)) (k : ℕ)).eval (Real.cos θ₂ : ℂ) := by
  rw [spinMatrixEntry_eq_coeff, coeff_su2Euler_eq_trig_bin]
  have hc : (Real.cos (θ₂ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hs : (Real.sin (θ₂ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hcs : (Real.cos (θ₂ / 2) : ℂ) ^ 2 + (Real.sin (θ₂ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ₂ / 2)
  rw [coeff_trig_bin_eq_jacobi (Nat.lt_succ_iff.mp j.isLt) (Nat.lt_succ_iff.mp k.isLt)
    hc hs hcs]
  have hcos2 : (Real.cos (θ₂ / 2) : ℂ) ^ 2 - (Real.sin (θ₂ / 2) : ℂ) ^ 2 = (Real.cos θ₂ : ℂ) := by
    have h := Real.cos_two_mul' (θ₂ / 2)
    rw [show 2 * (θ₂ / 2) = θ₂ by ring] at h
    exact_mod_cast h.symm
  have hsqrt : (Real.sqrt (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℝ) /
      Real.sqrt (((j : ℕ).factorial * (d - (j : ℕ)).factorial : ℕ) : ℝ) : ℂ) =
      ((Real.sqrt ((((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℝ) /
        (((j : ℕ).factorial * (d - (j : ℕ)).factorial : ℕ) : ℝ)) : ℂ)) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div]
  rw [hcos2, hsqrt]
  ring

/-- Boundary value of `spinMatrixEntry d (su2Euler θ₃ θ₂ θ₃') k j` at `θ₂ = 0` (diagonal). -/
theorem spinMatrixEntry_su2Euler_zero_theta2 (d : ℕ) (k j : Fin (d + 1)) (θ₃ θ₃' : ℝ) :
    spinMatrixEntry d (su2Euler θ₃ 0 θ₃') k j =
      if k = j then
        Complex.exp (Complex.I * (((k : ℂ) - (d : ℂ) / 2) * (θ₃ + θ₃')))
      else 0 := by
  rw [spinMatrixEntry_eq_coeff, coeff_su2Euler_eq_trig_bin]
  simp only [zero_div, Real.cos_zero, Complex.ofReal_one, one_mul, Real.sin_zero,
    Complex.ofReal_zero, map_zero, sub_zero, zero_mul, zero_add, map_one, one_pow, mul_one,
    coeff_X_pow]
  rcases eq_or_ne k j with rfl | hkj
  · simp only [↓reduceIte, mul_one]
    have hpos : (0 : ℝ) < (((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) : ℝ) := by positivity
    rw [div_self (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'), one_mul]
    congr 2; ring
  · have hkj' : (k : ℕ) ≠ (j : ℕ) := Fin.val_injective.ne hkj
    simp [hkj, hkj']

/-- Boundary value of `spinMatrixEntry d (su2Euler θ₃ θ₂ θ₃') k j` at `θ₂ = π` (anti-diagonal). -/
theorem spinMatrixEntry_su2Euler_pi_theta2 (d : ℕ) (k j : Fin (d + 1)) (θ₃ θ₃' : ℝ) :
    spinMatrixEntry d (su2Euler θ₃ Real.pi θ₃') k j =
      if (k : ℕ) + (j : ℕ) = d then
        (-1 : ℂ) ^ (j : ℕ) *
          Complex.exp (Complex.I * (((k : ℂ) - (d : ℂ) / 2) * (θ₃ - θ₃')))
      else 0 := by
  rw [spinMatrixEntry_eq_coeff, coeff_su2Euler_eq_trig_bin]
  simp only [Real.cos_pi_div_two, Complex.ofReal_zero, map_zero, Real.sin_pi_div_two,
    Complex.ofReal_one, map_one, one_mul]
  rw [show (0 * X - 1 : ℂ[X]) = C (-1 : ℂ) by simp,
    show (X + 0 : ℂ[X]) = X by simp, ← C_pow, coeff_C_mul, coeff_X_pow]
  rcases eq_or_ne ((k : ℕ) + (j : ℕ)) d with hkj | hkj
  · have hdk : d - (j : ℕ) = (k : ℕ) := by omega
    have hdk' : d - (k : ℕ) = (j : ℕ) := by omega
    have hfac : ((k : ℕ).factorial * (d - (k : ℕ)).factorial : ℕ) =
        ((j : ℕ).factorial * (d - (j : ℕ)).factorial : ℕ) := by
      rw [hdk, hdk', mul_comm]
    rw [hfac]
    have hpos : (0 : ℝ) < (((j : ℕ).factorial * (d - (j : ℕ)).factorial : ℕ) : ℝ) := by positivity
    rw [div_self (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'), one_mul]
    simp only [hkj, ↓reduceIte, hdk, mul_one]
    have hk_eq : (k : ℂ) - (d : ℂ) / 2 = -((j : ℂ) - (d : ℂ) / 2) := by
      have hcast : (k : ℂ) + (j : ℂ) = (d : ℂ) := by exact_mod_cast hkj
      linear_combination hcast
    rw [← mul_assoc, mul_comm _ ((-1 : ℂ) ^ (j : ℕ)), mul_assoc]
    congr 3
    linear_combination ((θ₃' : ℂ)) * hk_eq
  · have hne : d - (j : ℕ) ≠ (k : ℕ) := by have := j.isLt; omega
    simp [hkj, hne.symm]

/-! ### 7. Explicit discrepancy witnesses (`\label{INNERPRODUCT}` and `\label{MAT22}`) -/

/-- Discrepancy witness for `\label{INNERPRODUCT}` (`main.tex:463-466`):
1. Because `Ω = (2i dz ∧ dz̄) / (1 + z z̄)²` is already real with integral `4π`
   (`integral_cp1SymplecticDensity`), `(i / (2π)) ∫_ℂ (4n / (1 + ‖z‖²)²) = 2 i n` has nonzero
   imaginary part `2n` for every `n ≥ 1`.
2. Even with the true normalized real Fubini–Study density `OnePoint.fubiniStudyDensity`, the
   paper's combinatorial weight `(l+j)!(l-j)! / (2l)!` at `l = 1` (`d = 2`) and `ψ(z) = z² + 1`
   yields `2`, disagreeing with both the true Fubini–Study integral `2 / 3` and
   `spinInner 2 ψ ψ = 4`. -/
theorem erratum_innerproduct_formula :
    (∀ n : ℕ, 0 < n →
      (Complex.I / (2 * Real.pi)) *
        ((∫ z : ℂ, (n : ℝ) * (4 / (1 + ‖z‖ ^ 2) ^ 2) : ℝ) : ℂ) =
        2 * (n : ℂ) * Complex.I ∧
      ((Complex.I / (2 * Real.pi)) *
        ((∫ z : ℂ, (n : ℝ) * (4 / (1 + ‖z‖ ^ 2) ^ 2) : ℝ) : ℂ)).im ≠ 0) ∧
    (let ψ : SpinSpace 2 := ⟨X ^ 2 + 1, mem_degreeLT.mpr (by compute_degree!)⟩
     let paperFSInner : ℂ := ∑ k : Fin 3,
       ((((k : ℕ).factorial * (2 - (k : ℕ)).factorial : ℕ) : ℝ) /
           (Nat.factorial 2 : ℝ) : ℂ) *
         star (ψ.1.coeff k) * ψ.1.coeff k * ((∫ z : ℂ, OnePoint.fubiniStudyDensity z : ℝ) : ℂ)
     let trueFSIntegral : ℂ :=
       ∫ z : ℂ, star (ψ.1.eval z) * ψ.1.eval z * (((1 + ‖z‖ ^ 2) ^ 2 : ℝ)⁻¹ : ℂ) *
         (OnePoint.fubiniStudyDensity z : ℂ)
     paperFSInner = 2 ∧
       trueFSIntegral = (2 / 3 : ℂ) ∧
       spinInner 2 ψ ψ = 4 ∧
       paperFSInner ≠ trueFSIntegral ∧
       paperFSInner ≠ spinInner 2 ψ ψ) := by
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hint : (∫ z : ℂ, (n : ℝ) * (4 / (1 + ‖z‖ ^ 2) ^ 2)) = (n : ℝ) * (4 * Real.pi) := by
      rw [MeasureTheory.integral_const_mul, integral_cp1SymplecticDensity]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hval : (Complex.I / (2 * Real.pi)) *
        ((∫ z : ℂ, (n : ℝ) * (4 / (1 + ‖z‖ ^ 2) ^ 2) : ℝ) : ℂ) = 2 * (n : ℂ) * Complex.I := by
      rw [hint]
      push_cast
      field_simp
      ring
    refine ⟨hval, ?_⟩
    rw [hval]
    simp [hn.ne']
  · dsimp only
    set ψ : SpinSpace 2 := ⟨X ^ 2 + 1, mem_degreeLT.mpr (by compute_degree!)⟩
    have hc0 : ψ.1.coeff 0 = 1 := by simp [ψ, coeff_X_pow]
    have hc1 : ψ.1.coeff 1 = 0 := by simp [ψ, coeff_X_pow, coeff_one]
    have hc2 : ψ.1.coeff 2 = 1 := by simp [ψ, coeff_X_pow, coeff_one]
    have hpaper : (∑ k : Fin 3,
        ((((k : ℕ).factorial * (2 - (k : ℕ)).factorial : ℕ) : ℝ) / (Nat.factorial 2 : ℝ) : ℂ) *
          star (ψ.1.coeff k) * ψ.1.coeff k * ((∫ z : ℂ, OnePoint.fubiniStudyDensity z : ℝ) : ℂ)) =
        2 := by
      rw [OnePoint.integral_fubiniStudyDensity, Fin.sum_univ_three]
      simp [hc0, hc1, hc2]
      norm_num
    have hspin : spinInner 2 ψ ψ = 4 := by
      rw [spinInner_def, Fin.sum_univ_three]
      simp [hc0, hc1, hc2]
      norm_num
    have htrue : (∫ z : ℂ, star (ψ.1.eval z) * ψ.1.eval z * (((1 + ‖z‖ ^ 2) ^ 2 : ℝ)⁻¹ : ℂ) *
        (OnePoint.fubiniStudyDensity z : ℂ)) = (2 / 3 : ℂ) := by
      have hi := integral_fubiniStudy_spinInner 2 ψ ψ
      rw [hspin] at hi
      have h6 : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num
      rw [h6] at hi
      linear_combination hi / 6
    refine ⟨hpaper, htrue, hspin, ?_, ?_⟩
    · rw [hpaper, htrue]; norm_num
    · rw [hpaper, hspin]; norm_num

/-- Paper's stated formula `\label{MAT22}` (`main.tex:481-485`) at `l = 1 / 2` (`d = 1`, indices
`-1/2, +1/2`, where `-(k_paper + j_paper) = 1 - k - j`). -/
def paperMat22Half (k j : Fin 2) (θ₃ θ₂ θ₃' : ℝ) : ℂ :=
  ((-1 : ℂ) ^ (k : ℕ) / (Real.sqrt 2 : ℂ)) *
    ((Real.sqrt (((k : ℕ).factorial : ℝ) /
      (((1 - (k : ℕ)).factorial * (1 - (j : ℕ)).factorial * (j : ℕ).factorial : ℕ) : ℝ)) : ℂ)) *
    Complex.exp (Complex.I * (((j : ℂ) - 1 / 2) * θ₃ + ((k : ℂ) - 1 / 2) * θ₃')) *
    ((Real.sin (θ₂ / 2) : ℂ) ^ ((j : ℤ) - (k : ℕ))) *
    ((Real.cos (θ₂ / 2) : ℂ) ^ ((1 : ℤ) - (k : ℕ) - (j : ℕ))) *
    (Polynomial.jacobiPoly ℂ ((j : ℂ) - (k : ℂ))
      (-(((k : ℂ) - 1 / 2) + ((j : ℂ) - 1 / 2))) (k : ℕ)).eval (Real.cos θ₂ : ℂ)

theorem paperMat22Half_def (k j : Fin 2) (θ₃ θ₂ θ₃' : ℝ) :
    paperMat22Half k j θ₃ θ₂ θ₃' =
      ((-1 : ℂ) ^ (k : ℕ) / (Real.sqrt 2 : ℂ)) *
        ((Real.sqrt (((k : ℕ).factorial : ℝ) /
          (((1 - (k : ℕ)).factorial * (1 - (j : ℕ)).factorial * (j : ℕ).factorial : ℕ) : ℝ)) : ℂ)) *
        Complex.exp (Complex.I * (((j : ℂ) - 1 / 2) * θ₃ + ((k : ℂ) - 1 / 2) * θ₃')) *
        ((Real.sin (θ₂ / 2) : ℂ) ^ ((j : ℤ) - (k : ℕ))) *
        ((Real.cos (θ₂ / 2) : ℂ) ^ ((1 : ℤ) - (k : ℕ) - (j : ℕ))) *
        (Polynomial.jacobiPoly ℂ ((j : ℂ) - (k : ℂ))
          (-(((k : ℂ) - 1 / 2) + ((j : ℂ) - 1 / 2))) (k : ℕ)).eval (Real.cos θ₂ : ℂ) := (rfl)

/-- Discrepancy witness for `\label{MAT22}` (`main.tex:481-485`) at `l = 1 / 2` (`d = 1`):
1. At `(θ₃, θ₂, θ₃') = (0, π / 2, 0)`, the spurious `1 / 2^l = 1 / √2` prefactor makes row `0`
   have squared norm `‖U_{00}‖² + ‖U_{01}‖² = 1 / 2 ≠ 1` (not unitary), and
   `paperMat22Half 0 0 0 (π / 2) 0 = 1 / 2 ≠ 1 / √2 = spinMatrixEntry 1 (su2Euler 0 (π / 2) 0) 0 0`.
2. At `(θ₃, θ₂, θ₃') = (π, π / 2, 0)`, the swapped Euler phase `exp(i(j θ₃ + k θ₃'))` gives
   `paperMat22Half 1 0 π (π / 2) 0 = -(1 / 2) i` (negative imaginary part) whereas the true entry
   `spinMatrixEntry 1 (su2Euler π (π / 2) 0) 1 0 = (1 / √2) i` (positive imaginary part). -/
theorem erratum_mat22_formula :
    ‖paperMat22Half 0 0 0 (Real.pi / 2) 0‖ ^ 2 +
      ‖paperMat22Half 0 1 0 (Real.pi / 2) 0‖ ^ 2 = 1 / 2 ∧
    ‖paperMat22Half 0 0 0 (Real.pi / 2) 0‖ ^ 2 +
      ‖paperMat22Half 0 1 0 (Real.pi / 2) 0‖ ^ 2 ≠ 1 ∧
    paperMat22Half 0 0 0 (Real.pi / 2) 0 = 1 / 2 ∧
    spinMatrixEntry 1 (su2Euler 0 (Real.pi / 2) 0) 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) ∧
    paperMat22Half 0 0 0 (Real.pi / 2) 0 ≠ spinMatrixEntry 1 (su2Euler 0 (Real.pi / 2) 0) 0 0 ∧
    paperMat22Half 1 0 Real.pi (Real.pi / 2) 0 = -(1 / 2 : ℂ) * Complex.I ∧
    spinMatrixEntry 1 (su2Euler Real.pi (Real.pi / 2) 0) 1 0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I ∧
    paperMat22Half 1 0 Real.pi (Real.pi / 2) 0 ≠
      spinMatrixEntry 1 (su2Euler Real.pi (Real.pi / 2) 0) 1 0 := by
  have hpi4 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq2' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq, hsq2]
  have hsin : Real.sin ((Real.pi / 2) / 2) ≠ 0 := by
    rw [hpi4, Real.sin_pi_div_four]; positivity
  have hcos : Real.cos ((Real.pi / 2) / 2) ≠ 0 := by
    rw [hpi4, Real.cos_pi_div_four]; positivity
  have hp00 : paperMat22Half 0 0 0 (Real.pi / 2) 0 = 1 / 2 := by
    simp [paperMat22Half_def, hpi4, Real.cos_pi_div_four]
    field_simp
  have hp01 : paperMat22Half 0 1 0 (Real.pi / 2) 0 = 1 / 2 := by
    simp [paperMat22Half_def, hpi4, Real.sin_pi_div_four]
    field_simp
  have ht00 : spinMatrixEntry 1 (su2Euler 0 (Real.pi / 2) 0) 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [spinMatrixEntry_su2Euler_eq_jacobiPoly 1 0 0 0 (Real.pi / 2) 0 hsin hcos]
    simp [hpi4, Real.cos_pi_div_four]
    field_simp
    rw [hsq2']
  have hp10_pi : paperMat22Half 1 0 Real.pi (Real.pi / 2) 0 = -(1 / 2 : ℂ) * Complex.I := by
    have hexp : Complex.exp (-(Complex.I * (1 / 2 * (Real.pi : ℂ)))) = -Complex.I := by
      rw [show -(Complex.I * (1 / 2 * (Real.pi : ℂ))) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp
    rw [paperMat22Half_def]
    simp only [Fin.val_one, Fin.val_zero]
    rw [Polynomial.jacobiPoly_one, hpi4, Real.sin_pi_div_four, Real.cos_pi_div_two]
    norm_num
    rw [hexp]
    field_simp
    rw [hsq2']
  have ht10_pi : spinMatrixEntry 1 (su2Euler Real.pi (Real.pi / 2) 0) 1 0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    have hexp : Complex.exp (Complex.I * (1 / 2 * (Real.pi : ℂ))) = Complex.I := by
      rw [show Complex.I * (1 / 2 * (Real.pi : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp
    rw [spinMatrixEntry_su2Euler_eq_jacobiPoly 1 1 0 Real.pi (Real.pi / 2) 0 hsin hcos]
    simp only [Fin.val_one, Fin.val_zero]
    rw [Polynomial.jacobiPoly_one, hpi4, Real.sin_pi_div_four, Real.cos_pi_div_two]
    norm_num
    rw [hexp]
    field_simp
  have hnorm_sum : ‖paperMat22Half 0 0 0 (Real.pi / 2) 0‖ ^ 2 +
      ‖paperMat22Half 0 1 0 (Real.pi / 2) 0‖ ^ 2 = 1 / 2 := by
    rw [hp00, hp01]
    norm_num
  refine ⟨hnorm_sum, by rw [hnorm_sum]; norm_num, hp00, ht00, ?_, hp10_pi, ht10_pi, ?_⟩
  · rw [hp00, ht00]
    intro h
    have hr := congrArg Complex.re h
    simp only [one_div, Complex.ofReal_re] at hr
    norm_num at hr
    have hsq : Real.sqrt 2 = 2 := by
      rw [← inv_inv (Real.sqrt 2), ← hr]
      norm_num
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [hp10_pi, ht10_pi]
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_im, mul_one, Complex.I_re, mul_zero,
      add_zero, Complex.ofReal_re, Complex.ofReal_im] at hi
    norm_num at hi
    have hpos1 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
    linarith

end

end Papers.arxiv_2504_16426
