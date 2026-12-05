module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2505_14947.CrystallineExpansion
public import Papers.arxiv_2505_14947.Defs
public import Papers.arxiv_2505_14947.UnweightedTraceFormula
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2505_14947.CrystallineBounds
import Papers.arxiv_2505_14947.WeightedTraceFormula

/-!
# Example 2.1: Crystalline Trace Formulas and Non-Abelian `2 × 2` Joint Witness

This module formalizes Example 2.1 of Tianhong Zhao,
*A finite dimensional trace formula* (`arXiv:2505.14947v1`), on top of `CrystallineExpansion`
and `CrystallineBounds`, together with an explicit non-abelian `2 × 2` unitary matrix family
certifying joint satisfiability of the trace formula hypotheses:

* unconditional compact-support and full `𝓢'(ℝ, ℂ)` crystalline trace formulas for any constant
  unitary matrices `S, A` and positive fundamental frequencies `ℓ r > 0`
  (`example_2_1_crystalline_trace_formula_hasCompactSupport`,
  `example_2_1_crystalline_trace_formula`), deriving both Fourier-trace summability and
  degree-`0` spectral weight growth from `CrystallineBounds`;
* an explicit non-abelian `2 × 2` crystalline witness `crystallineWitnessU` with frequencies
  `![1, 2]` and Pauli-X transition matrix `!![0, 1; 1, 0]` simultaneously satisfying all hypotheses
  of Theorem 2.2, Theorems 1.1 & 2.4, Theorem 1.2 & Corollary 2.5, and Example 2.1
  (`crystallineWitness_joint_trace_formulas`).

## Main declarations

* `Papers.«arxiv-2505.14947».example_2_1_crystalline_trace_formula_hasCompactSupport`
* `Papers.«arxiv-2505.14947».example_2_1_crystalline_trace_formula`
* `Papers.«arxiv-2505.14947».crystallineWitnessL`
* `Papers.«arxiv-2505.14947».crystallineWitnessS`
* `Papers.«arxiv-2505.14947».crystallineWitnessU`
* `Papers.«arxiv-2505.14947».crystallineWitnessU_noncomm`
* `Papers.«arxiv-2505.14947».unitaryGenerator_crystallineWitnessU_posDef`
* `Papers.«arxiv-2505.14947».hasSimpleUnitZeros_crystallineWitnessU`
* `Papers.«arxiv-2505.14947».summable_weightedTraceDist_crystallineWitness`
* `Papers.«arxiv-2505.14947».crystallineWitness_polyGrowth`
* `Papers.«arxiv-2505.14947».crystallineWitness_joint_trace_formulas`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  Section 2, Example 2.1 (lines 209–222), together with Theorems 1.1, 1.2, 2.2, 2.4, and
  Corollary 2.5 (lines 99–107, 140–208).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real SchwartzMap Set Topology
open scoped ComplexOrder ContDiff FourierTransform InnerProductSpace Matrix

namespace Papers.arxiv_2505_14947

/-! ### Part 1: Example 2.1 Crystalline Trace Formulas -/

section CrystallineTraceFormulas

/-- Compact-support trace formula for the crystalline unitary family (`Example 2.1`) when all
fundamental frequencies `ℓ r` are strictly positive (`hℓ`). -/
theorem example_2_1_crystalline_trace_formula_hasCompactSupport
    {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ : n → ℝ} (hℓ : ∀ r : n, 0 < ℓ r) {S A : Matrix n n ℂ}
    (hS : S ∈ Matrix.unitaryGroup n ℂ) (hA : A ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros (crystallineUnitary ℓ S))
    {g : 𝓢(ℝ, ℂ)} (hg_supp : HasCompactSupport (g : ℝ → ℂ))
    {a b : ℝ} (hab : a < b) (htsupp : tsupport (g : ℝ → ℂ) ⊆ Set.Ioo a b) :
    (1 / (2 * Real.pi : ℂ)) *
        ∑' m : ℤ, boundedFunToTemperedDist (fun k : ℝ ↦ ∑ ν ∈ crystallineIndexSet n m,
          crystallineCoeff S A m ν *
            Complex.exp (Complex.I * (k : ℂ) * ((∑ a : n, (ν a : ℝ) * ℓ a : ℝ) : ℂ))) g =
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
          (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple a b).toFinset,
        (fixedRayleigh (crystallineUnitary ℓ S k₀) A /
          (‖eigenvalueSpeed (crystallineUnitary ℓ S) k₀‖ : ℂ)) * g k₀ := by
  have hsum' : Summable fun m : ℤ ↦
      weightedTraceDist (crystallineUnitary ℓ S) (fun _ ↦ A) m g :=
    summable_crystalline_weightedTraceDist hℓ hS hA g
  have hform := weightedTraceFormula_hasCompactSupport (contDiff_crystallineUnitary ℓ S)
    (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple continuous_const
    (isUniformlyBoundedMatrix_of_mem_unitaryGroup (fun _ ↦ hA)) hg_supp hab htsupp hsum'
  simpa only [weightedTraceDist_crystallineUnitary_eq ℓ hS A] using hform

/-- Full `𝓢'(ℝ, ℂ)` trace formula for the crystalline unitary family (`Example 2.1`) when all
fundamental frequencies `ℓ r` are strictly positive (`hℓ`). Both Fourier-trace summability and
spectral point-mass summability are derived unconditionally from `hℓ` and `hS`/`hA`. -/
theorem example_2_1_crystalline_trace_formula
    {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ : n → ℝ} (hℓ : ∀ r : n, 0 < ℓ r) {S A : Matrix n n ℂ}
    (hS : S ∈ Matrix.unitaryGroup n ℂ) (hA : A ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros (crystallineUnitary ℓ S)) :
    ∃ T : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi : ℂ)) •
        boundedFunToTemperedDist (fun k : ℝ ↦ ∑ ν ∈ crystallineIndexSet n m,
          crystallineCoeff S A m ν *
            Complex.exp (Complex.I * (k : ℂ) * ((∑ a : n, (ν a : ℝ) * ℓ a : ℝ) : ℂ)))) T ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet (crystallineUnitary ℓ S) k₀ = 0} ↦
        (fixedRayleigh (crystallineUnitary ℓ S k₀.1) A /
          (‖eigenvalueSpeed (crystallineUnitary ℓ S) k₀.1‖ : ℂ)) •
            TemperedDistribution.delta k₀.1) T ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (1 / (2 * Real.pi : ℂ)) *
            ∑' m : ℤ, boundedFunToTemperedDist (fun k : ℝ ↦ ∑ ν ∈ crystallineIndexSet n m,
              crystallineCoeff S A m ν *
                Complex.exp (Complex.I * (k : ℂ) * ((∑ a : n, (ν a : ℝ) * ℓ a : ℝ) : ℂ))) g =
          ∑' k₀ : {k₀ : ℝ // spectralDet (crystallineUnitary ℓ S) k₀ = 0},
            (fixedRayleigh (crystallineUnitary ℓ S k₀.1) A /
              (‖eigenvalueSpeed (crystallineUnitary ℓ S) k₀.1‖ : ℂ)) * g k₀.1 := by
  have hsumL : ∀ g : 𝓢(ℝ, ℂ), Summable fun m : ℤ ↦
      weightedTraceDist (crystallineUnitary ℓ S) (fun _ ↦ A) m g :=
    summable_crystalline_weightedTraceDist hℓ hS hA
  obtain ⟨C, hC_nn, hC_bd⟩ := crystalline_polyGrowth_Icc hℓ hS hA hsimple
  have hpoly : ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ m : ℤ,
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
        (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
        ‖fixedRayleigh (crystallineUnitary ℓ S k₀) ((fun _ : ℝ ↦ A) k₀) /
          (‖eigenvalueSpeed (crystallineUnitary ℓ S) k₀‖ : ℂ)‖ ≤
          C * (1 + |(m : ℝ)|) ^ K :=
    ⟨C, 0, hC_nn, hC_bd⟩
  have hAsmooth : open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ (fun _ : ℝ ↦ A) := by
    open scoped Matrix.Norms.Elementwise in exact contDiff_const
  obtain ⟨-, T, hTL, hTR, hpt⟩ := theorem_2_4_weighted_trace_formula
    (contDiff_crystallineUnitary ℓ S) (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple
    hAsmooth (isUniformlyBoundedMatrix_of_mem_unitaryGroup fun _ ↦ hA) hsumL hpoly
  refine ⟨T, ?_, hTR, fun g ↦ ?_⟩
  · simpa only [weightedTraceDist_crystallineUnitary_eq ℓ hS A] using hTL
  · simpa only [weightedTraceDist_crystallineUnitary_eq ℓ hS A] using hpt g

end CrystallineTraceFormulas

/-! ### Part 2: Non-Abelian `2 × 2` Crystalline Joint Witness -/

section CrystallineWitness

/-- Positive frequencies `![1, 2]` for the `2 × 2` non-abelian crystalline witness. -/
def crystallineWitnessL : Fin 2 → ℝ := ![1, 2]

theorem crystallineWitnessL_def : crystallineWitnessL = ![1, 2] := by rfl

@[simp]
theorem crystallineWitnessL_zero : crystallineWitnessL 0 = 1 := by rfl

@[simp]
theorem crystallineWitnessL_one : crystallineWitnessL 1 = 2 := by rfl

/-- Pauli-X permutation matrix `!![0, 1; 1, 0]` for the `2 × 2` crystalline witness. -/
def crystallineWitnessS : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem crystallineWitnessS_def : crystallineWitnessS = !![0, 1; 1, 0] := by rfl

@[simp]
theorem crystallineWitnessS_apply (i j : Fin 2) :
    crystallineWitnessS i j = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := by rfl

/-- The non-abelian `2 × 2` crystalline unitary curve `U(k) = diag(e^{ik}, e^{2ik}) S`. -/
def crystallineWitnessU : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
  crystallineUnitary crystallineWitnessL crystallineWitnessS

theorem crystallineWitnessU_def :
    crystallineWitnessU = crystallineUnitary crystallineWitnessL crystallineWitnessS := by rfl

@[simp]
theorem crystallineWitnessU_apply (k : ℝ) (i j : Fin 2) :
    crystallineWitnessU k i j =
      if i = 0 then (if j = 0 then 0 else Complex.exp (Complex.I * (k : ℂ)))
      else (if j = 0 then Complex.exp (2 * Complex.I * (k : ℂ)) else 0) := by
  rw [crystallineWitnessU_def, crystallineUnitary_def, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [crystallineDiag_apply, crystallineWitnessL_zero, crystallineWitnessL_one,
      mul_comm, mul_left_comm, mul_assoc]

/-- The Pauli-X matrix `crystallineWitnessS` is unitary. -/
theorem crystallineWitnessS_mem_unitaryGroup :
    crystallineWitnessS ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- `crystallineWitnessU k` is unitary for every `k : ℝ`. -/
theorem crystallineWitnessU_mem_unitaryGroup (k : ℝ) :
    crystallineWitnessU k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  crystallineUnitary_mem_unitaryGroup crystallineWitnessL crystallineWitnessS_mem_unitaryGroup k

/-- `crystallineWitnessU` is `C^∞` smooth in the entrywise supremum norm. -/
theorem contDiff_crystallineWitnessU :
    open scoped Matrix.Norms.Elementwise in
    ContDiff ℝ ∞ crystallineWitnessU :=
  contDiff_crystallineUnitary crystallineWitnessL crystallineWitnessS

/-- The family `crystallineWitnessU` is genuinely non-abelian: `U(0)` and `U(π)` do not commute. -/
theorem crystallineWitnessU_noncomm :
    crystallineWitnessU 0 * crystallineWitnessU Real.pi ≠
      crystallineWitnessU Real.pi * crystallineWitnessU 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp only [crystallineWitnessU_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, zero_add] at h00
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h2pi : Complex.exp (2 * Complex.I * (Real.pi : ℂ)) = 1 := by
    rw [show 2 * Complex.I * (Real.pi : ℂ) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  rw [hpi, h2pi] at h00
  norm_num at h00

/-- `U(k)^2 = e^{3 i k} I_2` for every `k : ℝ`. -/
theorem crystallineWitnessU_sq (k : ℝ) :
    crystallineWitnessU k ^ 2 =
      Complex.exp (3 * Complex.I * (k : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add] <;> ring_nf

private lemma crystallineWitnessU_inv (k : ℝ) :
    (crystallineWitnessU k)⁻¹ =
      Complex.exp (-3 * Complex.I * (k : ℂ)) • crystallineWitnessU k := by
  rw [Matrix.inv_eq_right_inv
    (Unitary.mul_star_self_of_mem (crystallineWitnessU_mem_unitaryGroup k))]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.star_apply]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.star_apply,
      crystallineWitnessU_apply, one_ne_zero, ↓reduceIte, RCLike.star_def,
      ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      Matrix.smul_apply, smul_eq_mul]
    rw [← Complex.exp_add]
    congr 1; ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.star_apply,
      crystallineWitnessU_apply, one_ne_zero, ↓reduceIte, RCLike.star_def,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Matrix.smul_apply, smul_eq_mul]
    rw [← Complex.exp_add]
    congr 1; ring
  · simp [Matrix.star_apply]

private lemma crystallineWitnessU_pow_even (k : ℝ) (n : ℕ) :
    crystallineWitnessU k ^ (2 * n) =
      Complex.exp (3 * Complex.I * (n : ℂ) * (k : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, ih, crystallineWitnessU_sq,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

private lemma crystallineWitnessU_pow_odd (k : ℝ) (n : ℕ) :
    crystallineWitnessU k ^ (2 * n + 1) =
      Complex.exp (3 * Complex.I * (n : ℂ) * (k : ℂ)) • crystallineWitnessU k := by
  rw [pow_succ, crystallineWitnessU_pow_even, Matrix.smul_mul, one_mul]

/-- Explicit formula for all even and odd integer powers `U(k)^m` of the `2 × 2` witness. -/
theorem crystallineWitnessU_zpow (k : ℝ) (q : ℤ) :
    crystallineWitnessU k ^ (2 * q) =
        Complex.exp (3 * Complex.I * (q : ℂ) * (k : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      crystallineWitnessU k ^ (2 * q + 1) =
        Complex.exp (3 * Complex.I * (q : ℂ) * (k : ℂ)) • crystallineWitnessU k := by
  rcases Int.eq_nat_or_neg q with ⟨r, rfl | rfl⟩
  · rw [show 2 * (r : ℤ) + 1 = ((2 * r + 1 : ℕ) : ℤ) by push_cast; rfl,
      show 2 * (r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_natCast]
    exact ⟨crystallineWitnessU_pow_even k r, crystallineWitnessU_pow_odd k r⟩
  · have hinv_pow : ∀ m : ℕ,
        (crystallineWitnessU k)⁻¹ ^ m =
          Complex.exp (-3 * Complex.I * (m : ℂ) * (k : ℂ)) • (crystallineWitnessU k ^ m) := by
      intro m
      rw [crystallineWitnessU_inv, smul_pow, ← Complex.exp_nat_mul]
      congr 2
      ring
    cases r with
    | zero => simp
    | succ s =>
      have h1 : 2 * -((s + 1 : ℕ) : ℤ) = -((2 * (s + 1) : ℕ) : ℤ) := by push_cast; ring
      have h2 : 2 * -((s + 1 : ℕ) : ℤ) + 1 = -((2 * s + 1 : ℕ) : ℤ) := by push_cast; ring
      constructor
      · rw [h1, Matrix.zpow_neg_natCast, ← Matrix.inv_pow', hinv_pow,
          crystallineWitnessU_pow_even, smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
      · rw [h2, Matrix.zpow_neg_natCast, ← Matrix.inv_pow', hinv_pow,
          crystallineWitnessU_pow_odd, smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring

/-- The unitary generator of `crystallineWitnessU` is `diag(1, 2)` identically in `k`. -/
theorem unitaryGenerator_crystallineWitnessU_eq (k : ℝ) :
    unitaryGenerator crystallineWitnessU k =
      Matrix.diagonal (fun r ↦ (crystallineWitnessL r : ℂ)) :=
  unitaryGenerator_crystallineUnitary crystallineWitnessL crystallineWitnessS_mem_unitaryGroup k

/-- The unitary generator of `crystallineWitnessU` is positive definite at every `k : ℝ`. -/
theorem unitaryGenerator_crystallineWitnessU_posDef (k : ℝ) :
    (unitaryGenerator crystallineWitnessU k).PosDef := by
  rw [unitaryGenerator_crystallineWitnessU_eq]
  refine Matrix.PosDef.diagonal fun r ↦ ?_
  fin_cases r
  · exact Complex.zero_lt_real.mpr (by norm_num [crystallineWitnessL_zero])
  · exact Complex.zero_lt_real.mpr (by norm_num [crystallineWitnessL_one])

/-- The unitary generator of `crystallineWitnessU` is uniformly bounded. -/
theorem isUniformlyBoundedMatrix_unitaryGenerator_crystallineWitnessU :
    IsUniformlyBoundedMatrix (unitaryGenerator crystallineWitnessU) := by
  rw [isUniformlyBoundedMatrix_iff]
  refine ⟨2, fun k i j ↦ ?_⟩
  rw [unitaryGenerator_crystallineWitnessU_eq]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit spectral determinant `spectralDet crystallineWitnessU k = 1 - e^{3 i k}`. -/
theorem spectralDet_crystallineWitnessU_eq (k : ℝ) :
    spectralDet crystallineWitnessU k = 1 - Complex.exp (3 * Complex.I * (k : ℂ)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [spectralDet_def, Matrix.det_fin_two]
  simp [h01, h10, ← Complex.exp_add]
  ring_nf

/-- The real zeros of `spectralDet crystallineWitnessU` are precisely `2πm/3` for `m : ℤ`. -/
theorem spectralDet_crystallineWitnessU_eq_zero_iff (k₀ : ℝ) :
    spectralDet crystallineWitnessU k₀ = 0 ↔ ∃ m : ℤ, k₀ = 2 * Real.pi * (m : ℝ) / 3 := by
  rw [spectralDet_crystallineWitnessU_eq, sub_eq_zero, eq_comm, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp [mul_assoc, Complex.mul_im] at him
    linarith
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

private lemma hasDerivAt_spectralDet_crystallineWitnessU (k : ℝ) :
    HasDerivAt (spectralDet crystallineWitnessU)
      (-3 * Complex.I * Complex.exp (3 * Complex.I * (k : ℂ))) k := by
  rw [show spectralDet crystallineWitnessU =
      fun x : ℝ ↦ 1 - Complex.exp (3 * Complex.I * (x : ℂ)) from
    funext spectralDet_crystallineWitnessU_eq]
  have harg : HasDerivAt (fun x : ℝ ↦ 3 * Complex.I * (x : ℂ)) (3 * Complex.I) k := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := k)).const_mul (3 * Complex.I)
  exact ((hasDerivAt_const k (1 : ℂ)).fun_sub harg.cexp).congr_deriv (by ring)

/-- At every zero `k₀` of `spectralDet crystallineWitnessU`, the derivative equals `-3i ≠ 0`. -/
theorem deriv_spectralDet_crystallineWitnessU_eq_of_zero {k₀ : ℝ}
    (hk₀ : spectralDet crystallineWitnessU k₀ = 0) :
    deriv (spectralDet crystallineWitnessU) k₀ = -3 * Complex.I := by
  have hexp : Complex.exp (3 * Complex.I * (k₀ : ℂ)) = 1 := by
    rw [spectralDet_crystallineWitnessU_eq, sub_eq_zero] at hk₀
    exact hk₀.symm
  rw [(hasDerivAt_spectralDet_crystallineWitnessU k₀).deriv, hexp, mul_one]

/-- `crystallineWitnessU` has only simple unit zeros (`HasSimpleUnitZeros`). -/
theorem hasSimpleUnitZeros_crystallineWitnessU :
    HasSimpleUnitZeros crystallineWitnessU := by
  rw [hasSimpleUnitZeros_iff]
  intro k₀ hk₀
  rw [deriv_spectralDet_crystallineWitnessU_eq_of_zero hk₀]
  simp

private def crystallineWitnessEigvec (k₀ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(1 / (Real.sqrt 2 : ℂ)),
    Complex.exp (-Complex.I * (k₀ : ℂ)) / (Real.sqrt 2 : ℂ)]

private lemma norm_crystallineWitnessEigvec (k₀ : ℝ) :
    ‖crystallineWitnessEigvec k₀‖ = 1 := by
  have hsq : ‖crystallineWitnessEigvec k₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, crystallineWitnessEigvec, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hexp_n : ‖Complex.exp (-Complex.I * (k₀ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (k₀ : ℂ) = ((-k₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp_n, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg (crystallineWitnessEigvec k₀)]

private lemma crystallineWitnessU_toEuclideanLin_eigvec {k₀ : ℝ}
    (hk₀ : spectralDet crystallineWitnessU k₀ = 0) :
    (crystallineWitnessU k₀).toEuclideanLin (crystallineWitnessEigvec k₀) =
      crystallineWitnessEigvec k₀ := by
  have hexp3 : Complex.exp (3 * Complex.I * (k₀ : ℂ)) = 1 := by
    rw [spectralDet_crystallineWitnessU_eq, sub_eq_zero] at hk₀
    exact hk₀.symm
  have hexp2 : Complex.exp (2 * Complex.I * (k₀ : ℂ)) = Complex.exp (-Complex.I * (k₀ : ℂ)) := by
    rw [show 2 * Complex.I * (k₀ : ℂ) = 3 * Complex.I * (k₀ : ℂ) + (-Complex.I * (k₀ : ℂ)) by ring,
      Complex.exp_add, hexp3, one_mul]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases i
  · dsimp [crystallineWitnessEigvec]
    simp only [crystallineWitnessU_apply, Fin.isValue, ↓reduceIte, h10, zero_mul, zero_add,
      div_eq_mul_inv]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  · dsimp [crystallineWitnessEigvec]
    simp [crystallineWitnessU_apply, hexp2, div_eq_mul_inv]

private lemma finrank_fixedSubspace_crystallineWitnessU {k₀ : ℝ}
    (hk₀ : spectralDet crystallineWitnessU k₀ = 0) :
    Module.finrank ℂ (fixedSubspace (crystallineWitnessU k₀)) = 1 := by
  have hdiff : open scoped Matrix.Norms.Elementwise in
      DifferentiableAt ℝ crystallineWitnessU k₀ := by
    open scoped Matrix.Norms.Elementwise in
    exact contDiff_crystallineWitnessU.differentiable (by simp) k₀
  exact finrank_fixedSubspace_eq_one_of_simple
    (isStarNormal_of_mem_unitary (crystallineWitnessU_mem_unitaryGroup k₀))
    hdiff hk₀ ((hasSimpleUnitZeros_iff _).mp hasSimpleUnitZeros_crystallineWitnessU k₀ hk₀)

private lemma inner_crystallineWitnessEigvec_apply (k₀ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⟪crystallineWitnessEigvec k₀, B.toEuclideanLin (crystallineWitnessEigvec k₀)⟫_ℂ =
      (B 0 0 + B 0 1 * Complex.exp (-Complex.I * (k₀ : ℂ)) +
        B 1 0 * Complex.exp (Complex.I * (k₀ : ℂ)) + B 1 1) / 2 := by
  have hsqrt2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hexp_mul : Complex.exp (-Complex.I * (k₀ : ℂ)) * Complex.exp (Complex.I * (k₀ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hconj_e :
      starRingEnd ℂ (Complex.exp (-Complex.I * (k₀ : ℂ)) / (Real.sqrt 2 : ℂ)) =
        Complex.exp (Complex.I * (k₀ : ℂ)) / (Real.sqrt 2 : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have hconj_0 : starRingEnd ℂ (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by
    rw [map_div₀, map_one, Complex.conj_ofReal]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two,
    ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  dsimp only [crystallineWitnessEigvec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hconj_e, hconj_0]
  simp only [div_eq_mul_inv, one_mul]
  calc
    (B 0 0 * (Real.sqrt 2 : ℂ)⁻¹ +
        B 0 1 * (Complex.exp (-Complex.I * (k₀ : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹)) *
          (Real.sqrt 2 : ℂ)⁻¹ +
        (B 1 0 * (Real.sqrt 2 : ℂ)⁻¹ +
          B 1 1 * (Complex.exp (-Complex.I * (k₀ : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹)) *
          (Complex.exp (Complex.I * (k₀ : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹)
      = (B 0 0 + B 0 1 * Complex.exp (-Complex.I * (k₀ : ℂ)) +
          B 1 0 * Complex.exp (Complex.I * (k₀ : ℂ)) +
          B 1 1 * (Complex.exp (-Complex.I * (k₀ : ℂ)) * Complex.exp (Complex.I * (k₀ : ℂ)))) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
    _ = _ := by rw [hexp_mul, hsqrt2]; ring

/-- Exact eigenvalue speed `(3/2) i` at every zero `k₀` of `spectralDet crystallineWitnessU`. -/
theorem eigenvalueSpeed_crystallineWitnessU_eq {k₀ : ℝ}
    (hk₀ : spectralDet crystallineWitnessU k₀ = 0) :
    eigenvalueSpeed crystallineWitnessU k₀ = (3 / 2 : ℂ) * Complex.I := by
  rw [eigenvalueSpeed_eq_inner_of_finrank_eq_one (finrank_fixedSubspace_crystallineWitnessU hk₀)
    (crystallineWitnessU_toEuclideanLin_eigvec hk₀) (norm_crystallineWitnessEigvec k₀),
    inner_deriv_eq_I_mul_inner_unitaryGenerator (crystallineWitnessU_mem_unitaryGroup k₀)
      (crystallineWitnessU_toEuclideanLin_eigvec hk₀),
    unitaryGenerator_crystallineWitnessU_eq, inner_crystallineWitnessEigvec_apply]
  simp [crystallineWitnessL_zero, crystallineWitnessL_one]
  ring

/-- Constant modulus `3 / 2` of the eigenvalue speed at every zero of `spectralDet`. -/
theorem norm_eigenvalueSpeed_crystallineWitnessU_eq {k₀ : ℝ}
    (hk₀ : spectralDet crystallineWitnessU k₀ = 0) :
    ‖eigenvalueSpeed crystallineWitnessU k₀‖ = 3 / 2 := by
  rw [eigenvalueSpeed_crystallineWitnessU_eq hk₀, norm_mul, Complex.norm_I, mul_one]
  norm_num

/-- Explicit Rayleigh expectation `fixedRayleigh (U k₀) S = cos k₀` at every zero `k₀`. -/
theorem fixedRayleigh_crystallineWitnessU_S_eq {k₀ : ℝ}
    (hk₀ : spectralDet crystallineWitnessU k₀ = 0) :
    fixedRayleigh (crystallineWitnessU k₀) crystallineWitnessS = (Real.cos k₀ : ℂ) := by
  rw [fixedRayleigh_eq_inner_of_finrank_eq_one (finrank_fixedSubspace_crystallineWitnessU hk₀)
    (crystallineWitnessU_toEuclideanLin_eigvec hk₀) (norm_crystallineWitnessEigvec k₀),
    inner_crystallineWitnessEigvec_apply]
  have hS00 : crystallineWitnessS 0 0 = 0 := by simp
  have hS01 : crystallineWitnessS 0 1 = 1 := by simp
  have hS10 : crystallineWitnessS 1 0 = 1 := by simp
  have hS11 : crystallineWitnessS 1 1 = 0 := by simp
  rw [hS00, hS01, hS10, hS11, Complex.ofReal_cos, Complex.cos]
  simp only [zero_add, add_zero, one_mul, mul_comm (k₀ : ℂ) Complex.I, neg_mul]
  ring

private lemma fourierInv_schwartz_div_two_pi (g : 𝓢(ℝ, ℂ)) (w : ℝ) :
    (𝓕⁻ g) (w / (2 * Real.pi)) =
      ∫ k : ℝ, Complex.exp (Complex.I * (w : ℂ) * (k : ℂ)) * g k := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma summable_fourier_linear (g : 𝓢(ℝ, ℂ)) (a b : ℝ) (ha : a ≠ 0) :
    Summable fun q : ℤ ↦
      ∫ k : ℝ, Complex.exp (Complex.I * ((a * (q : ℝ) + b : ℝ) : ℂ) * (k : ℂ)) * g k := by
  simp_rw [← fourierInv_schwartz_div_two_pi g]
  set F : 𝓢(ℝ, ℂ) := 𝓕⁻ g
  obtain ⟨C₀, _, hC₀⟩ := F.decay 0 0
  obtain ⟨C₂, _, hC₂⟩ := F.decay 2 0
  let N₀ : ℕ := Nat.ceil (2 * |b| / |a|) + 1
  let D : ℝ := C₂ * (4 * Real.pi / |a|) ^ 2
  have hD_nn : 0 ≤ D := by positivity
  let maj : ℤ → ℝ := fun q ↦
    D * (1 / (q : ℝ) ^ 2) + if q.natAbs < N₀ then C₀ else 0
  have hmaj_sum : Summable maj := by
    refine (((Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two).mul_left D).add ?_
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) fun q hq ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hq
    have hge : ¬ q.natAbs < N₀ := by omega
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hge
  refine Summable.of_norm_bounded hmaj_sum fun q ↦ ?_
  by_cases hq : q.natAbs < N₀
  · have h0 : ‖F ((a * (q : ℝ) + b) / (2 * Real.pi))‖ ≤ C₀ := by
      simpa using hC₀ ((a * (q : ℝ) + b) / (2 * Real.pi))
    have hnonneg : 0 ≤ D * (1 / (q : ℝ) ^ 2) := by positivity
    simp only [maj, hq, ↓reduceIte]
    linarith
  · have hge : (N₀ : ℝ) ≤ |(q : ℝ)| := by
      have h2 : (N₀ : ℝ) ≤ (q.natAbs : ℝ) := by exact_mod_cast not_lt.mp hq
      simpa [Nat.cast_natAbs, Int.cast_abs] using h2
    have hq_ne : (q : ℝ) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hge
      have : (0 : ℝ) < N₀ := by positivity
      linarith
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    have hb_le : |b| ≤ (|a| / 2) * |(q : ℝ)| := by
      have hceil : 2 * |b| / |a| ≤ (N₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hmul := (div_le_iff₀ ha_pos).mp (hceil.trans hge)
      linarith
    have hlin : (|a| / 2) * |(q : ℝ)| ≤ |a * (q : ℝ) + b| := by
      have htri := abs_sub_abs_le_abs_sub (a * (q : ℝ)) (-b)
      rw [sub_neg_eq_add, abs_neg, abs_mul] at htri
      linarith
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hx_ge : (|a| / (4 * Real.pi)) * |(q : ℝ)| ≤ |(a * (q : ℝ) + b) / (2 * Real.pi)| := by
      rw [abs_div, abs_of_pos hpi_pos, le_div_iff₀ hpi_pos]
      have hpi_eq : (|a| / (4 * Real.pi)) * |(q : ℝ)| * (2 * Real.pi) =
          (|a| / 2) * |(q : ℝ)| := by
        field_simp [Real.pi_ne_zero]
        ring
      linarith
    have hx_sq : (|a| / (4 * Real.pi)) ^ 2 * (q : ℝ) ^ 2 ≤
        ((a * (q : ℝ) + b) / (2 * Real.pi)) ^ 2 := by
      simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) hx_ge 2
    have hdec : ‖(a * (q : ℝ) + b) / (2 * Real.pi)‖ ^ 2 *
        ‖F ((a * (q : ℝ) + b) / (2 * Real.pi))‖ ≤ C₂ := by
      simpa using hC₂ ((a * (q : ℝ) + b) / (2 * Real.pi))
    rw [Real.norm_eq_abs, sq_abs] at hdec
    have hpos_lhs : 0 < (|a| / (4 * Real.pi)) ^ 2 * (q : ℝ) ^ 2 := by positivity
    have hbound1 : (|a| / (4 * Real.pi)) ^ 2 * (q : ℝ) ^ 2 *
        ‖F ((a * (q : ℝ) + b) / (2 * Real.pi))‖ ≤ C₂ :=
      (mul_le_mul_of_nonneg_right hx_sq (norm_nonneg _)).trans hdec
    have hbound2 : ‖F ((a * (q : ℝ) + b) / (2 * Real.pi))‖ ≤ D * (1 / (q : ℝ) ^ 2) := by
      rw [← le_div_iff₀' hpos_lhs] at hbound1
      refine hbound1.trans_eq ?_
      dsimp only [D]
      field_simp [ha, Real.pi_ne_zero, hq_ne]
    simp only [maj, hq, ↓reduceIte, add_zero]
    exact hbound2

private lemma summable_int_iff_even_odd {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] {f : ℤ → E} :
    Summable f ↔ Summable (fun q : ℤ ↦ f (2 * q)) ∧ Summable (fun q : ℤ ↦ f (2 * q + 1)) := by
  classical
  constructor
  · intro hf
    exact ⟨hf.comp_injective (fun _ _ (h : 2 * _ = 2 * _) ↦ by omega),
      hf.comp_injective (fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega)⟩
  · rintro ⟨heven, hodd⟩
    let f₁ : ℤ → E := fun m ↦ if m % 2 = 0 then f m else 0
    let f₂ : ℤ → E := fun m ↦ if m % 2 = 0 then 0 else f m
    have hf₁ : Summable f₁ := by
      rw [← Function.Injective.summable_iff (g := fun q : ℤ ↦ 2 * q)
        (fun _ _ (h : 2 * _ = 2 * _) ↦ by omega)
        fun m hm ↦ ite_eq_right_iff.mpr fun h0 ↦
          (hm ⟨m / 2, show 2 * (m / 2) = m by omega⟩).elim]
      exact heven.congr fun q ↦ by
        have hmod : (2 * q) % 2 = 0 := by omega
        dsimp only [Function.comp_apply, f₁]
        symm
        rw [ite_eq_left_iff]
        intro hne
        exact (hne hmod).elim
    have hf₂ : Summable f₂ := by
      rw [← Function.Injective.summable_iff (g := fun q : ℤ ↦ 2 * q + 1)
        (fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega)
        fun m hm ↦ ite_eq_left_iff.mpr fun hne ↦
          (hm ⟨(m - 1) / 2, show 2 * ((m - 1) / 2) + 1 = m by omega⟩).elim]
      exact hodd.congr fun q ↦ by
        have hmod : (2 * q + 1) % 2 ≠ 0 := by omega
        dsimp only [Function.comp_apply, f₂]
        symm
        rw [ite_eq_right_iff]
        intro heq
        exact (hmod heq).elim
    exact (hf₁.add hf₂).congr fun m ↦ by
      by_cases h : m % 2 = 0 <;>
        simp only [f₁, f₂, h, ↓reduceIte, add_zero, zero_add]

private lemma integrable_cexp_const_mul_schwartz (w : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun k : ℝ ↦ Complex.exp (Complex.I * (w : ℂ) * (k : ℂ)) * g k) volume := by
  refine (g.integrable (μ := volume)).mono ?_ (.of_forall fun k ↦ ?_)
  · exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul g.continuous).aestronglyMeasurable
  · rw [norm_mul, show Complex.I * (w : ℂ) * (k : ℂ) = ((w * k : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma continuous_deriv_crystallineWitnessU :
    Continuous (deriv crystallineWitnessU) := by
  have heq : deriv crystallineWitnessU =
      fun k ↦ Complex.I • (Matrix.diagonal (fun r ↦ (crystallineWitnessL r : ℂ)) *
        crystallineWitnessU k) := funext fun k ↦ by
    rw [deriv_eq_I_smul_unitaryGenerator_mul (crystallineWitnessU_mem_unitaryGroup k),
      unitaryGenerator_crystallineWitnessU_eq]
  rw [heq]
  have hUc : Continuous crystallineWitnessU := by
    open scoped Matrix.Norms.Elementwise in exact contDiff_crystallineWitnessU.continuous
  exact (continuous_const : Continuous fun _ : ℝ ↦ Complex.I).smul
    (continuous_const.matrix_mul hUc)

private lemma isUniformlyBoundedMatrix_deriv_crystallineWitnessU :
    IsUniformlyBoundedMatrix (deriv crystallineWitnessU) := by
  rw [isUniformlyBoundedMatrix_iff]
  refine ⟨2, fun k i j ↦ ?_⟩
  rw [deriv_eq_I_smul_unitaryGenerator_mul (crystallineWitnessU_mem_unitaryGroup k),
    unitaryGenerator_crystallineWitnessU_eq, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  have hn1 : ‖Complex.exp (Complex.I * (k : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hn2 : ‖Complex.exp (2 * Complex.I * (k : ℂ))‖ = 1 := by
    rw [show 2 * Complex.I * (k : ℂ) = ((2 * k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  fin_cases i <;> fin_cases j <;>
    simp [crystallineWitnessL_zero, crystallineWitnessL_one, hn1, hn2]

/-- Schwartz Fourier-trace summability for `crystallineWitnessU` with `A = 1`, `A = S`, and
`A = deriv U`. -/
theorem summable_weightedTraceDist_crystallineWitness (g : 𝓢(ℝ, ℂ)) :
    Summable (fun m : ℤ ↦ weightedTraceDist crystallineWitnessU (fun _ ↦ 1) m g) ∧
    Summable (fun m : ℤ ↦
      weightedTraceDist crystallineWitnessU (fun _ ↦ crystallineWitnessS) m g) ∧
    Summable (fun m : ℤ ↦
      weightedTraceDist crystallineWitnessU (deriv crystallineWitnessU) m g) := by
  have hUc : Continuous crystallineWitnessU := by
    open scoped Matrix.Norms.Elementwise in exact contDiff_crystallineWitnessU.continuous
  have hU := crystallineWitnessU_mem_unitaryGroup
  have h1_bound : IsUniformlyBoundedMatrix (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    isUniformlyBoundedMatrix_of_mem_unitaryGroup fun _ ↦
      Submonoid.one_mem (Matrix.unitaryGroup (Fin 2) ℂ)
  have hS_bound : IsUniformlyBoundedMatrix (fun _ : ℝ ↦ crystallineWitnessS) :=
    isUniformlyBoundedMatrix_of_mem_unitaryGroup fun _ ↦ crystallineWitnessS_mem_unitaryGroup
  have hzero_dist : ∀ {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hAc : Continuous A)
      (hAb : IsUniformlyBoundedMatrix A) (m : ℤ),
      (∀ k : ℝ, (crystallineWitnessU k ^ m * A k).trace = 0) →
      weightedTraceDist crystallineWitnessU A m g = 0 := fun hAc hAb m htr ↦ by
    rw [weightedTraceDist_apply hUc hU hAc hAb m g]
    simp [htr]
  refine ⟨?_, ?_, ?_⟩
  · rw [summable_int_iff_even_odd]
    refine ⟨?_, ?_⟩
    · have hfn : (fun q : ℤ ↦ weightedTraceDist crystallineWitnessU (fun _ ↦ 1) (2 * q) g) =
          fun q : ℤ ↦ 2 * ∫ k : ℝ,
            Complex.exp (Complex.I * ((3 * (q : ℝ) + 0 : ℝ) : ℂ) * (k : ℂ)) * g k := by
        funext q
        rw [weightedTraceDist_apply hUc hU continuous_const h1_bound (2 * q) g,
          ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun k ↦ ?_)
        dsimp only
        rw [(crystallineWitnessU_zpow k q).1, mul_one, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin]
        simp only [smul_eq_mul, Nat.cast_ofNat]
        have hexp : Complex.exp (3 * Complex.I * (q : ℂ) * (k : ℂ)) =
            Complex.exp (Complex.I * ((3 * (q : ℝ) + 0 : ℝ) : ℂ) * (k : ℂ)) := by
          congr 1; push_cast; ring
        rw [hexp, mul_comm _ (2 : ℂ), mul_assoc]
      rw [hfn]
      exact (summable_fourier_linear g 3 0 (by norm_num)).mul_left 2
    · have h0 : (fun q : ℤ ↦ weightedTraceDist crystallineWitnessU (fun _ ↦ 1) (2 * q + 1) g) =
          0 := funext fun q ↦ hzero_dist continuous_const h1_bound (2 * q + 1) fun k ↦ by
        rw [(crystallineWitnessU_zpow k q).2, mul_one, Matrix.trace_smul, Matrix.trace,
          Fin.sum_univ_two]
        simp
      rw [h0]; exact summable_zero
  · rw [summable_int_iff_even_odd]
    refine ⟨?_, ?_⟩
    · have h0 : (fun q : ℤ ↦
          weightedTraceDist crystallineWitnessU (fun _ ↦ crystallineWitnessS) (2 * q) g) = 0 :=
        funext fun q ↦ hzero_dist continuous_const hS_bound (2 * q) fun k ↦ by
          rw [(crystallineWitnessU_zpow k q).1, Matrix.smul_mul, one_mul, Matrix.trace_smul,
            Matrix.trace, Fin.sum_univ_two]
          simp
      rw [h0]; exact summable_zero
    · have hfn : (fun q : ℤ ↦
          weightedTraceDist crystallineWitnessU (fun _ ↦ crystallineWitnessS) (2 * q + 1) g) =
          fun q : ℤ ↦
            (∫ k : ℝ, Complex.exp (Complex.I * ((3 * (q : ℝ) + 1 : ℝ) : ℂ) * (k : ℂ)) * g k) +
            (∫ k : ℝ, Complex.exp (Complex.I * ((3 * (q : ℝ) + 2 : ℝ) : ℂ) * (k : ℂ)) * g k) := by
        funext q
        rw [weightedTraceDist_apply hUc hU continuous_const hS_bound (2 * q + 1) g]
        have hi1 := integrable_cexp_const_mul_schwartz (3 * (q : ℝ) + 1) g
        have hi2 := integrable_cexp_const_mul_schwartz (3 * (q : ℝ) + 2) g
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae (.of_forall fun k ↦ ?_)
        have htr : (crystallineWitnessU k ^ (2 * q + 1) * crystallineWitnessS).trace =
            Complex.exp (Complex.I * ((3 * (q : ℝ) + 1 : ℝ) : ℂ) * (k : ℂ)) +
            Complex.exp (Complex.I * ((3 * (q : ℝ) + 2 : ℝ) : ℂ) * (k : ℂ)) := by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          rw [(crystallineWitnessU_zpow k q).2, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            Matrix.trace, Fin.sum_univ_two]
          simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
            crystallineWitnessU_apply, crystallineWitnessS_apply, Fin.isValue, ↓reduceIte,
            h10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, mul_zero,
            zero_add, add_zero, mul_one, mul_add]
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          · congr 1; push_cast; ring
          · congr 1; push_cast; ring
        dsimp only
        rw [htr, add_mul]
      rw [hfn]
      exact (summable_fourier_linear g 3 1 (by norm_num)).add
        (summable_fourier_linear g 3 2 (by norm_num))
  · rw [summable_int_iff_even_odd]
    refine ⟨?_, ?_⟩
    · have h0 : (fun q : ℤ ↦
          weightedTraceDist crystallineWitnessU (deriv crystallineWitnessU) (2 * q) g) = 0 :=
        funext fun q ↦ hzero_dist continuous_deriv_crystallineWitnessU
          isUniformlyBoundedMatrix_deriv_crystallineWitnessU (2 * q) fun k ↦ by
          rw [(crystallineWitnessU_zpow k q).1, deriv_eq_I_smul_unitaryGenerator_mul (hU k),
            unitaryGenerator_crystallineWitnessU_eq, Matrix.smul_mul, one_mul, Matrix.trace_smul,
            Matrix.trace_smul, Matrix.trace, Fin.sum_univ_two]
          simp [Matrix.diag_apply, Matrix.mul_apply]
      rw [h0]; exact summable_zero
    · have hfn : (fun q : ℤ ↦
          weightedTraceDist crystallineWitnessU (deriv crystallineWitnessU) (2 * q + 1) g) =
          fun q : ℤ ↦ (3 * Complex.I) * ∫ k : ℝ,
            Complex.exp (Complex.I * ((3 * (q : ℝ) + 3 : ℝ) : ℂ) * (k : ℂ)) * g k := by
        funext q
        rw [weightedTraceDist_apply hUc hU continuous_deriv_crystallineWitnessU
          isUniformlyBoundedMatrix_deriv_crystallineWitnessU (2 * q + 1) g, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun k ↦ ?_)
        have htr : (crystallineWitnessU k ^ (2 * q + 1) * deriv crystallineWitnessU k).trace =
            (3 * Complex.I) * Complex.exp (Complex.I * ((3 * (q : ℝ) + 3 : ℝ) : ℂ) * (k : ℂ)) := by
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          rw [(crystallineWitnessU_zpow k q).2, deriv_eq_I_smul_unitaryGenerator_mul (hU k),
            unitaryGenerator_crystallineWitnessU_eq, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.trace,
            Fin.sum_univ_two]
          simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
            crystallineWitnessU_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
            h01, h10, crystallineWitnessL_zero, crystallineWitnessL_one, zero_mul, mul_zero,
            zero_add, add_zero]
          push_cast
          simp only [one_mul]
          have h12 : Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (2 * Complex.I * (k : ℂ)) =
              Complex.exp (3 * Complex.I * (k : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
          have h21 : Complex.exp (2 * Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) =
              Complex.exp (3 * Complex.I * (k : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
          have hsum3 :
              Complex.exp (Complex.I * (k : ℂ)) * (2 * Complex.exp (2 * Complex.I * (k : ℂ))) +
                Complex.exp (2 * Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) =
                3 * Complex.exp (3 * Complex.I * (k : ℂ)) := by
            calc _ =
                2 * (Complex.exp (Complex.I * (k : ℂ)) *
                  Complex.exp (2 * Complex.I * (k : ℂ))) +
                  Complex.exp (2 * Complex.I * (k : ℂ)) *
                    Complex.exp (Complex.I * (k : ℂ)) := by ring
              _ = 3 * Complex.exp (3 * Complex.I * (k : ℂ)) := by rw [h12, h21]; ring
          rw [hsum3]
          calc
            Complex.exp (3 * Complex.I * (q : ℂ) * (k : ℂ)) *
                (Complex.I * (3 * Complex.exp (3 * Complex.I * (k : ℂ))))
              = (3 * Complex.I) *
                  (Complex.exp (3 * Complex.I * (q : ℂ) * (k : ℂ)) *
                    Complex.exp (3 * Complex.I * (k : ℂ))) := by ring
            _ = (3 * Complex.I) *
                  Complex.exp (Complex.I * (3 * (q : ℂ) + 3) * (k : ℂ)) := by
                rw [← Complex.exp_add]
                congr 2; ring
        dsimp only
        rw [htr, mul_assoc]
      rw [hfn]
      exact (summable_fourier_linear g 3 3 (by norm_num)).mul_left (3 * Complex.I)

/-- At most one zero of `spectralDet crystallineWitnessU` lies in any unit interval
`[m - 1/2, m + 1/2]`. -/
theorem card_zeros_Icc_crystallineWitnessU_le_one (m : ℤ) :
    (finite_zeros_Icc_of_hasSimpleUnitZeros contDiff_crystallineWitnessU
      crystallineWitnessU_mem_unitaryGroup hasSimpleUnitZeros_crystallineWitnessU
      ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  rw [Set.Finite.mem_toFinset] at hk₁ hk₂
  obtain ⟨j₁, rfl⟩ := (spectralDet_crystallineWitnessU_eq_zero_iff k₁).mp hk₁.2
  obtain ⟨j₂, rfl⟩ := (spectralDet_crystallineWitnessU_eq_zero_iff k₂).mp hk₂.2
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hdiff : |(2 * Real.pi * (j₁ : ℝ) / 3) - (2 * Real.pi * (j₂ : ℝ) / 3)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hk₁.1.1, hk₁.1.2, hk₂.1.1, hk₂.1.2]
  have hmul : (2 * Real.pi / 3) * |((j₁ - j₂ : ℤ) : ℝ)| ≤ 1 := by
    rw [← abs_of_pos (show 0 < 2 * Real.pi / 3 by positivity), ← abs_mul]
    calc |(2 * Real.pi / 3) * ((j₁ - j₂ : ℤ) : ℝ)|
        = |(2 * Real.pi * (j₁ : ℝ) / 3) - (2 * Real.pi * (j₂ : ℝ) / 3)| := by
          congr 1; push_cast; ring
      _ ≤ 1 := hdiff
  by_contra hne
  have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
  have hj_ge : (1 : ℝ) ≤ |((j₁ - j₂ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj_ne)
  have h2pi3 : (2 : ℝ) < 2 * Real.pi / 3 := by linarith
  nlinarith

/-- Uniform polynomial-growth bound (degree `0`, constant `1`) for the `A = S` point-mass weights
on every unit interval `[m - 1/2, m + 1/2]`. -/
theorem crystallineWitness_polyGrowth (m : ℤ) :
    ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros contDiff_crystallineWitnessU
        crystallineWitnessU_mem_unitaryGroup hasSimpleUnitZeros_crystallineWitnessU
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
      ‖fixedRayleigh (crystallineWitnessU k₀) crystallineWitnessS /
        (‖eigenvalueSpeed crystallineWitnessU k₀‖ : ℂ)‖ ≤
      (1 : ℝ) * (1 + |(m : ℝ)|) ^ (0 : ℕ) := by
  have hterm : ∀ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros contDiff_crystallineWitnessU
      crystallineWitnessU_mem_unitaryGroup hasSimpleUnitZeros_crystallineWitnessU
      ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
      ‖fixedRayleigh (crystallineWitnessU k₀) crystallineWitnessS /
        (‖eigenvalueSpeed crystallineWitnessU k₀‖ : ℂ)‖ ≤ 1 := fun k₀ hk₀ ↦ by
    have hk₀_det : spectralDet crystallineWitnessU k₀ = 0 :=
      ((Set.Finite.mem_toFinset _).mp hk₀).2
    rw [norm_div, fixedRayleigh_crystallineWitnessU_S_eq hk₀_det, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      norm_eigenvalueSpeed_crystallineWitnessU_eq hk₀_det]
    have hcos : |Real.cos k₀| ≤ 1 := Real.abs_cos_le_one k₀
    linarith
  calc
    ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros contDiff_crystallineWitnessU
        crystallineWitnessU_mem_unitaryGroup hasSimpleUnitZeros_crystallineWitnessU
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
      ‖fixedRayleigh (crystallineWitnessU k₀) crystallineWitnessS /
        (‖eigenvalueSpeed crystallineWitnessU k₀‖ : ℂ)‖
      ≤ ∑ _k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros contDiff_crystallineWitnessU
          crystallineWitnessU_mem_unitaryGroup hasSimpleUnitZeros_crystallineWitnessU
          ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset, (1 : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((finite_zeros_Icc_of_hasSimpleUnitZeros contDiff_crystallineWitnessU
          crystallineWitnessU_mem_unitaryGroup hasSimpleUnitZeros_crystallineWitnessU
          ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast card_zeros_Icc_crystallineWitnessU_le_one m
    _ = (1 : ℝ) * (1 + |(m : ℝ)|) ^ (0 : ℕ) := by simp

/-- Joint certification that the non-abelian `2 × 2` crystalline matrix family
`crystallineWitnessU` satisfies all hypotheses and conclusions of Theorem 2.2 (unweighted),
Theorems 1.1 & 2.4 & Example 2.1 (`A = S`), and Theorem 1.2 & Corollary 2.5 (`A = deriv U`). -/
theorem crystallineWitness_joint_trace_formulas :
    (open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ crystallineWitnessU) ∧
    (∀ k : ℝ, crystallineWitnessU k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    (crystallineWitnessU 0 * crystallineWitnessU Real.pi ≠
      crystallineWitnessU Real.pi * crystallineWitnessU 0) ∧
    HasSimpleUnitZeros crystallineWitnessU ∧
    IsUniformlyBoundedMatrix (unitaryGenerator crystallineWitnessU) ∧
    (∀ k : ℝ, (unitaryGenerator crystallineWitnessU k).PosDef) ∧
    (∃ S₂ : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi : ℂ)) • traceDist crystallineWitnessU m) S₂ ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet crystallineWitnessU k₀ = 0} ↦
        (1 / (‖eigenvalueSpeed crystallineWitnessU k₀.1‖ : ℂ)) •
          TemperedDistribution.delta k₀.1) S₂ ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, traceDist crystallineWitnessU m g =
          ∑' k₀ : {k₀ : ℝ // spectralDet crystallineWitnessU k₀ = 0},
            (1 / (‖eigenvalueSpeed crystallineWitnessU k₀.1‖ : ℂ)) * g k₀.1) ∧
    (∃ T_S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi : ℂ)) •
        boundedFunToTemperedDist (fun k : ℝ ↦ ∑ ν ∈ crystallineIndexSet (Fin 2) m,
          crystallineCoeff crystallineWitnessS crystallineWitnessS m ν *
            Complex.exp (Complex.I * (k : ℂ) *
              ((∑ a : Fin 2, (ν a : ℝ) * crystallineWitnessL a : ℝ) : ℂ)))) T_S ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet crystallineWitnessU k₀ = 0} ↦
        (fixedRayleigh (crystallineWitnessU k₀.1) crystallineWitnessS /
          (‖eigenvalueSpeed crystallineWitnessU k₀.1‖ : ℂ)) •
            TemperedDistribution.delta k₀.1) T_S ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (1 / (2 * Real.pi : ℂ)) *
            ∑' m : ℤ, boundedFunToTemperedDist (fun k : ℝ ↦
              ∑ ν ∈ crystallineIndexSet (Fin 2) m,
                crystallineCoeff crystallineWitnessS crystallineWitnessS m ν *
                  Complex.exp (Complex.I * (k : ℂ) *
                    ((∑ a : Fin 2, (ν a : ℝ) * crystallineWitnessL a : ℝ) : ℂ))) g =
          ∑' k₀ : {k₀ : ℝ // spectralDet crystallineWitnessU k₀ = 0},
            (fixedRayleigh (crystallineWitnessU k₀.1) crystallineWitnessS /
              (‖eigenvalueSpeed crystallineWitnessU k₀.1‖ : ℂ)) * g k₀.1) ∧
    (∃ T_D : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi * Complex.I)) •
        weightedTraceDist crystallineWitnessU (deriv crystallineWitnessU) m) T_D ∧
      HasSum (fun k₀ : {k₀ : ℝ // spectralDet crystallineWitnessU k₀ = 0} ↦
        TemperedDistribution.delta k₀.1) T_D ∧
      ∀ g : 𝓢(ℝ, ℂ),
        (1 / (2 * Real.pi * Complex.I)) *
            ∑' m : ℤ, weightedTraceDist crystallineWitnessU (deriv crystallineWitnessU) m g =
          ∑' k₀ : {k₀ : ℝ // spectralDet crystallineWitnessU k₀ = 0}, g k₀.1) := by
  have hsum1 : ∀ g : 𝓢(ℝ, ℂ), Summable fun m : ℤ ↦ traceDist crystallineWitnessU m g := fun g ↦ by
    have h := (summable_weightedTraceDist_crystallineWitness g).1
    simpa only [traceDist_def, weightedTraceDist_def, mul_one] using h
  have hℓ_pos : ∀ r : Fin 2, 0 < crystallineWitnessL r := fun r ↦ by
    fin_cases r <;> norm_num
  have hsumD : ∀ g : 𝓢(ℝ, ℂ), Summable fun m : ℤ ↦
      weightedTraceDist crystallineWitnessU (deriv crystallineWitnessU) m g := fun g ↦
    (summable_weightedTraceDist_crystallineWitness g).2.2
  have h_pos_w : ∀ k₀ : ℝ, spectralDet crystallineWitnessU k₀ = 0 →
      0 ≤ (1 : ℝ) ∧
        (-Complex.I) * (fixedRayleigh (crystallineWitnessU k₀) (deriv crystallineWitnessU k₀) /
          (‖eigenvalueSpeed crystallineWitnessU k₀‖ : ℂ)) = ((1 : ℝ) : ℂ) := by
    intro k₀ hk₀
    refine ⟨zero_le_one, ?_⟩
    rw [← eigenvalueSpeed_def, norm_eigenvalueSpeed_crystallineWitnessU_eq hk₀,
      eigenvalueSpeed_crystallineWitnessU_eq hk₀]
    calc (-Complex.I) * ((3 / 2 : ℂ) * Complex.I / ((3 / 2 : ℝ) : ℂ))
        = (-Complex.I) * Complex.I := by norm_num
      _ = ((1 : ℝ) : ℂ) := by simp [Complex.I_mul_I]
  obtain ⟨-, T_D, hTD_L, hTD_R, hTD_pt⟩ :=
    traceFormula_of_nonneg_weight contDiff_crystallineWitnessU
      crystallineWitnessU_mem_unitaryGroup hasSimpleUnitZeros_crystallineWitnessU
      continuous_deriv_crystallineWitnessU isUniformlyBoundedMatrix_deriv_crystallineWitnessU
      (-Complex.I) (fun _ ↦ 1) h_pos_w hsumD
  have hc_eq : (-Complex.I) / (2 * Real.pi : ℂ) = 1 / (2 * Real.pi * Complex.I) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    simp
  refine ⟨contDiff_crystallineWitnessU, crystallineWitnessU_mem_unitaryGroup,
    crystallineWitnessU_noncomm, hasSimpleUnitZeros_crystallineWitnessU,
    isUniformlyBoundedMatrix_unitaryGenerator_crystallineWitnessU,
    unitaryGenerator_crystallineWitnessU_posDef,
    theorem_2_2_unweighted_trace_formula contDiff_crystallineWitnessU
      crystallineWitnessU_mem_unitaryGroup hasSimpleUnitZeros_crystallineWitnessU hsum1,
    example_2_1_crystalline_trace_formula hℓ_pos
      crystallineWitnessS_mem_unitaryGroup crystallineWitnessS_mem_unitaryGroup
      hasSimpleUnitZeros_crystallineWitnessU,
    ⟨T_D, ?_, ?_, ?_⟩⟩
  · simpa only [hc_eq] using hTD_L
  · simpa only [Complex.ofReal_one, one_smul] using hTD_R
  · intro g
    simpa only [hc_eq, Complex.ofReal_one, one_mul] using hTD_pt g

end CrystallineWitness

end Papers.arxiv_2505_14947

end

end
