/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florian Kogelbauer and Ilya Karlin, "A Note on Non-Hydrodynamic Solutions of Kinetic Systems",
arXiv:2508.17370 (staged 2025-10-21), https://arxiv.org/abs/2508.17370. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2508_17370.FourierTransform

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Inverse Fourier Synthesis of Smooth Real Band-Limited Grad and Euler Solutions

This module formalizes the inverse Bochner--Fourier synthesis of smooth, real-valued,
band-limited classical physical-space solutions of the 1D linear Grad and acoustic Euler PDEs
from frequency-space matrix-exponential flows (`arXiv:2508.17370`, Section 2 and Remark 3.1):

1. **Grad frequency flow and physical synthesis**: `gradFreqFlow`,
   `gradFreqFlow_isGradFreqODESolution`, `gradFreqFlow_conj_symm`, `gradSynthReal`,
   `isGradPDESolution_gradSynthReal`, `isGradPDESolution_gradSynthReal_of_memLp`,
   `isRealBandLimited_gradSynthReal`, `contDiff_gradSynthReal`,
   `mem_realSobolevFunctions_gradSynthReal`, and `integral_gradSynthReal_sq_eq`.
2. **Euler frequency flow, physical synthesis, and energy conservation**: `eulerFreqFlow`,
   `eulerFreqFlow_isEulerFreqODESolution`, `eulerFreqFlow_energy_eq`, `eulerSynthReal`,
   `isEulerPDESolution_eulerSynthReal`, `isEulerPDESolution_eulerSynthReal_of_memLp`,
   `isRealBandLimited_eulerSynthReal`, `contDiff_eulerSynthReal`,
   `mem_realSobolevFunctions_eulerSynthReal`, `integral_eulerSynthReal_sq_eq`,
   `integral_eulerSynthReal_energy_eq`, and `integral_eulerSynthReal_energy_conserved`.

## Main declarations

* `Papers.arxiv_2508_17370.gradFreqFlow`,
  `Papers.arxiv_2508_17370.gradFreqFlow_isGradFreqODESolution`,
  `Papers.arxiv_2508_17370.gradFreqFlow_conj_symm`, `Papers.arxiv_2508_17370.gradSynthReal`,
  `Papers.arxiv_2508_17370.isGradPDESolution_gradSynthReal`,
  `Papers.arxiv_2508_17370.isGradPDESolution_gradSynthReal_of_memLp`,
  `Papers.arxiv_2508_17370.isRealBandLimited_gradSynthReal`,
  `Papers.arxiv_2508_17370.contDiff_gradSynthReal`,
  `Papers.arxiv_2508_17370.mem_realSobolevFunctions_gradSynthReal`,
  `Papers.arxiv_2508_17370.integral_gradSynthReal_sq_eq`
* `Papers.arxiv_2508_17370.eulerFreqFlow`,
  `Papers.arxiv_2508_17370.eulerFreqFlow_isEulerFreqODESolution`,
  `Papers.arxiv_2508_17370.eulerFreqFlow_energy_eq`, `Papers.arxiv_2508_17370.eulerSynthReal`,
  `Papers.arxiv_2508_17370.isEulerPDESolution_eulerSynthReal`,
  `Papers.arxiv_2508_17370.isEulerPDESolution_eulerSynthReal_of_memLp`,
  `Papers.arxiv_2508_17370.isRealBandLimited_eulerSynthReal`,
  `Papers.arxiv_2508_17370.contDiff_eulerSynthReal`,
  `Papers.arxiv_2508_17370.mem_realSobolevFunctions_eulerSynthReal`,
  `Papers.arxiv_2508_17370.integral_eulerSynthReal_sq_eq`,
  `Papers.arxiv_2508_17370.integral_eulerSynthReal_energy_eq`,
  `Papers.arxiv_2508_17370.integral_eulerSynthReal_energy_conserved`

## Source correspondence

* `main.tex` (`arXiv:2508.17370`, staged 2025-10-21):
  - `\eqref{eqGrad}` ↔ `\eqref{eqGradk}` (lines 73--96): `gradSynthReal`,
    `isGradPDESolution_gradSynthReal`
  - Euler analogue synthesis and energy conservation (lines 255--265, 321): `eulerSynthReal`,
    `isEulerPDESolution_eulerSynthReal`, `integral_eulerSynthReal_energy_conserved`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex Matrix
open scoped Filter Topology InnerProductSpace

namespace Papers.arxiv_2508_17370

private lemma integrable_exp_mul_I_mul {g : ℝ → ℂ} (hg : Integrable g) (a : ℝ) :
    Integrable (fun k : ℝ ↦ Complex.exp ((k * a : ℂ) * Complex.I) * g k) := by
  have hcont : Continuous (fun k : ℝ ↦ Complex.exp (((k * a : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ ↦ Complex.exp ((k * a : ℂ) * Complex.I) * g k) volume := by
    have heq : (fun k : ℝ ↦ Complex.exp ((k * a : ℂ) * Complex.I) * g k) =
        fun k : ℝ ↦ Complex.exp (((k * a : ℝ) : ℂ) * Complex.I) * g k := by
      ext k; push_cast; rfl
    rw [heq]
    exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
  refine hg.norm.mono' hmeas (.of_forall fun k ↦ ?_)
  rw [norm_mul, show ((k : ℂ) * (a : ℂ)) * Complex.I = ((k * a : ℝ) : ℂ) * Complex.I by
    push_cast; rfl, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### 3. Generic Matrix-Exponential Flow and Inverse Fourier Synthesis Helpers -/

section MatrixExpHelpers

open scoped Matrix.Norms.L2Operator

private noncomputable def mulVecRightCLM {n : ℕ} (v : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun A ↦ A *ᵥ v
      map_add' := fun A B ↦ Matrix.add_mulVec A B v
      map_smul' := fun c A ↦ by
        ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
  f.toContinuousLinearMap

private lemma hasDerivAt_exp_smul_mulVec_complex {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v)
      ((A * NormedSpace.exp (t • A)) *ᵥ v) t := by
  have h1 := ((mulVecRightCLM v).hasFDerivAt.comp_hasDerivAt (t : ℂ)
    (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A (t : ℂ))).scomp t Complex.ofRealCLM.hasDerivAt
  simpa [Function.comp_def, mulVecRightCLM, Complex.coe_smul] using h1

private lemma map_conj_exp_smul_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    (NormedSpace.exp (t • A)).map (starRingEnd ℂ) =
      NormedSpace.exp (t • A.map (starRingEnd ℂ)) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  let φ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ := (starRingEnd ℂ).mapMatrix
  have hcont : Continuous φ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact Complex.continuous_conj.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_id))
  have hmap := NormedSpace.map_exp φ hcont (t • A)
  have hsmul : φ (t • A) = t • A.map (starRingEnd ℂ) := by
    ext i j
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
  simpa [φ, RingHom.mapMatrix_apply, hsmul] using hmap

private lemma continuous_gradMatrix (ε : ℝ) : Continuous (gradMatrix ε) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [gradMatrix_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
    fun_prop

private lemma continuous_eulerMatrix : Continuous eulerMatrix := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [eulerMatrix_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one] <;>
    fun_prop

private lemma l2_opNorm_mulVec_pi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ‖A *ᵥ v‖ ≤ Real.sqrt n * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have h1 : ‖(A *ᵥ v) i‖ ≤ ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin n))‖ :=
    PiLp.norm_apply_le (p := 2) (β := fun _ : Fin n ↦ ℂ) (WithLp.toLp 2 (A *ᵥ v)) i
  have h2 : ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin n))‖ ≤
      ‖A‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ :=
    Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have h3 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤ Real.sqrt n * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ j : Fin n, ‖v j‖ ^ 2
        ≤ ∑ _j : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg (v j)) (norm_le_pi_norm v j) 2
      _ = (n : ℝ) * ‖v‖ ^ 2 := by simp
  exact h1.trans (h2.trans (by
    rw [mul_comm (Real.sqrt n), mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg A)))

private lemma continuous_exp_smul_matrix {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hM : Continuous M) : Continuous (fun p : ℝ × ℝ ↦ NormedSpace.exp (p.1 • M p.2)) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (continuous_fst.smul (hM.comp continuous_snd))

private lemma exists_bound_exp_smul_mulVec {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hM : Continuous M) (R t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, |k| ≤ max R 0 → ∀ v : Fin n → ℂ,
      ‖NormedSpace.exp (t • M k) *ᵥ v‖ ≤ C * ‖v‖ := by
  let K : Set ℝ := Set.Icc (-max R 0) (max R 0)
  have hcont : Continuous (fun k : ℝ ↦ NormedSpace.exp (t • M k)) :=
    (continuous_exp_smul_matrix hM).comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -max R 0) (b := max R 0)).exists_bound_of_continuousOn
    hcont.continuousOn
  have h0_mem : (0 : ℝ) ∈ K := ⟨by linarith [le_max_right R 0], le_max_right R 0⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0_mem)
  refine ⟨Real.sqrt n * C, by positivity, fun k hk v ↦ ?_⟩
  calc ‖NormedSpace.exp (t • M k) *ᵥ v‖
      ≤ Real.sqrt n * ‖NormedSpace.exp (t • M k)‖ * ‖v‖ := l2_opNorm_mulVec_pi _ v
    _ ≤ Real.sqrt n * C * ‖v‖ := by gcongr; exact hC k (abs_le.mp hk)

private lemma exists_bound_mul_exp_smul_mulVec_loc {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hM : Continuous M) (R t₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1), ∀ k : ℝ, |k| ≤ max R 0 →
      ∀ v : Fin n → ℂ, ‖(M k * NormedSpace.exp (t • M k)) *ᵥ v‖ ≤ C * ‖v‖ := by
  let S : Set (ℝ × ℝ) := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (-max R 0) (max R 0)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ M p.2 * NormedSpace.exp (p.1 • M p.2)) :=
    (hM.comp continuous_snd).mul (continuous_exp_smul_matrix hM)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hcont.continuousOn
  have hmem0 : (t₀, (0 : ℝ)) ∈ S :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith [le_max_right R 0], le_max_right R 0⟩⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (t₀, 0) hmem0)
  refine ⟨Real.sqrt n * C, by positivity, fun t ht k hk v ↦ ?_⟩
  calc ‖(M k * NormedSpace.exp (t • M k)) *ᵥ v‖
      ≤ Real.sqrt n * ‖M k * NormedSpace.exp (t • M k)‖ * ‖v‖ := l2_opNorm_mulVec_pi _ v
    _ ≤ Real.sqrt n * C * ‖v‖ := by gcongr; exact hC (t, k) ⟨ht, abs_le.mp hk⟩

private lemma proj_aestronglyMeasurable {n : ℕ} {f : ℝ → Fin n → ℂ}
    (hf : AEStronglyMeasurable f volume) (i : Fin n) :
    AEStronglyMeasurable (fun k : ℝ ↦ f k i) volume :=
  (continuous_apply i).comp_aestronglyMeasurable hf

private lemma aestronglyMeasurable_matrix_mulVec {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : Continuous A) {y₀ : ℝ → Fin n → ℂ} (hy_meas : AEStronglyMeasurable y₀ volume) :
    AEStronglyMeasurable (fun k : ℝ ↦ A k *ᵥ y₀ k) volume := by
  rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]
  intro i
  refine (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n))
    fun j _ ↦ ?_).aemeasurable
  have hAij : Continuous (fun k : ℝ ↦ A k i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  exact hAij.aestronglyMeasurable.mul (proj_aestronglyMeasurable hy_meas j)

private lemma aestronglyMeasurable_exp_smul_mulVec {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hM : Continuous M) {y₀ : ℝ → Fin n → ℂ} (hy_meas : AEStronglyMeasurable y₀ volume) (t : ℝ) :
    AEStronglyMeasurable (fun k : ℝ ↦ NormedSpace.exp (t • M k) *ᵥ y₀ k) volume :=
  aestronglyMeasurable_matrix_mulVec
    ((continuous_exp_smul_matrix hM).comp (continuous_const.prodMk continuous_id)) hy_meas

private lemma integrable_matrixFlow_component {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hM : Continuous M) {R : ℝ} {y₀ : ℝ → Fin n → ℂ} (hy_int : Integrable y₀ volume)
    (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0) (i : Fin n) (t : ℝ) :
    Integrable (fun k : ℝ ↦ (NormedSpace.exp (t • M k) *ᵥ y₀ k) i) volume := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_exp_smul_mulVec hM R t
  have hmeas := proj_aestronglyMeasurable
    (aestronglyMeasurable_exp_smul_mulVec hM hy_int.aestronglyMeasurable t) i
  refine (hy_int.norm.const_mul C).mono' hmeas (.of_forall fun k ↦ ?_)
  by_cases hk : |k| ≤ max R 0
  · exact (norm_le_pi_norm _ i).trans (hC k hk (y₀ k))
  · have hlt : R < |k| := lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hk)
    rw [hy_supp k hlt, Matrix.mulVec_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC0 (norm_nonneg _)

private lemma integrable_mul_matrixFlow_component {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hM : Continuous M) {R : ℝ} {y₀ : ℝ → Fin n → ℂ} (hy_int : Integrable y₀ volume)
    (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0) (i : Fin n) (t : ℝ) :
    Integrable (fun k : ℝ ↦ (k : ℂ) * (NormedSpace.exp (t • M k) *ᵥ y₀ k) i) volume := by
  have hg_int := integrable_matrixFlow_component hM hy_int hy_supp i t
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ ↦ (k : ℂ) * (NormedSpace.exp (t • M k) *ᵥ y₀ k) i) volume :=
    Complex.continuous_ofReal.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
  refine (hg_int.norm.const_mul (max R 0)).mono' hmeas (.of_forall fun k ↦ ?_)
  by_cases hk : |k| ≤ max R 0
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  · have hlt : R < |k| := lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hk)
    simp [hy_supp k hlt]

private lemma memLp_two_matrixFlow_component {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hM : Continuous M) {R : ℝ} {y₀ : ℝ → Fin n → ℂ} (hy₂ : MemLp y₀ 2 volume)
    (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0) (i : Fin n) (t : ℝ) :
    MemLp (fun k : ℝ ↦ (NormedSpace.exp (t • M k) *ᵥ y₀ k) i) 2 volume := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_exp_smul_mulVec hM R t
  have hmeas := proj_aestronglyMeasurable
    (aestronglyMeasurable_exp_smul_mulVec hM hy₂.aestronglyMeasurable t) i
  have hdom : ∀ᵐ k : ℝ ∂volume, ‖(NormedSpace.exp (t • M k) *ᵥ y₀ k) i‖ ≤ ‖(C • y₀) k‖ := by
    refine .of_forall fun k ↦ ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC0]
    by_cases hk : |k| ≤ max R 0
    · exact (norm_le_pi_norm _ i).trans (hC k hk (y₀ k))
    · have hlt : R < |k| := lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hk)
      rw [hy_supp k hlt, Matrix.mulVec_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hC0 (norm_nonneg _)
  exact (hy₂.const_smul C).mono hmeas hdom

private lemma hasDerivAt_bochnerFourierInv_matrixFlow {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℂ} (hM : Continuous M)
    {R : ℝ} {y₀ : ℝ → Fin n → ℂ} (hy_int : Integrable y₀ volume)
    (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0) (i : Fin n) (t x : ℝ) :
    HasDerivAt
      (fun s ↦ (MeasureTheory.bochnerFourierInv
        (fun k ↦ (NormedSpace.exp (s • M k) *ᵥ y₀ k) i) x).re)
      (MeasureTheory.bochnerFourierInv
        (fun k ↦ (M k *ᵥ (NormedSpace.exp (t • M k) *ᵥ y₀ k)) i) x).re t := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_mul_exp_smul_mulVec_loc hM R t
  let F : ℝ → ℝ → ℂ := fun s k ↦
    Complex.exp ((k * x : ℂ) * Complex.I) * (NormedSpace.exp (s • M k) *ᵥ y₀ k) i
  let F' : ℝ → ℝ → ℂ := fun s k ↦
    Complex.exp ((k * x : ℂ) * Complex.I) * (M k *ᵥ (NormedSpace.exp (s • M k) *ᵥ y₀ k)) i
  have hflow_int : ∀ s : ℝ, Integrable (fun k : ℝ ↦ (NormedSpace.exp (s • M k) *ᵥ y₀ k) i) volume :=
    fun s ↦ integrable_matrixFlow_component hM hy_int hy_supp i s
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    .of_forall fun s ↦ (integrable_exp_mul_I_mul (hflow_int s) x).aestronglyMeasurable
  have hF_int : Integrable (F t) volume := integrable_exp_mul_I_mul (hflow_int t) x
  have hFt_int : Integrable
      (fun k : ℝ ↦ (M k *ᵥ (NormedSpace.exp (t • M k) *ᵥ y₀ k)) i) volume := by
    have hcont_mat : Continuous (fun k : ℝ ↦ M k * NormedSpace.exp (t • M k)) :=
      hM.mul ((continuous_exp_smul_matrix hM).comp (continuous_const.prodMk continuous_id))
    have hmeas_vec : AEStronglyMeasurable
        (fun k : ℝ ↦ M k *ᵥ (NormedSpace.exp (t • M k) *ᵥ y₀ k)) volume := by
      have heq : (fun k : ℝ ↦ M k *ᵥ (NormedSpace.exp (t • M k) *ᵥ y₀ k)) =
          fun k : ℝ ↦ (M k * NormedSpace.exp (t • M k)) *ᵥ y₀ k := by
        ext k; rw [Matrix.mulVec_mulVec]
      rw [heq]
      exact aestronglyMeasurable_matrix_mulVec hcont_mat hy_int.aestronglyMeasurable
    refine (hy_int.norm.const_mul C).mono' (proj_aestronglyMeasurable hmeas_vec i)
      (.of_forall fun k ↦ ?_)
    by_cases hk : |k| ≤ max R 0
    · rw [Matrix.mulVec_mulVec]
      exact (norm_le_pi_norm _ i).trans (hC t ⟨by linarith, by linarith⟩ k hk (y₀ k))
    · have hlt : R < |k| := lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hk)
      rw [hy_supp k hlt, Matrix.mulVec_zero, Matrix.mulVec_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hC0 (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    (integrable_exp_mul_I_mul hFt_int x).aestronglyMeasurable
  have hs_nhds : Set.Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hbound : ∀ᵐ k : ℝ ∂volume, ∀ s ∈ Set.Icc (t - 1) (t + 1), ‖F' s k‖ ≤ C * ‖y₀ k‖ := by
    refine .of_forall fun k s hs ↦ ?_
    dsimp only [F']
    rw [norm_mul, show (k * x : ℂ) * Complex.I = ((k * x : ℝ) : ℂ) * Complex.I by
      push_cast; rfl, Complex.norm_exp_ofReal_mul_I, one_mul]
    by_cases hk : |k| ≤ max R 0
    · rw [Matrix.mulVec_mulVec]
      exact (norm_le_pi_norm _ i).trans (hC s hs k hk (y₀ k))
    · have hlt : R < |k| := lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hk)
      rw [hy_supp k hlt, Matrix.mulVec_zero, Matrix.mulVec_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hC0 (norm_nonneg _)
  have hdiff : ∀ᵐ k : ℝ ∂volume, ∀ s ∈ Set.Icc (t - 1) (t + 1),
      HasDerivAt (F · k) (F' s k) s := by
    refine .of_forall fun k s _ ↦ ?_
    have hode : HasDerivAt (fun r ↦ NormedSpace.exp (r • M k) *ᵥ y₀ k)
        (M k *ᵥ (NormedSpace.exp (s • M k) *ᵥ y₀ k)) s := by
      simpa only [Matrix.mulVec_mulVec] using hasDerivAt_exp_smul_mulVec_complex (M k) (y₀ k) s
    let p_i : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) i
    exact (p_i.hasFDerivAt.comp_hasDerivAt s hode).const_mul _
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas hbound (hy_int.norm.const_mul C) hdiff).2
  have hfun : (fun s ↦ MeasureTheory.bochnerFourierInv
      (fun k ↦ (NormedSpace.exp (s • M k) *ᵥ y₀ k) i) x) =
      fun s ↦ ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) * ∫ k : ℝ, F s k :=
    funext fun s ↦ bochnerFourierInv_eq_integral _ x
  have hcderiv : HasDerivAt
      (fun s ↦ MeasureTheory.bochnerFourierInv
        (fun k ↦ (NormedSpace.exp (s • M k) *ᵥ y₀ k) i) x)
      (MeasureTheory.bochnerFourierInv
        (fun k ↦ (M k *ᵥ (NormedSpace.exp (t • M k) *ᵥ y₀ k)) i) x) t := by
    rw [hfun, bochnerFourierInv_eq_integral]
    exact hmain.const_mul (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcderiv

private lemma bochnerFourierInv_mul_I {g : ℝ → ℂ} (c : ℂ) (x : ℝ) :
    MeasureTheory.bochnerFourierInv (fun k ↦ c * g k) x =
      c * MeasureTheory.bochnerFourierInv g x := by
  rw [bochnerFourierInv_eq_integral, bochnerFourierInv_eq_integral,
    show (fun k : ℝ ↦ Complex.exp ((k * x : ℂ) * Complex.I) * (c * g k)) =
      fun k : ℝ ↦ c * (Complex.exp ((k * x : ℂ) * Complex.I) * g k) from funext fun k ↦ by ring,
    integral_const_mul]
  ring

private lemma bochnerFourierInv_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    MeasureTheory.bochnerFourierInv (fun k ↦ f k - g k) x =
      MeasureTheory.bochnerFourierInv f x - MeasureTheory.bochnerFourierInv g x := by
  rw [bochnerFourierInv_eq_integral, bochnerFourierInv_eq_integral, bochnerFourierInv_eq_integral,
    show (fun k : ℝ ↦ Complex.exp ((k * x : ℂ) * Complex.I) * (f k - g k)) =
      fun k : ℝ ↦ Complex.exp ((k * x : ℂ) * Complex.I) * f k -
        Complex.exp ((k * x : ℂ) * Complex.I) * g k from funext fun k ↦ by ring,
    integral_sub (integrable_exp_mul_I_mul hf x) (integrable_exp_mul_I_mul hg x)]
  ring

private lemma bochnerFourierInv_neg (f : ℝ → ℂ) (x : ℝ) :
    MeasureTheory.bochnerFourierInv (fun k ↦ -f k) x = -MeasureTheory.bochnerFourierInv f x := by
  rw [bochnerFourierInv_eq_integral, bochnerFourierInv_eq_integral,
    show (fun k : ℝ ↦ Complex.exp ((k * x : ℂ) * Complex.I) * -f k) =
      fun k : ℝ ↦ -(Complex.exp ((k * x : ℂ) * Complex.I) * f k) from funext fun k ↦ by ring,
    integral_neg]
  ring

end MatrixExpHelpers

/-! ### 4. Inverse Fourier Synthesis of Smooth Real Band-Limited Grad Solutions -/

section GradSynthesis

/-- Frequency-space flow `t ↦ exp (t • L_k) *ᵥ y₀(k)` of the linear Grad system. -/
def gradFreqFlow (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t k : ℝ) : Fin 3 → ℂ :=
  NormedSpace.exp (t • gradMatrix ε k) *ᵥ y₀ k

/-- Definitional formula for `gradFreqFlow`. -/
theorem gradFreqFlow_def (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t k : ℝ) :
    gradFreqFlow ε y₀ t k = NormedSpace.exp (t • gradMatrix ε k) *ᵥ y₀ k := rfl

/-- Componentwise evaluation of `gradFreqFlow`. -/
@[simp, grind =]
theorem gradFreqFlow_apply (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t k : ℝ) (i : Fin 3) :
    gradFreqFlow ε y₀ t k i = (NormedSpace.exp (t • gradMatrix ε k) *ᵥ y₀ k) i := rfl

/-- At `t = 0`, `gradFreqFlow` reduces to the initial profile `y₀`. -/
@[simp]
theorem gradFreqFlow_zero (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (k : ℝ) :
    gradFreqFlow ε y₀ 0 k = y₀ k := by
  rw [gradFreqFlow_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- For every wave number `k : ℝ`, `t ↦ gradFreqFlow ε y₀ t k` solves
`IsGradFreqODESolution ε k`. -/
theorem gradFreqFlow_isGradFreqODESolution (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (k : ℝ) :
    IsGradFreqODESolution ε k (fun t ↦ gradFreqFlow ε y₀ t k) := by
  rw [isGradFreqODESolution_def]
  intro t
  have hd := hasDerivAt_exp_smul_mulVec_complex (gradMatrix ε k) (y₀ k) t
  simpa only [gradFreqFlow_def, Matrix.mulVec_mulVec] using hd

/-- Hermitian reflection symmetry `y₀(-k) = \overline{y₀(k)}` is preserved by `gradFreqFlow`. -/
theorem gradFreqFlow_conj_symm {ε : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hconj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (t k : ℝ) (i : Fin 3) :
    gradFreqFlow ε y₀ t (-k) i = starRingEnd ℂ (gradFreqFlow ε y₀ t k i) := by
  rw [gradFreqFlow_apply, gradFreqFlow_apply, ← gradMatrix_map_conj ε k,
    ← map_conj_exp_smul_matrix (gradMatrix ε k) t]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hconj k, map_sum, map_mul]

/-- Compact support of `y₀` in `[-R, R]` is preserved by `gradFreqFlow`. -/
theorem gradFreqFlow_eq_zero_of_lt_abs {ε R : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0) {t k : ℝ} (hk : R < |k|) :
    gradFreqFlow ε y₀ t k = 0 := by
  rw [gradFreqFlow_def, hy_supp k hk, Matrix.mulVec_zero]

/-- Physical-space real field synthesized by inverse Bochner--Fourier transform from the
frequency-space Grad flow `gradFreqFlow ε y₀`. -/
def gradSynthReal (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (i : Fin 3) (t x : ℝ) : ℝ :=
  (MeasureTheory.bochnerFourierInv (fun k ↦ gradFreqFlow ε y₀ t k i) x).re

/-- Definitional formula for `gradSynthReal`. -/
theorem gradSynthReal_def (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (i : Fin 3) (t x : ℝ) :
    gradSynthReal ε y₀ i t x =
      (MeasureTheory.bochnerFourierInv (fun k ↦ gradFreqFlow ε y₀ t k i) x).re := rfl

/-- Evaluation formula for `gradSynthReal`. -/
@[simp, grind =]
theorem gradSynthReal_apply (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (i : Fin 3) (t x : ℝ) :
    gradSynthReal ε y₀ i t x =
      (MeasureTheory.bochnerFourierInv (fun k ↦ gradFreqFlow ε y₀ t k i) x).re := rfl

private lemma bochnerFourierInv_mul_gradFreqFlow_conj_symm {ε : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (i : Fin 3) (t : ℝ) :
    ∀ k : ℝ, (Complex.I * ((-k : ℝ) : ℂ)) * gradFreqFlow ε y₀ t (-k) i =
      starRingEnd ℂ ((Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ t k i) := by
  intro k
  rw [gradFreqFlow_conj_symm hy_conj t k i, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The synthesized real fields `(gradSynthReal ε y₀ 0, gradSynthReal ε y₀ 1, gradSynthReal ε y₀ 2)`
form a genuine classical physical-space solution `IsGradPDESolution ε` whenever `y₀` is
integrable, compactly supported in `[-R, R]`, and Hermitian-symmetric. -/
theorem isGradPDESolution_gradSynthReal {ε R : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy_int : Integrable y₀ volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i)) :
    IsGradPDESolution ε
      (gradSynthReal ε y₀ 0) (gradSynthReal ε y₀ 1) (gradSynthReal ε y₀ 2) := by
  rw [isGradPDESolution_def]
  intro t x
  have hflow_int : ∀ i s, Integrable (fun k : ℝ ↦ gradFreqFlow ε y₀ s k i) volume :=
    fun i s ↦ integrable_matrixFlow_component (continuous_gradMatrix ε) hy_int hy_supp i s
  have hkflow_int : ∀ i s, Integrable (fun k : ℝ ↦ (k : ℂ) * gradFreqFlow ε y₀ s k i) volume :=
    fun i s ↦ integrable_mul_matrixFlow_component (continuous_gradMatrix ε) hy_int hy_supp i s
  have hikflow_int : ∀ i s,
      Integrable (fun k : ℝ ↦ (Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ s k i) volume :=
    fun i s ↦ ((hkflow_int i s).const_mul Complex.I).congr (.of_forall fun k ↦ by ring)
  let px_c := MeasureTheory.bochnerFourierInv
    (fun k : ℝ ↦ (Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ t k 0) x
  let ux_c := MeasureTheory.bochnerFourierInv
    (fun k : ℝ ↦ (Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ t k 1) x
  let σx_c := MeasureTheory.bochnerFourierInv
    (fun k : ℝ ↦ (Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ t k 2) x
  have hpx_real : ((px_c.re : ℝ) : ℂ) = px_c :=
    ofReal_re_bochnerFourierInv_of_conj_symm (hikflow_int 0 t)
      (bochnerFourierInv_mul_gradFreqFlow_conj_symm hy_conj 0 t) x
  have hux_real : ((ux_c.re : ℝ) : ℂ) = ux_c :=
    ofReal_re_bochnerFourierInv_of_conj_symm (hikflow_int 1 t)
      (bochnerFourierInv_mul_gradFreqFlow_conj_symm hy_conj 1 t) x
  have hσx_real : ((σx_c.re : ℝ) : ℂ) = σx_c :=
    ofReal_re_bochnerFourierInv_of_conj_symm (hikflow_int 2 t)
      (bochnerFourierInv_mul_gradFreqFlow_conj_symm hy_conj 2 t) x
  have hspatial : ∀ i : Fin 3,
      HasDerivAt (fun y ↦ gradSynthReal ε y₀ i t y)
        (MeasureTheory.bochnerFourierInv
          (fun k : ℝ ↦ (Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ t k i) x).re x := fun i ↦ by
    have hd := hasDerivAt_bochnerFourierInv (hflow_int i t) (hkflow_int i t) x
    simpa [Function.comp_def, gradSynthReal_def] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  have ht_deriv : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ gradSynthReal ε y₀ i s x)
        (MeasureTheory.bochnerFourierInv
          (fun k : ℝ ↦ (gradMatrix ε k *ᵥ gradFreqFlow ε y₀ t k) i) x).re t := fun i ↦ by
    simpa only [gradSynthReal_def, gradFreqFlow_def] using
      hasDerivAt_bochnerFourierInv_matrixFlow (continuous_gradMatrix ε) hy_int hy_supp i t x
  refine ⟨px_c.re, ux_c.re, σx_c.re, hspatial 0, hspatial 1, hspatial 2, ?_, ?_, ?_⟩
  · have h0 := ht_deriv 0
    have hmat0 : (fun k : ℝ ↦ (gradMatrix ε k *ᵥ gradFreqFlow ε y₀ t k) 0) =
        fun k : ℝ ↦ -(5 / 3 : ℂ) * ((Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ t k 1) := by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [gradMatrix_apply, zero_mul, zero_add, add_zero]; ring
    rw [hmat0, bochnerFourierInv_mul_I] at h0
    change HasDerivAt (fun s ↦ gradSynthReal ε y₀ 0 s x) (-(5 / 3 : ℂ) * ux_c).re t at h0
    rw [← hux_real] at h0; simpa [Complex.mul_re] using h0
  · have h1 := ht_deriv 1
    have hmat1 : (fun k : ℝ ↦ (gradMatrix ε k *ᵥ gradFreqFlow ε y₀ t k) 1) =
        fun k : ℝ ↦ -((Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ t k 0) -
          ((Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ t k 2) := by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [gradMatrix_apply, zero_mul, add_zero]; ring
    rw [hmat1, bochnerFourierInv_sub ((hikflow_int 0 t).neg : Integrable (fun k : ℝ ↦
        -((Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ t k 0))) (hikflow_int 2 t),
      bochnerFourierInv_neg] at h1
    change HasDerivAt (fun s ↦ gradSynthReal ε y₀ 1 s x) (-px_c - σx_c).re t at h1
    rw [← hpx_real, ← hσx_real] at h1; simpa using h1
  · have h2 := ht_deriv 2
    have hmat2 : (fun k : ℝ ↦ (gradMatrix ε k *ᵥ gradFreqFlow ε y₀ t k) 2) =
        fun k : ℝ ↦ -(4 / 3 : ℂ) * ((Complex.I * (k : ℂ)) * gradFreqFlow ε y₀ t k 1) -
          ((ε⁻¹ : ℝ) : ℂ) * gradFreqFlow ε y₀ t k 2 := by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [gradMatrix_apply, zero_mul, zero_add]; ring
    have hσ_real : ((gradSynthReal ε y₀ 2 t x : ℝ) : ℂ) =
        MeasureTheory.bochnerFourierInv (fun k : ℝ ↦ gradFreqFlow ε y₀ t k 2) x :=
      ofReal_re_bochnerFourierInv_of_conj_symm (hflow_int 2 t)
        (fun k ↦ gradFreqFlow_conj_symm hy_conj t k 2) x
    rw [hmat2, bochnerFourierInv_sub ((hikflow_int 1 t).const_mul _) ((hflow_int 2 t).const_mul _),
      bochnerFourierInv_mul_I, bochnerFourierInv_mul_I] at h2
    change HasDerivAt (fun s ↦ gradSynthReal ε y₀ 2 s x)
      (-(4 / 3 : ℂ) * ux_c - ((ε⁻¹ : ℝ) : ℂ) *
        MeasureTheory.bochnerFourierInv (fun k : ℝ ↦ gradFreqFlow ε y₀ t k 2) x).re t at h2
    rw [← hux_real, ← hσ_real] at h2; simpa [Complex.mul_re] using h2

/-- Corollary of `isGradPDESolution_gradSynthReal` when the initial spectral profile `y₀` lies in
`L²(ℝ)` and vanishes outside `[-R, R]`. -/
theorem isGradPDESolution_gradSynthReal_of_memLp {ε R : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i)) :
    IsGradPDESolution ε
      (gradSynthReal ε y₀ 0) (gradSynthReal ε y₀ 1) (gradSynthReal ε y₀ 2) :=
  isGradPDESolution_gradSynthReal (integrable_of_memLp_two_of_vanish hy₂ hy_supp) hy_supp hy_conj

/-- Every spatial slice `x ↦ gradSynthReal ε y₀ i t x` is `R`-band-limited. -/
theorem isRealBandLimited_gradSynthReal {ε R : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hR : 0 ≤ R) (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (i : Fin 3) (t : ℝ) :
    MeasureTheory.IsRealBandLimited R (gradSynthReal ε y₀ i t) := by
  have hmem := memLp_two_matrixFlow_component (continuous_gradMatrix ε) hy₂ hy_supp i t
  have hsupp_i : ∀ k : ℝ, R < |k| → gradFreqFlow ε y₀ t k i = 0 :=
    fun k hk ↦ by rw [gradFreqFlow_eq_zero_of_lt_abs hy_supp hk, Pi.zero_apply]
  exact isRealBandLimited_of_compactSupport_conj_symm hR hmem hsupp_i
    (fun k ↦ gradFreqFlow_conj_symm hy_conj t k i)

/-- Every spatial slice `x ↦ gradSynthReal ε y₀ i t x` is continuous. -/
theorem continuous_gradSynthReal {ε R : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy_int : Integrable y₀ volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (i : Fin 3) (t : ℝ) :
    Continuous (gradSynthReal ε y₀ i t) := by
  have hg_int := integrable_matrixFlow_component (continuous_gradMatrix ε) hy_int hy_supp i t
  have hcont_inv :
      Continuous (MeasureTheory.bochnerFourierInv (fun k ↦ gradFreqFlow ε y₀ t k i)) := by
    rw [funext (MeasureTheory.bochnerFourierInv_eq_smul_fourierInv _)]
    exact (hg_int.continuous_fourierInv.comp (continuous_const_smul _)).const_smul _
  exact Complex.continuous_re.comp hcont_inv

/-- Every spatial slice `x ↦ gradSynthReal ε y₀ i t x` is smooth (`C^m` for every `m : ℕ`, hence
`C^∞`). -/
theorem contDiff_gradSynthReal {ε R : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hR : 0 ≤ R) (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (i : Fin 3) (t : ℝ) (m : ℕ) :
    ContDiff ℝ m (gradSynthReal ε y₀ i t) :=
  (isRealBandLimited_gradSynthReal hR hy₂ hy_supp hy_conj i t).contDiff_of_continuous
    (continuous_gradSynthReal (integrable_of_memLp_two_of_vanish hy₂ hy_supp) hy_supp i t) m

/-- Every spatial slice `x ↦ gradSynthReal ε y₀ i t x` lies in every Sobolev space `H^s(ℝ)`
(`TemperedDistribution.realSobolevFunctions ℝ s 2`). -/
theorem mem_realSobolevFunctions_gradSynthReal {ε R : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hR : 0 ≤ R) (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (i : Fin 3) (t s : ℝ) :
    gradSynthReal ε y₀ i t ∈ TemperedDistribution.realSobolevFunctions ℝ s 2 :=
  (isRealBandLimited_gradSynthReal hR hy₂ hy_supp hy_conj i t).mem_realSobolevFunctions s

/-- Plancherel `L²` energy identity for `gradSynthReal` at every time `t`. -/
theorem integral_gradSynthReal_sq_eq {ε R : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (i : Fin 3) (t : ℝ) :
    ∫ x : ℝ, gradSynthReal ε y₀ i t x ^ 2 = ∫ k : ℝ, ‖gradFreqFlow ε y₀ t k i‖ ^ 2 := by
  have hy_int := integrable_of_memLp_two_of_vanish hy₂ hy_supp
  exact integral_bochnerFourierInv_re_sq_eq
    (integrable_matrixFlow_component (continuous_gradMatrix ε) hy_int hy_supp i t)
    (memLp_two_matrixFlow_component (continuous_gradMatrix ε) hy₂ hy_supp i t)
    (fun k ↦ gradFreqFlow_conj_symm hy_conj t k i)

end GradSynthesis

/-! ### 5. Euler Frequency-Space Flow, Physical Synthesis, and Energy Conservation -/

section EulerSynthesis

/-- Entrywise complex conjugation of `eulerMatrix k` negates the wave number `k`. -/
theorem eulerMatrix_map_conj (k : ℝ) :
    (eulerMatrix k).map (starRingEnd ℂ) = eulerMatrix (-k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eulerMatrix_apply, map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I]

/-- Frequency-space flow `t ↦ exp (t • E_k) *ᵥ y₀(k)` of the linear Euler analogue. -/
def eulerFreqFlow (y₀ : ℝ → Fin 2 → ℂ) (t k : ℝ) : Fin 2 → ℂ :=
  NormedSpace.exp (t • eulerMatrix k) *ᵥ y₀ k

/-- Definitional formula for `eulerFreqFlow`. -/
theorem eulerFreqFlow_def (y₀ : ℝ → Fin 2 → ℂ) (t k : ℝ) :
    eulerFreqFlow y₀ t k = NormedSpace.exp (t • eulerMatrix k) *ᵥ y₀ k := rfl

/-- Componentwise evaluation of `eulerFreqFlow`. -/
@[simp, grind =]
theorem eulerFreqFlow_apply (y₀ : ℝ → Fin 2 → ℂ) (t k : ℝ) (i : Fin 2) :
    eulerFreqFlow y₀ t k i = (NormedSpace.exp (t • eulerMatrix k) *ᵥ y₀ k) i := rfl

/-- At `t = 0`, `eulerFreqFlow` reduces to the initial profile `y₀`. -/
@[simp]
theorem eulerFreqFlow_zero (y₀ : ℝ → Fin 2 → ℂ) (k : ℝ) :
    eulerFreqFlow y₀ 0 k = y₀ k := by
  rw [eulerFreqFlow_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- For every wave number `k : ℝ`, `t ↦ eulerFreqFlow y₀ t k` solves
`IsEulerFreqODESolution k`. -/
theorem eulerFreqFlow_isEulerFreqODESolution (y₀ : ℝ → Fin 2 → ℂ) (k : ℝ) :
    IsEulerFreqODESolution k (fun t ↦ eulerFreqFlow y₀ t k) := by
  rw [isEulerFreqODESolution_def]
  intro t
  have hd := hasDerivAt_exp_smul_mulVec_complex (eulerMatrix k) (y₀ k) t
  simpa only [eulerFreqFlow_def, Matrix.mulVec_mulVec] using hd

/-- Hermitian reflection symmetry `y₀(-k) = \overline{y₀(k)}` is preserved by `eulerFreqFlow`. -/
theorem eulerFreqFlow_conj_symm {y₀ : ℝ → Fin 2 → ℂ}
    (hconj : ∀ k : ℝ, ∀ i : Fin 2, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (t k : ℝ) (i : Fin 2) :
    eulerFreqFlow y₀ t (-k) i = starRingEnd ℂ (eulerFreqFlow y₀ t k i) := by
  rw [eulerFreqFlow_apply, eulerFreqFlow_apply, ← eulerMatrix_map_conj k,
    ← map_conj_exp_smul_matrix (eulerMatrix k) t]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hconj k, map_sum, map_mul]

/-- Compact support of `y₀` in `[-R, R]` is preserved by `eulerFreqFlow`. -/
theorem eulerFreqFlow_eq_zero_of_lt_abs {R : ℝ} {y₀ : ℝ → Fin 2 → ℂ}
    (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0) {t k : ℝ} (hk : R < |k|) :
    eulerFreqFlow y₀ t k = 0 := by
  rw [eulerFreqFlow_def, hy_supp k hk, Matrix.mulVec_zero]

/-- Pointwise wave-number energy invariance for the Euler frequency flow:
`(3 / 5) ‖p̂(t, k)‖² + ‖û(t, k)‖² = (3 / 5) ‖p̂(0, k)‖² + ‖û(0, k)‖²`. -/
theorem eulerFreqFlow_energy_eq (y₀ : ℝ → Fin 2 → ℂ) (t k : ℝ) :
    (3 / 5 : ℝ) * ‖eulerFreqFlow y₀ t k 0‖ ^ 2 + ‖eulerFreqFlow y₀ t k 1‖ ^ 2 =
      (3 / 5 : ℝ) * ‖y₀ k 0‖ ^ 2 + ‖y₀ k 1‖ ^ 2 := by
  let E : ℝ → ℝ := fun s ↦
    (3 / 5 : ℝ) * ‖eulerFreqFlow y₀ s k 0‖ ^ 2 + ‖eulerFreqFlow y₀ s k 1‖ ^ 2
  have hderiv : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ by
    have hode := eulerFreqFlow_isEulerFreqODESolution y₀ k s
    let p₀ : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 0
    let p₁ : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 1
    have h0 : HasDerivAt (fun r ↦ eulerFreqFlow y₀ r k 0)
        (-((5 / 3 : ℝ) : ℂ) * Complex.I * (k : ℂ) * eulerFreqFlow y₀ s k 1) s := by
      refine (p₀.hasFDerivAt.comp_hasDerivAt s hode).congr_deriv ?_
      change (eulerMatrix k *ᵥ eulerFreqFlow y₀ s k) 0 = _
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [eulerMatrix_apply]
    have h1 : HasDerivAt (fun r ↦ eulerFreqFlow y₀ r k 1)
        (-(Complex.I * (k : ℂ)) * eulerFreqFlow y₀ s k 0) s := by
      refine (p₁.hasFDerivAt.comp_hasDerivAt s hode).congr_deriv ?_
      change (eulerMatrix k *ᵥ eulerFreqFlow y₀ s k) 1 = _
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [eulerMatrix_apply]
    have hnorm_deriv : ∀ (f : ℝ → ℂ) (f' : ℂ), HasDerivAt f f' s →
        HasDerivAt (fun r ↦ ‖f r‖ ^ 2) (2 * (f s).re * f'.re + 2 * (f s).im * f'.im) s := by
      intro f f' hf
      have hadd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf).mul
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf)).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf).mul
          (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf))
      have hcongr : (fun r ↦ ‖f r‖ ^ 2) = (⇑Complex.reCLM ∘ f) * (⇑Complex.reCLM ∘ f) +
          (⇑Complex.imCLM ∘ f) * (⇑Complex.imCLM ∘ f) := by
        ext r; simp [Function.comp_def, Complex.sq_norm, Complex.normSq_apply]
      rw [hcongr]
      refine hadd.congr_deriv ?_
      simp; ring
    have hzero := ((hnorm_deriv _ _ h0).const_mul (3 / 5 : ℝ)).add (hnorm_deriv _ _ h1)
    convert hzero using 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hconst : E t = E 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  simpa [E] using hconst

/-- Physical-space real field synthesized by inverse Bochner--Fourier transform from the
frequency-space Euler flow `eulerFreqFlow y₀`. -/
def eulerSynthReal (y₀ : ℝ → Fin 2 → ℂ) (i : Fin 2) (t x : ℝ) : ℝ :=
  (MeasureTheory.bochnerFourierInv (fun k ↦ eulerFreqFlow y₀ t k i) x).re

/-- Definitional formula for `eulerSynthReal`. -/
theorem eulerSynthReal_def (y₀ : ℝ → Fin 2 → ℂ) (i : Fin 2) (t x : ℝ) :
    eulerSynthReal y₀ i t x =
      (MeasureTheory.bochnerFourierInv (fun k ↦ eulerFreqFlow y₀ t k i) x).re := rfl

/-- Evaluation formula for `eulerSynthReal`. -/
@[simp, grind =]
theorem eulerSynthReal_apply (y₀ : ℝ → Fin 2 → ℂ) (i : Fin 2) (t x : ℝ) :
    eulerSynthReal y₀ i t x =
      (MeasureTheory.bochnerFourierInv (fun k ↦ eulerFreqFlow y₀ t k i) x).re := rfl

private lemma bochnerFourierInv_mul_eulerFreqFlow_conj_symm {y₀ : ℝ → Fin 2 → ℂ}
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 2, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (i : Fin 2) (t : ℝ) :
    ∀ k : ℝ, (Complex.I * ((-k : ℝ) : ℂ)) * eulerFreqFlow y₀ t (-k) i =
      starRingEnd ℂ ((Complex.I * (k : ℂ)) * eulerFreqFlow y₀ t k i) := by
  intro k
  rw [eulerFreqFlow_conj_symm hy_conj t k i, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The synthesized real fields `(eulerSynthReal y₀ 0, eulerSynthReal y₀ 1)` form a genuine
classical physical-space solution `IsEulerPDESolution` whenever `y₀` is integrable, compactly
supported in `[-R, R]`, and Hermitian-symmetric. -/
theorem isEulerPDESolution_eulerSynthReal {R : ℝ} {y₀ : ℝ → Fin 2 → ℂ}
    (hy_int : Integrable y₀ volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 2, y₀ (-k) i = starRingEnd ℂ (y₀ k i)) :
    IsEulerPDESolution (eulerSynthReal y₀ 0) (eulerSynthReal y₀ 1) := by
  rw [isEulerPDESolution_def]
  intro t x
  have hflow_int : ∀ i s, Integrable (fun k : ℝ ↦ eulerFreqFlow y₀ s k i) volume :=
    fun i s ↦ integrable_matrixFlow_component continuous_eulerMatrix hy_int hy_supp i s
  have hkflow_int : ∀ i s, Integrable (fun k : ℝ ↦ (k : ℂ) * eulerFreqFlow y₀ s k i) volume :=
    fun i s ↦ integrable_mul_matrixFlow_component continuous_eulerMatrix hy_int hy_supp i s
  have hikflow_int : ∀ i s,
      Integrable (fun k : ℝ ↦ (Complex.I * (k : ℂ)) * eulerFreqFlow y₀ s k i) volume :=
    fun i s ↦ ((hkflow_int i s).const_mul Complex.I).congr (.of_forall fun k ↦ by ring)
  let px_c := MeasureTheory.bochnerFourierInv
    (fun k : ℝ ↦ (Complex.I * (k : ℂ)) * eulerFreqFlow y₀ t k 0) x
  let ux_c := MeasureTheory.bochnerFourierInv
    (fun k : ℝ ↦ (Complex.I * (k : ℂ)) * eulerFreqFlow y₀ t k 1) x
  have hpx_real : ((px_c.re : ℝ) : ℂ) = px_c :=
    ofReal_re_bochnerFourierInv_of_conj_symm (hikflow_int 0 t)
      (bochnerFourierInv_mul_eulerFreqFlow_conj_symm hy_conj 0 t) x
  have hux_real : ((ux_c.re : ℝ) : ℂ) = ux_c :=
    ofReal_re_bochnerFourierInv_of_conj_symm (hikflow_int 1 t)
      (bochnerFourierInv_mul_eulerFreqFlow_conj_symm hy_conj 1 t) x
  have hspatial : ∀ i : Fin 2,
      HasDerivAt (fun y ↦ eulerSynthReal y₀ i t y)
        (MeasureTheory.bochnerFourierInv
          (fun k : ℝ ↦ (Complex.I * (k : ℂ)) * eulerFreqFlow y₀ t k i) x).re x := fun i ↦ by
    have hd := hasDerivAt_bochnerFourierInv (hflow_int i t) (hkflow_int i t) x
    simpa [Function.comp_def, eulerSynthReal_def] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  have ht_deriv : ∀ i : Fin 2,
      HasDerivAt (fun s ↦ eulerSynthReal y₀ i s x)
        (MeasureTheory.bochnerFourierInv
          (fun k : ℝ ↦ (eulerMatrix k *ᵥ eulerFreqFlow y₀ t k) i) x).re t := fun i ↦ by
    simpa only [eulerSynthReal_def, eulerFreqFlow_def] using
      hasDerivAt_bochnerFourierInv_matrixFlow continuous_eulerMatrix hy_int hy_supp i t x
  refine ⟨px_c.re, ux_c.re, hspatial 0, hspatial 1, ?_, ?_⟩
  · have h0 := ht_deriv 0
    have hmat0 : (fun k : ℝ ↦ (eulerMatrix k *ᵥ eulerFreqFlow y₀ t k) 0) =
        fun k : ℝ ↦ -(5 / 3 : ℂ) * ((Complex.I * (k : ℂ)) * eulerFreqFlow y₀ t k 1) := by
      ext k
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [eulerMatrix_apply, zero_mul, zero_add]
      ring
    rw [hmat0, bochnerFourierInv_mul_I] at h0
    change HasDerivAt (fun s ↦ eulerSynthReal y₀ 0 s x) (-(5 / 3 : ℂ) * ux_c).re t at h0
    rw [← hux_real] at h0
    simpa [Complex.mul_re] using h0
  · have h1 := ht_deriv 1
    have hmat1 : (fun k : ℝ ↦ (eulerMatrix k *ᵥ eulerFreqFlow y₀ t k) 1) =
        fun k : ℝ ↦ -((Complex.I * (k : ℂ)) * eulerFreqFlow y₀ t k 0) := by
      ext k
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [eulerMatrix_apply, zero_mul, add_zero]
      ring
    rw [hmat1, bochnerFourierInv_neg] at h1
    change HasDerivAt (fun s ↦ eulerSynthReal y₀ 1 s x) (-px_c).re t at h1
    rw [← hpx_real] at h1
    simpa using h1

/-- Corollary of `isEulerPDESolution_eulerSynthReal` when `y₀ ∈ L²(ℝ)` vanishes outside
`[-R, R]`. -/
theorem isEulerPDESolution_eulerSynthReal_of_memLp {R : ℝ} {y₀ : ℝ → Fin 2 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 2, y₀ (-k) i = starRingEnd ℂ (y₀ k i)) :
    IsEulerPDESolution (eulerSynthReal y₀ 0) (eulerSynthReal y₀ 1) :=
  isEulerPDESolution_eulerSynthReal (integrable_of_memLp_two_of_vanish hy₂ hy_supp) hy_supp hy_conj

/-- Every spatial slice `x ↦ eulerSynthReal y₀ i t x` is `R`-band-limited. -/
theorem isRealBandLimited_eulerSynthReal {R : ℝ} {y₀ : ℝ → Fin 2 → ℂ}
    (hR : 0 ≤ R) (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 2, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (i : Fin 2) (t : ℝ) :
    MeasureTheory.IsRealBandLimited R (eulerSynthReal y₀ i t) := by
  have hmem := memLp_two_matrixFlow_component continuous_eulerMatrix hy₂ hy_supp i t
  have hsupp_i : ∀ k : ℝ, R < |k| → eulerFreqFlow y₀ t k i = 0 :=
    fun k hk ↦ by rw [eulerFreqFlow_eq_zero_of_lt_abs hy_supp hk, Pi.zero_apply]
  exact isRealBandLimited_of_compactSupport_conj_symm hR hmem hsupp_i
    (fun k ↦ eulerFreqFlow_conj_symm hy_conj t k i)

/-- Every spatial slice `x ↦ eulerSynthReal y₀ i t x` is continuous. -/
theorem continuous_eulerSynthReal {R : ℝ} {y₀ : ℝ → Fin 2 → ℂ}
    (hy_int : Integrable y₀ volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (i : Fin 2) (t : ℝ) :
    Continuous (eulerSynthReal y₀ i t) := by
  have hg_int := integrable_matrixFlow_component continuous_eulerMatrix hy_int hy_supp i t
  have hcont_inv :
      Continuous (MeasureTheory.bochnerFourierInv (fun k ↦ eulerFreqFlow y₀ t k i)) := by
    rw [funext (MeasureTheory.bochnerFourierInv_eq_smul_fourierInv _)]
    exact (hg_int.continuous_fourierInv.comp (continuous_const_smul _)).const_smul _
  exact Complex.continuous_re.comp hcont_inv

/-- Every spatial slice `x ↦ eulerSynthReal y₀ i t x` is smooth (`C^m` for every `m : ℕ`). -/
theorem contDiff_eulerSynthReal {R : ℝ} {y₀ : ℝ → Fin 2 → ℂ}
    (hR : 0 ≤ R) (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 2, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (i : Fin 2) (t : ℝ) (m : ℕ) :
    ContDiff ℝ m (eulerSynthReal y₀ i t) :=
  (isRealBandLimited_eulerSynthReal hR hy₂ hy_supp hy_conj i t).contDiff_of_continuous
    (continuous_eulerSynthReal (integrable_of_memLp_two_of_vanish hy₂ hy_supp) hy_supp i t) m

/-- Every spatial slice `x ↦ eulerSynthReal y₀ i t x` lies in every Sobolev space `H^s(ℝ)`. -/
theorem mem_realSobolevFunctions_eulerSynthReal {R : ℝ} {y₀ : ℝ → Fin 2 → ℂ}
    (hR : 0 ≤ R) (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 2, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (i : Fin 2) (t s : ℝ) :
    eulerSynthReal y₀ i t ∈ TemperedDistribution.realSobolevFunctions ℝ s 2 :=
  (isRealBandLimited_eulerSynthReal hR hy₂ hy_supp hy_conj i t).mem_realSobolevFunctions s

/-- Plancherel `L²` energy identity for `eulerSynthReal` at every time `t`. -/
theorem integral_eulerSynthReal_sq_eq {R : ℝ} {y₀ : ℝ → Fin 2 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 2, y₀ (-k) i = starRingEnd ℂ (y₀ k i))
    (i : Fin 2) (t : ℝ) :
    ∫ x : ℝ, eulerSynthReal y₀ i t x ^ 2 = ∫ k : ℝ, ‖eulerFreqFlow y₀ t k i‖ ^ 2 := by
  have hy_int := integrable_of_memLp_two_of_vanish hy₂ hy_supp
  exact integral_bochnerFourierInv_re_sq_eq
    (integrable_matrixFlow_component continuous_eulerMatrix hy_int hy_supp i t)
    (memLp_two_matrixFlow_component continuous_eulerMatrix hy₂ hy_supp i t)
    (fun k ↦ eulerFreqFlow_conj_symm hy_conj t k i)

/-- Plancherel acoustic energy identity for `eulerSynthReal`:
`∫ ((3 / 5) p(t, x)² + u(t, x)²) dx = ∫ ((3 / 5) ‖y₀(k)_0‖² + ‖y₀(k)_1‖²) dk`. -/
theorem integral_eulerSynthReal_energy_eq {R : ℝ} {y₀ : ℝ → Fin 2 → ℂ}
    (hR : 0 ≤ R) (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 2, y₀ (-k) i = starRingEnd ℂ (y₀ k i)) (t : ℝ) :
    ∫ x : ℝ, (3 / 5 : ℝ) * eulerSynthReal y₀ 0 t x ^ 2 + eulerSynthReal y₀ 1 t x ^ 2 =
      ∫ k : ℝ, (3 / 5 : ℝ) * ‖y₀ k 0‖ ^ 2 + ‖y₀ k 1‖ ^ 2 := by
  have hp_mem := (isRealBandLimited_eulerSynthReal hR hy₂ hy_supp hy_conj 0 t).memLp_two
  have hu_mem := (isRealBandLimited_eulerSynthReal hR hy₂ hy_supp hy_conj 1 t).memLp_two
  have hp_sq := (memLp_two_iff_integrable_sq hp_mem.aestronglyMeasurable).mp hp_mem
  have hu_sq := (memLp_two_iff_integrable_sq hu_mem.aestronglyMeasurable).mp hu_mem
  have hp_freq : MemLp (fun k ↦ eulerFreqFlow y₀ t k 0) 2 volume :=
    memLp_two_matrixFlow_component continuous_eulerMatrix hy₂ hy_supp 0 t
  have hu_freq : MemLp (fun k ↦ eulerFreqFlow y₀ t k 1) 2 volume :=
    memLp_two_matrixFlow_component continuous_eulerMatrix hy₂ hy_supp 1 t
  have hp_freq_sq := (memLp_two_iff_integrable_sq_norm hp_freq.aestronglyMeasurable).mp hp_freq
  have hu_freq_sq := (memLp_two_iff_integrable_sq_norm hu_freq.aestronglyMeasurable).mp hu_freq
  rw [integral_add (hp_sq.const_mul _) hu_sq, integral_const_mul,
    integral_eulerSynthReal_sq_eq hy₂ hy_supp hy_conj 0 t,
    integral_eulerSynthReal_sq_eq hy₂ hy_supp hy_conj 1 t,
    ← integral_const_mul, ← integral_add (hp_freq_sq.const_mul _) hu_freq_sq]
  exact integral_congr_ae (.of_forall fun k ↦ eulerFreqFlow_energy_eq y₀ t k)

/-- Physical-space acoustic energy conservation for `eulerSynthReal`:
`∫ ((3 / 5) p(t, x)² + u(t, x)²) dx` is independent of `t`. -/
theorem integral_eulerSynthReal_energy_conserved {R : ℝ} {y₀ : ℝ → Fin 2 → ℂ}
    (hR : 0 ≤ R) (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 2, y₀ (-k) i = starRingEnd ℂ (y₀ k i)) (t : ℝ) :
    ∫ x : ℝ, (3 / 5 : ℝ) * eulerSynthReal y₀ 0 t x ^ 2 + eulerSynthReal y₀ 1 t x ^ 2 =
      ∫ x : ℝ, (3 / 5 : ℝ) * eulerSynthReal y₀ 0 0 x ^ 2 + eulerSynthReal y₀ 1 0 x ^ 2 := by
  rw [integral_eulerSynthReal_energy_eq hR hy₂ hy_supp hy_conj t,
    integral_eulerSynthReal_energy_eq hR hy₂ hy_supp hy_conj 0]

end EulerSynthesis


end Papers.arxiv_2508_17370
