module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "USF Spectral
   Estimation: Prevalence of Gaussian Cramér-Rao Bounds Despite Modulo Folding",
   arXiv:2505.03098 (v1), https://arxiv.org/abs/2505.03098. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.Statistics.Estimation.JamesStein.GaussianScore
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2505_03098.TrigonometricSums
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Conventional Gaussian Fisher Information Matrix and Cramér-Rao Bounds

This module formalizes the finite-sample conventional Gaussian single-sinusoid observation model
`g[n] = a_1 \sin(\omega_1 T n + \varphi_1)` with IID `\mathcal{N}(0, \sigma^2)` noise (Stoica and
Nehorai 1989, cited in Theorem 1 of `arXiv:2505.03098v1`), under standard Lean axioms:

1. **Conventional Model, Jacobian, and Gram Matrix**: sinusoid `convSinusoid`, Jacobian columns
   `convJacobianCol1`/`2`/`3`, matrix `convJacobianMatrix`, Gram matrix `convGramMatrixR`, and
   Fisher matrix `convFisherMatrix`.
2. **Gaussian Model and Score Operator**: whitened mean `convWhitenedMean`, score operator
   `convScoreOp`, and exact identity `fisherMatrix (convScoreOp ...) = convFisherMatrix ...`.
3. **Asymptotics, Positive Definiteness, and Stoica-Nehorai CRB Limits**: normalized entry,
   cofactor, and determinant limits, eventual positive definiteness, finite-`N` Cramér-Rao matrix
   `convCRBMatrix`, Loewner bound `conv_cramerRao_loewner_bound`, and Stoica-Nehorai CRB limits.
-/

public section

namespace Papers.arxiv_2505_03098

open scoped BigOperators Matrix
open Filter Asymptotics MeasureTheory

/-! ## Section 1: Conventional Single-Sinusoid Model, Jacobian, and Gram Matrix -/

/-- Conventional single-sinusoid signal `g[n] = a_1 \sin(\omega_1 T n + \varphi_1)`. -/
noncomputable def convSinusoid (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) : ℝ :=
  a₁ * Real.sin (ω₁ * T * (n : ℝ) + φ₁)

/-- Evaluation formula for `convSinusoid`. -/
@[simp]
theorem convSinusoid_apply (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    convSinusoid a₁ ω₁ φ₁ T n = a₁ * Real.sin (ω₁ * T * (n : ℝ) + φ₁) := by rfl

/-- First Jacobian column entry `\partial_{a_1} g[n] = \sin(\omega_1 T n + \varphi_1)`. -/
noncomputable def convJacobianCol1 (ω₁ φ₁ T : ℝ) (n : ℕ) : ℝ :=
  Real.sin (ω₁ * T * (n : ℝ) + φ₁)

/-- Evaluation formula for `convJacobianCol1`. -/
@[simp]
theorem convJacobianCol1_apply (ω₁ φ₁ T : ℝ) (n : ℕ) :
    convJacobianCol1 ω₁ φ₁ T n = Real.sin (ω₁ * T * (n : ℝ) + φ₁) := by rfl

/-- Second Jacobian column entry
`\partial_{\omega_1} g[n] = a_1 (n T) \cos(\omega_1 T n + \varphi_1)`. -/
noncomputable def convJacobianCol2 (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) : ℝ :=
  a₁ * ((n : ℝ) * T) * Real.cos (ω₁ * T * (n : ℝ) + φ₁)

/-- Evaluation formula for `convJacobianCol2`. -/
@[simp]
theorem convJacobianCol2_apply (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    convJacobianCol2 a₁ ω₁ φ₁ T n = a₁ * ((n : ℝ) * T) * Real.cos (ω₁ * T * (n : ℝ) + φ₁) := by
  rfl

/-- Third Jacobian column entry `\partial_{\varphi_1} g[n] = a_1 \cos(\omega_1 T n + \varphi_1)`. -/
noncomputable def convJacobianCol3 (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) : ℝ :=
  a₁ * Real.cos (ω₁ * T * (n : ℝ) + φ₁)

/-- Evaluation formula for `convJacobianCol3`. -/
@[simp]
theorem convJacobianCol3_apply (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    convJacobianCol3 a₁ ω₁ φ₁ T n = a₁ * Real.cos (ω₁ * T * (n : ℝ) + φ₁) := by rfl

/-- Partial derivative `\partial_{a_1} g[n] = \sin(\omega_1 T n + \varphi_1)`. -/
theorem hasDerivAt_convSinusoid_a₁ (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    HasDerivAt (fun a ↦ convSinusoid a ω₁ φ₁ T n) (convJacobianCol1 ω₁ φ₁ T n) a₁ := by
  simpa [convSinusoid, convJacobianCol1] using
    (hasDerivAt_id' a₁).mul_const (Real.sin (ω₁ * T * (n : ℝ) + φ₁))

/-- Partial derivative `\partial_{\omega_1} g[n] = a_1 (n T) \cos(\omega_1 T n + \varphi_1)`. -/
theorem hasDerivAt_convSinusoid_ω₁ (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    HasDerivAt (fun ω ↦ convSinusoid a₁ ω φ₁ T n) (convJacobianCol2 a₁ ω₁ φ₁ T n) ω₁ := by
  simp only [convSinusoid_apply]
  have harg : HasDerivAt (fun ω : ℝ ↦ ω * T * (n : ℝ) + φ₁) (1 * T * (n : ℝ)) ω₁ :=
    (((hasDerivAt_id' ω₁).mul_const T).mul_const (n : ℝ)).add_const φ₁
  convert (harg.sin).const_mul a₁ using 1
  rw [convJacobianCol2_apply]
  ring

/-- Partial derivative `\partial_{\varphi_1} g[n] = a_1 \cos(\omega_1 T n + \varphi_1)`. -/
theorem hasDerivAt_convSinusoid_φ₁ (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    HasDerivAt (fun φ ↦ convSinusoid a₁ ω₁ φ T n) (convJacobianCol3 a₁ ω₁ φ₁ T n) φ₁ := by
  simp only [convSinusoid_apply]
  have harg : HasDerivAt (fun φ : ℝ ↦ ω₁ * T * (n : ℝ) + φ) 1 φ₁ :=
    (hasDerivAt_id' φ₁).const_add (ω₁ * T * (n : ℝ))
  convert (harg.sin).const_mul a₁ using 1
  rw [convJacobianCol3_apply]
  ring

/-- Column-indexed entry of the conventional single-sinusoid Jacobian at sample `n`. -/
noncomputable def convJacobianEntry (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => convJacobianCol1 ω₁ φ₁ T n
  | 1 => convJacobianCol2 a₁ ω₁ φ₁ T n
  | 2 => convJacobianCol3 a₁ ω₁ φ₁ T n

/-- Evaluation formula for `convJacobianEntry` at index `0`. -/
@[simp]
theorem convJacobianEntry_zero (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    convJacobianEntry a₁ ω₁ φ₁ T n 0 = convJacobianCol1 ω₁ φ₁ T n := by rfl

/-- Evaluation formula for `convJacobianEntry` at index `1`. -/
@[simp]
theorem convJacobianEntry_one (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    convJacobianEntry a₁ ω₁ φ₁ T n 1 = convJacobianCol2 a₁ ω₁ φ₁ T n := by rfl

/-- Evaluation formula for `convJacobianEntry` at index `2`. -/
@[simp]
theorem convJacobianEntry_two (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    convJacobianEntry a₁ ω₁ φ₁ T n 2 = convJacobianCol3 a₁ ω₁ φ₁ T n := by rfl

/-- The `N × 3` conventional Jacobian matrix `J` with row `k : Fin N` at sample `n = k + 1`. -/
noncomputable def convJacobianMatrix (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) : Matrix (Fin N) (Fin 3) ℝ :=
  Matrix.of fun k i ↦ convJacobianEntry a₁ ω₁ φ₁ T (k.1 + 1) i

/-- Entry formula for `convJacobianMatrix`. -/
@[simp]
theorem convJacobianMatrix_apply (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) (k : Fin N) (i : Fin 3) :
    convJacobianMatrix a₁ ω₁ φ₁ T N k i = convJacobianEntry a₁ ω₁ φ₁ T (k.1 + 1) i := by rfl

/-- The `3 × 3` conventional Gram matrix `R_w(N) = J^\top J`. -/
noncomputable def convGramMatrixR (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (convJacobianMatrix a₁ ω₁ φ₁ T N)ᵀ * convJacobianMatrix a₁ ω₁ φ₁ T N

/-- Definitional formula `R_w(N) = J^\top J` for `convGramMatrixR`. -/
theorem convGramMatrixR_def (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) :
    convGramMatrixR a₁ ω₁ φ₁ T N =
      (convJacobianMatrix a₁ ω₁ φ₁ T N)ᵀ * convJacobianMatrix a₁ ω₁ φ₁ T N := by rfl

private lemma sum_fin_eq_sum_Icc (N : ℕ) (f : ℕ → ℝ) :
    ∑ k : Fin N, f (k.1 + 1) = ∑ n ∈ Finset.Icc 1 N, f n := by
  refine Finset.sum_bij (fun (k : Fin N) _ ↦ k.1 + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k.1, k.2⟩
  · intro k₁ _ k₂ _ h; exact Fin.ext (Nat.succ.inj h)
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

/-- Entry formula for the conventional `3 × 3` Gram matrix `R_w(N)` summed over `1 ≤ n ≤ N`. -/
theorem convGramMatrixR_apply (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) (i j : Fin 3) :
    convGramMatrixR a₁ ω₁ φ₁ T N i j =
      ∑ n ∈ Finset.Icc 1 N,
        convJacobianEntry a₁ ω₁ φ₁ T n i * convJacobianEntry a₁ ω₁ φ₁ T n j := by
  rw [convGramMatrixR, Matrix.mul_apply]
  simpa [Matrix.transpose_apply, convJacobianMatrix_apply] using
    sum_fin_eq_sum_Icc N fun n ↦
      convJacobianEntry a₁ ω₁ φ₁ T n i * convJacobianEntry a₁ ω₁ φ₁ T n j

/-- The conventional Gram matrix `R_w(N)` is symmetric. -/
theorem convGramMatrixR_isSymm (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) :
    (convGramMatrixR a₁ ω₁ φ₁ T N).IsSymm := by
  rw [convGramMatrixR, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The conventional Gram matrix `R_w(N) = J^\top J` is positive semidefinite. -/
theorem convGramMatrixR_posSemidef (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) :
    (convGramMatrixR a₁ ω₁ φ₁ T N).PosSemidef := by
  simpa [convGramMatrixR, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (convJacobianMatrix a₁ ω₁ φ₁ T N)

/-- The `3 × 3` conventional Gaussian Fisher information matrix
`I_w(\underline{\theta}) = \sigma^{-2} R_w(N)`. -/
noncomputable def convFisherMatrix (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / σ ^ 2) • convGramMatrixR a₁ ω₁ φ₁ T N

/-- Definitional formula for `convFisherMatrix`. -/
theorem convFisherMatrix_def (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    convFisherMatrix a₁ ω₁ φ₁ T σ N = (1 / σ ^ 2) • convGramMatrixR a₁ ω₁ φ₁ T N := by rfl

/-- The conventional Fisher information matrix is symmetric. -/
theorem convFisherMatrix_isSymm (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    (convFisherMatrix a₁ ω₁ φ₁ T σ N).IsSymm :=
  (convGramMatrixR_isSymm a₁ ω₁ φ₁ T N).smul (1 / σ ^ 2)

/-- The conventional Fisher information matrix is positive semidefinite. -/
theorem convFisherMatrix_posSemidef (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    (convFisherMatrix a₁ ω₁ φ₁ T σ N).PosSemidef :=
  (convGramMatrixR_posSemidef a₁ ω₁ φ₁ T N).smul (by positivity)

/-! ## Section 2: Gaussian Statistical Model and Score Operator -/

/-- The whitened mean vector `\sigma^{-1} (g[1], \dots, g[N]) \in \mathbb{R}^N` of the
conventional Gaussian single-sinusoid model. -/
noncomputable def convWhitenedMean (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun k ↦ convSinusoid a₁ ω₁ φ₁ T (k.1 + 1) / σ

/-- Definitional formula for `convWhitenedMean`. -/
theorem convWhitenedMean_def (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    convWhitenedMean a₁ ω₁ φ₁ T σ N =
      (EuclideanSpace.equiv (Fin N) ℝ).symm fun k ↦
        convSinusoid a₁ ω₁ φ₁ T (k.1 + 1) / σ := by rfl

/-- The score operator of the whitened `N`-sample Gaussian single-sinusoid model, obtained by
composing the unit-covariance Gaussian location score operator with `\sigma^{-1} J`. -/
noncomputable def convScoreOp (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    (Fin 3 → ℝ) →L[ℝ]
      Lp ℝ 2 (ProbabilityTheory.multivariateGaussian (convWhitenedMean a₁ ω₁ φ₁ T σ N) 1) :=
  (PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp (convWhitenedMean a₁ ω₁ φ₁ T σ N)).comp
    (Matrix.mulVecLin ((1 / σ) • convJacobianMatrix a₁ ω₁ φ₁ T N)).toContinuousLinearMap

/-- Definitional formula for `convScoreOp`. -/
theorem convScoreOp_def (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    convScoreOp a₁ ω₁ φ₁ T σ N =
      (PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp
        (convWhitenedMean a₁ ω₁ φ₁ T σ N)).comp
        (Matrix.mulVecLin ((1 / σ) • convJacobianMatrix a₁ ω₁ φ₁ T N)).toContinuousLinearMap := by
  rfl

/-- Exact Fisher information matrix identity for the Gaussian single-sinusoid score operator:
`fisherMatrix (convScoreOp a₁ ω₁ φ₁ T σ N) = convFisherMatrix a₁ ω₁ φ₁ T σ N`. -/
theorem fisherMatrix_convScoreOp (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    InformationTheory.fisherMatrix (convScoreOp a₁ ω₁ φ₁ T σ N) =
      convFisherMatrix a₁ ω₁ φ₁ T σ N := by
  rw [convScoreOp, InformationTheory.fisherMatrix_comp_mulVecLin,
    PaperLib.ProbabilityTheory.fisherMatrix_gaussianLocationCoordScoreOp, Matrix.mul_one,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, convFisherMatrix,
    convGramMatrixR, one_div_mul_one_div, sq]

/-! ## Section 3: Exact Asymptotics and Positive Definiteness of `R_w(N)` -/

private lemma tendsto_congr_of_nat_pos {f g : ℕ → ℝ} {c d : ℝ}
    (hlim : Filter.Tendsto f Filter.atTop (nhds c)) (hcd : c = d)
    (heq : ∀ N : ℕ, (N : ℝ) ≠ 0 → f N = g N) :
    Filter.Tendsto g Filter.atTop (nhds d) := by
  rw [hcd] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact heq N (Nat.cast_ne_zero.mpr (by omega))

private lemma sum_Icc_cast (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih]; push_cast; ring

private lemma sum_Icc_sq_cast (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih]; push_cast; ring

private lemma tendsto_inv_natCast_zero :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sum_Icc_cast_div_sq :
    Filter.Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (n : ℝ)) / (N : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 2)) := by
  have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (tendsto_inv_natCast_zero.div_const 2)
  refine tendsto_congr_of_nat_pos h1 (by ring) fun N hN0 ↦ ?_
  rw [sum_Icc_cast]; field_simp [hN0]

private lemma tendsto_sum_Icc_sq_cast_div_cube :
    Filter.Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2) / (N : ℝ) ^ 3)
      Filter.atTop (nhds (1 / 3)) := by
  have h1 := ((tendsto_const_nhds (x := (1 / 3 : ℝ))).add
    (tendsto_inv_natCast_zero.div_const 2)).add ((tendsto_inv_natCast_zero.pow 2).div_const 6)
  refine tendsto_congr_of_nat_pos h1 (by ring) fun N hN0 ↦ ?_
  rw [sum_Icc_sq_cast]; field_simp [hN0]; ring

private lemma sin_sq_eq_half_sub_cos (x : ℝ) :
    Real.sin x ^ 2 = 1 / 2 - (1 / 2) * Real.cos (2 * x) := by
  rw [Real.cos_two_mul]; linear_combination Real.sin_sq_add_cos_sq x

private lemma cos_sq_eq_half_add_cos (x : ℝ) :
    Real.cos x ^ 2 = 1 / 2 + (1 / 2) * Real.cos (2 * x) := by
  rw [Real.cos_two_mul]; ring

private lemma sin_mul_cos_eq_half_sin (x : ℝ) :
    Real.sin x * Real.cos x = (1 / 2) * Real.sin (2 * x) := by
  rw [Real.sin_two_mul]; ring

/-- Normalized limit `[\mathbf{R}_w(N)]_{1,1} / N \to 1 / 2`. -/
theorem tendsto_convGramMatrixR_0_0_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ convGramMatrixR a₁ ω₁ φ₁ T N 0 0 / (N : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have hosc := (sum_cos_isBigO_one_and_isLittleO_id (2 * (ω₁ * T)) (2 * φ₁) hhalf).2
    |>.tendsto_div_nhds_zero
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hosc.const_mul (1 / 2))
  refine tendsto_congr_of_nat_pos hlim (by ring) fun N hN0 ↦ ?_
  rw [convGramMatrixR_apply]
  have hterm : ∀ n : ℕ, convJacobianEntry a₁ ω₁ φ₁ T n 0 * convJacobianEntry a₁ ω₁ φ₁ T n 0 =
      1 / 2 - (1 / 2) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁) := fun n ↦ by
    simp only [convJacobianEntry_zero, convJacobianCol1_apply, ← sq, sin_sq_eq_half_sub_cos]
    congr 2; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  set S := ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)
  field_simp [hN0]

/-- Normalized limit `[\mathbf{R}_w(N)]_{1,2} / N^2 \to 0`. -/
theorem tendsto_convGramMatrixR_0_1_div_sq (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ convGramMatrixR a₁ ω₁ φ₁ T N 0 1 / (N : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have hosc := (sum_mul_sin_isBigO_id_and_isLittleO_sq (2 * (ω₁ * T)) (2 * φ₁) hhalf).2
    |>.tendsto_div_nhds_zero
  refine tendsto_congr_of_nat_pos (hosc.const_mul (a₁ * T / 2)) (by ring) fun N hN0 ↦ ?_
  rw [convGramMatrixR_apply]
  have hterm : ∀ n : ℕ, convJacobianEntry a₁ ω₁ φ₁ T n 0 * convJacobianEntry a₁ ω₁ φ₁ T n 1 =
      (a₁ * T / 2) * ((n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)) := fun n ↦ by
    simp only [convJacobianEntry_zero, convJacobianEntry_one, convJacobianCol1_apply,
      convJacobianCol2_apply]
    have hsc := sin_mul_cos_eq_half_sin (ω₁ * T * (n : ℝ) + φ₁)
    have harg : 2 * (ω₁ * T * (n : ℝ) + φ₁) = (n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁ := by ring
    rw [harg] at hsc; linear_combination a₁ * ((n : ℝ) * T) * hsc
  simp only [hterm, ← Finset.mul_sum]
  set S := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)
  field_simp [hN0]

/-- Normalized limit `[\mathbf{R}_w(N)]_{1,3} / N \to 0`. -/
theorem tendsto_convGramMatrixR_0_2_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ convGramMatrixR a₁ ω₁ φ₁ T N 0 2 / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have hosc := (sum_sin_isBigO_one_and_isLittleO_id (2 * (ω₁ * T)) (2 * φ₁) hhalf).2
    |>.tendsto_div_nhds_zero
  refine tendsto_congr_of_nat_pos (hosc.const_mul (a₁ / 2)) (by ring) fun N hN0 ↦ ?_
  rw [convGramMatrixR_apply]
  have hterm : ∀ n : ℕ, convJacobianEntry a₁ ω₁ φ₁ T n 0 * convJacobianEntry a₁ ω₁ φ₁ T n 2 =
      (a₁ / 2) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁) := fun n ↦ by
    simp only [convJacobianEntry_zero, convJacobianEntry_two, convJacobianCol1_apply,
      convJacobianCol3_apply]
    have hsc := sin_mul_cos_eq_half_sin (ω₁ * T * (n : ℝ) + φ₁)
    have harg : 2 * (ω₁ * T * (n : ℝ) + φ₁) = (n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁ := by ring
    rw [harg] at hsc; linear_combination a₁ * hsc
  simp only [hterm, ← Finset.mul_sum]
  set S := ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)
  field_simp [hN0]

/-- Normalized limit `[\mathbf{R}_w(N)]_{2,2} / N^3 \to a_1^2 T^2 / 6`. -/
theorem tendsto_convGramMatrixR_1_1_div_cube (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ convGramMatrixR a₁ ω₁ φ₁ T N 1 1 / (N : ℝ) ^ 3)
      Filter.atTop (nhds (a₁ ^ 2 * T ^ 2 / 6)) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have hosc := (sum_sq_mul_cos_isBigO_sq_and_isLittleO_cube (2 * (ω₁ * T)) (2 * φ₁) hhalf).2
    |>.tendsto_div_nhds_zero
  have hlim := (tendsto_sum_Icc_sq_cast_div_cube.add hosc).const_mul (a₁ ^ 2 * T ^ 2 / 2)
  refine tendsto_congr_of_nat_pos hlim (by ring) fun N hN0 ↦ ?_
  rw [convGramMatrixR_apply]
  have hterm : ∀ n : ℕ, convJacobianEntry a₁ ω₁ φ₁ T n 1 * convJacobianEntry a₁ ω₁ φ₁ T n 1 =
      (a₁ ^ 2 * T ^ 2 / 2) * (n : ℝ) ^ 2 +
        (a₁ ^ 2 * T ^ 2 / 2) * ((n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)) :=
    fun n ↦ by
      simp only [convJacobianEntry_one, convJacobianCol2_apply]
      have hcs := cos_sq_eq_half_add_cos (ω₁ * T * (n : ℝ) + φ₁)
      have harg : 2 * (ω₁ * T * (n : ℝ) + φ₁) = (n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁ := by ring
      rw [harg] at hcs; linear_combination a₁ ^ 2 * T ^ 2 * (n : ℝ) ^ 2 * hcs
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  set S₁ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2
  set S₂ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)
  field_simp [hN0]

/-- Normalized limit `[\mathbf{R}_w(N)]_{2,3} / N^2 \to a_1^2 T / 4`. -/
theorem tendsto_convGramMatrixR_1_2_div_sq (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ convGramMatrixR a₁ ω₁ φ₁ T N 1 2 / (N : ℝ) ^ 2)
      Filter.atTop (nhds (a₁ ^ 2 * T / 4)) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have hosc := (sum_mul_cos_isBigO_id_and_isLittleO_sq (2 * (ω₁ * T)) (2 * φ₁) hhalf).2
    |>.tendsto_div_nhds_zero
  have hlim := (tendsto_sum_Icc_cast_div_sq.add hosc).const_mul (a₁ ^ 2 * T / 2)
  refine tendsto_congr_of_nat_pos hlim (by ring) fun N hN0 ↦ ?_
  rw [convGramMatrixR_apply]
  have hterm : ∀ n : ℕ, convJacobianEntry a₁ ω₁ φ₁ T n 1 * convJacobianEntry a₁ ω₁ φ₁ T n 2 =
      (a₁ ^ 2 * T / 2) * (n : ℝ) +
        (a₁ ^ 2 * T / 2) * ((n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)) :=
    fun n ↦ by
      simp only [convJacobianEntry_one, convJacobianEntry_two, convJacobianCol2_apply,
        convJacobianCol3_apply]
      have hcs := cos_sq_eq_half_add_cos (ω₁ * T * (n : ℝ) + φ₁)
      have harg : 2 * (ω₁ * T * (n : ℝ) + φ₁) = (n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁ := by ring
      rw [harg] at hcs; linear_combination a₁ ^ 2 * T * (n : ℝ) * hcs
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  set S₁ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ)
  set S₂ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)
  field_simp [hN0]

/-- Normalized limit `[\mathbf{R}_w(N)]_{3,3} / N \to a_1^2 / 2`. -/
theorem tendsto_convGramMatrixR_2_2_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ convGramMatrixR a₁ ω₁ φ₁ T N 2 2 / (N : ℝ))
      Filter.atTop (nhds (a₁ ^ 2 / 2)) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have hosc := (sum_cos_isBigO_one_and_isLittleO_id (2 * (ω₁ * T)) (2 * φ₁) hhalf).2
    |>.tendsto_div_nhds_zero
  have hlim := (tendsto_const_nhds (x := a₁ ^ 2 / 2)).add (hosc.const_mul (a₁ ^ 2 / 2))
  refine tendsto_congr_of_nat_pos hlim (by ring) fun N hN0 ↦ ?_
  rw [convGramMatrixR_apply]
  have hterm : ∀ n : ℕ, convJacobianEntry a₁ ω₁ φ₁ T n 2 * convJacobianEntry a₁ ω₁ φ₁ T n 2 =
      a₁ ^ 2 / 2 + (a₁ ^ 2 / 2) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁) := fun n ↦ by
    simp only [convJacobianEntry_two, convJacobianCol3_apply]
    have hcs := cos_sq_eq_half_add_cos (ω₁ * T * (n : ℝ) + φ₁)
    have harg : 2 * (ω₁ * T * (n : ℝ) + φ₁) = (n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁ := by ring
    rw [harg] at hcs; linear_combination a₁ ^ 2 * hcs
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  set S := ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + 2 * φ₁)
  field_simp [hN0]

private lemma tendsto_convGramMatrixR_1_0_div_sq (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ convGramMatrixR a₁ ω₁ φ₁ T N 1 0 / (N : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  simpa only [(convGramMatrixR_isSymm a₁ ω₁ φ₁ T _).apply 1 0] using
    tendsto_convGramMatrixR_0_1_div_sq a₁ ω₁ φ₁ T hω

private lemma tendsto_convGramMatrixR_2_0_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ convGramMatrixR a₁ ω₁ φ₁ T N 2 0 / (N : ℝ))
      Filter.atTop (nhds 0) := by
  simpa only [(convGramMatrixR_isSymm a₁ ω₁ φ₁ T _).apply 2 0] using
    tendsto_convGramMatrixR_0_2_div a₁ ω₁ φ₁ T hω

private lemma tendsto_convGramMatrixR_2_1_div_sq (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ convGramMatrixR a₁ ω₁ φ₁ T N 2 1 / (N : ℝ) ^ 2)
      Filter.atTop (nhds (a₁ ^ 2 * T / 4)) := by
  simpa only [(convGramMatrixR_isSymm a₁ ω₁ φ₁ T _).apply 2 1] using
    tendsto_convGramMatrixR_1_2_div_sq a₁ ω₁ φ₁ T hω

/-- Normalized limit `[\mathrm{adj}(\mathbf{R}_w(N))]_{1,1} / N^4 \to a_1^4 T^2 / 48`. -/
theorem tendsto_adjugate_convGramMatrixR_0_0_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (convGramMatrixR a₁ ω₁ φ₁ T N).adjugate 0 0 / (N : ℝ) ^ 4)
      Filter.atTop (nhds (a₁ ^ 4 * T ^ 2 / 48)) := by
  have hlim := ((tendsto_convGramMatrixR_1_1_div_cube a₁ ω₁ φ₁ T hω).mul
    (tendsto_convGramMatrixR_2_2_div a₁ ω₁ φ₁ T hω)).sub
    ((tendsto_convGramMatrixR_1_2_div_sq a₁ ω₁ φ₁ T hω).mul
      (tendsto_convGramMatrixR_2_1_div_sq a₁ ω₁ φ₁ T hω))
  refine tendsto_congr_of_nat_pos hlim (by ring) fun N hN0 ↦ ?_
  have hadj : (convGramMatrixR a₁ ω₁ φ₁ T N).adjugate 0 0 =
      convGramMatrixR a₁ ω₁ φ₁ T N 1 1 * convGramMatrixR a₁ ω₁ φ₁ T N 2 2 -
        convGramMatrixR a₁ ω₁ φ₁ T N 1 2 * convGramMatrixR a₁ ω₁ φ₁ T N 2 1 := by
    rw [Matrix.adjugate_fin_three]; rfl
  rw [hadj]; field_simp [hN0]

/-- Normalized limit `[\mathrm{adj}(\mathbf{R}_w(N))]_{2,2} / N^2 \to a_1^2 / 4`. -/
theorem tendsto_adjugate_convGramMatrixR_1_1_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (convGramMatrixR a₁ ω₁ φ₁ T N).adjugate 1 1 / (N : ℝ) ^ 2)
      Filter.atTop (nhds (a₁ ^ 2 / 4)) := by
  have hlim := ((tendsto_convGramMatrixR_0_0_div a₁ ω₁ φ₁ T hω).mul
    (tendsto_convGramMatrixR_2_2_div a₁ ω₁ φ₁ T hω)).sub
    ((tendsto_convGramMatrixR_0_2_div a₁ ω₁ φ₁ T hω).mul
      (tendsto_convGramMatrixR_2_0_div a₁ ω₁ φ₁ T hω))
  refine tendsto_congr_of_nat_pos hlim (by ring) fun N hN0 ↦ ?_
  have hadj : (convGramMatrixR a₁ ω₁ φ₁ T N).adjugate 1 1 =
      convGramMatrixR a₁ ω₁ φ₁ T N 0 0 * convGramMatrixR a₁ ω₁ φ₁ T N 2 2 -
        convGramMatrixR a₁ ω₁ φ₁ T N 0 2 * convGramMatrixR a₁ ω₁ φ₁ T N 2 0 := by
    rw [Matrix.adjugate_fin_three]; rfl
  rw [hadj]; field_simp [hN0]

/-- Normalized limit `[\mathrm{adj}(\mathbf{R}_w(N))]_{3,3} / N^4 \to a_1^2 T^2 / 12`. -/
theorem tendsto_adjugate_convGramMatrixR_2_2_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (convGramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 / (N : ℝ) ^ 4)
      Filter.atTop (nhds (a₁ ^ 2 * T ^ 2 / 12)) := by
  have hlim := ((tendsto_convGramMatrixR_0_0_div a₁ ω₁ φ₁ T hω).mul
    (tendsto_convGramMatrixR_1_1_div_cube a₁ ω₁ φ₁ T hω)).sub
    ((tendsto_convGramMatrixR_0_1_div_sq a₁ ω₁ φ₁ T hω).mul
      (tendsto_convGramMatrixR_1_0_div_sq a₁ ω₁ φ₁ T hω))
  refine tendsto_congr_of_nat_pos hlim (by ring) fun N hN0 ↦ ?_
  have hadj : (convGramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 =
      convGramMatrixR a₁ ω₁ φ₁ T N 0 0 * convGramMatrixR a₁ ω₁ φ₁ T N 1 1 -
        convGramMatrixR a₁ ω₁ φ₁ T N 0 1 * convGramMatrixR a₁ ω₁ φ₁ T N 1 0 := by
    rw [Matrix.adjugate_fin_three]; rfl
  rw [hadj]; field_simp [hN0]

/-- Normalized determinant limit `\det(\mathbf{R}_w(N)) / N^5 \to a_1^4 T^2 / 96`. -/
theorem tendsto_det_convGramMatrixR_div (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (convGramMatrixR a₁ ω₁ φ₁ T N).det / (N : ℝ) ^ 5)
      Filter.atTop (nhds (a₁ ^ 4 * T ^ 2 / 96)) := by
  have h00 := tendsto_convGramMatrixR_0_0_div a₁ ω₁ φ₁ T hω
  have h01 := tendsto_convGramMatrixR_0_1_div_sq a₁ ω₁ φ₁ T hω
  have h02 := tendsto_convGramMatrixR_0_2_div a₁ ω₁ φ₁ T hω
  have h10 := tendsto_convGramMatrixR_1_0_div_sq a₁ ω₁ φ₁ T hω
  have h11 := tendsto_convGramMatrixR_1_1_div_cube a₁ ω₁ φ₁ T hω
  have h12 := tendsto_convGramMatrixR_1_2_div_sq a₁ ω₁ φ₁ T hω
  have h20 := tendsto_convGramMatrixR_2_0_div a₁ ω₁ φ₁ T hω
  have h21 := tendsto_convGramMatrixR_2_1_div_sq a₁ ω₁ φ₁ T hω
  have h22 := tendsto_convGramMatrixR_2_2_div a₁ ω₁ φ₁ T hω
  have hlim := (((((h00.mul h11).mul h22).sub ((h00.mul h12).mul h21)).sub
    ((h01.mul h10).mul h22)).add ((h01.mul h12).mul h20)).add
    (((h02.mul h10).mul h21).sub ((h02.mul h11).mul h20))
  refine tendsto_congr_of_nat_pos hlim (by ring) fun N hN0 ↦ ?_
  rw [Matrix.det_fin_three]; field_simp [hN0]; ring

/-- Any nonsingular conventional Gram matrix `R_w(N) = J^\top J` is strictly positive definite. -/
theorem convGramMatrixR_posDef_of_det_ne_zero (a₁ ω₁ φ₁ T : ℝ) (N : ℕ)
    (hdet : (convGramMatrixR a₁ ω₁ φ₁ T N).det ≠ 0) :
    (convGramMatrixR a₁ ω₁ φ₁ T N).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨convGramMatrixR_isSymm a₁ ω₁ φ₁ T N, fun x hx ↦ ?_⟩
  let J := convJacobianMatrix a₁ ω₁ φ₁ T N
  have hquad : star x ⬝ᵥ (convGramMatrixR a₁ ω₁ φ₁ T N *ᵥ x) = ∑ k : Fin N, (J *ᵥ x) k ^ 2 := by
    rw [star_trivial, convGramMatrixR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp only [dotProduct, sq]; rfl
  rw [hquad]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hzero ↦ hx ?_
  have hJx : J *ᵥ x = 0 := by
    ext k
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hzero.symm k (Finset.mem_univ k))
  have hAx : convGramMatrixR a₁ ω₁ φ₁ T N *ᵥ x = 0 := by
    rw [convGramMatrixR, ← Matrix.mulVec_mulVec, hJx, Matrix.mulVec_zero]
  have hunit : IsUnit (convGramMatrixR a₁ ω₁ φ₁ T N).det := isUnit_iff_ne_zero.mpr hdet
  calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
    _ = ((convGramMatrixR a₁ ω₁ φ₁ T N)⁻¹ * convGramMatrixR a₁ ω₁ φ₁ T N) *ᵥ x := by
        rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (convGramMatrixR a₁ ω₁ φ₁ T N)⁻¹ *ᵥ (convGramMatrixR a₁ ω₁ φ₁ T N *ᵥ x) := by
        rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hAx, Matrix.mulVec_zero]

/-- For nonzero `a₁`, `T` and `\sin(\omega_1 T) \ne 0`, `R_w(N)` is eventually positive
definite. -/
theorem eventually_convGramMatrixR_posDef (a₁ ω₁ φ₁ T : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    ∀ᶠ N in Filter.atTop, (convGramMatrixR a₁ ω₁ φ₁ T N).PosDef := by
  have hpos : 0 < a₁ ^ 4 * T ^ 2 / 96 := by positivity
  have hev := (tendsto_det_convGramMatrixR_div a₁ ω₁ φ₁ T hω).eventually (eventually_gt_nhds hpos)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hdet hN1
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 5 := pow_pos (Nat.cast_pos.mpr (by omega)) 5
  exact convGramMatrixR_posDef_of_det_ne_zero a₁ ω₁ φ₁ T N
    ((div_pos_iff_of_pos_right hNpos).mp hdet).ne'

/-- For nonzero `a₁`, `T`, `σ` and `\sin(\omega_1 T) \ne 0`, `I_w(\underline{\theta})` is
eventually positive definite. -/
theorem eventually_convFisherMatrix_posDef (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    ∀ᶠ N in Filter.atTop, (convFisherMatrix a₁ ω₁ φ₁ T σ N).PosDef := by
  have hc : 0 < 1 / σ ^ 2 := by positivity
  filter_upwards [eventually_convGramMatrixR_posDef a₁ ω₁ φ₁ T ha₁ hT hω] with N hPos
  rw [convFisherMatrix]
  exact hPos.smul hc

/-! ## Section 4: Finite-`N` Conventional CRB Matrix, Loewner Bound, and Stoica-Nehorai Limits -/

/-- The `3 × 3` conventional Gaussian Cramér-Rao bound matrix
`\mathbf{I}_w(\underline{\theta})^{-1}`. -/
noncomputable def convCRBMatrix (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (convFisherMatrix a₁ ω₁ φ₁ T σ N)⁻¹

/-- Definitional formula for `convCRBMatrix`. -/
theorem convCRBMatrix_def (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    convCRBMatrix a₁ ω₁ φ₁ T σ N = (convFisherMatrix a₁ ω₁ φ₁ T σ N)⁻¹ := by rfl

/-- Exact scaling formula `\mathbf{I}_w(\underline{\theta})^{-1} = \sigma^2 \mathbf{R}_w(N)^{-1}`
for `σ ≠ 0`. -/
theorem convCRBMatrix_eq (a₁ ω₁ φ₁ T σ : ℝ) (hσ : σ ≠ 0) (N : ℕ) :
    convCRBMatrix a₁ ω₁ φ₁ T σ N = σ ^ 2 • (convGramMatrixR a₁ ω₁ φ₁ T N)⁻¹ := by
  rw [convCRBMatrix, convFisherMatrix]
  ext i j
  simp only [Matrix.inv_def, Matrix.det_smul, Matrix.adjugate_smul, Fintype.card_fin,
    Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  norm_num; field_simp [hσ]

/-- Finite-`N` conventional Cramér-Rao bound `\texttt{CRB}_w(a_1)` for amplitude `a₁`. -/
noncomputable def convCRB_a₁ (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : ℝ :=
  convCRBMatrix a₁ ω₁ φ₁ T σ N 0 0

/-- Evaluation formula for `convCRB_a₁`. -/
@[simp]
theorem convCRB_a₁_apply (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    convCRB_a₁ a₁ ω₁ φ₁ T σ N = convCRBMatrix a₁ ω₁ φ₁ T σ N 0 0 := by rfl

/-- Finite-`N` conventional Cramér-Rao bound `\texttt{CRB}_w(\omega_1)` for frequency `ω₁`. -/
noncomputable def convCRB_ω₁ (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : ℝ :=
  convCRBMatrix a₁ ω₁ φ₁ T σ N 1 1

/-- Evaluation formula for `convCRB_ω₁`. -/
@[simp]
theorem convCRB_ω₁_apply (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    convCRB_ω₁ a₁ ω₁ φ₁ T σ N = convCRBMatrix a₁ ω₁ φ₁ T σ N 1 1 := by rfl

/-- Finite-`N` conventional Cramér-Rao bound
`\texttt{CRB}_w(\omega_1 T) = T^2 \texttt{CRB}_w(\omega_1)` for discrete frequency. -/
noncomputable def convCRB_ω₁T (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : ℝ :=
  T ^ 2 * convCRB_ω₁ a₁ ω₁ φ₁ T σ N

/-- Evaluation formula for `convCRB_ω₁T`. -/
@[simp]
theorem convCRB_ω₁T_apply (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    convCRB_ω₁T a₁ ω₁ φ₁ T σ N = T ^ 2 * convCRB_ω₁ a₁ ω₁ φ₁ T σ N := by rfl

/-- Finite-`N` conventional Cramér-Rao bound `\texttt{CRB}_w(\varphi_1)` for phase `φ₁`. -/
noncomputable def convCRB_φ₁ (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : ℝ :=
  convCRBMatrix a₁ ω₁ φ₁ T σ N 2 2

/-- Evaluation formula for `convCRB_φ₁`. -/
@[simp]
theorem convCRB_φ₁_apply (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    convCRB_φ₁ a₁ ω₁ φ₁ T σ N = convCRBMatrix a₁ ω₁ φ₁ T σ N 2 2 := by rfl

private lemma convCRB_entry_eq_adjugate_div_det (a₁ ω₁ φ₁ T σ : ℝ) (hσ : σ ≠ 0) (N : ℕ)
    (i : Fin 3) :
    convCRBMatrix a₁ ω₁ φ₁ T σ N i i =
      σ ^ 2 * (convGramMatrixR a₁ ω₁ φ₁ T N).adjugate i i /
        (convGramMatrixR a₁ ω₁ φ₁ T N).det := by
  rw [convCRBMatrix_eq a₁ ω₁ φ₁ T σ hσ N]
  simp only [Matrix.smul_apply, Matrix.inv_def, Ring.inverse_eq_inv', smul_eq_mul]; ring

/-- Stoica-Nehorai amplitude CRB limit: `N \cdot \texttt{CRB}_w(a_1) \to 2\sigma^2`. -/
theorem tendsto_mul_convCRB_a₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * convCRB_a₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (2 * σ ^ 2)) := by
  have hdet_ne : a₁ ^ 4 * T ^ 2 / 96 ≠ 0 := by positivity
  have hquot := ((tendsto_adjugate_convGramMatrixR_0_0_div a₁ ω₁ φ₁ T hω).div
    (tendsto_det_convGramMatrixR_div a₁ ω₁ φ₁ T hω) hdet_ne).const_mul (σ ^ 2)
  refine tendsto_congr_of_nat_pos hquot (by field_simp [ha₁, hT]; ring) fun N hN0 ↦ ?_
  dsimp only [Pi.div_apply]
  rw [convCRB_a₁, convCRB_entry_eq_adjugate_div_det a₁ ω₁ φ₁ T σ hσ N 0]; field_simp [hN0]

/-- Stoica-Nehorai continuous-frequency CRB limit:
`N^3 \cdot \texttt{CRB}_w(\omega_1) \to 24\sigma^2 / (a_1^2 T^2)`. -/
theorem tendsto_cube_mul_convCRB_ω₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3 * convCRB_ω₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (24 * σ ^ 2 / (a₁ ^ 2 * T ^ 2))) := by
  have hdet_ne : a₁ ^ 4 * T ^ 2 / 96 ≠ 0 := by positivity
  have hquot := ((tendsto_adjugate_convGramMatrixR_1_1_div a₁ ω₁ φ₁ T hω).div
    (tendsto_det_convGramMatrixR_div a₁ ω₁ φ₁ T hω) hdet_ne).const_mul (σ ^ 2)
  refine tendsto_congr_of_nat_pos hquot (by field_simp [ha₁, hT]; ring) fun N hN0 ↦ ?_
  dsimp only [Pi.div_apply]
  rw [convCRB_ω₁, convCRB_entry_eq_adjugate_div_det a₁ ω₁ φ₁ T σ hσ N 1]; field_simp [hN0]

/-- Stoica-Nehorai discrete-frequency CRB limit:
`N^3 \cdot \texttt{CRB}_w(\omega_1 T) \to 24\sigma^2 / a_1^2`. -/
theorem tendsto_cube_mul_convCRB_ω₁T (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3 * convCRB_ω₁T a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (24 * σ ^ 2 / a₁ ^ 2)) := by
  have h1 := (tendsto_cube_mul_convCRB_ω₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω).const_mul (T ^ 2)
  have hval : T ^ 2 * (24 * σ ^ 2 / (a₁ ^ 2 * T ^ 2)) = 24 * σ ^ 2 / a₁ ^ 2 := by
    field_simp [ha₁, hT]
  rw [hval] at h1
  refine h1.congr fun N ↦ ?_
  rw [convCRB_ω₁T]; ring

/-- Stoica-Nehorai phase CRB limit: `N \cdot \texttt{CRB}_w(\varphi_1) \to 8\sigma^2 / a_1^2`. -/
theorem tendsto_mul_convCRB_φ₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * convCRB_φ₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (8 * σ ^ 2 / a₁ ^ 2)) := by
  have hdet_ne : a₁ ^ 4 * T ^ 2 / 96 ≠ 0 := by positivity
  have hquot := ((tendsto_adjugate_convGramMatrixR_2_2_div a₁ ω₁ φ₁ T hω).div
    (tendsto_det_convGramMatrixR_div a₁ ω₁ φ₁ T hω) hdet_ne).const_mul (σ ^ 2)
  refine tendsto_congr_of_nat_pos hquot (by field_simp [ha₁, hT]; ring) fun N hN0 ↦ ?_
  dsimp only [Pi.div_apply]
  rw [convCRB_φ₁, convCRB_entry_eq_adjugate_div_det a₁ ω₁ φ₁ T σ hσ N 2]; field_simp [hN0]

/-- Finite-`N` Loewner Cramér-Rao inequality for the conventional Gaussian single-sinusoid model,
proved directly from the Gaussian score operator `convScoreOp` with no auxiliary Fisher-matrix
bridge hypothesis. -/
theorem conv_cramerRao_loewner_bound {a₁ ω₁ φ₁ T σ : ℝ} {N : ℕ}
    (hPos : (convFisherMatrix a₁ ω₁ φ₁ T σ N).PosDef)
    {T_est : EuclideanSpace ℝ (Fin N) → (Fin 3 → ℝ)}
    (hT : ∀ i : Fin 3,
      MemLp (fun x ↦ T_est x i) 2
        (ProbabilityTheory.multivariateGaussian (convWhitenedMean a₁ ω₁ φ₁ T σ N) 1))
    (hcov : ∀ v w : Fin 3 → ℝ,
      w ⬝ᵥ v =
        ∫ x, (w ⬝ᵥ (T_est x - fun i ↦
          ∫ y, T_est y i ∂(ProbabilityTheory.multivariateGaussian
            (convWhitenedMean a₁ ω₁ φ₁ T σ N) 1))) *
          (convScoreOp a₁ ω₁ φ₁ T σ N v) x
          ∂(ProbabilityTheory.multivariateGaussian (convWhitenedMean a₁ ω₁ φ₁ T σ N) 1))
    (w : Fin 3 → ℝ) :
    w ⬝ᵥ (convCRBMatrix a₁ ω₁ φ₁ T σ N *ᵥ w) ≤
      ∫ x, (w ⬝ᵥ (T_est x - fun i ↦
        ∫ y, T_est y i ∂(ProbabilityTheory.multivariateGaussian
          (convWhitenedMean a₁ ω₁ φ₁ T σ N) 1))) ^ 2
        ∂(ProbabilityTheory.multivariateGaussian (convWhitenedMean a₁ ω₁ φ₁ T σ N) 1) := by
  have hFIM := fisherMatrix_convScoreOp a₁ ω₁ φ₁ T σ N
  have hS : (InformationTheory.fisherMatrix (convScoreOp a₁ ω₁ φ₁ T σ N)).PosDef :=
    hFIM.symm ▸ hPos
  have hcov1 : ∀ v u : Fin 3 → ℝ,
      u ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
        ∫ x, (u ⬝ᵥ (T_est x - fun i ↦
          ∫ y, T_est y i ∂(ProbabilityTheory.multivariateGaussian
            (convWhitenedMean a₁ ω₁ φ₁ T σ N) 1))) *
          (convScoreOp a₁ ω₁ φ₁ T σ N v) x
          ∂(ProbabilityTheory.multivariateGaussian (convWhitenedMean a₁ ω₁ φ₁ T σ N) 1) := by
    intro v u; rw [Matrix.one_mulVec]; exact hcov v u
  have hbound := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hS hT hcov1 w
  simpa [convCRBMatrix, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, hFIM] using hbound

end Papers.arxiv_2505_03098

end
