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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2505_03098.TrigonometricSums

/-!
# Single-Sinusoid Difference Jacobian and Gram Matrix Asymptotics

This module formalizes the single-sinusoid finite difference Jacobian
`\mathbf{Z} = [\mathbf{z}_1, \mathbf{z}_2, \mathbf{z}_3]`, its partial-derivative and
complex-exponential representations, the `3 × 3` Gram matrix
`\mathbf{R} = \mathbf{Z}^\top \mathbf{Z}`, symmetry and positive semidefiniteness of `\mathbf{R}`,
and the asymptotic characterization `\eqref{eq:RN}` of all entries of `\mathbf{R}(N)` from
Section III and Proof Box 4 (Part 1) of `arXiv:2505.03098v1`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03098

open scoped BigOperators Matrix
open Filter Asymptotics

/-! ## Section 1: Single-Sinusoid Difference Jacobian and Gram Matrix `\mathbf{R}(N)` -/

/-- The first-order finite difference of a single sinusoid
`\overline{g}[n] = a_1 \sin(\omega_1 T (n + 1) + \varphi_1) - a_1 \sin(\omega_1 T n + \varphi_1)`
(line 605 of `arXiv:2505.03098v1`). -/
noncomputable def diffSinusoid (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) : ℝ :=
  a₁ * Real.sin (ω₁ * T * ((n : ℝ) + 1) + φ₁) - a₁ * Real.sin (ω₁ * T * (n : ℝ) + φ₁)

/-- First Jacobian column entry `[\mathbf{z}_1]_n = \partial_{a_1} \overline{g}[n]`
(line 607 of `arXiv:2505.03098v1`). -/
noncomputable def jacobianCol1 (ω₁ φ₁ T : ℝ) (n : ℕ) : ℝ :=
  Real.sin (ω₁ * T * ((n : ℝ) + 1) + φ₁) - Real.sin (ω₁ * T * (n : ℝ) + φ₁)

/-- Evaluation formula for `jacobianCol1`. -/
theorem jacobianCol1_apply (ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol1 ω₁ φ₁ T n =
      Real.sin (ω₁ * T * ((n : ℝ) + 1) + φ₁) - Real.sin (ω₁ * T * (n : ℝ) + φ₁) :=
  rfl

/-- Second Jacobian column entry `[\mathbf{z}_2]_n = \partial_{\omega_1} \overline{g}[n]`
(lines 608–609 of `arXiv:2505.03098v1`). -/
noncomputable def jacobianCol2 (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) : ℝ :=
  a₁ * ((n : ℝ) * T + T) * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) -
    a₁ * ((n : ℝ) * T) * Real.cos (ω₁ * T * (n : ℝ) + φ₁)

/-- Evaluation formula for `jacobianCol2`. -/
theorem jacobianCol2_apply (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol2 a₁ ω₁ φ₁ T n =
      a₁ * ((n : ℝ) * T + T) * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) -
        a₁ * ((n : ℝ) * T) * Real.cos (ω₁ * T * (n : ℝ) + φ₁) :=
  rfl

/-- Third Jacobian column entry `[\mathbf{z}_3]_n = \partial_{\varphi_1} \overline{g}[n]`
(line 610 of `arXiv:2505.03098v1`). -/
noncomputable def jacobianCol3 (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) : ℝ :=
  a₁ * (Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) - Real.cos (ω₁ * T * (n : ℝ) + φ₁))

/-- Evaluation formula for `jacobianCol3`. -/
theorem jacobianCol3_apply (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol3 a₁ ω₁ φ₁ T n =
      a₁ * (Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) - Real.cos (ω₁ * T * (n : ℝ) + φ₁)) :=
  rfl

/-- Partial derivative `\partial_{a_1} \overline{g}[n] = [\mathbf{z}_1]_n` (line 607). -/
theorem hasDerivAt_diffSinusoid_a₁ (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    HasDerivAt (fun a ↦ diffSinusoid a ω₁ φ₁ T n) (jacobianCol1 ω₁ φ₁ T n) a₁ := by
  unfold diffSinusoid jacobianCol1
  have h1 := (hasDerivAt_id' a₁).mul_const (Real.sin (ω₁ * T * ((n : ℝ) + 1) + φ₁))
  have h2 := (hasDerivAt_id' a₁).mul_const (Real.sin (ω₁ * T * (n : ℝ) + φ₁))
  convert h1.sub h2 using 1
  ring

/-- Partial derivative `\partial_{\omega_1} \overline{g}[n] = [\mathbf{z}_2]_n` (lines 608–609). -/
theorem hasDerivAt_diffSinusoid_ω₁ (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    HasDerivAt (fun ω ↦ diffSinusoid a₁ ω φ₁ T n) (jacobianCol2 a₁ ω₁ φ₁ T n) ω₁ := by
  unfold diffSinusoid jacobianCol2
  have h1 : HasDerivAt (fun ω : ℝ ↦ ω * T * ((n : ℝ) + 1) + φ₁)
      (1 * T * ((n : ℝ) + 1)) ω₁ :=
    (((hasDerivAt_id' ω₁).mul_const T).mul_const ((n : ℝ) + 1)).add_const φ₁
  have h2 : HasDerivAt (fun ω : ℝ ↦ ω * T * (n : ℝ) + φ₁) (1 * T * (n : ℝ)) ω₁ :=
    (((hasDerivAt_id' ω₁).mul_const T).mul_const (n : ℝ)).add_const φ₁
  have h3 := ((h1.sin).const_mul a₁).sub ((h2.sin).const_mul a₁)
  convert h3 using 1
  ring

/-- Partial derivative `\partial_{\varphi_1} \overline{g}[n] = [\mathbf{z}_3]_n` (line 610). -/
theorem hasDerivAt_diffSinusoid_φ₁ (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    HasDerivAt (fun φ ↦ diffSinusoid a₁ ω₁ φ T n) (jacobianCol3 a₁ ω₁ φ₁ T n) φ₁ := by
  unfold diffSinusoid jacobianCol3
  have h1 : HasDerivAt (fun φ : ℝ ↦ ω₁ * T * ((n : ℝ) + 1) + φ) 1 φ₁ :=
    (hasDerivAt_id' φ₁).const_add (ω₁ * T * ((n : ℝ) + 1))
  have h2 : HasDerivAt (fun φ : ℝ ↦ ω₁ * T * (n : ℝ) + φ) 1 φ₁ :=
    (hasDerivAt_id' φ₁).const_add (ω₁ * T * (n : ℝ))
  have h3 := ((h1.sin).const_mul a₁).sub ((h2.sin).const_mul a₁)
  convert h3 using 1
  ring

/-- Complex-exponential imaginary-part representation of `[\mathbf{z}_1]_n` (line 607). -/
theorem jacobianCol1_eq_im (ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol1 ω₁ φ₁ T n =
      (Complex.exp (Complex.I * ((ω₁ * T * ((n : ℝ) + 1) + φ₁ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((ω₁ * T * (n : ℝ) + φ₁ : ℝ) : ℂ))).im := by
  simp only [jacobianCol1, Complex.sub_im, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

/-- Complex-exponential real-part representation of `[\mathbf{z}_2]_n` (lines 608–609). -/
theorem jacobianCol2_eq_re (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol2 a₁ ω₁ φ₁ T n =
      a₁ * (Complex.exp (Complex.I * ((ω₁ * T * ((n : ℝ) + 1) + φ₁ : ℝ) : ℂ)) *
          (((n : ℝ) * T + T : ℝ) : ℂ)).re -
        a₁ * (Complex.exp (Complex.I * ((ω₁ * T * (n : ℝ) + φ₁ : ℝ) : ℂ)) *
          (((n : ℝ) * T : ℝ) : ℂ)).re := by
  simp only [jacobianCol2, mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  ring

/-- Complex-exponential real-part representation of `[\mathbf{z}_3]_n` (line 610). -/
theorem jacobianCol3_eq_re (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol3 a₁ ω₁ φ₁ T n =
      a₁ * (Complex.exp (Complex.I * ((ω₁ * T * ((n : ℝ) + 1) + φ₁ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((ω₁ * T * (n : ℝ) + φ₁ : ℝ) : ℂ))).re := by
  simp only [jacobianCol3, Complex.sub_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

/-- The USF oversampling scaling factor `\gamma = (1 - \cos(\omega_1 T))^{-1}`
(lines 438 and 518 of `arXiv:2505.03098v1`). -/
noncomputable def usfGamma (ω₁ T : ℝ) : ℝ :=
  (1 - Real.cos (ω₁ * T))⁻¹

/-- Definitional formula `\gamma = (1 - \cos(\omega_1 T))^{-1}` for `usfGamma`. -/
theorem usfGamma_def (ω₁ T : ℝ) : usfGamma ω₁ T = (1 - Real.cos (ω₁ * T))⁻¹ :=
  rfl

/-- Column-indexed entry `[\mathbf{Z}]_{n, i}` of the single-sinusoid difference Jacobian
`\mathbf{Z} = [\mathbf{z}_1, \mathbf{z}_2, \mathbf{z}_3]` (lines 616–620). -/
noncomputable def jacobianEntry (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => jacobianCol1 ω₁ φ₁ T n
  | 1 => jacobianCol2 a₁ ω₁ φ₁ T n
  | 2 => jacobianCol3 a₁ ω₁ φ₁ T n

/-- Evaluation formula for `jacobianEntry` at index `0`. -/
@[simp]
theorem jacobianEntry_zero (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianEntry a₁ ω₁ φ₁ T n 0 = jacobianCol1 ω₁ φ₁ T n :=
  rfl

/-- Evaluation formula for `jacobianEntry` at index `1`. -/
@[simp]
theorem jacobianEntry_one (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianEntry a₁ ω₁ φ₁ T n 1 = jacobianCol2 a₁ ω₁ φ₁ T n :=
  rfl

/-- Evaluation formula for `jacobianEntry` at index `2`. -/
@[simp]
theorem jacobianEntry_two (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianEntry a₁ ω₁ φ₁ T n 2 = jacobianCol3 a₁ ω₁ φ₁ T n :=
  rfl

/-- The `3 × 3` Gram matrix `\mathbf{R}(N) = \mathbf{Z}^\top \mathbf{Z}` with entries
`[\mathbf{R}]_{i, j} = \mathbf{z}_i^\top \mathbf{z}_j` (lines 624–627 of `arXiv:2505.03098v1`). -/
noncomputable def gramMatrixR (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ∑ n ∈ Finset.Icc 1 N, jacobianEntry a₁ ω₁ φ₁ T n i * jacobianEntry a₁ ω₁ φ₁ T n j

/-- Entry formula for the `3 × 3` Gram matrix `\mathbf{R}(N)`. -/
theorem gramMatrixR_apply (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) (i j : Fin 3) :
    gramMatrixR a₁ ω₁ φ₁ T N i j =
      ∑ n ∈ Finset.Icc 1 N, jacobianEntry a₁ ω₁ φ₁ T n i * jacobianEntry a₁ ω₁ φ₁ T n j :=
  rfl

/-- The Gram matrix `\mathbf{R}(N)` is symmetric. -/
theorem gramMatrixR_isSymm (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) :
    (gramMatrixR a₁ ω₁ φ₁ T N).IsSymm := by
  ext i j
  simp [gramMatrixR, mul_comm]

/-- The Gram matrix `\mathbf{R}(N) = \mathbf{Z}^\top \mathbf{Z}` is positive semidefinite. -/
theorem gramMatrixR_posSemidef (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) :
    (gramMatrixR a₁ ω₁ φ₁ T N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (gramMatrixR_isSymm a₁ ω₁ φ₁ T N) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (gramMatrixR a₁ ω₁ φ₁ T N *ᵥ x) =
      ∑ n ∈ Finset.Icc 1 N, (∑ i : Fin 3, x i * jacobianEntry a₁ ω₁ φ₁ T n i) ^ 2 := by
    rw [star_trivial]
    dsimp [dotProduct, Matrix.mulVec, gramMatrixR]
    simp only [Fin.sum_univ_three, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hquad]
  exact Finset.sum_nonneg fun n _ ↦ sq_nonneg _

/-- The `N × 3` single-sinusoid difference Jacobian matrix
`\mathbf{Z} = [\mathbf{z}_1, \mathbf{z}_2, \mathbf{z}_3] \in \mathbb{R}^{N \times 3}`
whose `k`-th row evaluates the three partial derivatives at sample index `n = k + 1`. -/
noncomputable def jacobianMatrix (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) : Matrix (Fin N) (Fin 3) ℝ :=
  Matrix.of fun k i ↦ jacobianEntry a₁ ω₁ φ₁ T (k.1 + 1) i

/-- Entry formula for the `N × 3` Jacobian matrix `\mathbf{Z}`. -/
@[simp]
theorem jacobianMatrix_apply (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) (k : Fin N) (i : Fin 3) :
    jacobianMatrix a₁ ω₁ φ₁ T N k i = jacobianEntry a₁ ω₁ φ₁ T (k.1 + 1) i :=
  rfl

/-- Matrix factorization `\mathbf{R}(N) = \mathbf{Z}^\top \mathbf{Z}` of the `3 × 3` Gram matrix. -/
theorem gramMatrixR_eq_transpose_mul (a₁ ω₁ φ₁ T : ℝ) (N : ℕ) :
    gramMatrixR a₁ ω₁ φ₁ T N = (jacobianMatrix a₁ ω₁ φ₁ T N)ᵀ * jacobianMatrix a₁ ω₁ φ₁ T N := by
  ext i j
  rw [gramMatrixR_apply, Matrix.mul_apply]
  symm
  refine Finset.sum_bij (fun (k : Fin N) _ ↦ k.1 + 1) (fun k _ ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
  · exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.2⟩
  · exact Fin.ext (Nat.succ.inj h)
  · rcases Finset.mem_Icc.mp hn with ⟨h1, hN⟩
    exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel h1⟩

/-- The Gram matrix `\mathbf{R}(N)` is positive definite whenever `\det(\mathbf{R}(N)) \ne 0`. -/
theorem gramMatrixR_posDef_of_det_ne_zero (a₁ ω₁ φ₁ T : ℝ) (N : ℕ)
    (hdet : (gramMatrixR a₁ ω₁ φ₁ T N).det ≠ 0) :
    (gramMatrixR a₁ ω₁ φ₁ T N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gramMatrixR_isSymm a₁ ω₁ φ₁ T N) fun x hx ↦ ?_
  set Z := jacobianMatrix a₁ ω₁ φ₁ T N
  have hR : gramMatrixR a₁ ω₁ φ₁ T N = Zᵀ * Z := gramMatrixR_eq_transpose_mul a₁ ω₁ φ₁ T N
  have hq : star x ⬝ᵥ (gramMatrixR a₁ ω₁ φ₁ T N *ᵥ x) = ∑ k : Fin N, (Z *ᵥ x) k ^ 2 := by
    rw [star_trivial, hR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  refine lt_of_le_of_ne (hq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hzero ↦ hx ?_
  have hZx : Z *ᵥ x = 0 := by
    ext k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ((Z *ᵥ x) i)).mp
      (hq.symm.trans hzero.symm) k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp hk
  have hRx : gramMatrixR a₁ ω₁ φ₁ T N *ᵥ x = 0 := by
    rw [hR, ← Matrix.mulVec_mulVec, hZx, Matrix.mulVec_zero]
  have hinv := Matrix.nonsing_inv_mul (gramMatrixR a₁ ω₁ φ₁ T N) (isUnit_iff_ne_zero.mpr hdet)
  calc x = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = ((gramMatrixR a₁ ω₁ φ₁ T N)⁻¹ * gramMatrixR a₁ ω₁ φ₁ T N) *ᵥ x := by rw [hinv]
    _ = (gramMatrixR a₁ ω₁ φ₁ T N)⁻¹ *ᵥ (gramMatrixR a₁ ω₁ φ₁ T N *ᵥ x) := by
        rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hRx, Matrix.mulVec_zero]

/-! ## Section 2: Asymptotic Entries of `\mathbf{R}(N)` (`\eqref{eq:RN}`) -/

private lemma sin_add_sub_sin_sq (θ α : ℝ) :
    (Real.sin (θ + α) - Real.sin θ) ^ 2 =
      (1 - Real.cos α) + (1 - Real.cos α) * Real.cos (2 * θ + α) := by
  have h2 : 2 * θ + α = (θ + α) + θ := by ring
  rw [h2, Real.cos_add (θ + α) θ, Real.sin_add, Real.cos_add]
  linear_combination (1 - Real.cos α) * Real.sin_sq_add_cos_sq θ +
    Real.cos θ ^ 2 * Real.sin_sq_add_cos_sq α

private lemma cos_add_sub_cos_sq (θ α : ℝ) :
    (Real.cos (θ + α) - Real.cos θ) ^ 2 =
      (1 - Real.cos α) - (1 - Real.cos α) * Real.cos (2 * θ + α) := by
  have h2 : 2 * θ + α = (θ + α) + θ := by ring
  rw [h2, Real.cos_add (θ + α) θ, Real.sin_add, Real.cos_add]
  linear_combination (1 - Real.cos α) * Real.sin_sq_add_cos_sq θ +
    Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq α

private lemma sin_add_sub_sin_mul_cos_add_sub_cos (θ α : ℝ) :
    (Real.sin (θ + α) - Real.sin θ) * (Real.cos (θ + α) - Real.cos θ) =
      -(1 - Real.cos α) * Real.sin (2 * θ + α) := by
  have h2 : 2 * θ + α = (θ + α) + θ := by ring
  rw [h2, Real.sin_add (θ + α) θ, Real.sin_add, Real.cos_add]
  linear_combination -Real.sin θ * Real.cos θ * Real.sin_sq_add_cos_sq α

private lemma jacobianCol1_sq (ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol1 ω₁ φ₁ T n ^ 2 =
      (usfGamma ω₁ T)⁻¹ +
        (usfGamma ω₁ T)⁻¹ * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)) := by
  unfold jacobianCol1 usfGamma
  rw [inv_inv]
  have harg1 : ω₁ * T * ((n : ℝ) + 1) + φ₁ = (ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T := by ring
  have harg2 : (n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T) =
      2 * (ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T := by ring
  rw [harg1, harg2]
  exact sin_add_sub_sin_sq (ω₁ * T * (n : ℝ) + φ₁) (ω₁ * T)

private lemma jacobianCol3_sq (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol3 a₁ ω₁ φ₁ T n ^ 2 =
      (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 -
        (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 *
          Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)) := by
  unfold jacobianCol3 usfGamma
  rw [inv_inv, mul_pow]
  have harg1 : ω₁ * T * ((n : ℝ) + 1) + φ₁ = (ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T := by ring
  have harg2 : (n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T) =
      2 * (ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T := by ring
  rw [harg1, harg2, cos_add_sub_cos_sq (ω₁ * T * (n : ℝ) + φ₁) (ω₁ * T)]
  ring

private lemma jacobianCol1_mul_jacobianCol3 (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol1 ω₁ φ₁ T n * jacobianCol3 a₁ ω₁ φ₁ T n =
      -a₁ * (usfGamma ω₁ T)⁻¹ *
        Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)) := by
  unfold jacobianCol1 jacobianCol3 usfGamma
  rw [inv_inv]
  have harg1 : ω₁ * T * ((n : ℝ) + 1) + φ₁ = (ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T := by ring
  have harg2 : (n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T) =
      2 * (ω₁ * T * (n : ℝ) + φ₁) + ω₁ * T := by ring
  rw [harg1, harg2]
  linear_combination a₁ * sin_add_sub_sin_mul_cos_add_sub_cos (ω₁ * T * (n : ℝ) + φ₁) (ω₁ * T)

private lemma jacobianCol2_eq_add_jacobianCol3 (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol2 a₁ ω₁ φ₁ T n =
      (n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n +
        a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) := by
  unfold jacobianCol2 jacobianCol3
  ring

/-- Entry `[\mathbf{R}]_{1,1} = \gamma^{-1} N + o(N)` in `\eqref{eq:RN}` (line 432). -/
theorem gramMatrixR_entry_0_0_asymptotic (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 0 - (usfGamma ω₁ T)⁻¹ * (N : ℝ)) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ)) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have heq : (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 0 - (usfGamma ω₁ T)⁻¹ * (N : ℝ)) =
      fun N : ℕ ↦ (usfGamma ω₁ T)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)) := by
    ext N
    simp only [gramMatrixR, Matrix.of_apply, jacobianEntry, ← sq, jacobianCol1_sq,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  rw [heq]
  exact (sum_cos_isBigO_one_and_isLittleO_id (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T)
    hhalf).2.const_mul_left (usfGamma ω₁ T)⁻¹

/-- Entry `[\mathbf{R}]_{1,3} = o(N)` in `\eqref{eq:RN}` (line 434). -/
theorem gramMatrixR_entry_0_2_asymptotic (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 2) =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have heq : (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 2) =
      fun N : ℕ ↦ (-a₁ * (usfGamma ω₁ T)⁻¹) *
        ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)) := by
    ext N
    simp only [gramMatrixR, Matrix.of_apply, jacobianEntry, jacobianCol1_mul_jacobianCol3,
      ← Finset.mul_sum]
  rw [heq]
  exact (sum_sin_isBigO_one_and_isLittleO_id (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T)
    hhalf).2.const_mul_left (-a₁ * (usfGamma ω₁ T)⁻¹)

/-- Entry `[\mathbf{R}]_{3,3} = \gamma^{-1} a_1^2 N + o(N)` in `\eqref{eq:RN}` (line 438). -/
theorem gramMatrixR_entry_2_2_asymptotic (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    (fun N : ℕ ↦
        gramMatrixR a₁ ω₁ φ₁ T N 2 2 - (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * (N : ℝ)) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ)) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have heq : (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 2 2 - (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * (N : ℝ)) =
      fun N : ℕ ↦ (-(usfGamma ω₁ T)⁻¹ * a₁ ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)) := by
    ext N
    simp only [gramMatrixR, Matrix.of_apply, jacobianEntry, ← sq, jacobianCol3_sq,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  rw [heq]
  exact (sum_cos_isBigO_one_and_isLittleO_id (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T)
    hhalf).2.const_mul_left (-(usfGamma ω₁ T)⁻¹ * a₁ ^ 2)

private lemma sum_Icc_cast_id (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih]
    push_cast
    ring

private lemma sum_Icc_cast_sq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih]
    push_cast
    ring

private lemma abs_jacobianCol3_le (a₁ ω₁ φ₁ T : ℝ) (n : ℕ) :
    |jacobianCol3 a₁ ω₁ φ₁ T n| ≤ 2 * |a₁| := by
  unfold jacobianCol3
  rw [abs_mul]
  have hsub :
      |Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) - Real.cos (ω₁ * T * (n : ℝ) + φ₁)| ≤ 2 := by
    calc |Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) - Real.cos (ω₁ * T * (n : ℝ) + φ₁)|
        ≤ |Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)| + |Real.cos (ω₁ * T * (n : ℝ) + φ₁)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by ring
  linarith [mul_le_mul_of_nonneg_left hsub (abs_nonneg a₁)]

/-- Entry `[\mathbf{R}]_{2,3} = (\gamma^{-1} a_1^2 T N^2 + o(N^2)) / 2` in `\eqref{eq:RN}`
(line 437). -/
theorem gramMatrixR_entry_1_2_asymptotic (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    (fun N : ℕ ↦
        gramMatrixR a₁ ω₁ φ₁ T N 1 2 -
          (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T * (N : ℝ) ^ 2 / 2) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  refine (isBigO_and_isLittleO_of_le_pow 1
    (|(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T| / 2 +
      |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T| * (1 / |Real.sin (ω₁ * T)|) + 2 * a₁ ^ 2 * |T|)
    fun N ↦ ?_).2
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  have hN_abs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  have hdecomp : gramMatrixR a₁ ω₁ φ₁ T N 1 2 -
      (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T * (N : ℝ) ^ 2 / 2 =
      (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T * (N : ℝ) / 2 -
        (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T *
          (∑ n ∈ Finset.Icc 1 N,
            (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
        ∑ n ∈ Finset.Icc 1 N,
          a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) * jacobianCol3 a₁ ω₁ φ₁ T n := by
    simp only [gramMatrixR, Matrix.of_apply, jacobianEntry, jacobianCol2_eq_add_jacobianCol3]
    have hterm : ∀ n : ℕ,
        ((n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n +
          a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) * jacobianCol3 a₁ ω₁ φ₁ T n =
        (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T * (n : ℝ) -
          (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T *
            ((n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
          a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) * jacobianCol3 a₁ ω₁ φ₁ T n := by
      intro n
      linear_combination (n : ℝ) * T * jacobianCol3_sq a₁ ω₁ φ₁ T n
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_Icc_cast_id]
    ring
  rw [hdecomp, pow_one]
  have h1 : |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T * (N : ℝ) / 2| =
      |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T| / 2 * (N : ℝ) := by
    rw [abs_div, abs_mul ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T) (N : ℝ), hN_abs, h2_abs]
    ring
  have h2 : |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T *
      ∑ n ∈ Finset.Icc 1 N,
        (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))| ≤
      |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T| * ((1 / |Real.sin (ω₁ * T)|) * (N : ℝ)) := by
    rw [abs_mul ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa [mul_div_cancel_left₀ _ two_ne_zero] using
      abs_sum_mul_cos_le_linear N (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T) hhalf
  have h3 : |∑ n ∈ Finset.Icc 1 N,
      a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) * jacobianCol3 a₁ ω₁ φ₁ T n| ≤
      2 * a₁ ^ 2 * |T| * (N : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 N,
          |a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) * jacobianCol3 a₁ ω₁ φ₁ T n|
        ≤ ∑ _n ∈ Finset.Icc 1 N, 2 * a₁ ^ 2 * |T| := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul]
          have hc := Real.abs_cos_le_one (ω₁ * T * ((n : ℝ) + 1) + φ₁)
          have hj := abs_jacobianCol3_le a₁ ω₁ φ₁ T n
          calc |a₁| * |T| * |Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)| *
                |jacobianCol3 a₁ ω₁ φ₁ T n|
              ≤ |a₁| * |T| * 1 * (2 * |a₁|) := by
                gcongr
            _ = 2 * a₁ ^ 2 * |T| := by
                rw [← sq_abs a₁]
                ring
      _ = 2 * a₁ ^ 2 * |T| * (N : ℝ) := by
          simp
          ring
  have htri1 := abs_add_le
    ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T * (N : ℝ) / 2 -
      (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T *
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))
    (∑ n ∈ Finset.Icc 1 N,
      a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) * jacobianCol3 a₁ ω₁ φ₁ T n)
  have htri2 := abs_sub
    ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T * (N : ℝ) / 2)
    ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T *
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))
  linarith

/-- Entry `[\mathbf{R}]_{2,2} = \gamma^{-1} a_1^2 T^2 N^3 / 3 + o(N^3)` in `\eqref{eq:RN}`
(line 435). -/
theorem gramMatrixR_entry_1_1_asymptotic (a₁ ω₁ φ₁ T : ℝ) (hω : Real.sin (ω₁ * T) ≠ 0) :
    (fun N : ℕ ↦
        gramMatrixR a₁ ω₁ φ₁ T N 1 1 -
          (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (N : ℝ) ^ 3 / 3) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 3) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  refine (isBigO_and_isLittleO_of_le_pow 2
    (|(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2| +
      |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2| * (2 / |Real.sin (ω₁ * T)|) + 5 * a₁ ^ 2 * T ^ 2)
    fun N ↦ ?_).2
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  have hdecomp : gramMatrixR a₁ ω₁ φ₁ T N 1 1 -
      (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (N : ℝ) ^ 3 / 3 =
      (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * ((3 * (N : ℝ) ^ 2 + (N : ℝ)) / 6) -
        (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 *
          (∑ n ∈ Finset.Icc 1 N,
            (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
        ∑ n ∈ Finset.Icc 1 N,
          (2 * (n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n *
            (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) +
            (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2) := by
    simp only [gramMatrixR, Matrix.of_apply, jacobianEntry, ← sq, jacobianCol2_eq_add_jacobianCol3]
    have hterm : ∀ n : ℕ,
        ((n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n +
          a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2 =
        (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * (n : ℝ) ^ 2 -
          (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 *
            ((n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
          (2 * (n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n *
            (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) +
            (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2) := by
      intro n
      linear_combination (n : ℝ) ^ 2 * T ^ 2 * jacobianCol3_sq a₁ ω₁ φ₁ T n
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_Icc_cast_sq]
    ring
  rw [hdecomp]
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    rcases N.eq_zero_or_pos with rfl | hN
    · norm_num
    · have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
  have h1 : |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * ((3 * (N : ℝ) ^ 2 + (N : ℝ)) / 6)| ≤
      |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2| * (N : ℝ) ^ 2 := by
    have hnn : 0 ≤ (3 * (N : ℝ) ^ 2 + (N : ℝ)) / 6 :=
      div_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg N))
        (by norm_num)
    rw [abs_mul ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2), abs_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith
  have h2 : |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 *
      ∑ n ∈ Finset.Icc 1 N,
        (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))| ≤
      |(usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2| * ((2 / |Real.sin (ω₁ * T)|) * (N : ℝ) ^ 2) := by
    rw [abs_mul ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa [mul_div_cancel_left₀ _ two_ne_zero] using
      abs_sum_sq_mul_cos_le_sq N (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T) hhalf
  have h3 : |∑ n ∈ Finset.Icc 1 N,
      (2 * (n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n *
        (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) +
        (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2)| ≤
      5 * a₁ ^ 2 * T ^ 2 * (N : ℝ) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 N,
          |2 * (n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n *
            (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) +
            (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2|
        ≤ ∑ _n ∈ Finset.Icc 1 N, 5 * a₁ ^ 2 * T ^ 2 * (N : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := hn1.trans hnN
          have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
          refine (abs_add_le _ _).trans ?_
          have hc := Real.abs_cos_le_one (ω₁ * T * ((n : ℝ) + 1) + φ₁)
          have hj := abs_jacobianCol3_le a₁ ω₁ φ₁ T n
          have hpart1 : |2 * (n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n *
              (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁))| ≤
              4 * a₁ ^ 2 * T ^ 2 * (N : ℝ) := by
            simp only [abs_mul, h2_abs, hn_abs]
            calc 2 * (n : ℝ) * |T| * |jacobianCol3 a₁ ω₁ φ₁ T n| *
                  (|a₁| * |T| * |Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)|)
                ≤ 2 * (N : ℝ) * |T| * (2 * |a₁|) * (|a₁| * |T| * 1) := by
                  gcongr
              _ = 4 * a₁ ^ 2 * T ^ 2 * (N : ℝ) := by
                  rw [← sq_abs a₁, ← sq_abs T]
                  ring
          have hpart2 : |(a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2| ≤
              a₁ ^ 2 * T ^ 2 * (N : ℝ) := by
            rw [abs_sq, mul_pow, mul_pow]
            have hcos2 : Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) ^ 2 ≤ 1 := by
              rw [← sq_abs]
              nlinarith [abs_nonneg (Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁))]
            nlinarith [mul_nonneg (sq_nonneg a₁) (sq_nonneg T)]
          linarith
      _ = 5 * a₁ ^ 2 * T ^ 2 * (N : ℝ) ^ 2 := by
          simp
          ring
  have htri1 := abs_add_le
    ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * ((3 * (N : ℝ) ^ 2 + (N : ℝ)) / 6) -
      (usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 *
        ∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))
    (∑ n ∈ Finset.Icc 1 N,
      (2 * (n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n *
        (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) +
        (a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) ^ 2))
  have htri2 := abs_sub
    ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 * ((3 * (N : ℝ) ^ 2 + (N : ℝ)) / 6))
    ((usfGamma ω₁ T)⁻¹ * a₁ ^ 2 * T ^ 2 *
      ∑ n ∈ Finset.Icc 1 N,
        (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)))
  linarith

private lemma jacobianCol1_mul_cos_succ (ω₁ φ₁ T : ℝ) (n : ℕ) :
    jacobianCol1 ω₁ φ₁ T n * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁) =
      (Real.sin (ω₁ * T) +
        Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T))) -
        Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) / 2 := by
  unfold jacobianCol1
  set A := ω₁ * T * ((n : ℝ) + 1) + φ₁
  set B := ω₁ * T * (n : ℝ) + φ₁
  have h1 : (n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T)) = A + A := by
    dsimp [A]; ring
  have h2 : (n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T) = A + B := by
    dsimp [A, B]; ring
  have h3 : ω₁ * T = A - B := by
    dsimp [A, B]; ring
  rw [h1, h2, h3, Real.sin_add A A, Real.sin_add A B, Real.sin_sub A B]
  ring

private lemma one_sub_cos_div_abs_sin_add_abs_sin_le (α : ℝ) (hcos : 0 ≤ Real.cos α) :
    (1 - Real.cos α) / |Real.sin α| + |Real.sin α| ≤ 2 + |Real.cot α| := by
  have hc1 : Real.cos α ≤ 1 := Real.cos_le_one α
  have hsq : (1 - Real.cos α) ^ 2 ≤ |Real.sin α| ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 : 0 ≤ Real.cos α * (1 - Real.cos α) := mul_nonneg hcos (by linarith)
    rw [sq_abs]
    nlinarith
  have hle : 1 - Real.cos α ≤ |Real.sin α| := by
    by_contra! hlt
    nlinarith [abs_nonneg (Real.sin α)]
  have hdiv : (1 - Real.cos α) / |Real.sin α| ≤ 1 :=
    div_le_one_of_le₀ hle (abs_nonneg _)
  linarith [Real.abs_sin_le_one α, abs_nonneg (Real.cot α)]

/-- Entry `[\mathbf{R}]_{1,2} = O(N)` and `o(N^2)` in `\eqref{eq:RN}` (line 433). -/
theorem gramMatrixR_entry_0_1_isBigO_id_and_isLittleO_sq (a₁ ω₁ φ₁ T : ℝ)
    (hω : Real.sin (ω₁ * T) ≠ 0) :
    (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 1) =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) ∧
      (fun N : ℕ ↦ gramMatrixR a₁ ω₁ φ₁ T N 0 1) =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  simpa using isBigO_and_isLittleO_of_le_pow 1
    (|-a₁ * T * (usfGamma ω₁ T)⁻¹| * (1 / |Real.sin (ω₁ * T)|) + 2 * |a₁ * T|)
    fun N ↦ by
    have hdecomp : gramMatrixR a₁ ω₁ φ₁ T N 0 1 =
        (-a₁ * T * (usfGamma ω₁ T)⁻¹) *
          (∑ n ∈ Finset.Icc 1 N,
            (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
          ∑ n ∈ Finset.Icc 1 N,
            a₁ * T * (jacobianCol1 ω₁ φ₁ T n * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) := by
      simp only [gramMatrixR, Matrix.of_apply, jacobianEntry, jacobianCol2_eq_add_jacobianCol3]
      have hterm : ∀ n : ℕ,
          jacobianCol1 ω₁ φ₁ T n *
            ((n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n +
              a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) =
          (-a₁ * T * (usfGamma ω₁ T)⁻¹) *
            ((n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
            a₁ * T * (jacobianCol1 ω₁ φ₁ T n * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) := by
        intro n
        linear_combination (n : ℝ) * T * jacobianCol1_mul_jacobianCol3 a₁ ω₁ φ₁ T n
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdecomp, pow_one, add_mul]
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · rw [abs_mul (-a₁ * T * (usfGamma ω₁ T)⁻¹), mul_assoc |-a₁ * T * (usfGamma ω₁ T)⁻¹|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa [mul_div_cancel_left₀ _ two_ne_zero] using
        abs_sum_mul_sin_le_linear N (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T) hhalf
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ Finset.Icc 1 N,
            |a₁ * T * (jacobianCol1 ω₁ φ₁ T n * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁))|
          ≤ ∑ _n ∈ Finset.Icc 1 N, 2 * |a₁ * T| := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [abs_mul (a₁ * T), abs_mul (jacobianCol1 ω₁ φ₁ T n)]
            have hj1 : |jacobianCol1 ω₁ φ₁ T n| ≤ 2 := by
              unfold jacobianCol1
              exact (abs_sub _ _).trans
                (by linarith [Real.abs_sin_le_one (ω₁ * T * ((n : ℝ) + 1) + φ₁),
                  Real.abs_sin_le_one (ω₁ * T * (n : ℝ) + φ₁)])
            have hc := Real.abs_cos_le_one (ω₁ * T * ((n : ℝ) + 1) + φ₁)
            calc |a₁ * T| * (|jacobianCol1 ω₁ φ₁ T n| *
                  |Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)|)
                ≤ |a₁ * T| * (2 * 1) := by gcongr
              _ = 2 * |a₁ * T| := by ring
        _ = 2 * |a₁ * T| * (N : ℝ) := by
            simp
            ring

/-- Explicit upper bound
`|[\mathbf{R}]_{1,2}| \le ((2 + |\cot(\omega_1 T)|) |a_1| |T| N + o(N)) / 2`
in `\eqref{eq:RN}` (line 433) in the oversampling regime `0 ≤ \cos(\omega_1 T)`. -/
theorem gramMatrixR_entry_0_1_abs_le_cot_bound (a₁ ω₁ φ₁ T : ℝ)
    (hω : Real.sin (ω₁ * T) ≠ 0) (hcos : 0 ≤ Real.cos (ω₁ * T)) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) ∧
      ∀ N : ℕ, |gramMatrixR a₁ ω₁ φ₁ T N 0 1| ≤
        ((2 + |Real.cot (ω₁ * T)|) * |a₁| * |T| * (N : ℝ) + r N) / 2 := by
  have hhalf : Real.sin (2 * (ω₁ * T) / 2) ≠ 0 := by
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  have hc_lt_one : Real.cos (ω₁ * T) ≤ 1 := Real.cos_le_one (ω₁ * T)
  let C₀ : ℝ := |a₁| * |T| * ((1 - Real.cos (ω₁ * T)) / |Real.sin (ω₁ * T)| ^ 2 +
    2 / |Real.sin (ω₁ * T)|)
  refine ⟨fun _ ↦ C₀, ?_, fun N ↦ ?_⟩
  · simpa using (isBigO_and_isLittleO_of_le_pow (f := fun _ : ℕ ↦ C₀) 0 |C₀|
      fun N ↦ by simp).2
  · have h2_abs : |(2 : ℝ)| = 2 := by norm_num
    have hN_abs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    have hdecomp : gramMatrixR a₁ ω₁ φ₁ T N 0 1 =
        (-a₁ * T * (1 - Real.cos (ω₁ * T))) *
          (∑ n ∈ Finset.Icc 1 N,
            (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
          a₁ * T * Real.sin (ω₁ * T) * (N : ℝ) / 2 +
          (a₁ * T / 2) *
            (∑ n ∈ Finset.Icc 1 N,
              Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T)))) -
          (a₁ * T / 2) *
            (∑ n ∈ Finset.Icc 1 N,
              Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) := by
      simp only [gramMatrixR, Matrix.of_apply, jacobianEntry, jacobianCol2_eq_add_jacobianCol3]
      have hterm : ∀ n : ℕ,
          jacobianCol1 ω₁ φ₁ T n *
            ((n : ℝ) * T * jacobianCol3 a₁ ω₁ φ₁ T n +
              a₁ * T * Real.cos (ω₁ * T * ((n : ℝ) + 1) + φ₁)) =
          (-a₁ * T * (1 - Real.cos (ω₁ * T))) *
            ((n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
            a₁ * T * Real.sin (ω₁ * T) / 2 +
            (a₁ * T / 2) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T))) -
            (a₁ * T / 2) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T)) := by
        intro n
        have h13 := jacobianCol1_mul_jacobianCol3 a₁ ω₁ φ₁ T n
        unfold usfGamma at h13
        rw [inv_inv] at h13
        linear_combination (n : ℝ) * T * h13 + a₁ * T * jacobianCol1_mul_cos_succ ω₁ φ₁ T n
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    have hb1 := abs_sum_mul_sin_le_half N (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T) hhalf
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hb1
    have hb2 := abs_sum_sin_le N (2 * (ω₁ * T)) (2 * φ₁ + 2 * (ω₁ * T)) hhalf
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hb2
    have hb3 := abs_sum_sin_le N (2 * (ω₁ * T)) (2 * φ₁ + ω₁ * T) hhalf
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hb3
    have hc_sub : 0 ≤ 1 - Real.cos (ω₁ * T) := sub_nonneg.mpr hc_lt_one
    have hpart1 : |(-a₁ * T * (1 - Real.cos (ω₁ * T))) *
        ∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))| ≤
        |a₁| * |T| * (1 - Real.cos (ω₁ * T)) *
          ((N : ℝ) / (2 * |Real.sin (ω₁ * T)|) + 1 / (2 * |Real.sin (ω₁ * T)| ^ 2)) := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hc_sub]
      exact mul_le_mul_of_nonneg_left hb1 (by positivity)
    have hpart2 : |a₁ * T * Real.sin (ω₁ * T) * (N : ℝ) / 2| =
        |a₁| * |T| * |Real.sin (ω₁ * T)| * (N : ℝ) / 2 := by
      simp only [abs_div, abs_mul, hN_abs, h2_abs]
    have hpart3 : |(a₁ * T / 2) *
        ∑ n ∈ Finset.Icc 1 N,
          Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T)))| ≤
        (|a₁| * |T| / 2) * (1 / |Real.sin (ω₁ * T)|) := by
      simp only [abs_mul, abs_div, h2_abs]
      exact mul_le_mul_of_nonneg_left hb2 (by positivity)
    have hpart4 : |(a₁ * T / 2) *
        ∑ n ∈ Finset.Icc 1 N,
          Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))| ≤
        (|a₁| * |T| / 2) * (1 / |Real.sin (ω₁ * T)|) := by
      simp only [abs_mul, abs_div, h2_abs]
      exact mul_le_mul_of_nonneg_left hb3 (by positivity)
    have hcot := one_sub_cos_div_abs_sin_add_abs_sin_le (ω₁ * T) hcos
    have hcoeff : ((1 - Real.cos (ω₁ * T)) / |Real.sin (ω₁ * T)| + |Real.sin (ω₁ * T)|) *
        (|a₁| * |T| * (N : ℝ)) ≤
        (2 + |Real.cot (ω₁ * T)|) * (|a₁| * |T| * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hcot (by positivity)
    rw [hdecomp]
    have htri1 := abs_sub
      ((-a₁ * T * (1 - Real.cos (ω₁ * T))) *
        (∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
        a₁ * T * Real.sin (ω₁ * T) * (N : ℝ) / 2 +
        (a₁ * T / 2) *
          (∑ n ∈ Finset.Icc 1 N,
            Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T)))))
      ((a₁ * T / 2) *
        (∑ n ∈ Finset.Icc 1 N,
          Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))))
    have htri2 := abs_add_le
      ((-a₁ * T * (1 - Real.cos (ω₁ * T))) *
        (∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))) +
        a₁ * T * Real.sin (ω₁ * T) * (N : ℝ) / 2)
      ((a₁ * T / 2) *
        (∑ n ∈ Finset.Icc 1 N,
          Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + 2 * (ω₁ * T)))))
    have htri3 := abs_add_le
      ((-a₁ * T * (1 - Real.cos (ω₁ * T))) *
        (∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * Real.sin ((n : ℝ) * (2 * (ω₁ * T)) + (2 * φ₁ + ω₁ * T))))
      (a₁ * T * Real.sin (ω₁ * T) * (N : ℝ) / 2)
    have halg : |a₁| * |T| * (1 - Real.cos (ω₁ * T)) *
        ((N : ℝ) / (2 * |Real.sin (ω₁ * T)|) + 1 / (2 * |Real.sin (ω₁ * T)| ^ 2)) +
        |a₁| * |T| * |Real.sin (ω₁ * T)| * (N : ℝ) / 2 +
        (|a₁| * |T| / 2) * (1 / |Real.sin (ω₁ * T)|) +
        (|a₁| * |T| / 2) * (1 / |Real.sin (ω₁ * T)|) =
        (((1 - Real.cos (ω₁ * T)) / |Real.sin (ω₁ * T)| + |Real.sin (ω₁ * T)|) *
          (|a₁| * |T| * (N : ℝ)) + C₀) / 2 := by
      dsimp [C₀]
      ring
    linarith

end Papers.arxiv_2505_03098

end
