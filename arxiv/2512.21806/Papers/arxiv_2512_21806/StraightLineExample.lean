module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas P. Wiens, "Minimum Variance Designs
   With Constrained Maximum Bias", arXiv:2512.21806 (v6), https://arxiv.org/abs/2512.21806.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21806.SymmetricGrid

/-!
# Straight-Line Regression on a Symmetric Grid in $[-1, 1]$

This module formalizes the straight-line regression example of Section 4
(`\label{section: examples}`, lines 489–513) of Douglas P. Wiens, *Minimum Variance Designs With
Constrained Maximum Bias* (`arXiv:2512.21806v6`).

## Main declarations

* `Papers.«arxiv-2512.21806».uniformSimplex`: The uniform design $\xi_1 \equiv 1/N$ ($\nu = 1$),
  with $\boldsymbol{U}(\xi_1) = \boldsymbol{I}_2$, $\mathrm{MAXBIAS}(\xi_1) = 1$,
  $\mathrm{VAR}(\xi_1) = 2N$, which is uniquely $\mathrm{RBB}(b^2 = 1)$ on the simplex.
* `Papers.«arxiv-2512.21806».endpointSimplex`: The two-point endpoint design
  $\xi_0 = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_{+1}$ ($\nu = 0$), with
  $\mathrm{MAXBIAS}(\xi_0) = \max(N/2, \|\boldsymbol{x}\|^2/2) = N/2$ and
  $\mathrm{VAR}(\xi_0) = N + \|\boldsymbol{x}\|^2$, which uniquely minimizes $\mathrm{VAR}$ on
  the simplex and is $\mathrm{RBV}(s^2 = N + \|\boldsymbol{x}\|^2)$.
* `Papers.«arxiv-2512.21806».originF`, `Papers.«arxiv-2512.21806».originWeights`,
  `Papers.«arxiv-2512.21806».originDesignSet`,
  `Papers.«arxiv-2512.21806».varLoss_originWeights`,
  `Papers.«arxiv-2512.21806».maxBiasLoss_originWeights`,
  `Papers.«arxiv-2512.21806».originRegressionCounterexample`: Concrete `Fin 3`
  regression-through-the-origin realization of Remark (`\label{counter}`) on $\{-1, 0, 1\}$.
* `Papers.«arxiv-2512.21806».straightLine_N40_summary`: Specialization to the paper's $N = 40$
  symmetric design space.

## Source correspondence

From `boundedloss.tex` (`arXiv:2512.21806v6`):

* `\label{counter}` (lines 404–415): `originF`, `originWeights`, `originDesignSet`,
  `exists_unitMisspec_originF`, `varLoss_originWeights`, `maxBiasLoss_originWeights`,
  `originRegressionCounterexample`.
* `\label{section: examples}` (lines 499–502): `uniformSimplex`, `uMat_uniformSimplex`,
  `maxBiasLoss_uniformSimplex`, `varLoss_uniformSimplex`,
  `uniformSimplex_eq_of_maxBiasLoss_le_one`, `isMinimaxDesign_uniformSimplex`,
  `isRBB_uniformSimplex`.
* `\label{section: examples}` (lines 502–510): `endpointSimplex`, `uMat_endpointSimplex`,
  `maxBiasLoss_endpointSimplex`, `varLoss_endpointSimplex`,
  `varLoss_endpointSimplex_le_of_simplex`, `endpointSimplex_eq_of_varLoss_le`,
  `isMinimaxDesign_endpointSimplex`, `isRBV_endpointSimplex`.
* `\label{section: examples}` (lines 489–513): `straightLine_N40_summary`.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2512_21806

section LocalMatrixHelpers

private lemma mulVec_mul_eq {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) (v : k → ℝ) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  calc
    ∑ j, (∑ l, A i l * B l j) * v j = ∑ j, ∑ l, A i l * (B l j * v j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l, ∑ j, A i l * (B l j * v j) := Finset.sum_comm
    _ = ∑ l, A i l * ∑ j, B l j * v j :=
      Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm

private lemma maxEigenvalue_eq_of_diagonal_two {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : U.IsHermitian) {a b : ℝ} (hba : b ≤ a)
    (hdiag : U = Matrix.diagonal ![a, b]) :
    maxEigenvalue hU = a := by
  let eig := hU.eigenvectorBasis
  have hle : maxEigenvalue hU ≤ a := by
    rw [maxEigenvalue_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    let v : Fin 2 → ℝ := eig i
    have hv_norm : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have h1 : ‖eig i‖ ^ 2 = 1 := by rw [eig.orthonormal.1 i, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [v, dotProduct, Fin.sum_univ_two, sq] using h1
    have heig_eq : hU.eigenvalues i = v ⬝ᵥ (U *ᵥ v) := by
      have hmul : U *ᵥ v = hU.eigenvalues i • v := by
        simpa [v, eig] using hU.mulVec_eigenvectorBasis i
      rw [hmul, dotProduct_smul, smul_eq_mul]
      have hv_dot : v ⬝ᵥ v = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, sq] using hv_norm
      rw [hv_dot, mul_one]
    rw [heig_eq, hdiag]
    have hquad : v ⬝ᵥ (Matrix.diagonal ![a, b] *ᵥ v) = a * v 0 ^ 2 + b * v 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, sq]; ring
    rw [hquad]
    have h0 := mul_le_mul_of_nonneg_left hba (sq_nonneg (v 1))
    have h1 : a * (v 0 ^ 2 + v 1 ^ 2) = a := by rw [hv_norm, mul_one]
    linarith
  have hge : a ≤ maxEigenvalue hU := by
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he0_norm : eig.repr e0 0 ^ 2 + eig.repr e0 1 ^ 2 = 1 := by
      have h1 : ‖eig.repr e0‖ ^ 2 = 1 := by
        rw [eig.repr.norm_map e0, PiLp.norm_sq_eq_of_L2]
        simp [e0, Fin.sum_univ_two]
      rw [PiLp.norm_sq_eq_of_L2] at h1
      simpa [Fin.sum_univ_two, Real.norm_eq_abs] using h1
    have he0_sum : e0 = eig.repr e0 0 • eig 0 + eig.repr e0 1 • eig 1 := by
      simpa [Fin.sum_univ_two] using (eig.sum_repr e0).symm
    have hmul : U *ᵥ e0.ofLp =
        (eig.repr e0 0 * hU.eigenvalues 0) • (eig 0 : Fin 2 → ℝ) +
          (eig.repr e0 1 * hU.eigenvalues 1) • (eig 1 : Fin 2 → ℝ) := by
      have h0 : U *ᵥ (eig 0 : Fin 2 → ℝ) = hU.eigenvalues 0 • (eig 0 : Fin 2 → ℝ) := by
        simpa [eig] using hU.mulVec_eigenvectorBasis 0
      have h1 : U *ᵥ (eig 1 : Fin 2 → ℝ) = hU.eigenvalues 1 • (eig 1 : Fin 2 → ℝ) := by
        simpa [eig] using hU.mulVec_eigenvectorBasis 1
      have he0_lp : e0.ofLp =
          eig.repr e0 0 • (eig 0 : Fin 2 → ℝ) + eig.repr e0 1 • (eig 1 : Fin 2 → ℝ) := by
        simpa using congrArg WithLp.ofLp he0_sum
      rw [he0_lp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1,
        smul_smul, smul_smul, mul_comm (eig.repr e0 0), mul_comm (eig.repr e0 1)]
    have horth00 : (eig 0 : Fin 2 → ℝ) ⬝ᵥ (eig 0 : Fin 2 → ℝ) = 1 := by
      have h1 : ‖eig 0‖ ^ 2 = 1 := by rw [eig.orthonormal.1 0, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa using h1
    have horth11 : (eig 1 : Fin 2 → ℝ) ⬝ᵥ (eig 1 : Fin 2 → ℝ) = 1 := by
      have h1 : ‖eig 1‖ ^ 2 = 1 := by rw [eig.orthonormal.1 1, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa using h1
    have horth01 : (eig 0 : Fin 2 → ℝ) ⬝ᵥ (eig 1 : Fin 2 → ℝ) = 0 := by
      have h1 : inner ℝ (eig 0) (eig 1) = 0 :=
        eig.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      simpa using h1
    have horth10 : (eig 1 : Fin 2 → ℝ) ⬝ᵥ (eig 0 : Fin 2 → ℝ) = 0 := by
      rw [dotProduct_comm, horth01]
    have hquad_eig : e0.ofLp ⬝ᵥ (U *ᵥ e0.ofLp) =
        hU.eigenvalues 0 * eig.repr e0 0 ^ 2 + hU.eigenvalues 1 * eig.repr e0 1 ^ 2 := by
      rw [hmul]
      have he0_lp : e0.ofLp =
          eig.repr e0 0 • (eig 0 : Fin 2 → ℝ) + eig.repr e0 1 • (eig 1 : Fin 2 → ℝ) := by
        simpa using congrArg WithLp.ofLp he0_sum
      rw [he0_lp]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        horth00, horth11, horth01, horth10]
      ring
    have hquad_diag : e0.ofLp ⬝ᵥ (U *ᵥ e0.ofLp) = a := by
      rw [hdiag]
      simp [e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hquad_diag] at hquad_eig
    have hle0 : hU.eigenvalues 0 ≤ maxEigenvalue hU :=
      Finset.le_sup' hU.eigenvalues (Finset.mem_univ 0)
    have hle1 : hU.eigenvalues 1 ≤ maxEigenvalue hU :=
      Finset.le_sup' hU.eigenvalues (Finset.mem_univ 1)
    have hbound :
        hU.eigenvalues 0 * (eig.repr e0).ofLp 0 ^ 2 +
          hU.eigenvalues 1 * (eig.repr e0).ofLp 1 ^ 2 ≤
        maxEigenvalue hU * ((eig.repr e0).ofLp 0 ^ 2 + (eig.repr e0).ofLp 1 ^ 2) := by
      have h0 := mul_le_mul_of_nonneg_right hle0 (sq_nonneg ((eig.repr e0).ofLp 0))
      have h1 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg ((eig.repr e0).ofLp 1))
      linarith
    rw [he0_norm, mul_one] at hbound
    linarith
  exact le_antisymm hle hge

end LocalMatrixHelpers

section UniformDesign

/-- The continuous uniform design $\xi_{1,i} \equiv 1 / N$ on $N$ points
(`\label{section: examples}`, line 500). -/
@[expose] noncomputable def uniformSimplex (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ (N : ℝ)⁻¹

theorem uniformSimplex_def (N : ℕ) :
    uniformSimplex N = fun _ ↦ (N : ℝ)⁻¹ := rfl

theorem isSimplexWeights_uniformSimplex {N : ℕ} (hN : 1 ≤ N) :
    IsSimplexWeights (uniformSimplex N) := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp [uniformSimplex, Finset.sum_const, Finset.card_univ, mul_inv_cancel₀ hN0]

theorem rMat_uniformSimplex {N : ℕ} (hN : 2 ≤ N) :
    rMat (straightLineQ N) (uniformSimplex N) =
      (N : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [rMat_def]
  have hdiag : Matrix.diagonal (uniformSimplex N) =
      (N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [uniformSimplex, hij]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    straightLineQ_transpose_mul_self hN]

theorem rMat_uniformSimplex_det_isUnit {N : ℕ} (hN : 2 ≤ N) :
    IsUnit (rMat (straightLineQ N) (uniformSimplex N)).det := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [rMat_uniformSimplex hN, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  exact IsUnit.pow 2 (isUnit_iff_ne_zero.mpr (inv_ne_zero hN0))

theorem rMat_uniformSimplex_inv {N : ℕ} (hN : 2 ≤ N) :
    (rMat (straightLineQ N) (uniformSimplex N))⁻¹ =
      (N : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine Matrix.inv_eq_right_inv ?_
  rw [rMat_uniformSimplex hN, smul_mul_smul_comm, inv_mul_cancel₀ hN0, one_smul, Matrix.mul_one]

theorem sMat_uniformSimplex {N : ℕ} (hN : 2 ≤ N) :
    sMat (straightLineQ N) (uniformSimplex N) =
      ((N : ℝ)⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [sMat_def]
  have hdiag : Matrix.diagonal (uniformSimplex N) * Matrix.diagonal (uniformSimplex N) =
      ((N : ℝ)⁻¹ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [uniformSimplex, hij, sq]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    straightLineQ_transpose_mul_self hN]

/-- For the uniform design $\xi_1 \equiv 1/N$, $\boldsymbol{U}(\xi_1) = \boldsymbol{I}_2$
(`\label{section: examples}`, line 500). -/
theorem uMat_uniformSimplex {N : ℕ} (hN : 2 ≤ N) :
    uMat (straightLineQ N) (uniformSimplex N) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [uMat_def, rMat_uniformSimplex_inv hN, sMat_uniformSimplex hN]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_one, Matrix.mul_one]
  have hcoeff : (N : ℝ) * ((N : ℝ)⁻¹ ^ 2) * (N : ℝ) = 1 := by
    field_simp [hN0]
  rw [hcoeff, one_smul]

/-- $\mathrm{MAXBIAS}(\xi_1) = 1$ (`\label{section: examples}`, line 501). -/
theorem maxBiasLoss_uniformSimplex {N : ℕ} (hN : 3 ≤ N) :
    maxBiasLoss Measure.count (discreteSimplexMeasure (uniformSimplex N))
      (straightLineF N) = 1 := by
  have hN2 : 2 ≤ N := by omega
  rw [finite_maxBiasLoss_eq_maxEigenvalue_uMat (straightLineF N) (straightLineQ N) 1
    (straightLineQ_transpose_mul_self hN2) (fun i j ↦ by simp)
    (by simp) (isSimplexWeights_uniformSimplex (by omega)).1
    (rMat_uniformSimplex_det_isUnit hN2) (exists_unitMisspec_straightLine hN)]
  refine maxEigenvalue_eq_of_diagonal_two (uMat_isHermitian (straightLineQ N) (uniformSimplex N))
    le_rfl ?_
  rw [uMat_uniformSimplex hN2]
  ext j k
  fin_cases j <;> fin_cases k <;> simp

/-- $\mathrm{VAR}(\xi_1) = 2N$ (`\label{section: examples}`, line 502). -/
theorem varLoss_uniformSimplex {N : ℕ} (hN : 2 ≤ N) :
    varLoss Measure.count (discreteSimplexMeasure (uniformSimplex N))
      (straightLineF N) = 2 * (N : ℝ) := by
  rw [finite_varLoss_eq_trace_rMat_inv (straightLineF N) (straightLineQ N) 1
    (straightLineQ_transpose_mul_self hN) (fun i j ↦ by simp)
    (by simp) (isSimplexWeights_uniformSimplex (by omega)).1
    (rMat_uniformSimplex_det_isUnit hN)]
  rw [rMat_uniformSimplex_inv hN, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, mul_comm]
  norm_num

private lemma bgInfoMatrix_count_straightLineF_posDef {N : ℕ} (hN : 2 ≤ N) :
    (bgInfoMatrix Measure.count (straightLineF N)).PosDef := by
  rw [bgInfoMatrix_count_eq (straightLineF N) (straightLineQ N) 1
    (straightLineQ_transpose_mul_self hN) (fun i j ↦ by simp),
    Matrix.transpose_one, Matrix.one_mul]
  exact Matrix.PosDef.one

private lemma uMat_quad_eq {N : ℕ} {ξ : Fin N → ℝ}
    (hR : IsUnit (rMat (straightLineQ N) ξ).det) (e : Fin 2 → ℝ) :
    let v : Fin 2 → ℝ := (rMat (straightLineQ N) ξ)⁻¹ *ᵥ e
    let z : Fin N → ℝ := Matrix.diagonal ξ *ᵥ (straightLineQ N *ᵥ v)
    e ⬝ᵥ (uMat (straightLineQ N) ξ *ᵥ e) = z ⬝ᵥ z ∧
      (straightLineQ N)ᵀ *ᵥ z = e := by
  dsimp only
  set Q := straightLineQ N
  set R := rMat Q ξ
  let v : Fin 2 → ℝ := R⁻¹ *ᵥ e
  let z : Fin N → ℝ := Matrix.diagonal ξ *ᵥ (Q *ᵥ v)
  have hRT : Rᵀ = R := rMat_transpose Q ξ
  have hRinvT : R⁻¹ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRT]
  have hvT : (Matrix.diagonal ξ *ᵥ (Q *ᵥ v)) ⬝ᵥ (Matrix.diagonal ξ *ᵥ (Q *ᵥ v)) =
      (Q *ᵥ v) ⬝ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; ring
      · intro x _ hxi; simp [hxi.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro x _ hxi
      have h0 : ∑ x_1, (if i = x_1 then ξ i else 0) * (if x_1 = x then ξ x_1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x_1 _ ↦ ?_
        by_cases hix : i = x_1
        · subst hix; simp [hxi.symm]
        · simp [hix]
      simp only [h0, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro x _ hxi; simp [hxi.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hquad : e ⬝ᵥ (uMat Q ξ *ᵥ e) = z ⬝ᵥ z := by
    rw [uMat_def, sMat_def, mulVec_mul_eq, mulVec_mul_eq, mulVec_mul_eq, mulVec_mul_eq]
    change e ⬝ᵥ (R⁻¹ *ᵥ (Qᵀ *ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v)))) = z ⬝ᵥ z
    have h1 : e ⬝ᵥ (R⁻¹ *ᵥ (Qᵀ *ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v)))) =
        (R⁻¹ᵀ *ᵥ e) ⬝ᵥ (Qᵀ *ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v))) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      calc
        ∑ j, e j * ∑ k, R⁻¹ j k * (Qᵀ *ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v))) k =
            ∑ j, ∑ k, (R⁻¹ j k * e j) *
              (Qᵀ *ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v))) k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k, ∑ j, (R⁻¹ j k * e j) *
              (Qᵀ *ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v))) k := Finset.sum_comm
        _ = ∑ k, (∑ j, R⁻¹ j k * e j) *
              (Qᵀ *ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v))) k :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    have h2 : v ⬝ᵥ (Qᵀ *ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v))) =
        (Q *ᵥ v) ⬝ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      calc
        ∑ j, v j * ∑ i, Q i j * ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v)) i =
            ∑ j, ∑ i, (Q i j * v j) * ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v)) i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i, ∑ j, (Q i j * v j) *
              ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v)) i := Finset.sum_comm
        _ = ∑ i, (∑ j, Q i j * v j) *
              ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v)) i :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    rw [h1, hRinvT]
    change v ⬝ᵥ (Qᵀ *ᵥ ((Matrix.diagonal ξ * Matrix.diagonal ξ) *ᵥ (Q *ᵥ v))) = z ⬝ᵥ z
    rw [h2, ← hvT]
  have hQtz : Qᵀ *ᵥ z = e := by
    dsimp [z, v, R]
    rw [rMat_def, ← mulVec_mul_eq, ← mulVec_mul_eq, ← mulVec_mul_eq, ← rMat_def,
      Matrix.mul_nonsing_inv _ hR, Matrix.one_mulVec]
  exact ⟨hquad, hQtz⟩

private lemma z_eq_mulVec_of_maxEigenvalue_le_one {N : ℕ} {ξ : Fin N → ℝ}
    (hR : IsUnit (rMat (straightLineQ N) ξ).det)
    (hle : maxEigenvalue (uMat_isHermitian (straightLineQ N) ξ) ≤ 1)
    {e : Fin 2 → ℝ} (he_norm : e ⬝ᵥ e = 1)
    (hQe_norm : (straightLineQ N *ᵥ e) ⬝ᵥ (straightLineQ N *ᵥ e) = 1) :
    Matrix.diagonal ξ *ᵥ (straightLineQ N *ᵥ ((rMat (straightLineQ N) ξ)⁻¹ *ᵥ e)) =
      straightLineQ N *ᵥ e := by
  set Q := straightLineQ N
  set R := rMat Q ξ
  let v : Fin 2 → ℝ := R⁻¹ *ᵥ e
  let z : Fin N → ℝ := Matrix.diagonal ξ *ᵥ (Q *ᵥ v)
  obtain ⟨hquad, hQtz⟩ := uMat_quad_eq hR e
  have he_le : e ⬝ᵥ (uMat Q ξ *ᵥ e) ≤ 1 := by
    have hU := uMat_isHermitian Q ξ
    let eig := hU.eigenvectorBasis
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 e
    have hx0_norm : eig.repr x0 0 ^ 2 + eig.repr x0 1 ^ 2 = 1 := by
      have h1 : ‖eig.repr x0‖ ^ 2 = 1 := by
        rw [eig.repr.norm_map x0, PiLp.norm_sq_eq_of_L2]
        have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_two, sq] using he_norm
        simpa [x0, Fin.sum_univ_two, Real.norm_eq_abs] using he2
      rw [PiLp.norm_sq_eq_of_L2] at h1
      simpa [Fin.sum_univ_two, Real.norm_eq_abs] using h1
    have hx0_sum : x0 = eig.repr x0 0 • eig 0 + eig.repr x0 1 • eig 1 := by
      simpa [Fin.sum_univ_two] using (eig.sum_repr x0).symm
    have hmul : uMat Q ξ *ᵥ x0.ofLp =
        (eig.repr x0 0 * hU.eigenvalues 0) • (eig 0 : Fin 2 → ℝ) +
          (eig.repr x0 1 * hU.eigenvalues 1) • (eig 1 : Fin 2 → ℝ) := by
      have h0 : uMat Q ξ *ᵥ (eig 0 : Fin 2 → ℝ) = hU.eigenvalues 0 • (eig 0 : Fin 2 → ℝ) := by
        simpa [eig] using hU.mulVec_eigenvectorBasis 0
      have h1 : uMat Q ξ *ᵥ (eig 1 : Fin 2 → ℝ) = hU.eigenvalues 1 • (eig 1 : Fin 2 → ℝ) := by
        simpa [eig] using hU.mulVec_eigenvectorBasis 1
      have hx0_lp : x0.ofLp =
          eig.repr x0 0 • (eig 0 : Fin 2 → ℝ) + eig.repr x0 1 • (eig 1 : Fin 2 → ℝ) := by
        simpa using congrArg WithLp.ofLp hx0_sum
      rw [hx0_lp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1,
        smul_smul, smul_smul, mul_comm (eig.repr x0 0), mul_comm (eig.repr x0 1)]
    have horth00 : (eig 0 : Fin 2 → ℝ) ⬝ᵥ (eig 0 : Fin 2 → ℝ) = 1 := by
      have h1 : ‖eig 0‖ ^ 2 = 1 := by rw [eig.orthonormal.1 0, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa using h1
    have horth11 : (eig 1 : Fin 2 → ℝ) ⬝ᵥ (eig 1 : Fin 2 → ℝ) = 1 := by
      have h1 : ‖eig 1‖ ^ 2 = 1 := by rw [eig.orthonormal.1 1, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa using h1
    have horth01 : (eig 0 : Fin 2 → ℝ) ⬝ᵥ (eig 1 : Fin 2 → ℝ) = 0 := by
      have h1 : inner ℝ (eig 0) (eig 1) = 0 := eig.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      simpa using h1
    have horth10 : (eig 1 : Fin 2 → ℝ) ⬝ᵥ (eig 0 : Fin 2 → ℝ) = 0 := by
      rw [dotProduct_comm, horth01]
    have hq : e ⬝ᵥ (uMat Q ξ *ᵥ e) =
        hU.eigenvalues 0 * eig.repr x0 0 ^ 2 + hU.eigenvalues 1 * eig.repr x0 1 ^ 2 := by
      change x0.ofLp ⬝ᵥ (uMat Q ξ *ᵥ x0.ofLp) = _
      rw [hmul]
      have hx0_lp : x0.ofLp =
          eig.repr x0 0 • (eig 0 : Fin 2 → ℝ) + eig.repr x0 1 • (eig 1 : Fin 2 → ℝ) := by
        simpa using congrArg WithLp.ofLp hx0_sum
      rw [hx0_lp]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        horth00, horth11, horth01, horth10]
      ring
    have hle0 : hU.eigenvalues 0 ≤ 1 :=
      (Finset.le_sup' hU.eigenvalues (Finset.mem_univ 0)).trans hle
    have hle1 : hU.eigenvalues 1 ≤ 1 :=
      (Finset.le_sup' hU.eigenvalues (Finset.mem_univ 1)).trans hle
    have hb0 := mul_le_mul_of_nonneg_right hle0 (sq_nonneg (eig.repr x0 0))
    have hb1 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg (eig.repr x0 1))
    linarith
  have hQe_z : (Q *ᵥ e) ⬝ᵥ z = 1 := by
    have h1 : (Q *ᵥ e) ⬝ᵥ z = e ⬝ᵥ (Qᵀ *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      calc
        ∑ i, (∑ j, Q i j * e j) * z i = ∑ i, ∑ j, e j * (Q i j * z i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j, ∑ i, e j * (Q i j * z i) := Finset.sum_comm
        _ = ∑ j, e j * ∑ i, Q i j * z i :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [h1, hQtz, he_norm]
  have hdiff_sq : ∑ i : Fin N, (z i - (Q *ᵥ e) i) ^ 2 ≤ 0 := by
    have hsum_eq : (z - Q *ᵥ e) ⬝ᵥ (z - Q *ᵥ e) =
        ∑ i : Fin N, (z i - (Q *ᵥ e) i) ^ 2 := by
      simp [dotProduct, sq]
    rw [← hsum_eq]
    calc
      (z - Q *ᵥ e) ⬝ᵥ (z - Q *ᵥ e) =
          z ⬝ᵥ z - 2 * ((Q *ᵥ e) ⬝ᵥ z) + (Q *ᵥ e) ⬝ᵥ (Q *ᵥ e) := by
        simp only [dotProduct_sub, dotProduct_comm]; ring
      _ ≤ 0 := by linarith [hquad.symm.trans_le he_le, hQe_norm]
  ext i
  have hi_le : (z i - (Q *ᵥ e) i) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j - (Q *ᵥ e) j))
      (Finset.mem_univ i)).trans hdiff_sq
  nlinarith

theorem uniformSimplex_eq_of_maxBiasLoss_le_one {N : ℕ} (hN : 3 ≤ N)
    {ξ : Fin N → ℝ} (hξ : IsSimplexWeights ξ)
    (hR : IsUnit (rMat (straightLineQ N) ξ).det)
    (hle : maxBiasLoss Measure.count (discreteSimplexMeasure ξ) (straightLineF N) ≤ 1) :
    ξ = uniformSimplex N := by
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < symGridNormSq N := symGridNormSq_pos hN2
  rw [finite_maxBiasLoss_eq_maxEigenvalue_uMat (straightLineF N) (straightLineQ N) 1
    (straightLineQ_transpose_mul_self hN2) (fun i j ↦ by simp)
    (by simp) hξ.1 hR (exists_unitMisspec_straightLine hN)] at hle
  set Q := straightLineQ N
  set R := rMat Q ξ
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  have hQe0_norm : (Q *ᵥ e0) ⬝ᵥ (Q *ᵥ e0) = 1 := by
    simp [Q, e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Finset.sum_const, Finset.card_univ, ← mul_inv, Real.mul_self_sqrt hN_pos.le,
      mul_inv_cancel₀ hN_pos.ne']
  have hQe1_norm : (Q *ᵥ e1) ⬝ᵥ (Q *ᵥ e1) = 1 := by
    simp only [Q, e1, dotProduct, Matrix.mulVec, Fin.sum_univ_two, straightLineQ_apply,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, zero_add]
    have hterm : ∀ i : Fin N,
        (symGridPoint N i / Real.sqrt (symGridNormSq N)) *
          (symGridPoint N i / Real.sqrt (symGridNormSq N)) =
        symGridPoint N i ^ 2 / symGridNormSq N := by
      intro i
      rw [div_mul_div_comm, Real.mul_self_sqrt hx_pos.le, sq]
    simp_rw [hterm, ← Finset.sum_div, ← symGridNormSq_def]
    exact div_self hx_pos.ne'
  have hz0_eq := z_eq_mulVec_of_maxEigenvalue_le_one hR hle
    (by simp [e0, dotProduct, Fin.sum_univ_two]) hQe0_norm
  have hz1_eq := z_eq_mulVec_of_maxEigenvalue_le_one hR hle
    (by simp [e1, dotProduct, Fin.sum_univ_two]) hQe1_norm
  let v0 : Fin 2 → ℝ := R⁻¹ *ᵥ e0
  let v1 : Fin 2 → ℝ := R⁻¹ *ᵥ e1
  let a : ℝ := v0 0 / Real.sqrt (N : ℝ)
  let b : ℝ := v0 1 / Real.sqrt (symGridNormSq N)
  let c : ℝ := v1 0 / Real.sqrt (N : ℝ)
  let d : ℝ := v1 1 / Real.sqrt (symGridNormSq N)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hprod0 : ∀ i : Fin N, ξ i * (a + b * symGridPoint N i) = (Real.sqrt (N : ℝ))⁻¹ := by
    intro i
    have hi := congrFun hz0_eq i
    have hlhs : (Matrix.diagonal ξ *ᵥ (Q *ᵥ v0)) i = ξ i * (a + b * symGridPoint N i) := by
      simp only [a, b, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_two,
        Q, straightLineQ_apply, h10]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; ring
      · intro x _ hxi; simp [hxi.symm]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    have hrhs : (Q *ᵥ e0) i = (Real.sqrt (N : ℝ))⁻¹ := by
      simp only [Q, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, straightLineQ_apply,
        h10, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    linarith
  have hprod1 : ∀ i : Fin N,
      ξ i * (c + d * symGridPoint N i) = symGridPoint N i / Real.sqrt (symGridNormSq N) := by
    intro i
    have hi := congrFun hz1_eq i
    have hlhs : (Matrix.diagonal ξ *ᵥ (Q *ᵥ v1)) i = ξ i * (c + d * symGridPoint N i) := by
      simp only [c, d, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_two,
        Q, straightLineQ_apply, h10]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; ring
      · intro x _ hxi; simp [hxi.symm]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    have hrhs : (Q *ᵥ e1) i = symGridPoint N i / Real.sqrt (symGridNormSq N) := by
      simp only [Q, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, straightLineQ_apply,
        h10, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add]
    linarith
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtx_pos : 0 < Real.sqrt (symGridNormSq N) := Real.sqrt_pos.mpr hx_pos
  have hξ_ne : ∀ i : Fin N, ξ i ≠ 0 := by
    intro i h0
    have hp := hprod0 i
    rw [h0, zero_mul] at hp
    exact (inv_ne_zero hsqrtN_pos.ne') hp.symm
  let k : ℝ := Real.sqrt (N : ℝ) / Real.sqrt (symGridNormSq N)
  have hk_pos : 0 < k := div_pos hsqrtN_pos hsqrtx_pos
  have hquad_i : ∀ i : Fin N,
      c + d * symGridPoint N i = k * symGridPoint N i * (a + b * symGridPoint N i) := by
    intro i
    refine mul_left_cancel₀ (hξ_ne i) ?_
    rw [hprod1 i, ← mul_assoc, mul_comm (ξ i), mul_assoc, hprod0 i]
    dsimp [k]
    field_simp [hsqrtN_pos.ne', hsqrtx_pos.ne']
  have h0 := hquad_i ⟨0, by omega⟩
  have hlast := hquad_i ⟨N - 1, by omega⟩
  rw [symGridPoint_zero hN2] at h0
  rw [symGridPoint_last hN2] at hlast
  have hc_eq : c = k * b := by linarith
  have hd_eq : d = k * a := by linarith
  have h1 := hquad_i ⟨1, by omega⟩
  rw [hc_eq, hd_eq] at h1
  have hb_zero : b = 0 := by
    have hprod_zero : k * b * (1 - symGridPoint N ⟨1, by omega⟩ ^ 2) = 0 := by linarith
    have hx1_gt : -1 < symGridPoint N ⟨1, by omega⟩ := by
      rw [symGridPoint_def]
      have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hpos : 0 < 2 * ((1 : ℕ) : ℝ) / ((N : ℝ) - 1) := by positivity
      linarith
    have hx1_lt : symGridPoint N ⟨1, by omega⟩ < 1 := by
      rw [symGridPoint_def]
      have hNm1 : (2 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hdiv_le : 2 * ((1 : ℕ) : ℝ) / ((N : ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        norm_num
        linarith
      linarith
    have h1_sub_ne : 1 - symGridPoint N ⟨1, by omega⟩ ^ 2 ≠ 0 := by nlinarith
    rcases mul_eq_zero.mp hprod_zero with hkb | hsq0
    · rcases mul_eq_zero.mp hkb with hk0 | hb0
      · exact (hk_pos.ne' hk0).elim
      · exact hb0
    · exact (h1_sub_ne hsq0).elim
  have ha_eq : a = Real.sqrt (N : ℝ) := by
    have hsum_prod : ∑ i : Fin N, ξ i * (a + b * symGridPoint N i) =
        (N : ℝ) * (Real.sqrt (N : ℝ))⁻¹ := by
      simp_rw [hprod0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hb_zero, zero_mul, add_zero, ← Finset.sum_mul, hξ.2, one_mul] at hsum_prod
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt hN_pos.le
    rw [hsum_prod]
    field_simp [hsqrtN_pos.ne']
    linarith
  ext i
  have hpi := hprod0 i
  rw [hb_zero, zero_mul, add_zero, ha_eq] at hpi
  have hξi : ξ i = (Real.sqrt (N : ℝ))⁻¹ / Real.sqrt (N : ℝ) := by
    rw [eq_div_iff hsqrtN_pos.ne']
    exact hpi
  rw [hξi, uniformSimplex, div_eq_mul_inv, ← mul_inv, Real.mul_self_sqrt hN_pos.le]

/-- At $\nu = 1$, $\xi_1 \equiv 1/N$ is a minimax design over all candidate designs with bounded
conditional bias, and is uniquely $\mathrm{RBB}(b^2 = 1)$ on the simplex
(`\label{section: examples}`, lines 499–509). -/
theorem isMinimaxDesign_uniformSimplex {N : ℕ} (hN : 3 ≤ N)
    (C : Set (Measure (Fin N)))
    (hC_bdd : ∀ η ∈ C, BddAbove (Set.range
      fun ψ₀ : {ψ₀ : Fin N → ℝ // IsUnitMisspec Measure.count (straightLineF N) ψ₀} ↦
        condBias Measure.count η (straightLineF N) ψ₀.1))
    (hmem : discreteSimplexMeasure (uniformSimplex N) ∈ C) :
    IsMinimaxDesign C
      (fun η ↦ varLoss Measure.count η (straightLineF N))
      (fun η ↦ maxBiasLoss Measure.count η (straightLineF N))
      1 (discreteSimplexMeasure (uniformSimplex N)) := by
  have hN2 : 2 ≤ N := by omega
  rw [isMinimaxDesign_one_iff]
  refine ⟨hmem, fun η hη ↦ ?_⟩
  rw [maxBiasLoss_uniformSimplex hN]
  exact one_le_maxBiasLoss (bgInfoMatrix_count_straightLineF_posDef hN2)
    (exists_unitMisspec_straightLine hN) (hC_bdd η hη)

theorem isRBB_uniformSimplex {N : ℕ} (hN : 3 ≤ N)
    (C : Set (Measure (Fin N)))
    (hC_sub : ∀ η ∈ C, ∃ ξ : Fin N → ℝ, IsSimplexWeights ξ ∧
      IsUnit (rMat (straightLineQ N) ξ).det ∧ η = discreteSimplexMeasure ξ)
    (hmem : discreteSimplexMeasure (uniformSimplex N) ∈ C) :
    IsRBB C
      (fun η ↦ varLoss Measure.count η (straightLineF N))
      (fun η ↦ maxBiasLoss Measure.count η (straightLineF N))
      1 (discreteSimplexMeasure (uniformSimplex N)) := by
  refine ⟨hmem, le_of_eq (maxBiasLoss_uniformSimplex hN), fun η hη hbias ↦ ?_⟩
  obtain ⟨ξ, hξ, hR, rfl⟩ := hC_sub η hη
  rw [uniformSimplex_eq_of_maxBiasLoss_le_one hN hξ hR hbias]

end UniformDesign

section EndpointDesign

/-- The two-point endpoint design $\xi_0 = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_{+1}$
putting mass $1/2$ at $x_0 = -1$ and $x_{N-1} = +1$ (`\label{section: examples}`, line 503). -/
@[expose] noncomputable def endpointSimplex (N : ℕ) : Fin N → ℝ :=
  fun i ↦ if i.1 = 0 ∨ i.1 = N - 1 then (1 / 2 : ℝ) else 0

theorem endpointSimplex_def (N : ℕ) :
    endpointSimplex N = fun i ↦ if i.1 = 0 ∨ i.1 = N - 1 then (1 / 2 : ℝ) else 0 := rfl

private lemma sum_endpointSimplex_mul {N : ℕ} (hN : 2 ≤ N) (g : Fin N → ℝ) :
    ∑ i : Fin N, endpointSimplex N i * g i =
      (g ⟨0, by omega⟩ + g ⟨N - 1, by omega⟩) / 2 := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨N - 1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    dsimp [i0, i1] at this
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin N)))]
  · rw [Finset.sum_pair hne]
    simp only [endpointSimplex, i0, i1, true_or, or_true, ↓reduceIte]
    ring
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1] at hi
    push Not at hi
    simp [endpointSimplex, hi.1, hi.2]

theorem isSimplexWeights_endpointSimplex {N : ℕ} (hN : 2 ≤ N) :
    IsSimplexWeights (endpointSimplex N) := by
  refine ⟨fun i ↦ by dsimp [endpointSimplex]; split_ifs <;> norm_num, ?_⟩
  have h := sum_endpointSimplex_mul hN (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  linarith

theorem rMat_endpointSimplex {N : ℕ} (hN : 2 ≤ N) :
    rMat (straightLineQ N) (endpointSimplex N) =
      Matrix.diagonal ![(N : ℝ)⁻¹, (symGridNormSq N)⁻¹] := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < symGridNormSq N := symGridNormSq_pos hN
  ext j k
  rw [rMat_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  have hinner : ∀ i : Fin N,
      (∑ l : Fin N, straightLineQ N l j * (if l = i then endpointSimplex N l else 0)) *
        straightLineQ N i k =
      endpointSimplex N i * (straightLineQ N i j * straightLineQ N i k) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro l _ hli; simp [hli]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hinner]
  rw [sum_endpointSimplex_mul hN]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  fin_cases j <;> fin_cases k
  · simp only [straightLineQ_apply, Fin.zero_eta, ↓reduceIte, Matrix.cons_val_zero]
    rw [← mul_inv, Real.mul_self_sqrt hN_pos.le]
    ring
  · simp only [straightLineQ_apply, Fin.zero_eta, Fin.mk_one, h10, h01, ↓reduceIte]
    rw [symGridPoint_zero hN, symGridPoint_last hN]
    ring
  · simp only [straightLineQ_apply, Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte]
    rw [symGridPoint_zero hN, symGridPoint_last hN]
    ring
  · simp only [straightLineQ_apply, Fin.mk_one, h10, ↓reduceIte, Matrix.cons_val_one]
    rw [symGridPoint_zero hN, symGridPoint_last hN]
    have hsq : Real.sqrt (symGridNormSq N) * Real.sqrt (symGridNormSq N) = symGridNormSq N :=
      Real.mul_self_sqrt hx_pos.le
    calc
      ((-1 / Real.sqrt (symGridNormSq N)) * (-1 / Real.sqrt (symGridNormSq N)) +
          (1 / Real.sqrt (symGridNormSq N)) * (1 / Real.sqrt (symGridNormSq N))) / 2 =
        (2 / (Real.sqrt (symGridNormSq N) * Real.sqrt (symGridNormSq N))) / 2 := by ring
      _ = (symGridNormSq N)⁻¹ := by rw [hsq]; field_simp [hx_pos.ne']

theorem rMat_endpointSimplex_det_isUnit {N : ℕ} (hN : 2 ≤ N) :
    IsUnit (rMat (straightLineQ N) (endpointSimplex N)).det := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < symGridNormSq N := symGridNormSq_pos hN
  rw [rMat_endpointSimplex hN, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact IsUnit.mul (isUnit_iff_ne_zero.mpr (inv_ne_zero hN_pos.ne'))
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hx_pos.ne'))

theorem rMat_endpointSimplex_inv {N : ℕ} (hN : 2 ≤ N) :
    (rMat (straightLineQ N) (endpointSimplex N))⁻¹ =
      Matrix.diagonal ![(N : ℝ), symGridNormSq N] := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < symGridNormSq N := symGridNormSq_pos hN
  refine Matrix.inv_eq_right_inv ?_
  rw [rMat_endpointSimplex hN, Matrix.diagonal_mul_diagonal]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [inv_mul_cancel₀ hN_pos.ne', inv_mul_cancel₀ hx_pos.ne']

theorem sMat_endpointSimplex {N : ℕ} (hN : 2 ≤ N) :
    sMat (straightLineQ N) (endpointSimplex N) =
      Matrix.diagonal ![(2 * (N : ℝ))⁻¹, (2 * symGridNormSq N)⁻¹] := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < symGridNormSq N := symGridNormSq_pos hN
  ext j k
  rw [sMat_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  have hinner : ∀ i : Fin N,
      (∑ l : Fin N, straightLineQ N l j *
        (∑ m : Fin N, (if l = m then endpointSimplex N l else 0) *
          (if m = i then endpointSimplex N m else 0))) *
        straightLineQ N i k =
      endpointSimplex N i *
        (endpointSimplex N i * (straightLineQ N i j * straightLineQ N i k)) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; ring
      · intro m _ hmi; simp [hmi]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro l _ hli
      have h0 : ∑ m : Fin N, (if l = m then endpointSimplex N l else 0) *
          (if m = i then endpointSimplex N m else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hlm : l = m
        · subst hlm; simp [hli]
        · simp [hlm]
      rw [h0, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hinner]
  rw [sum_endpointSimplex_mul hN]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  fin_cases j <;> fin_cases k
  · simp only [endpointSimplex, true_or, or_true, ↓reduceIte, straightLineQ_apply, Fin.zero_eta,
      Matrix.cons_val_zero]
    rw [← mul_inv, Real.mul_self_sqrt hN_pos.le]
    field_simp [hN_pos.ne']
    ring
  · simp only [endpointSimplex, true_or, or_true, ↓reduceIte, straightLineQ_apply, Fin.zero_eta,
      Fin.mk_one, h10, h01]
    rw [symGridPoint_zero hN, symGridPoint_last hN]
    ring
  · simp only [endpointSimplex, true_or, or_true, ↓reduceIte, straightLineQ_apply, Fin.zero_eta,
      Fin.mk_one, h10]
    rw [symGridPoint_zero hN, symGridPoint_last hN]
    ring
  · simp only [endpointSimplex, true_or, or_true, ↓reduceIte, straightLineQ_apply, Fin.mk_one,
      h10, Matrix.cons_val_one]
    rw [symGridPoint_zero hN, symGridPoint_last hN]
    have hsq : Real.sqrt (symGridNormSq N) * Real.sqrt (symGridNormSq N) = symGridNormSq N :=
      Real.mul_self_sqrt hx_pos.le
    calc
      (1 / 2 * ((-1 / Real.sqrt (symGridNormSq N)) * (-1 / Real.sqrt (symGridNormSq N))) +
          1 / 2 * ((1 / Real.sqrt (symGridNormSq N)) * (1 / Real.sqrt (symGridNormSq N)))) / 2 =
        (1 / (Real.sqrt (symGridNormSq N) * Real.sqrt (symGridNormSq N))) / 2 := by ring
      _ = (2 * symGridNormSq N)⁻¹ := by rw [hsq]; field_simp [hx_pos.ne']

/-- $\boldsymbol{U}(\xi_0) = \mathrm{diag}(N/2, \|\boldsymbol{x}\|^2/2)$
(`\label{section: examples}`, lines 505–506). -/
theorem uMat_endpointSimplex {N : ℕ} (hN : 2 ≤ N) :
    uMat (straightLineQ N) (endpointSimplex N) =
      Matrix.diagonal ![(N : ℝ) / 2, symGridNormSq N / 2] := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < symGridNormSq N := symGridNormSq_pos hN
  rw [uMat_def, rMat_endpointSimplex_inv hN, sMat_endpointSimplex hN,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext j k
  fin_cases j <;> fin_cases k <;> simp <;> field_simp [hN_pos.ne', hx_pos.ne']

/-- $\mathrm{MAXBIAS}(\xi_0) = \max(N/2, \|\boldsymbol{x}\|^2/2) = N/2$
(`\label{section: examples}`, lines 505–506). -/
theorem maxBiasLoss_endpointSimplex {N : ℕ} (hN : 3 ≤ N) :
    maxBiasLoss Measure.count (discreteSimplexMeasure (endpointSimplex N))
      (straightLineF N) = (N : ℝ) / 2 := by
  have hN2 : 2 ≤ N := by omega
  rw [finite_maxBiasLoss_eq_maxEigenvalue_uMat (straightLineF N) (straightLineQ N) 1
    (straightLineQ_transpose_mul_self hN2) (fun i j ↦ by simp)
    (by simp) (isSimplexWeights_endpointSimplex hN2).1
    (rMat_endpointSimplex_det_isUnit hN2) (exists_unitMisspec_straightLine hN)]
  refine maxEigenvalue_eq_of_diagonal_two
    (uMat_isHermitian (straightLineQ N) (endpointSimplex N))
    (by linarith [symGridNormSq_le_nat hN2])
    (uMat_endpointSimplex hN2)

/-- $\mathrm{VAR}(\xi_0) = N + \|\boldsymbol{x}\|^2$ (`\label{section: examples}`, line 507). -/
theorem varLoss_endpointSimplex {N : ℕ} (hN : 2 ≤ N) :
    varLoss Measure.count (discreteSimplexMeasure (endpointSimplex N))
      (straightLineF N) = (N : ℝ) + symGridNormSq N := by
  rw [finite_varLoss_eq_trace_rMat_inv (straightLineF N) (straightLineQ N) 1
    (straightLineQ_transpose_mul_self hN) (fun i j ↦ by simp)
    (by simp) (isSimplexWeights_endpointSimplex hN).1
    (rMat_endpointSimplex_det_isUnit hN)]
  rw [rMat_endpointSimplex_inv hN, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp

private lemma rMat_straightLine_entries {N : ℕ} (hN : 2 ≤ N) {ξ : Fin N → ℝ}
    (hξ : IsSimplexWeights ξ) :
    let R := rMat (straightLineQ N) ξ
    R 0 0 = (N : ℝ)⁻¹ ∧
      R 1 0 = R 0 1 ∧
      R 0 1 = (∑ i : Fin N, ξ i * symGridPoint N i) /
        (Real.sqrt (N : ℝ) * Real.sqrt (symGridNormSq N)) ∧
      R 1 1 = (∑ i : Fin N, ξ i * symGridPoint N i ^ 2) / symGridNormSq N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < symGridNormSq N := symGridNormSq_pos hN
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rMat_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hinner : ∀ i : Fin N,
        (∑ l : Fin N, straightLineQ N l 0 * (if l = i then ξ l else 0)) *
          straightLineQ N i 0 =
        ξ i * (N : ℝ)⁻¹ := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, straightLineQ_apply]
        rw [mul_comm (Real.sqrt (N : ℝ))⁻¹ (ξ i), mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hN_pos.le]
      · intro l _ hli; simp [hli]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hinner, ← Finset.sum_mul, hξ.2, one_mul]
  · have := congrFun (congrFun (rMat_transpose (straightLineQ N) ξ) 0) 1
    simpa using this
  · simp only [rMat_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hinner : ∀ i : Fin N,
        (∑ l : Fin N, straightLineQ N l 0 * (if l = i then ξ l else 0)) *
          straightLineQ N i 1 =
        (ξ i * symGridPoint N i) / (Real.sqrt (N : ℝ) * Real.sqrt (symGridNormSq N)) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, straightLineQ_apply, h10]
        ring
      · intro l _ hli; simp [hli]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hinner, ← Finset.sum_div]
  · simp only [rMat_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hinner : ∀ i : Fin N,
        (∑ l : Fin N, straightLineQ N l 1 * (if l = i then ξ l else 0)) *
          straightLineQ N i 1 =
        (ξ i * symGridPoint N i ^ 2) / symGridNormSq N := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, straightLineQ_apply, h10]
        have hsq : Real.sqrt (symGridNormSq N) * Real.sqrt (symGridNormSq N) = symGridNormSq N :=
          Real.mul_self_sqrt hx_pos.le
        calc
          (symGridPoint N i / Real.sqrt (symGridNormSq N) * ξ i) *
              (symGridPoint N i / Real.sqrt (symGridNormSq N)) =
            (ξ i * symGridPoint N i ^ 2) /
              (Real.sqrt (symGridNormSq N) * Real.sqrt (symGridNormSq N)) := by ring
          _ = (ξ i * symGridPoint N i ^ 2) / symGridNormSq N := by rw [hsq]
      · intro l _ hli; simp [hli]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hinner, ← Finset.sum_div]

private lemma rMat_straightLine_psd {N : ℕ} {ξ : Fin N → ℝ} (hξ : IsSimplexWeights ξ)
    (w : Fin 2 → ℝ) :
    0 ≤ w ⬝ᵥ (rMat (straightLineQ N) ξ *ᵥ w) := by
  have hquad : w ⬝ᵥ (rMat (straightLineQ N) ξ *ᵥ w) =
      ∑ x : Fin N, ξ x * (straightLineQ N *ᵥ w) x ^ 2 := by
    have hterm : ∀ a b : Fin 2,
        (∑ j : Fin N, (∑ j_1 : Fin N, straightLineQ N j_1 a * if j_1 = j then ξ j_1 else 0) *
          straightLineQ N j b) =
        ∑ x : Fin N, ξ x * straightLineQ N x a * straightLineQ N x b := by
      intro a b
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]; ring
      · intro l _ hlj; simp [hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    simp only [rMat_def, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, sq, hterm, mul_add]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hquad]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hξ.1 i) (sq_nonneg _)

/-- Global variance optimality and uniqueness of
$\xi_0 = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_{+1}$ over all invertible simplex designs
on the symmetric grid (`\label{section: examples}`, lines 502–510). -/
theorem varLoss_endpointSimplex_le_of_simplex {N : ℕ} (hN : 2 ≤ N)
    {ξ : Fin N → ℝ} (hξ : IsSimplexWeights ξ)
    (hR : IsUnit (rMat (straightLineQ N) ξ).det) :
    varLoss Measure.count (discreteSimplexMeasure (endpointSimplex N)) (straightLineF N) ≤
      varLoss Measure.count (discreteSimplexMeasure ξ) (straightLineF N) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < symGridNormSq N := symGridNormSq_pos hN
  rw [varLoss_endpointSimplex hN,
    finite_varLoss_eq_trace_rMat_inv (straightLineF N) (straightLineQ N) 1
      (straightLineQ_transpose_mul_self hN) (fun i j ↦ by simp)
      (by simp) hξ.1 hR]
  obtain ⟨hR00, hR_symm, _, hR11⟩ := rMat_straightLine_entries hN hξ
  set R := rMat (straightLineQ N) ξ
  have hR11_nonneg : 0 ≤ R 1 1 := by
    rw [hR11]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hξ.1 i) (sq_nonneg _)) hx_pos.le
  have hR11_le : R 1 1 ≤ (symGridNormSq N)⁻¹ := by
    rw [hR11, div_le_iff₀ hx_pos, inv_mul_cancel₀ hx_pos.ne']
    calc
      ∑ i : Fin N, ξ i * symGridPoint N i ^ 2 ≤ ∑ i : Fin N, ξ i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (symGridPoint_sq_le_one hN i) (hξ.1 i)
      _ = 1 := by simp [hξ.2]
  have hdet_eq : R.det = R 0 0 * R 1 1 - R 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hR_symm, sq]
  have hdet_ne : R.det ≠ 0 := isUnit_iff_ne_zero.mp hR
  have ha_pos : 0 < R 0 0 := by rw [hR00]; exact inv_pos.mpr hN_pos
  have hdet_pos : 0 < R.det := by
    let w : Fin 2 → ℝ := ![-R 0 1, R 0 0]
    have hw_nn := rMat_straightLine_psd hξ w
    have hw_val : w ⬝ᵥ (R *ᵥ w) = R 0 0 * R.det := by
      rw [hdet_eq]
      simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hR_symm]
      ring
    rw [hw_val] at hw_nn
    have hdet_nn : 0 ≤ R.det := nonneg_of_mul_nonneg_right hw_nn ha_pos
    exact lt_of_le_of_ne hdet_nn hdet_ne.symm
  have hdet_le : R.det ≤ R 0 0 * R 1 1 := by
    rw [hdet_eq]
    linarith [sq_nonneg (R 0 1)]
  have hd_pos : 0 < R 1 1 := by
    by_contra hle0
    push Not at hle0
    have hd0 : R 1 1 = 0 := le_antisymm hle0 hR11_nonneg
    rw [hd0, mul_zero] at hdet_le
    linarith
  have htrace_eq : Matrix.trace R⁻¹ = (R 0 0 + R 1 1) / R.det := by
    rw [Matrix.inv_def, Matrix.trace_smul, smul_eq_mul, Matrix.adjugate_fin_two,
      Matrix.trace_fin_two]
    simp only [Ring.inverse_eq_inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_eq_inv_mul]
    ring
  rw [htrace_eq]
  have hstep1 : (N : ℝ) + symGridNormSq N ≤ (R 0 0)⁻¹ + (R 1 1)⁻¹ := by
    have h0 : (R 0 0)⁻¹ = (N : ℝ) := by rw [hR00, inv_inv]
    have h1 : symGridNormSq N ≤ (R 1 1)⁻¹ := by
      rw [← inv_inv (symGridNormSq N)]
      exact inv_anti₀ hd_pos hR11_le
    linarith
  have hstep2 : (R 0 0)⁻¹ + (R 1 1)⁻¹ = (R 0 0 + R 1 1) / (R 0 0 * R 1 1) := by
    field_simp [ha_pos.ne', hd_pos.ne']
    ring
  have hstep3 : (R 0 0 + R 1 1) / (R 0 0 * R 1 1) ≤ (R 0 0 + R 1 1) / R.det :=
    div_le_div_of_nonneg_left (by linarith) hdet_pos hdet_le
  linarith

theorem endpointSimplex_eq_of_varLoss_le {N : ℕ} (hN : 2 ≤ N)
    {ξ : Fin N → ℝ} (hξ : IsSimplexWeights ξ)
    (hR : IsUnit (rMat (straightLineQ N) ξ).det)
    (hle : varLoss Measure.count (discreteSimplexMeasure ξ) (straightLineF N) ≤
      varLoss Measure.count (discreteSimplexMeasure (endpointSimplex N)) (straightLineF N)) :
    ξ = endpointSimplex N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < symGridNormSq N := symGridNormSq_pos hN
  rw [varLoss_endpointSimplex hN,
    finite_varLoss_eq_trace_rMat_inv (straightLineF N) (straightLineQ N) 1
      (straightLineQ_transpose_mul_self hN) (fun i j ↦ by simp)
      (by simp) hξ.1 hR] at hle
  obtain ⟨hR00, hR_symm, hR01, hR11⟩ := rMat_straightLine_entries hN hξ
  set R := rMat (straightLineQ N) ξ
  have hR11_nonneg : 0 ≤ R 1 1 := by
    rw [hR11]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hξ.1 i) (sq_nonneg _)) hx_pos.le
  have hR11_le : R 1 1 ≤ (symGridNormSq N)⁻¹ := by
    rw [hR11, div_le_iff₀ hx_pos, inv_mul_cancel₀ hx_pos.ne']
    calc
      ∑ i : Fin N, ξ i * symGridPoint N i ^ 2 ≤ ∑ i : Fin N, ξ i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (symGridPoint_sq_le_one hN i) (hξ.1 i)
      _ = 1 := by simp [hξ.2]
  have hdet_eq : R.det = R 0 0 * R 1 1 - R 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hR_symm, sq]
  have hdet_ne : R.det ≠ 0 := isUnit_iff_ne_zero.mp hR
  have ha_pos : 0 < R 0 0 := by rw [hR00]; exact inv_pos.mpr hN_pos
  have hdet_pos : 0 < R.det := by
    let w : Fin 2 → ℝ := ![-R 0 1, R 0 0]
    have hw_nn := rMat_straightLine_psd hξ w
    have hw_val : w ⬝ᵥ (R *ᵥ w) = R 0 0 * R.det := by
      rw [hdet_eq]
      simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hR_symm]
      ring
    rw [hw_val] at hw_nn
    have hdet_nn : 0 ≤ R.det := nonneg_of_mul_nonneg_right hw_nn ha_pos
    exact lt_of_le_of_ne hdet_nn hdet_ne.symm
  have hdet_le : R.det ≤ R 0 0 * R 1 1 := by
    rw [hdet_eq]
    linarith [sq_nonneg (R 0 1)]
  have hd_pos : 0 < R 1 1 := by
    by_contra hle0
    push Not at hle0
    have hd0 : R 1 1 = 0 := le_antisymm hle0 hR11_nonneg
    rw [hd0, mul_zero] at hdet_le
    linarith
  have htrace_eq : Matrix.trace R⁻¹ = (R 0 0 + R 1 1) / R.det := by
    rw [Matrix.inv_def, Matrix.trace_smul, smul_eq_mul, Matrix.adjugate_fin_two,
      Matrix.trace_fin_two]
    simp only [Ring.inverse_eq_inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_eq_inv_mul]
    ring
  rw [htrace_eq] at hle
  have hstep1 : (N : ℝ) + symGridNormSq N ≤ (R 0 0)⁻¹ + (R 1 1)⁻¹ := by
    have h0 : (R 0 0)⁻¹ = (N : ℝ) := by rw [hR00, inv_inv]
    have h1 : symGridNormSq N ≤ (R 1 1)⁻¹ := by
      rw [← inv_inv (symGridNormSq N)]
      exact inv_anti₀ hd_pos hR11_le
    linarith
  have hstep2 : (R 0 0)⁻¹ + (R 1 1)⁻¹ = (R 0 0 + R 1 1) / (R 0 0 * R 1 1) := by
    field_simp [ha_pos.ne', hd_pos.ne']
    ring
  have hstep3 : (R 0 0 + R 1 1) / (R 0 0 * R 1 1) ≤ (R 0 0 + R 1 1) / R.det :=
    div_le_div_of_nonneg_left (by linarith) hdet_pos hdet_le
  have hR11_eq : R 1 1 = (symGridNormSq N)⁻¹ := by
    have hinv_eq : symGridNormSq N = (R 1 1)⁻¹ := by
      have h0 : (R 0 0)⁻¹ = (N : ℝ) := by rw [hR00, inv_inv]
      linarith
    rw [← inv_inv (R 1 1), ← hinv_eq]
  have hdet_eq_prod : R.det = R 0 0 * R 1 1 := by
    have hdiv_eq : (R 0 0 + R 1 1) / (R 0 0 * R 1 1) = (R 0 0 + R 1 1) / R.det := by linarith
    have hsum_pos : 0 < R 0 0 + R 1 1 := by linarith
    rw [div_eq_div_iff (mul_ne_zero ha_pos.ne' hd_pos.ne') hdet_ne] at hdiv_eq
    exact mul_left_cancel₀ hsum_pos.ne' (by linarith)
  have hR01_zero : R 0 1 = 0 := by
    have hsq0 : R 0 1 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  have hsum_one_sub_sq : ∑ i : Fin N, ξ i * (1 - symGridPoint N i ^ 2) = 0 := by
    have hsq_sum : ∑ i : Fin N, ξ i * symGridPoint N i ^ 2 = 1 := by
      rw [hR11, div_eq_iff hx_pos.ne', inv_mul_cancel₀ hx_pos.ne'] at hR11_eq
      exact hR11_eq
    calc
      ∑ i : Fin N, ξ i * (1 - symGridPoint N i ^ 2) =
          (∑ i : Fin N, ξ i) - ∑ i : Fin N, ξ i * symGridPoint N i ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hξ.2, hsq_sum, sub_self]
  have hsupp : ∀ i : Fin N, i.1 ≠ 0 → i.1 ≠ N - 1 → ξ i = 0 := by
    intro i hi0 hiN1
    have hterm : ξ i * (1 - symGridPoint N i ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by
        have hsq1 := symGridPoint_sq_le_one hN j
        exact mul_nonneg (hξ.1 j) (by linarith))).mp hsum_one_sub_sq i (Finset.mem_univ i)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hi_pos : (0 : ℝ) < (i.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hi_lt : (i.1 : ℝ) < (N : ℝ) - 1 := by
      have h1 : (i.1 : ℝ) + 1 ≤ (N : ℝ) - 1 := by
        have : i.1 + 1 ≤ N - 1 := by omega
        have hcast : ((i.1 + 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hcast
        exact hcast
      linarith
    have hx_gt : -1 < symGridPoint N i := by
      rw [symGridPoint_def]
      have hdiv : 0 < 2 * (i.1 : ℝ) / ((N : ℝ) - 1) :=
        div_pos (mul_pos (by norm_num) hi_pos) hN1_pos
      linarith
    have hx_lt : symGridPoint N i < 1 := by
      rw [symGridPoint_def]
      have hdiv : 2 * (i.1 : ℝ) / ((N : ℝ) - 1) < 2 := by
        rw [div_lt_iff₀ hN1_pos]
        linarith
      linarith
    have hfac_ne : 1 - symGridPoint N i ^ 2 ≠ 0 := by nlinarith
    exact (mul_eq_zero.mp hterm).resolve_right hfac_ne
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨N - 1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    dsimp [i0, i1] at this
    omega
  have hsum_end : ξ i0 + ξ i1 = 1 := by
    rw [← Finset.sum_pair hne]
    have hsub : ∑ i ∈ ({i0, i1} : Finset (Fin N)), ξ i = ∑ i : Fin N, ξ i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1] at hi
      push Not at hi
      exact hsupp i hi.1 hi.2
    rw [hsub, hξ.2]
  have hbal : ∑ i : Fin N, ξ i * symGridPoint N i = 0 := by
    rw [hR01, div_eq_zero_iff] at hR01_zero
    refine hR01_zero.resolve_right ?_
    exact mul_ne_zero (Real.sqrt_pos.mpr hN_pos).ne' (Real.sqrt_pos.mpr hx_pos).ne'
  have hdiff_end : -ξ i0 + ξ i1 = 0 := by
    have hsub : ∑ i ∈ ({i0, i1} : Finset (Fin N)), ξ i * symGridPoint N i =
        ∑ i : Fin N, ξ i * symGridPoint N i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1] at hi
      push Not at hi
      rw [hsupp i hi.1 hi.2, zero_mul]
    rw [Finset.sum_pair hne, symGridPoint_zero hN, symGridPoint_last hN] at hsub
    linarith
  ext i
  dsimp [endpointSimplex]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = i0 := Fin.ext hi0
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl hi0)).elim), hi_eq]
    linarith
  · by_cases hiN1 : i.1 = N - 1
    · have hi_eq : i = i1 := Fin.ext hiN1
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr hiN1)).elim), hi_eq]
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ by rcases h with h | h <;> contradiction)]
      exact hsupp i hi0 hiN1

/-- At $\nu = 0$, $\xi_0 = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_{+1}$ uniquely minimizes
$\mathrm{VAR}(\xi)$ over all invertible simplex designs, and by Lemma 3 (`\label{lemma: BV}`) is
$\mathrm{RBV}(s^2 = N + \|\boldsymbol{x}\|^2)$ (`\label{section: examples}`, lines 502–510). -/
theorem isMinimaxDesign_endpointSimplex {N : ℕ} (hN : 2 ≤ N)
    (C : Set (Measure (Fin N)))
    (hC_sub : ∀ η ∈ C, ∃ ξ : Fin N → ℝ, IsSimplexWeights ξ ∧
      IsUnit (rMat (straightLineQ N) ξ).det ∧ η = discreteSimplexMeasure ξ)
    (hmem : discreteSimplexMeasure (endpointSimplex N) ∈ C) :
    IsMinimaxDesign C
      (fun η ↦ varLoss Measure.count η (straightLineF N))
      (fun η ↦ maxBiasLoss Measure.count η (straightLineF N))
      0 (discreteSimplexMeasure (endpointSimplex N)) := by
  rw [isMinimaxDesign_zero_iff]
  refine ⟨hmem, fun η hη ↦ ?_⟩
  obtain ⟨ξ, hξ, hR, rfl⟩ := hC_sub η hη
  exact varLoss_endpointSimplex_le_of_simplex hN hξ hR

theorem isRBV_endpointSimplex {N : ℕ} (hN : 2 ≤ N)
    (C : Set (Measure (Fin N)))
    (hC_sub : ∀ η ∈ C, ∃ ξ : Fin N → ℝ, IsSimplexWeights ξ ∧
      IsUnit (rMat (straightLineQ N) ξ).det ∧ η = discreteSimplexMeasure ξ)
    (hmem : discreteSimplexMeasure (endpointSimplex N) ∈ C) :
    IsRBV C
      (fun η ↦ varLoss Measure.count η (straightLineF N))
      (fun η ↦ maxBiasLoss Measure.count η (straightLineF N))
      ((N : ℝ) + symGridNormSq N) (discreteSimplexMeasure (endpointSimplex N)) := by
  rw [← varLoss_endpointSimplex hN]
  refine isRBV_of_isMinimaxDesign_zero_of_unique
    (isMinimaxDesign_endpointSimplex hN C hC_sub hmem) fun η hη ↦ ?_
  obtain ⟨ξ, hξ, hR, rfl⟩ := hC_sub η hη.1
  have hle : varLoss Measure.count (discreteSimplexMeasure ξ) (straightLineF N) ≤
      varLoss Measure.count (discreteSimplexMeasure (endpointSimplex N)) (straightLineF N) := by
    simpa using hη.2 (discreteSimplexMeasure (endpointSimplex N)) hmem
  rw [endpointSimplex_eq_of_varLoss_le hN hξ hR hle]

end EndpointDesign

section OriginRegressionCounterexample

/-- Regression-through-the-origin model $p = q = 1$, $f(x) = x$ on
$\chi = \{-1, 0, 1\}$ (`\label{counter}`, lines 404–415). -/
@[expose] noncomputable def originF (i : Fin 3) (_ : Fin 1) : ℝ :=
  (![-1, 0, 1] : Fin 3 → ℝ) i

theorem originF_apply (i : Fin 3) (j : Fin 1) :
    originF i j = (![-1, 0, 1] : Fin 3 → ℝ) i := rfl

/-- Symmetric design weights $\{\alpha, 1 - 2\alpha, \alpha\}$ on $\{-1, 0, 1\}$. -/
@[expose] noncomputable def originWeights (α : ℝ) : Fin 3 → ℝ :=
  ![α, 1 - 2 * α, α]

theorem originWeights_apply (α : ℝ) (i : Fin 3) :
    originWeights α i = (![α, 1 - 2 * α, α] : Fin 3 → ℝ) i := rfl

theorem isSimplexWeights_originWeights {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    IsSimplexWeights (originWeights α) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [originWeights] <;> linarith
  · simp [originWeights, Fin.sum_univ_three]
    ring

/-- The class $\Xi$ of symmetric design measures placing mass $\{\alpha, 1 - 2\alpha, \alpha\}$
($0 < \alpha \le 1/2$) on $\chi = \{-1, 0, 1\}$. -/
@[expose] noncomputable def originDesignSet : Set (Measure (Fin 3)) :=
  {η | ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ η = discreteSimplexMeasure (originWeights α)}

/-- Existence of a unit-norm misspecification $\psi_0 = (0, 1, 0)'$ orthogonal to $f(x) = x$
on $\{-1, 0, 1\}$. -/
theorem exists_unitMisspec_originF :
    ∃ ψ₀ : Fin 3 → ℝ, IsUnitMisspec Measure.count originF ψ₀ := by
  refine ⟨![0, 1, 0], fun j ↦ ?_, ?_⟩
  · fin_cases j
    rw [integral_count_fin]
    simp [originF, Fin.sum_univ_three]
  · rw [integral_count_fin]
    simp [Fin.sum_univ_three]

/-- Exact variance loss $\mathrm{VAR}(\xi_\alpha) = 1 / \alpha$ for the symmetric design
$\{\alpha, 1 - 2\alpha, \alpha\}$ ($0 < \alpha \le 1/2$) in regression through the origin
(`\label{counter}`, line 408). -/
theorem varLoss_originWeights {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    varLoss Measure.count (discreteSimplexMeasure (originWeights α)) originF = 1 / α := by
  let Q : Matrix (Fin 3) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ (![-1, 0, 1] : Fin 3 → ℝ) i / Real.sqrt 2
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![Real.sqrt 2]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hQ : Qᵀ * Q = 1 := by
    ext j k
    fin_cases j; fin_cases k
    simp only [Fin.zero_eta]
    have h1 : (Qᵀ * Q) 0 0 =
        -1 / Real.sqrt 2 * (-1 / Real.sqrt 2) + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ := by
      simp [Q, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Function.swap]
    rw [h1, Matrix.one_apply_eq]
    calc
      -1 / Real.sqrt 2 * (-1 / Real.sqrt 2) + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ =
        2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 := by rw [hsq2]; norm_num
  have hF : ∀ i j, originF i j = (Q * C) i j := by
    intro i j
    fin_cases j
    simp only [originF, Q, C, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Fin.sum_univ_one, Fin.zero_eta, ↓reduceIte, Matrix.cons_val_zero]
    exact (div_mul_cancel₀ _ hsqrt2_pos.ne').symm
  have hC : IsUnit C.det := by
    simp only [C, Matrix.det_diagonal, Fin.prod_univ_one, Matrix.cons_val_zero]
    exact isUnit_iff_ne_zero.mpr hsqrt2_pos.ne'
  have hR_eq : rMat Q (originWeights α) = Matrix.diagonal ![α] := by
    ext j k
    fin_cases j; fin_cases k
    simp only [Fin.zero_eta]
    have h1 : rMat Q (originWeights α) 0 0 =
        -1 / Real.sqrt 2 * α * (-1 / Real.sqrt 2) + (Real.sqrt 2)⁻¹ * α * (Real.sqrt 2)⁻¹ := by
      rw [rMat_def]
      simp [Q, originWeights, Matrix.mul_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three, Function.swap]
    rw [h1, Matrix.diagonal_apply_eq, Matrix.cons_val_fin_one]
    calc
      -1 / Real.sqrt 2 * α * (-1 / Real.sqrt 2) + (Real.sqrt 2)⁻¹ * α * (Real.sqrt 2)⁻¹ =
        (2 * α) / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = α := by rw [hsq2]; field_simp
  have hR : IsUnit (rMat Q (originWeights α)).det := by
    rw [hR_eq, Matrix.det_diagonal, Fin.prod_univ_one, Matrix.cons_val_zero]
    exact isUnit_iff_ne_zero.mpr hα0.ne'
  have hRinv : (rMat Q (originWeights α))⁻¹ = Matrix.diagonal ![α⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hR_eq, Matrix.diagonal_mul_diagonal]
    ext j k
    fin_cases j; fin_cases k
    simp [mul_inv_cancel₀ hα0.ne']
  rw [finite_varLoss_eq_trace_rMat_inv originF Q C hQ hF hC
    (isSimplexWeights_originWeights hα0.le hα1).1 hR, hRinv]
  simp [Matrix.trace, one_div]

/-- Exact maximum-bias loss $\mathrm{MAXBIAS}(\xi_\alpha) = 1$ for the symmetric design
$\{\alpha, 1 - 2\alpha, \alpha\}$ ($0 < \alpha \le 1/2$) in regression through the origin
(`\label{counter}`, line 408). -/
theorem maxBiasLoss_originWeights {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    maxBiasLoss Measure.count (discreteSimplexMeasure (originWeights α)) originF = 1 := by
  have hbias0 : ∀ ψ₀ : Fin 3 → ℝ, IsUnitMisspec Measure.count originF ψ₀ →
      designBiasVec (discreteSimplexMeasure (originWeights α)) originF ψ₀ = 0 := by
    intro ψ₀ hψ₀
    have horth := hψ₀.1 0
    rw [integral_count_fin] at horth
    simp [originF, Fin.sum_univ_three] at horth
    have h2 : ψ₀ 2 = ψ₀ 0 := by linarith
    ext j
    fin_cases j
    rw [designBiasVec_apply,
      integral_discreteSimplexMeasure (isSimplexWeights_originWeights hα0.le hα1).1]
    simp [originWeights, originF, Fin.sum_univ_three, h2]
  have hcond1 : ∀ ψ₀ : Fin 3 → ℝ, IsUnitMisspec Measure.count originF ψ₀ →
      condBias Measure.count (discreteSimplexMeasure (originWeights α)) originF ψ₀ = 1 := by
    intro ψ₀ hψ₀
    rw [condBias_def, hbias0 ψ₀ hψ₀]
    simp
  obtain ⟨ψ_wit, hψ_wit⟩ := exists_unitMisspec_originF
  rw [maxBiasLoss_def]
  have hrange :
      Set.range (fun ψ₀ : {ψ₀ : Fin 3 → ℝ // IsUnitMisspec Measure.count originF ψ₀} ↦
        condBias Measure.count (discreteSimplexMeasure (originWeights α)) originF ψ₀.1) = {1} := by
    ext r
    simp only [Set.mem_range, Subtype.exists, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ψ₀, hψ₀, rfl⟩
      exact hcond1 ψ₀ hψ₀
    · rintro rfl
      exact ⟨ψ_wit, hψ_wit, hcond1 ψ_wit hψ_wit⟩
  rw [hrange, csSup_singleton]

/-- **Remark (`\label{counter}`) counterexample (regression through the origin on
$\{-1, 0, 1\}$)**:
for $p = q = 1$, $f(x) = x$, and the symmetric design class
$\Xi = \{\{\alpha, 1 - 2\alpha, \alpha\} : \alpha \in (0, 1/2]\}$ on $\chi = \{-1, 0, 1\}$,
$\xi_\nu = 0.5\delta_{\pm 1}$ ($\alpha = 1/2$) minimizes $I_\nu(\xi)$ for **every**
$\nu \in [0, 1]$, giving $I_\nu(\xi_\nu) = 2 - \nu$, $b^2(\nu) \equiv 1$, and
$s^2(\nu) \equiv 2$ (so neither $\arg\max b^2(\nu)$ nor $\arg\max s^2(\nu)$ is a singleton).
Moreover, at $\nu = 1$, $\alpha = 1/4$ minimizes $I_1$ without solving $\mathrm{RBB}(1)$. -/
theorem originRegressionCounterexample :
    let varObj := fun η : Measure (Fin 3) ↦ varLoss Measure.count η originF
    let maxBiasObj := fun η : Measure (Fin 3) ↦ maxBiasLoss Measure.count η originF
    let ξ_half := discreteSimplexMeasure (originWeights (1 / 2))
    let ξ_quarter := discreteSimplexMeasure (originWeights (1 / 4))
    (∀ ν, 0 ≤ ν → ν ≤ 1 → IsMinimaxDesign originDesignSet varObj maxBiasObj ν ξ_half) ∧
      (∀ ν, minimaxLoss varObj maxBiasObj ν ξ_half = 2 - ν) ∧
      maxBiasObj ξ_half = 1 ∧
      varObj ξ_half = 2 ∧
      (IsMinimaxDesign originDesignSet varObj maxBiasObj 1 ξ_quarter ∧
        ¬ IsRBB originDesignSet varObj maxBiasObj (maxBiasObj ξ_quarter) ξ_quarter) := by
  dsimp only
  have hmem_half : discreteSimplexMeasure (originWeights (1 / 2)) ∈ originDesignSet :=
    ⟨1 / 2, by norm_num, le_rfl, rfl⟩
  have hmem_quarter : discreteSimplexMeasure (originWeights (1 / 4)) ∈ originDesignSet :=
    ⟨1 / 4, by norm_num, by norm_num, rfl⟩
  have hvar_half :
      varLoss Measure.count (discreteSimplexMeasure (originWeights (1 / 2))) originF = 2 := by
    rw [varLoss_originWeights (by norm_num) le_rfl]
    norm_num
  have hbias_half :
      maxBiasLoss Measure.count (discreteSimplexMeasure (originWeights (1 / 2))) originF = 1 :=
    maxBiasLoss_originWeights (by norm_num) le_rfl
  have hvar_quarter :
      varLoss Measure.count (discreteSimplexMeasure (originWeights (1 / 4))) originF = 4 := by
    rw [varLoss_originWeights (by norm_num) (by norm_num)]
    norm_num
  have hbias_quarter :
      maxBiasLoss Measure.count (discreteSimplexMeasure (originWeights (1 / 4))) originF = 1 :=
    maxBiasLoss_originWeights (by norm_num) (by norm_num)
  refine ⟨fun ν hν0 hν1 ↦ ⟨hmem_half, ?_⟩, fun ν ↦ ?_, hbias_half, hvar_half,
    ⟨hmem_quarter, ?_⟩, fun hrbb ↦ ?_⟩
  · rintro η ⟨α, hα0, hα1, rfl⟩
    rw [minimaxLoss_def, minimaxLoss_def, hvar_half, hbias_half,
      varLoss_originWeights hα0 hα1, maxBiasLoss_originWeights hα0 hα1]
    have hinv : (2 : ℝ) ≤ 1 / α := by
      rw [le_div_iff₀ hα0]
      linarith
    have hmul : (1 - ν) * 2 ≤ (1 - ν) * (1 / α) :=
      mul_le_mul_of_nonneg_left hinv (sub_nonneg.mpr hν1)
    linarith
  · rw [minimaxLoss_def, hvar_half, hbias_half]
    ring
  · rintro η ⟨α, hα0, hα1, rfl⟩
    rw [minimaxLoss_one, minimaxLoss_one, hbias_quarter, maxBiasLoss_originWeights hα0 hα1]
  · have hle := hrbb.2.2 (discreteSimplexMeasure (originWeights (1 / 2))) hmem_half
      (by dsimp only; rw [hbias_half, hbias_quarter])
    linarith

end OriginRegressionCounterexample

section N40Specialization

/-- **Straight-line regression summary on $N = 40$ symmetric design points in $[-1, 1]$**
(`\label{section: examples}`, lines 489–510):
for $\xi_1 \equiv 1/40$ ($\nu = 1$) and $\xi_0 = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_{+1}$
($\nu = 0$),
* $\boldsymbol{U}(\xi_1) = \boldsymbol{I}_2$, $\mathrm{MAXBIAS}(\xi_1) = 1$,
  $\mathrm{VAR}(\xi_1) = 80$;
* $\boldsymbol{U}(\xi_0) = \mathrm{diag}(20, \|\boldsymbol{x}\|^2/2)$,
  $\mathrm{MAXBIAS}(\xi_0) = 20$, $\mathrm{VAR}(\xi_0) = 40 + \|\boldsymbol{x}\|^2$;
* $\xi_1$ is $\mathrm{RBB}(b^2 = 1)$ and $\xi_0$ is
  $\mathrm{RBV}(s^2 = 40 + \|\boldsymbol{x}\|^2)$. -/
theorem straightLine_N40_summary :
    uMat (straightLineQ 40) (uniformSimplex 40) = 1 ∧
      maxBiasLoss Measure.count (discreteSimplexMeasure (uniformSimplex 40))
        (straightLineF 40) = 1 ∧
      varLoss Measure.count (discreteSimplexMeasure (uniformSimplex 40))
        (straightLineF 40) = 80 ∧
      uMat (straightLineQ 40) (endpointSimplex 40) =
        Matrix.diagonal ![20, symGridNormSq 40 / 2] ∧
      maxBiasLoss Measure.count (discreteSimplexMeasure (endpointSimplex 40))
        (straightLineF 40) = 20 ∧
      varLoss Measure.count (discreteSimplexMeasure (endpointSimplex 40))
        (straightLineF 40) = 40 + symGridNormSq 40 := by
  refine ⟨uMat_uniformSimplex (by decide), maxBiasLoss_uniformSimplex (by decide),
    ?_, ?_, ?_, ?_⟩
  · rw [varLoss_uniformSimplex (by decide)]
    norm_num
  · rw [uMat_endpointSimplex (by decide)]
    norm_num
  · rw [maxBiasLoss_endpointSimplex (by decide)]
    norm_num
  · rw [varLoss_endpointSimplex (by decide)]
    norm_num

end N40Specialization

end Papers.arxiv_2512_21806
