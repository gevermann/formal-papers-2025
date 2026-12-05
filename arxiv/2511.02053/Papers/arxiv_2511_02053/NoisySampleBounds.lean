module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02053.SampleErrorBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Noisy KRR Sample Error Bound (Theorem 5 / Theorem B.4)

Formalizes Theorem 5 / Theorem B.4 (`\label{hbound}`, lines 883–889 and 1710–1771) of Jinchao
Feng, Charles Kulick, and Sui Tang, *Data-driven Learning of Interaction Laws in Multispecies
Particle Systems with Gaussian Processes: Convergence Theory and Applications*
(`arXiv:2511.02053v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_02053.noiseCovMatrix`, `Papers.arxiv_2511_02053.noiseCovMatrix_def`,
  `Papers.arxiv_2511_02053.noiseCovMatrix_const`,
  `Papers.arxiv_2511_02053.posSemidef_noiseCovMatrix`,
  `Papers.arxiv_2511_02053.norm_sq_krrEstimator_eq_quadForm`:
  empirical noise quadratic-form matrix
  $\Sigma_M = C_{\boldsymbol{\lambda}}^{-1}
  \bigl(\sum_{p,q} (\lambda^{pq})^{-2} C_{\mathcal{F}}^{pq}\bigr) C_{\boldsymbol{\lambda}}^{-1}$
  and exact norm-squared identity
  $\|(B_M + \Lambda)^{-1} A_M^* \mathbb{W}\|_{\prod_{p,q}\mathcal{H}_{K^{pq}}}^2 =
  \mathbb{W}^T \Sigma_M \mathbb{W}$.
* `Papers.arxiv_2511_02053.trace_datasetForceCov_le`,
  `Papers.arxiv_2511_02053.trace_noiseCovMatrix_le`:
  sharp `1/d`-free trace bounds $\mathrm{Tr}(K_{\mathcal{F}}) \le M L N \kappa_{\max}^2 R^2$
  and $\mathrm{Tr}(\Sigma_M) \le \frac{\kappa_{\max}^2 R^2}{\lambda_{\min}^2 M L N}$.
* `Papers.arxiv_2511_02053.noiseErrBound`, `Papers.arxiv_2511_02053.noiseErrBound_def`,
  `Papers.arxiv_2511_02053.sampleErrBoundWithNoise`,
  `Papers.arxiv_2511_02053.sampleErrBoundWithNoise_def`,
  `Papers.arxiv_2511_02053.krrEstimator_noise_confidence`,
  `Papers.arxiv_2511_02053.noisy_sample_error_confidence`:
  Gaussian Hanson–Wright noise fluctuation bound and Theorem 5 / Theorem B.4.

## Source correspondence

* Section 4.4 / Appendix B, Theorem 5 / B.4: `noiseCovMatrix`,
  `noiseCovMatrix_const`, `posSemidef_noiseCovMatrix`, `norm_sq_krrEstimator_eq_quadForm`,
  `trace_datasetForceCov_le`, `trace_noiseCovMatrix_le`, `noiseErrBound`,
  `sampleErrBoundWithNoise`, `krrEstimator_noise_confidence`, `noisy_sample_error_confidence`.

## Formalization Notes

* In `arXiv:2511.02053v1`, Theorem 5 / B.4 (`\label{hbound}`, lines 886, 1713, 1762) inserts a
  spurious factor `1/d` into the noise-error term; `trace_noiseCovMatrix_le` and
  `noisy_sample_error_confidence` record the exact `d`-independent bound.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2511_02053

/-! ### Matrix trace/Frobenius helpers and noisy covariance matrix -/

section MatrixTraceBounds

private lemma psd_l2_opNorm_le_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : ‖A‖ ≤ Matrix.trace A := by
  rcases isEmpty_or_nonempty n with hne | _
  · have hA0 : A = 0 := Matrix.ext fun i _ ↦ isEmptyElim i
    subst hA0; simp
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have he : hA.1.eigenvalues (e ⟨0, Fintype.card_pos⟩) =
        hA.1.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    have htr : Matrix.trace A = ∑ i : n, hA.1.eigenvalues i := by
      simpa using hA.1.trace_pow_eq_sum_eigenvalues_pow 1
    rw [hA.l2_opNorm_eq_eigenvalues₀_zero, htr, ← he]
    exact Finset.single_le_sum (fun i _ ↦ hA.eigenvalues_nonneg i) (Finset.mem_univ _)

private lemma psd_sum_sq_le_trace_sq {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ∑ i : n, ∑ j : n, A i j ^ 2 ≤ Matrix.trace A ^ 2 := by
  classical
  have hsym : ∀ i j : n, A j i = A i j := fun i j ↦ by
    have hT : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.1
    simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
  have htr2 : ∑ i : n, ∑ j : n, A i j ^ 2 = Matrix.trace (A ^ 2) := by
    rw [sq]
    change ∑ i : n, ∑ j : n, A i j ^ 2 = ∑ i : n, (A * A) i i
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsym i j, sq]
  have heig2 : Matrix.trace (A ^ 2) = ∑ i : n, hA.1.eigenvalues i ^ 2 := by
    simpa using hA.1.trace_pow_eq_sum_eigenvalues_pow 2
  have htr : Matrix.trace A = ∑ i : n, hA.1.eigenvalues i := by
    simpa using hA.1.trace_pow_eq_sum_eigenvalues_pow 1
  rw [htr2, heig2, htr]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ hA.eigenvalues_nonneg i)

end MatrixTraceBounds

section NoiseCovariance

variable {d N₁ N₂ M L : ℕ} {R : ℝ} (H : SpeciesPair → Type*)
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- Empirical noise quadratic-form matrix
$\Sigma_M = C_{\boldsymbol{\lambda}}^{-1}
\bigl(\sum_{p,q} (\lambda^{pq})^{-2} C_{\mathcal{F}}^{pq}\bigr) C_{\boldsymbol{\lambda}}^{-1}$
determining $\|(B_M + \Lambda)^{-1} A_M^* \mathbb{W}_M\|_{\prod \mathcal{H}}^2$. -/
noncomputable def noiseCovMatrix (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    Matrix (ObsIdx d N₁ N₂ M L) (ObsIdx d N₁ N₂ M L) ℝ :=
  (heteroRegForceCov H lam Xdata)⁻¹ *
    (∑ pq : SpeciesPair, (lam pq)⁻¹ ^ 2 • pairForceCov H Xdata pq) *
    (heteroRegForceCov H lam Xdata)⁻¹

/-- Unfolding equation for `noiseCovMatrix`. -/
theorem noiseCovMatrix_def (lam : SpeciesPair → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    noiseCovMatrix H lam Xdata =
      (heteroRegForceCov H lam Xdata)⁻¹ *
        (∑ pq : SpeciesPair, (lam pq)⁻¹ ^ 2 • pairForceCov H Xdata pq) *
        (heteroRegForceCov H lam Xdata)⁻¹ := by
  unfold noiseCovMatrix; rfl

/-- Specialization of `noiseCovMatrix` to homogeneous penalty `fun _ ↦ lam₀`:
$(K_{\mathcal{F}} + \lambda_0 N M L I)^{-1} K_{\mathcal{F}}
(K_{\mathcal{F}} + \lambda_0 N M L I)^{-1}$. -/
theorem noiseCovMatrix_const (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    noiseCovMatrix H (fun _ ↦ lam₀) Xdata =
      (datasetForceCov (rkhsKernelExtendZero H) Xdata +
          (lam₀ * (totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *
        datasetForceCov (rkhsKernelExtendZero H) Xdata *
        (datasetForceCov (rkhsKernelExtendZero H) Xdata +
          (lam₀ * (totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 hN
  let C₀ := datasetForceCov (rkhsKernelExtendZero H) Xdata +
    (lam₀ * (totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)) • 1
  have hC₀ : C₀.PosDef := Matrix.PosDef.posSemidef_add
    (posSemidef_datasetForceCov_rkhsKernel H Xdata) (Matrix.PosDef.one.smul (by positivity))
  have hrel : heteroRegForceCov H (fun _ ↦ lam₀) Xdata = lam₀⁻¹ • C₀ := by
    rw [heteroRegForceCov_def, ← Finset.smul_sum, sum_pairForceCov_eq_datasetForceCov,
      smul_add, smul_smul]
    congr 2; field_simp [hlam₀.ne']
  have hinv : (heteroRegForceCov H (fun _ ↦ lam₀) Xdata)⁻¹ = lam₀ • C₀⁻¹ := by
    rw [hrel]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam₀.ne', one_smul,
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hC₀.det_pos.ne')]
  have hsum : (∑ pq : SpeciesPair, lam₀⁻¹ ^ 2 • pairForceCov H Xdata pq) =
      lam₀⁻¹ ^ 2 • datasetForceCov (rkhsKernelExtendZero H) Xdata := by
    rw [← Finset.smul_sum, sum_pairForceCov_eq_datasetForceCov]
  rw [noiseCovMatrix_def, hinv, hsum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcoeff : lam₀ * (lam₀⁻¹ ^ 2 * lam₀) = 1 := by field_simp [hlam₀.ne']
  rw [hcoeff, one_smul]

/-- Positive semidefiniteness of `noiseCovMatrix H lam Xdata` when $M, L, N \ge 1$ and
$\lambda^{pq} > 0$. -/
theorem posSemidef_noiseCovMatrix (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    (noiseCovMatrix H lam Xdata).PosSemidef := by
  let C := heteroRegForceCov H lam Xdata
  have hC_pos : C.PosDef := posDef_heteroRegForceCov H hM hL hN hlam Xdata
  have hCT : Cᵀ = C := by simpa [Matrix.IsHermitian] using hC_pos.isHermitian
  have hinvT : (C⁻¹)ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hCT]
  let Psum := ∑ pq : SpeciesPair, (lam pq)⁻¹ ^ 2 • pairForceCov H Xdata pq
  have hPsum_psd : Psum.PosSemidef := by
    have hterm (pq : SpeciesPair) : ((lam pq)⁻¹ ^ 2 • pairForceCov H Xdata pq).PosSemidef :=
      (posSemidef_pairForceCov H Xdata pq).smul (by positivity)
    dsimp only [Psum]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    exact ((hterm (0, 0)).add (hterm (0, 1))).add ((hterm (1, 0)).add (hterm (1, 1)))
  have hPT : Psumᵀ = Psum := by simpa [Matrix.IsHermitian] using hPsum_psd.isHermitian
  rw [noiseCovMatrix_def, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [C, Psum, Matrix.transpose_mul, hinvT, hPT, Matrix.mul_assoc]
  · change star w ⬝ᵥ ((C⁻¹ * Psum * C⁻¹) *ᵥ w) ≥ 0
    rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hinvT]
    simpa using hPsum_psd.dotProduct_mulVec_nonneg (C⁻¹ *ᵥ w)

private lemma dispDesignMatrix_transpose_mulVec
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair)
    (v : ObsIdx d N₁ N₂ M L → ℝ) (idx : PairIdx N₁ N₂ M L) :
    ((dispDesignMatrix Xdata pq)ᵀ *ᵥ v) idx =
      if agentSpecies idx.2.1 = pq.1 ∧ agentSpecies idx.2.2 = pq.2 then
        ∑ α : Fin d, dispVec (Xdata idx.1.1 idx.1.2) idx.2.1 idx.2.2 α * v ⟨idx.1, ⟨idx.2.1, α⟩⟩
      else 0 := by
  rcases idx with ⟨⟨m, l⟩, ⟨i, i'⟩⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dispDesignMatrix_def,
    Matrix.of_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single m, Finset.sum_eq_single l, Finset.sum_eq_single i]
  · simp only [true_and]; split_ifs with hi
    · refine Finset.sum_congr rfl fun α _ ↦ by ring
    · simp
  · intro j _ hj; refine Finset.sum_eq_zero fun α _ ↦ ?_; simp [hj]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro l' _ hl'; refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    simp [hl']
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro m' _ hm'; refine Finset.sum_eq_zero fun l' _ ↦
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    simp [hm']
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma norm_sq_representer_pq {d N₁ N₂ M L : ℕ} {R : ℝ} {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (hN : 1 ≤ totalAgents N₁ N₂) {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (v : ObsIdx d N₁ N₂ M L → ℝ)
    (pq : SpeciesPair) :
    ‖(lam pq * (totalAgents N₁ N₂ : ℝ))⁻¹ •
        ∑ p : PairIdx N₁ N₂ M L, (((dispDesignMatrix Xdata pq)ᵀ *ᵥ v) p) •
          (if agentSpecies p.2.1 = pq.1 ∧ agentSpecies p.2.2 = pq.2 then
            extendZeroKer H pq (pairDist (Xdata p.1.1 p.1.2) p.2.1 p.2.2) else 0)‖ ^ 2 =
      (lam pq)⁻¹ ^ 2 * (v ⬝ᵥ (pairForceCov H Xdata pq *ᵥ v)) := by
  let y : PairIdx N₁ N₂ M L → ℝ := (dispDesignMatrix Xdata pq)ᵀ *ᵥ v
  let feat (p : PairIdx N₁ N₂ M L) : H pq :=
    if agentSpecies p.2.1 = pq.1 ∧ agentSpecies p.2.2 = pq.2 then
      extendZeroKer H pq (pairDist (Xdata p.1.1 p.1.2) p.2.1 p.2.2)
    else 0
  have hfeat_inner (p q : PairIdx N₁ N₂ M L) :
      ⟪feat p, feat q⟫_ℝ = pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq p q := by
    rcases p with ⟨⟨m, l⟩, ⟨i, i'⟩⟩; rcases q with ⟨⟨m', l'⟩, ⟨j, j'⟩⟩
    simp only [feat, pairKernelMatrix_def, Matrix.of_apply, rkhsKernelExtendZero_def]
    have h1 : rkhsFeature H pq (pairDist (Xdata m l) i i') =
        extendZeroKer H pq (pairDist (Xdata m l) i i') := by
      by_cases hmem : pairDist (Xdata m l) i i' ∈ Set.Icc (0 : ℝ) R <;> simp [hmem]
    have h2 : rkhsFeature H pq (pairDist (Xdata m' l') j j') =
        extendZeroKer H pq (pairDist (Xdata m' l') j j') := by
      by_cases hmem : pairDist (Xdata m' l') j j' ∈ Set.Icc (0 : ℝ) R <;> simp [hmem]
    rw [h1, h2]
    by_cases hp : agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2
    · by_cases hq : agentSpecies j = pq.1 ∧ agentSpecies j' = pq.2
      · simp [hp.1, hp.2, hq.1, hq.2]
      · simp [hp.1, hp.2, hq]
    · have hnot : ¬ (agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧
          agentSpecies j = pq.1 ∧ agentSpecies j' = pq.2) := fun h ↦ hp ⟨h.1, h.2.1⟩
      simp [hp, hnot]
  have hsum_sq :
      ‖∑ p : PairIdx N₁ N₂ M L, y p • feat p‖ ^ 2 =
        y ⬝ᵥ (pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq *ᵥ y) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [dotProduct, Matrix.mulVec, ← hfeat_inner, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_comm (feat p) (feat q)]; ring
  have hy_quad :
      y ⬝ᵥ (pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq *ᵥ y) =
        v ⬝ᵥ ((dispDesignMatrix Xdata pq * pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq *
          (dispDesignMatrix Xdata pq)ᵀ) *ᵥ v) := by
    dsimp only [y]
    calc ((dispDesignMatrix Xdata pq)ᵀ *ᵥ v) ⬝ᵥ
          (pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq *ᵥ
            ((dispDesignMatrix Xdata pq)ᵀ *ᵥ v))
        = (v ᵥ* dispDesignMatrix Xdata pq) ⬝ᵥ
            (pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq *ᵥ
              ((dispDesignMatrix Xdata pq)ᵀ *ᵥ v)) := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (dispDesignMatrix Xdata pq *ᵥ
            (pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq *ᵥ
              ((dispDesignMatrix Xdata pq)ᵀ *ᵥ v))) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = v ⬝ᵥ ((dispDesignMatrix Xdata pq *
            pairKernelMatrix (rkhsKernelExtendZero H) Xdata pq *
            (dispDesignMatrix Xdata pq)ᵀ) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  change ‖(lam pq * (totalAgents N₁ N₂ : ℝ))⁻¹ • ∑ p : PairIdx N₁ N₂ M L, y p • feat p‖ ^ 2 =
    (lam pq)⁻¹ ^ 2 * (v ⬝ᵥ (pairForceCov H Xdata pq *ᵥ v))
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsum_sq, hy_quad, pairForceCov_def,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hN_ne : (totalAgents N₁ N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hl_ne : lam pq ≠ 0 := (hlam pq).ne'
  rw [← mul_assoc]
  congr 1
  field_simp [hN_ne, hl_ne]

/-- Exact quadratic-form identity for the norm of the KRR estimator:
$\|(B_M + \Lambda)^{-1} A_M^* \mathbb{W}\|_{\prod_{p,q} \mathcal{H}_{K^{pq}}}^2 =
\mathbb{W}^T \Sigma_M \mathbb{W}$ for any vector $\mathbb{W}$ and positive $\lambda^{pq}$. -/
theorem norm_sq_krrEstimator_eq_quadForm
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (W : ObsIdx d N₁ N₂ M L → ℝ) :
    ‖krrEstimator (H := H) lam Xdata W‖ ^ 2 = W ⬝ᵥ (noiseCovMatrix H lam Xdata *ᵥ W) := by
  let C := heteroRegForceCov H lam Xdata
  have hC_pos : C.PosDef := posDef_heteroRegForceCov H hM hL hN hlam Xdata
  have hCT : Cᵀ = C := by simpa [Matrix.IsHermitian] using hC_pos.isHermitian
  have hinvT : (C⁻¹)ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hCT]
  let v : ObsIdx d N₁ N₂ M L → ℝ := C⁻¹ *ᵥ W
  have hrep := (representerElement_hetero_eq_krrEstimator H hM hL hN hlam Xdata W).symm
  have hnorm_pq (pq : SpeciesPair) :
      ‖krrEstimator (H := H) lam Xdata W pq‖ ^ 2 =
        (lam pq)⁻¹ ^ 2 * (v ⬝ᵥ (pairForceCov H Xdata pq *ᵥ v)) := by
    have hcomp : krrEstimator (H := H) lam Xdata W pq =
        (lam pq * (totalAgents N₁ N₂ : ℝ))⁻¹ •
          ∑ p : PairIdx N₁ N₂ M L, (((dispDesignMatrix Xdata pq)ᵀ *ᵥ v) p) •
            (if agentSpecies p.2.1 = pq.1 ∧ agentSpecies p.2.2 = pq.2 then
              extendZeroKer H pq (pairDist (Xdata p.1.1 p.1.2) p.2.1 p.2.2) else 0) := by
      rw [hrep, representerElement_def]
      simp only [Finset.smul_sum, smul_smul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      simp only [heteroKRRDualCoeffs_def, dispDesignMatrix_transpose_mulVec]
      split_ifs with h
      · simp [v, C]
      · simp
    rw [hcomp]
    exact norm_sq_representer_pq hN hlam Xdata v pq
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [hnorm_pq]
  rw [noiseCovMatrix_def]
  have hquad :
      W ⬝ᵥ ((C⁻¹ * (∑ pq : SpeciesPair, (lam pq)⁻¹ ^ 2 • pairForceCov H Xdata pq) * C⁻¹) *ᵥ W) =
        v ⬝ᵥ ((∑ pq : SpeciesPair, (lam pq)⁻¹ ^ 2 • pairForceCov H Xdata pq) *ᵥ v) := by
    calc W ⬝ᵥ ((C⁻¹ * (∑ pq : SpeciesPair, (lam pq)⁻¹ ^ 2 • pairForceCov H Xdata pq) * C⁻¹) *ᵥ W)
        = W ⬝ᵥ (C⁻¹ *ᵥ (((∑ pq : SpeciesPair, (lam pq)⁻¹ ^ 2 • pairForceCov H Xdata pq) * C⁻¹) *ᵥ
            W)) := by rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = (C⁻¹ *ᵥ W) ⬝ᵥ
            (((∑ pq : SpeciesPair, (lam pq)⁻¹ ^ 2 • pairForceCov H Xdata pq) * C⁻¹) *ᵥ W) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinvT]
      _ = v ⬝ᵥ ((∑ pq : SpeciesPair, (lam pq)⁻¹ ^ 2 • pairForceCov H Xdata pq) *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec]
  rw [hquad, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Trace bound on `datasetForceCov`: when all empirical pairwise distances lie in `[0, R]`,
$\mathrm{Tr}(K_{\mathcal{F}}(\mathbb{X}_M, \mathbb{X}_M)) \le
M L N \, \kappa_{\max}^2 R^2$. -/
theorem trace_datasetForceCov_le (hR : 0 ≤ R) {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {x : Fin M → Fin L → StateVec d N₁ N₂}
    (hx : ∀ m l i i', pairDist (x m l) i i' ∈ Set.Icc (0 : ℝ) R) :
    Matrix.trace (datasetForceCov (rkhsKernelExtendZero H) x) ≤
      (M * L * totalAgents N₁ N₂ : ℝ) * maxKappa κ ^ 2 * R ^ 2 := by
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  change ∑ idx : ObsIdx d N₁ N₂ M L,
      datasetForceCov (rkhsKernelExtendZero H) x idx idx ≤
    (M * L * totalAgents N₁ N₂ : ℝ) * maxKappa κ ^ 2 * R ^ 2
  simp only [Fintype.sum_prod_type]
  have hagent (m : Fin M) (l : Fin L) (i : AgentIdx N₁ N₂) :
      ∑ α : Fin d, datasetForceCov (rkhsKernelExtendZero H) x ⟨⟨m, l⟩, ⟨i, α⟩⟩
        ⟨⟨m, l⟩, ⟨i, α⟩⟩ ≤ maxKappa κ ^ 2 * R ^ 2 := by
    let s : Fin 2 := agentSpecies i
    have hinner_le (k k' : AgentIdx N₁ N₂) :
        |rkhsKernelExtendZero H (s, agentSpecies k) (pairDist (x m l) i k)
            (pairDist (x m l) i k') *
          inner ℝ (dispVec (x m l) i k) (dispVec (x m l) i k')| ≤ maxKappa κ ^ 2 * R ^ 2 := by
      have hker : |rkhsKernelExtendZero H (s, agentSpecies k) (pairDist (x m l) i k)
          (pairDist (x m l) i k')| ≤ maxKappa κ ^ 2 := by
        rw [rkhsKernelExtendZero_def]
        calc |⟪rkhsFeature H (s, agentSpecies k) (pairDist (x m l) i k),
              rkhsFeature H (s, agentSpecies k) (pairDist (x m l) i k')⟫_ℝ|
            ≤ ‖rkhsFeature H (s, agentSpecies k) (pairDist (x m l) i k)‖ *
                ‖rkhsFeature H (s, agentSpecies k) (pairDist (x m l) i k')‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ maxKappa κ * maxKappa κ := by
              have hle (r : ℝ) : ‖rkhsFeature H (s, agentSpecies k) r‖ ≤ maxKappa κ := by
                by_cases hr : r ∈ Set.Icc (0 : ℝ) R
                · rw [rkhsFeature_of_mem H _ hr]
                  exact (norm_rkhsKer_le hκ _ ⟨r, hr⟩).trans (le_maxKappa κ _)
                · rw [rkhsFeature_of_notMem H _ hr, norm_zero]
                  exact hkmax
              exact mul_le_mul (hle _) (hle _) (norm_nonneg _) hkmax
          _ = maxKappa κ ^ 2 := (sq _).symm
      have hdisp : |inner ℝ (dispVec (x m l) i k) (dispVec (x m l) i k')| ≤ R ^ 2 := by
        calc |inner ℝ (dispVec (x m l) i k) (dispVec (x m l) i k')|
            ≤ ‖dispVec (x m l) i k‖ * ‖dispVec (x m l) i k'‖ := abs_real_inner_le_norm _ _
          _ = pairDist (x m l) i k * pairDist (x m l) i k' := by rw [pairDist_def, pairDist_def]
          _ ≤ R * R := mul_le_mul (hx m l i k).2 (hx m l i k').2 (hx m l i k').1 hR
          _ = R ^ 2 := (sq R).symm
      rw [abs_mul]; exact mul_le_mul hker hdisp (abs_nonneg _) (sq_nonneg _)
    have hexpand :
        ∑ α : Fin d, datasetForceCov (rkhsKernelExtendZero H) x ⟨⟨m, l⟩, ⟨i, α⟩⟩
          ⟨⟨m, l⟩, ⟨i, α⟩⟩ =
        (1 / (totalAgents N₁ N₂ : ℝ) ^ 2) *
          (∑ k₁ : Fin N₁, ∑ k₁' : Fin N₁,
              rkhsKernelExtendZero H (s, 0) (pairDist (x m l) i (Sum.inl k₁))
                (pairDist (x m l) i (Sum.inl k₁')) *
                inner ℝ (dispVec (x m l) i (Sum.inl k₁)) (dispVec (x m l) i (Sum.inl k₁')) +
            ∑ k₂ : Fin N₂, ∑ k₂' : Fin N₂,
              rkhsKernelExtendZero H (s, 1) (pairDist (x m l) i (Sum.inr k₂))
                (pairDist (x m l) i (Sum.inr k₂')) *
                inner ℝ (dispVec (x m l) i (Sum.inr k₂)) (dispVec (x m l) i (Sum.inr k₂'))) := by
      have hs_eq : ∀ α : Fin d, datasetForceCov (rkhsKernelExtendZero H) x ⟨⟨m, l⟩, ⟨i, α⟩⟩
            ⟨⟨m, l⟩, ⟨i, α⟩⟩ =
          speciesForceCov (rkhsKernelExtendZero H) (x m l) (x m l) s i i α α := fun α ↦ by
        rcases i with i₁ | i₂
        · simp [s, datasetForceCov_apply, forceCovBlock_inl_inl]
        · simp [s, datasetForceCov_apply, forceCovBlock_inr_inr]
      simp_rw [hs_eq, speciesForceCov_def, ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1; congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁' _ ↦ ?_
        simp_rw [← Finset.mul_sum]; congr 1
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂' _ ↦ ?_
        simp_rw [← Finset.mul_sum]; congr 1
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    have hsum1 :
        ∑ k₁ : Fin N₁, ∑ k₁' : Fin N₁,
          rkhsKernelExtendZero H (s, 0)
            (pairDist (x m l) i (Sum.inl k₁)) (pairDist (x m l) i (Sum.inl k₁')) *
            inner ℝ (dispVec (x m l) i (Sum.inl k₁)) (dispVec (x m l) i (Sum.inl k₁')) ≤
          (N₁ : ℝ) ^ 2 * (maxKappa κ ^ 2 * R ^ 2) := by
      calc _ ≤ ∑ _k₁ : Fin N₁, ∑ _k₁' : Fin N₁, maxKappa κ ^ 2 * R ^ 2 :=
            Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₁' _ ↦
              (le_abs_self _).trans (by
                simpa only [agentSpecies_inl] using hinner_le (Sum.inl k₁) (Sum.inl k₁'))
        _ = (N₁ : ℝ) ^ 2 * (maxKappa κ ^ 2 * R ^ 2) := by simp [sq]; ring
    have hsum2 :
        ∑ k₂ : Fin N₂, ∑ k₂' : Fin N₂,
          rkhsKernelExtendZero H (s, 1)
            (pairDist (x m l) i (Sum.inr k₂)) (pairDist (x m l) i (Sum.inr k₂')) *
            inner ℝ (dispVec (x m l) i (Sum.inr k₂)) (dispVec (x m l) i (Sum.inr k₂')) ≤
          (N₂ : ℝ) ^ 2 * (maxKappa κ ^ 2 * R ^ 2) := by
      calc _ ≤ ∑ _k₂ : Fin N₂, ∑ _k₂' : Fin N₂, maxKappa κ ^ 2 * R ^ 2 :=
            Finset.sum_le_sum fun k₂ _ ↦ Finset.sum_le_sum fun k₂' _ ↦
              (le_abs_self _).trans (by
                simpa only [agentSpecies_inr] using hinner_le (Sum.inr k₂) (Sum.inr k₂'))
        _ = (N₂ : ℝ) ^ 2 * (maxKappa κ ^ 2 * R ^ 2) := by simp [sq]; ring
    have hN_sq : ((N₁ : ℝ) ^ 2 + (N₂ : ℝ) ^ 2) ≤ (totalAgents N₁ N₂ : ℝ) ^ 2 := by
      rw [totalAgents_def, Nat.cast_add]; nlinarith [Nat.cast_nonneg (α := ℝ) N₁,
        Nat.cast_nonneg (α := ℝ) N₂]
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (totalAgents N₁ N₂)) with hN0 | hN_pos
    · have : totalAgents N₁ N₂ = 0 := Nat.cast_eq_zero.1 hN0.symm
      rw [hexpand, this]; simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, div_zero, zero_mul]; positivity
    · rw [hexpand]
      calc (1 / (totalAgents N₁ N₂ : ℝ) ^ 2) * _
          ≤ (1 / (totalAgents N₁ N₂ : ℝ) ^ 2) *
              (((N₁ : ℝ) ^ 2 + (N₂ : ℝ) ^ 2) * (maxKappa κ ^ 2 * R ^ 2)) := by
            gcongr; linarith
        _ ≤ (1 / (totalAgents N₁ N₂ : ℝ) ^ 2) *
              ((totalAgents N₁ N₂ : ℝ) ^ 2 * (maxKappa κ ^ 2 * R ^ 2)) := by gcongr
        _ = maxKappa κ ^ 2 * R ^ 2 := by field_simp [hN_pos.ne']
  calc ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ α : Fin d,
        datasetForceCov (rkhsKernelExtendZero H) x ⟨⟨m, l⟩, ⟨i, α⟩⟩ ⟨⟨m, l⟩, ⟨i, α⟩⟩
      ≤ ∑ _m : Fin M, ∑ _l : Fin L, ∑ _i : AgentIdx N₁ N₂, maxKappa κ ^ 2 * R ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l _ ↦
          Finset.sum_le_sum fun i _ ↦ hagent m l i
    _ = (M * L * totalAgents N₁ N₂ : ℝ) * maxKappa κ ^ 2 * R ^ 2 := by
        simp [totalAgents_def, Fintype.card_sum]; ring

/-- Exact trace bound on `noiseCovMatrix` (`\label{hbound}`, corrected `1/d`-free scaling):
when $M, L, N \ge 1$, $\lambda^{pq} > 0$, and all pairwise distances lie in $[0, R]$,
$\mathrm{Tr}(\Sigma_M) \le \frac{\kappa_{\max}^2 R^2}{\lambda_{\min}^2 M L N}$. -/
theorem trace_noiseCovMatrix_le (hR : 0 ≤ R)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    {x : Fin M → Fin L → StateVec d N₁ N₂}
    (hx : ∀ m l i i', pairDist (x m l) i i' ∈ Set.Icc (0 : ℝ) R) :
    Matrix.trace (noiseCovMatrix H lam x) ≤
      (maxKappa κ ^ 2 * R ^ 2) / (minLambda lam ^ 2 * M * L * totalAgents N₁ N₂) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 hN
  have hlmin_pos : 0 < minLambda lam := minLambda_pos hlam
  let nml : ℝ := (totalAgents N₁ N₂ : ℝ) * (M : ℝ) * (L : ℝ)
  have hnml_pos : 0 < nml := by positivity
  let C := heteroRegForceCov H lam x
  have hC_pos : C.PosDef := posDef_heteroRegForceCov H hM hL hN hlam x
  have hC_herm : C.IsHermitian := hC_pos.isHermitian
  have hCT : Cᵀ = C := by simpa [Matrix.IsHermitian] using hC_herm
  have hinvT : (C⁻¹)ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hCT]
  let Psum := ∑ pq : SpeciesPair, (lam pq)⁻¹ ^ 2 • pairForceCov H x pq
  have hPsum_psd : Psum.PosSemidef := by
    have hterm (pq : SpeciesPair) : ((lam pq)⁻¹ ^ 2 • pairForceCov H x pq).PosSemidef :=
      (posSemidef_pairForceCov H x pq).smul (by positivity)
    dsimp only [Psum]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    exact ((hterm (0, 0)).add (hterm (0, 1))).add ((hterm (1, 0)).add (hterm (1, 1)))
  set b := hC_herm.eigenvectorBasis
  let U : Matrix (ObsIdx d N₁ N₂ M L) (ObsIdx d N₁ N₂ M L) ℝ := hC_herm.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff.1 hC_herm.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have htrace_basis (A : Matrix (ObsIdx d N₁ N₂ M L) (ObsIdx d N₁ N₂ M L) ℝ) :
      Matrix.trace A = ∑ j : ObsIdx d N₁ N₂ M L, (b j : ObsIdx d N₁ N₂ M L → ℝ) ⬝ᵥ (A *ᵥ b j) := by
    calc Matrix.trace A = ∑ i : ObsIdx d N₁ N₂ M L, A i i := rfl
      _ = ∑ i, ∑ i', A i i' * (U * Uᵀ) i i' := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp [hUU]
          · intro i' _ hi'; simp [hUU, hi'.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      _ = ∑ i, ∑ i', ∑ j, A i i' * (b j i * b j i') := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.transpose_apply, show U i j = b j i from
            Matrix.IsHermitian.eigenvectorUnitary_apply hC_herm i j, show U i' j = b j i' from
            Matrix.IsHermitian.eigenvectorUnitary_apply hC_herm i' j]
      _ = ∑ i, ∑ j, ∑ i', (b j i) * (A i i' * (b j i')) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
      _ = ∑ j, ∑ i, ∑ i', (b j i) * (A i i' * (b j i')) := Finset.sum_comm
      _ = ∑ j : ObsIdx d N₁ N₂ M L, (b j : ObsIdx d N₁ N₂ M L → ℝ) ⬝ᵥ (A *ᵥ b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hS_psd : (∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H x pq).PosSemidef := by
    have hterm (pq : SpeciesPair) : ((lam pq)⁻¹ • pairForceCov H x pq).PosSemidef :=
      (posSemidef_pairForceCov H x pq).smul (inv_nonneg.2 (hlam pq).le)
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    exact ((hterm (0, 0)).add (hterm (0, 1))).add ((hterm (1, 0)).add (hterm (1, 1)))
  have hmu_ge (j : ObsIdx d N₁ N₂ M L) : nml ≤ hC_herm.eigenvalues j := by
    have heq := hC_herm.eigenvalues_eq j
    simp only [star_trivial, RCLike.re_to_real] at heq
    rw [heq]
    have hCdef : C = (∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H x pq) + nml • 1 := by
      dsimp only [C, nml]; rw [heteroRegForceCov_def]
    have hmul : C *ᵥ b j =
        (∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H x pq) *ᵥ b j + nml • b j := by
      rw [hCdef, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    change (b j : ObsIdx d N₁ N₂ M L → ℝ) ⬝ᵥ (C *ᵥ b j) ≥ nml
    rw [hmul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ (b j : ObsIdx d N₁ N₂ M L → ℝ) ⬝ᵥ
        ((∑ pq : SpeciesPair, (lam pq)⁻¹ • pairForceCov H x pq) *ᵥ b j) := by
      simpa using hS_psd.dotProduct_mulVec_nonneg (b j)
    have h2 : (b j : ObsIdx d N₁ N₂ M L → ℝ) ⬝ᵥ b j = 1 := by
      have hnorm : ⟪b j, b j⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
      rw [PiLp.inner_apply] at hnorm
      simpa [dotProduct, sq] using hnorm
    rw [h2, mul_one]
    linarith [h1]
  have hinv_bj (j : ObsIdx d N₁ N₂ M L) :
      C⁻¹ *ᵥ b j = (hC_herm.eigenvalues j)⁻¹ • b j := by
    have hmu_pos : 0 < hC_herm.eigenvalues j := hnml_pos.trans_le (hmu_ge j)
    have hmul : C *ᵥ b j = hC_herm.eigenvalues j • b j := hC_herm.mulVec_eigenvectorBasis j
    have h2 := congrArg (fun v ↦ C⁻¹ *ᵥ v) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hC_pos.det_pos.ne'),
      Matrix.one_mulVec, Matrix.mulVec_smul] at h2
    calc C⁻¹ *ᵥ b j = (hC_herm.eigenvalues j)⁻¹ • (hC_herm.eigenvalues j • (C⁻¹ *ᵥ b j)) := by
          rw [smul_smul, inv_mul_cancel₀ hmu_pos.ne', one_smul]
      _ = (hC_herm.eigenvalues j)⁻¹ • b j := by rw [← h2]
  have hstep1 : Matrix.trace (noiseCovMatrix H lam x) ≤ nml⁻¹ ^ 2 * Matrix.trace Psum := by
    rw [noiseCovMatrix_def, htrace_basis (C⁻¹ * Psum * C⁻¹), htrace_basis Psum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hq_nn : 0 ≤ (b j : ObsIdx d N₁ N₂ M L → ℝ) ⬝ᵥ (Psum *ᵥ b j) := by
      simpa using hPsum_psd.dotProduct_mulVec_nonneg (b j)
    have hleft : (b j : ObsIdx d N₁ N₂ M L → ℝ) ⬝ᵥ ((C⁻¹ * Psum * C⁻¹) *ᵥ b j) =
        (hC_herm.eigenvalues j)⁻¹ ^ 2 *
          ((b j : ObsIdx d N₁ N₂ M L → ℝ) ⬝ᵥ (Psum *ᵥ b j)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hinvT, hinv_bj, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hleft]
    have hinv_le : (hC_herm.eigenvalues j)⁻¹ ^ 2 ≤ nml⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 (hnml_pos.le.trans (hmu_ge j)))
        (inv_anti₀ hnml_pos (hmu_ge j)) 2
    exact mul_le_mul_of_nonneg_right hinv_le hq_nn
  have hPsum_tr : Matrix.trace Psum ≤
      (minLambda lam)⁻¹ ^ 2 * Matrix.trace (datasetForceCov (rkhsKernelExtendZero H) x) := by
    simp only [Psum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [← sum_pairForceCov_eq_datasetForceCov H x, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun pq _ ↦ ?_
    have htr_nn : 0 ≤ Matrix.trace (pairForceCov H x pq) := by
      change 0 ≤ ∑ i, pairForceCov H x pq i i
      exact Finset.sum_nonneg fun i _ ↦ (posSemidef_pairForceCov H x pq).diag_nonneg
    have hinv_le : (lam pq)⁻¹ ^ 2 ≤ (minLambda lam)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 (hlam pq).le) (inv_anti₀ hlmin_pos (minLambda_le lam pq)) 2
    exact mul_le_mul_of_nonneg_right hinv_le htr_nn
  calc Matrix.trace (noiseCovMatrix H lam x) ≤ nml⁻¹ ^ 2 * Matrix.trace Psum := hstep1
    _ ≤ nml⁻¹ ^ 2 *
          ((minLambda lam)⁻¹ ^ 2 * Matrix.trace (datasetForceCov (rkhsKernelExtendZero H) x)) :=
        mul_le_mul_of_nonneg_left hPsum_tr (sq_nonneg _)
    _ ≤ nml⁻¹ ^ 2 *
          ((minLambda lam)⁻¹ ^ 2 * ((M * L * totalAgents N₁ N₂ : ℝ) * maxKappa κ ^ 2 * R ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (trace_datasetForceCov_le H hR hκ hx) (sq_nonneg _)) (sq_nonneg _)
    _ = (maxKappa κ ^ 2 * R ^ 2) / (minLambda lam ^ 2 * M * L * totalAgents N₁ N₂) := by
        dsimp only [nml]; field_simp [hM_pos.ne', hL_pos.ne', hN_pos.ne', hlmin_pos.ne']

end NoiseCovariance

/-! ### Noise fluctuation bound and Theorem 5 / Theorem B.4 -/

section Theorem5AndB4

variable {d N₁ N₂ : ℕ} {R : ℝ} {H : SpeciesPair → Type*}
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- Corrected `1/d`-free noise sample-error bound in Theorem 5 / B.4:
$\frac{5 \kappa_{\max} R \sigma \log(8/\delta)}{\lambda_{\min} \sqrt{M L N}}$. -/
noncomputable def noiseErrBound (κ : SpeciesPair → ℝ) (R : ℝ) (lam : SpeciesPair → ℝ)
    (σ : ℝ) (M L N₁ N₂ : ℕ) (δ : ℝ) : ℝ :=
  5 * maxKappa κ * R * σ * Real.log (8 / δ) /
    (minLambda lam * Real.sqrt (M * L * totalAgents N₁ N₂))

/-- Unfolding equation for `noiseErrBound`. -/
theorem noiseErrBound_def (κ : SpeciesPair → ℝ) (R : ℝ) (lam : SpeciesPair → ℝ)
    (σ : ℝ) (M L N₁ N₂ : ℕ) (δ : ℝ) :
    noiseErrBound κ R lam σ M L N₁ N₂ δ =
      5 * maxKappa κ * R * σ * Real.log (8 / δ) /
        (minLambda lam * Real.sqrt (M * L * totalAgents N₁ N₂)) := by
  unfold noiseErrBound; rfl

omit [∀ pq, CompleteSpace (H pq)] in
/-- Total noisy sample-error bound combining Theorem B.3 (`noiseFreeSampleErrBound` at `δ/2`,
matching $\sqrt{2\log(8/\delta)}$) with the Gaussian noise bound `noiseErrBound`. -/
noncomputable def sampleErrBoundWithNoise (κ c : SpeciesPair → ℝ) (R : ℝ)
    (lam : SpeciesPair → ℝ) (σ : ℝ) (φ : ProdRKHS H) (M L N₁ N₂ : ℕ) (δ : ℝ) : ℝ :=
  noiseFreeSampleErrBound κ c R lam φ M (δ / 2) + noiseErrBound κ R lam σ M L N₁ N₂ δ

omit [∀ pq, CompleteSpace (H pq)] in
/-- Unfolding equation for `sampleErrBoundWithNoise`. -/
theorem sampleErrBoundWithNoise_def (κ c : SpeciesPair → ℝ) (R : ℝ)
    (lam : SpeciesPair → ℝ) (σ : ℝ) (φ : ProdRKHS H) (M L N₁ N₂ : ℕ) (δ : ℝ) :
    sampleErrBoundWithNoise κ c R lam σ φ M L N₁ N₂ δ =
      noiseFreeSampleErrBound κ c R lam φ M (δ / 2) +
        noiseErrBound κ R lam σ M L N₁ N₂ δ := by
  unfold sampleErrBoundWithNoise; rfl

private lemma one_lt_log_four_div {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 < Real.log (4 / δ) := by
  have hexp1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have h4 : 4 < 4 / δ := (lt_div_iff₀ hδ₀).2 (by nlinarith)
  exact (Real.lt_log_iff_exp_lt (div_pos (by norm_num) hδ₀)).2 (hexp1.trans h4)

private lemma measurable_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable (fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1⁻¹ *ᵥ p.2) := by
  rw [measurable_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv]
  refine Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.mul ?_ ((measurable_pi_apply j).comp measurable_snd)
  have hdet : Measurable (fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1.det) :=
    continuous_id.matrix_det.measurable.comp measurable_fst
  have hadj : Measurable (fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1.adjugate i j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp
      continuous_id.matrix_adjugate)).measurable.comp measurable_fst
  exact hdet.inv.mul hadj

private noncomputable def coordCLM {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    (pq : SpeciesPair) : H pq →L[ℝ] ProdRKHS H :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun pq' ↦ if h : pq' = pq then h ▸ v else 0
      map_add' := fun x y ↦ WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq' ↦ by
        by_cases h : pq' = pq
        · subst h; simp
        · simp [h])
      map_smul' := fun c x ↦ WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq' ↦ by
        by_cases h : pq' = pq
        · subst h; simp
        · simp [h]) }
    1 fun x ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2, Finset.sum_eq_single pq]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma measurable_rkhsKernelExtendZero {R : ℝ} {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (hR : 0 ≤ R) (hker_cont : ∀ pq, Continuous (rkhsKer H pq)) (pq : SpeciesPair) :
    Measurable (Function.uncurry (rkhsKernelExtendZero H pq)) := by
  have heq : Function.uncurry (rkhsKernelExtendZero H pq) =
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) R).indicator
        (fun q : ℝ × ℝ ↦ ⟪rkhsKer H pq (Set.projIcc 0 R hR q.1),
          rkhsKer H pq (Set.projIcc 0 R hR q.2)⟫_ℝ) := by
    ext ⟨r, r'⟩
    rw [Function.uncurry_apply_pair]
    by_cases hr : r ∈ Set.Icc (0 : ℝ) R <;> by_cases hr' : r' ∈ Set.Icc (0 : ℝ) R
    · simp only [rkhsKernelExtendZero_of_mem H pq hr hr',
        rkhsKernel_def, Set.indicator_of_mem (Set.mk_mem_prod hr hr'),
        Set.projIcc_of_mem hR hr, Set.projIcc_of_mem hR hr', inner_rkhsKer_right]
    · have hnot : (r, r') ∉ Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) R := fun h ↦ hr' h.2
      rw [rkhsKernelExtendZero_def, rkhsFeature_of_notMem H pq hr', inner_zero_right,
        Set.indicator_of_notMem hnot]
    · have hnot : (r, r') ∉ Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) R := fun h ↦ hr h.1
      rw [rkhsKernelExtendZero_def, rkhsFeature_of_notMem H pq hr, inner_zero_left,
        Set.indicator_of_notMem hnot]
    · have hnot : (r, r') ∉ Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) R := fun h ↦ hr h.1
      rw [rkhsKernelExtendZero_def, rkhsFeature_of_notMem H pq hr, inner_zero_left,
        Set.indicator_of_notMem hnot]
  rw [heq]
  exact ((Continuous.inner ((hker_cont pq).comp (continuous_projIcc.comp continuous_fst))
    ((hker_cont pq).comp (continuous_projIcc.comp continuous_snd))).measurable).indicator
    (measurableSet_Icc.prod measurableSet_Icc)

private lemma measurable_heteroRegForceCov {M L : ℕ} (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq)) (lam : SpeciesPair → ℝ) :
    Measurable (fun x : Fin M → Fin L → StateVec d N₁ N₂ ↦ heteroRegForceCov H lam x) := by
  have hkern_meas := measurable_rkhsKernelExtendZero hR hker_cont
  have hstate_meas (m : Fin M) (l : Fin L) :
      Measurable (fun x : Fin M → Fin L → StateVec d N₁ N₂ ↦ x m l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply m)
  have hpair_dist_meas (m : Fin M) (l : Fin L) (i i' : AgentIdx N₁ N₂) :
      Measurable (fun x : Fin M → Fin L → StateVec d N₁ N₂ ↦ pairDist (x m l) i i') :=
    (measurable_pairDist i i').comp (hstate_meas m l)
  have hdisp_meas (m : Fin M) (l : Fin L) (i i' : AgentIdx N₁ N₂) (α : Fin d) :
      Measurable (fun x : Fin M → Fin L → StateVec d N₁ N₂ ↦ dispVec (x m l) i i' α) :=
    (EuclideanSpace.proj α).continuous.measurable.comp
      ((measurable_dispVec i i').comp (hstate_meas m l))
  change Measurable (fun (x : Fin M → Fin L → StateVec d N₁ N₂)
    (idx idx' : ObsIdx d N₁ N₂ M L) ↦ heteroRegForceCov H lam x idx idx')
  rw [measurable_pi_iff]; intro idx
  rw [measurable_pi_iff]; intro idx'
  simp only [heteroRegForceCov_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    pairForceCov_def, smul_eq_mul]
  refine Measurable.add ?_ measurable_const
  refine Finset.measurable_sum Finset.univ fun pq _ ↦
    Measurable.const_mul (Measurable.const_mul ?_ _) _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dispDesignMatrix_def,
    pairKernelMatrix_def, Matrix.of_apply]
  refine Finset.measurable_sum Finset.univ fun u _ ↦ Measurable.mul
    (Finset.measurable_sum Finset.univ fun v _ ↦ Measurable.mul ?_ ?_) ?_
  · split_ifs
    · exact hdisp_meas _ _ _ _ _
    · exact measurable_const
  · split_ifs
    · exact (hkern_meas pq).comp
        ((hpair_dist_meas _ _ _ _).prodMk (hpair_dist_meas _ _ _ _))
    · exact measurable_const
  · split_ifs
    · exact hdisp_meas _ _ _ _ _
    · exact measurable_const

private lemma measurable_prod_krrEstimator_sub {M L : ℕ} (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ totalAgents N₁ N₂)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq) (φ₀ : ProdRKHS H) :
    Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ) ↦
      ‖krrEstimator (H := H) lam p.1 p.2 - φ₀‖) := by
  have hker_meas (pq : SpeciesPair) : StronglyMeasurable (extendZeroKer H pq) :=
    stronglyMeasurable_extendZeroKer hR hker_cont pq
  have hstate_meas (m : Fin M) (l : Fin L) :
      Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ) ↦
        p.1 m l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply m).comp measurable_fst)
  have hpair_dist_meas (m : Fin M) (l : Fin L) (i i' : AgentIdx N₁ N₂) :
      Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ) ↦
        pairDist (p.1 m l) i i') :=
    (measurable_pairDist i i').comp (hstate_meas m l)
  have hdisp_meas (m : Fin M) (l : Fin L) (i i' : AgentIdx N₁ N₂) (α : Fin d) :
      Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ) ↦
        dispVec (p.1 m l) i i' α) :=
    (EuclideanSpace.proj α).continuous.measurable.comp
      ((measurable_dispVec i i').comp (hstate_meas m l))
  have hcov_meas :
      Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ) ↦
        heteroRegForceCov H lam p.1) :=
    (measurable_heteroRegForceCov (H := H) hR hker_cont lam).comp measurable_fst
  have hv_meas :
      Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ) ↦
        (heteroRegForceCov H lam p.1)⁻¹ *ᵥ p.2) := by
    simpa only [Function.comp_def] using
      measurable_inv_mulVec.comp (hcov_meas.prodMk measurable_snd)
  have hcoeff_meas (pq : SpeciesPair) (m : Fin M) (l : Fin L) (i i' : AgentIdx N₁ N₂)
      (h : agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2) :
      Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ) ↦
        heteroKRRDualCoeffs H lam p.1 p.2 pq ⟨⟨m, l⟩, ⟨i, i'⟩⟩) := by
    simp only [heteroKRRDualCoeffs_def, h, and_self, ↓reduceIte]
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun α _ ↦ ?_) _
    have hidx : Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) ×
        (ObsIdx d N₁ N₂ M L → ℝ) ↦
        ((heteroRegForceCov H lam p.1)⁻¹ *ᵥ p.2) ⟨(m, l), ⟨i, α⟩⟩) := by
      simpa only [Function.comp_def] using
        (measurable_pi_apply (⟨(m, l), (i, α)⟩ : ObsIdx d N₁ N₂ M L)).comp hv_meas
    exact (hdisp_meas m l i i' α).mul hidx
  have hcomp_meas (pq : SpeciesPair) : StronglyMeasurable
      (fun p : (Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ) ↦
        representerElement H p.1 (heteroKRRDualCoeffs H lam p.1 p.2) pq) := by
    simp only [representerElement_def]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun m _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun i' _ ↦ ?_
    split_ifs with h
    · have hk : StronglyMeasurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) ×
          (ObsIdx d N₁ N₂ M L → ℝ) ↦
          extendZeroKer H pq (pairDist (p.1 m l) i i')) := by
        simpa only [Function.comp_def] using
          (hker_meas pq).comp_measurable (hpair_dist_meas m l i i')
      exact (hcoeff_meas pq m l i i' h).stronglyMeasurable.smul hk
    · exact stronglyMeasurable_const
  have hsum_meas : StronglyMeasurable
      (fun p : (Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ) ↦
        ∑ pq : SpeciesPair, coordCLM pq
          (representerElement H p.1 (heteroKRRDualCoeffs H lam p.1 p.2) pq)) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun pq _ ↦ by
      simpa only [Function.comp_def] using
        (coordCLM pq).continuous.comp_stronglyMeasurable (hcomp_meas pq)
  have hcoord_apply (pq pq' : SpeciesPair) (v : H pq) :
      (coordCLM pq v) pq' = if h : pq' = pq then h ▸ v else 0 := rfl
  have heq_sum :
      (fun p : (Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ) ↦
        ‖krrEstimator (H := H) lam p.1 p.2 - φ₀‖) =
      fun p ↦ ‖(∑ pq : SpeciesPair, coordCLM pq
        (representerElement H p.1 (heteroKRRDualCoeffs H lam p.1 p.2) pq)) - φ₀‖ := by
    funext p; congr 1
    rw [← representerElement_hetero_eq_krrEstimator H hM hL hN hlam p.1 p.2]
    congr 1
    refine (WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq' ↦ ?_)).symm
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single pq']
    · change (coordCLM pq' _) pq' = _; rw [hcoord_apply]; simp
    · intro b _ hb; change (coordCLM b _) pq' = 0; rw [hcoord_apply]; simp [Ne.symm hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [heq_sum]
  exact (hsum_meas.sub stronglyMeasurable_const).norm.measurable

private lemma measurable_empSamplingOp_left {M L : ℕ} (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq)) (φ : ProdRKHS H) :
    Measurable (fun x : Fin M → Fin L → StateVec d N₁ N₂ ↦ empSamplingOp x φ) := by
  rw [measurable_pi_iff]; intro ⟨⟨m, l⟩, ⟨i, α⟩⟩
  simp only [empSamplingOp_apply, interactionForce_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, prodRKHSExtendZero_apply]
  have hstate : Measurable (fun x : Fin M → Fin L → StateVec d N₁ N₂ ↦ x m l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply m)
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i' _ ↦
    Measurable.mul ?_ ?_) _
  · exact (measurable_extendZero hR hker_cont _ _).comp ((measurable_pairDist i i').comp hstate)
  · exact (EuclideanSpace.proj α).continuous.measurable.comp
      ((measurable_dispVec i i').comp hstate)

private lemma aemeasurable_trajState_supp {M L : ℕ}
    {μ₀ : Measure (StateVec d N₁ N₂)}
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hlawX : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P) :
    ∀ᵐ ω ∂P, ∀ m l i i', pairDist (Xdata m ω l) i i' ∈ Set.Icc (0 : ℝ) R := by
  refine ae_all_iff.2 fun m ↦ ae_all_iff.2 fun l ↦ ?_
  have h1 : (trajStateMeasure μ₀ traj)
      {X | ¬ ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} = 0 := hsupp
  rw [trajStateMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top L))] at h1
  have hsum : ∀ s : Finset (Fin L),
      (∑ j ∈ s, μ₀.map (traj j)) {X | ¬ ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} =
        ∑ j ∈ s, μ₀.map (traj j) {X | ¬ ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hsum, Finset.sum_eq_zero_iff] at h1
  have hl := h1 l (Finset.mem_univ l)
  have hmeas_set :
      MeasurableSet {X : StateVec d N₁ N₂ | ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} := by
    have heq : {X : StateVec d N₁ N₂ | ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} =
        ⋂ i : AgentIdx N₁ N₂, ⋂ i' : AgentIdx N₁ N₂,
          (fun X ↦ pairDist X i i') ⁻¹' Set.Icc (0 : ℝ) R := by ext X; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun i' ↦
      measurableSet_Icc.preimage (measurable_pairDist i i')
  have h2 : ∀ᵐ X ∂(μ₀.map (traj l)), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R := hl
  rwa [← (hlawX m l).map_eq, ae_map_iff (hlawX m l).aemeasurable hmeas_set] at h2

private lemma krrEstimator_eps_slice_sub {M L : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 < L)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    {x : Fin M → Fin L → StateVec d N₁ N₂}
    (hx : ∀ m l i i', pairDist (x m l) i i' ∈ Set.Icc (0 : ℝ) R)
    {Ω : Type*} {eps : ObsIdx d N₁ N₂ M L → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let A := noiseCovMatrix H lam x
    let Z : ObsIdx d N₁ N₂ M L → Ω → ℝ := fun idx ω ↦ σ⁻¹ * eps idx ω
    let B := noiseErrBound κ R lam σ M L N₁ N₂ δ
    {ω | B < ‖krrEstimator (H := H) lam x (fun idx ↦ eps idx ω)‖} ⊆
      {ω | 8 * Real.sqrt (∑ i, ∑ j, A i j ^ 2 * Real.log (2 / (δ / 2))) +
          16 * ‖A‖ * Real.log (2 / (δ / 2)) <
        |quadForm A Z ω - Matrix.trace A|} := by
  intro A Z B ω hω
  have hN : 1 ≤ totalAgents N₁ N₂ := by simp only [totalAgents_def]; omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 hN
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hlmin_pos : 0 < minLambda lam := minLambda_pos hlam
  have hA_psd : A.PosSemidef := posSemidef_noiseCovMatrix H hM hL hN hlam x
  have hAtr : Matrix.trace A ≤
      (maxKappa κ ^ 2 * R ^ 2) / (minLambda lam ^ 2 * M * L * totalAgents N₁ N₂) :=
    trace_noiseCovMatrix_le H hR hM hL hN hκ hlam hx
  have hAtr_nn : 0 ≤ Matrix.trace A := by
    change 0 ≤ ∑ i, A i i
    exact Finset.sum_nonneg fun _ _ ↦ hA_psd.diag_nonneg
  have hA_op : ‖A‖ ≤ Matrix.trace A := psd_l2_opNorm_le_trace hA_psd
  have hA_hs : ∑ i, ∑ j, A i j ^ 2 ≤ Matrix.trace A ^ 2 := psd_sum_sq_le_trace_sq hA_psd
  have hL4_gt1 : 1 < Real.log (4 / δ) := one_lt_log_four_div hδ₀ hδ₁
  have hL4_pos : 0 < Real.log (4 / δ) := zero_lt_one.trans hL4_gt1
  have hL4_le_L8 : Real.log (4 / δ) ≤ Real.log (8 / δ) :=
    Real.log_le_log (div_pos (by norm_num) hδ₀) (by gcongr; norm_num)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; rw [noiseErrBound_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkmax) hR)
      hσ.le) (hL4_pos.le.trans hL4_le_L8)) (mul_nonneg hlmin_pos.le (Real.sqrt_nonneg _))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hle
  rw [not_lt] at hle
  have hq_le : quadForm A Z ω ≤
      Matrix.trace A + 8 * Real.sqrt (∑ i, ∑ j, A i j ^ 2 * Real.log (4 / δ)) +
        16 * ‖A‖ * Real.log (4 / δ) := by
    have hdiv : 2 / (δ / 2) = 4 / δ := by ring
    rw [hdiv] at hle
    linarith [le_abs_self (quadForm A Z ω - Matrix.trace A)]
  have hsum_eq : ∑ i, ∑ j, A i j ^ 2 * Real.log (4 / δ) =
      (∑ i, ∑ j, A i j ^ 2) * Real.log (4 / δ) := by simp_rw [← Finset.sum_mul]
  have hsq_step : quadForm A Z ω ≤ Matrix.trace A * (5 * Real.log (8 / δ)) ^ 2 := by
    have h1 : Real.sqrt ((∑ i, ∑ j, A i j ^ 2) * Real.log (4 / δ)) ≤
        Matrix.trace A * Real.sqrt (Real.log (4 / δ)) := by
      calc Real.sqrt ((∑ i, ∑ j, A i j ^ 2) * Real.log (4 / δ))
          ≤ Real.sqrt (Matrix.trace A ^ 2 * Real.log (4 / δ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hA_hs hL4_pos.le)
        _ = Matrix.trace A * Real.sqrt (Real.log (4 / δ)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hAtr_nn]
    have h2 : Matrix.trace A + 8 * (Matrix.trace A * Real.sqrt (Real.log (4 / δ))) +
        16 * Matrix.trace A * Real.log (4 / δ) ≤
        Matrix.trace A * (5 * Real.log (4 / δ)) ^ 2 := by
      have hs_le : Real.sqrt (Real.log (4 / δ)) ≤ Real.log (4 / δ) :=
        Real.sqrt_le_iff.2 ⟨hL4_pos.le, by nlinarith⟩
      have h1_le : 1 ≤ Real.log (4 / δ) ^ 2 := by nlinarith
      have hL_le : Real.log (4 / δ) ≤ Real.log (4 / δ) ^ 2 := by nlinarith
      nlinarith
    have h3 : Matrix.trace A * (5 * Real.log (4 / δ)) ^ 2 ≤
        Matrix.trace A * (5 * Real.log (8 / δ)) ^ 2 := by gcongr
    rw [hsum_eq] at hq_le
    linarith [hq_le, mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_op (by norm_num : (0 : ℝ) ≤ 16))
        hL4_pos.le]
  have hnorm_sq :
      ‖krrEstimator (H := H) lam x (fun idx ↦ eps idx ω)‖ ^ 2 = σ ^ 2 * quadForm A Z ω := by
    rw [norm_sq_krrEstimator_eq_quadForm H hM hL hN hlam]
    simp only [A, quadForm_def, Z, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hσ.ne']
  have hB_sq : ‖krrEstimator (H := H) lam x (fun idx ↦ eps idx ω)‖ ^ 2 ≤ B ^ 2 := by
    have hmln_nn : (0 : ℝ) ≤ M * L * totalAgents N₁ N₂ := by positivity
    rw [hnorm_sq]
    calc σ ^ 2 * quadForm A Z ω
        ≤ σ ^ 2 * (Matrix.trace A * (5 * Real.log (8 / δ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_step (sq_nonneg _)
      _ ≤ σ ^ 2 * (((maxKappa κ ^ 2 * R ^ 2) /
            (minLambda lam ^ 2 * M * L * totalAgents N₁ N₂)) * (5 * Real.log (8 / δ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAtr (sq_nonneg _)) (sq_nonneg _)
      _ = B ^ 2 := by
          dsimp only [B]
          rw [noiseErrBound_def, div_pow]
          simp only [mul_pow, Real.sq_sqrt hmln_nn]
          field_simp [hlmin_pos.ne', hM_pos.ne', hL_pos.ne', hN_pos.ne']
  have hnorm_le_B : ‖krrEstimator (H := H) lam x (fun idx ↦ eps idx ω)‖ ≤ B :=
    (abs_le_of_sq_le_sq' hB_sq hB_nn).2
  linarith

/-- Gaussian Hanson–Wright confidence bound on the noise estimation term
$\|(B_M + \Lambda)^{-1} A_M^* \mathbb{W}_M\|_{\prod_{p,q} \mathcal{H}_{K^{pq}}}$
at confidence $1 - \delta/2$ (`\label{hbound}`, Theorem 5 / Theorem B.4). -/
theorem krrEstimator_noise_confidence {M L : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)}
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hlawX : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P)
    {eps : ObsIdx d N₁ N₂ M L → Ω → ℝ}
    (hindepEps : iIndepFun eps P)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hlawEps : ∀ idx, HasLaw (eps idx) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hindepXE : IndepFun (fun ω (m : Fin M) (l : Fin L) ↦ Xdata m ω l)
      (fun ω (idx : ObsIdx d N₁ N₂ M L) ↦ eps idx ω) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ / 2 ≤ P.real {ω |
      ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖ ≤
        noiseErrBound κ R lam σ M L N₁ N₂ δ} := by
  have hN : 1 ≤ totalAgents N₁ N₂ := by simp only [totalAgents_def]; omega
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hlmin_pos : 0 < minLambda lam := minLambda_pos hlam
  have hlog8_pos : 0 < Real.log (8 / δ) := Real.log_pos ((one_lt_div hδ₀).2 (by linarith))
  let B : ℝ := noiseErrBound κ R lam σ M L N₁ N₂ δ
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; rw [noiseErrBound_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkmax) hR)
      hσ) hlog8_pos.le) (mul_nonneg hlmin_pos.le (Real.sqrt_nonneg _))
  have hX_aem : AEMeasurable (fun ω (m : Fin M) ↦ Xdata m ω) P :=
    aemeasurable_pi_iff.2 fun m ↦ aemeasurable_pi_iff.2 fun l ↦ (hlawX m l).aemeasurable
  have hE_aem : AEMeasurable (fun ω (idx : ObsIdx d N₁ N₂ M L) ↦ eps idx ω) P :=
    aemeasurable_pi_iff.2 fun idx ↦ (hlawEps idx).aemeasurable
  have hmeas_zero : Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) ×
      (ObsIdx d N₁ N₂ M L → ℝ) ↦ ‖krrEstimator (H := H) lam p.1 p.2‖) := by
    simpa only [sub_zero] using measurable_prod_krrEstimator_sub hR hker_cont hM hL hN hlam 0
  have hnorm_aem : AEMeasurable (fun ω ↦
      ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖) P := by
    simpa only [Function.comp_def] using hmeas_zero.comp_aemeasurable (hX_aem.prodMk hE_aem)
  have hGood_null : NullMeasurableSet {ω |
      ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖ ≤ B} P :=
    hnorm_aem.nullMeasurable measurableSet_Iic
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hzero (idx : ObsIdx d N₁ N₂ M L) : eps idx =ᵐ[P] 0 := by
      have hlaw0 : HasLaw (eps idx) (Measure.dirac 0) P := by
        convert hlawEps idx
        erw [show (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 from by ext; simp,
          gaussianReal_zero_var]
      have hnull : P {ω | eps idx ω ≠ 0} = 0 := by
        have hm := Measure.map_apply_of_aemeasurable hlaw0.aemeasurable
          (measurableSet_singleton (0 : ℝ)).compl
        rw [hlaw0.map_eq, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl] at hm
        simpa [Set.preimage, Set.mem_compl_iff, Set.mem_singleton_iff] using hm.symm
      exact ae_iff.2 hnull
    have hall : ∀ᵐ ω ∂P, ∀ idx, eps idx ω = 0 := ae_all_iff.2 hzero
    have hae_le : ∀ᵐ ω ∂P,
        ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖ ≤ B := by
      filter_upwards [hall] with ω hω
      have hw : (fun idx ↦ eps idx ω) = (0 : ObsIdx d N₁ N₂ M L → ℝ) := funext hω
      rw [hw, krrEstimator_def, map_zero, map_zero, norm_zero]
      exact hB_nn
    have hcompl0 : P {ω |
        ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖ ≤ B}ᶜ = 0 :=
      ae_iff.1 hae_le
    have hadd := measure_add_measure_compl₀ hGood_null
    rw [measure_univ, hcompl0, add_zero] at hadd
    rw [Measure.real, hadd, ENNReal.toReal_one]
    linarith
  · let Z : ObsIdx d N₁ N₂ M L → Ω → ℝ := fun idx ω ↦ σ⁻¹ * eps idx ω
    have hZ_indep : iIndepFun Z P :=
      hindepEps.comp (fun _ z ↦ σ⁻¹ * z) (fun _ ↦ measurable_const_mul σ⁻¹)
    have hZ_law (idx : ObsIdx d N₁ N₂ M L) : HasLaw (Z idx) (gaussianReal 0 1) P := by
      refine ⟨(measurable_const_mul σ⁻¹).comp_aemeasurable (hlawEps idx).aemeasurable, ?_⟩
      change Measure.map ((fun z ↦ σ⁻¹ * z) ∘ eps idx) P = gaussianReal 0 1
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul σ⁻¹).aemeasurable
        (hlawEps idx).aemeasurable]
      let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
      have hmap : Measure.map (eps idx) P = gaussianReal 0 v := (hlawEps idx).map_eq
      rw [hmap, gaussianReal_map_const_mul, mul_zero]
      congr 1; apply NNReal.eq; change (σ⁻¹) ^ 2 * σ ^ 2 = 1; field_simp [hσ_pos.ne']
    let fx : Ω → (Fin M → Fin L → StateVec d N₁ N₂) := fun ω m l ↦ Xdata m ω l
    let ge : Ω → (ObsIdx d N₁ N₂ M L → ℝ) := fun ω idx ↦ eps idx ω
    let BadSet : Set ((Fin M → Fin L → StateVec d N₁ N₂) × (ObsIdx d N₁ N₂ M L → ℝ)) :=
      {p | B < ‖krrEstimator (H := H) lam p.1 p.2‖}
    have hBadSet_meas : MeasurableSet BadSet := measurableSet_Ioi.preimage hmeas_zero
    have hmap_prod : P.map (fun ω ↦ (fx ω, ge ω)) = (P.map fx).prod (P.map ge) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX_aem hE_aem).1 hindepXE
    have hae_supp : ∀ᵐ x ∂(P.map fx), ∀ m l i i',
        pairDist (x m l) i i' ∈ Set.Icc (0 : ℝ) R := by
      have hmeas_supp : MeasurableSet
          {x : Fin M → Fin L → StateVec d N₁ N₂ |
            ∀ m l i i', pairDist (x m l) i i' ∈ Set.Icc (0 : ℝ) R} := by
        have heq : {x : Fin M → Fin L → StateVec d N₁ N₂ |
              ∀ m l i i', pairDist (x m l) i i' ∈ Set.Icc (0 : ℝ) R} =
            ⋂ m : Fin M, ⋂ l : Fin L, ⋂ i : AgentIdx N₁ N₂, ⋂ i' : AgentIdx N₁ N₂,
              (fun x ↦ pairDist (x m l) i i') ⁻¹' Set.Icc (0 : ℝ) R := by ext x; simp
        rw [heq]
        exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun l ↦
          MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun i' ↦
            measurableSet_Icc.preimage ((measurable_pairDist i i').comp
              ((measurable_pi_apply l).comp (measurable_pi_apply m)))
      rw [ae_map_iff hX_aem hmeas_supp]
      exact aemeasurable_trajState_supp hsupp hlawX
    have hslice (x : Fin M → Fin L → StateVec d N₁ N₂)
        (hx : ∀ m l i i', pairDist (x m l) i i' ∈ Set.Icc (0 : ℝ) R) :
        (P.map ge) (Prod.mk x ⁻¹' BadSet) ≤ ENNReal.ofReal (δ / 2) := by
      have hslice_eq : (P.map ge) (Prod.mk x ⁻¹' BadSet) =
          P {ω | B < ‖krrEstimator (H := H) lam x (fun idx ↦ eps idx ω)‖} := by
        have hpre : MeasurableSet (Prod.mk x ⁻¹' BadSet) :=
          hBadSet_meas.preimage measurable_prodMk_left
        rw [Measure.map_apply_of_aemeasurable hE_aem hpre]; rfl
      have hsub := krrEstimator_eps_slice_sub (H := H) (eps := eps)
        hN₁ hN₂ hR hM hL hκ hlam hx hσ_pos hδ₀ hδ₁
      have hhw := gaussian_hansonWright_bound hZ_indep hZ_law (noiseCovMatrix H lam x)
        (half_pos hδ₀) (by linarith)
      have hreal_le :
          P.real {ω | B < ‖krrEstimator (H := H) lam x (fun idx ↦ eps idx ω)‖} ≤ δ / 2 :=
        (measureReal_mono hsub).trans hhw
      simp only [Measure.real] at hreal_le
      rw [hslice_eq, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hBad_eq :
        P {ω | B < ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖} =
          ∫⁻ x, (P.map ge) (Prod.mk x ⁻¹' BadSet) ∂(P.map fx) := by
      have h1 : P {ω | B < ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω)
            (fun idx ↦ eps idx ω)‖} =
          (P.map (fun ω ↦ (fx ω, ge ω))) BadSet := by
        rw [Measure.map_apply_of_aemeasurable (hX_aem.prodMk hE_aem) hBadSet_meas]; rfl
      have : IsProbabilityMeasure (P.map ge) :=
        (Measure.isProbabilityMeasure_map_iff hE_aem).mpr inferInstance
      rw [h1, hmap_prod, Measure.prod_apply hBadSet_meas]
    have hP_bad_le :
        P {ω | B < ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖} ≤
          ENNReal.ofReal (δ / 2) := by
      rw [hBad_eq]
      have h_ae_le : (fun x ↦ (P.map ge) (Prod.mk x ⁻¹' BadSet)) ≤ᵐ[P.map fx]
            fun _ ↦ ENNReal.ofReal (δ / 2) := by
        filter_upwards [hae_supp] with x hx; exact hslice x hx
      have : IsProbabilityMeasure (P.map fx) :=
        (Measure.isProbabilityMeasure_map_iff hX_aem).mpr inferInstance
      calc ∫⁻ x, (P.map ge) (Prod.mk x ⁻¹' BadSet) ∂(P.map fx)
          ≤ ∫⁻ _x, ENNReal.ofReal (δ / 2) ∂(P.map fx) := lintegral_mono_ae h_ae_le
        _ = ENNReal.ofReal (δ / 2) := by simp
    have hreal_bad :
        P.real {ω | B < ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω)
          (fun idx ↦ eps idx ω)‖} ≤ δ / 2 := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (half_pos hδ₀).le]
      exact ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hP_bad_le
    have hcompl :
        {ω | ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖ ≤ B} =
          {ω | B < ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω)
            (fun idx ↦ eps idx ω)‖}ᶜ := by ext ω; simp [not_lt]
    have hadd :
        P {ω | ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖ ≤ B} +
          P {ω | B < ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω)
            (fun idx ↦ eps idx ω)‖} = 1 := by
      have h1 := measure_add_measure_compl₀ hGood_null
      nth_rw 2 [hcompl] at h1
      rwa [compl_compl, measure_univ] at h1
    have hreal :
        P.real {ω | ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω)
            (fun idx ↦ eps idx ω)‖ ≤ B} +
          P.real {ω | B < ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω)
            (fun idx ↦ eps idx ω)‖} = 1 := by
      simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        hadd, ENNReal.toReal_one]
    linarith

/-- **Theorem 5 / Theorem B.4**: with probability at least $1 - \delta$, the
noisy KRR estimator satisfies
$\|\boldsymbol{\phi}_{\prod \mathcal{H}}^{\lambda, M} -
\boldsymbol{\phi}_{\prod \mathcal{H}}^{\lambda, \infty}\|_{\prod \mathcal{H}} \le
\mathrm{sampleErrBoundWithNoise}$ (corrected `1/d`-free noise scaling). -/
theorem noisy_sample_error_confidence {M L : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {c : SpeciesPair → ℝ} (hc : SatisfiesCoercivity H (trajStateMeasure μ₀ traj) c)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (φ : ProdRKHS H)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hindepX : iIndepFun Xdata P)
    (hlawX : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P)
    {eps : ObsIdx d N₁ N₂ M L → Ω → ℝ}
    (hindepEps : iIndepFun eps P)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hlawEps : ∀ idx, HasLaw (eps idx) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hindepXE : IndepFun (fun ω (m : Fin M) (l : Fin L) ↦ Xdata m ω l)
      (fun ω (idx : ObsIdx d N₁ N₂ M L) ↦ eps idx ω) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ ≤ P.real {ω |
      ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω)
            (empSamplingOp (fun m ↦ Xdata m ω) φ + fun idx ↦ eps idx ω) -
          @popRegularizedEstimator d N₁ N₂ R H _ _ _ _ hR hker_cont κ hκ
            (trajStateMeasure μ₀ traj) (isProbabilityMeasure_trajState hL htraj) hsupp lam φ‖ ≤
        sampleErrBoundWithNoise κ c R lam σ φ M L N₁ N₂ δ} := by
  have : IsProbabilityMeasure (trajStateMeasure μ₀ traj) :=
    isProbabilityMeasure_trajState hL htraj
  have hN : 1 ≤ totalAgents N₁ N₂ := by simp only [totalAgents_def]; omega
  set φ_inf := popRegularizedEstimator hR hker_cont hκ hsupp lam φ
  have hnf := noiseFree_sample_error_confidence hN₁ hN₂ hR hM hL hker_cont hκ htraj hsupp hc hlam
    φ hindepX hlawX (half_pos hδ₀) (by linarith)
  have hns := krrEstimator_noise_confidence hN₁ hN₂ hR hM hL hker_cont hκ hsupp hlam hlawX
    hindepEps hσ hlawEps hindepXE hδ₀ hδ₁
  set G1 := {ω | ‖noiseFreeKRREstimator lam (fun m ↦ Xdata m ω) φ - φ_inf‖ ≤
    noiseFreeSampleErrBound κ c R lam φ M (δ / 2)}
  set G2 := {ω | ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖ ≤
    noiseErrBound κ R lam σ M L N₁ N₂ δ}
  set Good := {ω | ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω)
      (empSamplingOp (fun m ↦ Xdata m ω) φ + fun idx ↦ eps idx ω) - φ_inf‖ ≤
    sampleErrBoundWithNoise κ c R lam σ φ M L N₁ N₂ δ}
  have hnf_krr (x : Fin M → Fin L → StateVec d N₁ N₂) :
      krrEstimator (H := H) lam x (empSamplingOp x φ) = noiseFreeKRREstimator lam x φ := by
    rw [krrEstimator_def, noiseFreeKRREstimator_def, empNormalOp_def,
      ContinuousLinearMap.comp_apply]
  have hsub : Goodᶜ ⊆ G1ᶜ ∪ G2ᶜ := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, not_or, not_not, not_not] at hnot
    obtain ⟨h1, h2⟩ := hnot
    simp only [G1, G2, Set.mem_ofPred_eq] at h1 h2
    apply hω
    simp only [Good, Set.mem_ofPred_eq]
    rw [krrEstimator_add, hnf_krr]
    calc ‖noiseFreeKRREstimator lam (fun m ↦ Xdata m ω) φ +
          krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω) - φ_inf‖
        = ‖(noiseFreeKRREstimator lam (fun m ↦ Xdata m ω) φ - φ_inf) +
            krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖ := by
          congr 1; abel
      _ ≤ ‖noiseFreeKRREstimator lam (fun m ↦ Xdata m ω) φ - φ_inf‖ +
          ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖ :=
          norm_add_le _ _
      _ ≤ sampleErrBoundWithNoise κ c R lam σ φ M L N₁ N₂ δ := by
          rw [sampleErrBoundWithNoise_def]; exact add_le_add h1 h2
  have hX_aem : AEMeasurable (fun ω (m : Fin M) ↦ Xdata m ω) P :=
    aemeasurable_pi_iff.2 fun m ↦ aemeasurable_pi_iff.2 fun l ↦ (hlawX m l).aemeasurable
  have hE_aem : AEMeasurable (fun ω (idx : ObsIdx d N₁ N₂ M L) ↦ eps idx ω) P :=
    aemeasurable_pi_iff.2 fun idx ↦ (hlawEps idx).aemeasurable
  have hmeas_zero : Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) ×
      (ObsIdx d N₁ N₂ M L → ℝ) ↦ ‖krrEstimator (H := H) lam p.1 p.2‖) := by
    simpa only [sub_zero] using measurable_prod_krrEstimator_sub hR hker_cont hM hL hN hlam 0
  have hmeas_diff : Measurable (fun p : (Fin M → Fin L → StateVec d N₁ N₂) ×
      (ObsIdx d N₁ N₂ M L → ℝ) ↦ ‖krrEstimator (H := H) lam p.1 p.2 - φ_inf‖) :=
    measurable_prod_krrEstimator_sub hR hker_cont hM hL hN hlam φ_inf
  have hA_aem : AEMeasurable (fun ω ↦ empSamplingOp (H := H) (fun m ↦ Xdata m ω) φ) P := by
    simpa only [Function.comp_def] using
      (measurable_empSamplingOp_left hR hker_cont φ).comp_aemeasurable hX_aem
  have hG2_null : NullMeasurableSet G2 P := by
    have h2 : AEMeasurable (fun ω ↦
        ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω) (fun idx ↦ eps idx ω)‖) P := by
      simpa only [Function.comp_def] using hmeas_zero.comp_aemeasurable (hX_aem.prodMk hE_aem)
    exact h2.nullMeasurable measurableSet_Iic
  have hG1_null : NullMeasurableSet G1 P := by
    have heq : (fun ω ↦ ‖noiseFreeKRREstimator lam (fun m ↦ Xdata m ω) φ - φ_inf‖) =
        fun ω ↦ ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω)
          (empSamplingOp (fun m ↦ Xdata m ω) φ) - φ_inf‖ :=
      funext fun ω ↦ by rw [hnf_krr]
    have hae : AEMeasurable (fun ω ↦
        ‖noiseFreeKRREstimator lam (fun m ↦ Xdata m ω) φ - φ_inf‖) P := by
      rw [heq]
      simpa only [Function.comp_def] using hmeas_diff.comp_aemeasurable (hX_aem.prodMk hA_aem)
    exact hae.nullMeasurable measurableSet_Iic
  have hGood_null : NullMeasurableSet Good P := by
    have hg : AEMeasurable (fun ω ↦
        ‖krrEstimator (H := H) lam (fun m ↦ Xdata m ω)
          (empSamplingOp (fun m ↦ Xdata m ω) φ + fun idx ↦ eps idx ω) - φ_inf‖) P := by
      simpa only [Function.comp_def, Pi.add_apply] using
        hmeas_diff.comp_aemeasurable (hX_aem.prodMk (hA_aem.add hE_aem))
    exact hg.nullMeasurable measurableSet_Iic
  have hG1_compl : P.real G1ᶜ ≤ δ / 2 := by
    have hadd := measure_add_measure_compl₀ hG1_null
    rw [measure_univ] at hadd
    have hreal : P.real G1 + P.real G1ᶜ = 1 := by
      simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        hadd, ENNReal.toReal_one]
    linarith
  have hG2_compl : P.real G2ᶜ ≤ δ / 2 := by
    have hadd := measure_add_measure_compl₀ hG2_null
    rw [measure_univ] at hadd
    have hreal : P.real G2 + P.real G2ᶜ = 1 := by
      simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        hadd, ENNReal.toReal_one]
    linarith
  have hcompl_le : P.real Goodᶜ ≤ δ := by
    calc P.real Goodᶜ ≤ P.real (G1ᶜ ∪ G2ᶜ) := measureReal_mono hsub
      _ ≤ P.real G1ᶜ + P.real G2ᶜ := measureReal_union_le G1ᶜ G2ᶜ
      _ ≤ δ / 2 + δ / 2 := add_le_add hG1_compl hG2_compl
      _ = δ := add_halves δ
  have hadd := measure_add_measure_compl₀ hGood_null
  rw [measure_univ] at hadd
  have hreal : P.real Good + P.real Goodᶜ = 1 := by
    simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      hadd, ENNReal.toReal_one]
  linarith

end Theorem5AndB4

end Papers.arxiv_2511_02053
