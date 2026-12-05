module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01766.PrivacyCovBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Multivariate Covariance-Shift Privacy Analysis (Section 4.3.2)

This module formalizes the multivariate covariance-perturbation Hockey-Stick divergence bound
from Section 4.3.2 of *Optimal Differentially Private Sampling of Unbounded Gaussians*
(`arXiv:2503.01766v1`) under standard Lean axioms (re-exporting all Section 4.3.1 and Section
4.3.2 density-ratio helpers from `PrivacyCovBase`; see `PrivacyCovAlt` for the alternative
dyadic eigenvalue-bucket proof in Appendix D):

- **Hanson–Wright proof (Section 4.3.2)**: `C₂_multi`, `C₂_multi_def`, `C₂_multi_pos`,
  `one_le_C₂_multi`, and `priv_anal_multi1` (Proposition 4.18).

## Main declarations

- `Papers.arxiv_2503_01766.C₂_multi`, `Papers.arxiv_2503_01766.C₂_multi_def`,
  `Papers.arxiv_2503_01766.C₂_multi_pos`, `Papers.arxiv_2503_01766.one_le_C₂_multi`,
  `Papers.arxiv_2503_01766.traceNorm_covSqrt_inv_conj_sub_one_eq`,
  `Papers.arxiv_2503_01766.exists_clamped_ge_one`,
  `Papers.arxiv_2503_01766.priv_anal_multi1`.

## Source correspondence

- `sampling_algo.tex`: Proposition 4.18.

## Formalization Notes

- `priv_anal_multi1` uses the repaired Frobenius-norm bound from `LinearAlgebra.matrix_bounds` and
  `LinearAlgebra.matrix_bounds_supp`.
-/

public section
noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set Metric TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_01766

/-! ### 1. Section 4.3.2 (Part 2): Proposition 4.18 via Hanson–Wright -/

section MultivariateCovPrivacy

/-- Explicit absolute sample-complexity constant $C_{2,\mathrm{multi}} = 350000 e^4$ for
Proposition 4.18 (`priv_anal_multi1`). -/
def C₂_multi : ℝ := 350000 * Real.exp 4

/-- Unfolding identity for `C₂_multi`. -/
theorem C₂_multi_def : C₂_multi = 350000 * Real.exp 4 := by unfold C₂_multi; rfl

/-- Strict positivity of `C₂_multi`. -/
theorem C₂_multi_pos : 0 < C₂_multi := by rw [C₂_multi_def]; positivity

/-- `1 ≤ C₂_multi`. -/
theorem one_le_C₂_multi : 1 ≤ C₂_multi := by
  rw [C₂_multi_def]
  have h : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  linarith

/-- Trace norm of $S^{1/2} S'^{-1} S^{1/2} - I_d$ equals that of $S'^{-1/2} S S'^{-1/2} - I_d$
via SVD of $R = S^{1/2} S'^{-1/2}$. -/
theorem traceNorm_covSqrt_inv_conj_sub_one_eq {d : ℕ}
    {S S' : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hS' : S'.PosDef) :
    (S.covSqrt * S'⁻¹ * S.covSqrt - 1).traceNorm =
      (S'.posDefInvSqrt * S * S'.posDefInvSqrt - 1).traceNorm := by
  let R : Matrix (Fin d) (Fin d) ℝ := S.covSqrt * S'.posDefInvSqrt
  let M : Matrix (Fin d) (Fin d) ℝ := S.covSqrt * S'⁻¹ * S.covSqrt
  let N : Matrix (Fin d) (Fin d) ℝ := S'.posDefInvSqrt * S * S'.posDefInvSqrt
  have hM : M = R * Rᵀ := by
    calc M = S.covSqrt * (S'.posDefInvSqrt * S'.posDefInvSqrt) * S.covSqrt := by
          dsimp [M]; rw [hS'.posDefInvSqrt_mul_self]
      _ = (S.covSqrt * S'.posDefInvSqrt) * (S'.posDefInvSqrtᵀ * S.covSqrtᵀ) := by
          rw [hS'.isSymm_posDefInvSqrt.eq, (isSymm_covSqrt S).eq]; simp only [Matrix.mul_assoc]
      _ = R * Rᵀ := by dsimp [R]; rw [transpose_mul]
  have hN : N = Rᵀ * R := by
    calc N = S'.posDefInvSqrt * (S.covSqrt * S.covSqrt) * S'.posDefInvSqrt := by
          dsimp [N]; rw [hS.posSemidef.covSqrt_mul_self]
      _ = (S'.posDefInvSqrtᵀ * S.covSqrtᵀ) * (S.covSqrt * S'.posDefInvSqrt) := by
          rw [hS'.isSymm_posDefInvSqrt.eq, (isSymm_covSqrt S).eq]; simp only [Matrix.mul_assoc]
      _ = Rᵀ * R := by dsimp [R]; rw [transpose_mul]
  obtain ⟨UR, VR, hR⟩ := exists_svd_rect R
  let σ := R.toEuclideanLin.singularValues
  let D : Matrix (Fin d) (Fin d) ℝ := diagonal fun i : Fin d ↦ σ i
  have hrect : rectDiag d d σ = D := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D]
    · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      simp [D, hij, hne]
  have hVRt : VR.1ᵀ * VR.1 = 1 := Unitary.star_mul_self_of_mem VR.2
  have hURt : UR.1ᵀ * UR.1 = 1 := Unitary.star_mul_self_of_mem UR.2
  have hR_eq : R = UR.1 * D * VR.1ᵀ := by rw [← hrect]; exact hR
  let Q : Matrix.orthogonalGroup (Fin d) ℝ := UR * star VR
  have hQ : Q.1 = UR.1 * VR.1ᵀ := rfl
  have hQt : Q.1ᵀ = VR.1 * UR.1ᵀ := by simp [hQ, transpose_mul]
  have hM_conj : M = Q.1 * N * Q.1ᵀ := by
    have hDt : Dᵀ = D := diagonal_transpose _
    have hM' : M = UR.1 * (D * D) * UR.1ᵀ := by
      calc M = (UR.1 * D * VR.1ᵀ) * (UR.1 * D * VR.1ᵀ)ᵀ := by rw [hM, hR_eq]
        _ = UR.1 * D * (VR.1ᵀ * VR.1) * D * UR.1ᵀ := by
            rw [transpose_mul, transpose_mul, transpose_transpose, hDt]
            simp only [Matrix.mul_assoc]
        _ = UR.1 * (D * D) * UR.1ᵀ := by rw [hVRt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hN' : N = VR.1 * (D * D) * VR.1ᵀ := by
      calc N = (UR.1 * D * VR.1ᵀ)ᵀ * (UR.1 * D * VR.1ᵀ) := by rw [hN, hR_eq]
        _ = VR.1 * D * (UR.1ᵀ * UR.1) * D * VR.1ᵀ := by
            rw [transpose_mul, transpose_mul, transpose_transpose, hDt]
            simp only [Matrix.mul_assoc]
        _ = VR.1 * (D * D) * VR.1ᵀ := by rw [hURt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    calc M = UR.1 * (D * D) * UR.1ᵀ := hM'
      _ = UR.1 * ((VR.1ᵀ * VR.1) * (D * D) * (VR.1ᵀ * VR.1)) * UR.1ᵀ := by
        rw [hVRt, Matrix.one_mul, Matrix.mul_one]
      _ = (UR.1 * VR.1ᵀ) * (VR.1 * (D * D) * VR.1ᵀ) * (VR.1 * UR.1ᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = Q.1 * N * Q.1ᵀ := by rw [← hN', ← hQ, ← hQt]
  have hQ_star : Q.1ᵀ = (star Q : Matrix.orthogonalGroup (Fin d) ℝ).1 := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hsub : M - 1 = Q.1 * (N - 1) * (star Q : Matrix.orthogonalGroup (Fin d) ℝ).1 := by
    have hQQ : Q.1 * (star Q : Matrix.orthogonalGroup (Fin d) ℝ).1 = 1 :=
      Unitary.mul_star_self_of_mem Q.2
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQ, ← hQ_star, ← hM_conj]
  rw [show S.covSqrt * S'⁻¹ * S.covSqrt = M from rfl,
    show S'.posDefInvSqrt * S * S'.posDefInvSqrt = N from rfl, hsub,
    traceNorm_mul_unitary, traceNorm_unitary_mul]

/-- Clamping eigenvalues of $M \succ 0$ from below at $1$ via
$M_+ = U_M \mathrm{diag}(\max(1, \lambda_i)) U_M^\top$ gives $I_d \preceq M_+$, $M \preceq M_+$,
and $\|M_+ - I_d\|_{\mathrm{tr}} \le \|M - I_d\|_{\mathrm{tr}} \le (1 + 2\gamma)\gamma
\le \frac{3}{2}\gamma$. -/
theorem exists_clamped_ge_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_quarter : γ ≤ 1 / 4) (htr_M : (M - 1).traceNorm ≤ (1 + 2 * γ) * γ) :
    ∃ Mpos : Matrix (Fin d) (Fin d) ℝ,
      Mpos.PosDef ∧ Mpos.IsSymm ∧ loewnerLE 1 Mpos ∧ loewnerLE M Mpos ∧
      (Mpos - 1).traceNorm ≤ (1 + 2 * γ) * γ ∧ (Mpos - 1).traceNorm ≤ (3 / 2) * γ := by
  have hSymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.1
  set hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  obtain ⟨Um, _, _, hspec⟩ := exists_orthogonal_conj_diagonal_of_isSymm hSymm
  let lam : Fin d → ℝ := hH.eigenvalues
  let eigPos : Fin d → ℝ := fun i ↦ max 1 (lam i)
  let Mpos : Matrix (Fin d) (Fin d) ℝ := Um.1 * diagonal eigPos * Um.1ᵀ
  have heig_ge1 : ∀ i, 1 ≤ eigPos i := fun i ↦ le_max_left _ _
  have hMpos_pd : Mpos.PosDef :=
    posDef_orthogonal_conj Um (PosDef.diagonal fun i ↦ lt_of_lt_of_le zero_lt_one (heig_ge1 i))
  have hMpos_symm : Mpos.IsSymm := isHermitian_iff_isSymm.mp hMpos_pd.1
  have hUm_mul : Um.1 * Um.1ᵀ = 1 := Unitary.mul_star_self_of_mem Um.2
  have hdiff_sub1 : ∀ (a : Fin d → ℝ),
      Um.1 * diagonal a * Um.1ᵀ - 1 = Um.1 * diagonal (fun i ↦ a i - 1) * Um.1ᵀ := fun a ↦ by
    calc Um.1 * diagonal a * Um.1ᵀ - 1
      _ = Um.1 * diagonal a * Um.1ᵀ - Um.1 * 1 * Um.1ᵀ := by rw [Matrix.mul_one, hUm_mul]
      _ = Um.1 * (diagonal a - 1) * Um.1ᵀ := by simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have h1_le_Mpos : loewnerLE 1 Mpos := by
    rw [loewnerLE_def, hdiff_sub1 eigPos]
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (heig_ge1 i)).mul_mul_conjTranspose_same Um.1
  have hM_le_Mpos : loewnerLE M Mpos := by
    rw [loewnerLE_def]
    have hdiff : Mpos - M = Um.1 * diagonal (fun i ↦ eigPos i - lam i) * Um.1ᵀ := by
      calc Mpos - M
        _ = Um.1 * diagonal eigPos * Um.1ᵀ - Um.1 * diagonal lam * Um.1ᵀ := by
          dsimp [Mpos]; conv_lhs => rw [hspec]
        _ = (Um.1 * diagonal eigPos - Um.1 * diagonal lam) * Um.1ᵀ := by rw [Matrix.sub_mul]
        _ = Um.1 * (diagonal eigPos - diagonal lam) * Um.1ᵀ := by rw [Matrix.mul_sub]
        _ = _ := by congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiff]
    have hpsd : (diagonal (fun i ↦ eigPos i - lam i)).PosSemidef :=
      PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (le_max_right 1 (lam i))
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hpsd.mul_mul_conjTranspose_same Um.1
  have hUm_star :
      (Um.1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = (star Um : Matrix.orthogonalGroup (Fin d) ℝ).1 := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have htn1 : (Mpos - 1).traceNorm = ∑ i : Fin d, (eigPos i - 1) := by
    rw [show Mpos - 1 = Um.1 * diagonal (fun i ↦ eigPos i - 1) * Um.1ᵀ from hdiff_sub1 eigPos,
      hUm_star, traceNorm_mul_unitary, traceNorm_unitary_mul, traceNorm_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (heig_ge1 i))]
  have htn2 : (M - 1).traceNorm = ∑ i : Fin d, |lam i - 1| := by
    rw [show M - 1 = Um.1 * diagonal (fun i ↦ lam i - 1) * Um.1ᵀ by
        rw [← hdiff_sub1 lam]; conv_lhs => rw [hspec],
      hUm_star, traceNorm_mul_unitary, traceNorm_unitary_mul, traceNorm_diagonal]
    rfl
  have hterm : ∀ i : Fin d, eigPos i - 1 ≤ |lam i - 1| := fun i ↦ by
    by_cases hi : 1 ≤ lam i
    · dsimp [eigPos]; rw [max_eq_right hi, abs_of_nonneg (sub_nonneg.mpr hi)]
    · dsimp [eigPos]; rw [max_eq_left (le_of_not_ge hi), sub_self]; exact abs_nonneg _
  have htr_le_M : (Mpos - 1).traceNorm ≤ (1 + 2 * γ) * γ := calc
    (Mpos - 1).traceNorm = ∑ i : Fin d, (eigPos i - 1) := htn1
    _ ≤ ∑ i : Fin d, |lam i - 1| := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (M - 1).traceNorm := htn2.symm
    _ ≤ (1 + 2 * γ) * γ := htr_M
  exact ⟨Mpos, hMpos_pd, hMpos_symm, h1_le_Mpos, hM_le_Mpos, htr_le_M,
    htr_le_M.trans (by nlinarith)⟩

/-- Shared tail bound on `(firstCoordsLaw n₂ d).real {s | 1 / 2 < sᵀ M s}` via
`betaMeasure_gt_le_of_mul_ge`, used in `priv_anal_multi1`. -/
private lemma firstCoordsLaw_quadForm_gt_half_le {n₂ d : ℕ} (hd0 : 0 < d) (hd2 : d + 2 ≤ n₂)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM_symm : M.IsSymm) {γ δ : ℝ} (hγ : γ ≤ 1 / 4)
    (hM_ub : loewnerLE M ((1 - γ)⁻¹ • 1)) (hδ0 : 0 < δ)
    (hn₂_lb : 32 * (d : ℝ) ≤ (n₂ : ℝ)) (hlog_lb : 96 * Real.log (4 / δ) ≤ (n₂ : ℝ)) :
    (firstCoordsLaw n₂ d).real
        {s : EuclideanSpace ℝ (Fin d) | 1 / 2 < s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)} ≤ δ / 2 := by
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hM_43 : loewnerLE M ((4 / 3 : ℝ) • 1) := by
    refine loewnerLE_trans hM_ub ?_
    rw [loewnerLE_def, ← sub_smul]
    exact PosSemidef.one.smul (by rw [sub_nonneg, inv_le_comm₀ h1γ_pos (by positivity)]; linarith)
  have hsub : {s : EuclideanSpace ℝ (Fin d) | 1 / 2 < s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)} ⊆
      (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖s‖ ^ 2) ⁻¹' Ioi (3 / 8 : ℝ) := by
    intro s hs; simp only [mem_ofPred_eq, mem_preimage, mem_Ioi] at hs ⊢
    rw [loewnerLE_iff_dotProduct_mulVec_nonneg hM_symm (isSymm_one.smul (4 / 3 : ℝ))] at hM_43
    have h43 := hM_43 s.ofLp
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h43
    have hnorm : s.ofLp ⬝ᵥ s.ofLp = ‖s‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hnorm] at h43; linarith
  have _ : IsProbabilityMeasure (firstCoordsLaw n₂ d) :=
    isProbabilityMeasure_firstCoordsLaw (by omega) (by omega)
  have hbeta : (firstCoordsLaw n₂ d).map (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖s‖ ^ 2) =
      betaMeasure ((d : ℝ) / 2) (((n₂ : ℝ) - (d : ℝ)) / 2) := by
    rw [firstCoordsLaw_of_le (by omega : d ≤ n₂), Measure.map_map (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using
      map_norm_sq_firstCoords_uniformSphereMeasure hd0 (by omega : d < n₂)
  have hmeas_eq : (firstCoordsLaw n₂ d).real
      ((fun s : EuclideanSpace ℝ (Fin d) ↦ ‖s‖ ^ 2) ⁻¹' Ioi (3 / 8 : ℝ)) =
      (betaMeasure ((d : ℝ) / 2) (((n₂ : ℝ) - (d : ℝ)) / 2)).real {x : ℝ | (3 / 8 : ℝ) < x} := by
    rw [← hbeta, Measure.real_def, Measure.real_def,
      show ({x : ℝ | (3 / 8 : ℝ) < x} : Set ℝ) = Ioi (3 / 8 : ℝ) from rfl,
      Measure.map_apply (by fun_prop : Measurable fun s : EuclideanSpace ℝ (Fin d) ↦ ‖s‖ ^ 2)
        measurableSet_Ioi]
  refine (measureReal_mono hsub).trans (hmeas_eq ▸ ?_)
  have hn₂_pos : 0 < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2d : 2 * d ≤ n₂ := by exact_mod_cast (by linarith : (2 : ℝ) * (d : ℝ) ≤ (n₂ : ℝ))
  refine betaMeasure_gt_le_of_mul_ge hd0 h2d (half_pos hδ0) ?_ (by linarith) ?_
  · rw [div_le_iff₀ hn₂_pos]; linarith
  · rw [show (2 : ℝ) / (δ / 2) = 4 / δ by ring]; linarith

/-- Shared `∀ᵐ` unit-ball support for `firstCoordsLaw n₂ d`. -/
private lemma firstCoordsLaw_ae_norm_sq_lt_one {n₂ d : ℕ} (hdn : d < n₂) :
    ∀ᵐ t ∂(firstCoordsLaw n₂ d), ‖t‖ ^ 2 < 1 := by
  have hmeas1 : MeasurableSet {t : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖t‖ ^ 2} :=
    measurableSet_le measurable_const (continuous_norm.pow 2).measurable
  have hzero : (firstCoordsLaw n₂ d) {t : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖t‖ ^ 2} = 0 := by
    rw [firstCoordsLaw_eq_withDensity hdn, withDensity_apply _ hmeas1]
    have heq : (∫⁻ t in {t : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖t‖ ^ 2},
        ENNReal.ofReal (unitSphereProjPDFReal n₂ d t)) =
        ∫⁻ _ in {t : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖t‖ ^ 2}, (0 : ℝ≥0∞) := by
      refine setLIntegral_congr_fun hmeas1 (fun t ht ↦ ?_)
      rw [unitSphereProjPDFReal_of_le n₂ d ht, ENNReal.ofReal_zero]
    rw [heq]; simp
  simpa [ae_iff, not_lt] using hzero

private lemma firstCoordsLaw_map_ortho_quad_real {n₂ d : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    (firstCoordsLaw n₂ d).real
        {t | c < (U.1.toEuclideanLin t).ofLp ⬝ᵥ (M *ᵥ (U.1.toEuclideanLin t).ofLp)} =
      (firstCoordsLaw n₂ d).real {s | c < s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)} := by
  have hU_m : Measurable (U.1.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap U.1.toEuclideanLin).continuous.measurable
  have hm : MeasurableSet {s : EuclideanSpace ℝ (Fin d) | c < s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)} :=
    measurableSet_lt measurable_const (measurable_quadForm M)
  have hpre : {t : EuclideanSpace ℝ (Fin d) |
      c < (U.1.toEuclideanLin t).ofLp ⬝ᵥ (M *ᵥ (U.1.toEuclideanLin t).ofLp)} =
      U.1.toEuclideanLin ⁻¹' {s | c < s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)} := rfl
  rw [hpre, Measure.real_def, Measure.real_def, ← Measure.map_apply hU_m hm,
    map_orthogonal_firstCoordsLaw n₂ d U]

/-- Second-term tail bound on `(firstCoordsLaw n₂ d).real {s | ε / (4 n₂) < sᵀ (Mpos - 1) s}`
via Gaussian generation and `hanson_wright_gaussian_gt`. -/
private lemma firstCoordsLaw_quadForm_gt_eps_le {n₂ d : ℕ} (hd : d ≤ n₂) (hn₂_pos : 0 < n₂)
    {Mpos : Matrix (Fin d) (Fin d) ℝ} (h1_le_Mpos : loewnerLE 1 Mpos)
    {ε δ lam0 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hlam1 : 1 ≤ lam0)
    (hlog_4δ : Real.log (4 / δ) ≤ 2 * Real.log (1 / δ)) (hlog2 : 2 ≤ Real.log (1 / δ))
    (hn₂_mul : C₂_multi * (lam0 * Real.log (1 / δ)) ≤ (n₂ : ℝ) * ε)
    (hn₂_priv : C₂_multi * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ))
    (htr_Mpos : (Mpos - 1).traceNorm ≤ (3 / 2) * (8 * Real.exp 2 * lam0 / (n₂ : ℝ))) :
    (firstCoordsLaw n₂ d).real
        {s : EuclideanSpace ℝ (Fin d) | ε / (4 * (n₂ : ℝ)) < s.ofLp ⬝ᵥ ((Mpos - 1) *ᵥ s.ofLp)} ≤
      δ / 2 := by
  have hn₂_cov_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂_pos
  have hexp2_sq : Real.exp 2 ^ 2 = Real.exp 4 := by rw [sq, ← Real.exp_add]; norm_num
  let P : Measure (Fin n₂ → ℝ) := Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 1
  let G : Fin n₂ → (Fin n₂ → ℝ) → ℝ := fun i ω ↦ ω i
  have hG_law : ∀ i, HasLaw (G i) (gaussianReal 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hG_indep : iIndepFun G P :=
    iIndepFun_pi (μ := fun _ : Fin n₂ ↦ gaussianReal 0 1) (X := fun _ ω ↦ ω)
      fun _ ↦ aemeasurable_id
  have _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂_pos⟩⟩
  have hdir_law : HasLaw (fun ω : Fin n₂ → ℝ ↦
      firstCoords hd (‖WithLp.toLp 2 ω‖⁻¹ • WithLp.toLp 2 ω)) (firstCoordsLaw n₂ d) P := by
    have h0 := iIndepFun.hasLaw_norm_inv_smul_uniformSphereMeasure hG_indep hG_law
    have hmap : ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n₂))).map Subtype.val).map
        (firstCoords hd) = firstCoordsLaw n₂ d := by
      rw [Measure.map_map (by fun_prop) measurable_subtype_coe, firstCoordsLaw_of_le hd]; rfl
    exact (HasLaw.mk (by fun_prop) hmap).fun_comp h0
  let A := privPerturbMatrix Mpos n₂ ε
  have hmeas_Mpos : MeasurableSet
      {s : EuclideanSpace ℝ (Fin d) | ε / (4 * (n₂ : ℝ)) < s.ofLp ⬝ᵥ ((Mpos - 1) *ᵥ s.ofLp)} :=
    measurableSet_lt measurable_const (measurable_quadForm (Mpos - 1))
  have hP_eq : (firstCoordsLaw n₂ d).real
      {s | ε / (4 * (n₂ : ℝ)) < s.ofLp ⬝ᵥ ((Mpos - 1) *ᵥ s.ofLp)} =
      P.real {ω | ε / (4 * (n₂ : ℝ)) <
        (firstCoords hd (‖WithLp.toLp 2 ω‖⁻¹ • WithLp.toLp 2 ω)).ofLp ⬝ᵥ
          ((Mpos - 1) *ᵥ (firstCoords hd (‖WithLp.toLp 2 ω‖⁻¹ • WithLp.toLp 2 ω)).ofLp)} := by
    rw [← hdir_law.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hdir_law.aemeasurable hmeas_Mpos]; rfl
  have hsub_A : {ω : Fin n₂ → ℝ | ε / (4 * (n₂ : ℝ)) <
      (firstCoords hd (‖WithLp.toLp 2 ω‖⁻¹ • WithLp.toLp 2 ω)).ofLp ⬝ᵥ
        ((Mpos - 1) *ᵥ (firstCoords hd (‖WithLp.toLp 2 ω‖⁻¹ • WithLp.toLp 2 ω)).ofLp)} ⊆
      {ω | -A.trace < |quadForm A G ω - A.trace|} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
    have hnorm_ne : ‖WithLp.toLp 2 ω‖ ≠ 0 := fun h0 ↦ by
      have hfc : firstCoords hd (‖WithLp.toLp 2 ω‖⁻¹ • WithLp.toLp 2 ω) = 0 := by
        ext i; simp [firstCoords_apply, h0]
      rw [hfc] at hω; simp only [WithLp.ofLp_zero, mulVec_zero, dotProduct_zero] at hω
      have : 0 < ε / (4 * (n₂ : ℝ)) := by positivity
      linarith
    have hnorm_pos := norm_pos_iff.mpr (norm_ne_zero_iff.mp hnorm_ne)
    have hnorm_sq : ‖WithLp.toLp 2 ω‖ ^ 2 = (WithLp.toLp 2 ω).ofLp ⬝ᵥ (WithLp.toLp 2 ω).ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hfc_eq : (firstCoords hd (‖WithLp.toLp 2 ω‖⁻¹ • WithLp.toLp 2 ω)).ofLp =
        ‖WithLp.toLp 2 ω‖⁻¹ • (projMatrix d n₂ *ᵥ ω) := by
      ext i; simp [firstCoords_apply, projMatrix_mulVec_apply hd]
    have hquad_ω : (firstCoords hd (‖WithLp.toLp 2 ω‖⁻¹ • WithLp.toLp 2 ω)).ofLp ⬝ᵥ
        ((Mpos - 1) *ᵥ (firstCoords hd (‖WithLp.toLp 2 ω‖⁻¹ • WithLp.toLp 2 ω)).ofLp) =
        (ω ⬝ᵥ (((projMatrix d n₂)ᵀ * (Mpos - 1) * projMatrix d n₂) *ᵥ ω)) /
          ‖WithLp.toLp 2 ω‖ ^ 2 := by
      rw [hfc_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hdot : (projMatrix d n₂ *ᵥ ω) ⬝ᵥ ((Mpos - 1) *ᵥ (projMatrix d n₂ *ᵥ ω)) =
          ω ⬝ᵥ (((projMatrix d n₂)ᵀ * (Mpos - 1) * projMatrix d n₂) *ᵥ ω) := by
        calc (projMatrix d n₂ *ᵥ ω) ⬝ᵥ ((Mpos - 1) *ᵥ (projMatrix d n₂ *ᵥ ω))
          _ = ((Mpos - 1) *ᵥ (projMatrix d n₂ *ᵥ ω)) ⬝ᵥ (projMatrix d n₂ *ᵥ ω) :=
            dotProduct_comm _ _
          _ = ((((Mpos - 1) *ᵥ (projMatrix d n₂ *ᵥ ω)) ᵥ* (projMatrix d n₂))) ⬝ᵥ ω :=
            dotProduct_mulVec _ _ _
          _ = ((projMatrix d n₂)ᵀ *ᵥ ((Mpos - 1) *ᵥ (projMatrix d n₂ *ᵥ ω))) ⬝ᵥ ω := by
            congr 1; exact (mulVec_transpose _ _).symm
          _ = ω ⬝ᵥ ((projMatrix d n₂)ᵀ *ᵥ ((Mpos - 1) *ᵥ (projMatrix d n₂ *ᵥ ω))) :=
            dotProduct_comm _ _
          _ = ω ⬝ᵥ (((projMatrix d n₂)ᵀ * (Mpos - 1) * projMatrix d n₂) *ᵥ ω) := by
            rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      rw [hdot, ← mul_assoc]; field_simp [hnorm_ne]
    rw [hquad_ω, lt_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hω
    have hquadA : quadForm A G ω =
        ω ⬝ᵥ (((projMatrix d n₂)ᵀ * (Mpos - 1) * projMatrix d n₂) *ᵥ ω) -
          (ε / (4 * (n₂ : ℝ))) * ‖WithLp.toLp 2 ω‖ ^ 2 := by
      have hsum_ω : quadForm A G ω = ω ⬝ᵥ (A *ᵥ ω) := by
        rw [quadForm_def, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [G]; ring
      rw [hsum_ω]; dsimp [A]; rw [privPerturbMatrix_def, sub_mulVec, dotProduct_sub,
        smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← hnorm_sq]
    have hA_pos : 0 < quadForm A G ω := by linarith
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have htr_A_neg : A.trace < 0 := by
    have hlam0_nn : 0 ≤ lam0 := by linarith
    have hε_lam24 : ε ≤ 24 * Real.exp 2 * lam0 := by
      have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.exp 2 * lam0 := one_le_mul_of_one_le_of_one_le h1 hlam1
      linarith
    have h1 := (matrix_bounds hd hn₂_pos h1_le_Mpos hε0 hlam0_nn hε_lam24 htr_Mpos).1
    have h2 : (3 / 2 : ℝ) * (8 * Real.exp 2 * lam0 / (n₂ : ℝ)) ≤ ε / 8 := by
      rw [C₂_multi_def] at hn₂_mul
      rw [show (3 / 2 : ℝ) * (8 * Real.exp 2 * lam0 / (n₂ : ℝ)) =
        (12 * Real.exp 2 * lam0) / (n₂ : ℝ) by ring, div_le_iff₀ hn₂_cov_pos]
      have hle_exp : 12 * Real.exp 2 ≤ 12 * Real.exp 4 := by
        rw [← hexp2_sq]
        have h12_nn : (0 : ℝ) ≤ 12 * Real.exp 2 := by positivity
        have hexp2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        calc 12 * Real.exp 2 = (12 * Real.exp 2) * 1 := (mul_one _).symm
          _ ≤ (12 * Real.exp 2) * Real.exp 2 := mul_le_mul_of_nonneg_left hexp2_ge1 h12_nn
          _ = 12 * Real.exp 2 ^ 2 := by ring
      have hle_lam : lam0 ≤ lam0 * Real.log (1 / δ) :=
        le_mul_of_one_le_right hlam0_nn (by linarith)
      have h12 : 12 * Real.exp 2 * lam0 ≤ 12 * Real.exp 4 * (lam0 * Real.log (1 / δ)) :=
        mul_le_mul hle_exp hle_lam hlam0_nn (by positivity)
      have h35 : 12 * Real.exp 4 * (lam0 * Real.log (1 / δ)) ≤
          350000 * Real.exp 4 * (lam0 * Real.log (1 / δ)) := by
        have hexp4_pos : 0 ≤ Real.exp 4 * (lam0 * Real.log (1 / δ)) := by positivity
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 350000)
          hexp4_pos
      linarith
    linarith
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, trace_zero] at htr_A_neg; exact lt_irrefl 0 htr_A_neg
  have hhw := hanson_wright_gaussian_gt hA_ne hG_indep hG_law (by linarith : 0 ≤ -A.trace)
  have hC2_ge : 2304 * Real.exp 4 ≤ C₂_multi := by
    rw [C₂_multi_def]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos 4).le
  have hpriv' : C₂_multi * (lam0 * Real.log (1 / δ)) / ε ≤ (n₂ : ℝ) := by
    simpa only [mul_div_assoc] using hn₂_priv
  have hsupp := matrix_bounds_supp hd hn₂_pos h1_le_Mpos hε0 hε1 hlam1 (by linarith)
    hC2_ge hpriv' htr_Mpos
  have hrate : Real.log (4 / δ) ≤ c_hw *
      min ((-A.trace) ^ 2 / frobNormSq A) (-A.trace / opNorm A) := by
    have hC_lb : Real.log (4 / δ) ≤
        c_hw * ((3 * C₂_multi / (256 * Real.exp 4)) * Real.log (1 / δ)) := by
      have hrew : c_hw * ((3 * C₂_multi / (256 * Real.exp 4)) * Real.log (1 / δ)) =
          (525000 / 262144 : ℝ) * Real.log (1 / δ) := by
        rw [c_hw_def, C₂_multi_def]
        have hexp4_ne : Real.exp 4 ≠ 0 := (Real.exp_pos 4).ne'
        field_simp [hexp4_ne]; ring
      have h2le : 2 * Real.log (1 / δ) ≤ (525000 / 262144 : ℝ) * Real.log (1 / δ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
      rw [hrew]; exact hlog_4δ.trans h2le
    have hmin_eq : min ((-A.trace) ^ 2 / frobNormSq A) (-A.trace / opNorm A) =
        min (-A.trace / opNorm A) (A.trace ^ 2 / frobNormSq A) := by
      rw [min_comm, neg_sq]
    have hsupp' : (3 * C₂_multi / (256 * Real.exp 4)) * Real.log (1 / δ) ≤
        min (-A.trace / opNorm A) (A.trace ^ 2 / frobNormSq A) := by
      have hexp24 : 256 * Real.exp 2 ≤ 256 * Real.exp 4 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)
      have hdiv : 3 * C₂_multi / (256 * Real.exp 4) ≤ 3 * C₂_multi / (256 * Real.exp 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) C₂_multi_pos.le) (by positivity) hexp24
      exact (mul_le_mul_of_nonneg_right hdiv (by linarith)).trans hsupp
    rw [hmin_eq]
    exact hC_lb.trans (mul_le_mul_of_nonneg_left hsupp' c_hw_pos.le)
  rw [hP_eq]; refine (measureReal_mono hsub_A).trans (hhw.trans ?_)
  have hop_eq : ‖A‖ = opNorm A := by rw [opNorm_def, Matrix.l2_opNorm_def]; rfl
  have hfrob_eq : ∑ i : Fin n₂, ∑ j : Fin n₂, A i j ^ 2 = frobNormSq A :=
    (frobNormSq_eq_sum_sq A).symm
  rw [hop_eq, hfrob_eq]
  calc 2 * Real.exp (-c_hw * min ((-A.trace) ^ 2 / frobNormSq A) (-A.trace / opNorm A))
    _ ≤ 2 * Real.exp (-Real.log (4 / δ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
    _ = δ / 2 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ0.ne']; norm_num

/-- **Proposition 4.18**: multivariate covariance-perturbation
Hockey-Stick divergence bound $D_{e^{\varepsilon/2}}(\widehat{\mu}' + \sqrt{(1 - 1/n_1) n_2}\, W z
\,\Vert\, \widehat{\mu}' + \sqrt{(1 - 1/n_1) n_2}\, W' z) \le \delta$ via Gaussian generation
and Hanson–Wright. -/
theorem priv_anal_multi1 {n₁ n₂ d k : ℕ} (hn₁ : 2 ≤ n₁) (hk : 1 ≤ k)
    {ε δ lam0 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : max 1 (d : ℝ) ≤ lam0) (hn₂_cov : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hn₂_priv : C₂_multi * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ))
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov (covSlice X) lam0 k).2 < k)
    (hscore₁' : (stableCov (covSlice X') lam0 k).2 < k)
    (μ' : EuclideanSpace ℝ (Fin d)) :
    let W := (stableCov (covSlice X) lam0 k).1
    let W' := (stableCov (covSlice X') lam0 k).1
    hockeyStickDiv (Real.exp (ε / 2))
      (sphericalReleaseMeasure n₁ n₂ d μ' W)
      (sphericalReleaseMeasure n₁ n₂ d μ' W') ≤ δ := by
  intro W W'
  have hlam1 : 1 ≤ lam0 := (le_max_left 1 (d : ℝ)).trans hlam0
  have hd_lam : (d : ℝ) ≤ lam0 := (le_max_right 1 (d : ℝ)).trans hlam0
  have hn₂_cov_pos : (0 : ℝ) < (n₂ : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have : 0 < 16 * Real.exp 2 * lam0 * (k : ℝ) := by positivity
    linarith
  have hn₂_nat_pos : 0 < n₂ := by exact_mod_cast hn₂_cov_pos
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · have _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂_nat_pos⟩⟩
    have _ : IsProbabilityMeasure (sphericalReleaseMeasure n₁ n₂ 0 μ' W') := by
      rw [sphericalReleaseMeasure_def]; infer_instance
    rw [Subsingleton.elim W W', hockeyStickDiv_self_of_ge_one (Real.one_le_exp (by positivity))]
    exact hδ0.le
  obtain ⟨hlog2, -, hlog_4δ⟩ := log_one_div_bounds_of_le_tenth hδ0 (by linarith)
  have hexp4_ge1 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hexp2_sq : Real.exp 2 ^ 2 = Real.exp 4 := by rw [sq, ← Real.exp_add]; norm_num
  have hexp2_ge3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hn₂_mul : C₂_multi * (lam0 * Real.log (1 / δ)) ≤ (n₂ : ℝ) * ε :=
    (div_le_iff₀ hε0).mp (by simpa only [mul_div_assoc] using hn₂_priv)
  have hn₂_ge_C2 : C₂_multi * (lam0 * Real.log (1 / δ)) ≤ (n₂ : ℝ) :=
    hn₂_mul.trans (by nlinarith [mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg n₂)])
  have hlam_log_ge2 : 2 ≤ lam0 * Real.log (1 / δ) := by nlinarith
  have hd2 : d + 2 < n₂ := by
    have h1 : (d : ℝ) + 3 ≤ C₂_multi * (lam0 * Real.log (1 / δ)) := by
      rw [C₂_multi_def]; nlinarith
    exact_mod_cast (by linarith : (d : ℝ) + 2 < (n₂ : ℝ))
  have hdn : d ≤ n₂ := by omega
  set γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂ : ℝ)
  have hγ0 : 0 ≤ γ := by dsimp [γ]; positivity
  have hγε : γ ≤ ε / 4 := by
    rw [C₂_multi_def] at hn₂_mul; dsimp [γ]; rw [div_le_iff₀ hn₂_cov_pos]
    have hlam_le : lam0 ≤ lam0 * Real.log (1 / δ) := by nlinarith
    have h8 : 8 * Real.exp 2 ≤ 350000 * Real.exp 4 := by rw [← hexp2_sq]; nlinarith
    have h8l : 8 * Real.exp 2 * lam0 ≤ 350000 * Real.exp 4 * (lam0 * Real.log (1 / δ)) :=
      mul_le_mul h8 hlam_le (by positivity) (by positivity)
    have h4 : 32 * Real.exp 2 * lam0 ≤ 4 * (350000 * Real.exp 4 * (lam0 * Real.log (1 / δ))) := by
      linarith
    nlinarith
  have hγ_quarter : γ ≤ 1 / 4 := by linarith
  obtain ⟨U, U', Λ, Λ', hΛ_pd, hΛ'_pd, _, _, hS_eq, hS'_eq, hdpi⟩ :=
    priv_anal_multi1_dpi hn₁ hk hlam1 hn₂_cov hdn hAdj hscore₁ hscore₁' ε μ'
  rw [hdpi]
  set S_hat := U.1 * Λ * U.1ᵀ; set S_hat' := U'.1 * Λ' * U'.1ᵀ
  set T_mat := Λ.posDefInvSqrt * U.1ᵀ * U'.1 * Λ'.covSqrt
  set M := S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt
  obtain ⟨-, -, hloew1, hloew2, htr1, htr2⟩ :=
    stable_cov hk hlam1 hn₂_cov (adjacentDatasets_covSlice (by omega : 0 < 2 * n₂) hAdj)
      hscore₁ hscore₁'
  rw [hS_eq, hS'_eq] at hloew1 hloew2 htr1 htr2
  have hS_pd : S_hat.PosDef := (covSqrt_and_inv_of_conj U hΛ_pd).1
  have hS'_pd : S_hat'.PosDef := (covSqrt_and_inv_of_conj U' hΛ'_pd).1
  have hM_pd : M.PosDef :=
    posDef_conj_of_posDef hS'_pd.inv (isSymm_covSqrt S_hat) hS_pd.covSqrt_mul_posDefInvSqrt
  have hM_symm : M.IsSymm := isHermitian_iff_isSymm.mp hM_pd.1
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hM_ub : loewnerLE M ((1 - γ)⁻¹ • 1) :=
    ((loewnerLE_sandwich_iff_covSqrt_inv_conj hS_pd hS'_pd h1γ_pos h1γ_pos).mp ⟨hloew1, hloew2⟩).2
  have htr_M : (M - 1).traceNorm ≤ (1 + 2 * γ) * γ := by
    rw [show M - 1 = S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt - 1 from rfl,
      traceNorm_covSqrt_inv_conj_sub_one_eq hS_pd hS'_pd]
    exact htr2
  let G_good : Set (EuclideanSpace ℝ (Fin d)) :=
    {t | ‖t‖ ^ 2 < 1 ∧
      (U.1.toEuclideanLin t).ofLp ⬝ᵥ (M *ᵥ (U.1.toEuclideanLin t).ofLp) ≤ 1 / 2 ∧
      (U.1.toEuclideanLin t).ofLp ⬝ᵥ ((M - 1) *ᵥ (U.1.toEuclideanLin t).ofLp) ≤
        ε / (4 * (n₂ : ℝ))}
  have hG_meas : MeasurableSet G_good := by
    change MeasurableSet ({t | ‖t‖ ^ 2 < 1} ∩
      ({t | (U.1.toEuclideanLin t).ofLp ⬝ᵥ (M *ᵥ (U.1.toEuclideanLin t).ofLp) ≤ 1 / 2} ∩
       {t | (U.1.toEuclideanLin t).ofLp ⬝ᵥ ((M - 1) *ᵥ (U.1.toEuclideanLin t).ofLp) ≤
          ε / (4 * (n₂ : ℝ))}))
    exact (measurableSet_lt (continuous_norm.pow 2).measurable measurable_const).inter
      ((measurableSet_le (measurable_ortho_quadForm U.1 M) measurable_const).inter
       (measurableSet_le (measurable_ortho_quadForm U.1 (M - 1)) measurable_const))
  have _ : IsProbabilityMeasure (firstCoordsLaw n₂ d) :=
    isProbabilityMeasure_firstCoordsLaw hn₂_nat_pos hdn
  have _ : IsFiniteMeasure ((firstCoordsLaw n₂ d).map T_mat.toEuclideanLin) :=
    Measure.isFiniteMeasure_map _ _
  have hle_Gc : hockeyStickDiv (Real.exp (ε / 2)) (firstCoordsLaw n₂ d)
      ((firstCoordsLaw n₂ d).map T_mat.toEuclideanLin) ≤ (firstCoordsLaw n₂ d).real G_goodᶜ :=
    hockeyStickDiv_le_of_withDensity_ratio (Real.exp_nonneg _)
      (firstCoordsLaw_eq_withDensity (by omega)) (t_density (by omega) hΛ_pd hΛ'_pd)
      hG_meas fun t ht ↦
        (priv_anal_multi1_suff_cond hd2 hΛ_pd hΛ'_pd hγ0 hγε hε1 htr1 ht.2.1 ht.2.2 ht.1).2.2.2
  have hGc_sub : G_goodᶜ ∩ {t | ‖t‖ ^ 2 < 1} ⊆
      {t | 1 / 2 < (U.1.toEuclideanLin t).ofLp ⬝ᵥ (M *ᵥ (U.1.toEuclideanLin t).ofLp)} ∪
      {t | ε / (4 * (n₂ : ℝ)) <
        (U.1.toEuclideanLin t).ofLp ⬝ᵥ ((M - 1) *ᵥ (U.1.toEuclideanLin t).ofLp)} := by
    intro t ⟨htc, ht1⟩; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot; exact htc ⟨ht1, hnot.1, hnot.2⟩
  have hprob_Gc : (firstCoordsLaw n₂ d).real G_goodᶜ ≤
      (firstCoordsLaw n₂ d).real {s | 1 / 2 < s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)} +
      (firstCoordsLaw n₂ d).real {s | ε / (4 * (n₂ : ℝ)) < s.ofLp ⬝ᵥ ((M - 1) *ᵥ s.ofLp)} := by
    have h1 : (firstCoordsLaw n₂ d).real G_goodᶜ =
        (firstCoordsLaw n₂ d).real (G_goodᶜ ∩ {t | ‖t‖ ^ 2 < 1}) := by
      refine (measureReal_congr (ae_eq_set.mpr ⟨?_, ?_⟩)).symm
      · have hemp : (G_goodᶜ ∩ {t | ‖t‖ ^ 2 < 1}) \ G_goodᶜ = ∅ :=
          Set.sdiff_eq_empty.mpr Set.inter_subset_left
        rw [hemp, measure_empty]
      · have hae : ∀ᵐ t ∂(firstCoordsLaw n₂ d), ‖t‖ ^ 2 < 1 :=
          firstCoordsLaw_ae_norm_sq_lt_one (by omega)
        have hsub0 : G_goodᶜ \ (G_goodᶜ ∩ {t | ‖t‖ ^ 2 < 1}) ⊆ {t | ¬ ‖t‖ ^ 2 < 1} := by
          intro t ⟨_, hnot⟩ ht; exact hnot ⟨‹_›, ht⟩
        exact measure_mono_null hsub0 (ae_iff.mp hae)
    rw [h1, ← firstCoordsLaw_map_ortho_quad_real U M (1 / 2),
      ← firstCoordsLaw_map_ortho_quad_real U (M - 1) (ε / (4 * (n₂ : ℝ)))]
    exact (measureReal_mono hGc_sub).trans (measureReal_union_le _ _)
  have hterm1 : (firstCoordsLaw n₂ d).real {s | 1 / 2 < s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)} ≤ δ / 2 := by
    refine firstCoordsLaw_quadForm_gt_half_le hd0 hd2.le hM_symm hγ_quarter hM_ub hδ0 ?_ ?_
    · have h32_le : (32 : ℝ) * (d : ℝ) ≤ 350000 * Real.exp 4 * (lam0 * Real.log (1 / δ)) := by
        have hlam_log : (d : ℝ) ≤ lam0 * Real.log (1 / δ) := calc
          (d : ℝ) ≤ lam0 := hd_lam
          _ ≤ lam0 * Real.log (1 / δ) := le_mul_of_one_le_right (by linarith) (by linarith)
        have hcoeff : (32 : ℝ) ≤ 350000 * Real.exp 4 := by linarith
        exact mul_le_mul hcoeff hlam_log (Nat.cast_nonneg d) (by positivity)
      rw [C₂_multi_def] at hn₂_ge_C2; exact h32_le.trans hn₂_ge_C2
    · have h96_le : 96 * Real.log (4 / δ) ≤ 350000 * Real.exp 4 * (lam0 * Real.log (1 / δ)) := by
        have h1 : Real.log (4 / δ) ≤ lam0 * (2 * Real.log (1 / δ)) :=
          hlog_4δ.trans (le_mul_of_one_le_left (by positivity) hlam1)
        have h2 : 96 * Real.log (4 / δ) ≤ 192 * (lam0 * Real.log (1 / δ)) := by linarith
        have hcoeff : (192 : ℝ) ≤ 350000 * Real.exp 4 := by linarith
        have h3 := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ lam0 * Real.log (1 / δ))
        exact h2.trans h3
      rw [C₂_multi_def] at hn₂_ge_C2; exact h96_le.trans hn₂_ge_C2
  obtain ⟨Mpos, _, hMpos_symm, h1_le_Mpos, hM_le_Mpos, _, htr_Mpos⟩ :=
    exists_clamped_ge_one hM_pd hγ0 hγ_quarter htr_M
  have hMpos_event :
      {s : EuclideanSpace ℝ (Fin d) | ε / (4 * (n₂ : ℝ)) < s.ofLp ⬝ᵥ ((M - 1) *ᵥ s.ofLp)} ⊆
      {s : EuclideanSpace ℝ (Fin d) | ε / (4 * (n₂ : ℝ)) < s.ofLp ⬝ᵥ ((Mpos - 1) *ᵥ s.ofLp)} := by
    intro s hs; simp only [mem_ofPred_eq] at hs ⊢
    rw [loewnerLE_iff_dotProduct_mulVec_nonneg hM_symm hMpos_symm] at hM_le_Mpos
    have hnn := hM_le_Mpos s.ofLp
    rw [sub_mulVec, dotProduct_sub] at hnn; rw [sub_mulVec, dotProduct_sub, one_mulVec] at hs ⊢
    linarith
  have hterm2 := firstCoordsLaw_quadForm_gt_eps_le hdn hn₂_nat_pos h1_le_Mpos hε0 hε1 hδ0 hlam1
    hlog_4δ hlog2 hn₂_mul hn₂_priv htr_Mpos
  have hterm2' := (measureReal_mono hMpos_event).trans hterm2
  exact hle_Gc.trans (hprob_Gc.trans (by linarith))

end MultivariateCovPrivacy

end Papers.arxiv_2503_01766
end
