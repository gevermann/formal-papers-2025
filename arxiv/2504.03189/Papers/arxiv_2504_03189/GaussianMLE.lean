module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohith Reddy Mada, Rajasekhar Anguluri,
   "Structure Learning via ADMM in Networks obeying Conservation Laws", arXiv:2504.03189,
   https://arxiv.org/abs/2504.03189. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2504_03189.UnrestrictedMLE
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Wishart.Agreement

/-!
# Gaussian Conservation Law, Log-Likelihood, Almost-Sure MLE, and Strict Convexity

Probabilistic derivation of the output Gaussian law, the exact Gaussian log-likelihood
(`eq:log-likelihood-L`), the almost-sure positive definiteness of the sample covariance and
global optimality of the unrestricted MLE when $N > p$ (`prop: unrestricted MLE`), and strict
convexity and uniqueness of the $\ell_1$-regularized MLE for general positive semidefinite
sample covariances $S \succeq 0$ (`sec: prelims`, line 441) in Rohith Reddy Mada and Rajasekhar
Anguluri, *Structure Learning via ADMM in Networks obeying Conservation Laws*
(`arXiv:2504.03189`; `main.tex`).

## Main declarations

- `gaussianConservationOutput_hasLaw`: if $x \sim \mathcal{N}(0, \Theta_x^{-1})$ and
  $y = (L^*)^{-1} x$, then $y \sim \mathcal{N}(0, (L^* \Theta_x L^*)^{-1})$
  (`sec: prelims`, line 415).
- `gaussianSample_logLikelihood_eq`: exact identity
  $\sum_{t=1}^N \log p_{\Theta_y^{-1}}(y_t) = -\frac{Np}{2}\log(2\pi) +
  \frac{N}{2}(2\log\det L^* - \mathrm{Tr}(S L^* \Theta_x L^*))$ (`eq:log-likelihood-L`, line 425).
- `ae_sampleCovariance_posDef`: for $N > p$ and i.i.d. observations
  $y_1, \dots, y_N \sim \mathcal{N}(0, \Theta_y^{-1})$, $S \succ 0$ almost surely (`line 464`).
- `ae_unrestrictedMle_optimality`: almost-sure positive definiteness and unique global optimality
  of $\hat{L} = S^{-1/2}(S^{1/2}\Theta_x^{-1}S^{1/2})^{1/2}S^{-1/2}$ when $\lambda = 0$ and $N > p$
  (`prop: unrestricted MLE`, lines 459–465).
- `strictConvexOn_neg_log_det`, `trace_quad_convexOn_of_posSemidef`,
  `regMleObjective_strictConvexOn`, `regMleObjective_unique_minimizer`: strict convexity of
  $-\log\det$ and of `regMleObjective S Θx lam` over $\mathcal{S}_p^{++}$ for every $S \succeq 0$,
  $\Theta_x \succ 0$, and $\lambda \ge 0$ (including $N < p$), yielding uniqueness of minimizers
  (`sec: prelims`, line 441).

## Source correspondence

`main.tex`:
- `sec: prelims` (lines 415–427): `gaussianConservationOutput_hasLaw`,
  `gaussianSample_logLikelihood_eq`.
- `sec: prelims` (line 441): `strictConvexOn_neg_log_det`, `trace_quad_convexOn_of_posSemidef`,
  `regMleObjective_strictConvexOn`, `regMleObjective_unique_minimizer`.
- `prop: unrestricted MLE` (lines 459–465): `ae_sampleCovariance_posDef`,
  `ae_unrestrictedMle_optimality`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2504_03189

/-! ### 1. Gaussian Conservation Law and Log-Likelihood Derivation -/

section GaussianLikelihood

/-- Linear conservation law $x = L^* y$ with $x \sim \mathcal{N}(0, \Theta_x^{-1})$ implies
$y = (L^*)^{-1} x \sim \mathcal{N}(0, \Theta_y^{-1})$ where $\Theta_y = L^* \Theta_x L^*$
(`sec: prelims`, lines 415–416). -/
theorem gaussianConservationOutput_hasLaw {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {LStar Θx : Matrix (Fin p) (Fin p) ℝ}
    (hLStar : LStar.PosDef) (hΘx : Θx.PosDef)
    {x : Ω → EuclideanSpace ℝ (Fin p)}
    (hx : HasLaw x (multivariateGaussian 0 Θx⁻¹) P) :
    HasLaw (fun ω ↦ LStar⁻¹.toEuclideanLin (x ω))
      (multivariateGaussian 0 (outputPrecision LStar Θx)⁻¹) P := by
  have hcov : LStar⁻¹ * Θx⁻¹ * (LStar⁻¹)ᵀ = (outputPrecision LStar Θx)⁻¹ := by
    have hLsym : LStar⁻¹ᵀ = LStar⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hLStar.isHermitian.isSymm.eq]
    rw [hLsym, outputPrecision_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hmap :
      (multivariateGaussian 0 Θx⁻¹).map (fun v : EuclideanSpace ℝ (Fin p) ↦
        LStar⁻¹.toEuclideanLin v + 0) =
      multivariateGaussian 0 (outputPrecision LStar Θx)⁻¹ := by
    rw [map_affine_multivariateGaussian 0 hΘx.inv.posSemidef LStar⁻¹ 0, map_zero, zero_add, hcov]
  have heq : (fun ω ↦ LStar⁻¹.toEuclideanLin (x ω)) =
      (fun v : EuclideanSpace ℝ (Fin p) ↦ LStar⁻¹.toEuclideanLin v + 0) ∘ x := by
    ext ω i; simp
  rw [heq]
  have hmeas : Measurable (fun v : EuclideanSpace ℝ (Fin p) ↦ LStar⁻¹.toEuclideanLin v + 0) := by
    fun_prop
  exact hmap ▸ (hasLaw_map hmeas.aemeasurable).comp hx

/-- Exact Gaussian log-likelihood of $N$ potential observations $y_1, \dots, y_N \in \mathbb{R}^p$
under $y_t \sim \mathcal{N}(0, (L^* \Theta_x L^*)^{-1})$:
$\sum_{t=1}^N \log p(y_t) = -\frac{Np}{2}\log(2\pi) + \frac{N}{2}(2\log\det L^* -
\mathrm{Tr}(S L^* \Theta_x L^*))$ (`eq:log-likelihood-L`, line 425). -/
theorem gaussianSample_logLikelihood_eq {N p : ℕ} (hN : 0 < N)
    {LStar Θx : Matrix (Fin p) (Fin p) ℝ}
    (hLStar : LStar.PosDef) (hΘx : Θx.PosDef)
    (y : Fin N → EuclideanSpace ℝ (Fin p)) :
    let S := sampleCovariance fun t ↦ (y t).ofLp
    ∑ t : Fin N, Real.log
        (multivariateGaussianPDFReal 0 (outputPrecision LStar Θx)⁻¹ (y t)) =
      -((N : ℝ) * (p : ℝ) / 2) * Real.log (2 * Real.pi) +
        ((N : ℝ) / 2) * (2 * Real.log LStar.det + Real.log Θx.det -
          (S * LStar * Θx * LStar).trace) := by
  intro S
  have hΘy : (outputPrecision LStar Θx).PosDef := outputPrecision_posDef hLStar hΘx
  have hΘyInv : (outputPrecision LStar Θx)⁻¹.PosDef := hΘy.inv
  have hdet_pos : 0 < (outputPrecision LStar Θx)⁻¹.det := hΘyInv.det_pos
  have hdet_inv : (outputPrecision LStar Θx)⁻¹.det = ((outputPrecision LStar Θx).det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hlog_det :
      Real.log ((outputPrecision LStar Θx)⁻¹.det ^ (-(1 : ℝ) / 2)) =
        (2 * Real.log LStar.det + Real.log Θx.det) / 2 := by
    rw [Real.log_rpow hdet_pos, hdet_inv, Real.log_inv, outputPrecision_def,
      Matrix.det_mul, Matrix.det_mul,
      Real.log_mul (mul_ne_zero hLStar.det_pos.ne' hΘx.det_pos.ne') hLStar.det_pos.ne',
      Real.log_mul hLStar.det_pos.ne' hΘx.det_pos.ne']
    ring
  have hterm : ∀ t : Fin N,
      Real.log (multivariateGaussianPDFReal 0 (outputPrecision LStar Θx)⁻¹ (y t)) =
        -(p : ℝ) / 2 * Real.log (2 * Real.pi) +
          (2 * Real.log LStar.det + Real.log Θx.det) / 2 -
          ⟪y t, (outputPrecision LStar Θx).toEuclideanLin (y t)⟫ / 2 := by
    intro t
    rw [multivariateGaussianPDFReal_def]
    simp only [sub_zero, Fintype.card_fin]
    have hpow2pi : 0 < (2 * Real.pi) ^ (-(p : ℝ) / 2) := by positivity
    have hpowdet : 0 < (outputPrecision LStar Θx)⁻¹.det ^ (-(1 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hdet_pos _
    have hinv_inv : ((outputPrecision LStar Θx)⁻¹)⁻¹ = outputPrecision LStar Θx :=
      Matrix.nonsing_inv_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hΘy.isUnit)
    rw [Real.log_mul (mul_pos hpow2pi hpowdet).ne' (Real.exp_pos _).ne',
      Real.log_mul hpow2pi.ne' hpowdet.ne', Real.log_rpow (by positivity),
      Real.log_exp, hlog_det, hinv_inv]
    ring
  have hsum_quad :
      (∑ t : Fin N, ⟪y t, (outputPrecision LStar Θx).toEuclideanLin (y t)⟫) =
        (N : ℝ) * (S * LStar * Θx * LStar).trace := by
    have hgram := trace_mul_coe_wishartGram (outputPrecision LStar Θx) y
    have hS_eq : (N : ℝ) • S = (wishartGram y : Matrix (Fin p) (Fin p) ℝ) := by
      rw [coe_wishartGram]
      change (N : ℝ) • sampleCovariance (fun t ↦ (y t).ofLp) = _
      rw [sampleCovariance_def, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'),
        one_smul]
    rw [← hgram, ← hS_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, outputPrecision_def,
      Matrix.trace_mul_comm (LStar * Θx * LStar) S]
    simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, ← Finset.sum_div, hsum_quad]
  ring

end GaussianLikelihood

/-! ### 2. Almost-Sure Positive Definiteness and Unrestricted MLE (`prop: unrestricted MLE`) -/

section AlmostSureMLE

/-- When $N > p$ and $y_1, \dots, y_N$ are i.i.d. $\mathcal{N}(0, (L^* \Theta_x L^*)^{-1})$
observations, the sample covariance matrix $S = N^{-1} \sum_{t=1}^N y_t y_t^\top$ is positive
definite with probability one (`prop: unrestricted MLE`, line 464, citing Dykstra 1970). -/
theorem ae_sampleCovariance_posDef {N p : ℕ} (hNp : p < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {LStar Θx : Matrix (Fin p) (Fin p) ℝ} (hLStar : LStar.PosDef) (hΘx : Θx.PosDef)
    {y : Fin N → Ω → EuclideanSpace ℝ (Fin p)}
    (hy : ∀ t, HasLaw (y t) (multivariateGaussian 0 (outputPrecision LStar Θx)⁻¹) P)
    (hindep : iIndepFun y P) :
    ∀ᵐ ω ∂P, (sampleCovariance fun t ↦ (y t ω).ofLp).PosDef := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le p) hNp
  have hΘyInv : (outputPrecision LStar Θx)⁻¹.PosDef := (outputPrecision_posDef hLStar hΘx).inv
  have hwish := hasLaw_wishartGram_gaussian hy hindep
  have hae := ae_posDef_wishartGramMeasure (ν := N) hΘyInv (Nat.le_of_lt hNp)
  have hpush : ∀ᵐ ω ∂P, ((wishartGram fun t ↦ y t ω :
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) : Matrix (Fin p) (Fin p) ℝ).PosDef :=
    (hwish.ae_iff (measurableSet_setOfPred.mp
      (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin p) (𝕜 := ℝ)).measurableSet)).mpr hae
  filter_upwards [hpush] with ω hω
  have hS_eq : sampleCovariance (fun t ↦ (y t ω).ofLp) =
      ((N : ℝ)⁻¹) • ((wishartGram fun t ↦ y t ω :
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) : Matrix (Fin p) (Fin p) ℝ) := by
    rw [sampleCovariance_def, coe_wishartGram]
  rw [hS_eq]
  exact hω.smul (inv_pos.mpr (Nat.cast_pos.mpr hN))

/-- **Proposition 2.1 (`prop: unrestricted MLE`, lines 459–465)**:
Let $\lambda = 0$ and assume $N > p$. Then with probability one, $\hat{L} = S^{-1/2}(S^{1/2}
\Theta_x^{-1} S^{1/2})^{1/2} S^{-1/2}$ is symmetric positive definite and is the unique global
minimizer of the unregularized negative log-likelihood on $\mathcal{S}_p^{++}$. -/
theorem ae_unrestrictedMle_optimality {N p : ℕ} (hNp : p < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {LStar Θx : Matrix (Fin p) (Fin p) ℝ} (hLStar : LStar.PosDef) (hΘx : Θx.PosDef)
    {y : Fin N → Ω → EuclideanSpace ℝ (Fin p)}
    (hy : ∀ t, HasLaw (y t) (multivariateGaussian 0 (outputPrecision LStar Θx)⁻¹) P)
    (hindep : iIndepFun y P) :
    ∀ᵐ ω ∂P,
      let S := sampleCovariance fun t ↦ (y t ω).ofLp
      let Lhat := (CFC.sqrt S)⁻¹ * CFC.sqrt (CFC.sqrt S * Θx⁻¹ * CFC.sqrt S) * (CFC.sqrt S)⁻¹
      Lhat.PosDef ∧
        IsMinOn (unregNegLogLik S Θx) {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef} Lhat ∧
        (∀ L : Matrix (Fin p) (Fin p) ℝ, L.PosDef →
          unregNegLogLik S Θx L ≤ unregNegLogLik S Θx Lhat → L = Lhat) := by
  filter_upwards [ae_sampleCovariance_posDef hNp hLStar hΘx hy hindep] with ω hS
  intro S Lhat
  have hLhat_eq : Lhat = unrestrictedMleEstimator S Θx :=
    (unrestrictedMleEstimator_eq_sqrt hS Θx).symm
  rw [hLhat_eq]
  exact ⟨unrestrictedMleEstimator_posDef hS hΘx,
    unrestrictedMleEstimator_isMinOn hS hΘx,
    fun L hL hle ↦ unrestrictedMleEstimator_eq_of_unregNegLogLik_le hS hΘx hL hle⟩

end AlmostSureMLE

/-! ### 3. Strict Convexity and Uniqueness of the Regularized MLE (`line 441`) -/

section StrictConvexity

/-- The log-determinant barrier $L \mapsto -\log\det(L)$ is strictly convex on $\mathcal{S}_p^{++}$
(`sec: prelims`, line 441). -/
theorem strictConvexOn_neg_log_det {p : ℕ} :
    StrictConvexOn ℝ {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef}
      (fun L ↦ -Real.log L.det) := by
  refine ⟨posDef_convex, fun L₁ hL₁ L₂ hL₂ hne a b ha hb hab ↦ ?_⟩
  dsimp only
  set R := CFC.sqrt L₁⁻¹
  have hR_unit : IsUnit R := hL₁.inv.isStrictlyPositive.isUnit_cfcSqrt L₁⁻¹
  have hR_symm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg L₁⁻¹)).isHermitian.eq
  have hRR : R * R = L₁⁻¹ := CFC.sqrt_mul_sqrt_self L₁⁻¹ hL₁.inv.posSemidef.nonneg
  set M := R * L₂ * R
  have hM : M.PosDef := by
    have hconj := hL₂.conjTranspose_mul_mul_same (B := R)
      (Matrix.mulVec_injective_of_isUnit hR_unit)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm] at hconj
  have hM_ne_one : M ≠ 1 := by
    intro hM1
    let _ : Invertible R := hR_unit.invertible
    apply hne
    calc L₁ = (L₁⁻¹)⁻¹ := (Matrix.nonsing_inv_nonsing_inv L₁
          ((Matrix.isUnit_iff_isUnit_det L₁).mp hL₁.isUnit)).symm
      _ = (R * R)⁻¹ := by rw [hRR]
      _ = R⁻¹ * R⁻¹ := Matrix.mul_inv_rev R R
      _ = R⁻¹ * M * R⁻¹ := by rw [hM1, Matrix.mul_one]
      _ = (R⁻¹ * R) * L₂ * (R * R⁻¹) := by simp only [M, Matrix.mul_assoc]
      _ = L₂ := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
            Matrix.one_mul, Matrix.mul_one]
  have hcomb_M : R * (a • L₁ + b • L₂) * R = a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • M := by
    have hRL₁R : R * L₁ * R = 1 := by
      let _ : Invertible L₁ := hL₁.isUnit.invertible
      let _ : Invertible R := hR_unit.invertible
      have hRinv : R⁻¹ * R⁻¹ = L₁ := by
        rw [← Matrix.mul_inv_rev, hRR]
        exact Matrix.nonsing_inv_nonsing_inv L₁
          ((Matrix.isUnit_iff_isUnit_det L₁).mp hL₁.isUnit)
      calc R * L₁ * R = R * (R⁻¹ * R⁻¹) * R := by rw [hRinv]
        _ = (R * R⁻¹) * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hRL₁R, M]
  have hM_eig_pos : ∀ i : Fin p, 0 < hM.1.eigenvalues i := hM.eigenvalues_pos
  have hexists_eig_ne : ∃ i₀ : Fin p, hM.1.eigenvalues i₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hdiag :
        diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) = (1 : Matrix (Fin p) (Fin p) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hall i]
      · simp [hij]
    have hspec := hM.1.spectral_theorem
    rw [hdiag, map_one] at hspec
    exact hM_ne_one hspec
  have hcomb_det_eq :
      (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • M).det =
        ∏ i : Fin p, (a + b * hM.1.eigenvalues i) := by
    let U := hM.1.eigenvectorUnitary
    have hM_spec : M = (U : Matrix (Fin p) (Fin p) ℝ) *
        diagonal hM.1.eigenvalues * star (U : Matrix (Fin p) (Fin p) ℝ) := by
      simpa [U, Matrix.IsHermitian.eigenvectorUnitary] using hM.1.spectral_theorem
    have hU_mul : (U : Matrix (Fin p) (Fin p) ℝ) * star (U : Matrix (Fin p) (Fin p) ℝ) = 1 := by
      simp
    have hdiag_eq :
        a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • M =
          (U : Matrix (Fin p) (Fin p) ℝ) *
            diagonal (fun i ↦ a + b * hM.1.eigenvalues i) *
            star (U : Matrix (Fin p) (Fin p) ℝ) := by
      calc a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • M
          = a • ((U : Matrix (Fin p) (Fin p) ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ) *
              star (U : Matrix (Fin p) (Fin p) ℝ)) +
            b • ((U : Matrix (Fin p) (Fin p) ℝ) * diagonal hM.1.eigenvalues *
              star (U : Matrix (Fin p) (Fin p) ℝ)) := by
              rw [Matrix.mul_one, hU_mul, ← hM_spec]
        _ = (U : Matrix (Fin p) (Fin p) ℝ) *
              (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • diagonal hM.1.eigenvalues) *
              star (U : Matrix (Fin p) (Fin p) ℝ) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by
              congr 2
              ext i j
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
    rw [hdiag_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hU_det : (U : Matrix (Fin p) (Fin p) ℝ).det *
        (star (U : Matrix (Fin p) (Fin p) ℝ)).det = 1 := by
      rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
    calc (U : Matrix (Fin p) (Fin p) ℝ).det * (∏ i, (a + b * hM.1.eigenvalues i)) *
          (star (U : Matrix (Fin p) (Fin p) ℝ)).det
        = ((U : Matrix (Fin p) (Fin p) ℝ).det *
            (star (U : Matrix (Fin p) (Fin p) ℝ)).det) *
            ∏ i, (a + b * hM.1.eigenvalues i) := by ring
      _ = ∏ i, (a + b * hM.1.eigenvalues i) := by rw [hU_det, one_mul]
  have hM_det_eq : M.det = ∏ i : Fin p, hM.1.eigenvalues i := by
    simpa using hM.1.det_eq_prod_eigenvalues
  have hlog_strict :
      b * Real.log M.det < Real.log (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • M).det := by
    rw [hM_det_eq, hcomb_det_eq, Real.log_prod (fun i _ ↦ (hM_eig_pos i).ne'),
      Real.log_prod (fun i _ ↦ (add_pos ha (mul_pos hb (hM_eig_pos i))).ne'),
      Finset.mul_sum]
    rcases hexists_eig_ne with ⟨i₀, hi₀⟩
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hle := strictConcaveOn_log_Ioi.concaveOn.2
        (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1))
        (Set.mem_Ioi.mpr (hM_eig_pos i)) ha.le hb.le hab
      simpa [smul_eq_mul, Real.log_one] using hle
    · have hlt := strictConcaveOn_log_Ioi.2
        (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1))
        (Set.mem_Ioi.mpr (hM_eig_pos i₀)) hi₀.symm ha hb hab
      simpa [smul_eq_mul, Real.log_one] using hlt
  have hdet_R2 : R.det * R.det = (L₁.det)⁻¹ := by
    rw [← Matrix.det_mul, hRR, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hlog_R2 : Real.log (R.det * R.det) = -Real.log L₁.det := by
    rw [hdet_R2, Real.log_inv]
  have hR_det_ne : R.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit |>.ne_zero
  have hlog_comb_M :
      Real.log (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • M).det =
        Real.log (a • L₁ + b • L₂).det - Real.log L₁.det := by
    have hcomb_pd : (a • L₁ + b • L₂).PosDef := posDef_convex hL₁ hL₂ ha.le hb.le hab
    rw [← hcomb_M, Matrix.det_mul, Matrix.det_mul,
      show R.det * (a • L₁ + b • L₂).det * R.det = (R.det * R.det) * (a • L₁ + b • L₂).det by
        ring,
      Real.log_mul (mul_ne_zero hR_det_ne hR_det_ne) hcomb_pd.det_pos.ne', hlog_R2]
    ring
  have hlog_M_eq : Real.log M.det = Real.log L₂.det - Real.log L₁.det := by
    rw [show M.det = (R.det * R.det) * L₂.det by simp only [M, Matrix.det_mul]; ring,
      Real.log_mul (mul_ne_zero hR_det_ne hR_det_ne) hL₂.det_pos.ne', hlog_R2]
    ring
  rw [hlog_comb_M, hlog_M_eq] at hlog_strict
  have hlin : a * Real.log L₁.det + b * Real.log L₂.det =
      Real.log L₁.det + b * (Real.log L₂.det - Real.log L₁.det) := by
    calc a * Real.log L₁.det + b * Real.log L₂.det
        = (1 - b) * Real.log L₁.det + b * Real.log L₂.det := by rw [show a = 1 - b by linarith]
      _ = Real.log L₁.det + b * (Real.log L₂.det - Real.log L₁.det) := by ring
  simp only [smul_eq_mul]
  linarith

/-- For any positive semidefinite $S \succeq 0$ (even rank-deficient, i.e., $N < p$) and
$\Theta_x \succ 0$, the quadratic trace term $L \mapsto \mathrm{Tr}(S L \Theta_x L)$ is convex
on $\mathcal{S}_p^{++}$ (`sec: prelims`, line 441). -/
theorem trace_quad_convexOn_of_posSemidef {p : ℕ}
    {S Θx : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hΘx : Θx.PosDef) :
    ConvexOn ℝ {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef}
      (fun L ↦ (S * L * Θx * L).trace) := by
  have hrep : ∀ L : Matrix (Fin p) (Fin p) ℝ, L.IsSymm →
      (S * L * Θx * L).trace =
        ∑ i : Fin p, ∑ j : Fin p, ((CFC.sqrt S * L * CFC.sqrt Θx) i j) ^ 2 := by
    intro L hL
    set W := CFC.sqrt S * L * CFC.sqrt Θx
    have hS_symm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
    have hΘx_symm : (CFC.sqrt Θx)ᵀ = CFC.sqrt Θx := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Θx)).isHermitian.eq
    have hWTW : Wᵀ * W = CFC.sqrt Θx * (L * S * L) * CFC.sqrt Θx := by
      have hWT : Wᵀ = CFC.sqrt Θx * L * CFC.sqrt S := by
        simp only [W, Matrix.transpose_mul, hL.eq, hS_symm, hΘx_symm, Matrix.mul_assoc]
      calc Wᵀ * W
          = (CFC.sqrt Θx * L * CFC.sqrt S) * (CFC.sqrt S * L * CFC.sqrt Θx) := by rw [hWT]
        _ = CFC.sqrt Θx * (L * (CFC.sqrt S * CFC.sqrt S) * L) * CFC.sqrt Θx := by
            simp only [Matrix.mul_assoc]
        _ = CFC.sqrt Θx * (L * S * L) * CFC.sqrt Θx := by
            rw [CFC.sqrt_mul_sqrt_self S hS.nonneg]
    have htr_WTW : (Wᵀ * W).trace = (S * L * Θx * L).trace := by
      calc (Wᵀ * W).trace
          = ((CFC.sqrt Θx * (L * S * L)) * CFC.sqrt Θx).trace := by rw [hWTW]
        _ = (CFC.sqrt Θx * (CFC.sqrt Θx * (L * S * L))).trace :=
            Matrix.trace_mul_comm _ (CFC.sqrt Θx)
        _ = ((CFC.sqrt Θx * CFC.sqrt Θx) * (L * S * L)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (L * (S * L * Θx)).trace := by
            rw [CFC.sqrt_mul_sqrt_self Θx hΘx.posSemidef.nonneg,
              Matrix.trace_mul_comm Θx (L * S * L)]
            simp only [Matrix.mul_assoc]
        _ = (S * L * Θx * L).trace :=
            Matrix.trace_mul_comm L (S * L * Θx)
    rw [← htr_WTW, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    rw [Finset.sum_comm]
  refine ⟨posDef_convex, fun L₁ hL₁ L₂ hL₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hcomb : (a • L₁ + b • L₂).PosDef := posDef_convex hL₁ hL₂ ha hb hab
  rw [hrep _ hcomb.isHermitian.isSymm, hrep _ hL₁.isHermitian.isSymm,
    hrep _ hL₂.isHermitian.isSymm]
  set W₁ := CFC.sqrt S * L₁ * CFC.sqrt Θx
  set W₂ := CFC.sqrt S * L₂ * CFC.sqrt Θx
  have hW_lin : CFC.sqrt S * (a • L₁ + b • L₂) * CFC.sqrt Θx = a • W₁ + b • W₂ := by
    simp only [W₁, W₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hW_lin]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hid : a * (W₁ i j) ^ 2 + b * (W₂ i j) ^ 2 - (a * W₁ i j + b * W₂ i j) ^ 2 =
      a * b * (W₁ i j - W₂ i j) ^ 2 := by
    have ha1 : 1 - a = b := by linarith
    have hb1 : 1 - b = a := by linarith
    calc a * (W₁ i j) ^ 2 + b * (W₂ i j) ^ 2 - (a * W₁ i j + b * W₂ i j) ^ 2
        = a * (1 - a) * (W₁ i j) ^ 2 + b * (1 - b) * (W₂ i j) ^ 2 -
            2 * a * b * W₁ i j * W₂ i j := by ring
      _ = a * b * (W₁ i j - W₂ i j) ^ 2 := by rw [ha1, hb1]; ring
  have hsq : 0 ≤ a * b * (W₁ i j - W₂ i j) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- **Strict Convexity of Regularized MLE (`sec: prelims`, line 441)**:
for any positive semidefinite sample covariance $S \succeq 0$ (covering both $N \ge p$ and $N < p$),
positive definite $\Theta_x \succ 0$, and regularization $\lambda \ge 0$, `regMleObjective S Θx lam`
is strictly convex on $\mathcal{S}_p^{++}$. -/
theorem regMleObjective_strictConvexOn {p : ℕ}
    {S Θx : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hΘx : Θx.PosDef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    StrictConvexOn ℝ {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef}
      (regMleObjective S Θx lam) := by
  have heq : regMleObjective S Θx lam =
      fun L ↦ ((S * L * Θx * L).trace + lam * offDiagL1Norm L) + (2 : ℝ) * (-Real.log L.det) := by
    ext L; simp [regMleObjective_def, unregNegLogLik_def]; ring
  rw [heq]
  have hconv_tr := trace_quad_convexOn_of_posSemidef hS hΘx
  have hconv_l1 : ConvexOn ℝ {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef}
      (fun L ↦ lam * offDiagL1Norm L) :=
    ((offDiagL1Norm_convexOn (n := Fin p)).subset (Set.subset_univ _) posDef_convex).smul hlam
  have hsc_log : StrictConvexOn ℝ {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef}
      (fun L ↦ (2 : ℝ) * (-Real.log L.det)) := by
    refine ⟨posDef_convex, fun L₁ hL₁ L₂ hL₂ hne a b ha hb hab ↦ ?_⟩
    have hlt := (strictConvexOn_neg_log_det (p := p)).2 hL₁ hL₂ hne ha hb hab
    dsimp only at hlt ⊢
    simp only [smul_eq_mul] at hlt ⊢
    linarith
  exact (hconv_tr.add hconv_l1).add_strictConvexOn hsc_log

/-- Any global minimizer of `regMleObjective S Θx lam` over $\mathcal{S}_p^{++}$ is unique
when $S \succeq 0$, $\Theta_x \succ 0$, and $\lambda \ge 0$ (`sec: prelims`, line 441). -/
theorem regMleObjective_unique_minimizer {p : ℕ}
    {S Θx L₁ L₂ : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hΘx : Θx.PosDef) {lam : ℝ} (hlam : 0 ≤ lam)
    (hL₁ : L₁.PosDef) (hL₂ : L₂.PosDef)
    (hmin₁ : IsMinOn (regMleObjective S Θx lam) {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef} L₁)
    (hmin₂ : IsMinOn (regMleObjective S Θx lam) {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef} L₂) :
    L₁ = L₂ := by
  by_contra hne
  have hsc := regMleObjective_strictConvexOn hS hΘx hlam
  set Lmid := (1 / 2 : ℝ) • L₁ + (1 / 2 : ℝ) • L₂
  have hmid_pd : Lmid.PosDef :=
    posDef_convex hL₁ hL₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := hsc.2 hL₁ hL₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : regMleObjective S Θx lam L₁ ≤ regMleObjective S Θx lam Lmid := hmin₁ hmid_pd
  have hle2 : regMleObjective S Θx lam L₁ ≤ regMleObjective S Θx lam L₂ := hmin₁ hL₂
  have hle3 : regMleObjective S Θx lam L₂ ≤ regMleObjective S Θx lam L₁ := hmin₂ hL₁
  simp only [smul_eq_mul] at hlt
  linarith

end StrictConvexity

end Papers.arxiv_2504_03189
