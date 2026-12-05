module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. de Andrade Silva, "From
   Controllability to Information: A Unified Analysis via Gramian, Minimum Energy, Fisher
   Information Matrix and Entropy", arXiv:2507.08847, https://arxiv.org/abs/2507.08847. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2507_08847.FisherInformation
public import Papers.arxiv_2507_08847.GramianGeometry
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shannon Entropy, Thermodynamic Entropy, and Unified $(W_c, I, H, S)$ Analysis

This module formalizes Section 6 of Gabriel R. de Andrade Silva, *From Controllability to
Information: A Unified Analysis via Gramian, Minimum Energy, Fisher Information Matrix and Entropy*
(`arXiv:2507.08847v1`), re-exporting Section 5 (`Papers.arxiv_2507_08847.FisherInformation`).

## Main declarations

- `Papers.arxiv_2507_08847.boltzmannEntropy`,
  `Papers.arxiv_2507_08847.gibbsThermodynamicEntropy`,
  `Papers.arxiv_2507_08847.gibbsThermodynamicEntropy_uniformFintype`: discrete Shannon entropy
  $H(X) = -\sum_i p(x_i)\log p(x_i)$, Boltzmann microstate entropy $S = k_B \log \Omega$, and the
  Gibbs–Shannon bridge $S = k_B H$.
- `Papers.arxiv_2507_08847.shannonDiffEntropy_multivariateGaussianPDFReal`,
  `Papers.arxiv_2507_08847.shannonDiffEntropy_gaussian_inv_fim`,
  `Papers.arxiv_2507_08847.shannonDiffEntropy_gaussianLocationScoreOpCov`,
  `Papers.arxiv_2507_08847.unified_gramian_fim_entropy`: multivariate Gaussian differential
  entropy $h(X) = \frac{1}{2}\log((2\pi e)^n \det(\Sigma)) = \frac{n}{2}\log(2\pi e) -
  \frac{1}{2}\log(\det(I))$ and the unified $(W_c, I, h, S)$ duality bridge.
- `Papers.arxiv_2507_08847.log_det_dampedOscillatorGramian`,
  `Papers.arxiv_2507_08847.shannonDiffEntropy_dampedOscillator`,
  `Papers.arxiv_2507_08847.shannonDiffEntropy_dampedOscillator_strictAnti_zeta`,
  `Papers.arxiv_2507_08847.shannonDiffEntropy_dampedOscillator_strictAnti_omega`,
  `Papers.arxiv_2507_08847.gaussianThermodynamicEntropy_dampedOscillator_strictAnti_zeta`,
  `Papers.arxiv_2507_08847.gaussianThermodynamicEntropy_dampedOscillator_strictAnti_omega`,
  `Papers.arxiv_2507_08847.shannonDiffEntropy_damped_lt_undamped_iff`,
  `Papers.arxiv_2507_08847.counterexample_section6_5_undamped_entropy_gt_damped`: harmonic
  oscillator entropy formulas, parameter monotonicity, exact comparison threshold $4\zeta\omega_n
  > 1$, and concrete counterexample at $(\omega_n, \zeta) = (1, 1/8)$ to the unqualified comparison
  in Section 6.5.

## Source correspondence

- Section 6.1–6.2, Equations (22)–(25): `boltzmannEntropy`, `gibbsThermodynamicEntropy`,
  `gibbsThermodynamicEntropy_uniformFintype`, `gibbsThermodynamicEntropy_le_boltzmannEntropy`, and
  `gibbsThermodynamicEntropy_eq_boltzmannEntropy_iff`.
- Section 6.3, Equations (26)–(29): `shannonDiffEntropy_multivariateGaussianPDFReal`,
  `shannonDiffEntropy_gaussian_inv_fim`, and `shannonDiffEntropy_gaussianLocationScoreOpCov`.
- Section 6.4: `gaussianThermodynamicEntropy` and `unified_gramian_fim_entropy`.
- Section 6.5, Equation (30): `log_det_dampedOscillatorGramian`,
  `log_det_undampedOscillatorGramian`, `shannonDiffEntropy_dampedOscillator`,
  `shannonDiffEntropy_undampedOscillator`, `shannonDiffEntropy_dampedOscillator_strictAnti_zeta`,
  `shannonDiffEntropy_dampedOscillator_strictAnti_omega`,
  `gaussianThermodynamicEntropy_dampedOscillator_strictAnti_zeta`,
  `gaussianThermodynamicEntropy_dampedOscillator_strictAnti_omega`,
  `shannonDiffEntropy_damped_lt_undamped_iff`, and
  `counterexample_section6_5_undamped_entropy_gt_damped`.

## Formalization Notes

- Section 6.5 states without qualification that for the same natural frequency $\omega_n > 0$,
  the entropy associated with the undamped case ($\zeta = 0$, $\det W_c = 1/\omega_n^2$) is
  higher than in the damped case ($\zeta > 0$, $\det W_c = 1/(16\zeta^2\omega_n^4)$). Because
  $\log(1/(16\zeta^2\omega_n^4)) < \log(1/\omega_n^2) \iff 4\zeta\omega_n > 1$, the inequality
  reverses whenever $0 < 4\zeta\omega_n < 1$ (e.g., $\omega_n = 1$, $\zeta = 1/8$). Formalized in
  `shannonDiffEntropy_damped_lt_undamped_iff` and
  `counterexample_section6_5_undamped_entropy_gt_damped`.
-/

namespace Papers.arxiv_2507_08847

open scoped Matrix MatrixOrder ENNReal NNReal InnerProductSpace MeasureTheory

public section

private lemma isUnit_cfcSqrt_entropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S).det := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  refine isUnit_iff_ne_zero.mpr fun h ↦ ?_
  have hp := hS.det_pos
  rw [← hsq, Matrix.det_mul, h, mul_zero] at hp
  exact lt_irrefl 0 hp

private noncomputable def whiteningEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι where
  toLinearEquiv :=
    { toLinearMap := ((CFC.sqrt S)⁻¹).toEuclideanLin
      invFun := (CFC.sqrt S).toEuclideanLin
      left_inv := fun x ↦ by
        have hu := isUnit_cfcSqrt_entropy hS
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hu]
      right_inv := fun x ↦ by
        have hu := isUnit_cfcSqrt_entropy hS
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hu] }
  continuous_toFun := ((CFC.sqrt S)⁻¹).toEuclideanLin.continuous_of_finiteDimensional
  continuous_invFun := (CFC.sqrt S).toEuclideanLin.continuous_of_finiteDimensional

section Entropy

/-- Boltzmann's microstate entropy formula $S = k_B \log \Omega$. -/
noncomputable def boltzmannEntropy (k_B Ω : ℝ) : ℝ :=
  k_B * Real.log Ω

/-- Unfolding lemma for `boltzmannEntropy`. -/
theorem boltzmannEntropy_def (k_B Ω : ℝ) :
    boltzmannEntropy k_B Ω = k_B * Real.log Ω := by
  unfold boltzmannEntropy; rfl

/-- Gibbs–Shannon thermodynamic entropy $S = k_B H(p)$ in nats for a discrete microstate
probability mass function $p$. -/
noncomputable def gibbsThermodynamicEntropy {X : Type*} [Fintype X] (k_B : ℝ) (p : PMF X) : ℝ :=
  k_B * InformationTheory.pmfShannonEntropyReal p

/-- Unfolding lemma for `gibbsThermodynamicEntropy`. -/
theorem gibbsThermodynamicEntropy_def {X : Type*} [Fintype X] (k_B : ℝ) (p : PMF X) :
    gibbsThermodynamicEntropy k_B p = k_B * InformationTheory.pmfShannonEntropyReal p := by
  unfold gibbsThermodynamicEntropy; rfl

/-- On a uniform microcanonical ensemble over $\Omega = |X|$ accessible microstates, Gibbs–Shannon
thermodynamic entropy $S = k_B H$ reduces to Boltzmann's formula $S = k_B \log \Omega$. -/
theorem gibbsThermodynamicEntropy_uniformFintype (X : Type*) [Fintype X] [Nonempty X] (k_B : ℝ) :
    gibbsThermodynamicEntropy k_B (PMF.uniformFintype X) =
      boltzmannEntropy k_B (Fintype.card X) := by
  rw [gibbsThermodynamicEntropy_def, boltzmannEntropy_def,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype X)).mpr rfl]

/-- For $k_B \ge 0$, the Gibbs–Shannon thermodynamic entropy $S = k_B H(p)$ is bounded above by
Boltzmann's microcanonical entropy $k_B \log |X|$. -/
theorem gibbsThermodynamicEntropy_le_boltzmannEntropy {X : Type*} [Fintype X]
    {k_B : ℝ} (hk : 0 ≤ k_B) (p : PMF X) :
    gibbsThermodynamicEntropy k_B p ≤ boltzmannEntropy k_B (Fintype.card X) := by
  rw [gibbsThermodynamicEntropy_def, boltzmannEntropy_def]
  exact mul_le_mul_of_nonneg_left (InformationTheory.pmfShannonEntropyReal_le_log_card p) hk

/-- For $k_B > 0$, $S = k_B H(p)$ attains Boltzmann's bound $k_B \log |X|$ if and only if $p$ is
uniform over $X$. -/
theorem gibbsThermodynamicEntropy_eq_boltzmannEntropy_iff {X : Type*} [Fintype X] [Nonempty X]
    {k_B : ℝ} (hk : 0 < k_B) (p : PMF X) :
    gibbsThermodynamicEntropy k_B p = boltzmannEntropy k_B (Fintype.card X) ↔
      p = PMF.uniformFintype X := by
  rw [gibbsThermodynamicEntropy_def, boltzmannEntropy_def, mul_right_inj' hk.ne',
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff]

/-- **Differential Entropy of an $n$-Dimensional Multivariate Gaussian Distribution**:
for $\Sigma \succ 0$,
$$h(\mathcal{N}(\mu, \Sigma)) = \frac{1}{2} \log\bigl((2\pi e)^n \det(\Sigma)\bigr).$$ -/
theorem shannonDiffEntropy_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    InformationTheory.shannonDiffEntropy (TauCeti.Probability.multivariateGaussianPDFReal μ S) =
      (1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) := by
  rw [InformationTheory.shannonDiffEntropy_def]
  let P := ProbabilityTheory.multivariateGaussian μ S
  have hPdens : P = MeasureTheory.volume.withDensity
      (TauCeti.Probability.multivariateGaussianPDF μ S) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ
  let c : ℝ := (-(Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) +
    (-(1 : ℝ) / 2) * Real.log S.det
  have hlog : ∀ x : EuclideanSpace ℝ ι,
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S x) =
        c - (1 / 2 : ℝ) * ProbabilityTheory.mahalanobisForm S (x - μ) := by
    intro x
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hpi : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
    have hdet : 0 < S.det := hS.det_pos
    have hdetPow : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
    have hexp : 0 < Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ / 2) := Real.exp_pos _
    rw [Real.log_mul (mul_pos hpi hdetPow).ne' hexp.ne',
      Real.log_mul hpi.ne' hdetPow.ne',
      Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp,
      ProbabilityTheory.mahalanobisForm_def]
    dsimp [c]
    ring
  have hintWith :
      (∫ x : EuclideanSpace ℝ ι,
        TauCeti.Probability.multivariateGaussianPDFReal μ S x *
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S x)
        ∂MeasureTheory.volume) =
      ∫ x : EuclideanSpace ℝ ι,
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S x) ∂P := by
    have h1 := integral_withDensity_eq_integral_toReal_smul (μ := MeasureTheory.volume)
      (TauCeti.Probability.measurable_multivariateGaussianPDF μ S)
      (Filter.Eventually.of_forall fun x ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top μ S x)
      (fun x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S x))
    rw [← hPdens] at h1
    simpa [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] using h1.symm
  rw [hintWith]
  have hcongr :
      (fun x : EuclideanSpace ℝ ι ↦
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S x)) =
      fun x ↦ c - (1 / 2 : ℝ) * ProbabilityTheory.mahalanobisForm S (x - μ) :=
    funext hlog
  rw [hcongr]
  have hmahalInt :
      (∫ x : EuclideanSpace ℝ ι, ProbabilityTheory.mahalanobisForm S (x - μ) ∂P) =
        (Fintype.card ι : ℝ) := by
    have hrew : (fun x : EuclideanSpace ℝ ι ↦ ProbabilityTheory.mahalanobisForm S (x - μ)) =
        fun x ↦ ‖((CFC.sqrt S)⁻¹).toEuclideanLin x - ((CFC.sqrt S)⁻¹).toEuclideanLin μ‖ ^ 2 := by
      ext x
      rw [ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS, map_sub]
    rw [hrew]
    let e := (whiteningEquiv hS).toHomeomorph.toMeasurableEquiv
    have hmap : P.map e =
        ProbabilityTheory.multivariateGaussian
          (((CFC.sqrt S)⁻¹).toEuclideanLin μ) (1 : Matrix ι ι ℝ) := by
      simpa [P, e, whiteningEquiv] using
        ProbabilityTheory.map_inv_cfcSqrt_multivariateGaussian hS μ
    have hpull :
        (∫ x : EuclideanSpace ℝ ι,
          ‖((CFC.sqrt S)⁻¹).toEuclideanLin x - ((CFC.sqrt S)⁻¹).toEuclideanLin μ‖ ^ 2 ∂P) =
        ∫ y : EuclideanSpace ℝ ι,
          ‖y - ((CFC.sqrt S)⁻¹).toEuclideanLin μ‖ ^ 2 ∂(P.map e) := by
      rw [MeasureTheory.integral_map_equiv e]
      rfl
    rw [hpull, hmap, PaperLib.ProbabilityTheory.integral_norm_sub_sq_multivariateGaussian_one]
  have hintConst : MeasureTheory.Integrable (fun _ : EuclideanSpace ℝ ι ↦ c) P :=
    MeasureTheory.integrable_const c
  have hintMahal : MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ProbabilityTheory.mahalanobisForm S (x - μ))
      P := by
    let e := (whiteningEquiv hS).toHomeomorph.toMeasurableEquiv
    have hmap : P.map e =
        ProbabilityTheory.multivariateGaussian
          (((CFC.sqrt S)⁻¹).toEuclideanLin μ) (1 : Matrix ι ι ℝ) := by
      simpa [P, e, whiteningEquiv] using
        ProbabilityTheory.map_inv_cfcSqrt_multivariateGaussian hS μ
    have hmem : MeasureTheory.Integrable
        (fun y : EuclideanSpace ℝ ι ↦ ‖y - ((CFC.sqrt S)⁻¹).toEuclideanLin μ‖ ^ 2) (P.map e) := by
      rw [hmap]
      have hsub : MeasureTheory.MemLp
          (fun y : EuclideanSpace ℝ ι ↦ y - ((CFC.sqrt S)⁻¹).toEuclideanLin μ) 2
          (ProbabilityTheory.multivariateGaussian
            (((CFC.sqrt S)⁻¹).toEuclideanLin μ) (1 : Matrix ι ι ℝ)) :=
        (ProbabilityTheory.IsGaussian.memLp_id _ 2 (by norm_num)).sub
          (MeasureTheory.memLp_const _)
      exact (hsub.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Filter.Eventually.of_forall fun y ↦ by simp)
    have hcomp : MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ ι ↦
          ‖((CFC.sqrt S)⁻¹).toEuclideanLin x - ((CFC.sqrt S)⁻¹).toEuclideanLin μ‖ ^ 2) P :=
      (MeasureTheory.integrable_map_equiv e _).mp hmem
    refine (hcomp.const_mul (1 / 2 : ℝ)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp
    rw [ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS, map_sub]
  rw [MeasureTheory.integral_sub hintConst hintMahal,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    MeasureTheory.integral_const_mul, hmahalInt]
  have hlogExpand :
      Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) =
        (Fintype.card ι : ℝ) * (Real.log (2 * Real.pi) + 1) + Real.log S.det := by
    have hbase : 0 < (2 * Real.pi * Real.exp 1) ^ Fintype.card ι := by positivity
    rw [Real.log_mul hbase.ne' hS.det_pos.ne', Real.log_pow,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlogExpand]
  dsimp [c]
  ring

/-- **Multivariate Gaussian Differential Entropy in Terms of the Fisher Information Matrix**:
for $I \succ 0$ and $\Sigma = I^{-1}$,
$$h(\mathcal{N}(\mu, I^{-1})) = \frac{n}{2}\log(2\pi e) - \frac{1}{2}\log(\det(I)).$$ -/
theorem shannonDiffEntropy_gaussian_inv_fim {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {I : Matrix ι ι ℝ} (hI : I.PosDef) :
    InformationTheory.shannonDiffEntropy (TauCeti.Probability.multivariateGaussianPDFReal μ I⁻¹) =
      (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) -
        (1 / 2 : ℝ) * Real.log I.det := by
  rw [shannonDiffEntropy_multivariateGaussianPDFReal μ hI.inv]
  have hunit : IsUnit I.det := (Matrix.isUnit_iff_isUnit_det _).mp hI.isUnit
  have hdetInv : I⁻¹.det = (I.det)⁻¹ := by
    apply mul_left_cancel₀ hunit.ne_zero
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.det_one,
      mul_inv_cancel₀ hunit.ne_zero]
  have hbase : 0 < (2 * Real.pi * Real.exp 1) ^ Fintype.card ι := by positivity
  rw [hdetInv, Real.log_mul hbase.ne' (inv_pos.mpr hI.det_pos).ne', Real.log_pow, Real.log_inv]
  ring

/-- Differential entropy expressed directly via `InformationTheory.fisherMatrix` of the Gaussian
location score operator. -/
theorem shannonDiffEntropy_gaussianLocationScoreOpCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (θ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    InformationTheory.shannonDiffEntropy (TauCeti.Probability.multivariateGaussianPDFReal μ S) =
      (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) -
        (1 / 2 : ℝ) *
          Real.log (InformationTheory.fisherMatrix (gaussianLocationScoreOpCov hS θ)).det := by
  have hunit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  rw [fisherMatrix_gaussianLocationScoreOpCov hS θ,
    ← shannonDiffEntropy_gaussian_inv_fim μ hS.inv,
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hunit)]

/-- Thermodynamic entropy $S = k_B h(\mathcal{N}(\mu, \Sigma))$ associated with a multivariate
Gaussian state distribution. -/
noncomputable def gaussianThermodynamicEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k_B : ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : ℝ :=
  k_B * InformationTheory.shannonDiffEntropy (TauCeti.Probability.multivariateGaussianPDFReal μ S)

/-- Unfolding lemma for `gaussianThermodynamicEntropy`. -/
theorem gaussianThermodynamicEntropy_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k_B : ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    gaussianThermodynamicEntropy k_B μ S =
      k_B * InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal μ S) := by
  unfold gaussianThermodynamicEntropy; rfl

/-- **Unified $(W_c, I, h, S)$ Relationship**: for any positive definite controllability Gramian
$W_c \succ 0$ and dual Fisher Information Matrix $I = W_c^{-1}$:
1. $\det(W_c) \cdot \det(I) = 1$,
2. $h(\mathcal{N}(\mu, W_c)) = \frac{n}{2}\log(2\pi e) + \frac{1}{2}\log(\det(W_c))$, and
3. $S = k_B \left(\frac{n}{2}\log(2\pi e) + \frac{1}{2}\log(\det(W_c))\right)$. -/
theorem unified_gramian_fim_entropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k_B : ℝ) (μ : EuclideanSpace ℝ ι) {W_c : Matrix ι ι ℝ} (hW : W_c.PosDef) :
    W_c.det * W_c⁻¹.det = 1 ∧
      InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal μ W_c) =
        (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
          (1 / 2 : ℝ) * Real.log W_c.det ∧
      gaussianThermodynamicEntropy k_B μ W_c =
        k_B * ((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
          (1 / 2 : ℝ) * Real.log W_c.det) := by
  have hh :
      InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal μ W_c) =
        (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
          (1 / 2 : ℝ) * Real.log W_c.det := by
    rw [shannonDiffEntropy_multivariateGaussianPDFReal μ hW]
    have hbase : 0 < (2 * Real.pi * Real.exp 1) ^ Fintype.card ι := by positivity
    rw [Real.log_mul hbase.ne' hW.det_pos.ne', Real.log_pow]
    ring
  refine ⟨det_mul_det_inv_eq_one hW, hh, ?_⟩
  rw [gaussianThermodynamicEntropy_def, hh]

/-- **Log-Determinant Formula for the Damped Harmonic Oscillator (Equation 30)**:
for $\omega_n > 0$ and $\zeta > 0$,
$$\log \det(W_c) = -\log(16) - 2\log(\zeta) - 4\log(\omega_n).$$ -/
theorem log_det_dampedOscillatorGramian {ω_n ζ : ℝ} (hω : 0 < ω_n) (hζ : 0 < ζ) :
    Real.log (dampedOscillatorGramian ω_n ζ).det =
      -Real.log 16 - 2 * Real.log ζ - 4 * Real.log ω_n := by
  rw [det_dampedOscillatorGramian, one_div, Real.log_inv,
    Real.log_mul (by positivity) (pow_pos hω 4).ne',
    Real.log_mul (by positivity) (sq_pos_of_ne_zero hζ.ne').ne',
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Log-determinant formula for the undamped harmonic oscillator ($\zeta = 0$):
$\log \det(W_c(\zeta = 0)) = -2 \log(\omega_n)$. -/
theorem log_det_undampedOscillatorGramian (ω_n : ℝ) :
    Real.log (undampedOscillatorGramian ω_n).det = -2 * Real.log ω_n := by
  rw [det_undampedOscillatorGramian, one_div, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- Exact Gaussian differential entropy $h(\mathcal{N}(\mu, W_c))$ for the damped harmonic
oscillator ($\omega_n > 0$, $\zeta > 0$). -/
theorem shannonDiffEntropy_dampedOscillator (μ : EuclideanSpace ℝ (Fin 2))
    {ω_n ζ : ℝ} (hω : 0 < ω_n) (hζ : 0 < ζ) :
    InformationTheory.shannonDiffEntropy
      (TauCeti.Probability.multivariateGaussianPDFReal μ (dampedOscillatorGramian ω_n ζ)) =
      Real.log (2 * Real.pi * Real.exp 1) -
        (1 / 2 : ℝ) * (Real.log 16 + 2 * Real.log ζ + 4 * Real.log ω_n) := by
  have h := (unified_gramian_fim_entropy 1 μ (posDef_dampedOscillatorGramian hω hζ)).2.1
  rw [h, log_det_dampedOscillatorGramian hω hζ]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- Exact Gaussian differential entropy $h(\mathcal{N}(\mu, W_c(\zeta = 0)))$ for the undamped
harmonic oscillator ($\omega_n \neq 0$). -/
theorem shannonDiffEntropy_undampedOscillator (μ : EuclideanSpace ℝ (Fin 2))
    {ω_n : ℝ} (hω : ω_n ≠ 0) :
    InformationTheory.shannonDiffEntropy
      (TauCeti.Probability.multivariateGaussianPDFReal μ (undampedOscillatorGramian ω_n)) =
      Real.log (2 * Real.pi * Real.exp 1) - Real.log ω_n := by
  have h := (unified_gramian_fim_entropy 1 μ (posDef_undampedOscillatorGramian hω)).2.1
  rw [h, log_det_undampedOscillatorGramian ω_n]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- For fixed $\omega_n > 0$, the damped oscillator Gaussian differential entropy is strictly
decreasing in the damping factor $\zeta > 0$ (Section 6.5). -/
theorem shannonDiffEntropy_dampedOscillator_strictAnti_zeta (μ : EuclideanSpace ℝ (Fin 2))
    {ω_n ζ₁ ζ₂ : ℝ} (hω : 0 < ω_n) (hζ₁ : 0 < ζ₁) (hζ : ζ₁ < ζ₂) :
    InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal μ (dampedOscillatorGramian ω_n ζ₂)) <
      InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal μ (dampedOscillatorGramian ω_n ζ₁)) := by
  have hζ₂ : 0 < ζ₂ := hζ₁.trans hζ
  rw [shannonDiffEntropy_dampedOscillator μ hω hζ₂, shannonDiffEntropy_dampedOscillator μ hω hζ₁]
  have hlog : Real.log ζ₁ < Real.log ζ₂ := Real.log_lt_log hζ₁ hζ
  linarith

/-- For fixed $\zeta > 0$, the damped oscillator Gaussian differential entropy is strictly
decreasing in the natural frequency $\omega_n > 0$ (Section 6.5). -/
theorem shannonDiffEntropy_dampedOscillator_strictAnti_omega (μ : EuclideanSpace ℝ (Fin 2))
    {ω₁ ω₂ ζ : ℝ} (hζ : 0 < ζ) (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂) :
    InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal μ (dampedOscillatorGramian ω₂ ζ)) <
      InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal μ (dampedOscillatorGramian ω₁ ζ)) := by
  have hω₂ : 0 < ω₂ := hω₁.trans hω
  rw [shannonDiffEntropy_dampedOscillator μ hω₂ hζ, shannonDiffEntropy_dampedOscillator μ hω₁ hζ]
  have hlog : Real.log ω₁ < Real.log ω₂ := Real.log_lt_log hω₁ hω
  linarith

/-- For fixed $\omega_n > 0$ and $k_B > 0$, the damped oscillator thermodynamic entropy
$S = k_B h(\mathcal{N}(\mu, W_c))$ is strictly decreasing in $\zeta > 0$ (Section 6.5). -/
theorem gaussianThermodynamicEntropy_dampedOscillator_strictAnti_zeta
    (μ : EuclideanSpace ℝ (Fin 2)) {k_B ω_n ζ₁ ζ₂ : ℝ}
    (hk : 0 < k_B) (hω : 0 < ω_n) (hζ₁ : 0 < ζ₁) (hζ : ζ₁ < ζ₂) :
    gaussianThermodynamicEntropy k_B μ (dampedOscillatorGramian ω_n ζ₂) <
      gaussianThermodynamicEntropy k_B μ (dampedOscillatorGramian ω_n ζ₁) := by
  rw [gaussianThermodynamicEntropy_def, gaussianThermodynamicEntropy_def]
  exact mul_lt_mul_of_pos_left
    (shannonDiffEntropy_dampedOscillator_strictAnti_zeta μ hω hζ₁ hζ) hk

/-- For fixed $\zeta > 0$ and $k_B > 0$, the damped oscillator thermodynamic entropy
$S = k_B h(\mathcal{N}(\mu, W_c))$ is strictly decreasing in $\omega_n > 0$ (Section 6.5). -/
theorem gaussianThermodynamicEntropy_dampedOscillator_strictAnti_omega
    (μ : EuclideanSpace ℝ (Fin 2)) {k_B ω₁ ω₂ ζ : ℝ}
    (hk : 0 < k_B) (hζ : 0 < ζ) (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂) :
    gaussianThermodynamicEntropy k_B μ (dampedOscillatorGramian ω₂ ζ) <
      gaussianThermodynamicEntropy k_B μ (dampedOscillatorGramian ω₁ ζ) := by
  rw [gaussianThermodynamicEntropy_def, gaussianThermodynamicEntropy_def]
  exact mul_lt_mul_of_pos_left
    (shannonDiffEntropy_dampedOscillator_strictAnti_omega μ hζ hω₁ hω) hk

/-- **Sharp Damped-vs-Undamped Entropy Comparison (Correction to Section 6.5)**:
for $\omega_n > 0$ and $\zeta > 0$, the damped oscillator entropy is strictly smaller than the
undamped oscillator entropy if and only if $4\zeta\omega_n > 1$. -/
theorem shannonDiffEntropy_damped_lt_undamped_iff (μ : EuclideanSpace ℝ (Fin 2))
    {ω_n ζ : ℝ} (hω : 0 < ω_n) (hζ : 0 < ζ) :
    InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal μ (dampedOscillatorGramian ω_n ζ)) <
      InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal μ (undampedOscillatorGramian ω_n)) ↔
      1 < 4 * ζ * ω_n := by
  have hd := (unified_gramian_fim_entropy 1 μ (posDef_dampedOscillatorGramian hω hζ)).2.1
  have hu := (unified_gramian_fim_entropy 1 μ (posDef_undampedOscillatorGramian hω.ne')).2.1
  rw [hd, hu]
  have hlogIff :
      Real.log (dampedOscillatorGramian ω_n ζ).det <
        Real.log (undampedOscillatorGramian ω_n).det ↔
        (dampedOscillatorGramian ω_n ζ).det < (undampedOscillatorGramian ω_n).det :=
    Real.log_lt_log_iff (det_dampedOscillatorGramian_pos hω.ne' hζ.ne')
      (by rw [det_undampedOscillatorGramian]; positivity)
  have hdetIff := det_dampedOscillatorGramian_lt_undamped_iff hω hζ
  constructor
  · intro hlt
    have hlogLt : Real.log (dampedOscillatorGramian ω_n ζ).det <
        Real.log (undampedOscillatorGramian ω_n).det := by linarith
    exact hdetIff.mp (hlogIff.mp hlogLt)
  · intro hgt
    have hlogLt : Real.log (dampedOscillatorGramian ω_n ζ).det <
        Real.log (undampedOscillatorGramian ω_n).det := hlogIff.mpr (hdetIff.mpr hgt)
    linarith

/-- **Counterexample to the Unqualified Entropy Comparison in Section 6.5**:
for the underdamped harmonic oscillator with $\omega_n = 1 > 0$ and $\zeta = 1/8 > 0$,
$\det(W_c(1, 1/8)) = 4 > 1 = \det(W_c(\zeta = 0))$, so for every Boltzmann constant $k_B > 0$
and mean $\mu$, the damped thermodynamic entropy strictly exceeds the undamped thermodynamic
entropy. -/
theorem counterexample_section6_5_undamped_entropy_gt_damped
    (μ : EuclideanSpace ℝ (Fin 2)) {k_B : ℝ} (hk : 0 < k_B) :
    gaussianThermodynamicEntropy k_B μ (undampedOscillatorGramian 1) <
      gaussianThermodynamicEntropy k_B μ (dampedOscillatorGramian 1 (1 / 8)) := by
  rw [gaussianThermodynamicEntropy_def, gaussianThermodynamicEntropy_def]
  refine mul_lt_mul_of_pos_left ?_ hk
  have hd := (unified_gramian_fim_entropy 1 μ
    (posDef_dampedOscillatorGramian zero_lt_one (by norm_num : (0 : ℝ) < 1 / 8))).2.1
  have hu := (unified_gramian_fim_entropy 1 μ
    (posDef_undampedOscillatorGramian one_ne_zero)).2.1
  rw [hd, hu]
  have hlog : Real.log (undampedOscillatorGramian 1).det <
      Real.log (dampedOscillatorGramian 1 (1 / 8)).det := by
    refine Real.log_lt_log (by rw [det_undampedOscillatorGramian]; norm_num) ?_
    rw [det_undampedOscillatorGramian, det_dampedOscillatorGramian]
    norm_num
  linarith

end Entropy

end

end Papers.arxiv_2507_08847
