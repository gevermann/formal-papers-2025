module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Bridging Statistical
   Scattering and Aberration Theory: Ray Deflection Function -- I: Theoretical Framework",
   arXiv:2505.01019 (v1), https://arxiv.org/abs/2505.01019v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01019.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Variance

/-!
# Statistical Zernike Modal Decomposition and Realization Concentration

This module formalizes the statistical Zernike–Fourier modal framework of Netzer Moriya's Ray
Deflection Function paper (`arXiv:2505.01019v1`): unit-disk Parseval energy conservation for
truncated Zernike phase expansions, additive composition of systematic and stochastic roughness
aberrations and their ray deflections, Gaussian aberration coefficient distributions and moments,
correlated Cholesky modal synthesis, spectral truncation error bounds, and relative variance
decay across multi-mode realizations.

## Main declarations

- `Papers.arxiv_2505_01019.truncatedZernikePhase_unitDisk_parseval`: unit-disk Parseval identity
  $\frac{1}{\pi}\int_{B(0, 1)} \Phi_S(x)^2\,\mathrm{d}x = \sum_{j \in S} C_j^2$.
- `Papers.arxiv_2505_01019.truncatedZernikePhase_add`,
  `Papers.arxiv_2505_01019.rayDeflection_truncatedZernikePhase_add`: additive integration of
  systematic and roughness Zernike coefficients and induced ray deflections.
- `Papers.arxiv_2505_01019.gaussianAberrationCoeff`,
  `Papers.arxiv_2505_01019.hasLaw_gaussianAberrationCoeff`,
  `Papers.arxiv_2505_01019.integral_gaussianAberrationCoeff_eq_zero`,
  `Papers.arxiv_2505_01019.integral_sq_gaussianAberrationCoeff`,
  `Papers.arxiv_2505_01019.integral_mul_gaussianAberrationCoeff`,
  `Papers.arxiv_2505_01019.expected_unitDisk_variance_truncatedZernikePhase`: Gaussian law,
  mean, variance, pairwise orthogonality, and expected unit-disk phase variance of
  $C_j = \sqrt{\omega_j}\,\xi_j$.
- `Papers.arxiv_2505_01019.choleskyCoeff`,
  `Papers.arxiv_2505_01019.integral_choleskyCoeff_eq_zero`,
  `Papers.arxiv_2505_01019.integral_mul_choleskyCoeff`: correlated Cholesky aberration model
  $C_j = \sum_{k \in S} L_{jk}\xi_k$ and its covariance $\sum_{k \in S} L_{ik}L_{jk}$.
- `Papers.arxiv_2505_01019.truncation_tail_bounds_of_isTruncationAccurate`,
  `Papers.arxiv_2505_01019.truncation_tail_le_of_isTruncationAccurate`,
  `Papers.arxiv_2505_01019.normalizedModalEnergy`,
  `Papers.arxiv_2505_01019.realization_relative_variance_decay`: spectral truncation tail
  bound and $2 / N \to 0$ relative variance decay of normalized modal energy.

## Source correspondence

- `RDF_17_T.tex` (`arXiv:2505.01019v1`): Sections 2.3.1–2.3.5, 2.4.4, and Appendix C.

## Formalization Notes

- For the unit-disk orthogonality and Parseval identity (`RDF_17_T.tex:528, 594`), we include the
  area normalization factor $1 / \pi$ matching orthonormalized Zernike modes
  `Polynomial.zernikeDisk`.
- For Gaussian fourth moments (`RDF_17_T.tex:646–679`), we prove the exact fourth moment
  $\mathbb{E}[\xi_j^4] = 3$ and exact relative variance $\mathbb{E}[(E_N - 1)^2] = 2 / N$.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal

@[expose] public section

namespace Papers.arxiv_2505_01019

section ParsevalAndAdditivity

/-- **Unit-disk Parseval identity for truncated Zernike phase expansions**: for any finite set
$S \subset \mathbb{N} \times \mathbb{Z}$ of valid Zernike indices ($|m| \le n$ and
$2 \mid (n - |m|)$) and real coefficients $C$, the area-normalized mean-square phase over the unit
disk $B(0, 1) \subset \mathbb{R}^2$ equals $\sum_{j \in S} C_j^2$. -/
theorem truncatedZernikePhase_unitDisk_parseval (S : Finset (ℕ × ℤ))
    (hS : ∀ j ∈ S, j.2.natAbs ≤ j.1 ∧ (j.1 - j.2.natAbs) % 2 = 0)
    (C : ℕ × ℤ → ℝ) :
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      truncatedZernikePhase S C x ^ 2 = ∑ j ∈ S, C j ^ 2 := by
  rw [truncatedZernikePhase_def]
  exact Polynomial.integral_sq_sum_zernikeDisk_eq_sum_sq S hS C

/-- **Additive composition of Zernike phase expansions**: adding systematic and roughness
aberration coefficient vectors adds the corresponding truncated Zernike phase fields. -/
theorem truncatedZernikePhase_add (S : Finset (ℕ × ℤ)) (C_sys C_rough : ℕ × ℤ → ℝ) :
    truncatedZernikePhase S (C_sys + C_rough) =
      truncatedZernikePhase S C_sys + truncatedZernikePhase S C_rough := by
  ext x
  simp only [truncatedZernikePhase_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma differentiable_zernikeDisk (n : ℕ) (m : ℤ) :
    Differentiable ℝ (Polynomial.zernikeDisk n m) := by
  by_cases h : m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0
  · have heq : Polynomial.zernikeDisk n m = fun x ↦ Polynomial.zernikeNormConst n m *
        (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)).eval
          (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) *
        (if 0 ≤ m then (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).re)
         else (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).im)) := by
      ext x
      exact Polynomial.zernikeDisk_eq_complex h.1 h.2 x
    rw [heq]
    have hx0 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiable
    have hx1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiable
    have hpoly : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)).eval
          (2 * (x 0 ^ 2 + x 1 ^ 2) - 1)) :=
      (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)).differentiable.comp
        (((hx0.pow 2).add (hx1.pow 2)).const_mul 2 |>.sub_const 1)
    have hz : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨x 0, x 1⟩ : ℂ)) := by
      have hz_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨x 0, x 1⟩ : ℂ)) =
          fun x ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
        ext x
        apply Complex.ext <;> simp
      rw [hz_eq]
      exact (Complex.ofRealCLM.differentiable.comp hx0).add
        ((Complex.ofRealCLM.differentiable.comp hx1).mul_const Complex.I)
    have hang : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        if 0 ≤ m then (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).re)
        else (((⟨x 0, x 1⟩ : ℂ) ^ m.natAbs).im)) := by
      split_ifs
      · exact Complex.reCLM.differentiable.comp (hz.pow m.natAbs)
      · exact Complex.imCLM.differentiable.comp (hz.pow m.natAbs)
    exact (hpoly.const_mul (Polynomial.zernikeNormConst n m)).mul hang
  · have heq : Polynomial.zernikeDisk n m = fun _ ↦ 0 := by
      ext x
      exact Polynomial.zernikeDisk_of_not h x
    rw [heq]
    exact differentiable_const 0

private lemma differentiable_truncatedZernikePhase (S : Finset (ℕ × ℤ)) (C : ℕ × ℤ → ℝ) :
    Differentiable ℝ (truncatedZernikePhase S C) := by
  rw [truncatedZernikePhase_def]
  exact Differentiable.fun_sum fun j _ ↦
    (differentiable_zernikeDisk j.1 j.2).const_mul (C j)

private lemma gradient_add_at {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    gradient (f + g) r = gradient f r + gradient g r := by
  simp only [gradient, fderiv_add hf hg, map_add]

/-- **Additive composition of ray deflections**: the paraxial ray deflection induced by the sum
of systematic and roughness Zernike aberration coefficients equals the sum of the respective ray
deflections. -/
theorem rayDeflection_truncatedZernikePhase_add (lam : ℝ) (S : Finset (ℕ × ℤ))
    (C_sys C_rough : ℕ × ℤ → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    rayDeflection lam (truncatedZernikePhase S (C_sys + C_rough)) r =
      rayDeflection lam (truncatedZernikePhase S C_sys) r +
        rayDeflection lam (truncatedZernikePhase S C_rough) r := by
  rw [truncatedZernikePhase_add]
  simp only [rayDeflection_apply]
  rw [gradient_add_at (differentiable_truncatedZernikePhase S C_sys r)
    (differentiable_truncatedZernikePhase S C_rough r), smul_add]

end ParsevalAndAdditivity

section GaussianCoefficients

/-- Stochastic Zernike aberration coefficient $C_j(s) = \sqrt{\omega_j}\,\xi_j(s)$ generated
from spectral weight $\omega_j \ge 0$ and standard normal variable $\xi_j$. -/
noncomputable def gaussianAberrationCoeff {Ω ι : Type*} (ω : ι → ℝ) (ξ : ι → Ω → ℝ)
    (j : ι) (s : Ω) : ℝ :=
  Real.sqrt (ω j) * ξ j s

/-- Definitional expansion of `gaussianAberrationCoeff`. -/
theorem gaussianAberrationCoeff_def {Ω ι : Type*} (ω : ι → ℝ) (ξ : ι → Ω → ℝ) (j : ι) :
    gaussianAberrationCoeff ω ξ j = fun s ↦ Real.sqrt (ω j) * ξ j s :=
  rfl

/-- Pointwise evaluation of `gaussianAberrationCoeff`. -/
@[simp] theorem gaussianAberrationCoeff_apply {Ω ι : Type*} (ω : ι → ℝ) (ξ : ι → Ω → ℝ)
    (j : ι) (s : Ω) :
    gaussianAberrationCoeff ω ξ j s = Real.sqrt (ω j) * ξ j s :=
  rfl

/-- **Gaussian law of aberration coefficients**: if $\xi_j \sim \mathcal{N}(0, 1)$ and
$\omega_j \ge 0$, then $C_j = \sqrt{\omega_j}\,\xi_j \sim \mathcal{N}(0, \omega_j)$. -/
theorem hasLaw_gaussianAberrationCoeff {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ω : ι → ℝ} {ξ : ι → Ω → ℝ} {j : ι}
    (hω : 0 ≤ ω j) (hξ : HasLaw (ξ j) (gaussianReal 0 1) P) :
    HasLaw (gaussianAberrationCoeff ω ξ j) (gaussianReal 0 ⟨ω j, hω⟩) P := by
  have h := gaussianReal_const_mul hξ (Real.sqrt (ω j))
  rw [mul_zero] at h
  have hv : NNReal.mk (Real.sqrt (ω j) ^ 2) (sq_nonneg _) * 1 = ⟨ω j, hω⟩ := by
    apply NNReal.eq
    change Real.sqrt (ω j) ^ 2 * 1 = ω j
    rw [mul_one, Real.sq_sqrt hω]
  rw [hv] at h
  exact h.congr (Filter.Eventually.of_forall fun s ↦ rfl)

/-- **Zero mean of Gaussian aberration coefficients**: $\mathbb{E}[C_j] = 0$. -/
theorem integral_gaussianAberrationCoeff_eq_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ω : ι → ℝ} {ξ : ι → Ω → ℝ} {j : ι}
    (hω : 0 ≤ ω j) (hξ : HasLaw (ξ j) (gaussianReal 0 1) P) :
    ∫ s, gaussianAberrationCoeff ω ξ j s ∂P = 0 := by
  have hC := hasLaw_gaussianAberrationCoeff hω hξ
  rw [hC.integral_eq]
  exact integral_id_gaussianReal

/-- **Mean-square energy of Gaussian aberration coefficients**: $\mathbb{E}[C_j^2] = \omega_j$. -/
theorem integral_sq_gaussianAberrationCoeff {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ω : ι → ℝ} {ξ : ι → Ω → ℝ} {j : ι}
    (hω : 0 ≤ ω j) (hξ : HasLaw (ξ j) (gaussianReal 0 1) P) :
    ∫ s, gaussianAberrationCoeff ω ξ j s ^ 2 ∂P = ω j := by
  have hC := hasLaw_gaussianAberrationCoeff hω hξ
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hmem : MemLp (gaussianAberrationCoeff ω ξ j) 2 P :=
    hC.memLp (memLp_id_gaussianReal 2)
  have hvar : variance (gaussianAberrationCoeff ω ξ j) P = ω j := by
    rw [hC.variance_eq]
    have hv := @variance_id_gaussianReal 0 ⟨ω j, hω⟩
    exact hv
  have hsub := variance_eq_sub hmem
  simp only [Pi.pow_apply] at hsub
  rw [hvar, integral_gaussianAberrationCoeff_eq_zero hω hξ] at hsub
  change ω j = ∫ s, gaussianAberrationCoeff ω ξ j s ^ 2 ∂P - 0 ^ 2 at hsub
  linarith

/-- **Pairwise covariance of independent Gaussian aberration coefficients**:
$\mathbb{E}[C_i C_j] = \delta_{ij}\,\omega_j$. -/
theorem integral_mul_gaussianAberrationCoeff {Ω ι : Type*} [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ω : ι → ℝ} {ξ : ι → Ω → ℝ} {i j : ι}
    (hω : ∀ k, 0 ≤ ω k)
    (hξ : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P)
    (hind : iIndepFun ξ P) :
    ∫ s, gaussianAberrationCoeff ω ξ i s * gaussianAberrationCoeff ω ξ j s ∂P =
      if i = j then ω j else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp_rw [← sq]
    simp only [↓reduceIte]
    exact integral_sq_gaussianAberrationCoeff (hω i) (hξ i)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hCi := hasLaw_gaussianAberrationCoeff (hω i) (hξ i)
    have hCj := hasLaw_gaussianAberrationCoeff (hω j) (hξ j)
    have hind_ij : IndepFun (gaussianAberrationCoeff ω ξ i) (gaussianAberrationCoeff ω ξ j) P := by
      have hbase := hind.indepFun hij
      exact hbase.comp (measurable_const_mul (Real.sqrt (ω i)))
        (measurable_const_mul (Real.sqrt (ω j)))
    change P[gaussianAberrationCoeff ω ξ i * gaussianAberrationCoeff ω ξ j] = 0
    rw [hind_ij.integral_mul_eq_mul_integral hCi.aemeasurable.aestronglyMeasurable
      hCj.aemeasurable.aestronglyMeasurable]
    change (∫ s, gaussianAberrationCoeff ω ξ i s ∂P) *
      (∫ s, gaussianAberrationCoeff ω ξ j s ∂P) = 0
    rw [integral_gaussianAberrationCoeff_eq_zero (hω i) (hξ i), zero_mul]

/-- **Expected unit-disk phase variance**: the ensemble expectation of the spatial mean-square
truncated Zernike phase over the unit disk equals the sum of modal spectral weights
$\sum_{j \in S} \omega_j$. -/
theorem expected_unitDisk_variance_truncatedZernikePhase {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ω : ℕ × ℤ → ℝ} {ξ : ℕ × ℤ → Ω → ℝ} (S : Finset (ℕ × ℤ))
    (hS : ∀ j ∈ S, j.2.natAbs ≤ j.1 ∧ (j.1 - j.2.natAbs) % 2 = 0)
    (hω : ∀ j ∈ S, 0 ≤ ω j)
    (hξ : ∀ j ∈ S, HasLaw (ξ j) (gaussianReal 0 1) P) :
    ∫ s, ((1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      truncatedZernikePhase S (fun j ↦ gaussianAberrationCoeff ω ξ j s) x ^ 2) ∂P =
      ∑ j ∈ S, ω j := by
  have hpt : (fun s ↦ (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      truncatedZernikePhase S (fun j ↦ gaussianAberrationCoeff ω ξ j s) x ^ 2) =
      fun s ↦ ∑ j ∈ S, gaussianAberrationCoeff ω ξ j s ^ 2 := by
    ext s
    exact truncatedZernikePhase_unitDisk_parseval S hS _
  rw [hpt, integral_finsetSum S]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact integral_sq_gaussianAberrationCoeff (hω j hj) (hξ j hj)
  · intro j hj
    have hmem : MemLp (gaussianAberrationCoeff ω ξ j) 2 P :=
      (hasLaw_gaussianAberrationCoeff (hω j hj) (hξ j hj)).memLp (memLp_id_gaussianReal 2)
    exact hmem.integrable_sq

/-- Correlated Cholesky aberration coefficient $C_j(s) = \sum_{k \in S} L_{jk}\,\xi_k(s)$ for
anisotropic power spectral densities. -/
def choleskyCoeff {Ω ι : Type*} (L : ι → ι → ℝ) (ξ : ι → Ω → ℝ) (S : Finset ι)
    (j : ι) (s : Ω) : ℝ :=
  ∑ k ∈ S, L j k * ξ k s

/-- Definitional expansion of `choleskyCoeff`. -/
theorem choleskyCoeff_def {Ω ι : Type*} (L : ι → ι → ℝ) (ξ : ι → Ω → ℝ) (S : Finset ι)
    (j : ι) :
    choleskyCoeff L ξ S j = fun s ↦ ∑ k ∈ S, L j k * ξ k s :=
  rfl

/-- Pointwise evaluation of `choleskyCoeff`. -/
@[simp] theorem choleskyCoeff_apply {Ω ι : Type*} (L : ι → ι → ℝ) (ξ : ι → Ω → ℝ) (S : Finset ι)
    (j : ι) (s : Ω) :
    choleskyCoeff L ξ S j s = ∑ k ∈ S, L j k * ξ k s :=
  rfl

private lemma integral_stdNormal_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ s, X s ∂P = 0 := by
  rw [hX.integral_eq, integral_id_gaussianReal]

private lemma integral_stdNormal_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ s, X s ^ 2 ∂P = 1 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmem : MemLp X 2 P := hX.memLp (memLp_id_gaussianReal 2)
  have hvar : variance X P = 1 := by
    rw [hX.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hsub := variance_eq_sub hmem
  simp only [Pi.pow_apply] at hsub
  rw [hvar, integral_stdNormal_eq_zero hX] at hsub
  change 1 = ∫ s, X s ^ 2 ∂P - 0 ^ 2 at hsub
  linarith

private lemma integrable_stdNormal_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    Integrable (fun s ↦ X s * Y s) P := by
  have hsqX : Integrable (fun s ↦ X s ^ 2) P := (hX.memLp (memLp_id_gaussianReal 2)).integrable_sq
  have hsqY : Integrable (fun s ↦ Y s ^ 2) P := (hY.memLp (memLp_id_gaussianReal 2)).integrable_sq
  refine (hsqX.add hsqY).mono'
    (hX.aemeasurable.aestronglyMeasurable.mul hY.aemeasurable.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun s ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  change |X s| * |Y s| ≤ X s ^ 2 + Y s ^ 2
  nlinarith [sq_abs (X s), sq_abs (Y s), sq_nonneg (|X s| - |Y s|)]

private lemma integral_stdNormal_mul {Ω ι : Type*} [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : ι → Ω → ℝ} {k l : ι}
    (hk : HasLaw (ξ k) (gaussianReal 0 1) P) (hl : HasLaw (ξ l) (gaussianReal 0 1) P)
    (hind : iIndepFun ξ P) :
    ∫ s, ξ k s * ξ l s ∂P = if k = l then 1 else 0 := by
  rcases eq_or_ne k l with rfl | hkl
  · simp_rw [← sq]
    simp only [↓reduceIte]
    exact integral_stdNormal_sq hk
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl]
    have hind_kl := hind.indepFun hkl
    change P[ξ k * ξ l] = 0
    rw [hind_kl.integral_mul_eq_mul_integral hk.aemeasurable.aestronglyMeasurable
      hl.aemeasurable.aestronglyMeasurable]
    change (∫ s, ξ k s ∂P) * (∫ s, ξ l s ∂P) = 0
    rw [integral_stdNormal_eq_zero hk, zero_mul]

/-- **Zero mean of Cholesky-correlated aberration coefficients**: $\mathbb{E}[C_j] = 0$. -/
theorem integral_choleskyCoeff_eq_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (L : ι → ι → ℝ) {ξ : ι → Ω → ℝ} (S : Finset ι) (j : ι)
    (hξ : ∀ k ∈ S, HasLaw (ξ k) (gaussianReal 0 1) P) :
    ∫ s, choleskyCoeff L ξ S j s ∂P = 0 := by
  simp_rw [choleskyCoeff_apply]
  rw [integral_finsetSum S fun k hk ↦
    ((hξ k hk).integrable ((memLp_id_gaussianReal 1).integrable (by simp))).const_mul (L j k)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [integral_const_mul, integral_stdNormal_eq_zero (hξ k hk), mul_zero]

/-- **Covariance matrix of Cholesky-correlated aberration coefficients**:
$\mathbb{E}[C_i C_j] = \sum_{k \in S} L_{ik} L_{jk} = (L L^{\mathsf{T}})_{ij}$. -/
theorem integral_mul_choleskyCoeff {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (L : ι → ι → ℝ) {ξ : ι → Ω → ℝ} (S : Finset ι) (i j : ι)
    (hξ : ∀ k ∈ S, HasLaw (ξ k) (gaussianReal 0 1) P)
    (hind : iIndepFun ξ P) :
    ∫ s, choleskyCoeff L ξ S i s * choleskyCoeff L ξ S j s ∂P =
      ∑ k ∈ S, L i k * L j k := by
  classical
  have hexp : (fun s ↦ choleskyCoeff L ξ S i s * choleskyCoeff L ξ S j s) =
      fun s ↦ ∑ k ∈ S, ∑ l ∈ S, (L i k * L j l) * (ξ k s * ξ l s) := by
    ext s
    simp only [choleskyCoeff_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexp, integral_finsetSum S fun k hk ↦ integrable_finsetSum S fun l hl ↦
    (integrable_stdNormal_mul (hξ k hk) (hξ l hl)).const_mul (L i k * L j l)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum S fun l hl ↦
    (integrable_stdNormal_mul (hξ k hk) (hξ l hl)).const_mul (L i k * L j l)]
  have hinner : ∑ l ∈ S, ∫ s, (L i k * L j l) * (ξ k s * ξ l s) ∂P =
      ∑ l ∈ S, (L i k * L j l) * (if k = l then 1 else 0) :=
    Finset.sum_congr rfl fun l hl ↦ by
      rw [integral_const_mul]
      exact congrArg ((L i k * L j l) * ·) (integral_stdNormal_mul (hξ k hk) (hξ l hl) hind)
  rw [hinner, Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    simp [Ne.symm hlk]
  · intro hnk
    exact absurd hk hnk

end GaussianCoefficients

section TruncationAndConcentration

/-- **Two-sided spectral truncation tail bound**: when modal weights $\omega_j \ge 0$ sum to
$\sigma^2$ and $S$ captures at least $(1 - \epsilon)\sigma^2$ of the variance, the uncaptured tail
variance satisfies $0 \le \sigma^2 - \sum_{j \in S} \omega_j \le \epsilon\sigma^2$. -/
theorem truncation_tail_bounds_of_isTruncationAccurate {ι : Type*} {ω : ι → ℝ}
    {S : Finset ι} {σsq eps : ℝ} (hsum : Summable ω) (hω : ∀ j, 0 ≤ ω j)
    (htot : ∑' j, ω j = σsq) (hacc : IsTruncationAccurate ω S σsq eps) :
    0 ≤ σsq - ∑ j ∈ S, ω j ∧ σsq - ∑ j ∈ S, ω j ≤ eps * σsq := by
  have hle : ∑ j ∈ S, ω j ≤ σsq := htot ▸ hsum.sum_le_tsum S (fun j _ ↦ hω j)
  rw [isTruncationAccurate_iff] at hacc
  exact ⟨by linarith, by linarith⟩

/-- **Upper bound on uncaptured spectral variance**: under `IsTruncationAccurate ω S σsq eps`,
the remaining variance satisfies $\sigma^2 - \sum_{j \in S} \omega_j \le \epsilon\sigma^2$. -/
theorem truncation_tail_le_of_isTruncationAccurate {ι : Type*} {ω : ι → ℝ}
    {S : Finset ι} {σsq eps : ℝ} (hacc : IsTruncationAccurate ω S σsq eps) :
    σsq - ∑ j ∈ S, ω j ≤ eps * σsq := by
  rw [isTruncationAccurate_iff] at hacc
  linarith

private lemma iteratedDeriv_four_exp_half_sq_zero :
    iteratedDeriv 4 (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) 0 = 3 := by
  let f₀ : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2 / 2)
  let f₁ : ℝ → ℝ := fun t ↦ t * Real.exp (t ^ 2 / 2)
  let f₂ : ℝ → ℝ := fun t ↦ (t ^ 2 + 1) * Real.exp (t ^ 2 / 2)
  let f₃ : ℝ → ℝ := fun t ↦ (t ^ 3 + 3 * t) * Real.exp (t ^ 2 / 2)
  let f₄ : ℝ → ℝ := fun t ↦ (t ^ 4 + 6 * t ^ 2 + 3) * Real.exp (t ^ 2 / 2)
  have hd0 : ∀ t : ℝ, HasDerivAt f₀ (f₁ t) t := fun t ↦ by
    convert (((hasDerivAt_pow 2 t).div_const 2).exp) using 1
    dsimp only [f₁]
    ring
  have hd1 : ∀ t : ℝ, HasDerivAt f₁ (f₂ t) t := fun t ↦ by
    convert ((hasDerivAt_id' t).mul (hd0 t)) using 1
    dsimp only [f₀, f₁, f₂]
    ring
  have hd2 : ∀ t : ℝ, HasDerivAt f₂ (f₃ t) t := fun t ↦ by
    convert (((hasDerivAt_pow 2 t).add_const 1).mul (hd0 t)) using 1
    dsimp only [f₀, f₁, f₂, f₃]
    ring
  have hd3 : ∀ t : ℝ, HasDerivAt f₃ (f₄ t) t := fun t ↦ by
    convert ((((hasDerivAt_pow 3 t).fun_add ((hasDerivAt_id' t).const_mul 3))).mul (hd0 t)) using 1
    dsimp only [f₀, f₁, f₃, f₄]
    ring
  have h01 : deriv f₀ = f₁ := funext fun t ↦ (hd0 t).deriv
  have h12 : deriv f₁ = f₂ := funext fun t ↦ (hd1 t).deriv
  have h23 : deriv f₂ = f₃ := funext fun t ↦ (hd2 t).deriv
  have h34 : deriv f₃ = f₄ := funext fun t ↦ (hd3 t).deriv
  change iteratedDeriv 4 f₀ 0 = 3
  rw [iteratedDeriv_succ', h01, iteratedDeriv_succ', h12, iteratedDeriv_succ', h23,
    iteratedDeriv_one, h34]
  simp [f₄]

private lemma integral_pow_four_stdNormal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ s, X s ^ 4 ∂P = 3 := by
  have hint_set : integrableExpSet X P = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact hX.integrable_fun_comp (integrable_exp_mul_gaussianReal t)
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X P) := by
    rw [hint_set]
    simp
  have hmgf : mgf X P = fun t : ℝ ↦ Real.exp (t ^ 2 / 2) := by
    ext t
    rw [mgf_gaussianReal hX t]
    simp
  have hm := iteratedDeriv_mgf_zero h0 4
  rw [hmgf, iteratedDeriv_four_exp_half_sq_zero] at hm
  exact hm.symm

private lemma integrable_pow_four_stdNormal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    Integrable (fun s ↦ X s ^ 4) P := by
  have h4 := (hX.memLp (memLp_id_gaussianReal 4)).integrable_norm_pow (by simp)
  refine h4.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]

private lemma integral_sq_mul_sq_stdNormal {Ω ι : Type*} [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : ι → Ω → ℝ} {i j : ι}
    (hi : HasLaw (ξ i) (gaussianReal 0 1) P) (hj : HasLaw (ξ j) (gaussianReal 0 1) P)
    (hind : iIndepFun ξ P) :
    ∫ s, ξ i s ^ 2 * ξ j s ^ 2 ∂P = if i = j then 3 else 1 := by
  rcases eq_or_ne i j with rfl | hij
  · simp_rw [← pow_add]
    simp only [↓reduceIte]
    exact integral_pow_four_stdNormal hi
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hP : IsProbabilityMeasure P := hi.isProbabilityMeasure
    have hind_sq : IndepFun (fun s ↦ ξ i s ^ 2) (fun s ↦ ξ j s ^ 2) P :=
      (hind.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hint_i : AEStronglyMeasurable (fun s ↦ ξ i s ^ 2) P :=
      (hi.memLp (memLp_id_gaussianReal 2)).integrable_sq.aestronglyMeasurable
    have hint_j : AEStronglyMeasurable (fun s ↦ ξ j s ^ 2) P :=
      (hj.memLp (memLp_id_gaussianReal 2)).integrable_sq.aestronglyMeasurable
    change P[(fun s ↦ ξ i s ^ 2) * (fun s ↦ ξ j s ^ 2)] = 1
    rw [hind_sq.integral_mul_eq_mul_integral hint_i hint_j]
    change (∫ s, ξ i s ^ 2 ∂P) * (∫ s, ξ j s ^ 2 ∂P) = 1
    rw [integral_stdNormal_sq hi, integral_stdNormal_sq hj, mul_one]

/-- Normalized modal energy $E_N(s) = \frac{1}{|S|} \sum_{j \in S} \xi_j(s)^2$ for a finite mode
set $S$. -/
noncomputable def normalizedModalEnergy {Ω ι : Type*} (ξ : ι → Ω → ℝ) (S : Finset ι)
    (s : Ω) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ j ∈ S, ξ j s ^ 2

/-- Definitional expansion of `normalizedModalEnergy`. -/
theorem normalizedModalEnergy_def {Ω ι : Type*} (ξ : ι → Ω → ℝ) (S : Finset ι) :
    normalizedModalEnergy ξ S = fun s ↦ (1 / (S.card : ℝ)) * ∑ j ∈ S, ξ j s ^ 2 :=
  rfl

/-- Pointwise evaluation of `normalizedModalEnergy`. -/
@[simp] theorem normalizedModalEnergy_apply {Ω ι : Type*} (ξ : ι → Ω → ℝ) (S : Finset ι)
    (s : Ω) :
    normalizedModalEnergy ξ S s = (1 / (S.card : ℝ)) * ∑ j ∈ S, ξ j s ^ 2 :=
  rfl

/-- **Realization concentration and relative variance decay**: for a non-empty set $S$ of
$N = |S| \ge 1$ independent standard normal modes with uniform spectral weight $w > 0$, the
normalized modal energy $E_N(s) = \frac{\sum_{j \in S} C_j(s)^2}{N w} =
\frac{1}{N} \sum_{j \in S} \xi_j(s)^2$ satisfies $\mathbb{E}[E_N] = 1$ and
$\mathbb{E}[(E_N - 1)^2] = \frac{2}{N} \to 0$ as $N \to \infty$. -/
theorem realization_relative_variance_decay {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} (S : Finset ι)
    (hS : S.Nonempty) (hξ : ∀ j ∈ S, HasLaw (ξ j) (gaussianReal 0 1) P)
    (hind : iIndepFun ξ P) :
    (∀ {w : ℝ}, 0 < w → ∀ s,
      (∑ j ∈ S, gaussianAberrationCoeff (fun _ ↦ w) ξ j s ^ 2) / ((S.card : ℝ) * w) =
        normalizedModalEnergy ξ S s) ∧
    (∫ s, normalizedModalEnergy ξ S s ∂P = 1) ∧
    (∫ s, (normalizedModalEnergy ξ S s - 1) ^ 2 ∂P = 2 / (S.card : ℝ)) ∧
    Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  classical
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hint_sq : ∀ j ∈ S, Integrable (fun s ↦ ξ j s ^ 2) P := fun j hj ↦
    (hξ j hj).memLp (memLp_id_gaussianReal 2) |>.integrable_sq
  have hint_prod : ∀ i ∈ S, ∀ j ∈ S, Integrable (fun s ↦ ξ i s ^ 2 * ξ j s ^ 2) P := by
    intro i hi j hj
    refine ((integrable_pow_four_stdNormal (hξ i hi)).add
      (integrable_pow_four_stdNormal (hξ j hj))).mono' ?_ ?_
    · exact ((hint_sq i hi).aestronglyMeasurable.mul (hint_sq j hj).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      change ‖ξ i s ^ 2 * ξ j s ^ 2‖ ≤ ξ i s ^ 4 + ξ j s ^ 4
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith [sq_nonneg (ξ i s ^ 2 - ξ j s ^ 2)]
  have hmean : ∫ s, normalizedModalEnergy ξ S s ∂P = 1 := by
    simp_rw [normalizedModalEnergy_apply]
    rw [integral_const_mul, integral_finsetSum S hint_sq]
    have hsum : ∑ j ∈ S, ∫ s, ξ j s ^ 2 ∂P = (S.card : ℝ) := by
      rw [Finset.sum_congr rfl fun j hj ↦ integral_stdNormal_sq (hξ j hj)]
      simp
    rw [hsum, one_div_mul_cancel hcard_ne]
  have hsum_sq_int : ∫ s, (∑ j ∈ S, ξ j s ^ 2) ^ 2 ∂P =
      (S.card : ℝ) ^ 2 + 2 * (S.card : ℝ) := by
    have hexp : (fun s ↦ (∑ j ∈ S, ξ j s ^ 2) ^ 2) =
        fun s ↦ ∑ i ∈ S, ∑ j ∈ S, ξ i s ^ 2 * ξ j s ^ 2 := by
      ext s
      rw [sq, Finset.sum_mul_sum]
    rw [hexp, integral_finsetSum S fun i hi ↦ integrable_finsetSum S fun j hj ↦
      hint_prod i hi j hj]
    have hrow : ∀ i ∈ S, ∫ s, ∑ j ∈ S, ξ i s ^ 2 * ξ j s ^ 2 ∂P = (S.card : ℝ) + 2 := by
      intro i hi
      rw [integral_finsetSum S fun j hj ↦ hint_prod i hi j hj,
        Finset.sum_congr rfl fun j hj ↦ integral_sq_mul_sq_stdNormal (hξ i hi) (hξ j hj) hind]
      rw [← Finset.add_sum_erase S (fun j ↦ if i = j then (3 : ℝ) else 1) hi,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr
          (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj)),
        Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul, mul_one,
        Nat.cast_sub hS.card_pos, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
    ring
  have hvar : ∫ s, (normalizedModalEnergy ξ S s - 1) ^ 2 ∂P = 2 / (S.card : ℝ) := by
    have hint_sum : Integrable (fun s ↦ ∑ j ∈ S, ξ j s ^ 2) P :=
      integrable_finsetSum S hint_sq
    have hint_sum_sq : Integrable (fun s ↦ (∑ j ∈ S, ξ j s ^ 2) ^ 2) P := by
      have hexp : (fun s ↦ (∑ j ∈ S, ξ j s ^ 2) ^ 2) =
          fun s ↦ ∑ i ∈ S, ∑ j ∈ S, ξ i s ^ 2 * ξ j s ^ 2 := by
        ext s
        rw [sq, Finset.sum_mul_sum]
      rw [hexp]
      exact integrable_finsetSum S fun i hi ↦ integrable_finsetSum S fun j hj ↦
        hint_prod i hi j hj
    have hint_E : Integrable (normalizedModalEnergy ξ S) P :=
      hint_sum.const_mul (1 / (S.card : ℝ))
    have hint_E2 : Integrable (fun s ↦ normalizedModalEnergy ξ S s ^ 2) P := by
      have heq : (fun s ↦ normalizedModalEnergy ξ S s ^ 2) =
          fun s ↦ (1 / (S.card : ℝ)) ^ 2 * (∑ j ∈ S, ξ j s ^ 2) ^ 2 := by
        ext s
        simp [normalizedModalEnergy_apply, mul_pow]
      rw [heq]
      exact hint_sum_sq.const_mul ((1 / (S.card : ℝ)) ^ 2)
    have hE2 : ∫ s, normalizedModalEnergy ξ S s ^ 2 ∂P =
        1 + 2 / (S.card : ℝ) := by
      have heq : (fun s ↦ normalizedModalEnergy ξ S s ^ 2) =
          fun s ↦ (1 / (S.card : ℝ)) ^ 2 * (∑ j ∈ S, ξ j s ^ 2) ^ 2 := by
        ext s
        simp [normalizedModalEnergy_apply, mul_pow]
      rw [heq, integral_const_mul, hsum_sq_int]
      field_simp [hcard_ne]
    have hdiff : ∫ s, (normalizedModalEnergy ξ S s - 1) ^ 2 ∂P =
        ∫ s, (normalizedModalEnergy ξ S s ^ 2 - 2 * normalizedModalEnergy ξ S s) +
          (1 : ℝ) ∂P := by
      congr 1
      ext s
      ring
    have hint_lin := integral_add (hint_E2.sub (hint_E.const_mul 2)) (integrable_const (1 : ℝ))
    have hint_sub := integral_sub hint_E2 (hint_E.const_mul 2)
    change ∫ s, (normalizedModalEnergy ξ S s ^ 2 - 2 * normalizedModalEnergy ξ S s) +
        (1 : ℝ) ∂P = (∫ s, normalizedModalEnergy ξ S s ^ 2 - 2 * normalizedModalEnergy ξ S s ∂P) +
        ∫ _ : Ω, (1 : ℝ) ∂P at hint_lin
    change ∫ s, normalizedModalEnergy ξ S s ^ 2 - 2 * normalizedModalEnergy ξ S s ∂P =
        (∫ s, normalizedModalEnergy ξ S s ^ 2 ∂P) -
        ∫ s, 2 * normalizedModalEnergy ξ S s ∂P at hint_sub
    rw [hdiff, hint_lin, hint_sub, integral_const_mul, hE2, hmean]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  refine ⟨?_, hmean, hvar, tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop⟩
  intro w hw s
  simp only [gaussianAberrationCoeff_apply, normalizedModalEnergy_apply, mul_pow,
    Real.sq_sqrt hw.le, ← Finset.mul_sum]
  field_simp [hcard_ne, hw.ne']

end TruncationAndConcentration

end Papers.arxiv_2505_01019
