module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_11280.Defs
public import Papers.arxiv_2501_11280.Regularizers

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# General Regularization Scaling, Analyticity, and Prior Moment Symmetries

Formalizes Eq. (17), prior scaling laws, boundary asymptotics ($\lambda \to +\infty$ and
$\lambda \to 0^+$), real-analyticity of $Z(\lambda)$ on $(0, \infty)$, and Lemma 1
(`\label{lemma: p(w) moment}`, Appendix F) of Yoshida and Watanabe
(`main.tex`).

## Main declarations

- `Papers.arxiv_2501_11280.marginalLikelihood_eq_priorDensity_one_integral`,
  `Papers.arxiv_2501_11280.iidGaussianLikelihood_mul_priorDensity_scaling`: Eq. (17)
  (`\label{eq: monte carlo integration}`) and Appendix E scaling representation of $Z(\lambda)$ via
  the base prior $p_0(w) = p(w \mid 1)$.
- `Papers.arxiv_2501_11280.IsHomogeneousReg.nonneg_ae`: almost-everywhere nonnegativity of any
  `IsHomogeneousReg` regularizer.
- `Papers.arxiv_2501_11280.tendsto_marginalLikelihood_atTop`,
  `Papers.arxiv_2501_11280.tendsto_marginalLikelihood_zero_right`,
  `Papers.arxiv_2501_11280.analyticOnNhd_marginalLikelihood`,
  `Papers.arxiv_2501_11280.not_constOn_marginalLikelihood`: boundary limits as
  $\lambda \to +\infty$ and $\lambda \to 0^+$ ($\Phi \neq 0$), real-analyticity on $(0, \infty)$
  via holomorphic continuation on $\{z \in \mathbb{C} : \mathrm{Re}\, z > 0\}$, and non-constancy
  on open subintervals.
- `Papers.arxiv_2501_11280.priorSecondMoment_scaling`,
  `Papers.arxiv_2501_11280.lemma_prior_moments` (Lemma 1, `\label{lemma: p(w) moment}`,
  Appendix F), and instantiations `lemma_moments_ridge`, `lemma_moments_lasso`,
  `lemma_moments_groupLasso`.

## Source correspondence (`main.tex`)

- Eq. (17) (`\label{eq: monte carlo integration}`, lines 455–461):
  `marginalLikelihood_eq_priorDensity_one_integral`.
- Lemma 1 (`\label{lemma: p(w) moment}`, lines 424–444; Appendix F, lines 774–837):
  `lemma_prior_moments`, `lemma_moments_ridge`, `lemma_moments_lasso`, `lemma_moments_groupLasso`.

## Formalization notes

- Lemma 1 and Proposition 5 require finite second and third polynomial moments
  (`Integrable (‖w‖^2 * exp (-h w))` and `Integrable (‖w‖^3 * exp (-h w))`), and Proposition 5
  evaluates `σ_w^2` at `λ = 1` (`priorSecondMoment h 1 = sigSq • 1`) rather than an arbitrary
  `λ`-independent constant (since `priorSecondMoment h λ = λ^(-2/κ) • priorSecondMoment h 1`,
  cf. Eq. (15)).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11280

/-! ### Helper algebraic and analytic bounds -/

private lemma inner_toEuclideanLin_eq_transpose {n m : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    ⟪y, Matrix.toEuclideanLin Phi w⟫ = ⟪Matrix.toEuclideanLin Phiᵀ y, w⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_toEuclideanLin_le {n m : ℕ} (Phi : Matrix (Fin n) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanLin Phi w‖ ≤ ‖Phi‖ * ‖w‖ := by
  have hsq : ‖Matrix.toEuclideanLin Phi w‖ ^ 2 ≤ (‖Phi‖ * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, frobenius_norm_sq_eq_sum, PiLp.norm_sq_eq_of_L2,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Phi i j) (fun j ↦ w.ofLp j)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma toEuclideanLin_ne_zero_of_matrix_ne_zero {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : Phi ≠ 0) :
    Matrix.toEuclideanLin Phi ≠ 0 := by
  intro hzero; apply hPhi; ext i j
  let ej : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hev := congr_arg (fun f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦
    (f ej).ofLp i) hzero
  simpa [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply] using hev

private lemma pos_dims_of_matrix_ne_zero {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : Phi ≠ 0) : 0 < n ∧ 0 < m :=
  ⟨by by_contra hn; obtain rfl := Nat.eq_zero_of_not_pos hn; exact hPhi (Subsingleton.elim Phi 0),
   by by_contra hm; obtain rfl := Nat.eq_zero_of_not_pos hm; exact hPhi (Subsingleton.elim Phi 0)⟩

private lemma matrix_ne_zero_of_norm_lt {n m : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (h : ‖Matrix.toEuclideanLin Phiᵀ y‖ < ‖Phi‖) : Phi ≠ 0 := by
  intro hzero; rw [hzero, norm_zero] at h; exact (norm_nonneg _).not_gt h

private lemma matrix_ne_zero_of_norm_gt {n m : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (h : ‖Phi‖ < ‖Matrix.toEuclideanLin Phiᵀ y‖) : Phi ≠ 0 := by
  intro hzero
  have hT : Phiᵀ = 0 := by simp [hzero]
  rw [hT, map_zero, LinearMap.zero_apply, norm_zero] at h
  exact (norm_nonneg _).not_gt h

theorem integrable_priorDensity_mul_pow {m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h) {N : ℕ}
    (hN : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ N * Real.exp (-h w)) volume)
    {k : ℕ} (hk : k ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ k * priorDensity h lam w) volume := by
  have hmeas : AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ k * Real.exp (-h w)) volume :=
    ((continuous_norm.pow k).measurable.mul hh.measurable.neg.exp).aestronglyMeasurable
  have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ k * Real.exp (-h w)) volume :=
    (hh.integrable_exp_neg.add hN).mono' hmeas (Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [Pi.add_apply]
      rcases le_or_gt ‖w‖ 1 with hw | hw
      · have h1 : ‖w‖ ^ k * Real.exp (-h w) ≤ Real.exp (-h w) := by
          simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg w) hw)
            (Real.exp_pos _).le
        linarith [show (0 : ℝ) ≤ ‖w‖ ^ N * Real.exp (-h w) by positivity]
      · have h1 : ‖w‖ ^ k * Real.exp (-h w) ≤ ‖w‖ ^ N * Real.exp (-h w) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw.le hk) (Real.exp_pos _).le
        linarith [(Real.exp_pos (-h w)).le])
  set c : ℝ := lam ^ (1 / κ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  have hc_pow : |c| ^ κ = lam := by
    rw [abs_of_pos hc_pos, ← Real.rpow_mul hlam.le, one_div_mul_cancel hh.hom.kappa_pos.ne',
      Real.rpow_one]
  have hscaled : Integrable
      (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ k * Real.exp (-lam * h w)) volume := by
    refine ((hbase.comp_smul hc_pos.ne').const_mul (c ^ k)⁻¹).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow, hh.hom.map_smul, hc_pow,
      show -(lam * h w) = -lam * h w by ring]
    field_simp [hc_pos.ne']
  refine (hscaled.div_const (priorNormConst h lam)).congr (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [priorDensity_def, mul_div_assoc']

/-- Integrability of `‖w‖^3 * exp (-h w)` implies integrability of the `‖w‖^1` and `‖w‖^2`
moments of `exp (-h w)`. -/
theorem priorMoment_integrable_of_norm_pow_three {m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (hmom : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 3 * Real.exp (-h w)) volume) :
    Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ * Real.exp (-h w)) volume ∧
      Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 2 * Real.exp (-h w)) volume := by
  have hC : priorNormConst h 1 ≠ 0 := hh.priorNormConst_one_pos.ne'
  refine ⟨?_, ?_⟩
  · refine ((integrable_priorDensity_mul_pow hh hmom (by norm_num : 1 ≤ 3) one_pos).const_mul
        (priorNormConst h 1)).congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [pow_one, priorDensity_def, neg_mul, one_mul]; field_simp [hC]
  · refine ((integrable_priorDensity_mul_pow hh hmom (by norm_num : 2 ≤ 3) one_pos).const_mul
        (priorNormConst h 1)).congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [priorDensity_def, neg_mul, one_mul]; field_simp [hC]

/-! ### Eq. (17), scaling representations, and a.e. nonnegativity -/

/-- **Eq. (17)** (`\label{eq: monte carlo integration}`): change of variables
`w̃ = λ^(1/κ) * w` expresses the marginal likelihood `Z(λ)` as an expectation under the fixed
base prior `p₀(w) = p(w | 1)`. -/
theorem marginalLikelihood_eq_priorDensity_one_integral {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    marginalLikelihood y Phi h lam =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∫ w : EuclideanSpace ℝ (Fin m),
          priorDensity h 1 w *
            Real.exp (-(1 / 2 : ℝ) *
              ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖ ^ 2) := by
  have hκ : 0 < κ := hh.hom.kappa_pos
  set c : ℝ := lam ^ (1 / κ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  have hc_inv_eq : c⁻¹ = lam ^ (-(1 : ℝ) / κ) := by
    dsimp only [c]; rw [← Real.rpow_neg hlam.le]; congr 1; ring
  have hc_pow : c ^ κ = lam := by
    dsimp only [c]; rw [← Real.rpow_mul hlam.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
  have hcm : (c ^ m)⁻¹ = lam ^ (-(m : ℝ) / κ) := by
    rw [← Real.rpow_natCast c m, ← Real.rpow_neg hc_pos.le]
    dsimp only [c]; rw [← Real.rpow_mul hlam.le]; congr 1; ring
  have hvol := Measure.integral_comp_inv_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-mapLoss y Phi h lam w)) hc_pos.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hvol
  have heq : (fun u : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-mapLoss y Phi h lam (c⁻¹ • u))) =
      fun u : EuclideanSpace ℝ (Fin m) ↦
        Real.exp (-h u) *
          Real.exp (-(1 / 2 : ℝ) *
            ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi u‖ ^ 2) := by
    ext u
    have hc_inv : |c⁻¹| ^ κ = lam⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hc_pos), Real.inv_rpow hc_pos.le, hc_pow]
    rw [mapLoss_def, hh.hom.map_smul, hc_inv, map_smul, hc_inv_eq]
    rw [show -((1 / 2 : ℝ) * ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi u‖ ^ 2 +
        lam * (lam⁻¹ * h u)) =
        -h u + -(1 / 2 : ℝ) * ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi u‖ ^ 2 by
      field_simp [hlam.ne']; ring, Real.exp_add]
  rw [heq] at hvol
  rw [marginalLikelihood_eq_div_mul_integral_exp_neg_mapLoss,
    priorNormConst_eq_rpow_mul hh hlam]
  have hC1_ne : priorNormConst h 1 ≠ 0 := hh.priorNormConst_one_pos.ne'
  have hcm_ne : c ^ m ≠ 0 := pow_ne_zero m hc_pos.ne'
  have hlam_ne : lam ^ (-(m : ℝ) / κ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hint_eq : (∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-mapLoss y Phi h lam w)) =
      lam ^ (-(m : ℝ) / κ) * ∫ u : EuclideanSpace ℝ (Fin m),
        Real.exp (-h u) *
          Real.exp (-(1 / 2 : ℝ) *
            ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi u‖ ^ 2) := by
    calc
      (∫ w, Real.exp (-mapLoss y Phi h lam w))
          = (c ^ m)⁻¹ * (c ^ m * ∫ w, Real.exp (-mapLoss y Phi h lam w)) := by field_simp [hcm_ne]
      _ = _ := by rw [← hvol, hcm]
  have h_pull : (priorNormConst h 1)⁻¹ *
      (∫ u : EuclideanSpace ℝ (Fin m), Real.exp (-h u) *
        Real.exp (-(1 / 2 : ℝ) *
          ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi u‖ ^ 2)) =
      ∫ u : EuclideanSpace ℝ (Fin m), priorDensity h 1 u *
        Real.exp (-(1 / 2 : ℝ) *
          ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi u‖ ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [priorDensity_def, show -(1 : ℝ) * h u = -h u by ring]; ring
  rw [hint_eq, ← h_pull]
  field_simp [hC1_ne, hlam_ne]

/-- Appendix E scaled representation (`main.tex:744-745`): factoring `exp (-‖y‖_2^2 / 2)` out of
Eq. (17). -/
theorem iidGaussianLikelihood_mul_priorDensity_scaling {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    marginalLikelihood y Phi h lam =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
        ∫ w : EuclideanSpace ℝ (Fin m),
          priorDensity h 1 w *
            Real.exp (lam ^ (-(1 : ℝ) / κ) * ⟪y, Matrix.toEuclideanLin Phi w⟫ -
              (1 / 2 : ℝ) * lam ^ (-(2 : ℝ) / κ) * ‖Matrix.toEuclideanLin Phi w‖ ^ 2) := by
  rw [marginalLikelihood_eq_priorDensity_one_integral hh y Phi hlam]
  have hrpow2 : (lam ^ (-(1 : ℝ) / κ)) ^ 2 = lam ^ (-(2 : ℝ) / κ) := by
    rw [← Real.rpow_natCast (lam ^ (-(1 : ℝ) / κ)) 2, ← Real.rpow_mul hlam.le]; congr 1; ring
  have heq : (fun w : EuclideanSpace ℝ (Fin m) ↦
      priorDensity h 1 w *
        Real.exp (-(1 / 2 : ℝ) *
          ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖ ^ 2)) =
      fun w : EuclideanSpace ℝ (Fin m) ↦
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
          (priorDensity h 1 w *
            Real.exp (lam ^ (-(1 : ℝ) / κ) * ⟪y, Matrix.toEuclideanLin Phi w⟫ -
              (1 / 2 : ℝ) * lam ^ (-(2 : ℝ) / κ) * ‖Matrix.toEuclideanLin Phi w‖ ^ 2)) := by
    ext w
    rw [norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _), mul_pow, hrpow2]
    rw [show -(1 / 2 : ℝ) *
        (‖y‖ ^ 2 - 2 * (lam ^ (-(1 : ℝ) / κ) * ⟪y, Matrix.toEuclideanLin Phi w⟫) +
          lam ^ (-(2 : ℝ) / κ) * ‖Matrix.toEuclideanLin Phi w‖ ^ 2) =
        -(1 / 2 : ℝ) * ‖y‖ ^ 2 +
          (lam ^ (-(1 : ℝ) / κ) * ⟪y, Matrix.toEuclideanLin Phi w⟫ -
            (1 / 2 : ℝ) * lam ^ (-(2 : ℝ) / κ) * ‖Matrix.toEuclideanLin Phi w‖ ^ 2) by ring,
      Real.exp_add]
    ring
  rw [heq, MeasureTheory.integral_const_mul]
  ring

/-- Every `IsHomogeneousReg` regularizer is almost everywhere nonnegative on
`EuclideanSpace ℝ (Fin m)`. -/
theorem IsHomogeneousReg.nonneg_ae {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsHomogeneousReg κ h) :
    ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), 0 ≤ h w := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Filter.Eventually.of_forall fun w ↦ by rw [Subsingleton.elim w 0, hh.hom.map_zero]
  · rw [ae_iff]
    by_contra hne
    let A : ℤ → Set (EuclideanSpace ℝ (Fin m)) := fun k ↦
      (h ⁻¹' Iio 0) ∩ ((norm ⁻¹' Ici ((2 : ℝ) ^ k)) ∩ (norm ⁻¹' Iio ((2 : ℝ) ^ (k + 1))))
    have hcov : {w : EuclideanSpace ℝ (Fin m) | ¬ 0 ≤ h w} ⊆ ⋃ k : ℤ, A k := by
      intro w hw
      have hlt : h w < 0 := not_le.mp hw
      have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, hh.hom.map_zero] at hlt; exact lt_irrefl 0 hlt
      have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine mem_iUnion.mpr ⟨Int.log 2 ‖w‖, hlt, ?_, ?_⟩
      · simpa using Int.zpow_log_le_self (b := 2) (by norm_num : 1 < 2) hnorm
      · simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num : 1 < 2) ‖w‖
    have hnot_all_zero : ∃ k : ℤ, (volume : Measure (EuclideanSpace ℝ (Fin m))) (A k) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (le_antisymm ((measure_mono hcov).trans_eq (measure_iUnion_null hall)) bot_le)
    obtain ⟨k, hk_ne⟩ := hnot_all_zero
    have hk_pos : 0 < volume (A k) := pos_iff_ne_zero.mpr hk_ne
    have hAk_meas : MeasurableSet (A k) :=
      (hh.measurable measurableSet_Iio).inter
        ((continuous_norm.measurable measurableSet_Ici).inter
          (continuous_norm.measurable measurableSet_Iio))
    have hk_lt_top : volume (A k) < ⊤ :=
      (measure_mono (fun w hw ↦ by
        rw [mem_closedBall, dist_zero_right]; exact hw.2.2.le :
        A k ⊆ closedBall 0 ((2 : ℝ) ^ (k + 1)))).trans_lt measure_closedBall_lt_top
    let B : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun j ↦ ((2 : ℝ) ^ j) • A k
    have hB_meas : ∀ j : ℕ, MeasurableSet (B j) := fun j ↦
      hAk_meas.const_smul_of_ne_zero (by positivity : ((2 : ℝ) ^ j) ≠ 0)
    have hB_norm : ∀ j : ℕ, ∀ u ∈ B j,
        (2 : ℝ) ^ (k + (j : ℤ)) ≤ ‖u‖ ∧ ‖u‖ < (2 : ℝ) ^ (k + (j : ℤ) + 1) := by
      rintro j u ⟨w, hw, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [show (2 : ℝ) ^ (k + (j : ℤ)) = (2 : ℝ) ^ j * (2 : ℝ) ^ k by
          rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm],
        show (2 : ℝ) ^ (k + (j : ℤ) + 1) = (2 : ℝ) ^ j * (2 : ℝ) ^ (k + 1) by
          rw [show k + (j : ℤ) + 1 = (k + 1) + (j : ℤ) by ring, zpow_add₀ two_ne_zero,
            zpow_natCast, mul_comm]]
      exact ⟨mul_le_mul_of_nonneg_left hw.2.1 (by positivity),
        mul_lt_mul_of_pos_left hw.2.2 (by positivity)⟩
    have hB_disj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
      intro i j hij; rw [disjoint_left]; intro u hui huj
      have h1 := hB_norm i u hui; have h2 := hB_norm j u huj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hz : (2 : ℝ) ^ (k + (i : ℤ) + 1) ≤ (2 : ℝ) ^ (k + (j : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith [h1.2, h2.1, hz]
      · have hz : (2 : ℝ) ^ (k + (j : ℤ) + 1) ≤ (2 : ℝ) ^ (k + (i : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith [h2.2, h1.1, hz]
    have hB_vol : ∀ j : ℕ, volume (A k) ≤ volume (B j) := fun j ↦ by
      dsimp only [B]
      rw [Measure.addHaar_smul_of_nonneg volume (by positivity) (A k), finrank_euclideanSpace_fin]
      have hpow : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ m := one_le_pow₀ (one_le_pow₀ (by norm_num))
      simpa using mul_le_mul_of_nonneg_right (ENNReal.one_le_ofReal.mpr hpow) bot_le
    have hB_exp : ∀ j : ℕ, ∀ u ∈ B j, (1 : ℝ) ≤ Real.exp (-h u) := by
      rintro j u ⟨w, hw, rfl⟩
      rw [hh.hom.map_smul]
      have hpos : 0 < |(2 : ℝ) ^ j| ^ κ := Real.rpow_pos_of_pos (abs_pos.mpr (by positivity)) κ
      have hneg : |(2 : ℝ) ^ j| ^ κ * h w < 0 := mul_neg_of_pos_of_neg hpos hw.1
      exact Real.one_le_exp (by linarith)
    have h_int := hh.integrable_exp_neg
    have hvol_real : 0 < (volume (A k)).toReal := ENNReal.toReal_pos hk_pos.ne' hk_lt_top.ne
    obtain ⟨N, hN⟩ := exists_nat_gt ((∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-h w)) /
      (volume (A k)).toReal)
    have hpiece : ∀ j : ℕ, (volume (A k)).toReal ≤ ∫ w in B j, Real.exp (-h w) := fun j ↦ by
      have hBj_lt : volume (B j) < ⊤ := by
        dsimp only [B]
        rw [Measure.addHaar_smul_of_nonneg volume (by positivity) (A k),
          finrank_euclideanSpace_fin]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk_lt_top
      have h1 : (volume (A k)).toReal ≤ (volume (B j)).toReal :=
        ENNReal.toReal_mono hBj_lt.ne (hB_vol j)
      have h2 : (volume (B j)).toReal = ∫ _ in B j, (1 : ℝ) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      have h3 : (∫ _ in B j, (1 : ℝ)) ≤ ∫ w in B j, Real.exp (-h w) :=
        setIntegral_mono_on (integrableOn_const hBj_lt.ne) h_int.integrableOn (hB_meas j)
          (fun w hw ↦ hB_exp j w hw)
      exact h1.trans (h2 ▸ h3)
    have hsum_le : (N : ℝ) * (volume (A k)).toReal ≤
        ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-h w) :=
      calc
        (N : ℝ) * (volume (A k)).toReal
            = ∑ _ ∈ Finset.range N, (volume (A k)).toReal := by simp [Finset.sum_const]
        _ ≤ ∑ j ∈ Finset.range N, ∫ w in B j, Real.exp (-h w) :=
          Finset.sum_le_sum fun j _ ↦ hpiece j
        _ = ∫ w in ⋃ j ∈ Finset.range N, B j, Real.exp (-h w) :=
          (integral_biUnion_finset (Finset.range N) (fun j _ ↦ hB_meas j)
            (fun i _ j _ hij ↦ hB_disj hij) fun j _ ↦ h_int.integrableOn).symm
        _ ≤ ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-h w) :=
          setIntegral_le_integral h_int (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    linarith [(div_lt_iff₀ hvol_real).mp hN]

/-! ### Boundary limits, complex extension, real-analyticity, and non-constancy -/

/-- Limit of `Z(λ)` as `λ → +∞`: `lim_{λ → ∞} Z(λ) = (2π)^(-n/2) * exp (-‖y‖_2^2 / 2)`. -/
theorem tendsto_marginalLikelihood_atTop {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ) :
    Tendsto (marginalLikelihood y Phi h) atTop
      (𝓝 ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2))) := by
  have hκ : 0 < κ := hh.hom.kappa_pos
  let F : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun lam w ↦
    priorDensity h 1 w *
      Real.exp (-(1 / 2 : ℝ) * ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖ ^ 2)
  let F₀ : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦
    priorDensity h 1 w * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)
  have hF_meas : ∀ᶠ lam in atTop, AEStronglyMeasurable (F lam) volume := by
    filter_upwards with lam
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
        Real.exp (-(1 / 2 : ℝ) * ‖y - lam ^ (-(1 : ℝ) / κ) •
          (Matrix.toEuclideanLin Phi).toContinuousLinearMap w‖ ^ 2)) := by fun_prop
    exact (hh.integrable_priorDensity one_pos).aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have h_bound : ∀ᶠ lam in atTop, ∀ᵐ w ∂volume, ‖F lam w‖ ≤ priorDensity h 1 w := by
    filter_upwards with lam
    refine Filter.Eventually.of_forall fun w ↦ ?_
    have hp_nn : 0 ≤ priorDensity h 1 w := (hh.priorDensity_pos one_pos w).le
    have hexp_le : Real.exp (-(1 / 2 : ℝ) *
        ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖]
    rw [Real.norm_of_nonneg (mul_nonneg hp_nn (Real.exp_pos _).le)]
    simpa using mul_le_mul_of_nonneg_left hexp_le hp_nn
  have h_lim : ∀ᵐ w ∂volume, Tendsto (fun lam ↦ F lam w) atTop (𝓝 (F₀ w)) := by
    refine Filter.Eventually.of_forall fun w ↦ ?_
    have hrpow : Tendsto (fun lam : ℝ ↦ lam ^ (-(1 : ℝ) / κ)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (one_div_pos.mpr hκ)
    have hsub : Tendsto
        (fun lam : ℝ ↦ y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w) atTop (𝓝 y) := by
      have hsmul : Tendsto (fun lam : ℝ ↦ lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w)
          atTop (𝓝 ((0 : ℝ) • Matrix.toEuclideanLin Phi w)) := hrpow.smul tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := y)).sub hsmul
    exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((hsub.norm).pow 2)))
  have h_int := tendsto_integral_filter_of_dominated_convergence (priorDensity h 1)
    hF_meas h_bound (hh.integrable_priorDensity one_pos) h_lim
  have h_int_val : (∫ w : EuclideanSpace ℝ (Fin m), F₀ w) =
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
    dsimp only [F₀]
    rw [MeasureTheory.integral_mul_const, hh.integral_priorDensity one_pos, one_mul]
  rw [h_int_val] at h_int
  refine (tendsto_const_nhds.mul h_int).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (marginalLikelihood_eq_priorDensity_one_integral hh y Phi hlam).symm

/-- Right-hand limit of `Z(λ)` as `λ → 0⁺` when `Phi ≠ 0`: `lim_{λ → 0⁺} Z(λ) = 0`. -/
theorem tendsto_marginalLikelihood_zero_right {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (y : EuclideanSpace ℝ (Fin n)) {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : Phi ≠ 0) :
    Tendsto (marginalLikelihood y Phi h) (𝓝[>] 0) (𝓝 0) := by
  have hκ : 0 < κ := hh.hom.kappa_pos
  have hker_ne : LinearMap.ker (Matrix.toEuclideanLin Phi) ≠ ⊤ := by
    intro htop; apply toEuclideanLin_ne_zero_of_matrix_ne_zero hPhi; ext w i
    have hw : Matrix.toEuclideanLin Phi w = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hw
  have hae : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      Matrix.toEuclideanLin Phi w ≠ 0 := by
    have hnull := Measure.addHaar_submodule (volume : Measure (EuclideanSpace ℝ (Fin m))) _ hker_ne
    rw [ae_iff]; convert hnull using 2; ext w; simp [LinearMap.mem_ker]
  let F : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun lam w ↦
    priorDensity h 1 w *
      Real.exp (-(1 / 2 : ℝ) * ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖ ^ 2)
  have hF_meas : ∀ᶠ lam in 𝓝[>] 0, AEStronglyMeasurable (F lam) volume := by
    filter_upwards with lam
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
        Real.exp (-(1 / 2 : ℝ) * ‖y - lam ^ (-(1 : ℝ) / κ) •
          (Matrix.toEuclideanLin Phi).toContinuousLinearMap w‖ ^ 2)) := by fun_prop
    exact (hh.integrable_priorDensity one_pos).aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have h_bound : ∀ᶠ lam in 𝓝[>] 0, ∀ᵐ w ∂volume, ‖F lam w‖ ≤ priorDensity h 1 w := by
    filter_upwards with lam
    refine Filter.Eventually.of_forall fun w ↦ ?_
    have hp_nn : 0 ≤ priorDensity h 1 w := (hh.priorDensity_pos one_pos w).le
    have hexp_le : Real.exp (-(1 / 2 : ℝ) *
        ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖]
    rw [Real.norm_of_nonneg (mul_nonneg hp_nn (Real.exp_pos _).le)]
    simpa using mul_le_mul_of_nonneg_left hexp_le hp_nn
  have h_lim : ∀ᵐ w ∂volume, Tendsto (fun lam ↦ F lam w) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hae] with w hw
    have hrpow : Tendsto (fun lam : ℝ ↦ lam ^ (-(1 : ℝ) / κ)) (𝓝[>] 0) atTop := by
      simpa [neg_div] using tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr (one_div_pos.mpr hκ))
    have hnorm_smul : Tendsto
        (fun lam : ℝ ↦ ‖lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖) (𝓝[>] 0) atTop := by
      refine (hrpow.atTop_mul_const (norm_pos_iff.mpr hw)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _)]
    have hsub_norm : Tendsto
        (fun lam : ℝ ↦ ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖)
        (𝓝[>] 0) atTop := by
      refine tendsto_atTop_mono (fun lam ↦ ?_)
        (hnorm_smul.atTop_add (tendsto_const_nhds (x := -‖y‖)))
      have htri := norm_sub_norm_le (lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w) y
      rw [norm_sub_rev] at htri
      linarith
    have hsq_atTop : Tendsto
        (fun lam : ℝ ↦ ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖ ^ 2)
        (𝓝[>] 0) atTop := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub_norm
    have harg_atBot : Tendsto
        (fun lam : ℝ ↦ -(1 / 2 : ℝ) *
          ‖y - lam ^ (-(1 : ℝ) / κ) • Matrix.toEuclideanLin Phi w‖ ^ 2) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp
        (hsq_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr
        fun lam ↦ by dsimp only [Function.comp_apply]; ring
    have hmul := (tendsto_const_nhds (x := priorDensity h 1 w)).mul
      (Real.tendsto_exp_atBot.comp harg_atBot)
    rwa [mul_zero] at hmul
  have h_int := tendsto_integral_filter_of_dominated_convergence (priorDensity h 1)
    hF_meas h_bound (hh.integrable_priorDensity one_pos) h_lim
  simp only [MeasureTheory.integral_zero] at h_int
  have h_mul := (tendsto_const_nhds (x := (2 * Real.pi) ^ (-(n : ℝ) / 2))).mul h_int
  rw [mul_zero] at h_mul
  refine h_mul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (marginalLikelihood_eq_priorDensity_one_integral hh y Phi hlam).symm

private noncomputable def marginalLikelihoodComplexExt {n m : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (z : ℂ) : ℂ :=
  ∫ w : EuclideanSpace ℝ (Fin m),
    Complex.exp (-(((1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2 : ℝ) : ℂ) - z * (h w : ℂ))

private lemma differentiableOn_marginalLikelihoodComplexExt {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ) :
    DifferentiableOn ℂ (marginalLikelihoodComplexExt y Phi h) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  set δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := by positivity
  let q : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦
    (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2
  have hq_meas : Measurable q := by
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * ‖y - (Matrix.toEuclideanLin Phi).toContinuousLinearMap w‖ ^ 2) := by fun_prop
    exact hcont.measurable
  let G : ℂ → EuclideanSpace ℝ (Fin m) → ℂ := fun z w ↦ Complex.exp (-(q w : ℂ) - z * (h w : ℂ))
  let G' : ℂ → EuclideanSpace ℝ (Fin m) → ℂ := fun z w ↦ -(h w : ℂ) * G z w
  let bound : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ (2 / δ) * Real.exp (-(δ / 2) * h w)
  have hG_meas_pt : ∀ z : ℂ, Measurable (G z) := fun z ↦
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hq_meas).neg.sub
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hh.measurable)))
  have hre_arg : ∀ (z : ℂ) (w : EuclideanSpace ℝ (Fin m)),
      (-(q w : ℂ) - z * (h w : ℂ)).re = -q w - z.re * h w := fun z w ↦ by
    simp [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re]
  have hG_int : Integrable (G z₀) volume := by
    refine (hh.integrable_exp_neg_mul hδ).mono' (hG_meas_pt z₀).aestronglyMeasurable ?_
    filter_upwards [hh.nonneg_ae] with w hw
    rw [Complex.norm_exp, hre_arg, Real.exp_le_exp]
    have hq_nn : 0 ≤ q w := by dsimp only [q]; positivity
    have hδ_le : δ ≤ z₀.re := by dsimp only [δ]; linarith
    nlinarith
  have h_bound : ∀ᵐ w ∂volume, ∀ z ∈ ball z₀ δ, ‖G' z w‖ ≤ bound w := by
    filter_upwards [hh.nonneg_ae] with w hw z hz
    have hz_re : δ < z.re := by
      have hdist : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have hball : ‖z - z₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have h1 : z₀.re - δ < z.re := by linarith [(abs_lt.mp (hdist.trans_lt hball)).1]
      dsimp only [δ] at h1 ⊢; linarith
    have hG_le : ‖G z w‖ ≤ Real.exp (-δ * h w) := by
      rw [Complex.norm_exp, hre_arg, Real.exp_le_exp]
      have hq_nn : 0 ≤ q w := by dsimp only [q]; positivity
      nlinarith
    have hu_le : ((δ / 2) * h w) * Real.exp (-(δ / 2) * h w) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp ((δ / 2) * h w)] :
          (δ / 2) * h w ≤ Real.exp ((δ / 2) * h w)) (Real.exp_pos (-(δ / 2) * h w)).le
      rwa [← Real.exp_add, show (δ / 2) * h w + -(δ / 2) * h w = 0 by ring, Real.exp_zero] at hmul
    calc
      ‖G' z w‖ = h w * ‖G z w‖ := by
        dsimp only [G']; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hw]
      _ ≤ h w * Real.exp (-δ * h w) := mul_le_mul_of_nonneg_left hG_le hw
      _ = (2 / δ) * (((δ / 2) * h w) * Real.exp (-(δ / 2) * h w)) *
            Real.exp (-(δ / 2) * h w) := by
          rw [show -δ * h w = -(δ / 2) * h w + -(δ / 2) * h w by ring, Real.exp_add]
          field_simp [hδ.ne']
      _ ≤ (2 / δ) * 1 * Real.exp (-(δ / 2) * h w) := by gcongr
      _ = bound w := by dsimp only [bound]; ring
  have h_diff : ∀ᵐ w ∂volume, ∀ z ∈ ball z₀ δ, HasDerivAt (G · w) (G' z w) z := by
    refine Filter.Eventually.of_forall fun w z _ ↦ ?_
    have harg : HasDerivAt (fun x : ℂ ↦ -(q w : ℂ) - x * (h w : ℂ)) (-(h w : ℂ)) z :=
      ((hasDerivAt_const z (-(q w : ℂ))).sub ((hasDerivAt_id z).mul_const (h w : ℂ))).congr_deriv
        (by ring)
    exact harg.cexp.congr_deriv (by dsimp only [G, G']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ hδ)
    (Filter.Eventually.of_forall fun z ↦ (hG_meas_pt z).aestronglyMeasurable) hG_int
    ((Complex.continuous_ofReal.measurable.comp hh.measurable).neg.mul
      (hG_meas_pt z₀)).aestronglyMeasurable h_bound
    ((hh.integrable_exp_neg_mul (by positivity : 0 < δ / 2)).const_mul (2 / δ))
    h_diff).2.differentiableAt.differentiableWithinAt

/-- Real-analyticity of `marginalLikelihood y Phi h` on `(0, ∞)` for any `IsHomogeneousReg`
regularizer `h`. -/
theorem analyticOnNhd_marginalLikelihood {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ) :
    AnalyticOnNhd ℝ (marginalLikelihood y Phi h) (Ioi 0) := by
  have hFc_an : AnalyticOnNhd ℂ (marginalLikelihoodComplexExt y Phi h) {z : ℂ | 0 < z.re} :=
    (differentiableOn_marginalLikelihoodComplexExt hh y Phi).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  have hre_an : AnalyticOnNhd ℝ (fun lam : ℝ ↦ (marginalLikelihoodComplexExt y Phi h lam).re)
      (Ioi 0) := (hFc_an.mono (by rintro z ⟨x, hx, rfl⟩; simpa using hx)).re_ofReal
  have hrpow_an : AnalyticOnNhd ℝ (fun lam : ℝ ↦ lam ^ ((m : ℝ) / κ)) (Ioi 0) := by
    have h_exp_log : AnalyticOnNhd ℝ (fun lam : ℝ ↦ Real.exp (Real.log lam * ((m : ℝ) / κ)))
        (Ioi 0) := (analyticOnNhd_log.mul analyticOnNhd_const).rexp
    intro lam hlam
    refine (h_exp_log lam hlam).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hlam] with t ht
    exact (Real.rpow_def_of_pos ht _).symm
  let c0 : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) / priorNormConst h 1
  have hprod_an : AnalyticOnNhd ℝ
      (fun lam : ℝ ↦ c0 * lam ^ ((m : ℝ) / κ) *
        (marginalLikelihoodComplexExt y Phi h lam).re) (Ioi 0) :=
    (analyticOnNhd_const.mul hrpow_an).mul hre_an
  have heq : EqOn (marginalLikelihood y Phi h)
      (fun lam : ℝ ↦ c0 * lam ^ ((m : ℝ) / κ) *
        (marginalLikelihoodComplexExt y Phi h lam).re) (Ioi 0) := by
    intro lam hlam
    have hlam_pos : 0 < lam := hlam
    let q : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦
      (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2
    have hq_meas : Measurable q := by
      have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
          (1 / 2 : ℝ) * ‖y - (Matrix.toEuclideanLin Phi).toContinuousLinearMap w‖ ^ 2) := by
        fun_prop
      exact hcont.measurable
    have h_int_eq : (marginalLikelihoodComplexExt y Phi h lam).re =
        ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-mapLoss y Phi h lam w) := by
      have hint_c : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp (-(q w : ℂ) - (lam : ℂ) * (h w : ℂ))) volume := by
        refine (hh.integrable_exp_neg_mul hlam_pos).mono' ?_ ?_
        · exact (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp hq_meas).neg.sub
              (measurable_const.mul
                (Complex.continuous_ofReal.measurable.comp hh.measurable)))).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun w ↦ ?_
          have harg : (-(q w : ℂ) - (lam : ℂ) * (h w : ℂ)).re = -q w - lam * h w := by
            simp [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re]
          rw [Complex.norm_exp, harg, Real.exp_le_exp]
          have hq_nn : 0 ≤ q w := by dsimp only [q]; positivity
          linarith
      dsimp only [marginalLikelihoodComplexExt]
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only
      have hcoe : -(q w : ℂ) - (lam : ℂ) * (h w : ℂ) = ((-mapLoss y Phi h lam w : ℝ) : ℂ) := by
        rw [mapLoss_def]; dsimp only [q]; push_cast; ring
      rw [hcoe, ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re]
    dsimp only
    rw [marginalLikelihood_eq_div_mul_integral_exp_neg_mapLoss,
      priorNormConst_eq_rpow_mul hh hlam_pos, h_int_eq]
    have hlam_rpow : (lam ^ (-(m : ℝ) / κ))⁻¹ = lam ^ ((m : ℝ) / κ) := by
      rw [← Real.rpow_neg hlam_pos.le]; congr 1; ring
    dsimp only [c0]; rw [div_eq_mul_inv, mul_inv, hlam_rpow]; ring
  intro lam hlam
  refine (hprod_an lam hlam).congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds hlam] with t ht
  exact (heq ht).symm

/-- When `Phi ≠ 0`, `marginalLikelihood y Phi h` cannot be constant on any nondegenerate interval
`(a, b) ⊆ (0, ∞)` (identity principle via real-analyticity and the `0⁺` limit). -/
theorem not_constOn_marginalLikelihood {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (y : EuclideanSpace ℝ (Fin n)) {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : Phi ≠ 0)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ¬ EqOn (marginalLikelihood y Phi h) (fun _ ↦ c) (Ioo a b) := by
  intro heq
  set z₀ : ℝ := (a + b) / 2
  have hz₀_in : z₀ ∈ Ioo a b := ⟨by dsimp only [z₀]; linarith, by dsimp only [z₀]; linarith⟩
  have hz₀_pos : z₀ ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by dsimp only [z₀]; linarith)
  have hev : (marginalLikelihood y Phi h) =ᶠ[𝓝 z₀] (fun _ ↦ c) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hz₀_in) heq
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, marginalLikelihood y Phi h z = c :=
    (hev.filter_mono nhdsWithin_le_nhds).frequently
  have hconst_on : EqOn (marginalLikelihood y Phi h) (fun _ ↦ c) (Ioi 0) :=
    (analyticOnNhd_marginalLikelihood hh y Phi).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_Ioi (0 : ℝ)).isPreconnected hz₀_pos hfreq
  have hc_pos : 0 < c := by
    have h1 : marginalLikelihood y Phi h 1 = c := hconst_on (mem_Ioi.mpr one_pos)
    rw [← h1]
    exact hh.marginalLikelihood_pos y Phi one_pos
  have hlim_c : Tendsto (marginalLikelihood y Phi h) (𝓝[>] 0) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hconst_on ht).symm)
  exact hc_pos.ne' (tendsto_nhds_unique hlim_c (tendsto_marginalLikelihood_zero_right hh y hPhi))

/-! ### Moment scaling and Lemma 1 (Appendix F) -/

/-- Exact homogeneity scaling law for `priorSecondMoment`:
`priorSecondMoment h λ = λ^(-2/κ) • priorSecondMoment h 1` for all `λ > 0`. -/
theorem priorSecondMoment_scaling {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsHomogeneousReg κ h) {lam : ℝ} (hlam : 0 < lam) :
    priorSecondMoment h lam = lam ^ (-(2 : ℝ) / κ) • priorSecondMoment h 1 := by
  have hκ : 0 < κ := hh.hom.kappa_pos
  set c : ℝ := lam ^ (1 / κ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  have hc_pow : c ^ κ = lam := by
    dsimp only [c]; rw [← Real.rpow_mul hlam.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
  have hc_inv2 : c⁻¹ * c⁻¹ = lam ^ (-(2 : ℝ) / κ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc_pos]
    dsimp only [c]; rw [← Real.rpow_mul hlam.le]; congr 1; ring
  have hcm : (c ^ m)⁻¹ = lam ^ (-(m : ℝ) / κ) := by
    rw [← Real.rpow_natCast c m, ← Real.rpow_neg hc_pos.le]
    dsimp only [c]; rw [← Real.rpow_mul hlam.le]; congr 1; ring
  have hcm_ne : c ^ m ≠ 0 := pow_ne_zero m hc_pos.ne'
  have hlam_rpow_ne : lam ^ (-(m : ℝ) / κ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, priorSecondMoment_apply]
  have hvol := Measure.integral_comp_inv_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (fun w : EuclideanSpace ℝ (Fin m) ↦ priorDensity h lam w * (w.ofLp i * w.ofLp j)) hc_pos.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hvol
  have heq : (fun u : EuclideanSpace ℝ (Fin m) ↦
      priorDensity h lam (c⁻¹ • u) * ((c⁻¹ • u).ofLp i * (c⁻¹ • u).ofLp j)) =
      fun u : EuclideanSpace ℝ (Fin m) ↦
        (lam ^ (-(m : ℝ) / κ))⁻¹ * lam ^ (-(2 : ℝ) / κ) *
          (priorDensity h 1 u * (u.ofLp i * u.ofLp j)) := by
    ext u
    have hc_inv : |c⁻¹| ^ κ = lam⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hc_pos), Real.inv_rpow hc_pos.le, hc_pow]
    have hpd : priorDensity h lam (c⁻¹ • u) =
        (lam ^ (-(m : ℝ) / κ))⁻¹ * priorDensity h 1 u := by
      rw [priorDensity_def, priorDensity_def, priorNormConst_eq_rpow_mul hh hlam,
        hh.hom.map_smul, hc_inv,
        show -lam * (lam⁻¹ * h u) = -1 * h u by field_simp [hlam.ne']]
      ring
    rw [hpd]
    simp only [PiLp.smul_apply, smul_eq_mul]
    calc
      (lam ^ (-(m : ℝ) / κ))⁻¹ * priorDensity h 1 u * (c⁻¹ * u.ofLp i * (c⁻¹ * u.ofLp j))
          = (lam ^ (-(m : ℝ) / κ))⁻¹ * (c⁻¹ * c⁻¹) *
              (priorDensity h 1 u * (u.ofLp i * u.ofLp j)) := by ring
      _ = _ := by rw [hc_inv2]
  rw [heq, MeasureTheory.integral_const_mul] at hvol
  calc
    ∫ w : EuclideanSpace ℝ (Fin m), priorDensity h lam w * (w.ofLp i * w.ofLp j)
        = (c ^ m)⁻¹ * (c ^ m *
            ∫ w : EuclideanSpace ℝ (Fin m), priorDensity h lam w * (w.ofLp i * w.ofLp j)) := by
      field_simp [hcm_ne]
    _ = lam ^ (-(m : ℝ) / κ) * ((lam ^ (-(m : ℝ) / κ))⁻¹ * lam ^ (-(2 : ℝ) / κ) *
          ∫ u : EuclideanSpace ℝ (Fin m), priorDensity h 1 u * (u.ofLp i * u.ofLp j)) := by
      rw [← hvol, hcm]
    _ = lam ^ (-(2 : ℝ) / κ) *
          ∫ u : EuclideanSpace ℝ (Fin m), priorDensity h 1 u * (u.ofLp i * u.ofLp j) := by
      field_simp [hlam_rpow_ne]

/-- Integrability of `w ↦ priorDensity h λ w * (w_i * w_j)` under a finite second moment. -/
theorem integrable_priorDensity_coord_sq {m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (hmom : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 2 * Real.exp (-h w)) volume)
    {lam : ℝ} (hlam : 0 < lam) (i j : Fin m) :
    Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦
      priorDensity h lam w * (w.ofLp i * w.ofLp j)) volume := by
  have h2 := integrable_priorDensity_mul_pow hh hmom le_rfl hlam
  have hmeas : AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin m) ↦ priorDensity h lam w * (w.ofLp i * w.ofLp j)) volume :=
    (hh.integrable_priorDensity hlam).aestronglyMeasurable.mul
      (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).mul
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j)).aestronglyMeasurable)
  refine h2.mono' hmeas (Filter.Eventually.of_forall fun w ↦ ?_)
  have hi : |w.ofLp i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
  have hj : |w.ofLp j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
  have hp : 0 ≤ priorDensity h lam w := (hh.priorDensity_pos hlam w).le
  rw [norm_mul, Real.norm_of_nonneg hp, Real.norm_eq_abs, abs_mul]
  calc
    priorDensity h lam w * (|w.ofLp i| * |w.ofLp j|)
        ≤ priorDensity h lam w * (‖w‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) hp
    _ = ‖w‖ ^ 2 * priorDensity h lam w := by ring

/-- Strict positivity of diagonal second moments `priorSecondMoment h λ i₀ i₀` for `λ > 0`. -/
theorem priorSecondMoment_diag_pos {m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (hmom : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 2 * Real.exp (-h w)) volume)
    {lam : ℝ} (hlam : 0 < lam) (i₀ : Fin m) :
    0 < priorSecondMoment h lam i₀ i₀ := by
  rw [priorSecondMoment_apply]
  have hint₀ := integrable_priorDensity_coord_sq hh hmom hlam i₀ i₀
  have hnn : ∀ w : EuclideanSpace ℝ (Fin m),
      0 ≤ priorDensity h lam w * (w.ofLp i₀ * w.ofLp i₀) := fun w ↦
    mul_nonneg (hh.priorDensity_pos hlam w).le (mul_self_nonneg _)
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn hint₀]
  have hsupp : Function.support (fun w : EuclideanSpace ℝ (Fin m) ↦
      priorDensity h lam w * (w.ofLp i₀ * w.ofLp i₀)) =
      {w : EuclideanSpace ℝ (Fin m) | w.ofLp i₀ ≠ 0} := by
    ext w; simp [Function.mem_support, (hh.priorDensity_pos hlam w).ne']
  rw [hsupp]
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin m) | w.ofLp i₀ ≠ 0} :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i₀).isOpen_preimage _ isOpen_ne
  exact hopen.measure_pos volume ⟨WithLp.toLp 2 (Pi.single i₀ (1 : ℝ)), by simp⟩

/-- **Lemma 1** (`\label{lemma: p(w) moment}`, Appendix F): if `h` is a homogeneous regularizer
with finite second moment that is invariant under elementwise sign flips (`signFlip`) and
coordinate permutations (`permVec`), then for every `λ > 0`, `priorMean h λ = 0` and
`priorSecondMoment h λ = sigSq • I_m` for some `sigSq ≥ 0` (with `0 < sigSq` whenever `m ≥ 1`). -/
theorem lemma_prior_moments {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsHomogeneousReg κ h)
    (hmom : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 2 * Real.exp (-h w)) volume)
    (hsign : ∀ (s : Fin m → Bool) (w : EuclideanSpace ℝ (Fin m)), h (signFlip s w) = h w)
    (hperm : ∀ (π : Equiv.Perm (Fin m)) (w : EuclideanSpace ℝ (Fin m)), h (permVec π w) = h w)
    {lam : ℝ} (hlam : 0 < lam) :
    priorMean h lam = 0 ∧
      ∃ sigSq : ℝ, 0 ≤ sigSq ∧ (0 < m → 0 < sigSq) ∧
        priorSecondMoment h lam = sigSq • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hmean : priorMean h lam = 0 := by
    have hneg : priorMean h lam = -priorMean h lam := by
      calc
        priorMean h lam
            = ∫ w : EuclideanSpace ℝ (Fin m), priorDensity h lam (-w) • (-w) := by
          rw [priorMean_def]
          exact (MeasureTheory.integral_neg_eq_self
            (fun w : EuclideanSpace ℝ (Fin m) ↦ priorDensity h lam w • w) volume).symm
        _ = ∫ w : EuclideanSpace ℝ (Fin m), -(priorDensity h lam w • w) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only
          rw [priorDensity_def, priorDensity_def, hh.hom.map_neg, smul_neg]
        _ = -priorMean h lam := by rw [integral_neg, priorMean_def]
    have h2 : (2 : ℝ) • priorMean h lam = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨hmean, ?_⟩
  have h_off : ∀ i j : Fin m, i ≠ j → priorSecondMoment h lam i j = 0 := by
    intro i j hij
    let s : Fin m → Bool := fun k ↦ decide (k ≠ i)
    have hneg_val : priorSecondMoment h lam i j = -priorSecondMoment h lam i j := by
      calc
        priorSecondMoment h lam i j
            = ∫ w : EuclideanSpace ℝ (Fin m),
                priorDensity h lam (signFlip s w) *
                  ((signFlip s w).ofLp i * (signFlip s w).ofLp j) := by
          rw [priorSecondMoment_apply]
          exact (MeasureTheory.integral_comp (signFlip s)
            (fun w : EuclideanSpace ℝ (Fin m) ↦ priorDensity h lam w * (w.ofLp i * w.ofLp j))).symm
        _ = ∫ w : EuclideanSpace ℝ (Fin m),
              -(priorDensity h lam w * (w.ofLp i * w.ofLp j)) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only
          have hdens : priorDensity h lam (signFlip s w) = priorDensity h lam w := by
            rw [priorDensity_def, priorDensity_def, hsign]
          have hsi : s i = false := by simp [s]
          have hsj : s j = true := by simp [s, hij.symm]
          rw [hdens, signFlip_apply, signFlip_apply, hsi, hsj]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        _ = -priorSecondMoment h lam i j := by rw [integral_neg, priorSecondMoment_apply]
    linarith
  have h_diag : ∀ i j : Fin m, priorSecondMoment h lam i i = priorSecondMoment h lam j j := by
    intro i j
    let π : Equiv.Perm (Fin m) := Equiv.swap i j
    calc
      priorSecondMoment h lam i i
          = ∫ w : EuclideanSpace ℝ (Fin m), priorDensity h lam w * (w.ofLp i * w.ofLp i) :=
        priorSecondMoment_apply h lam i i
      _ = ∫ w : EuclideanSpace ℝ (Fin m),
            priorDensity h lam (permVec π w) *
              ((permVec π w).ofLp j * (permVec π w).ofLp j) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only
        have hdens : priorDensity h lam (permVec π w) = priorDensity h lam w := by
          rw [priorDensity_def, priorDensity_def, hperm]
        rw [hdens, permVec_apply, show π.symm j = i by simp [π]]
      _ = priorSecondMoment h lam j j := by
        rw [MeasureTheory.integral_comp (permVec π)
          (fun w : EuclideanSpace ℝ (Fin m) ↦ priorDensity h lam w * (w.ofLp j * w.ofLp j)),
          ← priorSecondMoment_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, le_rfl, fun h0 ↦ (lt_irrefl 0 h0).elim, by ext i; exact Fin.elim0 i⟩
  · set i₀ : Fin m := ⟨0, hm⟩
    set sigSq : ℝ := priorSecondMoment h lam i₀ i₀
    have hsig_pos : 0 < sigSq := priorSecondMoment_diag_pos hh hmom hlam i₀
    refine ⟨sigSq, hsig_pos.le, fun _ ↦ hsig_pos, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simpa [sigSq] using h_diag i i₀
    · rw [h_off i j hij]; simp [hij]

/-- Specialization of Lemma 1 at `λ = 1`. -/
theorem lemma_prior_moments_one {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsHomogeneousReg κ h)
    (hmom : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 2 * Real.exp (-h w)) volume)
    (hsign : ∀ (s : Fin m → Bool) (w : EuclideanSpace ℝ (Fin m)), h (signFlip s w) = h w)
    (hperm : ∀ (π : Equiv.Perm (Fin m)) (w : EuclideanSpace ℝ (Fin m)), h (permVec π w) = h w) :
    priorMean h 1 = 0 ∧
      ∃ sigSq : ℝ, 0 ≤ sigSq ∧ (0 < m → 0 < sigSq) ∧
        priorSecondMoment h 1 = sigSq • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  lemma_prior_moments hh hmom hsign hperm one_pos

/-- Lemma 1 instantiated on `ridgeReg`. -/
theorem lemma_moments_ridge (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    priorMean (ridgeReg (m := m)) lam = 0 ∧
      ∃ sigSq : ℝ, 0 ≤ sigSq ∧ (0 < m → 0 < sigSq) ∧
        priorSecondMoment (ridgeReg (m := m)) lam = sigSq • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  lemma_prior_moments (isHomogeneousReg_ridgeReg m)
    (integrable_norm_pow_mul_exp_neg_ridgeReg m 2) ridgeReg_signFlip ridgeReg_permVec hlam

/-- Lemma 1 instantiated on `lassoReg`. -/
theorem lemma_moments_lasso (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    priorMean (lassoReg (m := m)) lam = 0 ∧
      ∃ sigSq : ℝ, 0 ≤ sigSq ∧ (0 < m → 0 < sigSq) ∧
        priorSecondMoment (lassoReg (m := m)) lam = sigSq • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  lemma_prior_moments (isHomogeneousReg_lassoReg m)
    (integrable_norm_pow_mul_exp_neg_lassoReg m 2) lassoReg_signFlip lassoReg_permVec hlam

/-- Lemma 1 instantiated on `groupLassoReg`. -/
theorem lemma_moments_groupLasso (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    priorMean (groupLassoReg (m := m)) lam = 0 ∧
      ∃ sigSq : ℝ, 0 ≤ sigSq ∧ (0 < m → 0 < sigSq) ∧
        priorSecondMoment (groupLassoReg (m := m)) lam =
          sigSq • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  lemma_prior_moments (isHomogeneousReg_groupLassoReg m)
    (integrable_norm_pow_mul_exp_neg_groupLassoReg m 2)
    groupLassoReg_signFlip groupLassoReg_permVec hlam


end Papers.arxiv_2501_11280

end
