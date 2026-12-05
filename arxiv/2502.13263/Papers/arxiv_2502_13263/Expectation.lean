module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjoerd Dirksen, Felix Krahmer, Patricia
   Römer, Palina Salanevich, "Spectral method for low-dose Poisson and Bernoulli phase
   retrieval", arXiv:2502.13263 (v1), https://arxiv.org/abs/2502.13263. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13263.Models
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Three-Inner-Product Gaussian Representation and Exponential-Quadratic Moments

This module formalizes the three-inner-product Gaussian representation lemma and the
one-dimensional Gaussian exponential-quadratic moment
identities used to compute the expected spectral matrix under the Poisson and Bernoulli phase
retrieval observation models under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_13263.technicalCorr`,
  `Papers.arxiv_2502_13263.technicalCovMatrix`,
  `Papers.arxiv_2502_13263.technicalCovMatrix_posSemidef`,
  `Papers.arxiv_2502_13263.exists_technical_lemma_triple`,
  `Papers.arxiv_2502_13263.technical_lemma`:
  the Gaussian representation lemma decomposing `(⟪a, u⟫, ⟪a, v⟫, ⟪a, w⟫)` via correlated
  standard Gaussian variables `(g, h₁, h₂)`.
- `Papers.arxiv_2502_13263.integral_exp_neg_mul_sq_gaussianReal`,
  `Papers.arxiv_2502_13263.integral_sq_mul_exp_neg_mul_sq_gaussianReal`,
  `Papers.arxiv_2502_13263.indepFun_fst_snd_pair`:
  Gaussian exponential-quadratic expectations and joint Gaussian independence of `g` from
  `(h₁, h₂)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13263

open MeasureTheory ProbabilityTheory Real
open scoped Matrix NNReal RealInnerProductSpace unitInterval

/-! ### Gaussian representation lemma for three inner products -/

section TechnicalLemma

/-- Target correlation `E[h₁ h₂]` between the auxiliary standard normal variables `h₁, h₂` in
the Gaussian representation for three unit vectors `u, v, w`. -/
def technicalCorr {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫) /
    (Real.sqrt (1 - ⟪u, v⟫ ^ 2) * Real.sqrt (1 - ⟪u, w⟫ ^ 2))

theorem technicalCorr_def {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) :
    technicalCorr u v w =
      (⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫) /
        (Real.sqrt (1 - ⟪u, v⟫ ^ 2) * Real.sqrt (1 - ⟪u, w⟫ ^ 2)) := by
  unfold technicalCorr
  rfl

private lemma one_sub_inner_sq_nonneg {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : 0 ≤ 1 - ⟪u, v⟫ ^ 2 := by
  have habs : |⟪u, v⟫| ≤ 1 := by
    calc
      |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu, hv, mul_one]
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  nlinarith

private lemma norm_sub_inner_smul_eq_sqrt {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖v - ⟪u, v⟫ • u‖ = Real.sqrt (1 - ⟪u, v⟫ ^ 2) := by
  have hsq : ‖v - ⟪u, v⟫ • u‖ ^ 2 = 1 - ⟪u, v⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm v u, hu, hv]
    simp only [Real.norm_eq_abs, mul_one, one_pow, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (v - ⟪u, v⟫ • u)), hsq]

private lemma inner_sub_inner_smul {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪v - ⟪u, v⟫ • u, w - ⟪u, w⟫ • u⟫ = ⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  simp only [conj_trivial, one_pow, mul_one]
  rw [real_inner_comm v u, real_inner_comm w u]
  ring

/-- The correlation `technicalCorr u v w` lies in `[-1, 1]` whenever `u, v, w` are unit
vectors. -/
theorem abs_technicalCorr_le_one {n : ℕ} {u v w : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |technicalCorr u v w| ≤ 1 := by
  let v' := v - ⟪u, v⟫ • u
  let w' := w - ⟪u, w⟫ • u
  have hcorr : technicalCorr u v w = ⟪v', w'⟫ / (‖v'‖ * ‖w'‖) := by
    rw [technicalCorr_def, norm_sub_inner_smul_eq_sqrt hu hv,
      norm_sub_inner_smul_eq_sqrt hu hw, inner_sub_inner_smul hu v w]
  rw [hcorr]
  by_cases h0 : ‖v'‖ * ‖w'‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖v'‖ * ‖w'‖ := lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_real_inner_le_norm v' w'

/-- Canceling the radical denominator in `technicalCorr u v w`, including degenerate boundary
cases where `|⟪u, v⟫| = 1` or `|⟪u, w⟫| = 1`. -/
theorem sqrt_mul_sqrt_mul_technicalCorr {n : ℕ} {u v w : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Real.sqrt (1 - ⟪u, v⟫ ^ 2) * Real.sqrt (1 - ⟪u, w⟫ ^ 2) * technicalCorr u v w =
      ⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫ := by
  let v' := v - ⟪u, v⟫ • u
  let w' := w - ⟪u, w⟫ • u
  rw [technicalCorr_def, ← norm_sub_inner_smul_eq_sqrt hu hv,
    ← norm_sub_inner_smul_eq_sqrt hu hw, ← inner_sub_inner_smul hu v w]
  by_cases h0 : ‖v'‖ * ‖w'‖ = 0
  · rw [h0, zero_mul]
    rcases mul_eq_zero.mp h0 with hv0 | hw0
    · have : v' = 0 := norm_eq_zero.mp hv0
      dsimp only [v'] at this
      simp [this]
    · have : w' = 0 := norm_eq_zero.mp hw0
      dsimp only [w'] at this
      simp [this]
  · exact mul_div_cancel₀ _ h0

/-- Covariance matrix of the auxiliary Gaussian triple `(g, h₁, h₂)` for unit vectors
`u, v, w`. -/
def technicalCovMatrix {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0],
    ![0, 1, technicalCorr u v w],
    ![0, technicalCorr u v w, 1]]

theorem technicalCovMatrix_def {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) :
    technicalCovMatrix u v w =
      ![![1, 0, 0], ![0, 1, technicalCorr u v w], ![0, technicalCorr u v w, 1]] := by
  unfold technicalCovMatrix
  rfl

/-- The covariance matrix `technicalCovMatrix u v w` is symmetric (Hermitian). -/
theorem technicalCovMatrix_isHermitian {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) :
    (technicalCovMatrix u v w).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [technicalCovMatrix_def]

/-- The covariance matrix `technicalCovMatrix u v w` is positive semidefinite for unit vectors
`u, v, w`. -/
theorem technicalCovMatrix_posSemidef {n : ℕ} {u v w : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (technicalCovMatrix u v w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (technicalCovMatrix_isHermitian u v w)
    fun z ↦ ?_
  have hr : technicalCorr u v w ^ 2 ≤ 1 := by
    rw [← sq_abs, sq_le_one_iff₀ (abs_nonneg _)]
    exact abs_technicalCorr_le_one hu hv hw
  have hval : star z ⬝ᵥ (technicalCovMatrix u v w *ᵥ z) =
      z 0 ^ 2 + (z 1 + technicalCorr u v w * z 2) ^ 2 +
        (1 - technicalCorr u v w ^ 2) * z 2 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      technicalCovMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hval]
  have h1 : 0 ≤ (1 - technicalCorr u v w ^ 2) * z 2 ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _)
  linarith [sq_nonneg (z 0), sq_nonneg (z 1 + technicalCorr u v w * z 2)]

private def tripleEquivEuclidean : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl
  left_inv p := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> fun_prop
  continuous_invFun := by fun_prop

private lemma integral_sq_of_hasLaw_stdGaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {X : Ω' → ℝ} (hX : HasLaw X (gaussianReal 0 1) Q) :
    ∫ ω, X ω ^ 2 ∂Q = 1 := by
  have := hX.isProbabilityMeasure
  have hmean : ∫ ω, X ω ∂Q = 0 := by simp [hX.integral_eq]
  have hvar : Var[X; Q] = 1 := by simp [hX.variance_eq]
  have hsub := variance_eq_sub hX.hasGaussianLaw.memLp_two
  rw [hvar, hmean] at hsub
  simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hsub
  exact hsub.symm

/-- Existence of a Gaussian triple `(g, h₁, h₂)` on `EuclideanSpace ℝ (Fin 3)` with law
`multivariateGaussian 0 (technicalCovMatrix u v w)` satisfying all hypotheses of
`technical_lemma`. -/
theorem exists_technical_lemma_triple {n : ℕ} {u v w : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ g h₁ h₂ : EuclideanSpace ℝ (Fin 3) → ℝ,
      HasGaussianLaw (fun ω ↦ (g ω, h₁ ω, h₂ ω))
        (multivariateGaussian 0 (technicalCovMatrix u v w)) ∧
      HasLaw g (gaussianReal 0 1) (multivariateGaussian 0 (technicalCovMatrix u v w)) ∧
      HasLaw h₁ (gaussianReal 0 1) (multivariateGaussian 0 (technicalCovMatrix u v w)) ∧
      HasLaw h₂ (gaussianReal 0 1) (multivariateGaussian 0 (technicalCovMatrix u v w)) ∧
      IndepFun g h₁ (multivariateGaussian 0 (technicalCovMatrix u v w)) ∧
      IndepFun g h₂ (multivariateGaussian 0 (technicalCovMatrix u v w)) ∧
      ∫ ω, h₁ ω * h₂ ω ∂(multivariateGaussian 0 (technicalCovMatrix u v w)) =
        technicalCorr u v w := by
  let Q : Measure (EuclideanSpace ℝ (Fin 3)) :=
    multivariateGaussian 0 (technicalCovMatrix u v w)
  have hS : (technicalCovMatrix u v w).PosSemidef := technicalCovMatrix_posSemidef hu hv hw
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun ω ↦ ω 0
  let h₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun ω ↦ ω 1
  let h₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun ω ↦ ω 2
  have hG : HasGaussianLaw (fun ω ↦ (g ω, h₁ ω, h₂ ω)) Q :=
    (IsGaussian.hasGaussianLaw_id (μ := Q)).map_equiv_fun tripleEquivEuclidean.symm
  have hLaw (i : Fin 3) : HasLaw (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω i)
      (gaussianReal 0 1) Q := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
    have hdiag : technicalCovMatrix u v w i i = 1 := by
      fin_cases i <;> simp [technicalCovMatrix_def]
    simpa [hdiag] using hmp.hasLaw
  have hg : HasLaw g (gaussianReal 0 1) Q := hLaw 0
  have hh₁ : HasLaw h₁ (gaussianReal 0 1) Q := hLaw 1
  have hh₂ : HasLaw h₂ (gaussianReal 0 1) Q := hLaw 2
  have hgh₁ : IndepFun g h₁ Q := by
    have hpair : HasGaussianLaw (fun ω ↦ (g ω, h₁ ω)) Q :=
      hG.map ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
    refine hpair.indepFun_of_covariance_eq_zero ?_
    rw [covariance_eval_multivariateGaussian hS 0 1]
    simp [technicalCovMatrix_def]
  have hgh₂ : IndepFun g h₂ Q := by
    have hpair : HasGaussianLaw (fun ω ↦ (g ω, h₂ ω)) Q :=
      hG.map ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
    refine hpair.indepFun_of_covariance_eq_zero ?_
    rw [covariance_eval_multivariateGaussian hS 0 2]
    simp [technicalCovMatrix_def]
  have hh₁₂ : ∫ ω, h₁ ω * h₂ ω ∂Q = technicalCorr u v w := by
    have hcov : cov[h₁, h₂; Q] = technicalCorr u v w := by
      rw [covariance_eval_multivariateGaussian hS 1 2]
      simp [technicalCovMatrix_def]
    have hsub := covariance_eq_sub hh₁.hasGaussianLaw.memLp_two hh₂.hasGaussianLaw.memLp_two
    have hm₁ : ∫ ω, h₁ ω ∂Q = 0 := by simp [hh₁.integral_eq]
    have hm₂ : ∫ ω, h₂ ω ∂Q = 0 := by simp [hh₂.integral_eq]
    rw [hcov, hm₁, hm₂, zero_mul, sub_zero] at hsub
    exact hsub.symm
  exact ⟨g, h₁, h₂, hG, hg, hh₁, hh₂, hgh₁, hgh₂, hh₁₂⟩

/-- Gaussian representation lemma: for `a ~ stdGaussian` and unit vectors `u, v, w`, the joint
distribution of `(⟪a, u⟫, ⟪a, v⟫, ⟪a, w⟫)` coincides with `(g, g', g'')` built from any
jointly Gaussian triple `(g, h₁, h₂)` with standard normal marginals, `g` independent of `h₁`
and `h₂`, and `E[h₁ h₂] = technicalCorr u v w`. -/
theorem technical_lemma {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {n : ℕ} {P : Measure Ω} {Q : Measure Ω'}
    {a : Ω → EuclideanSpace ℝ (Fin n)} (ha : HasLaw a (stdGaussian _) P)
    {u v w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {g h₁ h₂ : Ω' → ℝ}
    (hG : HasGaussianLaw (fun ω ↦ (g ω, h₁ ω, h₂ ω)) Q)
    (hg : HasLaw g (gaussianReal 0 1) Q)
    (hh₁ : HasLaw h₁ (gaussianReal 0 1) Q)
    (hh₂ : HasLaw h₂ (gaussianReal 0 1) Q)
    (hgh₁ : IndepFun g h₁ Q) (hgh₂ : IndepFun g h₂ Q)
    (hh₁₂ : ∫ ω, h₁ ω * h₂ ω ∂Q = technicalCorr u v w) :
    P.map (fun ω ↦ (⟪a ω, u⟫, ⟪a ω, v⟫, ⟪a ω, w⟫)) =
      Q.map (fun ω ↦ (g ω,
        ⟪u, v⟫ * g ω + Real.sqrt (1 - ⟪u, v⟫ ^ 2) * h₁ ω,
        ⟪u, w⟫ * g ω + Real.sqrt (1 - ⟪u, w⟫ ^ 2) * h₂ ω)) := by
  let s₁ : ℝ := Real.sqrt (1 - ⟪u, v⟫ ^ 2)
  let s₂ : ℝ := Real.sqrt (1 - ⟪u, w⟫ ^ 2)
  let L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    tripleEquivEuclidean.toContinuousLinearMap.comp
      ((innerSL ℝ u).prod ((innerSL ℝ v).prod (innerSL ℝ w)))
  let T₂ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((⟪u, v⟫ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
        (s₁ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).prod
      ((⟪u, w⟫ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
        (s₂ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))))
  let L₂ : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    tripleEquivEuclidean.toContinuousLinearMap.comp T₂
  let X : Ω → EuclideanSpace ℝ (Fin 3) := L₁ ∘ a
  let Y : Ω' → EuclideanSpace ℝ (Fin 3) := L₂ ∘ fun ω ↦ (g ω, h₁ ω, h₂ ω)
  have hX : HasGaussianLaw X P := ha.hasGaussianLaw.map L₁
  have hY : HasGaussianLaw Y Q := hG.map L₂
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have : IsGaussian (Q.map Y) := hY.isGaussian_map
  have hY_apply (k : Fin 3) (ω : Ω') :
      Y ω k = ![g ω, ⟪u, v⟫ * g ω + s₁ * h₁ ω, ⟪u, w⟫ * g ω + s₂ * h₂ ω] k := by
    fin_cases k <;> rfl
  have hY_mean (k : Fin 3) : Q[fun ω ↦ Y ω k] = 0 := by
    have hm₀ : ∫ ω, g ω ∂Q = 0 := by simp [hg.integral_eq]
    have hm₁ : ∫ ω, h₁ ω ∂Q = 0 := by simp [hh₁.integral_eq]
    have hm₂ : ∫ ω, h₂ ω ∂Q = 0 := by simp [hh₂.integral_eq]
    have hi₀ : Integrable g Q := hg.hasGaussianLaw.integrable
    have hi₁ : Integrable h₁ Q := hh₁.hasGaussianLaw.integrable
    have hi₂ : Integrable h₂ Q := hh₂.hasGaussianLaw.integrable
    simp_rw [hY_apply]
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact hm₀
    · rw [integral_add (hi₀.const_mul _) (hi₁.const_mul _),
        integral_const_mul, integral_const_mul, hm₀, hm₁, mul_zero, mul_zero, add_zero]
    · rw [integral_add (hi₀.const_mul _) (hi₂.const_mul _),
        integral_const_mul, integral_const_mul, hm₀, hm₂, mul_zero, mul_zero, add_zero]
  have hXY : P.map X = Q.map Y := by
    apply IsGaussian.ext
    · have hmeanP : (P.map X)[id] = 0 := by
        have hmap : P.map X = (stdGaussian (EuclideanSpace ℝ (Fin n))).map L₁ := by
          rw [← ha.map_eq]
          exact (AEMeasurable.map_map_of_aemeasurable
            (L₁.continuous.measurable.aemeasurable) ha.aemeasurable).symm
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
        have hidInt : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
          (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))).hasGaussianLaw.integrable
        change ∫ x, L₁ (id x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0
        rw [L₁.integral_comp_comm hidInt]
        simp only [id_eq]
        rw [integral_id_stdGaussian, map_zero]
      have hmeanQ : (Q.map Y)[id] = 0 := by
        rw [integral_map hY.aemeasurable (by fun_prop)]
        simp only [id_eq]
        ext i
        have hcoord (y : EuclideanSpace ℝ (Fin 3)) :
            y i = innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) y := by
          simp [EuclideanSpace.inner_single_left]
        rw [hcoord, ← (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).integral_comp_comm
          hY.integrable]
        simp_rw [← hcoord]
        simpa using hY_mean i
      rw [hmeanP, hmeanQ]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        fun i j ↦ ?_
      simp only [ContinuousLinearMap.toBilinForm_apply, OrthonormalBasis.coe_toBasis]
      have hcoordX (k : Fin 3) : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ⟪EuclideanSpace.basisFun (Fin 3) ℝ k, x⟫) ∘ X =
          fun ω ↦ ⟪![u, v, w] k, a ω⟫ := by
        ext ω
        rw [Function.comp_apply, EuclideanSpace.basisFun_inner]
        fin_cases k <;> rfl
      have hY_mem (k : Fin 3) : MemLp (fun ω ↦ Y ω k) 2 Q := by
        have hcoord : (fun ω ↦ Y ω k) =
            (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)) ∘ Y := by
          ext ω; simp [EuclideanSpace.inner_single_left]
        rw [hcoord]
        exact (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).comp_memLp' hY.memLp_two
      have := hG.isProbabilityMeasure
      have hg2 : ∫ ω, g ω ^ 2 ∂Q = 1 := integral_sq_of_hasLaw_stdGaussianReal hg
      have hh12 : ∫ ω, h₁ ω ^ 2 ∂Q = 1 := integral_sq_of_hasLaw_stdGaussianReal hh₁
      have hh22 : ∫ ω, h₂ ω ^ 2 ∂Q = 1 := integral_sq_of_hasLaw_stdGaussianReal hh₂
      have hgh1_int : ∫ ω, g ω * h₁ ω ∂Q = 0 := by
        have hcov := hgh₁.covariance_eq_zero
          hg.hasGaussianLaw.memLp_two hh₁.hasGaussianLaw.memLp_two
        have hm₀ : ∫ ω, g ω ∂Q = 0 := by simp [hg.integral_eq]
        have hm₁ : ∫ ω, h₁ ω ∂Q = 0 := by simp [hh₁.integral_eq]
        rw [covariance_eq_sub hg.hasGaussianLaw.memLp_two hh₁.hasGaussianLaw.memLp_two,
          hm₀, hm₁, mul_zero, sub_zero] at hcov
        exact hcov
      have hgh2_int : ∫ ω, g ω * h₂ ω ∂Q = 0 := by
        have hcov := hgh₂.covariance_eq_zero
          hg.hasGaussianLaw.memLp_two hh₂.hasGaussianLaw.memLp_two
        have hm₀ : ∫ ω, g ω ∂Q = 0 := by simp [hg.integral_eq]
        have hm₂ : ∫ ω, h₂ ω ∂Q = 0 := by simp [hh₂.integral_eq]
        rw [covariance_eq_sub hg.hasGaussianLaw.memLp_two hh₂.hasGaussianLaw.memLp_two,
          hm₀, hm₂, mul_zero, sub_zero] at hcov
        exact hcov
      have hm_g : MemLp g 2 Q := hg.hasGaussianLaw.memLp_two
      have hm_h1 : MemLp h₁ 2 Q := hh₁.hasGaussianLaw.memLp_two
      have hm_h2 : MemLp h₂ 2 Q := hh₂.hasGaussianLaw.memLp_two
      have hi_gg : Integrable (fun ω ↦ g ω * g ω) Q := hm_g.integrable_mul hm_g
      have hi_gh1 : Integrable (fun ω ↦ g ω * h₁ ω) Q := hm_g.integrable_mul hm_h1
      have hi_gh2 : Integrable (fun ω ↦ g ω * h₂ ω) Q := hm_g.integrable_mul hm_h2
      have hi_h1h1 : Integrable (fun ω ↦ h₁ ω * h₁ ω) Q := hm_h1.integrable_mul hm_h1
      have hi_h2h2 : Integrable (fun ω ↦ h₂ ω * h₂ ω) Q := hm_h2.integrable_mul hm_h2
      have hi_h1h2 : Integrable (fun ω ↦ h₁ ω * h₂ ω) Q := hm_h1.integrable_mul hm_h2
      have hs1 : s₁ ^ 2 = 1 - ⟪u, v⟫ ^ 2 :=
        Real.sq_sqrt (one_sub_inner_sq_nonneg hu hv)
      have hs2 : s₂ ^ 2 = 1 - ⟪u, w⟫ ^ 2 :=
        Real.sq_sqrt (one_sub_inner_sq_nonneg hu hw)
      have hs12 : s₁ * s₂ * technicalCorr u v w = ⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫ :=
        sqrt_mul_sqrt_mul_technicalCorr hu hv hw
      have hgg : ∫ ω, g ω * g ω ∂Q = 1 := by simpa [sq] using hg2
      have hh11 : ∫ ω, h₁ ω * h₁ ω ∂Q = 1 := by simpa [sq] using hh12
      have hh22 : ∫ ω, h₂ ω * h₂ ω ∂Q = 1 := by simpa [sq] using hh22
      have hh1g : ∫ ω, h₁ ω * g ω ∂Q = 0 := by simpa [mul_comm] using hgh1_int
      have hh2g : ∫ ω, h₂ ω * g ω ∂Q = 0 := by simpa [mul_comm] using hgh2_int
      have hh21 : ∫ ω, h₂ ω * h₁ ω ∂Q = technicalCorr u v w := by
        simpa [mul_comm] using hh₁₂
      have hcov_pair (p q : Fin 3) :
          covarianceBilin (P.map X)
              (EuclideanSpace.basisFun (Fin 3) ℝ p)
              (EuclideanSpace.basisFun (Fin 3) ℝ q) =
            covarianceBilin (Q.map Y)
              (EuclideanSpace.basisFun (Fin 3) ℝ p)
              (EuclideanSpace.basisFun (Fin 3) ℝ q) ↔
            ⟪![u, v, w] p, ![u, v, w] q⟫ = ∫ ω, Y ω p * Y ω q ∂Q := by
        have hX_pq : covarianceBilin (P.map X)
            (EuclideanSpace.basisFun (Fin 3) ℝ p)
            (EuclideanSpace.basisFun (Fin 3) ℝ q) = ⟪![u, v, w] p, ![u, v, w] q⟫ := by
          rw [covarianceBilin_apply_eq_cov (HasLaw.id (μ := P.map X)).hasGaussianLaw.memLp_two,
            covariance_map (by fun_prop) (by fun_prop) hX.aemeasurable, hcoordX p, hcoordX q]
          change cov[(fun z ↦ ⟪![u, v, w] p, z⟫) ∘ a,
            (fun z ↦ ⟪![u, v, w] q, z⟫) ∘ a; P] = ⟪![u, v, w] p, ![u, v, w] q⟫
          rw [← covariance_map (by fun_prop) (by fun_prop) ha.aemeasurable, ha.map_eq,
            ← covarianceBilin_apply_eq_cov
              (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))).hasGaussianLaw.memLp_two,
            covarianceBilin_stdGaussian, innerSL_apply_apply]
        have hY_pq : covarianceBilin (Q.map Y)
            (EuclideanSpace.basisFun (Fin 3) ℝ p)
            (EuclideanSpace.basisFun (Fin 3) ℝ q) = ∫ ω, Y ω p * Y ω q ∂Q := by
          rw [covarianceBilin_apply_eq_cov (HasLaw.id (μ := Q.map Y)).hasGaussianLaw.memLp_two,
            covariance_map (by fun_prop) (by fun_prop) hY.aemeasurable]
          have hc1 : (fun x : EuclideanSpace ℝ (Fin 3) ↦
              ⟪EuclideanSpace.basisFun (Fin 3) ℝ p, x⟫) ∘ Y = fun ω ↦ Y ω p := by
            ext ω
            rw [Function.comp_apply, EuclideanSpace.basisFun_inner]
          have hc2 : (fun x : EuclideanSpace ℝ (Fin 3) ↦
              ⟪EuclideanSpace.basisFun (Fin 3) ℝ q, x⟫) ∘ Y = fun ω ↦ Y ω q := by
            ext ω
            rw [Function.comp_apply, EuclideanSpace.basisFun_inner]
          rw [hc1, hc2, covariance_eq_sub (hY_mem p) (hY_mem q),
            hY_mean p, hY_mean q, zero_mul, sub_zero]
          simp only [Pi.mul_apply]
        rw [hX_pq, hY_pq]
      rw [hcov_pair i j]
      simp_rw [hY_apply]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · simp [hgg, hu]
      · have hexp : (fun ω ↦ g ω * (⟪u, v⟫ * g ω + s₁ * h₁ ω)) =
            fun ω ↦ ⟪u, v⟫ * (g ω * g ω) + s₁ * (g ω * h₁ ω) := by
          ext ω; ring
        rw [hexp, integral_add (hi_gg.const_mul _) (hi_gh1.const_mul _),
          integral_const_mul, integral_const_mul, hgg, hgh1_int]
        ring
      · have hexp : (fun ω ↦ g ω * (⟪u, w⟫ * g ω + s₂ * h₂ ω)) =
            fun ω ↦ ⟪u, w⟫ * (g ω * g ω) + s₂ * (g ω * h₂ ω) := by
          ext ω; ring
        rw [hexp, integral_add (hi_gg.const_mul _) (hi_gh2.const_mul _),
          integral_const_mul, integral_const_mul, hgg, hgh2_int]
        ring
      · have hexp : (fun ω ↦ (⟪u, v⟫ * g ω + s₁ * h₁ ω) * g ω) =
            fun ω ↦ ⟪u, v⟫ * (g ω * g ω) + s₁ * (h₁ ω * g ω) := by
          ext ω; ring
        have h_hg1 : Integrable (fun ω ↦ h₁ ω * g ω) Q := by simpa [mul_comm] using hi_gh1
        rw [hexp, integral_add (hi_gg.const_mul _) (h_hg1.const_mul _),
          integral_const_mul, integral_const_mul, hgg, hh1g, real_inner_comm]
        ring
      · simp only [real_inner_self_eq_norm_sq, hv]
        have hexp : (fun ω ↦ (⟪u, v⟫ * g ω + s₁ * h₁ ω) * (⟪u, v⟫ * g ω + s₁ * h₁ ω)) =
            fun ω ↦ (⟪u, v⟫ ^ 2 * (g ω * g ω) + s₁ ^ 2 * (h₁ ω * h₁ ω)) +
              2 * ⟪u, v⟫ * s₁ * (g ω * h₁ ω) := by
          ext ω; ring
        have hint1 : Integrable (fun ω ↦ ⟪u, v⟫ ^ 2 * (g ω * g ω) + s₁ ^ 2 * (h₁ ω * h₁ ω)) Q :=
          (hi_gg.const_mul _).add (hi_h1h1.const_mul _)
        rw [hexp, integral_add hint1 (hi_gh1.const_mul _),
          integral_add (hi_gg.const_mul _) (hi_h1h1.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, hgg, hh11, hgh1_int, hs1]
        norm_num
      · have hexp : (fun ω ↦ (⟪u, v⟫ * g ω + s₁ * h₁ ω) * (⟪u, w⟫ * g ω + s₂ * h₂ ω)) =
            fun ω ↦ (⟪u, v⟫ * ⟪u, w⟫ * (g ω * g ω) + s₁ * s₂ * (h₁ ω * h₂ ω)) +
              (⟪u, v⟫ * s₂ * (g ω * h₂ ω) + s₁ * ⟪u, w⟫ * (h₁ ω * g ω)) := by
          ext ω; ring
        have h_hg1 : Integrable (fun ω ↦ h₁ ω * g ω) Q := by simpa [mul_comm] using hi_gh1
        have hint1 : Integrable
            (fun ω ↦ ⟪u, v⟫ * ⟪u, w⟫ * (g ω * g ω) + s₁ * s₂ * (h₁ ω * h₂ ω)) Q :=
          (hi_gg.const_mul _).add (hi_h1h2.const_mul _)
        have hint2 : Integrable
            (fun ω ↦ ⟪u, v⟫ * s₂ * (g ω * h₂ ω) + s₁ * ⟪u, w⟫ * (h₁ ω * g ω)) Q :=
          (hi_gh2.const_mul _).add (h_hg1.const_mul _)
        rw [hexp, integral_add hint1 hint2,
          integral_add (hi_gg.const_mul _) (hi_h1h2.const_mul _),
          integral_add (hi_gh2.const_mul _) (h_hg1.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          hgg, hh₁₂, hgh2_int, hh1g, hs12]
        ring
      · have hexp : (fun ω ↦ (⟪u, w⟫ * g ω + s₂ * h₂ ω) * g ω) =
            fun ω ↦ ⟪u, w⟫ * (g ω * g ω) + s₂ * (h₂ ω * g ω) := by
          ext ω; ring
        have h_hg2 : Integrable (fun ω ↦ h₂ ω * g ω) Q := by simpa [mul_comm] using hi_gh2
        rw [hexp, integral_add (hi_gg.const_mul _) (h_hg2.const_mul _),
          integral_const_mul, integral_const_mul, hgg, hh2g, real_inner_comm]
        ring
      · have hexp : (fun ω ↦ (⟪u, w⟫ * g ω + s₂ * h₂ ω) * (⟪u, v⟫ * g ω + s₁ * h₁ ω)) =
            fun ω ↦ (⟪u, w⟫ * ⟪u, v⟫ * (g ω * g ω) + s₁ * s₂ * (h₂ ω * h₁ ω)) +
              (⟪u, w⟫ * s₁ * (g ω * h₁ ω) + s₂ * ⟪u, v⟫ * (h₂ ω * g ω)) := by
          ext ω; ring
        have h_h21 : Integrable (fun ω ↦ h₂ ω * h₁ ω) Q := by simpa [mul_comm] using hi_h1h2
        have h_hg2 : Integrable (fun ω ↦ h₂ ω * g ω) Q := by simpa [mul_comm] using hi_gh2
        have hint1 : Integrable
            (fun ω ↦ ⟪u, w⟫ * ⟪u, v⟫ * (g ω * g ω) + s₁ * s₂ * (h₂ ω * h₁ ω)) Q :=
          (hi_gg.const_mul _).add (h_h21.const_mul _)
        have hint2 : Integrable
            (fun ω ↦ ⟪u, w⟫ * s₁ * (g ω * h₁ ω) + s₂ * ⟪u, v⟫ * (h₂ ω * g ω)) Q :=
          (hi_gh1.const_mul _).add (h_hg2.const_mul _)
        rw [hexp, integral_add hint1 hint2,
          integral_add (hi_gg.const_mul _) (h_h21.const_mul _),
          integral_add (hi_gh1.const_mul _) (h_hg2.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          hgg, hh21, hgh1_int, hh2g, hs12, real_inner_comm v w]
        ring
      · simp only [real_inner_self_eq_norm_sq, hw]
        have hexp : (fun ω ↦ (⟪u, w⟫ * g ω + s₂ * h₂ ω) * (⟪u, w⟫ * g ω + s₂ * h₂ ω)) =
            fun ω ↦ (⟪u, w⟫ ^ 2 * (g ω * g ω) + s₂ ^ 2 * (h₂ ω * h₂ ω)) +
              2 * ⟪u, w⟫ * s₂ * (g ω * h₂ ω) := by
          ext ω; ring
        have hint1 : Integrable (fun ω ↦ ⟪u, w⟫ ^ 2 * (g ω * g ω) + s₂ ^ 2 * (h₂ ω * h₂ ω)) Q :=
          (hi_gg.const_mul _).add (hi_h2h2.const_mul _)
        rw [hexp, integral_add hint1 (hi_gh2.const_mul _),
          integral_add (hi_gg.const_mul _) (hi_h2h2.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, hgg, hh22, hgh2_int, hs2]
        norm_num
  have hpush := congrArg (Measure.map tripleEquivEuclidean.symm) hXY
  have hL : (P.map X).map tripleEquivEuclidean.symm =
      P.map (fun ω ↦ (⟪a ω, u⟫, ⟪a ω, v⟫, ⟪a ω, w⟫)) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      tripleEquivEuclidean.symm.continuous.measurable.aemeasurable hX.aemeasurable]
    congr 1
    funext ω
    change tripleEquivEuclidean.symm
      (tripleEquivEuclidean (innerSL ℝ u (a ω), innerSL ℝ v (a ω), innerSL ℝ w (a ω))) = _
    rw [tripleEquivEuclidean.symm_apply_apply]
    simp [real_inner_comm]
  have hR : (Q.map Y).map tripleEquivEuclidean.symm =
      Q.map (fun ω ↦ (g ω,
        ⟪u, v⟫ * g ω + Real.sqrt (1 - ⟪u, v⟫ ^ 2) * h₁ ω,
        ⟪u, w⟫ * g ω + Real.sqrt (1 - ⟪u, w⟫ ^ 2) * h₂ ω)) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      tripleEquivEuclidean.symm.continuous.measurable.aemeasurable hY.aemeasurable]
    congr 1
  rw [hL, hR] at hpush
  exact hpush

end TechnicalLemma

/-! ### Gaussian exponential-quadratic and mixed fourth moments -/

section GaussianMoments

/-- Gaussian exponential-quadratic integral: `E[exp (-c g²)] = (2c + 1) ^ (-1 / 2)` for
`g ~ N(0, 1)` and `0 ≤ c`. -/
theorem integral_exp_neg_mul_sq_gaussianReal {c : ℝ} (hc : 0 ≤ c) :
    ∫ t : ℝ, Real.exp (-c * t ^ 2) ∂gaussianReal 0 1 = (2 * c + 1) ^ (-1 / 2 : ℝ) := by
  have hlt : 2 * (-1 : ℝ) * c < 1 := by linarith
  have hmgf := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := c) (t := -1) hlt
  rw [mgf] at hmgf
  convert hmgf using 2
  · ext t; ring_nf
  · ring

/-- Weighted Gaussian exponential-quadratic integral:
`E[g² exp (-c g²)] = (2c + 1) ^ (-3 / 2)` for `g ~ N(0, 1)` and `0 ≤ c`. -/
theorem integral_sq_mul_exp_neg_mul_sq_gaussianReal {c : ℝ} (hc : 0 ≤ c) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-c * t ^ 2) ∂gaussianReal 0 1 =
      (2 * c + 1) ^ (-3 / 2 : ℝ) := by
  let s : ℝ := Real.sqrt (2 * c + 1)
  have hpos : 0 < 2 * c + 1 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 2 * c + 1 := Real.sq_sqrt hpos.le
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hrew : (fun t : ℝ ↦ gaussianPDFReal 0 1 t • (t ^ 2 * Real.exp (-c * t ^ 2))) =
      fun t : ℝ ↦ s⁻¹ ^ 2 * (gaussianPDFReal 0 1 (s * t) * (s * t) ^ 2) := by
    ext t
    simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    have hexp : -(t ^ 2) / 2 + (-c * t ^ 2) = -((s * t) ^ 2) / 2 := by
      have : (s * t) ^ 2 = (2 * c + 1) * t ^ 2 := by rw [mul_pow, hs_sq]
      linarith
    calc
      (√(2 * π))⁻¹ * Real.exp (-(t ^ 2) / 2) * (t ^ 2 * Real.exp (-c * t ^ 2))
        = (√(2 * π))⁻¹ * (t ^ 2 * (Real.exp (-(t ^ 2) / 2) * Real.exp (-c * t ^ 2))) := by
            ring
      _ = (√(2 * π))⁻¹ * (t ^ 2 * Real.exp (-((s * t) ^ 2) / 2)) := by
            rw [← Real.exp_add, hexp]
      _ = s⁻¹ ^ 2 * ((√(2 * π))⁻¹ * Real.exp (-((s * t) ^ 2) / 2) * (s * t) ^ 2) := by
            have hs0 : s ≠ 0 := hs_pos.ne'
            field_simp
  rw [hrew, integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ gaussianPDFReal 0 1 u * u ^ 2) s,
    smul_eq_mul, abs_inv, abs_of_pos hs_pos]
  have hgauss : ∫ u : ℝ, gaussianPDFReal 0 1 u * u ^ 2 = 1 := by
    have h1 := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
      (f := fun u : ℝ ↦ u ^ 2) one_ne_zero
    simp only [smul_eq_mul] at h1
    rw [← h1, TauCeti.Probability.integral_sq_gaussianReal 0 1]
    simp
  rw [hgauss, mul_one]
  calc
    s⁻¹ ^ 2 * s⁻¹ = s⁻¹ ^ 3 := by ring
    _ = ((2 * c + 1) ^ (1 / 2 : ℝ))⁻¹ ^ 3 := by dsimp only [s]; rw [Real.sqrt_eq_rpow]
    _ = ((2 * c + 1) ^ (-(1 / 2 : ℝ))) ^ 3 := by rw [Real.rpow_neg hpos.le]
    _ = (2 * c + 1) ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        norm_num

/-- In a jointly Gaussian triple `(g, h₁, h₂)` with standard normal marginals, if `g` is
pairwise independent of `h₁` and `h₂`, then `g` is independent of the pair `(h₁, h₂)`. -/
theorem indepFun_fst_snd_pair {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {g h₁ h₂ : Ω' → ℝ}
    (hG : HasGaussianLaw (fun ω ↦ (g ω, h₁ ω, h₂ ω)) Q)
    (hg : HasLaw g (gaussianReal 0 1) Q)
    (hh₁ : HasLaw h₁ (gaussianReal 0 1) Q)
    (hh₂ : HasLaw h₂ (gaussianReal 0 1) Q)
    (hgh₁ : IndepFun g h₁ Q) (hgh₂ : IndepFun g h₂ Q) :
    IndepFun g (fun ω ↦ (h₁ ω, h₂ ω)) Q := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (Unit → ℝ) × (Fin 2 → ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (ContinuousLinearMap.pi fun j : Fin 2 ↦
        if j = 0 then (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        else (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hL_eq : (⇑L ∘ fun ω ↦ (g ω, h₁ ω, h₂ ω)) =
      fun ω ↦ (fun _ : Unit ↦ g ω, fun j : Fin 2 ↦ ![h₁ ω, h₂ ω] j) := by
    funext ω
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun j ↦ ?_)
    · simp [L]
    · fin_cases j <;> simp [L]
  have hXY : HasGaussianLaw (fun ω ↦ (fun _ : Unit ↦ g ω, fun j : Fin 2 ↦ ![h₁ ω, h₂ ω] j)) Q := by
    simpa only [hL_eq] using hG.map L
  have hind := hXY.indepFun_of_covariance_eval fun _ j ↦ by
    fin_cases j
    · exact hgh₁.covariance_eq_zero hg.hasGaussianLaw.memLp_two hh₁.hasGaussianLaw.memLp_two
    · exact hgh₂.covariance_eq_zero hg.hasGaussianLaw.memLp_two hh₂.hasGaussianLaw.memLp_two
  let φ₁ : (Unit → ℝ) → ℝ := fun f ↦ f ()
  let φ₂ : (Fin 2 → ℝ) → ℝ × ℝ := fun f ↦ (f 0, f 1)
  have hcomp := hind.comp (measurable_pi_apply ())
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  simpa [φ₁, φ₂, Function.comp_def] using hcomp

end GaussianMoments

end Papers.arxiv_2502_13263
