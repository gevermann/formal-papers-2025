module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María González-Calderón, María Jaenada,
   Leandro Pardo, "Robust statistical inference for accelerated life-tests with one-shot devices
   under log-logistic distributions", arXiv:2502.20467, https://arxiv.org/abs/2502.20467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_20467.SamplingConsistency

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Statistics.Asymptotic.MEstimator
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# General Parametric WMDPDE Asymptotic Normality

This module formalizes the score central limit theorem and Huber sandwich asymptotic normality in
standard Lean axioms for Proposition 2 and Appendices A.2–A.3 of
González-Calderón, Jaenada, and Pardo (`arXiv:2502.20467`):

1. **Estimating equations**: first-order critical-point equations for `paramWeightedDPDCore`
   (`γ > 0`) and `paramWeightedKL` (`γ = 0`).
2. **Score Lindeberg–Feller CLT**: positive semidefiniteness of `dpdJMatrix` and `dpdKMatrix`,
   and convergence in distribution of the normalized estimating equation to
   `N(0, dpdKMatrix w (p θ₀) (grad θ₀) γ)`.
3. **Bahadur expansion and Huber sandwich theorem**: asymptotic normality of global minimizers on
   compact parameter spaces `Θ` to `N(0, J_γ⁻¹ K_γ J_γ⁻¹)` for both `γ > 0` (DPD) and
   `γ = 0` (KL).

## Main declarations

* `Papers.arxiv_2502_20467.posSemidef_dpdJMatrix`, `posSemidef_dpdKMatrix`,
  `tendstoInDistribution_paramDPDScoreVec_of_hasLaw`, `tendstoInDistribution_paramDPDScoreVec`,
  `tendstoInDistribution_dpdMinimizer_of_hasLaw`, `tendstoInDistribution_dpdMinimizer`,
  `tendstoInDistribution_klMinimizer_of_hasLaw`, `tendstoInDistribution_klMinimizer`.

## Source correspondence

* Section 3: Proposition 2.
* Appendix A.2 and Appendix A.3.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2502_20467

section EstimatingEquations

private lemma hasFDerivAt_paramWeightedDPDCore {I : ℕ} {κ : Type*} [Fintype κ]
    {p : EuclideanSpace ℝ κ → Fin I → ℝ}
    {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1)
    (hderiv : ∀ θ i, HasFDerivAt (fun θ' ↦ p θ' i) (innerSL ℝ (grad θ i)) θ)
    (K n : Fin I → ℕ) (hK : ∀ i, 0 < K i) (hKtot : 0 < totalDevices K) {γ : ℝ} (hγ : 0 < γ)
    (θ : EuclideanSpace ℝ κ) :
    HasFDerivAt (paramWeightedDPDCore p K n γ)
      (innerSL ℝ (((γ + 1) / (totalDevices K : ℝ)) • paramDPDScoreVec p grad K n γ θ)) θ := by
  let term : Fin I → EuclideanSpace ℝ κ → ℝ := fun i θ' ↦
    ((K i : ℝ) / (totalDevices K : ℝ)) * dpdBernoulliCore γ (empFailureProp K n i) (p θ' i)
  have hterm (i : Fin I) : HasFDerivAt (term i)
      (innerSL ℝ ((((γ + 1) / (totalDevices K : ℝ)) * (((K i : ℝ) * p θ i - (n i : ℝ)) *
        ((p θ i) ^ (γ - 1) + (1 - p θ i) ^ (γ - 1)))) • grad θ i)) θ := by
    let F := p θ i
    let R := 1 - F
    have hF : 0 < F := (hp01 θ i).1
    have hR : 0 < R := sub_pos.mpr (hp01 θ i).2
    let f : ℝ → ℝ := fun q ↦ dpdBernoulliCore γ (empFailureProp K n i) q
    have hf : HasDerivAt f ((γ + 1) * ((F - empFailureProp K n i) *
        (F ^ (γ - 1) + R ^ (γ - 1)))) F := by
      have hf1 : HasDerivAt (fun q : ℝ ↦ q ^ (γ + 1)) ((γ + 1) * F ^ ((γ + 1) - 1)) F :=
        Real.hasDerivAt_rpow_const (Or.inl hF.ne')
      have hf2 : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ (γ + 1))
          (((γ + 1) * R ^ ((γ + 1) - 1)) * (-1)) F := by
        have hsub_q : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) F :=
          ((hasDerivAt_id F).const_sub (1 : ℝ)).congr_deriv (by ring)
        exact (Real.hasDerivAt_rpow_const (Or.inl hR.ne')).comp F hsub_q
      have hf3 : HasDerivAt (fun q : ℝ ↦ q ^ γ) (γ * F ^ (γ - 1)) F :=
        Real.hasDerivAt_rpow_const (Or.inl hF.ne')
      have hf4 : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ γ) ((γ * R ^ (γ - 1)) * (-1)) F := by
        have hsub_q : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) F :=
          ((hasDerivAt_id F).const_sub (1 : ℝ)).congr_deriv (by ring)
        exact (Real.hasDerivAt_rpow_const (Or.inl hR.ne')).comp F hsub_q
      have hsub : HasDerivAt f ((γ + 1) * ((F - empFailureProp K n i) *
          (F ^ (γ - 1) + R ^ (γ - 1)))) F := by
        let g : ℝ → ℝ := fun q ↦ q ^ (γ + 1) + (1 - q) ^ (γ + 1) -
          ((γ + 1) / γ) * (empFailureProp K n i * q ^ γ +
            (1 - empFailureProp K n i) * (1 - q) ^ γ)
        have hraw : HasDerivAt g (((γ + 1) * F ^ ((γ + 1) - 1) +
            ((γ + 1) * R ^ ((γ + 1) - 1)) * (-1)) -
            ((γ + 1) / γ) * (empFailureProp K n i * (γ * F ^ (γ - 1)) +
              (1 - empFailureProp K n i) * ((γ * R ^ (γ - 1)) * (-1)))) F :=
          (hf1.add hf2).sub (((hf3.const_mul (empFailureProp K n i)).add
            (hf4.const_mul (1 - empFailureProp K n i))).const_mul ((γ + 1) / γ))
        refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).congr_deriv ?_
        · dsimp only [f, g]; rw [dpdBernoulliCore_def]
        · have heq1 : (γ + 1) - 1 = γ := by ring
          have heq2 : F ^ γ = F * F ^ (γ - 1) := by
            rw [← Real.rpow_one_add' hF.le (by linarith : (1 : ℝ) + (γ - 1) ≠ 0)]
            ring_nf
          have heq3 : R ^ γ = R * R ^ (γ - 1) := by
            rw [← Real.rpow_one_add' hR.le (by linarith : (1 : ℝ) + (γ - 1) ≠ 0)]
            ring_nf
          rw [heq1, heq2, heq3]
          field_simp [hγ.ne']
          dsimp only [R]; ring
      exact hsub
    have hcomp := (hf.comp_hasFDerivAt θ (hderiv θ i)).const_mul ((K i : ℝ) / (totalDevices K : ℝ))
    refine hcomp.congr_fderiv ?_
    ext v
    have hKi : (K i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK i)).ne'
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left, empFailureProp_def]
    field_simp [hKi]
    dsimp only [F, R]; ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have hfun : (∑ i : Fin I, term i) = paramWeightedDPDCore p K n γ := by
    ext θ'; simp [paramWeightedDPDCore_def, Finset.sum_apply, term]
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
    paramDPDScoreVec_def, real_inner_smul_left, sum_inner,
    Finset.mul_sum, ← mul_assoc]

private lemma paramDPDScoreVec_eq_zero_of_isLocalMin_paramWeightedDPDCore {I : ℕ} {κ : Type*}
    [Fintype κ] {p : EuclideanSpace ℝ κ → Fin I → ℝ}
    {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1)
    (hderiv : ∀ θ i, HasFDerivAt (fun θ' ↦ p θ' i) (innerSL ℝ (grad θ i)) θ)
    (K n : Fin I → ℕ) (hK : ∀ i, 0 < K i) (hKtot : 0 < totalDevices K) {γ : ℝ} (hγ : 0 < γ)
    {θ₀ : EuclideanSpace ℝ κ} (hmin : IsLocalMin (paramWeightedDPDCore p K n γ) θ₀) :
    paramDPDScoreVec p grad K n γ θ₀ = 0 := by
  have hf := hasFDerivAt_paramWeightedDPDCore hp01 hderiv K n hK hKtot hγ θ₀
  have h0 : innerSL ℝ (((γ + 1) / (totalDevices K : ℝ)) • paramDPDScoreVec p grad K n γ θ₀) =
      0 := hmin.hasFDerivAt_eq_zero hf
  let s := ((γ + 1) / (totalDevices K : ℝ)) • paramDPDScoreVec p grad K n γ θ₀
  have hself : ⟪s, s⟫ = 0 := by
    change (innerSL ℝ s) s = 0
    rw [h0]
    rfl
  have hvec : s = 0 := inner_self_eq_zero.mp hself
  have hc : (γ + 1) / (totalDevices K : ℝ) ≠ 0 := by positivity
  exact (smul_eq_zero.mp hvec).resolve_left hc

private lemma hasFDerivAt_paramWeightedKL {I : ℕ} {κ : Type*} [Fintype κ]
    {p : EuclideanSpace ℝ κ → Fin I → ℝ}
    {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1)
    (hderiv : ∀ θ i, HasFDerivAt (fun θ' ↦ p θ' i) (innerSL ℝ (grad θ i)) θ)
    (K n : Fin I → ℕ) (hK : ∀ i, 0 < K i) (hKtot : 0 < totalDevices K)
    (θ : EuclideanSpace ℝ κ) :
    HasFDerivAt (paramWeightedKL p K n)
      (innerSL ℝ ((1 / (totalDevices K : ℝ)) • paramDPDScoreVec p grad K n 0 θ)) θ := by
  let term : Fin I → EuclideanSpace ℝ κ → ℝ := fun i θ' ↦
    ((K i : ℝ) / (totalDevices K : ℝ)) * bernoulliKL (empFailureProp K n i) (p θ' i)
  have hterm (i : Fin I) : HasFDerivAt (term i)
      (innerSL ℝ (((1 / (totalDevices K : ℝ)) * (((K i : ℝ) * p θ i - (n i : ℝ)) *
        ((p θ i) ^ ((0 : ℝ) - 1) + (1 - p θ i) ^ ((0 : ℝ) - 1)))) • grad θ i)) θ := by
    let F := p θ i
    let R := 1 - F
    have hF : 0 < F := (hp01 θ i).1
    have hR : 0 < R := sub_pos.mpr (hp01 θ i).2
    let p_emp : ℝ := empFailureProp K n i
    let f : ℝ → ℝ := fun q ↦ bernoulliKL p_emp q
    have hf1 : HasDerivAt (fun q : ℝ ↦ p_emp * Real.log (p_emp / q))
        (-p_emp / F) F := by
      by_cases hp0 : p_emp = 0
      · simp only [hp0, zero_mul, neg_zero, zero_div]
        exact hasDerivAt_const F 0
      · have hdiv : HasDerivAt (fun q : ℝ ↦ p_emp / q) (-p_emp / F ^ 2) F := by
          have hd : HasDerivAt (fun q : ℝ ↦ p_emp / q) ((0 * F - p_emp * 1) / F ^ 2) F :=
            (hasDerivAt_const F p_emp).div (hasDerivAt_id F) hF.ne'
          refine hd.congr_deriv ?_
          ring
        have hlog := (Real.hasDerivAt_log (div_ne_zero hp0 hF.ne')).comp F hdiv
        refine (hlog.const_mul p_emp).congr_deriv ?_
        field_simp [hF.ne', hp0]
    have hf2 : HasDerivAt (fun q : ℝ ↦ (1 - p_emp) * Real.log ((1 - p_emp) / (1 - q)))
        ((1 - p_emp) / R) F := by
      by_cases hp1 : 1 - p_emp = 0
      · simp only [hp1, zero_mul, zero_div]
        exact hasDerivAt_const F 0
      · have hsub_q : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) F :=
          ((hasDerivAt_id F).const_sub (1 : ℝ)).congr_deriv (by ring)
        have hdiv : HasDerivAt (fun q : ℝ ↦ (1 - p_emp) / (1 - q))
            (-((1 - p_emp) * (-1)) / R ^ 2) F := by
          have hd : HasDerivAt (fun q : ℝ ↦ (1 - p_emp) / (1 - q))
              ((0 * (1 - F) - (1 - p_emp) * (-1)) / (1 - F) ^ 2) F :=
            (hasDerivAt_const F (1 - p_emp)).div hsub_q hR.ne'
          refine hd.congr_deriv ?_
          dsimp only [R]; ring
        have hlog := (Real.hasDerivAt_log (div_ne_zero hp1 hR.ne')).comp F hdiv
        refine (hlog.const_mul (1 - p_emp)).congr_deriv ?_
        field_simp [hR.ne', hp1]
    have hf : HasDerivAt f ((F - p_emp) * (F ^ ((0 : ℝ) - 1) + R ^ ((0 : ℝ) - 1))) F := by
      let g : ℝ → ℝ := fun q ↦
        p_emp * Real.log (p_emp / q) + (1 - p_emp) * Real.log ((1 - p_emp) / (1 - q))
      have hadd : HasDerivAt g (-p_emp / F + (1 - p_emp) / R) F := hf1.add hf2
      refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).congr_deriv ?_
      · dsimp only [f, g]; exact (bernoulliKL_def p_emp q).symm
      · rw [zero_sub, Real.rpow_neg_one, Real.rpow_neg_one]
        have hsum : F + R = 1 := by dsimp only [R]; ring
        field_simp [hF.ne', hR.ne']
        linarith [hsum]
    have hcomp := (hf.comp_hasFDerivAt θ (hderiv θ i)).const_mul ((K i : ℝ) / (totalDevices K : ℝ))
    refine hcomp.congr_fderiv ?_
    ext v
    have hKi : (K i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK i)).ne'
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left, p_emp, empFailureProp_def]
    field_simp [hKi]
    dsimp only [F, R]; ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have hfun : (∑ i : Fin I, term i) = paramWeightedKL p K n := by
    ext θ'; simp [paramWeightedKL_def, Finset.sum_apply, term]
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
    paramDPDScoreVec_def, real_inner_smul_left, sum_inner,
    Finset.mul_sum, ← mul_assoc]

private lemma paramDPDScoreVec_eq_zero_of_isLocalMin_paramWeightedKL {I : ℕ} {κ : Type*} [Fintype κ]
    {p : EuclideanSpace ℝ κ → Fin I → ℝ}
    {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1)
    (hderiv : ∀ θ i, HasFDerivAt (fun θ' ↦ p θ' i) (innerSL ℝ (grad θ i)) θ)
    (K n : Fin I → ℕ) (hK : ∀ i, 0 < K i) (hKtot : 0 < totalDevices K)
    {θ₀ : EuclideanSpace ℝ κ} (hmin : IsLocalMin (paramWeightedKL p K n) θ₀) :
    paramDPDScoreVec p grad K n 0 θ₀ = 0 := by
  have hf := hasFDerivAt_paramWeightedKL hp01 hderiv K n hK hKtot θ₀
  have h0 : innerSL ℝ ((1 / (totalDevices K : ℝ)) • paramDPDScoreVec p grad K n 0 θ₀) = 0 :=
    hmin.hasFDerivAt_eq_zero hf
  let s := (1 / (totalDevices K : ℝ)) • paramDPDScoreVec p grad K n 0 θ₀
  have hself : ⟪s, s⟫ = 0 := by
    change (innerSL ℝ s) s = 0
    rw [h0]
    rfl
  have hvec : s = 0 := inner_self_eq_zero.mp hself
  have hc : (1 : ℝ) / (totalDevices K : ℝ) ≠ 0 := by positivity
  exact (smul_eq_zero.mp hvec).resolve_left hc

end EstimatingEquations


section ScoreCLTAndMatrices

private lemma posSemidef_vecMulVec_self {κ : Type*} [Finite κ]
    (v : EuclideanSpace ℝ κ) : (Matrix.vecMulVec v.ofLp v.ofLp).PosSemidef := by
  classical
  have := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext a b
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have heq : star x ⬝ᵥ (Matrix.vecMulVec v.ofLp v.ofLp).mulVec x =
        (∑ a : κ, v.ofLp a * x a) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
        Finset.mul_sum, Finset.sum_mul, sq]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [heq]
    exact sq_nonneg _

private lemma posSemidef_sum_nonneg_smul_vecMulVec {I : ℕ} {κ : Type*} [Finite κ]
    (v : Fin I → EuclideanSpace ℝ κ) {c : Fin I → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (∑ i : Fin I, c i • Matrix.vecMulVec (v i).ofLp (v i).ofLp).PosSemidef := by
  classical
  have := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · change (∑ i : Fin I, c i • Matrix.vecMulVec (v i).ofLp (v i).ofLp)ᴴ =
      ∑ i : Fin I, c i • Matrix.vecMulVec (v i).ofLp (v i).ofLp
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_smul, star_trivial,
      (posSemidef_vecMulVec_self (v i)).isHermitian.eq]
  · simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hc i) ((posSemidef_vecMulVec_self (v i)).dotProduct_mulVec_nonneg x)

/-- Positive semidefiniteness of `dpdJMatrix w p grad γ` when `0 ≤ w i` and `0 < p i < 1`. -/
theorem posSemidef_dpdJMatrix {I : ℕ} {κ : Type*} [Finite κ]
    {w p : Fin I → ℝ} (grad : Fin I → EuclideanSpace ℝ κ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (γ : ℝ) :
    (dpdJMatrix w p grad γ).PosSemidef := by
  classical
  have := Fintype.ofFinite κ
  rw [dpdJMatrix_def]
  refine posSemidef_sum_nonneg_smul_vecMulVec grad fun i ↦ ?_
  have h1 := Real.rpow_pos_of_pos (hp i).1 (γ - 1)
  have h2 := Real.rpow_pos_of_pos (sub_pos.mpr (hp i).2) (γ - 1)
  have hwi := hw i
  positivity

/-- Positive semidefiniteness of `dpdKMatrix w p grad γ` when `0 ≤ w i` and `0 < p i < 1`. -/
theorem posSemidef_dpdKMatrix {I : ℕ} {κ : Type*} [Finite κ]
    {w p : Fin I → ℝ} (grad : Fin I → EuclideanSpace ℝ κ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (γ : ℝ) :
    (dpdKMatrix w p grad γ).PosSemidef := by
  classical
  have := Fintype.ofFinite κ
  rw [dpdKMatrix_def]
  refine posSemidef_sum_nonneg_smul_vecMulVec grad fun i ↦ ?_
  have hp0 := (hp i).1
  have hr0 := sub_pos.mpr (hp i).2
  have hwi := hw i
  positivity

private lemma transpose_dpdJMatrix {I : ℕ} {κ : Type*}
    (w p : Fin I → ℝ) (grad : Fin I → EuclideanSpace ℝ κ) (γ : ℝ) :
    (dpdJMatrix w p grad γ).transpose = dpdJMatrix w p grad γ := by
  rw [dpdJMatrix_def]
  ext a b
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Score Lindeberg–Feller central limit theorem** (`HasLaw` target form): under
`altSampleMeasure` at `θ₀`, the normalized estimating equation `√(totalDevices (K m) : ℝ) •
((totalDevices (K m) : ℝ)⁻¹ • paramDPDScoreVec p grad (K m) (failureCount (K m) ω) γ θ₀)`
converges in distribution to any random variable with centered multivariate Gaussian law
`N(0, dpdKMatrix w (p θ₀) (grad θ₀) γ)`. -/
theorem tendstoInDistribution_paramDPDScoreVec_of_hasLaw {I : ℕ} {κ Ω' : Type*}
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1) {θ₀ : EuclideanSpace ℝ κ} {w : Fin I → ℝ}
    (γ : ℝ) (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {Z : Ω' → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (multivariateGaussian 0 (dpdKMatrix w (p θ₀) (grad θ₀) γ)) P') :
    TendstoInDistribution (fun m (ω : DeviceSample (K m)) ↦
      √(totalDevices (K m) : ℝ) • ((totalDevices (K m) : ℝ)⁻¹ •
        paramDPDScoreVec p grad (K m) (failureCount (K m) ω) γ θ₀))
      atTop Z (fun m ↦ altSampleMeasure
        (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m)) P' := by
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  have hS_psd : (dpdKMatrix w (p θ₀) (grad θ₀) γ).PosSemidef :=
    posSemidef_dpdKMatrix (grad θ₀) hw_nn (fun i ↦ hp01 θ₀ i) γ
  let p_unit : Fin I → unitInterval := fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩
  let P : (m : ℕ) → Measure (DeviceSample (K m)) := fun m ↦ altSampleMeasure p_unit (K m)
  let k : ℕ → ℕ := fun m ↦ totalDevices (K m)
  have hcard (m : ℕ) : Fintype.card ((i : Fin I) × Fin (K m i)) = k m := by
    simp [k, totalDevices_def]
  let e (m : ℕ) : ((i : Fin I) × Fin (K m i)) ≃ Fin (k m) :=
    Fintype.equivFinOfCardEq (hcard m)
  let v_dir : Fin I → EuclideanSpace ℝ κ := fun i ↦
    ((p θ₀ i) ^ (γ - 1) + (1 - p θ₀ i) ^ (γ - 1)) • grad θ₀ i
  let X : (m : ℕ) → ℕ → DeviceSample (K m) → EuclideanSpace ℝ κ := fun m j ω ↦
    if hj : j < k m then
      let u := (e m).symm ⟨j, hj⟩
      ((√(k m : ℝ))⁻¹ * (p θ₀ u.1 - (ω u : ℝ))) • v_dir u.1
    else 0
  have hsum_eq (m : ℕ) (ω : DeviceSample (K m)) :
      ∑ j ∈ Finset.range (k m), X m j ω =
        √(totalDevices (K m) : ℝ) • ((totalDevices (K m) : ℝ)⁻¹ •
          paramDPDScoreVec p grad (K m) (failureCount (K m) ω) γ θ₀) := by
    have hre : ∑ j ∈ Finset.range (k m), X m j ω =
        ∑ j : Fin (k m), ((√(k m : ℝ))⁻¹ * (p θ₀ ((e m).symm j).1 -
          (ω ((e m).symm j) : ℝ))) • v_dir ((e m).symm j).1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [X]
      rw [dite_eq_left j.isLt]
    rw [hre, Equiv.sum_comp (e m).symm (fun u ↦ ((√(k m : ℝ))⁻¹ *
      (p θ₀ u.1 - (ω u : ℝ))) • v_dir u.1), Fintype.sum_sigma]
    have hsqrt_pos : 0 < √(k m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hKtot_pos m))
    have hscale : (√(k m : ℝ))⁻¹ = √(totalDevices (K m) : ℝ) * (totalDevices (K m) : ℝ)⁻¹ := by
      have hsq : √(k m : ℝ) * √(k m : ℝ) = (k m : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      change (√(k m : ℝ))⁻¹ = √(k m : ℝ) * (k m : ℝ)⁻¹
      calc
        (√(k m : ℝ))⁻¹ = √(k m : ℝ) * ((√(k m : ℝ))⁻¹ * (√(k m : ℝ))⁻¹) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
        _ = √(k m : ℝ) * (k m : ℝ)⁻¹ := by
          rw [← mul_inv, hsq]
    rw [smul_smul, ← hscale, paramDPDScoreVec_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.sum_smul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Nat.cast_sum, ← failureCount_def, v_dir, smul_smul]
    congr 1; ring
  have hLp (m : ℕ) {j : ℕ} (hj : j < k m) : MemLp (X m j) 2 (P m) := by
    let u := (e m).symm ⟨j, hj⟩
    have hmeas : Measurable (X m j) := by
      have heq : X m j = fun ω ↦ ((√(k m : ℝ))⁻¹ * (p θ₀ u.1 - (ω u : ℝ))) • v_dir u.1 := by
        ext ω; simp [X, hj, u]
      rw [heq]
      have hcast : Measurable (fun ω : DeviceSample (K m) ↦ (ω u : ℝ)) :=
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pi_apply u)
      exact ((measurable_const.sub hcast).const_mul (√(k m : ℝ))⁻¹).smul_const (v_dir u.1)
    refine MemLp.of_bound hmeas.aestronglyMeasurable ((√(k m : ℝ))⁻¹ * ‖v_dir u.1‖) ?_
    filter_upwards [ae_mem_zero_one_altSampleMeasure p_unit (K m)] with ω hω
    have heq : X m j ω = ((√(k m : ℝ))⁻¹ * (p θ₀ u.1 - (ω u : ℝ))) • v_dir u.1 := by
      simp [X, hj, u]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have habs : |p θ₀ u.1 - (ω u : ℝ)| ≤ 1 := by
      have hp0 := (hp01 θ₀ u.1).1
      have hp1 := (hp01 θ₀ u.1).2
      rcases hω u with h0 | h1
      · simp [h0, abs_of_pos hp0, hp1.le]
      · simp only [h1, Nat.cast_one]
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hp1)]
        linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) habs) (norm_nonneg _)
  have hindep (m : ℕ) : iIndepFun ((Finset.range (k m)).restrict (X m)) (P m) := by
    have hind_all : iIndepFun (fun u (ω : DeviceSample (K m)) ↦ ω u) (P m) := by
      dsimp only [P]; rw [altSampleMeasure_def]
      exact iIndepFun_pi (μ := fun u : (i : Fin I) × Fin (K m i) ↦ Ber((1 : ℕ), 0, p_unit u.1))
        fun _ ↦ measurable_id.aemeasurable
    let to_u : ↥(Finset.range (k m)) → (i : Fin I) × Fin (K m i) :=
      fun j ↦ (e m).symm ⟨j.1, Finset.mem_range.mp j.2⟩
    have hinj : Function.Injective to_u := by
      intro j₁ j₂ h
      exact Subtype.ext (congrArg Fin.val ((e m).symm.injective h))
    have hpre := hind_all.precomp hinj
    let g : (j : ↥(Finset.range (k m))) → ℕ → EuclideanSpace ℝ κ := fun j n ↦
      ((√(k m : ℝ))⁻¹ * (p θ₀ (to_u j).1 - (n : ℝ))) • v_dir (to_u j).1
    have hcomp := hpre.comp g fun _ ↦ Measurable.of_discrete
    have hfun : (fun j ↦ g j ∘ fun ω ↦ ω (to_u j)) = (Finset.range (k m)).restrict (X m) := by
      ext j ω a
      simp [Finset.restrict, g, X, Finset.mem_range.mp j.2, to_u]
    rwa [hfun] at hcomp
  have hu_law (m : ℕ) (u : (i : Fin I) × Fin (K m i)) :
      HasLaw (fun ω : DeviceSample (K m) ↦ (ω u : ℝ)) Ber((1 : ℝ), 0, p_unit u.1) (P m) := by
    dsimp only [P]; rw [altSampleMeasure_def]
    exact TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure
      (fun v : (i : Fin I) × Fin (K m i) ↦ p_unit v.1) u
  have hmean (m : ℕ) {j : ℕ} (hj : j < k m) : ∫ ω, X m j ω ∂P m = 0 := by
    let u := (e m).symm ⟨j, hj⟩
    have heq : X m j = fun ω ↦ ((√(k m : ℝ))⁻¹ * (p θ₀ u.1 - (ω u : ℝ))) • v_dir u.1 := by
      ext ω; simp [X, hj, u]
    rw [heq, integral_smul_const, integral_const_mul]
    have hint_sub : ∫ ω, (p θ₀ u.1 - (ω u : ℝ)) ∂P m = 0 := by
      have hint_u : Integrable (fun ω : DeviceSample (K m) ↦ (ω u : ℝ)) (P m) :=
        (hu_law m u).integrable
          (integrable_bernoulliMeasure (1 : ℝ) 0 (p_unit u.1) (fun x : ℝ ↦ x))
      rw [integral_sub (integrable_const _) hint_u, integral_const, smul_eq_mul, probReal_univ,
        one_mul, TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hu_law m u)]
      simp [p_unit]
    rw [hint_sub, mul_zero, zero_smul]
  have hlind (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun m ↦ ∑ j ∈ Finset.range (k m),
        ∫ ω in {ω | ε < ‖X m j ω‖}, ‖X m j ω‖ ^ 2 ∂P m) atTop (𝓝 0) := by
    let M_norm : ℝ := 1 + ∑ i : Fin I, ‖v_dir i‖
    have hM_pos : 0 < M_norm := by
      have h0 : 0 ≤ ∑ i : Fin I, ‖v_dir i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    have hsqrt_top : Tendsto (fun m ↦ √(k m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hKtot
    have hscale_tend : Tendsto (fun m ↦ (√(k m : ℝ))⁻¹ * M_norm) atTop (𝓝 0) := by
      have hinv := ((tendsto_inv_atTop_zero.comp hsqrt_top).mul_const M_norm)
      simpa only [Function.comp_apply, zero_mul] using hinv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hscale_tend.eventually (gt_mem_nhds hε)] with m hm
    symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk := Finset.mem_range.mp hj
    let u := (e m).symm ⟨j, hjk⟩
    have hle_ae : ∀ᵐ ω ∂P m, ‖X m j ω‖ ≤ (√(k m : ℝ))⁻¹ * M_norm := by
      filter_upwards [ae_mem_zero_one_altSampleMeasure p_unit (K m)] with ω hω
      have heq : X m j ω = ((√(k m : ℝ))⁻¹ * (p θ₀ u.1 - (ω u : ℝ))) • v_dir u.1 := by
        simp [X, hjk, u]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have habs : |p θ₀ u.1 - (ω u : ℝ)| ≤ 1 := by
        have hp0 := (hp01 θ₀ u.1).1
        have hp1 := (hp01 θ₀ u.1).2
        rcases hω u with h0 | h1
        · simp [h0, abs_of_pos hp0, hp1.le]
        · simp only [h1, Nat.cast_one]
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hp1)]
          linarith
      have hv_le : ‖v_dir u.1‖ ≤ M_norm := by
        have h1 : ‖v_dir u.1‖ ≤ ∑ i : Fin I, ‖v_dir i‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ u.1)
        linarith
      calc
        (√(k m : ℝ))⁻¹ * |p θ₀ u.1 - (ω u : ℝ)| * ‖v_dir u.1‖
            ≤ (√(k m : ℝ))⁻¹ * 1 * M_norm :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (Real.sqrt_nonneg _)))
            hv_le (norm_nonneg _) (by positivity)
        _ = (√(k m : ℝ))⁻¹ * M_norm := by ring
    have hnull : P m {ω | ε < ‖X m j ω‖} = 0 := by
      refine measure_mono_null (fun ω (hω : ε < ‖X m j ω‖) ↦ ?_) (ae_iff.mp hle_ae)
      exact show ¬ ‖X m j ω‖ ≤ (√(k m : ℝ))⁻¹ * M_norm from not_le.mpr (hm.trans hω)
    simp [setIntegral_measure_zero _ hnull]
  have hcov (a b : κ) : Tendsto (fun m ↦ ∑ j ∈ Finset.range (k m),
      ∫ ω, X m j ω a * X m j ω b ∂P m) atTop
      (𝓝 ((dpdKMatrix w (p θ₀) (grad θ₀) γ) a b)) := by
    have heq (m : ℕ) : ∑ j ∈ Finset.range (k m), ∫ ω, X m j ω a * X m j ω b ∂P m =
        ∑ i : Fin I, ((K m i : ℝ) / (totalDevices (K m) : ℝ)) *
          ((p θ₀ i * (1 - p θ₀ i)) * (v_dir i a * v_dir i b)) := by
      have hterm (j : Fin (k m)) :
          ∫ ω, X m j.1 ω a * X m j.1 ω b ∂P m =
            (k m : ℝ)⁻¹ * (p θ₀ ((e m).symm j).1 * (1 - p θ₀ ((e m).symm j).1)) *
              (v_dir ((e m).symm j).1 a * v_dir ((e m).symm j).1 b) := by
        let u := (e m).symm j
        have hXab (ω : DeviceSample (K m)) : X m j.1 ω a * X m j.1 ω b =
            ((k m : ℝ)⁻¹ * (v_dir u.1 a * v_dir u.1 b)) *
              ((ω u : ℝ) - p θ₀ u.1) ^ 2 := by
          have hsq : √(k m : ℝ) * √(k m : ℝ) = (k m : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg _)
          have hXeq : X m j.1 ω = ((√(k m : ℝ))⁻¹ * (p θ₀ u.1 - (ω u : ℝ))) • v_dir u.1 := by
            simp [X, j.2, u]
          rw [hXeq, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
          have hinv_sq : ((√(k m : ℝ))⁻¹) ^ 2 = (k m : ℝ)⁻¹ := by
            rw [inv_pow, sq, hsq]
          calc
            ((√(k m : ℝ))⁻¹ * (p θ₀ u.1 - (ω u : ℝ)) * v_dir u.1 a) *
                ((√(k m : ℝ))⁻¹ * (p θ₀ u.1 - (ω u : ℝ)) * v_dir u.1 b)
                = ((√(k m : ℝ))⁻¹) ^ 2 * (v_dir u.1 a * v_dir u.1 b) *
                    ((ω u : ℝ) - p θ₀ u.1) ^ 2 := by ring
            _ = ((k m : ℝ)⁻¹ * (v_dir u.1 a * v_dir u.1 b)) *
                    ((ω u : ℝ) - p θ₀ u.1) ^ 2 := by rw [hinv_sq]
        simp_rw [hXab, integral_const_mul]
        have hvar_eq : ∫ ω, ((ω u : ℝ) - p θ₀ u.1) ^ 2 ∂P m =
            p θ₀ u.1 * (1 - p θ₀ u.1) := by
          have hint_u : ∫ ω, (ω u : ℝ) ∂P m = p θ₀ u.1 := by
            simpa [p_unit] using
              TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hu_law m u)
          have hvar_u : Var[fun ω ↦ (ω u : ℝ); P m] = p θ₀ u.1 * (1 - p θ₀ u.1) := by
            simpa [p_unit] using
              TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hu_law m u)
          rw [← hvar_u, variance_eq_integral (hu_law m u).aemeasurable, hint_u]
        rw [hvar_eq]; ring
      rw [← Fin.sum_univ_eq_sum_range]
      have hterm_eq : (∑ j : Fin (k m), ∫ ω, X m j.1 ω a * X m j.1 ω b ∂P m) =
          ∑ j : Fin (k m), ((k m : ℝ)⁻¹ * (p θ₀ ((e m).symm j).1 *
            (1 - p θ₀ ((e m).symm j).1)) *
            (v_dir ((e m).symm j).1 a * v_dir ((e m).symm j).1 b)) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      rw [hterm_eq, Equiv.sum_comp (e m).symm (fun u ↦ (k m : ℝ)⁻¹ *
        (p θ₀ u.1 * (1 - p θ₀ u.1)) * (v_dir u.1 a * v_dir u.1 b)), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (K m i : ℝ) * ((k m : ℝ)⁻¹ * (p θ₀ i * (1 - p θ₀ i)) *
        (v_dir i a * v_dir i b)) = _
      dsimp only [k]; ring
    simp_rw [heq]
    rw [dpdKMatrix_def]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    refine tendsto_finset_sum' Finset.univ fun i _ ↦ ?_
    have hlim : Tendsto (fun m ↦ ((K m i : ℝ) / (totalDevices (K m) : ℝ)) *
        (p θ₀ i * (1 - p θ₀ i) * (v_dir i a * v_dir i b))) atTop
        (𝓝 (w i * (p θ₀ i * (1 - p θ₀ i) * (v_dir i a * v_dir i b)))) :=
      (hw i).mul_const _
    refine hlim.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq (congrArg 𝓝 ?_)
    dsimp only [v_dir, PiLp.smul_apply, smul_eq_mul]
    ring
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg hS_psd hLp hindep
    hmean hlind hcov hZ
  have hfun_eq : (fun m ω ↦ ∑ j ∈ Finset.range (k m), X m j ω) =
      fun m ω ↦ √(totalDevices (K m) : ℝ) • ((totalDevices (K m) : ℝ)⁻¹ •
        paramDPDScoreVec p grad (K m) (failureCount (K m) ω) γ θ₀) := by
    ext m ω a; exact congrArg (fun v : EuclideanSpace ℝ κ ↦ v a) (hsum_eq m ω)
  rwa [hfun_eq] at hclt

/-- **Score Lindeberg–Feller central limit theorem** (canonical `id` target form). -/
theorem tendstoInDistribution_paramDPDScoreVec {I : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1) {θ₀ : EuclideanSpace ℝ κ} {w : Fin I → ℝ}
    (γ : ℝ) (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i))) :
    TendstoInDistribution (fun m (ω : DeviceSample (K m)) ↦
      √(totalDevices (K m) : ℝ) • ((totalDevices (K m) : ℝ)⁻¹ •
        paramDPDScoreVec p grad (K m) (failureCount (K m) ω) γ θ₀))
      atTop (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
      (fun m ↦ altSampleMeasure
        (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m))
      (multivariateGaussian 0 (dpdKMatrix w (p θ₀) (grad θ₀) γ)) :=
  tendstoInDistribution_paramDPDScoreVec_of_hasLaw hp01 γ K hK_pos hKtot hw HasLaw.id

end ScoreCLTAndMatrices

section BahadurAndSandwich

private lemma hasFDerivAt_smul_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {f' : E →L[ℝ] ℝ}
    {g : E → F} {x₀ : E} (hf : HasFDerivAt f f' x₀) (hf0 : f x₀ = 0)
    (hg : ContinuousAt g x₀) :
    HasFDerivAt (fun x ↦ f x • g x) (f'.smulRight (g x₀)) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := ‖g x₀‖ + 1
  have hM : 0 < M := by positivity
  have hcont : ContinuousAt (fun h : E ↦ g (x₀ + h)) 0 := by
    have hg' : ContinuousAt g (x₀ + 0) := by simpa only [add_zero] using hg
    exact hg'.comp (continuous_const.add continuous_id).continuousAt
  have hg_close : ∀ᶠ h in 𝓝 (0 : E), ‖g (x₀ + h) - g x₀‖ ≤ c / (2 * (‖f'‖ + 1)) := by
    refine (Metric.tendsto_nhds.mp hcont) (c / (2 * (‖f'‖ + 1))) (by positivity) |>.mono ?_
    intro h hh
    have hh' : dist (g (x₀ + h)) (g x₀) < c / (2 * (‖f'‖ + 1)) := by
      simpa only [add_zero] using hh
    rw [dist_eq_norm] at hh'
    exact hh'.le
  have hg_bdd : ∀ᶠ h in 𝓝 (0 : E), ‖g (x₀ + h)‖ ≤ M := by
    refine (Metric.tendsto_nhds.mp hcont) 1 zero_lt_one |>.mono ?_
    intro h hh
    have hh' : dist (g (x₀ + h)) (g x₀) < 1 := by
      simpa only [add_zero] using hh
    rw [dist_eq_norm] at hh'
    linarith [norm_sub_norm_le (g (x₀ + h)) (g x₀)]
  have hf_lit : ∀ᶠ h in 𝓝 (0 : E), ‖f (x₀ + h) - f x₀ - f' h‖ ≤ (c / (2 * M)) * ‖h‖ :=
    (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf)) (by positivity)
  filter_upwards [hg_close, hg_bdd, hf_lit] with h hh_close hh_bdd hh_lit
  simp only [hf0, zero_smul, sub_zero, ContinuousLinearMap.smulRight_apply]
  have hsplit : f (x₀ + h) • g (x₀ + h) - f' h • g x₀ =
      (f (x₀ + h) - f x₀ - f' h) • g (x₀ + h) + f' h • (g (x₀ + h) - g x₀) := by
    rw [hf0, sub_zero]; simp only [sub_smul, smul_sub]; abel
  rw [hsplit]
  have h1 : ‖(f (x₀ + h) - f x₀ - f' h) • g (x₀ + h)‖ ≤ (c / 2) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |f (x₀ + h) - f x₀ - f' h| * ‖g (x₀ + h)‖
          ≤ ((c / (2 * M)) * ‖h‖) * M :=
        mul_le_mul hh_lit hh_bdd (norm_nonneg _) (by positivity)
      _ = (c / 2) * ‖h‖ := by field_simp [hM.ne']
  have h2 : ‖f' h • (g (x₀ + h) - g x₀)‖ ≤ (c / 2) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hf'_le : |f' h| ≤ (‖f'‖ + 1) * ‖h‖ := by
      have hle := f'.le_opNorm h
      rw [Real.norm_eq_abs] at hle
      linarith [norm_nonneg h]
    calc
      |f' h| * ‖g (x₀ + h) - g x₀‖
          ≤ ((‖f'‖ + 1) * ‖h‖) * (c / (2 * (‖f'‖ + 1))) :=
        mul_le_mul hf'_le hh_close (norm_nonneg _) (by positivity)
      _ = (c / 2) * ‖h‖ := by
        have hpos : (0 : ℝ) < ‖f'‖ + 1 := by positivity
        field_simp [hpos.ne']
  exact (norm_add_le _ _).trans (by linarith)

private lemma hasFDerivAt_paramDPDPopScore {I : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p : EuclideanSpace ℝ κ → Fin I → ℝ}
    {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1)
    (hderiv : ∀ θ i, HasFDerivAt (fun θ' ↦ p θ' i) (innerSL ℝ (grad θ i)) θ)
    (hgrad_cont : ∀ i, Continuous (fun θ ↦ grad θ i))
    (w : Fin I → ℝ) (γ : ℝ) (θ₀ : EuclideanSpace ℝ κ) :
    HasFDerivAt (paramDPDPopScore w p grad γ θ₀)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (dpdJMatrix w (p θ₀) (grad θ₀) γ)) θ₀ := by
  let φ : Fin I → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ := fun i θ ↦
    ((p θ i) ^ (γ - 1) + (1 - p θ i) ^ (γ - 1)) • grad θ i
  have hφ_cont (i : Fin I) : Continuous (φ i) := by
    have hp_cont : Continuous (fun θ ↦ p θ i) :=
      continuous_iff_continuousAt.mpr fun θ ↦ (hderiv θ i).continuousAt
    have h1 : Continuous fun θ ↦ (p θ i) ^ (γ - 1) :=
      hp_cont.rpow_const fun θ ↦ Or.inl (hp01 θ i).1.ne'
    have h2 : Continuous fun θ ↦ (1 - p θ i) ^ (γ - 1) :=
      (continuous_const.sub hp_cont).rpow_const fun θ ↦ Or.inl (sub_pos.mpr (hp01 θ i).2).ne'
    exact (h1.add h2).smul (hgrad_cont i)
  have hterm (i : Fin I) : HasFDerivAt (fun θ ↦ (w i * (p θ i - p θ₀ i)) • φ i θ)
      ((w i • innerSL ℝ (grad θ₀ i)).smulRight (φ i θ₀)) θ₀ := by
    have hf : HasFDerivAt (fun θ ↦ w i * (p θ i - p θ₀ i)) (w i • innerSL ℝ (grad θ₀ i)) θ₀ :=
      ((hderiv θ₀ i).sub_const (p θ₀ i)).const_mul (w i)
    exact hasFDerivAt_smul_of_eq_zero hf (by simp) (hφ_cont i).continuousAt
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have hfun : (∑ i : Fin I, fun θ ↦ (w i * (p θ i - p θ₀ i)) • φ i θ) =
      paramDPDPopScore w p grad γ θ₀ := by
    ext θ a
    simp [paramDPDPopScore_def, φ, smul_smul, mul_assoc, Finset.sum_apply]
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v a
  rw [dpdJMatrix_def, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, map_smul, PiLp.smul_apply,
    WithLp.ofLp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp only [smul_eq_mul, Matrix.vecMulVec_apply, φ, PiLp.smul_apply,
    PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

private lemma tendstoInDistribution_of_zEstimator_paramDPDScoreVec_hasLaw {I : ℕ} {κ Ω' : Type*}
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1)
    (hderiv : ∀ θ i, HasFDerivAt (fun θ' ↦ p θ' i) (innerSL ℝ (grad θ i)) θ)
    (hgrad_cont : ∀ i, Continuous (fun θ ↦ grad θ i))
    {Θ : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ} (hθ₀_int : θ₀ ∈ interior Θ)
    {w : Fin I → ℝ} (γ : ℝ) (hJ_unit : IsUnit (dpdJMatrix w (p θ₀) (grad θ₀) γ).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → EuclideanSpace ℝ κ}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (altSampleMeasure
      (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m)))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (altSampleMeasure
      (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m)).real
      {ω | ε ≤ dist (θ_hat m ω) θ₀}) atTop (𝓝 0))
    (hZ_int : ∀ m ω, θ_hat m ω ∈ interior Θ →
      paramDPDScoreVec p grad (K m) (failureCount (K m) ω) γ (θ_hat m ω) = 0)
    {W : Ω' → EuclideanSpace ℝ κ}
    (hW : HasLaw W (multivariateGaussian 0
      ((dpdJMatrix w (p θ₀) (grad θ₀) γ)⁻¹ * dpdKMatrix w (p θ₀) (grad θ₀) γ *
        (dpdJMatrix w (p θ₀) (grad θ₀) γ)⁻¹)) P') :
    TendstoInDistribution (fun m ω ↦ √(totalDevices (K m) : ℝ) • (θ_hat m ω - θ₀)) atTop W
      (fun m ↦ altSampleMeasure
        (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m)) P' := by
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩
  let P : (m : ℕ) → Measure (DeviceSample (K m)) := fun m ↦ altSampleMeasure p_unit (K m)
  let r : ℕ → ℝ := fun m ↦ √(totalDevices (K m) : ℝ)
  let V := dpdJMatrix w (p θ₀) (grad θ₀) γ
  let S := dpdKMatrix w (p θ₀) (grad θ₀) γ
  let Ψ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ := paramDPDPopScore w p grad γ θ₀
  let Ψ_est : (m : ℕ) → DeviceSample (K m) → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ :=
    fun m ω θ ↦ (totalDevices (K m) : ℝ)⁻¹ •
      paramDPDScoreVec p grad (K m) (failureCount (K m) ω) γ θ
  have hr : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp hKtot
  have hS_psd : S.PosSemidef := posSemidef_dpdKMatrix (grad θ₀) hw_nn (fun i ↦ hp01 θ₀ i) γ
  have hΨ0 : Ψ θ₀ = 0 := by
    simp [Ψ, paramDPDPopScore_def]
  have hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) θ₀ :=
    hasFDerivAt_paramDPDPopScore hp01 hderiv hgrad_cont w γ θ₀
  have hθ_cons' (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖θ_hat m ω - θ₀‖}) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using hθ_cons ε hε
  obtain ⟨δ₀, hδ₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀_int
  have hZ_approx (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖r m • Ψ_est m ω (θ_hat m ω)‖}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) (hθ_cons δ₀ hδ₀_pos)
    refine measureReal_mono fun ω hω ↦ ?_
    change δ₀ ≤ dist (θ_hat m ω) θ₀
    by_contra hlt
    rw [not_le] at hlt
    have hzero : Ψ_est m ω (θ_hat m ω) = 0 := by
      dsimp only [Ψ_est]
      rw [hZ_int m ω (hball_sub (Metric.mem_ball.mpr (by simpa only [dist_comm] using hlt))),
        smul_zero]
    change ε ≤ ‖r m • Ψ_est m ω (θ_hat m ω)‖ at hω
    rw [hzero, smul_zero, norm_zero] at hω
    linarith
  have hequicont (ε : ℝ) (hε : 0 < ε) : Tendsto (fun m ↦ (P m).real
      {ω | ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤
        ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀)‖}) atTop (𝓝 0) := by
    by_cases hI : I = 0
    · subst hI
      have hemp (m : ℕ) : {ω : DeviceSample (K m) | ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤
          ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀)‖} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hzero : (Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀) = 0 := by
          simp [Ψ_est, Ψ, paramDPDScoreVec_def, paramDPDPopScore_def]
        rw [hzero, norm_zero]
        have hr_pos : 0 < r m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hKtot_pos m))
        positivity
      simp [hemp]
    have hI_pos : 0 < (I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
    let φ : Fin I → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ := fun i θ ↦
      ((p θ i) ^ (γ - 1) + (1 - p θ i) ^ (γ - 1)) • grad θ i
    have hφ_cont (i : Fin I) : Continuous (φ i) := by
      have hp_cont : Continuous (fun θ ↦ p θ i) :=
        continuous_iff_continuousAt.mpr fun θ ↦ (hderiv θ i).continuousAt
      have h1 : Continuous fun θ ↦ (p θ i) ^ (γ - 1) :=
        hp_cont.rpow_const fun θ ↦ Or.inl (hp01 θ i).1.ne'
      have h2 : Continuous fun θ ↦ (1 - p θ i) ^ (γ - 1) :=
        (continuous_const.sub hp_cont).rpow_const fun θ ↦ Or.inl (sub_pos.mpr (hp01 θ i).2).ne'
      exact (h1.add h2).smul (hgrad_cont i)
    let Ψ_m : (m : ℕ) → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ := fun m θ ↦
      ∑ i : Fin I, (((K m i : ℝ) / (totalDevices (K m) : ℝ)) * (p θ i - p θ₀ i)) • φ i θ
    have hΨm_diff (m : ℕ) (ω : DeviceSample (K m)) (θ : EuclideanSpace ℝ κ) :
        (Ψ_est m ω θ - Ψ θ) - (Ψ_est m ω θ₀ - Ψ θ₀) =
          (-∑ i : Fin I, ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
            ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) • (φ i θ - φ i θ₀)) +
          ∑ i : Fin I, (((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i) *
            (p θ i - p θ₀ i)) • φ i θ := by
      have hsub1 (θ' : EuclideanSpace ℝ κ) : Ψ_est m ω θ' - Ψ_m m θ' =
          -∑ i : Fin I, ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
            ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) • φ i θ' := by
        dsimp only [Ψ_est, Ψ_m]
        rw [paramDPDScoreVec_def, Finset.smul_sum,
          ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hN : (totalDevices (K m) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hKtot_pos m)).ne'
        have hscalar : ((totalDevices (K m) : ℝ)⁻¹ * (((K m i : ℝ) * p θ' i -
              (failureCount (K m) ω i : ℝ)))) -
            ((K m i : ℝ) / (totalDevices (K m) : ℝ) * (p θ' i - p θ₀ i)) =
            -((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
              ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) := by
          field_simp [hN]; ring
        have hφ_eq : (((totalDevices (K m) : ℝ)⁻¹ • ((((K m i : ℝ) * p θ' i -
            (failureCount (K m) ω i : ℝ)) * ((p θ' i) ^ (γ - 1) +
              (1 - p θ' i) ^ (γ - 1))) • grad θ' i)) -
            (((K m i : ℝ) / (totalDevices (K m) : ℝ) * (p θ' i - p θ₀ i)) • φ i θ')) =
            -(((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
              ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) • φ i θ') := by
          dsimp only [φ]
          rw [smul_smul, smul_smul, smul_smul, ← neg_smul, ← sub_smul]
          congr 1
          calc
            (totalDevices (K m) : ℝ)⁻¹ * (((K m i : ℝ) * p θ' i -
                (failureCount (K m) ω i : ℝ)) * ((p θ' i) ^ (γ - 1) +
                  (1 - p θ' i) ^ (γ - 1))) -
                (K m i : ℝ) / (totalDevices (K m) : ℝ) * (p θ' i - p θ₀ i) *
                  ((p θ' i) ^ (γ - 1) + (1 - p θ' i) ^ (γ - 1))
                = (((totalDevices (K m) : ℝ)⁻¹ * ((K m i : ℝ) * p θ' i -
                    (failureCount (K m) ω i : ℝ))) -
                  (K m i : ℝ) / (totalDevices (K m) : ℝ) * (p θ' i - p θ₀ i)) *
                    ((p θ' i) ^ (γ - 1) + (1 - p θ' i) ^ (γ - 1)) := by ring
            _ = -(((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
                  (K m i : ℝ) / (totalDevices (K m) : ℝ) * p θ₀ i) *
                    ((p θ' i) ^ (γ - 1) + (1 - p θ' i) ^ (γ - 1))) := by
                  rw [hscalar, neg_mul]
        exact hφ_eq
      have hsub2 : (Ψ_est m ω θ - Ψ_m m θ) - (Ψ_est m ω θ₀ - Ψ_m m θ₀) =
          -∑ i : Fin I, ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
            ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) • (φ i θ - φ i θ₀) := by
        rw [hsub1 θ, hsub1 θ₀, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
          ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← smul_sub]
        have hneg : -(((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
            ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) • (φ i θ - φ i θ₀)) =
            ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
              ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) • (φ i θ₀ - φ i θ) := by
          rw [← smul_neg, neg_sub]
        exact hneg.symm
      have hsub3 : Ψ_m m θ - Ψ θ =
          ∑ i : Fin I, (((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i) *
            (p θ i - p θ₀ i)) • φ i θ := by
        dsimp only [Ψ_m, Ψ]
        rw [paramDPDPopScore_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [φ]; rw [smul_smul, smul_smul, ← sub_smul]
        congr 1; ring
      have hid : (Ψ_est m ω θ - Ψ θ) - (Ψ_est m ω θ₀ - Ψ θ₀) =
          ((Ψ_est m ω θ - Ψ_m m θ) - (Ψ_est m ω θ₀ - Ψ_m m θ₀)) + (Ψ_m m θ - Ψ θ) := by
        rw [hΨ0, sub_zero]; simp only [Ψ_m, sub_self, mul_zero, zero_smul, Finset.sum_const_zero,
          sub_zero]; abel
      rw [hid, hsub2, hsub3]
    rw [Metric.tendsto_nhds]; intro η hη
    let R : ℝ := √((2 * (I : ℝ)) / η) + 1
    have hR_pos : 0 < R := by positivity
    have hcheb_tail (i : Fin I) (m : ℕ) : (P m).real {ω | R ≤ r m *
        |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
          ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i|} ≤ η / (2 * (I : ℝ)) := by
      let N : ℝ := (totalDevices (K m) : ℝ)
      have hN_pos : 0 < N := Nat.cast_pos.mpr (hKtot_pos m)
      let X_i : DeviceSample (K m) → ℝ := fun ω ↦
        (failureCount (K m) ω i : ℝ) / N - ((K m i : ℝ) / N) * p θ₀ i
      have hX_mem : MemLp X_i 2 (P m) := by
        have hrew : (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) =
            fun ω ↦ N⁻¹ * (failureCount (K m) ω i : ℝ) := by
          ext ω; rw [div_eq_inv_mul]
        exact (hrew ▸ (memLp_natCast_failureCount p_unit (K m) i).const_mul _).sub
          (memLp_const _)
      have hX_int : ∫ ω, X_i ω ∂P m = 0 := by
        have h1 : Integrable (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) (P m) := by
          have hrew : (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) =
              fun ω ↦ N⁻¹ * (failureCount (K m) ω i : ℝ) := by
            ext ω; rw [div_eq_inv_mul]
          exact hrew ▸ ((memLp_natCast_failureCount p_unit (K m) i).const_mul _).integrable
            one_le_two
        rw [integral_sub h1 (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
          one_mul]
        have h2 : ∫ ω, (failureCount (K m) ω i : ℝ) / N ∂P m = ((K m i : ℝ) / N) * p θ₀ i := by
          simp_rw [div_eq_inv_mul, integral_const_mul]
          rw [integral_failureCount]
          dsimp only [p_unit]; ring
        rw [h2, sub_self]
      have hX_var : Var[X_i; P m] ≤ N⁻¹ := by
        have hsub : Var[X_i; P m] =
            Var[fun ω ↦ (failureCount (K m) ω i : ℝ) / N; P m] := by
          refine variance_sub_const ?_ _
          have hrew : (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) =
              fun ω ↦ N⁻¹ * (failureCount (K m) ω i : ℝ) := by
            ext ω; rw [div_eq_inv_mul]
          exact (hrew ▸ (memLp_natCast_failureCount p_unit (K m) i).const_mul _
            ).aestronglyMeasurable
        rw [hsub]
        have hrew : (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) =
            fun ω ↦ N⁻¹ * (failureCount (K m) ω i : ℝ) := by
          ext ω; rw [div_eq_inv_mul]
        rw [hrew, variance_const_mul, variance_failureCount]
        have hp0 := (hp01 θ₀ i).1
        have hp1 := (hp01 θ₀ i).2
        have hp_le : (p_unit i : ℝ) * (1 - (p_unit i : ℝ)) ≤ 1 := by
          dsimp only [p_unit]; nlinarith
        have hKi_le : (K m i : ℝ) ≤ N := by
          change (K m i : ℝ) ≤ (totalDevices (K m) : ℝ)
          rw [totalDevices_def]
          exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        calc
          N⁻¹ ^ 2 * ((p_unit i : ℝ) * (1 - (p_unit i : ℝ)) * (K m i : ℝ))
              = ((p_unit i : ℝ) * (1 - (p_unit i : ℝ))) * ((K m i : ℝ) / N) * N⁻¹ := by
            field_simp [hN_pos.ne']
          _ ≤ 1 * 1 * N⁻¹ := by
            gcongr
            exact (div_le_one hN_pos).mpr hKi_le
          _ = N⁻¹ := by ring
      have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hX_mem (div_pos hR_pos
        (Real.sqrt_pos.mpr hN_pos))
      have hr_pos : 0 < r m := Real.sqrt_pos.mpr hN_pos
      have hset_eq : {ω | R ≤ r m * |X_i ω|} = {ω | R / r m ≤ |X_i ω - ∫ ω', X_i ω' ∂P m|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hX_int, sub_zero, div_le_iff₀' hr_pos]
      have hnonneg : 0 ≤ Var[X_i; P m] / (R / r m) ^ 2 := by
        have hv0 := variance_nonneg X_i (P m)
        positivity
      have hreal : (P m).real {ω | R ≤ r m * |X_i ω|} ≤ Var[X_i; P m] / (R / r m) ^ 2 := by
        rw [hset_eq]
        have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
        rwa [ENNReal.toReal_ofReal hnonneg] at hmono
      have hr_sq : (r m) ^ 2 = N := Real.sq_sqrt hN_pos.le
      have hvar_bound : Var[X_i; P m] / (R / r m) ^ 2 ≤ R⁻¹ ^ 2 := by
        have h1 : Var[X_i; P m] / (R / r m) ^ 2 ≤ N⁻¹ / (R ^ 2 / r m ^ 2) := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right hX_var (by positivity)
        have h2 : N⁻¹ / (R ^ 2 / r m ^ 2) = R⁻¹ ^ 2 := by
          rw [hr_sq]
          field_simp [hN_pos.ne', hR_pos.ne']
        exact h1.trans_eq h2
      have hR_bound : R⁻¹ ^ 2 ≤ η / (2 * (I : ℝ)) := by
        have hsqrt_le : √((2 * (I : ℝ)) / η) ≤ R := by dsimp [R]; linarith
        have hsq_le : (2 * (I : ℝ)) / η ≤ R ^ 2 := by
          rw [← Real.sq_sqrt (by positivity : 0 ≤ (2 * (I : ℝ)) / η)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        rw [inv_pow]
        calc
          (R ^ 2)⁻¹ ≤ ((2 * (I : ℝ)) / η)⁻¹ := inv_anti₀ (by positivity) hsq_le
          _ = η / (2 * (I : ℝ)) := by rw [inv_div]
      exact hreal.trans (hvar_bound.trans hR_bound)
    have hδ_phi (i : Fin I) : ∃ δ > 0, ∀ θ, ‖θ - θ₀‖ < δ →
        ‖φ i θ - φ i θ₀‖ ≤ ε / (2 * (I : ℝ) * R) := by
      have hlim := Metric.continuousAt_iff.mp ((hφ_cont i).continuousAt (x := θ₀))
        (ε / (2 * (I : ℝ) * R)) (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := hlim
      refine ⟨δ, hδ_pos, fun θ hθ ↦ ?_⟩
      exact (dist_eq_norm (φ i θ) (φ i θ₀) ▸ hδ (dist_eq_norm θ θ₀ ▸ hθ)).le
    have hδ_p (i : Fin I) : ∃ δ > 0, ∃ C > (0 : ℝ), ∀ θ, ‖θ - θ₀‖ < δ →
        ‖φ i θ‖ ≤ C ∧ |p θ i - p θ₀ i| ≤ C * ‖θ - θ₀‖ := by
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp (hφ_cont i).continuousAt 1 zero_lt_one
      have hder := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hderiv θ₀ i)).bound one_pos
      rw [Metric.eventually_nhds_iff] at hder
      obtain ⟨δ₂, hδ₂, h2⟩ := hder
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ‖φ i θ₀‖ + ‖grad θ₀ i‖ + 2, by positivity,
        fun θ hθ ↦ ⟨?_, ?_⟩⟩
      · have hdist : dist θ θ₀ < δ₁ := (dist_eq_norm θ θ₀).symm ▸ hθ.trans_le (min_le_left _ _)
        have hlt := dist_eq_norm (φ i θ) (φ i θ₀) ▸ h1 hdist
        have hle := norm_sub_norm_le (φ i θ) (φ i θ₀)
        linarith [norm_nonneg (grad θ₀ i)]
      · have hdist : dist (θ - θ₀) 0 < δ₂ := by
          simpa [dist_eq_norm] using hθ.trans_le (min_le_right _ _)
        have hbd := h2 hdist
        simp only [add_sub_cancel, Real.norm_eq_abs, one_mul] at hbd
        have hsub : p θ i - p θ₀ i =
            (p θ i - p θ₀ i - innerSL ℝ (grad θ₀ i) (θ - θ₀)) +
              innerSL ℝ (grad θ₀ i) (θ - θ₀) := by ring
        rw [hsub]
        have hin : |innerSL ℝ (grad θ₀ i) (θ - θ₀)| ≤ ‖grad θ₀ i‖ * ‖θ - θ₀‖ := by
          have hop := (innerSL ℝ (grad θ₀ i)).le_opNorm (θ - θ₀)
          rw [Real.norm_eq_abs, innerSL_apply_norm] at hop
          exact hop
        calc
          |(p θ i - p θ₀ i - innerSL ℝ (grad θ₀ i) (θ - θ₀)) +
              innerSL ℝ (grad θ₀ i) (θ - θ₀)|
              ≤ |p θ i - p θ₀ i - innerSL ℝ (grad θ₀ i) (θ - θ₀)| +
                |innerSL ℝ (grad θ₀ i) (θ - θ₀)| := abs_add_le _ _
          _ ≤ ‖θ - θ₀‖ + ‖grad θ₀ i‖ * ‖θ - θ₀‖ := add_le_add hbd hin
          _ ≤ (‖φ i θ₀‖ + ‖grad θ₀ i‖ + 2) * ‖θ - θ₀‖ := by
            nlinarith [norm_nonneg (φ i θ₀), norm_nonneg (θ - θ₀)]
    let δ₁_fun : Fin I → ℝ := fun i ↦ Classical.choose (hδ_phi i)
    let δ₂_fun : Fin I → ℝ := fun i ↦ Classical.choose (hδ_p i)
    let C_fun : Fin I → ℝ := fun i ↦ Classical.choose (Classical.choose_spec (hδ_p i)).2
    have hI_ne : (Finset.univ : Finset (Fin I)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hI⟩, Finset.mem_univ _⟩
    let δ : ℝ := min (Finset.univ.inf' hI_ne δ₁_fun) (Finset.univ.inf' hI_ne δ₂_fun)
    have hδ_pos : 0 < δ := by
      refine lt_min ?_ ?_
      · exact (Finset.lt_inf'_iff hI_ne).mpr fun i _ ↦ (Classical.choose_spec (hδ_phi i)).1
      · exact (Finset.lt_inf'_iff hI_ne).mpr fun i _ ↦ (Classical.choose_spec (hδ_p i)).1
    let C_max : ℝ := ∑ i : Fin I, C_fun i ^ 2
    have hC_nonneg : 0 ≤ C_max := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hw_ev : ∀ᶠ m in atTop, ∀ i : Fin I,
        |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * C_max < ε / (2 * (I : ℝ)) := by
      refine eventually_all.mpr fun i ↦ ?_
      have ht : Tendsto (fun m ↦ |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * C_max)
          atTop (𝓝 0) := by
        simpa only [sub_self, abs_zero, zero_mul] using
          ((hw i).sub_const (w i)).abs.mul_const C_max
      exact ht.eventually (gt_mem_nhds (by positivity))
    have hcons_ev : ∀ᶠ m in atTop, (P m).real {ω | δ ≤ ‖θ_hat m ω - θ₀‖} < η / 2 :=
      (hθ_cons' δ hδ_pos).eventually (gt_mem_nhds (half_pos hη))
    filter_upwards [hw_ev, hcons_ev] with m hm_w hm_cons
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    let bad : Set (DeviceSample (K m)) := {ω | δ ≤ ‖θ_hat m ω - θ₀‖} ∪
      ⋃ i : Fin I, {ω | R ≤ r m * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
        ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i|}
    have hsub_bad : {ω | ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤
        ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀)‖} ⊆ bad := by
      intro ω hω
      by_contra hnot
      simp only [bad, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_le] at hnot
      rcases hnot with ⟨hnorm_lt, hcheb_lt⟩
      have h1_lt (i : Fin I) : ‖θ_hat m ω - θ₀‖ < δ₁_fun i :=
        hnorm_lt.trans_le ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
      have h2_lt (i : Fin I) : ‖θ_hat m ω - θ₀‖ < δ₂_fun i :=
        hnorm_lt.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
      have hnorm_sum1 : ‖-∑ i : Fin I, ((failureCount (K m) ω i : ℝ) /
            (totalDevices (K m) : ℝ) - ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) •
            (φ i (θ_hat m ω) - φ i θ₀)‖ ≤ (ε / 2) * (r m)⁻¹ := by
        rw [norm_neg]
        refine (norm_sum_le _ _).trans ?_
        have hr_pos : 0 < r m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hKtot_pos m))
        calc
          ∑ i : Fin I, ‖((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
                ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) •
                (φ i (θ_hat m ω) - φ i θ₀)‖
              ≤ ∑ i : Fin I, (R * (r m)⁻¹) * (ε / (2 * (I : ℝ) * R)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hcoeff : |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
                ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i| ≤ R * (r m)⁻¹ := by
              have hle := (hcheb_lt i).le
              rwa [le_mul_inv_iff₀ hr_pos, mul_comm]
            have hphi := (Classical.choose_spec (hδ_phi i)).2 (θ_hat m ω) (h1_lt i)
            exact mul_le_mul hcoeff hphi (norm_nonneg _) (by positivity)
          _ = (ε / 2) * (r m)⁻¹ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hI_pos.ne', hR_pos.ne']
      have hnorm_sum2 : ‖∑ i : Fin I, (((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i) *
            (p (θ_hat m ω) i - p θ₀ i)) • φ i (θ_hat m ω)‖ ≤
            (ε / 2) * ‖θ_hat m ω - θ₀‖ := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ i : Fin I, ‖(((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i) *
                (p (θ_hat m ω) i - p θ₀ i)) • φ i (θ_hat m ω)‖
              ≤ ∑ i : Fin I, (ε / (2 * (I : ℝ))) * ‖θ_hat m ω - θ₀‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_mul]
            have hC_spec := (Classical.choose_spec (Classical.choose_spec (hδ_p i)).2).2
              (θ_hat m ω) (h2_lt i)
            have hC_pos : 0 < C_fun i :=
              (Classical.choose_spec (Classical.choose_spec (hδ_p i)).2).1
            have hC_sq : C_fun i ^ 2 ≤ C_max :=
              Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
            calc
              |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| *
                  |p (θ_hat m ω) i - p θ₀ i| * ‖φ i (θ_hat m ω)‖
                  ≤ |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| *
                      (C_fun i * ‖θ_hat m ω - θ₀‖) * C_fun i := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hC_spec.2 (abs_nonneg _))
                  hC_spec.1 (norm_nonneg _) (by positivity)
              _ = (|(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * C_fun i ^ 2) *
                    ‖θ_hat m ω - θ₀‖ := by ring
              _ ≤ (|(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * C_max) *
                    ‖θ_hat m ω - θ₀‖ := by gcongr
              _ ≤ (ε / (2 * (I : ℝ))) * ‖θ_hat m ω - θ₀‖ := by
                exact mul_le_mul_of_nonneg_right (hm_w i).le (norm_nonneg _)
          _ = (ε / 2) * ‖θ_hat m ω - θ₀‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hI_pos.ne']
      have hr_pos : 0 < r m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hKtot_pos m))
      have htot := (hΨm_diff m ω (θ_hat m ω) ▸ norm_add_le _ _).trans
        (add_le_add hnorm_sum1 hnorm_sum2)
      change ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤ _ at hω
      nlinarith [inv_pos.mpr hr_pos, norm_nonneg (θ_hat m ω - θ₀)]
    have hbad_le : (P m).real bad < η := by
      have hu : (P m).real bad ≤ (P m).real {ω | δ ≤ ‖θ_hat m ω - θ₀‖} +
          ∑ i : Fin I, (P m).real {ω | R ≤ r m *
            |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
              ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i|} :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _))
      have hsum_cheb : ∑ i : Fin I, (P m).real
          {ω | R ≤ r m * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
            ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i|} ≤ η / 2 := by
        calc
          ∑ i : Fin I, (P m).real _ ≤ ∑ _i : Fin I, (η / (2 * (I : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ hcheb_tail i m
          _ = η / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hI_pos.ne']
      linarith
    exact (measureReal_mono hsub_bad).trans_lt hbad_le
  have hCLT := tendstoInDistribution_paramDPDScoreVec (grad := grad) (θ₀ := θ₀) (w := w)
    hp01 γ K hK_pos hKtot hw
  have hV_trans : V⁻¹ * S * V⁻¹.transpose = V⁻¹ * S * V⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, transpose_dpdJMatrix]
  exact _root_.ProbabilityTheory.tendstoInDistribution_huber_sandwich_multivariateGaussian
    hJ_unit hS_psd hr hΨ0 hΨ_deriv hθ_meas hθ_cons' hZ_approx hequicont hCLT HasLaw.id
    (hV_trans ▸ hW)

/-- **General parametric WMDPDE asymptotic normality (Proposition 2, `HasLaw` form, `0 < γ`)**:
any measurable sequence of global minimizers of `paramWeightedDPDCore` on compact `Θ` satisfies
`√K_m • (θ_hat m - θ₀) → N(0, J_γ⁻¹ K_γ J_γ⁻¹)` in distribution. -/
theorem tendstoInDistribution_dpdMinimizer_of_hasLaw {I : ℕ} {κ Ω' : Type*}
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1)
    (hderiv : ∀ θ i, HasFDerivAt (fun θ' ↦ p θ' i) (innerSL ℝ (grad θ i)) θ)
    (hgrad_cont : ∀ i, Continuous (fun θ ↦ grad θ i))
    {Θ : Set (EuclideanSpace ℝ κ)} (hΘ_compact : IsCompact Θ) {θ₀ : EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → p θ i = p θ₀ i) → θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (hJ_unit : IsUnit (dpdJMatrix w (p θ₀) (grad θ₀) γ).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → EuclideanSpace ℝ κ}
    (hθ_meas : ∀ m, Measurable (θ_hat m)) (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ)
    (hθ_min : ∀ m ω,
      IsMinOn (paramWeightedDPDCore p (K m) (failureCount (K m) ω) γ) Θ (θ_hat m ω))
    {W : Ω' → EuclideanSpace ℝ κ}
    (hW : HasLaw W (multivariateGaussian 0
      ((dpdJMatrix w (p θ₀) (grad θ₀) γ)⁻¹ * dpdKMatrix w (p θ₀) (grad θ₀) γ *
        (dpdJMatrix w (p θ₀) (grad θ₀) γ)⁻¹)) P') :
    TendstoInDistribution (fun m ω ↦ √(totalDevices (K m) : ℝ) • (θ_hat m ω - θ₀)) atTop W
      (fun m ↦ altSampleMeasure
        (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m)) P' := by
  have hp_cont : ∀ i, Continuous (fun θ ↦ p θ i) :=
    fun i ↦ continuous_iff_continuousAt.mpr fun θ ↦ (hderiv θ i).continuousAt
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  have hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (altSampleMeasure
      (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m)).real
      {ω | ε ≤ dist (θ_hat m ω) θ₀}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_dpdMinimizer hp_cont hp01 hΘ_compact
      (interior_subset hθ₀_int) hident hγ K hK_pos hKtot hw hθ_mem hθ_min hε
  refine tendstoInDistribution_of_zEstimator_paramDPDScoreVec_hasLaw hp01 hderiv hgrad_cont
    hθ₀_int γ hJ_unit K hK_pos hKtot hw (fun m ↦ (hθ_meas m).aemeasurable) hcons ?_ hW
  intro m ω hω_int
  refine paramDPDScoreVec_eq_zero_of_isLocalMin_paramWeightedDPDCore hp01 hderiv (K m)
    (failureCount (K m) ω) (hK_pos m) (hKtot_pos m) hγ ?_
  exact (hθ_min m ω).isLocalMin (mem_nhds_iff.mpr ⟨interior Θ, interior_subset, isOpen_interior,
    hω_int⟩)

/-- **General parametric WMDPDE asymptotic normality (canonical `id` form, `0 < γ`)**. -/
theorem tendstoInDistribution_dpdMinimizer {I : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1)
    (hderiv : ∀ θ i, HasFDerivAt (fun θ' ↦ p θ' i) (innerSL ℝ (grad θ i)) θ)
    (hgrad_cont : ∀ i, Continuous (fun θ ↦ grad θ i))
    {Θ : Set (EuclideanSpace ℝ κ)} (hΘ_compact : IsCompact Θ) {θ₀ : EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → p θ i = p θ₀ i) → θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (hJ_unit : IsUnit (dpdJMatrix w (p θ₀) (grad θ₀) γ).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → EuclideanSpace ℝ κ}
    (hθ_meas : ∀ m, Measurable (θ_hat m)) (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ)
    (hθ_min : ∀ m ω,
      IsMinOn (paramWeightedDPDCore p (K m) (failureCount (K m) ω) γ) Θ (θ_hat m ω)) :
    TendstoInDistribution (fun m ω ↦ √(totalDevices (K m) : ℝ) • (θ_hat m ω - θ₀)) atTop
      (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
      (fun m ↦ altSampleMeasure
        (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m))
      (multivariateGaussian 0
        ((dpdJMatrix w (p θ₀) (grad θ₀) γ)⁻¹ * dpdKMatrix w (p θ₀) (grad θ₀) γ *
          (dpdJMatrix w (p θ₀) (grad θ₀) γ)⁻¹)) :=
  tendstoInDistribution_dpdMinimizer_of_hasLaw hp01 hderiv hgrad_cont hΘ_compact hθ₀_int hident
    hγ hJ_unit K hK_pos hKtot hw hθ_meas hθ_mem hθ_min HasLaw.id

/-- **General parametric KL/MLE asymptotic normality (`HasLaw` form, `γ = 0`)**: any measurable
sequence of global minimizers of `paramWeightedKL` on compact `Θ` satisfies
`√K_m • (θ_hat m - θ₀) → N(0, J_0⁻¹ K_0 J_0⁻¹)` in distribution. -/
theorem tendstoInDistribution_klMinimizer_of_hasLaw {I : ℕ} {κ Ω' : Type*}
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1)
    (hderiv : ∀ θ i, HasFDerivAt (fun θ' ↦ p θ' i) (innerSL ℝ (grad θ i)) θ)
    (hgrad_cont : ∀ i, Continuous (fun θ ↦ grad θ i))
    {Θ : Set (EuclideanSpace ℝ κ)} (hΘ_compact : IsCompact Θ) {θ₀ : EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → p θ i = p θ₀ i) → θ = θ₀)
    (hJ_unit : IsUnit (dpdJMatrix w (p θ₀) (grad θ₀) 0).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → EuclideanSpace ℝ κ}
    (hθ_meas : ∀ m, Measurable (θ_hat m)) (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ)
    (hθ_min : ∀ m ω,
      IsMinOn (paramWeightedKL p (K m) (failureCount (K m) ω)) Θ (θ_hat m ω))
    {W : Ω' → EuclideanSpace ℝ κ}
    (hW : HasLaw W (multivariateGaussian 0
      ((dpdJMatrix w (p θ₀) (grad θ₀) 0)⁻¹ * dpdKMatrix w (p θ₀) (grad θ₀) 0 *
        (dpdJMatrix w (p θ₀) (grad θ₀) 0)⁻¹)) P') :
    TendstoInDistribution (fun m ω ↦ √(totalDevices (K m) : ℝ) • (θ_hat m ω - θ₀)) atTop W
      (fun m ↦ altSampleMeasure
        (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m)) P' := by
  have hp_cont : ∀ i, Continuous (fun θ ↦ p θ i) :=
    fun i ↦ continuous_iff_continuousAt.mpr fun θ ↦ (hderiv θ i).continuousAt
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  have hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (altSampleMeasure
      (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m)).real
      {ω | ε ≤ dist (θ_hat m ω) θ₀}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_klMinimizer hp_cont hp01 hΘ_compact
      (interior_subset hθ₀_int) hident K hK_pos hKtot hw hθ_mem hθ_min hε
  refine tendstoInDistribution_of_zEstimator_paramDPDScoreVec_hasLaw hp01 hderiv hgrad_cont
    hθ₀_int 0 hJ_unit K hK_pos hKtot hw (fun m ↦ (hθ_meas m).aemeasurable) hcons ?_ hW
  intro m ω hω_int
  refine paramDPDScoreVec_eq_zero_of_isLocalMin_paramWeightedKL hp01 hderiv (K m)
    (failureCount (K m) ω) (hK_pos m) (hKtot_pos m) ?_
  exact (hθ_min m ω).isLocalMin (mem_nhds_iff.mpr ⟨interior Θ, interior_subset, isOpen_interior,
    hω_int⟩)

/-- **General parametric KL/MLE asymptotic normality (canonical `id` form, `γ = 0`)**. -/
theorem tendstoInDistribution_klMinimizer {I : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p : EuclideanSpace ℝ κ → Fin I → ℝ} {grad : EuclideanSpace ℝ κ → Fin I → EuclideanSpace ℝ κ}
    (hp01 : ∀ θ i, 0 < p θ i ∧ p θ i < 1)
    (hderiv : ∀ θ i, HasFDerivAt (fun θ' ↦ p θ' i) (innerSL ℝ (grad θ i)) θ)
    (hgrad_cont : ∀ i, Continuous (fun θ ↦ grad θ i))
    {Θ : Set (EuclideanSpace ℝ κ)} (hΘ_compact : IsCompact Θ) {θ₀ : EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → p θ i = p θ₀ i) → θ = θ₀)
    (hJ_unit : IsUnit (dpdJMatrix w (p θ₀) (grad θ₀) 0).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → EuclideanSpace ℝ κ}
    (hθ_meas : ∀ m, Measurable (θ_hat m)) (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ)
    (hθ_min : ∀ m ω,
      IsMinOn (paramWeightedKL p (K m) (failureCount (K m) ω)) Θ (θ_hat m ω)) :
    TendstoInDistribution (fun m ω ↦ √(totalDevices (K m) : ℝ) • (θ_hat m ω - θ₀)) atTop
      (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
      (fun m ↦ altSampleMeasure
        (fun i ↦ ⟨p θ₀ i, (hp01 θ₀ i).1.le, (hp01 θ₀ i).2.le⟩) (K m))
      (multivariateGaussian 0
        ((dpdJMatrix w (p θ₀) (grad θ₀) 0)⁻¹ * dpdKMatrix w (p θ₀) (grad θ₀) 0 *
          (dpdJMatrix w (p θ₀) (grad θ₀) 0)⁻¹)) :=
  tendstoInDistribution_klMinimizer_of_hasLaw hp01 hderiv hgrad_cont hΘ_compact hθ₀_int hident
    hJ_unit K hK_pos hKtot hw hθ_meas hθ_mem hθ_min HasLaw.id

end BahadurAndSandwich


end Papers.arxiv_2502_20467

end
