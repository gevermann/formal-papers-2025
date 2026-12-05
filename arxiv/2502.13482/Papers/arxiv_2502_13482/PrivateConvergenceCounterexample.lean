/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sarit Khirirat, Peter
   Richtárik, "Smoothed Normalization for Efficient Distributed Private Optimization",
   arXiv:2502.13482 (v1), https://arxiv.org/abs/2502.13482. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13482.PrivateConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Counterexample to Omitting the Dimension Factor in Theorem 2 (`arXiv:2502.13482v1`)

Constructs a compiling genuine-carrier counterexample refuting the un-repaired Theorem 2 bound
(`\label{thm:dp_n_norm21}`, `main.tex:464-476, 910`) when the dimension factor $d$ is omitted under
per-coordinate isotropic Gaussian client noise $z_i^k \sim \mathcal{N}(0, \sigma_{\mathrm{coord}}^2
I_d)$, verifying jointly all standing and local hypotheses of Theorem 2.

## Main declarations

* `Papers.arxiv_2502_13482.not_theorem_dpNormEc_without_dim_factor`: concrete $1$-client,
  $d = 2 \cdot 10^{12}$-dimensional smooth quadratic instance on `EuclideanSpace ℝ (Fin d)`
  ($f_0(x) = \frac{1}{2}\|x\|^2$, $L = L_{\max} = 1$, $f^{\inf} = 0$, $x^0 = e_0$,
  $g_0^0 = \frac{9}{10} e_0$, $R = \frac{1}{10}$, $\alpha = \frac{1}{100}$, $\beta = \frac{1}{10}$,
  $\gamma = \frac{1}{11}$, $K = 19$, $\sigma_{\mathrm{coord}} = 10^{-3}$) satisfying every
  hypothesis of Theorem 2 where $\min_{k \in [0, K]} \mathbb{E}[\|\nabla f(x^k)\|]$ strictly
  exceeds the $d$-free bound.

## Source correspondence

* Theorem 2 (`\label{thm:dp_n_norm21}`, `main.tex:464-476, 910`):
  `not_theorem_dpNormEc_without_dim_factor`.

## Formalization Notes

* Theorem 2 (`main.tex:474, 910`) omits the dimension factor $d$ under per-coordinate variance
  $\sigma_{\mathrm{coord}}^2$; `not_theorem_dpNormEc_without_dim_factor` refutes the $d$-free
  statement under all Theorem 2 hypotheses.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2502_13482

section Theorem2Counterexample

private lemma coord_abs_le_norm_euclid {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |v j| ≤ ‖v‖ := by
  have h1 : |v j| = |⟪EuclideanSpace.single j (1 : ℝ), v⟫| := by
    rw [EuclideanSpace.inner_single_left]; simp
  have h2 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (ι := Fin d) (𝕜 := ℝ)).1 j
  calc
    |v j| = |⟪EuclideanSpace.single j (1 : ℝ), v⟫| := h1
    _ ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ = ‖v‖ := by rw [h2, one_mul]

private lemma half_norm_sq_fderiv {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (innerSL ℝ x) x := by
  have hnorm2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  refine (hnorm2.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_id, smul_eq_mul]
  ring

private lemma half_norm_sq_grad {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x :=
  (hasGradientAt_iff_hasFDerivAt.2 (half_norm_sq_fderiv x)).gradient

private lemma isFiniteSumSmoothLowerBounded_half_norm_sq {d : ℕ} :
    let f_i : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) := by
  intro f_i
  have hf_lip : TauCeti.HasLipschitzGrad 1
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (gradient fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [half_norm_sq_grad]; exact half_norm_sq_fderiv x
    · rw [half_norm_sq_grad, half_norm_sq_grad, one_mul]
  have hobj : finiteSumObj f_i = fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    ext y; simp [finiteSumObj_def, f_i]
  refine ⟨Nat.zero_lt_one, fun y ↦ by rw [hobj]; positivity, ?_, fun _ ↦ hf_lip⟩
  rw [hobj]; exact hf_lip

private lemma norm_normEcIter_sub_x0_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    (α β γ : ℝ) (hγ0 : 0 ≤ γ) (f_i : Fin n → E → ℝ) (z : ℕ → Fin n → E)
    (x₀ : E) (g₀ : Fin n → E) (k : ℕ) :
    ‖(normEcIter α β γ f_i z x₀ g₀ k).x - x₀‖ ≤ (k : ℝ) * γ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ‖(normEcIter α β γ f_i z x₀ g₀ (k + 1)).x -
        (normEcIter α β γ f_i z x₀ g₀ k).x‖ ≤ γ :=
      norm_normEcStep_x_sub_le α β hγ0 f_i (z k) (normEcIter α β γ f_i z x₀ g₀ k)
    have hsplit : (normEcIter α β γ f_i z x₀ g₀ (k + 1)).x - x₀ =
        ((normEcIter α β γ f_i z x₀ g₀ (k + 1)).x -
          (normEcIter α β γ f_i z x₀ g₀ k).x) +
        ((normEcIter α β γ f_i z x₀ g₀ k).x - x₀) := by abel
    have htri := (congrArg norm hsplit).trans_le (norm_add_le _ _)
    push_cast; linarith

private lemma measurable_normEcIter_half_norm_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α β γ : ℝ) {z : ℕ → Fin 1 → Ω → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ (k : ℕ) (i : Fin 1), Measurable (z k i))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin 1 → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let f_i : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    Measurable (fun ω ↦ (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x) ∧
      Measurable (fun ω ↦ (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).g_i 0) ∧
      Measurable (fun ω ↦ (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).gHat) := by
  intro f_i
  have hm_sn : Measurable (smoothedNorm α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    ((measurable_const.add measurable_norm).inv).smul measurable_id
  have hm_sv : Measurable (serverNormalize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    measurable_norm.inv.smul measurable_id
  induction k with
  | zero => exact ⟨measurable_const, measurable_const, measurable_const⟩
  | succ k ih =>
    rcases ih with ⟨hx, hg0, hgHat⟩
    have hgrad : ∀ x : EuclideanSpace ℝ (Fin d), gradient (f_i 0) x = x := half_norm_sq_grad
    have hΔ : Measurable fun ω ↦ smoothedNorm α
        (gradient (f_i 0) (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k).x -
          (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k).g_i 0) := by
      simp_rw [hgrad]
      exact hm_sn.comp (hx.sub hg0)
    have hg0' : Measurable fun ω ↦
        (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).g_i 0 :=
      hg0.add (hΔ.const_smul β)
    have hsum : Measurable fun ω ↦ ∑ i : Fin 1,
        (smoothedNorm α
            (gradient (f_i i) (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k).x -
              (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k).g_i i) + z k i ω) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ by
        fin_cases i; exact hΔ.add (hz k 0)
    have hgHat' : Measurable fun ω ↦
        (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).gHat :=
      hgHat.add (hsum.const_smul (β * ((1 : ℕ) : ℝ)⁻¹))
    exact ⟨hx.sub ((hm_sv.comp hgHat').const_smul γ), hg0', hgHat'⟩

private lemma integrable_coord_gaussian' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {σ_coord : ℝ} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_law : P.map X =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) (j : Fin d) :
    Integrable (fun ω : Ω ↦ X ω j) P := by
  let S : Matrix (Fin d) (Fin d) ℝ := (σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ_coord)
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin d))) hS (i := j)
  let v0 : ℝ≥0 := (S j j).toNNReal
  have hint_g : Integrable (id : ℝ → ℝ)
      (gaussianReal ((0 : EuclideanSpace ℝ (Fin d)) j) v0) :=
    (memLp_id_gaussianReal' (μ := ((0 : EuclideanSpace ℝ (Fin d)) j)) (v := v0)
      1 ENNReal.one_ne_top).integrable le_rfl
  have hint_mv : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) (P.map X) := by
    rw [hX_law]
    exact hmp.integrable_comp_of_integrable hint_g
  exact (integrable_map_measure hint_mv.aestronglyMeasurable hX_meas.aemeasurable).1 hint_mv

private lemma integral_coord_gaussian_eq_zero' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {σ_coord : ℝ} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_law : P.map X =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) (j : Fin d) :
    ∫ ω : Ω, X ω j ∂P = 0 := by
  rw [← integral_map hX_meas.aemeasurable
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j).aestronglyMeasurable,
    hX_law, integral_eval_multivariateGaussian]
  simp

private lemma integrable_pow_two_gaussianReal (v : ℝ≥0) :
    Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 v) := by
  have hm := memLp_id_gaussianReal' (μ := 0) (v := v) 2 ENNReal.ofNat_ne_top
  simpa [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm

private lemma integrable_pow_four_gaussianReal (v : ℝ≥0) :
    Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 v) := by
  have hm := memLp_id_gaussianReal' (μ := 0) (v := v) (4 : ℝ≥0) ENNReal.coe_ne_top
  refine (hm.integrable_norm_rpow (by norm_num) ENNReal.coe_ne_top).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have h4 : |t| ^ 4 = t ^ 4 := by
    calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ 4 := by ring
  simpa [Real.norm_eq_abs] using h4

private lemma prob_sum_gaussian_norm_sq_lt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d)
    {σ_coord : ℝ} (hσ : 0 < σ_coord)
    {z : ℕ → Fin 1 → Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsIidGaussianClientNoise P σ_coord z) (l : ℕ) :
    P.real {ω : Ω | ‖∑ m ∈ Finset.range (l + 1), z m 0 ω‖ ^ 2 <
        (1 / 2 : ℝ) * ((l : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2} ≤ 8 / (d : ℝ) := by
  let W : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ m : Fin (l + 1), z m.1 0 ω
  have hW_eq : ∀ ω : Ω, ∑ m ∈ Finset.range (l + 1), z m 0 ω = W ω := fun ω ↦
    (Fin.sum_univ_eq_sum_range (fun m ↦ z m 0 ω) (l + 1)).symm
  simp_rw [hW_eq]
  let v : ℝ := ((l : ℝ) + 1) * σ_coord ^ 2
  have hv : 0 < v := by positivity
  let S_cov : Matrix (Fin d) (Fin d) ℝ := (σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_psd : S_cov.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ_coord)
  have hZm_gauss : ∀ m : ℕ, HasGaussianLaw (z m 0) P := fun m ↦ by
    have hG : IsGaussian (P.map (z m 0)) := by rw [hz.2.2 m 0]; infer_instance
    exact hG.hasGaussianLaw (hz.1 m 0).aemeasurable
  have hindep_m : iIndepFun (fun m : Fin (l + 1) ↦ z m.1 0) P :=
    hz.2.1.precomp (g := fun m : Fin (l + 1) ↦ (m.1, (0 : Fin 1))) fun a b h ↦
      Fin.ext (Prod.mk.inj h).1
  have hW_gauss : HasGaussianLaw W P :=
    iIndepFun.hasGaussianLaw_fun_sum (fun m ↦ hZm_gauss m.1) hindep_m
  let L_pi : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j : _)
  let W_c : Fin d → Ω → ℝ := fun j ω ↦ W ω j
  have hW_vec_gauss : HasGaussianLaw (fun ω ↦ (W_c · ω)) P :=
    hW_gauss.map_of_measurable L_pi (by fun_prop)
  have hW_c_gauss : ∀ j : Fin d, HasGaussianLaw (W_c j) P := fun j ↦ hW_vec_gauss.eval j
  have hW_c_meas : ∀ j : Fin d, Measurable (W_c j) := fun j ↦
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j).comp
      (Finset.measurable_sum Finset.univ fun m _ ↦ hz.1 m.1 0)
  have hW_c_eq : ∀ j ω, W_c j ω = ∑ m : Fin (l + 1), z m.1 0 ω j := fun j ω ↦ by
    dsimp only [W_c, W]; rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hW_c_mean : ∀ j : Fin d, ∫ ω, W_c j ω ∂P = 0 := fun j ↦ by
    simp_rw [hW_c_eq]
    rw [integral_finsetSum Finset.univ fun m _ ↦
      integrable_coord_gaussian' (hz.1 m.1 0) (hz.2.2 m.1 0) j]
    exact Finset.sum_eq_zero fun m _ ↦
      integral_coord_gaussian_eq_zero' (hz.1 m.1 0) (hz.2.2 m.1 0) j
  have hZ_memLp2 : ∀ (m : ℕ) (j : Fin d), MemLp (fun ω ↦ z m 0 ω j) 2 P := fun m j ↦
    ((hZm_gauss m).map_fun (EuclideanSpace.proj (𝕜 := ℝ) j)).memLp_two
  have hW_c_mul : ∀ j₁ j₂ : Fin d,
      ∫ ω, W_c j₁ ω * W_c j₂ ω ∂P = if j₁ = j₂ then v else 0 := by
    intro j₁ j₂
    have hprod : ∀ ω, W_c j₁ ω * W_c j₂ ω =
        ∑ m₁ : Fin (l + 1), ∑ m₂ : Fin (l + 1), z m₁.1 0 ω j₁ * z m₂.1 0 ω j₂ := fun ω ↦ by
      rw [hW_c_eq j₁ ω, hW_c_eq j₂ ω, Finset.sum_mul_sum]
    have hint_mul : ∀ m₁ m₂ : Fin (l + 1),
        Integrable (fun ω ↦ z m₁.1 0 ω j₁ * z m₂.1 0 ω j₂) P := fun m₁ m₂ ↦
      (hZ_memLp2 m₁.1 j₁).integrable_mul (hZ_memLp2 m₂.1 j₂)
    simp_rw [hprod]
    rw [integral_finsetSum Finset.univ fun m₁ _ ↦
      integrable_finsetSum Finset.univ fun m₂ _ ↦ hint_mul m₁ m₂]
    have hterm : ∀ m₁ m₂ : Fin (l + 1),
        ∫ ω, z m₁.1 0 ω j₁ * z m₂.1 0 ω j₂ ∂P =
          if m₁ = m₂ then (if j₁ = j₂ then σ_coord ^ 2 else 0) else 0 := by
      intro m₁ m₂
      by_cases hm : m₁ = m₂
      · subst hm
        simp only [ite_true]
        have hcomp : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j₁ * x j₂ := by fun_prop
        rw [← integral_map (hz.1 m₁.1 0).aemeasurable hcomp.aestronglyMeasurable, hz.2.2 m₁.1 0]
        let μG := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S_cov
        have hG_gauss : HasGaussianLaw (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            μG := IsGaussian.hasGaussianLaw_id
        have hG_mem : ∀ j : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) 2 μG := fun j ↦
          (hG_gauss.map_fun (EuclideanSpace.proj (𝕜 := ℝ) j)).memLp_two
        have hcov := covariance_eq_sub (hG_mem j₁) (hG_mem j₂)
        have hcov_val := covariance_eval_multivariateGaussian (μ := 0) hS_psd j₁ j₂
        have hm1 := integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S_cov j₁
        have hm2 := integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S_cov j₂
        simp only [PiLp.zero_apply] at hm1 hm2
        rw [hm1, hm2, mul_zero, sub_zero] at hcov
        have heq_cov : ∫ x : EuclideanSpace ℝ (Fin d), x j₁ * x j₂ ∂μG = S_cov j₁ j₂ := by
          simpa [Pi.mul_apply, μG] using hcov.symm.trans hcov_val
        rw [heq_cov]
        by_cases hj : j₁ = j₂ <;> simp [S_cov, hj]
      · simp only [ite_eq_right_iff.2 (fun h ↦ absurd h hm)]
        have hind := (hindep_m.indepFun hm).comp
          (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j₁)
          (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j₂)
        change ∫ ω, ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j₁) ∘ z m₁.1 0) ω *
            ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j₂) ∘ z m₂.1 0) ω ∂P = 0
        rw [hind.integral_fun_mul_eq_mul_integral
            (integrable_coord_gaussian' (hz.1 m₁.1 0) (hz.2.2 m₁.1 0) j₁).aestronglyMeasurable
            (integrable_coord_gaussian' (hz.1 m₂.1 0) (hz.2.2 m₂.1 0) j₂).aestronglyMeasurable,
          show ∫ ω, ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j₁) ∘ z m₁.1 0) ω ∂P = 0 from
            integral_coord_gaussian_eq_zero' (hz.1 m₁.1 0) (hz.2.2 m₁.1 0) j₁, zero_mul]
    have hsum_m₁ : ∀ m₁ : Fin (l + 1),
        (∫ ω, ∑ m₂ : Fin (l + 1), z m₁.1 0 ω j₁ * z m₂.1 0 ω j₂ ∂P) =
          if j₁ = j₂ then σ_coord ^ 2 else 0 := fun m₁ ↦ by
      rw [integral_finsetSum Finset.univ fun m₂ _ ↦ hint_mul m₁ m₂]
      simp [hterm m₁]
    simp_rw [hsum_m₁]
    by_cases hj : j₁ = j₂ <;> simp [hj, v, Nat.cast_add, Nat.cast_one]
  have hcov_zero : ∀ j₁ j₂ : Fin d, j₁ ≠ j₂ → cov[W_c j₁, W_c j₂; P] = 0 := by
    intro j₁ j₂ hj
    rw [covariance_eq_sub (hW_c_gauss j₁).memLp_two (hW_c_gauss j₂).memLp_two]
    simp only [Pi.mul_apply, hW_c_mean, mul_zero, sub_zero]
    rw [hW_c_mul j₁ j₂, ite_eq_right_iff.2 (fun h ↦ absurd h hj)]
  have hW_c_indep : iIndepFun W_c P := hW_vec_gauss.iIndepFun_of_covariance_eq_zero hcov_zero
  have hW_c_var : ∀ j : Fin d, Var[W_c j; P] = v := fun j ↦ by
    rw [variance_eq_sub (hW_c_gauss j).memLp_two]
    simp only [Pi.pow_apply, sq, hW_c_mean]
    simpa using hW_c_mul j j
  let vN : ℝ≥0 := ⟨v, hv.le⟩
  have hW_c_law : ∀ j : Fin d, P.map (W_c j) = gaussianReal 0 vN := fun j ↦ by
    rw [(hW_c_gauss j).map_eq_gaussianReal, hW_c_mean j, hW_c_var j]
    congr 1; exact Real.toNNReal_of_nonneg hv.le
  let Y : Fin d → Ω → ℝ := fun j ω ↦ (W_c j ω) ^ 2 - v
  have hY_indep : iIndepFun Y P :=
    hW_c_indep.comp (fun _ (t : ℝ) ↦ t ^ 2 - v) fun _ ↦ by fun_prop
  have hm2 := integrable_pow_two_gaussianReal vN
  have hm4 := integrable_pow_four_gaussianReal vN
  have : IsProbabilityMeasure (gaussianReal (0 : ℝ) vN) := inferInstance
  have hc_v : Integrable (fun _ : ℝ ↦ v) (gaussianReal 0 vN) := integrable_const v
  have hc_v2 : Integrable (fun _ : ℝ ↦ v ^ 2) (gaussianReal 0 vN) := integrable_const (v ^ 2)
  have hY_int : ∀ j : Fin d, Integrable (Y j) P := fun j ↦ by
    have hint_g : Integrable (fun t : ℝ ↦ t ^ 2 - v) (P.map (W_c j)) := by
      rw [hW_c_law j]; exact hm2.sub hc_v
    exact (integrable_map_measure hint_g.aestronglyMeasurable
      (hW_c_meas j).aemeasurable).1 hint_g
  have hY_sq_int : ∀ j : Fin d, Integrable (fun ω ↦ (Y j ω) ^ 2) P := fun j ↦ by
    have hexp : (fun t : ℝ ↦ (t ^ 2 - v) ^ 2) = fun t ↦ t ^ 4 - 2 * v * t ^ 2 + v ^ 2 :=
      funext fun t ↦ by ring
    have hint_g : Integrable (fun t : ℝ ↦ (t ^ 2 - v) ^ 2) (P.map (W_c j)) := by
      rw [hW_c_law j, hexp]
      exact (hm4.sub (hm2.const_mul (2 * v))).add hc_v2
    exact (integrable_map_measure hint_g.aestronglyMeasurable
      (hW_c_meas j).aemeasurable).1 hint_g
  have hvN : (vN : ℝ) = v := rfl
  have hY_mean : ∀ j : Fin d, ∫ ω, Y j ω ∂P = 0 := fun j ↦ by
    dsimp only [Y]
    rw [← integral_map (hW_c_meas j).aemeasurable
        (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2 - v).aestronglyMeasurable,
      hW_c_law j, integral_sub hm2 hc_v, integral_sq_gaussianReal, integral_const,
      probReal_univ, one_smul, hvN]
    ring
  have hY_sq : ∀ j : Fin d, ∫ ω, (Y j ω) ^ 2 ∂P = 2 * v ^ 2 := fun j ↦ by
    dsimp only [Y]
    rw [← integral_map (hW_c_meas j).aemeasurable
        (by fun_prop : Measurable fun t : ℝ ↦ (t ^ 2 - v) ^ 2).aestronglyMeasurable,
      hW_c_law j]
    have hexp : ∀ t : ℝ, (t ^ 2 - v) ^ 2 = t ^ 4 - 2 * v * t ^ 2 + v ^ 2 := fun t ↦ by ring
    simp_rw [hexp]
    have hm2' : Integrable (fun t : ℝ ↦ 2 * v * t ^ 2) (gaussianReal 0 vN) :=
      hm2.const_mul (2 * v)
    have hm42 : Integrable (fun t : ℝ ↦ t ^ 4 - 2 * v * t ^ 2) (gaussianReal 0 vN) :=
      hm4.sub hm2'
    rw [integral_add hm42 hc_v2, integral_sub hm4 hm2', integral_const_mul, integral_const]
    have h4 := integral_sub_pow_four_gaussianReal 0 vN
    have h2 := integral_sq_gaussianReal 0 vN
    simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h4 h2
    simp only [probReal_univ, one_smul]
    rw [h4, h2, hvN]; ring
  have hsum_Y_eq : ∀ ω : Ω, ‖W ω‖ ^ 2 - (d : ℝ) * v = ∑ j : Fin d, Y j ω := fun ω ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    have hsq : ∑ j : Fin d, ‖W ω j‖ ^ 2 = ∑ j : Fin d, (W_c j ω) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [W_c, Real.norm_eq_abs, sq_abs]
    rw [hsq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hint_pair : ∀ j₁ j₂ : Fin d, Integrable (fun ω ↦ Y j₁ ω * Y j₂ ω) P := fun j₁ j₂ ↦ by
    by_cases hj : j₁ = j₂
    · subst hj; simpa [sq] using hY_sq_int j₁
    · exact (hY_indep.indepFun hj).integrable_mul (hY_int j₁) (hY_int j₂)
  have hexp : ∀ ω : Ω, (‖W ω‖ ^ 2 - (d : ℝ) * v) ^ 2 =
      ∑ j₁ : Fin d, ∑ j₂ : Fin d, Y j₁ ω * Y j₂ ω := fun ω ↦ by
    rw [hsum_Y_eq ω, sq, Finset.sum_mul_sum]
  have hint_full : Integrable (fun ω : Ω ↦ (‖W ω‖ ^ 2 - (d : ℝ) * v) ^ 2) P := by
    simp_rw [hexp]
    exact integrable_finsetSum Finset.univ fun j₁ _ ↦
      integrable_finsetSum Finset.univ fun j₂ _ ↦ hint_pair j₁ j₂
  have hvar_eq : ∫ ω : Ω, (‖W ω‖ ^ 2 - (d : ℝ) * v) ^ 2 ∂P = 2 * (d : ℝ) * v ^ 2 := by
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun j₁ _ ↦
      integrable_finsetSum Finset.univ fun j₂ _ ↦ hint_pair j₁ j₂]
    have hrow : ∀ j₁ : Fin d, (∫ ω, ∑ j₂ : Fin d, Y j₁ ω * Y j₂ ω ∂P) = 2 * v ^ 2 := fun j₁ ↦ by
      rw [integral_finsetSum Finset.univ fun j₂ _ ↦ hint_pair j₁ j₂]
      have hterm : ∀ j₂ : Fin d, ∫ ω, Y j₁ ω * Y j₂ ω ∂P =
          if j₁ = j₂ then 2 * v ^ 2 else 0 := fun j₂ ↦ by
        by_cases hj : j₁ = j₂
        · subst hj; simp only [ite_true]; simpa [sq] using hY_sq j₁
        · simp only [ite_eq_right_iff.2 (fun h ↦ absurd h hj)]
          rw [(hY_indep.indepFun hj).integral_fun_mul_eq_mul_integral
            (hY_int j₁).aestronglyMeasurable (hY_int j₂).aestronglyMeasurable,
            hY_mean j₁, zero_mul]
      simp [hterm]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let ε : ℝ := ((1 / 2 : ℝ) * (d : ℝ) * v) ^ 2
  have hε : 0 < ε := by positivity
  have hsub : {ω : Ω | ‖W ω‖ ^ 2 < (1 / 2 : ℝ) * (d : ℝ) * v} ⊆
      {ω : Ω | ε ≤ (‖W ω‖ ^ 2 - (d : ℝ) * v) ^ 2} := fun ω hω ↦ by
    change ‖W ω‖ ^ 2 < (1 / 2 : ℝ) * (d : ℝ) * v at hω
    change ε ≤ (‖W ω‖ ^ 2 - (d : ℝ) * v) ^ 2
    have hdiff : (1 / 2 : ℝ) * (d : ℝ) * v ≤ (d : ℝ) * v - ‖W ω‖ ^ 2 := by linarith
    have h1 := pow_le_pow_left₀ (by positivity) hdiff 2
    have h2 : ((d : ℝ) * v - ‖W ω‖ ^ 2) ^ 2 = (‖W ω‖ ^ 2 - (d : ℝ) * v) ^ 2 := by ring
    dsimp only [ε]; linarith
  have hmul_le : ε * P.real {ω : Ω | ‖W ω‖ ^ 2 < (1 / 2 : ℝ) * (d : ℝ) * v} ≤
      2 * (d : ℝ) * v ^ 2 := by
    calc
      ε * P.real {ω : Ω | ‖W ω‖ ^ 2 < (1 / 2 : ℝ) * (d : ℝ) * v}
          ≤ ε * P.real {ω : Ω | ε ≤ (‖W ω‖ ^ 2 - (d : ℝ) * v) ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε.le
      _ ≤ ∫ ω, (‖W ω‖ ^ 2 - (d : ℝ) * v) ^ 2 ∂P :=
            mul_meas_ge_le_integral_of_nonneg
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_full ε
      _ = 2 * (d : ℝ) * v ^ 2 := hvar_eq
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hdiv : P.real {ω : Ω | ‖W ω‖ ^ 2 < (1 / 2 : ℝ) * (d : ℝ) * v} ≤
      (2 * (d : ℝ) * v ^ 2) / ε := (le_div_iff₀' hε).2 hmul_le
  have hcalc : (2 * (d : ℝ) * v ^ 2) / ε = 8 / (d : ℝ) := by
    dsimp only [ε]; field_simp [hd_pos.ne', hv.ne']; ring
  simpa only [v, mul_assoc, mul_left_comm] using hdiv.trans_eq hcalc

private lemma norm_dpNormEc_counterexample_good_ge {d : ℕ} (hd : 0 < d)
    (z : ℕ → Fin 1 → EuclideanSpace ℝ (Fin d))
    (hcoord : ∑ m ∈ Finset.range 19, |z m 0 ⟨0, hd⟩| ≤ 1)
    (hnorm : ∀ l ∈ Finset.range 19, (1000 : ℝ) ≤ ‖∑ m ∈ Finset.range (l + 1), z m 0‖) :
    let f_i : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    let g₀ : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ (9 / 10 : ℝ) • x₀
    ∀ k ∈ Finset.Iic 19,
      (9 / 10 : ℝ) ≤
        ‖gradient (finiteSumObj f_i)
          (normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ k).x‖ := by
  intro f_i x₀ g₀ k hk
  have hf_assm : IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) :=
    isFiniteSumSmoothLowerBounded_half_norm_sq
  let j₀ : Fin d := ⟨0, hd⟩
  have hx₀_norm : ‖x₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (ι := Fin d) (𝕜 := ℝ)).1 j₀
  have hx₀_j₀ : x₀ j₀ = 1 := by simp [x₀, j₀]
  have hR_init : ∀ i : Fin 1, ‖gradient (f_i i) x₀ - g₀ i‖ ≤ (1 / 10 : ℝ) := fun i ↦ by
    have hgrad : gradient (f_i i) x₀ = x₀ := half_norm_sq_grad x₀
    have hdiff : x₀ - g₀ i = (1 / 10 : ℝ) • x₀ := by
      dsimp only [g₀]
      calc x₀ - (9 / 10 : ℝ) • x₀ = (1 : ℝ) • x₀ - (9 / 10 : ℝ) • x₀ := by rw [one_smul]
        _ = ((1 : ℝ) - 9 / 10) • x₀ := (sub_smul _ _ _).symm
        _ = (1 / 10 : ℝ) • x₀ := by norm_num
    rw [hgrad, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), hx₀_norm, mul_one]
  have hinv : ∀ (l : ℕ), ‖(normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ l).x -
      (normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ (l + 1)).g_i 0‖ ≤ (1 / 10 : ℝ) := by
    intro l
    have hLmax : Finset.univ.sup'
        (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hf_assm.1))
        (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ : Fin 1 ↦ (1 : ℝ)) (Finset.mem_univ (0 : Fin 1)))
    have hγ_le : (1 / 11 : ℝ) * Finset.univ.sup'
        (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hf_assm.1))
        (fun _ : Fin 1 ↦ (1 : ℝ)) ≤ (1 / 10 : ℝ) * (1 / 10 : ℝ) / (1 / 100 + 1 / 10) := by
      rw [hLmax]; norm_num
    have h2 := (normEcIter_error_invariants (α := 1 / 100) (β := 1 / 10) (γ := 1 / 11)
      (R := 1 / 10) hf_assm (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) z x₀ g₀ hR_init hγ_le l).2 0
    have hgrad0 : ∀ x, gradient (f_i 0) x = x := half_norm_sq_grad
    rw [hgrad0] at h2
    exact h2
  have hstep_coord : ∀ l < 19,
      |(normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ (l + 1)).x j₀ -
        (normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ l).x j₀| ≤ (1 / 250 : ℝ) := by
    intro l hl
    let st := normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ l
    let st1 := normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ (l + 1)
    have hx_dist := norm_normEcIter_sub_x0_le (1 / 100) (1 / 10) (1 / 11)
      (by norm_num) f_i z x₀ g₀ l
    have hx_norm : ‖st.x‖ ≤ 30 / 11 := by
      have h1 : ‖st.x‖ ≤ ‖st.x - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (st.x - x₀) x₀
      have h2 : (l : ℝ) ≤ 19 := by exact_mod_cast hl.le
      nlinarith [hx₀_norm]
    have hg1_norm : ‖st1.g_i 0‖ ≤ 3 := by
      have h1 : st1.g_i 0 = st.x - (st.x - st1.g_i 0) := by abel
      have h2 := (congrArg norm h1).trans_le (norm_sub_le _ _)
      linarith [hinv l]
    have hgHat_eq : st1.gHat =
        st1.g_i 0 + (1 / 10 : ℝ) • ∑ m ∈ Finset.range (l + 1), z m 0 := by
      have hdiff := dpNormEc_server_client_diff_eq (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ (l + 1)
      dsimp only at hdiff
      have hsum_i : ((1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 1, st1.g_i i = st1.g_i 0 := by simp [st1]
      have hsum_prod :
          ∑ p ∈ Finset.range (l + 1) ×ˢ (Finset.univ : Finset (Fin 1)), z p.1 p.2 =
            ∑ m ∈ Finset.range (l + 1), z m 0 := by rw [Finset.sum_product]; simp
      have h1 : (1 / 10 : ℝ) * ((1 : ℕ) : ℝ)⁻¹ = 1 / 10 := by norm_num
      rw [hsum_i, hsum_prod, h1] at hdiff
      exact eq_add_of_sub_eq' hdiff
    have hW_norm := hnorm l (Finset.mem_range.2 hl)
    have hgHat_norm : (97 : ℝ) ≤ ‖st1.gHat‖ := by
      have htri : ‖(1 / 10 : ℝ) • ∑ m ∈ Finset.range (l + 1), z m 0‖ ≤
          ‖st1.gHat‖ + ‖st1.g_i 0‖ := by
        have hsplit : (1 / 10 : ℝ) • ∑ m ∈ Finset.range (l + 1), z m 0 =
            st1.gHat - st1.g_i 0 := by rw [hgHat_eq]; abel
        exact (congrArg norm hsplit).trans_le (norm_sub_le _ _)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
      linarith
    have hgHat_j₀ : |st1.gHat j₀| ≤ 31 / 10 := by
      rw [hgHat_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
      have htri := abs_add_le (st1.g_i 0 j₀) ((1 / 10 : ℝ) * ∑ m ∈ Finset.range (l + 1), z m 0 j₀)
      have hsum_abs : |∑ m ∈ Finset.range (l + 1), z m 0 j₀| ≤ 1 := by
        have h1 := Finset.abs_sum_le_sum_abs (fun m ↦ z m 0 j₀) (Finset.range (l + 1))
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ |z m 0 j₀|)
          (Finset.range_mono (Nat.succ_le_of_lt hl)) (fun _ _ _ ↦ abs_nonneg _)
        linarith [hcoord]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)] at htri
      linarith [coord_abs_le_norm_euclid (st1.g_i 0) j₀]
    have hdx_j₀ : st1.x j₀ - st.x j₀ =
        -((1 / 11 : ℝ) * (‖st1.gHat‖⁻¹ * st1.gHat j₀)) := by
      have hx_eq : st1.x = st.x - (1 / 11 : ℝ) • serverNormalize st1.gHat := by
        simp [st1, normEcIter_succ, normEcStep_x, st]
      rw [hx_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simp [serverNormalize_def]
    rw [hdx_j₀, abs_neg, abs_mul, abs_mul, abs_inv, abs_norm,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 11)]
    have hinv_le : ‖st1.gHat‖⁻¹ ≤ (97 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hgHat_norm
    calc
      (1 / 11 : ℝ) * (‖st1.gHat‖⁻¹ * |st1.gHat j₀|)
          ≤ (1 / 11 : ℝ) * ((97 : ℝ)⁻¹ * (31 / 10 : ℝ)) := by gcongr
      _ ≤ 1 / 250 := by norm_num
  have hcoord_k : ∀ l ≤ 19,
      |(normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ l).x j₀ - x₀ j₀| ≤
        (l : ℝ) * (1 / 250 : ℝ) := by
    intro l hl
    induction l with
    | zero => simp
    | succ l ih =>
      have hl19 : l < 19 := Nat.lt_of_succ_le hl
      have h1 := ih hl19.le
      have h2 := hstep_coord l hl19
      have hsplit : (normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ (l + 1)).x j₀ - x₀ j₀ =
          ((normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ (l + 1)).x j₀ -
            (normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ l).x j₀) +
          ((normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ l).x j₀ - x₀ j₀) := by ring
      have htri := (congrArg abs hsplit).trans_le (abs_add_le _ _)
      push_cast; linarith
  have hk19 : k ≤ 19 := Finset.mem_Iic.1 hk
  have hdiff_k := hcoord_k k hk19
  have hk_real : (k : ℝ) ≤ 19 := by exact_mod_cast hk19
  have hj₀_lb : (9 / 10 : ℝ) ≤
      |(normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ k).x j₀| := by
    have h := abs_sub_abs_le_abs_sub
      (x₀ j₀) ((normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ k).x j₀)
    have hsym : |x₀ j₀ - (normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ k).x j₀| =
        |(normEcIter (1 / 100) (1 / 10) (1 / 11) f_i z x₀ g₀ k).x j₀ - x₀ j₀| := abs_sub_comm _ _
    rw [hsym, hx₀_j₀, abs_one] at h
    rw [hx₀_j₀] at hdiff_k
    linarith
  have hobj : finiteSumObj f_i = fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    ext y; simp [finiteSumObj_def, f_i]
  rw [hobj, half_norm_sq_grad]
  exact hj₀_lb.trans (coord_abs_le_norm_euclid _ j₀)

/-- **Counterexample to omitting the dimension factor $d$ in Theorem 2 (`main.tex:474, 910`)**:
on $n = 1$, $d = 2 \cdot 10^{12}$, smooth quadratic $f_0(x) = \frac{1}{2}\|x\|^2$ ($L = L_0 = 1$,
$f^{\inf} = 0$), $\alpha = \frac{1}{100}$, $\beta = \frac{1}{10}$, $\gamma = \frac{1}{11}$,
$x^0 = e_0$, $g_0^0 = \frac{9}{10} e_0$ ($R = \frac{1}{10}$), $K = 19$, and canonical i.i.d.
isotropic Gaussian noise $z_0^k \sim \mathcal{N}(0, 10^{-6} I_d)$ ($\sigma_{\mathrm{coord}} =
10^{-3}$), every hypothesis of Theorem 2 (`thm:dp_n_norm21`) holds, yet
$\min_{k \in [0, K]} \mathbb{E}[\|\nabla f(x^k)\|] > \frac{f(x^0) - f^{\inf}}{\gamma (K + 1)} +
2 R + \frac{L}{2}\gamma + 2\sqrt{\beta^2 (K + 1)\sigma_{\mathrm{coord}}^2}$. -/
theorem not_theorem_dpNormEc_without_dim_factor :
    let d : ℕ := 2 * 10 ^ 12
    let P := canonicalDpNoiseMeasure 1 d (1 / 1000 : ℝ)
    let z := canonicalDpNoise 1 d
    let f_i : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let f_inf : ℝ := 0
    let L : ℝ := 1
    let L_i : Fin 1 → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 100
    let β : ℝ := 1 / 10
    let γ : ℝ := 1 / 11
    let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by norm_num⟩ 1
    let g₀ : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ (9 / 10 : ℝ) • x₀
    let K : ℕ := 19
    let hne : (Finset.univ : Finset (Fin 1)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 Nat.zero_lt_one)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    let R : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
    IsIidGaussianClientNoise P (1 / 1000 : ℝ) z ∧
      IsFiniteSumSmoothLowerBounded f_i f_inf L L_i ∧
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < L_max ∧
      β / (α + R) < 1 ∧
      γ ≤ (β * R / (α + R)) / L_max ∧
      (finiteSumObj f_i x₀ - f_inf) / (γ * ((K : ℝ) + 1)) + 2 * R + (L / 2) * γ +
          2 * Real.sqrt (β ^ 2 * ((K : ℝ) + 1) * (1 / 1000 : ℝ) ^ 2) <
        (Finset.Iic K).inf' Finset.nonempty_Iic
          (fun k ↦ ∫ ω,
            ‖gradient (finiteSumObj f_i)
              (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ∂P) := by
  intro d P z f_i f_inf L L_i α β γ x₀ g₀ K hne L_max R
  have hd : 0 < d := by dsimp [d]; norm_num
  have hσ : (0 : ℝ) < 1 / 1000 := by norm_num
  have hz : IsIidGaussianClientNoise P (1 / 1000 : ℝ) z :=
    isIidGaussianClientNoise_canonical 1 d (1 / 1000)
  have hf_assm : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i :=
    isFiniteSumSmoothLowerBounded_half_norm_sq
  let j₀ : Fin d := ⟨0, hd⟩
  have hx₀_norm : ‖x₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (ι := Fin d) (𝕜 := ℝ)).1 j₀
  have hR_val : R = 1 / 10 := by
    have h0 : ‖gradient (f_i 0) x₀ - g₀ 0‖ = 1 / 10 := by
      have hgrad : gradient (f_i 0) x₀ = x₀ := half_norm_sq_grad x₀
      have hdiff : x₀ - g₀ 0 = (1 / 10 : ℝ) • x₀ := by
        dsimp only [g₀]
        calc x₀ - (9 / 10 : ℝ) • x₀ = (1 : ℝ) • x₀ - (9 / 10 : ℝ) • x₀ := by rw [one_smul]
          _ = ((1 : ℝ) - 9 / 10) • x₀ := (sub_smul _ _ _).symm
          _ = (1 / 10 : ℝ) • x₀ := by norm_num
      rw [hgrad, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), hx₀_norm, mul_one]
    exact le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; exact h0.le)
      (h0.symm.trans_le (Finset.le_sup' (fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖)
        (Finset.mem_univ (0 : Fin 1))))
  have hLmax_val : L_max = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' L_i (Finset.mem_univ (0 : Fin 1)))
  have hfx₀ : finiteSumObj f_i x₀ - f_inf = 1 / 2 := by
    simp [finiteSumObj_def, f_i, f_inf, hx₀_norm]
  let bad₀ : Set ((ℕ × Fin 1) → EuclideanSpace ℝ (Fin d)) :=
    {ω | (1 : ℝ) ≤ ∑ m ∈ Finset.range 19, |z m 0 ω j₀|}
  let bad₁ : ℕ → Set ((ℕ × Fin 1) → EuclideanSpace ℝ (Fin d)) :=
    fun l ↦ {ω | ‖∑ m ∈ Finset.range (l + 1), z m 0 ω‖ ^ 2 <
      (1 / 2 : ℝ) * ((l : ℝ) + 1) * (d : ℝ) * (1 / 1000 : ℝ) ^ 2}
  let bad : Set ((ℕ × Fin 1) → EuclideanSpace ℝ (Fin d)) :=
    bad₀ ∪ ⋃ l ∈ Finset.range 19, bad₁ l
  have hbad₀_meas : MeasurableSet bad₀ :=
    measurableSet_le measurable_const
      (Finset.measurable_sum (Finset.range 19) fun m _ ↦
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ |x j₀|).comp (hz.1 m 0))
  have hbad₁_meas : ∀ l : ℕ, MeasurableSet (bad₁ l) := fun l ↦
    measurableSet_lt
      ((measurable_norm.comp
        (Finset.measurable_sum (Finset.range (l + 1)) fun m _ ↦ hz.1 m 0)).pow_const 2)
      measurable_const
  have hbad_meas : MeasurableSet bad :=
    hbad₀_meas.union (Finset.measurableSet_biUnion (Finset.range 19) fun l _ ↦ hbad₁_meas l)
  have hprob_bad₀ : P.real bad₀ ≤ 19 / 1000 := by
    let φ : ((ℕ × Fin 1) → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun ω ↦ ∑ m ∈ Finset.range 19, |z m 0 ω j₀|
    let vσ : ℝ≥0 := ((1 / 1000 : ℝ) ^ 2).toNNReal
    have hvσ : (vσ : ℝ) = (1 / 1000 : ℝ) ^ 2 := by
      simp [vσ]
    have : IsProbabilityMeasure (gaussianReal (0 : ℝ) vσ) := inferInstance
    have hint_m : ∀ m : ℕ, Integrable (fun ω ↦ |z m 0 ω j₀|) P ∧
        ∫ ω, |z m 0 ω j₀| ∂P ≤ 1 / 1000 := fun m ↦ by
      have hi := (integrable_coord_gaussian' (hz.1 m 0) (hz.2.2 m 0) j₀).abs
      have hm_coord : Measurable fun ω ↦ z m 0 ω j₀ :=
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j₀).comp (hz.1 m 0)
      have hcoord_law : P.map (fun ω ↦ z m 0 ω j₀) = gaussianReal 0 vσ := by
        change P.map ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j₀) ∘ z m 0) = gaussianReal 0 vσ
        rw [← Measure.map_map (by fun_prop) (hz.1 m 0), hz.2.2 m 0]
        have hmp := measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin d)))
          (Matrix.PosSemidef.one.smul (sq_nonneg (1 / 1000 : ℝ))) (i := j₀)
        simpa [vσ, Matrix.smul_apply, smul_eq_mul] using hmp.map_eq
      have hint_g : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 vσ) :=
        integrable_abs_gaussianReal 0 _
      have hint_g2 := integrable_pow_two_gaussianReal vσ
      have hint_rhs : Integrable (fun t : ℝ ↦ (500 : ℝ) * t ^ 2 + (1 / 2000 : ℝ))
          (gaussianReal 0 vσ) :=
        (hint_g2.const_mul 500).add (integrable_const (μ := gaussianReal 0 vσ) (1 / 2000 : ℝ))
      have hmon := integral_mono hint_g hint_rhs fun t ↦ by
        have hsq : 0 ≤ (|t| - (1 / 1000 : ℝ)) ^ 2 := sq_nonneg _
        nlinarith [sq_abs t]
      rw [integral_add (hint_g2.const_mul 500)
          (integrable_const (μ := gaussianReal 0 vσ) (1 / 2000 : ℝ)),
        integral_const_mul, integral_sq_gaussianReal, integral_const, hvσ] at hmon
      simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, probReal_univ, one_smul] at hmon
      norm_num at hmon
      have heq : ∫ ω, |z m 0 ω j₀| ∂P = ∫ t : ℝ, |t| ∂gaussianReal 0 vσ := by
        rw [← integral_map hm_coord.aemeasurable continuous_abs.measurable.aestronglyMeasurable,
          hcoord_law]
      refine ⟨hi, ?_⟩
      linarith
    have hφ_int : Integrable φ P :=
      integrable_finsetSum (Finset.range 19) fun m _ ↦ (hint_m m).1
    have hφ_le : ∫ ω, φ ω ∂P ≤ 19 / 1000 := by
      dsimp only [φ]
      rw [integral_finsetSum (Finset.range 19) fun m _ ↦ (hint_m m).1]
      exact (Finset.sum_le_sum fun m _ ↦ (hint_m m).2).trans_eq (by norm_num)
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      hφ_int (1 : ℝ)
    simpa [bad₀, φ] using hmk.trans hφ_le
  have hprob_bad₁ : P.real (⋃ l ∈ Finset.range 19, bad₁ l) ≤ 1 / 1000 := by
    have h1 := measureReal_biUnion_finset_le (μ := P) (Finset.range 19) bad₁
    have h2 : ∑ l ∈ Finset.range 19, P.real (bad₁ l) ≤
        ∑ _l ∈ Finset.range 19, (8 / (d : ℝ)) :=
      Finset.sum_le_sum fun l _ ↦ prob_sum_gaussian_norm_sq_lt_le hd hσ hz l
    have h3 : (∑ _l ∈ Finset.range 19, (8 / (d : ℝ))) ≤ 1 / 1000 := by dsimp only [d]; norm_num
    linarith
  have hprob_good : (49 / 50 : ℝ) ≤ P.real badᶜ := by
    have hbu := measureReal_union_le (μ := P) bad₀ (⋃ l ∈ Finset.range 19, bad₁ l)
    rw [measureReal_compl hbad_meas, probReal_univ]; dsimp only [bad]; linarith
  have hgrad_lb : ∀ k ∈ Finset.Iic K, (441 / 500 : ℝ) ≤
      ∫ ω, ‖gradient (finiteSumObj f_i)
        (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ∂P := by
    intro k hk
    let G := fun ω ↦ ‖gradient (finiteSumObj f_i)
      (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖
    have hgrad_cont : Continuous (gradient (finiteSumObj f_i)) :=
      (LipschitzWith.of_dist_le' fun x₁ x₂ ↦ by
        simpa [dist_eq_norm] using hf_assm.2.2.1.lipschitz x₁ x₂).continuous
    have hG_meas : Measurable G :=
      measurable_norm.comp
        (hgrad_cont.measurable.comp (measurable_normEcIter_half_norm_sq α β γ hz.1 x₀ g₀ k).1)
    have hG_int : Integrable G P := by
      refine Integrable.of_bound hG_meas.aestronglyMeasurable
        (‖gradient (finiteSumObj f_i) x₀‖ + L * ((k : ℝ) * γ))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have h1 := hf_assm.2.2.1.lipschitz (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x x₀
      have h2 : G ω ≤ ‖gradient (finiteSumObj f_i)
          (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x -
          gradient (finiteSumObj f_i) x₀‖ + ‖gradient (finiteSumObj f_i) x₀‖ := by
        simpa [G, add_comm] using norm_le_insert'
          (gradient (finiteSumObj f_i)
            (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x)
          (gradient (finiteSumObj f_i) x₀)
      have h3 := mul_le_mul_of_nonneg_left
        (norm_normEcIter_sub_x0_le α β γ (by norm_num [γ]) f_i (fun l i ↦ z l i ω) x₀ g₀ k)
        hf_assm.2.2.1.nonneg
      linarith
    let ind : ((ℕ × Fin 1) → EuclideanSpace ℝ (Fin d)) → ℝ :=
      badᶜ.indicator (fun _ ↦ (9 / 10 : ℝ))
    have hind_int : Integrable ind P := (integrable_const (9 / 10 : ℝ)).indicator hbad_meas.compl
    have hind_le : ∀ ω, ind ω ≤ G ω := by
      intro ω
      by_cases hω : ω ∈ badᶜ
      · have hcoord_le : ∑ m ∈ Finset.range 19, |z m 0 ω j₀| ≤ 1 := by
          by_contra hlt; exact hω (Or.inl (not_le.1 hlt).le)
        have hnorm_ge : ∀ l ∈ Finset.range 19,
            (1000 : ℝ) ≤ ‖∑ m ∈ Finset.range (l + 1), z m 0 ω‖ := by
          intro l hl
          have hge : (1 / 2 : ℝ) * ((l : ℝ) + 1) * (d : ℝ) * (1 / 1000 : ℝ) ^ 2 ≤
              ‖∑ m ∈ Finset.range (l + 1), z m 0 ω‖ ^ 2 := by
            by_contra hlt; exact hω (Or.inr (Set.mem_iUnion₂.2 ⟨l, hl, not_le.1 hlt⟩))
          have h1000 : (1000 : ℝ) ^ 2 ≤
              (1 / 2 : ℝ) * ((l : ℝ) + 1) * (d : ℝ) * (1 / 1000 : ℝ) ^ 2 := by
            have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
            dsimp only [d]; nlinarith
          nlinarith [norm_nonneg (∑ m ∈ Finset.range (l + 1), z m 0 ω)]
        have hgood := norm_dpNormEc_counterexample_good_ge hd (fun l i ↦ z l i ω)
          hcoord_le hnorm_ge k hk
        dsimp only [ind]
        rw [Set.indicator_of_mem hω]
        exact hgood
      · simp [ind, Set.indicator_of_notMem hω, G, norm_nonneg]
    have hmon := integral_mono hind_int hG_int hind_le
    have hind_val : ∫ ω, ind ω ∂P = (9 / 10 : ℝ) * P.real badᶜ := by
      rw [integral_indicator hbad_meas.compl, setIntegral_const, smul_eq_mul, mul_comm]
    rw [hind_val] at hmon
    linarith
  have hinf_lb := Finset.le_inf' Finset.nonempty_Iic _ hgrad_lb
  have hsqrt_le : Real.sqrt (β ^ 2 * ((K : ℝ) + 1) * (1 / 1000 : ℝ) ^ 2) ≤ 1 / 2000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by dsimp only [β, K]; norm_num⟩
  refine ⟨hz, hf_assm, by norm_num [α], by norm_num [β], by norm_num [γ], ?_, ?_, ?_, ?_⟩
  · rw [hLmax_val]; norm_num
  · rw [hR_val]; norm_num [α, β]
  · rw [hR_val, hLmax_val]; norm_num [α, β, γ]
  · rw [hfx₀, hR_val]; dsimp only [L, α, β, γ, K] at hsqrt_le ⊢; linarith

end Theorem2Counterexample

end Papers.arxiv_2502_13482
