module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Caponera, Vinicius Ferreira, Emilio
   Porcu, "Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures",
   arXiv:2511.23008, https://arxiv.org/abs/2511.23008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Papers.arxiv_2511_23008.FeldmanHajekSphere
public import Papers.arxiv_2511_23008.Multiquadratic
public import Papers.arxiv_2511_23008.MultiquadraticField
public import Papers.arxiv_2511_23008.SphericalCovariance
public import Papers.arxiv_2511_23008.SphericalField
public import Papers.arxiv_2511_23008.SphericalIsotropic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multiquadratic Kernel Realization on Hyperspheres (Proposition 3.3)

Completes Proposition 3.3 of Caponera, Ferreira, and Porcu, *Functional Gaussian Fields on
Hyperspheres with their Equivalent Gaussian Measures*, under standard Lean axioms, using the
Karhunen–Loève multiquadratic spherical field `multiquadraticKLField` from
`Papers.«arxiv-2511.23008».MultiquadraticField`.

## Main declarations

* `Papers.«arxiv-2511.23008».isGaussian_map_fieldPathLp_multiquadraticKLField`: $L^2(\mathbb{S}^d;
  \mathbb{R}^2)$ path-law Gaussianity and identification with
  `hilbertGaussian 0 (schoenbergCovOp d (multiquadraticModeOp d · ...))`.
* `Papers.«arxiv-2511.23008».exists_isotropicGaussianField_multiquadratic`: existence of an
  isotropic $\mathbb{R}^2$-valued Gaussian random field on $\mathbb{S}^d$ realizing
  `multiquadraticExactKernel`.
* `Papers.«arxiv-2511.23008».multiquadraticExactKernel_posSemidef`: finite-configuration positive
  semidefiniteness of `multiquadraticExactKernel` on $\mathbb{S}^d$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Metric Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2511_23008

local notation "𝕊" d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "σₛ" d:arg =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Characteristic functions and Gaussianity of Karhunen–Loève laws -/

section GaussianRealization

variable {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}

private def mqIdxFinset (d L : ℕ) : Finset (MultiquadraticKLIdx d) :=
  (Finset.range L).sigma fun l ↦
    (Finset.univ : Finset (Fin (sphericalHarmonicDim d l))) ×ˢ (Finset.univ : Finset (Fin 2))

private lemma tendsto_finsetSum {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) (f : ι → ℕ → β) (g : ι → β)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf _ (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_cexp_inner_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let u : ℝ := a - b
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (u / 2) ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
    have h2 := Real.cos_two_mul (u / 2)
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    ring_nf at h2 hsc ⊢; nlinarith [Real.sin_sq_add_cos_sq u]
  have hsin : |Real.sin (u / 2)| ^ 2 ≤ |u / 2| ^ 2 :=
    sq_le_sq.2 (by simpa using Real.abs_sin_le_abs)
  have h2u : 4 * |u / 2| ^ 2 = |u| ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [← sq_abs (Real.sin (u / 2))] at hsq
  nlinarith [norm_nonneg (Complex.exp ((u : ℂ) * Complex.I) - 1), abs_nonneg u]

private lemma integral_cexp_finset_sum_kl (L : ℕ) (w : MultiquadraticKLIdx d → ℝ) :
    (∫ ω : MultiquadraticKLIdx d → ℝ,
        Complex.exp (((∑ p ∈ mqIdxFinset d L, w p * ω p : ℝ) : ℂ) * Complex.I)
        ∂(multiquadraticKLMeasure d)) =
      Complex.exp (-(((∑ p ∈ mqIdxFinset d L, w p ^ 2 : ℝ) : ℂ) / 2)) := by
  rw [multiquadraticKLMeasure_def]
  have hind : iIndepFun
      (fun (p : mqIdxFinset d L) (ω : MultiquadraticKLIdx d → ℝ) ↦
        Complex.exp (((w p.1 * ω p.1 : ℝ) : ℂ) * Complex.I))
      (Measure.infinitePi fun _ : MultiquadraticKLIdx d ↦ gaussianReal 0 1) :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : MultiquadraticKLIdx d ↦ gaussianReal 0 1)).precomp Subtype.val_injective).comp
      (fun (p : mqIdxFinset d L) (u : ℝ) ↦ Complex.exp (((w p.1 * u : ℝ) : ℂ) * Complex.I))
      (fun _ ↦ by fun_prop)
  have hpt (ω : MultiquadraticKLIdx d → ℝ) :
      Complex.exp (((∑ p ∈ mqIdxFinset d L, w p * ω p : ℝ) : ℂ) * Complex.I) =
      ∏ p : mqIdxFinset d L, Complex.exp (((w p.1 * ω p.1 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      ← Finset.prod_coe_sort (mqIdxFinset d L)]
  simp_rw [hpt]
  rw [hind.integral_fun_prod_eq_prod_integral (fun p ↦
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).measurable.comp (measurable_pi_apply p.1)).aestronglyMeasurable)]
  have hfac (p : mqIdxFinset d L) :
      (∫ ω : MultiquadraticKLIdx d → ℝ,
        Complex.exp (((w p.1 * ω p.1 : ℝ) : ℂ) * Complex.I)
        ∂(Measure.infinitePi fun _ : MultiquadraticKLIdx d ↦ gaussianReal 0 1)) =
      Complex.exp (-(((w p.1 ^ 2 : ℝ) : ℂ) / 2)) := by
    have hcf :
        (∫ ω : MultiquadraticKLIdx d → ℝ,
          Complex.exp (((w p.1 * ω p.1 : ℝ) : ℂ) * Complex.I)
          ∂(Measure.infinitePi fun _ : MultiquadraticKLIdx d ↦ gaussianReal 0 1)) =
          charFun ((Measure.infinitePi fun _ : MultiquadraticKLIdx d ↦ gaussianReal 0 1).map
            fun ω ↦ ω p.1) (w p.1) := by
      rw [charFun_apply_real, integral_map (measurable_pi_apply p.1).aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Complex.ofReal_mul])
    rw [hcf, Measure.infinitePi_map_eval _ p.1, charFun_gaussianReal]
    congr 1; push_cast; ring
  simp_rw [hfac]
  rw [← Complex.exp_sum,
    Finset.sum_coe_sort (mqIdxFinset d L) (fun p ↦ -(((w p ^ 2 : ℝ) : ℂ) / 2)),
    Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum]

private lemma integral_sq_finset_sum_kl (L : ℕ) (w : MultiquadraticKLIdx d → ℝ) :
    ∫ ω : MultiquadraticKLIdx d → ℝ, (∑ p ∈ mqIdxFinset d L, w p * ω p) ^ 2
        ∂(multiquadraticKLMeasure d) =
      ∑ p ∈ mqIdxFinset d L, w p ^ 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hi (p q : MultiquadraticKLIdx d) :
      Integrable (fun ω : MultiquadraticKLIdx d → ℝ ↦ (w p * ω p) * (w q * ω q))
        (multiquadraticKLMeasure d) := by
    rw [multiquadraticKLMeasure_def]
    exact (((memLp_eval_infinitePi_gaussianReal p).integrable_mul
      (memLp_eval_infinitePi_gaussianReal q)).const_mul (w p * w q)).congr
      (ae_of_all _ fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hi p q]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hi p q, multiquadraticKLMeasure_def]
  simp_rw [show ∀ q (ω : MultiquadraticKLIdx d → ℝ),
      (w p * ω p) * (w q * ω q) = (w p * w q) * (ω p * ω q) from fun _ _ ↦ by ring,
    integral_const_mul]
  rw [Finset.sum_eq_single p]
  · rw [integral_eval_mul_self_infinitePi_gaussianReal, mul_one, ← sq]
  · intro q _ hqp
    rw [integral_eval_mul_ne_infinitePi_gaussianReal hqp.symm, mul_zero]
  · intro hnp; exact (hnp hp).elim

private lemma charFun_map_of_L2_tendsto_finset_sum {Y : (MultiquadraticKLIdx d → ℝ) → ℝ}
    (hY : MemLp Y 2 (multiquadraticKLMeasure d)) (w : MultiquadraticKLIdx d → ℝ)
    (hconv : Tendsto (fun L : ℕ ↦
      ∫ ω, (∑ p ∈ mqIdxFinset d L, w p * ω p - Y ω) ^ 2 ∂(multiquadraticKLMeasure d))
      atTop (𝓝 0)) :
    Tendsto (fun L : ℕ ↦ ∑ p ∈ mqIdxFinset d L, w p ^ 2) atTop
      (𝓝 (∫ ω, Y ω ^ 2 ∂(multiquadraticKLMeasure d))) ∧
    ∀ t : ℝ, charFun ((multiquadraticKLMeasure d).map Y) t =
      Complex.exp (-(((∫ ω, Y ω ^ 2 ∂(multiquadraticKLMeasure d)) * t ^ 2 : ℝ) : ℂ) / 2) := by
  let F (L : ℕ) (ω : MultiquadraticKLIdx d → ℝ) : ℝ := ∑ p ∈ mqIdxFinset d L, w p * ω p
  have hconv' : Tendsto (fun L : ℕ ↦
      ∫ ω, (F L ω - Y ω) ^ 2 ∂(multiquadraticKLMeasure d)) atTop (𝓝 0) := hconv
  have hF (L : ℕ) : MemLp (F L) 2 (multiquadraticKLMeasure d) := by
    dsimp only [F]; rw [multiquadraticKLMeasure_def]
    exact memLp_finsetSum _ fun p _ ↦ (memLp_eval_infinitePi_gaussianReal p).const_mul (w p)
  have hint_Y : Integrable (fun ω ↦ Y ω ^ 2) (multiquadraticKLMeasure d) :=
    (hY.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun _ ↦ by simp [sq_abs])
  have hint_F (L : ℕ) : Integrable (fun ω ↦ F L ω ^ 2) (multiquadraticKLMeasure d) :=
    ((hF L).integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun _ ↦ by simp [sq_abs])
  have hint_d (L : ℕ) : Integrable (fun ω ↦ (F L ω - Y ω) ^ 2) (multiquadraticKLMeasure d) :=
    (((hF L).sub hY).integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun _ ↦ by simp [sq_abs])
  let V : ℝ := ∫ ω, Y ω ^ 2 ∂(multiquadraticKLMeasure d)
  have hvar : Tendsto (fun L : ℕ ↦ ∑ p ∈ mqIdxFinset d L, w p ^ 2) atTop (𝓝 V) := by
    have hdiff_tend : Tendsto (fun L : ℕ ↦
        (∫ ω, (F L ω - Y ω) ^ 2 ∂(multiquadraticKLMeasure d)) +
          2 * √(V * ∫ ω, (F L ω - Y ω) ^ 2 ∂(multiquadraticKLMeasure d))) atTop (𝓝 0) := by
      have hm := (Real.continuous_sqrt.tendsto 0).comp
        (by simpa using (tendsto_const_nhds (x := V)).mul hconv')
      rw [Real.sqrt_zero] at hm
      simpa using hconv'.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hm)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hdiff_tend (fun _ ↦ norm_nonneg _) fun L ↦ ?_)
    rw [← integral_sq_finset_sum_kl L w, Real.norm_eq_abs]
    change |∫ ω, F L ω ^ 2 ∂(multiquadraticKLMeasure d) - V| ≤ _
    have hrew : (∫ ω, F L ω ^ 2 ∂(multiquadraticKLMeasure d)) - V =
        (∫ ω, (F L ω - Y ω) ^ 2 ∂(multiquadraticKLMeasure d)) +
          2 * ∫ ω, Y ω * (F L ω - Y ω) ∂(multiquadraticKLMeasure d) := by
      have hi1 : Integrable (fun ω ↦ 2 * (Y ω * (F L ω - Y ω))) (multiquadraticKLMeasure d) :=
        (hY.integrable_mul ((hF L).sub hY)).const_mul 2
      rw [← integral_const_mul, ← integral_add (hint_d L) hi1, ← integral_sub (hint_F L) hint_Y]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hY ((hF L).sub hY)
    have hcross : |∫ ω, Y ω * (F L ω - Y ω) ∂(multiquadraticKLMeasure d)| ≤
        √(V * ∫ ω, (F L ω - Y ω) ^ 2 ∂(multiquadraticKLMeasure d)) :=
      Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hcs)
    have hd_nn : 0 ≤ ∫ ω, (F L ω - Y ω) ^ 2 ∂(multiquadraticKLMeasure d) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hrew]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg hd_nn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr)
  refine ⟨hvar, fun t ↦ ?_⟩
  rw [charFun_apply_real, integral_map hY.aestronglyMeasurable.aemeasurable (by fun_prop)]
  have hcf_eval (L : ℕ) :
      (∫ ω, Complex.exp (((t * F L ω : ℝ) : ℂ) * Complex.I) ∂(multiquadraticKLMeasure d)) =
        Complex.exp (-(((∑ p ∈ mqIdxFinset d L, w p ^ 2) * t ^ 2 : ℝ) : ℂ) / 2) := by
    have h1 := integral_cexp_finset_sum_kl (d := d) L (fun p ↦ t * w p)
    simp_rw [mul_assoc, ← Finset.mul_sum] at h1
    rw [h1]; congr 1
    simp_rw [mul_pow, ← Finset.mul_sum]; push_cast; ring
  have hlim1 : Tendsto (fun L : ℕ ↦
      ∫ ω, Complex.exp (((t * F L ω : ℝ) : ℂ) * Complex.I) ∂(multiquadraticKLMeasure d)) atTop
      (𝓝 (∫ ω, Complex.exp (((t : ℂ) * (Y ω : ℂ)) * Complex.I)
        ∂(multiquadraticKLMeasure d))) := by
    have hrhs_eq :
        (∫ ω, Complex.exp (((t : ℂ) * (Y ω : ℂ)) * Complex.I) ∂(multiquadraticKLMeasure d)) =
          ∫ ω, Complex.exp (((t * Y ω : ℝ) : ℂ) * Complex.I) ∂(multiquadraticKLMeasure d) :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [Complex.ofReal_mul])
    rw [hrhs_eq]
    have hsqrt_t : Tendsto (fun L : ℕ ↦
        |t| * √(∫ ω, (F L ω - Y ω) ^ 2 ∂(multiquadraticKLMeasure d))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := |t|)).mul
        ((Real.continuous_sqrt.tendsto 0).comp hconv')
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hsqrt_t (fun _ ↦ norm_nonneg _) fun L ↦ ?_)
    have hiF : Integrable (fun ω ↦ Complex.exp (((t * F L ω : ℝ) : ℂ) * Complex.I))
        (multiquadraticKLMeasure d) :=
      Integrable.of_bound ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).measurable.comp_aemeasurable
        (hF L).aestronglyMeasurable.aemeasurable).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    have hiY : Integrable (fun ω ↦ Complex.exp (((t * Y ω : ℝ) : ℂ) * Complex.I))
        (multiquadraticKLMeasure d) :=
      Integrable.of_bound ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).measurable.comp_aemeasurable
        hY.aestronglyMeasurable.aemeasurable).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    have hcs1 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      ((hF L).sub hY).norm (memLp_const (1 : ℝ) : MemLp _ 2 (multiquadraticKLMeasure d))
    have hsqrt_le : (∫ ω, ‖F L ω - Y ω‖ ∂(multiquadraticKLMeasure d)) ≤
        √(∫ ω, (F L ω - Y ω) ^ 2 ∂(multiquadraticKLMeasure d)) := by
      refine Real.le_sqrt_of_sq_le ?_
      simpa [Real.norm_eq_abs, sq_abs, integral_const, probReal_univ] using hcs1
    rw [← integral_sub hiF hiY]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hiF.sub hiY).norm
      (((hF L).sub hY).integrable one_le_two |>.norm.const_mul |t|) fun ω ↦
        (norm_cexp_inner_sub_le _ _).trans_eq (by
          rw [← mul_sub, abs_mul]; rfl)).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hsqrt_le (abs_nonneg _)
  have hlim2 : Tendsto (fun L : ℕ ↦
      ∫ ω, Complex.exp (((t * F L ω : ℝ) : ℂ) * Complex.I) ∂(multiquadraticKLMeasure d)) atTop
      (𝓝 (Complex.exp (-((V * t ^ 2 : ℝ) : ℂ) / 2))) := by
    simp_rw [hcf_eval]
    exact ((Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).div_const 2)
      ).tendsto _).comp hvar
  exact tendsto_nhds_unique hlim1 hlim2

private noncomputable def klLpPartial (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (L : ℕ)
    (ω : MultiquadraticKLIdx d → ℝ) : Lp Vec2 2 (σₛ d) :=
  ∑ l ∈ Finset.range L, ∑ m : Fin (sphericalHarmonicDim d l), ∑ k : Fin 2,
    ω ⟨l, m, k⟩ • pureTensorLp d (sphericalHarmonicBasisFun d l m)
      (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)

private lemma ae_coeFn_klLpPartial (L : ℕ) (ω : MultiquadraticKLIdx d → ℝ) :
    (↑(klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω) : 𝕊 d → Vec2) =ᵐ[σₛ d]
      multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω := by
  dsimp only [klLpPartial]
  have hae_sum : ∀ l ∈ Finset.range L, ∀ m : Fin (sphericalHarmonicDim d l), ∀ k : Fin 2,
      ∀ᵐ x ∂(σₛ d), (ω ⟨l, m, k⟩ • pureTensorLp d (sphericalHarmonicBasisFun d l m)
          (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)) x =
        (sphericalHarmonicBasisFun d l m x * ω ⟨l, m, k⟩) •
          multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k := fun l _ m k ↦ by
    filter_upwards [Lp.coeFn_smul (ω ⟨l, m, k⟩) (pureTensorLp d (sphericalHarmonicBasisFun d l m)
        (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)),
      ae_pureTensorLp_apply d (sphericalHarmonicBasisFun d l m)
        (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)] with x hsm hp
    rw [hsm, Pi.smul_apply, hp, smul_smul, mul_comm]
  have hae_l : ∀ l ∈ Finset.range L, ∀ᵐ x ∂(σₛ d),
      (∑ m : Fin (sphericalHarmonicDim d l), ∑ k : Fin 2,
        ω ⟨l, m, k⟩ • pureTensorLp d (sphericalHarmonicBasisFun d l m)
          (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)) x =
        multiquadraticKLTerm d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω x := fun l hl ↦ by
    have hae_all := ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦ hae_sum l hl m k
    have h1 := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (sphericalHarmonicDim d l)))
      fun m ↦ ∑ k : Fin 2, ω ⟨l, m, k⟩ • pureTensorLp d (sphericalHarmonicBasisFun d l m)
        (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)
    have h2 (m : Fin (sphericalHarmonicDim d l)) :=
      Lp.coeFn_finsetSum (Finset.univ : Finset (Fin 2))
        (fun k ↦ ω ⟨l, m, k⟩ • pureTensorLp d (sphericalHarmonicBasisFun d l m)
          (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k))
    filter_upwards [h1, ae_all_iff.mpr h2, hae_all] with x hx1 hx2 hxall
    rw [hx1, multiquadraticKLTerm_def]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hx2 m]; simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hxall m k
  have htop := Lp.coeFn_finsetSum (Finset.range L) fun l ↦
    ∑ m : Fin (sphericalHarmonicDim d l), ∑ k : Fin 2,
      ω ⟨l, m, k⟩ • pureTensorLp d (sphericalHarmonicBasisFun d l m)
        (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)
  filter_upwards [htop, (ae_ball_iff (Finset.countable_toSet _)).mpr hae_l] with x hx hxl
  rw [hx, multiquadraticKLPartial_def]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl hxl

private lemma memLp_klLpPartial (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (L : ℕ) :
    MemLp (klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L) 2 (multiquadraticKLMeasure d) := by
  rw [multiquadraticKLMeasure_def]
  exact memLp_finsetSum _ fun l _ ↦ memLp_finsetSum _ fun m _ ↦ memLp_finsetSum _ fun k _ ↦
    (memLp_eval_infinitePi_gaussianReal (⟨l, m, k⟩ : MultiquadraticKLIdx d)).smul
      (memLp_const (pureTensorLp d (sphericalHarmonicBasisFun d l m)
          (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)) :
        MemLp _ ⊤ (Measure.infinitePi fun _ : MultiquadraticKLIdx d ↦ gaussianReal 0 1))

private lemma tendsto_klLpPartial
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) :
    Tendsto (fun L : ℕ ↦
      ∫ ω, ‖klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω -
          fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) ω‖ ^ 2
        ∂(multiquadraticKLMeasure d)) atTop (𝓝 0) := by
  have hZ := isIsotropicSphericalField_multiquadraticKLField h
  have hpath_lp := memLp_fieldPathLp hZ
  obtain ⟨hae_conv, hg_lp⟩ := multiquadraticKLBound_memLp_and_ae_conv h
  have : IsProbabilityMeasure (σₛ d) :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hdom (L : ℕ) : ∀ᵐ ω ∂(multiquadraticKLMeasure d),
      ‖‖klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω -
          fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) ω‖ ^ 2‖ ≤
        4 * multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω ^ 2 := by
    filter_upwards [hae_conv, ae_memLp_Z hZ] with ω hω hω_lp
    rw [Real.norm_of_nonneg (sq_nonneg _), fieldPathLp_of_memLp d _ hω_lp,
      ← Lp.integral_norm_sq_eq_norm_sq]
    have hdiff_ae := (Lp.coeFn_sub (klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω)
        (hω_lp.toLp _)).trans
      (by filter_upwards [ae_coeFn_klLpPartial L ω, hω_lp.coeFn_toLp] with x h1 h2
          rw [Pi.sub_apply, h1, h2])
    rw [integral_congr_ae (by filter_upwards [hdiff_ae] with x hx; rw [hx])]
    refine (integral_mono
      (((Lp.memLp (klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω -
          hω_lp.toLp _)).integrable_norm_pow two_ne_zero).congr
        (by filter_upwards [hdiff_ae] with z hz; rw [hz]))
      (integrable_const ((2 * multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω) ^ 2))
      fun x ↦ ?_).trans_eq (by simp [integral_const, probReal_univ]; ring)
    have hpt : ‖multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x -
          multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x‖ ≤
        2 * multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω :=
      (norm_sub_le _ _).trans ((add_le_add
        (norm_multiquadraticKLPartial_le_bound_of_mem h hω (L := L) x)
        (norm_multiquadraticKLField_le_bound h ω x)).trans_eq (two_mul _).symm)
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg zero_le_two (multiquadraticKLBound_nonneg _ _ _ _ _ _ _ _))).mpr hpt
  have hlim_ae : ∀ᵐ ω ∂(multiquadraticKLMeasure d),
      Tendsto (fun L : ℕ ↦
          ‖klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω -
            fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) ω‖ ^ 2)
        atTop (𝓝 0) := by
    filter_upwards [hae_conv, ae_memLp_Z hZ] with ω hω hω_lp
    rw [fieldPathLp_of_memLp d _ hω_lp]
    obtain ⟨hsumm_maj, heq_maj⟩ := summable_multiquadraticKLMajorant_of_mem_conv hω
    let tail (L : ℕ) : ℝ := multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω -
      ∑ l ∈ Finset.range L, multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω
    have htail_eq (L : ℕ) :
        tail L = ∑' m : ℕ, multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ (L + m) ω := by
      have hsp := hsumm_maj.sum_add_tsum_nat_add L
      have hcomm :
          (∑' m : ℕ, multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ (m + L) ω) =
            ∑' m : ℕ, multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ (L + m) ω :=
        tsum_congr fun m ↦ by rw [add_comm m L]
      dsimp only [tail]; linarith
    have htail_tend : Tendsto (fun L : ℕ ↦ tail L ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto tail atTop (𝓝 0) := by
        simpa [tail, heq_maj] using (tendsto_const_nhds (x :=
          multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω)).sub hsumm_maj.hasSum.tendsto_sum_nat
      simpa using h0.pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_tend
      (fun _ ↦ sq_nonneg _) fun L ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine (integral_mono_ae
      ((Lp.memLp (klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω -
        hω_lp.toLp _)).integrable_norm_pow two_ne_zero)
      (integrable_const (tail L ^ 2)) ?_).trans_eq (by simp [integral_const, probReal_univ])
    filter_upwards [Lp.coeFn_sub (klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω) (hω_lp.toLp _),
      ae_coeFn_klLpPartial L ω, hω_lp.coeFn_toLp] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
    have hsumm_x := hsumm_maj.of_norm_bounded (norm_multiquadraticKLTerm_le h · ω x)
    have hdiff_x : multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x -
        multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x =
        -(∑' m : ℕ, multiquadraticKLTerm d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ (L + m) ω x) := by
      rw [multiquadraticKLField_eq_tsum_of_mem hω x, multiquadraticKLPartial_def]
      have hsp := hsumm_x.sum_add_tsum_nat_add L
      have hcomm :
          (∑' m : ℕ, multiquadraticKLTerm d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ (m + L) ω x) =
            ∑' m : ℕ, multiquadraticKLTerm d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ (L + m) ω x :=
        tsum_congr fun m ↦ by rw [add_comm m L]
      rw [← hsp, hcomm]; abel
    have hnorm_pt : ‖multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x -
        multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x‖ ≤ tail L := by
      rw [hdiff_x, norm_neg, htail_eq L]
      exact (norm_tsum_le_tsum_norm (hsumm_x.comp_injective (add_right_injective L)).norm).trans
        ((hsumm_x.comp_injective (add_right_injective L)).norm.tsum_le_tsum
          (fun m ↦ norm_multiquadraticKLTerm_le h (L + m) ω x)
          (hsumm_maj.comp_injective (add_right_injective L)))
    exact (sq_le_sq₀ (norm_nonneg _) (by
      rw [htail_eq L]
      exact tsum_nonneg fun m ↦
        multiquadraticKLMajorant_nonneg d (L + m) α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω)).mpr hnorm_pt
  have hzero : (∫ _ : MultiquadraticKLIdx d → ℝ, (0 : ℝ) ∂(multiquadraticKLMeasure d)) = 0 := by
    simp
  rw [← hzero]
  exact tendsto_integral_of_dominated_convergence
    (fun ω ↦ 4 * multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω ^ 2)
    (fun L ↦ (((memLp_klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L).sub
      hpath_lp).integrable_norm_pow two_ne_zero).aestronglyMeasurable)
    (((hg_lp.integrable_norm_pow two_ne_zero).congr
      (ae_of_all _ fun ω ↦ by dsimp only; simp [Real.norm_eq_abs, sq_abs])).const_mul 4)
    hdom hlim_ae

private lemma charFun_map_fieldPathLp_multiquadraticKLField
    [MeasurableSpace (Lp Vec2 2 (σₛ d))] [BorelSpace (Lp Vec2 2 (σₛ d))]
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (f : Lp Vec2 2 (σₛ d)) :
    charFun ((multiquadraticKLMeasure d).map
        (fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂))) f =
      Complex.exp ((⟪f, (0 : Lp Vec2 2 (σₛ d))⟫_ℝ : ℂ) * Complex.I -
        (⟪schoenbergCovOp d (multiquadraticModeOp d · α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) f, f⟫_ℝ : ℂ) / 2) := by
  have hd2 : 2 ≤ d := ((IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h).1
  have hd : 1 ≤ d := by omega
  have : SecondCountableTopology (Lp Vec2 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  have hZ := isIsotropicSphericalField_multiquadraticKLField h
  have hpath_lp := memLp_fieldPathLp hZ
  have hmode := isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h
  let B := schoenbergCovOp d (multiquadraticModeOp d · α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
  have hZL_lp (L : ℕ) : MemLp (klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L) 2
      (multiquadraticKLMeasure d) := memLp_klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L
  have hZL_conv := tendsto_klLpPartial h
  let Y (ω : MultiquadraticKLIdx d → ℝ) : ℝ :=
    ⟪f, fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) ω⟫_ℝ
  let c (p : MultiquadraticKLIdx d) : ℝ :=
    ⟪multiquadraticKLVec d p.1 α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ p.2.2,
      harmonicEvalFunctional d (sphericalHarmonicBasisFun d p.1 p.2.1) f⟫_ℝ
  have hinner_Z (L : ℕ) (ω : MultiquadraticKLIdx d → ℝ) :
      ⟪f, klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω⟫_ℝ = ∑ p ∈ mqIdxFinset d L, c p * ω p := by
    dsimp only [klLpPartial]
    have hterm_in (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) (k : Fin 2) :
        ⟪f, ω ⟨l, m, k⟩ • pureTensorLp d (sphericalHarmonicBasisFun d l m)
          (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)⟫_ℝ =
        c ⟨l, m, k⟩ * ω ⟨l, m, k⟩ := by
      rw [inner_smul_right, real_inner_comm, inner_pureTensorLp_eq]; dsimp only [c]; ring
    simp_rw [inner_sum, hterm_in]
    rw [mqIdxFinset, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_product]
  have hY_conv : Tendsto (fun L : ℕ ↦
      ∫ ω, (∑ p ∈ mqIdxFinset d L, c p * ω p - Y ω) ^ 2 ∂(multiquadraticKLMeasure d))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hZL_conv.const_mul (‖f‖ ^ 2))
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun L ↦ ?_
    rw [← integral_const_mul]
    have hdiff_lp :
        MemLp (fun ω ↦ ⟪f, klLpPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω -
            fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) ω⟫_ℝ)
          2 (multiquadraticKLMeasure d) :=
      ((hZL_lp L).sub hpath_lp).const_inner f
    refine integral_mono
      ((hdiff_lp.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun ω ↦ by
        dsimp only
        rw [inner_sub_right, hinner_Z, Real.norm_eq_abs, sq_abs]))
      (((hZL_lp L).sub hpath_lp).integrable_norm_pow two_ne_zero |>.const_mul (‖f‖ ^ 2))
      fun ω ↦ ?_
    rw [← hinner_Z L ω]; dsimp only [Y]; rw [← inner_sub_right]
    simpa [sq_abs] using
      ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (abs_real_inner_le_norm _ _)).trans_eq (by rw [mul_pow])
  have ⟨hc_var, hcf_Y⟩ :=
    charFun_map_of_L2_tendsto_finset_sum (hpath_lp.const_inner f) c hY_conv
  have hsum_c (L : ℕ) : ∑ p ∈ mqIdxFinset d L, c p ^ 2 = ∑ l ∈ Finset.range L,
      ⟪postcompLp d (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (sphereProj d l f),
        f⟫_ℝ := by
    rw [mqIdxFinset, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_product]
    have hsum_k (m : Fin (sphericalHarmonicDim d l)) : ∑ k : Fin 2, c ⟨l, m, k⟩ ^ 2 =
        ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
            (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f),
          harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f⟫_ℝ := by
      simp_rw [c, sq, multiquadraticKLVec_def]
      exact hasSum_fin2_sqrt_inner _ (hmode.isPositive l) _ _
    simp_rw [hsum_k]
    rw [sphereProj_def, FunLike.coe_sum, Finset.sum_apply, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [modeProj_def, comp_apply]
    have hpost_pure : postcompLp d (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
          (pureTensorLp d (sphericalHarmonicBasisFun d l m)
            (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f)) =
        pureTensorLp d (sphericalHarmonicBasisFun d l m)
          (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
            (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f)) := by
      ext1
      filter_upwards [ae_postcompLp_apply d (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
          (pureTensorLp d (sphericalHarmonicBasisFun d l m)
            (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f)),
        ae_pureTensorLp_apply d (sphericalHarmonicBasisFun d l m)
          (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f),
        ae_pureTensorLp_apply d (sphericalHarmonicBasisFun d l m)
          (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
            (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f))] with z hz1 hz2 hz3
      rw [hz1, hz2, hz3, map_smul]
    rw [hpost_pure, inner_pureTensorLp_eq]
  have hsumm_op := summable_schoenbergCovOp_term hd hmode.toIsSchoenbergOperatorSeq
  have hsf : Summable fun l : ℕ ↦
      postcompLp d (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (sphereProj d l f) := by
    simpa using ((ContinuousLinearMap.apply ℝ (Lp Vec2 2 (σₛ d)) f).hasSum
      hsumm_op.hasSum).summable
  have hhas_B : HasSum (fun l : ℕ ↦
      ⟪postcompLp d (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (sphereProj d l f), f⟫_ℝ)
      ⟪B f, f⟫_ℝ := by
    simpa only [B, schoenbergCovOp_apply d hsumm_op f, innerSL_apply_apply, real_inner_comm f]
      using ((innerSL ℝ f).hasSum hsf.hasSum).congr_fun fun l ↦ by
        rw [innerSL_apply_apply, real_inner_comm]
  have hV_eq : ∫ ω, Y ω ^ 2 ∂(multiquadraticKLMeasure d) = ⟪B f, f⟫_ℝ :=
    tendsto_nhds_unique (hc_var.congr hsum_c) hhas_B.tendsto_sum_nat
  have hcf1 := hcf_Y 1
  rw [charFun_apply_real, integral_map (hpath_lp.const_inner f).aestronglyMeasurable.aemeasurable
    (by fun_prop), hV_eq] at hcf1
  rw [charFun_apply, integral_map hpath_lp.aestronglyMeasurable.aemeasurable (by fun_prop)]
  simp_rw [show ∀ ω, ⟪fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) ω, f⟫_ℝ =
      Y ω from fun _ ↦ real_inner_comm _ _]
  simp only [Complex.ofReal_one, one_mul, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub] at hcf1 ⊢
  rw [hcf1]; congr 2; dsimp only [B]; ring

/-- The $L^2(\mathbb{S}^d; \mathbb{R}^2)$ path pushforward of `multiquadraticKLField` is the
centered Hilbert-space Gaussian measure
`hilbertGaussian 0 (schoenbergCovOp d multiquadraticModeOp)`. -/
theorem isGaussian_map_fieldPathLp_multiquadraticKLField
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    [MeasurableSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))]
    [BorelSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))] :
    IsGaussian ((multiquadraticKLMeasure d).map
        (fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂))) ∧
      (multiquadraticKLMeasure d).map
          (fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)) =
        @hilbertGaussian (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d)) _ _ _
          (secondCountableTopology_lp_sphere d) _ _
          (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))
          (schoenbergCovOp d (multiquadraticModeOp d · α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)) := by
  have hd2 : 2 ≤ d := ((IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h).1
  have hd : 1 ≤ d := by omega
  have : SecondCountableTopology (Lp Vec2 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  have hZ := isIsotropicSphericalField_multiquadraticKLField h
  have hpath_lp := memLp_fieldPathLp hZ
  have hmean : ((multiquadraticKLMeasure d).map
      (fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)))[id] = 0 := by
    rw [integral_map hpath_lp.aestronglyMeasurable.aemeasurable aestronglyMeasurable_id]
    exact integral_fieldPathLp_eq_zero hZ
  have hmode := isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h
  let B := schoenbergCovOp d (multiquadraticModeOp d · α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
  have hB_pos : B.IsPositive :=
    isPositive_schoenbergCovOp d hmode.isPositive
      (summable_schoenbergCovOp_term hd hmode.toIsSchoenbergOperatorSeq)
  have hB_tc := schoenbergCovOp_mem_traceClass hd hmode.toIsSchoenbergOperatorSeq
  let bl : Lp Vec2 2 (σₛ d) →L[ℝ] Lp Vec2 2 (σₛ d) →L[ℝ] ℝ :=
    (InnerProductSpace.toDualMap ℝ (Lp Vec2 2 (σₛ d))).toContinuousLinearMap.comp B
  have hpsd : bl.toBilinForm.IsPosSemidef :=
    ⟨⟨fun x y ↦ (hB_pos.isSymmetric x y).trans (real_inner_comm (B y) x)⟩,
      ⟨fun x ↦ by change 0 ≤ ⟪B x, x⟫_ℝ; simpa using hB_pos.inner_nonneg_left x⟩⟩
  have hG : IsGaussian ((multiquadraticKLMeasure d).map
      (fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂))) :=
    isGaussian_iff_gaussian_charFun.mpr
      ⟨0, bl, hpsd, fun f ↦ charFun_map_fieldPathLp_multiquadraticKLField h f⟩
  have hcov : centeredCovarianceOperator ((multiquadraticKLMeasure d).map
      (fieldPathLp d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂))) = B := by
    rw [centeredCovarianceOperator_map_fieldPathLp_eq_schoenbergCovOp (d := d) hd hZ]
    exact congrArg (schoenbergCovOp d)
      (funext fun l ↦ isotropicSchoenbergOp_multiquadraticKLField h hd l)
  exact ⟨hG, IsGaussian.ext_centeredCovarianceOperator
    (hmean.trans (integral_id_hilbertGaussian 0 B).symm)
    (hcov.trans (centeredCovarianceOperator_hilbertGaussian 0 hB_pos hB_tc).symm)⟩

private lemma isGaussian_map_linComb_multiquadraticKLField
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    {N : ℕ} (xs : Fin N → 𝕊 d) (cs : Fin N → Vec2) :
    IsGaussian ((multiquadraticKLMeasure d).map fun ω ↦
      ∑ a : Fin N, ⟪multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω (xs a), cs a⟫) := by
  let Φ (ω : MultiquadraticKLIdx d → ℝ) : ℝ :=
    ∑ a : Fin N, ⟪multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω (xs a), cs a⟫
  let Φ_L (L : ℕ) (ω : MultiquadraticKLIdx d → ℝ) : ℝ :=
    ∑ a : Fin N, ⟪multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω (xs a), cs a⟫
  let w (p : MultiquadraticKLIdx d) : ℝ :=
    ∑ a : Fin N, sphericalHarmonicBasisFun d p.1 p.2.1 (xs a) *
      ⟪multiquadraticKLVec d p.1 α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ p.2.2, cs a⟫_ℝ
  have hΦ_lp : MemLp Φ 2 (multiquadraticKLMeasure d) :=
    memLp_finsetSum _ fun a _ ↦ (memLp_multiquadraticKLField_eval h (xs a)).inner_const (cs a)
  have hΦL_lp (L : ℕ) : MemLp (Φ_L L) 2 (multiquadraticKLMeasure d) :=
    memLp_finsetSum _ fun a _ ↦ (memLp_multiquadraticKLPartial L (xs a)).inner_const (cs a)
  have hΦ_eq (L : ℕ) (ω : MultiquadraticKLIdx d → ℝ) :
      Φ_L L ω = ∑ p ∈ mqIdxFinset d L, w p * ω p := by
    dsimp only [Φ_L]
    simp_rw [multiquadraticKLPartial_def, multiquadraticKLTerm_def,
      sum_inner, inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_comm]
    conv_rhs => rw [mqIdxFinset, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    calc ∑ m : Fin (sphericalHarmonicDim d l), ∑ a : Fin N, ∑ k : Fin 2,
          (sphericalHarmonicBasisFun d l m (xs a) * ω ⟨l, m, k⟩) *
            ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, cs a⟫_ℝ
      _ = ∑ m : Fin (sphericalHarmonicDim d l), ∑ k : Fin 2,
            (∑ a : Fin N, sphericalHarmonicBasisFun d l m (xs a) *
              ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, cs a⟫_ℝ) * ω ⟨l, m, k⟩ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ mk ∈ (Finset.univ : Finset (Fin (sphericalHarmonicDim d l))) ×ˢ
              (Finset.univ : Finset (Fin 2)), w ⟨l, mk⟩ * ω ⟨l, mk⟩ := by
          rw [Finset.sum_product]
  obtain ⟨hae_conv, hg_lp⟩ := multiquadraticKLBound_memLp_and_ae_conv h
  let C : ℝ := ∑ a : Fin N, ‖cs a‖
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hconv : Tendsto (fun L : ℕ ↦
      ∫ ω, (∑ p ∈ mqIdxFinset d L, w p * ω p - Φ ω) ^ 2 ∂(multiquadraticKLMeasure d))
      atTop (𝓝 0) := by
    simp_rw [← hΦ_eq]
    have hint_diff (L : ℕ) :
        Integrable (fun ω ↦ (Φ_L L ω - Φ ω) ^ 2) (multiquadraticKLMeasure d) :=
      (((hΦL_lp L).sub hΦ_lp).integrable_norm_pow two_ne_zero).congr
        (ae_of_all _ fun ω ↦ by dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, sq_abs])
    have hint_dom :
        Integrable (fun ω ↦ (2 * (C * multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω)) ^ 2)
          (multiquadraticKLMeasure d) :=
      ((hg_lp.const_mul (2 * C)).integrable_norm_pow two_ne_zero).congr
        (ae_of_all _ fun ω ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hC_nn)
            (multiquadraticKLBound_nonneg _ _ _ _ _ _ _ _)), mul_assoc])
    have hzero : (∫ _ : MultiquadraticKLIdx d → ℝ, (0 : ℝ) ∂(multiquadraticKLMeasure d)) = 0 := by
      simp
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (2 * (C * multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω)) ^ 2)
      (fun L ↦ (hint_diff L).aestronglyMeasurable) hint_dom (fun L ↦ ?_) ?_
    · filter_upwards [hae_conv] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |Φ_L L ω| ≤ C * multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ ↦ (abs_real_inner_le_norm _ _).trans ?_
        rw [mul_comm (‖cs a‖)]
        exact mul_le_mul_of_nonneg_right
          (norm_multiquadraticKLPartial_le_bound_of_mem h hω (xs a)) (norm_nonneg _)
      have h2 : |Φ ω| ≤ C * multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ ↦ (abs_real_inner_le_norm _ _).trans ?_
        rw [mul_comm (‖cs a‖)]
        exact mul_le_mul_of_nonneg_right (norm_multiquadraticKLField_le_bound h ω (xs a))
          (norm_nonneg _)
      have hdiff : |Φ_L L ω - Φ ω| ≤ 2 * (C * multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω) :=
        (abs_sub_le (Φ_L L ω) 0 (Φ ω)).trans
          (by simpa [sub_zero, zero_sub, abs_neg, two_mul] using add_le_add h1 h2)
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg zero_le_two (mul_nonneg hC_nn
          (multiquadraticKLBound_nonneg _ _ _ _ _ _ _ _)))).mpr hdiff
    · filter_upwards [hae_conv] with ω hω
      simpa [Φ_L, Φ, sub_self] using ((tendsto_finsetSum (Finset.univ : Finset (Fin N))
        (fun a L ↦ ⟪multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω (xs a), cs a⟫_ℝ)
        (fun a ↦ ⟪multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω (xs a), cs a⟫_ℝ)
        fun a _ ↦ Tendsto.inner (tendsto_multiquadraticKLPartial_of_mem h hω (xs a))
          tendsto_const_nhds).sub_const (Φ ω)).pow 2
  have ⟨_, hchar⟩ := charFun_map_of_L2_tendsto_finset_sum hΦ_lp w hconv
  let V : ℝ := ∫ ω, Φ ω ^ 2 ∂(multiquadraticKLMeasure d)
  let bl : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := V • ContinuousLinearMap.mul ℝ ℝ
  have hpsd : bl.toBilinForm.IsPosSemidef :=
    ⟨⟨fun x y ↦ by
        dsimp only [bl]
        simp only [ContinuousLinearMap.toBilinForm_apply, smul_apply,
          smul_eq_mul, ContinuousLinearMap.mul_apply']
        ring⟩,
      ⟨fun x ↦ by
        change 0 ≤ (V • ContinuousLinearMap.mul ℝ ℝ) x x
        simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply']
        exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (mul_self_nonneg x)⟩⟩
  exact isGaussian_iff_gaussian_charFun.mpr ⟨0, bl, hpsd, fun t ↦ by
    have hct := hchar t
    change charFun ((multiquadraticKLMeasure d).map Φ) t =
      Complex.exp ((⟪t, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I - ((bl t t : ℝ) : ℂ) / 2)
    rw [hct, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    dsimp only [bl, V]
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply']
    congr 1; ring⟩

/-- **Proposition 3.3 (Multiquadratic kernel realization as an isotropic Gaussian field)**:
under `IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂` ($d \ge 2$), there exists a probability
space $(\Omega, \mathbb{P})$ and an isotropic $\mathbb{R}^2$-valued Gaussian random field
$Z : \Omega \to \mathbb{S}^d \to \mathbb{R}^2$ such that:
1. $Z$ satisfies `IsIsotropicSphericalField P d Z` and has Gaussian finite-dimensional linear
   combinations, Gaussian point evaluations, and Gaussian $L^2(\mathbb{S}^d; \mathbb{R}^2)$ paths;
2. `P.map (fieldPathLp d Z) = hilbertGaussian 0 (schoenbergCovOp d (multiquadraticModeOp ...))`;
3. `isotropicSchoenbergOp P hd Z = fun l ↦ multiquadraticModeOp d l ...`; and
4. for all $x, y \in \mathbb{S}^d$ and $i, j \in \{0, 1\}$,
   `⟪crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) e_j, e_i⟫ =
   multiquadraticExactKernel d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j (arccos ⟪x, y⟫)`. -/
theorem exists_isotropicGaussianField_multiquadratic {d : ℕ}
    {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ} (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    [MeasurableSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))]
    [BorelSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Ω → 𝕊 d → EuclideanSpace ℝ (Fin 2)),
      IsIsotropicSphericalField P d Z ∧
      IsGaussian (P.map (fieldPathLp d Z)) ∧
      P.map (fieldPathLp d Z) =
        @hilbertGaussian (Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d)) _ _ _
          (secondCountableTopology_lp_sphere d) _ _
          (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2 (σₛ d))
          (schoenbergCovOp d (multiquadraticModeOp d · α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)) ∧
      isotropicSchoenbergOp P (le_trans (by decide : 1 ≤ 2)
        ((IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h).1) Z =
        (fun l ↦ multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) ∧
      (∀ x : 𝕊 d, IsGaussian (P.map fun ω ↦ Z ω x)) ∧
      (∀ (N : ℕ) (xs : Fin N → 𝕊 d) (cs : Fin N → EuclideanSpace ℝ (Fin 2)),
        IsGaussian (P.map fun ω ↦ ∑ a : Fin N, ⟪Z ω (xs a), cs a⟫)) ∧
      (∀ x y : 𝕊 d, ∀ i j : Fin 2,
        ⟪crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) (EuclideanSpace.single j 1),
          EuclideanSpace.single i 1⟫ =
          multiquadraticExactKernel d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j
            (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (y : EuclideanSpace ℝ (Fin (d + 1)))⟫)) := by
  rcases (IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h with
    ⟨hd2, ⟨hα₁₁_0, hα₁₁_1⟩, ⟨hα₂₂_0, hα₂₂_1⟩, ⟨hα₁₂_0, hα₁₂_1⟩, -⟩
  have hd1 : 1 ≤ d := by omega
  have hpath := isGaussian_map_fieldPathLp_multiquadraticKLField h
  refine ⟨MultiquadraticKLIdx d → ℝ, inferInstance, multiquadraticKLMeasure d, inferInstance,
    multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂,
    isIsotropicSphericalField_multiquadraticKLField h, hpath.1, hpath.2,
    funext (isotropicSchoenbergOp_multiquadraticKLField h hd1), fun x ↦ ?_,
    fun _ xs cs ↦ isGaussian_map_linComb_multiquadraticKLField h xs cs, fun x y i j ↦ ?_⟩
  · refine isGaussian_of_isGaussian_map fun L ↦ ?_
    let c : Vec2 := (InnerProductSpace.toDual ℝ Vec2).symm L
    have hc (z : Vec2) : L z = ⟪c, z⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
    have hmap : ((multiquadraticKLMeasure d).map fun ω ↦
        multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x).map L =
        (multiquadraticKLMeasure d).map fun ω ↦
          ∑ a : Fin 1, ⟪multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω ((fun _ ↦ x) a),
            (fun _ ↦ c) a⟫_ℝ := by
      have hm_x : Measurable (fun ω ↦ multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x) :=
        (measurable_multiquadraticKLField h).comp measurable_prodMk_right
      rw [Measure.map_map L.continuous.measurable hm_x]
      congr 1; ext ω; simp [hc, real_inner_comm]
    rw [hmap]
    exact isGaussian_map_linComb_multiquadraticKLField h (fun _ ↦ x) (fun _ ↦ c)
  · have hcov := crossCovOp_multiquadraticKLField_eq h x y
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    have hgen := hasSum_multiquadraticMode_gegenbauer hd2 α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
      (abs_lt.mpr ⟨by linarith, hα₁₁_1⟩)
      (abs_lt.mpr ⟨by linarith, hα₂₂_1⟩)
      (abs_lt.mpr ⟨by linarith, hα₁₂_1⟩) x y i j
    exact hcov.unique hgen

/-- **Positive semidefiniteness of `multiquadraticExactKernel`** on $\mathbb{S}^d$: for any finite
configuration of points $x_1, \dots, x_N \in \mathbb{S}^d$ and vectors $c_1, \dots, c_N \in
\mathbb{R}^2$,
$$\sum_{a,b=1}^N \sum_{i,j=0}^1 c_{a,i}\,
  \varphi_{i,j,M}(\arccos\langle x_a, x_b \rangle \mid \alpha, \rho, \sigma)\,c_{b,j} \ge 0.$$ -/
theorem multiquadraticExactKernel_posSemidef {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (N : ℕ) (xs : Fin N → 𝕊 d) (cs : Fin N → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ∑ a : Fin N, ∑ b : Fin N, ∑ i : Fin 2, ∑ j : Fin 2,
      cs a i *
        multiquadraticExactKernel d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j
          (Real.arccos ⟪(xs a : EuclideanSpace ℝ (Fin (d + 1))),
            (xs b : EuclideanSpace ℝ (Fin (d + 1)))⟫) *
        cs b j := by
  let _ : MeasurableSpace (Lp Vec2 2 (σₛ d)) := borel _
  let _ : BorelSpace (Lp Vec2 2 (σₛ d)) := ⟨rfl⟩
  obtain ⟨Ω, _, P, _, Z, hZ, -, -, -, -, -, hcov⟩ := exists_isotropicGaussianField_multiquadratic h
  have hsum_vec (v : Vec2) : v = ∑ i : Fin 2, v i • EuclideanSpace.single i 1 := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_two, EuclideanSpace.single]
  have hquad :
      (∑ a : Fin N, ∑ b : Fin N, ∑ i : Fin 2, ∑ j : Fin 2,
        cs a i *
          multiquadraticExactKernel d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j
            (Real.arccos ⟪(xs a : EuclideanSpace ℝ (Fin (d + 1))),
              (xs b : EuclideanSpace ℝ (Fin (d + 1)))⟫) *
          cs b j) =
      ∫ ω : Ω, (∑ a : Fin N, ⟪Z ω (xs a), cs a⟫) ^ 2 ∂P := by
    have hterm (a b : Fin N) :
        (∑ i : Fin 2, ∑ j : Fin 2, cs a i *
          multiquadraticExactKernel d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j
            (Real.arccos ⟪(xs a : EuclideanSpace ℝ (Fin (d + 1))),
              (xs b : EuclideanSpace ℝ (Fin (d + 1)))⟫) *
          cs b j) =
        ∫ ω : Ω, ⟪Z ω (xs b), cs b⟫ * ⟪Z ω (xs a), cs a⟫ ∂P := by
      simp_rw [← hcov (xs a) (xs b)]
      rw [← inner_crossCovOp (hZ.memLp_eval (xs a)) (hZ.memLp_eval (xs b)) (cs b) (cs a)]
      conv_rhs => rw [hsum_vec (cs b), hsum_vec (cs a)]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    have hint_ab (a b : Fin N) :
        Integrable (fun ω : Ω ↦ ⟪Z ω (xs b), cs b⟫ * ⟪Z ω (xs a), cs a⟫) P :=
      ((hZ.memLp_eval (xs b)).inner_const (cs b)).integrable_mul
        ((hZ.memLp_eval (xs a)).inner_const (cs a))
    simp_rw [← integral_finsetSum _ fun b _ ↦ hint_ab _ b]
    rw [← integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  rw [hquad]; exact integral_nonneg fun _ ↦ sq_nonneg _

end GaussianRealization

end Papers.arxiv_2511_23008
