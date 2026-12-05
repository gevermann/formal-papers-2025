module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.ManifoldItoApprox
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Probability.Control.ExitTimeVerification

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multidimensional Manifold SDE Itô Formula

This module proves `BrownianIntegrable` for tangential gradient-diffusion pairings and establishes
the multidimensional `C²` Itô formula `manifold_sde_ito_formula` for solutions of
Stratonovich-to-Itô SDEs evolving on bounded constraint zero loci using Mathlib's `gradient` and
`ProbabilityTheory.hessianMatrix`, under standard Lean axioms.

## Main declarations

* `fderiv_fderiv_eq_sum_hessianMatrix`: coordinate expansion of `D²f(x)(u, v)` via
  `ProbabilityTheory.hessianMatrix`.
* `brownianIntegrable_inner_gradient`, `manifold_sde_ito_formula`: tangential gradient-diffusion
  Brownian integrability and the multidimensional `C²` manifold Itô formula.

## Source correspondence

* Section 6.1 (`eq:def_ST`) of Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* None in this module.
-/

public section
noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2504_12631

/-! ### 1. Coordinate Hessian expansion and continuity helpers -/
section GradientAndHessian
variable {k : ℕ}

/-- Coordinate expansion of the bilinear second derivative `fderiv ℝ (fderiv ℝ f) x u v`. -/
theorem fderiv_fderiv_eq_sum_hessianMatrix (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin k)) : fderiv ℝ (fderiv ℝ f) x u v =
      ∑ i : Fin k, ∑ j : Fin k, hessianMatrix f x i j * u.ofLp i * v.ofLp j := by
  have hd (w : EuclideanSpace ℝ (Fin k)) :
      w = ∑ i : Fin k, w.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [EuclideanSpace.single, Pi.single_apply, mul_ite]
  conv_lhs => rw [hd u, hd v]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hessianMatrix_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_gradient_apply {g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg : ContDiff ℝ 1 g) (i : Fin k) : Continuous (fun y ↦ (gradient g y).ofLp i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).comp (hg.continuous_gradient one_ne_zero)

private lemma continuous_hessianMatrix_apply {g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg : ContDiff ℝ 2 g) (i j : Fin k) : Continuous (fun y ↦ hessianMatrix g y i j) := by
  have heq : (fun y ↦ hessianMatrix g y i j) = fun y ↦
      fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    funext fun y ↦ hessianMatrix_apply g y i j
  rw [heq]
  exact (((hg.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).clm_apply continuous_const
end GradientAndHessian

/-! ### 2. Cutoff, clamping, measurability, and `L¹` helpers -/
section Helpers

private def gDiff {E : Type*} [Sub E] (t : ℝ≥0) (N : ℕ) (q : Fin (2 ^ N)) (u : ℝ≥0 → E) : E :=
  u (uniformNNRealGrid t N q.succ) - u (uniformNNRealGrid t N q.castSucc)

private def taylorRem {k : ℕ} {Ω : Type*} (g : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)) (t : ℝ≥0) (N : ℕ) (q : Fin (2 ^ N))
    (ω₀ : Ω) : ℝ :=
  g (x (uniformNNRealGrid t N q.succ) ω₀) - g (x (uniformNNRealGrid t N q.castSucc) ω₀) -
    fderiv ℝ g (x (uniformNNRealGrid t N q.castSucc) ω₀) (gDiff t N q fun s ↦ x s ω₀) -
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g) (x (uniformNNRealGrid t N q.castSucc) ω₀)
      (gDiff t N q fun s ↦ x s ω₀) (gDiff t N q fun s ↦ x s ω₀)

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h; linarith

private lemma sum_fin_succ_sub_castSucc (n : ℕ) (f : Fin (n + 1) → ℝ) :
    (∑ q : Fin n, (f q.succ - f q.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih fun i ↦ f i.castSucc, Fin.castSucc_zero, Fin.succ_last]; ring

private lemma uniformNNRealGrid_sub_coe (t : ℝ≥0) (N : ℕ) (q : Fin (2 ^ N)) :
    ((uniformNNRealGrid t N q.succ : ℝ≥0) : ℝ) -
      (uniformNNRealGrid t N q.castSucc : ℝ) = (t : ℝ) / (2 : ℝ) ^ N := by
  simp [uniformNNRealGrid_apply]; ring

private lemma tendsto_const_div_pow_two (c : ℝ) :
    Tendsto (fun N : ℕ ↦ c / (2 : ℝ) ^ N) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul c

private lemma exists_compact_cutoff_c2 {k : ℕ} (R : ℝ) {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf : ContDiff ℝ 2 f) : ∃ (g : EuclideanSpace ℝ (Fin k) → ℝ) (M₁ M₂ : ℝ),
      ContDiff ℝ 2 g ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ z, ‖fderiv ℝ g z‖ ≤ M₁) ∧ (∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M₂) ∧
      UniformContinuous (fderiv ℝ (fderiv ℝ g)) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) (max R 0),
        g y = f y ∧ fderiv ℝ g y = fderiv ℝ f y ∧ gradient g y = gradient f y ∧
          fderiv ℝ (fderiv ℝ g) y = fderiv ℝ (fderiv ℝ f) y) := by
  let E := EuclideanSpace ℝ (Fin k); let r₀ : ℝ := max R 0
  let b : ContDiffBump (0 : E) := ⟨r₀ + 1, r₀ + 2, by positivity, by linarith⟩
  let g : E → ℝ := fun y ↦ b y * f y
  have hg_c2 : ContDiff ℝ 2 g := (b.contDiff (n := (2 : ℕ∞)) : ContDiff ℝ 2 (b : E → ℝ)).mul hf
  have hg_zero : ∀ z ∉ closedBall (0 : E) (r₀ + 2), g =ᶠ[𝓝 z] 0 := fun z hz ↦
    Filter.Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds hz) fun w hw ↦ by
      simp [g, b.zero_of_le_dist (by simpa [b, mem_closedBall, not_le] using hw :
        r₀ + 2 < dist w 0).le]
  have hdf_zero : ∀ z ∉ closedBall (0 : E) (r₀ + 2), fderiv ℝ g z = 0 := fun z hz ↦ by
    simpa using (hg_zero z hz).fderiv_eq
  have hddf_zero : ∀ z ∉ closedBall (0 : E) (r₀ + 2), fderiv ℝ (fderiv ℝ g) z = 0 := fun z hz ↦ by
    have hev : (fun w ↦ fderiv ℝ g w) =ᶠ[𝓝 z] 0 :=
      Filter.Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds hz) fun w hw ↦ hdf_zero w hw
    simpa using hev.fderiv_eq
  have hdf_c := hg_c2.continuous_fderiv (by norm_num)
  have hddf_c := (hg_c2.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) (r₀ + 2)).exists_bound_of_continuousOn
    hdf_c.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E) (r₀ + 2)).exists_bound_of_continuousOn
    hddf_c.continuousOn
  have hcs : HasCompactSupport (fderiv ℝ (fderiv ℝ g)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (r₀ + 2))
      fun z hz ↦ by_contra fun hnot ↦ hz (hddf_zero z hnot)
  refine ⟨g, max M₁ 0, max M₂ 0, hg_c2, le_max_right _ _, le_max_right _ _,
    (fun z ↦ by by_cases hz : z ∈ closedBall (0 : E) (r₀ + 2)
                · exact (hM₁ z hz).trans (le_max_left _ _)
                · rw [hdf_zero z hz, norm_zero]; exact le_max_right _ _),
    (fun z ↦ by by_cases hz : z ∈ closedBall (0 : E) (r₀ + 2)
                · exact (hM₂ z hz).trans (le_max_left _ _)
                · rw [hddf_zero z hz, norm_zero]; exact le_max_right _ _),
    hcs.uniformContinuous_of_continuous hddf_c, fun y hy ↦ ?_⟩
  have hev : ∀ w ∈ ball (0 : E) (r₀ + 1), g =ᶠ[𝓝 w] f := fun w hw ↦
    Filter.Eventually.mono (isOpen_ball.mem_nhds hw) fun z hz ↦ by
      simp [g, b.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have hyb : y ∈ ball (0 : E) (r₀ + 1) := by
    rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hy]
  have hdf : fderiv ℝ g y = fderiv ℝ f y := (hev y hyb).fderiv_eq
  have hfev : fderiv ℝ g =ᶠ[𝓝 y] fderiv ℝ f :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hyb) fun w hw ↦ (hev w hw).fderiv_eq
  exact ⟨(hev y hyb).eq_of_nhds, hdf, (hev y hyb).gradient_eq, hfev.fderiv_eq⟩

private def clampReal (B r : ℝ) : ℝ := max (-B) (min B r)
private lemma continuous_clampReal (B : ℝ) : Continuous (clampReal B) :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma abs_clampReal_le {B : ℝ} (hB : 0 ≤ B) (r : ℝ) : |clampReal B r| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
private lemma clampReal_eq_self {B r : ℝ} (hr : |r| ≤ B) : clampReal B r = r := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hr; dsimp [clampReal]; rw [min_eq_right hhi, max_eq_right hlo]

private lemma isStronglyPredictable_comp {E : Type*} [TopologicalSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {x : ℝ≥0 → Ω → E} (hx : IsStronglyPredictable ℱ x) {φ : E → ℝ} (hφ : Continuous φ) :
    IsStronglyPredictable ℱ (fun s ω₀ ↦ φ (x s ω₀)) := hφ.comp_stronglyMeasurable hx

private lemma isStronglyPredictable_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {u v : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyPredictable ℱ u) (hv : IsStronglyPredictable ℱ v) :
    IsStronglyPredictable ℱ (fun s ω₀ ↦ u s ω₀ * v s ω₀) := hu.mul hv

private lemma measurable_eval_of_pred {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) (ω₀ : Ω) :
    Measurable (fun s ↦ u s ω₀) :=
  (hu.mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)

private lemma integrableOn_Ioc_of_pred {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u)
    {B : ℝ} (hbd : ∀ s ω₀, |u s ω₀| ≤ B) (T : ℝ≥0) (ω₀ : Ω) :
    IntegrableOn (fun s ↦ u s ω₀) (Set.Ioc 0 T) nnvolume :=
  IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    (measurable_eval_of_pred hu ω₀).aestronglyMeasurable B
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by rw [Real.norm_eq_abs]; exact hbd s ω₀)

private lemma abs_gDiff_integral_Ioc_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyPredictable ℱ φ)
    {B : ℝ} (hbd : ∀ s ω₀, |φ s ω₀| ≤ B) (t : ℝ≥0) (N : ℕ) (q : Fin (2 ^ N)) (ω₀ : Ω) :
    (gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, φ u ω₀ ∂nnvolume) =
      ∫ u in Set.Ioc (uniformNNRealGrid t N q.castSucc) (uniformNNRealGrid t N q.succ),
        φ u ω₀ ∂nnvolume ∧
    |gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, φ u ω₀ ∂nnvolume| ≤ B * ((t : ℝ) / (2 : ℝ) ^ N) := by
  have h := setIntegral_Ioc_sub_bound (measurable_eval_of_pred hφ ω₀) (fun s ↦ hbd s ω₀)
    ((isGridPartition_uniformNNRealGrid t N).monotone (Fin.castSucc_le_succ q))
  rw [uniformNNRealGrid_sub_coe] at h; exact h

private lemma stronglyMeasurable_integral_Ioc_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u)
    {a b : ℝ≥0} (hab : a ≤ b) : StronglyMeasurable (fun ω₀ ↦
      (∫ s in Set.Ioc 0 b, u s ω₀ ∂nnvolume) - ∫ s in Set.Ioc 0 a, u s ω₀ ∂nnvolume) :=
  (((isStronglyPredictable_integral_Ioc hu).stronglyAdapted b).sub
    (((isStronglyPredictable_integral_Ioc hu).stronglyAdapted a).mono (ℱ.mono hab))).mono (ℱ.le b)

private lemma tendsto_eLpNorm_one_add_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {u v : ℕ → Ω → ℝ} (hu : Tendsto (fun N ↦ eLpNorm (u N) 1 P) atTop (𝓝 0))
    (hv : Tendsto (fun N ↦ eLpNorm (v N) 1 P) atTop (𝓝 0)) :
    Tendsto (fun N ↦ eLpNorm (fun ω₀ ↦ u N ω₀ + v N ω₀) 1 P) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hu.add hv) (fun _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
    fun _ ↦ eLpNorm_add_le le_rfl

private lemma tendsto_eLpNorm_one_finset_sum_zero {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (s : Finset ι) {f : ι → ℕ → Ω → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun N ↦ eLpNorm (f i N) 1 P) atTop (𝓝 0)) :
    Tendsto (fun N ↦ eLpNorm (fun ω₀ ↦ ∑ i ∈ s, f i N ω₀) 1 P) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using tendsto_eLpNorm_one_add_zero
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_eLpNorm_one_of_integral_abs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℕ → Ω → ℝ} (hf_int : ∀ N, Integrable (f N) P)
    (hf_abs : Tendsto (fun N ↦ ∫ ω₀, |f N ω₀| ∂P) atTop (𝓝 0)) :
    Tendsto (fun N ↦ eLpNorm (f N) 1 P) atTop (𝓝 0) := by
  have h_eq (N : ℕ) : eLpNorm (f N) 1 P = ENNReal.ofReal (∫ ω₀, |f N ω₀| ∂P) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hf_int N).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hf_int N)]; simp only [Real.norm_eq_abs]
  simp_rw [h_eq]; rw [← ENNReal.ofReal_zero]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf_abs

private lemma itoIntegral_finset_sum_indist {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W t ω₀))
    (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    BrownianIntegrable ℱ P (fun t ω₀ ↦ ∑ i ∈ s, H i t ω₀) ∧
      hW.itoIntegral (fun t ω₀ ↦ ∑ i ∈ s, H i t ω₀) ≡ᵐ[P]
        fun t ω₀ ↦ ∑ i ∈ s, hW.itoIntegral (H i) t ω₀ := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      ⟨(brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
        hW.itoIntegral_zero_indist hc⟩
  | @insert a s ha ih =>
    obtain ⟨hbi_s, hind_s⟩ := ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have ha_bi := hH a (Finset.mem_insert_self a s)
    rw [show (fun t ω₀ ↦ ∑ i ∈ insert a s, H i t ω₀) = H a + fun t ω₀ ↦ ∑ i ∈ s, H i t ω₀ by
      ext t ω₀; simp [Finset.sum_insert ha]]
    refine ⟨ha_bi.add hbi_s, (hW.itoIntegral_add_indist hc ha_bi hbi_s).trans ?_⟩
    filter_upwards [hind_s] with ω₀ hω t; simp [Pi.add_apply, Finset.sum_insert ha, hω t]

private lemma isStronglyPredictable_ambSpace {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
      {W : Fin d → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
      {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + m))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}
    (hsol : IsManifoldSDESolution h ℱ W P hW αs α x x₀) : IsStronglyPredictable ℱ x := by
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry x)
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin (n + m) ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦
      ((hsol.coord_isMultiItoProcess i).isStronglyPredictable_X).measurable)).stronglyMeasurable
end Helpers

/-! ### 3. Brownian integrability and multidimensional `C²` Itô formula on zero loci -/
section ManifoldItoFormula

/-- For any `C¹` function `f` on ambient Euclidean space and any solution `x` of the manifold SDE
evolving on a bounded zero locus `zeroLocus h`, the tangential gradient-diffusion pairing
`(s, ω₀) ↦ ⟪∇f(x_s(ω₀)), α_j(x_s(ω₀))⟫` is `BrownianIntegrable`. -/
theorem brownianIntegrable_inner_gradient {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
      {W : Fin d → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {R C : ℝ} (hbdd : ∀ y ∈ zeroLocus h, ‖y‖ ≤ R)
      {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
      (hC : HasCoeffBound h αs (stratToItoDrift α) α C)
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + m))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}
    (hsol : IsManifoldSDESolution h ℱ W P hW αs α x x₀) {f : EuclideanSpace ℝ (Fin (n + m)) → ℝ}
    (hf : ContDiff ℝ 1 f) (j : Fin d) :
    BrownianIntegrable ℱ P (fun s ω₀ ↦ inner ℝ (gradient f (x s ω₀)) (α j (x s ω₀))) := by
  let H (s : ℝ≥0) (ω₀ : Ω) : ℝ := inner ℝ (gradient f (x s ω₀)) (α j (x s ω₀))
  have hx_pred := isStronglyPredictable_ambSpace hsol
  have hH_pred : IsStronglyPredictable ℱ H := by
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry H)
    rw [show Function.uncurry H = fun p : ℝ≥0 × Ω ↦ ∑ i : Fin (n + m),
        (gradient f (x p.1 p.2)).ofLp i * (α j (x p.1 p.2)).ofLp i by
      ext ⟨s, ω₀⟩
      simp only [Function.uncurry_apply_pair, H, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, mul_comm]]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((continuous_gradient_apply hf i).comp_stronglyMeasurable hx_pred).mul
        ((hsol.coord_isMultiItoProcess i).brownianIntegrable_diff j).isStronglyPredictable
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + m)))
      (max R 0)).exists_bound_of_continuousOn
      (hf.continuous_gradient one_ne_zero).continuousOn
  refine ⟨hH_pred, fun T ↦ MemLp.of_bound
    ((hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable) (max M₁ 0 * C) ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    hsol.mem_zeroLocus] with p hp
  have hx_mem : x p.1 p.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + m))) (max R 0) := by
    rw [mem_closedBall_zero_iff]; exact (hbdd _ (hp p.1)).trans (le_max_left _ _)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul ((hM₁ _ hx_mem).trans (le_max_left _ _))
    (hC.norm_α_le (hp p.1) j) (norm_nonneg _) (le_max_right _ _))

private lemma l1_drift_sum_tendsto {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (t : ℝ≥0)
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} (hx_pred : IsStronglyPredictable ℱ x)
    (hx_cont : ∀ᵐ ω₀ ∂P, Continuous (fun s ↦ x s ω₀)) {g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg_c2 : ContDiff ℝ 2 g) {M₁ C : ℝ} (hM₁_nn : 0 ≤ M₁)
    (hg_bd : ∀ i y, |(gradient g y).ofLp i| ≤ M₁) {a' : Fin k → ℝ≥0 → Ω → ℝ}
    (ha'_pred : ∀ i, IsStronglyPredictable ℱ (a' i)) (ha'_bd : ∀ i s ω₀, |a' i s ω₀| ≤ 2 * C) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦
      (∑ i : Fin k, ∑ q : Fin (2 ^ N), (gradient g (x (uniformNNRealGrid t N q.castSucc)
        ω₀)).ofLp i * gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, a' i u ω₀ ∂nnvolume) -
      ∫ s in Set.Ioc 0 t, ∑ i : Fin k, (gradient g (x s ω₀)).ofLp i * a' i s ω₀ ∂nnvolume)
      1 P) atTop (𝓝 0) := by
  have hg1 : ContDiff ℝ 1 g := hg_c2.of_le (by norm_num)
  have ht_i (i : Fin k) : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦
      (∑ q : Fin (2 ^ N), (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
        gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, a' i u ω₀ ∂nnvolume) -
      ∫ s in Set.Ioc 0 t, (gradient g (x s ω₀)).ofLp i * a' i s ω₀ ∂nnvolume) 1 P)
      atTop (𝓝 0) := by
    simp_rw [fun N q ω₀ ↦ (abs_gDiff_integral_Ioc_le (ha'_pred i) (ha'_bd i) t N q ω₀).1]
    exact eLpNorm_one_riemann_sum_tendsto t hx_pred hx_pred.stronglyAdapted hx_cont
      (continuous_gradient_apply hg1 i) hM₁_nn (hg_bd i) (ha'_pred i) (ha'_bd i)
  have hint (i : Fin k) (ω₀ : Ω) : IntegrableOn
      (fun s ↦ (gradient g (x s ω₀)).ofLp i * a' i s ω₀) (Set.Ioc 0 t) nnvolume :=
    integrableOn_Ioc_of_pred (isStronglyPredictable_mul
      (isStronglyPredictable_comp hx_pred (continuous_gradient_apply hg1 i)) (ha'_pred i))
      (fun s _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hg_bd i _) (ha'_bd i s _) (abs_nonneg _) hM₁_nn) t ω₀
  have hrew (N : ℕ) : (fun ω₀ ↦ (∑ i : Fin k, ∑ q : Fin (2 ^ N),
        (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
          gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, a' i u ω₀ ∂nnvolume) -
        ∫ s in Set.Ioc 0 t, ∑ i : Fin k, (gradient g (x s ω₀)).ofLp i * a' i s ω₀ ∂nnvolume) =
      fun ω₀ ↦ ∑ i : Fin k, ((∑ q : Fin (2 ^ N),
        (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
          gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, a' i u ω₀ ∂nnvolume) -
        ∫ s in Set.Ioc 0 t, (gradient g (x s ω₀)).ofLp i * a' i s ω₀ ∂nnvolume) := by
    ext ω₀; rw [integral_finsetSum Finset.univ fun i _ ↦ hint i ω₀, Finset.sum_sub_distrib]
  simp_rw [hrew]; exact tendsto_eLpNorm_one_finset_sum_zero Finset.univ fun i _ ↦ ht_i i

private lemma l1_ito_sum_tendsto {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
      {W : Fin d → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun s ↦ W j s ω₀)) (t : ℝ≥0)
    {R C : ℝ} (hbdd : ∀ y ∈ zeroLocus h, ‖y‖ ≤ R)
      {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
      (hC : HasCoeffBound h αs (stratToItoDrift α) α C)
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + m))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}
      (hsol : IsManifoldSDESolution h ℱ W P
      (fun j ↦ hW.coord_isFilteredPreBrownianReal j) αs α x x₀)
    {f g : EuclideanSpace ℝ (Fin (n + m)) → ℝ} (hf : ContDiff ℝ 2 f) (hg_c2 : ContDiff ℝ 2 g)
      {M₁ : ℝ}
    (hM₁_nn : 0 ≤ M₁) (hg_bd : ∀ i y, |(gradient g y).ofLp i| ≤ M₁)
    (hg_grad : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + m))) (max R 0), gradient g y =
      gradient f y)
    {b' : Fin (n + m) → Fin d → ℝ≥0 → Ω → ℝ} (hb'_pred : ∀ i j, IsStronglyPredictable ℱ (b' i j))
    (hb'_bd : ∀ i j s ω₀, |b' i j s ω₀| ≤ C)
    (hb'_eq : ∀ᵐ ω₀ ∂P, ∀ s i j, b' i j s ω₀ = (α j (x s ω₀)).ofLp i) :
    let hWj := fun j ↦ hW.coord_isFilteredPreBrownianReal j
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦
      (∑ j : Fin d, ∑ i : Fin (n + m), ∑ q : Fin (2 ^ N),
        (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
          gDiff t N q fun s ↦ (hWj j).itoIntegral (b' i j) s ω₀) -
      ∑ j : Fin d, (hWj j).itoIntegral
        (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (α j (x s ω'))) t ω₀) 1 P) atTop (𝓝 0) := by
  intro hWj; have hx_pred := isStronglyPredictable_ambSpace hsol
  have hg1 : ContDiff ℝ 1 g := hg_c2.of_le (by norm_num)
  have hRHS_bi (j : Fin d) :=
    brownianIntegrable_inner_gradient hbdd hC hsol (hf.of_le (by norm_num)) j
  have hbi (i : Fin (n + m)) (j : Fin d) :
      BrownianIntegrable ℱ P (fun s ω' ↦ (gradient g (x s ω')).ofLp i * b' i j s ω') :=
    brownianIntegrable_of_bound (isStronglyPredictable_mul
      (isStronglyPredictable_comp hx_pred (continuous_gradient_apply hg1 i)) (hb'_pred i j))
      fun s ω₀ ↦ by
        rw [abs_mul]; exact mul_le_mul (hg_bd i _) (hb'_bd i j s ω₀) (abs_nonneg _) hM₁_nn
  have ht_ij (i : Fin (n + m)) (j : Fin d) : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦
      (∑ q : Fin (2 ^ N), (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
        gDiff t N q fun s ↦ (hWj j).itoIntegral (b' i j) s ω₀) -
      (hWj j).itoIntegral (fun s ω' ↦ (gradient g (x s ω')).ofLp i * b' i j s ω') t ω₀)
      1 P) atTop (𝓝 0) := by
    have hH_pred := isStronglyPredictable_comp hx_pred (continuous_gradient_apply hg1 i)
    have hmesh : Tendsto (fun N ↦ (partitionMesh (uniformNNRealGrid t N) : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero] using
        NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
    have h2 := (hWj j).tendsto_eLpNorm_leftItoSum_itoIntegral (hW_cont j) hH_pred.stronglyAdapted
      (hsol.ae_continuous.mono fun _ hc ↦ (continuous_gradient_apply hg1 i).comp hc) hM₁_nn
      (fun _ _ ↦ hg_bd i _) (brownianIntegrable_of_bound (hb'_pred i j) (hb'_bd i j))
      (hbi i j) (isGridPartition_uniformNNRealGrid t) hmesh
    simp only [leftItoSum_def] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have ht_j (j : Fin d) : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦
      (∑ i : Fin (n + m), ∑ q : Fin (2 ^ N),
        (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
          gDiff t N q fun s ↦ (hWj j).itoIntegral (b' i j) s ω₀) -
      (hWj j).itoIntegral
        (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (α j (x s ω'))) t ω₀) 1 P) atTop (𝓝 0) := by
    obtain ⟨hsum_bi, hsum_ind⟩ :=
      itoIntegral_finset_sum_indist (hWj j) (hW_cont j) Finset.univ fun i _ ↦ hbi i j
    have hcongr : (hWj j).itoIntegral
        (fun s ω' ↦ ∑ i : Fin (n + m), (gradient g (x s ω')).ofLp i * b' i j s ω') ≡ᵐ[P]
        (hWj j).itoIntegral (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (α j (x s ω'))) := by
      refine (hWj j).itoIntegral_congr_indist (hW_cont j) hsum_bi
        (hRHS_bi j).isStronglyPredictable fun T ↦ ?_
      filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          hsol.mem_zeroLocus,
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hb'_eq] with p hp1 hp2
      have hmem : x p.1 p.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + m))) (max R 0) := by
        rw [mem_closedBall_zero_iff]; exact (hbdd _ (hp1 p.1)).trans (le_max_left _ _)
      simp only [Function.uncurry_def, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hp2 p.1 i j, hg_grad _ hmem, mul_comm]; rfl
    have hito_ae := (hsum_ind.ae_eq_eval t).symm.trans (hcongr.ae_eq_eval t)
    have heq_lp (N : ℕ) := eLpNorm_congr_ae (p := 1) (hito_ae.mono fun ω₀ hω ↦ show
        ((∑ i : Fin (n + m), ∑ q : Fin (2 ^ N),
          (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
            gDiff t N q fun s ↦ (hWj j).itoIntegral (b' i j) s ω₀) -
          (hWj j).itoIntegral (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (α j (x s ω'))) t ω₀) =
        ∑ i : Fin (n + m), ((∑ q : Fin (2 ^ N),
          (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
            gDiff t N q fun s ↦ (hWj j).itoIntegral (b' i j) s ω₀) -
          (hWj j).itoIntegral (fun s ω' ↦ (gradient g (x s ω')).ofLp i * b' i j s ω') t ω₀) by
      dsimp only at hω; rw [← hω, ← Finset.sum_sub_distrib])
    simp_rw [heq_lp]; exact tendsto_eLpNorm_one_finset_sum_zero Finset.univ fun i _ ↦ ht_ij i j
  have hrew (N : ℕ) : (fun ω₀ ↦ (∑ j : Fin d, ∑ i : Fin (n + m), ∑ q : Fin (2 ^ N),
        (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
          gDiff t N q fun s ↦ (hWj j).itoIntegral (b' i j) s ω₀) -
      ∑ j : Fin d, (hWj j).itoIntegral
        (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (α j (x s ω'))) t ω₀) = fun ω₀ ↦
      ∑ j : Fin d, ((∑ i : Fin (n + m), ∑ q : Fin (2 ^ N),
        (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
          gDiff t N q fun s ↦ (hWj j).itoIntegral (b' i j) s ω₀) -
        (hWj j).itoIntegral
          (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (α j (x s ω'))) t ω₀) :=
    funext fun _ ↦ (Finset.sum_sub_distrib (s := Finset.univ) _ _).symm
  simp_rw [hrew]; exact tendsto_eLpNorm_one_finset_sum_zero Finset.univ fun j _ ↦ ht_j j

private lemma integral_abs_itoSub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω₀ ∂P, Continuous (fun u ↦ W u ω₀))
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H) {C : ℝ}
    (hH_bd : ∀ u ω₀, |H u ω₀| ≤ C) {u₁ u₂ : ℝ≥0} (hu : u₁ ≤ u₂) :
    Integrable (fun ω₀ ↦ |hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀|) P ∧
      ∫ ω₀, |hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀| ∂P ≤
        (1 + C ^ 2) / 2 * Real.sqrt ((u₂ : ℝ) - (u₁ : ℝ)) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp only [sub_self, abs_zero, Real.sqrt_zero, mul_zero]
    exact ⟨integrable_zero _ _ _, by simp⟩
  obtain ⟨hlp, hsq, _, _⟩ := itoIntegral_sub_sq_and_pow_four_le hW hc hH_pred hH_bd hu
  let δ : ℝ := (u₂ : ℝ) - (u₁ : ℝ)
  have hδ_pos : 0 < δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
  have hpt (ω₀ : Ω) : |hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀| ≤
      (δ + (hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀) ^ 2) / (2 * Real.sqrt δ) := by
    rw [le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hδ_pos))]
    nlinarith [sq_nonneg (|hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀| - Real.sqrt δ),
      Real.sq_sqrt hδ_pos.le, sq_abs (hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀)]
  have hdom : Integrable (fun ω₀ ↦ δ + (hW.itoIntegral H u₂ ω₀ - hW.itoIntegral H u₁ ω₀) ^ 2) P :=
    (integrable_const δ).add hlp.integrable_sq
  refine ⟨(hlp.integrable one_le_two).abs,
    (integral_mono (hlp.integrable one_le_two).abs (hdom.div_const _) hpt).trans ?_⟩
  have hadd := integral_add (integrable_const δ) hlp.integrable_sq
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hadd
  rw [integral_div, hadd]
  refine (div_le_div_of_nonneg_right (add_le_add_right hsq δ)
    (mul_nonneg two_pos.le (Real.sqrt_nonneg δ))).trans_eq ?_
  rw [show δ + C ^ 2 * δ = (1 + C ^ 2) * (Real.sqrt δ * Real.sqrt δ) by
    rw [Real.mul_self_sqrt hδ_pos.le]; ring]; field_simp; rfl

private lemma l1_quad_da_mul_tendsto {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (t : ℝ≥0)
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} (hx_sm : ∀ s, StronglyMeasurable[ℱ s] (x s))
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_c2 : ContDiff ℝ 2 g) {M₂ C : ℝ} (hM₂_nn : 0 ≤ M₂)
    (hC_nn : 0 ≤ C) (hH_bd : ∀ i i' y, |hessianMatrix g y i i'| ≤ M₂) {a' : ℝ≥0 → Ω → ℝ}
    (ha'_pred : IsStronglyPredictable ℱ a') (ha'_bd : ∀ s ω₀, |a' s ω₀| ≤ 2 * C)
    (Y : (N : ℕ) → Fin (2 ^ N) → Ω → ℝ) (hY_sm : ∀ N q, StronglyMeasurable (Y N q))
    (hY_int : ∀ N q, Integrable (fun ω₀ ↦ |Y N q ω₀|) P) {B : ℕ → ℝ}
    (hB_bd : ∀ N q, ∫ ω₀, |Y N q ω₀| ∂P ≤ B N) (hB_lim : Tendsto B atTop (𝓝 0)) (i i' : Fin k) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦ ∑ q : Fin (2 ^ N),
      hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
        (gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, a' u ω₀ ∂nnvolume) * Y N q ω₀) 1 P)
      atTop (𝓝 0) := by
  have h2n (N : ℕ) : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hΔA_bd (N : ℕ) (q : Fin (2 ^ N)) (ω₀ : Ω) :=
    (abs_gDiff_integral_Ioc_le ha'_pred ha'_bd t N q ω₀).2
  have hint (N : ℕ) : Integrable (fun ω₀ ↦ ∑ q : Fin (2 ^ N),
      hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
        (gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, a' u ω₀ ∂nnvolume) * Y N q ω₀) P :=
    integrable_finsetSum Finset.univ fun q _ ↦ by
      have hsm_h := ((continuous_hessianMatrix_apply hg_c2 i i').comp_stronglyMeasurable
        (hx_sm (uniformNNRealGrid t N q.castSucc))).mono (ℱ.le _)
      have hle := (isGridPartition_uniformNNRealGrid t N).monotone (Fin.castSucc_le_succ q)
      have hsm_prod : StronglyMeasurable (fun ω₀ ↦
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
            (gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, a' u ω₀ ∂nnvolume) * Y N q ω₀) :=
        (hsm_h.mul (stronglyMeasurable_integral_Ioc_sub ha'_pred hle)).mul (hY_sm N q)
      have hdom : Integrable (fun ω₀ ↦ M₂ * (2 * C * ((t : ℝ) / (2 : ℝ) ^ N)) * |Y N q ω₀|) P :=
        (hY_int N q).const_mul _
      refine hdom.mono' hsm_prod.aestronglyMeasurable (.of_forall fun ω₀ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hH_bd i i' _) (hΔA_bd N q ω₀)
        (abs_nonneg _) hM₂_nn) (abs_nonneg _)
  have habs_le (N : ℕ) : ∫ ω₀, |∑ q : Fin (2 ^ N),
      hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
        (gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, a' u ω₀ ∂nnvolume) * Y N q ω₀| ∂P ≤
      M₂ * (2 * C * (t : ℝ)) * B N := by
    have hpt (ω₀ : Ω) : |∑ q : Fin (2 ^ N),
        hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
          (gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, a' u ω₀ ∂nnvolume) * Y N q ω₀| ≤
        ∑ q : Fin (2 ^ N), M₂ * (2 * C * ((t : ℝ) / (2 : ℝ) ^ N)) * |Y N q ω₀| :=
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hH_bd i i' _) (hΔA_bd N q ω₀)
          (abs_nonneg _) hM₂_nn) (abs_nonneg _))
    refine (integral_mono (hint N).abs (integrable_finsetSum Finset.univ fun q _ ↦
      (hY_int N q).const_mul _) hpt).trans ?_
    rw [integral_finsetSum Finset.univ fun q _ ↦ (hY_int N q).const_mul _]
    simp_rw [integral_const_mul]
    exact (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hB_bd N q)
      (by positivity)).trans_eq (by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [h2n N])
  exact tendsto_eLpNorm_one_of_integral_abs hint
    (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) habs_le
      (by simpa using hB_lim.const_mul (M₂ * (2 * C * (t : ℝ)))))

private lemma l1_quad_mm_tendsto {k d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun s ↦ W j s ω₀)) (t : ℝ≥0)
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} (hx_pred : IsStronglyPredictable ℱ x)
    (hx_cont : ∀ᵐ ω₀ ∂P, Continuous (fun s ↦ x s ω₀))
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_c2 : ContDiff ℝ 2 g) {M₂ C : ℝ} (hM₂_nn : 0 ≤ M₂)
    (hC_nn : 0 ≤ C) (hH_bd : ∀ i i' y, |hessianMatrix g y i i'| ≤ M₂)
    {b' : Fin k → Fin d → ℝ≥0 → Ω → ℝ} (hb'_pred : ∀ i j, IsStronglyPredictable ℱ (b' i j))
    (hb'_bd : ∀ i j s ω₀, |b' i j s ω₀| ≤ C) :
    let hWj := fun j ↦ hW.coord_isFilteredPreBrownianReal j
    (∀ i i' j j', Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦ ∑ q : Fin (2 ^ N),
      hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
        ((gDiff t N q fun s ↦ (hWj j).itoIntegral (b' i j) s ω₀) *
          (gDiff t N q fun s ↦ (hWj j').itoIntegral (b' i' j') s ω₀) -
          if j = j' then gDiff t N q fun s ↦ itoCovariation (b' i j) (b' i' j') s ω₀ else 0))
      1 P) atTop (𝓝 0)) ∧
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦
      (∑ i : Fin k, ∑ i' : Fin k, ∑ j : Fin d, ∑ q : Fin (2 ^ N),
        hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
          gDiff t N q fun s ↦ itoCovariation (b' i j) (b' i' j) s ω₀) -
      ∑ i : Fin k, ∑ i' : Fin k, ∑ j : Fin d, ∫ s in Set.Ioc 0 t,
        hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀) ∂nnvolume) 1 P) atTop
      (𝓝 0) := by
  intro hWj; refine ⟨fun i i' j j' ↦ ?_, ?_⟩
  · have hqv (N : ℕ) := quadVar_step_sum_L2_le hW hW_cont j j' (hb'_pred i j) (hb'_pred i' j')
      hC_nn (hb'_bd i j) (hb'_bd i' j') t N hM₂_nn (fun q ↦ (continuous_hessianMatrix_apply hg_c2 i
        i').comp_stronglyMeasurable (hx_pred.stronglyAdapted _)) fun q ω₀ ↦ hH_bd i i' _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_two_zero_of_tendsto_integral_sq (fun N ↦ (hqv N).1)
        (squeeze_zero (fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ (hqv N).2)
          (tendsto_const_div_pow_two (74 * M₂ ^ 2 * C ^ 4 * (t : ℝ) ^ 2))))
      (fun _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  · have hcov_i (i i' : Fin k) (j : Fin d) : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦
        (∑ q : Fin (2 ^ N), hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
          gDiff t N q fun s ↦ itoCovariation (b' i j) (b' i' j) s ω₀) -
        ∫ s in Set.Ioc 0 t,
          hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀) ∂nnvolume) 1 P)
        atTop (𝓝 0) := by
      have hφ_bd (s : ℝ≥0) (ω₀ : Ω) : |b' i j s ω₀ * b' i' j s ω₀| ≤ C * C := by
        rw [abs_mul]; exact mul_le_mul (hb'_bd i j s ω₀) (hb'_bd i' j s ω₀) (abs_nonneg _) hC_nn
      have hcov_eq (N : ℕ) (q : Fin (2 ^ N)) (ω₀ : Ω) :
          gDiff t N q (fun s ↦ itoCovariation (b' i j) (b' i' j) s ω₀) =
          ∫ s in Set.Ioc (uniformNNRealGrid t N q.castSucc) (uniformNNRealGrid t N q.succ),
            b' i j s ω₀ * b' i' j s ω₀ ∂nnvolume := by
        dsimp only [gDiff]; rw [itoCovariation_apply, itoCovariation_apply]
        exact (abs_gDiff_integral_Ioc_le (isStronglyPredictable_mul (hb'_pred i j)
          (hb'_pred i' j)) hφ_bd t N q ω₀).1
      simpa only [hcov_eq] using eLpNorm_one_riemann_sum_tendsto t hx_pred hx_pred.stronglyAdapted
        hx_cont (continuous_hessianMatrix_apply hg_c2 i i') hM₂_nn (hH_bd i i')
        (isStronglyPredictable_mul (hb'_pred i j) (hb'_pred i' j)) hφ_bd
    have hrew (N : ℕ) : (fun ω₀ ↦ (∑ i : Fin k, ∑ i' : Fin k, ∑ j : Fin d, ∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
            gDiff t N q fun s ↦ itoCovariation (b' i j) (b' i' j) s ω₀) -
        ∑ i : Fin k, ∑ i' : Fin k, ∑ j : Fin d, ∫ s in Set.Ioc 0 t,
          hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀) ∂nnvolume) = fun ω₀ ↦
        ∑ p : Fin k × Fin k × Fin d, ((∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) p.1 p.2.1 *
            gDiff t N q fun s ↦ itoCovariation (b' p.1 p.2.2) (b' p.2.1 p.2.2) s ω₀) -
          ∫ s in Set.Ioc 0 t, hessianMatrix g (x s ω₀) p.1 p.2.1 *
            (b' p.1 p.2.2 s ω₀ * b' p.2.1 p.2.2 s ω₀) ∂nnvolume) :=
      funext fun _ ↦ by simp only [Fintype.sum_prod_type, Finset.sum_sub_distrib]
    simp_rw [hrew]
    exact tendsto_eLpNorm_one_finset_sum_zero Finset.univ fun p _ ↦ hcov_i p.1 p.2.1 p.2.2

private lemma coord_increment_moments {k d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun s ↦ W j s ω₀)) (t : ℝ≥0)
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} (hx_pred : IsStronglyPredictable ℱ x)
    {x₀ : Ω → EuclideanSpace ℝ (Fin k)} {C : ℝ}
    {a' : Fin k → ℝ≥0 → Ω → ℝ} (ha'_pred : ∀ i, IsStronglyPredictable ℱ (a' i))
    (ha'_bd : ∀ i s ω₀, |a' i s ω₀| ≤ 2 * C)
    {b' : Fin k → Fin d → ℝ≥0 → Ω → ℝ} (hb'_pred : ∀ i j, IsStronglyPredictable ℱ (b' i j))
    (hb'_bd : ∀ i j s ω₀, |b' i j s ω₀| ≤ C)
    (hx_coord_indist : ∀ i : Fin k, (fun u ω₀ ↦ (x u ω₀).ofLp i) ≡ᵐ[P] fun u ω₀ ↦
      (x₀ ω₀).ofLp i + (∫ s in Set.Ioc 0 u, a' i s ω₀ ∂nnvolume) +
        ∑ j : Fin d, (hW.coord_isFilteredPreBrownianReal j).itoIntegral (b' i j) u ω₀) :
    ∃ B₂ B₄ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₄ ∧ ∀ (N : ℕ) (q : Fin (2 ^ N)) (i : Fin k),
      MemLp (fun ω₀ ↦ (gDiff t N q fun s ↦ x s ω₀).ofLp i) 2 P ∧
      Integrable (fun ω₀ ↦ ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 4) P ∧
      ∫ ω₀, ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 2 ∂P ≤ B₂ / (2 : ℝ) ^ N ∧
      ∫ ω₀, ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 4 ∂P ≤ B₄ / ((2 : ℝ) ^ N) ^ 2 := by
  refine ⟨2 * (2 * C * (t : ℝ)) ^ 2 + 2 * (d : ℝ) ^ 2 * C ^ 2 * (t : ℝ),
    8 * (2 * C * (t : ℝ)) ^ 4 + 288 * (d : ℝ) ^ 4 * C ^ 4 * (t : ℝ) ^ 2,
    by positivity, by positivity, fun N q i ↦ ?_⟩
  let δ : ℝ := (t : ℝ) / (2 : ℝ) ^ N; let cA : ℝ := 2 * C * δ
  let ΔA (ω₀ : Ω) := gDiff t N q fun s ↦ ∫ u in Set.Ioc 0 s, a' i u ω₀ ∂nnvolume
  let ΔM (j : Fin d) (ω₀ : Ω) := gDiff t N q fun s ↦
    (hW.coord_isFilteredPreBrownianReal j).itoIntegral (b' i j) s ω₀
  have hle := (isGridPartition_uniformNNRealGrid t N).monotone (Fin.castSucc_le_succ q)
  have hδ := uniformNNRealGrid_sub_coe t N q
  have hΔA_bd (ω₀ : Ω) : |ΔA ω₀| ≤ cA :=
    (abs_gDiff_integral_Ioc_le (ha'_pred i) (ha'_bd i) t N q ω₀).2
  have hM_mom (j : Fin d) := itoIntegral_sub_sq_and_pow_four_le
    (hW.coord_isFilteredPreBrownianReal j) (hW_cont j) (hb'_pred i j) (hb'_bd i j) hle
  have hΔM_sq_int (j : Fin d) : Integrable (fun ω₀ ↦ (ΔM j ω₀) ^ 2) P := (hM_mom j).1.integrable_sq
  have hΔM_p4_int (j : Fin d) : Integrable (fun ω₀ ↦ (ΔM j ω₀) ^ 4) P := (hM_mom j).2.2.1
  have hΔx_ae : (fun ω₀ ↦ (gDiff t N q fun s ↦ x s ω₀).ofLp i) =ᵐ[P]
      fun ω₀ ↦ ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀ := by
    filter_upwards [(hx_coord_indist i).ae_eq_eval (uniformNNRealGrid t N q.succ),
      (hx_coord_indist i).ae_eq_eval (uniformNNRealGrid t N q.castSucc)] with ω₀ h1 h2
    simp only [gDiff, PiLp.sub_apply, h1, h2, ΔA, ΔM]
    rw [show ∀ a b c d₁ e : ℝ, (a + b + c) - (a + d₁ + e) = (b - d₁) + (c - e) from
      fun _ _ _ _ _ ↦ by ring, ← Finset.sum_sub_distrib]
  have hsm_x : StronglyMeasurable (fun ω₀ ↦ (gDiff t N q fun s ↦ x s ω₀).ofLp i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).comp_stronglyMeasurable
      ((hx_pred.stronglyAdapted _).sub ((hx_pred.stronglyAdapted _).mono (ℱ.mono hle)))).mono
      (ℱ.le _)
  have hsm_sum : StronglyMeasurable (fun ω₀ ↦ ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀) :=
    (stronglyMeasurable_integral_Ioc_sub (ha'_pred i) hle).add
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ by
        have hbi := brownianIntegrable_of_bound (P := P) (hb'_pred i j) (hb'_bd i j)
        have hM := (hW.coord_isFilteredPreBrownianReal j).martingale_itoIntegral (hW_cont j) hbi
        exact ((hM.stronglyAdapted _).sub ((hM.stronglyAdapted _).mono (ℱ.mono hle))).mono
          (ℱ.le _))
  have hpt2 (ω₀ : Ω) : (ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀) ^ 2 ≤
      2 * cA ^ 2 + 2 * (d : ℝ) * ∑ j : Fin d, (ΔM j ω₀) ^ 2 := by
    have hA2 : (ΔA ω₀) ^ 2 ≤ cA ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔA_bd ω₀) 2
    have hM2 := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset (Fin d)) (fun j ↦ ΔM j ω₀)
    simp only [Finset.card_univ, Fintype.card_fin] at hM2
    nlinarith [sq_nonneg (ΔA ω₀ - ∑ j : Fin d, ΔM j ω₀)]
  have hpt4 (ω₀ : Ω) : (ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀) ^ 4 ≤
      8 * cA ^ 4 + 8 * (d : ℝ) ^ 3 * ∑ j : Fin d, (ΔM j ω₀) ^ 4 := by
    have hM4 := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset (Fin d))
      (fun j ↦ (ΔM j ω₀) ^ 2)
    simp only [Finset.card_univ, Fintype.card_fin] at hM4
    have hsq2 : (ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀) ^ 4 ≤
        2 * (2 * cA ^ 2) ^ 2 + 2 * (2 * (d : ℝ) * ∑ j : Fin d, (ΔM j ω₀) ^ 2) ^ 2 := by
      rw [show (ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀) ^ 4 =
        ((ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀) ^ 2) ^ 2 by ring]
      exact (pow_le_pow_left₀ (sq_nonneg _) (hpt2 ω₀) 2).trans
        (by nlinarith [sq_nonneg (2 * cA ^ 2 - 2 * (d : ℝ) * ∑ j : Fin d, (ΔM j ω₀) ^ 2)])
    have hd2 : (∑ j : Fin d, (ΔM j ω₀) ^ 2) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, (ΔM j ω₀) ^ 4 := by
      simpa [show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 from fun _ ↦ by ring] using hM4
    have hq : 2 * (2 * (d : ℝ) * ∑ j : Fin d, (ΔM j ω₀) ^ 2) ^ 2 ≤
        8 * (d : ℝ) ^ 3 * ∑ j : Fin d, (ΔM j ω₀) ^ 4 :=
      calc 2 * (2 * (d : ℝ) * ∑ j : Fin d, (ΔM j ω₀) ^ 2) ^ 2
          = 8 * (d : ℝ) ^ 2 * (∑ j : Fin d, (ΔM j ω₀) ^ 2) ^ 2 := by ring
        _ ≤ 8 * (d : ℝ) ^ 2 * ((d : ℝ) * ∑ j : Fin d, (ΔM j ω₀) ^ 4) := by gcongr
        _ = 8 * (d : ℝ) ^ 3 * ∑ j : Fin d, (ΔM j ω₀) ^ 4 := by ring
    linarith [show 2 * (2 * cA ^ 2) ^ 2 = 8 * cA ^ 4 by ring]
  have hdom2 : Integrable (fun ω₀ ↦ 2 * cA ^ 2 + 2 * (d : ℝ) * ∑ j : Fin d, (ΔM j ω₀) ^ 2) P :=
    (integrable_const _).add ((integrable_finsetSum Finset.univ fun j _ ↦ hΔM_sq_int j).const_mul _)
  have hdom4 : Integrable (fun ω₀ ↦ 8 * cA ^ 4 + 8 * (d : ℝ) ^ 3 * ∑ j : Fin d, (ΔM j ω₀) ^ 4) P :=
    (integrable_const _).add ((integrable_finsetSum Finset.univ fun j _ ↦ hΔM_p4_int j).const_mul _)
  have hsum2_int : Integrable (fun ω₀ ↦ (ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀) ^ 2) P :=
    hdom2.mono' (hsm_sum.aestronglyMeasurable.pow 2)
      (.of_forall fun ω₀ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt2 ω₀)
  have hsum4_int : Integrable (fun ω₀ ↦ (ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀) ^ 4) P :=
    hdom4.mono' (hsm_sum.aestronglyMeasurable.pow 4)
      (.of_forall fun ω₀ ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt4 ω₀)
  have hdiv2 : δ ^ 2 ≤ (t : ℝ) ^ 2 / (2 : ℝ) ^ N := by
    rw [show δ = (t : ℝ) / (2 : ℝ) ^ N from rfl, div_pow,
      div_le_div_iff₀ (sq_pos_of_pos (by positivity)) (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (le_self_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num)) (sq_nonneg _)
  have hdiv4 : δ ^ 4 ≤ (t : ℝ) ^ 4 / ((2 : ℝ) ^ N) ^ 2 := by
    rw [show δ = (t : ℝ) / (2 : ℝ) ^ N from rfl, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity),
      show ((2 : ℝ) ^ N) ^ 4 = ((2 : ℝ) ^ N) ^ 2 * ((2 : ℝ) ^ N) ^ 2 by ring]
    have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    rw [← mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) h2n1)
      (mul_nonneg (pow_nonneg (NNReal.coe_nonneg t) 4) (pow_nonneg (pow_nonneg two_pos.le N) 2))
  have hdiv2_sq : δ ^ 2 ≤ (t : ℝ) ^ 2 / ((2 : ℝ) ^ N) ^ 2 := by simp [δ, div_pow]
  have heq2 : (fun ω₀ ↦ (ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀) ^ 2) =ᵐ[P]
      fun ω₀ ↦ ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 2 :=
    hΔx_ae.mono fun ω₀ (hω : _ = _) ↦ by dsimp only at hω ⊢; rw [hω]
  have heq4 : (fun ω₀ ↦ (ΔA ω₀ + ∑ j : Fin d, ΔM j ω₀) ^ 4) =ᵐ[P]
      fun ω₀ ↦ ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 4 :=
    hΔx_ae.mono fun ω₀ (hω : _ = _) ↦ by dsimp only at hω ⊢; rw [hω]
  refine ⟨(memLp_two_iff_integrable_sq hsm_x.aestronglyMeasurable).mpr (hsum2_int.congr heq2),
    hsum4_int.congr heq4, ?_, ?_⟩
  · rw [integral_congr_ae heq2.symm]
    refine (integral_mono hsum2_int hdom2 hpt2).trans ?_
    rw [integral_add (integrable_const _) ((integrable_finsetSum Finset.univ fun j _ ↦
        hΔM_sq_int j).const_mul _), integral_const_mul (2 * (d : ℝ)),
      integral_finsetSum Finset.univ fun j _ ↦ hΔM_sq_int j]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hsum_le : ∑ j : Fin d, ∫ ω₀, (ΔM j ω₀) ^ 2 ∂P ≤ (d : ℝ) * (C ^ 2 * δ) := by
      have hterm (j : Fin d) : ∫ ω₀, (ΔM j ω₀) ^ 2 ∂P ≤ C ^ 2 * δ := by
        have h2 := (hM_mom j).2.1
        change ∫ ω₀, (ΔM j ω₀) ^ 2 ∂P ≤
          C ^ 2 * ((uniformNNRealGrid t N q.succ : ℝ) - (uniformNNRealGrid t N q.castSucc : ℝ))
          at h2
        rwa [hδ] at h2
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    calc 2 * cA ^ 2 + 2 * (d : ℝ) * ∑ j : Fin d, ∫ ω₀, (ΔM j ω₀) ^ 2 ∂P
        ≤ 2 * ((2 * C) ^ 2 * δ ^ 2) + 2 * (d : ℝ) * ((d : ℝ) * (C ^ 2 * δ)) := by
          rw [show cA ^ 2 = (2 * C) ^ 2 * δ ^ 2 by simp [cA]; ring]; gcongr
      _ ≤ 2 * ((2 * C) ^ 2 * ((t : ℝ) ^ 2 / (2 : ℝ) ^ N)) +
            2 * (d : ℝ) * ((d : ℝ) * (C ^ 2 * ((t : ℝ) / (2 : ℝ) ^ N))) := by gcongr
      _ = _ := by simp only [div_eq_mul_inv, mul_pow]; ring
  · rw [integral_congr_ae heq4.symm]
    refine (integral_mono hsum4_int hdom4 hpt4).trans ?_
    rw [integral_add (integrable_const _) ((integrable_finsetSum Finset.univ fun j _ ↦
        hΔM_p4_int j).const_mul _), integral_const_mul (8 * (d : ℝ) ^ 3),
      integral_finsetSum Finset.univ fun j _ ↦ hΔM_p4_int j]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hsum_le : ∑ j : Fin d, ∫ ω₀, (ΔM j ω₀) ^ 4 ∂P ≤ (d : ℝ) * (36 * C ^ 4 * δ ^ 2) := by
      have hterm (j : Fin d) : ∫ ω₀, (ΔM j ω₀) ^ 4 ∂P ≤ 36 * C ^ 4 * δ ^ 2 := by
        have h4 := (hM_mom j).2.2.2
        change ∫ ω₀, (ΔM j ω₀) ^ 4 ∂P ≤
          36 * C ^ 4 *
            ((uniformNNRealGrid t N q.succ : ℝ) - (uniformNNRealGrid t N q.castSucc : ℝ)) ^ 2
          at h4
        rwa [hδ] at h4
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    calc 8 * cA ^ 4 + 8 * (d : ℝ) ^ 3 * ∑ j : Fin d, ∫ ω₀, (ΔM j ω₀) ^ 4 ∂P
        ≤ 8 * ((2 * C) ^ 4 * δ ^ 4) + 8 * (d : ℝ) ^ 3 * ((d : ℝ) * (36 * C ^ 4 * δ ^ 2)) := by
          rw [show cA ^ 4 = (2 * C) ^ 4 * δ ^ 4 by simp [cA]; ring]; gcongr
      _ ≤ 8 * ((2 * C) ^ 4 * ((t : ℝ) ^ 4 / ((2 : ℝ) ^ N) ^ 2)) +
            8 * (d : ℝ) ^ 3 * ((d : ℝ) * (36 * C ^ 4 * ((t : ℝ) ^ 2 / ((2 : ℝ) ^ N) ^ 2))) := by
          gcongr
      _ = _ := by simp only [div_eq_mul_inv, mul_pow]; ring

private lemma l1_taylor_remainder_tendsto {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (t : ℝ≥0)
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} (hx_pred : IsStronglyPredictable ℱ x)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_c2 : ContDiff ℝ 2 g) {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂)
    (hM₂_bd : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M₂)
    (hD2g_uc : UniformContinuous (fderiv ℝ (fderiv ℝ g))) {B₂ B₄ : ℝ} (hB₂_nn : 0 ≤ B₂)
    (hm : ∀ (N : ℕ) (q : Fin (2 ^ N)) (i : Fin k),
      MemLp (fun ω₀ ↦ (gDiff t N q fun s ↦ x s ω₀).ofLp i) 2 P ∧
      Integrable (fun ω₀ ↦ ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 4) P ∧
      ∫ ω₀, ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 2 ∂P ≤ B₂ / (2 : ℝ) ^ N ∧
      ∫ ω₀, ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 4 ∂P ≤ B₄ / ((2 : ℝ) ^ N) ^ 2) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω₀ ↦ ∑ q : Fin (2 ^ N), taylorRem g x t N q ω₀) 1 P)
      atTop (𝓝 0) := by
  have hnorm4_le (N : ℕ) (q : Fin (2 ^ N)) (ω₀ : Ω) :
      ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 4 ≤
        (k : ℝ) * ∑ i : Fin k, ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 4 := by
    rw [show ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 4 = (‖gDiff t N q fun s ↦ x s ω₀‖ ^ 2) ^ 2 by ring,
      EuclideanSpace.real_norm_sq_eq]
    have h := sq_sum_le_card_mul_sum_sq_real Finset.univ
      fun i : Fin k ↦ ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 2
    have h4 : ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 := fun _ ↦ by ring
    simp only [Finset.card_univ, Fintype.card_fin] at h; simp_rw [h4] at h; exact h
  have hnorm2_int (N : ℕ) (q : Fin (2 ^ N)) :
      Integrable (fun ω₀ ↦ ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 2) P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hm N q i).1.integrable_sq
  have hnorm4_int (N : ℕ) (q : Fin (2 ^ N)) :
      Integrable (fun ω₀ ↦ ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 4) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hm N q i).2.1).const_mul (k : ℝ) |>.mono'
      ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (hm N q i).1.integrable_sq.aestronglyMeasurable).pow 2 |>.congr (.of_forall fun ω₀ ↦ by
          change (∑ i : Fin k, ((gDiff t N q fun s ↦ x s ω₀).ofLp i) ^ 2) ^ 2 =
            ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 4
          rw [← EuclideanSpace.real_norm_sq_eq]; ring))
      (.of_forall fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]; exact hnorm4_le N q ω₀)
  have hsum2_int (N : ℕ) :
      Integrable (fun ω₀ ↦ ∑ q : Fin (2 ^ N), ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 2) P :=
    integrable_finsetSum Finset.univ fun q _ ↦ hnorm2_int N q
  have hsum4_int (N : ℕ) :
      Integrable (fun ω₀ ↦ ∑ q : Fin (2 ^ N), ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 4) P :=
    integrable_finsetSum Finset.univ fun q _ ↦ hnorm4_int N q
  have h2n (N : ℕ) : (2 : ℝ) ^ N ≠ 0 := by positivity
  let B₀ : ℝ := (k : ℝ) * B₂; let B₄' : ℝ := (k : ℝ) ^ 2 * B₄
  have hsum2_le (N : ℕ) :
      ∫ ω₀, (∑ q : Fin (2 ^ N), ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 2) ∂P ≤ B₀ := by
    rw [integral_finsetSum Finset.univ fun q _ ↦ hnorm2_int N q]
    have hq (q : Fin (2 ^ N)) :
        ∫ ω₀, ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 2 ∂P ≤ B₀ / (2 : ℝ) ^ N := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      rw [integral_finsetSum Finset.univ fun i _ ↦ (hm N q i).1.integrable_sq]
      exact (Finset.sum_le_sum fun i _ ↦ (hm N q i).2.2.1).trans_eq (by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, B₀]; ring)
    exact (Finset.sum_le_sum fun q _ ↦ hq q).trans_eq (by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h2n N])
  have hsum4_le (N : ℕ) :
      ∫ ω₀, (∑ q : Fin (2 ^ N), ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 4) ∂P ≤ B₄' / (2 : ℝ) ^ N := by
    rw [integral_finsetSum Finset.univ fun q _ ↦ hnorm4_int N q]
    have hq (q : Fin (2 ^ N)) :
        ∫ ω₀, ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 4 ∂P ≤ B₄' / ((2 : ℝ) ^ N) ^ 2 := by
      refine (integral_mono (hnorm4_int N q) ((integrable_finsetSum Finset.univ fun i _ ↦
        (hm N q i).2.1).const_mul (k : ℝ)) (hnorm4_le N q)).trans ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hm N q i).2.1]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hm N q i).2.2.2)
        (by positivity)).trans_eq (by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, B₄']; ring)
    exact (Finset.sum_le_sum fun q _ ↦ hq q).trans_eq (by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h2n N])
  have hrem_pt (N : ℕ) {ε' η : ℝ} (hε' : 0 ≤ ε') (hη : 0 < η)
      (huc : ∀ y z, ‖z - y‖ < η → ‖fderiv ℝ (fderiv ℝ g) z - fderiv ℝ (fderiv ℝ g) y‖ ≤ ε')
      (ω₀ : Ω) : |∑ q : Fin (2 ^ N), taylorRem g x t N q ω₀| ≤
      (ε' / 2) * (∑ q : Fin (2 ^ N), ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 2) +
      (M₂ / η ^ 2) * (∑ q : Fin (2 ^ N), ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 4) := by
    have hq_le (q : Fin (2 ^ N)) : |taylorRem g x t N q ω₀| ≤
        (ε' / 2) * ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 2 +
          (M₂ / η ^ 2) * ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 4 := by
      have ht := c2_taylor_remainder_bound hg_c2 hM₂_nn hM₂_bd hε' hη huc
        (x (uniformNNRealGrid t N q.castSucc) ω₀) (gDiff t N q fun s ↦ x s ω₀)
      dsimp only [taylorRem, gDiff] at ht ⊢; rw [add_sub_cancel] at ht; exact ht
    refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ ↦ hq_le q).trans_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hRem_sm (N : ℕ) : StronglyMeasurable (fun ω₀ ↦ ∑ q : Fin (2 ^ N), taylorRem g x t N q ω₀) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun q _ ↦ by
      have hx1 := (hx_pred.stronglyAdapted (uniformNNRealGrid t N q.succ)).mono (ℱ.le _)
      have hx0 := (hx_pred.stronglyAdapted (uniformNNRealGrid t N q.castSucc)).mono (ℱ.le _)
      have h3 := (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        (((hg_c2.continuous_fderiv (by norm_num)).comp_stronglyMeasurable hx0).prodMk (hx1.sub hx0))
      have h4 := (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        (((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
          ((((hg_c2.fderiv_right (m := 1) le_rfl).continuous_fderiv
            one_ne_zero).comp_stronglyMeasurable hx0).prodMk (hx1.sub hx0))).prodMk (hx1.sub hx0))
      exact (((hg_c2.continuous.comp_stronglyMeasurable hx1).sub
        (hg_c2.continuous.comp_stronglyMeasurable hx0)).sub h3).sub
        (stronglyMeasurable_const.mul h4)
  have hRem_int (N : ℕ) : Integrable (fun ω₀ ↦ ∑ q : Fin (2 ^ N), taylorRem g x t N q ω₀) P := by
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp hD2g_uc 1 one_pos
    have hdom : Integrable (fun ω₀ ↦
        (1 / 2 : ℝ) * (∑ q : Fin (2 ^ N), ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 2) +
        (M₂ / η ^ 2) * (∑ q : Fin (2 ^ N), ‖gDiff t N q fun s ↦ x s ω₀‖ ^ 4)) P :=
      ((hsum2_int N).const_mul (1 / 2 : ℝ)).add ((hsum4_int N).const_mul (M₂ / η ^ 2))
    refine hdom.mono' (hRem_sm N).aestronglyMeasurable (.of_forall fun ω₀ ↦ ?_)
    rw [Real.norm_eq_abs]
    refine hrem_pt N zero_le_one hη (fun y z h ↦ ?_) ω₀
    rw [← dist_eq_norm] at h ⊢
    exact (huc h).le
  refine tendsto_eLpNorm_one_of_integral_abs hRem_int ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  let ε' : ℝ := ε / (B₀ + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp hD2g_uc ε' hε'
  have hpow_lim := tendsto_const_div_pow_two ((M₂ / η ^ 2) * B₄')
  filter_upwards [hpow_lim.eventually (Iio_mem_nhds (half_pos hε))] with N hN
  have hle : ∫ ω₀, |∑ q : Fin (2 ^ N), taylorRem g x t N q ω₀| ∂P ≤
      (ε' / 2) * B₀ + (M₂ / η ^ 2) * (B₄' / (2 : ℝ) ^ N) := by
    refine (integral_mono (hRem_int N).abs
      (((hsum2_int N).const_mul _).add ((hsum4_int N).const_mul _))
      (hrem_pt N hε'.le hη fun y z h ↦ by
        rw [← dist_eq_norm] at h ⊢; exact (huc h).le)).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add ((hsum2_int N).const_mul _) ((hsum4_int N).const_mul _),
      integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hsum2_le N) (by positivity))
      (mul_le_mul_of_nonneg_left (hsum4_le N) (by positivity))
  have h1 : (ε' / 2) * B₀ < ε / 2 := by
    have : B₀ / (B₀ + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one B₀)
    calc (ε' / 2) * B₀ = (ε / 2) * (B₀ / (B₀ + 1)) := by simp only [ε']; ring
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left this (half_pos hε)
      _ = ε / 2 := mul_one _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have h2 : (M₂ / η ^ 2) * (B₄' / (2 : ℝ) ^ N) < ε / 2 := by
    simpa [mul_div_assoc] using hN
  linarith

private lemma integrableOn_rhs_drift_eq {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {R C : ℝ}
    (hbdd : ∀ y ∈ zeroLocus h, ‖y‖ ≤ R)
      {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
      {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + m))}
    (hx_pred : IsStronglyPredictable ℱ x) {f g : EuclideanSpace ℝ (Fin (n + m)) → ℝ}
      (hg_c2 : ContDiff ℝ 2 g)
    {M₁ M₂ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) (hC_nn : 0 ≤ C)
    (hg_bd : ∀ i y, |(gradient g y).ofLp i| ≤ M₁)
    (hH_bd : ∀ i i' y, |hessianMatrix g y i i'| ≤ M₂)
    (hg_eq : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + m))) (max R 0),
      gradient g y = gradient f y ∧ fderiv ℝ (fderiv ℝ g) y = fderiv ℝ (fderiv ℝ f) y)
    {a' : Fin (n + m) → ℝ≥0 → Ω → ℝ} (ha'_pred : ∀ i, IsStronglyPredictable ℱ (a' i))
    (ha'_bd : ∀ i s ω₀, |a' i s ω₀| ≤ 2 * C) {b' : Fin (n + m) → Fin d → ℝ≥0 → Ω → ℝ}
    (hb'_pred : ∀ i j, IsStronglyPredictable ℱ (b' i j)) (hb'_bd : ∀ i j s ω₀, |b' i j s ω₀| ≤ C)
    {ω₀ : Ω} (hx_mem : ∀ s, x s ω₀ ∈ zeroLocus h)
    (ha_eq : ∀ s i, a' i s ω₀ = (αs (x s ω₀) + stratToItoDrift α (x s ω₀)).ofLp i)
    (hb_eq : ∀ s i j, b' i j s ω₀ = (α j (x s ω₀)).ofLp i) (T : ℝ≥0) :
    IntegrableOn (fun s ↦
      inner ℝ (gradient f (x s ω₀)) (αs (x s ω₀) + stratToItoDrift α (x s ω₀)) +
        (1 / 2 : ℝ) * ∑ j : Fin d, fderiv ℝ (fderiv ℝ f) (x s ω₀) (α j (x s ω₀)) (α j (x s ω₀)))
      (Set.Ioc 0 T) nnvolume ∧
    (∫ s in Set.Ioc 0 T,
      (inner ℝ (gradient f (x s ω₀)) (αs (x s ω₀) + stratToItoDrift α (x s ω₀)) +
        (1 / 2 : ℝ) * ∑ j : Fin d, fderiv ℝ (fderiv ℝ f) (x s ω₀) (α j (x s ω₀)) (α j (x s ω₀)))
      ∂nnvolume) =
    (∫ s in Set.Ioc 0 T, ∑ i : Fin (n + m), (gradient g (x s ω₀)).ofLp i * a' i s ω₀ ∂nnvolume) +
      (1 / 2 : ℝ) * ∑ i : Fin (n + m), ∑ i' : Fin (n + m), ∑ j : Fin d,
        ∫ s in Set.Ioc 0 T,
          hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀) ∂nnvolume := by
  have hg1 : ContDiff ℝ 1 g := hg_c2.of_le (by norm_num)
  have heq : Set.EqOn (fun s ↦
      inner ℝ (gradient f (x s ω₀)) (αs (x s ω₀) + stratToItoDrift α (x s ω₀)) +
      (1 / 2 : ℝ) * ∑ j : Fin d, fderiv ℝ (fderiv ℝ f) (x s ω₀) (α j (x s ω₀)) (α j (x s ω₀)))
      (fun s ↦ (∑ i : Fin (n + m), (gradient g (x s ω₀)).ofLp i * a' i s ω₀) +
        (1 / 2 : ℝ) * ∑ i : Fin (n + m), ∑ i' : Fin (n + m), ∑ j : Fin d,
          hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀)) (Set.Ioc 0 T) :=
    fun s _ ↦ by
    have hg_s := hg_eq _ (by
      rw [mem_closedBall_zero_iff]; exact (hbdd _ (hx_mem s)).trans (le_max_left _ _))
    have h1 : inner ℝ (gradient f (x s ω₀)) (αs (x s ω₀) + stratToItoDrift α (x s ω₀)) =
        ∑ i : Fin (n + m), (gradient g (x s ω₀)).ofLp i * a' i s ω₀ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, hg_s.1, ha_eq s i, mul_comm]
    have h2 : ∑ j : Fin d, fderiv ℝ (fderiv ℝ f) (x s ω₀) (α j (x s ω₀)) (α j (x s ω₀)) =
        ∑ i : Fin (n + m), ∑ i' : Fin (n + m), ∑ j : Fin d,
          hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀) :=
      calc ∑ j : Fin d, fderiv ℝ (fderiv ℝ f) (x s ω₀) (α j (x s ω₀)) (α j (x s ω₀))
          = ∑ j : Fin d, ∑ i : Fin (n + m), ∑ i' : Fin (n + m),
              hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← hg_s.2, fderiv_fderiv_eq_sum_hessianMatrix]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by
                rw [hb_eq s i j, hb_eq s i' j]; ring
        _ = ∑ i : Fin (n + m), ∑ j : Fin d, ∑ i' : Fin (n + m),
              hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    dsimp only; rw [h1, h2]
  have hm1 : IntegrableOn (fun s ↦ ∑ i : Fin (n + m),
      (gradient g (x s ω₀)).ofLp i * a' i s ω₀) (Set.Ioc 0 T) nnvolume :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrableOn_Ioc_of_pred
      (isStronglyPredictable_mul (isStronglyPredictable_comp hx_pred
        (continuous_gradient_apply hg1 i)) (ha'_pred i))
      (fun s _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hg_bd i _) (ha'_bd i s _) (abs_nonneg _) hM₁_nn) T ω₀
  have hint_g (i i' : Fin (n + m)) (j : Fin d) : IntegrableOn (fun s ↦
      hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀)) (Set.Ioc 0 T) nnvolume :=
    integrableOn_Ioc_of_pred (isStronglyPredictable_mul (isStronglyPredictable_comp hx_pred
        (continuous_hessianMatrix_apply hg_c2 i i'))
        (isStronglyPredictable_mul (hb'_pred i j) (hb'_pred i' j)))
      (fun s _ ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hH_bd i i' _) (mul_le_mul (hb'_bd i j s _) (hb'_bd i' j s _)
          (abs_nonneg _) hC_nn) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM₂_nn) T ω₀
  have hm2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ∑ i : Fin (n + m), ∑ i' : Fin (n + m),
      ∑ j : Fin d, hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀))
      (Set.Ioc 0 T) nnvolume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun i' _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_g i i' j).const_mul (1 / 2 : ℝ)
  refine ⟨(hm1.add hm2).congr_fun heq.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_add hm1 hm2, integral_const_mul]
  congr 2
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun i' _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_g i i' j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i' _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_g i i' j]
  exact Finset.sum_congr rfl fun i' _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_g i i' j

private lemma telescope_c2_ito_sum {k d : ℕ} (t : ℝ≥0) (N : ℕ)
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin k)} {x₀ : EuclideanSpace ℝ (Fin k)}
    {g : EuclideanSpace ℝ (Fin k) → ℝ} {A : Fin k → ℝ≥0 → ℝ}
    {M : Fin k → Fin d → ℝ≥0 → ℝ} {Q : Fin k → Fin k → Fin d → ℝ≥0 → ℝ}
    (hx0 : x 0 = x₀) (hcoord : ∀ u i, (x u).ofLp i = x₀.ofLp i + A i u + ∑ j : Fin d, M i j u) :
    g (x t) - g x₀ =
      (∑ i : Fin k, ∑ q : Fin (2 ^ N),
        (gradient g (x (uniformNNRealGrid t N q.castSucc))).ofLp i * gDiff t N q (A i)) +
      (∑ j : Fin d, ∑ i : Fin k, ∑ q : Fin (2 ^ N),
        (gradient g (x (uniformNNRealGrid t N q.castSucc))).ofLp i * gDiff t N q (M i j)) +
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ i' : Fin k, (
        (∑ q : Fin (2 ^ N), hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i' *
          gDiff t N q (A i) * gDiff t N q (A i')) +
        (∑ j' : Fin d, ∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i' *
            gDiff t N q (A i) * gDiff t N q (M i' j')) +
        (∑ j : Fin d, ∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i' *
            gDiff t N q (A i') * gDiff t N q (M i j)) +
        (∑ j : Fin d, ∑ j' : Fin d, ∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i' *
            (gDiff t N q (M i j) * gDiff t N q (M i' j') -
              if j = j' then gDiff t N q (Q i i' j') else 0)) +
        (∑ j : Fin d, ∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i' *
            gDiff t N q (Q i i' j))) +
      ∑ q : Fin (2 ^ N), taylorRem g (fun s (_ : Unit) ↦ x s) t N q () := by
  have htel : g (x t) - g x₀ = ∑ q : Fin (2 ^ N),
      (g (x (uniformNNRealGrid t N q.succ)) - g (x (uniformNNRealGrid t N q.castSucc))) := by
    have h1 := (sum_fin_succ_sub_castSucc (2 ^ N) fun j ↦ g (x (uniformNNRealGrid t N j))).symm
    rwa [(isGridPartition_uniformNNRealGrid t N).last_eq,
      (isGridPartition_uniformNNRealGrid t N).zero_eq, hx0] at h1
  have hΔ_c (q : Fin (2 ^ N)) (i : Fin k) :
      (gDiff t N q x).ofLp i = gDiff t N q (A i) + ∑ j : Fin d, gDiff t N q (M i j) := by
    simp only [gDiff, PiLp.sub_apply, hcoord _ i]
    rw [show ∀ a b c d₁ e : ℝ, (a + b + c) - (a + d₁ + e) = (b - d₁) + (c - e) from
      fun _ _ _ _ _ ↦ by ring, ← Finset.sum_sub_distrib]
  have h1 (q : Fin (2 ^ N)) : fderiv ℝ g (x (uniformNNRealGrid t N q.castSucc)) (gDiff t N q x) =
      (∑ i : Fin k, (gradient g (x (uniformNNRealGrid t N q.castSucc))).ofLp i *
        gDiff t N q (A i)) +
      ∑ j : Fin d, ∑ i : Fin k, (gradient g (x (uniformNNRealGrid t N q.castSucc))).ofLp i *
        gDiff t N q (M i j) := by
    rw [← inner_gradient_left, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, hΔ_c q, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
        fun _ _ ↦ mul_comm _ _
  have h2 (q : Fin (2 ^ N)) : fderiv ℝ (fderiv ℝ g) (x (uniformNNRealGrid t N q.castSucc))
      (gDiff t N q x) (gDiff t N q x) = ∑ i : Fin k, ∑ i' : Fin k,
        let H := hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i'
        (H * gDiff t N q (A i) * gDiff t N q (A i')) +
        (∑ j' : Fin d, H * gDiff t N q (A i) * gDiff t N q (M i' j')) +
        (∑ j : Fin d, H * gDiff t N q (A i') * gDiff t N q (M i j)) +
        (∑ j : Fin d, ∑ j' : Fin d, H * (gDiff t N q (M i j) * gDiff t N q (M i' j') -
          if j = j' then gDiff t N q (Q i i' j') else 0)) +
        (∑ j : Fin d, H * gDiff t N q (Q i i' j)) := by
    rw [fderiv_fderiv_eq_sum_hessianMatrix]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    let H := hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i'
    have hcancel : (∑ j : Fin d, ∑ j' : Fin d, H * (gDiff t N q (M i j) * gDiff t N q (M i' j') -
          if j = j' then gDiff t N q (Q i i' j') else 0)) +
        (∑ j : Fin d, H * gDiff t N q (Q i i' j)) =
        ∑ j : Fin d, ∑ j' : Fin d, H * (gDiff t N q (M i j) * gDiff t N q (M i' j')) := by
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, mul_sub]; ring
    rw [add_assoc _ _ (∑ j : Fin d, H * gDiff t N q (Q i i' j)), hcancel,
      mul_assoc H ((gDiff t N q x).ofLp i) ((gDiff t N q x).ofLp i'), hΔ_c q i, hΔ_c q i']
    have hprod : (gDiff t N q (A i) + ∑ j : Fin d, gDiff t N q (M i j)) *
        (gDiff t N q (A i') + ∑ j' : Fin d, gDiff t N q (M i' j')) =
        gDiff t N q (A i) * gDiff t N q (A i') +
        (∑ j' : Fin d, gDiff t N q (A i) * gDiff t N q (M i' j')) +
        (∑ j : Fin d, gDiff t N q (A i') * gDiff t N q (M i j)) +
        ∑ j : Fin d, ∑ j' : Fin d, gDiff t N q (M i j) * gDiff t N q (M i' j') := by
      rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hcomm1 : ∑ j : Fin d, gDiff t N q (M i j) * gDiff t N q (A i') =
          ∑ j : Fin d, gDiff t N q (A i') * gDiff t N q (M i j) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm1]; ring
    rw [hprod]; simp only [mul_add, Finset.mul_sum, ← mul_assoc]; dsimp only [H]
  rw [htel]
  have hstep (q : Fin (2 ^ N)) :
      g (x (uniformNNRealGrid t N q.succ)) - g (x (uniformNNRealGrid t N q.castSucc)) =
      fderiv ℝ g (x (uniformNNRealGrid t N q.castSucc)) (gDiff t N q x) +
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g) (x (uniformNNRealGrid t N q.castSucc))
        (gDiff t N q x) (gDiff t N q x) + taylorRem g (fun s (_ : Unit) ↦ x s) t N q () := by
    dsimp only [taylorRem]; ring
  rw [Finset.sum_congr rfl fun q _ ↦ hstep q, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum1 : (∑ q : Fin (2 ^ N), fderiv ℝ g (x (uniformNNRealGrid t N q.castSucc))
      (gDiff t N q x)) = (∑ i : Fin k, ∑ q : Fin (2 ^ N),
        (gradient g (x (uniformNNRealGrid t N q.castSucc))).ofLp i * gDiff t N q (A i)) +
      ∑ j : Fin d, ∑ i : Fin k, ∑ q : Fin (2 ^ N),
        (gradient g (x (uniformNNRealGrid t N q.castSucc))).ofLp i * gDiff t N q (M i j) := by
    simp_rw [h1]; rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsw_ii' {G : Fin k → Fin k → Fin (2 ^ N) → ℝ} :
      (∑ q : Fin (2 ^ N), ∑ i : Fin k, ∑ i' : Fin k, G i i' q) =
      ∑ i : Fin k, ∑ i' : Fin k, ∑ q : Fin (2 ^ N), G i i' q := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsw_dd {F : Fin d → Fin d → Fin (2 ^ N) → ℝ} :
      (∑ q : Fin (2 ^ N), ∑ j : Fin d, ∑ j' : Fin d, F j j' q) =
      ∑ j : Fin d, ∑ j' : Fin d, ∑ q : Fin (2 ^ N), F j j' q := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsum2 : (∑ q : Fin (2 ^ N), (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g)
      (x (uniformNNRealGrid t N q.castSucc)) (gDiff t N q x) (gDiff t N q x)) =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ i' : Fin k, (
        (∑ q : Fin (2 ^ N), hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i' *
          gDiff t N q (A i) * gDiff t N q (A i')) +
        (∑ j' : Fin d, ∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i' *
            gDiff t N q (A i) * gDiff t N q (M i' j')) +
        (∑ j : Fin d, ∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i' *
            gDiff t N q (A i') * gDiff t N q (M i j)) +
        (∑ j : Fin d, ∑ j' : Fin d, ∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i' *
            (gDiff t N q (M i j) * gDiff t N q (M i' j') -
              if j = j' then gDiff t N q (Q i i' j') else 0)) +
        (∑ j : Fin d, ∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc)) i i' *
            gDiff t N q (Q i i' j))) := by
    rw [← Finset.mul_sum]; congr 1
    simp_rw [h2, Finset.sum_add_distrib, hsw_ii']
    have hadd_split {F₁ F₂ F₃ F₄ F₅ : Fin k → Fin k → ℝ} :
        ((∑ i, ∑ i', F₁ i i') + (∑ i, ∑ i', F₂ i i') + (∑ i, ∑ i', F₃ i i') +
          (∑ i, ∑ i', F₄ i i') + (∑ i, ∑ i', F₅ i i')) =
        ∑ i, ∑ i', (F₁ i i' + F₂ i i' + F₃ i i' + F₄ i i' + F₅ i i') := by
      simp only [Finset.sum_add_distrib]
    rw [hadd_split, hadd_split]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      Finset.sum_comm) Finset.sum_comm) hsw_dd) Finset.sum_comm
  rw [hsum1, hsum2]

/-- Multidimensional `C²` Itô formula for solutions of Stratonovich-to-Itô SDEs evolving on a
bounded constraint zero locus `zeroLocus h`: for every `f ∈ C²`,
`f(x_t) = f(x₀) + ∑_j ∫₀ᵗ ⟪∇f(x_s), α_j(x_s)⟫ dW_j + ∫₀ᵗ (⟪∇f(x_s), α_s(x_s) + α_d(x_s)⟫ +`
`(1/2) ∑_j D²f(x_s)(α_j(x_s), α_j(x_s))) ds` `P`-almost surely simultaneously for all `t`. -/
theorem manifold_sde_ito_formula {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
      {W : Fin d → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin d, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀))
    {R C : ℝ} (hbdd : ∀ y ∈ zeroLocus h, ‖y‖ ≤ R)
    {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
      {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C)
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + m))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}
    (hsol : IsManifoldSDESolution h ℱ W P
      (fun j ↦ hW.coord_isFilteredPreBrownianReal j) αs α x x₀)
    {f : EuclideanSpace ℝ (Fin (n + m)) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω₀ ∂P, ∀ t : ℝ≥0,
      f (x t ω₀) = f (x₀ ω₀) +
        ∑ j : Fin d, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (α j (x s ω'))) t ω₀ +
        ∫ s in Set.Ioc 0 t,
          (inner ℝ (gradient f (x s ω₀)) (αs (x s ω₀) + stratToItoDrift α (x s ω₀)) +
            (1 / 2 : ℝ) * ∑ j : Fin d,
              fderiv ℝ (fderiv ℝ f) (x s ω₀) (α j (x s ω₀)) (α j (x s ω₀))) ∂nnvolume := by
  let hWj (j : Fin d) := hW.coord_isFilteredPreBrownianReal j
  obtain ⟨g, M₁, M₂, hg_c2, hM₁_nn, hM₂_nn, hM₁_bd, hM₂_bd, hD2g_uc, hg_agree⟩ :=
    exists_compact_cutoff_c2 R hf
  have hC_pos := hC.pos
  let a' (i : Fin (n + m)) (s : ℝ≥0) (ω₀ : Ω) : ℝ :=
    clampReal (2 * C) ((αs (x s ω₀) + stratToItoDrift α (x s ω₀)).ofLp i)
  let b' (i : Fin (n + m)) (j : Fin d) (s : ℝ≥0) (ω₀ : Ω) : ℝ :=
    clampReal C ((α j (x s ω₀)).ofLp i)
  have ha'_pred (i : Fin (n + m)) : IsStronglyPredictable ℱ (a' i) :=
    (continuous_clampReal (2 * C)).comp_stronglyMeasurable
      (hsol.coord_isMultiItoProcess i).brownianIntegrable_drift.isStronglyPredictable
  have hb'_pred (i : Fin (n + m)) (j : Fin d) : IsStronglyPredictable ℱ (b' i j) :=
    (continuous_clampReal C).comp_stronglyMeasurable
      ((hsol.coord_isMultiItoProcess i).brownianIntegrable_diff j).isStronglyPredictable
  have ha'_bd (i : Fin (n + m)) (s : ℝ≥0) (ω₀ : Ω) : |a' i s ω₀| ≤ 2 * C :=
    abs_clampReal_le (by positivity) _
  have hb'_bd (i : Fin (n + m)) (j : Fin d) (s : ℝ≥0) (ω₀ : Ω) : |b' i j s ω₀| ≤ C :=
    abs_clampReal_le hC_pos.le _
  have ha'_eq : ∀ᵐ ω₀ ∂P, ∀ s : ℝ≥0, ∀ i : Fin (n + m),
      a' i s ω₀ = (αs (x s ω₀) + stratToItoDrift α (x s ω₀)).ofLp i := by
    filter_upwards [hsol.mem_zeroLocus] with ω₀ hω s i
    have hnorm : ‖αs (x s ω₀) + stratToItoDrift α (x s ω₀)‖ ≤ 2 * C :=
      (norm_add_le _ _).trans (by linarith [hC.norm_αs_le (hω s), hC.norm_αd_le (hω s)])
    exact clampReal_eq_self ((PiLp.norm_apply_le _ i).trans hnorm)
  have hb'_eq : ∀ᵐ ω₀ ∂P, ∀ s : ℝ≥0, ∀ i : Fin (n + m), ∀ j : Fin d,
      b' i j s ω₀ = (α j (x s ω₀)).ofLp i := by
    filter_upwards [hsol.mem_zeroLocus] with ω₀ hω s i j
    exact clampReal_eq_self ((PiLp.norm_apply_le _ i).trans (hC.norm_α_le (hω s) j))
  have hI_congr (i : Fin (n + m)) (j : Fin d) :
      (hWj j).itoIntegral (fun s ω₀ ↦ (α j (x s ω₀)).ofLp i) ≡ᵐ[P]
        (hWj j).itoIntegral (b' i j) := by
    refine (hWj j).itoIntegral_congr_indist (hW_cont j)
      ((hsol.coord_isMultiItoProcess i).brownianIntegrable_diff j) (hb'_pred i j) fun T ↦ ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hb'_eq] with p hp
    exact (hp p.1 i j).symm
  let A (i : Fin (n + m)) (u : ℝ≥0) (ω₀ : Ω) : ℝ := ∫ s in Set.Ioc 0 u, a' i s ω₀ ∂nnvolume
  let M (i : Fin (n + m)) (j : Fin d) (u : ℝ≥0) (ω₀ : Ω) : ℝ := (hWj j).itoIntegral (b' i j) u ω₀
  have hx_pred := isStronglyPredictable_ambSpace hsol; have hx_cont := hsol.ae_continuous
  have hx_coord_indist (i : Fin (n + m)) : (fun u ω₀ ↦ (x u ω₀).ofLp i) ≡ᵐ[P]
      fun u ω₀ ↦ (x₀ ω₀).ofLp i + A i u ω₀ + ∑ j : Fin d, M i j u ω₀ := by
    refine (indist_iff_forall_ae_eq
      (hx_cont.mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : Fin (n + m) ↦ ℝ) i).comp hc)
      ((ae_all_iff.mpr fun j ↦ (hWj j).ae_continuous_itoIntegral (hW_cont j)
        (brownianIntegrable_of_bound (hb'_pred i j) (hb'_bd i j))).mono fun ω₀ hcM ↦
          (continuous_const.add (continuous_integral_Ioc_of_forall_integrable
            (fun T ↦ integrableOn_Ioc_of_pred (ha'_pred i) (ha'_bd i) T ω₀))).add
            (continuous_finsetSum _ fun j _ ↦ hcM j))).mpr fun u ↦ ?_
    filter_upwards [(hsol.coord_isMultiItoProcess i).ae_eq u, ha'_eq,
      ae_all_iff.mpr fun j ↦ (hI_congr i j).ae_eq_eval u] with ω₀ h1 h2 h3
    have ha_eq : (∫ s in Set.Ioc 0 u, (αs (x s ω₀) + stratToItoDrift α (x s ω₀)).ofLp i
        ∂nnvolume) = A i u ω₀ := setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (h2 s i).symm
    have hm_eq : (∑ j : Fin d, (hWj j).itoIntegral
        (fun s ω' ↦ (α j (x s ω')).ofLp i) u ω₀) = ∑ j : Fin d, M i j u ω₀ :=
      Finset.sum_congr rfl fun j _ ↦ h3 j
    dsimp only [Function.comp_apply, Pi.add_apply]; rw [ha_eq, hm_eq] at h1; exact h1
  let RHS (t : ℝ≥0) (ω₀ : Ω) : ℝ := f (x₀ ω₀) +
    ∑ j : Fin d, (hWj j).itoIntegral
      (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (α j (x s ω'))) t ω₀ +
    ∫ s in Set.Ioc 0 t,
      (inner ℝ (gradient f (x s ω₀)) (αs (x s ω₀) + stratToItoDrift α (x s ω₀)) +
        (1 / 2 : ℝ) * ∑ j : Fin d,
          fderiv ℝ (fderiv ℝ f) (x s ω₀) (α j (x s ω₀)) (α j (x s ω₀))) ∂nnvolume
  have hRHS_bi (j : Fin d) :=
    brownianIntegrable_inner_gradient hbdd hC hsol (hf.of_le (by norm_num)) j
  have hg_coord_bd (i : Fin (n + m)) (y : EuclideanSpace ℝ (Fin (n + m))) : |(gradient g y).ofLp
    i| ≤ M₁ := by
    have h1 : |(gradient g y).ofLp i| ≤ ‖gradient g y‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (gradient g y) i
    have h2 : ‖gradient g y‖ = ‖fderiv ℝ g y‖ := TauCeti.norm_gradient_eq_norm_fderiv g y
    exact h1.trans (h2 ▸ hM₁_bd y)
  have hH_bd (i i' : Fin (n + m)) (y : EuclideanSpace ℝ (Fin (n + m))) : |hessianMatrix g y i i'| ≤
    M₂ := by
    rw [hessianMatrix_apply, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1)‖
        ≤ (‖fderiv ℝ (fderiv ℝ g) y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
            ‖EuclideanSpace.single i' (1 : ℝ)‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = ‖fderiv ℝ (fderiv ℝ g) y‖ := by simp [EuclideanSpace.single]
      _ ≤ M₂ := hM₂_bd y
  have hg_eq : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + m))) (max R 0),
      gradient g y = gradient f y ∧ fderiv ℝ (fderiv ℝ g) y = fderiv ℝ (fderiv ℝ f) y :=
    fun y hy ↦ ⟨(hg_agree y hy).2.2.1, (hg_agree y hy).2.2.2⟩
  have hpt_ae (t : ℝ≥0) : (fun ω₀ ↦ f (x t ω₀)) =ᵐ[P] RHS t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | _
    · filter_upwards [ae_all_iff.mpr fun i ↦ (hsol.coord_isMultiItoProcess i).zero_ae_eq hW_cont,
        ae_all_iff.mpr fun j ↦ (hWj j).itoIntegral_zero_ae_eq (hW_cont j) (hRHS_bi j)]
        with ω₀ hx0 hI0
      have hx_eq0 : x 0 ω₀ = x₀ ω₀ := by ext i; exact hx0 i
      simp only [RHS, hx_eq0, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
      rw [Finset.sum_eq_zero fun j _ ↦ hI0 j]; simp
    let e₁ (N : ℕ) (ω₀ : Ω) := (∑ i : Fin (n + m), ∑ q : Fin (2 ^ N),
      (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
        gDiff t N q fun s ↦ A i s ω₀) -
      ∫ s in Set.Ioc 0 t, ∑ i : Fin (n + m), (gradient g (x s ω₀)).ofLp i * a' i s ω₀ ∂nnvolume
    let e₂ (N : ℕ) (ω₀ : Ω) := (∑ j : Fin d, ∑ i : Fin (n + m), ∑ q : Fin (2 ^ N),
      (gradient g (x (uniformNNRealGrid t N q.castSucc) ω₀)).ofLp i *
        gDiff t N q fun s ↦ M i j s ω₀) -
      ∑ j : Fin d, (hWj j).itoIntegral
        (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (α j (x s ω'))) t ω₀
    let e₃ (N : ℕ) (ω₀ : Ω) := (1 / 2 : ℝ) * ∑ i : Fin (n + m), ∑ i' : Fin (n + m),
      ∑ q : Fin (2 ^ N), hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
        gDiff t N q (fun s ↦ A i s ω₀) * gDiff t N q (fun s ↦ A i' s ω₀)
    let e₄ (N : ℕ) (ω₀ : Ω) := (1 / 2 : ℝ) * ∑ i : Fin (n + m), ∑ i' : Fin (n + m),
      ∑ j' : Fin d, ∑ q : Fin (2 ^ N),
        hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
          gDiff t N q (fun s ↦ A i s ω₀) * gDiff t N q (fun s ↦ M i' j' s ω₀)
    let e₅ (N : ℕ) (ω₀ : Ω) := (1 / 2 : ℝ) * ∑ i : Fin (n + m), ∑ i' : Fin (n + m),
      ∑ j : Fin d, ∑ q : Fin (2 ^ N),
        hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
          gDiff t N q (fun s ↦ A i' s ω₀) * gDiff t N q (fun s ↦ M i j s ω₀)
    let e₆ (N : ℕ) (ω₀ : Ω) := (1 / 2 : ℝ) * ∑ i : Fin (n + m), ∑ i' : Fin (n + m),
      ∑ j : Fin d, ∑ j' : Fin d, ∑ q : Fin (2 ^ N),
        hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
          (gDiff t N q (fun s ↦ M i j s ω₀) * gDiff t N q (fun s ↦ M i' j' s ω₀) -
            if j = j' then gDiff t N q fun s ↦ itoCovariation (b' i j) (b' i' j') s ω₀ else 0)
    let e₇ (N : ℕ) (ω₀ : Ω) := (1 / 2 : ℝ) * ((∑ i : Fin (n + m), ∑ i' : Fin (n + m),
      ∑ j : Fin d, ∑ q : Fin (2 ^ N),
        hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i i' *
          gDiff t N q fun s ↦ itoCovariation (b' i j) (b' i' j) s ω₀) -
      ∑ i : Fin (n + m), ∑ i' : Fin (n + m), ∑ j : Fin d, ∫ s in Set.Ioc 0 t,
        hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀) ∂nnvolume)
    let e₈ (N : ℕ) (ω₀ : Ω) := ∑ q : Fin (2 ^ N), taylorRem g x t N q ω₀
    have hhalf {u : ℕ → Ω → ℝ} (hu : Tendsto (fun N ↦ eLpNorm (u N) 1 P) atTop (𝓝 0)) :
        Tendsto (fun N ↦ eLpNorm (fun ω₀ ↦ (1 / 2 : ℝ) * u N ω₀) 1 P) atTop (𝓝 0) := by
      have hsm (N : ℕ) : (fun ω₀ ↦ (1 / 2 : ℝ) * u N ω₀) = (1 / 2 : ℝ) • u N := rfl
      simp_rw [hsm, fun N ↦ eLpNorm_const_smul (1 / 2 : ℝ) (u N) 1 P]
      simpa using ENNReal.Tendsto.const_mul hu (Or.inr (by simp))
    have hsum_k {u : Fin (n + m) → Fin (n + m) → ℕ → Ω → ℝ}
        (hu : ∀ i i', Tendsto (fun N ↦ eLpNorm (u i i' N) 1 P) atTop (𝓝 0)) :
        Tendsto (fun N ↦ eLpNorm (fun ω₀ ↦ ∑ i, ∑ i', u i i' N ω₀) 1 P) atTop (𝓝 0) :=
      tendsto_eLpNorm_one_finset_sum_zero Finset.univ fun i _ ↦
        tendsto_eLpNorm_one_finset_sum_zero Finset.univ fun i' _ ↦ hu i i'
    have hsum_kd {u : Fin (n + m) → Fin (n + m) → Fin d → ℕ → Ω → ℝ}
        (hu : ∀ i i' j, Tendsto (fun N ↦ eLpNorm (u i i' j N) 1 P) atTop (𝓝 0)) :
        Tendsto (fun N ↦ eLpNorm (fun ω₀ ↦ ∑ i, ∑ i', ∑ j, u i i' j N ω₀) 1 P) atTop (𝓝 0) :=
      hsum_k fun i i' ↦ tendsto_eLpNorm_one_finset_sum_zero Finset.univ fun j _ ↦ hu i i' j
    have he₁ := l1_drift_sum_tendsto t hx_pred hx_cont hg_c2 hM₁_nn hg_coord_bd ha'_pred ha'_bd
    have he₂ := l1_ito_sum_tendsto hW hW_cont t hbdd hC hsol hf hg_c2 hM₁_nn hg_coord_bd
      (fun y hy ↦ (hg_agree y hy).2.2.1) hb'_pred hb'_bd hb'_eq
    have he₃ : Tendsto (fun N ↦ eLpNorm (e₃ N) 1 P) atTop (𝓝 0) := hhalf <| hsum_k fun i i' ↦ by
      have hΔA_sm (N : ℕ) (q : Fin (2 ^ N)) := stronglyMeasurable_integral_Ioc_sub (ha'_pred i')
        ((isGridPartition_uniformNNRealGrid t N).monotone (Fin.castSucc_le_succ q))
      have hΔA_bd (N : ℕ) (q : Fin (2 ^ N)) (ω₀ : Ω) :=
        (abs_gDiff_integral_Ioc_le (ha'_pred i') (ha'_bd i') t N q ω₀).2
      have hΔA_int (N : ℕ) (q : Fin (2 ^ N)) :
          Integrable (fun ω₀ ↦ |gDiff t N q fun s ↦ A i' s ω₀|) P :=
        Integrable.of_bound (continuous_abs.comp_stronglyMeasurable
          (hΔA_sm N q)).aestronglyMeasurable (2 * C * ((t : ℝ) / (2 : ℝ) ^ N))
          (.of_forall fun ω₀ ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hΔA_bd N q ω₀)
      refine l1_quad_da_mul_tendsto t hx_pred.stronglyAdapted hg_c2 hM₂_nn hC_pos.le hH_bd
        (ha'_pred i) (ha'_bd i) (fun N q ω₀ ↦ gDiff t N q fun s ↦ A i' s ω₀) hΔA_sm hΔA_int
        (B := fun N ↦ 2 * C * ((t : ℝ) / (2 : ℝ) ^ N))
        (fun N q ↦ (integral_mono (hΔA_int N q) (integrable_const _) (hΔA_bd N q)).trans_eq
          (by simp [probReal_univ]))
        (by simpa [mul_div_assoc] using tendsto_const_div_pow_two (2 * C * (t : ℝ))) i i'
    have hdam (i₁ i₂ i₃ i₄ : Fin (n + m)) (j : Fin d) :
        Tendsto (fun N ↦ eLpNorm (fun ω₀ ↦ ∑ q : Fin (2 ^ N),
          hessianMatrix g (x (uniformNNRealGrid t N q.castSucc) ω₀) i₁ i₂ *
            gDiff t N q (fun s ↦ A i₃ s ω₀) * gDiff t N q (fun s ↦ M i₄ j s ω₀)) 1 P)
          atTop (𝓝 0) := by
      have hM_int (N : ℕ) (q : Fin (2 ^ N)) := integral_abs_itoSub_le (hWj j) (hW_cont j)
        (hb'_pred i₄ j) (hb'_bd i₄ j)
        ((isGridPartition_uniformNNRealGrid t N).monotone (Fin.castSucc_le_succ q))
      refine l1_quad_da_mul_tendsto t hx_pred.stronglyAdapted hg_c2 hM₂_nn hC_pos.le hH_bd
        (ha'_pred i₃) (ha'_bd i₃) (fun N q ω₀ ↦ gDiff t N q fun s ↦ M i₄ j s ω₀)
        (fun N q ↦ by
          have hbi := brownianIntegrable_of_bound (P := P) (hb'_pred i₄ j) (hb'_bd i₄ j)
          have hle := (isGridPartition_uniformNNRealGrid t N).monotone (Fin.castSucc_le_succ q)
          dsimp only [gDiff, M]
          exact ((((hWj j).martingale_itoIntegral (hW_cont j) hbi).stronglyAdapted _).sub
            ((((hWj j).martingale_itoIntegral (hW_cont j) hbi).stronglyAdapted _).mono
              (ℱ.mono hle))).mono (ℱ.le _))
        (fun N q ↦ (hM_int N q).1)
        (B := fun N ↦ (1 + C ^ 2) / 2 * Real.sqrt ((t : ℝ) / (2 : ℝ) ^ N))
        (fun N q ↦ by have h := (hM_int N q).2; rwa [uniformNNRealGrid_sub_coe t N q] at h)
        (by simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_div_pow_two (t : ℝ))).const_mul ((1 + C ^ 2) / 2)) i₁ i₂
    have he₄ := hhalf (hsum_kd fun i i' j' ↦ hdam i i' i i' j')
    have he₅ := hhalf (hsum_kd fun i i' j ↦ hdam i i' i' i j)
    obtain ⟨hcd, hcc⟩ := l1_quad_mm_tendsto hW hW_cont t hx_pred hx_cont hg_c2 hM₂_nn hC_pos.le
      hH_bd hb'_pred hb'_bd
    have he₆ := hhalf (hsum_kd fun i i' j ↦
      tendsto_eLpNorm_one_finset_sum_zero Finset.univ fun j' _ ↦ hcd i i' j j')
    have he₇ := hhalf hcc
    obtain ⟨B₂, B₄, hB₂_nn, _, hm⟩ := coord_increment_moments hW hW_cont t hx_pred
      ha'_pred ha'_bd hb'_pred hb'_bd hx_coord_indist
    have he₈ := l1_taylor_remainder_tendsto t hx_pred hg_c2 hM₂_nn hM₂_bd hD2g_uc hB₂_nn hm
    have hRHS_eq_g : (fun ω₀ ↦ RHS t ω₀ - g (x₀ ω₀)) =ᵐ[P] fun ω₀ ↦
        (∫ s in Set.Ioc 0 t, ∑ i : Fin (n + m),
          (gradient g (x s ω₀)).ofLp i * a' i s ω₀ ∂nnvolume) +
        (∑ j : Fin d, (hWj j).itoIntegral
          (fun s ω' ↦ inner ℝ (gradient f (x s ω')) (α j (x s ω'))) t ω₀) +
        (1 / 2 : ℝ) * ∑ i : Fin (n + m), ∑ i' : Fin (n + m), ∑ j : Fin d,
          ∫ s in Set.Ioc 0 t,
            hessianMatrix g (x s ω₀) i i' * (b' i j s ω₀ * b' i' j s ω₀) ∂nnvolume := by
      filter_upwards [hsol.ae_mem_zeroLocus_init, hsol.mem_zeroLocus, ha'_eq, hb'_eq]
        with ω₀ hx₀_mem hx_mem ha_eq hb_eq
      have hfx0 : f (x₀ ω₀) = g (x₀ ω₀) := (hg_agree _ (by
        rw [mem_closedBall_zero_iff]; exact (hbdd _ hx₀_mem).trans (le_max_left _ _))).1.symm
      have hint := (integrableOn_rhs_drift_eq hbdd hx_pred hg_c2 hM₁_nn hM₂_nn hC_pos.le
        hg_coord_bd hH_bd hg_eq ha'_pred ha'_bd hb'_pred hb'_bd hx_mem ha_eq hb_eq t).2
      dsimp only [RHS]; rw [hfx0, hint]; ring
    let err (N : ℕ) (ω₀ : Ω) :=
      ((((((e₁ N ω₀ + e₂ N ω₀) + e₃ N ω₀) + e₄ N ω₀) + e₅ N ω₀) + e₆ N ω₀) + e₇ N ω₀) + e₈ N ω₀
    have hdiff_ae (N : ℕ) : (fun ω₀ ↦ f (x t ω₀) - RHS t ω₀) =ᵐ[P] err N := by
      filter_upwards [hsol.ae_mem_zeroLocus_init, hsol.mem_zeroLocus, hRHS_eq_g,
        ae_all_iff.mpr fun i ↦ (hsol.coord_isMultiItoProcess i).zero_ae_eq hW_cont,
        ae_all_iff.mpr fun i ↦ hx_coord_indist i] with ω₀ _ hx_mem hR hx0 hcoord
      have hfx : f (x t ω₀) = g (x t ω₀) := (hg_agree _ (by
        rw [mem_closedBall_zero_iff]; exact (hbdd _ (hx_mem t)).trans (le_max_left _ _))).1.symm
      have htel := telescope_c2_ito_sum (g := g)
        (Q := fun i i' j u ↦ itoCovariation (b' i j) (b' i' j) u ω₀)
        t N (by ext i; exact hx0 i) fun u i ↦ hcoord i u
      rw [show f (x t ω₀) - RHS t ω₀ = (g (x t ω₀) - g (x₀ ω₀)) - (RHS t ω₀ - g (x₀ ω₀)) by
        rw [hfx]; ring, htel, hR]
      have hite_eq (i i' : Fin (n + m)) (j j' : Fin d) (q : Fin (2 ^ N)) :
          (if j = j' then gDiff t N q (fun u ↦ itoCovariation (b' i j') (b' i' j') u ω₀)
            else 0) =
          if j = j' then gDiff t N q (fun u ↦ itoCovariation (b' i j) (b' i' j') u ω₀)
            else 0 := by
        split_ifs with hj
        · subst hj; rfl
        · rfl
      have htr (q : Fin (2 ^ N)) :
          taylorRem g (fun s (_ : Unit) ↦ x s ω₀) t N q () = taylorRem g x t N q ω₀ := rfl
      dsimp only [err, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈]
      simp_rw [Finset.sum_add_distrib, hite_eq, htr]; ring
    have herr_lim : Tendsto (fun N : ℕ ↦ eLpNorm (err N) 1 P) atTop (𝓝 0) :=
      tendsto_eLpNorm_one_add_zero (tendsto_eLpNorm_one_add_zero (tendsto_eLpNorm_one_add_zero
        (tendsto_eLpNorm_one_add_zero (tendsto_eLpNorm_one_add_zero (tendsto_eLpNorm_one_add_zero
          (tendsto_eLpNorm_one_add_zero he₁ he₂) he₃) he₄) he₅) he₆) he₇) he₈
    have hzero : eLpNorm (fun ω₀ ↦ f (x t ω₀) - RHS t ω₀) 1 P = 0 :=
      tendsto_nhds_unique tendsto_const_nhds
        (herr_lim.congr fun N ↦ (eLpNorm_congr_ae (hdiff_ae N)).symm)
    exact ((eLpNorm_eq_zero_iff one_ne_zero).mp hzero).mono fun ω₀ hω ↦ sub_eq_zero.mp hω
  have hRHS_cont : ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ RHS t ω₀) := by
    have hdrift_int : ∀ᵐ ω₀ ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦
        inner ℝ (gradient f (x s ω₀)) (αs (x s ω₀) + stratToItoDrift α (x s ω₀)) +
        (1 / 2 : ℝ) * ∑ j : Fin d,
          fderiv ℝ (fderiv ℝ f) (x s ω₀) (α j (x s ω₀)) (α j (x s ω₀))) (Set.Ioc 0 T) nnvolume := by
      filter_upwards [hsol.mem_zeroLocus, ha'_eq, hb'_eq] with ω₀ hmem ha_eq hb_eq T
      exact (integrableOn_rhs_drift_eq hbdd hx_pred hg_c2 hM₁_nn hM₂_nn hC_pos.le hg_coord_bd
        hH_bd hg_eq ha'_pred ha'_bd hb'_pred hb'_bd hmem ha_eq hb_eq T).1
    filter_upwards [ae_all_iff.mpr fun j ↦ (hWj j).ae_continuous_itoIntegral (hW_cont j)
        (hRHS_bi j), hdrift_int] with ω₀ hcI hint
    exact (continuous_const.add (continuous_finsetSum _ fun j _ ↦ hcI j)).add
      (continuous_integral_Ioc_of_forall_integrable hint)
  have hall_N (T : ℕ) : ∀ᵐ ω₀ ∂P, ∀ t ≤ (T : ℝ≥0), f (x t ω₀) = RHS t ω₀ :=
    ae_forall_Iic_of_rat_and_T ((hx_cont.mono fun _ hc ↦ hf.continuous.comp hc).mono
      fun _ hc ↦ hc.continuousOn) (hRHS_cont.mono fun _ hc ↦ hc.continuousOn)
      (hpt_ae T) (hpt_ae 0) fun q hq ↦ hpt_ae ⟨q, hq.1⟩
  filter_upwards [ae_all_iff.mpr hall_N] with ω₀ hω t
  exact hω (Nat.ceil (t : ℝ)) t (by exact_mod_cast Nat.le_ceil (t : ℝ))

end ManifoldItoFormula

end Papers.arxiv_2504_12631
