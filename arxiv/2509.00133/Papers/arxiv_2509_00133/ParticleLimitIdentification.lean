module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwon Kim, Dongseok Lee, "Latent-Space
   Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
   Quantization and STE Limits", arXiv:2509.00133, https://arxiv.org/abs/2509.00133. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00133.ContinuityUniqueness
public import Papers.arxiv_2509_00133.WassersteinCompactness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Particle Limit Identification and Weak Differential Equation

This module formalizes the limit-identification step and the weak differential equation of
Theorem A.1 (`thm:mf`, `main.tex:1084-1158`) in Dongwon Kim and Dongseok Lee, *Latent-Space
Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
Quantization and STE Limits* (`arXiv:2509.00133v1`). All results use standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Set Function Metric
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_00133

/-! ### Empirical probability measures and clamped coupled velocity fields -/

/-- Row-wise empirical probability measure `μ̂_n ∈ 𝒫(ℝ^m)` for nonempty row count `[NeZero n]`. -/
def rowEmpiricalProba {n m : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin m) ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
  ⟨rowEmpiricalMeasure W, inferInstance⟩

theorem rowEmpiricalProba_def {n m : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin m) ℝ) :
    rowEmpiricalProba W = ⟨rowEmpiricalMeasure W, inferInstance⟩ := by rfl

@[simp]
theorem coe_rowEmpiricalProba {n m : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin m) ℝ) :
    (rowEmpiricalProba W : Measure (EuclideanSpace ℝ (Fin m))) = rowEmpiricalMeasure W := by rfl

/-- If every row of `W` lies in `{w | vecMaxNorm w ≤ Mstar}`, then `rowEmpiricalProba W` belongs
to `compactBoxMeasures m Mstar`. -/
theorem rowEmpiricalProba_mem_compactBoxMeasures {n m : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin m) ℝ} {Mstar : ℝ} (hW : ∀ i, vecMaxNorm (rowVec W i) ≤ Mstar) :
    rowEmpiricalProba W ∈ compactBoxMeasures m Mstar := by
  rw [mem_compactBoxMeasures_iff, coe_rowEmpiricalProba, rowEmpiricalMeasure_def,
    smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ (measurableSet_boxSet m Mstar).compl]
  refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun i ↦ ?_)
  rw [Measure.dirac_apply' _ (measurableSet_boxSet m Mstar).compl,
    Set.indicator_of_notMem (not_not.mpr (mem_boxSet_iff.mpr (hW i)))]

/-- Piecewise-constant time interpolation of `rowEmpiricalProba` at step size `η`. -/
def rowEmpiricalProbaInterp {n m : ℕ} [NeZero n] (W : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (η t : ℝ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
  rowEmpiricalProba (W ⌊t / η⌋₊)

theorem rowEmpiricalProbaInterp_def {n m : ℕ} [NeZero n] (W : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (η t : ℝ) :
    rowEmpiricalProbaInterp W η t = rowEmpiricalProba (W ⌊t / η⌋₊) := by rfl

@[simp]
theorem coe_rowEmpiricalProbaInterp {n m : ℕ} [NeZero n] (W : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (η t : ℝ) :
    (rowEmpiricalProbaInterp W η t : Measure (EuclideanSpace ℝ (Fin m))) =
      rowEmpiricalMeasureInterp W η t := by rfl

/-- Spatial clamping of a coupled velocity field `V` onto `{w | vecMaxNorm w ≤ Mstar}`. -/
def clampedVelocity {L : ℕ} {m : Fin L → ℕ} (Mstar : ℝ)
    (V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ)))
    (ℓ : Fin L) (μ : ∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j))))
    (w : EuclideanSpace ℝ (Fin (m ℓ))) : EuclideanSpace ℝ (Fin (m ℓ)) :=
  V ℓ μ (clampBox (m ℓ) Mstar w)

theorem clampedVelocity_def {L : ℕ} {m : Fin L → ℕ} (Mstar : ℝ)
    (V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ)))
    (ℓ : Fin L) (μ : ∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j))))
    (w : EuclideanSpace ℝ (Fin (m ℓ))) :
    clampedVelocity Mstar V ℓ μ w = V ℓ μ (clampBox (m ℓ) Mstar w) := by rfl

/-- On `{w | vecMaxNorm w ≤ Mstar}`, `clampedVelocity Mstar V` agrees with `V`. -/
theorem clampedVelocity_eq_of_vecMaxNorm_le {L : ℕ} {m : Fin L → ℕ} {Mstar : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    {ℓ : Fin L} {μ : ∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))}
    {w : EuclideanSpace ℝ (Fin (m ℓ))} (hw : vecMaxNorm w ≤ Mstar) :
    clampedVelocity Mstar V ℓ μ w = V ℓ μ w := by
  rw [clampedVelocity_def, clampBox_eq_self hw]

/-- `clampedVelocity Mstar V` inherits `VelocityFieldRegularity Mstar Lv` from `V`. -/
theorem velocityFieldRegularity_clampedVelocity {L : ℕ} {m : Fin L → ℕ} {Mstar Lv : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V) :
    VelocityFieldRegularity Mstar Lv (clampedVelocity Mstar V) where
  Mstar_nonneg := hV.Mstar_nonneg
  Lv_nonneg := hV.Lv_nonneg
  lipschitz_measure ℓ μ ν w hμ hν hw := by
    rw [clampedVelocity_eq_of_vecMaxNorm_le hw, clampedVelocity_eq_of_vecMaxNorm_le hw]
    exact hV.lipschitz_measure ℓ μ ν w hμ hν hw
  lipschitz_space ℓ μ w w' hμ hw hw' := by
    rw [clampedVelocity_eq_of_vecMaxNorm_le hw, clampedVelocity_eq_of_vecMaxNorm_le hw']
    exact hV.lipschitz_space ℓ μ w w' hμ hw hw'

/-! ### Private analytic and measure-theoretic helpers -/

private lemma measure_box_compl_eq_zero {m : ℕ} {Mstar : ℝ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))} (hμ : μ ∈ compactBoxMeasures m Mstar) :
    (μ : Measure (EuclideanSpace ℝ (Fin m))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0 := by
  simpa only [mem_compactBoxMeasures_iff, boxSet_def] using hμ

private lemma exists_norm_le_of_hasCompactSupport {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] {f : X → Y} (hfc : HasCompactSupport f) (hf : Continuous f) :
    ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma measurable_toMeasure_of_continuous {m : ℕ}
    {ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))} (hν : Continuous ν) :
    Measurable fun t ↦ (ν t : Measure (EuclideanSpace ℝ (Fin m))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  induction s, hs using MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin m)))
      (isPiSystem_isOpen (α := EuclideanSpace ℝ (Fin m))) with
  | empty => simp [measurable_const]
  | basic U hU =>
    refine measurable_of_Ioi fun r ↦ IsOpen.measurableSet <| isOpen_iff_mem_nhds.mpr fun t₀ ht₀ ↦
      Filter.eventually_lt_of_lt_liminf <| lt_of_lt_of_le ht₀
        (ProbabilityMeasure.le_liminf_measure_open_of_tendsto
          (hν.continuousAt (x := t₀)).tendsto hU)
  | compl s hs ih =>
    have heq : (fun t ↦ (ν t : Measure (EuclideanSpace ℝ (Fin m))) sᶜ) =
        fun t ↦ 1 - (ν t : Measure (EuclideanSpace ℝ (Fin m))) s :=
      funext fun t ↦ prob_compl_eq_one_sub hs
    rw [heq]; exact measurable_const.sub ih
  | iUnion f hd hm ih =>
    have heq : (fun t ↦ (ν t : Measure (EuclideanSpace ℝ (Fin m))) (⋃ n, f n)) =
        fun t ↦ ∑' n, (ν t : Measure (EuclideanSpace ℝ (Fin m))) (f n) :=
      funext fun t ↦ measure_iUnion hd hm
    rw [heq]; exact Measurable.tsum ih

private lemma continuous_clampTime_comp {m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))} (hν : ContinuousOn ν (Icc 0 T)) :
    Continuous fun t ↦ ν (clampTime T t) :=
  hν.comp_continuous (lipschitzWith_one_clampTime T).continuous (clampTime_mem_Icc hT)

private lemma tendsto_sum_W1_clampTime {L : ℕ} {m : Fin L → ℕ} {Mstar T : ℝ} (hT : 0 ≤ T)
    {μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T))
    (hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) (t₀ : ℝ) :
    Tendsto (fun t ↦ ∑ j : Fin L, (TauCeti.wassersteinEDist 1
      (μ j (clampTime T t) : Measure (EuclideanSpace ℝ (Fin (m j))))
      (μ j (clampTime T t₀) : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal) (𝓝 t₀) (𝓝 0) := by
  let f : Fin L → ℝ → ℝ := fun j t ↦ (TauCeti.wassersteinEDist 1
    (μ j (clampTime T t) : Measure (EuclideanSpace ℝ (Fin (m j))))
    (μ j (clampTime T t₀) : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal
  have hterm : ∀ j, Tendsto (f j) (𝓝 t₀) (𝓝 0) := fun j ↦ by
    have hW1 := tendsto_wassersteinEDist_one_of_tendsto_probabilityMeasure
      (fun t ↦ hμ_supp j _ (clampTime_mem_Icc hT t)) (hμ_supp j _ (clampTime_mem_Icc hT t₀))
      ((continuous_clampTime_comp hT (hμ_cont j)).continuousAt (x := t₀)).tendsto
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hW1
  have hsum : ∀ s : Finset (Fin L), Tendsto (fun t ↦ ∑ j ∈ s, f j t) (𝓝 t₀) (𝓝 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simpa [Finset.sum_insert ha] using (hterm a).add ih
  exact hsum Finset.univ

private lemma continuous_clampedVelocity {L : ℕ} {m : Fin L → ℕ} {Mstar Lv T : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V) (hT : 0 ≤ T)
    {μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T))
    (hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) (ℓ : Fin L) :
    Continuous (uncurry fun t w ↦
      clampedVelocity Mstar V ℓ (fun j ↦ μ j (clampTime T t)) w) := by
  refine continuous_iff_continuousAt.mpr fun ⟨t₀, w₀⟩ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  let W1 : ℝ → ℝ := fun t ↦ ∑ j : Fin L, (TauCeti.wassersteinEDist 1
    (μ j (clampTime T t) : Measure (EuclideanSpace ℝ (Fin (m j))))
    (μ j (clampTime T t₀) : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal
  have h1 : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin (m ℓ)) ↦ Lv * W1 p.1)
      (𝓝 (t₀, w₀)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_sum_W1_clampTime hT hμ_cont hμ_supp t₀).comp continuous_fst.continuousAt.tendsto)
  have h2 : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin (m ℓ)) ↦ Lv * ‖p.2 - w₀‖)
      (𝓝 (t₀, w₀)) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (m ℓ)) ↦
      Lv * ‖p.2 - w₀‖).continuousAt (x := (t₀, w₀))).tendsto
  have h12 : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin (m ℓ)) ↦
      Lv * W1 p.1 + Lv * ‖p.2 - w₀‖) (𝓝 (t₀, w₀)) (𝓝 0) := by simpa using h1.add h2
  filter_upwards [h12.eventually (gt_mem_nhds hε)] with p hp
  rw [dist_eq_norm]
  have hw₁ := vecMaxNorm_clampBox_le hV.Mstar_nonneg p.2
  have hw₀ := vecMaxNorm_clampBox_le hV.Mstar_nonneg w₀
  have hm := hV.lipschitz_measure ℓ (fun j ↦ μ j (clampTime T p.1)) (fun j ↦ μ j (clampTime T t₀))
    (clampBox (m ℓ) Mstar p.2)
    (fun j ↦ measure_box_compl_eq_zero (hμ_supp j _ (clampTime_mem_Icc hT p.1)))
    (fun j ↦ measure_box_compl_eq_zero (hμ_supp j _ (clampTime_mem_Icc hT t₀))) hw₁
  have hs := (hV.lipschitz_space ℓ (fun j ↦ μ j (clampTime T t₀)) _ _
    (fun j ↦ measure_box_compl_eq_zero (hμ_supp j _ (clampTime_mem_Icc hT t₀))) hw₁ hw₀).trans
    (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using
      (lipschitzWith_one_clampBox (m ℓ) Mstar).dist_le_mul p.2 w₀) hV.Lv_nonneg)
  exact ((norm_sub_le_norm_sub_add_norm_sub _
    (clampedVelocity Mstar V ℓ (fun j ↦ μ j (clampTime T t₀)) p.2) _).trans
    (add_le_add hm hs)).trans_lt hp

private lemma continuous_integral_clamped {L : ℕ} {m : Fin L → ℕ} {Mstar T B : ℝ} (C₁ C₂ : ℝ)
    (hT : 0 ≤ T) {μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T))
    (hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) (ℓ : Fin L)
    {F : ℝ → EuclideanSpace ℝ (Fin (m ℓ)) → ℝ} (hF_cont : ∀ t, Continuous (F t))
    (hF_bd : ∀ t w, |F t w| ≤ B)
    (hF_diff : ∀ t t₀ w, |F t w - F t₀ w| ≤ C₁ * |t - t₀| + C₂ * ∑ j : Fin L,
      (TauCeti.wassersteinEDist 1
        (μ j (clampTime T t) : Measure (EuclideanSpace ℝ (Fin (m j))))
        (μ j (clampTime T t₀) : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal) :
    Continuous fun t ↦ ∫ w, F t w ∂(μ ℓ (clampTime T t) : Measure _) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  let W1 : ℝ → ℝ := fun t ↦ ∑ j : Fin L, (TauCeti.wassersteinEDist 1
    (μ j (clampTime T t) : Measure (EuclideanSpace ℝ (Fin (m j))))
    (μ j (clampTime T t₀) : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal
  have ht2 := tendsto_integral_of_continuous_of_mem_compactBoxMeasures
    (fun t ↦ hμ_supp ℓ _ (clampTime_mem_Icc hT t)) (hμ_supp ℓ _ (clampTime_mem_Icc hT t₀))
    ((continuous_clampTime_comp hT (hμ_cont ℓ)).continuousAt (x := t₀)).tendsto (hF_cont t₀)
  have ht1 : Tendsto (fun t ↦ C₁ * |t - t₀| + C₂ * W1 t) (𝓝 t₀) (𝓝 0) := by
    have ha : Tendsto (fun t ↦ C₁ * |t - t₀|) (𝓝 t₀) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ C₁ * |t - t₀|).continuousAt (x :=
        t₀)).tendsto
    simpa using ha.add (tendsto_const_nhds.mul (tendsto_sum_W1_clampTime hT hμ_cont hμ_supp t₀))
  filter_upwards [ht1.eventually (gt_mem_nhds (half_pos hε)),
    (Metric.tendsto_nhds.mp ht2) (ε / 2) (half_pos hε)] with t h1 h2
  rw [Real.dist_eq] at h2 ⊢
  let νt : Measure (EuclideanSpace ℝ (Fin (m ℓ))) := μ ℓ (clampTime T t)
  have hint : ∀ s, Integrable (F s) νt := fun s ↦ Integrable.of_bound
    (hF_cont s).aestronglyMeasurable B (Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs]; exact hF_bd s w)
  have hd1 : |∫ w, F t w ∂νt - ∫ w, F t₀ w ∂νt| ≤ C₁ * |t - t₀| + C₂ * W1 t := by
    rw [← integral_sub (hint t) (hint t₀)]
    exact (abs_integral_le_integral_abs).trans ((integral_mono ((hint t).sub (hint t₀)).abs
      (integrable_const _) (hF_diff t t₀)).trans_eq (by simp [W1]))
  have htri := abs_add_le (∫ w, F t w ∂νt - ∫ w, F t₀ w ∂νt)
    (∫ w, F t₀ w ∂νt - ∫ w, F t₀ w ∂(μ ℓ (clampTime T t₀) : Measure _))
  rw [sub_add_sub_cancel] at htri; linarith

private lemma abs_fderiv_prod_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ × E → ℝ} {M₁ M₂ Mv : ℝ} (hM₂ : 0 ≤ M₂) (hMv : 0 ≤ Mv)
    (hφ₁ : ∀ p, ‖fderiv ℝ φ p‖ ≤ M₁) (hφ₂ : ∀ p q, ‖fderiv ℝ φ p - fderiv ℝ φ q‖ ≤ M₂ * ‖p - q‖)
    {s t : ℝ} {w₁ w₂ v₁ v₂ : E} (hv₁ : ‖v₁‖ ≤ Mv) :
    |fderiv ℝ φ (s, w₁) (1, v₁) - fderiv ℝ φ (t, w₂) (1, v₂)| ≤
      M₂ * (1 + Mv) * max |s - t| ‖w₁ - w₂‖ + M₁ * ‖v₁ - v₂‖ := by
  rw [show fderiv ℝ φ (s, w₁) (1, v₁) - fderiv ℝ φ (t, w₂) (1, v₂) =
    (fderiv ℝ φ (s, w₁) - fderiv ℝ φ (t, w₂)) (1, v₁) +
      fderiv ℝ φ (t, w₂) ((1, v₁) - (1, v₂)) by rw [FunLike.coe_sub, Pi.sub_apply, map_sub]; ring]
  have h1 : |(fderiv ℝ φ (s, w₁) - fderiv ℝ φ (t, w₂)) (1, v₁)| ≤
      M₂ * (1 + Mv) * max |s - t| ‖w₁ - w₂‖ := by
    rw [← Real.norm_eq_abs]
    have hp : ‖((s, w₁) : ℝ × E) - (t, w₂)‖ = max |s - t| ‖w₁ - w₂‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    have hv : ‖((1 : ℝ), v₁)‖ ≤ 1 + Mv := by
      rw [Prod.norm_def, norm_one]; exact max_le (by linarith) (by linarith)
    linarith [((fderiv ℝ φ (s, w₁) - fderiv ℝ φ (t, w₂)).le_opNorm _).trans
      (mul_le_mul ((hφ₂ (s, w₁) (t, w₂)).trans_eq (by rw [hp])) hv
        (norm_nonneg _) (mul_nonneg hM₂ (le_max_of_le_left (abs_nonneg _))))]
  have h2 : |fderiv ℝ φ (t, w₂) ((1, v₁) - (1, v₂))| ≤ M₁ * ‖v₁ - v₂‖ := by
    rw [← Real.norm_eq_abs]
    have hv : ‖((1 : ℝ), v₁) - ((1 : ℝ), v₂)‖ = ‖v₁ - v₂‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
        max_eq_right (norm_nonneg _)]
    exact ((fderiv ℝ φ (t, w₂)).le_opNorm _).trans
      (by rw [hv]; exact mul_le_mul_of_nonneg_right (hφ₁ _) (norm_nonneg _))
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma abs_integral_sub_rowEmpiricalMeasure_le {n m : ℕ} [NeZero n]
    (W : Matrix (Fin n) (Fin m) ℝ) {f g : EuclideanSpace ℝ (Fin m) → ℝ} {C : ℝ}
    (hfg : ∀ i : Fin n, |f (rowVec W i) - g (rowVec W i)| ≤ C) :
    |∫ w, f w ∂rowEmpiricalMeasure W - ∫ w, g w ∂rowEmpiricalMeasure W| ≤ C := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [integral_rowEmpiricalMeasure, integral_rowEmpiricalMeasure, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn)]
  have havg : |∑ i : Fin n, (f (rowVec W i) - g (rowVec W i))| ≤ (n : ℝ) * C :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hfg i).trans_eq (by simp))
  exact (mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hn.le)).trans_eq (by field_simp [hn.ne'])

private lemma abs_integral_sub_integral_le_of_lipschitz {m : ℕ} {Mstar L : ℝ} (hL : 0 < L)
    {ρ₁ ρ₂ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hρ₁ : ρ₁ ∈ compactBoxMeasures m Mstar) (hρ₂ : ρ₂ ∈ compactBoxMeasures m Mstar)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg_lip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖)
    {B : ℝ} (hg_bd : ∀ x, |g x| ≤ B) :
    |∫ w, g w ∂(ρ₁ : Measure (EuclideanSpace ℝ (Fin m))) -
      ∫ w, g w ∂(ρ₂ : Measure (EuclideanSpace ℝ (Fin m)))| ≤
      L * (TauCeti.wassersteinEDist 1 (ρ₁ : Measure (EuclideanSpace ℝ (Fin m)))
        (ρ₂ : Measure (EuclideanSpace ℝ (Fin m)))).toReal := by
  let μ₁ : Measure (EuclideanSpace ℝ (Fin m)) := ρ₁
  let μ₂ : Measure (EuclideanSpace ℝ (Fin m)) := ρ₂
  have hg_cont : Continuous g := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y ↦ by
    rw [Real.coe_toNNReal L hL.le, Real.dist_eq, dist_eq_norm]; exact hg_lip x y).continuous
  have hg_int : ∀ ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)),
      Integrable g (ρ : Measure (EuclideanSpace ℝ (Fin m))) := fun ρ ↦
    Integrable.of_bound hg_cont.aestronglyMeasurable B
      (Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hg_bd w)
  have hne : TauCeti.wassersteinEDist 1 μ₁ μ₂ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (wassersteinEDist_le_of_mem_compactBoxMeasures hρ₁ hρ₂ one_ne_zero)
  have hone : ∀ {f : EuclideanSpace ℝ (Fin m) → ℝ}, LipschitzWith 1 f →
      Integrable f μ₁ → Integrable f μ₂ →
      ∫ w, f w ∂μ₁ - ∫ w, f w ∂μ₂ ≤ (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal :=
    fun {f} hf h1 h2 ↦ by
      have h := ENNReal.toReal_mono hne
        (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf h1 h2)
      rcases le_total 0 (∫ w, f w ∂μ₁ - ∫ w, f w ∂μ₂) with hnn | hnp
      · rwa [ENNReal.toReal_ofReal hnn] at h
      · exact hnp.trans ENNReal.toReal_nonneg
  have hlip : LipschitzWith 1 (fun w ↦ L⁻¹ * g w) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hL)]
    exact (mul_le_mul_of_nonneg_left (hg_lip x y) (inv_nonneg.mpr hL.le)).trans_eq
      (by field_simp [hL.ne'])
  have hpos := hone hlip ((hg_int ρ₁).const_mul L⁻¹) ((hg_int ρ₂).const_mul L⁻¹)
  have hneg := hone hlip.neg ((hg_int ρ₁).const_mul L⁻¹).neg ((hg_int ρ₂).const_mul L⁻¹).neg
  simp only [integral_const_mul, ← mul_sub] at hpos
  simp only [Pi.neg_apply, integral_neg, integral_const_mul] at hneg
  have hneg' : L⁻¹ * -(∫ w, g w ∂μ₁ - ∫ w, g w ∂μ₂) ≤ (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal :=
    by linarith
  have hmul : ∀ u : ℝ, L⁻¹ * u ≤ (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal →
      u ≤ L * (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal := fun u hu ↦ by
    have h := mul_le_mul_of_nonneg_left hu hL.le
    rwa [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at h
  exact abs_le.mpr ⟨by linarith [hmul _ hneg'], hmul _ hpos⟩

private lemma exists_time_margin_of_tsupport_subset_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {φ : ℝ × E → ℝ} (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 0 T ×ˢ univ) :
    ∃ δ₀ > 0, ∀ t w, t ≤ δ₀ ∨ T - δ₀ ≤ t → φ (t, w) = 0 ∧ fderiv ℝ φ (t, w) = 0 := by
  let S : Set ℝ := Prod.fst '' tsupport φ
  rcases S.eq_empty_or_nonempty with hempty | hne
  · refine ⟨T / 2, half_pos hT, fun t w _ ↦ ?_⟩
    have hnot : (t, w) ∉ tsupport φ := fun hp ↦ Set.notMem_empty t (hempty ▸ ⟨(t, w), hp, rfl⟩)
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, fderiv_of_notMem_tsupport ℝ hnot⟩
  · have hS_sub : S ⊆ Ioo 0 T := by rintro t ⟨p, hp, rfl⟩; exact (hφs hp).1
    obtain ⟨a, haS, hamin⟩ := (hφc.image continuous_fst).exists_isMinOn hne continuousOn_id
    obtain ⟨b, hbS, hbmax⟩ := (hφc.image continuous_fst).exists_isMaxOn hne continuousOn_id
    have ha0 : 0 < a := (hS_sub haS).1; have hbT : b < T := (hS_sub hbS).2
    let δ₀ : ℝ := min a (T - b) / 2
    refine ⟨δ₀, half_pos (lt_min ha0 (sub_pos.mpr hbT)), fun t w ht ↦ ?_⟩
    have hnot : (t, w) ∉ tsupport φ := fun hp ↦ by
      have hta : a ≤ t := hamin ⟨(t, w), hp, rfl⟩
      have htb : t ≤ b := hbmax ⟨(t, w), hp, rfl⟩
      have h1 : δ₀ < a := by dsimp [δ₀]; linarith [min_le_left a (T - b)]
      have h2 : b < T - δ₀ := by dsimp [δ₀]; linarith [min_le_right a (T - b)]
      rcases ht with hle | hge <;> linarith
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, fderiv_of_notMem_tsupport ℝ hnot⟩

private lemma norm_sub_sub_fderiv_le_of_lipschitz_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂) (hφd : Differentiable ℝ φ)
    (hlip : ∀ p q, ‖fderiv ℝ φ p - fderiv ℝ φ q‖ ≤ M₂ * ‖p - q‖) (p q : E) :
    ‖φ q - φ p - fderiv ℝ φ p (q - p)‖ ≤ M₂ * ‖q - p‖ ^ 2 := by
  have hseg : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ φ x - fderiv ℝ φ p‖ ≤ M₂ * ‖q - p‖ := by
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    have hsub : (a • p + b • q) - p = b • (q - p) := by
      rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
    refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hM₂)
    rw [hsub, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  simpa [sq, mul_assoc] using (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ ↦ hφd x) hseg (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)

private lemma setIntegral_Ico_nat_mul_piecewise {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) (c : ℕ → ℝ)
    (hf : ∀ j : ℕ, ∀ t ∈ Ico ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h), f t = c j) (K : ℕ) :
    IntegrableOn f (Ico 0 ((K : ℝ) * h)) ∧
      ∫ t in Ico 0 ((K : ℝ) * h), f t = ∑ j ∈ Finset.range K, h * c j := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK0 : (0 : ℝ) ≤ (K : ℝ) * h := mul_nonneg (Nat.cast_nonneg K) hh.le
    have hK1 : (K : ℝ) * h ≤ ((K + 1 : ℕ) : ℝ) * h := by push_cast; linarith
    have hdisj : Disjoint (Ico (0 : ℝ) ((K : ℝ) * h))
        (Ico ((K : ℝ) * h) (((K + 1 : ℕ) : ℝ) * h)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hstep_int : IntegrableOn f (Ico ((K : ℝ) * h) (((K + 1 : ℕ) : ℝ) * h)) :=
      (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun
        (fun t ht ↦ (hf K t ht).symm) measurableSet_Ico
    have hstep_val : ∫ t in Ico ((K : ℝ) * h) (((K + 1 : ℕ) : ℝ) * h), f t = h * c K := by
      rw [setIntegral_congr_fun measurableSet_Ico (fun t ht ↦ hf K t ht), setIntegral_const,
        smul_eq_mul, measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
      push_cast; ring
    rw [← Ico_union_Ico_eq_Ico hK0 hK1, Finset.sum_range_succ]
    exact ⟨ih.1.union hstep_int, by
      rw [setIntegral_union hdisj measurableSet_Ico ih.1 hstep_int, ih.2, hstep_val]⟩

private lemma discrete_telescoping_bound {L : ℕ} {m : Fin L → ℕ} {Mstar T Mv M₁ M₂ δ₀ η δ : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hT : 0 < T) (hMv : 0 ≤ Mv) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hV_bd : ∀ (ℓ : Fin L) (μ : ∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j))))
      (w : EuclideanSpace ℝ (Fin (m ℓ))),
      (∀ j, (μ j : Measure (EuclideanSpace ℝ (Fin (m j)))) {w | vecMaxNorm w ≤ Mstar}ᶜ = 0) →
      vecMaxNorm w ≤ Mstar → ‖V ℓ μ w‖ ≤ Mv)
    {n : Fin L → ℕ} [∀ ℓ, NeZero (n ℓ)] (hη : 0 < η) (hη_small : η < δ₀ / 2)
    {W : ∀ ℓ : Fin L, ℕ → Matrix (Fin (n ℓ)) (Fin (m ℓ)) ℝ}
    (hW_box : ∀ ℓ j i, vecMaxNorm (rowVec (W ℓ j) i) ≤ Mstar)
    (hW_step : ∀ ℓ j i, ‖rowVec (W ℓ (j + 1)) i - rowVec (W ℓ j) i -
      η • V ℓ (fun q ↦ rowEmpiricalProba (W q j)) (rowVec (W ℓ j) i)‖ ≤ η * δ)
    (ℓ : Fin L) {φ : ℝ × EuclideanSpace ℝ (Fin (m ℓ)) → ℝ}
    (hφd : Differentiable ℝ φ) (hφ_M₁ : ∀ p, ‖fderiv ℝ φ p‖ ≤ M₁)
    (hφ_M₂ : ∀ p q, ‖fderiv ℝ φ p - fderiv ℝ φ q‖ ≤ M₂ * ‖p - q‖)
    (hφ_margin : ∀ t w, t ≤ δ₀ ∨ T - δ₀ ≤ t → φ (t, w) = 0 ∧ fderiv ℝ φ (t, w) = 0) :
    |∑ j ∈ Finset.range ⌊T / η⌋₊, η * ∫ w, fderiv ℝ φ ((j : ℝ) * η, w)
        (1, V ℓ (fun q ↦ rowEmpiricalProba (W q j)) w) ∂rowEmpiricalMeasure (W ℓ j)| ≤
      T * (M₂ * (1 + Mv + |δ|) ^ 2 * η + M₁ * |δ|) := by
  let K : ℕ := ⌊T / η⌋₊
  let P : ℕ → Fin (n ℓ) → ℝ × EuclideanSpace ℝ (Fin (m ℓ)) :=
    fun j i ↦ ((j : ℝ) * η, rowVec (W ℓ j) i)
  let Vj : ℕ → EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ)) :=
    fun j w ↦ V ℓ (fun q ↦ rowEmpiricalProba (W q j)) w
  have hKη_le : (K : ℝ) * η ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hT.le hη.le)) hη.le).trans_eq
      (div_mul_cancel₀ T hη.ne')
  have hT_lt : T < ((K : ℝ) + 1) * η := by
    have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (T / η)) hη
    rwa [div_mul_cancel₀ T hη.ne'] at this
  have hδ₀_pos : 0 < δ₀ := by linarith
  have hδ_nn : 0 ≤ δ := nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans (hW_step ℓ 0 ⟨0, NeZero.pos (n ℓ)⟩)) hη
  have hzero : ∑ j ∈ Finset.range K, (n ℓ : ℝ)⁻¹ * ∑ i : Fin (n ℓ),
      (φ (P (j + 1) i) - φ (P j i)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [Finset.sum_range_sub (fun j ↦ φ (P j i)) K]
    dsimp only [P]
    rw [(hφ_margin ((K : ℝ) * η) _ (Or.inr (by linarith))).1, Nat.cast_zero, zero_mul,
      (hφ_margin 0 _ (Or.inl hδ₀_pos.le)).1, sub_self]
  have hterm : ∀ j (i : Fin (n ℓ)),
      |φ (P (j + 1) i) - φ (P j i) - η * fderiv ℝ φ (P j i) (1, Vj j (rowVec (W ℓ j) i))| ≤
      η * (M₂ * (1 + Mv + |δ|) ^ 2 * η + M₁ * |δ|) := fun j i ↦ by
    let p := P j i; let q := P (j + 1) i; let v := Vj j (rowVec (W ℓ j) i)
    have hv_le : ‖v‖ ≤ Mv := hV_bd ℓ _ _
      (fun r ↦ measure_box_compl_eq_zero (rowEmpiricalProba_mem_compactBoxMeasures (hW_box r j)))
      (hW_box ℓ j i)
    have hdw_le : ‖rowVec (W ℓ (j + 1)) i - rowVec (W ℓ j) i‖ ≤ η * (Mv + |δ|) := by
      have h1 := norm_add_le (rowVec (W ℓ (j + 1)) i - rowVec (W ℓ j) i - η • v) (η • v)
      rw [show (rowVec (W ℓ (j + 1)) i - rowVec (W ℓ j) i - η • v) + η • v =
        rowVec (W ℓ (j + 1)) i - rowVec (W ℓ j) i by abel, norm_smul,
        Real.norm_of_nonneg hη.le] at h1
      rw [abs_of_nonneg hδ_nn]; nlinarith [hW_step ℓ j i]
    have hqp_norm : ‖q - p‖ ≤ η * (1 + Mv + |δ|) := by
      have h1 : ‖q.1 - p.1‖ = η := by
        dsimp [p, q, P]
        rw [Nat.cast_add, Nat.cast_one, show ((j : ℝ) + 1) * η - (j : ℝ) * η = η by ring,
          abs_of_nonneg hη.le]
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, h1]
      exact max_le (by nlinarith [abs_nonneg δ]) (by linarith)
    have htay : ‖φ q - φ p - fderiv ℝ φ p (q - p)‖ ≤ M₂ * (1 + Mv + |δ|) ^ 2 * η ^ 2 := by
      have hsq : ‖q - p‖ ^ 2 ≤ (η * (1 + Mv + |δ|)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hqp_norm 2
      nlinarith [norm_sub_sub_fderiv_le_of_lipschitz_fderiv hM₂ hφd hφ_M₂ p q]
    have hlin : ‖fderiv ℝ φ p (q - p) - η * fderiv ℝ φ p (1, v)‖ ≤ M₁ * η * |δ| := by
      rw [show η * fderiv ℝ φ p (1, v) = fderiv ℝ φ p (η • (1, v)) by rw [map_smul, smul_eq_mul],
        ← map_sub]
      have hfst : ((q - p) - η • (1, v)).1 = 0 := by dsimp [p, q, P]; push_cast; ring
      have hdiff_norm : ‖(q - p) - η • (1, v)‖ ≤ η * |δ| := by
        rw [Prod.norm_def, hfst, norm_zero, max_eq_right (norm_nonneg _), abs_of_nonneg hδ_nn]
        exact hW_step ℓ j i
      linarith [((fderiv ℝ φ p).le_opNorm _).trans (mul_le_mul (hφ_M₁ p) hdiff_norm
        (norm_nonneg _) hM₁)]
    have htri : |φ q - φ p - η * fderiv ℝ φ p (1, v)| ≤
        ‖φ q - φ p - fderiv ℝ φ p (q - p)‖ + ‖fderiv ℝ φ p (q - p) - η * fderiv ℝ φ p (1, v)‖ := by
      rw [← Real.norm_eq_abs, show φ q - φ p - η * fderiv ℝ φ p (1, v) =
        (φ q - φ p - fderiv ℝ φ p (q - p)) + (fderiv ℝ φ p (q - p) - η * fderiv ℝ φ p (1, v)) by
        ring]
      exact norm_add_le _ _
    linarith
  have hdiff_eq : ∑ j ∈ Finset.range K, η * ∫ w, fderiv ℝ φ ((j : ℝ) * η, w) (1, Vj j w)
        ∂rowEmpiricalMeasure (W ℓ j) =
      -(∑ j ∈ Finset.range K, (n ℓ : ℝ)⁻¹ * ∑ i : Fin (n ℓ),
        (φ (P (j + 1) i) - φ (P j i) - η * fderiv ℝ φ (P j i) (1, Vj j (rowVec (W ℓ j) i)))) := by
    have hsum := Finset.sum_congr (s₁ := Finset.range K) rfl fun j _ ↦ show
        (n ℓ : ℝ)⁻¹ * ∑ i : Fin (n ℓ),
          (φ (P (j + 1) i) - φ (P j i) - η * fderiv ℝ φ (P j i) (1, Vj j (rowVec (W ℓ j) i))) =
        ((n ℓ : ℝ)⁻¹ * ∑ i : Fin (n ℓ), (φ (P (j + 1) i) - φ (P j i))) -
          η * ∫ w, fderiv ℝ φ ((j : ℝ) * η, w) (1, Vj j w) ∂rowEmpiricalMeasure (W ℓ j) by
      rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, integral_rowEmpiricalMeasure]; ring
    rw [hsum, Finset.sum_sub_distrib, hzero, zero_sub, neg_neg]
  change |∑ j ∈ Finset.range K, _| ≤ _; rw [hdiff_eq, abs_neg]
  have hn_pos : (0 : ℝ) < (n ℓ : ℝ) := Nat.cast_pos.mpr (NeZero.pos (n ℓ))
  calc |∑ j ∈ Finset.range K, (n ℓ : ℝ)⁻¹ * ∑ i : Fin (n ℓ), _|
      ≤ ∑ j ∈ Finset.range K, |(n ℓ : ℝ)⁻¹ * ∑ i : Fin (n ℓ), _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range K, η * (M₂ * (1 + Mv + |δ|) ^ 2 * η + M₁ * |δ|) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          have havg : |∑ i : Fin (n ℓ), _| ≤
              (n ℓ : ℝ) * (η * (M₂ * (1 + Mv + |δ|) ^ 2 * η + M₁ * |δ|)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun i _ ↦ hterm j i).trans_eq (by simp))
          exact (mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hn_pos.le)).trans_eq
            (by field_simp [hn_pos.ne'])
    _ = ((K : ℝ) * η) * (M₂ * (1 + Mv + |δ|) ^ 2 * η + M₁ * |δ|) := by simp [mul_assoc]
    _ ≤ T * (M₂ * (1 + Mv + |δ|) ^ 2 * η + M₁ * |δ|) :=
        mul_le_mul_of_nonneg_right hKη_le (by positivity)

/-! ### Main limit-identification theorem (`thm:mf`) -/

/-- Limit identification for coupled particle systems (`thm:mf`, `main.tex:1137-1157`): if
discrete-time trajectories remain in `[-Mstar, Mstar]^{m ℓ}`, satisfy approximate Euler updates
with step size `η k → 0` and drift discrepancy `δ k → 0` against a `VelocityFieldRegularity`
field `V`, and their piecewise-constant empirical measures converge uniformly in `W₁` on `[0, T]`
to a continuous curve `μ`, then the time-clamped curve solves `TauCeti.IsContinuityEquation` with
`clampedVelocity Mstar V`. -/
theorem isContinuityEquation_of_particle_limit {L : ℕ} {m : Fin L → ℕ} {Mstar Lv T : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V) (hT : 0 ≤ T)
    {n : ℕ → Fin L → ℕ} [∀ k ℓ, NeZero (n k ℓ)]
    {η δ : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_zero : Tendsto η atTop (𝓝 0))
    (hδ_zero : Tendsto δ atTop (𝓝 0))
    {W : ∀ k (ℓ : Fin L), ℕ → Matrix (Fin (n k ℓ)) (Fin (m ℓ)) ℝ}
    (hW_box : ∀ k ℓ j i, vecMaxNorm (rowVec (W k ℓ j) i) ≤ Mstar)
    (hW_step : ∀ k ℓ j i, ‖rowVec (W k ℓ (j + 1)) i - rowVec (W k ℓ j) i -
      η k • V ℓ (fun q ↦ rowEmpiricalProba (W k q j)) (rowVec (W k ℓ j) i)‖ ≤ η k * δ k)
    {μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T))
    (hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar)
    (hμ_unif : ∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
      (TauCeti.wassersteinEDist 1 (rowEmpiricalMeasureInterp (W k ℓ) (η k) t)
        (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal < ε) :
    ∀ ℓ : Fin L, TauCeti.IsContinuityEquation
      (fun t ↦ (μ ℓ (clampTime T t) : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      (fun t w ↦ clampedVelocity Mstar V ℓ (fun j ↦ μ j (clampTime T t)) w) 0 T := by
  obtain ⟨Mv, hMv, hV_bd⟩ := norm_velocity_le_of_velocityFieldRegularity hV
  intro ℓ
  let v_c : ℝ → EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ)) :=
    fun t w ↦ clampedVelocity Mstar V ℓ (fun j ↦ μ j (clampTime T t)) w
  have hv_cont : Continuous (uncurry v_c) := continuous_clampedVelocity hV hT hμ_cont hμ_supp ℓ
  have hv_bd : ∀ t w, ‖v_c t w‖ ≤ Mv := fun t w ↦
    hV_bd ℓ _ _ (fun j ↦ measure_box_compl_eq_zero (hμ_supp j _ (clampTime_mem_Icc hT t)))
      (vecMaxNorm_clampBox_le hV.Mstar_nonneg w)
  have hv_lip : ∀ t w₁ w₂, ‖v_c t w₁ - v_c t w₂‖ ≤ Lv * ‖w₁ - w₂‖ := fun t w₁ w₂ ↦
    (hV.lipschitz_space ℓ _ _ _
      (fun j ↦ measure_box_compl_eq_zero (hμ_supp j _ (clampTime_mem_Icc hT t)))
      (vecMaxNorm_clampBox_le hV.Mstar_nonneg w₁)
      (vecMaxNorm_clampBox_le hV.Mstar_nonneg w₂)).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using
        (lipschitzWith_one_clampBox (m ℓ) Mstar).dist_le_mul w₁ w₂) hV.Lv_nonneg)
  refine
    { measurable := measurable_toMeasure_of_continuous (continuous_clampTime_comp hT (hμ_cont ℓ))
      measurable_velocity := hv_cont.measurable
      lintegral_measure_univ_lt_top := by simp [Real.volume_Ioo]
      lintegral_lintegral_enorm_lt_top := by
        have hle : ∫⁻ t in Ioo 0 T, ∫⁻ w, ‖v_c t w‖ₑ ∂(μ ℓ (clampTime T t) : Measure _) ≤
            ∫⁻ _t in Ioo 0 T, ENNReal.ofReal Mv := by
          refine setLIntegral_mono' measurableSet_Ioo fun t _ ↦
            (lintegral_mono (g := fun _ ↦ ENNReal.ofReal Mv) fun w ↦ ?_).trans_eq (by simp)
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hv_bd t w)
        exact hle.trans_lt (by simp [Real.volume_Ioo, ENNReal.mul_lt_top])
      integral_integral_fderiv_eq_zero := ?_ }
  intro φ hφ hφc hφs
  rcases hT.eq_or_lt with rfl | hTpos
  · simp
  obtain ⟨δ₀, hδ₀, hφ_margin⟩ := exists_time_margin_of_tsupport_subset_Ioo hTpos hφc hφs
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hDφ_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hDφ_diff : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by simp)
  obtain ⟨M₁, hM₁, hφ_M₁⟩ := exists_norm_le_of_hasCompactSupport (hφc.fderiv ℝ) hDφ_cont
  obtain ⟨M₂, hM₂, hφ_M₂_bd⟩ := exists_norm_le_of_hasCompactSupport ((hφc.fderiv ℝ).fderiv ℝ)
    (hDφ_diff.continuous_fderiv one_ne_zero)
  have hφ_M₂ : ∀ p q, ‖fderiv ℝ φ p - fderiv ℝ φ q‖ ≤ M₂ * ‖p - q‖ := fun p q ↦ by
    simpa [norm_sub_rev] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hDφ_diff.differentiable one_ne_zero x) (fun x _ ↦ hφ_M₂_bd x) trivial trivial
  let G : ℝ → ℝ := fun t ↦ ∫ w, fderiv ℝ φ (t, w) (1, v_c t w) ∂(μ ℓ (clampTime T t) : Measure _)
  have hG_bd : ∀ t w, |fderiv ℝ φ (t, w) (1, v_c t w)| ≤ M₁ * (1 + Mv) := fun t w ↦ by
    rw [← Real.norm_eq_abs]
    have hv1 : ‖((1 : ℝ), v_c t w)‖ ≤ 1 + Mv := by
      rw [Prod.norm_def, norm_one]; exact max_le (by linarith) (by linarith [hv_bd t w])
    exact ((fderiv ℝ φ (t, w)).le_opNorm _).trans (mul_le_mul (hφ_M₁ _) hv1 (norm_nonneg _) hM₁)
  have hG_cont : Continuous G := continuous_integral_clamped (M₂ * (1 + Mv)) (M₁ * Lv) hT hμ_cont
    hμ_supp ℓ
    (fun t ↦ Continuous.clm_apply (hDφ_cont.comp (continuous_const.prodMk continuous_id))
      (continuous_const.prodMk (hv_cont.comp (continuous_const.prodMk continuous_id))))
    hG_bd fun t t₀ w ↦ by
      have hsub := abs_fderiv_prod_sub_le hM₂ hMv hφ_M₁ hφ_M₂ (s := t) (t := t₀) (w₁ := w)
        (w₂ := w) (v₂ := v_c t₀ w) (hv_bd t w)
      rw [sub_self, norm_zero, max_eq_left (abs_nonneg _)] at hsub
      have hv_diff : ‖v_c t w - v_c t₀ w‖ ≤ Lv * ∑ j : Fin L, (TauCeti.wassersteinEDist 1
          (μ j (clampTime T t) : Measure (EuclideanSpace ℝ (Fin (m j))))
          (μ j (clampTime T t₀) : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal :=
        hV.lipschitz_measure ℓ _ _ _
          (fun j ↦ measure_box_compl_eq_zero (hμ_supp j _ (clampTime_mem_Icc hT t)))
          (fun j ↦ measure_box_compl_eq_zero (hμ_supp j _ (clampTime_mem_Icc hT t₀)))
          (vecMaxNorm_clampBox_le hV.Mstar_nonneg w)
      linarith [mul_le_mul_of_nonneg_left hv_diff hM₁]
  have hG_int : IntegrableOn G (Ico 0 T) :=
    hG_cont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  rw [zero_add]
  have hLv : 0 ≤ Lv := hV.Lv_nonneg
  let Lg : ℝ := M₂ * (1 + Mv) + M₁ * Lv + 1; have hLg : 0 < Lg := by positivity
  let Cw : ℝ := M₁ * Lv * (L : ℝ) + Lg; have hCw : 0 < Cw := by positivity
  let εw : ℝ := ε / (3 * T * Cw); have hεw : 0 < εw := by positivity
  choose Nw hNw using fun q : Fin L ↦ hμ_unif q εw hεw
  have hev_η₂ : ∀ᶠ k in atTop, T * (M₂ * (1 + Mv) * η k) < ε / 3 :=
    (by simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hη_zero)) :
      Tendsto (fun k ↦ T * (M₂ * (1 + Mv) * η k)) atTop (𝓝 0)).eventually
        (gt_mem_nhds (by linarith))
  have hev_disc : ∀ᶠ k in atTop, T * (M₂ * (1 + Mv + |δ k|) ^ 2 * η k + M₁ * |δ k|) < ε / 3 := by
    have hδa : Tendsto (fun k ↦ |δ k|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero] using
        continuous_abs.continuousAt.tendsto.comp hδ_zero
    have hsq : Tendsto (fun k ↦ M₂ * (1 + Mv + |δ k|) ^ 2 * η k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.add hδa).pow 2)).mul hη_zero
    exact (by simpa using tendsto_const_nhds.mul (hsq.add (tendsto_const_nhds.mul hδa)) :
      Tendsto (fun k ↦ T * (M₂ * (1 + Mv + |δ k|) ^ 2 * η k + M₁ * |δ k|)) atTop (𝓝 0)).eventually
        (gt_mem_nhds (by linarith))
  obtain ⟨k, hk_unif, hk_η₁, hk_η₂, hk_disc⟩ :=
    ((Filter.eventually_ge_atTop (Finset.univ.sup Nw)).and
      ((hη_zero.eventually (gt_mem_nhds (half_pos hδ₀))).and (hev_η₂.and hev_disc))).exists
  let K : ℕ := ⌊T / η k⌋₊
  have hKη_le : (K : ℝ) * η k ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hTpos.le (hη_pos k).le))
      (hη_pos k).le).trans_eq (div_mul_cancel₀ T (hη_pos k).ne')
  have hT_lt : T < ((K : ℝ) + 1) * η k := by
    have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (T / η k)) (hη_pos k)
    rwa [div_mul_cancel₀ T (hη_pos k).ne'] at this
  have hI_eq : ∫ t in Ioo 0 T, G t = ∫ t in Ico 0 ((K : ℝ) * η k), G t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]
    have hK0 : (0 : ℝ) ≤ (K : ℝ) * η k := mul_nonneg (Nat.cast_nonneg K) (hη_pos k).le
    have hdisj : Disjoint (Ico (0 : ℝ) ((K : ℝ) * η k)) (Ico ((K : ℝ) * η k) T) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    rw [← Ico_union_Ico_eq_Ico hK0 hKη_le, setIntegral_union hdisj measurableSet_Ico
      (hG_int.mono_set (Ico_subset_Ico_right hKη_le))
      (hG_int.mono_set (Ico_subset_Ico_left hK0))]
    have htail : ∫ t in Ico ((K : ℝ) * η k) T, G t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        have hfd0 : ∀ w, fderiv ℝ φ (t, w) = 0 := fun w ↦
          (hφ_margin t w (Or.inr (by linarith [ht.1]))).2
        simp [G, hfd0]
    rw [htail, add_zero]
  let F : ℝ → ℝ := fun t ↦ ∫ w, fderiv ℝ φ ((⌊t / η k⌋₊ : ℝ) * η k, w)
    (1, V ℓ (fun q ↦ rowEmpiricalProbaInterp (W k q) (η k) t) w)
    ∂rowEmpiricalMeasureInterp (W k ℓ) (η k) t
  let cF : ℕ → ℝ := fun j ↦ ∫ w, fderiv ℝ φ ((j : ℝ) * η k, w)
    (1, V ℓ (fun q ↦ rowEmpiricalProba (W k q j)) w) ∂rowEmpiricalMeasure (W k ℓ j)
  obtain ⟨hF_int, hF_eq⟩ := setIntegral_Ico_nat_mul_piecewise (hη_pos k) F cF (fun j t ht ↦ by
    have hfl : ⌊t / η k⌋₊ = j := (Nat.floor_eq_iff (div_nonneg
      ((mul_nonneg (Nat.cast_nonneg j) (hη_pos k).le).trans ht.1) (hη_pos k).le)).mpr
      ⟨(le_div_iff₀ (hη_pos k)).mpr ht.1,
        (div_lt_iff₀ (hη_pos k)).mpr (by simpa [Nat.cast_add, Nat.cast_one] using ht.2)⟩
    simp [F, cF, hfl, rowEmpiricalProbaInterp_def, rowEmpiricalMeasureInterp_def]) K
  have hdisc := discrete_telescoping_bound hTpos hMv hM₁ hM₂ hV_bd (hη_pos k) hk_η₁
    (hW_box k) (hW_step k) ℓ hφd hφ_M₁ hφ_M₂ hφ_margin
  have hpt_diff : ∀ t ∈ Ico 0 ((K : ℝ) * η k),
      |G t - F t| ≤ M₂ * (1 + Mv) * η k + Cw * εw := fun t ht ↦ by
    have htIcc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le.trans hKη_le⟩
    let s : ℝ := (⌊t / η k⌋₊ : ℝ) * η k
    have hts : |s - t| ≤ η k := by
      have hs1 : s ≤ t := (mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg ht.1 (hη_pos k).le)) (hη_pos k).le).trans_eq
        (div_mul_cancel₀ t (hη_pos k).ne')
      have hs2 : t < s + η k := by
        have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / η k)) (hη_pos k)
        rw [div_mul_cancel₀ t (hη_pos k).ne', add_mul, one_mul] at this; exact this
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let νk : ∀ q : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m q))) :=
      fun q ↦ rowEmpiricalProbaInterp (W k q) (η k) t
    have hνk_supp : ∀ q, νk q ∈ compactBoxMeasures (m q) Mstar := fun q ↦
      rowEmpiricalProba_mem_compactBoxMeasures (hW_box k q ⌊t / η k⌋₊)
    have hW1_lt : ∀ q, (TauCeti.wassersteinEDist 1
        (νk q : Measure (EuclideanSpace ℝ (Fin (m q))))
        (μ q t : Measure (EuclideanSpace ℝ (Fin (m q))))).toReal < εw := fun q ↦ by
      simpa [νk] using hNw q k ((Finset.le_sup (f := Nw) (Finset.mem_univ q)).trans hk_unif)
        t htIcc
    let H₁ : ℝ := ∫ w, fderiv ℝ φ (t, w) (1, V ℓ νk w) ∂(νk ℓ : Measure _)
    let H₂ : ℝ := ∫ w, fderiv ℝ φ (t, w) (1, v_c t w) ∂(νk ℓ : Measure _)
    have hF_H₁ : |F t - H₁| ≤ M₂ * (1 + Mv) * η k := by
      change |∫ w, fderiv ℝ φ (s, w) (1, V ℓ νk w) ∂rowEmpiricalMeasure (W k ℓ ⌊t / η k⌋₊) -
        ∫ w, fderiv ℝ φ (t, w) (1, V ℓ νk w) ∂rowEmpiricalMeasure (W k ℓ ⌊t / η k⌋₊)| ≤ _
      refine abs_integral_sub_rowEmpiricalMeasure_le (W k ℓ ⌊t / η k⌋₊) fun i ↦ ?_
      let wi := rowVec (W k ℓ ⌊t / η k⌋₊) i
      have hsub := abs_fderiv_prod_sub_le hM₂ hMv hφ_M₁ hφ_M₂ (s := s) (t := t)
        (w₁ := wi) (w₂ := wi) (v₂ := V ℓ νk wi)
        (hV_bd ℓ νk wi (fun q ↦ measure_box_compl_eq_zero (hνk_supp q)) (hW_box k ℓ ⌊t / η k⌋₊ i))
      rw [sub_self, sub_self, norm_zero, mul_zero, add_zero,
        max_eq_left (abs_nonneg _)] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left hts (by positivity))
    have hH₁_H₂ : |H₁ - H₂| ≤ M₁ * Lv * (L : ℝ) * εw := by
      change |∫ w, fderiv ℝ φ (t, w) (1, V ℓ νk w) ∂rowEmpiricalMeasure (W k ℓ ⌊t / η k⌋₊) -
        ∫ w, fderiv ℝ φ (t, w) (1, v_c t w) ∂rowEmpiricalMeasure (W k ℓ ⌊t / η k⌋₊)| ≤ _
      refine abs_integral_sub_rowEmpiricalMeasure_le (W k ℓ ⌊t / η k⌋₊) fun i ↦ ?_
      let wi := rowVec (W k ℓ ⌊t / η k⌋₊) i
      have hsub := abs_fderiv_prod_sub_le hM₂ hMv hφ_M₁ hφ_M₂ (s := t) (t := t)
        (w₁ := wi) (w₂ := wi) (v₂ := v_c t wi)
        (hV_bd ℓ νk wi (fun q ↦ measure_box_compl_eq_zero (hνk_supp q)) (hW_box k ℓ ⌊t / η k⌋₊ i))
      rw [sub_self, sub_self, abs_zero, norm_zero, max_self, mul_zero, zero_add] at hsub
      have hvc_eq : v_c t wi = V ℓ (fun q ↦ μ q t) wi := by
        simp only [v_c, clampTime_eq_self htIcc]
        exact clampedVelocity_eq_of_vecMaxNorm_le (hW_box k ℓ ⌊t / η k⌋₊ i)
      have hv_diff : ‖V ℓ νk wi - v_c t wi‖ ≤ Lv * ((L : ℝ) * εw) := by
        rw [hvc_eq]
        exact (hV.lipschitz_measure ℓ νk (fun q ↦ μ q t) wi
          (fun q ↦ measure_box_compl_eq_zero (hνk_supp q))
          (fun q ↦ measure_box_compl_eq_zero (hμ_supp q t htIcc)) (hW_box k ℓ ⌊t / η k⌋₊ i)).trans
          (mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun q _ ↦ (hW1_lt q).le).trans_eq (by simp)) hV.Lv_nonneg)
      linarith [hsub.trans (mul_le_mul_of_nonneg_left hv_diff hM₁)]
    have hH₂_G : |H₂ - G t| ≤ Lg * εw := by
      have hg_lip : ∀ w₁ w₂, |fderiv ℝ φ (t, w₁) (1, v_c t w₁) -
          fderiv ℝ φ (t, w₂) (1, v_c t w₂)| ≤ Lg * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
        have hsub := abs_fderiv_prod_sub_le hM₂ hMv hφ_M₁ hφ_M₂ (s := t) (t := t)
          (w₁ := w₁) (w₂ := w₂) (v₂ := v_c t w₂) (hv_bd t w₁)
        rw [sub_self, abs_zero, max_eq_right (norm_nonneg _)] at hsub
        have hnn : 0 ≤ ‖w₁ - w₂‖ := norm_nonneg _
        dsimp [Lg]; nlinarith [mul_le_mul_of_nonneg_left (hv_lip t w₁ w₂) hM₁]
      rw [show G t = ∫ w, fderiv ℝ φ (t, w) (1, v_c t w) ∂(μ ℓ t : Measure _) by
        simp [G, clampTime_eq_self htIcc]]
      exact (abs_integral_sub_integral_le_of_lipschitz hLg (hνk_supp ℓ) (hμ_supp ℓ t htIcc)
        hg_lip (hG_bd t)).trans (mul_le_mul_of_nonneg_left (hW1_lt ℓ).le hLg.le)
    have htri : |G t - F t| ≤ |F t - H₁| + |H₁ - H₂| + |H₂ - G t| := by
      rw [abs_sub_comm (G t) (F t), show F t - G t = (F t - H₁) + (H₁ - H₂) + (H₂ - G t) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp [Cw]; linarith
  let Sdisc : ℝ := ∑ j ∈ Finset.range K, η k * cF j
  have hint_diff : |(∫ t in Ioo 0 T, G t) - Sdisc| ≤ T * (M₂ * (1 + Mv) * η k + Cw * εw) := by
    rw [hI_eq, show Sdisc = ∫ t in Ico 0 ((K : ℝ) * η k), F t from hF_eq.symm,
      ← integral_sub (hG_int.mono_set (Ico_subset_Ico_right hKη_le)) hF_int]
    refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on
      ((hG_int.mono_set (Ico_subset_Ico_right hKη_le)).sub hF_int).abs
      (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico hpt_diff).trans ?_)
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg K) (hη_pos k).le)]
    have hη_nn : 0 ≤ η k := (hη_pos k).le
    exact mul_le_mul_of_nonneg_right hKη_le (by positivity)
  have hCw_εw : T * (Cw * εw) = ε / 3 := by dsimp [εw]; field_simp [hTpos.ne', hCw.ne']
  have htri_final := abs_add_le ((∫ t in Ioo 0 T, G t) - Sdisc) Sdisc
  rw [sub_add_cancel] at htri_final
  change |∫ t in Ioo 0 T, G t| ≤ ε
  change |Sdisc| ≤ _ at hdisc
  linarith

/-- Corollary of `isContinuityEquation_of_particle_limit` when `μ` is already time-clamped
(`μ ℓ t = μ ℓ (clampTime T t)`). -/
theorem isContinuityEquation_of_particle_limit_of_clamp {L : ℕ} {m : Fin L → ℕ} {Mstar Lv T : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V) (hT : 0 ≤ T)
    {n : ℕ → Fin L → ℕ} [∀ k ℓ, NeZero (n k ℓ)]
    {η δ : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_zero : Tendsto η atTop (𝓝 0))
    (hδ_zero : Tendsto δ atTop (𝓝 0))
    {W : ∀ k (ℓ : Fin L), ℕ → Matrix (Fin (n k ℓ)) (Fin (m ℓ)) ℝ}
    (hW_box : ∀ k ℓ j i, vecMaxNorm (rowVec (W k ℓ j) i) ≤ Mstar)
    (hW_step : ∀ k ℓ j i, ‖rowVec (W k ℓ (j + 1)) i - rowVec (W k ℓ j) i -
      η k • V ℓ (fun q ↦ rowEmpiricalProba (W k q j)) (rowVec (W k ℓ j) i)‖ ≤ η k * δ k)
    {μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ_clamp : ∀ ℓ t, μ ℓ t = μ ℓ (clampTime T t))
    (hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T))
    (hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar)
    (hμ_unif : ∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
      (TauCeti.wassersteinEDist 1 (rowEmpiricalMeasureInterp (W k ℓ) (η k) t)
        (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal < ε) :
    ∀ ℓ : Fin L, TauCeti.IsContinuityEquation
      (fun t ↦ (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      (fun t w ↦ clampedVelocity Mstar V ℓ (fun j ↦ μ j t) w) 0 T := fun ℓ ↦ by
  simpa only [← hμ_clamp] using isContinuityEquation_of_particle_limit hV hT hη_pos hη_zero
    hδ_zero hW_box hW_step hμ_cont hμ_supp hμ_unif ℓ

/-! ### Weak differential equation (`thm:mf`, `main.tex:1089-1092`) -/

/-- Weak differential equation (`thm:mf`, `main.tex:1089-1092`): along a continuous curve of
probability measures supported in `compactBoxMeasures` solving the continuity equation with
`clampedVelocity Mstar V`, for every `φ ∈ C_c^1(ℝ^{m ℓ})` and `t ∈ (0, T)`,
`d/dt ∫ φ(w) dμ^{(ℓ)}(t, w) = ∫ Dφ(w)(V^{(ℓ)}(μ(t), w)) dμ^{(ℓ)}(t, w)`. -/
theorem hasDerivAt_integral_of_isContinuityEquation_velocity {L : ℕ} {m : Fin L → ℕ}
    {Mstar Lv T : ℝ}
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V) (hT : 0 ≤ T)
    {μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T))
    (hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar)
    (hce : ∀ ℓ, TauCeti.IsContinuityEquation
      (fun t ↦ (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      (fun t w ↦ clampedVelocity Mstar V ℓ (fun j ↦ μ j (clampTime T t)) w) 0 T)
    (ℓ : Fin L) {φ : EuclideanSpace ℝ (Fin (m ℓ)) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ ∫ w, φ w ∂(μ ℓ s : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      (∫ w, fderiv ℝ φ w (V ℓ (fun j ↦ μ j t) w) ∂(μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
      t := by
  obtain ⟨M, _, hφM⟩ := exists_norm_le_of_hasCompactSupport hφc hφ.continuous
  obtain ⟨M', hM', hDφ⟩ := exists_norm_le_of_hasCompactSupport (hφc.fderiv ℝ)
    (hφ.continuous_fderiv one_ne_zero)
  obtain ⟨Mv, _, hV_bd⟩ := norm_velocity_le_of_velocityFieldRegularity hV
  let v_c : ℝ → EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ)) :=
    fun r w ↦ clampedVelocity Mstar V ℓ (fun j ↦ μ j (clampTime T r)) w
  have hv_cont := continuous_clampedVelocity hV hT hμ_cont hμ_supp ℓ
  let u : ℝ × EuclideanSpace ℝ (Fin (m ℓ)) → ℝ := fun q ↦ φ q.2
  have hfd_u : ∀ q, fderiv ℝ u q = (fderiv ℝ φ q.2).comp (ContinuousLinearMap.snd ℝ ℝ _) :=
    fun q ↦ ((hφ.differentiable one_ne_zero q.2).hasFDerivAt.comp q hasFDerivAt_snd).fderiv
  have hsnd_norm : ‖ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (m ℓ)))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simp [Prod.norm_def]
  have hDu : ∀ q, ‖fderiv ℝ u q‖ ≤ M' := fun q ↦ by
    rw [hfd_u q]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hsnd_norm (norm_nonneg _)).trans (by simpa using hDφ q.2))
  let g : ℝ → ℝ := fun r ↦ ∫ w, fderiv ℝ φ w (v_c r w) ∂(μ ℓ (clampTime T r) : Measure _)
  have hg_cont : Continuous g := continuous_integral_clamped 0 (M' * Lv) hT hμ_cont hμ_supp ℓ
    (fun r ↦ Continuous.clm_apply (hφ.continuous_fderiv one_ne_zero)
      (hv_cont.comp (continuous_const.prodMk continuous_id)))
    (fun r w ↦ by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ φ w).le_opNorm _).trans (mul_le_mul (hDφ w)
        (hV_bd ℓ _ _ (fun j ↦ measure_box_compl_eq_zero (hμ_supp j _ (clampTime_mem_Icc hT r)))
          (vecMaxNorm_clampBox_le hV.Mstar_nonneg w)) (norm_nonneg _) hM'))
    (fun r r₀ w ↦ by
      rw [← map_sub, ← Real.norm_eq_abs]
      have hv_diff : ‖v_c r w - v_c r₀ w‖ ≤ Lv * ∑ j : Fin L, (TauCeti.wassersteinEDist 1
          (μ j (clampTime T r) : Measure (EuclideanSpace ℝ (Fin (m j))))
          (μ j (clampTime T r₀) : Measure (EuclideanSpace ℝ (Fin (m j))))).toReal :=
        hV.lipschitz_measure ℓ _ _ _
          (fun j ↦ measure_box_compl_eq_zero (hμ_supp j _ (clampTime_mem_Icc hT r)))
          (fun j ↦ measure_box_compl_eq_zero (hμ_supp j _ (clampTime_mem_Icc hT r₀)))
          (vecMaxNorm_clampBox_le hV.Mstar_nonneg w)
      have hmul := ((fderiv ℝ φ w).le_opNorm _).trans
        (mul_le_mul (hDφ w) hv_diff (norm_nonneg _) hM')
      nlinarith [abs_nonneg (r - r₀)])
  have hbase : HasDerivAt (fun s ↦ (∫ w, φ w ∂(μ ℓ 0 : Measure _)) + ∫ r in (0 : ℝ)..s, g r)
      (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).const_add _
  have hev : (fun s ↦ ∫ w, φ w ∂(μ ℓ s : Measure _)) =ᶠ[𝓝 t]
      fun s ↦ (∫ w, φ w ∂(μ ℓ 0 : Measure _)) + ∫ r in (0 : ℝ)..s, g r :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 T, isOpen_Ioo.mem_nhds ht, fun s hs ↦ by
      have hsub := (hce ℓ).intervalIntegral_integral_fderiv_eq_sub (u := u)
        (ν := fun r ↦ (μ ℓ r).toFiniteMeasure)
        (ProbabilityMeasure.toFiniteMeasure_continuous.comp_continuousOn (hμ_cont ℓ))
        (hφ.comp contDiff_snd) (fun q ↦ hφM q.2) hDu (left_mem_Icc.mpr hT) (Ioo_subset_Icc_self hs)
      simp only [hfd_u, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at hsub
      have hint_eq : ∫ r in (0 : ℝ)..s, ∫ w, fderiv ℝ φ w (v_c r w) ∂(μ ℓ r : Measure _) =
          ∫ r in (0 : ℝ)..s, g r :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hs.1.le] at hr
          simp [g, clampTime_eq_self ⟨hr.1, hr.2.trans hs.2.le⟩]
      change ∫ w, φ w ∂(μ ℓ s : Measure _) = _
      dsimp [u] at hsub; rw [hint_eq] at hsub; linarith⟩
  have hgt : g t = ∫ w, fderiv ℝ φ w (V ℓ (fun j ↦ μ j t) w) ∂(μ ℓ t : Measure _) := by
    have htIcc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    simp only [g, v_c, clampTime_eq_self htIcc]
    exact integral_congr_ae <| (ae_mem_boxSet_of_mem_compactBoxMeasures
      (hμ_supp ℓ t htIcc)).mono fun w hw ↦ by
        dsimp only; rw [clampedVelocity_eq_of_vecMaxNorm_le (mem_boxSet_iff.mp hw)]
  simpa [hgt] using hbase.congr_of_eventuallyEq hev

end Papers.arxiv_2509_00133
