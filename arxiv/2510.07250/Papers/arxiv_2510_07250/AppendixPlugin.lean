module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Inefficiency of the Plug-In Reduction Approach (`arXiv:2510.07250`, Appendix B)

Formalizes Appendix B (`\label{sec:plug_in_approach}`, and
`\label{lem:plugin-bad}`) of Lou, Bresler, and Pananjady (`arXiv:2510.07250`). For the
quadratic link $f(\theta) = \theta^2$ on $\Theta = [-1, 1]$, the plug-in kernel
$\widetilde{\mathsf{K}}_{\mathsf{plugin}}(x) = \mathcal{N}(x^2/\tau^2, 1)$ incurs total variation
deficiency at least $\frac{(\sqrt{2} - 1) e^{-3/2}}{2\pi} \min\{1, \tau^{-2}\}$ against the
target $\mathcal{N}(\theta^2/\tau^2, 1)$, forcing $\tau^2 \gtrsim \varepsilon^{-1}$ to achieve
$\varepsilon$-TV deficiency.

## Main declarations

- `measurable_gaussianReal_quad`, `pluginQuadKernel`, `pluginQuadKernel_apply`,
  `instIsMarkovKernelPluginQuadKernel`: the plug-in Markov kernel
  $x \mapsto \mathcal{N}(x^2 / \tau^2, 1)$.
- `gaussianSourceMeasure_one_eq`: identification of `gaussianSourceMeasure 1 θ` with
  `ProbabilityTheory.gaussianReal θ 1`.
- `gaussianReal_zero_one_real_Iic_zero`, `gaussianReal_one_real_Iic_zero`,
  `pluginQuadKernel_real_Iic_zero`, `pluginQuadKernel_bind_real_Iic_zero`: half-line
  probabilities via Gaussian symmetry and interval integrals.
- `lem_plugin_bad_at_zero`, `bddAbove_pluginQuad_tvDist`, `pluginQuad_tvDist_sSup_le_one`,
  `lem_plugin_bad`, `pluginQuad_tau_sq_ge_of_one_lt`, `pluginQuad_tau_sq_ge`: the TV lower bound
  at $\theta = 0$, uniform `sSup` lower and upper bounds, and the $\tau^2 \gtrsim \varepsilon^{-1}$
  corollaries.

## Source correspondence

- `appendix.tex` (`\label{sec:plug_in_approach}`, lines 68–122).

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_07250

/-- Measurability of $x \mapsto \mathcal{N}(x^2 / \tau^2, 1)$ as a `ℝ → Measure ℝ` map. -/
theorem measurable_gaussianReal_quad (τ : ℝ) :
    Measurable (fun x : ℝ ↦ ProbabilityTheory.gaussianReal (x ^ 2 / τ ^ 2) 1) := by
  change Measurable (Function.uncurry ProbabilityTheory.gaussianReal ∘
    fun x : ℝ ↦ (x ^ 2 / τ ^ 2, (1 : ℝ≥0)))
  exact ProbabilityTheory.measurable_gaussianReal.comp
    (((measurable_id.pow_const 2).div_const (τ ^ 2)).prodMk measurable_const)

/-- Plug-in Markov kernel $\widetilde{\mathsf{K}}_{\mathsf{plugin}}(x) = \mathcal{N}(x^2/\tau^2, 1)$
corresponding to $x^2/\tau^2 + G$ with $G \sim \mathcal{N}(0, 1)$ independent. -/
def pluginQuadKernel (τ : ℝ) : ProbabilityTheory.Kernel ℝ ℝ where
  toFun x := ProbabilityTheory.gaussianReal (x ^ 2 / τ ^ 2) 1
  measurable' := measurable_gaussianReal_quad τ

/-- Pointwise evaluation of `pluginQuadKernel`. -/
@[simp]
theorem pluginQuadKernel_apply (τ x : ℝ) :
    pluginQuadKernel τ x = ProbabilityTheory.gaussianReal (x ^ 2 / τ ^ 2) 1 := rfl

/-- `pluginQuadKernel τ` is a Markov kernel for every $\tau \in \mathbb{R}$. -/
instance instIsMarkovKernelPluginQuadKernel (τ : ℝ) :
    IsMarkovKernel (pluginQuadKernel τ) :=
  ⟨fun x ↦
    inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal (x ^ 2 / τ ^ 2) 1))⟩

/-- Identification of the unit-variance source measure `gaussianSourceMeasure 1 θ` with
`ProbabilityTheory.gaussianReal θ 1`. -/
theorem gaussianSourceMeasure_one_eq (θ : ℝ) :
    gaussianSourceMeasure 1 θ = ProbabilityTheory.gaussianReal θ 1 := by
  rw [gaussianSourceMeasure_eq_withDensity zero_lt_one θ,
    ProbabilityTheory.gaussianReal_of_var_ne_zero θ one_ne_zero,
    ProbabilityTheory.gaussianPDF_def]
  congr 1
  ext x
  rw [gaussianSourceDensity_eq zero_lt_one θ x, ProbabilityTheory.gaussianPDFReal_def]
  simp [neg_div]

/-- For $G \sim \mathcal{N}(0, 1)$, $\mathbb{P}(G \le 0) = 1 / 2$. -/
theorem gaussianReal_zero_one_real_Iic_zero :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hnull : NullSingletonClass μ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hneg : μ.map (fun x : ℝ ↦ -x) = μ := by
    simpa [μ] using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0 = Set.Ici 0 := by
    ext x
    simp
  have hsymm : μ.real (Set.Iic 0) = μ.real (Set.Ici 0) := by
    conv_lhs => rw [← hneg]
    rw [Measure.real_def, Measure.map_apply measurable_neg measurableSet_Iic, hpre,
      ← Measure.real_def]
  have hsplit : μ.real (Set.Iic 0) + μ.real (Set.Ioi 0) = 1 := by
    rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Set.Iic_union_Ioi, Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hu : Set.Ioi (0 : ℝ) ∪ {0} = Set.Ici 0 := by
    ext x
    simp [le_iff_lt_or_eq]
  have hci : μ.real (Set.Ici 0) = μ.real (Set.Ioi 0) := by
    rw [← hu,
      measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton 0)]
    simp only [Measure.real_def, measure_singleton, ENNReal.toReal_zero, add_zero]
  linarith

/-- For $Y \sim \mathcal{N}(m, 1)$, $\mathbb{P}(Y \le 0) = \frac{1}{2} - \int_0^m \varphi(u)\,du$
where $\varphi$ is the standard normal density `gaussianPDFReal 0 1`. -/
theorem gaussianReal_one_real_Iic_zero (m : ℝ) :
    (ProbabilityTheory.gaussianReal m 1).real (Set.Iic 0) =
      1 / 2 - ∫ u in (0 : ℝ)..m, ProbabilityTheory.gaussianPDFReal 0 1 u := by
  have hshift : ProbabilityTheory.gaussianReal m 1 =
      (ProbabilityTheory.gaussianReal 0 1).map (· + m) := by
    simpa using (ProbabilityTheory.gaussianReal_map_add_const (μ := (0 : ℝ)) (v := 1) m).symm
  have hpre : (· + m) ⁻¹' Set.Iic (0 : ℝ) = Set.Iic (-m) := by
    ext x
    simp [le_neg_iff_add_nonpos_right]
  have hmap : (ProbabilityTheory.gaussianReal m 1).real (Set.Iic 0) =
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-m)) := by
    rw [hshift, Measure.real_def, Measure.map_apply (measurable_add_const m) measurableSet_Iic,
      hpre, ← Measure.real_def]
  have hreal_iic : ∀ a : ℝ, (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic a) =
      ∫ u in Set.Iic a, ProbabilityTheory.gaussianPDFReal 0 1 u := fun a ↦ by
    rw [Measure.real_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)]
  have hint_sub : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic 0) -
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-m)) =
      ∫ u in (-m)..(0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 u := by
    rw [hreal_iic 0, hreal_iic (-m)]
    exact intervalIntegral.integral_Iic_sub_Iic
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
  have heven : ∫ u in (-m)..(0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 u =
      ∫ u in (0 : ℝ)..m, ProbabilityTheory.gaussianPDFReal 0 1 u := by
    have hcomp : ∫ u in (0 : ℝ)..m, ProbabilityTheory.gaussianPDFReal 0 1 (-u) =
        ∫ u in (-m)..(0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 u := by
      simp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [ProbabilityTheory.gaussianPDFReal_def]
  rw [hmap]
  linarith [gaussianReal_zero_one_real_Iic_zero]

/-- Conditional half-line probability `(pluginQuadKernel τ x).real (Set.Iic 0)` expressed as
$1/2 - \int_0^{x^2/\tau^2} \varphi(u)\,du$. -/
theorem pluginQuadKernel_real_Iic_zero (τ x : ℝ) :
    (pluginQuadKernel τ x).real (Set.Iic 0) =
      1 / 2 - ∫ u in (0 : ℝ)..(x ^ 2 / τ ^ 2), ProbabilityTheory.gaussianPDFReal 0 1 u := by
  rw [pluginQuadKernel_apply, gaussianReal_one_real_Iic_zero]

private lemma integrable_pluginQuad_cdf_integral (τ : ℝ) :
    Integrable (fun x : ℝ ↦
      ∫ u in (0 : ℝ)..(x ^ 2 / τ ^ 2), ProbabilityTheory.gaussianPDFReal 0 1 u)
      (ProbabilityTheory.gaussianReal 0 1) := by
  have hmeas : Measurable (fun x : ℝ ↦ (pluginQuadKernel τ x).real (Set.Iic 0)) :=
    ((Measure.measurable_coe measurableSet_Iic).comp
      (pluginQuadKernel τ).measurable).ennreal_toReal
  have hint_k : Integrable (fun x : ℝ ↦ (pluginQuadKernel τ x).real (Set.Iic 0))
      (ProbabilityTheory.gaussianReal 0 1) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have heq : (fun x : ℝ ↦
      ∫ u in (0 : ℝ)..(x ^ 2 / τ ^ 2), ProbabilityTheory.gaussianPDFReal 0 1 u) =
      fun x : ℝ ↦ 1 / 2 - (pluginQuadKernel τ x).real (Set.Iic 0) := by
    ext x
    rw [pluginQuadKernel_real_Iic_zero]
    ring
  rw [heq]
  exact (integrable_const (1 / 2 : ℝ)).sub hint_k

/-- Half-line probability $\mathbb{P}(\widetilde{\mathsf{K}}_{\mathsf{plugin}}(Z) \le 0)$ for
$Z \sim \mathcal{N}(0, 1)$. -/
theorem pluginQuadKernel_bind_real_Iic_zero (τ : ℝ) :
    ((gaussianSourceMeasure 1 0).bind (pluginQuadKernel τ)).real (Set.Iic 0) =
      1 / 2 - ∫ x : ℝ, (∫ u in (0 : ℝ)..(x ^ 2 / τ ^ 2), ProbabilityTheory.gaussianPDFReal 0 1 u)
        ∂(ProbabilityTheory.gaussianReal 0 1) := by
  rw [gaussianSourceMeasure_one_eq 0,
    Measure.bind_apply_real (pluginQuadKernel τ).measurable.aemeasurable measurableSet_Iic
      (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  have heq : (fun x : ℝ ↦ (pluginQuadKernel τ x).real (Set.Iic 0)) =
      fun x : ℝ ↦ 1 / 2 -
        ∫ u in (0 : ℝ)..(x ^ 2 / τ ^ 2), ProbabilityTheory.gaussianPDFReal 0 1 u := by
    ext x
    exact pluginQuadKernel_real_Iic_zero τ x
  rw [heq, integral_sub (integrable_const (1 / 2 : ℝ)) (integrable_pluginQuad_cdf_integral τ),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]

private lemma abs_measureReal_sub_le_probTvDist_via_iSup {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set ℝ} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ probTvDist μ ν := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  have hbdd : BddAbove (Set.range fun S : Set ℝ ↦
      ⨆ (_ : MeasurableSet S), |μ.real S - ν.real S|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨S, rfl⟩
    dsimp only
    by_cases hS : MeasurableSet S
    · rw [ciSup_pos hS, abs_le]
      exact ⟨by linarith [measureReal_nonneg (μ := μ) (s := S),
          measureReal_le_one (μ := ν) (s := S)],
        by linarith [measureReal_le_one (μ := μ) (s := S),
          measureReal_nonneg (μ := ν) (s := S)]⟩
    · have hEmpty : IsEmpty (MeasurableSet S) := ⟨hS⟩
      rw [Real.iSup_of_isEmpty]
      exact zero_le_one
  exact (ciSup_pos hB).symm.le.trans (le_ciSup hbdd B)

private lemma intervalIntegral_gaussianPDFReal_lower {τ : ℝ} (hτ : τ ≠ 0) :
    min 1 (τ ^ 2)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ))) ≤
      ∫ u in (0 : ℝ)..(τ ^ 2)⁻¹, ProbabilityTheory.gaussianPDFReal 0 1 u := by
  let a : ℝ := min 1 (τ ^ 2)⁻¹
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
  have ha0 : 0 ≤ a := le_min zero_le_one (inv_nonneg.mpr hτ2.le)
  have ha1 : a ≤ 1 := min_le_left 1 _
  have ha_inv : a ≤ (τ ^ 2)⁻¹ := min_le_right 1 _
  have hmono_int : ∫ u in (0 : ℝ)..a, ProbabilityTheory.gaussianPDFReal 0 1 u ≤
      ∫ u in (0 : ℝ)..(τ ^ 2)⁻¹, ProbabilityTheory.gaussianPDFReal 0 1 u :=
    intervalIntegral.integral_mono_interval le_rfl ha0 ha_inv
      (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) a,
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ)) ≤
        ProbabilityTheory.gaussianPDFReal 0 1 u := fun u hu ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hu1 : u ≤ 1 := hu.2.trans ha1
    have hsq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu1]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hconst : min 1 (τ ^ 2)⁻¹ *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ))) ≤
      ∫ u in (0 : ℝ)..a, ProbabilityTheory.gaussianPDFReal 0 1 u := by
    have hle := intervalIntegral.integral_mono_on ha0 intervalIntegrable_const
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable hpt
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle
  exact hconst.trans hmono_int

/-- Pointwise TV lower bound for the quadratic plug-in kernel at $\theta = 0$. -/
theorem lem_plugin_bad_at_zero {τ : ℝ} (hτ : τ ≠ 0) :
    (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * min 1 (τ ^ 2)⁻¹ ≤
      probTvDist
        ((gaussianSourceMeasure 1 0).bind (pluginQuadKernel τ))
        (ProbabilityTheory.gaussianReal (0 ^ 2 / τ ^ 2) 1) := by
  have hbind_prob : IsProbabilityMeasure
      ((gaussianSourceMeasure 1 0).bind (pluginQuadKernel τ)) :=
    isProbabilityMeasure_bind (pluginQuadKernel τ).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  let F : ℝ → ℝ := fun x ↦
    ∫ u in (0 : ℝ)..(x ^ 2 / τ ^ 2), ProbabilityTheory.gaussianPDFReal 0 1 u
  have hF_nonneg : ∀ x : ℝ, 0 ≤ F x := fun x ↦
    intervalIntegral.integral_nonneg (by positivity) fun u _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u
  have htv_eq :
      |((gaussianSourceMeasure 1 0).bind (pluginQuadKernel τ)).real (Set.Iic 0) -
        (ProbabilityTheory.gaussianReal (0 ^ 2 / τ ^ 2) 1).real (Set.Iic 0)| =
        ∫ x : ℝ, F x ∂(ProbabilityTheory.gaussianReal 0 1) := by
    have hz : (0 : ℝ) ^ 2 / τ ^ 2 = 0 := by simp
    rw [hz, pluginQuadKernel_bind_real_Iic_zero τ, gaussianReal_zero_one_real_Iic_zero]
    rw [show (1 / 2 - ∫ x : ℝ, F x ∂(ProbabilityTheory.gaussianReal 0 1)) - 1 / 2 =
        -(∫ x : ℝ, F x ∂(ProbabilityTheory.gaussianReal 0 1)) by ring,
      abs_neg, abs_of_nonneg (integral_nonneg hF_nonneg)]
  have htv_ge : ∫ x : ℝ, F x ∂(ProbabilityTheory.gaussianReal 0 1) ≤
      probTvDist
        ((gaussianSourceMeasure 1 0).bind (pluginQuadKernel τ))
        (ProbabilityTheory.gaussianReal (0 ^ 2 / τ ^ 2) 1) := by
    rw [← htv_eq]
    exact abs_measureReal_sub_le_probTvDist_via_iSup measurableSet_Iic
  have hF_le : ∀ x : ℝ, F x ≤ 1 / 2 := fun x ↦ by
    have heq : F x = 1 / 2 - (pluginQuadKernel τ x).real (Set.Iic 0) := by
      rw [pluginQuadKernel_apply, gaussianReal_one_real_Iic_zero]
      ring
    linarith [measureReal_nonneg (μ := pluginQuadKernel τ x) (s := Set.Iic 0)]
  have hF_meas : Measurable F := by
    have heq : F = fun x : ℝ ↦ 1 / 2 - (pluginQuadKernel τ x).real (Set.Iic 0) := by
      ext x
      rw [pluginQuadKernel_apply, gaussianReal_one_real_Iic_zero]
      ring
    rw [heq]
    exact measurable_const.sub
      (((Measure.measurable_coe measurableSet_Iic).comp
        (pluginQuadKernel τ).measurable).ennreal_toReal)
  have hint_prod : Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x * F x) volume :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mono'
      ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).mul hF_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simp_rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
          abs_of_nonneg (hF_nonneg x)]
        exact mul_le_of_le_one_right (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)
          ((hF_le x).trans (by norm_num)))
  have hrewrite : ∫ x : ℝ, F x ∂(ProbabilityTheory.gaussianReal 0 1) =
      ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x * F x := by
    simp_rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  have hset_le : ∫ x in Set.Icc (1 : ℝ) (Real.sqrt 2),
      ProbabilityTheory.gaussianPDFReal 0 1 x * F x ≤
      ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x * F x :=
    setIntegral_le_integral hint_prod (ae_of_all _ fun x ↦
      mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) (hF_nonneg x))
  let I₀ : ℝ := ∫ u in (0 : ℝ)..(τ ^ 2)⁻¹, ProbabilityTheory.gaussianPDFReal 0 1 u
  have hI₀_nn : 0 ≤ I₀ :=
    intervalIntegral.integral_nonneg (by positivity) fun u _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u
  have hpt_Icc : ∀ x ∈ Set.Icc (1 : ℝ) (Real.sqrt 2),
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) * I₀ ≤
        ProbabilityTheory.gaussianPDFReal 0 1 x * F x := fun x hx ↦ by
    have hx_pdf : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1) ≤
        ProbabilityTheory.gaussianPDFReal 0 1 x := by
      rw [ProbabilityTheory.gaussianPDFReal_def]
      dsimp only
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hsq2 : x ^ 2 ≤ 2 := by
        calc x ^ 2 ≤ (Real.sqrt 2) ^ 2 := by nlinarith [hx.1, hx.2]
          _ = 2 := Real.sq_sqrt zero_lt_two.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have hτ2 : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
    have hx_F : I₀ ≤ F x :=
      intervalIntegral.integral_mono_interval le_rfl (by positivity)
        (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by nlinarith [hx.1]) hτ2.le)
        (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable
    exact mul_le_mul hx_pdf hx_F hI₀_nn (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)
  have h1_lt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  have hconst_int :
      (Real.sqrt 2 - 1) * (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) * I₀) ≤
        ∫ x in Set.Icc (1 : ℝ) (Real.sqrt 2),
          ProbabilityTheory.gaussianPDFReal 0 1 x * F x := by
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint_prod.integrableOn measurableSet_Icc hpt_Icc
    simpa only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le h1_lt.le] using hmono
  have hfinal_alg :
      (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * min 1 (τ ^ 2)⁻¹ ≤
        (Real.sqrt 2 - 1) * (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) * I₀) := by
    have h1 := mul_le_mul_of_nonneg_left
      (a := (Real.sqrt 2 - 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)))
      (intervalIntegral_gaussianPDFReal_lower hτ)
      (mul_nonneg (sub_nonneg.mpr h1_lt.le) (by positivity))
    have h1' : (Real.sqrt 2 - 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) *
        (min 1 (τ ^ 2)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ)))) ≤
        (Real.sqrt 2 - 1) * (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) * I₀) := by
      simpa only [mul_assoc] using h1
    have hsq_pi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
    have hexp : Real.exp (-1) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(3 / 2 : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      norm_num
    have heq_alg :
        (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * min 1 (τ ^ 2)⁻¹ =
          (Real.sqrt 2 - 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) *
            (min 1 (τ ^ 2)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ)))) := by
      calc (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * min 1 (τ ^ 2)⁻¹
          = (Real.sqrt 2 - 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (-1) * Real.exp (-(1 / 2 : ℝ))) * min 1 (τ ^ 2)⁻¹ := by
            rw [hsq_pi, hexp]; ring
        _ = (Real.sqrt 2 - 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) *
              (min 1 (τ ^ 2)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ)))) := by
            ring
    exact heq_alg.le.trans h1'
  exact hfinal_alg.trans ((hconst_int.trans hset_le).trans (hrewrite ▸ htv_ge))

/-- The family of plug-in TV deficiencies on $\Theta = [-1, 1]$ is bounded above by `1`. -/
theorem bddAbove_pluginQuad_tvDist (τ : ℝ) :
    BddAbove ((fun θ : ℝ ↦
      probTvDist
        ((gaussianSourceMeasure 1 θ).bind (pluginQuadKernel τ))
        (ProbabilityTheory.gaussianReal (θ ^ 2 / τ ^ 2) 1)) '' Set.Icc (-1 : ℝ) 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  have hbind : IsProbabilityMeasure ((gaussianSourceMeasure 1 θ).bind (pluginQuadKernel τ)) :=
    isProbabilityMeasure_bind (pluginQuadKernel τ).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  exact probTvDist_le_one _ _

/-- The uniform plug-in TV deficiency on $\Theta = [-1, 1]$ is at most `1`. -/
theorem pluginQuad_tvDist_sSup_le_one (τ : ℝ) :
    sSup ((fun θ : ℝ ↦
      probTvDist
        ((gaussianSourceMeasure 1 θ).bind (pluginQuadKernel τ))
        (ProbabilityTheory.gaussianReal (θ ^ 2 / τ ^ 2) 1)) '' Set.Icc (-1 : ℝ) 1) ≤ 1 := by
  refine Real.sSup_le (fun _ ⟨θ, _, hr⟩ ↦ ?_) zero_le_one
  rw [← hr]
  have hbind : IsProbabilityMeasure ((gaussianSourceMeasure 1 θ).bind (pluginQuadKernel τ)) :=
    isProbabilityMeasure_bind (pluginQuadKernel τ).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  exact probTvDist_le_one _ _

/-- Inefficiency of the quadratic plug-in kernel: for all
$\tau \neq 0$,
$\sup_{\theta \in [-1, 1]} d_{\mathsf{TV}}(\widetilde{\mathsf{K}}_{\mathsf{plugin}}(X_\theta),
Y_\theta) \ge \frac{(\sqrt{2} - 1) e^{-3/2}}{2\pi} \min\{1, \tau^{-2}\}$. -/
theorem lem_plugin_bad {τ : ℝ} (hτ : τ ≠ 0) :
    (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * min 1 (τ ^ 2)⁻¹ ≤
      sSup ((fun θ : ℝ ↦
        probTvDist
          ((gaussianSourceMeasure 1 θ).bind (pluginQuadKernel τ))
          (ProbabilityTheory.gaussianReal (θ ^ 2 / τ ^ 2) 1)) '' Set.Icc (-1 : ℝ) 1) := by
  have hmem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (lem_plugin_bad_at_zero hτ).trans
    (le_csSup (bddAbove_pluginQuad_tvDist τ) ⟨0, hmem, rfl⟩)

/-- Polynomial SNR cost corollary of `\label{lem:plugin-bad}` when $\tau^2 > 1$:
if the plug-in TV deficiency on $[-1, 1]$ is at most $\varepsilon$, then
$\tau^2 \ge \frac{(\sqrt{2} - 1) e^{-3/2}}{2\pi} \varepsilon^{-1}$. -/
theorem pluginQuad_tau_sq_ge_of_one_lt {τ ε : ℝ} (hτ : 1 < τ ^ 2)
    (hε : sSup ((fun θ : ℝ ↦
      probTvDist
        ((gaussianSourceMeasure 1 θ).bind (pluginQuadKernel τ))
        (ProbabilityTheory.gaussianReal (θ ^ 2 / τ ^ 2) 1)) '' Set.Icc (-1 : ℝ) 1) ≤ ε) :
    (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * ε⁻¹ ≤ τ ^ 2 := by
  have hτ_ne : τ ≠ 0 := by
    intro h0
    rw [h0, sq, zero_mul] at hτ
    linarith
  have hτ2 : 0 < τ ^ 2 := by linarith
  have hinv_lt : (τ ^ 2)⁻¹ < 1 := (inv_lt_one_of_one_lt₀ hτ)
  have hbd := (lem_plugin_bad hτ_ne).trans hε
  rw [min_eq_right hinv_lt.le] at hbd
  have h1_lt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  have hc_pos : 0 < (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) :=
    div_pos (mul_pos (sub_pos.mpr h1_lt) (Real.exp_pos _)) (mul_pos zero_lt_two Real.pi_pos)
  have hε_pos : 0 < ε := (mul_pos hc_pos (inv_pos.mpr hτ2)).trans_le hbd
  have hmul := mul_le_mul_of_nonneg_right hbd (mul_pos hτ2 (inv_pos.mpr hε_pos)).le
  calc (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * ε⁻¹
      = (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * (τ ^ 2)⁻¹ *
          (τ ^ 2 * ε⁻¹) := by
        field_simp [hτ2.ne', hε_pos.ne']
    _ ≤ ε * (τ ^ 2 * ε⁻¹) := hmul
    _ = τ ^ 2 := by rw [mul_left_comm, mul_inv_cancel₀ hε_pos.ne', mul_one]

/-- Small-$\varepsilon$ SNR cost corollary of `\label{lem:plugin-bad}`: for any $\tau \neq 0$,
if $\varepsilon < \frac{(\sqrt{2} - 1) e^{-3/2}}{2\pi}$ and the plug-in TV deficiency on $[-1, 1]$
is at most $\varepsilon$, then $\tau^2 > 1$ and
$\tau^2 \ge \frac{(\sqrt{2} - 1) e^{-3/2}}{2\pi} \varepsilon^{-1}$. -/
theorem pluginQuad_tau_sq_ge {τ ε : ℝ} (hτ : τ ≠ 0)
    (hε_lt : ε < (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi))
    (hε : sSup ((fun θ : ℝ ↦
      probTvDist
        ((gaussianSourceMeasure 1 θ).bind (pluginQuadKernel τ))
        (ProbabilityTheory.gaussianReal (θ ^ 2 / τ ^ 2) 1)) '' Set.Icc (-1 : ℝ) 1) ≤ ε) :
    1 < τ ^ 2 ∧
      (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * ε⁻¹ ≤ τ ^ 2 := by
  have h1_lt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  have hc_pos : 0 < (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) :=
    div_pos (mul_pos (sub_pos.mpr h1_lt) (Real.exp_pos _)) (mul_pos zero_lt_two Real.pi_pos)
  have hbd : (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * min 1 (τ ^ 2)⁻¹ <
      (Real.sqrt 2 - 1) * Real.exp (-(3 / 2 : ℝ)) / (2 * Real.pi) * 1 := by
    rw [mul_one]
    exact ((lem_plugin_bad hτ).trans hε).trans_lt hε_lt
  have hmin_lt : min 1 (τ ^ 2)⁻¹ < 1 := lt_of_mul_lt_mul_left hbd hc_pos.le
  have hinv_lt : (τ ^ 2)⁻¹ < 1 := by
    by_contra hge
    rw [not_lt] at hge
    rw [min_eq_left hge] at hmin_lt
    exact lt_irrefl 1 hmin_lt
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
  have hgt : 1 < τ ^ 2 := (inv_lt_one_iff₀.mp hinv_lt).elim (fun h ↦ absurd h hτ2.not_ge) id
  exact ⟨hgt, pluginQuad_tau_sq_ge_of_one_lt hgt hε⟩

end Papers.arxiv_2510_07250
