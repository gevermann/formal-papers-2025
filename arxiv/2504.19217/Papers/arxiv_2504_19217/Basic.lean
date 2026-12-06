module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang, "Refined Qualitative Properties of Euclidean Heat Content", arXiv:2504.19217v1
(staged 2025-04-27 source), https://arxiv.org/abs/2504.19217v1. Original paper copyright (c) 2025
Yi C. Huang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Euclidean Heat Content and Its Semigroup Formulation

Defines the Euclidean heat content $H_\Omega(t)$ of a subset $\Omega$ of a finite-dimensional real
inner product space $E$ (specialized in the paper to $\mathbb{R}^m$), proves the symmetric $L^2$
semigroup representation
$$H_\Omega(2t) = \langle e^{2t\Delta} \chi_\Omega, \chi_\Omega \rangle_{L^2}
  = \langle e^{t\Delta} \chi_\Omega, e^{t\Delta} \chi_\Omega \rangle_{L^2},$$
and establishes continuity on $[0, \infty)$, nonnegativity, and the volume upper bound.

## Main declarations

* `Papers.arxiv_2504_19217.heatContent`: the Euclidean heat content $H_\Omega(t)$, given by
  $\int_\Omega \int_\Omega K_t(x - y)\,dy\,dx$ for $t > 0$ and $|\Omega|$ for $t \le 0$.
* `Papers.arxiv_2504_19217.heatContent_def`, `Papers.arxiv_2504_19217.heatContent_zero`,
  `Papers.arxiv_2504_19217.heatContent_of_nonpos`, `Papers.arxiv_2504_19217.heatContent_of_pos`,
  `Papers.arxiv_2504_19217.heatContent_nonneg`, `Papers.arxiv_2504_19217.heatContent_le_volume`.
* `Papers.arxiv_2504_19217.heatKernel_convolution_eq_integral`: pointwise integral representation of
  $e^{t\Delta} f = K_t \star f$ as $\int_E K_t(x - y) f(y)\,dy$.
* `Papers.arxiv_2504_19217.inner_heatSemigroup_realOperator_eq`: $L^2$-symmetry of
  `TauCeti.heatSemigroup`.
* `Papers.arxiv_2504_19217.indicatorLp`, `Papers.arxiv_2504_19217.indicatorLp_def`,
  `Papers.arxiv_2504_19217.indicatorLp_ae_eq`:
  the indicator $\chi_\Omega$ as an element of $L^2(E)$ when $\Omega$ is measurable of finite
  measure.
* `Papers.arxiv_2504_19217.heatContent_eq_inner_heatSemigroup`,
  `Papers.arxiv_2504_19217.heatContent_two_mul_eq_inner_heatSemigroup_sq`,
  `Papers.arxiv_2504_19217.heatContent_two_mul_eq_integral_sq`: the semigroup formulation
  `(e:form)`.
* `Papers.arxiv_2504_19217.continuousOn_heatContent`: continuity of $t \mapsto H_\Omega(t)$ on
  $[0, \infty)$.

## Source correspondence

* Source: Yi C. Huang, *Refined Qualitative Properties of Euclidean Heat Content*,
  `arXiv:2504.19217v1` (staged 2025-04-27 source), equations for $p_t$, $e^{t\Delta} f$,
  $(f, g)$, $H_\Omega(t)$, and `(e:form)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_19217

open Filter MeasureTheory Metric Module Real Set Topology
open scoped Convolution ENNReal InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_indicator_one {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) :
    MemLp (Ω.indicator (fun _ ↦ (1 : ℝ))) 2 (volume : Measure E) :=
  memLp_indicator_const 2 hΩm.nullMeasurableSet (1 : ℝ) (Or.inr hΩfin)

/-- The **Euclidean heat content** `H_Ω(t)` of a subset `Ω ⊆ E` at time `t ≥ 0`:
for `t > 0` it is `∫ x in Ω, ∫ y in Ω, K_t(x - y)`, and for `t ≤ 0` it takes the initial
value `volume.real Ω` (`|Ω|`). -/
@[expose] def heatContent (Ω : Set E) (t : ℝ) : ℝ :=
  if 0 < t then ∫ x in Ω, ∫ y in Ω, TauCeti.heatKernel t (x - y) else volume.real Ω

/-- Definitional expansion of `heatContent`. -/
theorem heatContent_def (Ω : Set E) (t : ℝ) :
    heatContent Ω t =
      if 0 < t then ∫ x in Ω, ∫ y in Ω, TauCeti.heatKernel t (x - y) else volume.real Ω :=
  rfl

/-- At time `t = 0`, the heat content equals the Lebesgue measure `|Ω|`. -/
@[simp]
theorem heatContent_zero (Ω : Set E) : heatContent Ω 0 = volume.real Ω := by
  simp [heatContent]

/-- For nonpositive times `t ≤ 0`, `heatContent Ω t = |Ω|`. -/
theorem heatContent_of_nonpos (Ω : Set E) {t : ℝ} (ht : t ≤ 0) :
    heatContent Ω t = volume.real Ω := by
  simp [heatContent, not_lt.mpr ht]

/-- For positive times `t > 0`, `heatContent Ω t = ∫ x in Ω, ∫ y in Ω, K_t(x - y)`. -/
theorem heatContent_of_pos (Ω : Set E) {t : ℝ} (ht : 0 < t) :
    heatContent Ω t = ∫ x in Ω, ∫ y in Ω, TauCeti.heatKernel t (x - y) := by
  simp [heatContent, ht]

/-- The Euclidean heat content is nonnegative at every time. -/
theorem heatContent_nonneg (Ω : Set E) (t : ℝ) : 0 ≤ heatContent Ω t := by
  by_cases ht : 0 < t
  · rw [heatContent_of_pos Ω ht]
    exact integral_nonneg fun x ↦ integral_nonneg fun y ↦ (TauCeti.heatKernel_pos ht (x - y)).le
  · rw [heatContent_of_nonpos Ω (not_lt.mp ht)]
    exact measureReal_nonneg

/-- Pointwise integral form of convolution with the heat kernel:
`(K_t ⋆ f) x = ∫ y, K_t(x - y) * f y`. -/
theorem heatKernel_convolution_eq_integral (t : ℝ) (f : E → ℝ) (x : E) :
    (TauCeti.heatKernel t ⋆ f) x = ∫ y, TauCeti.heatKernel t (x - y) * f y := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simpa only [sub_sub_cancel] using
    (MeasureTheory.integral_sub_left_eq_self
      (fun y : E ↦ TauCeti.heatKernel t (x - y) * f y) (volume : Measure E) x)

/-- For `t > 0` and measurable `Ω`, `heatContent Ω t = ∫ x in Ω, (K_t ⋆ χ_Ω) x`. -/
theorem heatContent_eq_integral_convolution {Ω : Set E} (hΩm : MeasurableSet Ω)
    {t : ℝ} (ht : 0 < t) :
    heatContent Ω t =
      ∫ x in Ω, (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x := by
  rw [heatContent_of_pos Ω ht]
  refine setIntegral_congr_fun hΩm fun x _ ↦ ?_
  rw [heatKernel_convolution_eq_integral, ← integral_indicator hΩm]
  congr 1 with y
  by_cases hy : y ∈ Ω <;> simp [hy]

/-- For `t > 0` and measurable `Ω`, `heatContent Ω t = ∫ x, (K_t ⋆ χ_Ω) x * χ_Ω x`. -/
theorem heatContent_eq_integral_convolution_mul {Ω : Set E} (hΩm : MeasurableSet Ω)
    {t : ℝ} (ht : 0 < t) :
    heatContent Ω t =
      ∫ x, (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x *
        Ω.indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [heatContent_eq_integral_convolution hΩm ht, ← integral_indicator hΩm]
  congr 1 with x
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- The heat content is bounded above by `|Ω|`. -/
theorem heatContent_le_volume {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤)
    (t : ℝ) : heatContent Ω t ≤ volume.real Ω := by
  by_cases ht : 0 < t
  · rw [heatContent_eq_integral_convolution hΩm ht]
    have hnorm : ∀ y : E, ‖Ω.indicator (fun _ ↦ (1 : ℝ)) y‖ ≤ 1 := fun y ↦ by
      by_cases hy : y ∈ Ω <;> simp [hy]
    have hint1 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) Ω :=
      integrableOn_const hΩfin
    have hintK : IntegrableOn
        (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) Ω := by
      refine hint1.mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((TauCeti.contDiff_heatKernel_convolution ht
          (ae_of_all _ hnorm)).continuous.aestronglyMeasurable).restrict
      · exact TauCeti.norm_heatKernel_convolution_le ht (ae_of_all _ hnorm) x
    calc ∫ x in Ω, (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x
        ≤ ∫ _ in Ω, (1 : ℝ) := by
          refine setIntegral_mono_on hintK hint1 hΩm fun x _ ↦ ?_
          exact (le_abs_self _).trans <| by
            simpa [Real.norm_eq_abs] using
              TauCeti.norm_heatKernel_convolution_le ht (ae_of_all _ hnorm) x
      _ = volume.real Ω := by simp
  · rw [heatContent_of_nonpos Ω (not_lt.mp ht)]

private lemma integrable_heatKernel_prod_sq {t : ℝ} (ht : 0 < t)
    {f : E → ℝ} (hf : MemLp f 2 (volume : Measure E)) :
    Integrable (Function.uncurry fun x y : E ↦ TauCeti.heatKernel t (x - y) * f y ^ 2)
      ((volume : Measure E).prod (volume : Measure E)) := by
  have hm : AEStronglyMeasurable
      (Function.uncurry fun x y : E ↦ TauCeti.heatKernel t (x - y) * f y ^ 2)
      ((volume : Measure E).prod (volume : Measure E)) := by
    have hK : Continuous fun p : E × E ↦ TauCeti.heatKernel t (p.1 - p.2) :=
      (TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
        (continuous_fst.sub continuous_snd)
    exact hK.aestronglyMeasurable.mul
      ((hf.aestronglyMeasurable.comp_snd).pow 2)
  refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · have htr : Integrable (fun x : E ↦ TauCeti.heatKernel t (x - y)) :=
      (TauCeti.integrable_heatKernel ht).comp_sub_right y
    exact htr.mul_const (f y ^ 2)
  · have hf2 : Integrable (fun y : E ↦ f y ^ 2) :=
      (hf.integrable_mul hf).congr (ae_of_all _ fun y ↦ by simp [sq])
    refine hf2.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Function.uncurry_apply_pair]
    rw [integral_congr_ae (ae_of_all _ fun x ↦
      Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos ht (x - y)).le (sq_nonneg (f y))))]
    rw [integral_mul_const, integral_sub_right_eq_self (TauCeti.heatKernel t) y,
      TauCeti.integral_heatKernel ht, one_mul]

private lemma integrable_heatKernel_prod_mul {t : ℝ} (ht : 0 < t)
    {f g : E → ℝ} (hf : MemLp f 2 (volume : Measure E))
    (hg : MemLp g 2 (volume : Measure E)) :
    Integrable (Function.uncurry fun x y : E ↦ TauCeti.heatKernel t (x - y) * f y * g x)
      ((volume : Measure E).prod (volume : Measure E)) := by
  have h1 := integrable_heatKernel_prod_sq ht hf
  have h2 : Integrable
      (Function.uncurry fun x y : E ↦ TauCeti.heatKernel t (x - y) * g x ^ 2)
      ((volume : Measure E).prod (volume : Measure E)) := by
    have hm2 : AEStronglyMeasurable
        (Function.uncurry fun x y : E ↦ TauCeti.heatKernel t (x - y) * g x ^ 2)
        ((volume : Measure E).prod (volume : Measure E)) :=
      ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        ((hg.aestronglyMeasurable.comp_fst).pow 2)
    refine (integrable_prod_iff hm2).2 ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · have htr : Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y)) :=
        (TauCeti.integrable_heatKernel ht).comp_sub_left x
      exact htr.mul_const (g x ^ 2)
    · have hg2 : Integrable (fun x : E ↦ g x ^ 2) :=
        (hg.integrable_mul hg).congr (ae_of_all _ fun x ↦ by simp [sq])
      refine hg2.congr (ae_of_all _ fun x ↦ ?_)
      simp only [Function.uncurry_apply_pair]
      rw [integral_congr_ae (ae_of_all _ fun y ↦
        Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos ht (x - y)).le (sq_nonneg (g x))))]
      rw [integral_mul_const, integral_sub_left_eq_self (TauCeti.heatKernel t) volume x,
        TauCeti.integral_heatKernel ht, one_mul]
  have hm : AEStronglyMeasurable
      (Function.uncurry fun x y : E ↦ TauCeti.heatKernel t (x - y) * f y * g x)
      ((volume : Measure E).prod (volume : Measure E)) :=
    (((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd).mul hg.aestronglyMeasurable.comp_fst
  refine (h1.add h2).mono' hm (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  dsimp only [Function.uncurry_apply_pair, Pi.add_apply]
  have hK : 0 ≤ TauCeti.heatKernel t (x - y) := (TauCeti.heatKernel_pos ht (x - y)).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK]
  have hsq : |f y| * |g x| ≤ f y ^ 2 + g x ^ 2 := by
    nlinarith [sq_nonneg (|f y| - |g x|), sq_abs (f y), sq_abs (g x),
      abs_nonneg (f y), abs_nonneg (g x)]
  nlinarith

/-- **Symmetry of the heat semigroup on `L²`.** For `t : ℝ` and `f, g ∈ L²(E)`,
`⟪e^{tΔ} f, g⟫_{L²} = ⟪f, e^{tΔ} g⟫_{L²}`. -/
theorem inner_heatSemigroup_realOperator_eq (t : ℝ)
    (f g : Lp ℝ 2 (volume : Measure E)) :
    ⟪(TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t f,
        g⟫_ℝ =
      ⟪f, (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator
        t g⟫_ℝ := by
  by_cases ht : 0 < t
  · have ht' : t.toNNReal ≠ 0 := (Real.toNNReal_pos.2 ht).ne'
    have hrep_f :
        (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t
          f =ᵐ[volume] TauCeti.heatKernel t ⋆ (f : E → ℝ) := by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
      simpa only [Real.coe_toNNReal t ht.le] using
        TauCeti.heatSemigroup_ae_eq_convolution_coeFn ENNReal.ofNat_ne_top ht' f
    have hrep_g :
        (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t
          g =ᵐ[volume] TauCeti.heatKernel t ⋆ (g : E → ℝ) := by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
      simpa only [Real.coe_toNNReal t ht.le] using
        TauCeti.heatSemigroup_ae_eq_convolution_coeFn ENNReal.ofNat_ne_top ht' g
    rw [L2.inner_def, L2.inner_def]
    have hL :
        ∫ x, ⟪((TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2)
            ENNReal.ofNat_ne_top).realOperator t f) x, g x⟫_ℝ =
          ∫ x, (TauCeti.heatKernel t ⋆ (f : E → ℝ)) x * g x := by
      refine integral_congr_ae ?_
      filter_upwards [hrep_f] with x hx
      simp [hx, mul_comm]
    have hR :
        ∫ y, ⟪f y, ((TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2)
            ENNReal.ofNat_ne_top).realOperator t g) y⟫_ℝ =
          ∫ y, f y * (TauCeti.heatKernel t ⋆ (g : E → ℝ)) y := by
      refine integral_congr_ae ?_
      filter_upwards [hrep_g] with y hy
      simp [hy, mul_comm]
    rw [hL, hR]
    have hF := integrable_heatKernel_prod_mul ht (Lp.memLp f) (Lp.memLp g)
    calc ∫ x, (TauCeti.heatKernel t ⋆ (f : E → ℝ)) x * g x
        = ∫ x, ∫ y, TauCeti.heatKernel t (x - y) * f y * g x := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [heatKernel_convolution_eq_integral, ← integral_mul_const]
      _ = ∫ y, ∫ x, TauCeti.heatKernel t (x - y) * f y * g x :=
          integral_integral_swap hF
      _ = ∫ y, f y * (TauCeti.heatKernel t ⋆ (g : E → ℝ)) y := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [heatKernel_convolution_eq_integral, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          have hsym : TauCeti.heatKernel t (x - y) = TauCeti.heatKernel t (y - x) := by
            rw [← TauCeti.heatKernel_neg t (x - y), neg_sub]
          rw [hsym]
          ring
  · simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_of_nonpos _
      (not_lt.mp ht), ContinuousLinearMap.id_apply]

/-- Semigroup doubling identity in `L²`: for `t ≥ 0`,
`⟪e^{2tΔ} f, f⟫_{L²} = ⟪e^{tΔ} f, e^{tΔ} f⟫_{L²}`. -/
theorem inner_heatSemigroup_realOperator_two_mul {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 (volume : Measure E)) :
    ⟪(TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator
        (2 * t) f, f⟫_ℝ =
      ⟪(TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t f,
        (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator
          t f⟫_ℝ := by
  rw [two_mul,
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_add_apply _ t t ht ht f,
    inner_heatSemigroup_realOperator_eq]

/-- The indicator function `χ_Ω` bundled in `L²(E)` for a measurable set `Ω` of finite
measure. -/
@[expose] def indicatorLp (Ω : Set E) (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) :
    Lp ℝ 2 (volume : Measure E) :=
  (memLp_indicator_const 2 hΩm.nullMeasurableSet (1 : ℝ) (Or.inr hΩfin)).toLp
    (Ω.indicator (fun _ ↦ (1 : ℝ)))

/-- Definitional expansion of `indicatorLp`. -/
theorem indicatorLp_def (Ω : Set E) (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) :
    indicatorLp Ω hΩm hΩfin =
      (memLp_indicator_const 2 hΩm.nullMeasurableSet (1 : ℝ) (Or.inr hΩfin)).toLp
        (Ω.indicator (fun _ ↦ (1 : ℝ))) :=
  rfl

/-- Almost-everywhere representative of `indicatorLp Ω` is `Ω.indicator 1`. -/
theorem indicatorLp_ae_eq {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) :
    (indicatorLp Ω hΩm hΩfin : E → ℝ) =ᵐ[volume] Ω.indicator (fun _ ↦ (1 : ℝ)) :=
  MemLp.coeFn_toLp (memLp_indicator_const 2 hΩm.nullMeasurableSet (1 : ℝ) (Or.inr hΩfin))

private lemma heatSemigroup_indicatorLp_ae_eq {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    ((TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t
        (indicatorLp Ω hΩm hΩfin) : E → ℝ) =ᵐ[volume]
      TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ)) := by
  have ht' : t.toNNReal ≠ 0 := (Real.toNNReal_pos.2 ht).ne'
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  have h1 := TauCeti.heatSemigroup_ae_eq_convolution_coeFn (E := E) (F := ℝ) (p := 2)
    ENNReal.ofNat_ne_top ht' (indicatorLp Ω hΩm hΩfin)
  simp only [Real.coe_toNNReal t ht.le] at h1
  exact h1.trans (EventuallyEq.of_eq
    (convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) EventuallyEq.rfl
      (indicatorLp_ae_eq hΩm hΩfin)))

/-- **Semigroup pairing formula for heat content.** For measurable `Ω` of finite measure and
all `t ≥ 0`, `H_Ω(t) = ⟪e^{tΔ} χ_Ω, χ_Ω⟫_{L²}`. -/
theorem heatContent_eq_inner_heatSemigroup {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    heatContent Ω t =
      ⟪(TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t
          (indicatorLp Ω hΩm hΩfin),
        indicatorLp Ω hΩm hΩfin⟫_ℝ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [heatContent_zero,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero_apply,
      L2.inner_def]
    have hsub : ∫ x, ⟪(indicatorLp Ω hΩm hΩfin : E → ℝ) x,
        (indicatorLp Ω hΩm hΩfin : E → ℝ) x⟫_ℝ =
        ∫ x, Ω.indicator (fun _ ↦ (1 : ℝ)) x * Ω.indicator (fun _ ↦ (1 : ℝ)) x := by
      refine integral_congr_ae ?_
      filter_upwards [indicatorLp_ae_eq hΩm hΩfin] with x hx
      simp [hx, sq]
    rw [hsub]
    have hmul : (fun x : E ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) x *
        Ω.indicator (fun _ ↦ (1 : ℝ)) x) = Ω.indicator (fun _ ↦ (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hmul, integral_indicator hΩm]
    simp
  · rw [heatContent_eq_integral_convolution_mul hΩm ht_pos, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [heatSemigroup_indicatorLp_ae_eq hΩm hΩfin ht_pos,
      indicatorLp_ae_eq hΩm hΩfin] with x hx1 hx2
    change (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x *
        Ω.indicator (fun _ ↦ (1 : ℝ)) x =
      ⟪((TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t
          (indicatorLp Ω hΩm hΩfin) : E → ℝ) x,
        (indicatorLp Ω hΩm hΩfin : E → ℝ) x⟫_ℝ
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]

/-- **Semigroup `L²`-norm formulation of heat content.** For measurable `Ω`
(`MeasurableSet Ω`) of finite measure (`volume Ω ≠ ⊤`) and `0 ≤ t`,
`H_Ω(2t) = ⟪e^{tΔ} χ_Ω, e^{tΔ} χ_Ω⟫_{L²}`. -/
theorem heatContent_two_mul_eq_inner_heatSemigroup_sq {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    heatContent Ω (2 * t) =
      ⟪(TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t
          (indicatorLp Ω hΩm hΩfin),
        (TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t
          (indicatorLp Ω hΩm hΩfin)⟫_ℝ := by
  rw [heatContent_eq_inner_heatSemigroup hΩm hΩfin (by positivity),
    inner_heatSemigroup_realOperator_two_mul ht]

/-- **Pointwise `L²` integral formulation of heat content.** For measurable `Ω`
(`MeasurableSet Ω`) of finite measure (`volume Ω ≠ ⊤`) and `0 < t`,
`H_Ω(2t) = ∫ x, ((K_t ⋆ χ_Ω) x) ^ 2`. -/
theorem heatContent_two_mul_eq_integral_sq {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : volume Ω ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    heatContent Ω (2 * t) =
      ∫ x, (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x ^ 2 := by
  rw [heatContent_two_mul_eq_inner_heatSemigroup_sq hΩm hΩfin ht.le, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [heatSemigroup_indicatorLp_ae_eq hΩm hΩfin ht] with x hx
  change ⟪((TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t
      (indicatorLp Ω hΩm hΩfin) : E → ℝ) x,
      ((TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t
      (indicatorLp Ω hΩm hΩfin) : E → ℝ) x⟫_ℝ =
    (TauCeti.heatKernel t ⋆ Ω.indicator (fun _ ↦ (1 : ℝ))) x ^ 2
  rw [RCLike.inner_apply, conj_trivial, hx, sq]

/-- The heat content `t ↦ H_Ω(t)` is continuous on `[0, ∞)`. -/
theorem continuousOn_heatContent {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) :
    ContinuousOn (heatContent Ω) (Set.Ici 0) := by
  have hcont : Continuous fun t : ℝ ↦
      ⟪(TauCeti.heatSemigroup (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top).realOperator t
          (indicatorLp Ω hΩm hΩfin),
        indicatorLp Ω hΩm hΩfin⟫_ℝ :=
    (TauCeti.Semigroups.StronglyContinuousSemigroup.continuous_realOperator_apply _ _).inner
      continuous_const
  exact hcont.continuousOn.congr fun t ht ↦ heatContent_eq_inner_heatSemigroup hΩm hΩfin ht

end Papers.arxiv_2504_19217

end
