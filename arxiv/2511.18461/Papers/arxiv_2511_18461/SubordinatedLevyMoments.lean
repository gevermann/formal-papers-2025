module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.Process.KolmogorovChentsov
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.Cadlag
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Distributions.FoldedNormal.Basic

/-!
# Subordinator Normalization Asymptotics and Two-Sided Wiener Shifts and Moment Estimates

Formalizes the Lévy-measure prefactor asymptotics as $\alpha \to 2^-$ (Section 1, lines 78–87 of
`arXiv:2511.18461v1`, including the factor-of-$2$ discrepancy of the printed formula and the
unit-scale subordinator constant), the canonical two-sided Wiener space $(C(\mathbb{R}, \mathbb{R}),
\mu_{\mathbb{W}})$ with measure-preserving increment shifts `wienerShift` (Section 2.3), almost-sure
sublinear path growth at $\pm\infty$, and the combined local $1/8$-Hölder time-change and
running-maximum $L^p$ moment bounds for $p \in (0, 2)$.

## Main declarations

- `printedSubordinatorConst`, `unitSubordinatorConst`, `tendsto_printedSubordinatorConst_ratio`,
  `printedSubordinatorConst_ratio_limit_ne_one`, `tendsto_unitSubordinatorConst_ratio`.
- `glueTwoSidedWiener`, `twoSidedWienerMeasure`, `ae_eval_zero_twoSidedWienerMeasure`.
- `wienerShift`, `measurePreserving_wienerShift`: measure-preserving two-sided Wiener shift flow.
- `ae_sublinear_twoSidedWienerMeasure`: almost-sure $o(|t|^\gamma)$ path growth for $\gamma > 1/2$.
- `exists_holder_and_sup_moment_twoSidedWiener`: uniform $L^p$ time-change increment and running
  supremum bounds for $p \in (0, 2)$.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Lévy Measure Constant and Normalization Asymptotics -/

section SubordinatorConstant

/-- Printed Lévy-measure prefactor $C(\alpha) = 2^{-(1 - \alpha/2)} \alpha / \Gamma(1 - \alpha/2)$
for the $(\alpha/2)$-stable subordinator intensity measure. -/
noncomputable def printedSubordinatorConst (α : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ (1 - α / 2)) * (α / Real.Gamma (1 - α / 2))

lemma printedSubordinatorConst_def (α : ℝ) :
    printedSubordinatorConst α =
      (1 / (2 : ℝ) ^ (1 - α / 2)) * (α / Real.Gamma (1 - α / 2)) := by rfl

/-- Unit-scale $(\alpha/2)$-stable subordinator Lévy-measure constant
$c(\alpha) = \alpha / (2 \Gamma(1 - \alpha/2))$, characterized by
$\int_0^\infty (1 - e^{-u x}) c(\alpha) x^{-1 - \alpha/2}\, dx = u^{\alpha/2}$. -/
noncomputable def unitSubordinatorConst (α : ℝ) : ℝ :=
  α / (2 * Real.Gamma (1 - α / 2))

lemma unitSubordinatorConst_def (α : ℝ) :
    unitSubordinatorConst α = α / (2 * Real.Gamma (1 - α / 2)) := by rfl

private lemma tendsto_gamma_two_sub_half :
    Tendsto (fun α : ℝ ↦ Real.Gamma (2 - α / 2)) (𝓝[<] 2) (𝓝 1) := by
  have hcont : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have h1 : Tendsto (fun α : ℝ ↦ 2 - α / 2) (𝓝 2) (𝓝 (2 - (2 : ℝ) / 2)) :=
    tendsto_const_nhds.sub (tendsto_id.div_const 2)
  norm_num at h1
  exact Real.Gamma_one ▸ hcont.tendsto.comp (h1.mono_left nhdsWithin_le_nhds)

/-- For `printedSubordinatorConst`, the normalized ratio $2 C(\alpha) / (2 - \alpha)$ converges to
$2$ as $\alpha \to 2^-$. -/
theorem tendsto_printedSubordinatorConst_ratio :
    Tendsto (fun α : ℝ ↦ 2 * printedSubordinatorConst α / (2 - α)) (𝓝[<] 2) (𝓝 2) := by
  have h1 : Tendsto (fun α : ℝ ↦ 1 - α / 2) (𝓝 2) (𝓝 (1 - (2 : ℝ) / 2)) :=
    tendsto_const_nhds.sub (tendsto_id.div_const 2)
  norm_num at h1
  have h2 : Tendsto (fun α : ℝ ↦ (2 : ℝ) ^ (1 - α / 2)) (𝓝[<] 2) (𝓝 ((2 : ℝ) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow two_ne_zero).tendsto.comp
      (h1.mono_left (nhdsWithin_le_nhds (s := Iio 2)))
  norm_num at h2
  have hpow : Tendsto (fun α : ℝ ↦ 1 / (2 : ℝ) ^ (1 - α / 2)) (𝓝[<] 2) (𝓝 1) := by
    simpa only [one_div, inv_one] using h2.inv₀ one_ne_zero
  have hfrac : Tendsto (fun α : ℝ ↦ α / Real.Gamma (2 - α / 2)) (𝓝[<] 2) (𝓝 2) := by
    have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (2 : ℝ)))).div
      tendsto_gamma_two_sub_half one_ne_zero
    norm_num at h; exact h
  refine (by simpa using hpow.mul hfrac :
    Tendsto (fun α : ℝ ↦ (1 / (2 : ℝ) ^ (1 - α / 2)) * (α / Real.Gamma (2 - α / 2)))
      (𝓝[<] 2) (𝓝 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α < 2)
  have hs : 1 - α / 2 ≠ 0 := by linarith
  have hgam : Real.Gamma (2 - α / 2) = (1 - α / 2) * Real.Gamma (1 - α / 2) := by
    simpa [show 2 - α / 2 = (1 - α / 2) + 1 by ring] using Real.Gamma_add_one hs
  rw [printedSubordinatorConst_def, hgam, show 2 - α = 2 * (1 - α / 2) by ring]
  field_simp [hs]

/-- For `printedSubordinatorConst`, the ratio $2 C(\alpha) / (2 - \alpha)$ does not converge to $1$
as $\alpha \to 2^-$. -/
theorem printedSubordinatorConst_ratio_limit_ne_one :
    ¬ Tendsto (fun α : ℝ ↦ 2 * printedSubordinatorConst α / (2 - α)) (𝓝[<] 2) (𝓝 1) :=
  fun h1 ↦ (by norm_num : (2 : ℝ) ≠ 1)
    (tendsto_nhds_unique tendsto_printedSubordinatorConst_ratio h1)

/-- For the unit-scale subordinator constant `unitSubordinatorConst`,
$\lim_{\alpha \to 2^-} 2 c(\alpha) / (2 - \alpha) = 1$. -/
theorem tendsto_unitSubordinatorConst_ratio :
    Tendsto (fun α : ℝ ↦ 2 * unitSubordinatorConst α / (2 - α)) (𝓝[<] 2) (𝓝 1) := by
  have hden : Tendsto (fun α : ℝ ↦ 2 * Real.Gamma (2 - α / 2)) (𝓝[<] 2) (𝓝 2) := by
    simpa using tendsto_const_nhds.mul tendsto_gamma_two_sub_half
  have hlim : Tendsto (fun α : ℝ ↦ α / (2 * Real.Gamma (2 - α / 2))) (𝓝[<] 2) (𝓝 1) := by
    have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (2 : ℝ)))).div hden two_ne_zero
    norm_num at h; exact h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α < 2)
  have hs : 1 - α / 2 ≠ 0 := by linarith
  have hgam : Real.Gamma (2 - α / 2) = (1 - α / 2) * Real.Gamma (1 - α / 2) := by
    simpa [show 2 - α / 2 = (1 - α / 2) + 1 by ring] using Real.Gamma_add_one hs
  rw [unitSubordinatorConst_def, hgam, show 2 - α = 2 * (1 - α / 2) by ring]
  field_simp [hs]

end SubordinatorConstant

/-! ### 2. Two-Sided Wiener Space, Sublinear Growth, and Moment Bounds -/

section TwoSidedWienerMoments

private lemma continuous_toNNReal_real : Continuous Real.toNNReal :=
  (continuous_id.max continuous_const).subtype_mk _

/-- Glues two independent one-sided paths $(p_1, p_2) \in C(\mathbb{R}_{\ge 0}, \mathbb{R})^2$ into
a two-sided continuous path on $\mathbb{R}$ vanishing at $0$, given by $p_1(t) - p_1(0)$ for
$t \ge 0$ and $p_2(-t) - p_2(0)$ for $t \le 0$. -/
def glueTwoSidedWiener (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t ↦ (p.1 t.toNNReal - p.1 0) + (p.2 (-t).toNNReal - p.2 0),
    ((p.1.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)).sub
      continuous_const).add ((p.2.continuous.comp
      (((continuous_id.max continuous_const).subtype_mk _).comp continuous_neg)).sub
      continuous_const)⟩

lemma glueTwoSidedWiener_def (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    glueTwoSidedWiener p =
      ⟨fun t ↦ (p.1 t.toNNReal - p.1 0) + (p.2 (-t).toNNReal - p.2 0),
        ((p.1.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)).sub
          continuous_const).add ((p.2.continuous.comp
          (((continuous_id.max continuous_const).subtype_mk _).comp continuous_neg)).sub
          continuous_const)⟩ := by rfl

@[simp]
lemma glueTwoSidedWiener_apply (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) (t : ℝ) :
    glueTwoSidedWiener p t = (p.1 t.toNNReal - p.1 0) + (p.2 (-t).toNNReal - p.2 0) := by rfl

lemma glueTwoSidedWiener_zero (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
    glueTwoSidedWiener p 0 = 0 := by simp

lemma glueTwoSidedWiener_of_nonneg (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    glueTwoSidedWiener p t = p.1 ⟨t, ht⟩ - p.1 0 := by
  simp [show t.toNNReal = ⟨t, ht⟩ from Subtype.ext (Real.coe_toNNReal t ht),
    Real.toNNReal_of_nonpos (neg_nonpos.mpr ht)]

lemma glueTwoSidedWiener_of_nonpos (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) {t : ℝ} (ht : t ≤ 0) :
    glueTwoSidedWiener p t = p.2 ⟨-t, neg_nonneg.mpr ht⟩ - p.2 0 := by
  simp [Real.toNNReal_of_nonpos ht,
    show (-t).toNNReal = ⟨-t, neg_nonneg.mpr ht⟩ from
      Subtype.ext (Real.coe_toNNReal (-t) (neg_nonneg.mpr ht))]

theorem continuous_glueTwoSidedWiener : Continuous glueTwoSidedWiener :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    change Continuous fun q : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × ℝ ↦
      (q.1.1 q.2.toNNReal - q.1.1 0) + (q.1.2 (-q.2).toNNReal - q.1.2 0)
    exact ((continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_toNNReal_real.comp continuous_snd))).sub
      (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const))).add
      ((continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_toNNReal_real.comp continuous_snd.neg))).sub
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const)))

theorem measurable_glueTwoSidedWiener : Measurable glueTwoSidedWiener :=
  continuous_glueTwoSidedWiener.measurable

/-- Two-sided canonical Wiener measure $\mu_{\mathbb{W}}$ on $C(\mathbb{R}, \mathbb{R})$. -/
noncomputable def twoSidedWienerMeasure : Measure C(ℝ, ℝ) :=
  (canonicalWienerMeasure.prod canonicalWienerMeasure).map glueTwoSidedWiener

lemma twoSidedWienerMeasure_def :
    twoSidedWienerMeasure =
      (canonicalWienerMeasure.prod canonicalWienerMeasure).map glueTwoSidedWiener := by rfl

instance instIsProbabilityMeasureTwoSidedWienerMeasure :
    IsProbabilityMeasure twoSidedWienerMeasure :=
  ⟨by rw [twoSidedWienerMeasure_def, Measure.map_apply measurable_glueTwoSidedWiener .univ,
    preimage_univ, measure_univ]⟩

/-- Almost every path under `twoSidedWienerMeasure` vanishes at time $0$. -/
theorem ae_eval_zero_twoSidedWienerMeasure : ∀ᵐ ω ∂twoSidedWienerMeasure, ω 0 = 0 := by
  rw [twoSidedWienerMeasure_def, ae_map_iff measurable_glueTwoSidedWiener.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
  exact Filter.Eventually.of_forall glueTwoSidedWiener_zero

private lemma ae_sublinear_canonicalWienerMeasure {γ : ℝ} (hγ : 1 / 2 < γ) :
    ∀ᵐ ω ∂canonicalWienerMeasure,
      Tendsto (fun t : ℝ≥0 ↦ (ω t - ω 0) / (t : ℝ) ^ γ) atTop (𝓝 0) := by
  let β : ℝ := min (1 / 4) ((γ - 1 / 2) / 2)
  have hβ0 : 0 < β := lt_min (by norm_num) (by linarith)
  have hβ4 : β ≤ 1 / 4 := min_le_left _ _
  have hβ_le : β ≤ (γ - 1 / 2) / 2 := min_le_right _ _
  have hδ0 : 0 < (1 / 2 : ℝ) - β := by linarith
  have hδ_lt : (1 / 2 : ℝ) - β < 1 / 2 := by linarith
  have hexp_neg : 1 - ((1 / 2 : ℝ) - β) - γ < 0 := by linarith
  let δ : ℝ := 1 / 2 - β
  let W (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ := ω t - ω 0
  have hW_pre : IsPreBrownianReal W canonicalWienerMeasure :=
    isPreBrownianReal_eval_canonicalWienerMeasure.congr fun t ↦ by
      filter_upwards [isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero] with ω h0
      simp [W, h0]
  have hW : IsBrownianReal W canonicalWienerMeasure :=
    ⟨hW_pre, Filter.Eventually.of_forall fun ω ↦ ω.continuous.sub continuous_const⟩
  let Y := timeInvertedProcess W
  have hY : IsBrownianReal Y canonicalWienerMeasure := hW.timeInvertedProcess fun t ↦
    ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval 0)).stronglyMeasurable
  have hrat : ∀ᵐ ω ∂canonicalWienerMeasure,
      ∀ q : ℚ, Y (q : ℝ).toNNReal ω = hY.toIsPreBrownianReal.mk Y (q : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦ hY.toIsPreBrownianReal.ae_eq_mk (q : ℝ).toNNReal
  have hdense : DenseRange (fun q : ℚ ↦ (q : ℝ).toNNReal) :=
    Metric.denseRange_iff.mpr fun s ε hε ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (s : ℝ) hε)
      refine ⟨q, ?_⟩
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (s.2.trans hq1.le), abs_sub_comm,
        abs_of_pos (sub_pos.mpr hq1)]
      linarith
  filter_upwards [hY.cont, hrat] with ω hYcont hYZ_rat
  have hYZ : (Y · ω) = (hY.toIsPreBrownianReal.mk Y · ω) :=
    hdense.equalizer hYcont (hY.toIsPreBrownianReal.continuous_mk ω) (funext hYZ_rat)
  obtain ⟨C, hC⟩ := memHolderOn_iff.mp
    (hY.toIsPreBrownianReal.memHolderOn_mk_Icc ω (γ := NNReal.mk δ hδ0.le) hδ0 hδ_lt 1)
  have htend_bound : Tendsto (fun t : ℝ≥0 ↦ (C : ℝ) * (t : ℝ) ^ (1 - δ - γ)) atTop (𝓝 0) := by
    have hrp : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) ^ (1 - δ - γ)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp
        (NNReal.tendsto_coe_atTop.mpr tendsto_id)).congr fun t ↦ by
          simp only [Function.comp_apply, id_eq, neg_neg]; rfl
    simpa only [mul_zero] using (tendsto_const_nhds (x := (C : ℝ))).mul hrp
  refine squeeze_zero_norm' ?_ htend_bound
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (zero_lt_one.trans_le ht1)
  have hinv_mem : (1 / t : ℝ≥0) ∈ Icc (0 : ℝ≥0) 1 :=
    ⟨bot_le, by simpa [one_div] using inv_le_one_of_one_le₀ ht1⟩
  have hhold := hC.dist_le hinv_mem ⟨bot_le, zero_le_one⟩
  rw [← congr_fun hYZ (1 / t), ← congr_fun hYZ 0] at hhold
  dsimp only [Y] at hhold
  rw [timeInvertedProcess_zero, timeInvertedProcess_def, one_div_one_div t, Real.dist_eq, sub_zero,
    NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _),
    show ((1 / t : ℝ≥0) : ℝ) = (t : ℝ)⁻¹ by simp [one_div],
    show ((NNReal.mk δ hδ0.le : ℝ≥0) : ℝ) = δ from rfl, abs_mul,
    abs_of_pos (inv_pos.mpr ht_pos), Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le] at hhold
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht_pos γ),
    div_le_iff₀ (Real.rpow_pos_of_pos ht_pos γ)]
  have hmul_t := mul_le_mul_of_nonneg_left hhold ht_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul_t
  calc |W t ω|
      ≤ (t : ℝ) * ((C : ℝ) * (t : ℝ) ^ (-δ)) := hmul_t
    _ = (C : ℝ) * ((t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (-δ)) := by rw [Real.rpow_one]; ring
    _ = (C : ℝ) * (t : ℝ) ^ (1 - δ - γ) * (t : ℝ) ^ γ := by
        rw [mul_assoc, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; ring_nf

private lemma measurableSet_tendsto_div_rpow_of_isRightContinuous {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → ℝ → ℝ} (γ : ℝ) (hmeas : ∀ q : ℚ, Measurable fun ω ↦ F ω q)
    (hrc : ∀ ω, IsRightContinuous (F ω)) :
    MeasurableSet {ω | Tendsto (fun t : ℝ ↦ F ω t / |t| ^ γ) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ F ω t / |t| ^ γ) atBot (𝓝 0)} := by
  let S_top : Set Ω := ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (q : ℚ) (_ : (N + 1 : ℝ) ≤ (q : ℝ)),
    {ω | |F ω q / |(q : ℝ)| ^ γ| ≤ ((k : ℝ) + 1)⁻¹}
  let S_bot : Set Ω := ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (q : ℚ) (_ : (q : ℝ) ≤ -(N + 1 : ℝ)),
    {ω | |F ω q / |(q : ℝ)| ^ γ| ≤ ((k : ℝ) + 1)⁻¹}
  have hm_top : MeasurableSet S_top :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (continuous_abs.measurable.comp ((hmeas q).div_const _)) measurable_const
  have hm_bot : MeasurableSet S_bot :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (continuous_abs.measurable.comp ((hmeas q).div_const _)) measurable_const
  have heq : {ω | Tendsto (fun t : ℝ ↦ F ω t / |t| ^ γ) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ F ω t / |t| ^ γ) atBot (𝓝 0)} = S_top ∩ S_bot := by
    ext ω
    simp only [S_top, S_bot, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨htop, hbot⟩
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨R, hR⟩ := eventually_atTop.mp
          (Metric.tendsto_nhds.mp htop ((k : ℝ) + 1)⁻¹ (by positivity))
        refine ⟨⌈max R 0⌉₊, fun q hq ↦ ?_⟩
        have hqR := hR q ((le_max_left R 0).trans ((Nat.le_ceil _).trans (by linarith)))
        rw [Real.dist_eq, sub_zero] at hqR; exact hqR.le
      · obtain ⟨R, hR⟩ := eventually_atBot.mp
          (Metric.tendsto_nhds.mp hbot ((k : ℝ) + 1)⁻¹ (by positivity))
        refine ⟨⌈max (-R) 0⌉₊, fun q hq ↦ ?_⟩
        have h1 : -R ≤ (⌈max (-R) 0⌉₊ : ℝ) := (le_max_left (-R) 0).trans (Nat.le_ceil _)
        have hqR := hR q (by linarith)
        rw [Real.dist_eq, sub_zero] at hqR; exact hqR.le
    · rintro ⟨htop, hbot⟩
      have hrc_abs (t : ℝ) (ht : t ≠ 0) :
          ContinuousWithinAt (fun s : ℝ ↦ |F ω s / |s| ^ γ|) (Ioi t) t := by
        have hpow_cont : ContinuousAt (fun s : ℝ ↦ |s| ^ γ) t :=
          continuous_abs.continuousAt.rpow continuousAt_const (Or.inl (abs_ne_zero.mpr ht))
        exact continuous_abs.continuousWithinAt.comp
          ((hrc ω t).div hpow_cont.continuousWithinAt
            (Real.rpow_pos_of_pos (abs_pos.mpr ht) γ).ne') (mapsTo_univ _ _)
      refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_atTop.mpr ?_,
        Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_atBot.mpr ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := htop k
        refine ⟨(N + 1 : ℝ), fun t ht ↦ lt_of_le_of_lt ?_ (by simpa [one_div] using hk)⟩
        rw [Real.dist_eq, sub_zero]
        by_contra hgt; push Not at hgt
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hrc_abs t (by linarith [Nat.cast_nonneg (α := ℝ) N])).eventually (Ioi_mem_nhds hgt))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
        exact not_le_of_gt (hsub ⟨by rw [Metric.mem_ball, Real.dist_eq,
          abs_of_pos (sub_pos.mpr hq1)]; linarith, hq1⟩) (hN q (ht.trans hq1.le))
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := hbot k
        refine ⟨-(N + 2 : ℝ), fun t ht ↦ lt_of_le_of_lt ?_ (by simpa [one_div] using hk)⟩
        rw [Real.dist_eq, sub_zero]
        by_contra hgt; push Not at hgt
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hrc_abs t (by linarith [Nat.cast_nonneg (α := ℝ) N])).eventually (Ioi_mem_nhds hgt))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t (lt_min hδ zero_lt_one))
        exact not_le_of_gt (hsub ⟨by rw [Metric.mem_ball, Real.dist_eq,
          abs_of_pos (sub_pos.mpr hq1)]; linarith [min_le_left δ 1], hq1⟩)
          (hN q (by linarith [min_le_right δ 1]))
  exact heq ▸ hm_top.inter hm_bot

/-- Sublinear sample-path growth at $\pm\infty$ under `twoSidedWienerMeasure`: for every
$\gamma > 1/2$, almost surely $\lim_{|t| \to \infty} \omega(t) / |t|^\gamma = 0$. -/
theorem ae_sublinear_twoSidedWienerMeasure {γ : ℝ} (hγ : 1 / 2 < γ) :
    ∀ᵐ ω ∂twoSidedWienerMeasure,
      Tendsto (fun t : ℝ ↦ ω t / |t| ^ γ) (Filter.cocompact ℝ) (𝓝 0) := by
  have hcocomp (ω : C(ℝ, ℝ)) :
      Tendsto (fun t : ℝ ↦ ω t / |t| ^ γ) (Filter.cocompact ℝ) (𝓝 0) ↔
        Tendsto (fun t : ℝ ↦ ω t / |t| ^ γ) atTop (𝓝 0) ∧
          Tendsto (fun t : ℝ ↦ ω t / |t| ^ γ) atBot (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup, and_comm]
  simp_rw [hcocomp]
  have hmS := measurableSet_tendsto_div_rpow_of_isRightContinuous (Ω := C(ℝ, ℝ)) γ
    (fun q ↦ ContinuousMap.measurable_eval (q : ℝ)) (fun ω ↦ ω.continuous.isRightContinuous)
  rw [twoSidedWienerMeasure_def, ae_map_iff measurable_glueTwoSidedWiener.aemeasurable hmS]
  have h1 := QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (μ := canonicalWienerMeasure)
      (ν := canonicalWienerMeasure)) (ae_sublinear_canonicalWienerMeasure hγ)
  have h2 := QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd (μ := canonicalWienerMeasure)
      (ν := canonicalWienerMeasure)) (ae_sublinear_canonicalWienerMeasure hγ)
  filter_upwards [h1, h2] with p hp1 hp2
  refine ⟨?_, ?_⟩
  · have ht_nn : Tendsto Real.toNNReal atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ eventually_ge_atTop (b : ℝ) |>.mono fun t ht ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ((NNReal.coe_nonneg b).trans ht)]; exact ht
    refine (hp1.comp ht_nn).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [glueTwoSidedWiener_of_nonneg p ht, abs_of_nonneg ht]
    have htn : t.toNNReal = ⟨t, ht⟩ := Subtype.ext (Real.coe_toNNReal t ht)
    simp only [Function.comp_apply, htn]; rfl
  · have ht_neg : Tendsto (fun t : ℝ ↦ (-t).toNNReal) atBot atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ eventually_le_atBot (-(b : ℝ)) |>.mono fun t ht ↦ by
        have hnt : 0 ≤ -t := by linarith [NNReal.coe_nonneg b]
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal (-t) hnt]; linarith
    refine (hp2.comp ht_neg).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    rw [glueTwoSidedWiener_of_nonpos p ht, abs_of_nonpos ht]
    have htn : (-t).toNNReal = ⟨-t, neg_nonneg.mpr ht⟩ :=
      Subtype.ext (Real.coe_toNNReal (-t) (neg_nonneg.mpr ht))
    simp only [Function.comp_apply, htn]; rfl

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by positivity) h1 hp.le
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]

private lemma rpow_le_one_add {x r : ℝ} (hx : 0 ≤ x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    x ^ r ≤ 1 + x := by
  rcases le_or_gt x 1 with h | h
  · exact (Real.rpow_le_one hx h hr0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le h.le hr1).trans (by rw [Real.rpow_one]; linarith)

private lemma continuous_sSup_abs_diff {A : Set ℝ} (hA : A.Nonempty) {B : ℝ}
    {u v : ℝ → ℝ} (hu : ∀ t ∈ A, u t ∈ Icc (-B) B) (hv : ∀ t ∈ A, v t ∈ Icc (-B) B) :
    Continuous fun ω : C(ℝ, ℝ) ↦ sSup ((fun t ↦ |ω (u t) - ω (v t)|) '' A) := by
  let K : Set ℝ := Icc (-B) B
  have : Nonempty A := hA.to_subtype
  have hbdd (ω : C(ℝ, ℝ)) : BddAbove (range fun t : A ↦ |ω (u t) - ω (v t)|) := by
    refine ⟨2 * ‖ω.restrict K‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 : |ω (u t)| ≤ ‖ω.restrict K‖ :=
      ContinuousMap.norm_coe_le_norm (ω.restrict K) ⟨u t, hu t t.2⟩
    have h2 : |ω (v t)| ≤ ‖ω.restrict K‖ :=
      ContinuousMap.norm_coe_le_norm (ω.restrict K) ⟨v t, hv t t.2⟩
    linarith [abs_sub (ω (u t)) (ω (v t))]
  have hlip (ω₁ ω₂ : C(ℝ, ℝ)) :
      dist (sSup ((fun t ↦ |ω₁ (u t) - ω₁ (v t)|) '' A))
        (sSup ((fun t ↦ |ω₂ (u t) - ω₂ (v t)|) '' A)) ≤
        2 * dist (ω₁.restrict K) (ω₂.restrict K) := by
    rw [sSup_image', sSup_image', Real.dist_eq, dist_eq_norm]
    have hle (ω ω' : C(ℝ, ℝ)) :
        (⨆ t : A, |ω (u t) - ω (v t)|) ≤
          (⨆ t : A, |ω' (u t) - ω' (v t)|) + 2 * ‖ω.restrict K - ω'.restrict K‖ :=
      ciSup_le fun t ↦ by
        have hd1 : |ω (u t) - ω' (u t)| ≤ ‖ω.restrict K - ω'.restrict K‖ :=
          ContinuousMap.norm_coe_le_norm (ω.restrict K - ω'.restrict K) ⟨u t, hu t t.2⟩
        have hd2 : |ω (v t) - ω' (v t)| ≤ ‖ω.restrict K - ω'.restrict K‖ :=
          ContinuousMap.norm_coe_le_norm (ω.restrict K - ω'.restrict K) ⟨v t, hv t t.2⟩
        have h_eq : ω (u t) - ω (v t) =
          (ω' (u t) - ω' (v t)) + (ω (u t) - ω' (u t)) - (ω (v t) - ω' (v t)) := by ring
        linarith [h_eq ▸ abs_sub ((ω' (u t) - ω' (v t)) + (ω (u t) - ω' (u t)))
          (ω (v t) - ω' (v t)), abs_add_le (ω' (u t) - ω' (v t)) (ω (u t) - ω' (u t)),
          le_ciSup (hbdd ω') t]
    exact abs_le.mpr ⟨by have h := hle ω₂ ω₁; rw [norm_sub_rev] at h; linarith,
      by linarith [hle ω₁ ω₂]⟩
  rw [continuous_iff_continuousAt]
  intro ω; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hcont := (ContinuousMap.continuous_restrict K).continuousAt (x := ω).tendsto
  rw [Metric.tendsto_nhds] at hcont
  filter_upwards [hcont (ε / 3) (by positivity)] with ω' hω'
  exact lt_of_le_of_lt (hlip ω' ω) (by linarith)

private lemma continuous_sSup_abs_Icc {R : ℝ} (hR : 0 ≤ R) :
    Continuous fun ω : C(ℝ, ℝ) ↦ sSup ((fun u ↦ |ω u|) '' Icc (-R) R) := by
  let K : Set ℝ := Icc (-R) R
  have hne : (Icc (-R) R).Nonempty := ⟨0, by linarith, hR⟩
  have : Nonempty K := hne.to_subtype
  have hbdd (ω : C(ℝ, ℝ)) : BddAbove (range fun u : K ↦ |ω u|) :=
    ⟨‖ω.restrict K‖, by rintro _ ⟨u, rfl⟩; exact ContinuousMap.norm_coe_le_norm (ω.restrict K) u⟩
  rw [continuous_iff_continuousAt]
  intro ω; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hcont := (ContinuousMap.continuous_restrict K).continuousAt (x := ω).tendsto
  rw [Metric.tendsto_nhds] at hcont
  filter_upwards [hcont (ε / 2) (by positivity)] with ω' hω'
  rw [sSup_image', sSup_image', Real.dist_eq, abs_lt]
  rw [dist_eq_norm] at hω'
  have hle (f g : C(ℝ, ℝ)) :
      (⨆ u : K, |f u|) ≤ (⨆ u : K, |g u|) + ‖f.restrict K - g.restrict K‖ :=
    ciSup_le fun u ↦ by
      have hd : |f u - g u| ≤ ‖f.restrict K - g.restrict K‖ :=
        ContinuousMap.norm_coe_le_norm (f.restrict K - g.restrict K) u
      linarith [show |f u| ≤ |g u| + |f u - g u| by simpa using abs_add_le (g u) (f u - g u),
        le_ciSup (hbdd g) u]
  exact ⟨by have h := hle ω ω'; rw [norm_sub_rev] at h; linarith, by linarith [hle ω' ω]⟩

private lemma integral_prod_add_diag {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Integrable g μ) :
    ∫ z : α × α, (g z.1 + g z.2) ∂(μ.prod μ) = 2 * ∫ x, g x ∂μ := by
  rw [integral_add (hg.comp_fst μ) (hg.comp_snd μ),
    integral_prod _ (hg.comp_fst μ), integral_prod _ (hg.comp_snd μ)]
  simp only [integral_const, probReal_univ, one_smul]; ring

private lemma sup_moment_twoSidedWiener {p : ℝ} (hp : 0 < p) :
    ∃ C_sup > 0, ∀ R : ℝ, 0 ≤ R →
      Integrable (fun ω : C(ℝ, ℝ) ↦
          (sSup ((fun u ↦ |ω u|) '' Icc (-R) R)) ^ p) twoSidedWienerMeasure ∧
      ∫ ω : C(ℝ, ℝ), (sSup ((fun u ↦ |ω u|) '' Icc (-R) R)) ^ p
          ∂twoSidedWienerMeasure ≤ C_sup * R ^ (p / 2) := by
  let C_sup : ℝ := 4 * (4 : ℝ) ^ p * stdGaussianAbsMoment p + 1
  have hC_pos : 0 < C_sup := by
    have := stdGaussianAbsMoment_pos (by linarith : (-1 : ℝ) < p); positivity
  refine ⟨C_sup, hC_pos, fun R hR ↦ ?_⟩
  have hcont_sup : Continuous fun ω : C(ℝ, ℝ) ↦ (sSup ((fun u ↦ |ω u|) '' Icc (-R) R)) ^ p :=
    (continuous_sSup_abs_Icc hR).rpow_const fun _ ↦ Or.inr hp.le
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hae0 : (fun ω : C(ℝ, ℝ) ↦ (sSup ((fun u ↦ |ω u|) '' Icc (-0) 0)) ^ p) =ᵐ[
        twoSidedWienerMeasure] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_eval_zero_twoSidedWienerMeasure] with ω h0
      simp [h0, Real.zero_rpow hp.ne']
    refine ⟨(integrable_const 0).congr hae0.symm, ?_⟩
    rw [integral_congr_ae hae0, integral_zero, Real.zero_rpow (by positivity), mul_zero]
  · let Rnn : ℝ≥0 := ⟨R, hR_pos.le⟩
    have hRnn_pos : 0 < Rnn := Subtype.mk_lt_mk.mpr hR_pos
    let Wp (t : ℝ≥0) (q : C(ℝ≥0, ℝ)) : ℝ := q t - q 0
    let Wm (t : ℝ≥0) (q : C(ℝ≥0, ℝ)) : ℝ := -(q t - q 0)
    have hWp_pre : IsPreBrownianReal Wp canonicalWienerMeasure :=
      isPreBrownianReal_eval_canonicalWienerMeasure.congr fun t ↦ by
        filter_upwards [isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero]
          with q h0; simp [Wp, h0]
    have hrun_moment {W : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} (hW : IsPreBrownianReal W canonicalWienerMeasure)
        (hc : ∀ q, Continuous (W · q)) (h0 : ∀ q, W 0 q = 0)
        (hsm : ∀ t, StronglyMeasurable (W t)) :
        Integrable (fun q ↦ (processRunningMax W Rnn q) ^ p) canonicalWienerMeasure ∧
          ∫ q, (processRunningMax W Rnn q) ^ p ∂canonicalWienerMeasure =
            stdGaussianAbsMoment p * R ^ (p / 2) := by
      have hlawM :=
        (hW.isFilteredPreBrownianReal_natural hsm).hasLaw_processRunningMax_foldedNormalMeasure
          hc h0 hRnn_pos
      have hfn : TauCeti.Probability.foldedNormalMeasure 0 √R =
          (gaussianReal 0 Rnn).map (|·|) := by
        rw [TauCeti.Probability.foldedNormalMeasure_of_scale_pos (Real.sqrt_pos.mpr hR_pos)]
        congr 2; ext; simp [Rnn, Real.sq_sqrt hR_pos.le, max_eq_left hR_pos.le]; rfl
      rw [show √(Rnn : ℝ) = √R from rfl, hfn] at hlawM
      have hM_nn (q : C(ℝ≥0, ℝ)) : 0 ≤ processRunningMax W Rnn q :=
        h0 q ▸ le_processRunningMax_of_mem_Icc (hc q) ⟨bot_le, Rnn.2⟩
      let φ : ℝ → ℝ := fun x ↦ |x| ^ p
      have hφ_cont : Continuous φ := continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
      have h_int_map : Integrable φ ((gaussianReal 0 Rnn).map (|·|)) :=
        (integrable_map_measure hφ_cont.aestronglyMeasurable
          continuous_abs.measurable.aemeasurable).mpr
          (by simpa [Function.comp_def, φ] using integrable_abs_rpow_gaussianReal Rnn hp.le)
      have h_int_comp : Integrable (φ ∘ processRunningMax W Rnn) canonicalWienerMeasure :=
        (integrable_map_measure hφ_cont.aestronglyMeasurable hlawM.aemeasurable).mp
          (hlawM.map_eq.symm ▸ h_int_map)
      have h_eq_M : (fun q ↦ (processRunningMax W Rnn q) ^ p) = φ ∘ processRunningMax W Rnn :=
        funext fun q ↦ by simp [φ, abs_of_nonneg (hM_nn q)]
      have hdist : dist (0 : ℝ≥0) Rnn = R := by
        rw [NNReal.dist_eq, NNReal.coe_zero, zero_sub, abs_neg]
        exact abs_of_pos hR_pos
      refine ⟨h_eq_M ▸ h_int_comp, ?_⟩
      calc ∫ q, (processRunningMax W Rnn q) ^ p ∂canonicalWienerMeasure
          = ∫ q, φ (processRunningMax W Rnn q) ∂canonicalWienerMeasure :=
              integral_congr_ae (.of_forall fun q ↦ by simp [φ, abs_of_nonneg (hM_nn q)])
        _ = ∫ x, φ x ∂(canonicalWienerMeasure.map (processRunningMax W Rnn)) :=
              (integral_map hlawM.aemeasurable hφ_cont.aestronglyMeasurable).symm
        _ = ∫ x, φ |x| ∂(gaussianReal 0 Rnn) := by
              rw [hlawM.map_eq]
              exact integral_map continuous_abs.measurable.aemeasurable hφ_cont.aestronglyMeasurable
        _ = ∫ q, |W Rnn q| ^ p ∂canonicalWienerMeasure := by
              simp only [φ, abs_abs, ← (hW.hasLaw_eval Rnn).map_eq]
              exact integral_map (hW.hasLaw_eval Rnn).aemeasurable hφ_cont.aestronglyMeasurable
        _ = stdGaussianAbsMoment p * R ^ (p / 2) := by
              simpa [h0, hdist] using hW.integral_abs_sub_rpow hp 0 Rnn
    have hWm_pre : IsPreBrownianReal Wm canonicalWienerMeasure := hWp_pre.neg
    have hm1 := hrun_moment hWp_pre (fun q ↦ q.continuous.sub continuous_const)
      (fun q ↦ sub_self _) (fun t ↦ ((ContinuousMap.measurable_eval t).sub
        (ContinuousMap.measurable_eval 0)).stronglyMeasurable)
    have hm2 := hrun_moment hWm_pre (fun q ↦ (q.continuous.sub continuous_const).neg)
      (fun q ↦ by simp [Wm]) (fun t ↦ ((ContinuousMap.measurable_eval t).sub
        (ContinuousMap.measurable_eval 0)).neg.stronglyMeasurable)
    have hWp_nn (q : C(ℝ≥0, ℝ)) : 0 ≤ processRunningMax Wp Rnn q :=
      (sub_self (q 0)) ▸ le_processRunningMax_of_mem_Icc
        (q.continuous.sub continuous_const) ⟨bot_le, Rnn.2⟩
    have hWm_nn (q : C(ℝ≥0, ℝ)) : 0 ≤ processRunningMax Wm Rnn q :=
      (show Wm 0 q = 0 by simp [Wm]) ▸ le_processRunningMax_of_mem_Icc
        ((q.continuous.sub continuous_const).neg) ⟨bot_le, Rnn.2⟩
    let M1 (q : C(ℝ≥0, ℝ)) : ℝ := processRunningMax Wp Rnn q + processRunningMax Wm Rnn q
    have hM1_nn (q : C(ℝ≥0, ℝ)) : 0 ≤ M1 q := add_nonneg (hWp_nn q) (hWm_nn q)
    have hM1_int : Integrable (fun q ↦ (M1 q) ^ p) canonicalWienerMeasure := by
      have hmp1 : Measurable (processRunningMax Wp Rnn) :=
        measurable_processRunningMax (fun s ↦ (ContinuousMap.measurable_eval s).sub
          (ContinuousMap.measurable_eval 0)) (fun q ↦ q.continuous.sub continuous_const) Rnn
      have hmp2 : Measurable (processRunningMax Wm Rnn) :=
        measurable_processRunningMax (fun s ↦ ((ContinuousMap.measurable_eval s).sub
          (ContinuousMap.measurable_eval 0)).neg)
          (fun q ↦ (q.continuous.sub continuous_const).neg) Rnn
      refine ((hm1.1.add hm2.1).const_mul ((2 : ℝ) ^ p)).mono'
        ((hmp1.add hmp2).pow_const p).aestronglyMeasurable (.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM1_nn q) p)]
      exact add_rpow_le_two_rpow_mul (hWp_nn q) (hWm_nn q) hp
    have hM1_le : ∫ q, (M1 q) ^ p ∂canonicalWienerMeasure ≤
        2 * (2 : ℝ) ^ p * stdGaussianAbsMoment p * R ^ (p / 2) := by
      calc ∫ q, (M1 q) ^ p ∂canonicalWienerMeasure
          ≤ ∫ q, (2 : ℝ) ^ p * ((processRunningMax Wp Rnn q) ^ p +
              (processRunningMax Wm Rnn q) ^ p) ∂canonicalWienerMeasure :=
            integral_mono hM1_int ((hm1.1.add hm2.1).const_mul _) fun q ↦
              add_rpow_le_two_rpow_mul (hWp_nn q) (hWm_nn q) hp
        _ = 2 * (2 : ℝ) ^ p * stdGaussianAbsMoment p * R ^ (p / 2) := by
            rw [integral_const_mul, integral_add hm1.1 hm2.1, hm1.2, hm2.2]; ring
    let Q := canonicalWienerMeasure.prod canonicalWienerMeasure
    let Dom (z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : ℝ := (2 : ℝ) ^ p * ((M1 z.1) ^ p + (M1 z.2) ^ p)
    have hDom_int : Integrable Dom Q :=
      ((hM1_int.comp_fst canonicalWienerMeasure).add
        (hM1_int.comp_snd canonicalWienerMeasure)).const_mul ((2 : ℝ) ^ p)
    have hsup_nn_z (z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
        0 ≤ sSup ((fun u ↦ |glueTwoSidedWiener z u|) '' Icc (-R) R) :=
      le_csSup_of_le ⟨‖(glueTwoSidedWiener z).restrict (Icc (-R) R)‖, by
        rintro _ ⟨v, hv, rfl⟩
        exact ContinuousMap.norm_coe_le_norm
          ((glueTwoSidedWiener z).restrict (Icc (-R) R)) ⟨v, hv⟩⟩
        ⟨0, ⟨by linarith, hR_pos.le⟩, rfl⟩ (abs_nonneg _)
    have hpt_le (z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
        (sSup ((fun u ↦ |glueTwoSidedWiener z u|) '' Icc (-R) R)) ^ p ≤ Dom z := by
      have hsup : sSup ((fun u ↦ |glueTwoSidedWiener z u|) '' Icc (-R) R) ≤ M1 z.1 + M1 z.2 := by
        refine csSup_le ⟨|glueTwoSidedWiener z 0|, 0, ⟨by linarith, hR_pos.le⟩, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩; dsimp only
        have habs_q (q : C(ℝ≥0, ℝ)) {s : ℝ≥0} (hs : s ≤ Rnn) : |q s - q 0| ≤ M1 q := by
          have h1 := le_processRunningMax_of_mem_Icc (X := Wp)
            (q.continuous.sub continuous_const) ⟨bot_le, hs⟩
          have h2 := le_processRunningMax_of_mem_Icc (X := Wm)
            ((q.continuous.sub continuous_const).neg) ⟨bot_le, hs⟩
          exact abs_le.mpr ⟨by dsimp [Wm] at h2; linarith [hWp_nn q],
            by dsimp [Wp] at h1; linarith [hWm_nn q]⟩
        rcases le_total 0 u with hu0 | hu0
        · rw [glueTwoSidedWiener_of_nonneg z hu0]
          have hs : (⟨u, hu0⟩ : ℝ≥0) ≤ Rnn := Subtype.mk_le_mk.mpr hu.2
          linarith [habs_q z.1 hs, hM1_nn z.2]
        · rw [glueTwoSidedWiener_of_nonpos z hu0]
          have hs : (⟨-u, neg_nonneg.mpr hu0⟩ : ℝ≥0) ≤ Rnn :=
            Subtype.mk_le_mk.mpr (by linarith [hu.1])
          linarith [habs_q z.2 hs, hM1_nn z.1]
      exact (Real.rpow_le_rpow (hsup_nn_z z) hsup hp.le).trans
        (add_rpow_le_two_rpow_mul (hM1_nn z.1) (hM1_nn z.2) hp)
    have hf_int_Q : Integrable (fun z ↦
        (sSup ((fun u ↦ |glueTwoSidedWiener z u|) '' Icc (-R) R)) ^ p) Q := by
      refine hDom_int.mono'
        (hcont_sup.comp continuous_glueTwoSidedWiener).measurable.aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hsup_nn_z z) p)]; exact hpt_le z
    have hf_int : Integrable (fun ω : C(ℝ, ℝ) ↦
        (sSup ((fun u ↦ |ω u|) '' Icc (-R) R)) ^ p) twoSidedWienerMeasure := by
      rw [twoSidedWienerMeasure_def]
      exact (integrable_map_measure hcont_sup.measurable.aestronglyMeasurable
        measurable_glueTwoSidedWiener.aemeasurable).mpr hf_int_Q
    refine ⟨hf_int, ?_⟩
    rw [twoSidedWienerMeasure_def, integral_map measurable_glueTwoSidedWiener.aemeasurable
      hcont_sup.measurable.aestronglyMeasurable]
    have h4 : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by
      rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
    calc ∫ z, (sSup ((fun u ↦ |glueTwoSidedWiener z u|) '' Icc (-R) R)) ^ p ∂Q
        ≤ ∫ z, Dom z ∂Q := integral_mono hf_int_Q hDom_int hpt_le
      _ = (2 : ℝ) ^ p * (2 * ∫ q, (M1 q) ^ p ∂canonicalWienerMeasure) := by
          dsimp only [Dom, Q]; rw [integral_const_mul, integral_prod_add_diag hM1_int]
      _ ≤ (2 : ℝ) ^ p * (2 * (2 * (2 : ℝ) ^ p * stdGaussianAbsMoment p * R ^ (p / 2))) := by
          gcongr
      _ = 4 * ((2 : ℝ) ^ p * (2 : ℝ) ^ p) * stdGaussianAbsMoment p * R ^ (p / 2) := by ring
      _ = 4 * (4 : ℝ) ^ p * stdGaussianAbsMoment p * R ^ (p / 2) := by rw [h4]
      _ ≤ C_sup * R ^ (p / 2) := by
          dsimp only [C_sup]; linarith [Real.rpow_nonneg hR_pos.le (p / 2)]

/-- Combined $L^p$ local $1/8$-Hölder time-change moment bound and running-supremum moment bound
under `twoSidedWienerMeasure` for $p \in (0, 2)$ and $T > 0$. -/
theorem exists_holder_and_sup_moment_twoSidedWiener {p T : ℝ} (hp : p ∈ Ioo (0 : ℝ) 2)
    (hT : 0 < T) :
    ∃ C > 0,
      (∀ ℓ : ℝ → ℝ, Monotone ℓ → ℓ 0 = 0 →
        Integrable (fun ω : C(ℝ, ℝ) ↦
            (sSup ((fun t ↦ |ω (ℓ t) - ω t|) '' Icc (-T) T)) ^ p)
          twoSidedWienerMeasure ∧
        ∫ ω : C(ℝ, ℝ), (sSup ((fun t ↦ |ω (ℓ t) - ω t|) '' Icc (-T) T)) ^ p
            ∂twoSidedWienerMeasure ≤
          C * ((sSup ((fun t ↦ |ℓ t - t|) '' Icc (-T) T)) ^ (p / 8) +
            (sSup ((fun t ↦ |ℓ t - t|) '' Icc (-T) T)) ^ (p / 2))) ∧
      (∀ R : ℝ, 0 ≤ R →
        Integrable (fun ω : C(ℝ, ℝ) ↦
            (sSup ((fun u ↦ |ω u|) '' Icc (-R) R)) ^ p)
          twoSidedWienerMeasure ∧
        ∫ ω : C(ℝ, ℝ), (sSup ((fun u ↦ |ω u|) '' Icc (-R) R)) ^ p
            ∂twoSidedWienerMeasure ≤ C * R ^ (p / 2)) := by
  obtain ⟨C_sup, hCsup_pos, hsup⟩ := sup_moment_twoSidedWiener hp.1
  let K : ℕ := ⌈T + 1⌉₊ + 1
  have hTK : T + 1 ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith [Nat.le_ceil (T + 1)]
  let D (n : ℕ) (q : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
    ⨆ k : Fin (K * 2 ^ n), edist (q ((k.1 : ℝ≥0) / 2 ^ n)) (q (((k.1 + 1 : ℕ) : ℝ≥0) / 2 ^ n))
  let S (q : C(ℝ≥0, ℝ)) : ℝ≥0∞ := ∑' n : ℕ, ((2 : ℝ≥0∞) ^ n) * D n q ^ (8 : ℝ)
  have hDm (n : ℕ) : Measurable (D n) :=
    Measurable.iSup fun k ↦
      (ContinuousMap.measurable_eval _).edist (ContinuousMap.measurable_eval _)
  have hSm : Measurable S := Measurable.tsum fun n ↦ ((hDm n).pow_const (8 : ℝ)).const_mul _
  have hKol := isPreBrownianReal_eval_canonicalWienerMeasure.isKolmogorovProcess
    (fun _ ↦ ContinuousMap.measurable_eval _) (p := 8) (by norm_num)
  have hS_lt_top : ∫⁻ q, S q ∂canonicalWienerMeasure < ⊤ := by
    rw [lintegral_tsum fun n ↦ ((hDm n).pow_const (8 : ℝ)).const_mul _ |>.aemeasurable]
    let M8 : ℝ≥0∞ := ((stdGaussianAbsMoment 8).toNNReal : ℝ≥0∞)
    have hterm (n : ℕ) : ∫⁻ q, ((2 : ℝ≥0∞) ^ n) * D n q ^ (8 : ℝ) ∂canonicalWienerMeasure ≤
        ((K : ℝ≥0∞) * M8) * ((4 : ℝ≥0∞)⁻¹) ^ n := by
      rw [lintegral_const_mul _ ((hDm n).pow_const (8 : ℝ))]
      have hb := hKol.lintegral_iSup_dyadic_edist_rpow_le K n
      rw [show (8 : ℝ) / 2 - 1 = (3 : ℕ) by norm_num, ENNReal.rpow_natCast] at hb
      have hmul : ((2 : ℝ≥0∞) ^ n) * ∫⁻ q, D n q ^ (8 : ℝ) ∂canonicalWienerMeasure ≤
          ((2 : ℝ≥0∞) ^ n) * ((K : ℝ≥0∞) * M8 * (((2 : ℝ≥0∞) ^ n)⁻¹ ^ 3)) := by gcongr
      refine hmul.trans_eq ?_
      have hpow : ((2 : ℝ≥0∞) ^ n) * (((2 : ℝ≥0∞) ^ n)⁻¹ ^ 3) = ((4 : ℝ≥0∞)⁻¹) ^ n := by
        rw [ENNReal.inv_pow, ← pow_mul, mul_comm n 3, pow_mul, ← mul_pow]
        congr 1
        rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul, ← ENNReal.inv_pow]; norm_num
      calc ((2 : ℝ≥0∞) ^ n) * ((K : ℝ≥0∞) * M8 * (((2 : ℝ≥0∞) ^ n)⁻¹ ^ 3))
          = ((K : ℝ≥0∞) * M8) * (((2 : ℝ≥0∞) ^ n) * (((2 : ℝ≥0∞) ^ n)⁻¹ ^ 3)) := by ac_rfl
        _ = ((K : ℝ≥0∞) * M8) * ((4 : ℝ≥0∞)⁻¹) ^ n := by rw [hpow]
    refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top K) ENNReal.coe_lt_top) ?_
    rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]; exact ENNReal.inv_lt_one.mpr (by norm_num)
  have hS_ae : ∀ᵐ q ∂canonicalWienerMeasure, S q < ⊤ := ae_lt_top hSm hS_lt_top.ne
  have hS_int : Integrable (fun q ↦ (S q).toReal) canonicalWienerMeasure :=
    integrable_toReal_of_lintegral_ne_top hSm.aemeasurable hS_lt_top.ne
  let A0 : ℝ := ((2 : ℝ) ^ (1 / 8 : ℝ) + 1) / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))
  have hA0_pos : 0 < A0 := div_pos (by positivity)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)))
  let C_hold : ℝ := (2 * A0) ^ p * (2 + 2 * ∫ q, (S q).toReal ∂canonicalWienerMeasure) + 1
  have hChold_pos : 0 < C_hold := by
    have : 0 ≤ ∫ q, (S q).toReal ∂canonicalWienerMeasure :=
      integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    positivity
  let C_big : ℝ := (2 : ℝ) ^ p * C_sup * (T + 1) ^ (p / 2)
  let C : ℝ := max C_sup (max C_hold C_big)
  refine ⟨C, lt_of_lt_of_le hCsup_pos (le_max_left _ _), fun ℓ hℓ_mono hℓ0 ↦ ?_, fun R hR ↦ ?_⟩
  · have hT_ne : (Icc (-T) T).Nonempty := ⟨0, by linarith, hT.le⟩
    let B : ℝ := max T (max |ℓ (-T)| |ℓ T|)
    have hℓ_in_B : ∀ t ∈ Icc (-T) T, ℓ t ∈ Icc (-B) B := fun t ht ↦ by
      have hb1 : |ℓ (-T)| ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      have hb2 : |ℓ T| ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      exact ⟨by linarith [hℓ_mono ht.1, neg_abs_le (ℓ (-T))],
        by linarith [hℓ_mono ht.2, le_abs_self (ℓ T)]⟩
    have ht_in_B : ∀ t ∈ Icc (-T) T, t ∈ Icc (-B) B := fun t ht ↦
      ⟨by linarith [ht.1, le_max_left T (max |ℓ (-T)| |ℓ T|)],
        by linarith [ht.2, le_max_left T (max |ℓ (-T)| |ℓ T|)]⟩
    have hΔ_bdd : BddAbove ((fun t ↦ |ℓ t - t|) '' Icc (-T) T) := by
      refine ⟨2 * B, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have h1 := hℓ_in_B t ht; have h2 := ht_in_B t ht
      rw [mem_Icc] at h1 h2
      exact (abs_sub _ _).trans (by linarith [abs_le.mpr h1, abs_le.mpr h2])
    let Δ : ℝ := sSup ((fun t ↦ |ℓ t - t|) '' Icc (-T) T)
    have hΔ_ge (t : ℝ) (ht : t ∈ Icc (-T) T) : |ℓ t - t| ≤ Δ := le_csSup hΔ_bdd ⟨t, ht, rfl⟩
    have hΔ_nn : 0 ≤ Δ := by simpa [hℓ0] using hΔ_ge 0 ⟨by linarith, hT.le⟩
    have hcont_diff : Continuous fun ω : C(ℝ, ℝ) ↦
        (sSup ((fun t ↦ |ω (ℓ t) - ω t|) '' Icc (-T) T)) ^ p :=
      (continuous_sSup_abs_diff hT_ne hℓ_in_B ht_in_B).rpow_const fun _ ↦ Or.inr hp.1.le
    have hsup_diff_nn (ω : C(ℝ, ℝ)) :
        0 ≤ sSup ((fun t ↦ |ω (ℓ t) - ω t|) '' Icc (-T) T) :=
      le_csSup_of_le ⟨2 * ‖ω.restrict (Icc (-B) B)‖, by
        rintro _ ⟨s, hs, rfl⟩; dsimp only
        have h1 : |ω (ℓ s)| ≤ ‖ω.restrict (Icc (-B) B)‖ :=
          ContinuousMap.norm_coe_le_norm (ω.restrict (Icc (-B) B)) ⟨ℓ s, hℓ_in_B s hs⟩
        have h2 : |ω s| ≤ ‖ω.restrict (Icc (-B) B)‖ :=
          ContinuousMap.norm_coe_le_norm (ω.restrict (Icc (-B) B)) ⟨s, ht_in_B s hs⟩
        linarith [abs_sub (ω (ℓ s)) (ω s)]⟩ ⟨0, ⟨by linarith, hT.le⟩, rfl⟩ (abs_nonneg _)
    rcases le_or_gt Δ 1 with hΔ1 | hΔ1
    · let Q := canonicalWienerMeasure.prod canonicalWienerMeasure
      let H (q : C(ℝ≥0, ℝ)) : ℝ := 1 + (S q).toReal
      have hH_int : Integrable H canonicalWienerMeasure := (integrable_const 1).add hS_int
      let Dom (z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : ℝ :=
        (2 * A0) ^ p * Δ ^ (p / 8) * (H z.1 + H z.2)
      have hDom_int : Integrable Dom Q :=
        ((hH_int.comp_fst canonicalWienerMeasure).add
          (hH_int.comp_snd canonicalWienerMeasure)).const_mul _
      have hchaining {q : C(ℝ≥0, ℝ)} (hq : S q < ⊤) {s t : ℝ≥0}
          (hs : s ∈ Icc (0 : ℝ≥0) K) (ht : t ∈ Icc (0 : ℝ≥0) K) (hd : dist s t ≤ 1) :
          |q s - q t| ≤ A0 * (S q).toReal ^ (1 / 8 : ℝ) * dist s t ^ (1 / 8 : ℝ) := by
        have hinc (n k : ℕ) (hk : k < K * 2 ^ n) :
            dist (q ((k : ℝ≥0) / 2 ^ n)) (q (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) ≤
              (S q).toReal ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(1 / 8 : ℝ) * (n : ℝ)) := by
          have hed : edist (q ((k : ℝ≥0) / 2 ^ n)) (q (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) ≤ D n q :=
            le_iSup (fun j : Fin (K * 2 ^ n) ↦
              edist (q ((j.1 : ℝ≥0) / 2 ^ n)) (q (((j.1 + 1 : ℕ) : ℝ≥0) / 2 ^ n))) ⟨k, hk⟩
          have hle_D : ((2 : ℝ≥0∞) ^ n) *
              edist (q ((k : ℝ≥0) / 2 ^ n)) (q (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) ^ (8 : ℝ) ≤
              ((2 : ℝ≥0∞) ^ n) * D n q ^ (8 : ℝ) := by
            have hr := ENNReal.rpow_le_rpow hed (by norm_num : (0 : ℝ) ≤ 8); gcongr
          have hle_S := hle_D.trans (le_tsum (fun m : ℕ ↦ ((2 : ℝ≥0∞) ^ m) * D m q ^ (8 : ℝ)) n)
          rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
            show ((2 : ℝ≥0∞) ^ n) = ENNReal.ofReal ((2 : ℝ) ^ n) by
              rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_mul (by positivity)] at hle_S
          have hrp := Real.rpow_le_rpow (by positivity)
            ((ENNReal.ofReal_le_iff_le_toReal hq.ne).mp hle_S) (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg dist_nonneg 8),
            ← Real.rpow_mul dist_nonneg, show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one,
            ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two] at hrp
          have hmul := mul_le_mul_of_nonneg_right hrp (inv_nonneg.mpr (by positivity :
            0 ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / 8))))
          rwa [mul_comm ((2 : ℝ) ^ ((n : ℝ) * (1 / 8))), mul_assoc,
            mul_inv_cancel₀ (by positivity), mul_one, ← Real.rpow_neg zero_le_two,
            show -((n : ℝ) * (1 / 8)) = -(1 / 8 : ℝ) * (n : ℝ) by ring] at hmul
        obtain ⟨-, hloc, -⟩ := dist_le_of_tendsto_dyadicFloorTime
          (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by norm_num : (0 : ℝ) < 1 / 8) hinc
          (fun u _ ↦ q.continuous.continuousAt.tendsto.comp (tendsto_dyadicFloorTime u))
        simpa only [Real.dist_eq, A0, mul_assoc] using hloc hs ht hd
      have hae_Q : ∀ᵐ z ∂Q,
          (sSup ((fun t ↦ |glueTwoSidedWiener z (ℓ t) - glueTwoSidedWiener z t|) ''
            Icc (-T) T)) ^ p ≤ Dom z := by
        filter_upwards [QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst
            (μ := canonicalWienerMeasure) (ν := canonicalWienerMeasure)) hS_ae,
          QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd
            (μ := canonicalWienerMeasure) (ν := canonicalWienerMeasure)) hS_ae] with z hz1 hz2
        have hsup_le : sSup ((fun t ↦ |glueTwoSidedWiener z (ℓ t) - glueTwoSidedWiener z t|) ''
            Icc (-T) T) ≤ A0 * ((S z.1).toReal ^ (1 / 8 : ℝ) +
              (S z.2).toReal ^ (1 / 8 : ℝ)) * Δ ^ (1 / 8 : ℝ) := by
          refine csSup_le ⟨0, 0, ⟨by linarith, hT.le⟩, by simp [hℓ0]⟩ ?_
          rintro _ ⟨t, ht, rfl⟩; dsimp only
          have hd_t : |ℓ t - t| ≤ Δ := hΔ_ge t ht
          have hℓ_abs : |ℓ t| ≤ K := by
            linarith [show |ℓ t| ≤ |t| + |ℓ t - t| by simpa using abs_add_le t (ℓ t - t),
              abs_le.mpr ht]
          have ht_abs : |t| ≤ K := by linarith [abs_le.mpr ht]
          have htonn_in (u : ℝ) (hu : |u| ≤ K) : u.toNNReal ∈ Icc (0 : ℝ≥0) K :=
            ⟨bot_le, by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal', NNReal.coe_natCast]
              exact max_le ((le_abs_self u).trans hu) (Nat.cast_nonneg K)⟩
          have htonn_dist (u v : ℝ) : dist u.toNNReal v.toNNReal ≤ |u - v| := by
            rw [NNReal.dist_eq, Real.coe_toNNReal', Real.coe_toNNReal']
            rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
            · simp [hu, hv]
            · simp [max_eq_left hu, max_eq_right hv, abs_of_nonneg hu,
                abs_of_nonneg (by linarith : 0 ≤ u - v)]; linarith
            · simp [max_eq_right hu, max_eq_left hv, abs_of_nonpos (neg_nonpos.mpr hv),
                abs_of_nonpos (by linarith : u - v ≤ 0)]; linarith
            · simp [hu, hv]
          have hneg_eq : |-ℓ t - -t| = |ℓ t - t| := by
            rw [show -ℓ t - -t = -(ℓ t - t) by ring, abs_neg]
          have h1_inc := hchaining hz1 (htonn_in (ℓ t) hℓ_abs) (htonn_in t ht_abs)
            ((htonn_dist _ _).trans (hd_t.trans hΔ1))
          have h2_inc := hchaining hz2 (htonn_in (-ℓ t) (by rwa [abs_neg]))
            (htonn_in (-t) (by rwa [abs_neg]))
            ((htonn_dist _ _).trans (hneg_eq ▸ hd_t.trans hΔ1))
          have hd1_rpow : dist (ℓ t).toNNReal t.toNNReal ^ (1 / 8 : ℝ) ≤ Δ ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow dist_nonneg ((htonn_dist _ _).trans hd_t) (by norm_num)
          have hd2_rpow : dist (-ℓ t).toNNReal (-t).toNNReal ^ (1 / 8 : ℝ) ≤ Δ ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow dist_nonneg ((htonn_dist _ _).trans (hneg_eq ▸ hd_t)) (by norm_num)
          rw [show glueTwoSidedWiener z (ℓ t) - glueTwoSidedWiener z t =
            (z.1 (ℓ t).toNNReal - z.1 t.toNNReal) + (z.2 (-ℓ t).toNNReal - z.2 (-t).toNNReal) by
            simp only [glueTwoSidedWiener_apply]; ring]
          calc |(z.1 (ℓ t).toNNReal - z.1 t.toNNReal) +
                  (z.2 (-ℓ t).toNNReal - z.2 (-t).toNNReal)|
              ≤ |z.1 (ℓ t).toNNReal - z.1 t.toNNReal| +
                  |z.2 (-ℓ t).toNNReal - z.2 (-t).toNNReal| := abs_add_le _ _
            _ ≤ A0 * (S z.1).toReal ^ (1 / 8 : ℝ) * Δ ^ (1 / 8 : ℝ) +
                  A0 * (S z.2).toReal ^ (1 / 8 : ℝ) * Δ ^ (1 / 8 : ℝ) := by
                linarith [mul_le_mul_of_nonneg_left hd1_rpow
                  (by positivity : 0 ≤ A0 * (S z.1).toReal ^ (1 / 8 : ℝ)),
                  mul_le_mul_of_nonneg_left hd2_rpow
                  (by positivity : 0 ≤ A0 * (S z.2).toReal ^ (1 / 8 : ℝ))]
            _ = A0 * ((S z.1).toReal ^ (1 / 8 : ℝ) + (S z.2).toReal ^ (1 / 8 : ℝ)) *
                  Δ ^ (1 / 8 : ℝ) := by ring
        calc (sSup ((fun t ↦ |glueTwoSidedWiener z (ℓ t) - glueTwoSidedWiener z t|) ''
              Icc (-T) T)) ^ p
            ≤ (A0 * ((S z.1).toReal ^ (1 / 8 : ℝ) + (S z.2).toReal ^ (1 / 8 : ℝ)) *
                Δ ^ (1 / 8 : ℝ)) ^ p :=
              Real.rpow_le_rpow (hsup_diff_nn (glueTwoSidedWiener z)) hsup_le hp.1.le
          _ = A0 ^ p * Δ ^ (p / 8) *
                ((S z.1).toReal ^ (1 / 8 : ℝ) + (S z.2).toReal ^ (1 / 8 : ℝ)) ^ p := by
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hΔ_nn _),
                Real.mul_rpow hA0_pos.le (by positivity), ← Real.rpow_mul hΔ_nn]; ring_nf
          _ ≤ A0 ^ p * Δ ^ (p / 8) * ((2 : ℝ) ^ p *
                (((S z.1).toReal ^ (1 / 8 : ℝ)) ^ p + ((S z.2).toReal ^ (1 / 8 : ℝ)) ^ p)) := by
              gcongr; exact add_rpow_le_two_rpow_mul (by positivity) (by positivity) hp.1
          _ ≤ Dom z := by
              have hr (q : C(ℝ≥0, ℝ)) : ((S q).toReal ^ (1 / 8 : ℝ)) ^ p ≤ H q := by
                rw [← Real.rpow_mul ENNReal.toReal_nonneg, show (1 / 8 : ℝ) * p = p / 8 by ring]
                exact rpow_le_one_add ENNReal.toReal_nonneg (by linarith [hp.1])
                  (by linarith [hp.2])
              dsimp only [Dom]; rw [Real.mul_rpow zero_le_two hA0_pos.le]
              calc A0 ^ p * Δ ^ (p / 8) * ((2 : ℝ) ^ p *
                    (((S z.1).toReal ^ (1 / 8 : ℝ)) ^ p + ((S z.2).toReal ^ (1 / 8 : ℝ)) ^ p))
                  = (A0 ^ p * Δ ^ (p / 8) * (2 : ℝ) ^ p) *
                      (((S z.1).toReal ^ (1 / 8 : ℝ)) ^ p +
                        ((S z.2).toReal ^ (1 / 8 : ℝ)) ^ p) := by ring
                _ ≤ (A0 ^ p * Δ ^ (p / 8) * (2 : ℝ) ^ p) * (H z.1 + H z.2) :=
                    mul_le_mul_of_nonneg_left (add_le_add (hr z.1) (hr z.2)) (by positivity)
                _ = (2 : ℝ) ^ p * A0 ^ p * Δ ^ (p / 8) * (H z.1 + H z.2) := by ring
      have hf_int_Q : Integrable (fun z ↦
          (sSup ((fun t ↦ |glueTwoSidedWiener z (ℓ t) - glueTwoSidedWiener z t|) ''
            Icc (-T) T)) ^ p) Q := by
        refine hDom_int.mono'
          (hcont_diff.comp continuous_glueTwoSidedWiener).measurable.aestronglyMeasurable ?_
        filter_upwards [hae_Q] with z hz
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hsup_diff_nn (glueTwoSidedWiener z)) p)]
        exact hz
      have hf_int : Integrable (fun ω : C(ℝ, ℝ) ↦
          (sSup ((fun t ↦ |ω (ℓ t) - ω t|) '' Icc (-T) T)) ^ p) twoSidedWienerMeasure := by
        rw [twoSidedWienerMeasure_def]
        exact (integrable_map_measure hcont_diff.measurable.aestronglyMeasurable
          measurable_glueTwoSidedWiener.aemeasurable).mpr hf_int_Q
      refine ⟨hf_int, ?_⟩
      rw [twoSidedWienerMeasure_def, integral_map measurable_glueTwoSidedWiener.aemeasurable
        hcont_diff.measurable.aestronglyMeasurable]
      have hC_ge : C_hold ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc ∫ z, (sSup ((fun t ↦ |glueTwoSidedWiener z (ℓ t) - glueTwoSidedWiener z t|) ''
              Icc (-T) T)) ^ p ∂Q
          ≤ ∫ z, Dom z ∂Q := integral_mono_ae hf_int_Q hDom_int hae_Q
        _ = (2 * A0) ^ p * Δ ^ (p / 8) *
              (2 + 2 * ∫ q, (S q).toReal ∂canonicalWienerMeasure) := by
            dsimp only [Dom, Q]; rw [integral_const_mul, integral_prod_add_diag hH_int]
            dsimp only [H]; rw [integral_add (integrable_const 1) hS_int]
            simp only [integral_const, probReal_univ, one_smul]; ring
        _ ≤ C_hold * Δ ^ (p / 8) := by
            dsimp only [C_hold]; linarith [Real.rpow_nonneg hΔ_nn (p / 8)]
        _ ≤ C * (Δ ^ (p / 8) + Δ ^ (p / 2)) := by
            nlinarith [Real.rpow_nonneg hΔ_nn (p / 8), Real.rpow_nonneg hΔ_nn (p / 2)]
    · let R' : ℝ := (T + 1) * Δ
      have hR'_nn : 0 ≤ R' := by positivity
      obtain ⟨hsup_int, hsup_le⟩ := hsup R' hR'_nn
      have hpt (ω : C(ℝ, ℝ)) :
          (sSup ((fun t ↦ |ω (ℓ t) - ω t|) '' Icc (-T) T)) ^ p ≤
            (2 : ℝ) ^ p * (sSup ((fun u ↦ |ω u|) '' Icc (-R') R')) ^ p := by
        have hsup_ω : sSup ((fun t ↦ |ω (ℓ t) - ω t|) '' Icc (-T) T) ≤
            2 * sSup ((fun u ↦ |ω u|) '' Icc (-R') R') := by
          refine csSup_le ⟨0, 0, ⟨by linarith, hT.le⟩, by simp [hℓ0]⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          have hd_t : |ℓ t - t| ≤ Δ := hΔ_ge t ht
          have ht_in : t ∈ Icc (-R') R' := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
          have hℓ_in : ℓ t ∈ Icc (-R') R' := abs_le.mp <| by
            nlinarith [show |ℓ t| ≤ |t| + |ℓ t - t| by simpa using abs_add_le t (ℓ t - t),
              abs_le.mpr ht]
          have hb : BddAbove ((fun u ↦ |ω u|) '' Icc (-R') R') :=
            ⟨‖ω.restrict (Icc (-R') R')‖, by
              rintro _ ⟨u, hu, rfl⟩
              exact ContinuousMap.norm_coe_le_norm (ω.restrict (Icc (-R') R')) ⟨u, hu⟩⟩
          linarith [abs_sub (ω (ℓ t)) (ω t), le_csSup hb ⟨ℓ t, hℓ_in, rfl⟩,
            le_csSup hb ⟨t, ht_in, rfl⟩]
        have hnn_s : 0 ≤ sSup ((fun u ↦ |ω u|) '' Icc (-R') R') :=
          le_csSup_of_le ⟨‖ω.restrict (Icc (-R') R')‖, by
            rintro _ ⟨u, hu, rfl⟩
            exact ContinuousMap.norm_coe_le_norm (ω.restrict (Icc (-R') R')) ⟨u, hu⟩⟩
            ⟨0, ⟨by linarith, hR'_nn⟩, rfl⟩ (abs_nonneg _)
        exact (Real.rpow_le_rpow (hsup_diff_nn ω) hsup_ω hp.1.le).trans_eq
          (Real.mul_rpow zero_le_two hnn_s)
      have hf_int : Integrable (fun ω : C(ℝ, ℝ) ↦
          (sSup ((fun t ↦ |ω (ℓ t) - ω t|) '' Icc (-T) T)) ^ p) twoSidedWienerMeasure := by
        refine (hsup_int.const_mul ((2 : ℝ) ^ p)).mono' hcont_diff.measurable.aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hsup_diff_nn ω) p)]; exact hpt ω
      refine ⟨hf_int, ?_⟩
      have hC_ge : C_big ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      calc ∫ ω, (sSup ((fun t ↦ |ω (ℓ t) - ω t|) '' Icc (-T) T)) ^ p ∂twoSidedWienerMeasure
          ≤ ∫ ω, (2 : ℝ) ^ p * (sSup ((fun u ↦ |ω u|) '' Icc (-R') R')) ^ p
              ∂twoSidedWienerMeasure := integral_mono hf_int (hsup_int.const_mul _) hpt
        _ = (2 : ℝ) ^ p * ∫ ω, (sSup ((fun u ↦ |ω u|) '' Icc (-R') R')) ^ p
              ∂twoSidedWienerMeasure := integral_const_mul _ _
        _ ≤ (2 : ℝ) ^ p * (C_sup * R' ^ (p / 2)) := by gcongr
        _ = C_big * Δ ^ (p / 2) := by
            dsimp only [C_big, R']; rw [Real.mul_rpow (by positivity) hΔ_nn]; ring
        _ ≤ C * (Δ ^ (p / 8) + Δ ^ (p / 2)) := by
            nlinarith [lt_of_lt_of_le hCsup_pos (le_max_left _ _ : C_sup ≤ C),
              Real.rpow_nonneg hΔ_nn (p / 8), Real.rpow_nonneg hΔ_nn (p / 2)]
  · obtain ⟨hint, hle⟩ := hsup R hR
    exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hR (p / 2)))⟩

end TwoSidedWienerMoments

/-! ### 4. Two-Sided Wiener Shift and Measure Preservation -/

section WienerShift

/-- Two-sided Wiener increment shift on $C(\mathbb{R}, \mathbb{R})$, mapping $\omega$ to
$u \mapsto \omega(\tau + u) - \omega(\tau) + \omega(0)$. -/
def wienerShift (τ : ℝ) (ω : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun u ↦ ω (τ + u) - ω τ + ω 0, by fun_prop⟩

lemma wienerShift_def (τ : ℝ) (ω : C(ℝ, ℝ)) :
    wienerShift τ ω = ⟨fun u ↦ ω (τ + u) - ω τ + ω 0, by fun_prop⟩ := by rfl

@[simp]
lemma wienerShift_apply (τ u : ℝ) (ω : C(ℝ, ℝ)) :
    wienerShift τ ω u = ω (τ + u) - ω τ + ω 0 := by rfl

lemma wienerShift_apply_of_eval_zero (τ u : ℝ) {ω : C(ℝ, ℝ)} (hω : ω 0 = 0) :
    wienerShift τ ω u = ω (τ + u) - ω τ := by simp [hω]

@[simp]
theorem wienerShift_zero (ω : C(ℝ, ℝ)) : wienerShift 0 ω = ω := by ext u; simp

theorem wienerShift_add (t s : ℝ) (ω : C(ℝ, ℝ)) :
    wienerShift (t + s) ω = wienerShift t (wienerShift s ω) := by
  ext u; simp only [wienerShift_apply, add_zero]
  rw [show s + (t + u) = t + s + u by ring, show s + t = t + s by ring]; ring

theorem continuous_uncurry_wienerShift : Continuous (Function.uncurry wienerShift) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    change Continuous fun q : (ℝ × C(ℝ, ℝ)) × ℝ ↦ q.1.2 (q.1.1 + q.2) - q.1.2 q.1.1 + q.1.2 0
    exact ((continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).add continuous_snd))).sub
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_fst)))).add
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const))

theorem measurable_uncurry_wienerShift : Measurable (Function.uncurry wienerShift) :=
  continuous_uncurry_wienerShift.measurable

private lemma isGaussianProcess_eval_twoSidedWienerMeasure :
    IsGaussianProcess (fun (t : ℝ) (ω : C(ℝ, ℝ)) ↦ ω t) twoSidedWienerMeasure where
  hasGaussianLaw I := by
    classical
    let Q := canonicalWienerMeasure.prod canonicalWienerMeasure
    have hfst : HasLaw Prod.fst canonicalWienerMeasure Q := measurePreserving_fst.hasLaw
    have hsnd : HasLaw Prod.snd canonicalWienerMeasure Q := measurePreserving_snd.hasLaw
    have hsum : IsGaussianProcess
        (Sum.elim (fun (t : ℝ≥0) (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) ↦ p.1 t) (fun t p ↦ p.2 t)) Q :=
      ⟨fun K ↦ by
        let K₁ : Finset ℝ≥0 := K.toLeft; let K₂ : Finset ℝ≥0 := K.toRight
        have hm₁ : Measurable fun ω : C(ℝ≥0, ℝ) ↦ K₁.restrict (ω ·) :=
          Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i : ℝ≥0)
        have hm₂ : Measurable fun ω : C(ℝ≥0, ℝ) ↦ K₂.restrict (ω ·) :=
          Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i : ℝ≥0)
        have h₁ := ((isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw K₁).fun_comp
          hfst).hasGaussianLaw
        have h₂ := ((isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw K₂).fun_comp
          hsnd).hasGaussianLaw
        let L : ((K₁ → ℝ) × (K₂ → ℝ)) →L[ℝ] (K → ℝ) :=
          { toFun z i := match i with
              | ⟨Sum.inl r, hi⟩ => z.1 ⟨r, Finset.mem_toLeft.mpr hi⟩
              | ⟨Sum.inr r, hi⟩ => z.2 ⟨r, Finset.mem_toRight.mpr hi⟩
            map_add' _ _ := by ext ⟨r | r, _⟩ <;> rfl
            map_smul' _ _ := by ext ⟨r | r, _⟩ <;> rfl
            cont := by apply continuous_pi; rintro ⟨r | r, _⟩ <;> fun_prop }
        exact ((IndepFun.hasGaussianLaw h₁ h₂ (indepFun_prod hm₁ hm₂)).map L).congr
          (.of_forall fun p ↦ by ext ⟨r | r, _⟩ <;> simp [L])⟩
    have hG : IsGaussianProcess (fun (t : ℝ) (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) ↦
        glueTwoSidedWiener p t) Q := hsum.of_isGaussianProcess fun t ↦ by
      let J : Finset (ℝ≥0 ⊕ ℝ≥0) :=
        {Sum.inl t.toNNReal, Sum.inl 0, Sum.inr (-t).toNNReal, Sum.inr 0}
      let L : (J → ℝ) →L[ℝ] ℝ :=
        { toFun x := (x ⟨Sum.inl t.toNNReal, by simp [J]⟩ - x ⟨Sum.inl 0, by simp [J]⟩) +
            (x ⟨Sum.inr (-t).toNNReal, by simp [J]⟩ - x ⟨Sum.inr 0, by simp [J]⟩)
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      exact ⟨J, L, fun p ↦ by simp [J, L]⟩
    have hmI : Measurable fun ω : C(ℝ, ℝ) ↦ I.restrict (ω ·) :=
      Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i : ℝ)
    have hmap : twoSidedWienerMeasure.map (fun ω : C(ℝ, ℝ) ↦ I.restrict (ω ·)) =
        Q.map (fun p ↦ I.restrict (glueTwoSidedWiener p ·)) := by
      rw [twoSidedWienerMeasure_def, Measure.map_map hmI measurable_glueTwoSidedWiener]; rfl
    have : IsGaussian (twoSidedWienerMeasure.map (fun ω : C(ℝ, ℝ) ↦ I.restrict (ω ·))) :=
      hmap ▸ (hG.hasGaussianLaw I).isGaussian_map
    exact IsGaussian.hasGaussianLaw hmI.aemeasurable

private lemma integral_eval_twoSidedWienerMeasure (t : ℝ) :
    ∫ ω : C(ℝ, ℝ), ω t ∂twoSidedWienerMeasure = 0 := by
  let Q := canonicalWienerMeasure.prod canonicalWienerMeasure
  have hB := isPreBrownianReal_eval_canonicalWienerMeasure
  have hlaw₁ (r : ℝ≥0) : HasLaw (fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ p.1 r) (gaussianReal 0 r) Q :=
    (hB.hasLaw_eval r).fun_comp measurePreserving_fst.hasLaw
  have hlaw₂ (r : ℝ≥0) : HasLaw (fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ p.2 r) (gaussianReal 0 r) Q :=
    (hB.hasLaw_eval r).fun_comp measurePreserving_snd.hasLaw
  have hi₁ (r : ℝ≥0) := (hlaw₁ r).hasGaussianLaw.integrable
  have hi₂ (r : ℝ≥0) := (hlaw₂ r).hasGaussianLaw.integrable
  rw [twoSidedWienerMeasure_def, integral_map measurable_glueTwoSidedWiener.aemeasurable
    (ContinuousMap.measurable_eval t).aestronglyMeasurable]
  simp only [glueTwoSidedWiener_apply]
  have hadd := integral_add ((hi₁ t.toNNReal).sub (hi₁ 0)) ((hi₂ (-t).toNNReal).sub (hi₂ 0))
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd
  rw [hadd, integral_sub (hi₁ _) (hi₁ 0), integral_sub (hi₂ _) (hi₂ 0),
    (hlaw₁ _).integral_eq, (hlaw₁ 0).integral_eq, (hlaw₂ _).integral_eq, (hlaw₂ 0).integral_eq]
  simp

private lemma twoSidedCov_algebra (t s : ℝ) :
    min (max t 0) (max s 0) + min (max (-t) 0) (max (-s) 0) =
      (1 / 2 : ℝ) * (|t| + |s| - |t - s|) := by
  rcases le_total 0 t with ht | ht <;> rcases le_total 0 s with hs | hs <;>
    rcases le_total t s with hts | hst
  · rw [max_eq_left ht, max_eq_left hs, max_eq_right (neg_nonpos.mpr ht),
      max_eq_right (neg_nonpos.mpr hs), min_eq_left hts, min_self, abs_of_nonneg ht,
      abs_of_nonneg hs, abs_of_nonpos (sub_nonpos.mpr hts)]; ring
  · rw [max_eq_left ht, max_eq_left hs, max_eq_right (neg_nonpos.mpr ht),
      max_eq_right (neg_nonpos.mpr hs), min_eq_right hst, min_self, abs_of_nonneg ht,
      abs_of_nonneg hs, abs_of_nonneg (sub_nonneg.mpr hst)]; ring
  · have ht0 : t = 0 := by linarith
    have hs0 : s = 0 := by linarith
    subst ht0 hs0; simp
  · rw [max_eq_left ht, max_eq_right hs, max_eq_right (neg_nonpos.mpr ht),
      max_eq_left (neg_nonneg.mpr hs), min_eq_right ht, min_eq_left (neg_nonneg.mpr hs),
      abs_of_nonneg ht, abs_of_nonpos hs, abs_of_nonneg (sub_nonneg.mpr hst)]; ring
  · rw [max_eq_right ht, max_eq_left hs, max_eq_left (neg_nonneg.mpr ht),
      max_eq_right (neg_nonpos.mpr hs), min_eq_left hs, min_eq_right (neg_nonneg.mpr ht),
      abs_of_nonpos ht, abs_of_nonneg hs, abs_of_nonpos (sub_nonpos.mpr hts)]; ring
  · have ht0 : t = 0 := by linarith
    have hs0 : s = 0 := by linarith
    subst ht0 hs0; simp
  · rw [max_eq_right ht, max_eq_right hs, max_eq_left (neg_nonneg.mpr ht),
      max_eq_left (neg_nonneg.mpr hs), min_self, min_eq_right (neg_le_neg hts),
      abs_of_nonpos ht, abs_of_nonpos hs, abs_of_nonpos (sub_nonpos.mpr hts)]; ring
  · rw [max_eq_right ht, max_eq_right hs, max_eq_left (neg_nonneg.mpr ht),
      max_eq_left (neg_nonneg.mpr hs), min_self, min_eq_left (neg_le_neg hst),
      abs_of_nonpos ht, abs_of_nonpos hs, abs_of_nonneg (sub_nonneg.mpr hst)]; ring

private lemma covariance_eval_twoSidedWienerMeasure (t s : ℝ) :
    cov[fun ω : C(ℝ, ℝ) ↦ ω t, fun ω ↦ ω s; twoSidedWienerMeasure] =
      (1 / 2 : ℝ) * (|t| + |s| - |t - s|) := by
  let Q := canonicalWienerMeasure.prod canonicalWienerMeasure
  have hB := isPreBrownianReal_eval_canonicalWienerMeasure
  have hfst : HasLaw Prod.fst canonicalWienerMeasure Q := measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd canonicalWienerMeasure Q := measurePreserving_snd.hasLaw
  have hm_inc (r : ℝ≥0) : Measurable fun ω : C(ℝ≥0, ℝ) ↦ ω r - ω 0 :=
    (ContinuousMap.measurable_eval r).sub (ContinuousMap.measurable_eval 0)
  have hmW (r : ℝ≥0) := (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  let U (r : ℝ) (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : ℝ := p.1 r.toNNReal - p.1 0
  let V (r : ℝ) (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : ℝ := p.2 (-r).toNNReal - p.2 0
  have hUm (r : ℝ) : MemLp (U r) 2 Q :=
    ((hB.hasLaw_eval r.toNNReal).fun_comp hfst).hasGaussianLaw.memLp_two.sub
      ((hB.hasLaw_eval 0).fun_comp hfst).hasGaussianLaw.memLp_two
  have hVm (r : ℝ) : MemLp (V r) 2 Q :=
    ((hB.hasLaw_eval (-r).toNNReal).fun_comp hsnd).hasGaussianLaw.memLp_two.sub
      ((hB.hasLaw_eval 0).fun_comp hsnd).hasGaussianLaw.memLp_two
  have hUV (a b : ℝ) : cov[U a, V b; Q] = 0 :=
    (indepFun_prod (hm_inc a.toNNReal) (hm_inc (-b).toNNReal)).covariance_eq_zero (hUm a) (hVm b)
  have hVU (a b : ℝ) : cov[V a, U b; Q] = 0 :=
    (indepFun_prod (hm_inc b.toNNReal) (hm_inc (-a).toNNReal)).symm.covariance_eq_zero
      (hVm a) (hUm b)
  have hUU : cov[U t, U s; Q] = min (max t 0) (max s 0) := by
    rw [hfst.covariance_fun_comp (hm_inc t.toNNReal).aemeasurable (hm_inc s.toNNReal).aemeasurable,
      covariance_fun_sub_fun_sub (hmW _) (hmW 0) (hmW _) (hmW 0),
      hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval,
      min_eq_right zero_le, min_eq_left zero_le, min_self]
    simp [Real.coe_toNNReal']
  have hVV : cov[V t, V s; Q] = min (max (-t) 0) (max (-s) 0) := by
    rw [hsnd.covariance_fun_comp (hm_inc (-t).toNNReal).aemeasurable
        (hm_inc (-s).toNNReal).aemeasurable,
      covariance_fun_sub_fun_sub (hmW _) (hmW 0) (hmW _) (hmW 0),
      hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval,
      min_eq_right zero_le, min_eq_left zero_le, min_self]
    simp [Real.coe_toNNReal']
  rw [twoSidedWienerMeasure_def, covariance_map
    (ContinuousMap.measurable_eval t).aestronglyMeasurable
    (ContinuousMap.measurable_eval s).aestronglyMeasurable
    measurable_glueTwoSidedWiener.aemeasurable]
  have hgt (r : ℝ) : (fun f : C(ℝ, ℝ) ↦ f r) ∘ glueTwoSidedWiener = U r + V r :=
    funext fun p ↦ glueTwoSidedWiener_apply p r
  rw [hgt t, hgt s, covariance_add_left (hUm t) (hVm t) ((hUm s).add (hVm s)),
    covariance_add_right (hUm t) (hUm s) (hVm s),
    covariance_add_right (hVm t) (hUm s) (hVm s),
    hUU, hUV, hVU, hVV, add_zero, zero_add, twoSidedCov_algebra]

/-- Each increment shift `wienerShift τ` preserves `twoSidedWienerMeasure`. -/
theorem measurePreserving_wienerShift (τ : ℝ) :
    MeasurePreserving (wienerShift τ) twoSidedWienerMeasure twoSidedWienerMeasure := by
  have hm : Measurable (wienerShift τ) :=
    measurable_uncurry_wienerShift.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  have : IsProbabilityMeasure (twoSidedWienerMeasure.map (wienerShift τ)) :=
    ⟨by rw [Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  classical
  let X (u : ℝ) (ω : C(ℝ, ℝ)) : ℝ := ω u
  let Y (u : ℝ) (ω : C(ℝ, ℝ)) : ℝ := wienerShift τ ω u
  have hGX : IsGaussianProcess X twoSidedWienerMeasure :=
    isGaussianProcess_eval_twoSidedWienerMeasure
  have hGY : IsGaussianProcess Y twoSidedWienerMeasure := hGX.of_isGaussianProcess fun u ↦ by
    let J : Finset ℝ := {τ + u, τ, 0}
    let L : (J → ℝ) →L[ℝ] ℝ :=
      { toFun x := x ⟨τ + u, by simp [J]⟩ - x ⟨τ, by simp [J]⟩ + x ⟨0, by simp [J]⟩
        map_add' x y := by simp only [Pi.add_apply]; ring
        map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    exact ⟨J, L, fun ω ↦ by simp [J, L, Y, X]⟩
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) hm,
    funext (ContinuousMap.evalFinset_def I)]
  change twoSidedWienerMeasure.map (fun ω : C(ℝ, ℝ) ↦ I.restrict (Y · ω)) =
    twoSidedWienerMeasure.map (fun ω : C(ℝ, ℝ) ↦ I.restrict (X · ω))
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (hGY.hasGaussianLaw I).isGaussian_map
  have := (hGX.hasGaussianLaw I).isGaussian_map
  have hmX : AEMeasurable (fun ω : C(ℝ, ℝ) ↦ I.restrict (X · ω)) twoSidedWienerMeasure :=
    .of_eval fun _ ↦ hGX.aemeasurable _
  have hmY : AEMeasurable (fun ω : C(ℝ, ℝ) ↦ I.restrict (Y · ω)) twoSidedWienerMeasure :=
    .of_eval fun _ ↦ hGY.aemeasurable _
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_comm, ContinuousLinearEquiv.integral_comp_comm]
      congr 1; ext i
      have heY := eval_integral (μ := twoSidedWienerMeasure)
        (f := fun ω (j : I) ↦ Y (j : ℝ) ω) (fun j ↦ (hGY.hasGaussianLaw_eval (j : ℝ)).integrable)
      have heX := eval_integral (μ := twoSidedWienerMeasure)
        (f := fun ω (j : I) ↦ X (j : ℝ) ω) (fun j ↦ (hGX.hasGaussianLaw_eval (j : ℝ)).integrable)
      change (∫ ω, (fun j : I ↦ Y (j : ℝ) ω) ∂twoSidedWienerMeasure) i =
        (∫ ω, (fun j : I ↦ X (j : ℝ) ω) ∂twoSidedWienerMeasure) i
      rw [heY, heX, integral_eval_twoSidedWienerMeasure]
      have hadd := integral_add ((hGX.hasGaussianLaw_eval (τ + i)).integrable.sub
        (hGX.hasGaussianLaw_eval τ).integrable) (hGX.hasGaussianLaw_eval 0).integrable
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd
      change ∫ ω, (X (τ + i) ω - X τ ω) + X 0 ω ∂twoSidedWienerMeasure = 0
      rw [hadd, integral_sub (hGX.hasGaussianLaw_eval _).integrable
        (hGX.hasGaussianLaw_eval _).integrable, integral_eval_twoSidedWienerMeasure,
        integral_eval_twoSidedWienerMeasure, integral_eval_twoSidedWienerMeasure]
      ring
    all_goals fun_prop
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_map, covariance_map]
      · have hcov0_r (a : ℝ) : cov[X a, X 0; twoSidedWienerMeasure] = 0 := by
          rw [covariance_eval_twoSidedWienerMeasure]; simp
        have hcov0_l (a : ℝ) : cov[X 0, X a; twoSidedWienerMeasure] = 0 := by
          rw [covariance_eval_twoSidedWienerMeasure]; simp
        have hXm (a : ℝ) : MemLp (X a) 2 twoSidedWienerMeasure :=
          (hGX.hasGaussianLaw_eval a).memLp_two
        let D (u : ℝ) : C(ℝ, ℝ) → ℝ := fun ω ↦ X (τ + u) ω - X τ ω
        have hDm (u : ℝ) : MemLp (D u) 2 twoSidedWienerMeasure := (hXm (τ + u)).sub (hXm τ)
        have hD0 (u : ℝ) : cov[D u, X 0; twoSidedWienerMeasure] = 0 := by
          change cov[X (τ + u) - X τ, X 0; twoSidedWienerMeasure] = 0
          rw [covariance_sub_left (hXm _) (hXm _) (hXm 0), hcov0_r, hcov0_r, sub_zero]
        have h0D (u : ℝ) : cov[X 0, D u; twoSidedWienerMeasure] = 0 := by
          change cov[X 0, X (τ + u) - X τ; twoSidedWienerMeasure] = 0
          rw [covariance_sub_right (hXm 0) (hXm _) (hXm _), hcov0_l, hcov0_l, sub_zero]
        change cov[D i + X 0, D j + X 0; twoSidedWienerMeasure] =
          cov[X i, X j; twoSidedWienerMeasure]
        rw [covariance_add_left (hDm i) (hXm 0) ((hDm j).add (hXm 0)),
          covariance_add_right (hDm i) (hDm j) (hXm 0),
          covariance_add_right (hXm 0) (hDm j) (hXm 0),
          hD0, h0D, hcov0_r, add_zero, add_zero, add_zero]
        change cov[fun ω ↦ X (τ + i) ω - X τ ω, fun ω ↦ X (τ + j) ω - X τ ω;
          twoSidedWienerMeasure] = cov[X i, X j; twoSidedWienerMeasure]
        rw [covariance_fun_sub_fun_sub (hXm _) (hXm _) (hXm _) (hXm _),
          covariance_eval_twoSidedWienerMeasure, covariance_eval_twoSidedWienerMeasure,
          covariance_eval_twoSidedWienerMeasure, covariance_eval_twoSidedWienerMeasure,
          covariance_eval_twoSidedWienerMeasure,
          show (τ + (i : ℝ)) - (τ + (j : ℝ)) = (i : ℝ) - (j : ℝ) by ring,
          show (τ + (i : ℝ)) - τ = (i : ℝ) by ring,
          show τ - (τ + (j : ℝ)) = -(j : ℝ) by ring, sub_self, abs_neg, abs_zero]
        ring
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      all_goals assumption
    · exact fun i ↦ ((hGX.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i ↦ ((hGY.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

end WienerShift

end Papers.arxiv_2511_18461
