module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.IntegratedSurvival
public import Papers.arxiv_2510_27451.Foundations

import Mathlib.Analysis.Convex.Deriv

/-!
# Optimal Convex Dominance on the Real Line

This module formalizes the one-dimensional convex-order theory from Section `\label{ssec:1D}`
of Karol Bołbotowski, *"Bi-martingale optimal transport and its applications"*
(`arXiv:2510.27451v1`), including the cumulative call antiderivative $G_\mu(x)$, Proposition
`\ref{prop:cvx_order_char1D}`, the join-semilattice upper bound $\mu \vee \nu = (G_\mu \vee
G_\nu)''$ (`\eqref{eq:lub}`), and Proposition `\ref{prop:1D}` showing universality and
strict-convexity uniqueness of $\mu \vee \nu$ for one-dimensional optimal convex dominance.

## Main declarations

* `Papers.arxiv_2510_27451.cumulativeCallAntideriv`: double primitive
  $G_\mu(x) = \int_\mathbb{R} (x - \xi)_+\,\mu(\mathrm{d}\xi)$.
* `Papers.arxiv_2510_27451.convexOrder_iff_cumulativeCallAntideriv_le`: Proposition
  `\ref{prop:cvx_order_char1D}` ($G_\mu \le G_\nu \iff \mu \preceq_c \nu$ under equal means).
* `Papers.arxiv_2510_27451.convexOrderSup1D`: least common convex dominant $\mu \vee \nu$ on
  $\mathbb{R}$ (`\eqref{eq:lub}`).
* `Papers.arxiv_2510_27451.convexOrder_convexOrderSup1D_iff`,
  `Papers.arxiv_2510_27451.cdf_convexOrderSup1D`: join-semilattice property and distributional
  second derivative identity `cdf (μ ∨ ν) x = derivWithin (max G_μ G_ν) (Ioi x) x`.
* `Papers.arxiv_2510_27451.isMinOn_convexDominance1D_convexOrderSup1D`,
  `Papers.arxiv_2510_27451.eq_convexOrderSup1D_of_isMinOn_strictConvexEReal`: Proposition
  `\ref{prop:1D}`.

## Source correspondence

* Section `\label{ssec:1D}` (`prop:cvx_order_char1D`, `prop:1D`, `\eqref{eq:lub}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2510_27451

section OneDimConvexDominance

/-- The cumulative call antiderivative $G_\mu(x) = \int_\mathbb{R} (x - \xi)_+\,\mu(\mathrm{d}\xi)$
on the real line. -/
@[expose] noncomputable def cumulativeCallAntideriv (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ ξ : ℝ, max (x - ξ) 0 ∂μ

/-- Definitional unfolding of `cumulativeCallAntideriv`. -/
lemma cumulativeCallAntideriv_def (μ : Measure ℝ) (x : ℝ) :
    cumulativeCallAntideriv μ x = ∫ ξ : ℝ, max (x - ξ) 0 ∂μ :=
  rfl

/-- Put-call parity relation $G_\mu(x) = \int (\xi - x)_+\,\mu(\mathrm{d}\xi) + (x - [\mu])$. -/
lemma cumulativeCallAntideriv_eq_callPriceMeasure_add {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (x : ℝ) :
    cumulativeCallAntideriv μ x = callPriceMeasure μ x + (x - ∫ y, y ∂μ) := by
  have hcall_int : Integrable (fun ξ : ℝ ↦ max (ξ - x) 0) μ :=
    (integrable_callPayoff_of_integrable_id hμ x).congr
      (ae_of_all μ fun ξ ↦ callPayoff_apply x ξ)
  have hμ' : Integrable (fun ξ : ℝ ↦ ξ) μ := hμ
  have hlin_int : Integrable (fun ξ : ℝ ↦ x - ξ) μ := (integrable_const x).sub hμ'
  have hpt : (fun ξ : ℝ ↦ max (x - ξ) 0) = fun ξ : ℝ ↦ max (ξ - x) 0 + (x - ξ) := by
    ext ξ
    rcases le_total x ξ with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  rw [cumulativeCallAntideriv_def, hpt, integral_add hcall_int hlin_int,
    integral_sub (integrable_const x) hμ', integral_const, probReal_univ, smul_eq_mul, one_mul]
  congr 1
  simp only [callPriceMeasure_apply, callPayoff_apply]

/-- **One-dimensional call-antiderivative characterization of convex order**: for $\mu, \nu \in
\mathcal{P}_1(\mathbb{R})$ sharing the barycenter $[\mu] = [\nu]$, $\mu \preceq_c \nu$ holds if
and only if $G_\mu(x) \le G_\nu(x)$ for all $x \in \mathbb{R}$. -/
theorem convexOrder_iff_cumulativeCallAntideriv_le {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    ConvexOrder μ ν ↔ ∀ x : ℝ, cumulativeCallAntideriv μ x ≤ cumulativeCallAntideriv ν x := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  have htend : Tendsto (fun x : ℝ ↦ callPriceMeasure ν x - callPriceMeasure μ x) atBot (𝓝 0) := by
    have hdiff := (tendsto_add_callPriceMeasure_atBot hν.integrable_id).sub
      (tendsto_add_callPriceMeasure_atBot hμ.integrable_id)
    rw [hmean, sub_self] at hdiff
    exact hdiff.congr fun x ↦ by ring
  rw [convexOrder_iff_callPriceMeasure_le_and_tendsto_sub_atBot hμ.integrable_id hν.integrable_id]
  simp only [htend, and_true]
  refine forall_congr' fun x ↦ ?_
  rw [cumulativeCallAntideriv_eq_callPriceMeasure_add hμ.integrable_id x,
    cumulativeCallAntideriv_eq_callPriceMeasure_add hν.integrable_id x, hmean]
  exact add_le_add_iff_right _ |>.symm

/-- The pointwise supremum of two call-option transforms of probability measures sharing the same
barycenter is a stop-loss transform (`IsStopLossTransform`). -/
lemma isStopLossTransform_max_callPriceMeasure {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    IsStopLossTransform (fun x : ℝ ↦ max (callPriceMeasure μ x) (callPriceMeasure ν x)) := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  have hΨ₁ : IsStopLossTransform (callPriceMeasure μ) :=
    isStopLossTransform_callPriceMeasure hμ.integrable_id
  have hΨ₂ : IsStopLossTransform (callPriceMeasure ν) :=
    isStopLossTransform_callPriceMeasure hν.integrable_id
  let Ψ : ℝ → ℝ := fun x ↦ max (callPriceMeasure μ x) (callPriceMeasure ν x)
  have hΨ_anti : Antitone Ψ := fun x y hxy ↦
    max_le_max (hΨ₁.antitone hxy) (hΨ₂.antitone hxy)
  have hΨ_conv : ConvexOn ℝ Set.univ Ψ := by
    change ConvexOn ℝ Set.univ (callPriceMeasure μ ⊔ callPriceMeasure ν)
    exact hΨ₁.convexOn.sup hΨ₂.convexOn
  have hslope_bd : ∀ x t : ℝ, x < t → -1 ≤ slope Ψ x t ∧ slope Ψ x t ≤ 0 := fun x t hxt ↦ by
    have ht_sub : 0 < t - x := sub_pos.mpr hxt
    rw [slope_def_field]
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hΨ_anti hxt.le)) ht_sub.le⟩
    have hsl1 : -1 ≤ slope (callPriceMeasure μ) x t :=
      (hΨ₁.neg_one_le_rightDeriv x).trans
        (hΨ₁.convexOn.rightDeriv_le_slope_of_mem_interior (by simp) trivial hxt)
    have hsl2 : -1 ≤ slope (callPriceMeasure ν) x t :=
      (hΨ₂.neg_one_le_rightDeriv x).trans
        (hΨ₂.convexOn.rightDeriv_le_slope_of_mem_interior (by simp) trivial hxt)
    rw [slope_def_field] at hsl1 hsl2
    have hm1 : -(t - x) ≤ callPriceMeasure μ t - callPriceMeasure μ x := by
      have h1 := mul_le_mul_of_nonneg_right hsl1 ht_sub.le
      rw [div_mul_cancel₀ _ ht_sub.ne'] at h1
      linarith
    have hm2 : -(t - x) ≤ callPriceMeasure ν t - callPriceMeasure ν x := by
      have h2 := mul_le_mul_of_nonneg_right hsl2 ht_sub.le
      rw [div_mul_cancel₀ _ ht_sub.ne'] at h2
      linarith
    have hnum : -(t - x) ≤ Ψ t - Ψ x := by
      dsimp only [Ψ]
      rcases le_total (callPriceMeasure μ x) (callPriceMeasure ν x) with hx | hx
      · rw [max_eq_right hx]
        linarith [le_max_right (callPriceMeasure μ t) (callPriceMeasure ν t)]
      · rw [max_eq_left hx]
        linarith [le_max_left (callPriceMeasure μ t) (callPriceMeasure ν t)]
    exact (le_div_iff₀ ht_sub).mpr (by linarith)
  have htend_deriv : ∀ x : ℝ,
      Tendsto (fun t : ℝ ↦ slope Ψ x t) (𝓝[>] x) (𝓝 (derivWithin Ψ (Set.Ioi x) x)) := fun x ↦
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hΨ_conv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))
  have hbot : Tendsto (fun x : ℝ ↦ x + Ψ x) atBot (𝓝 (∫ y, y ∂μ)) := by
    have h1 := tendsto_add_callPriceMeasure_atBot hμ.integrable_id
    have h2 := hmean ▸ tendsto_add_callPriceMeasure_atBot hν.integrable_id
    have hmax := h1.max h2
    rw [max_self] at hmax
    exact hmax.congr fun x ↦ by dsimp only [Ψ]; rw [add_max]
  refine ⟨hΨ_anti, hΨ_conv, fun x ↦ ?_, fun x ↦ ?_, ?_, ⟨∫ y, y ∂μ, hbot⟩⟩
  · exact ge_of_tendsto (htend_deriv x)
      (eventually_mem_nhdsWithin.mono fun t (ht : x < t) ↦ (hslope_bd x t ht).1)
  · exact le_of_tendsto (htend_deriv x)
      (eventually_mem_nhdsWithin.mono fun t (ht : x < t) ↦ (hslope_bd x t ht).2)
  · simpa only [max_self] using hΨ₁.tendsto_atTop.max hΨ₂.tendsto_atTop

/-- The least upper bound $\mu \vee \nu := (G_\mu \vee G_\nu)''$ for convex
order on $\mathbb{R}$ when $[\mu] = [\nu]$. -/
@[expose] noncomputable def convexOrderSup1D (μ ν : Measure ℝ)
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) : Measure ℝ :=
  (isStopLossTransform_max_callPriceMeasure hμ hν hmean).measure

/-- `convexOrderSup1D` is a probability measure. -/
instance isProbabilityMeasure_convexOrderSup1D {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    IsProbabilityMeasure (convexOrderSup1D μ ν hμ hν hmean) :=
  (isStopLossTransform_max_callPriceMeasure hμ hν hmean).isProbabilityMeasure_measure

/-- `convexOrderSup1D` has finite first moment. -/
lemma hasFiniteFirstMoment_convexOrderSup1D {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    HasFiniteFirstMoment (convexOrderSup1D μ ν hμ hν hmean) :=
  hasFiniteFirstMoment_iff.mpr
    ⟨inferInstance, (isStopLossTransform_max_callPriceMeasure hμ hν hmean).integrable_id_measure⟩

/-- Call price transform of `convexOrderSup1D μ ν` equals `max (callPriceMeasure μ)
(callPriceMeasure ν)`. -/
lemma callPriceMeasure_convexOrderSup1D {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) (x : ℝ) :
    callPriceMeasure (convexOrderSup1D μ ν hμ hν hmean) x =
      max (callPriceMeasure μ x) (callPriceMeasure ν x) :=
  (isStopLossTransform_max_callPriceMeasure hμ hν hmean).callPriceMeasure_measure x

/-- Mean preservation for `convexOrderSup1D μ ν`. -/
lemma integral_id_convexOrderSup1D {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    ∫ y, y ∂(convexOrderSup1D μ ν hμ hν hmean) = ∫ y, y ∂μ := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  have hΨ := isStopLossTransform_max_callPriceMeasure hμ hν hmean
  have hbot1 := tendsto_add_callPriceMeasure_atBot hμ.integrable_id
  have hbot2 := hmean ▸ tendsto_add_callPriceMeasure_atBot hν.integrable_id
  have hbot : Tendsto (fun x : ℝ ↦ x + max (callPriceMeasure μ x) (callPriceMeasure ν x))
      atBot (𝓝 (∫ y, y ∂μ)) := by
    have hmax := hbot1.max hbot2
    rw [max_self] at hmax
    exact hmax.congr fun x ↦ by rw [← add_max]
  exact hΨ.integral_id_measure hbot

/-- `cumulativeCallAntideriv` of `convexOrderSup1D μ ν` equals `max (G_μ x) (G_ν x)`. -/
lemma cumulativeCallAntideriv_convexOrderSup1D {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) (x : ℝ) :
    cumulativeCallAntideriv (convexOrderSup1D μ ν hμ hν hmean) x =
      max (cumulativeCallAntideriv μ x) (cumulativeCallAntideriv ν x) := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  have hsup := hasFiniteFirstMoment_convexOrderSup1D hμ hν hmean
  have := hsup.isProbabilityMeasure
  rw [cumulativeCallAntideriv_eq_callPriceMeasure_add hsup.integrable_id x,
    cumulativeCallAntideriv_eq_callPriceMeasure_add hμ.integrable_id x,
    cumulativeCallAntideriv_eq_callPriceMeasure_add hν.integrable_id x,
    callPriceMeasure_convexOrderSup1D hμ hν hmean x, integral_id_convexOrderSup1D hμ hν hmean,
    hmean, max_add_add_right]

/-- Distributional second-derivative identification identity:
`cdf (μ ∨ ν) x = derivWithin (max G_μ G_ν) (Ioi x) x`. -/
theorem cdf_convexOrderSup1D {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) (x : ℝ) :
    cdf (convexOrderSup1D μ ν hμ hν hmean) x =
      derivWithin (fun t ↦ max (cumulativeCallAntideriv μ t) (cumulativeCallAntideriv ν t))
        (Set.Ioi x) x := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  let Ψ : ℝ → ℝ := fun t ↦ max (callPriceMeasure μ t) (callPriceMeasure ν t)
  have hΨ := isStopLossTransform_max_callPriceMeasure hμ hν hmean
  have hderiv_Ψ : HasDerivWithinAt Ψ (derivWithin Ψ (Set.Ioi x) x) (Set.Ioi x) x :=
    hΨ.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have hlin : HasDerivWithinAt (fun t : ℝ ↦ t - ∫ y, y ∂μ) 1 (Set.Ioi x) x :=
    (hasDerivWithinAt_id x (Set.Ioi x)).sub_const _
  have hG_eq : (fun t ↦ max (cumulativeCallAntideriv μ t) (cumulativeCallAntideriv ν t)) =
      Ψ + fun t ↦ t - ∫ y, y ∂μ := by
    ext t
    rw [Pi.add_apply, cumulativeCallAntideriv_eq_callPriceMeasure_add hμ.integrable_id t,
      cumulativeCallAntideriv_eq_callPriceMeasure_add hν.integrable_id t, hmean, max_add_add_right]
  rw [hG_eq, (hderiv_Ψ.add hlin).derivWithin (uniqueDiffWithinAt_Ioi x)]
  exact hΨ.cdf_measure x

/-- Left domination $\mu \preceq_c \mu \vee \nu$. -/
theorem convexOrder_left_convexOrderSup1D {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    ConvexOrder μ (convexOrderSup1D μ ν hμ hν hmean) := by
  rw [convexOrder_iff_cumulativeCallAntideriv_le hμ
    (hasFiniteFirstMoment_convexOrderSup1D hμ hν hmean)
    (integral_id_convexOrderSup1D hμ hν hmean).symm]
  intro x
  rw [cumulativeCallAntideriv_convexOrderSup1D]
  exact le_max_left _ _

/-- Right domination $\nu \preceq_c \mu \vee \nu$. -/
theorem convexOrder_right_convexOrderSup1D {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    ConvexOrder ν (convexOrderSup1D μ ν hμ hν hmean) := by
  rw [convexOrder_iff_cumulativeCallAntideriv_le hν
    (hasFiniteFirstMoment_convexOrderSup1D hμ hν hmean)
    (hmean.symm.trans (integral_id_convexOrderSup1D hμ hν hmean).symm)]
  intro x
  rw [cumulativeCallAntideriv_convexOrderSup1D]
  exact le_max_right _ _

/-- Join-semilattice universal property on $\mathbb{R}$: $\mu \vee \nu \preceq_c \rho$ if and
only if $\mu \preceq_c \rho$ and $\nu \preceq_c \rho$. -/
theorem convexOrder_convexOrderSup1D_iff {μ ν ρ : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    ConvexOrder (convexOrderSup1D μ ν hμ hν hmean) ρ ↔
      ConvexOrder μ ρ ∧ ConvexOrder ν ρ := by
  constructor
  · intro hsup
    exact ⟨(convexOrder_left_convexOrderSup1D hμ hν hmean).trans hsup,
      (convexOrder_right_convexOrderSup1D hμ hν hmean).trans hsup⟩
  · rintro ⟨hμρ, hνρ⟩
    have hmean_ρ : ∫ y, y ∂μ = ∫ y, y ∂ρ := by simpa using hμρ.integral_id_eq
    have hmean_sup : ∫ y, y ∂(convexOrderSup1D μ ν hμ hν hmean) = ∫ y, y ∂ρ :=
      (integral_id_convexOrderSup1D hμ hν hmean).trans hmean_ρ
    rw [convexOrder_iff_cumulativeCallAntideriv_le
      (hasFiniteFirstMoment_convexOrderSup1D hμ hν hmean) hμρ.hasFiniteFirstMoment_right
      hmean_sup]
    intro x
    rw [cumulativeCallAntideriv_convexOrderSup1D]
    refine max_le ?_ ?_
    · exact (convexOrder_iff_cumulativeCallAntideriv_le hμ hμρ.hasFiniteFirstMoment_right
        hmean_ρ).mp hμρ x
    · exact (convexOrder_iff_cumulativeCallAntideriv_le hν hνρ.hasFiniteFirstMoment_right
        (hmean.symm.trans hmean_ρ)).mp hνρ x

/-- **Universal optimality of the one-dimensional convex-order join**: $\mu \vee \nu$ is a
universal minimizer of $\rho \mapsto \int_\mathbb{R} f\,\mathrm{d}\rho$ over all common convex
dominants $\rho \succeq_c \mu, \nu$ for every proper lower semicontinuous convex extended-real
cost $f : \mathbb{R} \to \overline{\mathbb{R}}$. -/
theorem isMinOn_convexDominance1D_convexOrderSup1D {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν)
    {f : ℝ → EReal} (hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z : ℝ, f z ≠ ⊥) :
    IsMinOn (fun ρ : Measure ℝ ↦ erealIntegral ρ f)
      {ρ : Measure ℝ | ConvexOrder μ ρ ∧ ConvexOrder ν ρ}
      (convexOrderSup1D μ ν hμ hν hmean) := by
  intro ρ hρ
  have hle : ConvexOrder (convexOrderSup1D μ ν hμ hν hmean) ρ :=
    (convexOrder_convexOrderSup1D_iff hμ hν hmean).mpr hρ
  exact erealIntegral_convexOrder_le hle hf_conv hf_lsc hf_bot

/-- **Uniqueness of the one-dimensional optimal convex dominant under strict convexity**: if $f
: \mathbb{R} \to \overline{\mathbb{R}}$ is strictly convex on its effective domain and the
optimal cost at $\mu \vee \nu$ is finite, then $\mu \vee \nu$ is the unique minimizer among
common convex dominants. -/
theorem eq_convexOrderSup1D_of_isMinOn_strictConvexEReal {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν)
    {f : ℝ → EReal} (hf_strict : StrictConvexEReal f)
    (hf_lsc : LowerSemicontinuous f)
    (hfin : erealIntegral (convexOrderSup1D μ ν hμ hν hmean) f < ⊤)
    {ρ : Measure ℝ} (hρ_dom : ConvexOrder μ ρ ∧ ConvexOrder ν ρ)
    (hρ_min : erealIntegral ρ f = erealIntegral (convexOrderSup1D μ ν hμ hν hmean) f) :
    ρ = convexOrderSup1D μ ν hμ hν hmean := by
  have hle : ConvexOrder (convexOrderSup1D μ ν hμ hν hmean) ρ :=
    (convexOrder_convexOrderSup1D_iff hμ hν hmean).mpr hρ_dom
  exact ((strictConvexEReal_integral_eq_iff hle hf_strict hf_lsc hfin).mp hρ_min.symm).symm

end OneDimConvexDominance

end Papers.arxiv_2510_27451
