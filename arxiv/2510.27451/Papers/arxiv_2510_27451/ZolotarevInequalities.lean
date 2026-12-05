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

public import Papers.arxiv_2510_27451.Foundations
public import Papers.arxiv_2510_27451.ZolotarevBridge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Quadratic Convex Dominance, Rio--Bołbotowski Inequalities, and Zolotarev Convergence

This module formalizes the minimal quadratic convex-dominance value `\eqref{eq:C_rho}`, the
second-order Kantorovich--Rubinstein identity (`\eqref{eq:CZ}`), the Rio--Bołbotowski
comparison inequalities between $Z_2$ and $W_2$ (`\eqref{eq:rio}`), and the topological
equivalence of $Z_2$-convergence with weak plus second-moment convergence
(`\eqref{eq:Z2_convergence}`) for Karol Bołbotowski, *"Bi-martingale optimal transport and its
applications"* (`arXiv:2510.27451v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_27451.minDomQuadCost`: the quadratic convex-dominance minimal second
  moment $\mathcal{C}(\mu, \nu) = \inf \{ m_2(\rho) : \rho \in \mathcal{P}_2,\;
  \mu \preceq_c \rho,\; \nu \preceq_c \rho \}$ (`\eqref{eq:C_rho}`).
* `Papers.arxiv_2510_27451.zolotarev2Dist_eq_minDomQuadCost_sub`: the identity
  $Z_2(\mu, \nu) = \mathcal{C}(\mu, \nu) - \frac{1}{2}(m_2(\mu) + m_2(\nu))$ (`\eqref{eq:CZ}`).
* `Papers.arxiv_2510_27451.exists_isMinOn_minDomQuadCost`,
  `Papers.arxiv_2510_27451.eq_right_of_isMinOn_minDomQuadCost_of_convexOrder`,
  `Papers.arxiv_2510_27451.minDomQuadCost_convex`: existence, ordered uniqueness, and
  convexity of `minDomQuadCost`.
* `Papers.arxiv_2510_27451.wassersteinEDist_sq_div_four_le_zolotarev2Dist`,
  `Papers.arxiv_2510_27451.zolotarev2Dist_le_half_stdDev_add_mul_wassersteinEDist`: the
  Rio--Bołbotowski comparison inequalities
  $\frac{1}{4} W_2^2(\mu, \nu) \le Z_2(\mu, \nu) \le \frac{1}{2}(\sigma_\mu + \sigma_\nu)
  W_2(\mu, \nu)$ (`\eqref{eq:rio}`).
* `Papers.arxiv_2510_27451.tendsto_zolotarev2Dist_iff_weak_and_secondMoment`,
  `Papers.arxiv_2510_27451.tendsto_wassersteinEDist_two_of_tendsto_zolotarev2Dist`,
  `Papers.arxiv_2510_27451.tendsto_zolotarev2Dist_of_tendsto_wassersteinEDist_two`:
  equivalence between $Z_2$-convergence, $W_2$-convergence, and weak plus second-moment
  convergence (`\eqref{eq:Z2_convergence}`).
* `Papers.arxiv_2510_27451.exists_ne_zolotarev2Dist_eq_half_stdDev_mul_wassersteinEDist`:
  sharpness and non-vacuity witness attaining equality in the upper bound of `\eqref{eq:rio}`.

## Source correspondence

* Section `\label{sec:intro}` (`\eqref{eq:rio}`, `\eqref{eq:Z2_convergence}`, `\eqref{eq:minDom}`,
  `\eqref{eq:Z2_C}`).
* Section `\label{ssec:RK}` (`\eqref{eq:C_rho}`, `thm:RK`, `\eqref{eq:CZ}`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2510_27451

/-! ### Quadratic convex dominance `\eqref{eq:C_rho}` and second-order duality `\eqref{eq:CZ}` -/

section MinDomQuadCost

section MinDomQuadCostBasic

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Affineness of the second moment `probMoment · 2` under convex combinations. -/
lemma probMoment_two_smul_add_smul {μ₁ μ₂ : Measure E} {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hμ₁ : MemLp (id : E → E) 2 μ₁) (hμ₂ : MemLp (id : E → E) 2 μ₂) :
    probMoment (a • μ₁ + b • μ₂) 2 = a.toReal * probMoment μ₁ 2 + b.toReal * probMoment μ₂ 2 := by
  have hi₁ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₁ := hμ₁.integrable_norm_pow two_ne_zero
  have hi₂ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₂ := hμ₂.integrable_norm_pow two_ne_zero
  rw [probMoment_two_eq, probMoment_two_eq, probMoment_two_eq,
    integral_add_measure (hi₁.smul_measure ha) (hi₂.smul_measure hb),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

variable [NormedSpace ℝ E]

/-- Minimal second moment among probability measures in $\mathcal{P}_2(E)$ dominating both $\mu$
and $\nu$ in the convex order:
$\mathcal{C}(\mu, \nu) = \inf \{ m_2(\rho) : \rho \in \mathcal{P}_2(E),\;
\mu \preceq_c \rho,\; \nu \preceq_c \rho \}$. -/
noncomputable def minDomQuadCost (μ ν : Measure E) : ℝ :=
  sInf ((fun ρ : Measure E ↦ probMoment ρ 2) ''
    {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧ ConvexOrder ν ρ})

/-- Definitional unfolding of `minDomQuadCost`. -/
lemma minDomQuadCost_def (μ ν : Measure E) :
    minDomQuadCost μ ν =
      sInf ((fun ρ : Measure E ↦ probMoment ρ 2) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧ ConvexOrder ν ρ}) := by
  rfl

/-- Nonnegativity of `minDomQuadCost`. -/
theorem minDomQuadCost_nonneg (μ ν : Measure E) : 0 ≤ minDomQuadCost μ ν := by
  rw [minDomQuadCost_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ρ, _, rfl⟩
  exact probMoment_nonneg ρ 2

/-- Convex combinations of pairs of measures in convex order preserve convex order. -/
lemma convexOrder_smul_add_smul {μ₁ μ₂ ν₁ ν₂ : Measure E} {a b : ℝ≥0∞} (hab : a + b = 1)
    (h₁ : ConvexOrder μ₁ ν₁) (h₂ : ConvexOrder μ₂ ν₂) :
    ConvexOrder (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) := by
  have hprob_μ₁ := h₁.hasFiniteFirstMoment_left.isProbabilityMeasure
  have hprob_μ₂ := h₂.hasFiniteFirstMoment_left.isProbabilityMeasure
  have hprob_ν₁ := h₁.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hprob_ν₂ := h₂.hasFiniteFirstMoment_right.isProbabilityMeasure
  have ⟨ha_top, hb_top⟩ := ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)
  have hprob_comb : ∀ η₁ η₂ : Measure E, IsProbabilityMeasure η₁ → IsProbabilityMeasure η₂ →
      IsProbabilityMeasure (a • η₁ + b • η₂) := fun η₁ η₂ _ _ ↦
    ⟨by simp [hab]⟩
  rw [convexOrder_iff]
  refine ⟨?_, ?_, fun f hf hfc hfμ hfν ↦ ?_⟩
  · refine hasFiniteFirstMoment_iff.mpr ⟨hprob_comb μ₁ μ₂ hprob_μ₁ hprob_μ₂, ?_⟩
    exact (h₁.hasFiniteFirstMoment_left.integrable_id.smul_measure ha_top).add_measure
      (h₂.hasFiniteFirstMoment_left.integrable_id.smul_measure hb_top)
  · refine hasFiniteFirstMoment_iff.mpr ⟨hprob_comb ν₁ ν₂ hprob_ν₁ hprob_ν₂, ?_⟩
    exact (h₁.hasFiniteFirstMoment_right.integrable_id.smul_measure ha_top).add_measure
      (h₂.hasFiniteFirstMoment_right.integrable_id.smul_measure hb_top)
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by simpa [ha0] using hab
      simp only [ha0, hb1, zero_smul, zero_add, one_smul] at hfμ hfν ⊢
      exact h₂.integral_le hf hfc hfμ hfν
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by simpa [hb0] using hab
        simp only [ha1, hb0, zero_smul, add_zero, one_smul] at hfμ hfν ⊢
        exact h₁.integral_le hf hfc hfμ hfν
      · rw [integrable_add_measure] at hfμ hfν
        have hμ₁_int := (integrable_smul_measure ha0 ha_top).mp hfμ.1
        have hμ₂_int := (integrable_smul_measure hb0 hb_top).mp hfμ.2
        have hν₁_int := (integrable_smul_measure ha0 ha_top).mp hfν.1
        have hν₂_int := (integrable_smul_measure hb0 hb_top).mp hfν.2
        rw [integral_add_measure hfμ.1 hfμ.2, integral_add_measure hfν.1 hfν.2,
          integral_smul_measure, integral_smul_measure, integral_smul_measure,
          integral_smul_measure, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (h₁.integral_le hf hfc hμ₁_int hν₁_int)
            ENNReal.toReal_nonneg)
          (mul_le_mul_of_nonneg_left (h₂.integral_le hf hfc hμ₂_int hν₂_int)
            ENNReal.toReal_nonneg)

/-- Convex combinations of measures dominating `μ` in convex order still dominate `μ`. -/
lemma convexOrder_smul_add_smul_right {μ ρ₁ ρ₂ : Measure E} {a b : ℝ≥0∞} (hab : a + b = 1)
    (h₁ : ConvexOrder μ ρ₁) (h₂ : ConvexOrder μ ρ₂) :
    ConvexOrder μ (a • ρ₁ + b • ρ₂) := by
  have h := convexOrder_smul_add_smul hab h₁ h₂
  rwa [← add_smul, hab, one_smul] at h

end MinDomQuadCostBasic

section MinDomQuadCostInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Relation between `minDomQuadCost μ ν` and the minimal variance over common convex dominants:
$\mathcal{C}(\mu, \nu) = \inf \{ V(\rho) : \rho \in \mathcal{P}_2,\; \mu \preceq_c \rho,\;
\nu \preceq_c \rho \} + \|[\mu]\|^2$. -/
theorem minDomQuadCost_eq_sInf_measureVariance_add {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    minDomQuadCost μ ν =
      sInf (measureVariance ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧ ConvexOrder ν ρ}) +
      ‖measureMean μ‖ ^ 2 := by
  let S : Set (Measure E) :=
    {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧ ConvexOrder ν ρ}
  obtain ⟨ρ₀, hρ₀_lp, hμρ₀, hνρ₀, _, _⟩ :=
    exists_convexOrder_measureVariance_eq hμ hν hmean
  have hS_ne : S.Nonempty := ⟨ρ₀, hρ₀_lp, hμρ₀, hνρ₀⟩
  have hmom_eq : ∀ ρ ∈ S, probMoment ρ 2 = measureVariance ρ + ‖measureMean μ‖ ^ 2 := by
    intro ρ ⟨hρ_lp, hμρ, _⟩
    have : IsProbabilityMeasure ρ := hμρ.hasFiniteFirstMoment_right.isProbabilityMeasure
    have hmean_ρ : measureMean ρ = measureMean μ := by
      rw [measureMean_def, measureMean_def]
      exact hμρ.integral_id_eq.symm
    have hv := measureVariance_eq_probMoment_sub hρ_lp
    rw [hmean_ρ] at hv
    linarith
  have hbdd_C : BddBelow ((fun ρ : Measure E ↦ probMoment ρ 2) '' S) :=
    ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact probMoment_nonneg ρ 2⟩
  have hbdd_V : BddBelow (measureVariance '' S) :=
    ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact measureVariance_nonneg ρ⟩
  rw [minDomQuadCost_def]
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hS_ne.image measureVariance) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    rw [sub_le_iff_le_add, ← hmom_eq ρ hρ]
    exact csInf_le hbdd_C ⟨ρ, hρ, rfl⟩
  · refine le_csInf (hS_ne.image fun ρ ↦ probMoment ρ 2) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    have hρm := hmom_eq ρ hρ
    exact (add_le_add_left (csInf_le hbdd_V ⟨ρ, hρ, rfl⟩) _).trans_eq hρm.symm

/-- **Second-order Kantorovich--Rubinstein duality**:
for $\mu, \nu \in \mathcal{P}_2(E)$ with $[\mu] = [\nu]$,
$Z_2(\mu, \nu) = \mathcal{C}(\mu, \nu) - \frac{1}{2}\bigl(m_2(\mu) + m_2(\nu)\bigr)$. -/
theorem zolotarev2Dist_eq_minDomQuadCost_sub {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    zolotarev2Dist μ ν = minDomQuadCost μ ν - (probMoment μ 2 + probMoment ν 2) / 2 := by
  rw [zolotarev2Dist_eq_sInf_measureVariance_sub hμ hν hmean,
    minDomQuadCost_eq_sInf_measureVariance_add hμ hν hmean,
    measureVariance_eq_probMoment_sub hμ, measureVariance_eq_probMoment_sub hν, hmean]
  ring

/-- Existence of a minimizer attaining `minDomQuadCost μ ν` for $\mu, \nu \in \mathcal{P}_2(E)$
with equal means. -/
theorem exists_isMinOn_minDomQuadCost {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ ρ : Measure E, MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧ ConvexOrder ν ρ ∧
      IsMinOn (fun η ↦ probMoment η 2)
        {η : Measure E | MemLp (id : E → E) 2 η ∧ ConvexOrder μ η ∧ ConvexOrder ν η} ρ ∧
      minDomQuadCost μ ν = probMoment ρ 2 := by
  obtain ⟨ρ, hρ_lp, hμρ, hνρ, hmin, heq⟩ :=
    exists_convexOrder_measureVariance_eq hμ hν hmean
  have : IsProbabilityMeasure ρ := hμρ.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hmean_ρ : measureMean ρ = measureMean μ := by
    rw [measureMean_def, measureMean_def]
    exact hμρ.integral_id_eq.symm
  refine ⟨ρ, hρ_lp, hμρ, hνρ, ?_, ?_⟩
  · rintro η ⟨hη_lp, hμη, hνη⟩
    have : IsProbabilityMeasure η := hμη.hasFiniteFirstMoment_right.isProbabilityMeasure
    have hmean_η : measureMean η = measureMean μ := by
      rw [measureMean_def, measureMean_def]
      exact hμη.integral_id_eq.symm
    have hvar : measureVariance ρ ≤ measureVariance η := hmin ⟨hη_lp, hμη, hνη⟩
    have hvρ := measureVariance_eq_probMoment_sub hρ_lp
    have hvη := measureVariance_eq_probMoment_sub hη_lp
    rw [hmean_ρ] at hvρ
    rw [hmean_η] at hvη
    change probMoment ρ 2 ≤ probMoment η 2
    linarith
  · have hZ := zolotarev2Dist_eq_minDomQuadCost_sub hμ hν hmean
    rw [heq, measureVariance_eq_probMoment_sub hρ_lp, measureVariance_eq_probMoment_sub hμ,
      measureVariance_eq_probMoment_sub hν, hmean_ρ, hmean] at hZ
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: strict convexity of `x ↦ ‖x‖ ^ 2` on a real inner product space. -/
private lemma strictConvexOn_norm_sq : StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right,
      ← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  change ‖a • x + b • y‖ ^ 2 < a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2
  linarith

/-- When `ConvexOrder μ ν`, `ν` is the unique minimizer of `minDomQuadCost μ ν`, and
`minDomQuadCost μ ν = probMoment ν 2`. -/
theorem eq_right_of_isMinOn_minDomQuadCost_of_convexOrder {μ ν ρ : Measure E}
    (hcx : ConvexOrder μ ν) (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hρ : MemLp (id : E → E) 2 ρ) (hνρ : ConvexOrder ν ρ)
    (hmin : probMoment ρ 2 = minDomQuadCost μ ν) :
    ρ = ν := by
  have : IsProbabilityMeasure μ := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hmean : measureMean μ = measureMean ν := by
    rw [measureMean_def, measureMean_def]
    exact hcx.integral_id_eq
  have hZ1 := zolotarev2Dist_eq_minDomQuadCost_sub hμ hν hmean
  have hZ2 := zolotarev2Dist_eq_half_variance_sub_of_convexOrder hcx hμ hν
  rw [measureVariance_eq_probMoment_sub hμ, measureVariance_eq_probMoment_sub hν, hmean] at hZ2
  have hmom_eq : probMoment ν 2 = probMoment ρ 2 := by linarith
  rw [probMoment_two_eq, probMoment_two_eq] at hmom_eq
  exact ((strictConvexOn_integral_eq_iff hνρ strictConvexOn_norm_sq
    (hν.integrable_norm_pow two_ne_zero) (hρ.integrable_norm_pow two_ne_zero)).mp hmom_eq).symm

/-- Convexity of `minDomQuadCost` in the marginal pair `(μ, ν)`. -/
theorem minDomQuadCost_convex {μ₁ μ₂ ν₁ ν₂ : Measure E}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hμ₁ : MemLp (id : E → E) 2 μ₁) (hμ₂ : MemLp (id : E → E) 2 μ₂)
    (hν₁ : MemLp (id : E → E) 2 ν₁) (hν₂ : MemLp (id : E → E) 2 ν₂)
    (hmean₁ : measureMean μ₁ = measureMean ν₁) (hmean₂ : measureMean μ₂ = measureMean ν₂)
    {a b : ℝ≥0∞} (hab : a + b = 1) :
    minDomQuadCost (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤
      a.toReal * minDomQuadCost μ₁ ν₁ + b.toReal * minDomQuadCost μ₂ ν₂ := by
  have ⟨ha_top, hb_top⟩ := ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)
  obtain ⟨ρ₁, hρ₁_lp, hμρ₁, hνρ₁, _, hmin₁⟩ :=
    exists_isMinOn_minDomQuadCost hμ₁ hν₁ hmean₁
  obtain ⟨ρ₂, hρ₂_lp, hμρ₂, hνρ₂, _, hmin₂⟩ :=
    exists_isMinOn_minDomQuadCost hμ₂ hν₂ hmean₂
  let ρ : Measure E := a • ρ₁ + b • ρ₂
  have hρ_lp : MemLp (id : E → E) 2 ρ :=
    (hρ₁_lp.smul_measure ha_top).add_measure (hρ₂_lp.smul_measure hb_top)
  have hμρ : ConvexOrder (a • μ₁ + b • μ₂) ρ := convexOrder_smul_add_smul hab hμρ₁ hμρ₂
  have hνρ : ConvexOrder (a • ν₁ + b • ν₂) ρ := convexOrder_smul_add_smul hab hνρ₁ hνρ₂
  have hbdd : BddBelow ((fun η : Measure E ↦ probMoment η 2) ''
      {η : Measure E | MemLp (id : E → E) 2 η ∧
        ConvexOrder (a • μ₁ + b • μ₂) η ∧ ConvexOrder (a • ν₁ + b • ν₂) η}) :=
    ⟨0, by rintro _ ⟨η, _, rfl⟩; exact probMoment_nonneg η 2⟩
  calc minDomQuadCost (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂)
      ≤ probMoment ρ 2 := by
        rw [minDomQuadCost_def]
        exact csInf_le hbdd ⟨ρ, ⟨hρ_lp, hμρ, hνρ⟩, rfl⟩
    _ = a.toReal * probMoment ρ₁ 2 + b.toReal * probMoment ρ₂ 2 :=
        probMoment_two_smul_add_smul ha_top hb_top hρ₁_lp hρ₂_lp
    _ = a.toReal * minDomQuadCost μ₁ ν₁ + b.toReal * minDomQuadCost μ₂ ν₂ := by
        rw [hmin₁, hmin₂]

end MinDomQuadCostInner

end MinDomQuadCost

/-! ### Rio--Bołbotowski comparison inequalities `\eqref{eq:rio}` -/

section RioInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper converting `MemLp (id : E → E) p μ` on a finite measure into `TauCeti.HasFiniteMoment`.
-/
private lemma hasFiniteMoment_of_memLp_id {p : ℝ≥0∞} {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : MemLp (id : E → E) p μ) : TauCeti.HasFiniteMoment p μ := by
  refine (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
    measurable_edist_right.aestronglyMeasurable).mpr ?_
  exact (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
    (ae_of_all μ fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hμ

/-- **Rio--Bołbotowski lower bound**:
for $\mu, \nu \in \mathcal{P}_2(E)$ with $[\mu] = [\nu]$,
$\frac{1}{4} W_2^2(\mu, \nu) \le Z_2(\mu, \nu)$. -/
theorem wassersteinEDist_sq_div_four_le_zolotarev2Dist {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 / 4 ≤ zolotarev2Dist μ ν := by
  obtain ⟨π, hπ, hcost⟩ := exists_isEquilibriumThreePlan_zolotarev2Dist_eq hμ hν hmean
  have := hπ.isProbabilityMeasure
  let proj₁₂ : E × E × E → E × E := fun p ↦ (p.1, p.2.1)
  have hproj_meas : Measurable proj₁₂ :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let γ : Measure (E × E) := π.map proj₁₂
  have hγ : TauCeti.IsCoupling γ μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hproj_meas]
      exact hπ.map_fst
    · rw [Measure.snd, Measure.map_map measurable_snd hproj_meas]
      exact hπ.map_snd_fst
  let Pμ : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  let Pν : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  let μW : TauCeti.WassersteinSpace 2 E :=
    TauCeti.WassersteinSpace.mk Pμ (hasFiniteMoment_of_memLp_id hμ)
  let νW : TauCeti.WassersteinSpace 2 E :=
    TauCeti.WassersteinSpace.mk Pν (hasFiniteMoment_of_memLp_id hν)
  have hμW : ((μW : ProbabilityMeasure E) : Measure E) = μ :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk Pμ _)
  have hνW : ((νW : ProbabilityMeasure E) : Measure E) = ν :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk Pν _)
  have hW_le : (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 ≤
      ∫ q : E × E, ‖q.1 - q.2‖ ^ 2 ∂γ := by
    have hdist := TauCeti.WassersteinSpace.dist_sq_le_integral (ν₀ := μW) (ν₁ := νW)
      (by rwa [hμW, hνW])
    rwa [TauCeti.WassersteinSpace.dist_def, hμW, hνW] at hdist
  have hγ_int : ∫ q : E × E, ‖q.1 - q.2‖ ^ 2 ∂γ = ∫ p : E × E × E, ‖p.1 - p.2.1‖ ^ 2 ∂π :=
    integral_map hproj_meas.aemeasurable
      ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
  have hint_lhs : Integrable (fun p : E × E × E ↦ ‖p.1 - p.2.1‖ ^ 2 / 4) π :=
    ((hπ.memLp_fst.sub hπ.memLp_snd_fst).integrable_norm_pow two_ne_zero).div_const 4
  have hint_rhs : Integrable (fun p : E × E × E ↦ (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2)
      π :=
    (((hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable_norm_pow two_ne_zero).add
      ((hπ.memLp_snd_snd.sub hπ.memLp_snd_fst).integrable_norm_pow two_ne_zero)).div_const 2
  have hpt : ∀ p : E × E × E,
      ‖p.1 - p.2.1‖ ^ 2 / 4 ≤ (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2 := fun p ↦ by
    have htri : ‖p.1 - p.2.1‖ ≤ ‖p.2.2 - p.1‖ + ‖p.2.2 - p.2.1‖ := by
      rw [show p.1 - p.2.1 = (p.2.2 - p.2.1) - (p.2.2 - p.1) by abel]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have hsq : ‖p.1 - p.2.1‖ ^ 2 ≤ (‖p.2.2 - p.1‖ + ‖p.2.2 - p.2.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖p.2.2 - p.1‖ - ‖p.2.2 - p.2.1‖)]
  have hmono : ∫ p : E × E × E, ‖p.1 - p.2.1‖ ^ 2 / 4 ∂π ≤ threePointCost π := by
    rw [threePointCost_def]
    exact integral_mono hint_lhs hint_rhs hpt
  calc (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 / 4
      ≤ (∫ p : E × E × E, ‖p.1 - p.2.1‖ ^ 2 ∂π) / 4 :=
        div_le_div_of_nonneg_right (hγ_int ▸ hW_le) (by norm_num)
    _ = ∫ p : E × E × E, ‖p.1 - p.2.1‖ ^ 2 / 4 ∂π := (integral_div _ _).symm
    _ ≤ threePointCost π := hmono
    _ = zolotarev2Dist μ ν := hcost

omit [MeasurableSpace E] [BorelSpace E] in
/-- Helper: quadratic-Lipschitz bound for normalized $C^{1,1}$ potentials. -/
private lemma abs_normalizeOneLipGrad_sub_le {u : E → ℝ} (hu : HasOneLipGrad u) (x y : E) :
    |normalizeOneLipGrad u x - normalizeOneLipGrad u y| ≤
      (1 / 2 : ℝ) * (0 + ‖x‖ + ‖y‖) * ‖x - y‖ := by
  let v : E → ℝ := normalizeOneLipGrad u
  have hv : HasOneLipGrad v := hu.normalizeOneLipGrad
  have hv_cd : ContDiff ℝ 1 v := (hasOneLipGrad_iff.mp hv).1
  have hv_lip : LipschitzWith 1 (gradient v) := (hasOneLipGrad_iff.mp hv).2
  have hu_cd : ContDiff ℝ 1 u := (hasOneLipGrad_iff.mp hu).1
  have hv0 : gradient v 0 = 0 := by
    refine (HasGradientAt.gradient ?_).trans (sub_self (gradient u 0))
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    have hv_eq : v = (fun z ↦ u z - u 0) - ⇑(toDual ℝ E (gradient u 0)) := by
      ext z
      simp [v, normalizeOneLipGrad_apply]
    rw [hv_eq]
    have h1 : HasFDerivAt (fun z ↦ u z - u 0) (toDual ℝ E (gradient u 0)) 0 := by
      simpa [toDual_gradient] using
        (hu_cd.differentiable one_ne_zero 0).hasFDerivAt.sub_const (u 0)
    exact h1.sub (toDual ℝ E (gradient u 0)).hasFDerivAt
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient v (γ t), x - y⟫
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ v (γ s)) (g' t) t := fun t _ ↦ by
    have hγ : HasDerivAt γ (x - y) t := by
      have h1 := ((hasDerivAt_id t).smul_const (x - y)).const_add y
      simpa only [γ, id_eq, one_smul] using h1
    change HasDerivAt (v ∘ γ) (g' t) t
    simpa only [g', ← toDual_gradient, toDual_apply_apply] using
      (hv_cd.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have hg'_cont : Continuous g' := (hv_lip.continuous.comp (by fun_prop)).inner continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, g' t = v x - v y :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg'_cont.intervalIntegrable _ _)).trans (by simp [γ])
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g' t‖ ≤ ((1 - t) * ‖y‖ + t * ‖x‖) * ‖x - y‖ := fun t ht ↦ by
    have hγ_eq : γ t = (1 - t) • y + t • x := by
      dsimp only [γ]
      module
    have hgrad_le : ‖gradient v (γ t)‖ ≤ (1 - t) * ‖y‖ + t * ‖x‖ := by
      calc ‖gradient v (γ t)‖ = ‖gradient v (γ t) - gradient v 0‖ := by rw [hv0, sub_zero]
        _ ≤ ‖γ t - 0‖ := hv.norm_gradient_sub_le (γ t) 0
        _ = ‖(1 - t) • y + t • x‖ := by rw [sub_zero, hγ_eq]
        _ ≤ ‖(1 - t) • y‖ + ‖t • x‖ := norm_add_le _ _
        _ = (1 - t) * ‖y‖ + t * ‖x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
    rw [Real.norm_eq_abs]
    calc |⟪gradient v (γ t), x - y⟫|
        ≤ ‖gradient v (γ t)‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
      _ ≤ ((1 - t) * ‖y‖ + t * ‖x‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _)
  have hint_rhs : ∫ t in (0 : ℝ)..1, ((1 - t) * ‖y‖ + t * ‖x‖) * ‖x - y‖ =
      (1 / 2 : ℝ) * (0 + ‖x‖ + ‖y‖) * ‖x - y‖ := by
    have hrew : (fun t : ℝ ↦ ((1 - t) * ‖y‖ + t * ‖x‖) * ‖x - y‖) =
        fun t : ℝ ↦ (‖y‖ + (‖x‖ - ‖y‖) * t) * ‖x - y‖ := by
      ext t; ring
    rw [hrew, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add (f := fun _ : ℝ ↦ ‖y‖) (g := fun t : ℝ ↦ (‖x‖ - ‖y‖) * t)
        intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [← hftc, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one (hg'_cont.norm.intervalIntegrable _ _)
      ((by fun_prop :
        Continuous fun t : ℝ ↦ ((1 - t) * ‖y‖ + t * ‖x‖) * ‖x - y‖).intervalIntegrable _ _)
      hbound).trans_eq hint_rhs

/-- **Rio--Bołbotowski upper bound**:
for $\mu, \nu \in \mathcal{P}_2(E)$ with $[\mu] = [\nu]$,
$Z_2(\mu, \nu) \le \frac{1}{2}(\sigma_\mu + \sigma_\nu)\, W_2(\mu, \nu)$. -/
theorem zolotarev2Dist_le_half_stdDev_add_mul_wassersteinEDist {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    zolotarev2Dist μ ν ≤
      ((measureStdDev μ + measureStdDev ν) / 2) * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  let b : E := measureMean μ
  let μ₀ : Measure E := μ.map fun x ↦ x + (-b)
  let ν₀ : Measure E := ν.map fun x ↦ x + (-b)
  have hm_shift : Measurable fun x : E ↦ x + (-b) := measurable_add_const (-b)
  have hprob_μ₀ : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hm_shift.aemeasurable).mpr inferInstance
  have hprob_ν₀ : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff hm_shift.aemeasurable).mpr inferInstance
  have hμ₀_lp : MemLp (id : E → E) 2 μ₀ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hm_shift.aemeasurable).mpr
      (hμ.add (memLp_const (-b)))
  have hν₀_lp : MemLp (id : E → E) 2 ν₀ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hm_shift.aemeasurable).mpr
      (hν.add (memLp_const (-b)))
  have hmean_μ₀ : measureMean μ₀ = 0 := by
    rw [measureMean_map_add_const (hμ.integrable one_le_two) (-b)]
    exact add_neg_cancel b
  have hmean_ν₀ : measureMean ν₀ = 0 := by
    rw [measureMean_map_add_const (hν.integrable one_le_two) (-b), ← hmean]
    exact add_neg_cancel b
  have hmean₀ : measureMean μ₀ = measureMean ν₀ := hmean_μ₀.trans hmean_ν₀.symm
  obtain ⟨u, hu, hopt⟩ := exists_hasOneLipGrad_zolotarev2Dist_eq_sub_left hμ₀_lp hν₀_lp hmean₀
  let v : E → ℝ := normalizeOneLipGrad u
  have hv_int : ∀ (η : Measure E) [IsProbabilityMeasure η], MemLp (id : E → E) 2 η →
      measureMean η = 0 → ∫ x, v x ∂η = (∫ x, u x ∂η) - u 0 := fun η _ hη hη_mean ↦ by
    have hη_id : Integrable (id : E → E) η := hη.integrable one_le_two
    have hu_int : Integrable u η := hu.integrable hη
    have hcomm : ∫ x, ⟪gradient u 0, x⟫ ∂η = 0 := by
      have hc := (toDual ℝ E (gradient u 0)).integral_comp_comm hη_id
      simp only [toDual_apply_apply, id_eq, ← measureMean_def, hη_mean, inner_zero_right] at hc
      exact hc
    simp only [v, normalizeOneLipGrad_apply]
    rw [integral_sub (f := fun x ↦ u x - u 0) (g := fun x ↦ ⟪gradient u 0, x⟫)
        (hu_int.sub (integrable_const (u 0))) ((toDual ℝ E (gradient u 0)).integrable_comp hη_id),
      integral_sub hu_int (integrable_const (u 0)), hcomm, sub_zero, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have hdiff : (∫ x, v x ∂μ₀) - (∫ y, v y ∂ν₀) = zolotarev2Dist μ₀ ν₀ := by
    rw [hv_int μ₀ hμ₀_lp hmean_μ₀, hv_int ν₀ hν₀_lp hmean_ν₀]
    linarith [hopt]
  have hW_lip := norm_integral_sub_integral_le_wassersteinEDist_toReal (f := v)
    (hasFiniteMoment_of_memLp_id hμ₀_lp) (hasFiniteMoment_of_memLp_id hν₀_lp)
    (L := (1 / 2 : ℝ)) (a := (0 : ℝ)) (by norm_num) le_rfl
    (fun x y ↦ by simpa only [Real.norm_eq_abs] using abs_normalizeOneLipGrad_sub_le hu x y)
  have hstd_μ₀ : Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ₀) = measureStdDev μ₀ := by
    rw [measureStdDev_def, measureVariance_def, hmean_μ₀]
    simp_rw [sub_zero]
  have hstd_ν₀ : Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν₀) = measureStdDev ν₀ := by
    rw [measureStdDev_def, measureVariance_def, hmean_ν₀]
    simp_rw [sub_zero]
  have hZ_eq : zolotarev2Dist μ₀ ν₀ = zolotarev2Dist μ ν := zolotarev2Dist_map_add_const μ ν (-b)
  have hσ_μ : measureStdDev μ₀ = measureStdDev μ := measureStdDev_map_add_const μ (-b)
  have hσ_ν : measureStdDev ν₀ = measureStdDev ν := measureStdDev_map_add_const ν (-b)
  have hW_eq : TauCeti.wassersteinEDist 2 μ₀ ν₀ = TauCeti.wassersteinEDist 2 μ ν :=
    TauCeti.wassersteinEDist_map_add_right (-b) μ ν
  rw [hdiff, Real.norm_of_nonneg (zolotarev2Dist_nonneg μ₀ ν₀), hstd_μ₀, hstd_ν₀, hZ_eq, hσ_μ,
    hσ_ν, hW_eq] at hW_lip
  refine hW_lip.trans_eq ?_
  ring

end RioInequalities

/-! ### Topological equivalence `\eqref{eq:Z2_convergence}` -/

section ZolotarevConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convergence in `zolotarev2Dist` implies convergence in `TauCeti.wassersteinEDist 2` on
$\mathcal{P}_2^b(E)$. -/
theorem tendsto_wassersteinEDist_two_of_tendsto_zolotarev2Dist {ι : Type*} {L : Filter ι}
    {μ : Measure E} {μs : ι → Measure E} [IsProbabilityMeasure μ]
    (hprob : ∀ i, IsProbabilityMeasure (μs i))
    (hμ : MemLp (id : E → E) 2 μ) (hμs : ∀ i, MemLp (id : E → E) 2 (μs i))
    (hmean : ∀ i, measureMean (μs i) = measureMean μ)
    (hZ : Tendsto (fun i ↦ zolotarev2Dist μ (μs i)) L (𝓝 0)) :
    Tendsto (fun i ↦ TauCeti.wassersteinEDist 2 (μs i) μ) L (𝓝 0) := by
  have hsq_le : ∀ i,
      (TauCeti.wassersteinEDist 2 (μs i) μ).toReal ^ 2 ≤ 4 * zolotarev2Dist μ (μs i) :=
    fun i ↦ by
      have := hprob i
      have hrio := wassersteinEDist_sq_div_four_le_zolotarev2Dist hμ (hμs i) (hmean i).symm
      rw [TauCeti.wassersteinEDist_comm measurable_edist] at hrio
      linarith
  have hsq_tend : Tendsto (fun i ↦ (TauCeti.wassersteinEDist 2 (μs i) μ).toReal ^ 2) L (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hZ.const_mul 4) (fun _ ↦ sq_nonneg _) hsq_le
  have htoReal : Tendsto (fun i ↦ (TauCeti.wassersteinEDist 2 (μs i) μ).toReal) L (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa only [Function.comp_def, Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_zero] using hsqrt
  have hofReal : Tendsto (fun i ↦ ENNReal.ofReal (TauCeti.wassersteinEDist 2 (μs i) μ).toReal) L
      (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htoReal
  refine hofReal.congr fun i ↦ ?_
  have := hprob i
  have hfin : TauCeti.wassersteinEDist 2 (μs i) μ ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_of_memLp_id hμ)).1 (hasFiniteMoment_of_memLp_id (hμs i))
  exact ENNReal.ofReal_toReal hfin

/-- Convergence in `TauCeti.wassersteinEDist 2` implies convergence in `zolotarev2Dist` on
$\mathcal{P}_2^b(E)$. -/
theorem tendsto_zolotarev2Dist_of_tendsto_wassersteinEDist_two {ι : Type*} {L : Filter ι}
    {μ : Measure E} {μs : ι → Measure E} [IsProbabilityMeasure μ]
    (hprob : ∀ i, IsProbabilityMeasure (μs i))
    (hμ : MemLp (id : E → E) 2 μ) (hμs : ∀ i, MemLp (id : E → E) 2 (μs i))
    (hmean : ∀ i, measureMean (μs i) = measureMean μ)
    (hW : Tendsto (fun i ↦ TauCeti.wassersteinEDist 2 (μs i) μ) L (𝓝 0)) :
    Tendsto (fun i ↦ zolotarev2Dist μ (μs i)) L (𝓝 0) := by
  have hm2 : Tendsto (fun i ↦ probMoment (μs i) 2) L (𝓝 (probMoment μ 2)) := by
    have hcont : Continuous fun y : E ↦ ‖y‖ ^ 2 := by fun_prop
    have hlim := tendsto_integral_of_tendsto_wassersteinEDist one_le_two ENNReal.ofNat_ne_top
      (Eventually.of_forall hprob) (hasFiniteMoment_of_memLp_id hμ) hW (0 : E) (q := 2) (C := 1)
      zero_le_two (by simp) hcont fun y ↦ by
        simp only [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two, dist_zero_right, one_mul]
        exact le_add_of_nonneg_left zero_le_one
    simpa only [probMoment_two_eq] using hlim
  have hstd : Tendsto (fun i ↦ measureStdDev (μs i)) L (𝓝 (measureStdDev μ)) := by
    have hvar : Tendsto (fun i ↦ measureVariance (μs i)) L (𝓝 (measureVariance μ)) := by
      have heq : (fun i ↦ measureVariance (μs i)) =
          fun i ↦ probMoment (μs i) 2 - ‖measureMean μ‖ ^ 2 := funext fun i ↦ by
        have := hprob i
        rw [measureVariance_eq_probMoment_sub (hμs i), hmean i]
      rw [heq, measureVariance_eq_probMoment_sub hμ]
      exact hm2.sub tendsto_const_nhds
    simpa only [measureStdDev_def, Function.comp_def] using
      (Real.continuous_sqrt.tendsto _).comp hvar
  have hW_toReal : Tendsto (fun i ↦ (TauCeti.wassersteinEDist 2 μ (μs i)).toReal) L (𝓝 0) := by
    have hW' : Tendsto (fun i ↦ TauCeti.wassersteinEDist 2 μ (μs i)) L (𝓝 0) := by
      simpa only [TauCeti.wassersteinEDist_comm measurable_edist] using hW
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hW'
  have hrhs : Tendsto (fun i ↦ ((measureStdDev μ + measureStdDev (μs i)) / 2) *
      (TauCeti.wassersteinEDist 2 μ (μs i)).toReal) L (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := measureStdDev μ)).add hstd).div_const 2).mul hW_toReal
    simpa only [mul_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun i ↦ zolotarev2Dist_nonneg μ (μs i)) fun i ↦ ?_
  have := hprob i
  exact zolotarev2Dist_le_half_stdDev_add_mul_wassersteinEDist hμ (hμs i) (hmean i).symm

/-- **Topological equivalence**:
for probability measures in $\mathcal{P}_2^b(E)$ sharing a common mean, convergence in
`zolotarev2Dist` holds if and only if $\mu_i \rightharpoonup \mu$ weakly and
$m_2(\mu_i) \to m_2(\mu)$. -/
theorem tendsto_zolotarev2Dist_iff_weak_and_secondMoment {ι : Type*} {L : Filter ι}
    {μ : Measure E} {μs : ι → Measure E} [IsProbabilityMeasure μ]
    (hprob : ∀ i, IsProbabilityMeasure (μs i))
    (hμ : MemLp (id : E → E) 2 μ) (hμs : ∀ i, MemLp (id : E → E) 2 (μs i))
    (hmean : ∀ i, measureMean (μs i) = measureMean μ) :
    Tendsto (fun i ↦ zolotarev2Dist μ (μs i)) L (𝓝 0) ↔
      (∀ φ : E →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, φ x ∂μs i) L (𝓝 (∫ x, φ x ∂μ))) ∧
        Tendsto (fun i ↦ probMoment (μs i) 2) L (𝓝 (probMoment μ 2)) := by
  constructor
  · intro hZ
    have hW := tendsto_wassersteinEDist_two_of_tendsto_zolotarev2Dist hprob hμ hμs hmean hZ
    refine ⟨fun φ ↦ ?_, ?_⟩
    · refine tendsto_integral_of_tendsto_wassersteinEDist one_le_two ENNReal.ofNat_ne_top
        (Eventually.of_forall hprob) (hasFiniteMoment_of_memLp_id hμ) hW (0 : E) (q := 2)
        (C := ‖φ‖) zero_le_two (by simp) φ.continuous fun y ↦ ?_
      have h1 : (1 : ℝ) ≤ 1 + dist y (0 : E) ^ (2 : ℝ) :=
        le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg 2)
      exact (φ.norm_coe_le_norm y).trans (le_mul_of_one_le_right (norm_nonneg _) h1)
    · have hm2 := tendsto_integral_of_tendsto_wassersteinEDist one_le_two ENNReal.ofNat_ne_top
        (Eventually.of_forall hprob) (hasFiniteMoment_of_memLp_id hμ) hW (0 : E) (q := 2) (C := 1)
        zero_le_two (by simp) (by fun_prop : Continuous fun y : E ↦ ‖y‖ ^ 2) fun y ↦ by
          simp only [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two, dist_zero_right, one_mul]
          exact le_add_of_nonneg_left zero_le_one
      simpa only [probMoment_two_eq] using hm2
  · rintro ⟨hweak, hm2⟩
    let Pμ : ProbabilityMeasure E := ⟨μ, inferInstance⟩
    let Pμs : ι → ProbabilityMeasure E := fun i ↦ ⟨μs i, hprob i⟩
    have hP : Tendsto Pμs L (𝓝 Pμ) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak
    have hm2' : Tendsto (fun i ↦ ∫ y, dist y (0 : E) ^ (2 : ℝ≥0∞).toReal ∂(Pμs i : Measure E)) L
        (𝓝 (∫ y, dist y (0 : E) ^ (2 : ℝ≥0∞).toReal ∂(Pμ : Measure E))) := by
      dsimp only [Pμs, Pμ]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, dist_zero_right, ProbabilityMeasure.coe_mk,
        ← probMoment_two_eq] using hm2
    have hW := tendsto_wassersteinEDist_of_tendsto_integral_dist_rpow two_ne_zero
      ENNReal.ofNat_ne_top hP (0 : E) (hasFiniteMoment_of_memLp_id hμ)
      (Eventually.of_forall fun i ↦ by have := hprob i; exact hasFiniteMoment_of_memLp_id (hμs i))
      hm2'
    exact tendsto_zolotarev2Dist_of_tendsto_wassersteinEDist_two hprob hμ hμs hmean hW

end ZolotarevConvergence

/-! ### Sharpness and non-vacuity witness -/

section Witness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Non-vacuity and sharpness witness for the Rio--Bołbotowski upper bound and minimal quadratic
dominance: on any nontrivial space, there exist distinct probability measures $\mu \neq \nu$
with equal means and strictly positive $Z_2(\mu, \nu)$ and $W_2(\mu, \nu)$ attaining exact
equality in the upper bound $Z_2(\mu, \nu) = \frac{1}{2}(\sigma_\mu + \sigma_\nu) W_2(\mu, \nu)$
as well as $\mathcal{C}(\mu, \nu) = m_2(\nu)$. -/
theorem exists_ne_zolotarev2Dist_eq_half_stdDev_mul_wassersteinEDist [Nontrivial E] :
    ∃ μ ν : Measure E, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      MemLp (id : E → E) 2 μ ∧ MemLp (id : E → E) 2 ν ∧ measureMean μ = measureMean ν ∧
      0 < zolotarev2Dist μ ν ∧ 0 < (TauCeti.wassersteinEDist 2 μ ν).toReal ∧
      minDomQuadCost μ ν = probMoment ν 2 ∧
      zolotarev2Dist μ ν =
        ((measureStdDev μ + measureStdDev ν) / 2) * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let μ : Measure E := Measure.dirac 0
  let ν : Measure E := (2 : ℝ≥0∞)⁻¹ • Measure.dirac v + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩
  have hmem_dirac : ∀ a : E, MemLp (id : E → E) 2 (Measure.dirac a) := fun a ↦
    MemLp.of_bound measurable_id.aestronglyMeasurable ‖a‖
      ((ae_eq_dirac' measurable_id).mono fun _ hx ↦ le_of_eq (congrArg norm hx))
  have hμ_lp : MemLp (id : E → E) 2 μ := hmem_dirac 0
  have hν_lp : MemLp (id : E → E) 2 ν :=
    ((hmem_dirac v).smul_measure (by simp)).add_measure ((hmem_dirac (-v)).smul_measure (by simp))
  have hν_mean : measureMean ν = 0 := by
    have hi : ∀ a : E, Integrable (fun x : E ↦ x) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) := fun a ↦
      (integrable_dirac (f := fun x : E ↦ x) (by simp)).smul_measure (by simp)
    rw [measureMean_def, integral_add_measure (hi v) (hi (-v)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv, smul_neg]
  have hmean : measureMean μ = measureMean ν := by rw [measureMean_dirac, hν_mean]
  have hcx : ConvexOrder μ ν :=
    convexOrder_dirac_of_integral_id_eq
      (hasFiniteFirstMoment_iff.mpr ⟨hν_prob, hν_lp.integrable one_le_two⟩)
      (by simpa [measureMean_def] using hν_mean)
  have hmom_μ : probMoment μ 2 = 0 := by
    rw [probMoment_two_eq, integral_dirac]
    simp
  have hmom_ν : probMoment ν 2 = ‖v‖ ^ 2 := by
    have hi : ∀ a : E, Integrable (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) :=
      fun a ↦ (integrable_dirac (f := fun x : E ↦ ‖x‖ ^ 2) (by simp)).smul_measure (by simp)
    rw [probMoment_two_eq, integral_add_measure (hi v) (hi (-v)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, norm_neg, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    ring
  have hvar_μ : measureVariance μ = 0 := measureVariance_dirac 0
  have hvar_ν : measureVariance ν = ‖v‖ ^ 2 := by
    rw [measureVariance_eq_probMoment_sub hν_lp, hmom_ν, hν_mean]
    simp
  have hstd_μ : measureStdDev μ = 0 := measureStdDev_dirac 0
  have hstd_ν : measureStdDev ν = ‖v‖ := by
    rw [measureStdDev_def, hvar_ν, Real.sqrt_sq (norm_nonneg v)]
  have hZ : zolotarev2Dist μ ν = ‖v‖ ^ 2 / 2 := by
    rw [zolotarev2Dist_eq_half_variance_sub_of_convexOrder hcx hμ_lp hν_lp,
      hvar_μ, hvar_ν, sub_zero]
  have hC : minDomQuadCost μ ν = probMoment ν 2 := by
    have hRK := zolotarev2Dist_eq_minDomQuadCost_sub hμ_lp hν_lp hmean
    rw [hZ, hmom_μ, hmom_ν] at hRK
    linarith
  have hW : (TauCeti.wassersteinEDist 2 μ ν).toReal = ‖v‖ := by
    have hdir := TauCeti.wassersteinEDist_dirac_left (p := 2) measurable_edist (0 : E) ν
    change TauCeti.wassersteinEDist 2 μ ν = eLpNorm (fun y : E ↦ edist (0 : E) y) 2 ν at hdir
    have hcongr : eLpNorm (fun y : E ↦ edist (0 : E) y) 2 ν = ENNReal.ofReal ‖v‖ := by
      have hae : (fun y : E ↦ edist (0 : E) y) =ᵐ[ν] fun _ ↦ (‖v‖ₑ : ℝ≥0∞) := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {y : E | edist (0 : E) y ≠ ‖v‖ₑ} ⊆ ({v, -v} : Set E)ᶜ := by
          intro y hy hmem
          apply hy
          rcases hmem with rfl | rfl <;> simp [eDist_eq_eNorm_sub]
        have hzero : ν ({v, -v} : Set E)ᶜ = 0 := by
          simp [ν, Measure.dirac_apply']
        exact measure_mono_null hsub hzero
      rw [eLpNorm_congr_ae hae,
        eLpNorm_const (‖v‖ₑ : ℝ≥0∞) two_ne_zero (IsProbabilityMeasure.ne_zero ν),
        measure_univ, ENNReal.toReal_ofNat, one_div, ENNReal.one_rpow, mul_one,
        eNorm_eq_self, ofReal_norm]
    rw [hdir, hcongr, ENNReal.toReal_ofReal (norm_nonneg v)]
  have hne : μ ≠ ν := fun heq ↦ by
    have hval := congrArg (fun η : Measure E ↦ η ({0} : Set E)) heq
    simp only [μ, ν, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : E)), smul_eq_mul,
      Set.indicator_of_mem (Set.mem_singleton (0 : E)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hv),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr fun h ↦ hv (neg_eq_zero.mp h))]
      at hval
    simp at hval
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨μ, ν, inferInstance, hν_prob, hne, hμ_lp, hν_lp, hmean, ?_, ?_, hC, ?_⟩
  · rw [hZ]; positivity
  · rw [hW]; exact hv_pos
  · rw [hZ, hstd_μ, hstd_ν, hW]; ring

end Witness

end Papers.arxiv_2510_27451
