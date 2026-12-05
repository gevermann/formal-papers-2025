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

public import Papers.arxiv_2510_27451.ConvexDominance1D
public import Papers.arxiv_2510_27451.ZolotarevInequalities

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Zolotarev Projection, Convex-Order Characterization, and Convex-Order Index

This module formalizes the convex-order characterization parts `(i) ↔ (ii) ↔ (iii)` of
Proposition `\ref{prop:cvx_order_char}`, the minimal-second-moment common convex dominants
$\mu \curlyvee \nu$ and Zolotarev projection $\Pi_{\succeq_c \mu}(\nu)$ (`\label{ssec:Zol_proj}`,
`\eqref{eq:triangle_eq}`, `thm:Zol_proj_again`, `prop:Zol_proj`, `\eqref{eq:min_dist}`,
`\eqref{eq:min_dist_2}`), and the convex-order index $\alpha_{\succeq_c}(\nu \mid \mu)$ from
Section 1.3 (`\eqref{eq:proj_alpha}`) for Karol Bołbotowski, *"Bi-martingale optimal transport and
its applications"* (`arXiv:2510.27451v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_27451.minQuadCommonDominants`: minimal-second-moment common convex
  dominants $\mu \curlyvee \nu$.
* `Papers.arxiv_2510_27451.zolotarevProj`: Zolotarev projection
  $\Pi_{\succeq_c \mu}(\nu) = \arg\min_{\rho \succeq_c \mu} Z_2(\nu, \rho)$.
* `Papers.arxiv_2510_27451.convexOrder_iff_zolotarev2Dist_eq`,
  `Papers.arxiv_2510_27451.convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub`,
  `Papers.arxiv_2510_27451.convexOrder_iff_minDomQuadCost_eq`,
  `Papers.arxiv_2510_27451.eq_right_of_mem_minQuadCommonDominants_of_convexOrder`:
  equivalences `(i) ↔ (ii) ↔ (iii)` of Proposition `\ref{prop:cvx_order_char}`.
* `Papers.arxiv_2510_27451.zolotarev2Dist_eq_add_of_mem_minQuadCommonDominants`: triangle
  equality `\eqref{eq:triangle_eq}` along $\overline{\rho} \in \mu \curlyvee \nu$.
* `Papers.arxiv_2510_27451.zolotarevProj_eq_minQuadCommonDominants`,
  `Papers.arxiv_2510_27451.zolotarevProj_comm`,
  `Papers.arxiv_2510_27451.nonempty_zolotarevProj`,
  `Papers.arxiv_2510_27451.smul_add_smul_mem_zolotarevProj`,
  `Papers.arxiv_2510_27451.zolotarevProj_real_eq_singleton`,
  `Papers.arxiv_2510_27451.sInf_zolotarev2Dist_convexOrder_left_eq`,
  `Papers.arxiv_2510_27451.sInf_zolotarev2Dist_convexOrder_right_eq`: Theorem
  `\ref{thm:Zol_proj_again}`, Proposition `\ref{prop:Zol_proj}`, and minimal projection distances
  `\eqref{eq:min_dist}`, `\eqref{eq:min_dist_2}`.
* `Papers.arxiv_2510_27451.convexOrderIndex`,
  `Papers.arxiv_2510_27451.convexOrderIndex_mem_Icc`,
  `Papers.arxiv_2510_27451.convexOrderIndex_eq_one_iff`,
  `Papers.arxiv_2510_27451.convexOrderIndex_eq_neg_one_iff`,
  `Papers.arxiv_2510_27451.sInf_zolotarev2Dist_div_eq_sub_convexOrderIndex`,
  `Papers.arxiv_2510_27451.sInf_zolotarev2Dist_div_eq_add_convexOrderIndex`: Zolotarev
  convex-order index and normalized projection distances `\eqref{eq:proj_alpha}`.

## Source correspondence

* Section `\label{sec:intro}` (`prop:Zol_proj`, `\eqref{eq:proj_alpha}`).
* Section `\label{sec:Zol}` (`prop:cvx_order_char` parts `(i) ↔ (ii) ↔ (iii)`).
* Section `\label{ssec:Zol_proj}` (`\eqref{eq:Zol_projection}`, `\eqref{eq:triangle_eq}`,
  `thm:Zol_proj_again`, `\eqref{eq:min_dist}`, `\eqref{eq:min_dist_2}`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2510_27451

/-! ### Common minimal-second-moment dominants `\mu \curlyvee \nu` and `\Pi_{\succeq_c \mu}(\nu)`
-/

section ProjectionDefs

section MinQuad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Set of common convex dominants of `μ` and `ν` in $\mathcal{P}_2(E)$ attaining the minimal
second moment (`\mu \curlyvee \nu`). -/
@[expose] noncomputable def minQuadCommonDominants (μ ν : Measure E) : Set (Measure E) :=
  {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧ ConvexOrder ν ρ ∧
    IsMinOn (fun η ↦ probMoment η 2)
      {η : Measure E | MemLp (id : E → E) 2 η ∧ ConvexOrder μ η ∧ ConvexOrder ν η} ρ}

/-- Definitional unfolding of `minQuadCommonDominants`. -/
lemma minQuadCommonDominants_def (μ ν : Measure E) :
    minQuadCommonDominants μ ν =
      {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧ ConvexOrder ν ρ ∧
        IsMinOn (fun η ↦ probMoment η 2)
          {η : Measure E | MemLp (id : E → E) 2 η ∧ ConvexOrder μ η ∧ ConvexOrder ν η} ρ} :=
  rfl

/-- Membership characterization for `minQuadCommonDominants`. -/
@[simp, grind =] lemma mem_minQuadCommonDominants_iff {μ ν ρ : Measure E} :
    ρ ∈ minQuadCommonDominants μ ν ↔
      MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧ ConvexOrder ν ρ ∧
        IsMinOn (fun η ↦ probMoment η 2)
          {η : Measure E | MemLp (id : E → E) 2 η ∧ ConvexOrder μ η ∧ ConvexOrder ν η} ρ :=
  Iff.rfl

/-- Every element of `minQuadCommonDominants μ ν` has second moment equal to `minDomQuadCost μ ν`.
-/
theorem probMoment_two_eq_minDomQuadCost_of_mem {μ ν ρ : Measure E}
    (hρ : ρ ∈ minQuadCommonDominants μ ν) :
    probMoment ρ 2 = minDomQuadCost μ ν := by
  rw [mem_minQuadCommonDominants_iff] at hρ
  have hmem : ρ ∈ {η : Measure E | MemLp (id : E → E) 2 η ∧ ConvexOrder μ η ∧ ConvexOrder ν η} :=
    ⟨hρ.1, hρ.2.1, hρ.2.2.1⟩
  have hbdd : BddBelow ((fun η : Measure E ↦ probMoment η 2) ''
      {η : Measure E | MemLp (id : E → E) 2 η ∧ ConvexOrder μ η ∧ ConvexOrder ν η}) :=
    ⟨0, by rintro _ ⟨η, _, rfl⟩; exact probMoment_nonneg η 2⟩
  rw [minDomQuadCost_def]
  refine le_antisymm ?_ (csInf_le hbdd ⟨ρ, hmem, rfl⟩)
  refine le_csInf ⟨probMoment ρ 2, ρ, hmem, rfl⟩ ?_
  rintro _ ⟨η, hη, rfl⟩
  exact hρ.2.2.2 hη

/-- A common `L^2` convex dominant whose second moment equals `minDomQuadCost μ ν` belongs to
`minQuadCommonDominants μ ν`. -/
lemma mem_minQuadCommonDominants_of_eq {μ ν ρ : Measure E} (hρ_lp : MemLp (id : E → E) 2 ρ)
    (hμρ : ConvexOrder μ ρ) (hνρ : ConvexOrder ν ρ)
    (heq : probMoment ρ 2 = minDomQuadCost μ ν) :
    ρ ∈ minQuadCommonDominants μ ν := by
  rw [mem_minQuadCommonDominants_iff]
  refine ⟨hρ_lp, hμρ, hνρ, fun η hη ↦ ?_⟩
  have hbdd : BddBelow ((fun σ : Measure E ↦ probMoment σ 2) ''
      {σ : Measure E | MemLp (id : E → E) 2 σ ∧ ConvexOrder μ σ ∧ ConvexOrder ν σ}) :=
    ⟨0, by rintro _ ⟨σ, _, rfl⟩; exact probMoment_nonneg σ 2⟩
  change probMoment ρ 2 ≤ probMoment η 2
  rw [heq, minDomQuadCost_def]
  exact csInf_le hbdd ⟨η, hη, rfl⟩

/-- Symmetry of `minQuadCommonDominants`: $\mu \curlyvee \nu = \nu \curlyvee \mu$. -/
theorem minQuadCommonDominants_comm (μ ν : Measure E) :
    minQuadCommonDominants μ ν = minQuadCommonDominants ν μ := by
  have hsub : ∀ α β : Measure E, minQuadCommonDominants α β ⊆ minQuadCommonDominants β α :=
    fun α β ρ hρ ↦ by
      rw [mem_minQuadCommonDominants_iff] at hρ ⊢
      exact ⟨hρ.1, hρ.2.2.1, hρ.2.1, fun η ⟨hη_lp, hβη, hαη⟩ ↦ hρ.2.2.2 ⟨hη_lp, hαη, hβη⟩⟩
  exact Set.Subset.antisymm (hsub μ ν) (hsub ν μ)

/-- Convexity of `minQuadCommonDominants μ ν`: convex combinations of minimal common convex
dominants remain minimal common convex dominants. -/
theorem smul_add_smul_mem_minQuadCommonDominants {μ ν ρ₁ ρ₂ : Measure E} {a b : ℝ≥0∞}
    (hab : a + b = 1) (hρ₁ : ρ₁ ∈ minQuadCommonDominants μ ν)
    (hρ₂ : ρ₂ ∈ minQuadCommonDominants μ ν) :
    a • ρ₁ + b • ρ₂ ∈ minQuadCommonDominants μ ν := by
  have h1 := hρ₁
  have h2 := hρ₂
  rw [mem_minQuadCommonDominants_iff] at h1 h2
  have ⟨ha_top, hb_top⟩ := ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)
  have hρ_lp : MemLp (id : E → E) 2 (a • ρ₁ + b • ρ₂) :=
    (h1.1.smul_measure ha_top).add_measure (h2.1.smul_measure hb_top)
  have hμρ : ConvexOrder μ (a • ρ₁ + b • ρ₂) :=
    convexOrder_smul_add_smul_right hab h1.2.1 h2.2.1
  have hνρ : ConvexOrder ν (a • ρ₁ + b • ρ₂) :=
    convexOrder_smul_add_smul_right hab h1.2.2.1 h2.2.2.1
  refine mem_minQuadCommonDominants_of_eq hρ_lp hμρ hνρ ?_
  rw [probMoment_two_smul_add_smul ha_top hb_top h1.1 h2.1,
    probMoment_two_eq_minDomQuadCost_of_mem hρ₁,
    probMoment_two_eq_minDomQuadCost_of_mem hρ₂, ← add_mul,
    ← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one, one_mul]

end MinQuad

section MinQuadInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Non-emptiness of `minQuadCommonDominants μ ν` for $\mu, \nu \in \mathcal{P}_2(E)$ with
equal means. -/
theorem nonempty_minQuadCommonDominants {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    (minQuadCommonDominants μ ν).Nonempty := by
  obtain ⟨ρ, hρ_lp, hμρ, hνρ, hmin, _⟩ := exists_isMinOn_minDomQuadCost hμ hν hmean
  exact ⟨ρ, mem_minQuadCommonDominants_iff.mpr ⟨hρ_lp, hμρ, hνρ, hmin⟩⟩

end MinQuadInner

section ZolProjDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Forward Zolotarev projection of `ν` onto the convex-order cone
above `μ`: $\Pi_{\succeq_c \mu}(\nu) = \arg\min_{\rho \succeq_c \mu} Z_2(\nu, \rho)$. -/
@[expose] noncomputable def zolotarevProj (μ ν : Measure E) : Set (Measure E) :=
  {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧
    IsMinOn (fun η ↦ zolotarev2Dist ν η)
      {η : Measure E | MemLp (id : E → E) 2 η ∧ ConvexOrder μ η} ρ}

/-- Definitional unfolding of `zolotarevProj`. -/
lemma zolotarevProj_def (μ ν : Measure E) :
    zolotarevProj μ ν =
      {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧
        IsMinOn (fun η ↦ zolotarev2Dist ν η)
          {η : Measure E | MemLp (id : E → E) 2 η ∧ ConvexOrder μ η} ρ} :=
  rfl

/-- Membership characterization for `zolotarevProj`. -/
@[simp, grind =] lemma mem_zolotarevProj_iff {μ ν ρ : Measure E} :
    ρ ∈ zolotarevProj μ ν ↔
      MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ ∧
        IsMinOn (fun η ↦ zolotarev2Dist ν η)
          {η : Measure E | MemLp (id : E → E) 2 η ∧ ConvexOrder μ η} ρ :=
  Iff.rfl

end ZolProjDef

end ProjectionDefs

/-! ### Convex-order characterization (`prop:cvx_order_char`, parts `(i) ↔ (ii) ↔ (iii)`) -/

section ConvexOrderChar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Strict convexity of `x ↦ ‖x‖ ^ 2` on a real inner product space. -/
private lemma strictConvexOn_norm_sq : StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right,
      ← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  change ‖a • x + b • y‖ ^ 2 < a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Moment formula for the quadratic Zolotarev potential `x ↦ -(‖x‖ ^ 2 / 2)`. -/
private lemma integral_neg_half_norm_sq_sub_eq {μ ν : Measure E}
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν) :
    (∫ x, (-(‖x‖ ^ 2 / 2)) ∂μ) - (∫ y, (-(‖y‖ ^ 2 / 2)) ∂ν) =
      (probMoment ν 2 - probMoment μ 2) / 2 := by
  have _ := hμ.integrable_norm_pow two_ne_zero
  have _ := hν.integrable_norm_pow two_ne_zero
  rw [integral_neg, integral_neg, integral_div, integral_div, ← probMoment_two_eq,
    ← probMoment_two_eq]
  ring

/-- **Convex-order characterization via $Z_2(\mu, \nu) = \frac{1}{2}(m_2(\nu) - m_2(\mu))$**:
for equal-mean measures $\mu, \nu \in \mathcal{P}_2(E)$, $\mu \preceq_c \nu$ if and only if
$Z_2(\mu, \nu) = \frac{1}{2}\bigl(m_2(\nu) - m_2(\mu)\bigr)$. -/
theorem convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ConvexOrder μ ν ↔ zolotarev2Dist μ ν = (probMoment ν 2 - probMoment μ 2) / 2 := by
  constructor
  · intro hcx
    rw [zolotarev2Dist_eq_half_variance_sub_of_convexOrder hcx hμ hν,
      measureVariance_eq_probMoment_sub hμ, measureVariance_eq_probMoment_sub hν, hmean]
    ring
  · intro hZ
    have hCZ := zolotarev2Dist_eq_minDomQuadCost_sub hμ hν hmean
    have hC_eq : minDomQuadCost μ ν = probMoment ν 2 := by linarith
    obtain ⟨ρ, hρ_lp, hμρ, hνρ, _, hmin⟩ := exists_isMinOn_minDomQuadCost hμ hν hmean
    have hmom_eq : ∫ y, ‖y‖ ^ 2 ∂ν = ∫ z, ‖z‖ ^ 2 ∂ρ := by
      rw [← probMoment_two_eq, ← probMoment_two_eq, ← hmin, hC_eq]
    have h_eq : ν = ρ := (strictConvexOn_integral_eq_iff hνρ strictConvexOn_norm_sq
      (hν.integrable_norm_pow two_ne_zero) (hρ_lp.integrable_norm_pow two_ne_zero)).mp hmom_eq
    exact h_eq ▸ hμρ

/-- **Convex-order characterization via optimality of $-\frac{1}{2}\|x\|^2$**: for equal-mean
measures $\mu, \nu \in \mathcal{P}_2(E)$, $\mu \preceq_c \nu$ holds if and only if
$x \mapsto -\frac{1}{2}\|x\|^2$ attains $Z_2(\mu, \nu)$. -/
theorem convexOrder_iff_zolotarev2Dist_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ConvexOrder μ ν ↔
      (∫ x, (-(‖x‖ ^ 2 / 2)) ∂μ) - (∫ y, (-(‖y‖ ^ 2 / 2)) ∂ν) = zolotarev2Dist μ ν := by
  rw [integral_neg_half_norm_sq_sub_eq hμ hν, eq_comm]
  exact convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub hμ hν hmean

/-- **Maximizer characterization of $-\frac{1}{2}\|x\|^2$ in the Zolotarev dual**:
$u(x) = -\frac{1}{2}\|x\|^2$ maximizes $\int u\,\mathrm{d}(\mu - \nu)$ over `HasOneLipGrad`
potentials if and only if $\mu \preceq_c \nu$. -/
theorem isMaxOn_neg_half_norm_sq_zolotarev_iff_convexOrder {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    IsMaxOn (fun u : E → ℝ ↦ (∫ x, u x ∂μ) - (∫ y, u y ∂ν))
        {u : E → ℝ | HasOneLipGrad u} (fun x ↦ -(‖x‖ ^ 2 / 2)) ↔
      ConvexOrder μ ν := by
  have hfin : zolotarev2EDist μ ν ≠ ⊤ := zolotarev2EDist_ne_top_of_measureMean_eq hμ hν hmean
  constructor
  · intro hmax
    obtain ⟨u, hu, hu_opt⟩ := exists_hasOneLipGrad_zolotarev2Dist_eq_sub_left hμ hν hmean
    have hge : zolotarev2Dist μ ν ≤ (∫ x, (-(‖x‖ ^ 2 / 2)) ∂μ) - (∫ y, (-(‖y‖ ^ 2 / 2)) ∂ν) :=
      hu_opt ▸ hmax hu
    have hle : (∫ x, (-(‖x‖ ^ 2 / 2)) ∂μ) - (∫ y, (-(‖y‖ ^ 2 / 2)) ∂ν) ≤ zolotarev2Dist μ ν :=
      integral_sub_left_le_zolotarev2Dist (hasOneLipGrad_half_norm_sq.neg) hfin
    exact (convexOrder_iff_zolotarev2Dist_eq hμ hν hmean).mpr (le_antisymm hle hge)
  · intro hcx u hu
    have heq := (convexOrder_iff_zolotarev2Dist_eq hμ hν hmean).mp hcx
    exact (integral_sub_left_le_zolotarev2Dist hu hfin).trans_eq heq.symm

/-- **Convex-order characterization via $\mathcal{C}(\mu, \nu) = m_2(\nu)$**:
$\mu \preceq_c \nu$ if and only if $\mathcal{C}(\mu, \nu) = m_2(\nu)$. -/
theorem convexOrder_iff_minDomQuadCost_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ConvexOrder μ ν ↔ minDomQuadCost μ ν = probMoment ν 2 := by
  rw [convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub hμ hν hmean,
    zolotarev2Dist_eq_minDomQuadCost_sub hμ hν hmean]
  constructor <;> intro h <;> linarith

/-- **Uniqueness of minimal common convex dominant under convex order**: when `ConvexOrder μ ν`,
every minimizer $\rho \in \mu \curlyvee \nu$ equals $\nu$. -/
theorem eq_right_of_mem_minQuadCommonDominants_of_convexOrder {μ ν ρ : Measure E}
    (hcx : ConvexOrder μ ν) (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hρ : ρ ∈ minQuadCommonDominants μ ν) :
    ρ = ν := by
  have hmin := probMoment_two_eq_minDomQuadCost_of_mem hρ
  rw [mem_minQuadCommonDominants_iff] at hρ
  exact eq_right_of_isMinOn_minDomQuadCost_of_convexOrder hcx hμ hν hρ.1 hρ.2.2.1 hmin

/-- When `ConvexOrder μ ν` holds in $\mathcal{P}_2(E)$, `minQuadCommonDominants μ ν` reduces to
the singleton `{ν}`. -/
theorem minQuadCommonDominants_eq_singleton_of_convexOrder {μ ν : Measure E}
    (hcx : ConvexOrder μ ν) (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν) :
    minQuadCommonDominants μ ν = {ν} := by
  have : IsProbabilityMeasure μ := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hmean : measureMean μ = measureMean ν := by
    rw [measureMean_def, measureMean_def]
    exact hcx.integral_id_eq
  ext ρ
  refine ⟨fun hρ ↦ eq_right_of_mem_minQuadCommonDominants_of_convexOrder hcx hμ hν hρ, ?_⟩
  rintro rfl
  exact mem_minQuadCommonDominants_of_eq hν hcx (ConvexOrder.refl hcx.hasFiniteFirstMoment_right)
    ((convexOrder_iff_minDomQuadCost_eq hμ hν hmean).mp hcx).symm

/-- **Convex-order characterization via $\mu \curlyvee \nu = \{\nu\}$**:
$\mu \preceq_c \nu$ if and only if $\mu \curlyvee \nu = \{\nu\}$. -/
theorem convexOrder_iff_minQuadCommonDominants_eq_singleton {μ ν : Measure E}
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν) :
    ConvexOrder μ ν ↔ minQuadCommonDominants μ ν = {ν} :=
  ⟨fun hcx ↦ minQuadCommonDominants_eq_singleton_of_convexOrder hcx hμ hν,
    fun h ↦ (mem_minQuadCommonDominants_iff.mp (h ▸ Set.mem_singleton ν)).2.1⟩

end ConvexOrderChar

/-! ### Triangle equality `\eqref{eq:triangle_eq}` and Zolotarev projection theorem
`\ref{thm:Zol_proj_again}` -/

section ZolotarevProjectionTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Helper converting `MemLp (id : E → E) p μ` on a finite measure into `TauCeti.HasFiniteMoment`.
-/
private lemma hasFiniteMoment_of_memLp_id {p : ℝ≥0∞} {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : MemLp (id : E → E) p μ) : TauCeti.HasFiniteMoment p μ := by
  refine (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
    measurable_edist_right.aestronglyMeasurable).mpr ?_
  exact (memLp_congr_eNorm hμ.aestronglyMeasurable measurable_edist_right.aestronglyMeasurable
    (ae_of_all μ fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hμ

/-- Separation property of `zolotarev2Dist` on $\mathcal{P}_2^b(E)$:
`zolotarev2Dist μ ν = 0 ↔ μ = ν`. -/
theorem zolotarev2Dist_eq_zero_iff {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    zolotarev2Dist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun hZ ↦ ?_, fun h ↦ h ▸ zolotarev2Dist_self ν⟩
  have hrio := wassersteinEDist_sq_div_four_le_zolotarev2Dist hμ hν hmean
  rw [hZ] at hrio
  have hW_toReal : (TauCeti.wassersteinEDist 2 μ ν).toReal = 0 := by nlinarith
  have hW_fin : TauCeti.wassersteinEDist 2 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_of_memLp_id hμ)).mp (hasFiniteMoment_of_memLp_id hν)
  have hW0 : TauCeti.wassersteinEDist 2 μ ν = 0 :=
    (ENNReal.ofReal_toReal hW_fin).symm.trans (by rw [hW_toReal, ENNReal.ofReal_zero])
  exact (TauCeti.wassersteinEDist_eq_zero_iff two_ne_zero ENNReal.ofNat_ne_top μ ν).mp hW0

/-- Distinct measures $\mu \neq \nu$ in $\mathcal{P}_2^b(E)$ have strictly positive Zolotarev-2
distance $0 < Z_2(\mu, \nu)$. -/
theorem zolotarev2Dist_pos_of_ne {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (hne : μ ≠ ν) :
    0 < zolotarev2Dist μ ν :=
  lt_of_le_of_ne (zolotarev2Dist_nonneg μ ν)
    fun h ↦ hne ((zolotarev2Dist_eq_zero_iff hμ hν hmean).mp h.symm)

/-- **Triangle equality**: every
$\overline{\rho} \in \mu \curlyvee \nu$ lies on a $Z_2$-geodesic between $\mu$ and $\nu$, i.e.
$Z_2(\mu, \nu) = Z_2(\mu, \overline{\rho}) + Z_2(\overline{\rho}, \nu)$. -/
theorem zolotarev2Dist_eq_add_of_mem_minQuadCommonDominants {μ ν ρ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (hρ : ρ ∈ minQuadCommonDominants μ ν) :
    zolotarev2Dist μ ν = zolotarev2Dist μ ρ + zolotarev2Dist ρ ν := by
  have hC := probMoment_two_eq_minDomQuadCost_of_mem hρ
  rw [mem_minQuadCommonDominants_iff] at hρ
  obtain ⟨hρ_lp, hμρ, hνρ, _⟩ := hρ
  have : IsProbabilityMeasure ρ := hμρ.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hmean_μρ : measureMean μ = measureMean ρ := by
    rw [measureMean_def, measureMean_def]
    exact hμρ.integral_id_eq
  have hmean_νρ : measureMean ν = measureMean ρ := by
    rw [measureMean_def, measureMean_def]
    exact hνρ.integral_id_eq
  have hZ_μρ : zolotarev2Dist μ ρ = (probMoment ρ 2 - probMoment μ 2) / 2 :=
    (convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub hμ hρ_lp hmean_μρ).mp hμρ
  have hZ_νρ : zolotarev2Dist ν ρ = (probMoment ρ 2 - probMoment ν 2) / 2 :=
    (convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub hν hρ_lp hmean_νρ).mp hνρ
  have hZ_μν := zolotarev2Dist_eq_minDomQuadCost_sub hμ hν hmean
  rw [zolotarev2Dist_comm ρ ν, hZ_μρ, hZ_νρ, hC]
  linarith

/-- Key projection comparison chain for any competitor `ρ ≽_c μ` and
`ρ₀ ∈ minQuadCommonDominants μ ν`. -/
private lemma zolotarev2Dist_chain_of_convexOrder {μ ν ρ₀ ρ : Measure E}
    [IsProbabilityMeasure ν] (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    (hρ₀ : ρ₀ ∈ minQuadCommonDominants μ ν)
    (hρ_lp : MemLp (id : E → E) 2 ρ) (hμρ : ConvexOrder μ ρ) :
    ∃ ρ' : Measure E, ρ' ∈ minQuadCommonDominants ν ρ ∧
      MemLp (id : E → E) 2 ρ' ∧ ConvexOrder μ ρ' ∧ ConvexOrder ν ρ' ∧
      zolotarev2Dist ν ρ = zolotarev2Dist ν ρ' + zolotarev2Dist ρ' ρ ∧
      (probMoment ρ₀ 2 - probMoment ν 2) / 2 ≤ (probMoment ρ' 2 - probMoment ν 2) / 2 ∧
      (probMoment ρ' 2 - probMoment ν 2) / 2 = zolotarev2Dist ν ρ' ∧
      zolotarev2Dist ν ρ₀ = (probMoment ρ₀ 2 - probMoment ν 2) / 2 := by
  have : IsProbabilityMeasure ρ := hμρ.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hmean_μρ : measureMean μ = measureMean ρ := by
    rw [measureMean_def, measureMean_def]
    exact hμρ.integral_id_eq
  have hmean_νρ : measureMean ν = measureMean ρ := hmean.symm.trans hmean_μρ
  obtain ⟨ρ', hρ'_mem⟩ := nonempty_minQuadCommonDominants hν hρ_lp hmean_νρ
  have hρ'_unfold := hρ'_mem
  rw [mem_minQuadCommonDominants_iff] at hρ'_unfold
  obtain ⟨hρ'_lp, hνρ', hρρ', _⟩ := hρ'_unfold
  have hμρ' : ConvexOrder μ ρ' := hμρ.trans hρρ'
  have hρ₀_unfold := hρ₀
  rw [mem_minQuadCommonDominants_iff] at hρ₀_unfold
  have hmom_le : probMoment ρ₀ 2 ≤ probMoment ρ' 2 := hρ₀_unfold.2.2.2 ⟨hρ'_lp, hμρ', hνρ'⟩
  have : IsProbabilityMeasure ρ' := hνρ'.hasFiniteFirstMoment_right.isProbabilityMeasure
  have : IsProbabilityMeasure ρ₀ := hρ₀_unfold.2.1.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hmean_νρ' : measureMean ν = measureMean ρ' := by
    rw [measureMean_def, measureMean_def]
    exact hνρ'.integral_id_eq
  have hmean_νρ₀ : measureMean ν = measureMean ρ₀ := by
    rw [measureMean_def, measureMean_def]
    exact hρ₀_unfold.2.2.1.integral_id_eq
  refine ⟨ρ', hρ'_mem, hρ'_lp, hμρ', hνρ',
    zolotarev2Dist_eq_add_of_mem_minQuadCommonDominants hν hρ_lp hmean_νρ hρ'_mem,
    by linarith,
    ((convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub hν hρ'_lp hmean_νρ').mp hνρ').symm,
    (convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub hν hρ₀_unfold.1 hmean_νρ₀).mp
      hρ₀_unfold.2.2.1⟩

/-- **Identification of the Zolotarev projection with minimal-moment common dominants**:
for $\mu, \nu \in \mathcal{P}_2^b(E)$, $\Pi_{\succeq_c \mu}(\nu) = \mu \curlyvee \nu$. -/
theorem zolotarevProj_eq_minQuadCommonDominants {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    zolotarevProj μ ν = minQuadCommonDominants μ ν := by
  ext ρ
  constructor
  · intro hρ
    rw [mem_zolotarevProj_iff] at hρ
    obtain ⟨hρ_lp, hμρ, hmin⟩ := hρ
    obtain ⟨ρ₀, hρ₀_mem⟩ := nonempty_minQuadCommonDominants hμ hν hmean
    have hρ₀_unfold := hρ₀_mem
    rw [mem_minQuadCommonDominants_iff] at hρ₀_unfold
    have hle_ρ : zolotarev2Dist ν ρ ≤ zolotarev2Dist ν ρ₀ :=
      hmin ⟨hρ₀_unfold.1, hρ₀_unfold.2.1⟩
    obtain ⟨ρ', hρ'_mem, hρ'_lp, hμρ', hνρ', htri, hmom_le, hZ_νρ', hZ_νρ₀⟩ :=
      zolotarev2Dist_chain_of_convexOrder hν hmean hρ₀_mem hρ_lp hμρ
    have hZ_nn : 0 ≤ zolotarev2Dist ρ' ρ := zolotarev2Dist_nonneg ρ' ρ
    have hmom_eq : probMoment ρ' 2 = probMoment ρ₀ 2 := by
      change zolotarev2Dist ν ρ ≤ zolotarev2Dist ν ρ₀ at hle_ρ
      linarith
    have hZ0 : zolotarev2Dist ρ' ρ = 0 := by
      change zolotarev2Dist ν ρ ≤ zolotarev2Dist ν ρ₀ at hle_ρ
      linarith
    have : IsProbabilityMeasure ρ := hμρ.hasFiniteFirstMoment_right.isProbabilityMeasure
    have : IsProbabilityMeasure ρ' := hνρ'.hasFiniteFirstMoment_right.isProbabilityMeasure
    have hmean_ρ'ρ : measureMean ρ' = measureMean ρ := by
      have hρ'_unfold := hρ'_mem
      rw [mem_minQuadCommonDominants_iff] at hρ'_unfold
      rw [measureMean_def, measureMean_def]
      exact hρ'_unfold.2.2.1.integral_id_eq.symm
    have h_eq : ρ' = ρ := (zolotarev2Dist_eq_zero_iff hρ'_lp hρ_lp hmean_ρ'ρ).mp hZ0
    rw [← h_eq]
    refine mem_minQuadCommonDominants_of_eq hρ'_lp hμρ' hνρ' ?_
    rw [hmom_eq, probMoment_two_eq_minDomQuadCost_of_mem hρ₀_mem]
  · intro hρ_mem
    have hρ_unfold := hρ_mem
    rw [mem_minQuadCommonDominants_iff] at hρ_unfold
    rw [mem_zolotarevProj_iff]
    refine ⟨hρ_unfold.1, hρ_unfold.2.1, fun η ⟨hη_lp, hμη⟩ ↦ ?_⟩
    obtain ⟨ρ', _, _, _, _, htri, hmom_le, hZ_νρ', hZ_νρ⟩ :=
      zolotarev2Dist_chain_of_convexOrder hν hmean hρ_mem hη_lp hμη
    have hZ_nn : 0 ≤ zolotarev2Dist ρ' η := zolotarev2Dist_nonneg ρ' η
    change zolotarev2Dist ν ρ ≤ zolotarev2Dist ν η
    linarith

/-- **Symmetry of the forward Zolotarev projection**:
$\Pi_{\succeq_c \mu}(\nu) = \Pi_{\succeq_c \nu}(\mu)$ for equal-mean $\mu, \nu \in
\mathcal{P}_2(E)$. -/
theorem zolotarevProj_comm {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    zolotarevProj μ ν = zolotarevProj ν μ := by
  rw [zolotarevProj_eq_minQuadCommonDominants hμ hν hmean,
    zolotarevProj_eq_minQuadCommonDominants hν hμ hmean.symm, minQuadCommonDominants_comm]

/-- **Nonemptiness of the Zolotarev projection**: `zolotarevProj μ ν` is nonempty for
equal-mean $\mu, \nu \in \mathcal{P}_2(E)$. -/
theorem nonempty_zolotarevProj {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    (zolotarevProj μ ν).Nonempty := by
  rw [zolotarevProj_eq_minQuadCommonDominants hμ hν hmean]
  exact nonempty_minQuadCommonDominants hμ hν hmean

/-- **Convexity of the Zolotarev projection set**: `zolotarevProj μ ν` is closed under
convex combinations $a \rho_1 + b \rho_2$ for $a, b \in [0, \infty]$ with $a + b = 1$. -/
theorem smul_add_smul_mem_zolotarevProj {μ ν ρ₁ ρ₂ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) {a b : ℝ≥0∞} (hab : a + b = 1)
    (hρ₁ : ρ₁ ∈ zolotarevProj μ ν) (hρ₂ : ρ₂ ∈ zolotarevProj μ ν) :
    a • ρ₁ + b • ρ₂ ∈ zolotarevProj μ ν := by
  rw [zolotarevProj_eq_minQuadCommonDominants hμ hν hmean] at hρ₁ hρ₂ ⊢
  exact smul_add_smul_mem_minQuadCommonDominants hab hρ₁ hρ₂

/-- Real-parameter convexity of `zolotarevProj μ ν` for $t \in [0, 1]$. -/
theorem ofReal_smul_add_mem_zolotarevProj {μ ν ρ₁ ρ₂ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hρ₁ : ρ₁ ∈ zolotarevProj μ ν) (hρ₂ : ρ₂ ∈ zolotarevProj μ ν) :
    ENNReal.ofReal t • ρ₁ + ENNReal.ofReal (1 - t) • ρ₂ ∈ zolotarevProj μ ν := by
  have hab : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
    rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2), add_sub_cancel, ENNReal.ofReal_one]
  exact smul_add_smul_mem_zolotarevProj hμ hν hmean hab hρ₁ hρ₂

/-- **Minimal Zolotarev distance from `ν` to `{ρ ≽_c μ}`**: minimal distance from `ν` to
the forward cone $\{\rho \succeq_c \mu\}$, expressed via any $\rho_0 \in \mu \curlyvee \nu$ and
via $Z_2(\mu, \nu)$. -/
theorem sInf_zolotarev2Dist_convexOrder_left_eq {μ ν ρ₀ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (hρ₀ : ρ₀ ∈ minQuadCommonDominants μ ν) :
    sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ}) =
      (probMoment ρ₀ 2 - probMoment ν 2) / 2 ∧
    sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ}) =
      (zolotarev2Dist μ ν - (probMoment ν 2 - probMoment μ 2) / 2) / 2 := by
  have hproj : ρ₀ ∈ zolotarevProj μ ν := by
    rwa [zolotarevProj_eq_minQuadCommonDominants hμ hν hmean]
  rw [mem_zolotarevProj_iff] at hproj
  have hbdd : BddBelow ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
      {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ}) :=
    ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact zolotarev2Dist_nonneg ν ρ⟩
  have hinf : sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
      {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ}) = zolotarev2Dist ν ρ₀ :=
    le_antisymm (csInf_le hbdd ⟨ρ₀, ⟨hproj.1, hproj.2.1⟩, rfl⟩)
      (le_csInf ⟨zolotarev2Dist ν ρ₀, ρ₀, ⟨hproj.1, hproj.2.1⟩, rfl⟩
        (by rintro _ ⟨ρ, hρ, rfl⟩; exact hproj.2.2 hρ))
  have hmom := probMoment_two_eq_minDomQuadCost_of_mem hρ₀
  rw [mem_minQuadCommonDominants_iff] at hρ₀
  have : IsProbabilityMeasure ρ₀ := hρ₀.2.1.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hmean_νρ₀ : measureMean ν = measureMean ρ₀ := by
    rw [measureMean_def, measureMean_def]
    exact hρ₀.2.2.1.integral_id_eq
  have hZ_νρ₀ : zolotarev2Dist ν ρ₀ = (probMoment ρ₀ 2 - probMoment ν 2) / 2 :=
    (convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub hν hρ₀.1 hmean_νρ₀).mp hρ₀.2.2.1
  have hZ_μν := zolotarev2Dist_eq_minDomQuadCost_sub hμ hν hmean
  refine ⟨hinf.trans hZ_νρ₀, ?_⟩
  rw [hinf, hZ_νρ₀, hmom]
  linarith

/-- **Minimal Zolotarev distance from `μ` to `{ρ ≽_c ν}`**: minimal distance from `μ` to
the forward cone $\{\rho \succeq_c \nu\}$, expressed via any $\rho_0 \in \mu \curlyvee \nu$ and
via $Z_2(\mu, \nu)$. -/
theorem sInf_zolotarev2Dist_convexOrder_right_eq {μ ν ρ₀ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (hρ₀ : ρ₀ ∈ minQuadCommonDominants μ ν) :
    sInf ((fun ρ : Measure E ↦ zolotarev2Dist μ ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder ν ρ}) =
      (probMoment ρ₀ 2 - probMoment μ 2) / 2 ∧
    sInf ((fun ρ : Measure E ↦ zolotarev2Dist μ ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder ν ρ}) =
      (zolotarev2Dist μ ν - (probMoment μ 2 - probMoment ν 2) / 2) / 2 := by
  have hρ₀' : ρ₀ ∈ minQuadCommonDominants ν μ := by
    rwa [minQuadCommonDominants_comm ν μ]
  have hs := sInf_zolotarev2Dist_convexOrder_left_eq hν hμ hmean.symm hρ₀'
  rw [zolotarev2Dist_comm ν μ] at hs
  exact hs

/-- **One-dimensional uniqueness of the Zolotarev projection**: on $E = \mathbb{R}$,
$\Pi_{\succeq_c \mu}(\nu) = \{\mu \vee \nu\}$. -/
theorem zolotarevProj_real_eq_singleton {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : ℝ → ℝ) 2 μ) (hν : MemLp (id : ℝ → ℝ) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    zolotarevProj μ ν =
      {convexOrderSup1D μ ν
        (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ.integrable one_le_two⟩)
        (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν.integrable one_le_two⟩)
        (by simpa only [measureMean_def] using hmean)} := by
  let hμ_ffm : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ.integrable one_le_two⟩
  let hν_ffm : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν.integrable one_le_two⟩
  let hmean' : ∫ y, y ∂μ = ∫ y, y ∂ν := by simpa only [measureMean_def] using hmean
  let σ : Measure ℝ := convexOrderSup1D μ ν hμ_ffm hν_ffm hmean'
  let f : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
  have hf_strict : StrictConvexEReal f :=
    StrictConvexOn.strictConvexEReal <| by
      simpa only [Real.norm_eq_abs, sq_abs] using strictConvexOn_norm_sq (E := ℝ)
  have ⟨hf_conv, hf_bot, _⟩ := (strictConvexEReal_def f).mp hf_strict
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
  have hσ_lp : MemLp (id : ℝ → ℝ) 2 σ := by
    obtain ⟨ρ₀, hρ₀_mem⟩ := nonempty_minQuadCommonDominants hμ hν hmean
    rw [mem_minQuadCommonDominants_iff] at hρ₀_mem
    have hσρ₀ : ConvexOrder σ ρ₀ :=
      (convexOrder_convexOrderSup1D_iff hμ_ffm hν_ffm hmean').mpr
        ⟨hρ₀_mem.2.1, hρ₀_mem.2.2.1⟩
    have hle := erealIntegral_convexOrder_le hσρ₀ hf_conv hf_lsc hf_bot
    have hσ_nn : ∀ z : ℝ, 0 ≤ f z := fun z ↦ EReal.coe_nonneg.mpr (sq_nonneg z)
    have hρ₀_sq : Integrable (fun z : ℝ ↦ z ^ 2) ρ₀ := by
      simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hρ₀_mem.1.integrable_norm_pow two_ne_zero
    have hρ₀_int : erealIntegral ρ₀ f = ((∫ z : ℝ, z ^ 2 ∂ρ₀ : ℝ) : EReal) :=
      erealIntegral_coe_of_integrable hρ₀_sq
    rw [erealIntegral_eq_lintegral_of_nonneg hσ_nn, hρ₀_int] at hle
    have hlt_top : ((∫⁻ z : ℝ, (f z).toENNReal ∂σ : ℝ≥0∞) : EReal) < ⊤ :=
      lt_of_le_of_lt hle (EReal.coe_lt_top _)
    have hlint_lt : ∫⁻ z : ℝ, (f z).toENNReal ∂σ < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦ by simp [htop] at hlt_top
    have hsq_int : Integrable (fun z : ℝ ↦ ‖z‖ ^ 2) σ := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine hlint_lt.trans_eq' (lintegral_congr fun z ↦ ?_)
      simp only [f, EReal.real_coe_toENNReal, Real.norm_eq_abs, sq_abs,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg z)]
    exact (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hsq_int
  have hμσ : ConvexOrder μ σ := convexOrder_left_convexOrderSup1D hμ_ffm hν_ffm hmean'
  have hνσ : ConvexOrder ν σ := convexOrder_right_convexOrderSup1D hμ_ffm hν_ffm hmean'
  have hσ_sq : Integrable (fun z : ℝ ↦ z ^ 2) σ := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hσ_lp.integrable_norm_pow two_ne_zero
  have hσ_mem : σ ∈ minQuadCommonDominants μ ν := by
    rw [mem_minQuadCommonDominants_iff]
    refine ⟨hσ_lp, hμσ, hνσ, fun η ⟨hη_lp, hμη, hνη⟩ ↦ ?_⟩
    have hση : ConvexOrder σ η :=
      (convexOrder_convexOrderSup1D_iff hμ_ffm hν_ffm hmean').mpr ⟨hμη, hνη⟩
    change probMoment σ 2 ≤ probMoment η 2
    rw [probMoment_two_eq, probMoment_two_eq]
    exact hση.integral_le strictConvexOn_norm_sq.convexOn (by fun_prop)
      (hσ_lp.integrable_norm_pow two_ne_zero) (hη_lp.integrable_norm_pow two_ne_zero)
  rw [zolotarevProj_eq_minQuadCommonDominants hμ hν hmean]
  ext ρ
  refine ⟨fun hρ ↦ ?_, fun hρ ↦ ?_⟩
  · have hmom_ρ := probMoment_two_eq_minDomQuadCost_of_mem hρ
    have hmom_σ := probMoment_two_eq_minDomQuadCost_of_mem hσ_mem
    rw [mem_minQuadCommonDominants_iff] at hρ
    have hρ_sq : Integrable (fun z : ℝ ↦ z ^ 2) ρ := by
      simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hρ.1.integrable_norm_pow two_ne_zero
    have hρ_min : erealIntegral ρ f = erealIntegral σ f := by
      rw [erealIntegral_coe_of_integrable hρ_sq, erealIntegral_coe_of_integrable hσ_sq]
      have hint_eq : ∫ z : ℝ, z ^ 2 ∂ρ = ∫ z : ℝ, z ^ 2 ∂σ := by
        have h1 : probMoment ρ 2 = probMoment σ 2 := hmom_ρ.trans hmom_σ.symm
        simpa only [probMoment_two_eq, Real.norm_eq_abs, sq_abs] using h1
      rw [hint_eq]
    have hfin : erealIntegral σ f < ⊤ := by
      rw [erealIntegral_coe_of_integrable hσ_sq]
      exact EReal.coe_lt_top _
    exact eq_convexOrderSup1D_of_isMinOn_strictConvexEReal hμ_ffm hν_ffm hmean' hf_strict hf_lsc
      hfin ⟨hρ.2.1, hρ.2.2.1⟩ hρ_min
  · rwa [Set.mem_singleton_iff.mp hρ]

end ZolotarevProjectionTheorem

/-! ### Zolotarev convex-order index `\eqref{eq:proj_alpha}` -/

section ConvexOrderIndex

section IndexDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Convex-order index measuring how close a pair $(\mu, \nu)$
of equal-mean second-moment measures is to convex order in either direction:
$\alpha_{\succeq_c}(\nu \mid \mu) = \frac{m_2(\nu) - m_2(\mu)}{2 Z_2(\mu, \nu)}$. -/
@[expose] noncomputable def convexOrderIndex (ν μ : Measure E) : ℝ :=
  (probMoment ν 2 - probMoment μ 2) / (2 * zolotarev2Dist μ ν)

/-- Definitional unfolding of `convexOrderIndex`. -/
lemma convexOrderIndex_def (ν μ : Measure E) :
    convexOrderIndex ν μ = (probMoment ν 2 - probMoment μ 2) / (2 * zolotarev2Dist μ ν) :=
  rfl

/-- Antisymmetry of `convexOrderIndex` under swapping `μ` and `ν`. -/
lemma convexOrderIndex_swap (ν μ : Measure E) :
    convexOrderIndex μ ν = -convexOrderIndex ν μ := by
  rw [convexOrderIndex_def, convexOrderIndex_def, zolotarev2Dist_comm ν μ]
  ring

end IndexDef

section IndexProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper expressing both minimal projection distances directly in terms of `zolotarev2Dist μ ν`
and `probMoment`. -/
private lemma sInf_zolotarev2Dist_convexOrder_eq_sub {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ}) =
      (zolotarev2Dist μ ν - (probMoment ν 2 - probMoment μ 2) / 2) / 2 ∧
    sInf ((fun ρ : Measure E ↦ zolotarev2Dist μ ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder ν ρ}) =
      (zolotarev2Dist μ ν - (probMoment μ 2 - probMoment ν 2) / 2) / 2 := by
  obtain ⟨ρ₀, hρ₀⟩ := nonempty_minQuadCommonDominants hμ hν hmean
  exact ⟨(sInf_zolotarev2Dist_convexOrder_left_eq hμ hν hmean hρ₀).2,
    (sInf_zolotarev2Dist_convexOrder_right_eq hμ hν hmean hρ₀).2⟩

/-- Bounds `-1 ≤ convexOrderIndex ν μ ≤ 1` (`\alpha_{\succeq_c}(\nu \mid \mu) \in [-1, 1]`) for
equal-mean measures $\mu, \nu \in \mathcal{P}_2(E)$. -/
theorem convexOrderIndex_mem_Icc {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    -1 ≤ convexOrderIndex ν μ ∧ convexOrderIndex ν μ ≤ 1 := by
  by_cases hne : μ = ν
  · subst hne
    rw [convexOrderIndex_def, sub_self, zero_div]
    norm_num
  · have hpos : 0 < zolotarev2Dist μ ν := zolotarev2Dist_pos_of_ne hμ hν hmean hne
    have hs := sInf_zolotarev2Dist_convexOrder_eq_sub hμ hν hmean
    have hnn₁ : 0 ≤ sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ}) := by
      refine Real.sInf_nonneg ?_
      rintro _ ⟨ρ, _, rfl⟩
      exact zolotarev2Dist_nonneg ν ρ
    have hnn₂ : 0 ≤ sInf ((fun ρ : Measure E ↦ zolotarev2Dist μ ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder ν ρ}) := by
      refine Real.sInf_nonneg ?_
      rintro _ ⟨ρ, _, rfl⟩
      exact zolotarev2Dist_nonneg μ ρ
    rw [hs.1] at hnn₁
    rw [hs.2] at hnn₂
    have h2pos : 0 < 2 * zolotarev2Dist μ ν := mul_pos two_pos hpos
    rw [convexOrderIndex_def, le_div_iff₀ h2pos, div_le_iff₀ h2pos]
    constructor <;> linarith

/-- Saturation at the upper endpoint: for distinct equal-mean measures $\mu \neq \nu$ in
$\mathcal{P}_2(E)$, $\alpha_{\succeq_c}(\nu \mid \mu) = 1$ if and only if $\mu \preceq_c \nu$. -/
theorem convexOrderIndex_eq_one_iff {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (hne : μ ≠ ν) :
    convexOrderIndex ν μ = 1 ↔ ConvexOrder μ ν := by
  have h2pos : 0 < 2 * zolotarev2Dist μ ν :=
    mul_pos two_pos (zolotarev2Dist_pos_of_ne hμ hν hmean hne)
  rw [convexOrderIndex_def, div_eq_one_iff_eq h2pos.ne',
    convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub hμ hν hmean]
  constructor <;> intro h <;> linarith

/-- Saturation at the lower endpoint: for distinct equal-mean measures $\mu \neq \nu$ in
$\mathcal{P}_2(E)$, $\alpha_{\succeq_c}(\nu \mid \mu) = -1$ if and only if $\nu \preceq_c \mu$. -/
theorem convexOrderIndex_eq_neg_one_iff {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (hne : μ ≠ ν) :
    convexOrderIndex ν μ = -1 ↔ ConvexOrder ν μ := by
  have h := convexOrderIndex_eq_one_iff hν hμ hmean.symm hne.symm
  rw [convexOrderIndex_swap] at h
  simpa only [neg_eq_iff_eq_neg] using h

/-- **Normalized projection distance (first identity)**:
$\frac{\min_{\rho \succeq_c \mu} Z_2(\nu, \rho)}{Z_2(\mu, \nu)} =
\frac{1 - \alpha_{\succeq_c}(\nu \mid \mu)}{2}$. -/
theorem sInf_zolotarev2Dist_div_eq_sub_convexOrderIndex {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (hne : μ ≠ ν) :
    sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ}) / zolotarev2Dist μ ν =
      (1 - convexOrderIndex ν μ) / 2 := by
  have hZ_ne : zolotarev2Dist μ ν ≠ 0 := (zolotarev2Dist_pos_of_ne hμ hν hmean hne).ne'
  rw [(sInf_zolotarev2Dist_convexOrder_eq_sub hμ hν hmean).1, convexOrderIndex_def]
  field_simp [hZ_ne]

/-- **Normalized projection distance (second identity)**:
$\frac{\min_{\rho \succeq_c \nu} Z_2(\mu, \rho)}{Z_2(\mu, \nu)} =
\frac{1 + \alpha_{\succeq_c}(\nu \mid \mu)}{2}$. -/
theorem sInf_zolotarev2Dist_div_eq_add_convexOrderIndex {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (hne : μ ≠ ν) :
    sInf ((fun ρ : Measure E ↦ zolotarev2Dist μ ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder ν ρ}) / zolotarev2Dist μ ν =
      (1 + convexOrderIndex ν μ) / 2 := by
  have hZ_ne : zolotarev2Dist μ ν ≠ 0 := (zolotarev2Dist_pos_of_ne hμ hν hmean hne).ne'
  rw [(sInf_zolotarev2Dist_convexOrder_eq_sub hμ hν hmean).2, convexOrderIndex_def]
  field_simp [hZ_ne]
  ring

end IndexProps

end ConvexOrderIndex

end Papers.arxiv_2510_27451
