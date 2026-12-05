module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elías Moreno, J. J. Serrano-Pérez, F.
   Torres-Ruiz, "Consistency of Bayes factors for linear models", arXiv:2505.11705 (v1),
   https://arxiv.org/abs/2505.11705, DOI: https://doi.org/10.1007/s13398-024-01685-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11705.BoundariesAndPosterior
public import Papers.arxiv_2505_11705.ResidualRatioBounds

import Papers.arxiv_2505_11705.DeterministicLaplace
import Papers.arxiv_2505_11705.ProportionalLaplaceCore
import Papers.arxiv_2505_11705.ProportionalLaplaceLimits
import Papers.arxiv_2505_11705.ResidualRatioAsymptotics
import Papers.arxiv_2505_11705.SublinearNull

/-!
# Proportional-Regime Consistency, Theorem 2, and Exact Boundary Refutations

Proportional-regime (`p_k / n_k → 1 / r < 1`) consistency and inconsistency theorems under both
the null model $M_0$ and alternative models $M_p$, proved under standard Lean axioms for
`arXiv:2505.11705v1` (Theorem 2 `\label{asymptoticb1}`, Section 5 `\label{pprob}`, Section 6
`\label{conc}`, and Appendix A.3 `\label{secA3}`).

## Main declarations

- **Proportional $M_0$ consistency**: `isConsistentUnderNull_proportional_nullModel` and
  `tendstoInMeasure_posteriorProbNull_proportional_null` for `FS`, `IPH`, `IP`, `Bayarri`, and
  `ZS`.
- **Theorem 2 (`\label{asymptoticb1}`) parts i–v**: per-prior consistency (`boundary < δ`) and
  inconsistency (`0 ≤ δ < boundary`, or all `0 ≤ δ` for `FS`) theorems for `IP`, `IPH`, `ZS`
  (repaired `trueBoundaryZS`), `FS`, and `Bayarri` (repaired `trueBoundaryBayarri`), together
  with the bundled `theorem2_asymptoticb1`.
- **Discrepancy 4 & 5 genuine-carrier counterexamples**:
  `discrepancy4_zs_proportional_counterexample`,
  `discrepancy5_bayarri_proportional_counterexample`, `iph_boundary_drift_counterexample`, and
  `proportionalRegime_nonvacuity_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_11705

/-! ### Section 1: Proportional Dimension and Antitone Transfer Helpers -/

section Helpers

private lemma proportional_dim_facts {ιSeq κSeq : ℕ → Type*}
    [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
    (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop) {r : ℝ} (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) atTop (𝓝 r)) :
    Tendsto (fun k ↦ Fintype.card (κSeq k) - 1) atTop atTop ∧
      (∀ᶠ k in atTop, 1 ≤ Fintype.card (ιSeq k) ∧
        Fintype.card (κSeq k) - 1 ≤ Fintype.card (ιSeq k)) := by
  have hr0 : 0 < r := by linarith only [hr]
  have hp_top : Tendsto (fun k ↦ Fintype.card (κSeq k) - 1) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro b
    filter_upwards [hnp.eventually (Ioo_mem_nhds hr0 (by linarith : r < 2 * r)),
      (tendsto_natCast_atTop_atTop.comp hn_top).eventually
        (eventually_ge_atTop (2 * r * (b : ℝ)))] with k hnk hn2
    have hp_ne : ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) ≠ 0 := fun h0 ↦ by
      rw [h0, div_zero] at hnk; exact lt_irrefl 0 hnk.1
    have hp_pos : (0 : ℝ) < ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) hp_ne.symm
    have h_ub := (div_le_iff₀ hp_pos).mp hnk.2.le
    exact_mod_cast le_of_mul_le_mul_left (hn2.trans h_ub) (by positivity : 0 < 2 * r)
  have hev : ∀ᶠ k in atTop, 1 ≤ Fintype.card (ιSeq k) ∧
      Fintype.card (κSeq k) - 1 ≤ Fintype.card (ιSeq k) :=
    (hn_top.eventually (eventually_ge_atTop 1)).mono fun k hn1 ↦
      ⟨hn1, le_trans (Nat.sub_le _ _) (hcard k).le⟩
  exact ⟨hp_top, hev⟩

private lemma isConsistentUnderNull_of_antitone_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {bStat : ℕ → Ω → ℝ} {bf : ℕ → ℕ → ℝ → ℝ}
    {nSeq pSeq : ℕ → ℕ} {b₀ b_lo : ℝ} (hb_lo0 : 0 < b_lo) (hb_lo : b_lo < b₀)
    (hb_lim : TendstoInMeasure P bStat atTop (fun _ ↦ b₀))
    (hbf_pos : ∀ᶠ k in atTop, ∀ {b : ℝ}, 0 < b → 0 ≤ bf (nSeq k) (pSeq k) b)
    (hbf_anti : ∀ᶠ k in atTop, ∀ {b₁ b₂ : ℝ}, 0 < b₁ → b₁ ≤ b₂ →
      bf (nSeq k) (pSeq k) b₂ ≤ bf (nSeq k) (pSeq k) b₁)
    (hlim : Tendsto (fun k ↦ bf (nSeq k) (pSeq k) b_lo) atTop (𝓝 0)) :
    IsConsistentUnderNull P (fun k ω ↦ bf (nSeq k) (pSeq k) (bStat k ω)) := by
  rw [isConsistentUnderNull_iff]
  change TendstoInMeasure P _ atTop (fun _ ↦ (0 : ℝ))
  refine tendstoInMeasure_const_of_tendsto_measureReal (c := (0 : ℝ)) fun ε hε ↦ ?_
  set η : ℝ := b₀ - b_lo
  have hη : 0 < η := by dsimp [η]; linarith only [hb_lo]
  rw [tendstoInMeasure_iff_norm] at hb_lim
  have hprob : Tendsto (fun k ↦ P.real {ω | η ≤ |bStat k ω - b₀|}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero, Real.norm_eq_abs] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hb_lim η hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hbf_pos, hbf_anti, hlim.eventually (Iio_mem_nhds hε)] with k hpos hanti hlo
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  by_contra! hlt
  have hsub := abs_sub_lt_iff.mp hlt
  have hb_ge : b_lo ≤ bStat k ω := by dsimp [η] at hsub; linarith only [hsub.2]
  have hb_pos : 0 < bStat k ω := lt_of_lt_of_le hb_lo0 hb_ge
  have hbf_le : bf (nSeq k) (pSeq k) (bStat k ω) ≤ bf (nSeq k) (pSeq k) b_lo :=
    hanti hb_lo0 hb_ge
  rw [abs_of_nonneg (hpos hb_pos)] at hω
  linarith only [hω, hbf_le, hlo]

private lemma isConsistentUnderAlt_of_antitone_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {bStat : ℕ → Ω → ℝ} {bf : ℕ → ℕ → ℝ → ℝ}
    {nSeq pSeq : ℕ → ℕ} {b₀ b_hi : ℝ} (hb₀ : 0 < b₀) (hb_hi : b₀ < b_hi)
    (hb_lim : TendstoInMeasure P bStat atTop (fun _ ↦ b₀))
    (hbf_anti : ∀ᶠ k in atTop, ∀ {b₁ b₂ : ℝ}, 0 < b₁ → b₁ ≤ b₂ →
      bf (nSeq k) (pSeq k) b₂ ≤ bf (nSeq k) (pSeq k) b₁)
    (hlim : Tendsto (fun k ↦ bf (nSeq k) (pSeq k) b_hi) atTop atTop) :
    IsConsistentUnderAlt P (fun k ω ↦ bf (nSeq k) (pSeq k) (bStat k ω)) := by
  rw [isConsistentUnderAlt_iff]
  refine tendstoInProbToInfty_of_tendsto_measureReal fun M ↦ ?_
  set η : ℝ := min (b₀ / 2) (b_hi - b₀)
  have hη : 0 < η := lt_min (half_pos hb₀) (by linarith only [hb_hi])
  rw [tendstoInMeasure_iff_norm] at hb_lim
  have hprob : Tendsto (fun k ↦ P.real {ω | η ≤ |bStat k ω - b₀|}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero, Real.norm_eq_abs] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hb_lim η hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hbf_anti, hlim.eventually (eventually_gt_atTop M)] with k hanti hhi
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hsub := abs_sub_lt_iff.mp hlt
  have hb_pos : 0 < bStat k ω := by
    linarith only [hsub.2, min_le_left (b₀ / 2) (b_hi - b₀), hb₀]
  have hb_le : bStat k ω ≤ b_hi := by
    linarith only [hsub.1, min_le_right (b₀ / 2) (b_hi - b₀)]
  have hbf_ge : bf (nSeq k) (pSeq k) b_hi ≤ bf (nSeq k) (pSeq k) (bStat k ω) :=
    hanti hb_pos hb_le
  linarith only [hω, hbf_ge, hhi]

private lemma not_isConsistentUnderAlt_of_consistentNull {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {BF : ℕ → Ω → ℝ}
    (h : IsConsistentUnderNull P BF) : ¬ IsConsistentUnderAlt P BF := fun halt ↦
  not_tendstoInMeasure_zero_of_tendstoInProbToInfty ((isConsistentUnderAlt_iff _ _).mp halt)
    ((isConsistentUnderNull_iff _ _).mp h)

private lemma not_isConsistentUnderNull_of_consistentAlt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {BF : ℕ → Ω → ℝ}
    (h : IsConsistentUnderAlt P BF) : ¬ IsConsistentUnderNull P BF := fun hnull ↦
  not_tendstoInMeasure_zero_of_tendstoInProbToInfty ((isConsistentUnderAlt_iff _ _).mp h)
    ((isConsistentUnderNull_iff _ _).mp hnull)

private lemma b₀_pos {r : ℝ} (hr : 1 < r) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    0 < (1 - 1 / r) * (1 + δ)⁻¹ := by
  have hr0 : 0 < r := by linarith only [hr]
  have h1r : 0 < 1 - 1 / r := sub_pos.mpr ((div_lt_one hr0).mpr hr)
  positivity

private lemma b₀_eq {r : ℝ} (hr : 1 < r) (δ : ℝ) :
    (1 - 1 / r) * (1 + δ)⁻¹ = (r - 1) / (r * (1 + δ)) := by
  have hr0 : r ≠ 0 := by linarith only [hr]
  field_simp [hr0]

private lemma b₀_lt_of_lt {r : ℝ} (hr : 1 < r) {δ : ℝ} (hδ0 : 0 ≤ δ) {δ' : ℝ} (hδ' : δ < δ') :
    (r - 1) / (r * (1 + δ')) < (1 - 1 / r) * (1 + δ)⁻¹ := by
  rw [b₀_eq hr]
  have hr0 : 0 < r := by linarith only [hr]
  exact div_lt_div_of_pos_left (by linarith only [hr]) (mul_pos hr0 (by linarith only [hδ0]))
    (by nlinarith only [hr0, hδ'])

private lemma b₀_gt_of_lt {r : ℝ} (hr : 1 < r) {δ δ' : ℝ} (hδ'0 : 0 ≤ δ') (hδ' : δ' < δ) :
    (1 - 1 / r) * (1 + δ)⁻¹ < (r - 1) / (r * (1 + δ')) := by
  rw [b₀_eq hr]
  have hr0 : 0 < r := by linarith only [hr]
  exact div_lt_div_of_pos_left (by linarith only [hr]) (mul_pos hr0 (by linarith only [hδ'0]))
    (by nlinarith only [hr0, hδ'])

end Helpers

/-! ### Section 2: Proportional-Regime $M_p$ Inconsistency and Consistency (Theorem 2 i–v) -/

section ProportionalLinearModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
  [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)]
  (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
  (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
  (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
  (hX : ∀ k, Function.Injective (XSeq k).mulVec)
  (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
  (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
  (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop)
  {r : ℝ} (hr : 1 < r)
  (hnp : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
    ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) atTop (𝓝 r))
  {δ : ℝ} (hδ0 : 0 ≤ δ)
  (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ))
include XSeq βSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ

private lemma proportional_null_transfer (bf : ℕ → ℕ → ℝ → ℝ)
    (hbf_pos : ∀ {n p : ℕ} {b : ℝ}, 1 ≤ n → p ≤ n → 0 < b → 0 ≤ bf n p b)
    (hbf_anti : ∀ {n p : ℕ} {b₁ b₂ : ℝ}, 1 ≤ n → p ≤ n → 0 < b₁ → b₁ ≤ b₂ →
      bf n p b₂ ≤ bf n p b₁)
    {b_lo : ℝ} (hb_lo0 : 0 < b_lo) (hb_lo : b_lo < (1 - 1 / r) * (1 + δ)⁻¹)
    (hlim : Tendsto (fun k ↦ bf (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1) b_lo)
      atTop (𝓝 0)) :
    IsConsistentUnderNull P (fun k ω ↦ bf (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1)
        (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bf (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      ¬ IsConsistentUnderAlt P (fun k ω ↦ bf (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  let _ : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  obtain ⟨_, hdims⟩ := proportional_dim_facts hcard hn_top hr hnp
  have hb_stat := tendstoInMeasure_residualRatioStat_proportional XSeq βSeq σSeq YSeq
    hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
  have hnull := isConsistentUnderNull_of_antitone_tendstoInMeasure
    (nSeq := fun k ↦ Fintype.card (ιSeq k)) (pSeq := fun k ↦ Fintype.card (κSeq k) - 1)
    hb_lo0 hb_lo hb_stat
    (hdims.mono fun k hk _ hb ↦ hbf_pos hk.1 hk.2 hb)
    (hdims.mono fun k hk _ _ hb₁ hb₁₂ ↦ hbf_anti hk.1 hk.2 hb₁ hb₁₂) hlim
  exact ⟨hnull, tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hnull,
    not_isConsistentUnderAlt_of_consistentNull hnull⟩

private lemma proportional_alt_transfer (bf : ℕ → ℕ → ℝ → ℝ)
    (hbf_anti : ∀ {n p : ℕ} {b₁ b₂ : ℝ}, 1 ≤ n → p ≤ n → 0 < b₁ → b₁ ≤ b₂ →
      bf n p b₂ ≤ bf n p b₁)
    {b_hi : ℝ} (hb_hi : (1 - 1 / r) * (1 + δ)⁻¹ < b_hi)
    (hlim : Tendsto (fun k ↦ bf (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1) b_hi)
      atTop atTop) :
    IsConsistentUnderAlt P (fun k ω ↦ bf (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1)
        (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bf (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 ∧
      ¬ IsConsistentUnderNull P (fun k ω ↦ bf (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  let _ : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  obtain ⟨_, hdims⟩ := proportional_dim_facts hcard hn_top hr hnp
  have hb_stat := tendstoInMeasure_residualRatioStat_proportional XSeq βSeq σSeq YSeq
    hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
  have halt := isConsistentUnderAlt_of_antitone_tendstoInMeasure
    (nSeq := fun k ↦ Fintype.card (ιSeq k)) (pSeq := fun k ↦ Fintype.card (κSeq k) - 1)
    (b₀_pos hr hδ0) hb_hi hb_stat
    (hdims.mono fun k hk _ _ hb₁ hb₁₂ ↦ hbf_anti hk.1 hk.2 hb₁ hb₁₂) hlim
  exact ⟨halt, tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty halt,
    not_isConsistentUnderNull_of_consistentAlt halt⟩

/-- **Theorem 2(iv)**: in the proportional regime `n_k / p_k → r > 1`, `bayesFactorFS` is
inconsistent under every alternative `M_p` with `δ_k → δ ≥ 0` (`BF → 0` in measure). -/
theorem theorem2_part_iv_FS_inconsistent :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      ¬ IsConsistentUnderAlt P (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hp_top, _⟩ := proportional_dim_facts hcard hn_top hr hnp
  set c₀ : ℝ := ((1 - 1 / r) * (1 + δ)⁻¹) / 2
  have hc₀ : 0 < c₀ := half_pos (b₀_pos hr hδ0)
  exact proportional_null_transfer XSeq βSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
    bayesFactorFS (fun _ _ hb ↦ (bayesFactorFS_pos hb).le)
    (fun hn _ hb₁ hb₁₂ ↦ bayesFactorFS_anti_b hn hb₁ hb₁₂) hc₀
    (half_lt_self (b₀_pos hr hδ0))
    (tendsto_bayesFactorFS_proportional hp_top hr hc₀ hnp (Eventually.of_forall fun _ ↦ le_rfl))

/-- **Theorem 2(i) (inconsistency region)**: when `0 ≤ δ < boundaryIP r`, `bayesFactorIP → 0`
in measure (`¬ IsConsistentUnderAlt` and `posteriorProbNull → 1`). -/
theorem isConsistentUnderNull_bayesFactorIP_proportional (hδ_lt : δ < boundaryIP r) :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      ¬ IsConsistentUnderAlt P (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hp_top, _⟩ := proportional_dim_facts hcard hn_top hr hnp
  set δ' : ℝ := (δ + boundaryIP r) / 2
  have hr0 : 0 < r := by linarith only [hr]
  have hδ'0 : 0 ≤ δ' := by dsimp [δ']; linarith only [hδ0, boundaryIP_pos hr]
  have hb'0 : 0 < (r - 1) / (r * (1 + δ')) := div_pos (by linarith only [hr])
    (mul_pos hr0 (by linarith only [hδ'0]))
  exact proportional_null_transfer XSeq βSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
    bayesFactorIP (fun hn _ hb ↦ (bayesFactorIP_pos hn hb).le)
    (fun hn _ hb₁ hb₁₂ ↦ bayesFactorIP_anti_b hn hb₁ hb₁₂) hb'0
    (b₀_lt_of_lt hr hδ0 (by dsimp [δ']; linarith only [hδ_lt]))
    (tendsto_bayesFactorIP_proportional_zero hp_top hr hδ'0
      (by dsimp [δ']; linarith only [hδ_lt]) hnp tendsto_const_nhds)

/-- **Theorem 2(i) (consistency region)**: when `boundaryIP r < δ`, `bayesFactorIP` is
consistent under `M_p` (`IsConsistentUnderAlt` and `posteriorProbNull → 0`). -/
theorem isConsistentUnderAlt_bayesFactorIP_proportional (hδ_gt : boundaryIP r < δ) :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 ∧
      ¬ IsConsistentUnderNull P (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hp_top, _⟩ := proportional_dim_facts hcard hn_top hr hnp
  set δ' : ℝ := (boundaryIP r + δ) / 2
  have hδ'0 : 0 ≤ δ' := by dsimp [δ']; linarith only [hδ0, boundaryIP_pos hr]
  exact proportional_alt_transfer XSeq βSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
    bayesFactorIP (fun hn _ hb₁ hb₁₂ ↦ bayesFactorIP_anti_b hn hb₁ hb₁₂)
    (b₀_gt_of_lt hr hδ'0 (by dsimp [δ']; linarith only [hδ_gt]))
    (tendsto_bayesFactorIP_proportional_atTop hp_top hr (by dsimp [δ']; linarith only [hδ_gt])
      hnp tendsto_const_nhds)

/-- **Theorem 2(ii) (inconsistency region)**: when `0 ≤ δ < boundaryIPH r`, `bayesFactorIPH → 0`
in measure (`¬ IsConsistentUnderAlt` and `posteriorProbNull → 1`). -/
theorem isConsistentUnderNull_bayesFactorIPH_proportional (hδ_lt : δ < boundaryIPH r) :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      ¬ IsConsistentUnderAlt P (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hp_top, _⟩ := proportional_dim_facts hcard hn_top hr hnp
  set δ' : ℝ := (δ + boundaryIPH r) / 2
  have hr0 : 0 < r := by linarith only [hr]
  have hδ'0 : 0 ≤ δ' := by dsimp [δ']; linarith only [hδ0, boundaryIPH_pos hr]
  have hb'0 : 0 < (r - 1) / (r * (1 + δ')) := div_pos (by linarith only [hr])
    (mul_pos hr0 (by linarith only [hδ'0]))
  exact proportional_null_transfer XSeq βSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
    bayesFactorIPH (fun _ _ hb ↦ (bayesFactorIPH_pos hb).le)
    (fun hn _ hb₁ hb₁₂ ↦ bayesFactorIPH_anti_b hn hb₁ hb₁₂) hb'0
    (b₀_lt_of_lt hr hδ0 (by dsimp [δ']; linarith only [hδ_lt]))
    (tendsto_bayesFactorIPH_proportional_zero hp_top hr hδ'0
      (by dsimp [δ']; linarith only [hδ_lt]) hnp tendsto_const_nhds)

/-- **Theorem 2(ii) (consistency region)**: when `boundaryIPH r < δ`, `bayesFactorIPH` is
consistent under `M_p` (`IsConsistentUnderAlt` and `posteriorProbNull → 0`). -/
theorem isConsistentUnderAlt_bayesFactorIPH_proportional (hδ_gt : boundaryIPH r < δ) :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 ∧
      ¬ IsConsistentUnderNull P (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hp_top, _⟩ := proportional_dim_facts hcard hn_top hr hnp
  set δ' : ℝ := (boundaryIPH r + δ) / 2
  have hδ'0 : 0 ≤ δ' := by dsimp [δ']; linarith only [hδ0, boundaryIPH_pos hr]
  exact proportional_alt_transfer XSeq βSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
    bayesFactorIPH (fun hn _ hb₁ hb₁₂ ↦ bayesFactorIPH_anti_b hn hb₁ hb₁₂)
    (b₀_gt_of_lt hr hδ'0 (by dsimp [δ']; linarith only [hδ_gt]))
    (tendsto_bayesFactorIPH_proportional_atTop hp_top hr (by dsimp [δ']; linarith only [hδ_gt])
      hnp tendsto_const_nhds)

/-- **Theorem 2(iii) (exact inconsistency region `trueBoundaryZS`)**: when
`0 ≤ δ < trueBoundaryZS r`, `bayesFactorZS → 0` in measure (`¬ IsConsistentUnderAlt` and
`posteriorProbNull → 1`). -/
theorem isConsistentUnderNull_bayesFactorZS_proportional (hδ_lt : δ < trueBoundaryZS r) :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      ¬ IsConsistentUnderAlt P (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hp_top, _⟩ := proportional_dim_facts hcard hn_top hr hnp
  set δ' : ℝ := (δ + trueBoundaryZS r) / 2
  have hr0 : 0 < r := by linarith only [hr]
  have hδ'0 : 0 ≤ δ' := by dsimp [δ']; linarith only [hδ0, trueBoundaryZS_pos hr]
  have hb'0 : 0 < (r - 1) / (r * (1 + δ')) := div_pos (by linarith only [hr])
    (mul_pos hr0 (by linarith only [hδ'0]))
  exact proportional_null_transfer XSeq βSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
    bayesFactorZS (fun hn _ hb ↦ (bayesFactorZS_pos hn hb).le)
    (fun hn _ hb₁ hb₁₂ ↦ bayesFactorZS_anti_b hn hb₁ hb₁₂) hb'0
    (b₀_lt_of_lt hr hδ0 (by dsimp [δ']; linarith only [hδ_lt]))
    (tendsto_bayesFactorZS_proportional_zero hp_top hr hδ'0
      (by dsimp [δ']; linarith only [hδ_lt]) hnp tendsto_const_nhds)

/-- **Theorem 2(iii) (exact consistency region `trueBoundaryZS`)**: when
`trueBoundaryZS r < δ`, `bayesFactorZS` is consistent under `M_p` (`IsConsistentUnderAlt` and
`posteriorProbNull → 0`). -/
theorem isConsistentUnderAlt_bayesFactorZS_proportional (hδ_gt : trueBoundaryZS r < δ) :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 ∧
      ¬ IsConsistentUnderNull P (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hp_top, _⟩ := proportional_dim_facts hcard hn_top hr hnp
  set δ' : ℝ := (trueBoundaryZS r + δ) / 2
  have hδ'0 : 0 ≤ δ' := by dsimp [δ']; linarith only [hδ0, trueBoundaryZS_pos hr]
  exact proportional_alt_transfer XSeq βSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
    bayesFactorZS (fun hn _ hb₁ hb₁₂ ↦ bayesFactorZS_anti_b hn hb₁ hb₁₂)
    (b₀_gt_of_lt hr hδ'0 (by dsimp [δ']; linarith only [hδ_gt]))
    (tendsto_bayesFactorZS_proportional_atTop hp_top hr (by dsimp [δ']; linarith only [hδ_gt])
      hnp tendsto_const_nhds)

/-- **Theorem 2(v) (exact inconsistency region `trueBoundaryBayarri`)**: when
`0 ≤ δ < trueBoundaryBayarri r`, `bayesFactorBayarri → 0` in measure (`¬ IsConsistentUnderAlt`
and `posteriorProbNull → 1`). -/
theorem isConsistentUnderNull_bayesFactorBayarri_proportional
    (hδ_lt : δ < trueBoundaryBayarri r) :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      ¬ IsConsistentUnderAlt P (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hp_top, _⟩ := proportional_dim_facts hcard hn_top hr hnp
  set δ' : ℝ := (δ + trueBoundaryBayarri r) / 2
  have hr0 : 0 < r := by linarith only [hr]
  have hδ'0 : 0 ≤ δ' := by dsimp [δ']; linarith only [hδ0, trueBoundaryBayarri_pos hr]
  have hb'0 : 0 < (r - 1) / (r * (1 + δ')) := div_pos (by linarith only [hr])
    (mul_pos hr0 (by linarith only [hδ'0]))
  exact proportional_null_transfer XSeq βSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
    bayesFactorBayarri (fun hn hpn hb ↦ (bayesFactorBayarri_pos hn hpn hb).le)
    (fun hn hpn hb₁ hb₁₂ ↦ bayesFactorBayarri_anti_b hn hpn hb₁ hb₁₂) hb'0
    (b₀_lt_of_lt hr hδ0 (by dsimp [δ']; linarith only [hδ_lt]))
    (tendsto_bayesFactorBayarri_proportional_zero hp_top hr hδ'0
      (by dsimp [δ']; linarith only [hδ_lt]) hnp tendsto_const_nhds)

/-- **Theorem 2(v) (exact consistency region `trueBoundaryBayarri`)**: when
`trueBoundaryBayarri r < δ`, `bayesFactorBayarri` is consistent under `M_p`
(`IsConsistentUnderAlt` and `posteriorProbNull → 0`). -/
theorem isConsistentUnderAlt_bayesFactorBayarri_proportional
    (hδ_gt : trueBoundaryBayarri r < δ) :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 ∧
      ¬ IsConsistentUnderNull P (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hp_top, _⟩ := proportional_dim_facts hcard hn_top hr hnp
  set δ' : ℝ := (trueBoundaryBayarri r + δ) / 2
  have hδ'0 : 0 ≤ δ' := by dsimp [δ']; linarith only [hδ0, trueBoundaryBayarri_pos hr]
  exact proportional_alt_transfer XSeq βSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp hδ0 hδ
    bayesFactorBayarri (fun hn hpn hb₁ hb₁₂ ↦ bayesFactorBayarri_anti_b hn hpn hb₁ hb₁₂)
    (b₀_gt_of_lt hr hδ'0 (by dsimp [δ']; linarith only [hδ_gt]))
    (tendsto_bayesFactorBayarri_proportional_atTop hp_top hr
      (by dsimp [δ']; linarith only [hδ_gt]) hnp tendsto_const_nhds)

end ProportionalLinearModel

/-! ### Section 3: Proportional Null-Model Consistency ($M_0$) and Bundled Theorem 2 -/

section ProportionalNullAndBundle

section ProportionalNullModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
  [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)]
  (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (αSeq σSeq : ℕ → ℝ)
  (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
  (hY : ∀ k, HasLaw (YSeq k) (nullModelLaw (ιSeq k) (αSeq k) (σSeq k)) P)
  (hX : ∀ k, Function.Injective (XSeq k).mulVec)
  (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
  (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
  (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop)
  {r : ℝ} (hr : 1 < r)
  (hnp : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
    ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) atTop (𝓝 r))
include XSeq αSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp

/-- Under `M_0` in the proportional regime `n_k / p_k → r > 1`, `bayesFactorFS`,
`bayesFactorIPH`, `bayesFactorIP`, `bayesFactorBayarri`, and `bayesFactorZS` are all consistent
(`BF → 0` in measure). -/
theorem isConsistentUnderNull_proportional_nullModel :
    IsConsistentUnderNull P (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderNull P (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderNull P (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderNull P (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderNull P (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  choose βSeq hβ using fun k ↦
    exists_beta_nullModelLaw_eq_linearModelLaw (hX k) (h1 k) (αSeq k) (σSeq k)
  have hY' := fun k ↦ (hβ k).1 ▸ hY k
  have hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k))
      atTop (𝓝 0) := by simp only [fun k ↦ (hβ k).2.2]; exact tendsto_const_nhds
  exact ⟨(theorem2_part_iv_FS_inconsistent XSeq βSeq σSeq YSeq hY' hX h1 hσ hcard hn_top hr hnp
      le_rfl hδ).1,
    (isConsistentUnderNull_bayesFactorIPH_proportional XSeq βSeq σSeq YSeq hY' hX h1 hσ hcard
      hn_top hr hnp le_rfl hδ (boundaryIPH_pos hr)).1,
    (isConsistentUnderNull_bayesFactorIP_proportional XSeq βSeq σSeq YSeq hY' hX h1 hσ hcard
      hn_top hr hnp le_rfl hδ (boundaryIP_pos hr)).1,
    (isConsistentUnderNull_bayesFactorBayarri_proportional XSeq βSeq σSeq YSeq hY' hX h1 hσ hcard
      hn_top hr hnp le_rfl hδ (trueBoundaryBayarri_pos hr)).1,
    (isConsistentUnderNull_bayesFactorZS_proportional XSeq βSeq σSeq YSeq hY' hX h1 hσ hcard
      hn_top hr hnp le_rfl hδ (trueBoundaryZS_pos hr)).1⟩

/-- Under `M_0` in the proportional regime `n_k / p_k → r > 1`, the null posterior probabilities
for `FS`, `IPH`, `IP`, `Bayarri`, and `ZS` all converge in probability to `1`. -/
theorem tendstoInMeasure_posteriorProbNull_proportional_null :
    TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 1 := by
  obtain ⟨hFS, hIPH, hIP, hB, hZS⟩ := isConsistentUnderNull_proportional_nullModel
    XSeq αSeq σSeq YSeq hY hX h1 hσ hcard hn_top hr hnp
  exact ⟨tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hFS,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hIPH,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hIP,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hB,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hZS⟩

end ProportionalNullModel

/-- **Theorem 2 (`\label{asymptoticb1}`, parts i–v)**: under proportional growth
`n_k / p_k → r > 1` (`n_k → ∞`) and `δ_k → δ ≥ 0`, all five Bayes factors (`IP`, `IPH`, `ZS`,
`FS`, `Bayarri`) are consistent under `M_0`, while under `M_p`:
- `FS` is always inconsistent (`BF → 0` in `[P_{M_p}]`);
- `IP`, `IPH`, `ZS` (true boundary `trueBoundaryZS`), and `Bayarri` (true boundary
  `trueBoundaryBayarri`) are consistent when `boundary r < δ` and inconsistent (`BF → 0` in
  `[P_{M_p}]`) when `(r, δ)` lies in the respective strict inconsistency set. -/
theorem theorem2_asymptoticb1 {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω₀} {P₁ : Measure Ω₁}
    {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
    [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)]
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (αSeq σ₀Seq : ℕ → ℝ)
    (Y₀Seq : ∀ k, Ω₀ → EuclideanSpace ℝ (ιSeq k))
    (hY₀ : ∀ k, HasLaw (Y₀Seq k) (nullModelLaw (ιSeq k) (αSeq k) (σ₀Seq k)) P₀)
    (βSeq : ∀ k, κSeq k → ℝ) (σ₁Seq : ℕ → ℝ) (Y₁Seq : ∀ k, Ω₁ → EuclideanSpace ℝ (ιSeq k))
    (hY₁ : ∀ k, HasLaw (Y₁Seq k) (linearModelLaw (XSeq k) (βSeq k) (σ₁Seq k)) P₁)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k))
    (hσ₀ : ∀ k, 0 < σ₀Seq k) (hσ₁ : ∀ k, 0 < σ₁Seq k)
    (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop)
    {r : ℝ} (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) atTop (𝓝 r))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σ₁Seq k)) atTop (𝓝 δ)) :
    (IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₀Seq k ω))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₀Seq k ω))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₀Seq k ω))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₀Seq k ω))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₀Seq k ω)))) ∧
    (IsConsistentUnderNull P₁ (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω))) ∧
      ¬ IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) ∧
    ((r, δ) ∈ inconsistencySetIP →
      IsConsistentUnderNull P₁ (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω))) ∧
      ¬ IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) ∧
    (boundaryIP r < δ →
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) ∧
    ((r, δ) ∈ inconsistencySetIPH →
      IsConsistentUnderNull P₁ (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω))) ∧
      ¬ IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) ∧
    (boundaryIPH r < δ →
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) ∧
    ((r, δ) ∈ trueInconsistencySetZS →
      IsConsistentUnderNull P₁ (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω))) ∧
      ¬ IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) ∧
    (trueBoundaryZS r < δ →
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) ∧
    ((r, δ) ∈ trueInconsistencySetBayarri →
      IsConsistentUnderNull P₁ (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω))) ∧
      ¬ IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) ∧
    (trueBoundaryBayarri r < δ →
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) := by
  have hM₀ := isConsistentUnderNull_proportional_nullModel
    XSeq αSeq σ₀Seq Y₀Seq hY₀ hX h1 hσ₀ hcard hn_top hr hnp
  have hFS := theorem2_part_iv_FS_inconsistent
    XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hcard hn_top hr hnp hδ0 hδ
  refine ⟨hM₀, ⟨hFS.1, hFS.2.2⟩,
    (fun h ↦ by
      have h' := isConsistentUnderNull_bayesFactorIP_proportional
        XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hcard hn_top hr hnp hδ0 hδ
        ((mem_inconsistencySetIP_iff _).mp h).2.2
      exact ⟨h'.1, h'.2.2⟩),
    fun h ↦ (isConsistentUnderAlt_bayesFactorIP_proportional
        XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hcard hn_top hr hnp hδ0 hδ h).1,
    (fun h ↦ by
      have h' := isConsistentUnderNull_bayesFactorIPH_proportional
        XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hcard hn_top hr hnp hδ0 hδ
        ((mem_inconsistencySetIPH_iff _).mp h).2.2
      exact ⟨h'.1, h'.2.2⟩),
    fun h ↦ (isConsistentUnderAlt_bayesFactorIPH_proportional
        XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hcard hn_top hr hnp hδ0 hδ h).1,
    (fun h ↦ by
      have h' := isConsistentUnderNull_bayesFactorZS_proportional
        XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hcard hn_top hr hnp hδ0 hδ
        ((mem_trueInconsistencySetZS_iff _).mp h).2.2
      exact ⟨h'.1, h'.2.2⟩),
    fun h ↦ (isConsistentUnderAlt_bayesFactorZS_proportional
        XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hcard hn_top hr hnp hδ0 hδ h).1,
    (fun h ↦ by
      have h' := isConsistentUnderNull_bayesFactorBayarri_proportional
        XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hcard hn_top hr hnp hδ0 hδ
        ((mem_trueInconsistencySetBayarri_iff _).mp h).2.2
      exact ⟨h'.1, h'.2.2⟩),
    fun h ↦ (isConsistentUnderAlt_bayesFactorBayarri_proportional
        XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hcard hn_top hr hnp hδ0 hδ h).1⟩

end ProportionalNullAndBundle

/-! ### Section 4: Discrepancies 4 & 5, Boundary Drift, and Non-Vacuity Witness -/

section CanonicalCounterexamples

private lemma noncentralityPseudoDistance_canonical_sqrt {n p : ℕ} (hp : 1 ≤ p)
    (hpn : p + 1 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    noncentralityPseudoDistance (canonicalDesignMatrix n p)
      (canonicalBeta p (Real.sqrt (δ * (n : ℝ) ^ 2 / ((n : ℝ) - 1)))) 1 = δ := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have harg : 0 ≤ δ * (n : ℝ) ^ 2 / ((n : ℝ) - 1) :=
    div_nonneg (mul_nonneg hδ0 (sq_nonneg _)) (by linarith only [hn2])
  rw [noncentralityPseudoDistance_canonicalDesignMatrix_canonicalBeta hp hpn,
    Real.sq_sqrt harg, one_pow, mul_one]
  have hn0 : (n : ℝ) ≠ 0 := by linarith only [hn2]
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith only [hn2]
  field_simp [hn0, hnm1]

private lemma canonical_proportional_setup (rNat : ℕ) (hr2 : 2 ≤ rNat) (δ : ℝ) (hδ0 : 0 ≤ δ) :
    let nSeq : ℕ → ℕ := fun k ↦ rNat * (k + 2)
    let pSeq : ℕ → ℕ := fun k ↦ k + 2
    let XSeq : ∀ k, Matrix (Fin (nSeq k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (nSeq k) (pSeq k)
    let βSeq : ∀ k, Fin (pSeq k + 1) → ℝ := fun k ↦
      canonicalBeta (pSeq k) (Real.sqrt (δ * (nSeq k : ℝ) ^ 2 / ((nSeq k : ℝ) - 1)))
    (∀ k, Function.Injective (XSeq k).mulVec) ∧
      (∀ k, onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k)) ∧
      (∀ k, Fintype.card (Fin (pSeq k + 1)) < Fintype.card (Fin (nSeq k))) ∧
      Tendsto (fun k ↦ Fintype.card (Fin (nSeq k))) atTop atTop ∧
      Tendsto (fun k ↦ (Fintype.card (Fin (nSeq k)) : ℝ) /
        ((Fintype.card (Fin (pSeq k + 1)) - 1 : ℕ) : ℝ)) atTop (𝓝 (rNat : ℝ)) ∧
      Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) 1) atTop (𝓝 δ) := by
  intro nSeq pSeq XSeq βSeq
  have hn_top : Tendsto (fun k ↦ Fintype.card (Fin (nSeq k))) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by simp only [Fintype.card_fin, nSeq]; nlinarith)
      (tendsto_add_atTop_nat 2)
  have hnp : Tendsto (fun k ↦ (Fintype.card (Fin (nSeq k)) : ℝ) /
      ((Fintype.card (Fin (pSeq k + 1)) - 1 : ℕ) : ℝ)) atTop (𝓝 (rNat : ℝ)) := by
    have heq : ∀ k, (Fintype.card (Fin (nSeq k)) : ℝ) /
        ((Fintype.card (Fin (pSeq k + 1)) - 1 : ℕ) : ℝ) = (rNat : ℝ) := fun k ↦ by
      simp only [Fintype.card_fin, Nat.add_sub_cancel, nSeq, pSeq]
      push_cast; field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]
    simp_rw [heq]; exact tendsto_const_nhds
  have hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) 1)
      atTop (𝓝 δ) := by
    have heq : ∀ k, noncentralityPseudoDistance (XSeq k) (βSeq k) 1 = δ := fun k ↦
      noncentralityPseudoDistance_canonical_sqrt (by dsimp [pSeq]; omega)
        (by dsimp [nSeq, pSeq]; nlinarith) hδ0
    simp_rw [heq]; exact tendsto_const_nhds
  exact ⟨fun k ↦ injective_mulVec_canonicalDesignMatrix (by dsimp [nSeq, pSeq]; nlinarith),
    fun k ↦ onesVec_mem_designSubspace_canonicalDesignMatrix _ _,
    fun k ↦ by simp only [Fintype.card_fin, nSeq, pSeq]; nlinarith, hn_top, hnp, hδ⟩

/-- **Discrepancy 4 counterexample (`ZS`)**: genuine-carrier witnesses separating
`paperInconsistencySetZS` from the true proportional behavior of `bayesFactorZS`:
- at `(2, 3/2) ∈ paperInconsistencySetZS`, `bayesFactorZS → +∞` (`IsConsistentUnderAlt`,
  `posteriorProbNull → 0`);
- at `(5, 54/100) ∉ paperInconsistencySetZS`, `bayesFactorZS → 0` (`IsConsistentUnderNull`,
  `¬ IsConsistentUnderAlt`, `posteriorProbNull → 1`). -/
theorem discrepancy4_zs_proportional_counterexample :
    let n₂ : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let pSeq : ℕ → ℕ := fun k ↦ k + 2
    let X₂ : ∀ k, Matrix (Fin (n₂ k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (n₂ k) (pSeq k)
    let β₂ : ∀ k, Fin (pSeq k + 1) → ℝ := fun k ↦
      canonicalBeta (pSeq k) (Real.sqrt ((3 / 2 : ℝ) * (n₂ k : ℝ) ^ 2 / ((n₂ k : ℝ) - 1)))
    let P₂ := seqMeasure n₂ X₂ β₂ (fun _ ↦ 1)
    let n₅ : ℕ → ℕ := fun k ↦ 5 * (k + 2)
    let X₅ : ∀ k, Matrix (Fin (n₅ k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (n₅ k) (pSeq k)
    let β₅ : ∀ k, Fin (pSeq k + 1) → ℝ := fun k ↦
      canonicalBeta (pSeq k) (Real.sqrt ((54 / 100 : ℝ) * (n₅ k : ℝ) ^ 2 / ((n₅ k : ℝ) - 1)))
    let P₅ := seqMeasure n₅ X₅ β₅ (fun _ ↦ 1)
    (2, 3 / 2) ∈ paperInconsistencySetZS ∧
      IsConsistentUnderAlt P₂ (fun k ω ↦ bayesFactorZS (n₂ k) (pSeq k)
        (residualRatioStat (X₂ k) (ω k))) ∧
      TendstoInMeasure P₂ (fun k ω ↦ posteriorProbNull (bayesFactorZS (n₂ k) (pSeq k)
        (residualRatioStat (X₂ k) (ω k)))) atTop 0 ∧
      ¬ IsConsistentUnderNull P₂ (fun k ω ↦ bayesFactorZS (n₂ k) (pSeq k)
        (residualRatioStat (X₂ k) (ω k))) ∧
    (5, 54 / 100) ∉ paperInconsistencySetZS ∧
      IsConsistentUnderNull P₅ (fun k ω ↦ bayesFactorZS (n₅ k) (pSeq k)
        (residualRatioStat (X₅ k) (ω k))) ∧
      TendstoInMeasure P₅ (fun k ω ↦ posteriorProbNull (bayesFactorZS (n₅ k) (pSeq k)
        (residualRatioStat (X₅ k) (ω k)))) atTop 1 ∧
      ¬ IsConsistentUnderAlt P₅ (fun k ω ↦ bayesFactorZS (n₅ k) (pSeq k)
        (residualRatioStat (X₅ k) (ω k))) := by
  intro n₂ pSeq X₂ β₂ P₂ n₅ X₅ β₅ P₅
  obtain ⟨hX₂, h1₂, hcard₂, hn₂, hnp₂, hδ₂⟩ :=
    canonical_proportional_setup 2 (by omega) (3 / 2) (by norm_num)
  obtain ⟨hX₅, h1₅, hcard₅, hn₅, hnp₅, hδ₅⟩ :=
    canonical_proportional_setup 5 (by omega) (54 / 100) (by norm_num)
  have h2 := isConsistentUnderAlt_bayesFactorZS_proportional X₂ β₂ (fun _ ↦ 1)
    (fun k (ω : (j : ℕ) → EuclideanSpace ℝ (Fin (n₂ j))) ↦ ω k)
    (hasLaw_eval_seqMeasure n₂ X₂ β₂ (fun _ ↦ 1)) hX₂ h1₂ (fun _ ↦ one_pos)
    hcard₂ hn₂ (by norm_num : (1 : ℝ) < (2 : ℕ)) hnp₂ (by norm_num) hδ₂
    trueBoundaryZS_two_lt_three_halves
  have h5 := isConsistentUnderNull_bayesFactorZS_proportional X₅ β₅ (fun _ ↦ 1)
    (fun k (ω : (j : ℕ) → EuclideanSpace ℝ (Fin (n₅ j))) ↦ ω k)
    (hasLaw_eval_seqMeasure n₅ X₅ β₅ (fun _ ↦ 1)) hX₅ h1₅ (fun _ ↦ one_pos)
    hcard₅ hn₅ (by norm_num : (1 : ℝ) < (5 : ℕ)) hnp₅ (by norm_num) hδ₅
    fifty_four_div_hundred_lt_trueBoundaryZS_five
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at h2 h5
  exact ⟨paperInconsistencySetZS_sep_two.1, h2.1, h2.2.1, h2.2.2,
    paperInconsistencySetZS_sep_five.1, h5.1, h5.2.1, h5.2.2⟩

/-- **Discrepancy 5 counterexample (`Bayarri`)**: genuine-carrier witnesses separating
`paperInconsistencySetBayarri` from the true proportional behavior of `bayesFactorBayarri`:
- at `(2, 1) ∈ paperInconsistencySetBayarri`, `bayesFactorBayarri → +∞`
  (`IsConsistentUnderAlt`, `posteriorProbNull → 0`);
- at `(5, 18/100) ∉ paperInconsistencySetBayarri`, `bayesFactorBayarri → 0`
  (`IsConsistentUnderNull`, `¬ IsConsistentUnderAlt`, `posteriorProbNull → 1`). -/
theorem discrepancy5_bayarri_proportional_counterexample :
    let n₂ : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let pSeq : ℕ → ℕ := fun k ↦ k + 2
    let X₂ : ∀ k, Matrix (Fin (n₂ k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (n₂ k) (pSeq k)
    let β₂ : ∀ k, Fin (pSeq k + 1) → ℝ := fun k ↦
      canonicalBeta (pSeq k) (Real.sqrt ((1 : ℝ) * (n₂ k : ℝ) ^ 2 / ((n₂ k : ℝ) - 1)))
    let P₂ := seqMeasure n₂ X₂ β₂ (fun _ ↦ 1)
    let n₅ : ℕ → ℕ := fun k ↦ 5 * (k + 2)
    let X₅ : ∀ k, Matrix (Fin (n₅ k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (n₅ k) (pSeq k)
    let β₅ : ∀ k, Fin (pSeq k + 1) → ℝ := fun k ↦
      canonicalBeta (pSeq k) (Real.sqrt ((18 / 100 : ℝ) * (n₅ k : ℝ) ^ 2 / ((n₅ k : ℝ) - 1)))
    let P₅ := seqMeasure n₅ X₅ β₅ (fun _ ↦ 1)
    (2, 1) ∈ paperInconsistencySetBayarri ∧
      IsConsistentUnderAlt P₂ (fun k ω ↦ bayesFactorBayarri (n₂ k) (pSeq k)
        (residualRatioStat (X₂ k) (ω k))) ∧
      TendstoInMeasure P₂ (fun k ω ↦ posteriorProbNull (bayesFactorBayarri (n₂ k) (pSeq k)
        (residualRatioStat (X₂ k) (ω k)))) atTop 0 ∧
      ¬ IsConsistentUnderNull P₂ (fun k ω ↦ bayesFactorBayarri (n₂ k) (pSeq k)
        (residualRatioStat (X₂ k) (ω k))) ∧
    (5, 18 / 100) ∉ paperInconsistencySetBayarri ∧
      IsConsistentUnderNull P₅ (fun k ω ↦ bayesFactorBayarri (n₅ k) (pSeq k)
        (residualRatioStat (X₅ k) (ω k))) ∧
      TendstoInMeasure P₅ (fun k ω ↦ posteriorProbNull (bayesFactorBayarri (n₅ k) (pSeq k)
        (residualRatioStat (X₅ k) (ω k)))) atTop 1 ∧
      ¬ IsConsistentUnderAlt P₅ (fun k ω ↦ bayesFactorBayarri (n₅ k) (pSeq k)
        (residualRatioStat (X₅ k) (ω k))) := by
  intro n₂ pSeq X₂ β₂ P₂ n₅ X₅ β₅ P₅
  obtain ⟨hX₂, h1₂, hcard₂, hn₂, hnp₂, hδ₂⟩ :=
    canonical_proportional_setup 2 (by omega) 1 zero_le_one
  obtain ⟨hX₅, h1₅, hcard₅, hn₅, hnp₅, hδ₅⟩ :=
    canonical_proportional_setup 5 (by omega) (18 / 100) (by norm_num)
  have h2 := isConsistentUnderAlt_bayesFactorBayarri_proportional X₂ β₂ (fun _ ↦ 1)
    (fun k (ω : (j : ℕ) → EuclideanSpace ℝ (Fin (n₂ j))) ↦ ω k)
    (hasLaw_eval_seqMeasure n₂ X₂ β₂ (fun _ ↦ 1)) hX₂ h1₂ (fun _ ↦ one_pos)
    hcard₂ hn₂ (by norm_num : (1 : ℝ) < (2 : ℕ)) hnp₂ zero_le_one hδ₂
    trueBoundaryBayarri_two_lt_one
  have h5 := isConsistentUnderNull_bayesFactorBayarri_proportional X₅ β₅ (fun _ ↦ 1)
    (fun k (ω : (j : ℕ) → EuclideanSpace ℝ (Fin (n₅ j))) ↦ ω k)
    (hasLaw_eval_seqMeasure n₅ X₅ β₅ (fun _ ↦ 1)) hX₅ h1₅ (fun _ ↦ one_pos)
    hcard₅ hn₅ (by norm_num : (1 : ℝ) < (5 : ℕ)) hnp₅ (by norm_num) hδ₅
    eighteen_div_hundred_lt_trueBoundaryBayarri_five
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at h2 h5
  exact ⟨paperInconsistencySetBayarri_sep_two.1, h2.1, h2.2.1, h2.2.2,
    paperInconsistencySetBayarri_sep_five.1, h5.1, h5.2.1, h5.2.2⟩

private lemma tendsto_rpow_neg_quarter (pSeq : ℕ → ℕ)
    (hp_top : Tendsto pSeq atTop atTop) :
    Tendsto (fun k ↦ (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) :=
  ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop.comp hp_top)).congr fun k ↦ by simp [neg_div]

private lemma tendsto_prob_abs_residualRatioStat_drift (pSeq : ℕ → ℕ)
    (hp4 : ∀ k, 4 ≤ pSeq k) (hp_top : Tendsto pSeq atTop atTop)
    {δSeq : ℕ → ℝ} (hδ0 : ∀ k, 0 ≤ δSeq k) (hδ2 : ∀ k, δSeq k ≤ 2)
    {cε : ℝ} (hcε0 : 0 < cε) (hcε1 : cε ≤ 1 / 2) :
    let nSeq : ℕ → ℕ := fun k ↦ 2 * pSeq k
    let XSeq : ∀ k, Matrix (Fin (nSeq k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (nSeq k) (pSeq k)
    let βSeq : ∀ k, Fin (pSeq k + 1) → ℝ := fun k ↦
      canonicalBeta (pSeq k) (Real.sqrt (δSeq k * (nSeq k : ℝ) ^ 2 / ((nSeq k : ℝ) - 1)))
    let P := seqMeasure nSeq XSeq βSeq (fun _ ↦ 1)
    Tendsto (fun k ↦ P.real {ω | cε * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) ≤
      |residualRatioStat (XSeq k) (ω k) - (2 * (1 + δSeq k))⁻¹|}) atTop (𝓝 0) := by
  intro nSeq XSeq βSeq P
  set a₁ : ℝ := cε ^ 2 / 96
  set a₂ : ℝ := cε ^ 2 / 192
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  have hp_half : Tendsto (fun k ↦ (pSeq k : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp hp_top)
  have hexp1 : Tendsto (fun k ↦ 2 * Real.exp (-((pSeq k : ℝ) ^ (1 / 2 : ℝ)) * (a₁ / 2) / 1))
      atTop (𝓝 0) := tendsto_two_mul_exp_neg hp_half (half_pos ha₁) one_pos
  have hexp2 : Tendsto (fun k ↦ 2 * Real.exp (-((pSeq k : ℝ) ^ (1 / 2 : ℝ)) * a₁ / 1))
      atTop (𝓝 0) := tendsto_two_mul_exp_neg hp_half ha₁ one_pos
  have hexp3 : Tendsto (fun k ↦ 2 * Real.exp (-((pSeq k : ℝ) ^ (1 / 2 : ℝ)) * a₂ / 1))
      atTop (𝓝 0) := tendsto_two_mul_exp_neg hp_half ha₂ one_pos
  have hsum : Tendsto (fun k ↦
      2 * Real.exp (-((pSeq k : ℝ) ^ (1 / 2 : ℝ)) * (a₁ / 2) / 1) +
      2 * Real.exp (-((pSeq k : ℝ) ^ (1 / 2 : ℝ)) * a₁ / 1) +
      2 * Real.exp (-((pSeq k : ℝ) ^ (1 / 2 : ℝ)) * a₂ / 1)) atTop (𝓝 0) := by
    simpa only [add_zero] using (hexp1.add hexp2).add hexp3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hp34 : Tendsto (fun k ↦ (pSeq k : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (tendsto_natCast_atTop_atTop.comp hp_top)
  filter_upwards [hp34.eventually (eventually_ge_atTop (2 / cε))] with k hpk34
  have hpk : 4 ≤ pSeq k := hp4 k
  have : Nonempty (Fin (nSeq k)) := ⟨⟨0, by dsimp [nSeq]; omega⟩⟩
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < cε * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) :=
    mul_pos hcε0 (Real.rpow_pos_of_pos hp_pos _)
  have hpr_le1 : (pSeq k : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ pSeq k))
      (by norm_num)
  have hε_le : cε * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 / 2 :=
    (mul_le_of_le_one_right hcε0.le hpr_le1).trans hcε1
  have hnε : 4 / (cε * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) ≤ (Fintype.card (Fin (nSeq k)) : ℝ) := by
    have hsplit : (pSeq k : ℝ) ^ (3 / 4 : ℝ) =
        (pSeq k : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := by
      conv_rhs => lhs; rw [← Real.rpow_one (pSeq k : ℝ)]
      rw [← Real.rpow_add hp_pos]; norm_num
    simp only [Fintype.card_fin, nSeq]
    rw [div_le_iff₀ hε_pos]; push_cast
    calc (4 : ℝ) ≤ 2 * (cε * (pSeq k : ℝ) ^ (3 / 4 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hpk34 hcε0.le
          rw [mul_div_cancel₀ _ hcε0.ne'] at this; linarith only [this]
      _ = 2 * (pSeq k : ℝ) * (cε * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) := by rw [hsplit]; ring
  have hbd := measureReal_abs_residualRatioStat_sub_le
    (hasLaw_eval_seqMeasure nSeq XSeq βSeq (fun _ ↦ 1) k)
    (injective_mulVec_canonicalDesignMatrix (by dsimp [nSeq]; omega))
    (onesVec_mem_designSubspace_canonicalDesignMatrix _ _) one_ne_zero
    (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin, nSeq]; omega)
    hε_pos hε_le hnε
  have hδk : noncentralityPseudoDistance (XSeq k) (βSeq k) 1 = δSeq k :=
    noncentralityPseudoDistance_canonical_sqrt (by omega) (by dsimp [nSeq]; omega) (hδ0 k)
  have hctr : (1 - ((Fintype.card (Fin (pSeq k + 1)) - 1 : ℕ) : ℝ) /
      (Fintype.card (Fin (nSeq k)) : ℝ)) * (1 + noncentralityPseudoDistance (XSeq k) (βSeq k) 1)⁻¹ =
      (2 * (1 + δSeq k))⁻¹ := by
    simp only [Fintype.card_fin, Nat.add_sub_cancel, nSeq, hδk]
    push_cast; field_simp [hp_pos.ne']; ring
  rw [hctr] at hbd
  set ε : ℝ := cε * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)
  have hp_sq : (pSeq k : ℝ) * ε ^ 2 = cε ^ 2 * (pSeq k : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [ε]; rw [mul_pow, ← Real.rpow_natCast ((pSeq k : ℝ) ^ _), ← Real.rpow_mul hp_pos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (pSeq k : ℝ)]
    rw [mul_left_comm, ← Real.rpow_add hp_pos]; norm_num
  have hcub : (ε / 4) ^ 2 / 3 ≤ (ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3 := by
    have : (ε / 4) ^ 2 * (1 / 6 - ε / 12) =
        (ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3 - (ε / 4) ^ 2 / 3 := by ring
    nlinarith only [this, sq_nonneg (ε / 4), hε_le]
  have hrate : (pSeq k : ℝ) ^ (1 / 2 : ℝ) * a₁ ≤
      (pSeq k : ℝ) * ((ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3) / 2 := by
    calc (pSeq k : ℝ) ^ (1 / 2 : ℝ) * a₁ = (cε ^ 2 * (pSeq k : ℝ) ^ (1 / 2 : ℝ)) / 96 := by
          dsimp [a₁]; ring
      _ = (pSeq k : ℝ) * ε ^ 2 / 96 := by rw [← hp_sq]
      _ = (pSeq k : ℝ) * ((ε / 4) ^ 2 / 3) / 2 := by ring
      _ ≤ (pSeq k : ℝ) * ((ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcub hp_pos.le) (by norm_num)
  have hdR_half : (pSeq k : ℝ) / 2 ≤
      ((Fintype.card (Fin (nSeq k)) - Fintype.card (Fin (pSeq k + 1)) : ℕ) : ℝ) := by
    simp only [Fintype.card_fin, nSeq]
    have hnat : pSeq k ≤ 2 * (2 * pSeq k - (pSeq k + 1)) := by omega
    have hcast : (pSeq k : ℝ) ≤ (2 * (2 * pSeq k - (pSeq k + 1)) : ℕ) := Nat.cast_le.mpr hnat
    push_cast at hcast; linarith only [hcast]
  have hdR_rate : (pSeq k : ℝ) ^ (1 / 2 : ℝ) * (a₁ / 2) ≤
      ((Fintype.card (Fin (nSeq k)) - Fintype.card (Fin (pSeq k + 1)) : ℕ) : ℝ) *
        ((ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3) / 2 := by
    have hcub_nn : 0 ≤ (ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3 :=
      le_trans (by positivity : (0 : ℝ) ≤ (ε / 4) ^ 2 / 3) hcub
    calc (pSeq k : ℝ) ^ (1 / 2 : ℝ) * (a₁ / 2) =
          ((pSeq k : ℝ) ^ (1 / 2 : ℝ) * a₁) / 2 := by ring
      _ ≤ ((pSeq k : ℝ) * ((ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3) / 2) / 2 :=
          div_le_div_of_nonneg_right hrate (by norm_num)
      _ = ((pSeq k : ℝ) / 2) * ((ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdR_half hcub_nn)
          (by norm_num)
  have hn_rate : (pSeq k : ℝ) ^ (1 / 2 : ℝ) * a₂ ≤
      (Fintype.card (Fin (nSeq k)) : ℝ) * ε ^ 2 /
        (128 * (noncentralityPseudoDistance (XSeq k) (βSeq k) 1 + 1)) := by
    rw [Fintype.card_fin, hδk,
      show (nSeq k : ℝ) = 2 * (pSeq k : ℝ) by dsimp [nSeq]; push_cast; ring, mul_assoc, hp_sq]
    have h384 : 128 * (δSeq k + 1) ≤ 384 := by linarith only [hδ2 k]
    have hden_pos : 0 < 128 * (δSeq k + 1) := by linarith only [hδ0 k]
    calc (pSeq k : ℝ) ^ (1 / 2 : ℝ) * a₂ =
          2 * (cε ^ 2 * (pSeq k : ℝ) ^ (1 / 2 : ℝ)) / 384 := by dsimp [a₂]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden_pos h384
  have hp_card : (Fintype.card (Fin (pSeq k + 1)) - 1 : ℕ) = pSeq k := by simp
  rw [hp_card] at hbd
  refine hbd.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by rw [neg_mul, neg_div, neg_mul, neg_div, div_one]; exact neg_le_neg hdR_rate))
      (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by rw [neg_mul, neg_div, neg_mul, neg_div, div_one]; exact neg_le_neg hrate)) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by rw [neg_mul, neg_div, div_one]; exact neg_le_neg hn_rate)) (by norm_num)

/-- **Boundary-drift counterexample at `r = 2`, `δ = boundaryIPH 2`**: along `p_k = k + 4` and
`n_k = 2 * p_k`, two sequences `δ_+ k → boundaryIPH 2` and `δ_- k → boundaryIPH 2` at rate
`O(p_k^{-1/4})` produce opposite limiting behavior for `bayesFactorIPH` (`+∞` vs `0` in
probability). -/
theorem iph_boundary_drift_counterexample :
    let pSeq : ℕ → ℕ := fun k ↦ k + 4
    let nSeq : ℕ → ℕ := fun k ↦ 2 * pSeq k
    let XSeq : ∀ k, Matrix (Fin (nSeq k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (nSeq k) (pSeq k)
    let δPlus : ℕ → ℝ := fun k ↦ boundaryIPH 2 + (pSeq k : ℝ) ^ (-1 / 4 : ℝ)
    let δMinus : ℕ → ℝ := fun k ↦ boundaryIPH 2 - (1 / 10 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)
    let βPlus : ∀ k, Fin (pSeq k + 1) → ℝ := fun k ↦
      canonicalBeta (pSeq k) (Real.sqrt (δPlus k * (nSeq k : ℝ) ^ 2 / ((nSeq k : ℝ) - 1)))
    let βMinus : ∀ k, Fin (pSeq k + 1) → ℝ := fun k ↦
      canonicalBeta (pSeq k) (Real.sqrt (δMinus k * (nSeq k : ℝ) ^ 2 / ((nSeq k : ℝ) - 1)))
    let PPlus := seqMeasure nSeq XSeq βPlus (fun _ ↦ 1)
    let PMinus := seqMeasure nSeq XSeq βMinus (fun _ ↦ 1)
    Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βPlus k) 1) atTop
        (𝓝 (boundaryIPH 2)) ∧
      Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βMinus k) 1) atTop
        (𝓝 (boundaryIPH 2)) ∧
      IsConsistentUnderAlt PPlus (fun k ω ↦ bayesFactorIPH (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      TendstoInMeasure PPlus (fun k ω ↦ posteriorProbNull (bayesFactorIPH (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k)))) atTop 0 ∧
      IsConsistentUnderNull PMinus (fun k ω ↦ bayesFactorIPH (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      ¬ IsConsistentUnderAlt PMinus (fun k ω ↦ bayesFactorIPH (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      TendstoInMeasure PMinus (fun k ω ↦ posteriorProbNull (bayesFactorIPH (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k)))) atTop 1 := by
  intro pSeq nSeq XSeq δPlus δMinus βPlus βMinus PPlus PMinus
  have hp4 : ∀ k, 4 ≤ pSeq k := fun k ↦ by dsimp [pSeq]; omega
  have hp_top : Tendsto pSeq atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp [pSeq]; omega) (tendsto_add_atTop_nat 4)
  have hsqrt5_lb : (21 / 10 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt5_ub : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hbnd_eq : boundaryIPH 2 = (Real.sqrt 5 - 1) / 2 := by
    rw [boundaryIPH_def, show 1 + 2 * (2 : ℝ) = 5 by norm_num,
      show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hmul : (Real.sqrt 5 - 1) * (Real.sqrt 5 + 1) = 4 := by
      nlinarith only [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hne : Real.sqrt 5 - 1 ≠ 0 := by linarith only [hsqrt5_lb]
    field_simp [hne]; linarith only [hmul]
  have hbnd_lo : (1 / 2 : ℝ) < boundaryIPH 2 := by rw [hbnd_eq]; linarith only [hsqrt5_lb]
  have hbnd_hi : boundaryIPH 2 < 1 := by rw [hbnd_eq]; linarith only [hsqrt5_ub]
  have hpow1 : ∀ k, (pSeq k : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 := fun k ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by dsimp [pSeq]; omega : 1 ≤ pSeq k))
      (by norm_num)
  have hpow_pos : ∀ k, 0 < (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := fun k ↦
    Real.rpow_pos_of_pos (by dsimp [pSeq]; positivity) _
  have hδP0 : ∀ k, 0 ≤ δPlus k := fun k ↦ by dsimp [δPlus]; linarith only [hbnd_lo, hpow_pos k]
  have hδP2 : ∀ k, δPlus k ≤ 2 := fun k ↦ by dsimp [δPlus]; linarith only [hbnd_hi, hpow1 k]
  have hδM0 : ∀ k, 0 ≤ δMinus k := fun k ↦ by
    dsimp [δMinus]; linarith only [hbnd_lo, hpow1 k]
  have hδM2 : ∀ k, δMinus k ≤ 2 := fun k ↦ by
    dsimp [δMinus]; linarith only [hbnd_hi, hpow_pos k]
  have hlim_rpow := tendsto_rpow_neg_quarter pSeq hp_top
  have hnonc_plus : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βPlus k) 1)
      atTop (𝓝 (boundaryIPH 2)) := by
    have heq : (fun k ↦ noncentralityPseudoDistance (XSeq k) (βPlus k) 1) = δPlus :=
      funext fun k ↦ noncentralityPseudoDistance_canonical_sqrt (by dsimp [pSeq]; omega)
        (by dsimp [nSeq, pSeq]; omega) (hδP0 k)
    rw [heq]; simpa only [add_zero] using (tendsto_const_nhds (x := boundaryIPH 2)).add hlim_rpow
  have hnonc_minus : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βMinus k) 1)
      atTop (𝓝 (boundaryIPH 2)) := by
    have heq : (fun k ↦ noncentralityPseudoDistance (XSeq k) (βMinus k) 1) = δMinus :=
      funext fun k ↦ noncentralityPseudoDistance_canonical_sqrt (by dsimp [pSeq]; omega)
        (by dsimp [nSeq, pSeq]; omega) (hδM0 k)
    rw [heq]; simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := boundaryIPH 2)).sub (hlim_rpow.const_mul (1 / 10 : ℝ))
  have hprobP : Tendsto (fun k ↦ PPlus.real {ω | (1 / 100 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) ≤
      |residualRatioStat (XSeq k) (ω k) - (2 * (1 + δPlus k))⁻¹|}) atTop (𝓝 0) :=
    tendsto_prob_abs_residualRatioStat_drift pSeq hp4 hp_top hδP0 hδP2
      (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
  have hprobM : Tendsto (fun k ↦ PMinus.real {ω | (1 / 200 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) ≤
      |residualRatioStat (XSeq k) (ω k) - (2 * (1 + δMinus k))⁻¹|}) atTop (𝓝 0) :=
    tendsto_prob_abs_residualRatioStat_drift pSeq hp4 hp_top hδM0 hδM2
      (by norm_num : (0 : ℝ) < 1 / 200) (by norm_num)
  have haltP : IsConsistentUnderAlt PPlus (fun k ω ↦ bayesFactorIPH (nSeq k) (pSeq k)
      (residualRatioStat (XSeq k) (ω k))) := by
    rw [isConsistentUnderAlt_iff]; refine tendstoInProbToInfty_of_tendsto_measureReal fun M ↦ ?_
    let bHi : ℕ → ℝ := fun k ↦
      (2 * (1 + boundaryIPH 2 + (1 / 2 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)))⁻¹
    have hdrift_top := tendsto_bayesFactorIPH_drift_atTop hp_top (s := 1 / 2) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprobP
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hdrift_top.eventually (eventually_gt_atTop M)] with k hMk
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top PPlus _)
    simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
    have hsub := abs_sub_lt_iff.mp hlt
    have hB_gt : (1 / 6 : ℝ) < (2 * (1 + δPlus k))⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) (by positivity)]
      dsimp [δPlus]; linarith only [hbnd_hi, hpow1 k]
    have hb_pos : 0 < residualRatioStat (XSeq k) (ω k) := by
      linarith only [hsub.2, hB_gt, hpow1 k]
    have hgap : (1 / 100 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) ≤
        bHi k - (2 * (1 + δPlus k))⁻¹ := by
      have hd₁ : 0 < 1 + δPlus k := by linarith only [hδP0 k]
      have hd₂ : 0 < 1 + boundaryIPH 2 + (1 / 2 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := by
        linarith only [hbnd_lo, hpow_pos k]
      have hd_prod : (1 + δPlus k) *
          (1 + boundaryIPH 2 + (1 / 2 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) ≤ 9 := by
        dsimp [δPlus]; nlinarith only [hbnd_hi, hpow1 k, hbnd_lo, hpow_pos k]
      have hdiff : bHi k - (2 * (1 + δPlus k))⁻¹ =
          (1 / 4 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) / ((1 + δPlus k) *
            (1 + boundaryIPH 2 + (1 / 2 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ))) := by
        dsimp [bHi, δPlus]; field_simp [hd₁.ne', hd₂.ne']; ring
      rw [hdiff]
      exact le_trans (by nlinarith only [hpow_pos k])
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hd₁ hd₂) hd_prod)
    have hb_le : residualRatioStat (XSeq k) (ω k) ≤ bHi k := by linarith only [hsub.1, hgap]
    have hbf_ge := bayesFactorIPH_anti_b (n := nSeq k) (p := pSeq k)
      (by have := hp4 k; dsimp [nSeq]; omega) hb_pos hb_le
    dsimp [bHi, nSeq] at hMk hbf_ge; linarith only [hω, hbf_ge, hMk]
  have hnullM : IsConsistentUnderNull PMinus (fun k ω ↦ bayesFactorIPH (nSeq k) (pSeq k)
      (residualRatioStat (XSeq k) (ω k))) := by
    rw [isConsistentUnderNull_iff]
    change TendstoInMeasure PMinus _ atTop (fun _ ↦ (0 : ℝ))
    refine tendstoInMeasure_const_of_tendsto_measureReal (c := (0 : ℝ)) fun ε hε ↦ ?_
    let bLo : ℕ → ℝ := fun k ↦
      (2 * (1 + boundaryIPH 2 - (1 / 20 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)))⁻¹
    have hdrift_zero := tendsto_bayesFactorIPH_drift_zero hp_top (s := 1 / 20) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprobM
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hdrift_zero.eventually (Iio_mem_nhds hε)] with k hεk
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top PMinus _)
    simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢; by_contra! hlt
    have hsub := abs_sub_lt_iff.mp hlt
    have hd₂ : 0 < 1 + boundaryIPH 2 - (1 / 20 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := by
      linarith only [hbnd_lo, hpow1 k]
    have hbLo_pos : 0 < bLo k := by dsimp [bLo]; positivity
    have hgap : (1 / 200 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) ≤
        (2 * (1 + δMinus k))⁻¹ - bLo k := by
      have hd₁ : 0 < 1 + δMinus k := by linarith only [hδM0 k]
      have hd_prod : (1 + δMinus k) *
          (1 + boundaryIPH 2 - (1 / 20 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) ≤ 4 := by
        dsimp [δMinus]; nlinarith only [hbnd_lo, hbnd_hi, hpow1 k, hpow_pos k]
      have hdiff : (2 * (1 + δMinus k))⁻¹ - bLo k =
          (1 / 40 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) / ((1 + δMinus k) *
            (1 + boundaryIPH 2 - (1 / 20 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ))) := by
        have ha : 2 * (1 + δMinus k) ≠ 0 := by positivity
        have hb : 2 * (1 + boundaryIPH 2 - (1 / 20 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) ≠ 0 :=
          by linarith only [hd₂]
        change (2 * (1 + δMinus k))⁻¹ -
            (2 * (1 + boundaryIPH 2 - (1 / 20 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)))⁻¹ = _
        rw [inv_sub_inv ha hb]
        have hnum : 2 * (1 + boundaryIPH 2 - (1 / 20 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ)) -
            2 * (1 + δMinus k) = (1 / 10 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ) := by
          dsimp [δMinus]; ring
        have hden : 2 * (1 + δMinus k) *
            (2 * (1 + boundaryIPH 2 - (1 / 20 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ))) =
            4 * ((1 + δMinus k) *
              (1 + boundaryIPH 2 - (1 / 20 : ℝ) * (pSeq k : ℝ) ^ (-1 / 4 : ℝ))) := by ring
        rw [hnum, hden, div_mul_eq_div_div_swap]; ring
      rw [hdiff]
      exact le_trans (by nlinarith only [hpow_pos k])
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hd₁ hd₂) hd_prod)
    have hb_ge : bLo k ≤ residualRatioStat (XSeq k) (ω k) := by linarith only [hsub.2, hgap]
    have hbf_pos : 0 < bayesFactorIPH (nSeq k) (pSeq k) (residualRatioStat (XSeq k) (ω k)) :=
      bayesFactorIPH_pos (lt_of_lt_of_le hbLo_pos hb_ge)
    have hbf_le := bayesFactorIPH_anti_b (n := nSeq k) (p := pSeq k)
      (by have := hp4 k; dsimp [nSeq]; omega) hbLo_pos hb_ge
    rw [abs_of_pos hbf_pos] at hω; dsimp [bLo, nSeq] at hεk hbf_le; linarith only [hω, hbf_le, hεk]
  exact ⟨hnonc_plus, hnonc_minus, haltP,
    tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty haltP, hnullM,
    not_isConsistentUnderAlt_of_consistentNull hnullM,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hnullM⟩

/-- Joint proportional-regime non-vacuity witness at `r = 2` (`n_k = 2 * (k + 2)`, `p_k = k + 2`):
under `M_0`, all five Bayes factors are consistent; under `M_p` at `δ = 2 > trueBoundaryZS 2`,
`IP`, `IPH`, `Bayarri`, and `ZS` are consistent while `FS` is inconsistent; under `M_p` at
`δ = 1 / 10 < trueBoundaryBayarri 2`, all five Bayes factors are simultaneously inconsistent. -/
theorem proportionalRegime_nonvacuity_witness :
    let nSeq : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let pSeq : ℕ → ℕ := fun k ↦ k + 2
    let XSeq : ∀ k, Matrix (Fin (nSeq k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (nSeq k) (pSeq k)
    let P₀ := nullSeqMeasure nSeq (fun _ ↦ 0) (fun _ ↦ 1)
    let β₂ : ∀ k, Fin (pSeq k + 1) → ℝ := fun k ↦
      canonicalBeta (pSeq k) (Real.sqrt ((2 : ℝ) * (nSeq k : ℝ) ^ 2 / ((nSeq k : ℝ) - 1)))
    let P₂ := seqMeasure nSeq XSeq β₂ (fun _ ↦ 1)
    let β₀₁ : ∀ k, Fin (pSeq k + 1) → ℝ := fun k ↦
      canonicalBeta (pSeq k) (Real.sqrt ((1 / 10 : ℝ) * (nSeq k : ℝ) ^ 2 / ((nSeq k : ℝ) - 1)))
    let P₀₁ := seqMeasure nSeq XSeq β₀₁ (fun _ ↦ 1)
    (IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorFS (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorIPH (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorIP (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorBayarri (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorZS (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k)))) ∧
    (IsConsistentUnderNull P₂ (fun k ω ↦ bayesFactorFS (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderAlt P₂ (fun k ω ↦ bayesFactorIP (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderAlt P₂ (fun k ω ↦ bayesFactorIPH (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderAlt P₂ (fun k ω ↦ bayesFactorBayarri (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderAlt P₂ (fun k ω ↦ bayesFactorZS (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k)))) ∧
    (IsConsistentUnderNull P₀₁ (fun k ω ↦ bayesFactorFS (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀₁ (fun k ω ↦ bayesFactorIPH (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀₁ (fun k ω ↦ bayesFactorIP (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀₁ (fun k ω ↦ bayesFactorBayarri (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀₁ (fun k ω ↦ bayesFactorZS (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k)))) := by
  intro nSeq pSeq XSeq P₀ β₂ P₂ β₀₁ P₀₁
  obtain ⟨hX, h1, hcard, hn, hnp, hδ₂⟩ :=
    canonical_proportional_setup 2 (by omega) 2 (by norm_num)
  obtain ⟨_, _, _, _, _, hδ₀₁⟩ :=
    canonical_proportional_setup 2 (by omega) (1 / 10) (by norm_num)
  have hr : (1 : ℝ) < (2 : ℕ) := by norm_num
  have hM₀ := isConsistentUnderNull_proportional_nullModel XSeq (fun _ ↦ 0) (fun _ ↦ 1)
    (fun k (ω : (j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j))) ↦ ω k)
    (hasLaw_eval_nullSeqMeasure nSeq (fun _ ↦ 0) (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp
  have hlt2_ZS : trueBoundaryZS 2 < 2 :=
    trueBoundaryZS_two_lt_three_halves.trans (by norm_num)
  have hlt2_IPH : boundaryIPH 2 < 2 := (boundaryIPH_lt_trueBoundaryZS hr).trans hlt2_ZS
  have hlt2_IP : boundaryIP 2 < 2 := (boundaryIP_lt_boundaryIPH hr).trans hlt2_IPH
  have hlt2_B : trueBoundaryBayarri 2 < 2 := (trueBoundaryBayarri_lt_boundaryIP hr).trans hlt2_IP
  have hgt_B : (1 / 10 : ℝ) < trueBoundaryBayarri 2 := by
    have hsqrt2 : (6 / 5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hmul : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
      nlinarith only [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [trueBoundaryBayarri_def, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hne : Real.sqrt 2 - 1 ≠ 0 := by linarith only [hsqrt2]
    have heq : ((2 : ℝ) - 1) ^ 2 / (2 * (Real.sqrt 2 - 1)) - 1 = (Real.sqrt 2 - 1) / 2 := by
      field_simp [hne]; linarith only [hmul]
    rw [heq]; linarith only [hsqrt2]
  have hgt_IP : (1 / 10 : ℝ) < boundaryIP 2 := hgt_B.trans (trueBoundaryBayarri_lt_boundaryIP hr)
  have hgt_IPH : (1 / 10 : ℝ) < boundaryIPH 2 := hgt_IP.trans (boundaryIP_lt_boundaryIPH hr)
  have hgt_ZS : (1 / 10 : ℝ) < trueBoundaryZS 2 := hgt_IPH.trans (boundaryIPH_lt_trueBoundaryZS hr)
  let eval₂ : ∀ k, ((j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j))) → EuclideanSpace ℝ (Fin (nSeq k)) :=
    fun k ω ↦ ω k
  have hFS₂ := theorem2_part_iv_FS_inconsistent XSeq β₂ (fun _ ↦ 1) eval₂
    (hasLaw_eval_seqMeasure nSeq XSeq β₂ (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp (by norm_num) hδ₂
  have hIP₂ := isConsistentUnderAlt_bayesFactorIP_proportional XSeq β₂ (fun _ ↦ 1) eval₂
    (hasLaw_eval_seqMeasure nSeq XSeq β₂ (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp (by norm_num) hδ₂ hlt2_IP
  have hIPH₂ := isConsistentUnderAlt_bayesFactorIPH_proportional XSeq β₂ (fun _ ↦ 1) eval₂
    (hasLaw_eval_seqMeasure nSeq XSeq β₂ (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp (by norm_num) hδ₂ hlt2_IPH
  have hB₂ := isConsistentUnderAlt_bayesFactorBayarri_proportional XSeq β₂ (fun _ ↦ 1) eval₂
    (hasLaw_eval_seqMeasure nSeq XSeq β₂ (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp (by norm_num) hδ₂ hlt2_B
  have hZS₂ := isConsistentUnderAlt_bayesFactorZS_proportional XSeq β₂ (fun _ ↦ 1) eval₂
    (hasLaw_eval_seqMeasure nSeq XSeq β₂ (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp (by norm_num) hδ₂ hlt2_ZS
  have hFS₀₁ := theorem2_part_iv_FS_inconsistent XSeq β₀₁ (fun _ ↦ 1) eval₂
    (hasLaw_eval_seqMeasure nSeq XSeq β₀₁ (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp (by norm_num) hδ₀₁
  have hIPH₀₁ := isConsistentUnderNull_bayesFactorIPH_proportional XSeq β₀₁ (fun _ ↦ 1) eval₂
    (hasLaw_eval_seqMeasure nSeq XSeq β₀₁ (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp (by norm_num) hδ₀₁ hgt_IPH
  have hIP₀₁ := isConsistentUnderNull_bayesFactorIP_proportional XSeq β₀₁ (fun _ ↦ 1) eval₂
    (hasLaw_eval_seqMeasure nSeq XSeq β₀₁ (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp (by norm_num) hδ₀₁ hgt_IP
  have hB₀₁ := isConsistentUnderNull_bayesFactorBayarri_proportional XSeq β₀₁ (fun _ ↦ 1) eval₂
    (hasLaw_eval_seqMeasure nSeq XSeq β₀₁ (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp (by norm_num) hδ₀₁ hgt_B
  have hZS₀₁ := isConsistentUnderNull_bayesFactorZS_proportional XSeq β₀₁ (fun _ ↦ 1) eval₂
    (hasLaw_eval_seqMeasure nSeq XSeq β₀₁ (fun _ ↦ 1)) hX h1 (fun _ ↦ one_pos)
    hcard hn hr hnp (by norm_num) hδ₀₁ hgt_ZS
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at hM₀ hFS₂ hIP₂ hIPH₂ hB₂ hZS₂
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at hFS₀₁ hIPH₀₁ hIP₀₁ hB₀₁ hZS₀₁
  exact ⟨hM₀, ⟨hFS₂.1, hIP₂.1, hIPH₂.1, hB₂.1, hZS₂.1⟩,
    ⟨hFS₀₁.1, hIPH₀₁.1, hIP₀₁.1, hB₀₁.1, hZS₀₁.1⟩⟩

end CanonicalCounterexamples

end Papers.arxiv_2505_11705

end
