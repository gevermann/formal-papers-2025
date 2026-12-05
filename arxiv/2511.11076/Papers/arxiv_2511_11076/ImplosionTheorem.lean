module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.TwoBarrierPoisson
public import Papers.arxiv_2511_11076.AltImplosion
public import Papers.arxiv_2511_11076.CtrwTransfer
public import Papers.arxiv_2511_11076.HeavyTailExamples
public import Papers.arxiv_2511_11076.DiffusionComparison

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Implosion Condition Theorem and Characterization

Formalization of Theorem `\ref{implosion theorem}` (`\eqref{eqn: implosion condition}`–
`\eqref{eqn: no implosion condition}`), Section 5.5 (`Pilipenko-Tkachenko-arXiv.tex`), the
waiting-time rescaling invariance remark in Section 3, arbitrary-initial-distribution hitting-time
consequences, and concrete non-vacuous domain instantiations for Pilipenko and Tkachenko
(`arXiv:2511.11076`).

## Main declarations

* `tendsto_canonicalScale_atTop_of_not_summable`,
  `tendsto_twoBarrierLaplaceDefect_hitTimeLaplaceDefect`,
  `sum_Ioo_visitProfitWeight_eq_sum_scaleStep`.
* `twoBarrierPoissonSum_jumpLaplaceDefect_le_tail`, `hitTimeLaplaceDefect_le_tail`,
  `hitTimeLaplace_eq_altCtrwFamily_integral`, `one_sub_altTailLaplace_le_tail`,
  `implodesFromInfty_of_implosionSeriesConv`, `implosionSeriesConv_of_implodesFromInfty`.
* `implodesFromInfty_iff_implosionSeriesConv`, `altImplodesFromInfty_iff_implosionSeriesConv`,
  `altImplosionTime_lt_top_eq_zero_iff_not_implosionSeriesConv`, `ctrw_implodesFromInfty_iff`,
  `IsBirthDeathCTRW.tendsto_probReal_ctrwHitTime_zero_gt_zero_of_implosionSeriesConv`,
  `IsBirthDeathCTRW.prob_ctrwHitTime_zero_lt_top_of_implosionSeriesConv`,
  `implodesFromInfty_scaleMul_iff`, `implodesFromInfty_iff_diffusion`.
* `implodesFromInfty_exampleRatesImplosive`, `not_implodesFromInfty_exampleRatesExplosive`,
  `altImplosionTime_lt_top_exampleRatesExplosive`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex`:
* Theorem `\ref{implosion theorem}` (lines 194–200) and Section 3 Remark (lines 202–204).
* Section 5.5 (`\eqref{eqn: first formula for G i l}`–`\eqref{eqn: F_l le G_l}`, lines 710–780).

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Infinite-Barrier Limit `r → ∞` and Tonelli Profit Identity -/

/-- Under recurrence (`¬ Summable (scaleStep p)`), the canonical scale `canonicalScale p` diverges
to `+∞`. -/
theorem tendsto_canonicalScale_atTop_of_not_summable
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) (hsum : ¬ Summable (scaleStep p)) :
    Tendsto (canonicalScale p) atTop atTop := by
  rw [show canonicalScale p = fun n : ℕ ↦ ∑ k ∈ Finset.range n, scaleStep p k from
    funext fun n ↦ (canonicalScale_def p n).trans
      ((birthDeathScale_def p n).trans (Finset.sum_congr rfl fun k _ ↦ (scaleStep_def p k).symm))]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ (scaleStep_pos hp k).le)).mp hsum

/-- Under recurrence (`¬ Summable (scaleStep p)`), the two-barrier Laplace transform defect
`F_i^{l,r}` converges to the single-barrier defect `F_i^l` as `r → ∞`. -/
theorem tendsto_twoBarrierLaplaceDefect_hitTimeLaplaceDefect
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (hsum : ¬ Summable (scaleStep p)) (l i : ℕ) :
    Tendsto (fun r ↦ twoBarrierLaplaceDefect p μPlus μMinus l r i) atTop
      (𝓝 (hitTimeLaplaceDefect p μPlus μMinus l i)) := by
  have := hμ.1; have := hμ.2.1
  let Pi := canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus
  simp_rw [twoBarrierLaplaceDefect_def, twoBarrierLaplace_def]
  rw [hitTimeLaplaceDefect_def, hitTimeLaplace_def]
  refine tendsto_const_nhds.sub ?_
  have hmeas : ∀ r : ℕ, AEStronglyMeasurable
      (fun ω ↦ ennrealExpNeg (twoBarrierHitTime l r ω)) Pi := fun r ↦ by
    refine ((measurable_ennrealExpNeg.comp ((measurable_canonicalCtrwHitTimeMeas l).min
      (measurable_canonicalCtrwHitTimeMeas r))).aemeasurable.congr ?_).aestronglyMeasurable
    filter_upwards [ae_canonicalCtrwHitTime_eq_meas_of_wait hμ l,
      ae_canonicalCtrwHitTime_eq_meas_of_wait hμ r] with ω hl hr
    rw [twoBarrierHitTime_def, hl, hr]; rfl
  have hae_l : ∀ᵐ ω ∂Pi, canonicalCtrwHitTime l ω < ⊤ :=
    (mem_ae_iff_prob_eq_one₀
      ((aemeasurable_canonicalCtrwHitTime hμ l).nullMeasurable measurableSet_Iio)).mpr
      (canonicalCtrwHitTime_lt_top_of_not_summable hp hμ hsum l i)
  have hae_exp : ∀ᵐ ω ∂Pi, canonicalCtrwExplosionTime ω = ⊤ :=
    (mem_ae_iff_prob_eq_one₀
      ((aemeasurable_canonicalCtrwExplosionTime hμ).nullMeasurable
        (measurableSet_singleton ⊤))).mpr
      (canonicalCtrwExplosionTime_eq_top_of_not_summable hp hμ hsum i)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas (integrable_const 1)
    (fun _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (ennrealExpNeg_nonneg _)]; exact ennrealExpNeg_le_one _) ?_
  filter_upwards [ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac i),
    hae_l, hae_exp] with ω ⟨hnn, hpos⟩ hl_lt hexp_top
  have htend_r : Tendsto (fun r : ℕ ↦ canonicalCtrwHitTime r ω) atTop (𝓝 ⊤) := by
    simp_rw [canonicalCtrwHitTime_def]
    rw [← hexp_top, canonicalCtrwExplosionTime_def]
    exact tendsto_ctrwHitTime_ctrwExplosionTime hnn hpos (ω := ω)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [htend_r.eventually (Ioi_mem_nhds hl_lt)] with r hr
  rw [twoBarrierHitTime_def, min_eq_left hr.le]

/-- Tonelli/Fubini reordering for finite sums of visit-profit weights:
`∑_{j = l+1}^{M-1} ν_j (u_j - u_l) = ∑_{k = l}^{M-2} (∑_{j = k+1}^{M-1} ν_j) δ_k`. -/
theorem sum_Ioo_visitProfitWeight_eq_sum_scaleStep
    (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (l M : ℕ) :
    ∑ j ∈ Finset.Ioo l M, visitProfitWeight p μPlus μMinus l j =
      ∑ k ∈ Finset.Ico l (M - 1),
        (∑ j ∈ Finset.Icc (k + 1) (M - 1), speedMeasure p μPlus μMinus j) * scaleStep p k := by
  have h1 :
      ∑ j ∈ Finset.Ioo l M, visitProfitWeight p μPlus μMinus l j =
        ∑ j ∈ Finset.Ioo l M,
          ∑ k ∈ Finset.Ico l j, speedMeasure p μPlus μMinus j * scaleStep p k :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [visitProfitWeight_eq_sum_scaleStep p μPlus μMinus (Finset.mem_Ioo.mp hj).1.le,
        Finset.mul_sum]
  rw [h1]
  have hcomm :
      (∑ j ∈ Finset.Ioo l M, ∑ k ∈ Finset.Ico l j,
          speedMeasure p μPlus μMinus j * scaleStep p k) =
        ∑ k ∈ Finset.Ico l (M - 1), ∑ j ∈ Finset.Icc (k + 1) (M - 1),
          speedMeasure p μPlus μMinus j * scaleStep p k :=
    Finset.sum_comm' fun j k ↦ by simp only [Finset.mem_Ioo, Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hcomm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul]

/-! ### 2. Forward Proof (`ImplosionSeriesConv → ImplodesFromInfty`) -/

/-- Upper bound for `G_i^{l,r}` (`l ≤ i`) by the tail of the implosion series starting at `l`. -/
theorem twoBarrierPoissonSum_jumpLaplaceDefect_le_tail
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (himp : ImplosionSeriesConv p μPlus μMinus)
    {l r i : ℕ} (hli : l ≤ i) :
    twoBarrierPoissonSum p (jumpLaplaceDefect p μPlus μMinus) l r i ≤
      ∑' d : ℕ, (∑' t : ℕ, speedMeasure p μPlus μMinus (l + d + 1 + t)) *
        scaleStep p (l + d) := by
  obtain ⟨hnu, houter, _⟩ := (implosionSeriesConv_iff p μPlus μMinus).mp himp
  rw [twoBarrierPoissonSum_jumpLaplaceDefect_eq_sum_visitProfitWeight hp]
  have hmono := (canonicalScale_strictMono hp).monotone
  have hstep1 :
      (∑ j ∈ Finset.Ioo l r, visitProfitWeight p μPlus μMinus l j *
          ((canonicalScale p (min i j) - canonicalScale p l) /
            (canonicalScale p j - canonicalScale p l)) *
          ((canonicalScale p r - canonicalScale p (max i j)) /
            (canonicalScale p r - canonicalScale p l))) ≤
        ∑ j ∈ Finset.Ioo l r, visitProfitWeight p μPlus μMinus l j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨hlj, hjr⟩ := Finset.mem_Ioo.mp hj
    have hy_nn : 0 ≤ visitProfitWeight p μPlus μMinus l j := by
      rw [visitProfitWeight_def]
      exact mul_nonneg (speedMeasure_nonneg hp hμ j) (sub_nonneg.mpr (hmono hlj.le))
    have hq1_le : (canonicalScale p (min i j) - canonicalScale p l) /
        (canonicalScale p j - canonicalScale p l) ≤ 1 :=
      div_le_one_of_le₀ (sub_le_sub_right (hmono (min_le_right i j)) _)
        (sub_pos.mpr (canonicalScale_strictMono hp hlj)).le
    have hq1_nn : 0 ≤ (canonicalScale p (min i j) - canonicalScale p l) /
        (canonicalScale p j - canonicalScale p l) :=
      div_nonneg (sub_nonneg.mpr (hmono (le_min hli hlj.le)))
        (sub_pos.mpr (canonicalScale_strictMono hp hlj)).le
    have hq2_le : (canonicalScale p r - canonicalScale p (max i j)) /
        (canonicalScale p r - canonicalScale p l) ≤ 1 :=
      div_le_one_of_le₀ (sub_le_sub_left (hmono (hli.trans (le_max_left i j))) _)
        (sub_pos.mpr (canonicalScale_strictMono hp (hlj.trans hjr))).le
    exact (mul_le_mul_of_nonneg_left hq2_le (mul_nonneg hy_nn hq1_nn)).trans
      (by rw [mul_one]; exact (mul_le_mul_of_nonneg_left hq1_le hy_nn).trans_eq (mul_one _))
  refine hstep1.trans ?_
  rw [sum_Ioo_visitProfitWeight_eq_sum_scaleStep p μPlus μMinus l r]
  have hinner_le : ∀ k ∈ Finset.Ico l (r - 1),
      (∑ j ∈ Finset.Icc (k + 1) (r - 1), speedMeasure p μPlus μMinus j) * scaleStep p k ≤
        (∑' t : ℕ, speedMeasure p μPlus μMinus (k + 1 + t)) * scaleStep p k := fun k _ ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (scaleStep_pos hp k).le
    have hsum_k : Summable (fun t : ℕ ↦ speedMeasure p μPlus μMinus (k + 1 + t)) :=
      hnu.comp_injective (add_right_injective (k + 1))
    have hsub : Finset.Icc (k + 1) (r - 1) ⊆
        (Finset.range r).map ⟨fun t ↦ k + 1 + t, add_right_injective (k + 1)⟩ := fun j hj ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨j - (k + 1), by omega, by omega⟩
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
      speedMeasure_nonneg hp hμ j).trans_eq (Finset.sum_map _ _ _)).trans
      (hsum_k.sum_le_tsum _ fun t _ ↦ speedMeasure_nonneg hp hμ _)
  refine (Finset.sum_le_sum hinner_le).trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  have hsum_outer : Summable (fun d : ℕ ↦
      (∑' t : ℕ, speedMeasure p μPlus μMinus (l + d + 1 + t)) * scaleStep p (l + d)) :=
    houter.comp_injective (add_right_injective l)
  exact hsum_outer.sum_le_tsum _ fun d _ ↦
    mul_nonneg (tsum_nonneg fun t ↦ speedMeasure_nonneg hp hμ _) (scaleStep_pos hp _).le

/-- Single-barrier Laplace defect bound `F_i^l ≤ ∑_{k=l}^∞ (∑_{t=k+1}^∞ ν_t) δ_k` for
`l ≤ i`. -/
theorem hitTimeLaplaceDefect_le_tail
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (himp : ImplosionSeriesConv p μPlus μMinus)
    {l i : ℕ} (hli : l ≤ i) :
    hitTimeLaplaceDefect p μPlus μMinus l i ≤
      ∑' d : ℕ, (∑' t : ℕ, speedMeasure p μPlus μMinus (l + d + 1 + t)) *
        scaleStep p (l + d) := by
  obtain ⟨_, _, hnotsum⟩ := (implosionSeriesConv_iff p μPlus μMinus).mp himp
  refine le_of_tendsto (tendsto_twoBarrierLaplaceDefect_hitTimeLaplaceDefect hp hμ hnotsum l i) ?_
  filter_upwards [eventually_ge_atTop i] with r hir
  exact (twoBarrierLaplaceDefect_le_twoBarrierPoissonSum hp hμ hli hir).trans
    (twoBarrierPoissonSum_jumpLaplaceDefect_le_tail hp hμ himp hli)

private lemma aemeasurable_sum_downwardHitTime
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (l m : ℕ) :
    AEMeasurable (fun ω : AltCtrwFamilySpace ↦
        ∑ j ∈ Finset.range m, downwardHitTime (l + 1 + j) ω)
      (altCtrwFamilyMeasure p μPlus μMinus) := by
  have := hμ.1; have := hμ.2.1
  have hf_meas : Measurable (fun ω : AltCtrwFamilySpace ↦
      ∑ j ∈ Finset.range m, canonicalCtrwHitTimeMeas (l + j) (ω (l + 1 + j))) :=
    Finset.measurable_sum _ fun j _ ↦
      (measurable_canonicalCtrwHitTimeMeas (l + j)).comp (measurable_pi_apply (l + 1 + j))
  refine hf_meas.aemeasurable.congr ?_
  have hae : ∀ j : ℕ, ∀ᵐ ω ∂altCtrwFamilyMeasure p μPlus μMinus,
      canonicalCtrwHitTimeMeas (l + j) (ω (l + 1 + j)) = downwardHitTime (l + 1 + j) ω :=
    fun j ↦ (ae_eval_infinitePi_hitTime_eq_meas hp hμ (l + 1 + j) (l + j)).mono fun ω hω ↦ by
      rw [downwardHitTime_def, show l + 1 + j - 1 = l + j from by omega]; exact hω.symm
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  exact Finset.sum_congr rfl fun j _ ↦ hω j

/-- Distributional bridge between single-barrier hitting Laplace transform `f_i^l` and the
downward cascade `θ_{l+1} + ... + θ_i` for `l ≤ i`. -/
theorem hitTimeLaplace_eq_altCtrwFamily_integral
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) {l i : ℕ} (hli : l ≤ i) :
    hitTimeLaplace p μPlus μMinus l i =
      ∫ ω, ennrealExpNeg (∑ j ∈ Finset.range (i - l), downwardHitTime (l + 1 + j) ω)
        ∂(altCtrwFamilyMeasure p μPlus μMinus) := by
  have := hμ.1; have := hμ.2.1
  have hrefl :
      (fun ω : AltCtrwFamilySpace ↦
          ∑ j ∈ Finset.range (i - l), downwardHitTime (l + 1 + j) ω) =
        fun ω ↦ ∑ k ∈ Finset.range (i - l), canonicalCtrwHitTime (i - (k + 1)) (ω (i - k)) := by
    ext ω
    rw [← Finset.sum_range_reflect (fun j ↦ downwardHitTime (l + 1 + j) ω) (i - l)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    rw [downwardHitTime_def, show l + 1 + (i - l - 1 - k) = i - k from by omega,
      show i - k - 1 = i - (k + 1) from by omega]
  have hmap := map_sum_coord_hitTime_eq hp hμ (fun k ↦ i - k) (i - l)
    (fun a ha b hb hab ↦ by
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
      dsimp only at hab; omega)
    (Or.inl fun k _ ↦ by omega)
  rw [show i - (i - l) = l from by omega, show (i - 0 : ℕ) = i from rfl, ← hrefl] at hmap
  rw [hitTimeLaplace_def,
    ← integral_map (aemeasurable_canonicalCtrwHitTime hμ l)
      continuous_ennrealExpNeg.aestronglyMeasurable,
    ← hmap, integral_map (aemeasurable_sum_downwardHitTime hp hμ l (i - l))
      continuous_ennrealExpNeg.aestronglyMeasurable]

/-- Tail bound `\eqref{eqn: F_l le G_l}`:
`1 - E exp(-(∑_{j=0}^∞ θ_{l+1+j})) ≤ ∑_{k=l}^∞ (∑_{t=k+1}^∞ ν_t) δ_k`. -/
theorem one_sub_altTailLaplace_le_tail
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (himp : ImplosionSeriesConv p μPlus μMinus) (l : ℕ) :
    1 - ∫ ω, ennrealExpNeg (∑' j : ℕ, downwardHitTime (l + 1 + j) ω)
        ∂(altCtrwFamilyMeasure p μPlus μMinus) ≤
      ∑' d : ℕ, (∑' t : ℕ, speedMeasure p μPlus μMinus (l + d + 1 + t)) *
        scaleStep p (l + d) := by
  have := hμ.1; have := hμ.2.1
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  have hmeas : ∀ i : ℕ, AEStronglyMeasurable
      (fun ω : AltCtrwFamilySpace ↦
        ennrealExpNeg (∑ j ∈ Finset.range (i - l), downwardHitTime (l + 1 + j) ω)) μ :=
    fun i ↦ (measurable_ennrealExpNeg.comp_aemeasurable
      (aemeasurable_sum_downwardHitTime hp hμ l (i - l))).aestronglyMeasurable
  have htend_int : Tendsto (fun i : ℕ ↦
      1 - ∫ ω, ennrealExpNeg (∑ j ∈ Finset.range (i - l), downwardHitTime (l + 1 + j) ω) ∂μ)
      atTop (𝓝 (1 - ∫ ω, ennrealExpNeg (∑' j : ℕ, downwardHitTime (l + 1 + j) ω) ∂μ)) := by
    refine tendsto_const_nhds.sub (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hmeas (integrable_const 1) (fun _ ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (ennrealExpNeg_nonneg _)]; exact ennrealExpNeg_le_one _)
      (Filter.Eventually.of_forall fun ω ↦ (continuous_ennrealExpNeg.tendsto _).comp
        ((ENNReal.tendsto_nat_tsum fun j ↦ downwardHitTime (l + 1 + j) ω).comp
          (tendsto_sub_atTop_nat l))))
  refine le_of_tendsto htend_int ?_
  filter_upwards [eventually_ge_atTop l] with i hli
  rw [← hitTimeLaplace_eq_altCtrwFamily_integral hp hμ hli, ← hitTimeLaplaceDefect_def]
  exact hitTimeLaplaceDefect_le_tail hp hμ himp hli

/-- Forward implication of Theorem `\ref{implosion theorem}`: `ImplosionSeriesConv` implies
`ImplodesFromInfty`. -/
theorem implodesFromInfty_of_implosionSeriesConv
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (himp : ImplosionSeriesConv p μPlus μMinus) :
    ImplodesFromInfty p μPlus μMinus := by
  have := hμ.1; have := hμ.2.1
  obtain ⟨_, houter, hnotsum⟩ := (implosionSeriesConv_iff p μPlus μMinus).mp himp
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  let a : ℕ → ℝ := fun k ↦ (∑' t : ℕ, speedMeasure p μPlus μMinus (k + 1 + t)) * scaleStep p k
  have htend_tail : Tendsto (fun l : ℕ ↦
      ∑' d : ℕ, (∑' t : ℕ, speedMeasure p μPlus μMinus (l + d + 1 + t)) *
        scaleStep p (l + d)) atTop (𝓝 0) := by
    have heq : (fun l : ℕ ↦ ∑' d : ℕ,
        (∑' t : ℕ, speedMeasure p μPlus μMinus (l + d + 1 + t)) * scaleStep p (l + d)) =
        fun l ↦ (∑' k : ℕ, a k) - ∑ k ∈ Finset.range l, a k := funext fun l ↦ by
      have hsp := Summable.sum_add_tsum_nat_add l houter
      have hshift : (∑' d : ℕ, a (d + l)) =
          ∑' d : ℕ, (∑' t : ℕ, speedMeasure p μPlus μMinus (l + d + 1 + t)) *
            scaleStep p (l + d) :=
        tsum_congr fun d ↦ by simp only [a, Nat.add_comm d l, Nat.add_assoc]
      rw [← hshift]; linarith
    rw [heq]
    dsimp only [a]
    simpa only [sub_self] using (tendsto_const_nhds
      (x := ∑' k : ℕ, (∑' t : ℕ, speedMeasure p μPlus μMinus (k + 1 + t)) *
        scaleStep p k)).sub houter.tendsto_sum_tsum_nat
  obtain ⟨l, hl_lt⟩ := (htend_tail.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hbound := (one_sub_altTailLaplace_le_tail hp hμ himp l).trans_lt hl_lt
  have htail_pos : 0 < μ {ω | ∑' j : ℕ, downwardHitTime (l + 1 + j) ω < ⊤} := by
    by_contra! hzero
    have hae_top : ∀ᵐ ω ∂μ, (∑' j : ℕ, downwardHitTime (l + 1 + j) ω) = ⊤ := by
      rw [ae_iff, show {ω : AltCtrwFamilySpace | ¬(∑' j : ℕ, downwardHitTime (l + 1 + j) ω) = ⊤} =
        {ω | ∑' j : ℕ, downwardHitTime (l + 1 + j) ω < ⊤} from by ext; simp [lt_top_iff_ne_top]]
      exact le_antisymm hzero bot_le
    have hint0 : ∫ ω, ennrealExpNeg (∑' j : ℕ, downwardHitTime (l + 1 + j) ω) ∂μ = 0 :=
      integral_eq_zero_of_ae (hae_top.mono fun ω hω ↦ by simp [hω])
    linarith
  have hfinite_prefix : ∀ k : ℕ, ∀ᵐ ω ∂μ, downwardHitTime (k + 1) ω < ⊤ := fun k ↦ by
    let θm : AltCtrwFamilySpace → ℝ≥0∞ := fun ω ↦ canonicalCtrwHitTimeMeas k (ω (k + 1))
    have hmeas_θ : Measurable θm :=
      (measurable_canonicalCtrwHitTimeMeas k).comp (measurable_pi_apply (k + 1))
    have hnull_k : μ {ω : AltCtrwFamilySpace | θm ω = ⊤} = 0 := by
      change μ (θm ⁻¹' {⊤}) = 0
      rw [← Measure.map_apply hmeas_θ (measurableSet_singleton ⊤),
        map_eval_infinitePi_hitTimeMeas p μPlus μMinus (k + 1) k,
        Measure.map_apply (measurable_canonicalCtrwHitTimeMeas k) (measurableSet_singleton ⊤)]
      change canonicalCtrwMeasure (Measure.dirac (k + 1)) p μPlus μMinus
        {w | canonicalCtrwHitTimeMeas k w = ⊤} = 0
      have hc : {u : ℕ → ℕ | hittingAfter (fun j w ↦ w j) {k} 0 u = ⊤} =
          {u : ℕ → ℕ | hittingAfter (fun j w ↦ w j) {k} 0 u ≠ ⊤}ᶜ := by ext; simp
      rw [canonicalCtrwMeasure_hitTimeMeas_eq_top, hc, prob_compl_eq_zero_iff
        (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0)]
      exact birthDeathKernel_recurrent_of_not_summable hp hnotsum k (k + 1)
    have hae_meas : ∀ᵐ ω ∂μ, θm ω < ⊤ := by
      rw [ae_iff, show {ω | ¬θm ω < ⊤} = {ω | θm ω = ⊤} from by ext; simp]; exact hnull_k
    filter_upwards [hae_meas, ae_eval_infinitePi_hitTime_eq_meas hp hμ (k + 1) k] with ω hm heq
    rw [downwardHitTime_def, Nat.add_sub_cancel, heq]; exact hm
  have hsub_ae : {ω : AltCtrwFamilySpace | ∑' j : ℕ, downwardHitTime (l + 1 + j) ω < ⊤} ≤ᵐ[μ]
      {ω : AltCtrwFamilySpace | altImplosionTime ω < ⊤} := by
    filter_upwards [ae_all_iff.mpr hfinite_prefix] with ω hfin htail
    have hsplit : altImplosionTime ω = (∑ k ∈ Finset.range l, downwardHitTime (k + 1) ω) +
        ∑' j : ℕ, downwardHitTime (l + 1 + j) ω := by
      let e : ℕ ≃ ↥((Finset.range l : Set ℕ)ᶜ) :=
        { toFun := fun j ↦ ⟨l + j, by simp⟩
          invFun := fun j ↦ j.1 - l
          left_inv := fun j ↦ Nat.add_sub_cancel_left l j
          right_inv := fun j ↦ Subtype.ext (Nat.add_sub_cancel' (not_lt.mp (by simpa using j.2))) }
      have he := Equiv.tsum_eq e (fun x : ↥((Finset.range l : Set ℕ)ᶜ) ↦
        downwardHitTime (x.1 + 1) ω)
      rw [altImplosionTime_def, ← sum_add_tsum_compl (Finset.range l)
        (fun k ↦ downwardHitTime (k + 1) ω), ← he]
      congr 1; exact tsum_congr fun j ↦ congrArg (fun r ↦ downwardHitTime r ω) (by
        simp only [e, Equiv.coe_fn_mk]; omega)
    rw [hsplit, ENNReal.add_lt_top]; exact ⟨ENNReal.sum_lt_top.mpr fun k _ ↦ hfin k, htail⟩
  have halt_pos : 0 < μ {ω | altImplosionTime ω < ⊤} := htail_pos.trans_le (measure_mono_ae hsub_ae)
  exact (implodesFromInfty_iff_altImplodesFromInfty hp hμ).mpr
    (by rw [altImplodesFromInfty_def]
        exact (altImplosionTime_lt_top_zero_or_one hp hμ).resolve_left halt_pos.ne')

/-! ### 3. Converse Proof (`ImplodesFromInfty → ImplosionSeriesConv`) -/

/-- Converse implication of Theorem `\ref{implosion theorem}`: `ImplodesFromInfty` implies
`ImplosionSeriesConv`. -/
theorem implosionSeriesConv_of_implodesFromInfty
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (himpl : ImplodesFromInfty p μPlus μMinus) :
    ImplosionSeriesConv p μPlus μMinus := by
  have := hμ.1; have := hμ.2.1
  have halt : AltImplodesFromInfty p μPlus μMinus :=
    (implodesFromInfty_iff_altImplodesFromInfty hp hμ).mp himpl
  rw [altImplodesFromInfty_def] at halt
  have hnot_sum : ¬ Summable (scaleStep p) := fun hsum ↦ by
    rw [altImplosionTime_lt_top_measure_zero_of_summable hp hμ hsum] at halt
    exact zero_ne_one halt
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  let f₀ : ℝ := ∫ ω, ennrealExpNeg (altImplosionTime ω) ∂μ
  have hmeas_tsum : Measurable fun ω : AltCtrwFamilySpace ↦
      ∑' k : ℕ, canonicalCtrwHitTimeMeas k (ω (k + 1)) :=
    Measurable.tsum fun k ↦
      (measurable_canonicalCtrwHitTimeMeas k).comp (measurable_pi_apply (k + 1))
  have hae_alt : ∀ᵐ ω ∂μ, altImplosionTime ω < ⊤ :=
    (mem_ae_iff_prob_eq_one₀
      ((hmeas_tsum (measurableSet_Iio : MeasurableSet (Iio (⊤ : ℝ≥0∞)))).nullMeasurableSet.congr
      ((ae_altImplosionTime_eq_tsum_meas hp hμ).mono fun ω hω ↦
        by simp [hω]))).mpr halt
  have hint_alt : Integrable (fun ω ↦ ennrealExpNeg (altImplosionTime ω)) μ :=
    integrable_ennrealExpNeg_of_aemeasurable
      (hmeas_tsum.aemeasurable.congr (ae_altImplosionTime_eq_tsum_meas hp hμ).symm)
  have hf₀_pos : 0 < f₀ := by
    refine lt_of_le_of_ne (integral_nonneg fun ω ↦ ennrealExpNeg_nonneg _) fun hzero ↦ ?_
    have hae_z : ∀ᵐ ω ∂μ, ennrealExpNeg (altImplosionTime ω) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω ↦ ennrealExpNeg_nonneg _) hint_alt).mp hzero.symm
    obtain ⟨ω, hlt, hz⟩ := (hae_alt.and hae_z).exists
    rw [ennrealExpNeg_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne] at hz
    exact (Real.exp_pos _).ne' hz
  have hf₀_le_hit : ∀ k : ℕ, f₀ ≤ hitTimeLaplace p μPlus μMinus 0 k := fun k ↦ by
    rw [hitTimeLaplace_eq_altCtrwFamily_integral hp hμ (Nat.zero_le k)]
    refine integral_mono hint_alt (integrable_ennrealExpNeg_of_aemeasurable
      (aemeasurable_sum_downwardHitTime hp hμ 0 (k - 0))) fun ω ↦ ennrealExpNeg_anti ?_
    rw [altImplosionTime_def, Nat.sub_zero]
    have heq : (∑ j ∈ Finset.range k, downwardHitTime (0 + 1 + j) ω) =
        ∑ j ∈ Finset.range k, downwardHitTime (j + 1) ω :=
      Finset.sum_congr rfl fun j _ ↦ by rw [zero_add, Nat.add_comm 1 j]
    rw [heq]
    exact sum_le_tsum (Finset.range k)
  have hsum_visit_le : ∀ N : ℕ,
      ∑ j ∈ Finset.Ioo 0 N, visitProfitWeight p μPlus μMinus 0 j ≤ 1 / f₀ := fun N ↦ by
    have hbound_r : ∀ r : ℕ, N < r →
        f₀ * ((∑ j ∈ Finset.Ioo 0 N, visitProfitWeight p μPlus μMinus 0 j) *
            ((canonicalScale p r - canonicalScale p N) / canonicalScale p r)) ≤ 1 := fun r hrN ↦ by
      have hc : ∀ k ∈ Finset.Icc 0 r,
          f₀ ≤ 1 - twoBarrierLaplaceDefect p μPlus μMinus 0 r k := fun k _ ↦ by
        rw [twoBarrierLaplaceDefect_def, sub_sub_cancel]
        exact (hf₀_le_hit k).trans (hitTimeLaplace_le_twoBarrierLaplace hμ 0 r k)
      have hcomp := (twoBarrierPoissonSum_mul_le_twoBarrierLaplaceDefect hp hμ hc
        (Nat.zero_le N) hrN.le).trans (twoBarrierLaplaceDefect_le_one 0 r N)
      have hsub_sum :
          (∑ j ∈ Finset.Ioo 0 N, visitProfitWeight p μPlus μMinus 0 j) *
              ((canonicalScale p r - canonicalScale p N) / canonicalScale p r) ≤
            twoBarrierPoissonSum p (jumpLaplaceDefect p μPlus μMinus) 0 r N := by
        rw [twoBarrierPoissonSum_jumpLaplaceDefect_eq_sum_visitProfitWeight hp]
        have hmono := (canonicalScale_strictMono hp).monotone
        have hterm_nn : ∀ j ∈ Finset.Ioo 0 r, 0 ≤
            visitProfitWeight p μPlus μMinus 0 j *
              ((canonicalScale p (min N j) - canonicalScale p 0) /
                (canonicalScale p j - canonicalScale p 0)) *
              ((canonicalScale p r - canonicalScale p (max N j)) /
                (canonicalScale p r - canonicalScale p 0)) := fun j hj ↦ by
          obtain ⟨h0j, hjr⟩ := Finset.mem_Ioo.mp hj
          exact mul_nonneg (mul_nonneg (by
            rw [visitProfitWeight_def]
            exact mul_nonneg (speedMeasure_nonneg hp hμ j) (sub_nonneg.mpr (hmono h0j.le)))
            (div_nonneg (sub_nonneg.mpr (hmono (Nat.zero_le _)))
              (sub_pos.mpr (canonicalScale_strictMono hp h0j)).le))
            (div_nonneg (sub_nonneg.mpr (hmono (max_le hrN.le hjr.le)))
              (sub_pos.mpr (canonicalScale_strictMono hp (h0j.trans hjr))).le)
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ioo_subset_Ioo le_rfl hrN.le) fun j hj _ ↦ hterm_nn j hj)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨h0j, hjN⟩ := Finset.mem_Ioo.mp hj
        rw [min_eq_right hjN.le, max_eq_left hjN.le,
          div_self (sub_pos.mpr (canonicalScale_strictMono hp h0j)).ne', mul_one,
          canonicalScale_zero, sub_zero]
      exact (mul_le_mul_of_nonneg_left hsub_sum hf₀_pos.le).trans hcomp
    have htend_ratio : Tendsto
        (fun r : ℕ ↦ (canonicalScale p r - canonicalScale p N) / canonicalScale p r)
        atTop (𝓝 1) := by
      have hdiv0 : Tendsto (fun r : ℕ ↦ 1 - canonicalScale p N / canonicalScale p r)
          atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_canonicalScale_atTop_of_not_summable hp hnot_sum))
      rw [sub_zero] at hdiv0
      refine hdiv0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hur_ne : canonicalScale p r ≠ 0 := by
        rw [← canonicalScale_zero p]; exact (canonicalScale_strictMono hp hr).ne'
      field_simp [hur_ne]
    have hle1 : f₀ * (∑ j ∈ Finset.Ioo 0 N, visitProfitWeight p μPlus μMinus 0 j) ≤ 1 := by
      refine le_of_tendsto (by simpa [mul_one] using (htend_ratio.const_mul _).const_mul f₀) ?_
      filter_upwards [eventually_gt_atTop N] with r hr; exact hbound_r r hr
    exact (le_div_iff₀' hf₀_pos).mpr hle1
  have hsum_nu : Summable (speedMeasure p μPlus μMinus) := by
    refine summable_of_sum_range_le (c := speedMeasure p μPlus μMinus 0 + 1 / f₀)
      (fun j ↦ speedMeasure_nonneg hp hμ j) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Finset.range_zero, Finset.sum_empty]
      exact add_nonneg (speedMeasure_nonneg hp hμ 0) (div_nonneg zero_le_one hf₀_pos.le)
    · have hterm0 :
          ∑ j ∈ Finset.Icc 1 n, speedMeasure p μPlus μMinus j ≤
            ∑ k ∈ Finset.Ico 0 n,
              (∑ j ∈ Finset.Icc (k + 1) n, speedMeasure p μPlus μMinus j) * scaleStep p k := by
        simpa [scaleStep_zero] using Finset.single_le_sum (f := fun k ↦
          (∑ j ∈ Finset.Icc (k + 1) n, speedMeasure p μPlus μMinus j) * scaleStep p k)
          (fun k _ ↦ mul_nonneg (Finset.sum_nonneg fun j _ ↦ speedMeasure_nonneg hp hμ j)
            (scaleStep_pos hp k).le) (Finset.mem_Ico.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn0⟩)
      have heq_sum := sum_Ioo_visitProfitWeight_eq_sum_scaleStep p μPlus μMinus 0 (n + 1)
      simp only [Nat.add_sub_cancel] at heq_sum
      have hIcc_le : ∑ j ∈ Finset.Icc 1 n, speedMeasure p μPlus μMinus j ≤ 1 / f₀ :=
        hterm0.trans (heq_sum ▸ hsum_visit_le (n + 1))
      have hsub_range : Finset.range n ⊆ insert 0 (Finset.Icc 1 n) := fun j hj ↦ by
        rcases eq_or_ne j 0 with rfl | hj0
        · exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hj0, (Finset.mem_range.mp hj).le⟩)
      calc ∑ j ∈ Finset.range n, speedMeasure p μPlus μMinus j
          ≤ ∑ j ∈ insert 0 (Finset.Icc 1 n), speedMeasure p μPlus μMinus j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_range
              fun j _ _ ↦ speedMeasure_nonneg hp hμ j
        _ = speedMeasure p μPlus μMinus 0 +
            ∑ j ∈ Finset.Icc 1 n, speedMeasure p μPlus μMinus j := Finset.sum_insert (by simp)
        _ ≤ speedMeasure p μPlus μMinus 0 + 1 / f₀ := by linarith
  have hsum_outer : Summable (fun k : ℕ ↦
      (∑' t : ℕ, speedMeasure p μPlus μMinus (k + 1 + t)) * scaleStep p k) := by
    refine summable_of_sum_range_le (c := 1 / f₀)
      (fun k ↦ mul_nonneg (tsum_nonneg fun t ↦ speedMeasure_nonneg hp hμ _)
        (scaleStep_pos hp k).le) fun K ↦ ?_
    have htend_term : ∀ k : ℕ, Tendsto (fun M : ℕ ↦
        (∑ j ∈ Finset.Icc (k + 1) (M - 1), speedMeasure p μPlus μMinus j) * scaleStep p k)
        atTop (𝓝 ((∑' t : ℕ, speedMeasure p μPlus μMinus (k + 1 + t)) * scaleStep p k)) :=
      fun k ↦ by
      refine Tendsto.mul_const _ ?_
      have hsum_k : Summable (fun t : ℕ ↦ speedMeasure p μPlus μMinus (k + 1 + t)) :=
        hsum_nu.comp_injective (add_right_injective (k + 1))
      refine (hsum_k.tendsto_sum_tsum_nat.comp (tendsto_sub_atTop_nat (k + 1))).congr' ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with M hMk
      have hIcc_eq : Finset.Icc (k + 1) (M - 1) =
          (Finset.range (M - (k + 1))).map ⟨fun t ↦ k + 1 + t, add_right_injective (k + 1)⟩ := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - (k + 1), by omega, by omega⟩,
          fun ⟨t, ht, htj⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [hIcc_eq, Finset.sum_map]; rfl
    have htend_K : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range K,
        (∑ j ∈ Finset.Icc (k + 1) (M - 1), speedMeasure p μPlus μMinus j) * scaleStep p k)
        atTop (𝓝 (∑ k ∈ Finset.range K,
          (∑' t : ℕ, speedMeasure p μPlus μMinus (k + 1 + t)) * scaleStep p k)) := by
      induction K with
      | zero => simp
      | succ K ih => simpa only [Finset.sum_range_succ] using ih.add (htend_term K)
    refine le_of_tendsto htend_K ?_
    filter_upwards [eventually_ge_atTop (K + 1)] with M hMK
    have hsub_Ico : Finset.range K ⊆ Finset.Ico 0 (M - 1) := fun k hk ↦
      Finset.mem_Ico.mpr ⟨Nat.zero_le _, by have := Finset.mem_range.mp hk; omega⟩
    calc ∑ k ∈ Finset.range K,
          (∑ j ∈ Finset.Icc (k + 1) (M - 1), speedMeasure p μPlus μMinus j) * scaleStep p k
        ≤ ∑ k ∈ Finset.Ico 0 (M - 1),
            (∑ j ∈ Finset.Icc (k + 1) (M - 1), speedMeasure p μPlus μMinus j) * scaleStep p k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun k _ _ ↦
            mul_nonneg (Finset.sum_nonneg fun j _ ↦ speedMeasure_nonneg hp hμ j)
              (scaleStep_pos hp k).le
      _ = ∑ j ∈ Finset.Ioo 0 M, visitProfitWeight p μPlus μMinus 0 j :=
          (sum_Ioo_visitProfitWeight_eq_sum_scaleStep p μPlus μMinus 0 M).symm
      _ ≤ 1 / f₀ := hsum_visit_le M
  rw [implosionSeriesConv_iff]; exact ⟨hsum_nu, hsum_outer, hnot_sum⟩

/-! ### 4. Main Implosion Theorem (`\ref{implosion theorem}`), Arbitrary Realizations, Scaling -/

/-- Main Theorem `\ref{implosion theorem}` (`\eqref{eqn: implosion condition}`): the CTRW implodes
from infinity if and only if the implosion series converges and `∑_{k=0}^∞ δ_k = ∞`. -/
theorem implodesFromInfty_iff_implosionSeriesConv
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) :
    ImplodesFromInfty p μPlus μMinus ↔ ImplosionSeriesConv p μPlus μMinus :=
  ⟨implosionSeriesConv_of_implodesFromInfty hp hμ, implodesFromInfty_of_implosionSeriesConv hp hμ⟩

/-- Alternative-construction equivalence for Theorem `\ref{implosion theorem}`:
`P(ρ_∞ < ∞) = 1 ↔ ImplosionSeriesConv p μPlus μMinus`. -/
theorem altImplodesFromInfty_iff_implosionSeriesConv
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) :
    AltImplodesFromInfty p μPlus μMinus ↔ ImplosionSeriesConv p μPlus μMinus :=
  (implodesFromInfty_iff_altImplodesFromInfty hp hμ).symm.trans
    (implodesFromInfty_iff_implosionSeriesConv hp hμ)

/-- Non-implosion dichotomy (`\eqref{eqn: no implosion condition}`):
`P(ρ_∞ < ∞) = 0 ↔ ¬ ImplosionSeriesConv p μPlus μMinus`. -/
theorem altImplosionTime_lt_top_eq_zero_iff_not_implosionSeriesConv
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) :
    altCtrwFamilyMeasure p μPlus μMinus {ω | altImplosionTime ω < ⊤} = 0 ↔
      ¬ ImplosionSeriesConv p μPlus μMinus := by
  rw [← altImplodesFromInfty_iff_implosionSeriesConv hp hμ, altImplodesFromInfty_def]
  rcases altImplosionTime_lt_top_zero_or_one hp hμ with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Arbitrary-realization formulation of Theorem `\ref{implosion theorem}` for any family of
birth-and-death CTRWs starting at `i ∈ ℕ`. -/
theorem ctrw_implodesFromInfty_iff
    {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus)
    {X : ∀ i, ℕ → Ω i → ℕ} {τPlus τMinus : ∀ i, ℕ → ℕ → Ω i → ℝ}
    (hctrw : ∀ i, IsBirthDeathCTRW (P i) (Measure.dirac i) p μPlus μMinus
      (X i) (τPlus i) (τMinus i)) :
    Tendsto (fun C : ℝ ↦ ⨆ i : ℕ,
        (P i).real {ω | ENNReal.ofReal C < ctrwHitTime (X i) (τPlus i) (τMinus i) 0 ω})
      atTop (𝓝 0) ↔ ImplosionSeriesConv p μPlus μMinus := by
  simp_rw [fun i ↦ (hctrw i).probReal_ctrwHitTime_zero_gt hμ]
  exact implodesFromInfty_iff_implosionSeriesConv hp hμ

/-- For any initial distribution `ν₀` and arbitrary CTRW realization satisfying
`IsBirthDeathCTRW`, `ImplosionSeriesConv` implies `P(σ_0 > C) → 0` as `C → ∞`. -/
theorem IsBirthDeathCTRW.tendsto_probReal_ctrwHitTime_zero_gt_zero_of_implosionSeriesConv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν₀ : Measure ℕ}
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus)
    (himp : ImplosionSeriesConv p μPlus μMinus) :
    Tendsto (fun C : ℝ ↦ P.real {ω | ENNReal.ofReal C < ctrwHitTime X τPlus τMinus 0 ω})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  have := hμ.1; have := hμ.2.1
  have himp_lim := implodesFromInfty_of_implosionSeriesConv hp hμ himp
  have hle_sup : ∀ C : ℝ,
      P.real {ω | ENNReal.ofReal C < ctrwHitTime X τPlus τMinus 0 ω} ≤
        ⨆ i : ℕ, (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).real
          {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω} := fun C ↦ by
    rw [h.probReal_ctrwHitTime_zero_gt hμ C]
    let E : Set CanonicalCtrwSpace := {ω | ENNReal.ofReal C < canonicalCtrwHitTimeMeas 0 ω}
    have hE : MeasurableSet E := (measurable_canonicalCtrwHitTimeMeas 0) measurableSet_Ioi
    have hcongr : ∀ (μ₀ : Measure ℕ) [IsProbabilityMeasure μ₀],
        canonicalCtrwMeasure μ₀ p μPlus μMinus
          {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω} =
        canonicalCtrwMeasure μ₀ p μPlus μMinus E := fun μ₀ _ ↦
      measure_congr ((ae_canonicalCtrwHitTime_eq_meas_of_wait hμ 0).mono fun ω hω ↦
        by simp [E, hω])
    have hmeas_le :
        canonicalCtrwMeasure ν₀ p μPlus μMinus {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω} ≤
          ⨆ j : ℕ, canonicalCtrwMeasure (Measure.dirac j) p μPlus μMinus
            {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω} := by
      rw [hcongr ν₀, canonicalCtrwMeasure_apply_eq_lintegral ν₀ p hμ hE]
      calc ∫⁻ i, canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus E ∂ν₀
          ≤ ∫⁻ _, (⨆ j : ℕ, canonicalCtrwMeasure (Measure.dirac j) p μPlus μMinus
              {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω}) ∂ν₀ :=
            lintegral_mono fun i ↦ by
              rw [← hcongr (Measure.dirac i)]
              exact le_iSup (fun j : ℕ ↦ canonicalCtrwMeasure (Measure.dirac j) p μPlus μMinus
                {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω}) i
        _ = ⨆ j : ℕ, canonicalCtrwMeasure (Measure.dirac j) p μPlus μMinus
              {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω} := by
            rw [lintegral_const, measure_univ, mul_one]
    have hsup_ne : (⨆ j : ℕ, canonicalCtrwMeasure (Measure.dirac j) p μPlus μMinus
        {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω}) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun j ↦ prob_le_one)
    simp only [Measure.real_def]
    exact (ENNReal.toReal_mono hsup_ne hmeas_le).trans_eq
      (ENNReal.toReal_iSup fun j ↦ measure_ne_top _ _)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle_sup himp_lim

/-- For any initial distribution `ν₀` and arbitrary CTRW realization satisfying
`IsBirthDeathCTRW`, `ImplosionSeriesConv` implies `P(σ_0 < ∞) = 1`. -/
theorem IsBirthDeathCTRW.prob_ctrwHitTime_zero_lt_top_of_implosionSeriesConv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν₀ : Measure ℕ}
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus)
    (himp : ImplosionSeriesConv p μPlus μMinus) :
    P {ω | ctrwHitTime X τPlus τMinus 0 ω < ⊤} = 1 := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  have := hμ.1; have := hμ.2.1
  obtain ⟨_, _, hnotsum⟩ := (implosionSeriesConv_iff p μPlus μMinus).mp himp
  let E : Set CanonicalCtrwSpace := {ω | canonicalCtrwHitTimeMeas 0 ω < ⊤}
  have hE : MeasurableSet E := (measurable_canonicalCtrwHitTimeMeas 0) measurableSet_Iio
  change P ((ctrwHitTime X τPlus τMinus 0) ⁻¹' Iio ⊤) = 1
  rw [← Measure.map_apply_of_aemeasurable (h.aemeasurable_ctrwHitTime hμ 0) measurableSet_Iio,
    h.map_ctrwHitTime hμ 0,
    Measure.map_apply_of_aemeasurable (aemeasurable_canonicalCtrwHitTime hμ 0) measurableSet_Iio]
  have hcongr : ∀ (μ₀ : Measure ℕ) [IsProbabilityMeasure μ₀],
      canonicalCtrwMeasure μ₀ p μPlus μMinus {ω | canonicalCtrwHitTime 0 ω < ⊤} =
        canonicalCtrwMeasure μ₀ p μPlus μMinus E := fun μ₀ _ ↦
    measure_congr ((ae_canonicalCtrwHitTime_eq_meas_of_wait hμ 0).mono fun ω hω ↦
      by simp [E, hω])
  change canonicalCtrwMeasure ν₀ p μPlus μMinus {ω | canonicalCtrwHitTime 0 ω < ⊤} = 1
  rw [hcongr ν₀, canonicalCtrwMeasure_apply_eq_lintegral ν₀ p hμ hE]
  have heq1 : ∀ i : ℕ, canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus E = 1 := fun i ↦ by
    rw [← hcongr (Measure.dirac i)]
    exact canonicalCtrwHitTime_lt_top_of_not_summable hp hμ hnotsum 0 i
  simp_rw [heq1, lintegral_const, measure_univ, mul_one]

/-- Section 3 Remark (lines 202–204): scaling all waiting times by `λ > 0` leaves implosion
from infinity invariant. -/
theorem implodesFromInfty_scaleMul_iff
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) {lam : ℝ} (hlam : 0 < lam) :
    ImplodesFromInfty p (fun i ↦ (μPlus i).map (lam * ·))
        (fun i ↦ (μMinus i).map (lam * ·)) ↔
      ImplodesFromInfty p μPlus μMinus := by
  rw [implodesFromInfty_iff_implosionSeriesConv hp (waitingLawsValid_scaleMul hμ hlam),
    implodesFromInfty_iff_implosionSeriesConv hp hμ,
    implosionSeriesConv_scaleWait_iff hp hμ hlam]

/-- Section 3.1 diffusion comparison: implosion from infinity holds iff the discrete diffusion
speed/scale condition holds at any base point `x₀ ≥ 1`. -/
theorem implodesFromInfty_iff_diffusion
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) {x₀ : ℕ} (hx₀ : 1 ≤ x₀) :
    ImplodesFromInfty p μPlus μMinus ↔
      Summable (speedMeasure p μPlus μMinus) ∧
        Summable (fun k : ℕ ↦
          (∑' i : ℕ, speedMeasure p μPlus μMinus (k + x₀ + 1 + i)) *
            (diffusionScale p (k + x₀ + 1) - diffusionScale p (k + x₀))) ∧
        Tendsto (diffusionScale p) atTop atTop :=
  (implodesFromInfty_iff_implosionSeriesConv hp hμ).trans
    (implosionSeriesConv_iff_diffusion hp hx₀)

/-! ### 5. Non-Vacuous Domain Instantiations -/

/-- The concrete left-biased geometric Markov CTRW (`p_i = 1/4`, `a_i = 2^i`) implodes from
infinity. -/
theorem implodesFromInfty_exampleRatesImplosive :
    ImplodesFromInfty exampleRatesImplosive
      (fun i ↦ expMeasure (exampleRatesGeom i))
      (fun i ↦ expMeasure (exampleRatesGeom i)) :=
  (implodesFromInfty_iff_implosionSeriesConv birthDeathRatesValid_exampleRatesImplosive
    waitingLawsValid_exampleRatesGeom).mpr implosionSeriesConv_exampleRatesImplosive

/-- The concrete right-biased geometric Markov CTRW (`p_i = 3/4`, `a_i = 2^i`) does not implode
from infinity. -/
theorem not_implodesFromInfty_exampleRatesExplosive :
    ¬ ImplodesFromInfty exampleRatesExplosive
      (fun i ↦ expMeasure (exampleRatesGeom i))
      (fun i ↦ expMeasure (exampleRatesGeom i)) := by
  rw [implodesFromInfty_iff_implosionSeriesConv birthDeathRatesValid_exampleRatesExplosive
    waitingLawsValid_exampleRatesGeom]
  exact not_implosionSeriesConv_exampleRatesExplosive

/-- For the concrete explosive Markov CTRW (`p_i = 3/4`, `a_i = 2^i`), the downward cascade
time from infinity is infinite almost surely (`P(ρ_∞ < ∞) = 0`). -/
theorem altImplosionTime_lt_top_exampleRatesExplosive :
    altCtrwFamilyMeasure exampleRatesExplosive
      (fun i ↦ expMeasure (exampleRatesGeom i))
      (fun i ↦ expMeasure (exampleRatesGeom i))
      {ω | altImplosionTime ω < ⊤} = 0 :=
  (altImplosionTime_lt_top_eq_zero_iff_not_implosionSeriesConv
    birthDeathRatesValid_exampleRatesExplosive waitingLawsValid_exampleRatesGeom).mpr
    not_implosionSeriesConv_exampleRatesExplosive

end Papers.arxiv_2511_11076
