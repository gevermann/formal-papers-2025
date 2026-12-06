module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dietmar Ferger, "Epi-convergence in distribution of normal integrands with applications to sets
of epsilon-optimal solutions", arXiv:2507.16297 (v1), https://arxiv.org/abs/2507.16297. Original
paper copyright (c) 2025 Dietmar Ferger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2507_16297.EpiSpace
public import Papers.arxiv_2507_16297.FellTopology

import Mathlib.Topology.TietzeExtension

/-!
# Weak Convergence in the Epi-Topology and Normal Integrands (Section 3 and Appendix)

This module formalizes Section 3 and the Appendix (Lemma 2) of Dietmar Ferger,
*"Epi-convergence in distribution of normal integrands with applications to sets of epsilon-optimal
solutions"* (`arXiv:2507.16297v1`), under standard Lean axioms:

1. **Appendix Lemma 2**
   (`Papers.arxiv_2507_16297.isContinuitySet_map_toChabautyEpigraph_closedBall_iff`):
   for `Q = P.map EpiLSC.toChabautyEpigraph` on `(E × ℝ, d × u)` (with `d` proper on `E`), a closed
   ball `closedBall (x, α) r` (`r > 0`) is a `Q`-continuity set if and only if
   `P {f | infOnSet (closedBall x r) f ≤ r + α} =`
   `P {f | infOnSet (interior (closedBall x r)) f < r + α}`.
2. **Lemma 1 and `limsup` direction counterexamples**:
   open-set `liminf` lower bounds (`tendstoTopsoe_le_liminf_iInter_infOnSet_lt`,
   `tendstoTopsoe_le_liminf_iInter_gt_infOnSet`), the true closed-set `limsup`
   upper bounds (`tendstoTopsoe_limsup_iInter_infOnSet_le_le`,
   `tendstoTopsoe_limsup_iInter_le_infOnSet_le`), and explicit counterexamples on
   `ℝ` showing that the reversed `≥` inequalities printed in lines 383–387 fail even for
   deterministic convergent sequences (`not_limsup_ge_infOnSet_le_witness`,
   `not_limsup_ge_le_infOnSet_witness`).
3. **Proposition 2**
   (`Papers.arxiv_2507_16297.tendsto_iInter_infOnSet_le_of_tendstoTopsoe`,
   `Papers.arxiv_2507_16297.tendsto_iInter_gt_infOnSet_of_tendstoTopsoe`):
   continuity-set limits for `infOnSet (K j) ≤ a j` and `a j < infOnSet (K j)` along arbitrary
   filters.
4. **Theorem 3 and normal-integrand reformulation**
   (`Papers.arxiv_2507_16297.tendsto_epiLSC_iff_forall_ball_le`,
   `Papers.arxiv_2507_16297.tendsto_epiLSC_iff_forall_ball_gt`,
   `Papers.arxiv_2507_16297.tendsto_epiLSC_iff_forall_ball_le_vaughan`,
   `Papers.arxiv_2507_16297.tendstoInDistribution_epiLSC_iff`,
   `Papers.arxiv_2507_16297.tendstoInDistribution_epiLSC_iff_epi`):
   necessary and sufficient countable-basis characterization of weak convergence on
   `(EpiLSC E, τ_e)` via Attouch's homeomorphism and Theorem 1, normal-integrand
   formulation, Remark 1 (`Z_i →_D Z` iff `epi(Z_i) →_D epi(Z)`), and
   Remark 2 on discrete two-point spaces vs normed spaces.

## Main declarations

- `Papers.arxiv_2507_16297.isContinuitySet_map_toChabautyEpigraph_closedBall_iff`: Appendix Lemma 2.
- `Papers.arxiv_2507_16297.tendstoTopsoe_le_liminf_iInter_infOnSet_lt`,
  `Papers.arxiv_2507_16297.tendstoTopsoe_le_liminf_iInter_gt_infOnSet`,
  `Papers.arxiv_2507_16297.tendstoTopsoe_limsup_iInter_infOnSet_le_le`,
  `Papers.arxiv_2507_16297.tendstoTopsoe_limsup_iInter_le_infOnSet_le`: Portmanteau bounds of
  Lemma 1 (corrected `≤` direction for the two `limsup` bounds).
- `Papers.arxiv_2507_16297.not_limsup_ge_infOnSet_le_witness`,
  `Papers.arxiv_2507_16297.not_limsup_ge_le_infOnSet_witness`: Lean counterexamples on `ℝ` for the
  `≥` inequalities printed in lines 383–387 of `arXiv:2507.16297v1`.
- `Papers.arxiv_2507_16297.tendsto_iInter_infOnSet_le_of_tendstoTopsoe`,
  `Papers.arxiv_2507_16297.tendsto_iInter_gt_infOnSet_of_tendstoTopsoe`: Proposition 2.
- `Papers.arxiv_2507_16297.epiGoodBallRadii`, `Papers.arxiv_2507_16297.epiGoodBallRadii_def`,
  `Papers.arxiv_2507_16297.measure_iInter_closedBall_le_eq_interior`,
  `Papers.arxiv_2507_16297.measure_iInter_gt_closedBall_eq_interior`,
  `Papers.arxiv_2507_16297.tendsto_epiLSC_iff_forall_ball_le`,
  `Papers.arxiv_2507_16297.tendsto_epiLSC_iff_forall_ball_gt`,
  `Papers.arxiv_2507_16297.tendsto_epiLSC_iff_forall_ball_le_vaughan`: Theorem 3.
- `Papers.arxiv_2507_16297.tendstoInDistribution_epiLSC_iff`,
  `Papers.arxiv_2507_16297.tendstoInDistribution_epiLSC_iff_epi`: normal-integrand
  characterization and Remark 1.
- `Papers.arxiv_2507_16297.not_interior_closedBall_subset_ball_bool`,
  `Papers.arxiv_2507_16297.interior_closedBall_eq_ball_normed`: Remark 2.

## Source correspondence

In `Epi_convergence_in_distribution.tex` (`arXiv:2507.16297v1`):
- Section 3, lines 377–388 (Lemma 1):
  `Papers.arxiv_2507_16297.tendstoTopsoe_le_liminf_iInter_infOnSet_lt`,
  `Papers.arxiv_2507_16297.tendstoTopsoe_le_liminf_iInter_gt_infOnSet`,
  `Papers.arxiv_2507_16297.tendstoTopsoe_limsup_iInter_infOnSet_le_le`,
  `Papers.arxiv_2507_16297.tendstoTopsoe_limsup_iInter_le_infOnSet_le`.
- Section 3, lines 397–424 (Proposition 2):
  `Papers.arxiv_2507_16297.tendsto_iInter_infOnSet_le_of_tendstoTopsoe`,
  `Papers.arxiv_2507_16297.tendsto_iInter_gt_infOnSet_of_tendstoTopsoe`.
- Section 3, lines 430–498 (Theorem 3, normal integrands):
  `Papers.arxiv_2507_16297.tendsto_epiLSC_iff_forall_ball_le`,
  `Papers.arxiv_2507_16297.tendsto_epiLSC_iff_forall_ball_gt`,
  `Papers.arxiv_2507_16297.tendsto_epiLSC_iff_forall_ball_le_vaughan`,
  `Papers.arxiv_2507_16297.tendstoInDistribution_epiLSC_iff`.
- Section 3, lines 500–512 (Remarks 1 and 2):
  `Papers.arxiv_2507_16297.tendstoInDistribution_epiLSC_iff_epi`,
  `Papers.arxiv_2507_16297.not_interior_closedBall_subset_ball_bool`,
  `Papers.arxiv_2507_16297.interior_closedBall_eq_ball_normed`.
- Appendix, lines 723–773 (Lemma 2):
  `Papers.arxiv_2507_16297.isContinuitySet_map_toChabautyEpigraph_closedBall_iff`.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2507_16297

open TopologicalSpace TopologicalSpace.ChabautyCloseds ChabautyCloseds EpiLSC

/-! ### 1. Appendix Lemma 2 on `E × ℝ` -/

section ContinuitySetAppendix

/-- **Closed-ball continuity characterization on `E × ℝ` (Appendix Lemma 2)**:
for a probability measure `P` on `EpiLSC E` and pushforward `Q = P.map EpiLSC.toChabautyEpigraph`
into `ChabautyCloseds (E × ℝ)` (where `E × ℝ` carries the max metric `Prod.metricSpaceMax` and
`E` is proper), `closedBall (x, α) r` (`r > 0`) is a `Q`-continuity set if and only if
`P {f | infOnSet (closedBall x r) f ≤ r + α} =`
`P {f | infOnSet (interior (closedBall x r)) f < r + α}`. -/
theorem isContinuitySet_map_toChabautyEpigraph_closedBall_iff {E : Type*} [MetricSpace E]
    [ProperSpace E] (P : ProbabilityMeasure (EpiLSC E))
    (x : E) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    IsContinuitySet (P.map (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)))
        (Metric.closedBall (x, α) r) ↔
      (P : Measure (EpiLSC E))
          {f : EpiLSC E | infOnSet (Metric.closedBall x r) f ≤ ((r + α : ℝ) : EReal)} =
        (P : Measure (EpiLSC E))
          {f : EpiLSC E |
            infOnSet (interior (Metric.closedBall x r)) f < ((r + α : ℝ) : EReal)} := by
  let Q : ProbabilityMeasure (ChabautyCloseds (E × ℝ)) := P.map EpiLSC.toChabautyEpigraph
  have hK_comp : IsCompact (Metric.closedBall (x, α) r) := isCompact_closedBall (x, α) r
  have hQ_cont : IsContinuitySet Q (Metric.closedBall (x, α) r) ↔
      (Q : Measure (ChabautyCloseds (E × ℝ))) (chabautyHit (Metric.closedBall (x, α) r)) =
        (Q : Measure (ChabautyCloseds (E × ℝ)))
          (chabautyHit (interior (Metric.closedBall (x, α) r))) :=
    isContinuitySet_iff_measure_hit_eq hK_comp
  have hrect_closed :
      Metric.closedBall (x, α) r = Metric.closedBall x r ×ˢ Set.Icc (α - r) (α + r) := by
    rw [← closedBall_prod_same x α r, Real.closedBall_eq_Icc]
  have hrect_int :
      interior (Metric.closedBall (x, α) r) =
        interior (Metric.closedBall x r) ×ˢ Set.Ioo (α - r) (α + r) := by
    rw [hrect_closed, interior_prod_eq, interior_Icc]
  have hmeas : Measurable (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)) :=
    EpiLSC.continuous_toChabautyEpigraph.measurable
  have h_pre_closed :
      EpiLSC.toChabautyEpigraph ⁻¹' chabautyHit (Metric.closedBall (x, α) r) =
        {f : EpiLSC E | infOnSet (Metric.closedBall x r) f ≤ ((r + α : ℝ) : EReal)} := by
    ext f
    rw [mem_preimage, mem_chabautyHit, EpiLSC.coe_toChabautyEpigraph, hrect_closed,
      epigraph_inter_prod_Icc_nonempty_iff (isCompact_closedBall x r) (by linarith : α - r ≤ α + r),
      add_comm α r, mem_ofPred_eq]
  have h_pre_int :
      EpiLSC.toChabautyEpigraph ⁻¹' chabautyHit (interior (Metric.closedBall (x, α) r)) =
        {f : EpiLSC E |
          infOnSet (interior (Metric.closedBall x r)) f < ((r + α : ℝ) : EReal)} := by
    ext f
    rw [mem_preimage, mem_chabautyHit, EpiLSC.coe_toChabautyEpigraph, hrect_int,
      epigraph_inter_prod_Ioo_nonempty_iff (by linarith : α - r < α + r), add_comm α r,
      mem_ofPred_eq]
  have h_lhs : (Q : Measure (ChabautyCloseds (E × ℝ))) (chabautyHit (Metric.closedBall (x, α) r)) =
      (P : Measure (EpiLSC E))
        {f : EpiLSC E | infOnSet (Metric.closedBall x r) f ≤ ((r + α : ℝ) : EReal)} := by
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_apply hmeas (isClosed_chabautyHit hK_comp).measurableSet, h_pre_closed]
  have h_rhs :
      (Q : Measure (ChabautyCloseds (E × ℝ)))
          (chabautyHit (interior (Metric.closedBall (x, α) r))) =
        (P : Measure (EpiLSC E))
          {f : EpiLSC E |
            infOnSet (interior (Metric.closedBall x r)) f < ((r + α : ℝ) : EReal)} := by
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_apply hmeas (isOpen_chabautyHit isOpen_interior).measurableSet, h_pre_int]
  rw [hQ_cont, h_lhs, h_rhs]

end ContinuitySetAppendix

/-! ### 2. Necessary Portmanteau bounds (Lemma 1) and `limsup` direction counterexamples -/

section PortmanteauBounds

variable {ι E : Type*} [TopologicalSpace E]

/-- **Open-infimum lower bound (Lemma 1)**: if `Ps → P` in Topsøe weak convergence on
`(EpiLSC E, τ_e)`, then for finitely many open sets `G j` and real thresholds `a j`,
`P (⋂ j, {f | infOnSet (G j) f < a j}) ≤`
`liminf (fun i ↦ Ps i (⋂ j, {f | infOnSet (G j) f < a j}))`. -/
theorem tendstoTopsoe_le_liminf_iInter_infOnSet_lt {Ps : ι → ProbabilityMeasure (EpiLSC E)}
    {l : Filter ι} {P : ProbabilityMeasure (EpiLSC E)} (hP : TendstoTopsoe Ps l P)
    {m : ℕ} (G : Fin m → Set E) (hG : ∀ j, IsOpen (G j)) (a : Fin m → ℝ) :
    (P : Measure (EpiLSC E)) (⋂ j, {f : EpiLSC E | infOnSet (G j) f < (a j : EReal)}) ≤
      l.liminf fun i ↦
        (Ps i : Measure (EpiLSC E)) (⋂ j, {f : EpiLSC E | infOnSet (G j) f < (a j : EReal)}) :=
  hP _ (isOpen_iInter_of_finite fun j ↦ isOpen_infOnSet_lt_of_isOpen (hG j) (a j))

/-- **Compact-infimum lower bound (Lemma 1)**: if `Ps → P` in Topsøe weak convergence on
`(EpiLSC E, τ_e)`, then for finitely many compact sets `K j` and real thresholds `a j`,
`P (⋂ j, {f | a j < infOnSet (K j) f}) ≤`
`liminf (fun i ↦ Ps i (⋂ j, {f | a j < infOnSet (K j) f}))`. -/
theorem tendstoTopsoe_le_liminf_iInter_gt_infOnSet {Ps : ι → ProbabilityMeasure (EpiLSC E)}
    {l : Filter ι} {P : ProbabilityMeasure (EpiLSC E)} (hP : TendstoTopsoe Ps l P)
    {m : ℕ} (K : Fin m → Set E) (hK : ∀ j, IsCompact (K j)) (a : Fin m → ℝ) :
    (P : Measure (EpiLSC E)) (⋂ j, {f : EpiLSC E | (a j : EReal) < infOnSet (K j) f}) ≤
      l.liminf fun i ↦
        (Ps i : Measure (EpiLSC E)) (⋂ j, {f : EpiLSC E | (a j : EReal) < infOnSet (K j) f}) :=
  hP _ (isOpen_iInter_of_finite fun j ↦ isOpen_gt_infOnSet_of_isCompact (hK j) (a j))

/-- **Compact-infimum upper bound (corrected Lemma 1)**: if `Ps → P` weakly on
`(EpiLSC E, τ_e)`, then for finitely many compact sets `K j` and real thresholds `a j`,
`limsup (fun i ↦ Ps i (⋂ j, {f | infOnSet (K j) f ≤ a j})) ≤`
`P (⋂ j, {f | infOnSet (K j) f ≤ a j})`. -/
theorem tendstoTopsoe_limsup_iInter_infOnSet_le_le {Ps : ι → ProbabilityMeasure (EpiLSC E)}
    {l : Filter ι} {P : ProbabilityMeasure (EpiLSC E)} (hP : TendstoTopsoe Ps l P)
    {m : ℕ} (K : Fin m → Set E) (hK : ∀ j, IsCompact (K j)) (a : Fin m → ℝ) :
    l.limsup (fun i ↦
        (Ps i : Measure (EpiLSC E)) (⋂ j, {f : EpiLSC E | infOnSet (K j) f ≤ (a j : EReal)})) ≤
      (P : Measure (EpiLSC E)) (⋂ j, {f : EpiLSC E | infOnSet (K j) f ≤ (a j : EReal)}) :=
  (tendstoTopsoe_iff_forall_isClosed_limsup_le.mp hP) _
    (isClosed_iInter fun j ↦ isClosed_infOnSet_le_of_isCompact (hK j) (a j))

/-- **Open-infimum upper bound (corrected Lemma 1)**: if `Ps → P` weakly on
`(EpiLSC E, τ_e)`, then for finitely many open sets `G j` and real thresholds `a j`,
`limsup (fun i ↦ Ps i (⋂ j, {f | a j ≤ infOnSet (G j) f})) ≤`
`P (⋂ j, {f | a j ≤ infOnSet (G j) f})`. -/
theorem tendstoTopsoe_limsup_iInter_le_infOnSet_le {Ps : ι → ProbabilityMeasure (EpiLSC E)}
    {l : Filter ι} {P : ProbabilityMeasure (EpiLSC E)} (hP : TendstoTopsoe Ps l P)
    {m : ℕ} (G : Fin m → Set E) (hG : ∀ j, IsOpen (G j)) (a : Fin m → ℝ) :
    l.limsup (fun i ↦
        (Ps i : Measure (EpiLSC E)) (⋂ j, {f : EpiLSC E | (a j : EReal) ≤ infOnSet (G j) f})) ≤
      (P : Measure (EpiLSC E)) (⋂ j, {f : EpiLSC E | (a j : EReal) ≤ infOnSet (G j) f}) :=
  (tendstoTopsoe_iff_forall_isClosed_limsup_le.mp hP) _
    (isClosed_iInter fun j ↦ isClosed_ge_infOnSet_of_isOpen (hG j) (a j))

end PortmanteauBounds

section ErrataCounterexamples

/-- **Counterexample to the reversed `≥` inequality printed in Lemma 1 (line 384 of
`arXiv:2507.16297v1`)**: on `ℝ`, the deterministic sequence `P_n = δ_{const (1 / (n + 1))}`
converges weakly in `(EpiLSC ℝ, τ_e)` to `P = δ_{const 0}`. Yet for compact `K = {0}` and threshold
`a = 0`, `P_n {I_K ≤ 0} = 0` for all `n`, so `limsup P_n {I_K ≤ 0} = 0 < 1 = P {I_K ≤ 0}`. -/
theorem not_limsup_ge_infOnSet_le_witness :
    let Pₙ : ℕ → ProbabilityMeasure (EpiLSC ℝ) :=
      fun n ↦ diracProba (EpiLSC.const (((1 / ((n : ℝ) + 1) : ℝ) : EReal)))
    let P : ProbabilityMeasure (EpiLSC ℝ) := diracProba (EpiLSC.const (0 : EReal))
    Tendsto Pₙ atTop (𝓝 P) ∧
      ¬ (P : Measure (EpiLSC ℝ)) {f : EpiLSC ℝ | infOnSet ({(0 : ℝ)} : Set ℝ) f ≤ (0 : EReal)} ≤
          atTop.limsup (fun n ↦
            (Pₙ n : Measure (EpiLSC ℝ))
              {f : EpiLSC ℝ | infOnSet ({(0 : ℝ)} : Set ℝ) f ≤ (0 : EReal)}) := by
  intro Pₙ P
  have hconst_tend : Tendsto (fun n : ℕ ↦ (EpiLSC.const (((1 / ((n : ℝ) + 1) : ℝ) : EReal)) :
      EpiLSC ℝ)) atTop (𝓝 (EpiLSC.const (0 : EReal))) := by
    rw [tendsto_atTop_iff_tendstoGamma]
    have hzero : TauCeti.TendstoGamma (fun _ : ℕ ↦ (fun _ : ℝ ↦ (0 : EReal)))
        (fun _ : ℝ ↦ (0 : EReal)) := lowerSemicontinuous_const.tendstoGamma_const
    have hadd := hzero.add_tendsto
      (g := fun (n : ℕ) (_ : ℝ) ↦ 1 / ((n : ℝ) + 1)) (g₀ := fun _ : ℝ ↦ (0 : ℝ))
      (fun _ _ _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [EpiLSC.const_apply, zero_add, EReal.coe_zero] using hadd
  have hP_tend : Tendsto Pₙ atTop (𝓝 P) :=
    (continuous_diracProba.tendsto (EpiLSC.const (0 : EReal))).comp hconst_tend
  refine ⟨hP_tend, fun hge ↦ ?_⟩
  let S : Set (EpiLSC ℝ) := {f : EpiLSC ℝ | infOnSet ({(0 : ℝ)} : Set ℝ) f ≤ (0 : EReal)}
  have hS_closed : IsClosed S := isClosed_infOnSet_le_of_isCompact isCompact_singleton 0
  have hP_val : (P : Measure (EpiLSC ℝ)) S = 1 := by
    change (diracProba (EpiLSC.const (0 : EReal))).toMeasure S = 1
    rw [diracProba_toMeasure_apply' _ hS_closed.measurableSet]
    have hmem : EpiLSC.const (0 : EReal) ∈ S := by simp [S]
    simp [Set.indicator, hmem]
  have hPn_val : ∀ n : ℕ, (Pₙ n : Measure (EpiLSC ℝ)) S = 0 := fun n ↦ by
    change (diracProba (EpiLSC.const (((1 / ((n : ℝ) + 1) : ℝ) : EReal)))).toMeasure S = 0
    rw [diracProba_toMeasure_apply' _ hS_closed.measurableSet]
    have hnot : EpiLSC.const (((1 / ((n : ℝ) + 1) : ℝ) : EReal)) ∉ S := by
      simp only [S, mem_ofPred_eq, infOnSet_singleton, EpiLSC.const_apply, not_le]
      exact EReal.coe_lt_coe_iff.mpr (by positivity)
    rw [one_div] at hnot
    simp [Set.indicator, hnot]
  change (P : Measure (EpiLSC ℝ)) S ≤ atTop.limsup (fun n ↦ (Pₙ n : Measure (EpiLSC ℝ)) S) at hge
  simp_rw [hPn_val, limsup_const] at hge
  rw [hP_val] at hge
  exact one_ne_zero (le_zero_iff.mp hge)

/-- **Counterexample to the reversed `≥` inequality printed in Lemma 1 (line 386 of
`arXiv:2507.16297v1`)**: on `ℝ`, the deterministic sequence `P_n = δ_{const (-(1 / (n + 1)))}`
converges weakly in `(EpiLSC ℝ, τ_e)` to `P = δ_{const 0}`. Yet for open `G = univ` and threshold
`a = 0`, `P_n {0 ≤ I_G} = 0` for all `n`, so `limsup P_n {0 ≤ I_G} = 0 < 1 = P {0 ≤ I_G}`. -/
theorem not_limsup_ge_le_infOnSet_witness :
    let Pₙ : ℕ → ProbabilityMeasure (EpiLSC ℝ) :=
      fun n ↦ diracProba (EpiLSC.const (((-(1 / ((n : ℝ) + 1)) : ℝ) : EReal)))
    let P : ProbabilityMeasure (EpiLSC ℝ) := diracProba (EpiLSC.const (0 : EReal))
    Tendsto Pₙ atTop (𝓝 P) ∧
      ¬ (P : Measure (EpiLSC ℝ)) {f : EpiLSC ℝ | (0 : EReal) ≤ infOnSet (univ : Set ℝ) f} ≤
          atTop.limsup (fun n ↦
            (Pₙ n : Measure (EpiLSC ℝ))
              {f : EpiLSC ℝ | (0 : EReal) ≤ infOnSet (univ : Set ℝ) f}) := by
  intro Pₙ P
  have hconst_tend : Tendsto (fun n : ℕ ↦ (EpiLSC.const (((-(1 / ((n : ℝ) + 1)) : ℝ) : EReal)) :
      EpiLSC ℝ)) atTop (𝓝 (EpiLSC.const (0 : EReal))) := by
    rw [tendsto_atTop_iff_tendstoGamma]
    have hzero : TauCeti.TendstoGamma (fun _ : ℕ ↦ (fun _ : ℝ ↦ (0 : EReal)))
        (fun _ : ℝ ↦ (0 : EReal)) := lowerSemicontinuous_const.tendstoGamma_const
    have hadd := hzero.add_tendsto
      (g := fun (n : ℕ) (_ : ℝ) ↦ -((1 : ℝ) / ((n : ℝ) + 1))) (g₀ := fun _ : ℝ ↦ (0 : ℝ))
      (fun _ _ _ ↦ by
        simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
    simpa only [EpiLSC.const_apply, zero_add, EReal.coe_zero] using hadd
  have hP_tend : Tendsto Pₙ atTop (𝓝 P) :=
    (continuous_diracProba.tendsto (EpiLSC.const (0 : EReal))).comp hconst_tend
  refine ⟨hP_tend, fun hge ↦ ?_⟩
  let S : Set (EpiLSC ℝ) := {f : EpiLSC ℝ | (0 : EReal) ≤ infOnSet (univ : Set ℝ) f}
  have hS_closed : IsClosed S := isClosed_ge_infOnSet_of_isOpen isOpen_univ 0
  have hP_val : (P : Measure (EpiLSC ℝ)) S = 1 := by
    change (diracProba (EpiLSC.const (0 : EReal))).toMeasure S = 1
    rw [diracProba_toMeasure_apply' _ hS_closed.measurableSet]
    have hmem : EpiLSC.const (0 : EReal) ∈ S := by simp [S]
    simp [Set.indicator, hmem]
  have hPn_val : ∀ n : ℕ, (Pₙ n : Measure (EpiLSC ℝ)) S = 0 := fun n ↦ by
    change (diracProba (EpiLSC.const (((-(1 / ((n : ℝ) + 1)) : ℝ) : EReal)))).toMeasure S = 0
    rw [diracProba_toMeasure_apply' _ hS_closed.measurableSet]
    have hnot : EpiLSC.const (((-(1 / ((n : ℝ) + 1)) : ℝ) : EReal)) ∉ S := by
      simp only [S, mem_ofPred_eq, infOnSet_univ, EpiLSC.const_apply, iInf_const, not_le]
      exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr (by positivity))
    exact Set.indicator_of_notMem hnot _
  change (P : Measure (EpiLSC ℝ)) S ≤ atTop.limsup (fun n ↦ (Pₙ n : Measure (EpiLSC ℝ)) S) at hge
  simp_rw [hPn_val, limsup_const] at hge
  rw [hP_val] at hge
  exact one_ne_zero (le_zero_iff.mp hge)

end ErrataCounterexamples

/-! ### 3. Proposition 2 -/

section PropositionNecessary

private lemma measure_iInter_eq_of_subset {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {m : ℕ} {M N : Fin m → Set X}
    (hMN : ∀ j, M j ⊆ N j) (hM_meas : ∀ j, MeasurableSet (M j))
    (heq : ∀ j, μ (N j) = μ (M j)) :
    μ (⋂ j, N j) = μ (⋂ j, M j) := by
  let M_all : Set X := ⋂ j, M j
  let N_all : Set X := ⋂ j, N j
  have hsub : M_all ⊆ N_all := iInter_mono hMN
  have hM_all_meas : MeasurableSet M_all := MeasurableSet.iInter hM_meas
  have hdiff_sub : N_all \ M_all ⊆ ⋃ j, (N j \ M j) := by
    intro x ⟨hxN, hxM⟩
    simp only [M_all, mem_iInter, not_forall] at hxM
    obtain ⟨j, hj⟩ := hxM
    exact mem_iUnion.mpr ⟨j, mem_iInter.mp hxN j, hj⟩
  have hdiff_null : ∀ j, μ (N j \ M j) = 0 := fun j ↦ by
    rw [measure_sdiff (hMN j) (hM_meas j).nullMeasurableSet (measure_ne_top _ _), heq j,
      tsub_self]
  have h_sdiff_zero : μ (N_all \ M_all) = 0 :=
    measure_mono_null hdiff_sub (measure_iUnion_null hdiff_null)
  rw [measure_sdiff hsub hM_all_meas.nullMeasurableSet (measure_ne_top _ _)] at h_sdiff_zero
  exact le_antisymm (tsub_eq_zero_iff_le.mp h_sdiff_zero) (measure_mono hsub)

/-- **Proposition 2, first part (`≤`)**:
if `Ps → P` weakly on `(EpiLSC E, τ_e)` along an arbitrary filter `l`, and `K j` are compact
sets with thresholds `a j` satisfying the continuity condition
`P {infOnSet (K j) ≤ a j} = P {infOnSet (interior (K j)) < a j}`, then
`Ps i (⋂ j, {infOnSet (K j) ≤ a j}) → P (⋂ j, {infOnSet (K j) ≤ a j})`. -/
theorem tendsto_iInter_infOnSet_le_of_tendstoTopsoe {ι E : Type*} [TopologicalSpace E]
    {Ps : ι → ProbabilityMeasure (EpiLSC E)} {l : Filter ι} {P : ProbabilityMeasure (EpiLSC E)}
    (hP : TendstoTopsoe Ps l P) {m : ℕ} (K : Fin m → Set E) (hK : ∀ j, IsCompact (K j))
    (a : Fin m → ℝ)
    (hcont : ∀ j,
      (P : Measure (EpiLSC E)) {f : EpiLSC E | infOnSet (K j) f ≤ (a j : EReal)} =
        (P : Measure (EpiLSC E))
          {f : EpiLSC E | infOnSet (interior (K j)) f < (a j : EReal)}) :
    Tendsto (fun i ↦
        (Ps i : Measure (EpiLSC E)) (⋂ j, {f : EpiLSC E | infOnSet (K j) f ≤ (a j : EReal)})) l
      (𝓝 ((P : Measure (EpiLSC E))
        (⋂ j, {f : EpiLSC E | infOnSet (K j) f ≤ (a j : EReal)}))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  let M : Fin m → Set (EpiLSC E) :=
    fun j ↦ {f : EpiLSC E | infOnSet (interior (K j)) f < (a j : EReal)}
  let N : Fin m → Set (EpiLSC E) := fun j ↦ {f : EpiLSC E | infOnSet (K j) f ≤ (a j : EReal)}
  have hMN : ∀ j, M j ⊆ N j := fun j f hf ↦
    ((infOnSet_anti interior_subset f).trans_lt hf).le
  have hM_open : ∀ j, IsOpen (M j) := fun j ↦ isOpen_infOnSet_lt_of_isOpen isOpen_interior (a j)
  have h_eq : (P : Measure (EpiLSC E)) (⋂ j, N j) = (P : Measure (EpiLSC E)) (⋂ j, M j) :=
    measure_iInter_eq_of_subset (P : Measure (EpiLSC E)) hMN
      (fun j ↦ (hM_open j).measurableSet) hcont
  have h_low : (P : Measure (EpiLSC E)) (⋂ j, N j) ≤
      l.liminf (fun i ↦ (Ps i : Measure (EpiLSC E)) (⋂ j, N j)) := by
    calc (P : Measure (EpiLSC E)) (⋂ j, N j)
      _ = (P : Measure (EpiLSC E)) (⋂ j, M j) := h_eq
      _ ≤ l.liminf (fun i ↦ (Ps i : Measure (EpiLSC E)) (⋂ j, M j)) :=
        tendstoTopsoe_le_liminf_iInter_infOnSet_lt hP (fun j ↦ interior (K j))
          (fun _ ↦ isOpen_interior) a
      _ ≤ l.liminf (fun i ↦ (Ps i : Measure (EpiLSC E)) (⋂ j, N j)) :=
        liminf_le_liminf (Eventually.of_forall fun i ↦ measure_mono (iInter_mono hMN))
  have h_high : l.limsup (fun i ↦ (Ps i : Measure (EpiLSC E)) (⋂ j, N j)) ≤
      (P : Measure (EpiLSC E)) (⋂ j, N j) :=
    tendstoTopsoe_limsup_iInter_infOnSet_le_le hP K hK a
  exact tendsto_of_le_liminf_of_limsup_le h_low h_high

/-- **Proposition 2, second part (`>`)**:
if `Ps → P` weakly on `(EpiLSC E, τ_e)` along an arbitrary filter `l`, and `K j` are compact
sets with thresholds `a j` satisfying
`P {infOnSet (K j) ≤ a j} = P {infOnSet (interior (K j)) < a j}`, then
`Ps i (⋂ j, {a j < infOnSet (K j)}) → P (⋂ j, {a j < infOnSet (K j)})`. -/
theorem tendsto_iInter_gt_infOnSet_of_tendstoTopsoe {ι E : Type*} [TopologicalSpace E]
    {Ps : ι → ProbabilityMeasure (EpiLSC E)} {l : Filter ι} {P : ProbabilityMeasure (EpiLSC E)}
    (hP : TendstoTopsoe Ps l P) {m : ℕ} (K : Fin m → Set E) (hK : ∀ j, IsCompact (K j))
    (a : Fin m → ℝ)
    (hcont : ∀ j,
      (P : Measure (EpiLSC E)) {f : EpiLSC E | infOnSet (K j) f ≤ (a j : EReal)} =
        (P : Measure (EpiLSC E))
          {f : EpiLSC E | infOnSet (interior (K j)) f < (a j : EReal)}) :
    Tendsto (fun i ↦
        (Ps i : Measure (EpiLSC E)) (⋂ j, {f : EpiLSC E | (a j : EReal) < infOnSet (K j) f})) l
      (𝓝 ((P : Measure (EpiLSC E))
        (⋂ j, {f : EpiLSC E | (a j : EReal) < infOnSet (K j) f}))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  let M : Fin m → Set (EpiLSC E) := fun j ↦ {f : EpiLSC E | (a j : EReal) < infOnSet (K j) f}
  let N : Fin m → Set (EpiLSC E) :=
    fun j ↦ {f : EpiLSC E | (a j : EReal) ≤ infOnSet (interior (K j)) f}
  have hMN : ∀ j, M j ⊆ N j := fun j f hf ↦
    hf.le.trans (infOnSet_anti interior_subset f)
  have hM_open : ∀ j, IsOpen (M j) := fun j ↦ isOpen_gt_infOnSet_of_isCompact (hK j) (a j)
  have hN_closed : ∀ j, IsClosed (N j) := fun j ↦
    isClosed_ge_infOnSet_of_isOpen isOpen_interior (a j)
  have hcont_compl : ∀ j, (P : Measure (EpiLSC E)) (N j) = (P : Measure (EpiLSC E)) (M j) := by
    intro j
    have hM_compl : (M j)ᶜ = {f : EpiLSC E | infOnSet (K j) f ≤ (a j : EReal)} := by
      ext f; simp [M]
    have hN_compl : (N j)ᶜ = {f : EpiLSC E | infOnSet (interior (K j)) f < (a j : EReal)} := by
      ext f; simp [N]
    have hc : (P : Measure (EpiLSC E)) (M j)ᶜ = (P : Measure (EpiLSC E)) (N j)ᶜ := by
      rw [hM_compl, hN_compl]; exact hcont j
    rw [measure_compl (hM_open j).measurableSet (measure_ne_top _ _),
      measure_compl (hN_closed j).measurableSet (measure_ne_top _ _), measure_univ] at hc
    have h_le : (P : Measure (EpiLSC E)) (N j) ≤ 1 := prob_le_one
    have h_eq' : 1 - (1 - (P : Measure (EpiLSC E)) (M j)) =
        1 - (1 - (P : Measure (EpiLSC E)) (N j)) := congrArg (1 - ·) hc
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top h_le] at h_eq'
    exact h_eq'.symm
  have h_eq : (P : Measure (EpiLSC E)) (⋂ j, N j) = (P : Measure (EpiLSC E)) (⋂ j, M j) :=
    measure_iInter_eq_of_subset (P : Measure (EpiLSC E)) hMN
      (fun j ↦ (hM_open j).measurableSet) hcont_compl
  have h_low : (P : Measure (EpiLSC E)) (⋂ j, M j) ≤
      l.liminf (fun i ↦ (Ps i : Measure (EpiLSC E)) (⋂ j, M j)) :=
    tendstoTopsoe_le_liminf_iInter_gt_infOnSet hP K hK a
  have h_high : l.limsup (fun i ↦ (Ps i : Measure (EpiLSC E)) (⋂ j, M j)) ≤
      (P : Measure (EpiLSC E)) (⋂ j, M j) := by
    calc l.limsup (fun i ↦ (Ps i : Measure (EpiLSC E)) (⋂ j, M j))
      _ ≤ l.limsup (fun i ↦ (Ps i : Measure (EpiLSC E)) (⋂ j, N j)) :=
        limsup_le_limsup (Eventually.of_forall fun i ↦ measure_mono (iInter_mono hMN))
      _ ≤ (P : Measure (EpiLSC E)) (⋂ j, N j) :=
        tendstoTopsoe_limsup_iInter_le_infOnSet_le hP (fun j ↦ interior (K j))
          (fun _ ↦ isOpen_interior) a
      _ = (P : Measure (EpiLSC E)) (⋂ j, M j) := h_eq
  exact tendsto_of_le_liminf_of_limsup_le h_low h_high

end PropositionNecessary

/-! ### 4. Theorem 3 and normal-integrand / Remark 1 formulations -/

section TheoremSufficient

private lemma measure_iUnion_inclusion_exclusion {ι X : Type*} [MeasurableSpace X]
    {μs : ι → ProbabilityMeasure X} {l : Filter ι} {μ : ProbabilityMeasure X}
    {m : ℕ} (S : Fin m → Set X) (hS : ∀ j, MeasurableSet (S j))
    (h_inter : ∀ t : Finset (Fin m), t.Nonempty →
      Tendsto (fun i ↦ (μs i : Measure X) (⋂ j ∈ t, S j)) l (𝓝 ((μ : Measure X) (⋂ j ∈ t, S j)))) :
    Tendsto (fun i ↦ (μs i : Measure X) (⋃ j, S j)) l (𝓝 ((μ : Measure X) (⋃ j, S j))) := by
  classical
  have h_eq : ∀ n : ℕ, ∀ A : Fin n → Set X, (∀ j, MeasurableSet (A j)) →
      (∀ t : Finset (Fin n), t.Nonempty →
        Tendsto (fun i ↦ (μs i : Measure X) (⋂ j ∈ t, A j)) l
          (𝓝 ((μ : Measure X) (⋂ j ∈ t, A j)))) →
      Tendsto (fun i ↦ (μs i : Measure X) (⋃ j, A j)) l (𝓝 ((μ : Measure X) (⋃ j, A j))) := by
    intro n
    induction n with
    | zero =>
      intro A _ _
      simp only [iUnion_of_empty, measure_empty]
      exact tendsto_const_nhds
    | succ n ih =>
      intro A hA ht
      let U₀ : Set X := A 0
      let U₁ : Set X := ⋃ j : Fin n, A j.succ
      have hU_eq : (⋃ j : Fin (n + 1), A j) = U₀ ∪ U₁ := by
        ext x
        simp only [mem_iUnion, mem_union, U₀, U₁]
        exact ⟨fun ⟨j, hj⟩ ↦ Fin.cases (fun h ↦ Or.inl h) (fun j' h ↦ Or.inr ⟨j', h⟩) j hj,
          fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) fun ⟨j', hj'⟩ ↦ ⟨j'.succ, hj'⟩⟩
      have h_inter_eq : U₀ ∩ U₁ = ⋃ j : Fin n, (A 0 ∩ A j.succ) := by
        ext x
        simp [U₀, U₁, mem_inter_iff, mem_iUnion]
      have ht0_enn : Tendsto (fun i ↦ (μs i : Measure X) U₀) l (𝓝 ((μ : Measure X) U₀)) := by
        simpa [U₀] using ht {0} (Finset.singleton_nonempty 0)
      have ht1_enn : Tendsto (fun i ↦ (μs i : Measure X) U₁) l (𝓝 ((μ : Measure X) U₁)) := by
        refine ih (fun j ↦ A j.succ) (fun j ↦ hA j.succ) fun t htne ↦ ?_
        let t' : Finset (Fin (n + 1)) := t.map ⟨Fin.succ, Fin.succ_injective n⟩
        have ht'_ne : t'.Nonempty := htne.map
        have h_set_eq : (⋂ j ∈ t, A j.succ) = ⋂ j' ∈ t', A j' := by
          ext x; simp [t']
        rw [h_set_eq]
        exact ht t' ht'_ne
      have ht01_enn :
          Tendsto (fun i ↦ (μs i : Measure X) (U₀ ∩ U₁)) l (𝓝 ((μ : Measure X) (U₀ ∩ U₁))) := by
        rw [h_inter_eq]
        refine ih (fun j ↦ A 0 ∩ A j.succ) (fun j ↦ (hA 0).inter (hA j.succ)) fun t htne ↦ ?_
        let t' : Finset (Fin (n + 1)) := insert 0 (t.map ⟨Fin.succ, Fin.succ_injective n⟩)
        have ht'_ne : t'.Nonempty := Finset.insert_nonempty _ _
        have h_set_eq : (⋂ j ∈ t, A 0 ∩ A j.succ) = ⋂ j' ∈ t', A j' := by
          ext x
          simp only [mem_iInter, mem_inter_iff, t', Finset.mem_insert, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hx j' hj'
            rcases hj' with rfl | ⟨j, hjt, rfl⟩
            · obtain ⟨j₀, hj₀⟩ := htne
              exact (hx j₀ hj₀).1
            · exact (hx j hjt).2
          · intro hx j hjt
            exact ⟨hx 0 (Or.inl rfl), hx j.succ (Or.inr ⟨j, hjt, rfl⟩)⟩
        rw [h_set_eq]
        exact ht t' ht'_ne
      have ht0 : Tendsto (fun i ↦ (μs i : Measure X).real U₀) l (𝓝 ((μ : Measure X).real U₀)) :=
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht0_enn
      have ht1 : Tendsto (fun i ↦ (μs i : Measure X).real U₁) l (𝓝 ((μ : Measure X).real U₁)) :=
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht1_enn
      have ht01 :
          Tendsto (fun i ↦ (μs i : Measure X).real (U₀ ∩ U₁)) l
            (𝓝 ((μ : Measure X).real (U₀ ∩ U₁))) :=
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht01_enn
      have hU₁_meas : MeasurableSet U₁ := MeasurableSet.iUnion fun j ↦ hA j.succ
      have h_add_eq : ∀ ν : ProbabilityMeasure X,
          (ν : Measure X).real (U₀ ∪ U₁) =
            (ν : Measure X).real U₀ + (ν : Measure X).real U₁ -
              (ν : Measure X).real (U₀ ∩ U₁) := fun ν ↦ by
        have h := measureReal_union_add_inter hU₁_meas (measure_ne_top (ν : Measure X) U₀)
          (measure_ne_top (ν : Measure X) U₁)
        linarith
      have h_real : Tendsto (fun i ↦ (μs i : Measure X).real (U₀ ∪ U₁)) l
          (𝓝 ((μ : Measure X).real (U₀ ∪ U₁))) := by
        simp_rw [h_add_eq]
        exact (ht0.add ht1).sub ht01
      have h_back : ∀ (ν : ProbabilityMeasure X) (B : Set X),
          ENNReal.ofReal ((ν : Measure X).real B) = (ν : Measure X) B := fun _ _ ↦
        MeasureTheory.ofReal_measureReal (measure_ne_top _ _)
      rw [hU_eq]
      simpa only [Function.comp_def, h_back] using (ENNReal.continuous_ofReal.tendsto _).comp h_real
  exact h_eq m S hS h_inter

/-- When `E` is locally compact, `ChabautyCloseds (E × ℝ)` is a compact Hausdorff space and hence
normal, so weak convergence of pushforwards into `ChabautyCloseds (E × ℝ)` along any filter `l`
pulls back to `Tendsto Ps l (𝓝 P)` on `EpiLSC E` via Attouch's homeomorphism and the Tietze
extension theorem, without requiring `[SecondCountableTopology E]`. -/
private lemma tendsto_epiLSC_of_tendsto_map_toChabautyEpigraph {ι E : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E]
    {Ps : ι → ProbabilityMeasure (EpiLSC E)} {l : Filter ι} {P : ProbabilityMeasure (EpiLSC E)}
    (hQs : Tendsto
        (fun i ↦ (Ps i).map (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ))) l
      (𝓝 (P.map EpiLSC.toChabautyEpigraph))) :
    Tendsto Ps l (𝓝 P) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hQs ⊢
  intro g
  let hsymm : C(epigraphRange E, EpiLSC E) :=
    ⟨(attouchHomeomorph E).symm, (attouchHomeomorph E).symm.continuous⟩
  let gtilde : epigraphRange E →ᵇ ℝ := g.compContinuous hsymm
  let f₀ : C(epigraphRange E, ℝ) := ⟨gtilde, gtilde.continuous⟩
  have hbdd : ∀ x : epigraphRange E, f₀ x ∈ Set.Icc (-‖g‖) ‖g‖ := fun x ↦ by
    have habs : |g (hsymm x)| ≤ ‖g‖ := by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (hsymm x)
    exact abs_le.mp habs
  have hne : (Set.Icc (-‖g‖) ‖g‖).Nonempty := ⟨0, by simp [norm_nonneg]⟩
  obtain ⟨G, hG_range, hG_ext⟩ :=
    ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding f₀ hbdd hne
      isClosed_epigraphRange.isClosedEmbedding_subtypeVal
  let Gb : ChabautyCloseds (E × ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound G (2 * ‖g‖) fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      have hx := hG_range x
      have hy := hG_range y
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hlim := hQs Gb
  have h_comp_eq : ∀ f : EpiLSC E, Gb f.toChabautyEpigraph = g f := fun f ↦ by
    change G (⟨f.toChabautyEpigraph, ⟨f, rfl⟩⟩ : epigraphRange E).1 = g f
    have hx := congrFun hG_ext ⟨f.toChabautyEpigraph, ⟨f, rfl⟩⟩
    simpa [f₀, gtilde, hsymm] using hx
  have h_int_eq : ∀ ν : ProbabilityMeasure (EpiLSC E),
      ∫ y, Gb y ∂(ν.map (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)) :
          Measure (ChabautyCloseds (E × ℝ))) =
        ∫ f, g f ∂(ν : Measure (EpiLSC E)) := fun ν ↦ by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map EpiLSC.continuous_toChabautyEpigraph.aemeasurable
        Gb.continuous.stronglyMeasurable.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall h_comp_eq)
  simpa only [h_int_eq] using hlim

/-- Countable dense continuity-ball radius set $D(E_0 \times \mathbb{Q}, P \circ \phi^{-1})$
associated with a probability measure `P` on `(EpiLSC E, τ_e)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def epiGoodBallRadii {E : Type*} [MetricSpace E] [ProperSpace E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (P : ProbabilityMeasure (EpiLSC E)) : Set ℝ :=
  @goodBallRadii (E × ℝ) Prod.metricSpaceMax inferInstance
    (E₀ ×ˢ range ((↑) : ℚ → ℝ)) (hE₀_count.prod (countable_range ((↑) : ℚ → ℝ)))
    (P.map EpiLSC.toChabautyEpigraph)

/-- Definitional unfolding of `MeasureTheory.epiGoodBallRadii`. -/
lemma epiGoodBallRadii_def {E : Type*} [MetricSpace E] [ProperSpace E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (P : ProbabilityMeasure (EpiLSC E)) :
    epiGoodBallRadii hE₀_count P =
      @goodBallRadii (E × ℝ) Prod.metricSpaceMax inferInstance
        (E₀ ×ˢ range ((↑) : ℚ → ℝ)) (hE₀_count.prod (countable_range ((↑) : ℚ → ℝ)))
        (P.map EpiLSC.toChabautyEpigraph) :=
  rfl

private lemma continuity_cond_of_mem_epiGoodBallRadii {E : Type*} [MetricSpace E] [ProperSpace E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (P : ProbabilityMeasure (EpiLSC E))
    {x : E} {r : ℝ} (α : ℚ) (hx : x ∈ E₀) (hr : r ∈ epiGoodBallRadii hE₀_count P) :
    (P : Measure (EpiLSC E))
        {f : EpiLSC E | infOnSet (Metric.closedBall x r) f ≤ ((r + (α : ℝ) : ℝ) : EReal)} =
      (P : Measure (EpiLSC E))
        {f : EpiLSC E |
          infOnSet (interior (Metric.closedBall x r)) f < ((r + (α : ℝ) : ℝ) : EReal)} := by
  let E₁ : Set (E × ℝ) := E₀ ×ˢ range ((↑) : ℚ → ℝ)
  have hE₁_count : E₁.Countable := hE₀_count.prod (countable_range ((↑) : ℚ → ℝ))
  let Q : ProbabilityMeasure (ChabautyCloseds (E × ℝ)) := P.map EpiLSC.toChabautyEpigraph
  rw [← isContinuitySet_map_toChabautyEpigraph_closedBall_iff P x (α : ℝ) hr.1]
  exact isContinuitySet_closedBall_of_mem_rawGoodBallRadii hE₁_count Q ⟨hx, mem_range_self α⟩
    (goodBallRadii_subset_raw hE₁_count Q hr)

/-- Under the continuity condition for `r j ∈ epiGoodBallRadii hE₀_count P`, the limiting
probability of `⋂ j, {infOnSet (closedBall (x j) (r j)) ≤ r j + α j}` agrees with that using
`interior (closedBall (x j) (r j))` on the right-hand side. -/
theorem measure_iInter_closedBall_le_eq_interior {E : Type*} [MetricSpace E] [ProperSpace E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (P : ProbabilityMeasure (EpiLSC E))
    {m : ℕ} (x : Fin m → E) (r : Fin m → ℝ) (α : Fin m → ℚ)
    (hx : ∀ j, x j ∈ E₀) (hr : ∀ j, r j ∈ epiGoodBallRadii hE₀_count P) :
    (P : Measure (EpiLSC E))
        (⋂ j, {f : EpiLSC E |
          infOnSet (Metric.closedBall (x j) (r j)) f ≤ ((r j + (α j : ℝ) : ℝ) : EReal)}) =
      (P : Measure (EpiLSC E))
        (⋂ j, {f : EpiLSC E |
          infOnSet (interior (Metric.closedBall (x j) (r j))) f ≤
            ((r j + (α j : ℝ) : ℝ) : EReal)}) := by
  let A : Fin m → Set (EpiLSC E) := fun j ↦
    {f : EpiLSC E | infOnSet (interior (Metric.closedBall (x j) (r j))) f <
      ((r j + (α j : ℝ) : ℝ) : EReal)}
  let B : Fin m → Set (EpiLSC E) := fun j ↦
    {f : EpiLSC E | infOnSet (interior (Metric.closedBall (x j) (r j))) f ≤
      ((r j + (α j : ℝ) : ℝ) : EReal)}
  let C : Fin m → Set (EpiLSC E) := fun j ↦
    {f : EpiLSC E | infOnSet (Metric.closedBall (x j) (r j)) f ≤
      ((r j + (α j : ℝ) : ℝ) : EReal)}
  have hAB : ∀ j, A j ⊆ B j := fun _ _ hf ↦ le_of_lt (show infOnSet _ _ < _ from hf)
  have hBC : ∀ j, B j ⊆ C j := fun _ _ hf ↦
    (infOnSet_anti interior_subset _).trans hf
  have hAC : ∀ j, A j ⊆ C j := fun j ↦ (hAB j).trans (hBC j)
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦
    (isOpen_infOnSet_lt_of_isOpen isOpen_interior (r j + (α j : ℝ))).measurableSet
  have heq_AC : (P : Measure (EpiLSC E)) (⋂ j, C j) = (P : Measure (EpiLSC E)) (⋂ j, A j) :=
    measure_iInter_eq_of_subset (P : Measure (EpiLSC E)) hAC hA_meas
      fun j ↦ continuity_cond_of_mem_epiGoodBallRadii hE₀_count P (α j) (hx j) (hr j)
  exact le_antisymm
    (heq_AC ▸ measure_mono (iInter_mono hAB))
    (measure_mono (iInter_mono hBC))

/-- Under the continuity condition for `r j ∈ epiGoodBallRadii hE₀_count P`, the limiting
probability of `⋂ j, {r j + α j < infOnSet (closedBall (x j) (r j))}` agrees with that using
`interior (closedBall (x j) (r j))` on the right-hand side. -/
theorem measure_iInter_gt_closedBall_eq_interior {E : Type*} [MetricSpace E] [ProperSpace E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (P : ProbabilityMeasure (EpiLSC E))
    {m : ℕ} (x : Fin m → E) (r : Fin m → ℝ) (α : Fin m → ℚ)
    (hx : ∀ j, x j ∈ E₀) (hr : ∀ j, r j ∈ epiGoodBallRadii hE₀_count P) :
    (P : Measure (EpiLSC E))
        (⋂ j, {f : EpiLSC E |
          ((r j + (α j : ℝ) : ℝ) : EReal) < infOnSet (Metric.closedBall (x j) (r j)) f}) =
      (P : Measure (EpiLSC E))
        (⋂ j, {f : EpiLSC E |
          ((r j + (α j : ℝ) : ℝ) : EReal) <
            infOnSet (interior (Metric.closedBall (x j) (r j))) f}) := by
  let D : Fin m → Set (EpiLSC E) := fun j ↦
    {f : EpiLSC E | ((r j + (α j : ℝ) : ℝ) : EReal) <
      infOnSet (Metric.closedBall (x j) (r j)) f}
  let E_set : Fin m → Set (EpiLSC E) := fun j ↦
    {f : EpiLSC E | ((r j + (α j : ℝ) : ℝ) : EReal) <
      infOnSet (interior (Metric.closedBall (x j) (r j))) f}
  let F : Fin m → Set (EpiLSC E) := fun j ↦
    {f : EpiLSC E | ((r j + (α j : ℝ) : ℝ) : EReal) ≤
      infOnSet (interior (Metric.closedBall (x j) (r j))) f}
  have hDE : ∀ j, D j ⊆ E_set j := fun _ _ hf ↦
    lt_of_lt_of_le hf (infOnSet_anti interior_subset _)
  have hEF : ∀ j, E_set j ⊆ F j := fun _ _ hf ↦ le_of_lt (show _ < infOnSet _ _ from hf)
  have hDF : ∀ j, D j ⊆ F j := fun j ↦ (hDE j).trans (hEF j)
  have hD_open : ∀ j, IsOpen (D j) := fun j ↦
    isOpen_gt_infOnSet_of_isCompact (isCompact_closedBall (x j) (r j)) (r j + (α j : ℝ))
  have hF_closed : ∀ j, IsClosed (F j) := fun j ↦
    isClosed_ge_infOnSet_of_isOpen isOpen_interior (r j + (α j : ℝ))
  have hFD_eq : ∀ j, (P : Measure (EpiLSC E)) (F j) = (P : Measure (EpiLSC E)) (D j) := fun j ↦ by
    have hc : (P : Measure (EpiLSC E)) (D j)ᶜ = (P : Measure (EpiLSC E)) (F j)ᶜ := by
      have hDc : (D j)ᶜ = {f : EpiLSC E |
          infOnSet (Metric.closedBall (x j) (r j)) f ≤ ((r j + (α j : ℝ) : ℝ) : EReal)} := by
        ext f; simp [D]
      have hFc : (F j)ᶜ = {f : EpiLSC E |
          infOnSet (interior (Metric.closedBall (x j) (r j))) f <
            ((r j + (α j : ℝ) : ℝ) : EReal)} := by
        ext f; simp [F]
      rw [hDc, hFc]
      exact continuity_cond_of_mem_epiGoodBallRadii hE₀_count P (α j) (hx j) (hr j)
    rw [measure_compl (hD_open j).measurableSet (measure_ne_top _ _),
      measure_compl (hF_closed j).measurableSet (measure_ne_top _ _), measure_univ] at hc
    have h_eq' : 1 - (1 - (P : Measure (EpiLSC E)) (D j)) =
        1 - (1 - (P : Measure (EpiLSC E)) (F j)) := congrArg (1 - ·) hc
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at h_eq'
    exact h_eq'.symm
  have heq_DF : (P : Measure (EpiLSC E)) (⋂ j, F j) = (P : Measure (EpiLSC E)) (⋂ j, D j) :=
    measure_iInter_eq_of_subset (P : Measure (EpiLSC E)) hDF
      (fun j ↦ (hD_open j).measurableSet) hFD_eq
  exact le_antisymm
    (measure_mono (iInter_mono hDE))
    (heq_DF ▸ measure_mono (iInter_mono hEF))

/-- **Theorem 3, equivalence (1) ↔ (2)**:
on any proper metric space `E` with countable dense subset `E₀`, let
`D = epiGoodBallRadii hE₀_count P` on `(E × ℝ, d × u)`. Then `Ps → P` weakly on `(EpiLSC E, τ_e)`
along an arbitrary filter `l` if and only if
`Ps i (⋂ j, {infOnSet (closedBall (x j) (r j)) ≤ r j + α j}) →`
`P (⋂ j, {infOnSet (interior (closedBall (x j) (r j))) ≤ r j + α j})`
for all `m : ℕ`, `x j ∈ E₀`, `r j ∈ D`, and `α j : ℚ`. -/
theorem tendsto_epiLSC_iff_forall_ball_le {ι E : Type*} [MetricSpace E] [ProperSpace E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (hE₀_dense : Dense E₀)
    {Ps : ι → ProbabilityMeasure (EpiLSC E)} {l : Filter ι} {P : ProbabilityMeasure (EpiLSC E)} :
    Tendsto Ps l (𝓝 P) ↔
      ∀ (m : ℕ) (x : Fin m → E) (r : Fin m → ℝ) (α : Fin m → ℚ),
        (∀ j, x j ∈ E₀) → (∀ j, r j ∈ epiGoodBallRadii hE₀_count P) →
        Tendsto (fun i ↦
            (Ps i : Measure (EpiLSC E))
              (⋂ j, {f : EpiLSC E | infOnSet (Metric.closedBall (x j) (r j)) f ≤
                ((r j + (α j : ℝ) : ℝ) : EReal)})) l
          (𝓝 ((P : Measure (EpiLSC E))
            (⋂ j, {f : EpiLSC E | infOnSet (interior (Metric.closedBall (x j) (r j))) f ≤
              ((r j + (α j : ℝ) : ℝ) : EReal)}))) := by
  let Q : ProbabilityMeasure (ChabautyCloseds (E × ℝ)) := P.map EpiLSC.toChabautyEpigraph
  let E₁ : Set (E × ℝ) := E₀ ×ˢ range ((↑) : ℚ → ℝ)
  have hE₁_count : E₁.Countable := hE₀_count.prod (countable_range ((↑) : ℚ → ℝ))
  have hE₁_dense : Dense E₁ := hE₀_dense.prod Rat.denseRange_cast
  constructor
  · intro hPs m x r α hx hr
    have hPs_top : TendstoTopsoe Ps l P := ProbabilityMeasure.tendsto_iff_tendstoTopsoe.mp hPs
    rw [← measure_iInter_closedBall_le_eq_interior hE₀_count P x r α hx hr]
    exact tendsto_iInter_infOnSet_le_of_tendstoTopsoe hPs_top
      (fun j ↦ Metric.closedBall (x j) (r j))
      (fun j ↦ isCompact_closedBall (x j) (r j)) (fun j ↦ r j + (α j : ℝ))
      fun j ↦ continuity_cond_of_mem_epiGoodBallRadii hE₀_count P (α j) (hx j) (hr j)
  · intro h_balls
    let Qs : ι → ProbabilityMeasure (ChabautyCloseds (E × ℝ)) :=
      fun i ↦ (Ps i).map EpiLSC.toChabautyEpigraph
    have hQs_tend : Tendsto Qs l (𝓝 Q) := by
      rw [tendsto_iff_forall_mem_ballUnionClass_tendsto_hit hE₁_count hE₁_dense]
      rintro U ⟨m, hm, p, r, hpr, rfl⟩
      have h_ex : ∀ j : Fin m, ∃ (xj : E) (αj : ℚ),
          xj ∈ E₀ ∧ p j = (xj, (αj : ℝ)) := fun j ↦ by
        obtain ⟨hxj, ⟨αj, hαj⟩⟩ := (hpr j).1
        exact ⟨p j |>.1, αj, hxj, Prod.ext rfl hαj.symm⟩
      choose x α hx hpx using h_ex
      rw [chabautyHit_iUnion (fun j : Fin m ↦ Metric.closedBall (p j) (r j))]
      have h_conv_inter : ∀ t : Finset (Fin m), t.Nonempty →
          Tendsto (fun i ↦ (Qs i : Measure (ChabautyCloseds (E × ℝ)))
              (⋂ j ∈ t, chabautyHit (Metric.closedBall (p j) (r j)))) l
            (𝓝 ((Q : Measure (ChabautyCloseds (E × ℝ)))
              (⋂ j ∈ t, chabautyHit (Metric.closedBall (p j) (r j))))) := by
        intro t htne
        let eqv := t.equivFin
        let m' : ℕ := t.card
        let x' : Fin m' → E := fun k ↦ x (eqv.symm k).1
        let r' : Fin m' → ℝ := fun k ↦ r (eqv.symm k).1
        let α' : Fin m' → ℚ := fun k ↦ α (eqv.symm k).1
        have hx' : ∀ k, x' k ∈ E₀ := fun k ↦ hx _
        have hr' : ∀ k, r' k ∈ epiGoodBallRadii hE₀_count P := fun k ↦ (hpr _).2
        have h_balls_t := h_balls m' x' r' α' hx' hr'
        rw [← measure_iInter_closedBall_le_eq_interior hE₀_count P x' r' α' hx' hr'] at h_balls_t
        have h_meas : Measurable (EpiLSC.toChabautyEpigraph :
            EpiLSC E → ChabautyCloseds (E × ℝ)) :=
          EpiLSC.continuous_toChabautyEpigraph.measurable
        have h_inter_meas :
            MeasurableSet (⋂ j ∈ t, chabautyHit (Metric.closedBall (p j) (r j))) :=
          MeasurableSet.biInter (Finset.countable_toSet t) fun j _ ↦
            (isClosed_chabautyHit (isCompact_closedBall (p j) (r j))).measurableSet
        have h_pre_eq : EpiLSC.toChabautyEpigraph ⁻¹'
              (⋂ j ∈ t, chabautyHit (Metric.closedBall (p j) (r j))) =
            ⋂ k : Fin m', {f : EpiLSC E |
              infOnSet (Metric.closedBall (x' k) (r' k)) f ≤
                ((r' k + (α' k : ℝ) : ℝ) : EReal)} := by
          ext f
          simp only [mem_preimage, mem_iInter, mem_chabautyHit, EpiLSC.coe_toChabautyEpigraph,
            mem_ofPred_eq]
          constructor
          · intro hmem k
            have hhit := hmem (eqv.symm k).1 (eqv.symm k).2
            have hp_eq : p (eqv.symm k).1 = (x' k, (α' k : ℝ)) := hpx _
            have hr_pos : 0 < r' k := (hr' k).1
            rw [hp_eq, ← closedBall_prod_same, Real.closedBall_eq_Icc,
              epigraph_inter_prod_Icc_nonempty_iff (isCompact_closedBall _ _) (by linarith),
              add_comm (α' k : ℝ) (r' k)] at hhit
            exact hhit
          · intro hmem j hjt
            let k : Fin m' := eqv ⟨j, hjt⟩
            have hk_eq : (eqv.symm k).1 = j := congrArg Subtype.val (eqv.symm_apply_apply ⟨j, hjt⟩)
            have hk_le := hmem k
            have hp_eq : p j = (x' k, (α' k : ℝ)) := by
              rw [← hk_eq]; exact hpx _
            have hr_eq : r j = r' k := by dsimp [r']; rw [hk_eq]
            have hr_pos : 0 < r' k := (hr' k).1
            rw [hp_eq, hr_eq, ← closedBall_prod_same, Real.closedBall_eq_Icc,
              epigraph_inter_prod_Icc_nonempty_iff (isCompact_closedBall _ _) (by linarith),
              add_comm (α' k : ℝ) (r' k)]
            exact hk_le
        have h_map_i : ∀ i,
            (Qs i : Measure (ChabautyCloseds (E × ℝ)))
                (⋂ j ∈ t, chabautyHit (Metric.closedBall (p j) (r j))) =
              (Ps i : Measure (EpiLSC E))
                (⋂ k : Fin m', {f : EpiLSC E |
                  infOnSet (Metric.closedBall (x' k) (r' k)) f ≤
                    ((r' k + (α' k : ℝ) : ℝ) : EReal)}) := fun i ↦ by
          simp only [Qs, ProbabilityMeasure.toMeasure_map]
          rw [Measure.map_apply h_meas h_inter_meas, h_pre_eq]
        have h_map_0 :
            (Q : Measure (ChabautyCloseds (E × ℝ)))
                (⋂ j ∈ t, chabautyHit (Metric.closedBall (p j) (r j))) =
              (P : Measure (EpiLSC E))
                (⋂ k : Fin m', {f : EpiLSC E |
                  infOnSet (Metric.closedBall (x' k) (r' k)) f ≤
                    ((r' k + (α' k : ℝ) : ℝ) : EReal)}) := by
          simp only [Q, ProbabilityMeasure.toMeasure_map]
          rw [Measure.map_apply h_meas h_inter_meas, h_pre_eq]
        simpa only [h_map_i, h_map_0] using h_balls_t
      exact measure_iUnion_inclusion_exclusion
        (fun j ↦ chabautyHit (Metric.closedBall (p j) (r j)))
        (fun j ↦ (isClosed_chabautyHit (isCompact_closedBall (p j) (r j))).measurableSet)
        h_conv_inter
    exact tendsto_epiLSC_of_tendsto_map_toChabautyEpigraph hQs_tend

/-- **Theorem 3, equivalence (1) ↔ (3)**:
under the hypotheses of `tendsto_epiLSC_iff_forall_ball_le`, weak convergence `Ps → P` on
`(EpiLSC E, τ_e)` holds along `l` if and only if
`Ps i (⋂ j, {r j + α j < infOnSet (closedBall (x j) (r j))}) →`
`P (⋂ j, {r j + α j < infOnSet (interior (closedBall (x j) (r j)))})`
for all `m : ℕ`, `x j ∈ E₀`, `r j ∈ epiGoodBallRadii hE₀_count P`, and `α j : ℚ`. -/
theorem tendsto_epiLSC_iff_forall_ball_gt {ι E : Type*} [MetricSpace E] [ProperSpace E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (hE₀_dense : Dense E₀)
    {Ps : ι → ProbabilityMeasure (EpiLSC E)} {l : Filter ι} {P : ProbabilityMeasure (EpiLSC E)} :
    Tendsto Ps l (𝓝 P) ↔
      ∀ (m : ℕ) (x : Fin m → E) (r : Fin m → ℝ) (α : Fin m → ℚ),
        (∀ j, x j ∈ E₀) → (∀ j, r j ∈ epiGoodBallRadii hE₀_count P) →
        Tendsto (fun i ↦
            (Ps i : Measure (EpiLSC E))
              (⋂ j, {f : EpiLSC E |
                ((r j + (α j : ℝ) : ℝ) : EReal) <
                  infOnSet (Metric.closedBall (x j) (r j)) f})) l
          (𝓝 ((P : Measure (EpiLSC E))
            (⋂ j, {f : EpiLSC E |
              ((r j + (α j : ℝ) : ℝ) : EReal) <
                infOnSet (interior (Metric.closedBall (x j) (r j))) f}))) := by
  let Q : ProbabilityMeasure (ChabautyCloseds (E × ℝ)) := P.map EpiLSC.toChabautyEpigraph
  let E₁ : Set (E × ℝ) := E₀ ×ˢ range ((↑) : ℚ → ℝ)
  have hE₁_count : E₁.Countable := hE₀_count.prod (countable_range ((↑) : ℚ → ℝ))
  have hE₁_dense : Dense E₁ := hE₀_dense.prod Rat.denseRange_cast
  constructor
  · intro hPs m x r α hx hr
    have hPs_top : TendstoTopsoe Ps l P := ProbabilityMeasure.tendsto_iff_tendstoTopsoe.mp hPs
    rw [← measure_iInter_gt_closedBall_eq_interior hE₀_count P x r α hx hr]
    exact tendsto_iInter_gt_infOnSet_of_tendstoTopsoe hPs_top
      (fun j ↦ Metric.closedBall (x j) (r j))
      (fun j ↦ isCompact_closedBall (x j) (r j)) (fun j ↦ r j + (α j : ℝ))
      fun j ↦ continuity_cond_of_mem_epiGoodBallRadii hE₀_count P (α j) (hx j) (hr j)
  · intro h_gt
    let Qs : ι → ProbabilityMeasure (ChabautyCloseds (E × ℝ)) :=
      fun i ↦ (Ps i).map EpiLSC.toChabautyEpigraph
    have hQs_tend : Tendsto Qs l (𝓝 Q) := by
      rw [tendsto_iff_forall_mem_ballUnionClass_tendsto_hit hE₁_count hE₁_dense]
      rintro U ⟨m, hm, p, r, hpr, rfl⟩
      have h_ex : ∀ j : Fin m, ∃ (xj : E) (αj : ℚ),
          xj ∈ E₀ ∧ p j = (xj, (αj : ℝ)) := fun j ↦ by
        obtain ⟨hxj, ⟨αj, hαj⟩⟩ := (hpr j).1
        exact ⟨p j |>.1, αj, hxj, Prod.ext rfl hαj.symm⟩
      choose x α hx hpx using h_ex
      have h_gt_m := h_gt m x r α hx (fun j ↦ (hpr j).2)
      rw [← measure_iInter_gt_closedBall_eq_interior hE₀_count P x r α hx
        (fun j ↦ (hpr j).2)] at h_gt_m
      have h_meas : Measurable (EpiLSC.toChabautyEpigraph :
          EpiLSC E → ChabautyCloseds (E × ℝ)) :=
        EpiLSC.continuous_toChabautyEpigraph.measurable
      have hU_comp : IsCompact (⋃ j : Fin m, Metric.closedBall (p j) (r j)) :=
        isCompact_iUnion fun j ↦ isCompact_closedBall (p j) (r j)
      have h_miss_meas :
          MeasurableSet (chabautyMiss (⋃ j : Fin m, Metric.closedBall (p j) (r j))) :=
        (isOpen_chabautyMiss hU_comp).measurableSet
      have h_pre_miss :
          EpiLSC.toChabautyEpigraph ⁻¹'
              chabautyMiss (⋃ j : Fin m, Metric.closedBall (p j) (r j)) =
            ⋂ j : Fin m, {f : EpiLSC E |
              ((r j + (α j : ℝ) : ℝ) : EReal) <
                infOnSet (Metric.closedBall (x j) (r j)) f} := by
        ext f
        simp only [mem_preimage, mem_chabautyMiss, EpiLSC.coe_toChabautyEpigraph,
          disjoint_iUnion_right, mem_iInter, mem_ofPred_eq]
        refine forall_congr' fun j ↦ ?_
        have hp_eq : p j = (x j, (α j : ℝ)) := hpx j
        have hr_pos : 0 < r j := (hpr j).2.1
        rw [hp_eq, ← closedBall_prod_same, Real.closedBall_eq_Icc, Set.disjoint_iff_inter_eq_empty,
          ← Set.not_nonempty_iff_eq_empty,
          epigraph_inter_prod_Icc_nonempty_iff (isCompact_closedBall (x j) (r j))
            (by linarith : (α j : ℝ) - r j ≤ (α j : ℝ) + r j),
          add_comm (α j : ℝ) (r j), not_le]
      have h_miss_conv :
          Tendsto (fun i ↦ (Qs i : Measure (ChabautyCloseds (E × ℝ)))
              (chabautyMiss (⋃ j : Fin m, Metric.closedBall (p j) (r j)))) l
            (𝓝 ((Q : Measure (ChabautyCloseds (E × ℝ)))
              (chabautyMiss (⋃ j : Fin m, Metric.closedBall (p j) (r j))))) := by
        have h_map_i : ∀ i,
            (Qs i : Measure (ChabautyCloseds (E × ℝ)))
                (chabautyMiss (⋃ j : Fin m, Metric.closedBall (p j) (r j))) =
              (Ps i : Measure (EpiLSC E))
                (⋂ j : Fin m, {f : EpiLSC E |
                  ((r j + (α j : ℝ) : ℝ) : EReal) <
                    infOnSet (Metric.closedBall (x j) (r j)) f}) := fun i ↦ by
          simp only [Qs, ProbabilityMeasure.toMeasure_map]
          rw [Measure.map_apply h_meas h_miss_meas, h_pre_miss]
        have h_map_0 :
            (Q : Measure (ChabautyCloseds (E × ℝ)))
                (chabautyMiss (⋃ j : Fin m, Metric.closedBall (p j) (r j))) =
              (P : Measure (EpiLSC E))
                (⋂ j : Fin m, {f : EpiLSC E |
                  ((r j + (α j : ℝ) : ℝ) : EReal) <
                    infOnSet (Metric.closedBall (x j) (r j)) f}) := by
          simp only [Q, ProbabilityMeasure.toMeasure_map]
          rw [Measure.map_apply h_meas h_miss_meas, h_pre_miss]
        simpa only [h_map_i, h_map_0] using h_gt_m
      have h_hit_eq : ∀ ν : ProbabilityMeasure (ChabautyCloseds (E × ℝ)),
          (ν : Measure (ChabautyCloseds (E × ℝ)))
              (chabautyHit (⋃ j : Fin m, Metric.closedBall (p j) (r j))) =
            1 - (ν : Measure (ChabautyCloseds (E × ℝ)))
              (chabautyMiss (⋃ j : Fin m, Metric.closedBall (p j) (r j))) := fun ν ↦ by
        rw [← compl_chabautyMiss, measure_compl h_miss_meas (measure_ne_top _ _), measure_univ]
      simp_rw [h_hit_eq]
      exact ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h_miss_conv
        (Or.inl ENNReal.one_ne_top)
    exact tendsto_epiLSC_of_tendsto_map_toChabautyEpigraph hQs_tend

/-- **Theorem 3 via Vaughan's proper metric**: on any locally compact, Hausdorff,
second-countable topological space `E`, equipping `E` with `vaughanMetricSpace E` yields the
necessary and sufficient closed-ball characterization of weak convergence on `(EpiLSC E, τ_e)`. -/
theorem tendsto_epiLSC_iff_forall_ball_le_vaughan {ι E : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (hE₀_dense : Dense E₀)
    {Ps : ι → ProbabilityMeasure (EpiLSC E)} {l : Filter ι} {P : ProbabilityMeasure (EpiLSC E)} :
    Tendsto Ps l (𝓝 P) ↔
      let mE : MetricSpace E := vaughanMetricSpace E
      have hP : @ProperSpace E mE.toPseudoMetricSpace := properSpace_vaughanMetricSpace E
      ∀ (m : ℕ) (x : Fin m → E) (r : Fin m → ℝ) (α : Fin m → ℚ),
        (∀ j, x j ∈ E₀) → (∀ j, r j ∈ @epiGoodBallRadii E mE hP E₀ hE₀_count P) →
        Tendsto (fun i ↦
            (Ps i : Measure (EpiLSC E))
              (⋂ j, {f : EpiLSC E |
                infOnSet (@Metric.closedBall E mE.toPseudoMetricSpace (x j) (r j)) f ≤
                  ((r j + (α j : ℝ) : ℝ) : EReal)})) l
          (𝓝 ((P : Measure (EpiLSC E))
            (⋂ j, {f : EpiLSC E |
              infOnSet (interior (@Metric.closedBall E mE.toPseudoMetricSpace (x j) (r j))) f ≤
                ((r j + (α j : ℝ) : ℝ) : EReal)}))) := by
  let mE : MetricSpace E := vaughanMetricSpace E
  have hP : @ProperSpace E mE.toPseudoMetricSpace := properSpace_vaughanMetricSpace E
  exact @tendsto_epiLSC_iff_forall_ball_le ι E mE hP E₀ hE₀_count hE₀_dense Ps l P

/-- **Normal-integrand reformulation of Theorem 3 (lines 484–488)**:
on a proper metric space `E` with countable dense subset `E₀`, a family of normal integrands
`Z i : Ω i → EpiLSC E` epi-converges in distribution to `Z₀ : Ω' → EpiLSC E` along `l` if and
only if `P i {ω | ∀ j, r j + α j < infOnSet (closedBall (x j) (r j)) (Z i ω)} → P' {ω' | ...}`
for all `k : ℕ`, `x j ∈ E₀`, `r j ∈ epiGoodBallRadii hE₀_count ⟨P'.map Z₀, _⟩`, and `α j : ℚ`. -/
theorem tendstoInDistribution_epiLSC_iff {ι E Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    [MetricSpace E] [ProperSpace E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (hE₀_dense : Dense E₀)
    {Z : (i : ι) → Ω i → EpiLSC E} {l : Filter ι} {Z₀ : Ω' → EpiLSC E}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZ : ∀ i, AEMeasurable (Z i) (P i)) (hZ₀ : AEMeasurable Z₀ P') :
    TendstoInDistribution Z l Z₀ P P' ↔
      ∀ (k : ℕ) (x : Fin k → E) (r : Fin k → ℝ) (α : Fin k → ℚ),
        (∀ j, x j ∈ E₀) →
        (∀ j, r j ∈ epiGoodBallRadii hE₀_count ⟨P'.map Z₀, inferInstance⟩) →
        Tendsto (fun i ↦ P i {ω | ∀ j, ((r j + (α j : ℝ) : ℝ) : EReal) <
            infOnSet (Metric.closedBall (x j) (r j)) (Z i ω)}) l
          (𝓝 (P' {ω' | ∀ j, ((r j + (α j : ℝ) : ℝ) : EReal) <
            infOnSet (Metric.closedBall (x j) (r j)) (Z₀ ω')})) := by
  let Ps : ι → ProbabilityMeasure (EpiLSC E) := fun i ↦ ⟨(P i).map (Z i), inferInstance⟩
  let P₀ : ProbabilityMeasure (EpiLSC E) := ⟨P'.map Z₀, inferInstance⟩
  have heq : TendstoInDistribution Z l Z₀ P P' ↔ Tendsto Ps l (𝓝 P₀) :=
    ⟨fun h ↦ h.tendsto, fun h ↦ ⟨hZ, hZ₀, h⟩⟩
  rw [heq, tendsto_epiLSC_iff_forall_ball_gt hE₀_count hE₀_dense (Ps := Ps) (l := l) (P := P₀)]
  refine forall₄_congr fun k x r α ↦ forall₂_congr fun hx hr ↦ ?_
  rw [← measure_iInter_gt_closedBall_eq_interior hE₀_count P₀ x r α hx hr]
  have hS_meas : MeasurableSet
      (⋂ j : Fin k, {f : EpiLSC E |
        ((r j + (α j : ℝ) : ℝ) : EReal) <
          infOnSet (Metric.closedBall (x j) (r j)) f}) :=
    (isOpen_iInter_of_finite fun j ↦
      isOpen_gt_infOnSet_of_isCompact (isCompact_closedBall (x j) (r j))
        (r j + (α j : ℝ))).measurableSet
  have h_map_i : ∀ i,
      (Ps i : Measure (EpiLSC E))
          (⋂ j : Fin k, {f : EpiLSC E |
            ((r j + (α j : ℝ) : ℝ) : EReal) <
              infOnSet (Metric.closedBall (x j) (r j)) f}) =
        P i {ω | ∀ j, ((r j + (α j : ℝ) : ℝ) : EReal) <
          infOnSet (Metric.closedBall (x j) (r j)) (Z i ω)} := fun i ↦ by
    change (P i).map (Z i) _ = P i _
    rw [Measure.map_apply_of_aemeasurable (hZ i) hS_meas,
      show Z i ⁻¹' (⋂ j : Fin k, {f : EpiLSC E | ((r j + (α j : ℝ) : ℝ) : EReal) <
          infOnSet (Metric.closedBall (x j) (r j)) f}) =
        {ω | ∀ j, ((r j + (α j : ℝ) : ℝ) : EReal) <
          infOnSet (Metric.closedBall (x j) (r j)) (Z i ω)} from by ext ω; simp]
  have h_map_0 :
      (P₀ : Measure (EpiLSC E))
          (⋂ j : Fin k, {f : EpiLSC E |
            ((r j + (α j : ℝ) : ℝ) : EReal) <
              infOnSet (Metric.closedBall (x j) (r j)) f}) =
        P' {ω' | ∀ j, ((r j + (α j : ℝ) : ℝ) : EReal) <
          infOnSet (Metric.closedBall (x j) (r j)) (Z₀ ω')} := by
    change P'.map Z₀ _ = P' _
    rw [Measure.map_apply_of_aemeasurable hZ₀ hS_meas,
      show Z₀ ⁻¹' (⋂ j : Fin k, {f : EpiLSC E | ((r j + (α j : ℝ) : ℝ) : EReal) <
          infOnSet (Metric.closedBall (x j) (r j)) f}) =
        {ω' | ∀ j, ((r j + (α j : ℝ) : ℝ) : EReal) <
          infOnSet (Metric.closedBall (x j) (r j)) (Z₀ ω')} from by ext ω'; simp]
  simp_rw [h_map_i, h_map_0]

/-- **Remark 1**: over a locally compact space `E`, a family of normal
integrands `Z i : Ω i → EpiLSC E` converges in distribution to `Z₀` in `(EpiLSC E, τ_e)` along an
arbitrary filter `l` if and only if their closed epigraphs `(Z i ·).toChabautyEpigraph` converge in
distribution to `(Z₀ ·).toChabautyEpigraph` in `(ChabautyCloseds (E × ℝ), τ_F)`. -/
theorem tendstoInDistribution_epiLSC_iff_epi {ι E Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    [TopologicalSpace E] [LocallyCompactSpace E]
    {Z : (i : ι) → Ω i → EpiLSC E} {l : Filter ι} {Z₀ : Ω' → EpiLSC E}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZ : ∀ i, AEMeasurable (Z i) (P i)) (hZ₀ : AEMeasurable Z₀ P') :
    TendstoInDistribution Z l Z₀ P P' ↔
      TendstoInDistribution (fun i ω ↦ (Z i ω).toChabautyEpigraph) l
        (fun ω' ↦ (Z₀ ω').toChabautyEpigraph) P P' := by
  have hcont : Continuous (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)) :=
    EpiLSC.continuous_toChabautyEpigraph
  have h_fn :
      (fun i ↦ ProbabilityMeasure.map ⟨(P i).map (Z i), inferInstance⟩
          (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ))) =
        fun i ↦ ⟨(P i).map (fun ω ↦ (Z i ω).toChabautyEpigraph), inferInstance⟩ := by
    ext i : 1
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map EpiLSC.toChabautyEpigraph (Measure.map (Z i) (P i)) =
      Measure.map (fun ω ↦ (Z i ω).toChabautyEpigraph) (P i)
    exact (AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable (hZ i))
  have h_lim :
      ProbabilityMeasure.map ⟨P'.map Z₀, inferInstance⟩
          (EpiLSC.toChabautyEpigraph : EpiLSC E → ChabautyCloseds (E × ℝ)) =
        ⟨P'.map (fun ω' ↦ (Z₀ ω').toChabautyEpigraph), inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map EpiLSC.toChabautyEpigraph (Measure.map Z₀ P') =
      Measure.map (fun ω' ↦ (Z₀ ω').toChabautyEpigraph) P'
    exact (AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hZ₀)
  constructor
  · intro h
    refine ⟨fun i ↦ hcont.measurable.comp_aemeasurable (hZ i),
      hcont.measurable.comp_aemeasurable hZ₀, ?_⟩
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.tendsto hcont
    simpa only [h_fn, h_lim] using hmap
  · intro hEpi
    refine ⟨hZ, hZ₀, tendsto_epiLSC_of_tendsto_map_toChabautyEpigraph ?_⟩
    rw [h_fn, h_lim]
    exact hEpi.tendsto

end TheoremSufficient

/-! ### 5. Remark 2 and `ℝ` witnesses -/

/-- Discrete `{0, 1}` metric on `Bool` realizing Remark 2's discrete
two-point compact Hausdorff second-countable space. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def discreteBoolMetricSpace : MetricSpace Bool :=
  @MetricSpace.ofDistTopology Bool ⊥
    (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun a ↦ by simp)
    (fun a b ↦ by split_ifs <;> simp_all)
    (fun a b c ↦ by
      by_cases hab : a = b <;> by_cases hbc : b = c <;> simp_all; split_ifs <;> norm_num)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by positivity, fun y hy ↦ by
      have hyx : x = y := by
        by_contra hne
        simp [hne] at hy
        linarith
      exact hyx ▸ hx⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun a b hab ↦ by by_contra hne; simp [hne] at hab)

/-- **Remark 2 (counterexample in discrete metric spaces)**:
on `Bool` equipped with the discrete metric (which is compact, locally compact, Hausdorff, and
second countable), `closedBall true 1 = Set.univ`, whose interior is `Set.univ`, whereas
`ball true 1 = {true}`. Hence `interior (closedBall true 1) ⊈ ball true 1`. -/
theorem not_interior_closedBall_subset_ball_bool :
    let mB : MetricSpace Bool := discreteBoolMetricSpace
    ¬ (@interior Bool mB.toUniformSpace.toTopologicalSpace
          (@Metric.closedBall Bool mB.toPseudoMetricSpace true 1) ⊆
        @Metric.ball Bool mB.toPseudoMetricSpace true 1) := by
  intro mB hsub
  have hcb : @Metric.closedBall Bool mB.toPseudoMetricSpace true 1 = Set.univ := by
    ext b
    change mB.dist b true ≤ 1 ↔ b ∈ Set.univ
    cases b
    · simp only [mem_univ, iff_true]
      change (if false = true then (0 : ℝ) else 1) ≤ 1
      norm_num
    · simp only [mem_univ, iff_true]
      change (if true = true then (0 : ℝ) else 1) ≤ 1
      norm_num
  have hmem : false ∈
      @interior Bool mB.toUniformSpace.toTopologicalSpace
        (@Metric.closedBall Bool mB.toPseudoMetricSpace true 1) := by
    rw [hcb, @interior_univ Bool mB.toUniformSpace.toTopologicalSpace]
    trivial
  have hball : false ∈ @Metric.ball Bool mB.toPseudoMetricSpace true 1 := hsub hmem
  change (if false = true then (0 : ℝ) else 1) < 1 at hball
  norm_num at hball

/-- **Remark 2 (positive equality in nontrivial normed spaces)**:
in any nontrivial real normed vector space `E`, `interior (closedBall x r) = ball x r` for all
`x : E` and `r : ℝ`. -/
theorem interior_closedBall_eq_ball_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (x : E) (r : ℝ) :
    interior (Metric.closedBall x r) = Metric.ball x r :=
  interior_closedBall' x r

end Papers.arxiv_2507_16297
