module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Jia, Peter Frazier, Nathan Kallus,
   Christina Lee Yu, "Experimentation Under Non-stationary Interference", arXiv:2511.06685 (v1),
   https://arxiv.org/abs/2511.06685. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2511_06685.OutcomeCovariance

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional Disintegration and Last-Interaction-Time Covariance Bounds

Formalization of conditional disintegration given the treatment matrix, cluster disjointness from
last interaction time, the Law of Total Covariance decomposition, and exponential covariance bounds
via Last Interaction Time for Su Jia, Peter Frazier, Nathan Kallus, and
Christina Lee Yu, *"Experimentation Under Non-stationary Interference"* (`arXiv:2511.06685v1`).

## Main declarations

* `Papers.arxiv_2511_06685.condExpGiven_fst_jointMeasure_ae_eq`,
  `Papers.arxiv_2511_06685.condCovGiven_fst_jointMeasure_ae_eq`,
  `Papers.arxiv_2511_06685.integral_condCovGiven_fst_jointMeasure`,
  `Papers.arxiv_2511_06685.lotc_fst_jointMeasure`: fiberwise Dirac conditional expectation,
  conditional covariance, and Law of Total Covariance disintegration on `SampleSpace N T S`.
* `Papers.arxiv_2511_06685.disjoint_stClusters_of_lastInteractionTime_le`,
  `Papers.arxiv_2511_06685.indepFun_of_depends_on_stNeighborhood`,
  `Papers.arxiv_2511_06685.verticalDesign_real_inter_exposureEvent_eq`,
  `Papers.arxiv_2511_06685.covariance_htTerm_eq_zero_of_lastInteractionTime_eq_zero`: cluster
  disjointness, neighborhood-level independence under `VerticalDesign`, joint exposure
  factorization, and exact covariance vanishing when $\tau^\star = 0$ and $t < r$.
* `Papers.arxiv_2511_06685.integral_condCovGiven_htTerm_eq_sum`: expectation of conditional
  covariance given $W$.
* `Papers.arxiv_2511_06685.abs_integral_condCovGiven_htTerm_le`: exponential bound on the first
  LOTC term (`\label{prop:red_dot}`, constant `1`).
* `Papers.arxiv_2511_06685.abs_covariance_condExpGiven_htTerm_le`,
  `Papers.arxiv_2511_06685.abs_covariance_condExpGiven_htTerm_le_of_le_sub`:
  neighborhood-restricted midpoint bound (`((1 / 2) / (p * p')) * exp(-(t - \tau^\star) / t_mix)`)
  and conditional-expectation covariance bound.
* `Papers.arxiv_2511_06685.abs_covariance_htTerm_le_of_lastInteractionTime`,
  `Papers.arxiv_2511_06685.abs_covariance_htTerm_le_of_not_closeBy`: Last Interaction Time
  covariance bound (`\label{prop:cov_LIT}`, constant `3 / 4 \le 1`) and non-close-by decay
  corollary.

## Source correspondence

* `_main.tex` (`arXiv:2511.06685v1`):
  - Section 4.1, Proposition `\label{prop:cov_LIT}` (lines 459--465):
    `abs_covariance_htTerm_le_of_lastInteractionTime`.
  - Section 4.1, Corollary `\label{coro:only_close_by_pairs_matter}` (lines 484--492):
    `abs_covariance_htTerm_le_of_not_closeBy`.
  - Appendix B.1, Lemma `\label{lem:exp_cond_cov}` (lines 1106--1114):
    `integral_condCovGiven_htTerm_eq_sum`.
  - Appendix B.1, Proposition `\label{prop:red_dot}` (lines 1148--1153):
    `abs_integral_condCovGiven_htTerm_le`.
  - Appendix B.2, Proposition *"Covariance of Conditional Expectation"* (lines 1202--1207):
    `abs_covariance_condExpGiven_htTerm_le`, `abs_covariance_condExpGiven_htTerm_le_of_le_sub`.

## Formalization Notes

* Appendix B.1, Proposition `\label{prop:red_dot}` (`_main.tex:1148--1153`) writes
  $1 \le t \le t' \le T$ and $t \le \tau^\star(i,i';t) + r$ in its statement while its proof
  invokes `\label{lem:exp_cond_cov}` (requiring $t \ge \tau^\star(i,i';t') + r$), omits absolute
  values, writes exponent $-|t - \tau^\star(i,i';t')| / t_{\mathrm{mix}}$ instead of
  $-(t - \tau^\star(i,i';t')) / t_{\mathrm{mix}}$, and omits the four-term constant (using
  `\label{lem:cov_outcomes}`, the sharper bound `|cov(Y_{it}, Y_{it'} | W)| \le (1/4) exp(...)`
  yields exact constant `1` as formalized in `abs_integral_condCovGiven_htTerm_le`; see
  `README.md#formalization-notes`
  and `exists_cond_cov_reversed_hyp_counterexample` in `Counterexamples.lean`).
* Section 4.1, Proposition `\label{prop:cov_LIT}` (`_main.tex:459--465`) writes the exponent as
  $-|t' - \tau^\star(i,i';t')| / t_{\mathrm{mix}}$ instead of
  $-(t - \tau^\star(i,i';t')) / t_{\mathrm{mix}}$; when $t' = \tau^\star(i,i';t')$ the printed
  exponent vanishes and yields an $O(1)$ upper bound rather than exponential decay in
  $t - \tau^\star$ (see `README.md#formalization-notes` and `exists_cov_lit_exponent_counterexample`
  in
  `Counterexamples.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2511_06685

/-! ### Section 1: Conditional Disintegration and Cluster Disjointness -/

section ConditionalDisintegration

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

private lemma fst_jointMeasure (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) :
    (M.jointMeasure f D).map Prod.fst = D := by
  rw [← Measure.fst, M.jointMeasure_def, Measure.fst_compProd]

private lemma jointMeasure_dirac_le_inv_smul (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    {w : TreatmentMatrix N T} (hDw : D {w} ≠ 0) :
    M.jointMeasure f (Measure.dirac w) ≤ (D {w})⁻¹ • M.jointMeasure f D := by
  rw [Measure.le_iff]
  intro s hs
  have hpt : (fun w' ↦ ({w} : Set (TreatmentMatrix N T)).indicator
      (fun _ ↦ M.condSampleKernel f w (Prod.mk w ⁻¹' s)) w') ≤
      fun w' ↦ M.condSampleKernel f w' (Prod.mk w' ⁻¹' s) := fun w' ↦ by
    by_cases hw' : w' = w
    · subst hw'; simp
    · simp [hw']
  have hmul : M.jointMeasure f (Measure.dirac w) s * D {w} ≤ M.jointMeasure f D s := by
    rw [M.jointMeasure_def f (Measure.dirac w), M.jointMeasure_def f D,
      Measure.dirac_compProd_apply hs, Measure.compProd_apply hs]
    calc M.condSampleKernel f w (Prod.mk w ⁻¹' s) * D {w}
      _ = ∫⁻ w', ({w} : Set (TreatmentMatrix N T)).indicator
            (fun _ ↦ M.condSampleKernel f w (Prod.mk w ⁻¹' s)) w' ∂D := by
          rw [lintegral_indicator (measurableSet_singleton w), lintegral_const,
            Measure.restrict_apply_univ]
      _ ≤ ∫⁻ w', M.condSampleKernel f w' (Prod.mk w' ⁻¹' s) ∂D := lintegral_mono hpt
  calc M.jointMeasure f (Measure.dirac w) s
    _ = M.jointMeasure f (Measure.dirac w) s * (D {w} * (D {w})⁻¹) := by
        rw [ENNReal.mul_inv_cancel hDw (measure_ne_top D _), mul_one]
    _ = (M.jointMeasure f (Measure.dirac w) s * D {w}) * (D {w})⁻¹ := by rw [mul_assoc]
    _ ≤ M.jointMeasure f D s * (D {w})⁻¹ := mul_le_mul' hmul le_rfl
    _ = ((D {w})⁻¹ • M.jointMeasure f D) s := by rw [smul_apply, smul_eq_mul, mul_comm]

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

private lemma memLp_dirac_of_memLp_jointMeasure (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    {X : SampleSpace N T S → ℝ} {p : ℝ≥0∞}
    (hX : MemLp X p (M.jointMeasure f D)) {w : TreatmentMatrix N T} (hDw : D {w} ≠ 0) :
    MemLp X p (M.jointMeasure f (Measure.dirac w)) :=
  hX.of_measure_le_smul (ENNReal.inv_ne_top.mpr hDw) (jointMeasure_dirac_le_inv_smul M f D hDw)

/-- Conditional expectation given the treatment matrix `Prod.fst` under `M.jointMeasure f D`. -/
theorem condExpGiven_fst_jointMeasure_ae_eq (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    {X : SampleSpace N T S → ℝ} (hX : Integrable X (M.jointMeasure f D)) :
    condExpGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T) X (M.jointMeasure f D)
      =ᵐ[M.jointMeasure f D]
      fun ω ↦ ∫ ω', X ω' ∂(M.jointMeasure f (Measure.dirac ω.1)) := by
  let P := M.jointMeasure f D
  let g : TreatmentMatrix N T → ℝ := fun w ↦ ∫ ω', X ω' ∂(M.jointMeasure f (Measure.dirac w))
  have hg_meas : Measurable g := measurable_of_countable g
  have hcomp_meas : Measurable (fun ω : SampleSpace N T S ↦ g ω.1) := hg_meas.comp measurable_fst
  obtain ⟨w₀, _, hw₀⟩ := Finset.exists_max_image univ (fun w ↦ |g w|) univ_nonempty
  have hg_int : Integrable (fun ω : SampleSpace N T S ↦ g ω.1) P :=
    Integrable.of_bound hcomp_meas.aestronglyMeasurable |g w₀|
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hw₀ ω.1 (mem_univ _))
  rw [condExpGiven_def]
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hX
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) ?_).symm
  · rcases hs with ⟨A, _, rfl⟩
    have hs_meas : MeasurableSet (Prod.fst ⁻¹' A : Set (SampleSpace N T S)) :=
      measurable_fst (DiscreteMeasurableSpace.forall_measurableSet A)
    rw [← integral_indicator hs_meas, ← integral_indicator hs_meas,
      M.integral_jointMeasure_eq_sum f D (hg_int.indicator hs_meas),
      M.integral_jointMeasure_eq_sum f D (hX.indicator hs_meas)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    classical
    by_cases hwA : w ∈ A
    · have hae₁ : (Prod.fst ⁻¹' A).indicator (fun ω : SampleSpace N T S ↦ g ω.1)
          =ᵐ[M.jointMeasure f (Measure.dirac w)] fun _ ↦ g w := by
        filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
        have hmem : ω ∈ Prod.fst ⁻¹' A := by simpa [hω] using hwA
        rw [Set.indicator_of_mem hmem, hω]
      have hae₂ : (Prod.fst ⁻¹' A).indicator X =ᵐ[M.jointMeasure f (Measure.dirac w)] X := by
        filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
        have hmem : ω ∈ Prod.fst ⁻¹' A := by simpa [hω] using hwA
        rw [Set.indicator_of_mem hmem]
      rw [integral_congr_ae hae₁, integral_congr_ae hae₂, integral_const, probReal_univ, one_smul]
    · have hae₁ : (Prod.fst ⁻¹' A).indicator (fun ω : SampleSpace N T S ↦ g ω.1)
          =ᵐ[M.jointMeasure f (Measure.dirac w)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
        have hmem : ω ∉ Prod.fst ⁻¹' A := by simpa [hω] using hwA
        simp [hmem]
      have hae₂ : (Prod.fst ⁻¹' A).indicator X =ᵐ[M.jointMeasure f (Measure.dirac w)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
        have hmem : ω ∉ Prod.fst ⁻¹' A := by simpa [hω] using hwA
        simp [hmem]
      rw [integral_congr_ae hae₁, integral_congr_ae hae₂, integral_zero]
  · exact (hg_meas.comp (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable

/-- Conditional covariance given `Prod.fst` under `M.jointMeasure f D` equals the fiberwise
Dirac covariance `P`-almost everywhere. -/
theorem condCovGiven_fst_jointMeasure_ae_eq (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    {X Y : SampleSpace N T S → ℝ} (hX : MemLp X 2 (M.jointMeasure f D))
    (hY : MemLp Y 2 (M.jointMeasure f D)) :
    condCovGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T) X Y (M.jointMeasure f D)
      =ᵐ[M.jointMeasure f D] fun ω ↦ cov[X, Y; M.jointMeasure f (Measure.dirac ω.1)] := by
  let P := M.jointMeasure f D
  let Z : Set (TreatmentMatrix N T) := {w | D {w} = 0}
  have hDZ : D.real Z = 0 := by
    classical
    let s : Finset (TreatmentMatrix N T) := univ.filter fun w ↦ D {w} = 0
    have hs : (s : Set (TreatmentMatrix N T)) = Z := by ext w; simp [s, Z]
    rw [← hs, ← sum_measureReal_singleton s]
    exact Finset.sum_eq_zero fun w hw ↦ by simp [(mem_filter.mp hw).2, Measure.real]
  have hDZ0 : D Z = 0 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top D Z), ← Measure.real, hDZ, ENNReal.ofReal_zero]
  have hae_pos : ∀ᵐ ω ∂P, D {ω.1} ≠ 0 := by
    rw [ae_iff]
    have hpre : {ω : SampleSpace N T S | ¬ D {ω.1} ≠ 0} = Prod.fst ⁻¹' Z := by
      ext ω; simp [Z]
    rw [hpre, ← Measure.map_apply measurable_fst (DiscreteMeasurableSpace.forall_measurableSet Z),
      fst_jointMeasure, hDZ0]
  filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp measurable_fst.comap_le hX hY,
    condExpGiven_fst_jointMeasure_ae_eq M f D (hX.integrable_mul hY),
    condExpGiven_fst_jointMeasure_ae_eq M f D (hX.integrable one_le_two),
    condExpGiven_fst_jointMeasure_ae_eq M f D (hY.integrable one_le_two),
    hae_pos] with ω hformula hXY hX' hY' hDpos
  have hX_dir := memLp_dirac_of_memLp_jointMeasure M f D hX hDpos
  have hY_dir := memLp_dirac_of_memLp_jointMeasure M f D hY hDpos
  change condCovGiven Prod.fst X Y P ω = cov[X, Y; M.jointMeasure f (Measure.dirac ω.1)]
  rw [condCovGiven_def, hformula]
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [← condExpGiven_def (Prod.fst : SampleSpace N T S → TreatmentMatrix N T) (X * Y) P,
    ← condExpGiven_def (Prod.fst : SampleSpace N T S → TreatmentMatrix N T) X P,
    ← condExpGiven_def (Prod.fst : SampleSpace N T S → TreatmentMatrix N T) Y P,
    hXY, hX', hY', covariance_eq_sub hX_dir hY_dir]

/-- Expectation of conditional covariance given `Prod.fst` equals the `D`-weighted sum of Dirac
covariances. -/
theorem integral_condCovGiven_fst_jointMeasure (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    {X Y : SampleSpace N T S → ℝ} (hX : MemLp X 2 (M.jointMeasure f D))
    (hY : MemLp Y 2 (M.jointMeasure f D)) :
    ∫ ω, condCovGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T) X Y
        (M.jointMeasure f D) ω ∂(M.jointMeasure f D) =
      ∑ w : TreatmentMatrix N T, D.real {w} * cov[X, Y; M.jointMeasure f (Measure.dirac w)] := by
  let P := M.jointMeasure f D
  let c : TreatmentMatrix N T → ℝ := fun w ↦ cov[X, Y; M.jointMeasure f (Measure.dirac w)]
  have hc_meas : Measurable (fun ω : SampleSpace N T S ↦ c ω.1) :=
    (measurable_of_countable c).comp measurable_fst
  obtain ⟨w₀, _, hw₀⟩ := Finset.exists_max_image univ (fun w ↦ |c w|) univ_nonempty
  have hc_int : Integrable (fun ω : SampleSpace N T S ↦ c ω.1) P :=
    Integrable.of_bound hc_meas.aestronglyMeasurable |c w₀|
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hw₀ ω.1 (mem_univ _))
  rw [integral_congr_ae (condCovGiven_fst_jointMeasure_ae_eq M f D hX hY),
    M.integral_jointMeasure_eq_sum f D hc_int]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  have hae : (fun ω : SampleSpace N T S ↦ c ω.1) =ᵐ[M.jointMeasure f (Measure.dirac w)]
      fun _ ↦ c w := by
    filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
    simp [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Law of Total Covariance** on `M.jointMeasure f D` conditioned on the treatment matrix
`W = Prod.fst`. -/
theorem lotc_fst_jointMeasure (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    {X Y : SampleSpace N T S → ℝ} (hX : MemLp X 2 (M.jointMeasure f D))
    (hY : MemLp Y 2 (M.jointMeasure f D)) :
    cov[X, Y; M.jointMeasure f D] =
      (∑ w : TreatmentMatrix N T, D.real {w} * cov[X, Y; M.jointMeasure f (Measure.dirac w)]) +
        cov[fun w ↦ ∫ ω, X ω ∂(M.jointMeasure f (Measure.dirac w)),
          fun w ↦ ∫ ω, Y ω ∂(M.jointMeasure f (Measure.dirac w)); D] := by
  let P := M.jointMeasure f D
  let g₁ : TreatmentMatrix N T → ℝ := fun w ↦ ∫ ω, X ω ∂(M.jointMeasure f (Measure.dirac w))
  let g₂ : TreatmentMatrix N T → ℝ := fun w ↦ ∫ ω, Y ω ∂(M.jointMeasure f (Measure.dirac w))
  have hlotc := (integral_condCovGiven_add_covariance (W := (Prod.fst : SampleSpace N T S → _))
    measurable_fst hX hY).symm
  rw [hlotc]
  congr 1
  · exact integral_condCovGiven_fst_jointMeasure M f D hX hY
  · have hae₁ := condExpGiven_fst_jointMeasure_ae_eq M f D (hX.integrable one_le_two)
    have hae₂ := condExpGiven_fst_jointMeasure_ae_eq M f D (hY.integrable one_le_two)
    rw [covariance_congr_ae hae₁ hae₂]
    have hm := covariance_map_fun (X := g₁) (Y := g₂)
      (Z := (Prod.fst : SampleSpace N T S → TreatmentMatrix N T))
      (measurable_of_countable g₁).aestronglyMeasurable
      (measurable_of_countable g₂).aestronglyMeasurable measurable_fst.aemeasurable (μ := P)
    rw [fst_jointMeasure] at hm
    exact hm.symm

/-- Cluster disjointness from last interaction time: if `lastInteractionTime V G i i' t' ≤`
`t.val - r₁`, then `stClusters V G r₁ i t` and `stClusters V G r₂ i' t'` are disjoint for every
`r₂`. -/
theorem disjoint_stClusters_of_lastInteractionTime_le {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) {i i' : Fin N} {t' t : Fin T} {r₁ : ℕ}
    (hlit : lastInteractionTime V G i i' t' ≤ t.val - r₁) (r₂ : ℕ) :
    Disjoint (stClusters V G r₁ i t) (stClusters V G r₂ i' t') := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rcases mem_stClusters_iff.mp hc₁ with ⟨⟨j, τ⟩, hjτ, hjτc⟩
  rcases mem_stClusters_iff.mp hc₂ with ⟨⟨j', τ'⟩, hj'τ', hj'τ'c⟩
  have hτ_lo : t.val - r₁ ≤ τ.val := (mem_stNeighborhood_iff.mp hjτ).1
  have hj_nb : j ∈ neighborhood G τ i := (mem_stNeighborhood_iff.mp hjτ).2.2
  have hτ'_hi : τ'.val ≤ t'.val := (mem_stNeighborhood_iff.mp hj'τ').2.1
  have hj'_nb : j' ∈ neighborhood G τ' i' := (mem_stNeighborhood_iff.mp hj'τ').2.2
  have hce : V.clusterOf j τ = V.clusterOf j' τ' := hjτc.trans hj'τ'c.symm
  rw [V.clusterOf_def j τ, V.clusterOf_def j' τ'] at hce
  have hk_eq : V.timeBlockIndex τ = V.timeBlockIndex τ' := congrArg Sigma.fst hce
  set k : Fin (T / ℓ) := V.timeBlockIndex τ'
  have hτk : τ ∈ V.timeBlock k := V.mem_timeBlock_iff.mpr hk_eq
  have hτ'k : τ' ∈ V.timeBlock k := V.mem_timeBlock_timeBlockIndex τ'
  have hB_eq : V.spatialBlockOf k j = V.spatialBlockOf k j' := by
    have hsp := congrArg (fun x : V.Cluster ↦ x.2.1) hce
    dsimp only at hsp
    rwa [hk_eq] at hsp
  have hrel : cigRel V G k i i' := by
    refine ⟨V.spatialBlockOf k j', V.spatialBlockOf_mem_parts k j', ?_, ?_⟩
    · exact ⟨τ, hτk, j, hj_nb, hB_eq ▸ V.mem_spatialBlockOf_self k j⟩
    · exact ⟨τ', hτ'k, j', hj'_nb, V.mem_spatialBlockOf_self k j'⟩
  have hk_le : k.val ≤ t'.val / ℓ := Nat.div_le_div_right hτ'_hi
  have hτ_lt : τ.val < (k.val + 1) * ℓ := (V.mem_timeBlock_iff_Ico.mp hτk).2
  rw [lastInteractionTime_def] at hlit
  set m : ℕ := sSup ((fun k' : Fin (T / ℓ) ↦ k'.val + 1) ''
    {k' : Fin (T / ℓ) | k'.val ≤ t'.val / ℓ ∧ cigRel V G k' i i'})
  have hm_lt : m * ℓ < (k.val + 1) * ℓ := lt_of_le_of_lt (hlit.trans hτ_lo) hτ_lt
  have hm_le : m ≤ k.val := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hm_lt)
  have hlit_kl : lastInteractionTime V G i i' t' ≤ k.val * ℓ := by
    rw [lastInteractionTime_def]
    exact Nat.mul_le_mul_right ℓ hm_le
  exact not_cigRel_of_lastInteractionTime_le V G hk_le hlit_kl hrel

/-- Two functions of `W` that factor through `stNeighborhood G r₁ i t` and
`stNeighborhood G r₂ i' t'` are independent under `V.design` whenever the touched clusters are
disjoint. -/
theorem indepFun_of_depends_on_stNeighborhood {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) {r₁ r₂ : ℕ} {i i' : Fin N} {t t' : Fin T}
    (hdisj : Disjoint (stClusters V G r₁ i t) (stClusters V G r₂ i' t'))
    {F₁ F₂ : TreatmentMatrix N T → ℝ}
    (hF₁ : ∀ w₁ w₂, (∀ p ∈ stNeighborhood G r₁ i t, w₁ p.1 p.2 = w₂ p.1 p.2) → F₁ w₁ = F₁ w₂)
    (hF₂ : ∀ w₁ w₂, (∀ p ∈ stNeighborhood G r₂ i' t', w₁ p.1 p.2 = w₂ p.1 p.2) → F₂ w₁ = F₂ w₂) :
    IndepFun F₁ F₂ V.design := by
  classical
  let S₁ := stClusters V G r₁ i t
  let S₂ := stClusters V G r₂ i' t'
  let μ : Measure (V.Cluster → Bool) := Measure.pi fun _ ↦ fairBernoulli
  have hind_pi : iIndepFun (fun c (z : V.Cluster → Bool) ↦ z c) μ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hind_fin : (fun (z : V.Cluster → Bool) (c : S₁) ↦ z c.1) ⟂ᵢ[μ]
      (fun (z : V.Cluster → Bool) (c : S₂) ↦ z c.1) :=
    hind_pi.indepFun_finset S₁ S₂ hdisj fun c ↦ measurable_pi_apply c
  let ext₁ (u : S₁ → Bool) : V.Cluster → Bool := fun c ↦ if hc : c ∈ S₁ then u ⟨c, hc⟩ else false
  let ext₂ (u : S₂ → Bool) : V.Cluster → Bool := fun c ↦ if hc : c ∈ S₂ then u ⟨c, hc⟩ else false
  let φ₁ : (S₁ → Bool) → ℝ := fun u ↦ F₁ (V.clusterAssign (ext₁ u))
  let φ₂ : (S₂ → Bool) → ℝ := fun u ↦ F₂ (V.clusterAssign (ext₂ u))
  have hcomp_ind : (fun z : V.Cluster → Bool ↦ F₁ (V.clusterAssign z)) ⟂ᵢ[μ]
      (fun z ↦ F₂ (V.clusterAssign z)) := by
    have h1 : (fun z : V.Cluster → Bool ↦ F₁ (V.clusterAssign z)) =
        φ₁ ∘ fun z (c : S₁) ↦ z c.1 := by
      ext z; dsimp [φ₁]
      refine hF₁ _ _ fun p hp ↦ ?_
      have hc : V.clusterOf p.1 p.2 ∈ S₁ := mem_stClusters_iff.mpr ⟨p, hp, rfl⟩
      simp [ext₁, hc]
    have h2 : (fun z : V.Cluster → Bool ↦ F₂ (V.clusterAssign z)) =
        φ₂ ∘ fun z (c : S₂) ↦ z c.1 := by
      ext z; dsimp [φ₂]
      refine hF₂ _ _ fun p hp ↦ ?_
      have hc : V.clusterOf p.1 p.2 ∈ S₂ := mem_stClusters_iff.mpr ⟨p, hp, rfl⟩
      simp [ext₂, hc]
    rw [h1, h2]
    exact hind_fin.comp (measurable_of_countable φ₁) (measurable_of_countable φ₂)
  rw [indepFun_iff_measure_inter_preimage_eq_mul, V.design_def]
  intro A B hA hB
  have hmca : Measurable V.clusterAssign := measurable_of_countable _
  have hmF₁ : MeasurableSet (F₁ ⁻¹' A) := DiscreteMeasurableSpace.forall_measurableSet _
  have hmF₂ : MeasurableSet (F₂ ⁻¹' B) := DiscreteMeasurableSpace.forall_measurableSet _
  rw [Measure.map_apply hmca (hmF₁.inter hmF₂), Measure.map_apply hmca hmF₁,
    Measure.map_apply hmca hmF₂]
  exact hcomp_ind.measure_inter_preimage_eq_mul A B hA hB

/-- Factorization of joint exposure probability under a vertical design when
`lastInteractionTime V G i i' t' + r ≤ t.val`. -/
theorem verticalDesign_real_inter_exposureEvent_eq {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) {i i' : Fin N} {t' t : Fin T}
    (hlit : lastInteractionTime V G i i' t' + r ≤ t.val) (a a' : Bool) :
    V.design.real (exposureEvent G r i t a ∩ exposureEvent G r i' t' a') =
      exposureProb G V.design r i t a * exposureProb G V.design r i' t' a' := by
  have hdisj : Disjoint (stClusters V G r i t) (stClusters V G r i' t') :=
    disjoint_stClusters_of_lastInteractionTime_le V G (Nat.le_sub_of_add_le hlit) r
  have hind : IndepFun (exposureIndicator G r i t a) (exposureIndicator G r i' t' a') V.design := by
    refine indepFun_of_depends_on_stNeighborhood V G hdisj ?_ ?_
    · intro w₁ w₂ hag
      have hev : w₁ ∈ exposureEvent G r i t a ↔ w₂ ∈ exposureEvent G r i t a := by
        simp only [mem_exposureEvent_iff]
        exact ⟨fun h p hp ↦ (hag p hp).symm.trans (h p hp),
          fun h p hp ↦ (hag p hp).trans (h p hp)⟩
      by_cases hw : w₁ ∈ exposureEvent G r i t a
      · simp [hw, hev.mp hw]
      · simp [hw, mt hev.mpr hw]
    · intro w₁ w₂ hag
      have hev : w₁ ∈ exposureEvent G r i' t' a' ↔ w₂ ∈ exposureEvent G r i' t' a' := by
        simp only [mem_exposureEvent_iff]
        exact ⟨fun h p hp ↦ (hag p hp).symm.trans (h p hp),
          fun h p hp ↦ (hag p hp).trans (h p hp)⟩
      by_cases hw : w₁ ∈ exposureEvent G r i' t' a'
      · simp [hw, hev.mp hw]
      · simp [hw, mt hev.mpr hw]
  have hpre₁ : exposureIndicator G r i t a ⁻¹' {1} = exposureEvent G r i t a := by
    ext w; by_cases hw : w ∈ exposureEvent G r i t a <;> simp [hw]
  have hpre₂ : exposureIndicator G r i' t' a' ⁻¹' {1} = exposureEvent G r i' t' a' := by
    ext w; by_cases hw : w ∈ exposureEvent G r i' t' a' <;> simp [hw]
  have hmeas := hind.measure_inter_preimage_eq_mul {1} {1} (measurableSet_singleton 1)
    (measurableSet_singleton 1)
  rw [hpre₁, hpre₂] at hmeas
  rw [exposureProb_def, exposureProb_def, Measure.real, Measure.real, Measure.real, hmeas,
    ENNReal.toReal_mul]

private lemma integral_outcome_dirac_congr_stNeighborhood (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] {i : Fin N} {t : Fin T} {r : ℕ} (htr : t.val ≤ r)
    {w₁ w₂ : TreatmentMatrix N T}
    (hagree : ∀ p ∈ stNeighborhood M.graph r i t, w₁ p.1 p.2 = w₂ p.1 p.2) :
    ∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w₁)) =
      ∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w₂)) := by
  rw [M.integral_outcome_dirac f w₁ i t, M.integral_outcome_dirac f w₂ i t]
  have hloc : localTreatment M.graph w₁ t i = localTreatment M.graph w₂ t i :=
    localTreatment_congr fun j hj ↦
      hagree (j, t) (mem_stNeighborhood_iff.mpr ⟨Nat.sub_le _ _, le_rfl, hj⟩)
  have htrans : M.unitTransitionFromTo w₁ i 0 t.val = M.unitTransitionFromTo w₂ i 0 t.val := by
    refine M.unitTransitionFromTo_congr i (Nat.zero_le t.val) t.isLt.le fun τ _ hτ j hj ↦ ?_
    refine hagree (j, τ) (mem_stNeighborhood_iff.mpr ⟨?_, hτ.le, hj⟩)
    omega
  rw [hloc, htrans]

private lemma integral_htTerm_dirac_congr_stNeighborhood (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T))
    {r₀ r : ℕ} (hr : r₀ ≤ r) {i : Fin N} {t : Fin T} (htr : t.val ≤ r)
    {w₁ w₂ : TreatmentMatrix N T}
    (hagree : ∀ p ∈ stNeighborhood M.graph r i t, w₁ p.1 p.2 = w₂ p.1 p.2) :
    ∫ ω, htTerm M D r₀ i t ω ∂(M.jointMeasure f (Measure.dirac w₁)) =
      ∫ ω, htTerm M D r₀ i t ω ∂(M.jointMeasure f (Measure.dirac w₂)) := by
  have heval (w : TreatmentMatrix N T) :
      ∫ ω, htTerm M D r₀ i t ω ∂(M.jointMeasure f (Measure.dirac w)) =
        (exposureIndicator M.graph r₀ i t true w / exposureProb M.graph D r₀ i t true -
          exposureIndicator M.graph r₀ i t false w / exposureProb M.graph D r₀ i t false) *
          ∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w)) := by
    have hae : htTerm M D r₀ i t =ᵐ[M.jointMeasure f (Measure.dirac w)] fun ω ↦
        (exposureIndicator M.graph r₀ i t true w / exposureProb M.graph D r₀ i t true -
          exposureIndicator M.graph r₀ i t false w / exposureProb M.graph D r₀ i t false) *
          M.outcome i t ω := by
      filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
      simp only [htTerm_apply, htUnitOutcome_apply, hω]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
  have hind_eq (a : Bool) : exposureIndicator M.graph r₀ i t a w₁ =
      exposureIndicator M.graph r₀ i t a w₂ := by
    have hsub := stNeighborhood_mono M.graph hr i t
    have hev : w₁ ∈ exposureEvent M.graph r₀ i t a ↔ w₂ ∈ exposureEvent M.graph r₀ i t a := by
      simp only [mem_exposureEvent_iff]
      exact ⟨fun h p hp ↦ (hagree p (hsub hp)).symm.trans (h p hp),
        fun h p hp ↦ (hagree p (hsub hp)).trans (h p hp)⟩
    by_cases hw : w₁ ∈ exposureEvent M.graph r₀ i t a
    · simp [hw, hev.mp hw]
    · simp [hw, mt hev.mpr hw]
  rw [heval w₁, heval w₂, hind_eq true, hind_eq false,
    integral_outcome_dirac_congr_stNeighborhood M f htr hagree]

/-- Exact vanishing when `lastInteractionTime V M.graph i i' t' = 0` and `t.val < r`. -/
theorem covariance_htTerm_eq_zero_of_lastInteractionTime_eq_zero {ℓ : ℕ}
    (M : InterferenceModel N T S) (f : Measure S) [IsProbabilityMeasure f]
    (V : VerticalDesign N T ℓ) (r : ℕ) {i i' : Fin N} {t' t : Fin T}
    (hlit : lastInteractionTime V M.graph i i' t' = 0) (htr : t.val < r) :
    cov[htTerm M V.design r i t, htTerm M V.design r i' t'; M.jointMeasure f V.design] = 0 := by
  have hii' : i ≠ i' := by
    rintro rfl
    rw [lastInteractionTime_self] at hlit
    have hpos : 0 < (t'.val / ℓ + 1) * ℓ := Nat.mul_pos (Nat.succ_pos _) V.blockLen_pos
    omega
  rw [lotc_fst_jointMeasure M f V.design (memLp_two_htTerm M f V.design r i t)
    (memLp_two_htTerm M f V.design r i' t')]
  have hterm1 : ∑ w : TreatmentMatrix N T, V.design.real {w} *
      cov[htTerm M V.design r i t, htTerm M V.design r i' t'; M.jointMeasure f (Measure.dirac w)] =
      0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hae₁ : htTerm M V.design r i t =ᵐ[M.jointMeasure f (Measure.dirac w)] fun ω ↦
        (exposureIndicator M.graph r i t true w / exposureProb M.graph V.design r i t true -
          exposureIndicator M.graph r i t false w / exposureProb M.graph V.design r i t false) *
          M.outcome i t ω := by
      filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
      simp only [htTerm_apply, htUnitOutcome_apply, hω]
      ring
    have hae₂ : htTerm M V.design r i' t' =ᵐ[M.jointMeasure f (Measure.dirac w)] fun ω ↦
        (exposureIndicator M.graph r i' t' true w / exposureProb M.graph V.design r i' t' true -
          exposureIndicator M.graph r i' t' false w / exposureProb M.graph V.design r i' t' false) *
          M.outcome i' t' ω := by
      filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
      simp only [htTerm_apply, htUnitOutcome_apply, hω]
      ring
    rw [covariance_congr_ae hae₁ hae₂, covariance_const_mul_left, covariance_const_mul_right,
      abs_covariance_outcome_dirac_of_ne M f w hii' t t', mul_zero, mul_zero, mul_zero]
  have hnb_eq : stNeighborhood M.graph t.val i t = stNeighborhood M.graph r i t := by
    ext p
    simp only [mem_stNeighborhood_iff]
    have h1 : t.val - t.val = 0 := Nat.sub_self t.val
    have h2 : t.val - r = 0 := Nat.sub_eq_zero_of_le htr.le
    rw [h1, h2]
  have hclust_eq : stClusters V M.graph r i t = stClusters V M.graph t.val i t := by
    simp only [stClusters_def, hnb_eq]
  have hdisj : Disjoint (stClusters V M.graph r i t)
      (stClusters V M.graph (max r t'.val) i' t') := by
    rw [hclust_eq]
    exact disjoint_stClusters_of_lastInteractionTime_le V M.graph
      (hlit.le.trans (Nat.zero_le _)) (max r t'.val)
  let g₁ : TreatmentMatrix N T → ℝ := fun w ↦
    ∫ ω, htTerm M V.design r i t ω ∂(M.jointMeasure f (Measure.dirac w))
  let g₂ : TreatmentMatrix N T → ℝ := fun w ↦
    ∫ ω, htTerm M V.design r i' t' ω ∂(M.jointMeasure f (Measure.dirac w))
  have hind : IndepFun g₁ g₂ V.design := by
    refine indepFun_of_depends_on_stNeighborhood V M.graph hdisj ?_ ?_
    · intro w₁ w₂ hagree
      exact integral_htTerm_dirac_congr_stNeighborhood M f V.design le_rfl htr.le hagree
    · intro w₁ w₂ hagree
      exact integral_htTerm_dirac_congr_stNeighborhood M f V.design (le_max_left r t'.val)
        (le_max_right r t'.val) hagree
  obtain ⟨w₁, _, hw₁⟩ := Finset.exists_max_image univ (fun w ↦ |g₁ w|) univ_nonempty
  obtain ⟨w₂, _, hw₂⟩ := Finset.exists_max_image univ (fun w ↦ |g₂ w|) univ_nonempty
  have hg₁_lp : MemLp g₁ 2 V.design := MemLp.of_bound
    (measurable_of_countable g₁).aestronglyMeasurable |g₁ w₁|
    (Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hw₁ w (mem_univ _))
  have hg₂_lp : MemLp g₂ 2 V.design := MemLp.of_bound
    (measurable_of_countable g₂).aestronglyMeasurable |g₂ w₂|
    (Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hw₂ w (mem_univ _))
  rw [hterm1, zero_add, hind.covariance_eq_zero hg₁_lp hg₂_lp]

end ConditionalDisintegration

/-! ### Section 2: Covariance Bounds via Last Interaction Time -/

section LITCovaBounds

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

/-- **Expectation of conditional covariance given `W`**:
for `lastInteractionTime V M.graph i i' t' + r ≤ t.val`, `E[cov[htTerm i t, htTerm i' t' | W]]`
equals `∑_{a,a'} (-1)^{a+a'} E[cov[Y_{it}, Y_{i't'} | W] | E_{a,a'}]`. -/
theorem integral_condCovGiven_htTerm_eq_sum {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ) (r : ℕ)
    {i i' : Fin N} {t' t : Fin T}
    (hlit : lastInteractionTime V M.graph i i' t' + r ≤ t.val) :
    ∫ ω, condCovGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T)
        (htTerm M V.design r i t) (htTerm M V.design r i' t')
        (M.jointMeasure f V.design) ω ∂(M.jointMeasure f V.design) =
      ∑ a : Bool, ∑ a' : Bool, (if a = a' then (1 : ℝ) else -1) *
        ∫ w, cov[M.outcome i t, M.outcome i' t'; M.jointMeasure f (Measure.dirac w)]
          ∂(V.design[|exposureEvent M.graph r i t a ∩ exposureEvent M.graph r i' t' a']) := by
  rw [integral_condCovGiven_fst_jointMeasure M f V.design (memLp_two_htTerm M f V.design r i t)
    (memLp_two_htTerm M f V.design r i' t')]
  let p := exposureProb M.graph V.design r i t true
  let p' := exposureProb M.graph V.design r i' t' true
  have hp_pos : 0 < p := V.exposureProb_pos M.graph r i t true
  have hp'_pos : 0 < p' := V.exposureProb_pos M.graph r i' t' true
  have hp_eq : exposureProb M.graph V.design r i t false = p :=
    (V.exposureProb_true_eq_false M.graph r i t).symm
  have hp'_eq : exposureProb M.graph V.design r i' t' false = p' :=
    (V.exposureProb_true_eq_false M.graph r i' t').symm
  have hcov_w (w : TreatmentMatrix N T) :
      cov[htTerm M V.design r i t, htTerm M V.design r i' t'; M.jointMeasure f (Measure.dirac w)] =
        ∑ a : Bool, ∑ a' : Bool, (if a = a' then (1 : ℝ) else -1) *
          ((exposureIndicator M.graph r i t a w * exposureIndicator M.graph r i' t' a' w) /
            (p * p')) *
          cov[M.outcome i t, M.outcome i' t'; M.jointMeasure f (Measure.dirac w)] := by
    have hae₁ : htTerm M V.design r i t =ᵐ[M.jointMeasure f (Measure.dirac w)] fun ω ↦
        ((exposureIndicator M.graph r i t true w -
          exposureIndicator M.graph r i t false w) / p) * M.outcome i t ω := by
      filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
      simp only [htTerm_apply, htUnitOutcome_apply, hω, hp_eq, p]; ring
    have hae₂ : htTerm M V.design r i' t' =ᵐ[M.jointMeasure f (Measure.dirac w)] fun ω ↦
        ((exposureIndicator M.graph r i' t' true w -
          exposureIndicator M.graph r i' t' false w) / p') * M.outcome i' t' ω := by
      filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
      simp only [htTerm_apply, htUnitOutcome_apply, hω, hp'_eq, p']; ring
    rw [covariance_congr_ae hae₁ hae₂, covariance_const_mul_left, covariance_const_mul_right]
    simp only [Fintype.sum_bool, ite_true, Bool.true_eq_false, ite_false, Bool.false_eq_true]
    ring
  simp_rw [hcov_w, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  let E : Set (TreatmentMatrix N T) :=
    exposureEvent M.graph r i t a ∩ exposureEvent M.graph r i' t' a'
  have hE_real : V.design.real E = p * p' := by
    rw [verticalDesign_real_inter_exposureEvent_eq V M.graph r hlit a a']
    cases a <;> cases a' <;> simp [p, p', hp_eq, hp'_eq]
  have hE_ne0 : V.design E ≠ 0 := fun h0 ↦ by
    have hr0 : V.design.real E = 0 := by simp [Measure.real, h0]
    rw [hE_real] at hr0
    exact (mul_pos hp_pos hp'_pos).ne' hr0
  have hint_cond :
      ∫ w, cov[M.outcome i t, M.outcome i' t'; M.jointMeasure f (Measure.dirac w)]
          ∂(V.design[|E]) =
        ∑ w : TreatmentMatrix N T, V.design.real {w} *
          ((exposureIndicator M.graph r i t a w * exposureIndicator M.graph r i' t' a' w) /
            (p * p')) *
          cov[M.outcome i t, M.outcome i' t'; M.jointMeasure f (Measure.dirac w)] := by
    rw [integral_fintype (Integrable.of_finite)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [smul_eq_mul]
    have hcond_w : (V.design[|E]).real {w} =
        V.design.real {w} *
          ((exposureIndicator M.graph r i t a w * exposureIndicator M.graph r i' t' a' w) /
            (p * p')) := by
      classical
      rw [Measure.real, cond_apply (DiscreteMeasurableSpace.forall_measurableSet E),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, hE_real]
      by_cases hw : w ∈ E
      · have hw₁ : w ∈ exposureEvent M.graph r i t a := hw.1
        have hw₂ : w ∈ exposureEvent M.graph r i' t' a' := hw.2
        have hinter : E ∩ {w} = {w} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hw)
        rw [hinter, ← Measure.real, exposureIndicator_of_mem hw₁, exposureIndicator_of_mem hw₂]
        ring
      · have hinter : E ∩ {w} = ∅ := Set.disjoint_iff_inter_eq_empty.mp
          (Set.disjoint_singleton_right.mpr hw)
        rw [hinter, measure_empty, ENNReal.toReal_zero, mul_zero]
        by_cases hw₁ : w ∈ exposureEvent M.graph r i t a
        · have hw₂ : w ∉ exposureEvent M.graph r i' t' a' := fun h ↦ hw ⟨hw₁, h⟩
          simp [exposureIndicator_of_mem hw₁, exposureIndicator_of_notMem hw₂]
        · simp [exposureIndicator_of_notMem hw₁]
    rw [hcond_w]
  rw [hint_cond, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- **Exponential bound on the first Law-of-Total-Covariance term**:
whenever `lastInteractionTime V M.graph i i' t' + r ≤ t.val`,
`|E[cov[htTerm i t, htTerm i' t' | W]]| ≤ exp(-(t - τ*) / tMix)`. -/
theorem abs_integral_condCovGiven_htTerm_le {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) {i i' : Fin N} {t' t : Fin T}
    (hlit : lastInteractionTime V M.graph i i' t' + r ≤ t.val) :
    |∫ ω, condCovGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T)
        (htTerm M V.design r i t) (htTerm M V.design r i' t')
        (M.jointMeasure f V.design) ω ∂(M.jointMeasure f V.design)| ≤
      Real.exp (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) := by
  rw [integral_condCovGiven_htTerm_eq_sum M f V r hlit]
  by_cases hii' : i = i'
  · subst hii'
    set τstar : ℕ := lastInteractionTime V M.graph i i t'
    have hτstar_eq : τstar = (t'.val / ℓ + 1) * ℓ := lastInteractionTime_self V M.graph i t'
    have ht'_lt_τ : t'.val < τstar := by
      rw [hτstar_eq]
      linarith [Nat.lt_div_mul_add V.blockLen_pos (a := t'.val), Nat.div_add_mod t'.val ℓ]
    have hτ_le_t : τstar ≤ t.val := le_trans (Nat.le_add_right τstar r) hlit
    have htt' : t'.val < t.val := lt_of_lt_of_le ht'_lt_τ hτ_le_t
    have htMix : 0 < tMix := (M.isRapidMixing_iff.mp hm).1
    have hexp_le : Real.exp (-((t.val - t'.val : ℕ) : ℝ) / tMix) ≤
        Real.exp (-((t.val - τstar : ℕ) : ℝ) / tMix) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ htMix.le)
      have hsub : t.val - τstar ≤ t.val - t'.val := Nat.sub_le_sub_left ht'_lt_τ.le t.val
      exact neg_le_neg (Nat.cast_le.mpr hsub)
    have hterm (a a' : Bool) :
        |(if a = a' then (1 : ℝ) else -1) *
            ∫ w, cov[M.outcome i t, M.outcome i t'; M.jointMeasure f (Measure.dirac w)]
              ∂(V.design[|exposureEvent M.graph r i t a ∩ exposureEvent M.graph r i t' a'])| ≤
          (1 / 4 : ℝ) * Real.exp (-((t.val - τstar : ℕ) : ℝ) / tMix) := by
      let E := exposureEvent M.graph r i t a ∩ exposureEvent M.graph r i t' a'
      have hE_real : V.design.real E =
          exposureProb M.graph V.design r i t a * exposureProb M.graph V.design r i t' a' :=
        verticalDesign_real_inter_exposureEvent_eq V M.graph r hlit a a'
      have hE_pos : 0 < V.design.real E := by
        rw [hE_real]
        exact mul_pos (V.exposureProb_pos M.graph r i t a) (V.exposureProb_pos M.graph r i t' a')
      have hE_ne0 : V.design E ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hE_pos
      have : IsProbabilityMeasure (V.design[|E]) := cond_isProbabilityMeasure hE_ne0
      have hsign : |(if a = a' then (1 : ℝ) else -1)| = 1 := by by_cases h : a = a' <;> simp [h]
      rw [abs_mul, hsign, one_mul]
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ w, |cov[M.outcome i t, M.outcome i t'; M.jointMeasure f (Measure.dirac w)]|
            ∂(V.design[|E])
        _ ≤ ∫ _ : TreatmentMatrix N T,
              (1 / 4 : ℝ) * Real.exp (-((t.val - t'.val : ℕ) : ℝ) / tMix) ∂(V.design[|E]) :=
            integral_mono (Integrable.of_finite) (Integrable.of_finite) fun w ↦
              abs_covariance_outcome_dirac_of_lt M f hm w i htt'
        _ = (1 / 4 : ℝ) * Real.exp (-((t.val - t'.val : ℕ) : ℝ) / tMix) := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ (1 / 4 : ℝ) * Real.exp (-((t.val - τstar : ℕ) : ℝ) / tMix) :=
            mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    calc |∑ a : Bool, ∑ a' : Bool, _|
      _ ≤ ∑ a : Bool, |∑ a' : Bool, _| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Bool, ∑ a' : Bool,
            |(if a = a' then (1 : ℝ) else -1) *
              ∫ w, cov[M.outcome i t, M.outcome i t'; M.jointMeasure f (Measure.dirac w)]
                ∂(V.design[|exposureEvent M.graph r i t a ∩
                  exposureEvent M.graph r i t' a'])| :=
          Finset.sum_le_sum fun a _ ↦ abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Bool, ∑ _a' : Bool,
            (1 / 4 : ℝ) * Real.exp (-((t.val - τstar : ℕ) : ℝ) / tMix) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun a' _ ↦ hterm a a'
      _ = Real.exp (-((t.val - τstar : ℕ) : ℝ) / tMix) := by
          simp only [Fintype.sum_bool]; ring
  · have hzero : ∀ w, cov[M.outcome i t, M.outcome i' t'; M.jointMeasure f (Measure.dirac w)] = 0 :=
      fun w ↦ abs_covariance_outcome_dirac_of_ne M f w hii' t t'
    simp only [hzero, integral_zero, mul_zero, sum_const_zero, abs_zero]
    exact (Real.exp_pos _).le

/-- **Second LOTC term bound via neighborhood-restricted midpoint approximation**:
for `lastInteractionTime V M.graph i i' t' + r ≤ t.val`,
`|cov[E[htTerm i t | W], E[htTerm i' t' | W]]| ≤ ((1 / 2) / (p * p')) * exp(-(t - τ*) / tMix)`.
-/
theorem abs_covariance_condExpGiven_htTerm_le {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) {i i' : Fin N} {t' t : Fin T}
    (hlit : lastInteractionTime V M.graph i i' t' + r ≤ t.val) :
    |cov[condExpGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T)
          (htTerm M V.design r i t) (M.jointMeasure f V.design),
        condExpGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T)
          (htTerm M V.design r i' t') (M.jointMeasure f V.design);
        M.jointMeasure f V.design]| ≤
      ((1 / 2 : ℝ) /
        (exposureProb M.graph V.design r i t true *
          exposureProb M.graph V.design r i' t' true)) *
        Real.exp (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) := by
  let P := M.jointMeasure f V.design
  let p := exposureProb M.graph V.design r i t true
  let p' := exposureProb M.graph V.design r i' t' true
  have hp_pos : 0 < p := V.exposureProb_pos M.graph r i t true
  have hp'_pos : 0 < p' := V.exposureProb_pos M.graph r i' t' true
  have hp_eq : exposureProb M.graph V.design r i t false = p :=
    (V.exposureProb_true_eq_false M.graph r i t).symm
  have hp'_eq : exposureProb M.graph V.design r i' t' false = p' :=
    (V.exposureProb_true_eq_false M.graph r i' t').symm
  let g₁ : TreatmentMatrix N T → ℝ := fun w ↦
    ∫ ω, htTerm M V.design r i t ω ∂(M.jointMeasure f (Measure.dirac w))
  let g₂ : TreatmentMatrix N T → ℝ := fun w ↦
    ∫ ω, htTerm M V.design r i' t' ω ∂(M.jointMeasure f (Measure.dirac w))
  have hcov_eq :
      cov[condExpGiven Prod.fst (htTerm M V.design r i t) P,
          condExpGiven Prod.fst (htTerm M V.design r i' t') P; P] =
        cov[g₁, g₂; V.design] := by
    have h1 := condExpGiven_fst_jointMeasure_ae_eq M f V.design
      ((memLp_two_htTerm M f V.design r i t).integrable one_le_two)
    have h2 := condExpGiven_fst_jointMeasure_ae_eq M f V.design
      ((memLp_two_htTerm M f V.design r i' t').integrable one_le_two)
    rw [covariance_congr_ae h1 h2]
    have hm := covariance_map_fun (X := g₁) (Y := g₂)
      (Z := (Prod.fst : SampleSpace N T S → TreatmentMatrix N T))
      (measurable_of_countable g₁).aestronglyMeasurable
      (measurable_of_countable g₂).aestronglyMeasurable measurable_fst.aemeasurable (μ := P)
    rw [fst_jointMeasure] at hm
    exact hm.symm
  set τstar : ℕ := lastInteractionTime V M.graph i i' t'
  have hτ_le : τstar ≤ t.val := le_trans (Nat.le_add_right τstar r) hlit
  set r₁ : ℕ := t.val - τstar
  have hr_le_r₁ : r ≤ r₁ := by dsimp [r₁]; omega
  set r₂ : ℕ := max r t'.val
  classical
  let S₁ (w : TreatmentMatrix N T) : Finset (TreatmentMatrix N T) :=
    univ.filter fun w' ↦ ∀ q ∈ stNeighborhood M.graph r₁ i t, w' q.1 q.2 = w q.1 q.2
  have hw_mem (w : TreatmentMatrix N T) : w ∈ S₁ w :=
    mem_filter.mpr ⟨mem_univ w, fun _ _ ↦ rfl⟩
  have hS₁_ne (w : TreatmentMatrix N T) : (S₁ w).Nonempty := ⟨w, hw_mem w⟩
  let m : TreatmentMatrix N T → ℝ := fun w ↦
    (((S₁ w).image g₁).min' ((hS₁_ne w).image g₁) +
      ((S₁ w).image g₁).max' ((hS₁_ne w).image g₁)) / 2
  have hm_congr : ∀ w₁ w₂, (∀ q ∈ stNeighborhood M.graph r₁ i t, w₁ q.1 q.2 = w₂ q.1 q.2) →
      m w₁ = m w₂ := fun w₁ w₂ hag ↦ by
    have hSeq : S₁ w₁ = S₁ w₂ := by
      ext w'
      simp only [S₁, mem_filter, mem_univ, true_and]
      exact ⟨fun h q hq ↦ (h q hq).trans (hag q hq),
        fun h q hq ↦ (h q hq).trans (hag q hq).symm⟩
    simp only [m, hSeq]
  have hg₂_congr : ∀ w₁ w₂, (∀ q ∈ stNeighborhood M.graph r₂ i' t', w₁ q.1 q.2 = w₂ q.1 q.2) →
      g₂ w₁ = g₂ w₂ := fun w₁ w₂ hag ↦
    integral_htTerm_dirac_congr_stNeighborhood M f V.design (le_max_left r t'.val)
      (le_max_right r t'.val) hag
  have hdisj : Disjoint (stClusters V M.graph r₁ i t) (stClusters V M.graph r₂ i' t') := by
    refine disjoint_stClusters_of_lastInteractionTime_le V M.graph ?_ r₂
    have hsub : t.val - r₁ = τstar := by dsimp [r₁]; omega
    rw [hsub]
  have hind : IndepFun m g₂ V.design := indepFun_of_depends_on_stNeighborhood V M.graph hdisj
    hm_congr hg₂_congr
  have hmemLp_fin (φ : TreatmentMatrix N T → ℝ) : MemLp φ 2 V.design := by
    obtain ⟨w₀, _, hw₀⟩ := Finset.exists_max_image univ (fun w ↦ |φ w|) univ_nonempty
    exact MemLp.of_bound (measurable_of_countable φ).aestronglyMeasurable |φ w₀|
      (Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hw₀ w (mem_univ _))
  have hm_lp := hmemLp_fin m
  have hg₁_lp := hmemLp_fin g₁
  have hg₂_lp := hmemLp_fin g₂
  have hres_lp : MemLp (g₁ - m) 2 V.design := hg₁_lp.sub hm_lp
  have hcov_zero : cov[m, g₂; V.design] = 0 := hind.covariance_eq_zero hm_lp hg₂_lp
  have hsplit : cov[g₁, g₂; V.design] = cov[g₁ - m, g₂; V.design] := by
    have hadd : g₁ = m + (g₁ - m) := by ext w; simp
    conv_lhs => rw [hadd]
    rw [covariance_add_left hm_lp hres_lp hg₂_lp, hcov_zero, zero_add]
  have hg₁_eval (w : TreatmentMatrix N T) :
      g₁ w = ((exposureIndicator M.graph r i t true w -
        exposureIndicator M.graph r i t false w) / p) *
        ∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w)) := by
    have hae : htTerm M V.design r i t =ᵐ[M.jointMeasure f (Measure.dirac w)] fun ω ↦
        ((exposureIndicator M.graph r i t true w -
          exposureIndicator M.graph r i t false w) / p) * M.outcome i t ω := by
      filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
      simp only [htTerm_apply, htUnitOutcome_apply, hω, hp_eq, p]; ring
    exact (integral_congr_ae hae).trans (integral_const_mul _ _)
  have hdiff_g₁ (w w₁ w₂ : TreatmentMatrix N T) (hw₁ : w₁ ∈ S₁ w) (hw₂ : w₂ ∈ S₁ w) :
      |g₁ w₁ - g₁ w₂| ≤ (1 / p) * Real.exp (-(r₁ : ℝ) / tMix) := by
    have hag : ∀ q ∈ stNeighborhood M.graph r₁ i t, w₁ q.1 q.2 = w₂ q.1 q.2 := fun q hq ↦
      ((mem_filter.mp hw₁).2 q hq).trans ((mem_filter.mp hw₂).2 q hq).symm
    have hsub := stNeighborhood_mono M.graph hr_le_r₁ i t
    have hind_eq (a : Bool) :
        exposureIndicator M.graph r i t a w₁ = exposureIndicator M.graph r i t a w₂ := by
      have hev : w₁ ∈ exposureEvent M.graph r i t a ↔ w₂ ∈ exposureEvent M.graph r i t a := by
        simp only [mem_exposureEvent_iff]
        exact ⟨fun h q hq ↦ (hag q (hsub hq)).symm.trans (h q hq),
          fun h q hq ↦ (hag q (hsub hq)).trans (h q hq)⟩
      by_cases hmem : w₁ ∈ exposureEvent M.graph r i t a
      · simp [hmem, hev.mp hmem]
      · simp [hmem, mt hev.mpr hmem]
    rw [hg₁_eval w₁, hg₁_eval w₂, ← hind_eq true, ← hind_eq false, ← mul_sub, abs_mul]
    have hcoeff : |(exposureIndicator M.graph r i t true w₁ -
        exposureIndicator M.graph r i t false w₁) / p| ≤ 1 / p := by
      have h1 := exposureIndicator_mem_Icc M.graph r i t true w₁
      have h0 := exposureIndicator_mem_Icc M.graph r i t false w₁
      rw [abs_div, abs_of_pos hp_pos]
      exact div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith [h1.1, h0.2], by linarith [h1.2, h0.1]⟩) hp_pos.le
    exact mul_le_mul hcoeff (abs_integral_outcome_dirac_sub_le M f hm r₁ i t hag)
      (abs_nonneg _) (by positivity)
  have hres_bdd (w : TreatmentMatrix N T) :
      |(g₁ - m) w| ≤ ((1 / 2 : ℝ) / p) * Real.exp (-(r₁ : ℝ) / tMix) := by
    let vals := (S₁ w).image g₁
    have hvals_ne : vals.Nonempty := (hS₁_ne w).image g₁
    have hg_mem : g₁ w ∈ vals := mem_image_of_mem g₁ (hw_mem w)
    have hmin_le : vals.min' hvals_ne ≤ g₁ w := Finset.min'_le _ _ hg_mem
    have hle_max : g₁ w ≤ vals.max' hvals_ne := Finset.le_max' _ _ hg_mem
    rcases mem_image.mp (Finset.min'_mem vals hvals_ne) with ⟨w_min, hw_min, hmin_eq⟩
    rcases mem_image.mp (Finset.max'_mem vals hvals_ne) with ⟨w_max, hw_max, hmax_eq⟩
    have hdiam : vals.max' hvals_ne - vals.min' hvals_ne ≤
        (1 / p) * Real.exp (-(r₁ : ℝ) / tMix) := by
      rw [← hmax_eq, ← hmin_eq]
      exact (le_abs_self _).trans (hdiff_g₁ w w_max w_min hw_max hw_min)
    have hm_val : m w = (vals.min' hvals_ne + vals.max' hvals_ne) / 2 := rfl
    have habs : |g₁ w - m w| ≤ (vals.max' hvals_ne - vals.min' hvals_ne) / 2 := by
      rw [hm_val]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(g₁ - m) w| = |g₁ w - m w| := rfl
      _ ≤ (vals.max' hvals_ne - vals.min' hvals_ne) / 2 := habs
      _ ≤ ((1 / p) * Real.exp (-(r₁ : ℝ) / tMix)) / 2 := by linarith
      _ = ((1 / 2 : ℝ) / p) * Real.exp (-(r₁ : ℝ) / tMix) := by ring
  have hg₂_bdd (w : TreatmentMatrix N T) : |g₂ w| ≤ 1 / p' := by
    have hae : htTerm M V.design r i' t' =ᵐ[M.jointMeasure f (Measure.dirac w)] fun ω ↦
        ((exposureIndicator M.graph r i' t' true w -
          exposureIndicator M.graph r i' t' false w) / p') * M.outcome i' t' ω := by
      filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
      simp only [htTerm_apply, htUnitOutcome_apply, hω, hp'_eq, p']; ring
    have hev : g₂ w = ((exposureIndicator M.graph r i' t' true w -
        exposureIndicator M.graph r i' t' false w) / p') *
        ∫ ω, M.outcome i' t' ω ∂(M.jointMeasure f (Measure.dirac w)) :=
      (integral_congr_ae hae).trans (integral_const_mul _ _)
    rw [hev, abs_mul]
    have hcoeff : |(exposureIndicator M.graph r i' t' true w -
        exposureIndicator M.graph r i' t' false w) / p'| ≤ 1 / p' := by
      have h1 := exposureIndicator_mem_Icc M.graph r i' t' true w
      have h0 := exposureIndicator_mem_Icc M.graph r i' t' false w
      rw [abs_div, abs_of_pos hp'_pos]
      exact div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith [h1.1, h0.2], by linarith [h1.2, h0.1]⟩) hp'_pos.le
    have hout : |∫ ω, M.outcome i' t' ω ∂(M.jointMeasure f (Measure.dirac w))| ≤ 1 := by
      rw [M.integral_outcome_dirac f w i' t']
      have hlo : 0 ≤ ∫ s, M.outcomeMean i' t' s (localTreatment M.graph w t' i')
          ∂((M.unitTransitionFromTo w i' 0 t'.val) ∘ₘ f) :=
        integral_nonneg fun s ↦ (M.outcomeMean_mem_Icc i' t' s _).1
      have hhi : ∫ s, M.outcomeMean i' t' s (localTreatment M.graph w t' i')
          ∂((M.unitTransitionFromTo w i' 0 t'.val) ∘ₘ f) ≤ 1 := by
        calc _ ≤ ∫ _ : S, (1 : ℝ) ∂((M.unitTransitionFromTo w i' 0 t'.val) ∘ₘ f) :=
              integral_mono_of_nonneg
                (ae_of_all _ fun s ↦ (M.outcomeMean_mem_Icc i' t' s _).1)
                (integrable_const _)
                (ae_of_all _ fun s ↦ (M.outcomeMean_mem_Icc i' t' s _).2)
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
      exact abs_le.mpr ⟨by linarith, hhi⟩
    calc _ ≤ (1 / p') * 1 := mul_le_mul hcoeff hout (abs_nonneg _) (by positivity)
      _ = 1 / p' := mul_one _
  have hsq₁ : √(∫ w, ((g₁ - m) w) ^ 2 ∂V.design) ≤
      ((1 / 2 : ℝ) / p) * Real.exp (-(r₁ : ℝ) / tMix) := by
    let B₁ : ℝ := ((1 / 2 : ℝ) / p) * Real.exp (-(r₁ : ℝ) / tMix)
    have hB₁ : 0 ≤ B₁ := by positivity
    have hint_le : ∫ w, ((g₁ - m) w) ^ 2 ∂V.design ≤ B₁ ^ 2 := by
      calc ∫ w, ((g₁ - m) w) ^ 2 ∂V.design
        _ ≤ ∫ _ : TreatmentMatrix N T, B₁ ^ 2 ∂V.design := integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _) (ae_of_all _ fun w ↦ by
              dsimp only; rw [← sq_abs ((g₁ - m) w)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hres_bdd w) 2)
        _ = B₁ ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    exact (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq hB₁)
  have hsq₂ : √(∫ w, (g₂ w) ^ 2 ∂V.design) ≤ 1 / p' := by
    have hint_le : ∫ w, (g₂ w) ^ 2 ∂V.design ≤ (1 / p') ^ 2 := by
      calc ∫ w, (g₂ w) ^ 2 ∂V.design
        _ ≤ ∫ _ : TreatmentMatrix N T, (1 / p') ^ 2 ∂V.design := integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _) (ae_of_all _ fun w ↦ by
              dsimp only; rw [← sq_abs (g₂ w)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hg₂_bdd w) 2)
        _ = (1 / p') ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    exact (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq (by positivity))
  have hcs := abs_covariance_le_sqrt_integral_sq_mul hres_lp hg₂_lp
  rw [hcov_eq, hsplit]
  calc |cov[g₁ - m, g₂; V.design]|
    _ ≤ √(∫ w, (g₁ - m) w ^ 2 ∂V.design) * √(∫ w, g₂ w ^ 2 ∂V.design) := hcs
    _ ≤ (((1 / 2 : ℝ) / p) * Real.exp (-(r₁ : ℝ) / tMix)) * (1 / p') :=
        mul_le_mul hsq₁ hsq₂ (Real.sqrt_nonneg _) (by positivity)
    _ = ((1 / 2 : ℝ) / (p * p')) * Real.exp (-(r₁ : ℝ) / tMix) := by ring

/-- **Covariance of conditional expectations given `W`**:
when `t'.val ≤ t.val` and `lastInteractionTime V M.graph i i' t' + r ≤ t'.val`,
`|cov[E[htTerm i t | W], E[htTerm i' t' | W]]| ≤ (12 / (p * p')) * exp(-|t' - τ*| / tMix)`. -/
theorem abs_covariance_condExpGiven_htTerm_le_of_le_sub {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) {i i' : Fin N} {t' t : Fin T}
    (ht't : t'.val ≤ t.val) (hlit : lastInteractionTime V M.graph i i' t' + r ≤ t'.val) :
    |cov[condExpGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T)
          (htTerm M V.design r i t) (M.jointMeasure f V.design),
        condExpGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T)
          (htTerm M V.design r i' t') (M.jointMeasure f V.design);
        M.jointMeasure f V.design]| ≤
      (12 /
        (exposureProb M.graph V.design r i t true *
          exposureProb M.graph V.design r i' t' true)) *
        Real.exp (-|(t'.val : ℝ) - (lastInteractionTime V M.graph i i' t' : ℝ)| / tMix) := by
  set τstar : ℕ := lastInteractionTime V M.graph i i' t'
  have hτ_le_t' : τstar ≤ t'.val := le_trans (Nat.le_add_right τstar r) hlit
  have hlit_t : τstar + r ≤ t.val := le_trans hlit ht't
  have hbase := abs_covariance_condExpGiven_htTerm_le M f V hm r hlit_t
  have htMix : 0 < tMix := (M.isRapidMixing_iff.mp hm).1
  have habs_le : |(t'.val : ℝ) - (τstar : ℝ)| ≤ ((t.val - τstar : ℕ) : ℝ) := by
    have hnn : 0 ≤ (t'.val : ℝ) - (τstar : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hτ_le_t')
    rw [abs_of_nonneg hnn, Nat.cast_sub (le_trans hτ_le_t' ht't)]
    linarith [show (t'.val : ℝ) ≤ (t.val : ℝ) from Nat.cast_le.mpr ht't]
  have hexp_le : Real.exp (-((t.val - τstar : ℕ) : ℝ) / tMix) ≤
      Real.exp (-|(t'.val : ℝ) - (τstar : ℝ)| / tMix) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg habs_le) htMix.le)
  have hpp_pos : 0 < exposureProb M.graph V.design r i t true *
      exposureProb M.graph V.design r i' t' true :=
    mul_pos (V.exposureProb_pos M.graph r i t true) (V.exposureProb_pos M.graph r i' t' true)
  have hconst_le : (1 / 2 : ℝ) /
      (exposureProb M.graph V.design r i t true *
        exposureProb M.graph V.design r i' t' true) ≤
      12 / (exposureProb M.graph V.design r i t true *
        exposureProb M.graph V.design r i' t' true) :=
    div_le_div_of_nonneg_right (by norm_num) hpp_pos.le
  exact hbase.trans (mul_le_mul hconst_le hexp_le (Real.exp_pos _).le (div_nonneg (by norm_num)
    hpp_pos.le))

/-- **Covariance bound via Last Interaction Time**:
under a vertical design `V`, whenever `τ* + r ≤ t.val`,
`|cov[htTerm i t, htTerm i' t']| ≤ (1 / (p * p')) * exp(-(t - τ*) / tMix)`
(with sharp constant `3 / 4 ≤ 1`). -/
theorem abs_covariance_htTerm_le_of_lastInteractionTime {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) {i i' : Fin N} {t' t : Fin T}
    (hlit : lastInteractionTime V M.graph i i' t' + r ≤ t.val) :
    |cov[htTerm M V.design r i t, htTerm M V.design r i' t'; M.jointMeasure f V.design]| ≤
      (1 /
        (exposureProb M.graph V.design r i t true *
          exposureProb M.graph V.design r i' t' true)) *
        Real.exp (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) := by
  let P := M.jointMeasure f V.design
  let p := exposureProb M.graph V.design r i t true
  let p' := exposureProb M.graph V.design r i' t' true
  have hp_pos : 0 < p := V.exposureProb_pos M.graph r i t true
  have hp'_pos : 0 < p' := V.exposureProb_pos M.graph r i' t' true
  have hp_le : p ≤ 1 / 2 := exposureProb_verticalDesign_le_half V M.graph r i t true
  have hp'_le : p' ≤ 1 / 2 := exposureProb_verticalDesign_le_half V M.graph r i' t' true
  have h1 := abs_integral_condCovGiven_htTerm_le M f V hm r hlit
  have h2 := abs_covariance_condExpGiven_htTerm_le M f V hm r hlit
  have hlotc := (integral_condCovGiven_add_covariance (W := (Prod.fst : SampleSpace N T S → _))
    measurable_fst (memLp_two_htTerm M f V.design r i t)
    (memLp_two_htTerm M f V.design r i' t')).symm
  have hone_le : (1 : ℝ) ≤ (1 / 4 : ℝ) / (p * p') := by
    have hprod : 4 * (p * p') ≤ 1 := by
      have := mul_le_mul hp_le hp'_le hp'_pos.le (by norm_num)
      linarith
    rw [le_div_iff₀ (mul_pos hp_pos hp'_pos)]
    linarith
  have hterm1 : |∫ ω, condCovGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T)
        (htTerm M V.design r i t) (htTerm M V.design r i' t') P ω ∂P| ≤
      ((1 / 4 : ℝ) / (p * p')) *
        Real.exp (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) :=
    h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le hone_le)
  have htri : |cov[htTerm M V.design r i t, htTerm M V.design r i' t'; P]| ≤
      |∫ ω, condCovGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T)
        (htTerm M V.design r i t) (htTerm M V.design r i' t') P ω ∂P| +
      |cov[condExpGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T)
          (htTerm M V.design r i t) P,
        condExpGiven (Prod.fst : SampleSpace N T S → TreatmentMatrix N T)
          (htTerm M V.design r i' t') P; P]| := by
    rw [hlotc]
    exact abs_add_le _ _
  calc |cov[htTerm M V.design r i t, htTerm M V.design r i' t'; P]|
    _ ≤ ((1 / 4 : ℝ) / (p * p')) *
          Real.exp (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) +
        ((1 / 2 : ℝ) / (p * p')) *
          Real.exp (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) :=
        htri.trans (add_le_add hterm1 h2)
    _ = ((3 / 4 : ℝ) / (p * p')) *
          Real.exp (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) := by
        ring
    _ ≤ (1 / (p * p')) *
          Real.exp (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) := by
        refine mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) (mul_pos hp_pos hp'_pos).le)
          (Real.exp_pos _).le

/-- **Exponential covariance decay for non-close-by pairs**:
if no clustering-induced-graph edge block `k` has `[k * ℓ, (k + 1) * ℓ + r)` containing both `t'`
and `t`, then `|cov[htTerm i t, htTerm i' t']| ≤ (1 / (p * p')) * exp(-r / tMix)`. -/
theorem abs_covariance_htTerm_le_of_not_closeBy {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) {i i' : Fin N} {t' t : Fin T}
    (hnotclose : ∀ k : Fin (T / ℓ), cigRel V M.graph k i i' →
      ¬ (k.val * ℓ ≤ t'.val ∧ t.val < (k.val + 1) * ℓ + r)) :
    |cov[htTerm M V.design r i t, htTerm M V.design r i' t'; M.jointMeasure f V.design]| ≤
      (1 /
        (exposureProb M.graph V.design r i t true *
          exposureProb M.graph V.design r i' t' true)) *
        Real.exp (-(r : ℝ) / tMix) := by
  classical
  let S₀ : Finset (Fin (T / ℓ)) :=
    univ.filter fun k' : Fin (T / ℓ) ↦ k'.val ≤ t'.val / ℓ ∧ cigRel V M.graph k' i i'
  have htMix : 0 < tMix := (M.isRapidMixing_iff.mp hm).1
  have hpp_pos : 0 < exposureProb M.graph V.design r i t true *
      exposureProb M.graph V.design r i' t' true :=
    mul_pos (V.exposureProb_pos M.graph r i t true) (V.exposureProb_pos M.graph r i' t' true)
  by_cases hSne : S₀.Nonempty
  · obtain ⟨kstar, hkstar_mem, hkstar_max⟩ := Finset.exists_max_image S₀ Fin.val hSne
    have hkstar_le : kstar.val ≤ t'.val / ℓ := (mem_filter.mp hkstar_mem).2.1
    have hkstar_rel : cigRel V M.graph kstar i i' := (mem_filter.mp hkstar_mem).2.2
    have hτ_eq : lastInteractionTime V M.graph i i' t' = (kstar.val + 1) * ℓ := by
      rw [lastInteractionTime_def]
      congr 1
      refine le_antisymm (csSup_le ⟨kstar.val + 1, kstar, ⟨hkstar_le, hkstar_rel⟩, rfl⟩ ?_) ?_
      · rintro _ ⟨k', hk', rfl⟩
        exact Nat.add_le_add_right (hkstar_max k' (mem_filter.mpr ⟨mem_univ k', hk'⟩)) 1
      · refine le_csSup ?_ ⟨kstar, ⟨hkstar_le, hkstar_rel⟩, rfl⟩
        exact ⟨kstar.val + 1, fun _ ⟨k', hk', hx⟩ ↦
          hx ▸ Nat.add_le_add_right (hkstar_max k' (mem_filter.mpr ⟨mem_univ k', hk'⟩)) 1⟩
    have hkstar_mul : kstar.val * ℓ ≤ t'.val :=
      (Nat.mul_le_mul_right ℓ hkstar_le).trans (Nat.div_mul_le_self t'.val ℓ)
    have hlit : lastInteractionTime V M.graph i i' t' + r ≤ t.val := by
      have hn := hnotclose kstar hkstar_rel
      rw [hτ_eq]
      omega
    have hbase := abs_covariance_htTerm_le_of_lastInteractionTime M f V hm r hlit
    have hexp_le : Real.exp (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) ≤
        Real.exp (-(r : ℝ) / tMix) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ htMix.le)
      exact neg_le_neg (Nat.cast_le.mpr (Nat.le_sub_of_add_le' hlit))
    exact hbase.trans (mul_le_mul_of_nonneg_left hexp_le (div_nonneg (by norm_num) hpp_pos.le))
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have hset : {k' : Fin (T / ℓ) | k'.val ≤ t'.val / ℓ ∧ cigRel V M.graph k' i i'} = ∅ := by
      ext k'
      exact Finset.eq_empty_iff_forall_notMem.mp hSne k' |> fun h ↦ by simpa [S₀] using h
    have hτ_eq : lastInteractionTime V M.graph i i' t' = 0 := by
      rw [lastInteractionTime_def, hset]
      simp
    by_cases hrt : r ≤ t.val
    · have hlit : lastInteractionTime V M.graph i i' t' + r ≤ t.val := by omega
      have hbase := abs_covariance_htTerm_le_of_lastInteractionTime M f V hm r hlit
      have hexp_le : Real.exp
          (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) ≤
          Real.exp (-(r : ℝ) / tMix) := by
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ htMix.le)
        exact neg_le_neg (Nat.cast_le.mpr (Nat.le_sub_of_add_le' hlit))
      exact hbase.trans (mul_le_mul_of_nonneg_left hexp_le (div_nonneg (by norm_num) hpp_pos.le))
    · have hzero := covariance_htTerm_eq_zero_of_lastInteractionTime_eq_zero M f V r hτ_eq
        (lt_of_not_ge hrt)
      rw [hzero, abs_zero]
      exact mul_nonneg (div_nonneg (by norm_num) hpp_pos.le) (Real.exp_pos _).le

end LITCovaBounds

end Papers.arxiv_2511_06685

end
end
