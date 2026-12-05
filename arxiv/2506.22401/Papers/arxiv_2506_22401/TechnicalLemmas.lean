module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yang, Bo Dai, Lin Xiao, Yuejie Chi,
   "Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for
   Sample-Efficient Online RL", arXiv:2506.22401 (v1), https://arxiv.org/abs/2506.22401.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.Martingale.Concentration
public import PaperLib.Probability.Martingale.Transform.Basic
public import PaperLib.Statistics.Sequential.EllipticalPotential
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Technical Lemmas for Value-Incentivized Actor-Critic Methods

This module formalizes the technical lemmas in `appendix_prelim.tex` of Tong Yang, Bo Dai,
Lin Xiao, and Yuejie Chi, *Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic
Methods for Sample-Efficient Online RL* (`arXiv:2506.22401v1`), together with downstream
self-bounding concentration and Boltzmann variational helpers under standard Lean axioms.

## Source correspondence

- `\label{lm:Freedman}` (`appendix_prelim.tex:7-11`): `freedman_mds_cumulant_inequality`,
  `freedman_mds_inequality`, `freedman_bernoulli_self_bounding`, and
  `freedman_self_bounding_of_sq_le`.
- `\label{lm:covering}` (`appendix_prelim.tex:13-16`): `coveringNumber_closedBall_euclidean_le`,
  `exists_finset_isCover_subset_closedBall_euclidean`, and
  `exists_finset_norm_cover_subset_closedBall_euclidean`.
- `\label{lm:potential}` (`appendix_prelim.tex:18-23`): `mahalanobisSq`, `seqGramMatrix`,
  `elliptical_potential_bound`, `elliptical_potential_ridge_bound`, and Errata 2 counterexample
  `exists_unsquared_potential_counterexample`.
- `\label{lm:information_gain}` (`appendix_prelim.tex:25-30`): `log_det_information_gain_le`,
  `sSup_log_det_information_gain_le`, and `sum_min_one_mahalanobisSq_ridge_le`.
- `\label{lm:softmax_smooth}` (`appendix_prelim.tex:32-37`): `softmax_l1_sub_le_two_linf`,
  `softmax_l1_sub_le_two_norm`, `softmax_piLp_one_sub_le_two_norm`, `softmax_inner_l1_sub_le`,
  and Boltzmann entropy variational bounds `boltzmann_softmax_gap_bounds`.
-/

public section

open MeasureTheory ProbabilityTheory Metric Matrix Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_22401

/-! ## Freedman's inequality and self-bounding concentration -/

section Freedman

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private noncomputable def truncInc (X : ℕ → Ω → ℝ) (T : ℕ) (R : ℝ) (k : ℕ) : Ω → ℝ :=
  if k < T then {ω | |X k ω| ≤ R}.indicator (X k) else 0

private lemma abs_truncInc_le {X : ℕ → Ω → ℝ} {T : ℕ} {R : ℝ} (hR : 0 ≤ R) (k : ℕ) (ω : Ω) :
    |truncInc X T R k ω| ≤ R := by
  unfold truncInc
  split_ifs with hk
  · by_cases hω : |X k ω| ≤ R
    · rw [Set.indicator_of_mem hω]
      exact hω
    · rw [Set.indicator_of_notMem hω, abs_zero]
      exact hR
  · simp [hR]

private lemma stronglyMeasurable_truncInc {X : ℕ → Ω → ℝ} {T : ℕ} {R : ℝ}
    (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (X t)) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (truncInc X T R k) := by
  unfold truncInc
  split_ifs with hk
  · have hs : MeasurableSet[ℱ (k + 1)] {ω | |X k ω| ≤ R} :=
      ((hmeas k hk).norm).measurable measurableSet_Iic
    exact (hmeas k hk).indicator hs
  · exact stronglyMeasurable_const

private lemma truncInc_ae_eq {X : ℕ → Ω → ℝ} {T : ℕ} {R : ℝ}
    (hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |X t ω| ≤ R) {k : ℕ} (hk : k < T) :
    truncInc X T R k =ᵐ[μ] X k := by
  filter_upwards [hbdd k hk] with ω hω
  simp only [truncInc, hk, ↓reduceIte]
  exact Set.indicator_of_mem hω (X k)

private lemma condExp_truncInc_ae_eq_zero {X : ℕ → Ω → ℝ} {T : ℕ} {R : ℝ}
    (hmds : ∀ t < T, μ[X t | ℱ t] =ᵐ[μ] 0)
    (hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |X t ω| ≤ R) (k : ℕ) :
    μ[truncInc X T R k | ℱ k] =ᵐ[μ] 0 := by
  by_cases hk : k < T
  · exact (condExp_congr_ae (truncInc_ae_eq hbdd hk)).trans (hmds k hk)
  · have hzero : truncInc X T R k = 0 := by simp [truncInc, hk]
    rw [hzero, condExp_zero]

private noncomputable def truncMartingale (X : ℕ → Ω → ℝ) (T : ℕ) (R : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, truncInc X T R k ω

private lemma truncMartingale_zero (X : ℕ → Ω → ℝ) (T : ℕ) (R : ℝ) (ω : Ω) :
    truncMartingale X T R 0 ω = 0 := by
  simp [truncMartingale]

private lemma truncMartingale_succ (X : ℕ → Ω → ℝ) (T : ℕ) (R : ℝ) (k : ℕ) (ω : Ω) :
    truncMartingale X T R (k + 1) ω = truncMartingale X T R k ω + truncInc X T R k ω := by
  simp [truncMartingale, Finset.sum_range_succ]

private lemma stronglyAdapted_truncMartingale {X : ℕ → Ω → ℝ} {T : ℕ} {R : ℝ}
    (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (X t)) :
    StronglyAdapted ℱ (truncMartingale X T R) := fun n ↦ by
  have hsum : truncMartingale X T R n = ∑ k ∈ Finset.range n, truncInc X T R k := by
    ext ω
    simp [truncMartingale]
  rw [hsum]
  refine Finset.stronglyMeasurable_sum (Finset.range n) fun k hk ↦ ?_
  exact (stronglyMeasurable_truncInc hmeas k).mono
    (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))

private lemma memLp_truncMartingale [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {T : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (X t)) (n : ℕ) :
    MemLp (truncMartingale X T R n) 2 μ := by
  refine MemLp.of_bound
    (((stronglyAdapted_truncMartingale hmeas n).mono (ℱ.le n)).aestronglyMeasurable)
    ((n : ℝ) * R) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs, truncMartingale]
  calc |∑ k ∈ Finset.range n, truncInc X T R k ω|
      ≤ ∑ k ∈ Finset.range n, |truncInc X T R k ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, R := Finset.sum_le_sum fun k _ ↦ abs_truncInc_le hR k ω
    _ = (n : ℝ) * R := by simp

private lemma supermartingale_truncMartingale [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    {T : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (X t))
    (hmds : ∀ t < T, μ[X t | ℱ t] =ᵐ[μ] 0)
    (hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |X t ω| ≤ R) :
    Supermartingale (truncMartingale X T R) ℱ μ := by
  have hadp := stronglyAdapted_truncMartingale (R := R) hmeas
  have hint : ∀ n, Integrable (truncMartingale X T R n) μ := fun n ↦
    (memLp_truncMartingale hR hmeas n).integrable one_le_two
  refine supermartingale_nat hadp hint fun k ↦ ?_
  have hstep : truncMartingale X T R (k + 1) = truncMartingale X T R k + truncInc X T R k := by
    ext ω
    exact truncMartingale_succ X T R k ω
  have hinc_int : Integrable (truncInc X T R k) μ := by
    have hsub : truncInc X T R k = truncMartingale X T R (k + 1) - truncMartingale X T R k := by
      ext ω
      simp [truncMartingale_succ]
    rw [hsub]
    exact (hint (k + 1)).sub (hint k)
  have hadd := condExp_add (hint k) hinc_int (ℱ k)
  have hmk : μ[truncMartingale X T R k | ℱ k] = truncMartingale X T R k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hint k)
  filter_upwards [hstep ▸ hadd, condExp_truncInc_ae_eq_zero hmds hbdd k] with ω ha hc
  simp [ha, hmk, hc]

private lemma one_sub_le_measureReal_of_compl_le [IsProbabilityMeasure μ]
    {G : Set Ω} {δ : ℝ} (hG : μ.real Gᶜ ≤ δ) :
    1 - δ ≤ μ.real G := by
  have huniv : (1 : ℝ) ≤ μ.real G + μ.real Gᶜ := by
    have h1 : μ.real (G ∪ Gᶜ) ≤ μ.real G + μ.real Gᶜ := measureReal_union_le G Gᶜ
    rwa [Set.union_compl_self, probReal_univ] at h1
  linarith

private lemma freedman_mds_compl_le [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {T : ℕ} {R η δ : ℝ}
    (hR : 0 < R) (hη0 : 0 < η) (hηR : η * R < 3) (hδ : 0 < δ)
    (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (X t))
    (hmds : ∀ t < T, μ[X t | ℱ t] =ᵐ[μ] 0)
    (hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |X t ω| ≤ R) :
    μ.real ({ω | ∀ t ≤ T, ∑ i ∈ Finset.range t, X i ω ≤
      (MeasureTheory.freedmanCumulant R η / η) *
        ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω +
      Real.log (1 / δ) / η}ᶜ) ≤ δ := by
  let M := truncMartingale X T R
  have hM : Supermartingale M ℱ μ := supermartingale_truncMartingale hR.le hmeas hmds hbdd
  have hM0 : M 0 =ᵐ[μ] 0 := Filter.Eventually.of_forall (truncMartingale_zero X T R)
  have hL2 : ∀ n, MemLp (M n) 2 μ := memLp_truncMartingale hR.le hmeas
  have hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ R := fun k ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have hdiff : M (k + 1) ω - M k ω = truncInc X T R k ω := by
        simp [M, truncMartingale_succ]
      rw [hdiff]
      exact (le_abs_self _).trans (abs_truncInc_le hR.le k ω)
  let Z := MeasureTheory.freedmanProcess M ℱ μ R η
  have hZ : Supermartingale Z ℱ μ := hM.freedmanProcess hM0 hL2 hR.le hb hη0.le hηR
  have hZ0 : ∀ n, 0 ≤ᵐ[μ] Z n := fun n ↦
    Filter.Eventually.of_forall (MeasureTheory.freedmanProcess_nonneg M ℱ μ R η n)
  have hZinit : ∫ ω, Z 0 ω ∂μ ≤ 1 := by
    have h1 : ∀ ω, Z 0 ω = 1 := fun ω ↦
      MeasureTheory.freedmanProcess_zero_of_eq_zero ℱ μ R η (truncMartingale_zero X T R ω)
    simp [h1]
  have htail : μ.real {ω | ∃ n : ℕ, 1 / δ ≤ Z n ω} ≤ δ := by
    simpa only [one_div_one_div] using hZ.measureReal_exists_ge_le_inv hZ0 hZinit
      (one_div_pos.mpr hδ)
  have hae_step : ∀ i ∈ Finset.range T, ∀ᵐ ω ∂μ,
      truncInc X T R i ω = X i ω ∧
      μ[fun ω' ↦ ‖M (i + 1) ω' - M i ω'‖ ^ 2 | ℱ i] ω =
        μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω := by
    intro i hi
    have hiT : i < T := Finset.mem_range.mp hi
    have hinc := truncInc_ae_eq hbdd hiT
    have hsq_eq : (fun ω' ↦ ‖M (i + 1) ω' - M i ω'‖ ^ 2) =ᵐ[μ] fun ω' ↦ (X i ω') ^ 2 := by
      filter_upwards [hinc] with ω' hω'
      have hdiff : M (i + 1) ω' - M i ω' = truncInc X T R i ω' := by
        simp [M, truncMartingale_succ]
      rw [hdiff, hω', Real.norm_eq_abs, sq_abs]
    filter_upwards [hinc, condExp_congr_ae (m := ℱ i) hsq_eq] with ω h1 h2 using ⟨h1, h2⟩
  have hae_all : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range T,
      truncInc X T R i ω = X i ω ∧
      μ[fun ω' ↦ ‖M (i + 1) ω' - M i ω'‖ ^ 2 | ℱ i] ω =
        μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr hae_step
  let G₀ : Set Ω := {ω | ∀ i ∈ Finset.range T,
    truncInc X T R i ω = X i ω ∧
    μ[fun ω' ↦ ‖M (i + 1) ω' - M i ω'‖ ^ 2 | ℱ i] ω =
      μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω}
  have hG₀_compl : μ G₀ᶜ = 0 := ae_iff.mp hae_all
  let Bad : Set Ω := {ω | ∃ n : ℕ, 1 / δ ≤ Z n ω} ∪ G₀ᶜ
  have hBad : μ.real Bad ≤ δ := by
    calc μ.real Bad
        ≤ μ.real {ω | ∃ n : ℕ, 1 / δ ≤ Z n ω} + μ.real G₀ᶜ := measureReal_union_le _ _
      _ = μ.real {ω | ∃ n : ℕ, 1 / δ ≤ Z n ω} := by simp [Measure.real, hG₀_compl]
      _ ≤ δ := htail
  refine (measureReal_mono ?_).trans hBad
  intro ω hω
  by_contra hnotBad
  have hgood : ω ∉ {ω | ∃ n : ℕ, 1 / δ ≤ Z n ω} ∧ ω ∈ G₀ := by
    simpa [Bad, Set.mem_union, not_or] using hnotBad
  apply hω
  intro t ht
  have hZt : Z t ω < 1 / δ := by
    by_contra hge
    exact hgood.1 ⟨t, le_of_not_gt hge⟩
  have hlog : η * M t ω -
      MeasureTheory.freedmanCumulant R η * predictableQuadVariation M ℱ μ t ω ≤
        Real.log (1 / δ) := by
    have hexp : Real.exp (η * M t ω -
        MeasureTheory.freedmanCumulant R η * predictableQuadVariation M ℱ μ t ω) ≤ 1 / δ := by
      rw [← MeasureTheory.freedmanProcess_def]
      exact hZt.le
    have hlog_le := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlog_le
  have hMt : M t ω = ∑ i ∈ Finset.range t, X i ω := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (hgood.2 i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le ht))).1
  have hVt : predictableQuadVariation M ℱ μ t ω =
      ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω := by
    rw [MeasureTheory.predictableQuadVariation_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (hgood.2 i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le ht))).2
  rw [hMt, hVt] at hlog
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hη0, mul_comm]
  linarith

/-- **Exact-cumulant Freedman inequality** for a bounded martingale difference sequence up to
horizon `T`: for `0 < R`, `0 < η` with `η * R < 3`, and `0 < δ`, all partial sums up to `T`
are simultaneously bounded in terms of `MeasureTheory.freedmanCumulant R η / η` with
probability at least `1 - δ`. -/
theorem freedman_mds_cumulant_inequality [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {T : ℕ} {R η δ : ℝ}
    (hR : 0 < R) (hη0 : 0 < η) (hηR : η * R < 3) (hδ : 0 < δ)
    (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (X t))
    (hmds : ∀ t < T, μ[X t | ℱ t] =ᵐ[μ] 0)
    (hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |X t ω| ≤ R) :
    1 - δ ≤ μ.real {ω | ∀ t ≤ T, ∑ i ∈ Finset.range t, X i ω ≤
      (MeasureTheory.freedmanCumulant R η / η) *
        ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω +
      Real.log (1 / δ) / η} :=
  one_sub_le_measureReal_of_compl_le
    (freedman_mds_compl_le hR hη0 hηR hδ hmeas hmds hbdd)

/-- **Freedman's inequality** for bounded martingale difference sequences: if `X` is a
martingale difference sequence adapted to `ℱ` with `|X t| ≤ R` almost surely for `t < T`, then
for any `η ∈ (0, 1 / R)` and `0 < δ`, with probability at least `1 - δ` every prefix sum up to
`T` is bounded by `η * ∑ i < t, E[X_i^2 | ℱ_i] + log(1 / δ) / η`. -/
theorem freedman_mds_inequality [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {T : ℕ} {R η δ : ℝ}
    (hR : 0 < R) (hη0 : 0 < η) (hηR : η < 1 / R) (hδ : 0 < δ)
    (hmeas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (X t))
    (hmds : ∀ t < T, μ[X t | ℱ t] =ᵐ[μ] 0)
    (hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |X t ω| ≤ R) :
    1 - δ ≤ μ.real {ω | ∀ t ≤ T, ∑ i ∈ Finset.range t, X i ω ≤
      η * ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω +
      Real.log (1 / δ) / η} := by
  have hηR_mul : η * R < 1 := (lt_div_iff₀ hR).mp hηR
  have hcum_le : MeasureTheory.freedmanCumulant R η / η ≤ η := by
    rw [MeasureTheory.freedmanCumulant_def]
    have hpos : 0 < 2 * (1 - η * R / 3) := by linarith
    have hdiv : η ^ 2 / (2 * (1 - η * R / 3)) ≤ η ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith
    calc η ^ 2 / (2 * (1 - η * R / 3)) / η
        ≤ η ^ 2 / η := div_le_div_of_nonneg_right hdiv hη0.le
      _ = η := by field_simp
  have hae_nn : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range T, 0 ≤ μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun i _ ↦
      condExp_nonneg (Filter.Eventually.of_forall fun ω' ↦ sq_nonneg (X i ω'))
  let Nn : Set Ω := {ω | ∀ i ∈ Finset.range T, 0 ≤ μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω}
  have hNn_compl : μ Nnᶜ = 0 := ae_iff.mp hae_nn
  let EvCum : Set Ω := {ω | ∀ t ≤ T, ∑ i ∈ Finset.range t, X i ω ≤
    (MeasureTheory.freedmanCumulant R η / η) *
      ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω +
    Real.log (1 / δ) / η}
  have hcompl : μ.real EvCumᶜ ≤ δ := freedman_mds_compl_le hR hη0 (by linarith) hδ hmeas hmds hbdd
  refine one_sub_le_measureReal_of_compl_le ?_
  calc μ.real ({ω | ∀ t ≤ T, ∑ i ∈ Finset.range t, X i ω ≤
          η * ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω +
          Real.log (1 / δ) / η}ᶜ)
      ≤ μ.real (EvCumᶜ ∪ Nnᶜ) := by
        refine measureReal_mono fun ω hω ↦ ?_
        by_contra hnot
        rcases not_or.mp hnot with ⟨h1, h2⟩
        have h1' : ω ∈ EvCum := Set.notMem_compl_iff.mp h1
        have h2' : ω ∈ Nn := Set.notMem_compl_iff.mp h2
        apply hω
        intro t ht
        have hv_nn : 0 ≤ ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω :=
          Finset.sum_nonneg fun i hi ↦
            h2' i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le ht))
        have hmul := mul_le_mul_of_nonneg_right hcum_le hv_nn
        have h1t := h1' t ht
        linarith
    _ ≤ μ.real EvCumᶜ + μ.real Nnᶜ := measureReal_union_le _ _
    _ = μ.real EvCumᶜ := by simp [Measure.real, hNn_compl]
    _ ≤ δ := hcompl

/-- **Simultaneous self-bounding Freedman inequality** over a finite index family `ι`: if each
adapted sequence `Z α` satisfies `|Z α i ω| ≤ B_Z`, has nonnegative conditional expectation
`E α i` bounded by `B_Z`, and conditional variance bounded by `4 * B_Z * E α i`, then with
probability at least `1 - δ` every prefix sum of `E α i - Z α i` up to `T` is simultaneously
bounded by `(1 / 2) * ∑ i < t, E α i + 6 * B_Z * log(max 1 |ι| / δ)`. -/
theorem freedman_bernoulli_self_bounding [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] {Z E : ι → ℕ → Ω → ℝ} {T : ℕ} {B_Z δ : ℝ}
    (hBZ : 0 < B_Z) (hδ : 0 < δ)
    (hZ_meas : ∀ α, ∀ i < T, StronglyMeasurable[ℱ (i + 1)] (Z α i))
    (hZ_bdd : ∀ α, ∀ i < T, ∀ ω, |Z α i ω| ≤ B_Z)
    (hE_meas : ∀ α, ∀ i < T, StronglyMeasurable[ℱ i] (E α i))
    (hE_nonneg : ∀ α, ∀ i < T, ∀ ω, 0 ≤ E α i ω)
    (hE_le : ∀ α, ∀ i < T, ∀ ω, E α i ω ≤ B_Z)
    (hcond : ∀ α, ∀ i < T, μ[Z α i | ℱ i] =ᵐ[μ] E α i)
    (hvar : ∀ α, ∀ i < T,
      μ[fun ω ↦ (Z α i ω - E α i ω) ^ 2 | ℱ i] ≤ᵐ[μ] fun ω ↦ 4 * B_Z * E α i ω) :
    1 - δ ≤ μ.real {ω | ∀ α : ι, ∀ t ≤ T,
      ∑ i ∈ Finset.range t, (E α i ω - Z α i ω) ≤
        (1 / 2) * ∑ i ∈ Finset.range t, E α i ω +
        6 * B_Z * Real.log ((max 1 (Fintype.card ι) : ℝ) / δ)} := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have huniv : {ω | ∀ α : ι, ∀ t ≤ T,
        ∑ i ∈ Finset.range t, (E α i ω - Z α i ω) ≤
          (1 / 2) * ∑ i ∈ Finset.range t, E α i ω +
          6 * B_Z * Real.log ((max 1 (Fintype.card ι) : ℝ) / δ)} = Set.univ := by
      ext ω
      simp [IsEmpty.forall_iff]
    rw [huniv, probReal_univ]
    linarith
  let K : ℝ := max 1 (Fintype.card ι : ℝ)
  have hK_eq : K = (Fintype.card ι : ℝ) :=
    max_eq_right (Nat.one_le_cast.mpr Fintype.card_pos)
  have hK_pos : 0 < K := by
    rw [hK_eq]
    exact Nat.cast_pos.mpr Fintype.card_pos
  let δ' : ℝ := δ / K
  have hδ'_pos : 0 < δ' := div_pos hδ hK_pos
  let R : ℝ := 2 * B_Z
  let η : ℝ := 1 / (6 * B_Z)
  have hR_pos : 0 < R := by positivity
  have hη_pos : 0 < η := by positivity
  have hηR_lt : η * R < 3 := by
    have heq : η * R = 1 / 3 := by
      simp only [η, R]
      field_simp
      ring
    linarith
  have hcum_eq : MeasureTheory.freedmanCumulant R η / η = 3 / (32 * B_Z) := by
    rw [MeasureTheory.freedmanCumulant_def]
    simp only [η, R]
    field_simp
    ring
  let Good : ι → Set Ω := fun α ↦ {ω | ∀ t ≤ T,
    ∑ i ∈ Finset.range t, (E α i ω - Z α i ω) ≤
      (1 / 2) * ∑ i ∈ Finset.range t, E α i ω +
      6 * B_Z * Real.log (K / δ)}
  have hGood_compl : ∀ α : ι, μ.real (Good α)ᶜ ≤ δ' := by
    intro α
    let X : ℕ → Ω → ℝ := fun i ω ↦ E α i ω - Z α i ω
    have hX_meas : ∀ i < T, StronglyMeasurable[ℱ (i + 1)] (X i) := fun i hi ↦
      ((hE_meas α i hi).mono (ℱ.mono (Nat.le_succ i))).sub (hZ_meas α i hi)
    have hX_bdd_all : ∀ i < T, ∀ ω, |X i ω| ≤ R := fun i hi ω ↦ by
      have hE_abs : |E α i ω| ≤ B_Z :=
        abs_le.mpr ⟨by linarith [hE_nonneg α i hi ω], hE_le α i hi ω⟩
      calc |E α i ω - Z α i ω|
          ≤ |E α i ω| + |Z α i ω| := abs_sub _ _
        _ ≤ B_Z + B_Z := add_le_add hE_abs (hZ_bdd α i hi ω)
        _ = R := by ring
    have hX_bdd : ∀ i < T, ∀ᵐ ω ∂μ, |X i ω| ≤ R := fun i hi ↦
      Filter.Eventually.of_forall (hX_bdd_all i hi)
    have hX_mds : ∀ i < T, μ[X i | ℱ i] =ᵐ[μ] 0 := fun i hi ↦ by
      have hE_int : Integrable (E α i) μ := Integrable.of_bound
        (((hE_meas α i hi).mono (ℱ.le i)).aestronglyMeasurable) B_Z
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [hE_nonneg α i hi ω], hE_le α i hi ω⟩)
      have hZ_int : Integrable (Z α i) μ := Integrable.of_bound
        (((hZ_meas α i hi).mono (ℱ.le (i + 1))).aestronglyMeasurable) B_Z
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact hZ_bdd α i hi ω)
      have hsub := condExp_sub hE_int hZ_int (ℱ i)
      have hE_ce : μ[E α i | ℱ i] = E α i :=
        condExp_of_stronglyMeasurable (ℱ.le i) (hE_meas α i hi) hE_int
      filter_upwards [hsub, hcond α i hi] with ω hs hc
      change μ[E α i - Z α i | ℱ i] ω = 0
      rw [hs, Pi.sub_apply, hE_ce, hc, sub_self]
    let EvCum : Set Ω := {ω | ∀ t ≤ T, ∑ i ∈ Finset.range t, X i ω ≤
      (MeasureTheory.freedmanCumulant R η / η) *
        ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω +
      Real.log (1 / δ') / η}
    have hcompl_cum : μ.real EvCumᶜ ≤ δ' :=
      freedman_mds_compl_le hR_pos hη_pos hηR_lt hδ'_pos hX_meas hX_mds hX_bdd
    have hae_var : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range T,
        μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω ≤ 4 * B_Z * E α i ω := by
      refine (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun i hi ↦ ?_
      have hsq_symm : (fun ω' ↦ (X i ω') ^ 2) = fun ω' ↦ (Z α i ω' - E α i ω') ^ 2 := by
        ext ω'
        simp only [X]
        ring
      rw [hsq_symm]
      exact hvar α i (Finset.mem_range.mp hi)
    let Vset : Set Ω := {ω | ∀ i ∈ Finset.range T,
      μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω ≤ 4 * B_Z * E α i ω}
    have hV_compl : μ Vsetᶜ = 0 := ae_iff.mp hae_var
    calc μ.real (Good α)ᶜ
        ≤ μ.real (EvCumᶜ ∪ Vsetᶜ) := by
          refine measureReal_mono fun ω hω ↦ ?_
          by_contra hnot
          rcases not_or.mp hnot with ⟨h1, h2⟩
          have h1' : ω ∈ EvCum := Set.notMem_compl_iff.mp h1
          have h2' : ω ∈ Vset := Set.notMem_compl_iff.mp h2
          apply hω
          intro t ht
          have hstep := h1' t ht
          have hv_le : ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω ≤
              4 * B_Z * ∑ i ∈ Finset.range t, E α i ω := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact h2' i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le ht))
          have hsumE_nn : 0 ≤ ∑ i ∈ Finset.range t, E α i ω :=
            Finset.sum_nonneg fun i hi ↦
              hE_nonneg α i ((Finset.mem_range.mp hi).trans_le ht) ω
          have hterm1 : (MeasureTheory.freedmanCumulant R η / η) *
              ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω ≤
              (1 / 2) * ∑ i ∈ Finset.range t, E α i ω := by
            rw [hcum_eq]
            calc (3 / (32 * B_Z)) * ∑ i ∈ Finset.range t, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ i] ω
                ≤ (3 / (32 * B_Z)) * (4 * B_Z * ∑ i ∈ Finset.range t, E α i ω) :=
                  mul_le_mul_of_nonneg_left hv_le (by positivity)
              _ = (3 / 8) * ∑ i ∈ Finset.range t, E α i ω := by
                  field_simp
                  ring
              _ ≤ (1 / 2) * ∑ i ∈ Finset.range t, E α i ω := by linarith
          have hterm2 : Real.log (1 / δ') / η = 6 * B_Z * Real.log (K / δ) := by
            have hdiv_eq : 1 / δ' = K / δ := by simp only [δ', one_div, inv_div]
            rw [hdiv_eq]
            simp only [η]
            field_simp
          linarith
      _ ≤ μ.real EvCumᶜ + μ.real Vsetᶜ := measureReal_union_le _ _
      _ = μ.real EvCumᶜ := by simp [Measure.real, hV_compl]
      _ ≤ δ' := hcompl_cum
  refine one_sub_le_measureReal_of_compl_le ?_
  calc μ.real ({ω | ∀ α : ι, ∀ t ≤ T,
          ∑ i ∈ Finset.range t, (E α i ω - Z α i ω) ≤
            (1 / 2) * ∑ i ∈ Finset.range t, E α i ω +
            6 * B_Z * Real.log (K / δ)}ᶜ)
      ≤ μ.real (⋃ α ∈ (Finset.univ : Finset ι), (Good α)ᶜ) := by
        refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)
        by_contra hnot
        apply hω
        intro α
        by_contra hα
        exact hnot (Set.mem_biUnion (Finset.mem_univ α) hα)
    _ ≤ ∑ α ∈ (Finset.univ : Finset ι), μ.real (Good α)ᶜ :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset ι), δ' := Finset.sum_le_sum fun α _ ↦ hGood_compl α
    _ = δ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δ', hK_eq]
        field_simp

/-- Conditional second-moment variant of `freedman_bernoulli_self_bounding`, replacing the
conditional variance bound with `μ[(Z α i)^2 | ℱ i] ≤ᵐ[μ] 4 * B_Z * E α i`. -/
theorem freedman_self_bounding_of_sq_le [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] {Z E : ι → ℕ → Ω → ℝ} {T : ℕ} {B_Z δ : ℝ}
    (hBZ : 0 < B_Z) (hδ : 0 < δ)
    (hZ_meas : ∀ α, ∀ i < T, StronglyMeasurable[ℱ (i + 1)] (Z α i))
    (hZ_bdd : ∀ α, ∀ i < T, ∀ ω, |Z α i ω| ≤ B_Z)
    (hE_meas : ∀ α, ∀ i < T, StronglyMeasurable[ℱ i] (E α i))
    (hE_nonneg : ∀ α, ∀ i < T, ∀ ω, 0 ≤ E α i ω)
    (hE_le : ∀ α, ∀ i < T, ∀ ω, E α i ω ≤ B_Z)
    (hcond : ∀ α, ∀ i < T, μ[Z α i | ℱ i] =ᵐ[μ] E α i)
    (hsq : ∀ α, ∀ i < T,
      μ[fun ω ↦ (Z α i ω) ^ 2 | ℱ i] ≤ᵐ[μ] fun ω ↦ 4 * B_Z * E α i ω) :
    1 - δ ≤ μ.real {ω | ∀ α : ι, ∀ t ≤ T,
      ∑ i ∈ Finset.range t, (E α i ω - Z α i ω) ≤
        (1 / 2) * ∑ i ∈ Finset.range t, E α i ω +
        6 * B_Z * Real.log ((max 1 (Fintype.card ι) : ℝ) / δ)} := by
  refine freedman_bernoulli_self_bounding hBZ hδ hZ_meas hZ_bdd hE_meas hE_nonneg hE_le
    hcond fun α i hi ↦ ?_
  have hZ2_int : Integrable (fun ω ↦ (Z α i ω) ^ 2) μ := Integrable.of_bound
    ((((hZ_meas α i hi).mono (ℱ.le (i + 1))).pow 2).aestronglyMeasurable) (B_Z ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd α i hi ω) 2)
  have hE_abs : ∀ ω, |E α i ω| ≤ B_Z := fun ω ↦
    abs_le.mpr ⟨by linarith [hE_nonneg α i hi ω], hE_le α i hi ω⟩
  have hZ_int : Integrable (Z α i) μ := Integrable.of_bound
    (((hZ_meas α i hi).mono (ℱ.le (i + 1))).aestronglyMeasurable) B_Z
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hZ_bdd α i hi ω)
  have hEZ_int : Integrable ((fun ω ↦ -2 * E α i ω) * Z α i) μ := Integrable.of_bound
    (((((hE_meas α i hi).mono (ℱ.le i)).const_mul (-2)).mul
      ((hZ_meas α i hi).mono (ℱ.le (i + 1)))).aestronglyMeasurable) (2 * B_Z ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ by
      have h2 : |(-2 : ℝ)| = 2 := by norm_num
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul, h2]
      calc 2 * |E α i ω| * |Z α i ω|
          ≤ 2 * B_Z * B_Z := mul_le_mul (mul_le_mul_of_nonneg_left (hE_abs ω) zero_le_two)
            (hZ_bdd α i hi ω) (abs_nonneg _) (by positivity)
        _ = 2 * B_Z ^ 2 := by ring)
  have hE2_int : Integrable (fun ω ↦ (E α i ω) ^ 2) μ := Integrable.of_bound
    ((((hE_meas α i hi).mono (ℱ.le i)).pow 2).aestronglyMeasurable) (B_Z ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hE_abs ω) 2)
  have hexpand : (fun ω ↦ (Z α i ω - E α i ω) ^ 2) =
      ((fun ω ↦ (Z α i ω) ^ 2) + (fun ω ↦ -2 * E α i ω) * Z α i) + fun ω ↦ (E α i ω) ^ 2 := by
    ext ω
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have ha1 := condExp_add (hZ2_int.add hEZ_int) hE2_int (ℱ i)
  have ha2 := condExp_add hZ2_int hEZ_int (ℱ i)
  have hpull := condExp_mul_of_stronglyMeasurable_left
    ((hE_meas α i hi).const_mul (-2)) hEZ_int hZ_int
  have hE2_ce : μ[fun ω ↦ (E α i ω) ^ 2 | ℱ i] = fun ω ↦ (E α i ω) ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le i) ((hE_meas α i hi).pow 2) hE2_int
  rw [hexpand]
  filter_upwards [ha1, ha2, hpull, hcond α i hi, hsq α i hi] with ω h1 h2 hp hc hs
  rw [h1, Pi.add_apply, h2, Pi.add_apply, hp, Pi.mul_apply, hc, hE2_ce]
  nlinarith [sq_nonneg (E α i ω)]

end Freedman

/-! ## Covering numbers of Euclidean balls -/

section CoveringNumber

/-- **Euclidean `ℓ_2`-ball covering number bound**: for any dimension `d`, radius `0 ≤ R`, and
scale `0 < ε`, the `ε`-covering number of the closed Euclidean ball of radius `R` in `ℝ^d` is
at most `(1 + 2 * R / ε) ^ d`. -/
theorem coveringNumber_closedBall_euclidean_le {d : ℕ} {R : ℝ} {ε : ℝ≥0}
    (hR : 0 ≤ R) (hε : 0 < ε) :
    (Metric.coveringNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * R / (ε : ℝ)) ^ d) := by
  let r : ℝ≥0 := ⟨R, hR⟩
  have hr : (r : ℝ) = R := rfl
  have hcov := TauCeti.coveringNumber_le_of_subset_closedBall
    (E := EuclideanSpace ℝ (Fin d)) (x := 0) (r := r) hε.ne'
    (Set.Subset.refl (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r : ℝ)))
  rw [finrank_euclideanSpace_fin, hr] at hcov
  have hcast : ((1 + 2 * (r : ℝ≥0∞) / (ε : ℝ≥0∞)) ^ d : ℝ≥0∞) =
      ENNReal.ofReal ((1 + 2 * R / (ε : ℝ)) ^ d) := by
    have hnn : (1 + 2 * R / (ε : ℝ)) = ((1 + 2 * r / ε : ℝ≥0) : ℝ) := by
      simp [hr]
    rw [ENNReal.ofReal_pow (by positivity), hnn, ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_div hε.ne']
  exact hcov.trans_eq hcast

/-- **Finite `ε`-net existence** for any subset `S` of the closed Euclidean ball of radius `R`
in `ℝ^d` with `ε : ℝ≥0` (`0 < ε`), yielding an internal net `N ⊆ S` with
`N.card ≤ (1 + 2 * R / ε) ^ d`. -/
theorem exists_finset_isCover_subset_closedBall_euclidean {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} {ε : ℝ≥0}
    (hR : 0 ≤ R) (hε : 0 < ε) (hS : S ⊆ Metric.closedBall 0 R) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
      Metric.IsCover ε S (N : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ x ∈ S, ∃ y ∈ N, ‖x - y‖ ≤ (ε : ℝ)) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / (ε : ℝ)) ^ d := by
  let r : ℝ≥0 := ⟨R, hR⟩
  obtain ⟨N, hNS, hCov, hCard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (E := EuclideanSpace ℝ (Fin d)) (x := 0) (r := r) hε.ne' hS
  rw [finrank_euclideanSpace_fin] at hCard
  refine ⟨N, hNS, hCov, fun x hx ↦ ?_, hCard⟩
  obtain ⟨y, hyN, hdist⟩ := hCov hx
  refine ⟨y, Finset.mem_coe.mp hyN, ?_⟩
  rw [← dist_eq_norm, dist_nndist]
  exact NNReal.coe_le_coe.mpr (edist_le_coe.mp hdist)

/-- Real-scale convenience form of `exists_finset_isCover_subset_closedBall_euclidean` for
`ε : ℝ` with `0 < ε`. -/
theorem exists_finset_norm_cover_subset_closedBall_euclidean {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hS : S ⊆ Metric.closedBall 0 R) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
      (∀ x ∈ S, ∃ y ∈ N, ‖x - y‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / ε) ^ d := by
  let ε_nn : ℝ≥0 := ⟨ε, hε.le⟩
  have hε_nn : 0 < ε_nn := hε
  obtain ⟨N, hNS, _, hnorm, hCard⟩ :=
    exists_finset_isCover_subset_closedBall_euclidean hR hε_nn hS
  exact ⟨N, hNS, hnorm, hCard⟩

end CoveringNumber

/-! ## Elliptical potential lemma and Errata 2 counterexample -/

section EllipticalPotential

/-- Quadratic form `x^\top A x` on `EuclideanSpace ℝ (Fin d)` associated with a `d × d` real
matrix `A`. -/
def mahalanobisSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)

/-- Function-level definitional equation for `mahalanobisSq`. -/
theorem mahalanobisSq_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    mahalanobisSq A = fun x ↦ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by rfl

/-- Pointwise evaluation of `mahalanobisSq`. -/
@[simp, grind =]
theorem mahalanobisSq_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq A x = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by rfl

/-- Sequential Gram matrix `Λ_t = Λ_0 + ∑_{s < t} x_s x_s^\top` starting from `Λ_0`. -/
def seqGramMatrix {d : ℕ} (Λ₀ : Matrix (Fin d) (Fin d) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Λ₀ + ∑ s ∈ Finset.range t, Matrix.vecMulVec (x s).ofLp (x s).ofLp

/-- Function-level definitional equation for `seqGramMatrix`. -/
theorem seqGramMatrix_def {d : ℕ} (Λ₀ : Matrix (Fin d) (Fin d) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    seqGramMatrix Λ₀ x =
      fun t ↦ Λ₀ + ∑ s ∈ Finset.range t, Matrix.vecMulVec (x s).ofLp (x s).ofLp := by rfl

/-- Explicit sum formula for `seqGramMatrix Λ₀ x t`. -/
theorem seqGramMatrix_eq {d : ℕ} (Λ₀ : Matrix (Fin d) (Fin d) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqGramMatrix Λ₀ x t =
      Λ₀ + ∑ s ∈ Finset.range t, Matrix.vecMulVec (x s).ofLp (x s).ofLp := by rfl

/-- Entrywise evaluation of `seqGramMatrix Λ₀ x t`. -/
@[simp, grind =]
theorem seqGramMatrix_apply {d : ℕ} (Λ₀ : Matrix (Fin d) (Fin d) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i j : Fin d) :
    seqGramMatrix Λ₀ x t i j =
      Λ₀ i j + ∑ s ∈ Finset.range t, (x s).ofLp i * (x s).ofLp j := by
  simp [seqGramMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Initial value `seqGramMatrix Λ₀ x 0 = Λ₀`. -/
@[simp, grind =]
theorem seqGramMatrix_zero {d : ℕ} (Λ₀ : Matrix (Fin d) (Fin d) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    seqGramMatrix Λ₀ x 0 = Λ₀ := by
  simp [seqGramMatrix]

/-- Rank-one step update for `seqGramMatrix`. -/
@[simp, grind =]
theorem seqGramMatrix_succ {d : ℕ} (Λ₀ : Matrix (Fin d) (Fin d) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqGramMatrix Λ₀ x (t + 1) =
      seqGramMatrix Λ₀ x t + Matrix.vecMulVec (x t).ofLp (x t).ofLp := by
  simp [seqGramMatrix, Finset.sum_range_succ, add_assoc]

/-- Nonnegativity of `mahalanobisSq A x` for positive semidefinite `A`. -/
theorem mahalanobisSq_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mahalanobisSq A x :=
  hA.dotProduct_mulVec_nonneg x.ofLp

/-- Positive definiteness of `seqGramMatrix Λ₀ x t` when `Λ₀` is positive definite. -/
theorem seqGramMatrix_posDef {d : ℕ} {Λ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ₀ : Λ₀.PosDef) (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (seqGramMatrix Λ₀ x t).PosDef := by
  induction t with
  | zero => simpa using hΛ₀
  | succ t ih =>
    rw [seqGramMatrix_succ]
    simpa using ih.add_vecMulVec_self_star (x t).ofLp

/-- Strict positivity of `(seqGramMatrix Λ₀ x t).det` for positive definite `Λ₀`. -/
theorem det_seqGramMatrix_pos {d : ℕ} {Λ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ₀ : Λ₀.PosDef) (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 < (seqGramMatrix Λ₀ x t).det :=
  (seqGramMatrix_posDef hΛ₀ x t).det_pos

/-- Rank-one determinant update `(seqGramMatrix Λ₀ x (t + 1)).det =
(seqGramMatrix Λ₀ x t).det * (1 + mahalanobisSq (seqGramMatrix Λ₀ x t)⁻¹ (x t))`. -/
theorem det_seqGramMatrix_succ {d : ℕ} {Λ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ₀ : Λ₀.PosDef) (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (seqGramMatrix Λ₀ x (t + 1)).det =
      (seqGramMatrix Λ₀ x t).det * (1 + mahalanobisSq (seqGramMatrix Λ₀ x t)⁻¹ (x t)) := by
  have hunit : IsUnit (seqGramMatrix Λ₀ x t) := (seqGramMatrix_posDef hΛ₀ x t).isUnit
  rw [seqGramMatrix_succ, Matrix.det_add_vecMulVec hunit, mahalanobisSq_apply]

/-- **Elliptical potential lemma** (repaired with squared Mahalanobis norm): for any positive
definite matrix `Λ₀` and feature sequence `x`, the sum of `min 1 (x_s^\top Λ_s^{-1} x_s)` over
`s < T` is at most `2 * log(det(Λ_T) / det(Λ_0))`. -/
theorem elliptical_potential_bound {d : ℕ} {Λ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ₀ : Λ₀.PosDef) (x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ s ∈ Finset.range T, min 1 (mahalanobisSq (seqGramMatrix Λ₀ x s)⁻¹ (x s)) ≤
      2 * Real.log ((seqGramMatrix Λ₀ x T).det / Λ₀.det) := by
  have hstep : ∀ s : ℕ,
      min 1 (mahalanobisSq (seqGramMatrix Λ₀ x s)⁻¹ (x s)) ≤
        2 * (Real.log (seqGramMatrix Λ₀ x (s + 1)).det -
          Real.log (seqGramMatrix Λ₀ x s).det) := by
    intro s
    have hu : 0 ≤ mahalanobisSq (seqGramMatrix Λ₀ x s)⁻¹ (x s) :=
      mahalanobisSq_nonneg (seqGramMatrix_posDef hΛ₀ x s).inv.posSemidef (x s)
    have hmin := ProbabilityTheory.min_one_le_two_mul_log_one_add hu
    have hdet_s : 0 < (seqGramMatrix Λ₀ x s).det := det_seqGramMatrix_pos hΛ₀ x s
    have h1u : 0 < 1 + mahalanobisSq (seqGramMatrix Λ₀ x s)⁻¹ (x s) := by linarith
    have hlog_eq : Real.log (1 + mahalanobisSq (seqGramMatrix Λ₀ x s)⁻¹ (x s)) =
        Real.log (seqGramMatrix Λ₀ x (s + 1)).det - Real.log (seqGramMatrix Λ₀ x s).det := by
      rw [det_seqGramMatrix_succ hΛ₀ x s, Real.log_mul hdet_s.ne' h1u.ne',
        add_sub_cancel_left]
    linarith
  calc ∑ s ∈ Finset.range T, min 1 (mahalanobisSq (seqGramMatrix Λ₀ x s)⁻¹ (x s))
      ≤ ∑ s ∈ Finset.range T,
          2 * (Real.log (seqGramMatrix Λ₀ x (s + 1)).det -
            Real.log (seqGramMatrix Λ₀ x s).det) :=
        Finset.sum_le_sum fun s _ ↦ hstep s
    _ = 2 * ∑ s ∈ Finset.range T,
          (Real.log (seqGramMatrix Λ₀ x (s + 1)).det -
            Real.log (seqGramMatrix Λ₀ x s).det) := by rw [← Finset.mul_sum]
    _ = 2 * (Real.log (seqGramMatrix Λ₀ x T).det - Real.log Λ₀.det) := by
        rw [Finset.sum_range_sub (fun s ↦ Real.log (seqGramMatrix Λ₀ x s).det),
          seqGramMatrix_zero]
    _ = 2 * Real.log ((seqGramMatrix Λ₀ x T).det / Λ₀.det) := by
        rw [Real.log_div (det_seqGramMatrix_pos hΛ₀ x T).ne' hΛ₀.det_pos.ne']

/-- Ridge-regularized specialization of `elliptical_potential_bound` with `Λ₀ = reg • 1`
(`0 < reg`). -/
theorem elliptical_potential_ridge_bound {d : ℕ} {reg : ℝ} (hreg : 0 < reg)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ s ∈ Finset.range T, min 1 (mahalanobisSq (seqGramMatrix (reg • 1) x s)⁻¹ (x s)) ≤
      2 * Real.log ((1 + (1 / reg) • ∑ s ∈ Finset.range T,
        Matrix.vecMulVec (x s).ofLp (x s).ofLp : Matrix (Fin d) (Fin d) ℝ).det) := by
  have hΛ₀ : (reg • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hreg
  have hfac : seqGramMatrix (reg • (1 : Matrix (Fin d) (Fin d) ℝ)) x T =
      (reg • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        (1 + (1 / reg) • ∑ s ∈ Finset.range T,
          Matrix.vecMulVec (x s).ofLp (x s).ofLp) := by
    rw [seqGramMatrix_eq, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, mul_one_div_cancel hreg.ne', one_smul]
  have hdet_div : (seqGramMatrix (reg • (1 : Matrix (Fin d) (Fin d) ℝ)) x T).det /
      (reg • (1 : Matrix (Fin d) (Fin d) ℝ)).det =
      (1 + (1 / reg) • ∑ s ∈ Finset.range T,
        Matrix.vecMulVec (x s).ofLp (x s).ofLp : Matrix (Fin d) (Fin d) ℝ).det := by
    rw [hfac, Matrix.det_mul, mul_div_cancel_left₀ _ hΛ₀.det_pos.ne']
  simpa only [hdet_div] using elliptical_potential_bound hΛ₀ x T

/-- **Counterexample to the unsquared elliptical potential inequality**: in dimension `1` with
`Λ₀ = 1` and bounded feature vector `‖x 0‖ = 1 / 10 ≤ 1`, the unsquared Mahalanobis norm
`√(x_0^\top Λ_0^{-1} x_0) = 1 / 10` strictly exceeds `2 * log(det(Λ_1) / det(Λ_0))`. -/
theorem exists_unsquared_potential_counterexample :
    ∃ (Λ₀ : Matrix (Fin 1) (Fin 1) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 1)),
      Λ₀.PosDef ∧ (∀ s, ‖x s‖ ≤ 1) ∧
      2 * Real.log ((seqGramMatrix Λ₀ x 1).det / Λ₀.det) <
        ∑ s ∈ Finset.range 1,
          min 1 (Real.sqrt (mahalanobisSq (seqGramMatrix Λ₀ x s)⁻¹ (x s))) := by
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 10 : ℝ))
  refine ⟨1, fun _ ↦ v, Matrix.PosDef.one, fun _ ↦ ?_, ?_⟩
  · have hnorm_sq : ‖v‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [v]
    nlinarith [norm_nonneg v]
  · have hmah : mahalanobisSq (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ v = (1 / 10 : ℝ) ^ 2 := by
      simp [mahalanobisSq_apply, v, dotProduct]
      ring
    have hsqrt : Real.sqrt (mahalanobisSq (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ v) = 1 / 10 := by
      rw [hmah, Real.sqrt_sq (by norm_num)]
    have hrhs : (∑ s ∈ Finset.range 1,
        min 1 (Real.sqrt (mahalanobisSq (seqGramMatrix 1 (fun _ ↦ v) s)⁻¹ v))) = 1 / 10 := by
      rw [Finset.sum_range_one, seqGramMatrix_zero, hsqrt, min_eq_right (by norm_num)]
    have hdet1 : (seqGramMatrix 1 (fun _ ↦ v) 1).det = 101 / 100 := by
      have hupd := det_seqGramMatrix_succ (Λ₀ := (1 : Matrix (Fin 1) (Fin 1) ℝ))
        Matrix.PosDef.one (fun _ ↦ v) 0
      rw [seqGramMatrix_zero, Matrix.det_one, one_mul, hmah] at hupd
      linarith
    have hlog : Real.log (101 / 100 : ℝ) ≤ 1 / 100 := by
      calc Real.log (101 / 100 : ℝ)
          ≤ 101 / 100 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        _ = 1 / 100 := by norm_num
    rw [hrhs, hdet1, Matrix.det_one, div_one]
    linarith

end EllipticalPotential

/-! ## Log-determinant information gain bound -/

section InformationGain

/-- **Log-determinant information gain bound**: if every vector in `Xcal ⊆ ℝ^d` has Euclidean
norm at most `B_X`, then for any `0 < reg` and `x_0, ..., x_{n-1} ∈ Xcal`,
`log det(I_d + (1 / reg) • ∑_{i < n} x_i x_i^\top) ≤ d * log(1 + n * B_X^2 / (d * reg))`. -/
theorem log_det_information_gain_le {d : ℕ} {B_X reg : ℝ}
    {Xcal : Set (EuclideanSpace ℝ (Fin d))}
    (hreg : 0 < reg) (hXcal : ∀ x ∈ Xcal, ‖x‖ ≤ B_X)
    {n : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i < n, x i ∈ Xcal) :
    Real.log ((1 + (1 / reg) • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (x i).ofLp (x i).ofLp : Matrix (Fin d) (Fin d) ℝ).det) ≤
      (d : ℝ) * Real.log (1 + (n : ℝ) * B_X ^ 2 / ((d : ℝ) * reg)) := by
  let σ : ℝ := Real.sqrt reg
  have hσ : 0 < σ := Real.sqrt_pos.mpr hreg
  have hσ_sq : σ ^ 2 = reg := Real.sq_sqrt hreg.le
  have hσ_inv : σ⁻¹ ^ 2 = 1 / reg := by
    rw [inv_pow, hσ_sq, one_div]
  have hmat : ProbabilityTheory.ridgeDesignPrecision 1 σ x n =
      (1 + (1 / reg) • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (x i).ofLp (x i).ofLp : Matrix (Fin d) (Fin d) ℝ) := by
    rw [ProbabilityTheory.ridgeDesignPrecision_def, one_smul, hσ_inv]
  have hdet0 : (ProbabilityTheory.ridgeDesignPrecision 1 σ x 0).det = 1 := by
    rw [ProbabilityTheory.ridgeDesignPrecision_zero, one_smul, Matrix.det_one]
  have hbound := ProbabilityTheory.log_det_ridgeDesignPrecision_le
    (ι := Fin d) (η := 1) (σ := σ) (B := B_X) zero_lt_one hσ
    (T := n) (fun i hi ↦ hXcal (x i) (hx i hi))
  rw [hmat, hdet0, div_one, ProbabilityTheory.ellipticalInformationGain_def,
    Fintype.card_fin, one_mul, hσ_sq, mul_comm reg (d : ℝ)] at hbound
  exact hbound

/-- Supremum form of `log_det_information_gain_le` over all `n`-tuples in `Xcal`. -/
theorem sSup_log_det_information_gain_le {d n : ℕ} {B_X reg : ℝ}
    {Xcal : Set (EuclideanSpace ℝ (Fin d))}
    (hreg : 0 < reg) (hXcal : ∀ x ∈ Xcal, ‖x‖ ≤ B_X) :
    sSup ((fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      Real.log ((1 + (1 / reg) • ∑ i : Fin n,
        Matrix.vecMulVec (x i).ofLp (x i).ofLp : Matrix (Fin d) (Fin d) ℝ).det)) ''
      {x | ∀ i, x i ∈ Xcal}) ≤
      (d : ℝ) * Real.log (1 + (n : ℝ) * B_X ^ 2 / ((d : ℝ) * reg)) := by
  let S : Set ℝ := (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
    Real.log ((1 + (1 / reg) • ∑ i : Fin n,
      Matrix.vecMulVec (x i).ofLp (x i).ofLp : Matrix (Fin d) (Fin d) ℝ).det)) ''
    {x | ∀ i, x i ∈ Xcal}
  rcases S.eq_empty_or_nonempty with hEmpty | hne
  · change sSup S ≤ _
    rw [hEmpty, Real.sSup_empty]
    have hlog_nn : 0 ≤ Real.log (1 + (n : ℝ) * B_X ^ 2 / ((d : ℝ) * reg)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    positivity
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    let y : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦
      if hi : i < n then x ⟨i, hi⟩ else 0
    have hsum : (∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) =
        ∑ i ∈ Finset.range n, Matrix.vecMulVec (y i).ofLp (y i).ofLp := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ Matrix.vecMulVec (y i).ofLp (y i).ofLp) n]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [y, i.isLt]
    dsimp only
    rw [hsum]
    exact log_det_information_gain_le hreg hXcal fun i hi ↦ by
      simp only [y, hi, ↓reduceDIte]
      exact hx ⟨i, hi⟩

/-- Combined elliptical potential and information gain bound for ridge-regularized Gram matrices
`seqGramMatrix (reg • 1) x s` with bounded features `‖x s‖ ≤ B_X`. -/
theorem sum_min_one_mahalanobisSq_ridge_le {d : ℕ} {B_X reg : ℝ}
    (hreg : 0 < reg) {x : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hx : ∀ s < T, ‖x s‖ ≤ B_X) :
    ∑ s ∈ Finset.range T, min 1 (mahalanobisSq (seqGramMatrix (reg • 1) x s)⁻¹ (x s)) ≤
      2 * (d : ℝ) * Real.log (1 + (T : ℝ) * B_X ^ 2 / ((d : ℝ) * reg)) := by
  have hpot := elliptical_potential_ridge_bound hreg x T
  have hinfo := log_det_information_gain_le (Xcal := {v | ‖v‖ ≤ B_X}) hreg
    (fun _ hv ↦ hv) (n := T) hx
  linarith

end InformationGain

/-! ## Softmax `ℓ_1`–`ℓ_∞` smoothness and Boltzmann variational bounds -/

section SoftmaxAndBoltzmann

/-- **`ℓ_1`–`ℓ_∞` Lipschitz continuity of softmax**: for any finite nonempty index type `ι`
and vectors `x, y : ι → ℝ`,
`∑ i, |softmax x i - softmax y i| ≤ 2 * sup_i |x i - y i|`. -/
theorem softmax_l1_sub_le_two_linf {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ) :
    ∑ i : ι, |(Finset.univ : Finset ι).softmax x i - (Finset.univ : Finset ι).softmax y i| ≤
      2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - y i|) := by
  classical
  let u : Finset ι := Finset.univ
  have hu : u.Nonempty := Finset.univ_nonempty
  let M : ℝ := u.sup' hu (fun i ↦ |x i - y i|)
  have hM_le : ∀ i : ι, |x i - y i| ≤ M := fun i ↦
    Finset.le_sup' (fun j ↦ |x j - y j|) (Finset.mem_univ i)
  have hM_nn : 0 ≤ M := (abs_nonneg (x (Classical.arbitrary ι) - y _)).trans (hM_le _)
  let Spos : Finset ι := u.filter (fun i ↦ u.softmax y i ≤ u.softmax x i)
  have hl1_eq : (∑ i : ι, |u.softmax x i - u.softmax y i|) =
      2 * ∑ i ∈ Spos, (u.softmax x i - u.softmax y i) := by
    have hsplit_abs : (∑ i ∈ u, |u.softmax x i - u.softmax y i|) =
        (∑ i ∈ Spos, |u.softmax x i - u.softmax y i|) +
        ∑ i ∈ u.filter (fun i ↦ ¬ u.softmax y i ≤ u.softmax x i),
          |u.softmax x i - u.softmax y i| :=
      (Finset.sum_filter_add_sum_filter_not u (fun i ↦ u.softmax y i ≤ u.softmax x i) _).symm
    have hsplit_zero : (0 : ℝ) =
        (∑ i ∈ Spos, (u.softmax x i - u.softmax y i)) +
        ∑ i ∈ u.filter (fun i ↦ ¬ u.softmax y i ≤ u.softmax x i),
          (u.softmax x i - u.softmax y i) := by
      have htot := (Finset.sum_filter_add_sum_filter_not u
        (fun i ↦ u.softmax y i ≤ u.softmax x i)
        (fun i ↦ u.softmax x i - u.softmax y i)).symm
      have hzero : (∑ i ∈ u, (u.softmax x i - u.softmax y i)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_softmax hu, Finset.sum_softmax hu, sub_self]
      linarith
    have hpos_part : (∑ i ∈ Spos, |u.softmax x i - u.softmax y i|) =
        ∑ i ∈ Spos, (u.softmax x i - u.softmax y i) := by
      refine Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg ?_
      exact sub_nonneg.mpr (Finset.mem_filter.mp hi).2
    have hneg_part : (∑ i ∈ u.filter (fun i ↦ ¬ u.softmax y i ≤ u.softmax x i),
          |u.softmax x i - u.softmax y i|) =
        - ∑ i ∈ u.filter (fun i ↦ ¬ u.softmax y i ≤ u.softmax x i),
          (u.softmax x i - u.softmax y i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ abs_of_neg ?_
      have hlt : u.softmax x i < u.softmax y i := not_le.mp (Finset.mem_filter.mp hi).2
      linarith
    change (∑ i ∈ u, |u.softmax x i - u.softmax y i|) = _
    linarith
  let N : ℝ → ℝ := fun t ↦ ∑ i ∈ Spos, Real.exp (y i + t * (x i - y i))
  let R : ℝ → ℝ := fun t ↦ ∑ i ∈ u \ Spos, Real.exp (y i + t * (x i - y i))
  let Z : ℝ → ℝ := fun t ↦ ∑ i ∈ u, Real.exp (y i + t * (x i - y i))
  let G : ℝ → ℝ := fun t ↦ N t / Z t
  let N' : ℝ → ℝ := fun t ↦ ∑ i ∈ Spos, Real.exp (y i + t * (x i - y i)) * (x i - y i)
  let R' : ℝ → ℝ := fun t ↦ ∑ i ∈ u \ Spos, Real.exp (y i + t * (x i - y i)) * (x i - y i)
  let Z' : ℝ → ℝ := fun t ↦ ∑ i ∈ u, Real.exp (y i + t * (x i - y i)) * (x i - y i)
  have hSpos_sub : Spos ⊆ u := Finset.filter_subset _ _
  have hZ_split : ∀ t : ℝ, Z t = N t + R t := fun t ↦ by
    simp only [Z, N, R]
    linarith [Finset.sum_sdiff hSpos_sub (f := fun i ↦ Real.exp (y i + t * (x i - y i)))]
  have hZ'_split : ∀ t : ℝ, Z' t = N' t + R' t := fun t ↦ by
    simp only [Z', N', R']
    linarith [Finset.sum_sdiff hSpos_sub
      (f := fun i ↦ Real.exp (y i + t * (x i - y i)) * (x i - y i))]
  have hZ_pos : ∀ t : ℝ, 0 < Z t := fun t ↦ Finset.sum_exp_pos hu _
  have hterm_deriv : ∀ (i : ι) (t : ℝ),
      HasDerivAt (fun s ↦ Real.exp (y i + s * (x i - y i)))
        (Real.exp (y i + t * (x i - y i)) * (x i - y i)) t := by
    intro i t
    have hlin : HasDerivAt (fun s ↦ y i + s * (x i - y i)) (x i - y i) t := by
      simpa using (hasDerivAt_id t).mul_const (x i - y i) |>.const_add (y i)
    exact hlin.exp
  have hG_deriv : ∀ t : ℝ,
      HasDerivAt G ((N' t * Z t - N t * Z' t) / (Z t) ^ 2) t := fun t ↦ by
    have hN : HasDerivAt N (N' t) t := HasDerivAt.fun_sum fun i _ ↦ hterm_deriv i t
    have hZ : HasDerivAt Z (Z' t) t := HasDerivAt.fun_sum fun i _ ↦ hterm_deriv i t
    exact hN.div hZ (hZ_pos t).ne'
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    fun t _ ↦ (hG_deriv t).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope G
    (fun t ↦ (N' t * Z t - N t * Z' t) / (Z t) ^ 2) zero_lt_one hG_cont
    (fun t _ ↦ hG_deriv t)
  have hNc_nn : 0 ≤ N c := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hRc_nn : 0 ≤ R c := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hN'_le : N' c ≤ M * N c := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc Real.exp (y i + c * (x i - y i)) * (x i - y i)
        ≤ Real.exp (y i + c * (x i - y i)) * |x i - y i| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
      _ ≤ Real.exp (y i + c * (x i - y i)) * M :=
          mul_le_mul_of_nonneg_left (hM_le i) (Real.exp_pos _).le
      _ = M * Real.exp (y i + c * (x i - y i)) := mul_comm _ _
  have hR'_ge : - (M * R c) ≤ R' c := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hneg : -M ≤ x i - y i := (neg_le_neg (hM_le i)).trans (neg_abs_le _)
    have hm := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (y i + c * (x i - y i))).le
    linarith
  have hderiv_le : (N' c * Z c - N c * Z' c) / (Z c) ^ 2 ≤ M := by
    rw [div_le_iff₀ (sq_pos_of_pos (hZ_pos c)), hZ_split c, hZ'_split c]
    have hnum : N' c * (N c + R c) - N c * (N' c + R' c) = N' c * R c - N c * R' c := by ring
    rw [hnum]
    have hprod1 : N' c * R c ≤ M * N c * R c := mul_le_mul_of_nonneg_right hN'_le hRc_nn
    have hR'_neg : -R' c ≤ M * R c := by linarith
    have hprod2 : N c * (-R' c) ≤ N c * (M * R c) :=
      mul_le_mul_of_nonneg_left hR'_neg hNc_nn
    have hsq_amgm : 2 * (N c * R c) ≤ (N c + R c) ^ 2 := by
      nlinarith [sq_nonneg (N c), sq_nonneg (R c)]
    nlinarith
  have hG10 : G 1 - G 0 = ∑ i ∈ Spos, (u.softmax x i - u.softmax y i) := by
    simp only [G, N, Z, Finset.sum_sub_distrib, Finset.softmax_apply, ← Finset.sum_div]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring_nf
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring_nf
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
  rw [sub_zero, div_one] at hc_eq
  linarith

/-- Norm form of `softmax_l1_sub_le_two_linf` using the sup-norm `‖x - y‖` on `ι → ℝ` (valid
for any finite index type `ι`, empty or nonempty). -/
theorem softmax_l1_sub_le_two_norm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ∑ i : ι, |(Finset.univ : Finset ι).softmax x i - (Finset.univ : Finset ι).softmax y i| ≤
      2 * ‖x - y‖ := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp [norm_nonneg]
  · refine (softmax_l1_sub_le_two_linf x y).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) i

/-- `PiLp 1`–sup-norm form of softmax smoothness on `Fin d → ℝ`. -/
theorem softmax_piLp_one_sub_le_two_norm {d : ℕ} (x y : Fin d → ℝ) :
    ‖WithLp.toLp 1 ((Finset.univ : Finset (Fin d)).softmax x) -
      WithLp.toLp 1 ((Finset.univ : Finset (Fin d)).softmax y)‖ ≤ 2 * ‖x - y‖ := by
  rw [PiLp.norm_eq_of_L1]
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] using
    softmax_l1_sub_le_two_norm x y

/-- Log-linear policy Lipschitz corollary: if features `φ a` in `EuclideanSpace ℝ (Fin d)`
have norm at most `B_φ` (`0 ≤ B_φ`), then the `ℓ_1` distance between the softmax distributions
induced by parameters `ω₁, ω₂` is at most `2 * B_φ * ‖ω₁ - ω₂‖`. -/
theorem softmax_inner_l1_sub_le {A : Type*} [Fintype A] {d : ℕ}
    {φ : A → EuclideanSpace ℝ (Fin d)} {B_φ : ℝ}
    (hBφ : 0 ≤ B_φ) (hφ : ∀ a, ‖φ a‖ ≤ B_φ)
    (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    ∑ a : A,
      |(Finset.univ : Finset A).softmax (fun a' ↦ inner ℝ (φ a') ω₁) a -
        (Finset.univ : Finset A).softmax (fun a' ↦ inner ℝ (φ a') ω₂) a| ≤
      2 * B_φ * ‖ω₁ - ω₂‖ := by
  refine (softmax_l1_sub_le_two_norm
    (fun a' ↦ inner ℝ (φ a') ω₁) (fun a' ↦ inner ℝ (φ a') ω₂)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hBφ (norm_nonneg _))]
  intro a
  simp only [Pi.sub_apply, ← inner_sub_right, Real.norm_eq_abs]
  calc |inner ℝ (φ a) (ω₁ - ω₂)|
      ≤ ‖φ a‖ * ‖ω₁ - ω₂‖ := abs_real_inner_le_norm _ _
    _ ≤ B_φ * ‖ω₁ - ω₂‖ := mul_le_mul_of_nonneg_right (hφ a) (norm_nonneg _)

/-- Nonnegativity of Shannon entropy `- ∑ i ∈ s, p i * log(p i)` on `Finset.IsSimplexWeightOn`. -/
theorem neg_sum_mul_log_nonneg {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : s.IsSimplexWeightOn p) :
    0 ≤ - ∑ i ∈ s, p i * Real.log (p i) := by
  rw [Finset.isSimplexWeightOn_iff] at hp
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun i hi ↦ ?_
  rcases eq_or_lt_of_le (hp.1 i hi) with h0 | hpos
  · simp [← h0]
  · have hle1 : p i ≤ 1 := by
      rw [← hp.2]
      exact Finset.single_le_sum (fun j hj ↦ hp.1 j hj) hi
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle1)

/-- Upper bound `- ∑ i ∈ s, p i * log(p i) ≤ log(s.card)` on `Finset.IsSimplexWeightOn`. -/
theorem neg_sum_mul_log_le_log_card {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : s.IsSimplexWeightOn p) :
    - ∑ i ∈ s, p i * Real.log (p i) ≤ Real.log s.card := by
  have hs : s.Nonempty := hp.nonempty
  have hvar := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp (fun _ ↦ (0 : ℝ))
  rw [Finset.logSumExp_const hs 0] at hvar
  simpa using hvar

/-- **Boltzmann softmax suboptimality bounds**: for any finite nonempty action space `A`,
payoff vector `q : A → ℝ`, and inverse temperature `0 < B`, the Boltzmann policy
`softmax(B • q)` achieves expected payoff within `[max_a q(a) - log|A| / B, max_a q(a)]`. -/
theorem boltzmann_softmax_gap_bounds {A : Type*} [Fintype A] [Nonempty A]
    (q : A → ℝ) {B : ℝ} (hB : 0 < B) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty q -
        ∑ a : A, (Finset.univ : Finset A).softmax (fun a' ↦ B * q a') a * q a ∧
    Finset.univ.sup' Finset.univ_nonempty q -
        ∑ a : A, (Finset.univ : Finset A).softmax (fun a' ↦ B * q a') a * q a ≤
      Real.log (Fintype.card A) / B := by
  let u : Finset A := Finset.univ
  have hu : u.Nonempty := Finset.univ_nonempty
  let f : A → ℝ := fun a' ↦ B * q a'
  let p : A → ℝ := u.softmax f
  have hp : u.IsSimplexWeightOn p := Finset.isSimplexWeightOn_softmax hu f
  obtain ⟨hp_nn, hp_sum⟩ := Finset.isSimplexWeightOn_iff.mp hp
  constructor
  · have hle : ∑ a ∈ u, p a * q a ≤ u.sup' hu q := by
      calc ∑ a ∈ u, p a * q a
          ≤ ∑ a ∈ u, p a * u.sup' hu q := Finset.sum_le_sum fun a ha ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' q ha) (hp_nn a ha)
        _ = (∑ a ∈ u, p a) * u.sup' hu q := (Finset.sum_mul _ _ _).symm
        _ = u.sup' hu q := by rw [hp_sum, one_mul]
    linarith
  · obtain ⟨a₀, ha₀, ha₀_eq⟩ := Finset.exists_mem_eq_sup' hu q
    have hsup_le_lse : B * u.sup' hu q ≤ u.logSumExp f := by
      rw [ha₀_eq]
      exact Finset.le_logSumExp f ha₀
    have hlse_eq : ∑ a ∈ u, p a * f a - ∑ a ∈ u, p a * Real.log (p a) = u.logSumExp f :=
      (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp f).mpr fun _ _ ↦ rfl
    have hpf : ∑ a ∈ u, p a * f a = B * ∑ a ∈ u, p a * q a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [f]
      ring
    have hent_le : - ∑ a ∈ u, p a * Real.log (p a) ≤ Real.log (Fintype.card A) := by
      simpa [u] using neg_sum_mul_log_le_log_card hp
    rw [le_div_iff₀ hB]
    nlinarith

end SoftmaxAndBoltzmann

end Papers.arxiv_2506_22401
