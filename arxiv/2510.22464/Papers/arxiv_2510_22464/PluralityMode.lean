module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.MEstimator
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2510_22464.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Sequences

/-!
# Plurality Mode Guarantees, Counterexamples, and Ensemble Mode Consistency

Attainment, shift equivariance, lower semicontinuity, and Borel measurability of the kernel-density
mode functional `kdeMode`; plurality mode guarantees for compact-support and vanishing-tail unimodal
kernels together with hypothesis-sharpness counterexamples; and consistency in probability of the
basis-voting ensemble mode estimator `basisVotingModeEst` under `SatisfiesPluralityRule`.

## Main declarations

* `Papers.arxiv_2510_22464.kernelDensity_add_const`,
  `Papers.arxiv_2510_22464.isMaxOn_kdeMode`,
  `Papers.arxiv_2510_22464.kdeMode_add_const`,
  `Papers.arxiv_2510_22464.lowerSemicontinuous_kdeMode`,
  `Papers.arxiv_2510_22464.measurable_kdeMode`,
  `Papers.arxiv_2510_22464.measurable_basisVotingModeEst`,
  `Papers.arxiv_2510_22464.aemeasurable_basisVotingModeEst`: shift equivariance, maximizer
  attainment, lower semicontinuity, and measurability of `kdeMode` and `basisVotingModeEst`.
* `Papers.arxiv_2510_22464.isWellSeparatedMaximizer_kernelDensity_of_support_subset`,
  `Papers.arxiv_2510_22464.kdeMode_eq_of_support_subset`,
  `Papers.arxiv_2510_22464.exists_bandwidth_kdeMode_eq_of_support_subset`,
  `Papers.arxiv_2510_22464.exists_bandwidth_kdeMode_mem_ball_of_tendsto_zero`: exact and
  arbitrarily localized plurality mode guarantees for finite families with a unique mode.
* `Papers.arxiv_2510_22464.gaussianKernel`,
  `Papers.arxiv_2510_22464.gaussianKernel_properties`,
  `Papers.arxiv_2510_22464.kdeMode_gaussianKernel_ne_zero`,
  `Papers.arxiv_2510_22464.tentKernel`,
  `Papers.arxiv_2510_22464.tentKernel_properties`,
  `Papers.arxiv_2510_22464.exists_cluster_kdeMode_tentKernel_ne_zero`: Gaussian positive-drift
  and off-mode clustering counterexamples demonstrating sharpness of compact support and pairwise
  distinct-value separation.
* `Papers.arxiv_2510_22464.tendstoInMeasure_of_isWellSeparatedMaximizer`,
  `Papers.arxiv_2510_22464.abs_kernelDensity_sub_le_of_lipschitzWith`,
  `Papers.arxiv_2510_22464.unique_mode_add_confounderExposureRatio`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_basisVotingModeEst_of_pairwise_gap`,
  `Papers.arxiv_2510_22464.exists_bandwidth_tendstoInMeasure_basisVotingModeEst`: argmax
  consistency in probability, uniform Lipschitz kernel-density discrepancy bound, and consistency
  of `basisVotingModeEst` for the causal exposure effect `β`.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{eq:mode_est}`: `kernelDensity_add_const`, `isMaxOn_kdeMode`, `kdeMode_add_const`,
  `lowerSemicontinuous_kdeMode`, `measurable_kdeMode`, `measurable_basisVotingModeEst`,
  `aemeasurable_basisVotingModeEst`.
* `\label{lem:plurality-guarantee}` (Lemma 4, Section S3):
  `isWellSeparatedMaximizer_kernelDensity_of_support_subset`, `kdeMode_eq_of_support_subset`,
  `exists_bandwidth_kdeMode_eq_of_support_subset`,
  `exists_bandwidth_kdeMode_mem_ball_of_tendsto_zero`, `gaussianKernel`,
  `gaussianKernel_properties`, `kdeMode_gaussianKernel_ne_zero`, `tentKernel`,
  `tentKernel_properties`, `exists_cluster_kdeMode_tentKernel_ne_zero`.
* `\label{lem:argmax-thm}` (Lemma 1, Section S3), `\label{thm:mode-consistent}` (Theorem 1):
  `tendstoInMeasure_of_isWellSeparatedMaximizer`, `abs_kernelDensity_sub_le_of_lipschitzWith`,
  `unique_mode_add_confounderExposureRatio`, `tendstoInMeasure_basisVotingModeEst_of_pairwise_gap`,
  `exists_bandwidth_tendstoInMeasure_basisVotingModeEst`.

## Formalization notes

In `arxiv.tex` (`arXiv:2510.22464v2`), Lemma 4 (Section S3)
and Theorem 1 state exact mode recovery
`argmax_x KD(a_m, K, h, x) = t` for a general Lipschitz kernel with bandwidth threshold `h_0`
depending only on `K` and `min_{a_i ≠ t} |t - a_i|`. Exact recovery at finite bandwidth requires
compact support (illustrated by `gaussianKernel` on `![0, 0, 1]`, where smooth positive tails
shift the maximizer strictly away from `0` for every `h > 0`, while vanishing-tail unimodal kernels
localize the mode within any `r > 0`), and the bandwidth threshold must scale with the minimum
separation `min_{a_i ≠ a_j} |a_i - a_j|` across all distinct values rather than solely distance to
`t` (illustrated by `tentKernel` on `![0, 0, 1, 1 + h / 4, 1 + h / 2]`). See
`Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Attainment, Shift Equivariance, and Measurability of `kdeMode` -/

section ModeProperties

/-- Adding a common shift `c` to every sample point and to the evaluation point leaves
`kernelDensity` invariant. -/
theorem kernelDensity_add_const {ι : Type*} [Fintype ι] (a : ι → ℝ) (K : ℝ → ℝ)
    (bandwidth c x : ℝ) :
    kernelDensity (fun i : ι ↦ c + a i) K bandwidth (c + x) = kernelDensity a K bandwidth x := by
  simp only [kernelDensity_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ring

private lemma continuous_kernelDensity {ι : Type*} [Fintype ι] (a : ι → ℝ) {K : ℝ → ℝ}
    (hK : Continuous K) (bandwidth : ℝ) :
    Continuous (kernelDensity a K bandwidth) := by
  have heq : kernelDensity a K bandwidth = fun x ↦
      ((Fintype.card ι : ℝ) * bandwidth)⁻¹ * ∑ i : ι, K ((x - a i) / bandwidth) := by
    ext x; exact kernelDensity_apply a K bandwidth x
  rw [heq]
  refine continuous_const.mul ?_
  have hsum : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, K ((x - a i) / bandwidth) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert i s' hi ih =>
      have hfun : (fun x ↦ ∑ j ∈ insert i s', K ((x - a j) / bandwidth)) =
          fun x ↦ K ((x - a i) / bandwidth) + ∑ j ∈ s', K ((x - a j) / bandwidth) := by
        ext x; exact Finset.sum_insert hi
      rw [hfun]
      exact (hK.comp ((continuous_id.sub continuous_const).div_const bandwidth)).add ih
  exact hsum Finset.univ

private lemma continuous_kernelDensity_uncurry {ι : Type*} [Fintype ι] {K : ℝ → ℝ}
    (hK : Continuous K) (bandwidth : ℝ) :
    Continuous (fun p : (ι → ℝ) × ℝ ↦ kernelDensity p.1 K bandwidth p.2) := by
  have heq : (fun p : (ι → ℝ) × ℝ ↦ kernelDensity p.1 K bandwidth p.2) = fun p ↦
      ((Fintype.card ι : ℝ) * bandwidth)⁻¹ * ∑ i : ι, K ((p.2 - p.1 i) / bandwidth) := by
    ext p; exact kernelDensity_apply p.1 K bandwidth p.2
  rw [heq]
  refine continuous_const.mul ?_
  have hsum : ∀ s : Finset ι,
      Continuous fun p : (ι → ℝ) × ℝ ↦ ∑ i ∈ s, K ((p.2 - p.1 i) / bandwidth) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert i s' hi ih =>
      have hfun : (fun p : (ι → ℝ) × ℝ ↦ ∑ j ∈ insert i s', K ((p.2 - p.1 j) / bandwidth)) =
          fun p ↦ K ((p.2 - p.1 i) / bandwidth) + ∑ j ∈ s', K ((p.2 - p.1 j) / bandwidth) := by
        ext p; exact Finset.sum_insert hi
      rw [hfun]
      have hcoord : Continuous (fun p : (ι → ℝ) × ℝ ↦ p.1 i) :=
        (continuous_apply i (A := fun _ : ι ↦ ℝ)).comp continuous_fst
      have harg : Continuous (fun p : (ι → ℝ) × ℝ ↦ (p.2 - p.1 i) / bandwidth) :=
        (continuous_snd.sub hcoord).div_const bandwidth
      exact (hK.comp harg).add ih
  exact hsum Finset.univ

private lemma exists_radius_kernel_lt {K : ℝ → ℝ} (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ u : ℝ, T < |u| → K u < ε := by
  have hev : ∀ᶠ u in cocompact ℝ, K u < ε := hK_tend.eventually (gt_mem_nhds hε)
  rw [cocompact_eq_atBot_atTop, eventually_sup, eventually_atBot, eventually_atTop] at hev
  obtain ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := hev
  refine ⟨max 0 (max (-b₁) b₂), le_max_left _ _, fun u hu ↦ ?_⟩
  have hu' : max (-b₁) b₂ < |u| := (le_max_right 0 _).trans_lt hu
  rcases lt_abs.mp hu' with hpos | hneg
  · exact hb₂ u ((le_max_right (-b₁) b₂).trans hpos.le)
  · exact hb₁ u (by linarith [le_max_left (-b₁) b₂])

private lemma kernelDensity_lt_of_forall_abs_sub_gt {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) {K : ℝ → ℝ} (hK_nonneg : ∀ u, 0 ≤ K u)
    {bandwidth : ℝ} (hb : 0 < bandwidth) {T : ℝ}
    (hT : ∀ u : ℝ, T < |u| → K u < K 0 / (Fintype.card ι : ℝ))
    (i₀ : ι) {x : ℝ} (hx : ∀ i : ι, bandwidth * T < |x - a i|) :
    kernelDensity a K bandwidth x < kernelDensity a K bandwidth (a i₀) := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < ((Fintype.card ι : ℝ) * bandwidth)⁻¹ := inv_pos.mpr (mul_pos hm_pos hb)
  rw [kernelDensity_apply, kernelDensity_apply]
  refine mul_lt_mul_of_pos_left ?_ hc_pos
  have hsum_lt : ∑ i : ι, K ((x - a i) / bandwidth) <
      ∑ _i : ι, (K 0 / (Fintype.card ι : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hT _ ?_
    rw [abs_div, abs_of_pos hb, lt_div_iff₀ hb, mul_comm]
    exact hx i
  have hsum_eq : (∑ _i : ι, (K 0 / (Fintype.card ι : ℝ))) = K 0 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']
  have hlow : K 0 ≤ ∑ i : ι, K ((a i₀ - a i) / bandwidth) := by
    have hsingle := Finset.single_le_sum (f := fun i : ι ↦ K ((a i₀ - a i) / bandwidth))
      (fun i _ ↦ hK_nonneg _) (Finset.mem_univ i₀)
    simpa using hsingle
  linarith

/-- For a continuous nonnegative kernel vanishing at infinity with `K 0 > 0` and positive bandwidth,
the set of global maximizers of `kernelDensity a K bandwidth` is nonempty and compact, and
`kdeMode a K bandwidth` attains the global maximum. -/
theorem isMaxOn_kdeMode {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK0 : 0 < K 0) {bandwidth : ℝ} (hb : 0 < bandwidth) :
    {x : ℝ | IsMaxOn (kernelDensity a K bandwidth) Set.univ x}.Nonempty ∧
      IsCompact {x : ℝ | IsMaxOn (kernelDensity a K bandwidth) Set.univ x} ∧
      IsMaxOn (kernelDensity a K bandwidth) Set.univ (kdeMode a K bandwidth) := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨T, hT_nonneg, hT⟩ := exists_radius_kernel_lt hK_tend (div_pos hK0 hm_pos)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨A, hA_nonneg, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ i : ι, |a i| ≤ A := by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|), ?_, fun i ↦
      Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i)⟩
    exact (abs_nonneg (a i₀)).trans (Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i₀))
  let R : ℝ := A + bandwidth * T
  have hR_nonneg : 0 ≤ R := add_nonneg hA_nonneg (mul_nonneg hb.le hT_nonneg)
  let S : Set ℝ := {x : ℝ | IsMaxOn (kernelDensity a K bandwidth) Set.univ x}
  have hS_sub : S ⊆ Set.Icc (-R) R := fun x hx ↦ by
    rw [Set.mem_Icc, ← abs_le]
    by_contra! hgt
    have hall : ∀ i : ι, bandwidth * T < |x - a i| := fun i ↦ by
      have hai := hA i
      have htri : |x| - |a i| ≤ |x - a i| := abs_sub_abs_le_abs_sub x (a i)
      linarith
    have hlt := kernelDensity_lt_of_forall_abs_sub_gt a hK_nonneg hb hT i₀ hall
    exact not_le_of_gt hlt (hx (Set.mem_univ (a i₀)))
  have hf_cont : Continuous (kernelDensity a K bandwidth) :=
    continuous_kernelDensity a hK_cont bandwidth
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ y : ℝ, {x : ℝ | kernelDensity a K bandwidth y ≤
        kernelDensity a K bandwidth x} := by
      ext x; simp [S, IsMaxOn, IsMaxFilter]
    rw [heq]
    exact isClosed_iInter fun y ↦ isClosed_le continuous_const hf_cont
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed hS_sub
  have ha_mem : a i₀ ∈ Set.Icc (-R) R := by
    rw [Set.mem_Icc, ← abs_le]
    linarith [hA i₀, mul_nonneg hb.le hT_nonneg]
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a i₀, ha_mem⟩ hf_cont.continuousOn
  have hx_univ : x_max ∈ S := fun y _ ↦ by
    by_cases hy : y ∈ Set.Icc (-R) R
    · exact hx_max hy
    · have hgt : R < |y| := by
        rw [Set.mem_Icc, ← abs_le] at hy
        exact lt_of_not_ge hy
      have hall : ∀ i : ι, bandwidth * T < |y - a i| := fun i ↦ by
        have htri : |y| - |a i| ≤ |y - a i| := abs_sub_abs_le_abs_sub y (a i)
        linarith [hA i]
      have hlt := kernelDensity_lt_of_forall_abs_sub_gt a hK_nonneg hb hT i₀ hall
      exact hlt.le.trans (hx_max ha_mem)
  have hS_ne : S.Nonempty := ⟨x_max, hx_univ⟩
  have hS_bdd : BddBelow S := bddBelow_Icc.mono hS_sub
  refine ⟨hS_ne, hS_compact, ?_⟩
  rw [kdeMode_def]
  exact hS_closed.csInf_mem hS_ne hS_bdd

/-- Translation equivariance of `kdeMode`: shifting every point in `a` by `c` shifts `kdeMode` by
`c`. -/
theorem kdeMode_add_const {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK0 : 0 < K 0) {bandwidth : ℝ} (hb : 0 < bandwidth) (c : ℝ) :
    kdeMode (fun i : ι ↦ c + a i) K bandwidth = c + kdeMode a K bandwidth := by
  obtain ⟨_, hS_comp, hmax_a⟩ := isMaxOn_kdeMode a hK_cont hK_tend hK_nonneg hK0 hb
  obtain ⟨_, hS_ca_comp, hmax_ca⟩ :=
    isMaxOn_kdeMode (fun i : ι ↦ c + a i) hK_cont hK_tend hK_nonneg hK0 hb
  have hshift_iff : ∀ x : ℝ, IsMaxOn (kernelDensity (fun i : ι ↦ c + a i) K bandwidth)
      Set.univ (c + x) ↔ IsMaxOn (kernelDensity a K bandwidth) Set.univ x := fun x ↦ by
    simp only [IsMaxOn, IsMaxFilter, eventually_principal, Set.mem_univ, forall_true_left]
    refine ⟨fun h y ↦ ?_, fun h z ↦ ?_⟩
    · have hy := h (c + y)
      rwa [kernelDensity_add_const, kernelDensity_add_const] at hy
    · have hz := h (z - c)
      have heq : c + (z - c) = z := by ring
      rw [← kernelDensity_add_const a K bandwidth c x,
        ← kernelDensity_add_const a K bandwidth c (z - c), heq] at hz
      exact hz
  apply le_antisymm
  · rw [kdeMode_def]
    exact csInf_le hS_ca_comp.bddBelow ((hshift_iff (kdeMode a K bandwidth)).mpr hmax_a)
  · have hmem : kdeMode (fun i : ι ↦ c + a i) K bandwidth - c ∈
        {x : ℝ | IsMaxOn (kernelDensity a K bandwidth) Set.univ x} := by
      have heq : c + (kdeMode (fun i : ι ↦ c + a i) K bandwidth - c) =
          kdeMode (fun i : ι ↦ c + a i) K bandwidth := by ring
      exact (hshift_iff _).mp (heq.symm ▸ hmax_ca)
    have hle : kdeMode a K bandwidth ≤ kdeMode (fun i : ι ↦ c + a i) K bandwidth - c := by
      rw [kdeMode_def]
      exact csInf_le hS_comp.bddBelow hmem
    linarith

/-- Lower semicontinuity of `a ↦ kdeMode a K bandwidth` on `ι → ℝ`. -/
theorem lowerSemicontinuous_kdeMode {ι : Type*} [Fintype ι] [Nonempty ι] {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK0 : 0 < K 0) {bandwidth : ℝ} (hb : 0 < bandwidth) :
    LowerSemicontinuous (fun a : ι → ℝ ↦ kdeMode a K bandwidth) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  rw [← isSeqClosed_iff_isClosed]
  intro a_seq a_lim ha_le ha_tend
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨T, hT_nonneg, hT⟩ := exists_radius_kernel_lt hK_tend (div_pos hK0 hm_pos)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcoord : ∀ i : ι, Tendsto (fun n ↦ a_seq n i) atTop (𝓝 (a_lim i)) :=
    tendsto_pi_nhds.mp ha_tend
  have hbdd_i : ∀ i : ι, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |a_seq n i| ≤ B := fun i ↦ by
    have hev : ∀ᶠ n in atTop, |a_seq n i| < |a_lim i| + 1 :=
      (hcoord i).abs.eventually (gt_mem_nhds (lt_add_one _))
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let M : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k ↦ |a_seq k i|
    refine ⟨max 0 (max (|a_lim i| + 1) M), le_max_left _ _, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).le.trans ((le_max_left _ M).trans (le_max_right 0 _))
    · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' (fun k ↦ |a_seq k i|) hmem).trans
        ((le_max_right _ M).trans (le_max_right 0 _))
  choose B hB_nonneg hB using hbdd_i
  let A : ℝ := Finset.univ.sup' Finset.univ_nonempty B
  have hA_nonneg : 0 ≤ A :=
    (hB_nonneg i₀).trans (Finset.le_sup' B (Finset.mem_univ i₀))
  have hA_bound : ∀ n i, |a_seq n i| ≤ A := fun n i ↦
    (hB i n).trans (Finset.le_sup' B (Finset.mem_univ i))
  let R : ℝ := A + bandwidth * T
  let x_seq : ℕ → ℝ := fun n ↦ kdeMode (a_seq n) K bandwidth
  have hx_max : ∀ n, IsMaxOn (kernelDensity (a_seq n) K bandwidth) Set.univ (x_seq n) := fun n ↦
    (isMaxOn_kdeMode (a_seq n) hK_cont hK_tend hK_nonneg hK0 hb).2.2
  have hx_mem : ∀ n, x_seq n ∈ Set.Icc (-R) R := fun n ↦ by
    rw [Set.mem_Icc, ← abs_le]
    by_contra! hgt
    have hall : ∀ i : ι, bandwidth * T < |x_seq n - a_seq n i| := fun i ↦ by
      have htri : |x_seq n| - |a_seq n i| ≤ |x_seq n - a_seq n i| :=
        abs_sub_abs_le_abs_sub (x_seq n) (a_seq n i)
      linarith [hA_bound n i]
    have hlt := kernelDensity_lt_of_forall_abs_sub_gt (a_seq n) hK_nonneg hb hT i₀ hall
    exact not_le_of_gt hlt (hx_max n (Set.mem_univ (a_seq n i₀)))
  obtain ⟨x_star, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hx_mem
  have hx_star_le : x_star ≤ r :=
    le_of_tendsto hφ_tend (Eventually.of_forall fun k ↦ ha_le (φ k))
  have hx_star_max : IsMaxOn (kernelDensity a_lim K bandwidth) Set.univ x_star := fun y _ ↦ by
    have hcont := continuous_kernelDensity_uncurry (ι := ι) hK_cont bandwidth
    have hlim_y : Tendsto (fun k ↦ kernelDensity (a_seq (φ k)) K bandwidth y) atTop
        (𝓝 (kernelDensity a_lim K bandwidth y)) :=
      (hcont.tendsto (a_lim, y)).comp ((ha_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds
        tendsto_const_nhds)
    have hlim_x : Tendsto (fun k ↦ kernelDensity (a_seq (φ k)) K bandwidth (x_seq (φ k))) atTop
        (𝓝 (kernelDensity a_lim K bandwidth x_star)) :=
      (hcont.tendsto (a_lim, x_star)).comp ((ha_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds
        hφ_tend)
    exact le_of_tendsto_of_tendsto hlim_y hlim_x
      (Eventually.of_forall fun k ↦ hx_max (φ k) (Set.mem_univ y))
  obtain ⟨_, hS_comp, _⟩ := isMaxOn_kdeMode a_lim hK_cont hK_tend hK_nonneg hK0 hb
  change kdeMode a_lim K bandwidth ≤ r
  rw [kdeMode_def]
  exact (csInf_le hS_comp.bddBelow hx_star_max).trans hx_star_le

/-- Borel measurability of `a ↦ kdeMode a K bandwidth` on `ι → ℝ`. -/
theorem measurable_kdeMode {ι : Type*} [Fintype ι] [Nonempty ι] {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK0 : 0 < K 0) {bandwidth : ℝ} (hb : 0 < bandwidth) :
    Measurable (fun a : ι → ℝ ↦ kdeMode a K bandwidth) :=
  (lowerSemicontinuous_kdeMode hK_cont hK_tend hK_nonneg hK0 hb).measurable

/-- Sample-space measurability of `basisVotingModeEst` when each candidate estimator `C n k` is
measurable and the exposure support `S_{X,d}` is nonempty. -/
theorem measurable_basisVotingModeEst {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (μ : Measure α) (h : ℕ → α → ℝ) (X : α → ℝ) (d : ℕ)
    (hne : (exposureSupportIndices μ h X d).Nonempty)
    (C : ∀ _n : ℕ, exposureSupportIndices μ h X d → Ω → ℝ) {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK0 : 0 < K 0) {bandwidth : ℝ} (hb : 0 < bandwidth)
    {n : ℕ} (hC : ∀ k, Measurable (C n k)) :
    Measurable (basisVotingModeEst μ h X d C K bandwidth n) := by
  let _ : Nonempty (exposureSupportIndices μ h X d) := hne.to_subtype
  have heq : basisVotingModeEst μ h X d C K bandwidth n =
      (fun a : exposureSupportIndices μ h X d → ℝ ↦ kdeMode a K bandwidth) ∘
        fun ω k ↦ C n k ω := by
    ext ω; exact basisVotingModeEst_apply μ h X d C K bandwidth n ω
  rw [heq]
  exact (measurable_kdeMode hK_cont hK_tend hK_nonneg hK0 hb).comp (measurable_pi_iff.mpr hC)

/-- Almost-everywhere measurability of `basisVotingModeEst` when each candidate estimator `C n k`
is `P`-almost-everywhere measurable and `S_{X,d}` is nonempty. -/
theorem aemeasurable_basisVotingModeEst {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} (μ : Measure α) (h : ℕ → α → ℝ) (X : α → ℝ) (d : ℕ)
    (hne : (exposureSupportIndices μ h X d).Nonempty)
    (C : ∀ _n : ℕ, exposureSupportIndices μ h X d → Ω → ℝ) {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK0 : 0 < K 0) {bandwidth : ℝ} (hb : 0 < bandwidth)
    {n : ℕ} (hC : ∀ k, AEMeasurable (C n k) P) :
    AEMeasurable (basisVotingModeEst μ h X d C K bandwidth n) P := by
  let _ : Nonempty (exposureSupportIndices μ h X d) := hne.to_subtype
  have heq : basisVotingModeEst μ h X d C K bandwidth n =
      (fun a : exposureSupportIndices μ h X d → ℝ ↦ kdeMode a K bandwidth) ∘
        fun ω k ↦ C n k ω := by
    ext ω; exact basisVotingModeEst_apply μ h X d C K bandwidth n ω
  rw [heq]
  exact (measurable_kdeMode hK_cont hK_tend hK_nonneg hK0 hb).comp_aemeasurable
    (aemeasurable_pi_iff.mpr hC)

end ModeProperties

/-! ### 2. Plurality Mode Guarantees and Hypothesis-Sharpness Counterexamples -/

section PluralityGuarantees

private lemma nonempty_and_exists_eq_of_unique_mode {ι : Type*} [Fintype ι] {a : ι → ℝ} {t : ℝ}
    (hmode : ∀ s : ℝ, s ≠ t →
      (Finset.univ.filter fun i : ι ↦ a i = s).card <
        (Finset.univ.filter fun i : ι ↦ a i = t).card) :
    Nonempty ι ∧ ∃ i₀ : ι, a i₀ = t := by
  classical
  have hpos : 0 < (Finset.univ.filter fun i : ι ↦ a i = t).card :=
    (Nat.zero_le _).trans_lt (hmode (t + 1) (by linarith))
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨i₀⟩, i₀, (Finset.mem_filter.mp hi₀).2⟩

private lemma kernel_zero_pos_of_unimodal {K : ℝ → ℝ} (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0) :
    0 < K 0 :=
  (hK_nonneg 1).trans_lt (hK_unimodal 1 one_ne_zero)

private lemma tendsto_cocompact_zero_of_support_subset {K : ℝ → ℝ} {R : ℝ}
    (hsupp : Function.support K ⊆ Set.Icc (-R) R) :
    Tendsto K (cocompact ℝ) (𝓝 0) := by
  refine tendsto_nhds.mpr fun U hU h0U ↦ ?_
  rw [cocompact_eq_atBot_atTop, mem_sup, mem_atBot_sets, mem_atTop_sets]
  refine ⟨⟨-R - 1, fun u hu ↦ ?_⟩, ⟨R + 1, fun u hu ↦ ?_⟩⟩
  · have hnot : u ∉ Set.Icc (-R) R := fun hmem ↦ by linarith [hmem.1]
    have hzero : K u = 0 := Function.notMem_support.mp (fun hk ↦ hnot (hsupp hk))
    simpa [hzero] using h0U
  · have hnot : u ∉ Set.Icc (-R) R := fun hmem ↦ by linarith [hmem.2]
    have hzero : K u = 0 := Function.notMem_support.mp (fun hk ↦ hnot (hsupp hk))
    simpa [hzero] using h0U

private lemma kernel_eq_zero_of_abs_gt_of_support_subset {K : ℝ → ℝ} {R u : ℝ}
    (hsupp : Function.support K ⊆ Set.Icc (-R) R) (hu : R < |u|) :
    K u = 0 := by
  refine Function.notMem_support.mp fun hk ↦ ?_
  have hmem := hsupp hk
  rw [Set.mem_Icc, ← abs_le] at hmem
  linarith

private lemma kernelDensity_at_mode_of_support_subset {ι : Type*} [Fintype ι] {a : ι → ℝ}
    {K : ℝ → ℝ} {R Δ bandwidth t : ℝ} (hsupp : Function.support K ⊆ Set.Icc (-R) R)
    (hΔ : 0 < Δ) (hsep : ∀ i j : ι, a i ≠ a j → Δ ≤ |a i - a j|)
    (hi₀ : ∃ i₀ : ι, a i₀ = t) (hb_pos : 0 < bandwidth) (hbR : bandwidth * R < Δ / 2) :
    kernelDensity a K bandwidth t =
      ((Fintype.card ι : ℝ) * bandwidth)⁻¹ *
        (((Finset.univ.filter fun i : ι ↦ a i = t).card : ℝ) * K 0) := by
  classical
  obtain ⟨i₀, hi₀_eq⟩ := hi₀
  rw [kernelDensity_apply]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ a i = t)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ a i = t), K ((t - a i) / bandwidth) =
      ((Finset.univ.filter fun i : ι ↦ a i = t).card : ℝ) * K 0 := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ a i = t),
        K ((t - a i) / bandwidth) = K 0 := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, sub_self, zero_div]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬a i = t), K ((t - a i) / bandwidth) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : a i ≠ a i₀ := by rw [hi₀_eq]; exact (Finset.mem_filter.mp hi).2
    have hdist : Δ ≤ |t - a i| := by
      rw [← hi₀_eq, abs_sub_comm]; exact hsep i i₀ hne
    refine kernel_eq_zero_of_abs_gt_of_support_subset hsupp ?_
    rw [abs_div, abs_of_pos hb_pos, lt_div_iff₀ hb_pos, mul_comm]
    linarith [hΔ]
  rw [h1, h2, add_zero]

/-- For a nonnegative strictly unimodal continuous kernel supported in `[-R, R]` (`R > 0`) and a
finite family `a : ι → ℝ` with unique mode `t` and pairwise distinct-value separation `Δ > 0`, any
bandwidth `0 < bandwidth ≤ h₀` with `h₀ < Δ / (2 * R)` makes `t` a well-separated global maximizer
of `kernelDensity a K bandwidth`. -/
theorem isWellSeparatedMaximizer_kernelDensity_of_support_subset {ι : Type*} [Fintype ι]
    {a : ι → ℝ} {t : ℝ}
    (hmode : ∀ s : ℝ, s ≠ t →
      (Finset.univ.filter fun i : ι ↦ a i = s).card <
        (Finset.univ.filter fun i : ι ↦ a i = t).card)
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0) {R : ℝ} (hR : 0 < R)
    (hsupp : Function.support K ⊆ Set.Icc (-R) R) {Δ : ℝ} (hΔ : 0 < Δ)
    (hsep : ∀ i j : ι, a i ≠ a j → Δ ≤ |a i - a j|) {h₀ : ℝ} (hh₀ : h₀ < Δ / (2 * R))
    {bandwidth : ℝ} (hb_pos : 0 < bandwidth) (hb_le : bandwidth ≤ h₀) :
    IsWellSeparatedMaximizer (kernelDensity a K bandwidth) t := by
  classical
  obtain ⟨h_ne, i₀, hi₀⟩ := nonempty_and_exists_eq_of_unique_mode hmode
  let _ : Nonempty ι := h_ne
  have hK0 : 0 < K 0 := kernel_zero_pos_of_unimodal hK_nonneg hK_unimodal
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < ((Fintype.card ι : ℝ) * bandwidth)⁻¹ := inv_pos.mpr (mul_pos hm_pos hb_pos)
  have hbR : bandwidth * R < Δ / 2 := by
    have h1 : h₀ * (2 * R) < Δ := (lt_div_iff₀ (by positivity)).mp hh₀
    nlinarith
  have hKD_t := kernelDensity_at_mode_of_support_subset hsupp hΔ hsep ⟨i₀, hi₀⟩ hb_pos hbR
  let n_t : ℕ := (Finset.univ.filter fun i : ι ↦ a i = t).card
  have hn_t_pos : (0 : ℝ) < (n_t : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hout_bound : ∀ x : ℝ, bandwidth * R < |x - t| →
      kernelDensity a K bandwidth x ≤
        kernelDensity a K bandwidth t - ((Fintype.card ι : ℝ) * bandwidth)⁻¹ * K 0 := by
    intro x hx_out
    by_cases hex : ∃ j : ι, K ((x - a j) / bandwidth) ≠ 0
    · obtain ⟨j, hj⟩ := hex
      have hj_le : |x - a j| ≤ bandwidth * R := by
        have hmem := hsupp (Function.mem_support.mpr hj)
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos,
          mul_comm] at hmem
        exact hmem
      have hjt : a j ≠ t := fun heq ↦ by rw [heq] at hj_le; linarith
      have hother_zero : ∀ i : ι, a i ≠ a j → K ((x - a i) / bandwidth) = 0 := fun i hij ↦ by
        have hsep_ij := hsep i j hij
        have htri : |a i - a j| ≤ |x - a i| + |x - a j| := by
          calc |a i - a j| = |(x - a j) - (x - a i)| := by ring_nf
            _ ≤ |x - a j| + |x - a i| := abs_sub _ _
            _ = |x - a i| + |x - a j| := add_comm _ _
        refine kernel_eq_zero_of_abs_gt_of_support_subset hsupp ?_
        rw [abs_div, abs_of_pos hb_pos, lt_div_iff₀ hb_pos, mul_comm]
        linarith
      have hsum_le : ∑ i : ι, K ((x - a i) / bandwidth) ≤
          ((Finset.univ.filter fun i : ι ↦ a i = a j).card : ℝ) * K 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ a i = a j)]
        have hnot : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬a i = a j),
            K ((x - a i) / bandwidth) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ hother_zero i (Finset.mem_filter.mp hi).2
        rw [hnot, add_zero]
        have hle_K0 : ∀ u, K u ≤ K 0 := fun u ↦ by
          by_cases hu : u = 0
          · rw [hu]
          · exact (hK_unimodal u hu).le
        calc ∑ i ∈ Finset.univ.filter (fun i : ι ↦ a i = a j), K ((x - a i) / bandwidth)
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ a i = a j), K 0 :=
              Finset.sum_le_sum fun i _ ↦ hle_K0 _
          _ = ((Finset.univ.filter fun i : ι ↦ a i = a j).card : ℝ) * K 0 := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Finset.univ.filter fun i : ι ↦ a i = a j).card : ℝ) + 1 ≤ (n_t : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (hmode (a j) hjt)
      have hkd_x : kernelDensity a K bandwidth x ≤
          ((Fintype.card ι : ℝ) * bandwidth)⁻¹ * (((n_t : ℝ) - 1) * K 0) := by
        rw [kernelDensity_apply]
        refine mul_le_mul_of_nonneg_left (hsum_le.trans ?_) hc_pos.le
        nlinarith
      linarith [hKD_t]
    · push Not at hex
      have hkd_zero : kernelDensity a K bandwidth x = 0 := by
        rw [kernelDensity_apply, Finset.sum_eq_zero fun i _ ↦ hex i, mul_zero]
      have h1_le : (1 : ℝ) ≤ (n_t : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt
          (Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩)
      rw [hkd_zero, hKD_t]
      have hprod : ((Fintype.card ι : ℝ) * bandwidth)⁻¹ * K 0 ≤
          ((Fintype.card ι : ℝ) * bandwidth)⁻¹ * ((n_t : ℝ) * K 0) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hc_pos.le
      linarith
  rw [isWellSeparatedMaximizer_iff]
  intro ε hε
  let gap_out : ℝ := ((Fintype.card ι : ℝ) * bandwidth)⁻¹ * K 0
  have hgap_out_pos : 0 < gap_out := mul_pos hc_pos hK0
  by_cases hε_ge : bandwidth * R < ε
  · refine ⟨gap_out, hgap_out_pos, fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx
    exact hout_bound x (hε_ge.trans_le hx)
  · push Not at hε_ge
    let A_ann : Set ℝ := {x : ℝ | ε ≤ |x - t| ∧ |x - t| ≤ bandwidth * R}
    have hA_comp : IsCompact A_ann := by
      have hsub : A_ann ⊆ Set.Icc (t - bandwidth * R) (t + bandwidth * R) := fun x hx ↦ by
        rcases abs_le.mp hx.2 with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      have hclosed : IsClosed A_ann :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).inter
          (isClosed_le (continuous_id.sub continuous_const).abs continuous_const)
      exact isCompact_Icc.of_isClosed_subset hclosed hsub
    have hA_ne : A_ann.Nonempty := ⟨t + ε, by simp [A_ann, abs_of_pos hε, hε_ge]⟩
    have h_on_ann : ∀ x ∈ A_ann, kernelDensity a K bandwidth x < kernelDensity a K bandwidth t := by
      intro x hx
      have hxt_ne : (x - t) / bandwidth ≠ 0 := by
        have hx1 : ε ≤ |x - t| := hx.1
        have hne : x - t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx1; linarith
        exact div_ne_zero hne hb_pos.ne'
      have hsum_ann : ∑ i : ι, K ((x - a i) / bandwidth) =
          (n_t : ℝ) * K ((x - t) / bandwidth) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ a i = t)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ a i = t), K ((x - a i) / bandwidth) =
            (n_t : ℝ) * K ((x - t) / bandwidth) := by
          have hcongr : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ a i = t),
              K ((x - a i) / bandwidth) = K ((x - t) / bandwidth) := fun i hi ↦ by
            rw [(Finset.mem_filter.mp hi).2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬a i = t),
            K ((x - a i) / bandwidth) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : a i ≠ a i₀ := by rw [hi₀]; exact (Finset.mem_filter.mp hi).2
          have hsep_i : Δ ≤ |t - a i| := by rw [← hi₀, abs_sub_comm]; exact hsep i i₀ hne
          have htri : |t - a i| ≤ |x - t| + |x - a i| := by
            calc |t - a i| = |(x - a i) - (x - t)| := by ring_nf
              _ ≤ |x - a i| + |x - t| := abs_sub _ _
              _ = |x - t| + |x - a i| := add_comm _ _
          refine kernel_eq_zero_of_abs_gt_of_support_subset hsupp ?_
          rw [abs_div, abs_of_pos hb_pos, lt_div_iff₀ hb_pos, mul_comm]
          linarith [hx.2]
        rw [h1, h2, add_zero]
      rw [kernelDensity_apply, hsum_ann, hKD_t]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hK_unimodal _ hxt_ne) hn_t_pos) hc_pos
    have hf_cont := continuous_kernelDensity a hK_cont bandwidth
    obtain ⟨x_max, hx_in, hx_max⟩ := hA_comp.exists_isMaxOn hA_ne hf_cont.continuousOn
    let gap_in : ℝ := kernelDensity a K bandwidth t - kernelDensity a K bandwidth x_max
    have hgap_in_pos : 0 < gap_in := sub_pos.mpr (h_on_ann x_max hx_in)
    refine ⟨min gap_out gap_in, lt_min hgap_out_pos hgap_in_pos, fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx
    by_cases hx_le : |x - t| ≤ bandwidth * R
    · have hle_max : kernelDensity a K bandwidth x ≤ kernelDensity a K bandwidth x_max :=
        hx_max ⟨hx, hx_le⟩
      have hmin : min gap_out gap_in ≤ gap_in := min_le_right _ _
      linarith
    · push Not at hx_le
      have hmin : min gap_out gap_in ≤ gap_out := min_le_left _ _
      linarith [hout_bound x hx_le]

/-- Under the hypotheses of `isWellSeparatedMaximizer_kernelDensity_of_support_subset`, `t` is the
unique global maximizer of `kernelDensity a K bandwidth` on `ℝ` and `kdeMode a K bandwidth = t`. -/
theorem kdeMode_eq_of_support_subset {ι : Type*} [Fintype ι] {a : ι → ℝ} {t : ℝ}
    (hmode : ∀ s : ℝ, s ≠ t →
      (Finset.univ.filter fun i : ι ↦ a i = s).card <
        (Finset.univ.filter fun i : ι ↦ a i = t).card)
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0) {R : ℝ} (hR : 0 < R)
    (hsupp : Function.support K ⊆ Set.Icc (-R) R) {Δ : ℝ} (hΔ : 0 < Δ)
    (hsep : ∀ i j : ι, a i ≠ a j → Δ ≤ |a i - a j|) {h₀ : ℝ} (hh₀ : h₀ < Δ / (2 * R))
    {bandwidth : ℝ} (hb_pos : 0 < bandwidth) (hb_le : bandwidth ≤ h₀) :
    {x : ℝ | IsMaxOn (kernelDensity a K bandwidth) Set.univ x} = {t} ∧
      kdeMode a K bandwidth = t := by
  have hsep_max := isWellSeparatedMaximizer_kernelDensity_of_support_subset hmode hK_cont
    hK_nonneg hK_unimodal hR hsupp hΔ hsep hh₀ hb_pos hb_le
  have hset : {x : ℝ | IsMaxOn (kernelDensity a K bandwidth) Set.univ x} = {t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hxt ↦ ?_⟩
    · by_contra hne
      obtain ⟨δ, hδ_pos, hδ⟩ := isWellSeparatedMaximizer_iff.mp hsep_max (dist x t)
        (dist_pos.mpr hne)
      have h1 : kernelDensity a K bandwidth x ≤ kernelDensity a K bandwidth t - δ := hδ x le_rfl
      have h2 : kernelDensity a K bandwidth t ≤ kernelDensity a K bandwidth x := hx (Set.mem_univ t)
      linarith
    · subst hxt
      exact fun y _ ↦ hsep_max.le y
  refine ⟨hset, ?_⟩
  rw [kdeMode_def, hset, csInf_singleton]

private lemma exists_pairwise_gap {ι : Type*} [Finite ι] (a : ι → ℝ) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ i j : ι, a i ≠ a j → Δ ≤ |a i - a j| := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let P : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ a p.1 ≠ a p.2
  by_cases hP : P.Nonempty
  · let Δ : ℝ := P.inf' hP fun p ↦ |a p.1 - a p.2|
    have hΔ_pos : 0 < Δ := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact abs_sub_pos.mpr (Finset.mem_filter.mp hp).2
    refine ⟨Δ, hΔ_pos, fun i j hij ↦ ?_⟩
    exact Finset.inf'_le (fun p : ι × ι ↦ |a p.1 - a p.2|)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  · exact ⟨1, zero_lt_one, fun i j hij ↦
      False.elim (hP ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩⟩)⟩

/-- Automatic bandwidth selection for any finite family `a : ι → ℝ` with unique mode `t` and any
continuous nonnegative strictly unimodal kernel supported in `[-R, R]` (`R > 0`): there exists
`h₀ > 0` such that for all `0 < bandwidth ≤ h₀`, `t` is a well-separated global maximizer of
`kernelDensity a K bandwidth` and `kdeMode a K bandwidth = t`. -/
theorem exists_bandwidth_kdeMode_eq_of_support_subset {ι : Type*} [Fintype ι] {a : ι → ℝ} {t : ℝ}
    (hmode : ∀ s : ℝ, s ≠ t →
      (Finset.univ.filter fun i : ι ↦ a i = s).card <
        (Finset.univ.filter fun i : ι ↦ a i = t).card)
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0) {R : ℝ} (hR : 0 < R)
    (hsupp : Function.support K ⊆ Set.Icc (-R) R) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      IsWellSeparatedMaximizer (kernelDensity a K bandwidth) t ∧
        kdeMode a K bandwidth = t := by
  obtain ⟨Δ, hΔ_pos, hsep⟩ := exists_pairwise_gap a
  have hh₀_pos : 0 < Δ / (4 * R) := by positivity
  have hh₀_lt : Δ / (4 * R) < Δ / (2 * R) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨Δ / (4 * R), hh₀_pos, fun bandwidth hb_pos hb_le ↦ ⟨?_, ?_⟩⟩
  · exact isWellSeparatedMaximizer_kernelDensity_of_support_subset hmode hK_cont hK_nonneg
      hK_unimodal hR hsupp hΔ_pos hsep hh₀_lt hb_pos hb_le
  · exact (kdeMode_eq_of_support_subset hmode hK_cont hK_nonneg hK_unimodal hR hsupp hΔ_pos hsep
      hh₀_lt hb_pos hb_le).2

/-- Vanishing-tail unimodal kernel mode localization: if `K` is continuous, nonnegative, strictly
unimodal at `0`, and vanishes at infinity, and `a : ι → ℝ` has unique mode `t`, then for every
radius `r > 0` there exists `h₀ > 0` such that for all `0 < bandwidth ≤ h₀`, every `x` with
`r ≤ |x - t|` satisfies `kernelDensity a K bandwidth x < kernelDensity a K bandwidth t` and
`|kdeMode a K bandwidth - t| < r`. -/
theorem exists_bandwidth_kdeMode_mem_ball_of_tendsto_zero {ι : Type*} [Fintype ι] {a : ι → ℝ}
    {t : ℝ}
    (hmode : ∀ s : ℝ, s ≠ t →
      (Finset.univ.filter fun i : ι ↦ a i = s).card <
        (Finset.univ.filter fun i : ι ↦ a i = t).card)
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0) {r : ℝ} (hr : 0 < r) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      (∀ x : ℝ, r ≤ |x - t| →
        kernelDensity a K bandwidth x < kernelDensity a K bandwidth t) ∧
        |kdeMode a K bandwidth - t| < r := by
  classical
  obtain ⟨h_ne, i₀, hi₀⟩ := nonempty_and_exists_eq_of_unique_mode hmode
  let _ : Nonempty ι := h_ne
  have hK0 : 0 < K 0 := kernel_zero_pos_of_unimodal hK_nonneg hK_unimodal
  have hle_K0 : ∀ u, K u ≤ K 0 := fun u ↦ by
    by_cases hu : u = 0
    · rw [hu]
    · exact (hK_unimodal u hu).le
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨Δ, hΔ_pos, hsep⟩ := exists_pairwise_gap a
  let n_t : ℕ := (Finset.univ.filter fun i : ι ↦ a i = t).card
  have hn_t_pos : (0 : ℝ) < (n_t : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let ε : ℝ := K 0 / (4 * (Fintype.card ι : ℝ))
  have hε_pos : 0 < ε := div_pos hK0 (by positivity)
  obtain ⟨T, hT_nonneg, hT⟩ := exists_radius_kernel_lt hK_tend hε_pos
  let ρ : ℝ := min r (Δ / 2)
  have hρ_pos : 0 < ρ := lt_min hr (by positivity)
  let h₀ : ℝ := ρ / (T + 1)
  have hh₀_pos : 0 < h₀ := div_pos hρ_pos (by linarith)
  refine ⟨h₀, hh₀_pos, fun bandwidth hb_pos hb_le ↦ ?_⟩
  have hc_pos : 0 < ((Fintype.card ι : ℝ) * bandwidth)⁻¹ := inv_pos.mpr (mul_pos hm_pos hb_pos)
  have htail_small : ∀ z : ℝ, ρ ≤ |z| → K (z / bandwidth) < ε := fun z hz ↦ by
    refine hT (z / bandwidth) ?_
    rw [abs_div, abs_of_pos hb_pos, lt_div_iff₀ hb_pos]
    have h1 : bandwidth * (T + 1) ≤ ρ := by
      have hmul := mul_le_mul_of_nonneg_right hb_le (by linarith : 0 ≤ T + 1)
      rwa [div_mul_cancel₀ _ (by linarith)] at hmul
    linarith
  have hlow_t : ((n_t : ℝ) * K 0) ≤ ∑ i : ι, K ((t - a i) / bandwidth) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ a i = t)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ a i = t), K ((t - a i) / bandwidth) =
        (n_t : ℝ) * K 0 := by
      have hcongr : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ a i = t),
          K ((t - a i) / bandwidth) = K 0 := fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, sub_self, zero_div]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬a i = t), K ((t - a i) / bandwidth) :=
      Finset.sum_nonneg fun i _ ↦ hK_nonneg _
    linarith
  have hstrict : ∀ x : ℝ, r ≤ |x - t| →
      kernelDensity a K bandwidth x < kernelDensity a K bandwidth t := fun x hx ↦ by
    rw [kernelDensity_apply, kernelDensity_apply]
    refine mul_lt_mul_of_pos_left ?_ hc_pos
    have hx_ρ : ρ ≤ |x - t| := (min_le_left r (Δ / 2)).trans hx
    by_cases hnear : ∃ j : ι, |x - a j| < Δ / 2
    · obtain ⟨j, hj⟩ := hnear
      have hother_far : ∀ i : ι, a i ≠ a j → ρ ≤ |x - a i| := fun i hij ↦ by
        have hsep_ij := hsep i j hij
        have htri : |a i - a j| ≤ |x - a i| + |x - a j| := by
          calc |a i - a j| = |(x - a j) - (x - a i)| := by ring_nf
            _ ≤ |x - a j| + |x - a i| := abs_sub _ _
            _ = |x - a i| + |x - a j| := add_comm _ _
        have hρ_le : ρ ≤ Δ / 2 := min_le_right r (Δ / 2)
        linarith
      by_cases hjt : a j = t
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ a i = t)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ a i = t), K ((x - a i) / bandwidth) ≤
            (n_t : ℝ) * ε := by
          calc ∑ i ∈ Finset.univ.filter (fun i : ι ↦ a i = t), K ((x - a i) / bandwidth)
              ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ a i = t), ε :=
                Finset.sum_le_sum fun i hi ↦ by
                  rw [(Finset.mem_filter.mp hi).2]
                  exact (htail_small (x - t) hx_ρ).le
            _ = (n_t : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬a i = t), K ((x - a i) / bandwidth) ≤
            (((Fintype.card ι : ℝ) - (n_t : ℝ)) * ε) := by
          have hcard_compl : (Finset.univ.filter fun i : ι ↦ ¬a i = t).card + n_t =
              Fintype.card ι := by
            have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun i : ι ↦ a i = t)
            simpa [n_t, add_comm] using h
          have hcard_eq : ((Finset.univ.filter fun i : ι ↦ ¬a i = t).card : ℝ) =
              (Fintype.card ι : ℝ) - (n_t : ℝ) := by
            have hc : ((Finset.univ.filter fun i : ι ↦ ¬a i = t).card : ℝ) + (n_t : ℝ) =
                (Fintype.card ι : ℝ) := by exact_mod_cast hcard_compl
            linarith
          calc ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬a i = t), K ((x - a i) / bandwidth)
              ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ ¬a i = t), ε :=
                Finset.sum_le_sum fun i hi ↦ by
                  have hij : a i ≠ a j := by rw [hjt]; exact (Finset.mem_filter.mp hi).2
                  exact (htail_small (x - a i) (hother_far i hij)).le
            _ = ((Finset.univ.filter fun i : ι ↦ ¬a i = t).card : ℝ) * ε := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((Fintype.card ι : ℝ) - (n_t : ℝ)) * ε := by rw [hcard_eq]
        have hsum_eps : (Fintype.card ι : ℝ) * ε = K 0 / 4 := by
          dsimp [ε]; field_simp
        have h1_le : (1 : ℝ) ≤ (n_t : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt
            (Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩)
        have hK_le : K 0 ≤ (n_t : ℝ) * K 0 := by nlinarith
        linarith
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ a i = a j)]
        let n_j : ℕ := (Finset.univ.filter fun i : ι ↦ a i = a j).card
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ a i = a j), K ((x - a i) / bandwidth) ≤
            (n_j : ℝ) * K 0 := by
          calc ∑ i ∈ Finset.univ.filter (fun i : ι ↦ a i = a j), K ((x - a i) / bandwidth)
              ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ a i = a j), K 0 :=
                Finset.sum_le_sum fun i _ ↦ hle_K0 _
            _ = (n_j : ℝ) * K 0 := by rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬a i = a j), K ((x - a i) / bandwidth) ≤
            (Fintype.card ι : ℝ) * ε := by
          calc ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬a i = a j), K ((x - a i) / bandwidth)
              ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ ¬a i = a j), ε :=
                Finset.sum_le_sum fun i hi ↦
                  (htail_small (x - a i) (hother_far i (Finset.mem_filter.mp hi).2)).le
            _ = ((Finset.univ.filter fun i : ι ↦ ¬a i = a j).card : ℝ) * ε := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Fintype.card ι : ℝ) * ε := by
                refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
                exact_mod_cast (Finset.card_filter_le Finset.univ _)
        have hsum_eps : (Fintype.card ι : ℝ) * ε = K 0 / 4 := by
          dsimp [ε]; field_simp
        have hnj_lt : (n_j : ℝ) + 1 ≤ (n_t : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (hmode (a j) hjt)
        have hgap : (n_j : ℝ) * K 0 + K 0 ≤ (n_t : ℝ) * K 0 := by nlinarith
        linarith
    · push Not at hnear
      have hsum_lt : ∑ i : ι, K ((x - a i) / bandwidth) < ∑ _i : ι, ε :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          htail_small (x - a i) ((min_le_right r (Δ / 2)).trans (hnear i))
      have hsum_eps : (∑ _i : ι, ε) = K 0 / 4 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [ε]; field_simp
      have h1_le : (1 : ℝ) ≤ (n_t : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt
          (Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩)
      have hK_le : K 0 ≤ (n_t : ℝ) * K 0 := by nlinarith
      linarith
  refine ⟨hstrict, ?_⟩
  by_contra! hge
  have hmax := (isMaxOn_kdeMode a hK_cont hK_tend hK_nonneg hK0 hb_pos).2.2 (Set.mem_univ t)
  exact not_le_of_gt (hstrict (kdeMode a K bandwidth) hge) hmax

/-! #### Hypothesis-Sharpness Counterexamples -/

/-- Standard univariate Gaussian smoothing kernel
`K(u) = (√(2π))⁻¹ * exp(-u² / 2)`. -/
noncomputable def gaussianKernel (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))

/-- Unfolding identity for `gaussianKernel`. -/
theorem gaussianKernel_def (u : ℝ) :
    gaussianKernel u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by rfl

@[simp, grind =]
theorem gaussianKernel_apply (u : ℝ) :
    gaussianKernel u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by rfl

/-- Regularity of `gaussianKernel`: symmetry, nonnegativity, strict unimodality at `0`, vanishing
tails at infinity, and global Lipschitz continuity. -/
theorem gaussianKernel_properties :
    (∀ u, gaussianKernel (-u) = gaussianKernel u) ∧
      (∀ u, 0 ≤ gaussianKernel u) ∧
      (∀ u, u ≠ 0 → gaussianKernel u < gaussianKernel 0) ∧
      Tendsto gaussianKernel (cocompact ℝ) (𝓝 0) ∧
      ∃ L : ℝ≥0, LipschitzWith L gaussianKernel := by
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u; simp [gaussianKernel_apply]
  · intro u; exact mul_nonneg hc_pos.le (Real.exp_pos _).le
  · intro u hu
    simp only [gaussianKernel_apply]
    refine mul_lt_mul_of_pos_left ?_ hc_pos
    rw [Real.exp_lt_exp]
    have hsq : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    linarith
  · have hsq_atTop : Tendsto (fun u : ℝ ↦ -(u ^ 2 / 2)) (cocompact ℝ) atBot := by
      rw [cocompact_eq_atBot_atTop, tendsto_sup]
      have h1 : ∀ l : Filter ℝ, Tendsto (fun u : ℝ ↦ u ^ 2) l atTop →
          Tendsto (fun u : ℝ ↦ -(u ^ 2 / 2)) l atBot := fun l hl ↦
        tendsto_neg_atTop_atBot.comp (hl.atTop_div_const zero_lt_two)
      have hpow : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop :=
        tendsto_pow_atTop (n := 2) (by norm_num)
      have hbot : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop :=
        (hpow.comp tendsto_neg_atBot_atTop).congr fun u ↦ by simp [Function.comp_apply]
      exact ⟨h1 atBot hbot, h1 atTop hpow⟩
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) (cocompact ℝ) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hsq_atTop
    have hmul : Tendsto (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)))
        (cocompact ℝ) (𝓝 0) := by
      simpa only [mul_zero] using hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    exact hmul.congr fun u ↦ (gaussianKernel_apply u).symm
  · have hderiv : ∀ u : ℝ, HasDerivAt gaussianKernel
        (-(Real.sqrt (2 * Real.pi))⁻¹ * u * Real.exp (-(u ^ 2 / 2))) u := fun u ↦ by
      have hp : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hinner : HasDerivAt (fun v : ℝ ↦ -(v ^ 2 / 2)) (-u) u :=
        ((hp.div_const 2).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by ring)
      have hexp := hinner.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      refine (hexp.congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ (gaussianKernel_apply v).symm)).congr_deriv ?_
      ring
    refine ⟨1, lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hderiv u).differentiableAt) fun u ↦ ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hderiv u).deriv, Real.norm_eq_abs]
    have habs_u_exp : |u| * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
      by_cases hu1 : |u| ≤ 1
      · have hexp_le : Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hsq_nonneg : 0 ≤ u ^ 2 / 2 := by positivity
          linarith
        nlinarith [Real.exp_pos (-(u ^ 2 / 2)), abs_nonneg u]
      · push Not at hu1
        have hle_sq : |u| ≤ u ^ 2 / 2 + 1 / 2 := by
          have hsq : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg _
          have habs_sq : |u| ^ 2 = u ^ 2 := sq_abs u
          linarith
        have hlin : |u| ≤ Real.exp (u ^ 2 / 2) := by
          have h1 := Real.add_one_le_exp (u ^ 2 / 2)
          linarith
        have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(u ^ 2 / 2))).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      linarith [Real.two_le_pi]
    have hc_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
    calc |-(Real.sqrt (2 * Real.pi))⁻¹ * u * Real.exp (-(u ^ 2 / 2))|
        = (Real.sqrt (2 * Real.pi))⁻¹ * (|u| * Real.exp (-(u ^ 2 / 2))) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hc_pos, abs_of_pos (Real.exp_pos _), mul_assoc]
      _ ≤ 1 * 1 := mul_le_mul hc_le habs_u_exp (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- Gaussian positive-drift counterexample: the three-point family `![0, 0, 1]` has unique mode `0`,
yet for **every** `bandwidth > 0`, `kernelDensity ![0, 0, 1] gaussianKernel bandwidth` has strictly
positive derivative at `0`, so `0` is not a global maximizer and
`kdeMode ![0, 0, 1] gaussianKernel bandwidth ≠ 0`. -/
theorem kdeMode_gaussianKernel_ne_zero {bandwidth : ℝ} (hb : 0 < bandwidth) :
    (∀ s : ℝ, s ≠ 0 →
      (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i = s).card <
        (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i = 0).card) ∧
    HasDerivAt (kernelDensity (![0, 0, 1] : Fin 3 → ℝ) gaussianKernel bandwidth)
      ((3 * Real.sqrt (2 * Real.pi) * bandwidth ^ 3)⁻¹ *
        Real.exp (-(1 / (2 * bandwidth ^ 2)))) 0 ∧
    ¬ IsMaxOn (kernelDensity (![0, 0, 1] : Fin 3 → ℝ) gaussianKernel bandwidth) Set.univ 0 ∧
    kdeMode (![0, 0, 1] : Fin 3 → ℝ) gaussianKernel bandwidth ≠ 0 := by
  classical
  have hmode : ∀ s : ℝ, s ≠ 0 →
      (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i = s).card <
        (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i = 0).card := by
    have hcard0 : (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i = 0).card = 2 := by
      have heq : (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i = 0) = {0, 1} := by
        ext i; fin_cases i <;> simp
      rw [heq]; decide
    intro s hs
    rw [hcard0]
    by_cases hs1 : s = 1
    · subst hs1
      have heq : (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i = 1) = {2} := by
        ext i; fin_cases i <;> simp
      rw [heq]; decide
    · have heq : (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i = s) = ∅ := by
        ext i; fin_cases i <;> simp [hs, hs1, eq_comm]
      rw [heq]; decide
  have hterm : ∀ c : ℝ, HasDerivAt (fun x : ℝ ↦ gaussianKernel ((x - c) / bandwidth))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (c / bandwidth ^ 2) *
        Real.exp (-((0 - c) ^ 2 / (2 * bandwidth ^ 2)))) 0 := fun c ↦ by
    have hb_ne : bandwidth ≠ 0 := hb.ne'
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - c) / bandwidth) (1 / bandwidth) 0 :=
      ((hasDerivAt_id (0 : ℝ)).sub_const c).div_const bandwidth
    have hsq : HasDerivAt (fun x : ℝ ↦ -(((x - c) / bandwidth) ^ 2 / 2))
        (c / bandwidth ^ 2) 0 := by
      have hp := ((hlin.pow 2).div_const 2).neg
      refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp; ring
    have hexp := hsq.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · exact (gaussianKernel_apply ((x - c) / bandwidth)).symm
    · have h0 : -(((0 - c) / bandwidth) ^ 2 / 2) = -((0 - c) ^ 2 / (2 * bandwidth ^ 2)) := by
        field_simp
      rw [h0]; ring
  have hfun_eq : kernelDensity (![0, 0, 1] : Fin 3 → ℝ) gaussianKernel bandwidth = fun x ↦
      ((3 : ℝ) * bandwidth)⁻¹ *
        (gaussianKernel ((x - 0) / bandwidth) +
          gaussianKernel ((x - 0) / bandwidth) +
          gaussianKernel ((x - 1) / bandwidth)) := by
    ext x
    rw [kernelDensity_apply, Fin.sum_univ_three]
    simp [add_assoc]
  have hd_sum := ((hterm 0).add (hterm 0)).add (hterm 1)
  have hd_kd : HasDerivAt (kernelDensity (![0, 0, 1] : Fin 3 → ℝ) gaussianKernel bandwidth)
      ((3 * Real.sqrt (2 * Real.pi) * bandwidth ^ 3)⁻¹ *
        Real.exp (-(1 / (2 * bandwidth ^ 2)))) 0 := by
    rw [hfun_eq]
    refine (hd_sum.const_mul (((3 : ℝ) * bandwidth)⁻¹)).congr_deriv ?_
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne'
    have hb_ne : bandwidth ≠ 0 := hb.ne'
    simp only [zero_div, mul_zero, zero_sub, even_two.neg_pow, one_pow]
    field_simp; ring
  have hd_pos : 0 < (3 * Real.sqrt (2 * Real.pi) * bandwidth ^ 3)⁻¹ *
      Real.exp (-(1 / (2 * bandwidth ^ 2))) := by
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
    positivity
  have hnot_max : ¬ IsMaxOn (kernelDensity (![0, 0, 1] : Fin 3 → ℝ) gaussianKernel bandwidth)
      Set.univ 0 := fun hmax ↦ by
    have hzero := (hmax.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero hd_kd
    linarith
  have hprops := gaussianKernel_properties
  have hK0_pos : 0 < gaussianKernel 0 :=
    kernel_zero_pos_of_unimodal hprops.2.1 hprops.2.2.1
  obtain ⟨L, hL⟩ := hprops.2.2.2.2
  have hkde_max := (isMaxOn_kdeMode (![0, 0, 1] : Fin 3 → ℝ) hL.continuous hprops.2.2.2.1
    hprops.2.1 hK0_pos hb).2.2
  have hne : kdeMode (![0, 0, 1] : Fin 3 → ℝ) gaussianKernel bandwidth ≠ 0 := fun heq ↦ by
    rw [heq] at hkde_max
    exact hnot_max hkde_max
  exact ⟨hmode, hd_kd, hnot_max, hne⟩

/-- Compact-support triangular tent kernel `K(u) = max 0 (1 - |u|)`. -/
def tentKernel (u : ℝ) : ℝ :=
  max 0 (1 - |u|)

/-- Unfolding identity for `tentKernel`. -/
theorem tentKernel_def (u : ℝ) : tentKernel u = max 0 (1 - |u|) := by rfl

@[simp, grind =]
theorem tentKernel_apply (u : ℝ) : tentKernel u = max 0 (1 - |u|) := by rfl

/-- Regularity of `tentKernel`: `1`-Lipschitz continuity, symmetry, nonnegativity, compact support
in `[-1, 1]`, and strict unimodality at `0`. -/
theorem tentKernel_properties :
    LipschitzWith 1 tentKernel ∧
      (∀ u, tentKernel (-u) = tentKernel u) ∧
      (∀ u, 0 ≤ tentKernel u) ∧
      Function.support tentKernel ⊆ Set.Icc (-1) 1 ∧
      ∀ u, u ≠ 0 → tentKernel u < tentKernel 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have habs : LipschitzWith 1 (fun u : ℝ ↦ |u|) :=
      LipschitzWith.mk_one fun x y ↦ by simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
    have h1 : LipschitzWith 1 (fun u : ℝ ↦ 1 - |u|) := by
      simpa using (LipschitzWith.const (1 : ℝ)).sub habs
    have hmax : LipschitzWith 1 (fun u : ℝ ↦ max 0 (1 - |u|)) := h1.const_max 0
    have heq : tentKernel = fun u : ℝ ↦ max 0 (1 - |u|) := funext tentKernel_apply
    rwa [heq]
  · intro u; simp [tentKernel_apply]
  · intro u; exact le_max_left 0 _
  · intro u hu
    rw [Function.mem_support, tentKernel_apply] at hu
    rw [Set.mem_Icc, ← abs_le]
    by_contra! hgt
    exact hu (max_eq_left (by linarith))
  · intro u hu
    have habs_pos : 0 < |u| := abs_pos.mpr hu
    simp only [tentKernel_apply, abs_zero, sub_zero, max_eq_right zero_le_one]
    exact max_lt zero_lt_one (by linarith)

/-- Off-mode clustering counterexample: for **every** proposed bandwidth threshold `h₀ > 0`, taking
`h = min h₀ 1` and `a = ![0, 0, 1, 1 + h / 4, 1 + h / 2]` yields a 5-point family with unique mode
`0` whose nonzero entries all satisfy `1 ≤ |a i - 0|` (independent of `h₀`), yet for `0 < h ≤ h₀`
three clustered off-mode bumps overlap at `1 + h / 4` so `kdeMode a tentKernel h ≠ 0`. -/
theorem exists_cluster_kdeMode_tentKernel_ne_zero {h₀ : ℝ} (hh₀ : 0 < h₀) :
    let h : ℝ := min h₀ 1
    let a : Fin 5 → ℝ := ![0, 0, 1, 1 + h / 4, 1 + h / 2]
    0 < h ∧ h ≤ h₀ ∧
      (∀ s : ℝ, s ≠ 0 →
        (Finset.univ.filter fun i : Fin 5 ↦ a i = s).card <
          (Finset.univ.filter fun i : Fin 5 ↦ a i = 0).card) ∧
      (∀ i : Fin 5, a i ≠ 0 → 1 ≤ |a i - 0|) ∧
      kernelDensity a tentKernel h 0 < kernelDensity a tentKernel h (1 + h / 4) ∧
      ¬ IsMaxOn (kernelDensity a tentKernel h) Set.univ 0 ∧
      kdeMode a tentKernel h ≠ 0 := by
  classical
  intro h a
  have hh_pos : 0 < h := lt_min hh₀ zero_lt_one
  have hh_le_h0 : h ≤ h₀ := min_le_left h₀ 1
  have hh_le_one : h ≤ 1 := min_le_right h₀ 1
  have ha_sep0 : ∀ i : Fin 5, a i ≠ 0 → 1 ≤ |a i - 0| := fun i hi ↦ by
    fin_cases i
    · exact False.elim (hi rfl)
    · exact False.elim (hi rfl)
    · simp [a]
    · have hv : a 3 = 1 + h / 4 := rfl
      change 1 ≤ |a 3 - 0|
      rw [hv, sub_zero, abs_of_pos (by linarith)]
      linarith
    · have hv : a 4 = 1 + h / 2 := rfl
      change 1 ≤ |a 4 - 0|
      rw [hv, sub_zero, abs_of_pos (by linarith)]
      linarith
  have hcard0 : (Finset.univ.filter fun i : Fin 5 ↦ a i = 0).card = 2 := by
    have heq : (Finset.univ.filter fun i : Fin 5 ↦ a i = 0) = {0, 1} := by
      ext i
      fin_cases i <;> simp [a] <;> linarith
    rw [heq]; decide
  have hmode : ∀ s : ℝ, s ≠ 0 →
      (Finset.univ.filter fun i : Fin 5 ↦ a i = s).card <
        (Finset.univ.filter fun i : Fin 5 ↦ a i = 0).card := fun s hs ↦ by
    rw [hcard0]
    by_contra! hge
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.one_lt_two.trans_le hge)
    have hai : a i = s := (Finset.mem_filter.mp hi).2
    have haj : a j = s := (Finset.mem_filter.mp hj).2
    have haij : a i = a j := hai.trans haj.symm
    fin_cases i <;> fin_cases j <;> simp [a] at hij hai haj haij
    all_goals first | exact hs hai.symm | exact hs haj.symm | linarith
  have hkd0 : kernelDensity a tentKernel h 0 = ((5 : ℝ) * h)⁻¹ * 2 := by
    rw [kernelDensity_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_five]
    have ht0 : tentKernel ((0 - 0) / h) = 1 := by simp [tentKernel_apply]
    have ht2 : tentKernel ((0 - 1) / h) = 0 := by
      simp only [tentKernel_apply, zero_sub, abs_div, abs_neg, abs_one, abs_of_pos hh_pos]
      have hge1 : 1 ≤ 1 / h := (one_le_div hh_pos).mpr hh_le_one
      exact max_eq_left (by linarith)
    have ht3 : tentKernel ((0 - (1 + h / 4)) / h) = 0 := by
      simp only [tentKernel_apply, zero_sub, abs_div, abs_neg, abs_of_pos hh_pos]
      have hpos_num : 0 < 1 + h / 4 := by linarith
      rw [abs_of_pos hpos_num]
      have hge1 : 1 ≤ (1 + h / 4) / h := (one_le_div hh_pos).mpr (by linarith)
      exact max_eq_left (by linarith)
    have ht4 : tentKernel ((0 - (1 + h / 2)) / h) = 0 := by
      simp only [tentKernel_apply, zero_sub, abs_div, abs_neg, abs_of_pos hh_pos]
      have hpos_num : 0 < 1 + h / 2 := by linarith
      rw [abs_of_pos hpos_num]
      have hge1 : 1 ≤ (1 + h / 2) / h := (one_le_div hh_pos).mpr (by linarith)
      exact max_eq_left (by linarith)
    simp only [a, Matrix.cons_val, ht0, ht2, ht3, ht4]
    ring
  have hkd_cl : kernelDensity a tentKernel h (1 + h / 4) = ((5 : ℝ) * h)⁻¹ * (5 / 2) := by
    rw [kernelDensity_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_five]
    have hc0 : tentKernel ((1 + h / 4 - 0) / h) = 0 := by
      simp only [tentKernel_apply, sub_zero, abs_div, abs_of_pos hh_pos]
      rw [abs_of_pos (by linarith : 0 < 1 + h / 4)]
      have hge1 : 1 ≤ (1 + h / 4) / h := (one_le_div hh_pos).mpr (by linarith)
      exact max_eq_left (by linarith)
    have hc2 : tentKernel ((1 + h / 4 - 1) / h) = 3 / 4 := by
      have hdiv : (1 + h / 4 - 1) / h = 1 / 4 := by field_simp; ring
      rw [hdiv, tentKernel_apply, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      norm_num
    have hc3 : tentKernel ((1 + h / 4 - (1 + h / 4)) / h) = 1 := by simp [tentKernel_apply]
    have hc4 : tentKernel ((1 + h / 4 - (1 + h / 2)) / h) = 3 / 4 := by
      have hdiv : (1 + h / 4 - (1 + h / 2)) / h = -(1 / 4) := by field_simp; ring
      rw [hdiv, tentKernel_apply, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      norm_num
    simp only [a, Matrix.cons_val, hc0, hc2, hc3, hc4]
    ring
  have hkd_lt : kernelDensity a tentKernel h 0 < kernelDensity a tentKernel h (1 + h / 4) := by
    rw [hkd0, hkd_cl]
    have hinv_pos : 0 < ((5 : ℝ) * h)⁻¹ := inv_pos.mpr (by positivity)
    exact mul_lt_mul_of_pos_left (by norm_num) hinv_pos
  have hnot_max : ¬ IsMaxOn (kernelDensity a tentKernel h) Set.univ 0 := fun hmax ↦
    not_le_of_gt hkd_lt (hmax (Set.mem_univ (1 + h / 4)))
  have ht_props := tentKernel_properties
  have ht_tend : Tendsto tentKernel (cocompact ℝ) (𝓝 0) :=
    tendsto_cocompact_zero_of_support_subset ht_props.2.2.2.1
  have ht0_pos : 0 < tentKernel 0 :=
    kernel_zero_pos_of_unimodal ht_props.2.2.1 ht_props.2.2.2.2
  have hkde_max := (isMaxOn_kdeMode a ht_props.1.continuous ht_tend ht_props.2.2.1 ht0_pos
    hh_pos).2.2
  have hne : kdeMode a tentKernel h ≠ 0 := fun heq ↦ by
    rw [heq] at hkde_max
    exact hnot_max hkde_max
  exact ⟨hh_pos, hh_le_h0, hmode, ha_sep0, hkd_lt, hnot_max, hne⟩

end PluralityGuarantees

/-! ### 3. Argmax Consistency and Ensemble Mode Estimator Consistency -/

section ModeConsistency

/-- Convergence in probability for approximate maximizers under a measurable uniform discrepancy
bound `|M_n n ω θ - M θ| ≤ U n ω` with `U n → 0` in `P`-probability. -/
theorem tendstoInMeasure_of_isWellSeparatedMaximizer {Θ Ω : Type*} [PseudoMetricSpace Θ]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {M : Θ → ℝ}
    {M_n : ℕ → Ω → Θ → ℝ} {θ₀ : Θ} {θ_hat : ℕ → Ω → Θ} {U : ℕ → Ω → ℝ}
    (hsep : IsWellSeparatedMaximizer M θ₀)
    (hmax : IsApproxMaximizer atTop (fun _ ↦ P) M_n θ₀ θ_hat)
    (hU_meas : ∀ n, Measurable (U n)) (hU_bound : ∀ n ω θ, |M_n n ω θ - M θ| ≤ U n ω)
    (hU_tend : TendstoInMeasure P U atTop (fun _ ↦ 0)) :
    TendstoInMeasure P θ_hat atTop (fun _ ↦ θ₀) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hU_real : ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ P.real {ω | c ≤ U n ω}) atTop (𝓝 0) := by
    intro c hc
    have hnorm := (tendstoInMeasure_iff_measureReal_norm.mp hU_tend) c hc
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hnorm
    change c ≤ ‖U n ω - 0‖
    rw [sub_zero, Real.norm_eq_abs]
    exact hω.trans (le_abs_self _)
  exact ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxMaximizer hsep hmax hU_meas
    hU_bound hU_real hε

/-- Uniform Lipschitz discrepancy bound for `kernelDensity`: for any `L_K`-Lipschitz kernel `K` and
`bandwidth > 0`, `|KD(a, K, h, x) - KD(b, K, h, x)| ≤ (L_K / (m * h²)) * ∑_i |a_i - b_i|`
uniformly in `x : ℝ`. -/
theorem abs_kernelDensity_sub_le_of_lipschitzWith {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K) {bandwidth : ℝ} (hb : 0 < bandwidth)
    (a b : ι → ℝ) (x : ℝ) :
    |kernelDensity a K bandwidth x - kernelDensity b K bandwidth x| ≤
      ((L_K : ℝ) / ((Fintype.card ι : ℝ) * bandwidth ^ 2)) * ∑ i : ι, |a i - b i| := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < ((Fintype.card ι : ℝ) * bandwidth)⁻¹ := inv_pos.mpr (mul_pos hm_pos hb)
  rw [kernelDensity_apply, kernelDensity_apply, ← mul_sub, abs_mul, abs_of_pos hc_pos,
    ← Finset.sum_sub_distrib]
  have hsum_le : |∑ i : ι, (K ((x - a i) / bandwidth) - K ((x - b i) / bandwidth))| ≤
      ∑ i : ι, ((L_K : ℝ) / bandwidth) * |a i - b i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hdist := hK_lip.dist_le_mul ((x - a i) / bandwidth) ((x - b i) / bandwidth)
    rw [Real.dist_eq, Real.dist_eq] at hdist
    have harg : |(x - a i) / bandwidth - (x - b i) / bandwidth| = |a i - b i| / bandwidth := by
      have hsub : (x - a i) / bandwidth - (x - b i) / bandwidth = -(a i - b i) / bandwidth := by
        ring
      rw [hsub, abs_div, abs_neg, abs_of_pos hb]
    rw [harg] at hdist
    calc |K ((x - a i) / bandwidth) - K ((x - b i) / bandwidth)|
        ≤ (L_K : ℝ) * (|a i - b i| / bandwidth) := hdist
      _ = ((L_K : ℝ) / bandwidth) * |a i - b i| := by ring
  calc ((Fintype.card ι : ℝ) * bandwidth)⁻¹ *
        |∑ i : ι, (K ((x - a i) / bandwidth) - K ((x - b i) / bandwidth))|
      ≤ ((Fintype.card ι : ℝ) * bandwidth)⁻¹ *
          ∑ i : ι, ((L_K : ℝ) / bandwidth) * |a i - b i| :=
        mul_le_mul_of_nonneg_left hsum_le hc_pos.le
    _ = ((Fintype.card ι : ℝ) * bandwidth)⁻¹ *
          (((L_K : ℝ) / bandwidth) * ∑ i : ι, |a i - b i|) := by rw [← Finset.mul_sum]
    _ = ((L_K : ℝ) / ((Fintype.card ι : ℝ) * bandwidth ^ 2)) * ∑ i : ι, |a i - b i| := by
        field_simp

/-- Limiting candidate family `k ↦ β + r_{k,d}` on `S_{X,d}` has unique mode `β` under
`SatisfiesPluralityRule`. -/
theorem unique_mode_add_confounderExposureRatio {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {d : ℕ}
    (hpl : SatisfiesPluralityRule μ h X U d) (β : ℝ) :
    ∀ s : ℝ, s ≠ β →
      (Finset.univ.filter fun k : exposureSupportIndices μ h X d ↦
        β + confounderExposureRatio μ h X U k.1 = s).card <
      (Finset.univ.filter fun k : exposureSupportIndices μ h X d ↦
        β + confounderExposureRatio μ h X U k.1 = β).card := by
  classical
  have hcard_eq : ∀ ν : ℝ,
      (Finset.univ.filter fun k : exposureSupportIndices μ h X d ↦
        β + confounderExposureRatio μ h X U k.1 = β + ν).card =
      (ratioCluster μ h X U d ν).card := fun ν ↦ by
    refine Finset.card_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ Subtype.ext heq)
      (fun j hj ↦ ?_)
    · rw [Finset.mem_filter] at hk
      exact mem_ratioCluster_iff.mpr ⟨k.2, by linarith [hk.2]⟩
    · obtain ⟨hj_supp, hj_eq⟩ := mem_ratioCluster_iff.mp hj
      exact ⟨⟨j, hj_supp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj_eq]⟩, rfl⟩
  intro s hs
  have hs_eq : s = β + (s - β) := by ring
  have hβ_eq : β = β + 0 := by ring
  have h1 := hcard_eq (s - β)
  rw [← hs_eq] at h1
  have h2 := hcard_eq 0
  rw [← hβ_eq] at h2
  rw [h1, h2]
  exact (satisfiesPluralityRule_iff.mp hpl) (s - β) (sub_ne_zero.mpr hs)

private theorem tendstoInMeasure_basisVotingModeEst_of_wellSeparated
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {d : ℕ}
    (hpl : SatisfiesPluralityRule μ h X U d) (β : ℝ)
    {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {R : ℝ} (hsupp : Function.support K ⊆ Set.Icc (-R) R)
    {bandwidth : ℝ} (hb_pos : 0 < bandwidth)
    (hsep_max : IsWellSeparatedMaximizer
      (kernelDensity (fun k : exposureSupportIndices μ h X d ↦
        β + confounderExposureRatio μ h X U k.1) K bandwidth) β)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (C : ∀ _n : ℕ, exposureSupportIndices μ h X d → Ω → ℝ)
    (hC_consist : ∀ k : exposureSupportIndices μ h X d,
      TendstoInMeasure P (fun n ω ↦ C n k ω) atTop
        (fun _ ↦ β + confounderExposureRatio μ h X U k.1)) :
    TendstoInMeasure P (basisVotingModeEst μ h X d C K bandwidth) atTop (fun _ ↦ β) := by
  classical
  let ι := exposureSupportIndices μ h X d
  let _ : Nonempty ι := hpl.exposureSupportIndices_nonempty.to_subtype
  let a_lim : ι → ℝ := fun k ↦ β + confounderExposureRatio μ h X U k.1
  have hK0 : 0 < K 0 := kernel_zero_pos_of_unimodal hK_nonneg hK_unimodal
  have hK_tend : Tendsto K (cocompact ℝ) (𝓝 0) :=
    tendsto_cocompact_zero_of_support_subset hsupp
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := isWellSeparatedMaximizer_iff.mp hsep_max ε hε
  let m : ℝ := (Fintype.card ι : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let c_lip : ℝ := ((L_K : ℝ) + 1) / (m * bandwidth ^ 2)
  have hc_lip_pos : 0 < c_lip := by positivity
  let U_raw : ℕ → Ω → ℝ := fun n ω ↦ c_lip * ∑ k : ι, |C n k ω - a_lim k|
  have hdisc : ∀ n ω x,
      |kernelDensity (fun k ↦ C n k ω) K bandwidth x -
        kernelDensity a_lim K bandwidth x| ≤ U_raw n ω := fun n ω x ↦ by
    have h1 := abs_kernelDensity_sub_le_of_lipschitzWith hK_lip hb_pos (fun k ↦ C n k ω) a_lim x
    have hsum_nonneg : 0 ≤ ∑ k : ι, |C n k ω - a_lim k| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hcoeff_le : (L_K : ℝ) / (m * bandwidth ^ 2) ≤ c_lip :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff_le hsum_nonneg)
  have hsub_event : ∀ n : ℕ,
      {ω : Ω | ε ≤ dist (basisVotingModeEst μ h X d C K bandwidth n ω) β} ⊆
        ⋃ k ∈ (Finset.univ : Finset ι),
          {ω : Ω | δ / (2 * c_lip * m) ≤ |C n k ω - a_lim k|} := fun n ω hω ↦ by
    have hmax_ω : IsMaxOn (kernelDensity (fun k ↦ C n k ω) K bandwidth) Set.univ
        (basisVotingModeEst μ h X d C K bandwidth n ω) := by
      rw [basisVotingModeEst_apply]
      exact (isMaxOn_kdeMode (fun k ↦ C n k ω) hK_lip.continuous hK_tend hK_nonneg hK0 hb_pos).2.2
    have hopt : kernelDensity (fun k ↦ C n k ω) K bandwidth β ≤
        kernelDensity (fun k ↦ C n k ω) K bandwidth
          (basisVotingModeEst μ h X d C K bandwidth n ω) := hmax_ω (Set.mem_univ β)
    have hsep_ω := hδ (basisVotingModeEst μ h X d C K bandwidth n ω) hω
    have h1 := (abs_le.mp (hdisc n ω β)).1
    have h2 := (abs_le.mp (hdisc n ω (basisVotingModeEst μ h X d C K bandwidth n ω))).2
    have hU_ge : δ / 2 ≤ U_raw n ω := by linarith
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hsum_lt : ∑ k : ι, |C n k ω - a_lim k| < ∑ _k : ι, (δ / (2 * c_lip * m)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hnot k trivial
    have hsum_eq : (∑ _k : ι, (δ / (2 * c_lip * m))) = δ / (2 * c_lip) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change m * (δ / (2 * c_lip * m)) = δ / (2 * c_lip)
      field_simp
    have hU_lt : U_raw n ω < δ / 2 := by
      dsimp [U_raw]
      calc c_lip * ∑ k : ι, |C n k ω - a_lim k|
          < c_lip * (δ / (2 * c_lip)) :=
            mul_lt_mul_of_pos_left (hsum_lt.trans_eq hsum_eq) hc_lip_pos
        _ = δ / 2 := by field_simp
    linarith
  have hterm_tend : ∀ k ∈ (Finset.univ : Finset ι),
      Tendsto (fun n ↦ P.real {ω : Ω | δ / (2 * c_lip * m) ≤ |C n k ω - a_lim k|}) atTop
        (𝓝 0) := fun k _ ↦ by
    have hk := (tendstoInMeasure_iff_measureReal_norm.mp (hC_consist k))
      (δ / (2 * c_lip * m)) (by positivity)
    simpa only [Real.norm_eq_abs] using hk
  have hsum_tend : Tendsto (fun n ↦ ∑ k ∈ (Finset.univ : Finset ι),
      P.real {ω : Ω | δ / (2 * c_lip * m) ≤ |C n k ω - a_lim k|}) atTop (𝓝 0) := by
    have hsum_ind : ∀ s : Finset ι,
        Tendsto (fun n ↦ ∑ k ∈ s, P.real {ω : Ω | δ / (2 * c_lip * m) ≤ |C n k ω - a_lim k|})
          atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' has ih =>
        simp_rw [Finset.sum_insert has]
        simpa only [add_zero] using (hterm_tend a (Finset.mem_univ a)).add ih
    exact hsum_ind Finset.univ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_tend
  exact (measureReal_mono (hsub_event n) (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le _ _)

/-- Explicit-bandwidth consistency of `basisVotingModeEst`: under `SatisfiesPluralityRule`, a
compactly supported Lipschitz unimodal kernel on `[-R, R]`, and pairwise distinct-ratio separation
`Δ > 0` on `S_{X,d}`, any bandwidth `0 < bandwidth ≤ h₀` with `h₀ < Δ / (2 * R)` yields exact
population mode `β` and consistency `basisVotingModeEst → β` in probability for any consistent
candidate family `C`. -/
theorem tendstoInMeasure_basisVotingModeEst_of_pairwise_gap {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {d : ℕ}
    (hpl : SatisfiesPluralityRule μ h X U d) (β : ℝ)
    {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {R : ℝ} (hR : 0 < R) (hsupp : Function.support K ⊆ Set.Icc (-R) R)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hsep : ∀ k₁ k₂ : exposureSupportIndices μ h X d,
      confounderExposureRatio μ h X U k₁.1 ≠ confounderExposureRatio μ h X U k₂.1 →
        Δ ≤ |confounderExposureRatio μ h X U k₁.1 - confounderExposureRatio μ h X U k₂.1|)
    {h₀ : ℝ} (hh₀ : h₀ < Δ / (2 * R)) {bandwidth : ℝ} (hb_pos : 0 < bandwidth)
    (hb_le : bandwidth ≤ h₀) :
    kdeMode (fun k : exposureSupportIndices μ h X d ↦
        β + confounderExposureRatio μ h X U k.1) K bandwidth = β ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P]
        (C : ∀ _n : ℕ, exposureSupportIndices μ h X d → Ω → ℝ),
        (∀ k : exposureSupportIndices μ h X d,
          TendstoInMeasure P (fun n ω ↦ C n k ω) atTop
            (fun _ ↦ β + confounderExposureRatio μ h X U k.1)) →
        TendstoInMeasure P (basisVotingModeEst μ h X d C K bandwidth) atTop (fun _ ↦ β) := by
  have hmode := unique_mode_add_confounderExposureRatio hpl β
  have hsep_shift : ∀ k₁ k₂ : exposureSupportIndices μ h X d,
      β + confounderExposureRatio μ h X U k₁.1 ≠ β + confounderExposureRatio μ h X U k₂.1 →
        Δ ≤ |(β + confounderExposureRatio μ h X U k₁.1) -
          (β + confounderExposureRatio μ h X U k₂.1)| := fun k₁ k₂ hne ↦ by
    have hne' : confounderExposureRatio μ h X U k₁.1 ≠ confounderExposureRatio μ h X U k₂.1 :=
      fun heq ↦ hne (by rw [heq])
    simpa [add_sub_add_left_eq_sub] using hsep k₁ k₂ hne'
  have hsep_max := isWellSeparatedMaximizer_kernelDensity_of_support_subset hmode hK_lip.continuous
    hK_nonneg hK_unimodal hR hsupp hΔ hsep_shift hh₀ hb_pos hb_le
  have hkde := (kdeMode_eq_of_support_subset hmode hK_lip.continuous hK_nonneg hK_unimodal hR
    hsupp hΔ hsep_shift hh₀ hb_pos hb_le).2
  exact ⟨hkde, fun P _ C hC ↦ tendstoInMeasure_basisVotingModeEst_of_wellSeparated hpl β hK_lip
    hK_nonneg hK_unimodal hsupp hb_pos hsep_max P C hC⟩

/-- Ensemble mode estimator consistency under `SatisfiesPluralityRule`: for any compactly supported
Lipschitz unimodal kernel `K` on `[-R, R]` (`R > 0`), there exists a bandwidth threshold `h₀ > 0`
such that for every `0 < bandwidth ≤ h₀`, the population limit family `k ↦ β + r_{k,d}` has exact
KDE mode `β`, and for any probability space `(Ω, P)` and candidate family `C` with
`C n k → β + r_{k,d}` in `P`-probability for each `k ∈ S_{X,d}`, the basis-voting mode estimator
`basisVotingModeEst μ h X d C K bandwidth` converges in `P`-probability to `β`. -/
theorem exists_bandwidth_tendstoInMeasure_basisVotingModeEst {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {d : ℕ}
    (hpl : SatisfiesPluralityRule μ h X U d) (β : ℝ)
    {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {R : ℝ} (hR : 0 < R) (hsupp : Function.support K ⊆ Set.Icc (-R) R) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      kdeMode (fun k : exposureSupportIndices μ h X d ↦
          β + confounderExposureRatio μ h X U k.1) K bandwidth = β ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (C : ∀ _n : ℕ, exposureSupportIndices μ h X d → Ω → ℝ),
          (∀ k : exposureSupportIndices μ h X d,
            TendstoInMeasure P (fun n ω ↦ C n k ω) atTop
              (fun _ ↦ β + confounderExposureRatio μ h X U k.1)) →
          TendstoInMeasure P (basisVotingModeEst μ h X d C K bandwidth) atTop (fun _ ↦ β) := by
  obtain ⟨Δ, hΔ_pos, hsep⟩ :=
    exists_pairwise_gap (fun k : exposureSupportIndices μ h X d ↦
      confounderExposureRatio μ h X U k.1)
  have hh₀_pos : 0 < Δ / (4 * R) := by positivity
  have hh₀_lt : Δ / (4 * R) < Δ / (2 * R) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨Δ / (4 * R), hh₀_pos, fun bandwidth hb_pos hb_le ↦ ?_⟩
  refine ⟨(tendstoInMeasure_basisVotingModeEst_of_pairwise_gap (Ω := PUnit.{1}) hpl β hK_lip
    hK_nonneg hK_unimodal hR hsupp hΔ_pos hsep hh₀_lt hb_pos hb_le).1, fun {Ω} _ P _ C hC ↦ ?_⟩
  exact (tendstoInMeasure_basisVotingModeEst_of_pairwise_gap hpl β hK_lip hK_nonneg hK_unimodal hR
    hsupp hΔ_pos hsep hh₀_lt hb_pos hb_le).2 P C hC

end ModeConsistency

end Papers.arxiv_2510_22464
