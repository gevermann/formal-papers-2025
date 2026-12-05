/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791 (2025-05-26), https://arxiv.org/abs/2505.19791. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import Papers.arxiv_2505_19791.KineticRegularity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Kinetic Concentration and Lemma 5 Errata Counterexamples (Section 6.3)

Formalizes Lemma 5 from Section 6.3 of `arXiv:2505.19791`,
together with two genuine counterexamples demonstrating why Lemma 5's statement requires both
compactness (or positive separation) and pairwise distance `< 1`:

* `not_exists_tendsto_min_measure_gt_of_compact_disjoint`: non-concentration on compact disjoint
  `A, B` with `∀ x ∈ A, ∀ y ∈ B, ‖x - y‖ < 1`.
* `not_exists_tendsto_min_measure_gt_of_compact_ball_half`: corollary for `A, B ⊆ ball x₀ (1 / 2)`.
* `exists_finset_sum_dirac_of_kineticDissipation_eq_zero`: finite Dirac-sum representation of any
  compactly supported measure with `kineticDissipation ψ μ = 0` for strictly unit-supported
  Type II `ψ`.
* `lemma5_counterexample_noncompact`, `lemma5_counterexample_radius_one`: genuine `d = 1`
  counterexamples violating Lemma 5 when compactness or `< 1` separation is omitted.

## Source correspondence

* Section 6.3.

## Formalization Notes

* Lemma 5 asserts non-concentration on *any* two disjoint sets
  `A, B ⊂ B(0, 1)`. Both compactness (or positive separation) and `‖x - y‖ < 1` on `A × B`
  (e.g., `A, B ⊆ B(x₀, 1 / 2)`) are necessary, as witnessed by `lemma5_counterexample_noncompact`
  and `lemma5_counterexample_radius_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_19791

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ProbEuc (d : ℕ) := ProbabilityMeasure (Euc d)
private abbrev W1Euc (d : ℕ) := TauCeti.WassersteinSpace 1 (Euc d)

section Lemma5ConcentrationAndErrata

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι)
    (ν : ι → Measure (Euc d)) (S : Set (Euc d)) :
    (∑ i ∈ s, ν i) S = ∑ i ∈ s, ν i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- **Lemma 5 (`\label{lemma: Concentration}`, part 1)**: when `N_∞ < ∞` and `ψ` is strictly
unit-supported Type II, there is no sequence `t_n → ∞` along which two disjoint compact sets
`A, B` with `‖x - y‖ < 1` for all `x ∈ A, y ∈ B` both carry mass `> ε`. -/
theorem not_exists_tendsto_min_measure_gt_of_compact_disjoint
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsStrictlyUnitSupportedCommWeight ψ Lψ)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0))
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A) (hB : IsCompact B)
    (hdisj : Disjoint A B) (hlt : ∀ x ∈ A, ∀ y ∈ B, ‖x - y‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      ∀ n : ℕ, ε < min (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))).real A)
        (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))).real B) := by
  rintro ⟨t, ht_top, hmin⟩
  have hA_ne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hmin
    have h0 := hmin 0
    simp at h0
    linarith
  have hB_ne : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hmin
    have h0 := hmin 0
    simp at h0
    linarith
  let K (p : Euc d × Euc d) : ℝ := ψ ‖p.1 - p.2‖ * ‖p.1 - p.2‖ ^ 2
  have hK_cont : Continuous K :=
    (hψ.isTypeII.isLipschitz.continuousOn.comp_continuous
      (continuous_fst.sub continuous_snd).norm fun _ ↦ norm_nonneg _).mul
      ((continuous_fst.sub continuous_snd).norm.pow 2)
  have hK_nn (p : Euc d × Euc d) : 0 ≤ K p :=
    mul_nonneg (hψ.isTypeII.isLipschitz.nonneg _ (norm_nonneg _)) (sq_nonneg _)
  obtain ⟨p₀, hp₀, hp₀_min⟩ :=
    (hA.prod hB).exists_isMinOn (hA_ne.prod hB_ne) hK_cont.continuousOn
  have hp₀_pos : 0 < K p₀ := by
    have hne : p₀.1 ≠ p₀.2 := fun heq ↦ Set.disjoint_left.1 hdisj hp₀.1 (heq ▸ hp₀.2)
    have hnorm_pos : 0 < ‖p₀.1 - p₀.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    exact mul_pos (hψ.pos_on ⟨hnorm_pos.le, hlt p₀.1 hp₀.1 p₀.2 hp₀.2⟩) (sq_pos_of_pos hnorm_pos)
  have hD_lim : Tendsto (fun n ↦ kineticDissipation ψ ((f (t n) : ProbEuc d) : Measure (Euc d)))
      atTop (𝓝 0) :=
    (tendsto_kineticDissipation_zero_of_bddAbove hf hN hψ.isTypeII.isLipschitz
      (fun _ hr ↦ hψ.isTypeII.le hr) hX_meas hRin hXB hf₀ hX_bd hbdd).comp ht_top
  obtain ⟨n, hn⟩ := (hD_lim.eventually (gt_mem_nhds (mul_pos hp₀_pos (sq_pos_of_pos hε)))).exists
  let μ := ((f (t n) : ProbEuc d) : Measure (Euc d))
  have hD_int : Integrable K (μ.prod μ) := by
    have hψM0 : 0 ≤ ψ 0 + Lψ := by
      linarith [hψ.isTypeII.isLipschitz.nonneg 0 le_rfl, hψ.isTypeII.isLipschitz.lipConst_nonneg]
    refine (integrable_const ((ψ 0 + Lψ) * 1 ^ 2)).mono' hK_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hK_nn p)]
    rcases lt_or_ge ‖p.1 - p.2‖ 1 with hlt1 | hge1
    · exact mul_le_mul (hψ.isTypeII.le (norm_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg _) hlt1.le 2) (sq_nonneg _) hψM0
    · simp only [K, hψ.isTypeII.eq_zero_of_one_le hge1, zero_mul]; positivity
  have hD_ge : K p₀ * ε ^ 2 < kineticDissipation ψ μ := by
    have hAm : MeasurableSet A := hA.isClosed.measurableSet
    have hBm : MeasurableSet B := hB.isClosed.measurableSet
    have hset : IntegrableOn K (A ×ˢ B) (μ.prod μ) := hD_int.integrableOn
    have hconst : IntegrableOn (fun _ : Euc d × Euc d ↦ K p₀) (A ×ˢ B) (μ.prod μ) :=
      integrableOn_const (hs := measure_ne_top (μ.prod μ) _)
    have h1 : K p₀ * (μ.real A * μ.real B) = ∫ _ in A ×ˢ B, K p₀ ∂(μ.prod μ) := by
      rw [setIntegral_const]
      simp_rw [Measure.real_def]
      rw [Measure.prod_prod, ENNReal.toReal_mul, smul_eq_mul, mul_comm]
    have h2 : ∫ _ in A ×ˢ B, K p₀ ∂(μ.prod μ) ≤ ∫ p in A ×ˢ B, K p ∂(μ.prod μ) :=
      setIntegral_mono_on hconst hset (hAm.prod hBm) fun p hp ↦ hp₀_min hp
    have h3 : ∫ p in A ×ˢ B, K p ∂(μ.prod μ) ≤ ∫ p, K p ∂(μ.prod μ) :=
      setIntegral_le_integral hD_int (ae_of_all _ hK_nn)
    have h4 : ∫ p, K p ∂(μ.prod μ) = kineticDissipation ψ μ := by
      rw [kineticDissipation_def, integral_prod K hD_int]
    have hmin_n := hmin n
    have hA_gt : ε < μ.real A := lt_of_lt_of_le hmin_n (min_le_left _ _)
    have hB_gt : ε < μ.real B := lt_of_lt_of_le hmin_n (min_le_right _ _)
    have hsq_lt : ε ^ 2 < μ.real A * μ.real B := by
      rw [sq]
      exact mul_lt_mul hA_gt hB_gt.le hε measureReal_nonneg
    have hmul_lt : K p₀ * ε ^ 2 < K p₀ * (μ.real A * μ.real B) :=
      mul_lt_mul_of_pos_left hsq_lt hp₀_pos
    linarith
  linarith

/-- Corollary of Lemma 5: non-concentration holds for any two disjoint compact sets
`A, B ⊆ Metric.ball x₀ (1 / 2)` (since `‖x - y‖ < 1` for all `x ∈ A, y ∈ B`). -/
theorem not_exists_tendsto_min_measure_gt_of_compact_ball_half
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsStrictlyUnitSupportedCommWeight ψ Lψ)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0))
    {x₀ : EuclideanSpace ℝ (Fin d)} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hB : IsCompact B) (hdisj : Disjoint A B)
    (hA_sub : A ⊆ Metric.ball x₀ (1 / 2)) (hB_sub : B ⊆ Metric.ball x₀ (1 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      ∀ n : ℕ, ε < min (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))).real A)
        (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))).real B) :=
  not_exists_tendsto_min_measure_gt_of_compact_disjoint hf hN hψ hX_meas hRin hXB hf₀ hX_bd hbdd
    hA hB hdisj (fun x hx y hy ↦ by
      have hx' : dist x x₀ < 1 / 2 := hA_sub hx
      have hy' : dist y x₀ < 1 / 2 := hB_sub hy
      rw [← dist_eq_norm]
      linarith [dist_triangle_right x y x₀]) hε

/-- **Lemma 5 (`\label{lemma: Concentration}`, part 2)**: any compactly supported probability
measure `μ` with zero kinetic dissipation (`D(μ) = 0`) for a strictly unit-supported Type II weight
is a finite convex combination of pairwise `≥ 1`-separated Dirac masses. -/
theorem exists_finset_sum_dirac_of_kineticDissipation_eq_zero
    (hψ : IsStrictlyUnitSupportedCommWeight ψ Lψ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {R : ℝ} (hsupp : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hD0 : kineticDissipation ψ μ = 0) :
    ∃ (J : ℕ) (a : Fin J → ℝ) (x : Fin J → EuclideanSpace ℝ (Fin d)),
      1 ≤ J ∧ (∀ i, 0 < a i) ∧ (∑ i, a i = 1) ∧ Pairwise (fun i j ↦ 1 ≤ ‖x i - x j‖) ∧
      μ = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i) ∧
      kineticMomentOne μ = ∑ i, a i • x i := by
  have hsub_ball : μ.support ⊆ Metric.closedBall (0 : Euc d) R :=
    Measure.support_subset_of_isClosed Metric.isClosed_closedBall (ae_iff.2 hsupp)
  have h_cpt : IsCompact μ.support :=
    (isCompact_closedBall (0 : Euc d) R).of_isClosed_subset Measure.isClosed_support hsub_ball
  have h_ne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  let K (p : Euc d × Euc d) : ℝ := ψ ‖p.1 - p.2‖ * ‖p.1 - p.2‖ ^ 2
  have hK_cont : Continuous K :=
    (hψ.isTypeII.isLipschitz.continuousOn.comp_continuous
      (continuous_fst.sub continuous_snd).norm fun _ ↦ norm_nonneg _).mul
      ((continuous_fst.sub continuous_snd).norm.pow 2)
  have hK_nn (p : Euc d × Euc d) : 0 ≤ K p :=
    mul_nonneg (hψ.isTypeII.isLipschitz.nonneg _ (norm_nonneg _)) (sq_nonneg _)
  have hD_int : Integrable K (μ.prod μ) := by
    have hψM0 : 0 ≤ ψ 0 + Lψ := by
      linarith [hψ.isTypeII.isLipschitz.nonneg 0 le_rfl, hψ.isTypeII.isLipschitz.lipConst_nonneg]
    refine (integrable_const ((ψ 0 + Lψ) * 1 ^ 2)).mono' hK_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hK_nn p)]
    rcases lt_or_ge ‖p.1 - p.2‖ 1 with hlt1 | hge1
    · exact mul_le_mul (hψ.isTypeII.le (norm_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg _) hlt1.le 2) (sq_nonneg _) hψM0
    · simp only [K, hψ.isTypeII.eq_zero_of_one_le hge1, zero_mul]; positivity
  have h_sep : ∀ x ∈ μ.support, ∀ y ∈ μ.support, x ≠ y → 1 ≤ ‖x - y‖ := by
    intro x hx y hy hne
    by_contra hlt
    push Not at hlt
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hK_pos : 0 < K (x, y) :=
      mul_pos (hψ.pos_on ⟨hnorm_pos.le, hlt⟩) (sq_pos_of_pos hnorm_pos)
    have hnhds : K ⁻¹' Ioi (K (x, y) / 2) ∈ 𝓝 (x, y) :=
      hK_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hK_pos))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨U, hU, V, hV, hUV⟩
    obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.1 hU
    obtain ⟨V₀, hV₀_sub, hV₀_open, hyV₀⟩ := mem_nhds_iff.1 hV
    have hμU : 0 < μ U₀ := (Measure.mem_support_iff_forall x).1 hx U₀ (hU₀_open.mem_nhds hxU₀)
    have hμV : 0 < μ V₀ := (Measure.mem_support_iff_forall y).1 hy V₀ (hV₀_open.mem_nhds hyV₀)
    have hprod_pos : 0 < (μ.prod μ).real (U₀ ×ˢ V₀) := by
      rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
      exact mul_pos (ENNReal.toReal_pos hμU.ne' (measure_ne_top μ U₀))
        (ENNReal.toReal_pos hμV.ne' (measure_ne_top μ V₀))
    have h_low : K (x, y) / 2 * (μ.prod μ).real (U₀ ×ˢ V₀) ≤ ∫ p, K p ∂(μ.prod μ) := by
      have hconst : IntegrableOn (fun _ : Euc d × Euc d ↦ K (x, y) / 2) (U₀ ×ˢ V₀) (μ.prod μ) :=
        integrableOn_const (hs := measure_ne_top (μ.prod μ) _)
      have h1 : K (x, y) / 2 * (μ.prod μ).real (U₀ ×ˢ V₀) =
          ∫ _ in U₀ ×ˢ V₀, K (x, y) / 2 ∂(μ.prod μ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h2 : ∫ _ in U₀ ×ˢ V₀, K (x, y) / 2 ∂(μ.prod μ) ≤
          ∫ p in U₀ ×ˢ V₀, K p ∂(μ.prod μ) :=
        setIntegral_mono_on hconst hD_int.integrableOn
          (hU₀_open.measurableSet.prod hV₀_open.measurableSet) fun p hp ↦
            (hUV ⟨hU₀_sub hp.1, hV₀_sub hp.2⟩).le
      have h3 : ∫ p in U₀ ×ˢ V₀, K p ∂(μ.prod μ) ≤ ∫ p, K p ∂(μ.prod μ) :=
        setIntegral_le_integral hD_int (ae_of_all _ hK_nn)
      exact h1.trans_le (h2.trans h3)
    have hD_eq : ∫ p, K p ∂(μ.prod μ) = kineticDissipation ψ μ := by
      rw [kineticDissipation_def, integral_prod K hD_int]
    linarith [mul_pos (half_pos hK_pos) hprod_pos]
  have : CompactSpace μ.support := isCompact_iff_compactSpace.1 h_cpt
  have : DiscreteTopology μ.support := discreteTopology_iff_isOpen_singleton.2 fun x ↦ by
    have heq : ({x} : Set μ.support) = Subtype.val ⁻¹' Metric.ball x.1 1 := by
      ext y
      simp only [mem_singleton_iff, mem_preimage, Metric.mem_ball, dist_eq_norm]
      refine ⟨fun hy ↦ by subst hy; simp, fun hy ↦ by_contra fun hne ↦ ?_⟩
      have := h_sep y.1 y.2 x.1 x.2 (fun h ↦ hne (Subtype.ext h))
      linarith
    rw [heq]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  have h_fin_supp : μ.support.Finite := finite_of_compact_of_discrete
  let F : Finset (Euc d) := h_fin_supp.toFinset
  have hF_ne : F.Nonempty := let ⟨z, hz⟩ := h_ne; ⟨z, h_fin_supp.mem_toFinset.2 hz⟩
  have hF_compl : μ (F : Set (Euc d))ᶜ = 0 := by
    simp [F, h_fin_supp.coe_toFinset]
  have hμ_eq : μ = ∑ z ∈ F, μ {z} • Measure.dirac z := by
    refine Measure.ext fun S hS ↦ ?_
    have hsplit : S = (⋃ z ∈ F, S ∩ {z}) ∪ (S ∩ (F : Set (Euc d))ᶜ) := by
      ext y
      simp only [mem_union, mem_iUnion, mem_inter_iff, mem_singleton_iff, mem_compl_iff,
        Finset.mem_coe]
      by_cases hyF : y ∈ F <;> simp [hyF]
    have hdisj : Disjoint (⋃ z ∈ F, S ∩ {z}) (S ∩ (F : Set (Euc d))ᶜ) :=
      Set.disjoint_left.2 fun y hy hy2 ↦ by
        simp only [mem_iUnion, mem_inter_iff, mem_singleton_iff] at hy
        rcases hy with ⟨z, hzF, _, rfl⟩
        exact hy2.2 hzF
    have hμ_null : μ (S ∩ (F : Set (Euc d))ᶜ) = 0 :=
      measure_mono_null inter_subset_right hF_compl
    have hbi : (F : Set (Euc d)).PairwiseDisjoint (fun z ↦ S ∩ {z}) :=
      fun z₁ _ z₂ _ hne ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    rw [measure_finset_sum_apply]
    conv_lhs => rw [hsplit]
    rw [measure_union hdisj (hS.inter (F.measurableSet.compl)), hμ_null, add_zero,
      measure_biUnion_finset hbi (fun z _ ↦ hS.inter (measurableSet_singleton z))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : z ∈ S
    · have hinter : S ∩ {z} = {z} := inter_eq_right.2 (singleton_subset_iff.2 hz)
      simp [Measure.dirac_apply' _ hS, hz]
    · have hinter : S ∩ {z} = ∅ := inter_singleton_eq_empty.2 hz
      simp [hinter, Measure.dirac_apply' _ hS, hz]
  let e : Fin F.card ≃ F := F.equivFin.symm
  let x : Fin F.card → Euc d := fun i ↦ (e i).1
  let a : Fin F.card → ℝ := fun i ↦ (μ {x i}).toReal
  have ha_pos (i : Fin F.card) : 0 < a i := by
    have hxi : x i ∈ μ.support := h_fin_supp.mem_toFinset.1 (e i).2
    have heq_ball : {x i} = μ.support ∩ Metric.ball (x i) 1 := by
      ext y
      simp only [mem_singleton_iff, mem_inter_iff, Metric.mem_ball, dist_eq_norm]
      refine ⟨fun hy ↦ ⟨hy ▸ hxi, by simp [hy]⟩, fun ⟨hy, hlt⟩ ↦ by_contra fun hne ↦ ?_⟩
      linarith [h_sep y hy (x i) hxi hne]
    have hpos_m : 0 < μ {x i} := by
      have hb : 0 < μ (Metric.ball (x i) 1) :=
        (Measure.mem_support_iff_forall (x i)).1 hxi _ (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self zero_lt_one))
      have hm_eq : μ (μ.support ∩ Metric.ball (x i) 1) = μ (Metric.ball (x i) 1) := by
        have hu : Metric.ball (x i) 1 = (μ.support ∩ Metric.ball (x i) 1) ∪
            (μ.supportᶜ ∩ Metric.ball (x i) 1) := by
          ext y; by_cases hy : y ∈ μ.support <;> simp [hy]
        conv_rhs => rw [hu]
        have hdis : Disjoint (μ.support ∩ Metric.ball (x i) 1) (μ.supportᶜ ∩ Metric.ball (x i) 1) :=
          Set.disjoint_left.2 fun _ h1 h2 ↦ h2.1 h1.1
        rw [measure_union hdis (Measure.isClosed_support.isOpen_compl.measurableSet.inter
          measurableSet_ball), measure_mono_null inter_subset_left
          (Measure.measure_compl_support (μ := μ)), add_zero]
      rwa [heq_ball, hm_eq]
    exact ENNReal.toReal_pos hpos_m.ne' (measure_ne_top μ _)
  have ha_ofReal (i : Fin F.card) : ENNReal.ofReal (a i) = μ {x i} :=
    ENNReal.ofReal_toReal (measure_ne_top μ _)
  have hμ_fin : μ = ∑ i : Fin F.card, ENNReal.ofReal (a i) • Measure.dirac (x i) := by
    rw [hμ_eq]
    simp_rw [ha_ofReal]
    exact (Finset.sum_coe_sort F fun z ↦ μ {z} • Measure.dirac z).symm.trans
      ((Equiv.sum_comp e fun z ↦ μ {z.1} • Measure.dirac z.1).symm)
  have ha_sum : ∑ i : Fin F.card, a i = 1 := by
    have hone_int (i : Fin F.card) :
        Integrable (fun _ : Euc d ↦ (1 : ℝ)) (ENNReal.ofReal (a i) • Measure.dirac (x i)) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have h1 := congrArg (fun m : Measure (Euc d) ↦ ∫ _ : Euc d, (1 : ℝ) ∂m) hμ_fin
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_finsetSum_measure (fun i _ ↦ hone_int i)] at h1
    have hsum : (∑ i : Fin F.card, ∫ _ : Euc d, (1 : ℝ)
        ∂(ENNReal.ofReal (a i) • Measure.dirac (x i))) = ∑ i : Fin F.card, a i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha_pos i).le,
          smul_eq_mul, mul_one]
    exact hsum ▸ h1.symm
  have hm1_eq : kineticMomentOne μ = ∑ i : Fin F.card, a i • x i := by
    rw [kineticMomentOne_def, hμ_fin]
    have hid_int (i : Fin F.card) :
        Integrable (fun z : Euc d ↦ z) (ENNReal.ofReal (a i) • Measure.dirac (x i)) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure (fun i _ ↦ hid_int i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha_pos i).le]
  refine ⟨F.card, a, x, hF_ne.card_pos, ha_pos, ha_sum, fun i j hij ↦ ?_, hμ_fin, hm1_eq⟩
  exact h_sep (x i) (h_fin_supp.mem_toFinset.1 (e i).2) (x j) (h_fin_supp.mem_toFinset.1 (e j).2)
    fun heq ↦ hij (e.injective (Subtype.ext heq))

private noncomputable def pt1 (a : ℝ) : Euc 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a)

private lemma pt1_apply (a : ℝ) : pt1 a 0 = a := rfl

private lemma norm_pt1 (a : ℝ) : ‖pt1 a‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [pt1, Real.sqrt_sq_eq_abs]

private lemma norm_pt1_sub (a b : ℝ) : ‖pt1 a - pt1 b‖ = |a - b| := by
  rw [EuclideanSpace.norm_eq]
  simp [pt1, Real.sqrt_sq_eq_abs]

private lemma pt1_eq_smul (a : ℝ) : pt1 a = a • pt1 1 := by
  ext i; fin_cases i; simp [pt1]

private lemma hasDerivAt_pt1 {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ pt1 (g s)) (pt1 g') t := by
  simpa only [← pt1_eq_smul] using hg.smul_const (pt1 1)

private lemma continuous_pt1 {g : ℝ → ℝ} (hg : Continuous g) : Continuous (fun s ↦ pt1 (g s)) := by
  have hc : Continuous (fun s ↦ g s • pt1 1) := hg.smul continuous_const
  simpa only [← pt1_eq_smul] using hc

private lemma wasserstein_dist_lt_of_integral_sub_le {μ ν : W1Euc 1} {c ε : ℝ}
    (h_sup : ∀ φ : Euc 1 → ℝ, LipschitzWith 1 φ →
      ∫ x, φ x ∂((μ : ProbEuc 1) : Measure (Euc 1)) -
        ∫ x, φ x ∂((ν : ProbEuc 1) : Measure (Euc 1)) ≤ c)
    (hc0 : 0 ≤ c) (hcε : c < ε) : dist μ ν < ε := by
  have hed : TauCeti.wassersteinEDist 1 ((μ : ProbEuc 1) : Measure (Euc 1))
      ((ν : ProbEuc 1) : Measure (Euc 1)) ≤ ENNReal.ofReal c := by
    rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero
      μ.hasFiniteMoment ν.hasFiniteMoment (0 : Euc 1)]
    exact iSup₂_le fun φ hφ ↦ iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (h_sup φ hφ)
  rw [TauCeti.WassersteinSpace.dist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_lt
    ((ENNReal.toReal_ofReal hc0).symm ▸ hcε)

/-- **Erratum counterexample #3 (non-compact open sets in Lemma 5 `\label{lemma: Concentration}`)**:
in `d = 1`, with `b ≡ 0`, `N ≡ 1`, `X ≡ 0`, `ψ r = max (1 - r) 0`, and the exact symmetric
two-Dirac kinetic solution `f_t = (1/2) δ_{-r(t)} + (1/2) δ_{r(t)}` (`r(t) = (2 + 6 e^t)⁻¹`),
the open disjoint sets `A = {x | x 0 ∈ (-1/2, 0)}` and `B = {x | x 0 ∈ (0, 1/2)}` satisfy
`A, B ⊆ B(0, 1/2)` and `m_n(A) = m_n(B) = 1/2 > 1/4` along `t_n = n → ∞`. -/
theorem lemma5_counterexample_noncompact :
    ∃ (b : ℝ → ℝ → ℝ) (N ψ : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1))
      (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)))
      (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)))
      (A B : Set (EuclideanSpace ℝ (Fin 1))),
      HasPopulationGrowth b N ∧ BddAbove (N '' Ici 0) ∧
      IsStrictlyUnitSupportedCommWeight ψ 1 ∧
      ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ = 0 ∧
      (∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ 0) ∧
      (∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) ∧
      IsOpen A ∧ IsOpen B ∧ MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
      A ⊆ Metric.ball 0 (1 / 2) ∧ B ⊆ Metric.ball 0 (1 / 2) ∧
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ n : ℕ, (1 / 4 : ℝ) < min (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))).real A)
          (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))).real B) := by
  let b : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let N : ℝ → ℝ := fun _ ↦ 1
  let ψ : ℝ → ℝ := fun r ↦ max (1 - r) 0
  let X : ℝ → ℝ → Euc 1 := fun _ _ ↦ 0
  let r (t : ℝ) : ℝ := (2 + 6 * Real.exp t)⁻¹
  have hr_pos (t : ℝ) : 0 < r t := inv_pos.2 (by positivity)
  have hr_lt (t : ℝ) (ht : 0 ≤ t) : r t < 1 / 2 := by
    have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    rw [show r t = (2 + 6 * Real.exp t)⁻¹ from rfl, one_div,
      inv_lt_inv₀ (by positivity) two_pos]
    linarith
  have hr_2lt (t : ℝ) (ht : 0 ≤ t) : 2 * r t < 1 := by linarith [hr_lt t ht]
  have hr_deriv (t : ℝ) : HasDerivAt r (-r t * (1 - 2 * r t)) t := by
    have hden : 2 + 6 * Real.exp t ≠ 0 := by positivity
    have hd : HasDerivAt (fun u ↦ (2 + 6 * Real.exp u)⁻¹)
        (-(6 * Real.exp t) / (2 + 6 * Real.exp t) ^ 2) t :=
      ((((Real.hasDerivAt_exp t).const_mul 6).const_add 2).inv hden).congr_deriv (by ring)
    refine hd.congr_deriv ?_
    dsimp only [r]
    field_simp [hden]
    ring
  let μ (t : ℝ) : Measure (Euc 1) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (pt1 (-r t)) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (pt1 (r t))
  have hμ_prob (t : ℝ) : IsProbabilityMeasure (μ t) := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hμ_supp (t : ℝ) (ht : 0 ≤ t) : μ t (Metric.closedBall (0 : Euc 1) 1)ᶜ = 0 := by
    have h1 : pt1 (-r t) ∈ Metric.closedBall (0 : Euc 1) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_pt1, abs_neg, abs_of_pos (hr_pos t)]
      exact (hr_lt t ht).le.trans (by norm_num)
    have h2 : pt1 (r t) ∈ Metric.closedBall (0 : Euc 1) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_pt1, abs_of_pos (hr_pos t)]
      exact (hr_lt t ht).le.trans (by norm_num)
    simp [μ, Measure.dirac_apply' _ measurableSet_closedBall.compl, h1, h2]
  have hμ_fin (t : ℝ) : TauCeti.HasFiniteMoment 1 (μ t) := by
    have hr_abs : |r t| = r t := abs_of_pos (hr_pos t)
    have hb : μ t (Metric.closedBall (0 : Euc 1) (r t))ᶜ = 0 := by
      have h1 : pt1 (-r t) ∈ Metric.closedBall (0 : Euc 1) (r t) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_pt1, abs_neg, hr_abs]
      have h2 : pt1 (r t) ∈ Metric.closedBall (0 : Euc 1) (r t) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_pt1, hr_abs]
      simp [μ, Measure.dirac_apply' _ measurableSet_closedBall.compl, h1, h2]
    exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc 1) Metric.isBounded_closedBall
      (ae_iff.2 hb)
  let f (t : ℝ) : W1Euc 1 := TauCeti.WassersteinSpace.mk ⟨μ t, hμ_prob t⟩ (hμ_fin t)
  have hf_coe (t : ℝ) : ((f t : ProbEuc 1) : Measure (Euc 1)) = μ t :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hN : HasPopulationGrowth b N := (hasPopulationGrowth_iff _ _).2
    ⟨zero_lt_one, continuousOn_const, fun _ _ _ _ ↦ le_rfl,
      fun t _ ↦ (hasDerivWithinAt_const t (Ici 0) (1 : ℝ)).congr_deriv (by simp [b, N])⟩
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    have hr_c : Continuous r :=
      (continuous_const.add (continuous_const.mul Real.continuous_exp)).inv₀ fun s ↦ by
        change (2 : ℝ) + 6 * Real.exp s ≠ 0
        have := Real.exp_pos s
        linarith
    obtain ⟨δ, hδ, hδr⟩ := Metric.continuous_iff.1 hr_c t₀ ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have h_sup_le (φ : Euc 1 → ℝ) (hφ : LipschitzWith 1 φ) :
        ∫ x, φ x ∂((f t : ProbEuc 1) : Measure (Euc 1)) -
          ∫ x, φ x ∂((f t₀ : ProbEuc 1) : Measure (Euc 1)) ≤ |r t - r t₀| := by
      rw [hf_coe t, hf_coe t₀]
      have hint_pair (s : ℝ) :
          ∫ x, φ x ∂μ s = (2⁻¹ : ℝ) * (φ (pt1 (-r s)) + φ (pt1 (r s))) := by
        have hi1 : Integrable φ ((2⁻¹ : ℝ≥0∞) • Measure.dirac (pt1 (-r s))) :=
          (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
        have hi2 : Integrable φ ((2⁻¹ : ℝ≥0∞) • Measure.dirac (pt1 (r s))) :=
          (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
        rw [show μ s = _ from rfl, integral_add_measure hi1 hi2, integral_smul_measure,
          integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat]
        ring
      rw [hint_pair t, hint_pair t₀]
      have hd_neg : |φ (pt1 (-r t)) - φ (pt1 (-r t₀))| ≤ |r t - r t₀| := by
        have h1 : dist (φ (pt1 (-r t))) (φ (pt1 (-r t₀))) ≤
            dist (pt1 (-r t)) (pt1 (-r t₀)) := by
          simpa using hφ.dist_le_mul (pt1 (-r t)) (pt1 (-r t₀))
        have h2 : dist (pt1 (-r t)) (pt1 (-r t₀)) = |r t - r t₀| := by
          rw [dist_eq_norm, norm_pt1_sub, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg,
            abs_sub_comm]
        rwa [Real.dist_eq, h2] at h1
      have hd_pos : |φ (pt1 (r t)) - φ (pt1 (r t₀))| ≤ |r t - r t₀| := by
        have h1 : dist (φ (pt1 (r t))) (φ (pt1 (r t₀))) ≤ dist (pt1 (r t)) (pt1 (r t₀)) := by
          simpa using hφ.dist_le_mul (pt1 (r t)) (pt1 (r t₀))
        have h2 : dist (pt1 (r t)) (pt1 (r t₀)) = |r t - r t₀| := by
          rw [dist_eq_norm, norm_pt1_sub]
        rwa [Real.dist_eq, h2] at h1
      calc (2⁻¹ : ℝ) * (φ (pt1 (-r t)) + φ (pt1 (r t))) -
            (2⁻¹ : ℝ) * (φ (pt1 (-r t₀)) + φ (pt1 (r t₀)))
          = 2⁻¹ * ((φ (pt1 (-r t)) - φ (pt1 (-r t₀))) +
              (φ (pt1 (r t)) - φ (pt1 (r t₀)))) := by ring
        _ ≤ 2⁻¹ * (|φ (pt1 (-r t)) - φ (pt1 (-r t₀))| +
              |φ (pt1 (r t)) - φ (pt1 (r t₀))|) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_add_le _ _)) (by positivity)
        _ ≤ 2⁻¹ * (|r t - r t₀| + |r t - r t₀|) := by gcongr
        _ = |r t - r t₀| := by ring
    exact wasserstein_dist_lt_of_integral_sub_le h_sup_le (abs_nonneg _)
      (by simpa [Real.dist_eq] using hδr t ht)
  have hV_val (t : ℝ) (ht : 0 ≤ t) :
      kineticVelocity ψ (μ t) (pt1 (-r t)) = pt1 (-(-r t * (1 - 2 * r t))) ∧
      kineticVelocity ψ (μ t) (pt1 (r t)) = pt1 (-r t * (1 - 2 * r t)) := by
    have hhi (y : Euc 1) : Integrable (fun z : Euc 1 ↦ ψ ‖z - y‖ • (z - y))
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac (pt1 (-r t))) :=
      (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    have hhi2 (y : Euc 1) : Integrable (fun z : Euc 1 ↦ ψ ‖z - y‖ • (z - y))
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac (pt1 (r t))) :=
      (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    have hnorm_2r : ‖pt1 (r t) - pt1 (-r t)‖ = 2 * r t := by
      rw [norm_pt1_sub, show r t - -r t = 2 * r t by ring, abs_of_pos (mul_pos two_pos (hr_pos t))]
    have hnorm_neg2r : ‖pt1 (-r t) - pt1 (r t)‖ = 2 * r t := by
      rw [norm_sub_rev, hnorm_2r]
    have hψ_2r : ψ (2 * r t) = 1 - 2 * r t := max_eq_left (sub_nonneg.2 (hr_2lt t ht).le)
    constructor
    · rw [kineticVelocity_def, show μ t = _ from rfl, integral_add_measure (hhi _) (hhi2 _),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, sub_self, smul_zero, smul_zero, zero_add,
        hnorm_2r, hψ_2r]
      ext i; fin_cases i; simp [pt1]; ring
    · rw [kineticVelocity_def, show μ t = _ from rfl, integral_add_measure (hhi _) (hhi2 _),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, sub_self, smul_zero, smul_zero, add_zero,
        hnorm_neg2r, hψ_2r]
      ext i; fin_cases i; simp [pt1]; ring
  let A : Set (Euc 1) := {x | x 0 ∈ Ioo (-1 / 2) 0}
  let B : Set (Euc 1) := {x | x 0 ∈ Ioo 0 (1 / 2)}
  have hA_open : IsOpen A := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hB_open : IsOpen B := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hAB_disj : Disjoint A B := Set.disjoint_left.2 fun x hxA hxB ↦ by
    have h1 : x 0 < 0 := hxA.2; have h2 : 0 < x 0 := hxB.1; linarith
  have hA_sub : A ⊆ Metric.ball (0 : Euc 1) (1 / 2) := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Fin.isValue, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hB_sub : B ⊆ Metric.ball (0 : Euc 1) (1 / 2) := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Fin.isValue, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact abs_lt.2 ⟨by linarith [hx.1], hx.2⟩
  refine ⟨b, N, ψ, X, f 0, f, A, B, hN, ⟨1, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
    isStrictlyUnitSupportedCommWeight_one_sub_max, by rw [hf_coe]; exact hμ_supp 0 le_rfl,
    fun _ _ ↦ by simp [X], fun T hT ↦ ?_, hA_open, hB_open, hA_open.measurableSet,
    hB_open.measurableSet, hAB_disj, hA_sub, hB_sub,
    fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop, fun n ↦ ?_⟩
  · rw [isKineticConsensusWeakSolution_iff]
    refine ⟨hT, hf_cont.continuousOn, rfl, fun {φ} hφ hφc hφs ↦ ?_⟩
    have hu1_deriv (t : ℝ) (ht : 0 ≤ t) :
        HasDerivAt (fun s ↦ φ (s, pt1 (-r s)))
          (fderiv ℝ φ (t, pt1 (-r t)) (1, kineticVelocity ψ (μ t) (pt1 (-r t)))) t := by
      have hvec : HasDerivAt (fun s ↦ pt1 (-r s)) (kineticVelocity ψ (μ t) (pt1 (-r t))) t := by
        rw [(hV_val t ht).1]
        exact hasDerivAt_pt1 (hr_deriv t).neg
      exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk hvec)
    have hu2_deriv (t : ℝ) (ht : 0 ≤ t) :
        HasDerivAt (fun s ↦ φ (s, pt1 (r s)))
          (fderiv ℝ φ (t, pt1 (r t)) (1, kineticVelocity ψ (μ t) (pt1 (r t)))) t := by
      have hvec : HasDerivAt (fun s ↦ pt1 (r s)) (kineticVelocity ψ (μ t) (pt1 (r t))) t := by
        rw [(hV_val t ht).2]
        exact hasDerivAt_pt1 (hr_deriv t)
      exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk hvec)
    have hL_eq : ∀ t ∈ Ioo (0 : ℝ) T,
        (∫ x, fderiv ℝ φ (t, x) (1, kineticVelocity ψ ((f t : ProbEuc 1) : Measure (Euc 1)) x) -
            b t (N t) * φ (t, x) ∂((f t : ProbEuc 1) : Measure (Euc 1))) =
          (2⁻¹ : ℝ) * (fderiv ℝ φ (t, pt1 (-r t)) (1, kineticVelocity ψ (μ t) (pt1 (-r t))) +
            fderiv ℝ φ (t, pt1 (r t)) (1, kineticVelocity ψ (μ t) (pt1 (r t)))) := by
      intro t _
      rw [hf_coe t]
      have hi1 : Integrable (fun x ↦ fderiv ℝ φ (t, x) (1, kineticVelocity ψ (μ t) x))
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac (pt1 (-r t))) :=
        (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
      have hi2 : Integrable (fun x ↦ fderiv ℝ φ (t, x) (1, kineticVelocity ψ (μ t) x))
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac (pt1 (r t))) :=
        (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
      simp only [b, zero_mul, sub_zero]
      rw [show μ t = _ from rfl, integral_add_measure hi1 hi2, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]
      ring
    have hr_c : Continuous r :=
      (continuous_const.add (continuous_const.mul Real.continuous_exp)).inv₀ fun s ↦ by
        change (2 : ℝ) + 6 * Real.exp s ≠ 0
        have := Real.exp_pos s
        linarith
    have hu1_c : Continuous (fun s ↦ φ (s, pt1 (-r s))) :=
      hφ.continuous.comp (continuous_id.prodMk (continuous_pt1 hr_c.neg))
    have hu2_c : Continuous (fun s ↦ φ (s, pt1 (r s))) :=
      hφ.continuous.comp (continuous_id.prodMk (continuous_pt1 hr_c))
    have hd_sum_c : ContinuousOn (fun t ↦ (2⁻¹ : ℝ) *
        (fderiv ℝ φ (t, pt1 (-r t)) (1, kineticVelocity ψ (μ t) (pt1 (-r t))) +
          fderiv ℝ φ (t, pt1 (r t)) (1, kineticVelocity ψ (μ t) (pt1 (r t))))) (Icc 0 T) := by
      refine continuousOn_const.mul ((ContinuousOn.congr (f := fun t ↦
          fderiv ℝ φ (t, pt1 (-r t)) (1, pt1 (-(-r t * (1 - 2 * r t))))) ?_ fun t ht ↦ ?_).add
          (ContinuousOn.congr (f := fun t ↦
            fderiv ℝ φ (t, pt1 (r t)) (1, pt1 (-r t * (1 - 2 * r t)))) ?_ fun t ht ↦ ?_))
      · exact ((hφ.continuous_fderiv (by simp)).comp
          (continuous_id.prodMk (continuous_pt1 hr_c.neg))).clm_apply
          (continuous_const.prodMk (continuous_pt1
            ((hr_c.neg.mul (continuous_const.sub (continuous_const.mul hr_c))).neg)))
          |>.continuousOn
      · rw [(hV_val t ht.1).1]
      · exact ((hφ.continuous_fderiv (by simp)).comp
          (continuous_id.prodMk (continuous_pt1 hr_c))).clm_apply
          (continuous_const.prodMk (continuous_pt1
            (hr_c.neg.mul (continuous_const.sub (continuous_const.mul hr_c)))))
          |>.continuousOn
      · rw [(hV_val t ht.1).2]
    have hd_sum_u : ContinuousOn (fun t ↦ (2⁻¹ : ℝ) *
        (fderiv ℝ φ (t, pt1 (-r t)) (1, kineticVelocity ψ (μ t) (pt1 (-r t))) +
          fderiv ℝ φ (t, pt1 (r t)) (1, kineticVelocity ψ (μ t) (pt1 (r t))))) (uIcc 0 T) := by
      rwa [uIcc_of_le hT.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (continuousOn_const.mul (hu1_c.add hu2_c).continuousOn)
      (fun t ht ↦ ((hu1_deriv t ht.1.le).add (hu2_deriv t ht.1.le)).const_mul (2⁻¹ : ℝ))
      hd_sum_u.intervalIntegrable
    simp only [Pi.mul_apply, Pi.add_apply] at hftc
    have hT0 : ∀ x : Euc 1, φ (T, x) = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl T (hφs hm).1
    have h_init : ∫ x, φ (0, x) ∂((f 0 : ProbEuc 1) : Measure (Euc 1)) =
        (2⁻¹ : ℝ) * (φ (0, pt1 (-r 0)) + φ (0, pt1 (r 0))) := by
      rw [hf_coe 0]
      have hi1 : Integrable (fun x ↦ φ (0, x)) ((2⁻¹ : ℝ≥0∞) • Measure.dirac (pt1 (-r 0))) :=
        (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
      have hi2 : Integrable (fun x ↦ φ (0, x)) ((2⁻¹ : ℝ≥0∞) • Measure.dirac (pt1 (r 0))) :=
        (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
      rw [show μ 0 = _ from rfl, integral_add_measure hi1 hi2, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hL_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le, hftc, hT0, hT0, add_zero, mul_zero, zero_sub,
      h_init]
    simp [b]
  · have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1A : pt1 (-r (n : ℝ)) ∈ A := ⟨by rw [pt1_apply]; linarith [hr_lt n hn0],
      by rw [pt1_apply]; linarith [hr_pos (n : ℝ)]⟩
    have h2A : pt1 (r (n : ℝ)) ∉ A := fun h ↦ by linarith [h.2, hr_pos (n : ℝ), pt1_apply (r n)]
    have h1B : pt1 (-r (n : ℝ)) ∉ B := fun h ↦ by linarith [h.1, hr_pos (n : ℝ), pt1_apply (-r n)]
    have h2B : pt1 (r (n : ℝ)) ∈ B := ⟨by rw [pt1_apply]; linarith [hr_pos (n : ℝ)],
      by rw [pt1_apply]; exact hr_lt n hn0⟩
    have hAm : MeasurableSet A :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous).measurableSet
    have hBm : MeasurableSet B :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous).measurableSet
    have hA_val : ((f n : ProbEuc 1) : Measure (Euc 1)).real A = 1 / 2 := by
      rw [hf_coe, Measure.real_def, show μ n = _ from rfl, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hAm, Measure.dirac_apply' _ hAm,
        Set.indicator_of_mem h1A, Set.indicator_of_notMem h2A]
      simp [one_div]
    have hB_val : ((f n : ProbEuc 1) : Measure (Euc 1)).real B = 1 / 2 := by
      rw [hf_coe, Measure.real_def, show μ n = _ from rfl, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hBm, Measure.dirac_apply' _ hBm,
        Set.indicator_of_notMem h1B, Set.indicator_of_mem h2B]
      simp [one_div]
    rw [hA_val, hB_val, min_self]
    norm_num

private lemma lemma5_two_cluster_stationary {c_psi p_rad R_ball : ℝ} (hp0 : 0 < p_rad)
    (hp1 : p_rad ≤ 1) (hsep : c_psi ≤ 2 * p_rad) (hpR : p_rad < R_ball) :
    ∃ (b : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1))
      (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)))
      (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)))
      (A B : Set (EuclideanSpace ℝ (Fin 1))),
      HasPopulationGrowth b N ∧ BddAbove (N '' Ici 0) ∧
      (((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ = 0) ∧
      (∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ 1) ∧
      (∀ T > (0 : ℝ),
        IsKineticConsensusWeakSolution (fun r ↦ max (c_psi - r) 0) b N X f₀ T f) ∧
      IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧
      A ⊆ Metric.ball 0 R_ball ∧ B ⊆ Metric.ball 0 R_ball ∧
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ n : ℕ, (1 / 8 : ℝ) < min (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))).real A)
          (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))).real B) := by
  let b : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-t) / (2 - Real.exp (-t))
  let N : ℝ → ℝ := fun t ↦ 2 - Real.exp (-t)
  let ψ : ℝ → ℝ := fun r ↦ max (c_psi - r) 0
  let p₁ : Euc 1 := pt1 (-p_rad)
  let p₂ : Euc 1 := pt1 p_rad
  let X : ℝ → ℝ → Euc 1 := fun _ _ ↦ p₂
  have hp₁_norm : ‖p₁‖ = p_rad := by rw [norm_pt1, abs_neg, abs_of_pos hp0]
  have hp₂_norm : ‖p₂‖ = p_rad := by rw [norm_pt1, abs_of_pos hp0]
  have hp_dist : ‖p₁ - p₂‖ = 2 * p_rad := by
    rw [norm_pt1_sub, show -p_rad - p_rad = -(2 * p_rad) by ring, abs_neg,
      abs_of_pos (mul_pos two_pos hp0)]
  have hden (t : ℝ) (ht : 0 ≤ t) : 1 ≤ 2 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]
  have hden_pos (t : ℝ) (ht : 0 ≤ t) : 0 < 2 - Real.exp (-t) := by linarith [hden t ht]
  have hN : HasPopulationGrowth b N := (hasPopulationGrowth_iff _ _).2 ⟨by dsimp [N]; norm_num,
    (Real.continuous_exp.comp continuous_fst.neg).continuousOn.div
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_fst.neg).continuousOn)
      (fun p hp ↦ by dsimp; linarith [hden p.1 hp.1]),
    fun t ht _ _ ↦ div_nonneg (Real.exp_pos _).le (hden_pos t ht).le, fun t ht ↦
      (((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t).fun_neg.exp).congr_deriv
        (by dsimp [id]; ring) : HasDerivAt N (Real.exp (-t)) t).hasDerivWithinAt.congr_deriv
        (by dsimp only [b, N]; field_simp [(hden_pos t ht).ne'])⟩
  let q (t : ℝ) : ℝ := (2 * (2 - Real.exp (-max t 0)))⁻¹
  have hq_pos (t : ℝ) : 0 < q t := by
    dsimp [q]; have := hden_pos (max t 0) (le_max_right t 0); positivity
  have hq_le_half (t : ℝ) : q t ≤ 1 / 2 := by
    dsimp [q]
    have h1 := hden (max t 0) (le_max_right t 0)
    rw [one_div, inv_le_inv₀ (by linarith) two_pos]
    linarith
  have hq_ge_quarter (t : ℝ) : 1 / 4 < q t := by
    dsimp [q]
    have h2 : 2 - Real.exp (-max t 0) < 2 := by linarith [Real.exp_pos (-max t 0)]
    have h1 := hden_pos (max t 0) (le_max_right t 0)
    rw [one_div, inv_lt_inv₀ (by positivity) (by positivity)]
    linarith
  have hq_lt_one (t : ℝ) : q t < 1 := (hq_le_half t).trans_lt (by norm_num)
  have hq_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt q (-b t (N t) * q t) t := by
    have hev : q =ᶠ[𝓝 t] fun u ↦ (2 * N u)⁻¹ :=
      eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦ by simp [q, N, max_eq_left hu.le]
    have hNt_pos := hden_pos t ht.le
    have hd : HasDerivAt (fun u ↦ (2 * N u)⁻¹)
        (-(2 * (b t (N t) * N t)) / (2 * N t) ^ 2) t :=
      ((hN.hasDerivAt ht).const_mul 2).inv (by positivity)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [q, b, N]
    rw [max_eq_left ht.le]
    field_simp [hNt_pos.ne']
  let μ (t : ℝ) : Measure (Euc 1) :=
    ENNReal.ofReal (q t) • Measure.dirac p₁ + ENNReal.ofReal (1 - q t) • Measure.dirac p₂
  have hμ_prob (t : ℝ) : IsProbabilityMeasure (μ t) := ⟨by
    simp [μ, ← ENNReal.ofReal_add (hq_pos t).le (sub_nonneg.2 (hq_lt_one t).le)]⟩
  have hμ_supp (t : ℝ) : μ t (Metric.closedBall (0 : Euc 1) 1)ᶜ = 0 := by
    have h1 : p₁ ∈ Metric.closedBall (0 : Euc 1) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hp₁_norm]; exact hp1
    have h2 : p₂ ∈ Metric.closedBall (0 : Euc 1) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hp₂_norm]; exact hp1
    simp [μ, Measure.dirac_apply' _ measurableSet_closedBall.compl, h1, h2]
  have hμ_fin (t : ℝ) : TauCeti.HasFiniteMoment 1 (μ t) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc 1) Metric.isBounded_closedBall
      (ae_iff.2 (hμ_supp t))
  let f (t : ℝ) : W1Euc 1 := TauCeti.WassersteinSpace.mk ⟨μ t, hμ_prob t⟩ (hμ_fin t)
  have hf_coe (t : ℝ) : ((f t : ProbEuc 1) : Measure (Euc 1)) = μ t :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hq_cont : Continuous q :=
    (continuous_const.mul (continuous_const.sub
      (Real.continuous_exp.comp (continuous_id.max continuous_const).neg))).inv₀
        fun t ↦ by
          change (2 : ℝ) * (2 - Real.exp (-max t 0)) ≠ 0
          have hdp := hden_pos (max t 0) (le_max_right t 0)
          linarith
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨δ, hδ, hδq⟩ := Metric.continuous_iff.1 hq_cont t₀ (ε / (2 * p_rad + 1))
      (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have h_sup_le (φ : Euc 1 → ℝ) (hφ : LipschitzWith 1 φ) :
        ∫ x, φ x ∂((f t : ProbEuc 1) : Measure (Euc 1)) -
          ∫ x, φ x ∂((f t₀ : ProbEuc 1) : Measure (Euc 1)) ≤
          2 * p_rad * |q t - q t₀| := by
      rw [hf_coe t, hf_coe t₀]
      have hint_s (s : ℝ) : ∫ x, φ x ∂μ s = q s * φ p₁ + (1 - q s) * φ p₂ := by
        have hi1 : Integrable φ (ENNReal.ofReal (q s) • Measure.dirac p₁) :=
          (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
        have hi2 : Integrable φ (ENNReal.ofReal (1 - q s) • Measure.dirac p₂) :=
          (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
        rw [show μ s = _ from rfl, integral_add_measure hi1 hi2, integral_smul_measure,
          integral_smul_measure, integral_dirac, integral_dirac,
          ENNReal.toReal_ofReal (hq_pos s).le,
          ENNReal.toReal_ofReal (sub_nonneg.2 (hq_lt_one s).le), smul_eq_mul, smul_eq_mul]
      rw [hint_s t, hint_s t₀]
      have hd12 : |φ p₁ - φ p₂| ≤ 2 * p_rad := by
        have h1 : dist (φ p₁) (φ p₂) ≤ dist p₁ p₂ := by simpa using hφ.dist_le_mul p₁ p₂
        rwa [Real.dist_eq, dist_eq_norm, hp_dist] at h1
      calc q t * φ p₁ + (1 - q t) * φ p₂ - (q t₀ * φ p₁ + (1 - q t₀) * φ p₂)
          = (q t - q t₀) * (φ p₁ - φ p₂) := by ring
        _ ≤ |(q t - q t₀) * (φ p₁ - φ p₂)| := le_abs_self _
        _ = |φ p₁ - φ p₂| * |q t - q t₀| := by rw [abs_mul, mul_comm]
        _ ≤ 2 * p_rad * |q t - q t₀| := mul_le_mul_of_nonneg_right hd12 (abs_nonneg _)
    have hq_lt : |q t - q t₀| < ε / (2 * p_rad + 1) := by simpa [Real.dist_eq] using hδq t ht
    have hc_lt : 2 * p_rad * |q t - q t₀| < ε := by
      have h1 : 2 * p_rad * |q t - q t₀| ≤ (2 * p_rad + 1) * |q t - q t₀| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h2 : (2 * p_rad + 1) * |q t - q t₀| < ε := by
        refine (mul_lt_mul_of_pos_left hq_lt (by positivity)).trans_eq ?_
        field_simp [(by positivity : 2 * p_rad + 1 ≠ 0)]
      linarith
    exact wasserstein_dist_lt_of_integral_sub_le h_sup_le
      (mul_nonneg (by positivity) (abs_nonneg _)) hc_lt
  have hV0 (t : ℝ) : kineticVelocity ψ (μ t) p₁ = 0 ∧ kineticVelocity ψ (μ t) p₂ = 0 := by
    have hhi1 (y : Euc 1) :
        Integrable (fun z : Euc 1 ↦ ψ ‖z - y‖ • (z - y))
          (ENNReal.ofReal (q t) • Measure.dirac p₁) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hhi2 (y : Euc 1) :
        Integrable (fun z : Euc 1 ↦ ψ ‖z - y‖ • (z - y))
          (ENNReal.ofReal (1 - q t) • Measure.dirac p₂) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hψ_21 : ψ ‖p₂ - p₁‖ = 0 := by
      rw [norm_sub_rev, hp_dist]; exact max_eq_right (by linarith)
    have hψ_12 : ψ ‖p₁ - p₂‖ = 0 := by
      rw [hp_dist]; exact max_eq_right (by linarith)
    constructor <;>
    · rw [kineticVelocity_def, show μ t = _ from rfl, integral_add_measure (hhi1 _) (hhi2 _),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [hψ_21, hψ_12]
  let A : Set (Euc 1) := {p₁}
  let B : Set (Euc 1) := {p₂}
  have hAB_disj : Disjoint A B := Set.disjoint_singleton.2 fun h ↦ by
    have h0 := congrArg (fun v : Euc 1 ↦ v 0) h
    dsimp only [p₁, p₂] at h0
    rw [pt1_apply, pt1_apply] at h0
    linarith
  refine ⟨b, N, X, f 0, f, A, B, hN, ⟨2, by rintro _ ⟨t, _, rfl⟩; linarith [Real.exp_pos (-t)]⟩,
    by rw [hf_coe]; exact hμ_supp 0, fun _ _ ↦ by dsimp [X]; rw [hp₂_norm]; exact hp1,
    fun T hT ↦ ?_, isCompact_singleton, isCompact_singleton, hAB_disj,
    singleton_subset_iff.2 (by rw [Metric.mem_ball, dist_zero_right, hp₁_norm]; exact hpR),
    singleton_subset_iff.2 (by rw [Metric.mem_ball, dist_zero_right, hp₂_norm]; exact hpR),
    fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop, fun n ↦ ?_⟩
  · rw [isKineticConsensusWeakSolution_iff]
    refine ⟨hT, hf_cont.continuousOn, rfl, fun {φ} hφ hφc hφs ↦ ?_⟩
    have hL_eq : ∀ t ∈ Ioo (0 : ℝ) T,
        (∫ x, fderiv ℝ φ (t, x) (1, kineticVelocity ψ ((f t : ProbEuc 1) : Measure (Euc 1)) x) -
            b t (N t) * φ (t, x) ∂((f t : ProbEuc 1) : Measure (Euc 1))) =
          q t * fderiv ℝ φ (t, p₁) (1, 0) + (1 - q t) * fderiv ℝ φ (t, p₂) (1, 0) -
            b t (N t) * (q t * φ (t, p₁) + (1 - q t) * φ (t, p₂)) := by
      intro t _
      rw [hf_coe t]
      have hi1 : Integrable (fun x ↦ fderiv ℝ φ (t, x) (1, kineticVelocity ψ (μ t) x) -
            b t (N t) * φ (t, x)) (ENNReal.ofReal (q t) • Measure.dirac p₁) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      have hi2 : Integrable (fun x ↦ fderiv ℝ φ (t, x) (1, kineticVelocity ψ (μ t) x) -
            b t (N t) * φ (t, x)) (ENNReal.ofReal (1 - q t) • Measure.dirac p₂) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      rw [show μ t = _ from rfl, integral_add_measure hi1 hi2, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (hq_pos t).le, ENNReal.toReal_ofReal (sub_nonneg.2 (hq_lt_one t).le),
        smul_eq_mul, smul_eq_mul, (hV0 t).1, (hV0 t).2]
      ring
    let u (t : ℝ) : ℝ := φ (t, p₁)
    let v (t : ℝ) : ℝ := φ (t, p₂)
    let G (t : ℝ) : ℝ := q t * u t + (1 - q t) * v t
    have hu_deriv (t : ℝ) : HasDerivAt u (fderiv ℝ φ (t, p₁) (1, 0)) t :=
      (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t p₁))
    have hv_deriv (t : ℝ) : HasDerivAt v (fderiv ℝ φ (t, p₂) (1, 0)) t :=
      (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t p₂))
    have hG_cont : Continuous G :=
      (hq_cont.mul (hφ.continuous.comp (continuous_id.prodMk continuous_const))).add
        ((continuous_const.sub hq_cont).mul
          (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
    have hG_deriv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
        HasDerivAt G (q t * fderiv ℝ φ (t, p₁) (1, 0) + (1 - q t) * fderiv ℝ φ (t, p₂) (1, 0) -
          b t (N t) * (q t * φ (t, p₁) + (1 - q t) * φ (t, p₂)) +
          b t (N t) * φ (t, p₂)) t := by
      have hd := ((hq_deriv t ht.1).mul (hu_deriv t)).add
        (((hasDerivAt_const t (1 : ℝ)).sub (hq_deriv t ht.1)).mul (hv_deriv t))
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply, u, v]
      ring
    have h_rhs_c : ContinuousOn (fun t ↦ q t * fderiv ℝ φ (t, p₁) (1, 0) +
        (1 - q t) * fderiv ℝ φ (t, p₂) (1, 0) -
        b t (N t) * (q t * φ (t, p₁) + (1 - q t) * φ (t, p₂)) + b t (N t) * φ (t, p₂))
        (Icc 0 T) := by
      have hfd1 : Continuous fun t ↦ fderiv ℝ φ (t, p₁) (1, 0) :=
        ((hφ.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const
      have hfd2 : Continuous fun t ↦ fderiv ℝ φ (t, p₂) (1, 0) :=
        ((hφ.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const
      have hb_c : ContinuousOn (fun t ↦ b t (N t)) (Icc 0 T) :=
        hN.continuousOn_rate.mono Icc_subset_Ici_self
      exact (((hq_cont.continuousOn.mul hfd1.continuousOn).add
        ((continuousOn_const.sub hq_cont.continuousOn).mul hfd2.continuousOn)).sub
        (hb_c.mul ((hq_cont.continuousOn.mul (hφ.continuous.comp (continuous_id.prodMk
          continuous_const)).continuousOn).add ((continuousOn_const.sub
          hq_cont.continuousOn).mul (hφ.continuous.comp (continuous_id.prodMk
          continuous_const)).continuousOn)))).add (hb_c.mul (hφ.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn)
    have h_rhs_u : ContinuousOn (fun t ↦ q t * fderiv ℝ φ (t, p₁) (1, 0) +
        (1 - q t) * fderiv ℝ φ (t, p₂) (1, 0) -
        b t (N t) * (q t * φ (t, p₁) + (1 - q t) * φ (t, p₂)) + b t (N t) * φ (t, p₂))
        (uIcc 0 T) := by
      rwa [uIcc_of_le hT.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hG_cont.continuousOn
      hG_deriv h_rhs_u.intervalIntegrable
    have h_src_u : ContinuousOn (fun t ↦ b t (N t) * φ (t, p₂)) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact (hN.continuousOn_rate.mono Icc_subset_Ici_self).mul
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have h_src_int : IntervalIntegrable (fun t ↦ b t (N t) * φ (t, p₂)) volume 0 T :=
      h_src_u.intervalIntegrable
    have h_lhs_int : IntervalIntegrable (fun t ↦ q t * fderiv ℝ φ (t, p₁) (1, 0) +
        (1 - q t) * fderiv ℝ φ (t, p₂) (1, 0) -
        b t (N t) * (q t * φ (t, p₁) + (1 - q t) * φ (t, p₂))) volume 0 T := by
      have hsub := h_rhs_u.intervalIntegrable.sub h_src_int
      exact hsub.congr fun t _ ↦ by ring
    rw [intervalIntegral.integral_add h_lhs_int h_src_int] at hftc
    have hT0 : ∀ x : Euc 1, φ (T, x) = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl T (hφs hm).1
    have hGT : G T = 0 := by simp [G, u, v, hT0]
    have h_init : ∫ x, φ (0, x) ∂((f 0 : ProbEuc 1) : Measure (Euc 1)) = G 0 := by
      rw [hf_coe 0]
      have hi1 : Integrable (fun x ↦ φ (0, x)) (ENNReal.ofReal (q 0) • Measure.dirac p₁) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      have hi2 : Integrable (fun x ↦ φ (0, x)) (ENNReal.ofReal (1 - q 0) • Measure.dirac p₂) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      rw [show μ 0 = _ from rfl, integral_add_measure hi1 hi2, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (hq_pos 0).le, ENNReal.toReal_ofReal (sub_nonneg.2 (hq_lt_one 0).le),
        smul_eq_mul, smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hL_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le]
    dsimp [X]
    linarith [hftc, hGT, h_init]
  · have hp₁_nB : p₁ ∉ B := fun h ↦ Set.disjoint_left.1 hAB_disj (mem_singleton p₁) h
    have hp₂_nA : p₂ ∉ A := fun h ↦ Set.disjoint_right.1 hAB_disj (mem_singleton p₂) h
    have hA_val : ((f n : ProbEuc 1) : Measure (Euc 1)).real A = q n := by
      rw [hf_coe, Measure.real_def, show μ n = _ from rfl, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton p₁),
        Measure.dirac_apply' _ (measurableSet_singleton p₁)]
      simp [A, hp₂_nA, ENNReal.toReal_ofReal (hq_pos n).le]
    have hB_val : ((f n : ProbEuc 1) : Measure (Euc 1)).real B = 1 - q n := by
      rw [hf_coe, Measure.real_def, show μ n = _ from rfl, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton p₂),
        Measure.dirac_apply' _ (measurableSet_singleton p₂)]
      simp [B, hp₁_nB, ENNReal.toReal_ofReal (sub_nonneg.2 (hq_lt_one n).le)]
    rw [hA_val, hB_val]
    exact lt_min (by linarith [hq_ge_quarter (n : ℝ)]) (by linarith [hq_le_half (n : ℝ)])

/-- **Erratum counterexample #4 (ball radius `1` vs `< 1` separation in Lemma 5
`\label{lemma: Concentration}`)**: in `d = 1`, with `N t = 2 - exp (-t) → 2 < ∞`, `X = 3/4`,
`ψ r = max (1 - r) 0`, and the exact two-Dirac kinetic solution supported on `{-3/4, 3/4}`,
`A = {-3/4}` and `B = {3/4}` are compact, disjoint, and contained in `Metric.ball 0 1`, yet their
masses stay `≥ 1/4` for all `t ≥ 0`. -/
theorem lemma5_counterexample_radius_one :
    ∃ (b : ℝ → ℝ → ℝ) (N ψ : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1))
      (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)))
      (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)))
      (A B : Set (EuclideanSpace ℝ (Fin 1))),
      HasPopulationGrowth b N ∧ BddAbove (N '' Ici 0) ∧
      IsStrictlyUnitSupportedCommWeight ψ 1 ∧
      ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ = 0 ∧
      (∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ 1) ∧
      (∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) ∧
      IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧
      A ⊆ Metric.ball 0 1 ∧ B ⊆ Metric.ball 0 1 ∧
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ n : ℕ, (1 / 8 : ℝ) < min (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))).real A)
          (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))).real B) := by
  obtain ⟨b, N, X, f₀, f, A, B, hN, hbdd, hf₀, hX, hwk, hA, hB, hdisj, hAs, hBs, ht⟩ :=
    lemma5_two_cluster_stationary (c_psi := 1) (p_rad := 3 / 4) (R_ball := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨b, N, fun r ↦ max (1 - r) 0, X, f₀, f, A, B, hN, hbdd,
    isStrictlyUnitSupportedCommWeight_one_sub_max, hf₀, hX, hwk, hA, hB, hdisj, hAs, hBs, ht⟩

/-- **Erratum counterexample for Lemma 5 (`IsTypeIICommWeight` support strictly inside `[0, 1]`)**:
even when `A, B ⊆ B(0, 1 / 2)` are compact and disjoint, `ψ r = max (1 / 2 - r) 0` satisfies
`IsTypeIICommWeight ψ 1` yet vanishes at distance `‖p₁ - p₂‖ = 3 / 4 < 1`, so two stationary
clusters at `±3 / 8` retain mass `> 1 / 8` for all `t ≥ 0`. -/
theorem lemma5_counterexample_small_support :
    ∃ (b : ℝ → ℝ → ℝ) (N ψ : ℝ → ℝ) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1))
      (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)))
      (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 1)))
      (A B : Set (EuclideanSpace ℝ (Fin 1))),
      HasPopulationGrowth b N ∧ BddAbove (N '' Ici 0) ∧
      IsTypeIICommWeight ψ 1 ∧
      (((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ = 0) ∧
      (∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ 1) ∧
      (∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) ∧
      IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧
      A ⊆ Metric.ball 0 (1 / 2) ∧ B ⊆ Metric.ball 0 (1 / 2) ∧
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ n : ℕ, (1 / 8 : ℝ) < min (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))).real A)
          (((f (t n) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))).real B) := by
  let ψ : ℝ → ℝ := fun r ↦ max (1 / 2 - r) 0
  have hψ : IsTypeIICommWeight ψ 1 := (isTypeIICommWeight_iff ψ 1).2
    ⟨(isLipschitzCommWeight_iff ψ 1).2 ⟨zero_le_one, fun _ _ ↦ le_max_right _ _,
      fun r₁ _ r₂ _ ↦ by
        rw [one_mul]; dsimp only [ψ]
        rcases le_total 0 (1 / 2 - r₁) with h1 | h1 <;> rcases le_total 0 (1 / 2 - r₂) with h2 | h2
        · rw [max_eq_left h1, max_eq_left h2,
            show (1 / 2 - r₁) - (1 / 2 - r₂) = -(r₁ - r₂) by ring, abs_neg]
        · rw [max_eq_left h1, max_eq_right h2, sub_zero]
          exact abs_le.2 ⟨by linarith [abs_nonneg (r₁ - r₂)], by linarith [neg_le_abs (r₁ - r₂)]⟩
        · rw [max_eq_right h1, max_eq_left h2, zero_sub]
          exact abs_le.2 ⟨by linarith [le_abs_self (r₁ - r₂)], by linarith [abs_nonneg (r₁ - r₂)]⟩
        · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _⟩,
      fun r hr ↦ max_eq_right (by linarith)⟩
  obtain ⟨b, N, X, f₀, f, A, B, hN, hbdd, hf₀, hX, hwk, hA, hB, hdisj, hAs, hBs, ht⟩ :=
    lemma5_two_cluster_stationary (c_psi := 1 / 2) (p_rad := 3 / 8) (R_ball := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨b, N, ψ, X, f₀, f, A, B, hN, hbdd, hψ, hf₀, hX, hwk, hA, hB, hdisj, hAs, hBs, ht⟩

end Lemma5ConcentrationAndErrata

end Papers.arxiv_2505_19791
