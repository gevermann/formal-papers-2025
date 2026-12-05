module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Yves Bouchet, Thibaut Vidal,
   "Optimization by Directional Attacks: Solving Problems with Neural Network Surrogates",
   arXiv:2510.01461, https://arxiv.org/abs/2510.01461. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01461.CoveringOperators

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering Direct Search Convergence and Ampleness Sharpness

This module formalizes under standard Lean axioms the Audet–Bouchet–Bourdin covering direct
search convergence theorem and the sharpness of the ampleness hypothesis
(`F ⊆ closure (interior F)`) used in Bouchet and Vidal, *Optimization by Directional Attacks:
Solving Problems with Neural Network Surrogates* (`arXiv:2510.01461`, Section 4), built on
`Papers.arxiv_2510_01461.CoveringOperators` and
`PaperLib.Optimization.CoveringDirectSearch.Convergence`.

## Main declarations

* `Papers.arxiv_2510_01461.ball_subset_closure_iUnion_of_covering`: asymptotic open unit-ball
  density of the trial history around any cluster point.
* `Papers.arxiv_2510_01461.audet_bouchet_bourdin_covering_convergence`: abstract covering
  convergence theorem establishing existence and local optimality of cluster points.
* `Papers.arxiv_2510_01461.ampleness_necessary_counterexample`: compact non-ample counterexample
  on `ℝ` demonstrating sharpness of `F ⊆ closure (interior F)`.
-/

public section

namespace Papers.arxiv_2510_01461

open Filter Set Topology PaperLib

/-! ### Audet–Bouchet–Bourdin Abstract Covering Convergence Theorem and Ampleness Sharpness -/

/-- Monotonicity of a history sequence satisfying `H k ∪ covering (x k) (H k) ⊆ H (k + 1)`. -/
private lemma history_mono_of_step {X : Type*} {covering : X → Set X → Set X}
    {x : ℕ → X} {H : ℕ → Set X}
    (hH_step : ∀ k, H k ∪ covering (x k) (H k) ⊆ H (k + 1))
    {i j : ℕ} (hij : i ≤ j) :
    H i ⊆ H j := by
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (subset_union_left.trans (hH_step _))

/-- Asymptotic unit-ball density of the trial history under a `covering` step: in any proper
(pseudo)metric space, if `(H 0).Nonempty` and `H k ∪ covering (x k) (H k) ⊆ H (k + 1)` for all
`k`, then for every cluster point `xStar` of `x` we have
`Metric.ball xStar 1 ⊆ closure (⋃ k, H k)`. -/
theorem ball_subset_closure_iUnion_of_covering
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {covering : X → Set X → Set X} (hcov : IsCoveringOperator covering)
    {x : ℕ → X} {H : ℕ → Set X}
    (hH0 : (H 0).Nonempty)
    (hH_step : ∀ k, H k ∪ covering (x k) (H k) ⊆ H (k + 1))
    {xStar : X} (hxStar : MapClusterPt xStar Filter.atTop x) :
    Metric.ball xStar 1 ⊆ closure (⋃ k, H k) := by
  have hH_ne : ∀ k, (H k).Nonempty :=
    fun k ↦ hH0.mono (history_mono_of_step hH_step (Nat.zero_le k))
  have hUnion_ne : (⋃ k, H k).Nonempty := hH0.mono (Set.subset_iUnion H 0)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxStar.tendsto_subseq
  intro z hz
  rw [Metric.mem_ball] at hz
  let δ : ℝ := min ((1 - dist z xStar) / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hφ_lim δ hδ_pos
  let ψ : ℕ → ℕ := fun j ↦ φ (J₀ + j)
  have hψ_mono : StrictMono ψ := hφ_mono.comp fun a b hab ↦ Nat.add_lt_add_left hab J₀
  have hψ_dist : ∀ j, dist (x (ψ j)) xStar < δ := fun j ↦ hJ₀ (J₀ + j) (Nat.le_add_right J₀ j)
  have hz_in_ball : ∀ j, z ∈ Metric.closedBall (x (ψ j)) 1 := by
    intro j
    rw [Metric.mem_closedBall]
    have hlt : dist (x (ψ j)) xStar < (1 - dist z xStar) / 2 :=
      (hψ_dist j).trans_le (min_le_left _ _)
    have htri : dist z (x (ψ j)) ≤ dist z xStar + dist xStar (x (ψ j)) := dist_triangle _ _ _
    rw [dist_comm xStar] at htri
    linarith
  have hcov_ne : ∀ j, (covering (x (ψ j)) (H (ψ j))).Nonempty :=
    fun j ↦ hcov.nonempty (x (ψ j)) (hH_ne (ψ j))
  let t : ℕ → X := fun j ↦ (hcov_ne j).some
  have ht_mem : ∀ j, t j ∈ covering (x (ψ j)) (H (ψ j)) := fun j ↦ (hcov_ne j).some_mem
  have ht_ball2 : ∀ j, t j ∈ Metric.closedBall xStar 2 := by
    intro j
    rw [Metric.mem_closedBall]
    have ht1 : dist (t j) (x (ψ j)) ≤ 1 :=
      Metric.mem_closedBall.mp (hcov.subset_closedBall (x (ψ j)) (hH_ne (ψ j)) (ht_mem j))
    have hx1 : dist (x (ψ j)) xStar < 1 := (hψ_dist j).trans_le (min_le_right _ _)
    have htri : dist (t j) xStar ≤ dist (t j) (x (ψ j)) + dist (x (ψ j)) xStar :=
      dist_triangle _ _ _
    linarith
  obtain ⟨tStar, _, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_closedBall xStar 2).tendsto_subseq ht_ball2
  have hσ_cauchy : CauchySeq (t ∘ σ) := hσ_lim.cauchySeq
  rw [Metric.mem_closure_iff_infDist_zero hUnion_ne]
  refine le_antisymm ?_ Metric.infDist_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hσ_cauchy ε hε
  let i := σ N
  let j := σ (N + 1)
  have hij : ψ i + 1 ≤ ψ j := Nat.succ_le_of_lt (hψ_mono (hσ_mono (Nat.lt_succ_self N)))
  have hti_in_Hj : t i ∈ H (ψ j) := by
    have hti_next : t i ∈ H (ψ i + 1) :=
      (subset_union_right.trans (hH_step (ψ i))) (ht_mem i)
    exact history_mono_of_step hH_step hij hti_next
  have h_dist_ij : dist (t j) (t i) < ε := hN (N + 1) (Nat.le_succ N) N le_rfl
  have h1 : Metric.infDist z (⋃ k, H k) ≤ Metric.infDist z (H (ψ j)) :=
    Metric.infDist_le_infDist_of_subset (Set.subset_iUnion H (ψ j)) (hH_ne (ψ j))
  have h2 : Metric.infDist z (H (ψ j)) ≤ Metric.infDist (t j) (H (ψ j)) :=
    hcov.isMaxOn_infDist (hH_ne (ψ j)) (ht_mem j) (hz_in_ball j)
  have h3 : Metric.infDist (t j) (H (ψ j)) ≤ dist (t j) (t i) :=
    Metric.infDist_le_dist_of_mem hti_in_Hj
  linarith

/-- Abstract covering direct search convergence theorem (Audet, Bouchet, and Bourdin,
*Convergence towards a local minimum by direct search methods with a covering step*, 2025),
proved by instantiating `PaperLib.Optimization.CoveringDirectSearch.Convergence`. -/
theorem audet_bouchet_bourdin_covering_convergence
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {J : X → ℝ} {F : Set X}
    (hJ : ContinuousOn J F)
    (hF_ample : Optimization.IsAmple F)
    (hF_compact : IsCompact F)
    {covering : X → Set X → Set X}
    (hcov : IsCoveringOperator covering)
    {x : ℕ → X} {H : ℕ → Set X}
    (hx0 : x 0 ∈ F)
    (hH0 : (H 0).Nonempty)
    (hH_step : ∀ k, H k ∪ covering (x k) (H k) ⊆ H (k + 1))
    (hx_step : ∀ k, x (k + 1) ∈ H (k + 1) ∩ F ∧ IsMaxOn J (H (k + 1) ∩ F) (x (k + 1))) :
    (∃ xStar, MapClusterPt xStar Filter.atTop x) ∧
      ∀ xStar, MapClusterPt xStar Filter.atTop x →
        xStar ∈ F ∧ (∀ y ∈ F ∩ Metric.ball xStar 1, J y ≤ J xStar) ∧ IsLocalMaxOn J F xStar := by
  have hx_mem : ∀ n, x n ∈ F := fun n ↦
    match n with
    | 0 => hx0
    | k + 1 => (hx_step k).1.2
  have hH_ne : ∀ n, (H n).Nonempty := fun n ↦
    match n with
    | 0 => hH0
    | k + 1 => ⟨x (k + 1), (hx_step k).1.1⟩
  let f : X → EReal := fun y ↦ Real.toEReal (-J y)
  let x' : ℕ → X := fun k ↦ x (k + 1)
  let H' : ℕ → Set X := fun k ↦ H (k + 1)
  have hseq : Optimization.IsCoveringSeq f F x' H' := by
    refine ⟨(hx_step 0).1.2, fun k ↦ (hx_step k).1.1,
      fun k ↦ subset_union_left.trans (hH_step (k + 1)), fun k ↦ ?_, fun k ↦ ?_, fun k y hy ↦ ?_⟩
    · obtain ⟨t, ht⟩ := canonicalCoveringOperator_nonempty (x (k + 1)) (H (k + 1))
      refine ⟨t - x (k + 1),
        (mem_canonicalCoveringOperator_iff_sub_mem_coveringOperator (hH_ne (k + 1))).mp ht, ?_⟩
      rw [add_sub_cancel]
      rw [← isCoveringOperator_iff.mp hcov (x (k + 1)) (hH_ne (k + 1))] at ht
      exact (subset_union_right.trans (hH_step (k + 1))) ht
    · rw [Optimization.extremeBarrier_of_mem (hx_step (k + 1)).1.2,
        Optimization.extremeBarrier_of_mem (hx_step k).1.2]
      refine EReal.coe_le_coe_iff.mpr (neg_le_neg ?_)
      exact (hx_step (k + 1)).2
        ⟨(subset_union_left.trans (hH_step (k + 1))) (hx_step k).1.1, (hx_step k).1.2⟩
    · by_cases hyF : y ∈ F
      · rw [Optimization.extremeBarrier_of_mem (hx_step k).1.2,
          Optimization.extremeBarrier_of_mem hyF]
        exact EReal.coe_le_coe_iff.mpr (neg_le_neg ((hx_step k).2 ⟨hy, hyF⟩))
      · rw [Optimization.extremeBarrier_of_notMem hyF]
        exact le_top
  refine ⟨?_, ?_⟩
  · obtain ⟨xStar, _, φ, hφ_mono, hφ_lim⟩ := hF_compact.tendsto_subseq hx_mem
    exact ⟨xStar, MapClusterPt.of_comp hφ_mono.tendsto_atTop hφ_lim.mapClusterPt⟩
  · intro xStar hxStar
    have hxStar' : xStar ∈ Optimization.clusterSet x' := by
      rw [Optimization.mem_clusterSet_iff, MapClusterPt, ClusterPt,
        show x' = x ∘ (· + 1) from rfl, ← Filter.map_map, Filter.map_add_atTop_eq_nat]
      exact hxStar
    have hxStar_mem : xStar ∈ F :=
      Optimization.clusterSet_subset_of_eventually_mem hF_compact.isClosed
        (Filter.Eventually.of_forall fun k ↦ (hx_step k).1.2) hxStar'
    let X_i : Unit → Set X := fun _ ↦ F
    have hcont : ∀ i : Unit, Optimization.IsContinuitySetOn f (X_i i) :=
      fun _ ↦ Optimization.isContinuitySetOn_coe_iff.mpr hJ.neg
    obtain ⟨hEq_ball, hEq_acc⟩ := hseq.iInf_extremeBarrier_eq_sInf_ball X_i
      (Set.iUnion_const F) (fun _ ↦ hF_ample) hcont hxStar'
    have hf_contWithin : ContinuousWithinAt f F xStar :=
      (hcont ()).tendstoWithinAt hxStar_mem
    have hsInf_eq : sInf (f '' (Metric.ball xStar 1 ∩ F)) = f xStar := by
      calc
        sInf (f '' (Metric.ball xStar 1 ∩ F))
            = sInf (Optimization.extremeBarrier f F '' Metric.ball xStar 1) :=
              (Optimization.sInf_image_extremeBarrier_eq f F (Metric.ball xStar 1)).symm
        _ = ⨅ k : ℕ, Optimization.extremeBarrier f F (x' k) := hEq_ball.symm
        _ = sInf (Optimization.seqAccumPoints (Optimization.extremeBarrier f F) xStar) := hEq_acc
        _ = sInf (Optimization.seqAccumPointsOn F f xStar) :=
              Optimization.sInf_seqAccumPoints_extremeBarrier_eq f F xStar
        _ = sInf ({f xStar} : Set EReal) := by
              rw [Optimization.seqAccumPointsOn_eq_singleton_of_continuousWithinAt
                hxStar_mem hf_contWithin]
        _ = f xStar := sInf_singleton
    have hball_max : ∀ y ∈ F ∩ Metric.ball xStar 1, J y ≤ J xStar := by
      intro y ⟨hyF, hyBall⟩
      have hle : f xStar ≤ f y := by
        rw [← hsInf_eq]
        exact sInf_le ⟨y, ⟨hyBall, hyF⟩, rfl⟩
      exact neg_le_neg_iff.mp (EReal.coe_le_coe_iff.mp hle)
    have hloc : IsLocalMaxOn J F xStar := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds xStar zero_lt_one] with y hyBall hyF
      exact hball_max y ⟨hyF, hyBall⟩
    exact ⟨hxStar_mem, hball_max, hloc⟩

/-! #### Sharpness of Ampleness (`F ⊆ closure (interior F)`) -/

/-- No power of `2` is divisible by `3`. -/
private lemma two_pow_mod_three_ne_zero (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  have h : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
    induction k with
    | zero => left; rfl
    | succ k ih => rw [pow_succ]; omega
  omega

/-- No dyadic rational `a / 2 ^ k` (`a : ℤ`, `k : ℕ`) can equal `1 / 3 ^ (m + 1)`. -/
private lemma dyadic_ne_inv_three_pow (a : ℤ) (k m : ℕ) :
    (a : ℝ) / (2 : ℝ) ^ k ≠ (1 : ℝ) / (3 : ℝ) ^ (m + 1) := by
  intro heq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
  have hmul : (a : ℝ) * (3 : ℝ) ^ (m + 1) = (2 : ℝ) ^ k := by
    have h1 := (div_eq_div_iff h2pos.ne' h3pos.ne').mp heq
    linarith
  have ha_nonneg : 0 ≤ a := by
    by_contra! ha_neg
    have haR : (a : ℝ) < 0 := Int.cast_lt_zero.mpr ha_neg
    have hneg : (a : ℝ) * (3 : ℝ) ^ (m + 1) < 0 := mul_neg_of_neg_of_pos haR h3pos
    linarith
  lift a to ℕ using ha_nonneg
  have hnat : a * 3 ^ (m + 1) = 2 ^ k := by exact_mod_cast hmul
  have hmod : 2 ^ k % 3 = 0 := by
    rw [← hnat, pow_succ, ← mul_assoc]
    exact Nat.mul_mod_left _ 3
  exact two_pow_mod_three_ne_zero k hmod

/-- Dyadic grid `{a / 2 ^ (k + 1) | a : ℤ}` on `ℝ` at level `k`. -/
private def dyadicGrid (k : ℕ) : Set ℝ :=
  {z : ℝ | ∃ a : ℤ, z = (a : ℝ) / (2 : ℝ) ^ (k + 1)}

/-- Every dyadic grid `dyadicGrid k` is nonempty (`0 ∈ dyadicGrid k`) and embeds into
`dyadicGrid (k + 1)`. -/
private lemma zero_mem_dyadicGrid (k : ℕ) : (0 : ℝ) ∈ dyadicGrid k :=
  ⟨0, by simp⟩

private lemma dyadicGrid_subset_succ (k : ℕ) : dyadicGrid k ⊆ dyadicGrid (k + 1) := by
  rintro z ⟨a, rfl⟩
  refine ⟨2 * a, ?_⟩
  push_cast
  rw [pow_succ]
  ring

/-- Every point of `canonicalCoveringOperator 0 (dyadicGrid k)` is a half-integer shift of
`dyadicGrid k` and hence belongs to `dyadicGrid (k + 1)`. -/
private lemma canonicalCoveringOperator_zero_dyadicGrid_subset (k : ℕ) :
    canonicalCoveringOperator (0 : ℝ) (dyadicGrid k) ⊆ dyadicGrid (k + 1) := by
  intro z hz
  have hne : (dyadicGrid k).Nonempty := ⟨0, zero_mem_dyadicGrid k⟩
  have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have h2k2_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  have h2k2_eq : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
  let w₀ : ℝ := 1 / (2 : ℝ) ^ (k + 2)
  have hw₀_ball : w₀ ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
    exact div_le_one_of_le₀ hge1 h2k2_pos.le
  have hw₀_lb : 1 / (2 : ℝ) ^ (k + 2) ≤ Metric.infDist w₀ (dyadicGrid k) := by
    rw [Metric.le_infDist hne]
    rintro y ⟨a, rfl⟩
    rw [Real.dist_eq]
    have hdiff : w₀ - (a : ℝ) / (2 : ℝ) ^ (k + 1) =
        ((1 - 2 * a : ℤ) : ℝ) / (2 : ℝ) ^ (k + 2) := by
      simp only [w₀, h2k2_eq]
      push_cast
      field_simp
    rw [hdiff, abs_div, abs_of_pos h2k2_pos]
    refine div_le_div_of_nonneg_right ?_ h2k2_pos.le
    have hnz : (1 - 2 * a : ℤ) ≠ 0 := by omega
    have habs : (1 : ℤ) ≤ |1 - 2 * a| := Int.one_le_abs hnz
    exact_mod_cast habs
  have hz_lb : 1 / (2 : ℝ) ^ (k + 2) ≤ Metric.infDist z (dyadicGrid k) :=
    hw₀_lb.trans ((mem_canonicalCoveringOperator_iff.mp hz).2 hw₀_ball)
  let u : ℝ := z * (2 : ℝ) ^ (k + 1)
  let a : ℤ := ⌊u + 1 / 2⌋
  have ha_le : (a : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have ha_lt : u + 1 / 2 < (a : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  have hz_ub : Metric.infDist z (dyadicGrid k) ≤ |u - (a : ℝ)| / (2 : ℝ) ^ (k + 1) := by
    have hay_mem : (a : ℝ) / (2 : ℝ) ^ (k + 1) ∈ dyadicGrid k := ⟨a, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hay_mem).trans_eq ?_
    rw [Real.dist_eq]
    have hsub : z - (a : ℝ) / (2 : ℝ) ^ (k + 1) = (u - (a : ℝ)) / (2 : ℝ) ^ (k + 1) := by
      simp only [u]
      field_simp
    rw [hsub, abs_div, abs_of_pos h2k1_pos]
  have habs_ge : 1 / 2 ≤ |u - (a : ℝ)| := by
    have hineq : 1 / (2 : ℝ) ^ (k + 2) ≤ |u - (a : ℝ)| / (2 : ℝ) ^ (k + 1) :=
      hz_lb.trans hz_ub
    rw [h2k2_eq] at hineq
    have hmul := (div_le_div_iff₀ (mul_pos zero_lt_two h2k1_pos) h2k1_pos).mp hineq
    nlinarith [h2k1_pos]
  have hu_eq : u - (a : ℝ) = -(1 / 2) := by
    rcases le_or_gt 0 (u - (a : ℝ)) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at habs_ge
      linarith
    · rw [abs_of_neg hneg] at habs_ge
      linarith
  refine ⟨2 * a - 1, ?_⟩
  have hz_eq : z = u / (2 : ℝ) ^ (k + 1) := by
    simp only [u]
    field_simp
  rw [hz_eq, h2k2_eq]
  push_cast
  field_simp
  linarith

/-- Sharpness of the ampleness assumption `F ⊆ closure (interior F)` in
`audet_bouchet_bourdin_covering_convergence`: on `ℝ`, there exist a continuous objective `J`, a
nonempty compact feasible set `F` failing ampleness, a constant feasible iterate sequence
`x k = 0`, and a nonempty dyadic trial history sequence `H` satisfying
`H k ∪ canonicalCoveringOperator (x k) (H k) ⊆ H (k + 1)` and
`IsMaxOn J (H (k + 1) ∩ F) (x (k + 1))` for all `k`, such that `0` is a cluster point of `x` that
is not a local maximizer of `J` on `F`. -/
theorem ampleness_necessary_counterexample :
    ∃ (F : Set ℝ) (J : ℝ → ℝ) (x : ℕ → ℝ) (H : ℕ → Set ℝ),
      Continuous J ∧
      F.Nonempty ∧
      IsCompact F ∧
      ¬ (F ⊆ closure (interior F)) ∧
      x 0 ∈ F ∧
      (H 0).Nonempty ∧
      (∀ k, H k ∪ canonicalCoveringOperator (x k) (H k) ⊆ H (k + 1)) ∧
      (∀ k, x (k + 1) ∈ H (k + 1) ∩ F ∧ IsMaxOn J (H (k + 1) ∩ F) (x (k + 1))) ∧
      MapClusterPt 0 Filter.atTop x ∧
      ¬ IsLocalMaxOn J F 0 := by
  let u : ℕ → ℝ := fun m ↦ (1 : ℝ) / (3 : ℝ) ^ (m + 1)
  let F : Set ℝ := Set.Icc (-2 : ℝ) 0 ∪ Set.range u
  let J : ℝ → ℝ := id
  let x : ℕ → ℝ := fun _ ↦ 0
  let H : ℕ → Set ℝ := dyadicGrid
  have hu_lim : Tendsto u Filter.atTop (𝓝 (0 : ℝ)) := by
    have hpow : Tendsto (fun m : ℕ ↦ ((1 / 3 : ℝ) ^ m)) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hshift : Tendsto (fun m : ℕ ↦ ((1 / 3 : ℝ) ^ (m + 1))) Filter.atTop (𝓝 (0 : ℝ)) :=
      hpow.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun m ↦ ?_
    simp [u]
  have h0F : (0 : ℝ) ∈ F := Or.inl ⟨by norm_num, le_rfl⟩
  have hF_compact : IsCompact F := by
    have heq : F = Set.Icc (-2 : ℝ) 0 ∪ insert (0 : ℝ) (Set.range u) := by
      ext z
      simp only [F, Set.mem_union, Set.mem_insert_iff, Set.mem_Icc]
      constructor
      · rintro (hz | hz)
        · exact Or.inl hz
        · exact Or.inr (Or.inr hz)
      · rintro (hz | rfl | hz)
        · exact Or.inl hz
        · exact Or.inl ⟨by norm_num, le_rfl⟩
        · exact Or.inr hz
    rw [heq]
    exact isCompact_Icc.union hu_lim.isCompact_insert_range
  have hF_not_ample : ¬ (F ⊆ closure (interior F)) := by
    intro hample
    have h13_mem : (1 / 3 : ℝ) ∈ F := Or.inr ⟨0, by norm_num [u]⟩
    have hiso : F ∩ Metric.ball (1 / 3 : ℝ) (1 / 9) ⊆ {(1 / 3 : ℝ)} := by
      rintro z ⟨hzF, hzB⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hzB
      rcases hzF with ⟨_, hz0⟩ | ⟨m, rfl⟩
      · linarith
      · rcases m with _ | m
        · norm_num [u]
        · have hpow : (9 : ℝ) ≤ (3 : ℝ) ^ (m + 1 + 1) := by
            calc
              (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
              _ ≤ (3 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hub : u (m + 1) ≤ 1 / 9 := by
            dsimp [u]
            exact one_div_le_one_div_of_le (by norm_num) hpow
          linarith
    have hcl := mem_closure_iff.mp (hample h13_mem) (Metric.ball (1 / 3 : ℝ) (1 / 9))
      Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
    obtain ⟨w, hwB, hwInt⟩ := hcl
    have hw_eq : w = 1 / 3 := Set.mem_singleton_iff.mp (hiso ⟨interior_subset hwInt, hwB⟩)
    obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hwInt)
    let δ : ℝ := min (ε / 2) (1 / 18)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hshift_F : w + δ ∈ F := interior_subset (hball_sub (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (by linarith)))
    have hshift_B : w + δ ∈ Metric.ball (1 / 3 : ℝ) (1 / 9) := by
      rw [Metric.mem_ball, Real.dist_eq, hw_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (by norm_num)
    have hshift_eq : w + δ = 1 / 3 := Set.mem_singleton_iff.mp (hiso ⟨hshift_F, hshift_B⟩)
    linarith
  refine ⟨F, J, x, H, continuous_id, ⟨0, h0F⟩, hF_compact, hF_not_ample, h0F,
    ⟨0, zero_mem_dyadicGrid 0⟩, ?_, ?_, ?_, ?_⟩
  · intro k
    exact Set.union_subset (dyadicGrid_subset_succ k)
      (canonicalCoveringOperator_zero_dyadicGrid_subset k)
  · intro k
    refine ⟨⟨zero_mem_dyadicGrid (k + 1), h0F⟩, ?_⟩
    rintro z ⟨⟨a, rfl⟩, hzF⟩
    rcases hzF with ⟨_, hz0⟩ | ⟨m, hm⟩
    · exact hz0
    · exfalso
      exact dyadic_ne_inv_three_pow a (k + 2) m hm.symm
  · exact tendsto_const_nhds.mapClusterPt
  · intro hloc
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
    obtain ⟨ε, hε, hmax⟩ := hloc
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim ε hε
    have huN_pos : 0 < u N := by dsimp [u]; positivity
    have huN_le : u N ≤ 0 := hmax (hN N le_rfl) (Or.inr ⟨N, rfl⟩)
    linarith

end Papers.arxiv_2510_01461
