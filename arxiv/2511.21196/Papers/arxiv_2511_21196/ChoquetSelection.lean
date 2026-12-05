/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2511_21196.ExPostPrivacy

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Measurable Choquet Barycentric Selector and Proposition 1 (Necessity)

This module constructs an unconditional measurable Choquet barycentric dilation kernel on compact
measure-convex subsets `M ⊆ Δ(Θ)` over a Polish Borel space `Θ` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), and deduces the necessity direction of Proposition 1
(`\label{prp:extreme_points}`, `pcs.tex`, lines 461–468 & Appendix A.2, lines 639–643) of
Zhang Xu and Wei Zhao, *Privacy-Constrained Signals* (`arXiv:2511.21196v1`):

1. **Kuratowski–Ryll-Nardzewski selection (`krn_selection_compactMetric`)**: Borel measurable
   selection for nonempty closed-valued correspondences into a compact metric space via dyadic
   closed-ball coverings and Cantor intersection.
2. **Countable separating test family and affine embedding**: embedding `M` affinely and
   homeomorphically onto a compact convex subset `C ⊆ (ℕ → ℝ)` mapping `exPostExtremePoints M`
   onto `Set.extremePoints ℝ C`.
3. **Strictly convex test functional `coordPsi` and extreme-point concentration**: maximizing
   `P ↦ ∫ y, coordPsi y.1 ∂P` over barycentric representations concentrates `P` on
   `Set.extremePoints ℝ C`.
4. **Measurable Choquet selector (`exists_choquet_dilation_kernel`) & Proposition 1
   (`ae_extremePoints_of_mem_frontier_exPostPermissibleSet`,
   `mem_frontier_exPostPermissibleSet_iff`)**: Borel measurable selector via upper semicontinuity
   of restricted suprema, pullback to `Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ)`, and
   full frontier equivalence `γ ∈ \overline{𝒫}_ℳ ↔ γ(ext ℳ) = 1`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_21196

/-! ### Kuratowski–Ryll-Nardzewski selection into compact metric spaces -/
section KRNSelection

private def krnNextIdx {X Y : Type*} [PseudoMetricSpace Y]
    (d : ℕ → Y) (r : ℕ → ℝ) (N : ℕ → ℕ) (Γ : X → Set Y)
    (dec : ∀ (k : ℕ) (t : ℕ → ℕ) (x : X),
      Decidable (∃ i < N k + 1,
        (Γ x ∩ ((⋂ j ∈ Finset.range k, Metric.closedBall (d (t j)) (r j)) ∩
          Metric.closedBall (d i) (r k))).Nonempty) ×
      DecidablePred fun i ↦ i < N k + 1 ∧
        (Γ x ∩ ((⋂ j ∈ Finset.range k, Metric.closedBall (d (t j)) (r j)) ∩
          Metric.closedBall (d i) (r k))).Nonempty)
    (k : ℕ) (t : ℕ → ℕ) (x : X) : ℕ :=
  let _ := (dec k t x).1
  let _ := (dec k t x).2
  let ballSet := ⋂ j ∈ Finset.range k, Metric.closedBall (d (t j)) (r j)
  if h : ∃ i < N k + 1, (Γ x ∩ (ballSet ∩ Metric.closedBall (d i) (r k))).Nonempty
  then Nat.find h else 0

private def krnSeq {X Y : Type*} [PseudoMetricSpace Y]
    (d : ℕ → Y) (r : ℕ → ℝ) (N : ℕ → ℕ) (Γ : X → Set Y)
    (dec : ∀ (k : ℕ) (t : ℕ → ℕ) (x : X),
      Decidable (∃ i < N k + 1,
        (Γ x ∩ ((⋂ j ∈ Finset.range k, Metric.closedBall (d (t j)) (r j)) ∩
          Metric.closedBall (d i) (r k))).Nonempty) ×
      DecidablePred fun i ↦ i < N k + 1 ∧
        (Γ x ∩ ((⋂ j ∈ Finset.range k, Metric.closedBall (d (t j)) (r j)) ∩
          Metric.closedBall (d i) (r k))).Nonempty) :
    ℕ → X → (ℕ → ℕ)
  | 0, _ => fun _ ↦ 0
  | k + 1, x =>
    Function.update (krnSeq d r N Γ dec k x) k
      (krnNextIdx d r N Γ dec k (krnSeq d r N Γ dec k x) x)

private lemma krn_selection_compactMetric {X Y : Type*}
    [MeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (Γ : X → Set Y) (h_ne : ∀ x, (Γ x).Nonempty) (h_closed : ∀ x, IsClosed (Γ x))
    (h_meas : ∀ F : Set Y, IsClosed F → MeasurableSet {x | (Γ x ∩ F).Nonempty}) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, f x ∈ Γ x := by
  classical
  by_cases hX : Nonempty X
  · have hY : Nonempty Y := (h_ne hX.some).nonempty
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
    let r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp only [r]; positivity
    have hcov : ∀ k : ℕ, ∃ N : ℕ,
        ∀ y : Y, ∃ i < N + 1, y ∈ Metric.closedBall (d i) (r k) := by
      intro k
      have huniv : Set.univ ⊆ ⋃ i : ℕ, Metric.ball (d i) (r k) := by
        intro y _
        obtain ⟨i, hi⟩ := hd.exists_dist_lt y (hr_pos k)
        exact Set.mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr hi⟩
      obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
        (fun i ↦ Metric.ball (d i) (r k)) (fun _ ↦ Metric.isOpen_ball) huniv
      refine ⟨S.sup id, fun y ↦ ?_⟩
      obtain ⟨i, hiS, hiy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
      exact ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hiS),
        Metric.ball_subset_closedBall hiy⟩
    choose N hN using hcov
    let ballSet : ℕ → (ℕ → ℕ) → Set Y := fun k t ↦
      ⋂ j ∈ Finset.range k, Metric.closedBall (d (t j)) (r j)
    have hballSet_closed : ∀ k t, IsClosed (ballSet k t) := fun k t ↦
      isClosed_biInter fun j _ ↦ Metric.isClosed_closedBall
    let dec : ∀ (k : ℕ) (t : ℕ → ℕ) (x : X),
        Decidable (∃ i < N k + 1,
          (Γ x ∩ ((⋂ j ∈ Finset.range k, Metric.closedBall (d (t j)) (r j)) ∩
            Metric.closedBall (d i) (r k))).Nonempty) ×
        DecidablePred fun i ↦ i < N k + 1 ∧
          (Γ x ∩ ((⋂ j ∈ Finset.range k, Metric.closedBall (d (t j)) (r j)) ∩
            Metric.closedBall (d i) (r k))).Nonempty :=
      fun _ _ _ ↦ ⟨inferInstance, inferInstance⟩
    let nextIdx : ℕ → (ℕ → ℕ) → X → ℕ := krnNextIdx d r N Γ dec
    let seq : ℕ → X → (ℕ → ℕ) := krnSeq d r N Γ dec
    have hseq_zero : ∀ x : X, seq 0 x = fun _ ↦ 0 := fun _ ↦ rfl
    have hseq_succ : ∀ (k : ℕ) (x : X),
        seq (k + 1) x = Function.update (seq k x) k (nextIdx k (seq k x) x) :=
      fun _ _ ↦ rfl
    have hseq_zero_ge : ∀ (m : ℕ) (x : X) (i : ℕ), m ≤ i → seq m x i = 0 := by
      intro m
      induction m with
      | zero => intro x _ _; simp [hseq_zero]
      | succ s ihs =>
        intro x i hi
        rw [hseq_succ, Function.update_of_ne (by omega : i ≠ s)]
        exact ihs x i (by omega)
    have hseq_eq_lt : ∀ (x : X) {j k : ℕ}, j < k → seq k x j = seq (j + 1) x j := by
      intro x j k hjk
      induction k with
      | zero => omega
      | succ m ih =>
        rcases eq_or_ne j m with rfl | hjm
        · simp only [seq, krnSeq]
        · rw [hseq_succ, Function.update_of_ne hjm]
          exact ih (by omega)
    have hball_eq : ∀ (x : X) (k : ℕ),
        ballSet k (seq k x) =
          ⋂ j ∈ Finset.range k, Metric.closedBall (d (seq (j + 1) x j)) (r j) := by
      intro x k
      ext y
      simp only [ballSet, Set.mem_iInter, Finset.mem_range]
      exact ⟨fun h j hj ↦ hseq_eq_lt x hj ▸ h j hj, fun h j hj ↦ hseq_eq_lt x hj ▸ h j hj⟩
    have h_nonempty_step : ∀ (x : X) (k : ℕ),
        (Γ x ∩ ballSet k (seq k x)).Nonempty ∧
          (k = 0 ∨ seq k x (k - 1) < N (k - 1) + 1) := by
      intro x k
      induction k with
      | zero =>
        refine ⟨?_, Or.inl rfl⟩
        have hb0 : ballSet 0 (seq 0 x) = Set.univ := by simp [ballSet]
        rw [hb0, Set.inter_univ]
        exact h_ne x
      | succ k ih =>
        obtain ⟨y₀, hy₀Γ, hy₀B⟩ := ih.1
        obtain ⟨i₀, hi₀_lt, hi₀_ball⟩ := hN k y₀
        have hex : ∃ i < N k + 1,
            (Γ x ∩ (ballSet k (seq k x) ∩ Metric.closedBall (d i) (r k))).Nonempty :=
          ⟨i₀, hi₀_lt, ⟨y₀, hy₀Γ, hy₀B, hi₀_ball⟩⟩
        have hfind_lt : nextIdx k (seq k x) x < N k + 1 := by
          dsimp only [nextIdx, krnNextIdx]
          split_ifs with h'
          · exact (Nat.find_spec h').1
          · exact False.elim (h' hex)
        have hfind_ne :
            (Γ x ∩ (ballSet k (seq k x) ∩
              Metric.closedBall (d (nextIdx k (seq k x) x)) (r k))).Nonempty := by
          dsimp only [nextIdx, krnNextIdx]
          split_ifs with h'
          · exact (Nat.find_spec h').2
          · exact False.elim (h' hex)
        have h_upd_k : seq (k + 1) x k = nextIdx k (seq k x) x := by
          rw [hseq_succ, Function.update_self]
        have hball_succ : ballSet (k + 1) (seq (k + 1) x) =
            ballSet k (seq k x) ∩ Metric.closedBall (d (nextIdx k (seq k x) x)) (r k) := by
          rw [hball_eq x (k + 1), hball_eq x k]
          ext y
          simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
          constructor
          · intro h
            exact ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h_upd_k ▸ h k (Nat.lt_succ_self k)⟩
          · rintro ⟨h1, h2⟩ j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact h1 j hlt
            · rwa [h_upd_k]
        rw [hball_succ]
        refine ⟨hfind_ne, Or.inr ?_⟩
        simpa [h_upd_k] using hfind_lt
    let idxFun : ℕ → X → ℕ := fun k x ↦ seq (k + 1) x k
    have h_meas_seq : ∀ (k : ℕ) (t : ℕ → ℕ), MeasurableSet {x : X | seq k x = t} := by
      intro k
      induction k with
      | zero =>
        intro t
        by_cases ht : t = fun _ ↦ 0
        · subst ht
          have huniv : {x : X | seq 0 x = fun _ ↦ 0} = Set.univ := by
            ext x; simp [hseq_zero]
          rw [huniv]
          exact MeasurableSet.univ
        · have hemp : {x : X | seq 0 x = t} = ∅ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rw [hseq_zero]
            exact fun h ↦ ht h.symm
          rw [hemp]
          exact MeasurableSet.empty
      | succ k ih =>
        intro t
        let tPrev : ℕ → ℕ := Function.update t k 0
        have h_next_meas : Measurable (nextIdx k tPrev) := by
          refine measurable_to_nat fun y ↦ ?_
          let m : ℕ := nextIdx k tPrev y
          change MeasurableSet {x : X | nextIdx k tPrev x = m}
          let P : ℕ → Set X := fun i ↦
            {x | (Γ x ∩ (ballSet k tPrev ∩ Metric.closedBall (d i) (r k))).Nonempty}
          have hP_meas : ∀ i, MeasurableSet (P i) := fun i ↦
            h_meas _ ((hballSet_closed k tPrev).inter Metric.isClosed_closedBall)
          by_cases hm0 : m = 0
          · have h_eq_set : {x : X | nextIdx k tPrev x = m} =
                P 0 ∪ (⋂ i ∈ Finset.range (N k + 1), (P i)ᶜ) := by
              ext x
              simp only [hm0, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter,
                Finset.mem_range, Set.mem_compl_iff, P]
              dsimp only [nextIdx, krnNextIdx]
              split_ifs with hex
              · rw [Nat.find_eq_iff]
                refine ⟨fun ⟨⟨_, hp0⟩, _⟩ ↦ Or.inl hp0, ?_⟩
                rintro (hp0 | hnone)
                · exact ⟨⟨Nat.zero_lt_succ _, hp0⟩, fun j hj _ ↦ by omega⟩
                · obtain ⟨i, hi, hpi⟩ := hex
                  exact False.elim (hnone i hi hpi)
              · simp only [true_iff]
                exact Or.inr fun i hi hpi ↦ hex ⟨i, hi, hpi⟩
            rw [h_eq_set]
            exact (hP_meas 0).union (Finset.measurableSet_biInter _ fun i _ ↦ (hP_meas i).compl)
          · by_cases hm : m < N k + 1
            · have h_eq_set : {x : X | nextIdx k tPrev x = m} =
                  P m \ ⋃ j ∈ Finset.range m, P j := by
                ext x
                simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, P]
                dsimp only [nextIdx, krnNextIdx]
                split_ifs with hex
                · rw [Nat.find_eq_iff]
                  refine ⟨fun ⟨⟨_, hpm⟩, hmin⟩ ↦ ⟨hpm, fun ⟨j, hj, hpj⟩ ↦
                    hmin j hj ⟨lt_trans hj hm, hpj⟩⟩,
                    fun ⟨hpm, hmin⟩ ↦ ⟨⟨hm, hpm⟩, fun j hj ⟨_, hpj⟩ ↦ hmin ⟨j, hj, hpj⟩⟩⟩
                · constructor
                  · intro h0; omega
                  · rintro ⟨hpm, _⟩; exact False.elim (hex ⟨m, hm, hpm⟩)
              rw [h_eq_set]
              exact (hP_meas m).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hP_meas j)
            · have h_eq_set : {x : X | nextIdx k tPrev x = m} = ∅ := by
                ext x
                simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                dsimp only [nextIdx, krnNextIdx]
                split_ifs with hex
                · have hlt : Nat.find hex < N k + 1 := (Nat.find_spec hex).1
                  omega
                · omega
              rw [h_eq_set]
              exact MeasurableSet.empty
        by_cases ht_tail : ∀ j ≥ k + 1, t j = 0
        · have h_decomp : {x : X | seq (k + 1) x = t} =
              {x : X | seq k x = tPrev} ∩ {x : X | nextIdx k tPrev x = t k} := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
            constructor
            · intro heq
              have hprev : seq k x = tPrev := by
                ext j
                rcases eq_or_ne j k with rfl | hjk
                · simp [tPrev, Function.update_self, hseq_zero_ge j x j le_rfl]
                · have h1 := congrFun heq j
                  rw [hseq_succ, Function.update_of_ne hjk] at h1
                  simpa [tPrev, Function.update_of_ne hjk] using h1
              refine ⟨hprev, ?_⟩
              rw [← hprev]
              have h1 := congrFun heq k
              rw [hseq_succ, Function.update_self] at h1
              exact h1
            · rintro ⟨hprev, hnext⟩
              ext j
              rw [hseq_succ]
              rcases eq_or_ne j k with rfl | hjk
              · rw [Function.update_self, hprev, hnext]
              · rw [Function.update_of_ne hjk, hprev]
                simp [tPrev, Function.update_of_ne hjk]
          rw [h_decomp]
          exact (ih tPrev).inter (h_next_meas (measurableSet_singleton _))
        · have hemp : {x : X | seq (k + 1) x = t} = ∅ := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro heq
            apply ht_tail
            intro j hj
            rw [← heq]
            exact hseq_zero_ge (k + 1) x j hj
          rw [hemp]
          exact MeasurableSet.empty
    have h_meas_idx : ∀ k : ℕ, Measurable (idxFun k) := by
      intro k
      refine measurable_to_nat fun y ↦ ?_
      let m : ℕ := idxFun k y
      change MeasurableSet {x : X | idxFun k x = m}
      let Valid : Set (ℕ → ℕ) :=
        {t | (∀ j ≤ k, t j < N j + 1) ∧ (∀ j > k, t j = 0) ∧ t k = m}
      have hValid_fin : Valid.Finite := by
        let φ : (∀ j : Fin (k + 1), Fin (N j.1 + 1)) → (ℕ → ℕ) := fun g n ↦
          if hn : n < k + 1 then (g ⟨n, hn⟩).1 else 0
        refine (Set.finite_range φ).subset ?_
        rintro t ⟨h1, h2, _⟩
        refine ⟨fun j ↦ ⟨t j.1, h1 j.1 (Nat.le_of_lt_succ j.2)⟩, ?_⟩
        ext n
        simp only [φ]
        split_ifs with hn
        · rfl
        · exact (h2 n (by omega)).symm
      have h_eq_biUnion :
          {x : X | idxFun k x = m} = ⋃ t ∈ Valid, {x : X | seq (k + 1) x = t} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        constructor
        · intro hm
          refine ⟨seq (k + 1) x, ⟨?_, ?_, hm⟩, rfl⟩
          · intro j hj
            rcases Nat.eq_or_lt_of_le hj with rfl | hlt
            · obtain ⟨_, hbound⟩ := h_nonempty_step x (j + 1)
              rcases hbound with h0 | hlt'
              · omega
              · simpa using hlt'
            · rw [hseq_eq_lt x (Nat.lt_succ_of_lt hlt)]
              obtain ⟨_, hbound⟩ := h_nonempty_step x (j + 1)
              rcases hbound with h0 | hlt'
              · omega
              · simpa using hlt'
          · intro j hj
            exact hseq_zero_ge (k + 1) x j (by omega)
        · rintro ⟨t, ⟨_, _, htk⟩, rfl⟩
          exact htk
      rw [h_eq_biUnion]
      exact hValid_fin.measurableSet_biUnion fun t _ ↦ h_meas_seq (k + 1) t
    let K_seq : X → ℕ → Set Y := fun x k ↦ Γ x ∩ ballSet k (seq k x)
    have hK_nonempty : ∀ x k, (K_seq x k).Nonempty := fun x k ↦ (h_nonempty_step x k).1
    have hK_closed : ∀ x k, IsClosed (K_seq x k) := fun x k ↦
      (h_closed x).inter (hballSet_closed k (seq k x))
    have hK_anti : ∀ x i, K_seq x (i + 1) ⊆ K_seq x i := by
      intro x i
      refine Set.inter_subset_inter_right _ ?_
      rw [hball_eq x (i + 1), hball_eq x i]
      intro y hy
      simp only [Set.mem_iInter, Finset.mem_range] at hy ⊢
      exact fun j hj ↦ hy j (Nat.lt_succ_of_lt hj)
    have h_iInter_ne : ∀ x, (⋂ k : ℕ, K_seq x k).Nonempty := fun x ↦
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (K_seq x) (hK_anti x) (hK_nonempty x) (hK_closed x 0).isCompact (hK_closed x)
    let f : X → Y := fun x ↦ (h_iInter_ne x).some
    have hf_mem : ∀ x, f x ∈ Γ x := fun x ↦
      ((Set.mem_iInter.mp (h_iInter_ne x).some_mem) 0).1
    have hf_tendsto : ∀ x, Tendsto (fun k ↦ d (idxFun k x)) atTop (𝓝 (f x)) := by
      intro x
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h_pow : Tendsto r atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      filter_upwards [(tendsto_order.1 h_pow).2 ε hε] with k hk
      have h_in_ball : f x ∈ Metric.closedBall (d (idxFun k x)) (r k) := by
        have h_in_k1 := ((Set.mem_iInter.mp (h_iInter_ne x).some_mem) (k + 1)).2
        rw [hball_eq x (k + 1)] at h_in_k1
        exact Set.mem_iInter₂.mp h_in_k1 k (Finset.mem_range.mpr (Nat.lt_succ_self k))
      rw [Metric.mem_closedBall, dist_comm] at h_in_ball
      exact lt_of_le_of_lt h_in_ball hk
    have hf_meas : Measurable f :=
      measurable_of_tendsto_metrizable (fun k ↦ Measurable.of_discrete.comp (h_meas_idx k))
        (tendsto_pi_nhds.mpr hf_tendsto)
    exact ⟨f, hf_meas, hf_mem⟩
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨fun x ↦ isEmptyElim x, measurable_of_countable _, fun x ↦ isEmptyElim x⟩

end KRNSelection

/-! ### Countable point-separating test family and affine embedding into `ℕ → ℝ` -/

section CountableEmbedding

private def ballApproxOne {Θ : Type*} [PseudoMetricSpace Θ] (d : ℕ → Θ)
    (p : ℕ × {r : ℚ // 0 < r}) (m : ℕ) (x : Θ) : ℝ :=
  max 0 (min 1 (((m : ℝ) + 1) * ((p.2.1 : ℝ) - dist x (d p.1))))

private lemma continuous_ballApproxOne {Θ : Type*} [PseudoMetricSpace Θ] (d : ℕ → Θ)
    (p : ℕ × {r : ℚ // 0 < r}) (m : ℕ) :
    Continuous (ballApproxOne d p m) := by
  unfold ballApproxOne
  fun_prop

private lemma ballApproxOne_mem_Icc {Θ : Type*} [PseudoMetricSpace Θ] (d : ℕ → Θ)
    (p : ℕ × {r : ℚ // 0 < r}) (m : ℕ) (x : Θ) :
    0 ≤ ballApproxOne d p m x ∧ ballApproxOne d p m x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma tendsto_ballApproxOne_of_mem {Θ : Type*} [PseudoMetricSpace Θ] (d : ℕ → Θ)
    (p : ℕ × {r : ℚ // 0 < r}) {x : Θ} (hx : x ∈ Metric.ball (d p.1) (p.2.1 : ℝ)) :
    Tendsto (fun m ↦ ballApproxOne d p m x) atTop (𝓝 1) := by
  rw [Metric.mem_ball] at hx
  have hdiff : 0 < (p.2.1 : ℝ) - dist x (d p.1) := sub_pos.mpr hx
  have h_lin : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * ((p.2.1 : ℝ) - dist x (d p.1)))
      atTop atTop :=
    Filter.Tendsto.atTop_mul_const hdiff
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ ((m : ℝ) + 1) * ((p.2.1 : ℝ) - dist x (d p.1)) :=
    tendsto_atTop.mp h_lin 1
  exact (tendsto_const_nhds.congr' (hev.mono fun m hm ↦ by
    simp [ballApproxOne, min_eq_left hm]))

private lemma ballApproxOne_eq_zero_of_notMem {Θ : Type*} [PseudoMetricSpace Θ] (d : ℕ → Θ)
    (p : ℕ × {r : ℚ // 0 < r}) {x : Θ} (hx : x ∉ Metric.ball (d p.1) (p.2.1 : ℝ)) (m : ℕ) :
    ballApproxOne d p m x = 0 := by
  rw [Metric.mem_ball, not_lt] at hx
  have hdiff : ((m : ℝ) + 1) * ((p.2.1 : ℝ) - dist x (d p.1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)
  exact max_eq_left ((min_le_right _ _).trans hdiff)

private lemma prod_ballApproxOne_mem_Icc {Θ : Type*} [PseudoMetricSpace Θ] (d : ℕ → Θ)
    (s : Finset (ℕ × {r : ℚ // 0 < r})) (m : ℕ) (x : Θ) :
    0 ≤ ∏ p ∈ s, ballApproxOne d p m x ∧ ∏ p ∈ s, ballApproxOne d p m x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨ha0, ha1⟩ := ballApproxOne_mem_Icc d a m x
    exact ⟨mul_nonneg ha0 ih.1,
      (mul_le_mul_of_nonneg_left ih.2 ha0).trans (by simpa using ha1)⟩

private def ballApproxBCF {Θ : Type*} [PseudoMetricSpace Θ] (d : ℕ → Θ)
    (s : Finset (ℕ × {r : ℚ // 0 < r})) (m : ℕ) : BoundedContinuousFunction Θ ℝ where
  toFun x := ∏ p ∈ s, ballApproxOne d p m x
  continuous_toFun := by
    have hcont : ∀ p ∈ s, Continuous (ballApproxOne d p m) := fun p _ ↦
      continuous_ballApproxOne d p m
    fun_prop
  map_bounded' := by
    refine ⟨1, fun x y ↦ ?_⟩
    obtain ⟨hx0, hx1⟩ := prod_ballApproxOne_mem_Icc d s m x
    obtain ⟨hy0, hy1⟩ := prod_ballApproxOne_mem_Icc d s m y
    rw [Real.dist_eq, abs_le]; constructor <;> linarith

private lemma norm_ballApproxBCF_le_one {Θ : Type*} [PseudoMetricSpace Θ] (d : ℕ → Θ)
    (s : Finset (ℕ × {r : ℚ // 0 < r})) (m : ℕ) :
    ‖ballApproxBCF d s m‖ ≤ 1 := by
  rw [BoundedContinuousFunction.norm_le zero_le_one]
  intro x
  simp only [ballApproxBCF, BoundedContinuousFunction.coe_mk, Real.norm_eq_abs]
  obtain ⟨hx0, hx1⟩ := prod_ballApproxOne_mem_Icc d s m x
  rwa [abs_of_nonneg hx0]

private lemma tendsto_integral_ballApproxBCF {Θ : Type*}
    [MeasurableSpace Θ] [PseudoMetricSpace Θ] [BorelSpace Θ]
    (d : ℕ → Θ) (s : Finset (ℕ × {r : ℚ // 0 < r})) (ν : ProbabilityMeasure Θ) :
    Tendsto (fun m ↦ ∫ x, ballApproxBCF d s m x ∂(ν : Measure Θ)) atTop
      (𝓝 ((ν : Measure Θ).real (⋂ p ∈ s, Metric.ball (d p.1) (p.2.1 : ℝ)))) := by
  classical
  have h_ptwise : ∀ x : Θ,
      Tendsto (fun m ↦ ballApproxBCF d s m x) atTop
        (𝓝 ((⋂ p ∈ s, Metric.ball (d p.1) (p.2.1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x)) := by
    intro x
    by_cases hx : x ∈ ⋂ p ∈ s, Metric.ball (d p.1) (p.2.1 : ℝ)
    · rw [Set.indicator_of_mem hx]
      simp only [ballApproxBCF, BoundedContinuousFunction.coe_mk]
      have h_each : ∀ p ∈ s, Tendsto (fun m ↦ ballApproxOne d p m x) atTop (𝓝 1) := fun p hp ↦
        tendsto_ballApproxOne_of_mem d p (Set.mem_iInter₂.mp hx p hp)
      have h_prod : ∀ (T : Finset (ℕ × {r : ℚ // 0 < r})),
          (∀ p ∈ T, Tendsto (fun m ↦ ballApproxOne d p m x) atTop (𝓝 1)) →
          Tendsto (fun m ↦ ∏ p ∈ T, ballApproxOne d p m x) atTop (𝓝 1) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert a T' ha ih =>
          intro hT
          simp_rw [Finset.prod_insert ha]
          simpa using (hT a (Finset.mem_insert_self a T')).mul
            (ih fun p hp ↦ hT p (Finset.mem_insert_of_mem hp))
      exact h_prod s h_each
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_iInter, not_forall] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      have h_zero : (fun m ↦ ballApproxBCF d s m x) = fun _ ↦ 0 := by
        ext m
        simp only [ballApproxBCF, BoundedContinuousFunction.coe_mk]
        exact Finset.prod_eq_zero hp (ballApproxOne_eq_zero_of_notMem d p hxp m)
      rw [h_zero]
      exact tendsto_const_nhds
  let B : Set Θ := ⋂ p ∈ s, Metric.ball (d p.1) (p.2.1 : ℝ)
  have hB_meas : MeasurableSet B :=
    Finset.measurableSet_biInter s fun p _ ↦ Metric.isOpen_ball.measurableSet
  have h_lim := tendsto_integral_of_dominated_convergence (μ := (ν : Measure Θ))
    (fun _ ↦ (1 : ℝ))
    (fun m ↦ (ballApproxBCF d s m).continuous.aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun m ↦ Filter.Eventually.of_forall fun x ↦
      ((ballApproxBCF d s m).norm_coe_le_norm x).trans (norm_ballApproxBCF_le_one d s m))
    (Filter.Eventually.of_forall h_ptwise)
  have h_ind : ∫ x, B.indicator (fun _ ↦ (1 : ℝ)) x ∂(ν : Measure Θ) =
      (ν : Measure Θ).real B := integral_indicator_one hB_meas
  rwa [h_ind] at h_lim

private lemma eq_of_forall_integral_ballApproxBCF_eq {Θ : Type*}
    [MeasurableSpace Θ] [MetricSpace Θ] [BorelSpace Θ]
    (d : ℕ → Θ) (hd : DenseRange d) {ν₁ ν₂ : ProbabilityMeasure Θ}
    (h_eq : ∀ (s : Finset (ℕ × {r : ℚ // 0 < r})) (m : ℕ),
      ∫ x, ballApproxBCF d s m x ∂(ν₁ : Measure Θ) =
        ∫ x, ballApproxBCF d s m x ∂(ν₂ : Measure Θ)) :
    ν₁ = ν₂ := by
  let piFam : Set (Set Θ) :=
    {B | ∃ s : Finset (ℕ × {r : ℚ // 0 < r}), B = ⋂ p ∈ s, Metric.ball (d p.1) (p.2.1 : ℝ)}
  have h_pi : IsPiSystem piFam := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ _
    refine ⟨s₁ ∪ s₂, ?_⟩
    ext x
    simp [Finset.mem_union, or_imp, forall_and]
  have h_gen : (inferInstance : MeasurableSpace Θ) = MeasurableSpace.generateFrom piFam := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [BorelSpace.measurable_eq (α := Θ)]
      refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
      let Good : Set (ℕ × {r : ℚ // 0 < r}) :=
        {p | Metric.ball (d p.1) (p.2.1 : ℝ) ⊆ U}
      have hU_union : U = ⋃ p ∈ Good, Metric.ball (d p.1) (p.2.1 : ℝ) := by
        ext x
        simp only [Set.mem_iUnion, exists_prop, Good, Set.mem_ofPred_eq]
        constructor
        · intro hxU
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU x hxU
          obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (half_pos hδ_pos)
          have hq_q : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos
          obtain ⟨k, hk⟩ := hd.exists_dist_lt x hq_pos
          refine ⟨⟨k, ⟨q, hq_q⟩⟩, ?_, Metric.mem_ball.mpr hk⟩
          intro y hy
          apply hδ_sub
          rw [Metric.mem_ball] at hy ⊢
          calc dist y x ≤ dist y (d k) + dist (d k) x := dist_triangle _ _ _
            _ < (q : ℝ) + (q : ℝ) := add_lt_add hy (by simpa [dist_comm] using hk)
            _ < δ := by linarith
        · rintro ⟨p, hp_sub, hxp⟩
          exact hp_sub hxp
      rw [hU_union]
      refine MeasurableSet.biUnion (Set.to_countable Good) fun p _ ↦ ?_
      exact MeasurableSpace.measurableSet_generateFrom ⟨{p}, by simp⟩
    · rintro _ ⟨s, rfl⟩
      exact Finset.measurableSet_biInter s fun p _ ↦ Metric.isOpen_ball.measurableSet
  have h_agree : ∀ B ∈ piFam, (ν₁ : Measure Θ) B = (ν₂ : Measure Θ) B := by
    rintro _ ⟨s, rfl⟩
    let B : Set Θ := ⋂ p ∈ s, Metric.ball (d p.1) (p.2.1 : ℝ)
    have h1 := tendsto_integral_ballApproxBCF d s ν₁
    have h2 := tendsto_integral_ballApproxBCF d s ν₂
    simp_rw [h_eq s] at h1
    have hreal : (ν₁ : Measure Θ).real B = (ν₂ : Measure Θ).real B :=
      tendsto_nhds_unique h1 h2
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν₁ : Measure Θ) B),
      ← ENNReal.ofReal_toReal (measure_ne_top (ν₂ : Measure Θ) B)]
    exact congrArg ENNReal.ofReal hreal
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_generate_finite piFam h_gen h_pi h_agree (by simp)

end CountableEmbedding

/-! ### Affine homeomorphic embedding and strictly convex test functional on `C ⊆ (ℕ → ℝ)` -/

section CompactConvexEmbedding

private def coordPsi (y : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, (1 / 2 : ℝ) ^ m * (y m) ^ 2

private lemma coordPsi_term_le {x : ℝ} (hx : |x| ≤ 1) (m : ℕ) :
    (1 / 2 : ℝ) ^ m * x ^ 2 ≤ (1 / 2 : ℝ) ^ m := by
  have hx2 : x ^ 2 ≤ 1 := by
    have h1 : |x| ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using hx)
    simpa [sq_abs] using h1
  calc (1 / 2 : ℝ) ^ m * x ^ 2 ≤ (1 / 2 : ℝ) ^ m * 1 :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
    _ = (1 / 2 : ℝ) ^ m := mul_one _

private lemma summable_coordPsi {y : ℕ → ℝ} (hy : ∀ m, |y m| ≤ 1) :
    Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (y m) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ coordPsi_term_le (hy m) m)
    summable_geometric_two

private lemma continuousOn_coordPsi {C : Set (ℕ → ℝ)} (hC_bdd : ∀ y ∈ C, ∀ m, |y m| ≤ 1) :
    ContinuousOn coordPsi C := by
  refine continuousOn_tsum (u := fun m : ℕ ↦ (1 / 2 : ℝ) ^ m)
    (fun m ↦ ((continuous_const.mul ((continuous_apply m).pow 2))).continuousOn)
    summable_geometric_two fun m y hy ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact coordPsi_term_le (hC_bdd y hy m) m

private lemma coordPsi_nonneg (y : ℕ → ℝ) : 0 ≤ coordPsi y :=
  tsum_nonneg fun _ ↦ by positivity

private lemma coordPsi_le_two {y : ℕ → ℝ} (hy : ∀ m, |y m| ≤ 1) :
    coordPsi y ≤ 2 :=
  ((summable_coordPsi hy).tsum_le_tsum (fun m ↦ coordPsi_term_le (hy m) m)
    summable_geometric_two).trans_eq tsum_geometric_two

private lemma coordPsi_midpoint_lt {y z : ℕ → ℝ}
    (hy : ∀ m, |y m| ≤ 1) (hz : ∀ m, |z m| ≤ 1) (hne : y ≠ z) :
    coordPsi ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) <
      (1 / 2 : ℝ) * coordPsi y + (1 / 2 : ℝ) * coordPsi z := by
  have hyz : ∀ m, |((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) m| ≤ 1 := fun m ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |(1 / 2 : ℝ) * y m + (1 / 2 : ℝ) * z m|
        ≤ |(1 / 2 : ℝ) * y m| + |(1 / 2 : ℝ) * z m| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |y m| + (1 / 2 : ℝ) * |z m| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by
          gcongr
          · exact hy m
          · exact hz m
      _ = 1 := by norm_num
  have hs_y : Summable fun m : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * (y m) ^ 2) :=
    (summable_coordPsi hy).mul_left _
  have hs_z : Summable fun m : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * (z m) ^ 2) :=
    (summable_coordPsi hz).mul_left _
  rw [coordPsi, coordPsi, coordPsi,
    ← (summable_coordPsi hy).tsum_mul_left,
    ← (summable_coordPsi hz).tsum_mul_left, ← hs_y.tsum_add hs_z]
  have hex : ∃ m : ℕ, y m ≠ z m := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨m₀, hm₀⟩ := hex
  refine (summable_coordPsi hyz).tsum_lt_tsum (i := m₀) (fun m ↦ ?_) ?_ (hs_y.add hs_z)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hid : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * (y m) ^ 2) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * (z m) ^ 2) -
        (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) * y m + (1 / 2 : ℝ) * z m) ^ 2 =
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m * (y m - z m) ^ 2 := by ring
    have hnonneg : 0 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m * (y m - z m) ^ 2 := by positivity
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hid : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m₀ * (y m₀) ^ 2) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m₀ * (z m₀) ^ 2) -
        (1 / 2 : ℝ) ^ m₀ * ((1 / 2 : ℝ) * y m₀ + (1 / 2 : ℝ) * z m₀) ^ 2 =
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m₀ * (y m₀ - z m₀) ^ 2 := by ring
    have hpos : 0 < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m₀ * (y m₀ - z m₀) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hm₀))
    linarith

private lemma coordPsi_midpoint_le {y z : ℕ → ℝ}
    (hy : ∀ m, |y m| ≤ 1) (hz : ∀ m, |z m| ≤ 1) :
    coordPsi ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) ≤
      (1 / 2 : ℝ) * coordPsi y + (1 / 2 : ℝ) * coordPsi z := by
  by_cases hyz : y = z
  · subst hyz
    have hhalf : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by ext m; simp; ring
    rw [hhalf]
    linarith
  · exact (coordPsi_midpoint_lt hy hz hyz).le

private lemma continuousLinearMap_pi_nat_real_eq_sum (l : (ℕ → ℝ) →L[ℝ] ℝ) :
    ∃ S : Finset ℕ, ∀ v : ℕ → ℝ, l v = ∑ n ∈ S, v n * l (Pi.single n 1) := by
  classical
  have h0 : l 0 = 0 := map_zero l
  have h_nhds : l ⁻¹' Metric.ball 0 1 ∈ nhds (0 : ℕ → ℝ) :=
    (Metric.isOpen_ball.preimage l.continuous).mem_nhds (by simp [h0])
  rw [nhds_pi, Filter.mem_pi] at h_nhds
  rcases h_nhds with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
  let S : Finset ℕ := hI_fin.toFinset
  have h_zero_of_eq_zero : ∀ w : ℕ → ℝ, (∀ n ∈ S, w n = 0) → l w = 0 := by
    intro w hw
    by_contra hlw
    have h_scale : ∀ c : ℝ, |l (c • w)| < 1 := by
      intro c
      have hmem : c • w ∈ l ⁻¹' Metric.ball 0 1 := by
        refine ht_sub fun n hn ↦ ?_
        have hnS : n ∈ S := hI_fin.mem_toFinset.mpr hn
        have hcw0 : (c • w) n = 0 := by simp [hw n hnS]
        rw [hcw0]
        exact mem_of_mem_nhds (ht_nhds n)
      simpa [Real.dist_eq] using hmem
    have h_big := h_scale (2 / l w)
    rw [map_smul, smul_eq_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      div_mul_cancel₀ _ (abs_ne_zero.mpr hlw)] at h_big
    linarith
  refine ⟨S, fun v ↦ ?_⟩
  let r : ℕ → ℝ := v - ∑ n ∈ S, v n • Pi.single n (1 : ℝ)
  have hr_zero : ∀ m ∈ S, r m = 0 := by
    intro m hm
    simp only [r, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [Pi.single_eq_of_ne (Ne.symm hnm)])
      (fun hm' ↦ False.elim (hm' hm)), Pi.single_eq_same, mul_one, sub_self]
  have hlr : l r = 0 := h_zero_of_eq_zero r hr_zero
  have hv_eq : v = r + ∑ n ∈ S, v n • Pi.single n (1 : ℝ) := by simp [r]
  nth_rewrite 1 [hv_eq]
  rw [map_add, hlr, zero_add, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma barycenter_pi_nat_mem_of_isCompact_convex
    {C : Set (ℕ → ℝ)} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (P : ProbabilityMeasure C) :
    (fun m : ℕ ↦ ∫ y : C, y.1 m ∂(P : Measure C)) ∈ C := by
  let b : ℕ → ℝ := fun m ↦ ∫ y : C, y.1 m ∂(P : Measure C)
  by_contra hb_not
  obtain ⟨l, u, hl_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point hC_conv hC_comp.isClosed hb_not
  obtain ⟨S, hl_sum⟩ := continuousLinearMap_pi_nat_real_eq_sum l
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_comp
  have h_int_coord : ∀ m : ℕ, Integrable (fun y : C ↦ y.1 m) (P : Measure C) := fun m ↦
    ((continuous_apply m).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlb : l b = ∫ y : C, l y.1 ∂(P : Measure C) := by
    have h_sum_int : ∀ T : Finset ℕ,
        ∑ n ∈ T, b n * l (Pi.single n 1) =
          ∫ y : C, ∑ n ∈ T, y.1 n * l (Pi.single n 1) ∂(P : Measure C) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T' ha ih =>
        simp_rw [Finset.sum_insert ha]
        have h_int_T' :
            Integrable (fun y : C ↦ ∑ n ∈ T', y.1 n * l (Pi.single n 1)) (P : Measure C) := by
          have hcont : Continuous fun y : C ↦ ∑ n ∈ T', y.1 n * l (Pi.single n 1) := by
            have : ∀ n ∈ T', Continuous fun y : C ↦ y.1 n * l (Pi.single n 1) := fun n _ ↦
              ((continuous_apply n).comp continuous_subtype_val).mul continuous_const
            fun_prop
          exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have h_add := integral_add ((h_int_coord a).mul_const (l (Pi.single a 1))) h_int_T'
        rw [h_add, integral_mul_const, ih]
    rw [hl_sum b, h_sum_int S]
    congr 1
    exact funext fun y ↦ (hl_sum y.1).symm
  have h_int_l : Integrable (fun y : C ↦ l y.1) (P : Measure C) :=
    (l.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_le_u : ∫ y : C, l y.1 ∂(P : Measure C) ≤ u := by
    calc ∫ y : C, l y.1 ∂(P : Measure C)
        ≤ ∫ _ : C, u ∂(P : Measure C) :=
          integral_mono h_int_l (integrable_const u) fun y ↦ (hl_lt y.1 y.2).le
      _ = u := by simp [Measure.real]
  linarith [hlb, hu_lt, h_le_u]

private lemma compl_extremePoints_eq_iUnion_midpoint
    {C : Set (ℕ → ℝ)} (hC_conv : Convex ℝ C) :
    let _ : MetricSpace (ℕ → ℝ) := TopologicalSpace.metrizableSpaceMetric (ℕ → ℝ)
    C \ Set.extremePoints ℝ C =
      ⋃ n : ℕ, {x ∈ C | ∃ y ∈ C, ∃ z ∈ C,
        1 / ((n : ℝ) + 1) ≤ dist y z ∧ x = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z} := by
  let _ : MetricSpace (ℕ → ℝ) := TopologicalSpace.metrizableSpaceMetric (ℕ → ℝ)
  ext x
  simp only [Set.mem_sdiff, Set.extremePoints, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hxC, hnot⟩
    simp only [not_and, not_forall] at hnot
    have hnot' := hnot hxC
    push Not at hnot'
    obtain ⟨x₁, hx₁C, x₂, hx₂C, hx_seg, hx₁_ne⟩ := hnot'
    rw [openSegment_eq_image'] at hx_seg
    rcases hx_seg with ⟨t, ⟨ht0, ht1⟩, htx⟩
    have hx_comb : (1 - t) • x₁ + t • x₂ = x := by
      dsimp only at htx; rw [← htx, sub_smul, one_smul, smul_sub]; abel
    have hx₁_ne_x₂ : x₁ ≠ x₂ := fun heq ↦ hx₁_ne <| by
      subst heq; simpa [← add_smul] using hx_comb
    let δ : ℝ := min (1 - t) t
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht1) ht0
    let y : ℕ → ℝ := (1 - t + δ) • x₁ + (t - δ) • x₂
    let z : ℕ → ℝ := (1 - t - δ) • x₁ + (t + δ) • x₂
    have hyC : y ∈ C :=
      hC_conv hx₁C hx₂C (by linarith) (by linarith [min_le_right (1 - t) t]) (by ring)
    have hzC : z ∈ C :=
      hC_conv hx₁C hx₂C (by linarith [min_le_left (1 - t) t]) (by linarith) (by ring)
    have h_mid : x = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z := by
      rw [← hx_comb]; ext m; simp only [y, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hy_ne_z : y ≠ z := fun heq ↦ by
      have hdiff : y - z = 0 := sub_eq_zero.mpr heq
      have hdiff_eq : y - z = (2 * δ) • (x₁ - x₂) := by
        ext m; simp only [y, z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdiff_eq, smul_eq_zero] at hdiff
      rcases hdiff with h2δ | h12
      · linarith
      · exact hx₁_ne_x₂ (sub_eq_zero.mp h12)
    have hd_pos : 0 < dist y z := dist_pos.mpr hy_ne_z
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / dist y z)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_inv : 1 / ((n : ℝ) + 1) ≤ dist y z :=
      (div_le_iff₀ hn1_pos).mpr (by
        rw [mul_comm]; exact ((div_lt_iff₀ hd_pos).mp (lt_trans hn (by linarith))).le)
    exact ⟨n, hxC, y, hyC, z, hzC, h_inv, h_mid⟩
  · rintro ⟨n, hxC, y, hyC, z, hzC, hdist, h_mid⟩
    refine ⟨hxC, fun ⟨_, h_all⟩ ↦ ?_⟩
    have hy_ne_z : y ≠ z := dist_pos.mp (lt_of_lt_of_le (by positivity) hdist)
    have hx_seg : x ∈ openSegment ℝ y z := by
      rw [openSegment_eq_image']
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext m; simp only [h_mid, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hy_eq_x : y = x := h_all hyC hzC hx_seg
    have hz_eq_x : z = x := funext fun m ↦ by
      have h1 := congrFun h_mid m; have h2 := congrFun hy_eq_x m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1; linarith
    exact False.elim (hy_ne_z (hy_eq_x.trans hz_eq_x.symm))
private lemma integral_bcf_barycenter {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    (Q : ProbabilityMeasure (ProbabilityMeasure Θ)) (f : BoundedContinuousFunction Θ ℝ) :
    ∫ θ, f θ ∂(TauCeti.Probability.samplingKernel Θ ∘ₘ
      (Q : Measure (ProbabilityMeasure Θ))) =
      ∫ ν : ProbabilityMeasure Θ, ∫ θ, f θ ∂(ν : Measure Θ)
        ∂(Q : Measure (ProbabilityMeasure Θ)) := by
  have : BorelSpace (ProbabilityMeasure Θ) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let g : Θ → ℝ := fun θ ↦ f θ + ‖f‖
  have hg_nonneg : ∀ θ, 0 ≤ g θ := fun θ ↦ by
    have h1 := neg_abs_le (f θ); have h2 : |f θ| ≤ ‖f‖ := f.norm_coe_le_norm θ
    dsimp only [g]; linarith
  have hg_cont : Continuous g := f.continuous.add continuous_const
  let μQ : Measure (ProbabilityMeasure Θ) := (Q : Measure (ProbabilityMeasure Θ))
  let κ : Kernel (ProbabilityMeasure Θ) Θ := TauCeti.Probability.samplingKernel Θ
  have h_lint : ∫⁻ θ, ENNReal.ofReal (g θ) ∂(μQ.bind κ) =
      ∫⁻ ν : ProbabilityMeasure Θ, ∫⁻ θ, ENNReal.ofReal (g θ) ∂(ν : Measure Θ) ∂μQ := by
    have h_meas_g : AEMeasurable (fun θ ↦ ENNReal.ofReal (g θ)) (μQ.bind κ) :=
      (ENNReal.measurable_ofReal.comp hg_cont.measurable).aemeasurable
    rw [Measure.lintegral_bind κ.aemeasurable h_meas_g]
    simp only [κ, TauCeti.Probability.samplingKernel_apply]
  have h_int_emb : Integrable (fun ν : ProbabilityMeasure Θ ↦ ∫ θ, f θ ∂(ν : Measure Θ)) μQ :=
    Integrable.of_bound
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun ν ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := (ν : Measure Θ))
          (ae_of_all _ fun θ ↦ f.norm_coe_le_norm θ))
  have h_real1 : ∫ θ, g θ ∂(μQ.bind κ) =
      (∫⁻ θ, ENNReal.ofReal (g θ) ∂(μQ.bind κ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_cont.aestronglyMeasurable
  have h_each : ∀ ν : ProbabilityMeasure Θ,
      (∫⁻ θ, ENNReal.ofReal (g θ) ∂(ν : Measure Θ)).toReal =
        (∫ θ, f θ ∂(ν : Measure Θ)) + ‖f‖ := by
    intro ν
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nonneg)
      hg_cont.aestronglyMeasurable]
    dsimp only [g]
    rw [integral_add (f.integrable _) (integrable_const _), integral_const]
    simp [Measure.real]
  have h_lint_fin :
      ∀ᵐ (ν : ProbabilityMeasure Θ) ∂μQ, (∫⁻ θ, ENNReal.ofReal (g θ) ∂(ν : Measure Θ)) ≠ ⊤ := by
    refine ae_of_all (Q : Measure (ProbabilityMeasure Θ)) fun ν ↦ ?_
    have hle : ∫⁻ θ, ENNReal.ofReal (g θ) ∂(ν : Measure Θ) ≤
        ∫⁻ _, ENNReal.ofReal (2 * ‖f‖) ∂(ν : Measure Θ) := by
      refine lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal ?_
      have hnorm : f θ ≤ ‖f‖ := (le_abs_self (f θ)).trans (f.norm_coe_le_norm θ)
      dsimp only [g]; linarith
    exact (hle.trans_lt ((lintegral_const _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))).ne
  have h_real2 : ∫ ν : ProbabilityMeasure Θ, ((∫ θ, f θ ∂(ν : Measure Θ)) + ‖f‖) ∂μQ =
      (∫⁻ ν : ProbabilityMeasure Θ, ∫⁻ θ, ENNReal.ofReal (g θ) ∂(ν : Measure Θ) ∂μQ).toReal := by
    have h_int_sum : Integrable (fun ν : ProbabilityMeasure Θ ↦
        (∫ θ, f θ ∂(ν : Measure Θ)) + ‖f‖) μQ :=
      h_int_emb.add (integrable_const ‖f‖)
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all (Q : Measure (ProbabilityMeasure Θ)) fun ν ↦ by
        rw [← h_each ν]; exact ENNReal.toReal_nonneg)
      h_int_sum.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [h_lint_fin] with ν hfin
    rw [← h_each ν, ENNReal.ofReal_toReal hfin]
  have h_lhs : ∫ θ, g θ ∂(μQ.bind κ) = (∫ θ, f θ ∂(μQ.bind κ)) + ‖f‖ := by
    dsimp only [g]
    rw [integral_add (f.integrable _) (integrable_const ‖f‖), integral_const]
    simp [Measure.real]
  have h_rhs : ∫ ν : ProbabilityMeasure Θ, ((∫ θ, f θ ∂(ν : Measure Θ)) + ‖f‖) ∂μQ =
      (∫ ν : ProbabilityMeasure Θ, ∫ θ, f θ ∂(ν : Measure Θ) ∂μQ) + ‖f‖ := by
    have h_add := integral_add (μ := μQ) h_int_emb (integrable_const ‖f‖)
    rw [h_add, integral_const]
    simp [Measure.real]
  change ∫ θ, f θ ∂(μQ.bind κ) = ∫ ν : ProbabilityMeasure Θ, ∫ θ, f θ ∂(ν : Measure Θ) ∂μQ
  linarith [h_lhs, h_rhs, h_real1, h_real2, congrArg ENNReal.toReal h_lint]

end CompactConvexEmbedding

/-! ### Existence of a measurable Choquet barycentric selector -/

section ChoquetSelector

/-- **Existence of a measurable Choquet barycentric dilation kernel**: for any Polish Borel space
`Θ` and any compact measure-convex subset `M ⊆ Δ(Θ)`, there exists a Markov kernel
`K : Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ)` such that for every `ν ∈ M`, `K ν`
concentrates on `exPostExtremePoints M` and has barycenter `ν` (`pcs.tex`, Remark 1, lines
465–468 & Appendix A.2, lines 639–643). -/
theorem exists_choquet_dilation_kernel {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    {M : Set (ProbabilityMeasure Θ)} (hM_comp : IsCompact M) (hM_conv : IsMeasureConvex M) :
    ∃ K : Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ),
      IsMarkovKernel K ∧
      (∀ ν ∈ M, K ν (exPostExtremePoints M)ᶜ = 0) ∧
      (∀ ν ∈ M, TauCeti.Probability.samplingKernel Θ ∘ₘ K ν = (ν : Measure Θ)) := by
  classical
  have : BorelSpace (ProbabilityMeasure Θ) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · exact ⟨Kernel.deterministic id measurable_id, inferInstance,
      fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  obtain ⟨ν₀, hν₀M⟩ := hM_ne
  have hΘ_ne : Nonempty Θ := by
    by_contra hemp
    have : IsEmpty Θ := not_nonempty_iff.mp hemp
    have h1 : (1 : ℝ≥0∞) = 0 := by
      calc (1 : ℝ≥0∞) = (ν₀ : Measure Θ) Set.univ := measure_univ.symm
        _ = (ν₀ : Measure Θ) ∅ := by rw [Set.univ_eq_empty_iff.mpr inferInstance]
        _ = 0 := measure_empty
    exact one_ne_zero h1
  let instΘ : MetricSpace Θ := TopologicalSpace.metrizableSpaceMetric Θ
  obtain ⟨dΘ, hdΘ⟩ := TopologicalSpace.exists_dense_seq Θ
  let Idx := Finset (ℕ × {r : ℚ // 0 < r}) × ℕ
  have h_emb1 : ℕ ↪ Idx := ⟨fun n ↦ (∅, n), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have h_emb2 : Idx ↪ ℕ := Encodable.encode' Idx
  obtain ⟨f_bij, hf_bij⟩ :=
    Function.Embedding.schroeder_bernstein h_emb1.2 h_emb2.2
  let enc : ℕ ≃ Idx := Equiv.ofBijective f_bij hf_bij
  let φ : ℕ → BoundedContinuousFunction Θ ℝ := fun n ↦ ballApproxBCF dΘ (enc n).1 (enc n).2
  let embed : ProbabilityMeasure Θ → (ℕ → ℝ) := fun ν n ↦ ∫ x, φ n x ∂(ν : Measure Θ)
  have h_embed_cont : Continuous embed := continuous_pi_iff.mpr fun n ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (φ n)
  have h_embed_inj : Function.Injective embed := by
    intro ν₁ ν₂ h
    refine eq_of_forall_integral_ballApproxBCF_eq dΘ hdΘ fun s m ↦ ?_
    simpa [embed, φ] using congrFun h (enc.symm (s, m))
  have h_embed_bdd : ∀ (ν : ProbabilityMeasure Θ) (n : ℕ), |embed ν n| ≤ 1 := by
    intro ν n
    calc |∫ x, φ n x ∂(ν : Measure Θ)|
        ≤ ∫ x, |φ n x| ∂(ν : Measure Θ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Θ, ‖φ n‖ ∂(ν : Measure Θ) :=
          integral_mono ((φ n).integrable _).abs (integrable_const _)
            (fun x ↦ (φ n).norm_coe_le_norm x)
      _ = ‖φ n‖ := by simp [Measure.real]
      _ ≤ 1 := norm_ballApproxBCF_le_one dΘ (enc n).1 (enc n).2
  have h_embed_affine : ∀ (ν₁ ν₂ ν : ProbabilityMeasure Θ) {α : ℝ}, 0 ≤ α → α ≤ 1 →
      (ν : Measure Θ) =
        ENNReal.ofReal α • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ) →
      embed ν = α • embed ν₁ + (1 - α) • embed ν₂ := by
    intro ν₁ ν₂ ν α hα0 hα1 hν
    have hfin1 : IsFiniteMeasure (ENNReal.ofReal α • (ν₁ : Measure Θ)) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure (ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ)) := ⟨by simp⟩
    ext n
    simp only [embed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hν]
    rw [integral_add_measure ((φ n).integrable _) ((φ n).integrable _),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)]
    rfl
  let C : Set (ℕ → ℝ) := embed '' M
  have hC_comp : IsCompact C := hM_comp.image h_embed_cont
  have hC_bdd : ∀ y ∈ C, ∀ n, |y n| ≤ 1 := by
    rintro _ ⟨ν, _, rfl⟩ n
    exact h_embed_bdd ν n
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    have ha1 : a ≤ 1 := by linarith
    let ν : ProbabilityMeasure Θ :=
      ⟨ENNReal.ofReal a • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - a) • (ν₂ : Measure Θ), by
        refine ⟨?_⟩
        simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add ha (sub_nonneg.mpr ha1), add_sub_cancel, ENNReal.ofReal_one]⟩
    exact ⟨ν, hM_conv ν₁ hν₁ ν₂ hν₂ a ha ha1 ν rfl, h_embed_affine ν₁ ν₂ ν ha ha1 rfl⟩
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM_comp
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_comp
  let fMC : M → C := fun p ↦ ⟨embed p.1, ⟨p.1, p.2, rfl⟩⟩
  have hfMC_bij : Function.Bijective fMC := by
    refine ⟨fun p q hpq ↦ Subtype.ext (h_embed_inj (congrArg Subtype.val hpq)), ?_⟩
    rintro ⟨_, ν, hνM, rfl⟩
    exact ⟨⟨ν, hνM⟩, rfl⟩
  have hfMC_cont : Continuous fMC :=
    (h_embed_cont.comp continuous_subtype_val).subtype_mk fun p ↦ ⟨p.1, p.2, rfl⟩
  let e : M ≃ₜ C :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fMC hfMC_bij) hfMC_cont
  have he_val : ∀ p : M, (e p).1 = embed p.1 := fun _ ↦ rfl
  have h_ext_iff : ∀ p : M, (e p).1 ∈ Set.extremePoints ℝ C ↔ p.1 ∈ exPostExtremePoints M := by
    intro p
    constructor
    · intro hp_ext
      refine ⟨p.2, fun ν₁ hν₁ ν₂ hν₂ α hα0 hα1 hcomb ↦ ?_⟩
      have h_aff := h_embed_affine ν₁ ν₂ p.1 hα0.le hα1.le hcomb
      have hy_eq : (e ⟨ν₁, hν₁⟩).1 = (e p).1 := by
        by_cases h12 : ν₁ = ν₂
        · subst h12
          have hp_eq : p.1 = ν₁ := by
            apply ProbabilityMeasure.toMeasure_injective
            rw [hcomb, ← add_smul, ← ENNReal.ofReal_add hα0.le (sub_nonneg.mpr hα1.le),
              add_sub_cancel, ENNReal.ofReal_one, one_smul]
          simp [he_val, hp_eq]
        · have hep_seg : (e p).1 ∈ openSegment ℝ (e ⟨ν₁, hν₁⟩).1 (e ⟨ν₂, hν₂⟩).1 := by
            rw [openSegment_eq_image']
            refine ⟨1 - α, ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩, ?_⟩
            ext n
            have hn := congrFun h_aff n
            simp only [he_val, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn ⊢
            linarith
          exact hp_ext.2 (e ⟨ν₁, hν₁⟩).2 (e ⟨ν₂, hν₂⟩).2 hep_seg
      have hν₁_eq : ν₁ = p.1 := h_embed_inj hy_eq
      have hν₂_eq : ν₂ = p.1 := by
        apply h_embed_inj
        have hn : ∀ n, embed p.1 n = α * embed ν₁ n + (1 - α) * embed ν₂ n := fun n ↦
          congrFun h_aff n
        ext n
        have h1 := hn n
        have h2 := congrFun hy_eq n
        simp only [he_val] at h2
        rw [h2] at h1
        have h1α_ne : (1 - α : ℝ) ≠ 0 := (sub_pos.mpr hα1).ne'
        linarith [mul_left_cancel₀ h1α_ne (show (1 - α) * embed ν₂ n = (1 - α) * embed p.1 n by
          linarith)]
      exact ⟨hν₁_eq, hν₂_eq⟩
    · intro hp_ext
      refine ⟨(e p).2, fun y hyC z hzC hx_seg ↦ ?_⟩
      rcases hyC with ⟨ν₁, hν₁, rfl⟩
      rcases hzC with ⟨ν₂, hν₂, rfl⟩
      rw [openSegment_eq_image'] at hx_seg
      rcases hx_seg with ⟨t, ⟨ht0, ht1⟩, htx⟩
      let α : ℝ := 1 - t
      have hα0 : 0 < α := sub_pos.mpr ht1
      have hα1 : α < 1 := sub_lt_self 1 ht0
      let ν_comb : ProbabilityMeasure Θ :=
        ⟨ENNReal.ofReal α • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ), by
          refine ⟨?_⟩
          simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
          rw [← ENNReal.ofReal_add hα0.le (sub_nonneg.mpr hα1.le), add_sub_cancel,
            ENNReal.ofReal_one]⟩
      have h_aff := h_embed_affine ν₁ ν₂ ν_comb hα0.le hα1.le rfl
      have h_eq_emb : embed ν_comb = embed p.1 := by
        ext n
        have h1 := congrFun h_aff n
        have h2 := congrFun htx n
        simp only [α, he_val, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        linarith
      have hν_eq : p.1 = ν_comb := (h_embed_inj h_eq_emb).symm
      obtain ⟨hν₁_eq, _⟩ := hp_ext.2 ν₁ hν₁ ν₂ hν₂ α hα0 hα1 (congrArg Subtype.val hν_eq)
      rw [hν₁_eq]
      rfl
  let instV : MetricSpace (ℕ → ℝ) := TopologicalSpace.metrizableSpaceMetric (ℕ → ℝ)
  let : MetricSpace C := instV.induced Subtype.val Subtype.val_injective
  have : BorelSpace (ProbabilityMeasure C) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let : MetricSpace (ProbabilityMeasure C) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure C)
  let Ψ : C → ℝ := fun y ↦ coordPsi y.1
  have hΨ_cont : Continuous Ψ := (continuousOn_coordPsi hC_bdd).domRestrict
  have hΨ_nonneg : ∀ y : C, 0 ≤ Ψ y := fun y ↦ coordPsi_nonneg y.1
  have hΨ_le_two : ∀ y : C, Ψ y ≤ 2 := fun y ↦ coordPsi_le_two (hC_bdd y.1 y.2)
  let Ψ_bcf : BoundedContinuousFunction C ℝ := BoundedContinuousFunction.mkOfCompact ⟨Ψ, hΨ_cont⟩
  let midC : C → C → C := fun y z ↦
    ⟨(1 / 2 : ℝ) • y.1 + (1 / 2 : ℝ) • z.1,
      hC_conv y.2 z.2 (by norm_num) (by norm_num) (by norm_num)⟩
  have hmidC_cont : Continuous fun p : C × C ↦ midC p.1 p.2 := by
    refine Continuous.subtype_mk (by fun_prop) _
  let baryC : ProbabilityMeasure C → C := fun P ↦
    ⟨fun m : ℕ ↦ ∫ y : C, y.1 m ∂(P : Measure C),
      barycenter_pi_nat_mem_of_isCompact_convex hC_comp hC_conv P⟩
  have hbaryC_cont : Continuous baryC := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi_iff.mpr fun m ↦ ?_
    let f_m : BoundedContinuousFunction C ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun y : C ↦ y.1 m,
        (continuous_apply m).comp continuous_subtype_val⟩
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f_m
  let L_Ψ : ProbabilityMeasure C → ℝ := fun P ↦ ∫ y : C, Ψ y ∂(P : Measure C)
  have hL_cont : Continuous L_Ψ :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction Ψ_bcf
  have hL_nonneg : ∀ P : ProbabilityMeasure C, 0 ≤ L_Ψ P := fun P ↦
    integral_nonneg hΨ_nonneg
  have hL_le_two : ∀ P : ProbabilityMeasure C, L_Ψ P ≤ 2 := fun P ↦ by
    calc ∫ y : C, Ψ y ∂(P : Measure C)
        ≤ ∫ _ : C, (2 : ℝ) ∂(P : Measure C) :=
          integral_mono (Ψ_bcf.integrable _) (integrable_const _) hΨ_le_two
      _ = 2 := by simp [Measure.real]
  let fiberC : C → Set (ProbabilityMeasure C) := fun x ↦ {P | baryC P = x}
  have hfiber_closed : ∀ x : C, IsClosed (fiberC x) := fun x ↦
    isClosed_singleton.preimage hbaryC_cont
  have hfiber_compact : ∀ x : C, IsCompact (fiberC x) := fun x ↦ (hfiber_closed x).isCompact
  have hfiber_ne : ∀ x : C, (fiberC x).Nonempty := by
    intro x
    refine ⟨MeasureTheory.diracProba x, Subtype.ext (funext fun m ↦ ?_)⟩
    simp [baryC, MeasureTheory.diracProba]
  let M_univ : C → ℝ := fun x ↦ sSup (L_Ψ '' fiberC x)
  have hM_univ_attained : ∀ x : C, ∃ P ∈ fiberC x, L_Ψ P = M_univ x := by
    intro x
    obtain ⟨P₀, hP₀, hmax⟩ := (hfiber_compact x).exists_isMaxOn (hfiber_ne x) hL_cont.continuousOn
    refine ⟨P₀, hP₀, le_antisymm ?_ ?_⟩
    · exact le_csSup ⟨2, by rintro _ ⟨Q, _, rfl⟩; exact hL_le_two Q⟩ ⟨P₀, hP₀, rfl⟩
    · exact csSup_le ((hfiber_ne x).image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact hmax hQ)
  let extC : Set C := {y : C | y.1 ∈ Set.extremePoints ℝ C}
  have hmax_extreme : ∀ (x : C) (P : ProbabilityMeasure C),
      baryC P = x → L_Ψ P = M_univ x →
      (P : Measure C) extCᶜ = 0 := by
    intro x P hPbary hPmax
    let nonExtC : ℕ → Set C := fun n ↦
      {w : C | ∃ y z : C, 1 / ((n : ℝ) + 1) ≤ dist y z ∧ midC y z = w}
    have h_compl_union : extCᶜ = ⋃ n : ℕ, nonExtC n := by
      ext w
      have hw_diff : w ∈ extCᶜ ↔ w.1 ∈ C \ Set.extremePoints ℝ C := by
        simp [extC, w.2]
      rw [hw_diff, compl_extremePoints_eq_iUnion_midpoint hC_conv]
      simp only [Set.mem_iUnion, nonExtC, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, _, y, hyC, z, hzC, hdist, hmid⟩
        exact ⟨n, ⟨y, hyC⟩, ⟨z, hzC⟩, hdist, Subtype.ext hmid.symm⟩
      · rintro ⟨n, y, z, hdist, hmid⟩
        exact ⟨n, w.2, y.1, y.2, z.1, z.2, hdist, (congrArg Subtype.val hmid).symm⟩
    rw [h_compl_union]
    refine measure_iUnion_null fun n ↦ ?_
    let K_n : Set (C × (C × C)) :=
      {t | 1 / ((n : ℝ) + 1) ≤ dist t.2.1 t.2.2 ∧ midC t.2.1 t.2.2 = t.1}
    have hKn_closed : IsClosed K_n :=
      (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd)).inter
        (isClosed_eq (hmidC_cont.comp continuous_snd) continuous_fst)
    have hKn_comp : IsCompact K_n := hKn_closed.isCompact
    have hFn_eq : nonExtC n = Prod.fst '' K_n := by
      ext w
      simp only [nonExtC, K_n, Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
      exact ⟨fun ⟨y, z, hd, hm⟩ ↦ ⟨w, y, z, ⟨hd, hm⟩, rfl⟩,
        fun ⟨_, y, z, ⟨hd, hm⟩, rfl⟩ ↦ ⟨y, z, hd, hm⟩⟩
    have hFn_comp : IsCompact (nonExtC n) := by
      rw [hFn_eq]; exact hKn_comp.image continuous_fst
    have hFn_meas : MeasurableSet (nonExtC n) := hFn_comp.isClosed.measurableSet
    by_contra hFn_pos_ne
    have hFn_pos : 0 < (P : Measure C) (nonExtC n) := pos_iff_ne_zero.mpr hFn_pos_ne
    have hCC_comp : CompactSpace (C × C) := inferInstance
    let : MetricSpace (C × C) := Prod.metricSpaceMax
    let Γ_sec : nonExtC n → Set (C × C) := fun w ↦ {p | (w.1, p) ∈ K_n}
    have hΓ_sec_ne : ∀ w : nonExtC n, (Γ_sec w).Nonempty := by
      rintro ⟨w, hw⟩
      obtain ⟨y, z, hd, hm⟩ := hw
      exact ⟨(y, z), hd, hm⟩
    have hΓ_sec_closed : ∀ w : nonExtC n, IsClosed (Γ_sec w) := fun w ↦
      hKn_closed.preimage (continuous_const.prodMk continuous_id)
    have hΓ_sec_meas : ∀ F : Set (C × C), IsClosed F →
        MeasurableSet {w : nonExtC n | (Γ_sec w ∩ F).Nonempty} := by
      intro F hF
      have heq : {w : nonExtC n | (Γ_sec w ∩ F).Nonempty} =
          Subtype.val ⁻¹' (Prod.fst '' (K_n ∩ (Set.univ ×ˢ F))) := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Set.mem_inter_iff,
          Set.mem_prod, Set.mem_univ, true_and, Γ_sec, Prod.exists]
        constructor
        · rintro ⟨⟨y, z⟩, hK, hF'⟩
          exact ⟨w.1, y, z, ⟨hK, hF'⟩, rfl⟩
        · rintro ⟨w', y, z, ⟨hK, hF'⟩, hw⟩
          subst hw
          exact ⟨(y, z), hK, hF'⟩
      rw [heq]
      have h_proj_comp : IsCompact (Prod.fst '' (K_n ∩ (Set.univ ×ˢ F))) :=
        (hKn_comp.inter_right (isClosed_univ.prod hF)).image continuous_fst
      exact h_proj_comp.isClosed.measurableSet.preimage measurable_subtype_coe
    obtain ⟨s, hs_meas, hs_mem⟩ :=
      krn_selection_compactMetric Γ_sec hΓ_sec_ne hΓ_sec_closed hΓ_sec_meas
    let sExt : C → C × C := fun w ↦ if hw : w ∈ nonExtC n then s ⟨w, hw⟩ else (w, w)
    have hsExt_meas : Measurable sExt :=
      Measurable.dite hs_meas (measurable_subtype_coe.prodMk measurable_subtype_coe) hFn_meas
    let s₁ : C → C := fun w ↦ (sExt w).1
    let s₂ : C → C := fun w ↦ (sExt w).2
    have hs₁_meas : Measurable s₁ := measurable_fst.comp hsExt_meas
    have hs₂_meas : Measurable s₂ := measurable_snd.comp hsExt_meas
    let μ' : Measure C :=
      (P : Measure C).restrict (nonExtC n)ᶜ +
        ENNReal.ofReal (1 / 2) • ((P : Measure C).restrict (nonExtC n)).map s₁ +
        ENNReal.ofReal (1 / 2) • ((P : Measure C).restrict (nonExtC n)).map s₂
    have hμ'_prob : IsProbabilityMeasure μ' := by
      refine ⟨?_⟩
      simp only [μ', add_apply, smul_apply, Measure.restrict_apply_univ,
        Measure.map_apply hs₁_meas MeasurableSet.univ,
        Measure.map_apply hs₂_meas MeasurableSet.univ, Set.preimage_univ, smul_eq_mul]
      have h_half : ENNReal.ofReal (1 / 2) * (P : Measure C) (nonExtC n) +
          ENNReal.ofReal (1 / 2) * (P : Measure C) (nonExtC n) =
          (P : Measure C) (nonExtC n) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [add_assoc, h_half, add_comm, measure_add_measure_compl hFn_meas, measure_univ]
    let P' : ProbabilityMeasure C := ⟨μ', hμ'_prob⟩
    have h_int_split : ∀ g : C → ℝ, Continuous g →
        ∫ y : C, g y ∂μ' =
          (∫ y in (nonExtC n)ᶜ, g y ∂(P : Measure C)) +
            ∫ y in nonExtC n, ((1 / 2 : ℝ) * g (s₁ y) + (1 / 2 : ℝ) * g (s₂ y))
              ∂(P : Measure C) := by
      intro g hg
      let gb : BoundedContinuousFunction C ℝ := BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
      have hg_int : Integrable g (P : Measure C) :=
        hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hgs₁_int : Integrable (fun y ↦ g (s₁ y)) ((P : Measure C).restrict (nonExtC n)) :=
        Integrable.of_bound (hg.measurable.comp hs₁_meas).aestronglyMeasurable ‖gb‖
          (ae_of_all _ fun y ↦ gb.norm_coe_le_norm (s₁ y))
      have hgs₂_int : Integrable (fun y ↦ g (s₂ y)) ((P : Measure C).restrict (nonExtC n)) :=
        Integrable.of_bound (hg.measurable.comp hs₂_meas).aestronglyMeasurable ‖gb‖
          (ae_of_all _ fun y ↦ gb.norm_coe_le_norm (s₂ y))
      have h_int1 : Integrable g ((P : Measure C).restrict (nonExtC n)ᶜ) := hg_int.integrableOn
      have h_int2 : Integrable g
          (ENNReal.ofReal (1 / 2) • ((P : Measure C).restrict (nonExtC n)).map s₁) :=
        (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
          ENNReal.ofReal_ne_top
      have h_int3 : Integrable g
          (ENNReal.ofReal (1 / 2) • ((P : Measure C).restrict (nonExtC n)).map s₂) :=
        (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
          ENNReal.ofReal_ne_top
      dsimp only [μ']
      rw [integral_add_measure (h_int1.add_measure h_int2) h_int3,
        integral_add_measure h_int1 h_int2,
        integral_smul_measure, integral_smul_measure,
        integral_map hs₁_meas.aemeasurable hg.aestronglyMeasurable,
        integral_map hs₂_meas.aemeasurable hg.aestronglyMeasurable,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul,
        ← integral_const_mul, ← integral_const_mul]
      have h_add := integral_add (hgs₁_int.const_mul (1 / 2 : ℝ)) (hgs₂_int.const_mul (1 / 2 : ℝ))
      rw [add_assoc, ← h_add]
    have hP'_bary : baryC P' = x := by
      rw [← hPbary]
      refine Subtype.ext (funext fun m ↦ ?_)
      change ∫ y : C, y.1 m ∂μ' = ∫ y : C, y.1 m ∂(P : Measure C)
      have hcont_m : Continuous fun y : C ↦ y.1 m :=
        (continuous_apply m).comp continuous_subtype_val
      rw [h_int_split _ hcont_m]
      have h_congr : Set.EqOn
          (fun y : C ↦ (1 / 2 : ℝ) * (s₁ y).1 m + (1 / 2 : ℝ) * (s₂ y).1 m)
          (fun y : C ↦ y.1 m) (nonExtC n) := by
        intro y hy
        dsimp only
        have hs_eq := (hs_mem ⟨y, hy⟩).2
        have h1 : s₁ y = (s ⟨y, hy⟩).1 := by simp [s₁, sExt, hy]
        have h2 : s₂ y = (s ⟨y, hy⟩).2 := by simp [s₂, sExt, hy]
        rw [h1, h2]
        exact congrFun (congrArg Subtype.val hs_eq) m
      rw [setIntegral_congr_fun hFn_meas h_congr,
        add_comm, integral_add_compl hFn_meas (hcont_m.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    have hP'_gt : L_Ψ P < L_Ψ P' := by
      change ∫ y : C, Ψ y ∂(P : Measure C) < ∫ y : C, Ψ y ∂μ'
      have hΨ_int_P : Integrable Ψ (P : Measure C) :=
        hΨ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [h_int_split Ψ hΨ_cont,
        ← integral_add_compl hFn_meas hΨ_int_P,
        add_comm (∫ y in nonExtC n, Ψ y ∂(P : Measure C))]
      gcongr
      let Δ : C → ℝ := fun y ↦ (1 / 2 : ℝ) * Ψ (s₁ y) + (1 / 2 : ℝ) * Ψ (s₂ y) - Ψ y
      have hΔ_meas : Measurable Δ :=
        ((measurable_const.mul (hΨ_cont.measurable.comp hs₁_meas)).add
          (measurable_const.mul (hΨ_cont.measurable.comp hs₂_meas))).sub hΨ_cont.measurable
      have hΔ_int : IntegrableOn Δ (nonExtC n) (P : Measure C) := by
        refine (Integrable.of_bound hΔ_meas.aestronglyMeasurable 4
          (ae_of_all _ fun y ↦ ?_)).integrableOn
        have h0 := hΨ_nonneg y; have h1 := hΨ_nonneg (s₁ y); have h2 := hΨ_nonneg (s₂ y)
        have hb0 := hΨ_le_two y; have hb1 := hΨ_le_two (s₁ y); have hb2 := hΨ_le_two (s₂ y)
        dsimp only [Δ]; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have hΔ_nonneg : ∀ y : C, 0 ≤ Δ y := by
        intro y
        by_cases hy : y ∈ nonExtC n
        · have hs_eq := (hs_mem ⟨y, hy⟩).2
          have h1 : s₁ y = (s ⟨y, hy⟩).1 := by simp [s₁, sExt, hy]
          have h2 : s₂ y = (s ⟨y, hy⟩).2 := by simp [s₂, sExt, hy]
          have hy_eq : midC (s₁ y) (s₂ y) = y := by rw [h1, h2]; exact hs_eq
          have hle := coordPsi_midpoint_le (hC_bdd (s₁ y).1 (s₁ y).2) (hC_bdd (s₂ y).1 (s₂ y).2)
          have hmid_val : ((1 / 2 : ℝ) • (s₁ y).1 + (1 / 2 : ℝ) • (s₂ y).1) = y.1 :=
            congrArg Subtype.val hy_eq
          rw [hmid_val] at hle
          dsimp only [Δ, Ψ]; linarith
        · have h1 : s₁ y = y := by simp [s₁, sExt, hy]
          have h2 : s₂ y = y := by simp [s₂, sExt, hy]
          dsimp only [Δ]; rw [h1, h2]; linarith
      have hΔ_pos_on : ∀ y ∈ nonExtC n, 0 < Δ y := by
        intro y hy
        obtain ⟨hd, hm⟩ := hs_mem ⟨y, hy⟩
        have h1 : s₁ y = (s ⟨y, hy⟩).1 := by simp [s₁, sExt, hy]
        have h2 : s₂ y = (s ⟨y, hy⟩).2 := by simp [s₂, sExt, hy]
        have hne_val : (s₁ y).1 ≠ (s₂ y).1 := by
          intro heq
          have heqC : s₁ y = s₂ y := Subtype.ext heq
          rw [h1, h2] at heqC
          rw [heqC, dist_self] at hd
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        have hlt := coordPsi_midpoint_lt
          (hC_bdd (s₁ y).1 (s₁ y).2) (hC_bdd (s₂ y).1 (s₂ y).2) hne_val
        have hy_eq : midC (s₁ y) (s₂ y) = y := by rw [h1, h2]; exact hm
        have hmid_val : ((1 / 2 : ℝ) • (s₁ y).1 + (1 / 2 : ℝ) • (s₂ y).1) = y.1 :=
          congrArg Subtype.val hy_eq
        rw [hmid_val] at hlt
        dsimp only [Δ, Ψ]; linarith
      have h_pos_int : 0 < ∫ y in nonExtC n, Δ y ∂(P : Measure C) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hΔ_nonneg) hΔ_int]
        have hsub : nonExtC n ⊆ Function.support Δ ∩ nonExtC n := fun y hy ↦
          ⟨Function.mem_support.mpr (hΔ_pos_on y hy).ne', hy⟩
        exact lt_of_lt_of_le hFn_pos (measure_mono hsub)
      have h_sub_eq :
          (∫ y in nonExtC n, ((1 / 2 : ℝ) * Ψ (s₁ y) + (1 / 2 : ℝ) * Ψ (s₂ y)) ∂(P : Measure C)) -
            (∫ y in nonExtC n, Ψ y ∂(P : Measure C)) =
            ∫ y in nonExtC n, Δ y ∂(P : Measure C) := by
        have h_sum_int : IntegrableOn (fun y ↦ (1 / 2 : ℝ) * Ψ (s₁ y) + (1 / 2 : ℝ) * Ψ (s₂ y))
            (nonExtC n) (P : Measure C) := by
          have heq : (fun y ↦ (1 / 2 : ℝ) * Ψ (s₁ y) + (1 / 2 : ℝ) * Ψ (s₂ y)) =
              fun y ↦ Δ y + Ψ y := funext fun y ↦ by dsimp only [Δ]; ring
          rw [heq]
          exact hΔ_int.add hΨ_int_P.integrableOn
        rw [← integral_sub h_sum_int hΨ_int_P.integrableOn]
      linarith
    have hP'_le : L_Ψ P' ≤ M_univ x :=
      le_csSup ⟨2, by rintro _ ⟨Q, _, rfl⟩; exact hL_le_two Q⟩ ⟨P', hP'_bary, rfl⟩
    linarith
  -- Second KRN selection: `A_1(x) := {P | baryC P = x ∧ L_Ψ P = M_univ x}`
  let A_1 : C → Set (ProbabilityMeasure C) := fun x ↦ {P | baryC P = x ∧ L_Ψ P = M_univ x}
  have hA1_ne : ∀ x : C, (A_1 x).Nonempty := hM_univ_attained
  have hA1_closed : ∀ x : C, IsClosed (A_1 x) := fun x ↦
    (isClosed_singleton.preimage hbaryC_cont).inter (isClosed_singleton.preimage hL_cont)
  have hA1_meas : ∀ F : Set (ProbabilityMeasure C), IsClosed F →
      MeasurableSet {x : C | (A_1 x ∩ F).Nonempty} := by
    intro F hF
    have hF_comp : IsCompact F := hF.isCompact
    let M_F : C → ℝ := fun x ↦ sSup (L_Ψ '' (fiberC x ∩ F))
    let M_F_ext : C → ℝ := fun x ↦ if x ∈ baryC '' F then M_F x else -1
    have hMF_attained : ∀ x ∈ baryC '' F, ∃ P ∈ fiberC x ∩ F, L_Ψ P = M_F x := by
      rintro x ⟨P₀, hP₀F, hP₀b⟩
      have h_ne_x : (fiberC x ∩ F).Nonempty := ⟨P₀, hP₀b, hP₀F⟩
      have h_comp_x : IsCompact (fiberC x ∩ F) := ((hfiber_closed x).inter hF).isCompact
      obtain ⟨P, hP, hmax⟩ := h_comp_x.exists_isMaxOn h_ne_x hL_cont.continuousOn
      refine ⟨P, hP, le_antisymm
        (le_csSup ⟨2, by rintro _ ⟨Q, _, rfl⟩; exact hL_le_two Q⟩ ⟨P, hP, rfl⟩)
        (csSup_le (h_ne_x.image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact hmax hQ))⟩
    have h_char : {x : C | (A_1 x ∩ F).Nonempty} =
        (baryC '' F) ∩ {x : C | M_univ x ≤ M_F_ext x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A_1, M_F_ext]
      constructor
      · rintro ⟨P, ⟨hPb, hPL⟩, hPF⟩
        have hx_im : x ∈ baryC '' F := ⟨P, hPF, hPb⟩
        split_ifs
        refine ⟨hx_im, ?_⟩
        rw [← hPL]
        exact le_csSup ⟨2, by rintro _ ⟨Q, _, rfl⟩; exact hL_le_two Q⟩ ⟨P, ⟨hPb, hPF⟩, rfl⟩
      · rintro ⟨hx_im, hle⟩
        split_ifs at hle
        obtain ⟨P, ⟨hPb, hPF⟩, hLP_eq⟩ := hMF_attained x hx_im
        have hLP_le : L_Ψ P ≤ M_univ x :=
          le_csSup ⟨2, by rintro _ ⟨Q, _, rfl⟩; exact hL_le_two Q⟩ ⟨P, hPb, rfl⟩
        exact ⟨P, ⟨hPb, le_antisymm hLP_le (hle.trans hLP_eq.ge)⟩, hPF⟩
    have h_usc_MF : ∀ c : ℝ, IsClosed {x : C | c ≤ M_F_ext x} := by
      intro c
      by_cases hc : c ≤ -1
      · have huniv : {x : C | c ≤ M_F_ext x} = Set.univ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, M_F_ext]
          split_ifs with hx
          · obtain ⟨P₀, hP₀F, hP₀b⟩ := hx
            have h0 : 0 ≤ M_F x := le_trans (hL_nonneg P₀)
              (le_csSup ⟨2, by rintro _ ⟨Q, _, rfl⟩; exact hL_le_two Q⟩ ⟨P₀, ⟨hP₀b, hP₀F⟩, rfl⟩)
            linarith
          · exact hc
        rw [huniv]; exact isClosed_univ
      · push Not at hc
        have heq_im : {x : C | c ≤ M_F_ext x} = baryC '' (F ∩ {P | c ≤ L_Ψ P}) := by
          ext x
          simp only [Set.mem_ofPred_eq, M_F_ext]
          split_ifs with hx
          · constructor
            · intro hle
              obtain ⟨P, ⟨hPb, hPF⟩, hLP_eq⟩ := hMF_attained x hx
              exact ⟨P, ⟨hPF, hle.trans hLP_eq.ge⟩, hPb⟩
            · rintro ⟨P, ⟨hPF, hcL⟩, hPb⟩
              refine hcL.trans (le_csSup ⟨2, ?_⟩ ⟨P, ⟨hPb, hPF⟩, rfl⟩)
              rintro _ ⟨Q, _, rfl⟩; exact hL_le_two Q
          · constructor
            · intro hle; linarith
            · rintro ⟨P, ⟨hPF, _⟩, hPb⟩; exact False.elim (hx ⟨P, hPF, hPb⟩)
        rw [heq_im]
        exact ((hF_comp.inter_right (isClosed_le continuous_const hL_cont)).image
          hbaryC_cont).isClosed
    have h_usc_Muniv : ∀ c : ℝ, IsClosed {x : C | c ≤ M_univ x} := by
      intro c
      have heq_im : {x : C | c ≤ M_univ x} = baryC '' {P | c ≤ L_Ψ P} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hle; obtain ⟨P, hPb, hPL⟩ := hM_univ_attained x; exact ⟨P, hle.trans hPL.ge, hPb⟩
        · rintro ⟨P, hcL, hPb⟩
          exact hcL.trans (le_csSup ⟨2, by rintro _ ⟨Q, _, rfl⟩; exact hL_le_two Q⟩ ⟨P, hPb, rfl⟩)
      rw [heq_im]
      exact ((isClosed_le continuous_const hL_cont).isCompact.image hbaryC_cont).isClosed
    rw [h_char]
    exact (hF_comp.image hbaryC_cont).isClosed.measurableSet.inter
      (measurableSet_le
        (upperSemicontinuous_iff_isClosed_preimage.mpr h_usc_Muniv).measurable
        (upperSemicontinuous_iff_isClosed_preimage.mpr h_usc_MF).measurable)
  obtain ⟨P_star, hP_star_meas, hP_star_mem⟩ :=
    krn_selection_compactMetric A_1 hA1_ne hA1_closed hA1_meas
  let pull : C → ProbabilityMeasure Θ := fun y ↦ (e.symm y).1
  have hpull_cont : Continuous pull := continuous_subtype_val.comp e.symm.continuous
  let Q_star : C → ProbabilityMeasure (ProbabilityMeasure Θ) := fun x ↦ (P_star x).map pull
  have hQ_star_meas : Measurable Q_star := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_)
    have hfun : (fun x : C ↦ (Measure.map pull (P_star x : Measure C)) U) =
        fun x : C ↦ (P_star x : Measure C) (pull ⁻¹' U) :=
      funext fun x ↦ Measure.map_apply hpull_cont.measurable hU
    rw [hfun]
    exact (Measure.measurable_coe (hpull_cont.measurable hU)).comp
      (measurable_subtype_coe.comp hP_star_meas)
  have hQ_star_ext : ∀ x : C,
      (Q_star x : Measure (ProbabilityMeasure Θ)) (exPostExtremePoints M)ᶜ = 0 := by
    intro x
    change (Measure.map pull (P_star x : Measure C)) (exPostExtremePoints M)ᶜ = 0
    rw [Measure.map_apply hpull_cont.measurable (measurableSet_exPostExtremePoints hM_comp).compl]
    have hpre : pull ⁻¹' (exPostExtremePoints M)ᶜ = extCᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff, extC, pull]
      have h_eq := h_ext_iff (e.symm y)
      rw [e.apply_symm_apply y] at h_eq
      exact not_congr h_eq.symm
    rw [hpre]
    exact hmax_extreme x (P_star x) (hP_star_mem x).1 (hP_star_mem x).2
  have hQ_star_bary : ∀ x : C,
      TauCeti.Probability.samplingKernel Θ ∘ₘ (Q_star x : Measure (ProbabilityMeasure Θ)) =
        ((e.symm x).1 : Measure Θ) := by
    intro x
    let baryΘ : ProbabilityMeasure Θ :=
      ⟨TauCeti.Probability.samplingKernel Θ ∘ₘ (Q_star x : Measure (ProbabilityMeasure Θ)),
        inferInstance⟩
    suffices h_eq : baryΘ = (e.symm x).1 from congrArg Subtype.val h_eq
    apply h_embed_inj
    ext n
    change ∫ θ, φ n θ ∂(TauCeti.Probability.samplingKernel Θ ∘ₘ
      (Q_star x : Measure (ProbabilityMeasure Θ))) = embed (e.symm x).1 n
    rw [integral_bcf_barycenter (Q_star x) (φ n)]
    change ∫ ν : ProbabilityMeasure Θ, embed ν n
      ∂(Measure.map pull (P_star x : Measure C)) = embed (e.symm x).1 n
    rw [integral_map hpull_cont.aemeasurable
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (φ n)).aestronglyMeasurable]
    have h_coord : (fun y : C ↦ embed (pull y) n) = fun y : C ↦ y.1 n := funext fun y ↦ by
      have h1 : embed (e.symm y).1 n = (e (e.symm y)).1 n := rfl
      rw [e.apply_symm_apply y] at h1; exact h1
    have h_bary_n : (∫ y : C, y.1 n ∂(P_star x : Measure C)) = x.1 n :=
      congrFun (congrArg Subtype.val (hP_star_mem x).1) n
    have hx_eq : embed (e.symm x).1 n = (e (e.symm x)).1 n := rfl
    rw [h_coord, h_bary_n, hx_eq, e.apply_symm_apply x]
  let K_fun : ProbabilityMeasure Θ → Measure (ProbabilityMeasure Θ) := fun ν ↦
    if hν : ν ∈ M then (Q_star (e ⟨ν, hν⟩) : Measure (ProbabilityMeasure Θ)) else Measure.dirac ν
  have hK_meas : Measurable K_fun :=
    Measurable.dite ((measurable_subtype_coe.comp hQ_star_meas).comp e.continuous.measurable)
      (Measure.measurable_dirac.comp measurable_subtype_coe) hM_comp.isClosed.measurableSet
  let K : Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ) := ⟨K_fun, hK_meas⟩
  refine ⟨K, ⟨fun ν ↦ by dsimp only [K, Kernel.coe_mk, K_fun]; split_ifs <;> infer_instance⟩,
    fun ν hν ↦ ?_, fun ν hν ↦ ?_⟩
  · dsimp only [K, Kernel.coe_mk, K_fun]; split_ifs; exact hQ_star_ext (e ⟨ν, hν⟩)
  · dsimp only [K, Kernel.coe_mk, K_fun]; split_ifs
    rw [hQ_star_bary (e ⟨ν, hν⟩), e.symm_apply_apply ⟨ν, hν⟩]

/-- **Proposition 1 (`\label{prp:extreme_points}`, Necessity)**: for any Polish Borel space `Θ` and
any compact measure-convex subset `M ⊆ Δ(Θ)`, every distribution `γ` in the Blackwell frontier
`frontier (exPostPermissibleSet M)` concentrates on the extreme points `exPostExtremePoints M`
(`γ(ext ℳ) = 1`; `pcs.tex`, lines 461–468 & Appendix A.2, lines 639–643). -/
theorem ae_extremePoints_of_mem_frontier_exPostPermissibleSet {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    {M : Set (ProbabilityMeasure Θ)} (hM_comp : IsCompact M) (hM_conv : IsMeasureConvex M)
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hγ_front : γ ∈ frontier (exPostPermissibleSet M)) :
    (γ : Measure (ProbabilityMeasure Θ)) (exPostExtremePoints M)ᶜ = 0 := by
  have : BorelSpace (ProbabilityMeasure Θ) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  obtain ⟨K, hK_markov, hK_ext, hK_bary⟩ := exists_choquet_dilation_kernel hM_comp hM_conv
  have : IsMarkovKernel K := hK_markov
  have hae_M : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)), ν ∈ M := ae_iff.mpr hγ_front.1
  let γ' : ProbabilityMeasure (ProbabilityMeasure Θ) :=
    ⟨K ∘ₘ (γ : Measure (ProbabilityMeasure Θ)), inferInstance⟩
  have hγ'_ext : (γ' : Measure (ProbabilityMeasure Θ)) (exPostExtremePoints M)ᶜ = 0 := by
    change (K ∘ₘ (γ : Measure (ProbabilityMeasure Θ))) (exPostExtremePoints M)ᶜ = 0
    rw [Measure.bind_apply (measurableSet_exPostExtremePoints hM_comp).compl K.aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (hae_M.mono fun ν hν ↦ hK_ext ν hν)
  have hdom : BlackwellDom γ' γ := ⟨K, ⟨inferInstance, hae_M.mono fun ν hν ↦ hK_bary ν hν⟩, rfl⟩
  have hrev : BlackwellDom γ γ' := by
    by_contra hnot
    exact hγ_front.2 ⟨γ', exPostPermissibleSet_mono (exPostExtremePoints_subset M) hγ'_ext,
      hdom, hnot⟩
  rwa [← BlackwellEquiv.eq ⟨hdom, hrev⟩]

/-- **Proposition 1 (`\label{prp:extreme_points}`, Full Frontier Equivalence)**: on any Polish
Borel space `Θ` and for any compact measure-convex subset `M ⊆ Δ(Θ)`, `γ ∈ \overline{𝒫}_ℳ` if and
only if `γ(ext ℳ) = 1` (`pcs.tex`, lines 461–463). -/
theorem mem_frontier_exPostPermissibleSet_iff {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    {M : Set (ProbabilityMeasure Θ)} (hM_comp : IsCompact M) (hM_conv : IsMeasureConvex M)
    (γ : ProbabilityMeasure (ProbabilityMeasure Θ)) :
    γ ∈ frontier (exPostPermissibleSet M) ↔
      (γ : Measure (ProbabilityMeasure Θ)) (exPostExtremePoints M)ᶜ = 0 :=
  ⟨ae_extremePoints_of_mem_frontier_exPostPermissibleSet hM_comp hM_conv,
    mem_frontier_exPostPermissibleSet_of_ae_extremePoints hM_comp hM_conv⟩

end ChoquetSelector

end Papers.arxiv_2511_21196
