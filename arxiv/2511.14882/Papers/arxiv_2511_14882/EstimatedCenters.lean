module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Songyu Liu, Ioannis
   Panageas, "Exact Learning of Weighted Graphs Using Composite Queries", arXiv:2511.14882,
   https://arxiv.org/abs/2511.14882, DOI: https://doi.org/10.1007/978-3-031-98740-3_8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14882.SampleBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Analysis of `ESTIMATED-CENTERS` (KMZ Lemma 2.3)

Multi-round inductive proof of the rephrased Lemma 2.3 of Kannan–Mathieu–Zhou (2018) cited in
Appendix A.2 (`main.tex:1026-1029`) and used in Section 3 (`main.tex:677-679`) of
Michael T. Goodrich, Songyu Liu, and Ioannis Panageas,
*"Exact Learning of Weighted Graphs Using Composite Queries"* (`arXiv:2511.14882`).

## Main results

* `estimatedCenters_kmz_lemma`: Lemma (`main.tex:1026-1029`) — for `K = 36`, `16 ≤ |c|`, and
  `1 ≤ s`, with probability at least `1 / 4`, `ESTIMATED-CENTERS` terminates in at most
  `456 * s * |c| * (log |c|)^2 * log (log |c|)` queries and outputs `A ⊆ c` with
  `|A| ≤ 12 * s * log |c|` and `∀ w ∈ c, |C_A(w) ∩ c| ≤ 6 * |c| / s`.
* `estimatedCenters_all_centers_prob_ge`: unconditional positive-probability lower bound showing
  `ESTIMATED-CENTERS` can always select `A = c` in one round.
-/

public section

open scoped ENNReal
open Finset SimpleGraph

namespace Papers.arxiv_2511_14882

/-! ### Multi-Round Inductions for `estimatedCentersLoop` -/

/-- Bad termination event for `estimatedCentersLoop`: either fails to terminate (`none`), or
outputs centers leaving some `w ∈ c` with cluster size `> 6 |c| / s`. -/
private def BadECOutcome {V : Type} [Fintype V] [DecidableEq V]
    (G : WeightedSimpleGraph V) (thr : ℝ) (c : Finset V) (s : ℝ)
    (res : Option (EstimatedCentersOutput V)) : Prop :=
  match res with
  | none => True
  | some out =>
      ¬ ∀ w ∈ c, ((voronoiCluster G thr out.centers w ∩ c).card : ℝ) ≤ 6 * (c.card : ℝ) / s

/-- **Inductive bad-event bound** for `estimatedCentersLoop`: starting from any `(A, W)` with
`W ⊆ c` and `∀ w ∈ c, w ∉ W → |C_A(w) ∩ c| ≤ 6 |c| / s`, the probability of `BadECOutcome` after
`r` rounds is at most `|W| / 4^r + r * |c| * exp(-T / (12 s))`. -/
private theorem estimatedCentersLoop_bad_prob_le {V : Type} {Q : Type → Type}
    [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askD u v) = G.layerDist thr u v)
    (c : Finset V) (hc : c.Nonempty) {s : ℝ} (hs : 0 < s) {T : ℕ} (hT : 0 < T) :
    ∀ (r : ℕ) (A W : Finset V) (dA : V → WithTop ℝ) (dt : V → V → WithTop ℝ),
      W ⊆ c →
      (∀ v ∈ c, dA v = G.layerDistSet thr A v) →
      (∀ a ∈ A, ∀ v ∈ c, dt a v = G.layerDist thr a v) →
      (∀ w ∈ c, w ∉ W → ((voronoiCluster G thr A w ∩ c).card : ℝ) ≤ 6 * (c.card : ℝ) / s) →
      ((estimatedCentersLoop askD c hc s T r A W dA dt).eval oracle).toOuterMeasure
          {x | BadECOutcome G thr c s x.1} ≤
        (W.card : ℝ≥0∞) / (4 : ℝ≥0∞) ^ r +
          (r : ℝ≥0∞) * (c.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((T : ℝ) / (12 * s)))) := by
  classical
  intro r
  induction r with
  | zero =>
    intro A W dA dt _ _ _ hinv
    rw [estimatedCentersLoop_zero]
    split_ifs with hW
    · subst hW
      rw [RandFreeM.eval_pure, PMF.toOuterMeasure_pure_apply]
      have hnot : (some (EstimatedCentersOutput.mk A dA dt), 0) ∉
          {x : Option (EstimatedCentersOutput V) × ℕ | BadECOutcome G thr c s x.1} := by
        simp only [Set.mem_ofPred_eq, BadECOutcome, not_not]
        exact fun w hw => hinv w hw (Finset.notMem_empty w)
      rw [ite_eq_right hnot]
      exact bot_le
    · have hWpos : 1 ≤ W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hW)
      have h1 : (1 : ℝ≥0∞) ≤ (W.card : ℝ≥0∞) := by exact_mod_cast hWpos
      have hle : ((RandFreeM.pure (none : Option (EstimatedCentersOutput V))).eval
          oracle).toOuterMeasure {x | BadECOutcome G thr c s x.1} ≤ (W.card : ℝ≥0∞) :=
        (Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans h1
      simpa using hle
  | succ r ih =>
    intro A W dA dt hWc hdA hdt hinv
    by_cases hW : W = ∅
    · subst hW
      rw [estimatedCentersLoop_succ_empty, RandFreeM.eval_pure, PMF.toOuterMeasure_pure_apply]
      have hnot : (some (EstimatedCentersOutput.mk A dA dt), 0) ∉
          {x : Option (EstimatedCentersOutput V) × ℕ | BadECOutcome G thr c s x.1} := by
        simp only [Set.mem_ofPred_eq, BadECOutcome, not_not]
        exact fun w hw => hinv w hw (Finset.notMem_empty w)
      rw [ite_eq_right hnot]
      exact bot_le
    · rw [estimatedCentersLoop_succ_nonempty _ _ _ _ _ _ _ _ hW,
        RandFreeM.eval_sample, toOuterMeasure_bind]
      set pErr : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((T : ℝ) / (12 * s))))
      have hA'_bound : ∀ A' ∈ (sampleSubset W s).support,
          (((RandFreeM.ofFreeM (queryDistProduct askD A' c dA dt)).bind fun st =>
            (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).bind fun Wnext =>
              estimatedCentersLoop askD c hc s T r (A ∪ A') Wnext st.1 st.2).eval
              oracle).toOuterMeasure {x | BadECOutcome G thr c s x.1} ≤
            ((W.filter (fun w =>
              4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card :
              ℝ≥0∞) / (4 : ℝ≥0∞) ^ r +
              ((r : ℝ≥0∞) + 1) * (c.card : ℝ≥0∞) * pErr := by
        intro A' _
        rw [RandFreeM.eval_bind, RandFreeM.eval_ofFreeM, PMF.pure_bind, toOuterMeasure_map,
          RandFreeM.eval_bind, toOuterMeasure_bind]
        set st := (queryDistProduct askD A' c dA dt).eval oracle
        obtain ⟨hdA1, hdt1⟩ := eval_queryDistProduct askD oracle G thr horacle A A' c dA dt hdA hdt
        have hWsort_eq : (W.sort (· ≤ ·)).toFinset = W := by ext x; simp
        have hcont : ∀ y ∈ ((filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval
            oracle).support,
            (((estimatedCentersLoop askD c hc s T r (A ∪ A') y.1 st.1 st.2).eval oracle).map
              (fun z => (z.1, y.2 + z.2))).toOuterMeasure
                ((fun x : Option (EstimatedCentersOutput V) × ℕ =>
                    (x.1, (queryDistProduct askD A' c dA dt).countQueries oracle + x.2)) ⁻¹'
                  {x | BadECOutcome G thr c s x.1}) ≤
              ((W.filter (fun w =>
                4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card :
                ℝ≥0∞) / (4 : ℝ≥0∞) ^ r +
                (r : ℝ≥0∞) * (c.card : ℝ≥0∞) * pErr +
                ({z : Finset V × ℕ |
                  ¬ GoodEst G thr c s (A ∪ A') (W.sort (· ≤ ·)).toFinset z.1}).indicator 1 y := by
          intro y hy
          rw [toOuterMeasure_map]
          have hpre : (fun z : Option (EstimatedCentersOutput V) × ℕ => (z.1, y.2 + z.2)) ⁻¹'
              ((fun x : Option (EstimatedCentersOutput V) × ℕ =>
                (x.1, (queryDistProduct askD A' c dA dt).countQueries oracle + x.2)) ⁻¹'
                  {x | BadECOutcome G thr c s x.1}) = {z | BadECOutcome G thr c s z.1} := rfl
          rw [hpre]
          by_cases hge : GoodEst G thr c s (A ∪ A') (W.sort (· ≤ ·)).toFinset y.1
          · have hnot : y ∉ {z : Finset V × ℕ |
                ¬ GoodEst G thr c s (A ∪ A') (W.sort (· ≤ ·)).toFinset z.1} := by
              simpa using hge
            rw [Set.indicator_of_notMem hnot, add_zero]
            have hsub_sort := (filterActiveSet_support_props askD oracle G thr horacle c hc s T st.1
              (W.sort (· ≤ ·)) hy).1
            have hy_sub_W : y.1 ⊆ W := hWsort_eq ▸ hsub_sort
            have hy_sub_c : y.1 ⊆ c := hy_sub_W.trans hWc
            have hgeW : GoodEst G thr c s (A ∪ A') W y.1 := hWsort_eq ▸ hge
            have hinv1 : ∀ w ∈ c, w ∉ y.1 →
                ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ) ≤ 6 * (c.card : ℝ) / s := by
              intro w hwc hwy
              by_cases hwW : w ∈ W
              · exact hgeW.dropped_le hwW hwy
              · have hsub_cl : voronoiCluster G thr (A ∪ A') w ∩ c ⊆
                    voronoiCluster G thr A w ∩ c :=
                  Finset.inter_subset_inter_right
                    (voronoiCluster_anti G thr Finset.subset_union_left w)
                exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub_cl)) (hinv w hwc hwW)
            have hcard_le : y.1.card ≤
                (W.filter (fun w =>
                  4 * (c.card : ℝ) / s ≤
                    ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card := by
              refine Finset.card_le_card fun w hw => ?_
              rw [Finset.mem_filter]
              exact ⟨hy_sub_W hw, hgeW.kept_ge hw⟩
            have hih := ih (A ∪ A') y.1 st.1 st.2 hy_sub_c hdA1 hdt1 hinv1
            exact hih.trans (add_le_add
              (ENNReal.div_le_div_right (by exact_mod_cast hcard_le) _) le_rfl)
          · have hmem : y ∈ {z : Finset V × ℕ |
                ¬ GoodEst G thr c s (A ∪ A') (W.sort (· ≤ ·)).toFinset z.1} := hge
            rw [Set.indicator_of_mem hmem, Pi.one_apply]
            exact (Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans le_add_self
        have hbadW := filterActiveSet_bad_prob_le askD oracle G thr horacle c hc (A ∪ A') st.1
          hdA1 hs hT (W.sort (· ≤ ·))
        have hlen_le : (W.sort (· ≤ ·)).length ≤ c.card := by
          rw [Finset.length_sort]
          exact Finset.card_le_card hWc
        calc ∑' y, (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval oracle y * _
            ≤ ∑' y, (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval oracle y *
                (((W.filter (fun w =>
                  4 * (c.card : ℝ) / s ≤
                    ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card : ℝ≥0∞) /
                  (4 : ℝ≥0∞) ^ r +
                  (r : ℝ≥0∞) * (c.card : ℝ≥0∞) * pErr +
                  ({z : Finset V × ℕ |
                    ¬ GoodEst G thr c s (A ∪ A') (W.sort (· ≤ ·)).toFinset z.1}).indicator 1 y) :=
              by
                refine tsum_le_tsum fun y => ?_
                by_cases hy : y ∈ ((filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval
                    oracle).support
                · exact mul_le_mul_right (hcont y hy) _
                · rw [PMF.mem_support_iff, not_not] at hy
                  simp [hy]
          _ = ((W.filter (fun w =>
                4 * (c.card : ℝ) / s ≤
                  ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card : ℝ≥0∞) /
                (4 : ℝ≥0∞) ^ r +
                (r : ℝ≥0∞) * (c.card : ℝ≥0∞) * pErr +
                ((filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval oracle).toOuterMeasure
                  {z | ¬ GoodEst G thr c s (A ∪ A') (W.sort (· ≤ ·)).toFinset z.1} := by
              simp_rw [mul_add]
              rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
                PMF.tsum_coe, one_mul, one_mul,
                ← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
          _ ≤ ((W.filter (fun w =>
                4 * (c.card : ℝ) / s ≤
                  ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card : ℝ≥0∞) /
                (4 : ℝ≥0∞) ^ r +
                (r : ℝ≥0∞) * (c.card : ℝ≥0∞) * pErr +
                (c.card : ℝ≥0∞) * pErr := by
              refine add_le_add le_rfl (hbadW.trans ?_)
              exact mul_le_mul_left (by exact_mod_cast hlen_le) pErr
          _ = ((W.filter (fun w =>
                4 * (c.card : ℝ) / s ≤
                  ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card : ℝ≥0∞) /
                (4 : ℝ≥0∞) ^ r +
                ((r : ℝ≥0∞) + 1) * (c.card : ℝ≥0∞) * pErr := by ring
      calc ∑' A', sampleSubset W s A' * _
          ≤ ∑' A', sampleSubset W s A' *
              (((W.filter (fun w =>
                4 * (c.card : ℝ) / s ≤
                  ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card : ℝ≥0∞) /
                (4 : ℝ≥0∞) ^ r +
                ((r : ℝ≥0∞) + 1) * (c.card : ℝ≥0∞) * pErr) := by
            refine tsum_le_tsum fun A' => ?_
            by_cases hA' : A' ∈ (sampleSubset W s).support
            · exact mul_le_mul_right (hA'_bound A' hA') _
            · rw [PMF.mem_support_iff, not_not] at hA'
              simp [hA']
        _ = (∑' A', sampleSubset W s A' *
              ((W.filter (fun w =>
                4 * (c.card : ℝ) / s ≤
                  ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card : ℝ≥0∞)) /
              (4 : ℝ≥0∞) ^ r +
              ((r : ℝ≥0∞) + 1) * (c.card : ℝ≥0∞) * pErr := by
            simp_rw [mul_add, div_eq_mul_inv]
            rw [tsum_add]
            congr 1
            · simp_rw [← mul_assoc]
              exact ENNReal.tsum_mul_right
            · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ ((W.card : ℝ≥0∞) / 4) / (4 : ℝ≥0∞) ^ r +
              ((r : ℝ≥0∞) + 1) * (c.card : ℝ≥0∞) * pErr :=
            add_le_add
              (ENNReal.div_le_div_right (sampleSubset_expect_heavy_le G thr c hc A W hs) _) le_rfl
        _ = (W.card : ℝ≥0∞) / (4 : ℝ≥0∞) ^ (r + 1) +
              ((r + 1 : ℕ) : ℝ≥0∞) * (c.card : ℝ≥0∞) * pErr := by
            rw [Nat.cast_add, Nat.cast_one]
            congr 1
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
              ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), pow_succ']

/-- Size of the returned center set (`0` on `none`). -/
private def optionCentersCard {V : Type} : Option (EstimatedCentersOutput V) → ℝ≥0∞
  | none => 0
  | some out => (out.centers.card : ℝ≥0∞)

/-- **Expected center count bound**: `E[optionCentersCard] ≤ |A| + r * s`. -/
private theorem estimatedCentersLoop_expect_centers_le {V : Type} {Q : Type → Type}
    [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (c : Finset V) (hc : c.Nonempty) {s : ℝ} (hs : 0 ≤ s) (T : ℕ) :
    ∀ (r : ℕ) (A W : Finset V) (dA : V → WithTop ℝ) (dt : V → V → WithTop ℝ),
      ∑' x, (estimatedCentersLoop askD c hc s T r A W dA dt).eval oracle x *
          optionCentersCard x.1 ≤
        (A.card : ℝ≥0∞) + (r : ℝ≥0∞) * ENNReal.ofReal s := by
  intro r
  induction r with
  | zero =>
    intro A W dA dt
    rw [estimatedCentersLoop_zero]
    split_ifs with hW
    · simp [optionCentersCard]
    · simp [optionCentersCard]
  | succ r ih =>
    intro A W dA dt
    by_cases hW : W = ∅
    · subst hW
      rw [estimatedCentersLoop_succ_empty, RandFreeM.eval_pure]
      rw [tsum_eq_single ((some ⟨A, dA, dt⟩, 0) : Option (EstimatedCentersOutput V) × ℕ)
        (fun x hx => by simp [PMF.pure_apply, hx])]
      simp only [PMF.pure_apply_self, one_mul, optionCentersCard]
      exact le_self_add
    · rw [estimatedCentersLoop_succ_nonempty _ _ _ _ _ _ _ _ hW, RandFreeM.eval_sample,
        Cslib.Probability.PMF.tsum_bind_mul]
      have hinner : ∀ A' : Finset V,
          ∑' x, (((RandFreeM.ofFreeM (queryDistProduct askD A' c dA dt)).bind fun st =>
              (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).bind fun Wnext =>
                estimatedCentersLoop askD c hc s T r (A ∪ A') Wnext st.1 st.2).eval oracle) x *
              optionCentersCard x.1 ≤
            (A.card : ℝ≥0∞) + (A'.card : ℝ≥0∞) + (r : ℝ≥0∞) * ENNReal.ofReal s := by
        intro A'
        rw [RandFreeM.eval_bind, RandFreeM.eval_ofFreeM, PMF.pure_bind,
          Cslib.Probability.PMF.tsum_map_mul, RandFreeM.eval_bind,
          Cslib.Probability.PMF.tsum_bind_mul]
        set st := (queryDistProduct askD A' c dA dt).eval oracle
        have hstep : ∀ y : Finset V × ℕ,
            ∑' z, (((estimatedCentersLoop askD c hc s T r (A ∪ A') y.1 st.1 st.2).eval oracle).map
                (fun z => (z.1, y.2 + z.2))) z * optionCentersCard z.1 ≤
              (A.card : ℝ≥0∞) + (A'.card : ℝ≥0∞) + (r : ℝ≥0∞) * ENNReal.ofReal s := by
          intro y
          rw [Cslib.Probability.PMF.tsum_map_mul]
          refine (ih (A ∪ A') y.1 st.1 st.2).trans ?_
          have hcard : ((A ∪ A').card : ℝ≥0∞) ≤ (A.card : ℝ≥0∞) + (A'.card : ℝ≥0∞) := by
            exact_mod_cast Finset.card_union_le A A'
          exact add_le_add hcard le_rfl
        calc ∑' y, (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval oracle y * _
            ≤ ∑' y, (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval oracle y *
                ((A.card : ℝ≥0∞) + (A'.card : ℝ≥0∞) + (r : ℝ≥0∞) * ENNReal.ofReal s) :=
              tsum_le_tsum fun y => mul_le_mul_right (hstep y) _
          _ = (A.card : ℝ≥0∞) + (A'.card : ℝ≥0∞) + (r : ℝ≥0∞) * ENNReal.ofReal s := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      calc ∑' A', sampleSubset W s A' * _
          ≤ ∑' A', sampleSubset W s A' *
              ((A.card : ℝ≥0∞) + (A'.card : ℝ≥0∞) + (r : ℝ≥0∞) * ENNReal.ofReal s) :=
            tsum_le_tsum fun A' => mul_le_mul_right (hinner A') _
        _ = (A.card : ℝ≥0∞) + (∑' A', sampleSubset W s A' * (A'.card : ℝ≥0∞)) +
              (r : ℝ≥0∞) * ENNReal.ofReal s := by
            simp_rw [mul_add]
            rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
              PMF.tsum_coe, one_mul, one_mul]
        _ ≤ (A.card : ℝ≥0∞) + ENNReal.ofReal s + (r : ℝ≥0∞) * ENNReal.ofReal s :=
            add_le_add (add_le_add le_rfl (sampleSubset_expect_card_le W hs)) le_rfl
        _ = (A.card : ℝ≥0∞) + ((r + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal s := by
            rw [Nat.cast_add, Nat.cast_one]; ring

/-- **Expected query count bound** for `estimatedCentersLoop`:
`E[q] ≤ r * (s * |c| + |c| * T)`. -/
private theorem estimatedCentersLoop_expect_queries_le {V : Type} {Q : Type → Type}
    [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askD u v) = G.layerDist thr u v)
    (c : Finset V) (hc : c.Nonempty) {s : ℝ} (hs : 0 ≤ s) (T : ℕ) :
    ∀ (r : ℕ) (A W : Finset V) (dA : V → WithTop ℝ) (dt : V → V → WithTop ℝ),
      W ⊆ c →
      ∑' x, (estimatedCentersLoop askD c hc s T r A W dA dt).eval oracle x * (x.2 : ℝ≥0∞) ≤
        (r : ℝ≥0∞) * (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞)) := by
  classical
  intro r
  induction r with
  | zero =>
    intro A W dA dt _
    rw [estimatedCentersLoop_zero]
    split_ifs <;> simp
  | succ r ih =>
    intro A W dA dt hWc
    by_cases hW : W = ∅
    · subst hW
      rw [estimatedCentersLoop_succ_empty]
      simp
    · rw [estimatedCentersLoop_succ_nonempty _ _ _ _ _ _ _ _ hW, RandFreeM.eval_sample,
        Cslib.Probability.PMF.tsum_bind_mul]
      have hWle : (W.card : ℝ≥0∞) ≤ (c.card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_le_card hWc
      have hinner : ∀ A' : Finset V,
          ∑' x, (((RandFreeM.ofFreeM (queryDistProduct askD A' c dA dt)).bind fun st =>
              (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).bind fun Wnext =>
                estimatedCentersLoop askD c hc s T r (A ∪ A') Wnext st.1 st.2).eval oracle) x *
              (x.2 : ℝ≥0∞) ≤
            (A'.card : ℝ≥0∞) * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞) +
              (r : ℝ≥0∞) * (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞)) :=
        by
          intro A'
          rw [RandFreeM.eval_bind, RandFreeM.eval_ofFreeM, PMF.pure_bind,
            Cslib.Probability.PMF.tsum_map_mul, RandFreeM.eval_bind,
            Cslib.Probability.PMF.tsum_bind_mul]
          set st := (queryDistProduct askD A' c dA dt).eval oracle
          have hq1 : (queryDistProduct askD A' c dA dt).countQueries oracle = A'.card * c.card :=
            countQueries_queryDistProduct askD oracle A' c dA dt
          have hWsort_eq : (W.sort (· ≤ ·)).toFinset = W := by ext x; simp
          have hstep : ∀ y ∈ ((filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval
              oracle).support,
              ∑' z, (((estimatedCentersLoop askD c hc s T r (A ∪ A') y.1 st.1 st.2).eval oracle).map
                  (fun z => (z.1, y.2 + z.2))) z *
                  (((queryDistProduct askD A' c dA dt).countQueries oracle + z.2 : ℕ) : ℝ≥0∞) ≤
                (A'.card : ℝ≥0∞) * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞) +
                  (r : ℝ≥0∞) *
                    (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞)) := by
            intro y hy
            obtain ⟨hy_sub, hy_q, -⟩ :=
              filterActiveSet_support_props askD oracle G thr horacle c hc s T st.1
                (W.sort (· ≤ ·)) hy
            have hy_c : y.1 ⊆ c := (hWsort_eq ▸ hy_sub).trans hWc
            have hy_q_le : (y.2 : ℝ≥0∞) ≤ (c.card : ℝ≥0∞) * (T : ℝ≥0∞) := by
              rw [hy_q, Finset.length_sort, Nat.cast_mul]
              exact mul_le_mul_left hWle _
            rw [Cslib.Probability.PMF.tsum_map_mul, hq1]
            simp_rw [Nat.cast_add, Nat.cast_mul, mul_add]
            rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
              PMF.tsum_coe, one_mul, one_mul, ← add_assoc, ← mul_add]
            exact add_le_add (add_le_add le_rfl hy_q_le) (ih (A ∪ A') y.1 st.1 st.2 hy_c)
          calc ∑' y, (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval oracle y * _
              ≤ ∑' y, (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval oracle y *
                  ((A'.card : ℝ≥0∞) * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞) +
                    (r : ℝ≥0∞) *
                      (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞))) := by
                refine tsum_le_tsum fun y => ?_
                by_cases hy : y ∈ ((filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).eval
                    oracle).support
                · exact mul_le_mul_right (hstep y hy) _
                · rw [PMF.mem_support_iff, not_not] at hy
                  simp [hy]
            _ = (A'.card : ℝ≥0∞) * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞) +
                  (r : ℝ≥0∞) *
                    (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞)) := by
                rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      calc ∑' A', sampleSubset W s A' * _
          ≤ ∑' A', sampleSubset W s A' *
              ((A'.card : ℝ≥0∞) * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞) +
                (r : ℝ≥0∞) *
                  (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞))) :=
            tsum_le_tsum fun A' => mul_le_mul_right (hinner A') _
        _ = (∑' A', sampleSubset W s A' * (A'.card : ℝ≥0∞)) * (c.card : ℝ≥0∞) +
              (c.card : ℝ≥0∞) * (T : ℝ≥0∞) +
              (r : ℝ≥0∞) *
                (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞)) := by
            have hdist : ∀ A' : Finset V,
                sampleSubset W s A' *
                  ((A'.card : ℝ≥0∞) * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞) +
                    (r : ℝ≥0∞) *
                      (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞))) =
                  (sampleSubset W s A' * (A'.card : ℝ≥0∞)) * (c.card : ℝ≥0∞) +
                    sampleSubset W s A' * ((c.card : ℝ≥0∞) * (T : ℝ≥0∞)) +
                    sampleSubset W s A' * ((r : ℝ≥0∞) *
                      (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞))) :=
              fun A' => by ring
            simp_rw [hdist]
            rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
              ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, one_mul]
        _ ≤ ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞) +
              (r : ℝ≥0∞) *
                (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞)) :=
            add_le_add
              (add_le_add (mul_le_mul_left (sampleSubset_expect_card_le W hs) _) le_rfl) le_rfl
        _ = ((r + 1 : ℕ) : ℝ≥0∞) *
              (ENNReal.ofReal s * (c.card : ℝ≥0∞) + (c.card : ℝ≥0∞) * (T : ℝ≥0∞)) := by
            rw [Nat.cast_add, Nat.cast_one]; ring

/-! ### Headline KMZ Lemma 2.3 (`main.tex:1026-1029`) -/

/-- **Lemma (Rephrasing of Lemma 2.3 in Kannan–Mathieu–Zhou 2018, `main.tex:1026-1029`)**:
With `K = 36`, `16 ≤ |c|`, and `1 ≤ s`, with probability at least `1 / 4`, `ESTIMATED-CENTERS`
terminates after at most `456 * s * |c| * (log |c|)^2 * log (log |c|)` queries and outputs a
center set `out.centers ⊆ c` with `|out.centers| ≤ 12 * s * log |c|` and
`∀ w ∈ c, |C_{out.centers}(w) ∩ c| ≤ 6 * |c| / s`. -/
public theorem estimatedCenters_kmz_lemma {V : Type} {Q : Type → Type}
    [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askD u v) = G.layerDist thr u v)
    (c : Finset V) (hc : c.Nonempty) (hn : 16 ≤ c.card) {s : ℝ} (hs : 1 ≤ s) :
    (1 / 4 : ℝ≥0∞) ≤
      ((estimatedCenters askD c hc s 36).eval oracle).toOuterMeasure
        {x | ∃ out, x.1 = some out ∧
          (out.centers.card : ℝ) ≤ 12 * s * Real.log (c.card : ℝ) ∧
          (∀ w ∈ c, ((voronoiCluster G thr out.centers w ∩ c).card : ℝ) ≤ 6 * (c.card : ℝ) / s) ∧
          (x.2 : ℝ) ≤ 456 * s * (c.card : ℝ) * (Real.log (c.card : ℝ)) ^ 2 *
            Real.log (Real.log (c.card : ℝ))} := by
  classical
  set n : ℕ := c.card
  set T : ℕ := ecSampleSize 36 s n
  set R : ℕ := ecRoundBudget n
  set μ := (estimatedCenters askD c hc s 36).eval oracle
  have hμ_eq : μ =
      (estimatedCentersLoop askD c hc s T R ∅ c (fun _ => ⊤) (fun _ _ => ⊤)).eval oracle :=
    eval_estimatedCenters askD oracle c hc s 36
  have hlog2 : 2 < Real.log (n : ℝ) := two_lt_log_of_ge_sixteen hn
  have hll1 : 1 < Real.log (Real.log (n : ℝ)) := one_lt_log_log_of_ge_sixteen hn
  have hs0 : 0 < s := by linarith
  have hTpos : 0 < T := ecSampleSize_pos 36 s n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hR_le3 : (R : ℝ) ≤ 3 * Real.log (n : ℝ) := ecRoundBudget_le_three_mul_log hn
  have hT_ge36 : 36 * s * Real.log (n : ℝ) ≤ (T : ℝ) := le_ecSampleSize_36 hs0.le hn
  have hT_le37 : (T : ℝ) ≤ 37 * s * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
    ecSampleSize_36_le hs hn
  have hbad1 : μ.toOuterMeasure {x | BadECOutcome G thr c s x.1} ≤ ENNReal.ofReal (5 / 32) := by
    have hloop := estimatedCentersLoop_bad_prob_le askD oracle G thr horacle c hc hs0 hTpos
      R ∅ c (fun _ => ⊤) (fun _ _ => ⊤) Finset.Subset.rfl
      (fun v _ => (G.layerDistSet_empty thr v).symm)
      (fun _ ha => absurd ha (Finset.notMem_empty _))
      (fun _ hw hnot => absurd hw hnot)
    rw [← hμ_eq] at hloop
    have h4R_ge : (32 : ℝ) * (n : ℝ) ≤ (4 : ℝ) ^ R := by
      have hlog4 : (1 : ℝ) < Real.log 4 := by
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
          norm_num
        linarith [Real.log_two_gt_d9]
      have hR_ge : 2 * Real.log (n : ℝ) + 1 ≤ (R : ℝ) := le_ecRoundBudget n
      have hexp_ge : Real.exp (2 * Real.log (n : ℝ) + 1) ≤ (4 : ℝ) ^ R := by
        rw [← Real.rpow_natCast 4 R, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h2n2 : (2 : ℝ) * (n : ℝ) ^ 2 ≤ Real.exp (2 * Real.log (n : ℝ) + 1) := by
        rw [Real.exp_add,
          show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith [sq_nonneg (n : ℝ)]
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hterm1 : (n : ℝ≥0∞) / (4 : ℝ≥0∞) ^ R ≤ ENNReal.ofReal (1 / 32) := by
      rw [← ENNReal.ofReal_natCast n, show (4 : ℝ≥0∞) ^ R = ENNReal.ofReal ((4 : ℝ) ^ R) by
        rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ R)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)]
      linarith
    have hterm2 : (R : ℝ≥0∞) * (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((T : ℝ) / (12 * s)))) ≤
        ENNReal.ofReal (1 / 8) := by
      rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg R),
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg n))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_le : Real.exp (-((T : ℝ) / (12 * s))) ≤ ((n : ℝ) ^ 3)⁻¹ := by
        have h3log : 3 * Real.log (n : ℝ) ≤ (T : ℝ) / (12 * s) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 12 * s)]
          linarith
        calc Real.exp (-((T : ℝ) / (12 * s)))
            ≤ Real.exp (-(3 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (3 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
          _ = ((n : ℝ) ^ 3)⁻¹ := by
              rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
                Real.exp_nat_mul, Real.exp_log hn_pos]
      have hR_le_2n : (R : ℝ) ≤ 2 * (n : ℝ) := by
        have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
        linarith [ecRoundBudget_le (by omega : 1 ≤ n)]
      have h1 : (R : ℝ) * (n : ℝ) * Real.exp (-((T : ℝ) / (12 * s))) ≤
          (2 * (n : ℝ)) * (n : ℝ) * ((n : ℝ) ^ 3)⁻¹ := by
        have h1a := mul_le_mul_of_nonneg_left hexp_le
          (mul_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg n))
        have h1b := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hR_le_2n hn_pos.le)
          (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3))
        exact h1a.trans h1b
      have h2 : (2 * (n : ℝ)) * (n : ℝ) * ((n : ℝ) ^ 3)⁻¹ = 2 / (n : ℝ) := by
        field_simp
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : 2 / (n : ℝ) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
      linarith
    calc μ.toOuterMeasure {x | BadECOutcome G thr c s x.1}
        ≤ (n : ℝ≥0∞) / (4 : ℝ≥0∞) ^ R +
            (R : ℝ≥0∞) * (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((T : ℝ) / (12 * s)))) := hloop
      _ ≤ ENNReal.ofReal (1 / 32) + ENNReal.ofReal (1 / 8) := add_le_add hterm1 hterm2
      _ = ENNReal.ofReal (5 / 32) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hbad2 : μ.toOuterMeasure {x | ENNReal.ofReal (12 * s * Real.log (n : ℝ)) ≤
      optionCentersCard x.1} ≤ ENNReal.ofReal (1 / 4) := by
    have h12pos : 0 < 12 * s * Real.log (n : ℝ) := by positivity
    have hmark := pmf_markov_ennreal μ (fun x => optionCentersCard x.1)
      (ENNReal.ofReal_pos.mpr h12pos).ne' ENNReal.ofReal_ne_top
    have hexp := estimatedCentersLoop_expect_centers_le askD oracle c hc hs0.le T R
      ∅ c (fun _ => ⊤) (fun _ _ => ⊤)
    rw [← hμ_eq, Finset.card_empty, Nat.cast_zero, zero_add] at hexp
    have hRs : (R : ℝ≥0∞) * ENNReal.ofReal s ≤ ENNReal.ofReal (3 * s * Real.log (n : ℝ)) := by
      rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    calc μ.toOuterMeasure {x | ENNReal.ofReal (12 * s * Real.log (n : ℝ)) ≤ optionCentersCard x.1}
        ≤ (∑' x, μ x * optionCentersCard x.1) / ENNReal.ofReal (12 * s * Real.log (n : ℝ)) := hmark
      _ ≤ ENNReal.ofReal (3 * s * Real.log (n : ℝ)) / ENNReal.ofReal (12 * s * Real.log (n : ℝ)) :=
          ENNReal.div_le_div_right (hexp.trans hRs) _
      _ = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_div_of_pos h12pos]
          congr 1
          field_simp
          ring
  set Qbound : ℝ := 456 * s * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ))
  have hQpos : 0 < Qbound := by positivity
  have hbad3 : μ.toOuterMeasure {x | ENNReal.ofReal Qbound ≤ (x.2 : ℝ≥0∞)} ≤
      ENNReal.ofReal (1 / 4) := by
    have hmark := pmf_markov_ennreal μ (fun x => (x.2 : ℝ≥0∞))
      (ENNReal.ofReal_pos.mpr hQpos).ne' ENNReal.ofReal_ne_top
    have hexp := estimatedCentersLoop_expect_queries_le askD oracle G thr horacle c hc hs0.le T R
      ∅ c (fun _ => ⊤) (fun _ _ => ⊤) Finset.Subset.rfl
    rw [← hμ_eq] at hexp
    have hE_le : (R : ℝ≥0∞) * (ENNReal.ofReal s * (n : ℝ≥0∞) + (n : ℝ≥0∞) * (T : ℝ≥0∞)) ≤
        ENNReal.ofReal (Qbound / 4) := by
      rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast T,
        ← ENNReal.ofReal_mul hs0.le, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsn : s * (n : ℝ) ≤
          s * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
        have h1 : 1 ≤ Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by nlinarith
        nlinarith [mul_nonneg hs0.le hn_pos.le]
      have hnT : (n : ℝ) * (T : ℝ) ≤
          37 * s * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hT_le37 hn_pos.le
        linarith
      have hsum : s * (n : ℝ) + (n : ℝ) * (T : ℝ) ≤
          38 * s * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by linarith
      have hR_mul : (R : ℝ) * (s * (n : ℝ) + (n : ℝ) * (T : ℝ)) ≤
          (3 * Real.log (n : ℝ)) *
            (38 * s * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
        mul_le_mul hR_le3 hsum (by positivity) (by positivity)
      have hQ4 : (3 * Real.log (n : ℝ)) *
          (38 * s * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) = Qbound / 4 := by
        simp only [Qbound]; ring
      linarith
    calc μ.toOuterMeasure {x | ENNReal.ofReal Qbound ≤ (x.2 : ℝ≥0∞)}
        ≤ (∑' x, μ x * (x.2 : ℝ≥0∞)) / ENNReal.ofReal Qbound := hmark
      _ ≤ ENNReal.ofReal (Qbound / 4) / ENNReal.ofReal Qbound :=
          ENNReal.div_le_div_right (hexp.trans hE_le) _
      _ = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_div_of_pos hQpos]
          congr 1
          field_simp
  set GoodSet : Set (Option (EstimatedCentersOutput V) × ℕ) :=
    {x | ∃ out, x.1 = some out ∧
      (out.centers.card : ℝ) ≤ 12 * s * Real.log (n : ℝ) ∧
      (∀ w ∈ c, ((voronoiCluster G thr out.centers w ∩ c).card : ℝ) ≤ 6 * (n : ℝ) / s) ∧
      (x.2 : ℝ) ≤ Qbound}
  have hcompl_sub : GoodSetᶜ ⊆
      {x | BadECOutcome G thr c s x.1} ∪
        ({x | ENNReal.ofReal (12 * s * Real.log (n : ℝ)) ≤ optionCentersCard x.1} ∪
          {x | ENNReal.ofReal Qbound ≤ (x.2 : ℝ≥0∞)}) := by
    intro x hx
    by_cases h1 : BadECOutcome G thr c s x.1
    · exact Or.inl h1
    · right
      cases ho : x.1 with
      | none =>
        rw [ho] at h1
        exact absurd trivial h1
      | some out =>
        rw [ho] at h1
        simp only [BadECOutcome, not_not] at h1
        by_cases h2 : (out.centers.card : ℝ) ≤ 12 * s * Real.log (n : ℝ)
        · right
          by_contra h3
          have h3' : (x.2 : ℝ) ≤ Qbound := by
            simp only [Set.mem_ofPred_eq, ← ENNReal.ofReal_natCast x.2] at h3
            have hlt : (x.2 : ℝ) < Qbound := by
              by_contra hge
              push Not at hge
              exact h3 (ENNReal.ofReal_le_ofReal hge)
            exact hlt.le
          exact hx ⟨out, ho, h2, h1, h3'⟩
        · left
          push Not at h2
          simp only [Set.mem_ofPred_eq, ho, optionCentersCard, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal h2.le
  have hcompl_le : μ.toOuterMeasure GoodSetᶜ ≤ ENNReal.ofReal (21 / 32) := by
    calc μ.toOuterMeasure GoodSetᶜ
        ≤ μ.toOuterMeasure ({x | BadECOutcome G thr c s x.1} ∪
            ({x | ENNReal.ofReal (12 * s * Real.log (n : ℝ)) ≤ optionCentersCard x.1} ∪
              {x | ENNReal.ofReal Qbound ≤ (x.2 : ℝ≥0∞)})) :=
          MeasureTheory.measure_mono hcompl_sub
      _ ≤ μ.toOuterMeasure {x | BadECOutcome G thr c s x.1} +
            (μ.toOuterMeasure
                {x | ENNReal.ofReal (12 * s * Real.log (n : ℝ)) ≤ optionCentersCard x.1} +
              μ.toOuterMeasure {x | ENNReal.ofReal Qbound ≤ (x.2 : ℝ≥0∞)}) :=
          (MeasureTheory.measure_union_le _ _).trans
            (add_le_add le_rfl (MeasureTheory.measure_union_le _ _))
      _ ≤ ENNReal.ofReal (5 / 32) + (ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4)) :=
          add_le_add hbad1 (add_le_add hbad2 hbad3)
      _ = ENNReal.ofReal (21 / 32) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hsum1 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal μ GoodSet
  have hq : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  have h14 : (1 / 4 : ℝ≥0∞) + ENNReal.ofReal (21 / 32) ≤ 1 := by
    rw [hq, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hle_sum : (1 / 4 : ℝ≥0∞) + μ.toOuterMeasure GoodSetᶜ ≤
      μ.toOuterMeasure GoodSet + μ.toOuterMeasure GoodSetᶜ := by
    rw [hsum1]
    exact (add_le_add le_rfl hcompl_le).trans h14
  exact (ENNReal.add_le_add_iff_right (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)).mp hle_sum

/-! ### Unconditional One-Round All-Centers Success Probability -/

/-- **Unconditional one-round success lower bound**: for any nonempty `c`, `0 < s`, and `K : ℝ`,
with probability at least `(min 1 (s / |c|)) ^ |c| > 0`, `ESTIMATED-CENTERS` returns `some out`
with `out.centers = c` in exactly `|c|^2 + |c| * ecSampleSize K s |c|` queries. -/
public theorem estimatedCenters_all_centers_prob_ge {V : Type} {Q : Type → Type}
    [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askD u v) = G.layerDist thr u v)
    (c : Finset V) (hc : c.Nonempty) {s : ℝ} (hs : 0 < s) (K : ℝ) :
    ENNReal.ofReal ((min 1 (s / (c.card : ℝ))) ^ c.card) ≤
      ((estimatedCenters askD c hc s K).eval oracle).toOuterMeasure
        {x | ∃ out, x.1 = some out ∧ out.centers = c ∧
          x.2 = c.card * c.card + c.card * ecSampleSize K s c.card} := by
  classical
  have hcne : c ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hc
  rw [eval_estimatedCenters, ecRoundBudget_eq,
    estimatedCentersLoop_succ_nonempty _ _ _ _ _ _ _ _ hcne, RandFreeM.eval_sample,
    toOuterMeasure_bind]
  set S : Set (Option (EstimatedCentersOutput V) × ℕ) :=
    {x | ∃ out, x.1 = some out ∧ out.centers = c ∧
      x.2 = c.card * c.card + c.card * ecSampleSize K s c.card}
  have hle_single := le_tsum (f := fun A' : Finset V =>
    sampleSubset c s A' *
      (((RandFreeM.ofFreeM (queryDistProduct askD A' c (fun _ => ⊤) (fun _ _ => ⊤))).bind
        fun st =>
          (filterActiveSet askD c hc s (ecSampleSize K s c.card) st.1 (c.sort (· ≤ ·))).bind
            fun Wnext =>
              estimatedCentersLoop askD c hc s (ecSampleSize K s c.card)
                ⌈2 * Real.log (c.card : ℝ)⌉₊ (∅ ∪ A') Wnext st.1 st.2).eval
        oracle).toOuterMeasure S) c
  refine (sampleSubset_self_ge c hs.le).trans ?_
  calc sampleSubset c s c
      = sampleSubset c s c * 1 := (mul_one _).symm
    _ ≤ _ := by
        refine (mul_le_mul_right ?_ _).trans hle_single
        rw [RandFreeM.eval_bind, RandFreeM.eval_ofFreeM, PMF.pure_bind, toOuterMeasure_map,
          RandFreeM.eval_bind]
        set st := (queryDistProduct askD c c (fun _ => ⊤) (fun _ _ => ⊤)).eval oracle
        obtain ⟨hdA1, -⟩ := eval_queryDistProduct askD oracle G thr horacle ∅ c c
          (fun _ => ⊤) (fun _ _ => ⊤)
          (fun v _ => (G.layerDistSet_empty thr v).symm)
          (fun _ ha => absurd ha (Finset.notMem_empty _))
        have hdA_zero : ∀ v ∈ c, st.1 v = 0 := by
          intro v hv
          rw [hdA1 v hv, Finset.empty_union]
          refine le_antisymm ?_ ?_
          · exact (G.layerDistSet_le thr hv v).trans_eq (G.layerDist_self thr v)
          · obtain ⟨a, _, ha⟩ := G.exists_layerDist_eq_layerDistSet thr hc v
            rw [← ha]
            exact layerDist_nonneg G thr a v
        rw [filterActiveSet_eq_pure_empty_of_zero askD oracle G thr horacle c hc hs
          (ecSampleSize K s c.card) st.1 hdA_zero (c.sort (· ≤ ·)), PMF.pure_bind]
        have hloop_empty :
            (estimatedCentersLoop askD c hc s (ecSampleSize K s c.card)
              ⌈2 * Real.log (c.card : ℝ)⌉₊ (∅ ∪ c) ∅ st.1 st.2).eval oracle =
              PMF.pure (some ⟨c, st.1, st.2⟩, 0) := by
          cases hrb : ⌈2 * Real.log (c.card : ℝ)⌉₊ with
          | zero =>
            rw [estimatedCentersLoop_zero, ite_eq_left rfl, RandFreeM.eval_pure, Finset.empty_union]
          | succ m =>
            rw [estimatedCentersLoop_succ_empty, RandFreeM.eval_pure, Finset.empty_union]
        rw [hloop_empty, pmf_map_pure, PMF.toOuterMeasure_pure_apply]
        have hmem : (some ⟨c, st.1, st.2⟩,
            (c.sort (· ≤ ·)).length * ecSampleSize K s c.card + 0) ∈
            (fun y : Option (EstimatedCentersOutput V) × ℕ =>
              (y.1, (queryDistProduct askD c c (fun _ => ⊤) (fun _ _ => ⊤)).countQueries oracle +
                y.2)) ⁻¹' S := by
          refine ⟨⟨c, st.1, st.2⟩, rfl, rfl, ?_⟩
          rw [countQueries_queryDistProduct, Finset.length_sort, add_zero]
        rw [ite_eq_left hmem]

end Papers.arxiv_2511_14882
