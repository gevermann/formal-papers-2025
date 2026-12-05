module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, Piotr Indyk, "Even Faster
   Algorithm for the Chamfer Distance", arXiv:2505.08957, https://arxiv.org/abs/2505.08957.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Algorithms.Lean.Query.Select.Cost
public import CslibFrontier.Foundations.Data.Finset.Median
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2505_08957.Defs
public import Papers.arxiv_2505_08957.TournamentCauchy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: The Depth-2 `Tournament` Algorithm

Formalization of Section 4 (`Tournament`, Figure 2, L736–895) of Ying Feng and Piotr Indyk,
*Even Faster Algorithm for the Chamfer Distance* (`arXiv:2505.08957`):
- **Lemma 4.2 (`lemma_large`)**: Uniform sample `S̄` of size `w ≥ 90 t log t log n` hits a
  `2`-approximate near neighbor with probability `≥ 1 - 1 / (10 t)` when
  `|S| ≥ n / (30 t log n)` (`t ≥ 4`).
- **Lemma 4.4 (`lemma_unique`)**: For `P' ⊆ P \ S` and `r ≥ 800 (2 log t + log log n)`,
  `Pr[∃ p ∈ P', med_p ≤ med_{p*}] ≤ 2 (|P'| + 1) / (t² log n)`.
- **Lemma 4.5 (`lemma_root`) & Lemma 4.3 (`lemma_small`)**: Random equal-block partition into
  blocks of size `1 ≤ b ≤ log n` isolates `p*` in its block and selects `p* ∈ S̃` with probability
  `≥ 1 - 1 / (10 t)` when `|S| < n / (30 t log n)` (`t ≥ 40`).
- **Theorem 4.6 (`theorem_tournament_correct`)**: Simultaneous `2`-approximation for all `t ≥ 40`
  queries with probability `≥ 9 / 10`, with fixed-coin query function `tournamentEst`.
- **Theorem 4.7 (`theorem_tournament_time`, `theorem_tournament_time_chamfer_regime`)**:
  Linear-time median selection via `Cslib.Query.select_countQueries_le` (`[BFP73]`), repaired
  general runtime `O(n (d + t) (log t + log log n) + n d t / log n + d t² log t log n)`, and
  Chamfer-regime specialization `O(n d (log log n + log(1/ε)) / ε²)`.

## Main definitions

* `Papers.arxiv_2505_08957.tournamentMeasure`, `Papers.arxiv_2505_08957.tournamentEst`:
  joint probability space and deterministic-given-coins query distance estimator.
* `Papers.arxiv_2505_08957.tournamentTotalCost`: operation-count model for `Tournament`.

## Main results

* `Papers.arxiv_2505_08957.lemma_large` (Lemma 4.2), `lemma_unique` (Lemma 4.4),
  `lemma_root` (Lemma 4.5), `lemma_small` (Lemma 4.3).
* `Papers.arxiv_2505_08957.theorem_tournament_correct` (Theorem 4.6).
* `Papers.arxiv_2505_08957.theorem_tournament_time` (Theorem 4.7, repaired),
  `Papers.arxiv_2505_08957.median_selection_queries_le` (`[BFP73]` selection recall), and
  `Papers.arxiv_2505_08957.theorem_tournament_time_chamfer_regime`.
-/

public section

namespace Papers.arxiv_2505_08957

open MeasureTheory ProbabilityTheory Finset Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### `Tournament` Data Structure, Case 1 (`Lemma 4.2`), and Case 2 (`Lemmas 4.3–4.5`) -/

/-- The `2`-approximate nearest-neighbor index set `S(q) = {i : Fin n | ‖q - P i‖₁ ≤ 2 opt_q}`
(Section 4, L810). -/
noncomputable def approxNearNeighbors {n d : ℕ} (P : Fin n → Fin d → ℝ)
    (hP : (Finset.univ.image P).Nonempty) (q : Fin d → ℝ) : Finset (Fin n) :=
  let : DecidablePred
      (fun i : Fin n ↦ l1Dist q (P i) ≤ 2 * optDist (Finset.univ.image P) hP q) :=
    Classical.decPred _
  Finset.univ.filter fun i : Fin n ↦ l1Dist q (P i) ≤ 2 * optDist (Finset.univ.image P) hP q

/-- Membership characterization for `approxNearNeighbors`. -/
theorem mem_approxNearNeighbors {n d : ℕ} (P : Fin n → Fin d → ℝ)
    (hP : (Finset.univ.image P).Nonempty) (q : Fin d → ℝ) (i : Fin n) :
    i ∈ approxNearNeighbors P hP q ↔ l1Dist q (P i) ≤ 2 * optDist (Finset.univ.image P) hP q := by
  unfold approxNearNeighbors
  simp

/-- Nearest-neighbor index `i*` achieving `l1Dist q (P i*) = optDist (image P) q`. -/
theorem exists_nearestNeighbor_idx {n d : ℕ} (P : Fin n → Fin d → ℝ)
    (hP : (Finset.univ.image P).Nonempty) (q : Fin d → ℝ) :
    ∃ iStar : Fin n, l1Dist q (P iStar) = optDist (Finset.univ.image P) hP q := by
  obtain ⟨p, hp_mem, hp_eq⟩ := exists_nearestNeighbor (Finset.univ.image P) hP q
  rw [Finset.mem_image] at hp_mem
  obtain ⟨iStar, _, rfl⟩ := hp_mem
  exact ⟨iStar, hp_eq⟩

/-- Uniform probability measure on `w` i.i.d. uniform draws from `Fin n` (for `S̄`). -/
noncomputable def uniformSampleMeasure (n w : ℕ) (hn : 0 < n) : Measure (Fin w → Fin n) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (PMF.uniformOfFintype (Fin w → Fin n)).toMeasure

/-- `uniformSampleMeasure n w hn` is a probability measure. -/
theorem isProbabilityMeasure_uniformSampleMeasure (n w : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (uniformSampleMeasure n w hn) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold uniformSampleMeasure
  infer_instance

/-- Minimum exact `ℓ₁` distance from query `q` over the sampled subset `s : Fin w → Fin n`. -/
noncomputable def sBarMinDist {n d w : ℕ} (hw : 0 < w) (P : Fin n → Fin d → ℝ)
    (s : Fin w → Fin n) (q : Fin d → ℝ) : ℝ :=
  Finset.inf' Finset.univ ⟨⟨0, hw⟩, Finset.mem_univ _⟩ fun j : Fin w ↦ l1Dist q (P (s j))

/-- `optDist ≤ sBarMinDist`. -/
theorem optDist_le_sBarMinDist {n d w : ℕ} (hw : 0 < w) (P : Fin n → Fin d → ℝ)
    (hP : (Finset.univ.image P).Nonempty) (s : Fin w → Fin n) (q : Fin d → ℝ) :
    optDist (Finset.univ.image P) hP q ≤ sBarMinDist hw P s q := by
  unfold sBarMinDist
  refine Finset.le_inf' _ _ fun j _ ↦ ?_
  exact optDist_le hP q (Finset.mem_image_of_mem P (Finset.mem_univ (s j)))

/-- **Lemma 4.2 (`lemma_large`, Case 1, Section 4, L813–820)**:
When `n ≥ 2`, `t ≥ 4`, `w ≥ 90 * t * log t * log n`, and
`|S(q)| ≥ n / (30 * t * log n)`, the uniform sample `S̄` of size `w` satisfies
`sBarMinDist ≤ 2 * optDist` with probability at least `1 - 1 / (10 * t)`. -/
theorem lemma_large {n d t w : ℕ} (hn : 2 ≤ n) (ht : 4 ≤ t) (hw_pos : 0 < w)
    (hw : 90 * (t : ℝ) * Real.log t * Real.log n ≤ (w : ℝ))
    (P : Fin n → Fin d → ℝ) (hP : (Finset.univ.image P).Nonempty) (q : Fin d → ℝ)
    (hS : (n : ℝ) / (30 * (t : ℝ) * Real.log n) ≤ ((approxNearNeighbors P hP q).card : ℝ)) :
    1 - 1 / (10 * (t : ℝ)) ≤
      (uniformSampleMeasure n w (by omega)).real
        {s : Fin w → Fin n |
          sBarMinDist hw_pos P s q ≤ 2 * optDist (Finset.univ.image P) hP q} := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsProbabilityMeasure (uniformSampleMeasure n w (by omega)) :=
    isProbabilityMeasure_uniformSampleMeasure n w (by omega)
  set S := approxNearNeighbors P hP q
  set Bad : Set (Fin w → Fin n) := {s | ∀ j : Fin w, s j ∉ S}
  have hsub : Badᶜ ⊆ {s | sBarMinDist hw_pos P s q ≤ 2 * optDist (Finset.univ.image P) hP q} := by
    intro s hs
    simp only [Set.mem_compl_iff, Bad, Set.mem_ofPred_eq, not_forall, not_not] at hs
    obtain ⟨j, hj⟩ := hs
    rw [mem_approxNearNeighbors] at hj
    exact le_trans (Finset.inf'_le (f := fun k : Fin w ↦ l1Dist q (P (s k))) (Finset.mem_univ j)) hj
  have hmono : (uniformSampleMeasure n w (by omega)).real Badᶜ ≤
      (uniformSampleMeasure n w (by omega)).real
        {s | sBarMinDist hw_pos P s q ≤ 2 * optDist (Finset.univ.image P) hP q} :=
    measureReal_mono hsub
  rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete)] at hmono
  -- Compute exact probability of Bad: ((n - |S|) / n) ^ w
  have hbad_eq : (uniformSampleMeasure n w (by omega)).real Bad =
      (1 - (S.card : ℝ) / (n : ℝ)) ^ w := by
    classical
    unfold uniformSampleMeasure
    rw [Measure.real_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hcard_bad : (Finset.univ.filter fun s : Fin w → Fin n ↦ s ∈ Bad).card =
        (n - S.card) ^ w := by
      have hfin : (Finset.univ.filter fun s : Fin w → Fin n ↦ s ∈ Bad) =
          Fintype.piFinset (fun _ : Fin w ↦ Finset.univ \ S) := by
        ext s
        simp [Bad, Fintype.mem_piFinset]
      rw [hfin, Fintype.card_piFinset]
      simp [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
    have hsum : ∑ s : Fin w → Fin n,
        (if s ∈ Bad then ((PMF.uniformOfFintype (Fin w → Fin n)) s).toReal else 0) =
        ((Finset.univ.filter fun s : Fin w → Fin n ↦ s ∈ Bad).card : ℝ) / (n : ℝ) ^ w := by
      rw [← Finset.sum_filter]
      have hterm : ∀ s : Fin w → Fin n,
          ((PMF.uniformOfFintype (Fin w → Fin n)) s).toReal = (1 : ℝ) / (n : ℝ) ^ w := fun s ↦ by
        simp [PMF.uniformOfFintype_apply, Fintype.card_pi, Finset.prod_const, Fintype.card_fin]
      simp_rw [hterm]
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    trans ((Finset.univ.filter fun s : Fin w → Fin n ↦ s ∈ Bad).card : ℝ) / (n : ℝ) ^ w
    · exact (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl).trans hsum
    rw [hcard_bad]
    have hSle : S.card ≤ n := by
      calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
        _ = n := Fintype.card_fin n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Nat.cast_pow, Nat.cast_sub hSle, ← div_pow, sub_div, div_self hn_pos.ne']
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hfrac : 1 / (30 * (t : ℝ) * Real.log n) ≤ (S.card : ℝ) / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have := mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ 30 * (t : ℝ) * Real.log n)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have hbase_nonneg : 0 ≤ 1 - (S.card : ℝ) / (n : ℝ) := by
    have hSle : (S.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
        _ = n := Fintype.card_fin n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [sub_nonneg, div_le_one hn_pos]; exact hSle
  have hbase_le : 1 - (S.card : ℝ) / (n : ℝ) ≤ Real.exp (-(1 / (30 * (t : ℝ) * Real.log n))) := by
    calc 1 - (S.card : ℝ) / (n : ℝ)
        ≤ 1 - 1 / (30 * (t : ℝ) * Real.log n) := by linarith
      _ ≤ Real.exp (-(1 / (30 * (t : ℝ) * Real.log n))) := by
          linarith [Real.add_one_le_exp (-(1 / (30 * (t : ℝ) * Real.log n)))]
  have hpow_le : (1 - (S.card : ℝ) / (n : ℝ)) ^ w ≤ Real.exp (-(3 * Real.log t)) := by
    calc (1 - (S.card : ℝ) / (n : ℝ)) ^ w
        ≤ (Real.exp (-(1 / (30 * (t : ℝ) * Real.log n)))) ^ w :=
          pow_le_pow_left₀ hbase_nonneg hbase_le w
      _ = Real.exp (-((w : ℝ) / (30 * (t : ℝ) * Real.log n))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(3 * Real.log t)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
          linarith
  have hexp_le : Real.exp (-(3 * Real.log t)) ≤ 1 / (10 * (t : ℝ)) := by
    have h1 : Real.exp (-(3 * Real.log t)) = ((t : ℝ) ^ 3)⁻¹ := by
      rw [Real.exp_neg, show (3 : ℝ) * Real.log t = ((3 : ℕ) : ℝ) * Real.log t by norm_num,
        Real.exp_nat_mul, Real.exp_log ht_pos]
    rw [h1, one_div]
    refine inv_anti₀ (by positivity) ?_
    have ht_ge : (4 : ℝ) ≤ t := by exact_mod_cast ht
    have ht_sq : (16 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    have hcube : (t : ℝ) ^ 3 = (t : ℝ) ^ 2 * (t : ℝ) := by ring
    nlinarith
  linarith

/-- Projected median distance `med_p(V) := median_{j ∈ [r]} |v_j ⬝ᵥ (q - p)|`. -/
noncomputable def projMedian {r d : ℕ} (V : Fin r → Fin d → ℝ) (q p : Fin d → ℝ) : ℝ :=
  Cslib.median fun j : Fin r ↦ |V j ⬝ᵥ (q - p)|

/-- **Lemma 4.4 (`lemma_unique`, Section 4, L830–841)** with an explicit measurable cover:
there is a measurable set `M` covering `{V | ∃ i ∈ P', med_i ≤ med_{i*}}` with
`Pr[M] ≤ 2 * (|P'| + 1) / (t^2 * log n)`. -/
theorem lemma_unique_bad_cover {n d t r : ℕ} (hn : 3 ≤ n) (ht : 1 ≤ t) (hr_pos : 1 ≤ r)
    (hr : 800 * (2 * Real.log t + Real.log (Real.log n)) ≤ (r : ℝ))
    (P : Fin n → Fin d → ℝ) (q : Fin d → ℝ) (iStar : Fin n) (P' : Finset (Fin n))
    (hP' : ∀ i ∈ P', 2 * l1Dist q (P iStar) < l1Dist q (P i)) :
    ∃ M : Set (Fin r → Fin d → ℝ), MeasurableSet M ∧
      {V : Fin r → Fin d → ℝ | ∃ i ∈ P', projMedian V q (P i) ≤ projMedian V q (P iStar)} ⊆ M ∧
      (cauchyProjMeasure r d).real M ≤ 2 * ((P'.card : ℝ) + 1) / ((t : ℝ) ^ 2 * Real.log n) := by
  have : IsProbabilityMeasure (cauchyProjMeasure r d) := isProbabilityMeasure_cauchyProjMeasure r d
  set μ := cauchyProjMeasure r d
  have hexp_le : 2 * Real.exp (-((r : ℝ) * (1 / 4 : ℝ) ^ 2 / 50)) ≤
      2 / ((t : ℝ) ^ 2 * Real.log n) := by
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h1 : -((r : ℝ) * (1 / 4 : ℝ) ^ 2 / 50) ≤ -(2 * Real.log t + Real.log (Real.log n)) := by
      linarith
    have h2 : Real.exp (-(2 * Real.log t + Real.log (Real.log n))) =
        1 / ((t : ℝ) ^ 2 * Real.log n) := by
      rw [Real.exp_neg, Real.exp_add,
        show (2 : ℝ) * Real.log t = ((2 : ℕ) : ℝ) * Real.log t by norm_num,
        Real.exp_nat_mul, Real.exp_log ht_pos, Real.exp_log hlogn_pos, one_div]
    have h3 := Real.exp_le_exp.mpr h1
    rw [h2] at h3
    calc 2 * Real.exp (-((r : ℝ) * (1 / 4 : ℝ) ^ 2 / 50))
        ≤ 2 * (1 / ((t : ℝ) ^ 2 * Real.log n)) := by linarith
      _ = 2 / ((t : ℝ) ^ 2 * Real.log n) := by ring
  have hcov : ∀ i : Fin n, ∃ B : Set (Fin r → Fin d → ℝ), MeasurableSet B ∧
      {V | ¬ ((3 / 4 : ℝ) * l1Dist q (P i) ≤ projMedian V q (P i) ∧
              projMedian V q (P i) ≤ (5 / 4 : ℝ) * l1Dist q (P i))} ⊆ B ∧
      μ.real B ≤ 2 / ((t : ℝ) ^ 2 * Real.log n) := by
    intro i
    obtain ⟨B, hBm, hBsub, hBle⟩ :=
      lemma_comparison_bad_cover (r := r) hr_pos q (P i) (c := 1 / 4) (by norm_num) (by norm_num)
    refine ⟨B, hBm, ?_, le_trans hBle hexp_le⟩
    intro V hV
    apply hBsub
    simpa only [Set.mem_ofPred_eq, projMedian, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num,
      show (1 + (1 / 4 : ℝ)) = 5 / 4 by norm_num] using hV
  choose B hBm hBsub hBle using hcov
  let M : Set (Fin r → Fin d → ℝ) := (⋃ i ∈ P', B i) ∪ B iStar
  have hM_meas : MeasurableSet M :=
    (Finset.measurableSet_biUnion P' fun i _ ↦ hBm i).union (hBm iStar)
  refine ⟨M, hM_meas, ?_, ?_⟩
  · intro V ⟨i, hiP', hmed⟩
    by_contra hnot
    simp only [M, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    have hgi : (3 / 4 : ℝ) * l1Dist q (P i) ≤ projMedian V q (P i) ∧
        projMedian V q (P i) ≤ (5 / 4 : ℝ) * l1Dist q (P i) := by
      by_contra hc; exact hnot.1 i hiP' (hBsub i hc)
    have hgs : (3 / 4 : ℝ) * l1Dist q (P iStar) ≤ projMedian V q (P iStar) ∧
        projMedian V q (P iStar) ≤ (5 / 4 : ℝ) * l1Dist q (P iStar) := by
      by_contra hc; exact hnot.2 (hBsub iStar hc)
    have hgt := hP' i hiP'
    have hnn := l1Dist_nonneg q (P iStar)
    linarith
  · have h1 : μ.real M ≤ μ.real (⋃ i ∈ P', B i) + μ.real (B iStar) :=
      measureReal_union_le _ _
    have h2 : μ.real (⋃ i ∈ P', B i) ≤ ∑ i ∈ P', μ.real (B i) :=
      measureReal_biUnion_finset_le P' B
    have h3 : ∑ i ∈ P', μ.real (B i) ≤ (P'.card : ℝ) * (2 / ((t : ℝ) ^ 2 * Real.log n)) := by
      calc ∑ i ∈ P', μ.real (B i)
          ≤ ∑ _i ∈ P', (2 / ((t : ℝ) ^ 2 * Real.log n)) := Finset.sum_le_sum fun i _ ↦ hBle i
        _ = (P'.card : ℝ) * (2 / ((t : ℝ) ^ 2 * Real.log n)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h4 := hBle iStar
    calc μ.real M ≤ (P'.card : ℝ) * (2 / ((t : ℝ) ^ 2 * Real.log n)) +
          2 / ((t : ℝ) ^ 2 * Real.log n) := by linarith
      _ = 2 * ((P'.card : ℝ) + 1) / ((t : ℝ) ^ 2 * Real.log n) := by ring

/-- **Lemma 4.4 (`lemma_unique`, Section 4, L830–841)**:
Let `P' ⊆ P \ S`, and let `r ≥ 800 * (2 * log t + log (log n))` (`n ≥ 3`, `t ≥ 1`, `r ≥ 1`).
Then `Pr[∃ i ∈ P', med_i ≤ med_{i*}] ≤ 2 * (|P'| + 1) / (t^2 * log n)`. -/
theorem lemma_unique {n d t r : ℕ} (hn : 3 ≤ n) (ht : 1 ≤ t) (hr_pos : 1 ≤ r)
    (hr : 800 * (2 * Real.log t + Real.log (Real.log n)) ≤ (r : ℝ))
    (P : Fin n → Fin d → ℝ) (q : Fin d → ℝ) (iStar : Fin n) (P' : Finset (Fin n))
    (hP' : ∀ i ∈ P', 2 * l1Dist q (P iStar) < l1Dist q (P i)) :
    (cauchyProjMeasure r d).real
      {V : Fin r → Fin d → ℝ | ∃ i ∈ P', projMedian V q (P i) ≤ projMedian V q (P iStar)} ≤
      2 * ((P'.card : ℝ) + 1) / ((t : ℝ) ^ 2 * Real.log n) := by
  have : IsProbabilityMeasure (cauchyProjMeasure r d) := isProbabilityMeasure_cauchyProjMeasure r d
  obtain ⟨M, _, hsub, hle⟩ := lemma_unique_bad_cover hn ht hr_pos hr P q iStar P' hP'
  exact le_trans (measureReal_mono hsub) hle

/-! ### Random Equal-Block Partition (`Lemmas 4.5 & 4.3`) and `Tournament` Correctness -/

/-- Discrete measurable carrier for a random permutation `π ∈ Equiv.Perm (Fin n)` used in
`Tournament` to partition `P` into `m` equal blocks. -/
@[ext]
structure PermOutcome (n : ℕ) where
  /-- The underlying bijection on `Fin n`. -/
  perm : Equiv.Perm (Fin n)

/-- Equivalence between `PermOutcome n` and `Equiv.Perm (Fin n)`. -/
def PermOutcome.equiv (n : ℕ) : PermOutcome n ≃ Equiv.Perm (Fin n) where
  toFun := PermOutcome.perm
  invFun := PermOutcome.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `PermOutcome n`. -/
instance instDecidableEqPermOutcome (n : ℕ) : DecidableEq (PermOutcome n) :=
  fun a b ↦ decidable_of_iff (a.perm = b.perm) (by cases a; cases b; simp)

/-- Finite-type structure on `PermOutcome n`. -/
instance instFintypePermOutcome (n : ℕ) : Fintype (PermOutcome n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n)) (PermOutcome.equiv n).symm

/-- `PermOutcome n` is nonempty via the identity permutation. -/
instance instNonemptyPermOutcome (n : ℕ) : Nonempty (PermOutcome n) := ⟨⟨1⟩⟩

/-- Discrete measurable space on `PermOutcome n`. -/
instance instMeasurableSpacePermOutcome (n : ℕ) : MeasurableSpace (PermOutcome n) := ⊤

/-- Every subset of `PermOutcome n` is measurable. -/
instance instDiscreteMeasurableSpacePermOutcome (n : ℕ) :
    DiscreteMeasurableSpace (PermOutcome n) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure over all permutations `PermOutcome n` (used to partition `P`
into `m` equal blocks of size `b` with `m * b = n`). -/
noncomputable def uniformPermMeasure (n : ℕ) : Measure (PermOutcome n) :=
  (PMF.uniformOfFintype (PermOutcome n)).toMeasure

/-- `uniformPermMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_uniformPermMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure n) := by
  unfold uniformPermMeasure
  infer_instance

/-- Block `k : Fin m` of the random partition induced by permutation `π : Equiv.Perm (Fin n)`
with block size `b` (`m * b = n`). -/
def permBlock {n m : ℕ} (b : ℕ) (π : Equiv.Perm (Fin n)) (k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (π i).val / b = k.val

/-- Every block `permBlock b π k` has exact cardinality `b` when `m * b = n` and `1 ≤ b`. -/
theorem card_permBlock {n m b : ℕ} (hb : 1 ≤ b) (hmb : m * b = n)
    (π : Equiv.Perm (Fin n)) (k : Fin m) :
    (permBlock b π k).card = b := by
  unfold permBlock
  have hbij : (Finset.univ.filter fun i : Fin n ↦ (π i).val / b = k.val).card =
      (Finset.univ.filter fun v : Fin n ↦ v.val / b = k.val).card := by
    refine Finset.card_bij (fun i _ ↦ π i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; exact π.injective h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨π.symm v, by simp [hv], by simp⟩
  rw [hbij]
  suffices h : (Finset.univ.filter fun v : Fin n ↦ v.val / b = k.val).card =
      (Finset.univ : Finset (Fin b)).card by
    simpa using h
  refine Finset.card_bij (fun (v : Fin n) _ ↦ (⟨v.val % b, Nat.mod_lt _ hb⟩ : Fin b)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    have hmod : v₁.val % b = v₂.val % b := congrArg Fin.val heq
    ext
    have h1 := Nat.div_add_mod v₁.val b
    have h2 := Nat.div_add_mod v₂.val b
    rw [hv₁] at h1
    rw [hv₂] at h2
    omega
  · intro r _
    have hlt : k.val * b + r.val < n := by
      have h1 : (k.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b k.isLt
      rw [add_mul, one_mul] at h1; omega
    refine ⟨⟨k.val * b + r.val, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.mul_comm k.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt, add_zero]
    · ext; dsimp only
      rw [Nat.mul_comm k.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

/-- The block containing `iStar` under permutation `π` (`P*` in Section 4, L843). -/
def starBlock {n m b : ℕ} (hmb : m * b = n)
    (π : Equiv.Perm (Fin n)) (iStar : Fin n) : Finset (Fin n) :=
  permBlock b π ⟨(π iStar).val / b,
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (π iStar).isLt (by rw [← hmb, Nat.mul_comm]))⟩

/-- `iStar ∈ starBlock hmb π iStar`. -/
theorem mem_starBlock_self {n m b : ℕ} (hmb : m * b = n)
    (π : Equiv.Perm (Fin n)) (iStar : Fin n) :
    iStar ∈ starBlock hmb π iStar := by
  simp [starBlock, permBlock]

/-- Exact collision probability for two distinct indices `iStar ≠ j` landing in the same block
of a uniformly random equal-block partition (`m * b = n`): `(b - 1) / (n - 1)`. -/
theorem perm_sameBlock_prob {n m b : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hmb : m * b = n)
    {iStar j : Fin n} (hne : iStar ≠ j) :
    (uniformPermMeasure n).real
        {π : PermOutcome n | (π.perm j).val / b = (π.perm iStar).val / b} =
      ((b : ℝ) - 1) / ((n : ℝ) - 1) := by
  classical
  unfold uniformPermMeasure
  rw [Measure.real_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hcard_eq : Fintype.card (PermOutcome n) = Fintype.card (Equiv.Perm (Fin n)) :=
    Fintype.card_congr (PermOutcome.equiv n)
  have hrew : ∑ π : PermOutcome n,
      (if π ∈ {π : PermOutcome n | (π.perm j).val / b = (π.perm iStar).val / b} then
        ((PMF.uniformOfFintype (PermOutcome n)) π).toReal else 0) =
      ∑ π : Equiv.Perm (Fin n),
        (if (π j).val / b = (π iStar).val / b then
          ((PMF.uniformOfFintype (Equiv.Perm (Fin n))) π).toReal else 0) := by
    refine Fintype.sum_equiv (PermOutcome.equiv n) _ _ fun π ↦ ?_
    simp only [Set.mem_ofPred_eq, PermOutcome.equiv, Equiv.coe_fn_mk, PMF.uniformOfFintype_apply,
      hcard_eq]
  trans (∑ π : Equiv.Perm (Fin n),
      if (π j).val / b = (π iStar).val / b then
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))) π).toReal else 0)
  · exact (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl).trans hrew
  let D := {p : Fin n × Fin n // p.1 ≠ p.2}
  let ev : Equiv.Perm (Fin n) → D := fun π ↦ ⟨(π iStar, π j), π.injective.ne hne⟩
  -- Every fiber of ev has equal cardinality by 2-transitivity of Equiv.Perm (Fin n)
  have hfiber_eq : ∀ p₁ p₂ : D,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ev π = p₁).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ev π = p₂).card := by
    intro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩
    have h₁' : a₁ ≠ b₁ := h₁
    have h₂' : a₂ ≠ b₂ := h₂
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap a₁ a₂
    have hσ₁a : σ₁ a₁ = a₂ := Equiv.swap_apply_left a₁ a₂
    have hσ₁b_ne : σ₁ b₁ ≠ a₂ := fun heq ↦ h₁' (σ₁.injective (hσ₁a.trans heq.symm))
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ b₁) b₂
    let σ : Equiv.Perm (Fin n) := σ₁.trans σ₂
    have hσa : σ a₁ = a₂ := by
      change σ₂ (σ₁ a₁) = a₂
      rw [hσ₁a, Equiv.swap_apply_of_ne_of_ne hσ₁b_ne.symm h₂']
    have hσb : σ b₁ = b₂ := by
      change σ₂ (σ₁ b₁) = b₂
      exact Equiv.swap_apply_left _ _
    refine Finset.card_bij (fun π _ ↦ π.trans σ) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change σ (π iStar) = a₂
        have : π iStar = a₁ := congrArg (fun x : D ↦ x.val.1) hπ
        rw [this, hσa]
      · change σ (π j) = b₂
        have : π j = b₁ := congrArg (fun x : D ↦ x.val.2) hπ
        rw [this, hσb]
    · intro π₁ _ π₂ _ heq
      refine Equiv.ext fun x ↦ ?_
      exact σ.injective (Equiv.Perm.ext_iff.mp heq x)
    · intro π' hπ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      refine ⟨π'.trans σ.symm, ?_, by ext x; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change σ.symm (π' iStar) = a₁
        have : π' iStar = a₂ := congrArg (fun x : D ↦ x.val.1) hπ'
        rw [this, ← hσa, Equiv.symm_apply_apply]
      · change σ.symm (π' j) = b₁
        have : π' j = b₂ := congrArg (fun x : D ↦ x.val.2) hπ'
        rw [this, ← hσb, Equiv.symm_apply_apply]
  have hD_nonempty : Nonempty D := ⟨⟨(iStar, j), hne⟩⟩
  let p₀ : D := ⟨(iStar, j), hne⟩
  set K := (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ev π = p₀).card
  have hcard_total : Fintype.card (Equiv.Perm (Fin n)) = Fintype.card D * K := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset D)) (f := ev) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at h1
    rw [h1]
    have h2 : ∑ p : D, (Finset.univ.filter fun π ↦ ev π = p).card = ∑ _p : D, K :=
      Finset.sum_congr rfl fun p _ ↦ hfiber_eq p p₀
    rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let D_same : Finset D := Finset.univ.filter fun p : D ↦ p.val.2.val / b = p.val.1.val / b
  have hcard_same :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ (π j).val / b = (π iStar).val / b).card =
      D_same.card * K := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ (π j).val / b = (π iStar).val / b)
      (t := D_same) (f := ev) (by
        intro π hπ
        rw [Finset.mem_coe, Finset.mem_filter] at hπ ⊢
        exact ⟨Finset.mem_univ _, hπ.2⟩)
    rw [h1]
    have h2 : ∑ p ∈ D_same,
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ (π j).val / b = (π iStar).val / b).filter
          fun π ↦ ev π = p).card = ∑ _p ∈ D_same, K := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D_same] at hp
      have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            (π j).val / b = (π iStar).val / b).filter (fun π ↦ ev π = p) =
          Finset.univ.filter fun π ↦ ev π = p := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hev
        have h1' : π iStar = p.val.1 := congrArg (fun x : D ↦ x.val.1) hev
        have h2' : π j = p.val.2 := congrArg (fun x : D ↦ x.val.2) hev
        rw [h1', h2']; exact hp
      rw [hfilt]; exact hfiber_eq p p₀
    rw [h2, Finset.sum_const, smul_eq_mul]
  have hcard_D : Fintype.card D = n * (n - 1) := by
    have h1 : Fintype.card D = (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card := by
      rw [Fintype.card_subtype]
    rw [h1]
    have hcomp : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card +
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n * n := by
      have hdisj : Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) := by
        rw [Finset.disjoint_filter]; intro p _ h1' h2'; exact h1' h2'
      have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) ∪
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) = Finset.univ := by
        ext p; simp [ne_or_eq]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
      have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card =
          (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext heq (hp₁.symm.trans (heq.trans hp₂))
        · intro a _; exact ⟨(a, a), by simp, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hmul_sub : n * (n - 1) + n = n * n := by
      have hsub : n * (n - 1) = n * n - n := by rw [Nat.mul_sub_left_distrib, mul_one]
      have hle : n ≤ n * n := Nat.le_mul_self n
      omega
    omega
  have hcard_Dsame : D_same.card = n * (b - 1) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := D_same)
      (t := (Finset.univ : Finset (Fin n))) (f := fun p : D ↦ p.val.1) (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib]
    have heach : ∀ a : Fin n, (D_same.filter fun p : D ↦ p.val.1 = a).card = b - 1 := by
      intro a
      have hblk := card_permBlock hb hmb (Equiv.refl (Fin n))
        ⟨a.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq a.isLt (by rw [← hmb, Nat.mul_comm]))⟩
      have ha_mem : a ∈ permBlock b (Equiv.refl (Fin n))
          ⟨a.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq a.isLt (by rw [← hmb, Nat.mul_comm]))⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
      have herase := Finset.card_erase_of_mem ha_mem
      rw [hblk] at herase
      rw [← herase]
      refine Finset.card_bij (fun p _ ↦ p.val.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, D_same, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · intro heq; exact p.property (hp.2.trans heq.symm)
        · dsimp only [Equiv.refl_apply]; rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, D_same, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Subtype.ext (Prod.ext (hp₁.2.trans hp₂.2.symm) heq)
      · intro c hc
        rw [Finset.mem_erase] at hc
        have hc2 : c.val / b = a.val / b := (Finset.mem_filter.mp hc.2).2
        refine ⟨⟨(a, c), hc.1.symm⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, D_same, Finset.mem_univ, true_and]
        exact ⟨hc2, trivial⟩
    have hsum := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ heach a
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hK_pos : 0 < K := by
    have htot_pos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    rw [hcard_total] at htot_pos
    exact Nat.pos_of_mul_pos_left htot_pos
  have hsum_eq : ∑ π : Equiv.Perm (Fin n),
      (if (π j).val / b = (π iStar).val / b then
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))) π).toReal else 0) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        (π j).val / b = (π iStar).val / b).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    rw [← Finset.sum_filter]
    have hterm : ∀ π : Equiv.Perm (Fin n),
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))) π).toReal =
        (1 : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := fun π ↦ by
      simp [PMF.uniformOfFintype_apply]
    simp_rw [hterm]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  change ∑ π : Equiv.Perm (Fin n),
      (if (π j).val / b = (π iStar).val / b then
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))) π).toReal else 0) = _
  rw [hsum_eq, hcard_same, hcard_total, hcard_Dsame, hcard_D]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK_rpos : (0 : ℝ) < K := by exact_mod_cast hK_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  push_cast [Nat.cast_sub hb, Nat.cast_sub (by omega : 1 ≤ n)]
  field_simp

/-- The tournament winner index in block `k : Fin m`: an index minimizing `projMedian V q (P i)`
over `i ∈ permBlock b π k`. -/
noncomputable def blockWinner {n m b r d : ℕ} (hb : 1 ≤ b) (hmb : m * b = n)
    (P : Fin n → Fin d → ℝ) (π : Equiv.Perm (Fin n)) (V : Fin r → Fin d → ℝ)
    (q : Fin d → ℝ) (k : Fin m) : Fin n :=
  have hne : (permBlock b π k).Nonempty := Finset.card_pos.mp (by rw [card_permBlock hb hmb]; omega)
  (Finset.exists_min_image (permBlock b π k) (fun i ↦ projMedian V q (P i)) hne).choose

/-- `blockWinner` belongs to `permBlock b π k` and minimizes `projMedian` within that block. -/
theorem blockWinner_spec {n m b r d : ℕ} (hb : 1 ≤ b) (hmb : m * b = n)
    (P : Fin n → Fin d → ℝ) (π : Equiv.Perm (Fin n)) (V : Fin r → Fin d → ℝ)
    (q : Fin d → ℝ) (k : Fin m) :
    blockWinner hb hmb P π V q k ∈ permBlock b π k ∧
      ∀ i ∈ permBlock b π k,
        projMedian V q (P (blockWinner hb hmb P π V q k)) ≤ projMedian V q (P i) := by
  have hne : (permBlock b π k).Nonempty := Finset.card_pos.mp (by rw [card_permBlock hb hmb]; omega)
  exact (Finset.exists_min_image (permBlock b π k) (fun i ↦ projMedian V q (P i)) hne).choose_spec

/-- The set `S̃` of `m` block winners collected in Line 2 of `Tournament` (Figure 2, L784–790). -/
noncomputable def sTildeSet {n m b r d : ℕ} (hb : 1 ≤ b) (hmb : m * b = n)
    (P : Fin n → Fin d → ℝ) (π : Equiv.Perm (Fin n)) (V : Fin r → Fin d → ℝ)
    (q : Fin d → ℝ) : Finset (Fin n) :=
  Finset.univ.image (blockWinner hb hmb P π V q)

/-- Minimum exact `ℓ₁` distance from `q` over `S̃` (`‖q - p̃‖₁` in Line 3 of `Tournament`, L794). -/
noncomputable def sTildeMinDist {n m b r d : ℕ} (hm : 0 < m) (hb : 1 ≤ b) (hmb : m * b = n)
    (P : Fin n → Fin d → ℝ) (π : Equiv.Perm (Fin n)) (V : Fin r → Fin d → ℝ)
    (q : Fin d → ℝ) : ℝ :=
  Finset.inf' (sTildeSet hb hmb P π V q)
    ⟨blockWinner hb hmb P π V q ⟨0, hm⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    fun i ↦ l1Dist q (P i)

/-- `optDist ≤ sTildeMinDist`. -/
theorem optDist_le_sTildeMinDist {n m b r d : ℕ} (hm : 0 < m) (hb : 1 ≤ b) (hmb : m * b = n)
    (P : Fin n → Fin d → ℝ) (hP : (Finset.univ.image P).Nonempty)
    (π : Equiv.Perm (Fin n)) (V : Fin r → Fin d → ℝ) (q : Fin d → ℝ) :
    optDist (Finset.univ.image P) hP q ≤ sTildeMinDist hm hb hmb P π V q := by
  unfold sTildeMinDist
  refine Finset.le_inf' _ _ fun i _ ↦ ?_
  exact optDist_le hP q (Finset.mem_image_of_mem P (Finset.mem_univ i))

/-- Measurable bad-event cover for Lemma 4.5 (`lemma_root`, Section 4, L846–863):
there exists a measurable set `B ⊆ PermOutcome n × (Fin r → Fin d → ℝ)` covering
`{ω | i* ∉ sTildeSet P ω.1.perm ω.2 q}` with probability at most `1 / (10 * t)`. -/
theorem lemma_root_bad_cover {n m b d t r : ℕ} (hn : 3 ≤ n) (ht : 40 ≤ t) (hb : 1 ≤ b)
    (hmb : m * b = n) (hb_log : (b : ℝ) ≤ Real.log n) (hr_pos : 1 ≤ r)
    (hr : 800 * (2 * Real.log t + Real.log (Real.log n)) ≤ (r : ℝ))
    (P : Fin n → Fin d → ℝ) (hP : (Finset.univ.image P).Nonempty) (q : Fin d → ℝ)
    (iStar : Fin n) (hiStar : l1Dist q (P iStar) = optDist (Finset.univ.image P) hP q)
    (hS : ((approxNearNeighbors P hP q).card : ℝ) < (n : ℝ) / (30 * (t : ℝ) * Real.log n)) :
    ∃ B : Set (PermOutcome n × (Fin r → Fin d → ℝ)), MeasurableSet B ∧
      {ω : PermOutcome n × (Fin r → Fin d → ℝ) |
        ¬ (iStar ∈ sTildeSet hb hmb P ω.1.perm ω.2 q)} ⊆ B ∧
      ((uniformPermMeasure n).prod (cauchyProjMeasure r d)).real B ≤ 1 / (10 * (t : ℝ)) := by
  have : IsProbabilityMeasure (uniformPermMeasure n) := isProbabilityMeasure_uniformPermMeasure n
  have : IsProbabilityMeasure (cauchyProjMeasure r d) := isProbabilityMeasure_cauchyProjMeasure r d
  set μP := uniformPermMeasure n
  set μV := cauchyProjMeasure r d
  set S := approxNearNeighbors P hP q
  have hiStar_mem : iStar ∈ S := by
    rw [mem_approxNearNeighbors, hiStar]
    linarith [optDist_nonneg (Finset.univ.image P) hP q]
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  let BadPerm : Set (PermOutcome n) :=
    {π | ∃ j ∈ S.erase iStar, (π.perm j).val / b = (π.perm iStar).val / b}
  have hBadPerm_le : μP.real BadPerm ≤ 1 / (20 * (t : ℝ)) := by
    have hcov : BadPerm = ⋃ j ∈ S.erase iStar,
        {π : PermOutcome n | (π.perm j).val / b = (π.perm iStar).val / b} := by
      ext π; simp [BadPerm]
    rw [hcov]
    have hunion := measureReal_biUnion_finset_le (μ := μP) (S.erase iStar)
      (fun j ↦ {π : PermOutcome n | (π.perm j).val / b = (π.perm iStar).val / b})
    have heach : ∀ j ∈ S.erase iStar,
        μP.real {π : PermOutcome n | (π.perm j).val / b = (π.perm iStar).val / b} =
          ((b : ℝ) - 1) / ((n : ℝ) - 1) := fun j hj ↦
      perm_sameBlock_prob (by omega) hb hmb (Finset.mem_erase.mp hj).1.symm
    have hsum : ∑ j ∈ S.erase iStar,
        μP.real {π : PermOutcome n | (π.perm j).val / b = (π.perm iStar).val / b} =
        (((S.card : ℝ) - 1) * ((b : ℝ) - 1)) / ((n : ℝ) - 1) := by
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hiStar_mem,
        Nat.cast_sub (Finset.card_pos.mpr ⟨iStar, hiStar_mem⟩), Nat.cast_one]
      ring
    have hfrac_le : ((S.card : ℝ) - 1) / ((n : ℝ) - 1) ≤ (S.card : ℝ) / (n : ℝ) := by
      have hSle : (S.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
          _ = n := Fintype.card_fin n)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [div_le_div_iff₀ hn1_pos hn_pos]; nlinarith
    have hb1_nonneg : (0 : ℝ) ≤ (b : ℝ) - 1 := by
      have : (1 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    have hprod_le : (((S.card : ℝ) - 1) * ((b : ℝ) - 1)) / ((n : ℝ) - 1) ≤
        ((S.card : ℝ) / (n : ℝ)) * Real.log n := by
      calc (((S.card : ℝ) - 1) * ((b : ℝ) - 1)) / ((n : ℝ) - 1)
          = (((S.card : ℝ) - 1) / ((n : ℝ) - 1)) * ((b : ℝ) - 1) := by ring
        _ ≤ ((S.card : ℝ) / (n : ℝ)) * ((b : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hfrac_le hb1_nonneg
        _ ≤ ((S.card : ℝ) / (n : ℝ)) * Real.log n := by
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hfinal : ((S.card : ℝ) / (n : ℝ)) * Real.log n ≤ 1 / (20 * (t : ℝ)) := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h1 : (S.card : ℝ) / (n : ℝ) ≤ 1 / (30 * (t : ℝ) * Real.log n) := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        have := mul_le_mul_of_nonneg_right hS.le (by positivity : 0 ≤ 30 * (t : ℝ) * Real.log n)
        rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hlogn_pos.le
      have h3 : (1 / (30 * (t : ℝ) * Real.log n)) * Real.log n = 1 / (30 * (t : ℝ)) := by
        field_simp
      rw [h3] at h2
      have h4 : 1 / (30 * (t : ℝ)) ≤ 1 / (20 * (t : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    linarith
  have hfiber : ∀ π : PermOutcome n, ∃ M : Set (Fin r → Fin d → ℝ), MeasurableSet M ∧
      (π ∉ BadPerm →
        {V | ¬ (iStar ∈ sTildeSet hb hmb P π.perm V q)} ⊆ M ∧ μV.real M ≤ 1 / (20 * (t : ℝ))) := by
    intro π
    by_cases hbad : π ∈ BadPerm
    · exact ⟨Set.univ, MeasurableSet.univ, fun h ↦ absurd hbad h⟩
    · let P' : Finset (Fin n) := (starBlock hmb π.perm iStar).erase iStar
      have hP'_out : ∀ i ∈ P', 2 * l1Dist q (P iStar) < l1Dist q (P i) := by
        intro i hi
        have hi_er := Finset.mem_erase.mp hi
        have hi_blk : (π.perm i).val / b = (π.perm iStar).val / b := by
          have := hi_er.2
          simp only [starBlock, permBlock, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        by_contra hle; push Not at hle
        apply hbad
        refine ⟨i, Finset.mem_erase.mpr ⟨hi_er.1, ?_⟩, hi_blk⟩
        rw [mem_approxNearNeighbors, ← hiStar]; exact hle
      obtain ⟨M, hMm, hMsub, hMle⟩ :=
        lemma_unique_bad_cover hn (by omega) hr_pos hr P q iStar P' hP'_out
      refine ⟨M, hMm, fun _ ↦ ⟨?_, ?_⟩⟩
      · intro V hnot_mem
        apply hMsub
        simp only [Set.mem_ofPred_eq]
        let kStar : Fin m := ⟨(π.perm iStar).val / b,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (π.perm iStar).isLt (by rw [← hmb, Nat.mul_comm]))⟩
        set w := blockWinner hb hmb P π.perm V q kStar
        have hw_spec := blockWinner_spec hb hmb P π.perm V q kStar
        have hw_ne : w ≠ iStar := fun heq ↦
          hnot_mem (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ kStar))
        exact ⟨w, Finset.mem_erase.mpr ⟨hw_ne, hw_spec.1⟩,
          hw_spec.2 iStar (mem_starBlock_self hmb π.perm iStar)⟩
      · have hcardP' : P'.card + 1 = b := by
          rw [Finset.card_erase_of_mem (mem_starBlock_self hmb π.perm iStar),
            starBlock, card_permBlock hb hmb]
          omega
        have h1 : ((P'.card : ℝ) + 1) = (b : ℝ) := by exact_mod_cast hcardP'
        rw [h1] at hMle
        calc μV.real M ≤ 2 * (b : ℝ) / ((t : ℝ) ^ 2 * Real.log n) := hMle
          _ ≤ 2 * Real.log n / ((t : ℝ) ^ 2 * Real.log n) := by gcongr
          _ = 2 / (t : ℝ) ^ 2 := by field_simp
          _ ≤ 1 / (20 * (t : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have ht40 : (40 : ℝ) ≤ t := by exact_mod_cast ht
              nlinarith
  choose M hMm hMspec using hfiber
  classical
  let BadPair : Set (PermOutcome n × (Fin r → Fin d → ℝ)) :=
    ⋃ π : PermOutcome n,
      ({π} : Set (PermOutcome n)) ×ˢ (if π ∈ BadPerm then Set.univ else M π)
  have hBadPair_meas : MeasurableSet BadPair := by
    refine MeasurableSet.iUnion fun π ↦ MeasurableSet.prod MeasurableSet.of_discrete ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact hMm π
  refine ⟨BadPair, hBadPair_meas, ?_, ?_⟩
  · intro ⟨π, V⟩ hfail
    simp only [BadPair, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    refine ⟨π, rfl, ?_⟩
    split_ifs with hbp
    · trivial
    · exact (hMspec π hbp).1 hfail
  · have hbi : BadPair = ⋃ π ∈ (Finset.univ : Finset (PermOutcome n)),
        ({π} : Set (PermOutcome n)) ×ˢ (if π ∈ BadPerm then Set.univ else M π) := by
      ext ω; simp [BadPair]
    rw [hbi]
    have hunion := measureReal_biUnion_finset_le (μ := μP.prod μV) Finset.univ
      (fun π : PermOutcome n ↦
        ({π} : Set (PermOutcome n)) ×ˢ (if π ∈ BadPerm then Set.univ else M π))
    have hprod_term : ∀ π : PermOutcome n,
        (μP.prod μV).real
          (({π} : Set (PermOutcome n)) ×ˢ (if π ∈ BadPerm then Set.univ else M π)) ≤
        (if π ∈ BadPerm then μP.real {π} else μP.real {π} * (1 / (20 * (t : ℝ)))) := by
      intro π
      rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
        ← Measure.real_def]
      split_ifs with hbp
      · rw [probReal_univ, mul_one]
      · exact mul_le_mul_of_nonneg_left (hMspec π hbp).2 measureReal_nonneg
    have hsum_le : ∑ π : PermOutcome n,
        (if π ∈ BadPerm then μP.real {π} else μP.real {π} * (1 / (20 * (t : ℝ)))) ≤
        μP.real BadPerm + 1 / (20 * (t : ℝ)) := by
      have hsplit : ∑ π : PermOutcome n,
          (if π ∈ BadPerm then μP.real {π} else μP.real {π} * (1 / (20 * (t : ℝ)))) ≤
          (∑ π ∈ Finset.univ.filter (· ∈ BadPerm), μP.real {π}) +
          (∑ π : PermOutcome n, μP.real {π}) * (1 / (20 * (t : ℝ))) := by
        rw [Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun π _ ↦ ?_
        split_ifs
        · have : 0 ≤ μP.real {π} * (1 / (20 * (t : ℝ))) := by positivity
          linarith
        · linarith
      have hbad_sum : ∑ π ∈ Finset.univ.filter (· ∈ BadPerm), μP.real {π} = μP.real BadPerm := by
        have hdisj : Set.PairwiseDisjoint
            (↑(Finset.univ.filter (· ∈ BadPerm)) : Set (PermOutcome n))
            (fun π ↦ ({π} : Set (PermOutcome n))) := fun _ _ _ _ hab ↦
          Set.disjoint_singleton.mpr hab
        rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
        congr 1; ext π; simp
      have hall_sum : ∑ π : PermOutcome n, μP.real {π} = 1 := by
        have hdisj : Set.PairwiseDisjoint
            (↑(Finset.univ : Finset (PermOutcome n)) : Set (PermOutcome n))
            (fun π ↦ ({π} : Set (PermOutcome n))) := fun _ _ _ _ hab ↦
          Set.disjoint_singleton.mpr hab
        rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
        have : (⋃ π ∈ (Finset.univ : Finset (PermOutcome n)), ({π} : Set _)) = Set.univ := by
          ext π; simp
        rw [this, probReal_univ]
      rw [hbad_sum, hall_sum, one_mul] at hsplit
      exact hsplit
    have hstep := le_trans hunion (le_trans (Finset.sum_le_sum fun π _ ↦ hprod_term π) hsum_le)
    have hadd : 1 / (20 * (t : ℝ)) + 1 / (20 * (t : ℝ)) = 1 / (10 * (t : ℝ)) := by ring
    linarith

/-- **Lemma 4.5 (`lemma_root`, Section 4, L846–863)**:
When `n ≥ 3`, `t ≥ 40`, `m * b = n`, `1 ≤ b ≤ log n`, `r ≥ 800 * (2 * log t + log (log n))`,
`i*` is a nearest neighbor of `q`, and `|S(q)| < n / (30 * t * log n)`, then under
`(uniformPermMeasure n).prod (cauchyProjMeasure r d)`, `i*` is added to `S̃` with probability at
least `1 - 1 / (10 * t)`. -/
theorem lemma_root {n m b d t r : ℕ} (hn : 3 ≤ n) (ht : 40 ≤ t) (hb : 1 ≤ b)
    (hmb : m * b = n) (hb_log : (b : ℝ) ≤ Real.log n) (hr_pos : 1 ≤ r)
    (hr : 800 * (2 * Real.log t + Real.log (Real.log n)) ≤ (r : ℝ))
    (P : Fin n → Fin d → ℝ) (hP : (Finset.univ.image P).Nonempty) (q : Fin d → ℝ)
    (iStar : Fin n) (hiStar : l1Dist q (P iStar) = optDist (Finset.univ.image P) hP q)
    (hS : ((approxNearNeighbors P hP q).card : ℝ) < (n : ℝ) / (30 * (t : ℝ) * Real.log n)) :
    1 - 1 / (10 * (t : ℝ)) ≤
      ((uniformPermMeasure n).prod (cauchyProjMeasure r d)).real
        {ω : PermOutcome n × (Fin r → Fin d → ℝ) |
          iStar ∈ sTildeSet hb hmb P ω.1.perm ω.2 q} := by
  have : IsProbabilityMeasure (uniformPermMeasure n) := isProbabilityMeasure_uniformPermMeasure n
  have : IsProbabilityMeasure (cauchyProjMeasure r d) := isProbabilityMeasure_cauchyProjMeasure r d
  obtain ⟨B, hBm, hBsub, hBle⟩ :=
    lemma_root_bad_cover hn ht hb hmb hb_log hr_pos hr P hP q iStar hiStar hS
  have hcompl : Bᶜ ⊆ {ω : PermOutcome n × (Fin r → Fin d → ℝ) |
      iStar ∈ sTildeSet hb hmb P ω.1.perm ω.2 q} := by
    intro ω hnot; by_contra hfail; exact hnot (hBsub hfail)
  have h1 := measureReal_mono (μ := (uniformPermMeasure n).prod (cauchyProjMeasure r d)) hcompl
  rw [probReal_compl_eq_one_sub hBm] at h1
  linarith

/-- **Lemma 4.3 (`lemma_small`, Case 2, Section 4, L822–824 & L868–871)**:
Direct corollary of `lemma_root`: when `|S(q)| < n / (30 * t * log n)` and `t ≥ 40`,
`sTildeMinDist ≤ 2 * optDist` (in fact `= optDist`) with probability at least `1 - 1 / (10 * t)`. -/
theorem lemma_small {n m b d t r : ℕ} (hn : 3 ≤ n) (ht : 40 ≤ t) (hm : 0 < m) (hb : 1 ≤ b)
    (hmb : m * b = n) (hb_log : (b : ℝ) ≤ Real.log n) (hr_pos : 1 ≤ r)
    (hr : 800 * (2 * Real.log t + Real.log (Real.log n)) ≤ (r : ℝ))
    (P : Fin n → Fin d → ℝ) (hP : (Finset.univ.image P).Nonempty) (q : Fin d → ℝ)
    (hS : ((approxNearNeighbors P hP q).card : ℝ) < (n : ℝ) / (30 * (t : ℝ) * Real.log n)) :
    1 - 1 / (10 * (t : ℝ)) ≤
      ((uniformPermMeasure n).prod (cauchyProjMeasure r d)).real
        {ω : PermOutcome n × (Fin r → Fin d → ℝ) |
          sTildeMinDist hm hb hmb P ω.1.perm ω.2 q ≤ 2 * optDist (Finset.univ.image P) hP q} := by
  have : IsProbabilityMeasure (uniformPermMeasure n) := isProbabilityMeasure_uniformPermMeasure n
  have : IsProbabilityMeasure (cauchyProjMeasure r d) := isProbabilityMeasure_cauchyProjMeasure r d
  obtain ⟨iStar, hiStar⟩ := exists_nearestNeighbor_idx P hP q
  have hroot := lemma_root hn ht hb hmb hb_log hr_pos hr P hP q iStar hiStar hS
  refine le_trans hroot (measureReal_mono ?_)
  intro ⟨π, V⟩ hmem
  simp only [Set.mem_ofPred_eq] at hmem ⊢
  have hle : sTildeMinDist hm hb hmb P π.perm V q ≤ l1Dist q (P iStar) :=
    Finset.inf'_le (f := fun i ↦ l1Dist q (P i)) hmem
  linarith [optDist_nonneg (Finset.univ.image P) hP q]

/-- Joint product probability space for `Tournament`:
`(random equal-block permutation π, r Cauchy projections V, shared uniform sample S̄ of size w)`. -/
noncomputable def tournamentMeasure (n r d w : ℕ) (hn : 0 < n) :
    Measure ((PermOutcome n × (Fin r → Fin d → ℝ)) × (Fin w → Fin n)) :=
  ((uniformPermMeasure n).prod (cauchyProjMeasure r d)).prod (uniformSampleMeasure n w hn)

/-- `tournamentMeasure` is a probability measure. -/
theorem isProbabilityMeasure_tournamentMeasure (n r d w : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (tournamentMeasure n r d w hn) := by
  have : IsProbabilityMeasure (uniformPermMeasure n) := isProbabilityMeasure_uniformPermMeasure n
  have : IsProbabilityMeasure (cauchyProjMeasure r d) := isProbabilityMeasure_cauchyProjMeasure r d
  have : IsProbabilityMeasure (uniformSampleMeasure n w hn) :=
    isProbabilityMeasure_uniformSampleMeasure n w hn
  unfold tournamentMeasure
  infer_instance

/-- Output of `Tournament` on query `q` given fixed random coins `ω = ((π, V), s)`:
`min (sTildeMinDist, sBarMinDist)` (Figure 2, Line 5, L798). Note that for fixed `ω`, this is a
pure function of `q`, supporting exact coupling with Section 5 rejection sampling. -/
noncomputable def tournamentEst {n m b r d w : ℕ} (hm : 0 < m) (hb : 1 ≤ b) (hmb : m * b = n)
    (hw : 0 < w) (P : Fin n → Fin d → ℝ)
    (ω : (PermOutcome n × (Fin r → Fin d → ℝ)) × (Fin w → Fin n)) (q : Fin d → ℝ) : ℝ :=
  min (sTildeMinDist hm hb hmb P ω.1.1.perm ω.1.2 q) (sBarMinDist hw P ω.2 q)

/-- `tournamentEst` always upper-bounds the true nearest-neighbor distance `optDist`
(Figure 2 Output specification, L758). -/
theorem optDist_le_tournamentEst {n m b r d w : ℕ} (hm : 0 < m) (hb : 1 ≤ b) (hmb : m * b = n)
    (hw : 0 < w) (P : Fin n → Fin d → ℝ) (hP : (Finset.univ.image P).Nonempty)
    (ω : (PermOutcome n × (Fin r → Fin d → ℝ)) × (Fin w → Fin n)) (q : Fin d → ℝ) :
    optDist (Finset.univ.image P) hP q ≤ tournamentEst hm hb hmb hw P ω q :=
  le_min (optDist_le_sTildeMinDist hm hb hmb P hP ω.1.1.perm ω.1.2 q)
    (optDist_le_sBarMinDist hw P hP ω.2 q)

/-- Measurable bad-event cover for Theorem 4.6 (`theorem_tournament_correct`, Section 4, L875–877):
there exists a measurable set `Bad` of probability at most `1 / 10` covering every coin outcome
where `Tournament` fails to `2`-approximate at least one of the `t ≥ 40` queries. -/
theorem theorem_tournament_bad_cover {n m b d t r w : ℕ}
    (hn : 3 ≤ n) (ht : 40 ≤ t) (hm : 0 < m) (hb : 1 ≤ b) (hmb : m * b = n)
    (hb_log : (b : ℝ) ≤ Real.log n) (hr_pos : 1 ≤ r)
    (hr : 800 * (2 * Real.log t + Real.log (Real.log n)) ≤ (r : ℝ))
    (hw_pos : 0 < w) (hw : 90 * (t : ℝ) * Real.log t * Real.log n ≤ (w : ℝ))
    (P : Fin n → Fin d → ℝ) (hP : (Finset.univ.image P).Nonempty)
    (Q : Fin t → Fin d → ℝ) :
    ∃ Bad : Set ((PermOutcome n × (Fin r → Fin d → ℝ)) × (Fin w → Fin n)),
      MeasurableSet Bad ∧
      {ω | ¬ ∀ i : Fin t,
        optDist (Finset.univ.image P) hP (Q i) ≤ tournamentEst hm hb hmb hw_pos P ω (Q i) ∧
        tournamentEst hm hb hmb hw_pos P ω (Q i) ≤
          2 * optDist (Finset.univ.image P) hP (Q i)} ⊆ Bad ∧
      (tournamentMeasure n r d w (by omega)).real Bad ≤ 1 / 10 := by
  have : IsProbabilityMeasure (uniformPermMeasure n) := isProbabilityMeasure_uniformPermMeasure n
  have : IsProbabilityMeasure (cauchyProjMeasure r d) := isProbabilityMeasure_cauchyProjMeasure r d
  have : IsProbabilityMeasure (uniformSampleMeasure n w (by omega)) :=
    isProbabilityMeasure_uniformSampleMeasure n w (by omega)
  have : IsProbabilityMeasure (tournamentMeasure n r d w (by omega)) :=
    isProbabilityMeasure_tournamentMeasure n r d w (by omega)
  set μ := tournamentMeasure n r d w (by omega)
  set μ₁ := (uniformPermMeasure n).prod (cauchyProjMeasure r d)
  set μ₂ := uniformSampleMeasure n w (by omega)
  have hq_cov : ∀ i : Fin t,
      ∃ B : Set ((PermOutcome n × (Fin r → Fin d → ℝ)) × (Fin w → Fin n)),
        MeasurableSet B ∧
        {ω | ¬ (tournamentEst hm hb hmb hw_pos P ω (Q i) ≤
            2 * optDist (Finset.univ.image P) hP (Q i))} ⊆ B ∧
        μ.real B ≤ 1 / (10 * (t : ℝ)) := by
    intro i
    by_cases hS : (n : ℝ) / (30 * (t : ℝ) * Real.log n) ≤
        ((approxNearNeighbors P hP (Q i)).card : ℝ)
    · let B₂ : Set (Fin w → Fin n) :=
        {s | ¬ (sBarMinDist hw_pos P s (Q i) ≤ 2 * optDist (Finset.univ.image P) hP (Q i))}
      have hB₂_le : μ₂.real B₂ ≤ 1 / (10 * (t : ℝ)) := by
        have h1 := lemma_large (by omega) (by omega) hw_pos hw P hP (Q i) hS
        have hcompl : B₂ = ({s | sBarMinDist hw_pos P s (Q i) ≤
            2 * optDist (Finset.univ.image P) hP (Q i)})ᶜ := rfl
        rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith
      refine ⟨Set.univ ×ˢ B₂, MeasurableSet.univ.prod MeasurableSet.of_discrete, ?_, ?_⟩
      · intro ⟨_, s⟩ hfail
        exact ⟨trivial, fun hle ↦ hfail (le_trans (min_le_right _ _) hle)⟩
      · dsimp only [μ, tournamentMeasure]
        rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
          ← Measure.real_def, ← Measure.real_def, probReal_univ, one_mul]
        exact hB₂_le
    · push Not at hS
      obtain ⟨iStar, hiStar⟩ := exists_nearestNeighbor_idx P hP (Q i)
      obtain ⟨B₁, hB₁_meas, hB₁_sub, hB₁_le⟩ :=
        lemma_root_bad_cover hn ht hb hmb hb_log hr_pos hr P hP (Q i) iStar hiStar hS
      refine ⟨B₁ ×ˢ Set.univ, hB₁_meas.prod MeasurableSet.univ, ?_, ?_⟩
      · intro ⟨⟨π, V⟩, s⟩ hfail
        refine ⟨?_, trivial⟩
        by_contra hnot
        apply hfail
        have hmem_sTilde : iStar ∈ sTildeSet hb hmb P π.perm V (Q i) := by
          by_contra hnm; exact hnot (hB₁_sub hnm)
        have hle1 : sTildeMinDist hm hb hmb P π.perm V (Q i) ≤ l1Dist (Q i) (P iStar) :=
          Finset.inf'_le (f := fun j ↦ l1Dist (Q i) (P j)) hmem_sTilde
        have hle2 : tournamentEst hm hb hmb hw_pos P ((π, V), s) (Q i) ≤
            sTildeMinDist hm hb hmb P π.perm V (Q i) := min_le_left _ _
        linarith [optDist_nonneg (Finset.univ.image P) hP (Q i)]
      · dsimp only [μ, tournamentMeasure]
        rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
          ← Measure.real_def, ← Measure.real_def, probReal_univ, mul_one]
        exact hB₁_le
  choose B hBm hBsub hBle using hq_cov
  let BadAll := ⋃ i ∈ (Finset.univ : Finset (Fin t)), B i
  refine ⟨BadAll, Finset.measurableSet_biUnion Finset.univ fun i _ ↦ hBm i, ?_, ?_⟩
  · intro ω hfail
    simp only [Set.mem_ofPred_eq, not_forall] at hfail
    obtain ⟨i, hi⟩ := hfail
    have hhi : ¬ (tournamentEst hm hb hmb hw_pos P ω (Q i) ≤
        2 * optDist (Finset.univ.image P) hP (Q i)) := fun h ↦
      hi ⟨optDist_le_tournamentEst hm hb hmb hw_pos P hP ω (Q i), h⟩
    exact Set.mem_biUnion (Finset.mem_univ i) (hBsub i hhi)
  · calc μ.real BadAll
        ≤ ∑ i : Fin t, μ.real (B i) := measureReal_biUnion_finset_le Finset.univ B
      _ ≤ ∑ _i : Fin t, (1 / (10 * (t : ℝ))) := Finset.sum_le_sum fun i _ ↦ hBle i
      _ = (t : ℝ) * (1 / (10 * (t : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / 10 := by
          have ht_ne : (t : ℝ) ≠ 0 := by positivity
          field_simp

/-- **Theorem 4.6 (`theorem_tournament_correct`, Section 4, L875–877)**:
Given `t ≥ 40` queries `{q_i}_{i ∈ [t]}`, `n ≥ 3`, `m * b = n` with `1 ≤ b ≤ log n`,
`r ≥ 800 * (2 * log t + log (log n))`, and `w ≥ 90 * t * log t * log n`, the `Tournament`
algorithm simultaneously outputs `2`-approximate nearest-neighbor distances
`optDist ≤ tournamentEst ω (q i) ≤ 2 * optDist` for all `i : Fin t` with probability at least
`9 / 10`. -/
theorem theorem_tournament_correct {n m b d t r w : ℕ}
    (hn : 3 ≤ n) (ht : 40 ≤ t) (hm : 0 < m) (hb : 1 ≤ b) (hmb : m * b = n)
    (hb_log : (b : ℝ) ≤ Real.log n) (hr_pos : 1 ≤ r)
    (hr : 800 * (2 * Real.log t + Real.log (Real.log n)) ≤ (r : ℝ))
    (hw_pos : 0 < w) (hw : 90 * (t : ℝ) * Real.log t * Real.log n ≤ (w : ℝ))
    (P : Fin n → Fin d → ℝ) (hP : (Finset.univ.image P).Nonempty)
    (Q : Fin t → Fin d → ℝ) :
    (9 / 10 : ℝ) ≤
      (tournamentMeasure n r d w (by omega)).real
        {ω | ∀ i : Fin t,
          optDist (Finset.univ.image P) hP (Q i) ≤ tournamentEst hm hb hmb hw_pos P ω (Q i) ∧
          tournamentEst hm hb hmb hw_pos P ω (Q i) ≤
            2 * optDist (Finset.univ.image P) hP (Q i)} := by
  have : IsProbabilityMeasure (tournamentMeasure n r d w (by omega)) :=
    isProbabilityMeasure_tournamentMeasure n r d w (by omega)
  obtain ⟨Bad, hBm, hBsub, hBle⟩ :=
    theorem_tournament_bad_cover hn ht hm hb hmb hb_log hr_pos hr hw_pos hw P hP Q
  have hcompl : Badᶜ ⊆ {ω | ∀ i : Fin t,
      optDist (Finset.univ.image P) hP (Q i) ≤ tournamentEst hm hb hmb hw_pos P ω (Q i) ∧
      tournamentEst hm hb hmb hw_pos P ω (Q i) ≤
        2 * optDist (Finset.univ.image P) hP (Q i)} := by
    intro ω hnot; by_contra hfail; exact hnot (hBsub hfail)
  have h1 := measureReal_mono (μ := tournamentMeasure n r d w (by omega)) hcompl
  rw [probReal_compl_eq_one_sub hBm] at h1
  linarith

/-! ### Theorem 4.7: Linear-Time Median Selection (`[BFP73]`) and Repaired `Tournament` Runtime -/

/-- Exact comparison-query bound for computing `med_p` on `r` projected distances using the
Blum–Floyd–Pratt–Rivest–Tarjan (`[BFP73]`) linear-time selection algorithm from
`CslibFrontier.Algorithms.Lean.Query.Select` (`≤ 37 * r` comparisons per point). -/
theorem median_selection_queries_le (oracle : {ι : Type} → Cslib.Query.LEQuery ℝ ι → ι)
    (xs : List ℝ) :
    (Cslib.Query.select (xs.length / 2) xs).countQueries oracle ≤ 37 * xs.length :=
  Cslib.Query.select_countQueries_le oracle (xs.length / 2) xs

/-- End-to-end operation count of `Tournament` on `n` points in `ℝ^d`, `t` queries, `r` Cauchy
projections, `m` partition groups (size `|S̃| = m = n / b`), and uniform sample size `w`:
- Preprocessing projections: `n * d * r`
- Query projections: `t * d * r`
- Median selections & group argmins (`[BFP73]` `≤ 37 r` comparisons/pt): `t * n * (37 * r + 1)`
- Exact `ℓ₁` scan over `S̃` (size `m`) and `S̄` (size `w`): `t * d * (m + w)`. -/
def tournamentTotalCost (n d t r m w : ℕ) : ℕ :=
  n * d * r + t * d * r + t * n * (37 * r + 1) + t * d * (m + w)

/-- The `S̃` scan term `t * d * m` is always a lower bound on `tournamentTotalCost`. -/
theorem scan_le_tournamentTotalCost (n d t r m w : ℕ) :
    t * d * m ≤ tournamentTotalCost n d t r m w := by
  unfold tournamentTotalCost
  rw [mul_add (t * d) m w]
  omega


/-- **Theorem 4.7 (`theorem_tournament_time`, repaired, Section 4, L881–892)**:
With `m * b = n` (`|S̃| = m = n / b`, e.g., `b = Θ(log n)`) and `1 ≤ r ≤ w`, the exact operation
count of `Tournament` satisfies
`tournamentTotalCost n d t r m w ≤ 38 * n * (d + t) * r + n * d * t / b + 2 * d * t * w`
(explicitly retaining the `n * d * t / b = Θ(n d t / log n)` scan over `S̃` omitted on L888). -/
theorem theorem_tournament_time {n d t r m b w : ℕ} (hr : 1 ≤ r)
    (hmb : m * b = n) (hb : 1 ≤ b) (hrw : r ≤ w) :
    (tournamentTotalCost n d t r m w : ℝ) ≤
      38 * (n : ℝ) * ((d : ℝ) + (t : ℝ)) * (r : ℝ) +
      (n : ℝ) * (d : ℝ) * (t : ℝ) / (b : ℝ) +
      2 * (d : ℝ) * (t : ℝ) * (w : ℝ) := by
  unfold tournamentTotalCost
  have hm_eq : (m : ℝ) = (n : ℝ) / (b : ℝ) := by
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hb_ne]
    exact_mod_cast hmb
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrw_r : (r : ℝ) ≤ (w : ℝ) := by exact_mod_cast hrw
  have htdr : (t : ℝ) * (d : ℝ) * (r : ℝ) ≤ (d : ℝ) * (t : ℝ) * (w : ℝ) := by
    have hdt : 0 ≤ (d : ℝ) * (t : ℝ) := by positivity
    nlinarith
  have htn : (t : ℝ) * (n : ℝ) * (37 * (r : ℝ) + 1) ≤ 38 * (n : ℝ) * (t : ℝ) * (r : ℝ) := by
    have hnt : 0 ≤ (n : ℝ) * (t : ℝ) := by positivity
    nlinarith
  have hndr : (n : ℝ) * (d : ℝ) * (r : ℝ) ≤ 38 * (n : ℝ) * (d : ℝ) * (r : ℝ) := by
    have h : 0 ≤ (n : ℝ) * (d : ℝ) * (r : ℝ) := by positivity
    linarith
  push_cast
  rw [hm_eq]
  have htdm : (t : ℝ) * (d : ℝ) * ((n : ℝ) / (b : ℝ) + (w : ℝ)) =
      (n : ℝ) * (d : ℝ) * (t : ℝ) / (b : ℝ) + (d : ℝ) * (t : ℝ) * (w : ℝ) := by ring
  linarith

/-- **Section 4 Chamfer-Regime Runtime Specialization (L894)**:
When `n ≥ 3`, `0 < ε ≤ 1`, `t ≤ Ct * D / ε²` (`D = distortionBound d n = min d (3 log n)`),
`r ≤ Cr * (log log n + log(1/ε) + 1)`, `b ≥ log n / 2`, `w ≤ Cw * t * (log log n + log(1/ε) + 1)
* log n`, and `1 / ε² ≤ Cε * n / (log n)⁴`, every term of repaired Theorem 4.7 — including the
`n d t / b` scan over `S̃` — is absorbed into
`O(n * d * (log log n + log(1/ε) + 1) / ε²)`. -/
theorem theorem_tournament_time_chamfer_regime {n d t r m b w : ℕ} {ε Ct Cr Cw Cε : ℝ}
    (hn : 3 ≤ n) (hr : 1 ≤ r) (hb : 1 ≤ b) (hmb : m * b = n) (hrw : r ≤ w)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hCt : 0 < Ct) (hCr : 0 < Cr) (hCw : 0 < Cw) (hCε : 0 < Cε)
    (ht_le : (t : ℝ) ≤ Ct * distortionBound d n / ε ^ 2)
    (hr_le : (r : ℝ) ≤ Cr * (Real.log (Real.log n) + Real.log (1 / ε) + 1))
    (hb_ge : Real.log n / 2 ≤ (b : ℝ))
    (hw_le : (w : ℝ) ≤
      Cw * (t : ℝ) * (Real.log (Real.log n) + Real.log (1 / ε) + 1) * Real.log n)
    (hε_n : 1 / ε ^ 2 ≤ Cε * (n : ℝ) / (Real.log n) ^ 4) :
    (tournamentTotalCost n d t r m w : ℝ) ≤
      (38 * Cr + 38 * Ct * Cr + 6 * Ct + 18 * Ct ^ 2 * Cw * Cε) *
        (n : ℝ) * (d : ℝ) * (Real.log (Real.log n) + Real.log (1 / ε) + 1) / ε ^ 2 := by
  have hbase := theorem_tournament_time (d := d) (t := t) hr hmb hb hrw
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log n := by
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) h3
  have hlogn_pos : 0 < Real.log n := by linarith
  have hloglogn_nn : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlogn_ge1
  have hlogeps_nn : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hε0).mpr hε1)
  set L := Real.log (Real.log n) + Real.log (1 / ε) + 1
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hinv_ge1 : 1 ≤ 1 / ε ^ 2 := by
    rw [one_le_div hε2_pos]
    nlinarith
  have hD_le_d : distortionBound d n ≤ (d : ℝ) := by
    rw [distortionBound_eq_min]; exact min_le_left _ _
  have hD_le_log : distortionBound d n ≤ 3 * Real.log n := by
    rw [distortionBound_eq_min]; exact min_le_right _ _
  have ht_le_d : (t : ℝ) ≤ Ct * (d : ℝ) / ε ^ 2 :=
    le_trans ht_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD_le_d hCt.le) hε2_pos.le)
  have ht_le_log : (t : ℝ) ≤ 3 * Ct * Real.log n / ε ^ 2 := by
    calc (t : ℝ) ≤ Ct * (3 * Real.log n) / ε ^ 2 :=
          le_trans ht_le (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hD_le_log hCt.le) hε2_pos.le)
      _ = 3 * Ct * Real.log n / ε ^ 2 := by ring
  -- Term 1a: 38 * n * d * r ≤ 38 * Cr * n * d * L / ε²
  have hT1a : 38 * (n : ℝ) * (d : ℝ) * (r : ℝ) ≤
      38 * Cr * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by
    have h1 : 38 * (n : ℝ) * (d : ℝ) * (r : ℝ) ≤ 38 * Cr * (n : ℝ) * (d : ℝ) * L := by
      have hnd : 0 ≤ 38 * (n : ℝ) * (d : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hr_le hnd
      linarith
    have h2 : 38 * Cr * (n : ℝ) * (d : ℝ) * L ≤ 38 * Cr * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by
      have hnn : 0 ≤ 38 * Cr * (n : ℝ) * (d : ℝ) * L := by positivity
      calc 38 * Cr * (n : ℝ) * (d : ℝ) * L
          = 38 * Cr * (n : ℝ) * (d : ℝ) * L * 1 := (mul_one _).symm
        _ ≤ 38 * Cr * (n : ℝ) * (d : ℝ) * L * (1 / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hinv_ge1 hnn
        _ = 38 * Cr * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by ring
    exact le_trans h1 h2
  -- Term 1b: 38 * n * t * r ≤ 38 * Ct * Cr * n * d * L / ε²
  have hT1b : 38 * (n : ℝ) * (t : ℝ) * (r : ℝ) ≤
      38 * Ct * Cr * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by
    have htr : (t : ℝ) * (r : ℝ) ≤ (Ct * (d : ℝ) / ε ^ 2) * (Cr * L) :=
      mul_le_mul ht_le_d hr_le (by positivity) (by positivity)
    have h38n : 0 ≤ 38 * (n : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left htr h38n
    calc 38 * (n : ℝ) * (t : ℝ) * (r : ℝ)
        = 38 * (n : ℝ) * ((t : ℝ) * (r : ℝ)) := by ring
      _ ≤ 38 * (n : ℝ) * ((Ct * (d : ℝ) / ε ^ 2) * (Cr * L)) := this
      _ = 38 * Ct * Cr * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by ring
  -- Term 2: n * d * t / b ≤ 6 * Ct * n * d * L / ε²
  have hT2 : (n : ℝ) * (d : ℝ) * (t : ℝ) / (b : ℝ) ≤
      6 * Ct * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by
    have htb : (t : ℝ) / (b : ℝ) ≤ 6 * Ct / ε ^ 2 := by
      have hb_pos : 0 < (b : ℝ) := by positivity
      rw [div_le_iff₀ hb_pos]
      calc (t : ℝ) ≤ 3 * Ct * Real.log n / ε ^ 2 := ht_le_log
        _ = (6 * Ct / ε ^ 2) * (Real.log n / 2) := by ring
        _ ≤ (6 * Ct / ε ^ 2) * (b : ℝ) :=
            mul_le_mul_of_nonneg_left hb_ge (by positivity)
    have hnd : 0 ≤ (n : ℝ) * (d : ℝ) := by positivity
    calc (n : ℝ) * (d : ℝ) * (t : ℝ) / (b : ℝ)
        = (n : ℝ) * (d : ℝ) * ((t : ℝ) / (b : ℝ)) := by ring
      _ ≤ (n : ℝ) * (d : ℝ) * (6 * Ct / ε ^ 2) := mul_le_mul_of_nonneg_left htb hnd
      _ = (6 * Ct * (n : ℝ) * (d : ℝ) / ε ^ 2) * 1 := by ring
      _ ≤ (6 * Ct * (n : ℝ) * (d : ℝ) / ε ^ 2) * L :=
          mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
      _ = 6 * Ct * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by ring
  -- Term 3: 2 * d * t * w ≤ 18 * Ct^2 * Cw * Cε * n * d * L / ε²
  have hT3 : 2 * (d : ℝ) * (t : ℝ) * (w : ℝ) ≤
      18 * Ct ^ 2 * Cw * Cε * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by
    have htw : (t : ℝ) * (w : ℝ) ≤ Cw * (t : ℝ) ^ 2 * L * Real.log n := by
      have h1 := mul_le_mul_of_nonneg_left hw_le (Nat.cast_nonneg t)
      calc (t : ℝ) * (w : ℝ)
          ≤ (t : ℝ) * (Cw * (t : ℝ) * L * Real.log n) := h1
        _ = Cw * (t : ℝ) ^ 2 * L * Real.log n := by ring
    have ht2 : (t : ℝ) ^ 2 ≤ (3 * Ct * Real.log n / ε ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le_log 2
    have hlog3_eps : (Real.log n) ^ 3 / ε ^ 2 ≤ Cε * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hε_n (pow_nonneg hlogn_pos.le 3)
      have hl4_ne : (Real.log n) ^ 4 ≠ 0 := by positivity
      have hl_ne : Real.log n ≠ 0 := hlogn_pos.ne'
      have hsimp : (Real.log n) ^ 3 * (Cε * (n : ℝ) / (Real.log n) ^ 4) =
          Cε * (n : ℝ) / Real.log n := by field_simp
      rw [hsimp] at hmul
      calc (Real.log n) ^ 3 / ε ^ 2
          = (Real.log n) ^ 3 * (1 / ε ^ 2) := by ring
        _ ≤ Cε * (n : ℝ) / Real.log n := hmul
        _ ≤ Cε * (n : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hlogn_ge1
        _ = Cε * (n : ℝ) := div_one _
    have h2 : (t : ℝ) * (w : ℝ) ≤ 9 * Ct ^ 2 * Cw * Cε * (n : ℝ) * L / ε ^ 2 := by
      calc (t : ℝ) * (w : ℝ)
          ≤ Cw * (t : ℝ) ^ 2 * L * Real.log n := htw
        _ ≤ Cw * (3 * Ct * Real.log n / ε ^ 2) ^ 2 * L * Real.log n := by
            gcongr
        _ = 9 * Ct ^ 2 * Cw * L / ε ^ 2 * ((Real.log n) ^ 3 / ε ^ 2) := by ring
        _ ≤ 9 * Ct ^ 2 * Cw * L / ε ^ 2 * (Cε * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog3_eps (by positivity)
        _ = 9 * Ct ^ 2 * Cw * Cε * (n : ℝ) * L / ε ^ 2 := by ring
    calc 2 * (d : ℝ) * (t : ℝ) * (w : ℝ)
        = 2 * (d : ℝ) * ((t : ℝ) * (w : ℝ)) := by ring
      _ ≤ 2 * (d : ℝ) * (9 * Ct ^ 2 * Cw * Cε * (n : ℝ) * L / ε ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 18 * Ct ^ 2 * Cw * Cε * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by ring
  have h1 : 38 * (n : ℝ) * ((d : ℝ) + (t : ℝ)) * (r : ℝ) =
      38 * (n : ℝ) * (d : ℝ) * (r : ℝ) + 38 * (n : ℝ) * (t : ℝ) * (r : ℝ) := by ring
  have hsum : (38 * Cr + 38 * Ct * Cr + 6 * Ct + 18 * Ct ^ 2 * Cw * Cε) *
      (n : ℝ) * (d : ℝ) * L / ε ^ 2 =
      38 * Cr * (n : ℝ) * (d : ℝ) * L / ε ^ 2 +
      38 * Ct * Cr * (n : ℝ) * (d : ℝ) * L / ε ^ 2 +
      6 * Ct * (n : ℝ) * (d : ℝ) * L / ε ^ 2 +
      18 * Ct ^ 2 * Cw * Cε * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by ring
  linarith

end Papers.arxiv_2505_08957
