module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Modularity
public import PaperLib.Probability.Combinatorics.PreferentialAttachment

import Papers.arxiv_2501_06771.GreedyImbalance
import Papers.arxiv_2501_06771.GreedyVolume
import Papers.arxiv_2501_06771.MeasureDefs
import Papers.arxiv_2501_06771.Modularity
import Papers.arxiv_2501_06771.PairGreedyGain

/-!
# Prokhorenkova–Prałat–Raigorodskii Modularity Bounds for Preferential Attachment Graphs

This module formalizes both bounds of Theorem 2 (`\label{thm:Prokh_Gnh_modularity}`) of the paper,
originating in Prokhorenkova, Prałat, and Raigorodskii (*Internet Mathematics*, 2017): the
deterministic and high-probability expansion upper bound
`\mathrm{mod}(G_n^h) \le 1 - \min\{\delta(G_n^h)/(2h), 1/16\}` and the unconditional
high-probability `\Omega(1/\sqrt{h})` lower bound via the online sequential pair-greedy
bipartition, proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».modularity_paGraph_le_one_sub_min_edgeExpansion`:
  deterministic bound `\mathrm{mod}(G_n^h) \le 1 - \min\{\delta(G_n^h)/(2h), 1/16\}` for `h ≥ 1`,
  `n ≥ 2`.
* `Papers.«arxiv-2501.06771».tendsto_prob_modularity_le_one_sub_min_edgeExpansion`:
  high-probability `1 - \min\{\delta(G_n^h)/(2h), 1/16\}` modularity upper bound as `n → ∞`.
* `Papers.«arxiv-2501.06771».exists_pos_tendsto_prob_div_sqrt_le_modularity`:
  existence of a uniform constant `c > 0` (`c = 1 / 16000`) such that for every `h ≥ 1`,
  `c / √h ≤ \mathrm{mod}(G_n^h)` with probability tending to `1` as `n → ∞`.

## Source correspondence

* `modularity_PA.tex`, `\label{thm:Prokh_Gnh_modularity}`
  (Theorem 2, lines 197--207).
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Graph

namespace Papers.arxiv_2501_06771

/-! ### Expansion modularity upper bound on `paGraph` -/

section ExpansionUpper

/-- Deterministic expansion upper bound on modularity for `paGraph h n ω` whenever `1 ≤ h` and
`2 ≤ n`: `\mathrm{mod}(G_n^h) \le 1 - \min\{\delta(G_n^h)/(2h), 1/16\}`. -/
theorem modularity_paGraph_le_one_sub_min_edgeExpansion {h n : ℕ} (hh : 1 ≤ h) (hn : 2 ≤ n)
    (ω : PATrajectory (h * n)) :
    (paGraph h n ω).modularity ≤
      1 - min ((paGraph h n ω).edgeExpansion / (2 * (h : ℝ))) (1 / 16) :=
  modularity_le_one_sub_min_edgeExpansion hh ((ncard_vertexSet_paGraph hh ω).symm ▸ hn)
    ((edgeCount_paGraph hh ω).trans (by rw [ncard_vertexSet_paGraph hh ω]))
    fun _ hv ↦ le_degree_paGraph hh ω hv

/-- High-probability expansion upper bound (`\label{thm:Prokh_Gnh_modularity}`, upper-bound part):
for every `h ≥ 1`, `\mathrm{mod}(G_n^h) \le 1 - \min\{\delta(G_n^h)/(2h), 1/16\}` with probability
tending to `1` as `n → ∞`. -/
theorem tendsto_prob_modularity_le_one_sub_min_edgeExpansion {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      (paGraph h n ω).modularity ≤
        1 - min ((paGraph h n ω).edgeExpansion / (2 * (h : ℝ))) (1 / 16)})
      atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have huniv : {ω : PATrajectory (h * n) |
      (paGraph h n ω).modularity ≤
        1 - min ((paGraph h n ω).edgeExpansion / (2 * (h : ℝ))) (1 / 16)} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact modularity_paGraph_le_one_sub_min_edgeExpansion hh hn ω
  rw [huniv, probReal_univ]

end ExpansionUpper

/-! ### Prokhorenkova–Prałat–Raigorodskii `Ω(1/√h)` modularity lower bound -/

private lemma tendsto_measureReal_inter_one {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {A B : ∀ n, Set (Ω n)}
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (htA : Tendsto (fun n ↦ (μ n).real (A n)) l (𝓝 1))
    (htB : Tendsto (fun n ↦ (μ n).real (B n)) l (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n)) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (htA.add htB).sub_const 1) tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hca : (μ n).real (A n)ᶜ = 1 - (μ n).real (A n) := by
    rw [measureReal_compl (hA n), probReal_univ]
  have hcb : (μ n).real (B n)ᶜ = 1 - (μ n).real (B n) := by
    rw [measureReal_compl (hB n), probReal_univ]
  have hcab : (μ n).real (A n ∩ B n)ᶜ = 1 - (μ n).real (A n ∩ B n) := by
    rw [measureReal_compl ((hA n).inter (hB n)), probReal_univ]
  have hunion : (μ n).real ((A n)ᶜ ∪ (B n)ᶜ) ≤ (μ n).real (A n)ᶜ + (μ n).real (B n)ᶜ :=
    measureReal_union_le (A n)ᶜ (B n)ᶜ
  rw [← Set.compl_inter, hcab, hca, hcb] at hunion
  linarith

section LowerBound

private lemma tendsto_prob_greedyGainEvent {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      ((n / 2 - 3200 * h : ℕ) : ℝ) * (Real.sqrt h / 1600) <
        ∑ k ∈ Finset.Icc (3200 * h + 1) (n / 2),
          (|pairGreedyStepImb 0 ∅ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ))})
      atTop (𝓝 1) := by
  let k₀ := 3200 * h
  let N₀ := max (32000 * h + 4) (max (16000 * (12800 * h ^ 2 + h)) (676000 ^ 2 * h))
  let E₁ : ∀ n, Set (PATrajectory (h * n)) := fun n ↦ {ω |
    ((n / 2 - k₀ : ℕ) : ℝ) * (Real.sqrt h / 1600) <
      ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2),
        (|pairGreedyStepImb 0 ∅ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ))}
  have hbad : Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real (E₁ n)ᶜ) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) / (1638400000 * (h : ℝ)))))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (1638400000 * (h : ℝ))) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
      exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hdiv)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hk₀_le : k₀ ≤ n / 2 := by dsimp [N₀, k₀] at hn ⊢; omega
    have hvols : ∀ (k : ℕ) (hk : k ∈ Set.Icc (k₀ + 1) (n / 2)), ∀ (ω : PATrajectory (h * n)),
        let Aprev := pairGreedyPrefix 0 ∅ ω (k - 1)
        let Bprev := Set.Icc 1 (2 * (k - 1)) \ Aprev
        let M₀ := 2 * h * (k - 1)
        let hM₀ : M₀ ≤ h * n := by
          have hk2 := hk.2; dsimp [M₀]
          calc 2 * h * (k - 1) = h * (2 * (k - 1)) := by ring
            _ ≤ h * n := Nat.mul_le_mul_left h (by omega)
        (M₀ : ℝ) / 3 ≤
          ((paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume
            (paMiniVertices h (2 * (k - 1)) Aprev) : ℝ) ∧
        (M₀ : ℝ) / 3 ≤
          ((paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume
            (paMiniVertices h (2 * (k - 1)) Bprev) : ℝ) := by
      intro k hk ω Aprev Bprev M₀ hM₀
      have hk_rng : 2 * (k - 1) ≤ n := by have := hk.2; omega
      obtain ⟨_, _, _, _, _, hmA_sub, hmB_sub, _, hmA_card, hmB_card⟩ :=
        greedy_ncard_eq hh hk_rng ω
      have hM₀_eq : M₀ = 2 * (h * (k - 1)) := by dsimp [M₀]; ring
      have hcard_le : ∀ mS : Set ℕ, mS ⊆ Set.Icc 1 M₀ → mS.ncard = h * (k - 1) →
          (M₀ : ℝ) / 3 ≤ ((paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume mS : ℝ) := by
        intro mS hmS hc
        have h1 : h * (k - 1) ≤ (paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume mS :=
          hc ▸ ncard_le_volume_paTree _ hmS
        have h1r : ((h * (k - 1) : ℕ) : ℝ) ≤
            ((paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume mS : ℝ) :=
          Nat.cast_le.mpr h1
        have h2 : (M₀ : ℝ) / 3 ≤ ((h * (k - 1) : ℕ) : ℝ) := by
          rw [hM₀_eq, Nat.cast_mul, Nat.cast_ofNat]
          linarith [show (0 : ℝ) ≤ ((h * (k - 1) : ℕ) : ℝ) by positivity]
        exact h2.trans h1r
      exact ⟨hcard_le _ hmA_sub hmA_card, hcard_le _ hmB_sub hmB_card⟩
    have hm_ge : (2 / 5 : ℝ) * (n : ℝ) ≤ ((n / 2 - k₀ : ℕ) : ℝ) := by
      have hnat : 2 * n ≤ 5 * (n / 2 - k₀) := by dsimp [N₀, k₀] at hn ⊢; omega
      have hreal : 2 * (n : ℝ) ≤ 5 * ((n / 2 - k₀ : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hm_ge1 : (1 : ℝ) ≤ ((n / 2 - k₀ : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp [N₀, k₀] at hn ⊢; omega : 1 ≤ n / 2 - k₀)
    have hm_pos : (0 : ℝ) < ((n / 2 - k₀ : ℕ) : ℝ) := by linarith
    have ht_pos : 0 < ((n / 2 - k₀ : ℕ) : ℝ) * (Real.sqrt h / 1600) :=
      mul_pos hm_pos (div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hh)) (by norm_num))
    have hgain := pairGreedy_gain_sum_prob_ge hh hk₀_le le_rfl ∅ hvols ht_pos
    have hcompl_eq : (E₁ n)ᶜ = {ω |
        ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2),
            (|pairGreedyStepImb 0 ∅ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)) ≤
          ((n / 2 - k₀ : ℕ) : ℝ) * (Real.sqrt h / 800) -
            ((n / 2 - k₀ : ℕ) : ℝ) * (Real.sqrt h / 1600)} := by
      ext ω; simp only [E₁, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      constructor <;> intro hω <;> linarith
    rw [hcompl_eq]
    refine hgain.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_div, neg_le_neg_iff]
    have hm1 : ((n / 2 - k₀ : ℕ) : ℝ) + 1 ≤ 2 * ((n / 2 - k₀ : ℕ) : ℝ) := by linarith
    have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
    have hsq : (((n / 2 - k₀ : ℕ) : ℝ) * (Real.sqrt h / 1600)) ^ 2 =
        ((n / 2 - k₀ : ℕ) : ℝ) ^ 2 * (h : ℝ) / 2560000 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hh_pos.le]; ring
    rw [hsq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (n : ℝ) * (2560000 * (128 * (h : ℝ) ^ 2 * (((n / 2 - k₀ : ℕ) : ℝ) + 1)))
        ≤ (n : ℝ) * (2560000 * (128 * (h : ℝ) ^ 2 * (2 * ((n / 2 - k₀ : ℕ) : ℝ)))) := by
          gcongr
      _ = (655360000 * (n : ℝ)) * ((h : ℝ) ^ 2 * ((n / 2 - k₀ : ℕ) : ℝ)) := by ring
      _ ≤ (1638400000 * ((n / 2 - k₀ : ℕ) : ℝ)) *
            ((h : ℝ) ^ 2 * ((n / 2 - k₀ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((n / 2 - k₀ : ℕ) : ℝ) ^ 2 * (h : ℝ) * (1638400000 * (h : ℝ)) := by ring
  have hcomp : ∀ n, (paTreeMeasure (h * n)).real (E₁ n) =
      1 - (paTreeMeasure (h * n)).real (E₁ n)ᶜ := fun n ↦ by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_sub_cancel]
  have hsub : Tendsto (fun n : ℕ ↦ 1 - (paTreeMeasure (h * n)).real (E₁ n)ᶜ)
      atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  exact hsub.congr fun n ↦ (hcomp n).symm

private lemma tendsto_prob_greedyMartingale_lt {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      |greedyMartingale h n (n / 2) ω| < Real.sqrt h * Real.sqrt (Real.sqrt n)})
      atTop (𝓝 1) := by
  let E₂ : ∀ n, Set (PATrajectory (h * n)) := fun n ↦ {ω |
    |greedyMartingale h n (n / 2) ω| < Real.sqrt h * Real.sqrt (Real.sqrt n)}
  have hbad : Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real (E₂ n)ᶜ) atTop (𝓝 0) := by
    have hrr : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hdom : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-Real.sqrt (Real.sqrt (n : ℝ)) / 32))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ -Real.sqrt (Real.sqrt (n : ℝ)) / 32) atTop atBot := by
        simp_rw [neg_div]
        exact Filter.tendsto_neg_atTop_atBot.comp
          (hrr.atTop_div_const (by norm_num : (0 : ℝ) < 32))
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hcompl_eq : (E₂ n)ᶜ = {ω |
        Real.sqrt h * Real.sqrt (Real.sqrt n) ≤ |greedyMartingale h n (n / 2) ω|} := by
      ext ω; simp only [E₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [hcompl_eq]; exact greedyMartingale_azuma_tail hh hn
  have hcomp : ∀ n, (paTreeMeasure (h * n)).real (E₂ n) =
      1 - (paTreeMeasure (h * n)).real (E₂ n)ᶜ := fun n ↦ by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_sub_cancel]
  simpa [E₂, hcomp] using tendsto_const_nhds.sub hbad

private lemma tendsto_prob_greedyResid_lt {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
      ∑ k ∈ Finset.range (n / 2), |greedyResid h n k ω| < Real.sqrt h * Real.sqrt (Real.sqrt n)})
      atTop (𝓝 1) := by
  let E₃ : ∀ n, Set (PATrajectory (h * n)) := fun n ↦ {ω |
    ∑ k ∈ Finset.range (n / 2), |greedyResid h n k ω| < Real.sqrt h * Real.sqrt (Real.sqrt n)}
  have hbad : Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real (E₃ n)ᶜ) atTop (𝓝 0) := by
    have hrr : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hdom : Tendsto (fun n : ℕ ↦ 4 / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hrr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hcompl_eq : (E₃ n)ᶜ = {ω |
        Real.sqrt h * Real.sqrt (Real.sqrt n) ≤
          ∑ k ∈ Finset.range (n / 2), |greedyResid h n k ω|} := by
      ext ω; simp only [E₃, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [hcompl_eq]; exact greedyResid_markov_tail hh hn
  have hcomp : ∀ n, (paTreeMeasure (h * n)).real (E₃ n) =
      1 - (paTreeMeasure (h * n)).real (E₃ n)ᶜ := fun n ↦ by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_sub_cancel]
  simpa [E₃, hcomp] using tendsto_const_nhds.sub hbad

private lemma greedyCutTerm_ge_of_event {h n : ℕ} (hh : 1 ≤ h)
    (hn : max (32000 * h + 4) (max (16000 * (12800 * h ^ 2 + h)) (676000 ^ 2 * h)) ≤ n)
    {ω : PATrajectory (h * n)}
    (hω1 : ((n / 2 - 3200 * h : ℕ) : ℝ) * (Real.sqrt h / 1600) <
      ∑ k ∈ Finset.Icc (3200 * h + 1) (n / 2),
        (|pairGreedyStepImb 0 ∅ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ))) :
    let A := pairGreedyPartition 0 ∅ ω
    let B := V(paGraph h n ω) \ A
    3 / (32000 * Real.sqrt h) ≤
      (((paGraph h n ω).edgeCount : ℝ) - 2 * ((paGraph h n ω).edgesBetween A B : ℝ)) /
        (2 * ((paGraph h n ω).edgeCount : ℝ)) := by
  intro A B
  let k₀ := 3200 * h
  have hk₀_le : k₀ ≤ n / 2 := by dsimp [k₀]; omega
  have hB_eq : B = Set.Icc 1 n \ A := by dsimp [B]; rw [vertexSet_paGraph hh ω]
  have hcut_low := edgesBetween_pairGreedyPartition_lower hh (by omega : 2 * 0 ≤ n) ∅ ω
  dsimp only at hcut_low
  have hr₀_0 :
      (paGraph h (2 * 0) (paPrefixProj (h * (2 * 0))
          (Nat.mul_le_mul_left h (by omega)) ω)).edgesBetween
        (∅ ∩ Set.Icc 1 (2 * 0)) (Set.Icc 1 (2 * 0) \ (∅ ∩ Set.Icc 1 (2 * 0))) = 0 := by
    simp [Graph.edgesBetween_def]
  have h0_cast : ((2 * h * 0 : ℕ) : ℝ) = 0 := by simp
  rw [hr₀_0, h0_cast] at hcut_low
  simp only [Nat.cast_zero, mul_zero, sub_self, zero_add] at hcut_low
  have hsplit_cut : ∑ k ∈ Finset.Icc 1 (n / 2),
        (|pairGreedyStepImb 0 ∅ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 k₀,
          (|pairGreedyStepImb 0 ∅ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)) +
        ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2),
          (|pairGreedyStepImb 0 ∅ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)) := by
    have hsub : Finset.Icc 1 k₀ ⊆ Finset.Icc 1 (n / 2) := Finset.Icc_subset_Icc_right hk₀_le
    rw [← Finset.sum_sdiff hsub, add_comm]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  have hinit_bd : -(12800 * (h : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 k₀,
      (|pairGreedyStepImb 0 ∅ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)) := by
    calc -(12800 * (h : ℝ) ^ 2)
        = ∑ _k ∈ Finset.Icc 1 k₀, (-(4 * (h : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            show k₀ + 1 - 1 = 3200 * h from rfl]
          push_cast; ring
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
          have hrec_le : (pairGreedyRecentCount ω k : ℝ) ≤ 2 * (h : ℝ) := by
            exact_mod_cast pairGreedyRecentCount_le ω k
          linarith [abs_nonneg (pairGreedyStepImb 0 ∅ ω k)]
  have hm_ge : (2 / 5 : ℝ) * (n : ℝ) ≤ ((n / 2 - k₀ : ℕ) : ℝ) := by
    have hnat : 2 * n ≤ 5 * (n / 2 - k₀) := by dsimp [k₀] at *; omega
    have hreal : 2 * (n : ℝ) ≤ 5 * ((n / 2 - k₀ : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsh_ge1 : (1 : ℝ) ≤ Real.sqrt h := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hh)
  have hconst_bd : 12800 * (h : ℝ) ^ 2 + (h : ℝ) ≤ (n : ℝ) * Real.sqrt h / 16000 := by
    have hnat : 16000 * (12800 * h ^ 2 + h) ≤ n := by omega
    have hreal : 16000 * (12800 * (h : ℝ) ^ 2 + (h : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnat
    have h1 : 12800 * (h : ℝ) ^ 2 + (h : ℝ) ≤ (n : ℝ) / 16000 := by linarith
    exact h1.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg n) hsh_ge1) (by norm_num))
  have hcut_num : 3 * (n : ℝ) * Real.sqrt h / 16000 ≤
      ((h * n : ℕ) : ℝ) - 2 * ((paGraph h n ω).edgesBetween A B : ℝ) := by
    rw [← hB_eq] at hcut_low
    have hstep1 : (2 / 5 : ℝ) * (n : ℝ) * (Real.sqrt h / 1600) ≤
        ((n / 2 - k₀ : ℕ) : ℝ) * (Real.sqrt h / 1600) :=
      mul_le_mul_of_nonneg_right hm_ge (by positivity)
    linarith
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hmul_pos : (0 : ℝ) < 2 * ((h * n : ℕ) : ℝ) := by push_cast; positivity
  rw [edgeCount_paGraph hh ω]
  refine le_trans ?_ (div_le_div_of_nonneg_right hcut_num hmul_pos.le)
  rw [le_div_iff₀ hmul_pos]
  have hsh2 : Real.sqrt h * Real.sqrt h = (h : ℝ) := Real.mul_self_sqrt hh_pos.le
  push_cast
  exact le_of_eq <| calc 3 / (32000 * Real.sqrt h) * (2 * ((h : ℝ) * (n : ℝ)))
      = 3 / (32000 * Real.sqrt h) * (2 * (Real.sqrt h * Real.sqrt h * (n : ℝ))) := by rw [hsh2]
    _ = 3 * (n : ℝ) * Real.sqrt h / 16000 := by field_simp [hsh_pos.ne']; ring

private lemma greedyImbalanceTerm_le_of_events {h n : ℕ} (hh : 1 ≤ h)
    (hn : max (32000 * h + 4) (max (16000 * (12800 * h ^ 2 + h)) (676000 ^ 2 * h)) ≤ n)
    {ω : PATrajectory (h * n)}
    (hω2 : |greedyMartingale h n (n / 2) ω| < Real.sqrt h * Real.sqrt (Real.sqrt n))
    (hω3 : ∑ k ∈ Finset.range (n / 2), |greedyResid h n k ω| <
      Real.sqrt h * Real.sqrt (Real.sqrt n)) :
    let A := pairGreedyPartition 0 ∅ ω
    let B := V(paGraph h n ω) \ A
    (((paGraph h n ω).volume A : ℝ) - ((paGraph h n ω).volume B : ℝ)) ^ 2 /
        (8 * ((paGraph h n ω).edgeCount : ℝ) ^ 2) ≤
      1 / (32000 * Real.sqrt h) := by
  intro A B
  have hn2 : 2 ≤ n := by omega
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let m := n / 2
  let Mm := 2 * h * m
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hMm_pos : 1 ≤ Mm := Nat.mul_pos (by omega) hm_pos
  have hMm_le : Mm ≤ h * n := by
    calc 2 * h * m = h * (2 * m) := by ring
      _ ≤ h * n := Nat.mul_le_mul_left h (Nat.mul_div_le n 2)
  have htel := greedy_telescoping (h := h) (n := n) (r := m) (Nat.mul_div_le n 2) ω
  have hres_abs : |∑ k ∈ Finset.range m, greedyResid h n k ω| ≤
      ∑ k ∈ Finset.range m, |greedyResid h n k ω| := Finset.abs_sum_le_sum_abs _ _
  have hcoeff_bd : |coeffC Mm * greedyVdiff h n m ω| ≤
      2 * Real.sqrt h * Real.sqrt (Real.sqrt n) := by
    rw [← htel]
    exact (abs_add_le _ _).trans (by linarith [hres_abs])
  have hcoeff_lo : 1 / (6 * Real.sqrt (h * n : ℕ)) ≤ coeffC Mm := by
    have h1 := inv_six_sqrt_le_coeffC hMm_pos
    have hrt : Real.sqrt (Mm : ℝ) ≤ Real.sqrt ((h * n : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hMm_le)
    exact (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hrt (by positivity))).trans h1
  have hvdiff_bd : |greedyVdiff h n m ω| ≤
      12 * (h : ℝ) * Real.sqrt n * Real.sqrt (Real.sqrt n) := by
    rw [abs_mul, abs_of_nonneg (coeffC_nonneg Mm)] at hcoeff_bd
    have hprod_lo : (1 / (6 * Real.sqrt (h * n : ℕ))) * |greedyVdiff h n m ω| ≤
        2 * Real.sqrt h * Real.sqrt (Real.sqrt n) :=
      (mul_le_mul_of_nonneg_right hcoeff_lo (abs_nonneg _)).trans hcoeff_bd
    have hrt_hn : Real.sqrt ((h * n : ℕ) : ℝ) = Real.sqrt h * Real.sqrt n := by
      push_cast; exact Real.sqrt_mul hh_pos.le n
    rw [hrt_hn] at hprod_lo
    have h6_pos : (0 : ℝ) < 6 * (Real.sqrt h * Real.sqrt n) := by positivity
    have hmul := (div_le_iff₀ h6_pos).mp (by simpa only [one_div, inv_mul_eq_div] using hprod_lo)
    calc |greedyVdiff h n m ω|
        ≤ 2 * Real.sqrt h * Real.sqrt (Real.sqrt n) * (6 * (Real.sqrt h * Real.sqrt n)) := hmul
      _ = 12 * (Real.sqrt h * Real.sqrt h) * Real.sqrt n * Real.sqrt (Real.sqrt n) := by ring
      _ = 12 * (h : ℝ) * Real.sqrt n * Real.sqrt (Real.sqrt n) := by
          rw [Real.mul_self_sqrt hh_pos.le]
  have hvol_graph := volume_paGraph_pairGreedy_diff_sub_le hh hn2 ω
  have h16 : 16 ≤ n := by
    have : 676000 ^ 2 * h ≤ n := by omega
    nlinarith
  have hn_ge_prod : 3 ≤ Real.sqrt n * Real.sqrt (Real.sqrt n) := by
    have h4 : (4 : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 16 ≤ n))
    have h2 : (2 : ℝ) ≤ Real.sqrt (Real.sqrt n) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith
  have hvol_abs : |((paGraph h n ω).volume A : ℝ) - ((paGraph h n ω).volume B : ℝ)| ≤
      13 * (h : ℝ) * Real.sqrt n * Real.sqrt (Real.sqrt n) := by
    have hDm : |greedyVdiff h n m ω| = |((paTree Mm (paPrefixProj Mm hMm_le ω)).volume
          (paMiniVertices h (2 * m) (pairGreedyPrefix 0 ∅ ω m)) : ℝ) -
        ((paTree Mm (paPrefixProj Mm hMm_le ω)).volume
          (paMiniVertices h (2 * m) (Set.Icc 1 (2 * m) \ pairGreedyPrefix 0 ∅ ω m)) : ℝ)| := by
      rw [greedyVdiff_of_le (Nat.mul_div_le n 2)]
    have h3h : 3 * (h : ℝ) ≤ (h : ℝ) * Real.sqrt n * Real.sqrt (Real.sqrt n) := by
      nlinarith
    have htri := abs_add_le
      ((((paGraph h n ω).volume A : ℝ) - ((paGraph h n ω).volume B : ℝ)) -
        (((paTree Mm (paPrefixProj Mm hMm_le ω)).volume
          (paMiniVertices h (2 * m) (pairGreedyPrefix 0 ∅ ω m)) : ℝ) -
        ((paTree Mm (paPrefixProj Mm hMm_le ω)).volume
          (paMiniVertices h (2 * m) (Set.Icc 1 (2 * m) \ pairGreedyPrefix 0 ∅ ω m)) : ℝ)))
      (((paTree Mm (paPrefixProj Mm hMm_le ω)).volume
          (paMiniVertices h (2 * m) (pairGreedyPrefix 0 ∅ ω m)) : ℝ) -
        ((paTree Mm (paPrefixProj Mm hMm_le ω)).volume
          (paMiniVertices h (2 * m) (Set.Icc 1 (2 * m) \ pairGreedyPrefix 0 ∅ ω m)) : ℝ))
    rw [sub_add_cancel] at htri
    dsimp only [A, B, m, Mm] at hvol_graph ⊢
    rw [← hDm] at htri
    linarith
  rw [edgeCount_paGraph hh ω]
  have hsq : (((paGraph h n ω).volume A : ℝ) - ((paGraph h n ω).volume B : ℝ)) ^ 2 ≤
      169 * (h : ℝ) ^ 2 * (n : ℝ) * Real.sqrt n := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hvol_abs 2
    rw [sq_abs] at h1
    calc (((paGraph h n ω).volume A : ℝ) - ((paGraph h n ω).volume B : ℝ)) ^ 2
        ≤ (13 * (h : ℝ) * Real.sqrt n * Real.sqrt (Real.sqrt n)) ^ 2 := h1
      _ = 169 * (h : ℝ) ^ 2 * (Real.sqrt n) ^ 2 * (Real.sqrt (Real.sqrt n)) ^ 2 := by ring
      _ = 169 * (h : ℝ) ^ 2 * (n : ℝ) * Real.sqrt n := by
          rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hden_ge : 676000 * Real.sqrt h ≤ Real.sqrt n := by
    have hnat : 676000 ^ 2 * h ≤ n := by omega
    have hreal : (676000 : ℝ) ^ 2 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    refine Real.le_sqrt_of_sq_le ?_
    calc (676000 * Real.sqrt h) ^ 2 = (676000 : ℝ) ^ 2 * (Real.sqrt h) ^ 2 := by ring
      _ = (676000 : ℝ) ^ 2 * (h : ℝ) := by rw [Real.sq_sqrt hh_pos.le]
      _ ≤ (n : ℝ) := hreal
  calc (((paGraph h n ω).volume A : ℝ) - ((paGraph h n ω).volume B : ℝ)) ^ 2 /
          (8 * (((h * n : ℕ) : ℝ) ^ 2))
      ≤ (169 * (h : ℝ) ^ 2 * (n : ℝ) * Real.sqrt n) / (8 * (((h * n : ℕ) : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_right hsq (by positivity)
    _ = 169 / (8 * Real.sqrt n) := by
        push_cast
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc 169 * (h : ℝ) ^ 2 * (n : ℝ) * Real.sqrt n * (8 * Real.sqrt n)
            = 169 * 8 * (h : ℝ) ^ 2 * (n : ℝ) * Real.sqrt n ^ 2 := by ring
          _ = 169 * (8 * ((h : ℝ) * (n : ℝ)) ^ 2) := by
              rw [Real.sq_sqrt hn_pos.le]; ring
    _ ≤ 169 / (8 * (676000 * Real.sqrt h)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = 1 / (32000 * Real.sqrt h) := by ring

/-- High-probability `Ω(1 / √h)` modularity lower bound (`\label{thm:Prokh_Gnh_modularity}`,
lower-bound part): there exists a universal constant `c > 0` (`c = 1 / 16000`) such that for every
`h ≥ 1`, `c / √h ≤ (paGraph h n ω).modularity` with probability tending to `1` as `n → ∞`. -/
theorem exists_pos_tendsto_prob_div_sqrt_le_modularity :
    ∃ c > (0 : ℝ), ∀ {h : ℕ}, 1 ≤ h →
      Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real {ω |
        c / Real.sqrt h ≤ (paGraph h n ω).modularity}) atTop (𝓝 1) := by
  refine ⟨1 / 16000, by norm_num, fun {h} hh ↦ ?_⟩
  let N₀ := max (32000 * h + 4) (max (16000 * (12800 * h ^ 2 + h)) (676000 ^ 2 * h))
  have ht23 := tendsto_measureReal_inter_one (fun n ↦ paTreeMeasure (h * n))
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)
    (tendsto_prob_greedyMartingale_lt hh) (tendsto_prob_greedyResid_lt hh)
  have ht123 := tendsto_measureReal_inter_one (fun n ↦ paTreeMeasure (h * n))
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)
    (tendsto_prob_greedyGainEvent hh) ht23
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht123 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  refine measureReal_mono fun ω ⟨hω1, hω2, hω3⟩ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω1 hω2 hω3 ⊢
  have hn2 : 2 ≤ n := by dsimp [N₀] at hn; omega
  let A := pairGreedyPartition 0 ∅ ω
  have hterm1 := greedyCutTerm_ge_of_event hh hn hω1
  have hterm2 := greedyImbalanceTerm_le_of_events hh hn hω2 hω3
  have hmod_le := cut_sub_imbalance_sq_le_modularity (G := paGraph h n ω)
    ⟨1, (edgeSet_paGraph hh ω).symm ▸ ⟨le_rfl, by nlinarith⟩⟩
    ((pairGreedyPartition_subset_Icc (by omega : 2 * 0 ≤ n) ∅ ω).trans
      (vertexSet_paGraph hh ω).symm.subset)
    (by
      have hswap := (mem_pairGreedyPartition_pair_swap (h := h) (n := n) (r₀ := 0) (k := 1)
        le_rfl (by omega) ∅ ω).1
      by_cases h1 : 1 ∈ A
      · exact ⟨1, h1⟩
      · exact ⟨2, hswap.not_left.mp h1⟩)
    (by
      have hswap := (mem_pairGreedyPartition_pair_swap (h := h) (n := n) (r₀ := 0) (k := 1)
        le_rfl (by omega) ∅ ω).1
      have hV : V(paGraph h n ω) = Set.Icc 1 n := vertexSet_paGraph hh ω
      by_cases h1 : 1 ∈ A
      · exact ⟨2, hV ▸ ⟨by omega, hn2⟩, hswap.mp h1⟩
      · exact ⟨1, hV ▸ ⟨le_rfl, by omega⟩, h1⟩)
  change (1 / 16000 : ℝ) / Real.sqrt h ≤ (paGraph h n ω).modularity
  have hc_eq : (1 / 16000 : ℝ) / Real.sqrt h =
      3 / (32000 * Real.sqrt h) - 1 / (32000 * Real.sqrt h) := by ring
  rw [hc_eq]
  exact (sub_le_sub hterm1 hterm2).trans hmod_le

end LowerBound

end Papers.arxiv_2501_06771
