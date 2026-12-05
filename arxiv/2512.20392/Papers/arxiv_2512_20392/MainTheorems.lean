module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Kühn, Lisa Sauermann, Raphael
   Steiner, Yuval Wigderson, "Disproof of the Odd Hadwiger Conjecture", arXiv:2512.20392,
   https://arxiv.org/abs/2512.20392. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.OddHadwiger
public import Papers.arxiv_2512_20392.ProbSpace

import Papers.arxiv_2512_20392.ChernoffAndConcentration
import Papers.arxiv_2512_20392.CombinatorialLemmas
import Papers.arxiv_2512_20392.RandomFunctions
import Papers.arxiv_2512_20392.RandomGraphs
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Main Theorems and Disproof of the Odd Hadwiger Conjecture (`arxiv-2512.20392`)

This module combines the probabilistic lemmas (`ChernoffAndConcentration`, `RandomFunctions`,
`RandomGraphs`) and deterministic combinatorial reductions (`CombinatorialLemmas`) to prove the
main theorems of Marcus Kühn, Lisa Sauermann, Raphael Steiner, and Yuval Wigderson,
*Disproof of the Odd Hadwiger Conjecture* (`arXiv:2512.20392`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20392.measureReal_good_and_pairing_le`: per-pairing probability bound
  `eq:to-show-one-P` showing that the joint good event together with a fixed $s$-pairing forming an
  odd connected pairing has probability at most $n^{-2n}$.
* `Papers.arxiv_2512_20392.tendsto_measureReal_hasOddConnectedPairing`: with high probability as
  $n \to \infty$, the random graph $G$ avoids odd connected pairings of size $\lceil \varepsilon n
  \rceil$.
* `Papers.arxiv_2512_20392.exists_graph_indepNum_le_two_not_hasOddConnectedPairing`:
  Theorem `thm:odd pairing` (`main.tex` L280–282).
* `Papers.arxiv_2512_20392.exists_graph_indepNum_le_two_not_hasOddCliqueMinor`:
  Theorem `thm:main alpha=2` (`main.tex` L208–210).
* `Papers.arxiv_2512_20392.exists_graph_chromaticNumber_ge_not_hasOddCliqueMinor` and
  `Papers.arxiv_2512_20392.exists_counterexample_oddHadwiger`:
  Theorem `thm:main` (`main.tex` L200–202).
* `Papers.arxiv_2512_20392.not_oddHadwigerConjecture`: disproof of
  `SimpleGraph.OddHadwigerConjecture` (`conj:odd hadwiger`, `main.tex` L188–191).

## Source correspondence

* `main.tex` Sections 1, 3, and 4.2–4.3:
  `conj:odd hadwiger`, `thm:main`, `thm:main alpha=2`, `thm:odd pairing`, and
  `eq:to-show-one-P`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2512_20392

/-! ### 1. Disintegration and Per-Pairing Bound (`eq:to-show-one-P`) -/

section OddPairingProof

/-- Product-disintegration inequality: if every `(H*_B, thin_B, π_R, π_B)` slice of `A` has
`(H*_R, thin_R)`-measure at most `c` when `Q` holds and `0` otherwise, then
`sampleMeasure n` assigns `A` probability at most `c * P[Q]`. -/
private lemma sampleMeasure_real_le_mul_of_rest_bound {n : ℕ} (hn : 3 ≤ n)
    (A : Set (Sample n))
    (Q : SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) ×
        (Fin n → Fin (mParam n)) × (Fin n → Fin (mParam n)) → Prop)
    [DecidablePred Q] {c : ℝ}
    (hslice : ∀ rest,
      (((G(Fin (mParam n), qStarUnit n)).prod (G(Fin (mParam n), qThinUnit n))).real
        {r | (r.1, r.2, rest) ∈ A}) ≤ if Q rest then c else 0) :
    (sampleMeasure n).real A ≤ c * (sampleMeasure n).real {ω | Q ω.2.2} := by
  classical
  let μRed := (G(Fin (mParam n), qStarUnit n)).prod (G(Fin (mParam n), qThinUnit n))
  let μRest := (G(Fin (mParam n), qStarUnit n)).prod ((G(Fin (mParam n), qThinUnit n)).prod
    ((unifMapMeasure n).prod (unifMapMeasure n)))
  have hQ_eq : (sampleMeasure n).real {ω | Q ω.2.2} =
      ∑ rest, (if Q rest then (1 : ℝ) else 0) * μRest.real {rest} := by
    rw [sampleMeasure_real_eq_sum_rest hn]
    refine Finset.sum_congr rfl fun rest _ ↦ ?_
    congr 1
    by_cases hQ : Q rest
    · have hset : {r : SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) |
          (r.1, r.2, rest) ∈ {ω : Sample n | Q ω.2.2}} = Set.univ := by
        ext r; simp [hQ]
      rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]
      simp [hQ]
    · have hset : {r : SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) |
          (r.1, r.2, rest) ∈ {ω : Sample n | Q ω.2.2}} = ∅ := by
        ext r; simp [hQ]
      rw [hset, measureReal_empty]
      simp [hQ]
  rw [sampleMeasure_real_eq_sum_rest hn A, hQ_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun rest _ ↦ ?_
  calc μRed.real {r | (r.1, r.2, rest) ∈ A} * μRest.real {rest}
      ≤ (if Q rest then c else 0) * μRest.real {rest} :=
        mul_le_mul_of_nonneg_right (hslice rest) measureReal_nonneg
    _ = c * ((if Q rest then (1 : ℝ) else 0) * μRest.real {rest}) := by
        split_ifs <;> ring

/-- All seven high-probability events together with `P` forming an odd connected pairing in `G`. -/
private def goodAndPairingEvent (n : ℕ) (ε : ℝ) (P : Finset (Fin n × Fin n)) : Set (Sample n) :=
  eventFR n ∩ eventFB n ∩ eventDR n ∩ eventDB n ∩ eventTR n ∩ eventTB n ∩ eventE n ε ∩
    {ω | IsOddConnectedPairing ω.gGraph P}

private lemma swapRB_preimage_goodAndPairingEvent (n : ℕ) (ε : ℝ) (P : Finset (Fin n × Fin n)) :
    Sample.swapRB ⁻¹' goodAndPairingEvent n ε P = goodAndPairingEvent n ε P := by
  have h1 : Sample.swapRB ⁻¹' {ω : Sample n | IsOddConnectedPairing ω.gGraph P} =
      {ω : Sample n | IsOddConnectedPairing ω.gGraph P} := by
    ext ω; simp [Sample.swapRB_gGraph]
  simp only [goodAndPairingEvent, Set.preimage_inter, swapRB_preimage_eventFR,
    swapRB_preimage_eventFB, swapRB_preimage_eventDR, swapRB_preimage_eventDB,
    swapRB_preimage_eventTR, swapRB_preimage_eventTB, swapRB_preimage_eventE, h1]
  ext ω
  simp only [Set.mem_inter_iff]
  tauto

/-- Per-pairing probability bound (`eq:to-show-one-P` in `main.tex` L464): for fixed
`0 < ε`, eventually in `n`, for every `⌈ε * n⌉₊`-pairing `P` in `Fin n`, the probability
that all seven good events hold and `P` is an odd connected pairing in `G` is at most
`n ^ (-(2 * n))`. -/
theorem measureReal_good_and_pairing_le {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ P : Finset (Fin n × Fin n),
        IsPairing P (Nat.ceil (ε * (n : ℝ))) →
        (sampleMeasure n).real
          (eventFR n ∩ eventFB n ∩ eventDR n ∩ eventDB n ∩ eventTR n ∩ eventTB n ∩ eventE n ε ∩
            {ω | IsOddConnectedPairing ω.gGraph P}) ≤
          (n : ℝ) ^ (-(2 * (n : ℝ))) := by
  classical
  let γ : ℝ := ε ^ 4 / 10
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge : ∀ᶠ n : ℕ in atTop, 15 / ε ^ 4 ≤ Real.log (n : ℝ) :=
    hlog_atTop.eventually (eventually_ge_atTop (15 / ε ^ 4))
  filter_upwards [eventually_ge_atTop 3, hlog_ge,
    card_respectfulEdgeSet_ge hε0,
    card_closedByCherry_le,
    measureReal_one_connection_survives_prod hγ]
    with n hn3 hlog_n hresp_card hcherry_card hsurv P hP
  have : IsProbabilityMeasure (sampleMeasure n) := isProbabilityMeasure_sampleMeasure hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc_nonneg : 0 ≤ (n : ℝ) ^ (-(2 * (n : ℝ))) := Real.rpow_nonneg hn_pos.le _
  have hs_ge : ε * (n : ℝ) ≤ (Nat.ceil (ε * (n : ℝ)) : ℝ) := Nat.le_ceil _
  have hred_bound :
      ∀ (R_pi : (Fin n → Fin (mParam n)) → (Fin n → Fin (mParam n)) → Prop),
        (∀ πR πB, R_pi πR πB → IsRespectful πR P ε) →
        (sampleMeasure n).real
            (goodAndPairingEvent n ε P ∩ {ω | R_pi ω.piR ω.piB}) ≤
          (n : ℝ) ^ (-(2 * (n : ℝ))) * (sampleMeasure n).real {ω | R_pi ω.piR ω.piB} := by
    intro R_pi hR_imp
    have hset_eq : {ω : Sample n | R_pi ω.2.2.2.2.1 ω.2.2.2.2.2} =
        {ω : Sample n | R_pi ω.piR ω.piB} := by
      ext ω; simp [Sample.piR_def, Sample.piB_def]
    refine (sampleMeasure_real_le_mul_of_rest_bound hn3
      (goodAndPairingEvent n ε P ∩ {ω | R_pi ω.piR ω.piB})
      (fun rest ↦ R_pi rest.2.2.1 rest.2.2.2) fun rest ↦ ?_).trans_eq (by rw [hset_eq])
    rcases rest with ⟨hStarB, thinB, piR, piB⟩
    by_cases hR : R_pi piR piB
    · simp only [hR, ↓reduceIte]
      let hB : SimpleGraph (Fin (mParam n)) := hStarB ⊓ thinB
      let hB' : SimpleGraph (Fin (mParam n)) := deleteTriangleEdges hB
      by_cases hgood_rest :
          (∀ x : Fin (mParam n),
            ((Finset.univ.filter fun u : Fin n ↦ piR u = x).card : ℝ) ≤
              2 * (n : ℝ) / (mParam n : ℝ)) ∧
          (∀ x : Fin (mParam n),
            ((Finset.univ.filter fun u : Fin n ↦ piB u = x).card : ℝ) ≤
              2 * (n : ℝ) / (mParam n : ℝ)) ∧
          (hB.maxDegree : ℝ) ≤ 2 * pParam n * (mParam n : ℝ)
      · obtain ⟨hfibR, hfibB, hdegB⟩ := hgood_rest
        let Γ := cherryEdgeGraph (Fin (mParam n)) (nonBlueCherryEdgeSet piR P hB' piB)
        have hΓ_edges : γ * (n : ℝ) ^ 2 ≤ (Γ.edgeSet.ncard : ℝ) := by
          rw [edgeSet_ncard_cherryEdgeGraph_nonBlueCherry]
          have h1 := hresp_card (Nat.ceil (ε * (n : ℝ))) P piR hP hs_ge (hR_imp piR piB hR) hfibR
          have h2 := hcherry_card hB hB' piB (deleteTriangleEdges_le hB) hdegB hfibB
          have h3 : ((respectfulEdgeSet piR P).card : ℝ) ≤
              ((nonBlueCherryEdgeSet piR P hB' piB).card : ℝ) +
                ((closedCherryPairs hB' piB).card : ℝ) := by
            exact_mod_cast card_nonBlueCherryEdgeSet_ge hP piR hB' piB
          have h4 : (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤ ε ^ 4 * (n : ℝ) ^ 2 / 15 := by
            rw [div_le_div_iff₀ hlog_pos (by norm_num)]
            have hmul := (div_le_iff₀ (pow_pos hε0 4)).mp hlog_n
            nlinarith [sq_nonneg (n : ℝ)]
          dsimp [γ]
          linarith
        have hΓ_deg : (let _ := Classical.decRel Γ.Adj;
            (Γ.maxDegree : ℝ) ≤ 4 * (n : ℝ) ^ 2 / (mParam n : ℝ) ^ 2) :=
          maxDegree_cherryEdgeGraph_nonBlueCherry_le hP piR hB' piB hfibR
        have hsub :
            {r : SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) |
              (r.1, r.2, hStarB, thinB, piR, piB) ∈
                goodAndPairingEvent n ε P ∩ {ω | R_pi ω.piR ω.piB}} ⊆
            {KT | (let _ := Classical.decRel KT.1.Adj;
                ∀ u v, KT.1.Adj u v →
                  ((Finset.univ.filter fun w ↦ KT.1.Adj u w ∧ KT.1.Adj v w).card : ℝ) ≤
                    20 * Real.log (mParam n : ℝ)) ∧
              ¬ ∃ e f, Γ.Adj e f ∧ e.1 ∈ (deleteTriangleEdges (KT.1 ⊓ KT.2)).edgeSet ∧
                f.1 ∈ (deleteTriangleEdges (KT.1 ⊓ KT.2)).edgeSet} := by
          intro r hr
          let ω : Sample n := (r.1, r.2, hStarB, thinB, piR, piB)
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hTR⟩, _⟩, _⟩, hconn⟩, _⟩ := hr
          refine ⟨?_, ?_⟩
          · have hωStarR : ω.hStarR = r.1 := Sample.hStarR_def ω
            have hTR' := (mem_eventTR (ω := ω)).mp hTR
            simpa only [hωStarR] using hTR'
          · intro hex
            have hωg : ω.gGraph =
                counterexampleGraph (deleteTriangleEdges (r.1 ⊓ r.2)) hB' piR piB := by
              rw [Sample.gGraph_def, Sample.hRPrime_def, Sample.hR_def, Sample.hStarR_def,
                Sample.thinR_def, Sample.hBPrime_def, Sample.hB_def, Sample.hStarB_def,
                Sample.thinB_def, Sample.piR_def, Sample.piB_def]
            have hconn' : IsOddConnectedPairing
                (counterexampleGraph (deleteTriangleEdges (r.1 ⊓ r.2)) hB' piR piB) P :=
              hωg ▸ hconn
            exact not_isOddConnectedPairing_of_exists_adj_cherryEdgeGraph hex hconn'
        exact (measureReal_mono hsub).trans (hsurv Γ hΓ_edges hΓ_deg)
      · have hemp :
            {r : SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) |
              (r.1, r.2, hStarB, thinB, piR, piB) ∈
                goodAndPairingEvent n ε P ∩ {ω | R_pi ω.piR ω.piB}} = ∅ := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨⟨⟨⟨⟨⟨⟨hFR, hFB⟩, _⟩, hDB⟩, _⟩, _⟩, _⟩, _⟩, _⟩
          let ω : Sample n := (r.1, r.2, hStarB, thinB, piR, piB)
          have hFR' : ∀ x : Fin (mParam n),
              ((Finset.univ.filter fun u : Fin n ↦ piR u = x).card : ℝ) ≤
                2 * (n : ℝ) / (mParam n : ℝ) := by
            simpa only [Sample.piR_def] using (mem_eventFR (ω := ω)).mp hFR
          have hFB' : ∀ x : Fin (mParam n),
              ((Finset.univ.filter fun u : Fin n ↦ piB u = x).card : ℝ) ≤
                2 * (n : ℝ) / (mParam n : ℝ) := by
            simpa only [Sample.piB_def] using (mem_eventFB (ω := ω)).mp hFB
          have hωB : ω.hB = hB := by
            rw [Sample.hB_def, Sample.hStarB_def, Sample.thinB_def]
          have hDB' : (hB.maxDegree : ℝ) ≤ 2 * pParam n * (mParam n : ℝ) := by
            have h := (mem_eventDB (ω := ω)).mp hDB
            simpa only [hωB] using h
          exact hgood_rest ⟨hFR', hFB', hDB'⟩
        rw [hemp, measureReal_empty]
        exact hc_nonneg
    · simp only [hR, ↓reduceIte]
      have hemp :
          {r : SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) |
            (r.1, r.2, hStarB, thinB, piR, piB) ∈
              goodAndPairingEvent n ε P ∩ {ω | R_pi ω.piR ω.piB}} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hmem⟩
        have hmem' : R_pi piR piB := by
          simpa only [Set.mem_ofPred_eq, Sample.piR_def, Sample.piB_def] using hmem
        exact hR hmem'
      rw [hemp, measureReal_empty]
  let A₁ : Set (Sample n) :=
    goodAndPairingEvent n ε P ∩ {ω | IsRespectful ω.piR P ε}
  let A₂ : Set (Sample n) :=
    goodAndPairingEvent n ε P ∩ {ω | ¬ IsRespectful ω.piR P ε ∧ IsRespectful ω.piB P ε}
  have hA₁ : (sampleMeasure n).real A₁ ≤
      (n : ℝ) ^ (-(2 * (n : ℝ))) * (sampleMeasure n).real {ω | IsRespectful ω.piR P ε} :=
    hred_bound (fun πR _ ↦ IsRespectful πR P ε) (fun _ _ h ↦ h)
  have hA₂ : (sampleMeasure n).real A₂ ≤
      (n : ℝ) ^ (-(2 * (n : ℝ))) *
        (sampleMeasure n).real {ω | ¬ IsRespectful ω.piR P ε ∧ IsRespectful ω.piB P ε} := by
    have hpreR₂ : Sample.swapRB ⁻¹' {ω : Sample n |
          ¬ IsRespectful ω.piR P ε ∧ IsRespectful ω.piB P ε} =
        {ω : Sample n | IsRespectful ω.piR P ε ∧ ¬ IsRespectful ω.piB P ε} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sample.swapRB_piR, Sample.swapRB_piB]
      tauto
    have hpreA₂ : Sample.swapRB ⁻¹' A₂ =
        goodAndPairingEvent n ε P ∩ {ω | IsRespectful ω.piR P ε ∧ ¬ IsRespectful ω.piB P ε} := by
      dsimp only [A₂]
      rw [Set.preimage_inter, swapRB_preimage_goodAndPairingEvent, hpreR₂]
    rw [← (measurePreserving_swapRB hn3).measureReal_preimage
        (Set.toFinite A₂ |>.measurableSet.nullMeasurableSet), hpreA₂]
    refine (hred_bound (fun πR πB ↦ IsRespectful πR P ε ∧ ¬ IsRespectful πB P ε)
      (fun _ _ h ↦ h.1)).trans_eq ?_
    rw [← hpreR₂, (measurePreserving_swapRB hn3).measureReal_preimage
      (Set.toFinite _ |>.measurableSet.nullMeasurableSet)]
  have hsub_union : goodAndPairingEvent n ε P ⊆ A₁ ∪ A₂ := by
    intro ω hω
    have hE : IsRespectful ω.piR P ε ∨ IsRespectful ω.piB P ε :=
      (mem_eventE.mp hω.1.2) P hP
    by_cases hR : IsRespectful ω.piR P ε
    · exact Or.inl ⟨hω, hR⟩
    · exact Or.inr ⟨hω, hR, hE.resolve_left hR⟩
  have hdisj : Disjoint
      {ω : Sample n | IsRespectful ω.piR P ε}
      {ω : Sample n | ¬ IsRespectful ω.piR P ε ∧ IsRespectful ω.piB P ε} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1
  have hle_one :
      (sampleMeasure n).real ({ω | IsRespectful ω.piR P ε} ∪
        {ω | ¬ IsRespectful ω.piR P ε ∧ IsRespectful ω.piB P ε}) ≤ 1 := by
    refine (measureReal_mono (Set.subset_univ _)).trans_eq ?_
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  calc (sampleMeasure n).real (goodAndPairingEvent n ε P)
      ≤ (sampleMeasure n).real (A₁ ∪ A₂) := measureReal_mono hsub_union
    _ ≤ (sampleMeasure n).real A₁ + (sampleMeasure n).real A₂ := measureReal_union_le A₁ A₂
    _ ≤ (n : ℝ) ^ (-(2 * (n : ℝ))) * (sampleMeasure n).real {ω | IsRespectful ω.piR P ε} +
          (n : ℝ) ^ (-(2 * (n : ℝ))) *
            (sampleMeasure n).real {ω | ¬ IsRespectful ω.piR P ε ∧ IsRespectful ω.piB P ε} :=
        add_le_add hA₁ hA₂
    _ = (n : ℝ) ^ (-(2 * (n : ℝ))) *
          ((sampleMeasure n).real {ω | IsRespectful ω.piR P ε} +
            (sampleMeasure n).real {ω | ¬ IsRespectful ω.piR P ε ∧ IsRespectful ω.piB P ε}) := by
        ring
    _ = (n : ℝ) ^ (-(2 * (n : ℝ))) *
          (sampleMeasure n).real ({ω | IsRespectful ω.piR P ε} ∪
            {ω | ¬ IsRespectful ω.piR P ε ∧ IsRespectful ω.piB P ε}) := by
        rw [measureReal_union hdisj (Set.toFinite _).measurableSet]
    _ ≤ (n : ℝ) ^ (-(2 * (n : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hle_one hc_nonneg
    _ = (n : ℝ) ^ (-(2 * (n : ℝ))) := mul_one _

/-- With high probability as `n → ∞`, the random graph `ω.gGraph` contains no odd connected
pairing of size `⌈ε * n⌉₊` (for `0 < ε < 1/10`). -/
private lemma tendsto_measureReal_hasOddConnectedPairing_small {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    Tendsto
      (fun n : ℕ ↦
        (sampleMeasure n).real {ω | HasOddConnectedPairing ω.gGraph (Nat.ceil (ε * (n : ℝ)))})
      atTop (nhds 0) := by
  classical
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsum_tendsto :
      Tendsto (fun n : ℕ ↦
        (sampleMeasure n).real (eventFR n)ᶜ + (sampleMeasure n).real (eventFB n)ᶜ +
          (sampleMeasure n).real (eventDR n)ᶜ + (sampleMeasure n).real (eventDB n)ᶜ +
          (sampleMeasure n).real (eventTR n)ᶜ + (sampleMeasure n).real (eventTB n)ᶜ +
          (sampleMeasure n).real (eventE n ε)ᶜ + (n : ℝ)⁻¹) atTop (nhds 0) := by
    have h := ((((((tendsto_measureReal_compl_eventFR.add tendsto_measureReal_compl_eventFB).add
      tendsto_measureReal_compl_eventDR).add tendsto_measureReal_compl_eventDB).add
      tendsto_measureReal_compl_eventTR).add tendsto_measureReal_compl_eventTB).add
      (tendsto_measureReal_compl_eventE hε0 hε1)).add hinv
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 3, measureReal_good_and_pairing_le hε0] with n hn3 hpair
  have : IsProbabilityMeasure (sampleMeasure n) := isProbabilityMeasure_sampleMeasure hn3
  let s := Nat.ceil (ε * (n : ℝ))
  let badEvents : Set (Sample n) :=
    (eventFR n)ᶜ ∪ (eventFB n)ᶜ ∪ (eventDR n)ᶜ ∪ (eventDB n)ᶜ ∪
      (eventTR n)ᶜ ∪ (eventTB n)ᶜ ∪ (eventE n ε)ᶜ
  let pairUnion : Set (Sample n) :=
    ⋃ P : {P : Finset (Fin n × Fin n) // IsPairing P s}, goodAndPairingEvent n ε P.1
  have hsub : {ω : Sample n | HasOddConnectedPairing ω.gGraph s} ⊆ badEvents ∪ pairUnion := by
    intro ω hω
    by_cases hgood : ω ∈ eventFR n ∧ ω ∈ eventFB n ∧ ω ∈ eventDR n ∧ ω ∈ eventDB n ∧
        ω ∈ eventTR n ∧ ω ∈ eventTB n ∧ ω ∈ eventE n ε
    · right
      obtain ⟨P, hP, hconn⟩ := (hasOddConnectedPairing_iff ω.gGraph s).mp hω
      refine Set.mem_iUnion.mpr ⟨⟨P, hP⟩, ?_⟩
      exact ⟨⟨⟨⟨⟨⟨⟨hgood.1, hgood.2.1⟩, hgood.2.2.1⟩, hgood.2.2.2.1⟩,
        hgood.2.2.2.2.1⟩, hgood.2.2.2.2.2.1⟩, hgood.2.2.2.2.2.2⟩, hconn⟩
    · left
      simp only [badEvents, Set.mem_union, Set.mem_compl_iff]
      tauto
  have hbad_le : (sampleMeasure n).real badEvents ≤
      (sampleMeasure n).real (eventFR n)ᶜ + (sampleMeasure n).real (eventFB n)ᶜ +
        (sampleMeasure n).real (eventDR n)ᶜ + (sampleMeasure n).real (eventDB n)ᶜ +
        (sampleMeasure n).real (eventTR n)ᶜ + (sampleMeasure n).real (eventTB n)ᶜ +
        (sampleMeasure n).real (eventE n ε)ᶜ := by
    dsimp only [badEvents]
    calc (sampleMeasure n).real
            ((eventFR n)ᶜ ∪ (eventFB n)ᶜ ∪ (eventDR n)ᶜ ∪ (eventDB n)ᶜ ∪
              (eventTR n)ᶜ ∪ (eventTB n)ᶜ ∪ (eventE n ε)ᶜ)
        ≤ (sampleMeasure n).real
            ((eventFR n)ᶜ ∪ (eventFB n)ᶜ ∪ (eventDR n)ᶜ ∪ (eventDB n)ᶜ ∪
              (eventTR n)ᶜ ∪ (eventTB n)ᶜ) + (sampleMeasure n).real (eventE n ε)ᶜ :=
          measureReal_union_le _ _
      _ ≤ (sampleMeasure n).real
            ((eventFR n)ᶜ ∪ (eventFB n)ᶜ ∪ (eventDR n)ᶜ ∪ (eventDB n)ᶜ ∪ (eventTR n)ᶜ) +
            (sampleMeasure n).real (eventTB n)ᶜ + (sampleMeasure n).real (eventE n ε)ᶜ := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ (sampleMeasure n).real
            ((eventFR n)ᶜ ∪ (eventFB n)ᶜ ∪ (eventDR n)ᶜ ∪ (eventDB n)ᶜ) +
            (sampleMeasure n).real (eventTR n)ᶜ + (sampleMeasure n).real (eventTB n)ᶜ +
            (sampleMeasure n).real (eventE n ε)ᶜ := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ (sampleMeasure n).real ((eventFR n)ᶜ ∪ (eventFB n)ᶜ ∪ (eventDR n)ᶜ) +
            (sampleMeasure n).real (eventDB n)ᶜ + (sampleMeasure n).real (eventTR n)ᶜ +
            (sampleMeasure n).real (eventTB n)ᶜ + (sampleMeasure n).real (eventE n ε)ᶜ := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ (sampleMeasure n).real ((eventFR n)ᶜ ∪ (eventFB n)ᶜ) +
            (sampleMeasure n).real (eventDR n)ᶜ + (sampleMeasure n).real (eventDB n)ᶜ +
            (sampleMeasure n).real (eventTR n)ᶜ + (sampleMeasure n).real (eventTB n)ᶜ +
            (sampleMeasure n).real (eventE n ε)ᶜ := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ _ := by
          gcongr; exact measureReal_union_le _ _
  have hpair_le : (sampleMeasure n).real pairUnion ≤ (n : ℝ)⁻¹ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hfin : (sampleMeasure n).real pairUnion ≤
        ∑ P : {P : Finset (Fin n × Fin n) // IsPairing P s},
          (sampleMeasure n).real (goodAndPairingEvent n ε P.1) := by
      have hbi : pairUnion =
          ⋃ P ∈ (Finset.univ : Finset {P : Finset (Fin n × Fin n) // IsPairing P s}),
            goodAndPairingEvent n ε P.1 := by
        simp [pairUnion]
      rw [hbi]
      exact measureReal_biUnion_finset_le _ _
    have hcard_le : (Fintype.card {P : Finset (Fin n × Fin n) // IsPairing P s} : ℝ) ≤
        (n : ℝ) ^ n := by
      have h := card_pairings_le_pow n s
      rw [Nat.card_eq_fintype_card] at h
      exact_mod_cast h
    calc (sampleMeasure n).real pairUnion
        ≤ ∑ P : {P : Finset (Fin n × Fin n) // IsPairing P s},
            (sampleMeasure n).real (goodAndPairingEvent n ε P.1) := hfin
      _ ≤ ∑ _P : {P : Finset (Fin n × Fin n) // IsPairing P s},
            (n : ℝ) ^ (-(2 * (n : ℝ))) := Finset.sum_le_sum fun P _ ↦ hpair P.1 P.2
      _ = (Fintype.card {P : Finset (Fin n × Fin n) // IsPairing P s} : ℝ) *
            (n : ℝ) ^ (-(2 * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ n * (n : ℝ) ^ (-(2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-(2 * (n : ℝ))) := by rw [Real.rpow_natCast]
      _ = (n : ℝ) ^ (-(n : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1r (by linarith)
      _ = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)
  exact ((measureReal_mono hsub).trans (measureReal_union_le badEvents pairUnion)).trans
    (add_le_add hbad_le hpair_le)

/-- For any fixed `ε > 0`, with high probability as `n → ∞`, the random graph `ω.gGraph`
constructed in Section 3 has no odd connected pairing of size `⌈ε * n⌉₊`. -/
theorem tendsto_measureReal_hasOddConnectedPairing {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦
        (sampleMeasure n).real {ω | HasOddConnectedPairing ω.gGraph (Nat.ceil (ε * (n : ℝ)))})
      atTop (nhds 0) := by
  let ε' : ℝ := min ε (1 / 20)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 / 10 := (min_le_right ε (1 / 20)).trans_lt (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measureReal_hasOddConnectedPairing_small hε'0 hε'1)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have : IsProbabilityMeasure (sampleMeasure n) := isProbabilityMeasure_sampleMeasure hn3
  refine measureReal_mono fun ω hω ↦ ?_
  have hle : Nat.ceil (ε' * (n : ℝ)) ≤ Nat.ceil (ε * (n : ℝ)) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  exact hω.anti_le hle

/-- **Theorem `thm:odd pairing` (`main.tex` L280–282)**: for every fixed `ε > 0` and all
sufficiently large `n`, there exists an `n`-vertex graph `G` with `α(G) ≤ 2` containing no odd
connected pairing of size at least `ε * n`. -/
theorem exists_graph_indepNum_le_two_not_hasOddConnectedPairing {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n),
        G.indepNum ≤ 2 ∧
          ∀ s : ℕ, ε * (n : ℝ) ≤ (s : ℝ) → ¬ HasOddConnectedPairing G s := by
  have hlt1 : ∀ᶠ n : ℕ in atTop,
      (sampleMeasure n).real {ω | HasOddConnectedPairing ω.gGraph (Nat.ceil (ε * (n : ℝ)))} < 1 :=
    (tendsto_measureReal_hasOddConnectedPairing hε).eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 3, hlt1] with n hn3 hprob
  have : IsProbabilityMeasure (sampleMeasure n) := isProbabilityMeasure_sampleMeasure hn3
  have hex : ∃ ω : Sample n, ¬ HasOddConnectedPairing ω.gGraph (Nat.ceil (ε * (n : ℝ))) := by
    by_contra hAll
    push Not at hAll
    have huniv : {ω : Sample n | HasOddConnectedPairing ω.gGraph (Nat.ceil (ε * (n : ℝ)))} =
        Set.univ := Set.eq_univ_iff_forall.mpr hAll
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one] at hprob
    exact lt_irrefl 1 hprob
  obtain ⟨ω, hω⟩ := hex
  refine ⟨ω.gGraph, ω.indepNum_gGraph_le_two, fun s hs hconn ↦ hω ?_⟩
  exact hconn.anti_le (Nat.ceil_le.mpr hs)

end OddPairingProof

/-! ### 2. Main Theorems (`thm:main alpha=2`, `thm:main`, Disproof of `conj:odd hadwiger`) -/

section MainTheorems

/-- **Theorem `thm:main alpha=2` (`main.tex` L208–210)**: for every fixed `η > 0` and all
sufficiently large `n`, there exists an `n`-vertex graph `G` with `α(G) ≤ 2` which does not have
`K_t` as an odd minor for any `t ≥ (1 / 3 + η) * n`. -/
theorem exists_graph_indepNum_le_two_not_hasOddCliqueMinor {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n),
        G.indepNum ≤ 2 ∧
          ∀ t : ℕ, (1 / 3 + η) * (n : ℝ) ≤ (t : ℝ) → ¬ G.HasOddCliqueMinor t := by
  have hε : 0 < η / 2 := half_pos hη
  filter_upwards [eventually_ge_atTop 2,
    exists_graph_indepNum_le_two_not_hasOddConnectedPairing hε] with n hn2 ⟨G, hα, hno⟩
  refine ⟨G, hα, fun t ht ↦ ?_⟩
  have hn2' : 2 ≤ Fintype.card (Fin n) := by simpa using hn2
  have ht' : (1 / 3 + η) * (Fintype.card (Fin n) : ℝ) ≤ (t : ℝ) := by simpa using ht
  have hno' : ¬ HasOddConnectedPairing G (Nat.ceil (η * (Fintype.card (Fin n) : ℝ) / 2)) := by
    rw [Fintype.card_fin]
    exact hno _ (by
      have hceil : η * (n : ℝ) / 2 ≤ (Nat.ceil (η * (n : ℝ) / 2) : ℝ) := Nat.le_ceil _
      linarith)
  exact not_hasOddCliqueMinor_of_not_hasOddConnectedPairing hn2' hη ht' hno'

/-- **Theorem `thm:main`, first part (`main.tex` L200–202)**: for every fixed `δ > 0` and all
sufficiently large `t`, there exists a finite graph `G` with `χ(G) ≥ (3 / 2 - δ) * t` (finite
chromatic number `G.chromaticNumber.toNat ≥ (3 / 2 - δ) * t`) which does not have `K_t` as an odd
minor. -/
theorem exists_graph_chromaticNumber_ge_not_hasOddCliqueMinor {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in atTop,
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        (3 / 2 - δ) * (t : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) ∧ ¬ G.HasOddCliqueMinor t := by
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  let η : ℝ := δ' / 5
  have hη0 : 0 < η := by dsimp [η]; positivity
  obtain ⟨htend, hbounds⟩ := eventually_ceil_three_sub_ten_eta_bounds hδ'0 hδ'1
  have halpha := htend.eventually (exists_graph_indepNum_le_two_not_hasOddCliqueMinor hη0)
  filter_upwards [hbounds, halpha] with t ⟨_, htn⟩ ⟨G, hα, hno⟩
  refine ⟨Nat.ceil ((3 - 10 * η) * (t : ℝ)), G, ?_, hno t htn⟩
  have hchi' : (3 / 2 - δ') * (t : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
    refine chi_ge_of_indepNum_le_two hα ?_
    rw [Fintype.card_fin]
    have hceil : (3 - 10 * η) * (t : ℝ) ≤ (Nat.ceil ((3 - 10 * η) * (t : ℝ)) : ℝ) := Nat.le_ceil _
    have heq : (3 - 2 * δ') * (t : ℝ) = (3 - 10 * η) * (t : ℝ) := by dsimp [η]; ring
    linarith
  have hle : (3 / 2 - δ) * (t : ℝ) ≤ (3 / 2 - δ') * (t : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left δ (1 / 2)]) (Nat.cast_nonneg t)
  exact hle.trans hchi'

/-- **Theorem `thm:main`, "in particular" clause (`main.tex` L201–202)**: for every sufficiently
large `t`, there exists a finite graph `G` with `χ(G) ≥ t` which does not have `K_t` as an odd
minor. -/
theorem exists_counterexample_oddHadwiger :
    ∀ᶠ t : ℕ in atTop,
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        (t : ℕ∞) ≤ G.chromaticNumber ∧ ¬ G.HasOddCliqueMinor t := by
  filter_upwards [exists_graph_chromaticNumber_ge_not_hasOddCliqueMinor (δ := 1 / 2) (by norm_num)]
    with t ⟨n, G, hchi, hno⟩
  refine ⟨n, G, ?_, hno⟩
  have hle_nat : t ≤ G.chromaticNumber.toNat := by
    have hr : (t : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by linarith
    exact_mod_cast hr
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n)
      (by simpa using G.colorable_of_fintype.chromaticNumber_le)
  calc (t : ℕ∞) ≤ (G.chromaticNumber.toNat : ℕ∞) := Nat.cast_le.mpr hle_nat
    _ = G.chromaticNumber := ENat.natCast_toNat hne_top

/-- **Disproof of the odd Hadwiger conjecture (`conj:odd hadwiger`, `main.tex` L188–191)**:
`SimpleGraph.OddHadwigerConjecture` is false. -/
theorem not_oddHadwigerConjecture : ¬ SimpleGraph.OddHadwigerConjecture := by
  intro hOHC
  obtain ⟨t, n, G, hchi, hno⟩ := exists_counterexample_oddHadwiger.exists
  exact hno (hOHC.hasOddCliqueMinor_of_le hchi)

end MainTheorems

end Papers.arxiv_2512_20392
