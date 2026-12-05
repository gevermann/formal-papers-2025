module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.BisectionStableSeparator
public import PaperLib.Combinatorics.SimpleGraph.KonigEgervary
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.ENatToNat

/-!
# Two-Step Bounded Hunting: Characterization, NP-Completeness, and Bounds (`arXiv:2502.15982`)

Formalizes the remainder of Section 5.1 of the paper:
- `two_mul_boundedHuntingNumber_two_eq` (Lemma 5.3: `2 * h(G, 2) = |V(G)| + BSS(G)`);
- `boundedHuntingFixedLanguage_two_isNPComplete` (Proposition 5.5), `bssLanguage_isNPComplete`
  (Lemma 5.4), and `exactVertexBisectionLanguage_isNPComplete` (Lemma 5.2);
- `boundedHuntingNumber_two_inequalities` (Proposition 5.6) with tightness witnesses `K_n` and
  `K_m ⊕g K_m`, and `IsBipartite.boundedHuntingNumber_two_eq` (Corollary 5.7 equality).
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

section TwoStepFormula

variable {V : Type*}

theorem boundedHuntingNumber_two_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    boundedHuntingNumber G.toDigraph 2 ≤ k ↔
      ∃ S : Set V, S.ncard ≤ k ∧ (G.toDigraph.outImage Sᶜ).ncard ≤ k := by
  rw [boundedHuntingNumber_le_iff G.toDigraph (by decide),
    isBoundedWinningStrategy_iff_last (by decide)]
  constructor
  · rintro ⟨W, hW, hR⟩
    have hsub : G.toDigraph.outImage (W 0)ᶜ ⊆ W 1 := fun y hy ↦ by
      by_contra hy1
      have hyR : y ∈ rabbitTerritory G.toDigraph Set.univ W 1 := by
        simpa [rabbitTerritory_succ, rabbitTerritory_zero] using ⟨hy, hy1⟩
      rw [hR] at hyR; exact hyR
    exact ⟨W 0, (hW 0 (by decide)).2,
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hW 1 (by decide)).2⟩
  · rintro ⟨S, hS, hOut⟩
    refine ⟨fun t ↦ if t = 0 then S else if t = 1 then G.toDigraph.outImage Sᶜ else ∅, ?_, ?_⟩
    · intro t ht; rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · exact ⟨Set.toFinite _, hS⟩
      · exact ⟨Set.toFinite _, hOut⟩
    · ext y; simp [rabbitTerritory_succ, rabbitTerritory_zero]

/-- Two-step hunting formula: `h(G, 2) = min_{S ⊆ V} max(|S|, |N(V \ S)|)`. -/
theorem boundedHuntingNumber_two_eq_sInf [Finite V] (G : SimpleGraph V) :
    boundedHuntingNumber G.toDigraph 2 =
      sInf (Set.range fun S : Set V ↦ max S.ncard (G.toDigraph.outImage Sᶜ).ncard) := by
  let vals := Set.range fun S : Set V ↦ max S.ncard (G.toDigraph.outImage Sᶜ).ncard
  have hne : vals.Nonempty := ⟨_, ⟨∅, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := Nat.sInf_mem hne
    rw [boundedHuntingNumber_two_le_iff]
    exact ⟨S, le_trans (le_max_left _ _) hS.le, le_trans (le_max_right _ _) hS.le⟩
  · obtain ⟨S, hS1, hS2⟩ := (boundedHuntingNumber_two_le_iff G _).mp le_rfl
    exact (Nat.sInf_le (s := vals) ⟨S, rfl⟩).trans (max_le hS1 hS2)

theorem exists_boundedHuntingNumber_two_eq_set [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, max S.ncard (G.toDigraph.outImage Sᶜ).ncard =
      boundedHuntingNumber G.toDigraph 2 := by
  have hne : (Set.range fun S : Set V ↦ max S.ncard (G.toDigraph.outImage Sᶜ).ncard).Nonempty :=
    ⟨_, ⟨∅, rfl⟩⟩
  obtain ⟨S, hS⟩ := Nat.sInf_mem hne
  exact ⟨S, hS.trans (boundedHuntingNumber_two_eq_sInf G).symm⟩

/-- **Lemma 5.3**: `2 * h(G, 2) = |V(G)| + BSS(G)` for every finite simple graph `G`. -/
theorem two_mul_boundedHuntingNumber_two_eq [Finite V] (G : SimpleGraph V) :
    (2 : ℤ) * boundedHuntingNumber G.toDigraph 2 =
      Nat.card V + bisectionStableSeparatorNum G := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, B, C, D, hsep, hCD⟩ := exists_isBisectionStableSeparator_eq G
    have hsum := hsep.ncard_sum_eq
    rcases (isBisectionStableSeparator_iff_outImage.mp hsep) with
      ⟨h1, h2, h3, h4, h5, h6, hU, hAB, hnA, hnB, hnD⟩
    have hcompl : (A ∪ C)ᶜ = B ∪ D := by
      ext x; rcases Set.eq_univ_iff_forall.mp hU x with ((h | h) | h) | h <;>
        simp only [Set.mem_compl_iff, Set.mem_union]
      · exact iff_of_false (fun q ↦ q (Or.inl h)) (fun q ↦ q.elim
          (fun hb ↦ Set.disjoint_left.mp h1 h hb) (fun hd ↦ Set.disjoint_left.mp h3 h hd))
      · exact iff_of_true (fun q ↦ q.elim
          (fun ha ↦ Set.disjoint_left.mp h1 ha h) (fun hc ↦ Set.disjoint_left.mp h4 h hc))
          (Or.inl h)
      · exact iff_of_false (fun q ↦ q (Or.inr h)) (fun q ↦ q.elim
          (fun hb ↦ Set.disjoint_left.mp h4 hb h) (fun hd ↦ Set.disjoint_left.mp h6 h hd))
      · exact iff_of_true (fun q ↦ q.elim
          (fun ha ↦ Set.disjoint_left.mp h3 ha h) (fun hc ↦ Set.disjoint_left.mp h6 hc h))
          (Or.inr h)
    have hout : G.toDigraph.outImage (A ∪ C)ᶜ ⊆ B ∪ C := by
      rw [hcompl, Digraph.outImage_union]
      exact Set.union_subset hnB (hnD.trans Set.subset_union_right)
    have hc1 : (A ∪ C).ncard = A.ncard + C.ncard := Set.ncard_union_eq h2
    have hc2 : (B ∪ C).ncard = B.ncard + C.ncard := Set.ncard_union_eq h4
    have hle : boundedHuntingNumber G.toDigraph 2 ≤ A.ncard + C.ncard := by
      rw [boundedHuntingNumber_two_le_iff]
      refine ⟨A ∪ C, by omega, (Set.ncard_le_ncard hout (Set.toFinite _)).trans (by omega)⟩
    omega
  · let k := boundedHuntingNumber G.toDigraph 2
    have hk_le_card : k ≤ Nat.card V := by
      rw [boundedHuntingNumber_two_le_iff]; exact ⟨Set.univ, by simp, by simp⟩
    obtain ⟨S, hS, hOut⟩ := (boundedHuntingNumber_two_le_iff G k).mp le_rfl
    let _ := Fintype.ofFinite V
    have hSfin : (Set.toFinite S).toFinset.card ≤ k := by
      simpa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset] using hS
    have hW2fin : (Set.toFinite (G.toDigraph.outImage Sᶜ)).toFinset.card ≤ k := by
      simpa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset] using hOut
    obtain ⟨F1, hSF1, hF1card⟩ := Finset.exists_superset_card_eq hSfin
      (by simpa [Nat.card_eq_fintype_card] using hk_le_card)
    obtain ⟨F2, hWF2, hF2card⟩ := Finset.exists_superset_card_eq hW2fin
      (by simpa [Nat.card_eq_fintype_card] using hk_le_card)
    let W₁ : Set V := (F1 : Set V); let W₂ : Set V := (F2 : Set V)
    have hSW1 : S ⊆ W₁ := by simpa [W₁, Set.Finite.coe_toFinset] using Finset.coe_subset.mpr hSF1
    have hWW2 : G.toDigraph.outImage Sᶜ ⊆ W₂ := by
      simpa [W₂, Set.Finite.coe_toFinset] using Finset.coe_subset.mpr hWF2
    have hW1_out : G.toDigraph.outImage W₁ᶜ ⊆ W₂ :=
      (Digraph.outImage_mono G.toDigraph (Set.compl_subset_compl.mpr hSW1)).trans hWW2
    let A := W₁ \ W₂; let B := W₂ \ W₁; let C := W₁ ∩ W₂; let D := (W₁ ∪ W₂)ᶜ
    have hAC_disj : Disjoint A C := Set.disjoint_left.mpr fun _ hA hC ↦ hA.2 hC.2
    have hBC_disj : Disjoint B C := Set.disjoint_left.mpr fun _ hB hC ↦ hB.2 hC.1
    have hAC_card : A.ncard + C.ncard = k := by
      rw [← Set.ncard_union_eq hAC_disj,
        show A ∪ C = W₁ by ext x; simp only [A, C, Set.mem_union, Set.mem_sdiff,
          Set.mem_inter_iff]; tauto,
        Set.ncard_coe_finset, hF1card]
    have hBC_card : B.ncard + C.ncard = k := by
      rw [← Set.ncard_union_eq hBC_disj,
        show B ∪ C = W₂ by ext x; simp only [B, C, Set.mem_union, Set.mem_sdiff,
          Set.mem_inter_iff]; tauto,
        Set.ncard_coe_finset, hF2card]
    have hnoedge : ∀ ⦃u : V⦄, u ∈ B ∪ D → ∀ ⦃v : V⦄, v ∈ A ∪ D → ¬ G.Adj u v :=
      fun u hu v hv h ↦ by
        have hvW2 := hW1_out ⟨u, hu.elim (fun q ↦ q.2) (fun q h1 ↦ q (Or.inl h1)),
          (SimpleGraph.toDigraph_adj G u v).mpr h⟩
        exact hv.elim (fun q ↦ q.2 hvW2) (fun q ↦ q (Or.inr hvW2))
    have hsep : IsBisectionStableSeparator G A B C D := by
      refine isBisectionStableSeparator_iff.mpr
        ⟨Set.disjoint_left.mpr fun _ hA hB ↦ hB.2 hA.1, hAC_disj,
        Set.disjoint_left.mpr fun _ hA hD ↦ hD (Or.inl hA.1), hBC_disj,
        Set.disjoint_left.mpr fun _ hB hD ↦ hD (Or.inr hB.1),
        Set.disjoint_left.mpr fun _ hC hD ↦ hD (Or.inl hC.1), ?_, by omega,
        fun _ hu _ hv h ↦ hnoedge (Or.inl hv) (Or.inl hu) h.symm,
        fun _ hu _ hv h ↦ hnoedge (Or.inr hv) (Or.inl hu) h.symm,
        fun _ hu _ hv h ↦ hnoedge (Or.inl hu) (Or.inr hv) h,
        fun _ hu _ hv h ↦ hnoedge (Or.inr hu) (Or.inr hv) h⟩
      ext x; simp only [A, B, C, D, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
    have hsum := hsep.ncard_sum_eq; have hle := hsep.bisectionStableSeparatorNum_le; omega

end TwoStepFormula

section BoundedHuntingTwoNPComplete

/-- Karp reduction from `bssLanguage` to `boundedHuntingFixedLanguage 2` using
`2 * h(G, 2) = n + BSS(G)`. -/
def bssToBoundedHuntingTwo (I : BSSInstance) : SimpleHuntingInstance :=
  if 0 ≤ (I.1.1 : ℤ) + I.2 then (I.1, ((I.1.1 : ℤ) + I.2).toNat / 2) else (⟨2, ⊤⟩, 0)

theorem bssToBoundedHuntingTwo_mem_iff (I : BSSInstance) :
    bssToBoundedHuntingTwo I ∈ boundedHuntingFixedLanguage 2 ↔ I ∈ bssLanguage := by
  rcases I with ⟨⟨n, G⟩, k⟩
  have htwo := two_mul_boundedHuntingNumber_two_eq G; rw [Nat.card_fin] at htwo
  rw [mem_boundedHuntingFixedLanguage_iff, mem_bssLanguage_iff]
  by_cases h0 : 0 ≤ (n : ℤ) + k
  · have hval : bssToBoundedHuntingTwo (⟨n, G⟩, k) = (⟨n, G⟩, ((n : ℤ) + k).toNat / 2) :=
      ite_eq_left_iff.mpr fun h ↦ (h h0).elim
    rw [hval]; simp only [Nat.one_le_ofNat, true_and]; omega
  · have hval : bssToBoundedHuntingTwo (⟨n, G⟩, k) = (⟨2, ⊤⟩, 0) :=
      ite_eq_right_iff.mpr fun h ↦ (h0 h).elim
    rw [hval]; simp only [Nat.one_le_ofNat, true_and]
    have h1 := huntingNumber_completeGraph (n := 2) (by decide)
    have h2 := huntingNumber_le_boundedHuntingNumber (⊤ : SimpleGraph (Fin 2)).toDigraph
      (l := 2) (by decide)
    exact iff_of_false (by omega) (by omega)

theorem computableInPolyTime_bssToBoundedHuntingTwo :
    ComputableInPolyTime encodeBSS encodeSimpleHunting bssToBoundedHuntingTwo := by
  have hG : ComputableInPolyTime encodeBSS SimpleGraph.encodeFinGraph Prod.fst :=
    polyTime_comp_encode encodeBSS_def pfst
  have hn : ComputableInPolyTime encodeBSS unaryUnit (fun I : BSSInstance ↦ I.1.1) :=
    ((hG.comp (computableInPolyTime_length _)).comp computableInPolyTime_isqrt_unary).of_eq
      fun I ↦ by dsimp; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hsign : ComputableInPolyTime encodeBSS encodeBool
      (fun I : BSSInstance ↦ decide (0 ≤ I.2)) :=
    polyTime_comp_encode encodeBSS_def
      (psnd.comp (polyTime_comp_encode encodeIntUnary_def
        (pfst (ea := encodeBool) (eb := unaryUnit))))
  have habs : ComputableInPolyTime encodeBSS unaryUnit (fun I : BSSInstance ↦ I.2.natAbs) :=
    polyTime_comp_encode encodeBSS_def
      (psnd.comp (polyTime_comp_encode encodeIntUnary_def
        (psnd (ea := encodeBool) (eb := unaryUnit))))
  have hmain := (hsign.or (ple habs hn)).ite
    (hG.prodMk (pdiv (hsign.ite (padd hn habs) (psub hn habs)) (pconst 2))) (pconst (⟨2, ⊤⟩, 0))
  refine (polyTime_reencode_out hmain fun I ↦ by rw [encodeSimpleHunting_def]).of_eq
    fun I ↦ ?_
  dsimp only [bssToBoundedHuntingTwo]
  by_cases hsign_k : 0 ≤ I.2
  · have hsum_nn : 0 ≤ (I.1.1 : ℤ) + I.2 := by omega
    have hnat : ((I.1.1 : ℤ) + I.2).toNat = I.1.1 + I.2.natAbs := by omega
    simp [hsign_k, hsum_nn, hnat]
  · by_cases hle : I.2.natAbs ≤ I.1.1
    · have hsum_nn : 0 ≤ (I.1.1 : ℤ) + I.2 := by omega
      have hnat : ((I.1.1 : ℤ) + I.2).toNat = I.1.1 - I.2.natAbs := by omega
      simp [hsign_k, hle, hsum_nn, hnat]
    · have hsum_neg : ¬ 0 ≤ (I.1.1 : ℤ) + I.2 := by omega
      simp [hsign_k, hle, hsum_neg]

theorem polyTimeManyOneReducible_bss_boundedHuntingTwo :
    PolyTimeManyOneReducible encodeBSS encodeSimpleHunting
      bssLanguage (boundedHuntingFixedLanguage 2) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨bssToBoundedHuntingTwo, computableInPolyTime_bssToBoundedHuntingTwo,
      fun I ↦ (bssToBoundedHuntingTwo_mem_iff I).symm⟩

theorem boundedHuntingFixedLanguage_two_inNP :
    InNP encodeSimpleHunting (boundedHuntingFixedLanguage 2) := by
  let enc := encodeProdList encodeSimpleHunting (id : List Bool → List Bool)
  let encV := encodeProdList enc unaryUnit
  let encVU := encodeProdList encV unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hG : ComputableInPolyTime encodeSimpleHunting SimpleGraph.encodeFinGraph Prod.fst :=
    polyTime_comp_encode encodeSimpleHunting_def pfst
  have hk0 : ComputableInPolyTime encodeSimpleHunting unaryUnit Prod.snd :=
    polyTime_comp_encode encodeSimpleHunting_def psnd
  have hn0 : ComputableInPolyTime encodeSimpleHunting unaryUnit
      (fun I : SimpleHuntingInstance ↦ I.1.1) :=
    ((hG.comp (computableInPolyTime_length _)).comp computableInPolyTime_isqrt_unary).of_eq
      fun I ↦ by dsimp; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleHuntingInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp hG).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : SimpleHuntingInstance × List Bool ↦ p.1.1.1) := pfst.comp hn0
  have hk : ComputableInPolyTime enc unaryUnit
      (fun p : SimpleHuntingInstance × List Bool ↦ p.1.2) := pfst.comp hk0
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have hcntS := hn.count_lt (pgetD (pfst.comp hw) psnd)
  have hbitsU : ComputableInPolyTime encVU (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1) := (pfst.comp pfst).comp hbits
  have hnU : ComputableInPolyTime encVU unaryUnit
      (fun q : ((SimpleHuntingInstance × List Bool) × ℕ) × ℕ ↦ q.1.1.1.1.1) :=
    (pfst.comp pfst).comp hn
  have hwU : ComputableInPolyTime encVU (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp hw
  have hvU : ComputableInPolyTime encVU unaryUnit
      (fun q : ((SimpleHuntingInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hcntOut := hn.count_lt ((pfst.comp hn).exists_lt
    ((pgetD hwU psnd).not.and (pgetD hbitsU (padd (pmul psnd hnU) hvU))))
  refine inNP_iff.mpr ⟨Polynomial.X + Polynomial.C 1, _,
    (ple hcntS hk).and (ple hcntOut hk), fun I ↦ ?_⟩
  have hlen_enc : (encodeSimpleHunting I).length = I.1.1 * I.1.1 + I.2 := by
    rw [encodeSimpleHunting_def, length_encodeProdList, SimpleGraph.length_encodeFinGraph,
      length_unaryUnit]
  have hOut_cnt : ∀ (S : Set (Fin I.1.1)) (w : List Bool),
      (∀ u : Fin I.1.1, w.getD u.1 false = true ↔ u ∈ S) →
      ((List.range I.1.1).filter (fun v ↦ (List.range I.1.1).any fun u ↦
        !w.getD u false && (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false)).length =
      (I.1.2.toDigraph.outImage Sᶜ).ncard := fun S w hw ↦ by
    refine count_range_ncard I.1.1 _ (I.1.2.toDigraph.outImage Sᶜ) fun v ↦ ?_
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      Digraph.mem_outImage_iff, Set.mem_compl_iff, SimpleGraph.toDigraph_adj]
    constructor
    · rintro ⟨u, hu, huw, hadj⟩
      rw [encodeFinGraph_getD_entry I.1 ⟨u, hu⟩ v] at hadj
      let _ := Classical.decRel I.1.2.Adj
      exact ⟨⟨u, hu⟩, fun h ↦ Bool.noConfusion (((hw ⟨u, hu⟩).mpr h).symm.trans huw),
        of_decide_eq_true hadj⟩
    · rintro ⟨u, huS, hadj⟩
      refine ⟨u.1, u.2, Bool.eq_false_iff.mpr fun h ↦ huS ((hw u).mp h), ?_⟩
      rw [encodeFinGraph_getD_entry I.1 u v]; let _ := Classical.decRel I.1.2.Adj
      exact decide_eq_true hadj
  rw [mem_boundedHuntingFixedLanguage_iff]
  simp only [Nat.one_le_ofNat, true_and, boundedHuntingNumber_two_le_iff, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, hlen_enc, Bool.and_eq_true, decide_eq_true_eq,
    Function.comp_apply]
  constructor
  · rintro ⟨S, hS, hOut⟩; classical
    let w : List Bool := (List.finRange I.1.1).map fun u ↦ decide (u ∈ S)
    have hw : ∀ u : Fin I.1.1, w.getD u.1 false = true ↔ u ∈ S := fun u ↦ by simp [w, u.2]
    refine ⟨w,
      by simp only [w, List.length_map, List.length_finRange]
         rcases I.1.1 with _ | m <;> nlinarith,
      (count_range_ncard I.1.1 _ S hw).trans_le hS, (hOut_cnt S w hw).trans_le hOut⟩
  · rintro ⟨w, _, hS, hOut⟩
    let S : Set (Fin I.1.1) := {u | w.getD u.1 false = true}
    exact ⟨S, (count_range_ncard I.1.1 (fun u ↦ w.getD u false) S fun _ ↦ Iff.rfl) ▸ hS,
      (hOut_cnt S w fun _ ↦ Iff.rfl) ▸ hOut⟩

theorem bssLanguage_inNP : InNP encodeBSS bssLanguage :=
  InNP.of_manyOneReducible polyTimeManyOneReducible_bss_boundedHuntingTwo
    boundedHuntingFixedLanguage_two_inNP

/-- **Lemma 5.4**: `bssLanguage` is unconditionally NP-complete under `encodeBSS`. -/
theorem bssLanguage_isNPComplete : IsNPComplete encodeBSS bssLanguage :=
  isNPComplete_iff.mpr ⟨bssLanguage_inNP, bssLanguage_isNPHard⟩

theorem exactVertexBisectionLanguage_inNP :
    InNP encodeVertexBisection exactVertexBisectionLanguage :=
  InNP.of_manyOneReducible polyTimeManyOneReducible_evb_bss bssLanguage_inNP

/-- **Lemma 5.2 (NP-completeness)**: `exactVertexBisectionLanguage` is unconditionally
NP-complete under `encodeVertexBisection`. -/
theorem exactVertexBisectionLanguage_isNPComplete :
    IsNPComplete encodeVertexBisection exactVertexBisectionLanguage :=
  isNPComplete_iff.mpr ⟨exactVertexBisectionLanguage_inNP, exactVertexBisectionLanguage_isNPHard⟩

theorem boundedHuntingFixedLanguage_two_isNPHard :
    IsNPHard encodeSimpleHunting (boundedHuntingFixedLanguage 2) :=
  IsNPHard.of_threeSAT_reducible ((polyTimeManyOneReducible_threeSAT_evb.trans
    polyTimeManyOneReducible_evb_bss).trans polyTimeManyOneReducible_bss_boundedHuntingTwo)

/-- **Proposition 5.5**: `boundedHuntingFixedLanguage 2` (`h(G, 2) ≤ k`) is unconditionally
NP-complete under `encodeSimpleHunting`. -/
theorem boundedHuntingFixedLanguage_two_isNPComplete :
    IsNPComplete encodeSimpleHunting (boundedHuntingFixedLanguage 2) :=
  isNPComplete_iff.mpr
    ⟨boundedHuntingFixedLanguage_two_inNP, boundedHuntingFixedLanguage_two_isNPHard⟩

end BoundedHuntingTwoNPComplete

section MatchingAndVertexCoverBounds

variable {V : Type*}

/-- Every finite simple graph has a finite matching number (`G.matchingNum ≠ ⊤`). -/
theorem matchingNum_ne_top_of_finite [Finite V] (G : SimpleGraph V) :
    G.matchingNum ≠ ⊤ :=
  ne_top_of_le_ne_top G.vertexCoverNum_ne_top_of_finite G.matchingNum_le_vertexCoverNum

/-- Every finite simple graph admits a matching subgraph attaining `G.matchingNum`. -/
theorem exists_subgraph_isMatching_encard_eq_matchingNum [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.encard = G.matchingNum := by
  let S : Set ℕ∞ :=
    (fun M : G.Subgraph ↦ M.edgeSet.encard) '' {M : G.Subgraph | M.IsMatching}
  have hne : Nonempty S :=
    ⟨⟨_, (⊥ : G.Subgraph), fun _ h ↦ h.elim, rfl⟩⟩
  have hlt : sSup S < ⊤ := by
    rw [← G.matchingNum_def]
    exact lt_top_iff_ne_top.mpr (matchingNum_ne_top_of_finite G)
  have hmem : sSup S ∈ S := ENat.sSup_mem_of_nonempty_of_lt_top hlt
  rwa [← G.matchingNum_def] at hmem

/-- For any finite simple graph `G`, `G.vertexCoverNum ≤ 2 * G.matchingNum`. -/
theorem vertexCoverNum_le_two_mul_matchingNum [Finite V] (G : SimpleGraph V) :
    G.vertexCoverNum ≤ 2 * G.matchingNum := by
  obtain ⟨M, hM, hM_eq⟩ := exists_subgraph_isMatching_encard_eq_matchingNum G
  have hcov : G.IsVertexCover M.verts := by
    intro u v hadj
    by_contra hnot
    rw [not_or] at hnot
    have hdisj : Disjoint M.support (G.subgraphOfAdj hadj).support := by
      rw [hM.support_eq_verts, SimpleGraph.support_subgraphOfAdj, Set.disjoint_left]
      intro w hwM hwAdj
      rcases hwAdj with rfl | rfl
      · exact hnot.1 hwM
      · exact hnot.2 hwM
    have hM' : (M ⊔ G.subgraphOfAdj hadj).IsMatching :=
      hM.sup (SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hadj) hdisj
    have hnin : s(u, v) ∉ M.edgeSet := fun hmem ↦
      hnot.1 (M.edge_vert ((SimpleGraph.Subgraph.mem_edgeSet).mp hmem))
    have hsub : (M ⊔ G.subgraphOfAdj hadj).edgeSet = insert s(u, v) M.edgeSet := by
      rw [SimpleGraph.Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj, Set.union_singleton]
    have hcard : (M ⊔ G.subgraphOfAdj hadj).edgeSet.encard = M.edgeSet.encard + 1 := by
      rw [hsub, Set.encard_insert_of_notMem hnin]
    have hle : M.edgeSet.encard + 1 ≤ M.edgeSet.encard :=
      hcard ▸ hM'.encard_edgeSet_le_matchingNum.trans_eq hM_eq.symm
    obtain ⟨m, hm⟩ :=
      ENat.ne_top_iff_exists.mp (Set.encard_ne_top_iff.mpr (Set.toFinite M.edgeSet))
    rw [← hm] at hle
    norm_cast at hle
    omega
  calc
    G.vertexCoverNum ≤ M.verts.encard := hcov.vertexCoverNum_le
    _ = (M.verts.ncard : ℕ∞) := (Set.toFinite M.verts).cast_ncard_eq.symm
    _ = ((2 * M.edgeSet.ncard : ℕ) : ℕ∞) := by rw [hM.two_mul_ncard_edgeSet_eq_ncard_verts]
    _ = 2 * M.edgeSet.encard := by
      rw [Nat.cast_mul, Nat.cast_ofNat, (Set.toFinite M.edgeSet).cast_ncard_eq]
    _ = 2 * G.matchingNum := by rw [hM_eq]

/-- For any finite simple graph `G`, `2 * G.matchingNum ≤ G.bipartiteDoubleCover.matchingNum`. -/
theorem two_mul_matchingNum_le_bipartiteDoubleCover [Finite V] (G : SimpleGraph V) :
    2 * G.matchingNum ≤ G.bipartiteDoubleCover.matchingNum := by
  obtain ⟨M, hM, hM_eq⟩ := exists_subgraph_isMatching_encard_eq_matchingNum G
  let M₂ : G.bipartiteDoubleCover.Subgraph :=
    { verts := Sum.inl '' M.verts ∪ Sum.inr '' M.verts
      Adj
      | .inl u, .inr v | .inr u, .inl v => M.Adj u v
      | _, _ => False
      adj_sub := by
        rintro (u | u) (v | v) h
        · exact h.elim
        · exact M.adj_sub h
        · exact M.adj_sub h
        · exact h.elim
      edge_vert := by
        rintro (u | u) (v | v) h
        · exact h.elim
        · exact Or.inl ⟨u, M.edge_vert h, rfl⟩
        · exact Or.inr ⟨u, M.edge_vert h, rfl⟩
        · exact h.elim
      symm.symm := by
        rintro (u | u) (v | v) h
        · exact h.elim
        · exact M.symm.symm _ _ h
        · exact M.symm.symm _ _ h
        · exact h.elim }
  have hM₂ : M₂.IsMatching := by
    rintro (u | u) hu
    · have huM : u ∈ M.verts := by
        rcases hu with ⟨a, ha, h⟩ | ⟨a, _, h⟩
        · cases h; exact ha
        · cases h
      obtain ⟨v, hv, hvuniq⟩ := hM huM
      refine ⟨.inr v, hv, ?_⟩
      rintro (w | w) hw
      · exact hw.elim
      · exact congrArg Sum.inr (hvuniq w hw)
    · have huM : u ∈ M.verts := by
        rcases hu with ⟨a, _, h⟩ | ⟨a, ha, h⟩
        · cases h
        · cases h; exact ha
      obtain ⟨v, hv, hvuniq⟩ := hM huM
      refine ⟨.inl v, hv, ?_⟩
      rintro (w | w) hw
      · exact congrArg Sum.inl (hvuniq w hw)
      · exact hw.elim
  have hdisj : Disjoint (Sum.inl '' M.verts : Set (V ⊕ V)) (Sum.inr '' M.verts) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, a⟩ ⟨_, _, b⟩ ↦ by cases a.trans b.symm
  have hverts₂ : M₂.verts.ncard = 2 * M.verts.ncard := by
    change (Sum.inl '' M.verts ∪ Sum.inr '' M.verts).ncard = 2 * M.verts.ncard
    rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, two_mul]
  have hedge₂ : M₂.edgeSet.ncard = 2 * M.edgeSet.ncard := by
    have h1 := hM₂.two_mul_ncard_edgeSet_eq_ncard_verts
    have h2 := hM.two_mul_ncard_edgeSet_eq_ncard_verts
    omega
  calc
    2 * G.matchingNum = 2 * M.edgeSet.encard := by rw [hM_eq]
    _ = ((2 * M.edgeSet.ncard : ℕ) : ℕ∞) := by
      rw [← (Set.toFinite M.edgeSet).cast_ncard_eq, Nat.cast_mul, Nat.cast_ofNat]
    _ = (M₂.edgeSet.ncard : ℕ∞) := by rw [hedge₂]
    _ = M₂.edgeSet.encard := (Set.toFinite M₂.edgeSet).cast_ncard_eq
    _ ≤ G.bipartiteDoubleCover.matchingNum := hM₂.encard_edgeSet_le_matchingNum

/-- **Proposition 5.6**: For every finite simple graph `G`,
`⌈VC(G)/2⌉ ≤ M(G) ≤ ⌈VC(B_G)/2⌉ ≤ h(G, 2) ≤ VC(G) ≤ 2 M(G) ≤ VC(B_G)`. -/
theorem boundedHuntingNumber_two_inequalities [Finite V] (G : SimpleGraph V) :
    (G.vertexCoverNum.toNat + 1) / 2 ≤ G.matchingNum.toNat ∧
      G.matchingNum.toNat ≤ (G.bipartiteDoubleCover.vertexCoverNum.toNat + 1) / 2 ∧
      (G.bipartiteDoubleCover.vertexCoverNum.toNat + 1) / 2 ≤
        boundedHuntingNumber G.toDigraph 2 ∧
      boundedHuntingNumber G.toDigraph 2 ≤ G.vertexCoverNum.toNat ∧
      G.vertexCoverNum.toNat ≤ 2 * G.matchingNum.toNat ∧
      2 * G.matchingNum.toNat ≤ G.bipartiteDoubleCover.vertexCoverNum.toNat := by
  have hm_top := matchingNum_ne_top_of_finite G
  have hbdc_vc_top := G.bipartiteDoubleCover.vertexCoverNum_ne_top_of_finite
  have h4 : boundedHuntingNumber G.toDigraph 2 ≤ G.vertexCoverNum.toNat := by
    obtain ⟨S, hS_eq, hS_cov⟩ := G.vertexCoverNum_exists
    rw [boundedHuntingNumber_two_le_iff]
    have hS_ncard : S.ncard = G.vertexCoverNum.toNat := by rw [Set.ncard_def, hS_eq]
    refine ⟨S, hS_ncard.le, (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans hS_ncard.le⟩
    rintro v ⟨u, huS, hadj⟩
    exact (hS_cov ((SimpleGraph.toDigraph_adj G u v).mp hadj)).elim (fun h ↦ (huS h).elim) id
  have h5 : G.vertexCoverNum.toNat ≤ 2 * G.matchingNum.toNat := ENat.toNat_le_of_le_natCast (by
    simpa [ENat.natCast_toNat hm_top] using vertexCoverNum_le_two_mul_matchingNum G)
  have h6 : 2 * G.matchingNum.toNat ≤ G.bipartiteDoubleCover.vertexCoverNum.toNat := by
    have h1 := two_mul_matchingNum_le_bipartiteDoubleCover G
    rw [G.isBipartite_bipartiteDoubleCover.matchingNum_eq_vertexCoverNum] at h1
    have hle : ((2 * G.matchingNum.toNat : ℕ) : ℕ∞) ≤ G.bipartiteDoubleCover.vertexCoverNum := by
      simpa [Nat.cast_mul, ENat.natCast_toNat hm_top] using h1
    simpa using ENat.toNat_le_toNat hle hbdc_vc_top
  have h3_double : G.bipartiteDoubleCover.vertexCoverNum.toNat ≤
      2 * boundedHuntingNumber G.toDigraph 2 := by
    obtain ⟨S, hS, hOut⟩ := (boundedHuntingNumber_two_le_iff G _).mp le_rfl
    let C : Set (V ⊕ V) := Sum.inl '' S ∪ Sum.inr '' G.toDigraph.outImage Sᶜ
    have hC_cov : G.bipartiteDoubleCover.IsVertexCover C := by
      rintro (u | u) (v | v) hadj
      · exact hadj.elim
      · by_cases hu : u ∈ S
        · exact Or.inl (Or.inl ⟨u, hu, rfl⟩)
        · exact Or.inr (Or.inr ⟨v, ⟨u, hu, (SimpleGraph.toDigraph_adj G u v).mpr hadj⟩, rfl⟩)
      · by_cases hv : v ∈ S
        · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
        · exact Or.inl (Or.inr ⟨u, ⟨v, hv, (SimpleGraph.toDigraph_adj G v u).mpr hadj.symm⟩, rfl⟩)
      · exact hadj.elim
    have hle_nat : G.bipartiteDoubleCover.vertexCoverNum.toNat ≤ C.ncard := by
      rw [Set.ncard_def]
      exact ENat.toNat_le_toNat hC_cov.vertexCoverNum_le
        (Set.encard_ne_top_iff.mpr (Set.toFinite _))
    have hC_card : C.ncard ≤ S.ncard + (G.toDigraph.outImage Sᶜ).ncard :=
      (Set.ncard_union_le _ _).trans (add_le_add
        (Set.ncard_image_of_injective _ Sum.inl_injective).le
        (Set.ncard_image_of_injective _ Sum.inr_injective).le)
    omega
  exact ⟨by omega, by omega, by omega, h4, h5, h6⟩

private lemma exists_isMatching_top_fin (n : ℕ) :
    ∃ M : (⊤ : SimpleGraph (Fin n)).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = n / 2 := by
  let k := n / 2
  let M : (⊤ : SimpleGraph (Fin n)).Subgraph :=
    { verts := {v : Fin n | v.1 < 2 * k}
      Adj := fun u v ↦ u.1 / 2 = v.1 / 2 ∧ u ≠ v ∧ u.1 < 2 * k
      adj_sub := fun h ↦ h.2.1
      edge_vert := fun h ↦ h.2.2
      symm.symm := fun {u v} h ↦ ⟨h.1.symm, h.2.1.symm, by omega⟩ }
  have hM : M.IsMatching := by
    intro v hv
    let w : Fin n := ⟨if v.1 % 2 = 0 then v.1 + 1 else v.1 - 1, by
      change v.1 < 2 * k at hv; split_ifs <;> omega⟩
    have hvw : M.Adj v w := by
      change v.1 / 2 = w.1 / 2 ∧ v ≠ w ∧ v.1 < 2 * k
      refine ⟨?_, fun h ↦ ?_, hv⟩
      · dsimp [w]; split_ifs <;> omega
      · have := congrArg Fin.val h; dsimp [w] at this; split_ifs at this <;> omega
    refine ⟨w, hvw, fun u hu ↦ Fin.ext ?_⟩
    change v.1 / 2 = u.1 / 2 ∧ v ≠ u ∧ v.1 < 2 * k at hu
    have huv : u.1 ≠ v.1 := fun h ↦ hu.2.1 (Fin.ext h.symm)
    dsimp [w]; split_ifs <;> omega
  have hverts : M.verts.ncard = 2 * k := by
    have hrange : M.verts = Set.range (Fin.castLE (by omega : 2 * k ≤ n)) := by
      ext v
      simp only [M, Set.mem_ofPred_eq, Set.mem_range, Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun hv ↦ ⟨⟨v.1, hv⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
    rw [hrange, Set.ncard_range_of_injective (Fin.castLE_injective _), Nat.card_fin]
  have hmul := hM.two_mul_ncard_edgeSet_eq_ncard_verts
  exact ⟨M, hM, by omega⟩

private lemma matchingNum_top_toNat (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).matchingNum.toNat = n / 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hM_eq⟩ :=
      exists_subgraph_isMatching_encard_eq_matchingNum (⊤ : SimpleGraph (Fin n))
    have hmul := hM.two_mul_ncard_edgeSet_eq_ncard_verts
    have hverts := Set.ncard_le_ncard (Set.subset_univ M.verts) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_fin] at hverts
    have hcard : M.edgeSet.ncard = (⊤ : SimpleGraph (Fin n)).matchingNum.toNat := by
      rw [Set.ncard_def, hM_eq]
    omega
  · obtain ⟨M, hM, hM_card⟩ := exists_isMatching_top_fin n
    have hle : ((n / 2 : ℕ) : ℕ∞) ≤ (⊤ : SimpleGraph (Fin n)).matchingNum := by
      calc
        ((n / 2 : ℕ) : ℕ∞) = (M.edgeSet.ncard : ℕ∞) := by rw [hM_card]
        _ = M.edgeSet.encard := (Set.toFinite M.edgeSet).cast_ncard_eq
        _ ≤ (⊤ : SimpleGraph (Fin n)).matchingNum := hM.encard_edgeSet_le_matchingNum
    simpa using ENat.toNat_le_toNat hle (matchingNum_ne_top_of_finite (⊤ : SimpleGraph (Fin n)))

private lemma bipartiteDoubleCover_top_vertexCoverNum {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).bipartiteDoubleCover.vertexCoverNum.toNat = n := by
  let B := (⊤ : SimpleGraph (Fin n)).bipartiteDoubleCover
  refine le_antisymm ?_ ?_
  · have hcov : B.IsVertexCover (Set.range Sum.inl) := by
      rintro (u | u) (v | v) hadj
      · exact hadj.elim
      · exact Or.inl ⟨u, rfl⟩
      · exact Or.inr ⟨v, rfl⟩
      · exact hadj.elim
    exact ENat.toNat_le_of_le_natCast (by
      have hc := hcov.vertexCoverNum_le
      rwa [Sum.inl_injective.encard_range, ENat.card_eq_coe_natCard, Nat.card_fin] at hc)
  · obtain ⟨C, hC_eq, hC_cov⟩ := B.vertexCoverNum_exists
    rw [← show C.ncard = B.vertexCoverNum.toNat by rw [Set.ncard_def, hC_eq]]
    by_cases h2 : ∃ u v : Fin n, u ≠ v ∧ Sum.inl u ∉ C ∧ Sum.inl v ∉ C
    · obtain ⟨u, v, huv, hu, hv⟩ := h2
      have hsub : Set.range Sum.inr ⊆ C := by
        rintro _ ⟨w, rfl⟩
        by_cases hwu : u ≠ w
        · exact (hC_cov (by simp [B, SimpleGraph.bipartiteDoubleCover, hwu] :
            B.Adj (.inl u) (.inr w))).elim (fun h ↦ (hu h).elim) id
        · have hwv : v ≠ w := fun h ↦ huv (by simp_all)
          exact (hC_cov (by simp [B, SimpleGraph.bipartiteDoubleCover, hwv] :
            B.Adj (.inl v) (.inr w))).elim (fun h ↦ (hv h).elim) id
      simpa [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] using
        Set.ncard_le_ncard hsub (Set.toFinite _)
    · by_cases hall : ∀ u : Fin n, Sum.inl u ∈ C
      · simpa [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin] using
          Set.ncard_le_ncard (Set.range_subset_iff.mpr hall) (Set.toFinite C)
      · push Not at hall
        obtain ⟨u, hu⟩ := hall
        let w : Fin n := ⟨if u.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hwu : u ≠ w := fun h ↦ by
          have := congrArg Fin.val h; dsimp [w] at this; split_ifs at this <;> omega
        have hwC : Sum.inr w ∈ C :=
          (hC_cov (by simp [B, SimpleGraph.bipartiteDoubleCover, hwu] :
            B.Adj (.inl u) (.inr w))).elim (fun h ↦ (hu h).elim) id
        let S : Set (Fin n ⊕ Fin n) := insert (Sum.inr w) (Sum.inl '' ({u}ᶜ : Set (Fin n)))
        have hS_sub : S ⊆ C := Set.insert_subset hwC fun x hx ↦ by
          rcases hx with ⟨v, hv, rfl⟩
          by_contra hvC; exact h2 ⟨v, u, by simpa using hv, hvC, hu⟩
        have hnin : Sum.inr w ∉ Sum.inl '' ({u}ᶜ : Set (Fin n)) := by rintro ⟨_, _, h⟩; cases h
        have hS_card : S.ncard = n := by
          rw [Set.ncard_insert_of_notMem hnin,
            Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_compl,
            Set.ncard_singleton, Nat.card_fin]; omega
        calc n = S.ncard := hS_card.symm
          _ ≤ C.ncard := Set.ncard_le_ncard hS_sub (Set.toFinite C)

/-- Tightness example for Proposition 5.6 upper bounds: `K_n` (`n ≥ 2`) satisfies
`h(K_n, 2) = n - 1`, `VC(K_n) = n - 1`, `M(K_n) = ⌊n/2⌋`, `VC(B_{K_n}) = n`. -/
theorem boundedHuntingNumber_two_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    boundedHuntingNumber (⊤ : SimpleGraph (Fin n)).toDigraph 2 = n - 1 ∧
      (⊤ : SimpleGraph (Fin n)).vertexCoverNum.toNat = n - 1 ∧
      (⊤ : SimpleGraph (Fin n)).matchingNum.toNat = n / 2 ∧
      (⊤ : SimpleGraph (Fin n)).bipartiteDoubleCover.vertexCoverNum.toNat = n := by
  have hvc : (⊤ : SimpleGraph (Fin n)).vertexCoverNum.toNat = n - 1 := by
    rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_natCard, Nat.card_fin]
    simp [ENat.toNat_sub]
  have hineq := (boundedHuntingNumber_two_inequalities (⊤ : SimpleGraph (Fin n))).2.2.2.1
  have hlow : n - 1 ≤ boundedHuntingNumber (⊤ : SimpleGraph (Fin n)).toDigraph 2 :=
    (huntingNumber_completeGraph hn) ▸ huntingNumber_le_boundedHuntingNumber _ (by decide)
  exact ⟨by omega, hvc, matchingNum_top_toNat n, bipartiteDoubleCover_top_vertexCoverNum hn⟩

/-- Tightness example for Proposition 5.6 lower bounds: `K_m ⊕g K_m` (`m ≥ 2`) satisfies
`h(G, 2) = m`, `VC(G) = 2m - 2`, `M(G) = 2⌊m/2⌋`, `VC(B_G) = 2m`. -/
theorem boundedHuntingNumber_two_disjointCompletePair {m : ℕ} (hm : 2 ≤ m) :
    let G := (⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin m))
    boundedHuntingNumber G.toDigraph 2 = m ∧
      G.vertexCoverNum.toNat = 2 * m - 2 ∧
      G.matchingNum.toNat = 2 * (m / 2) ∧
      G.bipartiteDoubleCover.vertexCoverNum.toNat = 2 * m := by
  intro G
  have hvc : G.vertexCoverNum.toNat = 2 * m - 2 := by
    refine le_antisymm ?_ ?_
    · let S : Set (Fin m ⊕ Fin m) := ({.inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩} : Set _)ᶜ
      have hS_cov : G.IsVertexCover S := by
        rintro (u | u) (v | v) hadj
        · by_cases hu : u.1 = 0
          · right; rintro (h | h) <;>
              [exact hadj (Fin.ext (by simp [Fin.ext_iff] at h; omega)); simp at h]
          · left; rintro (h | h) <;> [exact hu (Fin.ext_iff.mp (Sum.inl.inj h)); simp at h]
        · exact (SimpleGraph.not_adj_sum_inl_inr u v hadj).elim
        · exact (SimpleGraph.not_adj_sum_inl_inr v u hadj.symm).elim
        · by_cases hu : u.1 = 0
          · right; rintro (h | h) <;>
              [simp at h; exact hadj (Fin.ext (by simp [Fin.ext_iff] at h; omega))]
          · left; rintro (h | h) <;> [simp at h; exact hu (Fin.ext_iff.mp (Sum.inr.inj h))]
      have hc : S.ncard = 2 * m - 2 := by
        rw [Set.ncard_compl, Set.ncard_pair (by simp), Nat.card_sum, Nat.card_fin]; omega
      exact ENat.toNat_le_of_le_natCast (by
        rw [← hc, Set.ncard_def, ENat.natCast_toNat (Set.encard_ne_top_iff.mpr (Set.toFinite _))]
        exact hS_cov.vertexCoverNum_le)
    · obtain ⟨C, hC_eq, hC_cov⟩ := G.vertexCoverNum_exists
      have hC_ncard : C.ncard = G.vertexCoverNum.toNat := by rw [Set.ncard_def, hC_eq]
      have hside : ∀ f : Fin m → Fin m ⊕ Fin m, (∀ u v, (⊤ : SimpleGraph (Fin m)).Adj u v →
          G.Adj (f u) (f v)) → m - 1 ≤ (f ⁻¹' C).ncard := fun f hf ↦ by
        have hcov : (⊤ : SimpleGraph (Fin m)).IsVertexCover (f ⁻¹' C) := fun {u v} h ↦
          hC_cov (hf u v h)
        have hc := ENat.toNat_le_toNat hcov.vertexCoverNum_le
          (Set.encard_ne_top_iff.mpr (Set.toFinite _))
        rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_natCard, Nat.card_fin,
          ← Set.ncard_def] at hc
        simpa [ENat.toNat_sub] using hc
      have hL := hside Sum.inl fun _ _ h ↦ SimpleGraph.sum_adj_inl.mpr h
      have hR := hside Sum.inr fun _ _ h ↦ SimpleGraph.sum_adj_inr.mpr h
      have hsum : (Sum.inl ⁻¹' C).ncard + (Sum.inr ⁻¹' C).ncard = C.ncard := by
        have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' C)) (Sum.inr '' (Sum.inr ⁻¹' C)) :=
          Set.disjoint_left.mpr fun _ ⟨_, _, a⟩ ⟨_, _, b⟩ ↦ by cases a.trans b.symm
        have h1 := Set.ncard_image_of_injective (Sum.inl ⁻¹' C)
          (Sum.inl_injective (α := Fin m) (β := Fin m))
        have h2 := Set.ncard_image_of_injective (Sum.inr ⁻¹' C)
          (Sum.inr_injective (α := Fin m) (β := Fin m))
        rw [← h1, ← h2, ← Set.ncard_union_eq hdisj,
          show Sum.inl '' (Sum.inl ⁻¹' C) ∪ Sum.inr '' (Sum.inr ⁻¹' C) = C by
            ext (x | x) <;> simp]
      omega
  have hm_num : G.matchingNum.toNat = 2 * (m / 2) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨M, hM, hM_eq⟩ := exists_subgraph_isMatching_encard_eq_matchingNum G
      have hside : ∀ g : Fin m → Fin m ⊕ Fin m, Function.Injective g →
          (∀ u v, M.Adj (g u) v → ∃ w, v = g w) →
          (Sym2.map g ⁻¹' M.edgeSet).ncard ≤ m / 2 :=
        fun g hg hclosed ↦ by
          let Mg : (⊤ : SimpleGraph (Fin m)).Subgraph :=
            { verts := g ⁻¹' M.verts
              Adj u v := M.Adj (g u) (g v)
              adj_sub h := fun heq ↦ G.ne_of_adj (M.adj_sub h) (congrArg g heq)
              edge_vert h := M.edge_vert h
              symm.symm _ _ h := M.symm.symm _ _ h }
          have hMg : Mg.IsMatching := by
            intro u hu
            obtain ⟨y, hy, hyuniq⟩ := hM hu
            obtain ⟨v, rfl⟩ := hclosed u y hy
            refine ⟨v, hy, fun w hw ↦ hg (hyuniq (g w) hw)⟩
          have hMg_edge : Mg.edgeSet = Sym2.map g ⁻¹' M.edgeSet := by
            ext e
            induction e using Sym2.ind with | _ u v =>
            rfl
          have hc := ENat.toNat_le_toNat hMg.encard_edgeSet_le_matchingNum
            (matchingNum_ne_top_of_finite (⊤ : SimpleGraph (Fin m)))
          rw [matchingNum_top_toNat, ← Set.ncard_def, hMg_edge] at hc
          exact hc
      have hL := hside Sum.inl Sum.inl_injective fun u v h ↦ by
        rcases v with w | w
        · exact ⟨w, rfl⟩
        · exact (SimpleGraph.not_adj_sum_inl_inr u w (M.adj_sub h)).elim
      have hR := hside Sum.inr Sum.inr_injective fun u v h ↦ by
        rcases v with w | w
        · exact (SimpleGraph.not_adj_sum_inl_inr w u (M.adj_sub h).symm).elim
        · exact ⟨w, rfl⟩
      have hM_sub : M.edgeSet ⊆
          Sym2.map Sum.inl '' (Sym2.map Sum.inl ⁻¹' M.edgeSet) ∪
            Sym2.map Sum.inr '' (Sym2.map Sum.inr ⁻¹' M.edgeSet) := fun e he ↦ by
        induction e using Sym2.ind with | _ x y =>
        have hadj := M.adj_sub ((SimpleGraph.Subgraph.mem_edgeSet).mp he)
        rcases x with u | u <;> rcases y with v | v
        · exact Or.inl ⟨s(u, v), by simpa using he, rfl⟩
        · exact (SimpleGraph.not_adj_sum_inl_inr u v hadj).elim
        · exact (SimpleGraph.not_adj_sum_inl_inr v u hadj.symm).elim
        · exact Or.inr ⟨s(u, v), by simpa using he, rfl⟩
      have hM_card : G.matchingNum.toNat ≤
          (Sym2.map Sum.inl ⁻¹' M.edgeSet).ncard +
            (Sym2.map Sum.inr ⁻¹' M.edgeSet).ncard := by
        rw [show G.matchingNum.toNat = M.edgeSet.ncard by rw [Set.ncard_def, hM_eq]]
        exact (Set.ncard_le_ncard hM_sub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
          (add_le_add (Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective)).le
            (Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)).le))
      omega
    · obtain ⟨M0, hM0, hM0_card⟩ := exists_isMatching_top_fin m
      let M₂ : G.Subgraph :=
        { verts := Sum.inl '' M0.verts ∪ Sum.inr '' M0.verts
          Adj
          | .inl u, .inl v => M0.Adj u v
          | .inr u, .inr v => M0.Adj u v
          | _, _ => False
          adj_sub := by
            rintro (u | u) (v | v) h
            · exact SimpleGraph.sum_adj_inl.mpr (M0.adj_sub h)
            · exact h.elim
            · exact h.elim
            · exact SimpleGraph.sum_adj_inr.mpr (M0.adj_sub h)
          edge_vert := by
            rintro (u | u) (v | v) h
            · exact Or.inl ⟨u, M0.edge_vert h, rfl⟩
            · exact h.elim
            · exact h.elim
            · exact Or.inr ⟨u, M0.edge_vert h, rfl⟩
          symm.symm := by
            rintro (u | u) (v | v) h
            · exact M0.symm.symm _ _ h
            · exact h.elim
            · exact h.elim
            · exact M0.symm.symm _ _ h }
      have hM₂ : M₂.IsMatching := by
        rintro (u | u) hu
        · have huM : u ∈ M0.verts := by
            rcases hu with ⟨a, ha, h⟩ | ⟨a, _, h⟩
            · cases h; exact ha
            · cases h
          obtain ⟨v, hv, hvuniq⟩ := hM0 huM
          refine ⟨.inl v, hv, ?_⟩
          rintro (w | w) hw
          · exact congrArg Sum.inl (hvuniq w hw)
          · exact hw.elim
        · have huM : u ∈ M0.verts := by
            rcases hu with ⟨a, _, h⟩ | ⟨a, ha, h⟩
            · cases h
            · cases h; exact ha
          obtain ⟨v, hv, hvuniq⟩ := hM0 huM
          refine ⟨.inr v, hv, ?_⟩
          rintro (w | w) hw
          · exact hw.elim
          · exact congrArg Sum.inr (hvuniq w hw)
      have hdisj : Disjoint (Sum.inl '' M0.verts : Set (Fin m ⊕ Fin m)) (Sum.inr '' M0.verts) :=
        Set.disjoint_left.mpr fun _ ⟨_, _, a⟩ ⟨_, _, b⟩ ↦ by cases a.trans b.symm
      have hverts₂ : M₂.verts.ncard = 2 * M0.verts.ncard := by
        change (Sum.inl '' M0.verts ∪ Sum.inr '' M0.verts).ncard = 2 * M0.verts.ncard
        rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_image_of_injective _ Sum.inr_injective, two_mul]
      have hedge₂ : M₂.edgeSet.ncard = 2 * M0.edgeSet.ncard := by
        have h1 := hM₂.two_mul_ncard_edgeSet_eq_ncard_verts
        have h2 := hM0.two_mul_ncard_edgeSet_eq_ncard_verts
        omega
      have hle : ((2 * (m / 2) : ℕ) : ℕ∞) ≤ G.matchingNum := by
        calc
          ((2 * (m / 2) : ℕ) : ℕ∞) = (M₂.edgeSet.ncard : ℕ∞) := by rw [hedge₂, hM0_card]
          _ = M₂.edgeSet.encard := (Set.toFinite M₂.edgeSet).cast_ncard_eq
          _ ≤ G.matchingNum := hM₂.encard_edgeSet_le_matchingNum
      simpa using ENat.toNat_le_toNat hle (matchingNum_ne_top_of_finite G)
  have hbdc : G.bipartiteDoubleCover.vertexCoverNum.toNat = 2 * m := by
    refine le_antisymm ?_ ?_
    · have hcov : G.bipartiteDoubleCover.IsVertexCover (Set.range Sum.inl) := by
        rintro (u | u) (v | v) hadj <;> simp [SimpleGraph.bipartiteDoubleCover] at hadj ⊢
      exact ENat.toNat_le_of_le_natCast (by
        have hc := hcov.vertexCoverNum_le
        rwa [Sum.inl_injective.encard_range, ENat.card_eq_coe_natCard, Nat.card_sum,
          Nat.card_fin, ← two_mul] at hc)
    · obtain ⟨C, hC_eq, hC_cov⟩ := G.bipartiteDoubleCover.vertexCoverNum_exists
      have hC_ncard : C.ncard = G.bipartiteDoubleCover.vertexCoverNum.toNat := by
        rw [Set.ncard_def, hC_eq]
      let ιL : Fin m ⊕ Fin m → (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)
        | .inl v => .inl (.inl v) | .inr v => .inr (.inl v)
      let ιR : Fin m ⊕ Fin m → (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)
        | .inl v => .inl (.inr v) | .inr v => .inr (.inr v)
      have hιL_inj : Function.Injective ιL := by
        rintro (a | a) (b | b) h <;> simp [ιL] at h <;> simp [h]
      have hιR_inj : Function.Injective ιR := by
        rintro (a | a) (b | b) h <;> simp [ιR] at h <;> simp [h]
      have hside : ∀ ι : Fin m ⊕ Fin m → (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m),
          (∀ u v, (⊤ : SimpleGraph (Fin m)).bipartiteDoubleCover.Adj u v →
            G.bipartiteDoubleCover.Adj (ι u) (ι v)) → m ≤ (ι ⁻¹' C).ncard := fun ι hAdj ↦ by
        have hcov : (⊤ : SimpleGraph (Fin m)).bipartiteDoubleCover.IsVertexCover (ι ⁻¹' C) :=
          fun {u v} h ↦ hC_cov (hAdj u v h)
        have hc := ENat.toNat_le_toNat hcov.vertexCoverNum_le
          (Set.encard_ne_top_iff.mpr (Set.toFinite _))
        rwa [bipartiteDoubleCover_top_vertexCoverNum hm, ← Set.ncard_def] at hc
      have hL_le := hside ιL fun u v h ↦ by
        rcases u with u | u <;> rcases v with v | v
        · exact h.elim
        · simpa [G, ιL, SimpleGraph.bipartiteDoubleCover] using h
        · simpa [G, ιL, SimpleGraph.bipartiteDoubleCover, ne_comm] using h
        · exact h.elim
      have hR_le := hside ιR fun u v h ↦ by
        rcases u with u | u <;> rcases v with v | v
        · exact h.elim
        · simpa [G, ιR, SimpleGraph.bipartiteDoubleCover] using h
        · simpa [G, ιR, SimpleGraph.bipartiteDoubleCover, ne_comm] using h
        · exact h.elim
      have hdisj : Disjoint (ιL '' (ιL ⁻¹' C)) (ιR '' (ιR ⁻¹' C)) :=
        Set.disjoint_left.mpr fun x ⟨p, _, hp⟩ ⟨q, _, hq⟩ ↦ by
          rcases p with a | a <;> rcases q with b | b <;>
            dsimp only [ιL, ιR] at hp hq <;> cases hp.trans hq.symm
      have hcard := (Set.ncard_le_ncard (Set.union_subset (Set.image_preimage_subset ιL C)
        (Set.image_preimage_subset ιR C)) (Set.toFinite C)).trans_eq' (by
        rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hιL_inj,
          Set.ncard_image_of_injective _ hιR_inj])
      omega
  have hh2 : boundedHuntingNumber G.toDigraph 2 = m := by
    refine le_antisymm ?_ ?_
    · rw [boundedHuntingNumber_two_le_iff]
      refine ⟨Set.range Sum.inl,
        by rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin], ?_⟩
      refine (Set.ncard_le_ncard (fun x hx ↦ ?_) (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin])
      rcases hx with ⟨u | u, hu, hadj⟩
      · exact (hu ⟨u, rfl⟩).elim
      · rcases x with v | v
        · exact (SimpleGraph.not_adj_sum_inl_inr v u
            ((SimpleGraph.toDigraph_adj G _ _).mp hadj).symm).elim
        · exact ⟨v, rfl⟩
    · have hineq := (boundedHuntingNumber_two_inequalities G).2.2.1; rw [hbdc] at hineq; omega
  exact ⟨hh2, hvc, hm_num, hbdc⟩

/-- **Corollary 5.7 (bipartite equality)**: If `G` is a finite bipartite simple graph, then
`h(G, 2) = M(G) = VC(G)`. -/
theorem IsBipartite.boundedHuntingNumber_two_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    boundedHuntingNumber G.toDigraph 2 = G.matchingNum.toNat ∧
      G.matchingNum.toNat = G.vertexCoverNum.toNat := by
  have hk : G.matchingNum.toNat = G.vertexCoverNum.toNat :=
    congrArg ENat.toNat hG.matchingNum_eq_vertexCoverNum
  have hineq := boundedHuntingNumber_two_inequalities G
  omega

end MatchingAndVertexCoverBounds

end Papers.arxiv_2502_15982
