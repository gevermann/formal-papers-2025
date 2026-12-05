module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08020.EndblockClaims
public import Papers.arxiv_2505_08020.Claim4BClique
public import Papers.arxiv_2505_08020.Claim4BCycle
public import Papers.arxiv_2505_08020.LeafRayReduction
public import Papers.arxiv_2505_08020.FewFrozen
public import Papers.arxiv_2505_08020.SharpnessAndConjectures

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Theorem, `C = 10` Diameter Bound, and Feghali–Johnson–Paulusma Corollary

Assembles the full proof of Theorem `connected-thm` (Section 4.2 of `arXiv:2505.08020`) together
with the explicit quadratic bound `10 * |V|^2` from the remark at lines 1404-1407, derives
Theorem `thm:fjp` (Feghali–Johnson–Paulusma) and the three `Main Results` items (Section 1), and
provides a concrete non-vacuity witness.

## Main declarations

- `connected_thm_exists_seq`, `connected_thm_equiv`, `connected_thm_dist_le`,
  `connected_thm_unfrozen_preconnected`, `connected_thm_unfrozen_connected`,
  `connected_thm_unfrozen_connected_of_ne_top`, `connected_thm_diam_le`: Theorem `connected-thm`
  and the `C = 10` diameter remark.
- `fjp_exists_seq`, `fjp_unfrozen_preconnected`, `fjp_unfrozen_connected`,
  `fjp_unfrozen_connected_of_ne_top`, `fjp_diam_le`: Theorem `thm:fjp`
  (Feghali–Johnson–Paulusma).
- `mainResult_keyLemma`, `mainResult_mainTheorem`, `mainResult_mainTheorem_asymptotic`,
  `mainResult_shattering`: the three items of `Main Results` (Section 1).
- `connected_thm_nonvacuous`: non-vacuity witness on the claw `K_{1,3}` with tight `+1`-lists.
-/

namespace Papers.arxiv_2505_08020

open SimpleGraph Filter Topology

public section

section MainTheoremProof

universe u v

private lemma exists_degree_ge_of_maxDegree_ge {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ} (hk : k ≤ G.maxDegree) :
    ∃ v₀ : V, k ≤ G.degree v₀ := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  exact ⟨v₀, hv₀ ▸ hk⟩

private lemma maxDegree_ge_of_exists_degree_ge {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hv₀ : ∃ v₀ : V, k ≤ G.degree v₀) :
    k ≤ G.maxDegree := by
  obtain ⟨v₀, hv₀⟩ := hv₀
  exact hv₀.trans (G.degree_le_maxDegree v₀)

private lemma four_le_card_of_exists_degree_ge_three {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : ∃ v₀ : V, 3 ≤ G.degree v₀) :
    4 ≤ Fintype.card V := by
  obtain ⟨v₀, hv₀⟩ := hΔ
  have hlt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
  omega

private lemma isVertexConnected_two_of_no_cutVertex {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hnc : ∀ c : V, ¬ G.IsCutVertex c) : G.IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard
  · intro s hs
    have hfin : s.Finite := Set.toFinite s
    have hncard : s.ncard < 2 := by
      have h1 : (s.ncard : ENat) = s.encard := hfin.cast_ncard_eq
      rw [← h1] at hs
      exact_mod_cast hs
    by_cases hempty : s = ∅
    · subst hempty
      intro ⟨x, _⟩ ⟨y, _⟩
      obtain ⟨p⟩ := hconn x y
      exact ⟨p.induce (∅ᶜ : Set V) (fun z _ ↦ (Set.mem_compl_iff _ _).mpr (Set.notMem_empty z))⟩
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      have hs_eq : s = {x} := by
        have hsub : ({x} : Set V) ⊆ s := Set.singleton_subset_iff.mpr hx
        have hle : 1 ≤ s.ncard := by
          rw [← Set.ncard_singleton x]
          exact Set.ncard_le_ncard hsub hfin
        have h1 : s.ncard = 1 := by omega
        exact (Set.eq_of_subset_of_ncard_le hsub (by rw [h1, Set.ncard_singleton]) hfin).symm
      subst hs_eq
      exact (connected_induce_compl_singleton_of_not_isCutVertex hconn (hnc x)
        (by omega)).preconnected

private lemma list_eq_const_of_subset_adj {V : Type u} {α : Type v} {G : SimpleGraph V}
    {L : V → Finset α} (hconn : G.Connected)
    (hsub : ∀ u w : V, G.Adj u w → L u ⊆ L w) (v₀ : V) :
    ∀ u : V, L u = L v₀ := by
  intro u
  obtain ⟨p⟩ := hconn u v₀
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    have h1 : L a ⊆ L b := hsub a b hab
    have h2 : L b ⊆ L a := hsub b a hab.symm
    exact (Finset.Subset.antisymm h1 h2).trans ih

private lemma card_ge_three_of_nontrivial_not_K2 {V : Type u}
    {B : Set V} [Fintype B] (hnt : B.Nontrivial)
    (hnotK2 : ¬ ∃ u w : V, u ≠ w ∧ B = {u, w}) :
    3 ≤ Fintype.card B := by
  classical
  obtain ⟨a, haB, b, hbB, hab⟩ := hnt
  have h2 : 2 ≤ Fintype.card B := by
    have : (⟨a, haB⟩ : B) ≠ ⟨b, hbB⟩ := fun h ↦ hab (congrArg Subtype.val h)
    have h1 : 1 < Fintype.card B := Fintype.one_lt_card_iff.mpr ⟨⟨a, haB⟩, ⟨b, hbB⟩, this⟩
    omega
  by_contra hlt
  have hcard2 : Fintype.card B = 2 := by omega
  obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset B).card = 2 by rw [Finset.card_univ]; exact hcard2)
  apply hnotK2
  refine ⟨x.1, y.1, Subtype.coe_ne_coe.mpr hxy, ?_⟩
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have hmem : (⟨z, hz⟩ : B) ∈ ({x, y} : Finset B) := by rw [← huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hzx | hzy
    · left; exact congrArg Subtype.val hzx
    · right; exact congrArg Subtype.val hzy
  · rintro (rfl | rfl)
    · exact x.2
    · exact y.2

private lemma exists_adj_in_block {V : Type u} {G : SimpleGraph V} {B : Set V} [Fintype B]
    (hB : G.IsBlock B) (hcard : 2 ≤ Fintype.card B) {v : V} (hvB : v ∈ B) :
    ∃ w ∈ B, G.Adj v w := by
  have hne : ∃ u : B, u ≠ ⟨v, hvB⟩ := by
    by_contra h
    push Not at h
    have hle : Fintype.card B ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      rw [h a, h b]
    omega
  obtain ⟨u, hu⟩ := hne
  obtain ⟨p⟩ := hB.connected ⟨v, hvB⟩ u
  cases p with
  | nil => exact (hu rfl).elim
  | @cons _ w _ hvw _ => exact ⟨w.1, w.2, hvw⟩

private theorem connected_thm_exists_seq_aux {α : Type v} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {L : V → Finset α},
      Fintype.card V = n →
      G.Connected →
      IsPlusList G L 1 →
      (∃ v₀ : V, 3 ≤ G.degree v₀) →
      ∀ {a b : G.Coloring α},
        a.RespectsList L → b.RespectsList L →
        IsColoringUnfrozen G L a → IsColoringUnfrozen G L b →
        ∃ seq : List (G.Coloring α),
          IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ L hn hconn hplus hΔ a b ha hb hua hub
    classical
    have hcard4 : 4 ≤ Fintype.card V := four_le_card_of_exists_degree_ge_three hΔ
    by_cases hcut : ∃ c : V, G.IsCutVertex c
    · -- Case 2: `G` has a cut-vertex
      have hIH : ∀ (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj],
          Fintype.card S < Fintype.card V →
          (G.induce S).Connected →
          (∃ w : S, 3 ≤ (G.induce S).degree w) →
          ∀ (L' : S → Finset α), IsPlusList (G.induce S) L' 1 →
          ∀ (a' b' : (G.induce S).Coloring α),
            a'.RespectsList L' → b'.RespectsList L' →
            IsColoringUnfrozen (G.induce S) L' a' →
            IsColoringUnfrozen (G.induce S) L' b' →
            ∃ seq : List ((G.induce S).Coloring α),
              IsListRecoloringSeqFrom L' a' b' seq ∧ seq.length - 1 ≤ 10 * Fintype.card S ^ 2 :=
        fun S _ _ hlt hconnS hΔS L' hplusS a' b' ha' hb' hua' hub' ↦
          ih (Fintype.card S) (hn ▸ hlt) rfl hconnS hplusS hΔS ha' hb' hua' hub'
      by_cases hallK2 : ∀ B : Set V, G.IsBlock B → (∃! c : V, c ∈ B ∧ G.IsCutVertex c) →
          ∃ u w : V, u ≠ w ∧ B = {u, w}
      · exact all_endblocks_K2_step hconn hplus hΔ hcut hallK2 ha hb hua hub hIH
      · push Not at hallK2
        obtain ⟨B, hB, ⟨v, ⟨hvB, hv_cut⟩, hv_uniq⟩, hnotK2⟩ := hallK2
        have huniq : ∀ u ∈ B, G.IsCutVertex u → u = v := fun u huB hucut ↦
          hv_uniq u ⟨huB, hucut⟩
        have hv_not_iso : ¬ G.IsIsolated v := by
          intro hiso
          have hlt1 : 1 < Fintype.card V := by omega
          obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card hlt1 v
          obtain ⟨p⟩ := hconn v u
          cases p with
          | nil => exact huv rfl
          | @cons _ w _ hvw _ => exact hiso w hvw
        have hcardB : 3 ≤ Fintype.card B :=
          card_ge_three_of_nontrivial_not_K2
            (hB.nontrivial_of_not_isIsolated hvB hv_not_iso)
            (fun ⟨u, w, huw, hBw⟩ ↦ hnotK2 u w huw hBw)
        by_cases hclique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y
        · exact endblock_clique_step hconn hplus hB hvB hv_cut huniq hcardB hclique
            ha hb hua hub hIH
        · have hnot_clique : ∃ u₁ ∈ B, ∃ u₂ ∈ B, u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ := by
            push Not at hclique; exact hclique
          by_cases hcyc : ∃ m : ℕ, 3 ≤ m ∧ Nonempty (G.induce B ≃g cycleGraph m)
          · obtain ⟨m, hm3, ⟨e⟩⟩ := hcyc
            have hcardB4 : 4 ≤ Fintype.card B :=
              card_ge_four_of_isBlock_not_clique hB hnot_clique
            have hm_eq : Fintype.card B = m := by
              simpa [Fintype.card_fin] using Fintype.card_congr e.toEquiv
            have hm4 : 4 ≤ m := by omega
            obtain ⟨w, hwB, hvw⟩ := exists_adj_in_block hB (by omega) hvB
            rcases endblock_clm1B hconn hplus hB hvB huniq hwB hvw ha hb hua hub with
              ⟨seq, hseq, hlen⟩ | ⟨_, hL_eq, hL_card, _⟩
            · exact ⟨seq, hseq, hlen.trans (by nlinarith)⟩
            · have hwv : w ≠ v := (G.ne_of_adj hvw).symm
              have hdeg_w : G.degree w = 2 := by
                have h1 := degree_induce_endblock_eq hB huniq hwB hwv
                have h2 : (G.induce B).degree ⟨w, hwB⟩ =
                    (cycleGraph m).degree (e ⟨w, hwB⟩) :=
                  (e.degree_eq ⟨w, hwB⟩).symm
                obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
                have h3 : (cycleGraph (r + 3)).degree (e ⟨w, hwB⟩) = 2 :=
                  cycleGraph_degree_three_le (n := r) (v := e ⟨w, hwB⟩)
                omega
              have hLw3 : (L w).card = 3 := by
                have h := hL_card w hwB hwv
                omega
              exact endblock_cycle_step hconn hplus hB hvB hv_cut huniq hL_eq hLw3 hm4 e
                ha hb hua hub hIH
          · exact endblock_clm3B hconn hplus hB hvB hv_cut huniq hnot_clique hcyc
              ha hb hua hub
    · -- Case 1: `G` has no cut-vertices (`G` is `2`-connected)
      push Not at hcut
      by_cases hplus2 : ∃ v : V, IsPlusListAt G L 2 v
      · obtain ⟨seq, hseq, hlen⟩ := keyLemma_exists_seq hconn hplus hplus2 ha hb
        exact ⟨seq, hseq, hlen.trans (by
          have : 3 * Fintype.card V ^ 2 + 5 * Fintype.card V ≤ 20 * Fintype.card V ^ 2 := by
            nlinarith
          omega)⟩
      · by_cases hnonid : ∃ v w : V, G.Adj v w ∧ ¬ (L v ⊆ L w)
        · obtain ⟨v, w, hvw, hnsub⟩ := hnonid
          have hconn_v : (G.induce ({v}ᶜ : Set V)).Connected :=
            connected_induce_compl_singleton_of_not_isCutVertex hconn (hcut v) (by omega)
          obtain ⟨seq, hseq, hlen⟩ :=
            twoConnected_nonId_exists_seq hconn hplus hvw hnsub hconn_v ha hb hua hub
          exact ⟨seq, hseq, hlen.trans (by nlinarith)⟩
        · push Not at hplus2 hnonid
          obtain ⟨v₀, hv₀⟩ := hΔ
          have hcard_eq : ∀ u : V, (L u).card = G.degree u + 1 := fun u ↦ by
            have h1 := hplus u
            have h2 := hplus2 u
            rw [isPlusListAt_iff] at h1 h2
            omega
          have hL_const : ∀ u : V, L u = L v₀ :=
            list_eq_const_of_subset_adj hconn hnonid v₀
          have hreg : G.IsRegularOfDegree (G.degree v₀) := fun u ↦ by
            have hu := hcard_eq u
            have hv := hcard_eq v₀
            rw [hL_const u] at hu
            omega
          have hconn2 : G.IsVertexConnected 2 :=
            isVertexConnected_two_of_no_cutVertex hconn (by omega) hcut
          have hL_eq_fun : L = fun _ ↦ L v₀ := funext hL_const
          rw [hL_eq_fun] at ha hb hua hub ⊢
          obtain ⟨seq, hseq, hlen⟩ :=
            twoConnected_regular_exists_seq hconn2 hreg hv₀ (hcard_eq v₀) ha hb hua hub
          exact ⟨seq, hseq, hlen.trans (by nlinarith)⟩

/-- **Theorem `connected-thm`** (`arXiv:2505.08020`, lines 1227-1232) with the explicit constant
`C = 10` from the remark at lines 1404-1407: if `G` is a connected finite graph with maximum
degree `Δ ≥ 3` and `L` is a `+1`-list assignment, then any two unfrozen proper `L`-colourings
`a, b` are connected by an `L`-recolouring sequence of length at most `10 * |V|^2`. -/
theorem connected_thm_exists_seq {V : Type u} {α : Type v} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (hΔ : 3 ≤ G.maxDegree) {a b : G.Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 :=
  connected_thm_exists_seq_aux (Fintype.card V) rfl hconn hplus
    (exists_degree_ge_of_maxDegree_ge hconn hΔ) ha hb hua hub

/-- **Theorem `connected-thm`** (`ListRecoloringEquiv` form): any two unfrozen proper
`L`-colourings are recolouring-equivalent (`a ~ b`). -/
theorem connected_thm_equiv {V : Type u} {α : Type v} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (hΔ : 3 ≤ G.maxDegree) {a b : G.Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    ListRecoloringEquiv G L a b :=
  let ⟨_, hseq, _⟩ := connected_thm_exists_seq hconn hplus hΔ ha hb hua hub
  hseq.equiv

/-- **Theorem `connected-thm`** (distance bound in `listRecoloringGraph G L`):
`dist_{C(G, L)}(a, b) ≤ 10 * |V|^2`. -/
theorem connected_thm_dist_le {V : Type u} {α : Type v} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (hΔ : 3 ≤ G.maxDegree) {a b : G.Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    (listRecoloringGraph G L).dist ⟨a, ha⟩ ⟨b, hb⟩ ≤ 10 * Fintype.card V ^ 2 := by
  obtain ⟨seq, hseq, hlen⟩ := connected_thm_exists_seq hconn hplus hΔ ha hb hua hub
  exact (hseq.dist_le ha hb).trans hlen

/-- **Theorem `connected-thm`** (preconnectedness of `\widehat{C}(G, L)`). -/
theorem connected_thm_unfrozen_preconnected {V : Type u} {α : Type v} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α}
    (hconn : G.Connected) (hplus : IsPlusList G L 1) (hΔ : 3 ≤ G.maxDegree) :
    (unfrozenListRecoloringGraph G L).Preconnected :=
  fun ⟨_, ha, hua⟩ ⟨_, hb, hub⟩ ↦
    (connected_thm_equiv hconn hplus hΔ ha hb hua hub).unfrozen_reachable hua hub

/-- **Theorem `connected-thm`** (connectedness of `\widehat{C}(G, L)` when an unfrozen proper
`L`-colouring exists). -/
theorem connected_thm_unfrozen_connected {V : Type u} {α : Type v} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α}
    (hconn : G.Connected) (hplus : IsPlusList G L 1) (hΔ : 3 ≤ G.maxDegree)
    (hne : ∃ a : G.Coloring α, a.RespectsList L ∧ IsColoringUnfrozen G L a) :
    (unfrozenListRecoloringGraph G L).Connected :=
  let ⟨a, ha, hua⟩ := hne
  { preconnected := connected_thm_unfrozen_preconnected hconn hplus hΔ
    nonempty := ⟨⟨a, ha, hua⟩⟩ }

/-- **Theorem `connected-thm`** (connectedness of `\widehat{C}(G, L)` for every non-complete
connected graph `G` with `Δ ≥ 3`). -/
theorem connected_thm_unfrozen_connected_of_ne_top {V : Type u} {α : Type v} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α}
    (hconn : G.Connected) (hne : G ≠ ⊤) (hplus : IsPlusList G L 1) (hΔ : 3 ≤ G.maxDegree) :
    (unfrozenListRecoloringGraph G L).Connected :=
  connected_thm_unfrozen_connected hconn hplus hΔ
    (exists_unfrozen_of_ne_top_of_isPlusList hconn hne hplus)

/-- **Theorem `connected-thm`** and Remark (`arXiv:2505.08020`, lines 1404-1407):
`diam(\widehat{C}(G, L)) ≤ 10 * |V|^2`. -/
theorem connected_thm_diam_le {V : Type u} {α : Type v} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α}
    (hconn : G.Connected) (hplus : IsPlusList G L 1) (hΔ : 3 ≤ G.maxDegree) :
    (unfrozenListRecoloringGraph G L).diam ≤ 10 * Fintype.card V ^ 2 := by
  have hediam :
      (unfrozenListRecoloringGraph G L).ediam ≤ (10 * Fintype.card V ^ 2 : ℕ) := by
    refine ediam_le_of_edist_le fun ⟨a, ha, hua⟩ ⟨b, hb, hub⟩ ↦ ?_
    obtain ⟨seq, hseq, hlen⟩ := connected_thm_exists_seq hconn hplus hΔ ha hb hua hub
    obtain ⟨_, _, w, hw⟩ := hseq.exists_unfrozen_walk hua hub
    exact (edist_le w).trans (Nat.cast_le.mpr (hw.trans hlen))
  exact ENat.toNat_le_of_le_natCast hediam

end MainTheoremProof

section FeghaliJohnsonPaulusma

universe u v

private lemma isPlusList_const_of_maxDegree_add_one_le {V : Type u} {α : Type v} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset α} (hS : G.maxDegree + 1 ≤ S.card) :
    IsPlusList G (fun _ ↦ S) 1 := by
  intro v
  rw [isPlusListAt_iff]
  have hle := G.degree_le_maxDegree v
  omega

/-- **Theorem `thm:fjp`** (Feghali, Johnson, and Paulusma; `arXiv:2505.08020`, lines 221-225),
sequence form for constant palette `S` of size at least `Δ + 1` (in particular
`Finset.range (G.maxDegree + 1)`). -/
theorem fjp_exists_seq {V : Type u} {α : Type v} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree)
    {S : Finset α} (hS : G.maxDegree + 1 ≤ S.card) {a b : G.Coloring α}
    (ha : a.RespectsList (fun _ ↦ S)) (hb : b.RespectsList (fun _ ↦ S))
    (hua : IsColoringUnfrozen G (fun _ ↦ S) a) (hub : IsColoringUnfrozen G (fun _ ↦ S) b) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom (fun _ ↦ S) a b seq ∧
      seq.length - 1 ≤ 10 * Fintype.card V ^ 2 :=
  connected_thm_exists_seq hconn (isPlusList_const_of_maxDegree_add_one_le hS) hΔ ha hb hua hub

/-- **Theorem `thm:fjp`** (`\widehat{C}(G, \Delta + 1)` is preconnected). -/
theorem fjp_unfrozen_preconnected {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree) :
    (unfrozenListRecoloringGraph G (fun _ ↦ Finset.range (G.maxDegree + 1))).Preconnected :=
  connected_thm_unfrozen_preconnected hconn
    (isPlusList_const_of_maxDegree_add_one_le (by simp)) hΔ

/-- **Theorem `thm:fjp`** (`\widehat{C}(G, \Delta + 1)` is connected when nonempty). -/
theorem fjp_unfrozen_connected {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree)
    (hne : ∃ a : G.Coloring ℕ, a.RespectsList (fun _ ↦ Finset.range (G.maxDegree + 1)) ∧
      IsColoringUnfrozen G (fun _ ↦ Finset.range (G.maxDegree + 1)) a) :
    (unfrozenListRecoloringGraph G (fun _ ↦ Finset.range (G.maxDegree + 1))).Connected :=
  connected_thm_unfrozen_connected hconn
    (isPlusList_const_of_maxDegree_add_one_le (by simp)) hΔ hne

/-- **Theorem `thm:fjp`** (`\widehat{C}(G, \Delta + 1)` is connected for every non-complete
connected graph `G` with `Δ ≥ 3`). -/
theorem fjp_unfrozen_connected_of_ne_top {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G ≠ ⊤) (hΔ : 3 ≤ G.maxDegree) :
    (unfrozenListRecoloringGraph G (fun _ ↦ Finset.range (G.maxDegree + 1))).Connected :=
  connected_thm_unfrozen_connected_of_ne_top hconn hne
    (isPlusList_const_of_maxDegree_add_one_le (by simp)) hΔ

/-- **Theorem `thm:fjp`** (`diam(\widehat{C}(G, \Delta + 1)) ≤ 10 * |V|^2`). -/
theorem fjp_diam_le {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree) :
    (unfrozenListRecoloringGraph G (fun _ ↦ Finset.range (G.maxDegree + 1))).diam ≤
      10 * Fintype.card V ^ 2 :=
  connected_thm_diam_le hconn (isPlusList_const_of_maxDegree_add_one_le (by simp)) hΔ

end FeghaliJohnsonPaulusma

section MainResultsSummary

universe u v

/-- **Main Results, Item 1 (Key Lemma)** (`arXiv:2505.08020`, lines 171-174):
if `G` is connected, `L` is a `+1`-list assignment, and some vertex has a `+2`-list, then
`C(G, L)` is connected and has diameter at most `(3 * |V|^2 + 5 * |V|) / 2`. -/
theorem mainResult_keyLemma {V : Type u} {α : Type v} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (hv₀ : ∃ v₀ : V, IsPlusListAt G L 2 v₀) :
    (listRecoloringGraph G L).Connected ∧
      (listRecoloringGraph G L).diam ≤ (3 * Fintype.card V ^ 2 + 5 * Fintype.card V) / 2 :=
  ⟨keyLemma_connected hconn hplus hv₀, keyLemma_diam_le hconn hplus hv₀⟩

/-- **Main Results, Item 2 (Main Theorem)** (`arXiv:2505.08020`, lines 175-178):
if `G` is connected with `Δ ≥ 3` and `L` is a `+1`-list assignment, then `\widehat{C}(G, L)` is
preconnected (and connected whenever `G ≠ ⊤`) and has diameter at most `10 * |V|^2`. -/
theorem mainResult_mainTheorem {V : Type u} {α : Type v} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (hΔ : 3 ≤ G.maxDegree) :
    (unfrozenListRecoloringGraph G L).Preconnected ∧
      (G ≠ ⊤ → (unfrozenListRecoloringGraph G L).Connected) ∧
      (unfrozenListRecoloringGraph G L).diam ≤ 10 * Fintype.card V ^ 2 :=
  ⟨connected_thm_unfrozen_preconnected hconn hplus hΔ,
    fun hne ↦ connected_thm_unfrozen_connected_of_ne_top hconn hne hplus hΔ,
    connected_thm_diam_le hconn hplus hΔ⟩

/-- **Main Results, Item 2 (full asymptotic form)** (`arXiv:2505.08020`, lines 175-180):
for any family of connected non-complete graphs `G_k` with `Δ_k ≥ 3`, `+1`-lists `L_k`, and
`Δ_k = o(n_k^{1/4})`, every `\widehat{C}(G_k, L_k)` is connected with diameter at most
`10 * n_k^2`, and the ratio of frozen to unfrozen colourings tends to `0`. -/
theorem mainResult_mainTheorem_asymptotic {V : ℕ → Type u} {α : ℕ → Type v}
    [∀ k, Fintype (V k)] (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj]
    (L : ∀ k, V k → Finset (α k))
    (hconn : ∀ k, (G k).Connected) (hne : ∀ k, G k ≠ ⊤)
    (hplus : ∀ k, IsPlusList (G k) (L k) 1) (hΔ : ∀ k, 3 ≤ (G k).maxDegree)
    (hsmall : (fun k ↦ ((G k).maxDegree : ℝ)) =o[atTop]
      (fun k ↦ (Fintype.card (V k) : ℝ) ^ ((1 : ℝ) / 4))) :
    (∀ k, (unfrozenListRecoloringGraph (G k) (L k)).Connected ∧
      (unfrozenListRecoloringGraph (G k) (L k)).diam ≤ 10 * Fintype.card (V k) ^ 2) ∧
    Tendsto
      (fun k ↦
        (Nat.card {c : (G k).Coloring (α k) //
            c.RespectsList (L k) ∧ IsColoringFrozen (G k) (L k) c} : ℝ) /
          (Nat.card {c : (G k).Coloring (α k) //
            c.RespectsList (L k) ∧ IsColoringUnfrozen (G k) (L k) c} : ℝ))
      atTop (𝓝 0) :=
  ⟨fun k ↦ ⟨connected_thm_unfrozen_connected_of_ne_top (hconn k) (hne k) (hplus k) (hΔ k),
      connected_thm_diam_le (hconn k) (hplus k) (hΔ k)⟩,
    frozen_to_unfrozen_ratio_tendsto_zero G L hconn hne hplus hsmall⟩

/-- **Main Results, Item 3 (Shattering Observation)** (`arXiv:2505.08020`, lines 181-185):
for arbitrarily large connected graphs, lowering a single list size to `deg(w)` can yield
exponentially many connected components in `\widehat{C}(G, L)`. -/
theorem mainResult_shattering (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (w : V) (L : V → Finset ℕ),
      G.Connected ∧ m + 3 ≤ Fintype.card V ∧ (L w).card = G.degree w ∧
      (∀ v : V, v ≠ w → G.degree v + 1 ≤ (L v).card) ∧
      2 ^ (Fintype.card V - 2) ≤
        Nat.card (unfrozenListRecoloringGraph G L).ConnectedComponent :=
  exists_exponential_shattering_components m

end MainResultsSummary

section NonVacuity

private def clawGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, hne⟩ | ⟨h0, hne⟩ <;> exact hne h0⟩

private instance : DecidableRel clawGraph.Adj := fun u v ↦ by
  unfold clawGraph; exact inferInstance

private def clawList : Fin 4 → Finset ℕ
  | 0 => {0, 1, 2, 3}
  | _ => {0, 1}

private def clawColorA : clawGraph.Coloring ℕ :=
  SimpleGraph.Coloring.mk (fun v ↦ if v = 0 then 2 else 0) (by
    intro u v huv
    rcases huv with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
    · simp [hne]
    · simp [hne])

private def clawColorB : clawGraph.Coloring ℕ :=
  SimpleGraph.Coloring.mk (fun v ↦ if v = 0 then 3 else 1) (by
    intro u v huv
    rcases huv with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
    · simp [hne]
    · simp [hne])

/-- Non-vacuity witness for `connected_thm_exists_seq`: the claw `K_{1,3}` with tight `+1`-lists
satisfies every hypothesis of Theorem `connected-thm` with two distinct unfrozen proper
list-colourings. -/
theorem connected_thm_nonvacuous :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (L : Fin 4 → Finset ℕ)
      (a b : G.Coloring ℕ),
      G.Connected ∧ G ≠ ⊤ ∧ 3 ≤ G.maxDegree ∧ IsPlusList G L 1 ∧
      a.RespectsList L ∧ b.RespectsList L ∧
      IsColoringUnfrozen G L a ∧ IsColoringUnfrozen G L b ∧ a ≠ b := by
  refine ⟨clawGraph, inferInstance, clawList, clawColorA, clawColorB,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases hu : u = 0
    · subst hu
      by_cases hv : v = 0
      · subst hv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hv⟩)
    · by_cases hv : v = 0
      · subst hv; exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hu⟩)
      · exact (SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hu⟩)).trans
          (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hv⟩))
  · intro htop
    have hadj : clawGraph.Adj (1 : Fin 4) 2 := by rw [htop]; decide
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · have hdeg0 : clawGraph.degree (0 : Fin 4) = 3 := by decide
    exact hdeg0 ▸ clawGraph.degree_le_maxDegree 0
  · intro v
    rw [isPlusListAt_iff]
    fin_cases v <;> decide
  · intro v
    fin_cases v <;> decide
  · intro v
    fin_cases v <;> decide
  · refine ⟨0, 3, by decide, by decide, fun u hu ↦ ?_⟩
    rcases hu with ⟨_, hne⟩ | ⟨_, hne⟩
    · change (if u = 0 then 2 else 0) ≠ 3
      simp [hne]
    · exact (hne rfl).elim
  · refine ⟨0, 2, by decide, by decide, fun u hu ↦ ?_⟩
    rcases hu with ⟨_, hne⟩ | ⟨_, hne⟩
    · change (if u = 0 then 3 else 1) ≠ 2
      simp [hne]
    · exact (hne rfl).elim
  · intro hab
    have h0 := congrArg (fun c : clawGraph.Coloring ℕ ↦ c 0) hab
    exact absurd h0 (by decide)

end NonVacuity

end

end Papers.arxiv_2505_08020
