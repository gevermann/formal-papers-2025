module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18629.ForestDependency
public import Papers.arxiv_2507_18629.StarLikeTrees

/-!
# Avoiding Trees and Star-Avoiding Witnesses

Formalizes Section 5.2 and Section 6 Case 3 of
Pitchayut Saengrungkongka, *"On $t$-intersecting Families of Spanning Trees"*
(`arXiv:2507.18629v1`), under standard Lean axioms:

1. **Non-star-like avoidance (`lem:counting_avoiding_trees` (a))**:
   `card_avoiding_trees_ge_of_not_isStarLike`,
   `card_avoiding_trees_ge_of_not_isStarLike_thousand`,
   `card_filter_avoiding_trees_ge_of_not_isStarLike`.
2. **Star-like non-star avoidance (`lem:counting_avoiding_trees` (b))**:
   `card_avoiding_trees_ge_of_isStarLike_not_isStar_explicit`,
   `card_avoiding_trees_ge_of_isStarLike_not_isStar`,
   `card_avoiding_trees_ge_of_isStarLike_not_isStar_large` (`2^19 ≤ |V|`), and `_filter_`.
3. **Section 6 Case 3 star-avoiding witnesses (lines 1008–1028)**:
   `two_le_ncard_spanningTrees_containing_inter_lt_of_isStar` (`2 ≤ t`, `3 ≤ |V| - t`) and
   `two_le_card_filter_spanningTrees_containing_inter_lt_of_isStar`.
4. **Family-difference helpers**: `ncard_inter_edgeSet_lt_of_avoiding`,
   `card_filter_spanningTrees_sdiff_ge_of_inter_lt`,
   `card_filter_spanningTrees_sdiff_ge_of_tIntersecting`,
   `card_starAt_sdiff_ge_of_tIntersecting_not_le`,
   `card_le_ncard_spanningTrees_sub_sdiff_add_filter_not`.

## Formalization Notes (`arXiv:2507.18629v1`, `tree_paper_O_n_.tex`)

- **Lines 820–821**: `12`-star-likeness bounds adjacent edge pairs and matching components have
  size up to `2`, so vertex degrees reach `n / 12 + 1` and `forestDepGraph` degrees reach
  `n / 4 + 2` rather than `n / 6`; the Bernoulli bound with `x_e = 4 / n` holds for `n ≥ 900`.
- **Lines 851–854**: joining isolated `v₀` to an arbitrary isolated `u₀` omits checking
  `u₀ v₀ ∉ T₀`; acyclicity and `¬ T₀.IsStar` yield `w ≠ v₀` with `¬ T₀.Adj v₀ w`.
- **Lines 1012–1025**: lines 1012–1013 write "$F \setminus S$" (meaning $S \setminus F$), and an
  isolated center `v` yields lifted trees sharing one edge of `S \ F`, giving `|T ∩ S| ≤ 1 < t`.
-/

public section

namespace Papers.arxiv_2507_18629

open Finset SimpleGraph

/-! ### 1. Avoiding Non-Star-Like Forests (`\label{lem:counting_avoiding_trees}` (a)) -/

section NotStarLike

private lemma bernoulli_block_le {n k r d : ℕ} (hn : 900 ≤ n) (hr : 4 * r ≤ 900)
    (hd : d ≤ k * (n / 60) + r) :
    (14 / 15 : ℝ) ^ k * (1 - 4 * (r : ℝ) / 900) ≤ (1 - 4 / (n : ℝ)) ^ d := by
  have hn900 : (900 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hbase_nn : (0 : ℝ) ≤ 1 - 4 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr (by linarith))
  have hbern : ∀ m : ℕ, 1 - 4 * (m : ℝ) / n ≤ (1 - 4 / (n : ℝ)) ^ m := fun m ↦ by
    have hb := one_add_mul_le_pow
      (by linarith [(div_le_iff₀ hn_pos).mpr (by linarith : (4 : ℝ) ≤ 2 * n)] :
        (-2 : ℝ) ≤ -(4 / n)) m
    rwa [show (1 : ℝ) + -(4 / (n : ℝ)) = 1 - 4 / n by ring,
      show (1 : ℝ) + (m : ℝ) * -(4 / (n : ℝ)) = 1 - 4 * m / n by ring] at hb
  have hq_le : (14 / 15 : ℝ) ≤ (1 - 4 / (n : ℝ)) ^ (n / 60) := by
    have h60 : (60 : ℝ) * ((n / 60 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 60
    linarith [hbern (n / 60),
      (div_le_iff₀ hn_pos).mpr (by linarith : 4 * ((n / 60 : ℕ) : ℝ) ≤ 1 / 15 * n)]
  have hr_le : 1 - 4 * (r : ℝ) / 900 ≤ (1 - 4 / (n : ℝ)) ^ r := by
    linarith [hbern r, div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 * r)
      (by norm_num) hn900]
  have hr_nn : (0 : ℝ) ≤ 1 - 4 * (r : ℝ) / 900 :=
    sub_nonneg.mpr ((div_le_one (by norm_num)).mpr (by exact_mod_cast hr))
  calc (14 / 15 : ℝ) ^ k * (1 - 4 * (r : ℝ) / 900)
      ≤ ((1 - 4 / (n : ℝ)) ^ (n / 60)) ^ k * (1 - 4 / (n : ℝ)) ^ r :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) hq_le k) hr_le hr_nn (by positivity)
    _ = (1 - 4 / (n : ℝ)) ^ (k * (n / 60) + r) := by rw [← pow_mul, mul_comm k, ← pow_add]
    _ ≤ (1 - 4 / (n : ℝ)) ^ d := pow_le_pow_of_le_one hbase_nn (sub_le_self _ (by positivity)) hd

private lemma sym2_pair_inj {α : Type*} {w y₁ y₂ : α} (h : s(w, y₁) = s(w, y₂)) : y₁ = y₂ := by
  rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma ncard_adj_edges_lt_of_not_isStarLike {V : Type*} [Fintype V]
    {T₀ : SimpleGraph V} (hnot : ¬ IsStarLike 12 T₀) {a b : V} (hab : T₀.Adj a b) :
    12 * {e ∈ T₀.edgeSet | e ≠ s(a, b) ∧ (a ∈ e ∨ b ∈ e)}.ncard < Fintype.card V := by
  have hlt : ({e ∈ T₀.edgeSet | e ≠ s(a, b) ∧ (a ∈ e ∨ b ∈ e)}.ncard : ℝ) <
      (Fintype.card V : ℝ) / 12 := by
    by_contra! hge; exact hnot (isStarLike_iff.mpr ⟨a, b, hab, by rwa [Nat.card_eq_fintype_card]⟩)
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 12), mul_comm] at hlt; exact_mod_cast hlt

private lemma ncard_edgeSet_filter_mem_eq_neighborSet {V : Type*} (G : SimpleGraph V) (w : V) :
    {e ∈ G.edgeSet | w ∈ e}.ncard = (G.neighborSet w).ncard := by
  symm
  refine Set.ncard_congr (fun y _ ↦ s(w, y)) (fun y hy ↦ ⟨hy, Sym2.mem_mk_left w y⟩)
    (fun _ _ _ _ h ↦ sym2_pair_inj h) ?_
  rintro ⟨x, y⟩ ⟨hxy, hmem⟩
  exact (Sym2.mem_iff.mp hmem).elim (fun h ↦ ⟨y, h ▸ hxy, h ▸ rfl⟩)
    (fun h ↦ ⟨x, h ▸ hxy.symm, h ▸ Sym2.eq_swap⟩)

private lemma ncard_neighborSet_le_of_not_isStarLike {V : Type*} [Fintype V]
    {T₀ : SimpleGraph V} (hnot : ¬ IsStarLike 12 T₀) (w : V) :
    12 * ((T₀.neighborSet w).ncard - 1) < Fintype.card V := by
  classical
  by_cases h0 : (T₀.neighborSet w).ncard ≤ 1
  · rw [show (T₀.neighborSet w).ncard - 1 = 0 by omega, mul_zero]
    exact Fintype.card_pos_iff.mpr ⟨w⟩
  · obtain ⟨z, hz⟩ :=
      (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (T₀.neighborSet w).ncard)
    have hlt := ncard_adj_edges_lt_of_not_isStarLike hnot hz
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr hz) (Set.toFinite _)
    rw [Set.ncard_singleton] at hdiff
    have hle : (T₀.neighborSet w \ {z}).ncard ≤
        {e ∈ T₀.edgeSet | e ≠ s(w, z) ∧ (w ∈ e ∨ z ∈ e)}.ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun y ↦ s(w, y))
        (fun y ⟨hyw, hyz⟩ ↦ ⟨hyw, fun heq ↦ (Sym2.eq_iff.mp heq).elim
          (fun h ↦ hyz h.2) (fun h ↦ hz.ne h.1), Or.inl (Sym2.mem_mk_left _ _)⟩)
        (fun _ _ _ _ h ↦ sym2_pair_inj h) (Set.toFinite _)
    omega

private lemma mem_fromEdgeSet_singleton_adj {V : Type*} {e : Sym2 V} (he : ¬ e.IsDiag)
    {a b : V} : (fromEdgeSet ({e} : Set (Sym2 V))).Adj a b ↔ s(a, b) = e := by
  rw [fromEdgeSet_adj, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hab ↦ he (h ▸ hab ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩⟩

private lemma fromEdgeSet_singleton_eq_edge {V : Type*} {u v : V} (huv : u ≠ v) :
    fromEdgeSet ({s(u, v)} : Set (Sym2 V)) = SimpleGraph.edge u v := by
  ext a b; rw [mem_fromEdgeSet_singleton_adj (by simpa [Sym2.mk_isDiag_iff] using huv),
    edge_adj, Sym2.eq_iff]
  exact ⟨fun h ↦ ⟨h, fun hab ↦ huv (by
    subst hab; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)⟩, fun h ↦ h.1⟩

private lemma avoiding_edge_prob_le {V : Type*} [Fintype V] [Nonempty V]
    {t : ℕ} {F T₀ : SimpleGraph V} (hV : 900 ≤ Fintype.card V)
    (hF : IsMatchingGraph t F) (hnot : ¬ IsStarLike 12 T₀)
    (J : Finset (Sym2 V)) (hJ : ∀ e' ∈ J, e' ∈ T₀.edgeSet)
    {e : Sym2 V} (heT₀ : e ∈ T₀.edgeSet) (heF : e ∉ F.edgeSet) :
    ({T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧ fromEdgeSet ({e} : Set (Sym2 V)) ≤ T}.ncard : ℝ) ≤
      (4 / (Fintype.card V : ℝ)) *
        (∏ _j ∈ neighborIn (forestDepGraph F (fun e' ↦ fromEdgeSet ({e'} : Set (Sym2 V)))) J e,
          (1 - 4 / (Fintype.card V : ℝ))) *
        ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) := by
  classical
  let G := forestDepGraph F (fun e' ↦ fromEdgeSet ({e'} : Set (Sym2 V)))
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using T₀.not_isDiag_of_mem_edgeSet heT₀
    have huv_notF : ¬ F.Adj u v := by simpa using heF
    have hHe := fromEdgeSet_singleton_eq_edge huv
    by_cases hreach : F.Reachable u v
    · have hemp : {T : SimpleGraph V |
          T.IsTree ∧ F ≤ T ∧ fromEdgeSet ({s(u, v)} : Set (Sym2 V)) ≤ T} = ∅ :=
        Set.eq_empty_of_forall_notMem fun T ⟨hT, hFT, hET⟩ ↦
          (by rw [hHe, isAcyclic_sup_fromEdgeSet_iff]; rintro ⟨_, h⟩
              rcases h hreach with rfl | hadj <;> [exact huv rfl; exact huv_notF hadj] :
            ¬ (F ⊔ fromEdgeSet ({s(u, v)} : Set (Sym2 V))).IsAcyclic)
            (hT.isAcyclic.anti (sup_le hFT hET))
      have h1m : (0 : ℝ) ≤ 1 - 4 / (Fintype.card V : ℝ) := sub_nonneg.mpr
        ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 4 ≤ Fintype.card V)))
      rw [hemp, Set.ncard_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ h1m))
        (Nat.cast_nonneg _)
    · have hset_eq : {T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧
          fromEdgeSet ({s(u, v)} : Set (Sym2 V)) ≤ T} =
          {T : SimpleGraph V | T.IsTree ∧ (F ⊔ SimpleGraph.edge u v) ≤ T} := by
        ext T; simp only [Set.mem_ofPred_eq, hHe, sup_le_iff]
      rw [hset_eq, ncard_spanningTrees_sup_edge_eq hF.1 hreach, prod_const]
      let cu := F.connectedComponentMk u; let cv := F.connectedComponentMk v
      have hsupp12 : ∀ c : F.ConnectedComponent, c.supp.ncard = 1 ∨ c.supp.ncard = 2 := fun c ↦ by
        have := (Set.ncard_pos (Set.toFinite _)).mpr c.nonempty_supp
        have := hF.ncard_supp_le_two c; omega
      have hpair_le : ((T₀.edgeFinset.erase s(u, v)).filter (fun e' ↦ u ∈ e' ∨ v ∈ e')).card ≤
          5 * (Fintype.card V / 60) + 4 := by
        have hlt := ncard_adj_edges_lt_of_not_isStarLike hnot (heT₀ : T₀.Adj u v)
        rw [show {e' ∈ T₀.edgeSet | e' ≠ s(u, v) ∧ (u ∈ e' ∨ v ∈ e')} =
            ↑((T₀.edgeFinset.erase s(u, v)).filter (fun e' ↦ u ∈ e' ∨ v ∈ e')) by
          ext e'; simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_erase, mem_edgeFinset]
          tauto, Set.ncard_coe_finset] at hlt; omega
      have hdeg_vert : ∀ w : V,
          (T₀.edgeFinset.filter (fun e' ↦ w ∈ e')).card ≤ 5 * (Fintype.card V / 60) + 5 :=
        fun w ↦ by
          rw [← Set.ncard_coe_finset, show (↑(T₀.edgeFinset.filter (fun e' ↦ w ∈ e')) :
              Set (Sym2 V)) = {e' ∈ T₀.edgeSet | w ∈ e'} by
            ext e'; simp only [mem_coe, mem_filter, mem_edgeFinset, Set.mem_ofPred_eq],
            ncard_edgeSet_filter_mem_eq_neighborSet]
          have := ncard_neighborSet_le_of_not_isStarLike hnot w; omega
      have hnei_sub : neighborIn G J s(u, v) ⊆
          ((T₀.edgeFinset.erase s(u, v)).filter (fun e' ↦ u ∈ e' ∨ v ∈ e')) ∪
            (cu.supp.toFinset.erase u).biUnion (fun w ↦ T₀.edgeFinset.filter (fun e' ↦ w ∈ e')) ∪
            (cv.supp.toFinset.erase v).biUnion
              (fun w ↦ T₀.edgeFinset.filter (fun e' ↦ w ∈ e')) := by
        intro e' he'; obtain ⟨he'J, hadjG⟩ := mem_neighborIn.mp he'
        obtain ⟨hne, hnotDisj⟩ := forestDepGraph_adj.mp hadjG
        have he'T₀ : e' ∈ T₀.edgeFinset := mem_edgeFinset.mpr (hJ e' he'J)
        rw [fDisjoint_iff] at hnotDisj; push Not at hnotDisj
        obtain ⟨c, ⟨a, hac, x, hax⟩, ⟨b, hbc, y, hby⟩⟩ := hnotDisj
        have hbuv : b = u ∨ b = v := by
          rw [hHe, edge_adj] at hby
          rcases hby with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
        have ha_mem : a ∈ e' := (mem_fromEdgeSet_singleton_adj
          (T₀.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he'T₀))).mp hax ▸ Sym2.mem_mk_left a x
        have hacu : ∀ {w : V}, b = w → a ∈ (F.connectedComponentMk w).supp := fun hw ↦
          (ConnectedComponent.mem_supp_iff c _).mp (hw ▸ hbc) ▸ hac
        by_cases hauv : a = u ∨ a = v
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hne, he'T₀⟩,
            hauv.elim (fun h ↦ Or.inl (h ▸ ha_mem)) (fun h ↦ Or.inr (h ▸ ha_mem))⟩))
        · push Not at hauv; rcases hbuv.elim (Or.inl ∘ hacu) (Or.inr ∘ hacu) with hau | hav
          · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨a,
              mem_erase.mpr ⟨hauv.1, Set.mem_toFinset.mpr hau⟩, mem_filter.mpr ⟨he'T₀, ha_mem⟩⟩))
          · exact mem_union_right _ (mem_biUnion.mpr ⟨a,
              mem_erase.mpr ⟨hauv.2, Set.mem_toFinset.mpr hav⟩, mem_filter.mpr ⟨he'T₀, ha_mem⟩⟩)
      have hbi_bound : ∀ (c : F.ConnectedComponent) (w : V), w ∈ c.supp →
          ((c.supp.toFinset.erase w).biUnion
            (fun z ↦ T₀.edgeFinset.filter (fun e' ↦ z ∈ e'))).card ≤
          (c.supp.ncard - 1) * (5 * (Fintype.card V / 60) + 5) := fun c w hw ↦
        card_biUnion_le.trans ((sum_le_sum fun z _ ↦ hdeg_vert z).trans_eq <| by
          rw [sum_const, smul_eq_mul, card_erase_of_mem (Set.mem_toFinset.mpr hw),
            ← Set.ncard_coe_finset, Set.coe_toFinset])
      have hcard_nei : (neighborIn G J s(u, v)).card ≤ 5 * (Fintype.card V / 60) + 4 +
          (cu.supp.ncard - 1) * (5 * (Fintype.card V / 60) + 5) +
          (cv.supp.ncard - 1) * (5 * (Fintype.card V / 60) + 5) := by
        have := (card_le_card hnei_sub).trans
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
        have := hbi_bound cu u rfl; have := hbi_bound cv v rfl; omega
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      let d := (neighborIn G J s(u, v)).card
      have hbranch : ∀ (k r : ℕ) (x : ℝ), 4 * r ≤ 900 → d ≤ k * (Fintype.card V / 60) + r →
          x ≤ (14 / 15 : ℝ) ^ k * (1 - 4 * (r : ℝ) / 900) →
          1 / (cu.supp.ncard : ℝ) + 1 / (cv.supp.ncard : ℝ) = 4 * x →
          (1 : ℝ) / (Fintype.card V : ℝ) * (1 / (cu.supp.ncard : ℝ) + 1 / (cv.supp.ncard : ℝ)) ≤
            4 / (Fintype.card V : ℝ) * (1 - 4 / (Fintype.card V : ℝ)) ^ d :=
        fun k r x hr hd hx heq ↦ by
          rw [heq, show (1 : ℝ) / (Fintype.card V : ℝ) * (4 * x) =
            4 / (Fintype.card V : ℝ) * x by ring]
          exact mul_le_mul_of_nonneg_left (hx.trans (bernoulli_block_le hV hr hd)) (by positivity)
      rcases hsupp12 cu with hcu | hcu <;> rcases hsupp12 cv with hcv | hcv <;> first
        | exact hbranch 5 4 (1 / 2) (by norm_num) (by rw [hcu, hcv] at hcard_nei; omega)
            (by norm_num) (by rw [hcu, hcv]; norm_num)
        | exact hbranch 10 9 (3 / 8) (by norm_num) (by rw [hcu, hcv] at hcard_nei; omega)
            (by norm_num) (by rw [hcu, hcv]; norm_num)
        | exact hbranch 15 14 (1 / 4) (by norm_num) (by rw [hcu, hcv] at hcard_nei; omega)
            (by norm_num) (by rw [hcu, hcv]; norm_num)

private lemma measurableSingletonClass_simpleGraph {V : Type*} [Finite V] :
    MeasurableSingletonClass (SimpleGraph V) := ⟨fun G₀ ↦ by
  rw [show ({G₀} : Set (SimpleGraph V)) = SimpleGraph.Adj ⁻¹' {G₀.Adj} by ext G; simp [adj_inj]]
  exact (measurableSet_singleton G₀.Adj).preimage SimpleGraph.measurable_adj⟩

private lemma measureReal_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (Ω₀ : Finset α) (s : Set α) [DecidablePred (· ∈ s)] :
    (MeasureTheory.Measure.uniformOfFinset Ω₀).real s =
      ((Ω₀.filter (· ∈ s)).card : ℝ) / Ω₀.card := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; congr 3; ext x; simp

/-- **`\label{lem:counting_avoiding_trees}` (a) (`900 ≤ |V|`).** When `F` is a `t`-matching graph
on `V` with `900 ≤ Fintype.card V` and `T₀` is an acyclic graph that is not `12`-star-like, at
least a `0.01` fraction of spanning trees containing `F` avoid all edges of `T₀ \ F`. -/
theorem card_avoiding_trees_ge_of_not_isStarLike {V : Type*} [Fintype V]
    {t : ℕ} {F T₀ : SimpleGraph V} (hV : 900 ≤ Fintype.card V) (hF : IsMatchingGraph t F)
    (hT₀ : T₀.IsAcyclic) (hnot : ¬ IsStarLike 12 T₀) :
    (0.01 : ℝ) * ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) ≤
      ({T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet}.ncard : ℝ) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let _ : MeasurableSingletonClass (SimpleGraph V) := measurableSingletonClass_simpleGraph
  let n : ℕ := Fintype.card V
  let Ω₀ : Finset (SimpleGraph V) := (spanningTreeFinset V).filter (fun T ↦ F ≤ T)
  obtain ⟨T₁, hT₁, hFT₁⟩ := exists_mem_spanningTreeFinset_of_isAcyclic hF.1
  have hΩ₀ : Ω₀.Nonempty := ⟨T₁, mem_filter.mpr ⟨hT₁, hFT₁⟩⟩
  let _ : MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.uniformOfFinset Ω₀) :=
    ⟨by rw [MeasureTheory.Measure.uniformOfFinset_apply]; simp only [Set.mem_univ, filter_true]
        exact ENNReal.div_self (Nat.cast_ne_zero.mpr hΩ₀.card_pos.ne') (ENNReal.natCast_ne_top _)⟩
  let P := MeasureTheory.Measure.uniformOfFinset Ω₀
  let J : Finset (Sym2 V) := T₀.edgeFinset \ F.edgeFinset
  let H : Sym2 V → SimpleGraph V := fun e ↦ fromEdgeSet ({e} : Set (Sym2 V))
  let E : Sym2 V → Set (SimpleGraph V) := fun e ↦ {T : SimpleGraph V | H e ≤ T}
  have hx : ∀ i ∈ J, (0 : ℝ) ≤ 4 / (n : ℝ) ∧ 4 / (n : ℝ) < 1 := fun _ _ ↦ by
    have : (900 : ℝ) ≤ n := by exact_mod_cast hV
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hΩ_pos : (0 : ℝ) < Ω₀.card := Nat.cast_pos.mpr hΩ₀.card_pos
  have hΩ_eq : (Ω₀.card : ℝ) = ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) := by
    exact_mod_cast card_filter_spanningTreeFinset_eq_ncard (V := V) (fun T ↦ F ≤ T)
  have hE : ∀ e ∈ J, P.real (E e) ≤
      (4 / (n : ℝ)) * ∏ j ∈ neighborIn (forestDepGraph F H) J e, (1 - 4 / (n : ℝ)) :=
    fun e heJ ↦ by
      rw [measureReal_uniformOfFinset, div_le_iff₀ hΩ_pos]
      have hfilt : ((Ω₀.filter (· ∈ E e)).card : ℝ) =
          ({T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧ H e ≤ T}.ncard : ℝ) := by
        rw [← Set.ncard_coe_finset]; congr 2; ext T
        simp [Ω₀, E, mem_spanningTreeFinset, and_assoc]
      rw [hfilt, hΩ_eq]
      exact avoiding_edge_prob_le hV hF hnot J
        (fun e' he' ↦ mem_edgeFinset.mp (mem_sdiff.mp he').1)
        (mem_edgeFinset.mp (mem_sdiff.mp heJ).1)
        (by simpa [J, mem_edgeFinset] using (mem_sdiff.mp heJ).2)
  have hlll := lopsided_lovasz_local_lemma (isNegativeDependencyGraph_forestDepGraph hF.1 H) hx hE
  rw [prod_const, measureReal_uniformOfFinset, le_div_iff₀ hΩ_pos] at hlll
  have hJ_block : J.card ≤ 60 * (n / 60) + 58 := by
    have : J.card ≤ T₀.edgeFinset.card := card_le_card sdiff_subset
    have := isAcyclic_card_edgeFinset_add_card_connectedComponent hT₀
    have : 1 ≤ Fintype.card T₀.ConnectedComponent := Fintype.card_pos
    have := Nat.div_add_mod n 60; have := Nat.mod_lt n (by decide : 0 < 60); omega
  have h01 : (0.01 : ℝ) ≤ (1 - 4 / (n : ℝ)) ^ J.card := by
    have hpow60 : (0.66 : ℝ) ^ 10 ≤ (14 / 15 : ℝ) ^ 60 := by
      rw [show (14 / 15 : ℝ) ^ 60 = ((14 / 15 : ℝ) ^ 6) ^ 10 by ring]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) 10
    exact ((by norm_num : (0.01 : ℝ) ≤ (0.66 : ℝ) ^ 10 * (1 - 4 * (58 : ℝ) / 900)).trans
      (mul_le_mul_of_nonneg_right hpow60 (by norm_num))).trans
      (bernoulli_block_le hV (by norm_num : 4 * 58 ≤ 900) hJ_block)
  have hfilt_le : ((Ω₀.filter (· ∈ ⋂ j ∈ J, (E j)ᶜ)).card : ℝ) ≤
      ({T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet}.ncard : ℝ) := by
    refine Nat.cast_le.mpr ?_; rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun T hT ↦ ?_) (Set.toFinite _)
    simp only [Ω₀, E, J, mem_coe, mem_filter, mem_spanningTreeFinset, Set.mem_iInter,
      Set.mem_compl_iff, mem_sdiff, mem_edgeFinset, Set.mem_ofPred_eq] at hT ⊢
    exact ⟨hT.1.1, hT.1.2, fun e heT₀ heF heT ↦
      hT.2 e ⟨heT₀, heF⟩ (by rw [fromEdgeSet_le]; rintro _ ⟨rfl, _⟩; exact heT)⟩
  rw [← hΩ_eq]
  exact (mul_le_mul_of_nonneg_right h01 hΩ_pos.le).trans (hlll.trans hfilt_le)

/-- **`\label{lem:counting_avoiding_trees}` (a) (`1000 ≤ |V|`).** -/
theorem card_avoiding_trees_ge_of_not_isStarLike_thousand {V : Type*} [Fintype V]
    {t : ℕ} {F T₀ : SimpleGraph V} (hV : 1000 ≤ Fintype.card V) (hF : IsMatchingGraph t F)
    (hT₀ : T₀.IsAcyclic) (hnot : ¬ IsStarLike 12 T₀) :
    (0.01 : ℝ) * ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) ≤
      ({T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet}.ncard : ℝ) :=
  card_avoiding_trees_ge_of_not_isStarLike (by omega) hF hT₀ hnot

/-- `Finset`-card form of `card_avoiding_trees_ge_of_not_isStarLike`. -/
theorem card_filter_avoiding_trees_ge_of_not_isStarLike {V : Type*} [Fintype V]
    {t : ℕ} {F T₀ : SimpleGraph V} (hV : 900 ≤ Fintype.card V) (hF : IsMatchingGraph t F)
    (hT₀ : T₀.IsAcyclic) (hnot : ¬ IsStarLike 12 T₀)
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)]
    [DecidablePred (fun T : SimpleGraph V ↦
      F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)] :
    (0.01 : ℝ) * (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).card : ℝ) ≤
      (((spanningTreeFinset V).filter (fun T ↦ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)).card : ℝ) := by
  rw [card_filter_spanningTreeFinset_eq_ncard, card_filter_spanningTreeFinset_eq_ncard]
  exact card_avoiding_trees_ge_of_not_isStarLike hV hF hT₀ hnot

end NotStarLike

/-! ### 2. Avoiding Star-Like Non-Star Forests (`\label{lem:counting_avoiding_trees}` (b)) -/

section StarLikeNotStar

private lemma ncard_edgeSet_eq_induce_add_neighborSet {V : Type*} [Finite V]
    (G : SimpleGraph V) (v₀ : V) :
    G.edgeSet.ncard = (G.induce ({v₀}ᶜ : Set V)).edgeSet.ncard + (G.neighborSet v₀).ncard := by
  let E₁ : Set (Sym2 V) := {e ∈ G.edgeSet | v₀ ∉ e}
  let E₂ : Set (Sym2 V) := {e ∈ G.edgeSet | v₀ ∈ e}
  have hE₁ : (G.induce ({v₀}ᶜ : Set V)).edgeSet.ncard = E₁.ncard := by
    refine Set.ncard_congr (fun e _ ↦ Sym2.map Subtype.val e) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_
    · intro e he; induction e using Sym2.ind with
      | _ x y => exact ⟨he, fun h ↦
          (Sym2.mem_iff.mp h).elim (fun h' ↦ x.2 h'.symm) (fun h' ↦ y.2 h'.symm)⟩
    · rintro e ⟨he, hnot⟩; induction e using Sym2.ind with
      | _ x y => exact ⟨s(⟨x, fun h ↦ hnot (h ▸ Sym2.mem_mk_left x y)⟩,
          ⟨y, fun h ↦ hnot (h ▸ Sym2.mem_mk_right x y)⟩), he, rfl⟩
  have hunion : G.edgeSet = E₁ ∪ E₂ := by
    ext e; simp only [E₁, E₂, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hE₁, ncard_edgeSet_filter_mem_eq_neighborSet]

private lemma not_isStar_induce_compl_of_two_le {W : Type*} [Finite W] [Nonempty W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsAcyclic) {v₀ : W} (hdeg : 2 ≤ (T₀.neighborSet v₀).ncard) :
    ¬ (T₀.induce ({v₀}ᶜ : Set W)).IsStar := by
  classical
  rintro ⟨r, hr⟩
  have hedge_ind := (hr ▸ isTree_starGraph r).ncard_edgeSet_add_one
  have hcard_sub : Nat.card ↥({v₀}ᶜ : Set W) = Nat.card W - 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]
  have hadd := ncard_edgeSet_eq_induce_add_neighborSet T₀ v₀
  have hcc := hT₀.ncard_edgeSet_add_card_connectedComponent
  have hpos : 1 ≤ Nat.card T₀.ConnectedComponent := Nat.card_pos; omega

private lemma attachLeaf_avoiding_step {W : Type*} [Fintype W] (hW : 900 ≤ Fintype.card W)
    {t : ℕ} {F T₀ : SimpleGraph W} (hF : IsMatchingGraph t F) (hT₀ : T₀.IsAcyclic)
    (hnot_star : ¬ T₀.IsStar) (hstar : IsStarLike 12 T₀) :
    ∃ (v₀ : W) (t' : ℕ),
      t' ≤ t ∧ Fintype.card W + 24 ≤ 24 * (T₀.neighborSet v₀).ncard ∧
      IsMatchingGraph t' (F.induce ({v₀}ᶜ : Set W)) ∧ (T₀.induce ({v₀}ᶜ : Set W)).IsAcyclic ∧
      ¬ (T₀.induce ({v₀}ᶜ : Set W)).IsStar ∧ T₀.edgeSet.ncard =
        (T₀.induce ({v₀}ᶜ : Set W)).edgeSet.ncard + (T₀.neighborSet v₀).ncard ∧
      {T' : SimpleGraph ↥({v₀}ᶜ : Set W) | T'.IsTree ∧ F.induce ({v₀}ᶜ : Set W) ≤ T' ∧
        ∀ e, e ∈ (T₀.induce ({v₀}ᶜ : Set W)).edgeSet →
          e ∉ (F.induce ({v₀}ᶜ : Set W)).edgeSet → e ∉ T'.edgeSet}.ncard ≤
        {T : SimpleGraph W | T.IsTree ∧ F ≤ T ∧
          ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet}.ncard := by
  classical
  have _ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hstar.exists_ncard_neighborSet_ge_add_one
  rw [Nat.card_eq_fintype_card] at hv₀
  have hv₀_nat : Fintype.card W + 24 ≤ 24 * (T₀.neighborSet v₀).ncard := by exact_mod_cast
    (by linarith : (Fintype.card W : ℝ) + 24 ≤ 24 * ((T₀.neighborSet v₀).ncard : ℝ))
  let F' := F.induce ({v₀}ᶜ : Set W); let T' := T₀.induce ({v₀}ᶜ : Set W)
  have hF_add := ncard_edgeSet_eq_induce_add_neighborSet F v₀
  have hF'_match : IsMatchingGraph F'.edgeSet.ncard F' := isMatchingGraph_iff.mpr
    ⟨hF.1.induce _, rfl, fun x ↦ (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hy ↦ hy)
      (fun _ _ _ _ h ↦ Subtype.ext h) (Set.toFinite _)).trans (hF.2.2 x.1)⟩
  have hlift : ∃ w : W, w ≠ v₀ ∧ (F.Adj v₀ w ∨ (∀ u : W, ¬ F.Adj v₀ u) ∧ ¬ T₀.Adj v₀ w) := by
    by_cases hadj : ∃ u : W, F.Adj v₀ u
    · obtain ⟨u, hu⟩ := hadj; exact ⟨u, hu.ne', Or.inl hu⟩
    · push Not at hadj
      have hnot_le : ¬ (starGraph v₀ ≤ T₀) := fun hle ↦ hnot_star ⟨v₀,
        ((maximal_isAcyclic_iff_isTree.mpr (isTree_starGraph v₀)).eq_of_le hT₀ hle).symm⟩
      rw [le_iff_adj] at hnot_le; push Not at hnot_le
      obtain ⟨a, b, hstar_ab, hnot_ab⟩ := hnot_le; rw [starGraph_adj] at hstar_ab
      rcases hstar_ab.2 with rfl | rfl
      · exact ⟨b, hstar_ab.1.symm, Or.inr ⟨hadj, hnot_ab⟩⟩
      · exact ⟨a, hstar_ab.1, Or.inr ⟨hadj, fun h ↦ hnot_ab h.symm⟩⟩
  obtain ⟨w, hw, hw_prop⟩ := hlift
  have hcard_le : {S : SimpleGraph ↥({v₀}ᶜ : Set W) | S.IsTree ∧ F' ≤ S ∧
        ∀ e, e ∈ T'.edgeSet → e ∉ F'.edgeSet → e ∉ S.edgeSet}.ncard ≤
      {T : SimpleGraph W | T.IsTree ∧ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet}.ncard := by
    refine Set.ncard_le_ncard_of_injOn (attachLeaf v₀ w) ?_ ?_ (Set.toFinite _)
    · rintro S ⟨hS_tree, hFS, hS_avoid⟩
      refine ⟨hS_tree.attachLeaf hw, fun x y hFxy ↦ ?_, fun e heT₀ heF heS ↦ ?_⟩
      · have hadj_v₀ : ∀ z, F.Adj v₀ z → (attachLeaf v₀ w S).Adj v₀ z := fun z hFz ↦ by
          rcases hw_prop with hFw | ⟨hiso, _⟩
          · have hzw : z = w := by
              by_contra hne
              have hsub : ({z, w} : Set W) ⊆ F.neighborSet v₀ := by
                rintro a (rfl | rfl) <;> [exact hFz; exact hFw]
              have := Set.ncard_le_ncard hsub (Set.toFinite _)
              rw [Set.ncard_pair hne] at this; have := hF.2.2 v₀; omega
            subst z; exact (attachLeaf_adj_left v₀ w S w).mpr ⟨rfl, hw.symm⟩
          · exact (hiso z hFz).elim
        by_cases hx : x = v₀
        · subst x; exact hadj_v₀ y hFxy
        · by_cases hy : y = v₀
          · subst y; exact (hadj_v₀ x hFxy.symm).symm
          · exact (attachLeaf_adj_coe v₀ w S ⟨x, hx⟩ ⟨y, hy⟩).mpr (hFS hFxy)
      · induction e using Sym2.ind with
        | _ x y =>
          have hnot_v₀ : ∀ z, T₀.Adj v₀ z → ¬ F.Adj v₀ z →
              ¬ (attachLeaf v₀ w S).Adj v₀ z := fun z hTz hFz hSz ↦ by
            have hzw : z = w := ((attachLeaf_adj_left v₀ w S z).mp hSz).1
            subst z; exact hw_prop.elim (fun hFw ↦ hFz hFw) (fun h ↦ h.2 hTz)
          by_cases hx : x = v₀
          · subst x; exact hnot_v₀ y heT₀ heF heS
          · by_cases hy : y = v₀
            · subst y; exact hnot_v₀ x (heT₀ : T₀.Adj x v₀).symm (fun h ↦ heF h.symm) heS.symm
            · exact hS_avoid s(⟨x, hx⟩, ⟨y, hy⟩) heT₀ heF
                ((attachLeaf_adj_coe v₀ w S ⟨x, hx⟩ ⟨y, hy⟩).mp heS)
    · rintro S₁ _ S₂ _ hEq; ext ⟨a, ha⟩ ⟨b, hb⟩
      exact (attachLeaf_adj_coe v₀ w S₁ ⟨a, ha⟩ ⟨b, hb⟩).symm.trans
        ((by rw [hEq] : (attachLeaf v₀ w S₁).Adj a b ↔ (attachLeaf v₀ w S₂).Adj a b).trans
          (attachLeaf_adj_coe v₀ w S₂ ⟨a, ha⟩ ⟨b, hb⟩))
  have ht'_le : F'.edgeSet.ncard ≤ t := by
    have h1 := hF.2.1; have h2 : F.edgeSet.ncard = F'.edgeSet.ncard + _ := hF_add; omega
  exact ⟨v₀, F'.edgeSet.ncard, ht'_le, hv₀_nat, hF'_match, hT₀.induce _,
    not_isStar_induce_compl_of_two_le hT₀ (by omega),
    ncard_edgeSet_eq_induce_add_neighborSet T₀ v₀, hcard_le⟩

private lemma avoiding_inductive_loop {n t : ℕ} (hn : 1000 ≤ n) :
    ∀ (m k : ℕ), k + m = 24 → ∀ {W : Type*} [Fintype W] {t' : ℕ} {F T₀ : SimpleGraph W},
      Fintype.card W + k = n → t' ≤ t → IsMatchingGraph t' F → T₀.IsAcyclic → ¬ T₀.IsStar →
      24 * T₀.edgeSet.ncard + k * (n + 1) ≤ 24 * (n - 1) →
      (0.01 : ℝ) * ((n - 24 : ℕ) : ℝ) ^ (n - t - 26) ≤
        ({T : SimpleGraph W | T.IsTree ∧ F ≤ T ∧
          ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet}.ncard : ℝ) := by
  intro m; induction m with
  | zero => intro k hk W _ t' F T₀ _ _ _ _ _ hinv; have : k = 24 := by omega
            subst k; exfalso; omega
  | succ m ih =>
    intro k hk W _ t' F T₀ hWk ht' hF hT₀ hnot_star hinv
    classical
    have hW_ge : 900 ≤ Fintype.card W := by omega
    have _ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    by_cases hstar : IsStarLike 12 T₀
    · obtain ⟨v₀, t'', ht''_le, hv₀_nat, hF', hT', hT'_not, hT_add, hcard_le⟩ :=
        attachLeaf_avoiding_step hW_ge hF hT₀ hnot_star hstar
      let _ : Fintype ↥({v₀}ᶜ : Set W) := Fintype.ofFinite _
      have hW'_card : Fintype.card ↥({v₀}ᶜ : Set W) + (k + 1) = n := by
        have hnc : Fintype.card ↥({v₀}ᶜ : Set W) = Fintype.card W - 1 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
            Set.ncard_singleton, Nat.card_eq_fintype_card]
        omega
      have hinv' : 24 * (T₀.induce ({v₀}ᶜ : Set W)).edgeSet.ncard + (k + 1) * (n + 1) ≤
          24 * (n - 1) := by
        have : n + 1 ≤ 24 * (T₀.neighborSet v₀).ncard := by omega
        nlinarith [hT_add]
      exact (ih (k + 1) (by omega) hW'_card (ht''_le.trans ht') hF' hT' hT'_not hinv').trans
        (by exact_mod_cast hcard_le)
    · have ha := card_avoiding_trees_ge_of_not_isStarLike hW_ge hF hT₀ hstar
      rw [card_spanningTrees_containing_of_isMatchingGraph hF] at ha
      have h2t' := hF.two_mul_le_card
      rw [show (Fintype.card W : ℤ) - (t' : ℤ) - 2 = ((Fintype.card W - t' - 2 : ℕ) : ℤ) by omega,
        zpow_natCast] at ha
      have hbase_le : ((n - 24 : ℕ) : ℝ) ≤ Fintype.card W := by
        exact_mod_cast (by omega : n - 24 ≤ Fintype.card W)
      have h1_W : (1 : ℝ) ≤ Fintype.card W :=
        (by exact_mod_cast (by omega : 1 ≤ n - 24) : (1 : ℝ) ≤ ((n - 24 : ℕ) : ℝ)).trans hbase_le
      have hprod : ((n - 24 : ℕ) : ℝ) ^ (n - t - 26) ≤
          (2 : ℝ) ^ t' * (Fintype.card W : ℝ) ^ (Fintype.card W - t' - 2) :=
        ((pow_le_pow_left₀ (by positivity) hbase_le _).trans
          (pow_le_pow_right₀ h1_W (by omega : n - t - 26 ≤ Fintype.card W - t' - 2))).trans
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
      exact (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans ha

/-- **`\label{lem:counting_avoiding_trees}` (b) (explicit `(n - 24)^{n - t - 26}` form).** -/
theorem card_avoiding_trees_ge_of_isStarLike_not_isStar_explicit {V : Type*} [Fintype V]
    {t : ℕ} {F T₀ : SimpleGraph V} (hV : 1000 ≤ Fintype.card V) (hF : IsMatchingGraph t F)
    (hT₀ : T₀.IsAcyclic) (hstar : IsStarLike 12 T₀) (hnot : ¬ T₀.IsStar) :
    (0.01 : ℝ) * ((Fintype.card V - 24 : ℕ) : ℝ) ^ (Fintype.card V - t - 26) ≤
      ({T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet}.ncard : ℝ) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcc := hT₀.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcc
  have hpos : 1 ≤ Fintype.card T₀.ConnectedComponent := Fintype.card_pos
  obtain ⟨v₀, t', ht'_le, hv₀_nat, hF', hT', hT'_not, hT_add, hcard_le⟩ :=
    attachLeaf_avoiding_step (le_trans (by norm_num) hV) hF hT₀ hnot hstar
  let _ : Fintype ↥({v₀}ᶜ : Set V) := Fintype.ofFinite _
  have hW'_card : Fintype.card ↥({v₀}ᶜ : Set V) + 1 = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
      Set.ncard_singleton, Nat.card_eq_fintype_card]
    omega
  have hinv' : 24 * (T₀.induce ({v₀}ᶜ : Set V)).edgeSet.ncard + 1 * (Fintype.card V + 1) ≤
      24 * (Fintype.card V - 1) := by
    have : Fintype.card V + 1 ≤ 24 * (T₀.neighborSet v₀).ncard := by omega
    omega
  exact (avoiding_inductive_loop (n := Fintype.card V) (t := t) hV 23 1 rfl hW'_card ht'_le hF'
    hT' hT'_not hinv').trans (by exact_mod_cast hcard_le)

private lemma rpow_sub_twentyFour_le {n t k : ℕ} (hn : 1000 ≤ n) (h2t : 2 * t ≤ n)
    (hk : 100 * (3 : ℝ) ^ 24 ≤ ((n - 24 : ℕ) : ℝ) ^ k) :
    (n : ℝ) ^ (n - t - (26 + k)) ≤ (0.01 : ℝ) * ((n - 24 : ℕ) : ℝ) ^ (n - t - 26) := by
  let m := n - t - (26 + k)
  have hn24_pos : (0 : ℝ) < ((n - 24 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 24)
  have hn24_real : ((n - 24 : ℕ) : ℝ) = (n : ℝ) - 24 := Nat.cast_sub (by omega)
  have hdiv_ge1 : (1 : ℝ) ≤ (n : ℝ) / ((n - 24 : ℕ) : ℝ) := by
    rw [one_le_div hn24_pos, hn24_real]; linarith
  have hdiv_eq : (n : ℝ) / ((n - 24 : ℕ) : ℝ) = 1 + 24 / ((n - 24 : ℕ) : ℝ) := by
    rw [hn24_real]; field_simp [show (n : ℝ) - 24 ≠ 0 by linarith [hn24_real]]; ring
  have hexp_lt3 : Real.exp 1 < 3 := by
    have h2 := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))] : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ))) 6
    rw [← Real.exp_nat_mul, show (6 : ℕ) * -(1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at h2
    have hm := mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by norm_num : (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6) h2) (Real.exp_pos 1)
    rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hm; linarith
  have hexp_le : (1 + 24 / ((n - 24 : ℕ) : ℝ)) ^ (n - 24) ≤ (3 : ℝ) ^ 24 := by
    have hpow := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (24 / ((n - 24 : ℕ) : ℝ))] :
        1 + 24 / ((n - 24 : ℕ) : ℝ) ≤ Real.exp (24 / ((n - 24 : ℕ) : ℝ))) (n - 24)
    rw [← Real.exp_nat_mul, show ((n - 24 : ℕ) : ℝ) * (24 / ((n - 24 : ℕ) : ℝ)) =
      ((24 : ℕ) : ℝ) * 1 by field_simp [hn24_pos.ne']; ring, Real.exp_nat_mul] at hpow
    exact hpow.trans (pow_le_pow_left₀ (Real.exp_pos 1).le hexp_lt3.le 24)
  have hratio := (pow_le_pow_right₀ hdiv_ge1 (by omega : m ≤ n - 24)).trans (hdiv_eq ▸ hexp_le)
  rcases show m + k = n - t - 26 ∨ n - t < 26 + k by omega with hsum | hlt
  · calc (n : ℝ) ^ m = ((n : ℝ) / ((n - 24 : ℕ) : ℝ)) ^ m * ((n - 24 : ℕ) : ℝ) ^ m := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn24_pos.ne')]
      _ ≤ (3 : ℝ) ^ 24 * ((n - 24 : ℕ) : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (0.01 : ℝ) * (100 * (3 : ℝ) ^ 24) * ((n - 24 : ℕ) : ℝ) ^ m := by ring
      _ ≤ (0.01 : ℝ) * ((n - 24 : ℕ) : ℝ) ^ k * ((n - 24 : ℕ) : ℝ) ^ m := by gcongr
      _ = (0.01 : ℝ) * ((n - 24 : ℕ) : ℝ) ^ (n - t - 26) := by
          rw [← hsum, mul_assoc, ← pow_add, add_comm]
  · change (n : ℝ) ^ m ≤ _; rw [show m = 0 by omega, pow_zero]
    have h976 : (976 : ℝ) ≤ ((n - 24 : ℕ) : ℝ) := by exact_mod_cast (by omega : 976 ≤ n - 24)
    have hpow_1 : (100 : ℝ) ≤ ((n - 24 : ℕ) : ℝ) ^ (n - t - 26) :=
      ((by norm_num : (100 : ℝ) ≤ 976 ^ 1).trans (pow_le_pow_left₀ (by norm_num) h976 1)).trans
        (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ n - t - 26))
    linarith

private lemma card_avoiding_trees_ge_of_rpow {V : Type*} [Fintype V] {t k : ℕ}
    {F T₀ : SimpleGraph V} (hV : 1000 ≤ Fintype.card V) (hF : IsMatchingGraph t F)
    (hT₀ : T₀.IsAcyclic) (hstar : IsStarLike 12 T₀) (hnot : ¬ T₀.IsStar)
    (hk : 100 * (3 : ℝ) ^ 24 ≤ ((Fintype.card V - 24 : ℕ) : ℝ) ^ k) :
    (Fintype.card V : ℝ) ^ (Fintype.card V - t - (26 + k) : ℕ) ≤
      ({T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet}.ncard : ℝ) :=
  (rpow_sub_twentyFour_le hV hF.two_mul_le_card hk).trans
    (card_avoiding_trees_ge_of_isStarLike_not_isStar_explicit hV hF hT₀ hstar hnot)

/-- **`\label{lem:counting_avoiding_trees}` (b) (`1000 ≤ |V|`).** -/
theorem card_avoiding_trees_ge_of_isStarLike_not_isStar {V : Type*} [Fintype V]
    {t : ℕ} {F T₀ : SimpleGraph V} (hV : 1000 ≤ Fintype.card V) (hF : IsMatchingGraph t F)
    (hT₀ : T₀.IsAcyclic) (hstar : IsStarLike 12 T₀) (hnot : ¬ T₀.IsStar) :
    (Fintype.card V : ℝ) ^ (Fintype.card V - t - 100 : ℕ) ≤
      ({T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet}.ncard : ℝ) :=
  card_avoiding_trees_ge_of_rpow hV hF hT₀ hstar hnot (k := 74)
    ((by norm_num : 100 * (3 : ℝ) ^ 24 ≤ (976 : ℝ) ^ 5).trans
      ((pow_le_pow_right₀ (by norm_num) (by decide : 5 ≤ 74)).trans (pow_le_pow_left₀
        (by positivity) (by exact_mod_cast (by omega : 976 ≤ Fintype.card V - 24)) 74)))

/-- **`\label{lem:counting_avoiding_trees}` (b) (`2 ^ 19 ≤ |V|`, sharper `n - t - 40` bound).** -/
theorem card_avoiding_trees_ge_of_isStarLike_not_isStar_large {V : Type*} [Fintype V]
    {t : ℕ} {F T₀ : SimpleGraph V} (hV : 2 ^ 19 ≤ Fintype.card V) (hF : IsMatchingGraph t F)
    (hT₀ : T₀.IsAcyclic) (hstar : IsStarLike 12 T₀) (hnot : ¬ T₀.IsStar) :
    (Fintype.card V : ℝ) ^ (Fintype.card V - t - 40 : ℕ) ≤
      ({T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet}.ncard : ℝ) :=
  card_avoiding_trees_ge_of_rpow (le_trans (by norm_num) hV) hF hT₀ hstar hnot (k := 14)
    ((by norm_num : 100 * (3 : ℝ) ^ 24 ≤ (524264 : ℝ) ^ 3).trans
      ((pow_le_pow_right₀ (by norm_num) (by decide : 3 ≤ 14)).trans (pow_le_pow_left₀
        (by positivity) (by exact_mod_cast (by omega : 524264 ≤ Fintype.card V - 24)) 14)))

/-- `Finset`-card form of `card_avoiding_trees_ge_of_isStarLike_not_isStar`. -/
theorem card_filter_avoiding_trees_ge_of_isStarLike_not_isStar {V : Type*} [Fintype V]
    {t : ℕ} {F T₀ : SimpleGraph V} (hV : 1000 ≤ Fintype.card V) (hF : IsMatchingGraph t F)
    (hT₀ : T₀.IsAcyclic) (hstar : IsStarLike 12 T₀) (hnot : ¬ T₀.IsStar)
    [DecidablePred (fun T : SimpleGraph V ↦
      F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)] :
    (Fintype.card V : ℝ) ^ (Fintype.card V - t - 100 : ℕ) ≤
      (((spanningTreeFinset V).filter (fun T ↦ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)).card : ℝ) := by
  rw [card_filter_spanningTreeFinset_eq_ncard]
  exact card_avoiding_trees_ge_of_isStarLike_not_isStar hV hF hT₀ hstar hnot

/-- `Finset`-card form of `card_avoiding_trees_ge_of_isStarLike_not_isStar_large`. -/
theorem card_filter_avoiding_trees_ge_of_isStarLike_not_isStar_large {V : Type*} [Fintype V]
    {t : ℕ} {F T₀ : SimpleGraph V} (hV : 2 ^ 19 ≤ Fintype.card V) (hF : IsMatchingGraph t F)
    (hT₀ : T₀.IsAcyclic) (hstar : IsStarLike 12 T₀) (hnot : ¬ T₀.IsStar)
    [DecidablePred (fun T : SimpleGraph V ↦
      F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)] :
    (Fintype.card V : ℝ) ^ (Fintype.card V - t - 40 : ℕ) ≤
      (((spanningTreeFinset V).filter (fun T ↦ F ≤ T ∧
        ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)).card : ℝ) := by
  rw [card_filter_spanningTreeFinset_eq_ncard]
  exact card_avoiding_trees_ge_of_isStarLike_not_isStar_large hV hF hT₀ hstar hnot

end StarLikeNotStar

/-! ### 3. Star-Avoiding Two-Tree Witness (Section 6 Case 3) -/

section StarAvoidingWitness

private lemma ncard_inter_starGraph_le {V : Type*} [Finite V] (T : SimpleGraph V) (r : V) :
    (T.edgeSet ∩ (starGraph r).edgeSet).ncard ≤ (T.neighborSet r).ncard := by
  have hsub : T.edgeSet ∩ (starGraph r).edgeSet ⊆ (fun y ↦ s(r, y)) '' T.neighborSet r := by
    rintro e ⟨heT, heS⟩; induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, starGraph_adj] at heS
      rcases heS.2 with rfl | rfl
      · exact ⟨y, heT, rfl⟩
      · exact ⟨x, (heT : T.Adj x y).symm, Sym2.eq_swap⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

private lemma liftStar_isTree_and_le {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (rep : F.ConnectedComponent → V) (hrep : ∀ c, rep c ∈ c.supp)
    (c₀ : F.ConnectedComponent) :
    let T := liftForestGraph F (starGraph c₀) (fun c _ ↦ ⟨rep c, hrep c⟩)
    T.IsTree ∧ F ≤ T := by
  classical
  have _ : Nonempty V := ⟨rep c₀⟩
  let φ : (c : F.ConnectedComponent) → (starGraph c₀).neighborSet c → c.supp :=
    fun c _ ↦ ⟨rep c, hrep c⟩
  let T := liftForestGraph F (starGraph c₀) φ
  have hFT : F ≤ T := fun _ _ h ↦ liftForestGraph_adj.mpr (Or.inl h)
  have hmk : ∀ c, F.connectedComponentMk (rep c) = c := fun c ↦
    (ConnectedComponent.mem_supp_iff _ _).mp (hrep c)
  have hadj_rep : ∀ {a b : F.ConnectedComponent}, (starGraph c₀).Adj a b →
      T.Adj (rep a) (rep b) := fun hab ↦ liftForestGraph_adj.mpr
    (Or.inr ⟨by simpa only [hmk] using hab, by simp [φ, hmk _], by simp [φ, hmk _]⟩)
  have hconn : T.Connected := ⟨fun u v ↦ by
    have hr : ∀ x : V, T.Reachable (rep c₀) x := fun x ↦ by
      by_cases hx : F.connectedComponentMk x = c₀
      · exact (ConnectedComponent.reachable_of_mem_supp c₀ (hrep c₀) (hx ▸ rfl)).mono hFT
      · exact (hadj_rep (starGraph_center_adj (Ne.symm hx))).reachable.trans
          ((ConnectedComponent.reachable_of_mem_supp _ (hrep _) rfl).mono hFT)
    exact (hr u).symm.trans (hr v)⟩
  have hdiff_sub : T.edgeSet \ F.edgeSet ⊆
      (fun c ↦ s(rep c₀, rep c)) '' ({c₀}ᶜ : Set F.ConnectedComponent) := by
    rintro e ⟨heT, hnotF⟩; induction e using Sym2.ind with
    | _ u v =>
      rcases liftForestGraph_adj.mp heT with hFuv | ⟨hS, hu, hv⟩
      · exact (hnotF hFuv).elim
      · dsimp only [φ] at hu hv; rw [starGraph_adj] at hS
        rcases hS.2 with hc₀ | hc₀
        · exact ⟨_, hc₀ ▸ hS.1.symm, by dsimp only at hc₀ ⊢; rw [← hc₀, ← hu, ← hv]⟩
        · exact ⟨_, hc₀ ▸ hS.1, by dsimp only at hc₀ ⊢; rw [← hc₀, ← hu, ← hv, Sym2.eq_swap]⟩
  have hdiff_le : (T.edgeSet \ F.edgeSet).ncard ≤ Nat.card F.ConnectedComponent - 1 :=
    (Set.ncard_le_ncard hdiff_sub (Set.toFinite _)).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_compl, Set.ncard_singleton]))
  have hadd_T := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hFT) (Set.toFinite _)
  have hconn_le := hconn.card_vert_le_card_edgeSet_add_one
  have hcc := hF.ncard_edgeSet_add_card_connectedComponent
  have hposC : 1 ≤ Nat.card F.ConnectedComponent := Nat.card_pos
  rw [Nat.card_coe_set_eq] at hconn_le
  have hedge_eq : Nat.card T.edgeSet + 1 = Nat.card V := by rw [Nat.card_coe_set_eq]; omega
  exact ⟨isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ hconn u v⟩, hedge_eq⟩, hFT⟩

private lemma liftStar_ne_of_ne {V : Type*} [Finite V] {F : SimpleGraph V}
    (hC3 : 3 ≤ Nat.card F.ConnectedComponent)
    (rep : F.ConnectedComponent → V) (hrep : ∀ c, rep c ∈ c.supp)
    {c₁ c₂ : F.ConnectedComponent} (hc₁₂ : c₁ ≠ c₂) :
    liftForestGraph F (starGraph c₁) (fun c _ ↦ ⟨rep c, hrep c⟩) ≠
      liftForestGraph F (starGraph c₂) (fun c _ ↦ ⟨rep c, hrep c⟩) := by
  classical
  let _ := Fintype.ofFinite F.ConnectedComponent
  have hC3' : 3 ≤ Fintype.card F.ConnectedComponent := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨c₃, _, hc₃⟩ := not_subset.mp fun (hsub : (univ : Finset F.ConnectedComponent) ⊆
      {c₁, c₂}) ↦ by
    have hle := (card_le_card hsub).trans card_le_two; rw [card_univ] at hle; omega
  simp only [mem_insert, mem_singleton, not_or] at hc₃
  have hmk : ∀ c, F.connectedComponentMk (rep c) = c := fun c ↦
    (ConnectedComponent.mem_supp_iff _ _).mp (hrep c)
  intro hEq
  have hadj1 : (liftForestGraph F (starGraph c₁)
      (fun c _ ↦ ⟨rep c, hrep c⟩)).Adj (rep c₁) (rep c₃) :=
    liftForestGraph_adj.mpr (Or.inr
      ⟨by simpa only [hmk] using starGraph_center_adj (Ne.symm hc₃.1),
        by simp [hmk c₁], by simp [hmk c₃]⟩)
  rw [hEq, liftForestGraph_adj] at hadj1
  rcases hadj1 with hFadj | ⟨hS, _⟩
  · have hs := ConnectedComponent.sound hFadj.reachable
    rw [hmk c₁, hmk c₃] at hs; exact hc₃.1 hs.symm
  · rw [hmk c₁, hmk c₃, starGraph_adj] at hS
    rcases hS.2 with rfl | rfl <;> [exact hc₁₂ rfl; exact hc₃.2 rfl]

/-- **Section 6 Case 3 star-avoiding witness**: when `2 ≤ t`, `3 ≤ Fintype.card V - t`, `F` is a
`t`-matching graph, and `S` is a star graph on `V`, there exist at least two spanning trees `T`
containing `F` and meeting `S` in fewer than `t` edges. -/
theorem two_le_ncard_spanningTrees_containing_inter_lt_of_isStar {V : Type*} [Fintype V]
    {t : ℕ} {F S : SimpleGraph V} (ht : 2 ≤ t) (hVt : 3 ≤ Fintype.card V - t)
    (hF : IsMatchingGraph t F) (hS : S.IsStar) :
    2 ≤ {T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧ (T.edgeSet ∩ S.edgeSet).ncard < t}.ncard := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, rfl⟩ := SimpleGraph.isStar_iff.mp hS
  let cr := F.connectedComponentMk r
  have hC3 : 3 ≤ Nat.card F.ConnectedComponent := by
    have hcc := hF.1.ncard_edgeSet_add_card_connectedComponent
    rw [Nat.card_eq_fintype_card (α := V), hF.2.1] at hcc; omega
  have hC3' : 3 ≤ Fintype.card F.ConnectedComponent := by rwa [← Nat.card_eq_fintype_card]
  have hpair_trees : ∀ (c₁ c₂ : F.ConnectedComponent), c₁ ≠ c₂ →
      ∀ (rep : F.ConnectedComponent → V) (hrep : ∀ c, rep c ∈ c.supp),
      (∀ {c₀}, (c₀ = c₁ ∨ c₀ = c₂) → ((liftForestGraph F (starGraph c₀)
        (fun c _ ↦ ⟨rep c, hrep c⟩)).neighborSet r).ncard ≤ 1) →
      2 ≤ {T : SimpleGraph V | T.IsTree ∧ F ≤ T ∧
        (T.edgeSet ∩ (starGraph r).edgeSet).ncard < t}.ncard := by
    intro c₁ c₂ hc₁₂ rep hrep hdeg
    have hT₁ := liftStar_isTree_and_le hF.1 rep hrep c₁
    have hT₂ := liftStar_isTree_and_le hF.1 rep hrep c₂
    rw [← Set.ncard_pair (liftStar_ne_of_ne hC3 rep hrep hc₁₂)]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro T (rfl | rfl)
    · exact ⟨hT₁.1, hT₁.2, (ncard_inter_starGraph_le _ r).trans_lt
        ((hdeg (Or.inl rfl)).trans_lt (by omega))⟩
    · exact ⟨hT₂.1, hT₂.2, (ncard_inter_starGraph_le _ r).trans_lt
        ((hdeg (Or.inr rfl)).trans_lt (by omega))⟩
  by_cases hadj : ∃ u : V, F.Adj r u
  · obtain ⟨u, hu⟩ := hadj
    let rep : F.ConnectedComponent → V := fun c ↦ if c = cr then u else c.nonempty_supp.some
    have hrep : ∀ c, rep c ∈ c.supp := fun c ↦ by
      dsimp only [rep]; split_ifs with hc
      · exact hc ▸ (cr.mem_supp_congr_adj hu).mp rfl
      · exact c.nonempty_supp.some_mem
    have hrep_ne : ∀ c, rep c ≠ r := fun c ↦ by
      dsimp only [rep]; split_ifs with hc
      · exact hu.ne'
      · exact fun h ↦ hc ((ConnectedComponent.mem_supp_iff _ _).mp
          (h ▸ c.nonempty_supp.some_mem)).symm
    have h1C : 1 < Fintype.card F.ConnectedComponent := by omega
    obtain ⟨c₁, c₂, hc₁₂⟩ := Fintype.one_lt_card_iff.mp h1C
    refine hpair_trees c₁ c₂ hc₁₂ rep hrep fun {c₀} _ ↦
      (Set.ncard_le_ncard (fun y hy ↦ ?_) (Set.toFinite _)).trans (hF.2.2 r)
    rw [mem_neighborSet, liftForestGraph_adj] at hy
    exact hy.elim id fun ⟨_, hr, _⟩ ↦ (hrep_ne _ hr.symm).elim
  · push Not at hadj
    have h2 : 1 < (univ.erase cr).card := by
      rw [card_erase_of_mem (mem_univ cr), card_univ]; omega
    obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ := one_lt_card.mp h2
    refine hpair_trees c₁ c₂ hc₁₂ (fun c ↦ c.nonempty_supp.some)
      (fun c ↦ c.nonempty_supp.some_mem) fun {c₀} hc₀ ↦ ?_
    have hc₀_ne : c₀ ≠ cr := hc₀.elim (fun h ↦ h ▸ (mem_erase.mp hc₁).1)
      (fun h ↦ h ▸ (mem_erase.mp hc₂).1)
    refine (Set.ncard_le_ncard (t := {c₀.nonempty_supp.some}) (fun y hy ↦ ?_)
      (Set.toFinite _)).trans (Set.ncard_singleton _).le
    rw [mem_neighborSet, liftForestGraph_adj] at hy
    rcases hy with hFadj | ⟨hS, _, hy_eq⟩
    · exact (hadj y hFadj).elim
    · rw [show F.connectedComponentMk y = c₀ from (starGraph_adj.mp hS).2.elim
        (fun hcr ↦ (hc₀_ne hcr.symm).elim) id] at hy_eq
      exact Set.mem_singleton_iff.mpr hy_eq

/-- `Finset`-card form of `two_le_ncard_spanningTrees_containing_inter_lt_of_isStar`. -/
theorem two_le_card_filter_spanningTrees_containing_inter_lt_of_isStar {V : Type*}
    [Fintype V] {t : ℕ} {F S : SimpleGraph V} (ht : 2 ≤ t) (hVt : 3 ≤ Fintype.card V - t)
    (hF : IsMatchingGraph t F) (hS : S.IsStar)
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T ∧ (T.edgeSet ∩ S.edgeSet).ncard < t)] :
    2 ≤ ((spanningTreeFinset V).filter
      (fun T ↦ F ≤ T ∧ (T.edgeSet ∩ S.edgeSet).ncard < t)).card := by
  rw [card_filter_spanningTreeFinset_eq_ncard]
  exact two_le_ncard_spanningTrees_containing_inter_lt_of_isStar ht hVt hF hS

end StarAvoidingWitness

/-! ### 4. Intersection and Family-Difference Helpers -/

section AvoidingFamilyBridge

/-- Any graph `T` containing `F` and avoiding `T₀ \ F` when `¬ F ≤ T₀` meets `T₀` in strictly
fewer than `F.edgeSet.ncard` edges. -/
theorem ncard_inter_edgeSet_lt_of_avoiding {V : Type*} [Finite V] {F T₀ T : SimpleGraph V}
    (hnot : ¬ F ≤ T₀) (havoid : ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet) :
    (T.edgeSet ∩ T₀.edgeSet).ncard < F.edgeSet.ncard := by
  rw [le_iff_adj] at hnot; push Not at hnot; obtain ⟨u, v, hFuv, hnot_T₀⟩ := hnot
  exact Set.ncard_lt_ncard ⟨fun e ⟨heT, heT₀⟩ ↦ by by_contra heF; exact havoid e heT₀ heF heT,
    fun hle ↦ hnot_T₀ ((SimpleGraph.mem_edgeSet (G := T₀)).mp (hle hFuv).2)⟩ (Set.toFinite _)

/-- Trees extending `F` and intersecting `T₀ ∈ 𝒜` in `< t` edges lie outside `𝒜`. -/
theorem card_filter_spanningTrees_sdiff_ge_of_inter_lt {V : Type*} [Finite V]
    [DecidableEq (SimpleGraph V)] {t : ℕ} {F T₀ : SimpleGraph V} {𝒜 : Finset (SimpleGraph V)}
    (hT₀ : T₀ ∈ 𝒜) (h𝒜_int : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard)
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)]
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T ∧ (T.edgeSet ∩ T₀.edgeSet).ncard < t)] :
    ((spanningTreeFinset V).filter (fun T ↦ F ≤ T ∧ (T.edgeSet ∩ T₀.edgeSet).ncard < t)).card ≤
      (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card :=
  card_le_card fun T hT ↦ let ⟨h1, h2, hlt⟩ := mem_filter.mp hT
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨h1, h2⟩, fun hA ↦ (not_le_of_gt hlt) (h𝒜_int T hA T₀ hT₀)⟩

/-- Trees extending `F` and avoiding `T₀ \ F` (with `T₀ ∈ 𝒜`, `¬ F ≤ T₀`) lie outside `𝒜`. -/
theorem card_filter_spanningTrees_sdiff_ge_of_tIntersecting {V : Type*} [Finite V]
    [DecidableEq (SimpleGraph V)] {t : ℕ} {F T₀ : SimpleGraph V} {𝒜 : Finset (SimpleGraph V)}
    (hFt : F.edgeSet.ncard = t) (hT₀ : T₀ ∈ 𝒜) (hnot : ¬ F ≤ T₀)
    (h𝒜_int : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard)
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)] [DecidablePred (fun T : SimpleGraph V ↦
      F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)] :
    ((spanningTreeFinset V).filter (fun T ↦
        F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)).card ≤
      (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card := by
  classical
  let _ := Classical.decPred (fun T : SimpleGraph V ↦ F ≤ T ∧ (T.edgeSet ∩ T₀.edgeSet).ncard < t)
  refine (card_le_card fun T hT ↦ ?_).trans
    (card_filter_spanningTrees_sdiff_ge_of_inter_lt hT₀ h𝒜_int)
  obtain ⟨h1, h2, ha⟩ := mem_filter.mp hT
  exact mem_filter.mpr ⟨h1, h2, hFt ▸ ncard_inter_edgeSet_lt_of_avoiding hnot ha⟩

/-- `treeEdgeFamily.starAt` difference bound for trees avoiding `T₀ \ F`. -/
theorem card_starAt_sdiff_ge_of_tIntersecting_not_le {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {F T₀ : SimpleGraph V} [Fintype F.edgeSet] {𝒜 : Finset (SimpleGraph V)}
    (hFt : F.edgeSet.ncard = t) (hT₀ : T₀ ∈ 𝒜) (hnot : ¬ F ≤ T₀)
    (h𝒜_int : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard)
    [DecidablePred (fun T : SimpleGraph V ↦
      F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)] :
    ((spanningTreeFinset V).filter (fun T ↦
        F ≤ T ∧ ∀ e, e ∈ T₀.edgeSet → e ∉ F.edgeSet → e ∉ T.edgeSet)).card ≤
      #((treeEdgeFamily V).starAt F.edgeFinset \
        𝒜.image (fun T ↦ @SimpleGraph.edgeFinset V T (Fintype.ofFinite _))) := by
  let f : SimpleGraph V → Finset (Sym2 V) :=
    fun T ↦ @SimpleGraph.edgeFinset V T (Fintype.ofFinite _)
  have hinj : Function.Injective f := fun T₁ T₂ h ↦
    @edgeFinset_injective V T₁ T₂ (Fintype.ofFinite _) (Fintype.ofFinite _) h
  rw [← card_image_of_injective _ hinj]
  refine card_le_card fun E hE ↦ ?_
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hE
  obtain ⟨hT_tree, hFT, havoid⟩ := mem_filter.mp hT
  refine mem_sdiff.mpr ⟨mem_starAt.mpr ⟨(@edgeFinset_mem_treeEdgeFamily V _ _ T
    (Fintype.ofFinite _)).mpr (mem_spanningTreeFinset.mp hT_tree), fun e he ↦ by
      simpa only [f, mem_edgeFinset] using edgeSet_mono hFT (mem_edgeFinset.mp he)⟩,
    fun himg ↦ ?_⟩
  obtain ⟨T', hT'𝒜, hEq⟩ := mem_image.mp himg
  exact (not_le_of_gt (hFt ▸ ncard_inter_edgeSet_lt_of_avoiding hnot havoid))
    (h𝒜_int T (hinj hEq ▸ hT'𝒜) T₀ hT₀)

/-- Decomposition bound comparing `#𝒜` against `|𝒯ₙ[F]| - |𝒯ₙ[F] \ 𝒜| + |𝒜 \ 𝒯ₙ[F]|`. -/
theorem card_le_ncard_spanningTrees_sub_sdiff_add_filter_not {V : Type*} [Finite V]
    [DecidableEq (SimpleGraph V)] {F : SimpleGraph V} {𝒜 : Finset (SimpleGraph V)}
    (h𝒜 : ∀ T ∈ 𝒜, T.IsTree) [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)]
    [DecidablePred (fun T : SimpleGraph V ↦ ¬ F ≤ T)] :
    (#𝒜 : ℝ) ≤ ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) -
      ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)) \ 𝒜).card : ℝ) +
      (#(𝒜.filter (fun T ↦ ¬ F ≤ T)) : ℝ) := by
  let Ω := (spanningTreeFinset V).filter (fun T ↦ F ≤ T)
  have hdisj : Disjoint (𝒜.filter (fun T ↦ F ≤ T)) (Ω \ 𝒜) :=
    disjoint_left.mpr fun T h1 h2 ↦ (mem_sdiff.mp h2).2 (mem_filter.mp h1).1
  have hsub : (𝒜.filter (fun T ↦ F ≤ T)) ∪ (Ω \ 𝒜) ⊆ Ω := fun T hT ↦
    (mem_union.mp hT).elim (fun h1 ↦ let ⟨hA, hF⟩ := mem_filter.mp h1
      mem_filter.mpr ⟨mem_spanningTreeFinset.mpr (h𝒜 T hA), hF⟩) (fun h2 ↦ (mem_sdiff.mp h2).1)
  have hle : ((𝒜.filter (fun T ↦ F ≤ T)).card : ℝ) + ((Ω \ 𝒜).card : ℝ) ≤ Ω.card := by
    exact_mod_cast (by rw [← card_union_of_disjoint hdisj]; exact card_le_card hsub)
  have hsplit : (#𝒜 : ℝ) = ((𝒜.filter (fun T ↦ F ≤ T)).card : ℝ) +
      (#(𝒜.filter (fun T ↦ ¬ F ≤ T)) : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := 𝒜) (p := fun T ↦ F ≤ T)).symm
  have hΩ_eq : (Ω.card : ℝ) = ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) := by
    exact_mod_cast card_filter_spanningTreeFinset_eq_ncard (V := V) (fun T ↦ F ≤ T)
  linarith

end AvoidingFamilyBridge

end Papers.arxiv_2507_18629
