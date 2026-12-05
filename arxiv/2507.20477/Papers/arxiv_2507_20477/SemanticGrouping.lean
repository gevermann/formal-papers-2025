module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Guangxu Zhu, Xiaoming Chen,
   Kaibin Huang, Zhaoyang Zhang, "Rethinking Multi-User Communication in Semantic Domain:
   Enhanced OMDMA by Shuffle-Based Orthogonalization and Diffusion Denoising", arXiv:2507.20477
   (v1), https://arxiv.org/abs/2507.20477. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20477.SemanticUtility

/-!
# Two-Stage Channel- and Semantic-Similarity-Aware User Grouping

This module formalizes the two-stage user grouping procedure in Section IV-B
(`Algorithm 3`, `\label{algo:user_grouping}`, `SGDJSCC_arxiv.tex`, lines 514–556) of Zhang, Zhu,
Chen, Huang, and Zhang (`arXiv:2507.20477v1`), proved under standard Lean axioms.

## Main declarations
* `avgGroupSimilarity`, `avgGroupSimilarity_singleton`, `abs_avgGroupSimilarity_le_one`,
  `argmin_avgGroupSimilarity_fails_threshold`: cluster similarity and `arg min` counterexample.
* `greedySimilarityStep`, `greedySimilarityClusters`, `greedySimilarityClusters_nonempty`,
  `greedySimilarityClusters_pairwiseDisjoint`, `greedySimilarityClusters_biUnion`,
  `greedySimilarityClusters_witness`: Stage 1 greedy similarity-threshold clustering.
* `IsAtMostPairPartition`, `pairPartitionChannelGain`, `singletonPartition_isAtMostPairPartition`,
  `card_le_two_isAtMostPairPartition`, `pairPartitionChannelGain_le_singleton`,
  `exists_max_pairPartitionChannelGain`, `refineClusterSubgroups`, `twoStageUserGrouping`,
  `exists_two_stage_user_grouping`, `twoStageUserGrouping_spec`: Stage 2 partitioning and grouping.

## Mathematical notes
* In Section IV-B, `Algorithm 3` step 3 (`SGDJSCC_arxiv.tex`, line 523), cluster selection writes
  `arg min_n` over average similarity before testing `≥ th`. As shown in
  `argmin_avgGroupSimilarity_fails_threshold`, this rejects an identical-embedding cluster
  (`1 ≥ 4/5`) in favor of an orthogonal one (`0 < 4/5`). `greedySimilarityStep` and
  `greedySimilarityClusters` formalize the intended `arg max` selection.
-/

public section

namespace Papers.arxiv_2507_20477

open scoped BigOperators InnerProductSpace

/-! ### Cluster Similarity and `arg min` Counterexample -/

/-- Average cosine similarity between user `k` and all users in a candidate cluster `G`. -/
noncomputable def avgGroupSimilarity {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (G : Finset (Fin K)) (k : Fin K) : ℝ :=
  (∑ j ∈ G, cosineSimilarity (emb k) (emb j)) / (G.card : ℝ)
theorem avgGroupSimilarity_def {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (G : Finset (Fin K)) (k : Fin K) :
    avgGroupSimilarity emb G k =
      (∑ j ∈ G, cosineSimilarity (emb k) (emb j)) / (G.card : ℝ) := by rfl

/-- Average similarity to a singleton cluster `{j}` equals `cosineSimilarity (emb k) (emb j)`. -/
@[simp] theorem avgGroupSimilarity_singleton {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (j k : Fin K) :
    avgGroupSimilarity emb {j} k = cosineSimilarity (emb k) (emb j) := by
  rw [avgGroupSimilarity_def, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]

/-- Cauchy-Schwarz bound `|avgGroupSimilarity emb G k| ≤ 1` for every nonempty cluster `G`. -/
theorem abs_avgGroupSimilarity_le_one {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) {G : Finset (Fin K)} (hG : G.Nonempty)
    (k : Fin K) : |avgGroupSimilarity emb G k| ≤ 1 := by
  rw [avgGroupSimilarity_def, abs_div, Nat.abs_cast, div_le_one (Nat.cast_pos.mpr hG.card_pos)]
  calc |∑ j ∈ G, cosineSimilarity (emb k) (emb j)|
      ≤ ∑ j ∈ G, |cosineSimilarity (emb k) (emb j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ G, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ abs_cosineSimilarity_le_one (emb k) (emb j)
    _ = G.card := by simp

private lemma cos_basis_orth {a b c d : ℝ} (h : a * c + b * d = 0) :
    cosineSimilarity (WithLp.toLp 2 ![a, b]) (WithLp.toLp 2 ![c, d]) = 0 := by
  rw [cosineSimilarity_def, EuclideanSpace.inner_eq_star_dotProduct,
    show (WithLp.toLp 2 ![c, d]).ofLp ⬝ᵥ star (WithLp.toLp 2 ![a, b]).ofLp = a * c + b * d by
      simp [Fin.sum_univ_two, dotProduct]; ring, h, zero_div]

private lemma toLp_fin2_ne_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    WithLp.toLp 2 ![a, b] ≠ 0 := fun h ↦ hab.elim
  (fun ha ↦ ha (by simpa using congrFun (congrArg WithLp.ofLp h) 0))
  (fun hb ↦ hb (by simpa using congrFun (congrArg WithLp.ofLp h) 1))

/-- Counterexample showing that selecting a cluster by minimum rather than maximum average cosine
similarity rejects an identical-embedding cluster `{0}` (`1 ≥ 4 / 5`) in favor of an orthogonal
cluster `{1}` (`0 < 4 / 5`) failing the similarity threshold `4 / 5`. -/
theorem argmin_avgGroupSimilarity_fails_threshold :
    let emb : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]]
    let G₀ : Finset (Fin 3) := {0}; let G₁ : Finset (Fin 3) := {1}; let th : ℝ := 4 / 5
    avgGroupSimilarity emb G₀ 2 = 1 ∧ avgGroupSimilarity emb G₁ 2 = 0 ∧
      avgGroupSimilarity emb G₁ 2 < avgGroupSimilarity emb G₀ 2 ∧
      th ≤ avgGroupSimilarity emb G₀ 2 ∧ avgGroupSimilarity emb G₁ 2 < th := by
  dsimp only
  set emb : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]]
  have hG0 : avgGroupSimilarity emb {0} 2 = 1 := by
    rw [avgGroupSimilarity_singleton]; change cosineSimilarity (emb 0) (emb 0) = 1
    exact cosineSimilarity_self (toLp_fin2_ne_zero (Or.inl one_ne_zero))
  have hG1 : avgGroupSimilarity emb {1} 2 = 0 := by
    rw [avgGroupSimilarity_singleton]; exact cos_basis_orth (by norm_num)
  rw [hG0, hG1]; norm_num

/-! ### Stage 1: Greedy Similarity-Threshold Clustering -/

/-- Single greedy clustering step inserting user `k` into a cluster maximizing average cosine
similarity whenever that maximum is at least `th`, and otherwise creating singleton `{k}`. -/
noncomputable def greedySimilarityStep {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ)
    (clusters : Finset (Finset (Fin K))) (k : Fin K) : Finset (Finset (Fin K)) :=
  if h : clusters = ∅ then {{k}} else
    let Gmax := Classical.choose (clusters.exists_max_image
      (fun G ↦ avgGroupSimilarity emb G k) (Finset.nonempty_iff_ne_empty.mpr h))
    if th ≤ avgGroupSimilarity emb Gmax k then insert (insert k Gmax) (clusters.erase Gmax)
    else insert {k} clusters
theorem greedySimilarityStep_def {K d : ℕ} (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ)
    (clusters : Finset (Finset (Fin K))) (k : Fin K) :
    greedySimilarityStep emb th clusters k = if h : clusters = ∅ then {{k}} else
      let Gmax := Classical.choose (clusters.exists_max_image
        (fun G ↦ avgGroupSimilarity emb G k) (Finset.nonempty_iff_ne_empty.mpr h))
      if th ≤ avgGroupSimilarity emb Gmax k then insert (insert k Gmax) (clusters.erase Gmax)
      else insert {k} clusters := by rfl

/-- Applying `greedySimilarityStep` to an empty cluster family initializes `{{k}}`. -/
@[simp] theorem greedySimilarityStep_empty {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ) (k : Fin K) :
    greedySimilarityStep emb th ∅ k = {{k}} := by rw [greedySimilarityStep_def]; simp

/-- Step characterization of `greedySimilarityStep` on a nonempty cluster collection: either `k`
merges into a similarity-maximizing cluster `Gmax` meeting `th`, or all similarities are `< th`
and singleton `{k}` is added. -/
theorem greedySimilarityStep_spec {K d : ℕ} (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ)
    {clusters : Finset (Finset (Fin K))} (hne : clusters.Nonempty) (k : Fin K) :
    (∃ Gmax ∈ clusters, th ≤ avgGroupSimilarity emb Gmax k ∧
        (∀ G ∈ clusters, avgGroupSimilarity emb G k ≤ avgGroupSimilarity emb Gmax k) ∧
        greedySimilarityStep emb th clusters k = insert (insert k Gmax) (clusters.erase Gmax)) ∨
      ((∀ G ∈ clusters, avgGroupSimilarity emb G k < th) ∧
        greedySimilarityStep emb th clusters k = insert {k} clusters) := by
  rw [greedySimilarityStep_def]; split_ifs with h
  · exact absurd h (Finset.nonempty_iff_ne_empty.mp hne)
  · dsimp only
    set hs := Classical.choose_spec (clusters.exists_max_image
      (fun G ↦ avgGroupSimilarity emb G k) (Finset.nonempty_iff_ne_empty.mpr h))
    split_ifs with hth
    · exact Or.inl ⟨_, hs.1, hth, hs.2, rfl⟩
    · exact Or.inr ⟨fun G hG ↦ lt_of_le_of_lt (hs.2 G hG) (lt_of_not_ge hth), rfl⟩

/-- When every cluster has average similarity `< th` to `k`, `greedySimilarityStep` adds `{k}`. -/
theorem greedySimilarityStep_eq_insert_of_lt {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ)
    {clusters : Finset (Finset (Fin K))} (k : Fin K)
    (hlt : ∀ G ∈ clusters, avgGroupSimilarity emb G k < th) :
    greedySimilarityStep emb th clusters k = insert {k} clusters := by
  by_cases hne : clusters.Nonempty
  · rcases greedySimilarityStep_spec emb th hne k with ⟨Gmax, hGmax, hth, _, _⟩ | ⟨_, heq⟩
    · exact absurd hth (not_le_of_gt (hlt Gmax hGmax))
    · exact heq
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, greedySimilarityStep_empty, Finset.insert_empty]

/-- When a unique cluster `G₀ ∈ clusters` strictly maximizes average similarity to `k` and
attains threshold `th`, `greedySimilarityStep` merges `k` into `G₀`. -/
theorem greedySimilarityStep_eq_merge_of_unique_max {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ)
    {clusters : Finset (Finset (Fin K))} (G₀ : Finset (Fin K)) (k : Fin K)
    (hmem : G₀ ∈ clusters) (hth : th ≤ avgGroupSimilarity emb G₀ k)
    (huniq : ∀ G ∈ clusters, G ≠ G₀ → avgGroupSimilarity emb G k < avgGroupSimilarity emb G₀ k) :
    greedySimilarityStep emb th clusters k = insert (insert k G₀) (clusters.erase G₀) := by
  rcases greedySimilarityStep_spec emb th ⟨G₀, hmem⟩ k with
    ⟨Gmax, hGmax, _, hmax, heq⟩ | ⟨hlt, _⟩
  · by_cases hG : Gmax = G₀
    · subst hG; exact heq
    · exact absurd (hmax G₀ hmem) (not_le_of_gt (huniq Gmax hGmax hG))
  · exact absurd (hlt G₀ hmem) (not_lt_of_ge hth)

private lemma greedySimilarityStep_invariants {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ)
    {clusters : Finset (Finset (Fin K))} (k : Fin K) (hne : ∀ G ∈ clusters, G.Nonempty)
    (hpd : (clusters : Set (Finset (Fin K))).PairwiseDisjoint id)
    (hfresh : k ∉ clusters.biUnion id) :
    (∀ G ∈ greedySimilarityStep emb th clusters k, G.Nonempty) ∧
      ((greedySimilarityStep emb th clusters k : Set (Finset (Fin K))).PairwiseDisjoint id) ∧
      (greedySimilarityStep emb th clusters k).biUnion id = insert k (clusters.biUnion id) := by
  have hfresh' : ∀ G ∈ clusters, k ∉ G := fun G hG hk ↦
    hfresh (Finset.mem_biUnion.mpr ⟨G, hG, hk⟩)
  by_cases hcl : clusters.Nonempty
  · rcases greedySimilarityStep_spec emb th hcl k with
      ⟨Gmax, hGmax, _, _, heq⟩ | ⟨_, heq⟩ <;> rw [heq]
    · refine ⟨fun G hG ↦ (Finset.mem_insert.mp hG).elim (fun h ↦ h ▸ Finset.insert_nonempty k Gmax)
        (fun h ↦ hne G (Finset.mem_of_mem_erase h)), ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hpd.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)), fun G hG _ ↦
          Finset.disjoint_insert_left.mpr ⟨hfresh' G (Finset.mem_of_mem_erase hG),
            hpd hGmax (Finset.mem_of_mem_erase hG) (Finset.ne_of_mem_erase hG).symm⟩⟩
      · rw [Finset.biUnion_insert, id_eq, Finset.insert_union,
          show Gmax ∪ (clusters.erase Gmax).biUnion id = (insert Gmax (clusters.erase Gmax)).biUnion
            id by rw [Finset.biUnion_insert, id_eq], Finset.insert_erase hGmax]
    · refine ⟨fun G hG ↦ (Finset.mem_insert.mp hG).elim (fun h ↦ h ▸ Finset.singleton_nonempty k)
          (fun h ↦ hne G h), ?_, by rw [Finset.biUnion_insert, id_eq, Finset.singleton_union]⟩
      rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hpd, fun G hG _ ↦ Finset.disjoint_singleton_left.mpr (hfresh' G hG)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hcl, greedySimilarityStep_empty]
    exact ⟨fun G hG ↦ (Finset.mem_singleton.mp hG).symm ▸ Finset.singleton_nonempty k,
      by simp, by simp⟩

/-- Stage 1 greedy similarity-threshold clustering over users `0, 1, ..., K - 1`. -/
noncomputable def greedySimilarityClusters {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ) : Finset (Finset (Fin K)) :=
  (List.finRange K).foldl (greedySimilarityStep emb th) ∅
theorem greedySimilarityClusters_def {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ) :
    greedySimilarityClusters emb th =
      (List.finRange K).foldl (greedySimilarityStep emb th) ∅ := by rfl

private lemma foldl_greedySimilarityStep_invariants {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ) :
    ∀ (xs : List (Fin K)) (acc : Finset (Finset (Fin K))), xs.Nodup → (∀ G ∈ acc, G.Nonempty) →
      (acc : Set (Finset (Fin K))).PairwiseDisjoint id → (∀ k ∈ xs, k ∉ acc.biUnion id) →
      (∀ G ∈ xs.foldl (greedySimilarityStep emb th) acc, G.Nonempty) ∧
        ((xs.foldl (greedySimilarityStep emb th) acc : Finset (Finset (Fin K))) :
          Set (Finset (Fin K))).PairwiseDisjoint id ∧
        (xs.foldl (greedySimilarityStep emb th) acc).biUnion id = acc.biUnion id ∪ xs.toFinset
  | [], acc, _, hne, hpd, _ => ⟨hne, hpd, by simp⟩
  | k :: ks, acc, hnd, hne, hpd, hfresh => by
    rw [List.nodup_cons] at hnd
    have hs := greedySimilarityStep_invariants emb th k hne hpd (hfresh k List.mem_cons_self)
    have hfresh' : ∀ x ∈ ks, x ∉ (greedySimilarityStep emb th acc k).biUnion id :=
      fun x hx hmem ↦ by
        rw [hs.2.2, Finset.mem_insert] at hmem
        exact hmem.elim (fun h ↦ hnd.1 (h ▸ hx)) (fun h ↦ hfresh x (List.mem_cons_of_mem k hx) h)
    have ih := foldl_greedySimilarityStep_invariants emb th ks
      (greedySimilarityStep emb th acc k) hnd.2 hs.1 hs.2.1 hfresh'
    refine ⟨ih.1, ih.2.1, ?_⟩
    rw [List.foldl_cons, ih.2.2, hs.2.2, List.toFinset_cons]
    ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto

private lemma greedySimilarityClusters_invariants {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ) :
    (∀ G ∈ greedySimilarityClusters emb th, G.Nonempty) ∧
      (greedySimilarityClusters emb th : Set (Finset (Fin K))).PairwiseDisjoint id ∧
      (greedySimilarityClusters emb th).biUnion id = Finset.univ := by
  rw [greedySimilarityClusters_def]
  have h := foldl_greedySimilarityStep_invariants emb th (List.finRange K) ∅
    (List.nodup_finRange K) (fun _ h ↦ absurd h (Finset.notMem_empty _)) (by simp) (by simp)
  exact ⟨h.1, h.2.1, by simp [h.2.2]⟩

/-- Every cluster produced by `greedySimilarityClusters` is nonempty. -/
theorem greedySimilarityClusters_nonempty {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ) :
    ∀ G ∈ greedySimilarityClusters emb th, G.Nonempty :=
  (greedySimilarityClusters_invariants emb th).1
/-- Clusters produced by `greedySimilarityClusters` are pairwise disjoint. -/
theorem greedySimilarityClusters_pairwiseDisjoint {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ) :
    (greedySimilarityClusters emb th : Set (Finset (Fin K))).PairwiseDisjoint id :=
  (greedySimilarityClusters_invariants emb th).2.1
/-- Clusters produced by `greedySimilarityClusters` cover `Finset.univ : Finset (Fin K)`. -/
theorem greedySimilarityClusters_biUnion {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) (th : ℝ) :
    (greedySimilarityClusters emb th).biUnion id = Finset.univ :=
  (greedySimilarityClusters_invariants emb th).2.2

/-- Concrete four-user (`K = 4, d = 2`) check showing `greedySimilarityClusters` groups correlated
pairs `{0, 2}` and `{1, 3}` while separating orthogonal embeddings at threshold `4 / 5`. -/
theorem greedySimilarityClusters_witness :
    let emb : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    greedySimilarityClusters emb (4 / 5) = {{0, 2}, {1, 3}} := by
  dsimp only
  set emb : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
      WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have h0 : cosineSimilarity (emb 0) (emb 0) = 1 :=
    cosineSimilarity_self (toLp_fin2_ne_zero (Or.inl one_ne_zero))
  have h1 : cosineSimilarity (emb 1) (emb 1) = 1 :=
    cosineSimilarity_self (toLp_fin2_ne_zero (Or.inr one_ne_zero))
  rw [greedySimilarityClusters_def, show List.finRange 4 = [0, 1, 2, 3] by rfl,
    List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil,
    greedySimilarityStep_empty]
  have hs1 : greedySimilarityStep emb (4 / 5) {{0}} 1 = {{0}, {1}} := by
    rw [greedySimilarityStep_eq_insert_of_lt _ _ _ fun G hG ↦ by
      rw [Finset.mem_singleton.mp hG, avgGroupSimilarity_singleton,
        show cosineSimilarity (emb 1) (emb 0) = 0 from cos_basis_orth (by norm_num)]; norm_num]
    decide
  have hs2 : greedySimilarityStep emb (4 / 5) {{0}, {1}} 2 = {{0, 2}, {1}} := by
    rw [greedySimilarityStep_eq_merge_of_unique_max emb (4 / 5) ({0} : Finset (Fin 4)) 2 (by simp)
      (by change 4 / 5 ≤ avgGroupSimilarity emb {0} 0; rw [avgGroupSimilarity_singleton, h0]
          norm_num)
      fun G hG hne ↦ (Finset.mem_insert.mp hG).elim (fun h ↦ absurd h hne) fun hG' ↦ by
        rw [Finset.mem_singleton.mp hG', avgGroupSimilarity_singleton, avgGroupSimilarity_singleton]
        change cosineSimilarity (emb 2) (emb 1) < cosineSimilarity (emb 0) (emb 0)
        rw [h0, show cosineSimilarity (emb 2) (emb 1) = 0 from cos_basis_orth (by norm_num)]
        norm_num]; decide
  have hs3 : greedySimilarityStep emb (4 / 5) {{0, 2}, {1}} 3 = {{0, 2}, {1, 3}} := by
    have havg3 : avgGroupSimilarity emb {0, 2} 3 = 0 := by
      rw [avgGroupSimilarity_def, Finset.sum_pair (by decide),
        show cosineSimilarity (emb 3) (emb 0) = 0 from cos_basis_orth (by norm_num),
        show cosineSimilarity (emb 3) (emb 2) = 0 from cos_basis_orth (by norm_num)]; norm_num
    rw [greedySimilarityStep_eq_merge_of_unique_max emb (4 / 5) ({1} : Finset (Fin 4)) 3 (by simp)
      (by change 4 / 5 ≤ avgGroupSimilarity emb {1} 1; rw [avgGroupSimilarity_singleton, h1]
          norm_num)
      fun G hG hne ↦ (Finset.mem_insert.mp hG).elim (fun h ↦ by
        rw [h, havg3, avgGroupSimilarity_singleton]
        change 0 < cosineSimilarity (emb 1) (emb 1); rw [h1]; norm_num)
        fun hG' ↦ absurd (Finset.mem_singleton.mp hG') hne]; decide
  rw [hs1, hs2, hs3]

/-! ### Stage 2: Optimal At-Most-Pair Partitioning and Full Two-Stage Grouping -/

/-- Partition of a user cluster `G` into pairwise-disjoint nonempty subgroups of size `≤ 2`. -/
def IsAtMostPairPartition {K : ℕ} (G : Finset (Fin K)) (P : Finset (Finset (Fin K))) : Prop :=
  (∀ S ∈ P, S.Nonempty ∧ S.card ≤ 2) ∧
    (P : Set (Finset (Fin K))).PairwiseDisjoint id ∧ P.biUnion id = G
@[simp] theorem isAtMostPairPartition_iff {K : ℕ}
    (G : Finset (Fin K)) (P : Finset (Finset (Fin K))) :
    IsAtMostPairPartition G P ↔ (∀ S ∈ P, S.Nonempty ∧ S.card ≤ 2) ∧
      (P : Set (Finset (Fin K))).PairwiseDisjoint id ∧ P.biUnion id = G := Iff.rfl

/-- Total intra-subgroup channel-beamforming power gain across a subgroup partition `P`. -/
noncomputable def pairPartitionChannelGain {K Nt : ℕ}
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (P : Finset (Finset (Fin K))) : ℝ :=
  ∑ S ∈ P, ∑ i ∈ S, ∑ j ∈ S, ‖inner ℂ (h i) (v j)‖ ^ 2
theorem pairPartitionChannelGain_def {K Nt : ℕ}
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (P : Finset (Finset (Fin K))) :
    pairPartitionChannelGain h v P =
      ∑ S ∈ P, ∑ i ∈ S, ∑ j ∈ S, ‖inner ℂ (h i) (v j)‖ ^ 2 := by rfl

/-- Partitioning every element of `G` into singletons yields a valid at-most-pair partition. -/
theorem singletonPartition_isAtMostPairPartition {K : ℕ} (G : Finset (Fin K)) :
    IsAtMostPairPartition G (G.image singleton) := by
  rw [isAtMostPairPartition_iff]
  refine ⟨fun S hS ↦ ?_, fun S₁ h₁ S₂ h₂ hne ↦ ?_, by ext x; simp⟩
  · rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩; exact ⟨Finset.singleton_nonempty x, by simp⟩
  · rcases Finset.mem_image.mp h₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨x₂, _, rfl⟩
    exact Finset.disjoint_singleton.mpr fun hEq ↦ hne (congrArg singleton hEq)

/-- A nonempty cluster `G` of size at most `2` forms a trivial at-most-pair partition `{G}`. -/
theorem card_le_two_isAtMostPairPartition {K : ℕ} {G : Finset (Fin K)}
    (hG : G.Nonempty) (hcard : G.card ≤ 2) : IsAtMostPairPartition G {G} :=
  (isAtMostPairPartition_iff G {G}).mpr
    ⟨fun S hS ↦ (Finset.mem_singleton.mp hS).symm ▸ ⟨hG, hcard⟩, by simp, Finset.singleton_biUnion⟩

/-- Any valid partition of `G` has intra-subgroup channel gain at most that of `{G}`. -/
theorem pairPartitionChannelGain_le_singleton {K Nt : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    {G : Finset (Fin K)} {P : Finset (Finset (Fin K))} (hP : IsAtMostPairPartition G P) :
    pairPartitionChannelGain h v P ≤ pairPartitionChannelGain h v {G} := by
  rcases (isAtMostPairPartition_iff G P).mp hP with ⟨_, hpd, hbi⟩
  rw [pairPartitionChannelGain_def, pairPartitionChannelGain_def, Finset.sum_singleton]
  have hsub : ∀ S ∈ P, S ⊆ G := fun S hS x hx ↦ hbi ▸ Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
  calc ∑ S ∈ P, ∑ i ∈ S, ∑ j ∈ S, ‖inner ℂ (h i) (v j)‖ ^ 2
      ≤ ∑ S ∈ P, ∑ i ∈ S, ∑ j ∈ G, ‖inner ℂ (h i) (v j)‖ ^ 2 := Finset.sum_le_sum fun S hS ↦
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (hsub S hS) fun _ _ _ ↦ sq_nonneg _
    _ = ∑ i ∈ G, ∑ j ∈ G, ‖inner ℂ (h i) (v j)‖ ^ 2 := by
        simpa [hbi] using (Finset.sum_biUnion hpd).symm

/-- For every user cluster `G`, there exists a valid partition `P_opt` into nonempty subgroups of
size `≤ 2` maximizing `pairPartitionChannelGain h v` over all valid partitions of `G`. -/
theorem exists_max_pairPartitionChannelGain {K Nt : ℕ}
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (G : Finset (Fin K)) :
    ∃ P_opt, IsAtMostPairPartition G P_opt ∧ ∀ P, IsAtMostPairPartition G P →
      pairPartitionChannelGain h v P ≤ pairPartitionChannelGain h v P_opt := by
  classical
  let candidates := G.powerset.powerset.filter (IsAtMostPairPartition G)
  have hmem : ∀ {P}, IsAtMostPairPartition G P → P ∈ candidates := fun hP ↦
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun S hS ↦ Finset.mem_powerset.mpr
      fun x hx ↦ hP.2.2 ▸ Finset.mem_biUnion.mpr ⟨S, hS, hx⟩, hP⟩
  obtain ⟨P_opt, hP_mem, hP_max⟩ := candidates.exists_max_image (pairPartitionChannelGain h v)
    ⟨G.image singleton, hmem (singletonPartition_isAtMostPairPartition G)⟩
  exact ⟨P_opt, (Finset.mem_filter.mp hP_mem).2, fun P hP ↦ hP_max P (hmem hP)⟩

/-- Stage 2 per-cluster refinement: keeps `{G}` when `G.card ≤ 2`, else maximizes channel gain. -/
noncomputable def refineClusterSubgroups {K Nt : ℕ}
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (G : Finset (Fin K)) : Finset (Finset (Fin K)) :=
  if G.card ≤ 2 then {G} else Classical.choose (exists_max_pairPartitionChannelGain h v G)
theorem refineClusterSubgroups_def {K Nt : ℕ}
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (G : Finset (Fin K)) :
    refineClusterSubgroups h v G = if G.card ≤ 2 then {G} else
      Classical.choose (exists_max_pairPartitionChannelGain h v G) := by rfl

/-- When `G.card ≤ 2`, `refineClusterSubgroups` leaves `G` unsplit as `{G}`. -/
@[simp] theorem refineClusterSubgroups_of_card_le_two {K Nt : ℕ}
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) {G : Finset (Fin K)} (hcard : G.card ≤ 2) :
    refineClusterSubgroups h v G = {G} := by
  rw [refineClusterSubgroups_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hcard hnot]

/-- For every nonempty cluster `G`, `refineClusterSubgroups h v G` is a valid at-most-pair
partition maximizing `pairPartitionChannelGain h v` over all valid partitions of `G`. -/
theorem refineClusterSubgroups_spec {K Nt : ℕ}
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) {G : Finset (Fin K)} (hG : G.Nonempty) :
    IsAtMostPairPartition G (refineClusterSubgroups h v G) ∧
      ∀ P, IsAtMostPairPartition G P →
        pairPartitionChannelGain h v P ≤
          pairPartitionChannelGain h v (refineClusterSubgroups h v G) := by
  by_cases hcard : G.card ≤ 2
  · rw [refineClusterSubgroups_of_card_le_two h v hcard]
    exact ⟨card_le_two_isAtMostPairPartition hG hcard,
      fun P hP ↦ pairPartitionChannelGain_le_singleton h v hP⟩
  · rw [refineClusterSubgroups_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle hcard]
    exact Classical.choose_spec (exists_max_pairPartitionChannelGain h v G)

private lemma refineClusterSubgroups_biUnion_spec {K Nt : ℕ}
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) {clusters : Finset (Finset (Fin K))}
    (hne : ∀ G ∈ clusters, G.Nonempty)
    (hpd : (clusters : Set (Finset (Fin K))).PairwiseDisjoint id)
    (hcover : clusters.biUnion id = Finset.univ) :
    let G_final := clusters.biUnion (refineClusterSubgroups h v)
    IsAtMostPairPartition (Finset.univ : Finset (Fin K)) G_final ∧
      (∀ S ∈ G_final, ∃ G ∈ clusters, S ⊆ G) ∧ (∀ G ∈ clusters, G.card ≤ 2 → G ∈ G_final) ∧
      (∀ G ∈ clusters, 2 < G.card → ∃ P_opt, IsAtMostPairPartition G P_opt ∧ P_opt ⊆ G_final ∧
        ∀ P, IsAtMostPairPartition G P →
          pairPartitionChannelGain h v P ≤ pairPartitionChannelGain h v P_opt) := by
  dsimp only
  have href : ∀ G ∈ clusters, IsAtMostPairPartition G (refineClusterSubgroups h v G) :=
    fun G hG ↦ (refineClusterSubgroups_spec h v (hne G hG)).1
  have hsub : ∀ {G S}, G ∈ clusters → S ∈ refineClusterSubgroups h v G → S ⊆ G :=
    fun {G S} hG hS x hx ↦ (href G hG).2.2 ▸ Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
  refine ⟨(isAtMostPairPartition_iff _ _).mpr ⟨fun S hS ↦ ?_, fun S₁ h₁ S₂ h₂ h₁₂ ↦ ?_, ?_⟩,
    fun S hS ↦ ?_, fun G hG hc ↦ Finset.mem_biUnion.mpr
      ⟨G, hG, by rw [refineClusterSubgroups_of_card_le_two h v hc]; simp⟩, fun G hG _ ↦ ?_⟩
  · exact (Finset.mem_biUnion.mp hS).elim fun G ⟨hG, hSG⟩ ↦ (href G hG).1 S hSG
  · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp h₁) with ⟨G₁, hG₁, hS₁⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp h₂) with ⟨G₂, hG₂, hS₂⟩
    by_cases hG : G₁ = G₂
    · subst hG; exact (href G₁ hG₁).2.1 hS₁ hS₂ h₁₂
    · exact (hpd hG₁ hG₂ hG).mono (hsub hG₁ hS₁) (hsub hG₂ hS₂)
  · ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    rcases Finset.mem_biUnion.mp (hcover ▸ Finset.mem_univ x) with ⟨G, hG, hxG⟩
    rcases Finset.mem_biUnion.mp ((href G hG).2.2.symm ▸ hxG) with ⟨S, hS, hxS⟩
    exact ⟨S, ⟨G, hG, hS⟩, hxS⟩
  · exact (Finset.mem_biUnion.mp hS).elim fun G ⟨hG, hSG⟩ ↦ ⟨G, hG, hsub hG hSG⟩
  · exact ⟨refineClusterSubgroups h v G, href G hG, fun S hS ↦ Finset.mem_biUnion.mpr ⟨G, hG, hS⟩,
      (refineClusterSubgroups_spec h v (hne G hG)).2⟩

/-- Full two-stage grouping composition: refining any pairwise-disjoint nonempty cover `clusters`
of `Finset.univ` by keeping clusters of size `≤ 2` and choosing channel-gain-optimal at-most-pair
partitions for clusters of size `> 2` yields a global at-most-pair partition of all users. -/
theorem exists_two_stage_user_grouping {K Nt : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (clusters : Finset (Finset (Fin K))) (hne : ∀ G ∈ clusters, G.Nonempty)
    (hpd : (clusters : Set (Finset (Fin K))).PairwiseDisjoint id)
    (hcover : clusters.biUnion id = Finset.univ) :
    ∃ G_final : Finset (Finset (Fin K)),
      IsAtMostPairPartition (Finset.univ : Finset (Fin K)) G_final ∧
      (∀ S ∈ G_final, ∃ G ∈ clusters, S ⊆ G) ∧ (∀ G ∈ clusters, G.card ≤ 2 → G ∈ G_final) ∧
      (∀ G ∈ clusters, 2 < G.card → ∃ P_opt, IsAtMostPairPartition G P_opt ∧ P_opt ⊆ G_final ∧
        ∀ P, IsAtMostPairPartition G P →
          pairPartitionChannelGain h v P ≤ pairPartitionChannelGain h v P_opt) :=
  ⟨_, refineClusterSubgroups_biUnion_spec h v hne hpd hcover⟩

/-- Explicit two-stage user grouping combining Stage 1 greedy cosine-similarity clustering with
Stage 2 channel-gain-optimal at-most-pair subgroup refinement. -/
noncomputable def twoStageUserGrouping {K Nt d : ℕ} (emb : Fin K → EuclideanSpace ℝ (Fin d))
    (th : ℝ) (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) : Finset (Finset (Fin K)) :=
  (greedySimilarityClusters emb th).biUnion (refineClusterSubgroups h v)
theorem twoStageUserGrouping_def {K Nt d : ℕ} (emb : Fin K → EuclideanSpace ℝ (Fin d))
    (th : ℝ) (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    twoStageUserGrouping emb th h v =
      (greedySimilarityClusters emb th).biUnion (refineClusterSubgroups h v) := by rfl

/-- End-to-end correctness of `twoStageUserGrouping`: the output forms a valid at-most-pair
partition of all users, every subgroup lies within a Stage 1 cluster, small clusters (`card ≤ 2`)
stay intact, and larger clusters (`2 < card`) are refined optimally for channel gain. -/
theorem twoStageUserGrouping_spec {K Nt d : ℕ} (emb : Fin K → EuclideanSpace ℝ (Fin d))
    (th : ℝ) (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    let G_final := twoStageUserGrouping emb th h v
    IsAtMostPairPartition (Finset.univ : Finset (Fin K)) G_final ∧
      (∀ S ∈ G_final, ∃ G ∈ greedySimilarityClusters emb th, S ⊆ G) ∧
      (∀ G ∈ greedySimilarityClusters emb th, G.card ≤ 2 → G ∈ G_final) ∧
      (∀ G ∈ greedySimilarityClusters emb th, 2 < G.card → ∃ P_opt, IsAtMostPairPartition G P_opt ∧
        P_opt ⊆ G_final ∧ ∀ P, IsAtMostPairPartition G P →
          pairPartitionChannelGain h v P ≤ pairPartitionChannelGain h v P_opt) :=
  refineClusterSubgroups_biUnion_spec h v (greedySimilarityClusters_nonempty emb th)
    (greedySimilarityClusters_pairwiseDisjoint emb th) (greedySimilarityClusters_biUnion emb th)

end Papers.arxiv_2507_20477
