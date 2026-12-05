module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Xueliang Li,
   "Intertwining local (adjacency) metric dimension with the clique number of a graph",
   arXiv:2507.13777 (v1), https://arxiv.org/abs/2507.13777v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13777.Decomposition

/-!
# Genuine-Carrier Counterexamples for Section 2 Errata (`arXiv:2507.13777`)

Three finite, connected simple graphs satisfying all standing hypotheses of Section 2 (`ω(G) = 4`
and `n(G) ≥ ω(G) + 1`) of Ali Ghalavand, Sandi Klavžar, and Xueliang Li, *"Intertwining local
(adjacency) metric dimension with the clique number of a graph"* (`arXiv:2507.13777v1`), refuting
three literal expressions under standard Lean axioms.

## Main declarations & source correspondence (`arXiv:2507.13777v1`, Section 2)

* Line 244 (Claim `(V)`): `Papers.arxiv_2507_13777.claimVCounterexampleGraph`,
  `Papers.arxiv_2507_13777.claim_V_literal_counterexample`.
* Line 313 (Step `(Γ.6)`): `Papers.arxiv_2507_13777.stepGammaSixCounterexampleGraph`,
  `Papers.arxiv_2507_13777.step_gamma_six_base_index_counterexample`.
* Lines 327, 354 (Step `(2ω - 3.2)`):
  `Papers.arxiv_2507_13777.stepLastIsolatedCounterexampleGraph`,
  `Papers.arxiv_2507_13777.step_last_isolated_union_exceeds_bound`.
-/

public section

namespace Papers.arxiv_2507_13777

open SimpleGraph

/-! ### Shared private helpers -/

private lemma not_pathGraph_three_iso_of_isolated {V : Type*} {G : SimpleGraph V}
    {u y z : V} (huy : ¬ G.Adj u y) (huz : ¬ G.Adj u z) :
    ¬ Nonempty (pathGraph 3 ≃g G.induce ({u, y, z} : Set V)) := fun ⟨f⟩ ↦ by
  have huS : u ∈ ({u, y, z} : Set V) := by simp
  obtain ⟨iu, hiu⟩ : ∃ iu : Fin 3, f iu = ⟨u, huS⟩ := ⟨f.symm ⟨u, huS⟩, f.apply_symm_apply _⟩
  obtain ⟨j, hij⟩ : ∃ j : Fin 3, (pathGraph 3).Adj iu j := by
    fin_cases iu <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]
  have hadj : (G.induce {u, y, z}).Adj (f iu) (f j) := f.map_adj_iff.mpr hij
  rw [hiu] at hadj; change G.Adj u (f j).1 at hadj
  rcases Set.mem_insert_iff.mp (f j).2 with hj | hj
  · rw [hj] at hadj; exact G.loopless.irrefl u hadj
  · rcases Set.mem_insert_iff.mp hj with hj | hj
    · rw [hj] at hadj; exact huy hadj
    · rw [Set.mem_singleton_iff.mp hj] at hadj; exact huz hadj

private lemma isClique_of_forall_mem {V : Type*} {G : SimpleGraph V} {C : Finset V}
    (h : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) : G.IsClique (C : Set V) :=
  fun u hu v hv huv ↦ h u hu v hv huv

private lemma connected_of_two_step {n : ℕ} {G : SimpleGraph (Fin n)} (r : Fin n)
    (h : ∀ u : Fin n, u = r ∨ G.Adj r u ∨ ∃ w : Fin n, G.Adj r w ∧ G.Adj w u) : G.Connected := by
  have hr (u : Fin n) : G.Reachable r u := by
    rcases h u with rfl | h1 | ⟨_, h1, h2⟩
    exacts [.refl u, h1.reachable, h1.reachable.trans h2.reachable]
  exact { preconnected := fun u v ↦ (hr u).symm.trans (hr v), nonempty := ⟨r⟩ }

private def degGeFourCore {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun x ↦ 4 ≤ (G.neighborFinset x).card

private lemma subset_degFilter_of_isClique {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {S A : Finset V} {k : ℕ} (hS : G.IsClique (S : Set V)) (hSA : S ⊆ A)
    (hk : k + 1 ≤ S.card) : S ⊆ A.filter fun x ↦ k ≤ (A.filter (G.Adj x ·)).card := fun x hx ↦ by
  classical
  refine Finset.mem_filter.mpr ⟨hSA hx, ?_⟩
  have hs : S.erase x ⊆ A.filter (G.Adj x ·) := fun y hy ↦
    Finset.mem_filter.mpr ⟨hSA (Finset.mem_of_mem_erase hy),
      hS hx (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm⟩
  have := Finset.card_le_card hs; rw [Finset.card_erase_of_mem hx] at this; omega

private lemma cliqueNum_eq_four_of_core {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C₀ : Finset V} (hC₀_card : C₀.card = 4)
    (hC₀_cl : G.IsClique (C₀ : Set V))
    (hcore : ((degGeFourCore G).filter fun x ↦
      4 ≤ ((degGeFourCore G).filter (G.Adj x ·)).card).card ≤ 4) : G.cliqueNum = 4 := by
  refine le_antisymm ?_ (hC₀_card ▸ hC₀_cl.card_le_cliqueNum)
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  rw [← hS.card_eq]; by_contra! hgt
  have hSD : S ⊆ degGeFourCore G := by
    simpa [degGeFourCore, neighborFinset] using
      subset_degFilter_of_isClique hS.isClique (Finset.subset_univ S) hgt
  have := (Finset.card_le_card (subset_degFilter_of_isClique hS.isClique hSD hgt)).trans hcore
  omega

private lemma eq_closedNbr_of_clique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcore : ((degGeFourCore G).filter fun x ↦
      3 ≤ ((degGeFourCore G).filter (G.Adj x ·)).card).card ≤ 3)
    {C : Finset V} (hC_card : C.card = 4) (hC_cl : G.IsClique (C : Set V)) :
    ∃ x ∉ degGeFourCore G, C = insert x (G.neighborFinset x) := by
  obtain ⟨x, hxC, hxD⟩ := Finset.not_subset.mp fun hCD ↦ by
    have := (Finset.card_le_card (subset_degFilter_of_isClique hC_cl hCD (by omega))).trans hcore
    omega
  have hdeg : (G.neighborFinset x).card ≤ 3 := by
    simp only [degGeFourCore, Finset.mem_filter, Finset.mem_univ, true_and] at hxD; omega
  refine ⟨x, hxD, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by have := Finset.card_insert_le x (G.neighborFinset x); omega)⟩
  exact (eq_or_ne y x).elim (by simp +contextual) fun hyx ↦
    Finset.mem_insert_of_mem ((mem_neighborFinset G x y).mpr (hC_cl hxC hy hyx.symm))

private lemma stageBlocks_eq_empty_of_not {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : ℕ} (h : ∀ X : Finset V, X ⊆ remVerts G s → ¬ IsStageBlock G s X) :
    stageBlocks G s = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun X hX ↦
    h X (subset_remVerts_of_mem_stageBlocks hX) (isStageBlock_of_mem_stageBlocks hX)

private lemma remVerts_succ_of_empty {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s) (hempty : stageBlocks G s = ∅) :
    remVerts G (s + 1) = remVerts G s := by
  classical
  rw [remVerts_add_one G hs, stageVerts_def, hempty, Finset.biUnion_empty, Finset.sdiff_empty]

private lemma stageBlocks_eq_of_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : ℕ} {K : Finset (Finset V)} (hs : 1 ≤ s) (hne : ∀ X ∈ K, X.Nonempty)
    (hpd : (K : Set (Finset V)).PairwiseDisjoint id)
    (hiff : ∀ X : Finset V, (X ⊆ remVerts G s ∧ IsStageBlock G s X) ↔ X ∈ K) :
    stageBlocks G s = K := by
  classical
  have hsub : stageBlocks G s ⊆ K := fun X hX ↦
    (hiff X).mp ⟨subset_remVerts_of_mem_stageBlocks hX, isStageBlock_of_mem_stageBlocks hX⟩
  refine Finset.Subset.antisymm hsub fun X hXK ↦ by_contra fun hnot ↦ ?_
  obtain ⟨hX_rem, hX_blk⟩ := (hiff X).mpr hXK
  refine not_isStageBlock_of_subset_remVerts_succ hs (hne X hXK) (fun x hx ↦ ?_) hX_blk
  rw [remVerts_add_one G hs, stageVerts_def]
  exact Finset.mem_sdiff.mpr ⟨hX_rem hx, fun hxU ↦ by
    obtain ⟨Y, hY, hxY⟩ := Finset.mem_biUnion.mp hxU
    exact Finset.disjoint_left.mp (hpd hXK (hsub hY) fun hEq ↦ hnot (hEq ▸ hY)) hx hxY⟩

private lemma extract_apex {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {X : Finset V} (hω : G.cliqueNum = 4) (hs1 : 1 ≤ s) (hs : s < 4)
    (hblk : IsStageBlock G s X) : ∃ (C : Finset V) (v : V),
      C.card = 4 ∧ G.IsClique (C : Set V) ∧ v ∉ C ∧ X = insert v C ∧
        (C.filter fun u ↦ G.Adj v u).card = 4 - s := by
  obtain ⟨f, rfl⟩ := (isStageBlock_of_lt (by omega)).mp hblk
  let last : Fin (G.cliqueNum + 1) := ⟨G.cliqueNum, Nat.lt_succ_self _⟩
  let base : Finset (Fin (G.cliqueNum + 1)) := Finset.univ.erase last
  have hlt {i : Fin (G.cliqueNum + 1)} (hi : i ∈ base) : i.val < G.cliqueNum :=
    Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  refine ⟨base.map f.toEmbedding, f last, ?_, fun a ha b hb hab ↦ ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]; omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact f.map_rel_iff.mpr (completeSubStar_adj_of_lt (fun h ↦ hab (congrArg f h))
      (hlt hi) (hlt hj))
  · rintro hvC; obtain ⟨i, hi, hfi⟩ := Finset.mem_map.mp hvC
    exact (Finset.mem_erase.mp hi).1 (f.injective hfi)
  · rw [← Finset.insert_erase (Finset.mem_univ last), Finset.map_insert]; rfl
  · rw [Finset.filter_map, Finset.card_map]
    have hEq : base.filter ((fun u ↦ G.Adj (f last) u) ∘ f.toEmbedding) =
        (completeSubStar (G.cliqueNum + 1) s).neighborFinset last := by
      ext i; simp only [Finset.mem_filter, Function.comp_apply, mem_neighborFinset]
      change (i ∈ base ∧ G.Adj (f last) (f i)) ↔ _
      rw [Finset.mem_erase, f.map_rel_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h.ne.symm, Finset.mem_univ i⟩, h⟩⟩
    rw [hEq, card_neighborFinset_eq_degree, degree_completeSubStar_last]; omega

private lemma isStageBlock_of_clique_insert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hω : G.cliqueNum = 4) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 3) {Y N : Finset V} {v : V}
    (hY_card : Y.card = 4) (hY_cl : G.IsClique (Y : Set V)) (hvY : v ∉ Y) (hNY : N ⊆ Y)
    (hN_adj : ∀ u ∈ Y, G.Adj v u ↔ u ∈ N) (hN_card : N.card = 4 - r) :
    IsStageBlock G r (insert v Y) := by
  obtain ⟨f, hf⟩ := exists_embedding_completeSubStar_of_isClique (G := G) (ω := G.cliqueNum)
    (r := r) (hY_card.trans hω.symm) hY_cl hvY hr1 (by omega) hNY hN_adj (by omega)
  exact (isStageBlock_of_lt (by omega)).mpr ⟨f, hf⟩

private lemma isStageBlock_four_of_clique {V : Type*} {G : SimpleGraph V} (hω : G.cliqueNum = 4)
    {C : Finset V} (hcard : C.card = 4) (hcl : G.IsClique (C : Set V)) : IsStageBlock G 4 C :=
  (isStageBlock_of_ge hω.le).mpr ⟨by omega, hcl⟩

private lemma card_isClique_of_ge {V : Type*} {G : SimpleGraph V} (hω : G.cliqueNum = 4)
    {s : ℕ} (hs : 4 ≤ s) {X : Finset V} (hblk : IsStageBlock G s X) :
    X.card = 8 - s ∧ G.IsClique (X : Set V) := by
  obtain ⟨hc, hcl⟩ := (isStageBlock_of_ge (hω ▸ hs)).mp hblk; exact ⟨by omega, hcl⟩

/-! ### Counterexample 1: Unguarded `≠` in Claim `(V)` -/

/-- Connected 9-vertex graph (`ω = 4`) gluing `K_5^{-1}` on `{0..4}` to `K_4` on `{5..8}` by
`{0, 5}`. -/
def claimVCounterexampleGraph : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ ((u.val < 5 ∧ v.val < 5 ∧ ¬ ((u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))) ∨
    (5 ≤ u.val ∧ 5 ≤ v.val) ∨ (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency on `claimVCounterexampleGraph`. -/
instance instDecidableRelClaimVAdj : DecidableRel claimVCounterexampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u.val < 5 ∧ v.val < 5 ∧ ¬ ((u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))) ∨
      (5 ≤ u.val ∧ 5 ≤ v.val) ∨ (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0))))

private abbrev G₁ : SimpleGraph (Fin 9) := claimVCounterexampleGraph

/-- `claimVCounterexampleGraph` is connected. -/
theorem connected_claimVCounterexampleGraph : claimVCounterexampleGraph.Connected :=
  connected_of_two_step 0 (by decide)

/-- `claimVCounterexampleGraph` has clique number `4`. -/
theorem cliqueNum_claimVCounterexampleGraph : claimVCounterexampleGraph.cliqueNum = 4 :=
  cliqueNum_eq_four_of_core (C₀ := {5, 6, 7, 8}) (by decide)
    (isClique_of_forall_mem (by decide)) (by decide)

private lemma hω₁ : G₁.cliqueNum = 4 := cliqueNum_claimVCounterexampleGraph

/-- The unique stage-`1` block of `claimVCounterexampleGraph` is `{0, 1, 2, 3, 4}`. -/
theorem stageBlocks_one_claimVCounterexampleGraph :
    stageBlocks claimVCounterexampleGraph 1 = {{0, 1, 2, 3, 4}} := by
  refine stageBlocks_eq_of_iff (le_refl 1) (by simp) (by simp) fun X ↦ ?_
  simp only [remVerts_one, Finset.subset_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hblk ↦ ?_, fun hEq ↦ ?_⟩
  · obtain ⟨C, v, hC_card, hC_cl, hvC, rfl, hdeg⟩ := extract_apex hω₁ (le_refl 1) (by omega) hblk
    obtain ⟨x, hxD, rfl⟩ := eq_closedNbr_of_clique (by decide) hC_card hC_cl
    have hsub : insert v (insert x (G₁.neighborFinset x)) ⊆ {0, 1, 2, 3, 4} :=
      (by decide : ∀ x v : Fin 9, x ∉ degGeFourCore G₁ → v ∉ insert x (G₁.neighborFinset x) →
        ((insert x (G₁.neighborFinset x)).filter (G₁.Adj v ·)).card = 3 →
        insert v (insert x (G₁.neighborFinset x)) ⊆ {0, 1, 2, 3, 4}) x v hxD hvC hdeg
    exact Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_insert_of_notMem hvC, hC_card]; decide)
  · subst hEq; rw [show ({0, 1, 2, 3, 4} : Finset (Fin 9)) = insert 4 {0, 1, 2, 3} by decide]
    exact isStageBlock_of_clique_insert hω₁ (le_refl 1) (by omega) (N := {0, 1, 2}) (by decide)
      (isClique_of_forall_mem (by decide)) (by decide) (by decide) (by decide) (by decide)

/-- The unique stage-`4` block of `claimVCounterexampleGraph` is `{5, 6, 7, 8}`. -/
theorem stageBlocks_four_claimVCounterexampleGraph :
    stageBlocks claimVCounterexampleGraph 4 = {{5, 6, 7, 8}} := by
  have hrem2 : remVerts G₁ 2 = {5, 6, 7, 8} := by
    rw [remVerts_add_one _ (le_refl 1), remVerts_one, stageVerts_def,
      stageBlocks_one_claimVCounterexampleGraph, Finset.singleton_biUnion]; decide
  have hempty {s : ℕ} (hs : s < 4) (hrem : remVerts G₁ s = {5, 6, 7, 8}) : stageBlocks G₁ s = ∅ :=
    stageBlocks_eq_empty_of_not fun X hX hblk ↦ by
      have hcard := hblk.card_eq
      rw [hω₁, ite_eq_left_iff.mpr fun h ↦ (h hs).elim] at hcard
      have := (Finset.card_le_card (hrem ▸ hX)).trans
        (by decide : ({5, 6, 7, 8} : Finset (Fin 9)).card ≤ 4)
      omega
  have hrem3 := (remVerts_succ_of_empty (by omega) (hempty (by omega) hrem2)).trans hrem2
  have hrem4 := (remVerts_succ_of_empty (by omega) (hempty (by omega) hrem3)).trans hrem3
  refine stageBlocks_eq_of_iff (by omega) (by simp) (by simp) fun X ↦ ?_
  rw [hrem4, Finset.mem_singleton]
  refine ⟨fun ⟨hX, hblk⟩ ↦ Finset.eq_of_subset_of_card_le hX ?_, fun hEq ↦ ?_⟩
  · rw [(card_isClique_of_ge hω₁ (le_refl 4) hblk).1]; decide
  · subst hEq; exact ⟨Finset.Subset.refl _,
      isStageBlock_four_of_clique hω₁ (by decide) (isClique_of_forall_mem (by decide))⟩

/-- Counterexample to unguarded `x^Γ_{i, l_1} ≠ x^ω_{j, l_2}` in Claim `(V)`. -/
theorem claim_V_literal_counterexample :
    ∃ (h1 : 1 < claimVCounterexampleGraph.cliqueNum)
      (X Y : Finset (Fin 9)) (hX : X ∈ stageBlocks claimVCounterexampleGraph 1)
      (l₁ : Fin (claimVCounterexampleGraph.cliqueNum + 1)) (y : Fin 9),
      Y ∈ stageBlocks claimVCounterexampleGraph claimVCounterexampleGraph.cliqueNum ∧
      y ∈ Y ∧ starVertex hX h1 l₁ ≠ y ∧ ∀ z ∈ Y, ¬ Nonempty (pathGraph 3 ≃g
        claimVCounterexampleGraph.induce ({starVertex hX h1 l₁, y, z} : Set (Fin 9))) := by
  have h1 : 1 < G₁.cliqueNum := by rw [hω₁]; omega
  have hX : ({0, 1, 2, 3, 4} : Finset (Fin 9)) ∈ stageBlocks G₁ 1 := by
    rw [stageBlocks_one_claimVCounterexampleGraph]; simp
  have hY : ({5, 6, 7, 8} : Finset (Fin 9)) ∈ stageBlocks G₁ G₁.cliqueNum := by
    rw [hω₁, stageBlocks_four_claimVCounterexampleGraph]; simp
  obtain ⟨l₁, hl₁⟩ := exists_starVertex_eq hX h1 (v := (1 : Fin 9)) (by decide)
  refine ⟨h1, {0, 1, 2, 3, 4}, {5, 6, 7, 8}, hX, l₁, 5, hY, by decide, by rw [hl₁]; decide,
    fun z hz ↦ ?_⟩
  rw [hl₁]; exact not_pathGraph_three_iso_of_isolated (by decide)
    ((by decide : ∀ z ∈ ({5, 6, 7, 8} : Finset (Fin 9)), ¬ G₁.Adj 1 z) z hz)

/-! ### Counterexample 2: Restricted base index `z ∈ [ω(G)]` in Step `(Γ.6)` -/

/-- Connected 17-vertex graph (`ω = 4`) joining apex `4` of `K_5^{-2}` on `{0..4}` to three
disjoint `K_4` cliques `{5..8}`, `{9..12}`, `{13..16}` via `{4, 5}`, `{4, 9}`, `{4, 13}`. -/
def stepGammaSixCounterexampleGraph : SimpleGraph (Fin 17) where
  Adj u v := u ≠ v ∧ ((u.val < 5 ∧ v.val < 5 ∧
      ¬ ((u = 4 ∧ (v = 2 ∨ v = 3)) ∨ (v = 4 ∧ (u = 2 ∨ u = 3)))) ∨
    (5 ≤ u.val ∧ u.val < 9 ∧ 5 ≤ v.val ∧ v.val < 9) ∨
    (9 ≤ u.val ∧ u.val < 13 ∧ 9 ≤ v.val ∧ v.val < 13) ∨ (13 ≤ u.val ∧ 13 ≤ v.val) ∨
    (u = 4 ∧ (v = 5 ∨ v = 9 ∨ v = 13)) ∨ (v = 4 ∧ (u = 5 ∨ u = 9 ∨ u = 13)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨hu, hv, hn⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨hu, hv⟩ | h4 | h4
    exacts [Or.inl ⟨hv, hu, (hn ·.symm)⟩, Or.inr (Or.inl ⟨c, d, a, b⟩),
      Or.inr (Or.inr (Or.inl ⟨c, d, a, b⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hu⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidable adjacency on `stepGammaSixCounterexampleGraph`. -/
instance instDecidableRelStepGammaSixAdj : DecidableRel stepGammaSixCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < 5 ∧ v.val < 5 ∧
      ¬ ((u = 4 ∧ (v = 2 ∨ v = 3)) ∨ (v = 4 ∧ (u = 2 ∨ u = 3)))) ∨
    (5 ≤ u.val ∧ u.val < 9 ∧ 5 ≤ v.val ∧ v.val < 9) ∨
    (9 ≤ u.val ∧ u.val < 13 ∧ 9 ≤ v.val ∧ v.val < 13) ∨ (13 ≤ u.val ∧ 13 ≤ v.val) ∨
    (u = 4 ∧ (v = 5 ∨ v = 9 ∨ v = 13)) ∨ (v = 4 ∧ (u = 5 ∨ u = 9 ∨ u = 13)))))

private abbrev G₂ : SimpleGraph (Fin 17) := stepGammaSixCounterexampleGraph
private abbrev base17 : Finset (Fin 17) := {0, 1, 2, 3}

/-- `stepGammaSixCounterexampleGraph` is connected. -/
theorem connected_stepGammaSixCounterexampleGraph : stepGammaSixCounterexampleGraph.Connected :=
  connected_of_two_step 4 (by decide)

/-- `stepGammaSixCounterexampleGraph` has clique number `4`. -/
theorem cliqueNum_stepGammaSixCounterexampleGraph :
    stepGammaSixCounterexampleGraph.cliqueNum = 4 :=
  cliqueNum_eq_four_of_core (C₀ := base17) (by decide)
    (isClique_of_forall_mem (by decide)) (by decide)

private lemma hω₂ : G₂.cliqueNum = 4 := cliqueNum_stepGammaSixCounterexampleGraph

private def isTailBlock (B : Finset (Fin 17)) : Prop :=
  B = {5, 6, 7, 8} ∨ B = {9, 10, 11, 12} ∨ B = {13, 14, 15, 16}

private lemma tailBlock_nbr_card {B : Finset (Fin 17)} (hB : isTailBlock B) {w : Fin 17}
    (hw : w ∉ B) : (B.filter (G₂.Adj w ·)).card ≤ 1 ∧
      (w ≠ 4 → (B.filter (G₂.Adj w ·)).card = 0) := by
  rcases hB with rfl | rfl | rfl <;> revert w hw <;> decide

private lemma eq_of_four_clique_stepGammaSix {C : Finset (Fin 17)} (hC_card : C.card = 4)
    (hC_cl : G₂.IsClique (C : Set (Fin 17))) : C = base17 ∨ isTailBlock C := by
  obtain ⟨x, hxD, rfl⟩ := eq_closedNbr_of_clique (by decide) hC_card hC_cl
  exact (by decide : ∀ x ∉ degGeFourCore G₂, insert x (G₂.neighborFinset x) = base17 ∨
    (insert x (G₂.neighborFinset x) = {5, 6, 7, 8} ∨
      insert x (G₂.neighborFinset x) = {9, 10, 11, 12} ∨
      insert x (G₂.neighborFinset x) = {13, 14, 15, 16})) x hxD

private lemma eq_A_of_isStageBlock_le_two {s : ℕ} {X : Finset (Fin 17)}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hblk : IsStageBlock G₂ s X) :
    X = {0, 1, 2, 3, 4} ∧ s = 2 := by
  obtain ⟨C, v, hC_card, hC_cl, hvC, rfl, hdeg⟩ := extract_apex hω₂ hs1 (by omega) hblk
  rcases eq_of_four_clique_stepGammaSix hC_card hC_cl with rfl | hB
  · obtain ⟨rfl, hc⟩ : v = 4 ∧ (base17.filter (G₂.Adj v ·)).card = 2 :=
      (by decide : ∀ w ∉ base17, 2 ≤ (base17.filter (G₂.Adj w ·)).card →
        w = 4 ∧ (base17.filter (G₂.Adj w ·)).card = 2) v hvC (by omega)
    exact ⟨by decide, by omega⟩
  · have := (tailBlock_nbr_card hB hvC).1; omega

/-- `stepGammaSixCounterexampleGraph` has no stage-`1` blocks (`K_1(G) = ∅`). -/
theorem stageBlocks_one_stepGammaSixCounterexampleGraph :
    stageBlocks stepGammaSixCounterexampleGraph 1 = ∅ :=
  stageBlocks_eq_empty_of_not fun _ _ hblk ↦ by
    have := (eq_A_of_isStageBlock_le_two (le_refl 1) (by omega) hblk).2; omega

/-- The unique stage-`2` block of `stepGammaSixCounterexampleGraph` is `{0, 1, 2, 3, 4}`. -/
theorem stageBlocks_two_stepGammaSixCounterexampleGraph :
    stageBlocks stepGammaSixCounterexampleGraph 2 = {{0, 1, 2, 3, 4}} := by
  have hrem2 := (remVerts_succ_of_empty (le_refl 1)
    stageBlocks_one_stepGammaSixCounterexampleGraph).trans (remVerts_one _)
  refine stageBlocks_eq_of_iff (by omega) (by simp) (by simp) fun X ↦ ?_
  rw [hrem2]; simp only [Finset.subset_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hblk ↦ (eq_A_of_isStageBlock_le_two (by omega) (le_refl 2) hblk).1, fun hEq ↦ ?_⟩
  subst hEq; rw [show ({0, 1, 2, 3, 4} : Finset (Fin 17)) = insert 4 base17 by decide]
  exact isStageBlock_of_clique_insert hω₂ (by omega) (by omega) (N := {0, 1}) (by decide)
    (isClique_of_forall_mem (by decide)) (by decide) (by decide) (by decide) (by decide)

/-- Stage-`4` blocks of `stepGammaSixCounterexampleGraph`: `{5..8}`, `{9..12}`, `{13..16}`. -/
theorem stageBlocks_four_stepGammaSixCounterexampleGraph :
    stageBlocks stepGammaSixCounterexampleGraph 4 =
      {{5, 6, 7, 8}, {9, 10, 11, 12}, {13, 14, 15, 16}} := by
  have hrem2 := (remVerts_succ_of_empty (le_refl 1)
    stageBlocks_one_stepGammaSixCounterexampleGraph).trans (remVerts_one _)
  have hrem3 : remVerts G₂ 3 = Finset.univ \ {0, 1, 2, 3, 4} := by
    rw [remVerts_add_one _ (by omega), hrem2, stageVerts_def,
      stageBlocks_two_stepGammaSixCounterexampleGraph, Finset.singleton_biUnion]; rfl
  have hempty3 : stageBlocks G₂ 3 = ∅ := stageBlocks_eq_empty_of_not fun X hX hblk ↦ by
    obtain ⟨C, v, hC_card, hC_cl, hvC, rfl, hdeg⟩ := extract_apex hω₂ (by omega) (by omega) hblk
    rw [hrem3] at hX; rcases eq_of_four_clique_stepGammaSix hC_card hC_cl with rfl | hB
    · exact (Finset.mem_sdiff.mp (hX (Finset.mem_insert_of_mem (by decide : 0 ∈ base17)))).2
        (by decide)
    · have hvR := hX (Finset.mem_insert_self v C)
      have := (tailBlock_nbr_card hB hvC).2 fun h ↦ (Finset.mem_sdiff.mp hvR).2 (by rw [h]; decide)
      omega
  have hrem4 := (remVerts_succ_of_empty (by omega) hempty3).trans hrem3
  refine stageBlocks_eq_of_iff (by omega) ?_ ?_ fun X ↦ ?_
  · intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> decide
  · intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact (hAB rfl).elim | decide
  · rw [hrem4]; refine ⟨fun ⟨hXR, hblk⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · obtain ⟨hc, hcl⟩ := card_isClique_of_ge hω₂ (le_refl 4) hblk
      rcases eq_of_four_clique_stepGammaSix hc hcl with rfl | (rfl | rfl | rfl)
      exacts [((Finset.mem_sdiff.mp (hXR (by decide : 0 ∈ base17))).2 (by decide)).elim,
        by simp, by simp, by simp]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact ⟨by decide,
        isStageBlock_four_of_clique hω₂ (by decide) (isClique_of_forall_mem (by decide))⟩

/-- Counterexample to `z ∈ [ω(G)]` in Step `(Γ.6)`. -/
theorem step_gamma_six_base_index_counterexample :
    let G := stepGammaSixCounterexampleGraph
    ∃ (h2 : 2 < G.cliqueNum) (X : Finset (Fin 17)) (hX : X ∈ stageBlocks G 2),
      stageBlocks G 1 = ∅ ∧
      ((stageBlocks G G.cliqueNum).filter fun Y ↦ ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y).card = 3 ∧
      ∀ Y ∈ stageBlocks G G.cliqueNum, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ z : Fin (G.cliqueNum + 1),
        z.val < G.cliqueNum →
        ¬ Nonempty (pathGraph 3 ≃g G.induce ({starVertex hX h2 z, y₁, y₂} : Set (Fin 17))) := by
  intro G
  have h2 : 2 < G.cliqueNum := by rw [hω₂]; omega
  let X : Finset (Fin 17) := {0, 1, 2, 3, 4}
  have hX : X ∈ stageBlocks G 2 := by rw [stageBlocks_two_stepGammaSixCounterexampleGraph]; simp [X]
  refine ⟨h2, X, hX, stageBlocks_one_stepGammaSixCounterexampleGraph, ?_, ?_⟩
  · change ((stageBlocks G₂ G₂.cliqueNum).filter _).card = 3
    rw [hω₂, stageBlocks_four_stepGammaSixCounterexampleGraph, Finset.filter_eq_self.mpr]
    · have hne {A B : Finset (Fin 17)} (u : Fin 17) (huA : u ∈ A) (huB : u ∉ B) : A ≠ B :=
        fun h ↦ huB (h ▸ huA)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr (hne 9 (by decide) (by decide))
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne 5 (by decide) (by decide), hne 5 (by decide) (by decide)⟩
    · intro Y hY; simp only [Finset.mem_insert, Finset.mem_singleton] at hY
      rcases hY with rfl | rfl | rfl
      exacts [⟨4, by decide, 5, by decide, by decide⟩, ⟨4, by decide, 9, by decide, by decide⟩,
        ⟨4, by decide, 13, by decide, by decide⟩]
  · intro Y hY y₁ hy₁ y₂ hy₂ z hz
    have hsub := starBaseClique_subset hX h2
    have hbase_eq : starBaseClique hX h2 = base17 := by
      rcases eq_of_four_clique_stepGammaSix ((card_starBaseClique hX h2).trans hω₂)
          (isClique_starBaseClique hX h2) with h | (h | h | h)
      exacts [h, absurd (h ▸ hsub) (by decide), absurd (h ▸ hsub) (by decide),
        absurd (h ▸ hsub) (by decide)]
    have hu : starVertex hX h2 z ∈ base17 := by
      rw [← hbase_eq]; exact (mem_starBaseClique_iff hX h2).mpr ⟨z, hz, rfl⟩
    change Y ∈ stageBlocks G₂ G₂.cliqueNum at hY
    rw [hω₂, stageBlocks_four_stepGammaSixCounterexampleGraph] at hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    have hno {w : Fin 17} (hw : w ∈ Y) : ¬ G.Adj (starVertex hX h2 z) w := by
      rcases hY with rfl | rfl | rfl <;>
        exact (by decide : ∀ u ∈ base17, ∀ w ∈ _, ¬ G₂.Adj u w) _ hu w hw
    exact not_pathGraph_three_iso_of_isolated (hno hy₁) (hno hy₂)

/-! ### Counterexample 3: Including `V_{2ω(G) - 1}` in Step `(2ω(G) - 3.2)` -/

/-- Connected 10-vertex graph (`ω = 4`) with `K_4` on `{0..3}` and six leaves `{4..9}` at `0`. -/
def stepLastIsolatedCounterexampleGraph : SimpleGraph (Fin 10) where
  Adj u v := u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (u = 0 ∧ 4 ≤ v.val) ∨ (v = 0 ∧ 4 ≤ u.val))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency on `stepLastIsolatedCounterexampleGraph`. -/
instance instDecidableRelStepLastIsolatedAdj :
    DecidableRel stepLastIsolatedCounterexampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (u = 0 ∧ 4 ≤ v.val) ∨ (v = 0 ∧ 4 ≤ u.val))))

private abbrev G₃ : SimpleGraph (Fin 10) := stepLastIsolatedCounterexampleGraph
private abbrev base10 : Finset (Fin 10) := {0, 1, 2, 3}
private abbrev leaves10 : Finset (Fin 10) := {4, 5, 6, 7, 8, 9}

/-- `stepLastIsolatedCounterexampleGraph` is connected. -/
theorem connected_stepLastIsolatedCounterexampleGraph :
    stepLastIsolatedCounterexampleGraph.Connected :=
  connected_of_two_step 0 (by decide)

/-- `stepLastIsolatedCounterexampleGraph` has clique number `4`. -/
theorem cliqueNum_stepLastIsolatedCounterexampleGraph :
    stepLastIsolatedCounterexampleGraph.cliqueNum = 4 :=
  cliqueNum_eq_four_of_core (C₀ := base10) (by decide)
    (isClique_of_forall_mem (by decide)) (by decide)

private lemma hω₃ : G₃.cliqueNum = 4 := cliqueNum_stepLastIsolatedCounterexampleGraph

private lemma eq_four_clique_stepLastIsolated {C : Finset (Fin 10)} (hC_card : C.card = 4)
    (hC_cl : G₃.IsClique (C : Set (Fin 10))) : C = base10 := by
  obtain ⟨x, hxD, hEq⟩ := eq_closedNbr_of_clique (by decide) hC_card hC_cl
  exact hEq.trans ((by decide : ∀ x ∉ degGeFourCore G₃,
    (insert x (G₃.neighborFinset x)).card = 4 → insert x (G₃.neighborFinset x) = base10)
    x hxD (hEq ▸ hC_card))

private lemma not_isStageBlock_le_two_stepLastIsolated {s : ℕ} {X : Finset (Fin 10)}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) : ¬ IsStageBlock G₃ s X := fun hblk ↦ by
  obtain ⟨C, v, hC_card, hC_cl, hvC, _, hdeg⟩ := extract_apex hω₃ hs1 (by omega) hblk
  obtain rfl := eq_four_clique_stepLastIsolated hC_card hC_cl
  have := (by decide : ∀ w ∉ base10, (base10.filter (G₃.Adj w ·)).card ≤ 1) v hvC
  omega

/-- `stepLastIsolatedCounterexampleGraph` has no stage-`1` blocks. -/
theorem stageBlocks_one_stepLastIsolatedCounterexampleGraph :
    stageBlocks stepLastIsolatedCounterexampleGraph 1 = ∅ :=
  stageBlocks_eq_empty_of_not fun _ _ ↦
    not_isStageBlock_le_two_stepLastIsolated (le_refl 1) (by omega)

/-- `stepLastIsolatedCounterexampleGraph` has no stage-`2` blocks. -/
theorem stageBlocks_two_stepLastIsolatedCounterexampleGraph :
    stageBlocks stepLastIsolatedCounterexampleGraph 2 = ∅ :=
  stageBlocks_eq_empty_of_not fun _ _ ↦
    not_isStageBlock_le_two_stepLastIsolated (by omega) (le_refl 2)

private lemma decomp_stepLastIsolated :
    ∃ v₀ ∈ leaves10, stageBlocks G₃ 3 = {insert v₀ base10} ∧ stageBlocks G₃ 4 = ∅ ∧
      stageBlocks G₃ 5 = ∅ ∧ stageBlocks G₃ 6 = ∅ ∧ remVerts G₃ 7 = leaves10.erase v₀ := by
  have hrem3 : remVerts G₃ 3 = Finset.univ :=
    (remVerts_succ_of_empty (by omega) stageBlocks_two_stepLastIsolatedCounterexampleGraph).trans
      ((remVerts_succ_of_empty (le_refl 1)
        stageBlocks_one_stepLastIsolatedCounterexampleGraph).trans (remVerts_one _))
  have hform (X : Finset (Fin 10)) (hX : X ∈ stageBlocks G₃ 3) :
      ∃ v₀ ∈ leaves10, X = insert v₀ base10 := by
    obtain ⟨C, v₀, hC_card, hC_cl, hv₀C, rfl, -⟩ :=
      extract_apex hω₃ (by omega) (by omega) (isStageBlock_of_mem_stageBlocks hX)
    obtain rfl := eq_four_clique_stepLastIsolated hC_card hC_cl
    exact ⟨v₀, (by decide : ∀ w ∉ base10, w ∈ leaves10) v₀ hv₀C, rfl⟩
  have hne : (stageBlocks G₃ 3).Nonempty := by_contra fun hempty ↦ by
    have hrem4 := (remVerts_succ_of_empty (by omega)
      (Finset.not_nonempty_iff_eq_empty.mp hempty)).trans hrem3
    exact not_isStageBlock_of_subset_remVerts_succ (by omega) ⟨4, by simp⟩
      (by rw [hrem4]; exact Finset.subset_univ _)
      (isStageBlock_of_clique_insert hω₃ (by omega) (le_refl 3) (Y := base10) (N := {0}) (v := 4)
        (by decide) (isClique_of_forall_mem (by decide)) (by decide) (by decide) (by decide)
        (by decide))
  obtain ⟨X, hX⟩ := hne; obtain ⟨v₀, hv₀, hX_eq⟩ := hform X hX
  have hEq3 : stageBlocks G₃ 3 = {insert v₀ base10} := by
    refine Finset.Subset.antisymm (fun Y hY ↦ ?_) (Finset.singleton_subset_iff.mpr (hX_eq ▸ hX))
    obtain ⟨_, -, hY_eq⟩ := hform Y hY; rw [Finset.mem_singleton]; by_contra hYX
    exact Finset.disjoint_left.mp (disjoint_of_mem_stageBlocks hX hY (Ne.symm (hX_eq ▸ hYX)))
      (by rw [hX_eq]; simp : (0 : Fin 10) ∈ X) (by rw [hY_eq]; simp)
  have hrem4 : remVerts G₃ 4 = leaves10.erase v₀ := by
    rw [remVerts_add_one G₃ (by omega), hrem3, stageVerts_def, hEq3, Finset.singleton_biUnion]
    exact (by decide : ∀ w ∈ leaves10,
      (Finset.univ : Finset (Fin 10)) \ insert w base10 = leaves10.erase w) v₀ hv₀
  have hstep {s : ℕ} (hs4 : 4 ≤ s) (hs6 : s ≤ 6) (hrem : remVerts G₃ s = leaves10.erase v₀) :
      stageBlocks G₃ s = ∅ ∧ remVerts G₃ (s + 1) = leaves10.erase v₀ := by
    have he : stageBlocks G₃ s = ∅ := stageBlocks_eq_empty_of_not fun Y hY hblk ↦ by
      obtain ⟨hcard, hcl⟩ := card_isClique_of_ge hω₃ hs4 hblk
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
      have hsub := (hrem ▸ hY).trans (Finset.erase_subset v₀ _)
      exact (by decide : ∀ u ∈ leaves10, ∀ w ∈ leaves10, ¬ G₃.Adj u w)
        a (hsub ha) b (hsub hb) (hcl ha hb hab)
    exact ⟨he, (remVerts_succ_of_empty (by omega) he).trans hrem⟩
  obtain ⟨he4, hrem5⟩ := hstep (le_refl 4) (by omega) hrem4
  obtain ⟨he5, hrem6⟩ := hstep (by omega) (by omega) hrem5
  obtain ⟨he6, hrem7⟩ := hstep (by omega) (le_refl 6) hrem6
  exact ⟨v₀, hv₀, hEq3, he4, he5, he6, hrem7⟩

/-- `stepLastIsolatedCounterexampleGraph` has exactly `1` stage-`3` block. -/
theorem card_stageBlocks_three_stepLastIsolatedCounterexampleGraph :
    (stageBlocks stepLastIsolatedCounterexampleGraph 3).card = 1 := by
  obtain ⟨_, _, hEq, -⟩ := decomp_stepLastIsolated; rw [hEq, Finset.card_singleton]

/-- `stepLastIsolatedCounterexampleGraph` has no stage-`4` blocks (`K_4(G) = ∅`). -/
theorem stageBlocks_four_stepLastIsolatedCounterexampleGraph :
    stageBlocks stepLastIsolatedCounterexampleGraph 4 = ∅ :=
  decomp_stepLastIsolated.choose_spec.2.2.1

/-- `stepLastIsolatedCounterexampleGraph` has no stage-`5` blocks (`K_5(G) = ∅`). -/
theorem stageBlocks_five_stepLastIsolatedCounterexampleGraph :
    stageBlocks stepLastIsolatedCounterexampleGraph 5 = ∅ :=
  decomp_stepLastIsolated.choose_spec.2.2.2.1

/-- `stepLastIsolatedCounterexampleGraph` has no stage-`6` blocks (`K_6(G) = ∅`). -/
theorem stageBlocks_six_stepLastIsolatedCounterexampleGraph :
    stageBlocks stepLastIsolatedCounterexampleGraph 6 = ∅ :=
  decomp_stepLastIsolated.choose_spec.2.2.2.2.1

/-- Five isolated remainder vertices lie in `stageVerts stepLastIsolatedCounterexampleGraph 7`. -/
theorem card_stageVerts_seven_stepLastIsolatedCounterexampleGraph :
    (stageVerts stepLastIsolatedCounterexampleGraph 7).card = 5 := by
  obtain ⟨v₀, hv₀, -, -, -, -, hrem7⟩ := decomp_stepLastIsolated
  have hlast := stageVerts_last_eq_remVerts (G := G₃) (by rw [hω₃]; omega)
  rw [hω₃] at hlast; change (stageVerts G₃ 7).card = 5
  rw [hlast, hrem7, Finset.card_erase_of_mem hv₀]; decide

/-- Counterexample to appending `V_{2ω(G) - 1}` in Step `(2ω(G) - 3.2)`. -/
theorem step_last_isolated_union_exceeds_bound :
    let G := stepLastIsolatedCounterexampleGraph
    (∃ X ∈ stageBlocks G 3, ∃ S₀ : Finset (Fin 10),
      S₀ ⊆ X ∧ S₀.card = 3 ∧ G.IsLocalAdjMetricGenerator (S₀ : Set (Fin 10))) ∧
    ∀ X ∈ stageBlocks G 3, ∀ S₀ : Finset (Fin 10), S₀ ⊆ X → S₀.card = 3 →
      Disjoint S₀ (stageVerts G (2 * G.cliqueNum - 1)) ∧
      (S₀ ∪ stageVerts G (2 * G.cliqueNum - 1)).card = 8 ∧
      (G.cliqueNum - 1) * S₀.card ≤ (G.cliqueNum - 2) * Fintype.card (Fin 10) ∧
      ¬ ((G.cliqueNum - 1) * (S₀ ∪ stageVerts G (2 * G.cliqueNum - 1)).card ≤
          (G.cliqueNum - 2) * Fintype.card (Fin 10)) := by
  intro G; refine ⟨?_, fun X hX S₀ hS₀X hS₀_card ↦ ?_⟩
  · obtain ⟨v₀, hv₀, hEq3, -⟩ := decomp_stepLastIsolated
    have hX : insert v₀ base10 ∈ stageBlocks G 3 := by rw [hEq3]; simp
    have hsub := (by decide : ∀ w ∈ leaves10, ({1, 2, w} : Finset (Fin 10)) ⊆ insert w base10 ∧
      ({1, 2, w} : Finset (Fin 10)).card = 3 ∧ ∀ x y : Fin 10, G₃.Adj x y →
        ∃ v ∈ ({1, 2, w} : Finset (Fin 10)), (G₃.Adj v x ↔ ¬ G₃.Adj v y)) v₀ hv₀
    refine ⟨insert v₀ base10, hX, {1, 2, v₀}, hsub.1, hsub.2.1, ?_⟩
    rw [isLocalAdjMetricGenerator_iff_adj]
    intro x y hadj; obtain ⟨v, hv, hsep⟩ := hsub.2.2 x y hadj; exact ⟨v, hv, hsep⟩
  · have hω : G.cliqueNum = 4 := hω₃
    have hdisj : Disjoint S₀ (stageVerts G (2 * G.cliqueNum - 1)) :=
      Disjoint.mono_left (fun z hz ↦ mem_stageVerts_iff.mpr ⟨X, hX, hS₀X hz⟩)
        (disjoint_stageVerts_of_lt G (by omega) (by omega))
    have hcard7 : (stageVerts G (2 * G.cliqueNum - 1)).card = 5 := by
      rw [hω]; exact card_stageVerts_seven_stepLastIsolatedCounterexampleGraph
    have hunion : (S₀ ∪ stageVerts G (2 * G.cliqueNum - 1)).card = 8 := by
      rw [Finset.card_union_of_disjoint hdisj, hS₀_card, hcard7]
    refine ⟨hdisj, hunion, ?_, ?_⟩ <;> [rw [hS₀_card, hω, Fintype.card_fin];
      rw [hunion, hω, Fintype.card_fin]] <;> omega

end Papers.arxiv_2507_13777
