module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Li, Tran Nam Trung, Guangjun Zhu,
   "Associated primes of powers of edge ideals of edge-weighted trees", arXiv:2509.04774v1,
   https://arxiv.org/abs/2509.04774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04774.MainTheorem

/-!
# Weighted Path Example (`main.tex:653–661`)

This module formalizes the concluding weighted path example from Section 2 of
Jiaxin Li, Tran Nam Trung, and Guangjun Zhu, *Associated primes of powers of edge ideals of
edge-weighted trees* (`arXiv:2509.04774v1`): for `4 ≤ n` and any field `K`, the `n`-vertex path
`SimpleGraph.pathGraph n` with edge weights `1, …, 1, 2` has `astab I(G_ω) = n - 2`.

## Main declarations

- `Papers.arxiv_2509_04774.weightedPathWeight`,
  `Papers.arxiv_2509_04774.weightedPathWeight_def`:
  edge weight function assigning `2` to the last edge `{n - 2, n - 1}` and `1` elsewhere.
- `Papers.arxiv_2509_04774.isRootedIncreasingWeightedTree_weightedPath`,
  `Papers.arxiv_2509_04774.isIncreasingWeightedTree_weightedPath`:
  verification that `(SimpleGraph.pathGraph n, weightedPathWeight n)` is an increasing weighted
  tree (rooted at `n - 1`) for `2 ≤ n`.
- `Papers.arxiv_2509_04774.astab_weightedPath`:
  exact asymptotic stability index `astab I(G_ω) = n - 2` for `4 ≤ n` (`main.tex:653–661`).

## Source correspondence

- Section 2 weighted path example (`main.tex`, lines 653–661):
  `weightedPathWeight`, `isIncreasingWeightedTree_weightedPath`, `astab_weightedPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_04774

section WeightedPathExample

/-- Edge weight function on `SimpleGraph.pathGraph n` assigning weight `2` to the last edge
`{n - 2, n - 1}` and weight `1` to all other pairs (`main.tex:653–656`). -/
def weightedPathWeight (n : ℕ) : Sym2 (Fin n) → ℕ := fun e ↦
  if h : 2 ≤ n then
    if e = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) then 2 else 1
  else 1

/-- Definitional unfolding of `weightedPathWeight`. -/
theorem weightedPathWeight_def (n : ℕ) (e : Sym2 (Fin n)) :
    weightedPathWeight n e =
      if h : 2 ≤ n then
        if e = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) then 2 else 1
      else 1 := by
  rfl

private lemma weightedPathWeight_pos {n : ℕ} (u v : Fin n) :
    0 < weightedPathWeight n s(u, v) := by
  dsimp [weightedPathWeight]
  split_ifs <;> omega

private lemma weightedPathWeight_eq_one_of_ne_last {n : ℕ} (hn : 2 ≤ n) {u v : Fin n}
    (hu : u.1 ≠ n - 1) (hv : v.1 ≠ n - 1) :
    weightedPathWeight n s(u, v) = 1 := by
  have hne : s(u, v) ≠ s((⟨n - 2, by omega⟩ : Fin n), ⟨n - 1, by omega⟩) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hv (congr_arg Fin.val h2)
    · exact hu (congr_arg Fin.val h1)
  simp [weightedPathWeight, hn, hne]

private lemma weightedPathWeight_last {n : ℕ} (hn : 2 ≤ n) :
    weightedPathWeight n s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) = 2 := by
  simp [weightedPathWeight, hn]

/-- For `2 ≤ n`, `(SimpleGraph.pathGraph n, weightedPathWeight n)` is a rooted increasing weighted
tree with root `⟨n - 1, _⟩`. -/
theorem isRootedIncreasingWeightedTree_weightedPath {n : ℕ} (hn : 2 ≤ n) :
    IsRootedIncreasingWeightedTree (SimpleGraph.pathGraph n) (weightedPathWeight n)
      ⟨n - 1, by omega⟩ := by
  refine isRootedIncreasingWeightedTree_iff.mpr
    ⟨SimpleGraph.isTree_pathGraph.mpr (by omega),
      isPosEdgeWeight_iff.mpr fun _ _ _ ↦ weightedPathWeight_pos _ _, fun u _ p hp ↦ ?_⟩
  rw [isIncreasingWalk_iff_getVert]
  intro i hi
  have hi0 : p.getVert i ≠ ⟨n - 1, by omega⟩ := by
    intro heq
    have hinj := hp.getVert_injOn (by simp; omega) (by simp) (heq.trans p.getVert_length.symm)
    omega
  have hi1 : p.getVert (i + 1) ≠ ⟨n - 1, by omega⟩ := by
    intro heq
    have hinj := hp.getVert_injOn (by simp; omega) (by simp) (heq.trans p.getVert_length.symm)
    omega
  rw [weightedPathWeight_eq_one_of_ne_last hn (fun h ↦ hi0 (Fin.ext h)) (fun h ↦ hi1 (Fin.ext h))]
  exact weightedPathWeight_pos _ _

/-- For `2 ≤ n`, `(SimpleGraph.pathGraph n, weightedPathWeight n)` is an increasing weighted tree.
-/
theorem isIncreasingWeightedTree_weightedPath {n : ℕ} (hn : 2 ≤ n) :
    IsIncreasingWeightedTree (SimpleGraph.pathGraph n) (weightedPathWeight n) :=
  isIncreasingWeightedTree_iff.mpr
    ⟨⟨n - 1, by omega⟩, isRootedIncreasingWeightedTree_weightedPath hn⟩

private def pathWalkStep (n a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≤ b) :
    (SimpleGraph.pathGraph n).Walk ⟨a, ha⟩ ⟨b, hb⟩ :=
  if h : a = b then
    SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl (by subst h; rfl)
  else
    have ha1 : a + 1 < n := by omega
    have hadj : (SimpleGraph.pathGraph n).Adj ⟨a, ha⟩ ⟨a + 1, ha1⟩ :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    SimpleGraph.Walk.cons hadj (pathWalkStep n (a + 1) b ha1 hb (by omega))
termination_by b - a

private lemma pathWalkStep_length (n a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≤ b) :
    (pathWalkStep n a b ha hb hab).length = b - a := by
  unfold pathWalkStep
  split_ifs with h
  · simp [h]
  · have ih := pathWalkStep_length n (a + 1) b (by omega) hb (by omega)
    simp only [SimpleGraph.Walk.length_cons]
    omega
termination_by b - a

private lemma pathWalkStep_getVert (n a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≤ b)
    (j : ℕ) (hj : j ≤ b - a) :
    ((pathWalkStep n a b ha hb hab).getVert j).1 = a + j := by
  induction j generalizing a with
  | zero =>
    rw [SimpleGraph.Walk.getVert_zero]
    simp
  | succ k ih =>
    unfold pathWalkStep
    split_ifs with h
    · omega
    · rw [SimpleGraph.Walk.getVert_cons_succ]
      have hk := ih (a + 1) (by omega) (by omega) (by omega)
      omega

private lemma pathWalkStep_mem_le (n a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≤ b) :
    ∀ v ∈ (pathWalkStep n a b ha hb hab).support, a ≤ v.1 := by
  unfold pathWalkStep
  split_ifs with h
  · intro v hv
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hv
    simp [hv]
  · intro v hv
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact le_rfl
    · have ih := pathWalkStep_mem_le n (a + 1) b (by omega) hb (by omega) v hv'
      omega
termination_by b - a

private lemma pathWalkStep_isPath (n a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≤ b) :
    (pathWalkStep n a b ha hb hab).IsPath := by
  unfold pathWalkStep
  split_ifs with h
  · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr SimpleGraph.Walk.IsPath.nil
  · refine SimpleGraph.Walk.IsPath.cons (pathWalkStep_isPath n (a + 1) b (by omega) hb (by omega))
      fun hm ↦ ?_
    have hle := pathWalkStep_mem_le n (a + 1) b (by omega) hb (by omega) ⟨a, ha⟩ hm
    dsimp only at hle
    omega
termination_by b - a

private def pathWalk (n : ℕ) (a b : Fin n) (hab : a.1 ≤ b.1) :
    (SimpleGraph.pathGraph n).Walk a b :=
  (pathWalkStep n a.1 b.1 a.2 b.2 hab).copy rfl rfl

private lemma pathWalk_length (n : ℕ) (a b : Fin n) (hab : a.1 ≤ b.1) :
    (pathWalk n a b hab).length = b.1 - a.1 := by
  rw [pathWalk, SimpleGraph.Walk.length_copy, pathWalkStep_length]

private lemma pathWalk_getVert (n : ℕ) (a b : Fin n) (hab : a.1 ≤ b.1) (j : ℕ)
    (hj : j ≤ b.1 - a.1) :
    ((pathWalk n a b hab).getVert j).1 = a.1 + j := by
  rw [pathWalk, SimpleGraph.Walk.getVert_copy]
  exact pathWalkStep_getVert n a.1 b.1 a.2 b.2 hab j hj

private lemma pathWalk_isPath (n : ℕ) (a b : Fin n) (hab : a.1 ≤ b.1) :
    (pathWalk n a b hab).IsPath :=
  (SimpleGraph.Walk.isPath_copy _ _ _).mpr (pathWalkStep_isPath n a.1 b.1 a.2 b.2 hab)

private lemma sCover_weightedPath_le {n : ℕ} (hn : 4 ≤ n) {C : Set (Fin n)} :
    sCover (SimpleGraph.pathGraph n) (weightedPathWeight n) C ≤ n - 3 := by
  classical
  let G := SimpleGraph.pathGraph n
  let ω := weightedPathWeight n
  let excl : Finset (Fin n) := {⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
  have hexcl_card : excl.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hsub : {u : Fin n | IsSpecialVertexOfCover G ω C u}.toFinset ⊆ Finset.univ \ excl := by
    intro u hu
    rw [Set.mem_toFinset, Set.mem_ofPred_eq, isSpecialVertexOfCover_iff] at hu
    obtain ⟨w, -, x, -, p, hp_br, hp_len, hp1, hp_eq⟩ := hu
    have hp := (isCoverBridgePath_iff.mp hp_br).1
    have hadj01 : G.Adj (p.getVert 0) u := by
      rw [← hp1]; exact p.adj_getVert_succ (i := 0) (by omega)
    have hadj12 : G.Adj u (p.getVert 2) := by
      rw [← hp1]; exact p.adj_getVert_succ (i := 1) (by omega)
    have h02 : p.getVert 0 ≠ p.getVert 2 := by
      intro heq
      have hinj := hp.getVert_injOn (by simp) (by simp; omega) heq
      omega
    have h01' := SimpleGraph.pathGraph_adj.mp hadj01
    have h12' := SimpleGraph.pathGraph_adj.mp hadj12
    have hne0 : u ≠ ⟨0, by omega⟩ := by
      intro hu0
      have hu0' : u.1 = 0 := congr_arg Fin.val hu0
      omega
    have hne_last : u ≠ ⟨n - 1, by omega⟩ := by
      intro hu_last
      have hu_last' : u.1 = n - 1 := congr_arg Fin.val hu_last
      omega
    have hne_pen : u ≠ ⟨n - 2, by omega⟩ := by
      intro hu_pen
      have hup : u.1 = n - 2 := congr_arg Fin.val hu_pen
      have hp1v : (p.getVert 1).1 = n - 2 := by rw [hp1, hup]
      have h0_val : (p.getVert 0).1 = n - 3 ∨ (p.getVert 0).1 = n - 1 := by omega
      have h2_val : (p.getVert 2).1 = n - 3 ∨ (p.getVert 2).1 = n - 1 := by omega
      dsimp only [ω] at hp_eq
      rcases h0_val with h0v | h0v <;> rcases h2_val with h2v | h2v
      · exact h02 (Fin.ext (h0v.trans h2v.symm))
      · have hw01 : weightedPathWeight n s(p.getVert 0, p.getVert 1) = 1 :=
          weightedPathWeight_eq_one_of_ne_last (by omega) (by omega) (by omega)
        have hw12 : weightedPathWeight n s(p.getVert 1, p.getVert 2) = 2 := by
          have h1_eq : p.getVert 1 = ⟨n - 2, by omega⟩ := hp1.trans hu_pen
          have h2_eq : p.getVert 2 = ⟨n - 1, by omega⟩ := Fin.ext h2v
          rw [h1_eq, h2_eq]
          exact weightedPathWeight_last (by omega)
        omega
      · have hw01 : weightedPathWeight n s(p.getVert 0, p.getVert 1) = 2 := by
          have h0_eq : p.getVert 0 = ⟨n - 1, by omega⟩ := Fin.ext h0v
          have h1_eq : p.getVert 1 = ⟨n - 2, by omega⟩ := hp1.trans hu_pen
          rw [h0_eq, h1_eq, Sym2.eq_swap]
          exact weightedPathWeight_last (by omega)
        have hw12 : weightedPathWeight n s(p.getVert 1, p.getVert 2) = 1 :=
          weightedPathWeight_eq_one_of_ne_last (by omega) (by omega) (by omega)
        omega
      · exact h02 (Fin.ext (h0v.trans h2v.symm))
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [excl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne0, hne_pen, hne_last⟩
  rw [sCover_def, Set.ncard_eq_toFinset_card']
  calc
    {u : Fin n | IsSpecialVertexOfCover G ω C u}.toFinset.card ≤ (Finset.univ \ excl).card :=
      Finset.card_le_card hsub
    _ = Fintype.card (Fin n) - excl.card := Finset.card_sdiff_of_subset (Finset.subset_univ excl)
    _ = n - 3 := by rw [Fintype.card_fin, hexcl_card]

private def weightedPathCover (n : ℕ) : Set (Fin n) :=
  {i : Fin n | i.1 < n - 1}

private lemma weightedPathCover_isStrong {n : ℕ} (hn : 4 ≤ n) :
    IsStrongVertexCover (SimpleGraph.pathGraph n) (weightedPathWeight n) (weightedPathCover n) := by
  let G := SimpleGraph.pathGraph n
  let ω := weightedPathWeight n
  let C := weightedPathCover n
  have hC_vc : G.IsVertexCover C := fun {a b} hab ↦ by
    have h := SimpleGraph.pathGraph_adj.mp hab
    by_contra! hnot
    simp only [C, weightedPathCover, Set.mem_ofPred_eq, not_lt] at hnot
    omega
  have hC_ne : C ≠ Set.univ := by
    intro h
    have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ C := h ▸ Set.mem_univ _
    simp only [C, weightedPathCover, Set.mem_ofPred_eq] at hmem
    omega
  have hadj_last : G.Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ :=
    SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp only; omega))
  have hxN : (⟨n - 2, by omega⟩ : Fin n) ∈ setNeighbor G Cᶜ :=
    mem_setNeighbor_iff.mpr ⟨by simp [C, weightedPathCover]; omega,
      ⟨n - 1, by omega⟩, by simp [C, weightedPathCover], hadj_last⟩
  have hnu : nuS G ω Cᶜ ⟨n - 2, by omega⟩ = 2 := by
    have hle : nuS G ω Cᶜ ⟨n - 2, by omega⟩ ≤ 2 := by
      have h := nuS_le (G := G) (ω := ω) (S := Cᶜ) (u := ⟨n - 2, by omega⟩)
        (z := ⟨n - 1, by omega⟩) (by simp [C, weightedPathCover]) hadj_last
      dsimp only [ω] at h
      rwa [weightedPathWeight_last (by omega)] at h
    have hge : 2 ≤ nuS G ω Cᶜ ⟨n - 2, by omega⟩ := by
      obtain ⟨z, ⟨hzS, hadj⟩, hval⟩ := exists_mem_nuS_eq (ω := ω) hxN
      have hz_eq : z = ⟨n - 1, by omega⟩ := by
        simp only [Set.mem_compl_iff, C, weightedPathCover, Set.mem_ofPred_eq, not_lt] at hzS
        exact Fin.ext (show z.1 = n - 1 by have := z.2; omega)
      dsimp only [ω] at hval
      rw [hval, hz_eq, weightedPathWeight_last (by omega)]
    omega
  have hnotN : ∀ z : Fin n, z.1 < n - 2 → z ∉ setNeighbor G Cᶜ := by
    intro z hz hN
    obtain ⟨-, u, huS, hadj⟩ := mem_setNeighbor_iff.mp hN
    simp only [Set.mem_compl_iff, C, weightedPathCover, Set.mem_ofPred_eq, not_lt] at huS
    have h1 := SimpleGraph.pathGraph_adj.mp hadj
    omega
  refine isStrongVertexCover_iff.mpr ⟨hC_vc, hC_ne, Or.inr fun w hw ↦ ?_⟩
  have hwC : w.1 < n - 1 := hw.1
  have hw_lt : w.1 < n - 2 := by
    rcases Nat.lt_or_eq_of_le (by omega : w.1 ≤ n - 2) with hlt | heq
    · exact hlt
    · exact False.elim (hw.2 ((Fin.ext heq : w = ⟨n - 2, by omega⟩) ▸ hxN))
  let r : Fin n := ⟨n - 2, by omega⟩
  have hr_val : r.1 = n - 2 := rfl
  let p := pathWalk n w r (by rw [hr_val]; omega)
  have hp_len : p.length = n - 2 - w.1 := by
    rw [pathWalk_length, hr_val]
  refine ⟨r, hxN, p, isCoverBridgePath_iff.mpr ⟨pathWalk_isPath _ _ _ _, by omega,
    fun i hi ↦ ?_, ?_⟩⟩
  · have hget : (p.getVert i).1 = w.1 + i :=
      pathWalk_getVert n w r (by rw [hr_val]; omega) i (by omega)
    exact hnotN _ (by omega)
  · have hpen : (p.getVert (p.length - 1)).1 = w.1 + (p.length - 1) :=
      pathWalk_getVert n w r (by rw [hr_val]; omega) (p.length - 1) (by omega)
    change weightedPathWeight n s(p.getVert (p.length - 1), r) < nuS G ω Cᶜ r
    rw [weightedPathWeight_eq_one_of_ne_last (by omega) (by omega) (by rw [hr_val]; omega)]
    change 1 < nuS G ω Cᶜ ⟨n - 2, by omega⟩
    omega

private lemma sCover_weightedPathCover {n : ℕ} (hn : 4 ≤ n) :
    sCover (SimpleGraph.pathGraph n) (weightedPathWeight n) (weightedPathCover n) = n - 3 := by
  classical
  let G := SimpleGraph.pathGraph n
  let ω := weightedPathWeight n
  let C := weightedPathCover n
  refine le_antisymm (sCover_weightedPath_le hn) ?_
  have hadj_last : G.Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ :=
    SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp only; omega))
  have hxN : (⟨n - 2, by omega⟩ : Fin n) ∈ setNeighbor G Cᶜ :=
    mem_setNeighbor_iff.mpr ⟨by simp [C, weightedPathCover]; omega,
      ⟨n - 1, by omega⟩, by simp [C, weightedPathCover], hadj_last⟩
  have hnu : nuS G ω Cᶜ ⟨n - 2, by omega⟩ = 2 := by
    have hle : nuS G ω Cᶜ ⟨n - 2, by omega⟩ ≤ 2 := by
      have h := nuS_le (G := G) (ω := ω) (S := Cᶜ) (u := ⟨n - 2, by omega⟩)
        (z := ⟨n - 1, by omega⟩) (by simp [C, weightedPathCover]) hadj_last
      dsimp only [ω] at h
      rwa [weightedPathWeight_last (by omega)] at h
    have hge : 2 ≤ nuS G ω Cᶜ ⟨n - 2, by omega⟩ := by
      obtain ⟨z, ⟨hzS, hadj⟩, hval⟩ := exists_mem_nuS_eq (ω := ω) hxN
      have hz_eq : z = ⟨n - 1, by omega⟩ := by
        simp only [Set.mem_compl_iff, C, weightedPathCover, Set.mem_ofPred_eq, not_lt] at hzS
        exact Fin.ext (show z.1 = n - 1 by have := z.2; omega)
      dsimp only [ω] at hval
      rw [hval, hz_eq, weightedPathWeight_last (by omega)]
    omega
  have hnotN : ∀ z : Fin n, z.1 < n - 2 → z ∉ setNeighbor G Cᶜ := by
    intro z hz hN
    obtain ⟨-, u, huS, hadj⟩ := mem_setNeighbor_iff.mp hN
    simp only [Set.mem_compl_iff, C, weightedPathCover, Set.mem_ofPred_eq, not_lt] at huS
    have h1 := SimpleGraph.pathGraph_adj.mp hadj
    omega
  let T : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ 1 ≤ u.1 ∧ u.1 ≤ n - 3
  have hT_card : T.card = n - 3 := by
    let e : Fin (n - 3) ≃ T :=
      { toFun := fun i ↦ ⟨⟨i.1 + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
        invFun := fun u ↦ ⟨u.1.1 - 1, by
          have hu := (Finset.mem_filter.mp u.2).2
          omega⟩
        left_inv := fun i ↦ Fin.ext (by simp)
        right_inv := fun u ↦ by
          have hu := (Finset.mem_filter.mp u.2).2
          exact Subtype.ext (Fin.ext (by dsimp; omega)) }
    rw [← Fintype.card_coe T, Fintype.card_congr e.symm, Fintype.card_fin]
  have hT_sub : T ⊆ {u : Fin n | IsSpecialVertexOfCover G ω C u}.toFinset := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := (Finset.mem_filter.mp hu).2
    rw [Set.mem_toFinset, Set.mem_ofPred_eq, isSpecialVertexOfCover_iff]
    let w : Fin n := ⟨u.1 - 1, by omega⟩
    have hw_val : w.1 = u.1 - 1 := rfl
    have hwC : w ∈ C := by simp [C, weightedPathCover, hw_val]; omega
    have hwN : w ∉ setNeighbor G Cᶜ := hnotN w (by omega)
    let r : Fin n := ⟨n - 2, by omega⟩
    have hr_val : r.1 = n - 2 := rfl
    let p := pathWalk n w r (by rw [hw_val, hr_val]; omega)
    have hp_len : p.length = n - 2 - w.1 := by
      rw [pathWalk_length, hr_val]
    refine ⟨w, ⟨hwC, hwN⟩, r, hxN, p,
      isCoverBridgePath_iff.mpr ⟨pathWalk_isPath _ _ _ _, by omega, fun i hi ↦ ?_, ?_⟩,
      by omega, ?_, ?_⟩
    · have hget : (p.getVert i).1 = w.1 + i :=
        pathWalk_getVert n w r (by rw [hw_val, hr_val]; omega) i (by omega)
      exact hnotN _ (by omega)
    · have hpen : (p.getVert (p.length - 1)).1 = w.1 + (p.length - 1) :=
        pathWalk_getVert n w r (by rw [hw_val, hr_val]; omega) (p.length - 1) (by omega)
      change weightedPathWeight n s(p.getVert (p.length - 1), r) < nuS G ω Cᶜ r
      rw [weightedPathWeight_eq_one_of_ne_last (by omega) (by omega) (by rw [hr_val]; omega)]
      change 1 < nuS G ω Cᶜ ⟨n - 2, by omega⟩
      omega
    · have hget1 : (p.getVert 1).1 = w.1 + 1 :=
        pathWalk_getVert n w r (by rw [hw_val, hr_val]; omega) 1 (by omega)
      exact Fin.ext (by omega)
    · have h0 : (p.getVert 0).1 = w.1 + 0 :=
        pathWalk_getVert n w r (by rw [hw_val, hr_val]; omega) 0 (by omega)
      have h1 : (p.getVert 1).1 = w.1 + 1 :=
        pathWalk_getVert n w r (by rw [hw_val, hr_val]; omega) 1 (by omega)
      have h2 : (p.getVert 2).1 = w.1 + 2 :=
        pathWalk_getVert n w r (by rw [hw_val, hr_val]; omega) 2 (by omega)
      change weightedPathWeight n s(p.getVert 0, p.getVert 1) =
        weightedPathWeight n s(p.getVert 1, p.getVert 2)
      rw [weightedPathWeight_eq_one_of_ne_last (by omega) (by omega) (by omega),
        weightedPathWeight_eq_one_of_ne_last (by omega) (by omega) (by omega)]
  rw [sCover_def, Set.ncard_eq_toFinset_card', ← hT_card]
  exact Finset.card_le_card hT_sub

/-- **Weighted path example (`main.tex:653–661`):** for `4 ≤ n` and any field `K`, the
`n`-vertex path with edge weights `1, …, 1, 2` has `astab I(G_ω) = n - 2`. -/
theorem astab_weightedPath (K : Type*) [Field K] {n : ℕ} (hn : 4 ≤ n) :
    astab (weightedGraphEdgeIdeal K (SimpleGraph.pathGraph n) (weightedPathWeight n)) = n - 2 := by
  have hG := isIncreasingWeightedTree_weightedPath (by omega : 2 ≤ n)
  rw [astab_weightedGraphEdgeIdeal K hG]
  have hC := weightedPathCover_isStrong hn
  have hS := sCover_weightedPathCover hn
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨sCover _ _ (weightedPathCover n) + 1, weightedPathCover n, hC, rfl⟩ ?_
    rintro _ ⟨C', _, rfl⟩
    dsimp only
    have hle := sCover_weightedPath_le hn (C := C')
    omega
  · have hmem : n - 2 ∈ (fun C : Set (Fin n) ↦
        sCover (SimpleGraph.pathGraph n) (weightedPathWeight n) C + 1) ''
        {C : Set (Fin n) |
          IsStrongVertexCover (SimpleGraph.pathGraph n) (weightedPathWeight n) C} :=
      ⟨weightedPathCover n, hC, by dsimp only; rw [hS]; omega⟩
    exact le_csSup ((Set.toFinite _).image _).bddAbove hmem

end WeightedPathExample

end Papers.arxiv_2509_04774

end
