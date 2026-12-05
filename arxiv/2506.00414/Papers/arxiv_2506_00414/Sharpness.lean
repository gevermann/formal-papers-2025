module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Xueliang Li,
   "On the local metric dimension of $K_4$-free graphs", arXiv:2506.00414 (v1),
   https://arxiv.org/abs/2506.00414v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import Papers.arxiv_2506_00414.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected

/-!
# Friendship Graphs, Planarity, and Sharpness of the Bound `⌊n / 2⌋`

This module studies the canonical friendship (windmill) graph family
`SimpleGraph.friendshipGraph k` (`k K₂ + K₁`, of odd order `n = 2k + 1` on
`Fin 1 ⊕ Σ _ : Fin k, Fin 2`) in the context of `arXiv:2506.00414`, proving:

1. Clique invariants: `cliqueFree_four_friendshipGraph`, `cliqueNum_friendshipGraph_lt_four`,
   and `cliqueNum_friendshipGraph` (`ω = 3` for `k ≥ 1`).
2. Exact local metric dimension: `dim_l(G_k) = k = ⌊(2k + 1) / 2⌋` for all `k ≥ 2` and
   `dim_l(G_0) = 0` (together with `localMetricDim_friendshipGraph_odd_ne_three` for all odd
   `n ≠ 3`), and the boundary case at `n = 3` (`k = 1`, `G_1 ≅ K_3`) where
   `dim_l(G_1) = 2 ≠ 1 = ⌊3 / 2⌋` (`localMetricDim_friendshipGraph_one`,
   `localMetricDim_friendshipGraph_one_ne_half`,
   `not_forall_pos_odd_localMetricDim_friendshipGraph_eq_half`, and
   `friendshipGraph_one_counterexample`).
3. Topological planarity of `SimpleGraph.friendshipGraph k` via an explicit straight-line
   drawing in `ℂ`.
4. Existence of infinitely many connected planar `K₄`-free graphs of order `n ≥ 4` attaining
   `dim_l(G) = ⌊n / 2⌋`, along with non-vacuity witnesses `nonvacuity_theorem3`,
   `nonvacuity_conjecture2_and_problem1`, and `nonvacuity_conjecture2_and_problem1_hypotheses`.

All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_00414.cliqueFree_four_friendshipGraph`,
  `Papers.arxiv_2506_00414.cliqueNum_friendshipGraph`: `K₄`-freeness and clique number `3`.
- `Papers.arxiv_2506_00414.localMetricDim_friendshipGraph`,
  `Papers.arxiv_2506_00414.localMetricDim_friendshipGraph_odd_ne_three`: `dim_l(G_k) = k` for
  `k ≥ 2` and `dim_l(G_{(n-1)/2}) = ⌊n / 2⌋` for all odd `n ≠ 3`.
- `Papers.arxiv_2506_00414.localMetricDim_friendshipGraph_one_ne_half`,
  `Papers.arxiv_2506_00414.not_forall_pos_odd_localMetricDim_friendshipGraph_eq_half`,
  `Papers.arxiv_2506_00414.friendshipGraph_one_counterexample`: boundary case at `n = 3`
  (`k = 1`, `G_1 ≅ K_3`).
- `Papers.arxiv_2506_00414.isTopologicallyPlanar_friendshipGraph`: topological planarity of `G_k`.
- `Papers.arxiv_2506_00414.exists_infinitely_many_planar_tight`: infinitely many tight planar
  graphs of order `n ≥ 4`.
- `Papers.arxiv_2506_00414.nonvacuity_theorem3`,
  `Papers.arxiv_2506_00414.nonvacuity_conjecture2_and_problem1`,
  `Papers.arxiv_2506_00414.nonvacuity_conjecture2_and_problem1_hypotheses`: concrete witnesses
  for the main bounds and standing hypotheses.

## Source correspondence

- Sharpness construction `G = ((n - 1) / 2) K₂ + K₁` and infinitely many tight planar graphs
  (`Local-metric-dimension_GKL_.tex:101-102`): `SimpleGraph.friendshipGraph`,
  `localMetricDim_friendshipGraph_eq_half`, `localMetricDim_friendshipGraph_odd_ne_three`,
  `isTopologicallyPlanar_friendshipGraph`, `exists_infinitely_many_planar_tight`.

## Formalization notes

- Boundary case at `n = 3` (`k = 1`, `G_1 ≅ K_3`) in the Section 1 sharpness remark
  (`Local-metric-dimension_GKL_.tex:101`): the remark states
  `dim_l(((n - 1) / 2) K₂ + K₁) = ⌊n / 2⌋` for every positive odd integer `n`, whereas at
  `n = 3` one has `G_1 ≅ K_3` and `dim_l(K_3) = 2 ≠ 1 = ⌊3 / 2⌋`. This boundary case is
  recorded in `localMetricDim_friendshipGraph_one`,
  `localMetricDim_friendshipGraph_one_ne_half`,
  `not_forall_pos_odd_localMetricDim_friendshipGraph_eq_half`, and
  `friendshipGraph_one_counterexample`; the sharp statement holds for `n = 1`
  (`localMetricDim_friendshipGraph_zero`), all odd `n ≥ 5`
  (`localMetricDim_friendshipGraph_eq_half`), and all odd `n ≠ 3`
  (`localMetricDim_friendshipGraph_odd_ne_three`).
-/

public section

namespace Papers.arxiv_2506_00414

open SimpleGraph

/-! ### Clique invariants of `SimpleGraph.friendshipGraph k` -/

/-- The friendship graph `SimpleGraph.friendshipGraph k` is `K₄`-free for all `k`. -/
theorem cliqueFree_four_friendshipGraph (k : ℕ) : (SimpleGraph.friendshipGraph k).CliqueFree 4 := by
  intro t ht
  have hcard : 3 ≤ (t.erase (Sum.inl 0)).card := by
    have hle : t.card - 1 ≤ (t.erase (Sum.inl 0)).card := by
      by_cases hmem : (Sum.inl 0 : Fin 1 ⊕ Σ _ : Fin k, Fin 2) ∈ t
      · rw [Finset.card_erase_of_mem hmem]
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    have ht4 : t.card = 4 := ht.card_eq
    omega
  have hne : (t.erase (Sum.inl 0)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hne
  rcases u with c | ⟨i, a⟩
  · have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    exact (Finset.notMem_erase (Sum.inl 0) t hu).elim
  · have hsub : t.erase (Sum.inl 0) ⊆ {Sum.inr ⟨i, 0⟩, Sum.inr ⟨i, 1⟩} := by
      intro w hw
      rcases w with c | ⟨j, b⟩
      · have hc : c = 0 := Subsingleton.elim c 0
        subst hc
        exact (Finset.notMem_erase (Sum.inl 0) t hw).elim
      · have hji : j = i := by
          by_cases heq : (Sum.inr ⟨j, b⟩ : Fin 1 ⊕ Σ _ : Fin k, Fin 2) = Sum.inr ⟨i, a⟩
          · exact congrArg Sigma.fst (Sum.inr.inj heq)
          · have hadj : (SimpleGraph.friendshipGraph k).Adj (Sum.inr ⟨j, b⟩) (Sum.inr ⟨i, a⟩) :=
              ht.isClique (Finset.mem_of_mem_erase hw) (Finset.mem_of_mem_erase hu) heq
            exact (SimpleGraph.friendshipGraph_adj_inr.mp hadj).2
        subst hji
        fin_cases b <;> simp
    have hle2 : (t.erase (Sum.inl 0)).card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    omega

/-- The clique number of `SimpleGraph.friendshipGraph k` is strictly less than `4`. -/
theorem cliqueNum_friendshipGraph_lt_four (k : ℕ) :
    (SimpleGraph.friendshipGraph k).cliqueNum < 4 :=
  cliqueNum_lt_iff_cliqueFree.mpr (cliqueFree_four_friendshipGraph k)

/-- For `k ≥ 1`, the friendship graph `SimpleGraph.friendshipGraph k` has clique number `3`. -/
theorem cliqueNum_friendshipGraph (k : ℕ) (hk : 1 ≤ k) :
    (SimpleGraph.friendshipGraph k).cliqueNum = 3 := by
  let i₀ : Fin k := ⟨0, hk⟩
  let t : Finset (Fin 1 ⊕ Σ _ : Fin k, Fin 2) :=
    {Sum.inl 0, Sum.inr ⟨i₀, 0⟩, Sum.inr ⟨i₀, 1⟩}
  have hcl : (SimpleGraph.friendshipGraph k).IsClique (t : Set (Fin 1 ⊕ Σ _ : Fin k, Fin 2)) := by
    intro u hu v hv hne
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all
  have htcard : t.card = 3 := by
    simp [t]
  have hge3 : 3 ≤ (SimpleGraph.friendshipGraph k).cliqueNum := htcard ▸ hcl.card_le_cliqueNum
  have hlt4 : (SimpleGraph.friendshipGraph k).cliqueNum < 4 := cliqueNum_friendshipGraph_lt_four k
  omega

/-! ### Exact local metric dimension of `SimpleGraph.friendshipGraph k` -/

private def flipFin2 (a : Fin 2) : Fin 2 :=
  ⟨1 - a.val, by omega⟩

private lemma flipFin2_involutive (a : Fin 2) : flipFin2 (flipFin2 a) = a := by
  fin_cases a <;> rfl

private lemma flipFin2_ne (a : Fin 2) : flipFin2 a ≠ a := by
  fin_cases a <;> decide

private lemma flipFin2_injective : Function.Injective flipFin2 :=
  Function.Involutive.injective flipFin2_involutive

/-- Automorphism of `SimpleGraph.friendshipGraph k` swapping the two endpoints of blade `i` and
fixing all other vertices. -/
private def friendshipSwap (k : ℕ) (i : Fin k) :
    SimpleGraph.friendshipGraph k ≃g SimpleGraph.friendshipGraph k where
  toFun
    | .inl c => .inl c
    | .inr ⟨j, b⟩ => .inr ⟨j, if j = i then flipFin2 b else b⟩
  invFun
    | .inl c => .inl c
    | .inr ⟨j, b⟩ => .inr ⟨j, if j = i then flipFin2 b else b⟩
  left_inv := by
    rintro (c | ⟨j, b⟩)
    · rfl
    · by_cases hj : j = i
      · simp [hj, flipFin2_involutive]
      · simp [hj]
  right_inv := by
    rintro (c | ⟨j, b⟩)
    · rfl
    · by_cases hj : j = i
      · simp [hj, flipFin2_involutive]
      · simp [hj]
  map_rel_iff' := by
    rintro (c₁ | ⟨j₁, b₁⟩) (c₂ | ⟨j₂, b₂⟩)
    · simp
    · simp
    · simp
    · simp only [SimpleGraph.friendshipGraph_adj_inr, ne_eq]
      constructor
      · rintro ⟨hne, rfl⟩
        refine ⟨fun h ↦ hne ?_, rfl⟩
        have hb : b₁ = b₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        simp [hb]
      · rintro ⟨hne, rfl⟩
        refine ⟨fun h ↦ hne ?_, rfl⟩
        have hb := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        by_cases hj : j₁ = i
        · simp only [hj, ↓reduceIte] at hb
          exact congrArg (Sigma.mk j₁) (flipFin2_injective hb)
        · simp only [hj, ↓reduceIte] at hb
          exact congrArg (Sigma.mk j₁) hb

/-- Every local metric generator of `SimpleGraph.friendshipGraph k` has cardinality at least `k`,
since each blade `{Sum.inr ⟨i, 0⟩, Sum.inr ⟨i, 1⟩}` is an adjacent pair of true twins. -/
theorem le_localMetricDim_friendshipGraph (k : ℕ) :
    k ≤ (SimpleGraph.friendshipGraph k).localMetricDim := by
  classical
  obtain ⟨S, hScard, hS⟩ :=
    SimpleGraph.exists_finset_card_eq_localMetricDim (SimpleGraph.friendshipGraph k)
  have hhit : ∀ i : Fin k, Sum.inr ⟨i, 0⟩ ∈ S ∨ Sum.inr ⟨i, 1⟩ ∈ S := by
    intro i
    have hadj : (SimpleGraph.friendshipGraph k).Adj (Sum.inr ⟨i, 0⟩) (Sum.inr ⟨i, 1⟩) :=
      SimpleGraph.friendshipGraph_adj_inr.mpr ⟨by simp, rfl⟩
    obtain ⟨v, hvS, hne⟩ := (SimpleGraph.isLocalMetricGenerator_def _ _).mp hS hadj
    by_contra hnone
    push Not at hnone
    have hv_fix : friendshipSwap k i v = v := by
      rcases v with c | ⟨j, b⟩
      · rfl
      · have hj : j ≠ i := by
          rintro rfl
          fin_cases b
          · exact hnone.1 hvS
          · exact hnone.2 hvS
        simp [friendshipSwap, hj]
    have hswap : friendshipSwap k i (Sum.inr ⟨i, 0⟩) = Sum.inr ⟨i, 1⟩ := by
      simp [friendshipSwap, flipFin2]
    have heq := (friendshipSwap k i).edist_eq v (Sum.inr ⟨i, 0⟩)
    rw [hv_fix, hswap] at heq
    exact hne heq.symm
  let f : Fin k → Fin 1 ⊕ Σ _ : Fin k, Fin 2 := fun i ↦
    if Sum.inr ⟨i, 0⟩ ∈ S then Sum.inr ⟨i, 0⟩ else Sum.inr ⟨i, 1⟩
  have hf_mem : ∀ i : Fin k, f i ∈ S := fun i ↦ by
    dsimp [f]
    split_ifs with h
    · exact h
    · exact (hhit i).resolve_left h
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    dsimp [f] at hij
    split_ifs at hij <;> exact congrArg Sigma.fst (Sum.inr.inj hij)
  have hsub : Finset.univ.image f ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact hf_mem i
  have hcard : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  exact hScard ▸ hcard.symm.trans_le (Finset.card_le_card hsub)

/-- For `k ≥ 2`, selecting one vertex from each blade gives a local adjacency metric generator of
size `k`, so `(SimpleGraph.friendshipGraph k).localMetricDim ≤ k`. -/
theorem localMetricDim_friendshipGraph_le {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.friendshipGraph k).localMetricDim ≤ k := by
  classical
  let g : Fin k → Fin 1 ⊕ Σ _ : Fin k, Fin 2 := fun i ↦ Sum.inr ⟨i, 0⟩
  let S : Finset (Fin 1 ⊕ Σ _ : Fin k, Fin 2) := Finset.univ.image g
  have hg_inj : Function.Injective g := fun i j hij ↦
    congrArg Sigma.fst (Sum.inr.inj hij)
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hS :
      (SimpleGraph.friendshipGraph k).IsLocalAdjMetricGenerator
        (S : Set (Fin 1 ⊕ Σ _ : Fin k, Fin 2)) := by
    rw [SimpleGraph.isLocalAdjMetricGenerator_def]
    intro x y hx hy hxy
    have hnot : ∀ i : Fin k, Sum.inr ⟨i, 0⟩ ∈ S := fun i ↦
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hex_ne : ∀ i : Fin k, ∃ j : Fin k, j ≠ i := fun i ↦ by
      by_cases hi : i.val = 0
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        have hval : (1 : ℕ) = i.val := congrArg Fin.val h
        omega
      · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
        have hval : (0 : ℕ) = i.val := congrArg Fin.val h
        omega
    rcases x with c₁ | ⟨i, a⟩ <;> rcases y with c₂ | ⟨j, b⟩
    · exact (SimpleGraph.friendshipGraph_adj_inl.mp hxy).elim
    · obtain ⟨j', hj'⟩ := hex_ne j
      refine ⟨Sum.inr ⟨j', 0⟩, hnot j', ?_⟩
      simp [hj']
    · obtain ⟨i', hi'⟩ := hex_ne i
      refine ⟨Sum.inr ⟨i', 0⟩, hnot i', ?_⟩
      simp [hi']
    · obtain ⟨hne, rfl⟩ := SimpleGraph.friendshipGraph_adj_inr.mp hxy
      fin_cases a <;> fin_cases b
      · exact (hne rfl).elim
      · exact (hx (hnot i)).elim
      · exact (hy (hnot i)).elim
      · exact (hne rfl).elim
  exact ((SimpleGraph.friendshipGraph k).localMetricDim_le_localAdjMetricDim.trans
    (SimpleGraph.localAdjMetricDim_le_of_isLocalAdjMetricGenerator hS)).trans_eq hScard

/-- For all `k ≥ 2`, the local metric dimension of `SimpleGraph.friendshipGraph k` is `k`. -/
theorem localMetricDim_friendshipGraph {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.friendshipGraph k).localMetricDim = k :=
  le_antisymm (localMetricDim_friendshipGraph_le hk) (le_localMetricDim_friendshipGraph k)

/-- For all `k ≥ 2`, the local metric dimension of `SimpleGraph.friendshipGraph k` equals
`⌊n / 2⌋`. -/
theorem localMetricDim_friendshipGraph_eq_half {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.friendshipGraph k).localMetricDim =
      Fintype.card (Fin 1 ⊕ Σ _ : Fin k, Fin 2) / 2 := by
  rw [localMetricDim_friendshipGraph hk, SimpleGraph.card_friendshipGraph_verts k]
  omega

/-- For `k = 0` (`G_0 = K_1`), the local metric dimension is `0`. -/
theorem localMetricDim_friendshipGraph_zero :
    (SimpleGraph.friendshipGraph 0).localMetricDim = 0 := by
  have hle := localMetricDim_le_card_sub_one (SimpleGraph.friendshipGraph 0)
  rw [SimpleGraph.card_friendshipGraph_verts 0] at hle
  omega

/-- Boundary case at `k = 1` (`n = 3`, `G_1 ≅ K_3`): `dim_l(G_1) = 2`. -/
theorem localMetricDim_friendshipGraph_one :
    (SimpleGraph.friendshipGraph 1).localMetricDim = 2 := by
  have hle : (SimpleGraph.friendshipGraph 1).localMetricDim ≤ 2 := by
    have h := localMetricDim_le_card_sub_one (SimpleGraph.friendshipGraph 1)
    rw [SimpleGraph.card_friendshipGraph_verts 1] at h
    omega
  have hadj_of_ne : ∀ {u v : Fin 1 ⊕ Σ _ : Fin 1, Fin 2},
      u ≠ v → (SimpleGraph.friendshipGraph 1).Adj u v := by
    rintro (c₁ | ⟨i, a⟩) (c₂ | ⟨j, b⟩) hne
    · exact (hne (congrArg Sum.inl (Subsingleton.elim c₁ c₂))).elim
    · exact SimpleGraph.friendshipGraph_adj_inl_inr c₁ ⟨j, b⟩
    · exact SimpleGraph.friendshipGraph_adj_inr_inl ⟨i, a⟩ c₂
    · have hij : i = j := Subsingleton.elim i j
      exact SimpleGraph.friendshipGraph_adj_inr.mpr ⟨fun h ↦ hne (congrArg Sum.inr h), hij⟩
  have hge : 2 ≤ (SimpleGraph.friendshipGraph 1).localMetricDim := by
    classical
    obtain ⟨S, hScard, hS⟩ :=
      SimpleGraph.exists_finset_card_eq_localMetricDim (SimpleGraph.friendshipGraph 1)
    by_contra hlt
    push Not at hlt
    have hcompl_card : 2 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        SimpleGraph.card_friendshipGraph_verts 1]
      omega
    obtain ⟨x, hx, y, hy, hxy_ne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    obtain ⟨v, hvS, hdist⟩ := (SimpleGraph.isLocalMetricGenerator_def _ _).mp hS (hadj_of_ne hxy_ne)
    have hvx : v ≠ x := fun h ↦ hxS (h ▸ hvS)
    have hvy : v ≠ y := fun h ↦ hyS (h ▸ hvS)
    have h1 : (SimpleGraph.friendshipGraph 1).edist v x = 1 :=
      (SimpleGraph.friendshipGraph 1).edist_eq_one_iff_adj.mpr (hadj_of_ne hvx)
    have h2 : (SimpleGraph.friendshipGraph 1).edist v y = 1 :=
      (SimpleGraph.friendshipGraph 1).edist_eq_one_iff_adj.mpr (hadj_of_ne hvy)
    exact hdist (h1.trans h2.symm)
  omega

/-- Boundary case at `n = 3` (`k = 1`, `G_1 ≅ K_3`):
`(SimpleGraph.friendshipGraph 1).localMetricDim ≠ ⌊3 / 2⌋`. -/
theorem localMetricDim_friendshipGraph_one_ne_half :
    (SimpleGraph.friendshipGraph 1).localMetricDim ≠
      Fintype.card (Fin 1 ⊕ Σ _ : Fin 1, Fin 2) / 2 := by
  rw [localMetricDim_friendshipGraph_one, SimpleGraph.card_friendshipGraph_verts 1]
  omega

/-- Refutation of the unrestricted odd-`n` formula `dim_l(((n - 1) / 2) K₂ + K₁) = ⌊n / 2⌋` for
all positive odd `n`, witnessed by the boundary case `n = 3` (`k = 1`, `G_1 ≅ K_3`). -/
theorem not_forall_pos_odd_localMetricDim_friendshipGraph_eq_half :
    ¬ ∀ n : ℕ, 0 < n → Odd n →
      (SimpleGraph.friendshipGraph ((n - 1) / 2)).localMetricDim = n / 2 := by
  intro h
  have h3 := h 3 (by omega) ⟨1, rfl⟩
  have hne := localMetricDim_friendshipGraph_one_ne_half
  rw [SimpleGraph.card_friendshipGraph_verts 1] at hne
  exact hne h3

/-- Repaired universal sharpness statement: for every positive odd integer `n ≠ 3` (covering
`n = 1` and odd `n ≥ 5`), the friendship graph `((n - 1) / 2) K₂ + K₁` satisfies
`dim_l(G) = ⌊n / 2⌋`. -/
theorem localMetricDim_friendshipGraph_odd_ne_three {n : ℕ} (hodd : Odd n) (hne : n ≠ 3) :
    (SimpleGraph.friendshipGraph ((n - 1) / 2)).localMetricDim = n / 2 := by
  rcases hodd with ⟨m, rfl⟩
  rcases m with _ | _ | m
  · exact localMetricDim_friendshipGraph_zero
  · exact absurd rfl hne
  · have h1 : (2 * (m + 2) + 1 - 1) / 2 = m + 2 := by omega
    have h2 : (2 * (m + 2) + 1) / 2 = m + 2 := by omega
    rw [h1, h2]
    exact localMetricDim_friendshipGraph (by omega)

/-! ### Topological planarity of `SimpleGraph.friendshipGraph k` -/

/-- Horizontal coordinate index `2i + 1` for `⟨i, 0⟩` and `2i + 2` for `⟨i, 1⟩`. -/
private def friendshipX {k : ℕ} (p : Σ _ : Fin k, Fin 2) : ℕ :=
  2 * p.1.val + p.2.val + 1

private lemma friendshipX_injective {k : ℕ} : Function.Injective (@friendshipX k) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  fin_cases a <;> fin_cases b <;> simp [friendshipX] at h
  · exact Sigma.ext (Fin.ext (by omega)) (by simp)
  · omega
  · omega
  · exact Sigma.ext (Fin.ext (by omega)) (by simp)

/-- Straight-line planar vertex placement of `SimpleGraph.friendshipGraph k` in `ℂ`: the hub sits
at `0`, and the blade vertices sit along `Im z = 1` at `Re z = 2i + 1` and `2i + 2`. -/
private noncomputable def friendshipVertex (k : ℕ) : (Fin 1 ⊕ Σ _ : Fin k, Fin 2) → ℂ
  | .inl _ => 0
  | .inr p => ((friendshipX p : ℝ) : ℂ) + Complex.I

private lemma friendshipVertex_inl_re (k : ℕ) (c : Fin 1) :
    (friendshipVertex k (.inl c)).re = 0 := by
  simp [friendshipVertex]

private lemma friendshipVertex_inl_im (k : ℕ) (c : Fin 1) :
    (friendshipVertex k (.inl c)).im = 0 := by
  simp [friendshipVertex]

private lemma friendshipVertex_inr_re (k : ℕ) (p : Σ _ : Fin k, Fin 2) :
    (friendshipVertex k (.inr p)).re = (friendshipX p : ℝ) := by
  simp [friendshipVertex]

private lemma friendshipVertex_inr_im (k : ℕ) (p : Σ _ : Fin k, Fin 2) :
    (friendshipVertex k (.inr p)).im = 1 := by
  simp [friendshipVertex]

private lemma friendshipVertex_injective (k : ℕ) : Function.Injective (friendshipVertex k) := by
  rintro (c₁ | p) (c₂ | q) h
  · exact congrArg Sum.inl (Subsingleton.elim c₁ c₂)
  · exfalso
    have him := congrArg Complex.im h
    rw [friendshipVertex_inl_im, friendshipVertex_inr_im] at him
    linarith
  · exfalso
    have him := congrArg Complex.im h
    rw [friendshipVertex_inr_im, friendshipVertex_inl_im] at him
    linarith
  · have hre := congrArg Complex.re h
    rw [friendshipVertex_inr_re, friendshipVertex_inr_re] at hre
    exact congrArg Sum.inr (friendshipX_injective (Nat.cast_injective hre))

private lemma segment_re_im {z₁ z₂ : ℂ} (t : unitInterval) :
    (_root_.Path.segment z₁ z₂ t).re = (1 - (t : ℝ)) * z₁.re + (t : ℝ) * z₂.re ∧
      (_root_.Path.segment z₁ z₂ t).im = (1 - (t : ℝ)) * z₁.im + (t : ℝ) * z₂.im := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  constructor <;> simp

/-- Open interior invariant for any spoke edge between hub `.inl 0` and blade vertex `.inr p`. -/
private lemma friendship_spoke_interior {k : ℕ}
    {u v : Fin 1 ⊕ Σ _ : Fin k, Fin 2} {p : Σ _ : Fin k, Fin 2}
    (huv : (u = .inl 0 ∧ v = .inr p) ∨ (u = .inr p ∧ v = .inl 0))
    {z : ℂ} (hz : z ∈ _root_.Path.segment (friendshipVertex k u) (friendshipVertex k v) ''
      Set.Ioo (0 : unitInterval) 1) :
    0 < z.im ∧ z.im < 1 ∧ z.re = (friendshipX p : ℝ) * z.im := by
  rcases hz with ⟨t, ht, rfl⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have ⟨hre, him⟩ := segment_re_im (z₁ := friendshipVertex k u) (z₂ := friendshipVertex k v) t
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [friendshipVertex_inl_re, friendshipVertex_inr_re] at hre
    rw [friendshipVertex_inl_im, friendshipVertex_inr_im] at him
    refine ⟨by linarith, by linarith, by rw [hre, him]; ring⟩
  · rw [friendshipVertex_inr_re, friendshipVertex_inl_re] at hre
    rw [friendshipVertex_inr_im, friendshipVertex_inl_im] at him
    refine ⟨by linarith, by linarith, by rw [hre, him]; ring⟩

/-- Open interior invariant for any horizontal blade edge between `.inr ⟨i, a⟩` and `.inr ⟨i, b⟩`
with `a ≠ b`. -/
private lemma friendship_blade_interior {k : ℕ} {i : Fin k} {a b : Fin 2} (hab : a ≠ b)
    {z : ℂ} (hz : z ∈ _root_.Path.segment (friendshipVertex k (.inr ⟨i, a⟩))
      (friendshipVertex k (.inr ⟨i, b⟩)) '' Set.Ioo (0 : unitInterval) 1) :
    z.im = 1 ∧ ((2 * i.val + 1 : ℕ) : ℝ) < z.re ∧ z.re < ((2 * i.val + 2 : ℕ) : ℝ) := by
  rcases hz with ⟨t, ht, rfl⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have ⟨hre, him⟩ := segment_re_im
    (z₁ := friendshipVertex k (.inr ⟨i, a⟩)) (z₂ := friendshipVertex k (.inr ⟨i, b⟩)) t
  rw [friendshipVertex_inr_re, friendshipVertex_inr_re] at hre
  rw [friendshipVertex_inr_im, friendshipVertex_inr_im] at him
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · simp only [friendshipX, Nat.add_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hre ⊢
    refine ⟨by linarith, by linarith, by linarith⟩
  · simp only [friendshipX, Nat.add_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hre ⊢
    refine ⟨by linarith, by linarith, by linarith⟩
  · exact (hab rfl).elim

/-- Every friendship graph `SimpleGraph.friendshipGraph k` is topologically planar. -/
theorem isTopologicallyPlanar_friendshipGraph (k : ℕ) :
    (SimpleGraph.friendshipGraph k).IsTopologicallyPlanar := by
  refine SimpleGraph.IsPlanarDrawing.isTopologicallyPlanar
    (ν := friendshipVertex k)
    (γ := fun u v _ ↦ _root_.Path.segment (friendshipVertex k u) (friendshipVertex k v)) ?_
  refine SimpleGraph.isPlanarDrawing_iff.mpr ⟨friendshipVertex_injective k,
    fun u v h ↦ _root_.Path.segment_injective_of_ne ((friendshipVertex_injective k).ne h.ne),
    ?_, ?_, ?_⟩
  · intro u v _
    rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w hw
    rcases u with c₁ | ⟨i, a⟩ <;> rcases v with c₂ | ⟨j, b⟩
    · exact SimpleGraph.friendshipGraph_adj_inl.mp h
    · have hc₁ : c₁ = 0 := Subsingleton.elim c₁ 0
      subst hc₁
      have ⟨h0, h1, _⟩ := friendship_spoke_interior (Or.inl ⟨rfl, rfl⟩) hw
      rcases w with cw | q
      · rw [friendshipVertex_inl_im] at h0; linarith
      · rw [friendshipVertex_inr_im] at h1; linarith
    · have hc₂ : c₂ = 0 := Subsingleton.elim c₂ 0
      subst hc₂
      have ⟨h0, h1, _⟩ := friendship_spoke_interior (Or.inr ⟨rfl, rfl⟩) hw
      rcases w with cw | q
      · rw [friendshipVertex_inl_im] at h0; linarith
      · rw [friendshipVertex_inr_im] at h1; linarith
    · obtain ⟨hne, rfl⟩ := SimpleGraph.friendshipGraph_adj_inr.mp h
      have hab : a ≠ b := fun heq ↦ hne (by rw [heq])
      have ⟨him, hlo, hhi⟩ := friendship_blade_interior hab hw
      rcases w with cw | q
      · rw [friendshipVertex_inl_im] at him; linarith
      · rw [friendshipVertex_inr_re] at hlo hhi
        have hlo' : 2 * i.val + 1 < friendshipX q := Nat.cast_lt.mp hlo
        have hhi' : friendshipX q < 2 * i.val + 2 := Nat.cast_lt.mp hhi
        omega
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    have edge_dichotomy :
        ∀ {x y : Fin 1 ⊕ Σ _ : Fin k, Fin 2} (hxy : (SimpleGraph.friendshipGraph k).Adj x y),
          (∃ p : Σ _ : Fin k, Fin 2,
            ((x = .inl 0 ∧ y = .inr p) ∨ (x = .inr p ∧ y = .inl 0)) ∧
            s(x, y) = s(.inl 0, .inr p)) ∨
          (∃ (i : Fin k) (a b : Fin 2),
            x = .inr ⟨i, a⟩ ∧ y = .inr ⟨i, b⟩ ∧ a ≠ b ∧
            s(x, y) = s(.inr ⟨i, 0⟩, .inr ⟨i, 1⟩)) := by
      rintro (c₁ | ⟨i, a⟩) (c₂ | ⟨j, b⟩) hxy
      · exact (SimpleGraph.friendshipGraph_adj_inl.mp hxy).elim
      · have hc₁ : c₁ = 0 := Subsingleton.elim c₁ 0
        subst hc₁
        exact Or.inl ⟨⟨j, b⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · have hc₂ : c₂ = 0 := Subsingleton.elim c₂ 0
        subst hc₂
        exact Or.inl ⟨⟨i, a⟩, Or.inr ⟨rfl, rfl⟩, Sym2.eq_swap⟩
      · obtain ⟨hne_p, rfl⟩ := SimpleGraph.friendshipGraph_adj_inr.mp hxy
        have hab : a ≠ b := fun heq ↦ hne_p (by rw [heq])
        refine Or.inr ⟨i, a, b, rfl, rfl, hab, ?_⟩
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hab rfl).elim
    rcases edge_dichotomy h with ⟨p, hp, heq1⟩ | ⟨i, a, b, rfl, rfl, hab, heq1⟩
    · have ⟨h0, h1, hre1⟩ := friendship_spoke_interior hp hz
      rcases edge_dichotomy h' with ⟨q, hq, heq2⟩ | ⟨j, c, d, rfl, rfl, hcd, heq2⟩
      · have ⟨_, _, hre2⟩ := friendship_spoke_interior hq hz'
        have hmul : ((friendshipX p : ℝ) - (friendshipX q : ℝ)) * z.im = 0 := by linarith
        have hxeq : (friendshipX p : ℝ) = (friendshipX q : ℝ) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (ne_of_gt h0))
        have hpq : p = q := friendshipX_injective (Nat.cast_injective hxeq)
        exact hne (heq1.trans (hpq ▸ heq2.symm))
      · have ⟨him2, _, _⟩ := friendship_blade_interior hcd hz'
        linarith
    · have ⟨him1, hlo1, hhi1⟩ := friendship_blade_interior hab hz
      rcases edge_dichotomy h' with ⟨q, hq, _⟩ | ⟨j, c, d, rfl, rfl, hcd, heq2⟩
      · have ⟨_, h1, _⟩ := friendship_spoke_interior hq hz'
        linarith
      · have ⟨_, hlo2, hhi2⟩ := friendship_blade_interior hcd hz'
        have h1 : ((2 * i.val + 1 : ℕ) : ℝ) < ((2 * j.val + 2 : ℕ) : ℝ) := hlo1.trans hhi2
        have h2 : ((2 * j.val + 1 : ℕ) : ℝ) < ((2 * i.val + 2 : ℕ) : ℝ) := hlo2.trans hhi1
        have h1' : 2 * i.val + 1 < 2 * j.val + 2 := Nat.cast_lt.mp h1
        have h2' : 2 * j.val + 1 < 2 * i.val + 2 := Nat.cast_lt.mp h2
        have hij : i = j := Fin.ext (by omega)
        exact hne (heq1.trans (hij ▸ heq2.symm))

/-! ### Infinitely many tight planar graphs and non-vacuity witnesses -/

/-- There are infinitely many connected planar `K₄`-free graphs of order `n ≥ 4` (specifically,
friendship graphs `SimpleGraph.friendshipGraph k` with clique number `3`) attaining
`dim_l(G) = ⌊n(G) / 2⌋`. -/
theorem exists_infinitely_many_planar_tight (N : ℕ) :
    ∃ (k : ℕ), N ≤ 2 * k + 1 ∧
      4 ≤ Fintype.card (Fin 1 ⊕ Σ _ : Fin k, Fin 2) ∧
      (SimpleGraph.friendshipGraph k).Connected ∧
      (SimpleGraph.friendshipGraph k).IsTopologicallyPlanar ∧
      (SimpleGraph.friendshipGraph k).cliqueNum = 3 ∧
      (SimpleGraph.friendshipGraph k).localMetricDim =
        Fintype.card (Fin 1 ⊕ Σ _ : Fin k, Fin 2) / 2 := by
  refine ⟨max N 2, by omega, ?_, SimpleGraph.connected_friendshipGraph _,
    isTopologicallyPlanar_friendshipGraph _, cliqueNum_friendshipGraph _ (by omega),
    localMetricDim_friendshipGraph_eq_half (by omega)⟩
  rw [SimpleGraph.card_friendshipGraph_verts]
  omega

/-- Non-vacuity witness for `theorem3`: `SimpleGraph.friendshipGraph 2` is connected, has order
`5 ≥ 4`, has clique number `< 4`, and attains equality `dim_l(G) = ⌊n(G) / 2⌋`. -/
theorem nonvacuity_theorem3 :
    (SimpleGraph.friendshipGraph 2).Connected ∧
      4 ≤ Fintype.card (Fin 1 ⊕ Σ _ : Fin 2, Fin 2) ∧
      (SimpleGraph.friendshipGraph 2).cliqueNum < 4 ∧
      (SimpleGraph.friendshipGraph 2).localMetricDim =
        Fintype.card (Fin 1 ⊕ Σ _ : Fin 2, Fin 2) / 2 :=
  ⟨SimpleGraph.connected_friendshipGraph 2,
    by rw [SimpleGraph.card_friendshipGraph_verts 2]; omega,
    cliqueNum_friendshipGraph_lt_four 2,
    localMetricDim_friendshipGraph_eq_half (le_refl 2)⟩

/-- Non-vacuity witness for `Conjecture2Bound` and `Problem1Bound` on
`SimpleGraph.friendshipGraph 2` (`dim_l(G₂) = 2 ≤ 5 / 2` and `2 ≤ ⌈(5 + 1) / 2⌉ = 3`). -/
theorem nonvacuity_conjecture2_and_problem1 :
    Conjecture2Bound (SimpleGraph.friendshipGraph 2) ∧
      Problem1Bound (SimpleGraph.friendshipGraph 2) := by
  refine ⟨?_, ?_⟩
  · rw [conjecture2Bound_def, localMetricDim_friendshipGraph (le_refl 2),
      cliqueNum_friendshipGraph 2 (by omega), SimpleGraph.card_friendshipGraph_verts 2]
    norm_num
  · rw [problem1Bound_iff_nat, localMetricDim_friendshipGraph (le_refl 2),
      SimpleGraph.card_friendshipGraph_verts 2]
    omega

/-- Full boundary counterexample certificate at `n = 3` (`k = 1`, `G_1 ≅ K_3`):
`SimpleGraph.friendshipGraph 1` satisfies every standing hypothesis (order `3`, connected,
topologically planar, clique number `3`) while attaining `dim_l(G_1) = 2 ≠ ⌊3 / 2⌋`. -/
theorem friendshipGraph_one_counterexample :
    Fintype.card (Fin 1 ⊕ Σ _ : Fin 1, Fin 2) = 3 ∧
      (SimpleGraph.friendshipGraph 1).Connected ∧
      (SimpleGraph.friendshipGraph 1).IsTopologicallyPlanar ∧
      (SimpleGraph.friendshipGraph 1).cliqueNum = 3 ∧
      (SimpleGraph.friendshipGraph 1).localMetricDim = 2 ∧
      (SimpleGraph.friendshipGraph 1).localMetricDim ≠
        Fintype.card (Fin 1 ⊕ Σ _ : Fin 1, Fin 2) / 2 :=
  ⟨by have h := SimpleGraph.card_friendshipGraph_verts 1; omega,
    SimpleGraph.connected_friendshipGraph 1,
    isTopologicallyPlanar_friendshipGraph 1,
    cliqueNum_friendshipGraph 1 (le_refl 1),
    localMetricDim_friendshipGraph_one,
    localMetricDim_friendshipGraph_one_ne_half⟩

/-- Joint standing-hypothesis non-vacuity witness across `theorem3`, `Conjecture2Statement`, and
`Problem1Statement` on `SimpleGraph.friendshipGraph 2`. -/
theorem nonvacuity_conjecture2_and_problem1_hypotheses :
    (SimpleGraph.friendshipGraph 2).Connected ∧
      (SimpleGraph.friendshipGraph 2).IsTopologicallyPlanar ∧
      2 ≤ Fintype.card (Fin 1 ⊕ Σ _ : Fin 2, Fin 2) ∧
      4 ≤ Fintype.card (Fin 1 ⊕ Σ _ : Fin 2, Fin 2) ∧
      (SimpleGraph.friendshipGraph 2).cliqueNum = 3 ∧
      4 ≤ (SimpleGraph.friendshipGraph 2).cliqueNum + 1 ∧
      (SimpleGraph.friendshipGraph 2).cliqueNum + 1 ≤
        Fintype.card (Fin 1 ⊕ Σ _ : Fin 2, Fin 2) ∧
      Conjecture2Bound (SimpleGraph.friendshipGraph 2) ∧
      Problem1Bound (SimpleGraph.friendshipGraph 2) := by
  have hcard := SimpleGraph.card_friendshipGraph_verts 2
  have hcl : (SimpleGraph.friendshipGraph 2).cliqueNum = 3 :=
    cliqueNum_friendshipGraph 2 (by omega)
  have hcp := nonvacuity_conjecture2_and_problem1
  refine ⟨SimpleGraph.connected_friendshipGraph 2,
    isTopologicallyPlanar_friendshipGraph 2,
    by omega, by omega, hcl, by omega, by omega, hcp.1, hcp.2⟩

end Papers.arxiv_2506_00414
