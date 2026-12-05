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

public import PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Basic

/-!
# Star-Deleted Complete Graphs `K_n^{-r}` and Figure 1 Graphs (`arXiv:2507.13777`)

This module defines the star-deleted complete graph family `K_n^{-r}` and the concrete Figure 1
graphs from Section 2 of Ali Ghalavand, Sandi Klavžar, and Xueliang Li,
*"Intertwining local (adjacency) metric dimension with the clique number of a graph"*
(`arXiv:2507.13777v1`):

1. **Star-deleted complete graphs `K_n^{-r}`** (`completeSubStar`): the graph on `n` vertices
   obtained from `K_n` by deleting `r` edges incident to a common vertex, together with its
   connectedness, clique number, vertex-degree characterizations, `ω`-clique extensions, and
   induced-embedding constructor.
2. **Figure 1 graphs** (`fig1K4Sub1`, `fig1K4Sub2`, `fig1K5Sub1`, `fig1K5Sub2`, `fig1K5Sub3`):
   explicit edge-deletion constructions of `K_4^{-1}`, `K_4^{-2}`, `K_5^{-1}`, `K_5^{-2}`, and
   `K_5^{-3}` from Figure 1 and their graph isomorphisms to `completeSubStar`.

## Main declarations

* `Papers.arxiv_2507_13777.completeSubStar`,
  `Papers.arxiv_2507_13777.connected_completeSubStar`,
  `Papers.arxiv_2507_13777.cliqueNum_completeSubStar`,
  `Papers.arxiv_2507_13777.exists_clique_subset_completeSubStar_one_erase`,
  `Papers.arxiv_2507_13777.exists_embedding_completeSubStar_of_isClique`.
* `Papers.arxiv_2507_13777.fig1K4Sub1`, `Papers.arxiv_2507_13777.fig1K4Sub2`,
  `Papers.arxiv_2507_13777.fig1K5Sub1`, `Papers.arxiv_2507_13777.fig1K5Sub2`,
  `Papers.arxiv_2507_13777.fig1K5Sub3`, and their `≃g` isomorphisms.

## Source correspondence

* `metric-dimension-GKL__18_7_2025_.tex` (`arXiv:2507.13777v1`):
  * Section 2, line 140 and `\label{fig1}` (lines 142–213, graphs `K_n^{-r}`): `completeSubStar`,
    `fig1K4Sub1`, `fig1K4Sub2`, `fig1K5Sub1`, `fig1K5Sub2`, `fig1K5Sub3`, and their isomorphisms.
  * Section 2, line 227 (degrees in `K_{ω+1}^{-i}`): `degree_completeSubStar_lt`,
    `degree_completeSubStar_mid`, `degree_completeSubStar_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_13777

open SimpleGraph

/-! ### Star-deleted complete graphs `K_n^{-r}` -/

/-- The graph `K_n^{-r}` on `Fin n` obtained from the complete graph by deleting `r` edges incident
to the last vertex `n - 1` (specifically, the edges to `{k | n ≤ k + 1 + r ∧ k + 1 < n}`). -/
def completeSubStar (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ ¬ ((u.val + 1 = n ∧ n ≤ v.val + 1 + r) ∨ (v.val + 1 = n ∧ n ≤ u.val + 1 + r))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h h'.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of adjacency in `completeSubStar n r`. -/
theorem completeSubStar_def (n r : ℕ) (u v : Fin n) :
    (completeSubStar n r).Adj u v ↔
      u ≠ v ∧ ¬ ((u.val + 1 = n ∧ n ≤ v.val + 1 + r) ∨ (v.val + 1 = n ∧ n ≤ u.val + 1 + r)) :=
  Iff.rfl

instance (n r : ℕ) : DecidableRel (completeSubStar n r).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    ¬ ((u.val + 1 = n ∧ n ≤ v.val + 1 + r) ∨ (v.val + 1 = n ∧ n ≤ u.val + 1 + r))))

/-- Adjacency characterization in `completeSubStar n r`. -/
@[simp, grind =] theorem completeSubStar_adj (n r : ℕ) (u v : Fin n) :
    (completeSubStar n r).Adj u v ↔
      u ≠ v ∧ ¬ ((u.val + 1 = n ∧ n ≤ v.val + 1 + r) ∨ (v.val + 1 = n ∧ n ≤ u.val + 1 + r)) :=
  Iff.rfl

/-- For `4 ≤ n` and `r ≤ n - 2`, vertex `⟨0, _⟩` is adjacent to every other vertex in
`completeSubStar n r`. -/
theorem completeSubStar_zero_adj {n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ n - 2) {v : Fin n}
    (hv : v ≠ ⟨0, by omega⟩) : (completeSubStar n r).Adj ⟨0, by omega⟩ v := by
  refine ⟨hv.symm, fun h ↦ ?_⟩
  rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> dsimp only at h0 <;> omega

/-- For `4 ≤ n` and `r ≤ n - 2`, `completeSubStar n r` is connected. -/
theorem connected_completeSubStar {n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ n - 2) :
    (completeSubStar n r).Connected := by
  let z : Fin n := ⟨0, by omega⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨z⟩ }
  by_cases hu : u = z
  · subst hu
    by_cases hv : v = z
    · subst hv; exact Reachable.refl z
    · exact (completeSubStar_zero_adj hn hr hv).reachable
  · by_cases hv : v = z
    · subst hv; exact (completeSubStar_zero_adj hn hr hu).symm.reachable
    · exact (completeSubStar_zero_adj hn hr hu).symm.reachable.trans
        (completeSubStar_zero_adj hn hr hv).reachable

/-- For `4 ≤ n` and `1 ≤ r`, `completeSubStar n r` has clique number `n - 1`. -/
theorem cliqueNum_completeSubStar {n r : ℕ} (hn : 4 ≤ n) (hr1 : 1 ≤ r) :
    (completeSubStar n r).cliqueNum = n - 1 := by
  have hle : (completeSubStar n r).cliqueNum ≤ n - 1 := by
    by_contra! hgt
    obtain ⟨s, hs⟩ := (completeSubStar n r).exists_isNClique_cliqueNum
    have hcard_le : s.card ≤ Fintype.card (Fin n) := Finset.card_le_univ s
    rw [hs.card_eq, Fintype.card_fin] at hcard_le
    have hcard_eq : s.card = Fintype.card (Fin n) := by
      rw [hs.card_eq, Fintype.card_fin]; omega
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s hcard_eq
    have h1 : (⟨n - 1, by omega⟩ : Fin n) ∈ s := huniv ▸ Finset.mem_univ _
    have h2 : (⟨n - 2, by omega⟩ : Fin n) ∈ s := huniv ▸ Finset.mem_univ _
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    have hadj := hs.isClique h1 h2 hne
    rw [completeSubStar_adj] at hadj
    exact hadj.2 (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)
  refine le_antisymm hle ?_
  let last : Fin n := ⟨n - 1, by omega⟩
  let s : Finset (Fin n) := Finset.univ.erase last
  have hs_cl : (completeSubStar n r).IsClique (s : Set (Fin n)) := by
    intro u hu v hv huv
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and, s] at hu hv
    rw [completeSubStar_adj]
    refine ⟨huv, fun h ↦ ?_⟩
    have hu_lt := u.isLt
    have hv_lt := v.isLt
    rcases h with ⟨hu', _⟩ | ⟨hv', _⟩
    · exact hu (Fin.ext (by simp [last]; omega))
    · exact hv (Fin.ext (by simp [last]; omega))
  have hs_card : s.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
  exact hs_card ▸ hs_cl.card_le_cliqueNum

/-- In `completeSubStar (ω + 1) r`, vertices `u` with `u.val < ω - r` have degree `ω`. -/
theorem degree_completeSubStar_lt {ω r : ℕ} {u : Fin (ω + 1)} (hu : u.val < ω - r) :
    (completeSubStar (ω + 1) r).degree u = ω := by
  have huniv : (completeSubStar (ω + 1) r).neighborFinset u = Finset.univ.erase u := by
    ext v
    simp only [mem_neighborFinset, completeSubStar_adj, Finset.mem_erase, Finset.mem_univ,
      and_true, ne_comm]
    refine ⟨fun ⟨hne, _⟩ ↦ hne, fun hne ↦ ⟨hne, fun h ↦ ?_⟩⟩
    have hv_lt := v.isLt
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rw [← card_neighborFinset_eq_degree, huniv, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- In `completeSubStar (ω + 1) r`, vertices `u` with `ω - r ≤ u.val < ω` have degree `ω - 1`. -/
theorem degree_completeSubStar_mid {ω r : ℕ} {u : Fin (ω + 1)} (hu1 : ω - r ≤ u.val)
    (hu2 : u.val < ω) : (completeSubStar (ω + 1) r).degree u = ω - 1 := by
  let last : Fin (ω + 1) := ⟨ω, Nat.lt_succ_self ω⟩
  have hulast : u ≠ last := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [last] at hv
    omega
  have huniv : (completeSubStar (ω + 1) r).neighborFinset u =
      (Finset.univ.erase u).erase last := by
    ext v
    simp only [mem_neighborFinset, completeSubStar_adj, Finset.mem_erase, Finset.mem_univ,
      and_true]
    refine ⟨fun ⟨hne, h⟩ ↦ ⟨fun hvl ↦ h (Or.inr ⟨by simp [last, hvl], by omega⟩), hne.symm⟩,
      fun ⟨hvl, hvu⟩ ↦ ⟨hvu.symm, fun h ↦ ?_⟩⟩
    have hv_lt := v.isLt
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · omega
    · exact hvl (Fin.ext (by simp [last]; omega))
  rw [← card_neighborFinset_eq_degree, huniv,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hulast.symm, Finset.mem_univ last⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  omega

/-- In `completeSubStar (ω + 1) r`, the last vertex `⟨ω, _⟩` has degree `ω - r`. -/
theorem degree_completeSubStar_last {ω r : ℕ} :
    (completeSubStar (ω + 1) r).degree ⟨ω, Nat.lt_succ_self ω⟩ = ω - r := by
  have huniv : (completeSubStar (ω + 1) r).neighborFinset ⟨ω, Nat.lt_succ_self ω⟩ =
      Finset.univ.filter fun v : Fin (ω + 1) ↦ v.val < ω - r := by
    ext v
    simp only [mem_neighborFinset, completeSubStar_adj, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hv_lt := v.isLt
    refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun hv ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · by_contra! hle
      have hne' : v.val ≠ ω := fun h' ↦ hne (Fin.ext h'.symm)
      exact h (Or.inl (by omega))
    · have h' := congrArg Fin.val h
      dsimp only at h'
      omega
    · rcases h with h2 | h1 <;> omega
  rw [← card_neighborFinset_eq_degree, huniv]
  have hbij : (Finset.univ.filter fun v : Fin (ω + 1) ↦ v.val < ω - r) =
      (Finset.range (ω - r)).attach.image
        fun i ↦ ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    exact ⟨fun hv ↦ ⟨v.val, hv, Fin.ext rfl⟩, fun ⟨k, hk, hkv⟩ ↦ hkv ▸ hk⟩
  rw [hbij, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
  intro a b hab
  exact Subtype.ext (congrArg Fin.val hab)

/-- Distinct vertices strictly below `ω` in `completeSubStar (ω + 1) r` form a clique. -/
theorem completeSubStar_adj_of_lt {ω r : ℕ} {u v : Fin (ω + 1)} (huv : u ≠ v)
    (hu : u.val < ω) (hv : v.val < ω) :
    (completeSubStar (ω + 1) r).Adj u v := by
  rw [completeSubStar_adj]
  refine ⟨huv, fun h ↦ ?_⟩
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- Adjacency of the apex `⟨ω, _⟩` in `completeSubStar (ω + 1) r` (`r ≤ ω`) to `u` (`u.val < ω`). -/
theorem completeSubStar_last_adj_iff {ω r : ℕ} (hr : r ≤ ω) {u : Fin (ω + 1)} (hu : u.val < ω) :
    (completeSubStar (ω + 1) r).Adj ⟨ω, Nat.lt_succ_self ω⟩ u ↔ u.val < ω - r := by
  rw [completeSubStar_adj]
  have hne : (⟨ω, Nat.lt_succ_self ω⟩ : Fin (ω + 1)) ≠ u := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hlt ↦ ⟨hne, fun h ↦ ?_⟩⟩
  · by_contra! hge
    exact h (Or.inl ⟨rfl, by omega⟩)
  · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> dsimp only at * <;> omega

/-- Every vertex `x` of `completeSubStar (ω + 1) 1` (`2 ≤ ω`) lies in an `ω`-clique supported on
`Finset.univ.erase x`. -/
theorem exists_clique_subset_completeSubStar_one_erase {ω : ℕ} (hω : 2 ≤ ω)
    (x : Fin (ω + 1)) :
    ∃ B : Finset (Fin (ω + 1)), B ⊆ Finset.univ.erase x ∧ B.card = ω - 1 ∧
      (completeSubStar (ω + 1) 1).IsClique ((insert x B : Finset (Fin (ω + 1))) : Set _) := by
  by_cases hx : x.val < ω
  · let last : Fin (ω + 1) := ⟨ω, Nat.lt_succ_self ω⟩
    have hxlast : x ≠ last := fun h ↦ by have hv := congrArg Fin.val h; dsimp [last] at hv; omega
    let B : Finset (Fin (ω + 1)) := (Finset.univ.erase last).erase x
    refine ⟨B, Finset.erase_subset_erase x (Finset.erase_subset last Finset.univ), ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxlast, Finset.mem_univ x⟩),
        Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
      omega
    · have hins : insert x B = Finset.univ.erase last :=
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hxlast, Finset.mem_univ x⟩)
      rw [hins]
      intro u hu v hv huv
      simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and] at hu hv
      have hu_lt : u.val < ω := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt)
        fun h ↦ hu (Fin.ext h)
      have hv_lt : v.val < ω := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt)
        fun h ↦ hv (Fin.ext h)
      exact completeSubStar_adj_of_lt huv hu_lt hv_lt
  · have hx_lt := x.isLt
    have hx_eq : x = ⟨ω, Nat.lt_succ_self ω⟩ := Fin.ext (by dsimp only; omega)
    subst hx_eq
    let mid : Fin (ω + 1) := ⟨ω - 1, by omega⟩
    let last : Fin (ω + 1) := ⟨ω, Nat.lt_succ_self ω⟩
    have hml : mid ≠ last := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [mid, last] at hv; omega
    let B : Finset (Fin (ω + 1)) := (Finset.univ.erase last).erase mid
    refine ⟨B, Finset.erase_subset mid (Finset.univ.erase last), ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hml, Finset.mem_univ mid⟩),
        Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
      omega
    · intro u hu v hv huv
      simp only [B, Finset.coe_insert, Finset.coe_erase, Finset.coe_univ, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hu hv
      have hval_lt : ∀ z : Fin (ω + 1), (z ≠ last ∧ z ≠ mid) → z.val < ω - 1 := by
        intro z ⟨hzl, hzm⟩
        have h1 : z.val ≠ ω := fun h ↦ hzl (Fin.ext h)
        have h2 : z.val ≠ ω - 1 := fun h ↦ hzm (Fin.ext h)
        have h3 := z.isLt
        omega
      rcases hu with rfl | huB <;> rcases hv with rfl | hvB
      · exact (huv rfl).elim
      · exact (completeSubStar_last_adj_iff (by omega) (by have := hval_lt v hvB; omega)).mpr
          (hval_lt v hvB)
      · exact ((completeSubStar_last_adj_iff (by omega) (by have := hval_lt u huB; omega)).mpr
          (hval_lt u huB)).symm
      · exact completeSubStar_adj_of_lt huv (by have := hval_lt u huB; omega)
          (by have := hval_lt v hvB; omega)

/-- Any `ω`-clique `Y` in `G` together with an external vertex `v ∉ Y` whose neighborhood in `Y`
is `N ⊆ Y` of cardinality `ω - r` (`1 ≤ r ≤ ω - 1`) induces a graph embedding
`completeSubStar (ω + 1) r ↪g G` with vertex image `insert v Y`. -/
theorem exists_embedding_completeSubStar_of_isClique {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {Y N : Finset V} {ω r : ℕ} {v : V}
    (hY_card : Y.card = ω) (hY_cl : G.IsClique (Y : Set V)) (hvY : v ∉ Y)
    (hr1 : 1 ≤ r) (hr2 : r ≤ ω - 1) (hNY : N ⊆ Y)
    (hN_adj : ∀ u ∈ Y, G.Adj v u ↔ u ∈ N) (hN_card : N.card = ω - r) :
    ∃ f : completeSubStar (ω + 1) r ↪g G,
      Finset.univ.map f.toEmbedding = insert v Y := by
  classical
  let M : Finset V := Y \ N
  have hM_card : M.card = r := by
    rw [Finset.card_sdiff_of_subset hNY, hY_card, hN_card]
    omega
  let eN : Fin (ω - r) ≃ N := (N.equivFin.trans (finCongr hN_card)).symm
  let eM : Fin r ≃ M := (M.equivFin.trans (finCongr hM_card)).symm
  let fn : Fin (ω + 1) → V := fun i ↦
    if hi1 : i.val < ω - r then (eN ⟨i.val, hi1⟩).1
    else if hi2 : i.val < ω then (eM ⟨i.val - (ω - r), by omega⟩).1
    else v
  have hfn_N : ∀ {i : Fin (ω + 1)} (hi : i.val < ω - r), fn i ∈ N := by
    intro i hi; simp [fn, hi]
  have hfn_M : ∀ {i : Fin (ω + 1)}, ¬ i.val < ω - r → (hi2 : i.val < ω) → fn i ∈ M := by
    intro i hi1 hi2; simp [fn, hi1, hi2]
  have hfn_Y : ∀ {i : Fin (ω + 1)}, i.val < ω → fn i ∈ Y := by
    intro i hi
    by_cases hi1 : i.val < ω - r
    · exact hNY (hfn_N hi1)
    · exact Finset.sdiff_subset (hfn_M hi1 hi)
  have hfn_last : ∀ {i : Fin (ω + 1)}, ¬ i.val < ω → fn i = v := by
    intro i hi
    have hi1 : ¬ i.val < ω - r := by omega
    simp [fn, hi1, hi]
  have hinj : Function.Injective fn := by
    intro i j hij
    by_cases hi1 : i.val < ω - r <;> by_cases hj1 : j.val < ω - r
    · simp only [fn, hi1, hj1, ↓reduceDIte] at hij
      have heq := congrArg (fun z : Fin (ω - r) ↦ z.val) (eN.injective (Subtype.ext hij))
      exact Fin.ext heq
    · by_cases hj2 : j.val < ω
      · have h1 := hfn_N hi1
        have h2 := (Finset.mem_sdiff.mp (hfn_M hj1 hj2)).2
        exact (h2 (hij ▸ h1)).elim
      · rw [hfn_last hj2] at hij
        exact (hvY (hij ▸ hfn_Y (by omega))).elim
    · by_cases hi2 : i.val < ω
      · have h1 := (Finset.mem_sdiff.mp (hfn_M hi1 hi2)).2
        have h2 := hfn_N hj1
        exact (h1 (hij ▸ h2)).elim
      · rw [hfn_last hi2] at hij
        exact (hvY (hij.symm ▸ hfn_Y (by omega))).elim
    · by_cases hi2 : i.val < ω <;> by_cases hj2 : j.val < ω
      · simp only [fn, hi1, hj1, hi2, hj2, ↓reduceDIte] at hij
        have heq := congrArg (fun z : Fin r ↦ z.val) (eM.injective (Subtype.ext hij))
        dsimp only at heq
        exact Fin.ext (by omega)
      · rw [hfn_last hj2] at hij
        exact (hvY (hij ▸ hfn_Y hi2)).elim
      · rw [hfn_last hi2] at hij
        exact (hvY (hij.symm ▸ hfn_Y hj2)).elim
      · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  let emb : completeSubStar (ω + 1) r ↪g G := {
    toFun := fn
    inj' := hinj
    map_rel_iff' := by
      intro i j
      change G.Adj (fn i) (fn j) ↔ (completeSubStar (ω + 1) r).Adj i j
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hi : i.val < ω <;> by_cases hj : j.val < ω
        · exact iff_of_true (hY_cl (hfn_Y hi) (hfn_Y hj) (hinj.ne hij))
            (completeSubStar_adj_of_lt hij hi hj)
        · have hj_eq : j = ⟨ω, Nat.lt_succ_self ω⟩ :=
            Fin.ext (by have := j.isLt; dsimp only; omega)
          rw [hfn_last hj, hj_eq, adj_comm G, adj_comm (completeSubStar (ω + 1) r),
            completeSubStar_last_adj_iff (by omega) hi, hN_adj _ (hfn_Y hi)]
          by_cases hi1 : i.val < ω - r
          · exact iff_of_true (hfn_N hi1) hi1
          · exact iff_of_false (Finset.mem_sdiff.mp (hfn_M hi1 hi)).2 hi1
        · have hi_eq : i = ⟨ω, Nat.lt_succ_self ω⟩ :=
            Fin.ext (by have := i.isLt; dsimp only; omega)
          rw [hfn_last hi, hi_eq, completeSubStar_last_adj_iff (by omega) hj, hN_adj _ (hfn_Y hj)]
          by_cases hj1 : j.val < ω - r
          · exact iff_of_true (hfn_N hj1) hj1
          · exact iff_of_false (Finset.mem_sdiff.mp (hfn_M hj1 hj)).2 hj1
        · exact (hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
  }
  refine ⟨emb, (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_)⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    change fn i ∈ insert v Y
    by_cases hi : i.val < ω
    · exact Finset.mem_insert_of_mem (hfn_Y hi)
    · rw [hfn_last hi]; exact Finset.mem_insert_self v Y
  · rw [Finset.card_insert_of_notMem hvY, hY_card, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]

/-! ### Figure 1 concrete instances -/

/-- Explicit edge-deletion construction of `K_4^{-1}` from Figure 1: `K_4` on
`Fin 4` without the edge `{2, 3}`. -/
def fig1K4Sub1 : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}

/-- Explicit graph isomorphism between `fig1K4Sub1` and `completeSubStar 4 1`. -/
def fig1K4Sub1Iso : fig1K4Sub1 ≃g completeSubStar 4 1 where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [fig1K4Sub1, completeSubStar_adj]

/-- Explicit edge-deletion construction of `K_4^{-2}` from Figure 1: `K_4` on
`Fin 4` without edges `{1, 3}` and `{2, 3}`. -/
def fig1K4Sub2 : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 3), s(2, 3)}

/-- Explicit graph isomorphism between `fig1K4Sub2` and `completeSubStar 4 2`. -/
def fig1K4Sub2Iso : fig1K4Sub2 ≃g completeSubStar 4 2 where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [fig1K4Sub2, completeSubStar_adj]

/-- Explicit edge-deletion construction of `K_5^{-1}` from Figure 1: `K_5` on
`Fin 5` without edge `{3, 4}`. -/
def fig1K5Sub1 : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(3, 4)}

/-- Explicit graph isomorphism between `fig1K5Sub1` and `completeSubStar 5 1`. -/
def fig1K5Sub1Iso : fig1K5Sub1 ≃g completeSubStar 5 1 where
  toEquiv := Equiv.refl (Fin 5)
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [fig1K5Sub1, completeSubStar_adj]

/-- Explicit edge-deletion construction of `K_5^{-2}` from Figure 1: `K_5` on
`Fin 5` without edges `{2, 4}` and `{3, 4}`. -/
def fig1K5Sub2 : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(2, 4), s(3, 4)}

/-- Explicit graph isomorphism between `fig1K5Sub2` and `completeSubStar 5 2`. -/
def fig1K5Sub2Iso : fig1K5Sub2 ≃g completeSubStar 5 2 where
  toEquiv := Equiv.refl (Fin 5)
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [fig1K5Sub2, completeSubStar_adj]

/-- Explicit edge-deletion construction of `K_5^{-3}` from Figure 1: `K_5` on
`Fin 5` without edges `{1, 4}`, `{2, 4}`, and `{3, 4}`. -/
def fig1K5Sub3 : SimpleGraph (Fin 5) :=
  (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(1, 4), s(2, 4), s(3, 4)}

/-- Explicit graph isomorphism between `fig1K5Sub3` and `completeSubStar 5 3`. -/
def fig1K5Sub3Iso : fig1K5Sub3 ≃g completeSubStar 5 3 where
  toEquiv := Equiv.refl (Fin 5)
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [fig1K5Sub3, completeSubStar_adj]

end Papers.arxiv_2507_13777
