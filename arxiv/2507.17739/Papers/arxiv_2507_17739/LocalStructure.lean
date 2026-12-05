module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenchong Chen, Mingyuan Rong, Zixiang Xu,
   "Optimal stability results on color-biased Hamilton cycles", arXiv:2507.17739 (v2),
   https://arxiv.org/abs/2507.17739. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2507_17739.Defs

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Vertex Classification and Global Structural Dichotomy Without Bad Bowties

This module formalizes the local-to-global structural analysis of induced subgraphs `G[U]`
containing no bad bowties in Lean with standard axioms:

1. **Common-neighbor, connectivity, and greedy matching bounds in `G.induce U`**: under the Dirac
   excess bound `(Fintype.card V : ℝ) / 2 + 6 * r ^ 2 * m ≤ G.minDegree` and
   `(Set.univ \ U).ncard ≤ 10 * r * m`, every pair of vertices in `G.induce U` shares at least
   `12 * r ^ 2 * m - 10 * r * m ≥ 28` common neighbors in `U`, `G.induce U` has diameter at most `2`
   and is connected, every link `G.induce U[(G.induce U).neighborSet v]` contains a matching of size
   `6 * r ^ 2 * m - 5 * r * m`, and any two edges in `(G.induce U).neighborSet v` admit a third
   edge vertex-disjoint from both.
2. **Wing vectors and local vertex classification**: the signed triangle color-count vector
   `wingVec` at a vertex `v`, invariance of `wingVec` across all edges inside
   `(G.induce U).neighborSet v` when `G.induce U` has no bad bowties, parameter uniqueness of
   `typeA`, `typeB` (`k ≠ ℓ`), and `typeC`, the inclusion `typeB_self_subset_typeC`
   (`B(k, k) ⊆ C(k)`), and the exhaustive mutually exclusive classification `local_classification`.
3. **Neighbor-type transitions and global structural dichotomy**: edge-transition rules between
   `typeA`, `typeB`, and `typeC`, two-step common-neighbor propagation across `G.induce U`,
   elimination of the `typeA` configuration for `r ≥ 4` via Dirac Hamiltonicity and the cycle
   color-bias bound, and the global dichotomy theorems `main_structure_ne_three`,
   `main_structure_three`, and `main_structure_dichotomy`.
4. **`G`-level core-set decompositions**: the `V`-subset families `APart` (for the symmetric
   tripartite `r = 3` branch) and `BCPart` (for the dominant-color branch), together with pairwise
   disjointness, `U`-covering, independence, and exact edge-color characterizations in `G`.

## Main declarations

- `Papers.arxiv_2507_17739.ncard_commonNeighbors_induce_ge`,
  `Papers.arxiv_2507_17739.ncard_neighborSet_induce_ge`,
  `Papers.arxiv_2507_17739.exists_common_neighbor_induce`,
  `Papers.arxiv_2507_17739.connected_induce`,
  `Papers.arxiv_2507_17739.hasMatchingOfSize_neighborSet_induce`.
- `Papers.arxiv_2507_17739.wingVec`, `Papers.arxiv_2507_17739.wingVec_eq`,
  `Papers.arxiv_2507_17739.typeB_self_subset_typeC`,
  `Papers.arxiv_2507_17739.typeA_unique`, `Papers.arxiv_2507_17739.typeB_unique`,
  `Papers.arxiv_2507_17739.typeC_unique`, `Papers.arxiv_2507_17739.local_classification`.
- `Papers.arxiv_2507_17739.mem_typeA_of_adj`,
  `Papers.arxiv_2507_17739.mem_typeC_of_mem_typeB_adj`,
  `Papers.arxiv_2507_17739.mem_typeC_or_typeB_of_adj`,
  `Papers.arxiv_2507_17739.r_eq_three_of_typeA_nonempty`,
  `Papers.arxiv_2507_17739.main_structure_ne_three`,
  `Papers.arxiv_2507_17739.main_structure_three`,
  `Papers.arxiv_2507_17739.main_structure_dichotomy`.
- `Papers.arxiv_2507_17739.APart`, `Papers.arxiv_2507_17739.pairwise_disjoint_APart`,
  `Papers.arxiv_2507_17739.iUnion_APart_eq`, `Papers.arxiv_2507_17739.isIndepSet_APart`,
  `Papers.arxiv_2507_17739.APart_adj_color`, `Papers.arxiv_2507_17739.APart_adj_color_eq_iff`.
- `Papers.arxiv_2507_17739.BCPart`, `Papers.arxiv_2507_17739.pairwise_disjoint_BCPart`,
  `Papers.arxiv_2507_17739.iUnion_BCPart_eq`, `Papers.arxiv_2507_17739.BCPart_self_adj_color`,
  `Papers.arxiv_2507_17739.isIndepSet_iUnion_BCPart_ne`,
  `Papers.arxiv_2507_17739.BCPart_ne_adj_self_color`,
  `Papers.arxiv_2507_17739.BCPart_adj_color_eq_iff`.

## Source correspondence

Corresponds to `arxiv_V2.tex`, Section 2.3 (Proposition 2.3
`\label{local'}` and Proposition 2.4 `\label{main-structure}`, lines 407–539), together with the
`G`-level core-part independence and edge-color properties used in Section 2.4 (lines 541–641).

## Formalization Notes

Two minor statement-level index conditions in Section 2.3 of `arXiv:2507.17739v2` are repaired so
that the formalized propositions match both their proofs and the extremal constructions:

1. **Distinctness `k ≠ ℓ` in branch (2) of Proposition 2.3 (`\label{local'}`, line 455).** Branch
   (2) is written as "$v \in B(k, \ell)$ for some $k, \ell \in [r]$" without requiring $k \ne \ell$,
   whereas the proof (lines 463–468) defines edge type $b(k, \ell)$ only for distinct colors
   $k \ne \ell$ and assigns monochromatic triangles of color $k$ to type $c(k)$. Because
   $B(k, k) \subseteq C(k)$ unconditionally (`typeB_self_subset_typeC`), any vertex whose incident
   and neighborhood edges all have color $k$ satisfies both $v \in B(k, k)$ and $v \in C(k)$,
   contradicting mutual exclusivity unless $k \ne \ell$ is required in branch (2)
   (`local_classification`).
2. **Transposed color order `B(ℓ, k)` in Proposition 2.4 (`\label{main-structure}`, lines 487 and
   496).** Proposition 2.4 and Section 2.4 write $\bigcup_{\ell \ne k} B(k, \ell) \cup C(k)$,
   whereas by the definition of $B(a, b)$ (lines 435–438: $L(v) = \{a\}$ and all edges in
   $G'[N^a(v)]$ colored $b$), a neighbor $u$ of $v \in C(k)$ along an $\ell$-colored edge
   ($\ell \ne k$) has $L(u) = \{\ell\}$ and neighborhood inside $C(k)$ monochromatic in color $k$,
   hence belongs to $B(\ell, k)$ rather than $B(k, \ell)$ (matching the first extremal construction
   on lines 187–192, where $V_\ell = B(\ell, r)$ for $\ell \ne r$ and $V_r = C(r)$). Replacing
   $B(k, \ell)$ by $B(\ell, k)$ repairs both parts of Proposition 2.4 (`main_structure_ne_three`,
   `main_structure_three`).

See `README.md#formalization-notes` for full details and counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2507_17739

open Function

/-! ### 1. Common-Neighbor, Connectivity, and Matching Bounds in `G.induce U` -/

section InduceDegreeAndConnectivity

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma ncard_univ_eq_card : (Set.univ : Set V).ncard = Fintype.card V :=
  (Set.ncard_univ V).trans Nat.card_eq_fintype_card

private lemma card_le_ncard_add_compl (U : Set V) :
    Fintype.card V ≤ U.ncard + (Set.univ \ U).ncard := by
  have heq : U ∪ (Set.univ \ U) = Set.univ := by
    rw [← Set.compl_eq_univ_sdiff, Set.union_compl_self]
  calc
    Fintype.card V = (Set.univ : Set V).ncard := ncard_univ_eq_card.symm
    _ = (U ∪ (Set.univ \ U)).ncard := by rw [heq]
    _ ≤ U.ncard + (Set.univ \ U).ncard := Set.ncard_union_le U (Set.univ \ U)

/-- Natural-number form of the minimum-degree lower bound:
`Fintype.card V + 12 * r ^ 2 * m ≤ 2 * G.minDegree`. -/
theorem card_add_le_two_mul_minDegree {r m : ℕ}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ)) :
    Fintype.card V + 12 * r ^ 2 * m ≤ 2 * G.minDegree := by
  have hR : (Fintype.card V : ℝ) + 12 * (r : ℝ) ^ 2 * (m : ℝ) ≤ 2 * (G.minDegree : ℝ) := by
    linarith
  exact_mod_cast hR

/-- Under `2 ≤ r`, `1 ≤ m`, and the minimum-degree lower bound, `V` has at least
`12 * r ^ 2 * m + 2` vertices. -/
theorem twelve_mul_sq_add_two_le_card {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ)) :
    12 * r ^ 2 * m + 2 ≤ Fintype.card V := by
  have hmin := card_add_le_two_mul_minDegree hdeg
  have hrm_pos : 0 < 12 * r ^ 2 * m := by positivity
  have hne : Nonempty V := by
    cases isEmpty_or_nonempty V with
    | inl _ =>
      let _ : Subsingleton V := inferInstance
      have hzero : G.minDegree = 0 := G.minDegree_of_subsingleton
      omega
    | inr hN => exact hN
  have hlt : G.minDegree < Fintype.card V := G.minDegree_lt_card
  omega

private lemma twenty_eight_le_excess {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    28 ≤ 12 * r ^ 2 * m - 10 * r * m := by
  have h1 : 2 * r ≤ r ^ 2 := by nlinarith
  have h2 : 24 * r * m ≤ 12 * r ^ 2 * m := by
    calc 24 * r * m = 12 * (2 * r) * m := by ring
      _ ≤ 12 * r ^ 2 * m := by gcongr
  have h3 : 28 + 10 * r * m ≤ 24 * r * m := by nlinarith
  exact Nat.le_sub_of_add_le (h3.trans h2)

/-- Every vertex subset `U` with `(Set.univ \ U).ncard ≤ 10 * r * m` is nonempty. -/
theorem nonempty_of_compl_ncard_le {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m) :
    U.Nonempty := by
  have hcard := twelve_mul_sq_add_two_le_card hr hm hdeg
  have h1 : 2 * r ≤ r ^ 2 := by nlinarith
  have h10 : 10 * r * m ≤ 12 * r ^ 2 * m := by
    calc 10 * r * m ≤ 12 * (2 * r) * m := by nlinarith
      _ ≤ 12 * r ^ 2 * m := by gcongr
  have huniv := card_le_ncard_add_compl U
  exact Set.nonempty_of_ncard_ne_zero (s := U) (by omega)

/-- Any two vertices `u, v : V` (equal or distinct) share at least `12 * r ^ 2 * m` common
neighbors in `G`. -/
theorem ncard_commonNeighbors_ge {r m : ℕ}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (u v : V) :
    12 * r ^ 2 * m ≤ (G.neighborSet u ∩ G.neighborSet v).ncard := by
  have hmin := card_add_le_two_mul_minDegree hdeg
  have hu : G.minDegree ≤ (G.neighborSet u).ncard := by
    rw [G.ncard_neighborSet u]; exact G.minDegree_le_degree u
  have hv : G.minDegree ≤ (G.neighborSet v).ncard := by
    rw [G.ncard_neighborSet v]; exact G.minDegree_le_degree v
  have hunion : (G.neighborSet u ∪ G.neighborSet v).ncard ≤ Fintype.card V :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq ncard_univ_eq_card
  have hsum := Set.ncard_union_add_ncard_inter (G.neighborSet u) (G.neighborSet v)
  omega

/-- Any two vertices `u, v : U` (equal or distinct) share at least `12 * r ^ 2 * m - 10 * r * m`
common neighbors in the induced graph `G.induce U`. -/
theorem ncard_commonNeighbors_induce_ge {r m : ℕ}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m) (u v : U) :
    12 * r ^ 2 * m - 10 * r * m ≤
      ((G.induce U).neighborSet u ∩ (G.induce U).neighborSet v).ncard := by
  classical
  have hG := ncard_commonNeighbors_ge hdeg u.1 v.1
  set C := G.neighborSet u.1 ∩ G.neighborSet v.1
  have himg : Subtype.val '' ((G.induce U).neighborSet u ∩ (G.induce U).neighborSet v) = C ∩ U := by
    ext x
    exact ⟨fun ⟨w, ⟨huw, hvw⟩, hwx⟩ ↦ hwx ▸ ⟨⟨huw, hvw⟩, w.2⟩,
      fun ⟨⟨hux, hvx⟩, hxU⟩ ↦ ⟨⟨x, hxU⟩, ⟨hux, hvx⟩, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  have hsub : C ⊆ (C ∩ U) ∪ (Set.univ \ U) := fun x hx ↦
    if hxU : x ∈ U then Or.inl ⟨hx, hxU⟩ else Or.inr ⟨Set.mem_univ x, hxU⟩
  have hle : C.ncard ≤ (C ∩ U).ncard + (Set.univ \ U).ncard :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  exact Nat.sub_le_iff_le_add.mpr (by omega)

/-- Every vertex `v : U` has at least `12 * r ^ 2 * m - 10 * r * m` neighbors in `G.induce U`. -/
theorem ncard_neighborSet_induce_ge {r m : ℕ}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m) (v : U) :
    12 * r ^ 2 * m - 10 * r * m ≤ ((G.induce U).neighborSet v).ncard := by
  simpa only [Set.inter_self] using ncard_commonNeighbors_induce_ge hdeg hU v v

/-- Any two vertices `u, v : U` share at least one common neighbor in `G.induce U`. -/
theorem exists_common_neighbor_induce {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m) (u v : U) :
    ∃ w : U, (G.induce U).Adj u w ∧ (G.induce U).Adj v w := by
  have hge := (twenty_eight_le_excess hr hm).trans (ncard_commonNeighbors_induce_ge hdeg hU u v)
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero
    (s := (G.induce U).neighborSet u ∩ (G.induce U).neighborSet v) (by omega)
  exact ⟨w, hw.1, hw.2⟩

/-- Every vertex `v : U` belongs to at least one triangle in `G.induce U`. -/
theorem exists_triangle_induce {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m) (v : U) :
    ∃ u w : U, (G.induce U).Adj v u ∧ (G.induce U).Adj v w ∧ (G.induce U).Adj u w := by
  obtain ⟨u, hvu, -⟩ := exists_common_neighbor_induce hr hm hdeg hU v v
  obtain ⟨w, hvw, huw⟩ := exists_common_neighbor_induce hr hm hdeg hU v u
  exact ⟨u, w, hvu, hvw, huw⟩

/-- Under the minimum-degree and deleted-set bounds, `G.induce U` is connected. -/
theorem connected_induce {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m) :
    (G.induce U).Connected := by
  have : Nonempty U := (nonempty_of_compl_ncard_le hr hm hdeg hU).to_subtype
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, inferInstance⟩
  obtain ⟨w, huw, hvw⟩ := exists_common_neighbor_induce hr hm hdeg hU u v
  exact huw.reachable.trans hvw.symm.reachable

/-- For every `v : U`, the link graph induced on `(G.induce U).neighborSet v` contains a matching
of size `6 * r ^ 2 * m - 5 * r * m`. -/
theorem hasMatchingOfSize_neighborSet_induce {r m : ℕ}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m) (v : U) :
    ((G.induce U).induce ((G.induce U).neighborSet v)).HasMatchingOfSize
      (6 * r ^ 2 * m - 5 * r * m) := by
  classical
  set G' := G.induce U
  set S := G'.neighborSet v
  set H := G'.induce S
  rw [SimpleGraph.hasMatchingOfSize_iff_le_maxMatchingSize]
  obtain ⟨M, hM, hMcard⟩ := H.exists_isMatchingSet_card_eq_maxMatchingSize
  by_contra! hlt
  have h1 : 2 * (6 * r ^ 2 * m) = 12 * r ^ 2 * m := by ring
  have h2 : 2 * (5 * r * m) = 10 * r * m := by ring
  let W := SimpleGraph.edgeMatchingVerts M
  have hWcard : W.card = 2 * H.maxMatchingSize := hMcard ▸ hM.card_edgeMatchingVerts
  have hS_ge : 12 * r ^ 2 * m - 10 * r * m ≤ Fintype.card S := by
    rw [Set.fintypeCard_eq_ncard]; exact ncard_neighborSet_induce_ge hdeg hU v
  have hnot_univ : W ≠ Finset.univ := fun heq ↦ by
    have := heq ▸ Finset.card_univ (α := S); omega
  obtain ⟨x, hxW⟩ : ∃ x : S, x ∉ W := by
    by_contra! hall; exact hnot_univ (Finset.eq_univ_of_forall hall)
  have hind := SimpleGraph.isIndepSet_compl_edgeMatchingVerts_of_card_eq_maxMatchingSize hM hMcard
  have hsub_W : (H.neighborSet x).toFinset ⊆ W := fun y hy ↦ by
    have hadj : H.Adj x y := Set.mem_toFinset.mp hy
    by_contra hyW
    exact hind (Finset.mem_coe.not.mpr hxW) (Finset.mem_coe.not.mpr hyW) hadj.ne hadj
  have himg : Subtype.val '' H.neighborSet x = G'.neighborSet x.1 ∩ S := by
    ext z
    exact ⟨fun ⟨y, hxy, hyz⟩ ↦ hyz ▸ ⟨hxy, y.2⟩, fun ⟨hxz, hzS⟩ ↦ ⟨⟨z, hzS⟩, hxz, rfl⟩⟩
  have hdeg_x : 12 * r ^ 2 * m - 10 * r * m ≤ (H.neighborSet x).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    exact ncard_commonNeighbors_induce_ge hdeg hU x.1 v
  have hcard_le : (H.neighborSet x).ncard ≤ W.card := by
    rw [Set.ncard_eq_toFinset_card' (H.neighborSet x)]
    exact Finset.card_le_card hsub_W
  omega

private lemma exists_disjoint_edge_in_neighborSet {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m) (v : U)
    {F : Set U} (hF : F.ncard ≤ 4) :
    ∃ x y : U, x ∉ F ∧ y ∉ F ∧ (G.induce U).Adj v x ∧ (G.induce U).Adj v y ∧
      (G.induce U).Adj x y := by
  classical
  let G' := G.induce U
  let S := G'.neighborSet v
  have hex := twenty_eight_le_excess hr hm
  have hS : 28 ≤ S.ncard := hex.trans (ncard_neighborSet_induce_ge hdeg hU v)
  obtain ⟨x, hxS, hxF⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard (by omega : F.ncard < S.ncard)
  let T := G'.neighborSet x ∩ S
  have hT : 28 ≤ T.ncard := hex.trans (ncard_commonNeighbors_induce_ge hdeg hU x v)
  obtain ⟨y, ⟨hxy, hyS⟩, hyF⟩ :=
    Set.sdiff_nonempty_of_ncard_lt_ncard (by omega : F.ncard < T.ncard)
  exact ⟨x, y, hxF, hyF, hxS, hyS, hxy⟩

end InduceDegreeAndConnectivity

/-! ### 2. Wing Vectors, Parameter Uniqueness, and Local Vertex Classification -/

section WingVectorsAndLocalClassification

variable {W K : Type*} {G' : SimpleGraph W}

/-- The signed wing color-count vector `c ↦ 𝟏_c(vu) + 𝟏_c(vw) - 𝟏_c(uw)` of a triangle `vuw`
at central vertex `v`. -/
noncomputable def wingVec (χ' : G'.EdgeLabeling K) (v u w : W)
    (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w) (c : K) : ℤ :=
  colorInd χ' c v u hvu + colorInd χ' c v w hvw - colorInd χ' c u w huw

/-- Unfolding characterization of `wingVec`. -/
theorem wingVec_def (χ' : G'.EdgeLabeling K) (v u w : W)
    (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w) (c : K) :
    wingVec χ' v u w hvu hvw huw c =
      colorInd χ' c v u hvu + colorInd χ' c v w hvw - colorInd χ' c u w huw :=
  rfl

private lemma wingVec_eq_ite [DecidableEq K] (χ' : G'.EdgeLabeling K) {v u w : W}
    (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w) (c : K) :
    wingVec χ' v u w hvu hvw huw c =
      (if c = χ'.get v u hvu then 1 else 0) + (if c = χ'.get v w hvw then 1 else 0) -
        (if c = χ'.get u w huw then 1 else 0) := by
  rw [wingVec_def, colorInd_def, colorInd_def, colorInd_def]; simp only [eq_comm]

private lemma ite_two_sub_eq [DecidableEq K] (a d c : K) :
    (if c = a then (1 : ℤ) else 0) + (if c = a then 1 else 0) - (if c = d then 1 else 0) =
      (if c = a then 2 else 0) - (if c = d then 1 else 0) := by
  by_cases hca : c = a
  · subst hca; simp only [↓reduceIte]; ring
  · simp only [hca, ↓reduceIte, add_zero]

private lemma eq_of_ite_eq_one [DecidableEq K] {x c : K}
    (h : (if c = x then (1 : ℤ) else 0) = 1) : x = c := by
  by_cases hx : c = x
  · exact hx.symm
  · simp only [hx, ↓reduceIte] at h; omega

private lemma eq_of_ite_sub_eq_neg_one [DecidableEq K] {x y z ℓ : K}
    (h : (if ℓ = x then (1 : ℤ) else 0) + (if ℓ = y then 1 else 0) -
      (if ℓ = z then 1 else 0) = -1) : z = ℓ := by
  by_cases hz : ℓ = z
  · exact hz.symm
  · simp only [hz, ↓reduceIte, sub_zero] at h; split_ifs at h <;> omega

private lemma eq_of_ite_sub_eq_two [DecidableEq K] {x y z k : K}
    (h : (if k = x then (1 : ℤ) else 0) + (if k = y then 1 else 0) -
      (if k = z then 1 else 0) = 2) : x = k ∧ y = k := by
  refine ⟨?_, ?_⟩
  · by_cases hx : k = x
    · exact hx.symm
    · simp only [hx, ↓reduceIte, zero_add] at h; split_ifs at h <;> omega
  · by_cases hy : k = y
    · exact hy.symm
    · simp only [hy, ↓reduceIte, add_zero] at h; split_ifs at h <;> omega

/-- Symmetry of `wingVec` upon swapping the wing endpoints `u` and `w`. -/
theorem wingVec_symm (χ' : G'.EdgeLabeling K) (v u w : W)
    (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w) :
    wingVec χ' v w u hvw hvu huw.symm = wingVec χ' v u w hvu hvw huw := by
  ext c; rw [wingVec_def, wingVec_def, colorInd_symm χ' c u w huw]; ring

/-- For every bowtie `B`, `B.colorCount χ' c` is the difference of the wing vectors of its two
wings at `B.v₁`. -/
theorem Bowtie.colorCount_eq_wingVec_sub (B : Bowtie G') (χ' : G'.EdgeLabeling K) (c : K) :
    B.colorCount χ' c =
      wingVec χ' B.v₁ B.v₂ B.v₃ B.adj₁₂ B.adj₁₃ B.adj₂₃ c -
        wingVec χ' B.v₁ B.v₄ B.v₅ B.adj₁₄ B.adj₁₅ B.adj₄₅ c := by
  rw [Bowtie.colorCount_def, wingVec_def, wingVec_def]; ring

/-- A bowtie `B` is not bad under `χ'` if and only if its two wings have identical wing vectors. -/
theorem Bowtie.not_isBad_iff_wingVec_eq (B : Bowtie G') (χ' : G'.EdgeLabeling K) :
    ¬ B.IsBad χ' ↔
      wingVec χ' B.v₁ B.v₂ B.v₃ B.adj₁₂ B.adj₁₃ B.adj₂₃ =
        wingVec χ' B.v₁ B.v₄ B.v₅ B.adj₁₄ B.adj₁₅ B.adj₄₅ := by
  rw [Bowtie.isBad_iff]; push Not; rw [funext_iff]
  exact forall_congr' fun c ↦ by rw [B.colorCount_eq_wingVec_sub, sub_eq_zero]

/-- Two vertex-disjoint edges `(u₁, u₂)` and `(w₁, w₂)` in `G'.neighborSet v` form a bowtie at `v`;
if `G'` has no bad bowties, their wing vectors agree. -/
theorem wingVec_eq_of_disjoint {χ' : G'.EdgeLabeling K}
    (hgood : ∀ B : Bowtie G', ¬ B.IsBad χ') {v u₁ u₂ w₁ w₂ : W}
    (hvu₁ : G'.Adj v u₁) (hvu₂ : G'.Adj v u₂) (hu₁₂ : G'.Adj u₁ u₂)
    (hvw₁ : G'.Adj v w₁) (hvw₂ : G'.Adj v w₂) (hw₁₂ : G'.Adj w₁ w₂)
    (hdisj : Disjoint ({u₁, u₂} : Set W) {w₁, w₂}) :
    wingVec χ' v u₁ u₂ hvu₁ hvu₂ hu₁₂ = wingVec χ' v w₁ w₂ hvw₁ hvw₂ hw₁₂ := by
  have hd := Set.disjoint_left.mp hdisj
  have hnodup : [v, u₁, u₂, w₁, w₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hvu₁.ne, hvu₂.ne, hvw₁.ne, hvw₂.ne⟩,
      ⟨hu₁₂.ne, fun h ↦ hd (Or.inl rfl) (Or.inl h), fun h ↦ hd (Or.inl rfl) (Or.inr h)⟩,
      ⟨fun h ↦ hd (Or.inr rfl) (Or.inl h), fun h ↦ hd (Or.inr rfl) (Or.inr h)⟩, hw₁₂.ne⟩
  let B : Bowtie G' :=
    { v₁ := v, v₂ := u₁, v₃ := u₂, v₄ := w₁, v₅ := w₂, nodup := hnodup
      adj₁₂ := hvu₁, adj₁₃ := hvu₂, adj₁₄ := hvw₁, adj₁₅ := hvw₂
      adj₂₃ := hu₁₂, adj₄₅ := hw₁₂ }
  exact (B.not_isBad_iff_wingVec_eq χ').mp (hgood B)

/-- Unconditional inclusion `B(k, k) ⊆ C(k)` showing why `k ≠ ℓ` is necessary for mutual
exclusivity between `typeB` and `typeC`. -/
theorem typeB_self_subset_typeC (χ' : G'.EdgeLabeling K) (k : K) :
    typeB χ' k k ⊆ typeC χ' k := by
  intro v hv
  rw [mem_typeB_iff] at hv; rw [mem_typeC_iff]
  refine ⟨hv.2, fun u ⟨hvu, hne⟩ ↦ (hne (Set.mem_singleton_iff.mp (hv.1 ▸ ⟨u, hvu, rfl⟩))).elim,
    fun ℓ hℓ ↦ ?_⟩
  rw [hv.1, Set.sdiff_self, Set.mem_empty_iff_false] at hℓ; exact hℓ.elim

/-- If `v ∈ typeA χ' j k ℓ`, then every triangle `vuw` at `v` has wing vector `e_j + e_k - e_ℓ`. -/
theorem wingVec_eq_of_mem_typeA [DecidableEq K] {χ' : G'.EdgeLabeling K} {j k ℓ : K}
    {v u w : W} (hv : v ∈ typeA χ' j k ℓ)
    (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w) (c : K) :
    wingVec χ' v u w hvu hvw huw c =
      (if c = j then 1 else 0) + (if c = k then 1 else 0) - (if c = ℓ then 1 else 0) := by
  rw [mem_typeA_iff] at hv
  rcases hv with ⟨hL, hind_j, hind_k, hcol⟩
  have hcu : χ'.get v u hvu = j ∨ χ'.get v u hvu = k := by
    have : χ'.get v u hvu ∈ ({j, k} : Set K) := hL ▸ ⟨u, hvu, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hcw : χ'.get v w hvw = j ∨ χ'.get v w hvw = k := by
    have : χ'.get v w hvw ∈ ({j, k} : Set K) := hL ▸ ⟨w, hvw, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have huw_col : χ'.get u w huw = ℓ := hcol
    (hcu.elim (fun h ↦ Or.inl ⟨hvu, h⟩) (fun h ↦ Or.inr ⟨hvu, h⟩))
    (hcw.elim (fun h ↦ Or.inl ⟨hvw, h⟩) (fun h ↦ Or.inr ⟨hvw, h⟩)) huw
  rw [wingVec_eq_ite, huw_col]
  rcases hcu with huj | huk <;> rcases hcw with hwj | hwk
  · exact (hind_j ⟨hvu, huj⟩ ⟨hvw, hwj⟩ huw.ne huw).elim
  · rw [huj, hwk]
  · rw [huk, hwj]; ring
  · exact (hind_k ⟨hvu, huk⟩ ⟨hvw, hwk⟩ huw.ne huw).elim

/-- If `v ∈ typeB χ' k ℓ`, then every triangle `vuw` at `v` has wing vector `2 e_k - e_ℓ`. -/
theorem wingVec_eq_of_mem_typeB [DecidableEq K] {χ' : G'.EdgeLabeling K} {k ℓ : K}
    {v u w : W} (hv : v ∈ typeB χ' k ℓ)
    (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w) (c : K) :
    wingVec χ' v u w hvu hvw huw c =
      (if c = k then 2 else 0) - (if c = ℓ then 1 else 0) := by
  rw [mem_typeB_iff] at hv
  have hcu : χ'.get v u hvu = k := Set.mem_singleton_iff.mp (hv.1 ▸ ⟨u, hvu, rfl⟩)
  have hcw : χ'.get v w hvw = k := Set.mem_singleton_iff.mp (hv.1 ▸ ⟨w, hvw, rfl⟩)
  rw [wingVec_eq_ite, hcu, hcw, hv.2 ⟨hvu, hcu⟩ ⟨hvw, hcw⟩ huw, ite_two_sub_eq]

/-- If `v ∈ typeC χ' k`, then every triangle `vuw` at `v` has wing vector `e_k`. -/
theorem wingVec_eq_of_mem_typeC [DecidableEq K] {χ' : G'.EdgeLabeling K} {k : K}
    {v u w : W} (hv : v ∈ typeC χ' k)
    (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w) (c : K) :
    wingVec χ' v u w hvu hvw huw c = if c = k then 1 else 0 := by
  rw [mem_typeC_iff] at hv
  rcases hv with ⟨hkk, hind_nk, hkℓ⟩
  by_cases hcu : χ'.get v u hvu = k
  · by_cases hcw : χ'.get v w hvw = k
    · rw [wingVec_eq_ite, hcu, hcw, hkk ⟨hvu, hcu⟩ ⟨hvw, hcw⟩ huw]; ring
    · have huw_col := hkℓ _ ⟨⟨w, hvw, rfl⟩, hcw⟩ ⟨hvu, hcu⟩ ⟨hvw, rfl⟩ huw
      rw [wingVec_eq_ite, hcu, huw_col]; ring
  · by_cases hcw : χ'.get v w hvw = k
    · have hwu_col := hkℓ _ ⟨⟨u, hvu, rfl⟩, hcu⟩ ⟨hvw, hcw⟩ ⟨hvu, rfl⟩ huw.symm
      have huw_col : χ'.get u w huw = χ'.get v u hvu := by rw [χ'.get_comm]; exact hwu_col
      rw [wingVec_eq_ite, hcw, huw_col]; ring
    · exact (hind_nk ⟨hvu, hcu⟩ ⟨hvw, hcw⟩ huw.ne huw).elim

/-- Parameter uniqueness for `typeA` at any vertex belonging to at least one triangle. -/
theorem typeA_unique {χ' : G'.EdgeLabeling K} {j₁ k₁ ℓ₁ j₂ k₂ ℓ₂ : K}
    (hjℓ₁ : j₁ ≠ ℓ₁) (hkℓ₁ : k₁ ≠ ℓ₁)
    {v u w : W} (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w)
    (hv₁ : v ∈ typeA χ' j₁ k₁ ℓ₁) (hv₂ : v ∈ typeA χ' j₂ k₂ ℓ₂) :
    ({j₁, k₁} : Set K) = {j₂, k₂} ∧ ℓ₁ = ℓ₂ := by
  classical
  refine ⟨(mem_typeA_iff.mp hv₁).1.symm.trans (mem_typeA_iff.mp hv₂).1, ?_⟩
  have h₂ := (wingVec_eq_of_mem_typeA hv₁ hvu hvw huw ℓ₁).symm.trans
    (wingVec_eq_of_mem_typeA hv₂ hvu hvw huw ℓ₁)
  simp only [hjℓ₁.symm, hkℓ₁.symm, ↓reduceIte] at h₂
  by_contra hne; simp only [hne, ↓reduceIte, sub_zero] at h₂; split_ifs at h₂ <;> omega

/-- Parameter uniqueness for `typeB` (`k ≠ ℓ`) at any vertex belonging to at least one triangle. -/
theorem typeB_unique {χ' : G'.EdgeLabeling K} {k₁ ℓ₁ k₂ ℓ₂ : K}
    (hkℓ₁ : k₁ ≠ ℓ₁)
    {v u w : W} (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w)
    (hv₁ : v ∈ typeB χ' k₁ ℓ₁) (hv₂ : v ∈ typeB χ' k₂ ℓ₂) :
    k₁ = k₂ ∧ ℓ₁ = ℓ₂ := by
  classical
  refine ⟨?_, ?_⟩
  · have h₂ := (wingVec_eq_of_mem_typeB hv₁ hvu hvw huw k₁).symm.trans
      (wingVec_eq_of_mem_typeB hv₂ hvu hvw huw k₁)
    simp only [hkℓ₁, ↓reduceIte] at h₂
    by_contra hne; simp only [hne, ↓reduceIte, zero_sub] at h₂; split_ifs at h₂ <;> omega
  · have h₂ := (wingVec_eq_of_mem_typeB hv₁ hvu hvw huw ℓ₁).symm.trans
      (wingVec_eq_of_mem_typeB hv₂ hvu hvw huw ℓ₁)
    simp only [hkℓ₁.symm, ↓reduceIte] at h₂
    by_contra hne; simp only [hne, ↓reduceIte, sub_zero] at h₂; split_ifs at h₂ <;> omega

/-- Parameter uniqueness for `typeC` at any vertex belonging to at least one triangle. -/
theorem typeC_unique {χ' : G'.EdgeLabeling K} {k₁ k₂ : K}
    {v u w : W} (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w)
    (hv₁ : v ∈ typeC χ' k₁) (hv₂ : v ∈ typeC χ' k₂) :
    k₁ = k₂ := by
  classical
  have h₂ := (wingVec_eq_of_mem_typeC hv₁ hvu hvw huw k₁).symm.trans
    (wingVec_eq_of_mem_typeC hv₂ hvu hvw huw k₁)
  by_contra hne; simp [hne] at h₂

private lemma not_mem_typeA_and_typeB {χ' : G'.EdgeLabeling K} {j k ℓ k' ℓ' : K}
    (hjk : j ≠ k) (hk'ℓ' : k' ≠ ℓ')
    {v u w : W} (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w)
    (hA : v ∈ typeA χ' j k ℓ) (hB : v ∈ typeB χ' k' ℓ') : False := by
  classical
  have h₂ := (wingVec_eq_of_mem_typeA hA hvu hvw huw k').symm.trans
    (wingVec_eq_of_mem_typeB hB hvu hvw huw k')
  by_cases hkj : k' = j
  · subst hkj; simp only [hjk, hk'ℓ', ↓reduceIte] at h₂; split_ifs at h₂ <;> omega
  · simp only [hkj, hk'ℓ', ↓reduceIte] at h₂; split_ifs at h₂ <;> omega

private lemma not_mem_typeA_and_typeC {χ' : G'.EdgeLabeling K} {j k ℓ k' : K}
    (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ)
    {v u w : W} (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w)
    (hA : v ∈ typeA χ' j k ℓ) (hC : v ∈ typeC χ' k') : False := by
  classical
  have h₂ := (wingVec_eq_of_mem_typeA hA hvu hvw huw ℓ).symm.trans
    (wingVec_eq_of_mem_typeC hC hvu hvw huw ℓ)
  simp only [hjℓ.symm, hkℓ.symm, ↓reduceIte] at h₂; split_ifs at h₂ <;> omega

private lemma not_mem_typeB_and_typeC {χ' : G'.EdgeLabeling K} {k ℓ k' : K}
    (hkℓ : k ≠ ℓ)
    {v u w : W} (hvu : G'.Adj v u) (hvw : G'.Adj v w) (huw : G'.Adj u w)
    (hB : v ∈ typeB χ' k ℓ) (hC : v ∈ typeC χ' k') : False := by
  classical
  have h₂ := (wingVec_eq_of_mem_typeB hB hvu hvw huw ℓ).symm.trans
    (wingVec_eq_of_mem_typeC hC hvu hvw huw ℓ)
  simp only [hkℓ.symm, ↓reduceIte] at h₂; split_ifs at h₂ <;> omega

section InducedLocalClassification

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In `G.induce U` without bad bowties, all edges in `(G.induce U).neighborSet v` have the same
wing vector at `v`. -/
theorem wingVec_eq {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {v u₁ u₂ w₁ w₂ : U}
    (hvu₁ : (G.induce U).Adj v u₁) (hvu₂ : (G.induce U).Adj v u₂) (hu₁₂ : (G.induce U).Adj u₁ u₂)
    (hvw₁ : (G.induce U).Adj v w₁) (hvw₂ : (G.induce U).Adj v w₂) (hw₁₂ : (G.induce U).Adj w₁ w₂) :
    wingVec (inducedColoring χ U) v u₁ u₂ hvu₁ hvu₂ hu₁₂ =
      wingVec (inducedColoring χ U) v w₁ w₂ hvw₁ hvw₂ hw₁₂ := by
  let F : Set U := {u₁, u₂, w₁, w₂}
  have hF : F.ncard ≤ 4 := by
    calc
      ({u₁, u₂, w₁, w₂} : Set U).ncard ≤ ({u₂, w₁, w₂} : Set U).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ ({w₁, w₂} : Set U).ncard + 1 + 1 := by gcongr; exact Set.ncard_insert_le _ _
      _ ≤ ({w₂} : Set U).ncard + 1 + 1 + 1 := by gcongr; exact Set.ncard_insert_le _ _
      _ = 4 := by simp
  obtain ⟨x, y, hxF, hyF, hvx, hvy, hxy⟩ :=
    exists_disjoint_edge_in_neighborSet hr hm hdeg hU v hF
  have hdisj₁ : Disjoint ({u₁, u₂} : Set U) {x, y} := by
    rw [Set.disjoint_left]
    rintro z (rfl | rfl) (rfl | rfl) <;> [exact hxF (by simp [F]); exact hyF (by simp [F]);
      exact hxF (by simp [F]); exact hyF (by simp [F])]
  have hdisj₂ : Disjoint ({w₁, w₂} : Set U) {x, y} := by
    rw [Set.disjoint_left]
    rintro z (rfl | rfl) (rfl | rfl) <;> [exact hxF (by simp [F]); exact hyF (by simp [F]);
      exact hxF (by simp [F]); exact hyF (by simp [F])]
  exact (wingVec_eq_of_disjoint hgood hvu₁ hvu₂ hu₁₂ hvx hvy hxy hdisj₁).trans
    (wingVec_eq_of_disjoint hgood hvw₁ hvw₂ hw₁₂ hvx hvy hxy hdisj₂).symm

private lemma mem_typeA_of_wingVec_eq {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {v u₀ w₀ : U} (hvu₀ : (G.induce U).Adj v u₀) (hvw₀ : (G.induce U).Adj v w₀)
    (huw₀ : (G.induce U).Adj u₀ w₀) {j k ℓ : Fin r}
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ)
    (hg : ∀ c : Fin r, wingVec (inducedColoring χ U) v u₀ w₀ hvu₀ hvw₀ huw₀ c =
      (if c = j then 1 else 0) + (if c = k then 1 else 0) - (if c = ℓ then 1 else 0)) :
    v ∈ typeA (inducedColoring χ U) j k ℓ := by
  set χ' := inducedColoring χ U
  have htri : ∀ {u w : U} (hvu : (G.induce U).Adj v u) (hvw : (G.induce U).Adj v w)
      (huw : (G.induce U).Adj u w),
      ((χ'.get v u hvu = j ∧ χ'.get v w hvw = k) ∨
        (χ'.get v u hvu = k ∧ χ'.get v w hvw = j)) ∧ χ'.get u w huw = ℓ := by
    intro u w hvu hvw huw
    have heq := congr_fun (wingVec_eq hr hm hdeg hU hgood hvu hvw huw hvu₀ hvw₀ huw₀)
    have h_ell := (heq ℓ).trans (hg ℓ); have h_j := (heq j).trans (hg j)
    have h_k := (heq k).trans (hg k)
    rw [wingVec_eq_ite] at h_ell h_j h_k
    have hz : χ'.get u w huw = ℓ := by
      refine eq_of_ite_sub_eq_neg_one (x := χ'.get v u hvu) (y := χ'.get v w hvw) ?_
      simp only [hjℓ.symm, hkℓ.symm, ↓reduceIte] at h_ell; linarith
    refine ⟨?_, hz⟩; rw [hz] at h_j h_k
    by_cases hxj : χ'.get v u hvu = j
    · left; refine ⟨hxj, eq_of_ite_eq_one ?_⟩
      rw [hxj] at h_k; simp only [hjk.symm, hkℓ, ↓reduceIte] at h_k; linarith
    · right
      have hxj' : j ≠ (inducedColoring χ U).get v u hvu := Ne.symm hxj
      have hyj : χ'.get v w hvw = j := by
        refine eq_of_ite_eq_one ?_; simp only [hxj', hjk, hjℓ, ↓reduceIte] at h_j; linarith
      refine ⟨eq_of_ite_eq_one ?_, hyj⟩
      rw [hyj] at h_k; simp only [hjk.symm, hkℓ, ↓reduceIte] at h_k; linarith
  rw [mem_typeA_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · ext c; simp only [mem_incidentColors_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hvu, hcu⟩ ↦ ?_, fun hc ↦ ?_⟩
    · obtain ⟨w, hvw, huw⟩ := exists_common_neighbor_induce hr hm hdeg hU v u
      exact hcu ▸ (htri hvu hvw huw).1.imp And.left And.left
    · rcases hc with rfl | rfl
      · exact (htri hvu₀ hvw₀ huw₀).1.elim (fun h ↦ ⟨u₀, hvu₀, h.1⟩) (fun h ↦ ⟨w₀, hvw₀, h.2⟩)
      · exact (htri hvu₀ hvw₀ huw₀).1.elim (fun h ↦ ⟨w₀, hvw₀, h.2⟩) (fun h ↦ ⟨u₀, hvu₀, h.1⟩)
  · intro u ⟨hvu, huj⟩ w ⟨hvw, hwj⟩ _ huw
    exact (htri hvu hvw huw).1.elim
      (fun h ↦ hjk (hwj.symm.trans h.2)) (fun h ↦ hjk (huj.symm.trans h.1))
  · intro u ⟨hvu, huk⟩ w ⟨hvw, hwk⟩ _ huw
    exact (htri hvu hvw huw).1.elim
      (fun h ↦ hjk (h.1.symm.trans huk)) (fun h ↦ hjk (h.2.symm.trans hwk))
  · intro u w hu hw huw
    exact (htri (hu.elim Exists.fst Exists.fst) (hw.elim Exists.fst Exists.fst) huw).2

private lemma mem_typeB_of_wingVec_eq {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {v u₀ w₀ : U} (hvu₀ : (G.induce U).Adj v u₀) (hvw₀ : (G.induce U).Adj v w₀)
    (huw₀ : (G.induce U).Adj u₀ w₀) {k ℓ : Fin r} (hkℓ : k ≠ ℓ)
    (hg : ∀ c : Fin r, wingVec (inducedColoring χ U) v u₀ w₀ hvu₀ hvw₀ huw₀ c =
      (if c = k then 2 else 0) - (if c = ℓ then 1 else 0)) :
    v ∈ typeB (inducedColoring χ U) k ℓ := by
  set χ' := inducedColoring χ U
  have htri : ∀ {u w : U} (hvu : (G.induce U).Adj v u) (hvw : (G.induce U).Adj v w)
      (huw : (G.induce U).Adj u w),
      χ'.get v u hvu = k ∧ χ'.get v w hvw = k ∧ χ'.get u w huw = ℓ := by
    intro u w hvu hvw huw
    have heq := congr_fun (wingVec_eq hr hm hdeg hU hgood hvu hvw huw hvu₀ hvw₀ huw₀)
    have h_k := (heq k).trans (hg k); have h_ell := (heq ℓ).trans (hg ℓ)
    rw [wingVec_eq_ite] at h_k h_ell
    obtain ⟨hxk, hyk⟩ : χ'.get v u hvu = k ∧ χ'.get v w hvw = k := by
      refine eq_of_ite_sub_eq_two (z := χ'.get u w huw) ?_
      simp only [hkℓ, ↓reduceIte] at h_k; linarith
    refine ⟨hxk, hyk, eq_of_ite_sub_eq_neg_one (x := χ'.get v u hvu) (y := χ'.get v w hvw) ?_⟩
    simp only [hkℓ.symm, ↓reduceIte] at h_ell; linarith
  rw [mem_typeB_iff]
  refine ⟨?_, fun u w ⟨hvu, _⟩ ⟨hvw, _⟩ huw ↦ (htri hvu hvw huw).2.2⟩
  ext c; simp only [mem_incidentColors_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hvu, hcu⟩ ↦ ?_, fun h ↦ h ▸ ⟨u₀, hvu₀, (htri hvu₀ hvw₀ huw₀).1⟩⟩
  obtain ⟨w, hvw, huw⟩ := exists_common_neighbor_induce hr hm hdeg hU v u
  exact hcu ▸ (htri hvu hvw huw).1

private lemma mem_typeC_of_wingVec_eq {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {v u₀ w₀ : U} (hvu₀ : (G.induce U).Adj v u₀) (hvw₀ : (G.induce U).Adj v w₀)
    (huw₀ : (G.induce U).Adj u₀ w₀) {k : Fin r}
    (hg : ∀ c : Fin r, wingVec (inducedColoring χ U) v u₀ w₀ hvu₀ hvw₀ huw₀ c =
      if c = k then 1 else 0) :
    v ∈ typeC (inducedColoring χ U) k := by
  rw [mem_typeC_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u w ⟨hvu, huk⟩ ⟨hvw, hwk⟩ huw
    have heq := (congr_fun (wingVec_eq hr hm hdeg hU hgood hvu hvw huw hvu₀ hvw₀ huw₀) k).trans
      (hg k)
    rw [wingVec_eq_ite, huk, hwk] at heq
    refine eq_of_ite_eq_one ?_; simp only [↓reduceIte] at heq; linarith
  · intro u ⟨hvu, huk⟩ w ⟨hvw, hwk⟩ _ huw
    have heq := (congr_fun (wingVec_eq hr hm hdeg hU hgood hvu hvw huw hvu₀ hvw₀ huw₀) k).trans
      (hg k)
    rw [wingVec_eq_ite] at heq
    simp only [Ne.symm huk, Ne.symm hwk, ↓reduceIte] at heq; split_ifs at heq <;> omega
  · intro ℓ ⟨_, hℓk⟩ u w ⟨hvu, huk⟩ ⟨hvw, hwℓ⟩ huw
    have hℓk' : ℓ ≠ k := Set.mem_singleton_iff.not.mp hℓk
    have heq := (congr_fun (wingVec_eq hr hm hdeg hU hgood hvu hvw huw hvu₀ hvw₀ huw₀) ℓ).trans
      (hg ℓ)
    rw [wingVec_eq_ite, huk, hwℓ] at heq
    refine eq_of_ite_eq_one ?_; simp only [hℓk', ↓reduceIte] at heq; linarith

/-- **Local vertex classification in induced subgraphs without bad bowties.** Every vertex `v : U`
belongs to `typeA χ' j k ℓ` for pairwise distinct `j, k, ℓ`, to `typeB χ' k ℓ` for distinct
`k ≠ ℓ`, or to `typeC χ' k`, and these three structural branches are pairwise mutually exclusive. -/
theorem local_classification {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U)) (v : U) :
    let χ' := inducedColoring χ U
    let P₁ := ∃ j k ℓ : Fin r, j ≠ k ∧ j ≠ ℓ ∧ k ≠ ℓ ∧ v ∈ typeA χ' j k ℓ
    let P₂ := ∃ k ℓ : Fin r, k ≠ ℓ ∧ v ∈ typeB χ' k ℓ
    let P₃ := ∃ k : Fin r, v ∈ typeC χ' k
    (P₁ ∨ P₂ ∨ P₃) ∧ ¬ (P₁ ∧ P₂) ∧ ¬ (P₁ ∧ P₃) ∧ ¬ (P₂ ∧ P₃) := by
  let χ' := inducedColoring χ U
  obtain ⟨u₀, w₀, hvu₀, hvw₀, huw₀⟩ := exists_triangle_induce hr hm hdeg hU v
  refine ⟨?_, ?_, ?_, ?_⟩
  · set a := χ'.get v u₀ hvu₀; set b := χ'.get v w₀ hvw₀; set d := χ'.get u₀ w₀ huw₀
    by_cases hab : a = b
    · by_cases had : a = d
      · right; right
        refine ⟨a, mem_typeC_of_wingVec_eq hr hm hdeg hU hgood hvu₀ hvw₀ huw₀ fun c ↦ ?_⟩
        rw [wingVec_eq_ite]; change (if c = a then 1 else 0) + (if c = b then 1 else 0) -
          (if c = d then 1 else 0) = if c = a then 1 else 0
        rw [← hab, ← had]; ring
      · right; left
        refine ⟨a, d, had,
          mem_typeB_of_wingVec_eq hr hm hdeg hU hgood hvu₀ hvw₀ huw₀ had fun c ↦ ?_⟩
        rw [wingVec_eq_ite]; change (if c = a then 1 else 0) + (if c = b then 1 else 0) -
          (if c = d then 1 else 0) = (if c = a then 2 else 0) - (if c = d then 1 else 0)
        rw [← hab, ite_two_sub_eq]
    · by_cases had : a = d
      · right; right
        refine ⟨b, mem_typeC_of_wingVec_eq hr hm hdeg hU hgood hvu₀ hvw₀ huw₀ fun c ↦ ?_⟩
        rw [wingVec_eq_ite]; change (if c = a then 1 else 0) + (if c = b then 1 else 0) -
          (if c = d then 1 else 0) = if c = b then 1 else 0
        rw [← had]; ring
      · by_cases hbd : b = d
        · right; right
          refine ⟨a, mem_typeC_of_wingVec_eq hr hm hdeg hU hgood hvu₀ hvw₀ huw₀ fun c ↦ ?_⟩
          rw [wingVec_eq_ite]; change (if c = a then 1 else 0) + (if c = b then 1 else 0) -
            (if c = d then 1 else 0) = if c = a then 1 else 0
          rw [← hbd]; ring
        · left
          refine ⟨a, b, d, hab, had, hbd,
            mem_typeA_of_wingVec_eq hr hm hdeg hU hgood hvu₀ hvw₀ huw₀ hab had hbd fun c ↦ ?_⟩
          rw [wingVec_eq_ite]
  · rintro ⟨⟨j, k, ℓ, hjk, -, -, hA⟩, ⟨k', ℓ', hk'ℓ', hB⟩⟩
    exact not_mem_typeA_and_typeB hjk hk'ℓ' hvu₀ hvw₀ huw₀ hA hB
  · rintro ⟨⟨j, k, ℓ, -, hjℓ, hkℓ, hA⟩, ⟨k', hC⟩⟩
    exact not_mem_typeA_and_typeC hjℓ hkℓ hvu₀ hvw₀ huw₀ hA hC
  · rintro ⟨⟨k, ℓ, hkℓ, hB⟩, ⟨k', hC⟩⟩
    exact not_mem_typeB_and_typeC hkℓ hvu₀ hvw₀ huw₀ hB hC

end InducedLocalClassification

end WingVectorsAndLocalClassification

/-! ### 3. Neighbor-Type Transitions and Global Structural Dichotomy -/

section GlobalDichotomy

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `v ∈ typeA χ' j k ℓ` for pairwise distinct `j, k, ℓ` and `(G.induce U).Adj v u`, then
`u ∈ typeA χ' k ℓ j ∪ typeA χ' ℓ j k`. -/
theorem mem_typeA_of_adj {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {j k ℓ : Fin r} (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ)
    {v u : U} (hv : v ∈ typeA (inducedColoring χ U) j k ℓ) (hvu : (G.induce U).Adj v u) :
    u ∈ typeA (inducedColoring χ U) k ℓ j ∪ typeA (inducedColoring χ U) ℓ j k := by
  let χ' := inducedColoring χ U
  obtain ⟨w, hvw, huw⟩ := exists_common_neighbor_induce hr hm hdeg hU v u
  rw [mem_typeA_iff] at hv
  rcases hv with ⟨hL, hind_j, hind_k, hcol⟩
  have hcu : χ'.get v u hvu = j ∨ χ'.get v u hvu = k := by
    have : χ'.get v u hvu ∈ ({j, k} : Set (Fin r)) := hL ▸ ⟨u, hvu, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hcw : χ'.get v w hvw = j ∨ χ'.get v w hvw = k := by
    have : χ'.get v w hvw ∈ ({j, k} : Set (Fin r)) := hL ▸ ⟨w, hvw, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have huw_col : χ'.get u w huw = ℓ := hcol
    (hcu.elim (fun h ↦ Or.inl ⟨hvu, h⟩) (fun h ↦ Or.inr ⟨hvu, h⟩))
    (hcw.elim (fun h ↦ Or.inl ⟨hvw, h⟩) (fun h ↦ Or.inr ⟨hvw, h⟩)) huw
  rcases hcu with huj | huk <;> rcases hcw with hwj | hwk
  · exact (hind_j ⟨hvu, huj⟩ ⟨hvw, hwj⟩ huw.ne huw).elim
  · right
    refine mem_typeA_of_wingVec_eq hr hm hdeg hU hgood hvu.symm huw hvw hjℓ.symm hkℓ.symm hjk ?_
    intro c
    have hcuv : χ'.get u v hvu.symm = j := by rw [χ'.get_comm]; exact huj
    rw [wingVec_eq_ite, hcuv, huw_col, hwk]; ring
  · left
    refine mem_typeA_of_wingVec_eq hr hm hdeg hU hgood hvu.symm huw hvw hkℓ hjk.symm hjℓ.symm ?_
    intro c
    have hcuv : χ'.get u v hvu.symm = k := by rw [χ'.get_comm]; exact huk
    rw [wingVec_eq_ite, hcuv, huw_col, hwj]
  · exact (hind_k ⟨hvu, huk⟩ ⟨hvw, hwk⟩ huw.ne huw).elim

/-- If `v ∈ typeB χ' k ℓ` (`k ≠ ℓ`) and `(G.induce U).Adj v u`, then `u ∈ typeC χ' ℓ`. -/
theorem mem_typeC_of_mem_typeB_adj {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {k ℓ : Fin r} {v u : U} (hv : v ∈ typeB (inducedColoring χ U) k ℓ)
    (hvu : (G.induce U).Adj v u) :
    u ∈ typeC (inducedColoring χ U) ℓ := by
  let χ' := inducedColoring χ U
  obtain ⟨w, hvw, huw⟩ := exists_common_neighbor_induce hr hm hdeg hU v u
  rw [mem_typeB_iff] at hv
  have hcu : χ'.get v u hvu = k := Set.mem_singleton_iff.mp (hv.1 ▸ ⟨u, hvu, rfl⟩)
  have hcw : χ'.get v w hvw = k := Set.mem_singleton_iff.mp (hv.1 ▸ ⟨w, hvw, rfl⟩)
  have hcuv : χ'.get u v hvu.symm = k := by rw [χ'.get_comm]; exact hcu
  refine mem_typeC_of_wingVec_eq hr hm hdeg hU hgood hvu.symm huw hvw fun c ↦ ?_
  rw [wingVec_eq_ite, hcuv, hv.2 ⟨hvu, hcu⟩ ⟨hvw, hcw⟩ huw, hcw]; ring

/-- If `v ∈ typeC χ' k` and `(G.induce U).Adj v u` has color `k`, then `u ∈ typeC χ' k`. -/
theorem mem_typeC_of_mem_typeC_of_eq {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {k : Fin r} {v u : U} (hv : v ∈ typeC (inducedColoring χ U) k)
    (hvu : (G.induce U).Adj v u) (hcol_vu : (inducedColoring χ U).get v u hvu = k) :
    u ∈ typeC (inducedColoring χ U) k := by
  let χ' := inducedColoring χ U
  obtain ⟨w, hvw, huw⟩ := exists_common_neighbor_induce hr hm hdeg hU v u
  rw [mem_typeC_iff] at hv
  rcases hv with ⟨hkk, -, hkℓ⟩
  have hcuv : χ'.get u v hvu.symm = k := by rw [χ'.get_comm]; exact hcol_vu
  by_cases hcw : χ'.get v w hvw = k
  · refine mem_typeC_of_wingVec_eq hr hm hdeg hU hgood hvu.symm huw hvw fun c ↦ ?_
    rw [wingVec_eq_ite, hcuv, hkk ⟨hvu, hcol_vu⟩ ⟨hvw, hcw⟩ huw, hcw]; ring
  · have huw_col := hkℓ _ ⟨⟨w, hvw, rfl⟩, hcw⟩ ⟨hvu, hcol_vu⟩ ⟨hvw, rfl⟩ huw
    refine mem_typeC_of_wingVec_eq hr hm hdeg hU hgood hvu.symm huw hvw fun c ↦ ?_
    rw [wingVec_eq_ite, hcuv, huw_col]; ring

/-- If `v ∈ typeC χ' k` and `(G.induce U).Adj v u` has color `ℓ ≠ k`, then `u ∈ typeB χ' ℓ k`. -/
theorem mem_typeB_of_mem_typeC_of_ne {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {k ℓ : Fin r} {v u : U} (hv : v ∈ typeC (inducedColoring χ U) k)
    (hvu : (G.induce U).Adj v u) (hcol_vu : (inducedColoring χ U).get v u hvu = ℓ)
    (hℓk : ℓ ≠ k) :
    u ∈ typeB (inducedColoring χ U) ℓ k := by
  let χ' := inducedColoring χ U
  obtain ⟨w, hvw, huw⟩ := exists_common_neighbor_induce hr hm hdeg hU v u
  rw [mem_typeC_iff] at hv
  rcases hv with ⟨-, hind_nk, hkℓ⟩
  have hcw : χ'.get v w hvw = k := by
    by_contra hnk; exact hind_nk ⟨hvu, hcol_vu ▸ hℓk⟩ ⟨hvw, hnk⟩ huw.ne huw
  have hwu_col := hkℓ ℓ ⟨⟨u, hvu, hcol_vu⟩, hℓk⟩ ⟨hvw, hcw⟩ ⟨hvu, hcol_vu⟩ huw.symm
  have huw_col : χ'.get u w huw = ℓ := by rw [χ'.get_comm]; exact hwu_col
  have hcuv : χ'.get u v hvu.symm = ℓ := by rw [χ'.get_comm]; exact hcol_vu
  refine mem_typeB_of_wingVec_eq hr hm hdeg hU hgood hvu.symm huw hvw hℓk fun c ↦ ?_
  rw [wingVec_eq_ite, hcuv, huw_col, hcw, ite_two_sub_eq]

/-- Every neighbor `u` of `v ∈ typeC χ' k` in `G.induce U` belongs to
`typeC χ' k ∪ ⋃_{ℓ ≠ k} typeB χ' ℓ k`. -/
theorem mem_typeC_or_typeB_of_adj {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {k : Fin r} {v u : U} (hv : v ∈ typeC (inducedColoring χ U) k)
    (hvu : (G.induce U).Adj v u) :
    u ∈ typeC (inducedColoring χ U) k ∪
      ⋃ (ℓ : Fin r) (_ : ℓ ≠ k), typeB (inducedColoring χ U) ℓ k := by
  by_cases hcol : (inducedColoring χ U).get v u hvu = k
  · exact Or.inl (mem_typeC_of_mem_typeC_of_eq hr hm hdeg hU hgood hv hvu hcol)
  · exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨(inducedColoring χ U).get v u hvu, hcol,
        mem_typeB_of_mem_typeC_of_ne hr hm hdeg hU hgood hv hvu rfl hcol⟩)

/-- If `v₀ ∈ typeA χ' j k ℓ` for pairwise distinct `j, k, ℓ`, then two-step common-neighbor
propagation covers all of `U` by `typeA χ' j k ℓ ∪ typeA χ' k ℓ j ∪ typeA χ' ℓ j k`. -/
theorem univ_eq_typeA_union_of_nonempty {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {j k ℓ : Fin r} (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ)
    {v₀ : U} (hv₀ : v₀ ∈ typeA (inducedColoring χ U) j k ℓ) :
    (Set.univ : Set U) = typeA (inducedColoring χ U) j k ℓ ∪
      typeA (inducedColoring χ U) k ℓ j ∪ typeA (inducedColoring χ U) ℓ j k := by
  let S : Set U := typeA (inducedColoring χ U) j k ℓ ∪
    typeA (inducedColoring χ U) k ℓ j ∪ typeA (inducedColoring χ U) ℓ j k
  have hstep : ∀ {x y : U}, x ∈ S → (G.induce U).Adj x y → y ∈ S := by
    rintro x y ((hx | hx) | hx) hxy
    · exact (mem_typeA_of_adj hr hm hdeg hU hgood hjk hjℓ hkℓ hx hxy).elim
        (Or.inl ∘ Or.inr) Or.inr
    · exact (mem_typeA_of_adj hr hm hdeg hU hgood hkℓ hjk.symm hjℓ.symm hx hxy).elim
        Or.inr (Or.inl ∘ Or.inl)
    · exact (mem_typeA_of_adj hr hm hdeg hU hgood hjℓ.symm hkℓ.symm hjk hx hxy).elim
        (Or.inl ∘ Or.inl) (Or.inl ∘ Or.inr)
  ext y; simp only [Set.mem_univ, true_iff]
  obtain ⟨z, hv₀z, hyz⟩ := exists_common_neighbor_induce hr hm hdeg hU v₀ y
  exact hstep (hstep (Or.inl (Or.inl hv₀)) hv₀z) hyz.symm

/-- If `typeA χ' j k ℓ = ∅` for all pairwise distinct `j, k, ℓ`, then there exists `k : Fin r`
such that `(Set.univ : Set U) = (⋃_{ℓ ≠ k} typeB χ' ℓ k) ∪ typeC χ' k`. -/
theorem univ_eq_typeBC_union_of_forall_typeA_empty {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    (hnoA : ∀ j k ℓ : Fin r, j ≠ k → j ≠ ℓ → k ≠ ℓ →
      typeA (inducedColoring χ U) j k ℓ = ∅) :
    ∃ k : Fin r, (Set.univ : Set U) =
      (⋃ (ℓ : Fin r) (_ : ℓ ≠ k), typeB (inducedColoring χ U) ℓ k) ∪
        typeC (inducedColoring χ U) k := by
  let χ' := inducedColoring χ U
  have hU_ne := nonempty_of_compl_ncard_le hr hm hdeg hU
  let x₀ : U := ⟨hU_ne.some, hU_ne.some_mem⟩
  have hexC : ∃ (k : Fin r) (v₀ : U), v₀ ∈ typeC χ' k := by
    rcases (local_classification hr hm hdeg hU hgood x₀).1 with
      ⟨j, k, ℓ, hjk, hjℓ, hkℓ, hxA⟩ | ⟨ℓ, k, -, hxB⟩ | ⟨k, hxC⟩
    · rw [hnoA j k ℓ hjk hjℓ hkℓ] at hxA; exact hxA.elim
    · obtain ⟨v₀, hxv₀, -⟩ := exists_common_neighbor_induce hr hm hdeg hU x₀ x₀
      exact ⟨k, v₀, mem_typeC_of_mem_typeB_adj hr hm hdeg hU hgood hxB hxv₀⟩
    · exact ⟨k, x₀, hxC⟩
  obtain ⟨k, v₀, hv₀⟩ := hexC
  let S : Set U := (⋃ (ℓ : Fin r) (_ : ℓ ≠ k), typeB χ' ℓ k) ∪ typeC χ' k
  have hstep : ∀ {x y : U}, x ∈ S → (G.induce U).Adj x y → y ∈ S := by
    rintro x y (hxB | hxC) hxy
    · rcases Set.mem_iUnion₂.mp hxB with ⟨ℓ, -, hxBℓ⟩
      exact Or.inr (mem_typeC_of_mem_typeB_adj hr hm hdeg hU hgood hxBℓ hxy)
    · exact (mem_typeC_or_typeB_of_adj hr hm hdeg hU hgood hxC hxy).symm
  refine ⟨k, ?_⟩
  ext y; simp only [Set.mem_univ, true_iff]
  obtain ⟨z, hv₀z, hyz⟩ := exists_common_neighbor_induce hr hm hdeg hU v₀ y
  exact hstep (hstep (Or.inr hv₀) hv₀z) hyz.symm

private lemma minDegree_add_ncard_le_of_isIndepSet [Nonempty V] {I : Set V}
    (hI : G.IsIndepSet I) : G.minDegree + I.ncard ≤ Fintype.card V := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp only [Set.ncard_empty, add_zero]; exact G.minDegree_lt_card.le
  · have hdisj : Disjoint (G.neighborSet v) I :=
      Set.disjoint_left.mpr fun w hvw hwI ↦ hI hv hwI hvw.ne hvw
    have hdeg_v : G.minDegree ≤ (G.neighborSet v).ncard := by
      rw [G.ncard_neighborSet v]; exact G.minDegree_le_degree v
    have hunion : (G.neighborSet v ∪ I).ncard ≤ Fintype.card V :=
      (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq ncard_univ_eq_card
    rw [Set.ncard_union_eq hdisj] at hunion; omega

private lemma isIndepSet_image_typeA {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (χ : G.EdgeLabeling (Fin r))
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    {j k ℓ : Fin r} (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ) :
    G.IsIndepSet (Subtype.val '' typeA (inducedColoring χ U) j k ℓ) := by
  let χ' := inducedColoring χ U
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ _ huw
  have huw' : (G.induce U).Adj u w := huw
  obtain ⟨z, huz, hwz⟩ := exists_common_neighbor_induce hr hm hdeg hU u w
  rw [mem_typeA_iff] at hu hw
  have hcw : χ'.get u w huw' ∈ ({j, k} : Set (Fin r)) := hu.1 ▸ ⟨w, huw', rfl⟩
  have hcz : χ'.get u z huz ∈ ({j, k} : Set (Fin r)) := hu.1 ▸ ⟨z, huz, rfl⟩
  have hwz_col : χ'.get w z hwz = ℓ := hu.2.2.2
    (hcw.elim (fun h ↦ Or.inl ⟨huw', h⟩) (fun h ↦ Or.inr ⟨huw', h⟩))
    (hcz.elim (fun h ↦ Or.inl ⟨huz, h⟩) (fun h ↦ Or.inr ⟨huz, h⟩)) hwz
  rcases (hw.1 ▸ ⟨z, hwz, hwz_col⟩ : ℓ ∈ ({j, k} : Set (Fin r))) with rfl | rfl
  · exact hjℓ rfl
  · exact hkℓ rfl

/-- If `typeA χ' j k ℓ` is nonempty for pairwise distinct `j, k, ℓ : Fin r` and every Hamilton
cycle of `G` has color-bias strictly less than `m`, then `r = 3`. -/
theorem r_eq_three_of_typeA_nonempty [DecidableEq V] {r m : ℕ} [NeZero r]
    (hr : 2 ≤ r) (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {j k ℓ : Fin r} (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ)
    {v₀ : U} (hv₀ : v₀ ∈ typeA (inducedColoring χ U) j k ℓ) :
    r = 3 := by
  classical
  let χ' := inducedColoring χ U
  have h3_le : 3 ≤ r := by
    have := Fin.val_ne_of_ne hjk; have := Fin.val_ne_of_ne hjℓ; have := Fin.val_ne_of_ne hkℓ
    omega
  by_contra hne3
  have hr4 : 4 ≤ r := by omega
  have hcov := univ_eq_typeA_union_of_nonempty hr hm hdeg hU hgood hjk hjℓ hkℓ hv₀
  have hcard_ge := twelve_mul_sq_add_two_le_card hr hm hdeg
  obtain ⟨xV, -⟩ := nonempty_of_compl_ncard_le hr hm hdeg hU
  let _ : Nonempty V := ⟨xV⟩
  have hdeg₁ := minDegree_add_ncard_le_of_isIndepSet
    (isIndepSet_image_typeA hr hm χ hdeg hU hjℓ hkℓ)
  have hdeg₂ := minDegree_add_ncard_le_of_isIndepSet
    (isIndepSet_image_typeA hr hm χ hdeg hU hjk.symm hjℓ.symm)
  have hdeg₃ := minDegree_add_ncard_le_of_isIndepSet
    (isIndepSet_image_typeA hr hm χ hdeg hU hkℓ.symm hjk)
  set A₁ : Set V := Subtype.val '' typeA χ' j k ℓ
  set A₂ : Set V := Subtype.val '' typeA χ' k ℓ j
  set A₃ : Set V := Subtype.val '' typeA χ' ℓ j k
  have hU_eq : U = A₁ ∪ A₂ ∪ A₃ := by
    have himg : Subtype.val '' (Set.univ : Set U) = U := by simp
    rw [← himg, hcov, Set.image_union, Set.image_union]
  have hV_le_parts : Fintype.card V ≤ A₁.ncard + A₂.ncard + A₃.ncard + 10 * r * m := by
    calc Fintype.card V ≤ U.ncard + (Set.univ \ U).ncard := card_le_ncard_add_compl U
      _ ≤ (A₁ ∪ A₂ ∪ A₃).ncard + 10 * r * m := by rw [← hU_eq]; gcongr
      _ ≤ (A₁ ∪ A₂).ncard + A₃.ncard + 10 * r * m := by gcongr; exact Set.ncard_union_le _ _
      _ ≤ A₁.ncard + A₂.ncard + A₃.ncard + 10 * r * m := by gcongr; exact Set.ncard_union_le _ _
  have hmin2 := card_add_le_two_mul_minDegree hdeg
  have h36 : 36 * r ^ 2 * m = 3 * (12 * r ^ 2 * m) := by ring
  have h20 : 20 * r * m = 2 * (10 * r * m) := by ring
  have hcard_big : 36 * r ^ 2 * m ≤ Fintype.card V + 20 * r * m := by omega
  let T : Finset (Fin r) := {j, k, ℓ}
  have hT_card : T.card ≤ 3 := by
    calc ({j, k, ℓ} : Finset (Fin r)).card ≤ ({k, ℓ} : Finset (Fin r)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ({ℓ} : Finset (Fin r)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  obtain ⟨c, hcj, hck, hcℓ⟩ : ∃ c : Fin r, c ≠ j ∧ c ≠ k ∧ c ≠ ℓ := by
    have hnot_univ : T ≠ Finset.univ := fun heq ↦ by
      rw [heq, Finset.card_univ, Fintype.card_fin] at hT_card; omega
    obtain ⟨c, hcT⟩ : ∃ c : Fin r, c ∉ T := by
      by_contra! hall; exact hnot_univ (Finset.eq_univ_of_forall hall)
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hcT
    exact ⟨c, hcT.1, hcT.2.1, hcT.2.2⟩
  have hpos_sq : 0 < 12 * r ^ 2 * m := by positivity
  have hHam : G.IsHamiltonian := SimpleGraph.isHamiltonian_of_dirac (by omega) fun v ↦ by
    have := G.minDegree_le_degree v; omega
  obtain ⟨vH, pH, hpH⟩ := hHam (by omega)
  let H := pH.toSubgraph
  have hH : IsHamiltonCycle G H := IsHamiltonCycle.of_isHamiltonianCycle hpH
  have hsub_inc :
      H.edgeSet ∩ (χ.labelGraph c).edgeSet ⊆
        H.edgeSet ∩ {e : Sym2 V | ∃ v ∈ Set.univ \ U, v ∈ e} := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    obtain ⟨hHxy, hcol_xy⟩ := mem_edgeSet_inter_labelGraph_iff.mp he
    refine ⟨he.1, ?_⟩
    rw [Set.mem_ofPred_eq]
    by_contra! hno
    have hxU : x ∈ U := by by_contra hx; exact hno x ⟨Set.mem_univ x, hx⟩ (Sym2.mem_mk_left x y)
    have hyU : y ∈ U := by by_contra hy; exact hno y ⟨Set.mem_univ y, hy⟩ (Sym2.mem_mk_right x y)
    let x' : U := ⟨x, hxU⟩
    let y' : U := ⟨y, hyU⟩
    have hxy' : (G.induce U).Adj x' y' := hHxy.adj_sub
    have hc_mem : c ∈ incidentColors χ' x' :=
      ⟨y', hxy', (inducedColoring_get χ U x' y' hxy').trans hcol_xy⟩
    have hx'_univ : x' ∈ (Set.univ : Set U) := Set.mem_univ x'
    rw [hcov] at hx'_univ
    rcases hx'_univ with (hxA₁ | hxA₂) | hxA₃
    · rw [(mem_typeA_iff.mp hxA₁).1] at hc_mem; rcases hc_mem with rfl | rfl <;> contradiction
    · rw [(mem_typeA_iff.mp hxA₂).1] at hc_mem; rcases hc_mem with rfl | rfl <;> contradiction
    · rw [(mem_typeA_iff.mp hxA₃).1] at hc_mem; rcases hc_mem with rfl | rfl <;> contradiction
  have hcount_le : colorEdgeCount χ H c ≤ 20 * r * m := by
    rw [colorEdgeCount_def]
    calc
      (H.edgeSet ∩ (χ.labelGraph c).edgeSet).ncard ≤
          (H.edgeSet ∩ {e : Sym2 V | ∃ v ∈ Set.univ \ U, v ∈ e}).ncard :=
        Set.ncard_le_ncard hsub_inc (Set.toFinite _)
      _ ≤ 2 * (Set.univ \ U).ncard := hH.ncard_edgeSet_incident_le (Set.univ \ U)
      _ ≤ 2 * (10 * r * m) := by gcongr
      _ = 20 * r * m := by ring
  have hbias_c : |(colorEdgeCount χ H c : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| < (m : ℝ) :=
    colorBias_lt_iff.mp (hbias H hH) c
  have hcount_R : (colorEdgeCount χ H c : ℝ) ≤ 20 * (r : ℝ) * (m : ℝ) := by exact_mod_cast hcount_le
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hdiv_lt : (Fintype.card V : ℝ) / (r : ℝ) < 20 * (r : ℝ) * (m : ℝ) + (m : ℝ) := by
    linarith [(abs_lt.mp hbias_c).1]
  have hcard_lt : (Fintype.card V : ℝ) < 20 * (r : ℝ) ^ 2 * (m : ℝ) + (r : ℝ) * (m : ℝ) := by
    linarith [(div_lt_iff₀ hr_pos).mp hdiv_lt]
  have hcard_big_R :
      36 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (Fintype.card V : ℝ) + 20 * (r : ℝ) * (m : ℝ) := by
    exact_mod_cast hcard_big
  have hr4_R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
  have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]; omega

private lemma typeA_union_fin3_eq {W : Type*} {G' : SimpleGraph W}
    (χ' : G'.EdgeLabeling (Fin 3)) {j k ℓ : Fin 3}
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ) :
    typeA χ' j k ℓ ∪ typeA χ' k ℓ j ∪ typeA χ' ℓ j k =
      typeA χ' 0 1 2 ∪ typeA χ' 1 2 0 ∪ typeA χ' 2 0 1 := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    rcases fin3_cases ℓ with rfl | rfl | rfl
  all_goals
    first
    | contradiction
    | rfl
    | (ext v; simp only [Set.mem_union]; tauto)
    | (rw [typeA_comm χ' 1 0 2, typeA_comm χ' 0 2 1, typeA_comm χ' 2 1 0]
       ext v; simp only [Set.mem_union]; tauto)

/-- **Global structure for `r ≠ 3` without bad bowties.** When `2 ≤ r`, `r ≠ 3`, and every Hamilton
cycle of `G` has color-bias `< m`, any bad-bowtie-free induced subgraph `G.induce U` with
`(Set.univ \ U).ncard ≤ 10 * r * m` admits a dominant color `k : Fin r` such that
`(Set.univ : Set U) = (⋃_{ℓ ≠ k} typeB χ' ℓ k) ∪ typeC χ' k`. -/
theorem main_structure_ne_three [DecidableEq V] {r m : ℕ} [NeZero r]
    (hr : 2 ≤ r) (hr3 : r ≠ 3) (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U)) :
    ∃ k : Fin r, (Set.univ : Set U) =
      (⋃ (ℓ : Fin r) (_ : ℓ ≠ k), typeB (inducedColoring χ U) ℓ k) ∪
        typeC (inducedColoring χ U) k := by
  refine univ_eq_typeBC_union_of_forall_typeA_empty hr hm hdeg hU hgood fun j k ℓ hjk hjℓ hkℓ ↦ ?_
  rw [Set.eq_empty_iff_forall_notMem]
  exact fun _ hv₀ ↦ hr3 (r_eq_three_of_typeA_nonempty hr hm hdeg hbias hU hgood hjk hjℓ hkℓ hv₀)

/-- **Global structural dichotomy for `r = 3` without bad bowties.** For a `3`-edge-coloring `χ`
and any bad-bowtie-free induced subgraph `G.induce U` with `(Set.univ \ U).ncard ≤ 10 * 3 * m`,
either `U` decomposes as `A(0, 1, 2) ∪ A(1, 2, 0) ∪ A(2, 0, 1)` or there exists `k : Fin 3` such
that `U` decomposes as `(⋃_{ℓ ≠ k} B(ℓ, k)) ∪ C(k)`. -/
theorem main_structure_three {m : ℕ} (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin 3)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * 3 * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U)) :
    let χ' := inducedColoring χ U
    ((Set.univ : Set U) = typeA χ' 0 1 2 ∪ typeA χ' 1 2 0 ∪ typeA χ' 2 0 1) ∨
      ∃ k : Fin 3, (Set.univ : Set U) =
        (⋃ (ℓ : Fin 3) (_ : ℓ ≠ k), typeB χ' ℓ k) ∪ typeC χ' k := by
  let χ' := inducedColoring χ U
  have hr : 2 ≤ 3 := by omega
  by_cases hexA : ∃ j k ℓ : Fin 3, j ≠ k ∧ j ≠ ℓ ∧ k ≠ ℓ ∧ (typeA χ' j k ℓ).Nonempty
  · left
    obtain ⟨j, k, ℓ, hjk, hjℓ, hkℓ, v₀, hv₀⟩ := hexA
    rw [univ_eq_typeA_union_of_nonempty hr hm hdeg hU hgood hjk hjℓ hkℓ hv₀,
      typeA_union_fin3_eq χ' hjk hjℓ hkℓ]
  · right; push Not at hexA
    exact univ_eq_typeBC_union_of_forall_typeA_empty hr hm hdeg hU hgood hexA

/-- Mutual exclusivity of the two global branches of `main_structure_three`. -/
theorem not_typeA_cover_and_typeBC_cover {m : ℕ} (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin 3)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * 3 * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    (hA : (Set.univ : Set U) = typeA (inducedColoring χ U) 0 1 2 ∪
      typeA (inducedColoring χ U) 1 2 0 ∪ typeA (inducedColoring χ U) 2 0 1) {k : Fin 3}
    (hBC : (Set.univ : Set U) = (⋃ (ℓ : Fin 3) (_ : ℓ ≠ k), typeB (inducedColoring χ U) ℓ k) ∪
      typeC (inducedColoring χ U) k) : False := by
  have hr : 2 ≤ 3 := by omega
  have hU_ne := nonempty_of_compl_ncard_le hr hm hdeg hU
  let v₀ : U := ⟨hU_ne.some, hU_ne.some_mem⟩
  have hloc := local_classification hr hm hdeg hU hgood v₀
  have hP₁ : ∃ j k' ℓ : Fin 3, j ≠ k' ∧ j ≠ ℓ ∧ k' ≠ ℓ ∧
      v₀ ∈ typeA (inducedColoring χ U) j k' ℓ := by
    have hv₀ : v₀ ∈ (Set.univ : Set U) := Set.mem_univ v₀
    rw [hA] at hv₀
    rcases hv₀ with (h1 | h2) | h3
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h1⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h2⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h3⟩
  have hv₀_BC : v₀ ∈ (Set.univ : Set U) := Set.mem_univ v₀
  rw [hBC] at hv₀_BC
  rcases hv₀_BC with hB | hC
  · rcases Set.mem_iUnion₂.mp hB with ⟨ℓ, hℓk, hvB⟩; exact hloc.2.1 ⟨hP₁, ⟨ℓ, k, hℓk, hvB⟩⟩
  · exact hloc.2.2.1 ⟨hP₁, ⟨k, hC⟩⟩

/-- **Unified global dichotomy for arbitrary `r ≥ 2`.** Under `2 ≤ r`, `1 ≤ m`, the Dirac excess
bound, and cycle color-bias `< m`, every bad-bowtie-free `G.induce U` with
`(Set.univ \ U).ncard ≤ 10 * r * m` either admits a dominant color `k : Fin r` or has `r = 3` and
decomposes into `typeA` classes. -/
theorem main_structure_dichotomy [DecidableEq V] {r m : ℕ} [NeZero r]
    (hr : 2 ≤ r) (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U)) :
    (∃ k : Fin r, (Set.univ : Set U) =
      (⋃ (ℓ : Fin r) (_ : ℓ ≠ k), typeB (inducedColoring χ U) ℓ k) ∪
        typeC (inducedColoring χ U) k) ∨
      ∃ hr3 : r = 3, let χ₃ := χ.compRight (Fin.cast hr3)
        (Set.univ : Set U) = typeA (inducedColoring χ₃ U) 0 1 2 ∪
          typeA (inducedColoring χ₃ U) 1 2 0 ∪ typeA (inducedColoring χ₃ U) 2 0 1 := by
  by_cases hr3 : r = 3
  · subst hr3
    rcases main_structure_three hm hdeg hU hgood with hA | hBC
    · right; refine ⟨rfl, ?_⟩
      have hχ : χ.compRight (Fin.cast rfl) = χ := by ext; rfl
      dsimp only; rwa [hχ]
    · exact Or.inl hBC
  · exact Or.inl (main_structure_ne_three hr hr3 hm hdeg hbias hU hgood)

end GlobalDichotomy

/-! ### 4. Exported `G`-Level Core Partitions (`APart` and `BCPart`) -/

section GLevelPure

variable {V : Type*} {G : SimpleGraph V}

/-- For a `3`-edge-coloring `χ` of `G` and `U ⊆ V`, `APart χ U` maps `0 ↦ A(1, 2, 0)`,
`1 ↦ A(2, 0, 1)`, and `2 ↦ A(0, 1, 2)` inside `V`. -/
def APart (χ : G.EdgeLabeling (Fin 3)) (U : Set V) (i : Fin 3) : Set V :=
  match i with
  | ⟨0, _⟩ => Subtype.val '' typeA (inducedColoring χ U) 1 2 0
  | ⟨1, _⟩ => Subtype.val '' typeA (inducedColoring χ U) 2 0 1
  | ⟨2, _⟩ => Subtype.val '' typeA (inducedColoring χ U) 0 1 2

/-- Unfolding characterization of `APart` on all three indices. -/
theorem APart_def (χ : G.EdgeLabeling (Fin 3)) (U : Set V) :
    APart χ U 0 = Subtype.val '' typeA (inducedColoring χ U) 1 2 0 ∧
      APart χ U 1 = Subtype.val '' typeA (inducedColoring χ U) 2 0 1 ∧
      APart χ U 2 = Subtype.val '' typeA (inducedColoring χ U) 0 1 2 := ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem APart_zero (χ : G.EdgeLabeling (Fin 3)) (U : Set V) :
    APart χ U 0 = Subtype.val '' typeA (inducedColoring χ U) 1 2 0 := rfl

@[simp, grind =] theorem APart_one (χ : G.EdgeLabeling (Fin 3)) (U : Set V) :
    APart χ U 1 = Subtype.val '' typeA (inducedColoring χ U) 2 0 1 := rfl

@[simp, grind =] theorem APart_two (χ : G.EdgeLabeling (Fin 3)) (U : Set V) :
    APart χ U 2 = Subtype.val '' typeA (inducedColoring χ U) 0 1 2 := rfl

/-- For pairwise distinct `i, j, k : Fin 3`, `APart χ U i = Subtype.val '' typeA χ' j k i`. -/
theorem APart_eq_image_typeA (χ : G.EdgeLabeling (Fin 3)) (U : Set V) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    APart χ U i = Subtype.val '' typeA (inducedColoring χ U) j k i := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl
  all_goals first | contradiction | rfl | (rw [typeA_comm]; rfl)

/-- Every part `APart χ U i` is contained in `U`. -/
theorem APart_subset (χ : G.EdgeLabeling (Fin 3)) (U : Set V) (i : Fin 3) : APart χ U i ⊆ U := by
  rcases fin3_cases i with rfl | rfl | rfl <;> · rintro _ ⟨u, -, rfl⟩; exact u.2

/-- The three core sets `APart χ U 0`, `APart χ U 1`, `APart χ U 2` are pairwise disjoint. -/
theorem pairwise_disjoint_APart (χ : G.EdgeLabeling (Fin 3)) (U : Set V) :
    Pairwise (Disjoint on APart χ U) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  have hpair : ∀ {a b c d e f : Fin 3}, x ∈ Subtype.val '' typeA (inducedColoring χ U) a b c →
      x ∈ Subtype.val '' typeA (inducedColoring χ U) d e f → ({a, b} : Set (Fin 3)) = {d, e} := by
    rintro a b c d e f ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
    have hu : u₁ = u₂ := Subtype.ext heq.symm; subst hu
    exact (mem_typeA_iff.mp hu₁).1.symm.trans (mem_typeA_iff.mp hu₂).1
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · exact hij rfl
  · have h := Set.ext_iff.mp (hpair hxi hxj) 0; simp at h
  · have h := Set.ext_iff.mp (hpair hxi hxj) 0; simp at h
  · have h := Set.ext_iff.mp (hpair hxi hxj) 0; simp at h
  · exact hij rfl
  · have h := Set.ext_iff.mp (hpair hxi hxj) 1; simp at h
  · have h := Set.ext_iff.mp (hpair hxi hxj) 0; simp at h
  · have h := Set.ext_iff.mp (hpair hxi hxj) 1; simp at h
  · exact hij rfl

/-- When `U` is covered by `A(0, 1, 2) ∪ A(1, 2, 0) ∪ A(2, 0, 1)`, `⋃ i, APart χ U i = U`. -/
theorem iUnion_APart_eq {χ : G.EdgeLabeling (Fin 3)} {U : Set V}
    (hcov : (Set.univ : Set U) = typeA (inducedColoring χ U) 0 1 2 ∪
      typeA (inducedColoring χ U) 1 2 0 ∪ typeA (inducedColoring χ U) 2 0 1) :
    (⋃ i : Fin 3, APart χ U i) = U := by
  have himg : Subtype.val '' (Set.univ : Set U) = U := by simp
  conv_rhs => rw [← himg, hcov, Set.image_union, Set.image_union]
  ext x; simp only [Set.mem_iUnion, Set.mem_union]
  refine ⟨fun ⟨i, hxi⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl (Or.inr hxi)
    · exact Or.inr hxi
    · exact Or.inl (Or.inl hxi)
  · exact h.elim (fun h' ↦ h'.elim (⟨2, ·⟩) (⟨0, ·⟩)) (⟨1, ·⟩)

/-- For pairwise distinct `i, j, k : Fin 3`, every `G`-edge between `APart χ U i` and
`APart χ U j` has color `k`. -/
theorem APart_adj_color (χ : G.EdgeLabeling (Fin 3)) (U : Set V) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u w : V} (hu : u ∈ APart χ U i) (hw : w ∈ APart χ U j) (h : G.Adj u w) :
    χ.get u w h = k := by
  rw [APart_eq_image_typeA χ U hij hik hjk] at hu
  rw [APart_eq_image_typeA χ U hjk hij.symm hik.symm] at hw
  rcases hu with ⟨u', hu', rfl⟩; rcases hw with ⟨w', hw', rfl⟩
  let χ' := inducedColoring χ U
  have h' : (G.induce U).Adj u' w' := h
  have hc₁ : χ'.get u' w' h' ∈ ({j, k} : Set (Fin 3)) := (mem_typeA_iff.mp hu').1 ▸ ⟨w', h', rfl⟩
  have hc₂ : χ'.get u' w' h' ∈ ({k, i} : Set (Fin 3)) := by
    rw [χ'.get_comm]; exact (mem_typeA_iff.mp hw').1 ▸ ⟨u', h'.symm, rfl⟩
  have hget : χ'.get u' w' h' = χ.get u'.1 w'.1 h := inducedColoring_get χ U u' w' h'
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
  · exact hget.symm.trans h2
  · exact (hij (h2.symm.trans h1)).elim
  · exact hget.symm.trans h1
  · exact (hik (h2.symm.trans h1)).elim

/-- For an `r`-edge-coloring `χ` of `G`, `U ⊆ V`, and dominant color `k : Fin r`, `BCPart χ U k i`
is `Subtype.val '' typeC χ' k` when `i = k` and `Subtype.val '' typeB χ' i k` when `i ≠ k`. -/
def BCPart {r : ℕ} (χ : G.EdgeLabeling (Fin r)) (U : Set V) (k i : Fin r) : Set V :=
  if i = k then Subtype.val '' typeC (inducedColoring χ U) k
  else Subtype.val '' typeB (inducedColoring χ U) i k

/-- Unfolding characterization of `BCPart`. -/
theorem BCPart_def {r : ℕ} (χ : G.EdgeLabeling (Fin r)) (U : Set V) (k i : Fin r) :
    BCPart χ U k i = if i = k then Subtype.val '' typeC (inducedColoring χ U) k
      else Subtype.val '' typeB (inducedColoring χ U) i k := rfl

@[simp, grind =] theorem BCPart_self {r : ℕ} (χ : G.EdgeLabeling (Fin r)) (U : Set V)
    (k : Fin r) : BCPart χ U k k = Subtype.val '' typeC (inducedColoring χ U) k := by simp [BCPart]

@[simp, grind =] theorem BCPart_of_ne {r : ℕ} (χ : G.EdgeLabeling (Fin r)) (U : Set V)
    {k i : Fin r} (hi : i ≠ k) :
    BCPart χ U k i = Subtype.val '' typeB (inducedColoring χ U) i k := by simp [BCPart, hi]

/-- Every part `BCPart χ U k i` is contained in `U`. -/
theorem BCPart_subset {r : ℕ} (χ : G.EdgeLabeling (Fin r)) (U : Set V) (k i : Fin r) :
    BCPart χ U k i ⊆ U := by rw [BCPart_def]; split_ifs <;> · rintro _ ⟨u, -, rfl⟩; exact u.2

/-- When `U` is covered by `(⋃_{ℓ ≠ k} typeB χ' ℓ k) ∪ typeC χ' k`, `⋃ i, BCPart χ U k i = U`. -/
theorem iUnion_BCPart_eq {r : ℕ} {χ : G.EdgeLabeling (Fin r)} {U : Set V} {k : Fin r}
    (hcov : (Set.univ : Set U) = (⋃ (ℓ : Fin r) (_ : ℓ ≠ k), typeB (inducedColoring χ U) ℓ k) ∪
      typeC (inducedColoring χ U) k) : (⋃ i : Fin r, BCPart χ U k i) = U := by
  have himg : Subtype.val '' (Set.univ : Set U) = U := by simp
  conv_rhs => rw [← himg, hcov, Set.image_union, Set.image_iUnion₂]
  ext x; simp only [Set.mem_iUnion, Set.mem_union]
  refine ⟨fun ⟨i, hxi⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hik : i = k
    · subst hik; rw [BCPart_self] at hxi; exact Or.inr hxi
    · rw [BCPart_of_ne χ U hik] at hxi; exact Or.inl ⟨i, hik, hxi⟩
  · exact h.elim (fun ⟨i, hik, hxi⟩ ↦ ⟨i, (BCPart_of_ne χ U hik).symm ▸ hxi⟩)
      (fun hxk ↦ ⟨k, (BCPart_self χ U k).symm ▸ hxk⟩)

/-- For `ℓ ≠ k`, every `G`-edge joining `u ∈ BCPart χ U k ℓ` to `w ∈ U` has color `ℓ`. -/
theorem BCPart_ne_adj_mem_color {r : ℕ} (χ : G.EdgeLabeling (Fin r)) (U : Set V)
    {k ℓ : Fin r} (hℓk : ℓ ≠ k) {u w : V} (hu : u ∈ BCPart χ U k ℓ) (hw : w ∈ U)
    (h : G.Adj u w) : χ.get u w h = ℓ := by
  rw [BCPart_of_ne χ U hℓk] at hu; rcases hu with ⟨u', huB, rfl⟩
  have h' : (G.induce U).Adj u' ⟨w, hw⟩ := h
  have hc_mem : (inducedColoring χ U).get u' ⟨w, hw⟩ h' ∈ ({ℓ} : Set (Fin r)) :=
    (mem_typeB_iff.mp huB).1 ▸ ⟨⟨w, hw⟩, h', rfl⟩
  simpa [inducedColoring_get] using Set.mem_singleton_iff.mp hc_mem

/-- For `ℓ ≠ k`, every `G`-edge between `BCPart χ U k ℓ` and `BCPart χ U k k` has color `ℓ`. -/
theorem BCPart_ne_adj_self_color {r : ℕ} (χ : G.EdgeLabeling (Fin r)) (U : Set V)
    {k ℓ : Fin r} (hℓk : ℓ ≠ k) {u w : V} (hu : u ∈ BCPart χ U k ℓ)
    (hw : w ∈ BCPart χ U k k) (h : G.Adj u w) : χ.get u w h = ℓ :=
  BCPart_ne_adj_mem_color χ U hℓk hu (BCPart_subset χ U k k hw) h

end GLevelPure

section GLevelDegree

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each core part `APart χ U i` is an independent set in `G`. -/
theorem isIndepSet_APart {m : ℕ} (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin 3)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * 3 * m) (i : Fin 3) :
    G.IsIndepSet (APart χ U i) := by
  have hr : 2 ≤ 3 := by omega
  rcases fin3_cases i with rfl | rfl | rfl <;>
    exact isIndepSet_image_typeA hr hm χ hdeg hU (by decide) (by decide)

/-- In the tripartite `A`-case, every `G`-edge with both endpoints in `U` joins distinct parts
`APart χ U i` and `APart χ U j` and has color equal to the unique third element of `Fin 3`. -/
theorem APart_mem_and_color_of_adj {m : ℕ} (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin 3)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * 3 * m)
    (hcov : (Set.univ : Set U) = typeA (inducedColoring χ U) 0 1 2 ∪
      typeA (inducedColoring χ U) 1 2 0 ∪ typeA (inducedColoring χ U) 2 0 1)
    {u w : V} (huU : u ∈ U) (hwU : w ∈ U) (h : G.Adj u w) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      u ∈ APart χ U i ∧ w ∈ APart χ U j ∧ χ.get u w h = k := by
  have hunion := iUnion_APart_eq hcov
  obtain ⟨i, hui⟩ := Set.mem_iUnion.mp (hunion.symm ▸ huU)
  obtain ⟨j, hwj⟩ := Set.mem_iUnion.mp (hunion.symm ▸ hwU)
  have hij : i ≠ j := fun heq ↦ isIndepSet_APart hm hdeg hU i hui (heq ▸ hwj) h.ne h
  have hij_val := Fin.val_ne_of_ne hij
  let k : Fin 3 := ⟨3 - i.val - j.val, by omega⟩
  have hik : i ≠ k := fun heq ↦ by have := congrArg Fin.val heq; dsimp [k] at this; omega
  have hjk : j ≠ k := fun heq ↦ by have := congrArg Fin.val heq; dsimp [k] at this; omega
  exact ⟨i, j, k, hij, hik, hjk, hui, hwj, APart_adj_color χ U hij hik hjk hui hwj h⟩

/-- Exact characterization of `k`-colored `G`-edges inside `U` in the tripartite `A`-case. -/
theorem APart_adj_color_eq_iff {m : ℕ} (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin 3)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * 3 * m)
    (hcov : (Set.univ : Set U) = typeA (inducedColoring χ U) 0 1 2 ∪
      typeA (inducedColoring χ U) 1 2 0 ∪ typeA (inducedColoring χ U) 2 0 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u w : V} (huU : u ∈ U) (hwU : w ∈ U) (h : G.Adj u w) :
    χ.get u w h = k ↔
      (u ∈ APart χ U i ∧ w ∈ APart χ U j) ∨ (u ∈ APart χ U j ∧ w ∈ APart χ U i) := by
  constructor
  · intro hcol
    obtain ⟨a, b, c, hab, hac, hbc, hua, hwb, hc_eq⟩ :=
      APart_mem_and_color_of_adj hm hdeg hU hcov huU hwU h
    have hck : c = k := hc_eq.symm.trans hcol; subst hck
    have hab_ij : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
      simp only [Fin.ext_iff]
      have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
      have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne hbc
      omega
    exact hab_ij.elim (fun ⟨ha, hb⟩ ↦ Or.inl ⟨ha ▸ hua, hb ▸ hwb⟩)
      (fun ⟨ha, hb⟩ ↦ Or.inr ⟨ha ▸ hua, hb ▸ hwb⟩)
  · rintro (⟨hui, hwj⟩ | ⟨huj, hwi⟩)
    · exact APart_adj_color χ U hij hik hjk hui hwj h
    · exact APart_adj_color χ U hij.symm hjk hik huj hwi h

/-- Under the minimum-degree and deleted-set bounds, the core family `BCPart χ U k` is pairwise
disjoint. -/
theorem pairwise_disjoint_BCPart {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m) (k : Fin r) :
    Pairwise (Disjoint on BCPart χ U k) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rw [BCPart_def] at hxi hxj
  split_ifs at hxi with hik <;> split_ifs at hxj with hjk
  · exact hij (hik.trans hjk.symm)
  · rcases hxi with ⟨v₁, hvC, rfl⟩; rcases hxj with ⟨v₂, hvB, heq⟩
    have hv : v₁ = v₂ := Subtype.ext heq.symm; subst hv
    obtain ⟨u₀, w₀, hvu₀, hvw₀, huw₀⟩ := exists_triangle_induce hr hm hdeg hU v₁
    exact not_mem_typeB_and_typeC hjk hvu₀ hvw₀ huw₀ hvB hvC
  · rcases hxi with ⟨v₁, hvB, rfl⟩; rcases hxj with ⟨v₂, hvC, heq⟩
    have hv : v₁ = v₂ := Subtype.ext heq.symm; subst hv
    obtain ⟨u₀, w₀, hvu₀, hvw₀, huw₀⟩ := exists_triangle_induce hr hm hdeg hU v₁
    exact not_mem_typeB_and_typeC hik hvu₀ hvw₀ huw₀ hvB hvC
  · rcases hxi with ⟨v₁, hvB₁, rfl⟩; rcases hxj with ⟨v₂, hvB₂, heq⟩
    have hv : v₁ = v₂ := Subtype.ext heq.symm; subst hv
    exact hij (Set.singleton_eq_singleton_iff.mp
      ((mem_typeB_iff.mp hvB₁).1.symm.trans (mem_typeB_iff.mp hvB₂).1))

/-- Every `G`-edge with both endpoints in `BCPart χ U k k` (`C(k)`) has color `k`. -/
theorem BCPart_self_adj_color {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {k : Fin r} {u w : V} (hu : u ∈ BCPart χ U k k) (hw : w ∈ BCPart χ U k k) (h : G.Adj u w) :
    χ.get u w h = k := by
  rw [BCPart_self] at hu hw
  rcases hu with ⟨u', huC, rfl⟩; rcases hw with ⟨w', hwC, rfl⟩
  have h' : (G.induce U).Adj u' w' := h
  by_contra hne
  have hne' : (inducedColoring χ U).get u' w' h' ≠ k := by simpa [inducedColoring_get] using hne
  have hwB := mem_typeB_of_mem_typeC_of_ne hr hm hdeg hU hgood huC h' rfl hne'
  obtain ⟨u₀, w₀, hwu₀, hww₀, huw₀⟩ := exists_triangle_induce hr hm hdeg hU w'
  exact not_mem_typeB_and_typeC hne' hwu₀ hww₀ huw₀ hwB hwC

/-- The union `⋃_{ℓ ≠ k} BCPart χ U k ℓ` (`⋃_{ℓ ≠ k} B(ℓ, k)`) is an independent set in `G`. -/
theorem isIndepSet_iUnion_BCPart_ne {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m) (k : Fin r) :
    G.IsIndepSet (⋃ (ℓ : Fin r) (_ : ℓ ≠ k), BCPart χ U k ℓ) := by
  intro u hu w hw _ huw
  rcases Set.mem_iUnion₂.mp hu with ⟨ℓ₁, hℓ₁, hu₁⟩
  rcases Set.mem_iUnion₂.mp hw with ⟨ℓ₂, hℓ₂, hw₂⟩
  rw [BCPart_of_ne χ U hℓ₁] at hu₁; rw [BCPart_of_ne χ U hℓ₂] at hw₂
  rcases hu₁ with ⟨u', huB₁, rfl⟩; rcases hw₂ with ⟨w', hwB₂, rfl⟩
  let χ' := inducedColoring χ U
  have huw' : (G.induce U).Adj u' w' := huw
  obtain ⟨z, huz, hwz⟩ := exists_common_neighbor_induce hr hm hdeg hU u' w'
  rw [mem_typeB_iff] at huB₁ hwB₂
  have hcw : χ'.get u' w' huw' = ℓ₁ := Set.mem_singleton_iff.mp (huB₁.1 ▸ ⟨w', huw', rfl⟩)
  have hcz : χ'.get u' z huz = ℓ₁ := Set.mem_singleton_iff.mp (huB₁.1 ▸ ⟨z, huz, rfl⟩)
  have hwz_col : χ'.get w' z hwz = k := huB₁.2 ⟨huw', hcw⟩ ⟨huz, hcz⟩ hwz
  exact hℓ₂ (Set.mem_singleton_iff.mp (hwB₂.1 ▸ ⟨z, hwz, hwz_col⟩)).symm

/-- Exact characterization of `ℓ`-colored `G`-edges (`ℓ ≠ k`) inside `U` in the dominant-color
`B/C`-case: an edge `u ~ w` in `U` has color `ℓ` if and only if one endpoint lies in
`BCPart χ U k ℓ` and the other lies in `BCPart χ U k k`. -/
theorem BCPart_adj_color_eq_iff {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U))
    {k ℓ : Fin r} (hℓk : ℓ ≠ k)
    (hcov : (Set.univ : Set U) =
      (⋃ (i : Fin r) (_ : i ≠ k), typeB (inducedColoring χ U) i k) ∪
        typeC (inducedColoring χ U) k)
    {u w : V} (huU : u ∈ U) (hwU : w ∈ U) (h : G.Adj u w) :
    χ.get u w h = ℓ ↔
      (u ∈ BCPart χ U k ℓ ∧ w ∈ BCPart χ U k k) ∨
        (u ∈ BCPart χ U k k ∧ w ∈ BCPart χ U k ℓ) := by
  constructor
  · intro hcol
    have hunion := iUnion_BCPart_eq hcov
    obtain ⟨i, hui⟩ := Set.mem_iUnion.mp (hunion.symm ▸ huU)
    obtain ⟨j, hwj⟩ := Set.mem_iUnion.mp (hunion.symm ▸ hwU)
    by_cases hik : i = k
    · subst hik
      by_cases hjk : j = i
      · subst hjk
        exact (hℓk (hcol.symm.trans (BCPart_self_adj_color hr hm hdeg hU hgood hui hwj h))).elim
      · have hcol_j : χ.get w u h.symm = j := BCPart_ne_adj_self_color χ U hjk hwj hui h.symm
        have hjℓ : j = ℓ := by rw [χ.get_comm] at hcol_j; exact hcol_j.symm.trans hcol
        subst hjℓ; exact Or.inr ⟨hui, hwj⟩
    · by_cases hjk : j = k
      · subst hjk
        have hiℓ : i = ℓ := (BCPart_ne_adj_self_color χ U hik hui hwj h).symm.trans hcol
        subst hiℓ; exact Or.inl ⟨hui, hwj⟩
      · exact (isIndepSet_iUnion_BCPart_ne hr hm hdeg hU k
          (Set.mem_iUnion₂.mpr ⟨i, hik, hui⟩) (Set.mem_iUnion₂.mpr ⟨j, hjk, hwj⟩) h.ne h).elim
  · rintro (⟨huℓ, hwk⟩ | ⟨huk, hwℓ⟩)
    · exact BCPart_ne_adj_self_color χ U hℓk huℓ hwk h
    · rw [χ.get_comm]; exact BCPart_ne_adj_self_color χ U hℓk hwℓ huk h.symm

end GLevelDegree

end Papers.arxiv_2507_17739
