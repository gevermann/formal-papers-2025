module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqing Liu, Tian Xie, Qin Zhao, "Planar
   Turán number of quasi-double stars", arXiv:2507.11860, https://arxiv.org/abs/2507.11860v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Real.Basic

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Definitions and Graph-Counting Infrastructure for Quasi-Double Stars

Defines the quasi-double star $W_{h,k}$, neighborhood partitions $S[xy]$, $S_{xy}$, $S_x$, $S_y$,
second neighborhoods $N_2(x)$, cross-edge sets $E[S, T]$, $p$-$q$ edges/paths/stars, component
edge decompositions, and the piecewise linear edge bound $f(n)$ for `arxiv:2507.11860`.

## Main declarations

* `quasiDoubleStar`, `QuasiDoubleStarVertex`, `quasiDoubleStar_not_free_of_parts`,
  `connected_quasiDoubleStar`, `degree_qdsV3`.
* `betweenEdgeFinset`, `card_betweenEdgeFinset_le_sum_card_inter`,
  `ncard_edgeSet_eq_induce_add_compl_of_closed`.
* `edgeNeighUnion`, `commonNeigh`, `leftPrivateNeigh`, `rightPrivateNeigh`.
* `secondNeighFinset`, `IsPQEdge`, `IsPQLPath`, `IsPQStar`, `targetEdgeBound`.

## Source correspondence

* `quasi-DS-submit.tex` Section 1 (definitions of $W_{h,k}$,
  $N_2(v)$, $p$-$q$ edge, $p$-$l$-$q$-path, $p$-$q$ star) and Section 3 (`S[xy]`, `S_{xy}`,
  `S_x`, `S_y`, `f(n)`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_11860

open SimpleGraph Finset

section QuasiDoubleStar

/-- Vertex type of the quasi-double star $W_{h,k}$: the three spine vertices `inl 0`, `inl 1`,
`inl 2` (`v₁`, `v₂`, `v₃`), together with `h` leaves at `v₁` and `k` leaves at `v₃`. -/
abbrev QuasiDoubleStarVertex (h k : ℕ) := Fin 3 ⊕ Fin h ⊕ Fin k

/-- Spine vertex `v₁` of $W_{h,k}$. -/
@[expose]
def qdsV1 (h k : ℕ) : QuasiDoubleStarVertex h k := Sum.inl 0

/-- Spine middle vertex `v₂` of $W_{h,k}$. -/
@[expose]
def qdsV2 (h k : ℕ) : QuasiDoubleStarVertex h k := Sum.inl 1

/-- Spine vertex `v₃` of $W_{h,k}$. -/
@[expose]
def qdsV3 (h k : ℕ) : QuasiDoubleStarVertex h k := Sum.inl 2

/-- The `i`-th leaf attached to `v₁` in $W_{h,k}$. -/
@[expose]
def qdsLeft {h k : ℕ} (i : Fin h) : QuasiDoubleStarVertex h k := Sum.inr (Sum.inl i)

/-- The `j`-th leaf attached to `v₃` in $W_{h,k}$. -/
@[expose]
def qdsRight {h k : ℕ} (j : Fin k) : QuasiDoubleStarVertex h k := Sum.inr (Sum.inr j)

/-- Adjacency predicate of the quasi-double star $W_{h,k}$. -/
@[expose]
def quasiDoubleStarAdj (h k : ℕ) (u v : QuasiDoubleStarVertex h k) : Prop :=
  (u = qdsV1 h k ∧ v = qdsV2 h k) ∨ (u = qdsV2 h k ∧ v = qdsV1 h k) ∨
  (u = qdsV2 h k ∧ v = qdsV3 h k) ∨ (u = qdsV3 h k ∧ v = qdsV2 h k) ∨
  (u = qdsV1 h k ∧ ∃ i, v = qdsLeft i) ∨ ((∃ i, u = qdsLeft i) ∧ v = qdsV1 h k) ∨
  (u = qdsV3 h k ∧ ∃ j, v = qdsRight j) ∨ ((∃ j, u = qdsRight j) ∧ v = qdsV3 h k)

instance instDecidableRelQuasiDoubleStarAdj (h k : ℕ) :
    DecidableRel (quasiDoubleStarAdj h k) := fun u v ↦ by
  let b : Bool := match u, v with
    | .inl 0, .inl 1 | .inl 1, .inl 0 | .inl 1, .inl 2 | .inl 2, .inl 1
    | .inl 0, .inr (.inl _) | .inr (.inl _), .inl 0
    | .inl 2, .inr (.inr _) | .inr (.inr _), .inl 2 => true
    | _, _ => false
  refine decidable_of_iff (b = true) ?_
  rcases u with a | i | j <;> rcases v with c | i' | j'
  · fin_cases a <;> fin_cases c <;>
      simp [b, quasiDoubleStarAdj, qdsV1, qdsV2, qdsV3, qdsLeft, qdsRight]
  · fin_cases a <;> simp [b, quasiDoubleStarAdj, qdsV1, qdsV2, qdsV3, qdsLeft, qdsRight]
  · fin_cases a <;> simp [b, quasiDoubleStarAdj, qdsV1, qdsV2, qdsV3, qdsLeft, qdsRight]
  · fin_cases c <;> simp [b, quasiDoubleStarAdj, qdsV1, qdsV2, qdsV3, qdsLeft, qdsRight]
  · simp [b, quasiDoubleStarAdj, qdsV1, qdsV2, qdsV3, qdsLeft, qdsRight]
  · simp [b, quasiDoubleStarAdj, qdsV1, qdsV2, qdsV3, qdsLeft, qdsRight]
  · fin_cases c <;> simp [b, quasiDoubleStarAdj, qdsV1, qdsV2, qdsV3, qdsLeft, qdsRight]
  · simp [b, quasiDoubleStarAdj, qdsV1, qdsV2, qdsV3, qdsLeft, qdsRight]
  · simp [b, quasiDoubleStarAdj, qdsV1, qdsV2, qdsV3, qdsLeft, qdsRight]

/-- The quasi-double star $W_{h,k} = P_3(h, 0, k)$ obtained from a path $v_1 v_2 v_3$ by
attaching `h` leaves to $v_1$ and `k` leaves to $v_3$. -/
@[expose]
def quasiDoubleStar (h k : ℕ) : SimpleGraph (QuasiDoubleStarVertex h k) where
  Adj := quasiDoubleStarAdj h k
  symm := ⟨fun _ _ huv ↦ by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, i, rfl⟩ | ⟨⟨i, rfl⟩, rfl⟩ | ⟨rfl, j, rfl⟩ | ⟨⟨j, rfl⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, rfl⟩, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, i, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨j, rfl⟩, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j, rfl⟩))))))⟩
  loopless := ⟨fun _ hu ↦ by
    rcases hu with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ |
      ⟨rfl, i, h1⟩ | ⟨⟨i, rfl⟩, h1⟩ | ⟨rfl, j, h1⟩ | ⟨⟨j, rfl⟩, h1⟩ <;>
      cases h1⟩

instance instDecidableRelQuasiDoubleStar (h k : ℕ) :
    DecidableRel (quasiDoubleStar h k).Adj :=
  instDecidableRelQuasiDoubleStarAdj h k

lemma quasiDoubleStar_adj_iff (h k : ℕ) {u v : QuasiDoubleStarVertex h k} :
    (quasiDoubleStar h k).Adj u v ↔
      (u = qdsV1 h k ∧ v = qdsV2 h k) ∨ (u = qdsV2 h k ∧ v = qdsV1 h k) ∨
      (u = qdsV2 h k ∧ v = qdsV3 h k) ∨ (u = qdsV3 h k ∧ v = qdsV2 h k) ∨
      (u = qdsV1 h k ∧ ∃ i, v = qdsLeft i) ∨ ((∃ i, u = qdsLeft i) ∧ v = qdsV1 h k) ∨
      (u = qdsV3 h k ∧ ∃ j, v = qdsRight j) ∨ ((∃ j, u = qdsRight j) ∧ v = qdsV3 h k) :=
  Iff.rfl

@[simp]
lemma quasiDoubleStar_adj_v1_v2 (h k : ℕ) :
    (quasiDoubleStar h k).Adj (qdsV1 h k) (qdsV2 h k) := Or.inl ⟨rfl, rfl⟩

@[simp]
lemma quasiDoubleStar_adj_v2_v3 (h k : ℕ) :
    (quasiDoubleStar h k).Adj (qdsV2 h k) (qdsV3 h k) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

@[simp]
lemma quasiDoubleStar_adj_v1_left {h k : ℕ} (i : Fin h) :
    (quasiDoubleStar h k).Adj (qdsV1 h k) (qdsLeft i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, i, rfl⟩))))

@[simp]
lemma quasiDoubleStar_adj_v3_right {h k : ℕ} (j : Fin k) :
    (quasiDoubleStar h k).Adj (qdsV3 h k) (qdsRight j) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j, rfl⟩))))))

/-- Total vertex count `|V(W_{h,k})| = h + k + 3`. -/
lemma card_quasiDoubleStarVertex (h k : ℕ) :
    Fintype.card (QuasiDoubleStarVertex h k) = h + k + 3 := by
  simp only [QuasiDoubleStarVertex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- `Nat.card` vertex count `|V(W_{h,k})| = h + k + 3`. -/
lemma natCard_quasiDoubleStarVertex (h k : ℕ) :
    Nat.card (QuasiDoubleStarVertex h k) = h + k + 3 := by
  rw [Nat.card_eq_fintype_card, card_quasiDoubleStarVertex]

/-- The quasi-double star $W_{h,k}$ is connected. -/
lemma connected_quasiDoubleStar (h k : ℕ) : (quasiDoubleStar h k).Connected := by
  refine Connected.mk ?_
  intro u v
  have reach_v2 : ∀ x : QuasiDoubleStarVertex h k,
      (quasiDoubleStar h k).Reachable x (qdsV2 h k) := by
    rintro (a | i | j)
    · fin_cases a
      · exact (quasiDoubleStar_adj_v1_v2 h k).reachable
      · exact Reachable.refl _
      · exact (quasiDoubleStar_adj_v2_v3 h k).symm.reachable
    · exact (quasiDoubleStar_adj_v1_left i).symm.reachable.trans
        (quasiDoubleStar_adj_v1_v2 h k).reachable
    · exact (quasiDoubleStar_adj_v3_right j).symm.reachable.trans
        (quasiDoubleStar_adj_v2_v3 h k).symm.reachable
  exact (reach_v2 u).trans (reach_v2 v).symm

/-- In $W_{h,k}$, the left center $v_1$ has degree `h + 1`. -/
lemma degree_qdsV1 (h k : ℕ) :
    (quasiDoubleStar h k).degree (qdsV1 h k) = h + 1 := by
  have hmem : (quasiDoubleStar h k).neighborFinset (qdsV1 h k) =
      insert (qdsV2 h k) (Finset.univ.map ⟨qdsLeft, fun i j hij ↦ by
        simp only [qdsLeft, Sum.inr.injEq, Sum.inl.injEq] at hij
        exact hij⟩) := by
    ext x
    simp only [mem_neighborFinset, mem_insert, mem_map, mem_univ, true_and]
    constructor
    · intro hx
      rw [quasiDoubleStar_adj_iff] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, i, rfl⟩ |
        ⟨⟨i, h0⟩, _⟩ | ⟨h0, _⟩ | ⟨⟨j, h0⟩, _⟩
      · exact Or.inl rfl
      · cases h0
      · cases h0
      · cases h0
      · exact Or.inr ⟨i, rfl⟩
      · cases h0
      · cases h0
      · cases h0
    · rintro (rfl | ⟨i, rfl⟩)
      · exact quasiDoubleStar_adj_v1_v2 h k
      · exact quasiDoubleStar_adj_v1_left i
  rw [← card_neighborFinset_eq_degree, hmem, card_insert_of_notMem, card_map, card_fin,
    Nat.add_comm]
  simp only [mem_map, mem_univ, true_and, not_exists]
  intro i hi
  cases hi

/-- In $W_{h,k}$, the right center $v_3$ has degree `k + 1`. -/
lemma degree_qdsV3 (h k : ℕ) :
    (quasiDoubleStar h k).degree (qdsV3 h k) = k + 1 := by
  have hmem : (quasiDoubleStar h k).neighborFinset (qdsV3 h k) =
      insert (qdsV2 h k) (Finset.univ.map ⟨qdsRight, fun i j hij ↦ by
        simp only [qdsRight, Sum.inr.injEq] at hij
        exact hij⟩) := by
    ext x
    simp only [mem_neighborFinset, mem_insert, mem_map, mem_univ, true_and]
    constructor
    · intro hx
      rw [quasiDoubleStar_adj_iff] at hx
      rcases hx with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ |
        ⟨⟨i, h0⟩, _⟩ | ⟨_, j, rfl⟩ | ⟨⟨j, h0⟩, _⟩
      · cases h0
      · cases h0
      · cases h0
      · exact Or.inl rfl
      · cases h0
      · cases h0
      · exact Or.inr ⟨j, rfl⟩
      · cases h0
    · rintro (rfl | ⟨j, rfl⟩)
      · exact (quasiDoubleStar_adj_v2_v3 h k).symm
      · exact quasiDoubleStar_adj_v3_right j
  rw [← card_neighborFinset_eq_degree, hmem, card_insert_of_notMem, card_map, card_fin,
    Nat.add_comm]
  simp only [mem_map, mem_univ, true_and, not_exists]
  intro j hj
  cases hj

/-- Constructive contradiction criterion for `W_{h,k}`-freeness: if `G` contains a path
`v₁ - v₂ - v₃` together with `L ⊆ N(v₁)` of size at least `h` and `R ⊆ N(v₃)` of size at least
`k` disjoint from each other and from `{v₁, v₂, v₃}`, then `W_{h,k}` embeds in `G` as a
subgraph copy. -/
lemma quasiDoubleStar_not_free_of_parts {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    {v₁ v₂ v₃ : V} (hv12 : G.Adj v₁ v₂) (hv23 : G.Adj v₂ v₃) (hv13 : v₁ ≠ v₃)
    {L R : Finset V} (hL : L ⊆ G.neighborFinset v₁) (hR : R ⊆ G.neighborFinset v₃)
    (hL_card : h ≤ L.card) (hR_card : k ≤ R.card)
    (hv2L : v₂ ∉ L) (hv3L : v₃ ∉ L) (hv1R : v₁ ∉ R) (hv2R : v₂ ∉ R)
    (hLR : Disjoint L R) :
    ¬ (quasiDoubleStar h k).Free G := by
  classical
  obtain ⟨L', hL'sub, hL'card⟩ := Finset.exists_subset_card_eq hL_card
  obtain ⟨R', hR'sub, hR'card⟩ := Finset.exists_subset_card_eq hR_card
  let eL : Fin h ≃ L' := (Fintype.equivFinOfCardEq (by simpa using hL'card)).symm
  let eR : Fin k ≃ R' := (Fintype.equivFinOfCardEq (by simpa using hR'card)).symm
  have hv1L : v₁ ∉ L := fun hmem ↦
    (G.loopless.irrefl v₁) ((mem_neighborFinset G v₁ v₁).mp (hL hmem))
  have hv3R : v₃ ∉ R := fun hmem ↦
    (G.loopless.irrefl v₃) ((mem_neighborFinset G v₃ v₃).mp (hR hmem))
  let fFun : QuasiDoubleStarVertex h k → V
    | .inl 0 => v₁
    | .inl 1 => v₂
    | .inl 2 => v₃
    | .inr (.inl i) => (eL i).1
    | .inr (.inr j) => (eR j).1
  have hf_inj : Function.Injective fFun := by
    intro x y hxy
    rcases x with a | i | j <;> rcases y with b | i' | j'
    · fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hxy hv12.ne
      · exact absurd hxy hv13
      · exact absurd hxy.symm hv12.ne
      · rfl
      · exact absurd hxy hv23.ne
      · exact absurd hxy.symm hv13
      · exact absurd hxy.symm hv23.ne
      · rfl
    · have hi' : (eL i').1 ∈ L := hL'sub (eL i').2
      fin_cases a <;> dsimp [fFun] at hxy
      · exact absurd (hxy ▸ hi') hv1L
      · exact absurd (hxy ▸ hi') hv2L
      · exact absurd (hxy ▸ hi') hv3L
    · have hj' : (eR j').1 ∈ R := hR'sub (eR j').2
      fin_cases a <;> dsimp [fFun] at hxy
      · exact absurd (hxy ▸ hj') hv1R
      · exact absurd (hxy ▸ hj') hv2R
      · exact absurd (hxy ▸ hj') hv3R
    · have hi : (eL i).1 ∈ L := hL'sub (eL i).2
      fin_cases b <;> dsimp [fFun] at hxy
      · exact absurd (hxy.symm ▸ hi) hv1L
      · exact absurd (hxy.symm ▸ hi) hv2L
      · exact absurd (hxy.symm ▸ hi) hv3L
    · dsimp [fFun] at hxy
      exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (eL.injective (Subtype.ext hxy))
    · have hi : (eL i).1 ∈ L := hL'sub (eL i).2
      have hj' : (eR j').1 ∈ R := hR'sub (eR j').2
      have hsame : (eL i).1 = (eR j').1 := hxy
      exact absurd (hsame ▸ hi) (Finset.disjoint_right.mp hLR hj')
    · have hj : (eR j).1 ∈ R := hR'sub (eR j).2
      fin_cases b <;> dsimp [fFun] at hxy
      · exact absurd (hxy.symm ▸ hj) hv1R
      · exact absurd (hxy.symm ▸ hj) hv2R
      · exact absurd (hxy.symm ▸ hj) hv3R
    · have hj : (eR j).1 ∈ R := hR'sub (eR j).2
      have hi' : (eL i').1 ∈ L := hL'sub (eL i').2
      have hsame : (eR j).1 = (eL i').1 := hxy
      exact absurd (hsame ▸ hj) (Finset.disjoint_left.mp hLR hi')
    · dsimp [fFun] at hxy
      exact congrArg (fun z ↦ Sum.inr (Sum.inr z)) (eR.injective (Subtype.ext hxy))
  have hf_map : ∀ {u v : QuasiDoubleStarVertex h k},
      (quasiDoubleStar h k).Adj u v → G.Adj (fFun u) (fFun v) := by
    intro u v huv
    rw [quasiDoubleStar_adj_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, i, rfl⟩ | ⟨⟨i, rfl⟩, rfl⟩ | ⟨rfl, j, rfl⟩ | ⟨⟨j, rfl⟩, rfl⟩
    · exact hv12
    · exact hv12.symm
    · exact hv23
    · exact hv23.symm
    · exact (mem_neighborFinset G v₁ _).mp (hL (hL'sub (eL i).2))
    · exact ((mem_neighborFinset G v₁ _).mp (hL (hL'sub (eL i).2))).symm
    · exact (mem_neighborFinset G v₃ _).mp (hR (hR'sub (eR j).2))
    · exact ((mem_neighborFinset G v₃ _).mp (hR (hR'sub (eR j).2))).symm
  intro hfree
  exact hfree ⟨⟨⟨fFun, hf_map⟩, hf_inj⟩⟩

end QuasiDoubleStar

section EdgeAndComponentAPI

variable {V : Type*}

/-- The finset of edges of `G` with one endpoint in `S` and the other in `T`. -/
@[expose]
def betweenEdgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∈ T, e = s(u, v)

@[simp]
lemma mem_betweenEdgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} {e : Sym2 V} :
    e ∈ betweenEdgeFinset G S T ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ S, ∃ v ∈ T, e = s(u, v) :=
  Finset.mem_filter

lemma betweenEdgeFinset_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    betweenEdgeFinset G S T = betweenEdgeFinset G T S := by
  ext e
  simp only [mem_betweenEdgeFinset]
  constructor <;> rintro ⟨he, u, hu, v, hv, rfl⟩ <;> exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩

lemma betweenEdgeFinset_mono [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₁ S₂ T₁ T₂ : Finset V} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    betweenEdgeFinset G S₁ T₁ ⊆ betweenEdgeFinset G S₂ T₂ := by
  intro e he
  obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
  exact (mem_betweenEdgeFinset G).mpr ⟨heG, u, hS hu, v, hT hv, rfl⟩

lemma betweenEdgeFinset_union_left [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S₁ S₂ T : Finset V) :
    betweenEdgeFinset G (S₁ ∪ S₂) T =
      betweenEdgeFinset G S₁ T ∪ betweenEdgeFinset G S₂ T := by
  ext e
  simp only [mem_betweenEdgeFinset, mem_union]
  constructor
  · rintro ⟨he, u, hu | hu, v, hv, rfl⟩
    · exact Or.inl ⟨he, u, hu, v, hv, rfl⟩
    · exact Or.inr ⟨he, u, hu, v, hv, rfl⟩
  · rintro (⟨he, u, hu, v, hv, rfl⟩ | ⟨he, u, hu, v, hv, rfl⟩)
    · exact ⟨he, u, Or.inl hu, v, hv, rfl⟩
    · exact ⟨he, u, Or.inr hu, v, hv, rfl⟩

lemma betweenEdgeFinset_union_right [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T₁ T₂ : Finset V) :
    betweenEdgeFinset G S (T₁ ∪ T₂) =
      betweenEdgeFinset G S T₁ ∪ betweenEdgeFinset G S T₂ := by
  rw [betweenEdgeFinset_comm, betweenEdgeFinset_union_left,
    betweenEdgeFinset_comm G T₁ S, betweenEdgeFinset_comm G T₂ S]

lemma card_betweenEdgeFinset_le_sum_card_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (betweenEdgeFinset G S T).card ≤ ∑ u ∈ S, (G.neighborFinset u ∩ T).card := by
  have hsub : betweenEdgeFinset G S T ⊆
      S.biUnion fun u ↦ (G.neighborFinset u ∩ T).map
        ⟨fun v ↦ s(u, v), fun a b hab ↦ by
          rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩ := by
    intro e he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
    rw [mem_edgeFinset, mem_edgeSet] at heG
    refine Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_map.mpr ⟨v, ?_, rfl⟩⟩
    exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v).mpr heG, hv⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [Finset.card_map]

lemma card_betweenEdgeFinset_univ_right_le_sum_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (betweenEdgeFinset G S Finset.univ).card ≤ ∑ u ∈ S, G.degree u := by
  refine (card_betweenEdgeFinset_le_sum_card_inter G S Finset.univ).trans ?_
  refine Finset.sum_le_sum fun u _ ↦ ?_
  simp [card_neighborFinset_eq_degree]

lemma ncard_induce_edgeSet_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard = (betweenEdgeFinset G S S).card := by
  let f : (G.induce (S : Set V)).edgeSet → Sym2 V := fun e ↦ e.1.map Subtype.val
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ h
    ext1
    exact Sym2.map.injective Subtype.val_injective h
  have hset : Set.range f = (betweenEdgeFinset G S S : Set (Sym2 V)) := by
    ext e
    simp only [Set.mem_range, Finset.mem_coe, mem_betweenEdgeFinset, mem_edgeFinset]
    constructor
    · rintro ⟨⟨e', he'⟩, rfl⟩
      induction e' using Sym2.ind with | _ a b =>
      refine ⟨he', a.1, a.2, b.1, b.2, rfl⟩
    · rintro ⟨he, u, hu, v, hv, rfl⟩
      exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩, rfl⟩
  calc
    (G.induce (S : Set V)).edgeSet.ncard
        = Nat.card ((G.induce (S : Set V)).edgeSet) := (Nat.card_coe_set_eq _).symm
    _ = Nat.card (Set.range f) := (Nat.card_range_of_injective hf_inj).symm
    _ = (Set.range f).ncard := Nat.card_coe_set_eq _
    _ = (betweenEdgeFinset G S S).card := by rw [hset, Set.ncard_coe_finset]

lemma two_mul_card_betweenEdgeFinset_self_add_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (betweenEdgeFinset G S S).card + (betweenEdgeFinset G S Sᶜ).card =
      ∑ u ∈ S, G.degree u := by
  classical
  have hpart : ∀ u ∈ S,
      G.degree u = (G.neighborFinset u ∩ S).card + (G.neighborFinset u ∩ Sᶜ).card := by
    intro u _
    rw [← card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset u ∩ Sᶜ) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_compl.mp (Finset.mem_inter.mp hv2).2) (Finset.mem_inter.mp hv1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  have hsum : ∑ u ∈ S, G.degree u =
      (∑ u ∈ S, (G.neighborFinset u ∩ S).card) +
        (∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpart
  have hself : ∑ u ∈ S, (G.neighborFinset u ∩ S).card =
      2 * (betweenEdgeFinset G S S).card := by
    have hhand := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
    have hdeg : ∑ x : (S : Set V), (G.induce (S : Set V)).degree x =
        ∑ u ∈ S, (G.neighborFinset u ∩ S).card := by
      have hpt : ∀ x : (S : Set V),
          (G.induce (S : Set V)).degree x = (G.neighborFinset x.1 ∩ S).card := by
        intro x
        rw [← card_neighborFinset_eq_degree]
        let g : ↑((G.induce (S : Set V)).neighborFinset x) → ↑(G.neighborFinset x.1 ∩ S) :=
          fun y ↦ ⟨y.1.1, Finset.mem_inter.mpr ⟨(mem_neighborFinset G x.1 y.1.1).mpr
            ((mem_neighborFinset (G.induce (S : Set V)) x y.1).mp y.2), y.1.2⟩⟩
        have hg_bij : Function.Bijective g := by
          refine ⟨fun a b h ↦ Subtype.ext (Subtype.ext (by
            have : (g a).1 = (g b).1 := congrArg Subtype.val h
            exact this)), ?_⟩
          rintro ⟨v, hv⟩
          have hv1 := Finset.mem_inter.mp hv
          exact ⟨⟨⟨v, hv1.2⟩, (mem_neighborFinset (G.induce (S : Set V)) x ⟨v, hv1.2⟩).mpr
            ((mem_neighborFinset G x.1 v).mp hv1.1)⟩, rfl⟩
        simpa only [Fintype.card_coe] using Fintype.card_of_bijective hg_bij
      simp_rw [hpt]
      exact Finset.sum_coe_sort S (fun u ↦ (G.neighborFinset u ∩ S).card)
    rw [← hdeg, hhand, ← Set.ncard_coe_finset, (G.induce (S : Set V)).coe_edgeFinset,
      ncard_induce_edgeSet_eq]
  have hcross : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card =
      (betweenEdgeFinset G S Sᶜ).card := by
    let f : (Σ u : S, ↑(G.neighborFinset u.1 ∩ Sᶜ)) → Sym2 V :=
      fun p ↦ s(p.1.1, p.2.1)
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ h
      have hv2c : v₂ ∈ Sᶜ := (Finset.mem_inter.mp hv₂).2
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hu₁ (Finset.mem_compl.mp hv2c)
    have hf_range : Finset.univ.image f = betweenEdgeFinset G S Sᶜ := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_betweenEdgeFinset, f]
      constructor
      · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩
        have hmem := Finset.mem_inter.mp hv
        exact ⟨(G.mem_edgeFinset).mpr ((mem_neighborFinset G u v).mp hmem.1), u, hu, v, hmem.2, rfl⟩
      · rintro ⟨heG, u, hu, v, hv, rfl⟩
        rw [mem_edgeFinset, mem_edgeSet] at heG
        exact ⟨⟨⟨u, hu⟩, ⟨v, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v).mpr heG, hv⟩⟩⟩,
          rfl⟩
    rw [← hf_range, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_coe]
    rw [← Finset.sum_attach (s := S) (f := fun u ↦ (G.neighborFinset u ∩ Sᶜ).card)]
    rfl
  rw [hsum, hself, hcross]

lemma card_edgeFinset_eq_partition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    G.edgeFinset.card =
      (betweenEdgeFinset G S S).card + (betweenEdgeFinset G S Sᶜ).card +
        (betweenEdgeFinset G Sᶜ Sᶜ).card := by
  have h12 : Disjoint (betweenEdgeFinset G S S) (betweenEdgeFinset G S Sᶜ) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
    obtain ⟨_, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp h1
    obtain ⟨_, u', hu', v', hv', heq⟩ := (mem_betweenEdgeFinset G).mp h2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Finset.mem_compl.mp hv') hv
    · exact (Finset.mem_compl.mp hv') hu
  have h123 : Disjoint (betweenEdgeFinset G S S ∪ betweenEdgeFinset G S Sᶜ)
      (betweenEdgeFinset G Sᶜ Sᶜ) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
    obtain ⟨_, u', hu', v', hv', heq⟩ := (mem_betweenEdgeFinset G).mp h2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · obtain ⟨_, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp h1a
      rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Finset.mem_compl.mp hu') hu
      · exact (Finset.mem_compl.mp hu') hv
    · obtain ⟨_, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp h1b
      rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Finset.mem_compl.mp hu') hu
      · exact (Finset.mem_compl.mp hv') hu
  have hunion : G.edgeFinset =
      (betweenEdgeFinset G S S ∪ betweenEdgeFinset G S Sᶜ) ∪
        betweenEdgeFinset G Sᶜ Sᶜ := by
    ext e
    simp only [Finset.mem_union, mem_betweenEdgeFinset]
    constructor
    · intro he
      induction e using Sym2.ind with | _ u v =>
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · exact Or.inl (Or.inl ⟨he, u, hu, v, hv, rfl⟩)
      · exact Or.inl (Or.inr ⟨he, u, hu, v, Finset.mem_compl.mpr hv, rfl⟩)
      · exact Or.inl (Or.inr ⟨he, v, hv, u, Finset.mem_compl.mpr hu, Sym2.eq_swap⟩)
      · exact Or.inr ⟨he, u, Finset.mem_compl.mpr hu, v, Finset.mem_compl.mpr hv, rfl⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  rw [hunion, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]

lemma ncard_induce_compl_edgeSet_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (G.induce ((S : Set V)ᶜ)).edgeSet.ncard = (betweenEdgeFinset G Sᶜ Sᶜ).card := by
  have hcoe : ((Sᶜ : Finset V) : Set V) = (S : Set V)ᶜ := by ext x; simp
  rw [← hcoe, ncard_induce_edgeSet_eq]

lemma ncard_edgeSet_eq_induce_add_compl_of_closed [Finite V]
    (G : SimpleGraph V) {S : Finset V}
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) :
    G.edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard +
        (G.induce ((S : Set V)ᶜ)).edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have hempty : betweenEdgeFinset G S Sᶜ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
    rw [mem_edgeFinset, mem_edgeSet] at heG
    exact (Finset.mem_compl.mp hv) (hclosed u hu v heG)
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hE, card_edgeFinset_eq_partition G S, hempty, Finset.card_empty, add_zero,
    ncard_induce_edgeSet_eq, ncard_induce_compl_edgeSet_eq]

lemma ncard_induce_erase_edgeSet_add_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    (G.induce ({x}ᶜ : Set V)).edgeSet.ncard + G.degree x = G.edgeSet.ncard := by
  classical
  have h1 := card_edgeFinset_eq_partition G ({x} : Finset V)
  have hself : betweenEdgeFinset G ({x} : Finset V) {x} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
    rw [Finset.mem_singleton] at hu hv
    rw [hu, hv] at heG
    exact G.loopless.irrefl x ((G.mem_edgeFinset).mp heG)
  have hcross : (betweenEdgeFinset G ({x} : Finset V) ({x} : Finset V)ᶜ).card = G.degree x := by
    have h2 := two_mul_card_betweenEdgeFinset_self_add_compl G ({x} : Finset V)
    rw [hself, Finset.card_empty, mul_zero, zero_add, Finset.sum_singleton] at h2
    exact h2
  have hcompl : (betweenEdgeFinset G ({x} : Finset V)ᶜ ({x} : Finset V)ᶜ).card =
      (G.induce ({x}ᶜ : Set V)).edgeSet.ncard := by
    have hc := ncard_induce_compl_edgeSet_eq G ({x} : Finset V)
    have hset : (({x} : Finset V) : Set V)ᶜ = ({x} : Set V)ᶜ := by ext y; simp
    rw [hset] at hc
    exact hc.symm
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hE, h1, hself, Finset.card_empty, zero_add, hcross, hcompl]
  omega

/-- The closed neighborhood $N[x] = \{x\} \cup N(x)$ as a `Finset`. -/
@[expose]
def closedNeighFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) : Finset V :=
  insert x (G.neighborFinset x)

lemma closedNeighFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) :
    closedNeighFinset G x = insert x (G.neighborFinset x) := rfl

@[simp]
lemma mem_closedNeighFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} :
    y ∈ closedNeighFinset G x ↔ y = x ∨ G.Adj x y := by
  simp [closedNeighFinset, mem_neighborFinset]

lemma card_closedNeighFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) :
    (closedNeighFinset G x).card = G.degree x + 1 := by
  rw [closedNeighFinset, Finset.card_insert_of_notMem, card_neighborFinset_eq_degree]
  simp [mem_neighborFinset]

/-- The second neighborhood $N_2(x) = \{y \in V \mid \mathrm{dist}_G(x, y) = 2\}$. -/
@[expose]
noncomputable def secondNeighFinset [Fintype V] (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun y ↦ G.edist x y = 2

@[simp]
lemma mem_secondNeighFinset_iff [Fintype V] (G : SimpleGraph V) {x y : V} :
    y ∈ secondNeighFinset G x ↔ y ≠ x ∧ ¬ G.Adj x y ∧ ∃ w, G.Adj x w ∧ G.Adj w y := by
  classical
  simp only [secondNeighFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    G.edist_eq_two_iff]
  constructor
  · rintro ⟨hne, hnadj, w, hw⟩
    rw [mem_commonNeighbors] at hw
    exact ⟨hne.symm, hnadj, w, hw.1, hw.2.symm⟩
  · rintro ⟨hne, hnadj, w, hxw, hwy⟩
    exact ⟨hne.symm, hnadj, w, (mem_commonNeighbors G).mpr ⟨hxw, hwy.symm⟩⟩

lemma disjoint_closedNeighFinset_secondNeighFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Disjoint (closedNeighFinset G x) (secondNeighFinset G x) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [mem_closedNeighFinset] at hy1
  rw [mem_secondNeighFinset_iff] at hy2
  rcases hy1 with rfl | hadj
  · exact hy2.1 rfl
  · exact hy2.2.1 hadj

/-- The union $S[xy] = N[x] \cup N(y)$ around an edge `xy`. -/
@[expose]
def edgeNeighUnion [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : Finset V :=
  closedNeighFinset G x ∪ G.neighborFinset y

lemma edgeNeighUnion_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) :
    edgeNeighUnion G x y = closedNeighFinset G x ∪ G.neighborFinset y := rfl

/-- The common neighborhood $S_{xy} = N(x) \cap N(y)$ of `x` and `y`. -/
@[expose]
def commonNeigh [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : Finset V :=
  G.neighborFinset x ∩ G.neighborFinset y

lemma commonNeigh_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) :
    commonNeigh G x y = G.neighborFinset x ∩ G.neighborFinset y := rfl

/-- The private neighborhood $S_x = N(x) \setminus N[y]$ of `x` relative to `y`. -/
@[expose]
def leftPrivateNeigh [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : Finset V :=
  G.neighborFinset x \ closedNeighFinset G y

lemma leftPrivateNeigh_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) :
    leftPrivateNeigh G x y = G.neighborFinset x \ closedNeighFinset G y := rfl

/-- The private neighborhood $S_y = N(y) \setminus N[x]$ of `y` relative to `x`. -/
@[expose]
def rightPrivateNeigh [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : Finset V :=
  G.neighborFinset y \ closedNeighFinset G x

lemma rightPrivateNeigh_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) :
    rightPrivateNeigh G x y = G.neighborFinset y \ closedNeighFinset G x := rfl

@[simp]
lemma mem_edgeNeighUnion [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y v : V} :
    v ∈ edgeNeighUnion G x y ↔ v = x ∨ G.Adj x v ∨ G.Adj y v := by
  simp only [edgeNeighUnion, Finset.mem_union, mem_closedNeighFinset, mem_neighborFinset]
  tauto

@[simp]
lemma mem_commonNeigh [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y v : V} :
    v ∈ commonNeigh G x y ↔ G.Adj x v ∧ G.Adj y v := by
  simp [commonNeigh, mem_neighborFinset]

@[simp]
lemma mem_leftPrivateNeigh [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y v : V} :
    v ∈ leftPrivateNeigh G x y ↔ G.Adj x v ∧ v ≠ y ∧ ¬ G.Adj y v := by
  simp [leftPrivateNeigh, mem_closedNeighFinset, mem_neighborFinset]

@[simp]
lemma mem_rightPrivateNeigh [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y v : V} :
    v ∈ rightPrivateNeigh G x y ↔ G.Adj y v ∧ v ≠ x ∧ ¬ G.Adj x v := by
  simp [rightPrivateNeigh, mem_closedNeighFinset, mem_neighborFinset]

lemma rightPrivateNeigh_eq_leftPrivateNeigh [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) :
    rightPrivateNeigh G x y = leftPrivateNeigh G y x := rfl

lemma commonNeigh_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) :
    commonNeigh G x y = commonNeigh G y x := by
  ext v; simp only [mem_commonNeigh, and_comm]

lemma leftPrivateNeigh_card_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    (leftPrivateNeigh G x y).card + (commonNeigh G x y).card + 1 = G.degree x := by
  have hx : G.neighborFinset x =
      insert y (commonNeigh G x y ∪ leftPrivateNeigh G x y) := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_union, mem_commonNeigh,
      mem_leftPrivateNeigh]
    constructor
    · intro hxv
      by_cases hvy : v = y
      · exact Or.inl hvy
      · by_cases hy : G.Adj y v
        · exact Or.inr (Or.inl ⟨hxv, hy⟩)
        · exact Or.inr (Or.inr ⟨hxv, hvy, hy⟩)
    · rintro (rfl | ⟨hxv, _⟩ | ⟨hxv, _⟩)
      · exact hxy
      · exact hxv
      · exact hxv
  have hy_not : y ∉ commonNeigh G x y ∪ leftPrivateNeigh G x y := by
    simp only [Finset.mem_union, mem_commonNeigh, mem_leftPrivateNeigh, not_or]
    exact ⟨fun h ↦ G.loopless.irrefl y h.2, fun h ↦ h.2.1 rfl⟩
  have hdisj : Disjoint (commonNeigh G x y) (leftPrivateNeigh G x y) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact ((mem_leftPrivateNeigh G).mp hv2).2.2 ((mem_commonNeigh G).mp hv1).2
  rw [← card_neighborFinset_eq_degree, hx, Finset.card_insert_of_notMem hy_not,
    Finset.card_union_of_disjoint hdisj]
  omega

lemma rightPrivateNeigh_card_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    (rightPrivateNeigh G x y).card + (commonNeigh G x y).card + 1 = G.degree y := by
  rw [rightPrivateNeigh_eq_leftPrivateNeigh, commonNeigh_comm]
  exact leftPrivateNeigh_card_eq G hxy.symm

lemma edgeNeighUnion_eq_parts [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    edgeNeighUnion G x y =
      {x, y} ∪ (commonNeigh G x y ∪ leftPrivateNeigh G x y ∪ rightPrivateNeigh G x y) := by
  ext v
  simp only [mem_edgeNeighUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_commonNeigh, mem_leftPrivateNeigh, mem_rightPrivateNeigh]
  constructor
  · rintro (rfl | hxv | hyv)
    · exact Or.inl (Or.inl rfl)
    · by_cases hvy : v = y
      · exact Or.inl (Or.inr hvy)
      · by_cases hyv : G.Adj y v
        · exact Or.inr (Or.inl (Or.inl ⟨hxv, hyv⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨hxv, hvy, hyv⟩))
    · by_cases hvx : v = x
      · exact Or.inl (Or.inl hvx)
      · by_cases hxv : G.Adj x v
        · exact Or.inr (Or.inl (Or.inl ⟨hxv, hyv⟩))
        · exact Or.inr (Or.inr ⟨hyv, hvx, hxv⟩)
  · rintro ((rfl | rfl) | ((⟨hxv, _⟩ | ⟨hxv, _⟩) | ⟨hyv, _⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hxy)
    · exact Or.inr (Or.inl hxv)
    · exact Or.inr (Or.inl hxv)
    · exact Or.inr (Or.inr hyv)

lemma card_edgeNeighUnion_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    (edgeNeighUnion G x y).card + (commonNeigh G x y).card =
      G.degree x + G.degree y := by
  have hdisj : edgeNeighUnion G x y = closedNeighFinset G x ∪ rightPrivateNeigh G x y := by
    ext v
    simp only [mem_edgeNeighUnion, Finset.mem_union, mem_closedNeighFinset, mem_rightPrivateNeigh]
    tauto
  have hdisj2 : Disjoint (closedNeighFinset G x) (rightPrivateNeigh G x y) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_closedNeighFinset] at hv1
    rw [mem_rightPrivateNeigh] at hv2
    rcases hv1 with rfl | hadj
    · exact hv2.2.1 rfl
    · exact hv2.2.2 hadj
  rw [hdisj, Finset.card_union_of_disjoint hdisj2, card_closedNeighFinset]
  have hr := rightPrivateNeigh_card_eq G hxy
  omega

/-- A `p`-`q` edge `xy` in `G` has `G.Adj x y` and end degrees `{p, q}`. -/
@[expose]
def IsPQEdge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (p q : ℕ) : Prop :=
  G.Adj x y ∧ ((G.degree x = p ∧ G.degree y = q) ∨ (G.degree x = q ∧ G.degree y = p))

lemma isPQEdge_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} {p q : ℕ} :
    IsPQEdge G x y p q ↔
      G.Adj x y ∧ ((G.degree x = p ∧ G.degree y = q) ∨ (G.degree x = q ∧ G.degree y = p)) :=
  Iff.rfl

/-- A `p`-`l`-`q`-path `xyz` in `G` is a $3$-vertex path `x - y - z` with degrees
`d(x) = p`, `d(y) = l`, `d(z) = q`. -/
@[expose]
def IsPQLPath [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y z : V) (p l q : ℕ) : Prop :=
  G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧ G.degree x = p ∧ G.degree y = l ∧ G.degree z = q

lemma isPQLPath_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y z : V} {p l q : ℕ} :
    IsPQLPath G x y z p l q ↔
      G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧ G.degree x = p ∧ G.degree y = l ∧ G.degree z = q :=
  Iff.rfl

/-- A `p`-`q` star with center `x` in `G` has `d(x) = p` and every neighbor of `x` of degree
`q`. -/
@[expose]
def IsPQStar [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (p q : ℕ) : Prop :=
  G.degree x = p ∧ ∀ y ∈ G.neighborFinset x, G.degree y = q

lemma isPQStar_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} {p q : ℕ} :
    IsPQStar G x p q ↔ G.degree x = p ∧ ∀ y ∈ G.neighborFinset x, G.degree y = q :=
  Iff.rfl

/-- The finset $V_i = \{v \in V(G) \mid d(v) = i\}$ of degree-`i` vertices. -/
@[expose]
def degreeLayer [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v = i

lemma degreeLayer_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    degreeLayer G i = Finset.univ.filter fun v ↦ G.degree v = i := rfl

@[simp]
lemma mem_degreeLayer [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {i : ℕ} {v : V} :
    v ∈ degreeLayer G i ↔ G.degree v = i := by
  simp [degreeLayer]

/-- Induced subgraphs of `H`-free graphs remain `H`-free. -/
lemma free_induce {W : Type*} (G : SimpleGraph V) {H : SimpleGraph W}
    (hfree : H.Free G) (S : Set V) :
    H.Free (G.induce S) :=
  fun ⟨f⟩ ↦ hfree ⟨(Copy.induce G S).comp f⟩

/-- A topologically planar graph contains no copy of $K_{3,3}$. -/
lemma not_completeBipartiteGraph_fin3_contained_of_planar (G : SimpleGraph V)
    (hpl : G.IsTopologicallyPlanar) :
    ¬ ((completeBipartiteGraph (Fin 3) (Fin 3)) ⊑ G) := by
  intro ⟨f⟩
  exact not_isTopologicallyPlanar_completeBipartiteGraph_fin3 (f.isTopologicallyPlanar hpl)

/-- No planar graph contains disjoint sets `A, B` of size at least `3` with all cross-edges
present. -/
lemma completeBipartiteGraph_fin3_free_of_disjoint (G : SimpleGraph V)
    (hpl : G.IsTopologicallyPlanar) {A B : Finset V}
    (hdisj : Disjoint A B) (hA : 3 ≤ A.card) (hB : 3 ≤ B.card)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : False := by
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hB
  let eA : Fin 3 ≃ A' := (Fintype.equivFinOfCardEq (by simpa using hA'card)).symm
  let eB : Fin 3 ≃ B' := (Fintype.equivFinOfCardEq (by simpa using hB'card)).symm
  let fFun : Fin 3 ⊕ Fin 3 → V
    | .inl i => (eA i).1
    | .inr j => (eB j).1
  have hf_inj : Function.Injective fFun := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (eA.injective (Subtype.ext h))
    · have h1 : (eA i₁).1 ∈ A := hA'sub (eA i₁).2
      have h2 : (eB j₂).1 ∈ B := hB'sub (eB j₂).2
      have hsame : (eA i₁).1 = (eB j₂).1 := h
      exact False.elim (Finset.disjoint_left.mp hdisj h1 (hsame ▸ h2))
    · have h1 : (eB j₁).1 ∈ B := hB'sub (eB j₁).2
      have h2 : (eA i₂).1 ∈ A := hA'sub (eA i₂).2
      have hsame : (eB j₁).1 = (eA i₂).1 := h
      exact False.elim (Finset.disjoint_right.mp hdisj h1 (hsame ▸ h2))
    · exact congrArg Sum.inr (eB.injective (Subtype.ext h))
  have hf_map : ∀ {u v : Fin 3 ⊕ Fin 3},
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v → G.Adj (fFun u) (fFun v) := by
    rintro (i₁ | j₁) (i₂ | j₂) huv
    · simp at huv
    · exact hadj (eA i₁).1 (hA'sub (eA i₁).2) (eB j₂).1 (hB'sub (eB j₂).2)
    · exact (hadj (eA i₂).1 (hA'sub (eA i₂).2) (eB j₁).1 (hB'sub (eB j₁).2)).symm
    · simp at huv
  exact not_completeBipartiteGraph_fin3_contained_of_planar G hpl ⟨⟨⟨fFun, hf_map⟩, hf_inj⟩⟩

end EdgeAndComponentAPI

section TargetBound

/-- Piecewise linear upper bound function $f(n)$ from Section 3 of `arxiv:2507.11860`:
- $\frac{3(h+k)}{h+k+2} n$ when $3 \le h + k \le 5$;
- $\frac{5}{2} n$ when $h + k = 6$;
- $\frac{17}{6} n$ when $h = 2$ and $k = 5$ (and uniformly $\frac{3(h+k)}{h+k+2}n$ otherwise). -/
@[expose]
noncomputable def targetEdgeBound (h k n : ℕ) : ℝ :=
  if h + k ≤ 5 then (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ)
  else if h + k = 6 then (5 / 2 : ℝ) * (n : ℝ)
  else (17 / 6 : ℝ) * (n : ℝ)

lemma targetEdgeBound_def (h k n : ℕ) :
    targetEdgeBound h k n =
      if h + k ≤ 5 then (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ)
      else if h + k = 6 then (5 / 2 : ℝ) * (n : ℝ)
      else (17 / 6 : ℝ) * (n : ℝ) := rfl

lemma ratio_le_targetEdgeBound {h k n : ℕ} (hh2 : h ≤ 2) (hk5 : k ≤ 5) :
    (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ) ≤ targetEdgeBound h k n := by
  rw [targetEdgeBound_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  split_ifs with h5 h6
  · exact le_rfl
  · have hratio : (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) ≤ (5 / 2 : ℝ) := by
      have hcast : ((h + k : ℕ) : ℝ) = 6 := by exact_mod_cast h6
      have hcast2 : ((h + k + 2 : ℕ) : ℝ) = 8 := by exact_mod_cast (by omega : h + k + 2 = 8)
      rw [hcast, hcast2]
      norm_num
    exact mul_le_mul_of_nonneg_right hratio hn
  · have h7 : h + k = 7 := by omega
    have hratio : (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) ≤ (17 / 6 : ℝ) := by
      have hcast : ((h + k : ℕ) : ℝ) = 7 := by exact_mod_cast h7
      have hcast2 : ((h + k + 2 : ℕ) : ℝ) = 9 := by exact_mod_cast (by omega : h + k + 2 = 9)
      rw [hcast, hcast2]
      norm_num
    exact mul_le_mul_of_nonneg_right hratio hn

lemma targetEdgeBound_add (h k m n : ℕ) :
    targetEdgeBound h k m + targetEdgeBound h k n = targetEdgeBound h k (m + n) := by
  rw [targetEdgeBound_def, targetEdgeBound_def, targetEdgeBound_def]
  split_ifs <;> push_cast <;> ring

end TargetBound

end Papers.arxiv_2507_11860
