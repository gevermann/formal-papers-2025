module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerry Seekamp, "Orbits of toric promotion
   on bridge sums", arXiv:2512.00692, https://arxiv.org/abs/2512.00692v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedCorona
public import PaperLib.Combinatorics.SimpleGraph.ToricPromotion.TreeBridge

/-!
# Foundations for Toric Promotion on Bridge Sums and Corona Products

This module establishes the paper-aligned foundational definitions, characterizations, and
background theorems for Kerry Seekamp, *"Orbits of toric promotion on bridge sums"*
(`arXiv:2512.00692`), stated directly on the canonical `SimpleGraph.ToricState`,
`SimpleGraph.toricPromotion`, `SimpleGraph.toricOrbitLength`, `SimpleGraph.bridgeJoin`, and
`SimpleGraph.rootedCorona` carriers.

## Main declarations

- `Papers.arxiv_2512_00692.tpro_eq_swapVertices_of_not_adj`,
  `Papers.arxiv_2512_00692.movesTo_coin_iff`: Seekamp's label-swap / stone-diagram
  characterizations of `SimpleGraph.toricPromotion`.
- `Papers.arxiv_2512_00692.complete_graph_iterate`,
  `Papers.arxiv_2512_00692.complete_graph_orbit_length`: Proposition 3.
- `Papers.arxiv_2512_00692.defant_tree_orbit_length`,
  `Papers.arxiv_2512_00692.defant_tree_orbit_length_general`: Theorem 2 (Defant 2023).
- `Papers.arxiv_2512_00692.bridgeJoin_isBridge_edge`,
  `Papers.arxiv_2512_00692.rootedCorona_isBridge_edge`: bridge properties of `bridgeJoin` and
  `rootedCorona`.
- `Papers.arxiv_2512_00692.ads_tree_edge_return`,
  `Papers.arxiv_2512_00692.tree_bridge_return`: Lemma 11 and Lemma 12.

## Source correspondence

Corresponds to `OrbitsOfToricPromotionOnBridgeSums.tex`:
- Section 1 (Definition 1 at `OrbitsOfToricPromotionOnBridgeSums.tex:101-109`, L117; Section 2.1
  `OrbitsOfToricPromotionOnBridgeSums.tex:224-245`): toric promotion, stone/coin diagrams, cyclic
  shift, vertex swaps, and orbit length.
- Theorem 2 (`OrbitsOfToricPromotionOnBridgeSums.tex:130-132`): `defant_tree_orbit_length`,
  `defant_tree_orbit_length_general`.
- Proposition 3 (`OrbitsOfToricPromotionOnBridgeSums.tex:136-138`, proof
  `OrbitsOfToricPromotionOnBridgeSums.tex:216-218`): `complete_graph_iterate`,
  `complete_graph_orbit_length`.
- Definition 4 (`OrbitsOfToricPromotionOnBridgeSums.tex:142-145`) and Definition 9
  (`OrbitsOfToricPromotionOnBridgeSums.tex:185-187`): `bridgeJoin_isBridge_edge`,
  `rootedCorona_isBridge_edge`.
- Lemma 11 (`OrbitsOfToricPromotionOnBridgeSums.tex:270-273`): `ads_tree_edge_return`,
  `ads_tree_edge_return_cyc`.
- Lemma 12 (`OrbitsOfToricPromotionOnBridgeSums.tex:279-282`): `tree_bridge_return`,
  `tree_bridge_return_cyc`.

## Formalization Notes

- Theorem 2 (`OrbitsOfToricPromotionOnBridgeSums.tex:130-132`) states orbit length `m * (m - 1)`
  for any `m`-vertex tree; for the trivial `1`-vertex tree `m = 1`, the actual orbit length is `1`
  rather than `0`, so `m ≥ 2` is explicitly separated in `defant_tree_orbit_length` alongside
  `defant_tree_orbit_length_general`.
-/

public section

namespace Papers.arxiv_2512_00692

open SimpleGraph

section PromotionCharacterization

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In the non-adjacent case, swapping labels `s.label` and `s.nextLabel` equals swapping the
labels on vertices `s.coin` and `s.nextCoin` before advancing the active label. -/
theorem tpro_eq_swapVertices_of_not_adj (s : ToricState V) (h : ¬ G.Adj s.coin s.nextCoin) :
    G.toricPromotion s = (s.swapVertices s.coin s.nextCoin).advanceLabel := by
  rw [toricPromotion_eq_of_not_adj G s h]
  apply ToricState.ext
  · ext v
    simp [ToricState.advanceLabel_labeling, ToricState.swapVertices_def]
  · rfl

/-- The coin moves from `u` to `v` at time `t` (`u ≠ v`) precisely when the coin is at `u` at
time `t`, at `v` at time `t + 1`, and `u` is adjacent to `v` in `G`. -/
theorem movesTo_coin_iff (s : ToricState V) {u v : V} (huv : u ≠ v) :
    s.MovesTo G u v ↔ s.coin = u ∧ (G.toricPromotion s).coin = v := by
  constructor
  · intro h
    exact ⟨h.1, h.toricPromotion_coin⟩
  · rintro ⟨hu, hv⟩
    by_cases hadj : G.Adj s.coin s.nextCoin
    · rw [toricPromotion_coin_of_adj G s hadj] at hv
      exact ⟨hu, hv, hu ▸ hv ▸ hadj⟩
    · rw [toricPromotion_coin_of_not_adj G s hadj] at hv
      exact absurd (hu.symm.trans hv) huv

end PromotionCharacterization

section CompleteAndTree

/-- Exact `t`-fold iterate formula for toric promotion on a complete graph `(⊤ : SimpleGraph V)`:
the labeling remains constant while the active label rotates `t` steps clockwise. -/
theorem complete_graph_iterate {V : Type*} [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj]
    (s : ToricState V) (t : ℕ) :
    (⊤ : SimpleGraph V).toricPromotion^[t] s =
      ⟨s.labeling, (finRotate (Fintype.card V))^[t] s.label⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rcases eq_or_ne (Fintype.card V) 1 with h1 | hne
    · have hsub : Subsingleton (Fin (Fintype.card V)) :=
        ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
      have hnl : (⟨s.labeling, (finRotate (Fintype.card V))^[t] s.label⟩ :
          ToricState V).nextLabel = (finRotate (Fintype.card V))^[t] s.label :=
        @Subsingleton.elim _ hsub _ _
      have hfl : (finRotate (Fintype.card V)) ((finRotate (Fintype.card V))^[t] s.label) =
          (finRotate (Fintype.card V))^[t] s.label :=
        @Subsingleton.elim _ hsub _ _
      apply ToricState.ext
      · ext v
        simp only [toricPromotion_def]
        split_ifs <;> simp [hnl]
      · simp [hnl, hfl]
    · have h2 : 2 ≤ Fintype.card V := by have := s.label.pos; omega
      set cur : ToricState V := ⟨s.labeling, (finRotate (Fintype.card V))^[t] s.label⟩
      have hadj : (⊤ : SimpleGraph V).Adj cur.coin cur.nextCoin :=
        (top_adj _ _).mpr (cur.coin_ne_nextCoin h2)
      rw [toricPromotion_eq_of_adj (⊤ : SimpleGraph V) cur hadj]
      apply ToricState.ext
      · rfl
      · rw [ToricState.advanceLabel_label, ← cur.finRotate_label]

/-- Every orbit of toric promotion on the complete graph `(⊤ : SimpleGraph V)` has length
`Fintype.card V`. -/
theorem complete_graph_orbit_length {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (s : ToricState V) :
    (⊤ : SimpleGraph V).toricOrbitLength s = Fintype.card V :=
  toricOrbitLength_top s

/-- **Defant's tree theorem** (for `2 ≤ Fintype.card V`): every toric promotion orbit on a
finite tree `T` of order `m ≥ 2` has length `m * (m - 1)`. -/
theorem defant_tree_orbit_length {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (s : ToricState V) :
    T.toricOrbitLength s = Fintype.card V * (Fintype.card V - 1) :=
  hT.toricOrbitLength_eq_of_two_le s hcard

/-- General form of Defant's tree theorem covering `Fintype.card V = 1` as well as `≥ 2`. -/
theorem defant_tree_orbit_length_general {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (s : ToricState V) :
    T.toricOrbitLength s =
      if Fintype.card V = 1 then 1 else Fintype.card V * (Fintype.card V - 1) :=
  hT.toricOrbitLength_eq s

end CompleteAndTree

section BridgeAndCoronaFoundations

/-- The added edge `s(.inl a, .inr b)` in a bridge join `bridgeJoin G H a b` is a bridge. -/
theorem bridgeJoin_isBridge_edge {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) : (bridgeJoin G H a b).IsBridge s(.inl a, .inr b) := by
  refine isBridge_iff.mpr fun hr ↦ ?_
  have hinl : ∀ {x y : V ⊕ W},
      ((bridgeJoin G H a b).deleteEdges {s(.inl a, .inr b)}).Reachable x y →
      (x.isLeft ↔ y.isLeft) := by
    rintro x y ⟨q⟩
    induction q with
    | nil => exact Iff.rfl
    | @cons u v w huv _ ih =>
      obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp huv
      have hstep : u.isLeft ↔ v.isLeft := by
        rcases u with u | u <;> rcases v with v | v
        · exact Iff.rfl
        · obtain ⟨rfl, rfl⟩ := (bridgeJoin_adj_inl_inr G H a b u v).mp hadj
          exact (hne (Set.mem_singleton _)).elim
        · obtain ⟨rfl, rfl⟩ := (bridgeJoin_adj_inr_inl G H a b u v).mp hadj
          rw [Sym2.eq_swap] at hne
          exact (hne (Set.mem_singleton _)).elim
        · exact Iff.rfl
      exact hstep.trans ih
  have hbad := hinl hr
  simp at hbad

/-- Every root edge `s(.inl u, .inr (u, r))` in a rooted corona product `G.rootedCorona H r`
is a bridge, separating the `u`-fiber from the remainder via `rootedCoronaBridgeJoinIso`. -/
theorem rootedCorona_isBridge_edge {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (u : V) : (G.rootedCorona H r).IsBridge s(.inl u, .inr (u, r)) :=
  isBridge_rootedCorona_inl_inr G H r u

/-- **Adams--Defant--Striker tree-edge return lemma**: when the coin crosses edge `u ~ v` in a
finite tree `T` at time `t`, it first returns `v → u` at `t + η * (m - 1)` where
`η = (T.edgeSide v u).card`, visits every ordered pair in `T.edgeSide v u × V` off the diagonal
uniquely, and ends at `cyc^[(T.edgeSide u v).card]` of the swapped-and-advanced state. -/
theorem ads_tree_edge_return {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (x : ToricState V) (t : ℕ)
    (hmove : (T.toricPromotion^[t] x).MovesTo T u v) :
    (T.toricPromotion^[t + (T.edgeSide v u).card * (Fintype.card V - 1)] x).MovesTo T v u ∧
    (∀ k, t < k → k < t + (T.edgeSide v u).card * (Fintype.card V - 1) →
      ¬ (T.toricPromotion^[k] x).MovesTo T v u) ∧
    (∀ k, t + 1 ≤ k → k ≤ t + (T.edgeSide v u).card * (Fintype.card V - 1) →
      (T.toricPromotion^[k] x).coin ∈ T.edgeSide v u) ∧
    (∀ a ∈ T.edgeSide v u, ∀ b : V, a ≠ b →
      ∃! k, t + 1 ≤ k ∧ k ≤ t + (T.edgeSide v u).card * (Fintype.card V - 1) ∧
        (T.toricPromotion^[k] x).coin = a ∧ (T.toricPromotion^[k] x).nextCoin = b) ∧
    T.toricPromotion^[t + (T.edgeSide v u).card * (Fintype.card V - 1) + 1] x =
      ToricState.cyc^[(T.edgeSide u v).card]
        (((T.toricPromotion^[t] x).swapVertices u v).advanceLabel) :=
  hT.toricPromotion_edge_return huv x t hmove

/-- Inverse `ToricState.cyc^[(T.edgeSide v u).card]` form of `ads_tree_edge_return`. -/
theorem ads_tree_edge_return_cyc {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (x : ToricState V) (t : ℕ)
    (hmove : (T.toricPromotion^[t] x).MovesTo T u v) :
    ToricState.cyc^[(T.edgeSide v u).card]
        (T.toricPromotion^[t + (T.edgeSide v u).card * (Fintype.card V - 1) + 1] x) =
      ((T.toricPromotion^[t] x).swapVertices u v).advanceLabel :=
  hT.toricPromotion_edge_return_cyc_card huv x t hmove

/-- **Tree-bridge return lemma**: on `bridgeJoin S T s₀ p₀` with `T` a finite tree of order `m`
and `S` of order `ν` (`N = ν + m`), if at time `t` the coin moves from `.inl s₀` to `.inr p₀`,
it first returns `.inr p₀ → .inl s₀` at `t + m * (N - 1)`, stays in `Sum.inr`, visits every
`(.inr w, y)` (`w : V_T`, `y ≠ .inr w`) uniquely, and reaches `cyc^[ν]` of the
swapped-and-advanced state at time `t + m * (N - 1) + 1`. -/
theorem tree_bridge_return {V_S V_T : Type*} [Fintype V_S] [Fintype V_T]
    (S : SimpleGraph V_S) (T : SimpleGraph V_T) (s₀ : V_S) (p₀ : V_T)
    [DecidableRel (bridgeJoin S T s₀ p₀).Adj] (hT : T.IsTree)
    (x : ToricState (V_S ⊕ V_T)) (t : ℕ)
    (hmove : ((bridgeJoin S T s₀ p₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S T s₀ p₀) (.inl s₀) (.inr p₀)) :
    ((bridgeJoin S T s₀ p₀).toricPromotion^[t + Fintype.card V_T *
        (Fintype.card (V_S ⊕ V_T) - 1)] x).MovesTo
      (bridgeJoin S T s₀ p₀) (.inr p₀) (.inl s₀) ∧
    (∀ k, t < k → k < t + Fintype.card V_T * (Fintype.card (V_S ⊕ V_T) - 1) →
      ¬ ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).MovesTo
        (bridgeJoin S T s₀ p₀) (.inr p₀) (.inl s₀)) ∧
    (∀ k, t + 1 ≤ k → k ≤ t + Fintype.card V_T * (Fintype.card (V_S ⊕ V_T) - 1) →
      ∃ w : V_T, ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).coin = .inr w) ∧
    (∀ (w : V_T) (y : V_S ⊕ V_T), .inr w ≠ y →
      ∃! k, t + 1 ≤ k ∧ k ≤ t + Fintype.card V_T * (Fintype.card (V_S ⊕ V_T) - 1) ∧
        ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).coin = .inr w ∧
        ((bridgeJoin S T s₀ p₀).toricPromotion^[k] x).nextCoin = y) ∧
    (bridgeJoin S T s₀ p₀).toricPromotion^[t + Fintype.card V_T *
        (Fintype.card (V_S ⊕ V_T) - 1) + 1] x =
      ToricState.cyc^[Fintype.card V_S]
        ((((bridgeJoin S T s₀ p₀).toricPromotion^[t] x).swapVertices
          (.inl s₀) (.inr p₀)).advanceLabel) :=
  toricPromotion_bridgeJoin_tree_return S T s₀ p₀ hT x t hmove

/-- Inverse `ToricState.cyc^[Fintype.card V_T]` form of `tree_bridge_return`. -/
theorem tree_bridge_return_cyc {V_S V_T : Type*} [Fintype V_S] [Fintype V_T]
    (S : SimpleGraph V_S) (T : SimpleGraph V_T) (s₀ : V_S) (p₀ : V_T)
    [DecidableRel (bridgeJoin S T s₀ p₀).Adj] (hT : T.IsTree)
    (x : ToricState (V_S ⊕ V_T)) (t : ℕ)
    (hmove : ((bridgeJoin S T s₀ p₀).toricPromotion^[t] x).MovesTo
      (bridgeJoin S T s₀ p₀) (.inl s₀) (.inr p₀)) :
    ToricState.cyc^[Fintype.card V_T]
        ((bridgeJoin S T s₀ p₀).toricPromotion^[t + Fintype.card V_T *
          (Fintype.card (V_S ⊕ V_T) - 1) + 1] x) =
      (((bridgeJoin S T s₀ p₀).toricPromotion^[t] x).swapVertices
        (.inl s₀) (.inr p₀)).advanceLabel :=
  toricPromotion_bridgeJoin_tree_return_cyc_card S T s₀ p₀ hT x t hmove

end BridgeAndCoronaFoundations

end Papers.arxiv_2512_00692
