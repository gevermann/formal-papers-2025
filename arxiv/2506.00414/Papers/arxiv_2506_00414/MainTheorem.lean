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

public import PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.CliqueBounds
public import Papers.arxiv_2506_00414.Defs

/-!
# Main Theorem: Local Metric Dimension of `K₄`-Free Graphs

This module proves the main structural theorem of Ghalavand, Klavžar, and Li (`arXiv:2506.00414v1`):
every connected `K₄`-free graph `G` of order `n ≥ 4` admits a local adjacency resolving set
(`SimpleGraph.IsLocalAdjMetricGenerator`) of cardinality at most `⌊n / 2⌋`, hence
`G.localMetricDim ≤ n / 2` via `SimpleGraph.localMetricDim_le_localAdjMetricDim` and
`SimpleGraph.localAdjMetricDim_le_half_card_of_cliqueFree_four`. As immediate corollaries, this
confirms Conjecture 2 for `ω(G) = 3` and Problem 1 for all connected graphs with `ω(G) ≤ 3`
(in particular, all connected `K₄`-free planar graphs).

## Main declarations

- `Papers.arxiv_2506_00414.exists_isLocalAdjMetricGenerator_card_le_half`: existence of a local
  adjacency resolving set of size at most `⌊n / 2⌋` for connected `K₄`-free graphs with `n ≥ 4`.
- `Papers.arxiv_2506_00414.theorem3`: `G.localMetricDim ≤ Fintype.card V / 2`.
- `Papers.arxiv_2506_00414.conjecture2_of_cliqueNum_eq_three`: Conjecture 2 for `ω(G) = 3`.
- `Papers.arxiv_2506_00414.problem1_of_cliqueNum_le_three`: Problem 1 for `ω(G) ≤ 3`.
- `Papers.arxiv_2506_00414.problem1_of_cliqueNum_eq_three`: Problem 1 for `ω(G) = 3`.
- `Papers.arxiv_2506_00414.problem1_isTopologicallyPlanar_of_cliqueNum_le_three`: Problem 1 for
  connected topologically planar graphs with `ω(G) ≤ 3`.
- `Papers.arxiv_2506_00414.problem1_isTopologicallyPlanar_of_cliqueNum_eq_three`: Problem 1 for
  connected topologically planar graphs with `ω(G) = 3`.

## Source correspondence

- Theorem 3 (`\label{th3}`, `Local-metric-dimension_GKL_.tex:96-99`): `theorem3`.
- Positive answer to Conjecture 2 for `ω(G) = 3` (`Local-metric-dimension_GKL_.tex:101`):
  `conjecture2_of_cliqueNum_eq_three`.
- Positive answer to Problem 1 for `ω(G) ≤ 3` (`Local-metric-dimension_GKL_.tex:101, 104`):
  `problem1_of_cliqueNum_le_three`, `problem1_of_cliqueNum_eq_three`,
  `problem1_isTopologicallyPlanar_of_cliqueNum_le_three`,
  `problem1_isTopologicallyPlanar_of_cliqueNum_eq_three`.

## Formalization notes

All results in this module hold unconditionally under standard Lean axioms; for the `n = 3` (`K₃`)
boundary case in the Section 1 sharpness remark, see `Papers/arxiv_2506_00414/Sharpness.lean` and
`Papers/arxiv_2506_00414/README.md`.
-/

public section

namespace Papers.arxiv_2506_00414

open SimpleGraph

/-! ### Main theorem and corollaries -/

/-- Every connected `K₄`-free finite graph on `n ≥ 4` vertices admits a local adjacency resolving
set of size at most `⌊n / 2⌋`. -/
theorem exists_isLocalAdjMetricGenerator_card_le_half {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (h4 : 4 ≤ Fintype.card V)
    (hcf : G.CliqueFree 4) :
    ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V :=
  SimpleGraph.exists_finset_isLocalAdjMetricGenerator_two_mul_le_of_cliqueFree_four
    G hconn h4 hcf

/-- Theorem 3 (`\label{th3}`, `Local-metric-dimension_GKL_.tex:96-99`): every connected finite graph
on `n ≥ 4` vertices with clique number less than `4` satisfies `G.localMetricDim ≤ n / 2`. -/
theorem theorem3 {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (h4 : 4 ≤ Fintype.card V) (hω : G.cliqueNum < 4) :
    G.localMetricDim ≤ Fintype.card V / 2 :=
  G.localMetricDim_le_localAdjMetricDim.trans
    (SimpleGraph.localAdjMetricDim_le_half_card_of_cliqueFree_four
      G hconn h4 (cliqueNum_lt_iff_cliqueFree.mp hω))

/-- Conjecture 2 (`Local-metric-dimension_GKL_.tex:101`) holds for every connected finite graph of
order `n ≥ 4` with `ω(G) = 3`. -/
theorem conjecture2_of_cliqueNum_eq_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (h4 : 4 ≤ Fintype.card V) (hω : G.cliqueNum = 3) :
    Conjecture2Bound G := by
  rw [conjecture2Bound_def, hω]
  have hle : G.localMetricDim ≤ Fintype.card V / 2 := theorem3 G hconn h4 (by omega)
  have h2 : 2 * G.localMetricDim ≤ Fintype.card V := by omega
  have h2r : (2 : ℝ) * (G.localMetricDim : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2
  norm_num
  linarith

/-- Problem 1 (`Local-metric-dimension_GKL_.tex:101, 104`) holds for every connected finite graph
of order `n ≥ 2` with `ω(G) ≤ 3`. -/
theorem problem1_of_cliqueNum_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (hω : G.cliqueNum ≤ 3) :
    Problem1Bound G := by
  rw [problem1Bound_iff_nat]
  by_cases h4 : 4 ≤ Fintype.card V
  · have hle : G.localMetricDim ≤ Fintype.card V / 2 := theorem3 G hconn h4 (by omega)
    omega
  · have hle : G.localMetricDim ≤ Fintype.card V - 1 := localMetricDim_le_card_sub_one G
    omega

/-- Problem 1 (`Local-metric-dimension_GKL_.tex:101`) holds for every connected finite graph of
order `n ≥ 2` with `ω(G) = 3`. -/
theorem problem1_of_cliqueNum_eq_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (hω : G.cliqueNum = 3) :
    Problem1Bound G :=
  problem1_of_cliqueNum_le_three G hconn h2 hω.le

/-- Problem 1 (`Local-metric-dimension_GKL_.tex:101, 104`) holds for every connected topologically
planar finite graph of order `n ≥ 2` with `ω(G) ≤ 3`. -/
theorem problem1_isTopologicallyPlanar_of_cliqueNum_le_three.{u} (V : Type u) [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (_hplanar : G.IsTopologicallyPlanar)
    (h2 : 2 ≤ Fintype.card V) (hω : G.cliqueNum ≤ 3) : Problem1Bound G :=
  problem1_of_cliqueNum_le_three G hconn h2 hω

/-- Problem 1 (`Local-metric-dimension_GKL_.tex:101, 104`) holds for every connected topologically
planar finite graph of order `n ≥ 2` with `ω(G) = 3`. -/
theorem problem1_isTopologicallyPlanar_of_cliqueNum_eq_three.{u} (V : Type u) [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (_hplanar : G.IsTopologicallyPlanar)
    (h2 : 2 ≤ Fintype.card V) (hω : G.cliqueNum = 3) : Problem1Bound G :=
  problem1_of_cliqueNum_eq_three G hconn h2 hω

end Papers.arxiv_2506_00414
