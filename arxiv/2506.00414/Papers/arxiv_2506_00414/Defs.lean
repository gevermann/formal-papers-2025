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

public import PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic

/-!
# Local Metric Dimension: Core Definitions and Open Problems

This module recalls the canonical local metric dimension API (`SimpleGraph.IsLocalMetricGenerator`,
`SimpleGraph.IsLocalAdjMetricGenerator`, `SimpleGraph.localMetricDim`,
`SimpleGraph.localAdjMetricDim`) from `PaperLib` and formalizes Problem 1 (Abrishami et al.)
and Conjecture 2 (Ghalavand et al.) from `arXiv:2506.00414`.

## Main declarations

- `Papers.arxiv_2506_00414.localMetricDim_le_metricDim`: `dim_l(G) ≤ dim(G)`.
- `Papers.arxiv_2506_00414.localMetricDim_le_card_sub_one`: `dim_l(G) ≤ n(G) - 1`.
- `Papers.arxiv_2506_00414.cliqueNum_lt_iff_cliqueFree`: `G.cliqueNum < k ↔ G.CliqueFree k`.
- `Papers.arxiv_2506_00414.Problem1Bound`, `Problem1Statement`: Problem 1 of Abrishami et al.
- `Papers.arxiv_2506_00414.Conjecture2Bound`, `Conjecture2Statement`: Conjecture 2 of
  Ghalavand et al.

## Source correspondence

- Local resolving set, `dim_l(G)`, and `dim_l(G) ≤ dim(G)` (`Local-metric-dimension_GKL_.tex:70`):
  `SimpleGraph.IsLocalMetricGenerator`, `SimpleGraph.localMetricDim`,
  `localMetricDim_le_metricDim`.
- Problem 1 (`\label{con1}`, `Local-metric-dimension_GKL_.tex:76-80`):
  `Problem1Bound`, `Problem1Statement`.
- Conjecture 2 (`\label{con2}`, `Local-metric-dimension_GKL_.tex:86-90`):
  `Conjecture2Bound`, `Conjecture2Statement`.

## Formalization notes

None in this module; see `Papers/arxiv_2506_00414/Sharpness.lean` and
`Papers/arxiv_2506_00414/README.md` (`## Formalization Notes`) for the `n = 3` boundary case in
the Section 1 sharpness remark.
-/

public section

namespace Papers.arxiv_2506_00414

open SimpleGraph

variable {V : Type*}

/-! ### Canonical local metric dimension recalls and small-order bounds -/

/-- Local metric dimension never exceeds metric dimension: `dim_l(G) ≤ dim(G)` for every finite
graph `G` (`Local-metric-dimension_GKL_.tex:70`). -/
theorem localMetricDim_le_metricDim [Finite V] (G : SimpleGraph V) :
    G.localMetricDim ≤ G.metricDim :=
  SimpleGraph.localMetricDim_le_metricDim G

/-- The local metric dimension of a finite graph is at most `Fintype.card V - 1`. -/
theorem localMetricDim_le_card_sub_one [Fintype V] (G : SimpleGraph V) :
    G.localMetricDim ≤ Fintype.card V - 1 := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    let S : Finset V := Finset.univ.erase v₀
    have hS : G.IsLocalAdjMetricGenerator (S : Set V) := by
      intro x y hx hy hxy
      have hx0 : x = v₀ := by simpa [S] using hx
      have hy0 : y = v₀ := by simpa [S] using hy
      exact absurd (hx0.trans hy0.symm) hxy.ne
    have hle : G.localMetricDim ≤ S.card :=
      G.localMetricDim_le_localAdjMetricDim.trans
        (SimpleGraph.localAdjMetricDim_le_of_isLocalAdjMetricGenerator hS)
    simpa [S] using hle
  · have h0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    have hS : G.IsLocalAdjMetricGenerator ((∅ : Finset V) : Set V) := fun x _ _ _ _ ↦
      False.elim (hne ⟨x⟩)
    have hle : G.localMetricDim ≤ (∅ : Finset V).card :=
      G.localMetricDim_le_localAdjMetricDim.trans
        (SimpleGraph.localAdjMetricDim_le_of_isLocalAdjMetricGenerator hS)
    simpa [h0] using hle

/-- On a finite graph, `G.cliqueNum < k` is equivalent to `G.CliqueFree k`. -/
theorem cliqueNum_lt_iff_cliqueFree [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.cliqueNum < k ↔ G.CliqueFree k := by
  constructor
  · intro hlt t ht
    have hle : k ≤ G.cliqueNum := ht.card_eq ▸ ht.isClique.card_le_cliqueNum
    omega
  · intro hcf
    by_contra hge
    push Not at hge
    obtain ⟨t, ht⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨s, hst, hscard⟩ := Finset.exists_subset_card_eq (ht.card_eq.symm ▸ hge)
    exact hcf s ⟨ht.isClique.subset hst, hscard⟩

/-! ### Open problem and conjecture from Section 1 -/

/-- Problem 1 of Abrishami, Henning, and Tavakoli (2022), as cited in `arXiv:2506.00414`
(`\label{con1}`, `Local-metric-dimension_GKL_.tex:76-80`):
whether every connected planar graph `G` with `n(G) ≥ 2` satisfies
`dim_l(G) ≤ ⌈(n(G) + 1) / 2⌉`. Note that `⌈(n + 1) / 2⌉ = ⌊(n + 2) / 2⌋` for `n : ℕ`. -/
def Problem1Bound [Fintype V] (G : SimpleGraph V) : Prop :=
  (G.localMetricDim : ℝ) ≤ (⌈((Fintype.card V : ℝ) + 1) / 2⌉₊ : ℝ)

/-- Definitional expansion of `Problem1Bound`. -/
theorem problem1Bound_def [Fintype V] (G : SimpleGraph V) :
    Problem1Bound G ↔
      (G.localMetricDim : ℝ) ≤ (⌈((Fintype.card V : ℝ) + 1) / 2⌉₊ : ℝ) :=
  Iff.rfl

/-- Natural-number equivalence for `⌈(n + 1) / 2⌉`: `(n + 2) / 2` in integer division. -/
theorem natCeil_add_one_div_two (n : ℕ) :
    ⌈((n : ℝ) + 1) / 2⌉₊ = (n + 2) / 2 := by
  rw [Nat.ceil_eq_iff (by omega : (n + 2) / 2 ≠ 0)]
  constructor
  · have h : (n + 2) / 2 - 1 = n / 2 := by omega
    rw [h]
    have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  · have h2 : n + 1 ≤ 2 * ((n + 2) / 2) := by omega
    have h2r : (n : ℝ) + 1 ≤ 2 * (((n + 2) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith

/-- Natural-number characterization of `Problem1Bound`. -/
theorem problem1Bound_iff_nat [Fintype V] (G : SimpleGraph V) :
    Problem1Bound G ↔ G.localMetricDim ≤ (Fintype.card V + 2) / 2 := by
  rw [problem1Bound_def, natCeil_add_one_div_two]
  exact Nat.cast_le

/-- Conjecture 2 of Ghalavand, Henning, and Tavakoli (2023), as cited in `arXiv:2506.00414`
(`\label{con2}`, `Local-metric-dimension_GKL_.tex:86-90`):
for a connected graph `G` with `n(G) ≥ ω(G) + 1 ≥ 4`,
`dim_l(G) ≤ ((ω(G) - 2) / (ω(G) - 1)) * n(G)`. -/
def Conjecture2Bound [Fintype V] (G : SimpleGraph V) : Prop :=
  (G.localMetricDim : ℝ) ≤
    (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1)) * (Fintype.card V : ℝ)

/-- Definitional expansion of `Conjecture2Bound`. -/
theorem conjecture2Bound_def [Fintype V] (G : SimpleGraph V) :
    Conjecture2Bound G ↔
      (G.localMetricDim : ℝ) ≤
        (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1)) * (Fintype.card V : ℝ) :=
  Iff.rfl

/-- Full statement of Problem 1 (Abrishami et al.) on a given universe level `u`
(`\label{con1}`, `Local-metric-dimension_GKL_.tex:76-80`). -/
def Problem1Statement.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.Connected → G.IsTopologicallyPlanar → 2 ≤ Fintype.card V → Problem1Bound G

/-- Definitional expansion of `Problem1Statement`. -/
theorem problem1Statement_def.{u} :
    Problem1Statement.{u} ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.Connected → G.IsTopologicallyPlanar → 2 ≤ Fintype.card V → Problem1Bound G :=
  Iff.rfl

/-- Full statement of Conjecture 2 (Ghalavand et al.) on a given universe level `u`
(`\label{con2}`, `Local-metric-dimension_GKL_.tex:86-90`). -/
def Conjecture2Statement.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.Connected → 4 ≤ G.cliqueNum + 1 → G.cliqueNum + 1 ≤ Fintype.card V →
      Conjecture2Bound G

/-- Definitional expansion of `Conjecture2Statement`. -/
theorem conjecture2Statement_def.{u} :
    Conjecture2Statement.{u} ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.Connected → 4 ≤ G.cliqueNum + 1 → G.cliqueNum + 1 ≤ Fintype.card V →
          Conjecture2Bound G :=
  Iff.rfl

end Papers.arxiv_2506_00414
