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

public import PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.CliqueBounds
public import Papers.arxiv_2507_13777.Processes
public import Papers.arxiv_2507_13777.Windmill

/-!
# Main Theorems and Extremal Family (`arXiv:2507.13777`)

This module proves the headline theorems and extremal sharpness results of Ali Ghalavand, Sandi
Klavžar, and Xueliang Li, *"Intertwining local (adjacency) metric dimension with the clique number
of a graph"* (`arXiv:2507.13777v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_13777.floor_clique_ratio_eq_div`,
  `Papers.arxiv_2507_13777.cliqueNum_add_one_le_card_of_not_iso_complete`.
* `Papers.arxiv_2507_13777.localMetricDim_le_floor_half_of_cliqueNum_eq_three`,
  `Papers.arxiv_2507_13777.localAdjMetricDim_le_floor_half_of_cliqueNum_eq_three`,
  `Papers.arxiv_2507_13777.localMetricDim_le_two_thirds_card_of_cliqueNum_eq_four`,
  `Papers.arxiv_2507_13777.localMetricDim_le_floor_two_thirds_of_cliqueNum_eq_four`.
* `Papers.arxiv_2507_13777.localAdjMetricDim_le_clique_ratio_div`,
  `Papers.arxiv_2507_13777.localAdjMetricDim_le_floor_clique_ratio`,
  `Papers.arxiv_2507_13777.localMetricDim_le_clique_ratio_div`,
  `Papers.arxiv_2507_13777.localMetricDim_le_floor_clique_ratio`.
* `Papers.arxiv_2507_13777.windmillCliqueGraph_satisfies_main_hypotheses`,
  `Papers.arxiv_2507_13777.windmillCliqueGraph_attains_clique_ratio_bound`,
  `Papers.arxiv_2507_13777.exists_infinitely_many_attaining_clique_ratio_bound`.

## Source correspondence

* `metric-dimension-GKL__18_7_2025_.tex` (`arXiv:2507.13777v1`):
  * Abstract (`G \not\cong K_{n(G)}` and `\omega(G) \geq 3`):
    `cliqueNum_add_one_le_card_of_not_iso_complete`.
  * Section 1, Eq. `\eqref{eq:the-key-one}` (lines 76–79):
    `SimpleGraph.localMetricDim_le_localAdjMetricDim` (reused from
    `PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Basic`).
  * Section 1, Conjecture 1.1 (`\label{con}`, lines 88–91):
    `localMetricDim_le_clique_ratio_div`, `localMetricDim_le_floor_clique_ratio`.
  * Section 1, Theorem 1.2 (`\label{rth1}`, lines 99–101):
    `SimpleGraph.localMetricDim_le_half_card_of_cliqueNum_eq_three` and
    `localMetricDim_le_floor_half_of_cliqueNum_eq_three`.
  * Section 1, Theorem 1.3 (`\label{rth2}`, lines 105–107):
    `SimpleGraph.localAdjMetricDim_le_half_card_of_cliqueNum_eq_three` and
    `localAdjMetricDim_le_floor_half_of_cliqueNum_eq_three`.
  * Section 1, Theorem 1.4 (`\label{rth3}`, lines 111–113):
    `localMetricDim_le_two_thirds_card_of_cliqueNum_eq_four`,
    `localMetricDim_le_floor_two_thirds_of_cliqueNum_eq_four`.
  * Section 1, Theorem 1.5 (`\label{3th}`, lines 117–122) & Section 2 (lines 352–356):
    `localAdjMetricDim_le_clique_ratio_div`, `localAdjMetricDim_le_floor_clique_ratio`.
  * Section 1, lines 124–128 (extremal windmill family `G_{t, \omega}`):
    `windmillCliqueGraph_satisfies_main_hypotheses`,
    `windmillCliqueGraph_attains_clique_ratio_bound`,
    `exists_infinitely_many_attaining_clique_ratio_bound`.

## Formalization Notes

None in this module (lines 124–125 boundary at `ω = 2` is handled in
`Papers.arxiv_2507_13777.Windmill`, and Section 2 procedural errata in
`Papers.arxiv_2507_13777.Counterexamples`).
-/

public section

namespace Papers.arxiv_2507_13777

open SimpleGraph

/-! ### Arithmetic floor bridge and non-completeness characterization -/

/-- For integers `ω ≥ 2` and `n : ℕ`, the real floor `⌊((ω - 2) / (ω - 1)) * n⌋₊` coincides
with integer division `(ω - 2) * n / (ω - 1)`. -/
theorem floor_clique_ratio_eq_div {ω n : ℕ} (hω : 2 ≤ ω) :
    Nat.floor (((ω : ℝ) - 2) / ((ω : ℝ) - 1) * (n : ℝ)) = (ω - 2) * n / (ω - 1) := by
  let q : ℕ := (ω - 2) * n / (ω - 1)
  have hpos : 0 < ω - 1 := by omega
  have hmod : (ω - 2) * n % (ω - 1) < ω - 1 := Nat.mod_lt _ hpos
  have hdiv_eq : (ω - 1) * q + (ω - 2) * n % (ω - 1) = (ω - 2) * n := Nat.div_add_mod _ _
  have hmul_le : q * (ω - 1) ≤ (ω - 2) * n := Nat.div_mul_le_self _ _
  have hlt_mul : (ω - 2) * n < (q + 1) * (ω - 1) := by
    calc (ω - 2) * n = (ω - 1) * q + (ω - 2) * n % (ω - 1) := hdiv_eq.symm
      _ < (ω - 1) * q + (ω - 1) := Nat.add_lt_add_left hmod _
      _ = (q + 1) * (ω - 1) := by ring
  have hw2 : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  have hw1_pos : (0 : ℝ) < (ω : ℝ) - 1 := by linarith
  have hmul_leR : ((q * (ω - 1) : ℕ) : ℝ) ≤ (((ω - 2) * n : ℕ) : ℝ) :=
    Nat.cast_le.mpr hmul_le
  have hlt_mulR : (((ω - 2) * n : ℕ) : ℝ) < (((q + 1) * (ω - 1) : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hlt_mul
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hω] at hmul_leR
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hω,
    Nat.cast_sub (by omega)] at hlt_mulR
  simp only [Nat.cast_one, Nat.cast_ofNat] at hmul_leR hlt_mulR
  have hr_nonneg : 0 ≤ ((ω : ℝ) - 2) / ((ω : ℝ) - 1) * (n : ℝ) :=
    mul_nonneg (div_nonneg (by linarith) hw1_pos.le) (Nat.cast_nonneg n)
  refine (Nat.floor_eq_iff hr_nonneg).mpr ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hw1_pos]; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hw1_pos]; linarith

/-- Any finite graph `G` not isomorphic to the complete graph on `Fintype.card V` vertices
satisfies `G.cliqueNum + 1 ≤ Fintype.card V`. -/
theorem cliqueNum_add_one_le_card_of_not_iso_complete {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hnot : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))) :
    G.cliqueNum + 1 ≤ Fintype.card V := by
  classical
  by_contra! hgt
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hle : s.card ≤ Fintype.card V := Finset.card_le_univ s
  have heq : s.card = Fintype.card V := by rw [hs.card_eq] at hle ⊢; omega
  have huniv : s = Finset.univ := Finset.eq_univ_of_card s heq
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine hnot ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro u v
      change (⊤ : SimpleGraph (Fin (Fintype.card V))).Adj (e u) (e v) ↔ G.Adj u v
      rw [top_adj, e.injective.ne_iff]
      refine ⟨fun huv ↦ hs.isClique (huniv ▸ Finset.mem_univ u)
        (huniv ▸ Finset.mem_univ v) huv, fun huv ↦ huv.ne⟩
  }⟩

/-! ### Small clique-number bounds (`ω = 3` and `ω = 4`) -/

/-- For any finite connected graph `G` with `Fintype.card V ≥ 4` and `G.cliqueNum = 3`,
`G.localMetricDim ≤ ⌊(1 / 2 : ℝ) * Fintype.card V⌋₊`. -/
theorem localMetricDim_le_floor_half_of_cliqueNum_eq_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) (hω : G.cliqueNum = 3) :
    G.localMetricDim ≤ Nat.floor ((1 / 2 : ℝ) * (Fintype.card V : ℝ)) := by
  have hdiv := localMetricDim_le_half_card_of_cliqueNum_eq_three G hconn hn hω
  have hfl := floor_clique_ratio_eq_div (ω := 3) (n := Fintype.card V) (by omega)
  norm_num at hfl
  omega

/-- For any finite connected graph `G` with `Fintype.card V ≥ 4` and `G.cliqueNum = 3`,
`G.localAdjMetricDim ≤ ⌊(1 / 2 : ℝ) * Fintype.card V⌋₊`. -/
theorem localAdjMetricDim_le_floor_half_of_cliqueNum_eq_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 4 ≤ Fintype.card V) (hω : G.cliqueNum = 3) :
    G.localAdjMetricDim ≤ Nat.floor ((1 / 2 : ℝ) * (Fintype.card V : ℝ)) := by
  have hdiv := localAdjMetricDim_le_half_card_of_cliqueNum_eq_three G hconn hn hω
  have hfl := floor_clique_ratio_eq_div (ω := 3) (n := Fintype.card V) (by omega)
  norm_num at hfl
  omega

/-- For any finite connected graph `G` with `Fintype.card V ≥ 5` and `G.cliqueNum = 4`,
`G.localMetricDim ≤ 2 * Fintype.card V / 3`. -/
theorem localMetricDim_le_two_thirds_card_of_cliqueNum_eq_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 5 ≤ Fintype.card V) (hω : G.cliqueNum = 4) :
    G.localMetricDim ≤ 2 * Fintype.card V / 3 := by
  obtain ⟨S, hS_gen, hS_mul, -⟩ :=
    exists_finset_isLocalAdjMetricGenerator_of_four_le_cliqueNum hconn (by omega) (by omega)
  rw [hω] at hS_mul
  have hdim : G.localAdjMetricDim ≤ S.card :=
    localAdjMetricDim_le_of_isLocalAdjMetricGenerator hS_gen
  refine G.localMetricDim_le_localAdjMetricDim.trans (hdim.trans ?_)
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- For any finite connected graph `G` with `Fintype.card V ≥ 5` and `G.cliqueNum = 4`,
`G.localMetricDim ≤ ⌊(2 / 3 : ℝ) * Fintype.card V⌋₊`. -/
theorem localMetricDim_le_floor_two_thirds_of_cliqueNum_eq_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 5 ≤ Fintype.card V) (hω : G.cliqueNum = 4) :
    G.localMetricDim ≤ Nat.floor ((2 / 3 : ℝ) * (Fintype.card V : ℝ)) := by
  have hdiv := localMetricDim_le_two_thirds_card_of_cliqueNum_eq_four hconn hn hω
  have hfl := floor_clique_ratio_eq_div (ω := 4) (n := Fintype.card V) (by omega)
  norm_num at hfl
  omega

/-! ### General clique-number upper bounds for `dim_{A,l}` and `dim_l` -/

/-- For every finite connected graph `G` satisfying `n(G) ≥ ω(G) + 1 ≥ 4`,
`G.localAdjMetricDim ≤ (G.cliqueNum - 2) * Fintype.card V / (G.cliqueNum - 1)`. -/
theorem localAdjMetricDim_le_clique_ratio_div {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hω : 3 ≤ G.cliqueNum)
    (hn : G.cliqueNum + 1 ≤ Fintype.card V) :
    G.localAdjMetricDim ≤ (G.cliqueNum - 2) * Fintype.card V / (G.cliqueNum - 1) := by
  by_cases h3 : G.cliqueNum = 3
  · have hdiv := localAdjMetricDim_le_half_card_of_cliqueNum_eq_three G hconn (by omega) h3
    simpa [h3] using hdiv
  · obtain ⟨S, hS_gen, hS_mul, -⟩ :=
      exists_finset_isLocalAdjMetricGenerator_of_four_le_cliqueNum hconn (by omega) hn
    have hdim : G.localAdjMetricDim ≤ S.card :=
      localAdjMetricDim_le_of_isLocalAdjMetricGenerator hS_gen
    refine hdim.trans ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)
    calc S.card * (G.cliqueNum - 1) = (G.cliqueNum - 1) * S.card := Nat.mul_comm _ _
      _ ≤ (G.cliqueNum - 2) * Fintype.card V := hS_mul

/-- For every finite connected graph `G` satisfying `n(G) ≥ ω(G) + 1 ≥ 4`,
`G.localAdjMetricDim ≤ ⌊((G.cliqueNum - 2) / (G.cliqueNum - 1)) * Fintype.card V⌋₊`. -/
theorem localAdjMetricDim_le_floor_clique_ratio {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hω : 3 ≤ G.cliqueNum)
    (hn : G.cliqueNum + 1 ≤ Fintype.card V) :
    G.localAdjMetricDim ≤
      Nat.floor (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1) * (Fintype.card V : ℝ)) := by
  rw [floor_clique_ratio_eq_div (by omega)]
  exact localAdjMetricDim_le_clique_ratio_div hconn hω hn

/-- For every finite connected graph `G` satisfying `n(G) ≥ ω(G) + 1 ≥ 4`,
`G.localMetricDim ≤ (G.cliqueNum - 2) * Fintype.card V / (G.cliqueNum - 1)`. -/
theorem localMetricDim_le_clique_ratio_div {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hω : 3 ≤ G.cliqueNum)
    (hn : G.cliqueNum + 1 ≤ Fintype.card V) :
    G.localMetricDim ≤ (G.cliqueNum - 2) * Fintype.card V / (G.cliqueNum - 1) :=
  G.localMetricDim_le_localAdjMetricDim.trans
    (localAdjMetricDim_le_clique_ratio_div hconn hω hn)

/-- For every finite connected graph `G` satisfying `n(G) ≥ ω(G) + 1 ≥ 4`,
`G.localMetricDim ≤ ⌊((G.cliqueNum - 2) / (G.cliqueNum - 1)) * Fintype.card V⌋₊`. -/
theorem localMetricDim_le_floor_clique_ratio {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hω : 3 ≤ G.cliqueNum)
    (hn : G.cliqueNum + 1 ≤ Fintype.card V) :
    G.localMetricDim ≤
      Nat.floor (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1) * (Fintype.card V : ℝ)) :=
  G.localMetricDim_le_localAdjMetricDim.trans
    (localAdjMetricDim_le_floor_clique_ratio hconn hω hn)

/-! ### Extremal sharpness family `G_{t, ω}` (`t ≥ 2`, `ω ≥ 3`) -/

/-- For all `t ≥ 2` and `ω ≥ 3`, `windmillCliqueGraph t ω` satisfies all standing and explicit
hypotheses (`G.Connected`, `3 ≤ G.cliqueNum`, and `G.cliqueNum + 1 ≤ n(G)`). -/
theorem windmillCliqueGraph_satisfies_main_hypotheses {t ω : ℕ} (ht : 2 ≤ t) (hω : 3 ≤ ω) :
    (windmillCliqueGraph t ω).Connected ∧ 3 ≤ (windmillCliqueGraph t ω).cliqueNum ∧
      (windmillCliqueGraph t ω).cliqueNum + 1 ≤
        Fintype.card (Option (Fin t × Fin (ω - 1))) := by
  have hcl := cliqueNum_windmillCliqueGraph (t := t) (ω := ω) (by omega) (by omega)
  have hcard := card_windmillCliqueGraph t ω
  have hle : ω + 1 ≤ t * (ω - 1) + 1 := by
    have : 2 * (ω - 1) ≤ t * (ω - 1) := Nat.mul_le_mul_right _ ht
    omega
  exact ⟨connected_windmillCliqueGraph t ω, by omega, by omega⟩

/-- For all `t ≥ 2` and `ω ≥ 3`, `windmillCliqueGraph t ω` attains exact equality `t * (ω - 2)`
in both `localAdjMetricDim` and `localMetricDim` upper bounds. -/
theorem windmillCliqueGraph_attains_clique_ratio_bound {t ω : ℕ} (ht : 2 ≤ t) (hω : 3 ≤ ω) :
    let G := windmillCliqueGraph t ω
    G.localAdjMetricDim = Nat.floor (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1) *
        (Fintype.card (Option (Fin t × Fin (ω - 1))) : ℝ)) ∧
      G.localMetricDim = Nat.floor (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1) *
        (Fintype.card (Option (Fin t × Fin (ω - 1))) : ℝ)) ∧
      G.localAdjMetricDim = t * (ω - 2) ∧ G.localMetricDim = t * (ω - 2) := by
  intro G
  have hcl : G.cliqueNum = ω := cliqueNum_windmillCliqueGraph (by omega) (by omega)
  have hcard := card_windmillCliqueGraph t ω
  have hfl : Nat.floor (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1) *
        (Fintype.card (Option (Fin t × Fin (ω - 1))) : ℝ)) = t * (ω - 2) := by
    rw [hcl, hcard, floor_clique_ratio_eq_div (by omega), windmillCliqueGraph_bound_eq (by omega)]
  have hadj := localAdjMetricDim_windmillCliqueGraph ht hω
  have hloc := localMetricDim_windmillCliqueGraph ht hω
  exact ⟨hadj.trans hfl.symm, hloc.trans hfl.symm, hadj, hloc⟩

/-- For every threshold `N : ℕ` and clique number `ω ≥ 3`, there exists a finite connected graph
on at least `N` vertices with `G.cliqueNum = ω`, `n(G) ≥ ω + 1`, and simultaneous equality in
both the `dim_{A,l}` and `dim_l` upper bounds. -/
theorem exists_infinitely_many_attaining_clique_ratio_bound (N ω : ℕ) (hω : 3 ≤ ω) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      N ≤ Fintype.card V ∧ G.Connected ∧ G.cliqueNum = ω ∧
        G.cliqueNum + 1 ≤ Fintype.card V ∧
        G.localAdjMetricDim =
          Nat.floor (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1) * (Fintype.card V : ℝ)) ∧
        G.localMetricDim =
          Nat.floor (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1) * (Fintype.card V : ℝ)) := by
  let t : ℕ := max 2 N
  have ht : 2 ≤ t := le_max_left 2 N
  have htN : N ≤ t := le_max_right 2 N
  have hcard_ge : N ≤ t * (ω - 1) + 1 := by
    have : t ≤ t * (ω - 1) := Nat.le_mul_of_pos_right t (by omega)
    omega
  obtain ⟨hconn, -, hn⟩ := windmillCliqueGraph_satisfies_main_hypotheses ht hω
  obtain ⟨heq1, heq2, -, -⟩ := windmillCliqueGraph_attains_clique_ratio_bound ht hω
  exact ⟨Option (Fin t × Fin (ω - 1)), inferInstance, windmillCliqueGraph t ω,
    by rw [card_windmillCliqueGraph]; exact hcard_ge,
    hconn, cliqueNum_windmillCliqueGraph (by omega) (by omega), hn, heq1, heq2⟩

end Papers.arxiv_2507_13777
