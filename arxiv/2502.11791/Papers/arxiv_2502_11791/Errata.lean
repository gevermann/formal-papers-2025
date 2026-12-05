module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, Peter F. Stadler,
   "Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs",
   arXiv:2502.11791, https://arxiv.org/abs/2502.11791. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11791.StructuralDecomp

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Counterexamples and Source Discrepancies for `arXiv:2502.11791`

Formalizes compiling counterexamples on genuine canonical `Digraph` and `SimpleGraph` carriers
(satisfying all standing hypotheses of the paper) for the five statement/proof/figure discrepancies
identified in Korchmaros and Stadler, *Forbidden configurations and dominating bicliques in
undirected 2-quasi best match graphs* (`arXiv:2502.11791`), under standard Lean axioms:

1. **Proposition 1.1 (`\label{pro23112025}`, L124–125)**:
   the printed condition `(N1)` duplicates `$u \notin N^+(v),\, u \notin N^+(v)$`; witnessed
   falsified under the literal duplicated premise by `p4QBMG 0` at `u = 2, v = 1`.
2. **Proposition 3.8 / Figure `fig:c4`(a) (`\label{thm:C4-cases}`, L557–643, L680–683)**:
   `figC4PanelDigraph` formalizes all four TikZ panels of Figure `fig:c4`(a) with arbitrary
   subsets of their optional dashed edges; proves that `c4QBMG 4` is non-isomorphic to every such
   realization, while Panel 1 (base) ≅ Panel 3 (base) and Panel 2 (+ North) ≅ Panel 3 (+ North),
   and invalid optional combinations violate `(N2)`.
3. **Theorem 4.1, Theorem 4.3, Corollary
   4.5**:
   `twoK2Digraph` (`K_2 ⊔ K_2`) is a non-degenerate disconnected `2qBMG` admitting a consistent
   orientation (`(*)`) yet failing `IsKPlusSGraph` and having no dominating biclique, while
   `(⊥ : Digraph Unit)` (`K_1`) has no biclique set.
4. **Proof of Theorem 4.3 (L720)**:
   `c4QBMG 9` (`K_{2,2}`) is a bi-transitive bipartite `2qBMG` admitting the cyclic orientation
   `c4CyclicOrientation` (`0 → 1 → 2 → 3 → 0`), showing that consistency is required for
   acyclicity.
5. **Lemma 4.4 and Corollary 4.5
   (`\label{cor:consistent_orientation}`, L723–740)**:
   `d3Digraph` refutes the proof assertion that every orientation under `(*)` is consistent;
   `d4Digraph` (`Fin 4`) and the explicit `7`-leaf color-sink-free `2-BMG` `d7Digraph`
   (realized directly by the `12`-vertex rooted phylogenetic tree `d7Tree`) are connected `2qBMG`s
   satisfying `(*)` with zero consistent orientations.

## Main declarations

- `prop11_printed_n1_counterexample`
- `figC4PanelArcs`, `figC4PanelDigraph`, `c4QBMG_four_not_iso_figC4Panel`,
  `figC4Panel_isomorphisms_and_non2qbmg`
- `twoK2Digraph`, `twoK2Digraph_counterexample`, `singleton_bot_counterexample`
- `c4CyclicOrientation`, `proof_thm43_cyclic_orientation_counterexample`
- `d3Digraph`, `d3NonConsOrientation`, `proof_lem44_nonconsistent_orientation_counterexample`,
  `d4Digraph`, `lem44_cor45_fin4_no_consistent_orientation`,
  `d7Coloring`, `d7Digraph`, `d7Tree`, `d7Digraph_isBMG`,
  `lem44_cor45_fin7_bmg_no_consistent_orientation`

## Source correspondence

- `\label{pro23112025}`, `\label{cor:consistent_orientation}`
  in `arXiv:2502.11791`.
-/

@[expose] public section

namespace Papers.arxiv_2502_11791

/-! ### 1. Computable Finite Helpers for Explicit Digraphs -/

section FiniteHelpers

private def isProperTwoColoringFinBool {n : ℕ} (D : Digraph (Fin n)) (σ : Fin n → Bool)
    [DecidableRel D.Adj] : Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    if D.Adj u v then σ u != σ v else true

private lemma isProperTwoColoringFinBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n))
    (σ : Fin n → Bool) [DecidableRel D.Adj] :
    isProperTwoColoringFinBool D σ = true ↔ IsProperTwoColoring D σ := by
  simp only [isProperTwoColoringFinBool, List.all_eq_true, List.mem_finRange, true_implies,
    isProperTwoColoring_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h u v ↦ ?_⟩
  · have h1 := h u v
    simp only [huv, ↓reduceIte, bne_iff_ne] at h1
    exact h1
  · split_ifs with huv
    · exact bne_iff_ne.mpr (h huv)
    · rfl

private def isN1FreeFinBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] : Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun t ↦
    if D.Adj u t && u != t then
      (List.finRange n).all fun w ↦
        if D.Adj t w && t != w && u != w then
          (List.finRange n).all fun v ↦
            !(decide (D.Adj v w) && (u != v) && (t != v) && (w != v) &&
              !decide (D.Adj u v) && !decide (D.Adj v u))
        else true
    else true

private lemma isN1FreeFinBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (hloop : D.IsLoopless) :
    isN1FreeFinBool D = true ↔ IsN1Free D := by
  rw [isN1Free_iff_not_hasN1Config_of_isLoopless hloop]
  simp only [isN1FreeFinBool, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h u t w v
    rw [hasN1Config_iff]
    rintro ⟨hnodup, huv, hvu, hut, hvw, htw⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnodup
    have h1 := h u t
    have hut_cond : (decide (D.Adj u t) && u != t) = true := by
      simp [hut, hnodup.1.1]
    simp only [hut_cond, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at h1
    have h2 := h1 w
    have htw_cond : (decide (D.Adj t w) && t != w && u != w) = true := by
      simp [htw, hnodup.2.1.1, hnodup.1.2.1]
    simp only [htw_cond, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at h2
    have h3 := h2 v
    have h_uv : (u != v) = true := bne_iff_ne.mpr hnodup.1.2.2
    have h_tv : (t != v) = true := bne_iff_ne.mpr hnodup.2.1.2
    have h_wv : (w != v) = true := bne_iff_ne.mpr hnodup.2.2.1
    simp only [hvw, decide_true, h_uv, h_tv, h_wv, huv, decide_false, Bool.not_false, hvu] at h3
    simp at h3
  · intro h u t
    split_ifs with h1
    · rw [List.all_eq_true]; intro w _
      split_ifs with h2
      · rw [List.all_eq_true]; intro v _
        rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff,
          Bool.and_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
        by_contra hcon
        simp only [not_or, Bool.not_eq_false, Bool.not_eq_true', decide_eq_false_iff_not,
          bne_iff_ne, ne_eq] at hcon
        rcases hcon with ⟨⟨⟨⟨⟨hvw_d, huv⟩, htv⟩, hwv⟩, hnuv⟩, hnvu⟩
        have hvw : D.Adj v w := of_not_not hvw_d
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h1 h2
        have hnodup : [u, t, w, v].Nodup := by
          simp [h1.2, h2.2, huv, h2.1.2, htv, hwv]
        exact h u t w v (hasN1Config_iff.mpr ⟨hnodup, hnuv, hnvu, h1.1, hvw, h2.1.1⟩)
      · rfl
    · rfl

private def isBiTransitiveFinBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] : Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    if D.Adj u v then
      (List.finRange n).all fun w ↦
        if D.Adj v w then
          (List.finRange n).all fun t ↦ if D.Adj w t then decide (D.Adj u t) else true
        else true
    else true

private lemma isBiTransitiveFinBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n))
    [DecidableRel D.Adj] :
    isBiTransitiveFinBool D = true ↔ IsBiTransitive D := by
  rw [isBiTransitive_iff]
  simp only [isBiTransitiveFinBool, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h u v w t huv hvw hwt
    have h1 := h u v
    simp only [huv, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at h1
    have h2 := h1 w
    simp only [hvw, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at h2
    have h3 := h2 t
    simp only [hwt, ↓reduceIte, decide_eq_true_eq] at h3
    exact h3
  · intro h u v
    split_ifs with huv
    · rw [List.all_eq_true]; intro w _
      split_ifs with hvw
      · rw [List.all_eq_true]; intro t _
        split_ifs with hwt
        · exact decide_eq_true (h huv hvw hwt)
        · rfl
      · rfl
    · rfl

private def hasNestedOutNeighborsFinBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    if u != v && (List.finRange n).any fun w ↦ decide (D.Adj u w && D.Adj v w) then
      (List.finRange n).all (fun z ↦ !decide (D.Adj u z) || decide (D.Adj v z)) ||
        (List.finRange n).all (fun z ↦ !decide (D.Adj v z) || decide (D.Adj u z))
    else true

private lemma hasNestedOutNeighborsFinBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n))
    [DecidableRel D.Adj] :
    hasNestedOutNeighborsFinBool D = true ↔ HasNestedOutNeighbors D := by
  rw [hasNestedOutNeighbors_def]
  simp only [hasNestedOutNeighborsFinBool, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h u v huv ⟨w, hw1, hw2⟩
    have h1 := h u v
    have hcond : (u != v && (List.finRange n).any fun w ↦ decide (D.Adj u w && D.Adj v w)) =
        true := by
      simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.mem_finRange,
        decide_eq_true_eq, true_and]
      exact ⟨huv, w, hw1, hw2⟩
    simp only [hcond, ↓reduceIte, Bool.or_eq_true, List.all_eq_true, List.mem_finRange,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, true_implies] at h1
    rcases h1 with hsub | hsub
    · exact .inl fun z hz ↦ (hsub z).resolve_left (not_not.mpr hz)
    · exact .inr fun z hz ↦ (hsub z).resolve_left (not_not.mpr hz)
  · intro h u v
    split_ifs with hcond
    · simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.mem_finRange,
        decide_eq_true_eq, true_and] at hcond
      obtain ⟨huv, w, hw1, hw2⟩ := hcond
      simp only [Bool.or_eq_true, List.all_eq_true, List.mem_finRange, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, true_implies]
      rcases h huv ⟨w, hw1, hw2⟩ with hsub | hsub
      · left; intro z
        by_cases hz : D.Adj u z
        · exact .inr (hsub hz)
        · exact .inl hz
      · right; intro z
        by_cases hz : D.Adj v z
        · exact .inr (hsub hz)
        · exact .inl hz
    · rfl

private lemma isTwoQBMG_of_finChecks {n : ℕ} (hpos : 0 < n) (D : Digraph (Fin n))
    (σ : Fin n → Bool) [DecidableRel D.Adj]
    (hc : isProperTwoColoringFinBool D σ = true)
    (hn1 : isN1FreeFinBool D = true)
    (hn2 : isBiTransitiveFinBool D = true)
    (hn3 : hasNestedOutNeighborsFinBool D = true) : IsTwoQBMG D := by
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  have hσ := (isProperTwoColoringFinBool_eq_true_iff D σ).mp hc
  exact isTwoQBMG_iff.mpr ⟨⟨σ, hσ⟩,
    (isN1FreeFinBool_eq_true_iff D hσ.isLoopless).mp hn1,
    (isBiTransitiveFinBool_eq_true_iff D).mp hn2,
    (hasNestedOutNeighborsFinBool_eq_true_iff D).mp hn3⟩

private lemma isDigraphOrientation_fin {n : ℕ} {Γ D : Digraph (Fin n)}
    (hloop : D.IsLoopless)
    (hle : ∀ u v : Fin n, Γ.Adj u v → D.Adj u v)
    (hor : ∀ u v : Fin n, ¬ (Γ.Adj u v ∧ Γ.Adj v u))
    (hasym : ∀ u v : Fin n, D.Adj u v → ¬ D.Adj v u → Γ.Adj u v)
    (hsym : ∀ u v : Fin n, D.Adj u v → D.Adj v u → Γ.Adj u v ∨ Γ.Adj v u) :
    IsDigraphOrientation Γ D :=
  (isDigraphOrientation_iff_arcs hloop).mpr
    ⟨fun _ _ h ↦ hle _ _ h, Digraph.isOriented_iff.mpr fun _ _ h1 h2 ↦ hor _ _ ⟨h1, h2⟩,
      hasym, hsym⟩

private lemma connected_fin_of_reach0 {n : ℕ} (hpos : 0 < n) (D : Digraph (Fin n))
    (hreach : ∀ u : Fin n, D.toSimpleGraphInclusive.Reachable ⟨0, hpos⟩ u) :
    D.toSimpleGraphInclusive.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

end FiniteHelpers

/-! ### 2. Proposition 1.1: Duplicated `(N1)` Condition -/

section Prop11Erratum

/-- Under the asymmetrically duplicated premise `u ∉ N^+(v)` (omitting `v ∉ N^+(u)`) in `(N1)`,
the canonical `2qBMG` `p4QBMG 0` (`1→0, 2→1, 2→3`) fails disjointness at `u = 2, v = 1`: `2 ≠ 1`
and `2 ∉ N^+(1)`, yet `0 ∈ N^+(1) ∩ N^+(N^+(2))`. -/
theorem prop11_printed_n1_counterexample :
    IsTwoQBMG (p4QBMG 0) ∧
      ∃ u v : Fin 4, u ≠ v ∧ u ∉ (p4QBMG 0).outNeighborSet v ∧
        ((p4QBMG 0).outNeighborSet v ∩
          ⋃ t ∈ (p4QBMG 0).outNeighborSet u, (p4QBMG 0).outNeighborSet t).Nonempty := by
  let decP4 : DecidableRel (p4QBMG 0).Adj :=
    fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ p4Arcs 0))
  refine ⟨isTwoQBMG_p4QBMG 0, 2, 1, by decide, ?_, 0, ?_, ?_⟩
  · change ¬ (p4QBMG 0).Adj 1 2
    decide
  · change (p4QBMG 0).Adj 1 0
    decide
  · exact Set.mem_iUnion₂.mpr ⟨1, show (p4QBMG 0).Adj 2 1 by decide,
      show (p4QBMG 0).Adj 1 0 by decide⟩

end Prop11Erratum

/-! ### 3. Proposition 3.8 & Figure `fig:c4`(a) -/

section C4FigureErratum

/-- Directed arc list for the four panel diagrams on `C_4` under vertex identification
`0 = a`, `1 = b`, `2 = d`, `3 = c`, where `useN`, `useE`, `useW` toggle the north (`d→c`), east
(`b→d`), and west (`c→a`) dashed optional edges when present in that panel. -/
def figC4PanelArcs (panel : Fin 4) (useN useE useW : Bool) : List (Fin 4 × Fin 4) :=
  match panel with
  | 0 => [(0, 1), (0, 3), (2, 1), (3, 2)] ++
      (if useN then [(2, 3)] else []) ++ (if useE then [(1, 2)] else []) ++
      (if useW then [(3, 0)] else [])
  | 1 => [(0, 1), (3, 0), (2, 1), (3, 2)] ++
      (if useN then [(2, 3)] else []) ++ (if useE then [(1, 2)] else [])
  | 2 => [(1, 0), (3, 0), (2, 1), (3, 2)] ++
      (if useN then [(2, 3)] else []) ++ (if useE then [(1, 2)] else [])
  | 3 => [(0, 1), (1, 0), (0, 3), (3, 0), (1, 2), (2, 1), (2, 3), (3, 2)]

/-- Digraph depicted by panel `panel` on `C_4` with dashed-edge switches `(useN, useE, useW)`. -/
def figC4PanelDigraph (panel : Fin 4) (useN useE useW : Bool) : Digraph (Fin 4) where
  Adj u v := (u, v) ∈ figC4PanelArcs panel useN useE useW

private instance (panel : Fin 4) (useN useE useW : Bool) :
    DecidableRel (figC4PanelDigraph panel useN useE useW).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ figC4PanelArcs panel useN useE useW))

/-- `c4QBMG 4` (`1→0, 1→2, 3→0, 3→2`) is a `2qBMG` on `cycleGraph 4` that is not isomorphic to any
graph depicted by any panel and any subset of optional dashed edges of `figC4PanelDigraph`:
`c4QBMG 4` has no directed `2`-step path `x → y → z`, whereas every panel already contains a
directed `2`-step path among its required arcs. -/
theorem c4QBMG_four_not_iso_figC4Panel :
    IsTwoQBMG (c4QBMG 4) ∧
      (c4QBMG 4).toSimpleGraphInclusive = SimpleGraph.cycleGraph 4 ∧
      ∀ (panel : Fin 4) (useN useE useW : Bool),
        IsEmpty ((c4QBMG 4).Iso (figC4PanelDigraph panel useN useE useW)) := by
  let decC4 : DecidableRel (c4QBMG 4).Adj :=
    fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ c4Arcs 4))
  have hno2 : ¬ ∃ x y z : Fin 4, (c4QBMG 4).Adj x y ∧ (c4QBMG 4).Adj y z := by decide
  have hhas2 : ∀ (panel : Fin 4) (useN useE useW : Bool),
      ∃ x y z : Fin 4, (figC4PanelDigraph panel useN useE useW).Adj x y ∧
        (figC4PanelDigraph panel useN useE useW).Adj y z := by decide
  refine ⟨isTwoQBMG_c4QBMG 4, c4QBMG_toSimpleGraph 4, fun panel useN useE useW ↦ ⟨fun φ ↦ ?_⟩⟩
  obtain ⟨x, y, z, hxy, hyz⟩ := hhas2 panel useN useE useW
  exact hno2 ⟨φ.symm x, φ.symm y, φ.symm z, φ.symm.map_rel_iff.mpr hxy,
    φ.symm.map_rel_iff.mpr hyz⟩

/-- `figC4PanelDigraph` duplicates isomorphism types across panels (panel `0` base ≅ panel `2`
base, both realizing `c4QBMG 0`, and panel `1` + North ≅ panel `2` + North, both realizing
`c4QBMG 3`), while taking both dashed edges in panel `1` or all three in panel `0` fails
`IsTwoQBMG` (violating bi-transitivity). -/
theorem figC4Panel_isomorphisms_and_non2qbmg :
    Nonempty ((figC4PanelDigraph 0 false false false).Iso
        (figC4PanelDigraph 2 false false false)) ∧
      Nonempty ((figC4PanelDigraph 1 true false false).Iso
        (figC4PanelDigraph 2 true false false)) ∧
      ¬ IsTwoQBMG (figC4PanelDigraph 1 true true false) ∧
      ¬ IsTwoQBMG (figC4PanelDigraph 0 true true true) := by
  let e02 : Equiv.Perm (Fin 4) :=
    { toFun := fun i ↦ i - 1
      invFun := fun i ↦ i + 1
      left_inv := fun i ↦ sub_add_cancel i 1
      right_inv := fun i ↦ add_sub_cancel_right i 1 }
  let e12 : Equiv.Perm (Fin 4) :=
    ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
  refine ⟨⟨⟨e02, ?_⟩⟩, ⟨⟨e12, ?_⟩⟩, ?_, ?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> decide
  · intro u v
    fin_cases u <;> fin_cases v <;> decide
  · intro h2q
    have hbi := (isTwoQBMG_iff_loopless_bipartite.mp h2q).2.2.2.1
    exact absurd (hbi.adj_of_path3 (show (figC4PanelDigraph 1 true true false).Adj 0 1 by decide)
      (show (figC4PanelDigraph 1 true true false).Adj 1 2 by decide)
      (show (figC4PanelDigraph 1 true true false).Adj 2 3 by decide)) (by decide)
  · intro h2q
    have hbi := (isTwoQBMG_iff_loopless_bipartite.mp h2q).2.2.2.1
    exact absurd (hbi.adj_of_path3 (show (figC4PanelDigraph 0 true true true).Adj 1 2 by decide)
      (show (figC4PanelDigraph 0 true true true).Adj 2 3 by decide)
      (show (figC4PanelDigraph 0 true true true).Adj 3 0 by decide)) (by decide)

end C4FigureErratum

/-! ### 4. Connectedness & Nontriviality in Theorems 4.1, 4.3, and Corollary 4.5 -/

section ConnectedNontrivialErratum

/-- Disconnected non-degenerate `2qBMG` `K_2 ⊔ K_2` on `Fin 4` with arcs `0 → 1` and `2 → 3`. -/
def twoK2Digraph : Digraph (Fin 4) where
  Adj u v := (u, v) ∈ ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4))

private instance : DecidableRel twoK2Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4))))

private lemma twoK2Digraph_toSimpleGraph_adj (u v : Fin 4) :
    twoK2Digraph.toSimpleGraphInclusive.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, twoK2Digraph]
  fin_cases u <;> fin_cases v <;> decide

/-- The disconnected non-degenerate `2qBMG` `twoK2Digraph` (`K_2 ⊔ K_2`, no isolated vertices)
satisfies `HasDisjointSymmetricPairs` and admits a consistent orientation (itself), yet its
underlying graph is neither `IsKPlusSGraph` nor admits any `IsDominatingBiclique`. -/
theorem twoK2Digraph_counterexample :
    IsTwoQBMG twoK2Digraph ∧
      (∀ v : Fin 4, (twoK2Digraph.toSimpleGraphInclusive.neighborSet v).Nonempty) ∧
      HasDisjointSymmetricPairs twoK2Digraph ∧
      IsConsistentOrientation twoK2Digraph twoK2Digraph ∧
      ¬ IsKPlusSGraph twoK2Digraph.toSimpleGraphInclusive ∧
      ¬ ∃ K : Set (Fin 4), IsDominatingBiclique twoK2Digraph.toSimpleGraphInclusive K := by
  have h2q : IsTwoQBMG twoK2Digraph :=
    isTwoQBMG_of_finChecks (by decide) twoK2Digraph (fun i ↦ decide (i.val % 2 = 0))
      (by decide) (by decide) (by decide) (by decide)
  have hnondeg : ∀ v : Fin 4, (twoK2Digraph.toSimpleGraphInclusive.neighborSet v).Nonempty := by
    intro v
    fin_cases v
    · exact ⟨1, (twoK2Digraph_toSimpleGraph_adj 0 1).mpr (by decide)⟩
    · exact ⟨0, (twoK2Digraph_toSimpleGraph_adj 1 0).mpr (by decide)⟩
    · exact ⟨3, (twoK2Digraph_toSimpleGraph_adj 2 3).mpr (by decide)⟩
    · exact ⟨2, (twoK2Digraph_toSimpleGraph_adj 3 2).mpr (by decide)⟩
  have hor : twoK2Digraph.IsOriented :=
    Digraph.isOriented_iff.mpr fun _ _ h1 h2 ↦
      (by decide : ∀ u v : Fin 4, twoK2Digraph.Adj u v → ¬ twoK2Digraph.Adj v u) _ _ h1 h2
  have hstar : HasDisjointSymmetricPairs twoK2Digraph := by
    rw [hasDisjointSymmetricPairs_iff]
    decide
  have hcons : IsConsistentOrientation twoK2Digraph twoK2Digraph :=
    exists_isConsistentOrientation_of_isOriented hor
  have hadj_pair : ∀ u v : Fin 4, twoK2Digraph.toSimpleGraphInclusive.Adj u v →
      (u ∈ ({0, 1} : Set (Fin 4)) ∧ v ∈ ({0, 1} : Set (Fin 4))) ∨
      (u ∈ ({2, 3} : Set (Fin 4)) ∧ v ∈ ({2, 3} : Set (Fin 4))) := by
    intro u v huv
    rw [twoK2Digraph_toSimpleGraph_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have biclique_sub : ∀ {K : Set (Fin 4)},
      IsBicliqueSet twoK2Digraph.toSimpleGraphInclusive K →
      K ⊆ ({0, 1} : Set (Fin 4)) ∨ K ⊆ ({2, 3} : Set (Fin 4)) := by
    intro K hK
    rw [isBicliqueSet_iff] at hK
    rcases hK with ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, -, hunion, hadj⟩
    have haK : a ∈ K := hunion ▸ .inl ha
    have hbK : b ∈ K := hunion ▸ .inr hb
    have hab : twoK2Digraph.toSimpleGraphInclusive.Adj a b := (hadj a haK b hbK).mpr (.inl ⟨ha, hb⟩)
    have all_cross : ∀ x ∈ K, ∀ y ∈ K,
        (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) →
        twoK2Digraph.toSimpleGraphInclusive.Adj x y := fun x hx y hy hxy ↦ (hadj x hx y hy).mpr hxy
    rcases hadj_pair a b hab with ⟨ha01, hb01⟩ | ⟨ha23, hb23⟩
    · left
      intro x hx
      rcases hunion ▸ hx with hxA | hxB
      · have hxb := all_cross x hx b hbK (.inl ⟨hxA, hb⟩)
        rcases hadj_pair x b hxb with ⟨hx01, _⟩ | ⟨_, hb23⟩
        · exact hx01
        · rcases hb01 with rfl | rfl <;> simp at hb23
      · have hxa := all_cross x hx a haK (.inr ⟨hxB, ha⟩)
        rcases hadj_pair x a hxa with ⟨hx01, _⟩ | ⟨_, ha23⟩
        · exact hx01
        · rcases ha01 with rfl | rfl <;> simp at ha23
    · right
      intro x hx
      rcases hunion ▸ hx with hxA | hxB
      · have hxb := all_cross x hx b hbK (.inl ⟨hxA, hb⟩)
        rcases hadj_pair x b hxb with ⟨_, hb01⟩ | ⟨hx23, _⟩
        · rcases hb23 with rfl | rfl <;> simp at hb01
        · exact hx23
      · have hxa := all_cross x hx a haK (.inr ⟨hxB, ha⟩)
        rcases hadj_pair x a hxa with ⟨_, ha01⟩ | ⟨hx23, _⟩
        · rcases ha23 with rfl | rfl <;> simp at ha01
        · exact hx23
  have hnot_kps : ¬ IsKPlusSGraph twoK2Digraph.toSimpleGraphInclusive := by
    rw [isKPlusSGraph_iff]
    rintro ⟨-, ⟨v, hv⟩ | ⟨K, S, hKS⟩⟩
    · obtain ⟨w, hw⟩ := hnondeg v
      rw [hv] at hw
      exact hw
    · rw [hasBicliqueStablePartition_iff] at hKS
      rcases hKS with ⟨-, hunion, hK, hS⟩
      have hadj01 : twoK2Digraph.toSimpleGraphInclusive.Adj 0 1 :=
        (twoK2Digraph_toSimpleGraph_adj 0 1).mpr (by decide)
      have hadj23 : twoK2Digraph.toSimpleGraphInclusive.Adj 2 3 :=
        (twoK2Digraph_toSimpleGraph_adj 2 3).mpr (by decide)
      rcases biclique_sub hK with hsub | hsub
      · have h2 : (2 : Fin 4) ∈ S :=
          (hunion ▸ Set.mem_univ 2).resolve_left fun h2K ↦ by simpa using hsub h2K
        have h3 : (3 : Fin 4) ∈ S :=
          (hunion ▸ Set.mem_univ 3).resolve_left fun h3K ↦ by simpa using hsub h3K
        exact hS h2 h3 (by decide) hadj23
      · have h0 : (0 : Fin 4) ∈ S :=
          (hunion ▸ Set.mem_univ 0).resolve_left fun h0K ↦ by simpa using hsub h0K
        have h1 : (1 : Fin 4) ∈ S :=
          (hunion ▸ Set.mem_univ 1).resolve_left fun h1K ↦ by simpa using hsub h1K
        exact hS h0 h1 (by decide) hadj01
  have hnot_dom : ¬ ∃ K : Set (Fin 4),
      IsDominatingBiclique twoK2Digraph.toSimpleGraphInclusive K := by
    rintro ⟨K, hdom⟩
    rw [isDominatingBiclique_iff] at hdom
    rcases biclique_sub hdom.1 with hsub | hsub
    · have h2n : (2 : Fin 4) ∉ K := fun h2K ↦ by simpa using hsub h2K
      obtain ⟨w, hwK, h2w⟩ := hdom.2 2 h2n
      rcases hadj_pair 2 w h2w with ⟨h2, _⟩ | ⟨_, hw23⟩
      · simp at h2
      · have hw01 := hsub hwK
        rcases hw23 with rfl | rfl <;> simp at hw01
    · have h0n : (0 : Fin 4) ∉ K := fun h0K ↦ by simpa using hsub h0K
      obtain ⟨w, hwK, h0w⟩ := hdom.2 0 h0n
      rcases hadj_pair 0 w h0w with ⟨_, hw01⟩ | ⟨h0, _⟩
      · have hw23 := hsub hwK
        rcases hw01 with rfl | rfl <;> simp at hw23
      · simp at h0
  exact ⟨h2q, hnondeg, hstar, hcons, hnot_kps, hnot_dom⟩

/-- The `1`-vertex connected `2qBMG` `(⊥ : Digraph Unit)` (`K_1`) satisfies connectedness, `(*)`,
and admits a consistent orientation (itself), yet possesses no biclique and hence no dominating
biclique. -/
theorem singleton_bot_counterexample :
    IsTwoQBMG (⊥ : Digraph Unit) ∧
      (⊥ : Digraph Unit).toSimpleGraphInclusive.Connected ∧
      HasDisjointSymmetricPairs (⊥ : Digraph Unit) ∧
      IsConsistentOrientation (⊥ : Digraph Unit) (⊥ : Digraph Unit) ∧
      ¬ ∃ K : Set Unit, IsDominatingBiclique (⊥ : Digraph Unit).toSimpleGraphInclusive K := by
  have h2q : IsTwoQBMG (⊥ : Digraph Unit) := isTwoQBMG_bot
  have hconn : (⊥ : Digraph Unit).toSimpleGraphInclusive.Connected :=
    ⟨fun () () ↦ SimpleGraph.Reachable.refl ()⟩
  have hor : (⊥ : Digraph Unit).IsOriented := Digraph.isOriented_bot
  have hstar : HasDisjointSymmetricPairs (⊥ : Digraph Unit) := by
    rw [hasDisjointSymmetricPairs_iff]
    intro _ _ _ _ _ h
    exact h.elim
  have hcons : IsConsistentOrientation (⊥ : Digraph Unit) (⊥ : Digraph Unit) :=
    exists_isConsistentOrientation_of_isOriented hor
  have hnot_dom : ¬ ∃ K : Set Unit,
      IsDominatingBiclique (⊥ : Digraph Unit).toSimpleGraphInclusive K := by
    rintro ⟨K, hdom⟩
    rw [isDominatingBiclique_iff, isBicliqueSet_iff] at hdom
    rcases hdom.1 with ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, -, -⟩
    rcases a with ⟨⟩
    rcases b with ⟨⟩
    exact Set.disjoint_left.mp hdisj ha hb
  exact ⟨h2q, hconn, hstar, hcons, hnot_dom⟩

end ConnectedNontrivialErratum

/-! ### 5. Proof of Theorem 4.3: Non-Consistent Cyclic Orientation (L720) -/

section ProofTheorem43Erratum

/-- Cyclic `4`-cycle orientation `0 → 1 → 2 → 3 → 0` of `c4QBMG 9` (`K_{2,2}`). -/
def c4CyclicOrientation : Digraph (Fin 4) where
  Adj u v := (u, v) ∈ ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (Fin 4 × Fin 4))

private instance : DecidableRel c4CyclicOrientation.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u, v) ∈ ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (Fin 4 × Fin 4))))

/-- A non-consistent orientation of a bi-transitive bipartite `2qBMG` need not be acyclic:
`c4QBMG 9` (`K_{2,2}`) is a bi-transitive bipartite `2qBMG` admitting the cyclic orientation
`c4CyclicOrientation` (`0 → 1 → 2 → 3 → 0`). -/
theorem proof_thm43_cyclic_orientation_counterexample :
    IsTwoQBMG (c4QBMG 9) ∧
      IsBiTransitive (c4QBMG 9) ∧
      (c4QBMG 9).toSimpleGraphInclusive.IsBipartite ∧
      IsDigraphOrientation c4CyclicOrientation (c4QBMG 9) ∧
      ¬ c4CyclicOrientation.IsAcyclic := by
  have hD : IsTwoQBMG (c4QBMG 9) := isTwoQBMG_c4QBMG 9
  obtain ⟨hloop, hbip, -, hN2, -⟩ := isTwoQBMG_iff_loopless_bipartite.mp hD
  let decC9 : DecidableRel (c4QBMG 9).Adj :=
    fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ c4Arcs 9))
  have hor : IsDigraphOrientation c4CyclicOrientation (c4QBMG 9) :=
    isDigraphOrientation_fin hloop (by decide) (by decide) (by decide) (by decide)
  have hcyc : ¬ c4CyclicOrientation.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro h
    refine h 0 ?_
    have h01 : Relation.TransGen c4CyclicOrientation.Adj 0 1 := .single (by decide)
    have h12 : c4CyclicOrientation.Adj 1 2 := by decide
    have h23 : c4CyclicOrientation.Adj 2 3 := by decide
    have h30 : c4CyclicOrientation.Adj 3 0 := by decide
    exact ((h01.tail h12).tail h23).tail h30
  exact ⟨hD, hN2, hbip, hor, hcyc⟩

end ProofTheorem43Erratum

/-! ### 6. Lemma 4.4 and Corollary 4.5 Counterexamples -/

section Lemma44Cor45Erratum

/-- Connected `3`-vertex `2-BMG` (`0 ↔ 1, 2 → 1`) satisfying `(*)` whose orientation
`d3NonConsOrientation` (`0 → 1, 2 → 1`) is not consistent. -/
def d3Digraph : Digraph (Fin 3) where
  Adj u v := (u, v) ∈ ([(0, 1), (1, 0), (2, 1)] : List (Fin 3 × Fin 3))

/-- Non-consistent orientation `0 → 1, 2 → 1` of `d3Digraph`. -/
def d3NonConsOrientation : Digraph (Fin 3) where
  Adj u v := (u, v) ∈ ([(0, 1), (2, 1)] : List (Fin 3 × Fin 3))

private instance : DecidableRel d3Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ ([(0, 1), (1, 0), (2, 1)] : List (Fin 3 × Fin 3))))

private instance : DecidableRel d3NonConsOrientation.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ ([(0, 1), (2, 1)] : List (Fin 3 × Fin 3))))

/-- Having disjoint symmetric pairs does not prevent a non-consistent orientation: `d3Digraph`
(`0 ↔ 1, 2 → 1`) is a connected, color-sink-free `2qBMG` with only one symmetric pair, yet its
orientation `d3NonConsOrientation` (`0 → 1, 2 → 1`) collapses non-twins `0` and `2` into twins. -/
theorem proof_lem44_nonconsistent_orientation_counterexample :
    IsTwoQBMG d3Digraph ∧
      d3Digraph.toSimpleGraphInclusive.Connected ∧
      (∀ v : Fin 3, (d3Digraph.outNeighborSet v).Nonempty) ∧
      HasDisjointSymmetricPairs d3Digraph ∧
      IsDigraphOrientation d3NonConsOrientation d3Digraph ∧
      ¬ IsConsistentOrientation d3NonConsOrientation d3Digraph := by
  have h2q : IsTwoQBMG d3Digraph :=
    isTwoQBMG_of_finChecks (by decide) d3Digraph ![false, true, false]
      (by decide) (by decide) (by decide) (by decide)
  have hconn : d3Digraph.toSimpleGraphInclusive.Connected := by
    refine connected_fin_of_reach0 (by decide) d3Digraph fun u ↦ ?_
    have adj_r : ∀ a b : Fin 3, d3Digraph.Adj a b →
        d3Digraph.toSimpleGraphInclusive.Reachable a b :=
      fun a b h ↦ SimpleGraph.Adj.reachable ⟨h2q.isLoopless.ne_of_adj h, .inl h⟩
    have adj_l : ∀ a b : Fin 3, d3Digraph.Adj b a →
        d3Digraph.toSimpleGraphInclusive.Reachable a b :=
      fun a b h ↦ SimpleGraph.Adj.reachable ⟨(h2q.isLoopless.ne_of_adj h).symm, .inr h⟩
    fin_cases u
    · exact .refl _
    · exact adj_r 0 1 (by decide)
    · exact (adj_r 0 1 (by decide)).trans (adj_l 1 2 (by decide))
  have hnosink : ∀ v : Fin 3, (d3Digraph.outNeighborSet v).Nonempty := by
    intro v
    obtain ⟨w, hw⟩ := (by decide : ∀ x : Fin 3, ∃ w : Fin 3, d3Digraph.Adj x w) v
    exact ⟨w, hw⟩
  have hstar : HasDisjointSymmetricPairs d3Digraph := by
    rw [hasDisjointSymmetricPairs_iff]
    decide
  have hor : IsDigraphOrientation d3NonConsOrientation d3Digraph :=
    isDigraphOrientation_fin h2q.isLoopless (by decide) (by decide) (by decide) (by decide)
  have hnot_cons : ¬ IsConsistentOrientation d3NonConsOrientation d3Digraph := by
    intro hcons
    have h02Γ : d3NonConsOrientation.SameNeighbor 0 2 := by
      rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff]
      exact ⟨by decide, by decide⟩
    have h02D : d3Digraph.SameNeighbor 0 2 := (hcons.2 0 2).mp h02Γ
    have h10 : d3Digraph.Adj 1 0 := by decide
    have h12 : d3Digraph.Adj 1 2 := ((Digraph.sameInNeighbor_iff.mp h02D.2) 1).mp h10
    exact absurd h12 (by decide)
  exact ⟨h2q, hconn, hnosink, hstar, hor, hnot_cons⟩

/-- Minimal `4`-vertex connected non-degenerate `2qBMG` (`0 ↔ 1, 2 → 1, 1 → 3`) satisfying `(*)`
yet admitting zero consistent orientations. -/
def d4Digraph : Digraph (Fin 4) where
  Adj u v := (u, v) ∈ ([(0, 1), (1, 0), (2, 1), (1, 3)] : List (Fin 4 × Fin 4))

private instance : DecidableRel d4Digraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u, v) ∈ ([(0, 1), (1, 0), (2, 1), (1, 3)] : List (Fin 4 × Fin 4))))

/-- `d4Digraph` is a connected, non-degenerate `2qBMG` satisfying `HasDisjointSymmetricPairs` that
admits no consistent orientation (`0 → 1` makes `0 ~ 2`; `1 → 0` makes `0 ~ 3`). -/
theorem lem44_cor45_fin4_no_consistent_orientation :
    IsTwoQBMG d4Digraph ∧
      d4Digraph.toSimpleGraphInclusive.Connected ∧
      (∀ v : Fin 4, (d4Digraph.toSimpleGraphInclusive.neighborSet v).Nonempty) ∧
      HasDisjointSymmetricPairs d4Digraph ∧
      ¬ ∃ Γ : Digraph (Fin 4), IsConsistentOrientation Γ d4Digraph := by
  have h2q : IsTwoQBMG d4Digraph :=
    isTwoQBMG_of_finChecks (by decide) d4Digraph ![false, true, false, false]
      (by decide) (by decide) (by decide) (by decide)
  have hconn : d4Digraph.toSimpleGraphInclusive.Connected := by
    refine connected_fin_of_reach0 (by decide) d4Digraph fun u ↦ ?_
    have adj_r : ∀ a b : Fin 4, d4Digraph.Adj a b →
        d4Digraph.toSimpleGraphInclusive.Reachable a b :=
      fun a b h ↦ SimpleGraph.Adj.reachable ⟨h2q.isLoopless.ne_of_adj h, .inl h⟩
    have adj_l : ∀ a b : Fin 4, d4Digraph.Adj b a →
        d4Digraph.toSimpleGraphInclusive.Reachable a b :=
      fun a b h ↦ SimpleGraph.Adj.reachable ⟨(h2q.isLoopless.ne_of_adj h).symm, .inr h⟩
    fin_cases u
    · exact .refl _
    · exact adj_r 0 1 (by decide)
    · exact (adj_r 0 1 (by decide)).trans (adj_l 1 2 (by decide))
    · exact (adj_r 0 1 (by decide)).trans (adj_r 1 3 (by decide))
  have hnondeg : ∀ v : Fin 4, (d4Digraph.toSimpleGraphInclusive.neighborSet v).Nonempty := by
    intro v
    have h4 : ∀ x : Fin 4, ∃ w : Fin 4, x ≠ w ∧ (d4Digraph.Adj x w ∨ d4Digraph.Adj w x) := by
      decide
    obtain ⟨w, hne, hadj⟩ := h4 v
    exact ⟨w, ⟨hne, hadj⟩⟩
  have hstar : HasDisjointSymmetricPairs d4Digraph := by
    rw [hasDisjointSymmetricPairs_iff]
    decide
  refine ⟨h2q, hconn, hnondeg, hstar, ?_⟩
  rintro ⟨Γ, hcons⟩
  have hloop : d4Digraph.IsLoopless := h2q.isLoopless
  obtain ⟨hle, hor, hasym, hsym⟩ := (isDigraphOrientation_iff_arcs hloop).mp hcons.1
  have h21Γ : Γ.Adj 2 1 := hasym 2 1 (by decide) (by decide)
  have h13Γ : Γ.Adj 1 3 := hasym 1 3 (by decide) (by decide)
  have h01_only : ∀ w : Fin 4, Γ.Adj 0 w → w = 1 := fun w hw ↦
    (by decide : ∀ w : Fin 4, d4Digraph.Adj 0 w → w = 1) w (hle hw)
  have h10_only : ∀ u : Fin 4, Γ.Adj u 0 → u = 1 := fun u hu ↦
    (by decide : ∀ u : Fin 4, d4Digraph.Adj u 0 → u = 1) u (hle hu)
  have h2w_only : ∀ w : Fin 4, Γ.Adj 2 w → w = 1 := fun w hw ↦
    (by decide : ∀ w : Fin 4, d4Digraph.Adj 2 w → w = 1) w (hle hw)
  have hu2_not : ∀ u : Fin 4, ¬ Γ.Adj u 2 := fun u hu ↦
    (by decide : ∀ u : Fin 4, ¬ d4Digraph.Adj u 2) u (hle hu)
  have h3w_not : ∀ w : Fin 4, ¬ Γ.Adj 3 w := fun w hw ↦
    (by decide : ∀ w : Fin 4, ¬ d4Digraph.Adj 3 w) w (hle hw)
  have hu3_only : ∀ u : Fin 4, Γ.Adj u 3 → u = 1 := fun u hu ↦
    (by decide : ∀ u : Fin 4, d4Digraph.Adj u 3 → u = 1) u (hle hu)
  rcases hsym 0 1 (by decide) (by decide) with h01Γ | h10Γ
  · have hn10Γ : ¬ Γ.Adj 1 0 := fun h ↦ hor h01Γ h
    have h02Γ : Γ.SameNeighbor 0 2 := by
      rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff]
      refine ⟨fun w ↦ ⟨fun h0w ↦ (h01_only w h0w) ▸ h21Γ, fun h2w ↦ (h2w_only w h2w) ▸ h01Γ⟩,
        fun u ↦ ⟨fun hu0 ↦ absurd ((h10_only u hu0) ▸ hu0) hn10Γ, fun hu2 ↦ absurd hu2 (hu2_not u)⟩⟩
    have h02D : d4Digraph.SameNeighbor 0 2 := (hcons.2 0 2).mp h02Γ
    have h12D : d4Digraph.Adj 1 2 :=
      ((Digraph.sameInNeighbor_iff.mp h02D.2) 1).mp (by decide : d4Digraph.Adj 1 0)
    exact absurd h12D (by decide)
  · have hn01Γ : ¬ Γ.Adj 0 1 := fun h ↦ hor h h10Γ
    have h03Γ : Γ.SameNeighbor 0 3 := by
      rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff]
      refine ⟨fun w ↦ ⟨fun h0w ↦ absurd ((h01_only w h0w) ▸ h0w) hn01Γ,
          fun h3w ↦ absurd h3w (h3w_not w)⟩,
        fun u ↦ ⟨fun hu0 ↦ (h10_only u hu0) ▸ h13Γ, fun hu3 ↦ (hu3_only u hu3) ▸ h10Γ⟩⟩
    have h03D : d4Digraph.SameNeighbor 0 3 := (hcons.2 0 3).mp h03Γ
    have h31D : d4Digraph.Adj 3 1 :=
      ((Digraph.sameOutNeighbor_iff.mp h03D.1) 1).mp (by decide : d4Digraph.Adj 0 1)
    exact absurd h31D (by decide)

/-- Leaf coloring for the `7`-vertex color-sink-free `2-BMG` counterexample `d7Digraph`. -/
def d7Coloring : Fin 7 → Bool := ![false, true, false, false, true, false, true]

/-- Connected `7`-vertex color-sink-free `2-BMG` satisfying `(*)` (disjoint symmetric pairs
`{0, 1}` and `{5, 6}`) yet admitting zero consistent orientations. -/
def d7Digraph : Digraph (Fin 7) where
  Adj u v := (u, v) ∈ ([
    (0, 1), (1, 0), (5, 6), (6, 5), (0, 4), (0, 6),
    (2, 1), (2, 4), (2, 6), (3, 4), (3, 6), (1, 3), (1, 5), (4, 5)] : List (Fin 7 × Fin 7))

private instance : DecidableRel d7Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ ([
    (0, 1), (1, 0), (5, 6), (6, 5), (0, 4), (0, 6),
    (2, 1), (2, 4), (2, 6), (3, 4), (3, 6), (1, 3), (1, 5), (4, 5)] : List (Fin 7 × Fin 7))))

/-- Parent function on `Fin 12` (root `11`, leaves `0..6`) defining `d7Tree`. -/
def d7Parent : Fin 12 → Fin 12
  | 5 | 6 => 7
  | 4 | 7 => 8
  | 3 | 8 => 9
  | 0 | 1 | 9 => 10
  | 2 | 10 => 11
  | 11 => 11

private def d7Depth : Fin 12 → ℕ
  | 11 => 0
  | 10 => 1
  | 2 | 0 | 1 | 9 => 2
  | 3 | 8 => 3
  | 4 | 7 => 4
  | 5 | 6 => 5

/-- Explicit `12`-vertex rooted phylogenetic tree (root `11`, leaves `0..6`) realizing `d7Digraph`
as a `2-BMG`. -/
def d7Tree : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ (d7Parent u = v ∨ d7Parent v = u)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private instance : DecidableRel d7Tree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (d7Parent u = v ∨ d7Parent v = u)))

private theorem isTree_d7Tree : d7Tree.IsTree := by
  have hreach11 : ∀ u : Fin 12, d7Tree.Reachable u 11 := by
    intro u
    have step : ∀ x : Fin 12, x ≠ 11 → d7Tree.Adj x (d7Parent x) := by decide
    have hs : ∀ k : ℕ, ∀ x : Fin 12, d7Depth x ≤ k → d7Tree.Reachable x 11 := by
      intro k
      induction k with
      | zero =>
        intro x hx
        have h11 : x = 11 := by revert hx; fin_cases x <;> decide
        subst h11
        exact .refl 11
      | succ k ih =>
        intro x hx
        by_cases hx11 : x = 11
        · subst hx11; exact .refl 11
        · have hlt : d7Depth (d7Parent x) ≤ k := by
            have hstep : d7Depth (d7Parent x) < d7Depth x := by
              revert hx11; fin_cases x <;> decide
            omega
          exact (SimpleGraph.Adj.reachable (step x hx11)).trans (ih (d7Parent x) hlt)
    exact hs (d7Depth u) u le_rfl
  have hconn : d7Tree.Connected := ⟨fun u v ↦ (hreach11 u).trans (hreach11 v).symm⟩
  have hacyc : d7Tree.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq d7Depth fun a b₁ b₂ h1 h2 hl1 hl2 ↦ ?_
    have huniq : ∀ u v : Fin 12, d7Tree.Adj u v → d7Depth v ≤ d7Depth u → v = d7Parent u := by
      decide
    exact (huniq a b₁ h1 hl1).trans (huniq a b₂ h2 hl2).symm
  exact ⟨hconn, hacyc⟩

private def d7AncSupport : Fin 12 → List (Fin 12)
  | 11 => [11]
  | 10 => [10, 11]
  | 2 => [2, 11]
  | 0 => [0, 10, 11]
  | 1 => [1, 10, 11]
  | 9 => [9, 10, 11]
  | 3 => [3, 9, 10, 11]
  | 8 => [8, 9, 10, 11]
  | 4 => [4, 8, 9, 10, 11]
  | 7 => [7, 8, 9, 10, 11]
  | 5 => [5, 7, 8, 9, 10, 11]
  | 6 => [6, 7, 8, 9, 10, 11]

private lemma d7Tree_path_to_11 :
    ∀ x : Fin 12, ∃ p : d7Tree.Walk 11 x, p.IsPath ∧
      ∀ z : Fin 12, z ∈ p.support ↔ z ∈ d7AncSupport x := by
  have walk_step : ∀ x : Fin 12, x ≠ 11 →
      (∃ p : d7Tree.Walk 11 (d7Parent x), p.IsPath ∧
        ∀ z : Fin 12, z ∈ p.support ↔ z ∈ d7AncSupport (d7Parent x)) →
      ∃ p : d7Tree.Walk 11 x, p.IsPath ∧ ∀ z : Fin 12, z ∈ p.support ↔ z ∈ d7AncSupport x := by
    intro x hx ⟨p, hp, hpsupp⟩
    have hadj : d7Tree.Adj (d7Parent x) x := by
      revert hx; fin_cases x <;> decide
    have hx_not_anc : x ∉ d7AncSupport (d7Parent x) := by
      revert hx; fin_cases x <;> decide
    have hx_not_p : x ∉ p.support := fun hmem ↦ hx_not_anc ((hpsupp x).mp hmem)
    refine ⟨p.concat hadj, hp.concat hx_not_p hadj, fun z ↦ ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, hpsupp z]
    revert hx; fin_cases x <;> fin_cases z <;> decide
  intro x
  have aux : ∀ k : ℕ, ∀ y : Fin 12, d7Depth y ≤ k →
      ∃ p : d7Tree.Walk 11 y, p.IsPath ∧ ∀ z : Fin 12, z ∈ p.support ↔ z ∈ d7AncSupport y := by
    intro k
    induction k with
    | zero =>
      intro y hy
      have h11 : y = 11 := by revert hy; fin_cases y <;> decide
      subst h11
      refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, fun z ↦ ?_⟩
      simp [d7AncSupport]
    | succ k ih =>
      intro y hy
      by_cases hy11 : y = 11
      · subst hy11
        refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, fun z ↦ ?_⟩
        simp [d7AncSupport]
      · have hlt : d7Depth (d7Parent y) ≤ k := by
          have hstep : d7Depth (d7Parent y) < d7Depth y := by revert hy11; fin_cases y <;> decide
          omega
        exact walk_step y hy11 (ih (d7Parent y) hlt)
  exact aux (d7Depth x) x le_rfl

private lemma treeLe_d7Tree_iff (v u : Fin 12) :
    treeLe isTree_d7Tree 11 v u ↔ u ∈ d7AncSupport v := by
  obtain ⟨p, hp, hpsupp⟩ := d7Tree_path_to_11 v
  have hup := isTree_d7Tree.uniquePath_eq_of_isPath hp
  rw [treeLe_iff, SimpleGraph.IsTree.isAncestor_def, ← hup]
  exact hpsupp u

/-- Explicit proof that `d7Digraph` with `d7Coloring` is a `2-BMG`, realized by the
`12`-vertex rooted phylogenetic tree `d7Tree`. -/
theorem d7Digraph_isBMG : IsBMG d7Digraph d7Coloring := by
  let d7Leaf : Fin 7 → Fin 12 := Fin.castLE (by omega)
  let leaf : Fin 7 ↪ Fin 12 := ⟨d7Leaf, Fin.castLE_injective (by omega)⟩
  have hchild_iff : ∀ u c : Fin 12, isTree_d7Tree.IsChild 11 u c ↔ c ≠ 11 ∧ d7Parent c = u := by
    intro u c
    rw [isTree_d7Tree.isChild_def, ← treeLe_def, treeLe_d7Tree_iff]
    fin_cases u <;> fin_cases c <;> decide
  have hleaf_iff : ∀ w : Fin 12, isTree_d7Tree.IsLeaf 11 w ↔ w.val < 7 := by
    intro w
    rw [isTree_d7Tree.isLeaf_iff]
    simp_rw [hchild_iff]
    revert w
    decide
  have hP : IsRootedPhylogeneticTree isTree_d7Tree 11 := by
    rw [isRootedPhylogeneticTree_iff]
    intro w
    by_cases hw : w.val < 7
    · exact .inl ((hleaf_iff w).mpr hw)
    · right
      have hsub : ∃ c₁ c₂ : Fin 12, c₁ ≠ c₂ ∧
          isTree_d7Tree.IsChild 11 w c₁ ∧ isTree_d7Tree.IsChild 11 w c₂ := by
        have hch : ∀ u : Fin 12, ¬ u.val < 7 →
            ∃ c₁ c₂ : Fin 12, c₁ ≠ c₂ ∧ (c₁ ≠ 11 ∧ d7Parent c₁ = u) ∧
              (c₂ ≠ 11 ∧ d7Parent c₂ = u) := by decide
        obtain ⟨c₁, c₂, hne, h1, h2⟩ := hch w hw
        exact ⟨c₁, c₂, hne, (hchild_iff w c₁).mpr h1, (hchild_iff w c₂).mpr h2⟩
      obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := hsub
      have hpair : ({c₁, c₂} : Set (Fin 12)) ⊆ isTree_d7Tree.children 11 w := by
        rintro z (rfl | rfl) <;> assumption
      exact (Set.ncard_pair hne) ▸ Set.ncard_le_ncard hpair (Set.toFinite _)
  have hrange : Set.range leaf = {w : Fin 12 | isTree_d7Tree.IsLeaf 11 w} := by
    ext w
    rw [Set.mem_range, Set.mem_ofPred_eq, hleaf_iff]
    refine ⟨?_, fun hw ↦ ⟨⟨w.val, hw⟩, rfl⟩⟩
    rintro ⟨x, rfl⟩
    exact x.isLt
  have hlca_le : ∀ x y z : Fin 7,
      treeLe isTree_d7Tree 11 (treeLcaPair isTree_d7Tree 11 (leaf x) (leaf y))
        (treeLcaPair isTree_d7Tree 11 (leaf x) (leaf z)) ↔
      ∀ m : Fin 12,
        m ∈ d7AncSupport (d7Leaf x) → m ∈ d7AncSupport (d7Leaf z) →
        m ∈ d7AncSupport (d7Leaf y) := by
    intro x y z
    rw [treeLe_treeLcaPair_iff]
    constructor
    · intro ⟨_, hym⟩ m hmx hmz
      have hle_m : treeLe isTree_d7Tree 11 (treeLcaPair isTree_d7Tree 11 (leaf x) (leaf z)) m :=
        treeLe_treeLcaPair_iff.mpr
          ⟨(treeLe_d7Tree_iff _ _).mpr hmx, (treeLe_d7Tree_iff _ _).mpr hmz⟩
      exact (treeLe_d7Tree_iff _ _).mp (treeLe_trans hym hle_m)
    · intro h
      have hx_in : treeLcaPair isTree_d7Tree 11 (leaf x) (leaf z) ∈
          d7AncSupport (d7Leaf x) :=
        (treeLe_d7Tree_iff _ _).mp (treeLe_left_treeLcaPair isTree_d7Tree 11 (leaf x) (leaf z))
      have hz_in : treeLcaPair isTree_d7Tree 11 (leaf x) (leaf z) ∈
          d7AncSupport (d7Leaf z) :=
        (treeLe_d7Tree_iff _ _).mp (treeLe_right_treeLcaPair isTree_d7Tree 11 (leaf x) (leaf z))
      exact ⟨treeLe_left_treeLcaPair isTree_d7Tree 11 (leaf x) (leaf z),
        (treeLe_d7Tree_iff _ _).mpr (h _ hx_in hz_in)⟩
  have hbm_bool : ∀ x y : Fin 7,
      (d7Coloring x ≠ d7Coloring y ∧ ∀ y' : Fin 7, d7Coloring y' = d7Coloring y →
        ∀ m : Fin 12, m ∈ d7AncSupport (d7Leaf x) → m ∈ d7AncSupport (d7Leaf y') →
          m ∈ d7AncSupport (d7Leaf y)) ↔ d7Digraph.Adj x y := by
    decide
  have hbm_iff : ∀ x y : Fin 7,
      IsBestMatch isTree_d7Tree 11 leaf d7Coloring x y ↔ d7Digraph.Adj x y := by
    intro x y
    rw [isBestMatch_iff]
    simp_rw [hlca_le]
    exact hbm_bool x y
  refine ⟨Fin 12, inferInstance, d7Tree, isTree_d7Tree, 11, leaf, hP, hrange, ?_⟩
  ext x y
  exact (hbm_iff x y).symm

/-- `d7Digraph` is a connected color-sink-free `2-BMG` (every vertex has nonempty
out-neighborhood) satisfying `HasDisjointSymmetricPairs` (`{0, 1}` and `{5, 6}` are
vertex-disjoint), yet admits zero consistent orientations. -/
theorem lem44_cor45_fin7_bmg_no_consistent_orientation :
    IsBMG d7Digraph d7Coloring ∧
      IsTwoQBMG d7Digraph ∧
      d7Digraph.toSimpleGraphInclusive.Connected ∧
      (∀ v : Fin 7, (d7Digraph.outNeighborSet v).Nonempty) ∧
      HasDisjointSymmetricPairs d7Digraph ∧
      ¬ ∃ Γ : Digraph (Fin 7), IsConsistentOrientation Γ d7Digraph := by
  have hbmg : IsBMG d7Digraph d7Coloring := d7Digraph_isBMG
  have h2q : IsTwoQBMG d7Digraph := ⟨d7Coloring, hbmg.isColoredQBMG⟩
  have hconn : d7Digraph.toSimpleGraphInclusive.Connected := by
    refine connected_fin_of_reach0 (by decide) d7Digraph fun u ↦ ?_
    have adj_r : ∀ a b : Fin 7, d7Digraph.Adj a b →
        d7Digraph.toSimpleGraphInclusive.Reachable a b :=
      fun a b h ↦ SimpleGraph.Adj.reachable ⟨h2q.isLoopless.ne_of_adj h, .inl h⟩
    have adj_l : ∀ a b : Fin 7, d7Digraph.Adj b a →
        d7Digraph.toSimpleGraphInclusive.Reachable a b :=
      fun a b h ↦ SimpleGraph.Adj.reachable ⟨(h2q.isLoopless.ne_of_adj h).symm, .inr h⟩
    fin_cases u
    · exact .refl _
    · exact adj_r 0 1 (by decide)
    · exact (adj_r 0 1 (by decide)).trans (adj_l 1 2 (by decide))
    · exact (adj_r 0 1 (by decide)).trans (adj_r 1 3 (by decide))
    · exact adj_r 0 4 (by decide)
    · exact (adj_r 0 1 (by decide)).trans (adj_r 1 5 (by decide))
    · exact adj_r 0 6 (by decide)
  have hnosink : ∀ v : Fin 7, (d7Digraph.outNeighborSet v).Nonempty := by
    intro v
    obtain ⟨w, hw⟩ := (by decide : ∀ x : Fin 7, ∃ w : Fin 7, d7Digraph.Adj x w) v
    exact ⟨w, hw⟩
  have hstar : HasDisjointSymmetricPairs d7Digraph := by
    rw [hasDisjointSymmetricPairs_iff]
    decide
  refine ⟨hbmg, h2q, hconn, hnosink, hstar, ?_⟩
  rintro ⟨Γ, hcons⟩
  have hloop : d7Digraph.IsLoopless := h2q.isLoopless
  obtain ⟨hle, hor, hasym, hsym⟩ := (isDigraphOrientation_iff_arcs hloop).mp hcons.1
  have h04Γ : Γ.Adj 0 4 := hasym 0 4 (by decide) (by decide)
  have h06Γ : Γ.Adj 0 6 := hasym 0 6 (by decide) (by decide)
  have h21Γ : Γ.Adj 2 1 := hasym 2 1 (by decide) (by decide)
  have h24Γ : Γ.Adj 2 4 := hasym 2 4 (by decide) (by decide)
  have h26Γ : Γ.Adj 2 6 := hasym 2 6 (by decide) (by decide)
  have h34Γ : Γ.Adj 3 4 := hasym 3 4 (by decide) (by decide)
  have h36Γ : Γ.Adj 3 6 := hasym 3 6 (by decide) (by decide)
  have h13Γ : Γ.Adj 1 3 := hasym 1 3 (by decide) (by decide)
  have h0w_only : ∀ w : Fin 7, Γ.Adj 0 w → w = 1 ∨ w = 4 ∨ w = 6 := fun w hw ↦
    (by decide : ∀ w : Fin 7, d7Digraph.Adj 0 w → w = 1 ∨ w = 4 ∨ w = 6) w (hle hw)
  have hu0_only : ∀ u : Fin 7, Γ.Adj u 0 → u = 1 := fun u hu ↦
    (by decide : ∀ u : Fin 7, d7Digraph.Adj u 0 → u = 1) u (hle hu)
  have h2w_only : ∀ w : Fin 7, Γ.Adj 2 w → w = 1 ∨ w = 4 ∨ w = 6 := fun w hw ↦
    (by decide : ∀ w : Fin 7, d7Digraph.Adj 2 w → w = 1 ∨ w = 4 ∨ w = 6) w (hle hw)
  have hu2_not : ∀ u : Fin 7, ¬ Γ.Adj u 2 := fun u hu ↦
    (by decide : ∀ u : Fin 7, ¬ d7Digraph.Adj u 2) u (hle hu)
  have h3w_only : ∀ w : Fin 7, Γ.Adj 3 w → w = 4 ∨ w = 6 := fun w hw ↦
    (by decide : ∀ w : Fin 7, d7Digraph.Adj 3 w → w = 4 ∨ w = 6) w (hle hw)
  have hu3_only : ∀ u : Fin 7, Γ.Adj u 3 → u = 1 := fun u hu ↦
    (by decide : ∀ u : Fin 7, d7Digraph.Adj u 3 → u = 1) u (hle hu)
  rcases hsym 0 1 (by decide) (by decide) with h01Γ | h10Γ
  · have hn10Γ : ¬ Γ.Adj 1 0 := fun h ↦ hor h01Γ h
    have h02Γ : Γ.SameNeighbor 0 2 := by
      rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff]
      refine ⟨fun w ↦ ⟨fun h0w ↦ ?_, fun h2w ↦ ?_⟩, fun u ↦ ⟨fun hu0 ↦ ?_, fun hu2 ↦ ?_⟩⟩
      · rcases h0w_only w h0w with rfl | rfl | rfl <;> assumption
      · rcases h2w_only w h2w with rfl | rfl | rfl <;> assumption
      · exact absurd ((hu0_only u hu0) ▸ hu0) hn10Γ
      · exact absurd hu2 (hu2_not u)
    have h02D : d7Digraph.SameNeighbor 0 2 := (hcons.2 0 2).mp h02Γ
    have h12D : d7Digraph.Adj 1 2 :=
      ((Digraph.sameInNeighbor_iff.mp h02D.2) 1).mp (by decide : d7Digraph.Adj 1 0)
    exact absurd h12D (by decide)
  · have hn01Γ : ¬ Γ.Adj 0 1 := fun h ↦ hor h h10Γ
    have h03Γ : Γ.SameNeighbor 0 3 := by
      rw [Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff]
      refine ⟨fun w ↦ ⟨fun h0w ↦ ?_, fun h3w ↦ ?_⟩, fun u ↦ ⟨fun hu0 ↦ ?_, fun hu3 ↦ ?_⟩⟩
      · rcases h0w_only w h0w with rfl | rfl | rfl
        · exact absurd h0w hn01Γ
        · exact h34Γ
        · exact h36Γ
      · rcases h3w_only w h3w with rfl | rfl <;> assumption
      · exact (hu0_only u hu0) ▸ h13Γ
      · exact (hu3_only u hu3) ▸ h10Γ
    have h03D : d7Digraph.SameNeighbor 0 3 := (hcons.2 0 3).mp h03Γ
    have h31D : d7Digraph.Adj 3 1 :=
      ((Digraph.sameOutNeighbor_iff.mp h03D.1) 1).mp (by decide : d7Digraph.Adj 0 1)
    exact absurd h31D (by decide)

end Lemma44Cor45Erratum

end Papers.arxiv_2502_11791
