module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kalinowski, Monika Pilśniak,
   Magdalena Prorok, "Distinguishing symmetric digraphs by proper arc-colourings of type I",
   arXiv:2506.13979, https://arxiv.org/abs/2506.13979, DOI:
   https://doi.org/10.1016/j.disc.2025.114816. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ArcColoring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Basic.Real.Basic

/-!
# Proper and Distinguishing Arc-Colourings Forbidding Monochromatic 2-Paths Only

This module formalizes the self-contained results of Section 4 of Kalinowski,
Pilśniak, and Prorok (`arXiv:2506.13979`), studying proper and distinguishing arc-colourings of
symmetric digraphs `G.toDigraph` when only monochromatic directed `2`-paths (`u → v → w` with
`u ≠ w`) are forbidden, proved under standard Lean axioms:

1. **Monotonicity inequalities**:
   `twoPathArcChromaticIndex_le_typeIArcChromaticIndex` and
   `distTwoPathArcChromaticIndex_le_distTypeIArcChromaticIndex`.
2. **Connected bipartite symmetric digraphs**:
   `twoPathArcChromaticIndex_eq_typeIArcChromaticIndex_of_isBipartite` proving equality for every
   connected bipartite graph not isomorphic to `completeGraph (Fin 2)`, paired with sharpness on
   `completeGraph (Fin 2)`.
3. **Strict gap for proper arc-colourings on complete symmetric digraphs**:
   `twoPathArcChromaticIndex_completeGraph_le_succ` establishing the general pair-partition upper
   bound and `twoPathArcChromaticIndex_lt_typeIArcChromaticIndex_completeGraph` proving strict
   inequality at `n = (2 * l + 1).choose l + 1` for every `l ≥ 2`.
4. **Stars and odd paths**:
   `distTwoPathArcChromaticIndex_completeBipartiteGraph_one` proving exact equality
   `⌈2 * Real.sqrt Δ⌉₊` on symmetric stars `completeBipartiteGraph (Fin 1) (Fin Δ)` for `Δ ≥ 4`,
   sharpness at `Δ = 3` (`distTwoPathArcChromaticIndex_completeBipartiteGraph_one_three`), and
   `distTwoPathArcChromaticIndex_pathGraph_odd` proving the exact value `2` on odd paths
   `pathGraph (2 * k + 1)` (`k ≥ 1`).
5. **Strict gap for distinguishing arc-colourings on complete symmetric digraphs**:
   `distTwoPathArcChromaticIndex_lt_distTypeIArcChromaticIndex_completeGraph` at
   `n = (2 * l + 1).choose l + 1` for every `l ≥ 2`, via a pair-partition list colouring with
   targeted single-arc recolourings breaking all intra-pair transpositions.
6. **Complete-graph recursion conjecture, small-order disproofs, and base verification**:
   Small-order evaluations at `n = 3, 4, 5` disproving the unguarded recursion at `n = 3` and
   `n = 4` (`conjecture_unguarded_false_three`, `conjecture_unguarded_false_four`), verifying the
   recursion unconditionally at `n = 5` (`distTwoPathArcChromaticIndex_completeGraph_five_eq`),
   and deducing the `n ≥ 5` recursion conditionally from `Digraph.DistTwoPathCompleteConjecture`.

## Source correspondence

- Equation `(2)`: `twoPathArcChromaticIndex_le_typeIArcChromaticIndex`
- Observation 6: `twoPathArcChromaticIndex_eq_typeIArcChromaticIndex_of_isBipartite`,
  `twoPathArcChromaticIndex_completeGraph_two_lt_typeIArcChromaticIndex`
- Proposition 7: `twoPathArcChromaticIndex_completeGraph_le_succ`,
  `twoPathArcChromaticIndex_lt_typeIArcChromaticIndex_completeGraph`
- Equation `(3)`: `distTwoPathArcChromaticIndex_le_distTypeIArcChromaticIndex`
- Observation 9: `distTwoPathArcChromaticIndex_completeBipartiteGraph_one`,
  `distTwoPathArcChromaticIndex_completeBipartiteGraph_one_three`
- Odd-path strict-gap example (p. 9): `distTwoPathArcChromaticIndex_pathGraph_odd`
- Proposition 10: `distTwoPathArcChromaticIndex_lt_distTypeIArcChromaticIndex_completeGraph`
- Conjecture 11: `twoPathArcChromaticIndex_completeGraph_three`,
  `distTwoPathArcChromaticIndex_completeGraph_three`, `conjecture_unguarded_false_three`,
  `twoPathArcChromaticIndex_completeGraph_four`,
  `distTwoPathArcChromaticIndex_completeGraph_four`, `conjecture_unguarded_false_four`,
  `twoPathArcChromaticIndex_completeGraph_five`,
  `distTwoPathArcChromaticIndex_completeGraph_five`,
  `distTwoPathArcChromaticIndex_completeGraph_five_eq`,
  `distTwoPathArcChromaticIndex_completeGraph_of_conjecture`
-/

public section

namespace Papers.arxiv_2506_13979

open Finset Function SimpleGraph

section Monotonicity

/-- For any simple graph on a finite vertex type, the two-path arc-chromatic index of its
symmetric digraph is at most its type I arc-chromatic index. -/
theorem twoPathArcChromaticIndex_le_typeIArcChromaticIndex {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.toDigraph.twoPathArcChromaticIndex ≤ G.toDigraph.typeIArcChromaticIndex :=
  G.twoPathArcChromaticIndex_toDigraph_le_typeIArcChromaticIndex

/-- For any connected simple graph on a finite vertex type, the distinguishing two-path
arc-chromatic index of its symmetric digraph is at most its distinguishing type I arc-chromatic
index. -/
theorem distTwoPathArcChromaticIndex_le_distTypeIArcChromaticIndex {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.Connected) :
    G.toDigraph.distTwoPathArcChromaticIndex ≤ G.toDigraph.distTypeIArcChromaticIndex :=
  hG.distTwoPathArcChromaticIndex_toDigraph_le_distTypeIArcChromaticIndex

end Monotonicity

section Bipartite

private lemma exists_twoPath_of_walk_to_edge {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) :
    ∀ {a : V}, G.Walk a x → a ≠ x → a ≠ y → ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ u ≠ w
  | _, .nil, hax, _ => absurd rfl hax
  | a, .cons (v := b) hab q, hax, hay => by
    by_cases hbx : b = x
    · exact ⟨a, x, y, hbx ▸ hab, hxy, hay⟩
    · by_cases hby : b = y
      · exact ⟨a, y, x, hby ▸ hab, hxy.symm, hax⟩
      · exact exists_twoPath_of_walk_to_edge hxy q hbx hby

private lemma exists_twoPath_of_connected_of_three_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ u ≠ w := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y₀, hxy₀⟩ := exists_pair_ne V
  obtain ⟨y, hxy⟩ : ∃ y : V, G.Adj x y := by
    obtain ⟨p⟩ := hconn x y₀
    match p with
    | .nil => exact absurd rfl hxy₀
    | .cons hxy _ => exact ⟨_, hxy⟩
  have hlt : #({x, y} : Finset V) < #(Finset.univ : Finset V) := by
    have hle : #({x, y} : Finset V) ≤ 2 := card_insert_le x {y}
    simp only [card_univ]; omega
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert, mem_singleton, not_or] at hz
  obtain ⟨q⟩ := hconn z x
  exact exists_twoPath_of_walk_to_edge hxy q hz.1 hz.2

/-- Every connected bipartite simple graph on a finite vertex type not isomorphic to
`completeGraph (Fin 2)` has equal two-path and type I symmetric-digraph arc-chromatic indices. -/
theorem twoPathArcChromaticIndex_eq_typeIArcChromaticIndex_of_isBipartite {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) (hbip : G.IsBipartite)
    (hnotK2 : ¬ Nonempty (G ≃g completeGraph (Fin 2))) :
    G.toDigraph.twoPathArcChromaticIndex = G.toDigraph.typeIArcChromaticIndex := by
  classical
  cases nonempty_fintype V
  have hle := G.twoPathArcChromaticIndex_toDigraph_le_typeIArcChromaticIndex
  rcases lt_trichotomy (Fintype.card V) 2 with hcard1 | hcard2 | hcard3
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hemp : IsEmpty G.toDigraph.arcSet := ⟨fun e ↦ e.2.ne (hsub.elim e.1.1 e.1.2)⟩
    have h0 : G.toDigraph.typeIArcChromaticIndex ≤ 0 :=
      (Digraph.typeIArcChromaticIndex_le_iff G.exists_typeIArcColorable_toDigraph).mpr
        (Digraph.typeIArcColorable_zero_iff.mpr hemp)
    omega
  · exfalso
    let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcard2
    refine hnotK2 ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    simp only [top_adj, ne_eq, e.injective.eq_iff]
    refine ⟨fun hab ↦ ?_, G.ne_of_adj⟩
    obtain ⟨p⟩ := hconn a b
    match p with
    | .nil => exact absurd rfl hab
    | .cons (v := z) haz _ =>
      have heab : (e a).1 ≠ (e b).1 := Fin.val_ne_of_ne (e.injective.ne hab)
      have heaz : (e a).1 ≠ (e z).1 := Fin.val_ne_of_ne (e.injective.ne haz.ne)
      have := (e a).2; have := (e b).2; have := (e z).2
      have hbz : b = z := e.injective (Fin.ext (by omega))
      exact hbz ▸ haz
  · obtain ⟨u, v, w, huv, hvw, huw⟩ := exists_twoPath_of_connected_of_three_le_card hconn hcard3
    have hub : G.toDigraph.typeIArcChromaticIndex ≤ 2 :=
      (Digraph.typeIArcChromaticIndex_le_iff G.exists_typeIArcColorable_toDigraph).mpr
        ((G.typeIArcColorable_toDigraph_iff 2).mpr hbip)
    have hlb : 2 ≤ G.toDigraph.twoPathArcChromaticIndex := by
      rw [Digraph.le_twoPathArcChromaticIndex_iff G.exists_twoPathArcColorable_toDigraph]
      intro m hm
      interval_cases m
      · rw [Digraph.twoPathArcColorable_zero_iff]
        exact fun h ↦ h.false ⟨(u, v), huv⟩
      · rw [Digraph.twoPathArcColorable_iff]
        rintro ⟨c, hc⟩
        exact Digraph.isTwoPathFreeArcColoring_iff.mp hc huv hvw huw (Subsingleton.elim _ _)
    omega

/-- Sharpness of the non-`K_2` hypothesis for connected bipartite graphs: on
`completeGraph (Fin 2)`, the two-path arc-chromatic index is `1` whereas the type I arc-chromatic
index is `2`. -/
theorem twoPathArcChromaticIndex_completeGraph_two_lt_typeIArcChromaticIndex :
    (completeGraph (Fin 2)).toDigraph.twoPathArcChromaticIndex = 1 ∧
      (completeGraph (Fin 2)).toDigraph.typeIArcChromaticIndex = 2 :=
  ⟨Digraph.twoPathArcChromaticIndex_completeGraph_fin_two,
    Digraph.typeIArcChromaticIndex_completeGraph_fin_two⟩

end Bipartite

section CompleteGraphProper

/-- Pair-partition upper bound on complete symmetric digraphs: grouping `{0, ..., n - 1}` into
`⌈n / 2⌉` pairs (plus at most one singleton) and assigning one dedicated colour to intra-pair arcs
lifts any type I arc-colouring of `(completeGraph (Fin ((n + 1) / 2))).toDigraph` to a
two-path-free arc-colouring of `(completeGraph (Fin n)).toDigraph`. -/
theorem twoPathArcChromaticIndex_completeGraph_le_succ (n : ℕ) :
    (completeGraph (Fin n)).toDigraph.twoPathArcChromaticIndex ≤
      (completeGraph (Fin ((n + 1) / 2))).toDigraph.typeIArcChromaticIndex + 1 := by
  let m := (n + 1) / 2
  let k := (completeGraph (Fin m)).toDigraph.typeIArcChromaticIndex
  obtain ⟨c₀, hc₀⟩ := Digraph.typeIArcColorable_iff.mp
    (completeGraph (Fin m)).typeIArcColorable_toDigraph_typeIArcChromaticIndex
  rw [Digraph.isTypeIArcColoring_iff] at hc₀
  let q : Fin n → Fin m := fun x ↦ ⟨x.1 / 2, by omega⟩
  let c : (completeGraph (Fin n)).toDigraph.arcSet → Fin (k + 1) := fun e ↦
    if hq : q e.1.1 = q e.1.2 then Fin.last k
    else (c₀ ⟨(q e.1.1, q e.1.2), hq⟩).castSucc
  refine (Digraph.twoPathArcChromaticIndex_le_iff
    (completeGraph (Fin n)).exists_twoPathArcColorable_toDigraph).mpr
    (Digraph.twoPathArcColorable_iff.mpr ⟨c, ?_⟩)
  rw [Digraph.isTwoPathFreeArcColoring_iff]
  intro u v w huv hvw huw heq
  have huv' : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
  have hvw' : v.1 ≠ w.1 := Fin.val_ne_of_ne hvw
  have huw' : u.1 ≠ w.1 := Fin.val_ne_of_ne huw
  dsimp only [c] at heq
  split_ifs at heq with hq₁ hq₂ hq₂
  · have h1 : u.1 / 2 = v.1 / 2 := congrArg Fin.val hq₁
    have h2 : v.1 / 2 = w.1 / 2 := congrArg Fin.val hq₂
    omega
  · exact Fin.castSucc_ne_last _ heq.symm
  · exact Fin.castSucc_ne_last _ heq
  · exact hc₀ hq₁ hq₂ (Fin.castSucc_inj.mp heq)

private lemma colorable_completeGraph_iff (n m : ℕ) :
    (completeGraph (Fin n)).Colorable m ↔ n ≤ m := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun h ↦ ⟨Coloring.mk (Fin.castLE h) fun {u v} huv heq ↦
    huv (Fin.castLE_injective h heq)⟩⟩
  have hinj : Injective f := fun u v heq ↦ by_contra fun huv ↦ f.valid huv heq
  simpa using Fintype.card_le_of_injective f hinj

private lemma typeIArcColorable_completeGraph_iff (n k : ℕ) :
    (completeGraph (Fin n)).toDigraph.TypeIArcColorable k ↔ n ≤ k.choose (k / 2) := by
  rw [(completeGraph (Fin n)).typeIArcColorable_toDigraph_iff, colorable_completeGraph_iff]

private lemma centralBinom_mono : Monotone (fun k : ℕ ↦ k.choose (k / 2)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h1 : (2 * m) / 2 = m := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2]
    rcases m with _ | j
    · simp
    · have hstep : (2 * (j + 1) + 1).choose (j + 1) =
          (2 * j + 2).choose j + (2 * (j + 1)).choose (j + 1) := by
        simpa [Nat.mul_add] using Nat.choose_succ_succ (2 * j + 2) j
      omega
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [h1, h2]
    have hstep : (2 * m + 1 + 1).choose (m + 1) =
        (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
      Nat.choose_succ_succ (2 * m + 1) m
    omega

private lemma four_mul_add_two_le_odd_choose {l : ℕ} (hl : 2 ≤ l) :
    4 * l + 2 ≤ (2 * l + 1).choose l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (2 * (k + 1) + 1).choose (k + 1) =
        (2 * k + 2).choose k + (2 * k + 2).choose (k + 1) := by
      simpa [Nat.mul_add] using Nat.choose_succ_succ (2 * k + 2) k
    have h2 : (2 * k + 2).choose (k + 1) =
        (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
      Nat.choose_succ_succ (2 * k + 1) k
    have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k :=
      Nat.choose_symm_of_eq_add (by omega)
    omega

private lemma half_odd_choose_add_two_le_centralBinom {l : ℕ} (hl : 2 ≤ l) :
    ((2 * l + 1).choose l + 2) / 2 ≤ (2 * l).choose l := by
  have hrel : (2 * l + 1) * (2 * l).choose l = (l + 1) * (2 * l + 1).choose l := by
    have hmul := Nat.add_one_mul_choose_eq (2 * l) l
    have hsymm : (2 * l + 1).choose (l + 1) = (2 * l + 1).choose l :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [hsymm] at hmul
    linarith
  have hge := four_mul_add_two_le_odd_choose hl
  have hprod :
      (2 * l + 1) * ((2 * l + 1).choose l + 2) ≤ (2 * l + 1) * (2 * (2 * l).choose l + 1) := by
    nlinarith
  have hle := Nat.le_of_mul_le_mul_left hprod (by omega)
  omega

private lemma typeIArcChromaticIndex_completeGraph_odd_choose_succ (l : ℕ) :
    (completeGraph (Fin ((2 * l + 1).choose l + 1))).toDigraph.typeIArcChromaticIndex =
      2 * l + 2 := by
  set n := (2 * l + 1).choose l + 1
  rw [Digraph.typeIArcChromaticIndex_eq_iff
    (completeGraph (Fin n)).exists_typeIArcColorable_toDigraph]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [typeIArcColorable_completeGraph_iff]
    have hdiv : (2 * l + 2) / 2 = l + 1 := by omega
    rw [hdiv]
    have hstep : (2 * l + 2).choose (l + 1) =
        (2 * l + 1).choose l + (2 * l + 1).choose (l + 1) :=
      Nat.choose_succ_succ (2 * l + 1) l
    have hpos : 1 ≤ (2 * l + 1).choose (l + 1) := Nat.choose_pos (by omega)
    omega
  · rw [typeIArcColorable_completeGraph_iff]
    have hle : m.choose (m / 2) ≤ (2 * l + 1).choose ((2 * l + 1) / 2) :=
      centralBinom_mono (by omega)
    have hdiv : (2 * l + 1) / 2 = l := by omega
    rw [hdiv] at hle
    omega

/-- Infinitely many complete symmetric digraphs satisfy a strict inequality between their two-path
and type I arc-chromatic indices: for every `l ≥ 2` and `n = (2 * l + 1).choose l + 1`, the
two-path arc-chromatic index of `(completeGraph (Fin n)).toDigraph` is strictly smaller than its
type I arc-chromatic index (`2 * l + 2`). -/
theorem twoPathArcChromaticIndex_lt_typeIArcChromaticIndex_completeGraph {l : ℕ} (hl : 2 ≤ l) :
    (completeGraph (Fin ((2 * l + 1).choose l + 1))).toDigraph.twoPathArcChromaticIndex <
      (completeGraph (Fin ((2 * l + 1).choose l + 1))).toDigraph.typeIArcChromaticIndex := by
  have htop := typeIArcChromaticIndex_completeGraph_odd_choose_succ l
  set n := (2 * l + 1).choose l + 1
  have hpair := twoPathArcChromaticIndex_completeGraph_le_succ n
  have hhalf :
      (completeGraph (Fin ((n + 1) / 2))).toDigraph.typeIArcChromaticIndex ≤ 2 * l := by
    rw [Digraph.typeIArcChromaticIndex_le_iff
      (completeGraph (Fin ((n + 1) / 2))).exists_typeIArcColorable_toDigraph,
      typeIArcColorable_completeGraph_iff]
    have hdiv : (2 * l) / 2 = l := by omega
    rw [hdiv]
    exact half_odd_choose_add_two_le_centralBinom hl
  omega

end CompleteGraphProper

section StarsAndOddPaths

private lemma connected_completeBipartiteGraph_one (Δ : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin Δ)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl 0, fun u ↦ ?_⟩; rcases u with a | _
  · rw [Subsingleton.elim a 0]
  · exact Adj.reachable (by simp)

private lemma star_ceil_product_bound (Δ : ℕ) :
    Δ ≤ (⌈2 * Real.sqrt Δ⌉₊ / 2) * (⌈2 * Real.sqrt Δ⌉₊ - ⌈2 * Real.sqrt Δ⌉₊ / 2) := by
  set k := ⌈2 * Real.sqrt Δ⌉₊
  have hsq_real : (4 * Δ : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (2 * Real.sqrt Δ) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
    have h2 : (2 * Real.sqrt Δ) ^ 2 = 4 * (Δ : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]; ring
    linarith
  have hsq : 4 * Δ ≤ k * k := by simpa [sq] using (show 4 * Δ ≤ k ^ 2 by exact_mod_cast hsq_real)
  set a := k / 2; set b := k - a
  have hk_ab : k * k ≤ 4 * (a * b) + 1 := by
    rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
    · have ha : a = m := by omega
      have hb : b = m := by omega
      rw [hm, ha, hb]; ring_nf; omega
    · have ha : a = m := by omega
      have hb : b = m + 1 := by omega
      rw [hm, ha, hb]; ring_nf; omega
  omega

private lemma star_aut_fixes_center {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (φ : (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.Iso
      (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph) :
    φ (Sum.inl 0) = Sum.inl 0 := by
  rcases hφ0 : φ (Sum.inl 0) with a | j₀
  · rw [Subsingleton.elim a 0]
  · exfalso
    let v₀ : Fin 1 ⊕ Fin Δ := Sum.inr ⟨0, by omega⟩
    let v₁ : Fin 1 ⊕ Fin Δ := Sum.inr ⟨1, by omega⟩
    have himg₀ := φ.map_rel_iff.mpr
      (show (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.Adj (Sum.inl 0) v₀ by simp [v₀])
    have himg₁ := φ.map_rel_iff.mpr
      (show (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.Adj (Sum.inl 0) v₁ by simp [v₁])
    rw [hφ0] at himg₀ himg₁
    rcases h0 : φ v₀ with a₀ | b₀
    · rcases h1 : φ v₁ with a₁ | b₁
      · have hv : v₀ = v₁ := φ.injective (by rw [h0, h1, Subsingleton.elim a₀ a₁])
        simp [v₀, v₁] at hv
      · rw [h1] at himg₁; simp at himg₁
    · rw [h0] at himg₀; simp at himg₀

private lemma star_not_adj_same_left {Δ : ℕ}
    (e : (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.arcSet)
    {x y : Fin 1} (h1 : e.1.1 = Sum.inl x) (h2 : e.1.2 = Sum.inl y) : False := by
  have he : (completeBipartiteGraph (Fin 1) (Fin Δ)).Adj e.1.1 e.1.2 := e.2
  rw [h1, h2] at he; simp at he

private lemma star_not_adj_same_right {Δ : ℕ}
    (e : (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.arcSet)
    {x y : Fin Δ} (h1 : e.1.1 = Sum.inr x) (h2 : e.1.2 = Sum.inr y) : False := by
  have he : (completeBipartiteGraph (Fin 1) (Fin Δ)).Adj e.1.1 e.1.2 := e.2
  rw [h1, h2] at he; simp at he

private lemma distTypeIArcColorable_completeBipartiteGraph_one {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.DistTypeIArcColorable
      ⌈2 * Real.sqrt Δ⌉₊ := by
  set k := ⌈2 * Real.sqrt Δ⌉₊; set a := k / 2; set b := k - a
  have hab : Δ ≤ a * b := star_ceil_product_bound Δ
  have hb_pos : 0 < b := by
    by_contra hb0; rw [show b = 0 by omega, mul_zero] at hab; omega
  have hdiv_lt : ∀ j : Fin Δ, j.1 / b < a := fun j ↦
    Nat.div_lt_of_lt_mul (by linarith [j.2, mul_comm a b])
  have hmod_lt : ∀ j : Fin Δ, a + j.1 % b < k := fun j ↦ by have := Nat.mod_lt j.1 hb_pos; omega
  let c : (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.arcSet → Fin k := fun e ↦
    match h1 : e.1.1, h2 : e.1.2 with
    | Sum.inl _, Sum.inr j => ⟨j.1 / b, lt_of_lt_of_le (hdiv_lt j) (Nat.div_le_self k 2)⟩
    | Sum.inr j, Sum.inl _ => ⟨a + j.1 % b, hmod_lt j⟩
    | Sum.inl _, Sum.inl _ => (star_not_adj_same_left e h1 h2).elim
    | Sum.inr _, Sum.inr _ => (star_not_adj_same_right e h1 h2).elim
  refine Digraph.distTypeIArcColorable_iff.mpr ⟨c, Digraph.isTypeIArcColoring_iff.mpr ?_,
    Digraph.isDistinguishingArcColoring_iff.mpr ?_⟩
  · intro u v w huv hvw heq
    have hval := congrArg Fin.val heq
    rcases u with _ | _ <;> rcases v with _ | v₂ <;> rcases w with _ | w₂
    · simp at huv
    · simp at huv
    · have := hdiv_lt v₂; dsimp [c] at hval; omega
    · simp at hvw
    · simp at hvw
    · have := hdiv_lt w₂; dsimp [c] at hval; omega
    · simp at huv
    · simp at huv
  · intro φ hφ
    rw [Digraph.arcColoringPreservedBy_iff] at hφ
    have hcenter := star_aut_fixes_center hΔ φ
    ext x; rcases x with x₁ | j
    · rw [Subsingleton.elim x₁ 0, hcenter]; rfl
    · have hadj_out :
          (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.Adj (Sum.inl 0) (Sum.inr j) := by
        simp
      have hadj_in :
          (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.Adj (Sum.inr j) (Sum.inl 0) := by
        simp
      have himg := φ.map_rel_iff.mpr hadj_out; rw [hcenter] at himg
      rcases hφj : φ (Sum.inr j) with _ | j'
      · rw [hφj] at himg; simp at himg
      · have hout := congrArg Fin.val (hφ hadj_out)
        have hin := congrArg Fin.val (hφ hadj_in)
        simp only [hcenter, hφj, c] at hout hin
        have hmod : j'.1 % b = j.1 % b := by omega
        have h1 := (Nat.div_add_mod j'.1 b).symm
        rw [hout, hmod] at h1
        exact congrArg Sum.inr (Fin.ext (h1.trans (Nat.div_add_mod j.1 b)))

private lemma star_distTwoPath_partition_bound {Δ m : ℕ}
    (hm : (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.DistTwoPathArcColorable m) :
    ∃ M s t : ℕ, M ≤ Δ ∧ M + s + t ≤ m ∧ Δ - M ≤ s * t ∧ (M < Δ → 1 ≤ s ∧ 1 ≤ t) := by
  classical
  obtain ⟨c, hc, hd⟩ := Digraph.distTwoPathArcColorable_iff.mp hm
  rw [Digraph.isTwoPathFreeArcColoring_iff] at hc
  rw [Digraph.isDistinguishingArcColoring_iff] at hd
  let cin : Fin Δ → Fin m := fun j ↦ c ⟨(Sum.inr j, Sum.inl 0), by simp⟩
  let cout : Fin Δ → Fin m := fun j ↦ c ⟨(Sum.inl 0, Sum.inr j), by simp⟩
  let Mset : Finset (Fin Δ) := Finset.univ.filter fun j ↦ cin j = cout j
  let Nset : Finset (Fin Δ) := Finset.univ \ Mset
  let Sset : Finset (Fin m) := Nset.image cin
  let Tset : Finset (Fin m) := Nset.image cout
  have hMN_card : #Mset + #Nset = Δ := by
    have h := card_sdiff_add_card_eq_card (subset_univ Mset)
    simp only [card_univ, Fintype.card_fin] at h; dsimp [Nset]; omega
  have hcin_inj_M : Set.InjOn cin Mset := fun i hi j _ heq ↦ by_contra fun hij ↦
    hc (u := Sum.inr j) (v := Sum.inl 0) (w := Sum.inr i) (by simp) (by simp)
      (fun h ↦ hij (Sum.inr.inj h).symm) (heq.symm.trans (mem_filter.mp hi).2)
  have hdisj_MS : Disjoint (Mset.image cin) Sset := Finset.disjoint_left.mpr fun _ hαM hαS ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hαM; obtain ⟨j, hj, hj_eq⟩ := mem_image.mp hαS
    exact hc (u := Sum.inr j) (v := Sum.inl 0) (w := Sum.inr i) (by simp) (by simp)
      (fun h ↦ (mem_sdiff.mp hj).2 ((Sum.inr.inj h).symm ▸ hi))
      (hj_eq.trans (mem_filter.mp hi).2)
  have hdisj_MT : Disjoint (Mset.image cin) Tset := Finset.disjoint_left.mpr fun _ hαM hαT ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hαM; obtain ⟨j, hj, hj_eq⟩ := mem_image.mp hαT
    exact hc (u := Sum.inr i) (v := Sum.inl 0) (w := Sum.inr j) (by simp) (by simp)
      (fun h ↦ (mem_sdiff.mp hj).2 ((Sum.inr.inj h) ▸ hi)) hj_eq.symm
  have hdisj_ST : Disjoint Sset Tset := Finset.disjoint_left.mpr fun _ hαS hαT ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hαS; obtain ⟨j, _, hj_eq⟩ := mem_image.mp hαT
    by_cases hij : i = j
    · subst hij; exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, hj_eq.symm⟩)
    · exact hc (u := Sum.inr i) (v := Sum.inl 0) (w := Sum.inr j) (by simp) (by simp)
        (fun h ↦ hij (Sum.inr.inj h)) hj_eq.symm
  have hsum_le : #Mset + #Sset + #Tset ≤ m := by
    have hM_img : #(Mset.image cin) = #Mset := card_image_of_injOn hcin_inj_M
    have hunion : #(Mset.image cin ∪ Sset ∪ Tset) = #(Mset.image cin) + #Sset + #Tset := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_MT, hdisj_ST⟩),
        card_union_of_disjoint hdisj_MS]
    have hle_univ : #(Mset.image cin ∪ Sset ∪ Tset) ≤ m := by
      simpa using card_le_univ (Mset.image cin ∪ Sset ∪ Tset)
    omega
  have hpair_inj : Set.InjOn (fun j : Fin Δ ↦ (cin j, cout j)) Nset := by
    intro i _ j _ heq; by_contra hij
    obtain ⟨hcin_eq, hcout_eq⟩ := Prod.mk.inj heq
    let eSwap : (Fin 1 ⊕ Fin Δ) ≃ (Fin 1 ⊕ Fin Δ) :=
      { toFun := Sum.map id (Equiv.swap i j), invFun := Sum.map id (Equiv.swap i j)
        left_inv := fun x ↦ by rcases x with _ | _ <;> simp
        right_inv := fun x ↦ by rcases x with _ | _ <;> simp }
    let φ : (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.Iso
        (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph :=
      { toEquiv := eSwap
        map_rel_iff' := fun {x y} ↦ by
          rcases x with _ | _ <;> rcases y with _ | _ <;> simp [eSwap] }
    have hpres :
        (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.ArcColoringPreservedBy c φ := by
      rw [Digraph.arcColoringPreservedBy_iff]; intro x y hxy
      rcases x with a | r <;> rcases y with b | r'
      · simp at hxy
      · rw [Subsingleton.elim a 0]
        by_cases hri : r' = i
        · subst hri; simpa [φ, eSwap, Equiv.swap_apply_left] using hcout_eq.symm
        · by_cases hrj : r' = j
          · subst hrj; simpa [φ, eSwap, Equiv.swap_apply_right] using hcout_eq
          · simp [φ, eSwap, Equiv.swap_apply_of_ne_of_ne hri hrj]
      · rw [Subsingleton.elim b 0]
        by_cases hri : r = i
        · subst hri; simpa [φ, eSwap, Equiv.swap_apply_left] using hcin_eq.symm
        · by_cases hrj : r = j
          · subst hrj; simpa [φ, eSwap, Equiv.swap_apply_right] using hcin_eq
          · simp [φ, eSwap, Equiv.swap_apply_of_ne_of_ne hri hrj]
      · simp at hxy
    have hid := congrArg (fun f : (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.Iso _ ↦
      f (Sum.inr i)) (hd φ hpres)
    simp [φ, eSwap, Equiv.swap_apply_left] at hid; exact hij hid.symm
  have hN_le : #Nset ≤ #Sset * #Tset := by
    have hsub : Nset.image (fun j ↦ (cin j, cout j)) ⊆ Sset ×ˢ Tset := fun p hp ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_image_of_mem cin hj, mem_image_of_mem cout hj⟩
    exact (card_image_of_injOn hpair_inj).symm ▸
      (card_le_card hsub).trans (card_product Sset Tset).le
  refine ⟨#Mset, #Sset, #Tset, by omega, hsum_le, by omega, fun hlt ↦ ?_⟩
  obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < #Nset)
  exact ⟨card_pos.mpr ⟨cin j, mem_image_of_mem cin hj⟩,
    card_pos.mpr ⟨cout j, mem_image_of_mem cout hj⟩⟩

/-- For every `Δ ≥ 4`, the distinguishing two-path arc-chromatic index of the symmetric directed
star `(completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph` equals `⌈2 * Real.sqrt Δ⌉₊`. -/
theorem distTwoPathArcChromaticIndex_completeBipartiteGraph_one {Δ : ℕ} (hΔ : 4 ≤ Δ) :
    (completeBipartiteGraph (Fin 1) (Fin Δ)).toDigraph.distTwoPathArcChromaticIndex =
      ⌈2 * Real.sqrt Δ⌉₊ := by
  have hconn := connected_completeBipartiteGraph_one Δ
  apply le_antisymm
  · exact (Digraph.distTwoPathArcChromaticIndex_le_iff
      hconn.exists_distTwoPathArcColorable_toDigraph).mpr
      (distTypeIArcColorable_completeBipartiteGraph_one (by omega)).distTwoPathArcColorable
  · rw [Digraph.le_distTwoPathArcChromaticIndex_iff
      hconn.exists_distTwoPathArcColorable_toDigraph]
    intro m hm hcol
    obtain ⟨M, s, t, hM_le, hsum, hprod, hpos⟩ := star_distTwoPath_partition_bound hcol
    have h4Δ : 4 * Δ ≤ m ^ 2 := by
      have hsq_le : (M + s + t) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hsum 2
      by_cases hM_eq : M = Δ
      · subst hM_eq; nlinarith
      · obtain ⟨hs1, ht1⟩ := hpos (by omega)
        have hΔM : Δ ≤ M + s * t := by omega
        have hst : 4 * (s * t) ≤ (s + t) ^ 2 := by nlinarith [sq_nonneg ((s : ℤ) - t)]
        nlinarith
    have hm_ge : ⌈2 * Real.sqrt Δ⌉₊ ≤ m := by
      rw [Nat.ceil_le]
      have h1 : (2 * Real.sqrt Δ) ^ 2 = 4 * (Δ : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]; ring
      have h2 : (4 * Δ : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast h4Δ
      nlinarith [Real.sqrt_nonneg Δ, Nat.cast_nonneg (α := ℝ) m]
    omega

/-- Sharpness of `4 ≤ Δ` for symmetric directed stars: at `Δ = 3`, the distinguishing two-path
arc-chromatic index of `(completeBipartiteGraph (Fin 1) (Fin 3)).toDigraph` is `3`, strictly less
than `⌈2 * Real.sqrt 3⌉₊ = 4`. -/
theorem distTwoPathArcChromaticIndex_completeBipartiteGraph_one_three :
    (completeBipartiteGraph (Fin 1) (Fin 3)).toDigraph.distTwoPathArcChromaticIndex = 3 := by
  have hconn := connected_completeBipartiteGraph_one 3
  rw [Digraph.distTwoPathArcChromaticIndex_eq_iff hconn.exists_distTwoPathArcColorable_toDigraph]
  refine ⟨?_, fun m hm hcol ↦ ?_⟩
  · let c : (completeBipartiteGraph (Fin 1) (Fin 3)).toDigraph.arcSet → Fin 3 := fun e ↦
      match h1 : e.1.1, h2 : e.1.2 with
      | Sum.inl _, Sum.inr j => j
      | Sum.inr j, Sum.inl _ => j
      | Sum.inl _, Sum.inl _ => (star_not_adj_same_left e h1 h2).elim
      | Sum.inr _, Sum.inr _ => (star_not_adj_same_right e h1 h2).elim
    refine Digraph.distTwoPathArcColorable_iff.mpr
      ⟨c, Digraph.isTwoPathFreeArcColoring_iff.mpr ?_,
        Digraph.isDistinguishingArcColoring_iff.mpr ?_⟩
    · intro u v w huv hvw huw heq
      rcases u with u₁ | _ <;> rcases v with _ | _ <;> rcases w with w₁ | _
      · simp at huv
      · simp at huv
      · exact huw (congrArg Sum.inl (Subsingleton.elim u₁ w₁))
      · simp at hvw
      · simp at hvw
      · exact huw (congrArg Sum.inr heq)
      · simp at huv
      · simp at huv
    · intro φ hφ
      rw [Digraph.arcColoringPreservedBy_iff] at hφ
      have hcenter := star_aut_fixes_center (by omega) φ
      ext x; rcases x with x₁ | j
      · rw [Subsingleton.elim x₁ 0, hcenter]; rfl
      · have hadj :
            (completeBipartiteGraph (Fin 1) (Fin 3)).toDigraph.Adj (Sum.inl 0) (Sum.inr j) := by
          simp
        have himg := φ.map_rel_iff.mpr hadj; rw [hcenter] at himg
        rcases hφj : φ (Sum.inr j) with _ | j'
        · rw [hφj] at himg; simp at himg
        · have heq := hφ hadj; simp only [hcenter, hφj, c] at heq; exact congrArg Sum.inr heq
  · obtain ⟨M, s, t, hM_le, hsum, hprod, _⟩ := star_distTwoPath_partition_bound hcol
    have h3M : 3 ≤ M + s * t := by omega
    interval_cases M <;> nlinarith

private lemma pathGraph_odd_aut_zero_end {k : ℕ} (hk : 1 ≤ k)
    (ψ : (pathGraph (2 * k + 1)).Aut) :
    (ψ ⟨0, by omega⟩).1 = 0 ∨ (ψ ⟨0, by omega⟩).1 = 2 * k := by
  by_contra hmid; push Not at hmid; obtain ⟨hpos, hne_end⟩ := hmid
  let z := ψ ⟨0, by omega⟩
  have hz_lt : z.1 < 2 * k := by have := z.2; omega
  let a : Fin (2 * k + 1) := ⟨z.1 - 1, by omega⟩
  let b : Fin (2 * k + 1) := ⟨z.1 + 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hpre_a : (pathGraph (2 * k + 1)).Adj ⟨0, by omega⟩ (ψ.symm a) := by
    simpa [z] using ψ.symm.map_adj_iff.mpr
      (show (pathGraph (2 * k + 1)).Adj z a by rw [pathGraph_adj]; right; dsimp [a]; omega)
  have hpre_b : (pathGraph (2 * k + 1)).Adj ⟨0, by omega⟩ (ψ.symm b) := by
    simpa [z] using ψ.symm.map_adj_iff.mpr
      (show (pathGraph (2 * k + 1)).Adj z b by rw [pathGraph_adj]; left; rfl)
  rw [pathGraph_adj] at hpre_a hpre_b; dsimp at hpre_a hpre_b
  exact hab (ψ.symm.injective (Fin.ext (by omega)))

/-- For every `k ≥ 1`, the symmetric directed odd path `(pathGraph (2 * k + 1)).toDigraph` has
distinguishing two-path arc-chromatic index `2` (strictly smaller than its distinguishing type I
arc-chromatic index `3`). -/
theorem distTwoPathArcChromaticIndex_pathGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph (2 * k + 1)).toDigraph.distTwoPathArcChromaticIndex = 2 := by
  set n := 2 * k + 1
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  rw [Digraph.distTwoPathArcChromaticIndex_eq_iff hconn.exists_distTwoPathArcColorable_toDigraph]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · let c : (pathGraph n).toDigraph.arcSet → Fin 2 :=
      fun e ↦ ⟨(min e.1.1.1 e.1.2.1) % 2, Nat.mod_lt _ (by omega)⟩
    refine Digraph.distTwoPathArcColorable_iff.mpr
      ⟨c, Digraph.isTwoPathFreeArcColoring_iff.mpr ?_,
        isDistinguishingArcColoring_toDigraph_iff.mpr ?_⟩
    · intro u v w huv hvw huw heq
      rw [toDigraph_adj, pathGraph_adj] at huv hvw
      have huw' : u.1 ≠ w.1 := Fin.val_ne_of_ne huw
      have hval := congrArg Fin.val heq; dsimp only [c] at hval; omega
    · intro ψ hψ
      rw [Digraph.arcColoringPreservedBy_iff] at hψ
      have h0 : (ψ ⟨0, by omega⟩).1 = 0 := by
        rcases pathGraph_odd_aut_zero_end hk ψ with h0 | hend
        · exact h0
        · exfalso
          have hadj01 : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
            rw [pathGraph_adj]; left; rfl
          have himg01 := ψ.map_adj_iff.mpr hadj01
          rw [pathGraph_adj, hend] at himg01
          have h1 : (ψ ⟨1, by omega⟩).1 = 2 * k - 1 := by have := (ψ ⟨1, by omega⟩).2; omega
          have hpres := congrArg Fin.val (hψ hadj01)
          simp only [toDigraphAutEquiv_symm_apply, c, hend, h1] at hpres; omega
      have hall : ∀ m : ℕ, ∀ hm : m < n, (ψ ⟨m, hm⟩).1 = m := fun m ↦ by
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm; rcases m with _ | r
          · exact h0
          · have hadj : (pathGraph n).Adj ⟨r, by omega⟩ ⟨r + 1, hm⟩ := by
              rw [pathGraph_adj]; left; rfl
            have himg := ψ.map_adj_iff.mpr hadj
            rw [pathGraph_adj, ih r (Nat.lt_succ_self r) (by omega)] at himg
            rcases himg with hfwd | hbwd
            · exact hfwd.symm
            · exfalso
              have hprev := ih (r - 1) (by omega) (by omega)
              have heq_fin : (⟨r - 1, by omega⟩ : Fin n) = ⟨r + 1, hm⟩ :=
                ψ.injective (Fin.ext (by omega))
              have := congrArg Fin.val heq_fin; dsimp at this; omega
      ext x; exact hall x.1 x.2
  · have hadj01 : (pathGraph n).toDigraph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [toDigraph_adj, pathGraph_adj]; left; rfl
    have hadj12 : (pathGraph n).toDigraph.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by
      rw [toDigraph_adj, pathGraph_adj]; left; rfl
    interval_cases m
    · exact fun h ↦ (Digraph.distTwoPathArcColorable_zero_iff.mp h).1.false ⟨(_, _), hadj01⟩
    · rintro h; obtain ⟨c, hc, _⟩ := Digraph.distTwoPathArcColorable_iff.mp h
      exact Digraph.isTwoPathFreeArcColoring_iff.mp hc hadj01 hadj12
        (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega) (Subsingleton.elim _ _)

end StarsAndOddPaths

section CompleteGraphDistinguishing

private lemma connected_completeGraph_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (completeGraph (Fin n)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, hn⟩, fun u ↦ ?_⟩
  by_cases hu : u = ⟨0, hn⟩
  · subst hu; exact .rfl
  · exact Adj.reachable (Ne.symm hu)

private lemma isDistinguishing_of_isTypeI_completeGraph {V : Type*} {α : Type*}
    {c : (completeGraph V).toDigraph.arcSet → α}
    (hc : (completeGraph V).toDigraph.IsTypeIArcColoring c) :
    (completeGraph V).toDigraph.IsDistinguishingArcColoring c := by
  rw [Digraph.isTypeIArcColoring_iff] at hc
  rw [Digraph.isDistinguishingArcColoring_iff]
  intro φ hφ
  rw [Digraph.arcColoringPreservedBy_iff] at hφ
  ext u
  change φ u = u
  by_contra huv
  have huv_ne : u ≠ φ u := Ne.symm huv
  have huv' : (completeGraph V).toDigraph.Adj u (φ u) := huv_ne
  have hvw' : (completeGraph V).toDigraph.Adj (φ u) (φ (φ u)) := φ.injective.ne huv_ne
  exact hc huv' hvw' (hφ huv').symm

private lemma exists_list_family_with_two_sdiff {l m : ℕ} (hl : 2 ≤ l) (hm_ge : 6 ≤ m)
    (hm_le : m ≤ (2 * l).choose l) :
    ∃ L : Fin m → Finset (Fin (2 * l)),
      (∀ i, #(L i) = l) ∧ Injective L ∧
        ∀ i : Fin m, ∃ j : Fin m, j ≠ i ∧ 2 ≤ #(L i \ L j) := by
  classical
  by_cases hl2 : l = 2
  · subst hl2
    have hm6 : m = 6 := by
      have : (2 * 2).choose 2 = 6 := by decide
      omega
    subst hm6
    let P : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
    have hP_card : Fintype.card P = 6 := by rw [Fintype.card_coe]; decide
    let e : Fin 6 ≃ P := (Fintype.equivFinOfCardEq hP_card).symm
    refine ⟨fun i ↦ (e i).1, fun i ↦ (mem_powersetCard.mp (e i).2).2,
      fun i j hij ↦ e.injective (Subtype.ext hij), fun i ↦ ?_⟩
    let C : Finset (Fin 4) := Finset.univ \ (e i).1
    have hC_card : #C = 2 := by
      have hi_card : #(e i).1 = 2 := (mem_powersetCard.mp (e i).2).2
      have htot := card_sdiff_add_card_eq_card (subset_univ (e i).1)
      simp only [card_univ, Fintype.card_fin, hi_card] at htot; dsimp [C]; omega
    have hCP : C ∈ P := mem_powersetCard.mpr ⟨subset_univ C, hC_card⟩
    let j : Fin 6 := e.symm ⟨C, hCP⟩
    have hj_eq : (e j).1 = C := congrArg Subtype.val (e.apply_symm_apply ⟨C, hCP⟩)
    refine ⟨j, fun hji ↦ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := card_pos.mp (by rw [(mem_powersetCard.mp (e i).2).2]; omega)
      exact (mem_sdiff.mp (hj_eq ▸ hji ▸ hx)).2 hx
    · have hsdiff : (e i).1 \ (e j).1 = (e i).1 := by
        rw [hj_eq]; ext x; simp only [C, mem_sdiff, mem_univ, true_and, not_not, and_self]
      rw [hsdiff, (mem_powersetCard.mp (e i).2).2]
  · have hl3 : 3 ≤ l := by omega
    let S₀ : Finset (Fin (2 * l)) :=
      (Finset.univ : Finset (Fin l)).map ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    let S₁ : Finset (Fin (2 * l)) := Finset.univ \ S₀
    have hdisj : Disjoint S₀ S₁ := disjoint_sdiff_self_right
    have hunion : S₀ ∪ S₁ = Finset.univ := union_sdiff_of_subset (subset_univ S₀)
    have hcard₀ : #S₀ = l := by simp [S₀]
    have hcard₁ : #S₁ = l := by
      have h := card_sdiff_add_card_eq_card (subset_univ S₀)
      simp only [card_univ, Fintype.card_fin, hcard₀] at h; dsimp [S₁]; omega
    have hS₀_ne_S₁ : S₀ ≠ S₁ := fun heq ↦ by
      have h0 : Fin.castLE (by omega) (⟨0, by omega⟩ : Fin l) ∈ S₀ :=
        mem_map_of_mem _ (mem_univ _)
      exact (mem_sdiff.mp (heq ▸ h0)).2 h0
    let P : Finset (Finset (Fin (2 * l))) := (Finset.univ : Finset (Fin (2 * l))).powersetCard l
    have hS₀_P : S₀ ∈ P := mem_powersetCard.mpr ⟨subset_univ _, hcard₀⟩
    have hS₁_P : S₁ ∈ P.erase S₀ := mem_erase.mpr ⟨hS₀_ne_S₁.symm,
      mem_powersetCard.mpr ⟨subset_univ _, hcard₁⟩⟩
    let P' : Finset (Finset (Fin (2 * l))) := (P.erase S₀).erase S₁
    have hP'_card : m - 2 ≤ Fintype.card P' := by
      rw [Fintype.card_coe]
      have hc1 := card_erase_of_mem hS₀_P
      have hc2 : #P' = #(P.erase S₀) - 1 := card_erase_of_mem hS₁_P
      have hcP : #P = (2 * l).choose l := by simp [P]
      omega
    let emb : Fin (m - 2) ↪ P' :=
      Function.Embedding.trans ⟨Fin.castLE hP'_card, Fin.castLE_injective hP'_card⟩
        (Fintype.equivFin P').symm.toEmbedding
    let L : Fin m → Finset (Fin (2 * l)) := fun i ↦
      if i.1 = 0 then S₀ else if i.1 = 1 then S₁ else (emb ⟨i.1 - 2, by omega⟩).1
    have hL_card : ∀ i : Fin m, #(L i) = l := fun i ↦ by
      dsimp only [L]; split_ifs
      · exact hcard₀
      · exact hcard₁
      · exact (mem_powersetCard.mp (mem_of_mem_erase (mem_of_mem_erase (emb _).2))).2
    have hL_inj : Injective L := by
      intro i j hij; dsimp only [L] at hij
      have hnot0 : ∀ r : Fin (m - 2), (emb r).1 ≠ S₀ := fun r hr ↦
        (mem_erase.mp (mem_of_mem_erase (emb r).2)).1 hr
      have hnot1 : ∀ r : Fin (m - 2), (emb r).1 ≠ S₁ := fun r hr ↦ (mem_erase.mp (emb r).2).1 hr
      by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      · exact Fin.ext (hi0.trans hj0.symm)
      · by_cases hj1 : j.1 = 1
        · simp only [hi0, hj1, ↓reduceIte] at hij; exact absurd hij hS₀_ne_S₁
        · simp only [hi0, hj0, hj1, ↓reduceIte] at hij; exact absurd hij.symm (hnot0 _)
      · by_cases hi1 : i.1 = 1
        · simp only [hi1, hj0, ↓reduceIte] at hij; exact absurd hij.symm hS₀_ne_S₁
        · simp only [hi0, hi1, hj0, ↓reduceIte] at hij; exact absurd hij (hnot0 _)
      · by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
        · exact Fin.ext (hi1.trans hj1.symm)
        · simp only [hi1, hj0, hj1, ↓reduceIte] at hij; exact absurd hij.symm (hnot1 _)
        · simp only [hi0, hi1, hj1, ↓reduceIte] at hij; exact absurd hij (hnot1 _)
        · simp only [hi0, hi1, hj0, hj1, ↓reduceIte] at hij
          have hval := congrArg Fin.val (emb.injective (Subtype.ext hij))
          dsimp at hval; exact Fin.ext (by omega)
    refine ⟨L, hL_card, hL_inj, fun i ↦ ?_⟩
    let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
    have hLi₀ : L i₀ = S₀ := by simp [L, i₀]
    have hLi₁ : L i₁ = S₁ := by simp [L, i₁]
    by_cases hi0 : i = i₀
    · subst hi0; refine ⟨i₁, fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this, ?_⟩
      rw [hLi₀, hLi₁, hdisj.sdiff_eq_left, hcard₀]; omega
    · by_cases hi1 : i = i₁
      · subst hi1; refine ⟨i₀, fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this, ?_⟩
        rw [hLi₁, hLi₀, hdisj.symm.sdiff_eq_left, hcard₁]; omega
      · have hdisj_part : Disjoint (L i \ S₀) (L i \ S₁) :=
          Finset.disjoint_left.mpr fun x hx0 hx1 ↦
            (mem_union.mp (hunion ▸ mem_univ x)).elim (mem_sdiff.mp hx0).2 (mem_sdiff.mp hx1).2
        have hunion_part : (L i \ S₀) ∪ (L i \ S₁) = L i := by
          ext x; simp only [mem_union, mem_sdiff]
          exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
            if hx0 : x ∈ S₀ then Or.inr ⟨hx, Finset.disjoint_left.mp hdisj hx0⟩
            else Or.inl ⟨hx, hx0⟩⟩
        have hsum_card : #(L i \ S₀) + #(L i \ S₁) = l := by
          rw [← card_union_of_disjoint hdisj_part, hunion_part, hL_card i]
        by_cases hc0 : 2 ≤ #(L i \ S₀)
        · exact ⟨i₀, Ne.symm hi0, hLi₀ ▸ hc0⟩
        · exact ⟨i₁, Ne.symm hi1, by rw [hLi₁]; omega⟩

/-- Infinitely many complete symmetric digraphs satisfy a strict inequality between their
distinguishing two-path and distinguishing type I arc-chromatic indices: for every `l ≥ 2` and
`n = (2 * l + 1).choose l + 1`, the distinguishing two-path arc-chromatic index of
`(completeGraph (Fin n)).toDigraph` is at most `2 * l + 1`, strictly smaller than its
distinguishing type I arc-chromatic index `2 * l + 2`. -/
theorem distTwoPathArcChromaticIndex_lt_distTypeIArcChromaticIndex_completeGraph
    {l : ℕ} (hl : 2 ≤ l) :
    (completeGraph (Fin ((2 * l + 1).choose l + 1))).toDigraph.distTwoPathArcChromaticIndex <
      (completeGraph (Fin ((2 * l + 1).choose l + 1))).toDigraph.distTypeIArcChromaticIndex := by
  classical
  have htop := typeIArcChromaticIndex_completeGraph_odd_choose_succ l
  set n := (2 * l + 1).choose l + 1; set m := (n + 1) / 2
  have hn_ge : 11 ≤ n := by have := four_mul_add_two_le_odd_choose hl; omega
  have hconn := connected_completeGraph_of_pos (n := n) (by omega)
  obtain ⟨L, hL_card, hL_inj, hL_two⟩ :=
    exists_list_family_with_two_sdiff hl (m := m) (by omega)
      (half_odd_choose_add_two_le_centralBinom hl)
  have hsdiff_ne : ∀ a b : Fin m, a ≠ b → (L b \ L a).Nonempty := fun a b hab ↦
    nonempty_iff_ne_empty.mpr fun hemp ↦ hab (hL_inj (eq_of_subset_of_card_le
      (sdiff_eq_empty_iff_subset.mp hemp) (by rw [hL_card a, hL_card b]))).symm
  let c₀ : Fin m → Fin m → Fin (2 * l) := fun a b ↦
    if hab : a = b then ⟨0, by omega⟩ else (hsdiff_ne a b hab).choose
  have hc₀_mem : ∀ {a b : Fin m}, a ≠ b → c₀ a b ∈ L b \ L a := fun {a b} hab ↦ by
    dsimp only [c₀]
    split_ifs with h
    · exact absurd h hab
    · exact (hsdiff_ne a b hab).choose_spec
  let jOf : Fin m → Fin m := fun i ↦ (hL_two i).choose
  have hjOf_ne : ∀ i : Fin m, jOf i ≠ i := fun i ↦ (hL_two i).choose_spec.1
  have hα_ex : ∀ i : Fin m, ∃ α ∈ L i \ L (jOf i), α ≠ c₀ (jOf i) i := fun i ↦ by
    have hcard_er : 0 < #((L i \ L (jOf i)).erase (c₀ (jOf i) i)) := by
      have h1 := pred_card_le_card_erase (s := L i \ L (jOf i)) (a := c₀ (jOf i) i)
      have h2 : 2 ≤ #(L i \ L (jOf i)) := (hL_two i).choose_spec.2
      omega
    obtain ⟨α, hα⟩ := card_pos.mp hcard_er
    exact ⟨α, (mem_erase.mp hα).2, (mem_erase.mp hα).1⟩
  let αOf : Fin m → Fin (2 * l) := fun i ↦ (hα_ex i).choose
  have hαOf_mem : ∀ i : Fin m, αOf i ∈ L i \ L (jOf i) := fun i ↦ (hα_ex i).choose_spec.1
  have hαOf_ne : ∀ i : Fin m, αOf i ≠ c₀ (jOf i) i := fun i ↦ (hα_ex i).choose_spec.2
  let q : Fin n → Fin m := fun x ↦ ⟨x.1 / 2, by omega⟩
  let c : (completeGraph (Fin n)).toDigraph.arcSet → Fin (2 * l + 1) := fun e ↦
    if q e.1.1 = q e.1.2 then Fin.last (2 * l)
    else if e.1.1.1 = 2 * (jOf (q e.1.2)).1 ∧ e.1.2.1 = 2 * (q e.1.2).1 then
      (αOf (q e.1.2)).castSucc
    else (c₀ (q e.1.1) (q e.1.2)).castSucc
  have hinter : ∀ ⦃x y : Fin n⦄ (hxy : x ≠ y) (hq : q x ≠ q y),
      ∃ β : Fin (2 * l), c ⟨(x, y), hxy⟩ = β.castSucc ∧ β ∈ L (q y) \ L (q x) := by
    intro x y hxy hq; dsimp only [c]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    split_ifs with hrec
    · refine ⟨αOf (q y), rfl, ?_⟩
      have hqx : q x = jOf (q y) := Fin.ext (by
        have hx_eq := hrec.1; change x.1 / 2 = (jOf (q y)).1; omega)
      rw [hqx]; exact hαOf_mem (q y)
    · exact ⟨c₀ (q x) (q y), rfl, hc₀_mem hq⟩
  have hlast_iff : ∀ ⦃x y : Fin n⦄ (hxy : x ≠ y),
      c ⟨(x, y), hxy⟩ = Fin.last (2 * l) ↔ q x = q y := fun x y hxy ↦
    ⟨fun h ↦ by_contra fun hq ↦ let ⟨β, hβ, _⟩ := hinter hxy hq
      Fin.castSucc_ne_last β (hβ.symm.trans h),
      fun hq ↦ by dsimp only [c]; exact ite_eq_left_iff.mpr fun h ↦ absurd hq h⟩
  have hub : (completeGraph (Fin n)).toDigraph.distTwoPathArcChromaticIndex ≤ 2 * l + 1 := by
    rw [Digraph.distTwoPathArcChromaticIndex_le_iff
        hconn.exists_distTwoPathArcColorable_toDigraph,
      Digraph.distTwoPathArcColorable_iff]
    refine ⟨c, Digraph.isTwoPathFreeArcColoring_iff.mpr ?_,
      Digraph.isDistinguishingArcColoring_iff.mpr ?_⟩
    · intro u v w huv hvw huw heq
      have huv' : u ≠ v := huv; have hvw' : v ≠ w := hvw
      by_cases hq₁ : q u = q v
      · by_cases hq₂ : q v = q w
        · have := congrArg Fin.val hq₁; have := congrArg Fin.val hq₂
          have := Fin.val_ne_of_ne huv'; have := Fin.val_ne_of_ne hvw'
          have := Fin.val_ne_of_ne huw; dsimp [q] at *; omega
        · obtain ⟨β, hβ, _⟩ := hinter hvw' hq₂
          exact Fin.castSucc_ne_last β (hβ.symm.trans (heq.symm.trans ((hlast_iff huv').mpr hq₁)))
      · by_cases hq₂ : q v = q w
        · obtain ⟨β, hβ, _⟩ := hinter huv' hq₁
          exact Fin.castSucc_ne_last β (hβ.symm.trans (heq.trans ((hlast_iff hvw').mpr hq₂)))
        · obtain ⟨β₁, hβ₁, hm₁⟩ := hinter huv' hq₁
          obtain ⟨β₂, hβ₂, hm₂⟩ := hinter hvw' hq₂
          have hβeq : β₁ = β₂ := Fin.castSucc_inj.mp (hβ₁.symm.trans (heq.trans hβ₂))
          exact (mem_sdiff.mp hm₂).2 (hβeq ▸ (mem_sdiff.mp hm₁).1)
    · intro φ hφ
      rw [Digraph.arcColoringPreservedBy_iff] at hφ
      have hq_pair : ∀ x y : Fin n, q x = q y ↔ q (φ x) = q (φ y) := fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [← hlast_iff hxy, ← hlast_iff (φ.injective.ne hxy), hφ hxy]
      have hq_fix : ∀ x : Fin n, q (φ x) = q x := fun x ↦ by
        by_contra hqx
        have hqx' : q x ≠ q (φ x) := Ne.symm hqx
        have hxy : x ≠ φ x := fun h ↦ hqx' (congrArg q h)
        have hqy' : q (φ x) ≠ q (φ (φ x)) := fun h ↦ hqx' ((hq_pair x (φ x)).mpr h)
        have hyz : φ x ≠ φ (φ x) := fun h ↦ hqy' (congrArg q h)
        obtain ⟨β₁, hβ₁, hm₁⟩ := hinter hxy hqx'
        obtain ⟨β₂, hβ₂, hm₂⟩ := hinter hyz hqy'
        have hβeq : β₂ = β₁ := Fin.castSucc_inj.mp (hβ₂.symm.trans ((hφ hxy).trans hβ₁))
        exact (mem_sdiff.mp hm₂).2 (hβeq ▸ (mem_sdiff.mp hm₁).1)
      apply RelIso.ext; intro x; simp only [RelIso.refl_apply]; by_contra hφx
      have hx_ne : (φ x).1 ≠ x.1 := Fin.val_ne_of_ne hφx
      have hx_div : (φ x).1 / 2 = x.1 / 2 := congrArg Fin.val (hq_fix x)
      let i : Fin m := q x
      have hi_def : x.1 / 2 = i.1 := rfl
      have hi_odd : 2 * i.1 + 1 < n := by have := x.2; have := (φ x).2; omega
      let u₀ : Fin n := ⟨2 * i.1, by omega⟩; let v₀ : Fin n := ⟨2 * i.1 + 1, hi_odd⟩
      have hu₀_val : u₀.1 = 2 * i.1 := rfl; have hv₀_val : v₀.1 = 2 * i.1 + 1 := rfl
      have hqu₀ : q u₀ = i := Fin.ext (by dsimp [q]; omega)
      have hqv₀ : q v₀ = i := Fin.ext (by dsimp [q]; omega)
      have hφu₀_div : (φ u₀).1 / 2 = i.1 := by
        have h := congrArg Fin.val (hq_fix u₀); dsimp [q] at h; omega
      have hφv₀_div : (φ v₀).1 / 2 = i.1 := by
        have h := congrArg Fin.val (hq_fix v₀); dsimp [q] at h; omega
      have hφu₀_eq_v₀ : φ u₀ = v₀ := by
        by_contra hne
        have hne_val := Fin.val_ne_of_ne hne
        have hu_fix : φ u₀ = u₀ := Fin.ext (by omega)
        have hv_ne_u : φ v₀ ≠ u₀ := hu_fix ▸ φ.injective.ne
          (fun h ↦ by have hv := congrArg Fin.val h; omega)
        have hne_val2 := Fin.val_ne_of_ne hv_ne_u
        have hv_fix : φ v₀ = v₀ := Fin.ext (by omega)
        by_cases hxe : x.1 = 2 * i.1
        · exact hφx (Fin.ext (hxe.trans hu₀_val.symm) ▸ hu_fix)
        · exact hφx ((show x = v₀ from Fin.ext (by omega)) ▸ hv_fix)
      let w₀ : Fin n := ⟨2 * (jOf i).1, by have := (jOf i).2; omega⟩
      have hqw₀ : q w₀ = jOf i := Fin.ext (by dsimp [q, w₀]; omega)
      have hq_wu : q w₀ ≠ q u₀ := by rw [hqw₀, hqu₀]; exact hjOf_ne i
      have hwu : w₀ ≠ u₀ := fun h ↦ hq_wu (congrArg q h)
      have hc_wu : c ⟨(w₀, u₀), hwu⟩ = (αOf i).castSucc := by
        dsimp only [c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_wu,
          ite_eq_left_iff.mpr fun hnot ↦ absurd (by rw [hqu₀]; exact ⟨rfl, rfl⟩) hnot, hqu₀]
      have hq_φwu : q (φ w₀) ≠ q v₀ := by rw [hq_fix w₀, hqw₀, hqv₀]; exact hjOf_ne i
      have hφw_v : φ w₀ ≠ v₀ := fun h ↦ hq_φwu (congrArg q h)
      have hc_φwu : c ⟨(φ w₀, v₀), hφw_v⟩ = (c₀ (jOf i) i).castSucc := by
        have hnot_rec : ¬ ((φ w₀).1 = 2 * (jOf (q v₀)).1 ∧ v₀.1 = 2 * (q v₀).1) := by
          rw [hqv₀]; rintro ⟨_, hv_even⟩; omega
        dsimp only [c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_φwu,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot_rec, hq_fix w₀, hqw₀, hqv₀]
      have hpres' : c ⟨(φ w₀, v₀), hφw_v⟩ = c ⟨(w₀, u₀), hwu⟩ := by
        convert hφ hwu using 2; exact Subtype.ext (Prod.ext rfl hφu₀_eq_v₀.symm)
      rw [hc_φwu, hc_wu] at hpres'
      exact hαOf_ne i (Fin.castSucc_inj.mp hpres').symm
  have hlb : 2 * l + 2 ≤ (completeGraph (Fin n)).toDigraph.distTypeIArcChromaticIndex :=
    htop.symm.trans_le hconn.typeIArcChromaticIndex_toDigraph_le_distTypeIArcChromaticIndex
  omega

end CompleteGraphDistinguishing

section CompleteGraphConjecture

private lemma distTypeIArcColorable_completeGraph_self (n : ℕ) :
    (completeGraph (Fin n)).toDigraph.DistTypeIArcColorable n := by
  have htypeI : (completeGraph (Fin n)).toDigraph.IsTypeIArcColoring (fun e ↦ e.1.2) :=
    Digraph.isTypeIArcColoring_iff.mpr fun _ _ _ _ hvw ↦ hvw
  exact Digraph.distTypeIArcColorable_iff.mpr
    ⟨fun e ↦ e.1.2, htypeI, isDistinguishing_of_isTypeI_completeGraph htypeI⟩

private lemma not_twoPathArcColorable_two_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ (completeGraph (Fin n)).toDigraph.TwoPathArcColorable 2 := by
  rw [Digraph.twoPathArcColorable_iff]; rintro ⟨c, hc⟩
  rw [Digraph.isTwoPathFreeArcColoring_iff] at hc
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  have h01 : v₀ ≠ v₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀, v₁] at this; omega
  have h12 : v₁ ≠ v₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [v₁, v₂] at this; omega
  have h20 : v₂ ≠ v₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [v₂, v₀] at this; omega
  have := Fin.val_ne_of_ne (hc h01 h12 (Ne.symm h20))
  have := Fin.val_ne_of_ne (hc h12 h20 (Ne.symm h01))
  have := Fin.val_ne_of_ne (hc h20 h01 (Ne.symm h12))
  have := (c ⟨(v₀, v₁), h01⟩).2; have := (c ⟨(v₁, v₂), h12⟩).2; have := (c ⟨(v₂, v₀), h20⟩).2
  omega

/-- On `(completeGraph (Fin 3)).toDigraph`, the two-path arc-chromatic index equals `3`. -/
theorem twoPathArcChromaticIndex_completeGraph_three :
    (completeGraph (Fin 3)).toDigraph.twoPathArcChromaticIndex = 3 := by
  rw [Digraph.twoPathArcChromaticIndex_eq_iff
    (completeGraph (Fin 3)).exists_twoPathArcColorable_toDigraph]
  exact ⟨(distTypeIArcColorable_completeGraph_self 3).typeIArcColorable.twoPathArcColorable,
    fun _ hm hcol ↦ not_twoPathArcColorable_two_completeGraph (by omega) (hcol.mono (by omega))⟩

/-- On `(completeGraph (Fin 3)).toDigraph`, the distinguishing two-path arc-chromatic index equals
`3`. -/
theorem distTwoPathArcChromaticIndex_completeGraph_three :
    (completeGraph (Fin 3)).toDigraph.distTwoPathArcChromaticIndex = 3 := by
  have hconn := connected_completeGraph_of_pos (n := 3) (by omega)
  exact le_antisymm
    ((Digraph.distTwoPathArcChromaticIndex_le_iff
      hconn.exists_distTwoPathArcColorable_toDigraph).mpr
      (distTypeIArcColorable_completeGraph_self 3).distTwoPathArcColorable)
    (twoPathArcChromaticIndex_completeGraph_three.symm.trans_le
      hconn.twoPathArcChromaticIndex_toDigraph_le_distTwoPathArcChromaticIndex)

/-- Disproof of the unguarded complete-graph recursion at `n = 3`:
`distTwoPathArcChromaticIndex = 3`, whereas
`twoPathArcChromaticIndex (completeGraph (Fin ((3 + 1) / 2))) + 1 = 1 + 1 = 2`. -/
theorem conjecture_unguarded_false_three :
    (completeGraph (Fin 3)).toDigraph.distTwoPathArcChromaticIndex ≠
      (completeGraph (Fin ((3 + 1) / 2))).toDigraph.twoPathArcChromaticIndex + 1 := by
  rw [distTwoPathArcChromaticIndex_completeGraph_three]
  change 3 ≠ (completeGraph (Fin 2)).toDigraph.twoPathArcChromaticIndex + 1
  rw [Digraph.twoPathArcChromaticIndex_completeGraph_fin_two]; decide

/-- On `(completeGraph (Fin 4)).toDigraph`, the two-path arc-chromatic index equals `3`. -/
theorem twoPathArcChromaticIndex_completeGraph_four :
    (completeGraph (Fin 4)).toDigraph.twoPathArcChromaticIndex = 3 := by
  apply le_antisymm
  · have hle := twoPathArcChromaticIndex_completeGraph_le_succ 4
    change (completeGraph (Fin 4)).toDigraph.twoPathArcChromaticIndex ≤
      (completeGraph (Fin 2)).toDigraph.typeIArcChromaticIndex + 1 at hle
    rwa [Digraph.typeIArcChromaticIndex_completeGraph_fin_two] at hle
  · rw [Digraph.le_twoPathArcChromaticIndex_iff
      (completeGraph (Fin 4)).exists_twoPathArcColorable_toDigraph]
    exact fun _ _ hcol ↦
      not_twoPathArcColorable_two_completeGraph (by omega) (hcol.mono (by omega))

private def kleinPerm : Fin 3 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 1 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 2 => Equiv.swap 0 3 * Equiv.swap 1 2

private lemma kleinPerm_zero_ne (r : Fin 3) : kleinPerm r 0 ≠ 0 := by fin_cases r <;> decide

private def matchPairs (u₀ v₀ : Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p ↦
    p.1 ≠ p.2 ∧ (p.1 ∈ ({u₀, v₀} : Finset (Fin 4)) ↔ p.2 ∈ ({u₀, v₀} : Finset (Fin 4)))

private lemma card_matchPairs {u₀ v₀ : Fin 4} (h : u₀ ≠ v₀) : #(matchPairs u₀ v₀) = 4 := by
  revert h; fin_cases u₀ <;> fin_cases v₀ <;> decide

private lemma kleinPerm_mem_matchPairs (r : Fin 3) {u₀ v₀ : Fin 4} (h : u₀ ≠ v₀)
    (p : Fin 4 × Fin 4) (hp : p ∈ matchPairs u₀ v₀) :
    (kleinPerm r p.1, kleinPerm r p.2) ∈ matchPairs u₀ v₀ := by
  revert h hp; fin_cases r <;> fin_cases u₀ <;> fin_cases v₀ <;> fin_cases p <;> decide

private lemma bipPairs_exists_kleinPerm (S : Finset (Fin 4)) (hS : #S = 2) :
    ∃ r : Fin 3, ∀ p ∈ S ×ˢ (Finset.univ \ S),
      (kleinPerm r p.1, kleinPerm r p.2) ∈ S ×ˢ (Finset.univ \ S) := by
  revert hS S; decide

private lemma bipPairs_kleinPerm_agree (S₁ S₂ : Finset (Fin 4)) (hS₁ : #S₁ = 2) (hS₂ : #S₂ = 2)
    (hdisj : Disjoint (S₁ ×ˢ (Finset.univ \ S₁)) (S₂ ×ˢ (Finset.univ \ S₂))) (r : Fin 3)
    (hr : ∀ p ∈ S₁ ×ˢ (Finset.univ \ S₁),
      (kleinPerm r p.1, kleinPerm r p.2) ∈ S₁ ×ˢ (Finset.univ \ S₁)) :
    ∀ p ∈ S₂ ×ˢ (Finset.univ \ S₂),
      (kleinPerm r p.1, kleinPerm r p.2) ∈ S₂ ×ˢ (Finset.univ \ S₂) := by
  revert hS₁ hS₂ hdisj hr S₁ S₂ r; decide

private noncomputable def colorClass {n k : ℕ}
    (c : (completeGraph (Fin n)).toDigraph.arcSet → Fin k) (α : Fin k) :
    Finset (Fin n × Fin n) := by
  classical exact Finset.univ.filter fun p ↦ ∃ h : p.1 ≠ p.2, c ⟨p, h⟩ = α

private lemma colorClass_pairwise_disjoint {n k : ℕ}
    (c : (completeGraph (Fin n)).toDigraph.arcSet → Fin k) :
    Pairwise fun α β : Fin k ↦ Disjoint (colorClass c α) (colorClass c β) := by
  classical
  intro α β hαβ
  exact Finset.disjoint_left.mpr fun p hpα hpβ ↦ by
    simp only [colorClass] at hpα hpβ
    exact hαβ ((mem_filter.mp hpα).2.choose_spec.symm.trans (mem_filter.mp hpβ).2.choose_spec)

private lemma sum_card_colorClass_three {n : ℕ}
    (c : (completeGraph (Fin n)).toDigraph.arcSet → Fin 3) :
    #(colorClass c 0) + #(colorClass c 1) + #(colorClass c 2) =
      #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) := by
  classical
  have hbiU : Finset.univ.biUnion (colorClass c) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 := by
    ext p; simp only [mem_biUnion, mem_univ, true_and, colorClass, mem_filter]
    exact ⟨fun ⟨_, hne, _⟩ ↦ hne, fun hne ↦ ⟨c ⟨p, hne⟩, hne, rfl⟩⟩
  have hsum : ∑ α : Fin 3, #(colorClass c α) =
      #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) := by
    rw [← card_biUnion (fun _ _ _ _ h ↦ colorClass_pairwise_disjoint c h), hbiU]
  simpa [Fin.sum_univ_three, add_assoc] using hsum

private lemma twoPathFree_colorClass_dichotomy {n k : ℕ}
    {c : (completeGraph (Fin n)).toDigraph.arcSet → Fin k}
    (hc : (completeGraph (Fin n)).toDigraph.IsTwoPathFreeArcColoring c) (α : Fin k) :
    (∃ u₀ v₀ : Fin n, u₀ ≠ v₀ ∧
      ∀ p ∈ colorClass c α, p.1 ≠ p.2 ∧
        (p.1 ∈ ({u₀, v₀} : Finset (Fin n)) ↔ p.2 ∈ ({u₀, v₀} : Finset (Fin n))))
    ∨ (∃ S T : Finset (Fin n), Disjoint S T ∧ #S + #T ≤ n ∧ colorClass c α ⊆ S ×ˢ T) := by
  classical
  rw [Digraph.isTwoPathFreeArcColoring_iff] at hc
  have hmem_iff : ∀ {p : Fin n × Fin n},
      p ∈ colorClass c α ↔ ∃ h : p.1 ≠ p.2, c ⟨p, h⟩ = α := by simp [colorClass]
  by_cases h2c : ∃ u₀ v₀ : Fin n, ∃ h₀ : u₀ ≠ v₀,
      c ⟨(u₀, v₀), h₀⟩ = α ∧ c ⟨(v₀, u₀), h₀.symm⟩ = α
  · obtain ⟨u₀, v₀, h₀, hc_uv, hc_vu⟩ := h2c
    have hlock : ∀ {x y : Fin n} (hxy : x ≠ y),
        c ⟨(x, y), hxy⟩ = α → c ⟨(y, x), hxy.symm⟩ = α →
        ∀ {p : Fin n × Fin n} (hp : p.1 ≠ p.2), c ⟨p, hp⟩ = α →
          (p.1 = x → p.2 = y) ∧ (p.2 = x → p.1 = y) := by
      intro x y hxy h1 h2 p hp hpc
      refine ⟨fun hpx ↦ by_contra fun hpy ↦ ?_, fun hpy ↦ by_contra fun hpx ↦ ?_⟩
      · have h' : x ≠ p.2 := hpx ▸ hp
        have hc' : c ⟨(x, p.2), h'⟩ = α := by
          convert hpc using 2; exact Subtype.ext (Prod.ext hpx.symm rfl)
        exact hc hxy.symm h' (Ne.symm hpy) (h2.trans hc'.symm)
      · have h' : p.1 ≠ x := hpy ▸ hp
        have hc' : c ⟨(p.1, x), h'⟩ = α := by
          convert hpc using 2; exact Subtype.ext (Prod.ext rfl hpy.symm)
        exact hc h' hxy hpx (hc'.trans h1.symm)
    refine Or.inl ⟨u₀, v₀, h₀, fun p hp ↦ ?_⟩
    obtain ⟨hp_ne, hp_c⟩ := hmem_iff.mp hp
    have hl1 := hlock h₀ hc_uv hc_vu hp_ne hp_c
    have hl2 := hlock h₀.symm hc_vu hc_uv hp_ne hp_c
    simp only [mem_insert, mem_singleton]
    exact ⟨hp_ne, ⟨fun h ↦ h.elim (Or.inr ∘ hl1.1) (Or.inl ∘ hl2.1),
      fun h ↦ h.elim (Or.inr ∘ hl1.2) (Or.inl ∘ hl2.2)⟩⟩
  · push Not at h2c
    let S : Finset (Fin n) := (colorClass c α).image Prod.fst
    let T : Finset (Fin n) := (colorClass c α).image Prod.snd
    have hST_disj : Disjoint S T := Finset.disjoint_left.mpr fun v hvS hvT ↦ by
      obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hvS; obtain ⟨p₂, hp₂, hp₂_eq⟩ := mem_image.mp hvT
      obtain ⟨h1, hc1⟩ := hmem_iff.mp hp₁; obtain ⟨h2, hc2⟩ := hmem_iff.mp hp₂
      have h2' : p₂.1 ≠ p₁.1 := hp₂_eq ▸ h2
      have hc2' : c ⟨(p₂.1, p₁.1), h2'⟩ = α := by
        convert hc2 using 2; exact Subtype.ext (Prod.ext rfl hp₂_eq.symm)
      by_cases huw : p₂.1 = p₁.2
      · have hc2'' : c ⟨(p₁.2, p₁.1), h1.symm⟩ = α := by
          convert hc2' using 2; exact Subtype.ext (Prod.ext huw.symm rfl)
        exact h2c p₁.1 p₁.2 h1 hc1 hc2''
      · exact hc h2' h1 huw (hc2'.trans hc1.symm)
    have hST_sum : #S + #T ≤ n := by
      have := card_le_univ (S ∪ T); rw [card_union_of_disjoint hST_disj] at this; simpa using this
    exact Or.inr ⟨S, T, hST_disj, hST_sum, fun p hp ↦
      mem_product.mpr ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩⟩

/-- On `(completeGraph (Fin 4)).toDigraph`, the distinguishing two-path arc-chromatic index equals
`4`. -/
theorem distTwoPathArcChromaticIndex_completeGraph_four :
    (completeGraph (Fin 4)).toDigraph.distTwoPathArcChromaticIndex = 4 := by
  classical
  have hconn := connected_completeGraph_of_pos (n := 4) (by omega)
  rw [Digraph.distTwoPathArcChromaticIndex_eq_iff hconn.exists_distTwoPathArcColorable_toDigraph]
  refine ⟨(distTypeIArcColorable_completeGraph_self 4).distTwoPathArcColorable,
    fun m hm hcol ↦ ?_⟩
  obtain ⟨c, hc, hd⟩ := Digraph.distTwoPathArcColorable_iff.mp (hcol.mono (by omega : m ≤ 3))
  have hcls : ∀ α : Fin 3, #(colorClass c α) ≤ 4 ∧ (#(colorClass c α) = 4 →
      (∃ u₀ v₀ : Fin 4, u₀ ≠ v₀ ∧ colorClass c α = matchPairs u₀ v₀) ∨
      (∃ S : Finset (Fin 4), #S = 2 ∧ colorClass c α = S ×ˢ (Finset.univ \ S))) := fun α ↦ by
    rcases twoPathFree_colorClass_dichotomy hc α with
      ⟨u₀, v₀, h₀, hsub⟩ | ⟨S, T, hST_d, hST_s, hsub⟩
    · have hsub' : colorClass c α ⊆ matchPairs u₀ v₀ :=
        fun p hp ↦ mem_filter.mpr ⟨mem_univ p, hsub p hp⟩
      exact ⟨(card_le_card hsub').trans (card_matchPairs h₀).le, fun h4 ↦ Or.inl ⟨u₀, v₀, h₀,
        eq_of_subset_of_card_le hsub' (by rw [card_matchPairs h₀, h4])⟩⟩
    · have hprod : #S * #T ≤ 4 := by nlinarith [sq_nonneg ((#S : ℤ) - #T)]
      have hle1 : #(colorClass c α) ≤ #S * #T := (card_le_card hsub).trans (card_product S T).le
      refine ⟨hle1.trans hprod, fun h4 ↦ ?_⟩
      have hST4 : #S * #T = 4 := by omega
      have hS2 : #S = 2 := by nlinarith [sq_nonneg ((#S : ℤ) - 2)]
      have hB_sub' : colorClass c α ⊆ S ×ˢ (Finset.univ \ S) :=
        hsub.trans (product_subset_product_right (subset_sdiff.mpr ⟨subset_univ T, hST_d.symm⟩))
      have hcompl : #(Finset.univ \ S) = 2 := by
        have htot := card_sdiff_add_card_eq_card (subset_univ S)
        simp only [card_univ, Fintype.card_fin, hS2] at htot; omega
      exact Or.inr ⟨S, hS2,
        eq_of_subset_of_card_le hB_sub' (by rw [card_product, hS2, hcompl, h4])⟩
  have hsum3 : #(colorClass c 0) + #(colorClass c 1) + #(colorClass c 2) = 12 :=
    (sum_card_colorClass_three c).trans (by decide)
  have := (hcls 0).1; have := (hcls 1).1; have := (hcls 2).1
  have hB4 : ∀ α : Fin 3, #(colorClass c α) = 4 := fun α ↦ by fin_cases α <;> (dsimp; omega)
  obtain ⟨r, hr⟩ : ∃ r : Fin 3, ∀ α : Fin 3, ∀ p ∈ colorClass c α,
      (kleinPerm r p.1, kleinPerm r p.2) ∈ colorClass c α := by
    by_cases hbip_ex : ∃ α₀ : Fin 3, ∃ S₀ : Finset (Fin 4),
        #S₀ = 2 ∧ colorClass c α₀ = S₀ ×ˢ (Finset.univ \ S₀)
    · obtain ⟨α₀, S₀, hS₀, hBα₀⟩ := hbip_ex
      obtain ⟨r, hr₀⟩ := bipPairs_exists_kleinPerm S₀ hS₀
      refine ⟨r, fun α p hp ↦ ?_⟩
      rcases (hcls α).2 (hB4 α) with ⟨u₀, v₀, h₀, hBM⟩ | ⟨S, hS, hBS⟩
      · rw [hBM] at hp ⊢; exact kleinPerm_mem_matchPairs r h₀ p hp
      · by_cases hα : α = α₀
        · subst hα; rw [hBα₀] at hp ⊢; exact hr₀ p hp
        · have hd_α : Disjoint (S₀ ×ˢ (Finset.univ \ S₀)) (S ×ˢ (Finset.univ \ S)) := by
            rw [← hBα₀, ← hBS]; exact colorClass_pairwise_disjoint c (Ne.symm hα)
          rw [hBS] at hp ⊢; exact bipPairs_kleinPerm_agree S₀ S hS₀ hS hd_α r hr₀ p hp
    · refine ⟨0, fun α p hp ↦ ?_⟩
      rcases (hcls α).2 (hB4 α) with ⟨u₀, v₀, h₀, hBM⟩ | ⟨S, hS, hBS⟩
      · rw [hBM] at hp ⊢; exact kleinPerm_mem_matchPairs 0 h₀ p hp
      · exact False.elim (hbip_ex ⟨α, S, hS, hBS⟩)
  let φ : (completeGraph (Fin 4)).toDigraph.Iso (completeGraph (Fin 4)).toDigraph :=
    { toEquiv := kleinPerm r, map_rel_iff' := by simp }
  have hpres : (completeGraph (Fin 4)).toDigraph.ArcColoringPreservedBy c φ := by
    rw [Digraph.arcColoringPreservedBy_iff]; intro u v huv
    have himg := hr (c ⟨(u, v), huv⟩) (u, v)
      (by dsimp only [colorClass]; exact mem_filter.mpr ⟨mem_univ _, huv, rfl⟩)
    dsimp only [colorClass] at himg
    exact (mem_filter.mp himg).2.choose_spec
  have hid := congrArg (fun f : (completeGraph (Fin 4)).toDigraph.Iso _ ↦ f 0)
    (Digraph.isDistinguishingArcColoring_iff.mp hd φ hpres)
  exact kleinPerm_zero_ne r hid

/-- Disproof of the unguarded complete-graph recursion at `n = 4`:
`distTwoPathArcChromaticIndex = 4`, whereas
`twoPathArcChromaticIndex (completeGraph (Fin ((4 + 1) / 2))) + 1 = 1 + 1 = 2`. -/
theorem conjecture_unguarded_false_four :
    (completeGraph (Fin 4)).toDigraph.distTwoPathArcChromaticIndex ≠
      (completeGraph (Fin ((4 + 1) / 2))).toDigraph.twoPathArcChromaticIndex + 1 := by
  rw [distTwoPathArcChromaticIndex_completeGraph_four]
  change 4 ≠ (completeGraph (Fin 2)).toDigraph.twoPathArcChromaticIndex + 1
  rw [Digraph.twoPathArcChromaticIndex_completeGraph_fin_two]; decide

private lemma card_inter_pair_le_one {α : Type*} [DecidableEq α] (F : Finset α) {x y : α}
    (h : ¬ (x ∈ F ∧ y ∈ F)) : #(F ∩ {x, y}) ≤ 1 := by
  by_cases hx : x ∈ F
  · refine (card_le_card (t := {x}) fun z hz ↦ ?_).trans (card_singleton x).le
    rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz'
    · exact mem_singleton_self _
    · exact absurd ⟨hx, mem_singleton.mp hz' ▸ (mem_inter.mp hz).1⟩ h
  · refine (card_le_card (t := {y}) fun z hz ↦ ?_).trans (card_singleton y).le
    rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz'
    · exact absurd (mem_inter.mp hz).1 hx
    · exact hz'

private lemma fin_three_twoPathFree_card_le_four (F : Finset (Fin 3 × Fin 3))
    (hoff : ∀ p ∈ F, p.1 ≠ p.2)
    (h2p : ∀ u v w : Fin 3, (u, v) ∈ F → (v, w) ∈ F → u ≠ w → False) : #F ≤ 4 := by
  have hsub : F ⊆ ({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) ∪
      ({(1, 0), (0, 2)} ∪ {(2, 0), (2, 1)}) := fun p hp ↦ by
    have hne := hoff p hp; revert hne; fin_cases p <;> decide
  have h1 := card_inter_pair_le_one F (x := (0, 1)) (y := (1, 2))
    fun ⟨ha, hb⟩ ↦ h2p 0 1 2 ha hb (by decide)
  have h2 := card_inter_pair_le_one F (x := (1, 0)) (y := (0, 2))
    fun ⟨ha, hb⟩ ↦ h2p 1 0 2 ha hb (by decide)
  have h3 : #(F ∩ {(2, 0), (2, 1)}) ≤ 2 := (card_le_card inter_subset_right).trans (by decide)
  have hcov : F = F ∩ {(0, 1), (1, 2)} ∪ (F ∩ {(1, 0), (0, 2)} ∪ F ∩ {(2, 0), (2, 1)}) := by
    rw [← inter_union_distrib_left, ← inter_union_distrib_left, inter_eq_left.mpr hsub]
  have hu1 := card_union_le (F ∩ {(0, 1), (1, 2)}) (F ∩ {(1, 0), (0, 2)} ∪ F ∩ {(2, 0), (2, 1)})
  have hu2 := card_union_le (F ∩ {(1, 0), (0, 2)}) (F ∩ {(2, 0), (2, 1)})
  have hcard_eq := congrArg card hcov; omega

private lemma not_twoPathArcColorable_three_completeGraph_five :
    ¬ (completeGraph (Fin 5)).toDigraph.TwoPathArcColorable 3 := by
  classical
  rw [Digraph.twoPathArcColorable_iff]; rintro ⟨c, hc⟩
  have hle6 : ∀ α : Fin 3, #(colorClass c α) ≤ 6 := fun α ↦ by
    rcases twoPathFree_colorClass_dichotomy hc α with
      ⟨u₀, v₀, h₀, hsub⟩ | ⟨S, T, _, hST_s, hsub⟩
    · let R : Finset (Fin 5) := Finset.univ \ {u₀, v₀}
      have hR_card : Fintype.card R = 3 := by
        rw [Fintype.card_coe]
        have htot := card_sdiff_add_card_eq_card (subset_univ ({u₀, v₀} : Finset (Fin 5)))
        simp only [card_univ, Fintype.card_fin, card_pair h₀] at htot; dsimp [R]; omega
      let e : Fin 3 ≃ R := (Fintype.equivFinOfCardEq hR_card).symm
      let F : Finset (Fin 3 × Fin 3) :=
        Finset.univ.filter fun q ↦ ((e q.1).1, (e q.2).1) ∈ colorClass c α
      have hF_le : #F ≤ 4 := fin_three_twoPathFree_card_le_four F
        (fun q hq hqq ↦ (hsub _ (mem_filter.mp hq).2).1 (congrArg (fun i ↦ (e i).1) hqq))
        (fun u v w huv hvw huw ↦ by
          have ha := (mem_filter.mp huv).2; have hb := (mem_filter.mp hvw).2
          simp only [colorClass, mem_filter, mem_univ, true_and] at ha hb
          obtain ⟨h1, hc1⟩ := ha; obtain ⟨h2, hc2⟩ := hb
          exact Digraph.isTwoPathFreeArcColoring_iff.mp hc h1 h2
            (fun h ↦ huw (e.injective (Subtype.ext h))) (hc1.trans hc2.symm))
      let imgF : Finset (Fin 5 × Fin 5) := F.image fun q ↦ ((e q.1).1, (e q.2).1)
      have hB_sub : colorClass c α ⊆ insert (u₀, v₀) (insert (v₀, u₀) imgF) := fun p hp ↦ by
        obtain ⟨hp_ne, hp_iff⟩ := hsub p hp
        by_cases hx : p.1 ∈ ({u₀, v₀} : Finset (Fin 5))
        · have hy := hp_iff.mp hx; simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
          · exact absurd (hxu.trans hyu.symm) hp_ne
          · rw [show p = (u₀, v₀) from Prod.ext hxu hyv]; exact mem_insert_self _ _
          · rw [show p = (v₀, u₀) from Prod.ext hxv hyu]
            exact mem_insert_of_mem (mem_insert_self _ _)
          · exact absurd (hxv.trans hyv.symm) hp_ne
        · have hy : p.2 ∉ ({u₀, v₀} : Finset (Fin 5)) := fun h ↦ hx (hp_iff.mpr h)
          let q : Fin 3 × Fin 3 := (e.symm ⟨p.1, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩,
            e.symm ⟨p.2, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩)
          have hqp : ((e q.1).1, (e q.2).1) = p :=
            Prod.ext (congrArg Subtype.val (e.apply_symm_apply _))
              (congrArg Subtype.val (e.apply_symm_apply _))
          exact mem_insert_of_mem (mem_insert_of_mem
            (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ q, hqp.symm ▸ hp⟩, hqp⟩))
      have h1 := card_insert_le (u₀, v₀) (insert (v₀, u₀) imgF)
      have h2 := card_insert_le (v₀, u₀) imgF
      have h3 : #imgF ≤ #F := card_image_le
      exact (card_le_card hB_sub).trans (by omega)
    · have hB_le : #(colorClass c α) ≤ #S * #T := (card_le_card hsub).trans (card_product S T).le
      have : 4 * (#S * #T) ≤ (#S + #T) ^ 2 := by nlinarith [sq_nonneg ((#S : ℤ) - #T)]
      nlinarith
  have hsum3 : #(colorClass c 0) + #(colorClass c 1) + #(colorClass c 2) = 20 :=
    (sum_card_colorClass_three c).trans (by decide)
  have := hle6 0; have := hle6 1; have := hle6 2; omega

/-- On `(completeGraph (Fin 5)).toDigraph`, the two-path arc-chromatic index equals `4`. -/
theorem twoPathArcChromaticIndex_completeGraph_five :
    (completeGraph (Fin 5)).toDigraph.twoPathArcChromaticIndex = 4 := by
  apply le_antisymm
  · have hle := twoPathArcChromaticIndex_completeGraph_le_succ 5
    change (completeGraph (Fin 5)).toDigraph.twoPathArcChromaticIndex ≤
      (completeGraph (Fin 3)).toDigraph.typeIArcChromaticIndex + 1 at hle
    have hK3 : (completeGraph (Fin 3)).toDigraph.typeIArcChromaticIndex ≤ 3 :=
      (Digraph.typeIArcChromaticIndex_le_iff
        (completeGraph (Fin 3)).exists_typeIArcColorable_toDigraph).mpr
        (distTypeIArcColorable_completeGraph_self 3).typeIArcColorable
    omega
  · rw [Digraph.le_twoPathArcChromaticIndex_iff
      (completeGraph (Fin 5)).exists_twoPathArcColorable_toDigraph]
    exact fun _ _ hcol ↦
      not_twoPathArcColorable_three_completeGraph_five (hcol.mono (by omega))

/-- On `(completeGraph (Fin 5)).toDigraph`, the distinguishing two-path arc-chromatic index equals
`4`. -/
theorem distTwoPathArcChromaticIndex_completeGraph_five :
    (completeGraph (Fin 5)).toDigraph.distTwoPathArcChromaticIndex = 4 := by
  have hconn := connected_completeGraph_of_pos (n := 5) (by omega)
  apply le_antisymm
  · have htypeI4 : (completeGraph (Fin 5)).toDigraph.TypeIArcColorable 4 := by
      rw [typeIArcColorable_completeGraph_iff]; decide
    obtain ⟨c, hc⟩ := Digraph.typeIArcColorable_iff.mp htypeI4
    exact (Digraph.distTwoPathArcChromaticIndex_le_iff
      hconn.exists_distTwoPathArcColorable_toDigraph).mpr
      (Digraph.distTwoPathArcColorable_iff.mpr
        ⟨c, hc.isTwoPathFreeArcColoring, isDistinguishing_of_isTypeI_completeGraph hc⟩)
  · exact twoPathArcChromaticIndex_completeGraph_five.symm.trans_le
      hconn.twoPathArcChromaticIndex_toDigraph_le_distTwoPathArcChromaticIndex

/-- Unconditional verification of the complete-graph recursion at `n = 5`: both sides equal
`4`. -/
theorem distTwoPathArcChromaticIndex_completeGraph_five_eq :
    (completeGraph (Fin 5)).toDigraph.distTwoPathArcChromaticIndex =
      (completeGraph (Fin ((5 + 1) / 2))).toDigraph.twoPathArcChromaticIndex + 1 := by
  rw [distTwoPathArcChromaticIndex_completeGraph_five]
  change 4 = (completeGraph (Fin 3)).toDigraph.twoPathArcChromaticIndex + 1
  rw [twoPathArcChromaticIndex_completeGraph_three]

/-- Conditional corollary of `Digraph.DistTwoPathCompleteConjecture`: under the conjecture, for
every `n ≥ 5`, the distinguishing two-path arc-chromatic index of
`(completeGraph (Fin n)).toDigraph` equals one plus the two-path arc-chromatic index of
`(completeGraph (Fin ((n + 1) / 2))).toDigraph`. -/
theorem distTwoPathArcChromaticIndex_completeGraph_of_conjecture
    (h : Digraph.DistTwoPathCompleteConjecture) {n : ℕ} (hn : 5 ≤ n) :
    (completeGraph (Fin n)).toDigraph.distTwoPathArcChromaticIndex =
      (completeGraph (Fin ((n + 1) / 2))).toDigraph.twoPathArcChromaticIndex + 1 :=
  Digraph.distTwoPathCompleteConjecture_iff.mp h n hn

end CompleteGraphConjecture

end Papers.arxiv_2506_13979
