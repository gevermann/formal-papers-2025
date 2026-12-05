module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Goedgebeur, Jorik Jooken, Michiel
   Provoost, Carol T. Zamfirescu, "On a conjecture of Faudree and Schelp", arXiv:2506.09667,
   https://arxiv.org/abs/2506.09667v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09667.Defs
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Smallest 8-Vertex Counterexamples to the Faudree–Schelp Conjecture (`arXiv:2506.09667`)

This module formalizes Proposition 1 and the properties of the four 8-vertex graphs in Figure 1
(`\label{fig:smallest}`, `revision.tex:134-180`) of Jan Goedgebeur, Jorik Jooken, Michiel
Provoost, and Carol T. Zamfirescu, *On a conjecture of Faudree and Schelp*
(`arXiv:2506.09667v1`), under standard Lean axioms:

1. **Symmetry, edge counts, cubic regularity, and pairwise non-isomorphism**: the involution
   `fig1SwapPerm` giving `fig1Graph b₁ b₂ ≃g fig1Graph b₂ b₁`, exact edge counts `12, 13, 13, 14`,
   3-regularity of `fig1Graph false false`, and pairwise non-isomorphism of the three counterexample
   isomorphism classes on 8 vertices.
2. **Hamiltonian-connectedness and failure of $\mathfrak{P}_5$**: every `fig1Graph b₁ b₂` is
   Hamiltonian-connected (satisfies $\mathfrak{P}_8$), has no simple path of length `4` between
   vertices `2` and `3` (printed labels `3` and `4`), fails $\mathfrak{P}_5$, and disproves
   `FaudreeSchelpConjecture`.
3. **Planarity and $K_{3,3}$-minor non-planarity**: an explicit straight-line planar drawing in `ℂ`
   for `fig1Graph true false`, transferring topological planarity to `fig1Graph false false` and
   `fig1Graph false true`, together with a $K_{3,3}$-minor model in `fig1Graph true true` proving
   both `¬ (fig1Graph true true).IsTopologicallyPlanar` and
   `¬ (fig1Graph true true).IsWagnerPlanar`.
4. **Order and size minimality**: every finite graph on fewer than 8 vertices satisfies
   `FaudreeSchelpConjectureFor`, so every counterexample has at least 8 vertices and at least 12
   edges. The companion module `Papers.arxiv_2506_09667.SmallestClassification` completes
   Proposition 1 and Figure 1 by proving that every 8-vertex counterexample is isomorphic to one
   of the three `fig1Graph` classes and that `fig1Graph false false` is the unique 12-edge
   counterexample.

## Main declarations

* `Papers.arxiv_2506_09667.fig1SwapPerm`, `Papers.arxiv_2506_09667.fig1GraphSwapIso`,
  `Papers.arxiv_2506_09667.card_edgeFinset_fig1Graph`,
  `Papers.arxiv_2506_09667.isRegularOfDegree_fig1Graph_false_false`,
  `Papers.arxiv_2506_09667.isEmpty_iso_fig1Graph_false_false_true_false`,
  `Papers.arxiv_2506_09667.isEmpty_iso_fig1Graph_false_false_true_true`,
  `Papers.arxiv_2506_09667.isEmpty_iso_fig1Graph_true_false_true_true`.
* `Papers.arxiv_2506_09667.isHamiltonianConnected_fig1Graph`,
  `Papers.arxiv_2506_09667.hasPathOfOrder_eight_fig1Graph`,
  `Papers.arxiv_2506_09667.not_exists_path_len_four_fig1Graph`,
  `Papers.arxiv_2506_09667.not_hasPathOfOrder_five_fig1Graph`,
  `Papers.arxiv_2506_09667.not_faudreeSchelpConjectureFor_fig1Graph`,
  `Papers.arxiv_2506_09667.not_faudreeSchelpConjecture`.
* `Papers.arxiv_2506_09667.isTopologicallyPlanar_fig1Graph_true_false`,
  `Papers.arxiv_2506_09667.isTopologicallyPlanar_fig1Graph_false_false`,
  `Papers.arxiv_2506_09667.isTopologicallyPlanar_fig1Graph_false_true`,
  `Papers.arxiv_2506_09667.isMinor_completeBipartiteGraph_fin3_fig1Graph_true_true`,
  `Papers.arxiv_2506_09667.not_isTopologicallyPlanar_fig1Graph_true_true`,
  `Papers.arxiv_2506_09667.not_isWagnerPlanar_fig1Graph_true_true`.
* `Papers.arxiv_2506_09667.faudreeSchelpConjectureFor_of_card_lt_eight`,
  `Papers.arxiv_2506_09667.eight_le_card_of_not_faudreeSchelpConjectureFor`,
  `Papers.arxiv_2506_09667.twelve_le_card_edgeFinset_of_not_faudreeSchelpConjectureFor`.

## Source correspondence

* Section 2, Proposition 1 and Figure 1 (`\label{fig:smallest}`, `revision.tex:134-180`):
  all declarations in this module (with exact 8-vertex classification and 12-edge uniqueness in
  `Papers.arxiv_2506_09667.SmallestClassification`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09667

open Complex Finset Function Set SimpleGraph

/-! ### 1. Symmetry, Edge Counts, Cubic Regularity, and Non-Isomorphism -/

private def fig1SwapFun : Fin 8 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

/-- Involution on `Fin 8` fixing `0` and `1` and swapping `2 ↔ 3`, `4 ↔ 5`, and `6 ↔ 7`. -/
def fig1SwapPerm : Equiv.Perm (Fin 8) where
  toFun := fig1SwapFun
  invFun := fig1SwapFun
  left_inv := by decide
  right_inv := by decide

/-- Graph isomorphism swapping the two dashed edges of `fig1Graph`. -/
def fig1GraphSwapIso (b₁ b₂ : Bool) : fig1Graph b₁ b₂ ≃g fig1Graph b₂ b₁ where
  toEquiv := fig1SwapPerm
  map_rel_iff' := by
    intro u v; simp only [fig1Graph_adj]; revert u v b₁ b₂; decide

/-- Edge count of `fig1Graph b₁ b₂`: `12` with neither dashed edge, `13` with one, and `14` with
both. -/
theorem card_edgeFinset_fig1Graph (b₁ b₂ : Bool) :
    (fig1Graph b₁ b₂).edgeFinset.card =
      12 + (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by
  have h2 := SimpleGraph.two_mul_card_edgeFinset (G := fig1Graph b₁ b₂)
  have hcnt :
      (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ (fig1Graph b₁ b₂).Adj p.1 p.2).card =
        2 * (12 + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)) := by
    revert b₁ b₂; decide
  rw [hcnt] at h2; omega

/-- The base 12-edge counterexample `fig1Graph false false` is cubic (3-regular). -/
theorem isRegularOfDegree_fig1Graph_false_false :
    (fig1Graph false false).IsRegularOfDegree 3 := by
  intro v; rw [← SimpleGraph.card_neighborFinset_eq_degree]; revert v; decide

private lemma isEmpty_iso_of_card_ne {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hne : G.edgeFinset.card ≠ H.edgeFinset.card) : IsEmpty (G ≃g H) :=
  ⟨fun e ↦ hne e.card_edgeFinset_eq⟩

/-- `fig1Graph false false` (12 edges) is not isomorphic to `fig1Graph true false` (13 edges). -/
theorem isEmpty_iso_fig1Graph_false_false_true_false :
    IsEmpty (fig1Graph false false ≃g fig1Graph true false) :=
  isEmpty_iso_of_card_ne (by simp [card_edgeFinset_fig1Graph])

/-- `fig1Graph false false` (12 edges) is not isomorphic to `fig1Graph true true` (14 edges). -/
theorem isEmpty_iso_fig1Graph_false_false_true_true :
    IsEmpty (fig1Graph false false ≃g fig1Graph true true) :=
  isEmpty_iso_of_card_ne (by simp [card_edgeFinset_fig1Graph])

/-- `fig1Graph true false` (13 edges) is not isomorphic to `fig1Graph true true` (14 edges). -/
theorem isEmpty_iso_fig1Graph_true_false_true_true :
    IsEmpty (fig1Graph true false ≃g fig1Graph true true) :=
  isEmpty_iso_of_card_ne (by simp [card_edgeFinset_fig1Graph])

/-! ### 2. Hamiltonian-Connectedness ($\mathfrak{P}_8$) and Failure of $\mathfrak{P}_5$ -/

private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (l : List V),
      l.IsChain (fun a b ↦ G.Adj a b) → l.head? = some u → l.getLast? = some v →
      { p : G.Walk u v // p.support = l }
  | _, _, [], _, hhead, _ => by simp at hhead
  | _, _, [a], _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast; exact ⟨Walk.nil, rfl⟩
  | u, v, a :: b :: rest, hch, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.isChain_cons_cons] at hch
    obtain ⟨q, hq⟩ := walkOfChain (b :: rest) hch.2 rfl
      (by simpa only [List.getLast?_cons_cons] using hlast)
    exact ⟨Walk.cons hch.1 q, by simp [hq]⟩

private def fig1HamPathTable (u v : Fin 8) : List (Fin 8) :=
  if u < v then
    match u.val, v.val with
    | 0, 1 => [0, 2, 3, 7, 6, 5, 4, 1] | 0, 2 => [0, 1, 4, 5, 6, 7, 3, 2]
    | 0, 3 => [0, 1, 5, 4, 7, 6, 2, 3] | 0, 4 => [0, 1, 5, 6, 2, 3, 7, 4]
    | 0, 5 => [0, 1, 4, 7, 3, 2, 6, 5] | 0, 6 => [0, 1, 5, 4, 7, 3, 2, 6]
    | 0, 7 => [0, 1, 4, 5, 6, 2, 3, 7] | 1, 2 => [1, 0, 3, 7, 4, 5, 6, 2]
    | 1, 3 => [1, 0, 2, 6, 5, 4, 7, 3] | 1, 4 => [1, 0, 2, 3, 7, 6, 5, 4]
    | 1, 5 => [1, 0, 3, 2, 6, 7, 4, 5] | 1, 6 => [1, 0, 2, 3, 7, 4, 5, 6]
    | 1, 7 => [1, 0, 3, 2, 6, 5, 4, 7] | 2, 3 => [2, 0, 1, 4, 5, 6, 7, 3]
    | 2, 4 => [2, 0, 3, 7, 6, 5, 1, 4] | 2, 5 => [2, 3, 0, 1, 4, 7, 6, 5]
    | 2, 6 => [2, 0, 3, 7, 4, 1, 5, 6] | 2, 7 => [2, 3, 0, 1, 4, 5, 6, 7]
    | 3, 4 => [3, 2, 0, 1, 5, 6, 7, 4] | 3, 5 => [3, 0, 2, 6, 7, 4, 1, 5]
    | 3, 6 => [3, 2, 0, 1, 5, 4, 7, 6] | 3, 7 => [3, 0, 2, 6, 5, 1, 4, 7]
    | 4, 5 => [4, 1, 0, 2, 3, 7, 6, 5] | 4, 6 => [4, 5, 1, 0, 2, 3, 7, 6]
    | 4, 7 => [4, 1, 5, 6, 2, 0, 3, 7] | 5, 6 => [5, 1, 4, 7, 3, 0, 2, 6]
    | 5, 7 => [5, 4, 1, 0, 3, 2, 6, 7] | 6, 7 => [6, 2, 3, 0, 1, 5, 4, 7]
    | _, _ => []
  else []

private def validHamList (u v : Fin 8) (l : List (Fin 8)) : Bool :=
  decide (l.head? = some u) && decide (l.getLast? = some v) &&
  decide (l.length = 8) && decide l.Nodup &&
  decide (l.IsChain (fun a b ↦ fig1Adj false false a b = true))

private lemma fig1HamPathTable_valid :
    ∀ u v : Fin 8, u < v → validHamList u v (fig1HamPathTable u v) = true := by decide

private lemma isHamiltonianConnected_fig1Graph_false_false :
    (fig1Graph false false).IsHamiltonianConnected := by
  rw [SimpleGraph.isHamiltonianConnected_iff_walkIsHamiltonian]
  have hlt : ∀ u v : Fin 8, u < v → ∃ p : (fig1Graph false false).Walk u v, p.IsHamiltonian := by
    intro u v huv
    have hv := fig1HamPathTable_valid u v huv
    simp only [validHamList, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hhead, hlast⟩, hlen⟩, hnd⟩, hch⟩ := hv
    have hch' : (fig1HamPathTable u v).IsChain (fun a b ↦ (fig1Graph false false).Adj a b) := by
      simpa only [fig1Graph_adj] using hch
    obtain ⟨p, hp_supp⟩ := walkOfChain (fig1HamPathTable u v) hch' hhead hlast
    refine ⟨p, (Walk.isHamiltonian_iff_isPath_and_length_eq).mpr ⟨?_, ?_⟩⟩
    · rw [Walk.isPath_def, hp_supp]; exact hnd
    · have hps := p.length_support; rw [hp_supp, hlen] at hps; simp only [Fintype.card_fin]; omega
  intro u v huv
  rcases lt_or_gt_of_ne huv with h | h
  · exact hlt u v h
  · obtain ⟨p, hp⟩ := hlt v u h; exact ⟨p.reverse, Walk.isHamiltonian_reverse.mpr hp⟩

/-- Every graph `fig1Graph b₁ b₂` is Hamiltonian-connected. -/
theorem isHamiltonianConnected_fig1Graph (b₁ b₂ : Bool) :
    (fig1Graph b₁ b₂).IsHamiltonianConnected :=
  isHamiltonianConnected_fig1Graph_false_false.mono
    (fig1Graph_mono (Bool.false_le b₁) (Bool.false_le b₂))

/-- Every graph `fig1Graph b₁ b₂` satisfies $\mathfrak{P}_8$. -/
theorem hasPathOfOrder_eight_fig1Graph (b₁ b₂ : Bool) :
    HasPathOfOrder (fig1Graph b₁ b₂) 8 :=
  (hasPathOfOrder_card_iff_isHamiltonianConnected (G := fig1Graph b₁ b₂)).mpr
    (isHamiltonianConnected_fig1Graph b₁ b₂)

private def fig1TTNeighbors : Fin 8 → List (Fin 8)
  | 0 => [1, 2, 3] | 1 => [0, 4, 5] | 2 => [0, 3, 6, 7] | 3 => [0, 2, 6, 7]
  | 4 => [1, 5, 7] | 5 => [1, 4, 6] | 6 => [2, 3, 5, 7] | 7 => [2, 3, 4, 6]

private lemma mem_fig1TTNeighbors_of_adj {u v : Fin 8} (h : (fig1Graph true true).Adj u v) :
    v ∈ fig1TTNeighbors u := by
  rw [fig1Graph_adj] at h; revert u v h; decide

private def noPathLenFour23 : Bool :=
  (fig1TTNeighbors 2).all fun x₁ ↦ (fig1TTNeighbors x₁).all fun x₂ ↦
    (fig1TTNeighbors x₂).all fun x₃ ↦ !(fig1Adj true true x₃ 3 && decide ([2, x₁, x₂, x₃, 3].Nodup))

private lemma noPathLenFour23_eq_true : noPathLenFour23 = true := by decide

/-- In every graph `fig1Graph b₁ b₂`, there is no simple path of length `4` between vertices `2`
and `3` (printed labels `3` and `4` in the figure). -/
theorem not_exists_path_len_four_fig1Graph (b₁ b₂ : Bool) :
    ¬ ∃ p : (fig1Graph b₁ b₂).Walk 2 3, p.IsPath ∧ p.length = 4 := by
  rintro ⟨p, hp, hlen⟩
  have hle : fig1Graph b₁ b₂ ≤ fig1Graph true true :=
    fig1Graph_mono (Bool.le_true b₁) (Bool.le_true b₂)
  have hq : (p.mapLe hle).IsPath := hp.mapLe hle
  have hqlen : (p.mapLe hle).length = 4 := by simp [hlen]
  generalize p.mapLe hle = q at hq hqlen
  cases q with
  | @cons _ x₁ _ h1 r1 =>
    cases r1 with
    | nil => simp at hqlen
    | @cons _ x₂ _ h2 r2 =>
      cases r2 with
      | nil => simp at hqlen
      | @cons _ x₃ _ h3 r3 =>
        cases r3 with
        | nil => simp at hqlen
        | @cons _ x₄ _ h4 r4 =>
          cases r4 with
          | nil =>
            have hnd : ([2, x₁, x₂, x₃, 3] : List (Fin 8)).Nodup := by
              simpa only [Walk.isPath_def, Walk.support_cons, Walk.support_nil] using hq
            have hchk := noPathLenFour23_eq_true
            simp only [noPathLenFour23, List.all_eq_true, Bool.not_eq_true',
              Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
            rcases hchk x₁ (mem_fig1TTNeighbors_of_adj h1) x₂ (mem_fig1TTNeighbors_of_adj h2)
                x₃ (mem_fig1TTNeighbors_of_adj h3) with hfalse | hdup
            · rw [(fig1Graph_adj true true x₃ 3).mp h4] at hfalse; exact Bool.noConfusion hfalse
            · exact hdup hnd
          | cons _ _ => simp at hqlen

/-- None of the graphs `fig1Graph b₁ b₂` satisfies $\mathfrak{P}_5$. -/
theorem not_hasPathOfOrder_five_fig1Graph (b₁ b₂ : Bool) :
    ¬ HasPathOfOrder (fig1Graph b₁ b₂) 5 := fun hP ↦
  not_exists_path_len_four_fig1Graph b₁ b₂
    ((hasPathOfOrder_succ_iff.mp hP) (by decide : (2 : Fin 8) ≠ 3))

/-- Every graph `fig1Graph b₁ b₂` is a counterexample to `FaudreeSchelpConjectureFor`. -/
theorem not_faudreeSchelpConjectureFor_fig1Graph (b₁ b₂ : Bool) :
    ¬ FaudreeSchelpConjectureFor (fig1Graph b₁ b₂) := fun hFS ↦
  not_hasPathOfOrder_five_fig1Graph b₁ b₂
    ((faudreeSchelpConjectureFor_iff_nat.mp hFS)
      (isHamiltonianConnected_fig1Graph b₁ b₂) 4 (by simp) (by simp))

/-- Disproof of the Faudree–Schelp Conjecture. -/
theorem not_faudreeSchelpConjecture : ¬ FaudreeSchelpConjecture := fun hFS ↦
  not_faudreeSchelpConjectureFor_fig1Graph false false
    (by rw [faudreeSchelpConjecture_def] at hFS; exact hFS (Fin 8) (fig1Graph false false))

/-! ### 3. Topological Planarity and $K_{3,3}$-Minor Non-Planarity -/

private def fig1CoordX : Fin 8 → ℤ
  | 0 => -12 | 1 => 0 | 2 => -12 | 3 => -9 | 4 => -3 | 5 => 0 | 6 => -6 | 7 => -6

private def fig1CoordY : Fin 8 → ℤ
  | 0 => 0 | 1 => 0 | 2 => -7 | 3 => -4 | 4 => -4 | 5 => -7 | 6 => -10 | 7 => -7

private def fig1PlanarVertex (i : Fin 8) : ℂ :=
  ((fig1CoordX i : ℝ) : ℂ) + ((fig1CoordY i : ℝ) : ℂ) * Complex.I

private lemma fig1PlanarVertex_re (i : Fin 8) : (fig1PlanarVertex i).re = (fig1CoordX i : ℝ) := by
  simp [fig1PlanarVertex]

private lemma fig1PlanarVertex_im (i : Fin 8) : (fig1PlanarVertex i).im = (fig1CoordY i : ℝ) := by
  simp [fig1PlanarVertex]

private lemma fig1Coord_inj :
    ∀ i j : Fin 8, fig1CoordX i = fig1CoordX j → fig1CoordY i = fig1CoordY j → i = j := by decide

private lemma injective_fig1PlanarVertex : Injective fig1PlanarVertex := fun i j hij ↦ by
  have hre : fig1CoordX i = fig1CoordX j := by
    have h := congrArg Complex.re hij
    rw [fig1PlanarVertex_re, fig1PlanarVertex_re] at h; exact_mod_cast h
  have him : fig1CoordY i = fig1CoordY j := by
    have h := congrArg Complex.im hij
    rw [fig1PlanarVertex_im, fig1PlanarVertex_im] at h; exact_mod_cast h
  exact fig1Coord_inj i j hre him

private def sep1D (a b c d : ℤ) : Bool :=
  (a ≤ c && a ≤ d && b ≤ c && b ≤ d && (a < c || a < d || b < c || b < d)) ||
  (c ≤ a && c ≤ b && d ≤ a && d ≤ b && (c < a || c < b || d < a || d < b))

private lemma openConvex_lt_of_le_lt {x y z w : ℤ} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hxz : x ≤ z) (hxw : x ≤ w) (hyz : y ≤ z) (hyw : y ≤ w)
    (hlt : x < z ∨ x < w ∨ y < z ∨ y < w) :
    (1 - s) * (x : ℝ) + s * (y : ℝ) < (1 - t) * (z : ℝ) + t * (w : ℝ) := by
  have hs1' : 0 < 1 - s := sub_pos.mpr hs1
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  have hdiff :
      ((1 - t) * (z : ℝ) + t * (w : ℝ)) - ((1 - s) * (x : ℝ) + s * (y : ℝ)) =
        (1 - s) * (1 - t) * ((z : ℝ) - (x : ℝ)) + (1 - s) * t * ((w : ℝ) - (x : ℝ)) +
        s * (1 - t) * ((z : ℝ) - (y : ℝ)) + s * t * ((w : ℝ) - (y : ℝ)) := by ring
  have h1 : 0 ≤ (1 - s) * (1 - t) * ((z : ℝ) - (x : ℝ)) :=
    mul_nonneg (mul_nonneg hs1'.le ht1'.le) (sub_nonneg.mpr (by exact_mod_cast hxz))
  have h2 : 0 ≤ (1 - s) * t * ((w : ℝ) - (x : ℝ)) :=
    mul_nonneg (mul_nonneg hs1'.le ht0.le) (sub_nonneg.mpr (by exact_mod_cast hxw))
  have h3 : 0 ≤ s * (1 - t) * ((z : ℝ) - (y : ℝ)) :=
    mul_nonneg (mul_nonneg hs0.le ht1'.le) (sub_nonneg.mpr (by exact_mod_cast hyz))
  have h4 : 0 ≤ s * t * ((w : ℝ) - (y : ℝ)) :=
    mul_nonneg (mul_nonneg hs0.le ht0.le) (sub_nonneg.mpr (by exact_mod_cast hyw))
  rcases hlt with h | h | h | h
  · have := mul_pos (mul_pos hs1' ht1') (sub_pos.mpr (by exact_mod_cast h : (x : ℝ) < z)); linarith
  · have := mul_pos (mul_pos hs1' ht0) (sub_pos.mpr (by exact_mod_cast h : (x : ℝ) < w)); linarith
  · have := mul_pos (mul_pos hs0 ht1') (sub_pos.mpr (by exact_mod_cast h : (y : ℝ) < z)); linarith
  · have := mul_pos (mul_pos hs0 ht0) (sub_pos.mpr (by exact_mod_cast h : (y : ℝ) < w)); linarith

private lemma openConvex_ne_of_sep1D {a b c d : ℤ} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) (hsep : sep1D a b c d = true) :
    (1 - s) * (a : ℝ) + s * (b : ℝ) ≠ (1 - t) * (c : ℝ) + t * (d : ℝ) := by
  simp only [sep1D, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsep
  rcases hsep with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hlt⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hlt⟩
  · exact ne_of_lt (openConvex_lt_of_le_lt hs0 hs1 ht0 ht1 h1 h2 h3 h4 (by tauto))
  · exact ne_of_gt (openConvex_lt_of_le_lt ht0 ht1 hs0 hs1 h1 h2 h3 h4 (by tauto))

private def fig1TFEdges : List (Fin 8 × Fin 8) :=
  (0, 1) :: (0, 2) :: (0, 3) :: (1, 4) :: (1, 5) :: (2, 3) :: (2, 6) ::
  (3, 7) :: (4, 5) :: (4, 7) :: (5, 6) :: (6, 7) :: [(2, 7)]

private lemma fig1TF_adj_mem {u v : Fin 8} (h : (fig1Graph true false).Adj u v) :
    (u, v) ∈ fig1TFEdges ∨ (v, u) ∈ fig1TFEdges := by
  rw [fig1Graph_adj] at h; revert u v h; decide

private lemma fig1TF_vertex_sep :
    fig1TFEdges.all (fun e ↦ (List.finRange 8).all fun w ↦
      sep1D (fig1CoordX e.1) (fig1CoordX e.2) (fig1CoordX w) (fig1CoordX w) ||
      sep1D (fig1CoordY e.1) (fig1CoordY e.2) (fig1CoordY w) (fig1CoordY w)) = true := by decide

private lemma fig1TF_edge_sep :
    fig1TFEdges.all (fun e₁ ↦ fig1TFEdges.all fun e₂ ↦ (e₁ == e₂) ||
      sep1D (fig1CoordX e₁.1) (fig1CoordX e₁.2) (fig1CoordX e₂.1) (fig1CoordX e₂.2) ||
      sep1D (fig1CoordY e₁.1) (fig1CoordY e₁.2) (fig1CoordY e₂.1) (fig1CoordY e₂.2)) = true := by
  decide

private lemma sep1D_symm_left {a b c d : ℤ} (h : sep1D a b c d = true) :
    sep1D b a c d = true := by
  simp only [sep1D, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; tauto

private lemma sep1D_symm_right {a b c d : ℤ} (h : sep1D a b c d = true) :
    sep1D a b d c = true := by
  simp only [sep1D, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; tauto

/-- `fig1Graph true false` (13 edges) is topologically planar, witnessed by a straight-line
planar drawing in `ℂ`. -/
theorem isTopologicallyPlanar_fig1Graph_true_false :
    (fig1Graph true false).IsTopologicallyPlanar := by
  refine IsPlanarDrawing.of_unsymmetrized injective_fig1PlanarVertex
    (fun u v _ ↦ _root_.Path.segment (fig1PlanarVertex u) (fig1PlanarVertex v))
    (fun u v h ↦ _root_.Path.segment_injective_of_ne (injective_fig1PlanarVertex.ne h.ne))
    ?_ ?_
  · intro u v h w ⟨s, hs, hsw⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at hsw
    have hre : (1 - (s : ℝ)) * (fig1CoordX u : ℝ) + (s : ℝ) * (fig1CoordX v : ℝ) =
        (1 - (1 / 2 : ℝ)) * (fig1CoordX w : ℝ) + (1 / 2 : ℝ) * (fig1CoordX w : ℝ) := by
      have := congrArg Complex.re hsw
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, fig1PlanarVertex_re] at this; linarith
    have him : (1 - (s : ℝ)) * (fig1CoordY u : ℝ) + (s : ℝ) * (fig1CoordY v : ℝ) =
        (1 - (1 / 2 : ℝ)) * (fig1CoordY w : ℝ) + (1 / 2 : ℝ) * (fig1CoordY w : ℝ) := by
      have := congrArg Complex.im hsw
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, fig1PlanarVertex_im] at this; linarith
    have hchk := fig1TF_vertex_sep
    simp only [List.all_eq_true, Bool.or_eq_true] at hchk
    have hsep := (fig1TF_adj_mem h).elim (fun hm ↦ hchk (u, v) hm w (List.mem_finRange w))
      (fun hm ↦ (hchk (v, u) hm w (List.mem_finRange w)).imp sep1D_symm_left sep1D_symm_left)
    rcases hsep with hx | hy
    · exact openConvex_ne_of_sep1D hs.1 hs.2 (by norm_num) (by norm_num) hx hre
    · exact openConvex_ne_of_sep1D hs.1 hs.2 (by norm_num) (by norm_num) hy him
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hst
    have hre : (1 - (s : ℝ)) * (fig1CoordX u : ℝ) + (s : ℝ) * (fig1CoordX v : ℝ) =
        (1 - (t : ℝ)) * (fig1CoordX u' : ℝ) + (t : ℝ) * (fig1CoordX v' : ℝ) := by
      have := congrArg Complex.re hst
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, fig1PlanarVertex_re] at this; exact this.symm
    have him : (1 - (s : ℝ)) * (fig1CoordY u : ℝ) + (s : ℝ) * (fig1CoordY v : ℝ) =
        (1 - (t : ℝ)) * (fig1CoordY u' : ℝ) + (t : ℝ) * (fig1CoordY v' : ℝ) := by
      have := congrArg Complex.im hst
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, fig1PlanarVertex_im] at this; exact this.symm
    have hchk := fig1TF_edge_sep
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
    have hpair : ∀ {a b c d : Fin 8},
        (a, b) ∈ fig1TFEdges → (c, d) ∈ fig1TFEdges → s(a, b) ≠ s(c, d) →
        sep1D (fig1CoordX a) (fig1CoordX b) (fig1CoordX c) (fig1CoordX d) = true ∨
        sep1D (fig1CoordY a) (fig1CoordY b) (fig1CoordY c) (fig1CoordY d) = true := by
      intro a b c d h1 h2 hneq
      rcases hchk (a, b) h1 (c, d) h2 with (heq | hx) | hy
      · cases heq; exact (hneq rfl).elim
      · exact Or.inl hx
      · exact Or.inr hy
    have hsep :
        sep1D (fig1CoordX u) (fig1CoordX v) (fig1CoordX u') (fig1CoordX v') = true ∨
        sep1D (fig1CoordY u) (fig1CoordY v) (fig1CoordY u') (fig1CoordY v') = true := by
      rcases fig1TF_adj_mem h with h1 | h1 <;> rcases fig1TF_adj_mem h' with h2 | h2
      · exact hpair h1 h2 hne
      · exact (hpair h1 h2 (by rwa [Sym2.eq_swap (a := v')])).imp sep1D_symm_right sep1D_symm_right
      · exact (hpair h1 h2 (by rwa [Sym2.eq_swap (a := v)])).imp sep1D_symm_left sep1D_symm_left
      · exact (hpair h1 h2 (by rwa [Sym2.eq_swap (a := v), Sym2.eq_swap (a := v')])).imp
          (sep1D_symm_left ∘ sep1D_symm_right) (sep1D_symm_left ∘ sep1D_symm_right)
    rcases hsep with hx | hy
    · exact openConvex_ne_of_sep1D hs.1 hs.2 ht.1 ht.2 hx hre
    · exact openConvex_ne_of_sep1D hs.1 hs.2 ht.1 ht.2 hy him

/-- The cubic 12-edge counterexample `fig1Graph false false` is topologically planar. -/
theorem isTopologicallyPlanar_fig1Graph_false_false :
    (fig1Graph false false).IsTopologicallyPlanar :=
  isTopologicallyPlanar_fig1Graph_true_false.mono
    (fig1Graph_mono (Bool.false_le true) le_rfl)

/-- `fig1Graph false true` (13 edges) is topologically planar. -/
theorem isTopologicallyPlanar_fig1Graph_false_true :
    (fig1Graph false true).IsTopologicallyPlanar :=
  ((fig1GraphSwapIso true false).isTopologicallyPlanar_iff).mp
    isTopologicallyPlanar_fig1Graph_true_false

private def fig1K33Branch : Fin 3 ⊕ Fin 3 → Set (Fin 8)
  | Sum.inl 0 => {0, 1} | Sum.inl 1 => {6} | Sum.inl 2 => {7}
  | Sum.inr 0 => {2} | Sum.inr 1 => {3} | Sum.inr 2 => {4, 5}

private def fig1K33Witness : Fin 3 → Fin 3 → Fin 8 × Fin 8
  | 0, 0 => (0, 2) | 0, 1 => (0, 3) | 0, 2 => (1, 4)
  | 1, 0 => (6, 2) | 1, 1 => (6, 3) | 1, 2 => (6, 5)
  | 2, 0 => (7, 2) | 2, 1 => (7, 3) | 2, 2 => (7, 4)

private lemma fig1K33Witness_spec (i j : Fin 3) :
    (fig1K33Witness i j).1 ∈ fig1K33Branch (Sum.inl i) ∧
    (fig1K33Witness i j).2 ∈ fig1K33Branch (Sum.inr j) ∧
    (fig1Graph true true).Adj (fig1K33Witness i j).1 (fig1K33Witness i j).2 := by
  fin_cases i <;> fin_cases j <;>
    dsimp only [fig1K33Witness, fig1K33Branch] <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, fig1Graph_adj] <;> decide

/-- `fig1Graph true true` (14 edges) contains the complete bipartite graph $K_{3,3}$ as a graph
minor. -/
theorem isMinor_completeBipartiteGraph_fin3_fig1Graph_true_true :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (fig1Graph true true) := by
  rw [SimpleGraph.isMinor_iff]
  refine ⟨fig1K33Branch, (SimpleGraph.isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | i) <;> fin_cases i <;>
      first | exact ⟨0, Or.inl rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
            | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, Or.inl rfl⟩
  · have hconn_sing : ∀ x : Fin 8, ((fig1Graph true true).induce ({x} : Set (Fin 8))).Connected :=
      fun x ↦ ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by subst ha; subst hb; exact Reachable.refl _⟩
    have hconn_pair : ∀ {x y : Fin 8}, (fig1Graph true true).Adj x y →
        ((fig1Graph true true).induce ({x, y} : Set (Fin 8))).Connected := fun {x y} hxy ↦
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Reachable.refl _
        · exact Adj.reachable hxy
        · exact Adj.reachable hxy.symm
        · exact Reachable.refl _⟩
    rintro (i | j)
    · fin_cases i
      · exact hconn_pair (by rw [fig1Graph_adj]; decide)
      · exact hconn_sing 6
      · exact hconn_sing 7
    · fin_cases j
      · exact hconn_sing 2
      · exact hconn_sing 3
      · exact hconn_pair (by rw [fig1Graph_adj]; decide)
  · intro u v hne
    refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      simp only [fig1K33Branch, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy <;>
      first | exact hne rfl
            | (rcases hx with rfl | rfl <;> rcases hy with h | h <;> exact absurd h (by decide))
  · rintro (i | i) (j | j) hadj
    · simp [completeBipartiteGraph] at hadj
    · obtain ⟨h1, h2, h3⟩ := fig1K33Witness_spec i j
      exact ⟨_, h1, _, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := fig1K33Witness_spec j i
      exact ⟨_, h2, _, h1, h3.symm⟩
    · simp [completeBipartiteGraph] at hadj

/-- `fig1Graph true true` (14 edges) is not topologically planar. -/
theorem not_isTopologicallyPlanar_fig1Graph_true_true :
    ¬ (fig1Graph true true).IsTopologicallyPlanar := fun hP ↦
  hP.not_isMinor_completeBipartiteGraph_fin3 isMinor_completeBipartiteGraph_fin3_fig1Graph_true_true

/-- `fig1Graph true true` (14 edges) is not Wagner-planar. -/
theorem not_isWagnerPlanar_fig1Graph_true_true :
    ¬ (fig1Graph true true).IsWagnerPlanar := fun hW ↦
  hW.not_isMinor_completeBipartiteGraph_fin3 isMinor_completeBipartiteGraph_fin3_fig1Graph_true_true

/-! ### 4. Minimality: Order `< 8` and Size `< 12` -/

private lemma exists_hamEquiv_of_isHamiltonianConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsHamiltonianConnected) {n : ℕ} (hcard : Fintype.card V = n + 1)
    {u v : V} (huv : u ≠ v) :
    ∃ e : Fin (n + 1) ≃ V, e 0 = u ∧ e (Fin.last n) = v ∧
      ∀ i : Fin n, G.Adj (e i.castSucc) (e i.succ) := by
  classical
  obtain ⟨p, hp⟩ := SimpleGraph.isHamiltonianConnected_iff_walkIsHamiltonian.mp hG u v huv
  have hsupp : p.support.length = n + 1 := hp.length_support.trans hcard
  have hlen : p.length = n := by have := p.length_support; omega
  let e : Fin (n + 1) ≃ V := (finCongr hsupp.symm).trans hp.getVertEquiv
  have he_get : ∀ i : Fin (n + 1), e i = p.getVert i.val := fun _ ↦ rfl
  refine ⟨e, ?_, ?_, fun i ↦ ?_⟩
  · rw [he_get]; exact Walk.getVert_zero p
  · rw [he_get, Fin.val_last, ← hlen]; exact Walk.getVert_length p
  · rw [he_get, he_get, Fin.val_castSucc, Fin.val_succ]; exact p.adj_getVert_succ (by omega)

private lemma adj_of_consec_fin {V : Type*} {G : SimpleGraph V} {n : ℕ} {e : Fin (n + 1) ≃ V}
    (hstep : ∀ i : Fin n, G.Adj (e i.castSucc) (e i.succ)) {a b : Fin (n + 1)}
    (hab : a.val + 1 = b.val ∨ b.val + 1 = a.val) : G.Adj (e a) (e b) := by
  rcases hab with h | h
  · have ha_lt : a.val < n := by have := b.isLt; omega
    have ha : (⟨a.val, ha_lt⟩ : Fin n).castSucc = a := Fin.ext rfl
    have hb : (⟨a.val, ha_lt⟩ : Fin n).succ = b := Fin.ext h
    simpa only [ha, hb] using hstep ⟨a.val, ha_lt⟩
  · have hb_lt : b.val < n := by have := a.isLt; omega
    have hb : (⟨b.val, hb_lt⟩ : Fin n).castSucc = b := Fin.ext rfl
    have ha : (⟨b.val, hb_lt⟩ : Fin n).succ = a := Fin.ext h
    have hadj : G.Adj (e b) (e a) := by simpa only [hb, ha] using hstep ⟨b.val, hb_lt⟩
    exact hadj.symm

private lemma exists_path_of_chain {V : Type*} {G : SimpleGraph V} {n k : ℕ} {e : Fin (n + 1) ≃ V}
    {u v : V} (he0 : e 0 = u) (helast : e (Fin.last n) = v) (l : List (Fin (n + 1)))
    (hhead : l.head? = some 0) (hlast : l.getLast? = some (Fin.last n))
    (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hch : l.IsChain (fun a b ↦ G.Adj (e a) (e b))) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = k := by
  have hhead' : (l.map e).head? = some u := by rw [List.head?_map, hhead]; simp [he0]
  have hlast' : (l.map e).getLast? = some v := by rw [List.getLast?_map, hlast]; simp [helast]
  have hch' : (l.map e).IsChain (fun a b ↦ G.Adj a b) := by rw [List.isChain_map]; exact hch
  obtain ⟨p, hps⟩ := walkOfChain (l.map e) hch' hhead' hlast'
  refine ⟨p, ?_, ?_⟩
  · rw [Walk.isPath_def, hps]; exact hnd.map e.injective
  · have := p.length_support; rw [hps, List.length_map, hlen] at this; omega

private lemma by_contra_ham_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) {n k : ℕ} (hcard : Fintype.card V = n + 1)
    {u v : V} (huv : u ≠ v)
    (body : ∀ (e : Fin (n + 1) ≃ V),
      (∀ (l : List (Fin (n + 1))), l.head? = some 0 → l.getLast? = some (Fin.last n) →
        l.Nodup → l.length = k + 1 →
        l.IsChain (fun a b ↦ a.val + 1 = b.val ∨ b.val + 1 = a.val ∨ G.Adj (e a) (e b)) →
        False) →
      False) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = k := by
  by_contra hno
  obtain ⟨e, he0, helast, hstep⟩ := exists_hamEquiv_of_isHamiltonianConnected hG hcard huv
  refine body e fun l hh hl hnd hlen hch ↦ hno (exists_path_of_chain he0 helast l hh hl hnd hlen ?_)
  exact hch.imp fun a b h ↦ by
    rcases h with h1 | h2 | hadj
    · exact adj_of_consec_fin hstep (Or.inl h1)
    · exact adj_of_consec_fin hstep (Or.inr h2)
    · exact hadj

private lemma not_exists_cut_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) {n : ℕ} (hcard : Fintype.card V = n + 1)
    {x y : V} (hxy : x ≠ y) (A : Set V) (hAx : x ∉ A) (hAy : y ∉ A)
    (hA_ne : ∃ a, a ∈ A) (hB_ne : ∃ b, b ≠ x ∧ b ≠ y ∧ b ∉ A)
    (hno : ∀ a ∈ A, ∀ b, b ≠ x → b ≠ y → b ∉ A → ¬ G.Adj a b) : False := by
  obtain ⟨e, he0, helast, hstep⟩ := exists_hamEquiv_of_isHamiltonianConnected hG hcard hxy
  obtain ⟨a, haA⟩ := hA_ne
  obtain ⟨b, hbx, hby, hbA⟩ := hB_ne
  have hia0 : (e.symm a).val ≠ 0 := fun h0 ↦ hAx <| by
    have : a = x := by rw [← he0, ← e.apply_symm_apply a]; congr 1; exact Fin.ext h0
    rwa [← this]
  have hialast : (e.symm a).val ≠ n := fun hn ↦ hAy <| by
    have : a = y := by rw [← helast, ← e.apply_symm_apply a]; congr 1; exact Fin.ext hn
    rwa [← this]
  have hib0 : (e.symm b).val ≠ 0 := fun h0 ↦ hbx <| by
    rw [← he0, ← e.apply_symm_apply b]; congr 1; exact Fin.ext h0
  have hiblast : (e.symm b).val ≠ n := fun hn ↦ hby <| by
    rw [← helast, ← e.apply_symm_apply b]; congr 1; exact Fin.ext hn
  have hmem : ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 →
      (hi : i < n + 1) → e ⟨i, hi⟩ ∈ A ↔ e ⟨1, by omega⟩ ∈ A := by
    intro i hi1 hin hi
    induction i with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; rfl
      · have hadj : G.Adj (e ⟨m, by omega⟩) (e ⟨m + 1, hi⟩) := hstep ⟨m, by omega⟩
        have hm_nex : e ⟨m, by omega⟩ ≠ x := by
          rw [← he0]
          exact e.injective.ne fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hm_ney : e ⟨m, by omega⟩ ≠ y := by
          rw [← helast]
          exact e.injective.ne fun h ↦ by
            have := congrArg Fin.val h; dsimp [Fin.last] at this; omega
        have hs_nex : e ⟨m + 1, hi⟩ ≠ x := by
          rw [← he0]
          exact e.injective.ne fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hs_ney : e ⟨m + 1, hi⟩ ≠ y := by
          rw [← helast]
          exact e.injective.ne fun h ↦ by
            have := congrArg Fin.val h; dsimp [Fin.last] at this; omega
        have heq : e ⟨m + 1, hi⟩ ∈ A ↔ e ⟨m, by omega⟩ ∈ A :=
          ⟨fun h1 ↦ by_contra fun h0 ↦ hno _ h1 _ hm_nex hm_ney h0 hadj.symm,
           fun h0 ↦ by_contra fun h1 ↦ hno _ h0 _ hs_nex hs_ney h1 hadj⟩
        exact heq.trans (ih (by omega) (by omega) (by omega))
  have ha_iff := hmem (e.symm a).val (by omega) (by omega) (e.symm a).isLt
  have hb_iff := hmem (e.symm b).val (by omega) (by omega) (e.symm b).isLt
  rw [e.apply_symm_apply a] at ha_iff; rw [e.apply_symm_apply b] at hb_iff
  exact hbA (hb_iff.mpr (ha_iff.mp haA))

private lemma not_bipartite_eq_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) {m : ℕ} (hcard : Fintype.card V = 2 * m + 2)
    (A : Set V) (hA_indep : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hB_indep : ∀ a ∉ A, ∀ b ∉ A, ¬ G.Adj a b)
    {x y : V} (hxy : x ≠ y) (hx : x ∈ A) (hy : y ∈ A) : False := by
  obtain ⟨e, he0, helast, hstep⟩ := exists_hamEquiv_of_isHamiltonianConnected hG hcard hxy
  have hparity : ∀ i : ℕ, (hi : i < 2 * m + 2) → (e ⟨i, hi⟩ ∈ A ↔ i % 2 = 0) := by
    intro i hi
    induction i with
    | zero => simpa [he0] using hx
    | succ k ih =>
      have hadj : G.Adj (e ⟨k, by omega⟩) (e ⟨k + 1, hi⟩) := hstep ⟨k, by omega⟩
      have hprev := ih (by omega)
      refine ⟨fun h1 ↦ ?_, fun hmod ↦ ?_⟩
      · have : k % 2 ≠ 0 := mt hprev.mpr fun hk ↦ hA_indep _ hk _ h1 hadj
        omega
      · have h0 : e ⟨k, by omega⟩ ∉ A := mt hprev.mp (by omega)
        exact by_contra fun h1 ↦ hB_indep _ h0 _ h1 hadj
  have hlast := hparity (2 * m + 1) (by omega)
  have he_last' : e ⟨2 * m + 1, by omega⟩ = y := helast
  rw [he_last'] at hlast; have := hlast.mp hy; omega

private lemma exists_two_adj_in_four_subset_seven {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) (hcard : Fintype.card V = 7)
    {x y z : V} (hxy : x ≠ y) (S : Set V)
    (hcover : ∀ w : V, w = x ∨ w = y ∨ w = z ∨ w ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ ∃ c ∈ S, ∃ d ∈ S, G.Adj c d ∧ s(a, b) ≠ s(c, d) := by
  obtain ⟨e, he0, helast, hstep⟩ := exists_hamEquiv_of_isHamiltonianConnected hG hcard hxy
  have hS_or_z : ∀ i : Fin 7, i.val ≠ 0 → i.val ≠ 6 → e i = z ∨ e i ∈ S := fun i h0 h6 ↦ by
    rcases hcover (e i) with h | h | h | h
    · exact (e.injective.ne (fun h' ↦ h0 (congrArg Fin.val h')) (h.trans he0.symm)).elim
    · exact (e.injective.ne (fun h' ↦ h6 (congrArg Fin.val h')) (h.trans helast.symm)).elim
    · exact Or.inl h
    · exact Or.inr h
  have huniq : ∀ i j : Fin 7, e i = z → e j = z → i = j := fun i j hi hj ↦
    e.injective (hi.trans hj.symm)
  have mk_pair : ∀ (i j : Fin 6), i.val < j.val →
      e i.castSucc ∈ S → e i.succ ∈ S → e j.castSucc ∈ S → e j.succ ∈ S →
      ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ ∃ c ∈ S, ∃ d ∈ S, G.Adj c d ∧ s(a, b) ≠ s(c, d) := by
    intro i j hij h1 h2 h3 h4
    refine ⟨e i.castSucc, h1, e i.succ, h2, hstep i, e j.castSucc, h3, e j.succ, h4, hstep j, ?_⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have := congrArg Fin.val (e.injective ha); dsimp at this; omega
    · have h1' := congrArg Fin.val (e.injective ha)
      have h2' := congrArg Fin.val (e.injective hb)
      dsimp at h1' h2'; omega
  have hnotz : ∀ (i j : Fin 7), j.val ≠ 0 → j.val ≠ 6 → i ≠ j → e i = z → e j ∈ S :=
    fun i j hj0 hj6 hij hiz ↦ (hS_or_z j hj0 hj6).resolve_left fun hjz ↦ hij (huniq i j hiz hjz)
  rcases hS_or_z 1 (by decide) (by decide) with hz1 | h1
  · exact mk_pair 2 3 (by decide)
      (hnotz 1 2 (by decide) (by decide) (by decide) hz1)
      (hnotz 1 3 (by decide) (by decide) (by decide) hz1)
      (hnotz 1 3 (by decide) (by decide) (by decide) hz1)
      (hnotz 1 4 (by decide) (by decide) (by decide) hz1)
  · rcases hS_or_z 2 (by decide) (by decide) with hz2 | h2
    · exact mk_pair 3 4 (by decide)
        (hnotz 2 3 (by decide) (by decide) (by decide) hz2)
        (hnotz 2 4 (by decide) (by decide) (by decide) hz2)
        (hnotz 2 4 (by decide) (by decide) (by decide) hz2)
        (hnotz 2 5 (by decide) (by decide) (by decide) hz2)
    · rcases hS_or_z 3 (by decide) (by decide) with hz3 | h3
      · exact mk_pair 1 4 (by decide) h1 h2
          (hnotz 3 4 (by decide) (by decide) (by decide) hz3)
          (hnotz 3 5 (by decide) (by decide) (by decide) hz3)
      · exact mk_pair 1 2 (by decide) h1 h2 h2 h3

private lemma exists_adj_out_of_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) (hcard : 4 ≤ Fintype.card V)
    {n : ℕ} (e : Fin n ≃ V) (x a b : Fin n) :
    ∃ j : Fin n, j ≠ x ∧ j ≠ a ∧ j ≠ b ∧ G.Adj (e x) (e j) := by
  classical
  by_contra hnone; push Not at hnone
  have hsub : G.neighborFinset (e x) ⊆ {e a, e b} := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    have hiy := e.apply_symm_apply y
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot; push Not at hnot
    exact hnone (e.symm y) (fun hx ↦ hy.ne (by rw [← hiy, hx]))
      (fun ha ↦ hnot.1 (by rw [← hiy, ha])) (fun hb ↦ hnot.2 (by rw [← hiy, hb])) (by rwa [hiy])
  have h3 := hG.three_le_degree hcard (e x)
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
  have h2 : ({e a, e b} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

private lemma exists_path_card_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) (hcard : Fintype.card V = 4) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = 2 := by
  classical
  refine by_contra_ham_path hG hcard huv fun e hno ↦ ?_
  obtain ⟨j, hj0, hj1, hj3, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 0 1 3
  fin_cases j <;> dsimp at hadj
  · exact hj0 rfl
  · exact hj1 rfl
  · exact hno [0, 2, 3] rfl rfl (by decide) rfl (by simp [hadj])
  · exact hj3 rfl

private lemma exists_path_card_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) (hcard : Fintype.card V = 5) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = 3 := by
  classical
  refine by_contra_ham_path hG hcard huv fun e hno ↦ ?_
  obtain ⟨j, hj2, hj1, hj3, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 2 1 3
  fin_cases j <;> dsimp at hadj
  · exact hno [0, 2, 3, 4] rfl rfl (by decide) rfl (by simp [hadj.symm])
  · exact hj1 rfl
  · exact hj2 rfl
  · exact hj3 rfl
  · exact hno [0, 1, 2, 4] rfl rfl (by decide) rfl (by simp [hadj])

private lemma exists_path_card_six_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) (hcard : Fintype.card V = 6) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = 4 := by
  classical
  refine by_contra_ham_path hG hcard huv fun e hno ↦ ?_
  have n02 : ¬ G.Adj (e 0) (e 2) :=
    fun h ↦ hno [0, 2, 3, 4, 5] rfl rfl (by decide) rfl (by simp [h])
  have n13 : ¬ G.Adj (e 1) (e 3) :=
    fun h ↦ hno [0, 1, 3, 4, 5] rfl rfl (by decide) rfl (by simp [h])
  have n24 : ¬ G.Adj (e 2) (e 4) :=
    fun h ↦ hno [0, 1, 2, 4, 5] rfl rfl (by decide) rfl (by simp [h])
  have n35 : ¬ G.Adj (e 3) (e 5) :=
    fun h ↦ hno [0, 1, 2, 3, 5] rfl rfl (by decide) rfl (by simp [h])
  have h25 : G.Adj (e 2) (e 5) := by
    obtain ⟨j, hj2, hj1, hj3, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 2 1 3
    fin_cases j <;> dsimp at hadj
    · exact (n02 hadj.symm).elim
    · exact (hj1 rfl).elim
    · exact (hj2 rfl).elim
    · exact (hj3 rfl).elim
    · exact (n24 hadj).elim
    · exact hadj
  have h03 : G.Adj (e 0) (e 3) := by
    obtain ⟨j, hj3, hj2, hj4, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 3 2 4
    fin_cases j <;> dsimp at hadj
    · exact hadj.symm
    · exact (n13 hadj.symm).elim
    · exact (hj2 rfl).elim
    · exact (hj3 rfl).elim
    · exact (hj4 rfl).elim
    · exact (n35 hadj).elim
  have n04 : ¬ G.Adj (e 0) (e 4) := fun h ↦
    hno [0, 4, 3, 2, 5] rfl rfl (by decide) rfl (by simp [h, h25])
  have n15 : ¬ G.Adj (e 1) (e 5) := fun h ↦
    hno [0, 3, 2, 1, 5] rfl rfl (by decide) rfl (by simp [h03, h])
  let A : Set V := {e 0, e 2, e 4}
  have hA_indep : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b := by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hadj <;>
      first | exact hadj.ne rfl | exact n02 hadj | exact n04 hadj | exact n24 hadj
            | exact n02 hadj.symm | exact n04 hadj.symm | exact n24 hadj.symm
  have hB_indep : ∀ a ∉ A, ∀ b ∉ A, ¬ G.Adj a b := by
    have hnotA : ∀ w : V, w ∉ A → w = e 1 ∨ w = e 3 ∨ w = e 5 := fun w hw ↦ by
      have hiy := e.apply_symm_apply w; generalize e.symm w = j at hiy
      fin_cases j
      · exact (hw (Or.inl hiy.symm)).elim
      · exact Or.inl hiy.symm
      · exact (hw (Or.inr (Or.inl hiy.symm))).elim
      · exact Or.inr (Or.inl hiy.symm)
      · exact (hw (Or.inr (Or.inr hiy.symm))).elim
      · exact Or.inr (Or.inr hiy.symm)
    intro a ha b hb hadj
    rcases hnotA a ha with rfl | rfl | rfl <;> rcases hnotA b hb with rfl | rfl | rfl <;>
      first | exact hadj.ne rfl | exact n13 hadj | exact n15 hadj | exact n35 hadj
            | exact n13 hadj.symm | exact n15 hadj.symm | exact n35 hadj.symm
  exact not_bipartite_eq_half hG (m := 2) hcard A hA_indep hB_indep
    (e.injective.ne (by decide : (0 : Fin 6) ≠ 2)) (Or.inl rfl) (Or.inr (Or.inl rfl))

private lemma exists_path_card_six_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) (hcard : Fintype.card V = 6) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = 3 := by
  classical
  refine by_contra_ham_path hG hcard huv fun e hno ↦ ?_
  have n25 : ¬ G.Adj (e 2) (e 5) := fun h ↦ hno [0, 1, 2, 5] rfl rfl (by decide) rfl (by simp [h])
  have n03 : ¬ G.Adj (e 0) (e 3) := fun h ↦ hno [0, 3, 4, 5] rfl rfl (by decide) rfl (by simp [h])
  have n02 : ¬ G.Adj (e 0) (e 2) := fun h02 ↦ by
    have n35 : ¬ G.Adj (e 3) (e 5) := fun h ↦
      hno [0, 2, 3, 5] rfl rfl (by decide) rfl (by simp [h02, h])
    obtain ⟨j, hj5, hj0, hj4, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 5 0 4
    fin_cases j <;> dsimp at hadj
    · exact hj0 rfl
    · exact hno [0, 2, 1, 5] rfl rfl (by decide) rfl (by simp [h02, hadj.symm])
    · exact n25 hadj.symm
    · exact n35 hadj.symm
    · exact hj4 rfl
    · exact hj5 rfl
  have n35 : ¬ G.Adj (e 3) (e 5) := fun h35 ↦ by
    obtain ⟨j, hj0, hj1, hj5, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 0 1 5
    fin_cases j <;> dsimp at hadj
    · exact hj0 rfl
    · exact hj1 rfl
    · exact n02 hadj
    · exact n03 hadj
    · exact hno [0, 4, 3, 5] rfl rfl (by decide) rfl (by simp [hadj, h35])
    · exact hj5 rfl
  exact not_exists_cut_two hG hcard (e.injective.ne (by decide : (1 : Fin 6) ≠ 4)) {e 0, e 5}
    (by rintro (h | h) <;> exact absurd (e.injective h) (by decide))
    (by rintro (h | h) <;> exact absurd (e.injective h) (by decide))
    ⟨e 0, Or.inl rfl⟩
    ⟨e 2, e.injective.ne (by decide), e.injective.ne (by decide),
      by rintro (h | h) <;> exact absurd (e.injective h) (by decide)⟩
    (fun a ha b hb1 hb4 hbA hadj ↦ by
      have hiy := e.apply_symm_apply b; generalize e.symm b = j at hiy
      have hb23 : b = e 2 ∨ b = e 3 := by
        fin_cases j
        · exact (hbA (Or.inl hiy.symm)).elim
        · exact (hb1 hiy.symm).elim
        · exact Or.inl hiy.symm
        · exact Or.inr hiy.symm
        · exact (hb4 hiy.symm).elim
        · exact (hbA (Or.inr hiy.symm)).elim
      rcases ha with rfl | rfl <;> rcases hb23 with rfl | rfl
      · exact n02 hadj
      · exact n03 hadj
      · exact n25 hadj.symm
      · exact n35 hadj.symm)

private lemma exists_path_card_seven_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) (hcard : Fintype.card V = 7) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = 5 := by
  classical
  refine by_contra_ham_path hG hcard huv fun e hno ↦ ?_
  have n02 : ¬ G.Adj (e 0) (e 2) := fun h ↦
    hno [0, 2, 3, 4, 5, 6] rfl rfl (by decide) rfl (by simp [h])
  have n24 : ¬ G.Adj (e 2) (e 4) := fun h ↦
    hno [0, 1, 2, 4, 5, 6] rfl rfl (by decide) rfl (by simp [h])
  have n35 : ¬ G.Adj (e 3) (e 5) := fun h ↦
    hno [0, 1, 2, 3, 5, 6] rfl rfl (by decide) rfl (by simp [h])
  have n46 : ¬ G.Adj (e 4) (e 6) := fun h ↦
    hno [0, 1, 2, 3, 4, 6] rfl rfl (by decide) rfl (by simp [h])
  have n04 : ¬ G.Adj (e 0) (e 4) := fun h04 ↦ by
    obtain ⟨j, hj2, hj1, hj3, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 2 1 3
    fin_cases j <;> dsimp at hadj
    · exact n02 hadj.symm
    · exact hj1 rfl
    · exact hj2 rfl
    · exact hj3 rfl
    · exact n24 hadj
    · exact hno [0, 4, 3, 2, 5, 6] rfl rfl (by decide) rfl (by simp [h04, hadj])
    · obtain ⟨k, hk5, hk4, hk6, hadj5⟩ := exists_adj_out_of_pair hG (by omega) e 5 4 6
      fin_cases k <;> dsimp at hadj5
      · exact hno [0, 5, 4, 3, 2, 6] rfl rfl (by decide) rfl (by simp [hadj5.symm, hadj])
      · exact hno [0, 4, 5, 1, 2, 6] rfl rfl (by decide) rfl (by simp [h04, hadj5, hadj])
      · exact hno [0, 4, 3, 2, 5, 6] rfl rfl (by decide) rfl (by simp [h04, hadj5.symm])
      · exact n35 hadj5.symm
      · exact hk4 rfl
      · exact hk5 rfl
      · exact hk6 rfl
  have n26 : ¬ G.Adj (e 2) (e 6) := fun h26 ↦ by
    obtain ⟨j, hj4, hj3, hj5, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 4 3 5
    fin_cases j <;> dsimp at hadj
    · exact n04 hadj.symm
    · exact hno [0, 1, 4, 3, 2, 6] rfl rfl (by decide) rfl (by simp [hadj.symm, h26])
    · exact n24 hadj.symm
    · exact hj3 rfl
    · exact hj4 rfl
    · exact hj5 rfl
    · exact n46 hadj
  let S : Set V := {e 0, e 2, e 4, e 6}
  obtain ⟨a, ha, b, hb, hab, c, hcS, d, hd, hcd, hne⟩ :=
    exists_two_adj_in_four_subset_seven hG hcard (e.injective.ne (by decide : (1 : Fin 7) ≠ 5)) S
      (fun w ↦ by
        have hiy := e.apply_symm_apply w; generalize e.symm w = j at hiy
        fin_cases j
        · exact Or.inr (Or.inr (Or.inr (Or.inl hiy.symm)))
        · exact Or.inl hiy.symm
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hiy.symm))))
        · exact Or.inr (Or.inr (Or.inl hiy.symm))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hiy.symm)))))
        · exact Or.inr (Or.inl hiy.symm)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hiy.symm))))))
  have honly : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → s(x, y) = s(e 0, e 6) := by
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) hxy <;>
      first | rfl | exact Sym2.eq_swap | exact (hxy.ne rfl).elim
            | exact (n02 hxy).elim | exact (n04 hxy).elim | exact (n24 hxy).elim
            | exact (n26 hxy).elim | exact (n46 hxy).elim | exact (n02 hxy.symm).elim
            | exact (n04 hxy.symm).elim | exact (n24 hxy.symm).elim
            | exact (n26 hxy.symm).elim | exact (n46 hxy.symm).elim
  exact hne ((honly a ha b hb hab).trans (honly c hcS d hd hcd).symm)

private lemma exists_path_card_seven_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) (hcard : Fintype.card V = 7) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = 4 := by
  classical
  refine by_contra_ham_path hG hcard huv fun e hno ↦ ?_
  have n03 : ¬ G.Adj (e 0) (e 3) := fun h ↦
    hno [0, 3, 4, 5, 6] rfl rfl (by decide) rfl (by simp [h])
  have n36 : ¬ G.Adj (e 3) (e 6) := fun h ↦
    hno [0, 1, 2, 3, 6] rfl rfl (by decide) rfl (by simp [h])
  have n14 : ¬ G.Adj (e 1) (e 4) := fun h ↦
    hno [0, 1, 4, 5, 6] rfl rfl (by decide) rfl (by simp [h])
  have n25 : ¬ G.Adj (e 2) (e 5) := fun h ↦
    hno [0, 1, 2, 5, 6] rfl rfl (by decide) rfl (by simp [h])
  have hdeg3 : G.Adj (e 3) (e 1) ∨ G.Adj (e 3) (e 5) := by
    obtain ⟨j, hj3, hj2, hj4, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 3 2 4
    fin_cases j <;> dsimp at hadj
    · exact (n03 hadj.symm).elim
    · exact Or.inl hadj
    · exact (hj2 rfl).elim
    · exact (hj3 rfl).elim
    · exact (hj4 rfl).elim
    · exact Or.inr hadj
    · exact (n36 hadj).elim
  have n04_46 : ¬ (G.Adj (e 0) (e 4) ∧ G.Adj (e 4) (e 6)) := fun ⟨h04, h46⟩ ↦
    hdeg3.elim
      (fun h ↦ hno [0, 1, 3, 4, 6] rfl rfl (by decide) rfl (by simp [h.symm, h46]))
      (fun h ↦ hno [0, 4, 3, 5, 6] rfl rfl (by decide) rfl (by simp [h04, h]))
  have n02_26 : ¬ (G.Adj (e 0) (e 2) ∧ G.Adj (e 2) (e 6)) := fun ⟨h02, h26⟩ ↦
    hdeg3.elim
      (fun h ↦ hno [0, 1, 3, 2, 6] rfl rfl (by decide) rfl (by simp [h.symm, h26]))
      (fun h ↦ hno [0, 2, 3, 5, 6] rfl rfl (by decide) rfl (by simp [h02, h]))
  have n04 : ¬ G.Adj (e 0) (e 4) := fun h04 ↦ by
    have n26 : ¬ G.Adj (e 2) (e 6) := fun h ↦
      hno [0, 4, 3, 2, 6] rfl rfl (by decide) rfl (by simp [h04, h])
    have n46 : ¬ G.Adj (e 4) (e 6) := fun h ↦ n04_46 ⟨h04, h⟩
    obtain ⟨j, hj6, hj0, hj5, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 6 0 5
    have h16 : G.Adj (e 1) (e 6) := by
      fin_cases j <;> dsimp at hadj
      · exact (hj0 rfl).elim
      · exact hadj.symm
      · exact (n26 hadj.symm).elim
      · exact (n36 hadj.symm).elim
      · exact (n46 hadj.symm).elim
      · exact (hj5 rfl).elim
      · exact (hj6 rfl).elim
    rcases hdeg3 with h | h
    · exact hno [0, 4, 3, 1, 6] rfl rfl (by decide) rfl (by simp [h04, h, h16])
    · exact hno [0, 4, 3, 5, 6] rfl rfl (by decide) rfl (by simp [h04, h])
  have n26 : ¬ G.Adj (e 2) (e 6) := fun h26 ↦ by
    have n02 : ¬ G.Adj (e 0) (e 2) := fun h ↦ n02_26 ⟨h, h26⟩
    obtain ⟨j, hj0, hj1, hj6, hadj⟩ := exists_adj_out_of_pair hG (by omega) e 0 1 6
    have h05 : G.Adj (e 0) (e 5) := by
      fin_cases j <;> dsimp at hadj
      · exact (hj0 rfl).elim
      · exact (hj1 rfl).elim
      · exact (n02 hadj).elim
      · exact (n03 hadj).elim
      · exact (n04 hadj).elim
      · exact hadj
      · exact (hj6 rfl).elim
    rcases hdeg3 with h | h
    · exact hno [0, 1, 3, 2, 6] rfl rfl (by decide) rfl (by simp [h.symm, h26])
    · exact hno [0, 5, 3, 2, 6] rfl rfl (by decide) rfl (by simp [h05, h.symm, h26])
  have n02 : ¬ G.Adj (e 0) (e 2) := fun h02 ↦ by
    have n46 : ¬ G.Adj (e 4) (e 6) := fun h ↦
      hno [0, 2, 3, 4, 6] rfl rfl (by decide) rfl (by simp [h02, h])
    rcases hdeg3 with h | h
    · obtain ⟨m, hm4, hm3, hm5, hadj4⟩ := exists_adj_out_of_pair hG (by omega) e 4 3 5
      fin_cases m <;> dsimp at hadj4
      · exact n04 hadj4.symm
      · exact n14 hadj4.symm
      · exact hno [0, 2, 4, 5, 6] rfl rfl (by decide) rfl (by simp [h02, hadj4.symm])
      · exact hm3 rfl
      · exact hm4 rfl
      · exact hm5 rfl
      · exact n46 hadj4
    · exact hno [0, 2, 3, 5, 6] rfl rfl (by decide) rfl (by simp [h02, h])
  have n46 : ¬ G.Adj (e 4) (e 6) := fun h46 ↦ by
    rcases hdeg3 with h | h
    · exact hno [0, 1, 3, 4, 6] rfl rfl (by decide) rfl (by simp [h.symm, h46])
    · obtain ⟨m, hm2, hm1, hm3, hadj2⟩ := exists_adj_out_of_pair hG (by omega) e 2 1 3
      fin_cases m <;> dsimp at hadj2
      · exact n02 hadj2.symm
      · exact hm1 rfl
      · exact hm2 rfl
      · exact hm3 rfl
      · exact hno [0, 1, 2, 4, 6] rfl rfl (by decide) rfl (by simp [hadj2, h46])
      · exact n25 hadj2
      · exact n26 hadj2
  exact not_exists_cut_two hG hcard (e.injective.ne (by decide : (1 : Fin 7) ≠ 5)) {e 0, e 6}
    (by rintro (h | h) <;> exact absurd (e.injective h) (by decide))
    (by rintro (h | h) <;> exact absurd (e.injective h) (by decide))
    ⟨e 0, Or.inl rfl⟩
    ⟨e 2, e.injective.ne (by decide), e.injective.ne (by decide),
      by rintro (h | h) <;> exact absurd (e.injective h) (by decide)⟩
    (fun a ha b hb1 hb5 hbA hadj ↦ by
      have hiy := e.apply_symm_apply b; generalize e.symm b = j at hiy
      have hb234 : b = e 2 ∨ b = e 3 ∨ b = e 4 := by
        fin_cases j
        · exact (hbA (Or.inl hiy.symm)).elim
        · exact (hb1 hiy.symm).elim
        · exact Or.inl hiy.symm
        · exact Or.inr (Or.inl hiy.symm)
        · exact Or.inr (Or.inr hiy.symm)
        · exact (hb5 hiy.symm).elim
        · exact (hbA (Or.inr hiy.symm)).elim
      rcases ha with rfl | rfl <;> rcases hb234 with rfl | rfl | rfl
      · exact n02 hadj
      · exact n03 hadj
      · exact n04 hadj
      · exact n26 hadj.symm
      · exact n36 hadj.symm
      · exact n46 hadj.symm)

/-- Every finite simple graph on fewer than `8` vertices satisfies the Faudree–Schelp Conjecture. -/
theorem faudreeSchelpConjectureFor_of_card_lt_eight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V < 8) : FaudreeSchelpConjectureFor G := by
  rw [faudreeSchelpConjectureFor_iff_nat]
  intro hG k hk1 hk2
  by_cases htop : k + 1 = Fintype.card V
  · rw [htop]; exact hasPathOfOrder_card_iff_isHamiltonianConnected.mpr hG
  · rw [hasPathOfOrder_succ_iff]
    intro u v huv
    rcases (by omega : Fintype.card V = 4 ∨ Fintype.card V = 5 ∨
        Fintype.card V = 6 ∨ Fintype.card V = 7) with h4 | h5 | h6 | h7
    · obtain rfl : k = 2 := by omega
      exact exists_path_card_four hG h4 huv
    · obtain rfl : k = 3 := by omega
      exact exists_path_card_five hG h5 huv
    · rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
      · exact exists_path_card_six_three hG h6 huv
      · exact exists_path_card_six_four hG h6 huv
    · rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
      · exact exists_path_card_seven_four hG h7 huv
      · exact exists_path_card_seven_five hG h7 huv

/-- Every finite counterexample to the Faudree–Schelp Conjecture has at least `8` vertices. -/
theorem eight_le_card_of_not_faudreeSchelpConjectureFor {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : ¬ FaudreeSchelpConjectureFor G) : 8 ≤ Fintype.card V :=
  not_lt.mp fun hlt ↦ h (faudreeSchelpConjectureFor_of_card_lt_eight G hlt)

/-- Every finite counterexample to the Faudree–Schelp Conjecture has at least `12` edges. -/
theorem twelve_le_card_edgeFinset_of_not_faudreeSchelpConjectureFor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : ¬ FaudreeSchelpConjectureFor G) :
    12 ≤ G.edgeFinset.card := by
  have h8 : 8 ≤ Fintype.card V := eight_le_card_of_not_faudreeSchelpConjectureFor h
  have hhc : G.IsHamiltonianConnected := by
    by_contra hnhc
    exact h ((faudreeSchelpConjectureFor_iff_nat).mpr fun hhc ↦ (hnhc hhc).elim)
  have hdeg := hhc.three_mul_card_le_two_mul_card_edgeFinset (by omega)
  omega

end Papers.arxiv_2506_09667
