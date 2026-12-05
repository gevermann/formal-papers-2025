module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2510_19681.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Extremal Graphs and Clique-Prefix Threshold

Extremal first Zagreb graph family $\Phi(n, m, \ell, k)$, degree-ordered canonical representation
on `Fin n`, vertex-shifting lemmas, clique-prefix threshold $\omega(G)$, and split-set edge upper
bound, formalized under standard Lean axioms (`arXiv:2510.19681`).

## Main declarations

* **Decidability and equivalence transport helpers**: `firstZagrebIndex_congr_dec`,
  `degree_congr_dec`, `card_edgeFinset_congr_dec`, `card_fin_lt`, `card_fin_Ico`, `card_fin_ge`,
  `sortFinsetDesc`, `antitone_sortFinsetDesc`.
* **Extremal Zagreb graph family $\Phi(n, m, \ell, k)$**: `maxConstrainedZagreb`,
  `extremalGraphFamily`, `exists_mem_extremalGraphFamily`, `extremalGraphFamily_nonempty`,
  `le_of_constrainedGraphFamily_nonempty`, `firstZagrebIndex_le_of_mem_extremalGraphFamily`,
  `mem_extremalGraphFamily_of_le`, `copyCount_eq_maxCherryCount_of_mem_extremalGraphFamily`,
  `cherryDensity_eq_maxCherryDensity_of_mem_extremalGraphFamily`,
  `mul_maxCherryDensity_eq_maxConstrainedZagreb_sub`.
* **Degree-ordered canonical representation and shifting**: `IsOrderedConstrained`,
  `exists_orderedConstrained_iso`, `exists_isOrderedConstrained_of_mem_extremalGraphFamily`,
  `orderedExtremal_adj_cross`, `orderedExtremal_adj_internal`,
  `neighborFinset_of_orderedExtremal`, `neighborFinset_subset_of_orderedExtremal`,
  `orderedExtremal_adj_of_lt_minDegree`.
* **Clique threshold $\omega(G)$ and edge upper bound**: `omegaThreshold`, `omegaThreshold_le`,
  `isClique_lt_omegaThreshold`, `le_omegaThreshold_of_isClique`, `isIndepSet_Ico_omegaThreshold`,
  `exists_lt_omegaThreshold_not_adj`, `card_edgeFinset_add_choose_two_le`,
  `card_edgeFinset_le_of_indep_split`, `card_edgeFinset_le_of_orderedExtremal`.

## Source correspondence

Corresponds to Sections 4 and 5 (`Star_main_revision.tex`,
lines 716--804 and 1064--1107): `\phi`, `\Phi`, the clique threshold `\omega(G)`, and the split-set
edge upper bound (`arXiv:2510.19681`).

## Formalization Notes

None in the extremal graph ordering and vertex-shifting lemmas formalized in this module.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

/-! ### 1. Extremal First Zagreb Graph Family -/

/-- First Zagreb index is independent of the choice of `DecidableRel G.Adj`. -/
theorem firstZagrebIndex_congr_dec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.firstZagrebIndex V _ G d₁ = @SimpleGraph.firstZagrebIndex V _ G d₂ := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Vertex degree is independent of the `Fintype (G.neighborSet v)` instance. -/
theorem degree_congr_dec {V : Type*} (G : SimpleGraph V) (v : V)
    (d₁ : Fintype (G.neighborSet v)) (d₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v d₁ = @SimpleGraph.degree V G v d₂ := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Edge-finset cardinality is independent of the `Fintype G.edgeSet` instance. -/
theorem card_edgeFinset_congr_dec {V : Type*} (G : SimpleGraph V)
    (d₁ : Fintype G.edgeSet) (d₂ : Fintype G.edgeSet) :
    #(@SimpleGraph.edgeFinset V G d₁) = #(@SimpleGraph.edgeFinset V G d₂) := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Maximum first Zagreb index
$\phi(n, m, \ell, k) = \max\{Z_1(G) : G \in \mathcal{G}(n, m, \ell, k)\}$ (`0` when empty). -/
noncomputable def maxConstrainedZagreb (n m l k : ℕ) : ℝ :=
  sSup ((fun G : SimpleGraph (Fin n) ↦
    @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj)) ''
    constrainedGraphFamily n m l k)

/-- Definitional unfolding of `maxConstrainedZagreb`. -/
theorem maxConstrainedZagreb_def (n m l k : ℕ) :
    maxConstrainedZagreb n m l k =
      sSup ((fun G : SimpleGraph (Fin n) ↦
        @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj)) ''
        constrainedGraphFamily n m l k) := by rfl

/-- Every graph in `constrainedGraphFamily n m l k` has first Zagreb index at most
`maxConstrainedZagreb n m l k`. -/
theorem firstZagrebIndex_le_maxConstrainedZagreb {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G ∈ constrainedGraphFamily n m l k) :
    G.firstZagrebIndex ≤ maxConstrainedZagreb n m l k := by
  rw [firstZagrebIndex_congr_dec G _ (Classical.decRel G.Adj)]
  exact le_csSup ((Set.toFinite _).image _).bddAbove
    (Set.mem_image_of_mem
      (fun H : SimpleGraph (Fin n) ↦
        @SimpleGraph.firstZagrebIndex _ _ H (Classical.decRel H.Adj)) hG)

/-- The extremal graph family $\Phi(n, m, \ell, k)$ of graphs in $\mathcal{G}(n, m, \ell, k)$
attaining `maxConstrainedZagreb n m l k`. -/
def extremalGraphFamily (n m l k : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G ∈ constrainedGraphFamily n m l k |
    @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj) =
      maxConstrainedZagreb n m l k}

/-- Definitional unfolding of `extremalGraphFamily`. -/
theorem extremalGraphFamily_def (n m l k : ℕ) :
    extremalGraphFamily n m l k =
      {G ∈ constrainedGraphFamily n m l k |
        @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj) =
          maxConstrainedZagreb n m l k} := by rfl

/-- Membership characterization for `extremalGraphFamily`. -/
@[simp, grind =]
theorem mem_extremalGraphFamily_iff {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] :
    G ∈ extremalGraphFamily n m l k ↔
      G ∈ constrainedGraphFamily n m l k ∧
        G.firstZagrebIndex = maxConstrainedZagreb n m l k := by
  rw [extremalGraphFamily_def, firstZagrebIndex_congr_dec G _ (Classical.decRel G.Adj)]
  rfl

/-- Attainment of `maxConstrainedZagreb`: `extremalGraphFamily n m l k` is nonempty whenever
`constrainedGraphFamily n m l k` is nonempty. -/
theorem exists_mem_extremalGraphFamily {n m l k : ℕ}
    (hne : (constrainedGraphFamily n m l k).Nonempty) :
    ∃ G ∈ extremalGraphFamily n m l k, True := by
  obtain ⟨G, hG, hEq⟩ :=
    (Set.mem_image _ _ _).mp <|
      (hne.image fun H : SimpleGraph (Fin n) ↦
        @SimpleGraph.firstZagrebIndex _ _ H (Classical.decRel H.Adj)).csSup_mem
        ((Set.toFinite _).image _)
  exact ⟨G, ⟨hG, hEq⟩, trivial⟩

/-- Nonemptiness of `extremalGraphFamily n m l k` when `constrainedGraphFamily n m l k` is
nonempty. -/
theorem extremalGraphFamily_nonempty {n m l k : ℕ}
    (hne : (constrainedGraphFamily n m l k).Nonempty) :
    (extremalGraphFamily n m l k).Nonempty := by
  obtain ⟨G, hG, _⟩ := exists_mem_extremalGraphFamily hne
  exact ⟨G, hG⟩

/-- If `constrainedGraphFamily n m l k` is nonempty, then `l ≤ n`. -/
theorem le_of_constrainedGraphFamily_nonempty {n m l k : ℕ}
    (hne : (constrainedGraphFamily n m l k).Nonempty) : l ≤ n := by
  obtain ⟨G, hG⟩ := hne
  obtain ⟨_, I, _, rfl, _⟩ := mem_constrainedGraphFamily_iff.mp hG
  exact (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)

/-- An extremal graph in `extremalGraphFamily n m l k` maximizes `firstZagrebIndex` over all
graphs in `constrainedGraphFamily n m l k`. -/
theorem firstZagrebIndex_le_of_mem_extremalGraphFamily {n m l k : ℕ}
    {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G ∈ extremalGraphFamily n m l k) (hH : H ∈ constrainedGraphFamily n m l k) :
    H.firstZagrebIndex ≤ G.firstZagrebIndex :=
  (mem_extremalGraphFamily_iff.mp hG).2 ▸ firstZagrebIndex_le_maxConstrainedZagreb hH

/-- Any feasible graph with first Zagreb index at least that of an extremal graph is itself
extremal. -/
theorem mem_extremalGraphFamily_of_le {n m l k : ℕ} {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hG : G ∈ extremalGraphFamily n m l k) (hG' : G' ∈ constrainedGraphFamily n m l k)
    (hle : G.firstZagrebIndex ≤ G'.firstZagrebIndex) :
    G' ∈ extremalGraphFamily n m l k :=
  mem_extremalGraphFamily_iff.mpr
    ⟨hG', le_antisymm (firstZagrebIndex_le_maxConstrainedZagreb hG')
      ((mem_extremalGraphFamily_iff.mp hG).2 ▸ hle)⟩

/-- Every graph in `extremalGraphFamily n m l k` attains `maxCherryCount n m l k`. -/
theorem copyCount_eq_maxCherryCount_of_mem_extremalGraphFamily {n m l k : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G ∈ extremalGraphFamily n m l k) :
    G.copyCount cherryGraph = maxCherryCount n m l k := by
  classical
  obtain ⟨H, hH, hHmax⟩ := exists_mem_constrainedGraphFamily_eq_maxCherryCount ⟨G, hG.1⟩
  have hmG : #G.edgeFinset = m := (mem_constrainedGraphFamily_iff_degree.mp hG.1).1
  have hmH : #H.edgeFinset = m := (mem_constrainedGraphFamily_iff_degree.mp hH).1
  have hle : H.copyCount cherryGraph ≤ G.copyCount cherryGraph :=
    (copyCount_cherryGraph_le_iff_firstZagrebIndex_le (hmH.trans hmG.symm)).mpr
      (firstZagrebIndex_le_of_mem_extremalGraphFamily hG hH)
  exact le_antisymm (copyCount_le_maxCherryCount hG.1) (hHmax ▸ hle)

/-- Every graph in `extremalGraphFamily n m l k` attains `maxCherryDensity n m l k`. -/
theorem cherryDensity_eq_maxCherryDensity_of_mem_extremalGraphFamily {n m l k : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G ∈ extremalGraphFamily n m l k) :
    cherryDensity G = maxCherryDensity n m l k := by
  obtain ⟨H, hH, hHmax⟩ := exists_mem_constrainedGraphFamily_eq_maxCherryDensity ⟨G, hG.1⟩
  have hcnt : H.copyCount cherryGraph ≤ G.copyCount cherryGraph := by
    rw [copyCount_eq_maxCherryCount_of_mem_extremalGraphFamily hG]
    exact copyCount_le_maxCherryCount hH
  have hle : cherryDensity H ≤ cherryDensity G := by
    rw [cherryDensity_def, cherryDensity_def]
    exact div_le_div_of_nonneg_right (mod_cast hcnt) (by positivity)
  exact le_antisymm (cherryDensity_le_maxCherryDensity hG.1) (hHmax ▸ hle)

/-- Exact algebraic relation between `maxCherryDensity` and `maxConstrainedZagreb` when `3 ≤ n`
and `constrainedGraphFamily n m l k` is nonempty. -/
theorem mul_maxCherryDensity_eq_maxConstrainedZagreb_sub {n m l k : ℕ} (hn : 3 ≤ n)
    (hne : (constrainedGraphFamily n m l k).Nonempty) :
    ((n : ℝ) * (n - 1) * (n - 2)) * maxCherryDensity n m l k =
      maxConstrainedZagreb n m l k - 2 * (m : ℝ) := by
  classical
  obtain ⟨G, hG⟩ := extremalGraphFamily_nonempty hne
  have hmG : #G.edgeFinset = m := (mem_constrainedGraphFamily_iff_degree.mp hG.1).1
  have h := mul_cherryDensity_eq_firstZagrebIndex_sub G (by simpa using hn)
  rw [Fintype.card_fin, cherryDensity_eq_maxCherryDensity_of_mem_extremalGraphFamily hG,
    (mem_extremalGraphFamily_iff.mp hG).2, hmG] at h
  exact h

/-! ### 2. Canonical Degree-Ordered Representation on `Fin n` -/

/-- Number of elements of `Fin n` strictly below `a` (for `a ≤ n`). -/
theorem card_fin_lt {n a : ℕ} (ha : a ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ u.1 < a) = a := by
  have heq : (Finset.univ.filter fun u : Fin n ↦ u.1 < a) =
      Finset.univ.map (Fin.castLEEmb ha) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun h ↦ ⟨⟨u.1, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Number of elements of `Fin n` in the half-open interval `[a, b)` (for `a ≤ b ≤ n`). -/
theorem card_fin_Ico {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) = b - a := by
  have hdisj : Disjoint (Finset.univ.filter fun u : Fin n ↦ u.1 < a)
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) := by
    rw [Finset.disjoint_filter]; intro _ _ _ _; omega
  have hunion : (Finset.univ.filter fun u : Fin n ↦ u.1 < a) ∪
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) =
        (Finset.univ.filter fun u : Fin n ↦ u.1 < b) := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_fin_lt (hab.trans hb), card_fin_lt hb] at hc; omega

/-- Number of elements of `Fin n` at least `a` (for `a ≤ n`). -/
theorem card_fin_ge {n a : ℕ} (ha : a ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ a ≤ u.1) = n - a := by
  simpa using card_fin_Ico ha le_rfl

/-- Canonical degree-ordered constrained predicate on `Fin n`: `G` has `m` edges, the tail
`I = {u : Fin n | n - l ≤ u.1}` is an independent set with minimum degree at least `k`, and
vertex degrees are nonincreasing on `V = [0, n - l)` and on `I = [n - l, n)`. -/
def IsOrderedConstrained (n m l k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G ∈ graphFamilyEdges n m ∧
    G.IsIndepSet {u : Fin n | n - l ≤ u.1} ∧
    (∀ u : Fin n, n - l ≤ u.1 → k ≤ (G.neighborSet u).ncard) ∧
    (∀ i j : Fin n, i.1 ≤ j.1 → j.1 < n - l →
      (G.neighborSet j).ncard ≤ (G.neighborSet i).ncard) ∧
    (∀ i j : Fin n, n - l ≤ i.1 → i.1 ≤ j.1 →
      (G.neighborSet j).ncard ≤ (G.neighborSet i).ncard)

/-- Definitional unfolding of `IsOrderedConstrained`. -/
theorem isOrderedConstrained_def (n m l k : ℕ) (G : SimpleGraph (Fin n)) :
    IsOrderedConstrained n m l k G ↔
      G ∈ graphFamilyEdges n m ∧
        G.IsIndepSet {u : Fin n | n - l ≤ u.1} ∧
        (∀ u : Fin n, n - l ≤ u.1 → k ≤ (G.neighborSet u).ncard) ∧
        (∀ i j : Fin n, i.1 ≤ j.1 → j.1 < n - l →
          (G.neighborSet j).ncard ≤ (G.neighborSet i).ncard) ∧
        (∀ i j : Fin n, n - l ≤ i.1 → i.1 ≤ j.1 →
          (G.neighborSet j).ncard ≤ (G.neighborSet i).ncard) := by rfl

/-- Characterization of `IsOrderedConstrained` in terms of `#G.edgeFinset` and `G.degree`. -/
theorem isOrderedConstrained_iff_degree {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] :
    IsOrderedConstrained n m l k G ↔
      #G.edgeFinset = m ∧
        G.IsIndepSet ((Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1) : Set (Fin n)) ∧
        (∀ u ∈ Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1, k ≤ G.degree u) ∧
        (∀ i j : Fin n, i.1 ≤ j.1 → j.1 < n - l → G.degree j ≤ G.degree i) ∧
        (∀ i j : Fin n, n - l ≤ i.1 → i.1 ≤ j.1 → G.degree j ≤ G.degree i) := by
  have hset : ((Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1) : Set (Fin n)) =
      {u : Fin n | n - l ≤ u.1} := by ext u; simp
  rw [isOrderedConstrained_def, mem_graphFamilyEdges_iff_card_edgeFinset, hset]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.ncard_neighborSet]

/-- For `l ≤ n`, any graph satisfying `IsOrderedConstrained n m l k G` belongs to
`constrainedGraphFamily n m l k`. -/
theorem IsOrderedConstrained.mem_constrainedGraphFamily {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    (hl : l ≤ n) (h : IsOrderedConstrained n m l k G) :
    G ∈ constrainedGraphFamily n m l k := by
  classical
  obtain ⟨hm, hind, hmin, _, _⟩ := isOrderedConstrained_iff_degree.mp h
  refine mem_constrainedGraphFamily_iff_degree.mpr
    ⟨hm, Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1, hind, ?_, hmin⟩
  rw [card_fin_ge (Nat.sub_le n l)]; omega

/-- Enumeration of a finset `S` of cardinality `s` in nonincreasing order of `f`. -/
noncomputable def sortFinsetDesc {α : Type*} (S : Finset α) {s : ℕ}
    (hs : #S = s) (f : α → ℕ) : Fin s ≃ S :=
  let e₀ : Fin s ≃ S := (Finset.equivFinOfCardEq hs).symm
  (Tuple.sortDesc fun i : Fin s ↦ f (e₀ i)).trans e₀

/-- Definitional unfolding of `sortFinsetDesc`. -/
theorem sortFinsetDesc_def {α : Type*} (S : Finset α) {s : ℕ}
    (hs : #S = s) (f : α → ℕ) :
    sortFinsetDesc S hs f =
      let e₀ : Fin s ≃ S := (Finset.equivFinOfCardEq hs).symm
      (Tuple.sortDesc fun i : Fin s ↦ f (e₀ i)).trans e₀ := by rfl

/-- The enumeration `sortFinsetDesc S hs f` is antitone with respect to `f`. -/
theorem antitone_sortFinsetDesc {α : Type*} (S : Finset α) {s : ℕ}
    (hs : #S = s) (f : α → ℕ) {i j : Fin s} (hij : i ≤ j) :
    f (sortFinsetDesc S hs f j) ≤ f (sortFinsetDesc S hs f i) :=
  Tuple.antitone_sortDesc (fun r : Fin s ↦ f ((Finset.equivFinOfCardEq hs).symm r)) hij

/-- Given a feasible graph `G` with witness independent set `I₀` of size `l`, constructs a
permutation `σ` of `Fin n` such that `G.comap σ` satisfies `IsOrderedConstrained n m l k`,
maps `[n - l, n)` onto `I₀`, and preserves the degree sum on `I₀`. -/
theorem exists_orderedConstrained_iso {n m l k : ℕ} (hl : l ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hm : #G.edgeFinset = m)
    {I₀ : Finset (Fin n)} (hI₀_ind : G.IsIndepSet (I₀ : Set (Fin n))) (hI₀_card : #I₀ = l)
    (hI₀_deg : ∀ u ∈ I₀, k ≤ G.degree u) :
    ∃ σ : Equiv.Perm (Fin n),
      IsOrderedConstrained n m l k (G.comap σ) ∧
      (∀ x : Fin n, n - l ≤ x.1 ↔ σ x ∈ I₀) ∧
      (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ n - l ≤ u.1),
        ((G.comap σ).neighborSet u).ncard) = ∑ u ∈ I₀, (G.neighborSet u).ncard := by
  classical
  let V₀ : Finset (Fin n) := Finset.univ \ I₀
  have hV₀_card : #V₀ = n - l := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ, Fintype.card_fin,
      hI₀_card]
  let eV := sortFinsetDesc V₀ hV₀_card (fun v ↦ G.degree v)
  let eI := sortFinsetDesc I₀ hI₀_card (fun u ↦ G.degree u)
  let σFun : Fin n → Fin n := fun x ↦
    if hx : x.1 < n - l then (eV ⟨x.1, hx⟩).1 else (eI ⟨x.1 - (n - l), by omega⟩).1
  have hσ_inj : Function.Injective σFun := by
    intro x y hxy
    dsimp only [σFun] at hxy
    split_ifs at hxy with hx hy hy
    · exact Fin.ext (Fin.mk.inj (eV.injective (Subtype.ext hxy)))
    · exfalso
      have hmemV : (eV ⟨x.1, hx⟩).1 ∈ V₀ := (eV ⟨x.1, hx⟩).2
      have hmemI : (eI ⟨y.1 - (n - l), by omega⟩).1 ∈ I₀ := (eI _).2
      rw [hxy] at hmemV
      exact (Finset.mem_sdiff.mp hmemV).2 hmemI
    · exfalso
      have hmemI : (eI ⟨x.1 - (n - l), by omega⟩).1 ∈ I₀ := (eI _).2
      have hmemV : (eV ⟨y.1, hy⟩).1 ∈ V₀ := (eV ⟨y.1, hy⟩).2
      rw [hxy] at hmemI
      exact (Finset.mem_sdiff.mp hmemV).2 hmemI
    · have heq := Fin.mk.inj (eI.injective (Subtype.ext hxy))
      ext; omega
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, rfl⟩)
  have hσ_lt : ∀ (x : Fin n) (hx : x.1 < n - l), σ x = (eV ⟨x.1, hx⟩).1 := fun x hx ↦ by
    change σFun x = _; dsimp only [σFun]; simp [hx]
  have hσ_ge : ∀ (x : Fin n) (hx : ¬ x.1 < n - l),
      σ x = (eI ⟨x.1 - (n - l), by omega⟩).1 := fun x hx ↦ by
    change σFun x = _; dsimp only [σFun]; simp [hx]
  have hσ_mem : ∀ x : Fin n, n - l ≤ x.1 ↔ σ x ∈ I₀ := by
    intro x
    by_cases hx : x.1 < n - l
    · rw [hσ_lt x hx]
      exact ⟨by omega, fun h ↦ absurd h (Finset.mem_sdiff.mp (eV _).2).2⟩
    · rw [hσ_ge x hx]
      exact ⟨fun _ ↦ (eI _).2, fun _ ↦ by omega⟩
  refine ⟨σ, ?_, hσ_mem, ?_⟩
  · rw [isOrderedConstrained_iff_degree]
    refine ⟨(card_edgeFinset_comap_equiv G σ).trans hm, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab hAdj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hI₀_ind ((hσ_mem a).mp ha) ((hσ_mem b).mp hb) (σ.injective.ne hab) hAdj
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [degree_comap_equiv]
      exact hI₀_deg (σ u) ((hσ_mem u).mp hu)
    · intro i j hij hj
      have hi : i.1 < n - l := hij.trans_lt hj
      rw [degree_comap_equiv, degree_comap_equiv, hσ_lt j hj, hσ_lt i hi]
      exact antitone_sortFinsetDesc V₀ hV₀_card (fun v ↦ G.degree v) (Fin.mk_le_mk.mpr hij)
    · intro i j hi hij
      have hi' : ¬ i.1 < n - l := by omega
      have hj' : ¬ j.1 < n - l := by omega
      rw [degree_comap_equiv, degree_comap_equiv, hσ_ge j hj', hσ_ge i hi']
      exact antitone_sortFinsetDesc I₀ hI₀_card (fun u ↦ G.degree u)
        (Fin.mk_le_mk.mpr (by omega))
  · have himg : (Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1).map σ.toEmbedding = I₀ := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hσ_mem x).mp hx,
        fun hy ↦ ⟨σ.symm y, (hσ_mem (σ.symm y)).mpr (by simpa using hy), σ.apply_symm_apply y⟩⟩
    rw [← himg, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Equiv.toEmbedding_apply, SimpleGraph.ncard_neighborSet]
    exact degree_comap_equiv G σ u

/-- Every graph `G ∈ extremalGraphFamily n m l k` (`l ≤ n`) is isomorphic via a vertex
permutation of `Fin n` to a graph `G' ∈ extremalGraphFamily n m l k` satisfying
`IsOrderedConstrained n m l k G'`. -/
theorem exists_isOrderedConstrained_of_mem_extremalGraphFamily {n m l k : ℕ} (hl : l ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G ∈ extremalGraphFamily n m l k) :
    ∃ G' ∈ extremalGraphFamily n m l k,
      Nonempty (G' ≃g G) ∧ IsOrderedConstrained n m l k G' := by
  classical
  obtain ⟨hGc, hGZ⟩ := mem_extremalGraphFamily_iff.mp hG
  obtain ⟨hm, I₀, hI₀_ind, hI₀_card, hI₀_deg⟩ := mem_constrainedGraphFamily_iff_degree.mp hGc
  obtain ⟨σ, hOrd, _, _⟩ := exists_orderedConstrained_iso hl hm hI₀_ind hI₀_card hI₀_deg
  refine ⟨G.comap σ, mem_extremalGraphFamily_iff.mpr ⟨hOrd.mem_constrainedGraphFamily hl,
    (firstZagrebIndex_comap_equiv G σ).trans hGZ⟩,
    ⟨{ toEquiv := σ, map_rel_iff' := Iff.rfl }⟩, hOrd⟩

/-! ### 3. Vertex-Shifting on Degree-Ordered Extremal Graphs -/

/-- Cross-edge shifting on a degree-ordered extremal graph: if `u ∈ [n - l, n)` is adjacent to
`v ∈ [0, n - l)`, then `u` is adjacent to every `v'` with `v'.1 ≤ v.1`. -/
theorem orderedExtremal_adj_cross {n m l k : ℕ} (hl : l ≤ n) {G : SimpleGraph (Fin n)}
    (hG_ext : G ∈ extremalGraphFamily n m l k) (hG_ord : IsOrderedConstrained n m l k G)
    {u v v' : Fin n} (hu : n - l ≤ u.1) (hv' : v'.1 ≤ v.1) (hv : v.1 < n - l)
    (huv : G.Adj u v) : G.Adj u v' := by
  classical
  rcases eq_or_lt_of_le hv' with heq | hlt
  · exact Fin.ext heq ▸ huv
  · by_contra hnot
    obtain ⟨hm, hind, hmin, hdegV, _⟩ := isOrderedConstrained_iff_degree.mp hG_ord
    have huv'_ne : u ≠ v' := fun h ↦ by have := congrArg Fin.val h; omega
    let G' := edgeSwapGraph G u v u v'
    have hG'_mem : G' ∈ constrainedGraphFamily n m l k := by
      rw [mem_constrainedGraphFamily_iff_degree]
      refine ⟨(card_edgeFinset_edgeSwapGraph G huv huv'_ne hnot).trans hm,
        Finset.univ.filter fun w : Fin n ↦ n - l ≤ w.1, ?_,
        by rw [card_fin_ge (Nat.sub_le n l)]; omega, ?_⟩
      · intro a ha b hb hab hAdj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rcases (edgeSwapGraph_adj.mp hAdj) with ⟨hGa, _⟩ | ⟨heq, _⟩
        · exact hind (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) hab hGa
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · intro w hw
        have hw' : n - l ≤ w.1 := (Finset.mem_filter.mp hw).2
        have hwv : w ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
        have hwv' : w ≠ v' := fun h ↦ by have := congrArg Fin.val h; omega
        rw [show G'.degree w = G.degree w from
          degree_edgeSwapGraph_pivot_of_ne G huv huv'_ne hnot hwv hwv']
        exact hmin w hw
    have hinter : ({u, v} : Set (Fin n)) ∩ {u, v'} ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨u, by simp⟩
    have hZ := firstZagrebIndex_edgeSwapGraph_of_not_disjoint G huv huv'_ne hnot hinter
    have hdeg_le : (G.degree v : ℝ) ≤ G.degree v' := mod_cast hdegV v' v hlt.le hv
    have hle := firstZagrebIndex_le_of_mem_extremalGraphFamily hG_ext hG'_mem
    linarith

/-- Internal `V`-edge shifting on a degree-ordered extremal graph: if `v₁, v₂ ∈ [0, n - l)` are
adjacent, then any distinct `v₁', v₂'` with `v₁'.1 ≤ v₁.1` and `v₂'.1 ≤ v₂.1` are adjacent. -/
theorem orderedExtremal_adj_internal {n m l k : ℕ} (hl : l ≤ n) {G : SimpleGraph (Fin n)}
    (hG_ext : G ∈ extremalGraphFamily n m l k) (hG_ord : IsOrderedConstrained n m l k G)
    {v₁ v₂ v₁' v₂' : Fin n} (hv₁ : v₁.1 < n - l) (hv₂ : v₂.1 < n - l)
    (hv₁' : v₁'.1 ≤ v₁.1) (hv₂' : v₂'.1 ≤ v₂.1) (hne : v₁' ≠ v₂') (hAdj : G.Adj v₁ v₂) :
    G.Adj v₁' v₂' := by
  classical
  by_contra hnot
  obtain ⟨hm, hind, hmin, hdegV, _⟩ := isOrderedConstrained_iff_degree.mp hG_ord
  let G' := edgeSwapGraph G v₁ v₂ v₁' v₂'
  have hG'_mem : G' ∈ constrainedGraphFamily n m l k := by
    rw [mem_constrainedGraphFamily_iff_degree]
    refine ⟨(card_edgeFinset_edgeSwapGraph G hAdj hne hnot).trans hm,
      Finset.univ.filter fun w : Fin n ↦ n - l ≤ w.1, ?_,
      by rw [card_fin_ge (Nat.sub_le n l)]; omega, ?_⟩
    · intro a ha b hb hab hG'ab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases (edgeSwapGraph_adj.mp hG'ab) with ⟨hGa, _⟩ | ⟨heq, _⟩
      · exact hind (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) hab hGa
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · intro w hw
      have hw' : n - l ≤ w.1 := (Finset.mem_filter.mp hw).2
      rw [show G'.degree w = G.degree w from degree_edgeSwapGraph_of_ne G hAdj hne hnot
        (fun h ↦ by have := congrArg Fin.val h; omega)
        (fun h ↦ by have := congrArg Fin.val h; omega)
        (fun h ↦ by have := congrArg Fin.val h; omega)
        (fun h ↦ by have := congrArg Fin.val h; omega)]
      exact hmin w hw
  have hdeg1 : (G.degree v₁ : ℝ) ≤ G.degree v₁' := mod_cast hdegV v₁' v₁ hv₁' hv₁
  have hdeg2 : (G.degree v₂ : ℝ) ≤ G.degree v₂' := mod_cast hdegV v₂' v₂ hv₂' hv₂
  have hle := firstZagrebIndex_le_of_mem_extremalGraphFamily hG_ext hG'_mem
  by_cases hdisj : Disjoint ({v₁, v₂} : Set (Fin n)) {v₁', v₂'}
  · have hZ := firstZagrebIndex_edgeSwapGraph_of_disjoint G hAdj hne hnot hdisj
    linarith
  · have hinter : ({v₁, v₂} : Set (Fin n)) ∩ {v₁', v₂'} ≠ ∅ := by
      rwa [Set.disjoint_iff_inter_eq_empty] at hdisj
    have hZ := firstZagrebIndex_edgeSwapGraph_of_not_disjoint G hAdj hne hnot hinter
    linarith

/-- In a degree-ordered extremal graph, every vertex `u ∈ [n - l, n)` has degree at most `n - l`
and its neighborhood is the initial segment `{v : Fin n | v.1 < G.degree u}`. -/
theorem neighborFinset_of_orderedExtremal {n m l k : ℕ} (hl : l ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG_ext : G ∈ extremalGraphFamily n m l k)
    (hG_ord : IsOrderedConstrained n m l k G) {u : Fin n} (hu : n - l ≤ u.1) :
    G.neighborFinset u = Finset.univ.filter (fun v : Fin n ↦ v.1 < G.degree u) ∧
      G.degree u ≤ n - l := by
  obtain ⟨_, hind, _, _, _⟩ := isOrderedConstrained_iff_degree.mp hG_ord
  have hsubV : G.neighborFinset u ⊆ Finset.univ.filter (fun v : Fin n ↦ v.1 < n - l) := by
    intro v hv
    simp only [SimpleGraph.mem_neighborFinset] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    exact hind (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hv.ne hv
  have hdeg_le : G.degree u ≤ n - l := by
    rw [← G.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsubV).trans_eq (card_fin_lt (Nat.sub_le n l))
  let S := Finset.univ.filter (fun v : Fin n ↦ v.1 < G.degree u)
  have hScard : #S = G.degree u := card_fin_lt (hdeg_le.trans (Nat.sub_le n l))
  have hsubS : G.neighborFinset u ⊆ S := by
    intro v hv
    have hvV : v.1 < n - l := (Finset.mem_filter.mp (hsubV hv)).2
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    have hSsub : S ⊆ G.neighborFinset u := by
      intro w hw
      have hwlt : w.1 < G.degree u := (Finset.mem_filter.mp hw).2
      exact (G.mem_neighborFinset u w).mpr
        (orderedExtremal_adj_cross hl hG_ext hG_ord hu (by omega) hvV huv)
    have hv_not : v ∉ S := by simp [S, hge]
    have hins : insert v S ⊆ G.neighborFinset u := Finset.insert_subset hv hSsub
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hv_not, hScard, G.card_neighborFinset_eq_degree] at hcard
    omega
  exact ⟨Finset.eq_of_subset_of_card_le hsubS (by rw [hScard, G.card_neighborFinset_eq_degree]),
    hdeg_le⟩

/-- Nested neighborhoods along `I = [n - l, n)` in a degree-ordered extremal graph. -/
theorem neighborFinset_subset_of_orderedExtremal {n m l k : ℕ} (hl : l ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG_ext : G ∈ extremalGraphFamily n m l k) (hG_ord : IsOrderedConstrained n m l k G)
    {u₁ u₂ : Fin n} (hu₁ : n - l ≤ u₁.1) (hu₁₂ : u₁.1 ≤ u₂.1) :
    G.neighborFinset u₂ ⊆ G.neighborFinset u₁ := by
  have hdeg := (isOrderedConstrained_iff_degree.mp hG_ord).2.2.2.2 u₁ u₂ hu₁ hu₁₂
  rw [(neighborFinset_of_orderedExtremal hl hG_ext hG_ord (hu₁.trans hu₁₂)).1,
    (neighborFinset_of_orderedExtremal hl hG_ext hG_ord hu₁).1]
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  omega

/-- Complete bipartite subgraph between `[0, k)` and `I = [n - l, n)` in a degree-ordered
extremal graph. -/
theorem orderedExtremal_adj_of_lt_minDegree {n m l k : ℕ} (hl : l ≤ n) {G : SimpleGraph (Fin n)}
    (hG_ext : G ∈ extremalGraphFamily n m l k) (hG_ord : IsOrderedConstrained n m l k G)
    {v u : Fin n} (hv : v.1 < k) (hu : n - l ≤ u.1) : G.Adj v u := by
  classical
  have hmin : k ≤ G.degree u :=
    (isOrderedConstrained_iff_degree.mp hG_ord).2.2.1 u
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  have hmem : v ∈ G.neighborFinset u := by
    rw [(neighborFinset_of_orderedExtremal hl hG_ext hG_ord hu).1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.trans_le hmin⟩
  exact ((G.mem_neighborFinset u v).mp hmem).symm

/-! ### 4. Clique-Prefix Threshold $\omega(G)$ and Edge Upper Bound -/

/-- Clique-prefix threshold $\omega(G)$: the maximum size `c ≤ n - l` such that the prefix
`{x : Fin n | x.1 < c}` forms a clique in `G`. -/
noncomputable def omegaThreshold (n l : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {c : ℕ | c ≤ n - l ∧ G.IsClique {x : Fin n | x.1 < c}}

/-- Definitional unfolding of `omegaThreshold`. -/
theorem omegaThreshold_def (n l : ℕ) (G : SimpleGraph (Fin n)) :
    omegaThreshold n l G =
      sSup {c : ℕ | c ≤ n - l ∧ G.IsClique {x : Fin n | x.1 < c}} := by rfl

private lemma omegaThreshold_mem (n l : ℕ) (G : SimpleGraph (Fin n)) :
    omegaThreshold n l G ≤ n - l ∧
      G.IsClique {x : Fin n | x.1 < omegaThreshold n l G} := by
  let S : Set ℕ := {c : ℕ | c ≤ n - l ∧ G.IsClique {x : Fin n | x.1 < c}}
  have h0 : 0 ∈ S := ⟨Nat.zero_le _, fun x hx ↦ by simp at hx⟩
  have hbdd : BddAbove S := ⟨n - l, fun _ hc ↦ hc.1⟩
  exact Nat.sSup_mem ⟨0, h0⟩ hbdd

/-- The clique-prefix threshold satisfies `omegaThreshold n l G ≤ n - l`. -/
theorem omegaThreshold_le (n l : ℕ) (G : SimpleGraph (Fin n)) :
    omegaThreshold n l G ≤ n - l :=
  (omegaThreshold_mem n l G).1

/-- The prefix `{x : Fin n | x.1 < omegaThreshold n l G}` is a clique in `G`. -/
theorem isClique_lt_omegaThreshold (n l : ℕ) (G : SimpleGraph (Fin n)) :
    G.IsClique {x : Fin n | x.1 < omegaThreshold n l G} :=
  (omegaThreshold_mem n l G).2

/-- Any clique prefix `{x : Fin n | x.1 < c}` with `c ≤ n - l` satisfies
`c ≤ omegaThreshold n l G`. -/
theorem le_omegaThreshold_of_isClique {n l c : ℕ} {G : SimpleGraph (Fin n)} (hc : c ≤ n - l)
    (hclq : G.IsClique {x : Fin n | x.1 < c}) : c ≤ omegaThreshold n l G :=
  le_csSup ⟨n - l, fun _ h ↦ h.1⟩ ⟨hc, hclq⟩

/-- In a degree-ordered extremal graph,
`V_2 = {x : Fin n | omegaThreshold n l G ≤ x.1 ∧ x.1 < n - l}` is an independent set. -/
theorem isIndepSet_Ico_omegaThreshold {n m l k : ℕ} (hl : l ≤ n) {G : SimpleGraph (Fin n)}
    (hG_ext : G ∈ extremalGraphFamily n m l k) (hG_ord : IsOrderedConstrained n m l k G) :
    G.IsIndepSet {x : Fin n | omegaThreshold n l G ≤ x.1 ∧ x.1 < n - l} := by
  set ω := omegaThreshold n l G
  have his : ∀ x y : Fin n, ω ≤ x.1 → x.1 < y.1 → y.1 < n - l → ¬ G.Adj x y := by
    intro x y hx hxy hy hAdj
    have hω1 : ω + 1 ≤ n - l := by omega
    have hclq : G.IsClique {a : Fin n | a.1 < ω + 1} := by
      intro a ha b hb hab
      have ha' : a.1 < ω + 1 := ha
      have hb' : b.1 < ω + 1 := hb
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hab_lt | hab_gt
      · exact orderedExtremal_adj_internal hl hG_ext hG_ord (hxy.trans hy) hy
          (by omega) (by omega) hab hAdj
      · exact (orderedExtremal_adj_internal hl hG_ext hG_ord (hxy.trans hy) hy
          (by omega) (by omega) hab.symm hAdj).symm
    have hle : ω + 1 ≤ ω := le_omegaThreshold_of_isClique hω1 hclq
    omega
  intro x hx y hy hne hAdj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact his x y hx.1 hlt hy.2 hAdj
  · exact his y x hy.1 hgt hx.2 hAdj.symm

/-- If `omegaThreshold n l G < n - l` on a degree-ordered extremal graph, there exists a vertex
`j₁` in `[0, omegaThreshold n l G)` non-adjacent to every vertex in
`[omegaThreshold n l G, n - l)`. -/
theorem exists_lt_omegaThreshold_not_adj {n m l k : ℕ} (hl : l ≤ n) {G : SimpleGraph (Fin n)}
    (hG_ext : G ∈ extremalGraphFamily n m l k) (hG_ord : IsOrderedConstrained n m l k G)
    (hω_lt : omegaThreshold n l G < n - l) :
    ∃ j₁ : Fin n, j₁.1 < omegaThreshold n l G ∧
      ∀ w : Fin n, omegaThreshold n l G ≤ w.1 → w.1 < n - l → ¬ G.Adj j₁ w := by
  set ω := omegaThreshold n l G
  have hnot_clq : ¬ G.IsClique {a : Fin n | a.1 < ω + 1} := fun hclq ↦ by
    have hle : ω + 1 ≤ ω := le_omegaThreshold_of_isClique (by omega : ω + 1 ≤ n - l) hclq
    omega
  let vω : Fin n := ⟨ω, by omega⟩
  have hex : ∃ j₁ : Fin n, j₁.1 < ω ∧ ¬ G.Adj j₁ vω := by
    by_contra! hall
    apply hnot_clq
    intro a ha b hb hab
    have ha' : a.1 < ω + 1 := ha
    have hb' : b.1 < ω + 1 := hb
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ha') with ha_eq | ha_lt
    · have hb_lt : b.1 < ω := by
        have := Fin.val_ne_of_ne hab; omega
      have hvw : a = vω := Fin.ext ha_eq
      exact hvw ▸ (hall b hb_lt).symm
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hb') with hb_eq | hb_lt
      · have hvw : b = vω := Fin.ext hb_eq
        exact hvw ▸ hall a ha_lt
      · exact isClique_lt_omegaThreshold n l G ha_lt hb_lt hab
  obtain ⟨j₁, hj₁_lt, hj₁_not⟩ := hex
  refine ⟨j₁, hj₁_lt, fun w hw_ge hw_lt hAdj ↦ hj₁_not ?_⟩
  exact orderedExtremal_adj_internal hl hG_ext hG_ord (by omega) hw_lt
    le_rfl hw_ge (Fin.ne_of_lt hj₁_lt) hAdj

private lemma two_mul_choose_two_eq (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ r ih =>
    have hstep : (r + 1).choose 2 = r.choose 2 + r := by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ r 1
    rw [hstep, mul_add, ih]
    rcases r with _ | t <;> simp
    ring

/-- Additive edge-count upper bound when `[c, n - l)` and `[n - l, n)` are independent sets in
`G : SimpleGraph (Fin n)`. -/
theorem card_edgeFinset_add_choose_two_le {n l c : ℕ} (hl : l ≤ n) (hc : c ≤ n - l)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hV₂ : G.IsIndepSet {x : Fin n | c ≤ x.1 ∧ x.1 < n - l})
    (hI : G.IsIndepSet {x : Fin n | n - l ≤ x.1}) :
    #G.edgeFinset + l.choose 2 + (n - l - c).choose 2 ≤ n.choose 2 := by
  let H : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦
        G.Adj x y ∨
          (x ≠ y ∧ ((c ≤ x.1 ∧ x.1 < n - l ∧ c ≤ y.1 ∧ y.1 < n - l) ∨
            (n - l ≤ x.1 ∧ n - l ≤ y.1)))
      symm := ⟨fun x y h ↦ by
        rcases h with hG | ⟨hne, ⟨hx1, hx2, hy1, hy2⟩ | ⟨hx, hy⟩⟩
        · exact Or.inl hG.symm
        · exact Or.inr ⟨hne.symm, Or.inl ⟨hy1, hy2, hx1, hx2⟩⟩
        · exact Or.inr ⟨hne.symm, Or.inr ⟨hy, hx⟩⟩⟩
      loopless := ⟨fun x h ↦ by
        rcases h with hG | ⟨hne, _⟩
        · exact G.loopless.irrefl x hG
        · exact hne rfl⟩ }
  classical
  have hdeg_lt : ∀ x : Fin n, x.1 < c → H.degree x = G.degree x := by
    intro x hx
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1; ext y
    simp only [SimpleGraph.mem_neighborFinset, H]
    refine ⟨fun h ↦ h.elim id fun ⟨_, h'⟩ ↦ ?_, Or.inl⟩
    rcases h' with ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> omega
  have hdeg_V₂ : ∀ x : Fin n, c ≤ x.1 → x.1 < n - l →
      H.degree x = G.degree x + (n - l - c - 1) := by
    intro x hcx hxl
    let T := Finset.univ.filter fun y : Fin n ↦ c ≤ y.1 ∧ y.1 < n - l
    let S := T.erase x
    have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx, hxl⟩
    have hdisj : Disjoint (G.neighborFinset x) S := by
      rw [Finset.disjoint_left]
      intro y hyG hyS
      have hy := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyS)).2
      exact hV₂ ⟨hcx, hxl⟩ hy ((G.mem_neighborFinset x y).mp hyG).ne
        ((G.mem_neighborFinset x y).mp hyG)
    have hnb : H.neighborFinset x = G.neighborFinset x ∪ S := by
      ext y
      simp only [H, S, T, SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim Or.inl fun ⟨hne, h'⟩ ↦ Or.inr ⟨hne.symm, ?_⟩,
        fun h ↦ h.elim Or.inl fun ⟨hne, hyc, hyl⟩ ↦
          Or.inr ⟨hne.symm, Or.inl ⟨hcx, hxl, hyc, hyl⟩⟩⟩
      rcases h' with ⟨_, _, hyc, hyl⟩ | ⟨_, _⟩
      · exact ⟨hyc, hyl⟩
      · omega
    have hScard : #S = n - l - c - 1 := by
      rw [Finset.card_erase_of_mem hxT, card_fin_Ico hc (Nat.sub_le n l)]
    rw [← H.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
      G.card_neighborFinset_eq_degree, hScard]
  have hdeg_I : ∀ x : Fin n, n - l ≤ x.1 → H.degree x = G.degree x + (l - 1) := by
    intro x hx
    let T := Finset.univ.filter fun y : Fin n ↦ n - l ≤ y.1
    let S := T.erase x
    have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    have hdisj : Disjoint (G.neighborFinset x) S := by
      rw [Finset.disjoint_left]
      intro y hyG hyS
      have hy := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyS)).2
      exact hI hx hy ((G.mem_neighborFinset x y).mp hyG).ne
        ((G.mem_neighborFinset x y).mp hyG)
    have hnb : H.neighborFinset x = G.neighborFinset x ∪ S := by
      ext y
      simp only [H, S, T, SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim Or.inl fun ⟨hne, h'⟩ ↦ Or.inr ⟨hne.symm, ?_⟩,
        fun h ↦ h.elim Or.inl fun ⟨hne, hy⟩ ↦ Or.inr ⟨hne.symm, Or.inr ⟨hx, hy⟩⟩⟩
      rcases h' with ⟨_, _, _, _⟩ | ⟨_, hy⟩
      · omega
      · exact hy
    have hScard : #S = l - 1 := by
      rw [Finset.card_erase_of_mem hxT, card_fin_ge (Nat.sub_le n l)]
      omega
    rw [← H.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
      G.card_neighborFinset_eq_degree, hScard]
  let A₁ := Finset.univ.filter fun x : Fin n ↦ x.1 < c
  let A₂ := Finset.univ.filter fun x : Fin n ↦ c ≤ x.1 ∧ x.1 < n - l
  let A₃ := Finset.univ.filter fun x : Fin n ↦ n - l ≤ x.1
  have hd12 : Disjoint A₁ A₂ := by rw [Finset.disjoint_filter]; intro _ _ _ _; omega
  have hd123 : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Finset.disjoint_left]; intro x hx h3
    simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at hx h3
    omega
  have huniv : (A₁ ∪ A₂) ∪ A₃ = Finset.univ := by
    ext x
    simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hsumH : ∑ x : Fin n, H.degree x =
      (∑ x : Fin n, G.degree x) + (n - l - c) * (n - l - c - 1) + l * (l - 1) := by
    have hLHS : ∑ x : Fin n, H.degree x =
        (∑ x ∈ A₁, H.degree x) + (∑ x ∈ A₂, H.degree x) + (∑ x ∈ A₃, H.degree x) := by
      rw [← huniv, Finset.sum_union hd123, Finset.sum_union hd12]
    have hsumG : ∑ x : Fin n, G.degree x =
        (∑ x ∈ A₁, G.degree x) + (∑ x ∈ A₂, G.degree x) + (∑ x ∈ A₃, G.degree x) := by
      rw [← huniv, Finset.sum_union hd123, Finset.sum_union hd12]
    have h1 : ∑ x ∈ A₁, H.degree x = ∑ x ∈ A₁, G.degree x :=
      Finset.sum_congr rfl fun x hx ↦ hdeg_lt x (Finset.mem_filter.mp hx).2
    have h2 : ∑ x ∈ A₂, H.degree x =
        (∑ x ∈ A₂, G.degree x) + (n - l - c) * (n - l - c - 1) := by
      rw [Finset.sum_congr rfl fun x hx ↦
        hdeg_V₂ x (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2,
        Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        card_fin_Ico hc (Nat.sub_le n l)]
    have h3 : ∑ x ∈ A₃, H.degree x = (∑ x ∈ A₃, G.degree x) + l * (l - 1) := by
      rw [Finset.sum_congr rfl fun x hx ↦ hdeg_I x (Finset.mem_filter.mp hx).2,
        Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        card_fin_ge (Nat.sub_le n l)]
      have : n - (n - l) = l := by omega
      rw [this]
    rw [hLHS, h1, h2, h3, hsumG]
    ring
  have h2H := H.sum_degrees_eq_twice_card_edges
  have h2G := G.sum_degrees_eq_twice_card_edges
  have htop : #H.edgeFinset ≤ n.choose 2 := by
    have h := H.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_fin] at h
    exact le_trans (card_edgeFinset_congr_dec H _ _).le h
  have hsumH' : ∑ x : Fin n, H.degree x = 2 * #H.edgeFinset := by
    calc ∑ x : Fin n, H.degree x
        = ∑ x : Fin n, H.degree x := Finset.sum_congr rfl fun x _ ↦ degree_congr_dec H x _ _
      _ = 2 * #H.edgeFinset := h2H
      _ = 2 * #H.edgeFinset := congrArg (2 * ·) (card_edgeFinset_congr_dec H _ _)
  have hc1 := two_mul_choose_two_eq l
  have hc2 := two_mul_choose_two_eq (n - l - c)
  omega

/-- Edge-count upper bound `#G.edgeFinset ≤ n.choose 2 - l.choose 2 - (n - l - c).choose 2` when
`[c, n - l)` and `[n - l, n)` are independent sets in `G`. -/
theorem card_edgeFinset_le_of_indep_split {n l c : ℕ} (hl : l ≤ n) (hc : c ≤ n - l)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hV₂ : G.IsIndepSet {x : Fin n | c ≤ x.1 ∧ x.1 < n - l})
    (hI : G.IsIndepSet {x : Fin n | n - l ≤ x.1}) :
    #G.edgeFinset ≤ n.choose 2 - l.choose 2 - (n - l - c).choose 2 := by
  have := card_edgeFinset_add_choose_two_le hl hc hV₂ hI
  omega

/-- Edge-count upper bound at `c = omegaThreshold n l G` on any degree-ordered extremal graph. -/
theorem card_edgeFinset_le_of_orderedExtremal {n m l k : ℕ} (hl : l ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG_ext : G ∈ extremalGraphFamily n m l k) (hG_ord : IsOrderedConstrained n m l k G) :
    #G.edgeFinset ≤
      n.choose 2 - l.choose 2 - (n - l - omegaThreshold n l G).choose 2 :=
  card_edgeFinset_le_of_indep_split hl (omegaThreshold_le n l G)
    (isIndepSet_Ico_omegaThreshold hl hG_ext hG_ord) hG_ord.2.1

end Papers.arxiv_2510_19681
