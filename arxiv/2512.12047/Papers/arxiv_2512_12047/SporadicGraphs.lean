module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martín Matamala and Luciano
Villarroel-Sepúlveda, "Chen-Chvátal Conjecture for Graphs of Diameter 3",
arXiv:2512.12047 (v1), https://arxiv.org/abs/2512.12047v1. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2512_12047.Defs

/-!
# Isomorphism Invariance and the Sporadic Graphs $G_a, G_b, G_c, G_d$

This module establishes isomorphism invariance of graph diameter, lines, line counts,
and universal lines, proves a general geodesic-matrix verification criterion on finite
vertex sets, and formalizes the four 5-vertex sporadic graphs $G_a, G_b, G_c, G_d$ from
Figure 1 of `arXiv:2512.12047v1` together with their structural recognition lemmas.

## Main declarations

* `diam_eq_three_of_dist_bounds`: criterion for `G.diam = 3` from connectivity, an upper
  bound of 3 on pairwise distances, and a pair at distance 3.
* `iso_diam_eq_three_iff`, `iso_lineCount_eq`, `iso_hasUniversalLine_iff`: invariance of
  diameter 3, $\ell(G)$, and universal lines under `SimpleGraph.Iso` (`≃g`).
* `graphGa`, `graphGb`, `graphGc`, `graphGd`: the four 5-vertex graphs from Figure 1.
* `graphGa_props`, `graphGb_props`, `graphGc_props`, `graphGd_props`: proofs that each
  has diameter 3, 4 lines, a universal line, and $A_1(x) = \emptyset$ for every vertex $x$.
* `iso_of_five_vertices`: 5-vertex structural recognition lemma used in Section 3.

## Source correspondence

* Section 2 (`main.tex:113-146, 209`): Figure 1 (`\label{fig:fewlinesA10}`,
  `\label{fig:a}`--`\label{fig:d}`) and properties of $G_a, G_b, G_c, G_d$.

-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

/-! ### Diameter-3 criterion and isomorphism invariance -/

/-- If a connected graph `G` has all pairwise distances at most `3` and admits two
vertices at distance `3`, then `G.diam = 3`. -/
theorem diam_eq_three_of_dist_bounds {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hle : ∀ u v : V, G.dist u v ≤ 3)
    (hex : ∃ u v : V, G.dist u v = 3) : G.diam = 3 := by
  have hed_le : G.ediam ≤ 3 := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [← (hconn u v).coe_dist_eq_edist]
    exact_mod_cast hle u v
  rcases hex with ⟨u₀, v₀, h3⟩
  have hed_ge : (3 : ℕ∞) ≤ G.ediam := by
    have heq : G.edist u₀ v₀ = 3 := by
      rw [← (hconn u₀ v₀).coe_dist_eq_edist, h3]
      rfl
    rw [← heq]
    exact SimpleGraph.edist_le_ediam
  have hed : G.ediam = 3 := le_antisymm hed_le hed_ge
  rw [SimpleGraph.diam_def, ← SimpleGraph.ediam_def, hed]
  rfl

/-- In a graph of diameter 3, there exist two vertices at distance 3. -/
lemma exists_dist_eq_three_of_diam_eq_three {V : Type*}
    {G : SimpleGraph V} (hdiam : G.diam = 3) : ∃ x w : V, G.dist x w = 3 := by
  have hconn := connected_of_diam_eq_three hdiam
  have _ : Nonempty V := hconn.nonempty
  have htop := ediam_ne_top_of_diam_eq_three hdiam
  obtain ⟨x, w, hed⟩ := G.exists_edist_eq_ediam_of_ne_top htop
  refine ⟨x, w, ?_⟩
  have hcoe : (G.dist x w : ℕ∞) = G.ediam := (hconn x w).coe_dist_eq_edist.trans hed
  have hd : G.diam = G.ediam.toNat := by rw [SimpleGraph.diam_def, ← SimpleGraph.ediam_def]
  have hnat : G.dist x w = G.ediam.toNat := by
    rw [← hcoe]
    rfl
  omega

/-- Graph isomorphisms preserve `GraphBetween`. -/
lemma iso_graphBetween_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {x z y : V} :
    GraphBetween H (φ x) (φ z) (φ y) ↔ GraphBetween G x z y := by
  simp only [graphBetween_def, φ.injective.ne_iff, φ.dist_eq]

/-- Graph isomorphisms map `line G x y` onto `line H (φ x) (φ y)`. -/
lemma iso_image_line {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (x y : V) :
    (φ : V → W) '' line G x y = line H (φ x) (φ y) := by
  ext w
  obtain ⟨z, rfl⟩ := φ.surjective w
  simp only [Set.mem_image, φ.injective.eq_iff, exists_eq_right]
  simp only [line_def, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, φ.injective.eq_iff, iso_graphBetween_iff]

/-- Graph isomorphisms preserve `lineCount`. -/
theorem iso_lineCount_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : lineCount G = lineCount H := by
  have himg : ((fun s : Set V ↦ (φ : V → W) '' s) '' graphLines G) = graphLines H := by
    ext l
    constructor
    · rintro ⟨s, ⟨x, y, hne, rfl⟩, rfl⟩
      exact ⟨φ x, φ y, φ.injective.ne hne, iso_image_line φ x y⟩
    · rintro ⟨x', y', hne', rfl⟩
      obtain ⟨x, rfl⟩ := φ.surjective x'
      obtain ⟨y, rfl⟩ := φ.surjective y'
      refine ⟨line G x y, ⟨x, y, fun h ↦ hne' (congr_arg φ h), rfl⟩, ?_⟩
      exact iso_image_line φ x y
  have hinj : Function.Injective (fun s : Set V ↦ (φ : V → W) '' s) :=
    Set.image_injective.mpr φ.injective
  rw [lineCount_def, lineCount_def, ← himg]
  exact (Set.ncard_image_of_injective (graphLines G) hinj).symm

/-- Graph isomorphisms preserve `HasUniversalLine`. -/
theorem iso_hasUniversalLine_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : HasUniversalLine G ↔ HasUniversalLine H := by
  constructor
  · rintro ⟨x, y, hne, heq⟩
    refine ⟨φ x, φ y, φ.injective.ne hne, ?_⟩
    rw [← iso_image_line φ x y, ← heq]
    exact (Set.image_univ_of_surjective φ.surjective).symm
  · rintro ⟨x', y', hne', heq⟩
    obtain ⟨x, rfl⟩ := φ.surjective x'
    obtain ⟨y, rfl⟩ := φ.surjective y'
    refine ⟨x, y, fun h ↦ hne' (congr_arg φ h), ?_⟩
    apply Set.image_injective.mpr φ.injective
    rw [Set.image_univ_of_surjective φ.surjective, iso_image_line φ x y, ← heq]

/-- Graph isomorphisms preserve the property of having diameter 3. -/
theorem iso_diam_eq_three_iff {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.diam = 3 ↔ H.diam = 3 := by
  constructor
  · intro hG
    have hconnG := connected_of_diam_eq_three hG
    have _ : Nonempty W := ⟨φ hconnG.nonempty.some⟩
    have hconnH : H.Connected := by
      refine Connected.mk ?_
      intro a b
      obtain ⟨x, rfl⟩ := φ.surjective a
      obtain ⟨y, rfl⟩ := φ.surjective b
      obtain ⟨p⟩ := hconnG x y
      exact ⟨p.map φ.toHom⟩
    have hleH : ∀ a b : W, H.dist a b ≤ 3 := by
      intro a b
      obtain ⟨x, rfl⟩ := φ.surjective a
      obtain ⟨y, rfl⟩ := φ.surjective b
      rw [φ.dist_eq]
      exact dist_le_three_of_diam_eq_three hG x y
    obtain ⟨x, y, h3⟩ := exists_dist_eq_three_of_diam_eq_three hG
    exact diam_eq_three_of_dist_bounds hconnH hleH ⟨φ x, φ y, (φ.dist_eq x y).trans h3⟩
  · intro hH
    have hconnH := connected_of_diam_eq_three hH
    have _ : Nonempty V := ⟨φ.symm hconnH.nonempty.some⟩
    have hconnG : G.Connected := by
      refine Connected.mk ?_
      intro x y
      obtain ⟨p⟩ := hconnH (φ x) (φ y)
      exact ⟨(p.map φ.symm.toHom).copy (φ.symm_apply_apply x) (φ.symm_apply_apply y)⟩
    have hleG : ∀ x y : V, G.dist x y ≤ 3 := by
      intro x y
      rw [← φ.dist_eq x y]
      exact dist_le_three_of_diam_eq_three hH (φ x) (φ y)
    obtain ⟨a, b, h3⟩ := exists_dist_eq_three_of_diam_eq_three hH
    refine diam_eq_three_of_dist_bounds hconnG hleG ⟨φ.symm a, φ.symm b, ?_⟩
    rw [← φ.dist_eq (φ.symm a) (φ.symm b), φ.apply_symm_apply, φ.apply_symm_apply]
    exact h3

/-! ### Finite geodesic-matrix evaluator on `Fin n` -/

section GeodesicMatrix

private lemma exists_walk_of_geodesic {n : ℕ} {G : SimpleGraph (Fin n)}
    {d : Fin n → Fin n → ℕ}
    (hd0 : ∀ i j : Fin n, d i j = 0 ↔ i = j)
    (hstep : ∀ i j : Fin n, 0 < d i j → ∃ k : Fin n, G.Adj i k ∧ d k j + 1 = d i j) :
    ∀ (m : ℕ) (i j : Fin n), d i j = m → ∃ p : G.Walk i j, p.length = m
  | 0, i, j, hm => by
    have hij : i = j := (hd0 i j).mp hm
    subst hij
    exact ⟨Walk.nil, rfl⟩
  | m + 1, i, j, hm => by
    obtain ⟨k, hadj, hdk⟩ := hstep i j (by omega)
    obtain ⟨p, hp⟩ := exists_walk_of_geodesic hd0 hstep m k j (by omega)
    exact ⟨Walk.cons hadj p, by simp [hp]⟩

private lemma dist_matrix_lower_walk {n : ℕ} {G : SimpleGraph (Fin n)}
    {d : Fin n → Fin n → ℕ}
    (hd0 : ∀ i : Fin n, d i i = 0)
    (hlip : ∀ i j k : Fin n, G.Adj i k → d i j ≤ d k j + 1) :
    ∀ {i j : Fin n} (p : G.Walk i j), d i j ≤ p.length
  | _, _, Walk.nil => by simp [hd0]
  | i, j, @Walk.cons _ _ _ k _ hadj p => by
    have ih := dist_matrix_lower_walk hd0 hlip p
    have hl := hlip i j k hadj
    simp only [Walk.length_cons]
    omega

/-- Verifies `G.Connected` and `G.dist = d` on `Fin (n + 1)` from a geodesic distance
matrix `d`. -/
lemma connected_and_dist_eq_of_matrix {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (d : Fin (n + 1) → Fin (n + 1) → ℕ)
    (hd0 : ∀ i j : Fin (n + 1), d i j = 0 ↔ i = j)
    (hlip : ∀ i j k : Fin (n + 1), G.Adj i k → d i j ≤ d k j + 1)
    (hstep : ∀ i j : Fin (n + 1), 0 < d i j →
      ∃ k : Fin (n + 1), G.Adj i k ∧ d k j + 1 = d i j) :
    G.Connected ∧ ∀ i j : Fin (n + 1), G.dist i j = d i j := by
  have hconn : G.Connected := by
    refine Connected.mk ?_
    intro i j
    obtain ⟨p, _⟩ := exists_walk_of_geodesic hd0 hstep (d i j) i j rfl
    exact ⟨p⟩
  refine ⟨hconn, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_walk_of_geodesic hd0 hstep (d i j) i j rfl
  have hle : G.dist i j ≤ d i j := hp ▸ dist_le p
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist i j
  have hge : d i j ≤ G.dist i j := hq ▸ dist_matrix_lower_walk (fun a ↦ (hd0 a a).mpr rfl) hlip q
  omega

/-- Computable line set on `Fin 5` determined by a distance matrix `d`. -/
@[expose]
def finFiveLine (d : Fin 5 → Fin 5 → ℕ) (x y : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter fun z ↦
    (z = x ∨ z = y) ∨
    ((z ≠ y ∧ z ≠ x ∧ x ≠ y ∧ d z y = d z x + d x y) ∨
     (x ≠ y ∧ x ≠ z ∧ z ≠ y ∧ d x y = d x z + d z y) ∨
     (x ≠ z ∧ x ≠ y ∧ y ≠ z ∧ d x z = d x y + d y z))

/-- Computable family of all lines on `Fin 5` determined by a distance matrix `d`. -/
@[expose]
def finFiveLines (d : Fin 5 → Fin 5 → ℕ) : Finset (Finset (Fin 5)) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin 5 × Fin 5 ↦ p.1 ≠ p.2).image
    fun p ↦ finFiveLine d p.1 p.2

/-- Computable predicate checking that `setA1 G x` is empty on `Fin 5` via `d`. -/
@[expose]
def finFiveA1Empty (d : Fin 5 → Fin 5 → ℕ) : Prop :=
  ∀ x w : Fin 5, d x w = 3 →
    (∃ v : Fin 5, d x v = 2 ∧ finFiveLine d x w = finFiveLine d x v) →
    ∀ u : Fin 5, d w u = 2 → finFiveLine d x w ≠ finFiveLine d w u

lemma coe_finFiveLine_eq {G : SimpleGraph (Fin 5)} {d : Fin 5 → Fin 5 → ℕ}
    (hd : ∀ i j : Fin 5, G.dist i j = d i j) (x y : Fin 5) :
    (finFiveLine d x y : Set (Fin 5)) = line G x y := by
  ext z
  simp only [finFiveLine, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    line_def, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    graphBetween_def, hd]

lemma sporadic_five_summary {G : SimpleGraph (Fin 5)} {d : Fin 5 → Fin 5 → ℕ}
    (hconn : G.Connected) (hd : ∀ i j : Fin 5, G.dist i j = d i j)
    (hle3 : ∀ i j : Fin 5, d i j ≤ 3)
    (hex3 : ∃ i j : Fin 5, d i j = 3)
    (hcard4 : (finFiveLines d).card = 4)
    (huniv : Finset.univ ∈ finFiveLines d)
    (ha1 : finFiveA1Empty d) :
    G.diam = 3 ∧ lineCount G = 4 ∧ HasUniversalLine G ∧ ∀ x : Fin 5, setA1 G x = ∅ := by
  have hdiam : G.diam = 3 := by
    refine diam_eq_three_of_dist_bounds hconn (fun i j ↦ ?_) ?_
    · rw [hd i j]
      exact hle3 i j
    · rcases hex3 with ⟨i, j, hij⟩
      exact ⟨i, j, (hd i j).trans hij⟩
  have hlines_eq :
      graphLines G =
        ((fun s : Finset (Fin 5) ↦ (s : Set (Fin 5))) '' (finFiveLines d : Set _)) := by
    ext l
    simp only [graphLines_def, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, finFiveLines,
      Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, y, hne, rfl⟩
      exact ⟨finFiveLine d x y, ⟨(x, y), hne, rfl⟩, coe_finFiveLine_eq hd x y⟩
    · rintro ⟨s, ⟨⟨x, y⟩, hne, rfl⟩, rfl⟩
      exact ⟨x, y, hne, coe_finFiveLine_eq hd x y⟩
  have hlcount : lineCount G = 4 := by
    rw [lineCount_def, hlines_eq]
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    exact hcard4
  have hunivG : HasUniversalLine G := by
    rw [hasUniversalLine_def, hlines_eq]
    exact ⟨Finset.univ, huniv, Finset.coe_univ⟩
  have ha1G : ∀ x : Fin 5, setA1 G x = ∅ := by
    intro x
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw3, ⟨v, hv2, hv_eq⟩, ⟨u, hu2, hu_eq⟩⟩
    rw [mem_distSet_iff, hd] at hw3 hv2 hu2
    have hv_fin : finFiveLine d x w = finFiveLine d x v := by
      apply Finset.coe_injective
      rw [coe_finFiveLine_eq hd, coe_finFiveLine_eq hd]
      exact hv_eq.symm
    have hu_fin : finFiveLine d x w = finFiveLine d w u := by
      apply Finset.coe_injective
      rw [coe_finFiveLine_eq hd, coe_finFiveLine_eq hd]
      exact hu_eq.symm
    exact ha1 x w hw3 ⟨v, hv2, hv_fin⟩ u hu2 hu_fin
  exact ⟨hdiam, hlcount, hunivG, ha1G⟩

end GeodesicMatrix

/-! ### Definitions and properties of $G_a, G_b, G_c, G_d$ -/

/-- Decidable adjacency matrix for $G_a$ on `Fin 5` (4-cycle `0-1-3-2-0` with pendant
edge `3-4`). -/
@[expose]
def adjGaBool : Fin 5 → Fin 5 → Bool
  | 0, 1 => true | 1, 0 => true
  | 0, 2 => true | 2, 0 => true
  | 1, 3 => true | 3, 1 => true
  | 2, 3 => true | 3, 2 => true
  | 3, 4 => true | 4, 3 => true
  | _, _ => false

/-- The 5-vertex sporadic graph $G_a$ from Figure 1(a). -/
@[expose]
def graphGa : SimpleGraph (Fin 5) where
  Adj i j := adjGaBool i j = true
  symm := ⟨fun i j h ↦ by
    revert i j h
    decide⟩
  loopless := ⟨fun i h ↦ by
    revert i h
    decide⟩

/-- Decidable adjacency matrix for $G_b$ on `Fin 5` (diamond on `{0, 1, 2, 3}` with
chord `1-2` and pendant edge `3-4`). -/
@[expose]
def adjGbBool : Fin 5 → Fin 5 → Bool
  | 0, 1 => true | 1, 0 => true
  | 0, 2 => true | 2, 0 => true
  | 1, 2 => true | 2, 1 => true
  | 1, 3 => true | 3, 1 => true
  | 2, 3 => true | 3, 2 => true
  | 3, 4 => true | 4, 3 => true
  | _, _ => false

/-- The 5-vertex sporadic graph $G_b$ from Figure 1(b). -/
@[expose]
def graphGb : SimpleGraph (Fin 5) where
  Adj i j := adjGbBool i j = true
  symm := ⟨fun i j h ↦ by
    revert i j h
    decide⟩
  loopless := ⟨fun i h ↦ by
    revert i h
    decide⟩

/-- Decidable adjacency matrix for $G_c$ on `Fin 5` (triangle `{0, 1, 2}` with path
`1-3-4` attached at `1`). -/
@[expose]
def adjGcBool : Fin 5 → Fin 5 → Bool
  | 0, 1 => true | 1, 0 => true
  | 0, 2 => true | 2, 0 => true
  | 1, 2 => true | 2, 1 => true
  | 1, 3 => true | 3, 1 => true
  | 3, 4 => true | 4, 3 => true
  | _, _ => false

/-- The 5-vertex sporadic graph $G_c$ from Figure 1(c). -/
@[expose]
def graphGc : SimpleGraph (Fin 5) where
  Adj i j := adjGcBool i j = true
  symm := ⟨fun i j h ↦ by
    revert i j h
    decide⟩
  loopless := ⟨fun i h ↦ by
    revert i h
    decide⟩

/-- Decidable adjacency matrix for $G_d$ on `Fin 5` (tree with edges
`{0,1}, {1,2}, {1,3}, {2,4}`). -/
@[expose]
def adjGdBool : Fin 5 → Fin 5 → Bool
  | 0, 1 => true | 1, 0 => true
  | 1, 2 => true | 2, 1 => true
  | 1, 3 => true | 3, 1 => true
  | 2, 4 => true | 4, 2 => true
  | _, _ => false

/-- The 5-vertex sporadic graph $G_d$ from Figure 1(d). -/
@[expose]
def graphGd : SimpleGraph (Fin 5) where
  Adj i j := adjGdBool i j = true
  symm := ⟨fun i j h ↦ by
    revert i j h
    decide⟩
  loopless := ⟨fun i h ↦ by
    revert i h
    decide⟩

@[simp]
lemma graphGa_adj (i j : Fin 5) :
    graphGa.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 3)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 3)) ∨ (i = 3 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨
      (i = 4 ∧ j = 3) := by
  change adjGaBool i j = true ↔ _
  revert i j
  decide

@[simp]
lemma graphGb_adj (i j : Fin 5) :
    graphGb.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2 ∨ j = 3)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨
      (i = 4 ∧ j = 3) := by
  change adjGbBool i j = true ↔ _
  revert i j
  decide

@[simp]
lemma graphGc_adj (i j : Fin 5) :
    graphGc.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2 ∨ j = 3)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (i = 3 ∧ (j = 1 ∨ j = 4)) ∨
      (i = 4 ∧ j = 3) := by
  change adjGcBool i j = true ↔ _
  revert i j
  decide

@[simp]
lemma graphGd_adj (i j : Fin 5) :
    graphGd.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ (j = 0 ∨ j = 2 ∨ j = 3)) ∨
      (i = 2 ∧ (j = 1 ∨ j = 4)) ∨ (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 2) := by
  change adjGdBool i j = true ↔ _
  revert i j
  decide

private def distMatrixGa : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 1 | 1, 4 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 1
  | 4, 0 => 3 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0

private def distMatrixGb : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 2
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 1
  | 4, 0 => 3 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0

private def distMatrixGc : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 2
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 3
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 1
  | 4, 0 => 3 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 1 | 4, 4 => 0

private def distMatrixGd : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 2 | 0, 4 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 1
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 3
  | 4, 0 => 3 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 3 | 4, 4 => 0

/-- Diameter, line count, universal line, and $A_1 = \emptyset$ for $G_a$. -/
theorem graphGa_props :
    graphGa.diam = 3 ∧ lineCount graphGa = 4 ∧ HasUniversalLine graphGa ∧
      ∀ x : Fin 5, setA1 graphGa x = ∅ := by
  have hm := connected_and_dist_eq_of_matrix (G := graphGa) distMatrixGa
    (by decide)
    (by
      change ∀ i j k : Fin 5, adjGaBool i k = true → distMatrixGa i j ≤ distMatrixGa k j + 1
      decide)
    (by
      change ∀ i j : Fin 5, 0 < distMatrixGa i j →
        ∃ k : Fin 5, adjGaBool i k = true ∧ distMatrixGa k j + 1 = distMatrixGa i j
      decide)
  refine sporadic_five_summary hm.1 hm.2 (by decide) ⟨0, 4, rfl⟩
    (by decide) (by decide) ?_
  unfold finFiveA1Empty
  decide

/-- Diameter, line count, universal line, and $A_1 = \emptyset$ for $G_b$. -/
theorem graphGb_props :
    graphGb.diam = 3 ∧ lineCount graphGb = 4 ∧ HasUniversalLine graphGb ∧
      ∀ x : Fin 5, setA1 graphGb x = ∅ := by
  have hm := connected_and_dist_eq_of_matrix (G := graphGb) distMatrixGb
    (by decide)
    (by
      change ∀ i j k : Fin 5, adjGbBool i k = true → distMatrixGb i j ≤ distMatrixGb k j + 1
      decide)
    (by
      change ∀ i j : Fin 5, 0 < distMatrixGb i j →
        ∃ k : Fin 5, adjGbBool i k = true ∧ distMatrixGb k j + 1 = distMatrixGb i j
      decide)
  refine sporadic_five_summary hm.1 hm.2 (by decide) ⟨0, 4, rfl⟩
    (by decide) (by decide) ?_
  unfold finFiveA1Empty
  decide

/-- Diameter, line count, universal line, and $A_1 = \emptyset$ for $G_c$. -/
theorem graphGc_props :
    graphGc.diam = 3 ∧ lineCount graphGc = 4 ∧ HasUniversalLine graphGc ∧
      ∀ x : Fin 5, setA1 graphGc x = ∅ := by
  have hm := connected_and_dist_eq_of_matrix (G := graphGc) distMatrixGc
    (by decide)
    (by
      change ∀ i j k : Fin 5, adjGcBool i k = true → distMatrixGc i j ≤ distMatrixGc k j + 1
      decide)
    (by
      change ∀ i j : Fin 5, 0 < distMatrixGc i j →
        ∃ k : Fin 5, adjGcBool i k = true ∧ distMatrixGc k j + 1 = distMatrixGc i j
      decide)
  refine sporadic_five_summary hm.1 hm.2 (by decide) ⟨0, 4, rfl⟩
    (by decide) (by decide) ?_
  unfold finFiveA1Empty
  decide

/-- Diameter, line count, universal line, and $A_1 = \emptyset$ for $G_d$. -/
theorem graphGd_props :
    graphGd.diam = 3 ∧ lineCount graphGd = 4 ∧ HasUniversalLine graphGd ∧
      ∀ x : Fin 5, setA1 graphGd x = ∅ := by
  have hm := connected_and_dist_eq_of_matrix (G := graphGd) distMatrixGd
    (by decide)
    (by
      change ∀ i j k : Fin 5, adjGdBool i k = true → distMatrixGd i j ≤ distMatrixGd k j + 1
      decide)
    (by
      change ∀ i j : Fin 5, 0 < distMatrixGd i j →
        ∃ k : Fin 5, adjGdBool i k = true ∧ distMatrixGd k j + 1 = distMatrixGd i j
      decide)
  refine sporadic_five_summary hm.1 hm.2 (by decide) ⟨0, 4, rfl⟩
    (by decide) (by decide) ?_
  unfold finFiveA1Empty
  decide

/-! ### Five-vertex recognition lemmas for $G_a, G_b, G_c, G_d$ -/

/-- Builds an equivalence `Fin 5 ≃ V` from five pairwise distinct vertices covering `V`. -/
@[expose]
noncomputable def equivOfFiveVertices {V : Type*} (v : Fin 5 → V)
    (hinj : Function.Injective v)
    (hsurj : ∀ z : V, ∃ i : Fin 5, v i = z) : Fin 5 ≃ V :=
  Equiv.ofBijective v ⟨hinj, hsurj⟩

/-- General 5-vertex graph isomorphism builder from an explicit `Fin 5 → V` labeling. -/
lemma iso_of_five_vertices {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Fin 5)}
    (v : Fin 5 → V) (hinj : Function.Injective v)
    (hsurj : ∀ z : V, ∃ i : Fin 5, v i = z)
    (hadj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ H.Adj i j) :
    Nonempty (G ≃g H) := by
  let e : V ≃ Fin 5 := (equivOfFiveVertices v hinj hsurj).symm
  refine ⟨{
    toEquiv := e
    map_rel_iff' := ?_
  }⟩
  intro a b
  obtain ⟨i, rfl⟩ := hsurj a
  obtain ⟨j, rfl⟩ := hsurj b
  have hi : e (v i) = i := (equivOfFiveVertices v hinj hsurj).symm_apply_apply i
  have hj : e (v j) = j := (equivOfFiveVertices v hinj hsurj).symm_apply_apply j
  rw [hi, hj]
  exact (hadj i j).symm

end

end Papers.arxiv_2512_12047
