module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Maezawa, Akira Saito, "Preorder
   induced by rainbow forbidden subgraphs", arXiv:2502.00667, https://arxiv.org/abs/2502.00667,
   DOI: https://doi.org/10.1016/j.disc.2025.114817. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_00667/README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Canonical Pattern Graphs for the Rainbow-Forbidden Preorder

Defines and connects the finite pattern graphs studied in `arXiv:2502.00667`:
- `starPlusEdge k` ($K_{1,k} + e$) and `Z1Graph` ($Z_1 = K_{1,3} + e$, reusing
  `SimpleGraph.starPlusEdgeGraph` and bridging to `SimpleGraph.pawGraph`);
- `barbellGraph` (the $6$-vertex barbell $B$, reusing `SimpleGraph.doubleStar 2 2`);
- `subdividedStar k` ($K_{1,k}^+$, obtained from $K_{1,k}$ by subdividing one edge);
- `spiderGraph a b c` ($S_{a,b,c}$, the $3$-legged spider with legs of length $a, b, c$),
together with structural properties (degrees, tree/edge counts, isomorphisms) and copy
constructors/extractors for building and analyzing subgraph embeddings.

## Source correspondence

Corresponds to pattern graph definitions in `arXiv:2502.00667`
(`rainbow_forbidden_for_arXiv.tex`, Sections 1, 4.1, 4.2, and 5): `star_plus.png`,
`barbell_figure`, `Z1figure`, `spiders_figure`, and $K_{1,k}+e$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

/-! ### 1. Star-Plus-Edge (`K_{1,k} + e`), `Z_1`, and Barbell `B` -/

/-- The graph $K_{1,k} + e$ obtained from the star $K_{1,k}$ by adding one edge between two
leaves, realized via `SimpleGraph.starPlusEdgeGraph (k + 1)`. -/
abbrev starPlusEdge (k : ℕ) : SimpleGraph (Fin (k + 1)) :=
  SimpleGraph.starPlusEdgeGraph (k + 1)

/-- The graph $Z_1$ (a triangle with one pendant edge, `K_{1,3} + e`), realized via
`SimpleGraph.starPlusEdgeGraph 4`. -/
abbrev Z1Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.starPlusEdgeGraph 4

/-- The barbell graph $B$, the unique $6$-vertex tree with degree sequence `(3, 3, 1, 1, 1, 1)`,
realized via `SimpleGraph.doubleStar 2 2`. -/
abbrev barbellGraph : SimpleGraph (Option (Fin 2) ⊕ Option (Fin 2)) :=
  SimpleGraph.doubleStar 2 2

/-- `Z1Graph` is isomorphic to `SimpleGraph.pawGraph`. -/
theorem Z1Graph_iso_pawGraph : Nonempty (Z1Graph ≃g SimpleGraph.pawGraph) := by
  let f : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 0, 1, 3]
      invFun := ![1, 2, 0, 3]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine ⟨⟨f, ?_⟩⟩
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- `starPlusEdge 2` is isomorphic to `cycleGraph 3`. -/
theorem starPlusEdge_two_iso_cycleGraph_three : Nonempty (starPlusEdge 2 ≃g cycleGraph 3) := by
  refine ⟨⟨Equiv.refl _, ?_⟩⟩
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- `barbellGraph` is a tree. -/
theorem isTree_barbellGraph : barbellGraph.IsTree :=
  isTree_doubleStar 2 2

/-- `barbellGraph` has `5` edges. -/
theorem card_edgeFinset_barbellGraph : barbellGraph.edgeFinset.card = 5 := by
  have h := isTree_barbellGraph.card_edgeFinset
  have hcard : Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) = 6 := by decide
  rw [hcard] at h
  omega

/-- Construct a copy of `Z1Graph` in `G` from four distinct vertices `c, a, b, d` with `c`
adjacent to `a, b, d` and `a` adjacent to `b`. -/
def copyZ1Graph {V : Type*} {G : SimpleGraph V} {c a b d : V}
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (eca : G.Adj c a) (ecb : G.Adj c b) (ecd : G.Adj c d) (eab : G.Adj a b) :
    Copy Z1Graph G where
  toHom :=
    { toFun := ![c, a, b, d]
      map_rel' := by
        intro i j hadj
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hadj (by decide) | exact eca | exact ecb | exact ecd |
            exact eab | exact eca.symm | exact ecb.symm | exact ecd.symm | exact eab.symm }
  injective' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

@[simp]
lemma copyZ1Graph_zero {V : Type*} {G : SimpleGraph V} {c a b d : V}
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (eca : G.Adj c a) (ecb : G.Adj c b) (ecd : G.Adj c d) (eab : G.Adj a b) :
    copyZ1Graph hca hcb hcd hab had hbd eca ecb ecd eab 0 = c := by rfl

@[simp]
lemma copyZ1Graph_one {V : Type*} {G : SimpleGraph V} {c a b d : V}
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (eca : G.Adj c a) (ecb : G.Adj c b) (ecd : G.Adj c d) (eab : G.Adj a b) :
    copyZ1Graph hca hcb hcd hab had hbd eca ecb ecd eab 1 = a := by rfl

@[simp]
lemma copyZ1Graph_two {V : Type*} {G : SimpleGraph V} {c a b d : V}
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (eca : G.Adj c a) (ecb : G.Adj c b) (ecd : G.Adj c d) (eab : G.Adj a b) :
    copyZ1Graph hca hcb hcd hab had hbd eca ecb ecd eab 2 = b := by rfl

@[simp]
lemma copyZ1Graph_three {V : Type*} {G : SimpleGraph V} {c a b d : V}
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (eca : G.Adj c a) (ecb : G.Adj c b) (ecd : G.Adj c d) (eab : G.Adj a b) :
    copyZ1Graph hca hcb hcd hab had hbd eca ecb ecd eab 3 = d := by rfl

/-- Construct a copy of `barbellGraph` in `G` from two adjacent vertices `u, v` and two additional
distinct neighbors `a₀, a₁` of `u` and `b₀, b₁` of `v` (all six pairwise distinct). -/
def copyBarbellGraph {V : Type*} {G : SimpleGraph V} {u v a₀ a₁ b₀ b₁ : V}
    (huv : u ≠ v) (hua₀ : u ≠ a₀) (hua₁ : u ≠ a₁) (hub₀ : u ≠ b₀) (hub₁ : u ≠ b₁)
    (hva₀ : v ≠ a₀) (hva₁ : v ≠ a₁) (hvb₀ : v ≠ b₀) (hvb₁ : v ≠ b₁)
    (ha₀₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀) (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀) (ha₁b₁ : a₁ ≠ b₁)
    (hb₀₁ : b₀ ≠ b₁)
    (euv : G.Adj u v) (eua₀ : G.Adj u a₀) (eua₁ : G.Adj u a₁)
    (evb₀ : G.Adj v b₀) (evb₁ : G.Adj v b₁) :
    Copy barbellGraph G where
  toHom :=
    { toFun
        | .inl none => u
        | .inl (some ⟨0, _⟩) => a₀
        | .inl (some ⟨1, _⟩) => a₁
        | .inr none => v
        | .inr (some ⟨0, _⟩) => b₀
        | .inr (some ⟨1, _⟩) => b₁
      map_rel' := by
        intro x y hxy
        rcases x with (⟨⟩ | ⟨⟨i, hi⟩⟩) | (⟨⟩ | ⟨⟨i, hi⟩⟩) <;>
          rcases y with (⟨⟩ | ⟨⟨j, hj⟩⟩) | (⟨⟩ | ⟨⟨j, hj⟩⟩) <;>
          (try (obtain rfl | rfl : i = 0 ∨ i = 1 := by omega)) <;>
          (try (obtain rfl | rfl : j = 0 ∨ j = 1 := by omega)) <;>
          simp only [barbellGraph, doubleStar_adj_inl_inl, doubleStar_adj_inr_inr,
            doubleStar_adj_inl_inr, doubleStar_adj_inr_inl, ne_eq, reduceCtorEq,
            not_false_eq_true, and_true, and_self, or_self, and_false, or_false,
            not_true_eq_false] at hxy <;>
          first | exact euv | exact euv.symm | exact eua₀ |
            exact eua₀.symm | exact eua₁ | exact eua₁.symm | exact evb₀ | exact evb₀.symm |
            exact evb₁ | exact evb₁.symm }
  injective' := by
    intro x y hxy
    rcases x with (⟨⟩ | ⟨⟨i, hi⟩⟩) | (⟨⟩ | ⟨⟨i, hi⟩⟩) <;>
      rcases y with (⟨⟩ | ⟨⟨j, hj⟩⟩) | (⟨⟩ | ⟨⟨j, hj⟩⟩) <;>
      (try (obtain rfl | rfl : i = 0 ∨ i = 1 := by omega)) <;>
      (try (obtain rfl | rfl : j = 0 ∨ j = 1 := by omega)) <;>
      simp_all [Ne.symm]

@[simp]
lemma copyBarbellGraph_inl_none {V : Type*} {G : SimpleGraph V} {u v a₀ a₁ b₀ b₁ : V}
    (huv : u ≠ v) (hua₀ : u ≠ a₀) (hua₁ : u ≠ a₁) (hub₀ : u ≠ b₀) (hub₁ : u ≠ b₁)
    (hva₀ : v ≠ a₀) (hva₁ : v ≠ a₁) (hvb₀ : v ≠ b₀) (hvb₁ : v ≠ b₁)
    (ha₀₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀) (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀) (ha₁b₁ : a₁ ≠ b₁)
    (hb₀₁ : b₀ ≠ b₁)
    (euv : G.Adj u v) (eua₀ : G.Adj u a₀) (eua₁ : G.Adj u a₁)
    (evb₀ : G.Adj v b₀) (evb₁ : G.Adj v b₁) :
    copyBarbellGraph huv hua₀ hua₁ hub₀ hub₁ hva₀ hva₁ hvb₀ hvb₁
      ha₀₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀₁ euv eua₀ eua₁ evb₀ evb₁ (.inl none) = u := by rfl

@[simp]
lemma copyBarbellGraph_inl_zero {V : Type*} {G : SimpleGraph V} {u v a₀ a₁ b₀ b₁ : V}
    (huv : u ≠ v) (hua₀ : u ≠ a₀) (hua₁ : u ≠ a₁) (hub₀ : u ≠ b₀) (hub₁ : u ≠ b₁)
    (hva₀ : v ≠ a₀) (hva₁ : v ≠ a₁) (hvb₀ : v ≠ b₀) (hvb₁ : v ≠ b₁)
    (ha₀₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀) (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀) (ha₁b₁ : a₁ ≠ b₁)
    (hb₀₁ : b₀ ≠ b₁)
    (euv : G.Adj u v) (eua₀ : G.Adj u a₀) (eua₁ : G.Adj u a₁)
    (evb₀ : G.Adj v b₀) (evb₁ : G.Adj v b₁) :
    copyBarbellGraph huv hua₀ hua₁ hub₀ hub₁ hva₀ hva₁ hvb₀ hvb₁
      ha₀₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀₁ euv eua₀ eua₁ evb₀ evb₁ (.inl (some 0)) = a₀ := by rfl

@[simp]
lemma copyBarbellGraph_inl_one {V : Type*} {G : SimpleGraph V} {u v a₀ a₁ b₀ b₁ : V}
    (huv : u ≠ v) (hua₀ : u ≠ a₀) (hua₁ : u ≠ a₁) (hub₀ : u ≠ b₀) (hub₁ : u ≠ b₁)
    (hva₀ : v ≠ a₀) (hva₁ : v ≠ a₁) (hvb₀ : v ≠ b₀) (hvb₁ : v ≠ b₁)
    (ha₀₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀) (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀) (ha₁b₁ : a₁ ≠ b₁)
    (hb₀₁ : b₀ ≠ b₁)
    (euv : G.Adj u v) (eua₀ : G.Adj u a₀) (eua₁ : G.Adj u a₁)
    (evb₀ : G.Adj v b₀) (evb₁ : G.Adj v b₁) :
    copyBarbellGraph huv hua₀ hua₁ hub₀ hub₁ hva₀ hva₁ hvb₀ hvb₁
      ha₀₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀₁ euv eua₀ eua₁ evb₀ evb₁ (.inl (some 1)) = a₁ := by rfl

@[simp]
lemma copyBarbellGraph_inr_none {V : Type*} {G : SimpleGraph V} {u v a₀ a₁ b₀ b₁ : V}
    (huv : u ≠ v) (hua₀ : u ≠ a₀) (hua₁ : u ≠ a₁) (hub₀ : u ≠ b₀) (hub₁ : u ≠ b₁)
    (hva₀ : v ≠ a₀) (hva₁ : v ≠ a₁) (hvb₀ : v ≠ b₀) (hvb₁ : v ≠ b₁)
    (ha₀₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀) (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀) (ha₁b₁ : a₁ ≠ b₁)
    (hb₀₁ : b₀ ≠ b₁)
    (euv : G.Adj u v) (eua₀ : G.Adj u a₀) (eua₁ : G.Adj u a₁)
    (evb₀ : G.Adj v b₀) (evb₁ : G.Adj v b₁) :
    copyBarbellGraph huv hua₀ hua₁ hub₀ hub₁ hva₀ hva₁ hvb₀ hvb₁
      ha₀₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀₁ euv eua₀ eua₁ evb₀ evb₁ (.inr none) = v := by rfl

@[simp]
lemma copyBarbellGraph_inr_zero {V : Type*} {G : SimpleGraph V} {u v a₀ a₁ b₀ b₁ : V}
    (huv : u ≠ v) (hua₀ : u ≠ a₀) (hua₁ : u ≠ a₁) (hub₀ : u ≠ b₀) (hub₁ : u ≠ b₁)
    (hva₀ : v ≠ a₀) (hva₁ : v ≠ a₁) (hvb₀ : v ≠ b₀) (hvb₁ : v ≠ b₁)
    (ha₀₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀) (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀) (ha₁b₁ : a₁ ≠ b₁)
    (hb₀₁ : b₀ ≠ b₁)
    (euv : G.Adj u v) (eua₀ : G.Adj u a₀) (eua₁ : G.Adj u a₁)
    (evb₀ : G.Adj v b₀) (evb₁ : G.Adj v b₁) :
    copyBarbellGraph huv hua₀ hua₁ hub₀ hub₁ hva₀ hva₁ hvb₀ hvb₁
      ha₀₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀₁ euv eua₀ eua₁ evb₀ evb₁ (.inr (some 0)) = b₀ := by rfl

@[simp]
lemma copyBarbellGraph_inr_one {V : Type*} {G : SimpleGraph V} {u v a₀ a₁ b₀ b₁ : V}
    (huv : u ≠ v) (hua₀ : u ≠ a₀) (hua₁ : u ≠ a₁) (hub₀ : u ≠ b₀) (hub₁ : u ≠ b₁)
    (hva₀ : v ≠ a₀) (hva₁ : v ≠ a₁) (hvb₀ : v ≠ b₀) (hvb₁ : v ≠ b₁)
    (ha₀₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀) (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀) (ha₁b₁ : a₁ ≠ b₁)
    (hb₀₁ : b₀ ≠ b₁)
    (euv : G.Adj u v) (eua₀ : G.Adj u a₀) (eua₁ : G.Adj u a₁)
    (evb₀ : G.Adj v b₀) (evb₁ : G.Adj v b₁) :
    copyBarbellGraph huv hua₀ hua₁ hub₀ hub₁ hva₀ hva₁ hvb₀ hvb₁
      ha₀₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀₁ euv eua₀ eua₁ evb₀ evb₁ (.inr (some 1)) = b₁ := by rfl

/-- Extract the two adjacent degree-`3` centers of a copy of `barbellGraph` in `G`. -/
theorem copy_barbellGraph_centers_adj {V : Type*} {G : SimpleGraph V}
    (f : Copy barbellGraph G) :
    G.Adj (f (.inl none)) (f (.inr none)) :=
  f.toHom.map_adj (by simp [barbellGraph])

/-! ### 2. Subdivided Stars `K_{1,k}^+` -/

/-- The graph $K_{1,k}^+$ obtained from the star $K_{1,k}$ by subdividing one edge once, realized
via `SimpleGraph.spiderGraph (fun i : Fin k ↦ if i.val = 0 then 2 else 1)`. -/
abbrev subdividedStar (k : ℕ) :
    SimpleGraph (Option (Σ i : Fin k, Fin (if i.val = 0 then 2 else 1))) :=
  SimpleGraph.spiderGraph (fun i : Fin k ↦ if i.val = 0 then 2 else 1)

/-- For `1 ≤ k`, `subdividedStar k` has `k + 2` vertices. -/
theorem card_verts_subdividedStar {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Option (Σ i : Fin k, Fin (if i.val = 0 then 2 else 1))) = k + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Fintype.card_option, Fintype.card_sigma, Fin.sum_univ_succ]
  simp [Nat.add_eq_zero_iff]
  omega

/-- `subdividedStar k` is a tree. -/
theorem isTree_subdividedStar (k : ℕ) : (subdividedStar k).IsTree :=
  isTree_spiderGraph _

/-- `subdividedStar k` is connected. -/
theorem connected_subdividedStar (k : ℕ) : (subdividedStar k).Connected :=
  (isTree_subdividedStar k).connected

/-- For `1 ≤ k`, the edge count of `subdividedStar k` is `k + 1`. -/
theorem card_edgeFinset_subdividedStar {k : ℕ} (hk : 1 ≤ k) :
    (subdividedStar k).edgeFinset.card = k + 1 := by
  have h := (isTree_subdividedStar k).card_edgeFinset
  rw [card_verts_subdividedStar hk] at h
  omega

/-- `subdividedStar 1` is isomorphic to `pathGraph 3`. -/
theorem subdividedStar_one_iso_pathGraph_three :
    Nonempty (subdividedStar 1 ≃g pathGraph 3) := by
  let V := Option (Σ i : Fin 1, Fin (if i.val = 0 then 2 else 1))
  let f : Fin 3 ≃ V :=
    { toFun
        | 0 => none
        | 1 => some ⟨0, ⟨0, by decide⟩⟩
        | 2 => some ⟨0, ⟨1, by decide⟩⟩
      invFun
        | none => 0
        | some ⟨_, ⟨0, _⟩⟩ => 1
        | some ⟨_, ⟨_ + 1, _⟩⟩ => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro (⟨⟩ | ⟨i, ⟨j, hj⟩⟩)
        · rfl
        · fin_cases i
          obtain rfl | rfl : j = 0 ∨ j = 1 := by dsimp at hj; omega
          · rfl
          · rfl }
  refine ⟨Iso.symm ⟨f, ?_⟩⟩
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- `subdividedStar 2` is isomorphic to `pathGraph 4`. -/
theorem subdividedStar_two_iso_pathGraph_four :
    Nonempty (subdividedStar 2 ≃g pathGraph 4) := by
  let V := Option (Σ i : Fin 2, Fin (if i.val = 0 then 2 else 1))
  let f : Fin 4 ≃ V :=
    { toFun
        | 0 => some ⟨1, ⟨0, by decide⟩⟩
        | 1 => none
        | 2 => some ⟨0, ⟨0, by decide⟩⟩
        | 3 => some ⟨0, ⟨1, by decide⟩⟩
      invFun
        | none => 1
        | some ⟨0, ⟨0, _⟩⟩ => 2
        | some ⟨0, ⟨_ + 1, _⟩⟩ => 3
        | some ⟨1, _⟩ => 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro (⟨⟩ | ⟨i, ⟨j, hj⟩⟩)
        · rfl
        · fin_cases i
          · obtain rfl | rfl : j = 0 ∨ j = 1 := by dsimp at hj; omega
            · rfl
            · rfl
          · obtain rfl : j = 0 := by dsimp at hj; omega
            rfl }
  refine ⟨Iso.symm ⟨f, ?_⟩⟩
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- For `1 ≤ k`, the star `starGraph (0 : Fin (k + 1))` embeds in `subdividedStar k`. -/
theorem starGraph_isContained_subdividedStar {k : ℕ} (hk : 1 ≤ k) :
    starGraph (0 : Fin (k + 1)) ⊑ subdividedStar k := by
  let V := Option (Σ i : Fin k, Fin (if i.val = 0 then 2 else 1))
  let g : Fin (k + 1) → V := fun x ↦
    if hx : x.val = 0 then none
    else some ⟨⟨x.val - 1, by omega⟩, ⟨0, by split_ifs <;> omega⟩⟩
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
    · exact Fin.ext (hx.trans hy.symm)
    · simp only [g, hx, hy, ↓reduceDIte, reduceCtorEq] at hxy
    · simp only [g, hx, hy, ↓reduceDIte, reduceCtorEq] at hxy
    · simp only [g, hx, ↓reduceDIte, hy] at hxy
      have h1 := congrArg (fun z : Σ i : Fin k, Fin (if i.val = 0 then 2 else 1) ↦ z.1.val)
        (Option.some.inj hxy)
      dsimp at h1
      exact Fin.ext (by omega)
  refine ⟨⟨⟨g, fun {u v} huv ↦ ?_⟩, hg_inj⟩⟩
  rcases starGraph_adj.mp huv with ⟨hne, rfl | rfl⟩
  · have hv0 : v.val ≠ 0 := fun h ↦ hne (Fin.ext h.symm)
    simp only [g, Fin.val_zero, ↓reduceDIte, hv0, spiderGraph_adj_none_some]
  · have hu0 : u.val ≠ 0 := fun h ↦ hne (Fin.ext h)
    simp only [g, Fin.val_zero, ↓reduceDIte, hu0, spiderGraph_adj_some_none]

/-- Construct a copy of `subdividedStar k` in `G` from a center `r`, `k` distinct neighbors
`u : Fin k → V` of `r`, and a vertex `w` outside `{r} ∪ range u` adjacent to `u ⟨0, hk⟩`. -/
def copySubdividedStar {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    {r w : V} {u : Fin k → V} (hu_inj : Function.Injective u) (hur : ∀ i, u i ≠ r)
    (hwr : w ≠ r) (hwu : ∀ i, w ≠ u i)
    (her : ∀ i, G.Adj r (u i)) (hew : G.Adj (u ⟨0, hk⟩) w) :
    Copy (subdividedStar k) G where
  toHom :=
    { toFun
        | none => r
        | some ⟨i, ⟨0, _⟩⟩ => u i
        | some ⟨_, ⟨_ + 1, _⟩⟩ => w
      map_rel' := by
        rintro (⟨⟩ | ⟨i₁, ⟨j₁, hj₁⟩⟩) (⟨⟩ | ⟨i₂, ⟨j₂, hj₂⟩⟩) hxy
        · exact absurd hxy ((subdividedStar k).loopless.irrefl none)
        · rcases j₂ with _ | j₂
          · exact her i₂
          · simp only [spiderGraph_adj_none_some] at hxy
            omega
        · rcases j₁ with _ | j₁
          · exact (her i₁).symm
          · simp only [spiderGraph_adj_some_none] at hxy
            omega
        · simp only [spiderGraph_adj_some_some] at hxy
          rcases hxy with ⟨hi, hj⟩
          rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂
          · omega
          · obtain rfl : j₂ = 0 := by omega
            have hi2_0 : i₂.val = 0 := by
              by_contra hne
              simp [hne] at hj₂
            have hi1_eq : i₁ = ⟨0, hk⟩ := Fin.ext (by rw [hi, hi2_0])
            change G.Adj (u i₁) w
            rw [hi1_eq]
            exact hew
          · obtain rfl : j₁ = 0 := by omega
            have hi1_0 : i₁.val = 0 := by
              by_contra hne
              simp [hne] at hj₁
            have hi2_eq : i₂ = ⟨0, hk⟩ := Fin.ext (by rw [← hi, hi1_0])
            change G.Adj w (u i₂)
            rw [hi2_eq]
            exact hew.symm
          · have hi1_0 : i₁.val = 0 := by by_contra hne; simp [hne] at hj₁
            have hi2_0 : i₂.val = 0 := by by_contra hne; simp [hne] at hj₂
            simp [hi1_0] at hj₁
            simp [hi2_0] at hj₂
            omega }
  injective' := by
    rintro (⟨⟩ | ⟨i₁, ⟨j₁, hj₁⟩⟩) (⟨⟩ | ⟨i₂, ⟨j₂, hj₂⟩⟩) hxy
    · rfl
    · rcases j₂ with _ | j₂
      · exact absurd hxy.symm (hur i₂)
      · exact absurd hxy.symm hwr
    · rcases j₁ with _ | j₁
      · exact absurd hxy (hur i₁)
      · exact absurd hxy hwr
    · rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂
      · change u i₁ = u i₂ at hxy
        have heq := hu_inj hxy
        subst heq
        rfl
      · change u i₁ = w at hxy
        exact absurd hxy.symm (hwu i₁)
      · change w = u i₂ at hxy
        exact absurd hxy (hwu i₂)
      · have hi1_0 : i₁.val = 0 := by by_contra hne; simp [hne] at hj₁
        have hi2_0 : i₂.val = 0 := by by_contra hne; simp [hne] at hj₂
        simp [hi1_0] at hj₁
        simp [hi2_0] at hj₂
        obtain rfl : i₁ = i₂ := Fin.ext (hi1_0.trans hi2_0.symm)
        obtain rfl : j₁ = 0 := by omega
        obtain rfl : j₂ = 0 := by omega
        rfl

@[simp]
lemma copySubdividedStar_none {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    {r w : V} {u : Fin k → V} (hu_inj : Function.Injective u) (hur : ∀ i, u i ≠ r)
    (hwr : w ≠ r) (hwu : ∀ i, w ≠ u i)
    (her : ∀ i, G.Adj r (u i)) (hew : G.Adj (u ⟨0, hk⟩) w) :
    copySubdividedStar hk hu_inj hur hwr hwu her hew none = r := by rfl

lemma copySubdividedStar_leaf {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    {r w : V} {u : Fin k → V} (hu_inj : Function.Injective u) (hur : ∀ i, u i ≠ r)
    (hwr : w ≠ r) (hwu : ∀ i, w ≠ u i)
    (her : ∀ i, G.Adj r (u i)) (hew : G.Adj (u ⟨0, hk⟩) w) (i : Fin k) :
    copySubdividedStar hk hu_inj hur hwr hwu her hew
      (some ⟨i, ⟨0, by split_ifs <;> omega⟩⟩) = u i := by rfl

@[simp]
lemma copySubdividedStar_last {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    {r w : V} {u : Fin k → V} (hu_inj : Function.Injective u) (hur : ∀ i, u i ≠ r)
    (hwr : w ≠ r) (hwu : ∀ i, w ≠ u i)
    (her : ∀ i, G.Adj r (u i)) (hew : G.Adj (u ⟨0, hk⟩) w) :
    copySubdividedStar hk hu_inj hur hwr hwu her hew
      (some ⟨⟨0, hk⟩, ⟨1, by simp⟩⟩) = w := by rfl

/-! ### 3. Spiders `S_{a,b,c}` -/

/-- The `3`-legged spider $S_{a,b,c}$ with branch center `none` and three legs of lengths
`a`, `b`, `c`, realized via `SimpleGraph.spiderGraph (![a, b, c] : Fin 3 → ℕ)`. -/
abbrev spiderGraph (a b c : ℕ) : SimpleGraph (Option (Σ i : Fin 3, Fin (![a, b, c] i))) :=
  SimpleGraph.spiderGraph (![a, b, c] : Fin 3 → ℕ)

/-- `spiderGraph a b c` has `a + b + c + 1` vertices. -/
theorem card_verts_spiderGraph (a b c : ℕ) :
    Fintype.card (Option (Σ i : Fin 3, Fin (![a, b, c] i))) = a + b + c + 1 := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp [Fin.sum_univ_three]

/-- `spiderGraph a b c` has `a + b + c` edges. -/
theorem card_edgeFinset_spiderGraph (a b c : ℕ) :
    (spiderGraph a b c).edgeFinset.card = a + b + c := by
  rw [SimpleGraph.card_edgeFinset_spiderGraph]
  simp [Fin.sum_univ_three]

/-- `spiderGraph 1 1 1` is isomorphic to `starGraph (0 : Fin 4)`. -/
theorem spiderGraph_111_iso_starGraph :
    Nonempty (spiderGraph 1 1 1 ≃g starGraph (0 : Fin 4)) := by
  let V := Option (Σ i : Fin 3, Fin (![1, 1, 1] i))
  let f : Fin 4 ≃ V :=
    { toFun
        | 0 => none
        | 1 => some ⟨0, ⟨0, by decide⟩⟩
        | 2 => some ⟨1, ⟨0, by decide⟩⟩
        | 3 => some ⟨2, ⟨0, by decide⟩⟩
      invFun
        | none => 0
        | some ⟨0, _⟩ => 1
        | some ⟨1, _⟩ => 2
        | some ⟨2, _⟩ => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro (⟨⟩ | ⟨i, ⟨j, hj⟩⟩)
        · rfl
        · fin_cases i <;> (obtain rfl : j = 0 := by dsimp at hj; omega) <;> rfl }
  refine ⟨Iso.symm ⟨f, ?_⟩⟩
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- `spiderGraph 2 1 1` is isomorphic to `subdividedStar 3`. -/
theorem spiderGraph_211_iso_subdividedStar :
    Nonempty (spiderGraph 2 1 1 ≃g subdividedStar 3) := by
  have hlen : ∀ i : Fin 3, ![2, 1, 1] i = (if i.val = 0 then 2 else 1) := by
    intro i; fin_cases i <;> rfl
  let f : Option (Σ i : Fin 3, Fin (![2, 1, 1] i)) ≃
      Option (Σ i : Fin 3, Fin (if i.val = 0 then 2 else 1)) :=
    { toFun
        | none => none
        | some ⟨i, j⟩ => some ⟨i, ⟨j.val, by rw [← hlen i]; exact j.isLt⟩⟩
      invFun
        | none => none
        | some ⟨i, j⟩ => some ⟨i, ⟨j.val, by rw [hlen i]; exact j.isLt⟩⟩
      left_inv := by rintro (⟨⟩ | ⟨i, ⟨j, hj⟩⟩) <;> rfl
      right_inv := by rintro (⟨⟩ | ⟨i, ⟨j, hj⟩⟩) <;> rfl }
  refine ⟨⟨f, ?_⟩⟩
  rintro (⟨⟩ | ⟨i₁, j₁⟩) (⟨⟩ | ⟨i₂, j₂⟩) <;> simp [f, subdividedStar, spiderGraph]

/-- `pathGraph 5` is contained in `spiderGraph 2 2 1`. -/
theorem pathGraph_five_isContained_spider221 :
    pathGraph 5 ⊑ spiderGraph 2 2 1 := by
  let xs : Fin 5 → Option (Σ i : Fin 3, Fin (![2, 2, 1] i)) :=
    ![some ⟨0, ⟨1, by decide⟩⟩, some ⟨0, ⟨0, by decide⟩⟩, none,
      some ⟨1, ⟨0, by decide⟩⟩, some ⟨1, ⟨1, by decide⟩⟩]
  refine ⟨⟨⟨xs, fun {u v} huv ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
  · fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

/-- `pathGraph 5` is contained in `spiderGraph 3 1 1`. -/
theorem pathGraph_five_isContained_spider311 :
    pathGraph 5 ⊑ spiderGraph 3 1 1 := by
  let xs : Fin 5 → Option (Σ i : Fin 3, Fin (![3, 1, 1] i)) :=
    ![some ⟨0, ⟨2, by decide⟩⟩, some ⟨0, ⟨1, by decide⟩⟩, some ⟨0, ⟨0, by decide⟩⟩, none,
      some ⟨1, ⟨0, by decide⟩⟩]
  refine ⟨⟨⟨xs, fun {u v} huv ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
  · fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

private def spider221OfFin6 : Fin 6 → Option (Σ i : Fin 3, Fin (![2, 2, 1] i))
  | 0 => none
  | 1 => some ⟨0, ⟨0, by decide⟩⟩
  | 2 => some ⟨0, ⟨1, by decide⟩⟩
  | 3 => some ⟨1, ⟨0, by decide⟩⟩
  | 4 => some ⟨1, ⟨1, by decide⟩⟩
  | 5 => some ⟨2, ⟨0, by decide⟩⟩

private def spider221ToFin6 : Option (Σ i : Fin 3, Fin (![2, 2, 1] i)) → Fin 6
  | none => 0
  | some ⟨i, j⟩ =>
    if i.val = 0 then (if j.val = 0 then 1 else 2)
    else if i.val = 1 then (if j.val = 0 then 3 else 4)
    else 5

private lemma spider221OfFin6_toFin6 (x : Option (Σ i : Fin 3, Fin (![2, 2, 1] i))) :
    spider221OfFin6 (spider221ToFin6 x) = x := by
  rcases x with _ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · rfl
  · have hlen : ∀ k : Fin 3,
        ![2, 2, 1] k = if k.val = 0 then 2 else if k.val = 1 then 2 else 1 := fun k ↦ by
      fin_cases k <;> rfl
    rw [hlen ⟨i, hi⟩] at hj
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> dsimp at hj
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
    · rcases (by omega : j = 0) with rfl; rfl

/-- Construct a copy of `spiderGraph 2 2 1` in `G` from six distinct vertices `v₀..v₅` with
center `v₀`, legs `v₀-v₁-v₂`, `v₀-v₃-v₄`, and `v₀-v₅`. -/
def copySpider221 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e03 : G.Adj v₀ v₃) (e34 : G.Adj v₃ v₄)
    (e05 : G.Adj v₀ v₅) :
    Copy (spiderGraph 2 2 1) G where
  toHom :=
    { toFun := fun x ↦ ![v₀, v₁, v₂, v₃, v₄, v₅] (spider221ToFin6 x)
      map_rel' := fun {x y} hxy ↦ by
        rw [(spider221OfFin6_toFin6 x).symm, (spider221OfFin6_toFin6 y).symm] at hxy
        generalize spider221ToFin6 x = a at hxy ⊢
        generalize spider221ToFin6 y = b at hxy ⊢
        fin_cases a <;> fin_cases b <;>
          (first
          | exact absurd hxy (by decide)
          | exact e01 | exact e01.symm | exact e12 | exact e12.symm
          | exact e03 | exact e03.symm | exact e34 | exact e34.symm
          | exact e05 | exact e05.symm) }
  injective' := fun x y hxy ↦ by
    have hinj6 : Function.Injective ![v₀, v₁, v₂, v₃, v₄, v₅] := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
    rw [← spider221OfFin6_toFin6 x, ← spider221OfFin6_toFin6 y]
    exact congrArg spider221OfFin6 (hinj6 hxy)

@[simp]
lemma copySpider221_none {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e03 : G.Adj v₀ v₃) (e34 : G.Adj v₃ v₄)
    (e05 : G.Adj v₀ v₅) :
    copySpider221 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e03 e34 e05 none = v₀ := by rfl

lemma copySpider221_leg0_0 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e03 : G.Adj v₀ v₃) (e34 : G.Adj v₃ v₄)
    (e05 : G.Adj v₀ v₅) :
    copySpider221 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e03 e34 e05 (some ⟨0, ⟨0, by simp⟩⟩) = v₁ := by rfl

lemma copySpider221_leg0_1 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e03 : G.Adj v₀ v₃) (e34 : G.Adj v₃ v₄)
    (e05 : G.Adj v₀ v₅) :
    copySpider221 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e03 e34 e05 (some ⟨0, ⟨1, by simp⟩⟩) = v₂ := by rfl

lemma copySpider221_leg1_0 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e03 : G.Adj v₀ v₃) (e34 : G.Adj v₃ v₄)
    (e05 : G.Adj v₀ v₅) :
    copySpider221 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e03 e34 e05 (some ⟨1, ⟨0, by simp⟩⟩) = v₃ := by rfl

lemma copySpider221_leg1_1 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e03 : G.Adj v₀ v₃) (e34 : G.Adj v₃ v₄)
    (e05 : G.Adj v₀ v₅) :
    copySpider221 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e03 e34 e05 (some ⟨1, ⟨1, by simp⟩⟩) = v₄ := by rfl

@[simp]
lemma copySpider221_leg2_0 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e03 : G.Adj v₀ v₃) (e34 : G.Adj v₃ v₄)
    (e05 : G.Adj v₀ v₅) :
    copySpider221 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e03 e34 e05 (some ⟨2, ⟨0, by simp⟩⟩) = v₅ := by rfl

private def spider311OfFin6 : Fin 6 → Option (Σ i : Fin 3, Fin (![3, 1, 1] i))
  | 0 => none
  | 1 => some ⟨0, ⟨0, by decide⟩⟩
  | 2 => some ⟨0, ⟨1, by decide⟩⟩
  | 3 => some ⟨0, ⟨2, by decide⟩⟩
  | 4 => some ⟨1, ⟨0, by decide⟩⟩
  | 5 => some ⟨2, ⟨0, by decide⟩⟩

private def spider311ToFin6 : Option (Σ i : Fin 3, Fin (![3, 1, 1] i)) → Fin 6
  | none => 0
  | some ⟨i, j⟩ =>
    if i.val = 0 then (if j.val = 0 then 1 else if j.val = 1 then 2 else 3)
    else if i.val = 1 then 4
    else 5

private lemma spider311OfFin6_toFin6 (x : Option (Σ i : Fin 3, Fin (![3, 1, 1] i))) :
    spider311OfFin6 (spider311ToFin6 x) = x := by
  rcases x with _ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · rfl
  · have hlen : ∀ k : Fin 3,
        ![3, 1, 1] k = if k.val = 0 then 3 else if k.val = 1 then 1 else 1 := fun k ↦ by
      fin_cases k <;> rfl
    rw [hlen ⟨i, hi⟩] at hj
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> dsimp at hj
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl
    · rcases (by omega : j = 0) with rfl; rfl
    · rcases (by omega : j = 0) with rfl; rfl

/-- Construct a copy of `spiderGraph 3 1 1` in `G` from six distinct vertices `v₀..v₅` with
center `v₀`, legs `v₀-v₁-v₂-v₃`, `v₀-v₄`, and `v₀-v₅`. -/
def copySpider311 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e04 : G.Adj v₀ v₄) (e05 : G.Adj v₀ v₅) :
    Copy (spiderGraph 3 1 1) G where
  toHom :=
    { toFun := fun x ↦ ![v₀, v₁, v₂, v₃, v₄, v₅] (spider311ToFin6 x)
      map_rel' := fun {x y} hxy ↦ by
        rw [(spider311OfFin6_toFin6 x).symm, (spider311OfFin6_toFin6 y).symm] at hxy
        generalize spider311ToFin6 x = a at hxy ⊢
        generalize spider311ToFin6 y = b at hxy ⊢
        fin_cases a <;> fin_cases b <;>
          (first
          | exact absurd hxy (by decide)
          | exact e01 | exact e01.symm | exact e12 | exact e12.symm
          | exact e23 | exact e23.symm | exact e04 | exact e04.symm
          | exact e05 | exact e05.symm) }
  injective' := fun x y hxy ↦ by
    have hinj6 : Function.Injective ![v₀, v₁, v₂, v₃, v₄, v₅] := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
    rw [← spider311OfFin6_toFin6 x, ← spider311OfFin6_toFin6 y]
    exact congrArg spider311OfFin6 (hinj6 hxy)

@[simp]
lemma copySpider311_none {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e04 : G.Adj v₀ v₄) (e05 : G.Adj v₀ v₅) :
    copySpider311 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e23 e04 e05 none = v₀ := by rfl

lemma copySpider311_leg0_0 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e04 : G.Adj v₀ v₄) (e05 : G.Adj v₀ v₅) :
    copySpider311 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e23 e04 e05 (some ⟨0, ⟨0, by simp⟩⟩) = v₁ := by rfl

lemma copySpider311_leg0_1 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e04 : G.Adj v₀ v₄) (e05 : G.Adj v₀ v₅) :
    copySpider311 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e23 e04 e05 (some ⟨0, ⟨1, by simp⟩⟩) = v₂ := by rfl

@[simp]
lemma copySpider311_leg0_2 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e04 : G.Adj v₀ v₄) (e05 : G.Adj v₀ v₅) :
    copySpider311 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e23 e04 e05 (some ⟨0, ⟨2, by simp⟩⟩) = v₃ := by rfl

lemma copySpider311_leg1_0 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e04 : G.Adj v₀ v₄) (e05 : G.Adj v₀ v₅) :
    copySpider311 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e23 e04 e05 (some ⟨1, ⟨0, by simp⟩⟩) = v₄ := by rfl

@[simp]
lemma copySpider311_leg2_0 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e04 : G.Adj v₀ v₄) (e05 : G.Adj v₀ v₅) :
    copySpider311 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      e01 e12 e23 e04 e05 (some ⟨2, ⟨0, by simp⟩⟩) = v₅ := by rfl

/-- Construct a copy of `cycleGraph k` in a complete graph `⊤` from an injective map
`x : Fin k → V`. -/
def copyCycleTop {V : Type*} {k : ℕ} (x : Fin k → V) (hx : Function.Injective x) :
    Copy (cycleGraph k) (⊤ : SimpleGraph V) where
  toHom :=
    { toFun := x
      map_rel' := fun hij ↦ hx.ne ((cycleGraph k).ne_of_adj hij) }
  injective' := hx

@[simp]
lemma copyCycleTop_apply {V : Type*} {k : ℕ} (x : Fin k → V) (hx : Function.Injective x)
    (i : Fin k) : copyCycleTop x hx i = x i := by rfl

/-- Construct a copy of `pathGraph k` in `⊤` from an injective map `x : Fin k → V`. -/
def copyPathTop {V : Type*} {k : ℕ} (x : Fin k → V) (hx : Function.Injective x) :
    Copy (pathGraph k) (⊤ : SimpleGraph V) where
  toHom :=
    { toFun := x
      map_rel' := fun hij ↦ hx.ne ((pathGraph k).ne_of_adj hij) }
  injective' := hx

@[simp]
lemma copyPathTop_apply {V : Type*} {k : ℕ} (x : Fin k → V) (hx : Function.Injective x)
    (i : Fin k) : copyPathTop x hx i = x i := by rfl

end Papers.arxiv_2502_00667
