module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Vaidya, Cheng Chang, "Vulnerability
   Measures and Zagreb Indices of Graphs", arXiv:2505.24707 (v1),
   https://arxiv.org/abs/2505.24707v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Furtula–Gutman–Ediz Branched-Star Trees: Structure, Zagreb Indices, and Diameters

Formalization (proved under standard Lean axioms) of the Furtula–Gutman–Ediz branched-star trees
$T(r_1, \dots, r_D)$ and tree family $T(n, D)$ from `arXiv:2505.24707v1`
(`VulnerabilityMeasures.tex`, Section 3, Definition 3.6 lines 418–422, Example 3.7 tree
invariants lines 424–496, and the structural tree, reduced second Zagreb index, and diameter
properties cited from Furtula–Gutman–Ediz 2014 in the proof of Corollary 3.8 lines 523–527):

1. **Vertex carrier, branched-star tree $T(r_1, \dots, r_D)$, star case, and $T(n, D)$**:
   - Canonical vertex type `BranchedStarVert D r = Option (Σ i : Fin D, Option (Fin (r i)))` with
     exact cardinality $1 + D + \sum_{i=1}^D r_i$ (`card_branchedStarVert`).
   - Simple graph `branchedStarTree D r` with decidable adjacency (`branchedStarTree_def`,
     `branchedStarTree_adj`, `instDecidableRelBranchedStarTreeAdj`), star isomorphism
     `branchedStarTreeZeroIsoStarGraph` when $r \equiv 0$, isomorphism-invariant membership
     predicate `InBranchedStarFamily n D r G`, and explicit set carrier `branchedStarFamily n D`.
2. **Tree structure, vertex degrees, and Zagreb / reduced second Zagreb evaluations**:
   - Connectivity (`connected_branchedStarTree`), acyclicity (`isAcyclic_branchedStarTree`),
     tree property (`isTree_branchedStarTree`), and edge count $D + \sum_{i=1}^D r_i$
     (`card_edgeFinset_branchedStarTree`).
   - Exact degrees of the center (`degree_branchedStarTree_center`), branch vertices
     (`degree_branchedStarTree_branch`), and attached leaves (`degree_branchedStarTree_leaf`),
     together with exact closed forms for $M_1$, $M_2$, $RM_2 = (D - 1)\sum_{i=1}^D r_i$, and
     $M_2 - M_1 + |E| = (D - 1)\sum_{i=1}^D r_i$.
3. **Pairwise distances, diameter trichotomy (`diam ∈ {2, 3, 4}`), and $T(n, D)$ transfers**:
   - Exact geodesic distances between all center, branch, and leaf vertex pairs via unique tree
     paths, global upper bounds `dist ≤ 4` and `dist ≤ 3` (when $r_2 = \dots = r_D = 0$), and
     exact diameter evaluations `diam = 2` ($r \equiv 0$), `diam = 3` ($r_1 > 0$,
     $r_2 = \dots = r_D = 0$), and `diam = 4` ($r_1, r_2 > 0$).
   - Isomorphism-invariant transfer lemmas for graphs `G` satisfying
     `InBranchedStarFamily n D r G` and concrete intended-domain witnesses at $(n, D) = (10, 4)$
     for `![5, 0, 0, 0]` and `![4, 1, 0, 0]`.

## Main declarations

- **Carrier, graph, star isomorphism, and family $T(n, D)$**:
  `Papers.arxiv_2505_24707.BranchedStarVert`,
  `Papers.arxiv_2505_24707.card_branchedStarVert`,
  `Papers.arxiv_2505_24707.branchedStarTree`,
  `Papers.arxiv_2505_24707.branchedStarTree_def`,
  `Papers.arxiv_2505_24707.branchedStarTree_adj`,
  `Papers.arxiv_2505_24707.instDecidableRelBranchedStarTreeAdj`,
  `Papers.arxiv_2505_24707.branchedStarTreeZeroIsoStarGraph`,
  `Papers.arxiv_2505_24707.branchedStarTreeZeroIsoStarGraph_apply`,
  `Papers.arxiv_2505_24707.branchedStarTreeZeroIsoStarGraph_symm_apply`,
  `Papers.arxiv_2505_24707.InBranchedStarFamily`,
  `Papers.arxiv_2505_24707.inBranchedStarFamily_def`,
  `Papers.arxiv_2505_24707.inBranchedStarFamily_iff`,
  `Papers.arxiv_2505_24707.branchedStarFamily`,
  `Papers.arxiv_2505_24707.branchedStarFamily_def`,
  `Papers.arxiv_2505_24707.mem_branchedStarFamily_iff`.
- **Tree properties, degrees, and Zagreb indices**:
  `Papers.arxiv_2505_24707.connected_branchedStarTree`,
  `Papers.arxiv_2505_24707.isAcyclic_branchedStarTree`,
  `Papers.arxiv_2505_24707.isTree_branchedStarTree`,
  `Papers.arxiv_2505_24707.card_edgeFinset_branchedStarTree`,
  `Papers.arxiv_2505_24707.degree_branchedStarTree_center`,
  `Papers.arxiv_2505_24707.degree_branchedStarTree_branch`,
  `Papers.arxiv_2505_24707.degree_branchedStarTree_leaf`,
  `Papers.arxiv_2505_24707.firstZagrebIndex_branchedStarTree`,
  `Papers.arxiv_2505_24707.reducedSecondZagrebIndex_branchedStarTree`,
  `Papers.arxiv_2505_24707.secondZagrebIndex_sub_firstZagrebIndex_branchedStarTree`,
  `Papers.arxiv_2505_24707.secondZagrebIndex_branchedStarTree`.
- **Pairwise distances, diameters, family transfers, and $(10, 4)$ witnesses**:
  `Papers.arxiv_2505_24707.dist_branchedStarTree_center_branch`,
  `Papers.arxiv_2505_24707.dist_branchedStarTree_center_leaf`,
  `Papers.arxiv_2505_24707.dist_branchedStarTree_branch_branch_of_ne`,
  `Papers.arxiv_2505_24707.dist_branchedStarTree_branch_leaf_self`,
  `Papers.arxiv_2505_24707.dist_branchedStarTree_branch_leaf_of_ne`,
  `Papers.arxiv_2505_24707.dist_branchedStarTree_leaf_leaf_same_of_ne`,
  `Papers.arxiv_2505_24707.dist_branchedStarTree_leaf_leaf_of_ne`,
  `Papers.arxiv_2505_24707.dist_branchedStarTree_le_four`,
  `Papers.arxiv_2505_24707.dist_branchedStarTree_le_three_of_forall_pos_eq_zero`,
  `Papers.arxiv_2505_24707.diam_branchedStarTree_eq_two`,
  `Papers.arxiv_2505_24707.diam_branchedStarTree_eq_three`,
  `Papers.arxiv_2505_24707.diam_branchedStarTree_eq_four`,
  `Papers.arxiv_2505_24707.InBranchedStarFamily.card_eq`,
  `Papers.arxiv_2505_24707.InBranchedStarFamily.isTree`,
  `Papers.arxiv_2505_24707.InBranchedStarFamily.card_edgeFinset`,
  `Papers.arxiv_2505_24707.InBranchedStarFamily.reducedSecondZagrebIndex_eq`,
  `Papers.arxiv_2505_24707.InBranchedStarFamily.diam_eq_three`,
  `Papers.arxiv_2505_24707.InBranchedStarFamily.diam_eq_four`,
  `Papers.arxiv_2505_24707.inBranchedStarFamily_ten_four_bistar`,
  `Papers.arxiv_2505_24707.inBranchedStarFamily_ten_four_two_branch`.

## Source correspondence

- `VulnerabilityMeasures.tex`, lines 418–422 (Section 3, Definition 3.6):
  `BranchedStarVert`, `card_branchedStarVert`, `branchedStarTree`, `branchedStarTree_def`,
  `branchedStarTree_adj`, `branchedStarTreeZeroIsoStarGraph`, `InBranchedStarFamily`,
  `branchedStarFamily`.
- `VulnerabilityMeasures.tex`, lines 424–496 (Section 3, Example 3.7 tree, diameter, and $M_1$
  witnesses, Figures 1–2): `inBranchedStarFamily_ten_four_bistar`,
  `diam_branchedStarTree_four_five_zero`, `firstZagrebIndex_branchedStarTree_four_five_zero`,
  `inBranchedStarFamily_ten_four_two_branch`, `diam_branchedStarTree_four_four_one`,
  `firstZagrebIndex_branchedStarTree_four_four_one`.
- `VulnerabilityMeasures.tex`, lines 523–527 (Section 3, Corollary 3.8 proof ingredients from
  Furtula–Gutman–Ediz 2014): `connected_branchedStarTree`, `isAcyclic_branchedStarTree`,
  `isTree_branchedStarTree`, `card_edgeFinset_branchedStarTree`,
  `reducedSecondZagrebIndex_branchedStarTree`,
  `secondZagrebIndex_sub_firstZagrebIndex_branchedStarTree`, `diam_branchedStarTree_eq_three`,
  `diam_branchedStarTree_eq_four`, `InBranchedStarFamily.reducedSecondZagrebIndex_eq`,
  `InBranchedStarFamily.diam_eq_three`, `InBranchedStarFamily.diam_eq_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_24707

open SimpleGraph
open scoped Finset

/-! ### 1. Branched-Star Carrier, Graph $T(r_1, \dots, r_D)$, and Tree Family $T(n, D)$ -/

/-- Canonical vertex type of the Furtula–Gutman–Ediz branched-star tree $T(r_1, \dots, r_D)$:
`none` is the central vertex of the underlying star $S_{D+1}$, `some ⟨i, none⟩` is the $(i+1)$-th
pendant branch vertex $v_{i+1}$ of $S_{D+1}$, and `some ⟨i, some j⟩` is the $(j+1)$-th pendant
leaf attached to $v_{i+1}$. -/
abbrev BranchedStarVert (D : ℕ) (r : Fin D → ℕ) : Type :=
  Option (Σ i : Fin D, Option (Fin (r i)))

/-- Exact vertex count $|V(T(r_1, \dots, r_D))| = 1 + D + \sum_{i=1}^D r_i$. -/
theorem card_branchedStarVert (D : ℕ) (r : Fin D → ℕ) :
    Fintype.card (BranchedStarVert D r) = 1 + D + ∑ i : Fin D, r i := by
  simp only [BranchedStarVert, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-- The Furtula–Gutman–Ediz branched-star tree $T(r_1, \dots, r_D)$ obtained from the star
$S_{D+1}$ by attaching `r i` pendant leaves to the $(i+1)$-th branch vertex for each
`i : Fin D`. -/
def branchedStarTree (D : ℕ) (r : Fin D → ℕ) : SimpleGraph (BranchedStarVert D r) where
  Adj u v :=
    (∃ i : Fin D, (u = none ∧ v = some ⟨i, none⟩) ∨ (u = some ⟨i, none⟩ ∧ v = none)) ∨
      (∃ (i : Fin D) (j : Fin (r i)),
        (u = some ⟨i, none⟩ ∧ v = some ⟨i, some j⟩) ∨
          (u = some ⟨i, some j⟩ ∧ v = some ⟨i, none⟩))
  symm := ⟨by
    rintro u v (⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨i, j, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    rintro u (⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨i, j, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩) <;>
      simp_all⟩

/-- Definitional expansion of the adjacency relation of `branchedStarTree`. -/
theorem branchedStarTree_def (D : ℕ) (r : Fin D → ℕ) :
    (branchedStarTree D r).Adj = fun u v ↦
      (∃ i : Fin D, (u = none ∧ v = some ⟨i, none⟩) ∨ (u = some ⟨i, none⟩ ∧ v = none)) ∨
        (∃ (i : Fin D) (j : Fin (r i)),
          (u = some ⟨i, none⟩ ∧ v = some ⟨i, some j⟩) ∨
            (u = some ⟨i, some j⟩ ∧ v = some ⟨i, none⟩)) := by
  rfl

/-- Adjacency characterization of `branchedStarTree D r`. -/
@[simp, grind =] theorem branchedStarTree_adj (D : ℕ) (r : Fin D → ℕ)
    (u v : BranchedStarVert D r) :
    (branchedStarTree D r).Adj u v ↔
      (∃ i : Fin D, (u = none ∧ v = some ⟨i, none⟩) ∨ (u = some ⟨i, none⟩ ∧ v = none)) ∨
        (∃ (i : Fin D) (j : Fin (r i)),
          (u = some ⟨i, none⟩ ∧ v = some ⟨i, some j⟩) ∨
            (u = some ⟨i, some j⟩ ∧ v = some ⟨i, none⟩)) := by
  rfl

private def adjBool (D : ℕ) (r : Fin D → ℕ) :
    BranchedStarVert D r → BranchedStarVert D r → Bool
  | none, some ⟨_, none⟩ => true
  | some ⟨_, none⟩, none => true
  | some ⟨i₁, none⟩, some ⟨i₂, some _⟩ => decide (i₁ = i₂)
  | some ⟨i₁, some _⟩, some ⟨i₂, none⟩ => decide (i₁ = i₂)
  | _, _ => false

private lemma some_branch_eq_iff {D : ℕ} {r : Fin D → ℕ} {i₁ i₂ : Fin D} :
    (some ⟨i₁, none⟩ : BranchedStarVert D r) = some ⟨i₂, none⟩ ↔ i₁ = i₂ :=
  ⟨fun h ↦ (Sigma.mk.inj (Option.some.inj h)).1, fun h ↦ h ▸ rfl⟩

private lemma some_branch_ne_some_leaf {D : ℕ} {r : Fin D → ℕ} (i₁ i₂ : Fin D)
    (j₂ : Fin (r i₂)) :
    (some ⟨i₁, none⟩ : BranchedStarVert D r) ≠ some ⟨i₂, some j₂⟩ := by
  rintro ⟨⟩

private lemma some_leaf_eq_iff {D : ℕ} {r : Fin D → ℕ} {i : Fin D} {j₁ j₂ : Fin (r i)} :
    (some ⟨i, some j₁⟩ : BranchedStarVert D r) = some ⟨i, some j₂⟩ ↔ j₁ = j₂ := by
  simp

private lemma adj_iff_adjBool (D : ℕ) (r : Fin D → ℕ) (u v : BranchedStarVert D r) :
    (branchedStarTree D r).Adj u v ↔ adjBool D r u v = true := by
  rw [branchedStarTree_adj]
  rcases u with _ | ⟨i₁, _ | j₁⟩ <;> rcases v with _ | ⟨i₂, _ | j₂⟩
  · simp [adjBool]
  · simp [adjBool]
  · simp only [adjBool, Bool.false_eq_true, iff_false]
    rintro (⟨i, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨i, j, ⟨h, _⟩ | ⟨h, _⟩⟩) <;> cases h
  · simp [adjBool]
  · simp only [adjBool, Bool.false_eq_true, iff_false]
    rintro (⟨i, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨i, j, ⟨_, h⟩ | ⟨h, _⟩⟩) <;> cases h
  · simp only [adjBool, decide_eq_true_eq]
    refine ⟨?_, by rintro rfl; exact Or.inr ⟨i₁, j₂, Or.inl ⟨rfl, rfl⟩⟩⟩
    rintro (⟨i, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨i, j, ⟨hu, hv⟩ | ⟨h, _⟩⟩)
    · cases h
    · cases h
    · cases hu; cases hv; rfl
    · cases h
  · simp only [adjBool, Bool.false_eq_true, iff_false]
    rintro (⟨i, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨i, j, ⟨_, h⟩ | ⟨_, h⟩⟩) <;> cases h
  · simp only [adjBool, decide_eq_true_eq]
    refine ⟨?_, by rintro rfl; exact Or.inr ⟨i₁, j₁, Or.inr ⟨rfl, rfl⟩⟩⟩
    rintro (⟨i, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨i, j, ⟨_, h⟩ | ⟨hu, hv⟩⟩)
    · cases h
    · cases h
    · cases h
    · cases hu; cases hv; rfl
  · simp only [adjBool, Bool.false_eq_true, iff_false]
    rintro (⟨i, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨i, j, ⟨h, _⟩ | ⟨_, h⟩⟩) <;> cases h

/-- Computable decidability of adjacency in `branchedStarTree D r`. -/
instance instDecidableRelBranchedStarTreeAdj (D : ℕ) (r : Fin D → ℕ) :
    DecidableRel (branchedStarTree D r).Adj
  | none, none => isFalse (by rw [adj_iff_adjBool]; simp [adjBool])
  | none, some ⟨_, none⟩ => isTrue (by rw [adj_iff_adjBool]; simp [adjBool])
  | none, some ⟨_, some _⟩ => isFalse (by rw [adj_iff_adjBool]; simp [adjBool])
  | some ⟨_, none⟩, none => isTrue (by rw [adj_iff_adjBool]; simp [adjBool])
  | some ⟨_, none⟩, some ⟨_, none⟩ => isFalse (by rw [adj_iff_adjBool]; simp [adjBool])
  | some ⟨i₁, none⟩, some ⟨i₂, some _⟩ =>
      if h : i₁ = i₂ then isTrue (by rw [adj_iff_adjBool]; simp [adjBool, h])
      else isFalse (by rw [adj_iff_adjBool]; simp [adjBool, h])
  | some ⟨_, some _⟩, none => isFalse (by rw [adj_iff_adjBool]; simp [adjBool])
  | some ⟨i₁, some _⟩, some ⟨i₂, none⟩ =>
      if h : i₁ = i₂ then isTrue (by rw [adj_iff_adjBool]; simp [adjBool, h])
      else isFalse (by rw [adj_iff_adjBool]; simp [adjBool, h])
  | some ⟨_, some _⟩, some ⟨_, some _⟩ => isFalse (by rw [adj_iff_adjBool]; simp [adjBool])

/-- The center `none` is adjacent to every branch vertex `some ⟨i, none⟩`. -/
theorem branchedStarTree_adj_center_branch (D : ℕ) (r : Fin D → ℕ) (i : Fin D) :
    (branchedStarTree D r).Adj none (some ⟨i, none⟩) := by
  exact Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩

/-- Each branch vertex `some ⟨i, none⟩` is adjacent to every leaf `some ⟨i, some j⟩` attached to
it. -/
theorem branchedStarTree_adj_branch_leaf (D : ℕ) (r : Fin D → ℕ) (i : Fin D)
    (j : Fin (r i)) :
    (branchedStarTree D r).Adj (some ⟨i, none⟩) (some ⟨i, some j⟩) := by
  exact Or.inr ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩

/-- When no leaves are attached (`r ≡ 0`), `branchedStarTree D (fun _ ↦ 0)` is canonically
isomorphic to Mathlib's star graph `starGraph (none : Option (Fin D))` on $D + 1$ vertices. -/
def branchedStarTreeZeroIsoStarGraph (D : ℕ) :
    branchedStarTree D (fun _ ↦ 0) ≃g starGraph (none : Option (Fin D)) where
  toFun u := u.map Sigma.fst
  invFun x := x.map fun i ↦ ⟨i, none⟩
  left_inv u := by
    rcases u with _ | ⟨i, _ | j⟩
    · rfl
    · rfl
    · exact j.elim0
  right_inv x := by
    rcases x with _ | i <;> rfl
  map_rel_iff' := by
    intro u v
    rw [adj_iff_adjBool]
    rcases u with _ | ⟨i₁, _ | j₁⟩
    · rcases v with _ | ⟨i₂, _ | j₂⟩
      · simp [adjBool]
      · simp [adjBool, starGraph_adj]
      · exact j₂.elim0
    · rcases v with _ | ⟨i₂, _ | j₂⟩
      · simp [adjBool, starGraph_adj]
      · simp [adjBool, starGraph_adj]
      · exact j₂.elim0
    · exact j₁.elim0

@[simp, grind =] theorem branchedStarTreeZeroIsoStarGraph_apply (D : ℕ)
    (u : BranchedStarVert D (fun _ ↦ 0)) :
    branchedStarTreeZeroIsoStarGraph D u = u.map Sigma.fst := by
  rfl

@[simp, grind =] theorem branchedStarTreeZeroIsoStarGraph_symm_apply (D : ℕ)
    (x : Option (Fin D)) :
    (branchedStarTreeZeroIsoStarGraph D).symm x = x.map fun i ↦ ⟨i, none⟩ := by
  rfl

/-- Membership predicate for a graph `G` to belong (up to graph isomorphism) to the
Furtula–Gutman–Ediz tree family $T(n, D)$ with nonincreasing branch-leaf counts
$r_1 \ge r_2 \ge \dots \ge r_D \ge 0$, $D \ge 2$, and $n = 1 + D + \sum_{i=1}^D r_i \ge D + 1$. -/
def InBranchedStarFamily {V : Type*} (n D : ℕ) (r : Fin D → ℕ) (G : SimpleGraph V) : Prop :=
  2 ≤ D ∧ D + 1 ≤ n ∧ Antitone r ∧ n = 1 + D + ∑ i : Fin D, r i ∧
    Nonempty (G ≃g branchedStarTree D r)

/-- Definitional expansion of `InBranchedStarFamily`. -/
theorem inBranchedStarFamily_def {V : Type*} (n D : ℕ) (r : Fin D → ℕ) (G : SimpleGraph V) :
    InBranchedStarFamily n D r G =
      (2 ≤ D ∧ D + 1 ≤ n ∧ Antitone r ∧ n = 1 + D + ∑ i : Fin D, r i ∧
        Nonempty (G ≃g branchedStarTree D r)) := by
  rfl

@[simp, grind =] theorem inBranchedStarFamily_iff {V : Type*} {n D : ℕ}
    {r : Fin D → ℕ} {G : SimpleGraph V} :
    InBranchedStarFamily n D r G ↔
      2 ≤ D ∧ D + 1 ≤ n ∧ Antitone r ∧ n = 1 + D + ∑ i : Fin D, r i ∧
        Nonempty (G ≃g branchedStarTree D r) := by
  rfl

/-- Explicit set $T(n, D)$ of canonical branched-star trees `branchedStarTree D r` indexed by
antitone tuples `r : Fin D → ℕ` with $2 \le D$, $D + 1 \le n$, and
$n = 1 + D + \sum_{i=1}^D r_i$. -/
def branchedStarFamily (n D : ℕ) :
    Set (Σ r : Fin D → ℕ, SimpleGraph (BranchedStarVert D r)) :=
  {p | 2 ≤ D ∧ D + 1 ≤ n ∧ Antitone p.1 ∧ n = 1 + D + ∑ i : Fin D, p.1 i ∧
    p.2 = branchedStarTree D p.1}

/-- Definitional expansion of `branchedStarFamily`. -/
theorem branchedStarFamily_def (n D : ℕ) :
    branchedStarFamily n D =
      {p | 2 ≤ D ∧ D + 1 ≤ n ∧ Antitone p.1 ∧ n = 1 + D + ∑ i : Fin D, p.1 i ∧
        p.2 = branchedStarTree D p.1} := by
  rfl

@[simp, grind =] theorem mem_branchedStarFamily_iff {n D : ℕ}
    {p : Σ r : Fin D → ℕ, SimpleGraph (BranchedStarVert D r)} :
    p ∈ branchedStarFamily n D ↔
      2 ≤ D ∧ D + 1 ≤ n ∧ Antitone p.1 ∧ n = 1 + D + ∑ i : Fin D, p.1 i ∧
        p.2 = branchedStarTree D p.1 := by
  rfl

/-! ### 2. Tree Structure, Vertex Degrees, and Zagreb Indices -/

/-- Every branched-star graph `branchedStarTree D r` is connected. -/
theorem connected_branchedStarTree (D : ℕ) (r : Fin D → ℕ) :
    (branchedStarTree D r).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨none, fun u ↦ ?_⟩
  rcases u with _ | ⟨i, _ | j⟩
  · exact Reachable.refl none
  · exact (branchedStarTree_adj_center_branch D r i).reachable
  · exact (branchedStarTree_adj_center_branch D r i).reachable.trans
      (branchedStarTree_adj_branch_leaf D r i j).reachable

private def vertDepth {D : ℕ} {r : Fin D → ℕ} : BranchedStarVert D r → ℕ
  | none => 0
  | some ⟨_, none⟩ => 1
  | some ⟨_, some _⟩ => 2

/-- Every branched-star graph `branchedStarTree D r` is acyclic. -/
theorem isAcyclic_branchedStarTree (D : ℕ) (r : Fin D → ℕ) :
    (branchedStarTree D r).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq vertDepth fun v u w hvu hvw hu hw ↦ ?_
  rw [adj_iff_adjBool] at hvu hvw
  rcases v with _ | ⟨i, _ | j⟩
  · rcases u with _ | ⟨i₁, _ | j₁⟩ <;> simp [adjBool, vertDepth] at hvu hu
  · rcases u with _ | ⟨i₁, _ | j₁⟩ <;> rcases w with _ | ⟨i₂, _ | j₂⟩ <;>
      simp [adjBool, vertDepth] at hvu hvw hu hw ⊢
  · rcases u with _ | ⟨i₁, _ | j₁⟩ <;> rcases w with _ | ⟨i₂, _ | j₂⟩ <;>
      simp only [adjBool, Bool.false_eq_true, decide_eq_true_eq] at hvu hvw
    exact some_branch_eq_iff.mpr (hvu.symm.trans hvw)

/-- Every branched-star graph `branchedStarTree D r` is a tree. -/
theorem isTree_branchedStarTree (D : ℕ) (r : Fin D → ℕ) :
    (branchedStarTree D r).IsTree :=
  ⟨connected_branchedStarTree D r, isAcyclic_branchedStarTree D r⟩

/-- Exact edge count $|E(T(r_1, \dots, r_D))| = D + \sum_{i=1}^D r_i$. -/
theorem card_edgeFinset_branchedStarTree (D : ℕ) (r : Fin D → ℕ) :
    #(branchedStarTree D r).edgeFinset = D + ∑ i : Fin D, r i := by
  have hcard := (isTree_branchedStarTree D r).card_edgeFinset
  rw [card_branchedStarVert] at hcard
  omega

/-- The central vertex `none` of `branchedStarTree D r` has degree `D`. -/
theorem degree_branchedStarTree_center (D : ℕ) (r : Fin D → ℕ) :
    (branchedStarTree D r).degree none = D := by
  rw [← card_neighborFinset_eq_degree]
  let emb : Fin D ↪ BranchedStarVert D r :=
    ⟨fun i ↦ some ⟨i, none⟩, fun _ _ h ↦ some_branch_eq_iff.mp h⟩
  have hnb : (branchedStarTree D r).neighborFinset none = Finset.univ.map emb := by
    ext u
    simp only [mem_neighborFinset, adj_iff_adjBool, Finset.mem_map, Finset.mem_univ, true_and]
    change _ ↔ ∃ a : Fin D, (some ⟨a, none⟩ : BranchedStarVert D r) = u
    rcases u with _ | ⟨i, _ | j⟩
    · simp [adjBool]
    · simp [adjBool]
    · simp only [adjBool, Bool.false_eq_true, false_iff]
      rintro ⟨a, ha⟩
      cases ha
  rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Each branch vertex `some ⟨i, none⟩` of `branchedStarTree D r` has degree `1 + r i`. -/
theorem degree_branchedStarTree_branch (D : ℕ) (r : Fin D → ℕ) (i : Fin D) :
    (branchedStarTree D r).degree (some ⟨i, none⟩) = 1 + r i := by
  rw [← card_neighborFinset_eq_degree]
  let emb : Fin (r i) ↪ BranchedStarVert D r :=
    ⟨fun j ↦ some ⟨i, some j⟩, fun _ _ h ↦ some_leaf_eq_iff.mp h⟩
  have hnotMem : (none : BranchedStarVert D r) ∉ Finset.univ.map emb := by
    simp [emb]
  have hnb :
      (branchedStarTree D r).neighborFinset (some ⟨i, none⟩) =
        insert none (Finset.univ.map emb) := by
    ext u
    simp only [mem_neighborFinset, adj_iff_adjBool, Finset.mem_insert, Finset.mem_map,
      Finset.mem_univ, true_and]
    change _ ↔ u = none ∨ ∃ j : Fin (r i), (some ⟨i, some j⟩ : BranchedStarVert D r) = u
    rcases u with _ | ⟨i₂, _ | j₂⟩
    · simp [adjBool]
    · simp only [adjBool, Bool.false_eq_true, reduceCtorEq, false_or, false_iff]
      rintro ⟨j, hj⟩
      cases hj
    · simp only [adjBool, decide_eq_true_eq, reduceCtorEq, false_or]
      refine ⟨by rintro rfl; exact ⟨j₂, rfl⟩, ?_⟩
      rintro ⟨j, hj⟩
      cases hj
      rfl
  rw [hnb, Finset.card_insert_of_notMem hnotMem, Finset.card_map, Finset.card_univ,
    Fintype.card_fin, Nat.add_comm]

/-- Every attached leaf `some ⟨i, some j⟩` of `branchedStarTree D r` has degree `1`. -/
theorem degree_branchedStarTree_leaf (D : ℕ) (r : Fin D → ℕ) (i : Fin D) (j : Fin (r i)) :
    (branchedStarTree D r).degree (some ⟨i, some j⟩) = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnb :
      (branchedStarTree D r).neighborFinset (some ⟨i, some j⟩) = {some ⟨i, none⟩} := by
    ext u
    simp only [mem_neighborFinset, adj_iff_adjBool, Finset.mem_singleton]
    rcases u with _ | ⟨i₂, _ | j₂⟩
    · simp [adjBool]
    · simp only [adjBool, decide_eq_true_eq, some_branch_eq_iff]
      exact eq_comm
    · simp only [adjBool, Bool.false_eq_true, false_iff]
      intro h
      cases h
  rw [hnb, Finset.card_singleton]

private lemma sum_branchedStarVert {M : Type*} [AddCommMonoid M] (D : ℕ) (r : Fin D → ℕ)
    (f : BranchedStarVert D r → M) :
    ∑ u : BranchedStarVert D r, f u =
      f none + (∑ i : Fin D, f (some ⟨i, none⟩)) +
        ∑ i : Fin D, ∑ j : Fin (r i), f (some ⟨i, some j⟩) := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [Fintype.sum_option, Finset.sum_add_distrib, add_assoc]

/-- Exact first Zagreb index of `branchedStarTree D r`:
$M_1(T(r_1, \dots, r_D)) = D^2 + \sum_{i=1}^D (r_i + 1)^2 + \sum_{i=1}^D r_i$. -/
theorem firstZagrebIndex_branchedStarTree (D : ℕ) (r : Fin D → ℕ) :
    (branchedStarTree D r).firstZagrebIndex =
      (D : ℝ) ^ 2 + (∑ i : Fin D, ((r i : ℝ) + 1) ^ 2) + ∑ i : Fin D, (r i : ℝ) := by
  rw [firstZagrebIndex_eq_sum_degree_sq, sum_branchedStarVert, degree_branchedStarTree_center]
  have hbr :
      (∑ i : Fin D, ((branchedStarTree D r).degree (some ⟨i, none⟩) : ℝ) ^ 2) =
        ∑ i : Fin D, ((r i : ℝ) + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [degree_branchedStarTree_branch]
    push_cast
    ring
  have hlf :
      (∑ i : Fin D, ∑ j : Fin (r i),
        ((branchedStarTree D r).degree (some ⟨i, some j⟩) : ℝ) ^ 2) =
        ∑ i : Fin D, (r i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [degree_branchedStarTree_leaf]
  rw [hbr, hlf]

/-- Exact reduced second Zagreb index of `branchedStarTree D r` (Furtula–Gutman–Ediz 2014):
$RM_2(T(r_1, \dots, r_D)) = (D - 1)\sum_{i=1}^D r_i$, since every pendant leaf edge has leaf
degree $1$ and contributes $0$, while each central edge contributes $(D - 1)((1 + r_i) - 1)$. -/
theorem reducedSecondZagrebIndex_branchedStarTree (D : ℕ) (r : Fin D → ℕ) :
    (branchedStarTree D r).reducedSecondZagrebIndex =
      ((D : ℝ) - 1) * ∑ i : Fin D, (r i : ℝ) := by
  rw [reducedSecondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  let cEmb : Fin D ↪ Sym2 (BranchedStarVert D r) :=
    ⟨fun i ↦ s(none, some ⟨i, none⟩), by
      intro i₁ i₂ h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact some_branch_eq_iff.mp h2
      · nomatch h1⟩
  have hsub : Finset.univ.map cEmb ⊆ (branchedStarTree D r).edgeFinset := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨i, _, rfl⟩
    exact (branchedStarTree D r).mem_edgeFinset.mpr (branchedStarTree_adj_center_branch D r i)
  have hzero :
      ∀ e ∈ (branchedStarTree D r).edgeFinset, e ∉ Finset.univ.map cEmb →
        Sym2.lift
          ⟨fun u v ↦ (((branchedStarTree D r).degree u : ℝ) - 1) *
            (((branchedStarTree D r).degree v : ℝ) - 1), fun _ _ ↦ mul_comm _ _⟩ e = 0 := by
    intro e he hnot
    induction e using Sym2.ind with | _ u v =>
      have hadj : (branchedStarTree D r).Adj u v := (branchedStarTree D r).mem_edgeFinset.mp he
      rcases (branchedStarTree_adj D r u v).mp hadj with
        ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hnot (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)).elim
      · exact (hnot (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, Sym2.eq_swap⟩)).elim
      · simp [degree_branchedStarTree_leaf]
      · simp [degree_branchedStarTree_leaf]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
  have hsum :
      (∑ i : Fin D,
        Sym2.lift
          ⟨fun u v ↦ (((branchedStarTree D r).degree u : ℝ) - 1) *
            (((branchedStarTree D r).degree v : ℝ) - 1), fun _ _ ↦ mul_comm _ _⟩ (cEmb i)) =
        ∑ i : Fin D, ((D : ℝ) - 1) * (r i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (((branchedStarTree D r).degree none : ℝ) - 1) *
        (((branchedStarTree D r).degree (some ⟨i, none⟩) : ℝ) - 1) =
      ((D : ℝ) - 1) * (r i : ℝ)
    rw [degree_branchedStarTree_center, degree_branchedStarTree_branch]
    push_cast
    ring
  rw [hsum, ← Finset.mul_sum]

/-- Exact Zagreb-difference identity $M_2 - M_1 + |E| = (D - 1)\sum_{i=1}^D r_i$ on
`branchedStarTree D r`. -/
theorem secondZagrebIndex_sub_firstZagrebIndex_branchedStarTree (D : ℕ) (r : Fin D → ℕ) :
    (branchedStarTree D r).secondZagrebIndex - (branchedStarTree D r).firstZagrebIndex +
        ((D : ℝ) + ∑ i : Fin D, (r i : ℝ)) =
      ((D : ℝ) - 1) * ∑ i : Fin D, (r i : ℝ) := by
  have hedge :
      ((#(branchedStarTree D r).edgeFinset : ℕ) : ℝ) = (D : ℝ) + ∑ i : Fin D, (r i : ℝ) := by
    rw [card_edgeFinset_branchedStarTree]
    push_cast
    rfl
  rw [← hedge, ← (branchedStarTree D r).reducedSecondZagrebIndex_eq,
    reducedSecondZagrebIndex_branchedStarTree]

/-- Exact second Zagreb index of `branchedStarTree D r`:
$M_2(T(r_1, \dots, r_D)) = D \sum_{i=1}^D (r_i + 1) + \sum_{i=1}^D r_i (r_i + 1)$. -/
theorem secondZagrebIndex_branchedStarTree (D : ℕ) (r : Fin D → ℕ) :
    (branchedStarTree D r).secondZagrebIndex =
      (D : ℝ) * (∑ i : Fin D, ((r i : ℝ) + 1)) +
        ∑ i : Fin D, (r i : ℝ) * ((r i : ℝ) + 1) := by
  have hdiff := secondZagrebIndex_sub_firstZagrebIndex_branchedStarTree D r
  rw [firstZagrebIndex_branchedStarTree] at hdiff
  have hsq :
      (∑ i : Fin D, ((r i : ℝ) + 1) ^ 2) =
        (∑ i : Fin D, (r i : ℝ) * ((r i : ℝ) + 1)) + ∑ i : Fin D, (r i : ℝ) + (D : ℝ) := by
    have hcongr :
        (∑ i : Fin D, ((r i : ℝ) + 1) ^ 2) =
          ∑ i : Fin D, ((r i : ℝ) * ((r i : ℝ) + 1) + (r i : ℝ) + 1) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hmul :
      (D : ℝ) * (∑ i : Fin D, ((r i : ℝ) + 1)) =
        (D : ℝ) * (∑ i : Fin D, (r i : ℝ)) + (D : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  linarith

/-! ### 3. Exact Pairwise Distances and Diameter Evaluations -/

private lemma dist_eq_length_of_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : G.dist u v = p.length := by
  obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist u v
  have : Subsingleton (G.Path u v) := hG.isAcyclic.subsingleton_path u v
  have hpq : (⟨p, hp⟩ : G.Path u v) = ⟨q, hq⟩ := Subsingleton.elim _ _
  rw [← hlen, congrArg Walk.length (Subtype.ext_iff.mp hpq).symm]

/-- Distance `1` between the center `none` and any branch vertex `some ⟨i, none⟩`. -/
theorem dist_branchedStarTree_center_branch (D : ℕ) (r : Fin D → ℕ) (i : Fin D) :
    (branchedStarTree D r).dist none (some ⟨i, none⟩) = 1 :=
  dist_eq_one_iff_adj.mpr (branchedStarTree_adj_center_branch D r i)

/-- Distance `2` between the center `none` and any attached leaf `some ⟨i, some j⟩`. -/
theorem dist_branchedStarTree_center_leaf (D : ℕ) (r : Fin D → ℕ) (i : Fin D)
    (j : Fin (r i)) :
    (branchedStarTree D r).dist none (some ⟨i, some j⟩) = 2 := by
  let p : (branchedStarTree D r).Walk none (some ⟨i, some j⟩) :=
    Walk.cons (branchedStarTree_adj_center_branch D r i)
      (Walk.cons (branchedStarTree_adj_branch_leaf D r i j) Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p]
  exact dist_eq_length_of_isPath (isTree_branchedStarTree D r) hp

/-- Distance `2` between two distinct branch vertices `some ⟨i₁, none⟩` and `some ⟨i₂, none⟩`. -/
theorem dist_branchedStarTree_branch_branch_of_ne (D : ℕ) (r : Fin D → ℕ) {i₁ i₂ : Fin D}
    (hne : i₁ ≠ i₂) :
    (branchedStarTree D r).dist (some ⟨i₁, none⟩) (some ⟨i₂, none⟩) = 2 := by
  let p : (branchedStarTree D r).Walk (some ⟨i₁, none⟩) (some ⟨i₂, none⟩) :=
    Walk.cons (branchedStarTree_adj_center_branch D r i₁).symm
      (Walk.cons (branchedStarTree_adj_center_branch D r i₂) Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hne]
  exact dist_eq_length_of_isPath (isTree_branchedStarTree D r) hp

/-- Distance `1` between a branch vertex `some ⟨i, none⟩` and any of its own leaves
`some ⟨i, some j⟩`. -/
theorem dist_branchedStarTree_branch_leaf_self (D : ℕ) (r : Fin D → ℕ) (i : Fin D)
    (j : Fin (r i)) :
    (branchedStarTree D r).dist (some ⟨i, none⟩) (some ⟨i, some j⟩) = 1 :=
  dist_eq_one_iff_adj.mpr (branchedStarTree_adj_branch_leaf D r i j)

/-- Distance `3` between a branch vertex `some ⟨i₁, none⟩` and a leaf `some ⟨i₂, some j₂⟩` on a
distinct branch `i₁ ≠ i₂`. -/
theorem dist_branchedStarTree_branch_leaf_of_ne (D : ℕ) (r : Fin D → ℕ) {i₁ i₂ : Fin D}
    (hne : i₁ ≠ i₂) (j₂ : Fin (r i₂)) :
    (branchedStarTree D r).dist (some ⟨i₁, none⟩) (some ⟨i₂, some j₂⟩) = 3 := by
  let p : (branchedStarTree D r).Walk (some ⟨i₁, none⟩) (some ⟨i₂, some j₂⟩) :=
    Walk.cons (branchedStarTree_adj_center_branch D r i₁).symm
      (Walk.cons (branchedStarTree_adj_center_branch D r i₂)
        (Walk.cons (branchedStarTree_adj_branch_leaf D r i₂ j₂) Walk.nil))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hne]
  exact dist_eq_length_of_isPath (isTree_branchedStarTree D r) hp

/-- Distance `2` between two distinct leaves `some ⟨i, some j₁⟩` and `some ⟨i, some j₂⟩` attached
to the same branch vertex `some ⟨i, none⟩`. -/
theorem dist_branchedStarTree_leaf_leaf_same_of_ne (D : ℕ) (r : Fin D → ℕ) (i : Fin D)
    {j₁ j₂ : Fin (r i)} (hne : j₁ ≠ j₂) :
    (branchedStarTree D r).dist (some ⟨i, some j₁⟩) (some ⟨i, some j₂⟩) = 2 := by
  let p : (branchedStarTree D r).Walk (some ⟨i, some j₁⟩) (some ⟨i, some j₂⟩) :=
    Walk.cons (branchedStarTree_adj_branch_leaf D r i j₁).symm
      (Walk.cons (branchedStarTree_adj_branch_leaf D r i j₂) Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hne]
  exact dist_eq_length_of_isPath (isTree_branchedStarTree D r) hp

/-- Distance `4` between two leaves `some ⟨i₁, some j₁⟩` and `some ⟨i₂, some j₂⟩` attached to
distinct branch vertices `i₁ ≠ i₂`. -/
theorem dist_branchedStarTree_leaf_leaf_of_ne (D : ℕ) (r : Fin D → ℕ) {i₁ i₂ : Fin D}
    (hne : i₁ ≠ i₂) (j₁ : Fin (r i₁)) (j₂ : Fin (r i₂)) :
    (branchedStarTree D r).dist (some ⟨i₁, some j₁⟩) (some ⟨i₂, some j₂⟩) = 4 := by
  let p : (branchedStarTree D r).Walk (some ⟨i₁, some j₁⟩) (some ⟨i₂, some j₂⟩) :=
    Walk.cons (branchedStarTree_adj_branch_leaf D r i₁ j₁).symm
      (Walk.cons (branchedStarTree_adj_center_branch D r i₁).symm
        (Walk.cons (branchedStarTree_adj_center_branch D r i₂)
          (Walk.cons (branchedStarTree_adj_branch_leaf D r i₂ j₂) Walk.nil)))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    have hll : (some ⟨i₁, some j₁⟩ : BranchedStarVert D r) ≠ some ⟨i₂, some j₂⟩ := by
      intro h
      exact hne (Sigma.mk.inj (Option.some.inj h)).1
    have hlb2 : (some ⟨i₁, some j₁⟩ : BranchedStarVert D r) ≠ some ⟨i₂, none⟩ :=
      (some_branch_ne_some_leaf i₂ i₁ j₁).symm
    simp [p, hne, hll, hlb2]
  exact dist_eq_length_of_isPath (isTree_branchedStarTree D r) hp

/-- Every pair of vertices in `branchedStarTree D r` has distance at most `4`. -/
theorem dist_branchedStarTree_le_four (D : ℕ) (r : Fin D → ℕ)
    (u v : BranchedStarVert D r) :
    (branchedStarTree D r).dist u v ≤ 4 := by
  rcases u with _ | ⟨i₁, _ | j₁⟩ <;> rcases v with _ | ⟨i₂, _ | j₂⟩
  · simp
  · rw [dist_branchedStarTree_center_branch]; omega
  · rw [dist_branchedStarTree_center_leaf]; omega
  · rw [dist_comm, dist_branchedStarTree_center_branch]; omega
  · by_cases h : i₁ = i₂
    · subst h; simp
    · rw [dist_branchedStarTree_branch_branch_of_ne D r h]; omega
  · by_cases h : i₁ = i₂
    · subst h; rw [dist_branchedStarTree_branch_leaf_self]; omega
    · rw [dist_branchedStarTree_branch_leaf_of_ne D r h j₂]; omega
  · rw [dist_comm, dist_branchedStarTree_center_leaf]; omega
  · by_cases h : i₁ = i₂
    · subst h; rw [dist_comm, dist_branchedStarTree_branch_leaf_self]; omega
    · rw [dist_comm, dist_branchedStarTree_branch_leaf_of_ne D r (Ne.symm h) j₁]; omega
  · by_cases h : i₁ = i₂
    · subst h
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · rw [dist_branchedStarTree_leaf_leaf_same_of_ne D r i₁ hj]; omega
    · rw [dist_branchedStarTree_leaf_leaf_of_ne D r h j₁ j₂]

/-- When all branches after the first have zero attached leaves (`∀ i, 0 < i.1 → r i = 0`), every
pair of vertices in `branchedStarTree D r` has distance at most `3`. -/
theorem dist_branchedStarTree_le_three_of_forall_pos_eq_zero {D : ℕ} {r : Fin D → ℕ}
    (hr_zero : ∀ i : Fin D, 0 < i.1 → r i = 0) (u v : BranchedStarVert D r) :
    (branchedStarTree D r).dist u v ≤ 3 := by
  rcases u with _ | ⟨i₁, _ | j₁⟩ <;> rcases v with _ | ⟨i₂, _ | j₂⟩
  · simp
  · rw [dist_branchedStarTree_center_branch]; omega
  · rw [dist_branchedStarTree_center_leaf]; omega
  · rw [dist_comm, dist_branchedStarTree_center_branch]; omega
  · by_cases h : i₁ = i₂
    · subst h; simp
    · rw [dist_branchedStarTree_branch_branch_of_ne D r h]; omega
  · by_cases h : i₁ = i₂
    · subst h; rw [dist_branchedStarTree_branch_leaf_self]; omega
    · rw [dist_branchedStarTree_branch_leaf_of_ne D r h j₂]
  · rw [dist_comm, dist_branchedStarTree_center_leaf]; omega
  · by_cases h : i₁ = i₂
    · subst h; rw [dist_comm, dist_branchedStarTree_branch_leaf_self]; omega
    · rw [dist_comm, dist_branchedStarTree_branch_leaf_of_ne D r (Ne.symm h) j₁]
  · by_cases h : i₁ = i₂
    · subst h
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · rw [dist_branchedStarTree_leaf_leaf_same_of_ne D r i₁ hj]; omega
    · exfalso
      have hpos : 0 < i₁.1 ∨ 0 < i₂.1 := by
        have hval : i₁.1 ≠ i₂.1 := fun hv ↦ h (Fin.ext hv)
        omega
      rcases hpos with hi₁ | hi₂
      · exact (hr_zero i₁ hi₁ ▸ j₁).elim0
      · exact (hr_zero i₂ hi₂ ▸ j₂).elim0

/-- When $2 \le D$ and every branch has zero attached leaves (`∀ i, r i = 0`), the branched-star
tree is a star on $D + 1 \ge 3$ vertices and has diameter `2`. -/
theorem diam_branchedStarTree_eq_two {D : ℕ} (hD : 2 ≤ D) {r : Fin D → ℕ}
    (hr : ∀ i : Fin D, r i = 0) :
    (branchedStarTree D r).diam = 2 := by
  have hediam : (branchedStarTree D r).ediam ≠ ⊤ :=
    (connected_iff_ediam_ne_top (G := branchedStarTree D r)).mp (connected_branchedStarTree D r)
  apply Nat.le_antisymm
  · obtain ⟨u, v, huv⟩ := (branchedStarTree D r).exists_dist_eq_diam
    rw [← huv]
    rcases u with _ | ⟨i₁, _ | j₁⟩ <;> rcases v with _ | ⟨i₂, _ | j₂⟩
    · simp
    · rw [dist_branchedStarTree_center_branch]; omega
    · exact (hr i₂ ▸ j₂).elim0
    · rw [dist_comm, dist_branchedStarTree_center_branch]; omega
    · by_cases h : i₁ = i₂
      · subst h; simp
      · rw [dist_branchedStarTree_branch_branch_of_ne D r h]
    · exact (hr i₂ ▸ j₂).elim0
    · exact (hr i₁ ▸ j₁).elim0
    · exact (hr i₁ ▸ j₁).elim0
    · exact (hr i₁ ▸ j₁).elim0
  · have hd :
        (branchedStarTree D r).dist
          (some ⟨⟨0, by omega⟩, none⟩) (some ⟨⟨1, by omega⟩, none⟩) = 2 :=
      dist_branchedStarTree_branch_branch_of_ne D r fun h ↦ by
        have := congrArg Fin.val h
        dsimp at this
        omega
    rw [← hd]
    exact dist_le_diam hediam

/-- Furtula–Gutman–Ediz diameter `3` evaluation: for $2 \le D$, $r_1 > 0$, and
$r_2 = \dots = r_D = 0$, `branchedStarTree D r` is a bistar tree and has diameter `3`. -/
theorem diam_branchedStarTree_eq_three {D : ℕ} (hD : 2 ≤ D) {r : Fin D → ℕ}
    (hr0 : 0 < r ⟨0, by omega⟩) (hr_zero : ∀ i : Fin D, 0 < i.1 → r i = 0) :
    (branchedStarTree D r).diam = 3 := by
  have hediam : (branchedStarTree D r).ediam ≠ ⊤ :=
    (connected_iff_ediam_ne_top (G := branchedStarTree D r)).mp (connected_branchedStarTree D r)
  apply Nat.le_antisymm
  · obtain ⟨u, v, huv⟩ := (branchedStarTree D r).exists_dist_eq_diam
    rw [← huv]
    exact dist_branchedStarTree_le_three_of_forall_pos_eq_zero hr_zero u v
  · have hne : (⟨1, by omega⟩ : Fin D) ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h
      dsimp at this
      omega
    have hd :
        (branchedStarTree D r).dist
          (some ⟨⟨1, by omega⟩, none⟩) (some ⟨⟨0, by omega⟩, some ⟨0, hr0⟩⟩) = 3 :=
      dist_branchedStarTree_branch_leaf_of_ne D r hne ⟨0, hr0⟩
    rw [← hd]
    exact dist_le_diam hediam

/-- Furtula–Gutman–Ediz diameter `4` evaluation: for $2 \le D$ with $r_1 > 0$ and $r_2 > 0$,
`branchedStarTree D r` has leaves on at least two distinct branches and therefore diameter `4`. -/
theorem diam_branchedStarTree_eq_four {D : ℕ} (hD : 2 ≤ D) {r : Fin D → ℕ}
    (hr0 : 0 < r ⟨0, by omega⟩) (hr1 : 0 < r ⟨1, by omega⟩) :
    (branchedStarTree D r).diam = 4 := by
  have hediam : (branchedStarTree D r).ediam ≠ ⊤ :=
    (connected_iff_ediam_ne_top (G := branchedStarTree D r)).mp (connected_branchedStarTree D r)
  apply Nat.le_antisymm
  · obtain ⟨u, v, huv⟩ := (branchedStarTree D r).exists_dist_eq_diam
    rw [← huv]
    exact dist_branchedStarTree_le_four D r u v
  · have hne : (⟨0, by omega⟩ : Fin D) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h
      dsimp at this
      omega
    have hd :
        (branchedStarTree D r).dist
          (some ⟨⟨0, by omega⟩, some ⟨0, hr0⟩⟩) (some ⟨⟨1, by omega⟩, some ⟨0, hr1⟩⟩) = 4 :=
      dist_branchedStarTree_leaf_leaf_of_ne D r hne ⟨0, hr0⟩ ⟨0, hr1⟩
    rw [← hd]
    exact dist_le_diam hediam

/-! ### 4. Isomorphism-Invariant $T(n, D)$ Family Properties and $(10, 4)$ Witnesses -/

private lemma iso_ediam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.ediam = H.ediam := by
  rw [ediam_def, ediam_def, ← (Equiv.prodCongr e.toEquiv e.toEquiv).iSup_comp]
  exact iSup_congr fun p ↦ (e.edist_eq p.1 p.2).symm

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam := by
  rw [diam_def, diam_def, ← ediam_def, ← ediam_def, iso_ediam_eq e]

/-- Any finite graph `G` in $T(n, D)$ (`InBranchedStarFamily n D r G`) has `n` vertices. -/
theorem InBranchedStarFamily.card_eq {V : Type*} [Fintype V] {n D : ℕ} {r : Fin D → ℕ}
    {G : SimpleGraph V} (hG : InBranchedStarFamily n D r G) :
    Fintype.card V = n := by
  obtain ⟨_, _, _, hn, ⟨e⟩⟩ := hG
  rw [Fintype.card_congr e.toEquiv, card_branchedStarVert, ← hn]

/-- Any graph `G` in $T(n, D)$ is a tree. -/
theorem InBranchedStarFamily.isTree {V : Type*} {n D : ℕ} {r : Fin D → ℕ}
    {G : SimpleGraph V} (hG : InBranchedStarFamily n D r G) :
    G.IsTree := by
  obtain ⟨_, _, _, _, ⟨e⟩⟩ := hG
  exact e.isTree_iff.mpr (isTree_branchedStarTree D r)

/-- Any graph `G` in $T(n, D)$ is connected. -/
theorem InBranchedStarFamily.connected {V : Type*} {n D : ℕ} {r : Fin D → ℕ}
    {G : SimpleGraph V} (hG : InBranchedStarFamily n D r G) :
    G.Connected :=
  hG.isTree.connected

/-- Any graph `G` in $T(n, D)$ is acyclic. -/
theorem InBranchedStarFamily.isAcyclic {V : Type*} {n D : ℕ} {r : Fin D → ℕ}
    {G : SimpleGraph V} (hG : InBranchedStarFamily n D r G) :
    G.IsAcyclic :=
  hG.isTree.isAcyclic

/-- Any finite graph `G` in $T(n, D)$ has `n - 1` edges. -/
theorem InBranchedStarFamily.card_edgeFinset {V : Type*} [Fintype V] {n D : ℕ} {r : Fin D → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : InBranchedStarFamily n D r G) :
    #G.edgeFinset = n - 1 := by
  have hc := hG.isTree.card_edgeFinset
  rw [hG.card_eq] at hc
  omega

/-- For any finite graph `G` in $T(n, D)$, its reduced second Zagreb index satisfies
$RM_2(G) = (D - 1)(n - D - 1)$. -/
theorem InBranchedStarFamily.reducedSecondZagrebIndex_eq {V : Type*} [Fintype V] {n D : ℕ}
    {r : Fin D → ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : InBranchedStarFamily n D r G) :
    G.reducedSecondZagrebIndex = ((D : ℝ) - 1) * ((n : ℝ) - (D : ℝ) - 1) := by
  obtain ⟨_, _, _, hn, ⟨e⟩⟩ := hG
  have hsum : (∑ i : Fin D, (r i : ℝ)) = (n : ℝ) - (D : ℝ) - 1 := by
    have hnr : (n : ℝ) = 1 + (D : ℝ) + ∑ i : Fin D, (r i : ℝ) := by exact_mod_cast hn
    linarith
  rw [e.reducedSecondZagrebIndex_eq, reducedSecondZagrebIndex_branchedStarTree, hsum]

/-- For any finite graph `G` in $T(n, D)$,
$M_2(G) - M_1(G) + (n - 1) = (D - 1)(n - D - 1)$. -/
theorem InBranchedStarFamily.secondZagrebIndex_sub_firstZagrebIndex_add {V : Type*} [Fintype V]
    {n D : ℕ} {r : Fin D → ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : InBranchedStarFamily n D r G) :
    G.secondZagrebIndex - G.firstZagrebIndex + ((n : ℝ) - 1) =
      ((D : ℝ) - 1) * ((n : ℝ) - (D : ℝ) - 1) := by
  have hn1 : 1 ≤ n := by
    obtain ⟨hD, hDn, _, _, _⟩ := hG
    omega
  have hedge : (#G.edgeFinset : ℝ) = (n : ℝ) - 1 := by
    rw [hG.card_edgeFinset, Nat.cast_sub hn1, Nat.cast_one]
  rw [← hedge, ← G.reducedSecondZagrebIndex_eq, hG.reducedSecondZagrebIndex_eq]

/-- For any graph `G` in $T(n, D)$ with $D + 1 < n$ and $r_2 = \dots = r_D = 0$, the first branch
necessarily carries $r_1 = n - D - 1 > 0$ leaves and `G.diam = 3`. -/
theorem InBranchedStarFamily.diam_eq_three {V : Type*} {n D : ℕ} {r : Fin D → ℕ}
    {G : SimpleGraph V} (hG : InBranchedStarFamily n D r G) (hn : D + 1 < n)
    (hr_zero : ∀ i : Fin D, 0 < i.1 → r i = 0) :
    G.diam = 3 := by
  obtain ⟨hD, _, _, hsum, ⟨e⟩⟩ := hG
  have hr0 : 0 < r ⟨0, by omega⟩ := by
    by_contra hle
    have h0 : r ⟨0, by omega⟩ = 0 := by omega
    have hall : ∀ i : Fin D, r i = 0 := fun i ↦ by
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0, h0]
      · exact hr_zero i (by omega)
    have hsum0 : ∑ i : Fin D, r i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    omega
  rw [iso_diam_eq e]
  exact diam_branchedStarTree_eq_three hD hr0 hr_zero

/-- For any graph `G` in $T(n, D)$ with $r_2 > 0$ (hence $r_1 \ge r_2 > 0$ by antitonicity),
`G.diam = 4`. -/
theorem InBranchedStarFamily.diam_eq_four {V : Type*} {n D : ℕ} {r : Fin D → ℕ}
    {G : SimpleGraph V} (hG : InBranchedStarFamily n D r G)
    (hr1 : 0 < r ⟨1, by have := hG.1; omega⟩) :
    G.diam = 4 := by
  obtain ⟨hD, _, hanti, _, ⟨e⟩⟩ := hG
  have hr0 : 0 < r ⟨0, by omega⟩ :=
    lt_of_lt_of_le hr1 (hanti (show (⟨0, by omega⟩ : Fin D) ≤ ⟨1, by omega⟩ by simp))
  rw [iso_diam_eq e]
  exact diam_branchedStarTree_eq_four hD hr0 hr1

/-- Concrete intended-domain witness in $T(10, 4)$ with $r = (5, 0, 0, 0)$ (bistar graph). -/
theorem inBranchedStarFamily_ten_four_bistar :
    InBranchedStarFamily 10 4 ![5, 0, 0, 0] (branchedStarTree 4 ![5, 0, 0, 0]) := by
  refine ⟨by omega, by omega, ?_, ?_, ⟨Iso.refl⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · decide

/-- Exact diameter `3` of the $(n, D) = (10, 4)$ bistar witness
`branchedStarTree 4 ![5, 0, 0, 0]`. -/
theorem diam_branchedStarTree_four_five_zero :
    (branchedStarTree 4 ![5, 0, 0, 0]).diam = 3 := by
  refine inBranchedStarFamily_ten_four_bistar.diam_eq_three (by omega) fun i hi ↦ ?_
  fin_cases i <;> simp at hi ⊢

/-- Exact first Zagreb index `60` of `branchedStarTree 4 ![5, 0, 0, 0]`. -/
theorem firstZagrebIndex_branchedStarTree_four_five_zero :
    (branchedStarTree 4 ![5, 0, 0, 0]).firstZagrebIndex = 60 := by
  rw [firstZagrebIndex_branchedStarTree, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num

/-- Concrete intended-domain witness in $T(10, 4)$ with $r = (4, 1, 0, 0)$ (two active branches).
-/
theorem inBranchedStarFamily_ten_four_two_branch :
    InBranchedStarFamily 10 4 ![4, 1, 0, 0] (branchedStarTree 4 ![4, 1, 0, 0]) := by
  refine ⟨by omega, by omega, ?_, ?_, ⟨Iso.refl⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · decide

/-- Exact diameter `4` of the $(n, D) = (10, 4)$ witness `branchedStarTree 4 ![4, 1, 0, 0]`. -/
theorem diam_branchedStarTree_four_four_one :
    (branchedStarTree 4 ![4, 1, 0, 0]).diam = 4 :=
  inBranchedStarFamily_ten_four_two_branch.diam_eq_four (by simp)

/-- Exact first Zagreb index `52` of `branchedStarTree 4 ![4, 1, 0, 0]`. -/
theorem firstZagrebIndex_branchedStarTree_four_four_one :
    (branchedStarTree 4 ![4, 1, 0, 0]).firstZagrebIndex = 52 := by
  rw [firstZagrebIndex_branchedStarTree, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num

end Papers.arxiv_2505_24707
