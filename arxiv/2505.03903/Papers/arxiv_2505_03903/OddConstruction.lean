module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Felix Christian Clemen, Jonathan
   A. Noel, "Maximizing Alternating Paths via Entropy", arXiv:2505.03903,
   https://arxiv.org/abs/2505.03903v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03903.Basic
public import Papers.arxiv_2505_03903.Sequences
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2505_03903.PathEntropy
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Forest Construction and Covering Homomorphism for Odd Alternating Paths

This module constructs the parameterized red/blue edge-colored forest `seqForest k x y z` built
from an odd alternating path `altPath (2 * k + 1)` by attaching pendant red and blue leaves,
disjoint red and blue edges, and pendant two-edge red-blue and blue-blue paths with multiplicities
governed by integer-indexed sequences `x`, `y`, `z`. Specializing to `seqX k`, `seqY k`, `seqZ k`
yields the canonical odd forest `oddForest k` together with its unique path-fixing color-preserving
covering homomorphism onto `altPath (2 * k + 1)`, uniform vertex and edge fiber multiplicities,
exact red/blue/total edge counts, the five-edge example `h5FigureForest`, and the entropy-based
lower bound on `homDensity (oddForest k) G`.

## Main declarations

- `SeqForestVert`, `seqForest`, `seqForest_isAcyclic`: parameterized forest vertex type, red/blue
  edge-colored simple graph, and acyclicity proof.
- `seqForest_redEdgeCount`, `seqForest_blueEdgeCount`, `seqForest_edgeCount`: exact edge-count
  formulas for `seqForest k x y z`.
- `seqForestCoverHom`, `seqForestCoverHom_unique`: canonical covering homomorphism onto
  `altPath (2 * k + 1)` under boundary vanishing conditions and its uniqueness.
- `OddForestVert`, `oddForest`, `oddForest_isAcyclic`, `oddCoverMult`, `oddForestCoverHom`,
  `oddForestCoverHom_unique`: canonical odd-path forest specialization and uniform covering map.
- `oddForest_coversVertex`, `oddForest_coversEdge`, `oddForest_edgeCount`,
  `oddForest_redEdgeCount`, `oddForest_blueEdgeCount`, `oddForest_red_blue_ratio`,
  `altPath_edgeCount_lt_oddForest`: uniform covering multiplicities and edge-count identities.
- `homDensity_altPath_le_oddForest`: homomorphism density lower bound relating `altPath (2 * k + 1)`
  and `oddForest k`.
- `h5FigureForest`, `h5FigureForest_isAcyclic`, `h5FigureForest_coversVertex`,
  `h5FigureForest_coversEdge`: concrete `k = 2` forest instance with uniform multiplicity `76`.

## Source correspondence

In `SemiInducibility.tex` (`arXiv:2505.03903v1`, `arXiv:2505.03903`):
- `\label{fig:H5}`: `h5SeqX`, `h5SeqY`, `h5SeqZ`, `h5FigureForest`, `h5FigureForest_isAcyclic`,
  `h5FigureForest_coversVertex`, `h5FigureForest_coversEdge`.
- Proof of `\label{lem:key}` (construction of $H_{2k+1}$, uniqueness and uniform multiplicity of
  $\varphi : H_{2k+1} \to P_{2k+1}^A$, and `\eqref{eq:PH}`): `SeqForestVert`, `seqForest`,
  `oddForest`, `oddForest_isAcyclic`, `oddForestCoverHom`, `oddForestCoverHom_unique`,
  `oddForest_coversVertex`, `oddForest_coversEdge`, `oddForest_red_blue_ratio`,
  `homDensity_altPath_le_oddForest`.

All results in this module are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2505_03903

/-! ### Parameterized forest vertex type and finite cardinality -/

/-- Vertex type of the parameterized forest template built over `altPath (2 * k + 1)` from
multiplicity sequences `x`, `y`, `z : ℤ → ℕ`. -/
inductive SeqForestVert (k : ℕ) (x y z : ℤ → ℕ) : Type
  | path (j : Fin (2 * k + 2))
  | leafR (j : Fin (2 * k + 2)) (r : Fin ((k + 1) * x j.val))
  | leafB (j : Fin (2 * k + 2)) (r : Fin (k * x j.val))
  | isoMinus (j : Fin (2 * k + 1)) (r : Fin ((k + 1) * y j.val))
  | isoPlus (j : Fin (2 * k + 1)) (r : Fin ((k + 1) * y j.val))
  | twoR (j : Fin (2 * k + 2)) (r : Fin ((k + 1) * z j.val))
  | twoRB (j : Fin (2 * k + 2)) (r : Fin ((k + 1) * z j.val))
  | twoB (j : Fin (2 * k + 2)) (r : Fin (k * z j.val))
  | twoBB (j : Fin (2 * k + 2)) (r : Fin (k * z j.val))
  deriving DecidableEq

instance instNonemptySeqForestVert (k : ℕ) (x y z : ℤ → ℕ) :
    Nonempty (SeqForestVert k x y z) :=
  ⟨.path 0⟩

/-- Sum-of-sigmas normal form of `SeqForestVert k x y z` used for finite cardinality and fiber
computations. -/
abbrev SeqForestVertRaw (k : ℕ) (x y z : ℤ → ℕ) : Type :=
  Fin (2 * k + 2) ⊕
    ((j : Fin (2 * k + 2)) × Fin ((k + 1) * x j.val)) ⊕
    ((j : Fin (2 * k + 2)) × Fin (k * x j.val)) ⊕
    ((j : Fin (2 * k + 1)) × Fin ((k + 1) * y j.val)) ⊕
    ((j : Fin (2 * k + 1)) × Fin ((k + 1) * y j.val)) ⊕
    ((j : Fin (2 * k + 2)) × Fin ((k + 1) * z j.val)) ⊕
    ((j : Fin (2 * k + 2)) × Fin ((k + 1) * z j.val)) ⊕
    ((j : Fin (2 * k + 2)) × Fin (k * z j.val)) ⊕
    ((j : Fin (2 * k + 2)) × Fin (k * z j.val))

/-- Equivalence between `SeqForestVert k x y z` and `SeqForestVertRaw k x y z`. -/
def seqForestVertEquivRaw (k : ℕ) (x y z : ℤ → ℕ) :
    SeqForestVert k x y z ≃ SeqForestVertRaw k x y z where
  toFun
    | .path j => .inl j | .leafR j r => .inr (.inl ⟨j, r⟩)
    | .leafB j r => .inr (.inr (.inl ⟨j, r⟩))
    | .isoMinus j r => .inr (.inr (.inr (.inl ⟨j, r⟩)))
    | .isoPlus j r => .inr (.inr (.inr (.inr (.inl ⟨j, r⟩))))
    | .twoR j r => .inr (.inr (.inr (.inr (.inr (.inl ⟨j, r⟩)))))
    | .twoRB j r => .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, r⟩))))))
    | .twoB j r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, r⟩)))))))
    | .twoBB j r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j, r⟩)))))))
  invFun
    | .inl j => .path j | .inr (.inl ⟨j, r⟩) => .leafR j r
    | .inr (.inr (.inl ⟨j, r⟩)) => .leafB j r
    | .inr (.inr (.inr (.inl ⟨j, r⟩))) => .isoMinus j r
    | .inr (.inr (.inr (.inr (.inl ⟨j, r⟩)))) => .isoPlus j r
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨j, r⟩))))) => .twoR j r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, r⟩)))))) => .twoRB j r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, r⟩))))))) => .twoB j r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j, r⟩))))))) => .twoBB j r
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with j | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ <;> rfl

instance instFintypeSeqForestVert (k : ℕ) (x y z : ℤ → ℕ) :
    Fintype (SeqForestVert k x y z) :=
  Fintype.ofEquiv (SeqForestVertRaw k x y z) (seqForestVertEquivRaw k x y z).symm

/-- Explicit vertex count formula for `SeqForestVert k x y z`. -/
theorem card_seqForestVert (k : ℕ) (x y z : ℤ → ℕ) :
    Fintype.card (SeqForestVert k x y z) =
      (2 * k + 2) + (∑ j : Fin (2 * k + 2), (k + 1) * x j.val) +
        (∑ j : Fin (2 * k + 2), k * x j.val) +
        2 * (∑ j : Fin (2 * k + 1), (k + 1) * y j.val) +
        2 * (∑ j : Fin (2 * k + 2), (k + 1) * z j.val) +
        2 * (∑ j : Fin (2 * k + 2), k * z j.val) := by
  rw [Fintype.card_congr (seqForestVertEquivRaw k x y z)]
  simp only [SeqForestVertRaw, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; ring

/-! ### Parameterized red/blue edge-colored forest and acyclicity -/

/-- Symmetric red adjacency relation on `SeqForestVert k x y z`. -/
@[expose] def seqForestRedAdj (k : ℕ) (x y z : ℤ → ℕ) :
    SeqForestVert k x y z → SeqForestVert k x y z → Prop
  | .path u, .path v => (altPath (2 * k + 1)).redGraph.Adj u v
  | .path j, .leafR j' _ | .leafR j' _, .path j => j = j'
  | .isoMinus j r, .isoPlus j' r' | .isoPlus j' r', .isoMinus j r =>
      j = j' ∧ r.val = r'.val ∧ Even j.val
  | .path j, .twoR j' _ | .twoR j' _, .path j => j = j'
  | _, _ => False

/-- Symmetric blue adjacency relation on `SeqForestVert k x y z`. -/
@[expose] def seqForestBlueAdj (k : ℕ) (x y z : ℤ → ℕ) :
    SeqForestVert k x y z → SeqForestVert k x y z → Prop
  | .path u, .path v => (altPath (2 * k + 1)).blueGraph.Adj u v
  | .path j, .leafB j' _ | .leafB j' _, .path j => j = j'
  | .isoMinus j r, .isoPlus j' r' | .isoPlus j' r', .isoMinus j r =>
      j = j' ∧ r.val = r'.val ∧ Odd j.val
  | .twoR j r, .twoRB j' r' | .twoRB j' r', .twoR j r => j = j' ∧ r.val = r'.val
  | .path j, .twoB j' _ | .twoB j' _, .path j => j = j'
  | .twoB j r, .twoBB j' r' | .twoBB j' r', .twoB j r => j = j' ∧ r.val = r'.val
  | _, _ => False

instance instDecidableRelSeqForestRedAdj (k : ℕ) (x y z : ℤ → ℕ) :
    DecidableRel (seqForestRedAdj k x y z) := fun u v => by
  cases u <;> cases v <;> dsimp only [seqForestRedAdj]
  · exact decidable_of_iff _ altPath_redGraph_adj.symm
  all_goals exact inferInstance

instance instDecidableRelSeqForestBlueAdj (k : ℕ) (x y z : ℤ → ℕ) :
    DecidableRel (seqForestBlueAdj k x y z) := fun u v => by
  cases u <;> cases v <;> dsimp only [seqForestBlueAdj]
  · exact decidable_of_iff _ altPath_blueGraph_adj.symm
  all_goals exact inferInstance

private lemma seqForestRedAdj_symm {k : ℕ} {x y z : ℤ → ℕ} {u v : SeqForestVert k x y z}
    (h : seqForestRedAdj k x y z u v) : seqForestRedAdj k x y z v u := by
  cases u <;> cases v <;> dsimp only [seqForestRedAdj] at h ⊢
  all_goals first | exact h.symm | exact h

private lemma seqForestBlueAdj_symm {k : ℕ} {x y z : ℤ → ℕ} {u v : SeqForestVert k x y z}
    (h : seqForestBlueAdj k x y z u v) : seqForestBlueAdj k x y z v u := by
  cases u <;> cases v <;> dsimp only [seqForestBlueAdj] at h ⊢
  all_goals first | exact h.symm | exact h

private lemma seqForestRedAdj_irrefl {k : ℕ} {x y z : ℤ → ℕ} (v : SeqForestVert k x y z) :
    ¬ seqForestRedAdj k x y z v v := by
  cases v <;> dsimp only [seqForestRedAdj]
  · exact SimpleGraph.irrefl _
  all_goals exact not_false

private lemma seqForestBlueAdj_irrefl {k : ℕ} {x y z : ℤ → ℕ} (v : SeqForestVert k x y z) :
    ¬ seqForestBlueAdj k x y z v v := by
  cases v <;> dsimp only [seqForestBlueAdj]
  · exact SimpleGraph.irrefl _
  all_goals exact not_false

private lemma seqForestRedAdj_not_blueAdj {k : ℕ} {x y z : ℤ → ℕ} {u v : SeqForestVert k x y z}
    (hr : seqForestRedAdj k x y z u v) : ¬ seqForestBlueAdj k x y z u v := by
  cases u <;> cases v <;> dsimp only [seqForestRedAdj, seqForestBlueAdj] at hr ⊢
  all_goals try exact not_false
  · exact SimpleGraph.disjoint_left.mp (altPath (2 * k + 1)).disjoint_redGraph_blueGraph _ _ hr
  · rintro ⟨_, _, ho⟩; exact (Nat.not_even_iff_odd.mpr ho) hr.2.2
  · rintro ⟨_, _, ho⟩; exact (Nat.not_even_iff_odd.mpr ho) hr.2.2

/-- The parameterized red/blue edge-colored forest `seqForest k x y z`. -/
def seqForest (k : ℕ) (x y z : ℤ → ℕ) : EdgeColoredGraph (SeqForestVert k x y z) where
  graph :=
    { Adj := fun u v => seqForestRedAdj k x y z u v ∨ seqForestBlueAdj k x y z u v
      symm := ⟨fun _ _ h => Or.imp seqForestRedAdj_symm seqForestBlueAdj_symm h⟩
      loopless := ⟨fun v h => h.elim (seqForestRedAdj_irrefl v) (seqForestBlueAdj_irrefl v)⟩ }
  coloring := SimpleGraph.EdgeLabeling.mk
    (fun u v _ => if seqForestRedAdj k x y z u v then EdgeColor.red else EdgeColor.blue)
    (fun u v _ => by
      by_cases h : seqForestRedAdj k x y z u v
      · simp [h, seqForestRedAdj_symm h]
      · simp [h, show ¬ seqForestRedAdj k x y z v u from fun hvu => h (seqForestRedAdj_symm hvu)])

/-- Adjacency in `(seqForest k x y z).graph` holds iff either red or blue adjacency holds. -/
@[simp]
theorem seqForest_graph_adj {k : ℕ} {x y z : ℤ → ℕ} (u v : SeqForestVert k x y z) :
    (seqForest k x y z).graph.Adj u v ↔
      seqForestRedAdj k x y z u v ∨ seqForestBlueAdj k x y z u v := by rfl

/-- Red adjacency in `seqForest k x y z` agrees with `seqForestRedAdj`. -/
theorem seqForest_redGraph_adj {k : ℕ} {x y z : ℤ → ℕ} (u v : SeqForestVert k x y z) :
    (seqForest k x y z).redGraph.Adj u v ↔ seqForestRedAdj k x y z u v := by
  rw [EdgeColoredGraph.redGraph_adj]; constructor
  · rintro ⟨_, hcol⟩
    change (if seqForestRedAdj k x y z u v then EdgeColor.red else EdgeColor.blue) = _ at hcol
    by_cases hr : seqForestRedAdj k x y z u v
    · exact hr
    · simp [hr] at hcol
  · intro hr; refine ⟨Or.inl hr, ?_⟩
    change (if seqForestRedAdj k x y z u v then EdgeColor.red else EdgeColor.blue) = _
    simp [hr]

/-- Blue adjacency in `seqForest k x y z` agrees with `seqForestBlueAdj`. -/
theorem seqForest_blueGraph_adj {k : ℕ} {x y z : ℤ → ℕ} (u v : SeqForestVert k x y z) :
    (seqForest k x y z).blueGraph.Adj u v ↔ seqForestBlueAdj k x y z u v := by
  rw [EdgeColoredGraph.blueGraph_adj]; constructor
  · rintro ⟨hadj, hcol⟩
    change (if seqForestRedAdj k x y z u v then EdgeColor.red else EdgeColor.blue) = _ at hcol
    rcases hadj with hr | hb
    · simp [hr] at hcol
    · exact hb
  · intro hb; refine ⟨Or.inr hb, ?_⟩
    change (if seqForestRedAdj k x y z u v then EdgeColor.red else EdgeColor.blue) = _
    simp [show ¬ seqForestRedAdj k x y z u v from fun hr => seqForestRedAdj_not_blueAdj hr hb]

private def seqForestRank {k : ℕ} {x y z : ℤ → ℕ} : SeqForestVert k x y z → ℕ
  | .isoMinus _ _ => 0 | .isoPlus _ _ => 1 | .path j => j.val + 2
  | .leafR _ _ | .leafB _ _ | .twoR _ _ | .twoB _ _ => 2 * k + 4
  | .twoRB _ _ | .twoBB _ _ => 2 * k + 5

private lemma seqForest_path_parent {k : ℕ} {x y z : ℤ → ℕ}
    {j : Fin (2 * k + 2)} {u : SeqForestVert k x y z}
    (hu : (seqForest k x y z).graph.Adj (.path j) u)
    (hfu : seqForestRank u ≤ seqForestRank (.path j : SeqForestVert k x y z)) :
    ∃ ju : Fin (2 * k + 2), u = .path ju ∧ ju.val + 1 = j.val := by
  rw [seqForest_graph_adj] at hu; have hj := j.isLt
  cases u with
  | path ju =>
    dsimp only [seqForestRedAdj, seqForestBlueAdj, seqForestRank] at hu hfu
    have hadj : (altPath (2 * k + 1)).graph.Adj j ju :=
      hu.elim (fun hr => (altPath (2 * k + 1)).redGraph_le hr)
        (fun hb => (altPath (2 * k + 1)).blueGraph_le hb)
    rw [altPath_adj] at hadj; exact ⟨ju, rfl, by omega⟩
  | leafR _ _ | leafB _ _ | twoR _ _ | twoB _ _ => dsimp only [seqForestRank] at hfu; omega
  | isoMinus _ _ | isoPlus _ _ | twoRB _ _ | twoBB _ _ =>
    dsimp only [seqForestRedAdj, seqForestBlueAdj] at hu; nomatch hu

private def seqForestNonpathParentSpec {k : ℕ} {x y z : ℤ → ℕ}
    (v u : SeqForestVert k x y z) : Prop :=
  match v with
  | .path _ => True | .isoMinus _ _ => False | .isoPlus j r => u = .isoMinus j r
  | .leafR j _ | .leafB j _ | .twoR j _ | .twoB j _ => u = .path j
  | .twoRB j r => u = .twoR j r | .twoBB j r => u = .twoB j r

private lemma seqForest_nonpath_parent {k : ℕ} {x y z : ℤ → ℕ}
    {v u : SeqForestVert k x y z} (hu : (seqForest k x y z).graph.Adj v u)
    (hfu : seqForestRank u ≤ seqForestRank v) : seqForestNonpathParentSpec v u := by
  rw [seqForest_graph_adj] at hu
  cases v with
  | path _ => trivial
  | isoMinus _ _ =>
    cases u <;> dsimp only [seqForestRedAdj, seqForestBlueAdj, seqForestRank] at hu hfu
    all_goals first | omega | nomatch hu
  | isoPlus _ _ =>
    cases u with
    | isoMinus _ _ => rcases hu with ⟨rfl, hr, _⟩ | ⟨rfl, hr, _⟩ <;> exact congrArg _ (Fin.ext hr)
    | _ => dsimp only [seqForestRedAdj, seqForestBlueAdj] at hu; nomatch hu
  | leafR _ _ =>
    cases u with
    | path _ => exact hu.elim (congrArg _) False.elim
    | _ => dsimp only [seqForestRedAdj, seqForestBlueAdj] at hu; nomatch hu
  | leafB _ _ =>
    cases u with
    | path _ => exact hu.elim False.elim (congrArg _)
    | _ => dsimp only [seqForestRedAdj, seqForestBlueAdj] at hu; nomatch hu
  | twoR _ _ =>
    cases u with
    | path _ => exact hu.elim (congrArg _) False.elim
    | twoRB _ _ => dsimp only [seqForestRank] at hfu; omega
    | _ => dsimp only [seqForestRedAdj, seqForestBlueAdj] at hu; nomatch hu
  | twoB _ _ =>
    cases u with
    | path _ => exact hu.elim False.elim (congrArg _)
    | twoBB _ _ => dsimp only [seqForestRank] at hfu; omega
    | _ => dsimp only [seqForestRedAdj, seqForestBlueAdj] at hu; nomatch hu
  | twoRB _ _ =>
    cases u with
    | twoR _ _ => exact hu.elim False.elim fun ⟨rfl, hr⟩ => congrArg _ (Fin.ext hr)
    | _ => dsimp only [seqForestRedAdj, seqForestBlueAdj] at hu; nomatch hu
  | twoBB _ _ =>
    cases u with
    | twoB _ _ => exact hu.elim False.elim fun ⟨rfl, hr⟩ => congrArg _ (Fin.ext hr)
    | _ => dsimp only [seqForestRedAdj, seqForestBlueAdj] at hu; nomatch hu

private lemma seqForest_adj_parent_unique {k : ℕ} {x y z : ℤ → ℕ}
    {v u w : SeqForestVert k x y z}
    (hu : (seqForest k x y z).graph.Adj v u) (hw : (seqForest k x y z).graph.Adj v w)
    (hfu : seqForestRank u ≤ seqForestRank v) (hfw : seqForestRank w ≤ seqForestRank v) :
    u = w := by
  have hsu := seqForest_nonpath_parent hu hfu; have hsw := seqForest_nonpath_parent hw hfw
  cases v with
  | path _ =>
    obtain ⟨ju, rfl, _⟩ := seqForest_path_parent hu hfu
    obtain ⟨jw, rfl, _⟩ := seqForest_path_parent hw hfw
    exact congrArg _ (Fin.ext (by omega))
  | isoMinus _ _ => exact False.elim hsu
  | _ => exact hsu.trans hsw.symm

/-- For any multiplicity sequences `x`, `y`, `z`, `(seqForest k x y z).graph` is acyclic. -/
theorem seqForest_isAcyclic (k : ℕ) (x y z : ℤ → ℕ) :
    (seqForest k x y z).graph.IsAcyclic :=
  SimpleGraph.isAcyclic_of_forall_adj_le_eq seqForestRank fun _ _ _ => seqForest_adj_parent_unique

/-! ### Edge parameterizations and exact edge counts -/

private def seqForestVertTag {k : ℕ} {x y z : ℤ → ℕ} : SeqForestVert k x y z → ℕ
  | .path _ => 0 | .leafR _ _ => 1 | .leafB _ _ => 2 | .isoMinus _ _ => 3
  | .isoPlus _ _ => 4 | .twoR _ _ => 5 | .twoRB _ _ => 6 | .twoB _ _ => 7 | .twoBB _ _ => 8

private abbrev SeqForestRedEdgeRaw (k : ℕ) (x y z : ℤ → ℕ) : Type :=
  Fin (k + 1) ⊕
    ((j : Fin (2 * k + 2)) × Fin ((k + 1) * x j.val)) ⊕
    ((i : Fin (k + 1)) × Fin ((k + 1) * y (2 * i.val : ℕ))) ⊕
    ((j : Fin (2 * k + 2)) × Fin ((k + 1) * z j.val))

private def seqForestRedEdgeOfRaw (k : ℕ) (x y z : ℤ → ℕ) :
    SeqForestRedEdgeRaw k x y z → (seqForest k x y z).redGraph.edgeSet
  | Sum.inl i =>
      ⟨s(.path ⟨2 * i.val, by omega⟩, .path ⟨2 * i.val + 1, by omega⟩), by
        rw [SimpleGraph.mem_edgeSet, seqForest_redGraph_adj]
        exact altPath_redGraph_adj.mpr (Or.inl ⟨rfl, even_two_mul i.val⟩)⟩
  | Sum.inr (Sum.inl ⟨j, r⟩) =>
      ⟨s(.path j, .leafR j r), by rw [SimpleGraph.mem_edgeSet, seqForest_redGraph_adj]; rfl⟩
  | Sum.inr (Sum.inr (Sum.inl ⟨i, r⟩)) =>
      ⟨s(.isoMinus ⟨2 * i.val, by omega⟩ r, .isoPlus ⟨2 * i.val, by omega⟩ r), by
        rw [SimpleGraph.mem_edgeSet, seqForest_redGraph_adj]
        exact ⟨rfl, rfl, even_two_mul i.val⟩⟩
  | Sum.inr (Sum.inr (Sum.inr ⟨j, r⟩)) =>
      ⟨s(.path j, .twoR j r), by rw [SimpleGraph.mem_edgeSet, seqForest_redGraph_adj]; rfl⟩

private lemma seqForestRedEdgeOfRaw_bijective (k : ℕ) (x y z : ℤ → ℕ) :
    Function.Bijective (seqForestRedEdgeOfRaw k x y z) := by
  constructor
  · intro a b hab
    have hval := congrArg Subtype.val hab
    have htag := congrArg (Sym2.map (@seqForestVertTag k x y z)) hval
    rcases a with i | ⟨j, r⟩ | ⟨i, r⟩ | ⟨j, r⟩ <;>
      rcases b with i' | ⟨j', r'⟩ | ⟨i', r'⟩ | ⟨j', r'⟩
    all_goals
      dsimp only [seqForestRedEdgeOfRaw] at hval htag
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at htag
      dsimp only [seqForestVertTag] at htag; try omega
    · rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩ <;> injection h1 with h1' <;>
        have h1v := congrArg Fin.val h1' <;> dsimp at h1v
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
    · rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, _⟩
      · injection h1 with hj; subst hj; injection h2 with _ hr'; subst hr'; rfl
      · nomatch h1
    · rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · injection h1 with hi hr'
        have hi_eq : i = i' := Fin.ext (by have hv := congrArg Fin.val hi; dsimp at hv; omega)
        subst hi_eq; cases eq_of_heq hr'; rfl
      · nomatch h1
    · rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, _⟩
      · injection h1 with hj; subst hj; injection h2 with _ hr'; subst hr'; rfl
      · nomatch h1
  · rintro ⟨e, he⟩
    suffices ∃ a, (seqForestRedEdgeOfRaw k x y z a).1 = e from
      let ⟨a, ha⟩ := this; ⟨a, Subtype.ext ha⟩
    revert he; induction e using Sym2.ind with | _ u v =>
    rcases u with ju | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ <;>
      rcases v with jv | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ |
        ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ <;>
      simp only [SimpleGraph.mem_edgeSet, seqForest_redGraph_adj, seqForestRedAdj, false_implies]
    all_goals intro he
    · have hju := ju.isLt; have hjv := jv.isLt
      rcases altPath_redGraph_adj.mp he with ⟨_, ⟨m, _⟩⟩ | ⟨_, ⟨m, _⟩⟩
      · refine ⟨Sum.inl ⟨m, by omega⟩, ?_⟩
        simp [seqForestRedEdgeOfRaw, show (⟨2 * m, by omega⟩ : Fin (2 * k + 2)) = ju from
          Fin.ext (by dsimp; omega), show (⟨2 * m + 1, by omega⟩ : Fin (2 * k + 2)) = jv from
          Fin.ext (by dsimp; omega)]
      · refine ⟨Sum.inl ⟨m, by omega⟩, ?_⟩
        simp [seqForestRedEdgeOfRaw, show (⟨2 * m, by omega⟩ : Fin (2 * k + 2)) = jv from
          Fin.ext (by dsimp; omega), show (⟨2 * m + 1, by omega⟩ : Fin (2 * k + 2)) = ju from
          Fin.ext (by dsimp; omega), Sym2.eq_swap]
    · subst he; exact ⟨Sum.inr (Sum.inl ⟨_, _⟩), rfl⟩
    · subst he; exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨_, _⟩)), rfl⟩
    · subst he; exact ⟨Sum.inr (Sum.inl ⟨_, _⟩), Sym2.eq_swap⟩
    · rcases he with ⟨rfl, hr, ⟨m, hm⟩⟩
      have hm_lt : m < k + 1 := by have := j.isLt; omega
      let i₀ : Fin (k + 1) := ⟨m, hm_lt⟩
      have hjeq : j = ⟨2 * i₀.val, Nat.lt_succ_iff.mpr
        (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ i₀.isLt))⟩ := Fin.ext (by dsimp [i₀]; omega)
      subst hjeq; cases Fin.ext hr; exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨i₀, r⟩)), rfl⟩
    · rcases he with ⟨rfl, hr, ⟨m, hm⟩⟩
      have hm_lt : m < k + 1 := by have := j'.isLt; omega
      let i₀ : Fin (k + 1) := ⟨m, hm_lt⟩
      have hjeq : j' = ⟨2 * i₀.val, Nat.lt_succ_iff.mpr
        (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ i₀.isLt))⟩ := Fin.ext (by dsimp [i₀]; omega)
      subst hjeq; cases Fin.ext hr; exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨i₀, r'⟩)), Sym2.eq_swap⟩
    · subst he; exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨_, _⟩)), Sym2.eq_swap⟩

/-- Exact red edge count formula for `seqForest k x y z`. -/
theorem seqForest_redEdgeCount (k : ℕ) (x y z : ℤ → ℕ) :
    (seqForest k x y z).redEdgeCount =
      (k + 1) + (∑ j : Fin (2 * k + 2), (k + 1) * x j.val) +
        (∑ i : Fin (k + 1), (k + 1) * y (2 * i.val : ℕ)) +
        (∑ j : Fin (2 * k + 2), (k + 1) * z j.val) := by
  rw [EdgeColoredGraph.redEdgeCount_def,
    ← Nat.card_eq_of_bijective _ (seqForestRedEdgeOfRaw_bijective k x y z),
    Nat.card_eq_fintype_card]
  simp only [SeqForestRedEdgeRaw, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; ring

private abbrev SeqForestBlueEdgeRaw (k : ℕ) (x y z : ℤ → ℕ) : Type :=
  Fin k ⊕ ((j : Fin (2 * k + 2)) × Fin (k * x j.val)) ⊕
    ((i : Fin k) × Fin ((k + 1) * y (2 * i.val + 1 : ℕ))) ⊕
    ((j : Fin (2 * k + 2)) × Fin ((k + 1) * z j.val)) ⊕
    ((j : Fin (2 * k + 2)) × Fin (k * z j.val)) ⊕ ((j : Fin (2 * k + 2)) × Fin (k * z j.val))

private def seqForestBlueEdgeOfRaw (k : ℕ) (x y z : ℤ → ℕ) :
    SeqForestBlueEdgeRaw k x y z → (seqForest k x y z).blueGraph.edgeSet
  | Sum.inl i =>
      ⟨s(.path ⟨2 * i.val + 1, by omega⟩, .path ⟨2 * i.val + 2, by omega⟩), by
        rw [SimpleGraph.mem_edgeSet, seqForest_blueGraph_adj]
        exact altPath_blueGraph_adj.mpr (Or.inl ⟨rfl, ⟨i.val, rfl⟩⟩)⟩
  | Sum.inr (Sum.inl ⟨j, r⟩) =>
      ⟨s(.path j, .leafB j r), by rw [SimpleGraph.mem_edgeSet, seqForest_blueGraph_adj]; rfl⟩
  | Sum.inr (Sum.inr (Sum.inl ⟨i, r⟩)) =>
      ⟨s(.isoMinus ⟨2 * i.val + 1, by omega⟩ r, .isoPlus ⟨2 * i.val + 1, by omega⟩ r), by
        rw [SimpleGraph.mem_edgeSet, seqForest_blueGraph_adj]; exact ⟨rfl, rfl, ⟨i.val, rfl⟩⟩⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, r⟩))) =>
      ⟨s(.twoR j r, .twoRB j r), by
        rw [SimpleGraph.mem_edgeSet, seqForest_blueGraph_adj]; exact ⟨rfl, rfl⟩⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, r⟩)))) =>
      ⟨s(.path j, .twoB j r), by rw [SimpleGraph.mem_edgeSet, seqForest_blueGraph_adj]; rfl⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, r⟩)))) =>
      ⟨s(.twoB j r, .twoBB j r), by
        rw [SimpleGraph.mem_edgeSet, seqForest_blueGraph_adj]; exact ⟨rfl, rfl⟩⟩

private lemma seqForestBlueEdgeOfRaw_bijective (k : ℕ) (x y z : ℤ → ℕ) :
    Function.Bijective (seqForestBlueEdgeOfRaw k x y z) := by
  constructor
  · intro a b hab
    have hval := congrArg Subtype.val hab
    have htag := congrArg (Sym2.map (@seqForestVertTag k x y z)) hval
    rcases a with i | ⟨j, r⟩ | ⟨i, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ <;>
      rcases b with i' | ⟨j', r'⟩ | ⟨i', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩
    all_goals
      dsimp only [seqForestBlueEdgeOfRaw] at hval htag
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at htag
      dsimp only [seqForestVertTag] at htag; try omega
    · rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩ <;> injection h1 with h1' <;>
        have h1v := congrArg Fin.val h1' <;> dsimp at h1v
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
    · rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, _⟩
      · injection h1 with hj; subst hj; injection h2 with _ hr'; subst hr'; rfl
      · nomatch h1
    · rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · injection h1 with hi hr'
        have hi_eq : i = i' := Fin.ext (by have hv := congrArg Fin.val hi; dsimp at hv; omega)
        subst hi_eq; cases eq_of_heq hr'; rfl
      · nomatch h1
    · rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · injection h1 with hj hr'; subst hj; cases eq_of_heq hr'; rfl
      · nomatch h1
    · rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, _⟩
      · injection h1 with hj; subst hj; injection h2 with _ hr'; subst hr'; rfl
      · nomatch h1
    · rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · injection h1 with hj hr'; subst hj; cases eq_of_heq hr'; rfl
      · nomatch h1
  · rintro ⟨e, he⟩
    suffices ∃ a, (seqForestBlueEdgeOfRaw k x y z a).1 = e from
      let ⟨a, ha⟩ := this; ⟨a, Subtype.ext ha⟩
    revert he; induction e using Sym2.ind with | _ u v =>
    rcases u with ju | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ <;>
      rcases v with jv | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ |
        ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ <;>
      simp only [SimpleGraph.mem_edgeSet, seqForest_blueGraph_adj, seqForestBlueAdj, false_implies]
    all_goals intro he
    · have hju := ju.isLt; have hjv := jv.isLt
      rcases altPath_blueGraph_adj.mp he with ⟨_, ⟨m, _⟩⟩ | ⟨_, ⟨m, _⟩⟩
      · refine ⟨Sum.inl ⟨m, by omega⟩, ?_⟩
        simp [seqForestBlueEdgeOfRaw, show (⟨2 * m + 1, by omega⟩ : Fin (2 * k + 2)) = ju from
          Fin.ext (by dsimp; omega), show (⟨2 * m + 2, by omega⟩ : Fin (2 * k + 2)) = jv from
          Fin.ext (by dsimp; omega)]
      · refine ⟨Sum.inl ⟨m, by omega⟩, ?_⟩
        simp [seqForestBlueEdgeOfRaw, show (⟨2 * m + 1, by omega⟩ : Fin (2 * k + 2)) = jv from
          Fin.ext (by dsimp; omega), show (⟨2 * m + 2, by omega⟩ : Fin (2 * k + 2)) = ju from
          Fin.ext (by dsimp; omega), Sym2.eq_swap]
    · subst he; exact ⟨Sum.inr (Sum.inl ⟨_, _⟩), rfl⟩
    · subst he; exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, _⟩)))), rfl⟩
    · subst he; exact ⟨Sum.inr (Sum.inl ⟨_, _⟩), Sym2.eq_swap⟩
    · rcases he with ⟨rfl, hr, ⟨m, hm⟩⟩
      have hm_lt : m < k := by have := j.isLt; omega
      let i₀ : Fin k := ⟨m, hm_lt⟩
      have hjeq : j = ⟨2 * i₀.val + 1, Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_left i₀.isLt Nat.zero_lt_two) 1⟩ := Fin.ext (by dsimp [i₀]; omega)
      subst hjeq; cases Fin.ext hr; exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨i₀, r⟩)), rfl⟩
    · rcases he with ⟨rfl, hr, ⟨m, hm⟩⟩
      have hm_lt : m < k := by have := j'.isLt; omega
      let i₀ : Fin k := ⟨m, hm_lt⟩
      have hjeq : j' = ⟨2 * i₀.val + 1, Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_left i₀.isLt Nat.zero_lt_two) 1⟩ := Fin.ext (by dsimp [i₀]; omega)
      subst hjeq; cases Fin.ext hr; exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨i₀, r'⟩)), Sym2.eq_swap⟩
    · rcases he with ⟨rfl, hr⟩; cases Fin.ext hr
      exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, _⟩))), rfl⟩
    · rcases he with ⟨rfl, hr⟩; cases Fin.ext hr
      exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, _⟩))), Sym2.eq_swap⟩
    · subst he; exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, _⟩)))), Sym2.eq_swap⟩
    · rcases he with ⟨rfl, hr⟩; cases Fin.ext hr
      exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨_, _⟩)))), rfl⟩
    · rcases he with ⟨rfl, hr⟩; cases Fin.ext hr
      exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨_, _⟩)))), Sym2.eq_swap⟩

/-- Exact blue edge count formula for `seqForest k x y z`. -/
theorem seqForest_blueEdgeCount (k : ℕ) (x y z : ℤ → ℕ) :
    (seqForest k x y z).blueEdgeCount =
      k + (∑ j : Fin (2 * k + 2), k * x j.val) +
        (∑ i : Fin k, (k + 1) * y (2 * i.val + 1 : ℕ)) +
        (∑ j : Fin (2 * k + 2), (k + 1) * z j.val) +
        2 * (∑ j : Fin (2 * k + 2), k * z j.val) := by
  rw [EdgeColoredGraph.blueEdgeCount_def,
    ← Nat.card_eq_of_bijective _ (seqForestBlueEdgeOfRaw_bijective k x y z),
    Nat.card_eq_fintype_card]
  simp only [SeqForestBlueEdgeRaw, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; ring

/-- Exact total edge count formula for `seqForest k x y z`. -/
theorem seqForest_edgeCount (k : ℕ) (x y z : ℤ → ℕ) :
    (seqForest k x y z).edgeCount =
      (2 * k + 1) + (∑ j : Fin (2 * k + 2), (2 * k + 1) * x j.val) +
        (∑ i : Fin (k + 1), (k + 1) * y (2 * i.val : ℕ)) +
        (∑ i : Fin k, (k + 1) * y (2 * i.val + 1 : ℕ)) +
        2 * (∑ j : Fin (2 * k + 2), (2 * k + 1) * z j.val) := by
  rw [(seqForest k x y z).edgeCount_eq_red_add_blue,
    seqForest_redEdgeCount, seqForest_blueEdgeCount]
  have hx : (∑ j : Fin (2 * k + 2), (k + 1) * x j.val) + (∑ j : Fin (2 * k + 2), k * x j.val) =
      ∑ j : Fin (2 * k + 2), (2 * k + 1) * x j.val := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hz : 2 * (∑ j : Fin (2 * k + 2), (k + 1) * z j.val) +
        2 * (∑ j : Fin (2 * k + 2), k * z j.val) =
      2 * (∑ j : Fin (2 * k + 2), (2 * k + 1) * z j.val) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ => by ring)
  linarith

/-! ### Canonical covering homomorphism onto `altPath (2 * k + 1)` and uniqueness -/

/-- The unique red neighbor of vertex `j` in `altPath (2 * k + 1)`. -/
def redPartner (k : ℕ) (j : Fin (2 * k + 2)) : Fin (2 * k + 2) :=
  if h : Even j.val then
    ⟨j.val + 1, by have := j.isLt; rcases h with ⟨m, hm⟩; omega⟩
  else
    ⟨j.val - 1, by have := j.isLt; omega⟩

/-- The unique blue neighbor of an internal vertex `j` (`1 ≤ j ≤ 2 * k`) in `altPath (2 * k + 1)`,
totalized by fixing endpoints `0` and `2 * k + 1`. -/
def bluePartner (k : ℕ) (j : Fin (2 * k + 2)) : Fin (2 * k + 2) :=
  if Even j.val then
    ⟨j.val - 1, by have := j.isLt; omega⟩
  else if h : j.val + 1 < 2 * k + 2 then
    ⟨j.val + 1, h⟩
  else
    j

private lemma altPath_redAdj_redPartner (k : ℕ) (j : Fin (2 * k + 2)) :
    (altPath (2 * k + 1)).redGraph.Adj j (redPartner k j) := by
  by_cases he : Even j.val <;> unfold redPartner <;> simp only [he, ↓reduceDIte]
  · exact altPath_redGraph_adj.mpr (Or.inl ⟨rfl, he⟩)
  · rcases Nat.not_even_iff_odd.mp he with ⟨m, hm⟩
    exact altPath_redGraph_adj.mpr (Or.inr ⟨by dsimp; omega, ⟨m, by dsimp; omega⟩⟩)

private lemma altPath_blueAdj_bluePartner {k : ℕ} {j : Fin (2 * k + 2)}
    (h1 : 1 ≤ j.val) (h2 : j.val ≤ 2 * k) :
    (altPath (2 * k + 1)).blueGraph.Adj j (bluePartner k j) := by
  by_cases he : Even j.val
  · unfold bluePartner; simp only [he, ↓reduceIte]; rcases he with ⟨m, hm⟩
    exact altPath_blueGraph_adj.mpr (Or.inr ⟨by dsimp; omega, ⟨m - 1, by dsimp; omega⟩⟩)
  · have hlt : j.val + 1 < 2 * k + 2 := by omega
    unfold bluePartner; simp only [he, ↓reduceIte, hlt, ↓reduceDIte]
    exact altPath_blueGraph_adj.mpr (Or.inl ⟨rfl, Nat.not_even_iff_odd.mp he⟩)

private lemma redPartner_internal_bounds {k : ℕ} {j : Fin (2 * k + 2)}
    (h1 : 2 ≤ j.val) (h2 : j.val ≤ 2 * k - 1) :
    1 ≤ (redPartner k j).val ∧ (redPartner k j).val ≤ 2 * k := by
  by_cases he : Even j.val <;> unfold redPartner <;> simp only [he, ↓reduceDIte]
  · rcases he with ⟨m, hm⟩; exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

/-- Boundary vanishing condition on `(x, z)` ensuring that `seqForest k x y z` folds onto
`altPath (2 * k + 1)` without dangling endpoint blue edges. -/
structure SeqBoundaryZero (k : ℕ) (x z : ℤ → ℕ) : Prop where
  x_zero : x 0 = 0
  x_last : x (2 * (k : ℤ) + 1) = 0
  z_zero : z 0 = 0
  z_one : z 1 = 0
  z_penult : z (2 * (k : ℤ)) = 0
  z_last : z (2 * (k : ℤ) + 1) = 0

private lemma x_index_bounds {k : ℕ} {x z : ℤ → ℕ} (hb : SeqBoundaryZero k x z)
    {j : Fin (2 * k + 2)} (hx : x j.val ≠ 0) : 1 ≤ j.val ∧ j.val ≤ 2 * k := by
  have hj := j.isLt
  have h0 : j.val ≠ 0 := fun h => hx (by simpa [h] using hb.x_zero)
  have hlast : j.val ≠ 2 * k + 1 := fun h =>
    hx (by rw [show ((j.val : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by omega]; exact hb.x_last)
  omega

private lemma z_index_bounds {k : ℕ} {x z : ℤ → ℕ} (hb : SeqBoundaryZero k x z)
    {j : Fin (2 * k + 2)} (hz : z j.val ≠ 0) : 2 ≤ j.val ∧ j.val ≤ 2 * k - 1 := by
  have hj := j.isLt
  have h0 : j.val ≠ 0 := fun h => hz (by simpa [h] using hb.z_zero)
  have h1 : j.val ≠ 1 := fun h => hz (by simpa [h] using hb.z_one)
  have hp : j.val ≠ 2 * k := fun h =>
    hz (by rw [show ((j.val : ℕ) : ℤ) = 2 * (k : ℤ) by omega]; exact hb.z_penult)
  have hl : j.val ≠ 2 * k + 1 := fun h =>
    hz (by rw [show ((j.val : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by omega]; exact hb.z_last)
  omega

/-- Underlying vertex map of the canonical covering homomorphism from `seqForest k x y z` to
`altPath (2 * k + 1)`. -/
def seqForestCoverFun (k : ℕ) {x y z : ℤ → ℕ} : SeqForestVert k x y z → Fin (2 * k + 2)
  | .path j => j
  | .leafR j _ => redPartner k j
  | .leafB j _ => bluePartner k j
  | .isoMinus j _ => j.castSucc
  | .isoPlus j _ => j.succ
  | .twoR j _ => redPartner k j
  | .twoRB j _ => bluePartner k (redPartner k j)
  | .twoB j _ => bluePartner k j
  | .twoBB j _ => j

private lemma nz_of_fin_mul {a b : ℕ} (r : Fin (a * b)) : b ≠ 0 := by
  rintro rfl; exact Nat.not_lt_zero r.val (by simpa using r.isLt)

/-- Canonical color-preserving covering homomorphism from `seqForest k x y z` onto
`altPath (2 * k + 1)` under boundary vanishing of `x` and `z`. -/
def seqForestCoverHom {k : ℕ} {x : ℤ → ℕ} (y : ℤ → ℕ) {z : ℤ → ℕ} (hb : SeqBoundaryZero k x z) :
    ColoredHom (seqForest k x y z) (altPath (2 * k + 1)) :=
  (ColoredHom.equivSubtype (seqForest k x y z) (altPath (2 * k + 1))).symm
    ⟨seqForestCoverFun k, by
      intro u v; rw [seqForest_redGraph_adj, seqForest_blueGraph_adj]; constructor
      · rcases u with ju | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ |
          ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ <;>
          rcases v with jv | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ |
            ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ <;>
          simp only [seqForestRedAdj, seqForestCoverFun, false_implies]
        all_goals intro hr
        · exact hr
        · subst hr; exact altPath_redAdj_redPartner k _
        · subst hr; exact altPath_redAdj_redPartner k _
        · subst hr; exact (altPath_redAdj_redPartner k _).symm
        · rcases hr with ⟨rfl, _, he⟩; exact altPath_redGraph_adj.mpr (Or.inl ⟨rfl, he⟩)
        · rcases hr with ⟨rfl, _, he⟩; exact altPath_redGraph_adj.mpr (Or.inr ⟨rfl, he⟩)
        · subst hr; exact (altPath_redAdj_redPartner k _).symm
      · rcases u with ju | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ |
          ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ <;>
          rcases v with jv | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ |
            ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ | ⟨j', r'⟩ <;>
          simp only [seqForestBlueAdj, seqForestCoverFun, false_implies]
        all_goals intro hbl
        · exact hbl
        · subst hbl; have hjb := x_index_bounds hb (nz_of_fin_mul r')
          exact altPath_blueAdj_bluePartner hjb.1 hjb.2
        · subst hbl; have hjb := z_index_bounds hb (nz_of_fin_mul r')
          exact altPath_blueAdj_bluePartner (by omega) (by omega)
        · subst hbl; have hjb := x_index_bounds hb (nz_of_fin_mul r)
          exact (altPath_blueAdj_bluePartner hjb.1 hjb.2).symm
        · rcases hbl with ⟨rfl, _, ho⟩; exact altPath_blueGraph_adj.mpr (Or.inl ⟨rfl, ho⟩)
        · rcases hbl with ⟨rfl, _, ho⟩; exact altPath_blueGraph_adj.mpr (Or.inr ⟨rfl, ho⟩)
        · rcases hbl with ⟨rfl, _⟩
          have hjb := redPartner_internal_bounds (z_index_bounds hb (nz_of_fin_mul r)).1
            (z_index_bounds hb (nz_of_fin_mul r)).2
          exact altPath_blueAdj_bluePartner hjb.1 hjb.2
        · rcases hbl with ⟨rfl, _⟩
          have hjb := redPartner_internal_bounds (z_index_bounds hb (nz_of_fin_mul r)).1
            (z_index_bounds hb (nz_of_fin_mul r)).2
          exact (altPath_blueAdj_bluePartner hjb.1 hjb.2).symm
        · subst hbl; have hjb := z_index_bounds hb (nz_of_fin_mul r)
          exact (altPath_blueAdj_bluePartner (j := jv) (by omega) (by omega)).symm
        · rcases hbl with ⟨rfl, _⟩; have hjb := z_index_bounds hb (nz_of_fin_mul r)
          exact (altPath_blueAdj_bluePartner (j := j) (by omega) (by omega)).symm
        · rcases hbl with ⟨rfl, _⟩; have hjb := z_index_bounds hb (nz_of_fin_mul r')
          exact altPath_blueAdj_bluePartner (j := j') (by omega) (by omega)⟩

/-- Evaluating `seqForestCoverHom` agrees with `seqForestCoverFun`. -/
@[simp]
theorem seqForestCoverHom_apply {k : ℕ} {x : ℤ → ℕ} (y : ℤ → ℕ) {z : ℤ → ℕ}
    (hb : SeqBoundaryZero k x z) (v : SeqForestVert k x y z) :
    seqForestCoverHom y hb v = seqForestCoverFun k v := by
  rfl

/-- Any color-preserving homomorphism from `seqForest k x y z` to `altPath (2 * k + 1)` that fixes
`path 0 ↦ 0` fixes every `path j ↦ j`. -/
theorem seqForest_hom_path_eq_of_zero {k : ℕ} {x y z : ℤ → ℕ}
    (ψ : ColoredHom (seqForest k x y z) (altPath (2 * k + 1)))
    (h0 : ψ (.path 0) = 0) (j : Fin (2 * k + 2)) : ψ (.path j) = j := by
  obtain ⟨n, hn⟩ := j
  induction n with
  | zero => exact h0
  | succ n ih =>
    let j₀ : Fin (2 * k + 2) := ⟨n, by omega⟩; let j₁ : Fin (2 * k + 2) := ⟨n + 1, hn⟩
    have ih₀ : ψ (.path j₀) = j₀ := ih (by omega)
    by_cases he : Even n
    · have hadj : (altPath (2 * k + 1)).redGraph.Adj j₀ j₁ :=
        altPath_redGraph_adj.mpr (Or.inl ⟨rfl, he⟩)
      have h1 := ψ.map_red_adj ((seqForest_redGraph_adj (.path j₀) (.path j₁)).mpr hadj)
      rw [ih₀] at h1; exact altPath_red_adj_unique h1 hadj
    · have hadj : (altPath (2 * k + 1)).blueGraph.Adj j₀ j₁ :=
        altPath_blueGraph_adj.mpr (Or.inl ⟨rfl, Nat.not_even_iff_odd.mp he⟩)
      have h1 := ψ.map_blue_adj ((seqForest_blueGraph_adj (.path j₀) (.path j₁)).mpr hadj)
      rw [ih₀] at h1; exact altPath_blue_adj_unique h1 hadj

/-- Uniqueness of `seqForestCoverHom`: any color-preserving homomorphism `ψ` from
`seqForest k x y z` to `altPath (2 * k + 1)` satisfying `ψ (.path 0) = 0` and
`ψ (.isoMinus j r) = j.castSucc` coincides with `seqForestCoverHom y hb`. -/
theorem seqForestCoverHom_unique {k : ℕ} {x : ℤ → ℕ} (y : ℤ → ℕ) {z : ℤ → ℕ}
    (hb : SeqBoundaryZero k x z)
    (ψ : ColoredHom (seqForest k x y z) (altPath (2 * k + 1)))
    (h0 : ψ (.path 0) = 0)
    (hiso : ∀ (j : Fin (2 * k + 1)) (r : Fin ((k + 1) * y j.val)),
      ψ (.isoMinus j r) = j.castSucc) :
    ψ = seqForestCoverHom y hb := by
  let φ := seqForestCoverHom y hb
  have stepR : ∀ {u v}, (seqForest k x y z).redGraph.Adj u v → ψ u = φ u → ψ v = φ v := by
    intro u v hadj hu; have h1 := ψ.map_red_adj hadj; rw [hu] at h1
    exact altPath_red_adj_unique h1 (φ.map_red_adj hadj)
  have stepB : ∀ {u v}, (seqForest k x y z).blueGraph.Adj u v → ψ u = φ u → ψ v = φ v := by
    intro u v hadj hu; have h1 := ψ.map_blue_adj hadj; rw [hu] at h1
    exact altPath_blue_adj_unique h1 (φ.map_blue_adj hadj)
  have hpath : ∀ j, ψ (.path j) = φ (.path j) := fun j =>
    (seqForest_hom_path_eq_of_zero ψ h0 j).trans rfl
  have htwoR : ∀ j r, ψ (.twoR j r) = φ (.twoR j r) := fun j r =>
    stepR ((seqForest_redGraph_adj (.path j) (.twoR j r)).mpr rfl) (hpath j)
  have htwoB : ∀ j r, ψ (.twoB j r) = φ (.twoB j r) := fun j r =>
    stepB ((seqForest_blueGraph_adj (.path j) (.twoB j r)).mpr rfl) (hpath j)
  refine ColoredHom.ext fun v => ?_
  cases v with
  | path j => exact hpath j
  | leafR j r => exact stepR ((seqForest_redGraph_adj (.path j) (.leafR j r)).mpr rfl) (hpath j)
  | leafB j r => exact stepB ((seqForest_blueGraph_adj (.path j) (.leafB j r)).mpr rfl) (hpath j)
  | isoMinus j r => exact (hiso j r).trans rfl
  | isoPlus j r =>
    by_cases he : Even j.val
    · exact stepR ((seqForest_redGraph_adj (.isoMinus j r) (.isoPlus j r)).mpr ⟨rfl, rfl, he⟩)
        ((hiso j r).trans rfl)
    · exact stepB ((seqForest_blueGraph_adj (.isoMinus j r) (.isoPlus j r)).mpr
        ⟨rfl, rfl, Nat.not_even_iff_odd.mp he⟩) ((hiso j r).trans rfl)
  | twoR j r => exact htwoR j r
  | twoRB j r =>
    exact stepB ((seqForest_blueGraph_adj (.twoR j r) (.twoRB j r)).mpr ⟨rfl, rfl⟩) (htwoR j r)
  | twoB j r => exact htwoB j r
  | twoBB j r =>
    exact stepB ((seqForest_blueGraph_adj (.twoB j r) (.twoBB j r)).mpr ⟨rfl, rfl⟩) (htwoB j r)

/-! ### Uniform vertex and edge fiber multiplicities -/

private lemma natCard_subtype_of_bijective {α β : Type*} {f : α → β}
    (hf : Function.Bijective f) (P : β → Prop) :
    Nat.card {b : β // P b} = Nat.card {a : α // P (f a)} := by
  let g : {a : α // P (f a)} → {b : β // P b} := fun a => ⟨f a.1, a.2⟩
  refine (Nat.card_eq_of_bijective g
    ⟨fun _ _ h => Subtype.ext (hf.1 (congrArg Subtype.val h)), fun ⟨b, hb⟩ => ?_⟩).symm
  obtain ⟨a, rfl⟩ := hf.2 b; exact ⟨⟨a, hb⟩, rfl⟩

private lemma natCard_subtype_sum {A B : Type*} [Finite A] [Finite B] (P : A ⊕ B → Prop) :
    Nat.card {s : A ⊕ B // P s} =
      Nat.card {a : A // P (.inl a)} + Nat.card {b : B // P (.inr b)} := by
  let e : {s : A ⊕ B // P s} ≃ {a : A // P (.inl a)} ⊕ {b : B // P (.inr b)} :=
    { toFun := fun ⟨s, hs⟩ => match s with | .inl a => .inl ⟨a, hs⟩ | .inr b => .inr ⟨b, hs⟩
      invFun := fun | .inl ⟨a, ha⟩ => ⟨.inl a, ha⟩ | .inr ⟨b, hb⟩ => ⟨.inr b, hb⟩
      left_inv := fun ⟨s, _⟩ => by cases s <;> rfl
      right_inv := fun s => by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum]

private lemma natCard_fin_unique {n : ℕ} (P : Fin n → Prop) (i₀ : Fin n)
    (hP : ∀ i, P i ↔ i = i₀) : Nat.card {i : Fin n // P i} = 1 := by
  let e : {i : Fin n // P i} ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨i₀, (hP i₀).mpr rfl⟩,
      fun ⟨i, hi⟩ => Subtype.ext ((hP i).mp hi).symm, fun () => rfl⟩
  rw [Nat.card_congr e, Nat.card_unique]

private lemma natCard_sigma_fin_unique {n : ℕ} (m : Fin n → ℕ) (P : Fin n → Prop)
    (i₀ : Fin n) (hP : ∀ i, P i ↔ i = i₀) :
    Nat.card {p : (i : Fin n) × Fin (m i) // P p.1} = m i₀ := by
  let e : {p : (i : Fin n) × Fin (m i) // P p.1} ≃ Fin (m i₀) :=
    ⟨fun ⟨⟨i, r⟩, hi⟩ => r.cast (congrArg m ((hP i).mp hi)),
      fun r => ⟨⟨i₀, r⟩, (hP i₀).mpr rfl⟩,
      fun ⟨⟨i, r⟩, hi⟩ => by have h : i = i₀ := (hP i).mp hi; subst h; rfl,
      fun _ => Fin.ext rfl⟩
  rw [Nat.card_congr e, Nat.card_fin]

private lemma natCard_sigma_fin_empty {n : ℕ} (m : Fin n → ℕ) (P : Fin n → Prop)
    (h0 : ∀ i, P i → m i = 0) :
    Nat.card {p : (i : Fin n) × Fin (m i) // P p.1} = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨⟨i, r⟩, hi⟩ => Nat.not_lt_zero r.val (h0 i hi ▸ r.isLt)⟩)

private lemma natCard_sigma_fin_pair {n : ℕ} (m : Fin n → ℕ) (P : Fin n → Prop)
    (i₀ i₁ : Fin n) (hne : i₀ ≠ i₁) (hP : ∀ i, P i ↔ i = i₀ ∨ i = i₁) :
    Nat.card {p : (i : Fin n) × Fin (m i) // P p.1} = m i₀ + m i₁ := by
  let e : {p : (i : Fin n) × Fin (m i) // P p.1} ≃ Fin (m i₀) ⊕ Fin (m i₁) :=
    { toFun := fun ⟨⟨i, r⟩, hi⟩ =>
        if h : i = i₀ then .inl (r.cast (congrArg m h))
        else .inr (r.cast (congrArg m (((hP i).mp hi).resolve_left h)))
      invFun := fun
        | .inl r => ⟨⟨i₀, r⟩, (hP i₀).mpr (Or.inl rfl)⟩
        | .inr r => ⟨⟨i₁, r⟩, (hP i₁).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨⟨i, r⟩, hi⟩ => by rcases (hP i).mp hi with rfl | rfl <;> simp [hne.symm]
      right_inv := fun s => by rcases s with r | r <;> simp [hne.symm] }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_fin, Nat.card_fin]

private lemma redPartner_val_even {k : ℕ} {i : Fin (2 * k + 2)} (he : Even i.val) :
    (redPartner k i).val = i.val + 1 := by unfold redPartner; simp [he]

private lemma redPartner_val_odd {k : ℕ} {i : Fin (2 * k + 2)} (ho : ¬ Even i.val) :
    (redPartner k i).val = i.val - 1 := by unfold redPartner; simp [ho]

private lemma bluePartner_val_even {k : ℕ} {i : Fin (2 * k + 2)} (he : Even i.val) :
    (bluePartner k i).val = i.val - 1 := by unfold bluePartner; simp [he]

private lemma bluePartner_val_odd {k : ℕ} {i : Fin (2 * k + 2)} (ho : ¬ Even i.val)
    (hlt : i.val + 1 < 2 * k + 2) :
    (bluePartner k i).val = i.val + 1 := by unfold bluePartner; simp [ho, hlt]

private lemma redPartner_involutive (k : ℕ) : Function.Involutive (redPartner k) := by
  intro i; refine Fin.ext ?_
  by_cases he : Even i.val
  · have ho : ¬ Even (redPartner k i).val := by
      rw [redPartner_val_even he]; rcases he with ⟨m, _⟩
      exact Nat.not_even_iff_odd.mpr ⟨m, by omega⟩
    rw [redPartner_val_odd ho, redPartner_val_even he]; omega
  · rcases Nat.not_even_iff_odd.mp he with ⟨m, _⟩
    have he' : Even (redPartner k i).val := ⟨m, by rw [redPartner_val_odd he]; omega⟩
    rw [redPartner_val_even he', redPartner_val_odd he]; omega

private lemma bluePartner_involutive (k : ℕ) : Function.Involutive (bluePartner k) := by
  intro i; refine Fin.ext ?_
  by_cases he : Even i.val
  · rcases he with ⟨m, hm⟩
    by_cases hm0 : m = 0
    · have hi0 : Even (bluePartner k i).val := ⟨0, by rw [bluePartner_val_even ⟨m, hm⟩]; omega⟩
      rw [bluePartner_val_even hi0, bluePartner_val_even ⟨m, hm⟩]; omega
    · have ho : ¬ Even (bluePartner k i).val := by
        rw [bluePartner_val_even ⟨m, hm⟩]; exact Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩
      have hlt : (bluePartner k i).val + 1 < 2 * k + 2 := by
        rw [bluePartner_val_even ⟨m, hm⟩]; have := i.isLt; omega
      rw [bluePartner_val_odd ho hlt, bluePartner_val_even ⟨m, hm⟩]; omega
  · by_cases hlt : i.val + 1 < 2 * k + 2
    · rcases Nat.not_even_iff_odd.mp he with ⟨m, _⟩
      have he' : Even (bluePartner k i).val := ⟨m + 1, by rw [bluePartner_val_odd he hlt]; omega⟩
      rw [bluePartner_val_even he', bluePartner_val_odd he hlt]; omega
    · have hfix : bluePartner k i = i := by unfold bluePartner; simp [he, hlt]
      rw [hfix, hfix]

/-- Support and boundary condition ensuring `(x, y, z)` vanish outside `[0, 2 * k + 1]` (or
`[0, 2 * k]` for `y`) and satisfy `SeqBoundaryZero k x z`. -/
structure SeqSupportCond (k : ℕ) (x y z : ℤ → ℕ) : Prop extends SeqBoundaryZero k x z where
  x_neg : ∀ n : ℤ, n < 0 → x n = 0
  y_neg : ∀ n : ℤ, n < 0 → y n = 0
  z_neg : ∀ n : ℤ, n < 0 → z n = 0
  x_gt : ∀ n : ℤ, 2 * (k : ℤ) + 1 < n → x n = 0
  y_gt : ∀ n : ℤ, 2 * (k : ℤ) < n → y n = 0
  z_gt : ∀ n : ℤ, 2 * (k : ℤ) + 1 < n → z n = 0

/-- Parameterized even-vertex fiber expression `c(v_{2j})`. -/
def seqVertex0 (k : ℕ) (x y z : ℤ → ℕ) (j : ℕ) : ℕ :=
  k * x (2 * (j : ℤ) - 1) + (k + 1) * x (2 * (j : ℤ) + 1) +
    (k + 1) * y (2 * (j : ℤ) - 1) + (k + 1) * y (2 * (j : ℤ)) +
    (k + 1) * z (2 * (j : ℤ) - 2) + k * z (2 * (j : ℤ) - 1) +
    k * z (2 * (j : ℤ)) + (k + 1) * z (2 * (j : ℤ) + 1)

/-- Parameterized odd-vertex fiber expression `c(v_{2j+1})`. -/
def seqVertex1 (k : ℕ) (x y z : ℤ → ℕ) (j : ℕ) : ℕ :=
  (k + 1) * x (2 * (j : ℤ)) + k * x (2 * (j : ℤ) + 2) +
    (k + 1) * y (2 * (j : ℤ)) + (k + 1) * y (2 * (j : ℤ) + 1) +
    (k + 1) * z (2 * (j : ℤ)) + k * z (2 * (j : ℤ) + 1) +
    k * z (2 * (j : ℤ) + 2) + (k + 1) * z (2 * (j : ℤ) + 3)

/-- Parameterized even-to-odd red edge fiber expression `c(v_{2j}, v_{2j+1})`. -/
def seqEdge0 (k : ℕ) (x y z : ℤ → ℕ) (j : ℕ) : ℕ :=
  (k + 1) * x (2 * (j : ℤ)) + (k + 1) * x (2 * (j : ℤ) + 1) +
    (k + 1) * y (2 * (j : ℤ)) + (k + 1) * z (2 * (j : ℤ)) +
    (k + 1) * z (2 * (j : ℤ) + 1)

/-- Parameterized odd-to-even blue edge fiber expression `c(v_{2j+1}, v_{2j+2})`. -/
def seqEdge1 (k : ℕ) (x y z : ℤ → ℕ) (j : ℕ) : ℕ :=
  k * x (2 * (j : ℤ) + 1) + k * x (2 * (j : ℤ) + 2) +
    (k + 1) * y (2 * (j : ℤ) + 1) + (k + 1) * z (2 * (j : ℤ)) +
    2 * k * z (2 * (j : ℤ) + 1) + 2 * k * z (2 * (j : ℤ) + 2) +
    (k + 1) * z (2 * (j : ℤ) + 3)

private lemma seqForest_vertex_fiber_decomp {k : ℕ} {x : ℤ → ℕ} (y : ℤ → ℕ) {z : ℤ → ℕ}
    (hb : SeqBoundaryZero k x z) (v : Fin (2 * k + 2)) :
    Nat.card {u : SeqForestVert k x y z // seqForestCoverHom y hb u = v} =
      1 + (k + 1) * x (redPartner k v).val + k * x (bluePartner k v).val +
        Nat.card {p : (i : Fin (2 * k + 1)) × Fin ((k + 1) * y i.val) // p.1.castSucc = v} +
        Nat.card {p : (i : Fin (2 * k + 1)) × Fin ((k + 1) * y i.val) // p.1.succ = v} +
        (k + 1) * z (redPartner k v).val +
        (k + 1) * z (redPartner k (bluePartner k v)).val +
        k * z (bluePartner k v).val + k * z v.val := by
  have hr_iff : ∀ i, redPartner k i = v ↔ i = redPartner k v :=
    fun _ => (redPartner_involutive k).eq_iff
  have hb_iff : ∀ i, bluePartner k i = v ↔ i = bluePartner k v :=
    fun _ => (bluePartner_involutive k).eq_iff
  have hrb_iff : ∀ i, bluePartner k (redPartner k i) = v ↔ i = redPartner k (bluePartner k v) :=
    fun i => (hb_iff (redPartner k i)).trans (redPartner_involutive k).eq_iff
  rw [natCard_subtype_of_bijective (seqForestVertEquivRaw k x y z).symm.bijective]
  repeat rw [natCard_subtype_sum]
  simp only [seqForestCoverHom_apply, seqForestVertEquivRaw, Equiv.coe_fn_symm_mk,
    seqForestCoverFun]
  rw [natCard_fin_unique _ v (fun _ => Iff.rfl),
    natCard_sigma_fin_unique _ _ (redPartner k v) hr_iff,
    natCard_sigma_fin_unique _ _ (bluePartner k v) hb_iff,
    natCard_sigma_fin_unique _ _ (redPartner k v) hr_iff,
    natCard_sigma_fin_unique _ _ (redPartner k (bluePartner k v)) hrb_iff,
    natCard_sigma_fin_unique _ _ (bluePartner k v) hb_iff,
    natCard_sigma_fin_unique _ _ v (fun _ => Iff.rfl)]
  ring

/-- Exact vertex fiber count over `v_{2j}` (`j ≤ k`) for `seqForestCoverHom`. -/
theorem seqForest_coversVertex_even {k : ℕ} {x y z : ℤ → ℕ}
    (hs : SeqSupportCond k x y z) {j : ℕ} (hj : j ≤ k) :
    coversVertexTimes (seqForestCoverHom y hs.toSeqBoundaryZero)
      ⟨2 * j, by omega⟩ (seqVertex0 k x y z j + 1) := by
  set v : Fin (2 * k + 2) := ⟨2 * j, by omega⟩
  rw [coversVertexTimes_def, seqForest_vertex_fiber_decomp]
  have hrv : ((redPartner k v).val : ℤ) = 2 * (j : ℤ) + 1 := by
    rw [redPartner_val_even ⟨j, by dsimp [v]; omega⟩]; dsimp [v]
  have hisoM : Nat.card {p : (i : Fin (2 * k + 1)) × Fin ((k + 1) * y i.val) //
      p.1.castSucc = v} = (k + 1) * y (2 * (j : ℤ)) := by
    let i₀ : Fin (2 * k + 1) := ⟨2 * j, by omega⟩
    rw [natCard_sigma_fin_unique _ (fun i : Fin (2 * k + 1) => i.castSucc = v) i₀ (fun i =>
      ⟨fun h => Fin.ext (by simpa [Fin.ext_iff, v, i₀] using h),
       fun h => by subst h; rfl⟩)]
    change (k + 1) * y ((2 * j : ℕ) : ℤ) = _; push_cast; rfl
  by_cases hj0 : j = 0
  · subst hj0
    have hbv : ((bluePartner k v).val : ℤ) = 0 := by rw [bluePartner_val_even ⟨0, rfl⟩]; rfl
    have hrbv : ((redPartner k (bluePartner k v)).val : ℤ) = 1 := by
      have hb0 : bluePartner k v = ⟨0, by omega⟩ :=
        Fin.ext (by rw [bluePartner_val_even ⟨0, rfl⟩]; rfl)
      rw [hb0, redPartner_val_even ⟨0, rfl⟩]; rfl
    have hisoP : Nat.card {p : (i : Fin (2 * k + 1)) × Fin ((k + 1) * y i.val) //
        p.1.succ = v} = 0 :=
      natCard_sigma_fin_empty _ (fun i : Fin (2 * k + 1) => i.succ = v) fun i hi => by
        have := congrArg Fin.val hi; simp [v] at this
    rw [hrv, hbv, hrbv, hisoM, hisoP, show (v.val : ℤ) = 0 from rfl, seqVertex0]
    simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add,
      hs.x_zero, hs.z_zero, hs.z_one, hs.x_neg (-1) (by omega), hs.y_neg (-1) (by omega),
      hs.z_neg (-2) (by omega), hs.z_neg (-1) (by omega)]; ring
  · have hbv_nat : (bluePartner k v).val = 2 * j - 1 := by
      rw [bluePartner_val_even ⟨j, by dsimp [v]; omega⟩]
    have hbv : ((bluePartner k v).val : ℤ) = 2 * (j : ℤ) - 1 := by omega
    have hrbv : ((redPartner k (bluePartner k v)).val : ℤ) = 2 * (j : ℤ) - 2 := by
      have ho : ¬ Even (bluePartner k v).val := by
        rw [hbv_nat]; exact Nat.not_even_iff_odd.mpr ⟨j - 1, by omega⟩
      rw [redPartner_val_odd ho, hbv_nat]; omega
    have hisoP : Nat.card {p : (i : Fin (2 * k + 1)) × Fin ((k + 1) * y i.val) //
        p.1.succ = v} = (k + 1) * y (2 * (j : ℤ) - 1) := by
      let i₀ : Fin (2 * k + 1) := ⟨2 * j - 1, by omega⟩
      rw [natCard_sigma_fin_unique _ (fun i : Fin (2 * k + 1) => i.succ = v) i₀ (fun i =>
        ⟨fun h => Fin.ext (by simp [Fin.ext_iff, v, i₀] at h ⊢; omega),
         fun h => Fin.ext (by subst h; simp [v, i₀]; omega)⟩)]
      change (k + 1) * y ((2 * j - 1 : ℕ) : ℤ) = _; congr 2; omega
    have hvz : (v.val : ℤ) = 2 * (j : ℤ) := by dsimp [v]
    rw [hrv, hbv, hrbv, hisoM, hisoP, hvz, seqVertex0]; ring

/-- Exact vertex fiber count over `v_{2j+1}` (`j ≤ k`) for `seqForestCoverHom`. -/
theorem seqForest_coversVertex_odd {k : ℕ} {x y z : ℤ → ℕ}
    (hs : SeqSupportCond k x y z) {j : ℕ} (hj : j ≤ k) :
    coversVertexTimes (seqForestCoverHom y hs.toSeqBoundaryZero)
      ⟨2 * j + 1, by omega⟩ (seqVertex1 k x y z j + 1) := by
  set v : Fin (2 * k + 2) := ⟨2 * j + 1, by omega⟩
  rw [coversVertexTimes_def, seqForest_vertex_fiber_decomp]
  have ho_v : ¬ Even v.val := Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
  have hrv : ((redPartner k v).val : ℤ) = 2 * (j : ℤ) := by
    rw [redPartner_val_odd ho_v]; dsimp [v]
  have hisoP : Nat.card {p : (i : Fin (2 * k + 1)) × Fin ((k + 1) * y i.val) //
      p.1.succ = v} = (k + 1) * y (2 * (j : ℤ)) := by
    let i₀ : Fin (2 * k + 1) := ⟨2 * j, by omega⟩
    rw [natCard_sigma_fin_unique _ (fun i : Fin (2 * k + 1) => i.succ = v) i₀ (fun i =>
      ⟨fun h => Fin.ext (by simp [Fin.ext_iff, v, i₀] at h ⊢; omega),
       fun h => Fin.ext (by subst h; simp [v, i₀])⟩)]
    change (k + 1) * y ((2 * j : ℕ) : ℤ) = _; push_cast; rfl
  have hvz : (v.val : ℤ) = 2 * (j : ℤ) + 1 := by dsimp [v]
  by_cases hjk : j = k
  · have hfix : bluePartner k v = v := by
      unfold bluePartner; simp [ho_v, show ¬ (v.val + 1 < 2 * k + 2) by dsimp [v]; omega]
    have hbv : ((bluePartner k v).val : ℤ) = 2 * (k : ℤ) + 1 := by rw [hfix, hvz, hjk]
    have hrbv : ((redPartner k (bluePartner k v)).val : ℤ) = 2 * (k : ℤ) := by rw [hfix, hrv, hjk]
    have hisoM : Nat.card {p : (i : Fin (2 * k + 1)) × Fin ((k + 1) * y i.val) //
        p.1.castSucc = v} = 0 :=
      natCard_sigma_fin_empty _ (fun i : Fin (2 * k + 1) => i.castSucc = v) fun i hi => by
        have := i.isLt; simp [Fin.ext_iff, v, hjk] at hi; omega
    rw [hrv, hbv, hrbv, hisoM, hisoP, hvz, seqVertex1, hjk]
    simp only [hs.x_last, hs.z_penult, hs.z_last,
      hs.x_gt (2 * (k : ℤ) + 2) (by omega), hs.y_gt (2 * (k : ℤ) + 1) (by omega),
      hs.z_gt (2 * (k : ℤ) + 2) (by omega), hs.z_gt (2 * (k : ℤ) + 3) (by omega)]; ring
  · have hbv_nat : (bluePartner k v).val = 2 * j + 2 := by
      rw [bluePartner_val_odd ho_v (by dsimp [v]; omega)]
    have hbv : ((bluePartner k v).val : ℤ) = 2 * (j : ℤ) + 2 := by omega
    have hrbv : ((redPartner k (bluePartner k v)).val : ℤ) = 2 * (j : ℤ) + 3 := by
      have he' : Even (bluePartner k v).val := ⟨j + 1, by rw [hbv_nat]; omega⟩
      rw [redPartner_val_even he', hbv_nat]; omega
    have hisoM : Nat.card {p : (i : Fin (2 * k + 1)) × Fin ((k + 1) * y i.val) //
        p.1.castSucc = v} = (k + 1) * y (2 * (j : ℤ) + 1) := by
      let i₀ : Fin (2 * k + 1) := ⟨2 * j + 1, by omega⟩
      rw [natCard_sigma_fin_unique _ (fun i : Fin (2 * k + 1) => i.castSucc = v) i₀ (fun i =>
        ⟨fun h => Fin.ext (by simpa [Fin.ext_iff, v, i₀] using h),
         fun h => by subst h; rfl⟩)]
      change (k + 1) * y ((2 * j + 1 : ℕ) : ℤ) = _; push_cast; rfl
    rw [hrv, hbv, hrbv, hisoM, hisoP, hvz, seqVertex1]; ring

private lemma natCard_edgeFiber_eq_color {V V' : Type*} {H : EdgeColoredGraph V}
    {F : EdgeColoredGraph V'} (φ : ColoredHom H F) (c : EdgeColor) {v₀ v₁ : V'}
    (hc : (F.coloring.labelGraph c).Adj v₀ v₁) :
    Nat.card {e' : H.graph.edgeSet // Sym2.map φ e'.1 = s(v₀, v₁)} =
      Nat.card {e' : (H.coloring.labelGraph c).edgeSet // Sym2.map φ e'.1 = s(v₀, v₁)} := by
  refine (Nat.card_eq_of_bijective
    (fun e' : {e' : (H.coloring.labelGraph c).edgeSet // Sym2.map φ e'.1 = s(v₀, v₁)} =>
      ⟨⟨e'.1.1, SimpleGraph.edgeSet_mono H.coloring.labelGraph_le e'.1.2⟩,
        e'.2⟩) ⟨?_, ?_⟩).symm
  · intro _ _ h; exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1) h))
  · rintro ⟨⟨e', he'⟩, hm⟩
    refine ⟨⟨⟨e', ?_⟩, hm⟩, rfl⟩
    induction e' using Sym2.ind with | _ u w =>
    rw [Sym2.map_mk] at hm
    have hc' : s(φ u, φ w) ∈ (F.coloring.labelGraph c).edgeSet := hm ▸ hc
    rw [SimpleGraph.mem_edgeSet] at hc' he'
    cases c with
    | red =>
      obtain ⟨_, hcol⟩ := (F.redGraph_adj (φ u) (φ w)).mp hc'
      exact (H.redGraph_adj u w).mpr ⟨he', (φ.map_color he').symm.trans hcol⟩
    | blue =>
      obtain ⟨_, hcol⟩ := (F.blueGraph_adj (φ u) (φ w)).mp hc'
      exact (H.blueGraph_adj u w).mpr ⟨he', (φ.map_color he').symm.trans hcol⟩

private lemma sym2_involutive_eq_iff {α : Type*} {f : α → α} (hf : Function.Involutive f)
    {u₀ u₁ : α} (hu : f u₀ = u₁) (i : α) : s(i, f i) = s(u₀, u₁) ↔ i = u₀ ∨ i = u₁ := by
  have hu' : f u₁ = u₀ := by rw [← hu, hf u₀]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases h with rfl | rfl
    · rw [hu]
    · rw [hu', Sym2.eq_swap]

/-- Exact edge fiber count over the red edge `{v_{2j}, v_{2j+1}}` (`j ≤ k`). -/
theorem seqForest_coversEdge_even {k : ℕ} {x : ℤ → ℕ} (y : ℤ → ℕ) {z : ℤ → ℕ}
    (hb : SeqBoundaryZero k x z) {j : ℕ} (hj : j ≤ k) :
    coversEdgeTimes (seqForestCoverHom y hb)
      ⟨s(⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩), altPath_adj.mpr (Or.inl rfl)⟩
      (seqEdge0 k x y z j + 1) := by
  set v₀ : Fin (2 * k + 2) := ⟨2 * j, by omega⟩
  set v₁ : Fin (2 * k + 2) := ⟨2 * j + 1, by omega⟩
  have hred : (altPath (2 * k + 1)).redGraph.Adj v₀ v₁ :=
    altPath_redGraph_adj.mpr (Or.inl ⟨rfl, ⟨j, by dsimp [v₀]; omega⟩⟩)
  have hrv₀ : redPartner k v₀ = v₁ :=
    Fin.ext (by rw [redPartner_val_even ⟨j, by dsimp [v₀]; omega⟩])
  have hv_ne : v₀ ≠ v₁ := fun h => by simp [Fin.ext_iff, v₀, v₁] at h
  have hpair_iff : ∀ i : Fin (2 * k + 2),
      s(i, redPartner k i) = s(v₀, v₁) ↔ i = v₀ ∨ i = v₁ :=
    sym2_involutive_eq_iff (redPartner_involutive k) hrv₀
  have hpath_iff : ∀ i : Fin (k + 1),
      s((⟨2 * i.val, by omega⟩ : Fin (2 * k + 2)), ⟨2 * i.val + 1, by omega⟩) = s(v₀, v₁) ↔
        i = ⟨j, by omega⟩ := fun i =>
    ⟨fun hs => by
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Fin.ext (by simp [Fin.ext_iff, v₀] at h1; omega)
      · simp [Fin.ext_iff, v₁] at h1; omega,
     fun h => by subst h; rfl⟩
  rw [coversEdgeTimes_def, natCard_edgeFiber_eq_color _ EdgeColor.red hred,
    ← EdgeColoredGraph.redGraph_def,
    natCard_subtype_of_bijective (seqForestRedEdgeOfRaw_bijective k x y z)]
  repeat rw [natCard_subtype_sum]
  simp only [seqForestRedEdgeOfRaw, Sym2.map_mk, seqForestCoverHom_apply, seqForestCoverFun,
    Fin.castSucc_mk, Fin.succ_mk]
  rw [natCard_fin_unique _ ⟨j, by omega⟩ hpath_iff,
    natCard_sigma_fin_pair _ _ v₀ v₁ hv_ne hpair_iff,
    natCard_sigma_fin_unique _ _ ⟨j, by omega⟩ hpath_iff,
    natCard_sigma_fin_pair _ _ v₀ v₁ hv_ne hpair_iff]
  change 1 + ((k + 1) * x ((2 * j : ℕ) : ℤ) + (k + 1) * x ((2 * j + 1 : ℕ) : ℤ) +
    ((k + 1) * y ((2 * j : ℕ) : ℤ) +
      ((k + 1) * z ((2 * j : ℕ) : ℤ) + (k + 1) * z ((2 * j + 1 : ℕ) : ℤ)))) = _
  push_cast; rw [seqEdge0]; ring

/-- Exact edge fiber count over the blue edge `{v_{2j+1}, v_{2j+2}}` (`j < k`). -/
theorem seqForest_coversEdge_odd {k : ℕ} {x : ℤ → ℕ} (y : ℤ → ℕ) {z : ℤ → ℕ}
    (hb : SeqBoundaryZero k x z) {j : ℕ} (hj : j < k) :
    coversEdgeTimes (seqForestCoverHom y hb)
      ⟨s(⟨2 * j + 1, by omega⟩, ⟨2 * j + 2, by omega⟩), altPath_adj.mpr (Or.inl rfl)⟩
      (seqEdge1 k x y z j + 1) := by
  set u₀ : Fin (2 * k + 2) := ⟨2 * j + 1, by omega⟩
  set u₁ : Fin (2 * k + 2) := ⟨2 * j + 2, by omega⟩
  set w₀ : Fin (2 * k + 2) := ⟨2 * j, by omega⟩
  set w₁ : Fin (2 * k + 2) := ⟨2 * j + 3, by omega⟩
  have hblue : (altPath (2 * k + 1)).blueGraph.Adj u₀ u₁ :=
    altPath_blueGraph_adj.mpr (Or.inl ⟨rfl, ⟨j, rfl⟩⟩)
  have hbu₀ : bluePartner k u₀ = u₁ := Fin.ext (bluePartner_val_odd
    (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩) (by dsimp [u₀]; omega))
  have hu_ne : u₀ ≠ u₁ := fun h => by simp [Fin.ext_iff, u₀, u₁] at h
  have hw_ne : w₀ ≠ w₁ := fun h => by simp [Fin.ext_iff, w₀, w₁] at h
  have hrw₀ : redPartner k u₀ = w₀ :=
    Fin.ext (by rw [redPartner_val_odd (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩)]; rfl)
  have hrw₁ : redPartner k u₁ = w₁ :=
    Fin.ext (by rw [redPartner_val_even ⟨j + 1, by dsimp [u₁]; omega⟩])
  have hbpair : ∀ i : Fin (2 * k + 2),
      s(i, bluePartner k i) = s(u₀, u₁) ↔ i = u₀ ∨ i = u₁ :=
    sym2_involutive_eq_iff (bluePartner_involutive k) hbu₀
  have hbswap : ∀ i : Fin (2 * k + 2),
      s(bluePartner k i, i) = s(u₀, u₁) ↔ i = u₀ ∨ i = u₁ := fun i => by
    rw [Sym2.eq_swap (a := bluePartner k i)]; exact hbpair i
  have hrbpair : ∀ i : Fin (2 * k + 2),
      s(redPartner k i, bluePartner k (redPartner k i)) = s(u₀, u₁) ↔ i = w₀ ∨ i = w₁ := fun i => by
    rw [hbpair (redPartner k i), (redPartner_involutive k).eq_iff,
      (redPartner_involutive k).eq_iff, hrw₀, hrw₁]
  have hpath_iff : ∀ i : Fin k,
      s((⟨2 * i.val + 1, by omega⟩ : Fin (2 * k + 2)), ⟨2 * i.val + 2, by omega⟩) = s(u₀, u₁) ↔
        i = ⟨j, hj⟩ := fun i =>
    ⟨fun hs => by
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Fin.ext (by simp [Fin.ext_iff, u₀] at h1; omega)
      · simp [Fin.ext_iff, u₁] at h1; omega,
     fun h => by subst h; rfl⟩
  rw [coversEdgeTimes_def, natCard_edgeFiber_eq_color _ EdgeColor.blue hblue,
    ← EdgeColoredGraph.blueGraph_def,
    natCard_subtype_of_bijective (seqForestBlueEdgeOfRaw_bijective k x y z)]
  repeat rw [natCard_subtype_sum]
  simp only [seqForestBlueEdgeOfRaw, Sym2.map_mk, seqForestCoverHom_apply, seqForestCoverFun,
    Fin.castSucc_mk, Fin.succ_mk]
  rw [natCard_fin_unique _ ⟨j, hj⟩ hpath_iff,
    natCard_sigma_fin_pair _ _ u₀ u₁ hu_ne hbpair,
    natCard_sigma_fin_unique _ _ ⟨j, hj⟩ hpath_iff,
    natCard_sigma_fin_pair _ _ w₀ w₁ hw_ne hrbpair,
    natCard_sigma_fin_pair _ _ u₀ u₁ hu_ne hbpair,
    natCard_sigma_fin_pair _ _ u₀ u₁ hu_ne hbswap]
  change 1 + (k * x ((2 * j + 1 : ℕ) : ℤ) + k * x ((2 * j + 2 : ℕ) : ℤ) +
    ((k + 1) * y ((2 * j + 1 : ℕ) : ℤ) +
      ((k + 1) * z ((2 * j : ℕ) : ℤ) + (k + 1) * z ((2 * j + 3 : ℕ) : ℤ) +
        (k * z ((2 * j + 1 : ℕ) : ℤ) + k * z ((2 * j + 2 : ℕ) : ℤ) +
          (k * z ((2 * j + 1 : ℕ) : ℤ) + k * z ((2 * j + 2 : ℕ) : ℤ)))))) = _
  push_cast; rw [seqEdge1]; ring

private lemma fin_oddPath_vert_cases {k : ℕ} (v : Fin (2 * k + 2)) :
    (∃ (j : ℕ) (hj : j ≤ k), v = ⟨2 * j, by omega⟩) ∨
      (∃ (j : ℕ) (hj : j ≤ k), v = ⟨2 * j + 1, by omega⟩) := by
  have hv := v.isLt
  by_cases he : Even v.val
  · rcases he with ⟨j, _⟩; exact Or.inl ⟨j, by omega, Fin.ext (by dsimp; omega)⟩
  · rcases Nat.not_even_iff_odd.mp he with ⟨j, _⟩
    exact Or.inr ⟨j, by omega, Fin.ext (by dsimp; omega)⟩

private lemma altPath_odd_edge_cases {k : ℕ} (e : (altPath (2 * k + 1)).graph.edgeSet) :
    (∃ (j : ℕ) (hj : j ≤ k),
      e = ⟨s(⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩), altPath_adj.mpr (Or.inl rfl)⟩) ∨
    (∃ (j : ℕ) (hj : j < k),
      e = ⟨s(⟨2 * j + 1, by omega⟩, ⟨2 * j + 2, by omega⟩), altPath_adj.mpr (Or.inl rfl)⟩) := by
  rcases e with ⟨e, he⟩; revert he; induction e using Sym2.ind with | _ u v =>
  intro he; have hu := u.isLt; have hv := v.isLt
  change (altPath (2 * k + 1)).graph.Adj u v at he
  rcases altPath_adj.mp he with huv | hvu
  · by_cases heu : Even u.val
    · rcases heu with ⟨j, _⟩; refine Or.inl ⟨j, by omega, Subtype.ext ?_⟩
      simp [show u = ⟨2 * j, by omega⟩ from Fin.ext (by dsimp; omega),
        show v = ⟨2 * j + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    · rcases Nat.not_even_iff_odd.mp heu with ⟨j, _⟩; refine Or.inr ⟨j, by omega, Subtype.ext ?_⟩
      simp [show u = ⟨2 * j + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        show v = ⟨2 * j + 2, by omega⟩ from Fin.ext (by dsimp; omega)]
  · by_cases hev : Even v.val
    · rcases hev with ⟨j, _⟩; refine Or.inl ⟨j, by omega, Subtype.ext ?_⟩
      simp [show v = ⟨2 * j, by omega⟩ from Fin.ext (by dsimp; omega),
        show u = ⟨2 * j + 1, by omega⟩ from Fin.ext (by dsimp; omega), Sym2.eq_swap]
    · rcases Nat.not_even_iff_odd.mp hev with ⟨j, _⟩; refine Or.inr ⟨j, by omega, Subtype.ext ?_⟩
      simp [show v = ⟨2 * j + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        show u = ⟨2 * j + 2, by omega⟩ from Fin.ext (by dsimp; omega), Sym2.eq_swap]

/-! ### Canonical odd-path forest specialization and density lower bound -/

/-- Vertex type of the canonical odd-path forest `oddForest k`. -/
abbrev OddForestVert (k : ℕ) : Type := SeqForestVert k (seqX k) (seqY k) (seqZ k)

/-- The canonical red/blue edge-colored forest `oddForest k` associated to `altPath (2 * k + 1)`. -/
def oddForest (k : ℕ) : EdgeColoredGraph (OddForestVert k) :=
  seqForest k (seqX k) (seqY k) (seqZ k)

/-- Definitional unfolding of `oddForest`. -/
theorem oddForest_def (k : ℕ) : oddForest k = seqForest k (seqX k) (seqY k) (seqZ k) := by rfl

/-- The underlying graph of `oddForest k` is acyclic. -/
theorem oddForest_isAcyclic (k : ℕ) : (oddForest k).graph.IsAcyclic :=
  seqForest_isAcyclic k (seqX k) (seqY k) (seqZ k)

/-- Uniform vertex and edge covering multiplicity `k * (k + 1) ^ 2 * (2 * k + 1) + 1` of
`oddForestCoverHom k`. -/
def oddCoverMult (k : ℕ) : ℕ := k * (k + 1) ^ 2 * (2 * k + 1) + 1

/-- Definitional unfolding of `oddCoverMult`. -/
theorem oddCoverMult_def (k : ℕ) : oddCoverMult k = k * (k + 1) ^ 2 * (2 * k + 1) + 1 := by rfl

/-- Boundary vanishing holds for `(seqX k, seqZ k)` for every `k`. -/
theorem oddSeqBoundaryZero (k : ℕ) : SeqBoundaryZero k (seqX k) (seqZ k) :=
  ⟨seqX_zero k, seqX_last k, seqZ_zero k, seqZ_one k, seqZ_penult k, seqZ_last k⟩

/-- Support and boundary conditions hold for `(seqX k, seqY k, seqZ k)` for every `k`. -/
theorem oddSeqSupportCond (k : ℕ) : SeqSupportCond k (seqX k) (seqY k) (seqZ k) :=
  ⟨oddSeqBoundaryZero k, seqX_of_neg k, seqY_of_neg k, seqZ_of_neg k,
    seqX_of_gt k, seqY_of_gt k, seqZ_of_gt k⟩

/-- Canonical covering homomorphism from `oddForest k` onto `altPath (2 * k + 1)`. -/
def oddForestCoverHom (k : ℕ) : ColoredHom (oddForest k) (altPath (2 * k + 1)) :=
  seqForestCoverHom (seqY k) (oddSeqBoundaryZero k)

/-- Uniqueness of `oddForestCoverHom k` among homomorphisms fixing `.path 0 ↦ 0` and mapping each
`.isoMinus j r` to `j.castSucc`. -/
theorem oddForestCoverHom_unique (k : ℕ)
    (ψ : ColoredHom (oddForest k) (altPath (2 * k + 1))) (h0 : ψ (.path 0) = 0)
    (hiso : ∀ (j : Fin (2 * k + 1)) (r : Fin ((k + 1) * seqY k j.val)),
      ψ (.isoMinus j r) = j.castSucc) :
    ψ = oddForestCoverHom k :=
  seqForestCoverHom_unique (seqY k) (oddSeqBoundaryZero k) ψ h0 hiso

/-- For `1 ≤ k`, `oddForestCoverHom k` covers every vertex of `altPath (2 * k + 1)` exactly
`oddCoverMult k` times. -/
theorem oddForest_coversVertex {k : ℕ} (hk : 1 ≤ k) (v : Fin (2 * k + 2)) :
    coversVertexTimes (oddForestCoverHom k) v (oddCoverMult k) := by
  rcases fin_oddPath_vert_cases v with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have h := seqForest_coversVertex_even (oddSeqSupportCond k) hj
    rwa [show seqVertex0 k (seqX k) (seqY k) (seqZ k) j = cVertex0 k j from rfl,
      vertexCovered_even k hk j hj] at h
  · have h := seqForest_coversVertex_odd (oddSeqSupportCond k) hj
    rwa [show seqVertex1 k (seqX k) (seqY k) (seqZ k) j = cVertex1 k j from rfl,
      vertexCovered_odd k hk j hj] at h

/-- For `1 ≤ k`, `oddForestCoverHom k` covers every edge of `altPath (2 * k + 1)` exactly
`oddCoverMult k` times. -/
theorem oddForest_coversEdge {k : ℕ} (hk : 1 ≤ k)
    (e : (altPath (2 * k + 1)).graph.edgeSet) :
    coversEdgeTimes (oddForestCoverHom k) e (oddCoverMult k) := by
  rcases altPath_odd_edge_cases e with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have h := seqForest_coversEdge_even (seqY k) (oddSeqBoundaryZero k) hj
    rwa [show seqEdge0 k (seqX k) (seqY k) (seqZ k) j = cEdge0 k j from rfl,
      edgeCovered_even k hk j hj] at h
  · have h := seqForest_coversEdge_odd (seqY k) (oddSeqBoundaryZero k) hj
    rwa [show seqEdge1 k (seqX k) (seqY k) (seqZ k) j = cEdge1 k j from rfl,
      edgeCovered_odd k hk j (by omega)] at h

/-- Exact vertex count of `OddForestVert k` (`1 ≤ k`). -/
theorem card_oddForestVert {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (OddForestVert k) = oddCoverMult k * (2 * k + 2) := by
  simpa [Fintype.card_fin] using
    fintype_card_eq_mul_of_coversVertexTimes (oddForest_coversVertex hk)

/-- Exact total edge count of `oddForest k` (`1 ≤ k`). -/
theorem oddForest_edgeCount {k : ℕ} (hk : 1 ≤ k) :
    (oddForest k).edgeCount = oddCoverMult k * (2 * k + 1) := by
  simpa [altPath_edgeCount] using edgeCount_eq_mul_of_coversEdgeTimes (oddForest_coversEdge hk)

/-- Exact red edge count of `oddForest k` (`1 ≤ k`). -/
theorem oddForest_redEdgeCount {k : ℕ} (hk : 1 ≤ k) :
    (oddForest k).redEdgeCount = oddCoverMult k * (k + 1) := by
  simpa [altPath_redEdgeCount_odd] using
    redEdgeCount_eq_mul_of_coversEdgeTimes (oddForest_coversEdge hk)

/-- Exact blue edge count of `oddForest k` (`1 ≤ k`). -/
theorem oddForest_blueEdgeCount {k : ℕ} (hk : 1 ≤ k) :
    (oddForest k).blueEdgeCount = oddCoverMult k * k := by
  simpa [altPath_blueEdgeCount_odd] using
    blueEdgeCount_eq_mul_of_coversEdgeTimes (oddForest_coversEdge hk)

/-- Red-to-blue edge-count ratio identity `k * e_R(oddForest k) = (k + 1) * e_B(oddForest k)`. -/
theorem oddForest_red_blue_ratio {k : ℕ} (hk : 1 ≤ k) :
    k * (oddForest k).redEdgeCount = (k + 1) * (oddForest k).blueEdgeCount := by
  rw [oddForest_redEdgeCount hk, oddForest_blueEdgeCount hk]; ring

/-- For `1 ≤ k`, `oddForest k` has strictly more edges than `altPath (2 * k + 1)`. -/
theorem altPath_edgeCount_lt_oddForest {k : ℕ} (hk : 1 ≤ k) :
    (altPath (2 * k + 1)).edgeCount < (oddForest k).edgeCount := by
  rw [altPath_edgeCount, oddForest_edgeCount hk, oddCoverMult]
  have : 0 < k * (k + 1) ^ 2 * (2 * k + 1) := by positivity
  nlinarith

/-- Normalized homomorphism density lower bound comparing `altPath (2 * k + 1)` and
`oddForest k` in any finite edge-colored graph `G`. -/
theorem homDensity_altPath_le_oddForest {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath (2 * k + 1)) G ^ (1 / ((altPath (2 * k + 1)).edgeCount : ℝ)) ≤
      homDensity (oddForest k) G ^ (1 / ((oddForest k).edgeCount : ℝ)) :=
  homDensity_altPath_le_of_covers_mul (oddForest k) (oddForest_isAcyclic k) (by omega) G
    (oddForestCoverHom k) (oddCoverMult k) (oddForest_coversVertex hk) (oddForest_coversEdge hk)

/-! ### Concrete five-edge alternating path forest example (`k = 2`, multiplicity `76`) -/

/-- Leaf multiplicity sequence `[0, 13, 7, 7, 13, 0]` for the five-edge example forest. -/
def h5SeqX (n : ℤ) : ℕ := if n = 1 ∨ n = 4 then 13 else if n = 2 ∨ n = 3 then 7 else 0

/-- Isolated-edge multiplicity sequence `[12, 0, 1, 0, 12]` for the five-edge example forest. -/
def h5SeqY (n : ℤ) : ℕ := if n = 0 ∨ n = 4 then 12 else if n = 2 then 1 else 0

/-- Pendant two-path multiplicity sequence `[0, 0, 5, 5, 0, 0]` for the five-edge example forest. -/
def h5SeqZ (n : ℤ) : ℕ := if n = 2 ∨ n = 3 then 5 else 0

private lemma h5SeqSupportCond : SeqSupportCond 2 h5SeqX h5SeqY h5SeqZ :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    fun _ _ => by unfold h5SeqX; split_ifs <;> omega,
    fun _ _ => by unfold h5SeqY; split_ifs <;> omega,
    fun _ _ => by unfold h5SeqZ; split_ifs <;> omega,
    fun _ _ => by unfold h5SeqX; split_ifs <;> omega,
    fun _ _ => by unfold h5SeqY; split_ifs <;> omega,
    fun _ _ => by unfold h5SeqZ; split_ifs <;> omega⟩

/-- Concrete red/blue forest for the five-edge alternating path with uniform covering
multiplicity `76`. -/
def h5FigureForest : EdgeColoredGraph (SeqForestVert 2 h5SeqX h5SeqY h5SeqZ) :=
  seqForest 2 h5SeqX h5SeqY h5SeqZ

/-- The concrete five-edge forest `h5FigureForest` is acyclic. -/
theorem h5FigureForest_isAcyclic : h5FigureForest.graph.IsAcyclic :=
  seqForest_isAcyclic 2 h5SeqX h5SeqY h5SeqZ

/-- Canonical covering homomorphism from `h5FigureForest` onto `altPath 5`. -/
def h5FigureCoverHom : ColoredHom h5FigureForest (altPath 5) :=
  seqForestCoverHom h5SeqY h5SeqSupportCond.toSeqBoundaryZero

/-- Every vertex of `altPath 5` is covered `76` times by `h5FigureCoverHom`. -/
theorem h5FigureForest_coversVertex (v : Fin 6) :
    coversVertexTimes h5FigureCoverHom v 76 := by
  rcases fin_oddPath_vert_cases (k := 2) v with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have h := seqForest_coversVertex_even h5SeqSupportCond hj
    rwa [show seqVertex0 2 h5SeqX h5SeqY h5SeqZ j + 1 = 76 by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide] at h
  · have h := seqForest_coversVertex_odd h5SeqSupportCond hj
    rwa [show seqVertex1 2 h5SeqX h5SeqY h5SeqZ j + 1 = 76 by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide] at h

/-- Every edge of `altPath 5` is covered `76` times by `h5FigureCoverHom`. -/
theorem h5FigureForest_coversEdge (e : (altPath 5).graph.edgeSet) :
    coversEdgeTimes h5FigureCoverHom e 76 := by
  rcases altPath_odd_edge_cases (k := 2) e with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have h := seqForest_coversEdge_even h5SeqY h5SeqSupportCond.toSeqBoundaryZero hj
    rwa [show seqEdge0 2 h5SeqX h5SeqY h5SeqZ j + 1 = 76 by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide] at h
  · have h := seqForest_coversEdge_odd h5SeqY h5SeqSupportCond.toSeqBoundaryZero hj
    rwa [show seqEdge1 2 h5SeqX h5SeqY h5SeqZ j + 1 = 76 by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide] at h

end Papers.arxiv_2505_03903
