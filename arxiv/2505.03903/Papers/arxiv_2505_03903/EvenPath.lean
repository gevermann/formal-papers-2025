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
public import Papers.arxiv_2505_03903.PathEntropy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Even-Length Alternating Paths via Auxiliary Forests and Entropy

This module constructs the edge-colored auxiliary forest `evenForest k` associated with the
even-length alternating path `altPath (2 * k)`, establishes its 3-fold vertex-and-edge covering
homomorphism onto `altPath (2 * k)`, proves both the entropy lower bound and the degree-and-edge
upper bound on `homDensity (evenForest k) G`, and deduces the sharp `(1 / 2) ^ (2 * k)`
homomorphism-density bound for `altPath (2 * k)`.

## Main declarations

- `EvenForestVert`, `evenForest`: the `(6 * k + 3)`-vertex, `(6 * k)`-edge red/blue forest built
  from `altPath (2 * k)` by attaching one red leaf and one blue leaf at each interior path vertex
  together with one isolated red edge and one isolated blue edge.
- `evenForest_isAcyclic`, `card_evenForestVert`, `evenForest_redEdgeCount`,
  `evenForest_blueEdgeCount`, `evenForest_edgeCount`: structural and counting properties of
  `evenForest k`.
- `evenForestCoverHom`, `coversVertexTimes_evenForestCoverHom`,
  `coversEdgeTimes_evenForestCoverHom`: the 3-fold covering homomorphism onto `altPath (2 * k)`.
- `homDensity_altPath_even_le_evenForest`, `homDensity_altPath_even_pow_three_le`,
  `homCount_evenForest`, `homDensity_evenForest_le`: lower and upper bounds relating
  `altPath (2 * k)` and `evenForest k`.
- `homDensity_altPath_even_le`, `homCount_altPath_even_le`, `homDensity_altPath_even_self_pos`:
  the main `(1 / 2) ^ (2 * k)` density bound, exact natural-number homomorphism count bound, and
  positivity witness.

## Source correspondence

In `SemiInducibility.tex` (`arXiv:2505.03903v1`,
`arXiv:2505.03903`):
- `\label{thm:even}` (Section 1, lines 91–95): `homDensity_altPath_even_le`,
  `homCount_altPath_even_le`.
- `\label{fig:H2k}` and Section 2 (`\label{sec:sketch}`, lines 358–439): `EvenForestVert`,
  `evenForest`, `evenForest_isAcyclic`, `evenForestCoverHom`,
  `coversVertexTimes_evenForestCoverHom`, `coversEdgeTimes_evenForestCoverHom`,
  `homDensity_altPath_even_le_evenForest`, `homCount_evenForest`, `homDensity_evenForest_le`.

All results in this module are proved under **standard Lean axioms**.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2505_03903

/-! ### Vertex type and construction of the even-path auxiliary forest -/

/-- Vertex type of the auxiliary forest associated with `altPath (2 * k)`: a base path of
`2 * k + 1` vertices, one red leaf and one blue leaf attached to each of the `2 * k - 1` interior
path vertices, one isolated red edge, and one isolated blue edge. -/
inductive EvenForestVert (k : ℕ) : Type
  | path (j : Fin (2 * k + 1))
  | redLeaf (j : Fin (2 * k - 1))
  | blueLeaf (j : Fin (2 * k - 1))
  | isoRed (b : Fin 2)
  | isoBlue (b : Fin 2)
  deriving DecidableEq, Repr

private def evenForestVertSumEquiv (k : ℕ) :
    EvenForestVert k ≃
      Fin (2 * k + 1) ⊕ Fin (2 * k - 1) ⊕ Fin (2 * k - 1) ⊕ Fin 2 ⊕ Fin 2 where
  toFun
    | .path j => Sum.inl j
    | .redLeaf j => Sum.inr (Sum.inl j)
    | .blueLeaf j => Sum.inr (Sum.inr (Sum.inl j))
    | .isoRed b => Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))
    | .isoBlue b => Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))
  invFun
    | Sum.inl j => .path j
    | Sum.inr (Sum.inl j) => .redLeaf j
    | Sum.inr (Sum.inr (Sum.inl j)) => .blueLeaf j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) => .isoRed b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) => .isoBlue b
  left_inv u := by cases u <;> rfl
  right_inv s := by rcases s with j | j | j | b | b <;> rfl

instance instFiniteEvenForestVert (k : ℕ) : Finite (EvenForestVert k) :=
  Finite.of_equiv _ (evenForestVertSumEquiv k).symm

noncomputable instance instFintypeEvenForestVert (k : ℕ) : Fintype (EvenForestVert k) :=
  Fintype.ofFinite (EvenForestVert k)

instance instNonemptyEvenForestVert (k : ℕ) : Nonempty (EvenForestVert k) :=
  ⟨.path 0⟩

/-- For `1 ≤ k`, `EvenForestVert k` has `6 * k + 3` vertices. -/
theorem card_evenForestVert {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (EvenForestVert k) = 6 * k + 3 := by
  rw [Fintype.card_congr (evenForestVertSumEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private def evenForestRedAdj (k : ℕ) : EvenForestVert k → EvenForestVert k → Prop
  | .path u, .path v => (u.val + 1 = v.val ∧ Even u.val) ∨ (v.val + 1 = u.val ∧ Even v.val)
  | .path u, .redLeaf j => u.val = j.val + 1
  | .redLeaf j, .path u => u.val = j.val + 1
  | .isoRed a, .isoRed b => a ≠ b
  | _, _ => False

private instance (k : ℕ) : DecidableRel (evenForestRedAdj k) := fun x y => by
  cases x <;> cases y <;> unfold evenForestRedAdj <;> infer_instance

private def evenForestBlueAdj (k : ℕ) : EvenForestVert k → EvenForestVert k → Prop
  | .path u, .path v => (u.val + 1 = v.val ∧ Odd u.val) ∨ (v.val + 1 = u.val ∧ Odd v.val)
  | .path u, .blueLeaf j => u.val = j.val + 1
  | .blueLeaf j, .path u => u.val = j.val + 1
  | .isoBlue a, .isoBlue b => a ≠ b
  | _, _ => False

private instance (k : ℕ) : DecidableRel (evenForestBlueAdj k) := fun x y => by
  cases x <;> cases y <;> unfold evenForestBlueAdj <;> infer_instance

private def evenForestRedGraph (k : ℕ) : SimpleGraph (EvenForestVert k) where
  Adj := evenForestRedAdj k
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only [evenForestRedAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x <;> simp only [evenForestRedAdj] at h
    · omega
    · exact h rfl⟩

private instance (k : ℕ) : DecidableRel (evenForestRedGraph k).Adj :=
  inferInstanceAs (DecidableRel (evenForestRedAdj k))

private def evenForestBlueGraph (k : ℕ) : SimpleGraph (EvenForestVert k) where
  Adj := evenForestBlueAdj k
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only [evenForestBlueAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x <;> simp only [evenForestBlueAdj] at h
    · omega
    · exact h rfl⟩

private instance (k : ℕ) : DecidableRel (evenForestBlueGraph k).Adj :=
  inferInstanceAs (DecidableRel (evenForestBlueAdj k))

private theorem disjoint_evenForestRed_blue (k : ℕ) :
    Disjoint (evenForestRedGraph k) (evenForestBlueGraph k) := by
  rw [SimpleGraph.disjoint_left]
  intro x y hr hb
  cases x <;> cases y <;>
    simp only [evenForestRedGraph, evenForestBlueGraph, evenForestRedAdj, evenForestBlueAdj]
      at hr hb
  exact SimpleGraph.disjoint_left.mp (altPath (2 * k)).disjoint_redGraph_blueGraph _ _
    (altPath_redGraph_adj.mpr hr) (altPath_blueGraph_adj.mpr hb)

/-- The auxiliary red/blue forest associated with the even alternating path `altPath (2 * k)`. -/
def evenForest (k : ℕ) : EdgeColoredGraph (EvenForestVert k) where
  graph := evenForestRedGraph k ⊔ evenForestBlueGraph k
  coloring := SimpleGraph.EdgeLabeling.mk
    (fun u v _ => if (evenForestRedGraph k).Adj u v then EdgeColor.red else EdgeColor.blue)
    (fun u v _ => by simp [(evenForestRedGraph k).adj_comm])

private instance (k : ℕ) : DecidableRel (evenForest k).graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((evenForestRedGraph k).Adj u v ∨ (evenForestBlueGraph k).Adj u v))

private theorem evenForest_redGraph_eq (k : ℕ) :
    (evenForest k).redGraph = evenForestRedGraph k := by
  ext u v
  rw [EdgeColoredGraph.redGraph_adj]
  constructor
  · rintro ⟨_, hc⟩
    change (if (evenForestRedGraph k).Adj u v then EdgeColor.red else EdgeColor.blue) =
      EdgeColor.red at hc
    split_ifs at hc with hr
    exact hr
  · intro hr
    refine ⟨Or.inl hr, ?_⟩
    change (if (evenForestRedGraph k).Adj u v then EdgeColor.red else EdgeColor.blue) =
      EdgeColor.red
    simp [hr]

private theorem evenForest_blueGraph_eq (k : ℕ) :
    (evenForest k).blueGraph = evenForestBlueGraph k := by
  ext u v
  rw [EdgeColoredGraph.blueGraph_adj]
  constructor
  · rintro ⟨hadj, hc⟩
    change (if (evenForestRedGraph k).Adj u v then EdgeColor.red else EdgeColor.blue) =
      EdgeColor.blue at hc
    split_ifs at hc with hr
    rcases hadj with hr' | hb
    · exact False.elim (hr hr')
    · exact hb
  · intro hb
    have hnr : ¬ (evenForestRedGraph k).Adj u v :=
      fun hr => SimpleGraph.disjoint_left.mp (disjoint_evenForestRed_blue k) u v hr hb
    refine ⟨Or.inr hb, ?_⟩
    change (if (evenForestRedGraph k).Adj u v then EdgeColor.red else EdgeColor.blue) =
      EdgeColor.blue
    simp [hnr]

private def evenForestRank (k : ℕ) : EvenForestVert k → ℕ
  | .path j => j.val
  | _ => 2 * k + 1

private lemma evenForest_adj_path_le {k : ℕ} {j : Fin (2 * k + 1)} {u : EvenForestVert k}
    (hu : (evenForest k).graph.Adj (.path j) u)
    (hfu : evenForestRank k u ≤ evenForestRank k (.path j)) :
    ∃ i : Fin (2 * k + 1), u = .path i ∧ i.val + 1 = j.val := by
  cases u with
  | path i =>
    refine ⟨i, rfl, ?_⟩
    have hle : i.val ≤ j.val := hfu
    rcases hu with hr | hb
    · rcases hr with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
    · rcases hb with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
  | _ =>
    have hlt := j.isLt
    have hge : 2 * k + 1 ≤ j.val := hfu
    omega

private lemma evenForest_non_path_unique {k : ℕ} {z u : EvenForestVert k}
    (h : (evenForest k).graph.Adj z u) :
    (∀ j, z = .redLeaf j → u = .path ⟨j.val + 1, by omega⟩) ∧
    (∀ j, z = .blueLeaf j → u = .path ⟨j.val + 1, by omega⟩) ∧
    (∀ b, z = .isoRed b → ∃ a : Fin 2, u = .isoRed a ∧ b ≠ a) ∧
    (∀ b, z = .isoBlue b → ∃ a : Fin 2, u = .isoBlue a ∧ b ≠ a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro j rfl
    rcases h with hr | hb
    · cases u <;> simp only [evenForestRedGraph, evenForestRedAdj] at hr
      exact congrArg EvenForestVert.path (Fin.ext hr)
    · cases u <;> simp only [evenForestBlueGraph, evenForestBlueAdj] at hb
  · rintro j rfl
    rcases h with hr | hb
    · cases u <;> simp only [evenForestRedGraph, evenForestRedAdj] at hr
    · cases u <;> simp only [evenForestBlueGraph, evenForestBlueAdj] at hb
      exact congrArg EvenForestVert.path (Fin.ext hb)
  · rintro b rfl
    rcases h with hr | hb
    · cases u <;> simp only [evenForestRedGraph, evenForestRedAdj] at hr
      exact ⟨_, rfl, hr⟩
    · cases u <;> simp only [evenForestBlueGraph, evenForestBlueAdj] at hb
  · rintro b rfl
    rcases h with hr | hb
    · cases u <;> simp only [evenForestRedGraph, evenForestRedAdj] at hr
    · cases u <;> simp only [evenForestBlueGraph, evenForestBlueAdj] at hb
      exact ⟨_, rfl, hb⟩

/-- The underlying simple graph of `evenForest k` is acyclic for every `k`. -/
theorem evenForest_isAcyclic (k : ℕ) : (evenForest k).graph.IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (evenForestRank k)
    fun z u w hu hw hfu hfw => ?_
  cases z with
  | path j =>
    obtain ⟨iu, rfl, hiu⟩ := evenForest_adj_path_le hu hfu
    obtain ⟨iw, rfl, hiw⟩ := evenForest_adj_path_le hw hfw
    exact congrArg EvenForestVert.path (Fin.ext (by omega))
  | redLeaf j =>
    exact ((evenForest_non_path_unique hu).1 j rfl).trans
      ((evenForest_non_path_unique hw).1 j rfl).symm
  | blueLeaf j =>
    exact ((evenForest_non_path_unique hu).2.1 j rfl).trans
      ((evenForest_non_path_unique hw).2.1 j rfl).symm
  | isoRed b =>
    obtain ⟨au, rfl, hau⟩ := (evenForest_non_path_unique hu).2.2.1 b rfl
    obtain ⟨aw, rfl, haw⟩ := (evenForest_non_path_unique hw).2.2.1 b rfl
    exact congrArg EvenForestVert.isoRed (Fin.ext (by omega))
  | isoBlue b =>
    obtain ⟨au, rfl, hau⟩ := (evenForest_non_path_unique hu).2.2.2 b rfl
    obtain ⟨aw, rfl, haw⟩ := (evenForest_non_path_unique hw).2.2.2 b rfl
    exact congrArg EvenForestVert.isoBlue (Fin.ext (by omega))

/-! ### Three-fold covering homomorphism onto `altPath (2 * k)` -/

private def evenForestCoverFun (k : ℕ) (hk : 1 ≤ k) :
    EvenForestVert k → Fin (2 * k + 1)
  | .path j => j
  | .redLeaf j =>
      if Even (j.val + 1) then ⟨j.val + 2, by omega⟩ else ⟨j.val, by omega⟩
  | .blueLeaf j =>
      if Even (j.val + 1) then ⟨j.val, by omega⟩ else ⟨j.val + 2, by omega⟩
  | .isoRed 0 => ⟨0, by omega⟩
  | .isoRed 1 => ⟨1, by omega⟩
  | .isoBlue 0 => ⟨2 * k - 1, by omega⟩
  | .isoBlue 1 => ⟨2 * k, by omega⟩

/-- The 3-fold color-preserving covering homomorphism from `evenForest k` onto
`altPath (2 * k)`. -/
def evenForestCoverHom (k : ℕ) (hk : 1 ≤ k) :
    ColoredHom (evenForest k) (altPath (2 * k)) :=
  (ColoredHom.equivSubtype (evenForest k) (altPath (2 * k))).symm
    ⟨evenForestCoverFun k hk, fun x y => by
      rw [evenForest_redGraph_eq, evenForest_blueGraph_eq]
      constructor
      · intro hr
        rw [altPath_redGraph_adj]
        cases x <;> cases y <;>
          simp only [evenForestRedGraph, evenForestRedAdj] at hr
        · exact hr
        · rename_i u j
          dsimp only [evenForestCoverFun]
          split_ifs with he
          · exact Or.inl ⟨by dsimp; omega, hr ▸ he⟩
          · have hej : Even j.val := by rw [Nat.even_iff] at he ⊢; omega
            exact Or.inr ⟨by dsimp; omega, hej⟩
        · rename_i j u
          dsimp only [evenForestCoverFun]
          split_ifs with he
          · exact Or.inr ⟨by dsimp; omega, hr ▸ he⟩
          · have hej : Even j.val := by rw [Nat.even_iff] at he ⊢; omega
            exact Or.inl ⟨by dsimp; omega, hej⟩
        · rename_i a b
          fin_cases a <;> fin_cases b
          · exact False.elim (hr rfl)
          · exact Or.inl ⟨rfl, Even.zero⟩
          · exact Or.inr ⟨rfl, Even.zero⟩
          · exact False.elim (hr rfl)
      · intro hb
        rw [altPath_blueGraph_adj]
        cases x <;> cases y <;>
          simp only [evenForestBlueGraph, evenForestBlueAdj] at hb
        · exact hb
        · rename_i u j
          dsimp only [evenForestCoverFun]
          split_ifs with he
          · have hoj : Odd j.val := by
              rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
            exact Or.inr ⟨by dsimp; omega, hoj⟩
          · exact Or.inl ⟨by dsimp; omega, by
              rw [hb]; exact Nat.not_even_iff_odd.mp he⟩
        · rename_i j u
          dsimp only [evenForestCoverFun]
          split_ifs with he
          · have hoj : Odd j.val := by
              rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
            exact Or.inl ⟨by dsimp; omega, hoj⟩
          · exact Or.inr ⟨by dsimp; omega, by
              rw [hb]; exact Nat.not_even_iff_odd.mp he⟩
        · rename_i a b
          have hodd_last : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
          fin_cases a <;> fin_cases b
          · exact False.elim (hb rfl)
          · exact Or.inl ⟨by dsimp [evenForestCoverFun]; omega, hodd_last⟩
          · exact Or.inr ⟨by dsimp [evenForestCoverFun]; omega, hodd_last⟩
          · exact False.elim (hb rfl)⟩

private lemma evenForestCoverHom_apply (k : ℕ) (hk : 1 ≤ k) (u : EvenForestVert k) :
    evenForestCoverHom k hk u = evenForestCoverFun k hk u :=
  rfl

private def evenForestVertFromCover (k : ℕ) (hk : 1 ≤ k) :
    Fin 3 × Fin (2 * k + 1) → EvenForestVert k
  | (0, v) => .path v
  | (1, v) =>
      if hv0 : v.val = 0 then .isoRed 0
      else if hv1 : v.val = 1 then .isoRed 1
      else if hv2 : v.val % 2 = 0 then .blueLeaf ⟨v.val - 2, by omega⟩
      else .redLeaf ⟨v.val - 2, by omega⟩
  | (2, v) =>
      if hlast1 : v.val = 2 * k - 1 then .isoBlue 0
      else if hlast2 : v.val = 2 * k then .isoBlue 1
      else if hv2 : v.val % 2 = 0 then .redLeaf ⟨v.val, by omega⟩
      else .blueLeaf ⟨v.val, by omega⟩

private def evenForestVertLayer (k : ℕ) : EvenForestVert k → Fin 3
  | .path _ => 0
  | .isoRed _ => 1
  | .isoBlue _ => 2
  | .redLeaf j => if j.val % 2 = 0 then 2 else 1
  | .blueLeaf j => if j.val % 2 = 0 then 1 else 2

private def evenForestVertCoverEquiv (k : ℕ) (hk : 1 ≤ k) :
    Fin 3 × Fin (2 * k + 1) ≃ EvenForestVert k where
  toFun := evenForestVertFromCover k hk
  invFun u := (evenForestVertLayer k u, evenForestCoverHom k hk u)
  left_inv := by
    rintro ⟨c, v⟩
    have hv_lt := v.isLt
    fin_cases c
    · rfl
    · dsimp only [evenForestVertFromCover]
      split_ifs with hv0 hv1 hv2
      · exact Prod.ext rfl (Fin.ext (by simp [evenForestCoverHom_apply, evenForestCoverFun, hv0]))
      · exact Prod.ext rfl (Fin.ext (by simp [evenForestCoverHom_apply, evenForestCoverFun, hv1]))
      · refine Prod.ext ?_ ?_
        · dsimp only [evenForestVertLayer]
          split_ifs <;> first | rfl | omega
        · rw [evenForestCoverHom_apply]; dsimp only [evenForestCoverFun]
          split_ifs with he
          · rw [Nat.even_iff] at he; omega
          · exact Fin.ext (by dsimp; omega)
      · refine Prod.ext ?_ ?_
        · dsimp only [evenForestVertLayer]
          split_ifs <;> first | rfl | omega
        · rw [evenForestCoverHom_apply]; dsimp only [evenForestCoverFun]
          split_ifs with he
          · exact Fin.ext (by dsimp; omega)
          · rw [Nat.even_iff] at he; omega
    · dsimp only [evenForestVertFromCover]
      split_ifs with hlast1 hlast2 hv2
      · exact Prod.ext rfl
          (Fin.ext (by simp [evenForestCoverHom_apply, evenForestCoverFun, hlast1]))
      · exact Prod.ext rfl
          (Fin.ext (by simp [evenForestCoverHom_apply, evenForestCoverFun, hlast2]))
      · refine Prod.ext ?_ ?_
        · dsimp only [evenForestVertLayer]; rw [ite_eq_left hv2]; rfl
        · rw [evenForestCoverHom_apply]; dsimp only [evenForestCoverFun]
          split_ifs with he
          · rw [Nat.even_iff] at he; omega
          · rfl
      · refine Prod.ext ?_ ?_
        · dsimp only [evenForestVertLayer]; rw [ite_eq_right hv2]; rfl
        · rw [evenForestCoverHom_apply]; dsimp only [evenForestCoverFun]
          split_ifs with he
          · rfl
          · rw [Nat.even_iff] at he; omega
  right_inv u := by
    dsimp only
    rw [evenForestCoverHom_apply]
    cases u with
    | path j => rfl
    | isoRed b => fin_cases b <;> rfl
    | isoBlue b =>
      fin_cases b
      · dsimp only [evenForestVertLayer, evenForestCoverFun, evenForestVertFromCover]
        split_ifs <;> first | rfl | omega
      · dsimp only [evenForestVertLayer, evenForestCoverFun, evenForestVertFromCover]
        split_ifs <;> first | rfl | omega
    | redLeaf j =>
      have hj_lt := j.isLt
      dsimp only [evenForestVertLayer, evenForestCoverFun]
      by_cases hj2 : j.val % 2 = 0
      · have hnot_ev : ¬ Even (j.val + 1) := by rw [Nat.even_iff]; omega
        rw [ite_eq_left hj2, ite_eq_right hnot_ev]
        dsimp only [evenForestVertFromCover]
        split_ifs <;> first | rfl | omega
      · have hev : Even (j.val + 1) := by rw [Nat.even_iff]; omega
        rw [ite_eq_right hj2, ite_eq_left hev]
        dsimp only [evenForestVertFromCover]
        split_ifs <;>
          first | omega | exact congrArg EvenForestVert.redLeaf (Fin.ext (by dsimp; omega))
    | blueLeaf j =>
      have hj_lt := j.isLt
      dsimp only [evenForestVertLayer, evenForestCoverFun]
      by_cases hj2 : j.val % 2 = 0
      · have hnot_ev : ¬ Even (j.val + 1) := by rw [Nat.even_iff]; omega
        rw [ite_eq_left hj2, ite_eq_right hnot_ev]
        dsimp only [evenForestVertFromCover]
        split_ifs <;>
          first | omega | exact congrArg EvenForestVert.blueLeaf (Fin.ext (by dsimp; omega))
      · have hev : Even (j.val + 1) := by rw [Nat.even_iff]; omega
        rw [ite_eq_right hj2, ite_eq_left hev]
        dsimp only [evenForestVertFromCover]
        split_ifs <;> first | rfl | omega

/-- Every vertex of `altPath (2 * k)` is covered 3 times by `evenForestCoverHom k hk`. -/
theorem coversVertexTimes_evenForestCoverHom {k : ℕ} (hk : 1 ≤ k) (v : Fin (2 * k + 1)) :
    coversVertexTimes (evenForestCoverHom k hk) v 3 := by
  rw [coversVertexTimes_def]
  let eqV := evenForestVertCoverEquiv k hk
  have hproj : ∀ p : Fin 3 × Fin (2 * k + 1), evenForestCoverHom k hk (eqV p) = p.2 :=
    fun p => congrArg Prod.snd (eqV.symm_apply_apply p)
  have hfib : {p : Fin 3 × Fin (2 * k + 1) // p.2 = v} ≃
      {u : EvenForestVert k // evenForestCoverHom k hk u = v} :=
    Equiv.subtypeEquiv eqV fun p => by rw [hproj]
  have hfin3 : Fin 3 ≃ {p : Fin 3 × Fin (2 * k + 1) // p.2 = v} :=
    { toFun := fun c => ⟨(c, v), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, hp⟩ => Subtype.ext (Prod.ext rfl hp.symm) }
  rw [← Nat.card_congr (hfin3.trans hfib), Nat.card_fin]

private def evenForestEdgeSym2FromCover (k : ℕ) (hk : 1 ≤ k) :
    Fin 3 × Fin (2 * k) → Sym2 (EvenForestVert k)
  | (0, i) => s(.path i.castSucc, .path i.succ)
  | (1, i) =>
      if hi : i.val % 2 = 0 then
        s(.path i.succ, .redLeaf ⟨i.val, by omega⟩)
      else
        s(.path i.castSucc, .blueLeaf ⟨i.val - 1, by omega⟩)
  | (2, i) =>
      if hi0 : i.val = 0 then
        s(.isoRed 0, .isoRed 1)
      else if hilast : i.val = 2 * k - 1 then
        s(.isoBlue 0, .isoBlue 1)
      else if hi : i.val % 2 = 0 then
        s(.path i.castSucc, .redLeaf ⟨i.val - 1, by omega⟩)
      else
        s(.path i.succ, .blueLeaf ⟨i.val, by omega⟩)

private lemma evenForestEdgeSym2FromCover_mem (k : ℕ) (hk : 1 ≤ k) (p : Fin 3 × Fin (2 * k)) :
    evenForestEdgeSym2FromCover k hk p ∈ (evenForest k).graph.edgeSet := by
  rcases p with ⟨c, i⟩
  have hi_lt := i.isLt
  fin_cases c
  · dsimp only [evenForestEdgeSym2FromCover]
    rw [SimpleGraph.mem_edgeSet]
    by_cases he : Even i.val
    · exact Or.inl (Or.inl ⟨rfl, he⟩)
    · exact Or.inr (Or.inl ⟨rfl, Nat.not_even_iff_odd.mp he⟩)
  · dsimp only [evenForestEdgeSym2FromCover]
    split_ifs with hi
    · rw [SimpleGraph.mem_edgeSet]; exact Or.inl rfl
    · rw [SimpleGraph.mem_edgeSet]; exact Or.inr (by change i.val = i.val - 1 + 1; omega)
  · dsimp only [evenForestEdgeSym2FromCover]
    split_ifs with hi0 hilast hi
    · rw [SimpleGraph.mem_edgeSet]; exact Or.inl Fin.zero_ne_one
    · rw [SimpleGraph.mem_edgeSet]; exact Or.inr Fin.zero_ne_one
    · rw [SimpleGraph.mem_edgeSet]; exact Or.inl (by change i.val = i.val - 1 + 1; omega)
    · rw [SimpleGraph.mem_edgeSet]; exact Or.inr rfl

private def evenForestEdgeFromCover (k : ℕ) (hk : 1 ≤ k) (p : Fin 3 × Fin (2 * k)) :
    (evenForest k).graph.edgeSet :=
  ⟨evenForestEdgeSym2FromCover k hk p, evenForestEdgeSym2FromCover_mem k hk p⟩

private def evenForestEdgeVertTag (k : ℕ) : EvenForestVert k → Fin 3
  | .path _ => 0
  | .redLeaf j => if j.val % 2 = 0 then 1 else 2
  | .blueLeaf j => if j.val % 2 = 0 then 1 else 2
  | .isoRed _ => 2
  | .isoBlue _ => 2

private def evenForestEdgeTag (k : ℕ) : Sym2 (EvenForestVert k) → Fin 3 :=
  Sym2.lift ⟨fun x y => max (evenForestEdgeVertTag k x) (evenForestEdgeVertTag k y),
    fun _ _ => max_comm _ _⟩

private def altPathEdgeIdx {m : ℕ} (e : (altPath m).graph.edgeSet) : Fin m :=
  ⟨e.1.lift ⟨fun u v => min u.val v.val, fun _ _ => min_comm _ _⟩, by
    rcases e with ⟨e, he⟩
    revert he
    induction e using Sym2.ind with | _ u v =>
    intro he
    change (altPath m).graph.Adj u v at he
    have hu_lt := u.isLt
    have hv_lt := v.isLt
    dsimp only [Sym2.lift_mk]
    rcases altPath_adj.mp he with huv | hvu <;> omega⟩

private lemma altPathEdgeIdx_val {m : ℕ} (e : (altPath m).graph.edgeSet) :
    (altPathEdgeIdx e).val = e.1.lift ⟨fun u v => min u.val v.val, fun _ _ => min_comm _ _⟩ :=
  rfl

private lemma altPathEdgeIdx_spec {m : ℕ} (e : (altPath m).graph.edgeSet) :
    s((altPathEdgeIdx e).castSucc, (altPathEdgeIdx e).succ) = e.1 := by
  rcases e with ⟨e, he⟩
  revert he
  induction e using Sym2.ind with | _ u v =>
  intro he
  change (altPath m).graph.Adj u v at he
  rcases altPath_adj.mp he with huv | hvu
  · have hmin : min u.val v.val = u.val := min_eq_left (by omega)
    have h1 : (altPathEdgeIdx ⟨s(u, v), he⟩).castSucc = u :=
      Fin.ext (by rw [Fin.val_castSucc, altPathEdgeIdx_val]; exact hmin)
    have h2 : (altPathEdgeIdx ⟨s(u, v), he⟩).succ = v :=
      Fin.ext (by rw [Fin.val_succ, altPathEdgeIdx_val]; change min u.val v.val + 1 = v.val
                  rw [hmin, huv])
    rw [h1, h2]
  · have hmin : min u.val v.val = v.val := min_eq_right (by omega)
    have h1 : (altPathEdgeIdx ⟨s(u, v), he⟩).castSucc = v :=
      Fin.ext (by rw [Fin.val_castSucc, altPathEdgeIdx_val]; exact hmin)
    have h2 : (altPathEdgeIdx ⟨s(u, v), he⟩).succ = u :=
      Fin.ext (by rw [Fin.val_succ, altPathEdgeIdx_val]; change min u.val v.val + 1 = u.val
                  rw [hmin, hvu])
    rw [h1, h2, Sym2.eq_swap]

private lemma map_evenForestEdgeSym2FromCover (k : ℕ) (hk : 1 ≤ k) (p : Fin 3 × Fin (2 * k)) :
    Sym2.map (evenForestCoverHom k hk) (evenForestEdgeSym2FromCover k hk p) =
      s(p.2.castSucc, p.2.succ) := by
  rcases p with ⟨c, i⟩
  have hi_lt := i.isLt
  fin_cases c
  · rfl
  · dsimp only [evenForestEdgeSym2FromCover]
    split_ifs with hi
    · have hnot_ev : ¬ Even (i.val + 1) := by rw [Nat.even_iff]; omega
      simp only [Sym2.map_mk, evenForestCoverHom_apply, evenForestCoverFun]
      rw [ite_eq_right hnot_ev]
      exact Sym2.eq_swap
    · have hnot_ev : ¬ Even (i.val - 1 + 1) := by rw [Nat.even_iff]; omega
      simp only [Sym2.map_mk, evenForestCoverHom_apply, evenForestCoverFun]
      rw [ite_eq_right hnot_ev]
      have hs : (⟨i.val - 1 + 2, by omega⟩ : Fin (2 * k + 1)) = i.succ :=
        Fin.ext (by dsimp; omega)
      rw [hs]
  · dsimp only [evenForestEdgeSym2FromCover]
    split_ifs with hi0 hilast hi
    · simp only [Sym2.map_mk, evenForestCoverHom_apply, evenForestCoverFun]
      have h0 : (⟨0, by omega⟩ : Fin (2 * k + 1)) = i.castSucc := Fin.ext (by dsimp; omega)
      have h1 : (⟨1, by omega⟩ : Fin (2 * k + 1)) = i.succ := Fin.ext (by dsimp; omega)
      rw [h0, h1]
    · simp only [Sym2.map_mk, evenForestCoverHom_apply, evenForestCoverFun]
      have h0 : (⟨2 * k - 1, by omega⟩ : Fin (2 * k + 1)) = i.castSucc :=
        Fin.ext (by dsimp; omega)
      have h1 : (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) = i.succ := Fin.ext (by dsimp; omega)
      rw [h0, h1]
    · have hev : Even (i.val - 1 + 1) := by rw [Nat.even_iff]; omega
      simp only [Sym2.map_mk, evenForestCoverHom_apply, evenForestCoverFun]
      rw [ite_eq_left hev]
      have hs : (⟨i.val - 1 + 2, by omega⟩ : Fin (2 * k + 1)) = i.succ :=
        Fin.ext (by dsimp; omega)
      rw [hs]
    · have hev : Even (i.val + 1) := by rw [Nat.even_iff]; omega
      simp only [Sym2.map_mk, evenForestCoverHom_apply, evenForestCoverFun]
      rw [ite_eq_left hev]
      exact Sym2.eq_swap

private lemma tag_evenForestEdgeSym2FromCover (k : ℕ) (hk : 1 ≤ k) (p : Fin 3 × Fin (2 * k)) :
    evenForestEdgeTag k (evenForestEdgeSym2FromCover k hk p) = p.1 := by
  rcases p with ⟨c, i⟩
  have hi_lt := i.isLt
  fin_cases c
  · rfl
  · dsimp only [evenForestEdgeSym2FromCover]
    split_ifs with hi <;>
      (dsimp only [evenForestEdgeTag, Sym2.lift_mk, evenForestEdgeVertTag]
       split_ifs <;> first | decide | omega)
  · dsimp only [evenForestEdgeSym2FromCover]
    split_ifs with hi0 hilast hi
    · rfl
    · rfl
    · dsimp only [evenForestEdgeTag, Sym2.lift_mk, evenForestEdgeVertTag]
      split_ifs <;> first | decide | omega
    · dsimp only [evenForestEdgeTag, Sym2.lift_mk, evenForestEdgeVertTag]
      rw [ite_eq_right hi]; decide

private def mapEvenForestEdge (k : ℕ) (hk : 1 ≤ k) (e : (evenForest k).graph.edgeSet) :
    (altPath (2 * k)).graph.edgeSet :=
  ⟨Sym2.map (evenForestCoverHom k hk) e.1, by
    rcases e with ⟨e, he⟩
    revert he
    induction e using Sym2.ind with | _ u v =>
    intro he
    exact (evenForestCoverHom k hk).map_adj he⟩

private lemma evenForestEdgeSym2FromCover_inv {k : ℕ} (hk : 1 ≤ k)
    (e : (evenForest k).graph.edgeSet) :
    evenForestEdgeSym2FromCover k hk
      (evenForestEdgeTag k e.1, altPathEdgeIdx (mapEvenForestEdge k hk e)) = e.1 := by
  have hleaf_red : ∀ (u : Fin (2 * k + 1)) (j : Fin (2 * k - 1))
      (hu : u.val = j.val + 1) (he : s(.path u, .redLeaf j) ∈ (evenForest k).graph.edgeSet),
      evenForestEdgeSym2FromCover k hk
        (evenForestEdgeTag k s(.path u, .redLeaf j),
          altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.path u, .redLeaf j), he⟩)) =
        s(.path u, .redLeaf j) := by
    intro u j hu he'
    have hj_lt := j.isLt
    by_cases hj2 : j.val % 2 = 0
    · have htag : evenForestEdgeTag k s(.path u, .redLeaf j) = 1 := by
        dsimp only [evenForestEdgeTag, Sym2.lift_mk, evenForestEdgeVertTag]
        rw [ite_eq_left hj2]; decide
      have hnot_ev : ¬ Even (j.val + 1) := by rw [Nat.even_iff]; omega
      have hidx : altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.path u, .redLeaf j), he'⟩) =
          ⟨j.val, by omega⟩ := by
        ext; rw [altPathEdgeIdx_val]
        dsimp only [mapEvenForestEdge, Sym2.map_mk, Sym2.lift_mk]
        rw [evenForestCoverHom_apply, evenForestCoverHom_apply]
        dsimp only [evenForestCoverFun]
        rw [ite_eq_right hnot_ev]; dsimp; omega
      rw [htag, hidx]
      dsimp only [evenForestEdgeSym2FromCover]
      rw [dite_eq_left hj2]
      have hu' : (⟨j.val, by omega⟩ : Fin (2 * k)).succ = u := Fin.ext (by dsimp; omega)
      rw [hu']
    · have htag : evenForestEdgeTag k s(.path u, .redLeaf j) = 2 := by
        dsimp only [evenForestEdgeTag, Sym2.lift_mk, evenForestEdgeVertTag]
        rw [ite_eq_right hj2]; decide
      have hev : Even (j.val + 1) := by rw [Nat.even_iff]; omega
      have hidx : altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.path u, .redLeaf j), he'⟩) =
          ⟨j.val + 1, by omega⟩ := by
        ext; rw [altPathEdgeIdx_val]
        dsimp only [mapEvenForestEdge, Sym2.map_mk, Sym2.lift_mk]
        rw [evenForestCoverHom_apply, evenForestCoverHom_apply]
        dsimp only [evenForestCoverFun]
        rw [ite_eq_left hev]; dsimp; omega
      rw [htag, hidx]
      dsimp only [evenForestEdgeSym2FromCover]
      have hn0 : (⟨j.val + 1, by omega⟩ : Fin (2 * k)).val ≠ 0 := by dsimp; omega
      have hnl : (⟨j.val + 1, by omega⟩ : Fin (2 * k)).val ≠ 2 * k - 1 := by dsimp; omega
      have hev2 : (⟨j.val + 1, by omega⟩ : Fin (2 * k)).val % 2 = 0 := by dsimp; omega
      rw [dite_eq_right hn0, dite_eq_right hnl, dite_eq_left hev2]
      have hu' : (⟨j.val + 1, by omega⟩ : Fin (2 * k)).castSucc = u := Fin.ext (by dsimp; omega)
      have hj' : (⟨j.val + 1 - 1, by omega⟩ : Fin (2 * k - 1)) = j := Fin.ext (by dsimp)
      rw [hu', hj']
  have hleaf_blue : ∀ (u : Fin (2 * k + 1)) (j : Fin (2 * k - 1))
      (hu : u.val = j.val + 1) (he : s(.path u, .blueLeaf j) ∈ (evenForest k).graph.edgeSet),
      evenForestEdgeSym2FromCover k hk
        (evenForestEdgeTag k s(.path u, .blueLeaf j),
          altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.path u, .blueLeaf j), he⟩)) =
        s(.path u, .blueLeaf j) := by
    intro u j hu he'
    have hj_lt := j.isLt
    by_cases hj2 : j.val % 2 = 0
    · have htag : evenForestEdgeTag k s(.path u, .blueLeaf j) = 1 := by
        dsimp only [evenForestEdgeTag, Sym2.lift_mk, evenForestEdgeVertTag]
        rw [ite_eq_left hj2]; decide
      have hnot_ev : ¬ Even (j.val + 1) := by rw [Nat.even_iff]; omega
      have hidx : altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.path u, .blueLeaf j), he'⟩) =
          ⟨j.val + 1, by omega⟩ := by
        ext; rw [altPathEdgeIdx_val]
        dsimp only [mapEvenForestEdge, Sym2.map_mk, Sym2.lift_mk]
        rw [evenForestCoverHom_apply, evenForestCoverHom_apply]
        dsimp only [evenForestCoverFun]
        rw [ite_eq_right hnot_ev]; dsimp; omega
      rw [htag, hidx]
      dsimp only [evenForestEdgeSym2FromCover]
      have hn2 : ¬ (⟨j.val + 1, by omega⟩ : Fin (2 * k)).val % 2 = 0 := by dsimp; omega
      rw [dite_eq_right hn2]
      have hu' : (⟨j.val + 1, by omega⟩ : Fin (2 * k)).castSucc = u := Fin.ext (by dsimp; omega)
      have hj' : (⟨j.val + 1 - 1, by omega⟩ : Fin (2 * k - 1)) = j := Fin.ext (by dsimp)
      rw [hu', hj']
    · have htag : evenForestEdgeTag k s(.path u, .blueLeaf j) = 2 := by
        dsimp only [evenForestEdgeTag, Sym2.lift_mk, evenForestEdgeVertTag]
        rw [ite_eq_right hj2]; decide
      have hev : Even (j.val + 1) := by rw [Nat.even_iff]; omega
      have hidx : altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.path u, .blueLeaf j), he'⟩) =
          ⟨j.val, by omega⟩ := by
        ext; rw [altPathEdgeIdx_val]
        dsimp only [mapEvenForestEdge, Sym2.map_mk, Sym2.lift_mk]
        rw [evenForestCoverHom_apply, evenForestCoverHom_apply]
        dsimp only [evenForestCoverFun]
        rw [ite_eq_left hev]; dsimp; omega
      rw [htag, hidx]
      dsimp only [evenForestEdgeSym2FromCover]
      have hn0 : (⟨j.val, by omega⟩ : Fin (2 * k)).val ≠ 0 := by dsimp; omega
      have hnl : (⟨j.val, by omega⟩ : Fin (2 * k)).val ≠ 2 * k - 1 := by dsimp; omega
      rw [dite_eq_right hn0, dite_eq_right hnl, dite_eq_right hj2]
      have hu' : (⟨j.val, by omega⟩ : Fin (2 * k)).succ = u := Fin.ext (by dsimp; omega)
      rw [hu']
  rcases e with ⟨e, he⟩
  revert he
  induction e using Sym2.ind with | _ x y =>
  intro he
  have hadj_xy : (evenForest k).graph.Adj x y := he
  rcases hadj_xy with hr | hb
  · cases x <;> cases y <;> simp only [evenForestRedGraph, evenForestRedAdj] at hr
    · rename_i u v
      have htag : evenForestEdgeTag k s(.path u, .path v) = 0 := rfl
      have hspec := altPathEdgeIdx_spec (mapEvenForestEdge k hk ⟨s(.path u, .path v), he⟩)
      change evenForestEdgeSym2FromCover k hk
        (evenForestEdgeTag k s(.path u, .path v),
          altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.path u, .path v), he⟩)) = _
      rw [htag]
      dsimp only [evenForestEdgeSym2FromCover]
      have hm : (mapEvenForestEdge k hk ⟨s(.path u, .path v), he⟩).1 = s(u, v) := rfl
      rw [hm] at hspec
      have hmap := congrArg (Sym2.map (EvenForestVert.path (k := k))) hspec
      simpa only [Sym2.map_mk] using hmap
    · rename_i u j
      exact hleaf_red u j hr he
    · rename_i j u
      have he' : s(.path u, .redLeaf j) ∈ (evenForest k).graph.edgeSet :=
        Sym2.eq_swap (a := EvenForestVert.redLeaf j) ▸ he
      have hsub : (⟨s(.redLeaf j, .path u), he⟩ : (evenForest k).graph.edgeSet) =
          ⟨s(.path u, .redLeaf j), he'⟩ := Subtype.ext Sym2.eq_swap
      rw [hsub]
      exact hleaf_red u j hr he'
    · rename_i a b
      have h01 : s(EvenForestVert.isoRed (k := k) a, EvenForestVert.isoRed b) =
          s(EvenForestVert.isoRed 0, EvenForestVert.isoRed 1) := by
        fin_cases a <;> fin_cases b
        · exact False.elim (hr rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hr rfl)
      have he01 : s(EvenForestVert.isoRed (k := k) 0, EvenForestVert.isoRed 1) ∈
          (evenForest k).graph.edgeSet := h01 ▸ he
      have hsub : (⟨s(.isoRed a, .isoRed b), he⟩ : (evenForest k).graph.edgeSet) =
          ⟨s(.isoRed 0, .isoRed 1), he01⟩ := Subtype.ext h01
      rw [hsub]
      change evenForestEdgeSym2FromCover k hk
        (evenForestEdgeTag k s(.isoRed 0, .isoRed 1),
          altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.isoRed 0, .isoRed 1), he01⟩)) = _
      have htag : evenForestEdgeTag k s(.isoRed 0, .isoRed 1) = 2 := rfl
      have hidx : altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.isoRed 0, .isoRed 1), he01⟩) =
          ⟨0, by omega⟩ := by
        ext; rw [altPathEdgeIdx_val]; rfl
      rw [htag, hidx]; rfl
  · cases x <;> cases y <;> simp only [evenForestBlueGraph, evenForestBlueAdj] at hb
    · rename_i u v
      have htag : evenForestEdgeTag k s(.path u, .path v) = 0 := rfl
      have hspec := altPathEdgeIdx_spec (mapEvenForestEdge k hk ⟨s(.path u, .path v), he⟩)
      change evenForestEdgeSym2FromCover k hk
        (evenForestEdgeTag k s(.path u, .path v),
          altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.path u, .path v), he⟩)) = _
      rw [htag]
      dsimp only [evenForestEdgeSym2FromCover]
      have hm : (mapEvenForestEdge k hk ⟨s(.path u, .path v), he⟩).1 = s(u, v) := rfl
      rw [hm] at hspec
      have hmap := congrArg (Sym2.map (EvenForestVert.path (k := k))) hspec
      simpa only [Sym2.map_mk] using hmap
    · rename_i u j
      exact hleaf_blue u j hb he
    · rename_i j u
      have he' : s(.path u, .blueLeaf j) ∈ (evenForest k).graph.edgeSet :=
        Sym2.eq_swap (a := EvenForestVert.blueLeaf j) ▸ he
      have hsub : (⟨s(.blueLeaf j, .path u), he⟩ : (evenForest k).graph.edgeSet) =
          ⟨s(.path u, .blueLeaf j), he'⟩ := Subtype.ext Sym2.eq_swap
      rw [hsub]
      exact hleaf_blue u j hb he'
    · rename_i a b
      have h01 : s(EvenForestVert.isoBlue (k := k) a, EvenForestVert.isoBlue b) =
          s(EvenForestVert.isoBlue 0, EvenForestVert.isoBlue 1) := by
        fin_cases a <;> fin_cases b
        · exact False.elim (hb rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hb rfl)
      have he01 : s(EvenForestVert.isoBlue (k := k) 0, EvenForestVert.isoBlue 1) ∈
          (evenForest k).graph.edgeSet := h01 ▸ he
      have hsub : (⟨s(.isoBlue a, .isoBlue b), he⟩ : (evenForest k).graph.edgeSet) =
          ⟨s(.isoBlue 0, .isoBlue 1), he01⟩ := Subtype.ext h01
      rw [hsub]
      change evenForestEdgeSym2FromCover k hk
        (evenForestEdgeTag k s(.isoBlue 0, .isoBlue 1),
          altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.isoBlue 0, .isoBlue 1), he01⟩)) = _
      have htag : evenForestEdgeTag k s(.isoBlue 0, .isoBlue 1) = 2 := rfl
      have hidx : altPathEdgeIdx (mapEvenForestEdge k hk ⟨s(.isoBlue 0, .isoBlue 1), he01⟩) =
          ⟨2 * k - 1, by omega⟩ := by
        ext; rw [altPathEdgeIdx_val]
        dsimp only [mapEvenForestEdge, Sym2.map_mk, Sym2.lift_mk]
        rw [evenForestCoverHom_apply, evenForestCoverHom_apply]
        dsimp [evenForestCoverFun]; omega
      rw [htag, hidx]
      dsimp only [evenForestEdgeSym2FromCover]
      have hn0 : (⟨2 * k - 1, by omega⟩ : Fin (2 * k)).val ≠ 0 := by dsimp; omega
      have hlast : (⟨2 * k - 1, by omega⟩ : Fin (2 * k)).val = 2 * k - 1 := rfl
      rw [dite_eq_right hn0, dite_eq_left hlast]

private def evenForestEdgeCoverEquiv (k : ℕ) (hk : 1 ≤ k) :
    Fin 3 × Fin (2 * k) ≃ (evenForest k).graph.edgeSet where
  toFun := evenForestEdgeFromCover k hk
  invFun e := (evenForestEdgeTag k e.1, altPathEdgeIdx (mapEvenForestEdge k hk e))
  left_inv p := by
    refine Prod.ext (tag_evenForestEdgeSym2FromCover k hk p) ?_
    ext
    rw [altPathEdgeIdx_val]
    dsimp only [mapEvenForestEdge, evenForestEdgeFromCover]
    rw [map_evenForestEdgeSym2FromCover k hk p]
    dsimp only [Sym2.lift_mk, Fin.val_castSucc, Fin.val_succ]
    omega
  right_inv e := Subtype.ext (evenForestEdgeSym2FromCover_inv hk e)

/-- Every edge of `altPath (2 * k)` is covered 3 times by `evenForestCoverHom k hk`. -/
theorem coversEdgeTimes_evenForestCoverHom {k : ℕ} (hk : 1 ≤ k)
    (e : (altPath (2 * k)).graph.edgeSet) :
    coversEdgeTimes (evenForestCoverHom k hk) e 3 := by
  rw [coversEdgeTimes_def]
  let i₀ : Fin (2 * k) := altPathEdgeIdx e
  have hi₀ : s(i₀.castSucc, i₀.succ) = e.1 := altPathEdgeIdx_spec e
  have hiff : ∀ p : Fin 3 × Fin (2 * k),
      Sym2.map (evenForestCoverHom k hk) (evenForestEdgeCoverEquiv k hk p).1 = e.1 ↔
        p.2 = i₀ := by
    intro p
    change Sym2.map (evenForestCoverHom k hk) (evenForestEdgeSym2FromCover k hk p) = e.1 ↔
      p.2 = i₀
    rw [map_evenForestEdgeSym2FromCover k hk p, ← hi₀]
    constructor
    · intro hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_inj.mp h1
      · have h1' := congrArg Fin.val h1
        have h2' := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
        omega
    · intro h; rw [h]
  have hfib : {p : Fin 3 × Fin (2 * k) // p.2 = i₀} ≃
      {e' : (evenForest k).graph.edgeSet //
        Sym2.map (evenForestCoverHom k hk) e'.1 = e.1} :=
    Equiv.subtypeEquiv (evenForestEdgeCoverEquiv k hk) fun p => (hiff p).symm
  have hfin3 : Fin 3 ≃ {p : Fin 3 × Fin (2 * k) // p.2 = i₀} :=
    { toFun := fun c => ⟨(c, i₀), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, hp⟩ => Subtype.ext (Prod.ext rfl hp.symm) }
  rw [← Nat.card_congr (hfin3.trans hfib), Nat.card_fin]

/-- For `1 ≤ k`, `evenForest k` has `3 * k` red edges. -/
theorem evenForest_redEdgeCount {k : ℕ} (hk : 1 ≤ k) :
    (evenForest k).redEdgeCount = 3 * k := by
  rw [redEdgeCount_eq_mul_of_coversEdgeTimes (coversEdgeTimes_evenForestCoverHom hk),
    altPath_redEdgeCount_even]

/-- For `1 ≤ k`, `evenForest k` has `3 * k` blue edges. -/
theorem evenForest_blueEdgeCount {k : ℕ} (hk : 1 ≤ k) :
    (evenForest k).blueEdgeCount = 3 * k := by
  rw [blueEdgeCount_eq_mul_of_coversEdgeTimes (coversEdgeTimes_evenForestCoverHom hk),
    altPath_blueEdgeCount_even]

/-- For `1 ≤ k`, `evenForest k` has `6 * k` edges in total. -/
theorem evenForest_edgeCount {k : ℕ} (hk : 1 ≤ k) :
    (evenForest k).edgeCount = 6 * k := by
  rw [EdgeColoredGraph.edgeCount_eq_red_add_blue, evenForest_redEdgeCount hk,
    evenForest_blueEdgeCount hk]
  omega

/-! ### Entropy lower bound and local degree/edge upper bound -/

/-- Homomorphism count lower bound `homCount (altPath (2 * k)) G ^ 3 ≤ homCount (evenForest k) G`
for `1 ≤ k`. -/
theorem homCount_altPath_even_pow_three_le {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Finite W]
    (G : EdgeColoredGraph W) :
    homCount (altPath (2 * k)) G ^ 3 ≤ homCount (evenForest k) G :=
  homCount_altPath_pow_le_of_covers (evenForest k) (evenForest_isAcyclic k) (by omega) G
    (evenForestCoverHom k hk) 3
    (coversVertexTimes_evenForestCoverHom hk) (coversEdgeTimes_evenForestCoverHom hk)

/-- Entropy-derived homomorphism-density lower bound relating `altPath (2 * k)` and `evenForest k`
with normalized edge-count exponents. -/
theorem homDensity_altPath_even_le_evenForest {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath (2 * k)) G ^ (1 / ((altPath (2 * k)).edgeCount : ℝ)) ≤
      homDensity (evenForest k) G ^ (1 / ((evenForest k).edgeCount : ℝ)) :=
  homDensity_altPath_le_of_covers_mul (evenForest k) (evenForest_isAcyclic k) (by omega) G
    (evenForestCoverHom k hk) 3
    (coversVertexTimes_evenForestCoverHom hk) (coversEdgeTimes_evenForestCoverHom hk)

/-- Cubic homomorphism-density lower bound `homDensity (altPath (2 * k)) G ^ 3 ≤
homDensity (evenForest k) G`. -/
theorem homDensity_altPath_even_pow_three_le {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath (2 * k)) G ^ 3 ≤ homDensity (evenForest k) G := by
  rw [homDensity_def, homDensity_def, card_evenForestVert hk, Fintype.card_fin, div_pow,
    show ((Fintype.card W : ℝ) ^ (2 * k + 1)) ^ 3 = (Fintype.card W : ℝ) ^ (6 * k + 3) by
      rw [← pow_mul]; congr 1; omega]
  by_cases hn : Fintype.card W = 0
  · have hpos2 : 6 * k + 3 ≠ 0 := by omega
    simp [hn, zero_pow hpos2]
  · have hcnt : (homCount (altPath (2 * k)) G : ℝ) ^ 3 ≤ (homCount (evenForest k) G : ℝ) := by
      exact_mod_cast homCount_altPath_even_pow_three_le hk G
    exact div_le_div_of_nonneg_right hcnt (by positivity)

private def evenForestPathEmb (k : ℕ) : ColoredHom (altPath (2 * k)) (evenForest k) :=
  (ColoredHom.equivSubtype (altPath (2 * k)) (evenForest k)).symm
    ⟨EvenForestVert.path, fun u v => by
      rw [evenForest_redGraph_eq, evenForest_blueGraph_eq]
      exact ⟨altPath_redGraph_adj.mp, altPath_blueGraph_adj.mp⟩⟩

private def evenForestIsoRedEmb (k : ℕ) : ColoredHom (edgeGraph EdgeColor.red) (evenForest k) :=
  (ColoredHom.equivSubtype (edgeGraph EdgeColor.red) (evenForest k)).symm
    ⟨EvenForestVert.isoRed, fun u v => by
      rw [evenForest_redGraph_eq, evenForest_blueGraph_eq]
      constructor
      · intro hr
        exact ((edgeGraph EdgeColor.red).redGraph_adj u v).mp hr |>.1
      · intro hb
        obtain ⟨_, hc⟩ := ((edgeGraph EdgeColor.red).blueGraph_adj u v).mp hb
        cases hc⟩

private def evenForestIsoBlueEmb (k : ℕ) : ColoredHom (edgeGraph EdgeColor.blue) (evenForest k) :=
  (ColoredHom.equivSubtype (edgeGraph EdgeColor.blue) (evenForest k)).symm
    ⟨EvenForestVert.isoBlue, fun u v => by
      rw [evenForest_redGraph_eq, evenForest_blueGraph_eq]
      constructor
      · intro hr
        obtain ⟨_, hc⟩ := ((edgeGraph EdgeColor.blue).redGraph_adj u v).mp hr
        cases hc
      · intro hb
        exact ((edgeGraph EdgeColor.blue).blueGraph_adj u v).mp hb |>.1⟩

private def homEvenForestEquiv (k : ℕ) {W : Type*} (G : EdgeColoredGraph W) :
    ColoredHom (evenForest k) G ≃
      ColoredHom (edgeGraph EdgeColor.red) G ×
      ColoredHom (edgeGraph EdgeColor.blue) G ×
      Σ f : ColoredHom (altPath (2 * k)) G,
        ∀ j : Fin (2 * k - 1),
          G.redGraph.neighborSet (f ⟨j.val + 1, by omega⟩) ×
          G.blueGraph.neighborSet (f ⟨j.val + 1, by omega⟩) where
  toFun h :=
    (h.comp (evenForestIsoRedEmb k),
      h.comp (evenForestIsoBlueEmb k),
      ⟨h.comp (evenForestPathEmb k), fun j =>
        (⟨h (.redLeaf j), h.map_red_adj (by rw [evenForest_redGraph_eq]; rfl)⟩,
          ⟨h (.blueLeaf j), h.map_blue_adj (by rw [evenForest_blueGraph_eq]; rfl)⟩)⟩)
  invFun p :=
    let er := p.1
    let eb := p.2.1
    let f := p.2.2.1
    let leaves := p.2.2.2
    (ColoredHom.equivSubtype (evenForest k) G).symm
      ⟨fun
        | .path u => f u
        | .redLeaf j => (leaves j).1.1
        | .blueLeaf j => (leaves j).2.1
        | .isoRed b => er b
        | .isoBlue b => eb b,
      fun x y => by
        rw [evenForest_redGraph_eq, evenForest_blueGraph_eq]
        constructor
        · intro hr
          cases x <;> cases y <;>
            simp only [evenForestRedGraph, evenForestRedAdj] at hr
          · exact f.map_red_adj (altPath_redGraph_adj.mpr hr)
          · rename_i u j
            have hu : u = ⟨j.val + 1, by omega⟩ := Fin.ext hr
            rw [hu]; exact (leaves j).1.2
          · rename_i j u
            have hu : u = ⟨j.val + 1, by omega⟩ := Fin.ext hr
            rw [hu]; exact (leaves j).1.2.symm
          · rename_i a b
            exact er.map_red_adj (((edgeGraph EdgeColor.red).redGraph_adj a b).mpr ⟨hr, rfl⟩)
        · intro hb
          cases x <;> cases y <;>
            simp only [evenForestBlueGraph, evenForestBlueAdj] at hb
          · exact f.map_blue_adj (altPath_blueGraph_adj.mpr hb)
          · rename_i u j
            have hu : u = ⟨j.val + 1, by omega⟩ := Fin.ext hb
            rw [hu]; exact (leaves j).2.2
          · rename_i j u
            have hu : u = ⟨j.val + 1, by omega⟩ := Fin.ext hb
            rw [hu]; exact (leaves j).2.2.symm
          · rename_i a b
            exact eb.map_blue_adj (((edgeGraph EdgeColor.blue).blueGraph_adj a b).mpr ⟨hb, rfl⟩)⟩
  left_inv h := by
    ext x
    cases x <;> rfl
  right_inv p := by
    rcases p with ⟨er, eb, f, leaves⟩
    refine Prod.ext (by ext b; rfl) (Prod.ext (by ext b; rfl) ?_)
    refine Sigma.ext (by ext u; rfl) ?_
    rfl

/-- Exact homomorphism-count identity decomposing `homCount (evenForest k) G` into isolated red
and blue edge choices together with local red/blue degree products along `altPath (2 * k)`. -/
theorem homCount_evenForest {k : ℕ} {W : Type*} [Fintype W] (G : EdgeColoredGraph W) :
    homCount (evenForest k) G =
      (2 * G.redEdgeCount) * (2 * G.blueEdgeCount) *
        ∑ f : ColoredHom (altPath (2 * k)) G,
          ∏ j : Fin (2 * k - 1),
            (G.redDeg (f ⟨j.val + 1, by omega⟩) * G.blueDeg (f ⟨j.val + 1, by omega⟩)) := by
  classical
  have hred : Fintype.card (ColoredHom (edgeGraph EdgeColor.red) G) = 2 * G.redEdgeCount := by
    rw [← Nat.card_eq_fintype_card, ← homCount_def, homCount_edge_red]
  have hblue : Fintype.card (ColoredHom (edgeGraph EdgeColor.blue) G) = 2 * G.blueEdgeCount := by
    rw [← Nat.card_eq_fintype_card, ← homCount_def, homCount_edge_blue]
  rw [homCount_def, Nat.card_congr (homEvenForestEquiv k G), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, hred, hblue, Fintype.card_sigma, Fintype.card_pi,
    EdgeColoredGraph.redDeg_def, EdgeColoredGraph.blueDeg_def, Nat.card_eq_fintype_card,
    Nat.mul_assoc]

private lemma four_mul_mul_le_sq_add (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have h : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
  have hZ : (4 : ℤ) * ((a : ℤ) * (b : ℤ)) ≤ ((a : ℤ) + (b : ℤ)) ^ 2 := by linarith
  exact_mod_cast hZ

/-- Local red-degree times blue-degree upper bound:
`d_R(u) * d_B(u) ≤ ((|W| - 1) / 2)^2 ≤ |W|^2 / 4`. -/
theorem redDeg_mul_blueDeg_le {W : Type*} [Fintype W] (G : EdgeColoredGraph W) (u : W) :
    (G.redDeg u : ℝ) * (G.blueDeg u : ℝ) ≤ (((Fintype.card W - 1 : ℕ) : ℝ) / 2) ^ 2 ∧
      (((Fintype.card W - 1 : ℕ) : ℝ) / 2) ^ 2 ≤ (Fintype.card W : ℝ) ^ 2 / 4 := by
  have h1 : 4 * (G.redDeg u * G.blueDeg u) ≤ (Fintype.card W - 1) ^ 2 :=
    (four_mul_mul_le_sq_add _ _).trans (Nat.pow_le_pow_left (G.redDeg_add_blueDeg_le u) 2)
  have h1R : 4 * ((G.redDeg u : ℝ) * (G.blueDeg u : ℝ)) ≤
      ((Fintype.card W - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
  have h2 : ((Fintype.card W - 1 : ℕ) : ℝ) ^ 2 ≤ (Fintype.card W : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le (Fintype.card W) 1) 2
  exact ⟨by linarith, by linarith⟩

/-- Global red-edge times blue-edge upper bound:
`(2 * e_R) * (2 * e_B) ≤ (|W| * (|W| - 1) / 2)^2 ≤ |W|^4 / 4`. -/
theorem two_mul_redEdgeCount_mul_two_mul_blueEdgeCount_le {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    (2 * G.redEdgeCount : ℝ) * (2 * G.blueEdgeCount : ℝ) ≤
        (((Fintype.card W * (Fintype.card W - 1) : ℕ) : ℝ) / 2) ^ 2 ∧
      (((Fintype.card W * (Fintype.card W - 1) : ℕ) : ℝ) / 2) ^ 2 ≤
        (Fintype.card W : ℝ) ^ 4 / 4 := by
  have h1 : 4 * ((2 * G.redEdgeCount) * (2 * G.blueEdgeCount)) ≤
      (Fintype.card W * (Fintype.card W - 1)) ^ 2 :=
    (four_mul_mul_le_sq_add _ _).trans
      (Nat.pow_le_pow_left G.two_mul_redEdgeCount_add_two_mul_blueEdgeCount_le 2)
  have h1R : 4 * ((2 * (G.redEdgeCount : ℝ)) * (2 * (G.blueEdgeCount : ℝ))) ≤
      ((Fintype.card W * (Fintype.card W - 1) : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
  have hsub : Fintype.card W * (Fintype.card W - 1) ≤ Fintype.card W ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
  have h2 : (Fintype.card W * (Fintype.card W - 1)) ^ 2 ≤ Fintype.card W ^ 4 := by
    calc (Fintype.card W * (Fintype.card W - 1)) ^ 2
        ≤ (Fintype.card W ^ 2) ^ 2 := Nat.pow_le_pow_left hsub 2
      _ = Fintype.card W ^ 4 := by ring
  have h2R : ((Fintype.card W * (Fintype.card W - 1) : ℕ) : ℝ) ^ 2 ≤
      (Fintype.card W : ℝ) ^ 4 := by exact_mod_cast h2
  exact ⟨by linarith, by linarith⟩

/-- Natural-number upper bound `2 ^ (4 * k) * homCount (evenForest k) G ≤
|W| ^ (4 * k + 2) * homCount (altPath (2 * k)) G` for `1 ≤ k`. -/
theorem homCount_evenForest_le {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    2 ^ (4 * k) * homCount (evenForest k) G ≤
      Fintype.card W ^ (4 * k + 2) * homCount (altPath (2 * k)) G := by
  classical
  let n := Fintype.card W
  have hdeg : ∀ u : W, 4 * (G.redDeg u * G.blueDeg u) ≤ n ^ 2 := fun u =>
    (four_mul_mul_le_sq_add _ _).trans
      (Nat.pow_le_pow_left ((G.redDeg_add_blueDeg_le u).trans (Nat.sub_le n 1)) 2)
  have hedge : 4 * ((2 * G.redEdgeCount) * (2 * G.blueEdgeCount)) ≤ n ^ 4 := by
    have hsub : n * (n - 1) ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    calc 4 * ((2 * G.redEdgeCount) * (2 * G.blueEdgeCount))
        ≤ (2 * G.redEdgeCount + 2 * G.blueEdgeCount) ^ 2 := four_mul_mul_le_sq_add _ _
      _ ≤ (n * (n - 1)) ^ 2 :=
          Nat.pow_le_pow_left G.two_mul_redEdgeCount_add_two_mul_blueEdgeCount_le 2
      _ ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left hsub 2
      _ = n ^ 4 := by ring
  have hprod : ∀ f : ColoredHom (altPath (2 * k)) G,
      4 ^ (2 * k - 1) *
          ∏ j : Fin (2 * k - 1),
            (G.redDeg (f ⟨j.val + 1, by omega⟩) * G.blueDeg (f ⟨j.val + 1, by omega⟩)) ≤
        n ^ (4 * k - 2) := fun f => by
    have hconst : 4 ^ (2 * k - 1) = ∏ _j : Fin (2 * k - 1), 4 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc 4 ^ (2 * k - 1) *
          ∏ j : Fin (2 * k - 1),
            (G.redDeg (f ⟨j.val + 1, by omega⟩) * G.blueDeg (f ⟨j.val + 1, by omega⟩))
        = ∏ j : Fin (2 * k - 1),
            (4 * (G.redDeg (f ⟨j.val + 1, by omega⟩) * G.blueDeg (f ⟨j.val + 1, by omega⟩))) := by
          rw [hconst, ← Finset.prod_mul_distrib]
      _ ≤ ∏ _j : Fin (2 * k - 1), n ^ 2 :=
          Finset.prod_le_prod fun _ _ => hdeg _
      _ = n ^ (4 * k - 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
          congr 1; omega
  have hsum :
      4 ^ (2 * k - 1) *
          ∑ f : ColoredHom (altPath (2 * k)) G,
            ∏ j : Fin (2 * k - 1),
              (G.redDeg (f ⟨j.val + 1, by omega⟩) * G.blueDeg (f ⟨j.val + 1, by omega⟩)) ≤
        n ^ (4 * k - 2) * homCount (altPath (2 * k)) G := by
    rw [Finset.mul_sum, homCount_def, Nat.card_eq_fintype_card]
    calc ∑ f : ColoredHom (altPath (2 * k)) G,
            4 ^ (2 * k - 1) *
              ∏ j : Fin (2 * k - 1),
                (G.redDeg (f ⟨j.val + 1, by omega⟩) * G.blueDeg (f ⟨j.val + 1, by omega⟩))
        ≤ ∑ _f : ColoredHom (altPath (2 * k)) G, n ^ (4 * k - 2) :=
          Finset.sum_le_sum fun f _ => hprod f
      _ = n ^ (4 * k - 2) * Fintype.card (ColoredHom (altPath (2 * k)) G) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
  have hpow4 : 2 ^ (4 * k) = 4 * 4 ^ (2 * k - 1) := by
    have h4 : (4 : ℕ) = 2 ^ 2 := rfl
    rw [h4, ← pow_mul, ← pow_add]
    congr 1; omega
  have hpowN : n ^ 4 * n ^ (4 * k - 2) = n ^ (4 * k + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [homCount_evenForest, hpow4]
  calc 4 * 4 ^ (2 * k - 1) *
        (2 * G.redEdgeCount * (2 * G.blueEdgeCount) *
          ∑ f : ColoredHom (altPath (2 * k)) G,
            ∏ j : Fin (2 * k - 1),
              (G.redDeg (f ⟨j.val + 1, by omega⟩) * G.blueDeg (f ⟨j.val + 1, by omega⟩)))
      = (4 * (2 * G.redEdgeCount * (2 * G.blueEdgeCount))) *
          (4 ^ (2 * k - 1) *
            ∑ f : ColoredHom (altPath (2 * k)) G,
              ∏ j : Fin (2 * k - 1),
                (G.redDeg (f ⟨j.val + 1, by omega⟩) * G.blueDeg (f ⟨j.val + 1, by omega⟩))) := by
        ring
    _ ≤ n ^ 4 * (n ^ (4 * k - 2) * homCount (altPath (2 * k)) G) := Nat.mul_le_mul hedge hsum
    _ = n ^ (4 * k + 2) * homCount (altPath (2 * k)) G := by rw [← Nat.mul_assoc, hpowN]

/-- Homomorphism-density upper bound `homDensity (evenForest k) G ≤
(1 / 2) ^ (4 * k) * homDensity (altPath (2 * k)) G` for `1 ≤ k`. -/
theorem homDensity_evenForest_le {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (evenForest k) G ≤ (1 / 2 : ℝ) ^ (4 * k) * homDensity (altPath (2 * k)) G := by
  rw [homDensity_def, homDensity_def, card_evenForestVert hk, Fintype.card_fin]
  by_cases hn : Fintype.card W = 0
  · have hpos2 : 6 * k + 3 ≠ 0 := by omega
    simp [hn, zero_pow hpos2]
  · have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcntR : (2 : ℝ) ^ (4 * k) * (homCount (evenForest k) G : ℝ) ≤
        (Fintype.card W : ℝ) ^ (4 * k + 2) * (homCount (altPath (2 * k)) G : ℝ) := by
      exact_mod_cast homCount_evenForest_le hk G
    have hcnt' : (homCount (evenForest k) G : ℝ) ≤
        (1 / 2 : ℝ) ^ (4 * k) * (Fintype.card W : ℝ) ^ (4 * k + 2) *
          (homCount (altPath (2 * k)) G : ℝ) := by
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ (4 * k) := by positivity
      rw [one_div, inv_pow, mul_assoc]
      exact (le_inv_mul_iff₀ hp2).mpr hcntR
    have hdiv := div_le_div_of_nonneg_right hcnt'
      (by positivity : (0 : ℝ) ≤ (Fintype.card W : ℝ) ^ (6 * k + 3))
    have hrhs :
        (1 / 2 : ℝ) ^ (4 * k) * (Fintype.card W : ℝ) ^ (4 * k + 2) *
          (homCount (altPath (2 * k)) G : ℝ) / (Fintype.card W : ℝ) ^ (6 * k + 3) =
        (1 / 2 : ℝ) ^ (4 * k) *
          ((homCount (altPath (2 * k)) G : ℝ) / (Fintype.card W : ℝ) ^ (2 * k + 1)) := by
      have hp : (Fintype.card W : ℝ) ^ (6 * k + 3) =
          (Fintype.card W : ℝ) ^ (4 * k + 2) * (Fintype.card W : ℝ) ^ (2 * k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hp]
      field_simp [hn_pos.ne']
    rwa [hrhs] at hdiv

/-! ### Main even-length alternating path homomorphism bounds -/

/-- **Even alternating-path homomorphism count bound**: for every `k ≥ 1` and finite edge-colored
graph `G`, `2 ^ (2 * k) * homCount (altPath (2 * k)) G ≤ |W| ^ (2 * k + 1)`. -/
theorem homCount_altPath_even_le {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    2 ^ (2 * k) * homCount (altPath (2 * k)) G ≤ Fintype.card W ^ (2 * k + 1) := by
  by_cases h0 : homCount (altPath (2 * k)) G = 0
  · rw [h0, Nat.mul_zero]; exact Nat.zero_le _
  · have hpos : 0 < homCount (altPath (2 * k)) G := Nat.pos_of_ne_zero h0
    have hlow : 2 ^ (4 * k) * homCount (altPath (2 * k)) G ^ 3 ≤
        2 ^ (4 * k) * homCount (evenForest k) G :=
      Nat.mul_le_mul_left _ (homCount_altPath_even_pow_three_le hk G)
    have hcomb := hlow.trans (homCount_evenForest_le hk G)
    have hsq_mul :
        (2 ^ (2 * k) * homCount (altPath (2 * k)) G) ^ 2 * homCount (altPath (2 * k)) G ≤
          (Fintype.card W ^ (2 * k + 1)) ^ 2 * homCount (altPath (2 * k)) G := by
      have hL : (2 ^ (2 * k) * homCount (altPath (2 * k)) G) ^ 2 * homCount (altPath (2 * k)) G =
          2 ^ (4 * k) * homCount (altPath (2 * k)) G ^ 3 := by
        rw [mul_pow, ← pow_mul, show 2 * k * 2 = 4 * k by omega]; ring
      have hR : (Fintype.card W ^ (2 * k + 1)) ^ 2 = Fintype.card W ^ (4 * k + 2) := by
        rw [← pow_mul]; congr 1; omega
      rw [hL, hR]; exact hcomb
    have hsq := Nat.le_of_mul_le_mul_right hsq_mul hpos
    exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hsq

/-- **Even alternating-path homomorphism-density theorem**: for every `k ≥ 1` and finite
edge-colored graph `G`, `homDensity (altPath (2 * k)) G ≤ (1 / 2) ^ (2 * k)`. -/
theorem homDensity_altPath_even_le {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (G : EdgeColoredGraph W) :
    homDensity (altPath (2 * k)) G ≤ (1 / 2 : ℝ) ^ (2 * k) := by
  let t := homDensity (altPath (2 * k)) G
  rcases eq_or_lt_of_le (homDensity_nonneg (altPath (2 * k)) G) with ht0 | ht_pos
  · rw [← ht0]; positivity
  · have hcomb : t ^ 3 ≤ (1 / 2 : ℝ) ^ (4 * k) * t :=
      (homDensity_altPath_even_pow_three_le hk G).trans (homDensity_evenForest_le hk G)
    have hmul : t ^ 2 * t ≤ ((1 / 2 : ℝ) ^ (2 * k)) ^ 2 * t := by
      have hL : t ^ 2 * t = t ^ 3 := by ring
      have hR : ((1 / 2 : ℝ) ^ (2 * k)) ^ 2 = (1 / 2 : ℝ) ^ (4 * k) := by
        rw [← pow_mul]; congr 1; omega
      rw [hL, hR]; exact hcomb
    have hsq : t ^ 2 ≤ ((1 / 2 : ℝ) ^ (2 * k)) ^ 2 := le_of_mul_le_mul_right hmul ht_pos
    exact (sq_le_sq₀ ht_pos.le (by positivity)).mp hsq

/-- Non-vacuity witness: the homomorphism density of `altPath (2 * k)` in itself is strictly
positive for every `k : ℕ`. -/
theorem homDensity_altPath_even_self_pos (k : ℕ) :
    0 < homDensity (altPath (2 * k)) (altPath (2 * k)) := by
  rw [homDensity_def]
  have hhom : 0 < homCount (altPath (2 * k)) (altPath (2 * k)) := by
    rw [homCount_def]
    have : Nonempty (ColoredHom (altPath (2 * k)) (altPath (2 * k))) :=
      ⟨ColoredHom.id (altPath (2 * k))⟩
    exact Nat.card_pos
  have hpos_num : (0 : ℝ) < (homCount (altPath (2 * k)) (altPath (2 * k)) : ℝ) :=
    Nat.cast_pos.mpr hhom
  have hpos_den : (0 : ℝ) < (Fintype.card (Fin (2 * k + 1)) : ℝ) ^
      Fintype.card (Fin (2 * k + 1)) := by
    rw [Fintype.card_fin]
    positivity
  exact div_pos hpos_num hpos_den

end Papers.arxiv_2505_03903
