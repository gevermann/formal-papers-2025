module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordal signed
   graphs and signed bigraphs", arXiv:2512.14886, https://arxiv.org/abs/2512.14886. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.Bipartite

import Mathlib.Tactic.FinCases

/-!
# Forbidden Signed-Bigraph Templates, Tadpoles, Sums, and Joins

Formalizes every forbidden induced signed-subgraph family appearing in Huang and Ye
(arXiv:2512.14886):
- complete-bigraph templates `F1..F4` and minimal complete signed bigraphs `Fstar1..FstarStar4`;
- non-separable additional templates `F5, F6` and auxiliary configurations `Z1, Z2`;
- separable-bigraph forbidden templates `C2k` (`k ≥ 3`) and `D`, and intermediate `W1..W6`;
- infinite families of type-1 and type-2 tadpoles (`tadpoleTemplate`), tadpole sums (`sumTemplate`),
  tadpole joins (`joinTemplate`), and the full forbidden class predicate `IsCalFFree`.
-/

@[expose] public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

section EdgeListHelpers

/-- Symmetric membership test in an unordered edge list on `Fin n`. -/
def pairSym {n : ℕ} (L : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  L.any (fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

theorem pairSym_def {n : ℕ} (L : List (Fin n × Fin n)) (u v : Fin n) :
    pairSym L u v = L.any (fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) := rfl

theorem pairSym_comm {n : ℕ} (L : List (Fin n × Fin n)) (u v : Fin n) :
    pairSym L u v = pairSym L v u := by
  simp only [pairSym]; congr 1; funext p; rw [Bool.or_comm]

theorem pairSym_self_false {n : ℕ} {L : List (Fin n × Fin n)}
    (hirr : ∀ p ∈ L, p.1 ≠ p.2) (u : Fin n) : pairSym L u u = false := by
  simp only [pairSym, List.any_eq_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or,
    not_and]
  intro p hp
  exact ⟨fun h1 h2 ↦ hirr p hp (h1.trans h2.symm), fun h1 h2 ↦ hirr p hp (h1.trans h2.symm)⟩

/-- Construct a `SimpleGraph (Fin n)` from a list of unordered pairs. -/
def graphOfList {n : ℕ} (L : List (Fin n × Fin n))
    (hirr : ∀ p ∈ L, p.1 ≠ p.2) : SimpleGraph (Fin n) where
  Adj u v := pairSym L u v = true
  symm := ⟨fun _ _ h ↦ (pairSym_comm L _ _).symm.trans h⟩
  loopless := ⟨fun u h ↦ by simp [pairSym_self_false hirr] at h⟩

instance instDecidableRelGraphOfList {n : ℕ} (L : List (Fin n × Fin n))
    (hirr : ∀ p ∈ L, p.1 ≠ p.2) : DecidableRel (graphOfList L hirr).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (pairSym L u v = true))

/-- Construct a `Template (Fin n)` with `reqPos = ⊥`, underlying `edges`, and required negative
`negEdges`. -/
def mkNegTemplate {n : ℕ} (edges negEdges : List (Fin n × Fin n))
    (hirr : ∀ p ∈ edges, p.1 ≠ p.2) (hsub : ∀ p ∈ negEdges, pairSym edges p.1 p.2 = true) :
    Template (Fin n) where
  toSimpleGraph := graphOfList edges hirr
  reqPos := ⊥
  reqNeg := graphOfList negEdges fun p hp ↦ by
    have hs := hsub p hp; intro heq
    rw [heq, pairSym_self_false hirr] at hs; exact Bool.false_ne_true hs
  reqPos_le := bot_le
  reqNeg_le := fun u v h ↦ by
    change pairSym negEdges u v = true at h
    simp only [pairSym, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hsub p hp
    · exact (pairSym_comm edges p.1 p.2).symm.trans (hsub p hp)
  disjoint_pos_neg := disjoint_bot_left

end EdgeListHelpers

section FiniteTemplates

/-- Underlying edge pairs of `F₁`. -/
def edgesF1 : List (Fin 4 × Fin 4) := [(0, 2), (0, 3), (1, 2), (1, 3)]
theorem edgesF1_def : edgesF1 = [(0, 2), (0, 3), (1, 2), (1, 3)] := rfl
/-- Forbidden complete-bigraph template `F₁` (`K_{2,2}` all red). -/
def F1 : Template (Fin 4) := mkNegTemplate edgesF1 edgesF1 (by decide) (by decide)
@[simp] theorem F1_adj_iff (u v : Fin 4) :
    F1.toSimpleGraph.Adj u v ↔ pairSym edgesF1 u v = true := Iff.rfl
@[simp] theorem F1_reqPos_adj (u v : Fin 4) : ¬ F1.reqPos.Adj u v := id
@[simp] theorem F1_reqNeg_adj (u v : Fin 4) :
    F1.reqNeg.Adj u v ↔ pairSym edgesF1 u v = true := Iff.rfl

/-- Underlying edge pairs of `F₂`. -/
def edgesF2 : List (Fin 5 × Fin 5) :=
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
theorem edgesF2_def : edgesF2 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)] := rfl
/-- Required negative edge pairs of `F₂`. -/
def negF2 : List (Fin 5 × Fin 5) := [(0, 2), (0, 3), (1, 3), (1, 4)]
theorem negF2_def : negF2 = [(0, 2), (0, 3), (1, 3), (1, 4)] := rfl
/-- Forbidden complete-bigraph template `F₂` (`K_{2,3}` with red `P₅`). -/
def F2 : Template (Fin 5) := mkNegTemplate edgesF2 negF2 (by decide) (by decide)
@[simp] theorem F2_adj_iff (u v : Fin 5) :
    F2.toSimpleGraph.Adj u v ↔ pairSym edgesF2 u v = true := Iff.rfl
@[simp] theorem F2_reqPos_adj (u v : Fin 5) : ¬ F2.reqPos.Adj u v := id
@[simp] theorem F2_reqNeg_adj (u v : Fin 5) :
    F2.reqNeg.Adj u v ↔ pairSym negF2 u v = true := Iff.rfl

/-- Underlying edge pairs of `F₃`. -/
def edgesF3 : List (Fin 6 × Fin 6) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)]
theorem edgesF3_def :
    edgesF3 = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)] := rfl
/-- Required negative edge pairs of `F₃`. -/
def negF3 : List (Fin 6 × Fin 6) := [(0, 2), (0, 3), (1, 4), (1, 5)]
theorem negF3_def : negF3 = [(0, 2), (0, 3), (1, 4), (1, 5)] := rfl
/-- Forbidden complete-bigraph template `F₃` (`K_{2,4}` with two disjoint red `P₃`s). -/
def F3 : Template (Fin 6) := mkNegTemplate edgesF3 negF3 (by decide) (by decide)
@[simp] theorem F3_adj_iff (u v : Fin 6) :
    F3.toSimpleGraph.Adj u v ↔ pairSym edgesF3 u v = true := Iff.rfl
@[simp] theorem F3_reqPos_adj (u v : Fin 6) : ¬ F3.reqPos.Adj u v := id
@[simp] theorem F3_reqNeg_adj (u v : Fin 6) :
    F3.reqNeg.Adj u v ↔ pairSym negF3 u v = true := Iff.rfl

/-- Underlying edge pairs of `F₄`. -/
def edgesF4 : List (Fin 6 × Fin 6) :=
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
theorem edgesF4_def :
    edgesF4 = [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)] := rfl
/-- Required negative edge pairs of `F₄`. -/
def negF4 : List (Fin 6 × Fin 6) := [(0, 3), (1, 4), (2, 5)]
theorem negF4_def : negF4 = [(0, 3), (1, 4), (2, 5)] := rfl
/-- Forbidden complete-bigraph template `F₄` (`K_{3,3}` with a red matching of size `3`). -/
def F4 : Template (Fin 6) := mkNegTemplate edgesF4 negF4 (by decide) (by decide)
@[simp] theorem F4_adj_iff (u v : Fin 6) :
    F4.toSimpleGraph.Adj u v ↔ pairSym edgesF4 u v = true := Iff.rfl
@[simp] theorem F4_reqPos_adj (u v : Fin 6) : ¬ F4.reqPos.Adj u v := id
@[simp] theorem F4_reqNeg_adj (u v : Fin 6) :
    F4.reqNeg.Adj u v ↔ pairSym negF4 u v = true := Iff.rfl

/-- Minimal non-chordal signed complete bigraph `F*₁`. -/
def Fstar1 : SignedSimpleGraph (Fin 4) := F1.minPos
/-- Minimal non-chordal signed complete bigraph `F*₂`. -/
def Fstar2 : SignedSimpleGraph (Fin 5) := F2.maxPos
/-- Minimal non-chordal signed complete bigraph `F*₃`. -/
def Fstar3 : SignedSimpleGraph (Fin 6) := F3.maxPos
/-- Minimal non-chordal signed complete bigraph `F*₄`. -/
def Fstar4 : SignedSimpleGraph (Fin 6) := F4.maxPos

/-- Positive edge pairs of `F**₄`. -/
def posFstarStar4 : List (Fin 6 × Fin 6) :=
  [(0, 5), (1, 3), (1, 5), (2, 3), (2, 4)]
theorem posFstarStar4_def :
    posFstarStar4 = [(0, 5), (1, 3), (1, 5), (2, 3), (2, 4)] := rfl
/-- Minimal non-chordal signed complete bigraph `F**₄`. -/
def FstarStar4 : SignedSimpleGraph (Fin 6) where
  toSimpleGraph := graphOfList edgesF4 (by decide)
  posGraph := graphOfList posFstarStar4 (by decide)
  posGraph_le := by
    intro u v h; change pairSym posFstarStar4 u v = true at h
    revert u v h; decide

@[simp] theorem Fstar1_adj_iff (u v : Fin 4) :
    Fstar1.Adj u v ↔ pairSym edgesF1 u v = true := Iff.rfl
@[simp] theorem Fstar1_posAdj_iff (u v : Fin 4) : ¬ Fstar1.PosAdj u v := id
@[simp] theorem Fstar2_adj_iff (u v : Fin 5) :
    Fstar2.Adj u v ↔ pairSym edgesF2 u v = true := Iff.rfl
@[simp] theorem Fstar2_posAdj_iff (u v : Fin 5) :
    Fstar2.PosAdj u v ↔ pairSym edgesF2 u v = true ∧ ¬ pairSym negF2 u v = true := Iff.rfl
@[simp] theorem Fstar3_adj_iff (u v : Fin 6) :
    Fstar3.Adj u v ↔ pairSym edgesF3 u v = true := Iff.rfl
@[simp] theorem Fstar3_posAdj_iff (u v : Fin 6) :
    Fstar3.PosAdj u v ↔ pairSym edgesF3 u v = true ∧ ¬ pairSym negF3 u v = true := Iff.rfl
@[simp] theorem Fstar4_adj_iff (u v : Fin 6) :
    Fstar4.Adj u v ↔ pairSym edgesF4 u v = true := Iff.rfl
@[simp] theorem Fstar4_posAdj_iff (u v : Fin 6) :
    Fstar4.PosAdj u v ↔ pairSym edgesF4 u v = true ∧ ¬ pairSym negF4 u v = true := Iff.rfl
@[simp] theorem FstarStar4_adj_iff (u v : Fin 6) :
    FstarStar4.Adj u v ↔ pairSym edgesF4 u v = true := Iff.rfl
@[simp] theorem FstarStar4_posAdj_iff (u v : Fin 6) :
    FstarStar4.PosAdj u v ↔ pairSym posFstarStar4 u v = true := Iff.rfl

/-- Underlying edge pairs of `F₅`. -/
def edgesF5 : List (Fin 6 × Fin 6) :=
  [(0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
theorem edgesF5_def :
    edgesF5 = [(0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)] := rfl
/-- Required negative edge pairs of `F₅`. -/
def negF5 : List (Fin 6 × Fin 6) := [(1, 3), (2, 4)]
theorem negF5_def : negF5 = [(1, 3), (2, 4)] := rfl
/-- Additional forbidden template `F₅` for non-separable bigraphs (`K_{3,3} - e`). -/
def F5 : Template (Fin 6) := mkNegTemplate edgesF5 negF5 (by decide) (by decide)
@[simp] theorem F5_adj_iff (u v : Fin 6) :
    F5.toSimpleGraph.Adj u v ↔ pairSym edgesF5 u v = true := Iff.rfl
@[simp] theorem F5_reqPos_adj (u v : Fin 6) : ¬ F5.reqPos.Adj u v := id
@[simp] theorem F5_reqNeg_adj (u v : Fin 6) :
    F5.reqNeg.Adj u v ↔ pairSym negF5 u v = true := Iff.rfl

/-- Underlying edge pairs of `F₆`. -/
def edgesF6 : List (Fin 8 × Fin 8) :=
  [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7),
   (3, 4), (3, 5), (3, 6), (3, 7)]
theorem edgesF6_def : edgesF6 =
    [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7),
     (3, 4), (3, 5), (3, 6), (3, 7)] := rfl
/-- Required negative edge pairs of `F₆`. -/
def negF6 : List (Fin 8 × Fin 8) := [(0, 4), (1, 4), (2, 5), (3, 6), (3, 7)]
theorem negF6_def : negF6 = [(0, 4), (1, 4), (2, 5), (3, 6), (3, 7)] := rfl
/-- Additional forbidden template `F₆` for non-separable bigraphs on `8` vertices. -/
def F6 : Template (Fin 8) := mkNegTemplate edgesF6 negF6 (by decide) (by decide)
@[simp] theorem F6_adj_iff (u v : Fin 8) :
    F6.toSimpleGraph.Adj u v ↔ pairSym edgesF6 u v = true := Iff.rfl
@[simp] theorem F6_reqPos_adj (u v : Fin 8) : ¬ F6.reqPos.Adj u v := id
@[simp] theorem F6_reqNeg_adj (u v : Fin 8) :
    F6.reqNeg.Adj u v ↔ pairSym negF6 u v = true := Iff.rfl

/-- Underlying edge pairs of `Z₁`. -/
def edgesZ1 : List (Fin 5 × Fin 5) := [(0, 2), (0, 3), (1, 2), (1, 3), (1, 4)]
theorem edgesZ1_def : edgesZ1 = [(0, 2), (0, 3), (1, 2), (1, 3), (1, 4)] := rfl
/-- Required negative edge pairs of `Z₁`. -/
def negZ1 : List (Fin 5 × Fin 5) := [(1, 2), (1, 3)]
theorem negZ1_def : negZ1 = [(1, 2), (1, 3)] := rfl
/-- Auxiliary template `Z₁` on `{y_l, y_r}` (`0, 1`) and `{x_i, x_j, x_k}` (`2, 3, 4`). -/
def Z1 : Template (Fin 5) := mkNegTemplate edgesZ1 negZ1 (by decide) (by decide)
@[simp] theorem Z1_adj_iff (u v : Fin 5) :
    Z1.toSimpleGraph.Adj u v ↔ pairSym edgesZ1 u v = true := Iff.rfl
@[simp] theorem Z1_reqPos_adj (u v : Fin 5) : ¬ Z1.reqPos.Adj u v := id
@[simp] theorem Z1_reqNeg_adj (u v : Fin 5) :
    Z1.reqNeg.Adj u v ↔ pairSym negZ1 u v = true := Iff.rfl

/-- Underlying edge pairs of `Z₂`. -/
def edgesZ2 : List (Fin 6 × Fin 6) :=
  [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5)]
theorem edgesZ2_def : edgesZ2 = [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5)] := rfl
/-- Required negative edge pairs of `Z₂`. -/
def negZ2 : List (Fin 6 × Fin 6) := [(0, 3), (1, 3), (2, 4)]
theorem negZ2_def : negZ2 = [(0, 3), (1, 3), (2, 4)] := rfl
/-- Auxiliary template `Z₂` on `{y_l, y_q, y_r}` (`0, 1, 2`) and `{x_i, x_j, x_k}` (`3, 4, 5`). -/
def Z2 : Template (Fin 6) := mkNegTemplate edgesZ2 negZ2 (by decide) (by decide)
@[simp] theorem Z2_adj_iff (u v : Fin 6) :
    Z2.toSimpleGraph.Adj u v ↔ pairSym edgesZ2 u v = true := Iff.rfl
@[simp] theorem Z2_reqPos_adj (u v : Fin 6) : ¬ Z2.reqPos.Adj u v := id
@[simp] theorem Z2_reqNeg_adj (u v : Fin 6) :
    Z2.reqNeg.Adj u v ↔ pairSym negZ2 u v = true := Iff.rfl

/-- Forbidden even-cycle template `C_{2k}` (all edges sign-unrestricted). -/
def C2k (k : ℕ) : Template (Fin (2 * k)) where
  toSimpleGraph := SimpleGraph.cycleGraph (2 * k)
  reqPos := ⊥
  reqNeg := ⊥
  reqPos_le := bot_le
  reqNeg_le := bot_le
  disjoint_pos_neg := disjoint_bot_left

@[simp] theorem C2k_toSimpleGraph (k : ℕ) :
    (C2k k).toSimpleGraph = SimpleGraph.cycleGraph (2 * k) := rfl
@[simp] theorem C2k_reqPos_adj (k : ℕ) (u v : Fin (2 * k)) : ¬ (C2k k).reqPos.Adj u v := id
@[simp] theorem C2k_reqNeg_adj (k : ℕ) (u v : Fin (2 * k)) : ¬ (C2k k).reqNeg.Adj u v := id

/-- Underlying edge pairs of `D`. -/
def edgesD : List (Fin 6 × Fin 6) :=
  [(0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5)]
theorem edgesD_def : edgesD = [(0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5)] := rfl
/-- Required negative edge pairs of `D`. -/
def negD : List (Fin 6 × Fin 6) := [(1, 4)]
theorem negD_def : negD = [(1, 4)] := rfl
/-- Forbidden template `D` (`C_6` with one required negative chord). -/
def D : Template (Fin 6) := mkNegTemplate edgesD negD (by decide) (by decide)
@[simp] theorem D_adj_iff (u v : Fin 6) :
    D.toSimpleGraph.Adj u v ↔ pairSym edgesD u v = true := Iff.rfl
@[simp] theorem D_reqPos_adj (u v : Fin 6) : ¬ D.reqPos.Adj u v := id
@[simp] theorem D_reqNeg_adj (u v : Fin 6) :
    D.reqNeg.Adj u v ↔ pairSym negD u v = true := Iff.rfl

/-- Underlying edge pairs of `W₁`. -/
def edgesW1 : List (Fin 4 × Fin 4) := [(0, 2), (0, 3), (1, 2), (1, 3)]
theorem edgesW1_def : edgesW1 = [(0, 2), (0, 3), (1, 2), (1, 3)] := rfl
/-- Required negative edge pairs of `W₁`. -/
def negW1 : List (Fin 4 × Fin 4) := [(1, 2), (1, 3)]
theorem negW1_def : negW1 = [(1, 2), (1, 3)] := rfl
/-- Intermediate template `W₁` (`0=w, 1=x, 2=y, 3=z`). -/
def W1 : Template (Fin 4) := mkNegTemplate edgesW1 negW1 (by decide) (by decide)
@[simp] theorem W1_adj_iff (u v : Fin 4) :
    W1.toSimpleGraph.Adj u v ↔ pairSym edgesW1 u v = true := Iff.rfl
@[simp] theorem W1_reqPos_adj (u v : Fin 4) : ¬ W1.reqPos.Adj u v := id
@[simp] theorem W1_reqNeg_adj (u v : Fin 4) :
    W1.reqNeg.Adj u v ↔ pairSym negW1 u v = true := Iff.rfl

/-- Underlying edge pairs of `W₂`. -/
def edgesW2 : List (Fin 5 × Fin 5) := [(0, 3), (0, 4), (1, 3), (1, 4), (1, 2)]
theorem edgesW2_def : edgesW2 = [(0, 3), (0, 4), (1, 3), (1, 4), (1, 2)] := rfl
/-- Required negative edge pairs of `W₂`. -/
def negW2 : List (Fin 5 × Fin 5) := [(1, 3), (1, 4)]
theorem negW2_def : negW2 = [(1, 3), (1, 4)] := rfl
/-- Intermediate template `W₂` (`0=w, 1=x₂, 2=x, 3=y, 4=z`). -/
def W2 : Template (Fin 5) := mkNegTemplate edgesW2 negW2 (by decide) (by decide)
@[simp] theorem W2_adj_iff (u v : Fin 5) :
    W2.toSimpleGraph.Adj u v ↔ pairSym edgesW2 u v = true := Iff.rfl
@[simp] theorem W2_reqPos_adj (u v : Fin 5) : ¬ W2.reqPos.Adj u v := id
@[simp] theorem W2_reqNeg_adj (u v : Fin 5) :
    W2.reqNeg.Adj u v ↔ pairSym negW2 u v = true := Iff.rfl

/-- Underlying edge pairs of `W₃`. -/
def edgesW3 : List (Fin 5 × Fin 5) := [(0, 3), (0, 4), (1, 3), (1, 4), (1, 2), (0, 2)]
theorem edgesW3_def : edgesW3 = [(0, 3), (0, 4), (1, 3), (1, 4), (1, 2), (0, 2)] := rfl
/-- Required negative edge pairs of `W₃`. -/
def negW3 : List (Fin 5 × Fin 5) := [(1, 3), (1, 4), (0, 2)]
theorem negW3_def : negW3 = [(1, 3), (1, 4), (0, 2)] := rfl
/-- Intermediate template `W₃` (`0=w, 1=x₂, 2=x, 3=y, 4=z`). -/
def W3 : Template (Fin 5) := mkNegTemplate edgesW3 negW3 (by decide) (by decide)
@[simp] theorem W3_adj_iff (u v : Fin 5) :
    W3.toSimpleGraph.Adj u v ↔ pairSym edgesW3 u v = true := Iff.rfl
@[simp] theorem W3_reqPos_adj (u v : Fin 5) : ¬ W3.reqPos.Adj u v := id
@[simp] theorem W3_reqNeg_adj (u v : Fin 5) :
    W3.reqNeg.Adj u v ↔ pairSym negW3 u v = true := Iff.rfl

/-- Underlying edge pairs of `W₄`. -/
def edgesW4 : List (Fin 6 × Fin 6) :=
  [(0, 3), (0, 4), (1, 3), (1, 4), (1, 2), (2, 5), (0, 2)]
theorem edgesW4_def : edgesW4 = [(0, 3), (0, 4), (1, 3), (1, 4), (1, 2), (2, 5), (0, 2)] := rfl
/-- Required negative edge pairs of `W₄`. -/
def negW4 : List (Fin 6 × Fin 6) := [(1, 3), (1, 4), (0, 2)]
theorem negW4_def : negW4 = [(1, 3), (1, 4), (0, 2)] := rfl
/-- Intermediate template `W₄` (`0=w, 1=x₃, 2=x₂, 3=y, 4=z, 5=x`). -/
def W4 : Template (Fin 6) := mkNegTemplate edgesW4 negW4 (by decide) (by decide)
@[simp] theorem W4_adj_iff (u v : Fin 6) :
    W4.toSimpleGraph.Adj u v ↔ pairSym edgesW4 u v = true := Iff.rfl
@[simp] theorem W4_reqPos_adj (u v : Fin 6) : ¬ W4.reqPos.Adj u v := id
@[simp] theorem W4_reqNeg_adj (u v : Fin 6) :
    W4.reqNeg.Adj u v ↔ pairSym negW4 u v = true := Iff.rfl

/-- Underlying edge pairs of `W₅`. -/
def edgesW5 : List (Fin 5 × Fin 5) := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
theorem edgesW5_def : edgesW5 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)] := rfl
/-- Required negative edge pairs of `W₅`. -/
def negW5 : List (Fin 5 × Fin 5) := [(0, 2), (1, 3)]
theorem negW5_def : negW5 = [(0, 2), (1, 3)] := rfl
/-- Intermediate template `W₅` (`2=x, 3=x'` in `S`; `0, 1, 4` outside `S`). -/
def W5 : Template (Fin 5) := mkNegTemplate edgesW5 negW5 (by decide) (by decide)
@[simp] theorem W5_adj_iff (u v : Fin 5) :
    W5.toSimpleGraph.Adj u v ↔ pairSym edgesW5 u v = true := Iff.rfl
@[simp] theorem W5_reqPos_adj (u v : Fin 5) : ¬ W5.reqPos.Adj u v := id
@[simp] theorem W5_reqNeg_adj (u v : Fin 5) :
    W5.reqNeg.Adj u v ↔ pairSym negW5 u v = true := Iff.rfl

/-- Underlying edge pairs of `W₆`. -/
def edgesW6 : List (Fin 5 × Fin 5) := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
theorem edgesW6_def : edgesW6 = [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4)] := rfl
/-- Required negative edge pairs of `W₆`. -/
def negW6 : List (Fin 5 × Fin 5) := [(1, 3)]
theorem negW6_def : negW6 = [(1, 3)] := rfl
/-- Intermediate template `W₆` (`2=x, 3=x'` in `S`; `0, 1, 4` outside `S`). -/
def W6 : Template (Fin 5) := mkNegTemplate edgesW6 negW6 (by decide) (by decide)
@[simp] theorem W6_adj_iff (u v : Fin 5) :
    W6.toSimpleGraph.Adj u v ↔ pairSym edgesW6 u v = true := Iff.rfl
@[simp] theorem W6_reqPos_adj (u v : Fin 5) : ¬ W6.reqPos.Adj u v := id
@[simp] theorem W6_reqNeg_adj (u v : Fin 5) :
    W6.reqNeg.Adj u v ↔ pairSym negW6 u v = true := Iff.rfl

/-- `G` matches template `T` via `φ` with `φ ⁻¹' S = S₀`. -/
def MatchesTemplateAt {V W : Type*} (G : SignedSimpleGraph V) (T : Template W)
    (S : Set V) (S₀ : Set W) (φ : W → V) : Prop :=
  G.MatchesTemplate T φ ∧ ∀ w : W, φ w ∈ S ↔ w ∈ S₀

theorem matchesTemplateAt_def {V W : Type*} (G : SignedSimpleGraph V) (T : Template W)
    (S : Set V) (S₀ : Set W) (φ : W → V) :
    MatchesTemplateAt G T S S₀ φ = (G.MatchesTemplate T φ ∧ ∀ w : W, φ w ∈ S ↔ w ∈ S₀) := rfl

@[simp] theorem matchesTemplateAt_iff {V W : Type*} {G : SignedSimpleGraph V} {T : Template W}
    {S : Set V} {S₀ : Set W} {φ : W → V} :
    MatchesTemplateAt G T S S₀ φ ↔ G.MatchesTemplate T φ ∧ ∀ w : W, φ w ∈ S ↔ w ∈ S₀ :=
  Iff.rfl

/-- `G` contains template `T` with exact intersection `S₀` in `S`. -/
def ContainsTemplateAt {V W : Type*} (G : SignedSimpleGraph V) (T : Template W)
    (S : Set V) (S₀ : Set W) : Prop :=
  ∃ φ : W → V, MatchesTemplateAt G T S S₀ φ

theorem containsTemplateAt_def {V W : Type*} (G : SignedSimpleGraph V) (T : Template W)
    (S : Set V) (S₀ : Set W) :
    ContainsTemplateAt G T S S₀ = ∃ φ : W → V, MatchesTemplateAt G T S S₀ φ := rfl

@[simp] theorem containsTemplateAt_iff {V W : Type*} {G : SignedSimpleGraph V} {T : Template W}
    {S : Set V} {S₀ : Set W} :
    ContainsTemplateAt G T S S₀ ↔ ∃ φ : W → V, MatchesTemplateAt G T S S₀ φ :=
  Iff.rfl

theorem ContainsTemplateAt.containsTemplate {V W : Type*} {G : SignedSimpleGraph V} {T : Template W}
    {S : Set V} {S₀ : Set W} (h : ContainsTemplateAt G T S S₀) : G.ContainsTemplate T :=
  let ⟨_, hφ, _⟩ := h
  ⟨hφ.pullback, hφ.pullback_realizes, ⟨hφ.pullbackEmbedding⟩⟩

end FiniteTemplates

section TadpolesSumsJoins

/-- Parameters `(isType2, len)` of a tadpole template in `𝒯₁ ∪ 𝒯₂`:
`isType2 = false` requires `1 ≤ len`; `isType2 = true` requires `2 ≤ len`. -/
@[ext]
structure TadpoleShape where
  /-- Whether the tadpole belongs to type 2 (`𝒯₂`). -/
  isType2 : Bool
  /-- Tail path length `k`. -/
  len : ℕ
  /-- Length bound `1 ≤ len`. -/
  len_pos : 1 ≤ len
  /-- Type-2 length bound `2 ≤ len`. -/
  type2_ge : isType2 = true → 2 ≤ len

/-- Predicates for whether `s : TadpoleShape` represents `W₁`. -/
def TadpoleShape.isW1 (s : TadpoleShape) : Bool := !s.isType2 && s.len == 1
@[simp] theorem TadpoleShape.isW1_iff (s : TadpoleShape) :
    s.isW1 = true ↔ s.isType2 = false ∧ s.len = 1 := by simp [TadpoleShape.isW1]

/-- Vertex type `Fin 3 ⊕ Fin s.len` of a tadpole:
`.inl 0 = w`, `.inl 1 = y`, `.inl 2 = z`, `.inr i = x_{i+1}` (so `.inr 0 = x₁ = x`). -/
abbrev TadpoleVert (s : TadpoleShape) : Type := Fin 3 ⊕ Fin s.len

/-- The end vertex `x = x₁` of `TadpoleVert s`. -/
def tadpoleEnd (s : TadpoleShape) : TadpoleVert s := .inr ⟨0, s.len_pos⟩
/-- The neck vertex `x_k` adjacent to heads `y, z`. -/
def tadpoleNeck (s : TadpoleShape) : TadpoleVert s :=
  .inr ⟨s.len - 1, Nat.sub_lt s.len_pos one_pos⟩
/-- The head `w` of `TadpoleVert s`. -/
def tadpoleW (s : TadpoleShape) : TadpoleVert s := .inl 0
/-- The head `y` of `TadpoleVert s`. -/
def tadpoleY (s : TadpoleShape) : TadpoleVert s := .inl 1
/-- The head `z` of `TadpoleVert s`. -/
def tadpoleZ (s : TadpoleShape) : TadpoleVert s := .inl 2

theorem tadpoleEnd_def (s : TadpoleShape) : tadpoleEnd s = .inr ⟨0, s.len_pos⟩ := rfl
theorem tadpoleNeck_def (s : TadpoleShape) :
    tadpoleNeck s = .inr ⟨s.len - 1, Nat.sub_lt s.len_pos one_pos⟩ := rfl
theorem tadpoleW_def (s : TadpoleShape) : tadpoleW s = .inl 0 := rfl
theorem tadpoleY_def (s : TadpoleShape) : tadpoleY s = .inl 1 := rfl
theorem tadpoleZ_def (s : TadpoleShape) : tadpoleZ s = .inl 2 := rfl

@[simp] theorem tadpoleW_ne_y (s : TadpoleShape) : tadpoleW s ≠ tadpoleY s := by
  simp [tadpoleW, tadpoleY]
@[simp] theorem tadpoleY_ne_w (s : TadpoleShape) : tadpoleY s ≠ tadpoleW s := by
  simp [tadpoleW, tadpoleY]
@[simp] theorem tadpoleW_ne_z (s : TadpoleShape) : tadpoleW s ≠ tadpoleZ s := by
  simp [tadpoleW, tadpoleZ]
@[simp] theorem tadpoleZ_ne_w (s : TadpoleShape) : tadpoleZ s ≠ tadpoleW s := by
  simp [tadpoleW, tadpoleZ]
@[simp] theorem tadpoleY_ne_z (s : TadpoleShape) : tadpoleY s ≠ tadpoleZ s := by
  simp [tadpoleY, tadpoleZ]
@[simp] theorem tadpoleZ_ne_y (s : TadpoleShape) : tadpoleZ s ≠ tadpoleY s := by
  simp [tadpoleY, tadpoleZ]
@[simp] theorem tadpoleW_ne_inr (s : TadpoleShape) (i : Fin s.len) :
    tadpoleW s ≠ .inr i := by simp [tadpoleW]
@[simp] theorem inr_ne_tadpoleW (s : TadpoleShape) (i : Fin s.len) :
    .inr i ≠ tadpoleW s := by simp [tadpoleW]
@[simp] theorem tadpoleY_ne_inr (s : TadpoleShape) (i : Fin s.len) :
    tadpoleY s ≠ .inr i := by simp [tadpoleY]
@[simp] theorem inr_ne_tadpoleY (s : TadpoleShape) (i : Fin s.len) :
    .inr i ≠ tadpoleY s := by simp [tadpoleY]
@[simp] theorem tadpoleZ_ne_inr (s : TadpoleShape) (i : Fin s.len) :
    tadpoleZ s ≠ .inr i := by simp [tadpoleZ]
@[simp] theorem inr_ne_tadpoleZ (s : TadpoleShape) (i : Fin s.len) :
    .inr i ≠ tadpoleZ s := by simp [tadpoleZ]
@[simp] theorem tadpoleW_ne_end (s : TadpoleShape) : tadpoleW s ≠ tadpoleEnd s :=
  tadpoleW_ne_inr s _
@[simp] theorem tadpoleEnd_ne_w (s : TadpoleShape) : tadpoleEnd s ≠ tadpoleW s :=
  inr_ne_tadpoleW s _
@[simp] theorem tadpoleY_ne_end (s : TadpoleShape) : tadpoleY s ≠ tadpoleEnd s :=
  tadpoleY_ne_inr s _
@[simp] theorem tadpoleEnd_ne_y (s : TadpoleShape) : tadpoleEnd s ≠ tadpoleY s :=
  inr_ne_tadpoleY s _
@[simp] theorem tadpoleZ_ne_end (s : TadpoleShape) : tadpoleZ s ≠ tadpoleEnd s :=
  tadpoleZ_ne_inr s _
@[simp] theorem tadpoleEnd_ne_z (s : TadpoleShape) : tadpoleEnd s ≠ tadpoleZ s :=
  inr_ne_tadpoleZ s _
@[simp] theorem tadpoleW_ne_neck (s : TadpoleShape) : tadpoleW s ≠ tadpoleNeck s :=
  tadpoleW_ne_inr s _
@[simp] theorem tadpoleNeck_ne_w (s : TadpoleShape) : tadpoleNeck s ≠ tadpoleW s :=
  inr_ne_tadpoleW s _
@[simp] theorem tadpoleY_ne_neck (s : TadpoleShape) : tadpoleY s ≠ tadpoleNeck s :=
  tadpoleY_ne_inr s _
@[simp] theorem tadpoleNeck_ne_y (s : TadpoleShape) : tadpoleNeck s ≠ tadpoleY s :=
  inr_ne_tadpoleY s _
@[simp] theorem tadpoleZ_ne_neck (s : TadpoleShape) : tadpoleZ s ≠ tadpoleNeck s :=
  tadpoleZ_ne_inr s _
@[simp] theorem tadpoleNeck_ne_z (s : TadpoleShape) : tadpoleNeck s ≠ tadpoleZ s :=
  inr_ne_tadpoleZ s _

/-- Required negative edge relation on `TadpoleVert s`. -/
def tadpoleNegPred (s : TadpoleShape) (u v : TadpoleVert s) : Prop :=
  (u = tadpoleNeck s ∧ (v = tadpoleY s ∨ v = tadpoleZ s)) ∨
  (v = tadpoleNeck s ∧ (u = tadpoleY s ∨ u = tadpoleZ s)) ∨
  (∃ hk : s.isType2 = true,
    (u = tadpoleW s ∧ v = .inr ⟨s.len - 2, by have := s.type2_ge hk; omega⟩) ∨
    (v = tadpoleW s ∧ u = .inr ⟨s.len - 2, by have := s.type2_ge hk; omega⟩))

theorem tadpoleNegPred_def (s : TadpoleShape) (u v : TadpoleVert s) :
    tadpoleNegPred s u v =
      ((u = tadpoleNeck s ∧ (v = tadpoleY s ∨ v = tadpoleZ s)) ∨
       (v = tadpoleNeck s ∧ (u = tadpoleY s ∨ u = tadpoleZ s)) ∨
       (∃ hk : s.isType2 = true,
         (u = tadpoleW s ∧ v = .inr ⟨s.len - 2, by have := s.type2_ge hk; omega⟩) ∨
         (v = tadpoleW s ∧ u = .inr ⟨s.len - 2, by have := s.type2_ge hk; omega⟩))) := rfl

/-- Underlying adjacency relation on `TadpoleVert s`. -/
def tadpoleAdjPred (s : TadpoleShape) (u v : TadpoleVert s) : Prop :=
  (u = tadpoleW s ∧ (v = tadpoleY s ∨ v = tadpoleZ s)) ∨
  (v = tadpoleW s ∧ (u = tadpoleY s ∨ u = tadpoleZ s)) ∨
  (∃ i j : Fin s.len, u = .inr i ∧ v = .inr j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
  tadpoleNegPred s u v

theorem tadpoleAdjPred_def (s : TadpoleShape) (u v : TadpoleVert s) :
    tadpoleAdjPred s u v =
      ((u = tadpoleW s ∧ (v = tadpoleY s ∨ v = tadpoleZ s)) ∨
       (v = tadpoleW s ∧ (u = tadpoleY s ∨ u = tadpoleZ s)) ∨
       (∃ i j : Fin s.len,
         u = .inr i ∧ v = .inr j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
       tadpoleNegPred s u v) := rfl

theorem tadpoleNeg_symm (s : TadpoleShape) {u v : TadpoleVert s} :
    tadpoleNegPred s u v → tadpoleNegPred s v u := by
  rintro (h | h | ⟨hk, h | h⟩)
  exacts [.inr (.inl h), .inl h, .inr (.inr ⟨hk, .inr h⟩), .inr (.inr ⟨hk, .inl h⟩)]

theorem tadpoleNeg_irrefl (s : TadpoleShape) (u : TadpoleVert s) :
    ¬ tadpoleNegPred s u u := by
  rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) <;>
    simp_all [tadpoleNeck, tadpoleW, tadpoleY, tadpoleZ]

theorem tadpoleAdj_symm (s : TadpoleShape) {u v : TadpoleVert s} :
    tadpoleAdjPred s u v → tadpoleAdjPred s v u := by
  rintro (h | h | ⟨i, j, hi, hj, hij⟩ | h)
  exacts [.inr (.inl h), .inl h, .inr (.inr (.inl ⟨j, i, hj, hi, hij.symm⟩)),
    .inr (.inr (.inr (tadpoleNeg_symm s h)))]

theorem tadpoleAdj_irrefl (s : TadpoleShape) (u : TadpoleVert s) :
    ¬ tadpoleAdjPred s u u := by
  rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨i, j, hi, hj, hij⟩ | h)
  · simp_all [tadpoleW, tadpoleY]
  · simp_all [tadpoleW, tadpoleZ]
  · simp_all [tadpoleW, tadpoleY]
  · simp_all [tadpoleW, tadpoleZ]
  · obtain rfl : i = j := Sum.inr.inj (hi.symm.trans hj); omega
  · exact tadpoleNeg_irrefl s u h

@[simp] theorem tadpoleNegPred_inl_inl (s : TadpoleShape) (a b : Fin 3) :
    ¬ tadpoleNegPred s (.inl a) (.inl b) := by
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩) <;> cases h

@[simp] theorem tadpoleNegPred_inr_inr (s : TadpoleShape) (i j : Fin s.len) :
    ¬ tadpoleNegPred s (.inr i) (.inr j) := by
  rintro (⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩) <;> cases h

theorem tadpoleNegPred_inl_inr (s : TadpoleShape) (a : Fin 3) (j : Fin s.len) :
    tadpoleNegPred s (.inl a) (.inr j) ↔
      (j.val = s.len - 1 ∧ (a = 1 ∨ a = 2)) ∨
      (s.isType2 = true ∧ a = 0 ∧ j.val + 2 = s.len) := by
  constructor
  · rintro (⟨h, _⟩ | ⟨hj, ha⟩ | ⟨ht, ⟨ha, hj⟩ | ⟨_, h⟩⟩)
    · cases h
    · left; refine ⟨congrArg Fin.val (Sum.inr.inj hj), ?_⟩
      rcases ha with ha | ha <;> [exact .inl (Sum.inl.inj ha); exact .inr (Sum.inl.inj ha)]
    · right; have := s.type2_ge ht; refine ⟨ht, Sum.inl.inj ha, ?_⟩
      have hv := congrArg Fin.val (Sum.inr.inj hj); dsimp only at hv; omega
    · cases h
  · rintro (⟨hj, rfl | rfl⟩ | ⟨ht, rfl, hj⟩)
    · exact .inr (.inl ⟨congrArg Sum.inr (Fin.ext hj), .inl rfl⟩)
    · exact .inr (.inl ⟨congrArg Sum.inr (Fin.ext hj), .inr rfl⟩)
    · have := s.type2_ge ht
      exact .inr (.inr ⟨ht, .inl ⟨rfl, congrArg Sum.inr (Fin.ext (by dsimp; omega))⟩⟩)

theorem tadpoleNegPred_inr_inl (s : TadpoleShape) (i : Fin s.len) (b : Fin 3) :
    tadpoleNegPred s (.inr i) (.inl b) ↔
      (i.val = s.len - 1 ∧ (b = 1 ∨ b = 2)) ∨
      (s.isType2 = true ∧ b = 0 ∧ i.val + 2 = s.len) := by
  refine ⟨fun h ↦ (tadpoleNegPred_inl_inr s b i).mp (tadpoleNeg_symm s h),
    fun h ↦ tadpoleNeg_symm s ((tadpoleNegPred_inl_inr s b i).mpr h)⟩

theorem tadpoleAdjPred_inl_inl (s : TadpoleShape) (a b : Fin 3) :
    tadpoleAdjPred s (.inl a) (.inl b) ↔
      (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) := by
  constructor
  · rintro (⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩ | ⟨_, _, h, _⟩ | h)
    · left; exact ⟨Sum.inl.inj ha, .inl (Sum.inl.inj hb)⟩
    · left; exact ⟨Sum.inl.inj ha, .inr (Sum.inl.inj hb)⟩
    · right; exact ⟨Sum.inl.inj hb, .inl (Sum.inl.inj ha)⟩
    · right; exact ⟨Sum.inl.inj hb, .inr (Sum.inl.inj ha)⟩
    · cases h
    · exact False.elim (tadpoleNegPred_inl_inl s a b h)
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    exacts [.inl ⟨rfl, .inl rfl⟩, .inl ⟨rfl, .inr rfl⟩,
      .inr (.inl ⟨rfl, .inl rfl⟩), .inr (.inl ⟨rfl, .inr rfl⟩)]

theorem tadpoleAdjPred_inl_inr (s : TadpoleShape) (a : Fin 3) (j : Fin s.len) :
    tadpoleAdjPred s (.inl a) (.inr j) ↔ tadpoleNegPred s (.inl a) (.inr j) := by
  constructor
  · rintro (⟨_, h | h⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | h)
    · cases h
    · cases h
    · cases h
    · cases h
    · exact h
  · exact fun h ↦ .inr (.inr (.inr h))

theorem tadpoleAdjPred_inr_inl (s : TadpoleShape) (i : Fin s.len) (b : Fin 3) :
    tadpoleAdjPred s (.inr i) (.inl b) ↔ tadpoleNegPred s (.inr i) (.inl b) := by
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h | h⟩ | ⟨_, _, _, h, _⟩ | h)
    · cases h
    · cases h
    · cases h
    · cases h
    · exact h
  · exact fun h ↦ .inr (.inr (.inr h))

theorem tadpoleAdjPred_inr_inr (s : TadpoleShape) (i j : Fin s.len) :
    tadpoleAdjPred s (.inr i) (.inr j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h | h⟩ | ⟨i', j', hi, hj, hij⟩ | h)
    · cases h
    · cases h
    · cases h
    · obtain rfl := Sum.inr.inj hi; obtain rfl := Sum.inr.inj hj; exact hij
    · exact False.elim (tadpoleNegPred_inr_inr s i j h)
  · exact fun h ↦ .inr (.inr (.inl ⟨i, j, rfl, rfl, h⟩))

/-- The three-colored template of a tadpole `s : TadpoleShape` (`𝒯₁` or `𝒯₂`). -/
def tadpoleTemplate (s : TadpoleShape) : Template (TadpoleVert s) where
  toSimpleGraph := ⟨tadpoleAdjPred s, ⟨fun _ _ ↦ tadpoleAdj_symm s⟩, ⟨tadpoleAdj_irrefl s⟩⟩
  reqPos := ⊥
  reqNeg := ⟨tadpoleNegPred s, ⟨fun _ _ ↦ tadpoleNeg_symm s⟩, ⟨tadpoleNeg_irrefl s⟩⟩
  reqPos_le := bot_le
  reqNeg_le := fun _ _ h ↦ .inr (.inr (.inr h))
  disjoint_pos_neg := disjoint_bot_left

@[simp] theorem tadpoleTemplate_adj (s : TadpoleShape) (u v : TadpoleVert s) :
    (tadpoleTemplate s).toSimpleGraph.Adj u v ↔ tadpoleAdjPred s u v := Iff.rfl
@[simp] theorem tadpoleTemplate_reqPos (s : TadpoleShape) (u v : TadpoleVert s) :
    ¬ (tadpoleTemplate s).reqPos.Adj u v := id
@[simp] theorem tadpoleTemplate_reqNeg (s : TadpoleShape) (u v : TadpoleVert s) :
    (tadpoleTemplate s).reqNeg.Adj u v ↔ tadpoleNegPred s u v := Iff.rfl

/-- Canonical `Fin 2` bipartition of `tadpoleTemplate s` sending `tadpoleEnd s` to `0`. -/
def tadpolePart (s : TadpoleShape) : TadpoleVert s → Fin 2
  | .inl 0 => ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩
  | .inl 1 | .inl 2 => 1 - ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩
  | .inr i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

@[simp] theorem tadpolePart_end (s : TadpoleShape) : tadpolePart s (tadpoleEnd s) = 0 := rfl
@[simp] theorem tadpolePart_w (s : TadpoleShape) :
    tadpolePart s (tadpoleW s) = ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl
@[simp] theorem tadpolePart_y (s : TadpoleShape) :
    tadpolePart s (tadpoleY s) = 1 - ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl
@[simp] theorem tadpolePart_z (s : TadpoleShape) :
    tadpolePart s (tadpoleZ s) = 1 - ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl
@[simp] theorem tadpolePart_neck (s : TadpoleShape) :
    tadpolePart s (tadpoleNeck s) = ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl

@[simp] theorem tadpolePart_inl_zero (s : TadpoleShape) :
    tadpolePart s (.inl 0) = ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl
@[simp] theorem tadpolePart_inl_one (s : TadpoleShape) :
    tadpolePart s (.inl 1) = 1 - ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl
@[simp] theorem tadpolePart_inl_two (s : TadpoleShape) :
    tadpolePart s (.inl 2) = 1 - ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ := rfl
@[simp] theorem tadpolePart_inr (s : TadpoleShape) (i : Fin s.len) :
    tadpolePart s (.inr i) = ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ := rfl

theorem tadpolePart_valid (s : TadpoleShape) {u v : TadpoleVert s}
    (h : (tadpoleTemplate s).toSimpleGraph.Adj u v) : tadpolePart s u ≠ tadpolePart s v := by
  have hk := s.len_pos
  have fin2_ne : ∀ a : Fin 2, 1 - a ≠ a := fun a ↦ by fin_cases a <;> decide
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨i, j, rfl, rfl, hij⟩ |
      (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
  · exact (fin2_ne _).symm
  · exact (fin2_ne _).symm
  · exact fin2_ne _
  · exact fin2_ne _
  · simp only [tadpolePart, ne_eq, Fin.ext_iff]; omega
  · simp only [tadpolePart, tadpoleNeck, tadpoleY]; exact (fin2_ne _).symm
  · simp only [tadpolePart, tadpoleNeck, tadpoleZ]; exact (fin2_ne _).symm
  · simp only [tadpolePart, tadpoleNeck, tadpoleY]; exact fin2_ne _
  · simp only [tadpolePart, tadpoleNeck, tadpoleZ]; exact fin2_ne _
  · have := s.type2_ge ht; simp only [tadpolePart, tadpoleW, ne_eq, Fin.ext_iff]; omega
  · have := s.type2_ge ht; simp only [tadpolePart, tadpoleW, ne_eq, Fin.ext_iff]; omega

/-- Vertex type `(Fin 3 ⊕ Fin s₁.len) ⊕ (Fin 3 ⊕ Fin (s₂.len - 1))` of the sum of `s₁` and `s₂`
obtained by identifying `tadpoleEnd s₁` and `tadpoleEnd s₂`. -/
abbrev SumVert (s₁ s₂ : TadpoleShape) : Type := TadpoleVert s₁ ⊕ (Fin 3 ⊕ Fin (s₂.len - 1))

/-- Inclusion of the second tadpole into `SumVert s₁ s₂` identifying its end with
`tadpoleEnd s₁`. -/
def sumInr (s₁ s₂ : TadpoleShape) : TadpoleVert s₂ → SumVert s₁ s₂
  | .inl a => .inr (.inl a)
  | .inr j => if _ : j.val = 0 then .inl (tadpoleEnd s₁)
      else .inr (.inr ⟨j.val - 1, by have := j.isLt; omega⟩)

@[simp] theorem sumInr_inl (s₁ s₂ : TadpoleShape) (a : Fin 3) :
    sumInr s₁ s₂ (.inl a) = .inr (.inl a) := rfl

theorem sumInr_inr_def (s₁ s₂ : TadpoleShape) (j : Fin s₂.len) :
    sumInr s₁ s₂ (.inr j) = if _ : j.val = 0 then .inl (tadpoleEnd s₁)
      else .inr (.inr ⟨j.val - 1, by have := j.isLt; omega⟩) := rfl

@[simp] theorem sumInr_end (s₁ s₂ : TadpoleShape) :
    sumInr s₁ s₂ (tadpoleEnd s₂) = .inl (tadpoleEnd s₁) := by simp [sumInr, tadpoleEnd]

@[simp] theorem sumInr_eq_inl_iff (s₁ s₂ : TadpoleShape) (v : TadpoleVert s₂)
    (u : TadpoleVert s₁) :
    sumInr s₁ s₂ v = .inl u ↔ v = tadpoleEnd s₂ ∧ u = tadpoleEnd s₁ := by
  rcases v with a | ⟨j, hj⟩
  · simp [sumInr, tadpoleEnd]
  · by_cases hj0 : j = 0
    · subst hj0; simp [sumInr, tadpoleEnd, eq_comm]
    · simp [sumInr, hj0, tadpoleEnd, Fin.ext_iff]

@[simp] theorem inl_eq_sumInr_iff (s₁ s₂ : TadpoleShape) (u : TadpoleVert s₁)
    (v : TadpoleVert s₂) :
    .inl u = sumInr s₁ s₂ v ↔ v = tadpoleEnd s₂ ∧ u = tadpoleEnd s₁ := by
  rw [eq_comm, sumInr_eq_inl_iff]

@[simp] theorem sumInr_inj_iff (s₁ s₂ : TadpoleShape) {a b : TadpoleVert s₂} :
    sumInr s₁ s₂ a = sumInr s₁ s₂ b ↔ a = b := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  rcases a with a | ⟨i, hi⟩ <;> rcases b with b | ⟨j, hj⟩ <;> simp only [sumInr] at h
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj h))
  · split_ifs at h; cases h
  · split_ifs at h; cases h
  · by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · exact congrArg Sum.inr (Fin.ext (hi0.trans hj0.symm))
    · simp only [hi0, hj0, ↓reduceDIte] at h; cases h
    · simp only [hi0, hj0, ↓reduceDIte] at h; cases h
    · simp only [hi0, hj0, ↓reduceDIte] at h
      have h1 := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
      change i - 1 = j - 1 at h1
      exact congrArg Sum.inr (Fin.ext (by change i = j; omega))

theorem sumInr_injective (s₁ s₂ : TadpoleShape) : Function.Injective (sumInr s₁ s₂) :=
  fun _ _ h ↦ (sumInr_inj_iff s₁ s₂).mp h

/-- Disjoint union lifting of edge predicates along `.inl` and `sumInr`. -/
def sumLiftPred {s₁ s₂ : TadpoleShape} (P₁ : TadpoleVert s₁ → TadpoleVert s₁ → Prop)
    (P₂ : TadpoleVert s₂ → TadpoleVert s₂ → Prop) (u v : SumVert s₁ s₂) : Prop :=
  (∃ a b, u = .inl a ∧ v = .inl b ∧ P₁ a b) ∨
  (∃ c d, u = sumInr s₁ s₂ c ∧ v = sumInr s₁ s₂ d ∧ P₂ c d)

theorem sumLift_symm {s₁ s₂ : TadpoleShape} {P₁ : TadpoleVert s₁ → TadpoleVert s₁ → Prop}
    {P₂ : TadpoleVert s₂ → TadpoleVert s₂ → Prop}
    (h₁ : ∀ a b, P₁ a b → P₁ b a) (h₂ : ∀ c d, P₂ c d → P₂ d c)
    {u v : SumVert s₁ s₂} : sumLiftPred P₁ P₂ u v → sumLiftPred P₁ P₂ v u := by
  rintro (⟨a, b, rfl, rfl, hp⟩ | ⟨c, d, rfl, rfl, hp⟩)
  exacts [.inl ⟨b, a, rfl, rfl, h₁ a b hp⟩, .inr ⟨d, c, rfl, rfl, h₂ c d hp⟩]

theorem sumLift_irrefl {s₁ s₂ : TadpoleShape} {P₁ : TadpoleVert s₁ → TadpoleVert s₁ → Prop}
    {P₂ : TadpoleVert s₂ → TadpoleVert s₂ → Prop}
    (h₁ : ∀ a, ¬ P₁ a a) (h₂ : ∀ c, ¬ P₂ c c) (u : SumVert s₁ s₂) : ¬ sumLiftPred P₁ P₂ u u := by
  rintro (⟨a, b, h, rfl, hp⟩ | ⟨c, d, h, hc, hp⟩)
  · cases Sum.inl.inj h; exact h₁ _ hp
  · obtain rfl := sumInr_injective s₁ s₂ (h.symm.trans hc); exact h₂ _ hp

/-- Sum template of two tadpoles `s₁, s₂` obtained by identifying `x = x'`. -/
def sumTemplate (s₁ s₂ : TadpoleShape) : Template (SumVert s₁ s₂) where
  toSimpleGraph :=
    ⟨sumLiftPred (tadpoleTemplate s₁).toSimpleGraph.Adj (tadpoleTemplate s₂).toSimpleGraph.Adj,
      ⟨fun _ _ ↦ sumLift_symm (fun _ _ h ↦ h.symm) (fun _ _ h ↦ h.symm)⟩,
      ⟨sumLift_irrefl (fun a ↦ (tadpoleTemplate s₁).toSimpleGraph.loopless.irrefl a)
        (fun c ↦ (tadpoleTemplate s₂).toSimpleGraph.loopless.irrefl c)⟩⟩
  reqPos := ⊥
  reqNeg :=
    ⟨sumLiftPred (tadpoleTemplate s₁).reqNeg.Adj (tadpoleTemplate s₂).reqNeg.Adj,
      ⟨fun _ _ ↦ sumLift_symm (fun _ _ h ↦ h.symm) (fun _ _ h ↦ h.symm)⟩,
      ⟨sumLift_irrefl (fun a ↦ (tadpoleTemplate s₁).reqNeg.loopless.irrefl a)
        (fun c ↦ (tadpoleTemplate s₂).reqNeg.loopless.irrefl c)⟩⟩
  reqPos_le := bot_le
  reqNeg_le := by
    rintro u v (⟨a, b, rfl, rfl, h⟩ | ⟨c, d, rfl, rfl, h⟩)
    exacts [.inl ⟨a, b, rfl, rfl, (tadpoleTemplate s₁).reqNeg_le h⟩,
      .inr ⟨c, d, rfl, rfl, (tadpoleTemplate s₂).reqNeg_le h⟩]
  disjoint_pos_neg := disjoint_bot_left

@[simp] theorem sumTemplate_adj (s₁ s₂ : TadpoleShape) (u v : SumVert s₁ s₂) :
    (sumTemplate s₁ s₂).toSimpleGraph.Adj u v ↔
      sumLiftPred (tadpoleTemplate s₁).toSimpleGraph.Adj
        (tadpoleTemplate s₂).toSimpleGraph.Adj u v :=
  Iff.rfl
@[simp] theorem sumTemplate_reqPos (s₁ s₂ : TadpoleShape) (u v : SumVert s₁ s₂) :
    ¬ (sumTemplate s₁ s₂).reqPos.Adj u v := id
@[simp] theorem sumTemplate_reqNeg (s₁ s₂ : TadpoleShape) (u v : SumVert s₁ s₂) :
    (sumTemplate s₁ s₂).reqNeg.Adj u v ↔
      sumLiftPred (tadpoleTemplate s₁).reqNeg.Adj (tadpoleTemplate s₂).reqNeg.Adj u v := Iff.rfl

/-- Canonical `Fin 2` bipartition of `sumTemplate s₁ s₂`. -/
def sumPart (s₁ s₂ : TadpoleShape) : SumVert s₁ s₂ → Fin 2
  | .inl a => tadpolePart s₁ a
  | .inr (.inl a) => tadpolePart s₂ (.inl a)
  | .inr (.inr j) => tadpolePart s₂ (.inr ⟨j.val + 1, by have := j.isLt; omega⟩)

@[simp] theorem sumPart_inl (s₁ s₂ : TadpoleShape) (a : TadpoleVert s₁) :
    sumPart s₁ s₂ (.inl a) = tadpolePart s₁ a := rfl
@[simp] theorem sumPart_inr_inl (s₁ s₂ : TadpoleShape) (a : Fin 3) :
    sumPart s₁ s₂ (.inr (.inl a)) = tadpolePart s₂ (.inl a) := rfl
@[simp] theorem sumPart_inr_inr (s₁ s₂ : TadpoleShape) (j : Fin (s₂.len - 1)) :
    sumPart s₁ s₂ (.inr (.inr j)) =
      tadpolePart s₂ (.inr ⟨j.val + 1, by have := j.isLt; omega⟩) := rfl

@[simp] theorem sumPart_sumInr (s₁ s₂ : TadpoleShape) (c : TadpoleVert s₂) :
    sumPart s₁ s₂ (sumInr s₁ s₂ c) = tadpolePart s₂ c := by
  rcases c with a | ⟨j, hj⟩
  · rfl
  · by_cases h0 : j = 0
    · subst h0; simp [sumInr, sumPart]
    · simp only [sumInr, h0, ↓reduceDIte, sumPart, tadpolePart]
      congr 1; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

theorem sumPart_valid (s₁ s₂ : TadpoleShape) {u v : SumVert s₁ s₂}
    (h : (sumTemplate s₁ s₂).toSimpleGraph.Adj u v) : sumPart s₁ s₂ u ≠ sumPart s₁ s₂ v := by
  rcases h with ⟨a, b, rfl, rfl, hp⟩ | ⟨c, d, rfl, rfl, hp⟩
  · exact tadpolePart_valid s₁ hp
  · rw [sumPart_sumInr, sumPart_sumInr]; exact tadpolePart_valid s₂ hp

/-- Vertex type `TadpoleVert s₁ ⊕ TadpoleVert s₂` of the join of `s₁` and `s₂`. -/
abbrev JoinVert (s₁ s₂ : TadpoleShape) : Type := TadpoleVert s₁ ⊕ TadpoleVert s₂

/-- Canonical `Fin 2` bipartition of `joinTemplate s₁ s₂ xxAdj`: `x` gets `0` and `x'` gets
`1` iff `xxAdj = true`. -/
def joinPart (s₁ s₂ : TadpoleShape) (xxAdj : Bool) : JoinVert s₁ s₂ → Fin 2
  | .inl a => tadpolePart s₁ a
  | .inr b => if xxAdj then 1 - tadpolePart s₂ b else tadpolePart s₂ b

@[simp] theorem joinPart_inl (s₁ s₂ : TadpoleShape) (xxAdj : Bool) (a : TadpoleVert s₁) :
    joinPart s₁ s₂ xxAdj (.inl a) = tadpolePart s₁ a := rfl
@[simp] theorem joinPart_inr (s₁ s₂ : TadpoleShape) (xxAdj : Bool) (b : TadpoleVert s₂) :
    joinPart s₁ s₂ xxAdj (.inr b) =
      if xxAdj then 1 - tadpolePart s₂ b else tadpolePart s₂ b := rfl

/-- Cross-edges between `T₁` and `T₂` in `joinTemplate s₁ s₂ xxAdj`. -/
def joinCrossEdge (s₁ s₂ : TadpoleShape) (xxAdj : Bool) :
    TadpoleVert s₁ → TadpoleVert s₂ → Prop
  | a, b =>
    (a = tadpoleEnd s₁ ∧ joinPart s₁ s₂ xxAdj (.inr b) = 1) ∨
    (b = tadpoleEnd s₂ ∧ joinPart s₁ s₂ xxAdj (.inl a) ≠ joinPart s₁ s₂ xxAdj (.inr b))

theorem joinCrossEdge_def (s₁ s₂ : TadpoleShape) (xxAdj : Bool)
    (a : TadpoleVert s₁) (b : TadpoleVert s₂) :
    joinCrossEdge s₁ s₂ xxAdj a b =
      ((a = tadpoleEnd s₁ ∧ joinPart s₁ s₂ xxAdj (.inr b) = 1) ∨
       (b = tadpoleEnd s₂ ∧ joinPart s₁ s₂ xxAdj (.inl a) ≠ joinPart s₁ s₂ xxAdj (.inr b))) := rfl

/-- Required positive cross-edges in `joinTemplate s₁ s₂ xxAdj`. -/
def joinCrossPos (s₁ s₂ : TadpoleShape) (xxAdj : Bool) :
    TadpoleVert s₁ → TadpoleVert s₂ → Prop
  | a, b => joinCrossEdge s₁ s₂ xxAdj a b ∧
    ¬ (a = tadpoleEnd s₁ ∧ s₂.isW1 = true ∧ xxAdj = true ∧ b = tadpoleW s₂) ∧
    ¬ (b = tadpoleEnd s₂ ∧ s₁.isW1 = true ∧ xxAdj = true ∧ a = tadpoleW s₁)

theorem joinCrossPos_def (s₁ s₂ : TadpoleShape) (xxAdj : Bool)
    (a : TadpoleVert s₁) (b : TadpoleVert s₂) :
    joinCrossPos s₁ s₂ xxAdj a b = (joinCrossEdge s₁ s₂ xxAdj a b ∧
      ¬ (a = tadpoleEnd s₁ ∧ s₂.isW1 = true ∧ xxAdj = true ∧ b = tadpoleW s₂) ∧
      ¬ (b = tadpoleEnd s₂ ∧ s₁.isW1 = true ∧ xxAdj = true ∧ a = tadpoleW s₁)) := rfl

/-- Underlying adjacency predicate of `joinTemplate s₁ s₂ xxAdj`. -/
def joinAdjPred (s₁ s₂ : TadpoleShape) (xxAdj : Bool) :
    JoinVert s₁ s₂ → JoinVert s₁ s₂ → Prop
  | .inl a₁, .inl a₂ => (tadpoleTemplate s₁).toSimpleGraph.Adj a₁ a₂
  | .inr b₁, .inr b₂ => (tadpoleTemplate s₂).toSimpleGraph.Adj b₁ b₂
  | .inl a, .inr b => joinCrossEdge s₁ s₂ xxAdj a b
  | .inr b, .inl a => joinCrossEdge s₁ s₂ xxAdj a b

@[simp] theorem joinAdjPred_inl_inl (s₁ s₂ : TadpoleShape) (xxAdj : Bool)
    (a₁ a₂ : TadpoleVert s₁) :
    joinAdjPred s₁ s₂ xxAdj (.inl a₁) (.inl a₂) =
      (tadpoleTemplate s₁).toSimpleGraph.Adj a₁ a₂ := rfl
@[simp] theorem joinAdjPred_inr_inr (s₁ s₂ : TadpoleShape) (xxAdj : Bool)
    (b₁ b₂ : TadpoleVert s₂) :
    joinAdjPred s₁ s₂ xxAdj (.inr b₁) (.inr b₂) =
      (tadpoleTemplate s₂).toSimpleGraph.Adj b₁ b₂ := rfl
@[simp] theorem joinAdjPred_inl_inr (s₁ s₂ : TadpoleShape) (xxAdj : Bool)
    (a : TadpoleVert s₁) (b : TadpoleVert s₂) :
    joinAdjPred s₁ s₂ xxAdj (.inl a) (.inr b) = joinCrossEdge s₁ s₂ xxAdj a b := rfl
@[simp] theorem joinAdjPred_inr_inl (s₁ s₂ : TadpoleShape) (xxAdj : Bool)
    (b : TadpoleVert s₂) (a : TadpoleVert s₁) :
    joinAdjPred s₁ s₂ xxAdj (.inr b) (.inl a) = joinCrossEdge s₁ s₂ xxAdj a b := rfl

/-- Required positive predicate of `joinTemplate s₁ s₂ xxAdj`. -/
def joinPosPred (s₁ s₂ : TadpoleShape) (xxAdj : Bool) :
    JoinVert s₁ s₂ → JoinVert s₁ s₂ → Prop
  | .inl _, .inl _ | .inr _, .inr _ => False
  | .inl a, .inr b | .inr b, .inl a => joinCrossPos s₁ s₂ xxAdj a b

@[simp] theorem joinPosPred_inl_inl (s₁ s₂ : TadpoleShape) (xxAdj : Bool)
    (a₁ a₂ : TadpoleVert s₁) : joinPosPred s₁ s₂ xxAdj (.inl a₁) (.inl a₂) = False := rfl
@[simp] theorem joinPosPred_inr_inr (s₁ s₂ : TadpoleShape) (xxAdj : Bool)
    (b₁ b₂ : TadpoleVert s₂) : joinPosPred s₁ s₂ xxAdj (.inr b₁) (.inr b₂) = False := rfl
@[simp] theorem joinPosPred_inl_inr (s₁ s₂ : TadpoleShape) (xxAdj : Bool)
    (a : TadpoleVert s₁) (b : TadpoleVert s₂) :
    joinPosPred s₁ s₂ xxAdj (.inl a) (.inr b) = joinCrossPos s₁ s₂ xxAdj a b := rfl
@[simp] theorem joinPosPred_inr_inl (s₁ s₂ : TadpoleShape) (xxAdj : Bool)
    (b : TadpoleVert s₂) (a : TadpoleVert s₁) :
    joinPosPred s₁ s₂ xxAdj (.inr b) (.inl a) = joinCrossPos s₁ s₂ xxAdj a b := rfl

/-- Required negative predicate of `joinTemplate s₁ s₂ xxAdj`. -/
def joinNegPred (s₁ s₂ : TadpoleShape) :
    JoinVert s₁ s₂ → JoinVert s₁ s₂ → Prop
  | .inl a₁, .inl a₂ => (tadpoleTemplate s₁).reqNeg.Adj a₁ a₂
  | .inr b₁, .inr b₂ => (tadpoleTemplate s₂).reqNeg.Adj b₁ b₂
  | .inl _, .inr _ | .inr _, .inl _ => False

@[simp] theorem joinNegPred_inl_inl (s₁ s₂ : TadpoleShape) (a₁ a₂ : TadpoleVert s₁) :
    joinNegPred s₁ s₂ (.inl a₁) (.inl a₂) = (tadpoleTemplate s₁).reqNeg.Adj a₁ a₂ := rfl
@[simp] theorem joinNegPred_inr_inr (s₁ s₂ : TadpoleShape) (b₁ b₂ : TadpoleVert s₂) :
    joinNegPred s₁ s₂ (.inr b₁) (.inr b₂) = (tadpoleTemplate s₂).reqNeg.Adj b₁ b₂ := rfl
@[simp] theorem joinNegPred_inl_inr (s₁ s₂ : TadpoleShape) (a : TadpoleVert s₁)
    (b : TadpoleVert s₂) : joinNegPred s₁ s₂ (.inl a) (.inr b) = False := rfl
@[simp] theorem joinNegPred_inr_inl (s₁ s₂ : TadpoleShape) (b : TadpoleVert s₂)
    (a : TadpoleVert s₁) : joinNegPred s₁ s₂ (.inr b) (.inl a) = False := rfl

/-- Join template of two tadpoles `s₁, s₂` with boolean `xxAdj` specifying whether `xx'` is an
edge (`true`) or non-edge (`false`). -/
def joinTemplate (s₁ s₂ : TadpoleShape) (xxAdj : Bool) : Template (JoinVert s₁ s₂) where
  toSimpleGraph :=
    { Adj := joinAdjPred s₁ s₂ xxAdj
      symm := ⟨fun u v h ↦ by
        rcases u with a | b <;> rcases v with a' | b' <;>
          first | exact h.symm | exact h⟩
      loopless := ⟨fun u h ↦ by
        rcases u with a | b
        · exact (tadpoleTemplate s₁).toSimpleGraph.loopless.irrefl a h
        · exact (tadpoleTemplate s₂).toSimpleGraph.loopless.irrefl b h⟩ }
  reqPos :=
    { Adj := joinPosPred s₁ s₂ xxAdj
      symm := ⟨fun u v h ↦ by rcases u with a | b <;> rcases v with a' | b' <;> exact h⟩
      loopless := ⟨fun u h ↦ by rcases u with a | b <;> exact h⟩ }
  reqNeg :=
    { Adj := joinNegPred s₁ s₂
      symm := ⟨fun u v h ↦ by
        rcases u with a | b <;> rcases v with a' | b' <;>
          first | exact h.symm | exact h⟩
      loopless := ⟨fun u h ↦ by
        rcases u with a | b
        · exact (tadpoleTemplate s₁).reqNeg.loopless.irrefl a h
        · exact (tadpoleTemplate s₂).reqNeg.loopless.irrefl b h⟩ }
  reqPos_le := fun u v h ↦ by
    rcases u with a | b <;> rcases v with a' | b'
    · exact h.elim
    · exact h.1
    · exact h.1
    · exact h.elim
  reqNeg_le := fun u v h ↦ by
    rcases u with a | b <;> rcases v with a' | b'
    · exact (tadpoleTemplate s₁).reqNeg_le h
    · exact h.elim
    · exact h.elim
    · exact (tadpoleTemplate s₂).reqNeg_le h
  disjoint_pos_neg := by
    rw [SimpleGraph.disjoint_left]
    intro u v hp hn; rcases u with a | b <;> rcases v with a' | b'
    · exact hp
    · exact hn
    · exact hn
    · exact hp

@[simp] theorem joinTemplate_adj (s₁ s₂ : TadpoleShape) (xxAdj : Bool) (u v : JoinVert s₁ s₂) :
    (joinTemplate s₁ s₂ xxAdj).toSimpleGraph.Adj u v ↔ joinAdjPred s₁ s₂ xxAdj u v := Iff.rfl
@[simp] theorem joinTemplate_reqPos (s₁ s₂ : TadpoleShape) (xxAdj : Bool) (u v : JoinVert s₁ s₂) :
    (joinTemplate s₁ s₂ xxAdj).reqPos.Adj u v ↔ joinPosPred s₁ s₂ xxAdj u v := Iff.rfl
@[simp] theorem joinTemplate_reqNeg (s₁ s₂ : TadpoleShape) (xxAdj : Bool) (u v : JoinVert s₁ s₂) :
    (joinTemplate s₁ s₂ xxAdj).reqNeg.Adj u v ↔ joinNegPred s₁ s₂ u v := Iff.rfl

theorem joinPart_valid (s₁ s₂ : TadpoleShape) (xxAdj : Bool) {u v : JoinVert s₁ s₂}
    (h : (joinTemplate s₁ s₂ xxAdj).toSimpleGraph.Adj u v) :
    joinPart s₁ s₂ xxAdj u ≠ joinPart s₁ s₂ xxAdj v := by
  rcases u with a | b <;> rcases v with a' | b'
  · exact tadpolePart_valid s₁ h
  · rcases h with ⟨rfl, hb'⟩ | ⟨_, hne⟩
    · rw [hb']; change tadpolePart s₁ (tadpoleEnd s₁) ≠ 1
      rw [tadpolePart_end]; exact Fin.zero_ne_one
    · exact hne
  · rcases h with ⟨rfl, hb⟩ | ⟨_, hne⟩
    · rw [hb]; change 1 ≠ tadpolePart s₁ (tadpoleEnd s₁)
      rw [tadpolePart_end]; exact Fin.zero_ne_one.symm
    · exact hne.symm
  · have hv := tadpolePart_valid s₂ h
    cases xxAdj
    · exact hv
    · intro heq; simp only [joinPart, ↓reduceIte] at heq
      apply hv; apply Fin.ext
      have h1 := (tadpolePart s₂ b).isLt; have h2 := (tadpolePart s₂ b').isLt
      have hval := congrArg Fin.val heq
      rw [Fin.coe_sub_iff_le.mpr (by omega), Fin.coe_sub_iff_le.mpr (by omega)] at hval
      omega

/-- `G` is **ℱ-free** if it avoids every forbidden signed-bigraph template in
`ℱ = F₁ ∪ … ∪ F₆ ∪ 𝒞 ∪ D ∪ 𝒮 ∪ 𝒥`. -/
def IsCalFFree {V : Type*} (G : SignedSimpleGraph V) : Prop :=
  ¬ G.ContainsTemplate F1 ∧
  ¬ G.ContainsTemplate F2 ∧
  ¬ G.ContainsTemplate F3 ∧
  ¬ G.ContainsTemplate F4 ∧
  ¬ G.ContainsTemplate F5 ∧
  ¬ G.ContainsTemplate F6 ∧
  (∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k)) ∧
  ¬ G.ContainsTemplate D ∧
  (∀ s₁ s₂ : TadpoleShape, ¬ G.ContainsTemplate (sumTemplate s₁ s₂)) ∧
  (∀ (s₁ s₂ : TadpoleShape) (xxAdj : Bool), ¬ G.ContainsTemplate (joinTemplate s₁ s₂ xxAdj))

theorem isCalFFree_def {V : Type*} (G : SignedSimpleGraph V) : IsCalFFree G = (
    ¬ G.ContainsTemplate F1 ∧ ¬ G.ContainsTemplate F2 ∧ ¬ G.ContainsTemplate F3 ∧
    ¬ G.ContainsTemplate F4 ∧ ¬ G.ContainsTemplate F5 ∧ ¬ G.ContainsTemplate F6 ∧
    (∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k)) ∧ ¬ G.ContainsTemplate D ∧
    (∀ s₁ s₂ : TadpoleShape, ¬ G.ContainsTemplate (sumTemplate s₁ s₂)) ∧
    (∀ (s₁ s₂ : TadpoleShape) (xxAdj : Bool), ¬ G.ContainsTemplate (joinTemplate s₁ s₂ xxAdj))) :=
  rfl

theorem isCalFFree_iff {V : Type*} {G : SignedSimpleGraph V} : IsCalFFree G ↔
    ¬ G.ContainsTemplate F1 ∧ ¬ G.ContainsTemplate F2 ∧ ¬ G.ContainsTemplate F3 ∧
    ¬ G.ContainsTemplate F4 ∧ ¬ G.ContainsTemplate F5 ∧ ¬ G.ContainsTemplate F6 ∧
    (∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k)) ∧ ¬ G.ContainsTemplate D ∧
    (∀ s₁ s₂ : TadpoleShape, ¬ G.ContainsTemplate (sumTemplate s₁ s₂)) ∧
    (∀ (s₁ s₂ : TadpoleShape) (xxAdj : Bool), ¬ G.ContainsTemplate (joinTemplate s₁ s₂ xxAdj)) :=
  Iff.rfl

theorem IsCalFFree.of_embedding {V W : Type*} {H : SignedSimpleGraph W} {G : SignedSimpleGraph V}
    (hG : IsCalFFree G) (f : H ↪sg G) : IsCalFFree H :=
  ⟨fun h ↦ hG.1 (h.of_embedding f), fun h ↦ hG.2.1 (h.of_embedding f),
   fun h ↦ hG.2.2.1 (h.of_embedding f), fun h ↦ hG.2.2.2.1 (h.of_embedding f),
   fun h ↦ hG.2.2.2.2.1 (h.of_embedding f), fun h ↦ hG.2.2.2.2.2.1 (h.of_embedding f),
   fun k hk h ↦ hG.2.2.2.2.2.2.1 k hk (h.of_embedding f),
   fun h ↦ hG.2.2.2.2.2.2.2.1 (h.of_embedding f),
   fun s₁ s₂ h ↦ hG.2.2.2.2.2.2.2.2.1 s₁ s₂ (h.of_embedding f),
   fun s₁ s₂ xxAdj h ↦ hG.2.2.2.2.2.2.2.2.2 s₁ s₂ xxAdj (h.of_embedding f)⟩

theorem IsCalFFree.induce {V : Type*} {G : SignedSimpleGraph V} (hG : IsCalFFree G) (S : Set V) :
    IsCalFFree (G.induce S) := hG.of_embedding (Embedding.induce G S)

end TadpolesSumsJoins

end Papers.arxiv_2512_14886
