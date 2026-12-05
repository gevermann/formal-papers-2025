module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Detherage, "Curvature of basis
   exchange walks", arXiv:2509.18510, https://arxiv.org/abs/2509.18510. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18510.DownStepCoupling

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# $K_4$ Graphic-Matroid Down-Step Coupling Example (Figure 1)

This module formalizes Section 3.1 Example and Figure 1 of Isabel Detherage, *"Curvature of basis
exchange walks"* (`arXiv:2509.18510`) under standard Lean axioms: spanning trees `k4TreeS`,
`k4TreeT` and adjacent bases `k4BasisS`, `k4BasisT` of $K_4$, exact up-neighborhoods and
`exchangeJ` membership (`k4Top ∉ exchangeJ`, `k4Left ∈ exchangeJ`), exact `pairCouplingJ`
values at `k4Left` (`1/12` and all three `1/36` residual pairs), and every Figure 1
`downStepWeight` entry (`1/9`, `1/12`, `1/36`, and `7/36` at `(S, T)`).

## Source correspondence

In `arXiv:2509.18510`, Section 3.1 Example & Figure 1 (`curvature_of_basis_exchange_walks.tex`,
lines 118–215; `preamble.tex`, lines 54–66): `k4TreeS`, `k4TreeT`, `k4BasisS`, `k4BasisT`,
`k4Basis_adj`, `k4_upNeighbors_*`, `k4Top_notMem_exchangeJ`, `k4Left_mem_exchangeJ_and_ncards`,
`k4_pairCouplingJ_values`, and `k4_downStepWeight_figure1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_18510

open Set

/-! ### 1. Spanning Trees and Adjacent Bases of $K_4$ -/

section K4Figure1

/-- Left edge `AD` of the square in Figure 1 on `Fin 4` (`0=A, 1=B, 2=C, 3=D`). -/
def k4Left : Sym2 (Fin 4) := s(0, 3)
/-- Definitional formula for `k4Left`. -/
theorem k4Left_def : k4Left = (s(0, 3) : Sym2 (Fin 4)) := by rfl
/-- Top edge `DC` of the square in Figure 1. -/
def k4Top : Sym2 (Fin 4) := s(3, 2)
/-- Definitional formula for `k4Top`. -/
theorem k4Top_def : k4Top = (s(3, 2) : Sym2 (Fin 4)) := by rfl
/-- Bottom edge `s = AB` of the square in Figure 1. -/
def k4Bottom : Sym2 (Fin 4) := s(0, 1)
/-- Definitional formula for `k4Bottom`. -/
theorem k4Bottom_def : k4Bottom = (s(0, 1) : Sym2 (Fin 4)) := by rfl
/-- Right edge `BC` of the square in Figure 1. -/
def k4Right : Sym2 (Fin 4) := s(1, 2)
/-- Definitional formula for `k4Right`. -/
theorem k4Right_def : k4Right = (s(1, 2) : Sym2 (Fin 4)) := by rfl
/-- Diagonal edge `AC` of the square in Figure 1. -/
def k4Diag1 : Sym2 (Fin 4) := s(0, 2)
/-- Definitional formula for `k4Diag1`. -/
theorem k4Diag1_def : k4Diag1 = (s(0, 2) : Sym2 (Fin 4)) := by rfl
/-- Diagonal edge `t = BD` of the square in Figure 1. -/
def k4Diag2 : Sym2 (Fin 4) := s(1, 3)
/-- Definitional formula for `k4Diag2`. -/
theorem k4Diag2_def : k4Diag2 = (s(1, 3) : Sym2 (Fin 4)) := by rfl

/-- First spanning tree `S = {left, top, bottom}` of `K_4` in Figure 1. -/
def k4TreeS : Finset (Sym2 (Fin 4)) := {k4Left, k4Top, k4Bottom}
/-- Definitional formula for `k4TreeS`. -/
theorem k4TreeS_def : k4TreeS = ({k4Left, k4Top, k4Bottom} : Finset (Sym2 (Fin 4))) := by rfl
/-- Membership characterization for `k4TreeS`. -/
@[simp] theorem mem_k4TreeS_iff {e : Sym2 (Fin 4)} :
    e ∈ k4TreeS ↔ e = k4Left ∨ e = k4Top ∨ e = k4Bottom := by simp [k4TreeS_def]

/-- Second spanning tree `T = {left, top, diag2}` of `K_4` in Figure 1. -/
def k4TreeT : Finset (Sym2 (Fin 4)) := {k4Left, k4Top, k4Diag2}
/-- Definitional formula for `k4TreeT`. -/
theorem k4TreeT_def : k4TreeT = ({k4Left, k4Top, k4Diag2} : Finset (Sym2 (Fin 4))) := by rfl
/-- Membership characterization for `k4TreeT`. -/
@[simp] theorem mem_k4TreeT_iff {e : Sym2 (Fin 4)} :
    e ∈ k4TreeT ↔ e = k4Left ∨ e = k4Top ∨ e = k4Diag2 := by simp [k4TreeT_def]

private abbrev k4M : Matroid (Sym2 (Fin 4)) := (⊤ : SimpleGraph (Fin 4)).graphicMatroid

private lemma k4_isSpanningTree_of_connected {E : Finset (Sym2 (Fin 4))}
    (hcard : E.card = 3) (hloopless : ∀ e ∈ E, ¬ e.IsDiag)
    (hconn : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))).Connected) :
    (⊤ : SimpleGraph (Fin 4)).IsSpanningTree (E : Set (Sym2 (Fin 4))) := by
  have hsub : (E : Set (Sym2 (Fin 4))) ⊆ (⊤ : SimpleGraph (Fin 4)).edgeSet := fun e he ↦ by
    induction e using Sym2.inductionOn with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact mt Sym2.mk_isDiag_iff.mp (hloopless s(u, v) (Finset.mem_coe.mp he))
  refine SimpleGraph.isSpanningTree_iff.mpr ⟨hsub,
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩⟩
  rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he ↦
      hloopless e (Finset.mem_coe.mp he)), Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private def k4ReachStep (E : Finset (Sym2 (Fin 4))) (S : Finset (Fin 4)) : Finset (Fin 4) :=
  S ∪ Finset.univ.filter fun v ↦ ∃ u ∈ S, s(u, v) ∈ E ∧ u ≠ v

private def k4ReachSet (E : Finset (Sym2 (Fin 4))) : Finset (Fin 4) := (k4ReachStep E)^[3] {0}

private lemma k4_reachable_of_mem_reachIter {E : Finset (Sym2 (Fin 4))} :
    ∀ (n : ℕ) {w : Fin 4}, w ∈ (k4ReachStep E)^[n] {0} →
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))).Reachable 0 w
  | 0, w, hw => by simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hw; rw [hw]
  | n + 1, w, hw => by
    rw [Function.iterate_succ_apply', k4ReachStep, Finset.mem_union, Finset.mem_filter] at hw
    rcases hw with hw | ⟨_, u, hu, hmem, hne⟩
    · exact k4_reachable_of_mem_reachIter n hw
    · exact (k4_reachable_of_mem_reachIter n hu).trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr hmem, hne⟩))

private lemma k4_connected_of_reach {E : Finset (Sym2 (Fin 4))}
    (hreach : k4ReachSet E = Finset.univ) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))).Connected :=
  have hmem : ∀ w : Fin 4, w ∈ (k4ReachStep E)^[3] {0} := fun w ↦ by
    rw [← k4ReachSet, hreach]; exact Finset.mem_univ w
  ⟨fun u v ↦ (k4_reachable_of_mem_reachIter 3 (hmem u)).symm.trans
    (k4_reachable_of_mem_reachIter 3 (hmem v))⟩

/-- `k4TreeS` is a spanning tree of `⊤ : SimpleGraph (Fin 4)`. -/
theorem k4TreeS_isSpanningTree :
    (⊤ : SimpleGraph (Fin 4)).IsSpanningTree (k4TreeS : Set (Sym2 (Fin 4))) :=
  k4_isSpanningTree_of_connected (by decide) (by decide) (k4_connected_of_reach (by decide))

/-- `k4TreeT` is a spanning tree of `⊤ : SimpleGraph (Fin 4)`. -/
theorem k4TreeT_isSpanningTree :
    (⊤ : SimpleGraph (Fin 4)).IsSpanningTree (k4TreeT : Set (Sym2 (Fin 4))) :=
  k4_isSpanningTree_of_connected (by decide) (by decide) (k4_connected_of_reach (by decide))

/-- `k4TreeS` is a base of `(⊤ : SimpleGraph (Fin 4)).graphicMatroid`. -/
theorem k4TreeS_isBase :
    (⊤ : SimpleGraph (Fin 4)).graphicMatroid.IsBase (k4TreeS : Set (Sym2 (Fin 4))) :=
  SimpleGraph.connected_top.graphicMatroid_isBase_iff_isSpanningTree.mpr k4TreeS_isSpanningTree

/-- `k4TreeT` is a base of `(⊤ : SimpleGraph (Fin 4)).graphicMatroid`. -/
theorem k4TreeT_isBase :
    (⊤ : SimpleGraph (Fin 4)).graphicMatroid.IsBase (k4TreeT : Set (Sym2 (Fin 4))) :=
  SimpleGraph.connected_top.graphicMatroid_isBase_iff_isSpanningTree.mpr k4TreeT_isSpanningTree

/-- The rank of `(⊤ : SimpleGraph (Fin 4)).graphicMatroid` is `3`. -/
theorem k4GraphicMatroid_rank :
    (⊤ : SimpleGraph (Fin 4)).graphicMatroid.rank = 3 := by
  rw [← k4TreeS_isBase.ncard_eq_rank, Set.ncard_coe_finset, k4TreeS_def, k4Left_def,
    k4Top_def, k4Bottom_def]; decide

/-- Canonical `BasisSet` element `k4BasisS` (`S` in Figure 1). -/
noncomputable def k4BasisS : (⊤ : SimpleGraph (Fin 4)).graphicMatroid.BasisSet :=
  Matroid.BasisSet.mk (k4TreeS : Set (Sym2 (Fin 4))) k4TreeS_isBase
/-- Definitional formula for `k4BasisS`. -/
theorem k4BasisS_def :
    k4BasisS = Matroid.BasisSet.mk (k4TreeS : Set (Sym2 (Fin 4))) k4TreeS_isBase := by rfl
/-- Underlying set of `k4BasisS`. -/
@[simp] theorem val_k4BasisS : k4BasisS.val = (k4TreeS : Set (Sym2 (Fin 4))) := by
  rw [k4BasisS_def, Matroid.BasisSet.val_mk]
/-- `toFinset` view of `k4BasisS` recovers `k4TreeS`. -/
@[simp] theorem toFinset_k4BasisS : k4BasisS.toFinset = k4TreeS := by ext e; simp

/-- Canonical `BasisSet` element `k4BasisT` (`T` in Figure 1). -/
noncomputable def k4BasisT : (⊤ : SimpleGraph (Fin 4)).graphicMatroid.BasisSet :=
  Matroid.BasisSet.mk (k4TreeT : Set (Sym2 (Fin 4))) k4TreeT_isBase
/-- Definitional formula for `k4BasisT`. -/
theorem k4BasisT_def :
    k4BasisT = Matroid.BasisSet.mk (k4TreeT : Set (Sym2 (Fin 4))) k4TreeT_isBase := by rfl
/-- Underlying set of `k4BasisT`. -/
@[simp] theorem val_k4BasisT : k4BasisT.val = (k4TreeT : Set (Sym2 (Fin 4))) := by
  rw [k4BasisT_def, Matroid.BasisSet.val_mk]
/-- `toFinset` view of `k4BasisT` recovers `k4TreeT`. -/
@[simp] theorem toFinset_k4BasisT : k4BasisT.toFinset = k4TreeT := by ext e; simp

/-- `k4BasisS \ k4BasisT = {k4Bottom}`. -/
theorem k4Basis_sdiff_left : k4BasisS.val \ k4BasisT.val = {k4Bottom} := by
  rw [val_k4BasisS, val_k4BasisT, ← Finset.coe_sdiff,
    (by decide : k4TreeS \ k4TreeT = {k4Bottom}), Finset.coe_singleton]

/-- `k4BasisT \ k4BasisS = {k4Diag2}`. -/
theorem k4Basis_sdiff_right : k4BasisT.val \ k4BasisS.val = {k4Diag2} := by
  rw [val_k4BasisT, val_k4BasisS, ← Finset.coe_sdiff,
    (by decide : k4TreeT \ k4TreeS = {k4Diag2}), Finset.coe_singleton]

/-- `k4BasisS` and `k4BasisT` are adjacent in `basisExchangeGraph`. -/
theorem k4Basis_adj :
    (Matroid.BasisSet.basisExchangeGraph
      (⊤ : SimpleGraph (Fin 4)).graphicMatroid).Adj k4BasisS k4BasisT := by
  rw [Matroid.BasisSet.basisExchangeGraph_adj_iff, k4Basis_sdiff_left, Set.encard_singleton]

/-! ### 2. Up-Step Neighborhoods and `exchangeJ` Classification -/

private lemma k4_isBase_insert_iff {E : Finset (Sym2 (Fin 4))} {u x : Sym2 (Fin 4)}
    (hu : u ∈ E) (hcard : E.card = 3) :
    k4M.IsBase (insert x ((E : Set (Sym2 (Fin 4))) \ {u})) ↔
      x ∉ E.erase u ∧ (∀ e ∈ insert x (E.erase u), ¬ e.IsDiag) ∧
      (SimpleGraph.fromEdgeSet
        ((insert x (E.erase u) : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4)))).Connected := by
  rw [← Finset.coe_erase, ← Finset.coe_insert,
    SimpleGraph.connected_top.graphicMatroid_isBase_iff_isSpanningTree]
  constructor
  · intro hst
    obtain ⟨hsub, htree⟩ := SimpleGraph.isSpanningTree_iff.mp hst
    have hloopless : ∀ e ∈ insert x (E.erase u), ¬ e.IsDiag := fun e he hd ↦ by
      have hed := hsub (Finset.mem_coe.mpr he)
      induction e using Sym2.inductionOn with | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hed
        exact hed (Sym2.mk_isDiag_iff.mp hd)
    have hcard_tree := htree.card_edgeFinset
    have hF : (SimpleGraph.fromEdgeSet
        ((insert x (E.erase u) : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4)))).edgeFinset =
        insert x (E.erase u) := by
      ext e; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
        sdiff_eq_left.mpr (Set.disjoint_left.mpr fun _ he ↦ hloopless _ (Finset.mem_coe.mp he)),
        Finset.mem_coe]
    rw [hF, Fintype.card_fin] at hcard_tree
    refine ⟨fun hx ↦ ?_, hloopless, htree.connected⟩
    rw [Finset.insert_eq_of_mem hx, Finset.card_erase_of_mem hu, hcard] at hcard_tree; omega
  · rintro ⟨hx_not, hloopless, hconn⟩
    exact k4_isSpanningTree_of_connected
      (by rw [Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hu, hcard])
      hloopless hconn

private lemma k4_not_connected_of_isolated {E : Finset (Sym2 (Fin 4))} (v : Fin 4)
    (hiso : ∀ e ∈ E, v ∉ e) :
    ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 4)))).Connected := fun hconn ↦ by
  obtain ⟨w, hw⟩ : ∃ w : Fin 4, w ≠ v := ⟨if v = 0 then 1 else 0, by fin_cases v <;> decide⟩
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact hw rfl
  | cons h _ =>
    exact hiso s(v, _) (Finset.mem_coe.mp ((SimpleGraph.fromEdgeSet_adj _).mp h).1)
      (Sym2.mem_mk_left v _)

private lemma k4_up_pos {E R : Finset (Sym2 (Fin 4))} {u x : Sym2 (Fin 4)}
    (h : u ∈ E ∧ E.card = 3 ∧ x ∉ E.erase u ∧ (∀ e ∈ insert x (E.erase u), ¬ e.IsDiag) ∧
      k4ReachSet (insert x (E.erase u)) = Finset.univ ∧ x ∈ R) :
    x ∈ k4M.upNeighbors (E : Set (Sym2 (Fin 4))) u ↔ x ∈ R := by
  rw [Matroid.mem_upNeighbors_iff, k4_isBase_insert_iff h.1 h.2.1]
  exact iff_of_true ⟨h.2.2.1, h.2.2.2.1, k4_connected_of_reach h.2.2.2.2.1⟩ h.2.2.2.2.2

private lemma k4_up_erase {E R : Finset (Sym2 (Fin 4))} {u x : Sym2 (Fin 4)}
    (h : u ∈ E ∧ E.card = 3 ∧ x ∈ E.erase u ∧ x ∉ R) :
    x ∈ k4M.upNeighbors (E : Set (Sym2 (Fin 4))) u ↔ x ∈ R := by
  rw [Matroid.mem_upNeighbors_iff, k4_isBase_insert_iff h.1 h.2.1]
  exact iff_of_false (fun hx ↦ hx.1 h.2.2.1) h.2.2.2

private lemma k4_up_iso {E R : Finset (Sym2 (Fin 4))} {u x : Sym2 (Fin 4)} (v : Fin 4)
    (h : u ∈ E ∧ E.card = 3 ∧ (∀ e ∈ insert x (E.erase u), v ∉ e) ∧ x ∉ R) :
    x ∈ k4M.upNeighbors (E : Set (Sym2 (Fin 4))) u ↔ x ∈ R := by
  rw [Matroid.mem_upNeighbors_iff, k4_isBase_insert_iff h.1 h.2.1]
  exact iff_of_false (fun hx ↦ k4_not_connected_of_isolated v h.2.2.1 hx.2.2) h.2.2.2

private lemma k4_upNeighbors_eq_of_cases {E R : Finset (Sym2 (Fin 4))} {u : Sym2 (Fin 4)}
    (hu : u ∈ E) (hcard : E.card = 3) (hR_noDiag : ∀ e ∈ R, ¬ e.IsDiag)
    (hL : k4Left ∈ k4M.upNeighbors (E : Set (Sym2 (Fin 4))) u ↔ k4Left ∈ R)
    (hT : k4Top ∈ k4M.upNeighbors (E : Set (Sym2 (Fin 4))) u ↔ k4Top ∈ R)
    (hB : k4Bottom ∈ k4M.upNeighbors (E : Set (Sym2 (Fin 4))) u ↔ k4Bottom ∈ R)
    (hR : k4Right ∈ k4M.upNeighbors (E : Set (Sym2 (Fin 4))) u ↔ k4Right ∈ R)
    (hD1 : k4Diag1 ∈ k4M.upNeighbors (E : Set (Sym2 (Fin 4))) u ↔ k4Diag1 ∈ R)
    (hD2 : k4Diag2 ∈ k4M.upNeighbors (E : Set (Sym2 (Fin 4))) u ↔ k4Diag2 ∈ R) :
    k4M.upNeighbors (E : Set (Sym2 (Fin 4))) u = (R : Set (Sym2 (Fin 4))) := by
  ext e; rcases Sym2.mk_surjective e with ⟨⟨a, b⟩, rfl⟩; dsimp only [Function.uncurry]
  have heq : s(a, b) = k4Left ∨ s(a, b) = k4Top ∨ s(a, b) = k4Bottom ∨
      s(a, b) = k4Right ∨ s(a, b) = k4Diag1 ∨ s(a, b) = k4Diag2 ∨ s(a, b).IsDiag := by
    fin_cases a <;> fin_cases b <;> simp [k4Left_def, k4Top_def, k4Bottom_def, k4Right_def,
      k4Diag1_def, k4Diag2_def, Sym2.eq_swap]
  rcases heq with h | h | h | h | h | h | hd <;> first
    | (rw [h, Finset.mem_coe]; first | exact hL | exact hT | exact hB | exact hR | exact hD1 |
        exact hD2)
    | exact ⟨fun he ↦ ((k4_isBase_insert_iff hu hcard).mp
          ((Matroid.mem_upNeighbors_iff _ _ _ _).mp he)).2.1 s(a, b)
            (Finset.mem_insert_self _ _) hd |>.elim,
        fun he ↦ (hR_noDiag _ (Finset.mem_coe.mp he) hd).elim⟩

/-- `N(S - s) = {bottom, right, diag2}` (Figure 1, first group). -/
theorem k4_upNeighbors_S_bottom :
    (⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisS.val k4Bottom =
      {k4Bottom, k4Right, k4Diag2} := by
  rw [val_k4BasisS, ← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert]
  exact k4_upNeighbors_eq_of_cases (by decide) (by decide) (by decide)
    (k4_up_erase (by decide)) (k4_up_erase (by decide)) (k4_up_pos (by decide))
    (k4_up_pos (by decide)) (k4_up_iso 1 (by decide)) (k4_up_pos (by decide))

/-- Up-neighborhood cardinality `|N(S - s)| = 3` (Figure 1). -/
theorem k4_ncard_upNeighbors_S_bottom :
    ((⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisS.val k4Bottom).ncard = 3 := by
  rw [k4_upNeighbors_S_bottom, ← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert,
    Set.ncard_coe_finset]; decide

/-- `N(S - top) = {top, right, diag1}` omits `t = diag2` (Case 1 in Figure 1). -/
theorem k4_upNeighbors_S_top :
    (⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisS.val k4Top =
      {k4Top, k4Right, k4Diag1} := by
  rw [val_k4BasisS, ← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert]
  exact k4_upNeighbors_eq_of_cases (by decide) (by decide) (by decide)
    (k4_up_erase (by decide)) (k4_up_pos (by decide)) (k4_up_erase (by decide))
    (k4_up_pos (by decide)) (k4_up_pos (by decide)) (k4_up_iso 2 (by decide))

/-- `k4Top ∉ exchangeJ M k4BasisS k4BasisT` (Case 1 in Figure 1). -/
theorem k4Top_notMem_exchangeJ :
    k4Top ∉ exchangeJ (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT := by
  rw [mem_exchangeJ_of_sdiff k4Basis_sdiff_right, k4_upNeighbors_S_top]
  intro h; rcases h.2 with h | h | h <;> revert h <;> decide

/-- `N(T - top) = N(S - top)` by Case-1 invariance, and both have cardinality `3`. -/
theorem k4_upNeighbors_T_top_eq_and_ncard :
    (⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisT.val k4Top =
      (⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisS.val k4Top ∧
    ((⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisS.val k4Top).ncard = 3 ∧
    ((⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisT.val k4Top).ncard = 3 := by
  have hu : k4Top ∈ k4BasisS.val ∩ k4BasisT.val := by
    rw [val_k4BasisS, val_k4BasisT]; exact ⟨by decide, by decide⟩
  have heq := (upNeighbors_eq_of_notMem k4Basis_sdiff_left k4Basis_sdiff_right hu fun h ↦
    k4Top_notMem_exchangeJ ((mem_exchangeJ_of_sdiff k4Basis_sdiff_right).mpr ⟨hu, h⟩)).symm
  have hc : (k4M.upNeighbors k4BasisS.val k4Top).ncard = 3 := by
    rw [k4_upNeighbors_S_top, ← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert,
      Set.ncard_coe_finset]; decide
  exact ⟨heq, hc, heq ▸ hc⟩

/-- `N(S - left) = {left, right, diag1, diag2}` (Case 2 in Figure 1). -/
theorem k4_upNeighbors_S_left :
    (⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisS.val k4Left =
      {k4Left, k4Right, k4Diag1, k4Diag2} := by
  rw [val_k4BasisS, ← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert,
    ← Finset.coe_insert]
  exact k4_upNeighbors_eq_of_cases (by decide) (by decide) (by decide)
    (k4_up_pos (by decide)) (k4_up_erase (by decide)) (k4_up_erase (by decide))
    (k4_up_pos (by decide)) (k4_up_pos (by decide)) (k4_up_pos (by decide))

/-- `N(T - left) = {left, bottom, diag1}` (Case 2 in Figure 1). -/
theorem k4_upNeighbors_T_left :
    (⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisT.val k4Left =
      {k4Left, k4Bottom, k4Diag1} := by
  rw [val_k4BasisT, ← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert]
  exact k4_upNeighbors_eq_of_cases (by decide) (by decide) (by decide)
    (k4_up_pos (by decide)) (k4_up_erase (by decide)) (k4_up_pos (by decide))
    (k4_up_iso 0 (by decide)) (k4_up_pos (by decide)) (k4_up_erase (by decide))

/-- `k4Left ∈ exchangeJ M k4BasisS k4BasisT`, with `|N(S - left)| = 4` and `|N(T - left)| = 3`. -/
theorem k4Left_mem_exchangeJ_and_ncards :
    k4Left ∈ exchangeJ (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT ∧
    ((⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisS.val k4Left).ncard = 4 ∧
    ((⊤ : SimpleGraph (Fin 4)).graphicMatroid.upNeighbors k4BasisT.val k4Left).ncard = 3 := by
  refine ⟨by rw [mem_exchangeJ_of_sdiff k4Basis_sdiff_right, k4_upNeighbors_S_left]; exact
      ⟨by rw [val_k4BasisS, val_k4BasisT]; exact ⟨by decide, by decide⟩, by simp⟩,
    by rw [k4_upNeighbors_S_left, ← Finset.coe_singleton, ← Finset.coe_insert,
        ← Finset.coe_insert, ← Finset.coe_insert, Set.ncard_coe_finset]; decide,
    by rw [k4_upNeighbors_T_left, ← Finset.coe_singleton, ← Finset.coe_insert,
        ← Finset.coe_insert, Set.ncard_coe_finset]; decide⟩

/-! ### 3. Exact Figure 1 Coupling Weights -/

/-- In Figure 1 (`K_4`), `pairCouplingJ` at `u = k4Left` assigns `1/12` to `(diag2, bottom)`
and identical intersection pairs `(left, left)` and `(diag1, diag1)`, and `1/36` to each of the
three residual pairs `(right, bottom)`, `(right, left)`, and `(right, diag1)`. -/
theorem k4_pairCouplingJ_values :
    pairCouplingJ (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4Bottom k4Diag2 k4Left k4Diag2 k4Bottom = 1 / 12 ∧
    pairCouplingJ (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4Bottom k4Diag2 k4Left k4Left k4Left = 1 / 12 ∧
    pairCouplingJ (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4Bottom k4Diag2 k4Left k4Diag1 k4Diag1 = 1 / 12 ∧
    pairCouplingJ (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4Bottom k4Diag2 k4Left k4Right k4Bottom = 1 / 36 ∧
    pairCouplingJ (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4Bottom k4Diag2 k4Left k4Right k4Left = 1 / 36 ∧
    pairCouplingJ (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4Bottom k4Diag2 k4Left k4Right k4Diag1 = 1 / 36 := by
  have hinter : k4M.upNeighbors k4BasisS.val k4Left ∩ k4M.upNeighbors k4BasisT.val k4Left =
      {k4Left, k4Diag1} := by
    rw [k4_upNeighbors_S_left, k4_upNeighbors_T_left]
    simpa only [Finset.coe_inter, Finset.coe_insert, Finset.coe_singleton] using
      congrArg (fun s : Finset (Sym2 (Fin 4)) ↦ (s : Set (Sym2 (Fin 4))))
        (by decide : (({k4Left, k4Right, k4Diag1, k4Diag2} : Finset (Sym2 (Fin 4))) ∩
          {k4Left, k4Bottom, k4Diag1}) = {k4Left, k4Diag1})
  have hIc : (k4M.upNeighbors k4BasisS.val k4Left ∩ k4M.upNeighbors k4BasisT.val k4Left).ncard =
      2 := by
    rw [hinter, ← Finset.coe_singleton, ← Finset.coe_insert, Set.ncard_coe_finset]; decide
  obtain ⟨_, ha, hb⟩ := k4Left_mem_exchangeJ_and_ncards
  have h12 : k4Diag2 ≠ k4Left ∧ k4Diag2 ≠ k4Diag1 ∧ k4Left ≠ k4Diag1 ∧ k4Right ≠ k4Diag2 ∧
      k4Right ≠ k4Left ∧ k4Right ≠ k4Diag1 ∧ k4Bottom ≠ k4Left ∧ k4Bottom ≠ k4Diag1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [pairCouplingJ_def]; dsimp only
    rw [ha, hb, k4GraphicMatroid_rank, hIc, hinter]; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff]
    norm_num [h12.1, h12.1.symm, h12.2.1, h12.2.1.symm, h12.2.2.2.1, h12.2.2.2.2.1,
      h12.2.2.2.2.2.1, h12.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.1.symm,
      h12.2.2.2.2.2.2.2, h12.2.2.2.2.2.2.2.symm]

private lemma k4_insert_sdiff_eq_self_iff {α : Type*} {B : Set α} {u x : α} (hu : u ∈ B) :
    insert x (B \ {u}) = B ↔ x = u :=
  ⟨fun h ↦ (h.symm ▸ hu).elim Eq.symm fun hd ↦ (hd.2 rfl).elim,
    fun h ↦ by subst h; ext y; by_cases hy : y = x <;> simp [hy, hu]⟩

private lemma k4_basis_insert_sdiff_inj {B : Matroid.BasisSet k4M} {u x v y : Sym2 (Fin 4)}
    (hu : u ∈ B.val) (hx : x ∈ k4M.upNeighbors B.val u)
    (heq : insert x (B.val \ {u}) = insert y (B.val \ {v})) :
    (u = v ∧ x = y) ∨ (insert x (B.val \ {u}) = B.val ∧ insert y (B.val \ {v}) = B.val) := by
  by_cases hxu : x = u
  · subst hxu; have hB1 := (k4_insert_sdiff_eq_self_iff hu).mpr rfl
    rw [hB1] at heq; exact Or.inr ⟨hB1, heq.symm⟩
  · have hx_not : x ∉ B.val := fun hxB ↦
      (Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff B.isBase hu) hx) ⟨hxB, hxu⟩
    have hxy : x = y := (heq ▸ Set.mem_insert x _ : x ∈ insert y (B.val \ {v})).elim id
      fun hd ↦ (hx_not hd.1).elim
    subst hxy
    have hu_not : u ∉ B.val \ {v} := fun hd ↦ (heq.symm ▸ Set.mem_insert_of_mem x hd).elim
      (fun hux ↦ hxu hux.symm) fun hs ↦ hs.2 rfl
    exact Or.inl ⟨by_contra fun hne ↦ hu_not ⟨hu, hne⟩, rfl⟩

private lemma k4_dw_single {S' T' : k4M.BasisSet} {u₀ x₀ v₀ y₀ : Sym2 (Fin 4)}
    (hu₀ : u₀ ∈ k4TreeS) (hv₀ : v₀ ∈ k4TreeT)
    (hx₀ : x₀ ∈ k4M.upNeighbors k4BasisS.val u₀) (hy₀ : y₀ ∈ k4M.upNeighbors k4BasisT.val v₀)
    (hmatch : insert x₀ (k4BasisS.val \ {u₀}) = S'.val ∧
      insert y₀ (k4BasisT.val \ {v₀}) = T'.val)
    (huniq : ∀ u ∈ k4BasisS.toFinset, ∀ x ∈ k4M.upNeighborsFinset k4BasisS.val u,
      ∀ v ∈ k4BasisT.toFinset, ∀ y ∈ k4M.upNeighborsFinset k4BasisT.val v,
      insert x (k4BasisS.val \ {u}) = S'.val → insert y (k4BasisT.val \ {v}) = T'.val →
      downStepPairWeight k4M k4BasisS k4BasisT k4Bottom k4Diag2 u x v y ≠ 0 →
      u = u₀ ∧ x = x₀ ∧ v = v₀ ∧ y = y₀) :
    downStepWeight k4M k4BasisS k4BasisT S' T' =
      downStepPairWeight k4M k4BasisS k4BasisT k4Bottom k4Diag2 u₀ x₀ v₀ y₀ := by
  rw [downStepWeight_eq_sum_of_sdiff k4Basis_sdiff_left k4Basis_sdiff_right]
  have hz : ∀ u ∈ k4BasisS.toFinset, ∀ x ∈ k4M.upNeighborsFinset k4BasisS.val u,
      ∀ v ∈ k4BasisT.toFinset, ∀ y ∈ k4M.upNeighborsFinset k4BasisT.val v,
      ¬ (u = u₀ ∧ x = x₀ ∧ v = v₀ ∧ y = y₀) →
      @ite ℝ (insert x (k4BasisS.val \ {u}) = S'.val ∧
          insert y (k4BasisT.val \ {v}) = T'.val) (Classical.propDecidable _)
        (downStepPairWeight k4M k4BasisS k4BasisT k4Bottom k4Diag2 u x v y) 0 = 0 :=
    fun u hu x hx v hv y hy hne ↦ by
      by_cases hp : insert x (k4BasisS.val \ {u}) = S'.val ∧
          insert y (k4BasisT.val \ {v}) = T'.val
      · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hp).elim]
        by_contra hnw; exact hne (huniq u hu x hx v hv y hy hp.1 hp.2 hnw)
      · exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hp h).elim
  have hx₀F := (k4M.mem_upNeighborsFinset _ _ _).mpr hx₀
  have hy₀F := (k4M.mem_upNeighborsFinset _ _ _).mpr hy₀
  have hu₀F : u₀ ∈ k4BasisS.toFinset := by rw [toFinset_k4BasisS]; exact hu₀
  have hv₀F : v₀ ∈ k4BasisT.toFinset := by rw [toFinset_k4BasisT]; exact hv₀
  rw [Finset.sum_eq_single u₀ (fun u hu h ↦ Finset.sum_eq_zero fun x hx ↦
        Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun y hy ↦
          hz u hu x hx v hv y hy fun h' ↦ h h'.1) fun h ↦ (h hu₀F).elim,
    Finset.sum_eq_single x₀ (fun x hx h ↦ Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero
        fun y hy ↦ hz u₀ hu₀F x hx v hv y hy fun h' ↦ h h'.2.1) fun h ↦ (h hx₀F).elim,
    Finset.sum_eq_single v₀ (fun v hv h ↦ Finset.sum_eq_zero fun y hy ↦
        hz u₀ hu₀F x₀ hx₀F v hv y hy fun h' ↦ h h'.2.2.1) fun h ↦ (h hv₀F).elim,
    Finset.sum_eq_single y₀ (fun y hy h ↦ hz u₀ hu₀F x₀ hx₀F v₀ hv₀F y hy fun h' ↦ h h'.2.2.2)
      fun h ↦ (h hy₀F).elim]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hmatch).elim

private lemma k4_dw_uniq {u₀ x₀ v₀ y₀ : Sym2 (Fin 4)}
    (hu₀ : u₀ ∈ k4TreeS) (hv₀ : v₀ ∈ k4TreeT)
    {hS' : k4M.IsBase (insert x₀ (k4BasisS.val \ {u₀}))}
    {hT' : k4M.IsBase (insert y₀ (k4BasisT.val \ {v₀}))}
    (hx₀_ne : x₀ ≠ u₀) (hy₀_cond : y₀ ≠ v₀ ∨ (v₀ = u₀ ∧ y₀ = u₀ ∧ u₀ ≠ k4Bottom)) :
    downStepWeight k4M k4BasisS k4BasisT
      (Matroid.BasisSet.mk (insert x₀ (k4BasisS.val \ {u₀})) hS')
      (Matroid.BasisSet.mk (insert y₀ (k4BasisT.val \ {v₀})) hT') =
      downStepPairWeight k4M k4BasisS k4BasisT k4Bottom k4Diag2 u₀ x₀ v₀ y₀ := by
  refine k4_dw_single hu₀ hv₀ ((Matroid.mem_upNeighbors_iff _ _ _ _).mpr hS')
    ((Matroid.mem_upNeighbors_iff _ _ _ _).mpr hT')
    ⟨(Matroid.BasisSet.val_mk _ _).symm, (Matroid.BasisSet.val_mk _ _).symm⟩
    fun u hu x hx v hv y hy hL hR hnw ↦ ?_
  rw [Matroid.BasisSet.val_mk] at hL hR
  have hv₀T : v₀ ∈ k4BasisT.val := by rw [val_k4BasisT]; exact hv₀
  rcases k4_basis_insert_sdiff_inj (k4BasisS.mem_toFinset.mp hu)
    ((k4M.mem_upNeighborsFinset _ _ _).mp hx) hL with ⟨rfl, rfl⟩ | ⟨_, hB⟩
  · rcases hy₀_cond with hy₀_ne | ⟨hv₀_eq, hy₀_eq, hu_ne⟩
    · rcases k4_basis_insert_sdiff_inj (k4BasisT.mem_toFinset.mp hv)
        ((k4M.mem_upNeighborsFinset _ _ _).mp hy) hR with ⟨rfl, rfl⟩ | ⟨_, hB'⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact (hy₀_ne ((k4_insert_sdiff_eq_self_iff hv₀T).mp hB')).elim
    · have hv_eq : v = v₀ := by_contra fun hne ↦ hnw
        (downStepPairWeight_eq_zero (fun h ↦ hu_ne h.1) (fun h ↦ hne (hv₀_eq ▸ h.2)))
      rw [hv_eq, hy₀_eq.trans hv₀_eq.symm, (k4_insert_sdiff_eq_self_iff hv₀T).mpr rfl] at hR
      exact ⟨rfl, rfl, hv_eq,
        ((k4_insert_sdiff_eq_self_iff hv₀T).mp hR).trans (hv₀_eq.trans hy₀_eq.symm)⟩
  · exact (hx₀_ne ((k4_insert_sdiff_eq_self_iff (by rw [val_k4BasisS]; exact hu₀)).mp hB)).elim

private lemma k4_dw_left {x₀ y₀ : Sym2 (Fin 4)}
    {hS' : k4M.IsBase (insert x₀ (k4BasisS.val \ {k4Left}))}
    {hT' : k4M.IsBase (insert y₀ (k4BasisT.val \ {k4Left}))}
    (hx₀ : x₀ ≠ k4Left) (hy₀ : y₀ ≠ k4Left ∨ y₀ = k4Left) :
    downStepWeight k4M k4BasisS k4BasisT
      (Matroid.BasisSet.mk (insert x₀ (k4BasisS.val \ {k4Left})) hS')
      (Matroid.BasisSet.mk (insert y₀ (k4BasisT.val \ {k4Left})) hT') =
      pairCouplingJ k4M k4BasisS k4BasisT k4Bottom k4Diag2 k4Left x₀ y₀ := by
  rw [k4_dw_uniq (by decide) (by decide) hx₀ (hy₀.elim Or.inl fun h ↦ Or.inr ⟨rfl, h, by decide⟩)]
  exact downStepPairWeight_eq_mid_J (fun h ↦ (by decide : k4Left ≠ k4Bottom) h.1)
    ⟨by rw [val_k4BasisS, val_k4BasisT]; exact ⟨by decide, by decide⟩, rfl⟩
    k4Left_mem_exchangeJ_and_ncards.1

private lemma k4_mem_ST :
    k4Bottom ∈ k4BasisS.val ∧ k4Bottom ∉ k4BasisT.val ∧
      k4Diag2 ∈ k4BasisT.val ∧ k4Diag2 ∉ k4BasisS.val := by
  rw [val_k4BasisS, val_k4BasisT]; decide

private lemma k4_downStepWeight_S_S :
    downStepWeight k4M k4BasisS k4BasisT k4BasisS k4BasisS = 1 / 9 := by
  obtain ⟨hB_in, hB_not, hD_in, hD_not⟩ := k4_mem_ST
  have h1 : k4Bottom ∈ k4M.upNeighbors k4BasisS.val k4Bottom := by
    rw [k4_upNeighbors_S_bottom]; simp
  have h2 : k4Bottom ∈ k4M.upNeighbors k4BasisT.val k4Diag2 := by
    rw [Matroid.mem_upNeighbors_iff,
      ← basisExchangeGraph_sdiff_eq_of_adj k4Basis_sdiff_left k4Basis_sdiff_right,
      ← Matroid.mem_upNeighbors_iff]; exact h1
  rw [k4_dw_single (by decide) (by decide) h1 h2
      ⟨(k4_insert_sdiff_eq_self_iff hB_in).mpr rfl, by
        rw [← basisExchangeGraph_sdiff_eq_of_adj k4Basis_sdiff_left k4Basis_sdiff_right]
        exact (k4_insert_sdiff_eq_self_iff hB_in).mpr rfl⟩ fun u hu x _ v _ y _ hL hR hnw ↦ ?_,
    downStepPairWeight_eq_left ⟨rfl, rfl⟩,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h rfl).elim,
    k4GraphicMatroid_rank, k4_ncard_upNeighbors_S_bottom]; · norm_num
  have hv : v = k4Diag2 := by_contra fun hne ↦ hD_not (hR ▸ Set.mem_insert_of_mem y
    ⟨hD_in, Set.mem_singleton_iff.not.mpr fun h ↦ hne h.symm⟩)
  have huB : u = k4Bottom := by_contra fun hne ↦ hnw
    (downStepPairWeight_eq_zero (fun h ↦ hne h.1) (fun h ↦ hD_not (hv ▸ h.2 ▸ h.1.1)))
  exact ⟨huB, ((k4_insert_sdiff_eq_self_iff (k4BasisS.mem_toFinset.mp hu)).mp hL).trans huB, hv,
    (hR.symm ▸ hB_in : k4Bottom ∈ insert y (k4BasisT.val \ {v})).elim Eq.symm
      fun hb ↦ (hB_not hb.1).elim⟩

private lemma k4_downStepWeight_T_T :
    downStepWeight k4M k4BasisS k4BasisT k4BasisT k4BasisT = 1 / 9 := by
  obtain ⟨hB_in, hB_not, hD_in, hD_not⟩ := k4_mem_ST
  have h1 : k4Diag2 ∈ k4M.upNeighbors k4BasisS.val k4Bottom := by
    rw [k4_upNeighbors_S_bottom]; simp
  rw [k4_dw_single (by decide) (by decide) h1 (Matroid.mem_upNeighbors_self k4BasisT.isBase hD_in)
      ⟨by rw [basisExchangeGraph_sdiff_eq_of_adj k4Basis_sdiff_left k4Basis_sdiff_right]
          exact (k4_insert_sdiff_eq_self_iff hD_in).mpr rfl,
        (k4_insert_sdiff_eq_self_iff hD_in).mpr rfl⟩ fun u _ x _ v hv y _ hL hR hnw ↦ ?_,
    downStepPairWeight_eq_left ⟨rfl, rfl⟩,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h rfl).elim,
    k4GraphicMatroid_rank, k4_ncard_upNeighbors_S_bottom]; · norm_num
  have hu : u = k4Bottom := by_contra fun hne ↦ hB_not (hL ▸ Set.mem_insert_of_mem x
    ⟨hB_in, Set.mem_singleton_iff.not.mpr fun h ↦ hne h.symm⟩)
  have hvD : v = k4Diag2 := by_contra fun hne ↦ hnw
    (downStepPairWeight_eq_zero (fun h ↦ hne h.2) (fun h ↦ hB_not (hu ▸ h.1.2)))
  exact ⟨hu, (hL.symm ▸ hD_in : k4Diag2 ∈ insert x (k4BasisS.val \ {u})).elim Eq.symm
      fun hd ↦ (hD_not hd.1).elim,
    hvD, ((k4_insert_sdiff_eq_self_iff (k4BasisT.mem_toFinset.mp hv)).mp hR).trans hvD⟩

private lemma k4_downStepWeight_S_T :
    downStepWeight k4M k4BasisS k4BasisT k4BasisS k4BasisT = 7 / 36 := by
  rw [downStepWeight_eq_sum_of_sdiff k4Basis_sdiff_left k4Basis_sdiff_right]
  trans ∑ u ∈ k4BasisS.toFinset, ∑ v ∈ k4BasisT.toFinset,
      downStepPairWeight k4M k4BasisS k4BasisT k4Bottom k4Diag2 u u v v
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huS := k4BasisS.mem_toFinset.mp hu
    refine (Finset.sum_eq_single u (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
          fun h ↦ (hx ((k4_insert_sdiff_eq_self_iff huS).mp h.1)).elim)
      fun h ↦ (h ((k4M.mem_upNeighborsFinset _ _ _).mpr
        (Matroid.mem_upNeighbors_self k4BasisS.isBase huS))).elim).trans
      (Finset.sum_congr rfl fun v hv ↦ ?_)
    have hvT := k4BasisT.mem_toFinset.mp hv
    exact (Finset.sum_eq_single v (fun y _ hy ↦ (@ite_eq_right_iff _ _
        (Classical.propDecidable _) _ _).mpr fun h ↦ (hy ((k4_insert_sdiff_eq_self_iff
          hvT).mp h.2)).elim) fun h ↦ (h ((k4M.mem_upNeighborsFinset _ _ _).mpr
        (Matroid.mem_upNeighbors_self k4BasisT.isBase hvT))).elim).trans
      ((@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦
        (h ⟨(k4_insert_sdiff_eq_self_iff huS).mpr rfl,
          (k4_insert_sdiff_eq_self_iff hvT).mpr rfl⟩).elim)
  have hneq : k4Left ≠ k4Top ∧ k4Left ≠ k4Bottom ∧ k4Top ≠ k4Bottom ∧ k4Bottom ≠ k4Diag2 := by
    decide
  have hLT : k4Left ∈ k4BasisS.val ∩ k4BasisT.val ∧ k4Top ∈ k4BasisS.val ∩ k4BasisT.val := by
    rw [val_k4BasisS, val_k4BasisT]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hmid : ∀ u ∈ k4BasisS.val ∩ k4BasisT.val, u ≠ k4Bottom →
      (∑ v ∈ k4BasisT.toFinset, downStepPairWeight k4M k4BasisS k4BasisT
        k4Bottom k4Diag2 u u v v) =
      downStepPairWeight k4M k4BasisS k4BasisT k4Bottom k4Diag2 u u u u := fun u hu hne ↦
    Finset.sum_eq_single u (fun _ _ hv0 ↦ downStepPairWeight_eq_zero (fun h ↦ hne h.1)
      fun h ↦ hv0 h.2) fun h ↦ (h (k4BasisT.mem_toFinset.mpr hu.2)).elim
  rw [toFinset_k4BasisS, k4TreeS_def, Finset.sum_insert (by simp [hneq.1, hneq.2.1]),
    Finset.sum_insert (by simp [hneq.2.2.1]), Finset.sum_singleton,
    hmid k4Left hLT.1 hneq.2.1, hmid k4Top hLT.2 hneq.2.2.1,
    downStepPairWeight_eq_mid_J (fun h ↦ hneq.2.1 h.1) ⟨hLT.1, rfl⟩
      k4Left_mem_exchangeJ_and_ncards.1, k4_pairCouplingJ_values.2.1,
    downStepPairWeight_eq_mid_notJ (fun h ↦ hneq.2.2.1 h.1) ⟨hLT.2, rfl⟩
      k4Top_notMem_exchangeJ,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h rfl).elim,
    k4GraphicMatroid_rank, k4_upNeighbors_T_top_eq_and_ncard.2.1,
    Finset.sum_eq_zero fun v _ ↦ by
      by_cases hvD : v = k4Diag2
      · subst hvD; rw [downStepPairWeight_eq_left ⟨rfl, rfl⟩,
          (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hneq.2.2.2 h).elim]
      · exact downStepPairWeight_eq_zero (fun h ↦ hvD h.2) fun h ↦ k4_mem_ST.2.1 h.1.2]
  norm_num

/-- Exact Figure 1 `downStepWeight` coupling probabilities on `K_4`:
- `drop s/t`: `1/9` at `(S, S)`, `(S - bottom + right, T - diag2 + right)`, and `(T, T)`;
- `drop top`: `1/9` pairwise on `k4Top` with `x ∈ {top, right, diag1}`, giving `1/9` at
  `(S - top + right, T - top + right)` and `(S - top + diag1, T - top + diag1)`, and
  `7/36 = 1/9 + 1/12` at `(S, T)` (combining `drop top` and `drop left`);
- `drop left`: `1/12` at `(S - left + diag2, T - left + bottom)` and
  `(S - left + diag1, T - left + diag1)`, and `1/36` at all three residual pairs
  `(S - left + right, T - left + bottom)`, `(S - left + right, T - left + diag1)`, and
  `(S - left + right, T)`. -/
theorem k4_downStepWeight_figure1 :
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4BasisS k4BasisS = 1 / 9 ∧
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      (Matroid.BasisSet.mk (insert k4Right (k4BasisS.val \ {k4Bottom}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_S_bottom]; simp))
      (Matroid.BasisSet.mk (insert k4Right (k4BasisT.val \ {k4Diag2}))
        (by rw [← basisExchangeGraph_sdiff_eq_of_adj k4Basis_sdiff_left k4Basis_sdiff_right,
          ← Matroid.mem_upNeighbors_iff, k4_upNeighbors_S_bottom]; simp)) = 1 / 9 ∧
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4BasisT k4BasisT = 1 / 9 ∧
    downStepPairWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4Bottom k4Diag2 k4Top k4Top k4Top k4Top = 1 / 9 ∧
    downStepPairWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4Bottom k4Diag2 k4Top k4Right k4Top k4Right = 1 / 9 ∧
    downStepPairWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4Bottom k4Diag2 k4Top k4Diag1 k4Top k4Diag1 = 1 / 9 ∧
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      (Matroid.BasisSet.mk (insert k4Right (k4BasisS.val \ {k4Top}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_S_top]; simp))
      (Matroid.BasisSet.mk (insert k4Right (k4BasisT.val \ {k4Top}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_T_top_eq_and_ncard.1,
          k4_upNeighbors_S_top]; simp)) = 1 / 9 ∧
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      (Matroid.BasisSet.mk (insert k4Diag1 (k4BasisS.val \ {k4Top}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_S_top]; simp))
      (Matroid.BasisSet.mk (insert k4Diag1 (k4BasisT.val \ {k4Top}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_T_top_eq_and_ncard.1,
          k4_upNeighbors_S_top]; simp)) = 1 / 9 ∧
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      k4BasisS k4BasisT = 7 / 36 ∧
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      (Matroid.BasisSet.mk (insert k4Diag2 (k4BasisS.val \ {k4Left}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_S_left]; simp))
      (Matroid.BasisSet.mk (insert k4Bottom (k4BasisT.val \ {k4Left}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_T_left]; simp)) = 1 / 12 ∧
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      (Matroid.BasisSet.mk (insert k4Diag1 (k4BasisS.val \ {k4Left}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_S_left]; simp))
      (Matroid.BasisSet.mk (insert k4Diag1 (k4BasisT.val \ {k4Left}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_T_left]; simp)) = 1 / 12 ∧
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      (Matroid.BasisSet.mk (insert k4Right (k4BasisS.val \ {k4Left}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_S_left]; simp))
      (Matroid.BasisSet.mk (insert k4Bottom (k4BasisT.val \ {k4Left}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_T_left]; simp)) = 1 / 36 ∧
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      (Matroid.BasisSet.mk (insert k4Right (k4BasisS.val \ {k4Left}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_S_left]; simp))
      (Matroid.BasisSet.mk (insert k4Diag1 (k4BasisT.val \ {k4Left}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_T_left]; simp)) = 1 / 36 ∧
    downStepWeight (⊤ : SimpleGraph (Fin 4)).graphicMatroid k4BasisS k4BasisT
      (Matroid.BasisSet.mk (insert k4Right (k4BasisS.val \ {k4Left}))
        (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_S_left]; simp))
      k4BasisT = 1 / 36 := by
  have htop_pair : ∀ x : Sym2 (Fin 4),
      downStepPairWeight k4M k4BasisS k4BasisT k4Bottom k4Diag2 k4Top x k4Top x = 1 / 9 :=
    fun x ↦ by
      rw [downStepPairWeight_eq_mid_notJ (fun h ↦ (by decide : k4Top ≠ k4Bottom) h.1)
          ⟨by rw [val_k4BasisS, val_k4BasisT]; exact ⟨by decide, by decide⟩, rfl⟩
          k4Top_notMem_exchangeJ,
        (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h rfl).elim,
        k4GraphicMatroid_rank, k4_upNeighbors_T_top_eq_and_ncard.2.1]; norm_num
  have hpc := k4_pairCouplingJ_values
  have hT_eq : Matroid.BasisSet.mk (insert k4Left (k4BasisT.val \ {k4Left}))
      (by rw [← Matroid.mem_upNeighbors_iff, k4_upNeighbors_T_left]; simp) = k4BasisT :=
    Matroid.BasisSet.ext (Matroid.BasisSet.val_mk _ _ ▸
      (k4_insert_sdiff_eq_self_iff (by rw [val_k4BasisT]; decide)).mpr rfl)
  refine ⟨k4_downStepWeight_S_S, ?_, k4_downStepWeight_T_T,
    htop_pair k4Top, htop_pair k4Right, htop_pair k4Diag1, ?_, ?_, k4_downStepWeight_S_T,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [k4_dw_uniq (by decide) (by decide) (by decide) (Or.inl (by decide)),
      downStepPairWeight_eq_left ⟨rfl, rfl⟩,
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h rfl).elim,
      k4GraphicMatroid_rank, k4_ncard_upNeighbors_S_bottom]; norm_num
  · rw [k4_dw_uniq (by decide) (by decide) (by decide) (Or.inl (by decide))]
    exact htop_pair k4Right
  · rw [k4_dw_uniq (by decide) (by decide) (by decide) (Or.inl (by decide))]
    exact htop_pair k4Diag1
  · rw [k4_dw_left (by decide) (Or.inl (by decide))]; exact hpc.1
  · rw [k4_dw_left (by decide) (Or.inl (by decide))]; exact hpc.2.2.1
  · rw [k4_dw_left (by decide) (Or.inl (by decide))]; exact hpc.2.2.2.1
  · rw [k4_dw_left (by decide) (Or.inl (by decide))]; exact hpc.2.2.2.2.2
  · conv_lhs => arg 5; rw [← hT_eq]
    rw [k4_dw_left (by decide) (Or.inr rfl)]; exact hpc.2.2.2.2.1

end K4Figure1

end Papers.arxiv_2509_18510

end
