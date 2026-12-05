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

public import Papers.arxiv_2509_18510.UpperBound

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Negative Ollivier–Ricci Curvature on the $K_6$ Graphic Matroid

This module formalizes Section 6.2 of Isabel Detherage, *"Curvature of basis exchange walks"*
(`arXiv:2509.18510`) under standard Lean axioms, verifying the graphic-matroid counterexample
on $K_6$ (`⊤ : SimpleGraph (Fin 6)`):

1. Exact characterization of the eight up-step neighborhoods `N(S - i)` and `N(T - i)` for
   `i ∈ {k6Edge1, k6Edge2, k6Edge3, k6Edge4}` as fundamental cuts
   (`k6_upNeighbors_S_one`, ..., `k6_upNeighbors_T_four`) with cardinalities `8, 5, 5, 8` and
   `5, 8, 8, 5`.
2. Exact computation of `exchangeJ` (`{k6Edge1, k6Edge2, k6Edge3, k6Edge4}`) and the up-step
   difference sets `exchangeA` of sizes `5, 2, 2, 5` (matching the table at lines 515–525).
3. Evaluation of Theorem 5.1 at `(k6BasisS, k6BasisT)`, establishing
   `pairOllivierRicci ... k6BasisS k6BasisT ≤ -2 / 25`, `ollivierRicci ... ≤ (-2 / 25 : ℝ)`,
   strictly negative global curvature `ollivierRicci ... < 0`, and the existential witness
   `exists_graphicMatroid_neg_ollivierRicci`.

## Source correspondence

In `arXiv:2509.18510`, Section 6.2 (`\label{sec:graphiccounter}`, Figure 3, Table at lines
515–525, and display at line 528):
- `k6TreeS`, `k6TreeT`, `k6BasisS`, `k6BasisT` are defined in `Papers.arxiv_2509_18510.Defs`.
- Table (lines 515–525): `k6_ncard_upNeighbors_S_*`, `k6_ncard_upNeighbors_T_*`,
  `k6_ncard_exchangeA_*`, `k6_table_graphic_example`.
- Curvature bound (line 528): `k6_pairOllivierRicci_le`, `k6_ollivierRicci_le`,
  `k6_ollivierRicci_lt_zero`, `exists_graphicMatroid_neg_ollivierRicci`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_18510

open ProbabilityTheory

/-! ### 1. Outer-Cycle Intersection and Fundamental Cut Helper -/

section K6CutHelpers

private lemma k6TreeS_eq_concrete :
    k6TreeS = ({s(5, 0), s(0, 1), s(1, 2), s(3, 4), s(4, 5)} : Finset (Sym2 (Fin 6))) := by
  rw [k6TreeS_def, k6EdgeS_def, k6Edge1_def, k6Edge2_def, k6Edge3_def, k6Edge4_def]

private lemma k6TreeT_eq_concrete :
    k6TreeT = ({s(2, 3), s(0, 1), s(1, 2), s(3, 4), s(4, 5)} : Finset (Sym2 (Fin 6))) := by
  rw [k6TreeT_def, k6EdgeT_def, k6Edge1_def, k6Edge2_def, k6Edge3_def, k6Edge4_def]

/-- The common edge set `k6TreeS ∩ k6TreeT` of the two $K_6$ spanning trees is
`{k6Edge1, k6Edge2, k6Edge3, k6Edge4}` (Figure 3). -/
theorem k6TreeS_inter_k6TreeT :
    k6TreeS ∩ k6TreeT = {k6Edge1, k6Edge2, k6Edge3, k6Edge4} := by
  rw [k6TreeS_eq_concrete, k6TreeT_eq_concrete, k6Edge1_def, k6Edge2_def, k6Edge3_def,
    k6Edge4_def]
  decide

/-- The basis intersection `k6BasisS.val ∩ k6BasisT.val` is
`{k6Edge1, k6Edge2, k6Edge3, k6Edge4}`. -/
theorem k6BasisS_inter_k6BasisT :
    k6BasisS.val ∩ k6BasisT.val = {k6Edge1, k6Edge2, k6Edge3, k6Edge4} := by
  rw [val_k6BasisS, val_k6BasisT, ← Finset.coe_inter, k6TreeS_inter_k6TreeT]; simp

private def k6CutFinset (A : Finset (Fin 6)) : Finset (Sym2 (Fin 6)) :=
  (A ×ˢ Aᶜ).image fun p ↦ s(p.1, p.2)

private lemma mem_k6CutFinset_iff {A : Finset (Fin 6)} {e : Sym2 (Fin 6)} :
    e ∈ k6CutFinset A ↔ e.Crosses (A : Set (Fin 6)) := by
  induction e using Sym2.inductionOn with | _ x y =>
    rw [k6CutFinset, Finset.mem_image, Sym2.crosses_mk_iff]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      rw [Finset.mem_product, Finset.mem_compl] at hab
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hab.1, hab.2⟩
      · exact Or.inr ⟨hab.1, hab.2⟩
    · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
      · exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, Finset.mem_compl.mpr hy⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_product.mpr ⟨hy, Finset.mem_compl.mpr hx⟩, Sym2.eq_swap⟩

private lemma card_k6CutFinset (A : Finset (Fin 6)) :
    (k6CutFinset A).card = A.card * Aᶜ.card := by
  rw [k6CutFinset, Finset.card_image_of_injOn, Finset.card_product]
  intro p hp q hq hpq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_compl] at hp hq
  dsimp only at hpq
  rw [Sym2.eq_iff] at hpq
  rcases hpq with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · exact Prod.ext hp1 hp2
  · exact absurd (hp1 ▸ hp.1) hq.2

private lemma k6_cutSet_eq_coe (A : Finset (Fin 6)) :
    { e : Sym2 (Fin 6) | e.Crosses (A : Set (Fin 6)) } =
      (k6CutFinset A : Set (Sym2 (Fin 6))) := by
  ext e; exact mem_k6CutFinset_iff.symm

private lemma ncard_k6CutSet_of_eq (A : Finset (Fin 6)) {S : Set (Fin 6)} (hS : S = A) :
    ({ e : Sym2 (Fin 6) | e.Crosses S }).ncard = A.card * Aᶜ.card := by
  rw [hS, k6_cutSet_eq_coe, Set.ncard_coe_finset, card_k6CutFinset]

private lemma k6_isSpanningTree_of_connected {E : Finset (Sym2 (Fin 6))}
    (hcard : E.card = 5) (hloopless : ∀ e ∈ E, ¬ e.IsDiag)
    (hconn : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 6)))).Connected) :
    (⊤ : SimpleGraph (Fin 6)).IsSpanningTree (E : Set (Sym2 (Fin 6))) := by
  have hsub : (E : Set (Sym2 (Fin 6))) ⊆ (⊤ : SimpleGraph (Fin 6)).edgeSet := fun e he ↦ by
    induction e using Sym2.inductionOn with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact mt Sym2.mk_isDiag_iff.mp (hloopless s(u, v) (Finset.mem_coe.mp he))
  have hdj : Disjoint (E : Set (Sym2 (Fin 6))) Sym2.diagSet :=
    Set.disjoint_left.mpr fun e he hdiag ↦ hloopless e (Finset.mem_coe.mp he) hdiag
  refine SimpleGraph.isSpanningTree_iff.mpr ⟨hsub,
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩⟩
  rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma k6_reach {E : Finset (Sym2 (Fin 6))} {u v : Fin 6}
    (hmem : s(u, v) ∈ E) (hne : u ≠ v) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 6)))).Reachable u v :=
  SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr hmem, hne⟩)

private lemma k6_upNeighbors_eq_cut (E : Finset (Sym2 (Fin 6))) (u : Sym2 (Fin 6))
    (hu : u ∈ E) (hcard : E.card = 5) (A : Finset (Fin 6)) {S : Set (Fin 6)} (hS : S = A)
    (a₀ b₀ : Fin 6) (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∉ A)
    (hE_loopless : ∀ e ∈ E.erase u, ¬ e.IsDiag)
    (hE_nocross : ∀ e ∈ E.erase u, e ∉ k6CutFinset A)
    (hreach_a : ∀ w : Fin 6, w ∈ A →
      (SimpleGraph.fromEdgeSet (E.erase u : Set (Sym2 (Fin 6)))).Reachable a₀ w)
    (hreach_b : ∀ w : Fin 6, w ∉ A →
      (SimpleGraph.fromEdgeSet (E.erase u : Set (Sym2 (Fin 6)))).Reachable b₀ w) :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors (E : Set (Sym2 (Fin 6))) u =
      { e : Sym2 (Fin 6) | e.Crosses S } := by
  subst hS; ext e
  rw [Matroid.mem_upNeighbors_iff, Set.mem_ofPred_eq,
    show insert e ((E : Set (Sym2 (Fin 6))) \ {u}) =
        ((insert e (E.erase u) : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))) by
      rw [Finset.coe_insert, Finset.coe_erase],
    SimpleGraph.connected_top.graphicMatroid_isBase_iff_isSpanningTree]
  constructor
  · intro hsp
    by_contra hncr
    let G' := SimpleGraph.fromEdgeSet
      ((insert e (E.erase u) : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6)))
    have hnot_cross : ∀ f ∈ insert e (E.erase u), ¬ f.Crosses (A : Set (Fin 6)) := fun f hf ↦
      (Finset.mem_insert.mp hf).elim (fun h ↦ h ▸ hncr)
        fun hfE ↦ mt mem_k6CutFinset_iff.mpr (hE_nocross f hfE)
    have hwalk : ∀ {p q : Fin 6}, G'.Walk p q → (p ∈ A ↔ q ∈ A) := fun w ↦ by
      induction w with
      | nil => rfl
      | @cons p r _ hadj _ ih =>
        have hnc : ¬ s(p, r).Crosses (A : Set (Fin 6)) :=
          hnot_cross s(p, r) (Finset.mem_coe.mp ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1)
        rw [Sym2.crosses_mk_iff, not_or, not_and_or, not_and_or, not_not, not_not] at hnc
        exact (by tauto : p ∈ A ↔ r ∈ A).trans ih
    obtain ⟨w⟩ := hsp.2.connected a₀ b₀
    exact hb₀ ((hwalk w).mp ha₀)
  · intro hcr
    have he_not : e ∉ E.erase u := fun he ↦ hE_nocross e he (mem_k6CutFinset_iff.mpr hcr)
    have hcard_ins : (insert e (E.erase u)).card = 5 := by
      rw [Finset.card_insert_of_notMem he_not, Finset.card_erase_of_mem hu, hcard]
    have hloopless_ins : ∀ f ∈ insert e (E.erase u), ¬ f.IsDiag := by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hfE
      · exact hcr.not_isDiag
      · exact hE_loopless f hfE
    let G' := SimpleGraph.fromEdgeSet
      ((insert e (E.erase u) : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6)))
    have hle :
        SimpleGraph.fromEdgeSet ((E.erase u : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))) ≤
          G' :=
      SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.subset_insert e (E.erase u)))
    have hconn : G'.Connected := by
      induction e using Sym2.inductionOn with | _ x y =>
        have hxy : G'.Reachable x y :=
          k6_reach (Finset.mem_insert_self s(x, y) (E.erase u))
            (mt Sym2.mk_isDiag_iff.mpr hcr.not_isDiag)
        have ha_b : G'.Reachable a₀ b₀ := by
          rw [Sym2.crosses_mk_iff] at hcr
          rcases hcr with ⟨hx, hy⟩ | ⟨hy, hx⟩
          · exact ((hreach_a x hx).mono hle).trans (hxy.trans ((hreach_b y hy).mono hle).symm)
          · exact ((hreach_a y hy).mono hle).trans
              (hxy.symm.trans ((hreach_b x hx).mono hle).symm)
        refine ⟨fun p q ↦ ?_⟩
        have h0 : ∀ w : Fin 6, G'.Reachable a₀ w := fun w ↦ by
          by_cases hw : w ∈ A
          · exact (hreach_a w hw).mono hle
          · exact ha_b.trans ((hreach_b w hw).mono hle)
        exact (h0 p).symm.trans (h0 q)
    exact k6_isSpanningTree_of_connected hcard_ins hloopless_ins hconn

end K6CutHelpers

/-! ### 2. Exact Up-Step Neighborhoods and Cardinalities (Table, lines 515–525) -/

section UpNeighborhoods

/-- `N(S - k6Edge1)` is the fundamental cut across `{1, 2}` and `{0, 3, 4, 5}`. -/
theorem k6_upNeighbors_S_one :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge1 =
      { e : Sym2 (Fin 6) | e.Crosses ({1, 2} : Set (Fin 6)) } := by
  rw [val_k6BasisS]
  refine k6_upNeighbors_eq_cut k6TreeS k6Edge1
    (by rw [k6TreeS_eq_concrete, k6Edge1_def]; decide)
    (by rw [k6TreeS_eq_concrete]; decide) {1, 2} (by simp) 1 0 (by decide) (by decide)
    (by rw [k6TreeS_eq_concrete, k6Edge1_def]; decide)
    (by rw [k6TreeS_eq_concrete, k6Edge1_def]; decide) ?_ ?_
  · have h12 := k6_reach (E := k6TreeS.erase k6Edge1) (u := 1) (v := 2)
      (by rw [k6TreeS_eq_concrete, k6Edge1_def]; decide) (by decide)
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 1, h12]
  · have h05 := k6_reach (E := k6TreeS.erase k6Edge1) (u := 0) (v := 5)
      (by rw [k6TreeS_eq_concrete, k6Edge1_def]; decide) (by decide)
    have h04 := h05.trans (k6_reach (u := 5) (v := 4)
      (by rw [k6TreeS_eq_concrete, k6Edge1_def]; decide) (by decide))
    have h03 := h04.trans (k6_reach (u := 4) (v := 3)
      (by rw [k6TreeS_eq_concrete, k6Edge1_def]; decide) (by decide))
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 0, h03, h04, h05]

/-- `N(T - k6Edge1)` is the fundamental cut across `{0}` and `{1, 2, 3, 4, 5}`. -/
theorem k6_upNeighbors_T_one :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge1 =
      { e : Sym2 (Fin 6) | e.Crosses ({0} : Set (Fin 6)) } := by
  rw [val_k6BasisT]
  refine k6_upNeighbors_eq_cut k6TreeT k6Edge1
    (by rw [k6TreeT_eq_concrete, k6Edge1_def]; decide)
    (by rw [k6TreeT_eq_concrete]; decide) {0} (by simp) 0 1 (by decide) (by decide)
    (by rw [k6TreeT_eq_concrete, k6Edge1_def]; decide)
    (by rw [k6TreeT_eq_concrete, k6Edge1_def]; decide) ?_ ?_
  · intro w hw; fin_cases w <;> simp at hw; exact .refl 0
  · have h12 := k6_reach (E := k6TreeT.erase k6Edge1) (u := 1) (v := 2)
      (by rw [k6TreeT_eq_concrete, k6Edge1_def]; decide) (by decide)
    have h13 := h12.trans (k6_reach (u := 2) (v := 3)
      (by rw [k6TreeT_eq_concrete, k6Edge1_def]; decide) (by decide))
    have h14 := h13.trans (k6_reach (u := 3) (v := 4)
      (by rw [k6TreeT_eq_concrete, k6Edge1_def]; decide) (by decide))
    have h15 := h14.trans (k6_reach (u := 4) (v := 5)
      (by rw [k6TreeT_eq_concrete, k6Edge1_def]; decide) (by decide))
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 1, h12, h13, h14, h15]

/-- `N(S - k6Edge2)` is the fundamental cut across `{2}` and `{0, 1, 3, 4, 5}`. -/
theorem k6_upNeighbors_S_two :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge2 =
      { e : Sym2 (Fin 6) | e.Crosses ({2} : Set (Fin 6)) } := by
  rw [val_k6BasisS]
  refine k6_upNeighbors_eq_cut k6TreeS k6Edge2
    (by rw [k6TreeS_eq_concrete, k6Edge2_def]; decide)
    (by rw [k6TreeS_eq_concrete]; decide) {2} (by simp) 2 0 (by decide) (by decide)
    (by rw [k6TreeS_eq_concrete, k6Edge2_def]; decide)
    (by rw [k6TreeS_eq_concrete, k6Edge2_def]; decide) ?_ ?_
  · intro w hw; fin_cases w <;> simp at hw; exact .refl 2
  · have h01 := k6_reach (E := k6TreeS.erase k6Edge2) (u := 0) (v := 1)
      (by rw [k6TreeS_eq_concrete, k6Edge2_def]; decide) (by decide)
    have h05 := k6_reach (E := k6TreeS.erase k6Edge2) (u := 0) (v := 5)
      (by rw [k6TreeS_eq_concrete, k6Edge2_def]; decide) (by decide)
    have h04 := h05.trans (k6_reach (u := 5) (v := 4)
      (by rw [k6TreeS_eq_concrete, k6Edge2_def]; decide) (by decide))
    have h03 := h04.trans (k6_reach (u := 4) (v := 3)
      (by rw [k6TreeS_eq_concrete, k6Edge2_def]; decide) (by decide))
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 0, h01, h03, h04, h05]

/-- `N(T - k6Edge2)` is the fundamental cut across `{0, 1}` and `{2, 3, 4, 5}`. -/
theorem k6_upNeighbors_T_two :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge2 =
      { e : Sym2 (Fin 6) | e.Crosses ({0, 1} : Set (Fin 6)) } := by
  rw [val_k6BasisT]
  refine k6_upNeighbors_eq_cut k6TreeT k6Edge2
    (by rw [k6TreeT_eq_concrete, k6Edge2_def]; decide)
    (by rw [k6TreeT_eq_concrete]; decide) {0, 1} (by simp) 0 2 (by decide) (by decide)
    (by rw [k6TreeT_eq_concrete, k6Edge2_def]; decide)
    (by rw [k6TreeT_eq_concrete, k6Edge2_def]; decide) ?_ ?_
  · have h01 := k6_reach (E := k6TreeT.erase k6Edge2) (u := 0) (v := 1)
      (by rw [k6TreeT_eq_concrete, k6Edge2_def]; decide) (by decide)
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 0, h01]
  · have h23 := k6_reach (E := k6TreeT.erase k6Edge2) (u := 2) (v := 3)
      (by rw [k6TreeT_eq_concrete, k6Edge2_def]; decide) (by decide)
    have h24 := h23.trans (k6_reach (u := 3) (v := 4)
      (by rw [k6TreeT_eq_concrete, k6Edge2_def]; decide) (by decide))
    have h25 := h24.trans (k6_reach (u := 4) (v := 5)
      (by rw [k6TreeT_eq_concrete, k6Edge2_def]; decide) (by decide))
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 2, h23, h24, h25]

/-- `N(S - k6Edge3)` is the fundamental cut across `{3}` and `{0, 1, 2, 4, 5}`. -/
theorem k6_upNeighbors_S_three :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge3 =
      { e : Sym2 (Fin 6) | e.Crosses ({3} : Set (Fin 6)) } := by
  rw [val_k6BasisS]
  refine k6_upNeighbors_eq_cut k6TreeS k6Edge3
    (by rw [k6TreeS_eq_concrete, k6Edge3_def]; decide)
    (by rw [k6TreeS_eq_concrete]; decide) {3} (by simp) 3 0 (by decide) (by decide)
    (by rw [k6TreeS_eq_concrete, k6Edge3_def]; decide)
    (by rw [k6TreeS_eq_concrete, k6Edge3_def]; decide) ?_ ?_
  · intro w hw; fin_cases w <;> simp at hw; exact .refl 3
  · have h01 := k6_reach (E := k6TreeS.erase k6Edge3) (u := 0) (v := 1)
      (by rw [k6TreeS_eq_concrete, k6Edge3_def]; decide) (by decide)
    have h02 := h01.trans (k6_reach (u := 1) (v := 2)
      (by rw [k6TreeS_eq_concrete, k6Edge3_def]; decide) (by decide))
    have h05 := k6_reach (E := k6TreeS.erase k6Edge3) (u := 0) (v := 5)
      (by rw [k6TreeS_eq_concrete, k6Edge3_def]; decide) (by decide)
    have h04 := h05.trans (k6_reach (u := 5) (v := 4)
      (by rw [k6TreeS_eq_concrete, k6Edge3_def]; decide) (by decide))
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 0, h01, h02, h04, h05]

/-- `N(T - k6Edge3)` is the fundamental cut across `{4, 5}` and `{0, 1, 2, 3}`. -/
theorem k6_upNeighbors_T_three :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge3 =
      { e : Sym2 (Fin 6) | e.Crosses ({4, 5} : Set (Fin 6)) } := by
  rw [val_k6BasisT]
  refine k6_upNeighbors_eq_cut k6TreeT k6Edge3
    (by rw [k6TreeT_eq_concrete, k6Edge3_def]; decide)
    (by rw [k6TreeT_eq_concrete]; decide) {4, 5} (by simp) 4 0 (by decide) (by decide)
    (by rw [k6TreeT_eq_concrete, k6Edge3_def]; decide)
    (by rw [k6TreeT_eq_concrete, k6Edge3_def]; decide) ?_ ?_
  · have h45 := k6_reach (E := k6TreeT.erase k6Edge3) (u := 4) (v := 5)
      (by rw [k6TreeT_eq_concrete, k6Edge3_def]; decide) (by decide)
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 4, h45]
  · have h01 := k6_reach (E := k6TreeT.erase k6Edge3) (u := 0) (v := 1)
      (by rw [k6TreeT_eq_concrete, k6Edge3_def]; decide) (by decide)
    have h02 := h01.trans (k6_reach (u := 1) (v := 2)
      (by rw [k6TreeT_eq_concrete, k6Edge3_def]; decide) (by decide))
    have h03 := h02.trans (k6_reach (u := 2) (v := 3)
      (by rw [k6TreeT_eq_concrete, k6Edge3_def]; decide) (by decide))
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 0, h01, h02, h03]

/-- `N(S - k6Edge4)` is the fundamental cut across `{3, 4}` and `{0, 1, 2, 5}`. -/
theorem k6_upNeighbors_S_four :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge4 =
      { e : Sym2 (Fin 6) | e.Crosses ({3, 4} : Set (Fin 6)) } := by
  rw [val_k6BasisS]
  refine k6_upNeighbors_eq_cut k6TreeS k6Edge4
    (by rw [k6TreeS_eq_concrete, k6Edge4_def]; decide)
    (by rw [k6TreeS_eq_concrete]; decide) {3, 4} (by simp) 3 0 (by decide) (by decide)
    (by rw [k6TreeS_eq_concrete, k6Edge4_def]; decide)
    (by rw [k6TreeS_eq_concrete, k6Edge4_def]; decide) ?_ ?_
  · have h34 := k6_reach (E := k6TreeS.erase k6Edge4) (u := 3) (v := 4)
      (by rw [k6TreeS_eq_concrete, k6Edge4_def]; decide) (by decide)
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 3, h34]
  · have h01 := k6_reach (E := k6TreeS.erase k6Edge4) (u := 0) (v := 1)
      (by rw [k6TreeS_eq_concrete, k6Edge4_def]; decide) (by decide)
    have h02 := h01.trans (k6_reach (u := 1) (v := 2)
      (by rw [k6TreeS_eq_concrete, k6Edge4_def]; decide) (by decide))
    have h05 := k6_reach (E := k6TreeS.erase k6Edge4) (u := 0) (v := 5)
      (by rw [k6TreeS_eq_concrete, k6Edge4_def]; decide) (by decide)
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 0, h01, h02, h05]

/-- `N(T - k6Edge4)` is the fundamental cut across `{5}` and `{0, 1, 2, 3, 4}`. -/
theorem k6_upNeighbors_T_four :
    (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge4 =
      { e : Sym2 (Fin 6) | e.Crosses ({5} : Set (Fin 6)) } := by
  rw [val_k6BasisT]
  refine k6_upNeighbors_eq_cut k6TreeT k6Edge4
    (by rw [k6TreeT_eq_concrete, k6Edge4_def]; decide)
    (by rw [k6TreeT_eq_concrete]; decide) {5} (by simp) 5 0 (by decide) (by decide)
    (by rw [k6TreeT_eq_concrete, k6Edge4_def]; decide)
    (by rw [k6TreeT_eq_concrete, k6Edge4_def]; decide) ?_ ?_
  · intro w hw; fin_cases w <;> simp at hw; exact .refl 5
  · have h01 := k6_reach (E := k6TreeT.erase k6Edge4) (u := 0) (v := 1)
      (by rw [k6TreeT_eq_concrete, k6Edge4_def]; decide) (by decide)
    have h02 := h01.trans (k6_reach (u := 1) (v := 2)
      (by rw [k6TreeT_eq_concrete, k6Edge4_def]; decide) (by decide))
    have h03 := h02.trans (k6_reach (u := 2) (v := 3)
      (by rw [k6TreeT_eq_concrete, k6Edge4_def]; decide) (by decide))
    have h04 := h03.trans (k6_reach (u := 3) (v := 4)
      (by rw [k6TreeT_eq_concrete, k6Edge4_def]; decide) (by decide))
    intro w hw; fin_cases w <;> simp at hw
    exacts [.refl 0, h01, h02, h03, h04]

/-- Cardinality `|N(S - 1)| = 2 · 4 = 8` (Table, line 519). -/
theorem k6_ncard_upNeighbors_S_one :
    ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge1).ncard = 8 := by
  rw [k6_upNeighbors_S_one, ncard_k6CutSet_of_eq {1, 2} (by simp)]; decide

/-- Cardinality `|N(T - 1)| = 1 · 5 = 5` (Table, line 519). -/
theorem k6_ncard_upNeighbors_T_one :
    ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge1).ncard = 5 := by
  rw [k6_upNeighbors_T_one, ncard_k6CutSet_of_eq {0} (by simp)]; decide

/-- Cardinality `|N(S - 2)| = 1 · 5 = 5` (Table, line 520). -/
theorem k6_ncard_upNeighbors_S_two :
    ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge2).ncard = 5 := by
  rw [k6_upNeighbors_S_two, ncard_k6CutSet_of_eq {2} (by simp)]; decide

/-- Cardinality `|N(T - 2)| = 2 · 4 = 8` (Table, line 520). -/
theorem k6_ncard_upNeighbors_T_two :
    ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge2).ncard = 8 := by
  rw [k6_upNeighbors_T_two, ncard_k6CutSet_of_eq {0, 1} (by simp)]; decide

/-- Cardinality `|N(S - 3)| = 1 · 5 = 5` (Table, line 521). -/
theorem k6_ncard_upNeighbors_S_three :
    ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge3).ncard = 5 := by
  rw [k6_upNeighbors_S_three, ncard_k6CutSet_of_eq {3} (by simp)]; decide

/-- Cardinality `|N(T - 3)| = 2 · 4 = 8` (Table, line 521). -/
theorem k6_ncard_upNeighbors_T_three :
    ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge3).ncard = 8 := by
  rw [k6_upNeighbors_T_three, ncard_k6CutSet_of_eq {4, 5} (by simp)]; decide

/-- Cardinality `|N(S - 4)| = 2 · 4 = 8` (Table, line 522). -/
theorem k6_ncard_upNeighbors_S_four :
    ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge4).ncard = 8 := by
  rw [k6_upNeighbors_S_four, ncard_k6CutSet_of_eq {3, 4} (by simp)]; decide

/-- Cardinality `|N(T - 4)| = 1 · 5 = 5` (Table, line 522). -/
theorem k6_ncard_upNeighbors_T_four :
    ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge4).ncard = 5 := by
  rw [k6_upNeighbors_T_four, ncard_k6CutSet_of_eq {5} (by simp)]; decide

end UpNeighborhoods

/-! ### 3. Exchange Index Set `J` and Up-Step Difference Sets `A_i` -/

section ExchangeSetsK6

/-- The exchange set `exchangeJ` for `(k6BasisS, k6BasisT)` is
`{k6Edge1, k6Edge2, k6Edge3, k6Edge4}`. -/
theorem k6_exchangeJ_eq :
    exchangeJ (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT =
      {k6Edge1, k6Edge2, k6Edge3, k6Edge4} := by
  ext u
  rw [mem_exchangeJ_of_sdiff k6Basis_sdiff_right, k6BasisS_inter_k6BasisT]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro (rfl | rfl | rfl | rfl)
  · rw [k6_upNeighbors_S_one, Set.mem_ofPred_eq, k6EdgeT_def, Sym2.crosses_mk_iff]; decide
  · rw [k6_upNeighbors_S_two, Set.mem_ofPred_eq, k6EdgeT_def, Sym2.crosses_mk_iff]; decide
  · rw [k6_upNeighbors_S_three, Set.mem_ofPred_eq, k6EdgeT_def, Sym2.crosses_mk_iff]; decide
  · rw [k6_upNeighbors_S_four, Set.mem_ofPred_eq, k6EdgeT_def, Sym2.crosses_mk_iff]; decide

/-- Finite-set version of `k6_exchangeJ_eq`. -/
theorem k6_exchangeJFinset_eq :
    exchangeJFinset (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT =
      {k6Edge1, k6Edge2, k6Edge3, k6Edge4} := by
  apply Finset.coe_injective; rw [coe_exchangeJFinset, k6_exchangeJ_eq]; simp

private lemma k6_exchangeA_eq_cutDiff {u : Sym2 (Fin 6)} {S₁ S₂ : Set (Fin 6)}
    (A B : Finset (Fin 6))
    (hS : (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val u =
      { e : Sym2 (Fin 6) | e.Crosses S₁ })
    (hT : (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val u =
      { e : Sym2 (Fin 6) | e.Crosses S₂ })
    (hS₁ : S₁ = A) (hS₂ : S₂ = B) :
    exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT u =
      (((k6CutFinset A).erase k6EdgeT \ k6CutFinset B : Finset (Sym2 (Fin 6))) :
        Set (Sym2 (Fin 6))) := by
  ext e
  rw [mem_exchangeA_of_sdiff k6Basis_sdiff_right, hS, hT, hS₁, hS₂, k6_cutSet_eq_coe,
    k6_cutSet_eq_coe]
  simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_erase]; tauto

private lemma k6_exchangeA_of_finset {u : Sym2 (Fin 6)} {S₁ S₂ : Set (Fin 6)}
    (A B : Finset (Fin 6)) (C : Finset (Sym2 (Fin 6)))
    (hS : (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val u =
      { e : Sym2 (Fin 6) | e.Crosses S₁ })
    (hT : (⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val u =
      { e : Sym2 (Fin 6) | e.Crosses S₂ })
    (hS₁ : S₁ = A) (hS₂ : S₂ = B)
    (hC : (k6CutFinset A).erase k6EdgeT \ k6CutFinset B = C) :
    exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT u =
      (C : Set (Sym2 (Fin 6))) := by
  rw [k6_exchangeA_eq_cutDiff A B hS hT hS₁ hS₂, hC]

/-- Exact `exchangeA` set at `k6Edge1`: `{s(1, 3), s(1, 4), s(1, 5), s(2, 4), s(2, 5)}`. -/
theorem k6_exchangeA_one :
    exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge1 =
      {s(1, 3), s(1, 4), s(1, 5), s(2, 4), s(2, 5)} := by
  simpa using k6_exchangeA_of_finset {1, 2} {0} {s(1, 3), s(1, 4), s(1, 5), s(2, 4), s(2, 5)}
    k6_upNeighbors_S_one k6_upNeighbors_T_one (by simp) (by simp) (by rw [k6EdgeT_def]; decide)

/-- Exact `exchangeA` set at `k6Edge2`: `{s(2, 4), s(2, 5)}`. -/
theorem k6_exchangeA_two :
    exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge2 =
      {s(2, 4), s(2, 5)} := by
  simpa using k6_exchangeA_of_finset {2} {0, 1} {s(2, 4), s(2, 5)}
    k6_upNeighbors_S_two k6_upNeighbors_T_two (by simp) (by simp) (by rw [k6EdgeT_def]; decide)

/-- Exact `exchangeA` set at `k6Edge3`: `{s(3, 0), s(3, 1)}`. -/
theorem k6_exchangeA_three :
    exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge3 =
      {s(3, 0), s(3, 1)} := by
  simpa using k6_exchangeA_of_finset {3} {4, 5} {s(3, 0), s(3, 1)}
    k6_upNeighbors_S_three k6_upNeighbors_T_three (by simp) (by simp)
    (by rw [k6EdgeT_def]; decide)

/-- Exact `exchangeA` set at `k6Edge4`: `{s(3, 0), s(3, 1), s(4, 0), s(4, 1), s(4, 2)}`. -/
theorem k6_exchangeA_four :
    exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge4 =
      {s(3, 0), s(3, 1), s(4, 0), s(4, 1), s(4, 2)} := by
  simpa using k6_exchangeA_of_finset {3, 4} {5} {s(3, 0), s(3, 1), s(4, 0), s(4, 1), s(4, 2)}
    k6_upNeighbors_S_four k6_upNeighbors_T_four (by simp) (by simp) (by rw [k6EdgeT_def]; decide)

/-- Cardinality `|A₁| = 5` (Table, line 519). -/
theorem k6_ncard_exchangeA_one :
    (exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge1).ncard = 5 := by
  rw [k6_exchangeA_eq_cutDiff {1, 2} {0} k6_upNeighbors_S_one k6_upNeighbors_T_one
    (by simp) (by simp), Set.ncard_coe_finset, k6EdgeT_def]; decide

/-- Cardinality `|A₂| = 2` (Table, line 520). -/
theorem k6_ncard_exchangeA_two :
    (exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge2).ncard = 2 := by
  rw [k6_exchangeA_eq_cutDiff {2} {0, 1} k6_upNeighbors_S_two k6_upNeighbors_T_two
    (by simp) (by simp), Set.ncard_coe_finset, k6EdgeT_def]; decide

/-- Cardinality `|A₃| = 2` (Table, line 521). -/
theorem k6_ncard_exchangeA_three :
    (exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge3).ncard = 2 := by
  rw [k6_exchangeA_eq_cutDiff {3} {4, 5} k6_upNeighbors_S_three k6_upNeighbors_T_three
    (by simp) (by simp), Set.ncard_coe_finset, k6EdgeT_def]; decide

/-- Cardinality `|A₄| = 5` (Table, line 522). -/
theorem k6_ncard_exchangeA_four :
    (exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge4).ncard = 5 := by
  rw [k6_exchangeA_eq_cutDiff {3, 4} {5} k6_upNeighbors_S_four k6_upNeighbors_T_four
    (by simp) (by simp), Set.ncard_coe_finset, k6EdgeT_def]; decide

/-- Combined Table (lines 515–525) summary for `i ∈ {1, 2, 3, 4}`. -/
theorem k6_table_graphic_example :
    (((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge1).ncard = 8 ∧
      ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge1).ncard = 5 ∧
      (exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge1).ncard = 5) ∧
    (((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge2).ncard = 5 ∧
      ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge2).ncard = 8 ∧
      (exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge2).ncard = 2) ∧
    (((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge3).ncard = 5 ∧
      ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge3).ncard = 8 ∧
      (exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge3).ncard = 2) ∧
    (((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val k6Edge4).ncard = 8 ∧
      ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val k6Edge4).ncard = 5 ∧
      (exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT k6Edge4).ncard = 5) :=
  ⟨⟨k6_ncard_upNeighbors_S_one, k6_ncard_upNeighbors_T_one, k6_ncard_exchangeA_one⟩,
   ⟨k6_ncard_upNeighbors_S_two, k6_ncard_upNeighbors_T_two, k6_ncard_exchangeA_two⟩,
   ⟨k6_ncard_upNeighbors_S_three, k6_ncard_upNeighbors_T_three, k6_ncard_exchangeA_three⟩,
   ⟨k6_ncard_upNeighbors_S_four, k6_ncard_upNeighbors_T_four, k6_ncard_exchangeA_four⟩⟩

end ExchangeSetsK6

/-! ### 4. Negative Ollivier–Ricci Curvature Bounds (Equation, line 528) -/

section CurvatureBoundsK6

/-- Exact evaluation of the `exchangeJ` sum in Theorem 5.1 on `(k6BasisS, k6BasisT)`. -/
theorem k6_exchangeJ_sum_eq :
    ∑ u ∈ exchangeJFinset (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT,
      (1 / (((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisT.val u).ncard : ℝ) -
        ((exchangeA (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6BasisS k6BasisT u).ncard : ℝ) /
          (((⊤ : SimpleGraph (Fin 6)).graphicMatroid.upNeighbors k6BasisS.val u).ncard : ℝ)) =
      -7 / 5 := by
  have h1 : k6Edge1 ∉ ({k6Edge2, k6Edge3, k6Edge4} : Finset (Sym2 (Fin 6))) := by
    rw [k6Edge1_def, k6Edge2_def, k6Edge3_def, k6Edge4_def]; decide
  have h2 : k6Edge2 ∉ ({k6Edge3, k6Edge4} : Finset (Sym2 (Fin 6))) := by
    rw [k6Edge2_def, k6Edge3_def, k6Edge4_def]; decide
  have h3 : k6Edge3 ∉ ({k6Edge4} : Finset (Sym2 (Fin 6))) := by
    rw [k6Edge3_def, k6Edge4_def]; decide
  rw [k6_exchangeJFinset_eq, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton,
    k6_ncard_upNeighbors_T_one, k6_ncard_exchangeA_one, k6_ncard_upNeighbors_S_one,
    k6_ncard_upNeighbors_T_two, k6_ncard_exchangeA_two, k6_ncard_upNeighbors_S_two,
    k6_ncard_upNeighbors_T_three, k6_ncard_exchangeA_three, k6_ncard_upNeighbors_S_three,
    k6_ncard_upNeighbors_T_four, k6_ncard_exchangeA_four, k6_ncard_upNeighbors_S_four]
  norm_num

/-- Pairwise Ollivier–Ricci curvature upper bound
`κ(k6BasisS, k6BasisT) ≤ -2 / 25` (display at line 528). -/
theorem k6_pairOllivierRicci_le :
    Kernel.pairOllivierRicci
        (Matroid.BasisSet.basisExchangeGraph (⊤ : SimpleGraph (Fin 6)).graphicMatroid)
        ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.basisExchangeWalk k6GraphicMatroid_rank_pos)
        k6BasisS k6BasisT ≤
      -2 / 25 := by
  have hub := pairOllivierRicci_le (⊤ : SimpleGraph (Fin 6)).graphicMatroid
    k6GraphicMatroid_rank_pos k6Basis_adj
  rw [k6GraphicMatroid_rank, k6_exchangeJ_sum_eq] at hub
  linarith

/-- Pairwise Ollivier–Ricci curvature between `k6BasisS` and `k6BasisT` is strictly negative. -/
theorem k6_pairOllivierRicci_lt_zero :
    Kernel.pairOllivierRicci
        (Matroid.BasisSet.basisExchangeGraph (⊤ : SimpleGraph (Fin 6)).graphicMatroid)
        ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.basisExchangeWalk k6GraphicMatroid_rank_pos)
        k6BasisS k6BasisT <
      0 :=
  lt_of_le_of_lt k6_pairOllivierRicci_le (by norm_num)

/-- Global Ollivier–Ricci curvature upper bound `κ ≤ -2 / 25` for the basis exchange walk on the
$K_6$ graphic matroid (display at line 528). -/
theorem k6_ollivierRicci_le :
    Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph (⊤ : SimpleGraph (Fin 6)).graphicMatroid)
        ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.basisExchangeWalk k6GraphicMatroid_rank_pos) ≤
      ((-2 / 25 : ℝ) : WithTop ℝ) :=
  (ollivierRicci_basisExchangeWalk_le_pairOllivierRicci_of_adj
      (⊤ : SimpleGraph (Fin 6)).graphicMatroid k6GraphicMatroid_rank_pos k6Basis_adj).trans
    (WithTop.coe_le_coe.mpr k6_pairOllivierRicci_le)

/-- Strictly negative global Ollivier–Ricci curvature `κ < 0` for the basis exchange walk on the
$K_6$ graphic matroid. -/
theorem k6_ollivierRicci_lt_zero :
    Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph (⊤ : SimpleGraph (Fin 6)).graphicMatroid)
        ((⊤ : SimpleGraph (Fin 6)).graphicMatroid.basisExchangeWalk k6GraphicMatroid_rank_pos) <
      0 :=
  lt_of_le_of_lt k6_ollivierRicci_le (WithTop.coe_lt_coe.mpr (by norm_num))

/-- There exists a finite simple graph whose graphic matroid has strictly negative Ollivier–Ricci
curvature for its basis exchange walk. -/
theorem exists_graphicMatroid_neg_ollivierRicci :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.graphicMatroid.Finite)
      (hrk : 0 < G.graphicMatroid.rank),
      Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph G.graphicMatroid)
        (G.graphicMatroid.basisExchangeWalk hrk) < 0 :=
  ⟨Fin 6, inferInstance, ⊤, inferInstance, k6GraphicMatroid_rank_pos, k6_ollivierRicci_lt_zero⟩

end CurvatureBoundsK6

end Papers.arxiv_2509_18510
