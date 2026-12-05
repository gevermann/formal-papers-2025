module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martín Matamala, "A characterization of
   graphs of diameter two with fewer lines than vertices", arXiv:2510.19601 (v1),
   https://arxiv.org/abs/2510.19601v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19601.Defs
public import Papers.arxiv_2510_19601.FamilyGraphs
public import Papers.arxiv_2510_19601.SmallSecondDegree
public import Papers.arxiv_2510_19601.IntersectingLines
public import Papers.arxiv_2510_19601.DisjointLinesClassification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# Main Characterization Theorem for arXiv:2510.19601

Assembles Theorem 1 of Martín Matamala's "A characterization of graphs of
diameter two with fewer lines than vertices" (`arXiv:2510.19601v1`), combining the backward
implication (`FamilyGraphs`), the `d_2(x) = 1` classification (`SmallSecondDegree`), the
intersecting-lines branch (`IntersectingLines`), and the disjoint-lines branch
(`DisjointLinesClassification`), together with non-vacuity checks.

## Main declarations

* `main_theorem`: for any finite graph `G` of diameter `2`,
  `(lineSet G).ncard < Fintype.card V ↔ InExceptionFamily G`.
* `main_theorem_finite`: `Finite V` / `Nat.card V` formulation of `main_theorem`.
* `main_theorem_iff`: joint equivalence `(G.diam = 2 ∧ (lineSet G).ncard < Fintype.card V) ↔
  InExceptionFamily G`.
* `nonvacuity_k12Graph`, `nonvacuity_matchedCompleteGraph_four`,
  `nonvacuity_outside_family_matchedCompleteGraph_five`, `nonvacuity_exceptionFamily_witnesses`:
  non-vacuity checks confirming both positive and negative instances.

## Source correspondence

* `main.tex` (`arXiv:2510.19601v1`):
  - `\label{t:main}` (lines 79–81) and final assembly (lines 110, 188–190): `main_theorem`,
    `main_theorem_finite`, `main_theorem_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_19601

open SimpleGraph

private lemma exists_max_secondDegree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.diam = 2) :
    ∃ x : V, (∀ y : V, secondDegree G y ≤ secondDegree G x) ∧ 1 ≤ secondDegree G x := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨_hconn, hnt, _hle, u, v, huv⟩ := ediam_eq_two_props hG
  have hne : u ≠ v := by
    rintro rfl
    simp at huv
  have hnadj : ¬ G.Adj u v := by
    intro hadj
    rw [edist_eq_one_iff_adj.mpr hadj] at huv
    exact absurd huv (by decide)
  have hv_mem : v ∈ secondNeighbors G u := mem_secondNeighbors_iff.mpr ⟨hne.symm, hnadj⟩
  have hu_pos : 1 ≤ secondDegree G u := by
    rw [secondDegree_def]
    exact Nat.succ_le_of_lt ((Set.ncard_pos (secondNeighbors G u).toFinite).mpr ⟨v, hv_mem⟩)
  obtain ⟨x, _, hx_max⟩ :=
    Finset.exists_max_image Finset.univ (secondDegree G) ⟨u, Finset.mem_univ u⟩
  exact ⟨x, fun y ↦ hx_max y (Finset.mem_univ y), hu_pos.trans (hx_max u (Finset.mem_univ u))⟩

private lemma matchedCompleteGraph_of_iso_ge_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hlines : (lineSet G).ncard < Fintype.card V) {p : ℕ} (hp : 4 ≤ p)
    (hiso : Nonempty (G ≃g matchedCompleteGraph p)) :
    InExceptionFamily G := by
  obtain ⟨e⟩ := hiso
  have hlt : (lineSet (matchedCompleteGraph p)).ncard < Fintype.card (Fin p × Fin 2) := by
    rw [Iso.ncard_lineSet_eq e, ← e.card_eq]
    exact hlines
  have hp34 := (ncard_lineSet_matchedCompleteGraph_lt_iff (by omega)).mp hlt
  have hp4 : p = 4 := by omega
  subst hp4
  exact inExceptionFamily_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩)))))))))

/-- **Theorem 1**: A finite graph `G` of diameter `2` has strictly fewer lines
than vertices if and only if `G` is isomorphic to one of the ten graphs in `\mathcal{F}`:
`K_{1,2}, K_{2,2}, K_{2,3}, K_{1,2,2}, K_{1,2,2}', K_{1,2,2}'', M_6, K_6', M_8, K_8'`. -/
theorem main_theorem {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.diam = 2) :
    (lineSet G).ncard < Fintype.card V ↔ InExceptionFamily G := by
  constructor
  · intro hlines
    obtain ⟨x, hx_max, hx_pos⟩ := exists_max_secondDegree hG
    rcases eq_or_lt_of_le hx_pos with hx1 | h2
    · exact inExceptionFamily_of_secondDegree_eq_one hG hlines hx_max hx1.symm
    · by_cases hinter : (adjLines G x ∩ nonAdjLines G x).Nonempty
      · rcases intersectingLines_case hG hlines hx_max h2 hinter with h | h | ⟨h3, hiso⟩
        · exact inExceptionFamily_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact inExceptionFamily_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact matchedCompleteGraph_of_iso_ge_four hlines (by omega) hiso
      · have hdisj : Disjoint (adjLines G x) (nonAdjLines G x) :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter)
        exact disjointLines_case hG hlines h2 hdisj
  · intro hF
    exact (diam_eq_two_and_ncard_lineSet_lt_of_inExceptionFamily hF).2

/-- `Finite V` / `Nat.card V` formulation of Theorem 1. -/
theorem main_theorem_finite {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.diam = 2) :
    (lineSet G).ncard < Nat.card V ↔ InExceptionFamily G := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact main_theorem hG

/-- Joint equivalence form of Theorem 1: a finite graph has diameter `2` and
strictly fewer lines than vertices iff it lies in `\mathcal{F}`. -/
theorem main_theorem_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.diam = 2 ∧ (lineSet G).ncard < Fintype.card V) ↔ InExceptionFamily G :=
  ⟨fun ⟨hG, hlt⟩ ↦ (main_theorem hG).mp hlt, diam_eq_two_and_ncard_lineSet_lt_of_inExceptionFamily⟩

/-- Non-vacuity check: `K_{1,2}` has diameter `2` and `1 < 3` lines. -/
theorem nonvacuity_k12Graph :
    k12Graph.diam = 2 ∧ (lineSet k12Graph).ncard < Fintype.card (Fin 1 ⊕ Fin 2) :=
  ⟨diam_k12Graph, by rw [ncard_lineSet_k12Graph]; decide⟩

/-- Non-vacuity check: `M_8` has diameter `2` and `7 < 8` lines. -/
theorem nonvacuity_matchedCompleteGraph_four :
    (matchedCompleteGraph 4).diam = 2 ∧
      (lineSet (matchedCompleteGraph 4)).ncard < Fintype.card (Fin 4 × Fin 2) :=
  ⟨diam_matchedCompleteGraph (by omega),
    (ncard_lineSet_matchedCompleteGraph_lt_iff (by omega)).mpr (Or.inr rfl)⟩

/-- Non-vacuity check for the negative direction: `M_{10}` has diameter `2` and does not lie in
`\mathcal{F}` (it has `11 ≥ 10` lines). -/
theorem nonvacuity_outside_family_matchedCompleteGraph_five :
    (matchedCompleteGraph 5).diam = 2 ∧ ¬ InExceptionFamily (matchedCompleteGraph 5) := by
  refine ⟨diam_matchedCompleteGraph (by omega), fun hF ↦ ?_⟩
  have hlt := (main_theorem (diam_matchedCompleteGraph (by omega))).mpr hF
  have h5 := (ncard_lineSet_matchedCompleteGraph_lt_iff (by omega)).mp hlt
  omega

private lemma k122_nonvacuity_witness :
    k122Graph.diam = 2 ∧ (lineSet k122Graph).ncard < Nat.card (Σ i : Fin 3, k122Part i) := by
  let _inst : ∀ i : Fin 3, Fintype (k122Part i) := fun
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
  have hcard : Nat.card (Σ i : Fin 3, k122Part i) = 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Fin.sum_univ_three]
    change Fintype.card (Fin 1) + Fintype.card (Fin 2) + Fintype.card (Fin 2) = 5
    simp
  exact ⟨diam_k122Graph, by rw [ncard_lineSet_k122Graph, hcard]; decide⟩

/-- Non-vacuity check witnessing all ten graphs in `\mathcal{F}`. -/
theorem nonvacuity_exceptionFamily_witnesses :
    (k12Graph.diam = 2 ∧ (lineSet k12Graph).ncard < Fintype.card (Fin 1 ⊕ Fin 2)) ∧
    (k22Graph.diam = 2 ∧ (lineSet k22Graph).ncard < Fintype.card (Fin 2 ⊕ Fin 2)) ∧
    (k23Graph.diam = 2 ∧ (lineSet k23Graph).ncard < Fintype.card (Fin 2 ⊕ Fin 3)) ∧
    (k122Graph.diam = 2 ∧ (lineSet k122Graph).ncard < Nat.card (Σ i : Fin 3, k122Part i)) ∧
    (k122PrimeGraph.diam = 2 ∧ (lineSet k122PrimeGraph).ncard < Fintype.card (Fin 5)) ∧
    (k122DoublePrimeGraph.diam = 2 ∧
      (lineSet k122DoublePrimeGraph).ncard < Fintype.card (Fin 5)) ∧
    ((matchedCompleteGraph 3).diam = 2 ∧
      (lineSet (matchedCompleteGraph 3)).ncard < Fintype.card (Fin 3 × Fin 2)) ∧
    ((completeTwoPartGraph 3).diam = 2 ∧
      (lineSet (completeTwoPartGraph 3)).ncard < Fintype.card (Fin 3 × Fin 2)) ∧
    ((matchedCompleteGraph 4).diam = 2 ∧
      (lineSet (matchedCompleteGraph 4)).ncard < Fintype.card (Fin 4 × Fin 2)) ∧
    ((completeTwoPartGraph 4).diam = 2 ∧
      (lineSet (completeTwoPartGraph 4)).ncard < Fintype.card (Fin 4 × Fin 2)) :=
  ⟨nonvacuity_k12Graph,
    ⟨diam_k22Graph, by rw [ncard_lineSet_k22Graph]; decide⟩,
    ⟨diam_k23Graph, by rw [ncard_lineSet_k23Graph]; decide⟩,
    k122_nonvacuity_witness,
    ⟨diam_k122PrimeGraph, by rw [ncard_lineSet_k122PrimeGraph]; decide⟩,
    ⟨diam_k122DoublePrimeGraph, by rw [ncard_lineSet_k122DoublePrimeGraph]; decide⟩,
    ⟨diam_matchedCompleteGraph (by omega),
      (ncard_lineSet_matchedCompleteGraph_lt_iff (by omega)).mpr (Or.inl rfl)⟩,
    ⟨diam_completeTwoPartGraph (by omega),
      (ncard_lineSet_completeTwoPartGraph_lt_iff (by omega)).mpr (Or.inl rfl)⟩,
    nonvacuity_matchedCompleteGraph_four,
    ⟨diam_completeTwoPartGraph (by omega),
      (ncard_lineSet_completeTwoPartGraph_lt_iff (by omega)).mpr (Or.inr rfl)⟩⟩

end Papers.arxiv_2510_19601
