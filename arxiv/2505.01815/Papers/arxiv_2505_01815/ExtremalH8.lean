module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Michael A. Henning, "Paired
   domination in graphs with minimum degree four", arXiv:2505.01815,
   https://arxiv.org/abs/2505.01815, DOI: https://doi.org/10.1016/j.disc.2025.114923. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Paired

/-!
# The $8$-Vertex $4$-Regular Graph $H_8$ and Lower Bound $1/2 \le c_{\mathrm{pdom}, 4}$

This module formalizes the $8$-vertex $4$-regular graph $H_8$ constructed by Bujtás and Henning on
`Fin 4 × Bool` (`(i, false)` $= x_{i+1}$, `(i, true)` $= y_{i+1}$), establishes its structural and
triangle-incidence properties, proves $\gamma_{\mathrm{pr}}(H_8) = 4 = \frac{1}{2}|V(H_8)|$, and
deduces the lower bound $\frac{1}{2} \le c_{\mathrm{pdom}, 4}$ on the asymptotic paired domination
constant for minimum degree $4$.

## Main declarations

- **Graph $H_8$ and structural properties**: `bujtasHenningH8`,
  `instDecidableRelBujtasHenningH8Adj`, `bujtasHenningH8_def`, `bujtasHenningH8_adj`,
  `connected_bujtasHenningH8`, `isRegularOfDegree_bujtasHenningH8`, `minDegree_bujtasHenningH8`,
  `isInPairedDomClass_bujtasHenningH8`, `isIndepSet_highDegree_bujtasHenningH8`.
- **Triangles and pair non-domination**: `exists_common_neighbor_bujtasHenningH8`,
  `not_isBipartite_bujtasHenningH8`, `card_closedNeighborFinset_union_le_seven_bujtasHenningH8`,
  `not_isDominatingSet_pair_of_adj_bujtasHenningH8`.
- **Paired domination number and $\mathcal{G}_4$ lower bound**: `bujtasHenningH8PDSet`,
  `bujtasHenningH8PDSet_def`, `mem_bujtasHenningH8PDSet`, `card_bujtasHenningH8PDSet`,
  `isPairedDominatingSet_bujtasHenningH8PDSet`, `pairedDominationNumber_bujtasHenningH8`,
  `pairedDomHalfFor_bujtasHenningH8`, `pairedDomFourSeventhFor_bujtasHenningH8`,
  `one_half_le_pairedDominationConst_four`.

## Source correspondence

Corresponds to `main.tex` (Section 3):
- `\label{fig:H8H16}`: `bujtasHenningH8`, `bujtasHenningH8PDSet`, `connected_bujtasHenningH8`,
  `isRegularOfDegree_bujtasHenningH8`, `minDegree_bujtasHenningH8`,
  `exists_common_neighbor_bujtasHenningH8`,
  `card_closedNeighborFinset_union_le_seven_bujtasHenningH8`,
  `not_isDominatingSet_pair_of_adj_bujtasHenningH8`,
  `isPairedDominatingSet_bujtasHenningH8PDSet`, `pairedDominationNumber_bujtasHenningH8`.
- `\label{cor:main}` (lower bound $\frac{1}{2} \le c_{\mathrm{pdom}, 4}$):
  `isInPairedDomClass_bujtasHenningH8`, `one_half_le_pairedDominationConst_four`.
- `\label{conj:paired-dom}` and `\label{conj:Pdom-3}` ($H_8$ benchmark witnesses):
  `not_isBipartite_bujtasHenningH8`, `pairedDomHalfFor_bujtasHenningH8`,
  `pairedDomFourSeventhFor_bujtasHenningH8`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01815

open SimpleGraph

/-! ### 1. The $8$-Vertex $4$-Regular Graph $H_8$ -/

/-- The $8$-vertex $4$-regular Bujtás–Henning graph $H_8$ on `Fin 4 × Bool`, consisting of an outer
$4$-cycle on `(·, false)`, an inner $4$-cycle on `(·, true)`, and four cross triangles joining
`(i, true)` to `(i, false)` and `(i + 1, false)`. -/
@[expose]
def bujtasHenningH8 : SimpleGraph (Fin 4 × Bool) where
  Adj x y :=
    match x.2, y.2 with
    | false, false => y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
    | true, true => y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
    | false, true => x.1 = y.1 ∨ x.1 = y.1 + 1
    | true, false => y.1 = x.1 ∨ y.1 = x.1 + 1
  symm.symm x y := by
    rcases x with ⟨i, b₁⟩
    rcases y with ⟨j, b₂⟩
    cases b₁ <;> cases b₂
    · exact Or.symm
    · exact id
    · exact id
    · exact Or.symm
  loopless.irrefl x := by
    rcases x with ⟨i, b⟩
    cases b <;> fin_cases i <;> decide

/-- Decidable adjacency instance for `bujtasHenningH8`. -/
instance instDecidableRelBujtasHenningH8Adj : DecidableRel bujtasHenningH8.Adj
  | (_, false), (_, false) => inferInstanceAs (Decidable (_ ∨ _))
  | (_, true), (_, true) => inferInstanceAs (Decidable (_ ∨ _))
  | (_, false), (_, true) => inferInstanceAs (Decidable (_ ∨ _))
  | (_, true), (_, false) => inferInstanceAs (Decidable (_ ∨ _))

/-- Definitional expansion of adjacency in `bujtasHenningH8`. -/
theorem bujtasHenningH8_def (x y : Fin 4 × Bool) :
    bujtasHenningH8.Adj x y =
      match x.2, y.2 with
      | false, false => y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
      | true, true => y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
      | false, true => x.1 = y.1 ∨ x.1 = y.1 + 1
      | true, false => y.1 = x.1 ∨ y.1 = x.1 + 1 := by rfl

/-- Adjacency characterization of `bujtasHenningH8`. -/
@[simp, grind =]
theorem bujtasHenningH8_adj (x y : Fin 4 × Bool) :
    bujtasHenningH8.Adj x y ↔
      match x.2, y.2 with
      | false, false => y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
      | true, true => y.1 = x.1 + 1 ∨ x.1 = y.1 + 1
      | false, true => x.1 = y.1 ∨ x.1 = y.1 + 1
      | true, false => y.1 = x.1 ∨ y.1 = x.1 + 1 := by rfl

private lemma card_verts_bujtasHenningH8 : Fintype.card (Fin 4 × Bool) = 8 := by
  simp

private lemma reachable_zero_false_bujtasHenningH8 (v : Fin 4 × Bool) :
    bujtasHenningH8.Reachable (0, false) v := by
  rcases v with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact Reachable.refl _
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : bujtasHenningH8.Adj (0, false) (1, false))).trans
      (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : bujtasHenningH8.Adj (0, false) (1, false))).trans
      (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : bujtasHenningH8.Adj (0, false) (3, false))).trans
      (Adj.reachable (by decide))
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)

/-- The graph `bujtasHenningH8` is connected. -/
theorem connected_bujtasHenningH8 : bujtasHenningH8.Connected where
  preconnected u v :=
    (reachable_zero_false_bujtasHenningH8 u).symm.trans (reachable_zero_false_bujtasHenningH8 v)

/-- The graph `bujtasHenningH8` is $4$-regular. -/
theorem isRegularOfDegree_bujtasHenningH8 : bujtasHenningH8.IsRegularOfDegree 4 := by
  rintro ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- The minimum degree of `bujtasHenningH8` is `4`. -/
theorem minDegree_bujtasHenningH8 : bujtasHenningH8.minDegree = 4 :=
  isRegularOfDegree_bujtasHenningH8.minDegree_eq

/-- The graph `bujtasHenningH8` belongs to the benchmark class $\mathcal{G}_4$
(`IsInPairedDomClass 4`). -/
theorem isInPairedDomClass_bujtasHenningH8 : bujtasHenningH8.IsInPairedDomClass 4 := by
  rw [isInPairedDomClass_iff_of_two_le (by omega)]
  exact ⟨connected_bujtasHenningH8, minDegree_bujtasHenningH8.symm.le⟩

/-- In `bujtasHenningH8`, the set of vertices of degree at least `5` is empty and hence
independent. -/
theorem isIndepSet_highDegree_bujtasHenningH8 :
    bujtasHenningH8.IsIndepSet {v : Fin 4 × Bool | 5 ≤ bujtasHenningH8.degree v} := by
  intro u hu
  have hdeg : bujtasHenningH8.degree u = 4 := isRegularOfDegree_bujtasHenningH8 u
  change 5 ≤ bujtasHenningH8.degree u at hu
  omega

/-! ### 2. Triangle Incidence and Non-Domination by Adjacent Pairs -/

/-- Every edge of `bujtasHenningH8` lies in a triangle: any two adjacent vertices share a common
neighbor. -/
theorem exists_common_neighbor_bujtasHenningH8 {u v : Fin 4 × Bool}
    (h : bujtasHenningH8.Adj u v) :
    ∃ w : Fin 4 × Bool, bujtasHenningH8.Adj u w ∧ bujtasHenningH8.Adj v w := by
  rcases u with ⟨i, b₁⟩
  rcases v with ⟨j, b₂⟩
  cases b₁ <;> cases b₂
  · rcases (bujtasHenningH8_adj (i, false) (j, false)).mp h with rfl | rfl
    · exact ⟨(i, true), by simp, by simp⟩
    · exact ⟨(j, true), by simp, by simp⟩
  · rcases (bujtasHenningH8_adj (i, false) (j, true)).mp h with rfl | rfl
    · exact ⟨(i + 1, false), by simp, by simp⟩
    · exact ⟨(j, false), by simp, by simp⟩
  · rcases (bujtasHenningH8_adj (i, true) (j, false)).mp h with rfl | rfl
    · exact ⟨(j + 1, false), by simp, by simp⟩
    · exact ⟨(i, false), by simp, by simp⟩
  · rcases (bujtasHenningH8_adj (i, true) (j, true)).mp h with rfl | rfl
    · exact ⟨(i + 1, false), by simp, by simp⟩
    · exact ⟨(j + 1, false), by simp, by simp⟩

/-- Because every edge of `bujtasHenningH8` lies in a triangle, `bujtasHenningH8` is not
bipartite. -/
theorem not_isBipartite_bujtasHenningH8 : ¬ bujtasHenningH8.IsBipartite := by
  rintro ⟨c⟩
  have hadj : bujtasHenningH8.Adj (0, false) (1, false) := by decide
  obtain ⟨w, huw, hvw⟩ := exists_common_neighbor_bujtasHenningH8 hadj
  have h1 : c (0, false) ≠ c (1, false) := c.valid hadj
  have h2 : c (0, false) ≠ c w := c.valid huw
  have h3 : c (1, false) ≠ c w := c.valid hvw
  generalize c (0, false) = a at h1 h2
  generalize c (1, false) = b at h1 h3
  generalize c w = d at h2 h3
  fin_cases a <;> fin_cases b <;> fin_cases d <;> contradiction

private lemma card_closedNeighborFinset_bujtasHenningH8 (v : Fin 4 × Bool) :
    (bujtasHenningH8.closedNeighborFinset v).card = 5 := by
  rw [bujtasHenningH8.closedNeighborFinset_def v,
    Finset.card_insert_of_notMem (bujtasHenningH8.notMem_neighborFinset_self v),
    bujtasHenningH8.card_neighborFinset_eq_degree, isRegularOfDegree_bujtasHenningH8 v]

/-- For any two adjacent vertices `u` and `v` of `bujtasHenningH8`, the union of their closed
neighborhoods has cardinality at most `7`. -/
theorem card_closedNeighborFinset_union_le_seven_bujtasHenningH8 {u v : Fin 4 × Bool}
    (h : bujtasHenningH8.Adj u v) :
    (bujtasHenningH8.closedNeighborFinset u ∪ bujtasHenningH8.closedNeighborFinset v).card ≤ 7 := by
  obtain ⟨w, huw, hvw⟩ := exists_common_neighbor_bujtasHenningH8 h
  have hsub : ({u, v, w} : Finset (Fin 4 × Bool)) ⊆
      bujtasHenningH8.closedNeighborFinset u ∩ bujtasHenningH8.closedNeighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨bujtasHenningH8.self_mem_closedNeighborFinset _,
        (bujtasHenningH8.mem_closedNeighborFinset _ _).mpr (Or.inr h.symm)⟩
    · exact Finset.mem_inter.mpr
        ⟨(bujtasHenningH8.mem_closedNeighborFinset _ _).mpr (Or.inr h),
         bujtasHenningH8.self_mem_closedNeighborFinset _⟩
    · exact Finset.mem_inter.mpr
        ⟨(bujtasHenningH8.mem_closedNeighborFinset _ _).mpr (Or.inr huw),
         (bujtasHenningH8.mem_closedNeighborFinset _ _).mpr (Or.inr hvw)⟩
  have hcard_tri : ({u, v, w} : Finset (Fin 4 × Bool)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h.ne, huw.ne]), Finset.card_pair hvw.ne]
  have hinter : 3 ≤
      (bujtasHenningH8.closedNeighborFinset u ∩ bujtasHenningH8.closedNeighborFinset v).card :=
    hcard_tri ▸ Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter
    (bujtasHenningH8.closedNeighborFinset u) (bujtasHenningH8.closedNeighborFinset v)
  rw [card_closedNeighborFinset_bujtasHenningH8 u,
    card_closedNeighborFinset_bujtasHenningH8 v] at hsum
  omega

/-- No pair of adjacent vertices forms a dominating set of `bujtasHenningH8`. -/
theorem not_isDominatingSet_pair_of_adj_bujtasHenningH8 {u v : Fin 4 × Bool}
    (h : bujtasHenningH8.Adj u v) :
    ¬ bujtasHenningH8.IsDominatingSet ({u, v} : Set (Fin 4 × Bool)) := by
  intro hdom
  rw [isDominatingSet_iff] at hdom
  have huniv : (Finset.univ : Finset (Fin 4 × Bool)) ⊆
      bujtasHenningH8.closedNeighborFinset u ∪ bujtasHenningH8.closedNeighborFinset v := by
    intro x _
    by_cases hx : x ∈ ({u, v} : Set (Fin 4 × Bool))
    · rcases hx with rfl | rfl <;> simp
    · obtain ⟨y, rfl | rfl, hxy⟩ := hdom x hx
      · exact Finset.mem_union_left _
          ((bujtasHenningH8.mem_closedNeighborFinset _ _).mpr (Or.inr hxy.symm))
      · exact Finset.mem_union_right _
          ((bujtasHenningH8.mem_closedNeighborFinset _ _).mpr (Or.inr hxy.symm))
  have h8 : 8 ≤
      (bujtasHenningH8.closedNeighborFinset u ∪ bujtasHenningH8.closedNeighborFinset v).card := by
    simpa [card_verts_bujtasHenningH8] using Finset.card_le_card huniv
  have h7 := card_closedNeighborFinset_union_le_seven_bujtasHenningH8 h
  omega

/-! ### 3. Paired Domination Number $\gamma_{\mathrm{pr}}(H_8) = 4$ and Constant Bounds -/

/-- The $4$-element shaded paired dominating set $\{(1, \mathrm{false}), (3, \mathrm{false}),
(1, \mathrm{true}), (3, \mathrm{true})\}$ ($\{x_2, x_4, y_2, y_4\}$) of `bujtasHenningH8`. -/
@[expose]
def bujtasHenningH8PDSet : Finset (Fin 4 × Bool) :=
  {(1, false), (3, false), (1, true), (3, true)}

/-- Definitional expansion of `bujtasHenningH8PDSet`. -/
theorem bujtasHenningH8PDSet_def :
    bujtasHenningH8PDSet = {(1, false), (3, false), (1, true), (3, true)} := by rfl

/-- Membership characterization of `bujtasHenningH8PDSet`. -/
@[simp, grind =]
theorem mem_bujtasHenningH8PDSet (x : Fin 4 × Bool) :
    x ∈ bujtasHenningH8PDSet ↔ x.1 = 1 ∨ x.1 = 3 := by
  rcases x with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- The finset `bujtasHenningH8PDSet` has cardinality `4`. -/
theorem card_bujtasHenningH8PDSet : bujtasHenningH8PDSet.card = 4 := by
  decide

/-- The set `bujtasHenningH8PDSet` is a paired dominating set of `bujtasHenningH8`, with
`(1, false)` paired with `(1, true)` and `(3, false)` paired with `(3, true)`. -/
theorem isPairedDominatingSet_bujtasHenningH8PDSet :
    bujtasHenningH8.IsPairedDominatingSet (bujtasHenningH8PDSet : Set (Fin 4 × Bool)) := by
  rw [isPairedDominatingSet_iff_exists_isOneFactor]
  refine ⟨?_, ?_⟩
  · rw [isDominatingSet_iff]
    exact (by decide : ∀ u : Fin 4 × Bool,
      u ∉ bujtasHenningH8PDSet → ∃ v ∈ bujtasHenningH8PDSet, bujtasHenningH8.Adj u v)
  · refine ⟨fun x ↦ ⟨(x.1.1, !x.1.2),
      (mem_bujtasHenningH8PDSet _).mpr ((mem_bujtasHenningH8PDSet x.1).mp x.2)⟩, ?_⟩
    rw [isOneFactor_iff]
    refine ⟨fun ⟨⟨i, b⟩, hx⟩ ↦ by ext <;> simp, fun ⟨⟨i, b⟩, hx⟩ ↦ ?_⟩
    cases b <;> simp

/-- The paired domination number of `bujtasHenningH8` is `4` ($\frac{1}{2}$ of its order `8`). -/
theorem pairedDominationNumber_bujtasHenningH8 : bujtasHenningH8.pairedDominationNumber = 4 := by
  have hnoIso : ∀ x : Fin 4 × Bool, ¬ bujtasHenningH8.IsIsolated x := fun x ↦
    (bujtasHenningH8.degree_pos x).mp (by rw [isRegularOfDegree_bujtasHenningH8 x]; omega)
  refine le_antisymm ?_ ?_
  · exact (pairedDominationNumber_le_of_isPairedDominatingSet
      isPairedDominatingSet_bujtasHenningH8PDSet).trans_eq card_bujtasHenningH8PDSet
  · by_contra! hlt
    obtain ⟨S, hS, hcard⟩ := exists_isPairedDominatingSet_card_eq_pairedDominationNumber hnoIso
    have h2 : 2 ≤ bujtasHenningH8.pairedDominationNumber :=
      two_le_pairedDominationNumber_of_nonempty hnoIso
    obtain ⟨m, hm⟩ := even_pairedDominationNumber bujtasHenningH8
    have hc2 : S.card = 2 := by omega
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hc2
    rw [Finset.coe_pair, isPairedDominatingSet_pair_iff] at hS
    exact not_isDominatingSet_pair_of_adj_bujtasHenningH8 hS.1 hS.2

/-- The $4$-regular graph `bujtasHenningH8` achieves equality in the $\frac{1}{2}|V|$ paired
domination benchmark (`PairedDomHalfFor`). -/
theorem pairedDomHalfFor_bujtasHenningH8 : bujtasHenningH8.PairedDomHalfFor := by
  rw [pairedDomHalfFor_iff_mul_le, pairedDominationNumber_bujtasHenningH8,
    card_verts_bujtasHenningH8]

/-- The $4$-regular graph `bujtasHenningH8` satisfies the $\frac{4}{7}|V|$ paired domination bound
(`PairedDomFourSeventhFor`). -/
theorem pairedDomFourSeventhFor_bujtasHenningH8 : bujtasHenningH8.PairedDomFourSeventhFor := by
  rw [pairedDomFourSeventhFor_iff_mul_le, pairedDominationNumber_bujtasHenningH8,
    card_verts_bujtasHenningH8]
  omega

/-- Lower bound $\frac{1}{2} \le c_{\mathrm{pdom}, 4}$ on the asymptotic paired domination constant
for minimum degree `4`, witnessed by $H_8 \in \mathcal{G}_4$. -/
theorem one_half_le_pairedDominationConst_four : (1 / 2 : ℝ) ≤ pairedDominationConst 4 := by
  have hle :=
    div_card_le_pairedDominationConst (by omega : 1 ≤ 4) isInPairedDomClass_bujtasHenningH8
  rw [pairedDominationNumber_bujtasHenningH8, card_verts_bujtasHenningH8] at hle
  linarith

end Papers.arxiv_2505_01815
